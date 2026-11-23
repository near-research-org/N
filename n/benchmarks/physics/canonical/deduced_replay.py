"""Run the existing canonical manifests with physical inputs left symbolic."""

import json

from run import HERE, REPO, SetupError, StepTimeout, parse_exact, with_deadline


def solve_in_source_order(backend, model, inputs):
    """Use an exact triangular chain where each source equation introduces one variable."""
    sp = backend.sympy
    assignment = {model.symbols[name]: value for name, value in inputs.items()}
    external = set().union(*(value.free_symbols for value in assignment.values()))
    for equation in model.equations:
        reduced = sp.expand_log(equation.xreplace(assignment))
        unknown = reduced.free_symbols - external
        if len(unknown) != 1:
            raise ValueError(f"expected one new variable in {reduced}")
        variable, = unknown
        choices = sp.solve(reduced, variable)
        if len(choices) != 1:
            raise ValueError(f"expected one branch for {variable}")
        assignment[variable] = choices[0]
    residuals = tuple(sp.simplify(equation.xreplace(assignment)) for equation in model.equations)
    conditions = backend.mathematics._conditions(model, assignment)
    values = {name: assignment[symbol] for name, symbol in model.symbols.items()}
    return backend.mathematics.SolveResult(
        "conditional" if conditions else "solved", (values,), (residuals,), (conditions,), model)


def unchecked_residuals(sp, residuals, interpretation):
    if interpretation != "real":
        return [str(residual) for residual in residuals if residual != 0]
    # The real reading uses real log-equations. Exact exp(residual) = 1
    # verifies the same equation when the displayed positivity conditions hold.
    return [str(residual) for residual in residuals
            if residual != 0 and sp.simplify(sp.exp(residual)) != 1]


def solve_hydrogen_step(backend, model, bindings):
    if "x" not in bindings:
        return solve_in_source_order(backend, model, bindings)
    sp = backend.sympy
    lower = sp.Dummy("lower", real=True)
    gap = sp.Dummy("gap", positive=True)
    solved = solve_in_source_order(backend, model, dict(bindings, x=lower, X=lower + gap))
    # Verify the final scope before expanding the radicals from the two
    # verified level scopes. The transition selects the positive gap branch.
    difference = bindings["X"] - bindings["x"]
    substitutions = {lower: bindings["x"], gap: difference}
    values = {name: value.xreplace(substitutions) for name, value in solved.solutions[0].items()}
    conditions = tuple(condition.xreplace(substitutions) for condition in solved.conditions[0])
    conditions += (sp.Gt(difference, 0),)
    return backend.mathematics.SolveResult(
        "conditional", (values,), solved.residuals, (conditions,), model)


def state_labels(sp, entry, step):
    ident = entry["id"]
    if ident == "atomic.hydrogen_1s2s_2013" and step["output"] in ("x", "X"):
        return {"j": sp.Rational(1, 2), "n": 1 if step["output"] == "x" else 2}
    if ident.startswith("nuclear.binding_per_nucleon."):
        return {key: entry["nuclide"][key] for key in ("A", "Z")}
    if ident == "particle.alpha.charge_radius":
        return {"A": 4}
    if ident == "atomic.ionization.he.neutral":
        return {"Z": entry["atomic_number"]}
    return {}


def in_source_symbols(sp, expression, alpha, auxiliary):
    if not expression.has(auxiliary):
        return expression
    # The positive solve variable is alpha²/(1−alpha²). For 0 < alpha < 1,
    # writing g = sqrt(1−alpha²) makes the change of variables exact.
    g = sp.Dummy("g", positive=True)
    value = expression.xreplace({auxiliary: g**-2 - 1})
    value = value.replace(lambda x: x.is_Pow and x.exp == sp.S.Half,
                          lambda x: sp.sqrt(sp.factor(x.base)))
    return sp.simplify(value).xreplace({g: sp.sqrt(1 - alpha**2)})


def audit(backend, entries):
    sp = backend.sympy
    paths = sorted(HERE.glob("*/manifest.json"))
    manifests = [(path, json.loads(path.read_text())["rows"]) for path in paths]
    backend.compile_all(sorted({(path.parent / step["source"]).resolve()
                                for path, rows in manifests for row in rows
                                if row["status"] == "expressed" for step in row["steps"]}))
    records = {}
    cache = {}
    for path, rows in manifests:
        for row in rows:
            if row["status"] != "expressed":
                continue
            outputs, steps, symbols = {}, [], {}
            expression = None
            cumulative_conditions = []
            alpha = sp.Symbol("alpha", positive=True)
            auxiliary = sp.Dummy("hydrogen_domain", positive=True)
            for step in row["steps"]:
                source = (path.parent / step["source"]).resolve()
                hydrogen = row["id"] == "atomic.hydrogen_1s2s_2013"
                ir = backend.compile(source)["scopes"][step["scope"] - 1]
                domains = {letter: dict.fromkeys(words, True)
                           for letter, words in step["domains"].items()}
                model = backend.mathematics.translate_scope(
                    ir, interpretation=step["interpretation"], assumptions=domains)
                bindings = {}
                fixed_labels = {}
                labels = state_labels(sp, entries[row["id"]], step)
                for letter, binding in step["bindings"].items():
                    provenance = binding["provenance"]
                    if provenance == "chained":
                        _, earlier = parse_exact(binding["value"])
                        bindings[letter] = outputs[earlier]
                    elif provenance == "mathematical-constant":
                        kind, payload = parse_exact(binding["value"])
                        if kind == "number":
                            bindings[letter] = sp.Rational(payload.numerator, payload.denominator)
                        else:
                            bindings[letter] = {"pi": sp.pi, "e": sp.E}[kind]
                    elif letter in labels:
                        value = sp.sympify(labels[letter])
                        if provenance != "row-parameter" or sp.Rational(binding["value"]) != value:
                            raise SetupError(f"{row['id']}: manifest and observable disagree on {letter}")
                        bindings[letter] = value
                        fixed_labels[letter] = str(value)
                    else:
                        identity = (provenance, binding["what"])
                        if identity not in symbols:
                            if hydrogen:
                                name = {"a": "alpha",
                                        "m": "electron_rest_energy", "p": "proton_rest_energy",
                                        "h": "planck_constant"}[letter]
                                symbols[identity] = sp.Symbol(name, positive=True)
                            else:
                                name = f"input_{len(symbols) + 1}_{letter}"
                                symbols[identity] = sp.Symbol(name, **model.assumptions[letter])
                        parameter = symbols[identity]
                        bindings[letter] = (sp.sqrt(auxiliary / (1 + auxiliary))
                                            if hydrogen and letter == "a" else parameter)
                        if hydrogen and letter == "a" and not cumulative_conditions:
                            cumulative_conditions.extend((sp.Gt(alpha, 0, evaluate=False), sp.Lt(alpha, 1)))
                key = (source, step["scope"], step["interpretation"],
                       tuple((name, tuple(sorted(conditions))) for name, conditions in sorted(domains.items())),
                       tuple(sorted(bindings.items())))
                if key not in cache:
                    try:
                        if hydrogen:
                            cache[key] = with_deadline(8, lambda: solve_hydrogen_step(backend, model, bindings))
                        else:
                            cache[key] = with_deadline(8, lambda: backend.mathematics.solve_scope(
                                ir, inputs=bindings, assumptions=domains,
                                interpretation=step["interpretation"]))
                    except StepTimeout:
                        cache[key] = None
                solved = cache[key]
                output = step["output"]
                result = {"source": str(source.relative_to(REPO)), "scope": step["scope"],
                          "status": solved.status if solved else "timeout", "output": output}
                if fixed_labels:
                    result["state_labels"] = fixed_labels
                if solved:
                    branches = []
                    for solution, residuals, conditions in zip(
                            solved.solutions, solved.residuals, solved.conditions):
                        if output in solution:
                            displayed = in_source_symbols(sp, solution[output], alpha, auxiliary)
                            branch_conditions = list(dict.fromkeys(cumulative_conditions + [
                                in_source_symbols(sp, c, alpha, auxiliary) for c in conditions]))
                            branches.append({"value": str(displayed),
                                             "conditions": list(map(str, branch_conditions)),
                                             "residuals": unchecked_residuals(sp, residuals, step["interpretation"])})
                    result["branches"] = branches
                steps.append(result)
                if (not solved or len(solved.solutions) != 1 or output not in solved.solutions[0]
                        or solved.status in ("inconsistent", "underdetermined")
                        or sp.false in branch_conditions or result["branches"][0]["residuals"]):
                    break
                cumulative_conditions = branch_conditions
                if cumulative_conditions:
                    result["status"] = "conditional"
                elif result["status"] == "unresolved":
                    result["status"] = "verified symbolically"
                outputs[output] = solved.solutions[0][output]
            else:
                expression = in_source_symbols(sp, outputs[output], alpha, auxiliary)
            dependencies = None if expression is None else expression.free_symbols.union(
                *(c.free_symbols for c in cumulative_conditions))
            records[row["id"]] = {
                "manifest": str(path.relative_to(REPO)), "steps": steps,
                "expression": str(expression) if expression is not None else None,
                "conditions": list(map(str, cumulative_conditions)),
                "free_inputs": [{"symbol": str(symbol), "dependency": meaning, "provenance": provenance}
                                for (provenance, meaning), symbol in symbols.items()
                                if dependencies is None or symbol in dependencies],
                "equation": row["formula"],
            }
    return records
