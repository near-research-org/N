"""Eliminate the shared liquid-drop coefficients across eligible AME rows."""

from mpmath import iv


def _weights(mass, protons, one):
    neutrons = int(mass) - protons
    pairing = ((-1)**protons + (-1)**neutrons) // 2
    a = one * int(mass)
    return [one, -a**(-one/3), -((a-2*protons)/a)**2,
            pairing*a**(-3*one/2), -protons*(protons-1)*a**(-4*one/3)]


def _select_basis(rows):
    # Pivot on the nuclide labels alone. Column scaling and orthogonalization
    # select a numerically stable minor, whose rank is verified by intervals.
    scales = [max(abs(float(value)) for value in column) for column in zip(*rows.values())]
    if any(value == 0 for value in scales):
        return []
    remaining = {ident: [float(value)/scale for value, scale in zip(weights, scales)]
                 for ident, weights in sorted(rows.items())}
    selected = []
    for _ in scales:
        choice = max(remaining, key=lambda ident: sum(x*x for x in remaining[ident]))
        direction = remaining.pop(choice)
        norm = sum(x*x for x in direction)
        if norm < 1e-22:
            return []
        selected.append(choice)
        for ident, vector in remaining.items():
            multiple = sum(x*y for x, y in zip(direction, vector))/norm
            remaining[ident] = [x-multiple*y for x, y in zip(vector, direction)]
    return selected


def add_relations(sp, entries, results):
    nuclides = {ident: entry["nuclide"] for ident, entry in entries.items()
                if ident.startswith("nuclear.binding_per_nucleon.") and entry["nuclide"]["A"] >= 12}
    if len(nuclides) < 5:
        return
    exact = {ident: _weights(n["A"], n["Z"], sp.Integer(1)) for ident, n in nuclides.items()}
    a_v, a_s, a_a, a_p, alpha, e_0 = sp.symbols("a_V a_S a_A a_P alpha E_0")
    strengths = [1000*s for s in (a_v, a_s, a_a, a_p, 3*alpha*e_0/10)]
    records = {}
    for ident, weights in exact.items():
        record, = [r for r in results[ident] if r["model"] == "nuclear liquid-drop binding"]
        # The canonical Bend solve produced the expression in this record.
        expression = sp.sympify(record["formula"])
        if sp.expand(expression - sum(w*s for w, s in zip(weights, strengths))) != 0:
            raise ValueError(f"{ident}: cross-observation weights differ from the canonical equations")
        records[ident] = record
    anchors = _select_basis(exact)
    if not anchors:
        return
    intervals = {ident: _weights(n["A"], n["Z"], iv.mpf(1)) for ident, n in nuclides.items()}
    base = iv.matrix([intervals[ident] for ident in anchors])
    det = iv.det(base)
    if 0 in det:
        raise ValueError("The liquid-drop basis determinant was not certified nonzero.")
    inverse = base**-1
    for ident, record in records.items():
        record["liquid_drop_weights"] = list(map(str, exact[ident]))
        record["liquid_drop_weight_order"] = ["volume", "surface", "asymmetry", "pairing", "Coulomb"]
        if ident in anchors:
            continue
        # y = W p; if B holds the five basis rows, y_i = w_i B^-1 y_basis.
        # The exact identity follows for every parameter vector p. All 21
        # constraints are independent because each has its own nonbasis row.
        multipliers = iv.matrix([intervals[ident]]) * inverse
        residual = multipliers*base - iv.matrix([intervals[ident]])
        if any(0 not in v for v in residual):
            raise ValueError(f"{ident}: weights fail to eliminate all five shared strengths")
        record["cross_row_constraint"] = {
            "basis": "conditional", "units": "keV/nucleon", "expected_residual": 0,
            "residual": "target binding per nucleon minus the weighted sum of the five basis bindings per nucleon",
            "basis_rows": anchors,
            "exact_weights": "w_target * B^(-1), with B formed from liquid_drop_weights on the basis rows in the stated order",
            "weights_approx": [float(v.mid) for v in multipliers],
            "basis_determinant_enclosure": str(det),
            "assumptions": ["The same five liquid-drop strengths apply to all A >= 12 nuclei.",
                            "The source applies the liquid-drop expression to AME atomic-mass binding per nucleon."],
        }
    alpha_radius = "particle.alpha.charge_radius"
    if alpha_radius in results and "em.alpha_zero" in entries:
        sphere, = [record for record in results[alpha_radius] if record["model"] == "uniform alpha charge sphere"]
        # The fifth inferred strength is a_C in keV. Multiply by the rms
        # radius and divide by alpha*hbar*c, also in keV fm: E_0 cancels.
        hc = sp.Symbol("hbar_c")
        rms = sp.sympify(sphere["formula"])
        ratio = sp.simplify(rms*(3*alpha*e_0/10)/(alpha*hc))
        expected = sp.Rational(3,5)**sp.Rational(3,2)*sp.Integer(4)**sp.Rational(1,3)
        if sp.simplify(ratio-expected) != 0:
            raise ValueError("The charge-radius/Coulomb-coefficient relation differs from the canonical radius.")
        sphere["cross_row_constraint"] = {
            "basis": "conditional", "units": "1", "expected_ratio": str(ratio),
            "expected_ratio_approx": float(ratio),
            "observable": "[(Coulomb row of B^-1) * basis bindings in keV] * alpha-particle radius in fm / (alpha(0)*hbar*c in keV fm)",
            "basis_rows": anchors, "coulomb_weights_approx": [float(inverse[4,j].mid) for j in range(5)],
            "rows": anchors + [alpha_radius, "em.alpha_zero"],
            "assumptions": ["The same contact radius controls the uniform alpha charge sphere and liquid-drop charge energy.",
                            "The five nuclide energies obey the shared liquid-drop equation."],
        }
