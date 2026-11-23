"""Audit the electroweak, flavour, neutrino and QED observations."""

from pathlib import Path

from alpha_zero import spin_projection_alpha
from run import SetupError


ROOT = Path(__file__).resolve().parents[4]
CANONICAL = "n/experiments/physics/canonical/electroweak"
SUITE = "n/experiments/physics/ToE/src/suite"
MODEL = "n/experiments/physics/ToE/src/MODEL.md"
STANDARD_MODEL = "n/experiments/physics/ToE/src/STANDARD-MODEL.md"


def _record(source, model, reason=None, *, formula=None, parameters=(), **details):
    return {"source": source, "model": model, "reason": reason, "formula": formula,
            "parameters": list(parameters), "value": None, **details}


def _ckm_norm(backend):
    source = f"{CANONICAL}/ckm_first_row.n"
    scope, = backend.compile(ROOT / source)["scopes"]
    value = None
    for coordinate in "abcd":
        # These four domains cover every quaternion on which rotation is defined.
        result = backend.mathematics.solve_scope(
            scope, inputs="abcd", assumptions={coordinate: {"nonzero": True}})
        if (result.status != "solved" or len(result.solutions) != 1
                or result.conditions != ((),) or any(result.residuals[0])):
            raise SetupError(f"{source}: unverified rotation on the domain {coordinate} ≠ 0")
        branch = result.solutions[0]["u"]
        if (branch.free_symbols or not branch.is_finite or not branch.is_real
                or (value is not None and value != branch)):
            raise SetupError(f"{source}: the row norm is not constant across all rotations")
        value = branch
    return _record(
        source, "Three-generation unitary mixing", formula="|V_ud|² + |V_us|² + |V_ub|²",
        value=value, engine="canonical N",
        assumptions=[
            "The historical mixing model represents generations by a rotation of three axes.",
            "The three-generation Standard Model separately has the same norm by CKM unitarity.",
        ])


def _width(backend, source, index, output, names):
    sp = backend.sympy
    scope = backend.compile(ROOT / source)["scopes"][index]
    result = backend.mathematics.solve_scope(
        scope, inputs={**dict.fromkeys(names), "p": sp.pi},
        assumptions={name: {"positive": True} for name in names})
    if len(result.solutions) != 1 or output not in result.solutions[0]:
        raise SetupError(f"{source} scope {index + 1}: no unique symbolic {output}")
    # Factor out the positive masses and strengths. Each remaining width
    # factor is a quadratic in the mixing angle.
    arguments = []
    for condition in result.conditions[0]:
        if not isinstance(condition, sp.StrictGreaterThan):
            raise SetupError(f"{source} scope {index + 1}: unverified condition {condition}")
        arguments.append(condition.lhs - condition.rhs)
    for residual in result.residuals[0]:
        arguments.extend(term.args[0] for term in residual.atoms(sp.log))
    for argument in set(arguments):
        for factor in sp.Mul.make_args(sp.factor(argument)):
            if factor.is_positive is True:
                continue
            variables = tuple(factor.free_symbols)
            if len(variables) != 1 or sp.reduce_inequalities([factor <= 0], variables[0]) != sp.false:
                raise SetupError(f"{source} scope {index + 1}: unverified positive factor {factor}")
    # With all logarithms real, exp(residual) = 1 forces residual = 0.
    if any(residual != 0 and sp.simplify(sp.exp(residual)) != 1
           for residual in result.residuals[0]):
        raise SetupError(f"{source} scope {index + 1}: unchecked symbolic {output}")
    expression = result.solutions[0][output]
    parameters = {result.model.symbols[name]: sp.Symbol(label, positive=True)
                  for name, label in names.items()}
    return expression.xreplace(parameters)


def _width_records(backend, entries):
    def z(names):
        return {"G": "G_F", "M": "M_Z", **names}

    specs = {
        "weak.w.width": ("w_width.n", 0, "W", {"G": "G_F", "M": "M_W", "α": "alpha_s"}),
        "weak.z.invisible_width_lep2006": ("z_widths.n", 0, "I", z({})),
        "weak.z.leptonic_width_lep2006": ("z_widths.n", 1, "L", z({"w": "sin2_theta_W"})),
        "weak.z.hadronic_width_lep2006": ("z_widths.n", 2, "H", z({"w": "sin2_theta_W", "α": "alpha_s"})),
        "weak.z.width": ("z_widths.n", 3, "Z", z({"w": "sin2_theta_W", "α": "alpha_s"})),
    }
    records = {}
    for ident, (file, index, output, names) in specs.items():
        if ident not in entries:
            continue
        source = f"{CANONICAL}/{file}"
        expression = _width(backend, source, index, output, names)
        parameters = sorted(map(str, expression.free_symbols))
        records[ident] = _record(
            source, "Historical weak-flip width model",
            "The width equation requires " + ", ".join(parameters) + "." if parameters else None,
            formula=str(expression), parameters=parameters, engine="canonical N",
            value=None if parameters else expression,
            assumptions=["Tree-level weak channels with the historical leading QCD correction "
                         "on quark channels."])
    return records


def audit(backend, entries):
    """Return parameter-free consequences and open readouts for all owned areas."""
    records = {
        "weak.neutron_lifetime_beam_minus_bottle": _record(
            f"{SUITE}/layers.py", "Historical neutron weak flip",
            "The source computes one beta-decay lifetime using G_F, V_ud and g_A. "
            "It gives no equation for the difference between the two methods.",
            formula="tau_beam − tau_bottle"),
        "cp.electron_edm_abs_hff_2023": _record(
            STANDARD_MODEL, "Historical charged-lepton lock",
            "The loop model supplies a magnetic moment. It has no CP-odd electron dipole operator or coefficient."),
        "weak.fermi_constant": _record(
            f"{SUITE}/to_checker.py", "Historical weak flip",
            "The weak flip specifies charge and chirality changes. It supplies the rate normalization G_F as an input."),
        "weak.sin2theta_msbar_mz": _record(
            f"{SUITE}/to_checker.py", "Historical weak flip",
            "The weak-width calculation supplies this angle as an input.",
            parameters=["sin2_theta_W"]),
        "higgs.vev_fermi": _record(
            "n/experiments/physics/scorer/scripts/import_constants.py", "Fermi-definition identity",
            "The Fermi-definition equation requires a numerical G_F.",
            formula="1/sqrt(sqrt(2)*G_F)", parameters=["G_F"]),
        "weak.w.mass": _record(
            STANDARD_MODEL, "Historical weak-carrier model",
            "The weak flip fixes the channel structure and leaves the W rest-energy scale open."),
        "weak.z.mass": _record(
            STANDARD_MODEL, "Historical weak-carrier model",
            "The neutral weak carrier has no mass-setting relation in the model. Its mass is supplied to the width formulas."),
        "higgs.mass": _record(
            STANDARD_MODEL, "Historical Higgs lock",
            "A spin-zero assignment does not set a rest energy. The model has no equation fixing the Higgs mass scale."),
        "higgs.width": _record(
            STANDARD_MODEL, "Historical Higgs lock",
            "No Higgs transition strengths or decay amplitudes are specified. A spin assignment cannot determine a width."),
        "em.alpha_zero": _record(
            f"{SUITE}/corrections.py", "Combinatorial hierarchy with electron-loop correction",
            "The source tests two scales for the electron-loop correction and selects neither. "
            "The uncorrected estimate 1/137 was tested separately and missed the measurement.",
            formula=f"1/alpha(0) = {sum(_hierarchy_counts())} + (2/pi) integral_0^1 "
                    "x*(1-x)*log(1 + (Q_star/m_e)^2*x*(1-x)) dx",
            parameters=["Q_star/m_e"],
            assumptions=["The bare inverse strength equals the hierarchy count at momentum Q_star."]),
        "em.delta_alpha_had5_mz": _record(
            f"{SUITE}/corrections.py", "Historical vacuum-polarization model",
            "The running calculation uses an electron-loop correction. The five-flavour hadronic "
            "spectral contribution and its normalization at the Z mass are undetermined.",
            parameters=["hadronic spectral density", "M_Z", "alpha(0)"]),
        "qed.orthopositronium_decay_rate.kataoka2009": _record(
            STANDARD_MODEL, "Historical charged-lepton lock",
            "The triplet bound-state exchange and annihilation amplitudes, electromagnetic coupling "
            "and absolute rate scale are undetermined."),
        "atomic.hydrogen_lamb_shift_2019": _record(
            f"{SUITE}/lamb.py", "Historical Lamb-shift estimate",
            "The model evaluates the leading 2S Lamb contribution with supplied inputs. "
            "The observed interval also requires the 2P contribution and hyperfine structure.",
            formula="leading ΔE(nS) = 4 α^5 m_e c^2 log(m_e c^2/k_0)/(3 π n^3)",
            parameters=["alpha(0)", "m_e", "h", "Bethe logarithm", "hyperfine splitting"]),
        "atomic.hydrogen_ground_hyperfine_1970": _record(
            STANDARD_MODEL, "Historical hydrogen lock",
            "The orbit equations need the electron–proton spin interaction and proton structure "
            "to determine an absolute ground-state hyperfine frequency.",
            parameters=["alpha(0)", "electron and proton masses", "proton magnetic response",
                        "bound-state radiative and proton-structure corrections"]),
    }
    for coordinate, description in {
        "lambda": "the leading mixing angle",
        "A": "the second mixing-angle scale",
        "rho_bar": "the real part of the unitarity-triangle apex",
        "eta_bar": "the imaginary part of the unitarity-triangle apex",
    }.items():
        records[f"ckm.{coordinate}"] = _record(
            f"{CANONICAL}/ckm_first_row.n", "Historical generation rotation",
            f"The first-row norm is fixed for every rotation. The model leaves {description} "
            "unselected and gives no complete map to the complex CKM entries.")
    for coordinate, basis_pair in {
        "theta12": "1–2 rotation",
        "theta23": "2–3 rotation",
        "theta13": "1–3 rotation",
        "delta_cp": "complex CP phase",
    }.items():
        records[f"pmns.no.{coordinate}"] = _record(
            f"{SUITE}/particles.py", "Historical neutrino oscillation clock",
            f"The clock supplies an oscillation phase for given masses. Its equation gives "
            f"no value for the {basis_pair} of the flavour-to-mass mixing matrix.")
    for number in (2, 3):
        records[f"pmns.no.delta_m{number}1_squared"] = _record(
            f"{SUITE}/masses.py", "Historical neutrino equal-split model",
            "The equal-split calculation uses the measured splittings to solve for an absolute mass. "
            "It does not select the input splittings or their mass scale.",
            formula=f"m_{number}² − m_1²", parameters=["neutrino masses"])
    for ident, lepton in {
        "qed.electron_anomaly_rb2020_history": "electron",
        "qed.muon_anomaly_2021_history": "muon",
        "qed.muon_anomaly_2025": "muon",
    }.items():
        records[ident] = _record(
            f"{SUITE}/g_factor.py", "Historical magnetic-moment lock",
            f"With a constant central pull (n = 1), the circular lock gives g = 2. The model leaves the wobble dynamics "
            f"that determine the {lepton}'s anomaly open."
            + (" It supplies no hadronic vacuum-polarization or light-by-light contribution."
               if lepton == "muon" else ""),
            formula="g_circular = (n + 1)/n for a central potential proportional to r^n",
            parameters=["wobble and radiative corrections"])
    records.update(_width_records(backend, entries))
    if "ckm.first_row_unitarity_pdg2025" in entries:
        records["ckm.first_row_unitarity_pdg2025"] = _ckm_norm(backend)
    candidates = {ident: [record] for ident, record in records.items() if ident in entries}
    if "em.alpha_zero" in candidates:
        candidates["em.alpha_zero"].insert(0, spin_projection_alpha(backend.sympy))
    return candidates


def _hierarchy_counts():
    count, dimension = 2, 2
    while True:
        count = 2**count - 1
        dimension *= dimension
        if count > dimension:
            return
        yield count
