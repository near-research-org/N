"""Conservative empirical scoring. No third-party runtime dependencies."""
from collections import Counter, defaultdict
import json
import math
from pathlib import Path

STATUSES = {"derived", "input", "open"}
KINDS = {"measurement", "upper_limit", "lower_limit", "unmeasured"}
VERDICTS = ("pass", "pass with input", "partial", "fail", "open")


class ValidationError(ValueError):
    pass


def number(value, name, nonnegative=False):
    try:
        finite = math.isfinite(value) if isinstance(value, (int, float)) else False
    except OverflowError:
        finite = False
    if isinstance(value, bool) or not finite:
        raise ValidationError(f"{name}: expected a finite number")
    if nonnegative and value < 0:
        raise ValidationError(f"{name}: must be nonnegative")
    return float(value)


def errors(value, name):
    """Return negative/positive one-sigma errors; None means unknown, not zero."""
    if value is None:
        return None
    if isinstance(value, dict):
        if not {"minus", "plus"} <= value.keys():
            raise ValidationError(f"{name}: asymmetric errors need minus and plus")
        return (number(value["minus"], name, True), number(value["plus"], name, True))
    val = number(value, name, True)
    return val, val


def source(value, name):
    if not isinstance(value, dict) or not all(value.get(k) for k in ("citation", "year", "url")):
        raise ValidationError(f"{name}: source needs citation, year and url")
    if not isinstance(value["citation"], str) or not value["citation"].strip():
        raise ValidationError(f"{name}: source citation must be a nonempty string")
    if isinstance(value["year"], bool) or not isinstance(value["year"], int) or value["year"] <= 0:
        raise ValidationError(f"{name}: source year must be a positive integer")
    if not isinstance(value["url"], str) or not value["url"].startswith(("https://", "http://")):
        raise ValidationError(f"{name}: source URL must be http(s)")


def string_list(value, name):
    if not isinstance(value, list) or any(not isinstance(x, str) or not x for x in value):
        raise ValidationError(f"{name}: expected list of nonempty strings")
    if len(value) != len(set(value)):
        raise ValidationError(f"{name}: duplicate IDs")


def validate_domain(domain, ident):
    if not isinstance(domain, dict) or not domain or set(domain) - {"minimum", "maximum"}:
        raise ValidationError(f"{ident}: physical_domain needs minimum and/or maximum")
    for bound, value in domain.items():
        number(value, f"{ident}.physical_domain.{bound}")
    if "minimum" in domain and "maximum" in domain and domain["minimum"] > domain["maximum"]:
        raise ValidationError(f"{ident}: physical_domain minimum exceeds maximum")


def check_domain(value, domain, ident):
    if value is None or domain is None:
        return
    if (("minimum" in domain and value < domain["minimum"])
            or ("maximum" in domain and value > domain["maximum"])):
        raise ValidationError(f"{ident}: value is outside the encoded quantity's physical_domain")


def validate_reported_errors(obj, ident):
    """Preserve intervals without silently turning them into standard deviations."""
    for key in ('reported_interval', 'reported_uncertainty'):
        if key not in obj:
            continue
        item = obj[key]
        if not isinstance(item, dict) or not isinstance(item.get('kind'), str) or not item['kind']:
            raise ValidationError(f'{ident}.{key}: needs a description of the error convention')
        if key == 'reported_interval':
            for bound in ('minimum', 'maximum'):
                number(item.get(bound), f'{ident}.{key}.{bound}')
            if item['minimum'] > item['maximum']:
                raise ValidationError(f'{ident}.{key}: minimum exceeds maximum')
        else:
            for side in ('minus', 'plus'):
                number(item.get(side), f'{ident}.{key}.{side}', True)


def validate_prediction(pred, ident, units=None, domain=None):
    if not isinstance(pred, dict) or pred.get("status") not in STATUSES:
        raise ValidationError(f"{ident}: status must be derived, input or open")
    if "uncertainty" not in pred:
        raise ValidationError(f"{ident}: uncertainty is required (null means unknown)")
    errors(pred["uncertainty"], f"{ident}.uncertainty")
    if pred.get("value") is not None:
        number(pred["value"], f"{ident}.value")
        check_domain(pred["value"], domain, ident)
    elif pred["status"] != "open":
        raise ValidationError(f"{ident}: non-open predictions need a numeric value")
    if "units" in pred and units is not None and pred["units"] != units:
        raise ValidationError(f"{ident}: prediction units must be {units!r}")
    if "input_ids" in pred:
        string_list(pred["input_ids"], f"{ident}.input_ids")
    if "source" in pred:
        source(pred["source"], f"{ident}.source")
    validate_reported_errors(pred, ident)


def cholesky(matrix):
    n = len(matrix)
    result = [[0.0] * n for _ in range(n)]
    for i in range(n):
        for j in range(i + 1):
            v = matrix[i][j] - sum(result[i][k] * result[j][k] for k in range(j))
            if i == j:
                if v <= 0:
                    raise ValidationError("covariance must be positive definite")
                result[i][j] = math.sqrt(v)
            else:
                result[i][j] = v / result[j][j]
    return result


def validate_prediction_psd(matrix):
    """Allow rank-deficient prediction covariance at floating-point precision.

    Shape, finite elements and symmetry have already been checked by
    validate_groups. Normalize positive-variance coordinates before a diagonally
    pivoted Schur-complement test so changing units does not change the tolerance.
    Use the same lower-triangle convention as the scoring Cholesky; averaging
    tolerance-level asymmetry here could validate a different matrix downstream.
    Zero-variance coordinates must have exactly zero cross-covariance. The final
    measurement-plus-prediction covariance still needs an ordinary PD Cholesky.
    """
    n = len(matrix)
    if any(matrix[i][i] < 0 for i in range(n)):
        raise ValidationError("prediction covariance must be positive semidefinite")
    active = [i for i in range(n) if matrix[i][i] > 0]
    for i in range(n):
        if matrix[i][i] == 0 and any(matrix[i][j] != 0 or matrix[j][i] != 0 for j in range(n)):
            raise ValidationError("prediction covariance with zero variance must have zero cross-covariance")
    if not active:
        return
    size = len(active)
    tolerance = 64 * math.ulp(1.0) * size
    scales = [math.sqrt(matrix[i][i]) for i in active]
    residual_matrix = [[0.0] * size for _ in range(size)]
    for i, row_id in enumerate(active):
        residual_matrix[i][i] = 1.0
        for j in range(i):
            col_id = active[j]
            forward = matrix[row_id][col_id] / scales[i] / scales[j]
            if not math.isfinite(forward) or abs(forward) > 1 + tolerance:
                raise ValidationError("prediction covariance must be positive semidefinite")
            residual_matrix[i][j] = residual_matrix[j][i] = forward
    for k in range(size):
        if any(residual_matrix[i][i] < -tolerance for i in range(k, size)):
            raise ValidationError("prediction covariance must be positive semidefinite")
        pivot = max(range(k, size), key=lambda i: residual_matrix[i][i])
        diagonal = residual_matrix[pivot][pivot]
        if diagonal <= tolerance:
            # Entrywise small errors can conceal a collective negative mode.
            # A diagonal shift tests the remaining eigenvalues against tolerance
            # while retaining valid tiny, rank-deficient positive covariance.
            shifted = [[residual_matrix[i][j] + (tolerance if i == j else 0)
                        for j in range(k, size)] for i in range(k, size)]
            try:
                cholesky(shifted)
            except ValidationError as error:
                raise ValidationError("prediction covariance must be positive semidefinite") from error
            return
        if pivot != k:
            residual_matrix[k], residual_matrix[pivot] = residual_matrix[pivot], residual_matrix[k]
            for row in residual_matrix:
                row[k], row[pivot] = row[pivot], row[k]
        for i in range(k + 1, size):
            for j in range(k + 1, i + 1):
                value = residual_matrix[i][j] - residual_matrix[i][k] * residual_matrix[j][k] / diagonal
                if not math.isfinite(value):
                    raise ValidationError("prediction covariance PSD arithmetic exceeds finite precision")
                residual_matrix[i][j] = residual_matrix[j][i] = value


def quadratic(residual, matrix):
    lower = cholesky(matrix)
    solved = []
    for i, val in enumerate(residual):
        solved.append((val - sum(lower[i][k] * solved[k] for k in range(i))) / lower[i][i])
    return number(sum(x * x for x in solved), 'joint chi-square', True)


def gaussian_component(chi2, log_normalization, units):
    """Normalized Gaussian density in the stated catalogue coordinates.

    The normalization is model dependent when prediction covariance changes.
    Its absolute value depends on units; same-data differences use identical units.
    """
    return {'minus2_loglike': number(chi2 + log_normalization, 'Gaussian minus2_loglike'),
            'log_normalization': number(log_normalization, 'Gaussian log normalization'),
            'density_units': units,
            'normalization': 'chi-square + log(det(2*pi*combined_covariance)); density in catalogue units'}


def validate_groups(groups, entries, prediction=False):
    if not isinstance(groups, list):
        raise ValidationError("covariance_groups must be a list")
    seen, members = set(), set()
    for group in groups:
        if not isinstance(group, dict):
            raise ValidationError("covariance groups must be objects")
        ident = group.get("id")
        if not isinstance(ident, str) or not ident or ident in seen:
            raise ValidationError("covariance group IDs must be unique nonempty strings")
        seen.add(ident)
        ids = group.get("ids")
        string_list(ids, f"covariance {ident}.ids")
        if not ids or set(ids) - entries.keys() or members.intersection(ids):
            raise ValidationError(f"covariance {ident}: empty, unknown or multiply grouped IDs")
        members.update(ids)
        matrix = group.get("matrix")
        if not isinstance(matrix, list) or len(matrix) != len(ids):
            raise ValidationError(f"covariance {ident}: matrix shape")
        for i, row in enumerate(matrix):
            if not isinstance(row, list) or len(row) != len(ids):
                raise ValidationError(f"covariance {ident}: matrix shape")
            for value in row:
                number(value, f"covariance {ident}")
        for i in range(len(ids)):
            for j in range(len(ids)):
                if not math.isclose(matrix[i][j], matrix[j][i], rel_tol=1e-10, abs_tol=0):
                    raise ValidationError(f"covariance {ident}: matrix must be symmetric")
            obj = entries[ids[i]]
            if not prediction and obj.get("kind", "measurement") != "measurement":
                raise ValidationError(f"covariance {ident}: only Gaussian measurements supported")
            err = errors(obj.get("uncertainty"), ids[i])
            if err is None or err[0] != err[1]:
                raise ValidationError(f"covariance {ident}: symmetric known errors required")
            variance = number(err[0] * err[0], f'covariance {ident}: declared variance', True)
            if not math.isclose(matrix[i][i], variance, rel_tol=1e-6, abs_tol=0):
                raise ValidationError(f"covariance {ident}: diagonal disagrees with uncertainty")
            if not prediction and obj.get("likelihood_group") not in (None, ident):
                raise ValidationError(f"covariance {ident}: mismatched likelihood_group")
        if prediction:
            validate_prediction_psd(matrix)
        else:
            cholesky(matrix)


def validate_catalogue(catalogue):
    if (not isinstance(catalogue, dict) or type(catalogue.get("schema_version")) is not int
            or catalogue.get("schema_version") != 1 or not isinstance(catalogue.get("entries"), list)):
        raise ValidationError("catalogue requires schema_version 1 and entries list")
    entries = {}
    for entry in catalogue["entries"]:
        if not isinstance(entry, dict):
            raise ValidationError("catalogue entries must be objects")
        ident = entry.get("id")
        if not isinstance(ident, str) or not ident or ident in entries:
            raise ValidationError(f"duplicate or invalid catalogue ID: {ident!r}")
        prerequisites = entry.get("prerequisites", [])
        string_list(prerequisites, f"{ident}.prerequisites")
        if set(prerequisites) - entries.keys():
            raise ValidationError(f"{ident}: prerequisite observations must appear earlier in the suite")
        entries[ident] = entry
        for key in ("area", "quantity", "units", "tests"):
            if not isinstance(entry.get(key), str) or not entry[key]:
                raise ValidationError(f"{ident}: missing {key}")
        if entry.get("part") not in ("A", "B", "C"):
            raise ValidationError(f"{ident}: invalid part")
        kind = entry.get("kind", "measurement")
        if kind not in KINDS:
            raise ValidationError(f"{ident}: invalid kind")
        if "period" in entry:
            period = number(entry["period"], f"{ident}.period")
            if period <= 0 or kind != "measurement":
                raise ValidationError(f"{ident}: period must be positive and applies only to measurements")
        if "likelihood_group" in entry and (not isinstance(entry["likelihood_group"], str) or not entry["likelihood_group"]):
            raise ValidationError(f"{ident}: likelihood_group must be a nonempty string")
        if "physical_domain" in entry:
            validate_domain(entry["physical_domain"], ident)
        if entry.get("value") is None:
            if kind != "unmeasured":
                raise ValidationError(f"{ident}: missing measured value")
        else:
            number(entry["value"], f"{ident}.value")
            check_domain(entry["value"], entry.get("physical_domain"), ident)
        if "uncertainty" not in entry:
            raise ValidationError(f"{ident}: missing uncertainty")
        errors(entry["uncertainty"], f"{ident}.uncertainty")
        validate_reported_errors(entry, ident)
        source(entry.get("source"), ident)
        validate_prediction(entry.get("reference"), f"{ident}.reference", entry["units"], entry.get("physical_domain"))
        source(entry["reference"].get("source"), f"{ident}.reference")
        string_list(entry.get("correlated_with"), f"{ident}.correlated_with")
        if "confidence_level" in entry and entry["confidence_level"] is not None:
            level = number(entry["confidence_level"], ident)
            if not 0 < level < 1:
                raise ValidationError(f"{ident}: confidence level must lie between 0 and 1")
    for ident, entry in entries.items():
        if set(entry["correlated_with"]) - entries.keys() or ident in entry["correlated_with"]:
            raise ValidationError(f"{ident}: invalid correlation IDs")
    validate_groups(catalogue.get("covariance_groups", []), entries)
    return entries


def load_catalogue(path):
    path = Path(path)
    files = sorted(path.glob("*.json")) if path.is_dir() else [path]
    if not files:
        raise ValidationError(f"no catalogue JSON files in {path}")
    combined = {"schema_version": 1, "entries": [], "covariance_groups": []}
    for file in files:
        doc = read_json(file)
        if not isinstance(doc, dict) or type(doc.get("schema_version")) is not int or doc.get("schema_version") != 1:
            raise ValidationError(f"{file}: unsupported schema version")
        if not isinstance(doc.get("entries"), list) or not isinstance(doc.get("covariance_groups", []), list):
            raise ValidationError(f"{file}: entries and covariance_groups must be lists")
        combined["entries"].extend(doc["entries"])
        combined["covariance_groups"].extend(doc.get("covariance_groups", []))
    validate_catalogue(combined)
    return combined


def read_json(path):
    def unique(pairs):
        obj = {}
        for key, value in pairs:
            if key in obj:
                raise ValidationError(f"duplicate JSON key {key!r} in {path}")
            obj[key] = value
        return obj
    with open(path, encoding="utf-8") as handle:
        return json.load(handle, object_pairs_hook=unique)


def residual(entry, prediction):
    """Shortest signed circular difference, with the half-period tie negative."""
    if "period" in entry:
        period = entry["period"]
        # Reduce before subtracting so finite large inputs do not overflow.
        delta = prediction["value"] % period - entry["value"] % period
        half = period / 2
        if delta >= half:
            delta -= period
        elif delta < -half:
            delta += period
    else:
        delta = prediction["value"] - entry["value"]
    if not math.isfinite(delta):
        raise ValidationError(f"{entry['id']}: residual overflow")
    return delta


def score_entry(entry, pred):
    row = {"id": entry["id"], "status": pred["status"], "prediction": pred,
           "verdict": "open", "pull": None, "chi2": None, "included_in_chi2": False,
           "reason": "No prediction supplied.", "warnings": []}
    if pred["status"] == "open":
        row["reason"] = pred.get("note") or "No prediction supplied."
        return row
    kind, obs, val = entry.get("kind", "measurement"), entry.get("value"), pred["value"]
    if kind == "unmeasured":
        row.update(verdict="partial", reason="No measured value to compare.")
        return row
    pe, oe = errors(pred["uncertainty"], entry["id"]), errors(entry["uncertainty"], entry["id"])
    if kind in ("upper_limit", "lower_limit"):
        compatible = val <= obs if kind == "upper_limit" else val >= obs
        row["bound_compatible"] = compatible
        # A confidence bound is not a likelihood and does not test a central value.
        row.update(verdict="partial", reason=("Central prediction is compatible with" if compatible else "Central prediction is outside") + " the published bound; no likelihood supplied.")
        return row
    if oe is None or pe is None:
        row.update(verdict="partial", reason="Measurement or prediction uncertainty is unknown; no calibrated pull.")
        return row
    delta = residual(entry, pred)
    if "period" in entry:
        row["warnings"].append(
            f"Circular residual wrapped to [-period/2, period/2), period={entry['period']}; "
            "local Gaussian approximation, not the full periodic likelihood.")
    sigma = math.hypot(oe[1] if delta >= 0 else oe[0], pe[0] if delta >= 0 else pe[1])
    number(sigma, f"{entry['id']}: combined uncertainty")
    if sigma == 0:
        row.update(verdict="partial", reason="Zero combined uncertainty; no statistical score.")
        return row
    pull = delta / sigma
    number(pull, f"{entry['id']}: pull")
    verdict = "pass" if abs(pull) <= 2 else "partial" if abs(pull) <= 5 else "fail"
    if verdict == "pass" and pred["status"] == "input":
        verdict = "pass with input"
    row.update(pull=pull, verdict=verdict, reason="Marginal Gaussian comparison (pass ≤2σ; partial ≤5σ; fail >5σ).")
    if oe[0] == oe[1] and pe[0] == pe[1] and 'period' not in entry:
        row['gaussian_log_normalization'] = 2 * math.log(sigma) + math.log(2 * math.pi)
    if oe[0] != oe[1] or pe[0] != pe[1]:
        row["warnings"].append("Asymmetric errors use the side toward the other central value; local Gaussian approximation.")
    return row


def _score(catalogue, predictions):
    entries = validate_catalogue(catalogue)
    pred_groups = []
    if not isinstance(predictions, dict):
        raise ValidationError("predictions must be an ID-to-prediction object")
    if "predictions" in predictions:
        pred_groups = predictions.get("covariance_groups", [])
        predictions = predictions["predictions"]
    if not isinstance(predictions, dict):
        raise ValidationError("predictions must be an ID-to-prediction object")
    unknown = set(predictions) - entries.keys()
    if unknown:
        raise ValidationError(f"unknown prediction IDs: {', '.join(sorted(unknown))}")
    for ident, pred in predictions.items():
        validate_prediction(pred, ident, entries[ident]["units"], entries[ident].get("physical_domain"))
    validate_groups(pred_groups, predictions, prediction=True)
    rows = {}
    inputs = set()
    for ident, entry in entries.items():
        pred = predictions.get(ident, {"value": None, "uncertainty": None, "status": "open", "note": "No prediction supplied."})
        rows[ident] = score_entry(entry, pred)
        if pred["status"] != "open":
            inputs.update(pred.get("input_ids", []))
        if pred["status"] == "input":
            inputs.update(pred.get("input_ids") or [ident])
    # Make correlation declarations undirected, including incoming-only edges.
    neighbors = {ident: set(entry["correlated_with"]) for ident, entry in entries.items()}
    for ident in entries:
        for other in list(neighbors[ident]):
            neighbors[other].add(ident)
    groups = catalogue.get("covariance_groups", [])
    grouped = {ident for g in groups for ident in g["ids"]}
    pred_grouped = {ident for g in pred_groups for ident in g["ids"]}
    components, exclusions = [], {}
    for group in groups:
        ids, reason = group["ids"], None
        idset = set(ids)
        if any(neighbors[ident] - idset for ident in ids):
            reason = "Unresolved correlations outside covariance group."
        if any(rows[ident]["status"] != "derived" or rows[ident]["pull"] is None for ident in ids):
            reason = "Joint covariance requires derived predictions with known errors for every member."
        pgs = [g for g in pred_groups if set(g["ids"]) & idset]
        if any(set(g["ids"]) - idset for g in pgs):
            reason = "Prediction covariance extends outside measurement group."
        if any((lambda e: e is not None and e[0] != e[1])(errors(rows[i]["prediction"]["uncertainty"], i)) for i in ids):
            reason = "Asymmetric prediction uncertainty is not a Gaussian covariance."
        if reason:
            exclusions.update({ident: reason for ident in ids})
            continue
        covariance = [list(row) for row in group["matrix"]]
        for i, ident in enumerate(ids):
            if ident not in pred_grouped:
                covariance[i][i] += errors(rows[ident]["prediction"]["uncertainty"], ident)[0] ** 2
        for pg in pgs:
            for i, a in enumerate(pg["ids"]):
                for j, b in enumerate(pg["ids"]):
                    covariance[ids.index(a)][ids.index(b)] += pg["matrix"][i][j]
        for row in covariance:
            for item in row:
                number(item, 'combined covariance')
        value = quadratic([residual(entries[i], predictions[i]) for i in ids], covariance)
        areas = sorted({entries[i]["area"] for i in ids})
        component = {"id": group["id"], "ids": ids, "areas": areas, "chi2": value, "method": "joint Gaussian covariance"}
        if not any('period' in entries[i] for i in ids):
            lower = cholesky(covariance)
            normalization = len(ids) * math.log(2 * math.pi) + 2 * sum(math.log(lower[i][i]) for i in range(len(ids)))
            component['gaussian_likelihood'] = gaussian_component(value, normalization, [entries[i]['units'] for i in ids])
        components.append(component)
        for ident in ids:
            rows[ident]["included_in_chi2"] = True
            rows[ident]["chi2_component"] = group["id"]
    for ident, entry in entries.items():
        row = rows[ident]
        if ident in grouped:
            continue
        reason = None
        if row["status"] == "input":
            reason = "Fitted/input datum, excluded from predictive chi-square."
        elif row["pull"] is None:
            reason = row["reason"]
        elif neighbors[ident] or entry.get("likelihood_group") or ident in pred_grouped:
            reason = "Joint likelihood/covariance required; marginal pull is diagnostic only."
        if reason:
            exclusions[ident] = reason
        else:
            value = number(row["pull"] ** 2, f'{ident}: chi-square', True)
            row.update(chi2=value, included_in_chi2=True)
            component = {"id": ident, "ids": [ident], "areas": [entry["area"]], "chi2": value, "method": "independent Gaussian approximation"}
            if 'gaussian_log_normalization' in row:
                component['gaussian_likelihood'] = gaussian_component(value, row['gaussian_log_normalization'], [entry['units']])
            components.append(component)
    for ident, reason in exclusions.items():
        rows[ident]["chi2_exclusion"] = reason
    areas = {}
    for area in sorted({e["area"] for e in entries.values()}):
        selected = [r for ident, r in rows.items() if entries[ident]["area"] == area]
        ac = [c for c in components if c["areas"] == [area]]
        areas[area] = {"entries": len(selected), "derived": sum(r["status"] == "derived" for r in selected),
                       "chi2": number(sum(c["chi2"] for c in ac), f'{area}: chi-square') if ac else None,
                       "scored_entries": sum(len(c["ids"]) for c in ac),
                       "verdicts": dict(Counter(r["verdict"] for r in selected))}
    n = len(entries)
    derived = sum(r["status"] == "derived" for r in rows.values())
    summary = {"entries": n, "derived": derived, "coverage": derived / n if n else 0,
               "input_entries": sum(r["status"] == "input" for r in rows.values()),
               "input_count": len(inputs), "input_ids": sorted(inputs),
               "scored_entries": sum(r["included_in_chi2"] for r in rows.values()),
               "excluded_entries": len(exclusions),
               "chi2": number(sum(c["chi2"] for c in components), 'total chi-square') if components else None,
               "chi2_scope": "Sum of available independent/joint Gaussian components only; not a full-catalogue goodness of fit.",
               "verdicts": {v: sum(r["verdict"] == v for r in rows.values()) for v in VERDICTS}}
    return {"summary": summary, "areas": areas, "components": components, "rows": list(rows.values())}


def score(catalogue, predictions):
    try:
        return _score(catalogue, predictions)
    except (OverflowError, ZeroDivisionError) as error:
        raise ValidationError('Scoring arithmetic exceeds supported finite precision') from error
