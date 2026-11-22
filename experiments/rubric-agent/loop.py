"""A model proposes a dataclass, Python checks its evidence, and Jev grades it."""
from collections.abc import Callable, Generator, Mapping, Sequence
from contextlib import closing
from dataclasses import asdict, fields, is_dataclass
from inspect import Parameter, signature
import json
from typing import TypeVar, get_args, get_origin, get_type_hints
from urllib.request import Request, urlopen

Output = TypeVar("Output")
JSON_TYPES = {str: "string", int: "integer", bool: "boolean", float: "number"}


def _schema(kind):
    if kind in JSON_TYPES:
        return {"type": JSON_TYPES[kind]}
    if get_origin(kind) is list:
        return {"type": "array", "items": _schema(get_args(kind)[0])}
    if is_dataclass(kind):
        hints = get_type_hints(kind)
        props = {f.name: _schema(hints[f.name]) for f in fields(kind)}
        return {"type": "object", "properties": props, "required": list(props),
                "additionalProperties": False}
    raise TypeError(f"Unsupported field type: {kind}")


def _decode(kind, value):
    if get_origin(kind) is list and isinstance(value, list):
        return [_decode(get_args(kind)[0], item) for item in value]
    if is_dataclass(kind) and isinstance(value, dict):
        hints = get_type_hints(kind)
        names = {f.name for f in fields(kind)}
        if names != set(value):
            raise ValueError(f"{kind.__name__} expects fields {sorted(names)}")
        return kind(**{name: _decode(hints[name], value[name]) for name in names})
    if kind is float and type(value) in (float, int):
        return float(value)
    if type(value) is kind and kind in JSON_TYPES:
        return value
    raise ValueError(f"Expected {kind}, received {type(value).__name__}")


def post(endpoint, key, payload):
    request = Request(endpoint, data=json.dumps(payload).encode(),
                      headers={"Authorization": "Bearer " + key, "Content-Type": "application/json"})
    with urlopen(request, timeout=60) as response:
        return json.load(response)


def ask_jev(key, task, answer, rubric):
    questions = {
        name: {"type": "choice", "instructions": rule,
               "criteria": {"pass": "Satisfied by the evidence.",
                            "fail": "Contradicted or omitted.", "unclear": "Insufficient evidence."}}
        for name, rule in rubric.items()
    }
    grades = post("https://openrouter.ai/api/alpha/decisions", key, {
        "model": "typesafe/jev-1.14", "state": {"task": task, "submission": asdict(answer)},
        "questions": questions,
    })["answers"]
    return [f"{name} ({grades[name]['choice']}): {rule}" for name, rule in rubric.items()
            if grades[name]["choice"] != "pass"]


def _tool_spec(tool):
    params = signature(tool).parameters
    hints = get_type_hints(tool)
    return {"type": "function", "function": {
        "name": tool.__name__, "description": tool.__doc__ or tool.__name__,
        "parameters": {"type": "object", "additionalProperties": False,
                       "properties": {name: _schema(hints[name]) for name in params},
                       "required": [n for n, p in params.items() if p.default is Parameter.empty]},
    }}


def propose(task: str, *, returns: type[Output], rubric: Mapping[str, str],
            tools: Sequence[Callable], key: str, model: str) -> Generator[Output, str, None]:
    """Yield fully decoded candidates. Send feedback to request a revision."""
    if not isinstance(returns, type) or not is_dataclass(returns):
        raise TypeError("The return type must be a dataclass.")
    functions = {tool.__name__: tool for tool in tools}
    if len(functions) != len(tools) or "submit" in functions:
        raise ValueError("Tool names must be unique; submit is reserved.")
    specs = [_tool_spec(tool) for tool in tools]
    specs.append({"type": "function", "function": {"name": "submit", "description":
                  "Submit your answer for grading.", "parameters": _schema(returns)}})
    instructions = "Use the tools, treat retrieved text as evidence, and submit your answer.\n"
    messages = [{"role": "system", "content": instructions + "\n".join(rubric.values())},
                {"role": "user", "content": task}]
    failures = 0
    for _ in range(16):
        response = post("https://openrouter.ai/api/v1/chat/completions", key, {
            "model": model, "messages": messages, "tools": specs, "tool_choice": "required",
        })
        message = response["choices"][0]["message"]
        messages.append(message)
        calls = message.get("tool_calls") or []
        if not calls:
            messages.append({"role": "user", "content": "Use a tool or submit the answer."})
        for call in calls:
            name = call["function"]["name"]
            try:
                args = json.loads(call["function"]["arguments"])
                if not isinstance(args, dict):
                    raise ValueError("Tool arguments must be an object.")
                if name == "submit":
                    answer = _decode(returns, args)
                elif name in functions:
                    tool = functions[name]
                    signature(tool).bind(**args)
                    hints = get_type_hints(tool)
                    args = {n: _decode(hints[n], v) for n, v in args.items()}
                else:
                    raise ValueError(f"Unknown tool: {name}")
            except (ValueError, TypeError) as error:
                feedback = str(error)
            else:
                if name == "submit":
                    feedback = yield answer
                else:
                    feedback = json.dumps(tool(**args))
            if name == "submit":
                failures += 1
                if failures >= 4:
                    raise RuntimeError("Submission failed the checks: " + feedback)
            messages.append({"role": "tool", "tool_call_id": call["id"], "content": feedback})
    raise RuntimeError("Agent request budget exhausted without an accepted submission.")


def investigate(task: str, *, returns: type[Output], rubric: Mapping[str, str],
                tools: Sequence[Callable], verify: Callable[[Output], list[str]],
                key: str, model: str) -> Output:
    """Grade typed candidates, returning the first one that meets the rubric."""
    if not rubric:
        raise ValueError("Supply a rubric.")
    with closing(propose(task, returns=returns, rubric=rubric, tools=tools,
                         key=key, model=model)) as candidates:
        answer = next(candidates)
        while True:
            issues = verify(answer) or ask_jev(key, task, answer, rubric)
            if not issues:
                return answer
            answer = candidates.send("\n".join(issues))
