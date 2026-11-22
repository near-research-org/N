from collections.abc import Callable, Mapping, Sequence
from contextlib import closing
from typing import TypeVar

from agent import ask_jev, propose

Output = TypeVar("Output")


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
