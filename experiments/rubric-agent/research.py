from dataclasses import dataclass


@dataclass
class Finding:
    project: str
    guarantee: str
    when_checked: str
    source: str
    quote: str


@dataclass
class Survey:
    findings: list[Finding]
    takeaway: str


question = "What have people built to make agent loops closer to statically typed programs?"

rubric = {
    "guarantee": "Name what each system guarantees and quote its primary source.",
    "timing": "Cover both checks made before execution and checks made during a run.",
    "takeaway": "Identify one design we could borrow for a rubric-driven agent.",
}
