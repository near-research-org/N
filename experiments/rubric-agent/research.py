from pydantic import BaseModel, Field


class Finding(BaseModel):
    project: str
    guarantee: str
    when_checked: str
    source: str
    quote: str = Field(min_length=12, max_length=240)


class Survey(BaseModel):
    findings: list[Finding] = Field(min_length=2, max_length=3)
    takeaway: str


question = "What have people built to make agent loops closer to statically typed programs?"

rubric = {
    "guarantee": "Name what each system guarantees and quote its primary source.",
    "timing": "Cover both checks made before execution and checks made during a run.",
    "takeaway": "Identify one design we could borrow for a rubric-driven agent.",
}
