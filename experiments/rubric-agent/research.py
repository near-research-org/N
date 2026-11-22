# /// script
# requires-python = ">=3.12"
# dependencies = ["pydantic-ai-slim[openai]==1.107.10", "httpx>=0.27,<1"]
# ///
"""Run with: uv run research.py   (OPENROUTER_API_KEY in your environment)."""
import os

from pydantic import BaseModel, Field

from loop import investigate
from sources import Sources


class Finding(BaseModel):
    project: str
    guarantee: str
    when_checked: str
    source: str
    quote: str = Field(min_length=12, max_length=240)


class Survey(BaseModel):
    findings: list[Finding] = Field(min_length=2, max_length=3)
    takeaway: str


question = "Across programming languages, what have people built to make agent loops closer to statically typed programs?"
rubric = {
    "mechanism": "For each project, identify a concrete guarantee and explain what is checked.",
    "timing": "Distinguish guarantees checked before execution from validation during a run. "
              "The examples together must cover both and the quoted sources must support the claims.",
    "transfer": "Give one specific design we could borrow for a research agent whose author writes the rubric.",
}


def research(key: str, model: str) -> Survey:
    sources = Sources()

    def evidence(answer: Survey) -> list[str]:
        errors = []
        projects = {f.project.strip().casefold() for f in answer.findings}
        if len(projects) < 2:
            errors.append("Compare at least two different projects.")
        for f in answer.findings:
            if f.quote not in sources.seen.get(f.source, ""):
                errors.append(f"{f.project}: read the source and quote its exact wording.")
        return errors

    return investigate(question, returns=Survey, rubric=rubric,
                       tools=[sources.search, sources.read], verify=evidence,
                       key=key, model=model)


if __name__ == "__main__":
    print(research(os.environ["OPENROUTER_API_KEY"],
                   os.getenv("RESEARCH_MODEL", "openai/gpt-4.1-mini")).model_dump_json(indent=2))
