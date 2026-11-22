# /// script
# requires-python = ">=3.12"
# dependencies = ["pydantic-ai-slim[openai]==1.107.10", "httpx>=0.27,<1"]
# ///
"""Run with: uv run run.py   (OPENROUTER_API_KEY in your environment)."""
import os

from research import Survey, question, rubric
from loop import investigate
from sources import Sources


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
