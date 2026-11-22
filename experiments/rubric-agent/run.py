"""Run with: python3 run.py   (OPENROUTER_API_KEY in your environment)."""
from dataclasses import asdict
import json
import os

from research import Survey, question, rubric
from loop import investigate
from sources import Sources


def research(key: str, model: str) -> Survey:
    sources = Sources()

    def evidence(answer: Survey) -> list[str]:
        errors = []
        if not 2 <= len(answer.findings) <= 3:
            errors.append("Return two or three findings.")
        projects = {f.project.strip().casefold() for f in answer.findings}
        if len(projects) < 2:
            errors.append("Compare at least two different projects.")
        for f in answer.findings:
            if not 12 <= len(f.quote) <= 240 or f.quote not in sources.seen.get(f.source, ""):
                errors.append(f"{f.project}: read the source and quote its exact wording.")
        return errors

    return investigate(question, returns=Survey, rubric=rubric,
                       tools=[sources.search, sources.read], verify=evidence,
                       key=key, model=model)


if __name__ == "__main__":
    survey = research(os.environ["OPENROUTER_API_KEY"],
                      os.getenv("RESEARCH_MODEL", "openai/gpt-4.1-mini"))
    print(json.dumps(asdict(survey), indent=2))
