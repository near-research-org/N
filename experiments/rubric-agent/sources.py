"""Public GitHub sources, with an in-memory record of what this invocation read."""
import base64
import json
import re
from urllib.error import HTTPError
from urllib.parse import quote, urlencode
from urllib.request import urlopen


class Sources:
    def __init__(self):
        self.seen: dict[str, str] = {}

    def search(self, query: str) -> list[dict]:
        """Search GitHub for projects. Use owner/repo from the results to read the source."""
        params = urlencode({"q": query, "per_page": 5})
        try:
            with urlopen("https://api.github.com/search/repositories?" + params, timeout=15) as response:
                items = json.load(response)["items"]
        except HTTPError as error:
            return [{"error": f"GitHub search returned HTTP {error.code}"}]
        return [{"repo": r["full_name"], "description": r["description"]} for r in items]

    def read(self, repo: str, path: str = "") -> dict:
        """Read the README by default, or a repository-relative text file or folder."""
        if not re.fullmatch(r"[\w.-]+/[\w.-]+", repo) or any(
            p in {".", ".."} for p in (repo + "/" + path).split("/")
        ) or not re.fullmatch(r"[\w./ -]*", path):
            return {"error": "Expected an owner/repo and repository-relative path."}
        endpoint = f"contents/{path}" if path else "readme"
        try:
            with urlopen(f"https://api.github.com/repos/{repo}/{quote(endpoint)}", timeout=20) as response:
                obj = json.load(response)
        except HTTPError as error:
            return {"error": f"GitHub returned HTTP {error.code}"}
        if isinstance(obj, list):
            return {"paths": [entry["path"] for entry in obj[:100]]}
        if obj.get("encoding") != "base64":
            return {"error": "Choose a smaller text file."}
        text = base64.b64decode(obj["content"]).decode("utf-8", errors="replace")[:24000]
        url = obj["html_url"]
        self.seen[url] = text
        return {"url": url, "text": text}
