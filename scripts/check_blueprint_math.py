"""Validate the published math, including Lean docstrings skipped by elaboration linting."""

from html.parser import HTMLParser
import json
from pathlib import Path
import shutil
import subprocess


class MathParser(HTMLParser):
    """Collect the text of the same inline and display elements that Verso renders."""

    def __init__(self):
        super().__init__()
        self.formulas = []
        self.tag = None

    def handle_starttag(self, tag, attrs):
        classes = set((dict(attrs).get("class") or "").split())
        if classes & {"bp_math", "math"} and classes & {"inline", "display"}:
            self.tag = tag
            self.line = self.getpos()[0]
            self.display = "display" in classes
            self.source = ""

    def handle_data(self, data):
        if self.tag is not None:
            self.source += data

    def handle_endtag(self, tag):
        if self.tag == tag:
            self.formulas.append((self.line, self.display, self.source))
            self.tag = None


# Use the site's own KaTeX in one process. The browser sets throwOnError to false,
# so an unknown command can otherwise appear in red without a page error.
CHECK = """
const katex = require('./-verso-data/katex/katex.js');
const formulas = JSON.parse(require('node:fs').readFileSync(0, 'utf8'));
for (const [location, displayMode, source] of formulas) {
  try {
    katex.renderToString(source, {displayMode, throwOnError: true});
  } catch (error) {
    console.error(`${location}: ${error.message}\\n  ${source}`);
    process.exitCode = 1;
  }
}
"""


def main():
    site = Path(__file__).resolve().parents[1] / "blueprint/_out/site/html-multi"
    runtime = shutil.which("node") or shutil.which("bun")
    if not runtime:
        raise SystemExit("Install Node.js or Bun to check the blueprint's math.")
    formulas = []
    for page in sorted(site.rglob("*.html")):
        parser = MathParser()
        parser.feed(page.read_text(encoding="utf-8"))
        parser.close()
        for line, display, source in parser.formulas:
            formulas.append((f"{page.relative_to(site)}:{line}", display, source))
    if not formulas:
        raise SystemExit(f"No blueprint math found in {site}")
    result = subprocess.run([runtime, "-e", CHECK], cwd=site, input=json.dumps(formulas), text=True)
    if result.returncode:
        raise SystemExit(result.returncode)
    print(f"KaTeX validated {len(formulas)} formulas.")


if __name__ == "__main__":
    main()
