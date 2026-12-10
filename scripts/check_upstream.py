"""Check that the vendored upstream sources are byte-identical to AxiomMath/CollatzPositiveDensity.

Recomputes the Git blob SHA-1 of every file listed in provenance/upstream-files.json and
compares it with the recorded upstream value. The recorded values can be checked against
`git ls-tree -r c2e1f71e5ac8f54292d633cda70d23853c4e2c42 CollatzPosDens` in the upstream
repository. Run from the repository root: python scripts/check_upstream.py
"""

import hashlib
import json
import pathlib
import sys


def blob_sha(path: pathlib.Path) -> str:
    data = path.read_bytes()
    return hashlib.sha1(b"blob %d\0" % len(data) + data).hexdigest()


def main() -> int:
    record = json.loads(pathlib.Path("provenance/upstream-files.json").read_text(encoding="utf-8"))
    bad = [p for p, sha in record["files"].items() if blob_sha(pathlib.Path(p)) != sha]
    vendored = {p.as_posix() for p in pathlib.Path("CollatzPosDens").rglob("*.lean")}
    unlisted = sorted(vendored - record["files"].keys())
    for p in bad:
        print(f"changed: {p}")
    for p in unlisted:
        print(f"not in record: {p}")
    print(f"{len(record['files'])} upstream files checked, {len(bad)} changed, {len(unlisted)} unlisted")
    return 1 if bad or unlisted else 0


if __name__ == "__main__":
    sys.exit(main())
