"""Regenerate the explicit small instances from Robert Barritz's CC0 certificate data.

Python never supplies theorem evidence. Lean checks the finite tables by reduction.
"""
from hashlib import sha256
from io import BytesIO
import json
from pathlib import Path
import sys
from zipfile import ZipFile

SOURCE = "https://doi.org/10.5281/zenodo.25129879"
SHA256 = "696592b06a6e626ab2c0482e0000e422f230cebf133f40eec79624c131d09e1f"
ROOT = Path(__file__).resolve().parent
LEAN = ROOT.parent / "lean"


def load(file):
    data = Path(file).read_bytes()
    if sha256(data).hexdigest() != SHA256:
        raise ValueError("Expected the Version 3 support archive, Zenodo record 25129879")
    v3 = ZipFile(BytesIO(data))
    v2 = ZipFile(BytesIO(v3.read('baseline/Furedi_Through_50_V2_Support.zip')))
    return v2, v3


def small(v2):
    text = """import GFiniteCert

/-!
# Small dimensions by explicit chains

Data from Robert Barritz, CC0 certificate tables in the V2 baseline of
https://doi.org/10.5281/zenodo.25129879, through48/certificates/chains_*.json.
The rows are sorted by decreasing length. Lean checks all masks.
-/
namespace Furedi

"""
    for n in (0, 1, 3, 5, 7):
        cert = json.loads(v2.read(f"through48/certificates/chains_{n}.json"))
        rows = sorted(cert["chains"], key=len, reverse=True)
        groups = [','.join(json.dumps(row, separators=(',', ':')) for row in rows[i:i+4])
                  for i in range(0, len(rows), 4)]
        rendered = ",\n    ".join(groups)
        text += f"""theorem balancedMin_{n} : BalancedMin {n} := by
  apply Explicit.balanced
    [{rendered}]
  decide +kernel

"""
    text += """theorem balancedMin_le_eight {n : ℕ} (h : n ≤ 8) : BalancedMin n := by
  interval_cases n
  · exact balancedMin_0
"""
    for t in range(4):
        text += f"""  · exact balancedMin_{2*t+1}
  · exact BalancedMin.even (t := {t}) balancedMin_{2*t+1}
"""
    (LEAN / "GFiniteSmall.lean").write_text(text + "\nend Furedi\n", encoding="utf-8")


if __name__ == "__main__":
    v2, v3 = load(sys.argv[1])
    small(v2)
