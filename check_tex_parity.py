"""Parity checker: parses paper/main.tex Lean audit table and prose invariants
against lean/BasicConjecture.lean, lean/AuditAxioms.lean, and live tool outputs."""

from __future__ import annotations

import json
import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent


def unescape_tex(s: str) -> str:
    s = s.strip()
    s = re.sub(r"^\\texttt\{(.*)\}$", r"\1", s)
    s = s.replace(r"\_", "_")
    return s.strip()


def parse_tex_lean_table(tex: str) -> dict[str, str]:
    m = re.search(r"\\begin\{longtable\}.*?\\endfoot(.*?)\\end\{longtable\}", tex, re.S)
    if not m:
        raise AssertionError("Could not find Lean audit longtable in paper/main.tex")
    body = m.group(1)
    rows: dict[str, str] = {}
    for raw_line in body.splitlines():
        line = raw_line.strip()
        if not line or line.startswith("%"):
            continue
        if line.endswith(r"\\"):
            line = line[:-2].strip()
        if "&" not in line:
            continue
        parts = line.split("&")
        assert len(parts) >= 2, f"Expected >=2 columns: {line}"
        decl = unescape_tex(parts[0])
        axioms_tex = parts[1].strip()
        if axioms_tex == "none":
            axioms = "none"
        else:
            axioms = unescape_tex(axioms_tex)
            axioms = ", ".join(a.strip() for a in axioms.split(","))
        rows[decl] = axioms
    return rows


def parse_audit_axioms_file(path: Path) -> list[str]:
    decls = []
    for line in path.read_text(encoding="utf-8").splitlines():
        m = re.match(r"^#print\s+axioms\s+(\S+)\s*$", line.strip())
        if m:
            decls.append(m.group(1))
    return decls


def run_audit_axioms() -> dict[str, str]:
    r = subprocess.run(
        ["lake", "env", "lean", "AuditAxioms.lean"],
        cwd=ROOT / "lean",
        capture_output=True,
        text=True,
        check=True,
    )
    out: dict[str, str] = {}
    for line in r.stdout.splitlines():
        m1 = re.match(r"^'([^']+)' does not depend on any axioms$", line.strip())
        m2 = re.match(r"^'([^']+)' depends on axioms: \[([^\]]*)\]$", line.strip())
        if m1:
            out[m1.group(1)] = "none"
        elif m2:
            out[m2.group(1)] = ", ".join(a.strip() for a in m2.group(2).split(","))
    return out


def check_hygiene(tex: str) -> None:
    for i, line in enumerate(tex.splitlines(), 1):
        cleaned = line.replace("--fresh", "")
        assert "--" not in cleaned, f"Double hyphen on line {i}: {line}"
        assert "\u2014" not in line and "\u2013" not in line, f"Em/en dash on line {i}: {line}"
        assert "Llu\u00eds" not in line and "Llu\\'is" not in line, f"Tilde author on line {i}: {line}"
        assert not re.search(r"axiom[- ]free", line, re.I), f"Forbidden axiom-free claim on line {i}: {line}"
        assert not re.search(r"\b[0-9a-f]{40}\b", line), f"Hardcoded SHA40 on line {i}: {line}"
    assert r"\author{Lluis Eriksson}" in tex, "Author must be exactly Lluis Eriksson"


def check_verify_json(tex: str) -> None:
    r = subprocess.run(
        [sys.executable, str(ROOT / "src" / "verify_zero_float.py")],
        cwd=ROOT,
        capture_output=True,
        text=True,
        check=True,
    )
    data = json.loads(r.stdout)
    assert data["ast_purity"] == {"float_calls": 0, "float_consts": 0, "true_divs": 0}
    as_c = data["almost_simple_checks"]
    assert as_c["S5_ord2"]["order_G"] == 120 and as_c["S5_ord2"]["ok"]
    assert as_c["S6_ord2"]["order_G"] == 720 and as_c["S6_ord2"]["ok"]
    assert as_c["PGL2_7_ord2"]["order_G"] == 336 and as_c["PGL2_7_ord2"]["ok"]
    assert as_c["PGL2_9_ord2"]["order_G"] == 720 and as_c["PGL2_9_ord2"]["ok"]
    assert as_c["PGL2_11_case_A"]["num_outer_involutions"] == 66 and as_c["PGL2_11_case_A"]["ok"]
    assert as_c["M10_ord4"]["order_G"] == 720 and as_c["M10_outer_orders"] == {"4": 180, "8": 180}
    assert as_c["PGammaL2_8_any_borel"]["gen_order"] == 1512
    assert as_c["PGammaL2_8_any_borel"]["B0_order"] == 56
    assert as_c["PGammaL2_8_any_borel"]["B0m_order"] == 56
    assert data["covers_and_identities"]["heisenberg_f3_n4_k4"]["order"] == 27
    assert data["covers_and_identities"]["heisenberg_f3_n4_k4"]["class"] == 2
    assert data["covers_and_identities"]["heisenberg_f3_n4_k4"]["derived_order"] == 3
    for needle in ["120", "720", "336", "1320", "1512", "56", "27", "66", "180"]:
        assert needle in tex, f"Expected verified number {needle} in paper/main.tex"


def main() -> int:
    tex = (ROOT / "paper" / "main.tex").read_text(encoding="utf-8")
    check_hygiene(tex)

    tex_rows = parse_tex_lean_table(tex)
    audit_decls = parse_audit_axioms_file(ROOT / "lean" / "AuditAxioms.lean")
    live_axioms = run_audit_axioms()

    assert len(audit_decls) == 40, f"Expected 40 AuditAxioms decls, got {len(audit_decls)}"
    assert set(tex_rows.keys()) == set(audit_decls), (
        f"Mismatch between TeX table and AuditAxioms.lean: "
        f"only_tex={set(tex_rows) - set(audit_decls)}, "
        f"only_audit={set(audit_decls) - set(tex_rows)}"
    )
    assert set(live_axioms.keys()) == set(audit_decls), "Live Lean output mismatch"

    allowed = {"propext", "Classical.choice", "Quot.sound"}
    none_count = 0
    for decl in audit_decls:
        assert tex_rows[decl] == live_axioms[decl], (
            f"Axiom mismatch for {decl}: tex={tex_rows[decl]!r} vs lean={live_axioms[decl]!r}"
        )
        if live_axioms[decl] == "none":
            none_count += 1
        else:
            for ax in live_axioms[decl].split(","):
                assert ax.strip() in allowed, f"Disallowed axiom {ax} in {decl}"

    assert none_count == 15, f"Expected 15 zero-axiom decls, got {none_count}"
    assert f"${none_count}$ declarations depend on no axioms" in tex, (
        f"Missing exact count {none_count} in paper/main.tex"
    )
    lean_src = (ROOT / "lean" / "BasicConjecture.lean").read_text(encoding="utf-8")
    assert "sorry" not in re.sub(r"/-.*?-/", "", lean_src, flags=re.S), "Found sorry in Lean"
    assert "axiom " not in re.sub(r"/-.*?-/", "", lean_src, flags=re.S), "Found custom axiom in Lean"

    line_count = len(lean_src.splitlines())
    assert f"{line_count} lines" in tex, f"Lean line count mismatch: actual {line_count}"

    check_verify_json(tex)
    print(f"check_tex_parity OK (40/40 Lean decls, {none_count} zero-axiom, {line_count} lines, hygiene & JSON verified)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
