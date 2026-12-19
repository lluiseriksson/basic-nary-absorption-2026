"""Pytest suite for Basic (LMCS 2015, arXiv:1504.02899) verification."""

from __future__ import annotations

import pathlib
import sys

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parents[1] / "src"))

import verify_zero_float as vzf  # noqa: E402
import hp_check  # noqa: E402


def test_ast_purity() -> None:
    p = pathlib.Path(__file__).resolve().parents[1] / "src" / "verify_zero_float.py"
    assert vzf.ast_purity_check(p) == (0, 0, 0)


def test_louvre_and_covers() -> None:
    res = vzf.check_louvre_and_covers()
    assert res["S3_parity_n3_k3"]["all_a3_eq_a"] is True
    assert res["rect_band_semilattice_n3_k3"]["meet_glb_ok"] is True
    assert res["heisenberg_f3_n4_k4"]["class"] == 2
    assert len(res["degenerate_B_eq_A"]) == 5


def test_almost_simple_cases() -> None:
    res = vzf.check_almost_simple_cases()
    for key in ("S5_ord2", "S5_ord4", "S5_ord6", "M10_ord4", "M10_ord8", "PGL2_9_ord2", "S6_ord2"):
        assert res[key]["ok"] is True
    assert res["PGammaL2_8_any_borel"]["ok"] is True
    assert res["PGL2_11_case_A"]["ok"] is True


def test_hp_check() -> None:
    assert hp_check.main() == 0
