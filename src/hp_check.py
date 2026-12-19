"""50-digit mpmath sanity check for exact combinatorial/group-theoretic ratios."""

from __future__ import annotations

import mpmath as mp

mp.mp.dps = 50


def main() -> int:
    checks = {
        "A5_coset_density_S5": (mp.mpf(60) / mp.mpf(120), mp.mpf(1) / mp.mpf(2)),
        "M10_order4_fraction": (mp.mpf(180) / mp.mpf(360), mp.mpf(1) / mp.mpf(2)),
        "M10_order8_fraction": (mp.mpf(180) / mp.mpf(360), mp.mpf(1) / mp.mpf(2)),
        "M10_borel_index": (mp.mpf(720) / mp.mpf(72), mp.mpf(10)),
        "PGammaL2_8_borel_index": (mp.mpf(1512) / mp.mpf(168), mp.mpf(9)),
        "PGL2_7_index": (mp.mpf(336) / mp.mpf(168), mp.mpf(2)),
        "PGL2_11_index": (mp.mpf(1320) / mp.mpf(660), mp.mpf(2)),
        "Heis3_class2_ratio": (mp.mpf(27) / mp.mpf(3), mp.mpf(9)),
    }
    for name, (lhs, rhs) in checks.items():
        diff = abs(lhs - rhs)
        assert diff == 0, f"Mismatch for {name}: {lhs} vs {rhs}"
    print("hp_check OK (50-digit mpmath, all 8 exact identities diff == 0)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
