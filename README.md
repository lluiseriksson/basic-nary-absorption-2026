# Complete Resolution of Basic's Conjecture for All Finite, Locally Finite, Locally Solvable, Ternary, and Quaternary n-ary Semigroups

Author: **Lluis Eriksson**

Companion verification repository for the paper resolving Bojan Basic's Conjecture 3.1 (*Logical Methods in Computer Science* 11(2:15), 2015, DOI `10.2168/LMCS-11(2:15)2015`, `arXiv:1504.02899`) unconditionally for all proper nonempty subalgebras of all finite n-ary semigroups (for all `n >= 2`), all n-ary semigroups with locally finite or locally solvable covering kernels, all idempotent ternary semigroups (`n = k = 3`, finite or infinite), and all idempotent quaternary semigroups (`n = k = 4`, finite or infinite), using an elementary self-contained Sylow and Frattini argument (no classification of finite simple groups, Feit-Thompson, Frobenius, or Kegel required).

## Supporting Verification Layers

No theorem in the paper relies on scripts or Lean for its proof. Three supporting verification layers are provided:

1. **Integer and tuple Python checks (`src/verify_zero_float.py`, `tests/test_basic.py`):** Exact integer/tuple/permutation arithmetic checks (standard library only; syntactic AST check reports `float_calls=0, float_consts=0, true_divs=0`). Verifies the degenerate `B = A` counterexample, `S_3` parity cover, 16-element graded rectangular-band semilattice cover, Heisenberg group over `F_3`, and bounded closures in `S_5`, `S_6`, `PGL(2,7)`, `PGL(2,9)`, `PGL(2,11)`, `M_10`, and `PGammaL(2,8)`.
2. **High-precision numerical consistency check (`src/hp_check.py`):** 50-digit `mpmath` numerical consistency check of 8 rational group-index identities (not an exact rational proof).
3. **Pure-`Init` Lean 4.36.0 formalization (`lean/`):**
   - `lean/BasicConjecture.lean` (755 lines, no Mathlib, `-DwarningAsError=true`, zero `sorry`, zero custom axioms).
   - `lean/AuditAxioms.lean` (40 audited declarations, all within `{propext, Classical.choice, Quot.sound}`; 15 depend on no axioms, 14 on `propext`, 1 on `{propext, Quot.sound}`, 10 on all three).
   - Checked with `lake env leanchecker --fresh BasicConjecture`.
   - Lean formalizes core abstract kernels (`GradedCover`, `PeriodicCover`, `Grp`, `degenerate_full_subsemigroup`) and 3 concrete model instances. It does **not** formalize the graded cover construction, bicyclic exclusion, Theorem 4.1, Lemma 4.2, Theorem 5.1, or the `(n,k)=(4,4)` theorem.

## Reproducibility

```bash
sha256sum -c SHA256SUMS
(
  cd lean &&
  lake build &&
  lake env lean AuditAxioms.lean &&
  lake env leanchecker --fresh BasicConjecture
)
python3 src/verify_zero_float.py
python3 src/hp_check.py
pytest -W error -v
python3 check_tex_parity.py
```

## License

MIT License. Copyright (c) 2026 Lluis Eriksson.
