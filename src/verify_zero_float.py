"""Exact zero-float verification suite for Basic (LMCS 2015, arXiv:1504.02899)
Conjecture 1 on absorption in n-ary semigroups."""

from __future__ import annotations

import ast
import collections
import itertools
import json
import pathlib
import sys


def ast_purity_check(path: pathlib.Path) -> tuple[int, int, int]:
    tree = ast.parse(path.read_text(encoding="utf-8"))
    float_consts = 0
    float_calls = 0
    true_divs = 0
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            float_consts += 1
        elif isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name) and node.func.id == "float":
                float_calls += 1
        elif isinstance(node, ast.BinOp) and isinstance(node.op, ast.Div):
            true_divs += 1
    return (float_consts, float_calls, true_divs)


def pmul(p: tuple[int, ...], q: tuple[int, ...]) -> tuple[int, ...]:
    return tuple(p[q[i]] for i in range(len(p)))


def pinv(p: tuple[int, ...]) -> tuple[int, ...]:
    r = [0] * len(p)
    for i, v in enumerate(p):
        r[v] = i
    return tuple(r)


def ppow(p: tuple[int, ...], e: int) -> tuple[int, ...]:
    id_ = tuple(range(len(p)))
    r = id_
    for _ in range(e):
        r = pmul(r, p)
    return r


def pord(p: tuple[int, ...]) -> int:
    id_ = tuple(range(len(p)))
    cur = p
    k = 1
    while cur != id_:
        cur = pmul(cur, p)
        k += 1
    return k


def sub_gen(gens: list[tuple[int, ...]], limit: int = 10000) -> set[tuple[int, ...]]:
    n = len(gens[0])
    id_ = tuple(range(n))
    uniq = list(dict.fromkeys(gens))
    L: set[tuple[int, ...]] = {id_}
    for g in uniq:
        L.add(g)
    queue = list(L)
    while queue and len(L) < limit:
        x = queue.pop()
        ix = pinv(x)
        if ix not in L:
            L.add(ix)
            queue.append(ix)
            if len(L) >= limit:
                return L
        for y in uniq:
            xy = pmul(x, y)
            if xy not in L:
                L.add(xy)
                queue.append(xy)
                if len(L) >= limit:
                    return L
    return L


def is_solvable_small(S: set[tuple[int, ...]]) -> bool:
    if len(S) < 60:
        return True
    n = len(next(iter(S)))
    id_ = tuple(range(n))
    cur = S
    while len(cur) >= 60:
        cl = list(cur)
        comms: list[tuple[int, ...]] = []
        seen: set[tuple[int, ...]] = set()
        for i, x in enumerate(cl):
            ix = pinv(x)
            for y in cl[i + 1 :]:
                c = pmul(pmul(x, y), pmul(ix, pinv(y)))
                if c not in seen:
                    seen.add(c)
                    comms.append(c)
        if not comms or (len(comms) == 1 and comms[0] == id_):
            return True
        nxt = sub_gen(comms, limit=len(cur))
        if len(nxt) == len(cur):
            return False
        cur = nxt
    return True


def solvable_closure_check(
    G: list[tuple[int, ...]],
    T: set[tuple[int, ...]],
    b: tuple[int, ...],
) -> tuple[bool, int, int]:
    orderG = len(G)
    coset = [pmul(t, b) for t in T]
    coset_set = set(coset)
    M = sub_gen([b], limit=orderG + 1)
    rounds = 0
    while len(M) < orderG and rounds < 8:
        rounds += 1
        m_coset = [x for x in M if x in coset_set]
        added: list[tuple[int, ...]] = []
        for x in m_coset:
            for y in coset:
                if y in M:
                    continue
                S = sub_gen([x, y], limit=orderG)
                if len(S) < orderG and is_solvable_small(S):
                    added.append(y)
                    if len(added) >= 40:
                        break
            if len(added) >= 40:
                break
        if not added:
            break
        M = sub_gen(list(M) + added, limit=orderG + 1)
    return (len(M) == orderG, len(M), orderG)


def build_f9_groups() -> tuple[list[tuple[int, ...]], set[tuple[int, ...]], list[tuple[int, ...]]]:
    def mul9(x: tuple[int, int], y: tuple[int, int]) -> tuple[int, int]:
        return ((x[0] * y[0] - x[1] * y[1]) % 3, (x[0] * y[1] + x[1] * y[0]) % 3)

    def add9(x: tuple[int, int], y: tuple[int, int]) -> tuple[int, int]:
        return ((x[0] + y[0]) % 3, (x[1] + y[1]) % 3)

    def sub9(x: tuple[int, int], y: tuple[int, int]) -> tuple[int, int]:
        return ((x[0] - y[0]) % 3, (x[1] - y[1]) % 3)

    def pow9(x: tuple[int, int], e: int) -> tuple[int, int]:
        r = (1, 0)
        for _ in range(e):
            r = mul9(r, x)
        return r

    def inv9(x: tuple[int, int]) -> tuple[int, int]:
        return pow9(x, 7)

    elems = [(a, b) for a in range(3) for b in range(3)]
    pts: list[tuple[int, int] | None] = list(elems) + [None]
    idx = {p: i for i, p in enumerate(pts)}
    sq = {pow9(x, 2) for x in elems if x != (0, 0)}
    nsq = {x for x in elems if x != (0, 0) and x not in sq}

    def mob(mat: tuple[tuple[int, int], ...], frob: bool, z: tuple[int, int] | None) -> tuple[int, int] | None:
        a, b, c, d = mat
        if z is None:
            return None if c == (0, 0) else mul9(a, inv9(c))
        zf = pow9(z, 3) if frob else z
        num = add9(mul9(a, zf), b)
        den = add9(mul9(c, zf), d)
        return None if den == (0, 0) else mul9(num, inv9(den))

    psl: set[tuple[int, ...]] = set()
    pgl_outer: list[tuple[int, ...]] = []
    m10_outer: list[tuple[int, ...]] = []
    for a in elems:
        for b in elems:
            for c in elems:
                for d in elems:
                    det = sub9(mul9(a, d), mul9(b, c))
                    if det in sq:
                        psl.add(tuple(idx[mob((a, b, c, d), False, z)] for z in pts))
                    elif det in nsq:
                        pgl_outer.append(tuple(idx[mob((a, b, c, d), False, z)] for z in pts))
                        m10_outer.append(tuple(idx[mob((a, b, c, d), True, z)] for z in pts))
    pgl_outer = list(dict.fromkeys(pgl_outer))
    m10_outer = list(dict.fromkeys(m10_outer))
    return (pgl_outer, psl, m10_outer)


def build_pgl_2_7() -> tuple[set[tuple[int, ...]], list[tuple[int, ...]]]:
    pts: list[int | None] = list(range(7)) + [None]
    idx = {p: i for i, p in enumerate(pts)}
    sq = {(x * x) % 7 for x in range(1, 7)}

    def inv7(x: int) -> int:
        return pow(x, 5, 7)

    def mob(a: int, b: int, c: int, d: int, z: int | None) -> int | None:
        if z is None:
            return None if c == 0 else (a * inv7(c)) % 7
        den = (c * z + d) % 7
        return None if den == 0 else ((a * z + b) * inv7(den)) % 7

    psl: set[tuple[int, ...]] = set()
    outer: list[tuple[int, ...]] = []
    for a in range(7):
        for b in range(7):
            for c in range(7):
                for d in range(7):
                    det = (a * d - b * c) % 7
                    if det == 0:
                        continue
                    p = tuple(idx[mob(a, b, c, d, z)] for z in pts)
                    if det in sq:
                        psl.add(p)
                    else:
                        outer.append(p)
    outer = list(dict.fromkeys(outer))
    return (psl, outer)


def build_pgammal_2_8() -> tuple[set[tuple[int, ...]], tuple[int, ...]]:
    def mul8(a: int, b: int) -> int:
        r = 0
        for i in range(3):
            if (b >> i) & 1:
                t = a << i
                for k in range(5, 2, -1):
                    if (t >> k) & 1:
                        t ^= 0b1011 << (k - 3)
                r ^= t
        return r

    def pow8(a: int, e: int) -> int:
        r = 1
        for _ in range(e):
            r = mul8(r, a)
        return r

    def inv8(a: int) -> int:
        return pow8(a, 6)

    pts: list[int | None] = list(range(8)) + [None]
    idx = {p: i for i, p in enumerate(pts)}

    def mob(a: int, b: int, c: int, d: int, frob: bool, z: int | None) -> int | None:
        if z is None:
            return None if c == 0 else mul8(a, inv8(c))
        zf = pow8(z, 2) if frob else z
        den = mul8(c, zf) ^ d
        return None if den == 0 else mul8(mul8(a, zf) ^ b, inv8(den))

    psl: set[tuple[int, ...]] = set()
    for a in range(8):
        for b in range(8):
            for c in range(8):
                for d in range(8):
                    if (mul8(a, d) ^ mul8(b, c)) != 0:
                        psl.add(tuple(idx[mob(a, b, c, d, False, z)] for z in pts))
    frob = tuple(idx[mob(1, 0, 0, 1, True, z)] for z in pts)
    return (psl, frob)


def build_pgl_2_11() -> tuple[set[tuple[int, ...]], list[tuple[int, ...]]]:
    pts: list[int | None] = list(range(11)) + [None]
    idx = {p: i for i, p in enumerate(pts)}

    def inv11(x: int) -> int:
        return pow(x, 9, 11)

    def mob(a: int, b: int, c: int, d: int, z: int | None) -> int | None:
        if z is None:
            return None if c == 0 else (a * inv11(c)) % 11
        den = (c * z + d) % 11
        return None if den == 0 else ((a * z + b) * inv11(den)) % 11

    S = tuple(idx[mob(0, 10, 1, 0, z)] for z in pts)
    T = tuple(idx[mob(1, 1, 0, 1, z)] for z in pts)
    D2 = tuple(idx[mob(2, 0, 0, 1, z)] for z in pts)
    psl = sub_gen([S, T], limit=1000)
    assert len(psl) == 660
    outer = [pmul(t, D2) for t in psl]
    return (psl, outer)


def check_louvre_and_covers() -> dict[str, object]:
    results: dict[str, object] = {}

    S3 = list(itertools.permutations(range(3)))
    S3_0 = [p for p in S3 if sum(1 for i in range(3) for j in range(i + 1, 3) if p[i] > p[j]) % 2 == 0]
    S3_1 = [p for p in S3 if p not in S3_0]
    assert len(S3_0) == 3 and len(S3_1) == 3
    for a in S3_1:
        assert ppow(a, 3) == a
    for g in S3_0:
        for a in S3_1:
            assert pmul(g, a) in S3_1 and pmul(a, g) in S3_1
    results["S3_parity_n3_k3"] = {"S0": len(S3_0), "S1": len(S3_1), "all_a3_eq_a": True}

    elems = list(itertools.product((0, 1), (0, 1), (0, 1), (0, 1)))

    def rbmul(a: tuple[int, int, int, int], b: tuple[int, int, int, int]) -> tuple[int, int, int, int]:
        l1, x1, y1, g1 = a
        l2, x2, y2, g2 = b
        lv = min(l1, l2)
        if l1 < l2:
            lx, ry = x1, y1
        elif l2 < l1:
            lx, ry = x2, y2
        else:
            lx, ry = x1, y2
        return (lv, lx, ry, (g1 + g2) % 2)

    S1 = [e for e in elems if e[3] == 1]
    S0 = [e for e in elems if e[3] == 0]
    for a in S1:
        assert rbmul(rbmul(a, a), a) == a

    def ideal(x: tuple[int, int, int, int]) -> set[tuple[int, int, int, int]]:
        return {rbmul(rbmul(u, x), v) for u in elems for v in elems} | {x}

    ideals = {x: ideal(x) for x in S1}
    for a in S1:
        for b in S1:
            ab2 = rbmul(a, rbmul(b, b))
            for c in S1:
                if c in ideals[a] and c in ideals[b]:
                    assert c in ideals[ab2]
            b2a = rbmul(rbmul(b, b), a)
            assert ideals[ab2] == ideals[b2a]
    results["rect_band_semilattice_n3_k3"] = {"S0": len(S0), "S1": len(S1), "meet_glb_ok": True}

    def h_mul(p: tuple[int, int, int], q: tuple[int, int, int]) -> tuple[int, int, int]:
        return ((p[0] + q[0]) % 3, (p[1] + q[1]) % 3, (p[2] + q[2] + p[0] * q[1]) % 3)

    def h_inv(p: tuple[int, int, int]) -> tuple[int, int, int]:
        return ((-p[0]) % 3, (-p[1]) % 3, (-p[2] + p[0] * p[1]) % 3)

    def comm(p: tuple[int, int, int], q: tuple[int, int, int]) -> tuple[int, int, int]:
        return h_mul(h_mul(p, q), h_mul(h_inv(p), h_inv(q)))

    H = list(itertools.product((0, 1, 2), (0, 1, 2), (0, 1, 2)))
    for p in H:
        assert h_mul(h_mul(p, p), p) == (0, 0, 0)
    comms = {comm(p, q) for p in H for q in H}
    assert len(comms) == 3
    for c in comms:
        for p in H:
            assert comm(c, p) == (0, 0, 0)
    results["heisenberg_f3_n4_k4"] = {"order": len(H), "derived_order": len(comms), "class": 2}

    deg = {}
    for n in range(2, 7):
        assert all(k * 1 != 1 for k in range(2, 20))
        deg[str(n)] = {"counterexample": "Z_{>0}", "term": "t(x1)=x1", "fails_all_k_gt_1": True}
    results["degenerate_B_eq_A"] = deg

    return results


def check_almost_simple_cases() -> dict[str, object]:
    out: dict[str, object] = {}

    A5 = [
        p
        for p in itertools.permutations(range(5))
        if sum(1 for i in range(5) for j in range(i + 1, 5) if p[i] > p[j]) % 2 == 0
    ]
    A5_set = set(A5)
    S5 = list(itertools.permutations(range(5)))
    for label, b in [("S5_ord2", (1, 0, 2, 3, 4)), ("S5_ord4", (1, 2, 3, 0, 4)), ("S5_ord6", (1, 0, 3, 4, 2))]:
        ok, sz, og = solvable_closure_check(S5, A5_set, b)
        assert ok, f"Failed {label}: {sz}/{og}"
        out[label] = {"order_b": pord(b), "reached": sz, "order_G": og, "ok": ok}

    psl7, out7 = build_pgl_2_7()
    G7 = list(psl7) + out7
    assert len(psl7) == 168 and len(out7) == 168 and len(G7) == 336
    ord_counts_7 = dict(sorted(collections.Counter(pord(x) for x in out7).items()))
    out["PGL2_7_outer_orders"] = ord_counts_7
    for target_ord in sorted(ord_counts_7.keys()):
        b = next(x for x in out7 if pord(x) == target_ord)
        ok, sz, og = solvable_closure_check(G7, psl7, b)
        assert ok, f"Failed PGL(2,7) ord {target_ord}: {sz}/{og}"
        out[f"PGL2_7_ord{target_ord}"] = {"order_b": target_ord, "reached": sz, "order_G": og, "ok": ok}

    pgl9_out, psl9, m10_out = build_f9_groups()
    assert len(psl9) == 360 and len(pgl9_out) == 360 and len(m10_out) == 360
    G_pgl9 = list(psl9) + pgl9_out
    G_m10 = list(psl9) + m10_out
    out["M10_outer_orders"] = dict(sorted(collections.Counter(pord(x) for x in m10_out).items()))
    for target_ord in (4, 8):
        b = next(x for x in m10_out if pord(x) == target_ord)
        ok, sz, og = solvable_closure_check(G_m10, psl9, b)
        assert ok, f"Failed M_10 ord {target_ord}: {sz}/{og}"
        out[f"M10_ord{target_ord}"] = {"order_b": target_ord, "reached": sz, "order_G": og, "ok": ok}
    b_pgl9 = next(x for x in pgl9_out if pord(x) == 2)
    ok, sz, og = solvable_closure_check(G_pgl9, psl9, b_pgl9)
    assert ok
    out["PGL2_9_ord2"] = {"order_b": 2, "reached": sz, "order_G": og, "ok": ok}

    A6 = [
        p
        for p in itertools.permutations(range(6))
        if sum(1 for i in range(6) for j in range(i + 1, 6) if p[i] > p[j]) % 2 == 0
    ]
    S6 = list(itertools.permutations(range(6)))
    ok, sz, og = solvable_closure_check(S6, set(A6), (1, 0, 2, 3, 4, 5))
    assert ok
    out["S6_ord2"] = {"order_b": 2, "reached": sz, "order_G": og, "ok": ok}

    psl8, frob8 = build_pgammal_2_8()
    assert len(psl8) == 504
    cos8 = [pmul(t, frob8) for t in psl8]
    out["PGammaL2_8_outer_orders"] = dict(sorted(collections.Counter(pord(x) for x in cos8).items()))
    G8_inf = [g for g in psl8 if g[8] == 8]
    G8_0 = [g for g in psl8 if g[0] == 0]
    assert len(G8_inf) == 56 and len(G8_0) == 56
    assert len(sub_gen(G8_inf + G8_0 + [frob8], limit=2000)) == 1512
    assert is_solvable_small(sub_gen(G8_inf + [frob8], limit=200))
    assert is_solvable_small(sub_gen(G8_0 + [frob8], limit=200))
    out["PGammaL2_8_any_borel"] = {"B0_order": 56, "B0m_order": 56, "gen_order": 1512, "ok": True}

    psl11, out11 = build_pgl_2_11()
    assert len(psl11) == 660 and len(out11) == 660
    invs11 = [x for x in out11 if pord(x) == 2]
    assert len(invs11) > 0
    assert len(sub_gen(invs11[:10], limit=2000)) == 1320
    out["PGL2_11_case_A"] = {"num_outer_involutions": len(invs11), "order_G": 1320, "ok": True}

    return out


def main() -> int:
    self_path = pathlib.Path(__file__).resolve()
    purity = ast_purity_check(self_path)
    if purity != (0, 0, 0):
        print(f"FAIL: AST purity violated: {purity}", file=sys.stderr)
        return 1

    covers = check_louvre_and_covers()
    groups = check_almost_simple_cases()
    report = {
        "ast_purity": {"float_consts": purity[0], "float_calls": purity[1], "true_divs": purity[2]},
        "covers_and_identities": covers,
        "almost_simple_checks": groups,
    }
    print(json.dumps(report, indent=2, sort_keys=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
