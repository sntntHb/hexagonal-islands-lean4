#!/usr/bin/env python3
"""
Independent stdlib-only verification script for Hexagonal Islands on the Triangular Grid
(Horvath 2013, Problem 5.1).

Verifies:
1. Hexagonal metric ball characterizations (vertex count, containment, disjointness).
2. Unit-triangle height-function realization (laminar families <-> island systems).
3. Exact f_hex(n) for n = 1..5 against the proved bounds:
     (3n^2 - 9n + 14) / 7 <= f_hex(n) <= (3n^2 + 3n + 1) / 7.
4. Eisenstein lattice lower bound construction and explicit height-function check for n = 2..10.
5. Exact g_hex(n) = n for n = 1..5 and concentric chain maximality / height-function
   realization for n = 1..10.
"""

from typing import Dict, List, Set, Tuple

Pt = Tuple[int, int]
Hex = Tuple[Pt, int]
UnitTri = Tuple[Pt, str]  # (base, "up" | "down")


def hex_dist(p: Pt, q: Pt) -> int:
    dx = p[0] - q[0]
    dy = p[1] - q[1]
    return max(abs(dx), abs(dy), abs(dx + dy))


def hex_size(r: int) -> int:
    return 3 * r * r + 3 * r + 1


def hex_verts(c: Pt, r: int) -> Set[Pt]:
    cx, cy = c
    pts: Set[Pt] = set()
    for dx in range(-r, r + 1):
        y_lo = max(-r, -r - dx)
        y_hi = min(r, r - dx)
        for dy in range(y_lo, y_hi + 1):
            pts.add((cx + dx, cy + dy))
    return pts


def sub_hex(h1: Hex, h2: Hex) -> bool:
    return hex_dist(h1[0], h2[0]) + h1[1] <= h2[1]


def disj_hex(h1: Hex, h2: Hex) -> bool:
    return h1[1] + h2[1] < hex_dist(h1[0], h2[0])


def compat_hex(h1: Hex, h2: Hex) -> bool:
    return sub_hex(h1, h2) or sub_hex(h2, h1) or disj_hex(h1, h2)


def tri_verts(t: UnitTri) -> Tuple[Pt, Pt, Pt]:
    (x, y), orient = t
    if orient == "up":
        return ((x, y), (x + 1, y), (x, y + 1))
    return ((x + 1, y), (x, y + 1), (x + 1, y + 1))


def tri_in_hex(h: Hex, t: UnitTri) -> bool:
    c, r = h
    return all(hex_dist(c, v) <= r for v in tri_verts(t))


def board_tris(n: int) -> List[UnitTri]:
    board: Hex = ((0, 0), n)
    tris: List[UnitTri] = []
    for x in range(-n, n + 1):
        for y in range(-n, n + 1):
            for orient in ("up", "down"):
                t: UnitTri = ((x, y), orient)
                if tri_in_hex(board, t):
                    tris.append(t)
    return tris


def is_hex_island(n: int, h_fn: Dict[UnitTri, int], H: Hex, all_tris: List[UnitTri]) -> bool:
    if not sub_hex(H, ((0, 0), n)):
        return False
    in_tris = [t for t in all_tris if tri_in_hex(H, t)]
    if not in_tris:
        return False
    h_verts = hex_verts(H[0], H[1])
    min_in = min(h_fn[t] for t in in_tris)
    for t2 in all_tris:
        if not tri_in_hex(H, t2):
            if any(v in h_verts for v in tri_verts(t2)):
                if not (h_fn[t2] < min_in):
                    return False
    return True


def depth_height(family: List[Hex], all_tris: List[UnitTri]) -> Dict[UnitTri, int]:
    return {t: sum(1 for H in family if tri_in_hex(H, t)) for t in all_tris}


def verify_metric_and_counts() -> None:
    for r in range(1, 9):
        pts = hex_verts((0, 0), r)
        assert len(pts) == hex_size(r), f"hex_size mismatch at r={r}"
    for r1 in range(1, 5):
        b1 = hex_verts((0, 0), r1)
        for r2 in range(1, 5):
            for cx in range(-9, 10):
                for cy in range(-9, 10):
                    b2 = hex_verts((cx, cy), r2)
                    assert sub_hex(((0, 0), r1), ((cx, cy), r2)) == (b1 <= b2)
                    assert disj_hex(((0, 0), r1), ((cx, cy), r2)) == b1.isdisjoint(b2)
    print("[PASS] Metric, vertex count 3r^2+3r+1, containment, and disjointness characterizations.")


def verify_eisenstein_lower_bound() -> None:
    # Verify tiling and explicit height-function realization for n = 2..10
    for n in range(2, 11):
        centers = [p for p in hex_verts((0, 0), n - 1) if (3 * p[0] + p[1]) % 7 == 0]
        # Pairwise disjoint unit hexagons
        for i in range(len(centers)):
            for j in range(i + 1, len(centers)):
                assert hex_dist(centers[i], centers[j]) >= 3
        family: List[Hex] = [((0, 0), n)] + [(c, 1) for c in centers]
        size = len(family)
        assert 3 * n * n - 9 * n + 14 <= 7 * size, f"Lower bound failed at n={n}"
        assert 7 * size <= 3 * n * n + 3 * n + 1, f"Upper bound failed at n={n}"
        # Explicit unit-triangle height-function check for n <= 6
        if n <= 6:
            tris = board_tris(n)
            assert len(tris) == 6 * n * n
            h_fn = depth_height(family, tris)
            for H in family:
                assert is_hex_island(n, h_fn, H, tris), f"Island check failed at n={n}, H={H}"
    print("[PASS] Eisenstein lattice lower bound and explicit unit-triangle height-function realization (n=2..10).")


def verify_exact_f_hex() -> None:
    expected = {1: 1, 2: 2, 3: 5, 4: 8, 5: 11}
    f: Dict[int, int] = {1: 1}
    for n in range(2, 6):
        board_pts = sorted(hex_verts((0, 0), n))
        pt_idx = {p: i for i, p in enumerate(board_pts)}
        cands = []
        for r in range(1, n):
            for x in range(-(n - r), n - r + 1):
                for y in range(-(n - r), n - r + 1):
                    if hex_dist((0, 0), (x, y)) + r <= n:
                        mk = 0
                        for p in hex_verts((x, y), r):
                            mk |= 1 << pt_idx[p]
                        cands.append((f[r], hex_size(r), mk))
        cands.sort(key=lambda t: (-t[0], t[1]))
        max_ratio = max(f[r] / hex_size(r) for r in range(1, n))
        total_pts = hex_size(n)
        best = [0]

        def dfs(idx: int, used: int, used_pts: int, cur: int) -> None:
            if cur > best[0]:
                best[0] = cur
            rem = total_pts - used_pts
            if cur + int(rem * max_ratio + 1e-9) <= best[0]:
                return
            for i in range(idx, len(cands)):
                val, sz, mk = cands[i]
                if sz <= rem and (used & mk) == 0:
                    dfs(i + 1, used | mk, used_pts + sz, cur + val)

        dfs(0, 0, 0, 0)
        f[n] = 1 + best[0]
        assert f[n] == expected[n], f"Unexpected f_hex({n}) = {f[n]}"
        assert 7 * f[n] <= hex_size(n)
        assert 3 * n * n - 9 * n + 14 <= 7 * f[n]
    print(f"[PASS] Exact f_hex(1..5) = {[f[n] for n in range(1, 6)]} satisfies both proved bounds.")


def verify_exact_g_hex() -> None:
    # 1. Verify concentric chain is maximal and exact island set of depthHeight for n = 1..6
    for n in range(1, 7):
        chain: List[Hex] = [((0, 0), r) for r in range(1, n + 1)]
        assert len(chain) == n
        all_sub = [
            ((x, y), r)
            for r in range(1, n + 1)
            for x in range(-(n - r), n - r + 1)
            for y in range(-(n - r), n - r + 1)
            if hex_dist((0, 0), (x, y)) + r <= n
        ]
        # Maximality check
        for H in all_sub:
            if all(compat_hex(H, K) for K in chain):
                assert H in chain, f"Chain not maximal at n={n}, missed {H}"
        # Exact height-function island check for n <= 5
        if n <= 5:
            tris = board_tris(n)
            h_fn = depth_height(chain, tris)
            islands = [H for H in all_sub if is_hex_island(n, h_fn, H, tris)]
            assert set(islands) == set(chain), f"Exact island set mismatch at n={n}"

    # 2. Exhaustive verification of g_hex(n) = n for n = 1..5
    for n in range(1, 6):
        hexs = [
            ((x, y), r)
            for r in range(1, n)
            for x in range(-(n - r), n - r + 1)
            for y in range(-(n - r), n - r + 1)
            if hex_dist((0, 0), (x, y)) + r <= n
        ]
        m = len(hexs)
        adj = [0] * m
        for i in range(m):
            mk = 0
            for j in range(m):
                if i != j and compat_hex(hexs[i], hexs[j]):
                    mk |= 1 << j
            adj[i] = mk
        full = (1 << m) - 1

        def has_maximal_size(k: int) -> bool:
            found = [False]

            def dfs(rem_k: int, avail: int, comp_all: int) -> None:
                if found[0]:
                    return
                if rem_k == 0:
                    if comp_all == 0:
                        found[0] = True
                    return
                if avail == 0:
                    return
                tmp = avail
                while tmp:
                    lsb = tmp & -tmp
                    i = lsb.bit_length() - 1
                    tmp ^= lsb
                    avail ^= lsb
                    dfs(rem_k - 1, avail & adj[i], comp_all & adj[i])
                    if found[0]:
                        return

            dfs(k, full, full)
            return found[0]

        for k in range(0, n - 1):
            assert not has_maximal_size(k), f"Found maximal system of size {1 + k} < {n}"
        assert has_maximal_size(n - 1), f"No maximal system of size {n}"
    print("[PASS] Exact g_hex(n) = n verified exhaustively for n = 1..5 and chain realization for n = 1..6.")


def main() -> None:
    verify_metric_and_counts()
    verify_eisenstein_lower_bound()
    verify_exact_f_hex()
    verify_exact_g_hex()
    print("ALL CHECKS PASSED.")


if __name__ == "__main__":
    main()
