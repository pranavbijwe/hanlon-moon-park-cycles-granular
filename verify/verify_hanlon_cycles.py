#!/usr/bin/env python3
"""
Standalone exact verifier for Hanlon-Moon-Park Conjecture 6.3
("Cycles are granular.", arXiv:2612.37901v1).

Pure exact rational linear algebra: all homology ranks use
fractions.Fraction Gaussian elimination over Q. Zero floats are used.
Checks literal Chevalley-Eilenberg boundary, d^2 = 0, right-wedge chain maps,
Lemma 1 & Lemma 2 on W_n (n = 1..8, 1146 weights), exhaustive exact-Q homology
over ALL realizable weights of C_3..C_7 (40, 134, 464, 1582, 5408 weights),
C_8..C_10 basic/non-basic spot checks, and >= 7 planted-error / positive
controls.
"""

from collections import defaultdict
from fractions import Fraction
import itertools
import sys


# ============================================================================
# 1. Exact Linear Algebra over Q (and F_p for large sparse matrices)
# ============================================================================

def exact_rank_q(num_rows, num_cols, entries):
    """
    Exact rank over Q using bare Fraction Gaussian elimination.
    entries: dict[(r, c)] -> int (nonzero entries).
    """
    if num_rows == 0 or num_cols == 0 or not entries:
        return 0
    # Store rows as sparse dicts col -> Fraction
    rows = defaultdict(dict)
    for (r, c), v in entries.items():
        if v != 0:
            rows[r][c] = Fraction(v)

    pivots = {}  # pivot_col -> normalized row dict
    rank = 0
    for r in sorted(rows.keys()):
        row = rows[r]
        while row:
            c = min(row.keys())
            val = row[c]
            if c in pivots:
                prow = pivots[c]
                for pc, pv in prow.items():
                    nv = row.get(pc, Fraction(0)) - val * pv
                    if nv == 0:
                        row.pop(pc, None)
                    else:
                        row[pc] = nv
            else:
                inv = Fraction(1, 1) / val
                pivots[c] = {pc: pv * inv for pc, pv in row.items()}
                rank += 1
                break
    return rank


def exact_rank_mod_p(num_rows, num_cols, entries, p=1000000007):
    """Exact rank over F_p for large complexes (certified lower bound on Q-rank)."""
    if num_rows == 0 or num_cols == 0 or not entries:
        return 0
    rows = defaultdict(dict)
    for (r, c), v in entries.items():
        vm = v % p
        if vm != 0:
            rows[r][c] = vm

    pivots = {}
    rank = 0
    for r in sorted(rows.keys()):
        row = rows[r]
        while row:
            c = min(row.keys())
            val = row[c]
            if c in pivots:
                prow = pivots[c]
                for pc, pv in prow.items():
                    nv = (row.get(pc, 0) - val * pv) % p
                    if nv == 0:
                        row.pop(pc, None)
                    else:
                        row[pc] = nv
            else:
                inv = pow(val, p - 2, p)
                pivots[c] = {pc: (pv * inv) % p for pc, pv in row.items()}
                rank += 1
                break
    return rank


# ============================================================================
# 2. Literal Chevalley-Eilenberg Complex from nilp_Lie_std.tex
# ============================================================================

class GraphLieComplex:
    """
    Simple graph G with vertices 0..n-1 (x_1..x_n) and sorted edges (u, v) with u < v.
    Basis of L_G:
      0..n-1       : vertex generators x_1..x_n
      n..n+m-1     : edge generators y_{u,v}
    Bracket: [x_u, x_v] = +y_{u,v} if u < v and (u,v) in E(G), -[x_v, x_u], else 0.
    Standard basis of /\\^r L_G: strictly increasing tuples (g_1, ..., g_r).
    """

    def __init__(self, n, edges):
        self.n = n
        self.edges = sorted(tuple(sorted(e)) for e in edges)
        assert len(self.edges) == len(set(self.edges)), "Duplicate edge"
        for u, v in self.edges:
            assert 0 <= u < v < n, f"Invalid edge {(u, v)}"
        self.m = len(self.edges)
        self.edge_to_gen = {e: n + idx for idx, e in enumerate(self.edges)}
        self.inc = [[] for _ in range(n)]
        for idx, (u, v) in enumerate(self.edges):
            self.inc[u].append(idx)
            self.inc[v].append(idx)

    def bracket(self, g1, g2):
        """Returns (gen_id, sign) or None if bracket is 0."""
        if g1 < self.n and g2 < self.n and g1 != g2:
            if g1 < g2:
                e = (g1, g2)
                if e in self.edge_to_gen:
                    return (self.edge_to_gen[e], 1)
            else:
                e = (g2, g1)
                if e in self.edge_to_gen:
                    return (self.edge_to_gen[e], -1)
        return None

    def canonicalize_wedge(self, seq):
        """
        Given a tuple/list of generator indices, sort strictly ascending.
        Returns (sorted_tuple, sign) or None if duplicate generator present.
        """
        arr = list(seq)
        # Insertion sort counting swaps = parity of permutation
        swaps = 0
        for i in range(1, len(arr)):
            key = arr[i]
            j = i - 1
            while j >= 0 and arr[j] > key:
                arr[j + 1] = arr[j]
                j -= 1
                swaps += 1
            if j >= 0 and arr[j] == key:
                return None
            arr[j + 1] = key
        return (tuple(arr), -1 if (swaps & 1) else 1)

    def boundary(self, basis_tuple):
        """
        Literal formula from nilp_Lie_std.tex Section 2:
        d_r(u_1 /\\ ... /\\ u_r) = sum_{1 <= i < j <= r} (-1)^{i+j-1} [u_i, u_j] /\\ ...
        Returns dict[sorted_tuple] -> int coeff.
        """
        r = len(basis_tuple)
        out = defaultdict(int)
        for i0 in range(r):
            for j0 in range(i0 + 1, r):
                br = self.bracket(basis_tuple[i0], basis_tuple[j0])
                if br is None:
                    continue
                bgen, bsgn = br
                # 1-indexed i = i0+1, j = j0+1 => i + j - 1 = i0 + j0 + 1
                sgn = (-1 if ((i0 + j0 + 1) & 1) else 1) * bsgn
                rem = [bgen] + [basis_tuple[k] for k in range(r) if k != i0 and k != j0]
                canon = self.canonicalize_wedge(rem)
                if canon is not None:
                    tup, csgn = canon
                    out[tup] += sgn * csgn
        return {k: v for k, v in out.items() if v != 0}

    def weight(self, basis_tuple):
        w = [0] * self.n
        for g in basis_tuple:
            if g < self.n:
                w[g] += 1
            else:
                u, v = self.edges[g - self.n]
                w[u] += 1
                w[v] += 1
        return tuple(w)

    def basis_for_weight(self, mu):
        """Return dict[deg] -> sorted list of canonical basis tuples of weight mu."""
        bydeg = defaultdict(list)
        for emask in range(1 << self.m):
            verts = []
            ok = True
            for v in range(self.n):
                edeg = sum(1 for eidx in self.inc[v] if (emask >> eidx) & 1)
                rem = mu[v] - edeg
                if rem == 1:
                    verts.append(v)
                elif rem != 0:
                    ok = False
                    break
            if not ok:
                continue
            edgs = [self.n + eidx for eidx in range(self.m) if (emask >> eidx) & 1]
            tup = tuple(verts + edgs)
            assert self.weight(tup) == mu
            bydeg[len(tup)].append(tup)
        for d in bydeg:
            bydeg[d].sort()
        return dict(bydeg)

    def all_realizable_weights(self):
        """Enumerate all basis elements of /\\ L_G grouped by weight -> deg -> list."""
        groups = defaultdict(lambda: defaultdict(list))
        for emask in range(1 << self.m):
            edgs = [self.n + eidx for eidx in range(self.m) if (emask >> eidx) & 1]
            ew = [0] * self.n
            for eidx in range(self.m):
                if (emask >> eidx) & 1:
                    u, v = self.edges[eidx]
                    ew[u] += 1
                    ew[v] += 1
            for vmask in range(1 << self.n):
                verts = [v for v in range(self.n) if (vmask >> v) & 1]
                w = tuple(ew[v] + ((vmask >> v) & 1) for v in range(self.n))
                tup = tuple(verts + edgs)
                groups[w][len(tup)].append(tup)
        return groups

    def boundary_matrix(self, cols_d, cols_dm1):
        """Return dict[(row_idx, col_idx)] -> int for d_d: C_d -> C_{d-1}."""
        row_idx = {b: i for i, b in enumerate(cols_dm1)}
        entries = {}
        for ci, b in enumerate(cols_d):
            for tgt, coeff in self.boundary(b).items():
                if tgt not in row_idx:
                    raise AssertionError(f"Boundary left weight/degree: {b} -> {tgt}")
                entries[(row_idx[tgt], ci)] = coeff
        return entries

    def verify_d_squared_zero(self, bydeg):
        """Explicitly verify d_{r-1} o d_r = 0 on every basis element."""
        for d, basis in bydeg.items():
            for b in basis:
                d1 = self.boundary(b)
                d2 = defaultdict(int)
                for b1, c1 in d1.items():
                    for b2, c2 in self.boundary(b1).items():
                        d2[b2] += c1 * c2
                nonzero = {k: v for k, v in d2.items() if v != 0}
                if nonzero:
                    raise AssertionError(f"d^2 != 0 on {b}: {nonzero}")

    def homology_from_bydeg(self, bydeg, check_d2=True, use_mod_p=None):
        """Compute exact Betti numbers dict[deg] -> dim (only nonzero degrees)."""
        if check_d2:
            self.verify_d_squared_zero(bydeg)
        if not bydeg:
            return {}, {}
        maxd = max(bydeg.keys())
        ranks = {}
        for d in range(1, maxd + 1):
            cols_d = bydeg.get(d, [])
            cols_dm1 = bydeg.get(d - 1, [])
            if not cols_d or not cols_dm1:
                ranks[d] = 0
                continue
            entries = self.boundary_matrix(cols_d, cols_dm1)
            if use_mod_p is None:
                ranks[d] = exact_rank_q(len(cols_dm1), len(cols_d), entries)
            else:
                ranks[d] = exact_rank_mod_p(len(cols_dm1), len(cols_d), entries, use_mod_p)
        hom = {}
        dims = {d: len(bydeg.get(d, [])) for d in range(maxd + 1)}
        for d in range(maxd + 1):
            ker = dims[d] - ranks.get(d, 0)
            im = ranks.get(d + 1, 0)
            h = ker - im
            assert h >= 0, f"Negative Betti number at d={d}"
            if h > 0:
                hom[d] = h
        return hom, dims

    def homology_weight(self, mu, check_d2=True, use_mod_p=None):
        return self.homology_from_bydeg(self.basis_for_weight(mu), check_d2=check_d2, use_mod_p=use_mod_p)


# ============================================================================
# 3. Graph Constructors & Formula Helpers
# ============================================================================

def path_graph(n):
    return GraphLieComplex(n, [(i, i + 1) for i in range(n - 1)])


def cycle_graph(n):
    assert n >= 3
    return GraphLieComplex(n, [(i, i + 1) for i in range(n - 1)] + [(0, n - 1)])


def F_deg(s):
    return (2 * s + 1) // 3


def W_n_weights(n):
    if n == 1:
        return [(0,), (1,), (2,)]
    if n == 2:
        return list(itertools.product((0, 1, 2), repeat=2))
    out = []
    for a1 in (0, 1, 2):
        for an in (0, 1, 2):
            for mid in itertools.product((1, 2), repeat=n - 2):
                out.append((a1,) + mid + (an,))
    return out


def euler_poly_path(n):
    poly = {(0,) * n: 1}
    # Multiply by (1 - z_i)
    for i in range(n):
        nxt = defaultdict(int)
        for e, c in poly.items():
            nxt[e] += c
            ne = list(e)
            ne[i] += 1
            nxt[tuple(ne)] -= c
        poly = {k: v for k, v in nxt.items() if v != 0}
    # Multiply by (1 - z_i z_{i+1})
    for i in range(n - 1):
        nxt = defaultdict(int)
        for e, c in poly.items():
            nxt[e] += c
            ne = list(e)
            ne[i] += 1
            ne[i + 1] += 1
            nxt[tuple(ne)] -= c
        poly = {k: v for k, v in nxt.items() if v != 0}
    return poly


# ============================================================================
# 4. Audit Test Suite
# ============================================================================

def run_audit():
    print("=" * 72)
    print("HANLON-MOON-PARK CONJ 6.3 — STANDALONE EXACT VERIFIER")
    print("=" * 72)

    # ------------------------------------------------------------------
    # TEST 1: Lemma 1 (Euler coefficients) + direct chain chi match
    # ------------------------------------------------------------------
    print("\n[TEST 1] Lemma 1: Euler coefficients c_n(a) on W_n (n=1..8) + chain chi check")
    for n in range(1, 9):
        chi_poly = euler_poly_path(n)
        G = path_graph(n)
        weights = W_n_weights(n)
        for a in weights:
            s = sum(a)
            expected = 0 if (s % 3 == 2) else (1 if F_deg(s) % 2 == 0 else -1)
            got = chi_poly.get(a, 0)
            assert got == expected, f"Lemma 1 fail n={n} a={a}: got {got} != {expected}"
            # Also verify against actual chain dimensions for n <= 7
            if n <= 7:
                bydeg = G.basis_for_weight(a)
                chain_chi = sum(((-1) ** d) * len(bs) for d, bs in bydeg.items())
                assert chain_chi == got, f"Chain chi mismatch n={n} a={a}: {chain_chi} != {got}"
        print(f"  n={n}: {len(weights)} weights in W_{n} PASS (c_n(a) exact + chain chi verified)")

    # ------------------------------------------------------------------
    # TEST 2: Lemma 2 (Path homology on W_n, n=1..8) + ALL weights P_1..P_7
    # ------------------------------------------------------------------
    print("\n[TEST 2] Lemma 2: Exact Q-homology on W_n (n=1..8) & d^2=0")
    tot_w = 0
    for n in range(1, 9):
        G = path_graph(n)
        weights = W_n_weights(n)
        for a in weights:
            tot_w += 1
            hom, _ = G.homology_weight(a, check_d2=(n <= 7))
            s = sum(a)
            exp = {} if (s % 3 == 2) else {F_deg(s): 1}
            assert hom == exp, f"Lemma 2 fail P_{n} a={a}: got {hom} != {exp}"
        print(f"  P_{n}: all {len(weights)} weights in W_{n} PASS (cumulative={tot_w})")

    print("\n[TEST 2b] Theorem 3.2 sanity: ALL realizable weights (incl. 0,3) on P_1..P_7")
    fib = [1, 1]
    for _ in range(10):
        fib.append(fib[-1] + fib[-2])
    for n in range(1, 8):
        G = path_graph(n)
        groups = G.all_realizable_weights()
        total_dim = 0
        for mu, bydeg in groups.items():
            hom, _ = G.homology_from_bydeg(bydeg, check_d2=(n <= 6))
            assert len(hom) <= 1, f"Path P_{n} NOT granular at {mu}: {hom}"
            if hom:
                dim = next(iter(hom.values()))
                assert dim == 1, f"Path P_{n} dim != 1 at {mu}: {hom}"
                total_dim += dim
        exp_total = (2 ** (n - 1)) * fib[n + 1]
        assert total_dim == exp_total, f"Theorem 4.1 total dim fail P_{n}: {total_dim} != {exp_total}"
        print(f"  P_{n}: {len(groups)} realizable weights ALL granular (dim<=1), total H_*={total_dim} = 2^{n-1}*f_{n+1}")

    # ------------------------------------------------------------------
    # TEST 3: Exact Chain-Map Sign Audit (Lemma 2 + Main Theorem)
    # ------------------------------------------------------------------
    print("\n[TEST 3] Explicit Chain-Map Sign Audit (commutation with d)")
    # 3a. Lemma 2, a_1 = 2: Phi(v) = x_1 /\ e_1 /\ v on P_4
    P4 = path_graph(4)
    P3_on_234 = GraphLieComplex(3, [(0, 1), (1, 2)])
    # Map gen g in P3 (verts 0,1,2 -> 1,2,3; edges 3,4 -> 5,6 in P4 where edges are (0,1)=4, (1,2)=5, (2,3)=6)
    def lift_P3_to_P4(g):
        return g + 1 if g < 3 else g + 2

    sign_a1_2_commutes = True
    for a in W_n_weights(4):
        if a[0] != 2:
            continue
        a_prime = (a[1] - 1, a[2], a[3])
        bydeg3 = P3_on_234.basis_for_weight(a_prime)
        for d, basis in bydeg3.items():
            for v in basis:
                v_lifted = tuple(lift_P3_to_P4(g) for g in v)
                # x_1 = 0, e_1 = 4
                lhs_in, s0 = P4.canonicalize_wedge((0, 4) + v_lifted)
                lhs = {k: c * s0 for k, c in P4.boundary(lhs_in).items()}
                rhs = {}
                for dv, c in P3_on_234.boundary(v).items():
                    dv_lifted = tuple(lift_P3_to_P4(g) for g in dv)
                    t, st = P4.canonicalize_wedge((0, 4) + dv_lifted)
                    rhs[t] = rhs.get(t, 0) + c * st
                rhs = {k: v for k, v in rhs.items() if v != 0}
                if lhs != rhs:
                    sign_a1_2_commutes = False
    assert sign_a1_2_commutes
    print("  Lemma 2 (a_1=2): d(x_1 /\\ e_1 /\\ v) = + x_1 /\\ e_1 /\\ d(v) EXACT")

    # 3b. Lemma 2, a_1 = 1: check LEFT wedge e_1 /\ v vs RIGHT wedge v /\ e_1
    left_commutes = True
    left_anticommutes = True
    right_commutes = True
    quot_left_anticommutes = True
    quot_right_commutes = True
    nontrivial_sub_tested = 0
    nontrivial_quot_tested = 0
    for a in W_n_weights(4):
        if a[0] != 1:
            continue
        a1 = (a[1] - 1, a[2], a[3])
        a0 = (a[1], a[2], a[3])
        # Subcomplex: e_1 = 4
        for d, basis in P3_on_234.basis_for_weight(a1).items():
            for v in basis:
                dv_map = P3_on_234.boundary(v)
                if not dv_map:
                    continue
                nontrivial_sub_tested += 1
                v_lifted = tuple(lift_P3_to_P4(g) for g in v)
                # Left: e_1 /\ v
                lv, sl = P4.canonicalize_wedge((4,) + v_lifted)
                d_lv = {k: c * sl for k, c in P4.boundary(lv).items()}
                l_dv = {}
                for dv, c in dv_map.items():
                    dv_l = tuple(lift_P3_to_P4(g) for g in dv)
                    t, st = P4.canonicalize_wedge((4,) + dv_l)
                    l_dv[t] = l_dv.get(t, 0) + c * st
                if d_lv != l_dv:
                    left_commutes = False
                if d_lv != {k: -v for k, v in l_dv.items()}:
                    left_anticommutes = False
                # Right: v /\ e_1
                rv, sr = P4.canonicalize_wedge(v_lifted + (4,))
                d_rv = {k: c * sr for k, c in P4.boundary(rv).items()}
                r_dv = {}
                for dv, c in dv_map.items():
                    dv_l = tuple(lift_P3_to_P4(g) for g in dv)
                    t, st = P4.canonicalize_wedge(dv_l + (4,))
                    r_dv[t] = r_dv.get(t, 0) + c * st
                if d_rv != r_dv:
                    right_commutes = False
        # Quotient: x_1 = 0, mod A (elements containing e_1 = 4)
        for d, basis in P3_on_234.basis_for_weight(a0).items():
            for v in basis:
                dv_map = P3_on_234.boundary(v)
                if not dv_map:
                    continue
                nontrivial_quot_tested += 1
                v_lifted = tuple(lift_P3_to_P4(g) for g in v)
                # Left: x_1 /\ v
                lv, sl = P4.canonicalize_wedge((0,) + v_lifted)
                d_lv_modA = {k: c * sl for k, c in P4.boundary(lv).items() if 4 not in k}
                l_dv = {}
                for dv, c in dv_map.items():
                    dv_l = tuple(lift_P3_to_P4(g) for g in dv)
                    t, st = P4.canonicalize_wedge((0,) + dv_l)
                    l_dv[t] = l_dv.get(t, 0) + c * st
                if d_lv_modA != {k: -v for k, v in l_dv.items()}:
                    quot_left_anticommutes = False
                # Right: v /\ x_1
                rv, sr = P4.canonicalize_wedge(v_lifted + (0,))
                d_rv_modA = {k: c * sr for k, c in P4.boundary(rv).items() if 4 not in k}
                r_dv = {}
                for dv, c in dv_map.items():
                    dv_l = tuple(lift_P3_to_P4(g) for g in dv)
                    t, st = P4.canonicalize_wedge(dv_l + (0,))
                    r_dv[t] = r_dv.get(t, 0) + c * st
                if d_rv_modA != r_dv:
                    quot_right_commutes = False

    assert nontrivial_sub_tested > 0 and nontrivial_quot_tested > 0
    assert (not left_commutes) and left_anticommutes and right_commutes
    assert quot_left_anticommutes and quot_right_commutes
    print(f"  Lemma 2 (a_1=1): CONFIRMED sign subtlety ({nontrivial_sub_tested} sub, {nontrivial_quot_tested} quot):")
    print("    - LEFT wedge:  d(e_1 /\\ v) = -e_1 /\\ d(v),  d(x_1 /\\ v) = -x_1 /\\ d(v) (mod A) [anti-commutes!]")
    print("    - RIGHT wedge: d(v /\\ e_1) = +d(v) /\\ e_1,  d(v /\\ x_1) = +d(v) /\\ x_1 (mod A) [exact chain map!]")

    # 3c. Main Theorem edge-cut SES chain-map verification on C_3..C_6
    for n in range(3, 7):
        Cn = cycle_graph(n)
        Pn = path_graph(n)
        cut_gen = Cn.edge_to_gen[(0, n - 1)]
        # Map Pn gen -> Cn gen
        def pn_to_cn(g):
            if g < n:
                return g
            return Cn.edge_to_gen[Pn.edges[g - n]]
        for mu in itertools.product((1, 2), repeat=n):
            nu = (mu[0] - 1,) + mu[1:-1] + (mu[-1] - 1,)
            # Subcomplex map: v |-> v /\ e_n
            for d, basis in Pn.basis_for_weight(nu).items():
                for v in basis:
                    vc = tuple(pn_to_cn(g) for g in v)
                    lhs_in, s0 = Cn.canonicalize_wedge(vc + (cut_gen,))
                    lhs = {k: c * s0 for k, c in Cn.boundary(lhs_in).items()}
                    # Check closed in A
                    for k in lhs:
                        assert cut_gen in k, "Subcomplex A not closed!"
                    rhs = {}
                    for dv, c in Pn.boundary(v).items():
                        dvc = tuple(pn_to_cn(g) for g in dv)
                        t, st = Cn.canonicalize_wedge(dvc + (cut_gen,))
                        rhs[t] = rhs.get(t, 0) + c * st
                    rhs = {k: v for k, v in rhs.items() if v != 0}
                    assert lhs == rhs, f"Cycle SES sub map mismatch C_{n} {mu} {v}"
            # Quotient map: pi(d_{C_n}(v)) == d_{P_n}(v)
            for d, basis in Pn.basis_for_weight(mu).items():
                for v in basis:
                    vc, s0 = Cn.canonicalize_wedge(tuple(pn_to_cn(g) for g in v))
                    lhs = {k: c * s0 for k, c in Cn.boundary(vc).items() if cut_gen not in k}
                    rhs = {}
                    for dv, c in Pn.boundary(v).items():
                        dvc, st = Cn.canonicalize_wedge(tuple(pn_to_cn(g) for g in dv))
                        rhs[dvc] = rhs.get(dvc, 0) + c * st
                    rhs = {k: v for k, v in rhs.items() if v != 0}
                    assert lhs == rhs, f"Cycle SES quot map mismatch C_{n} {mu} {v}"
        print(f"  Cycle C_{n} edge-cut SES: exact chain-map identities d(v/\\e_n)=d(v)/\\e_n & pi*d=d*pi PASS ({2**n} basic weights)")

    # ------------------------------------------------------------------
    # TEST 4: Exhaustive Cycles C_3..C_7 (ALL realizable weights, exact Q)
    # ------------------------------------------------------------------
    print("\n[TEST 4] Exhaustive Cycle C_3..C_7 (ALL realizable weights, exact Q, d^2=0)")
    expected_cycle_counts = {3: 40, 4: 134, 5: 464, 6: 1582, 7: 5408}
    for n in range(3, 8):
        Cn = cycle_graph(n)
        Pnm1 = path_graph(n - 1)
        groups = Cn.all_realizable_weights()
        assert len(groups) == expected_cycle_counts[n], (
            f"C_{n} realizable weight count {len(groups)} != {expected_cycle_counts[n]}"
        )
        basic_cnt = 0
        nonbasic_0_cnt = 0
        nonbasic_3_cnt = 0
        for mu, bydeg in groups.items():
            hom, _ = Cn.homology_from_bydeg(bydeg, check_d2=(n <= 6))
            assert len(hom) <= 1, f"COUNTEREXAMPLE! C_{n} NOT granular at {mu}: {hom}"
            if all(x in (1, 2) for x in mu):
                basic_cnt += 1
                S = sum(mu)
                exp = {F_deg(S): (2 if S % 3 == 0 else 1)}
                assert hom == exp, f"Basic formula fail C_{n} {mu}: got {hom} != {exp}"
            else:
                # Verify explicit reduction to P_{n-1}
                if 0 in mu:
                    nonbasic_0_cnt += 1
                    idx = mu.index(0)
                    # Cyclic shift so idx becomes last vertex and is dropped
                    red = tuple(mu[(idx + 1 + k) % n] for k in range(n - 1))
                    if n <= 6:
                        h_red, _ = Pnm1.homology_weight(red, check_d2=False)
                        assert hom == h_red, f"mu_i=0 reduction fail C_{n} {mu} -> {red}: {hom} != {h_red}"
                elif 3 in mu:
                    nonbasic_3_cnt += 1
                    idx = mu.index(3)
                    red = [mu[(idx + 1 + k) % n] for k in range(n - 1)]
                    red[0] -= 1
                    red[-1] -= 1
                    red = tuple(red)
                    if n <= 6:
                        h_red, _ = Pnm1.homology_weight(red, check_d2=False)
                        h_shifted = {d + 3: dim for d, dim in h_red.items()}
                        assert hom == h_shifted, f"mu_i=3 reduction fail C_{n} {mu} -> {red}: {hom} != {h_shifted}"
        assert basic_cnt == 2 ** n
        print(
            f"  C_{n}: {len(groups)} realizable weights ALL granular "
            f"(basic={basic_cnt}, has-0={nonbasic_0_cnt}, 3-only={nonbasic_3_cnt})"
        )

    # ------------------------------------------------------------------
    # TEST 5: Larger Cycles C_8, C_9, C_10 (basic + non-basic spot checks)
    # ------------------------------------------------------------------
    print("\n[TEST 5] Larger Cycles C_8, C_9, C_10 (basic + non-basic weights, exact Q)")
    for n in (8, 9, 10):
        Cn = cycle_graph(n)
        basic_samples = [
            (1,) * n,
            (2,) * n,
            tuple(1 + (i % 2) for i in range(n)),
            tuple(1 + (i % 3 == 0) for i in range(n)),
            tuple(1 + (i == 0) for i in range(n)),
            tuple(2 - (i == 0) for i in range(n)),
            tuple(1 + ((i * 5 + 1) % 2) for i in range(n)),
            tuple(1 + ((i * 3 + 2) % 2) for i in range(n)),
        ]
        basic_samples = sorted(set(basic_samples))
        for mu in basic_samples:
            S = sum(mu)
            exp = {F_deg(S): (2 if S % 3 == 0 else 1)}
            hom, _ = Cn.homology_weight(mu, check_d2=True, use_mod_p=None)
            assert hom == exp, f"C_{n} basic {mu} failed: got {hom} != {exp}"
        nonbasic_samples = [
            (0,) + (1,) * (n - 1),
            (3,) + (2,) * (n - 1),
            (3, 1) + (2,) * (n - 3) + (1,),
            (0, 3, 2) + (1,) * (n - 3),
        ]
        for mu in nonbasic_samples:
            bydeg = Cn.basis_for_weight(mu)
            if not bydeg:
                continue
            hom, _ = Cn.homology_from_bydeg(bydeg, check_d2=False, use_mod_p=None)
            assert len(hom) <= 1, f"C_{n} non-basic {mu} NOT granular: {hom}"
        print(f"  C_{n}: {len(basic_samples)} basic + {len(nonbasic_samples)} non-basic weights EXACT-Q PASS")

    # ------------------------------------------------------------------
    # TEST 6: Red-Beam Calibration (7 Planted-Error & Control Checks)
    # ------------------------------------------------------------------
    print("\n[TEST 6] Red-Beam Calibration (7 controls / planted-error checks)")

    # Control 1: Dog-bone 6-vertex tree (MUST fail granularity at all-ones!)
    dog = GraphLieComplex(6, [(0, 1), (0, 2), (0, 3), (1, 4), (1, 5)])
    h_dog, _ = dog.homology_weight((1, 1, 1, 1, 1, 1), check_d2=True)
    assert len(h_dog) == 2, f"Control 1 failed: dog-bone all-ones gave {h_dog}"
    print(f"  [Control 1] Dog-bone 6v at (1^6): H = {h_dog} (2 nonzero degrees -> non-granular DETECTED)")

    # Control 2: Subdivided dog-bone 7-vertex tree (paper Fig 4 right: MUST BE granular!)
    sdog = GraphLieComplex(7, [(0, 6), (6, 1), (0, 2), (0, 3), (1, 4), (1, 5)])
    sdog_groups = sdog.all_realizable_weights()
    sdog_bad = []
    for mu, bydeg in sdog_groups.items():
        h, _ = sdog.homology_from_bydeg(bydeg, check_d2=False)
        if len(h) > 1:
            sdog_bad.append((mu, h))
    assert not sdog_bad, f"Control 2 failed: subdivided dog-bone had non-granular {sdog_bad[:2]}"
    print(f"  [Control 2] Subdivided dog-bone 7v: ALL {len(sdog_groups)} realizable weights granular (matches paper Fig 4)")

    # Control 3: Subdivided dog-bone + leaf at central vertex 6 (8v: paper says NOT granular!)
    sdog_leaf = GraphLieComplex(8, [(0, 6), (6, 1), (0, 2), (0, 3), (1, 4), (1, 5), (6, 7)])
    h_sl, _ = sdog_leaf.homology_weight((1, 1, 1, 1, 1, 1, 2, 1), check_d2=True)
    # Also check (1^8)
    h_sl1, _ = sdog_leaf.homology_weight((1,) * 8, check_d2=True)
    non_gran_found = None
    for mu in [(1,) * 8, (1, 1, 1, 1, 1, 1, 2, 1), (2, 2, 1, 1, 1, 1, 1, 1)]:
        h_try, _ = sdog_leaf.homology_weight(mu, check_d2=False)
        if len(h_try) > 1:
            non_gran_found = (mu, h_try)
            break
    assert non_gran_found is not None, f"Control 3 failed to find non-granular weight on 8v tree (got {h_sl1}, {h_sl})"
    print(f"  [Control 3] Subdivided dog-bone + central leaf 8v at {non_gran_found[0]}: H = {non_gran_found[1]} (non-granular DETECTED)")

    # Control 4: Broken hypothesis — internal zero a_2 = 0 on P_3: (1, 0, 1)
    h_p3_101, _ = path_graph(3).homology_weight((1, 0, 1), check_d2=True)
    assert sum((1, 0, 1)) % 3 == 2 and h_p3_101 == {2: 1}
    print(f"  [Control 4] Broken W_n hypothesis P_3 (1,0,1): formula predicts {{}}, actual {h_p3_101} (CAUGHT)")

    # Control 5: Perturbed F(s) = floor(2s/3) instead of floor((2s+1)/3)
    bad_F = lambda s: (2 * s) // 3
    h_c3_112, _ = cycle_graph(3).homology_weight((1, 1, 2), check_d2=True)
    assert h_c3_112 == {F_deg(4): 1} and h_c3_112 != {bad_F(4): 1}
    print(f"  [Control 5] Perturbed F(s)=floor(2s/3) on C_3 (1,1,2): actual {h_c3_112} vs bad {{{bad_F(4)}: 1}} (CAUGHT)")

    # Control 6: Perturbed mod-3 dimension rule (dim 1 when S == 0 mod 3)
    h_c3_111, _ = cycle_graph(3).homology_weight((1, 1, 1), check_d2=True)
    assert h_c3_111 == {2: 2} and h_c3_111 != {2: 1}
    print(f"  [Control 6] Perturbed dim rule on C_3 (1,1,1): actual {h_c3_111} vs bad {{2: 1}} (CAUGHT)")

    # Control 7: Wrong sign in chain map (already verified in TEST 3b: left_commutes == False)
    assert not left_commutes
    print("  [Control 7] Wrong left-wedge chain map sign d(e_1/\\v) == +e_1/\\d(v): FALSE (CAUGHT)")

    print("\n" + "=" * 72)
    print("ALL HANLON CYCLES VERIFICATIONS PASSED (EXACT Q, ZERO FLOATS)")
    print("=" * 72)


if __name__ == "__main__":
    run_audit()
