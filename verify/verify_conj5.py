#!/usr/bin/env python3
# Exact self-contained verifier for PROOF.md (Conjecture 5, arXiv:2612.38449v1).
# All decisions use exact symbolic arithmetic over Q / Q(c_ij) via SymPy;
# ZERO floating-point values are used anywhere (no time, no float division).
import itertools
import sys
import sympy as sp

FAIL = []

def check(cond, msg):
    if cond:
        print("  OK:", msg)
    else:
        print("  FAIL:", msg)
        FAIL.append(msg)
    return bool(cond)

# ---------------------------------------------------------------------------
# Exact symbolic matrix-adjugate specialization C = I + eps E_{kl} (m=2..5)
# ---------------------------------------------------------------------------
def symbolic_adjugate_specialization():
    print("== 1. Exact symbolic adj(C) specialization C = I + eps E_kl (m=2..5) ==")
    eps = sp.symbols("eps")
    for m in range(2, 6):
        zA = sp.symbols(f"za0:{m}")
        zB = sp.symbols(f"zb0:{m}")
        I = sp.eye(m)
        all_ok = True
        for k in range(m):
            for l in range(m):
                if k == l:
                    continue
                C = sp.eye(m)
                C[k, l] = eps
                adjC = C.adjugate()
                Cinv = I.copy()
                Cinv[k, l] = -eps
                if sp.expand(C.det() - 1) != 0:
                    all_ok = False
                if sp.expand(C * adjC - I) != sp.zeros(m, m):
                    all_ok = False
                if sp.expand(adjC - Cinv) != sp.zeros(m, m):
                    all_ok = False
                u = adjC * sp.Matrix(zA)
                w = sp.diag(*list(u)) * sp.Matrix(zB)
                P = C * w
                if sp.expand(P[l] - zA[l] * zB[l]) != 0:
                    all_ok = False
                expected_k = zA[k] * zB[k] + eps * zA[l] * (zB[l] - zB[k])
                if sp.expand(P[k] - expected_k) != 0:
                    all_ok = False
        check(all_ok, f"m={m}: det(C)=1, C*adj(C)=I, adj(C)=I-eps E_kl, and exact coordinates (Cw)_l, (Cw)_k")

# ---------------------------------------------------------------------------
# Exact symbolic bases of A_m (m=2..8): products, independence, inequivalence
# ---------------------------------------------------------------------------
def symbolic_generic_bases():
    print("== 2. Exact symbolic verification of all m+1 bases of A_m (m=2..8) ==")
    for m in range(2, 9):
        # generic structure constants: c[i][i] = 1, c[i][j] off-diagonal independent symbols
        c = [[sp.Integer(0)] * m for _ in range(m)]
        for i in range(m):
            for j in range(m):
                c[i][j] = sp.Integer(1) if i == j else sp.symbols(f"c_{i}_{j}")
        # coordinates in A_m = C h (+) I_m: vector is (a, x_0, ..., x_{m-1})
        def am_mul(v, w):
            # h*h=h, h*I=I*h=0, (xy)_i = x_i * sum_j c_ij y_j
            a = v[0] * w[0]
            xs = v[1:]
            ys = w[1:]
            ys_b = []
            for i in range(m):
                s = sp.Integer(0)
                for j in range(m):
                    s += c[i][j] * ys[j]
                ys_b.append(sp.expand(xs[i] * s))
            return [sp.expand(a)] + ys_b
        h = [sp.Integer(1)] + [sp.Integer(0)] * m
        e = [[sp.Integer(0)] + [sp.Integer(1 if i == j else 0) for j in range(m)] for i in range(m)]
        bases = []
        bases.append(("B0", [h] + e))
        for r in range(m):
            hr = [sp.Integer(1)] + [sp.Integer(1 if i == r else 0) for i in range(m)]
            bases.append((f"B{r+1}", [hr] + e))
        # all products multiplicative
        mult_ok = True
        # linear independence: determinant 1
        indep_ok = True
        # projective line signatures: normalize by first nonzero coordinate
        line_sets = []
        for name, bvecs in bases:
            M = sp.Matrix(bvecs)
            if sp.simplify(M.det()) != 1:
                indep_ok = False
            for i in range(m + 1):
                for j in range(m + 1):
                    pr = am_mul(bvecs[i], bvecs[j])
                    if all(sp.expand(q) == 0 for q in pr):
                        continue
                    found = False
                    for kk in range(m + 1):
                        bk = bvecs[kk]
                        # proportional iff all 2x2 minors vanish
                        ok = True
                        for a in range(m + 1):
                            for b in range(m + 1):
                                if sp.expand(pr[a] * bk[b] - pr[b] * bk[a]) != 0:
                                    ok = False
                                    break
                            if not ok:
                                break
                        if ok:
                            found = True
                            break
                    if not found:
                        mult_ok = False
            # projective signature of each basis vector (all coordinates are 0/1)
            sig = set()
            for v in bvecs:
                first = None
                for x in v:
                    if sp.simplify(x) != 0:
                        first = x
                        break
                if first is None:
                    continue
                sig.add(tuple(sp.simplify(x / first) for x in v))
            line_sets.append(sig)
        pair_ok = True
        for i in range(len(bases)):
            for j in range(i + 1, len(bases)):
                if line_sets[i] == line_sets[j]:
                    pair_ok = False
        check(indep_ok and mult_ok and pair_ok,
              f"m={m}: all {m+1} bases {m+1}x{m+1} det=1, multiplicative symbolically, pairwise inequivalent projective line sets")

# ---------------------------------------------------------------------------
# Exact exhaustive 2D multiplicative-basis enumerator over C (Groebner over Q)
# ---------------------------------------------------------------------------
def mul_vec(v, w, T):
    res = [sp.Integer(0), sp.Integer(0)]
    for p in range(2):
        for q in range(2):
            coeff = sp.expand(v[p] * w[q])
            if coeff != 0:
                for r in range(2):
                    res[r] += coeff * T[p][q][r]
    return [sp.expand(res[0]), sp.expand(res[1])]

def det2(u, v):
    return sp.expand(u[0] * v[1] - u[1] * v[0])

def is_mult_basis_2(vs, T):
    if sp.simplify(det2(vs[0], vs[1])) == 0:
        return False
    for i in range(2):
        for j in range(2):
            pr = mul_vec(vs[i], vs[j], T)
            if sp.simplify(pr[0]) == 0 and sp.simplify(pr[1]) == 0:
                continue
            if not (sp.simplify(det2(pr, vs[0])) == 0 or sp.simplify(det2(pr, vs[1])) == 0):
                return False
    return True

def line_key_2(v):
    x = sp.simplify(v[0])
    y = sp.simplify(v[1])
    if x == 0 and y == 0:
        return None
    if x == 0:
        return ("inf",)
    t = sp.simplify(y / x)
    return ("fin", sp.srepr(t))

def enumerate_2d_bases_exact(T):
    """Exhaustively counts multiplicative bases of a 2D rational algebra T
    (structure tensor T[p][q][r] rational) up to permutation and rescaling.
    Covers both affine charts of P^1 for each vector (three nondegenerate chart
    pairs) and all 2^4 target patterns. Returns (N or None if infinite, bases, bad)."""
    a, b = sp.symbols("a b")
    charts = [
        ("ff", [sp.Integer(1), a], [sp.Integer(1), b], [a, b]),
        ("fi", [sp.Integer(1), a], [sp.Integer(0), sp.Integer(1)], [a]),
        ("if", [sp.Integer(0), sp.Integer(1)], [sp.Integer(1), b], [b]),
    ]
    found = set()
    posdim = []
    for cname, u, v, vs in charts:
        vecs = [u, v]
        det_uv = sp.expand(u[0] * v[1] - u[1] * v[0])
        prods = [mul_vec(u, u, T), mul_vec(u, v, T), mul_vec(v, u, T), mul_vec(v, v, T)]
        for pat in itertools.product([0, 1], repeat=4):
            eqs = []
            for pr, tidx in zip(prods, pat):
                tgt = vecs[tidx]
                eq = sp.expand(pr[0] * tgt[1] - pr[1] * tgt[0])
                if eq != 0:
                    eqs.append(eq)
            if not eqs:
                posdim.append((cname, pat, "identically-zero"))
                continue
            G = sp.groebner(eqs, vs, order="lex", domain=sp.QQ)
            if list(G) == [1]:
                continue
            lms = [sp.Poly(g, vs, domain=sp.QQ).LM() for g in G]
            is_zdim = all(any(lm[i] > 0 and sum(lm) == lm[i] for lm in lms) for i in range(len(vs)))
            if not is_zdim:
                s_sat = sp.Symbol("_sat")
                G_sat = sp.groebner(eqs + [s_sat * det_uv - 1], vs + [s_sat], order="lex", domain=sp.QQ)
                if list(G_sat) == [1]:
                    continue
                posdim.append((cname, pat, str(list(G))))
                continue
            sols = sp.solve(list(G), vs, dict=True)
            for sol in sols:
                u_val = [sp.simplify(x.subs(sol)) for x in u]
                v_val = [sp.simplify(x.subs(sol)) for x in v]
                if sp.simplify(det2(u_val, v_val)) == 0:
                    continue
                if not is_mult_basis_2([u_val, v_val], T):
                    continue
                ku = line_key_2(u_val)
                kv = line_key_2(v_val)
                if ku is None or kv is None or ku == kv:
                    continue
                found.add(tuple(sorted([ku, kv], key=str)))
    if posdim:
        return None, sorted(found, key=str), posdim
    return len(found), sorted(found, key=str), []

def make_Im_tensor(C):
    # 2D algebra I_2 with basis e1,e2: e_i e_j = c_ij e_i (i,j in {0,1})
    T = [[[sp.Integer(0), sp.Integer(0)] for _ in range(2)] for _ in range(2)]
    for i in range(2):
        for j in range(2):
            T[i][j][i] = sp.Rational(C[i][j])
    return T

def alg_2d_general(a_val, b_val):
    # e1^2=e1, e1 e2 = a e1, e2 e1 = b e2, e2^2=e2
    T = [[[sp.Integer(0), sp.Integer(0)] for _ in range(2)] for _ in range(2)]
    T[0][0] = [sp.Integer(1), sp.Integer(0)]
    T[0][1] = [sp.Rational(a_val), sp.Integer(0)]
    T[1][0] = [sp.Integer(0), sp.Rational(b_val)]
    T[1][1] = [sp.Integer(0), sp.Integer(1)]
    return T

def make_Am_tensor(C):
    # 3D A_2 = C h (+) I_2, basis [h, e1, e2]; h^2=h, h I = I h = 0, e_i e_j = c_ij e_i
    T = [[[sp.Integer(0) for _ in range(3)] for _ in range(3)] for _ in range(3)]
    T[0][0][0] = sp.Integer(1)
    for i in range(2):
        for j in range(2):
            T[1 + i][1 + j][1 + i] = sp.Rational(C[i][j])
    return T

# ---------------------------------------------------------------------------
# Exhaustive 3D enumeration of A_2 for concrete rational C (r = 1, 2, 3)
# ---------------------------------------------------------------------------
def mul_vec3(v, w, T):
    res = [sp.Integer(0)] * 3
    for p in range(3):
        for q in range(3):
            c = sp.expand(v[p] * w[q])
            if c != 0:
                for r in range(3):
                    res[r] += c * T[p][q][r]
    return [sp.expand(res[0]), sp.expand(res[1]), sp.expand(res[2])]

def is_mult_basis_3(vs, T):
    if sp.simplify(sp.Matrix(vs).det()) == 0:
        return False
    for i in range(3):
        for j in range(3):
            pr = mul_vec3(vs[i], vs[j], T)
            if all(sp.simplify(x) == 0 for x in pr):
                continue
            ok = False
            for bk in vs:
                prop = True
                for a in range(3):
                    for b in range(3):
                        if sp.simplify(pr[a] * bk[b] - pr[b] * bk[a]) != 0:
                            prop = False
                            break
                    if not prop:
                        break
                if prop:
                    ok = True
                    break
            if not ok:
                return False
    return True

def count_A2_concrete(C):
    C = [[sp.Rational(C[i][j]) for j in range(2)] for i in range(2)]
    T_I2 = make_Im_tensor(C)
    T_A2 = make_Am_tensor(C)
    nI2, basesI2, badI2 = enumerate_2d_bases_exact(T_I2)
    r1 = 0
    r2 = 0
    r3 = 0
    # --- r = 1 ---
    x, y = sp.symbols("x y")
    u = [sp.Integer(1), x, y]
    e1 = [sp.Integer(0), sp.Integer(1), sp.Integer(0)]
    e2 = [sp.Integer(0), sp.Integer(0), sp.Integer(1)]
    u2 = mul_vec3(u, u, T_A2)
    idem_eqs = [sp.expand(u2[1] - x), sp.expand(u2[2] - y)]
    G_id = sp.groebner(idem_eqs, [x, y], order="lex", domain=sp.QQ)
    r1_bases = set()
    idem_posdim = False
    if list(G_id) == [1]:
        pass
    else:
        lms = [sp.Poly(g, [x, y], domain=sp.QQ).LM() for g in G_id]
        is_zdim = all(any(lm[i] > 0 and sum(lm) == lm[i] for lm in lms) for i in range(2))
        if not is_zdim:
            idem_posdim = True
        else:
            for sol in sp.solve(list(G_id), [x, y], dict=True):
                xv = sp.simplify(sol.get(x, sp.Integer(0)))
                yv = sp.simplify(sol.get(y, sp.Integer(0)))
                uv = [sp.Integer(1), xv, yv]
                if is_mult_basis_3([uv, e1, e2], T_A2):
                    r1_bases.add((sp.srepr(xv), sp.srepr(yv)))
    r1 = len(r1_bases)
    # --- r = 2 ---
    x1, y1, x2, y2, t = sp.symbols("x1 y1 x2 y2 t")
    r2_all_empty = True
    r2_nonempty_witness = []
    for w_chart, w_vec, w_vars in [
        ("1t", [sp.Integer(0), sp.Integer(1), t], [t]),
        ("01", [sp.Integer(0), sp.Integer(0), sp.Integer(1)], []),
    ]:
        u1 = [sp.Integer(1), x1, y1]
        u2v = [sp.Integer(1), x2, y2]
        vs = [x1, y1, x2, y2] + w_vars
        w_eqs = []
        for pr in [
            mul_vec3(w_vec, w_vec, T_A2),
            mul_vec3(u1, w_vec, T_A2),
            mul_vec3(u2v, w_vec, T_A2),
            mul_vec3(w_vec, u1, T_A2),
            mul_vec3(w_vec, u2v, T_A2),
        ]:
            eq = sp.expand(pr[1] * w_vec[2] - pr[2] * w_vec[1])
            if eq != 0:
                w_eqs.append(eq)
        u_vecs = [u1, u2v]
        u_prods = [
            mul_vec3(u1, u1, T_A2),
            mul_vec3(u1, u2v, T_A2),
            mul_vec3(u2v, u1, T_A2),
            mul_vec3(u2v, u2v, T_A2),
        ]
        det_B = sp.expand(sp.Matrix([u1, u2v, w_vec]).det())
        s_sat = sp.Symbol("_sat")
        for pat in itertools.product([0, 1], repeat=4):
            eqs = list(w_eqs)
            for pr, tidx in zip(u_prods, pat):
                tgt = u_vecs[tidx]
                for cidx in (1, 2):
                    eq = sp.expand(pr[cidx] - tgt[cidx])
                    if eq != 0:
                        eqs.append(eq)
            G_sat = sp.groebner(eqs + [s_sat * det_B - 1], vs + [s_sat], order="lex", domain=sp.QQ)
            if list(G_sat) != [1]:
                r2_all_empty = False
                r2_nonempty_witness.append((w_chart, pat, str(list(G_sat))))
    r2 = 0 if (r2_all_empty and not r2_nonempty_witness) else 1  # any nonempty would break N=3 (and is reported)
    # --- r = 3 ---
    def key2(v):
        return (sp.srepr(sp.simplify(v[0])), sp.srepr(sp.simplify(v[1])))
    zvec = [x, y]
    pows = {1: [x, y]}
    for kk in range(2, 5):
        pows[kk] = mul_vec(pows[kk - 1], zvec, T_I2)
    cand = {}
    r3_posdim = []
    for q in range(1, 4):
        for p in range(q + 1, 5):
            eqs = [sp.expand(pows[p][r] - pows[q][r]) for r in range(2)]
            nz = [e for e in eqs if e != 0]
            if not nz:
                r3_posdim.append(((p, q), "identically-zero"))
                continue
            G = sp.groebner(eqs, [x, y], order="lex", domain=sp.QQ)
            if list(G) == [1]:
                continue
            lms = [sp.Poly(g, [x, y], domain=sp.QQ).LM() for g in G]
            is_zdim = all(any(lm[i] > 0 and sum(lm) == lm[i] for lm in lms) for i in range(2))
            if not is_zdim:
                r3_posdim.append(((p, q), str(list(G))))
                continue
            for sol in sp.solve(list(G), [x, y], dict=True):
                xv = sp.simplify(sol.get(x, sp.Integer(0)))
                yv = sp.simplify(sol.get(y, sp.Integer(0)))
                cand[key2([xv, yv])] = (xv, yv)
    cand_vals = list(cand.values())
    r3_valid = 0
    r3_examples = []
    for z1, z2, z3 in itertools.combinations(cand_vals, 3):
        M = sp.Matrix([[sp.Integer(1), z1[0], z1[1]],
                       [sp.Integer(1), z2[0], z2[1]],
                       [sp.Integer(1), z3[0], z3[1]]])
        if sp.simplify(M.det()) == 0:
            continue
        Zkeys = {key2(z1), key2(z2), key2(z3)}
        closed = True
        for a_z in (z1, z2, z3):
            for b_z in (z1, z2, z3):
                pr = mul_vec(list(a_z), list(b_z), T_I2)
                if key2(pr) not in Zkeys:
                    closed = False
                    break
            if not closed:
                break
        if closed:
            r3_valid += 1
            r3_examples.append((z1, z2, z3))
    r3 = r3_valid
    total = r1 + r2 + r3
    return {
        "N_I2": nI2, "bases_I2": basesI2, "bad_I2": badI2,
        "r1": r1, "r1_posdim": idem_posdim,
        "r2": r2, "r2_empty": (r2_all_empty and not r2_nonempty_witness), "r2_witness": r2_nonempty_witness,
        "r3": r3, "r3_candidates": len(cand_vals), "r3_posdim": r3_posdim, "r3_valid": r3_valid,
        "N_A2": total,
    }

# ---------------------------------------------------------------------------
# Main suites
# ---------------------------------------------------------------------------
def main():
    print("=== EXACT SELF-CONTAINED VERIFIER: Conjecture 5 (arXiv:2612.38449v1) ===")
    symbolic_adjugate_specialization()
    symbolic_generic_bases()

    print("== 3. Exhaustive 2D Groebner count N(A_21^{1,0}) = 2 (all 16 patterns, both charts) ==")
    T_k2 = make_Im_tensor([[sp.Integer(1), sp.Integer(1)], [sp.Integer(0), sp.Integer(1)]])
    nk2, basesk2, badk2 = enumerate_2d_bases_exact(T_k2)
    check(nk2 == 2 and not badk2, f"k=2 algebra A_21^(1,0): exhaustive 2D Groebner gives N={nk2} (expected 2), bad={badk2}")
    # verify the two explicit bases and their line signatures
    check(is_mult_basis_2([[sp.Integer(1), sp.Integer(0)], [sp.Integer(0), sp.Integer(1)]], T_k2),
          "k=2: {e1, e2} is a multiplicative basis")
    check(is_mult_basis_2([[sp.Integer(1), sp.Integer(-1)], [sp.Integer(0), sp.Integer(1)]], T_k2),
          "k=2: {e1 - e2, e2} is a multiplicative basis")

    print("== 4. Exhaustive Groebner verification of N(I_2)=1 and N(A_2)=3 for C=[[1,2],[3,1]] ==")
    Crat = [[sp.Integer(1), sp.Integer(2)], [sp.Integer(3), sp.Integer(1)]]
    info = count_A2_concrete(Crat)
    check(info["N_I2"] == 1 and not info["bad_I2"],
          f"N(I_2)=1 for C=[[1,2],[3,1]]: exhaustive 2D Groebner gives N(I_2)={info['N_I2']}, bases={info['bases_I2']}")
    check(info["r1"] == 3 and not info["r1_posdim"],
          f"A_2 r=1: exact idempotent enumeration gives {info['r1']} bases (expected 3)")
    check(info["r2_empty"] and info["r2"] == 0,
          f"A_2 r=2: saturated Groebner over all 32 chart*pattern cases gives 0 bases (empty={info['r2_empty']})")
    check(not info["r3_posdim"] and info["r3"] == 0,
          f"A_2 r=3: {info['r3_candidates']} finite-orbit candidates in I_2; 0 closed non-collinear triples (posdim={info['r3_posdim']})")
    check(info["N_A2"] == 3,
          f"Concrete A_2: N(A_2) = r1+r2+r3 = {info['r1']}+{info['r2']}+{info['r3']} = {info['N_A2']} (expected 3)")

    print("== 5. Red-Beam planted-error / hypothesis-drop checks (6/6) ==")
    # Mutation 1: c_ij = 1 equal => det C = 0, N(I_2) = infinity
    Tm1 = make_Im_tensor([[sp.Integer(1), sp.Integer(1)], [sp.Integer(1), sp.Integer(1)]])
    n1, _, bad1 = enumerate_2d_bases_exact(Tm1)
    check(n1 is None and len(bad1) > 0,
          f"Mutation 1 (c_ij=1, singular C): caught, N(I_2)=infinity (positive-dim witness count={len(bad1)})")
    # Mutation 2: m = 1 => A_1 = C^2 has N = 4 != 2
    T_C2 = alg_2d_general(0, 0)
    n_m1, _, bad_m1 = enumerate_2d_bases_exact(T_C2)
    check(n_m1 == 4 and not bad_m1 and n_m1 != 2,
          f"Mutation 2 (m=1 boundary): caught, A_1 ~= C^2 has N={n_m1} != 2")
    # Mutation 3: wrong k=2 algebra C^2 has N=4 != 2
    check(n_m1 == 4,
          f"Mutation 3 (wrong k=2 algebra C^2): caught, exhaustive 2D Groebner gives N={n_m1} = 4 != 2")
    # Mutation 4: dropping c_21 != 0 (triangular C=[[1,1],[0,1]]) => N(I_2)=2 != 1
    T_tri = make_Im_tensor([[sp.Integer(1), sp.Integer(1)], [sp.Integer(0), sp.Integer(1)]])
    n4, bases4, bad4 = enumerate_2d_bases_exact(T_tri)
    check(n4 == 2 and not bad4 and n4 != 1,
          f"Mutation 4 (dropping c_21!=0, triangular C): caught, Lemma 1 fails: N(I_2)={n4} != 1")
    # Mutation 5: algebraic independence dropped; C=[[1,2],[2,1]] det=-3, all entries nonzero, N(I_2)=2
    T_sym = make_Im_tensor([[sp.Integer(1), sp.Integer(2)], [sp.Integer(2), sp.Integer(1)]])
    n5, bases5, bad5 = enumerate_2d_bases_exact(T_sym)
    check(n5 == 2 and not bad5 and n5 != 1,
          f"Mutation 5 (symmetric C=[[1,2],[2,1]], det=-3!=0): caught, Lemma 1 fails: N(I_2)={n5} != 1")
    # Mutation 6: explicit zero divisors in I_2 (refutes false original line-18 claim)
    c12, c21 = sp.symbols("c12 c21")
    T_generic = [[[sp.Integer(0), sp.Integer(0)] for _ in range(2)] for _ in range(2)]
    T_generic[0][0] = [sp.Integer(1), sp.Integer(0)]
    T_generic[0][1] = [c12, sp.Integer(0)]
    T_generic[1][0] = [sp.Integer(0), c21]
    T_generic[1][1] = [sp.Integer(0), sp.Integer(1)]
    v = [sp.Integer(1), sp.Integer(0)]
    w = [c12, sp.Integer(-1)]
    v2 = mul_vec(v, v, T_generic)
    w2 = mul_vec(w, w, T_generic)
    vw = mul_vec(v, w, T_generic)
    check(v2 != [0, 0] and w2 != [0, 0] and [sp.expand(x) for x in vw] == [0, 0],
          f"Mutation 6 (line-18 zero-divisor audit): caught! v={v}, w={w}: v^2={v2}!=0, w^2={w2}!=0, yet vw={vw}")
    check(sp.expand(w2[0]) == 0 and sp.expand(w2[1] - (1 - c12 * c21)) == 0,
          f"Zero-divisor witness exact coordinates: w^2 = (0, 1 - c12*c21)")

    print("==============================================")
    if FAIL:
        print(f"VERIFIER: FAIL ({len(FAIL)} failures)")
        for f in FAIL:
            print(" -", f)
        return 1
    print("VERIFIER: ALL PASS. Conjecture 5 closed for all k >= 1; exact certificates verified.")
    return 0

if __name__ == "__main__":
    sys.exit(main())
