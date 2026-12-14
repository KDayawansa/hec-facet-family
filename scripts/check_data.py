"""Exact integer and rational checks of the data files in data/ (Python 3 standard library only)."""
import itertools
import json
import re
from fractions import Fraction
from pathlib import Path

DATA_DIR = Path(__file__).resolve().parent.parent / "data"


def load_json(name):
    with open(DATA_DIR / name, encoding="utf-8") as fh:
        return json.load(fh)


def subsets(N):
    return [frozenset(c) for r in range(1, N + 1) for c in itertools.combinations(range(1, N + 1), r)]


def ham(a, b):
    return bin(a ^ b).count("1")


def wham(a, b, weights):
    diff = a ^ b
    n = len(weights)
    return sum(w for i, w in enumerate(weights) if (diff >> (n - 1 - i)) & 1)


def check(cond, msg):
    if not cond:
        raise SystemExit("FAILED: " + msg)
    print("ok  " + msg)


def canon(X, N):
    """Pure-state symmetry: S(X) = S([N+1] \\ X)."""
    return frozenset(range(1, N + 2)) - X if N + 1 in X else X


def vec(terms, N):
    """Convert a list of (coeff, region) terms into the S-basis vector on [N]."""
    v = {}
    for c, X in terms:
        X = canon(frozenset(X), N)
        if X:
            v[X] = v.get(X, 0) + c
    return [v.get(s, 0) for s in subsets(N)]


def parse(s):
    """Parse 'S(12) + 2*S(345) >= S(1) + ...' into a list of (coeff, region) pairs."""
    out = []
    for side, sg in zip(s.split(">="), (1, -1)):
        for c, r in re.findall(r"(?:(\d+)\*)?S\(([^)]*)\)", side):
            out.append((sg * int(c or 1), {int(p) for p in re.findall(r"\{(\d+)\}|(\d)", r) for p in p if p}))
    return out


def negI3(X, Y, Z, W=frozenset()):
    """-I_3(X:Y:Z|W) expanded in the S-basis."""
    return [
        (1, X | Y | W), (1, X | Z | W), (1, Y | Z | W), (1, W),
        (-1, X | Y | Z | W), (-1, X | W), (-1, Y | W), (-1, Z | W),
    ]


def is_superbalanced(v, N):
    """Return True iff v vanishes on every two-party star vector K_2(p, q)."""
    S = subsets(N)
    for p, q in itertools.combinations(range(1, N + 2), 2):
        val = sum(c for c, X in zip(v, S) if (p in X) != (q in X))
        if val != 0:
            return False
    return True


def main():
    # (a) K_{2,3} state metric and the 48-entry capF7 transducer: all-pairs contraction
    T = load_json("k23_cells_capF7.json")
    phi = lambda s, t: 0 if s == t else (2 if (s in (0, 4)) == (t in (0, 4)) else 1)
    ini = {int(x): tuple(v) for x, v in T["init_K23"]["table"].items()}
    stp = {tuple(map(int, k.split(","))): tuple(v) for k, v in T["step_K23"]["table"].items()}
    cap = {(int(k[0]), int(k[2:], 2)): int(v, 2) for k, v in T["capF7"]["table"].items()}
    check(
        all(phi(ini[a][0], ini[b][0]) + (ini[a][1] != ini[b][1]) <= ham(a, b) for a in ini for b in ini),
        "initK23 contraction (64 pairs)",
    )
    check(
        all(phi(stp[p][0], stp[q][0]) + ham(stp[p][1], stp[q][1]) <= phi(p[0], q[0]) + ham(p[1], q[1]) for p in stp for q in stp),
        "stepK23 contraction (400 pairs)",
    )
    check(
        all(ham(cap[p], cap[q]) <= phi(p[0], q[0]) + ham(p[1], q[1]) for p in cap for q in cap),
        "capF7 contraction (400 pairs)",
    )
    thr = T["capF7"]["thresholds"]
    check(
        all(
            (cap[(s, x)] >> (4 - i) & 1) == ((t["weights_x"][0] * (x >> 1) + t["weights_x"][1] * (x & 1)) >= t["thresholds_by_state"][s])
            for i, t in enumerate(thr)
            for (s, x) in cap
        ),
        "capF7 equals five integer threshold functions y_i = [w_i.x >= theta_i(s)]",
    )
    check(ini[0] == (4, False) and stp[(4, 0)] == (4, 0) and cap[(4, 0)] == 0, "purifier word 0...0 maps to state O and output 0...0")

    # (b) Generate the capF7 family for k = 0, 1, 2 and check symmetry orbits
    def generate_capF7(k):
        N = 5 + k
        kind = {p: ("a" if (p - 5) % 2 else "b") for p in range(6, N + 1)}
        init_in = {1: 4, 2: 7, 3: 2, 4: 1, 5: 7}
        cap_in = {1: 3, 2: 2, 3: 1, 4: 2, 5: 1}
        for p, t in kind.items():
            init_in[p], cap_in[p] = (7, 3) if t == "a" else (0, 1)
        lhs = [{p for p in init_in if init_in[p] >> (2 - i) & 1} for i in range(3)]
        st = {p: ini[init_in[p]][0] for p in init_in}
        rhs = [{p for p in init_in if ini[init_in[p]][1]}]
        for t in range(1, k + 1):
            u = {p: {0: 3, 1: 0, 2: 3, 3: 1, 4: 0}[st[p]] for p in st}
            u[5 + t] = 0 if kind[5 + t] == "a" else 2
            lhs += [{p for p in u if u[p] >> (1 - i) & 1} for i in range(2)]
            y = {p: stp[(st[p], u[p])][1] for p in st}
            st = {p: stp[(st[p], u[p])][0] for p in st}
            rhs += [{p for p in y if y[p] >> (1 - i) & 1} for i in range(2)]
        lhs += [{p for p in cap_in if cap_in[p] >> (1 - i) & 1} for i in range(2)]
        rhs += [{p for p in st if cap[(st[p], cap_in[p])] >> (4 - i) & 1} for i in range(5)]
        return N, vec([(1, X) for X in lhs] + [(-1, X) for X in rhs], N)

    def equivalent(v, w, N):
        target = {s: c for s, c in zip(subsets(N), w) if c}
        hits = 0
        for p in itertools.permutations(range(1, N + 2)):
            img = {canon(frozenset(p[i - 1] for i in s), N): c for s, c in zip(subsets(N), v) if c}
            hits += img == target
        return hits

    for k, key in enumerate(["k0_N5", "k1_N6", "k2_N7"]):
        N, v = generate_capF7(k)
        check(v == vec(parse(T["expected_inequalities"][key]), N), "capF7 transducer output equals " + key)
    _, v0 = generate_capF7(0)
    check(equivalent(v0, vec(parse(T["I5"]), 5), 5) > 0, "capF7 k = 0 member is S_6-equivalent to I_5")
    _, v2 = generate_capF7(2)
    I7 = vec(parse(T["I7"]), 7)
    check(equivalent(v2, I7, 7) == 0, "capF7 k = 2 member is S_8-inequivalent to I_7 (0/40320 matches)")
    check((equivalent(v2, v2, 7), equivalent(I7, I7, 7)) == (2, 14), "stabilizer orders in S_8: 2 (capF7 k = 2) vs. 14 (I_7)")

    # (c) Closed form of F_{6+k}: S-basis vs. tripartite form at purifier O (k = 0..8) and F6..F9 coefficients
    def F(k):
        N, a, b = 6 + k, (k + 1) // 2, k // 2
        A = {2} | {7 + 2 * s for s in range(a)}
        B = {3} | {8 + 2 * t for t in range(b)}
        Z = lambda t: {4, 5} | {7 + 2 * s for s in range(t, a)}
        P = lambda t: {3} | {8 + 2 * s for s in range(t)}
        L = [
            (2, {1, 4} | B), (1, {1, 6} | B), (3, {1, 4, 5}), (2, {1, 4, 6}), (1, {4, 6} | A),
            (1, {4, 6} | B), (1, {5, 6} | B), (2, {1, 5, 6} | A), (1, {4, 5} | A),
            (1, Z(0) | {6}), (3 - k % 2, {4, 5} | B),
        ]
        L += [(1, Z(s) | P(s)) for s in range(a)] + [(1, Z(t + 1) | P(t) | {6}) for t in range(b)]
        R = [
            (1, A), (2, {1, 4}), (1, {1, 5}), (2, {1, 6}), (2, {4} | B), (1, {5} | B),
            (1, {6} | B), (1, {4, 6}), (1, {5, 6} | A), (2, {1, 4, 5} | B),
            (1, {1, 4, 6} | B), (2, {1, 4, 5, 6} | A),
        ] + ([(3, {4, 5})] if k == 0 else [(2, {4, 5}), (1, Z(0))])
        R += [(1, Z(t + 1) | P(t)) for t in range(b)] + [(1, Z(t) | P(t) | {6}) for t in range(a)]
        R += [(1, {4, 5, 6} | B)] * (1 - k % 2)
        terms = L + [(-c, X) for c, X in R]
        f = frozenset
        Zp = lambda t: f({4} | {7 + 2 * s for s in range(t, a)})
        tf = (
            2 * negI3(f({1}), f(B), f({5}), f({4}))
            + negI3(f({1}), f(B), f({4}), f({6}))
            + negI3(f({1, 5}), f({6} | A), f({4}))
            + negI3(f({1, 6}), f({5} | A), f({4}))
            + negI3(f(A), f({5}), f({6}))
            + negI3(f({3}), Zp(0), f({6}), f({5}))
        )
        for t in range(1, b + 1):
            tf += negI3(Zp(t), f({6}), f({8 + 2 * (t - 1)}), f({5}) | P(t - 1))
        return N, vec(terms, N), vec(tf, N), 7 + b, terms

    for k in range(9):
        N, sb, tf, nt, _ = F(k)
        check(sb == tf, f"F_{N}: S-basis closed form equals {nt}-term tripartite form at purifier O (zero residual)")

    defs = load_json("family_coefficients.json")["instances"]
    check(
        all(F(k)[1] == defs[f"F{6 + k}"]["coeffs"] for k in range(4)),
        "closed form equals published F6, F7, F8, F9 coefficient vectors",
    )

    # Closed-form K-basis pairings kappa_M = <F_{6+k}, K(M)> vs. direct pairings and kbasis_spectra.json (k = 0..5)
    kb = load_json("kbasis_spectra.json")["instances"]
    coarse = [(c + (X == {4, 5}), X) for c, X in F(0)[4] if X != {4, 5, 6}]
    ok = n = 0
    for k in range(6):
        N, terms, al, bl = 6 + k, F(k)[4], set(range(7, 7 + k, 2)), set(range(8, 7 + k, 2))
        hist_by_sector = {}
        for p in range(1, (N + 1) // 2 + 1):
            psi = lambda x: min(x, 2 * p - x)
            sec = {}
            for M in map(set, itertools.combinations(range(1, N + 2), 2 * p)):
                m = {r: int(r in M) for r in range(1, 7)}
                lA = len(M & al)
                mb = {**m, 2: m[2] + lA, 3: m[3] + len(M & bl)}
                cnt = sum(
                    m[4] + m[5] + len({q for q in M & (bl | {3}) if q < t}) + len({q for q in M & al if q > t}) == p - 1
                    for t in M & al
                )
                kap = sum(c * psi(sum(mb[r] for r in X)) for c, X in coarse) + psi(m[4] + m[5] + m[6] + lA) - psi(m[4] + m[5] + lA)
                direct = sum(c * psi(len(X & M)) for c, X in terms)
                ok += (kap + 2 * m[6] * cnt == direct)
                n += 1
                sec[str(direct)] = sec.get(str(direct), 0) + 1
            hist_by_sector[f"K{2 * p}"] = sec
        check(hist_by_sector == kb[f"k{k}_n{N}"]["sector_value_histograms"], f"K-basis histograms match kbasis_spectra.json for F_{N}")
    check(ok == n == 4026, f"closed-form K-basis pairings agree with direct pairings on {ok}/{n} vectors (k = 0..5)")

    # (d) Tripartite form (general TF and STF) at every purifier for F6, F7, G1, and K_{2,4} N=7 at purifier O
    TF = load_json("tripartite_forms.json")
    K24_data = load_json("k24_families.json")
    K24_vecs = K24_data["coefficient_vectors"]

    def tfvec(dec, N):
        lab = lambda s: frozenset(N + 1 if t == "O" else (7 if t == "a1" else int(t)) for t in re.findall(r"a1|O|\d", s))
        out = []
        for d in dec:
            if not (isinstance(d["coeff"], int) and d["coeff"] > 0):
                raise SystemExit("FAILED: TF coefficient not in Z>0")
            out += [(d["coeff"] * c, X) for c, X in negI3(lab(d["X"]), lab(d["Y"]), lab(d["Z"]), lab(d["W"]))]
        return vec(out, N)

    for name, N, target in [("F6", 6, F(0)[1]), ("F7", 7, F(1)[1]), ("G1", 6, K24_vecs["inequality_k0_n6"]["coeffs"])]:
        rows = TF[name + "_all_purifiers"]
        good = all(tfvec(r["general_tf_decomposition"], N) == target and tfvec(r["stf_decomposition"], N) == target for r in rows)
        check(good and len(rows) == N + 1, f"{name}: Z>=0 general TF and STF reproduce the inequality for all {N + 1} purifiers")
    check(
        tfvec(TF["k24_k1_tf"]["k24_k1_n7_pur_O_min_general_tf"], 7) == K24_vecs["inequality_k1_n7"]["coeffs"],
        "K_{2,4} k = 1 (N = 7): 6-term general TF at purifier O",
    )

    def k4_spectrum(v, N):
        S = subsets(N)
        hist = {}
        for M in map(set, itertools.combinations(range(1, N + 2), 4)):
            val = sum(c * min(len(X & M), 4 - len(X & M)) for c, X in zip(v, S) if c)
            hist[str(val)] = hist.get(str(val), 0) + 1
        return hist

    check(k4_spectrum(v0, 5) == {"0": 10, "2": 5}, "capF7 k = 0 (N = 5) K(4) spectrum matches {0:10, 2:5}")

    # (e) K_{2,4} init/step/cap contraction checks and generation of N = 6..9 vectors (C5)
    def gen_k24(fam, k):
        N = 6 + k
        ini24 = {int(kk): tuple(v) for kk, v in fam["init_K24"]["table"].items()}
        stp24 = {tuple(map(int, kk.split(","))): tuple(v) for kk, v in fam["step_K24"]["table"].items()}
        cap24 = fam["cap_G1"]
        ct = cap24["cap_table"]
        x_pins = fam["init_K24"]["x_pins"]
        movers = fam["step_K24"]["movers"]
        u_anchors = [int(b, 2) for b in fam["step_K24"]["u_anchors"]]
        u_movers = [int(b, 2) for b in fam["step_K24"]["u_movers"]]
        c_in = fam["step_K24"]["c_in"]
        c_out = fam["step_K24"]["c_out"]
        base_role = {int(p): r for p, r in cap24["role_map"].items() if int(p) <= 6}
        base_cap_in = {}
        for p in range(1, 7):
            w = 0
            for _, reg in cap24["lhs_cap"]:
                w = (w << 1) | (1 if p in reg else 0)
            base_cap_in[p] = w
        num_movers = len(movers)
        init_in = {p: x_pins[base_role[p]] for p in range(1, 7)}
        init_in[N + 1] = x_pins[5]
        cap_in = dict(base_cap_in)
        cap_in[N + 1] = 0
        role_to_party = {1: 1, 2: 2, 3: 3, 4: 4}
        mover_step, mover_slot = {}, {}
        for idx in range(k):
            p = 7 + idx
            slot = idx % num_movers
            src, dst = movers[slot]
            init_in[p] = x_pins[src]
            cap_in[p] = base_cap_in[role_to_party[dst]]
            mover_step[p] = idx // num_movers
            mover_slot[p] = slot

        lhs = [(1, {p for p in init_in if (init_in[p] >> (3 - i)) & 1}) for i in range(4)]
        st = {p: ini24[init_in[p]][0] for p in init_in}
        rhs = [(1, {p for p in init_in if (ini24[init_in[p]][1] >> (1 - i)) & 1}) for i in range(2)]

        n_steps = (k + num_movers - 1) // num_movers
        for t in range(n_steps):
            u = {p: (u_movers[mover_slot[p]] if p in mover_step and mover_step[p] == t else u_anchors[st[p]]) for p in st}
            lhs += [(1, {p for p in u if (u[p] >> (c_in - 1 - i)) & 1}) for i in range(c_in)]
            y = {p: stp24[(st[p], u[p])][1] for p in st}
            st = {p: stp24[(st[p], u[p])][0] for p in st}
            rhs += [(1, {p for p in y if (y[p] >> (c_out - 1 - i)) & 1}) for i in range(c_out)]

        alpha_cap = cap24["alpha_cap"]
        R_cap = cap24["R_cap_unit"]
        lhs += [(alpha_cap[i], {p for p in cap_in if (cap_in[p] >> (len(alpha_cap) - 1 - i)) & 1}) for i in range(len(alpha_cap))]
        rhs += [(1, {p for p in st if (ct[st[p]][cap_in[p]] >> (R_cap - 1 - i)) & 1}) for i in range(R_cap)]
        return vec(lhs + [(-c, X) for c, X in rhs], N)

    for fname, fam in K24_data["families"].items():
        phi24 = fam["phi"]
        ini24 = {int(kk): tuple(v) for kk, v in fam["init_K24"]["table"].items()}
        stp24 = {tuple(map(int, kk.split(","))): tuple(v) for kk, v in fam["step_K24"]["table"].items()}
        ct = fam["cap_G1"]["cap_table"]
        alpha_cap = fam["cap_G1"]["alpha_cap"]
        check(
            all(phi24[ini24[a][0]][ini24[b][0]] + ham(ini24[a][1], ini24[b][1]) <= ham(a, b) for a in ini24 for b in ini24),
            f"{fname}: init_K24 contraction ({len(ini24) ** 2} pairs)",
        )
        check(
            all(phi24[stp24[p][0]][stp24[q][0]] + ham(stp24[p][1], stp24[q][1]) <= phi24[p[0]][q[0]] + ham(p[1], q[1]) for p in stp24 for q in stp24),
            f"{fname}: step_K24 contraction ({len(stp24) ** 2} pairs)",
        )
        check(
            all(
                ham(ct[s1][x1], ct[s2][x2]) <= phi24[s1][s2] + wham(x1, x2, alpha_cap)
                for s1 in range(6) for x1 in range(64) for s2 in range(6) for x2 in range(64)
            ),
            f"{fname}: cap_G1 contraction (147456 pairs)",
        )
        k3_key = "3ladder_inequality_k3_n9" if "3ladder" in fname else "2ladder_inequality_k3_n9"
        for k, ck in [(0, "inequality_k0_n6"), (1, "inequality_k1_n7"), (2, "inequality_k2_n8"), (3, k3_key)]:
            v = gen_k24(fam, k)
            inst_key = f"k{k}_n{6 + k}"
            check(
                v == K24_vecs[ck]["coeffs"]
                and is_superbalanced(v, 6 + k)
                and k4_spectrum(v, 6 + k) == fam["instances"][inst_key]["k4_spectrum"],
                f"{fname} k = {k} (N = {6 + k}): matches {ck}, superbalanced, and K(4) spectrum matches",
            )

    # (f) F6 saturating stars: 62 positive-weight stars saturate F6 and have rational rank 62
    F6 = F(0)[1]
    S6 = subsets(6)

    def star(w):
        tot = sum(w.values())
        return [min(sum(w.get(p, 0) for p in X), tot - sum(w.get(p, 0) for p in X)) for X in S6]

    stars = [star({int(p): x for p, x in s["arm_weights"].items()}) for s in load_json("F6_saturating_stars.json")["stars"]]
    check(len(stars) == 62 and all(sum(a * b for a, b in zip(F6, s)) == 0 for s in stars), "62 star graphs saturate F6")

    def rank(M):
        M = [[Fraction(x) for x in r] for r in M]
        r = 0
        for c in range(len(M[0])):
            piv = next((i for i in range(r, len(M)) if M[i][c]), None)
            if piv is None:
                continue
            M[r], M[piv] = M[piv], M[r]
            for i in range(len(M)):
                if i != r and M[i][c]:
                    M[i] = [x - M[i][c] / M[r][c] * y for x, y in zip(M[i], M[r])]
            r += 1
        return r

    check(rank(stars) == 62, "saturating star vectors have rational rank 62 = 2^6 - 2")
    check(sum(a * b for a, b in zip(F6, star({1: 1, 2: 1, 3: 1, 4: 1}))) == 6, "K_4 star on parties 1234 gives F6 = 6 > 0")

    # (g) Rational Farkas certificate y in Q^63 on F6, SA, MMI, and G1..G4
    FC = load_json("F6_farkas_certificate.json")
    den = FC["common_denominator"]
    pos_six = {s: i for i, s in enumerate(S6)}
    fy = [Fraction(v) for v in FC["farkas_y"]]
    fY = [int(v * den) for v in fy]
    check(len(fy) == 63 and all(Fraction(a, den) == b for a, b in zip(fY, fy)), "F6_farkas_certificate.json has 63 rationals over 2^54")
    f6_dot = sum(c * v for c, v in zip(F6, fy))
    check(f6_dot == Fraction(FC["F6_dot_y"]) < 0, f"F6 . y = {f6_dot} < 0")

    def min_s7_dot(terms):
        return Fraction(
            min(
                sum(c * fY[pos_six[m]] for c, X in terms if (m := canon(frozenset(p[i - 1] for i in X), 6)))
                for p in itertools.permutations(range(1, 8))
            ),
            den,
        )

    s7_checks = [
        ("SA", [(1, {1}), (1, {2}), (-1, {1, 2})]),
        ("MMI", negI3({1}, {2}, {3})),
    ]
    for gname in ("G1", "G2", "G3", "G4"):
        g_entry = FC["base_facets"][gname]
        g_vec = g_entry["coeffs"]
        check(g_vec == vec(parse(g_entry["formatted"]), 6), f"{gname}: formatted inequality matches coefficient vector")
        s7_checks.append((gname, [(c, S6[i]) for i, c in enumerate(g_vec) if c]))
    check(FC["base_facets"]["G1"]["coeffs"] == K24_vecs["inequality_k0_n6"]["coeffs"], "G1 matches K_{2,4} k = 0 vector")
    check(FC["base_facets"]["G2"]["coeffs"] == generate_capF7(1)[1], "G2 matches capF7 k = 1 vector")
    for nm, trms in s7_checks:
        check(min_s7_dot(trms) > 0, f"Farkas certificate strictly positive on all 5040 S_7 images of {nm}")

    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
