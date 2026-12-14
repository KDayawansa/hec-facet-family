"""Verify the F6 Farkas certificate and orbit absence against an external N=6 facets.json file.

Usage:
    python3 scripts/check_farkas.py /path/to/facets.json

For every row F in facets.json and every permutation pi of {1..7} (purifier 7 included),
each subset X of {1..6} maps to pi(X), replaced by {1..7} \\ pi(X) if 7 in pi(X).
The script checks:
  1. F6's S_7-orbit does not appear among the rows of facets.json.
  2. F6 . y < 0 in exact rational arithmetic.
  3. <pi(F), y> > 0 for every row F and every pi in S_7, and reports the minimum pairing.
  4. Records any rows matching the S_7-orbits of the base facets G1-G4.
"""
import itertools
import json
import math
import multiprocessing as mp
import sys
from fractions import Fraction
from pathlib import Path

DATA_DIR = Path(__file__).resolve().parent.parent / "data"
SUBSETS_6 = [frozenset(c) for r in range(1, 7) for c in itertools.combinations(range(1, 7), r)]
IDX_6 = {s: i for i, s in enumerate(SUBSETS_6)}


def canon6(X):
    return frozenset(range(1, 8)) - X if 7 in X else X


def primitive_tuple(v):
    g = math.gcd(*[abs(x) for x in v if x])
    return tuple(x // g for x in v) if g else tuple(v)


def orbit_set(v):
    pv = primitive_tuple(v)
    out = set()
    for p in itertools.permutations(range(1, 8)):
        w = [0] * 63
        for j, c in enumerate(pv):
            if c:
                w[IDX_6[canon6(frozenset(p[a - 1] for a in SUBSETS_6[j]))]] += c
        out.add(tuple(w))
    return out


_G_PERMS_Y = None


def _init_worker(perms_y):
    global _G_PERMS_Y
    _G_PERMS_Y = perms_y


def _worker_min_chunk(rows):
    sp = math.sumprod
    perms_y = _G_PERMS_Y
    best = None
    best_row = -1
    for idx, r in rows:
        m = min(sp(r, yp) for yp in perms_y)
        if best is None or m < best:
            best = m
            best_row = idx
    return best, best_row


def min_pairing_all_perms(facets, fY):
    """Exact integer minimum of <pi(F), fY> over all rows F and all 5040 pi in S_7."""
    perms_idx = [
        [IDX_6[canon6(frozenset(p[a - 1] for a in s))] for s in SUBSETS_6]
        for p in itertools.permutations(range(1, 8))
    ]
    # Fast exact path if numpy is available (two 27-bit limbs in int64, overflow-checked).
    try:
        import numpy as np

        max_l1 = max(sum(abs(x) for x in r) for r in facets)
        mask = (1 << 27) - 1
        if max_l1 * mask < (1 << 62):
            Y_hi = np.array([[fY[k] >> 27 for k in pm] for pm in perms_idx], dtype=np.int64).T
            Y_lo = np.array([[fY[k] & mask for k in pm] for pm in perms_idx], dtype=np.int64).T
            best = None
            best_row = -1
            batch = 2000
            for start in range(0, len(facets), batch):
                F = np.array(facets[start : start + batch], dtype=np.int64)
                hi = F @ Y_hi
                lo = F @ Y_lo
                # Exact lower bound in int64: find candidate (row, perm) near minimum using float64,
                # or exact python int reconstruction on row minima.
                # Since max_l1 * mask < 2^62, lo fits in signed int64 and hi fits in signed int64;
                # to compare exact (hi << 27) + lo without overflow, find min_hi per row and check all cols near min.
                approx = hi.astype(np.float64) * float(1 << 27) + lo.astype(np.float64)
                j_min = np.argmin(approx, axis=1)
                for local_i in range(F.shape[0]):
                    j = int(j_min[local_i])
                    # Verify exact minimum over any perm within 1e-6 relative margin of approx min
                    row_approx = approx[local_i]
                    cand_js = np.where(row_approx <= row_approx[j] + max(1.0, abs(row_approx[j]) * 1e-9) + 1e6)[0]
                    for cj in cand_js:
                        val = (int(hi[local_i, cj]) << 27) + int(lo[local_i, cj])
                        if best is None or val < best:
                            best = val
                            best_row = start + local_i
            return best, best_row
    except ImportError:
        pass

    # Pure standard-library exact integer path (parallelized across available CPUs).
    perms_y = [[fY[k] for k in pm] for pm in perms_idx]
    n_workers = max(1, mp.cpu_count() or 1)
    indexed = list(enumerate(facets))
    chunk = max(1, (len(indexed) + n_workers * 8 - 1) // (n_workers * 8))
    chunks = [indexed[i : i + chunk] for i in range(0, len(indexed), chunk)]
    if n_workers == 1:
        _init_worker(perms_y)
        results = [_worker_min_chunk(c) for c in chunks]
    else:
        with mp.Pool(n_workers, initializer=_init_worker, initargs=(perms_y,)) as pool:
            results = pool.map(_worker_min_chunk, chunks)
    return min(results, key=lambda pair: pair[0])


def main():
    if len(sys.argv) < 2:
        raise SystemExit("Usage: python3 scripts/check_farkas.py <path/to/facets.json>")
    facets_path = Path(sys.argv[1])
    with open(facets_path, encoding="utf-8") as fh:
        facets = json.load(fh)
    with open(DATA_DIR / "F6_farkas_certificate.json", encoding="utf-8") as fh:
        cert = json.load(fh)
    with open(DATA_DIR / "family_coefficients.json", encoding="utf-8") as fh:
        F6 = json.load(fh)["instances"]["F6"]["coeffs"]

    den = cert["common_denominator"]
    fy = [Fraction(v) for v in cert["farkas_y"]]
    fY = [int(v * den) for v in fy]
    if len(fy) != 63 or not all(Fraction(a, den) == b for a, b in zip(fY, fy)):
        raise SystemExit("FAILED: invalid Farkas certificate vector")

    f6_dot = sum(c * v for c, v in zip(F6, fy))
    if not (f6_dot < 0):
        raise SystemExit(f"FAILED: F6 . y = {f6_dot} is not negative")

    print(f"facets.json rows: {len(facets)}")
    print(f"F6 . y = {f6_dot} ({float(f6_dot):.12g})")

    # Orbit absence of F6 and row lookup for G1-G4
    f6_orb = orbit_set(F6)
    base_orbs = {g: orbit_set(cert["base_facets"][g]["coeffs"]) for g in ("G1", "G2", "G3", "G4")}
    f6_hits = []
    base_hits = {g: [] for g in base_orbs}
    for idx, row in enumerate(facets):
        if len(row) != 63:
            raise SystemExit(f"FAILED: row {idx} has length {len(row)}, expected 63")
        pt = primitive_tuple(row)
        if pt in f6_orb:
            f6_hits.append(idx)
        for g, oset in base_orbs.items():
            if pt in oset:
                base_hits[g].append(idx)

    if f6_hits:
        raise SystemExit(f"FAILED: F6 orbit found at rows {f6_hits}")
    print("F6 S_7-orbit absent from facets.json (0 matches)")
    for g in ("G1", "G2", "G3", "G4"):
        print(f"base facet {g} orbit rows: {base_hits[g]}")

    # Exact pairing check over all 5040 S_7 permutations of every row
    min_num, min_row = min_pairing_all_perms(facets, fY)
    min_frac = Fraction(min_num, den)
    print(f"min <pi(F), y> over {len(facets)} rows x 5040 perms = {min_num}/{den} = {min_frac} ({float(min_frac):.12g}) at row {min_row}")
    if not (min_num > 0):
        raise SystemExit("FAILED: minimum pairing is not strictly positive")
    print("FARKAS CHECK PASSED")


if __name__ == "__main__":
    main()
