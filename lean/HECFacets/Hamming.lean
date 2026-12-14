namespace HECFacets

/-- Hamming distance between two bitstrings represented as `List Bool` of equal length. -/
def hammingDistBits (x y : List Bool) : Nat :=
  match x, y with
  | [], [] => 0
  | a :: as, b :: bs => (if a != b then 1 else 0) + hammingDistBits as bs
  | _, _ => 0

/-- Weighted Hamming distance between two bitstrings with `Nat` weights. -/
def weightedHammingDist (w : List Nat) (x y : List Bool) : Nat :=
  match w, x, y with
  | [], _, _ => 0
  | _, [], _ => 0
  | _, _, [] => 0
  | wi :: ws, a :: as, b :: bs =>
    (if a != b then wi else 0) + weightedHammingDist ws as bs

end HECFacets
