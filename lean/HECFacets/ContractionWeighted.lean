import HECFacets.Contraction

namespace HECFacets

/-!
Extends `HECFacets.Contraction` to weighted input Hamming distances and provides
bitwise helpers (`popcountLow`, `checkRange`) for checking finite contraction tables.
-/

/-- Weighted Hamming distance between two bitstrings of width `m` encoded as `Nat`,
    with axis weights `alpha : Fin m → Nat`. -/
def weightedHammingDistNat (m : Nat) (alpha : Fin m → Nat) (x y : Nat) : Nat :=
  sumFin m (fun i => if bitAt m x i != bitAt m y i then alpha i else 0)

theorem hammingDistNat_symm (m x y : Nat) :
    hammingDistNat m x y = hammingDistNat m y x := by
  unfold hammingDistNat
  apply sumFin_congr
  intro i
  cases bitAt m x i <;> cases bitAt m y i <;> rfl

/-- Undirected edge contraction (checking only edges where bit `i` flips from `false` to `true`)
    implies directed edge contraction in both directions by symmetry of Hamming distance. -/
theorem directed_of_undirected_weighted_edge {M R : Nat} (alpha : Fin M → Nat)
    (f : Fin (2 ^ M) → Fin (2 ^ R))
    (hundir : ∀ (x : Fin (2 ^ M)) (i : Fin M),
      bitAt M x.val i = false →
      hammingDistNat R (f x).val (f (flipBit M x i)).val ≤ alpha i) :
    ∀ (x : Fin (2 ^ M)) (i : Fin M),
      hammingDistNat R (f x).val (f (flipBit M x i)).val ≤ alpha i := by
  have flipBit_involutive {m : Nat} (x : Fin (2 ^ m)) (i : Fin m) :
      flipBit m (flipBit m x i) i = x := by
    apply fin_eq_of_bitAt_eq
    intro j
    rw [bitAt_flipBit, bitAt_flipBit]
    by_cases hji : j = i
    · subst hji
      simp
    · have hbf : (j == i) = false := beq_false_of_ne hji
      simp [hbf]
  intro x i
  cases hb : bitAt M x.val i
  · exact hundir x i hb
  · let x' := flipBit M x i
    have hb' : bitAt M x'.val i = false := by
      unfold x'
      rw [bitAt_flipBit]
      simp [hb]
    have hinv : flipBit M x' i = x := flipBit_involutive x i
    have h1 := hundir x' i hb'
    rw [hinv, hammingDistNat_symm] at h1
    exact h1

/-- Weighted edge contraction on `{0,1}^M` implies weighted contraction on all pairs. -/
theorem weighted_edge_contraction_implies_all_pairs {M R : Nat}
    (alpha : Fin M → Nat)
    (f : Fin (2 ^ M) → Fin (2 ^ R))
    (hedge : ∀ (x : Fin (2 ^ M)) (i : Fin M),
      hammingDistNat R (f x).val (f (flipBit M x i)).val ≤ alpha i) :
    ∀ x y : Fin (2 ^ M),
      hammingDistNat R (f x).val (f y).val ≤ weightedHammingDistNat M alpha x.val y.val := by
  have weightedHammingDistNat_flipBit_step {m : Nat} (alpha : Fin m → Nat)
      (x y : Fin (2 ^ m)) (i : Fin m)
      (hdiff : bitAt m x.val i ≠ bitAt m y.val i) :
      weightedHammingDistNat m alpha x.val y.val =
        weightedHammingDistNat m alpha (flipBit m x i).val y.val + alpha i := by
    have sumFin_indicator_add_weight (n : Nat) (g : Fin n → Nat) (i : Fin n) (w : Nat) :
        sumFin n (fun j => g j + if j == i then w else 0) = sumFin n g + w := by
      induction n with
      | zero => exact Fin.elim0 i
      | succ n ih =>
        simp only [sumFin]
        refine Fin.lastCases ?_ ?_ i
        · have hcast : sumFin n (fun j => g j.castSucc + if j.castSucc == Fin.last n then w else 0) =
                       sumFin n (fun j => g j.castSucc) := by
            apply sumFin_congr
            intro j
            have hne : (j.castSucc == Fin.last n) = false := by
              apply beq_false_of_ne
              intro heq
              have hv : j.val = n := congrArg Fin.val heq
              omega
            simp [hne]
          rw [hcast]
          simp
          omega
        · intro i'
          have hcast : sumFin n (fun j => g j.castSucc + if j.castSucc == i'.castSucc then w else 0) =
                       sumFin n (fun j => g j.castSucc + if j == i' then w else 0) := by
            apply sumFin_congr
            intro j
            have hiff : (j.castSucc == i'.castSucc) = (j == i') := by
              by_cases he : j = i'
              · subst he; simp
              · have h1 : (j == i') = false := beq_false_of_ne he
                have h2 : (j.castSucc == i'.castSucc) = false := by
                  apply beq_false_of_ne
                  intro hc
                  have hv : j.val = i'.val := by simpa [Fin.castSucc] using congrArg Fin.val hc
                  exact he (Fin.ext hv)
                rw [h1, h2]
            rw [hiff]
          have hlast : (Fin.last n == i'.castSucc) = false := by
            apply beq_false_of_ne
            intro heq
            have hv : n = i'.val := congrArg Fin.val heq
            omega
          rw [hcast, ih (fun j => g j.castSucc) i', hlast]
          simp
          omega
    unfold weightedHammingDistNat
    rw [← sumFin_indicator_add_weight m _ i (alpha i)]
    apply sumFin_congr
    intro j
    rw [bitAt_flipBit]
    by_cases hji : j = i
    · subst hji
      simp only [beq_self_eq_true, ↓reduceIte]
      cases hx : bitAt m x.val j <;> cases hy : bitAt m y.val j
      · exact absurd (hx.trans hy.symm) hdiff
      · simp
      · simp
      · exact absurd (hx.trans hy.symm) hdiff
    · have hbf : (j == i) = false := beq_false_of_ne hji
      simp [hbf]
  have weightedHammingDistNat_self (m : Nat) (alpha : Fin m → Nat) (x : Nat) :
      weightedHammingDistNat m alpha x x = 0 := by
    unfold weightedHammingDistNat
    have h0 : sumFin m (fun i => if bitAt m x i != bitAt m x i then alpha i else 0) =
              sumFin m (fun _ => 0) := by
      apply sumFin_congr
      intro i
      cases bitAt m x i <;> rfl
    rw [h0, sumFin_zero]
  suffices hmain : ∀ (d : Nat) (x y : Fin (2 ^ M)),
      hammingDistNat M x.val y.val = d →
      hammingDistNat R (f x).val (f y).val ≤ weightedHammingDistNat M alpha x.val y.val by
    intro x y
    exact hmain (hammingDistNat M x.val y.val) x y rfl
  intro d
  induction d with
  | zero =>
    intro x y hd
    by_cases hxy : x = y
    · subst hxy
      rw [hammingDistNat_self, weightedHammingDistNat_self]
      exact Nat.le_refl 0
    · exfalso
      rcases exists_diff_bit_of_ne hxy with ⟨i, hi⟩
      have hstep := hammingDistNat_flipBit_step x y i hi
      omega
  | succ d ih =>
    intro x y hd
    have hne : x ≠ y := by
      intro hxy
      subst hxy
      rw [hammingDistNat_self] at hd
      omega
    rcases exists_diff_bit_of_ne hne with ⟨i, hi⟩
    let x' := flipBit M x i
    have hstep_u : hammingDistNat M x.val y.val = hammingDistNat M x'.val y.val + 1 :=
      hammingDistNat_flipBit_step x y i hi
    have hstep_w : weightedHammingDistNat M alpha x.val y.val =
                   weightedHammingDistNat M alpha x'.val y.val + alpha i :=
      weightedHammingDistNat_flipBit_step alpha x y i hi
    have hd' : hammingDistNat M x'.val y.val = d := by omega
    have htri := hammingDistNat_triangle R (f x).val (f x').val (f y).val
    have h1 : hammingDistNat R (f x).val (f x').val ≤ alpha i := hedge x i
    have h2 := ih x' y hd'
    omega

theorem sumFin_weighted_cutWeight_eq_edge_sum {V m : Nat}
    (alpha : Fin m → Nat)
    (edges : List (Fin V × Fin V × Nat))
    (cuts : Fin m → Fin V → Bool) :
    sumFin m (fun i => alpha i * cutWeight edges (cuts i)) =
      match edges with
      | [] => 0
      | (u, v, w) :: rest =>
        sumFin m (fun i => if cuts i u != cuts i v then alpha i else 0) * w +
        sumFin m (fun i => alpha i * cutWeight rest (cuts i)) := by
  cases edges with
  | nil =>
    have h0 : sumFin m (fun i => alpha i * cutWeight ([] : List (Fin V × Fin V × Nat)) (cuts i)) =
              sumFin m (fun _ => 0) := by
      apply sumFin_congr
      intro i
      simp [cutWeight]
    rw [h0, sumFin_zero]
  | cons e rest =>
    rcases e with ⟨u, v, w⟩
    have hsplit : sumFin m (fun i => alpha i * cutWeight ((u, v, w) :: rest) (cuts i)) =
                  sumFin m (fun i =>
                    (if cuts i u != cuts i v then alpha i else 0) * w +
                    alpha i * cutWeight rest (cuts i)) := by
      apply sumFin_congr
      intro i
      simp only [cutWeight, Nat.mul_add]
      cases (cuts i u != cuts i v) <;> simp
    rw [hsplit, sumFin_add, sumFin_mul_right]

/-- A weighted Hamming contraction `f : Fin (2^M) → Fin (2^R)` induces `R` cuts whose total weight is
    at most the `alpha`-weighted sum of any `M` input cuts on a graph with `Nat` edge weights. -/
theorem weighted_contraction_implies_cut_inequality {V M R : Nat}
    (alpha : Fin M → Nat)
    (f : Fin (2 ^ M) → Fin (2 ^ R))
    (hcontr : ∀ x y : Fin (2 ^ M),
      hammingDistNat R (f x).val (f y).val ≤ weightedHammingDistNat M alpha x.val y.val)
    (edges : List (Fin V × Fin V × Nat))
    (lhsCuts : Fin M → Fin V → Bool) :
    sumFin R (fun r => cutWeight edges (inducedRhsCut f lhsCuts r)) ≤
      sumFin M (fun l => alpha l * cutWeight edges (lhsCuts l)) := by
  induction edges with
  | nil =>
    rw [sumFin_cutWeight_eq_edge_sum, sumFin_weighted_cutWeight_eq_edge_sum]
    exact Nat.le_refl 0
  | cons e rest ih =>
    rcases e with ⟨u, v, w⟩
    rw [sumFin_cutWeight_eq_edge_sum, sumFin_weighted_cutWeight_eq_edge_sum]
    dsimp only
    let xu : Fin (2 ^ M) := encodeBits M (fun l => lhsCuts l u)
    let xv : Fin (2 ^ M) := encodeBits M (fun l => lhsCuts l v)
    have hL : sumFin M (fun l => if lhsCuts l u != lhsCuts l v then alpha l else 0) =
              weightedHammingDistNat M alpha xu.val xv.val := by
      unfold weightedHammingDistNat
      apply sumFin_congr
      intro l
      rw [bitAt_encodeBits M (fun l => lhsCuts l u) l, bitAt_encodeBits M (fun l => lhsCuts l v) l]
    have hR : sumFin R (fun r => if inducedRhsCut f lhsCuts r u != inducedRhsCut f lhsCuts r v then 1 else 0) =
              hammingDistNat R (f xu).val (f xv).val := by
      rfl
    rw [hL, hR]
    have hedge : hammingDistNat R (f xu).val (f xv).val * w ≤
                 weightedHammingDistNat M alpha xu.val xv.val * w :=
      Nat.mul_le_mul_right w (hcontr xu xv)
    exact Nat.add_le_add hedge ih

/-! Bitwise equivalence lemmas for `flipBit` and `hammingDistNat`. -/

/-- When bit `i` (0-indexed MSB-first) of `x : Fin (2^m)` is `false`, flipping bit `i`
    equals `x.val + 2 ^ (m - 1 - i.val)`. -/
theorem flipBit_val_of_false {m : Nat} (x : Fin (2 ^ m)) (i : Fin m)
    (hf : bitAt m x.val i = false) :
    (flipBit m x i).val = x.val + 2 ^ (m - 1 - i.val) := by
  have testBit_add_two_pow_of_false {x k : Nat} (hfalse : x.testBit k = false) (j : Nat) :
      (x + 2 ^ k).testBit j = if j == k then true else x.testBit j := by
    induction k generalizing x j with
    | zero =>
      have hxmod : x % 2 = 0 := by
        have h0 := hfalse
        rw [Nat.testBit_zero] at h0
        have hmod : x % 2 = 0 ∨ x % 2 = 1 := Nat.mod_two_eq_zero_or_one x
        rcases hmod with h | h
        · exact h
        · simp [h] at h0
      cases j with
      | zero =>
        simp [Nat.testBit_zero]
        omega
      | succ j' =>
        rw [Nat.testBit_succ, Nat.testBit_succ]
        have hdiv : (x + 1) / 2 = x / 2 := by omega
        rw [hdiv]
        rfl
    | succ k' ih =>
      have hpow : 2 ^ (k' + 1) = 2 * 2 ^ k' := by
        rw [Nat.pow_succ, Nat.mul_comm]
      have hfk' : (x / 2).testBit k' = false := by
        rwa [Nat.testBit_succ] at hfalse
      cases j with
      | zero =>
        simp only [Nat.testBit_zero, hpow]
        have hmod : (x + 2 * 2 ^ k') % 2 = x % 2 := by omega
        rw [hmod]
        rfl
      | succ j' =>
        rw [Nat.testBit_succ, Nat.testBit_succ, hpow]
        have hdiv : (x + 2 * 2 ^ k') / 2 = x / 2 + 2 ^ k' := by omega
        rw [hdiv, ih hfk' j']
        have hbeq : ((j' + 1) == (k' + 1)) = (j' == k') := by
          by_cases h : j' = k'
          · subst h; simp
          · have h1 : (j' == k') = false := beq_false_of_ne h
            have h2 : ((j' + 1) == (k' + 1)) = false := beq_false_of_ne (by omega)
            rw [h1, h2]
        rw [hbeq]
  apply Nat.eq_of_testBit_eq
  intro j
  have htest_x : x.val.testBit (m - 1 - i.val) = false := hf
  rw [testBit_add_two_pow_of_false htest_x j]
  by_cases hj : j < m
  · let idx : Fin m := ⟨m - 1 - j, by omega⟩
    have hbit : (flipBit m x i).val.testBit j = bitAt m (flipBit m x i).val idx := by
      unfold bitAt idx
      have heq : m - 1 - (m - 1 - j) = j := by omega
      rw [heq]
    rw [hbit, bitAt_flipBit]
    by_cases hji : j = m - 1 - i.val
    · have hidx_eq : idx = i := by
        apply Fin.ext; dsimp [idx]; omega
      subst hidx_eq
      have hbeq : (j == m - 1 - idx.val) = true := by
        apply beq_iff_eq.mpr; dsimp [idx]; omega
      simp [hbeq, hf]
    · have hidx_ne : idx ≠ i := by
        intro h
        have hv : m - 1 - j = i.val := congrArg Fin.val h
        omega
      have hbeq1 : (idx == i) = false := beq_false_of_ne hidx_ne
      have hbeq2 : (j == m - 1 - i.val) = false := beq_false_of_ne hji
      rw [hbeq1, hbeq2]
      unfold bitAt idx
      have heq : m - 1 - (m - 1 - j) = j := by omega
      simp [heq]
  · have hpow : 2 ^ m ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) (by omega)
    have hlt1 : (flipBit m x i).val < 2 ^ j := Nat.lt_of_lt_of_le (flipBit m x i).isLt hpow
    have hlt2 : x.val < 2 ^ j := Nat.lt_of_lt_of_le x.isLt hpow
    have hneq : (j == m - 1 - i.val) = false := by
      apply beq_false_of_ne
      omega
    rw [Nat.testBit_lt_two_pow hlt1, Nat.testBit_lt_two_pow hlt2, hneq]
    rfl

/-- Popcount of the lowest `k` bits of `z : Nat`. -/
def popcountLow : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, z => popcountLow k (z >>> 1) + (z &&& 1)

theorem hammingDistNat_eq_popcountLow_xor (m x y : Nat) :
    hammingDistNat m x y = popcountLow m (x ^^^ y) := by
  have popcountLow_eq_sum_testBit (k z : Nat) :
      popcountLow k z = sumFin k (fun i => if z.testBit (k - 1 - i.val) then 1 else 0) := by
    have nat_and_one_eq_testBit_zero (z : Nat) :
        (z &&& 1) = if z.testBit 0 then 1 else 0 := by
      have h0 : z &&& 1 = z % 2 := Nat.and_one_is_mod z
      rw [h0, Nat.testBit_zero]
      have hmod : z % 2 = 0 ∨ z % 2 = 1 := Nat.mod_two_eq_zero_or_one z
      rcases hmod with h | h <;> simp [h]
    have testBit_shiftRight_one (z j : Nat) :
        (z >>> 1).testBit j = z.testBit (j + 1) := by
      rw [Nat.testBit_shiftRight]
      have heq : 1 + j = j + 1 := Nat.add_comm 1 j
      rw [heq]
    induction k generalizing z with
    | zero => rfl
    | succ k ih =>
      simp only [popcountLow, sumFin]
      rw [ih (z >>> 1), nat_and_one_eq_testBit_zero]
      have hlast : k + 1 - 1 - (Fin.last k).val = 0 := by simp [Fin.last]
      rw [hlast]
      congr 1
      apply sumFin_congr
      intro i
      rw [testBit_shiftRight_one]
      have hidx : k - 1 - i.val + 1 = k + 1 - 1 - i.castSucc.val := by
        simp [Fin.castSucc]
        omega
      rw [hidx]
  rw [popcountLow_eq_sum_testBit]
  unfold hammingDistNat bitAt
  apply sumFin_congr
  intro i
  rw [Nat.testBit_xor]

/-- Binary-tree range checker over `[lo, lo + 2^d)`. -/
def checkRange (P : Nat → Bool) : (d : Nat) → (lo : Nat) → Bool
  | 0, lo => P lo
  | d + 1, lo => checkRange P d lo && checkRange P d (lo + 2 ^ d)

theorem checkRange_sound (P : Nat → Bool) :
    ∀ (d lo : Nat), checkRange P d lo = true → ∀ v, lo ≤ v → v < lo + 2 ^ d → P v = true := by
  intro d
  induction d with
  | zero =>
    intro lo h v hlo hhi
    have hv : v = lo := by omega
    subst hv
    exact h
  | succ d ih =>
    intro lo h v hlo hhi
    simp only [checkRange, Bool.and_eq_true] at h
    rcases h with ⟨hleft, hright⟩
    by_cases hmid : v < lo + 2 ^ d
    · exact ih lo hleft v hlo hmid
    · have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by
        rw [Nat.pow_succ]; omega
      exact ih (lo + 2 ^ d) hright v (by omega) (by omega)

end HECFacets
