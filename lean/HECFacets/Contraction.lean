namespace HECFacets

/-- Read bit `i` (0-indexed, MSB-first) of a bitstring encoded as `x : Nat` of width `m`. -/
def bitAt (m : Nat) (x : Nat) (i : Fin m) : Bool :=
  x.testBit (m - 1 - i.val)

/-- Sum of `g k` for `k = 0, ..., n - 1`. -/
def sumFin : (n : Nat) → (Fin n → Nat) → Nat
  | 0, _ => 0
  | n + 1, g => sumFin n (fun i => g i.castSucc) + g (Fin.last n)

/-- Hamming distance between two bitstrings of width `m` encoded as `Nat`. -/
def hammingDistNat (m : Nat) (x y : Nat) : Nat :=
  sumFin m (fun i => if bitAt m x i != bitAt m y i then 1 else 0)

/-- Encode a vertex cut-membership profile `bits : Fin m → Bool` as an integer in `Fin (2 ^ m)` (MSB-first). -/
def encodeBitsAux : (k : Nat) → (Fin k → Bool) → Nat
  | 0, _ => 0
  | k + 1, bits => 2 * encodeBitsAux k (fun i => bits i.castSucc) + (if bits (Fin.last k) then 1 else 0)

theorem encodeBitsAux_lt (k : Nat) (bits : Fin k → Bool) :
    encodeBitsAux k bits < 2 ^ k := by
  induction k with
  | zero =>
    simp [encodeBitsAux]
  | succ k ih =>
    simp only [encodeBitsAux, Nat.pow_succ]
    have hlt := ih (fun i => bits i.castSucc)
    cases h : bits (Fin.last k) <;> simp <;> omega

def encodeBits (m : Nat) (bits : Fin m → Bool) : Fin (2 ^ m) :=
  ⟨encodeBitsAux m bits, encodeBitsAux_lt m bits⟩

theorem bitAt_encodeBits (m : Nat) (bits : Fin m → Bool) (i : Fin m) :
    bitAt m (encodeBits m bits).val i = bits i := by
  have testBit_encodeBitsAux_lt (k : Nat) (bits : Fin k → Bool) (j : Nat) (hj : j < k) :
      (encodeBitsAux k bits).testBit j = bits ⟨k - 1 - j, by omega⟩ := by
    induction k generalizing j with
    | zero =>
      omega
    | succ k ih =>
      simp only [encodeBitsAux]
      cases j with
      | zero =>
        have hlast : (⟨k + 1 - 1 - 0, by omega⟩ : Fin (k + 1)) = Fin.last k := by
          apply Fin.ext; simp [Fin.last]
        rw [hlast]
        cases hb : bits (Fin.last k) <;> simp [Nat.testBit_zero]
      | succ j' =>
        have hj' : j' < k := by omega
        have hdiv : (2 * encodeBitsAux k (fun i => bits i.castSucc) +
            if bits (Fin.last k) then 1 else 0) / 2 =
            encodeBitsAux k (fun i => bits i.castSucc) := by
          cases bits (Fin.last k) <;> simp <;> omega
        rw [Nat.testBit_succ, hdiv, ih (fun i => bits i.castSucc) j' hj']
        have heq : (⟨k - 1 - j', by omega⟩ : Fin k).castSucc = ⟨k + 1 - 1 - (j' + 1), by omega⟩ := by
          apply Fin.ext
          simp [Fin.castSucc]
          omega
        rw [heq]
  unfold bitAt encodeBits
  have hj : m - 1 - i.val < m := by omega
  rw [testBit_encodeBitsAux_lt m bits (m - 1 - i.val) hj]
  have heq : (⟨m - 1 - (m - 1 - i.val), by omega⟩ : Fin m) = i := by
    apply Fin.ext
    dsimp
    omega
  rw [heq]

theorem sumFin_zero (n : Nat) : sumFin n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [sumFin, ih]

theorem sumFin_add (n : Nat) (g h : Fin n → Nat) :
    sumFin n (fun i => g i + h i) = sumFin n g + sumFin n h := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumFin]
    rw [ih (fun i => g i.castSucc) (fun i => h i.castSucc)]
    omega

theorem sumFin_mul_right (n : Nat) (g : Fin n → Nat) (w : Nat) :
    sumFin n (fun i => g i * w) = sumFin n g * w := by
  induction n with
  | zero => simp [sumFin]
  | succ n ih =>
    simp only [sumFin]
    rw [ih (fun i => g i.castSucc), Nat.add_mul]

theorem sumFin_congr (n : Nat) (g h : Fin n → Nat) (heq : ∀ i, g i = h i) :
    sumFin n g = sumFin n h := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumFin]
    rw [ih (fun i => g i.castSucc) (fun i => h i.castSucc) (fun i => heq i.castSucc), heq (Fin.last n)]

theorem hammingDistNat_self (m x : Nat) : hammingDistNat m x x = 0 := by
  unfold hammingDistNat
  have h0 : sumFin m (fun i => if bitAt m x i != bitAt m x i then 1 else 0) = sumFin m (fun _ => 0) := by
    apply sumFin_congr
    intro i
    cases bitAt m x i <;> rfl
  rw [h0, sumFin_zero]

theorem hammingDistNat_triangle (m x y z : Nat) :
    hammingDistNat m x z ≤ hammingDistNat m x y + hammingDistNat m y z := by
  have sumFin_le (n : Nat) (g h : Fin n → Nat) (hle : ∀ i, g i ≤ h i) :
      sumFin n g ≤ sumFin n h := by
    induction n with
    | zero => exact Nat.le_refl 0
    | succ n ih =>
      simp only [sumFin]
      exact Nat.add_le_add (ih (fun i => g i.castSucc) (fun i => h i.castSucc) (fun i => hle i.castSucc)) (hle (Fin.last n))
  unfold hammingDistNat
  rw [← sumFin_add]
  apply sumFin_le
  intro i
  cases bitAt m x i <;> cases bitAt m y i <;> cases bitAt m z i <;> decide

/-- Flip bit `i` (0-indexed, MSB-first) of `x : Fin (2 ^ m)`. -/
def flipBit (m : Nat) (x : Fin (2 ^ m)) (i : Fin m) : Fin (2 ^ m) :=
  encodeBits m (fun j => if j == i then !(bitAt m x.val j) else bitAt m x.val j)

theorem bitAt_flipBit (m : Nat) (x : Fin (2 ^ m)) (i j : Fin m) :
    bitAt m (flipBit m x i).val j = if j == i then !(bitAt m x.val j) else bitAt m x.val j := by
  unfold flipBit
  rw [bitAt_encodeBits]

theorem fin_eq_of_bitAt_eq {m : Nat} {x y : Fin (2 ^ m)}
    (h : ∀ i : Fin m, bitAt m x.val i = bitAt m y.val i) : x = y := by
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < m
  · have hi := h ⟨m - 1 - j, by omega⟩
    unfold bitAt at hi
    have heq : m - 1 - (m - 1 - j) = j := by omega
    rwa [heq] at hi
  · have hpow : 2 ^ m ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) (by omega)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le x.isLt hpow),
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le y.isLt hpow)]

theorem exists_diff_bit_of_ne {m : Nat} {x y : Fin (2 ^ m)} (hne : x ≠ y) :
    ∃ i : Fin m, bitAt m x.val i ≠ bitAt m y.val i := by
  suffices h : ¬(∀ i : Fin m, bitAt m x.val i = bitAt m y.val i) by
    have : ∃ i : Fin m, bitAt m x.val i != bitAt m y.val i := by
      -- Constructive search on Fin m for a differing bit.
      by_cases hex : ∃ i : Fin m, bitAt m x.val i != bitAt m y.val i
      · exact hex
      · exfalso
        apply h
        intro i
        cases hx : bitAt m x.val i <;> cases hy : bitAt m y.val i
        · rfl
        · exact absurd ⟨i, by simp [hx, hy]⟩ hex
        · exact absurd ⟨i, by simp [hx, hy]⟩ hex
        · rfl
    rcases this with ⟨i, hi⟩
    refine ⟨i, ?_⟩
    intro heq
    rw [heq] at hi
    cases bitAt m y.val i <;> simp at hi
  intro hall
  exact hne (fin_eq_of_bitAt_eq hall)

theorem hammingDistNat_flipBit_step {m : Nat} (x y : Fin (2 ^ m)) (i : Fin m)
    (hdiff : bitAt m x.val i ≠ bitAt m y.val i) :
    hammingDistNat m x.val y.val = hammingDistNat m (flipBit m x i).val y.val + 1 := by
  have sumFin_indicator_add_one (n : Nat) (g : Fin n → Nat) (i : Fin n) :
      sumFin n (fun j => g j + if j == i then 1 else 0) = sumFin n g + 1 := by
    induction n with
    | zero => exact Fin.elim0 i
    | succ n ih =>
      simp only [sumFin]
      refine Fin.lastCases ?_ ?_ i
      · have hcast : sumFin n (fun j => g j.castSucc + if j.castSucc == Fin.last n then 1 else 0) =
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
        have hcast : sumFin n (fun j => g j.castSucc + if j.castSucc == i'.castSucc then 1 else 0) =
                     sumFin n (fun j => g j.castSucc + if j == i' then 1 else 0) := by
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
  unfold hammingDistNat
  rw [← sumFin_indicator_add_one m _ i]
  apply sumFin_congr
  intro j
  rw [bitAt_flipBit]
  by_cases hji : j = i
  · subst hji
    simp only [beq_self_eq_true, ↓reduceIte]
    cases hx : bitAt m x.val j <;> cases hy : bitAt m y.val j
    · exact absurd (hx.trans hy.symm) hdiff
    · rfl
    · rfl
    · exact absurd (hx.trans hy.symm) hdiff
  · have hbf : (j == i) = false := beq_false_of_ne hji
    simp [hbf]

/-- Edge contraction on `{0,1}^M` implies contraction on all pairs. -/
theorem edge_contraction_implies_all_pairs {M R : Nat}
    (f : Fin (2 ^ M) → Fin (2 ^ R))
    (hedge : ∀ (x : Fin (2 ^ M)) (i : Fin M),
      hammingDistNat R (f x).val (f (flipBit M x i)).val ≤ 1) :
    ∀ x y : Fin (2 ^ M),
      hammingDistNat R (f x).val (f y).val ≤ hammingDistNat M x.val y.val := by
  suffices hmain : ∀ (d : Nat) (x y : Fin (2 ^ M)),
      hammingDistNat M x.val y.val = d →
      hammingDistNat R (f x).val (f y).val ≤ d by
    intro x y
    exact hmain (hammingDistNat M x.val y.val) x y rfl
  intro d
  induction d with
  | zero =>
    intro x y hd
    by_cases hxy : x = y
    · subst hxy
      rw [hammingDistNat_self]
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
    have hstep : hammingDistNat M x.val y.val = hammingDistNat M x'.val y.val + 1 :=
      hammingDistNat_flipBit_step x y i hi
    have hd' : hammingDistNat M x'.val y.val = d := by omega
    have htri := hammingDistNat_triangle R (f x).val (f x').val (f y).val
    have h1 : hammingDistNat R (f x).val (f x').val ≤ 1 := hedge x i
    have h2 := ih x' y hd'
    omega

/-- Weighted cut value of a vertex partition `cut : Fin V → Bool` on an undirected weighted edge list. -/
def cutWeight {V : Nat} (edges : List (Fin V × Fin V × Nat)) (cut : Fin V → Bool) : Nat :=
  match edges with
  | [] => 0
  | (u, v, w) :: rest =>
    (if cut u != cut v then w else 0) + cutWeight rest cut

theorem sumFin_cutWeight_eq_edge_sum {V m : Nat}
    (edges : List (Fin V × Fin V × Nat)) (cuts : Fin m → Fin V → Bool) :
    sumFin m (fun i => cutWeight edges (cuts i)) =
      match edges with
      | [] => 0
      | (u, v, w) :: rest =>
        sumFin m (fun i => if cuts i u != cuts i v then 1 else 0) * w +
        sumFin m (fun i => cutWeight rest (cuts i)) := by
  cases edges with
  | nil =>
    simpa [cutWeight] using sumFin_zero m
  | cons e rest =>
    rcases e with ⟨u, v, w⟩
    simp only [cutWeight]
    rw [sumFin_add]
    have h1 : sumFin m (fun i => if cuts i u != cuts i v then w else 0) =
              sumFin m (fun i => (if cuts i u != cuts i v then 1 else 0) * w) := by
      apply sumFin_congr
      intro i
      cases (cuts i u != cuts i v) <;> simp
    rw [h1, sumFin_mul_right]

/-- Induced RHS cut family obtained by applying a map `f : Fin (2^M) → Fin (2^R)` pointwise to
    the LHS cut-membership profile of every vertex. -/
def inducedRhsCut {V M R : Nat}
    (f : Fin (2 ^ M) → Fin (2 ^ R))
    (lhsCuts : Fin M → Fin V → Bool)
    (r : Fin R) (v : Fin V) : Bool :=
  bitAt R (f (encodeBits M (fun l => lhsCuts l v))).val r

/-- A Hamming contraction `f : Fin (2^M) → Fin (2^R)` induces `R` cuts whose total weight is at most
    the total weight of any `M` input cuts on a graph with non-negative `Nat` edge weights. -/
theorem contraction_implies_cut_inequality {V M R : Nat}
    (f : Fin (2 ^ M) → Fin (2 ^ R))
    (hcontr : ∀ x y : Fin (2 ^ M), hammingDistNat R (f x).val (f y).val ≤ hammingDistNat M x.val y.val)
    (edges : List (Fin V × Fin V × Nat))
    (lhsCuts : Fin M → Fin V → Bool) :
    sumFin R (fun r => cutWeight edges (inducedRhsCut f lhsCuts r)) ≤
      sumFin M (fun l => cutWeight edges (lhsCuts l)) := by
  induction edges with
  | nil =>
    rw [sumFin_cutWeight_eq_edge_sum, sumFin_cutWeight_eq_edge_sum]
    exact Nat.le_refl 0
  | cons e rest ih =>
    rcases e with ⟨u, v, w⟩
    rw [sumFin_cutWeight_eq_edge_sum, sumFin_cutWeight_eq_edge_sum]
    dsimp only
    let xu : Fin (2 ^ M) := encodeBits M (fun l => lhsCuts l u)
    let xv : Fin (2 ^ M) := encodeBits M (fun l => lhsCuts l v)
    have hL : sumFin M (fun l => if lhsCuts l u != lhsCuts l v then 1 else 0) =
              hammingDistNat M xu.val xv.val := by
      unfold hammingDistNat
      apply sumFin_congr
      intro l
      rw [bitAt_encodeBits M (fun l => lhsCuts l u) l, bitAt_encodeBits M (fun l => lhsCuts l v) l]
    have hR : sumFin R (fun r => if inducedRhsCut f lhsCuts r u != inducedRhsCut f lhsCuts r v then 1 else 0) =
              hammingDistNat R (f xu).val (f xv).val := by
      rfl
    rw [hL, hR]
    have hedge : hammingDistNat R (f xu).val (f xv).val * w ≤ hammingDistNat M xu.val xv.val * w :=
      Nat.mul_le_mul_right w (hcontr xu xv)
    exact Nat.add_le_add hedge ih

/-- If `f` maps each party's input bitstring to its output bitstring and the input cuts are homologous
    to the left-hand regions, then the induced cuts are homologous to the right-hand regions. -/
theorem boundary_homology_preserved {V N M R : Nat}
    (f : Fin (2 ^ M) → Fin (2 ^ R))
    (occL : Fin (N + 1) → Fin (2 ^ M))
    (occR : Fin (N + 1) → Fin (2 ^ R))
    (hbdy_map : ∀ p : Fin (N + 1), f (occL p) = occR p)
    (bdy : Fin (N + 1) → Fin V)
    (lhsCuts : Fin M → Fin V → Bool)
    (hlhs_hom : ∀ (p : Fin (N + 1)) (l : Fin M), lhsCuts l (bdy p) = bitAt M (occL p).val l) :
    ∀ (p : Fin (N + 1)) (r : Fin R), inducedRhsCut f lhsCuts r (bdy p) = bitAt R (occR p).val r := by
  intro p r
  unfold inducedRhsCut
  have henc : encodeBits M (fun l => lhsCuts l (bdy p)) = occL p := by
    apply fin_eq_of_bitAt_eq
    intro l
    rw [bitAt_encodeBits, hlhs_hom p l]
  rw [henc, hbdy_map p]

end HECFacets
