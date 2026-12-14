/-
  HECFacets/AllKFacetness.lean

  ALL-`k` (`∀ k : Nat`, `N = 6 + k ≥ 6`) FACET-DEFINING & PRIMITIVITY PROOF FOR `F_{6+k}`.

  Proves constructively in pure core Lean 4 (standard kernel foundations only) that for every `k : Nat`,
  the closed-form holographic entropy inequality `F_{6+k}` (`closedFormLHS k ≥ closedFormRHS k`):
    1. Is `ℤ`-primitive (`netCoeff k (sub_136B k) = 1` and `netCoeff k (sub_2A k) = -1`), and
    2. Is facet-defining of exact codimension 1 in `(2^{6+k} - 1)`-dimensional entropy space:
       every linear functional `C : (Fin (6 + k) → Bool) → Int` supported on non-empty subsets
       (`C (fun _ => false) = 0`) that vanishes on all strictly positive-edge-weight star/flower
       graphs saturating `F_{6+k}` is an exact integer multiple of `F_{6+k}`:
         `∃ lam : Int, ∀ A : Fin (6 + k) → Bool, C A = lam * netCoeff k (extendPhys A)`.
-/

import HECFacets.Saturation

namespace HECFacets

private theorem _nat_lt4_cases {n : Nat} (h : n < 4) :
    n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by
  match n with
  | 0 => exact .inl rfl
  | 1 => exact .inr (.inl rfl)
  | 2 => exact .inr (.inr (.inl rfl))
  | 3 => exact .inr (.inr (.inr rfl))
  | m + 4 => exact absurd (Nat.le_add_left 4 m) (Nat.not_le_of_gt h)

private theorem _nat_lt5_cases {n : Nat} (h : n < 5) :
    n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 := by
  match n with
  | 0 => exact .inl rfl
  | 1 => exact .inr (.inl rfl)
  | 2 => exact .inr (.inr (.inl rfl))
  | 3 => exact .inr (.inr (.inr (.inl rfl)))
  | 4 => exact .inr (.inr (.inr (.inr rfl)))
  | m + 5 => exact absurd (Nat.le_add_left 5 m) (Nat.not_le_of_gt h)

private theorem _nat_lt6_cases {n : Nat} (h : n < 6) :
    n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 := by
  match n with
  | 0 => exact .inl rfl
  | 1 => exact .inr (.inl rfl)
  | 2 => exact .inr (.inr (.inl rfl))
  | 3 => exact .inr (.inr (.inr (.inl rfl)))
  | 4 => exact .inr (.inr (.inr (.inr (.inl rfl))))
  | 5 => exact .inr (.inr (.inr (.inr (.inr rfl))))
  | m + 6 => exact absurd (Nat.le_add_left 6 m) (Nat.not_le_of_gt h)

private theorem _nat_ge6_props {v : Nat} (h : 6 ≤ v) :
    ¬ (v < 6) ∧ v ≠ 0 ∧ v ≠ 1 ∧ v ≠ 2 ∧ v ≠ 3 ∧ v ≠ 4 ∧ v ≠ 5 :=
  ⟨Nat.not_lt_of_ge h,
   fun e => Nat.not_lt_of_ge h (e ▸ by decide),
   fun e => Nat.not_lt_of_ge h (e ▸ by decide),
   fun e => Nat.not_lt_of_ge h (e ▸ by decide),
   fun e => Nat.not_lt_of_ge h (e ▸ by decide),
   fun e => Nat.not_lt_of_ge h (e ▸ by decide),
   fun e => Nat.not_lt_of_ge h (e ▸ by decide)⟩


/-! ## Section 1: Boolean-Cube Functional Pairing, Even-Parity Basis, & Walsh-Hadamard Inversion -/

/-- Append a final bit `b : Bool` at `Fin.last N` to a vector `A : Fin N → Bool`. -/
def consBoolVec {N : Nat} (b : Bool) (A : Fin N → Bool) : Fin (N + 1) → Bool :=
  Fin.lastCases b A

/-- Drop the final bit at `Fin.last N` from `X : Fin (N + 1) → Bool`. -/
def initBoolVec {N : Nat} (X : Fin (N + 1) → Bool) : Fin N → Bool :=
  fun i => X i.castSucc

/-- Embed a physical subset `A : Fin N → Bool` into `Fin (N + 1) → Bool` with purifier `false`. -/
def extendPhys {N : Nat} (A : Fin N → Bool) : Fin (N + 1) → Bool :=
  consBoolVec false A

/-- Sum an integer-valued function over all `2^N` Boolean vectors `A : Fin N → Bool`. -/
def sumBoolVec : (N : Nat) → ((Fin N → Bool) → Int) → Int
  | 0, f => f (fun i => Fin.elim0 i)
  | n + 1, f =>
      sumBoolVec n (fun A => f (consBoolVec false A)) +
      sumBoolVec n (fun A => f (consBoolVec true A))

theorem sumBoolVec_congr {N : Nat} {f g : (Fin N → Bool) → Int}
    (h : ∀ A, f A = g A) : sumBoolVec N f = sumBoolVec N g := by
  induction N with
  | zero => exact h _
  | succ n ih =>
    simp only [sumBoolVec, ih (fun A => h (consBoolVec false A)),
               ih (fun A => h (consBoolVec true A))]

theorem sumBoolVec_add {N : Nat} (f g : (Fin N → Bool) → Int) :
    sumBoolVec N (fun A => f A + g A) = sumBoolVec N f + sumBoolVec N g := by
  induction N with
  | zero => rfl
  | succ n ih =>
    simp only [sumBoolVec, ih (fun A => f (consBoolVec false A)) (fun A => g (consBoolVec false A)),
               ih (fun A => f (consBoolVec true A)) (fun A => g (consBoolVec true A))]
    omega

theorem sumBoolVec_sub {N : Nat} (f g : (Fin N → Bool) → Int) :
    sumBoolVec N (fun A => f A - g A) = sumBoolVec N f - sumBoolVec N g := by
  induction N with
  | zero => rfl
  | succ n ih =>
    simp only [sumBoolVec, ih (fun A => f (consBoolVec false A)) (fun A => g (consBoolVec false A)),
               ih (fun A => f (consBoolVec true A)) (fun A => g (consBoolVec true A))]
    omega

theorem sumBoolVec_ite_eq {N : Nat} (B : Fin N → Bool) (f : (Fin N → Bool) → Int) :
    sumBoolVec N (fun A => if subsetEqBool B A then f A else 0) = f B := by
  have sumBoolVec_zero (N : Nat) : sumBoolVec N (fun _ => 0) = 0 := by
    induction N with
    | zero => rfl
    | succ n ih => simp [sumBoolVec, ih]
  have initBoolVec_consBoolVec {N : Nat} (b : Bool) (A : Fin N → Bool) :
      initBoolVec (consBoolVec b A) = A := by
    funext i; simp [initBoolVec, consBoolVec]
  have consBoolVec_init_last {N : Nat} (X : Fin (N + 1) → Bool) :
      consBoolVec (X (Fin.last N)) (initBoolVec X) = X := by
    funext p
    unfold consBoolVec initBoolVec
    refine Fin.lastCases ?_ ?_ p <;> simp
  induction N with
  | zero =>
    have heq : (fun i : Fin 0 => Fin.elim0 i) = B := by funext i; exact Fin.elim0 i
    dsimp only [sumBoolVec]
    rw [heq, (subsetEqBool_eq_true_iff B B).mpr rfl]
    rfl
  | succ n ih =>
    simp only [sumBoolVec]
    cases hb : B (Fin.last n)
    · have hfalse : sumBoolVec n (fun A => if subsetEqBool B (consBoolVec false A) then f (consBoolVec false A) else 0) =
          sumBoolVec n (fun A => if subsetEqBool (initBoolVec B) A then f (consBoolVec false A) else 0) := by
        apply sumBoolVec_congr; intro A
        by_cases hA : initBoolVec B = A
        · have hBA : B = consBoolVec false A := by
            rw [← hA, ← hb]; exact (consBoolVec_init_last B).symm
          rw [(subsetEqBool_eq_true_iff _ _).mpr hA, (subsetEqBool_eq_true_iff _ _).mpr hBA]
        · have hBA : B ≠ consBoolVec false A := fun h => hA (by rw [h, initBoolVec_consBoolVec])
          have hf1 : subsetEqBool (initBoolVec B) A = false :=
            Bool.eq_false_iff.mpr (fun h => hA ((subsetEqBool_eq_true_iff _ _).mp h))
          have hf2 : subsetEqBool B (consBoolVec false A) = false :=
            Bool.eq_false_iff.mpr (fun h => hBA ((subsetEqBool_eq_true_iff _ _).mp h))
          rw [hf1, hf2]
      have htrue : sumBoolVec n (fun A => if subsetEqBool B (consBoolVec true A) then f (consBoolVec true A) else 0) = 0 := by
        rw [sumBoolVec_congr (g := fun _ => 0)]
        · exact sumBoolVec_zero n
        · intro A
          have hne : B ≠ consBoolVec true A := fun h => by
            have hl := congrFun h (Fin.last n)
            simp [consBoolVec, hb] at hl
          have hf2 : subsetEqBool B (consBoolVec true A) = false :=
            Bool.eq_false_iff.mpr (fun h => hne ((subsetEqBool_eq_true_iff _ _).mp h))
          rw [hf2]; rfl
      rw [hfalse, htrue, ih (initBoolVec B) (fun A => f (consBoolVec false A)), Int.add_zero]
      rw [← hb, consBoolVec_init_last]
    · have hfalse : sumBoolVec n (fun A => if subsetEqBool B (consBoolVec false A) then f (consBoolVec false A) else 0) = 0 := by
        rw [sumBoolVec_congr (g := fun _ => 0)]
        · exact sumBoolVec_zero n
        · intro A
          have hne : B ≠ consBoolVec false A := fun h => by
            have hl := congrFun h (Fin.last n)
            simp [consBoolVec, hb] at hl
          have hf2 : subsetEqBool B (consBoolVec false A) = false :=
            Bool.eq_false_iff.mpr (fun h => hne ((subsetEqBool_eq_true_iff _ _).mp h))
          rw [hf2]; rfl
      have htrue : sumBoolVec n (fun A => if subsetEqBool B (consBoolVec true A) then f (consBoolVec true A) else 0) =
          sumBoolVec n (fun A => if subsetEqBool (initBoolVec B) A then f (consBoolVec true A) else 0) := by
        apply sumBoolVec_congr; intro A
        by_cases hA : initBoolVec B = A
        · have hBA : B = consBoolVec true A := by
            rw [← hA, ← hb]; exact (consBoolVec_init_last B).symm
          rw [(subsetEqBool_eq_true_iff _ _).mpr hA, (subsetEqBool_eq_true_iff _ _).mpr hBA]
        · have hBA : B ≠ consBoolVec true A := fun h => hA (by rw [h, initBoolVec_consBoolVec])
          have hf1 : subsetEqBool (initBoolVec B) A = false :=
            Bool.eq_false_iff.mpr (fun h => hA ((subsetEqBool_eq_true_iff _ _).mp h))
          have hf2 : subsetEqBool B (consBoolVec true A) = false :=
            Bool.eq_false_iff.mpr (fun h => hBA ((subsetEqBool_eq_true_iff _ _).mp h))
          rw [hf1, hf2]
      rw [hfalse, htrue, ih (initBoolVec B) (fun A => f (consBoolVec true A)), Int.zero_add]
      rw [← hb, consBoolVec_init_last]

/-- Pairing `⟨D, S⟩` of a physical-subset functional `D : (Fin N → Bool) → Int`
    with any boundary+purifier function `S : (Fin (N + 1) → Bool) → Int`. -/
def evalPhys {N : Nat} (D : (Fin N → Bool) → Int) (S : (Fin (N + 1) → Bool) → Int) : Int :=
  sumBoolVec N (fun A => D A * S (extendPhys A))

theorem evalPhys_sub {N : Nat} (D : (Fin N → Bool) → Int) (S1 S2 : (Fin (N + 1) → Bool) → Int) :
    evalPhys D (fun X => S1 X - S2 X) = evalPhys D S1 - evalPhys D S2 := by
  unfold evalPhys
  rw [sumBoolVec_congr (fun A => Int.mul_sub (D A) (S1 (extendPhys A)) (S2 (extendPhys A)))]
  exact sumBoolVec_sub _ _

theorem evalPhys_smul {N : Nat} (D : (Fin N → Bool) → Int) (c : Int) (S : (Fin (N + 1) → Bool) → Int) :
    evalPhys D (fun X => c * S X) = c * evalPhys D S := by
  have sumBoolVec_mul_left {N : Nat} (c : Int) (f : (Fin N → Bool) → Int) :
      sumBoolVec N (fun A => c * f A) = c * sumBoolVec N f := by
    induction N with
    | zero => rfl
    | succ n ih =>
      simp only [sumBoolVec, ih (fun A => f (consBoolVec false A)),
                 ih (fun A => f (consBoolVec true A)), Int.mul_add]
  unfold evalPhys
  have hcomm : ∀ A, D A * (c * S (extendPhys A)) = c * (D A * S (extendPhys A)) := by
    intro A; rw [← Int.mul_assoc, Int.mul_comm (D A) c, Int.mul_assoc]
  rw [sumBoolVec_congr hcomm, sumBoolVec_mul_left]

/-- `GF(2)` dot-product parity `|M ∩ X| mod 2` (`0` or `1` as `Nat`, `0` or `1` as `Int`). -/
def evenParityNat {P : Nat} (M X : Fin P → Bool) : Nat :=
  (cardBool (fun p => M p && X p)) % 2

def evenParityInt {P : Nat} (M X : Fin P → Bool) : Int :=
  Int.ofNat (evenParityNat M X)

/-- Walsh character `(-1)^{|U ∩ A|} = 1 - 2 * evenParityInt U A ∈ {+1, -1}`. -/
def walshSign {N : Nat} (U A : Fin N → Bool) : Int :=
  1 - 2 * evenParityInt U A

/-- Canonical even-cardinality lift `U ↦ M ⊆ Fin (N + 1)` using purifier `Fin.last N` as parity bit. -/
def liftEvenSubset {N : Nat} (U : Fin N → Bool) : Fin (N + 1) → Bool :=
  consBoolVec (decide (cardBool U % 2 = 1)) U

/-- If `D` vanishes on the empty set and on every non-empty even-cardinality parity functional, then `D = 0`. -/
theorem phys_functional_eq_zero_of_evenParity_zero {N : Nat}
    (D : (Fin N → Bool) → Int)
    (hD0 : D (fun _ => false) = 0)
    (heven : ∀ M : Fin (N + 1) → Bool, 2 ≤ cardBool M → cardBool M % 2 = 0 →
      evalPhys D (evenParityInt M) = 0) :
    ∀ A : Fin N → Bool, D A = 0 := by
  have two_evenParityInt_liftEvenSubset {N : Nat} (U A : Fin N → Bool) :
      2 * evenParityInt (liftEvenSubset U) (extendPhys A) = 1 - walshSign U A := by
    have heq : evenParityNat (liftEvenSubset U) (extendPhys A) = evenParityNat U A := by
      unfold evenParityNat cardBool liftEvenSubset extendPhys
      simp only [sumFin]
      have hinit : sumFin N (fun i : Fin N => if (consBoolVec (decide (cardBool U % 2 = 1)) U i.castSucc &&
                                                  consBoolVec false A i.castSucc) then 1 else 0) =
          sumFin N (fun i : Fin N => if (U i && A i) then 1 else 0) := by
        apply sumFin_congr; intro i; simp [consBoolVec]
      rw [hinit]
      simp [consBoolVec]
    unfold walshSign evenParityInt
    rw [heq]; omega
  have liftEvenSubset_even_and_ge2 {N : Nat} (U : Fin N → Bool)
      (hne : U ≠ (fun _ => false)) :
      2 ≤ cardBool (liftEvenSubset U) ∧ cardBool (liftEvenSubset U) % 2 = 0 := by
    have hcard : cardBool (liftEvenSubset U) =
        cardBool U + (if cardBool U % 2 = 1 then 1 else 0) := by
      unfold liftEvenSubset cardBool
      simp only [sumFin]
      have hinit : sumFin N (fun i : Fin N => if consBoolVec (decide (sumFin N (fun j => if U j then 1 else 0) % 2 = 1)) U i.castSucc then 1 else 0) =
          sumFin N (fun i : Fin N => if U i then 1 else 0) := by
        apply sumFin_congr; intro i; simp [consBoolVec]
      rw [hinit]
      simp [consBoolVec]
    have hpos : 0 < cardBool U := by
      by_cases h0 : cardBool U = 0
      · exfalso; apply hne; funext i
        by_cases hi : U i = true
        · have hle : 1 ≤ cardBool U := by
            have h1 : (if U i then 1 else 0) ≤ cardBool U := by
              unfold cardBool
              have hle_sum : ∀ (m : Nat) (f : Fin m → Nat) (x : Fin m), f x ≤ sumFin m f := by
                intro m; induction m with
                | zero => intro _ x; exact Fin.elim0 x
                | succ m' ihm =>
                  intro f x; simp only [sumFin]
                  refine Fin.lastCases ?_ ?_ x
                  · omega
                  · intro j; have := ihm (fun k => f k.castSucc) j; omega
              exact hle_sum N (fun p => if U p then 1 else 0) i
            simpa [hi] using h1
          omega
        · exact Bool.eq_false_iff.mpr hi
      · omega
    rw [hcard]
    split <;> omega
  have sumBoolVec_mul_left {N : Nat} (c : Int) (f : (Fin N → Bool) → Int) :
      sumBoolVec N (fun A => c * f A) = c * sumBoolVec N f := by
    induction N with
    | zero => rfl
    | succ n ih =>
      simp only [sumBoolVec, ih (fun A => f (consBoolVec false A)),
                 ih (fun A => f (consBoolVec true A)), Int.mul_add]
  have sumBoolVec_walshSign_orthog {N : Nat} (A B : Fin N → Bool) :
      sumBoolVec N (fun U => walshSign U A * walshSign U B) =
        if subsetEqBool A B then (2 : Int) ^ N else 0 := by
    have walshSign_cons {N : Nat} (u a : Bool) (U A : Fin N → Bool) :
        walshSign (consBoolVec u U) (consBoolVec a A) =
          (if u && a then -1 else 1) * walshSign U A := by
      unfold walshSign evenParityInt evenParityNat cardBool
      simp only [sumFin]
      have hinit : sumFin N (fun i : Fin N => if (consBoolVec u U i.castSucc && consBoolVec a A i.castSucc) then 1 else 0) =
          sumFin N (fun i : Fin N => if (U i && A i) then 1 else 0) := by
        apply sumFin_congr; intro i; simp [consBoolVec]
      rw [hinit]
      simp only [consBoolVec, Fin.lastCases_last]
      let s := sumFin N (fun i : Fin N => if (U i && A i) then 1 else 0)
      change 1 - 2 * Int.ofNat ((s + if (u && a) then 1 else 0) % 2) =
             (if (u && a) then -1 else 1) * (1 - 2 * Int.ofNat (s % 2))
      cases (u && a) <;> simp <;> omega
    have initBoolVec_consBoolVec {N : Nat} (b : Bool) (A : Fin N → Bool) :
        initBoolVec (consBoolVec b A) = A := by
      funext i; simp [initBoolVec, consBoolVec]
    have consBoolVec_init_last {N : Nat} (X : Fin (N + 1) → Bool) :
        consBoolVec (X (Fin.last N)) (initBoolVec X) = X := by
      funext p
      unfold consBoolVec initBoolVec
      refine Fin.lastCases ?_ ?_ p <;> simp
    induction N with
    | zero =>
      have hAB : A = B := by funext i; exact Fin.elim0 i
      subst hAB
      simp [sumBoolVec, (subsetEqBool_eq_true_iff A A).mpr rfl, walshSign, evenParityInt, evenParityNat, cardBool, sumFin]
    | succ n ih =>
      rw [← consBoolVec_init_last A, ← consBoolVec_init_last B]
      let a := A (Fin.last n)
      let b := B (Fin.last n)
      let A0 := initBoolVec A
      let B0 := initBoolVec B
      change sumBoolVec (n + 1) (fun U => walshSign U (consBoolVec a A0) * walshSign U (consBoolVec b B0)) =
             if subsetEqBool (consBoolVec a A0) (consBoolVec b B0) then (2 : Int) ^ (n + 1) else 0
      simp only [sumBoolVec]
      have h0 : sumBoolVec n (fun U => walshSign (consBoolVec false U) (consBoolVec a A0) *
                                       walshSign (consBoolVec false U) (consBoolVec b B0)) =
          sumBoolVec n (fun U => walshSign U A0 * walshSign U B0) := by
        apply sumBoolVec_congr; intro U
        rw [walshSign_cons false a U A0, walshSign_cons false b U B0]
        simp
      have h1 : sumBoolVec n (fun U => walshSign (consBoolVec true U) (consBoolVec a A0) *
                                       walshSign (consBoolVec true U) (consBoolVec b B0)) =
          ((if a then -1 else 1) * (if b then -1 else 1)) *
            sumBoolVec n (fun U => walshSign U A0 * walshSign U B0) := by
        rw [← sumBoolVec_mul_left]
        apply sumBoolVec_congr; intro U
        rw [walshSign_cons true a U A0, walshSign_cons true b U B0]
        simp only [Bool.true_and]
        have hmul : ∀ x y z w : Int, (x * y) * (z * w) = (x * z) * (y * w) := by
          intro x y z w
          rw [Int.mul_assoc x y (z * w), ← Int.mul_assoc y z w, Int.mul_comm y z,
              Int.mul_assoc z y w, ← Int.mul_assoc x z (y * w)]
        exact hmul _ _ _ _
      rw [h0, h1, ih A0 B0]
      by_cases hab : a = b
      · rw [← hab]
        have hsign : (if a then (-1 : Int) else 1) * (if a then -1 else 1) = 1 := by cases a <;> rfl
        have heq_iff : subsetEqBool (consBoolVec a A0) (consBoolVec a B0) = subsetEqBool A0 B0 := by
          by_cases h0eq : A0 = B0
          · rw [← h0eq, (subsetEqBool_eq_true_iff _ _).mpr rfl, (subsetEqBool_eq_true_iff _ _).mpr rfl]
          · have hne : consBoolVec a A0 ≠ consBoolVec a B0 := fun h =>
              h0eq (by simpa [initBoolVec_consBoolVec] using congrArg initBoolVec h)
            rw [Bool.eq_false_iff.mpr (fun h => h0eq ((subsetEqBool_eq_true_iff _ _).mp h)),
                Bool.eq_false_iff.mpr (fun h => hne ((subsetEqBool_eq_true_iff _ _).mp h))]
        rw [hsign, Int.one_mul, heq_iff]
        cases subsetEqBool A0 B0
        · simp
        · simp only [↓reduceIte, Int.pow_succ]; omega
      · have hsign : (if a then (-1 : Int) else 1) * (if b then -1 else 1) = -1 := by
          cases ha : a <;> cases hb : b <;> rw [ha, hb] at hab <;> first | exact absurd rfl hab | rfl
        have hne : consBoolVec a A0 ≠ consBoolVec b B0 := fun h =>
          hab (by simpa [consBoolVec] using congrFun h (Fin.last n))
        have hsubf : subsetEqBool (consBoolVec a A0) (consBoolVec b B0) = false :=
          Bool.eq_false_iff.mpr (fun h => hne ((subsetEqBool_eq_true_iff _ _).mp h))
        rw [hsign, hsubf]; simp; omega
  have walshSign_symm {N : Nat} (U A : Fin N → Bool) :
      walshSign U A = walshSign A U := by
    unfold walshSign evenParityInt evenParityNat cardBool
    have hc : sumFin N (fun p => if U p && A p then 1 else 0) =
        sumFin N (fun p => if A p && U p then 1 else 0) := by
      apply sumFin_congr; intro p; rw [Bool.and_comm]
    dsimp only
    rw [hc]
  have sumBoolVec_swap {M N : Nat} (F : (Fin M → Bool) → (Fin N → Bool) → Int) :
      sumBoolVec M (fun U => sumBoolVec N (fun A => F U A)) =
        sumBoolVec N (fun A => sumBoolVec M (fun U => F U A)) := by
    induction M with
    | zero => rfl
    | succ m ih =>
      simp only [sumBoolVec, ih (fun U A => F (consBoolVec false U) A),
                 ih (fun U A => F (consBoolVec true U) A), ← sumBoolVec_add]
  have sumBoolVec_const (N : Nat) (c : Int) :
      sumBoolVec N (fun _ => c) = (2 : Int) ^ N * c := by
    induction N with
    | zero => simp [sumBoolVec]
    | succ n ih =>
      simp only [sumBoolVec, ih]
      rw [Int.pow_succ]
      have h2 : (2 : Int) ^ n * 2 * c = (2 : Int) ^ n * c + (2 : Int) ^ n * c := by
        rw [Int.mul_assoc, Int.two_mul, Int.mul_add]
      omega
  have sumBoolVec_zero (N : Nat) : sumBoolVec N (fun _ => 0) = 0 := by
    induction N with
    | zero => rfl
    | succ n ih => simp [sumBoolVec, ih]
  let S_D : Int := sumBoolVec N D
  have hwalsh_const : ∀ U : Fin N → Bool,
      sumBoolVec N (fun A => D A * walshSign U A) = S_D := by
    intro U
    have hdiff0 : sumBoolVec N (fun A => D A * (1 - walshSign U A)) = 0 := by
      by_cases hU0 : U = (fun _ => false)
      · subst hU0
        have hw1 : ∀ A : Fin N → Bool, walshSign (fun _ => false) A = 1 := by
          intro A; unfold walshSign evenParityInt evenParityNat cardBool
          have hz : ∀ m, sumFin m (fun _ => 0) = 0 := fun m => by
            induction m with | zero => rfl | succ m' ihm => simp [sumFin, ihm]
          simp [hz N]
        rw [sumBoolVec_congr (g := fun _ => 0) (fun A => by rw [hw1 A]; simp)]
        exact sumBoolVec_zero N
      · rcases liftEvenSubset_even_and_ge2 U hU0 with ⟨hge2, hev⟩
        have h0 := heven (liftEvenSubset U) hge2 hev
        have h2 := congrArg (fun x => 2 * x) h0
        simp only [Int.mul_zero] at h2
        rw [← evalPhys_smul] at h2
        unfold evalPhys at h2
        rw [← h2]
        apply sumBoolVec_congr; intro A
        dsimp only
        rw [← two_evenParityInt_liftEvenSubset U A, ← Int.mul_assoc,
            Int.mul_comm (D A) 2, Int.mul_assoc]
    have hsplit : sumBoolVec N (fun A => D A * (1 - walshSign U A)) =
        S_D - sumBoolVec N (fun A => D A * walshSign U A) := by
      dsimp only [S_D]
      rw [← sumBoolVec_sub]
      apply sumBoolVec_congr; intro A; rw [Int.mul_sub, Int.mul_one]
    omega
  have hrecon : ∀ B : Fin N → Bool,
      (2 : Int) ^ N * D B =
        sumBoolVec N (fun U => sumBoolVec N (fun A => D A * walshSign U A * walshSign U B)) := by
    intro B
    rw [sumBoolVec_swap]
    have hinner : ∀ A : Fin N → Bool,
        sumBoolVec N (fun U => D A * walshSign U A * walshSign U B) =
          if subsetEqBool A B then (2 : Int) ^ N * D A else 0 := by
      intro A
      rw [sumBoolVec_congr (fun U => Int.mul_assoc (D A) (walshSign U A) (walshSign U B)),
          sumBoolVec_mul_left, sumBoolVec_walshSign_orthog A B]
      cases subsetEqBool A B <;> simp [Int.mul_comm]
    rw [sumBoolVec_congr hinner]
    have hsym : ∀ A : Fin N → Bool, subsetEqBool A B = subsetEqBool B A := by
      intro A
      by_cases h : A = B
      · subst h; rfl
      · have h2 : B ≠ A := fun h' => h h'.symm
        rw [Bool.eq_false_iff.mpr (fun x => h ((subsetEqBool_eq_true_iff _ _).mp x)),
            Bool.eq_false_iff.mpr (fun x => h2 ((subsetEqBool_eq_true_iff _ _).mp x))]
    rw [sumBoolVec_congr (fun A => by rw [hsym A]), sumBoolVec_ite_eq B]
  have h2pos : 0 < (2 : Int) ^ N := by
    have hpow : ∀ m : Nat, 0 < (2 : Int) ^ m := fun m => by
      induction m with
      | zero => decide
      | succ n ih => rw [Int.pow_succ]; omega
    exact hpow N
  -- Evaluate `hrecon` at `B = (fun _ => false)` to deduce `S_D = 0`:
  have hSD0 : S_D = 0 := by
    have hr0 := hrecon (fun _ => false)
    rw [hD0, Int.mul_zero] at hr0
    have hw0 : ∀ U : Fin N → Bool, walshSign U (fun _ => false) = 1 := by
      intro U; rw [walshSign_symm]; unfold walshSign evenParityInt evenParityNat cardBool
      have hz : ∀ m, sumFin m (fun _ => 0) = 0 := fun m => by
        induction m with | zero => rfl | succ m' ihm => simp [sumFin, ihm]
      simp [hz N]
    have hrhs : sumBoolVec N (fun U => sumBoolVec N (fun A => D A * walshSign U A * walshSign U (fun _ => false))) =
        (2 : Int) ^ N * S_D := by
      rw [← sumBoolVec_const N S_D]
      apply sumBoolVec_congr; intro U
      rw [sumBoolVec_congr (fun A => by rw [hw0 U, Int.mul_one]), hwalsh_const U]
    rw [hrhs] at hr0
    rcases Int.mul_eq_zero.mp hr0.symm with hpow0 | hs0
    · omega
    · exact hs0
  -- Now evaluate `hrecon` at arbitrary `B : Fin N → Bool`:
  intro B
  have hrB := hrecon B
  have hrhsB : sumBoolVec N (fun U => sumBoolVec N (fun A => D A * walshSign U A * walshSign U B)) = 0 := by
    rw [sumBoolVec_congr (g := fun _ => 0)]
    · exact sumBoolVec_zero N
    · intro U
      rw [sumBoolVec_congr (fun A => by rw [Int.mul_comm (D A * walshSign U A) (walshSign U B)]),
          sumBoolVec_mul_left, hwalsh_const U, hSD0, Int.mul_zero]
  rw [hrhsB] at hrB
  rcases Int.mul_eq_zero.mp hrB with hpow0 | hDB0
  · omega
  · exact hDB0

/-! ## Section 2: Pairing Representation of `F_{6+k}` & All-`k` `ℤ`-Primitivity -/

/-- Coefficient functional of `F_{6+k}` on subsets of `{1, ..., 6 + k}`. -/
def physNetCoeff (k : Nat) (A : Fin (6 + k) → Bool) : Int :=
  netCoeff k (extendPhys A)

/-- Every `S : (Fin (6 + k + 1) → Bool) → Nat` pairs against `physNetCoeff k` as
    `closedFormLHS k S - closedFormRHS k S`. -/
theorem evalPhys_physNetCoeff_eq_closedFormDiff (k : Nat)
    (S : (Fin (6 + k + 1) → Bool) → Nat) :
    evalPhys (physNetCoeff k) (fun X => Int.ofNat (S X)) =
      Int.ofNat (closedFormLHS k S) - Int.ofNat (closedFormRHS k S) := by
  have sumBoolVec_coeffOf_eq_evalWeightedTerms (k : Nat)
      (T : List (Nat × (Fin (6 + k + 1) → Bool)))
      (hpur : ∀ e ∈ T, e.2 (partyO k) = false)
      (S : (Fin (6 + k + 1) → Bool) → Nat) :
      sumBoolVec (6 + k) (fun A => Int.ofNat (coeffOf subsetEqBool T (extendPhys A)) *
                                   Int.ofNat (S (extendPhys A))) =
        Int.ofNat (evalWeightedTerms S T) := by
    have sumBoolVec_zero (N : Nat) : sumBoolVec N (fun _ => 0) = 0 := by
      induction N with
      | zero => rfl
      | succ n ih => simp [sumBoolVec, ih]
    have extendPhys_init_of_last_false {N : Nat} {X : Fin (N + 1) → Bool}
        (hlast : X (Fin.last N) = false) :
        extendPhys (initBoolVec X) = X := by
      have consBoolVec_init_last {N : Nat} (X : Fin (N + 1) → Bool) :
          consBoolVec (X (Fin.last N)) (initBoolVec X) = X := by
        funext p
        unfold consBoolVec initBoolVec
        refine Fin.lastCases ?_ ?_ p <;> simp
      unfold extendPhys
      rw [← hlast]
      exact consBoolVec_init_last X
    have initBoolVec_consBoolVec {N : Nat} (b : Bool) (A : Fin N → Bool) :
        initBoolVec (consBoolVec b A) = A := by
      funext i; simp [initBoolVec, consBoolVec]
    induction T with
    | nil =>
      change sumBoolVec (6 + k) (fun A => 0 * Int.ofNat (S (extendPhys A))) = 0
      simp only [Int.zero_mul]
      exact sumBoolVec_zero (6 + k)
    | cons hd tl ih =>
      rcases hd with ⟨c, Y⟩
      have hYO : Y (Fin.last (6 + k)) = false := hpur (c, Y) (.head tl)
      have hY_ext : extendPhys (initBoolVec Y) = Y := extendPhys_init_of_last_false hYO
      have hsub : ∀ A : Fin (6 + k) → Bool,
          subsetEqBool Y (extendPhys A) = subsetEqBool (initBoolVec Y) A := by
        intro A
        by_cases hA : initBoolVec Y = A
        · have hYA : Y = extendPhys A := by rw [← hA, hY_ext]
          rw [(subsetEqBool_eq_true_iff _ _).mpr hA, (subsetEqBool_eq_true_iff _ _).mpr hYA]
        · have hYA : Y ≠ extendPhys A := fun h => hA (by rw [h]; exact initBoolVec_consBoolVec false A)
          rw [Bool.eq_false_iff.mpr (fun h => hA ((subsetEqBool_eq_true_iff _ _).mp h)),
              Bool.eq_false_iff.mpr (fun h => hYA ((subsetEqBool_eq_true_iff _ _).mp h))]
      simp only [coeffOf, evalWeightedTerms]
      have hsplit : sumBoolVec (6 + k) (fun A =>
          Int.ofNat ((if subsetEqBool Y (extendPhys A) then c else 0) +
                     coeffOf subsetEqBool tl (extendPhys A)) * Int.ofNat (S (extendPhys A))) =
          sumBoolVec (6 + k) (fun A => if subsetEqBool (initBoolVec Y) A
                                       then Int.ofNat c * Int.ofNat (S (extendPhys A)) else 0) +
          sumBoolVec (6 + k) (fun A => Int.ofNat (coeffOf subsetEqBool tl (extendPhys A)) *
                                       Int.ofNat (S (extendPhys A))) := by
        rw [← sumBoolVec_add]
        apply sumBoolVec_congr; intro A
        rw [hsub A]
        cases subsetEqBool (initBoolVec Y) A <;>
          simp [Int.ofNat_eq_natCast, Int.natCast_add, Int.add_mul]
      have hnsmul_nat : ∀ m x : Nat, nsmulW m x = m * x := by
        intro m x; induction m with
        | zero => simp [nsmulW]
        | succ m' ihm => simp only [nsmulW, ihm, Nat.succ_mul]
      rw [hsplit, sumBoolVec_ite_eq (initBoolVec Y), hY_ext,
          ih (fun e he => hpur e (.tail (c, Y) he)), hnsmul_nat]
      simp [Int.ofNat_eq_natCast, Int.natCast_add, Int.natCast_mul]
  unfold evalPhys physNetCoeff netCoeff lhsCoeff rhsCoeff closedFormLHS closedFormRHS
  rw [sumBoolVec_congr (fun A => Int.sub_mul _ _ _), sumBoolVec_sub]
  rw [sumBoolVec_coeffOf_eq_evalWeightedTerms k (closedFormTermsL k)
        (fun e he => (closedFormTerm_structure k (Or.inl he)).1) S,
      sumBoolVec_coeffOf_eq_evalWeightedTerms k (closedFormTermsR k)
        (fun e he => (closedFormTerm_structure k (Or.inr he)).1) S]

theorem physNetCoeff_empty_eq_zero (k : Nat) :
    physNetCoeff k (fun _ => false) = 0 := by
  have initBoolVec_consBoolVec {N : Nat} (b : Bool) (A : Fin N → Bool) :
      initBoolVec (consBoolVec b A) = A := by
    funext i; simp [initBoolVec, consBoolVec]
  have hext0 : extendPhys (fun _ : Fin (6 + k) => false) = (fun _ => false) := by
    funext p; unfold extendPhys consBoolVec; refine Fin.lastCases ?_ ?_ p <;> simp
  have hS := evalPhys_physNetCoeff_eq_closedFormDiff k
    (fun X => if subsetEqBool (fun _ => false) X then 1 else 0)
  have hlhs : evalPhys (physNetCoeff k)
      (fun X => Int.ofNat (if subsetEqBool (fun _ => false) X then 1 else 0)) =
      physNetCoeff k (fun _ => false) := by
    unfold evalPhys
    have hsub : ∀ A : Fin (6 + k) → Bool,
        (Int.ofNat (if subsetEqBool (fun _ => false) (extendPhys A) then 1 else 0)) =
          (if subsetEqBool (fun _ => false) A then (1 : Int) else 0) := by
      intro A
      by_cases hA : (fun _ : Fin (6 + k) => false) = A
      · subst hA; rw [hext0, (subsetEqBool_eq_true_iff _ _).mpr rfl, (subsetEqBool_eq_true_iff _ _).mpr rfl]; rfl
      · have hne : (fun _ : Fin (6 + k + 1) => false) ≠ extendPhys A := fun h =>
          hA (by simpa [← hext0, initBoolVec_consBoolVec, extendPhys] using congrArg initBoolVec h)
        rw [Bool.eq_false_iff.mpr (fun h => hA ((subsetEqBool_eq_true_iff _ _).mp h)),
            Bool.eq_false_iff.mpr (fun h => hne ((subsetEqBool_eq_true_iff _ _).mp h))]
        rfl
    rw [sumBoolVec_congr (g := fun A => if subsetEqBool (fun _ => false) A then physNetCoeff k A else 0)
          (fun A => by dsimp only; rw [hsub A]; cases subsetEqBool (fun _ => false) A <;> simp),
        sumBoolVec_ite_eq (fun _ => false)]
  have hnonempty : ∀ (c : Nat) (X : Fin (6 + k + 1) → Bool),
      ((c, X) ∈ closedFormTermsL k ∨ (c, X) ∈ closedFormTermsR k) →
      (X ⟨0, Nat.lt_of_lt_of_le (by decide : 0 < 6) (Nat.le_add_right 6 (k + 1))⟩ || X ⟨1, Nat.lt_of_lt_of_le (by decide : 1 < 6) (Nat.le_add_right 6 (k + 1))⟩ || X ⟨2, Nat.lt_of_lt_of_le (by decide : 2 < 6) (Nat.le_add_right 6 (k + 1))⟩ ||
       X ⟨3, Nat.lt_of_lt_of_le (by decide : 3 < 6) (Nat.le_add_right 6 (k + 1))⟩ || X ⟨4, Nat.lt_of_lt_of_le (by decide : 4 < 6) (Nat.le_add_right 6 (k + 1))⟩ || X ⟨5, Nat.lt_of_lt_of_le (by decide : 5 < 6) (Nat.le_add_right 6 (k + 1))⟩) = true := by
    intro c X hmem
    rcases hmem with hmL | hmR
    · unfold closedFormTermsL at hmL
      rcases List.mem_append.mp hmL with hmL1 | hmStepL
      · rcases List.mem_append.mp hmL1 with hmFixed | hmDiag
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmFixed
          rcases hmFixed with h | h | h | h | h | h | h | h | h | h | h <;>
            (cases h; rfl)
        · rcases mem_listOfNat_iff.mp hmDiag with ⟨s, _, heq⟩
          cases heq; rfl
      · rcases mem_listOfNat_iff.mp hmStepL with ⟨t, _, heq⟩
        cases heq; rfl
    · unfold closedFormTermsR at hmR
      rcases List.mem_append.mp hmR with hmR1 | hmEvenR
      · rcases List.mem_append.mp hmR1 with hmR2 | hmZBC_R
        · rcases List.mem_append.mp hmR2 with hmR3 | hmZB_R
          · rcases List.mem_append.mp hmR3 with hmFixed | hm45Z0
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmFixed
              rcases hmFixed with h | h | h | h | h | h | h | h | h | h | h | h <;>
                (cases h; rfl)
            · by_cases hk0 : k = 0
              · simp only [hk0, ↓reduceIte, List.mem_singleton] at hm45Z0
                cases hm45Z0; rfl
              · simp only [hk0, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hm45Z0
                rcases hm45Z0 with h | h <;> (cases h; rfl)
          · rcases mem_listOfNat_iff.mp hmZB_R with ⟨t, _, heq⟩
            cases heq; rfl
        · rcases mem_listOfNat_iff.mp hmZBC_R with ⟨t, _, heq⟩
          cases heq; rfl
      · by_cases hev : k % 2 = 0
        · simp only [hev, ↓reduceIte, List.mem_singleton] at hmEvenR
          cases hmEvenR; rfl
        · simp [hev] at hmEvenR
  have heval0 : ∀ (T : List (Nat × (Fin (6 + k + 1) → Bool))),
      (∀ e ∈ T, (e.2 ⟨0, Nat.lt_of_lt_of_le (by decide : 0 < 6) (Nat.le_add_right 6 (k + 1))⟩ || e.2 ⟨1, Nat.lt_of_lt_of_le (by decide : 1 < 6) (Nat.le_add_right 6 (k + 1))⟩ || e.2 ⟨2, Nat.lt_of_lt_of_le (by decide : 2 < 6) (Nat.le_add_right 6 (k + 1))⟩ ||
                 e.2 ⟨3, Nat.lt_of_lt_of_le (by decide : 3 < 6) (Nat.le_add_right 6 (k + 1))⟩ || e.2 ⟨4, Nat.lt_of_lt_of_le (by decide : 4 < 6) (Nat.le_add_right 6 (k + 1))⟩ || e.2 ⟨5, Nat.lt_of_lt_of_le (by decide : 5 < 6) (Nat.le_add_right 6 (k + 1))⟩) = true) →
      evalWeightedTerms (fun X => if subsetEqBool (fun _ => false) X then 1 else 0) T = 0 := by
    intro T hT; induction T with
    | nil => rfl
    | cons hd tl ih =>
      rcases hd with ⟨c, Y⟩
      have hne : (fun _ : Fin (6 + k + 1) => false) ≠ Y := fun h => by
        have ht := hT (c, Y) (.head tl); rw [← h] at ht; cases ht
      have hsf : subsetEqBool (fun _ => false) Y = false :=
        Bool.eq_false_iff.mpr (fun h => hne ((subsetEqBool_eq_true_iff _ _).mp h))
      have hns0 : ∀ m : Nat, nsmulW m (0 : Nat) = 0 := fun m => by
        induction m with | zero => rfl | succ m' ihm => simp [nsmulW, ihm]
      simp only [evalWeightedTerms, hsf, Bool.false_eq_true, ↓reduceIte, hns0, Nat.zero_add]
      exact ih (fun e he => hT e (.tail (c, Y) he))
  unfold closedFormLHS closedFormRHS at hS
  rw [hlhs, heval0 (closedFormTermsL k) (fun e he => hnonempty e.1 e.2 (Or.inl he)),
      heval0 (closedFormTermsR k) (fun e he => hnonempty e.1 e.2 (Or.inr he))] at hS
  simpa using hS

/-- For every `k`, `F_{6+k}` has net coefficients `+1` and `-1`, so its coefficient vector is primitive over `Int`. -/
theorem closedForm_netCoeff_unit_witnesses (k : Nat) :
    physNetCoeff k (initBoolVec (sub_136B k)) = 1 ∧
    physNetCoeff k (initBoolVec (sub_2A k)) = -1 := by
  have coeffOf_eq_zero_of_not_eq {P : Nat}
      (T : List (Nat × (Fin P → Bool))) (X : Fin P → Bool)
      (hne : ∀ e ∈ T, e.2 ≠ X) :
      coeffOf subsetEqBool T X = 0 := by
    induction T with
    | nil => rfl
    | cons hd tl ih =>
      rcases hd with ⟨c, Y⟩
      have hYX : Y ≠ X := hne (c, Y) (.head tl)
      have hf : subsetEqBool Y X = false :=
        Bool.eq_false_iff.mpr (fun h => hYX ((subsetEqBool_eq_true_iff _ _).mp h))
      simp [coeffOf, hf, ih (fun e he => hne e (.tail (c, Y) he))]
  have extendPhys_init_of_last_false {N : Nat} {X : Fin (N + 1) → Bool}
      (hlast : X (Fin.last N) = false) :
      extendPhys (initBoolVec X) = X := by
    have consBoolVec_init_last {N : Nat} (X : Fin (N + 1) → Bool) :
        consBoolVec (X (Fin.last N)) (initBoolVec X) = X := by
      funext p
      unfold consBoolVec initBoolVec
      refine Fin.lastCases ?_ ?_ p <;> simp
    unfold extendPhys
    rw [← hlast]
    exact consBoolVec_init_last X
  rcases closedForm_distinct_and_disjoint k with ⟨hpwL, hpwR, hdisj⟩
  have hmemL : (1, sub_136B k) ∈ closedFormTermsL k := by
    unfold closedFormTermsL; simp
  have hmemR : (1, sub_2A k) ∈ closedFormTermsR k := by
    unfold closedFormTermsR; simp
  have hext1 : extendPhys (initBoolVec (sub_136B k)) = sub_136B k :=
    extendPhys_init_of_last_false (closedFormTerm_structure k (Or.inl hmemL)).1
  have hext2 : extendPhys (initBoolVec (sub_2A k)) = sub_2A k :=
    extendPhys_init_of_last_false (closedFormTerm_structure k (Or.inr hmemR)).1
  constructor
  · unfold physNetCoeff netCoeff lhsCoeff rhsCoeff
    rw [hext1]
    have hR0 : coeffOf subsetEqBool (closedFormTermsR k) (sub_136B k) = 0 :=
      coeffOf_eq_zero_of_not_eq _ _ (fun b hb h => hdisj (1, sub_136B k) hmemL b hb h.symm)
    have hL1 : coeffOf subsetEqBool (closedFormTermsL k) (sub_136B k) = 1 := by
      unfold closedFormTermsL at hpwL ⊢
      simp only [List.cons_append, List.nil_append] at hpwL ⊢
      dsimp only [PairwiseDistinctKeys] at hpwL
      rcases hpwL with ⟨h0_ne, h1_ne, _⟩
      have hne0 : sub_134B k ≠ sub_136B k := h0_ne (1, sub_136B k) (by simp)
      have hf0 : subsetEqBool (sub_134B k) (sub_136B k) = false :=
        Bool.eq_false_iff.mpr (fun h => hne0 ((subsetEqBool_eq_true_iff _ _).mp h))
      have ht1 : subsetEqBool (sub_136B k) (sub_136B k) = true :=
        (subsetEqBool_eq_true_iff _ _).mpr rfl
      rw [coeffOf, coeffOf, hf0, ht1,
          coeffOf_eq_zero_of_not_eq _ _ (fun q hq h => h1_ne q hq h.symm)]
      rfl
    rw [hL1, hR0]; rfl
  · unfold physNetCoeff netCoeff lhsCoeff rhsCoeff
    rw [hext2]
    have hL0 : coeffOf subsetEqBool (closedFormTermsL k) (sub_2A k) = 0 :=
      coeffOf_eq_zero_of_not_eq _ _ (fun a ha h => hdisj a ha (1, sub_2A k) hmemR h)
    have hR1 : coeffOf subsetEqBool (closedFormTermsR k) (sub_2A k) = 1 := by
      unfold closedFormTermsR at hpwR ⊢
      simp only [List.cons_append, List.nil_append] at hpwR ⊢
      dsimp only [PairwiseDistinctKeys] at hpwR
      rcases hpwR with ⟨h0_ne, _⟩
      have ht0 : subsetEqBool (sub_2A k) (sub_2A k) = true :=
        (subsetEqBool_eq_true_iff _ _).mpr rfl
      rw [coeffOf, ht0,
          coeffOf_eq_zero_of_not_eq _ (sub_2A k) (fun q hq h => h0_ne q hq h.symm)]
      rfl
    rw [hL0, hR1]; rfl

/-! ## Section 3: Even-parity expansions of weighted stars -/

/-- Predicate on `Fin P` picking the image `{pts i | mask i = true}` of a tuple `pts : Fin r → Fin P`. -/
def tupleMask {P r : Nat} (pts : Fin r → Fin P) (mask : Fin r → Bool) (p : Fin P) : Bool :=
  (sumFin r (fun i => if mask i && (pts i == p) then 1 else 0)) != 0

/-- Local `GF(2)` parity functional on `r`-slot bit patterns `b : Fin r → Bool`. -/
def slotEvenParityNat {r : Nat} (mask b : Fin r → Bool) : Nat :=
  (sumFin r (fun i => if mask i && b i then 1 else 0)) % 2

def slotEvenParityInt {r : Nat} (mask b : Fin r → Bool) : Int :=
  Int.ofNat (slotEvenParityNat mask b)

theorem cardBool_tupleMask_and {P r : Nat} (pts : Fin r → Fin P)
    (hinj : ∀ i j : Fin r, pts i = pts j → i = j)
    (mask : Fin r → Bool) (X : Fin P → Bool) :
    cardBool (fun p => tupleMask pts mask p && X p) =
      sumFin r (fun i => if mask i && X (pts i) then 1 else 0) := by
  have hle1 : ∀ (m : Nat) (pts' : Fin m → Fin P),
      (∀ i j : Fin m, pts' i = pts' j → i = j) →
      ∀ (mask' : Fin m → Bool) (p : Fin P),
      sumFin m (fun i => if mask' i && (pts' i == p) then 1 else 0) ≤ 1 := by
    intro m; induction m with
    | zero => intro _ _ _ _; simp [sumFin]
    | succ n ih =>
      intro pts' hinj' mask' p; simp only [sumFin]
      by_cases hlast : pts' (Fin.last n) = p
      · have h0 : sumFin n (fun i : Fin n => if mask' i.castSucc && (pts' i.castSucc == p) then 1 else 0) = 0 := by
          have hz : ∀ t, sumFin t (fun _ => 0) = 0 := fun t => by
            induction t with | zero => rfl | succ t' iht => simp [sumFin, iht]
          refine Eq.trans ?_ (hz n)
          apply sumFin_congr; intro i
          have hne : pts' i.castSucc ≠ p := fun h =>
            Nat.ne_of_lt i.isLt (congrArg Fin.val (hinj' i.castSucc (Fin.last n) (h.trans hlast.symm)))
          simp [beq_false_of_ne hne]
        rw [h0]; cases mask' (Fin.last n) <;> simp [hlast]
      · simp only [beq_false_of_ne hlast, Bool.and_false, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        exact ih (fun i => pts' i.castSucc)
          (fun i j h => Fin.ext (by simpa using congrArg Fin.val (hinj' i.castSucc j.castSucc h)))
          (fun i => mask' i.castSucc) p
  have hpt : ∀ p : Fin P,
      (if tupleMask pts mask p && X p then 1 else 0) =
        (if X p then sumFin r (fun i => if mask i && (pts i == p) then 1 else 0) else 0) := by
    intro p; unfold tupleMask
    have hb := hle1 r pts hinj mask p
    cases X p
    · simp
    · generalize sumFin r (fun i => if mask i && (pts i == p) then 1 else 0) = s at hb
      have hs : s = 0 ∨ s = 1 := by omega
      rcases hs with rfl | rfl <;> rfl
  unfold cardBool
  rw [sumFin_congr P _ _ hpt]
  have hsum : ∀ (m : Nat) (pts' : Fin m → Fin P) (mask' : Fin m → Bool),
      sumFin P (fun p => if X p then sumFin m (fun i => if mask' i && (pts' i == p) then 1 else 0) else 0) =
        sumFin m (fun i => if mask' i && X (pts' i) then 1 else 0) := by
    intro m; induction m with
    | zero =>
      intro _ _; simp only [sumFin]
      have hz : ∀ t, sumFin t (fun _ => 0) = 0 := fun t => by
        induction t with | zero => rfl | succ t' iht => simp [sumFin, iht]
      simpa using hz P
    | succ n ih =>
      intro pts' mask'
      have hsp : sumFin P (fun p => if X p then sumFin (n + 1) (fun i => if mask' i && (pts' i == p) then 1 else 0) else 0) =
          sumFin P (fun p =>
            (if X p then sumFin n (fun i => if mask' i.castSucc && (pts' i.castSucc == p) then 1 else 0) else 0) +
            (if p == pts' (Fin.last n) then (if mask' (Fin.last n) && X p then 1 else 0) else 0)) := by
        apply sumFin_congr; intro p; simp only [sumFin]
        by_cases hp : pts' (Fin.last n) = p
        · subst hp; cases X (pts' (Fin.last n)) <;> cases mask' (Fin.last n) <;> simp
        · have hne : p ≠ pts' (Fin.last n) := fun h => hp h.symm
          cases X p <;> simp [beq_false_of_ne hp, beq_false_of_ne hne]
      rw [hsp, sumFin_add_nat, ih (fun i => pts' i.castSucc) (fun i => mask' i.castSucc),
          sumFin_ite_eq (pts' (Fin.last n))]
      rfl
  exact hsum r pts mask

theorem inj_of_strictMono {P r : Nat} {pts : Fin r → Fin P}
    (hinc : ∀ i j : Fin r, i.val < j.val → (pts i).val < (pts j).val) :
    ∀ i j : Fin r, pts i = pts j → i = j := by
  intro i j heq
  by_cases hij : i = j
  · exact hij
  · have hv : i.val ≠ j.val := fun h => hij (Fin.ext h)
    rcases Nat.lt_or_gt_of_ne hv with hlt | hgt
    · have := hinc i j hlt; rw [heq] at this; omega
    · have := hinc j i hgt; rw [heq] at this; omega

/-- Weighted sum of pairwise `xor` distances `boolDist (b i) (b j)` over `0 ≤ i < j < r`. -/
def slotPairsSum (r : Nat) (wPair : Fin r → Fin r → Int) (b : Fin r → Bool) : Int :=
  sumFinW r (fun i => sumFinW r (fun j =>
    if decide (i.val < j.val) then wPair i j * Int.ofNat (boolDist (b i) (b j)) else 0))

theorem evalPhys_slotPairsSum_eq_zero {N r : Nat}
    (D : (Fin N → Bool) → Int)
    (hbell : ∀ u v : Fin (N + 1), u ≠ v →
      evalPhys D (fun X => Int.ofNat (boolDist (X u) (X v))) = 0)
    (pts : Fin r → Fin (N + 1))
    (hinc : ∀ i j : Fin r, i.val < j.val → (pts i).val < (pts j).val)
    (wPair : Fin r → Fin r → Int) :
    evalPhys D (fun X => slotPairsSum r wPair (fun i => X (pts i))) = 0 := by
  have evalPhys_add {N : Nat} (D : (Fin N → Bool) → Int) (S1 S2 : (Fin (N + 1) → Bool) → Int) :
      evalPhys D (fun X => S1 X + S2 X) = evalPhys D S1 + evalPhys D S2 := by
    unfold evalPhys
    rw [sumBoolVec_congr (fun A => Int.mul_add (D A) (S1 (extendPhys A)) (S2 (extendPhys A)))]
    exact sumBoolVec_add _ _
  have evalPhys_sumFinW {N m : Nat} (D : (Fin N → Bool) → Int)
      (F : Fin m → (Fin (N + 1) → Bool) → Int) :
      evalPhys D (fun X => sumFinW m (fun i => F i X)) =
        sumFinW m (fun i => evalPhys D (F i)) := by
    have evalPhys_zero {N : Nat} (D : (Fin N → Bool) → Int) :
        evalPhys D (fun _ => 0) = 0 := by
      have sumBoolVec_zero (N : Nat) : sumBoolVec N (fun _ => 0) = 0 := by
        induction N with
        | zero => rfl
        | succ n ih => simp [sumBoolVec, ih]
      unfold evalPhys
      rw [sumBoolVec_congr (fun _ => Int.mul_zero _)]
      exact sumBoolVec_zero N
    induction m with
    | zero => exact evalPhys_zero D
    | succ n ih =>
      simp only [sumFinW]
      rw [evalPhys_add, ih (fun i => F i.castSucc)]
  have evalPhys_zero {N : Nat} (D : (Fin N → Bool) → Int) :
      evalPhys D (fun _ => 0) = 0 := by
    have sumBoolVec_zero (N : Nat) : sumBoolVec N (fun _ => 0) = 0 := by
      induction N with
      | zero => rfl
      | succ n ih => simp [sumBoolVec, ih]
    unfold evalPhys
    rw [sumBoolVec_congr (fun _ => Int.mul_zero _)]
    exact sumBoolVec_zero N
  unfold slotPairsSum
  rw [evalPhys_sumFinW]
  rw [sumFinW_congr r _ (fun _ => (0 : Int))]
  · exact sumFinW_zero r
  · intro i
    rw [evalPhys_sumFinW]
    rw [sumFinW_congr r _ (fun _ => (0 : Int))]
    · exact sumFinW_zero r
    · intro j
      by_cases hlt : i.val < j.val
      · simp only [decide_eq_true hlt, ↓reduceIte]
        have hne : pts i ≠ pts j := fun h => Nat.ne_of_lt (hinc i j hlt) (congrArg Fin.val h)
        rw [evalPhys_smul, hbell (pts i) (pts j) hne, Int.mul_zero]
      · simp only [decide_eq_false hlt, Bool.false_eq_true, ↓reduceIte]
        exact evalPhys_zero D

/-- Even-parity identity for a four-arm unit star: `2 * S_{K_4}(b) = ∑_{i<j} boolDist(b_i, b_j) - W_4(b)`. -/
theorem slotK4_identity :
    ∀ b0 b1 b2 b3 : Bool,
      let b : Fin 4 → Bool := fun i =>
        if i.val == 0 then b0 else if i.val == 1 then b1 else if i.val == 2 then b2 else b3
      2 * Int.ofNat (slotStarEntropy (fun _ => 1) b) =
        slotPairsSum 4 (fun _ _ => 1) b - slotEvenParityInt (fun _ => true) b := by
  decide

/-- Even-parity identity for a `(2, 1, 1, 1, 1)` five-arm weighted star. -/
theorem slotFlower5_identity :
    ∀ (hIdx : Fin 5) (b0 b1 b2 b3 b4 : Bool),
      let b : Fin 5 → Bool := fun i =>
        if i.val == 0 then b0 else if i.val == 1 then b1 else if i.val == 2 then b2
        else if i.val == 3 then b3 else b4
      4 * Int.ofNat (slotStarEntropy (flower5SlotW hIdx) b) =
        slotPairsSum 5 (fun i j => if i == hIdx || j == hIdx then 3 else 1) b -
        sumFinW 5 (fun q => (if q == hIdx then (-1 : Int) else 1) *
                            slotEvenParityInt (fun t => t != q) b) := by
  decide

/-- Slot weights `(3, 1, 1, 1, 1, 1)` for a six-arm weighted star with heavy slot `hIdx : Fin 6`. -/
def flower6SlotW (hIdx : Fin 6) (i : Fin 6) : Nat :=
  if i == hIdx then 3 else 1

/-! ### General `2p ≥ 6` Flower Expansion via Recursive `GF(2)` Pair-Products (`prodXorTerms`) -/

/-- Recursive expansion of `∏_{q ∈ l} (1 - χ_{h, q}(X))` into signed even-cardinality subsets `S ⊆ {h} ∪ l`,
    separating the top full-product subset `( (-1)^{|l|}, fullXor h l )` from all strictly smaller subsets! -/
def fullXor {P : Nat} (h : Fin P) : List (Fin P) → (Fin P → Bool)
  | [] => fun _ => false
  | q :: qs => fun p => xor (fullXor h qs p) (p == h || p == q)

def lowerXorTerms {P : Nat} (h : Fin P) : List (Fin P) → List (Int × (Fin P → Bool))
  | [] => []
  | q :: qs =>
      let prev := lowerXorTerms h qs
      let topSign : Int := if qs.length % 2 == 0 then 1 else -1
      (topSign, fullXor h qs) ::
        (prev ++ prev.map (fun e => (-e.1, fun p => xor (e.2 p) (p == h || p == q))))

def evalSignedChi {P : Nat} (X : Fin P → Bool) : List (Int × (Fin P → Bool)) → Int
  | [] => 0
  | (c, S) :: tl => c * (1 - 2 * evenParityInt S X) + evalSignedChi X tl

def evalSignedEvenParity {P : Nat} (X : Fin P → Bool) : List (Int × (Fin P → Bool)) → Int
  | [] => 0
  | (c, S) :: tl => (-c) * evenParityInt S X + evalSignedEvenParity X tl

/-- Inductive step for `|M| = 2p ≥ 6`: vanishing on `wFlower M h` and all smaller even parity functionals forces vanishing on `evenParityInt M`. -/
theorem evalPhys_evenParity_flower2p_step {N : Nat}
    (D : (Fin N → Bool) → Int)
    (hbell : ∀ u v : Fin (N + 1), u ≠ v →
      evalPhys D (fun X => Int.ofNat (boolDist (X u) (X v))) = 0)
    (M : Fin (N + 1) → Bool) (h : Fin (N + 1))
    (hM : M h = true) (hcard6 : 6 ≤ cardBool M) (heven : cardBool M % 2 = 0)
    (hflower0 : evalPhys D (fun X => Int.ofNat (starEntropy (wFlower M h) X)) = 0)
    (hIH : ∀ S : Fin (N + 1) → Bool, 2 ≤ cardBool S → cardBool S < cardBool M → cardBool S % 2 = 0 →
      evalPhys D (evenParityInt S) = 0) :
    evalPhys D (evenParityInt M) = 0 := by
  have evalPhys_add {N : Nat} (D : (Fin N → Bool) → Int) (S1 S2 : (Fin (N + 1) → Bool) → Int) :
      evalPhys D (fun X => S1 X + S2 X) = evalPhys D S1 + evalPhys D S2 := by
    unfold evalPhys
    rw [sumBoolVec_congr (fun A => Int.mul_add (D A) (S1 (extendPhys A)) (S2 (extendPhys A)))]
    exact sumBoolVec_add _ _
  have lowerXorTerms_properties {P : Nat} (h : Fin P) (l : List (Fin P))
      (hnodup : List.Pairwise (fun a b => a.val < b.val) l)
      (hnot_in : ∀ q ∈ l, h ≠ q) :
      let topSign : Int := if l.length % 2 == 0 then 1 else -1
      (∀ X : Fin P → Bool,
        topSign * (1 - 2 * evenParityInt (fullXor h l) X) + evalSignedChi X (lowerXorTerms h l) =
          if l.all (fun q => X q != X h) then (2 : Int) ^ l.length else 0) ∧
      (l ≠ [] → topSign + (lowerXorTerms h l).foldr (fun e acc => e.1 + acc) 0 = 0) ∧
      (∀ p : Fin P, fullXor h l p =
        (if p == h then decide (l.length % 2 = 1) else l.any (fun q => q == p))) ∧
      (∀ e ∈ lowerXorTerms h l,
        cardBool e.2 % 2 = 0 ∧
        (∀ p : Fin P, e.2 p = true → p = h ∨ p ∈ l) ∧
        (∃ q ∈ l, e.2 q = false)) := by
    have cardBool_xor_pair_even {P : Nat} {S : Fin P → Bool}
        (hev : cardBool S % 2 = 0) {h q : Fin P} (hne : h ≠ q) :
        cardBool (fun p => xor (S p) (p == h || p == q)) % 2 = 0 := by
      unfold cardBool at hev ⊢
      have hpt : ∀ p : Fin P,
          (if xor (S p) (p == h || p == q) then 1 else 0) +
            2 * (if S p && (p == h || p == q) then 1 else 0) =
          (if S p then 1 else 0) + (if p == h then 1 else 0) + (if p == q then 1 else 0) := by
        intro p
        by_cases hp1 : p = h
        · subst hp1; simp [beq_false_of_ne hne]; cases S p <;> rfl
        · by_cases hp2 : p = q
          · subst hp2; simp [beq_false_of_ne hne.symm]; cases S p <;> rfl
          · simp [beq_false_of_ne hp1, beq_false_of_ne hp2]
      have hsum1 := sumFin_congr P _ _ hpt
      have hmul2 : ∀ (m : Nat) (f : Fin m → Nat), sumFin m (fun p => 2 * f p) = 2 * sumFin m f := by
        intro m f; induction m with
        | zero => rfl
        | succ n ih => simp [sumFin, ih (fun i => f i.castSucc)]; omega
      rw [sumFin_add_nat, hmul2, sumFin_add_nat, sumFin_add_nat,
          sumFin_ite_eq h (fun _ => 1), sumFin_ite_eq q (fun _ => 1)] at hsum1
      dsimp only at hev hsum1 ⊢
      omega
    have chi_xor_pair {P : Nat} (S : Fin P → Bool) {h q : Fin P} (hne : h ≠ q)
        (X : Fin P → Bool) :
        (1 - 2 * evenParityInt (fun p => xor (S p) (p == h || p == q)) X) =
          (1 - 2 * evenParityInt S X) * (if X h == X q then 1 else -1) := by
      have hmod : (cardBool (fun p => xor (S p) (p == h || p == q) && X p)) % 2 =
          (cardBool (fun p => S p && X p) + (if xor (X h) (X q) then 1 else 0)) % 2 := by
        unfold cardBool
        have hpt : ∀ p : Fin P,
            (if xor (S p) (p == h || p == q) && X p then 1 else 0) +
              2 * (if S p && (p == h || p == q) && X p then 1 else 0) =
            (if S p && X p then 1 else 0) +
              (if p == h then (if X p then 1 else 0) else 0) +
              (if p == q then (if X p then 1 else 0) else 0) := by
          intro p
          by_cases hp1 : p = h
          · subst hp1; simp [beq_false_of_ne hne]; cases S p <;> cases X p <;> rfl
          · by_cases hp2 : p = q
            · subst hp2; simp [beq_false_of_ne hne.symm]; cases S p <;> cases X p <;> rfl
            · simp [beq_false_of_ne hp1, beq_false_of_ne hp2]
        have hsum1 := sumFin_congr P _ _ hpt
        have hmul2 : ∀ (m : Nat) (f : Fin m → Nat), sumFin m (fun p => 2 * f p) = 2 * sumFin m f := by
          intro m f; induction m with
          | zero => rfl
          | succ n ih => simp [sumFin, ih (fun i => f i.castSucc)]; omega
        rw [sumFin_add_nat, hmul2] at hsum1
        rw [sumFin_add_nat, sumFin_add_nat, sumFin_ite_eq h, sumFin_ite_eq q] at hsum1
        dsimp only at hsum1 ⊢
        cases hxh : X h <;> cases hxq : X q <;> simp [hxh, hxq] at hsum1 ⊢ <;> omega
      unfold evenParityInt evenParityNat
      rw [hmod]
      let s := cardBool (fun p => S p && X p) % 2
      have hs : s = 0 ∨ s = 1 := by omega
      cases hxh : X h <;> cases hxq : X q <;> simp <;> omega
    induction l with
    | nil =>
      refine ⟨?_, fun hne => absurd rfl hne, ?_, fun _ hmem => nomatch hmem⟩
      · intro X
        simp [lowerXorTerms, evalSignedChi, fullXor, evenParityInt, evenParityNat, cardBool]
        have hz : ∀ t, sumFin t (fun _ => 0) = 0 := fun t => by
          induction t with | zero => rfl | succ t' iht => simp [sumFin, iht]
        simp [hz P]
      · intro p; simp [fullXor]
    | cons q qs ih =>
      rcases List.pairwise_cons.mp hnodup with ⟨hq_lt, hpw_qs⟩
      have hhq : h ≠ q := hnot_in q (.head qs)
      have hnot_qs : ∀ x ∈ qs, h ≠ x := fun x hx => hnot_in x (.tail q hx)
      have hq_not_qs : ∀ x ∈ qs, q ≠ x := fun x hx heq => Nat.ne_of_lt (hq_lt x hx) (congrArg Fin.val heq)
      rcases ih hpw_qs hnot_qs with ⟨hprod_qs, hsum_qs, hfull_qs, hlow_qs⟩
      let prevSign : Int := if qs.length % 2 == 0 then 1 else -1
      have htop_rel : (if (q :: qs).length % 2 == 0 then (1 : Int) else -1) = -prevSign := by
        dsimp only [prevSign, List.length]
        by_cases hev : qs.length % 2 = 0
        · have hodd : (qs.length + 1) % 2 = 1 := by omega
          simp [hev, hodd]
        · have hev1 : (qs.length + 1) % 2 = 0 := by omega
          simp [hev, hev1]
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro X
        have heval_app : ∀ L1 L2 : List (Int × (Fin P → Bool)),
            evalSignedChi X (L1 ++ L2) = evalSignedChi X L1 + evalSignedChi X L2 := by
          intro L1 L2; induction L1 with
          | nil => simp [evalSignedChi]
          | cons a tl1 iha => simp [evalSignedChi, iha, Int.add_assoc]
        have heval_map : ∀ L : List (Int × (Fin P → Bool)),
            evalSignedChi X (L.map (fun e => (-e.1, fun p => xor (e.2 p) (p == h || p == q)))) =
              -(if X h == X q then 1 else -1) * evalSignedChi X L := by
          intro L; induction L with
          | nil => simp [evalSignedChi]
          | cons a tl1 iha =>
            rcases a with ⟨c, S⟩
            simp only [List.map, evalSignedChi, chi_xor_pair S hhq X, iha]
            cases (X h == X q) <;> simp [Int.neg_mul, Int.mul_neg] <;> omega
        rw [htop_rel]
        simp only [lowerXorTerms, evalSignedChi, heval_app, heval_map, fullXor,
                   chi_xor_pair (fullXor h qs) hhq X]
        have hfactor :
            (-prevSign) * ((1 - 2 * evenParityInt (fullXor h qs) X) * (if X h == X q then 1 else -1)) +
            (prevSign * (1 - 2 * evenParityInt (fullXor h qs) X) +
             (evalSignedChi X (lowerXorTerms h qs) +
              -(if X h == X q then 1 else -1) * evalSignedChi X (lowerXorTerms h qs))) =
            (1 - (if X h == X q then (1 : Int) else -1)) *
            (prevSign * (1 - 2 * evenParityInt (fullXor h qs) X) + evalSignedChi X (lowerXorTerms h qs)) := by
          cases (X h == X q) <;> simp [Int.neg_mul, Int.mul_neg] <;> omega
        rw [hfactor, hprod_qs X]
        simp only [List.all_cons, List.length]
        have hbool : ∀ (b1 b2 b3 : Bool) (n : Nat),
            ((1 - if b2 == b1 then (1 : Int) else -1) * if b3 then (2 : Int) ^ n else 0) =
              if (b1 != b2 && b3) then (2 : Int) ^ (n + 1) else 0 := by
          intro b1 b2 b3 n
          cases b1 <;> cases b2 <;> cases b3 <;> simp [Int.pow_succ] <;> omega
        exact hbool (X q) (X h) (qs.all fun q' => X q' != X h) qs.length
      · intro _
        have hfold_app : ∀ L1 L2 : List (Int × (Fin P → Bool)),
            (L1 ++ L2).foldr (fun e acc => e.1 + acc) 0 =
              L1.foldr (fun e acc => e.1 + acc) 0 + L2.foldr (fun e acc => e.1 + acc) 0 := by
          intro L1 L2; induction L1 with
          | nil => simp
          | cons a tl1 iha => simp [iha]; omega
        have hfold_map : ∀ L : List (Int × (Fin P → Bool)),
            (L.map (fun e => (-e.1, fun p => xor (e.2 p) (p == h || p == q)))).foldr (fun e acc => e.1 + acc) 0 =
              -(L.foldr (fun e acc => e.1 + acc) 0) := by
          intro L; induction L with
          | nil => rfl
          | cons a tl1 iha => simp [iha]; omega
        rw [htop_rel]
        simp only [lowerXorTerms, List.foldr, hfold_app, hfold_map]
        omega
      · intro p
        simp only [fullXor, hfull_qs p, List.length, List.any_cons]
        by_cases hph : p = h
        · subst hph
          simp only [beq_self_eq_true, Bool.true_or, ↓reduceIte]
          by_cases hod : qs.length % 2 = 1
          · have hn1 : ¬ ((qs.length + 1) % 2 = 1) := by omega
            simp [hod, hn1]
          · have h1 : (qs.length + 1) % 2 = 1 := by omega
            simp [hod, h1]
        · have hphf : (p == h) = false := beq_false_of_ne hph
          simp only [hphf, Bool.false_eq_true, ↓reduceIte, Bool.false_or]
          by_cases hpq : p = q
          · subst hpq
            have hanyf : qs.any (fun x => x == p) = false := by
              apply Bool.eq_false_iff.mpr; intro ha
              rcases List.any_eq_true.mp ha with ⟨x, hx, hbeq⟩
              exact hq_not_qs x hx (eq_of_beq hbeq).symm
            simp [hanyf]
          · have hqpf : (q == p) = false := beq_false_of_ne (fun h => hpq h.symm)
            simp [beq_false_of_ne hpq, hqpf]
      · intro e he
        simp only [lowerXorTerms, List.mem_cons, List.mem_append, List.mem_map] at he
        have hfull_even : cardBool (fullXor h qs) % 2 = 0 := by
          have hrec : ∀ (l' : List (Fin P)), (∀ x ∈ l', h ≠ x) → cardBool (fullXor h l') % 2 = 0 := by
            intro l'; induction l' with
            | nil =>
              intro _; unfold fullXor cardBool
              have hz : ∀ t, sumFin t (fun _ => 0) = 0 := fun t => by
                induction t with | zero => rfl | succ t' iht => simp [sumFin, iht]
              simp [hz P]
            | cons x xs ihx =>
              intro hhx
              exact cardBool_xor_pair_even (ihx (fun y hy => hhx y (.tail x hy))) (hhx x (.head xs))
          exact hrec qs hnot_qs
        rcases he with he_top | he_prev | ⟨e0, he0, he_eq⟩
        · rw [he_top]; dsimp only
          refine ⟨hfull_even, ?_, ⟨q, .head qs, ?_⟩⟩
          · intro p hp
            rw [hfull_qs p] at hp
            by_cases hph : p = h
            · exact Or.inl hph
            · simp only [beq_false_of_ne hph, Bool.false_eq_true, ↓reduceIte] at hp
              rcases List.any_eq_true.mp hp with ⟨x, hx, hxp⟩
              exact Or.inr (.tail q (by rw [← eq_of_beq hxp]; exact hx))
          · rw [hfull_qs q]
            have hqh : (q == h) = false := beq_false_of_ne hhq.symm
            simp only [hqh, Bool.false_eq_true, ↓reduceIte]
            apply Bool.eq_false_iff.mpr; intro ha
            rcases List.any_eq_true.mp ha with ⟨x, hx, hxq⟩
            exact hq_not_qs x hx (eq_of_beq hxq).symm
        · rcases hlow_qs e he_prev with ⟨hev0, hsub0, ⟨q0, hq0_in, hq0_f⟩⟩
          refine ⟨hev0, fun p hp => ?_, ⟨q0, .tail q hq0_in, hq0_f⟩⟩
          rcases hsub0 p hp with rfl | hmem_qs
          · exact Or.inl rfl
          · exact Or.inr (.tail q hmem_qs)
        · rw [← he_eq]; dsimp only
          rcases hlow_qs e0 he0 with ⟨hev0, hsub0, ⟨q0, hq0_in, hq0_f⟩⟩
          refine ⟨cardBool_xor_pair_even hev0 hhq, ?_, ⟨q0, .tail q hq0_in, ?_⟩⟩
          · intro p hp
            by_cases hph : p = h
            · exact Or.inl hph
            · by_cases hpq : p = q
              · exact Or.inr (by subst hpq; exact .head qs)
              · simp only [beq_false_of_ne hph, beq_false_of_ne hpq, Bool.or_false, Bool.xor_false] at hp
                rcases hsub0 p hp with rfl | hm
                · exact Or.inl rfl
                · exact Or.inr (.tail q hm)
          · have hq0h : (q0 == h) = false := beq_false_of_ne (hnot_qs q0 hq0_in).symm
            have hq0q : (q0 == q) = false := beq_false_of_ne (hq_not_qs q0 hq0_in).symm
            simp [hq0_f, hq0h, hq0q]
  have evalPhys_sumFinW {N m : Nat} (D : (Fin N → Bool) → Int)
      (F : Fin m → (Fin (N + 1) → Bool) → Int) :
      evalPhys D (fun X => sumFinW m (fun i => F i X)) =
        sumFinW m (fun i => evalPhys D (F i)) := by
    have evalPhys_zero {N : Nat} (D : (Fin N → Bool) → Int) :
        evalPhys D (fun _ => 0) = 0 := by
      have sumBoolVec_zero (N : Nat) : sumBoolVec N (fun _ => 0) = 0 := by
        induction N with
        | zero => rfl
        | succ n ih => simp [sumBoolVec, ih]
      unfold evalPhys
      rw [sumBoolVec_congr (fun _ => Int.mul_zero _)]
      exact sumBoolVec_zero N
    induction m with
    | zero => exact evalPhys_zero D
    | succ n ih =>
      simp only [sumFinW]
      rw [evalPhys_add, ih (fun i => F i.castSucc)]
  have evalPhys_zero {N : Nat} (D : (Fin N → Bool) → Int) :
      evalPhys D (fun _ => 0) = 0 := by
    have sumBoolVec_zero (N : Nat) : sumBoolVec N (fun _ => 0) = 0 := by
      induction N with
      | zero => rfl
      | succ n ih => simp [sumBoolVec, ih]
    unfold evalPhys
    rw [sumBoolVec_congr (fun _ => Int.mul_zero _)]
    exact sumBoolVec_zero N
  let Lpred : Fin (N + 1) → Bool := fun q => M q && (q != h)
  let l : List (Fin (N + 1)) := trueElems Lpred
  have hlen : l.length = cardBool M - 1 := by
    rw [length_trueElems]
    have hsplit : cardBool M = cardBool Lpred + 1 := by
      unfold cardBool Lpred
      have hpt : ∀ p : Fin (N + 1),
          (if M p then 1 else 0) =
            (if M p && (p != h) then 1 else 0) + (if p == h then (if M p then 1 else 0) else 0) := by
        intro p
        by_cases hp : p = h
        · subst hp; simp [hM]
        · simp [beq_false_of_ne hp, bne_iff_ne.mpr hp]
      rw [sumFin_congr (N + 1) _ _ hpt, sumFin_add_nat, sumFin_ite_eq h]
      simp [hM]
    omega
  have hl_odd : l.length % 2 = 1 := by omega
  have hl_ne : l ≠ [] := by intro hnil; rw [hnil, List.length] at hlen; omega
  have hnot_in : ∀ q ∈ l, h ≠ q := by
    intro q hq heq; subst heq
    have hm := (mem_trueElems_iff Lpred h).mp hq
    simp [Lpred] at hm
  rcases lowerXorTerms_properties h l (pairwise_lt_trueElems Lpred) hnot_in with
    ⟨hprod, hcsum, hfull, hlow⟩
  have htopSign : (if l.length % 2 == 0 then (1 : Int) else -1) = -1 := by
    have hn0 : (l.length % 2 == 0) = false := by
      rw [hl_odd]; rfl
    simp [hn0]
  have hfull_eq_M : fullXor h l = M := by
    funext p; rw [hfull p]
    by_cases hph : p = h
    · subst hph; simp [hl_odd, hM]
    · simp only [beq_false_of_ne hph, Bool.false_eq_true, ↓reduceIte]
      by_cases hMp : M p = true
      · rw [hMp]; apply List.any_eq_true.mpr
        refine ⟨p, (mem_trueElems_iff Lpred p).mpr ?_, beq_self_eq_true p⟩
        simp [Lpred, hMp, bne_iff_ne.mpr hph]
      · have hMf : M p = false := Bool.eq_false_iff.mpr hMp
        rw [hMf]; apply Bool.eq_false_iff.mpr; intro ha
        rcases List.any_eq_true.mp ha with ⟨q, hq, hqp⟩
        have hqm := (mem_trueElems_iff Lpred q).mp hq
        rw [eq_of_beq hqp] at hqm
        simp [Lpred, hMf] at hqm
  have hchi_to_ep : ∀ (X : Fin (N + 1) → Bool) (T : List (Int × (Fin (N + 1) → Bool))),
      evalSignedChi X T = T.foldr (fun e acc => e.1 + acc) 0 + 2 * evalSignedEvenParity X T := by
    intro X T; induction T with
    | nil => rfl
    | cons hd tl iht =>
      rcases hd with ⟨c, S⟩
      simp only [evalSignedChi, evalSignedEvenParity, List.foldr, iht]
      rw [Int.mul_sub, Int.mul_one,
          ← Int.mul_assoc c 2 (evenParityInt S X), Int.mul_comm c 2, Int.mul_assoc 2 c (evenParityInt S X),
          Int.mul_add 2 ((-c) * evenParityInt S X), Int.neg_mul, Int.mul_neg]
      omega
  have hall_eq_sep : ∀ X : Fin (N + 1) → Bool,
      l.all (fun q => X q != X h) = isSeparating M h X := by
    intro X
    by_cases hs : isSeparating M h X = true
    · rw [hs]; apply List.all_eq_true.mpr; intro q hq
      have hqm := (mem_trueElems_iff Lpred q).mp hq
      simp only [Lpred, Bool.and_eq_true, bne_iff_ne] at hqm
      have hsep_all := allFin_eq_true_iff.mp hs q
      cases hxh : X h <;> cases hxq : X q <;> simp [hqm.1, bne_iff_ne.mpr hqm.2, hxh, hxq] at hsep_all ⊢
    · have hsf : isSeparating M h X = false := Bool.eq_false_iff.mpr hs
      rw [hsf]; apply Bool.eq_false_iff.mpr; intro hall
      apply hs; apply allFin_eq_true_iff.mpr; intro q
      by_cases hMq : M q = true
      · by_cases hqh : q = h
        · subst hqh; simp
        · have hql : q ∈ l := (mem_trueElems_iff Lpred q).mpr (by simp [Lpred, hMq, bne_iff_ne.mpr hqh])
          have hqx := List.all_eq_true.mp hall q hql
          cases hxh : X h <;> cases hxq : X q <;> simp [hxh, hxq, hMq, bne_iff_ne.mpr hqh] at hqx ⊢
      · simp [Bool.eq_false_iff.mpr hMq]
  have hsep_pw : ∀ X : Fin (N + 1) → Bool,
      (2 : Int) ^ (l.length - 1) * (if isSeparating M h X then 1 else 0) =
        evenParityInt M X + evalSignedEvenParity X (lowerXorTerms h l) := by
    intro X
    have hp := hprod X
    rw [htopSign, hfull_eq_M, hchi_to_ep, hall_eq_sep X] at hp
    have hcs := hcsum hl_ne
    rw [htopSign] at hcs
    have hpow : (2 : Int) ^ l.length = 2 * (2 : Int) ^ (l.length - 1) := by
      have hl1 : l.length = (l.length - 1) + 1 := by omega
      conv => lhs; rw [hl1]
      rw [Int.pow_succ, Int.mul_comm]
    rw [hpow] at hp
    cases hsep : isSeparating M h X <;> simp [hsep] at hp ⊢ <;> omega
  have hrhs_bell0 : evalPhys D (fun X => Int.ofNat (sumFin (N + 1)
      (fun q => if (M q && (q != h)) then boolDist (X h) (X q) else 0))) = 0 := by
    have hcast_sum : ∀ (m : Nat) (F : Fin m → (Fin (N + 1) → Bool) → Nat),
        (fun X => Int.ofNat (sumFin m (fun i => F i X))) =
          (fun X => sumFinW m (fun i => Int.ofNat (F i X))) := by
      intro m; induction m with
      | zero => intro _; rfl
      | succ n ihn =>
        intro F; funext X; simp only [sumFin, sumFinW, Int.ofNat_eq_natCast, Int.natCast_add]
        have := congrFun (ihn (fun i => F i.castSucc)) X
        simpa [Int.ofNat_eq_natCast] using congrArg (fun z => z + (F (Fin.last n) X : Int)) this
    rw [hcast_sum, evalPhys_sumFinW]
    rw [sumFinW_congr (N + 1) _ (fun _ => (0 : Int))]
    · exact sumFinW_zero (N + 1)
    · intro q
      by_cases hcond : (M q && (q != h)) = true
      · simp only [hcond, ↓reduceIte]
        have hqh : h ≠ q := fun heq => by subst heq; simp at hcond
        exact hbell h q hqh
      · simp only [Bool.eq_false_iff.mpr hcond, Bool.false_eq_true, ↓reduceIte]
        exact evalPhys_zero D
  have hfl_id : ∀ X : Fin (N + 1) → Bool,
      (2 : Int) ^ (l.length - 2) * Int.ofNat (starEntropy (wFlower M h) X) +
        (evenParityInt M X + evalSignedEvenParity X (lowerXorTerms h l)) =
      (2 : Int) ^ (l.length - 2) * Int.ofNat (sumFin (N + 1)
        (fun q => if (M q && (q != h)) then boolDist (X h) (X q) else 0)) := by
    intro X
    have hst := starEntropy_wFlower_add_two_sep M h hM (by omega) X
    unfold sepFun at hst
    have hst_int := congrArg (fun z : Nat => (2 : Int) ^ (l.length - 2) * Int.ofNat z) hst
    simp only [Int.ofNat_eq_natCast, Int.natCast_add, Int.natCast_mul, Int.mul_add] at hst_int
    have h2pow : (2 : Int) ^ (l.length - 2) * ((2 : Nat) * ((if isSeparating M h X then 1 else 0 : Nat) : Int)) =
        (2 : Int) ^ (l.length - 1) * (if isSeparating M h X then 1 else 0) := by
      have hl2 : l.length - 1 = (l.length - 2) + 1 := by omega
      rw [hl2, Int.pow_succ]
      cases isSeparating M h X <;> simp
    rw [h2pow, hsep_pw X] at hst_int
    simpa [Int.ofNat_eq_natCast] using hst_int
  have hlow0 : evalPhys D (fun X => evalSignedEvenParity X (lowerXorTerms h l)) = 0 := by
    have hrec : ∀ (T : List (Int × (Fin (N + 1) → Bool))),
        (∀ e ∈ T, cardBool e.2 % 2 = 0 ∧
                  (∀ p, e.2 p = true → p = h ∨ p ∈ l) ∧
                  (∃ q ∈ l, e.2 q = false)) →
        evalPhys D (fun X => evalSignedEvenParity X T) = 0 := by
      intro T hT; induction T with
      | nil => exact evalPhys_zero D
      | cons hd tl iht =>
        rcases hd with ⟨c, S⟩
        have hhead := hT (c, S) (.head tl)
        dsimp only at hhead
        rcases hhead with ⟨hSev, hSsub, ⟨q0, hq0_in, hq0_f⟩⟩
        have hS_lt : cardBool S < cardBool M := by
          have hMq0 : M q0 = true := by
            have hm := (mem_trueElems_iff Lpred q0).mp hq0_in
            simp [Lpred] at hm; exact hm.1
          have hle_pt : ∀ p : Fin (N + 1),
              (if S p then 1 else 0) + (if p == q0 then 1 else 0) ≤ (if M p then 1 else 0) := by
            intro p
            by_cases hpq0 : p = q0
            · subst hpq0; simp [hq0_f, hMq0]
            · simp only [beq_false_of_ne hpq0]
              by_cases hSp : S p = true
              · have hMp : M p = true := by
                  rcases hSsub p hSp with rfl | hpl
                  · exact hM
                  · have hm := (mem_trueElems_iff Lpred p).mp hpl
                    simp [Lpred] at hm; exact hm.1
                simp [hSp, hMp]
              · simp [Bool.eq_false_iff.mpr hSp]
          have hsum_le : ∀ (m : Nat) (f1 f2 : Fin m → Nat),
              (∀ i, f1 i ≤ f2 i) → sumFin m f1 ≤ sumFin m f2 := by
            intro m; induction m with
            | zero => intro _ _ _; simp [sumFin]
            | succ n ihn =>
              intro f1 f2 h12; simp only [sumFin]
              have := ihn (fun i => f1 i.castSucc) (fun i => f2 i.castSucc) (fun i => h12 i.castSucc)
              have := h12 (Fin.last n)
              omega
          have h1 := hsum_le (N + 1) _ _ hle_pt
          rw [sumFin_add_nat, sumFin_ite_eq q0 (fun _ => 1)] at h1
          change cardBool S + 1 ≤ cardBool M at h1
          omega
        have hDS0 : evalPhys D (evenParityInt S) = 0 := by
          by_cases hS0 : cardBool S = 0
          · have hSf : ∀ p, S p = false := by
              intro p
              by_cases hSp : S p = true
              · exfalso
                have hle_sum : ∀ (m : Nat) (f : Fin m → Nat) (x : Fin m), f x ≤ sumFin m f := by
                  intro m; induction m with
                  | zero => intro _ x; exact Fin.elim0 x
                  | succ m' ihm =>
                    intro f x; simp only [sumFin]; refine Fin.lastCases ?_ ?_ x
                    · omega
                    · intro j; have := ihm (fun k => f k.castSucc) j; omega
                have := hle_sum (N + 1) (fun q => if S q then 1 else 0) p
                unfold cardBool at hS0; simp [hSp] at this; omega
              · exact Bool.eq_false_iff.mpr hSp
            have hep0 : ∀ X, evenParityInt S X = 0 := by
              intro X; unfold evenParityInt evenParityNat cardBool
              have hz : ∀ t, sumFin t (fun _ => 0) = 0 := fun t => by
                induction t with | zero => rfl | succ t' iht => simp [sumFin, iht]
              simp [hSf, hz (N + 1)]
            rw [show evenParityInt S = (fun _ => 0) from funext hep0]
            exact evalPhys_zero D
          · exact hIH S (by omega) hS_lt hSev
        simp only [evalSignedEvenParity]
        rw [evalPhys_add, evalPhys_smul, hDS0, Int.mul_zero, Int.zero_add]
        exact iht (fun e he => hT e (.tail (c, S) he))
    exact hrec (lowerXorTerms h l) hlow
  have heval := congrArg (evalPhys D) (funext hfl_id)
  rw [evalPhys_add, evalPhys_add, evalPhys_smul, evalPhys_smul,
      hflower0, hrhs_bell0, hlow0] at heval
  omega

/-! ## Section 4: Linear system on the 42 base even subsets of `Fin 7` -/

/-- Lift a 7-party base subset `M0 : Fin 7 → Bool` to `{0, 1, 2, 3, 4, 5, 6 + k} ⊆ Fin (6 + k + 1)`. -/
def liftBasePred (k : Nat) (M0 : Fin 7 → Bool) (p : Fin (6 + k + 1)) : Bool :=
  if h : p.val < 6 then M0 ⟨p.val, by omega⟩
  else if p.val = 6 + k then M0 ⟨6, Nat.le_of_ble_eq_true rfl⟩
  else false

theorem tupleMask_liftBaseParty_eq_liftBasePred (k : Nat) {r : Nat}
    (pts0 : Fin r → Fin 7) (mask : Fin r → Bool) :
    tupleMask (fun i => liftBaseParty k (pts0 i)) mask =
      liftBasePred k (tupleMask pts0 mask) := by
  have fin_beq_val {n : Nat} (a b : Fin n) : (a == b) = (a.val == b.val) := by
    by_cases h : a = b
    · subst h; simp
    · have hv : a.val ≠ b.val := fun hv => h (Fin.ext hv)
      simp [beq_false_of_ne h, beq_false_of_ne hv]
  funext ⟨pv, hpv⟩
  unfold tupleMask liftBasePred
  have hval_lift : ∀ q : Fin 7, (liftBaseParty k q).val = if q.val < 6 then q.val else 6 + k := by
    intro q; unfold liftBaseParty; by_cases hq : q.val < 6 <;> simp [hq]
  by_cases h6 : pv < 6
  · simp only [h6, ↓reduceDIte]
    have hcongr : sumFin r (fun i => if mask i && (liftBaseParty k (pts0 i) == ⟨pv, hpv⟩) then 1 else 0) =
        sumFin r (fun i => if mask i && (pts0 i == ⟨pv, Nat.lt_succ_of_lt h6⟩) then 1 else 0) := by
      apply sumFin_congr; intro i
      rw [fin_beq_val (liftBaseParty k (pts0 i)) ⟨pv, hpv⟩,
          fin_beq_val (pts0 i) ⟨pv, Nat.lt_succ_of_lt h6⟩, hval_lift (pts0 i)]
      dsimp only
      by_cases hi : (pts0 i).val < 6
      · simp [hi]
      · have hne1 : 6 + k ≠ pv := Nat.ne_of_gt (Nat.lt_of_lt_of_le h6 (Nat.le_add_right 6 k))
        have hne2 : (pts0 i).val ≠ pv := Nat.ne_of_gt (Nat.lt_of_lt_of_le h6 (Nat.le_of_not_lt hi))
        simp [hi, beq_false_of_ne hne1, beq_false_of_ne hne2]
    rw [hcongr]
  · simp only [h6, ↓reduceDIte]
    by_cases hO : pv = 6 + k
    · subst hO
      simp only [↓reduceIte]
      have hcongr : sumFin r (fun i => if mask i && (liftBaseParty k (pts0 i) == ⟨6 + k, hpv⟩) then 1 else 0) =
          sumFin r (fun i => if mask i && (pts0 i == ⟨6, Nat.le_of_ble_eq_true rfl⟩) then 1 else 0) := by
        apply sumFin_congr; intro i
        rw [fin_beq_val (liftBaseParty k (pts0 i)) ⟨6 + k, hpv⟩,
            fin_beq_val (pts0 i) ⟨6, Nat.le_of_ble_eq_true rfl⟩, hval_lift (pts0 i)]
        dsimp only
        by_cases hi : (pts0 i).val < 6
        · have hne1 : (pts0 i).val ≠ 6 + k := Nat.ne_of_lt (Nat.lt_of_lt_of_le hi (Nat.le_add_right 6 k))
          have hne2 : (pts0 i).val ≠ 6 := Nat.ne_of_lt hi
          simp [hi, beq_false_of_ne hne1, beq_false_of_ne hne2]
        · have heq6 : (pts0 i).val = 6 := Nat.le_antisymm (Nat.le_of_lt_succ (pts0 i).isLt) (Nat.le_of_not_lt hi)
          simp [heq6]
      rw [hcongr]
    · simp only [hO, ↓reduceIte]
      have hz : sumFin r (fun i => if mask i && (liftBaseParty k (pts0 i) == ⟨pv, hpv⟩) then 1 else 0) = 0 := by
        have h0 : ∀ m, sumFin m (fun _ => 0) = 0 := fun m => by
          induction m with | zero => rfl | succ m' ihm => simp [sumFin, ihm]
        refine Eq.trans ?_ (h0 r)
        apply sumFin_congr; intro i
        rw [fin_beq_val (liftBaseParty k (pts0 i)) ⟨pv, hpv⟩, hval_lift (pts0 i)]
        dsimp only
        by_cases hi : (pts0 i).val < 6
        · have hne1 : (pts0 i).val ≠ pv := Nat.ne_of_lt (Nat.lt_of_lt_of_le hi (Nat.le_of_not_lt h6))
          simp [hi, beq_false_of_ne hne1]
        · have hne1 : 6 + k ≠ pv := fun h => hO h.symm
          simp [hi, beq_false_of_ne hne1]
      rw [hz]; rfl

/-- 7-bit masks of the 42 even-cardinality (`|M0| ∈ {4, 6}`) subsets of `Fin 7`
    (`0..34` are the 35 4-subsets; `35..41` are the 7 6-subsets; `#40` = `125` = `{0,2,3,4,5,6}`). -/
def baseVarMask (j : Fin 42) : Nat :=
  match j.val with
  | 0 => 15 | 1 => 23 | 2 => 39 | 3 => 71 | 4 => 27 | 5 => 43 | 6 => 75
  | 7 => 51 | 8 => 83 | 9 => 99 | 10 => 29 | 11 => 45 | 12 => 77 | 13 => 53
  | 14 => 85 | 15 => 101 | 16 => 57 | 17 => 89 | 18 => 105 | 19 => 113 | 20 => 30
  | 21 => 46 | 22 => 78 | 23 => 54 | 24 => 86 | 25 => 102 | 26 => 58 | 27 => 90
  | 28 => 106 | 29 => 114 | 30 => 60 | 31 => 92 | 32 => 108 | 33 => 116 | 34 => 120
  | 35 => 63 | 36 => 95 | 37 => 111 | 38 => 119 | 39 => 123 | 40 => 125 | _ => 126

def baseVarPred (j : Fin 42) (q : Fin 7) : Bool :=
  ((baseVarMask j >>> q.val) &&& 1) == 1

def maskOfPred7 (M0 : Fin 7 → Bool) : Nat :=
  (if M0 (finOfNat7 0) then 1 else 0) +
  (if M0 (finOfNat7 1) then 2 else 0) +
  (if M0 (finOfNat7 2) then 4 else 0) +
  (if M0 (finOfNat7 3) then 8 else 0) +
  (if M0 (finOfNat7 4) then 16 else 0) +
  (if M0 (finOfNat7 5) then 32 else 0) +
  (if M0 (finOfNat7 6) then 64 else 0)

def findBaseVarByMask (m : Nat) : Fin 42 :=
  (if Nat.ble m 83 then
    (if Nat.ble m 51 then
      (if Nat.ble m 30 then
        (if Nat.ble m 23 then
          (if Nat.ble m 15 then
            (if m == 15 then finOfNat42 0 else finOfNat42 0)
          else
            (if m == 23 then finOfNat42 1 else finOfNat42 0))
        else
          (if Nat.ble m 27 then
            (if m == 27 then finOfNat42 4 else finOfNat42 0)
          else
            (if Nat.ble m 29 then
              (if m == 29 then finOfNat42 10 else finOfNat42 0)
            else
              (if m == 30 then finOfNat42 20 else finOfNat42 0))))
      else
        (if Nat.ble m 43 then
          (if Nat.ble m 39 then
            (if m == 39 then finOfNat42 2 else finOfNat42 0)
          else
            (if m == 43 then finOfNat42 5 else finOfNat42 0))
        else
          (if Nat.ble m 45 then
            (if m == 45 then finOfNat42 11 else finOfNat42 0)
          else
            (if Nat.ble m 46 then
              (if m == 46 then finOfNat42 21 else finOfNat42 0)
            else
              (if m == 51 then finOfNat42 7 else finOfNat42 0)))))
    else
      (if Nat.ble m 60 then
        (if Nat.ble m 54 then
          (if Nat.ble m 53 then
            (if m == 53 then finOfNat42 13 else finOfNat42 0)
          else
            (if m == 54 then finOfNat42 23 else finOfNat42 0))
        else
          (if Nat.ble m 57 then
            (if m == 57 then finOfNat42 16 else finOfNat42 0)
          else
            (if Nat.ble m 58 then
              (if m == 58 then finOfNat42 26 else finOfNat42 0)
            else
              (if m == 60 then finOfNat42 30 else finOfNat42 0))))
      else
        (if Nat.ble m 75 then
          (if Nat.ble m 63 then
            (if m == 63 then finOfNat42 35 else finOfNat42 0)
          else
            (if Nat.ble m 71 then
              (if m == 71 then finOfNat42 3 else finOfNat42 0)
            else
              (if m == 75 then finOfNat42 6 else finOfNat42 0)))
        else
          (if Nat.ble m 77 then
            (if m == 77 then finOfNat42 12 else finOfNat42 0)
          else
            (if Nat.ble m 78 then
              (if m == 78 then finOfNat42 22 else finOfNat42 0)
            else
              (if m == 83 then finOfNat42 8 else finOfNat42 0))))))
  else
    (if Nat.ble m 105 then
      (if Nat.ble m 92 then
        (if Nat.ble m 86 then
          (if Nat.ble m 85 then
            (if m == 85 then finOfNat42 14 else finOfNat42 0)
          else
            (if m == 86 then finOfNat42 24 else finOfNat42 0))
        else
          (if Nat.ble m 89 then
            (if m == 89 then finOfNat42 17 else finOfNat42 0)
          else
            (if Nat.ble m 90 then
              (if m == 90 then finOfNat42 27 else finOfNat42 0)
            else
              (if m == 92 then finOfNat42 31 else finOfNat42 0))))
      else
        (if Nat.ble m 99 then
          (if Nat.ble m 95 then
            (if m == 95 then finOfNat42 36 else finOfNat42 0)
          else
            (if m == 99 then finOfNat42 9 else finOfNat42 0))
        else
          (if Nat.ble m 101 then
            (if m == 101 then finOfNat42 15 else finOfNat42 0)
          else
            (if Nat.ble m 102 then
              (if m == 102 then finOfNat42 25 else finOfNat42 0)
            else
              (if m == 105 then finOfNat42 18 else finOfNat42 0)))))
    else
      (if Nat.ble m 114 then
        (if Nat.ble m 108 then
          (if Nat.ble m 106 then
            (if m == 106 then finOfNat42 28 else finOfNat42 0)
          else
            (if m == 108 then finOfNat42 32 else finOfNat42 0))
        else
          (if Nat.ble m 111 then
            (if m == 111 then finOfNat42 37 else finOfNat42 0)
          else
            (if Nat.ble m 113 then
              (if m == 113 then finOfNat42 19 else finOfNat42 0)
            else
              (if m == 114 then finOfNat42 29 else finOfNat42 0))))
      else
        (if Nat.ble m 120 then
          (if Nat.ble m 116 then
            (if m == 116 then finOfNat42 33 else finOfNat42 0)
          else
            (if Nat.ble m 119 then
              (if m == 119 then finOfNat42 38 else finOfNat42 0)
            else
              (if m == 120 then finOfNat42 34 else finOfNat42 0)))
        else
          (if Nat.ble m 123 then
            (if m == 123 then finOfNat42 39 else finOfNat42 0)
          else
            (if Nat.ble m 125 then
              (if m == 125 then finOfNat42 40 else finOfNat42 0)
            else
              (if m == 126 then finOfNat42 41 else finOfNat42 0)))))))

def findBaseVar (M0 : Fin 7 → Bool) : Fin 42 :=
  findBaseVarByMask (maskOfPred7 M0)

theorem baseVarPred_findBaseVar_eq {M0 : Fin 7 → Bool}
    (hc : cardBool M0 = 4 ∨ cardBool M0 = 6) :
    baseVarPred (findBaseVar M0) = M0 := by
  have maskOfPred7_bit_eq (M0 : Fin 7 → Bool) :
      (fun q : Fin 7 => (((maskOfPred7 M0 >>> q.val) &&& 1) == 1)) = M0 := by
    have h128 : ∀ (b0 b1 b2 b3 b4 b5 b6 : Bool) (q : Fin 7),
        let M' : Fin 7 → Bool := fun i =>
          if i.val == 0 then b0 else if i.val == 1 then b1 else if i.val == 2 then b2
          else if i.val == 3 then b3 else if i.val == 4 then b4 else if i.val == 5 then b5 else b6
        (((maskOfPred7 M' >>> q.val) &&& 1) == 1) = M' q := by decide +revert
    funext q
    have hM' : M0 = fun i : Fin 7 =>
        if i.val == 0 then M0 ⟨0, Nat.le_of_ble_eq_true rfl⟩ else if i.val == 1 then M0 ⟨1, Nat.le_of_ble_eq_true rfl⟩
        else if i.val == 2 then M0 ⟨2, Nat.le_of_ble_eq_true rfl⟩ else if i.val == 3 then M0 ⟨3, Nat.le_of_ble_eq_true rfl⟩
        else if i.val == 4 then M0 ⟨4, Nat.le_of_ble_eq_true rfl⟩ else if i.val == 5 then M0 ⟨5, Nat.le_of_ble_eq_true rfl⟩
        else M0 ⟨6, Nat.le_of_ble_eq_true rfl⟩ := by
      funext ⟨iv, hiv⟩
      have hc7 : iv = 0 ∨ iv = 1 ∨ iv = 2 ∨ iv = 3 ∨ iv = 4 ∨ iv = 5 ∨ iv = 6 := by omega
      rcases hc7 with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    conv => lhs; rw [hM']
    conv => rhs; rw [hM']
    exact h128 _ _ _ _ _ _ _ q
  have baseVarMask_findBaseVarByMask :
      ∀ m : Fin 128,
        let M0 : Fin 7 → Bool := fun q => ((m.val >>> q.val) &&& 1) == 1
        (cardBool M0 == 4 || cardBool M0 == 6) = true →
        baseVarMask (findBaseVarByMask m.val) = m.val := by
    decide +revert
  have maskOfPred7_lt_128 (M0 : Fin 7 → Bool) : maskOfPred7 M0 < 128 := by
    unfold maskOfPred7
    have hb : ∀ b : Bool, ∀ w : Nat, (if b then w else 0) ≤ w := fun b w => by cases b <;> simp
    have h0 := hb (M0 (finOfNat7 0)) 1
    have h1 := hb (M0 (finOfNat7 1)) 2
    have h2 := hb (M0 (finOfNat7 2)) 4
    have h3 := hb (M0 (finOfNat7 3)) 8
    have h4 := hb (M0 (finOfNat7 4)) 16
    have h5 := hb (M0 (finOfNat7 5)) 32
    have h6 := hb (M0 (finOfNat7 6)) 64
    omega
  have hm_lt : maskOfPred7 M0 < 128 := maskOfPred7_lt_128 M0
  have hM_eq := maskOfPred7_bit_eq M0
  have hcb : (cardBool M0 == 4 || cardBool M0 == 6) = true := by
    rcases hc with h4 | h6
    · simp [h4]
    · simp [h6]
  have hdec := baseVarMask_findBaseVarByMask ⟨maskOfPred7 M0, hm_lt⟩
  dsimp only at hdec
  rw [hM_eq] at hdec
  unfold baseVarPred findBaseVar
  rw [hdec hcb]
  exact hM_eq

/-- Anchor variable `#40` (`{0, 2, 3, 4, 5, 6}`) evaluates to `16 ≠ 0` on `physNetCoeff k` for ALL `k : Nat`. -/
theorem evalPhys_physNetCoeff_anchor40 (k : Nat) :
    evalPhys (physNetCoeff k) (evenParityInt (liftBasePred k (baseVarPred ⟨40, Nat.le_of_ble_eq_true rfl⟩))) = 16 := by
  have evenParityInt_tupleMask {P r : Nat} (pts : Fin r → Fin P)
      (hinj : ∀ i j : Fin r, pts i = pts j → i = j)
      (mask : Fin r → Bool) (X : Fin P → Bool) :
      evenParityInt (tupleMask pts mask) X = slotEvenParityInt mask (fun i => X (pts i)) := by
    unfold evenParityInt evenParityNat slotEvenParityInt slotEvenParityNat
    rw [cardBool_tupleMask_and pts hinj mask X]
  let pts40 : Fin 6 → Fin 7 := fun i =>
    if i.val == 0 then ⟨0, Nat.le_of_ble_eq_true rfl⟩
    else if i.val == 1 then ⟨2, Nat.le_of_ble_eq_true rfl⟩
    else if i.val == 2 then ⟨3, Nat.le_of_ble_eq_true rfl⟩
    else if i.val == 3 then ⟨4, Nat.le_of_ble_eq_true rfl⟩
    else if i.val == 4 then ⟨5, Nat.le_of_ble_eq_true rfl⟩
    else ⟨6, Nat.le_of_ble_eq_true rfl⟩
  have hinc40 : ∀ i j : Fin 6, i.val < j.val → (pts40 i).val < (pts40 j).val := by decide
  have hpred40 : baseVarPred ⟨40, Nat.le_of_ble_eq_true rfl⟩ = tupleMask pts40 (fun _ => true) := by
    funext q; revert q; decide
  let ptsK : Fin 6 → Fin (6 + k + 1) := fun i => liftBaseParty k (pts40 i)
  have hincK : ∀ i j : Fin 6, i.val < j.val → (ptsK i).val < (ptsK j).val :=
    fun i j hij => liftBaseParty_strictMono k (hinc40 i j hij)
  have hmaskK : liftBasePred k (baseVarPred ⟨40, Nat.le_of_ble_eq_true rfl⟩) = tupleMask ptsK (fun _ => true) := by
    rw [hpred40]; exact (tupleMask_liftBaseParty_eq_liftBasePred k pts40 (fun _ => true)).symm
  rw [hmaskK]
  have hep_eq : evenParityInt (tupleMask ptsK (fun _ => true)) =
      fun X => Int.ofNat (slotEvenParityNat (fun _ => true) (fun i => X (ptsK i))) := by
    funext X
    exact evenParityInt_tupleMask ptsK (inj_of_strictMono hincK) (fun _ => true) X
  rw [hep_eq, evalPhys_physNetCoeff_eq_closedFormDiff k]
  rw [closedFormDiff_eq_evalPartyRoleFunctional k 6 ptsK hincK (slotEvenParityNat (fun _ => true))]
  have hrole_eq : (fun i => partyRole k (ptsK i)) = (fun i => partyRole 0 (pts40 i)) :=
    funext (fun i => partyRole_liftBaseParty k (pts40 i))
  rw [hrole_eq]
  decide

private def bit7 (m : Nat) (q : Fin 7) : Bool :=
  let b6 := Nat.ble 64 m; let m := if b6 then m - 64 else m
  let b5 := Nat.ble 32 m; let m := if b5 then m - 32 else m
  let b4 := Nat.ble 16 m; let m := if b4 then m - 16 else m
  let b3 := Nat.ble 8 m;  let m := if b3 then m - 8 else m
  let b2 := Nat.ble 4 m;  let m := if b2 then m - 4 else m
  let b1 := Nat.ble 2 m;  let m := if b1 then m - 2 else m
  let b0 := Nat.ble 1 m
  match q.val with
  | 0 => b0 | 1 => b1 | 2 => b2 | 3 => b3 | 4 => b4 | 5 => b5 | _ => b6

/-- The 41 base saturating star/flower specs (`0..14` `K_4`, `15..29` `Flower_5`, `30..40` `BaseFlower6`),
    encoded as `(heavyPartyInFin7, 7-bit support mask)`. -/
def baseEqSpec (r : Fin 41) : Nat × Nat :=
  (if Nat.ble r.val 20 then
    (if Nat.ble r.val 10 then
      (if Nat.ble r.val 5 then
        (if Nat.ble r.val 2 then
          (if Nat.ble r.val 1 then
            (if Nat.ble r.val 0 then
              (0, 39)
            else
              (0, 71))
          else
            (0, 27))
        else
          (if Nat.ble r.val 4 then
            (if Nat.ble r.val 3 then
              (0, 43)
            else
              (0, 83))
          else
            (0, 99)))
      else
        (if Nat.ble r.val 8 then
          (if Nat.ble r.val 7 then
            (if Nat.ble r.val 6 then
              (0, 29)
            else
              (0, 101))
          else
            (0, 57))
        else
          (if Nat.ble r.val 9 then
            (0, 113)
          else
            (1, 78))))
    else
      (if Nat.ble r.val 15 then
        (if Nat.ble r.val 13 then
          (if Nat.ble r.val 12 then
            (if Nat.ble r.val 11 then
              (1, 86)
            else
              (1, 102))
          else
            (2, 92))
        else
          (if Nat.ble r.val 14 then
            (2, 116)
          else
            (4, 31)))
      else
        (if Nat.ble r.val 18 then
          (if Nat.ble r.val 17 then
            (if Nat.ble r.val 16 then
              (5, 47)
            else
              (6, 79))
          else
            (1, 87))
        else
          (if Nat.ble r.val 19 then
            (0, 59)
          else
            (4, 91)))))
  else
    (if Nat.ble r.val 30 then
      (if Nat.ble r.val 25 then
        (if Nat.ble r.val 23 then
          (if Nat.ble r.val 22 then
            (if Nat.ble r.val 21 then
              (5, 107)
            else
              (0, 115))
          else
            (3, 61))
        else
          (if Nat.ble r.val 24 then
            (3, 93)
          else
            (5, 117)))
      else
        (if Nat.ble r.val 28 then
          (if Nat.ble r.val 27 then
            (if Nat.ble r.val 26 then
              (0, 121)
            else
              (6, 110))
          else
            (2, 118))
        else
          (if Nat.ble r.val 29 then
            (2, 124)
          else
            (0, 63))))
    else
      (if Nat.ble r.val 35 then
        (if Nat.ble r.val 33 then
          (if Nat.ble r.val 32 then
            (if Nat.ble r.val 31 then
              (3, 63)
            else
              (4, 63))
          else
            (4, 95))
        else
          (if Nat.ble r.val 34 then
            (5, 111)
          else
            (6, 119)))
      else
        (if Nat.ble r.val 38 then
          (if Nat.ble r.val 37 then
            (if Nat.ble r.val 36 then
              (0, 123)
            else
              (0, 125))
          else
            (3, 125))
        else
          (if Nat.ble r.val 39 then
            (4, 125)
          else
            (2, 126))))))

/-! ### Sparse elimination for the 41 base equations -/

def evalSparse42 (v : Fin 42 → Int) : List (Fin 42 × Int) → Int
  | [] => 0
  | (j, c) :: tl => c * v j + evalSparse42 v tl

def insertSparse42 (j1 : Fin 42) (c1 : Int) : List (Fin 42 × Int) → List (Fin 42 × Int)
  | [] => if c1 == 0 then [] else [(j1, c1)]
  | (j2, c2) :: ys =>
      if j1.val < j2.val then
        if c1 == 0 then (j2, c2) :: ys else (j1, c1) :: (j2, c2) :: ys
      else if j2.val < j1.val then
        (j2, c2) :: insertSparse42 j1 c1 ys
      else
        let s := c1 + c2
        if s == 0 then ys else (j1, s) :: ys

def mergeSparse42 (xs ys : List (Fin 42 × Int)) : List (Fin 42 × Int) :=
  xs.foldr (fun e acc => insertSparse42 e.1 e.2 acc) ys

theorem evalSparse42_insert (v : Fin 42 → Int) (j1 : Fin 42) (c1 : Int) (ys : List (Fin 42 × Int)) :
    evalSparse42 v (insertSparse42 j1 c1 ys) = c1 * v j1 + evalSparse42 v ys := by
  induction ys with
  | nil =>
    unfold insertSparse42
    by_cases hc0 : (c1 == 0) = true
    · simp [evalSparse42, eq_of_beq hc0]
    · simp [Bool.eq_false_iff.mpr hc0, evalSparse42]
  | cons hd tl ih =>
    rcases hd with ⟨j2, c2⟩
    unfold insertSparse42
    by_cases h12 : j1.val < j2.val
    · simp only [h12, ↓reduceIte]
      by_cases hc0 : (c1 == 0) = true
      · simp [evalSparse42, eq_of_beq hc0]
      · simp [Bool.eq_false_iff.mpr hc0, evalSparse42]
    · simp only [h12, ↓reduceIte]
      by_cases h21 : j2.val < j1.val
      · simp only [h21, ↓reduceIte, evalSparse42, ih]
        omega
      · have hj : j1 = j2 := Fin.ext (by omega)
        subst hj
        simp only [Nat.lt_irrefl, ↓reduceIte]
        by_cases hs0 : (c1 + c2 == 0) = true
        · have hc : c1 + c2 = 0 := eq_of_beq hs0
          simp only [hs0, ↓reduceIte, evalSparse42]
          have hmul0 : c1 * v j1 + c2 * v j1 = 0 := by rw [← Int.add_mul, hc, Int.zero_mul]
          omega
        · simp only [Bool.eq_false_iff.mpr hs0, Bool.false_eq_true, ↓reduceIte,
                     evalSparse42, Int.add_mul]
          omega

theorem evalSparse42_merge (v : Fin 42 → Int) (xs ys : List (Fin 42 × Int)) :
    evalSparse42 v (mergeSparse42 xs ys) = evalSparse42 v xs + evalSparse42 v ys := by
  induction xs with
  | nil => simp [mergeSparse42, evalSparse42]
  | cons hd tl ih =>
    rcases hd with ⟨j1, c1⟩
    simp only [mergeSparse42, List.foldr, evalSparse42_insert, evalSparse42]
    change c1 * v j1 + evalSparse42 v (mergeSparse42 tl ys) =
           (c1 * v j1 + evalSparse42 v tl) + evalSparse42 v ys
    rw [ih]; omega

def scaleSparse42 (m : Int) (xs : List (Fin 42 × Int)) : List (Fin 42 × Int) :=
  if m == 0 then [] else xs.map (fun e => (e.1, m * e.2))

/-- Sorted sparse 42-variable row of base equation `r : Fin 41`. -/
def baseEqRow (r : Fin 41) : List (Fin 42 × Int) :=
  (if Nat.ble r.val 20 then
    (if Nat.ble r.val 10 then
      (if Nat.ble r.val 5 then
        (if Nat.ble r.val 2 then
          (if Nat.ble r.val 1 then
            (if Nat.ble r.val 0 then
              [(finOfNat42 2, 1)]
            else
              [(finOfNat42 3, 1)])
          else
            [(finOfNat42 4, 1)])
        else
          (if Nat.ble r.val 4 then
            (if Nat.ble r.val 3 then
              [(finOfNat42 5, 1)]
            else
              [(finOfNat42 8, 1)])
          else
            [(finOfNat42 9, 1)]))
      else
        (if Nat.ble r.val 8 then
          (if Nat.ble r.val 7 then
            (if Nat.ble r.val 6 then
              [(finOfNat42 10, 1)]
            else
              [(finOfNat42 15, 1)])
          else
            [(finOfNat42 16, 1)])
        else
          (if Nat.ble r.val 9 then
            [(finOfNat42 19, 1)]
          else
            [(finOfNat42 22, 1)])))
    else
      (if Nat.ble r.val 15 then
        (if Nat.ble r.val 13 then
          (if Nat.ble r.val 12 then
            (if Nat.ble r.val 11 then
              [(finOfNat42 24, 1)]
            else
              [(finOfNat42 25, 1)])
          else
            [(finOfNat42 31, 1)])
        else
          (if Nat.ble r.val 14 then
            [(finOfNat42 33, 1)]
          else
            [(finOfNat42 0, -1), (finOfNat42 1, 1), (finOfNat42 4, 1), (finOfNat42 10, 1), (finOfNat42 20, 1)]))
      else
        (if Nat.ble r.val 18 then
          (if Nat.ble r.val 17 then
            (if Nat.ble r.val 16 then
              [(finOfNat42 0, -1), (finOfNat42 2, 1), (finOfNat42 5, 1), (finOfNat42 11, 1), (finOfNat42 21, 1)]
            else
              [(finOfNat42 0, -1), (finOfNat42 3, 1), (finOfNat42 6, 1), (finOfNat42 12, 1), (finOfNat42 22, 1)])
          else
            [(finOfNat42 1, 1), (finOfNat42 3, 1), (finOfNat42 8, 1), (finOfNat42 14, -1), (finOfNat42 24, 1)])
        else
          (if Nat.ble r.val 19 then
            [(finOfNat42 4, 1), (finOfNat42 5, 1), (finOfNat42 7, 1), (finOfNat42 16, 1), (finOfNat42 26, -1)]
          else
            [(finOfNat42 4, 1), (finOfNat42 6, -1), (finOfNat42 8, 1), (finOfNat42 17, 1), (finOfNat42 27, 1)]))))
  else
    (if Nat.ble r.val 30 then
      (if Nat.ble r.val 25 then
        (if Nat.ble r.val 23 then
          (if Nat.ble r.val 22 then
            (if Nat.ble r.val 21 then
              [(finOfNat42 5, 1), (finOfNat42 6, -1), (finOfNat42 9, 1), (finOfNat42 18, 1), (finOfNat42 28, 1)]
            else
              [(finOfNat42 7, 1), (finOfNat42 8, 1), (finOfNat42 9, 1), (finOfNat42 19, 1), (finOfNat42 29, -1)])
          else
            [(finOfNat42 10, 1), (finOfNat42 11, 1), (finOfNat42 13, -1), (finOfNat42 16, 1), (finOfNat42 30, 1)])
        else
          (if Nat.ble r.val 24 then
            [(finOfNat42 10, 1), (finOfNat42 12, 1), (finOfNat42 14, -1), (finOfNat42 17, 1), (finOfNat42 31, 1)]
          else
            [(finOfNat42 13, 1), (finOfNat42 14, -1), (finOfNat42 15, 1), (finOfNat42 19, 1), (finOfNat42 33, 1)]))
      else
        (if Nat.ble r.val 28 then
          (if Nat.ble r.val 27 then
            (if Nat.ble r.val 26 then
              [(finOfNat42 16, 1), (finOfNat42 17, 1), (finOfNat42 18, 1), (finOfNat42 19, 1), (finOfNat42 34, -1)]
            else
              [(finOfNat42 21, -1), (finOfNat42 22, 1), (finOfNat42 25, 1), (finOfNat42 28, 1), (finOfNat42 32, 1)])
          else
            [(finOfNat42 23, 1), (finOfNat42 24, 1), (finOfNat42 25, 1), (finOfNat42 29, -1), (finOfNat42 33, 1)])
        else
          (if Nat.ble r.val 29 then
            [(finOfNat42 30, 1), (finOfNat42 31, 1), (finOfNat42 32, 1), (finOfNat42 33, 1), (finOfNat42 34, -1)]
          else
            [(finOfNat42 0, 1), (finOfNat42 1, 1), (finOfNat42 2, 1), (finOfNat42 4, 1), (finOfNat42 5, 1), (finOfNat42 7, 1), (finOfNat42 10, 1), (finOfNat42 11, 1), (finOfNat42 13, 1), (finOfNat42 16, 1), (finOfNat42 20, -1), (finOfNat42 21, -1), (finOfNat42 23, -1), (finOfNat42 26, -1), (finOfNat42 30, -1), (finOfNat42 35, 1)])))
    else
      (if Nat.ble r.val 35 then
        (if Nat.ble r.val 33 then
          (if Nat.ble r.val 32 then
            (if Nat.ble r.val 31 then
              [(finOfNat42 0, 1), (finOfNat42 1, -1), (finOfNat42 2, -1), (finOfNat42 4, 1), (finOfNat42 5, 1), (finOfNat42 7, -1), (finOfNat42 10, 1), (finOfNat42 11, 1), (finOfNat42 13, -1), (finOfNat42 16, 1), (finOfNat42 20, 1), (finOfNat42 21, 1), (finOfNat42 23, -1), (finOfNat42 26, 1), (finOfNat42 30, 1), (finOfNat42 35, 1)]
            else
              [(finOfNat42 0, -1), (finOfNat42 1, 1), (finOfNat42 2, -1), (finOfNat42 4, 1), (finOfNat42 5, -1), (finOfNat42 7, 1), (finOfNat42 10, 1), (finOfNat42 11, -1), (finOfNat42 13, 1), (finOfNat42 16, 1), (finOfNat42 20, 1), (finOfNat42 21, -1), (finOfNat42 23, 1), (finOfNat42 26, 1), (finOfNat42 30, 1), (finOfNat42 35, 1)])
          else
            [(finOfNat42 0, -1), (finOfNat42 1, 1), (finOfNat42 3, -1), (finOfNat42 4, 1), (finOfNat42 6, -1), (finOfNat42 8, 1), (finOfNat42 10, 1), (finOfNat42 12, -1), (finOfNat42 14, 1), (finOfNat42 17, 1), (finOfNat42 20, 1), (finOfNat42 22, -1), (finOfNat42 24, 1), (finOfNat42 27, 1), (finOfNat42 31, 1), (finOfNat42 36, 1)])
        else
          (if Nat.ble r.val 34 then
            [(finOfNat42 0, -1), (finOfNat42 2, 1), (finOfNat42 3, -1), (finOfNat42 5, 1), (finOfNat42 6, -1), (finOfNat42 9, 1), (finOfNat42 11, 1), (finOfNat42 12, -1), (finOfNat42 15, 1), (finOfNat42 18, 1), (finOfNat42 21, 1), (finOfNat42 22, -1), (finOfNat42 25, 1), (finOfNat42 28, 1), (finOfNat42 32, 1), (finOfNat42 37, 1)]
          else
            [(finOfNat42 1, -1), (finOfNat42 2, -1), (finOfNat42 3, 1), (finOfNat42 7, -1), (finOfNat42 8, 1), (finOfNat42 9, 1), (finOfNat42 13, -1), (finOfNat42 14, 1), (finOfNat42 15, 1), (finOfNat42 19, 1), (finOfNat42 23, -1), (finOfNat42 24, 1), (finOfNat42 25, 1), (finOfNat42 29, 1), (finOfNat42 33, 1), (finOfNat42 38, 1)]))
      else
        (if Nat.ble r.val 38 then
          (if Nat.ble r.val 37 then
            (if Nat.ble r.val 36 then
              [(finOfNat42 4, 1), (finOfNat42 5, 1), (finOfNat42 6, 1), (finOfNat42 7, 1), (finOfNat42 8, 1), (finOfNat42 9, 1), (finOfNat42 16, 1), (finOfNat42 17, 1), (finOfNat42 18, 1), (finOfNat42 19, 1), (finOfNat42 26, -1), (finOfNat42 27, -1), (finOfNat42 28, -1), (finOfNat42 29, -1), (finOfNat42 34, -1), (finOfNat42 39, 1)]
            else
              [(finOfNat42 10, 1), (finOfNat42 11, 1), (finOfNat42 12, 1), (finOfNat42 13, 1), (finOfNat42 14, 1), (finOfNat42 15, 1), (finOfNat42 16, 1), (finOfNat42 17, 1), (finOfNat42 18, 1), (finOfNat42 19, 1), (finOfNat42 30, -1), (finOfNat42 31, -1), (finOfNat42 32, -1), (finOfNat42 33, -1), (finOfNat42 34, -1), (finOfNat42 40, 1)])
          else
            [(finOfNat42 10, 1), (finOfNat42 11, 1), (finOfNat42 12, 1), (finOfNat42 13, -1), (finOfNat42 14, -1), (finOfNat42 15, -1), (finOfNat42 16, 1), (finOfNat42 17, 1), (finOfNat42 18, 1), (finOfNat42 19, -1), (finOfNat42 30, 1), (finOfNat42 31, 1), (finOfNat42 32, 1), (finOfNat42 33, -1), (finOfNat42 34, 1), (finOfNat42 40, 1)])
        else
          (if Nat.ble r.val 39 then
            [(finOfNat42 10, 1), (finOfNat42 11, -1), (finOfNat42 12, -1), (finOfNat42 13, 1), (finOfNat42 14, 1), (finOfNat42 15, -1), (finOfNat42 16, 1), (finOfNat42 17, 1), (finOfNat42 18, -1), (finOfNat42 19, 1), (finOfNat42 30, 1), (finOfNat42 31, 1), (finOfNat42 32, -1), (finOfNat42 33, 1), (finOfNat42 34, 1), (finOfNat42 40, 1)]
          else
            [(finOfNat42 20, 1), (finOfNat42 21, 1), (finOfNat42 22, 1), (finOfNat42 23, 1), (finOfNat42 24, 1), (finOfNat42 25, 1), (finOfNat42 26, -1), (finOfNat42 27, -1), (finOfNat42 28, -1), (finOfNat42 29, -1), (finOfNat42 30, 1), (finOfNat42 31, 1), (finOfNat42 32, 1), (finOfNat42 33, 1), (finOfNat42 34, -1), (finOfNat42 41, 1)])))))

def baseAnchorFW : Fin 42 → Int
  | ⟨0, _⟩ => -12 | ⟨1, _⟩ => -8 | ⟨2, _⟩ => 0 | ⟨3, _⟩ => 0 | ⟨4, _⟩ => 0 | ⟨5, _⟩ => 0
  | ⟨6, _⟩ => -8 | ⟨7, _⟩ => -4 | ⟨8, _⟩ => 0 | ⟨9, _⟩ => 0 | ⟨10, _⟩ => 0 | ⟨11, _⟩ => -4
  | ⟨12, _⟩ => -4 | ⟨13, _⟩ => -8 | ⟨14, _⟩ => -8 | ⟨15, _⟩ => 0 | ⟨16, _⟩ => 0 | ⟨17, _⟩ => -4
  | ⟨18, _⟩ => -4 | ⟨19, _⟩ => 0 | ⟨20, _⟩ => -4 | ⟨21, _⟩ => -8 | ⟨22, _⟩ => 0 | ⟨23, _⟩ => -4
  | ⟨24, _⟩ => 0 | ⟨25, _⟩ => 0 | ⟨26, _⟩ => -4 | ⟨27, _⟩ => -4 | ⟨28, _⟩ => -4 | ⟨29, _⟩ => -4
  | ⟨30, _⟩ => -4 | ⟨31, _⟩ => 0 | ⟨32, _⟩ => -4 | ⟨33, _⟩ => 0 | ⟨34, _⟩ => -8
  | ⟨35, _⟩ => 12 | ⟨36, _⟩ => 4 | ⟨37, _⟩ => 0 | ⟨38, _⟩ => -12 | ⟨39, _⟩ => -4
  | ⟨40, _⟩ => 16 | _ => 0

def baseMultRow (j : Fin 42) : List (Fin 41 × Int) :=
  (if Nat.ble j.val 20 then
    (if Nat.ble j.val 10 then
      (if Nat.ble j.val 5 then
        (if Nat.ble j.val 2 then
          (if Nat.ble j.val 1 then
            (if Nat.ble j.val 0 then
              [(finOfNat41 0, 12), (finOfNat41 1, -12), (finOfNat41 4, -16), (finOfNat41 5, 4), (finOfNat41 6, 8), (finOfNat41 8, -8), (finOfNat41 9, 4), (finOfNat41 11, -16), (finOfNat41 12, -4), (finOfNat41 13, 8), (finOfNat41 14, 12), (finOfNat41 15, -8), (finOfNat41 16, -4), (finOfNat41 17, -4), (finOfNat41 18, 16), (finOfNat41 19, 8), (finOfNat41 21, -4), (finOfNat41 23, -6), (finOfNat41 24, -6), (finOfNat41 25, -4), (finOfNat41 26, -6), (finOfNat41 27, 4), (finOfNat41 29, 2), (finOfNat41 30, -4), (finOfNat41 31, 4), (finOfNat41 37, 8), (finOfNat41 38, 3), (finOfNat41 39, 1)]
            else
              [(finOfNat41 1, -16), (finOfNat41 4, -16), (finOfNat41 7, 8), (finOfNat41 9, 8), (finOfNat41 11, -16), (finOfNat41 14, 8), (finOfNat41 18, 16), (finOfNat41 23, -4), (finOfNat41 24, -4), (finOfNat41 25, -8), (finOfNat41 26, -4), (finOfNat41 29, 4), (finOfNat41 37, 4), (finOfNat41 38, 2), (finOfNat41 39, 2)])
          else
            [(finOfNat41 0, 16)])
        else
          (if Nat.ble j.val 4 then
            (if Nat.ble j.val 3 then
              [(finOfNat41 1, 16)]
            else
              [(finOfNat41 2, 16)])
          else
            [(finOfNat41 3, 16)]))
      else
        (if Nat.ble j.val 8 then
          (if Nat.ble j.val 7 then
            (if Nat.ble j.val 6 then
              [(finOfNat41 0, 8), (finOfNat41 1, -24), (finOfNat41 4, -16), (finOfNat41 5, 8), (finOfNat41 6, 16), (finOfNat41 8, -16), (finOfNat41 9, -8), (finOfNat41 10, -16), (finOfNat41 11, -16), (finOfNat41 12, -8), (finOfNat41 13, 16), (finOfNat41 14, 8), (finOfNat41 15, -8), (finOfNat41 17, 8), (finOfNat41 18, 16), (finOfNat41 19, 8), (finOfNat41 21, -8), (finOfNat41 23, -4), (finOfNat41 24, -12), (finOfNat41 26, 4), (finOfNat41 27, 8), (finOfNat41 29, -4), (finOfNat41 30, -4), (finOfNat41 31, 4), (finOfNat41 37, 4), (finOfNat41 38, 2), (finOfNat41 39, 2)]
            else
              [(finOfNat41 0, 4), (finOfNat41 1, -4), (finOfNat41 4, -16), (finOfNat41 5, -4), (finOfNat41 6, 8), (finOfNat41 8, -8), (finOfNat41 9, -4), (finOfNat41 12, 4), (finOfNat41 13, 8), (finOfNat41 14, 20), (finOfNat41 15, -8), (finOfNat41 16, 4), (finOfNat41 17, -4), (finOfNat41 18, 8), (finOfNat41 19, 8), (finOfNat41 21, -4), (finOfNat41 22, 8), (finOfNat41 23, -2), (finOfNat41 24, -2), (finOfNat41 25, -4), (finOfNat41 26, -2), (finOfNat41 27, 4), (finOfNat41 28, -8), (finOfNat41 29, -2), (finOfNat41 30, -4), (finOfNat41 32, 4), (finOfNat41 37, 4), (finOfNat41 38, 1), (finOfNat41 39, -1)])
          else
            [(finOfNat41 4, 16)])
        else
          (if Nat.ble j.val 9 then
            [(finOfNat41 5, 16)]
          else
            [(finOfNat41 6, 16)])))
    else
      (if Nat.ble j.val 15 then
        (if Nat.ble j.val 13 then
          (if Nat.ble j.val 12 then
            (if Nat.ble j.val 11 then
              [(finOfNat41 0, -4), (finOfNat41 1, 4), (finOfNat41 5, 4), (finOfNat41 6, -8), (finOfNat41 7, -8), (finOfNat41 8, -8), (finOfNat41 9, -4), (finOfNat41 12, -4), (finOfNat41 13, 8), (finOfNat41 14, 4), (finOfNat41 16, 4), (finOfNat41 17, -4), (finOfNat41 21, -4), (finOfNat41 23, 6), (finOfNat41 24, -2), (finOfNat41 25, 4), (finOfNat41 26, -2), (finOfNat41 27, 4), (finOfNat41 29, -2), (finOfNat41 37, 4), (finOfNat41 38, 1), (finOfNat41 39, -1)]
            else
              [(finOfNat41 0, 4), (finOfNat41 1, -4), (finOfNat41 5, -4), (finOfNat41 6, -8), (finOfNat41 8, 8), (finOfNat41 9, 12), (finOfNat41 12, 4), (finOfNat41 13, -8), (finOfNat41 14, 4), (finOfNat41 16, -4), (finOfNat41 17, 4), (finOfNat41 21, 4), (finOfNat41 23, -2), (finOfNat41 24, 6), (finOfNat41 25, -4), (finOfNat41 26, -10), (finOfNat41 27, -4), (finOfNat41 29, 6), (finOfNat41 37, 4), (finOfNat41 38, 1), (finOfNat41 39, -1)])
          else
            [(finOfNat41 7, -8), (finOfNat41 9, -8), (finOfNat41 14, -8), (finOfNat41 23, -4), (finOfNat41 24, -4), (finOfNat41 25, 8), (finOfNat41 26, -4), (finOfNat41 29, 4), (finOfNat41 37, 4), (finOfNat41 38, 2), (finOfNat41 39, 2)])
        else
          (if Nat.ble j.val 14 then
            [(finOfNat41 7, 8), (finOfNat41 9, 8), (finOfNat41 14, 8), (finOfNat41 23, -4), (finOfNat41 24, -4), (finOfNat41 25, -8), (finOfNat41 26, -4), (finOfNat41 29, 4), (finOfNat41 37, 4), (finOfNat41 38, 2), (finOfNat41 39, 2)]
          else
            [(finOfNat41 7, 16)]))
      else
        (if Nat.ble j.val 18 then
          (if Nat.ble j.val 17 then
            (if Nat.ble j.val 16 then
              [(finOfNat41 8, 16)]
            else
              [(finOfNat41 0, -4), (finOfNat41 1, 4), (finOfNat41 5, 4), (finOfNat41 6, -8), (finOfNat41 7, 8), (finOfNat41 8, -8), (finOfNat41 9, -4), (finOfNat41 12, -4), (finOfNat41 13, -8), (finOfNat41 14, 4), (finOfNat41 16, 4), (finOfNat41 17, -4), (finOfNat41 21, -4), (finOfNat41 23, -2), (finOfNat41 24, 6), (finOfNat41 25, -4), (finOfNat41 26, 6), (finOfNat41 27, 4), (finOfNat41 29, -2), (finOfNat41 38, 1), (finOfNat41 39, 3)])
          else
            [(finOfNat41 0, 4), (finOfNat41 1, -4), (finOfNat41 5, -4), (finOfNat41 6, 8), (finOfNat41 8, -8), (finOfNat41 9, -4), (finOfNat41 12, 4), (finOfNat41 13, 8), (finOfNat41 14, 4), (finOfNat41 16, -4), (finOfNat41 17, 4), (finOfNat41 21, 4), (finOfNat41 23, -2), (finOfNat41 24, -10), (finOfNat41 25, 4), (finOfNat41 26, 6), (finOfNat41 27, -4), (finOfNat41 29, -2), (finOfNat41 38, 5), (finOfNat41 39, -1)])
        else
          (if Nat.ble j.val 19 then
            [(finOfNat41 9, 16)]
          else
            [(finOfNat41 0, 12), (finOfNat41 1, 4), (finOfNat41 2, -16), (finOfNat41 5, 4), (finOfNat41 6, -8), (finOfNat41 7, -8), (finOfNat41 8, -8), (finOfNat41 9, -4), (finOfNat41 12, -4), (finOfNat41 13, 8), (finOfNat41 14, 4), (finOfNat41 15, 8), (finOfNat41 16, -4), (finOfNat41 17, -4), (finOfNat41 19, 8), (finOfNat41 21, -4), (finOfNat41 23, -2), (finOfNat41 24, -2), (finOfNat41 25, 4), (finOfNat41 26, -2), (finOfNat41 27, 4), (finOfNat41 29, -2), (finOfNat41 30, -4), (finOfNat41 31, 4), (finOfNat41 37, 4), (finOfNat41 38, 1), (finOfNat41 39, -1)]))))
  else
    (if Nat.ble j.val 31 then
      (if Nat.ble j.val 26 then
        (if Nat.ble j.val 23 then
          (if Nat.ble j.val 22 then
            (if Nat.ble j.val 21 then
              [(finOfNat41 1, -16), (finOfNat41 3, -16), (finOfNat41 4, -16), (finOfNat41 6, 16), (finOfNat41 7, 8), (finOfNat41 9, 8), (finOfNat41 11, -16), (finOfNat41 14, 8), (finOfNat41 15, -8), (finOfNat41 16, 8), (finOfNat41 18, 16), (finOfNat41 19, 8), (finOfNat41 23, -12), (finOfNat41 24, -4), (finOfNat41 25, -8), (finOfNat41 26, -4), (finOfNat41 29, 4), (finOfNat41 30, -4), (finOfNat41 31, 4), (finOfNat41 37, 4), (finOfNat41 38, 2), (finOfNat41 39, 2)]
            else
              [(finOfNat41 10, 16)])
          else
            [(finOfNat41 0, 4), (finOfNat41 1, -4), (finOfNat41 5, 12), (finOfNat41 6, 8), (finOfNat41 8, -8), (finOfNat41 9, 12), (finOfNat41 11, -16), (finOfNat41 12, -12), (finOfNat41 13, 8), (finOfNat41 14, 4), (finOfNat41 15, -8), (finOfNat41 16, 4), (finOfNat41 17, -4), (finOfNat41 18, 8), (finOfNat41 19, 8), (finOfNat41 21, -4), (finOfNat41 22, -8), (finOfNat41 23, -2), (finOfNat41 24, -2), (finOfNat41 25, -4), (finOfNat41 26, -2), (finOfNat41 27, 4), (finOfNat41 28, 8), (finOfNat41 29, -2), (finOfNat41 30, -4), (finOfNat41 32, 4), (finOfNat41 37, 4), (finOfNat41 38, 1), (finOfNat41 39, -1)])
        else
          (if Nat.ble j.val 25 then
            (if Nat.ble j.val 24 then
              [(finOfNat41 11, 16)]
            else
              [(finOfNat41 12, 16)])
          else
            [(finOfNat41 0, 4), (finOfNat41 1, -4), (finOfNat41 2, 16), (finOfNat41 3, 16), (finOfNat41 4, -16), (finOfNat41 5, -4), (finOfNat41 6, 8), (finOfNat41 8, 8), (finOfNat41 9, -4), (finOfNat41 12, 4), (finOfNat41 13, 8), (finOfNat41 14, 20), (finOfNat41 15, -8), (finOfNat41 16, 4), (finOfNat41 17, -4), (finOfNat41 18, 8), (finOfNat41 19, -8), (finOfNat41 21, -4), (finOfNat41 22, 8), (finOfNat41 23, -2), (finOfNat41 24, -2), (finOfNat41 25, -4), (finOfNat41 26, -2), (finOfNat41 27, 4), (finOfNat41 28, -8), (finOfNat41 29, -2), (finOfNat41 30, -4), (finOfNat41 32, 4), (finOfNat41 37, 4), (finOfNat41 38, 1), (finOfNat41 39, -1)]))
      else
        (if Nat.ble j.val 29 then
          (if Nat.ble j.val 28 then
            (if Nat.ble j.val 27 then
              [(finOfNat41 0, 12), (finOfNat41 1, -28), (finOfNat41 2, -16), (finOfNat41 4, -32), (finOfNat41 5, 4), (finOfNat41 6, 24), (finOfNat41 7, -8), (finOfNat41 8, -8), (finOfNat41 9, -4), (finOfNat41 10, -16), (finOfNat41 11, -16), (finOfNat41 12, -4), (finOfNat41 13, 24), (finOfNat41 14, 4), (finOfNat41 15, -8), (finOfNat41 16, -4), (finOfNat41 17, 12), (finOfNat41 18, 16), (finOfNat41 19, 8), (finOfNat41 20, 16), (finOfNat41 21, -4), (finOfNat41 23, -2), (finOfNat41 24, -18), (finOfNat41 25, 4), (finOfNat41 26, -2), (finOfNat41 27, 4), (finOfNat41 29, -2), (finOfNat41 30, -4), (finOfNat41 31, 4), (finOfNat41 37, 4), (finOfNat41 38, 1), (finOfNat41 39, -1)]
            else
              [(finOfNat41 0, 4), (finOfNat41 1, -20), (finOfNat41 3, -16), (finOfNat41 4, -16), (finOfNat41 5, -4), (finOfNat41 6, 8), (finOfNat41 8, -8), (finOfNat41 9, -4), (finOfNat41 10, -16), (finOfNat41 11, -16), (finOfNat41 12, -12), (finOfNat41 13, 8), (finOfNat41 14, 4), (finOfNat41 15, -8), (finOfNat41 16, 4), (finOfNat41 17, 4), (finOfNat41 18, 16), (finOfNat41 19, 8), (finOfNat41 21, 4), (finOfNat41 23, -2), (finOfNat41 24, -2), (finOfNat41 25, -4), (finOfNat41 26, -2), (finOfNat41 27, 12), (finOfNat41 29, -2), (finOfNat41 30, -4), (finOfNat41 31, 4), (finOfNat41 37, 4), (finOfNat41 38, -3), (finOfNat41 39, 3)])
          else
            [(finOfNat41 0, 4), (finOfNat41 1, -4), (finOfNat41 5, 12), (finOfNat41 6, 8), (finOfNat41 8, -8), (finOfNat41 9, 12), (finOfNat41 12, 4), (finOfNat41 13, 8), (finOfNat41 14, 20), (finOfNat41 15, -8), (finOfNat41 16, 4), (finOfNat41 17, -4), (finOfNat41 18, 8), (finOfNat41 19, 8), (finOfNat41 21, -4), (finOfNat41 22, -8), (finOfNat41 23, -2), (finOfNat41 24, -2), (finOfNat41 25, -4), (finOfNat41 26, -2), (finOfNat41 27, 4), (finOfNat41 28, -8), (finOfNat41 29, -2), (finOfNat41 30, -4), (finOfNat41 32, 4), (finOfNat41 37, 4), (finOfNat41 38, 1), (finOfNat41 39, -1)])
        else
          (if Nat.ble j.val 30 then
            [(finOfNat41 0, 4), (finOfNat41 1, -4), (finOfNat41 5, -4), (finOfNat41 6, -8), (finOfNat41 8, -8), (finOfNat41 9, -4), (finOfNat41 12, 4), (finOfNat41 13, -8), (finOfNat41 14, -12), (finOfNat41 16, -4), (finOfNat41 17, 4), (finOfNat41 21, 4), (finOfNat41 23, 6), (finOfNat41 24, -2), (finOfNat41 25, 4), (finOfNat41 26, -2), (finOfNat41 27, -4), (finOfNat41 29, 6), (finOfNat41 38, 1), (finOfNat41 39, 3)]
          else
            [(finOfNat41 13, 16)])))
    else
      (if Nat.ble j.val 36 then
        (if Nat.ble j.val 34 then
          (if Nat.ble j.val 33 then
            (if Nat.ble j.val 32 then
              [(finOfNat41 0, -4), (finOfNat41 1, 4), (finOfNat41 5, 4), (finOfNat41 6, 8), (finOfNat41 7, 8), (finOfNat41 8, 8), (finOfNat41 9, 12), (finOfNat41 12, -4), (finOfNat41 13, -8), (finOfNat41 14, 4), (finOfNat41 16, 4), (finOfNat41 17, -4), (finOfNat41 21, -4), (finOfNat41 23, -10), (finOfNat41 24, -2), (finOfNat41 25, -4), (finOfNat41 26, -2), (finOfNat41 27, 4), (finOfNat41 29, 6), (finOfNat41 38, 5), (finOfNat41 39, -1)]
            else
              [(finOfNat41 14, 16)])
          else
            [(finOfNat41 7, 8), (finOfNat41 9, 8), (finOfNat41 14, 8), (finOfNat41 23, -4), (finOfNat41 24, -4), (finOfNat41 26, -4), (finOfNat41 29, -4), (finOfNat41 38, 6), (finOfNat41 39, 2)])
        else
          (if Nat.ble j.val 35 then
            [(finOfNat41 0, -4), (finOfNat41 1, 4), (finOfNat41 2, -16), (finOfNat41 3, -16), (finOfNat41 4, 16), (finOfNat41 5, 4), (finOfNat41 6, -8), (finOfNat41 7, 8), (finOfNat41 8, -8), (finOfNat41 9, 12), (finOfNat41 12, -4), (finOfNat41 13, -8), (finOfNat41 14, -12), (finOfNat41 16, 4), (finOfNat41 17, 4), (finOfNat41 18, -8), (finOfNat41 21, 4), (finOfNat41 22, -8), (finOfNat41 23, -2), (finOfNat41 24, 6), (finOfNat41 25, -4), (finOfNat41 26, 6), (finOfNat41 27, -4), (finOfNat41 28, 8), (finOfNat41 29, -2), (finOfNat41 30, 8), (finOfNat41 31, 4), (finOfNat41 32, 4), (finOfNat41 37, -8), (finOfNat41 38, -3), (finOfNat41 39, -1)]
          else
            [(finOfNat41 0, 4), (finOfNat41 1, 12), (finOfNat41 2, 16), (finOfNat41 5, -4), (finOfNat41 6, -8), (finOfNat41 7, -8), (finOfNat41 8, 8), (finOfNat41 9, 4), (finOfNat41 10, 16), (finOfNat41 11, -16), (finOfNat41 12, 4), (finOfNat41 13, -24), (finOfNat41 14, -4), (finOfNat41 15, -16), (finOfNat41 16, -4), (finOfNat41 17, 4), (finOfNat41 20, -16), (finOfNat41 21, 4), (finOfNat41 23, 2), (finOfNat41 24, 10), (finOfNat41 25, 4), (finOfNat41 26, -6), (finOfNat41 27, -4), (finOfNat41 29, 2), (finOfNat41 33, 16), (finOfNat41 38, -1), (finOfNat41 39, -3)]))
      else
        (if Nat.ble j.val 39 then
          (if Nat.ble j.val 38 then
            (if Nat.ble j.val 37 then
              [(finOfNat41 0, 8), (finOfNat41 1, 8), (finOfNat41 3, 16), (finOfNat41 5, -8), (finOfNat41 6, -16), (finOfNat41 7, -24), (finOfNat41 10, 16), (finOfNat41 12, -8), (finOfNat41 16, -24), (finOfNat41 17, 8), (finOfNat41 21, -8), (finOfNat41 23, 8), (finOfNat41 24, 8), (finOfNat41 26, -8), (finOfNat41 27, -8), (finOfNat41 34, 16), (finOfNat41 37, 4), (finOfNat41 38, -4)]
            else
              [(finOfNat41 0, 20), (finOfNat41 1, -36), (finOfNat41 4, -48), (finOfNat41 5, -20), (finOfNat41 6, 8), (finOfNat41 7, -24), (finOfNat41 8, -8), (finOfNat41 9, -28), (finOfNat41 11, -48), (finOfNat41 12, -28), (finOfNat41 13, 8), (finOfNat41 14, -20), (finOfNat41 15, -8), (finOfNat41 16, 4), (finOfNat41 17, -4), (finOfNat41 18, 24), (finOfNat41 19, 8), (finOfNat41 21, -4), (finOfNat41 22, 8), (finOfNat41 23, -6), (finOfNat41 24, -6), (finOfNat41 25, 4), (finOfNat41 26, -6), (finOfNat41 27, 4), (finOfNat41 28, 8), (finOfNat41 29, 2), (finOfNat41 30, -4), (finOfNat41 32, 4), (finOfNat41 35, 16), (finOfNat41 37, 8), (finOfNat41 38, 3), (finOfNat41 39, 1)])
          else
            [(finOfNat41 0, 12), (finOfNat41 1, -28), (finOfNat41 2, -16), (finOfNat41 3, -16), (finOfNat41 4, -48), (finOfNat41 5, -12), (finOfNat41 6, 24), (finOfNat41 7, -8), (finOfNat41 8, 8), (finOfNat41 9, 12), (finOfNat41 10, -16), (finOfNat41 11, -16), (finOfNat41 12, -4), (finOfNat41 13, 24), (finOfNat41 14, 20), (finOfNat41 15, -16), (finOfNat41 16, 4), (finOfNat41 17, 4), (finOfNat41 18, 24), (finOfNat41 20, 16), (finOfNat41 21, 4), (finOfNat41 22, -8), (finOfNat41 23, -2), (finOfNat41 24, -10), (finOfNat41 25, -4), (finOfNat41 26, -26), (finOfNat41 27, 12), (finOfNat41 28, -8), (finOfNat41 29, -2), (finOfNat41 30, -8), (finOfNat41 31, 4), (finOfNat41 32, 4), (finOfNat41 36, 16), (finOfNat41 37, 8), (finOfNat41 38, -3), (finOfNat41 39, -1)])
        else
          (if Nat.ble j.val 40 then
            []
          else
            [(finOfNat41 0, 8), (finOfNat41 1, -40), (finOfNat41 2, 16), (finOfNat41 3, 16), (finOfNat41 4, -48), (finOfNat41 5, -8), (finOfNat41 6, 32), (finOfNat41 7, -8), (finOfNat41 9, -16), (finOfNat41 10, -48), (finOfNat41 11, -16), (finOfNat41 12, -8), (finOfNat41 13, 32), (finOfNat41 14, 32), (finOfNat41 15, -24), (finOfNat41 17, 16), (finOfNat41 18, 24), (finOfNat41 19, -8), (finOfNat41 20, 16), (finOfNat41 22, 8), (finOfNat41 23, 8), (finOfNat41 24, -16), (finOfNat41 27, 16), (finOfNat41 28, -24), (finOfNat41 29, -24), (finOfNat41 30, -4), (finOfNat41 32, 4), (finOfNat41 37, 4), (finOfNat41 38, -4), (finOfNat41 40, 16)])))))

def combineMultRow (mrow : List (Fin 41 × Int)) : List (Fin 42 × Int) :=
  mrow.foldr (fun rm acc => mergeSparse42 (scaleSparse42 rm.2 (baseEqRow rm.1)) acc) []

def targetSparseRow (j : Fin 42) : List (Fin 42 × Int) :=
  if j.val == 40 then []
  else if baseAnchorFW j == 0 then [(j, 16)]
  else mergeSparse42 [(j, 16)] [(⟨40, Nat.le_of_ble_eq_true rfl⟩, -(baseAnchorFW j))]

set_option maxRecDepth 8192 in
theorem base_system_unique_zero_of_anchor40_zero
    (v : Fin 42 → Int)
    (heqs : ∀ r : Fin 41, evalSparse42 v (baseEqRow r) = 0)
    (h40 : v ⟨40, Nat.le_of_ble_eq_true rfl⟩ = 0) :
    ∀ j : Fin 42, v j = 0 := by
  have base_rref_sparse_certificate :
      ∀ j : Fin 42, combineMultRow (baseMultRow j) = targetSparseRow j := by
    decide +revert
  have evalSparse42_scale (v : Fin 42 → Int) (m : Int) (xs : List (Fin 42 × Int)) :
      evalSparse42 v (scaleSparse42 m xs) = m * evalSparse42 v xs := by
    unfold scaleSparse42
    by_cases hm0 : (m == 0) = true
    · rw [hm0]; simp [evalSparse42, eq_of_beq hm0]
    · simp only [Bool.eq_false_iff.mpr hm0, Bool.false_eq_true, ↓reduceIte]
      induction xs with
      | nil => simp [evalSparse42]
      | cons hd tl ih =>
        rcases hd with ⟨j, c⟩
        simp only [List.map, evalSparse42, ih, Int.mul_add, Int.mul_assoc]
  have hcomb : ∀ mrow : List (Fin 41 × Int), evalSparse42 v (combineMultRow mrow) = 0 := by
    intro mrow; induction mrow with
    | nil => rfl
    | cons hd tl ih =>
      rcases hd with ⟨r, m⟩
      simp only [combineMultRow, List.foldr, evalSparse42_merge, evalSparse42_scale]
      change m * evalSparse42 v (baseEqRow r) + evalSparse42 v (combineMultRow tl) = 0
      rw [heqs r, ih]
      simp
  intro j
  by_cases hj40 : j = ⟨40, Nat.le_of_ble_eq_true rfl⟩
  · subst hj40; exact h40
  · have hjv : (j.val == 40) = false := beq_false_of_ne (fun h => hj40 (Fin.ext h))
    have hcert := congrArg (evalSparse42 v) (base_rref_sparse_certificate j)
    rw [hcomb (baseMultRow j)] at hcert
    unfold targetSparseRow at hcert
    rw [hjv] at hcert
    simp only [Bool.false_eq_true, ↓reduceIte] at hcert
    by_cases hfw : (baseAnchorFW j == 0) = true
    · rw [hfw] at hcert
      simp only [↓reduceIte, evalSparse42] at hcert
      omega
    · rw [Bool.eq_false_iff.mpr hfw] at hcert
      simp only [Bool.false_eq_true, ↓reduceIte, evalSparse42_merge, evalSparse42, h40] at hcert
      omega

/-! ### Connecting the 41 Base Equations to `evalPhys D` for All `k : Nat` -/

def baseSpecWeight (r : Fin 41) (q : Fin 7) : Nat :=
  let hm := baseEqSpec r
  if bit7 hm.2 q then
    if r.val < 15 then 1
    else if r.val < 30 then (if q.val == hm.1 then 2 else 1)
    else (if q.val == hm.1 then 3 else 1)
  else 0

def baseSpecScale (r : Fin 41) : Int :=
  if r.val < 15 then 2 else if r.val < 30 then 4 else 8

def basePairCoeff (r : Fin 41) (u v : Fin 7) : Int :=
  let hm := baseEqSpec r
  if bit7 hm.2 u && bit7 hm.2 v then
    if r.val < 15 then 1
    else if r.val < 30 then (if u.val == hm.1 || v.val == hm.1 then 3 else 1)
    else (if u.val == hm.1 || v.val == hm.1 then 7 else 1)
  else 0

private def baseTuple4 (idx : Fin 15) : Fin 4 → Fin 7 :=
  (if Nat.ble idx.val 7 then
    (if Nat.ble idx.val 3 then
      (if Nat.ble idx.val 1 then
        (if Nat.ble idx.val 0 then
          (fun i : Fin 4 => if i.val == 0 then finOfNat7 0 else if i.val == 1 then finOfNat7 1 else if i.val == 2 then finOfNat7 2 else finOfNat7 5)
        else
          (fun i : Fin 4 => if i.val == 0 then finOfNat7 0 else if i.val == 1 then finOfNat7 1 else if i.val == 2 then finOfNat7 2 else finOfNat7 6))
      else
        (if Nat.ble idx.val 2 then
          (fun i : Fin 4 => if i.val == 0 then finOfNat7 0 else if i.val == 1 then finOfNat7 1 else if i.val == 2 then finOfNat7 3 else finOfNat7 4)
        else
          (fun i : Fin 4 => if i.val == 0 then finOfNat7 0 else if i.val == 1 then finOfNat7 1 else if i.val == 2 then finOfNat7 3 else finOfNat7 5)))
    else
      (if Nat.ble idx.val 5 then
        (if Nat.ble idx.val 4 then
          (fun i : Fin 4 => if i.val == 0 then finOfNat7 0 else if i.val == 1 then finOfNat7 1 else if i.val == 2 then finOfNat7 4 else finOfNat7 6)
        else
          (fun i : Fin 4 => if i.val == 0 then finOfNat7 0 else if i.val == 1 then finOfNat7 1 else if i.val == 2 then finOfNat7 5 else finOfNat7 6))
      else
        (if Nat.ble idx.val 6 then
          (fun i : Fin 4 => if i.val == 0 then finOfNat7 0 else if i.val == 1 then finOfNat7 2 else if i.val == 2 then finOfNat7 3 else finOfNat7 4)
        else
          (fun i : Fin 4 => if i.val == 0 then finOfNat7 0 else if i.val == 1 then finOfNat7 2 else if i.val == 2 then finOfNat7 5 else finOfNat7 6))))
  else
    (if Nat.ble idx.val 11 then
      (if Nat.ble idx.val 9 then
        (if Nat.ble idx.val 8 then
          (fun i : Fin 4 => if i.val == 0 then finOfNat7 0 else if i.val == 1 then finOfNat7 3 else if i.val == 2 then finOfNat7 4 else finOfNat7 5)
        else
          (fun i : Fin 4 => if i.val == 0 then finOfNat7 0 else if i.val == 1 then finOfNat7 4 else if i.val == 2 then finOfNat7 5 else finOfNat7 6))
      else
        (if Nat.ble idx.val 10 then
          (fun i : Fin 4 => if i.val == 0 then finOfNat7 1 else if i.val == 1 then finOfNat7 2 else if i.val == 2 then finOfNat7 3 else finOfNat7 6)
        else
          (fun i : Fin 4 => if i.val == 0 then finOfNat7 1 else if i.val == 1 then finOfNat7 2 else if i.val == 2 then finOfNat7 4 else finOfNat7 6)))
    else
      (if Nat.ble idx.val 13 then
        (if Nat.ble idx.val 12 then
          (fun i : Fin 4 => if i.val == 0 then finOfNat7 1 else if i.val == 1 then finOfNat7 2 else if i.val == 2 then finOfNat7 5 else finOfNat7 6)
        else
          (fun i : Fin 4 => if i.val == 0 then finOfNat7 2 else if i.val == 1 then finOfNat7 3 else if i.val == 2 then finOfNat7 4 else finOfNat7 6))
      else
        (fun i : Fin 4 => if i.val == 0 then finOfNat7 2 else if i.val == 1 then finOfNat7 4 else if i.val == 2 then finOfNat7 5 else finOfNat7 6))))

private def baseTuple5 (idx : Fin 15) : (Fin 5 → Fin 7) × Fin 5 :=
  (if Nat.ble idx.val 7 then
    (if Nat.ble idx.val 3 then
      (if Nat.ble idx.val 1 then
        (if Nat.ble idx.val 0 then
          ((fun i : Fin 5 => if i.val == 0 then finOfNat7 0 else if i.val == 1 then finOfNat7 1 else if i.val == 2 then finOfNat7 2 else if i.val == 3 then finOfNat7 3 else finOfNat7 4), finOfNat5 4)
        else
          ((fun i : Fin 5 => if i.val == 0 then finOfNat7 0 else if i.val == 1 then finOfNat7 1 else if i.val == 2 then finOfNat7 2 else if i.val == 3 then finOfNat7 3 else finOfNat7 5), finOfNat5 4))
      else
        (if Nat.ble idx.val 2 then
          ((fun i : Fin 5 => if i.val == 0 then finOfNat7 0 else if i.val == 1 then finOfNat7 1 else if i.val == 2 then finOfNat7 2 else if i.val == 3 then finOfNat7 3 else finOfNat7 6), finOfNat5 4)
        else
          ((fun i : Fin 5 => if i.val == 0 then finOfNat7 0 else if i.val == 1 then finOfNat7 1 else if i.val == 2 then finOfNat7 2 else if i.val == 3 then finOfNat7 4 else finOfNat7 6), finOfNat5 1)))
    else
      (if Nat.ble idx.val 5 then
        (if Nat.ble idx.val 4 then
          ((fun i : Fin 5 => if i.val == 0 then finOfNat7 0 else if i.val == 1 then finOfNat7 1 else if i.val == 2 then finOfNat7 3 else if i.val == 3 then finOfNat7 4 else finOfNat7 5), finOfNat5 0)
        else
          ((fun i : Fin 5 => if i.val == 0 then finOfNat7 0 else if i.val == 1 then finOfNat7 1 else if i.val == 2 then finOfNat7 3 else if i.val == 3 then finOfNat7 4 else finOfNat7 6), finOfNat5 3))
      else
        (if Nat.ble idx.val 6 then
          ((fun i : Fin 5 => if i.val == 0 then finOfNat7 0 else if i.val == 1 then finOfNat7 1 else if i.val == 2 then finOfNat7 3 else if i.val == 3 then finOfNat7 5 else finOfNat7 6), finOfNat5 3)
        else
          ((fun i : Fin 5 => if i.val == 0 then finOfNat7 0 else if i.val == 1 then finOfNat7 1 else if i.val == 2 then finOfNat7 4 else if i.val == 3 then finOfNat7 5 else finOfNat7 6), finOfNat5 0))))
  else
    (if Nat.ble idx.val 11 then
      (if Nat.ble idx.val 9 then
        (if Nat.ble idx.val 8 then
          ((fun i : Fin 5 => if i.val == 0 then finOfNat7 0 else if i.val == 1 then finOfNat7 2 else if i.val == 2 then finOfNat7 3 else if i.val == 3 then finOfNat7 4 else finOfNat7 5), finOfNat5 2)
        else
          ((fun i : Fin 5 => if i.val == 0 then finOfNat7 0 else if i.val == 1 then finOfNat7 2 else if i.val == 2 then finOfNat7 3 else if i.val == 3 then finOfNat7 4 else finOfNat7 6), finOfNat5 2))
      else
        (if Nat.ble idx.val 10 then
          ((fun i : Fin 5 => if i.val == 0 then finOfNat7 0 else if i.val == 1 then finOfNat7 2 else if i.val == 2 then finOfNat7 4 else if i.val == 3 then finOfNat7 5 else finOfNat7 6), finOfNat5 3)
        else
          ((fun i : Fin 5 => if i.val == 0 then finOfNat7 0 else if i.val == 1 then finOfNat7 3 else if i.val == 2 then finOfNat7 4 else if i.val == 3 then finOfNat7 5 else finOfNat7 6), finOfNat5 0)))
    else
      (if Nat.ble idx.val 13 then
        (if Nat.ble idx.val 12 then
          ((fun i : Fin 5 => if i.val == 0 then finOfNat7 1 else if i.val == 1 then finOfNat7 2 else if i.val == 2 then finOfNat7 3 else if i.val == 3 then finOfNat7 5 else finOfNat7 6), finOfNat5 4)
        else
          ((fun i : Fin 5 => if i.val == 0 then finOfNat7 1 else if i.val == 1 then finOfNat7 2 else if i.val == 2 then finOfNat7 4 else if i.val == 3 then finOfNat7 5 else finOfNat7 6), finOfNat5 1))
      else
        ((fun i : Fin 5 => if i.val == 0 then finOfNat7 2 else if i.val == 1 then finOfNat7 3 else if i.val == 2 then finOfNat7 4 else if i.val == 3 then finOfNat7 5 else finOfNat7 6), finOfNat5 0))))

private def baseTuple6 (idx : Fin 11) : (Fin 6 → Fin 7) × Fin 6 :=
  (if Nat.ble idx.val 5 then
    (if Nat.ble idx.val 2 then
      (if Nat.ble idx.val 1 then
        (if Nat.ble idx.val 0 then
          ((fun i : Fin 6 => if i.val == 0 then finOfNat7 0 else if i.val == 1 then finOfNat7 1 else if i.val == 2 then finOfNat7 2 else if i.val == 3 then finOfNat7 3 else if i.val == 4 then finOfNat7 4 else finOfNat7 5), finOfNat6 0)
        else
          ((fun i : Fin 6 => if i.val == 0 then finOfNat7 0 else if i.val == 1 then finOfNat7 1 else if i.val == 2 then finOfNat7 2 else if i.val == 3 then finOfNat7 3 else if i.val == 4 then finOfNat7 4 else finOfNat7 5), finOfNat6 3))
      else
        ((fun i : Fin 6 => if i.val == 0 then finOfNat7 0 else if i.val == 1 then finOfNat7 1 else if i.val == 2 then finOfNat7 2 else if i.val == 3 then finOfNat7 3 else if i.val == 4 then finOfNat7 4 else finOfNat7 5), finOfNat6 4))
    else
      (if Nat.ble idx.val 4 then
        (if Nat.ble idx.val 3 then
          ((fun i : Fin 6 => if i.val == 0 then finOfNat7 0 else if i.val == 1 then finOfNat7 1 else if i.val == 2 then finOfNat7 2 else if i.val == 3 then finOfNat7 3 else if i.val == 4 then finOfNat7 4 else finOfNat7 6), finOfNat6 4)
        else
          ((fun i : Fin 6 => if i.val == 0 then finOfNat7 0 else if i.val == 1 then finOfNat7 1 else if i.val == 2 then finOfNat7 2 else if i.val == 3 then finOfNat7 3 else if i.val == 4 then finOfNat7 5 else finOfNat7 6), finOfNat6 4))
      else
        ((fun i : Fin 6 => if i.val == 0 then finOfNat7 0 else if i.val == 1 then finOfNat7 1 else if i.val == 2 then finOfNat7 2 else if i.val == 3 then finOfNat7 4 else if i.val == 4 then finOfNat7 5 else finOfNat7 6), finOfNat6 5)))
  else
    (if Nat.ble idx.val 8 then
      (if Nat.ble idx.val 7 then
        (if Nat.ble idx.val 6 then
          ((fun i : Fin 6 => if i.val == 0 then finOfNat7 0 else if i.val == 1 then finOfNat7 1 else if i.val == 2 then finOfNat7 3 else if i.val == 3 then finOfNat7 4 else if i.val == 4 then finOfNat7 5 else finOfNat7 6), finOfNat6 0)
        else
          ((fun i : Fin 6 => if i.val == 0 then finOfNat7 0 else if i.val == 1 then finOfNat7 2 else if i.val == 2 then finOfNat7 3 else if i.val == 3 then finOfNat7 4 else if i.val == 4 then finOfNat7 5 else finOfNat7 6), finOfNat6 0))
      else
        ((fun i : Fin 6 => if i.val == 0 then finOfNat7 0 else if i.val == 1 then finOfNat7 2 else if i.val == 2 then finOfNat7 3 else if i.val == 3 then finOfNat7 4 else if i.val == 4 then finOfNat7 5 else finOfNat7 6), finOfNat6 2))
    else
      (if Nat.ble idx.val 9 then
        ((fun i : Fin 6 => if i.val == 0 then finOfNat7 0 else if i.val == 1 then finOfNat7 2 else if i.val == 2 then finOfNat7 3 else if i.val == 3 then finOfNat7 4 else if i.val == 4 then finOfNat7 5 else finOfNat7 6), finOfNat6 3)
      else
        ((fun i : Fin 6 => if i.val == 0 then finOfNat7 1 else if i.val == 1 then finOfNat7 2 else if i.val == 2 then finOfNat7 3 else if i.val == 3 then finOfNat7 4 else if i.val == 4 then finOfNat7 5 else finOfNat7 6), finOfNat6 1))))

private def tuplePairWeight {P m : Nat} (pts : Fin m → Fin P) (slotPW : Fin m → Fin m → Int)
    (u v : Fin P) : Int :=
  sumFinW m (fun i => sumFinW m (fun j =>
    if decide (i.val < j.val) && (u == pts i) && (v == pts j) then slotPW i j else 0))

private def sparseOfFin (n : Nat) (f : Fin n → Option (Fin 42 × Int)) : List (Fin 42 × Int) :=
  match n with
  | 0 => []
  | m + 1 =>
      let prev := sparseOfFin m (fun i => f i.castSucc)
      match f (Fin.last m) with
      | none => prev
      | some (j, c) => insertSparse42 j c prev

private def sparseOfFin2 (n1 n2 : Nat) (f : Fin n1 → Fin n2 → Option (Fin 42 × Int)) : List (Fin 42 × Int) :=
  match n1 with
  | 0 => []
  | m + 1 =>
      mergeSparse42 (sparseOfFin2 m n2 (fun i => f i.castSucc))
                    (sparseOfFin n2 (f (Fin.last m)))

private def builtRow4 (idx : Fin 15) : List (Fin 42 × Int) :=
  let pts := baseTuple4 idx
  [(findBaseVar (tupleMask pts (fun _ => true)), 1)]

private def builtRow5 (idx : Fin 15) : List (Fin 42 × Int) :=
  let (pts, hIdx) := baseTuple5 idx
  sparseOfFin 5 (fun q =>
    some (findBaseVar (tupleMask pts (fun t => t != q)), if q == hIdx then -1 else 1))

private def builtRow6 (idx : Fin 11) : List (Fin 42 × Int) :=
  let (pts, hIdx) := baseTuple6 idx
  let r0 := [(findBaseVar (tupleMask pts (fun _ => true)), (1 : Int))]
  let r1 := sparseOfFin2 6 6 (fun a c =>
    if decide (a.val < c.val) && (a != hIdx) && (c != hIdx) then
      some (findBaseVar (tupleMask pts (fun t => (t != a) && (t != c))), 1)
    else none)
  let r2 := sparseOfFin 6 (fun a =>
    if a != hIdx then
      some (findBaseVar (tupleMask pts (fun t => (t != hIdx) && (t != a))), -1)
    else none)
  mergeSparse42 r0 (mergeSparse42 r1 r2)

/-- Expresses each of the 41 base star entropies on `Fin 7` in terms of `basePairCoeff` and `baseEqRow`. -/
theorem baseEqRow_pointwise_identity (r : Fin 41) (X0 : Fin 7 → Bool) :
    baseSpecScale r * Int.ofNat (starEntropy (baseSpecWeight r) X0) +
      evalSparse42 (fun j => evenParityInt (baseVarPred j) X0) (baseEqRow r) =
      slotPairsSum 7 (basePairCoeff r) X0 := by
  have evenParityInt_tupleMask {P r : Nat} (pts : Fin r → Fin P)
      (hinj : ∀ i j : Fin r, pts i = pts j → i = j)
      (mask : Fin r → Bool) (X : Fin P → Bool) :
      evenParityInt (tupleMask pts mask) X = slotEvenParityInt mask (fun i => X (pts i)) := by
    unfold evenParityInt evenParityNat slotEvenParityInt slotEvenParityNat
    rw [cardBool_tupleMask_and pts hinj mask X]
  have baseTuple6_props :
      allFin 11 (fun idx =>
        let r : Fin 41 := ⟨30 + idx.val, by omega⟩
        let ph := baseTuple6 idx
        let pts := ph.1
        let hIdx := ph.2
        allFin 6 (fun i => allFin 6 (fun j => !decide (i.val < j.val) || decide ((pts i).val < (pts j).val))) &&
        allFin 7 (fun q => baseSpecWeight r q == tupleWeight pts (flower6SlotW hIdx) q) &&
        allFin 7 (fun u => allFin 7 (fun v => !decide (u.val < v.val) ||
          (basePairCoeff r u v == tuplePairWeight pts (fun i j => if i == hIdx || j == hIdx then 7 else 1) u v))) &&
        (baseEqRow r == builtRow6 idx) &&
        (cardBool (tupleMask pts (fun _ => true)) == 6) &&
        allFin 6 (fun a => allFin 6 (fun c =>
          !decide (a.val < c.val) || (a == hIdx) || (c == hIdx) ||
          (cardBool (tupleMask pts (fun t => (t != a) && (t != c))) == 4))) &&
        allFin 6 (fun a => (a == hIdx) || (cardBool (tupleMask pts (fun t => (t != hIdx) && (t != a))) == 4))) = true := by
    decide +revert
  have baseTuple5_props :
      allFin 15 (fun idx =>
        let r : Fin 41 := ⟨15 + idx.val, by omega⟩
        let ph := baseTuple5 idx
        let pts := ph.1
        let hIdx := ph.2
        allFin 5 (fun i => allFin 5 (fun j => !decide (i.val < j.val) || decide ((pts i).val < (pts j).val))) &&
        allFin 7 (fun q => baseSpecWeight r q == tupleWeight pts (flower5SlotW hIdx) q) &&
        allFin 7 (fun u => allFin 7 (fun v => !decide (u.val < v.val) ||
          (basePairCoeff r u v == tuplePairWeight pts (fun i j => if i == hIdx || j == hIdx then 3 else 1) u v))) &&
        (baseEqRow r == builtRow5 idx) &&
        allFin 5 (fun q => cardBool (tupleMask pts (fun t => t != q)) == 4)) = true := by
    decide +revert
  have baseTuple4_props :
      allFin 15 (fun idx =>
        let r : Fin 41 := ⟨idx.val, by omega⟩
        let pts := baseTuple4 idx
        allFin 4 (fun i => allFin 4 (fun j => !decide (i.val < j.val) || decide ((pts i).val < (pts j).val))) &&
        allFin 7 (fun q => baseSpecWeight r q == tupleWeight pts (fun _ => 1) q) &&
        allFin 7 (fun u => allFin 7 (fun v => !decide (u.val < v.val) || (basePairCoeff r u v == tuplePairWeight pts (fun _ _ => 1) u v))) &&
        (baseEqRow r == builtRow4 idx) &&
        (cardBool (tupleMask pts (fun _ => true)) == 4)) = true := by
    decide +revert
  have evalSparse42_sparseOfFin (v : Fin 42 → Int) (n : Nat)
      (f : Fin n → Option (Fin 42 × Int)) :
      evalSparse42 v (sparseOfFin n f) =
        sumFinW n (fun i => match f i with | none => 0 | some (j, c) => c * v j) := by
    induction n with
    | zero => rfl
    | succ m ih =>
      simp only [sparseOfFin, sumFinW]
      cases hf : f (Fin.last m) with
      | none => simp [ih (fun i => f i.castSucc)]
      | some jc =>
        rcases jc with ⟨j, c⟩
        rw [evalSparse42_insert, ih (fun i => f i.castSucc)]
        dsimp only
        omega
  have evalSparse42_sparseOfFin2 (v : Fin 42 → Int) (n1 n2 : Nat)
      (f : Fin n1 → Fin n2 → Option (Fin 42 × Int)) :
      evalSparse42 v (sparseOfFin2 n1 n2 f) =
        sumFinW n1 (fun a => sumFinW n2 (fun c =>
          match f a c with | none => 0 | some (j, coeff) => coeff * v j)) := by
    induction n1 with
    | zero => rfl
    | succ m ih =>
      simp only [sparseOfFin2, sumFinW]
      rw [evalSparse42_merge, ih (fun i => f i.castSucc), evalSparse42_sparseOfFin v n2 (f (Fin.last m))]
  have slotPairsSum_of_tuplePairWeight {P m : Nat}
      (pts : Fin m → Fin P)
      (hinc : ∀ i j : Fin m, i.val < j.val → (pts i).val < (pts j).val)
      (slotPW : Fin m → Fin m → Int)
      (pc : Fin P → Fin P → Int)
      (hpc : ∀ u v : Fin P, u.val < v.val → pc u v = tuplePairWeight pts slotPW u v)
      (X : Fin P → Bool) :
      slotPairsSum P pc X = slotPairsSum m slotPW (fun i => X (pts i)) := by
    have sumFinW_mul_right_int (n : Nat) (f : Fin n → Int) (c : Int) :
        sumFinW n (fun i => f i * c) = sumFinW n f * c := by
      induction n with
      | zero => simp [sumFinW]
      | succ m ih => simp only [sumFinW, ih (fun i => f i.castSucc), Int.add_mul]
    have sumFinW_ite_eq_int {n : Nat} (p : Fin n) (f : Fin n → Int) :
        sumFinW n (fun u => if u == p then f u else 0) = f p := by
      induction n with
      | zero => exact Fin.elim0 p
      | succ m ih =>
        simp only [sumFinW]
        refine Fin.lastCases ?_ ?_ p
        · have hz : sumFinW m (fun i : Fin m => if i.castSucc == Fin.last m then f i.castSucc else 0) = 0 := by
            rw [sumFinW_congr m _ (fun _ => (0 : Int))]
            · exact sumFinW_zero m
            · intro i
              have hne : i.castSucc ≠ Fin.last m := fun h => Nat.ne_of_lt i.isLt (congrArg Fin.val h)
              simp [beq_false_of_ne hne]
          rw [hz]; simp
        · intro q
          have hne : Fin.last m ≠ q.castSucc := fun h => Nat.ne_of_gt q.isLt (congrArg Fin.val h)
          have hcongr : sumFinW m (fun i : Fin m => if i.castSucc == q.castSucc then f i.castSucc else 0) =
              sumFinW m (fun i : Fin m => if i == q then f i.castSucc else 0) := by
            apply sumFinW_congr; intro i
            by_cases h : i = q
            · subst h; simp
            · have hcs : i.castSucc ≠ q.castSucc := fun hc => h (Fin.ext (by simpa using congrArg Fin.val hc))
              simp [beq_false_of_ne h, beq_false_of_ne hcs]
          rw [hcongr, ih q (fun i => f i.castSucc)]
          simp [beq_false_of_ne hne]
    have sumFinW_swap_int (a b : Nat) (F : Fin a → Fin b → Int) :
        sumFinW a (fun i => sumFinW b (fun j => F i j)) =
          sumFinW b (fun j => sumFinW a (fun i => F i j)) := by
      have sumFinW_add_int (n : Nat) (f g : Fin n → Int) :
          sumFinW n (fun i => f i + g i) = sumFinW n f + sumFinW n g := by
        induction n with
        | zero => rfl
        | succ m ih =>
          simp only [sumFinW, ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
          omega
      induction a with
      | zero =>
        simp only [sumFinW]
        exact (sumFinW_zero b).symm
      | succ m ih =>
        simp only [sumFinW, ih (fun i j => F i.castSucc j), ← sumFinW_add_int]
    unfold slotPairsSum
    have h1 : sumFinW P (fun u => sumFinW P (fun v =>
        if decide (u.val < v.val) then pc u v * Int.ofNat (boolDist (X u) (X v)) else 0)) =
      sumFinW P (fun u => sumFinW P (fun v =>
        sumFinW m (fun i => sumFinW m (fun j =>
          if decide (u.val < v.val) && decide (i.val < j.val) && (u == pts i) && (v == pts j)
          then slotPW i j * Int.ofNat (boolDist (X u) (X v)) else 0)))) := by
      apply sumFinW_congr; intro u; apply sumFinW_congr; intro v
      by_cases huv : u.val < v.val
      · simp only [decide_eq_true huv, ↓reduceIte, Bool.true_and, hpc u v huv]
        unfold tuplePairWeight
        rw [← sumFinW_mul_right_int]
        apply sumFinW_congr; intro i
        rw [← sumFinW_mul_right_int]
        apply sumFinW_congr; intro j
        cases (decide (i.val < j.val) && (u == pts i) && (v == pts j)) <;> simp
      · simp only [decide_eq_false huv, Bool.false_eq_true, ↓reduceIte, Bool.false_and]
        symm
        rw [sumFinW_congr m _ (fun _ => (0 : Int))]
        · exact sumFinW_zero m
        · intro _; exact sumFinW_zero m
    rw [h1]
    have hswap1 : sumFinW P (fun u => sumFinW P (fun v => sumFinW m (fun i => sumFinW m (fun j =>
        if decide (u.val < v.val) && decide (i.val < j.val) && (u == pts i) && (v == pts j)
        then slotPW i j * Int.ofNat (boolDist (X u) (X v)) else 0)))) =
      sumFinW m (fun i => sumFinW m (fun j => sumFinW P (fun u => sumFinW P (fun v =>
        if decide (u.val < v.val) && decide (i.val < j.val) && (u == pts i) && (v == pts j)
        then slotPW i j * Int.ofNat (boolDist (X u) (X v)) else 0)))) := by
      rw [sumFinW_congr P _ _ (fun u => sumFinW_swap_int P m _), sumFinW_swap_int P m]
      apply sumFinW_congr; intro i
      rw [sumFinW_congr P _ _ (fun u => sumFinW_swap_int P m _), sumFinW_swap_int P m]
    rw [hswap1]
    apply sumFinW_congr; intro i; apply sumFinW_congr; intro j
    by_cases hij : i.val < j.val
    · simp only [decide_eq_true hij, ↓reduceIte, Bool.and_true]
      have hinner : ∀ u : Fin P,
          sumFinW P (fun v =>
            if decide (u.val < v.val) && (u == pts i) && (v == pts j)
            then slotPW i j * Int.ofNat (boolDist (X u) (X v)) else 0) =
          if u == pts i then
            (if decide ((pts i).val < (pts j).val)
             then slotPW i j * Int.ofNat (boolDist (X (pts i)) (X (pts j))) else 0)
          else 0 := by
        intro u
        by_cases hui : u = pts i
        · subst hui
          simp only [beq_self_eq_true, Bool.and_true, ↓reduceIte]
          have hv : sumFinW P (fun v =>
              if decide ((pts i).val < v.val) && (v == pts j)
              then slotPW i j * Int.ofNat (boolDist (X (pts i)) (X v)) else 0) =
            sumFinW P (fun v =>
              if v == pts j then
                (if decide ((pts i).val < v.val)
                 then slotPW i j * Int.ofNat (boolDist (X (pts i)) (X v)) else 0)
              else 0) := by
            apply sumFinW_congr; intro v
            cases (v == pts j) <;> cases (decide ((pts i).val < v.val)) <;> rfl
          rw [hv, sumFinW_ite_eq_int (pts j)]
        · simp only [beq_false_of_ne hui, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
          exact sumFinW_zero P
      rw [sumFinW_congr P _ _ hinner, sumFinW_ite_eq_int (pts i)]
      simp [decide_eq_true (hinc i j hij)]
    · simp only [decide_eq_false hij, Bool.false_eq_true, ↓reduceIte, Bool.and_false, Bool.false_and]
      rw [sumFinW_congr P _ (fun _ => (0 : Int))]
      · exact sumFinW_zero P
      · intro _; exact sumFinW_zero P
  have slotFlower6_identity :
      ∀ (hIdx : Fin 6) (b0 b1 b2 b3 b4 b5 : Bool),
        let b : Fin 6 → Bool := fun i =>
          if i.val == 0 then b0 else if i.val == 1 then b1 else if i.val == 2 then b2
          else if i.val == 3 then b3 else if i.val == 4 then b4 else b5
        8 * Int.ofNat (slotStarEntropy (flower6SlotW hIdx) b) =
          slotPairsSum 6 (fun i j => if i == hIdx || j == hIdx then 7 else 1) b -
          (slotEvenParityInt (fun _ => true) b +
           sumFinW 6 (fun a => sumFinW 6 (fun c =>
             if decide (a.val < c.val) && (a != hIdx) && (c != hIdx) then
               slotEvenParityInt (fun t => (t != a) && (t != c)) b
             else 0)) -
           sumFinW 6 (fun a =>
             if a != hIdx then slotEvenParityInt (fun t => (t != hIdx) && (t != a)) b else 0)) := by
    decide +revert
  by_cases hr15 : r.val < 15
  · let idx : Fin 15 := ⟨r.val, hr15⟩
    have hr_eq : (⟨idx.val, by omega⟩ : Fin 41) = r := Fin.ext rfl
    have hidx := allFin_eq_true_iff.mp baseTuple4_props idx
    dsimp only at hidx
    rw [hr_eq] at hidx
    simp only [Bool.and_eq_true] at hidx
    rcases hidx with ⟨⟨⟨⟨hinc_b, hw_b⟩, hpc_b⟩, hrow_b⟩, hcard_b⟩
    let pts := baseTuple4 idx
    have hinc : ∀ i j : Fin 4, i.val < j.val → (pts i).val < (pts j).val := by
      intro i j hij
      have h1 := allFin_eq_true_iff.mp (allFin_eq_true_iff.mp hinc_b i) j
      simp [decide_eq_true hij] at h1
      exact h1
    have hw : baseSpecWeight r = tupleWeight pts (fun _ => 1) :=
      funext (fun q => eq_of_beq (allFin_eq_true_iff.mp hw_b q))
    have hpc : ∀ u v : Fin 7, u.val < v.val → basePairCoeff r u v = tuplePairWeight pts (fun _ _ => 1) u v := by
      intro u v huv
      have h1 := allFin_eq_true_iff.mp (allFin_eq_true_iff.mp hpc_b u) v
      simp only [decide_eq_true huv, Bool.not_true, Bool.false_or] at h1
      exact eq_of_beq h1
    have hrow : baseEqRow r = builtRow4 idx := eq_of_beq hrow_b
    have hcard : cardBool (tupleMask pts (fun _ => true)) = 4 := eq_of_beq hcard_b
    have hsc : baseSpecScale r = 2 := by unfold baseSpecScale; simp [hr15]
    rw [hsc, hw, starEntropy_tupleWeight pts (fun _ => 1) X0,
        slotPairsSum_of_tuplePairWeight pts hinc (fun _ _ => 1) (basePairCoeff r) hpc X0,
        hrow]
    unfold builtRow4
    dsimp only [evalSparse42]
    rw [Int.one_mul, Int.add_zero, baseVarPred_findBaseVar_eq (Or.inl hcard),
        evenParityInt_tupleMask pts (inj_of_strictMono hinc) (fun _ => true) X0]
    have hb4 : (fun i : Fin 4 => X0 (pts i)) = (fun i : Fin 4 =>
        if i.val == 0 then X0 (pts ⟨0, Nat.le_of_ble_eq_true rfl⟩)
        else if i.val == 1 then X0 (pts ⟨1, Nat.le_of_ble_eq_true rfl⟩)
        else if i.val == 2 then X0 (pts ⟨2, Nat.le_of_ble_eq_true rfl⟩)
        else X0 (pts ⟨3, Nat.le_of_ble_eq_true rfl⟩)) := by
      funext ⟨iv, hiv⟩
      have hc := _nat_lt4_cases hiv
      rcases hc with rfl | rfl | rfl | rfl <;> rfl
    conv => lhs; arg 1; arg 2; arg 1; arg 2; rw [hb4]
    conv => lhs; arg 2; arg 2; rw [hb4]
    conv => rhs; arg 3; rw [hb4]
    have hid := slotK4_identity (X0 (pts ⟨0, Nat.le_of_ble_eq_true rfl⟩)) (X0 (pts ⟨1, Nat.le_of_ble_eq_true rfl⟩))
                                (X0 (pts ⟨2, Nat.le_of_ble_eq_true rfl⟩)) (X0 (pts ⟨3, Nat.le_of_ble_eq_true rfl⟩))
    dsimp only at hid
    omega
  · by_cases hr30 : r.val < 30
    · let idx : Fin 15 := ⟨r.val - 15, by omega⟩
      have hr_eq : (⟨15 + idx.val, by omega⟩ : Fin 41) = r := Fin.ext (by dsimp [idx]; omega)
      have hidx := allFin_eq_true_iff.mp baseTuple5_props idx
      dsimp only at hidx
      rw [hr_eq] at hidx
      simp only [Bool.and_eq_true] at hidx
      rcases hidx with ⟨⟨⟨⟨hinc_b, hw_b⟩, hpc_b⟩, hrow_b⟩, hcard_b⟩
      let pts := (baseTuple5 idx).1
      let hIdx := (baseTuple5 idx).2
      have hinc : ∀ i j : Fin 5, i.val < j.val → (pts i).val < (pts j).val := by
        intro i j hij
        have h1 := allFin_eq_true_iff.mp (allFin_eq_true_iff.mp hinc_b i) j
        simp [decide_eq_true hij] at h1
        exact h1
      have hw : baseSpecWeight r = tupleWeight pts (flower5SlotW hIdx) :=
        funext (fun q => eq_of_beq (allFin_eq_true_iff.mp hw_b q))
      have hpc : ∀ u v : Fin 7, u.val < v.val →
          basePairCoeff r u v = tuplePairWeight pts (fun i j => if i == hIdx || j == hIdx then 3 else 1) u v := by
        intro u v huv
        have h1 := allFin_eq_true_iff.mp (allFin_eq_true_iff.mp hpc_b u) v
        simp only [decide_eq_true huv, Bool.not_true, Bool.false_or] at h1
        exact eq_of_beq h1
      have hrow : baseEqRow r = builtRow5 idx := eq_of_beq hrow_b
      have hsc : baseSpecScale r = 4 := by unfold baseSpecScale; simp [hr15, hr30]
      rw [hsc, hw, starEntropy_tupleWeight pts (flower5SlotW hIdx) X0,
          slotPairsSum_of_tuplePairWeight pts hinc _ (basePairCoeff r) hpc X0,
          hrow]
      unfold builtRow5
      rw [evalSparse42_sparseOfFin]
      have hsum5 : sumFinW 5 (fun q : Fin 5 =>
          (if q == hIdx then (-1 : Int) else 1) *
            evenParityInt (baseVarPred (findBaseVar (tupleMask pts (fun t => t != q)))) X0) =
        sumFinW 5 (fun q : Fin 5 =>
          (if q == hIdx then (-1 : Int) else 1) *
            slotEvenParityInt (fun t => t != q) (fun i => X0 (pts i))) := by
        apply sumFinW_congr; intro q
        have hcq : cardBool (tupleMask pts (fun t => t != q)) = 4 :=
          eq_of_beq (allFin_eq_true_iff.mp hcard_b q)
        rw [baseVarPred_findBaseVar_eq (Or.inl hcq), evenParityInt_tupleMask pts (inj_of_strictMono hinc)]
      dsimp only
      rw [hsum5]
      have hb5 : (fun i : Fin 5 => X0 (pts i)) = (fun i : Fin 5 =>
          if i.val == 0 then X0 (pts ⟨0, Nat.le_of_ble_eq_true rfl⟩)
          else if i.val == 1 then X0 (pts ⟨1, Nat.le_of_ble_eq_true rfl⟩)
          else if i.val == 2 then X0 (pts ⟨2, Nat.le_of_ble_eq_true rfl⟩)
          else if i.val == 3 then X0 (pts ⟨3, Nat.le_of_ble_eq_true rfl⟩)
          else X0 (pts ⟨4, Nat.le_of_ble_eq_true rfl⟩)) := by
        funext ⟨iv, hiv⟩
        have hc := _nat_lt5_cases hiv
        rcases hc with rfl | rfl | rfl | rfl | rfl <;> rfl
      conv => lhs; arg 1; arg 2; arg 1; arg 2; rw [hb5]
      conv => lhs; arg 2; arg 2; intro q; arg 2; arg 2; rw [hb5]
      conv => rhs; arg 3; rw [hb5]
      have hid := slotFlower5_identity hIdx (X0 (pts ⟨0, Nat.le_of_ble_eq_true rfl⟩)) (X0 (pts ⟨1, Nat.le_of_ble_eq_true rfl⟩))
        (X0 (pts ⟨2, Nat.le_of_ble_eq_true rfl⟩)) (X0 (pts ⟨3, Nat.le_of_ble_eq_true rfl⟩)) (X0 (pts ⟨4, Nat.le_of_ble_eq_true rfl⟩))
      dsimp only at hid
      omega
    · let idx : Fin 11 := ⟨r.val - 30, by omega⟩
      have hr_eq : (⟨30 + idx.val, by omega⟩ : Fin 41) = r := Fin.ext (by dsimp [idx]; omega)
      have hidx := allFin_eq_true_iff.mp baseTuple6_props idx
      dsimp only at hidx
      rw [hr_eq] at hidx
      simp only [Bool.and_eq_true] at hidx
      rcases hidx with ⟨⟨⟨⟨⟨⟨hinc_b, hw_b⟩, hpc_b⟩, hrow_b⟩, hcard6_b⟩, hcardT3_b⟩, hcardT4_b⟩
      let pts := (baseTuple6 idx).1
      let hIdx := (baseTuple6 idx).2
      have hinc : ∀ i j : Fin 6, i.val < j.val → (pts i).val < (pts j).val := by
        intro i j hij
        have h1 := allFin_eq_true_iff.mp (allFin_eq_true_iff.mp hinc_b i) j
        simp [decide_eq_true hij] at h1
        exact h1
      have hw : baseSpecWeight r = tupleWeight pts (flower6SlotW hIdx) :=
        funext (fun q => eq_of_beq (allFin_eq_true_iff.mp hw_b q))
      have hpc : ∀ u v : Fin 7, u.val < v.val →
          basePairCoeff r u v = tuplePairWeight pts (fun i j => if i == hIdx || j == hIdx then 7 else 1) u v := by
        intro u v huv
        have h1 := allFin_eq_true_iff.mp (allFin_eq_true_iff.mp hpc_b u) v
        simp only [decide_eq_true huv, Bool.not_true, Bool.false_or] at h1
        exact eq_of_beq h1
      have hrow : baseEqRow r = builtRow6 idx := eq_of_beq hrow_b
      have hcard6 : cardBool (tupleMask pts (fun _ => true)) = 6 := eq_of_beq hcard6_b
      have hsc : baseSpecScale r = 8 := by unfold baseSpecScale; simp [hr15, hr30]
      rw [hsc, hw, starEntropy_tupleWeight pts (flower6SlotW hIdx) X0,
          slotPairsSum_of_tuplePairWeight pts hinc _ (basePairCoeff r) hpc X0,
          hrow]
      unfold builtRow6
      rw [evalSparse42_merge, evalSparse42_merge,
          evalSparse42_sparseOfFin2, evalSparse42_sparseOfFin]
      dsimp only [evalSparse42]
      rw [Int.one_mul, Int.add_zero, baseVarPred_findBaseVar_eq (Or.inr hcard6),
          evenParityInt_tupleMask pts (inj_of_strictMono hinc) (fun _ => true) X0]
      have hT3 : sumFinW 6 (fun a : Fin 6 => sumFinW 6 (fun c : Fin 6 =>
          match (if decide (a.val < c.val) && (a != hIdx) && (c != hIdx) then
                   some (findBaseVar (tupleMask pts (fun t => (t != a) && (t != c))), (1 : Int))
                 else none) with
          | none => 0
          | some (j, coeff) => coeff * evenParityInt (baseVarPred j) X0)) =
        sumFinW 6 (fun a : Fin 6 => sumFinW 6 (fun c : Fin 6 =>
          if decide (a.val < c.val) && (a != hIdx) && (c != hIdx) then
            slotEvenParityInt (fun t => (t != a) && (t != c)) (fun i => X0 (pts i))
          else 0)) := by
        apply sumFinW_congr; intro a; apply sumFinW_congr; intro c
        by_cases hcond : (decide (a.val < c.val) && (a != hIdx) && (c != hIdx)) = true
        · simp only [hcond, ↓reduceIte, Int.one_mul]
          have hcond' := hcond
          simp only [Bool.and_eq_true] at hcond'
          rcases hcond' with ⟨⟨hlt_b, ha_b⟩, hc_b⟩
          have h1 := allFin_eq_true_iff.mp (allFin_eq_true_iff.mp hcardT3_b a) c
          have ha_f : (a == hIdx) = false := by simpa [bne] using ha_b
          have hc_f : (c == hIdx) = false := by simpa [bne] using hc_b
          dsimp only [hIdx] at ha_f hc_f
          simp only [hlt_b, Bool.not_true, ha_f, hc_f, Bool.false_or] at h1
          rw [baseVarPred_findBaseVar_eq (Or.inl (eq_of_beq h1)),
              evenParityInt_tupleMask pts (inj_of_strictMono hinc)]
        · simp [Bool.eq_false_iff.mpr hcond]
      have hT4 : sumFinW 6 (fun a : Fin 6 =>
          match (if a != hIdx then
                   some (findBaseVar (tupleMask pts (fun t => (t != hIdx) && (t != a))), (-1 : Int))
                 else none) with
          | none => 0
          | some (j, coeff) => coeff * evenParityInt (baseVarPred j) X0) =
        -(sumFinW 6 (fun a : Fin 6 =>
          if a != hIdx then
            slotEvenParityInt (fun t => (t != hIdx) && (t != a)) (fun i => X0 (pts i))
          else 0)) := by
        have hneg_sum : ∀ (n : Nat) (g : Fin n → Int), sumFinW n (fun i => -(g i)) = -(sumFinW n g) := by
          intro n g; induction n with
          | zero => rfl
          | succ m ihm => simp [sumFinW, ihm (fun i => g i.castSucc)]; omega
        rw [← hneg_sum]
        apply sumFinW_congr; intro a
        by_cases ha : (a != hIdx) = true
        · simp only [ha, ↓reduceIte]
          have h1 := allFin_eq_true_iff.mp hcardT4_b a
          have ha_f : (a == hIdx) = false := by simpa [bne] using ha
          dsimp only [hIdx] at ha_f
          simp only [ha_f, Bool.false_or] at h1
          rw [baseVarPred_findBaseVar_eq (Or.inl (eq_of_beq h1)),
              evenParityInt_tupleMask pts (inj_of_strictMono hinc)]
          dsimp only [hIdx, pts]
          rw [Int.neg_mul, Int.one_mul]
        · simp [Bool.eq_false_iff.mpr ha]
      rw [hT3, hT4]
      have hb6 : (fun i : Fin 6 => X0 (pts i)) = (fun i : Fin 6 =>
          if i.val == 0 then X0 (pts ⟨0, Nat.le_of_ble_eq_true rfl⟩)
          else if i.val == 1 then X0 (pts ⟨1, Nat.le_of_ble_eq_true rfl⟩)
          else if i.val == 2 then X0 (pts ⟨2, Nat.le_of_ble_eq_true rfl⟩)
          else if i.val == 3 then X0 (pts ⟨3, Nat.le_of_ble_eq_true rfl⟩)
          else if i.val == 4 then X0 (pts ⟨4, Nat.le_of_ble_eq_true rfl⟩)
          else X0 (pts ⟨5, Nat.le_of_ble_eq_true rfl⟩)) := by
        funext ⟨iv, hiv⟩
        have hc := _nat_lt6_cases hiv
        rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
      conv => lhs; arg 1; arg 2; arg 1; arg 2; rw [hb6]
      conv => lhs; arg 2; arg 1; arg 2; rw [hb6]
      conv => lhs; arg 2; arg 2; arg 1; arg 2; intro a; arg 2; intro c; arg 2; arg 2; rw [hb6]
      conv => lhs; arg 2; arg 2; arg 2; arg 1; arg 2; intro a; arg 2; arg 2; rw [hb6]
      conv => rhs; arg 3; rw [hb6]
      have hid := slotFlower6_identity hIdx (X0 (pts ⟨0, Nat.le_of_ble_eq_true rfl⟩)) (X0 (pts ⟨1, Nat.le_of_ble_eq_true rfl⟩))
        (X0 (pts ⟨2, Nat.le_of_ble_eq_true rfl⟩)) (X0 (pts ⟨3, Nat.le_of_ble_eq_true rfl⟩))
        (X0 (pts ⟨4, Nat.le_of_ble_eq_true rfl⟩)) (X0 (pts ⟨5, Nat.le_of_ble_eq_true rfl⟩))
      dsimp only at hid
      omega

/-- Any functional vanishing on all saturating stars of `F_{6+k}` and on the anchor variable `#40` vanishes on all 42 lifted base even subsets. -/
theorem evalPhys_base42_eq_zero (k : Nat)
    (D : (Fin (6 + k) → Bool) → Int)
    (hsatD : ∀ (w : Fin (6 + k + 1) → Nat),
      (∀ e ∈ starFlowerEdges w, 0 < e.2.2) →
      closedFormLHS k (minCutEntropy (starFlowerEdges w) (starFlowerBdyRegion (6 + k + 1))) =
        closedFormRHS k (minCutEntropy (starFlowerEdges w) (starFlowerBdyRegion (6 + k + 1))) →
      evalPhys D (fun X => Int.ofNat (minCutEntropy (starFlowerEdges w) (starFlowerBdyRegion (6 + k + 1)) X)) = 0)
    (hbell : ∀ u v : Fin (6 + k + 1), u ≠ v →
      evalPhys D (fun X => Int.ofNat (boolDist (X u) (X v))) = 0)
    (h40 : evalPhys D (evenParityInt (liftBasePred k (baseVarPred ⟨40, Nat.le_of_ble_eq_true rfl⟩))) = 0) :
    (∀ j : Fin 42, evalPhys D (evenParityInt (liftBasePred k (baseVarPred j))) = 0) ∧
    (∀ M0 : Fin 7 → Bool, cardBool M0 = 4 → evalPhys D (evenParityInt (liftBasePred k M0)) = 0) := by
  have evenParityInt_tupleMask {P r : Nat} (pts : Fin r → Fin P)
      (hinj : ∀ i j : Fin r, pts i = pts j → i = j)
      (mask : Fin r → Bool) (X : Fin P → Bool) :
      evenParityInt (tupleMask pts mask) X = slotEvenParityInt mask (fun i => X (pts i)) := by
    unfold evenParityInt evenParityNat slotEvenParityInt slotEvenParityNat
    rw [cardBool_tupleMask_and pts hinj mask X]
  have evalPhys_add {N : Nat} (D : (Fin N → Bool) → Int) (S1 S2 : (Fin (N + 1) → Bool) → Int) :
      evalPhys D (fun X => S1 X + S2 X) = evalPhys D S1 + evalPhys D S2 := by
    unfold evalPhys
    rw [sumBoolVec_congr (fun A => Int.mul_add (D A) (S1 (extendPhys A)) (S2 (extendPhys A)))]
    exact sumBoolVec_add _ _
  have evenParityInt_liftBasePred (k : Nat) (M0 : Fin 7 → Bool) (X : Fin (6 + k + 1) → Bool) :
      evenParityInt (liftBasePred k M0) X = evenParityInt M0 (fun q => X (liftBaseParty k q)) := by
    have h1 : liftBasePred k M0 = tupleMask (liftBaseParty k) M0 := by
      have hid : tupleMask (fun q : Fin 7 => q) M0 = M0 := by
        funext q; unfold tupleMask
        have hs : sumFin 7 (fun i : Fin 7 => if M0 i && (i == q) then 1 else 0) = if M0 q then 1 else 0 := by
          have hc : sumFin 7 (fun i : Fin 7 => if M0 i && (i == q) then 1 else 0) =
              sumFin 7 (fun i : Fin 7 => if i == q then (if M0 i then 1 else 0) else 0) := by
            apply sumFin_congr; intro i; cases M0 i <;> cases (i == q) <;> rfl
          rw [hc, sumFin_ite_eq q]
        rw [hs]; cases M0 q <;> rfl
      conv => lhs; rw [← hid]
      exact (tupleMask_liftBaseParty_eq_liftBasePred k (fun q => q) M0).symm
    rw [h1, evenParityInt_tupleMask (liftBaseParty k)
          (inj_of_strictMono (fun _ _ h => liftBaseParty_strictMono k h)) M0 X]
    rfl
  have starEntropy_tupleWeight_id7 (w0 : Fin 7 → Nat) (X0 : Fin 7 → Bool) :
      starEntropy (tupleWeight (fun q : Fin 7 => q) w0) X0 = starEntropy w0 X0 := by
    have hw : tupleWeight (fun q : Fin 7 => q) w0 = w0 := by
      funext p; unfold tupleWeight; exact sumFin_ite_eq p w0
    rw [hw]
  have baseSpecWeight_all_saturate_k0 :
      ∀ r : Fin 41,
        closedFormLHS 0 (starEntropy (baseSpecWeight r)) =
          closedFormRHS 0 (starEntropy (baseSpecWeight r)) := by
    decide +revert
  have evalPhys_zero {N : Nat} (D : (Fin N → Bool) → Int) :
      evalPhys D (fun _ => 0) = 0 := by
    have sumBoolVec_zero (N : Nat) : sumBoolVec N (fun _ => 0) = 0 := by
      induction N with
      | zero => rfl
      | succ n ih => simp [sumBoolVec, ih]
    unfold evalPhys
    rw [sumBoolVec_congr (fun _ => Int.mul_zero _)]
    exact sumBoolVec_zero N
  let vD : Fin 42 → Int := fun j => evalPhys D (evenParityInt (liftBasePred k (baseVarPred j)))
  have hrow0 : ∀ r : Fin 41, evalSparse42 vD (baseEqRow r) = 0 := by
    intro r
    let w0 := baseSpecWeight r
    let ptsK : Fin 7 → Fin (6 + k + 1) := liftBaseParty k
    have hinc0 : ∀ i j : Fin 7, i.val < j.val → i.val < j.val := fun _ _ h => h
    have hsat0 : closedFormLHS 0 (starEntropy (tupleWeight (fun q : Fin 7 => q) w0)) =
        closedFormRHS 0 (starEntropy (tupleWeight (fun q : Fin 7 => q) w0)) := by
      rw [show starEntropy (tupleWeight (fun q : Fin 7 => q) w0) = starEntropy w0 from
            funext (starEntropy_tupleWeight_id7 w0)]
      exact baseSpecWeight_all_saturate_k0 r
    rcases base_tupleStar_lift_saturates_closedForm k 7 (fun q => q) hinc0 w0 hsat0 with ⟨hpos, hsatK⟩
    have hD_star0 : evalPhys D (fun X => Int.ofNat (starEntropy (tupleWeight ptsK w0) X)) = 0 := by
      have hent : minCutEntropy (starFlowerEdges (tupleWeight ptsK w0)) (starFlowerBdyRegion (6 + k + 1)) =
          starEntropy (tupleWeight ptsK w0) :=
        funext (minCutEntropy_starFlowerEdges_eq _)
      rw [← hent]
      exact hsatD (tupleWeight ptsK w0) hpos hsatK
    have hstar_eq : ∀ X : Fin (6 + k + 1) → Bool,
        starEntropy (tupleWeight ptsK w0) X = starEntropy w0 (fun q => X (ptsK q)) := by
      intro X
      rw [starEntropy_tupleWeight ptsK w0 X, ← starEntropy_tupleWeight_id7 w0 (fun q => X (ptsK q)),
          starEntropy_tupleWeight (fun q => q) w0 (fun q => X (ptsK q))]
    have hpw : ∀ X : Fin (6 + k + 1) → Bool,
        baseSpecScale r * Int.ofNat (starEntropy (tupleWeight ptsK w0) X) +
          evalSparse42 (fun j => evenParityInt (liftBasePred k (baseVarPred j)) X) (baseEqRow r) =
        slotPairsSum 7 (basePairCoeff r) (fun q => X (ptsK q)) := by
      intro X
      rw [hstar_eq X]
      have hid := baseEqRow_pointwise_identity r (fun q => X (ptsK q))
      have hsp_eq : ∀ L : List (Fin 42 × Int),
          evalSparse42 (fun j => evenParityInt (liftBasePred k (baseVarPred j)) X) L =
            evalSparse42 (fun j => evenParityInt (baseVarPred j) (fun q => X (ptsK q))) L := by
        intro L; induction L with
        | nil => rfl
        | cons hd tl ih =>
          rcases hd with ⟨j, c⟩
          dsimp only [ptsK] at ih ⊢
          simp only [evalSparse42, evenParityInt_liftBasePred k (baseVarPred j) X, ih]
      rw [hsp_eq]
      exact hid
    have heval_sp : ∀ L : List (Fin 42 × Int),
        evalPhys D (fun X => evalSparse42 (fun j => evenParityInt (liftBasePred k (baseVarPred j)) X) L) =
          evalSparse42 vD L := by
      intro L; induction L with
      | nil => exact evalPhys_zero D
      | cons hd tl ih =>
        rcases hd with ⟨j, c⟩
        simp only [evalSparse42]
        rw [evalPhys_add, evalPhys_smul, ih]
    have heval := congrArg (evalPhys D) (funext hpw)
    rw [evalPhys_add, evalPhys_smul, hD_star0, Int.mul_zero, Int.zero_add,
        heval_sp, evalPhys_slotPairsSum_eq_zero D hbell ptsK (fun _ _ h => liftBaseParty_strictMono k h)] at heval
    exact heval
  have hall42 := base_system_unique_zero_of_anchor40_zero vD hrow0 h40
  refine ⟨hall42, ?_⟩
  intro M0 hcard4
  rw [← baseVarPred_findBaseVar_eq (Or.inl hcard4)]
  exact hall42 (findBaseVar M0)

/-! ## Section 5: Reduction of four-element subsets to the base set -/

/-! ### `partyRole` 4-Tuple Measure, Insertion/Deletion Combinators, and 39-Entry `Flower_5` Hop Table -/

def roleOrderKey (r : Fin 9) : Nat :=
  if r.val < 6 then r.val else if r.val == 8 then 8 else 6

def validPartyRolePair (r1 r2 : Fin 9) : Bool :=
  let k1 := roleOrderKey r1
  let k2 := roleOrderKey r2
  decide (k1 < k2) || (decide (k1 = 6) && decide (k2 = 6))

def validPartyRoleSig4 (sig : Fin 4 → Fin 9) : Bool :=
  validPartyRolePair (sig ⟨0, Nat.le_of_ble_eq_true rfl⟩) (sig ⟨1, Nat.le_of_ble_eq_true rfl⟩) &&
  validPartyRolePair (sig ⟨1, Nat.le_of_ble_eq_true rfl⟩) (sig ⟨2, Nat.le_of_ble_eq_true rfl⟩) &&
  validPartyRolePair (sig ⟨2, Nat.le_of_ble_eq_true rfl⟩) (sig ⟨3, Nat.le_of_ble_eq_true rfl⟩)

def isLadderRole (r : Fin 9) : Bool := r.val == 6 || r.val == 7

def sig4NumLadder (sig : Fin 4 → Fin 9) : Nat :=
  sumFin 4 (fun i => if isLadderRole (sig i) then 1 else 0)

def sig4HasRole1 (sig : Fin 4 → Fin 9) : Bool :=
  (sig ⟨0, Nat.le_of_ble_eq_true rfl⟩).val == 1 || (sig ⟨1, Nat.le_of_ble_eq_true rfl⟩).val == 1 ||
  (sig ⟨2, Nat.le_of_ble_eq_true rfl⟩).val == 1 || (sig ⟨3, Nat.le_of_ble_eq_true rfl⟩).val == 1

def sig4Measure (sig : Fin 4 → Fin 9) : Nat :=
  let nl := sig4NumLadder sig
  if nl == 0 then 0 else 2 * nl + (if sig4HasRole1 sig then 0 else 1)

def sigCode4 (sig : Fin 4 → Fin 9) : Nat :=
  (sig ⟨0, Nat.le_of_ble_eq_true rfl⟩).val * 729 + (sig ⟨1, Nat.le_of_ble_eq_true rfl⟩).val * 81 +
  (sig ⟨2, Nat.le_of_ble_eq_true rfl⟩).val * 9 + (sig ⟨3, Nat.le_of_ble_eq_true rfl⟩).val

/-- Lookup table of 39 five-arm weighted-star reduction rules for non-saturating ladder four-tuples. -/
def hopRuleK4 (code : Nat) : Nat × Nat :=
  match code with
  | 115 => (2, 2) | 124 => (2, 2) | 195 => (1, 1) | 204 => (1, 1) | 213 => (1, 0)
  | 295 => (1, 3) | 304 => (1, 1) | 305 => (1, 1) | 312 => (1, 1) | 314 => (1, 4)
  | 375 => (1, 1) | 376 => (2, 1) | 385 => (1, 1) | 393 => (1, 1) | 395 => (1, 1)
  | 474 => (1, 0) | 942 => (4, 2) | 1015 => (2, 1) | 1024 => (2, 1) | 1105 => (2, 1)
  | 1203 => (2, 1) | 1743 => (1, 0) | 1752 => (1, 4) | 1924 => (1, 0) | 1925 => (1, 0)
  | 2562 => (1, 0) | 2563 => (2, 0) | 2572 => (1, 0) | 2573 => (1, 0) | 2580 => (1, 0)
  | 2653 => (1, 0) | 2654 => (1, 0) | 2661 => (1, 4) | 2663 => (1, 4) | 3382 => (1, 0)
  | 3383 => (1, 0) | 4200 => (1, 0) | 4273 => (1, 0) | 4274 => (1, 0) | _ => (0, 0)

private theorem insPos4_lt {a0 a1 a2 a3 b : Nat} :
    (if a0 < b then 1 else 0) + (if a1 < b then 1 else 0) +
    (if a2 < b then 1 else 0) + (if a3 < b then 1 else 0) < 5 := by
  have h : ∀ (x y : Nat), (if x < y then 1 else 0) ≤ 1 := fun x y => by split <;> decide
  have h0 := h a0 b; have h1 := h a1 b; have h2 := h a2 b; have h3 := h a3 b
  omega

def insPos4 (v : Fin 4 → Nat) (b : Nat) : Fin 5 :=
  ⟨(if v ⟨0, Nat.le_of_ble_eq_true rfl⟩ < b then 1 else 0) +
   (if v ⟨1, Nat.le_of_ble_eq_true rfl⟩ < b then 1 else 0) +
   (if v ⟨2, Nat.le_of_ble_eq_true rfl⟩ < b then 1 else 0) +
   (if v ⟨3, Nat.le_of_ble_eq_true rfl⟩ < b then 1 else 0),
   insPos4_lt⟩

def insertTuple4 {α : Type} (f : Fin 4 → α) (pos : Fin 5) (x : α) (j : Fin 5) : α :=
  if hlt : j.val < pos.val then f ⟨j.val, by omega⟩
  else if j.val = pos.val then x
  else f ⟨j.val - 1, by omega⟩

def dropTuple5 {α : Type} (g : Fin 5 → α) (dropIdx : Fin 5) (i : Fin 4) : α :=
  if i.val < dropIdx.val then g ⟨i.val, by omega⟩
  else g ⟨i.val + 1, by omega⟩

/-- Checks that every non-base, non-saturating four-tuple role signature is reduced by `hopRuleK4`. -/
private def checkHopRuleK4Sig (sig : Fin 4 → Fin 9) : Bool :=
  if sig4Measure sig == 0 then true
  else if evalPartyRoleStar 4 sig (fun _ => 1) == 0 then true
  else
    let bh := hopRuleK4 (sigCode4 sig)
    let bRole := bh.1
    let hVal := bh.2
    let pos := insPos4 (fun i => (sig i).val) bRole
    let bFin9 : Fin 9 := ⟨bRole % 9, Nat.mod_lt _ (by decide)⟩
    let hFin5 : Fin 5 := ⟨hVal % 5, Nat.mod_lt _ (by decide)⟩
    let sig5 := insertTuple4 sig pos bFin9
    ((bRole == 1 || bRole == 2 || bRole == 4) &&
     decide (hVal < 5) &&
     allFin 4 (fun i => (sig i).val != bRole) &&
     (evalPartyRoleStar 5 sig5 (flower5SlotW hFin5) == 0) &&
     allFin 5 (fun q =>
       (q == pos) ||
       decide (sig4Measure (dropTuple5 sig5 q) < sig4Measure sig) ||
       (evalPartyRoleStar 4 (dropTuple5 sig5 q) (fun _ => 1) == 0)))

private def checkHopRuleK4One (r0 r1 r2 r3 : Fin 9) : Bool :=
  checkHopRuleK4Sig (fun i =>
    if i.val == 0 then r0 else if i.val == 1 then r1 else if i.val == 2 then r2 else r3)

/-- Under the hypotheses of Section 4, `D` vanishes on `evenParityInt` for every four-element subset of `Fin (6 + k + 1)`. -/
theorem evalPhys_tupleK4_all_eq_zero (k : Nat)
    (D : (Fin (6 + k) → Bool) → Int)
    (hsatD : ∀ (w : Fin (6 + k + 1) → Nat),
      (∀ e ∈ starFlowerEdges w, 0 < e.2.2) →
      closedFormLHS k (minCutEntropy (starFlowerEdges w) (starFlowerBdyRegion (6 + k + 1))) =
        closedFormRHS k (minCutEntropy (starFlowerEdges w) (starFlowerBdyRegion (6 + k + 1))) →
      evalPhys D (fun X => Int.ofNat (minCutEntropy (starFlowerEdges w) (starFlowerBdyRegion (6 + k + 1)) X)) = 0)
    (hbell : ∀ u v : Fin (6 + k + 1), u ≠ v →
      evalPhys D (fun X => Int.ofNat (boolDist (X u) (X v))) = 0)
    (hbase4 : ∀ M0 : Fin 7 → Bool, cardBool M0 = 4 → evalPhys D (evenParityInt (liftBasePred k M0)) = 0) :
    ∀ (pts : Fin 4 → Fin (6 + k + 1)),
      (∀ i j : Fin 4, i.val < j.val → (pts i).val < (pts j).val) →
      evalPhys D (evenParityInt (tupleMask pts (fun _ => true))) = 0 := by
  have evenParityInt_tupleMask {P r : Nat} (pts : Fin r → Fin P)
      (hinj : ∀ i j : Fin r, pts i = pts j → i = j)
      (mask : Fin r → Bool) (X : Fin P → Bool) :
      evenParityInt (tupleMask pts mask) X = slotEvenParityInt mask (fun i => X (pts i)) := by
    unfold evenParityInt evenParityNat slotEvenParityInt slotEvenParityNat
    rw [cardBool_tupleMask_and pts hinj mask X]
  have evalPhys_add {N : Nat} (D : (Fin N → Bool) → Int) (S1 S2 : (Fin (N + 1) → Bool) → Int) :
      evalPhys D (fun X => S1 X + S2 X) = evalPhys D S1 + evalPhys D S2 := by
    unfold evalPhys
    rw [sumBoolVec_congr (fun A => Int.mul_add (D A) (S1 (extendPhys A)) (S2 (extendPhys A)))]
    exact sumBoolVec_add _ _
  have evalPhys_tupleK4_zero_of_evalPartyRole_zero (k : Nat)
      (D : (Fin (6 + k) → Bool) → Int)
      (hsatD : ∀ (w : Fin (6 + k + 1) → Nat),
        (∀ e ∈ starFlowerEdges w, 0 < e.2.2) →
        closedFormLHS k (minCutEntropy (starFlowerEdges w) (starFlowerBdyRegion (6 + k + 1))) =
          closedFormRHS k (minCutEntropy (starFlowerEdges w) (starFlowerBdyRegion (6 + k + 1))) →
        evalPhys D (fun X => Int.ofNat (minCutEntropy (starFlowerEdges w) (starFlowerBdyRegion (6 + k + 1)) X)) = 0)
      (hbell : ∀ u v : Fin (6 + k + 1), u ≠ v →
        evalPhys D (fun X => Int.ofNat (boolDist (X u) (X v))) = 0)
      (pts : Fin 4 → Fin (6 + k + 1))
      (hinc : ∀ i j : Fin 4, i.val < j.val → (pts i).val < (pts j).val)
      (heval0 : evalPartyRoleStar 4 (fun i => partyRole k (pts i)) (fun _ => 1) = 0) :
      evalPhys D (evenParityInt (tupleMask pts (fun _ => true))) = 0 := by
    rcases tupleStar_saturates_of_evalPartyRoleStar_eq_zero k 4 pts hinc (fun _ => 1) heval0 with ⟨hpos, hsat⟩
    have hD_star0 : evalPhys D (fun X => Int.ofNat (starEntropy (tupleWeight pts (fun _ => 1)) X)) = 0 := by
      have hent : minCutEntropy (starFlowerEdges (tupleWeight pts (fun _ => 1))) (starFlowerBdyRegion (6 + k + 1)) =
          starEntropy (tupleWeight pts (fun _ => 1)) :=
        funext (minCutEntropy_starFlowerEdges_eq _)
      rw [← hent]; exact hsatD _ hpos hsat
    have hpw : ∀ X : Fin (6 + k + 1) → Bool,
        2 * Int.ofNat (starEntropy (tupleWeight pts (fun _ => 1)) X) +
          evenParityInt (tupleMask pts (fun _ => true)) X =
        slotPairsSum 4 (fun _ _ => 1) (fun i => X (pts i)) := by
      intro X
      rw [starEntropy_tupleWeight pts (fun _ => 1) X,
          evenParityInt_tupleMask pts (inj_of_strictMono hinc) (fun _ => true) X]
      have hb : (fun i : Fin 4 => X (pts i)) = (fun i : Fin 4 =>
          if i.val == 0 then X (pts ⟨0, Nat.le_of_ble_eq_true rfl⟩)
          else if i.val == 1 then X (pts ⟨1, Nat.le_of_ble_eq_true rfl⟩)
          else if i.val == 2 then X (pts ⟨2, Nat.le_of_ble_eq_true rfl⟩)
          else X (pts ⟨3, Nat.le_of_ble_eq_true rfl⟩)) := by
        funext ⟨iv, hiv⟩
        have hc := _nat_lt4_cases hiv
        rcases hc with rfl | rfl | rfl | rfl <;> rfl
      conv => lhs; arg 1; arg 2; arg 1; arg 2; rw [hb]
      conv => lhs; arg 2; arg 2; rw [hb]
      conv => rhs; arg 3; rw [hb]
      have hid := slotK4_identity (X (pts ⟨0, Nat.le_of_ble_eq_true rfl⟩)) (X (pts ⟨1, Nat.le_of_ble_eq_true rfl⟩))
                                  (X (pts ⟨2, Nat.le_of_ble_eq_true rfl⟩)) (X (pts ⟨3, Nat.le_of_ble_eq_true rfl⟩))
      dsimp only at hid
      omega
    have heval := congrArg (evalPhys D) (funext hpw)
    rw [evalPhys_add, evalPhys_smul, hD_star0, Int.mul_zero, Int.zero_add,
        evalPhys_slotPairsSum_eq_zero D hbell pts hinc] at heval
    exact heval
  have checkHopRuleK4_all :
      allFin 9 (fun r0 =>
        allFin 9 (fun r1 =>
          if validPartyRolePair r0 r1 then
            allFin 9 (fun r2 =>
              if validPartyRolePair r1 r2 then
                allFin 9 (fun r3 =>
                  if validPartyRolePair r2 r3 then checkHopRuleK4One r0 r1 r2 r3
                  else true)
              else true)
          else true)) = true := by
    decide +revert
  have dropTuple5_insertTuple4_self {α : Type} (f : Fin 4 → α) (pos : Fin 5) (x : α) :
      dropTuple5 (insertTuple4 f pos x) pos = f := by
    funext ⟨iv, hiv⟩
    unfold dropTuple5 insertTuple4
    by_cases hlt : iv < pos.val
    · simp [hlt]
    · have hgt : ¬ (iv + 1 < pos.val) ∧ (iv + 1 ≠ pos.val) := by omega
      simp [hlt, hgt.1, hgt.2]
  have validPartyRolePair_of_lt (k : Nat) {p q : Fin (6 + k + 1)} (hlt : p.val < q.val) :
      validPartyRolePair (partyRole k p) (partyRole k q) = true := by
    have partyRole_val_eq (k : Nat) (p : Fin (6 + k + 1)) :
        (partyRole k p).val =
          if p.val < 6 then p.val
          else if p.val = 6 + k then 8
          else if (p.val - 6) % 2 = 0 then 6
          else 7 := by
      rcases p with ⟨pv, hpv⟩; unfold partyRole finOfNat9; dsimp only
      by_cases h1 : pv < 6
      · simp only [h1, ↓reduceDIte, ↓reduceIte]
      · simp only [h1, ↓reduceDIte, ↓reduceIte]
        by_cases h2 : pv = 6 + k
        · simp only [h2, ↓reduceIte]; rfl
        · simp only [h2, ↓reduceIte]
          by_cases h3 : (pv - 6) % 2 = 0 <;> (simp only [h3, ↓reduceIte]; rfl)
    unfold validPartyRolePair roleOrderKey
    rw [partyRole_val_eq k p, partyRole_val_eq k q]
    rcases p with ⟨pv, hpv⟩; rcases q with ⟨qv, hqv⟩
    dsimp only at hlt ⊢
    by_cases hp6 : pv < 6
    · simp only [hp6, ↓reduceIte]
      by_cases hq6 : qv < 6
      · simp [hq6, hlt]
      · simp only [hq6, ↓reduceIte]
        by_cases hqO : qv = 6 + k
        · simp only [hqO, ↓reduceIte]; simp; omega
        · simp only [hqO, ↓reduceIte]
          by_cases hev : (qv - 6) % 2 = 0 <;> (simp only [hev, ↓reduceIte]; simp; omega)
    · simp only [hp6, ↓reduceIte]
      have hq6 : ¬ (qv < 6) := by omega
      have hpO : pv ≠ 6 + k := by omega
      simp only [hq6, hpO, ↓reduceIte]
      by_cases hqO : qv = 6 + k
      · simp only [hqO, ↓reduceIte]
        by_cases hevp : (pv - 6) % 2 = 0 <;> (simp only [hevp, ↓reduceIte]; decide)
      · simp only [hqO, ↓reduceIte]
        by_cases hevp : (pv - 6) % 2 = 0 <;> by_cases hevq : (qv - 6) % 2 = 0 <;>
          (simp only [hevp, hevq, ↓reduceIte]; decide)
  have partyRole_val_eq (k : Nat) (p : Fin (6 + k + 1)) :
      (partyRole k p).val =
        if p.val < 6 then p.val
        else if p.val = 6 + k then 8
        else if (p.val - 6) % 2 = 0 then 6
        else 7 := by
    rcases p with ⟨pv, hpv⟩; unfold partyRole finOfNat9; dsimp only
    by_cases h1 : pv < 6
    · simp only [h1, ↓reduceDIte, ↓reduceIte]
    · simp only [h1, ↓reduceDIte, ↓reduceIte]
      by_cases h2 : pv = 6 + k
      · simp only [h2, ↓reduceIte]; rfl
      · simp only [h2, ↓reduceIte]
        by_cases h3 : (pv - 6) % 2 = 0 <;> (simp only [h3, ↓reduceIte]; rfl)
  have evalPhys_sumFinW {N m : Nat} (D : (Fin N → Bool) → Int)
      (F : Fin m → (Fin (N + 1) → Bool) → Int) :
      evalPhys D (fun X => sumFinW m (fun i => F i X)) =
        sumFinW m (fun i => evalPhys D (F i)) := by
    have evalPhys_zero {N : Nat} (D : (Fin N → Bool) → Int) :
        evalPhys D (fun _ => 0) = 0 := by
      have sumBoolVec_zero (N : Nat) : sumBoolVec N (fun _ => 0) = 0 := by
        induction N with
        | zero => rfl
        | succ n ih => simp [sumBoolVec, ih]
      unfold evalPhys
      rw [sumBoolVec_congr (fun _ => Int.mul_zero _)]
      exact sumBoolVec_zero N
    induction m with
    | zero => exact evalPhys_zero D
    | succ n ih =>
      simp only [sumFinW]
      rw [evalPhys_add, ih (fun i => F i.castSucc)]
  suffices hby_meas : ∀ (m : Nat) (pts : Fin 4 → Fin (6 + k + 1)),
      (∀ i j : Fin 4, i.val < j.val → (pts i).val < (pts j).val) →
      sig4Measure (fun i => partyRole k (pts i)) ≤ m →
      evalPhys D (evenParityInt (tupleMask pts (fun _ => true))) = 0 by
    intro pts hinc
    exact hby_meas (sig4Measure (fun i => partyRole k (pts i))) pts hinc (Nat.le_refl _)
  intro m
  induction m with
  | zero =>
    intro pts hinc hle0
    let sig : Fin 4 → Fin 9 := fun i => partyRole k (pts i)
    have hm0 : sig4Measure sig = 0 := Nat.eq_zero_of_le_zero hle0
    have hnl0 : sig4NumLadder sig = 0 := by
      unfold sig4Measure at hm0
      by_cases hnl : sig4NumLadder sig = 0
      · exact hnl
      · simp [hnl] at hm0; omega
    let pts0 : Fin 4 → Fin 7 := fun i => baseRepOfPartyRole (sig i)
    have hpts_lift : ∀ i : Fin 4, pts i = liftBaseParty k (pts0 i) := by
      intro i
      have hnot_lad : isLadderRole (sig i) = false := by
        by_cases htr : isLadderRole (sig i) = true
        · exfalso
          have hle_sum : ∀ (n : Nat) (f : Fin n → Nat) (x : Fin n), f x ≤ sumFin n f := by
            intro n; induction n with
            | zero => intro _ x; exact Fin.elim0 x
            | succ n' ihn =>
              intro f x; simp only [sumFin]; refine Fin.lastCases ?_ ?_ x
              · omega
              · intro j; have := ihn (fun k => f k.castSucc) j; omega
          have hle_s := hle_sum 4 (fun j => if isLadderRole (sig j) then 1 else 0) i
          change (if isLadderRole (sig i) then 1 else 0) ≤ sig4NumLadder sig at hle_s
          simp only [htr, ↓reduceIte, hnl0] at hle_s; omega
        · exact Bool.eq_false_iff.mpr htr
      dsimp only [pts0, sig] at hnot_lad ⊢
      rcases hptsi : pts i with ⟨pv, hpv⟩
      rw [hptsi] at hnot_lad
      unfold partyRole isLadderRole at hnot_lad
      unfold partyRole baseRepOfPartyRole liftBaseParty
      dsimp only at hnot_lad ⊢
      by_cases h6 : pv < 6
      · apply Fin.ext; simp [h6]
      · simp only [h6, ↓reduceDIte] at hnot_lad ⊢
        by_cases hO : pv = 6 + k
        · subst hO
          simp only [↓reduceIte]
          apply Fin.ext; rfl
        · simp only [hO, ↓reduceIte] at hnot_lad
          by_cases hev : (pv - 6) % 2 = 0 <;>
            (simp only [hev, ↓reduceIte] at hnot_lad; cases hnot_lad)
    have hinj0 : ∀ i j : Fin 4, pts0 i = pts0 j → i = j := by
      intro i j heq
      apply inj_of_strictMono hinc
      rw [hpts_lift i, hpts_lift j, heq]
    have hcard4 : cardBool (tupleMask pts0 (fun _ => true)) = 4 := by
      have hc := cardBool_tupleMask_and pts0 hinj0 (fun _ => true) (fun _ => true)
      have hallt : (fun p => tupleMask pts0 (fun _ => true) p && true) = tupleMask pts0 (fun _ => true) := by
        funext p; simp
      rw [hallt] at hc; rw [hc]; decide
    have hmask_eq : tupleMask pts (fun _ => true) = liftBasePred k (tupleMask pts0 (fun _ => true)) := by
      rw [show pts = (fun i => liftBaseParty k (pts0 i)) from funext hpts_lift]
      exact tupleMask_liftBaseParty_eq_liftBasePred k pts0 (fun _ => true)
    rw [hmask_eq]
    exact hbase4 (tupleMask pts0 (fun _ => true)) hcard4
  | succ m' ih =>
    intro pts hinc hle
    let sig : Fin 4 → Fin 9 := fun i => partyRole k (pts i)
    by_cases hm_le : sig4Measure sig ≤ m'
    · exact ih pts hinc hm_le
    · have hm_pos : 0 < sig4Measure sig := by omega
      by_cases heval0 : evalPartyRoleStar 4 sig (fun _ => 1) = 0
      · exact evalPhys_tupleK4_zero_of_evalPartyRole_zero k D hsatD hbell pts hinc heval0
      · let r0 := sig ⟨0, Nat.le_of_ble_eq_true rfl⟩
        let r1 := sig ⟨1, Nat.le_of_ble_eq_true rfl⟩
        let r2 := sig ⟨2, Nat.le_of_ble_eq_true rfl⟩
        let r3 := sig ⟨3, Nat.le_of_ble_eq_true rfl⟩
        have hv01 : validPartyRolePair r0 r1 = true := validPartyRolePair_of_lt k (hinc ⟨0, Nat.le_of_ble_eq_true rfl⟩ ⟨1, Nat.le_of_ble_eq_true rfl⟩ (by decide))
        have hv12 : validPartyRolePair r1 r2 = true := validPartyRolePair_of_lt k (hinc ⟨1, Nat.le_of_ble_eq_true rfl⟩ ⟨2, Nat.le_of_ble_eq_true rfl⟩ (by decide))
        have hv23 : validPartyRolePair r2 r3 = true := validPartyRolePair_of_lt k (hinc ⟨2, Nat.le_of_ble_eq_true rfl⟩ ⟨3, Nat.le_of_ble_eq_true rfl⟩ (by decide))
        have hc0 := allFin_eq_true_iff.mp checkHopRuleK4_all r0
        have hc1 := allFin_eq_true_iff.mp hc0 r1
        rw [hv01] at hc1; simp only [↓reduceIte] at hc1
        have hc2 := allFin_eq_true_iff.mp hc1 r2
        rw [hv12] at hc2; simp only [↓reduceIte] at hc2
        have hc3 := allFin_eq_true_iff.mp hc2 r3
        rw [hv23] at hc3; simp only [↓reduceIte] at hc3
        have hsig_eta : (fun i : Fin 4 =>
            if i.val == 0 then r0 else if i.val == 1 then r1 else if i.val == 2 then r2 else r3) = sig := by
          funext ⟨iv, hiv⟩
          have h4 := _nat_lt4_cases hiv
          rcases h4 with rfl | rfl | rfl | rfl <;> rfl
        unfold checkHopRuleK4One at hc3
        rw [hsig_eta] at hc3
        unfold checkHopRuleK4Sig at hc3
        have hm_neb : (sig4Measure sig == 0) = false := beq_false_of_ne (by omega)
        have hev_neb : (evalPartyRoleStar 4 sig (fun _ => 1) == 0) = false := beq_false_of_ne heval0
        rw [hm_neb, hev_neb] at hc3
        simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hc3
        rcases hc3 with ⟨⟨⟨⟨hb124, hh_lt5_b⟩, hnot_b⟩, hfl5_b⟩, hall_drops⟩
        let bRole := (hopRuleK4 (sigCode4 sig)).1
        let hVal := (hopRuleK4 (sigCode4 sig)).2
        have hb_lt6 : bRole < 6 := by
          rcases Bool.or_eq_true_iff.mp hb124 with h12 | h4
          · rcases Bool.or_eq_true_iff.mp h12 with h1 | h2
            · have := eq_of_beq h1; omega
            · have := eq_of_beq h2; omega
          · have := eq_of_beq h4; omega
        have hh_lt5 : hVal < 5 := of_decide_eq_true hh_lt5_b
        let bParty : Fin (6 + k + 1) := ⟨bRole, by omega⟩
        let hIdx : Fin 5 := ⟨hVal, hh_lt5⟩
        have hb_role : partyRole k bParty = ⟨bRole % 9, Nat.mod_lt _ (by decide)⟩ := by
          unfold partyRole bParty; simp [hb_lt6]; omega
        have hh_mod : (⟨hVal % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5) = hIdx := by
          apply Fin.ext; dsimp [hIdx]; omega
        have hlt_iff : ∀ i : Fin 4, ((pts i).val < bRole) ↔ ((sig i).val < bRole) := by
          intro i; dsimp only [sig]; rw [partyRole_val_eq k (pts i)]
          by_cases h6 : (pts i).val < 6
          · simp only [h6, ↓reduceIte]
          · simp only [h6, ↓reduceIte]
            by_cases hO : (pts i).val = 6 + k
            · simp only [hO, ↓reduceIte]; omega
            · simp only [hO, ↓reduceIte]
              by_cases hev : ((pts i).val - 6) % 2 = 0 <;> (simp only [hev, ↓reduceIte]; omega)
        have hpos_eq : insPos4 (fun i => (pts i).val) bRole = insPos4 (fun i => (sig i).val) bRole := by
          unfold insPos4; apply Fin.ext; dsimp only
          simp only [hlt_iff]
        let pos := insPos4 (fun i => (sig i).val) bRole
        let pts5 : Fin 5 → Fin (6 + k + 1) := insertTuple4 pts pos bParty
        have hpts_ne_b : ∀ i : Fin 4, (pts i).val ≠ bRole := by
          intro i hv
          have hnb := allFin_eq_true_iff.mp hnot_b i
          have hsr : (sig i).val = bRole := by
            dsimp only [sig]; unfold partyRole; simp [hv, hb_lt6]
          simp [hsr] at hnb
          exact hnb rfl
        have hinc5 : ∀ i j : Fin 5, i.val < j.val → (pts5 i).val < (pts5 j).val := by
          let f4_0 : Fin 4 := ⟨0, Nat.le_of_ble_eq_true rfl⟩
          let f4_1 : Fin 4 := ⟨1, Nat.le_of_ble_eq_true rfl⟩
          let f4_2 : Fin 4 := ⟨2, Nat.le_of_ble_eq_true rfl⟩
          let f4_3 : Fin 4 := ⟨3, Nat.le_of_ble_eq_true rfl⟩
          have hp01 := hinc f4_0 f4_1 (by decide)
          have hp12 := hinc f4_1 f4_2 (by decide)
          have hp23 := hinc f4_2 f4_3 (by decide)
          have hn0 := hpts_ne_b f4_0
          have hn1 := hpts_ne_b f4_1
          have hn2 := hpts_ne_b f4_2
          have hn3 := hpts_ne_b f4_3
          have hpeq : pos.val = (insPos4 (fun i => (pts i).val) bRole).val := congrArg Fin.val hpos_eq.symm
          unfold insPos4 at hpeq; dsimp only [f4_0, f4_1, f4_2, f4_3] at hpeq hp01 hp12 hp23 hn0 hn1 hn2 hn3
          have hall_ord :
              (pos.val = 0 → bRole < (pts f4_0).val) ∧
              (pos.val = 1 → (pts f4_0).val < bRole ∧ bRole < (pts f4_1).val) ∧
              (pos.val = 2 → (pts f4_1).val < bRole ∧ bRole < (pts f4_2).val) ∧
              (pos.val = 3 → (pts f4_2).val < bRole ∧ bRole < (pts f4_3).val) ∧
              (pos.val = 4 → (pts f4_3).val < bRole) := by
            dsimp only [f4_0, f4_1, f4_2, f4_3]
            have hgt_of_nlt : ∀ {x : Nat}, ¬ (x < bRole) → x ≠ bRole → bRole < x :=
              fun hnl hne => Nat.lt_of_le_of_ne (Nat.le_of_not_lt hnl) hne.symm
            by_cases c0 : (pts ⟨0, Nat.le_of_ble_eq_true rfl⟩).val < bRole
            · by_cases c1 : (pts ⟨1, Nat.le_of_ble_eq_true rfl⟩).val < bRole
              · by_cases c2 : (pts ⟨2, Nat.le_of_ble_eq_true rfl⟩).val < bRole
                · by_cases c3 : (pts ⟨3, Nat.le_of_ble_eq_true rfl⟩).val < bRole
                  · simp only [c0, c1, c2, c3, ↓reduceIte] at hpeq
                    exact ⟨fun h => absurd (hpeq.symm.trans h) (by decide), fun h => absurd (hpeq.symm.trans h) (by decide),
                           fun h => absurd (hpeq.symm.trans h) (by decide), fun h => absurd (hpeq.symm.trans h) (by decide), fun _ => c3⟩
                  · simp only [c0, c1, c2, c3, ↓reduceIte] at hpeq
                    exact ⟨fun h => absurd (hpeq.symm.trans h) (by decide), fun h => absurd (hpeq.symm.trans h) (by decide),
                           fun h => absurd (hpeq.symm.trans h) (by decide), fun _ => ⟨c2, hgt_of_nlt c3 hn3⟩,
                           fun h => absurd (hpeq.symm.trans h) (by decide)⟩
                · have c3 : ¬ ((pts ⟨3, Nat.le_of_ble_eq_true rfl⟩).val < bRole) := fun h => c2 (Nat.lt_trans hp23 h)
                  simp only [c0, c1, c2, c3, ↓reduceIte] at hpeq
                  exact ⟨fun h => absurd (hpeq.symm.trans h) (by decide), fun h => absurd (hpeq.symm.trans h) (by decide),
                         fun _ => ⟨c1, hgt_of_nlt c2 hn2⟩, fun h => absurd (hpeq.symm.trans h) (by decide),
                         fun h => absurd (hpeq.symm.trans h) (by decide)⟩
              · have c2 : ¬ ((pts ⟨2, Nat.le_of_ble_eq_true rfl⟩).val < bRole) := fun h => c1 (Nat.lt_trans hp12 h)
                have c3 : ¬ ((pts ⟨3, Nat.le_of_ble_eq_true rfl⟩).val < bRole) := fun h => c2 (Nat.lt_trans hp23 h)
                simp only [c0, c1, c2, c3, ↓reduceIte] at hpeq
                exact ⟨fun h => absurd (hpeq.symm.trans h) (by decide), fun _ => ⟨c0, hgt_of_nlt c1 hn1⟩,
                       fun h => absurd (hpeq.symm.trans h) (by decide), fun h => absurd (hpeq.symm.trans h) (by decide),
                       fun h => absurd (hpeq.symm.trans h) (by decide)⟩
            · have c1 : ¬ ((pts ⟨1, Nat.le_of_ble_eq_true rfl⟩).val < bRole) := fun h => c0 (Nat.lt_trans hp01 h)
              have c2 : ¬ ((pts ⟨2, Nat.le_of_ble_eq_true rfl⟩).val < bRole) := fun h => c1 (Nat.lt_trans hp12 h)
              have c3 : ¬ ((pts ⟨3, Nat.le_of_ble_eq_true rfl⟩).val < bRole) := fun h => c2 (Nat.lt_trans hp23 h)
              simp only [c0, c1, c2, c3, ↓reduceIte] at hpeq
              exact ⟨fun _ => hgt_of_nlt c0 hn0, fun h => absurd (hpeq.symm.trans h) (by decide),
                     fun h => absurd (hpeq.symm.trans h) (by decide), fun h => absurd (hpeq.symm.trans h) (by decide),
                     fun h => absurd (hpeq.symm.trans h) (by decide)⟩
          have hstep5 : ∀ k4 : Fin 4, (pts5 ⟨k4.val, Nat.lt_succ_of_lt k4.isLt⟩).val <
              (pts5 ⟨k4.val + 1, Nat.succ_lt_succ k4.isLt⟩).val := by
            rcases pos with ⟨pv, hpv⟩
            rcases _nat_lt5_cases hpv with rfl | rfl | rfl | rfl | rfl <;>
              (intro ⟨kv, hkv⟩; rcases _nat_lt4_cases hkv with rfl | rfl | rfl | rfl <;>
                dsimp only [pts5, insertTuple4, bParty, f4_0, f4_1, f4_2, f4_3] at hall_ord hp01 hp12 hp23 ⊢)
            · exact hall_ord.1 rfl
            · exact hp01
            · exact hp12
            · exact hp23
            · exact (hall_ord.2.1 rfl).1
            · exact (hall_ord.2.1 rfl).2
            · exact hp12
            · exact hp23
            · exact hp01
            · exact (hall_ord.2.2.1 rfl).1
            · exact (hall_ord.2.2.1 rfl).2
            · exact hp23
            · exact hp01
            · exact hp12
            · exact (hall_ord.2.2.2.1 rfl).1
            · exact (hall_ord.2.2.2.1 rfl).2
            · exact hp01
            · exact hp12
            · exact hp23
            · exact hall_ord.2.2.2.2 rfl
          have s01 := hstep5 f4_0
          have s12 := hstep5 f4_1
          have s23 := hstep5 f4_2
          have s34 := hstep5 f4_3
          have s02 := Nat.lt_trans s01 s12
          have s03 := Nat.lt_trans s02 s23
          have s04 := Nat.lt_trans s03 s34
          have s13 := Nat.lt_trans s12 s23
          have s14 := Nat.lt_trans s13 s34
          have s24 := Nat.lt_trans s23 s34
          intro ⟨iv, hiv⟩ ⟨jv, hjv⟩ hij; dsimp only at hij
          rcases _nat_lt5_cases hiv with rfl | rfl | rfl | rfl | rfl <;>
          rcases _nat_lt5_cases hjv with rfl | rfl | rfl | rfl | rfl
          · exact absurd hij (by decide)
          · exact s01
          · exact s02
          · exact s03
          · exact s04
          · exact absurd hij (by decide)
          · exact absurd hij (by decide)
          · exact s12
          · exact s13
          · exact s14
          · exact absurd hij (by decide)
          · exact absurd hij (by decide)
          · exact absurd hij (by decide)
          · exact s23
          · exact s24
          · exact absurd hij (by decide)
          · exact absurd hij (by decide)
          · exact absurd hij (by decide)
          · exact absurd hij (by decide)
          · exact s34
          · exact absurd hij (by decide)
          · exact absurd hij (by decide)
          · exact absurd hij (by decide)
          · exact absurd hij (by decide)
          · exact absurd hij (by decide)
        have hsig5_eq : (fun j : Fin 5 => partyRole k (pts5 j)) =
            insertTuple4 sig pos ⟨bRole % 9, Nat.mod_lt _ (by decide)⟩ := by
          funext j; dsimp only [pts5]; unfold insertTuple4
          by_cases h1 : j.val < pos.val
          · simp [h1, sig]
          · simp only [h1, ↓reduceDIte]
            by_cases h2 : j.val = pos.val
            · simp [h2, hb_role]
            · simp [h2, sig]
        have hfl5_zero : evalPartyRoleStar 5 (fun j => partyRole k (pts5 j)) (flower5SlotW hIdx) = 0 := by
          rw [hsig5_eq, ← hh_mod]; exact eq_of_beq hfl5_b
        rcases tupleStar_saturates_of_evalPartyRoleStar_eq_zero k 5 pts5 hinc5 (flower5SlotW hIdx) hfl5_zero with
          ⟨hpos5, hsat5⟩
        have hD_fl5 : evalPhys D (fun X => Int.ofNat (starEntropy (tupleWeight pts5 (flower5SlotW hIdx)) X)) = 0 := by
          have hent : minCutEntropy (starFlowerEdges (tupleWeight pts5 (flower5SlotW hIdx))) (starFlowerBdyRegion (6 + k + 1)) =
              starEntropy (tupleWeight pts5 (flower5SlotW hIdx)) :=
            funext (minCutEntropy_starFlowerEdges_eq _)
          rw [← hent]; exact hsatD _ hpos5 hsat5
        have hfl5_pw : ∀ X : Fin (6 + k + 1) → Bool,
            4 * Int.ofNat (starEntropy (tupleWeight pts5 (flower5SlotW hIdx)) X) +
              sumFinW 5 (fun q => (if q == hIdx then (-1 : Int) else 1) *
                                  evenParityInt (tupleMask pts5 (fun t => t != q)) X) =
            slotPairsSum 5 (fun i j => if i == hIdx || j == hIdx then 3 else 1) (fun i => X (pts5 i)) := by
          intro X
          rw [starEntropy_tupleWeight pts5 (flower5SlotW hIdx) X]
          have hsum_ep : sumFinW 5 (fun q => (if q == hIdx then (-1 : Int) else 1) *
                                             evenParityInt (tupleMask pts5 (fun t => t != q)) X) =
              sumFinW 5 (fun q => (if q == hIdx then (-1 : Int) else 1) *
                                  slotEvenParityInt (fun t => t != q) (fun i => X (pts5 i))) := by
            apply sumFinW_congr; intro q
            rw [evenParityInt_tupleMask pts5 (inj_of_strictMono hinc5) (fun t => t != q) X]
          rw [hsum_ep]
          have hb5 : (fun i : Fin 5 => X (pts5 i)) = (fun i : Fin 5 =>
              if i.val == 0 then X (pts5 ⟨0, Nat.le_of_ble_eq_true rfl⟩)
              else if i.val == 1 then X (pts5 ⟨1, Nat.le_of_ble_eq_true rfl⟩)
              else if i.val == 2 then X (pts5 ⟨2, Nat.le_of_ble_eq_true rfl⟩)
              else if i.val == 3 then X (pts5 ⟨3, Nat.le_of_ble_eq_true rfl⟩)
              else X (pts5 ⟨4, Nat.le_of_ble_eq_true rfl⟩)) := by
            funext ⟨iv, hiv⟩
            have hc := _nat_lt5_cases hiv
            rcases hc with rfl | rfl | rfl | rfl | rfl <;> rfl
          conv => lhs; arg 1; arg 2; arg 1; arg 2; rw [hb5]
          conv => lhs; arg 2; arg 2; intro q; arg 2; arg 2; rw [hb5]
          conv => rhs; arg 3; rw [hb5]
          have hid := slotFlower5_identity hIdx
            (X (pts5 ⟨0, Nat.le_of_ble_eq_true rfl⟩)) (X (pts5 ⟨1, Nat.le_of_ble_eq_true rfl⟩)) (X (pts5 ⟨2, Nat.le_of_ble_eq_true rfl⟩))
            (X (pts5 ⟨3, Nat.le_of_ble_eq_true rfl⟩)) (X (pts5 ⟨4, Nat.le_of_ble_eq_true rfl⟩))
          dsimp only at hid
          omega
        have heval5 := congrArg (evalPhys D) (funext hfl5_pw)
        rw [evalPhys_add, evalPhys_smul, hD_fl5, Int.mul_zero, Int.zero_add,
            evalPhys_sumFinW, evalPhys_slotPairsSum_eq_zero D hbell pts5 hinc5] at heval5
        have hmask_drop : ∀ q : Fin 5,
            tupleMask pts5 (fun t => t != q) = tupleMask (dropTuple5 pts5 q) (fun _ => true) := by
          have hdec_drop : ∀ (q : Fin 5) (b0 b1 b2 b3 b4 : Bool),
              let eqv : Fin 5 → Bool := fun t =>
                if t.val == 0 then b0 else if t.val == 1 then b1 else if t.val == 2 then b2
                else if t.val == 3 then b3 else b4
              sumFin 5 (fun t : Fin 5 => if (t != q) && eqv t then 1 else 0) =
                sumFin 4 (fun i : Fin 4 => if true && dropTuple5 eqv q i then 1 else 0) := by decide
          intro q; funext p; unfold tupleMask
          let eqv : Fin 5 → Bool := fun t =>
            if t.val == 0 then (pts5 ⟨0, Nat.le_of_ble_eq_true rfl⟩ == p)
            else if t.val == 1 then (pts5 ⟨1, Nat.le_of_ble_eq_true rfl⟩ == p)
            else if t.val == 2 then (pts5 ⟨2, Nat.le_of_ble_eq_true rfl⟩ == p)
            else if t.val == 3 then (pts5 ⟨3, Nat.le_of_ble_eq_true rfl⟩ == p)
            else (pts5 ⟨4, Nat.le_of_ble_eq_true rfl⟩ == p)
          have heqv_eq : (fun t : Fin 5 => pts5 t == p) = eqv := by
            funext ⟨tv, htv⟩
            have hc5 := _nat_lt5_cases htv
            rcases hc5 with rfl | rfl | rfl | rfl | rfl <;> rfl
          have hd_eq : (fun i : Fin 4 => dropTuple5 pts5 q i == p) =
              dropTuple5 (fun t : Fin 5 => pts5 t == p) q := by
            funext i; unfold dropTuple5; split <;> rfl
          have hL : sumFin 5 (fun t => if (t != q) && (pts5 t == p) then 1 else 0) =
              sumFin 5 (fun t => if (t != q) && eqv t then 1 else 0) := by
            apply sumFin_congr; intro t; rw [congrFun heqv_eq t]
          have hR : sumFin 4 (fun i => if true && (dropTuple5 pts5 q i == p) then 1 else 0) =
              sumFin 4 (fun i => if true && dropTuple5 eqv q i then 1 else 0) := by
            apply sumFin_congr; intro i; rw [congrFun hd_eq i, heqv_eq]
          have hs := hdec_drop q (pts5 ⟨0, Nat.le_of_ble_eq_true rfl⟩ == p) (pts5 ⟨1, Nat.le_of_ble_eq_true rfl⟩ == p)
            (pts5 ⟨2, Nat.le_of_ble_eq_true rfl⟩ == p) (pts5 ⟨3, Nat.le_of_ble_eq_true rfl⟩ == p) (pts5 ⟨4, Nat.le_of_ble_eq_true rfl⟩ == p)
          dsimp only at hs ⊢
          rw [hL, hR, hs]
        have hother0 : ∀ q : Fin 5, q ≠ pos →
            evalPhys D (evenParityInt (tupleMask pts5 (fun t => t != q))) = 0 := by
          intro q hq_ne
          rw [hmask_drop q]
          let pts' := dropTuple5 pts5 q
          have hinc' : ∀ i j : Fin 4, i.val < j.val → (pts' i).val < (pts' j).val := by
            have hdrop_idx : ∀ (q : Fin 5) (i j : Fin 4), i.val < j.val →
                (if h1 : i.val < q.val then i.val else i.val + 1) <
                (if h2 : j.val < q.val then j.val else j.val + 1) := by decide
            intro i j hij; dsimp only [pts']; unfold dropTuple5
            have hlt_idx := hdrop_idx q i j hij
            split at hlt_idx <;> split at hlt_idx <;>
              (rename_i h1 h2; simp only [h1, h2]; exact hinc5 _ _ hlt_idx)
          have hsig'_eq : (fun i : Fin 4 => partyRole k (pts' i)) =
              dropTuple5 (insertTuple4 sig pos ⟨bRole % 9, Nat.mod_lt _ (by decide)⟩) q := by
            funext i; dsimp only [pts']; unfold dropTuple5
            rw [← hsig5_eq]; split <;> rfl
          have hdrop_q := allFin_eq_true_iff.mp hall_drops q
          dsimp only [pos, bRole] at hq_ne
          simp only [beq_false_of_ne hq_ne, Bool.false_or] at hdrop_q
          rcases Bool.or_eq_true_iff.mp hdrop_q with hlt_m | hev0'
          · apply ih pts' hinc'
            rw [hsig'_eq]
            have hlt_meas :
                sig4Measure (dropTuple5 (insertTuple4 sig pos ⟨bRole % 9, Nat.mod_lt _ (by decide)⟩) q) <
                  sig4Measure sig :=
              of_decide_eq_true hlt_m
            dsimp only [sig] at hle hlt_meas ⊢
            omega
          · apply evalPhys_tupleK4_zero_of_evalPartyRole_zero k D hsatD hbell pts' hinc'
            rw [hsig'_eq]
            exact eq_of_beq hev0'
        have hsum_single : sumFinW 5 (fun q => evalPhys D (fun X =>
            (if q == hIdx then (-1 : Int) else 1) * evenParityInt (tupleMask pts5 (fun t => t != q)) X)) =
            (if pos == hIdx then (-1 : Int) else 1) *
              evalPhys D (evenParityInt (tupleMask pts5 (fun t => t != pos))) := by
          have hterm : ∀ q : Fin 5,
              evalPhys D (fun X => (if q == hIdx then (-1 : Int) else 1) *
                                   evenParityInt (tupleMask pts5 (fun t => t != q)) X) =
              if q == pos then
                (if pos == hIdx then (-1 : Int) else 1) *
                  evalPhys D (evenParityInt (tupleMask pts5 (fun t => t != pos)))
              else 0 := by
            intro q
            rw [evalPhys_smul]
            by_cases hqp : q = pos
            · subst hqp; simp
            · simp [beq_false_of_ne hqp, hother0 q hqp]
          rw [sumFinW_congr 5 _ _ hterm]
          rcases hpos_fin : pos with ⟨pv, hpv⟩
          have hc5 := _nat_lt5_cases hpv
          rcases hc5 with rfl | rfl | rfl | rfl | rfl <;> simp [sumFinW, Int.zero_add, Int.add_zero]
        rw [hsum_single, hmask_drop pos] at heval5
        have hdrop_self : dropTuple5 pts5 pos = pts := dropTuple5_insertTuple4_self pts pos bParty
        rw [hdrop_self] at heval5
        cases hph : (pos == hIdx) <;> simp [hph] at heval5 <;> omega

theorem evalPhys_evenParity_card4_eq_zero (k : Nat)
    (D : (Fin (6 + k) → Bool) → Int)
    (hsatD : ∀ (w : Fin (6 + k + 1) → Nat),
      (∀ e ∈ starFlowerEdges w, 0 < e.2.2) →
      closedFormLHS k (minCutEntropy (starFlowerEdges w) (starFlowerBdyRegion (6 + k + 1))) =
        closedFormRHS k (minCutEntropy (starFlowerEdges w) (starFlowerBdyRegion (6 + k + 1))) →
      evalPhys D (fun X => Int.ofNat (minCutEntropy (starFlowerEdges w) (starFlowerBdyRegion (6 + k + 1)) X)) = 0)
    (hbell : ∀ u v : Fin (6 + k + 1), u ≠ v →
      evalPhys D (fun X => Int.ofNat (boolDist (X u) (X v))) = 0)
    (hbase4 : ∀ M0 : Fin 7 → Bool, cardBool M0 = 4 → evalPhys D (evenParityInt (liftBasePred k M0)) = 0)
    (M : Fin (6 + k + 1) → Bool) (hcard4 : cardBool M = 4) :
    evalPhys D (evenParityInt M) = 0 := by
  have hlen : (trueElems M).length = 4 := by rw [length_trueElems]; exact hcard4
  have hpw := pairwise_lt_trueElems M
  cases hm : trueElems M with
  | nil => rw [hm] at hlen; cases hlen
  | cons p0 tl0 =>
    cases tl0 with
    | nil => rw [hm] at hlen; cases hlen
    | cons p1 tl1 =>
      cases tl1 with
      | nil => rw [hm] at hlen; cases hlen
      | cons p2 tl2 =>
        cases tl2 with
        | nil => rw [hm] at hlen; cases hlen
        | cons p3 tl3 =>
          cases tl3 with
          | cons _ _ => rw [hm] at hlen; cases hlen
          | nil =>
            rw [hm] at hpw
            rcases List.pairwise_cons.mp hpw with ⟨h0_lt, hpw1⟩
            rcases List.pairwise_cons.mp hpw1 with ⟨h1_lt, hpw2⟩
            rcases List.pairwise_cons.mp hpw2 with ⟨h2_lt, _⟩
            have h01 : p0.val < p1.val := h0_lt p1 (.head _)
            have h12 : p1.val < p2.val := h1_lt p2 (.head _)
            have h23 : p2.val < p3.val := h2_lt p3 (.head _)
            let pts : Fin 4 → Fin (6 + k + 1) := fun i =>
              if i.val == 0 then p0 else if i.val == 1 then p1 else if i.val == 2 then p2 else p3
            have h02 : p0.val < p2.val := Nat.lt_trans h01 h12
            have h03 : p0.val < p3.val := Nat.lt_trans h02 h23
            have h13 : p1.val < p3.val := Nat.lt_trans h12 h23
            have hinc : ∀ i j : Fin 4, i.val < j.val → (pts i).val < (pts j).val := by
              intro ⟨iv, hiv⟩ ⟨jv, hjv⟩ hij; dsimp only at hij
              rcases _nat_lt4_cases hiv with rfl | rfl | rfl | rfl <;>
              rcases _nat_lt4_cases hjv with rfl | rfl | rfl | rfl
              · exact absurd hij (by decide)
              · exact h01
              · exact h02
              · exact h03
              · exact absurd hij (by decide)
              · exact absurd hij (by decide)
              · exact h12
              · exact h13
              · exact absurd hij (by decide)
              · exact absurd hij (by decide)
              · exact absurd hij (by decide)
              · exact h23
              · exact absurd hij (by decide)
              · exact absurd hij (by decide)
              · exact absurd hij (by decide)
              · exact absurd hij (by decide)
            have hM_eq : M = tupleMask pts (fun _ => true) := by
              funext p; unfold tupleMask
              have hsum4 : sumFin 4 (fun i : Fin 4 => if true && (pts i == p) then 1 else 0) =
                  (if p0 == p then 1 else 0) + (if p1 == p then 1 else 0) +
                  (if p2 == p then 1 else 0) + (if p3 == p then 1 else 0) := by
                simp only [sumFin, Bool.true_and]
                dsimp only [pts, Fin.last, Fin.castSucc]
                simp
              rw [hsum4]
              by_cases hMp : M p = true
              · rw [hMp]; symm
                have hmem := (mem_trueElems_iff M p).mpr hMp
                rw [hm] at hmem
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
                rcases hmem with rfl | rfl | rfl | rfl <;>
                  (simp only [beq_self_eq_true, ↓reduceIte]; split <;> try split <;> try split <;> decide)
              · have hMf : M p = false := Bool.eq_false_iff.mpr hMp
                rw [hMf]
                have hn0 : p0 ≠ p := fun h => by
                  subst h; have := (mem_trueElems_iff M p0).mp (by rw [hm]; simp); rw [hMf] at this; cases this
                have hn1 : p1 ≠ p := fun h => by
                  subst h; have := (mem_trueElems_iff M p1).mp (by rw [hm]; simp); rw [hMf] at this; cases this
                have hn2 : p2 ≠ p := fun h => by
                  subst h; have := (mem_trueElems_iff M p2).mp (by rw [hm]; simp); rw [hMf] at this; cases this
                have hn3 : p3 ≠ p := fun h => by
                  subst h; have := (mem_trueElems_iff M p3).mp (by rw [hm]; simp); rw [hMf] at this; cases this
                simp [beq_false_of_ne hn0, beq_false_of_ne hn1, beq_false_of_ne hn2, beq_false_of_ne hn3]
            rw [hM_eq]
            exact evalPhys_tupleK4_all_eq_zero k D hsatD hbell hbase4 pts hinc

/-! ## Section 6: Induction on even cardinality, hyperplane spanning, and indecomposability -/

/-- For every `k`, `physNetCoeff k` is primitive and every functional vanishing on all positive-weight stars saturating `F_{6+k}` is a unique integer multiple of `physNetCoeff k`. -/
theorem all_k_facet_defining_and_primitive (k : Nat) :
    -- (1) `ℤ`-primitivity:
    (∀ d : Int, (∀ A : Fin (6 + k) → Bool, d ∣ physNetCoeff k A) → d = 1 ∨ d = -1) ∧
    -- (2) Hyperplane spanning by saturating positive-weight star graphs:
    (∀ C : (Fin (6 + k) → Bool) → Int,
      C (fun _ => false) = 0 →
      (∀ w : Fin (6 + k + 1) → Nat,
        (∀ e ∈ starFlowerEdges w, 0 < e.2.2) →
        closedFormLHS k (minCutEntropy (starFlowerEdges w) (starFlowerBdyRegion (6 + k + 1))) =
          closedFormRHS k (minCutEntropy (starFlowerEdges w) (starFlowerBdyRegion (6 + k + 1))) →
        evalPhys C (fun X => Int.ofNat (minCutEntropy (starFlowerEdges w) (starFlowerBdyRegion (6 + k + 1)) X)) = 0) →
      ∃ lam : Int,
        (∀ A : Fin (6 + k) → Bool, C A = lam * physNetCoeff k A) ∧
        (∀ mu : Int, (∀ A : Fin (6 + k) → Bool, C A = mu * physNetCoeff k A) → mu = lam)) := by
  have evalPhys_evenParity_card2_eq_zero {N : Nat}
      (D : (Fin N → Bool) → Int)
      (hbell : ∀ u v : Fin (N + 1), u ≠ v →
        evalPhys D (fun X => Int.ofNat (boolDist (X u) (X v))) = 0)
      (M : Fin (N + 1) → Bool) (hcard2 : cardBool M = 2) :
      evalPhys D (evenParityInt M) = 0 := by
    have hlen : (trueElems M).length = 2 := by rw [length_trueElems]; exact hcard2
    have hpw := pairwise_lt_trueElems M
    cases hm : trueElems M with
    | nil => rw [hm] at hlen; cases hlen
    | cons u tl =>
      cases tl with
      | nil => rw [hm] at hlen; cases hlen
      | cons v tl2 =>
        cases tl2 with
        | cons w _ => rw [hm] at hlen; cases hlen
        | nil =>
          rw [hm] at hpw
          have huv_lt : u.val < v.val := (List.pairwise_cons.mp hpw).1 v (.head [])
          have huv : u ≠ v := fun h => Nat.ne_of_lt huv_lt (congrArg Fin.val h)
          have hM_eq : ∀ p : Fin (N + 1), M p = (p == u || p == v) := by
            intro p
            by_cases hMp : M p = true
            · rw [hMp]; symm
              have hmem := (mem_trueElems_iff M p).mpr hMp
              rw [hm] at hmem
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
              rcases hmem with rfl | rfl <;> simp
            · have hMf : M p = false := Bool.eq_false_iff.mpr hMp
              rw [hMf]
              have hnu : p ≠ u := fun h => by
                subst h; have := (mem_trueElems_iff M p).mp (by rw [hm]; simp); rw [hMf] at this; cases this
              have hnv : p ≠ v := fun h => by
                subst h; have := (mem_trueElems_iff M p).mp (by rw [hm]; simp); rw [hMf] at this; cases this
              simp [beq_false_of_ne hnu, beq_false_of_ne hnv]
          have hep_eq : ∀ X : Fin (N + 1) → Bool,
              evenParityInt M X = Int.ofNat (boolDist (X u) (X v)) := by
            intro X; unfold evenParityInt evenParityNat cardBool
            have hpt : ∀ p : Fin (N + 1),
                (if M p && X p then 1 else 0) =
                  (if p == u then (if X p then 1 else 0) else 0) +
                  (if p == v then (if X p then 1 else 0) else 0) := by
              intro p; rw [hM_eq p]
              by_cases hpu : p = u
              · subst hpu; simp [beq_false_of_ne huv]
              · by_cases hpv : p = v
                · subst hpv; simp [beq_false_of_ne huv.symm]
                · simp [beq_false_of_ne hpu, beq_false_of_ne hpv]
            rw [sumFin_congr (N + 1) _ _ hpt, sumFin_add_nat, sumFin_ite_eq u, sumFin_ite_eq v]
            cases X u <;> cases X v <;> rfl
          rw [show evenParityInt M = (fun X => Int.ofNat (boolDist (X u) (X v))) from funext hep_eq]
          exact hbell u v huv
  have sumBoolVec_mul_left {N : Nat} (c : Int) (f : (Fin N → Bool) → Int) :
      sumBoolVec N (fun A => c * f A) = c * sumBoolVec N f := by
    induction N with
    | zero => rfl
    | succ n ih =>
      simp only [sumBoolVec, ih (fun A => f (consBoolVec false A)),
                 ih (fun A => f (consBoolVec true A)), Int.mul_add]
  rcases closedForm_netCoeff_unit_witnesses k with ⟨hw_pos1, hw_neg1⟩
  refine ⟨?_, ?_⟩
  · -- Part 1: `ℤ`-primitivity from `physNetCoeff k (initBoolVec (sub_136B k)) = 1`:
    intro d hd
    rcases hd (initBoolVec (sub_136B k)) with ⟨q, hq⟩
    rw [hw_pos1] at hq
    by_cases hd1 : d = 1
    · exact Or.inl hd1
    · by_cases hdm1 : d = -1
      · exact Or.inr hdm1
      · exfalso
        have hcases : d = 0 ∨ 2 ≤ d ∨ 2 ≤ -d := by omega
        rcases hcases with rfl | hge2 | hle2
        · simp at hq
        · by_cases hq1 : 1 ≤ q
          · have hm := Int.mul_le_mul hge2 hq1 (by decide) (Int.le_trans (by decide) hge2)
            rw [← hq] at hm; cases hm
          · have hq0 : q ≤ 0 := Int.le_sub_one_of_lt (Int.lt_of_not_ge hq1)
            have hm := Int.mul_nonpos_of_nonneg_of_nonpos (Int.le_trans (by decide) hge2) hq0
            rw [← hq] at hm; cases hm
        · have hneg : (-d) * (-q) = 1 := by rw [Int.neg_mul_neg, ← hq]
          by_cases hq1 : 1 ≤ -q
          · have hm := Int.mul_le_mul hle2 hq1 (by decide) (Int.le_trans (by decide) hle2)
            rw [hneg] at hm; cases hm
          · have hq0 : -q ≤ 0 := Int.le_sub_one_of_lt (Int.lt_of_not_ge hq1)
            have hm := Int.mul_nonpos_of_nonneg_of_nonpos (Int.le_trans (by decide) hle2) hq0
            rw [hneg] at hm; cases hm
  · -- Part 2: Exact codimension-1 facet uniqueness for all `k : Nat`:
    intro C hC0 hsatC
    let anchorM := liftBasePred k (baseVarPred ⟨40, Nat.le_of_ble_eq_true rfl⟩)
    let b : Int := evalPhys C (evenParityInt anchorM)
    let D : (Fin (6 + k) → Bool) → Int := fun A => 16 * C A - b * physNetCoeff k A
    have hD0 : D (fun _ => false) = 0 := by
      dsimp only [D]; rw [hC0, physNetCoeff_empty_eq_zero k]; simp
    have hD_lin : ∀ S : (Fin (6 + k + 1) → Bool) → Int,
        evalPhys D S = 16 * evalPhys C S - b * evalPhys (physNetCoeff k) S := by
      intro S; unfold evalPhys; dsimp only [D]
      rw [sumBoolVec_congr (fun A => by rw [Int.sub_mul, Int.mul_assoc, Int.mul_assoc]),
          sumBoolVec_sub, sumBoolVec_mul_left, sumBoolVec_mul_left]
    have hsatD : ∀ w : Fin (6 + k + 1) → Nat,
        (∀ e ∈ starFlowerEdges w, 0 < e.2.2) →
        closedFormLHS k (minCutEntropy (starFlowerEdges w) (starFlowerBdyRegion (6 + k + 1))) =
          closedFormRHS k (minCutEntropy (starFlowerEdges w) (starFlowerBdyRegion (6 + k + 1))) →
        evalPhys D (fun X => Int.ofNat (minCutEntropy (starFlowerEdges w) (starFlowerBdyRegion (6 + k + 1)) X)) = 0 := by
      intro w hpos hsat
      rw [hD_lin, hsatC w hpos hsat, evalPhys_physNetCoeff_eq_closedFormDiff k, hsat]
      simp
    have hD_anchor : evalPhys D (evenParityInt anchorM) = 0 := by
      rw [hD_lin]; dsimp only [b, anchorM]
      rw [evalPhys_physNetCoeff_anchor40 k, Int.mul_comm _ 16]
      exact Int.sub_self _
    have hbellD : ∀ u v : Fin (6 + k + 1), u ≠ v →
        evalPhys D (fun X => Int.ofNat (boolDist (X u) (X v))) = 0 := by
      intro u v hne
      rcases bellPair_saturates_closedForm k hne with ⟨hpos, hsat⟩
      have hd0 := hsatD (wBellPair u v) hpos hsat
      have hent : ∀ X, minCutEntropy (starFlowerEdges (wBellPair u v)) (starFlowerBdyRegion (6 + k + 1)) X =
          boolDist (X u) (X v) := by
        intro X
        rw [minCutEntropy_starFlowerEdges_eq, starEntropy_wBellPair hne]
      simpa [hent] using hd0
    -- Step 1: Vanishing on the 42 lifted base even subsets:
    rcases evalPhys_base42_eq_zero k D hsatD hbellD hD_anchor with ⟨_, hbase4⟩
    -- Step 2, 3, 4: Strong induction on `cardBool M` for all even-cardinality `M` (`2 ≤ cardBool M`):
    have heven_all : ∀ (bound : Nat) (M : Fin (6 + k + 1) → Bool),
        2 ≤ cardBool M → cardBool M ≤ bound → cardBool M % 2 = 0 →
        evalPhys D (evenParityInt M) = 0 := by
      intro bound; induction bound with
      | zero => intro _ h2 h0 _; omega
      | succ n ihn =>
        intro M hge2 hle hev
        by_cases hlt : cardBool M ≤ n
        · exact ihn M hge2 hlt hev
        · have hcard_eq : cardBool M = n + 1 := by omega
          by_cases hc2 : cardBool M = 2
          · exact evalPhys_evenParity_card2_eq_zero D hbellD M hc2
          · by_cases hc4 : cardBool M = 4
            · exact evalPhys_evenParity_card4_eq_zero k D hsatD hbellD hbase4 M hc4
            · have hc6 : 6 ≤ cardBool M := by omega
              let h := pickHeavyExact k M
              rcases flower2p_pickHeavyExact_saturates_closedForm k M hc6 hev with ⟨hM, hpos, hsat⟩
              have hfl0 : evalPhys D (fun X => Int.ofNat (starEntropy (wFlower M h) X)) = 0 := by
                have hent : minCutEntropy (starFlowerEdges (wFlower M h)) (starFlowerBdyRegion (6 + k + 1)) =
                    starEntropy (wFlower M h) :=
                  funext (minCutEntropy_starFlowerEdges_eq _)
                rw [← hent]; exact hsatD (wFlower M h) hpos hsat
              exact evalPhys_evenParity_flower2p_step D hbellD M h hM hc6 hev hfl0
                (fun S hS2 hSlt hSev => ihn S hS2 (by omega) hSev)
    -- Step 5: Walsh-Hadamard inversion -> `∀ A, D A = 0`, i.e., `16 * C A = b * physNetCoeff k A`!
    have hD_all0 : ∀ A : Fin (6 + k) → Bool, D A = 0 :=
      phys_functional_eq_zero_of_evenParity_zero D hD0
        (fun M h2 hev => heven_all (cardBool M) M h2 (Nat.le_refl _) hev)
    -- Step 6: Evaluate at `A1 = initBoolVec (sub_136B k)` (where `physNetCoeff k A1 = 1`) to divide out `16` over `ℤ`!
    let A1 := initBoolVec (sub_136B k)
    have hDA1 : 16 * C A1 - b * 1 = 0 := by
      have := hD_all0 A1; dsimp only [D] at this; rw [hw_pos1] at this; exact this
    have hb_eq : b = 16 * C A1 := by
      rw [Int.mul_one] at hDA1
      exact (Int.sub_eq_zero.mp hDA1).symm
    refine ⟨C A1, ?_, ?_⟩
    · intro A
      have hDA := hD_all0 A
      dsimp only [D] at hDA
      rw [hb_eq] at hDA
      have h16 : 16 * (C A - C A1 * physNetCoeff k A) = 0 := by
        rw [Int.mul_sub, ← Int.mul_assoc]; exact hDA
      rcases Int.mul_eq_zero.mp h16 with h16_0 | hdiff0
      · cases h16_0
      · exact Int.sub_eq_zero.mp hdiff0
    · intro mu hmu
      have hA1 := hmu A1
      rw [hw_pos1, Int.mul_one] at hA1
      exact hA1.symm

/-- `physNetCoeff k` vanishes on the empty set, attains `+1` and `-1`, and is primitive over `Int`. -/
theorem all_k_z_primitivity (k : Nat) :
    physNetCoeff k (fun _ => false) = 0 ∧
    physNetCoeff k (initBoolVec (sub_136B k)) = 1 ∧
    physNetCoeff k (initBoolVec (sub_2A k)) = -1 ∧
    (∀ d : Int, (∀ A : Fin (6 + k) → Bool, d ∣ physNetCoeff k A) → d = 1 ∨ d = -1) :=
  ⟨physNetCoeff_empty_eq_zero k,
   (closedForm_netCoeff_unit_witnesses k).1,
   (closedForm_netCoeff_unit_witnesses k).2,
   (all_k_facet_defining_and_primitive k).1⟩

/-- Every integer functional vanishing on all positive-weight stars saturating `F_{6+k}` is a unique multiple of `physNetCoeff k`. -/
theorem all_k_codim1_unique_nullspace (k : Nat)
    (C : (Fin (6 + k) → Bool) → Int)
    (hC0 : C (fun _ => false) = 0)
    (hsatC : ∀ w : Fin (6 + k + 1) → Nat,
      (∀ e ∈ starFlowerEdges w, 0 < e.2.2) →
      closedFormLHS k (minCutEntropy (starFlowerEdges w) (starFlowerBdyRegion (6 + k + 1))) =
        closedFormRHS k (minCutEntropy (starFlowerEdges w) (starFlowerBdyRegion (6 + k + 1))) →
      evalPhys C (fun X => Int.ofNat (minCutEntropy (starFlowerEdges w) (starFlowerBdyRegion (6 + k + 1)) X)) = 0) :
    (∃ lam : Int,
      (∀ A : Fin (6 + k) → Bool, C A = lam * physNetCoeff k A) ∧
      (∀ mu : Int, (∀ A : Fin (6 + k) → Bool, C A = mu * physNetCoeff k A) → mu = lam)) ∧
    (∀ A B : Fin (6 + k) → Bool,
      C A * physNetCoeff k B = C B * physNetCoeff k A) := by
  have hex := (all_k_facet_defining_and_primitive k).2 C hC0 hsatC
  refine ⟨hex, ?_⟩
  rcases hex with ⟨lam, hlam, _⟩
  intro A B
  rw [hlam A, hlam B, Int.mul_assoc, Int.mul_assoc,
      Int.mul_comm (physNetCoeff k A) (physNetCoeff k B)]

/-- Four-arm unit star on parties `{0, 1, 2, 3}` on which `F_{6+k}` evaluates to `6`. -/
def wStrictInteriorK4 (k : Nat) : Fin (6 + k + 1) → Nat :=
  tupleWeight (fun i : Fin 4 => liftBaseParty k ⟨i.val, by omega⟩) (fun _ => 1)

/-- The four-arm unit star on `{0, 1, 2, 3}` has positive edge weights and evaluates `F_{6+k}` to `6`. -/
theorem all_k_strict_interior_star_witness (k : Nat) :
    starFlowerEdges (wStrictInteriorK4 k) ≠ [] ∧
    (∀ e ∈ starFlowerEdges (wStrictInteriorK4 k), 0 < e.2.2) ∧
    ValidBdyRegion (starFlowerBdyRegion (6 + k + 1)) ∧
    evalPhys (physNetCoeff k)
      (fun X => Int.ofNat (minCutEntropy (starFlowerEdges (wStrictInteriorK4 k)) (starFlowerBdyRegion (6 + k + 1)) X)) = 6 ∧
    closedFormRHS k (minCutEntropy (starFlowerEdges (wStrictInteriorK4 k)) (starFlowerBdyRegion (6 + k + 1))) <
      closedFormLHS k (minCutEntropy (starFlowerEdges (wStrictInteriorK4 k)) (starFlowerBdyRegion (6 + k + 1))) := by
  let pts0 : Fin 4 → Fin 7 := fun i => ⟨i.val, by omega⟩
  let ptsK : Fin 4 → Fin (6 + k + 1) := fun i => liftBaseParty k (pts0 i)
  have hinc0 : ∀ i j : Fin 4, i.val < j.val → (pts0 i).val < (pts0 j).val := fun _ _ h => h
  have hincK : ∀ i j : Fin 4, i.val < j.val → (ptsK i).val < (ptsK j).val :=
    fun i j hij => liftBaseParty_strictMono k (hinc0 i j hij)
  have hw0_pos : 0 < wStrictInteriorK4 k (ptsK ⟨0, Nat.le_of_ble_eq_true rfl⟩) := by
    unfold wStrictInteriorK4 tupleWeight
    simp only [sumFin]
    have h0 : (liftBaseParty k ⟨((Fin.last 0).castSucc.castSucc.castSucc : Fin 4).val, by omega⟩ ==
               ptsK ⟨0, Nat.le_of_ble_eq_true rfl⟩) = true :=
      beq_self_eq_true (ptsK ⟨0, Nat.le_of_ble_eq_true rfl⟩)
    rw [h0]
    simp only [↓reduceIte]
    omega
  have hne : starFlowerEdges (wStrictInteriorK4 k) ≠ [] :=
    starFlowerEdges_nonempty (wStrictInteriorK4 k) (ptsK ⟨0, Nat.le_of_ble_eq_true rfl⟩) hw0_pos
  have hpos : ∀ e ∈ starFlowerEdges (wStrictInteriorK4 k), 0 < e.2.2 :=
    starFlowerEdges_pos (wStrictInteriorK4 k)
  have hval : ValidBdyRegion (starFlowerBdyRegion (6 + k + 1)) :=
    starFlowerBdyRegion_valid (6 + k + 1)
  have hent : minCutEntropy (starFlowerEdges (wStrictInteriorK4 k)) (starFlowerBdyRegion (6 + k + 1)) =
      starEntropy (wStrictInteriorK4 k) :=
    funext (minCutEntropy_starFlowerEdges_eq (wStrictInteriorK4 k))
  have heval6 : evalPhys (physNetCoeff k)
      (fun X => Int.ofNat (minCutEntropy (starFlowerEdges (wStrictInteriorK4 k)) (starFlowerBdyRegion (6 + k + 1)) X)) = 6 := by
    rw [hent, evalPhys_physNetCoeff_eq_closedFormDiff k (starEntropy (wStrictInteriorK4 k))]
    unfold wStrictInteriorK4
    rw [closedFormDiff_tupleStar_eq_evalPartyRoleStar k 4 ptsK hincK (fun _ => 1)]
    have hrole_eq : (fun i => partyRole k (ptsK i)) = (fun i => partyRole 0 (pts0 i)) :=
      funext (fun i => partyRole_liftBaseParty k (pts0 i))
    rw [hrole_eq]
    decide
  have hlt : closedFormRHS k (minCutEntropy (starFlowerEdges (wStrictInteriorK4 k)) (starFlowerBdyRegion (6 + k + 1))) <
      closedFormLHS k (minCutEntropy (starFlowerEdges (wStrictInteriorK4 k)) (starFlowerBdyRegion (6 + k + 1))) := by
    have hd := evalPhys_physNetCoeff_eq_closedFormDiff k
      (minCutEntropy (starFlowerEdges (wStrictInteriorK4 k)) (starFlowerBdyRegion (6 + k + 1)))
    rw [heval6] at hd
    simp only [Int.ofNat_eq_natCast] at hd
    omega
  exact ⟨hne, hpos, hval, heval6, hlt⟩

/-- If `m * F_{6+k} = Q_1 + Q_2` with `m > 0` and `Q_1, Q_2` valid on positive-weight graphs, then `Q_1` and `Q_2` are non-negative integer multiples of `F_{6+k}`. -/
theorem all_k_conical_indecomposability (k : Nat)
    (m : Nat) (hm : 0 < m)
    (Q1 Q2 : (Fin (6 + k) → Bool) → Int)
    (hQ1_0 : Q1 (fun _ => false) = 0)
    (hQ2_0 : Q2 (fun _ => false) = 0)
    (hQ1_valid : ∀ {V : Nat} (edges : List (Fin V × Fin V × Nat))
      (bdyRegion : Fin V → Option (Fin (6 + k + 1))),
      ValidBdyRegion bdyRegion →
      (∀ e ∈ edges, 0 < e.2.2) →
      0 ≤ evalPhys Q1 (fun X => Int.ofNat (minCutEntropy edges bdyRegion X)))
    (hQ2_valid : ∀ {V : Nat} (edges : List (Fin V × Fin V × Nat))
      (bdyRegion : Fin V → Option (Fin (6 + k + 1))),
      ValidBdyRegion bdyRegion →
      (∀ e ∈ edges, 0 < e.2.2) →
      0 ≤ evalPhys Q2 (fun X => Int.ofNat (minCutEntropy edges bdyRegion X)))
    (hdecomp : ∀ A : Fin (6 + k) → Bool, Int.ofNat m * physNetCoeff k A = Q1 A + Q2 A) :
    ∃ lam1 lam2 : Nat,
      lam1 + lam2 = m ∧
      (0 < lam1 ∨ 0 < lam2) ∧
      (∀ A : Fin (6 + k) → Bool, Q1 A = Int.ofNat lam1 * physNetCoeff k A) ∧
      (∀ A : Fin (6 + k) → Bool, Q2 A = Int.ofNat lam2 * physNetCoeff k A) := by
  have sumBoolVec_mul_left {N : Nat} (c : Int) (f : (Fin N → Bool) → Int) :
      sumBoolVec N (fun A => c * f A) = c * sumBoolVec N f := by
    induction N with
    | zero => rfl
    | succ n ih =>
      simp only [sumBoolVec, ih (fun A => f (consBoolVec false A)),
                 ih (fun A => f (consBoolVec true A)), Int.mul_add]
  have hlin : ∀ S : (Fin (6 + k + 1) → Bool) → Int,
      Int.ofNat m * evalPhys (physNetCoeff k) S = evalPhys Q1 S + evalPhys Q2 S := by
    intro S
    unfold evalPhys
    rw [← sumBoolVec_mul_left, ← sumBoolVec_add]
    apply sumBoolVec_congr; intro A
    rw [← Int.mul_assoc, hdecomp A, Int.add_mul]
  have hvbdy : ValidBdyRegion (starFlowerBdyRegion (6 + k + 1)) :=
    starFlowerBdyRegion_valid (6 + k + 1)
  have hQ1_sat : ∀ w : Fin (6 + k + 1) → Nat,
      (∀ e ∈ starFlowerEdges w, 0 < e.2.2) →
      closedFormLHS k (minCutEntropy (starFlowerEdges w) (starFlowerBdyRegion (6 + k + 1))) =
        closedFormRHS k (minCutEntropy (starFlowerEdges w) (starFlowerBdyRegion (6 + k + 1))) →
      evalPhys Q1 (fun X => Int.ofNat (minCutEntropy (starFlowerEdges w) (starFlowerBdyRegion (6 + k + 1)) X)) = 0 := by
    intro w hpos hsat
    have h1 := hQ1_valid (starFlowerEdges w) (starFlowerBdyRegion (6 + k + 1)) hvbdy hpos
    have h2 := hQ2_valid (starFlowerEdges w) (starFlowerBdyRegion (6 + k + 1)) hvbdy hpos
    have hsum := hlin (fun X => Int.ofNat (minCutEntropy (starFlowerEdges w) (starFlowerBdyRegion (6 + k + 1)) X))
    rw [evalPhys_physNetCoeff_eq_closedFormDiff k, hsat, Int.sub_self, Int.mul_zero] at hsum
    have hle0 : evalPhys Q1 (fun X => Int.ofNat (minCutEntropy (starFlowerEdges w) (starFlowerBdyRegion (6 + k + 1)) X)) ≤ 0 := by
      have := Int.add_le_add_left h2 (evalPhys Q1 (fun X => Int.ofNat (minCutEntropy (starFlowerEdges w) (starFlowerBdyRegion (6 + k + 1)) X)))
      rw [Int.add_zero, ← hsum] at this; exact this
    exact Int.le_antisymm hle0 h1
  have hQ2_sat : ∀ w : Fin (6 + k + 1) → Nat,
      (∀ e ∈ starFlowerEdges w, 0 < e.2.2) →
      closedFormLHS k (minCutEntropy (starFlowerEdges w) (starFlowerBdyRegion (6 + k + 1))) =
        closedFormRHS k (minCutEntropy (starFlowerEdges w) (starFlowerBdyRegion (6 + k + 1))) →
      evalPhys Q2 (fun X => Int.ofNat (minCutEntropy (starFlowerEdges w) (starFlowerBdyRegion (6 + k + 1)) X)) = 0 := by
    intro w hpos hsat
    have h1 := hQ1_valid (starFlowerEdges w) (starFlowerBdyRegion (6 + k + 1)) hvbdy hpos
    have h2 := hQ2_valid (starFlowerEdges w) (starFlowerBdyRegion (6 + k + 1)) hvbdy hpos
    have hsum := hlin (fun X => Int.ofNat (minCutEntropy (starFlowerEdges w) (starFlowerBdyRegion (6 + k + 1)) X))
    rw [evalPhys_physNetCoeff_eq_closedFormDiff k, hsat, Int.sub_self, Int.mul_zero] at hsum
    have hle0 : evalPhys Q2 (fun X => Int.ofNat (minCutEntropy (starFlowerEdges w) (starFlowerBdyRegion (6 + k + 1)) X)) ≤ 0 := by
      have := Int.add_le_add_right h1 (evalPhys Q2 (fun X => Int.ofNat (minCutEntropy (starFlowerEdges w) (starFlowerBdyRegion (6 + k + 1)) X)))
      rw [Int.zero_add, ← hsum] at this; exact this
    exact Int.le_antisymm hle0 h2
  rcases (all_k_codim1_unique_nullspace k Q1 hQ1_0 hQ1_sat).1 with ⟨c1, hc1, _⟩
  rcases (all_k_codim1_unique_nullspace k Q2 hQ2_0 hQ2_sat).1 with ⟨c2, hc2, _⟩
  rcases all_k_strict_interior_star_witness k with ⟨_, hpos_int, _, heval6, _⟩
  let S_int : (Fin (6 + k + 1) → Bool) → Int :=
    fun X => Int.ofNat (minCutEntropy (starFlowerEdges (wStrictInteriorK4 k)) (starFlowerBdyRegion (6 + k + 1)) X)
  have hQ1_int : evalPhys Q1 S_int = c1 * evalPhys (physNetCoeff k) S_int := by
    unfold evalPhys
    rw [← sumBoolVec_mul_left]
    apply sumBoolVec_congr; intro A
    rw [hc1 A, Int.mul_assoc]
  have hQ2_int : evalPhys Q2 S_int = c2 * evalPhys (physNetCoeff k) S_int := by
    unfold evalPhys
    rw [← sumBoolVec_mul_left]
    apply sumBoolVec_congr; intro A
    rw [hc2 A, Int.mul_assoc]
  have hge1 : 0 ≤ evalPhys Q1 S_int :=
    hQ1_valid (starFlowerEdges (wStrictInteriorK4 k)) (starFlowerBdyRegion (6 + k + 1)) hvbdy hpos_int
  have hge2 : 0 ≤ evalPhys Q2 S_int :=
    hQ2_valid (starFlowerEdges (wStrictInteriorK4 k)) (starFlowerBdyRegion (6 + k + 1)) hvbdy hpos_int
  rw [hQ1_int, heval6] at hge1
  rw [hQ2_int, heval6] at hge2
  have hc1_nn : 0 ≤ c1 := Int.nonneg_of_mul_nonneg_left hge1 (by decide : (0 : Int) < 6)
  have hc2_nn : 0 ≤ c2 := Int.nonneg_of_mul_nonneg_left hge2 (by decide : (0 : Int) < 6)
  let lam1 : Nat := c1.toNat
  let lam2 : Nat := c2.toNat
  have hlam1 : Int.ofNat lam1 = c1 := Int.toNat_of_nonneg hc1_nn
  have hlam2 : Int.ofNat lam2 = c2 := Int.toNat_of_nonneg hc2_nn
  have hA1 := hdecomp (initBoolVec (sub_136B k))
  rw [hc1 (initBoolVec (sub_136B k)), hc2 (initBoolVec (sub_136B k)),
      (closedForm_netCoeff_unit_witnesses k).1, ← hlam1, ← hlam2] at hA1
  have hsum_m : lam1 + lam2 = m := by
    simp only [Int.ofNat_eq_natCast, Int.mul_one, ← Int.natCast_add] at hA1
    exact Int.ofNat.inj hA1.symm
  have hpos_l : 0 < lam1 ∨ 0 < lam2 := by
    rcases Nat.eq_zero_or_pos lam1 with h1 | h1
    · rcases Nat.eq_zero_or_pos lam2 with h2 | h2
      · have hm0 : m = 0 := by rw [← hsum_m, h1, h2]
        rw [hm0] at hm; exact absurd hm (Nat.lt_irrefl 0)
      · exact Or.inr h2
    · exact Or.inl h1
  refine ⟨lam1, lam2, hsum_m, hpos_l, ?_, ?_⟩
  · intro A; rw [hlam1]; exact hc1 A
  · intro A; rw [hlam2]; exact hc2 A

/-- `F_{6+k}` is a facet of the holographic entropy cone for every `k`, with a primitive coefficient vector. -/
theorem all_k_primitive_facet_of_hec (k : Nat) :
    -- (1) Exact integer physical pairing on all `(6 + k + 1)`-party entropy vectors:
    (∀ S : (Fin (6 + k + 1) → Bool) → Nat,
      evalPhys (physNetCoeff k) (fun X => Int.ofNat (S X)) =
        Int.ofNat (closedFormLHS k S) - Int.ofNat (closedFormRHS k S)) ∧
    -- (2) Four-arm star graph giving `F_{6+k} = 6`:
    (∃ w : Fin (6 + k + 1) → Nat,
      starFlowerEdges w ≠ [] ∧
      (∀ e ∈ starFlowerEdges w, 0 < e.2.2) ∧
      ValidBdyRegion (starFlowerBdyRegion (6 + k + 1)) ∧
      evalPhys (physNetCoeff k)
        (fun X => Int.ofNat (minCutEntropy (starFlowerEdges w) (starFlowerBdyRegion (6 + k + 1)) X)) = 6 ∧
      closedFormRHS k (minCutEntropy (starFlowerEdges w) (starFlowerBdyRegion (6 + k + 1))) <
        closedFormLHS k (minCutEntropy (starFlowerEdges w) (starFlowerBdyRegion (6 + k + 1)))) ∧
    -- (3) `ℤ`-primitivity:
    (physNetCoeff k (fun _ => false) = 0 ∧
     physNetCoeff k (initBoolVec (sub_136B k)) = 1 ∧
     physNetCoeff k (initBoolVec (sub_2A k)) = -1 ∧
     ∀ d : Int, (∀ A : Fin (6 + k) → Bool, d ∣ physNetCoeff k A) → d = 1 ∨ d = -1) ∧
    -- (4) Saturating stars span the hyperplane:
    (∀ C : (Fin (6 + k) → Bool) → Int,
      C (fun _ => false) = 0 →
      (∀ w : Fin (6 + k + 1) → Nat,
        (∀ e ∈ starFlowerEdges w, 0 < e.2.2) →
        closedFormLHS k (minCutEntropy (starFlowerEdges w) (starFlowerBdyRegion (6 + k + 1))) =
          closedFormRHS k (minCutEntropy (starFlowerEdges w) (starFlowerBdyRegion (6 + k + 1))) →
        evalPhys C (fun X => Int.ofNat (minCutEntropy (starFlowerEdges w) (starFlowerBdyRegion (6 + k + 1)) X)) = 0) →
      ∃ lam : Int,
        (∀ A : Fin (6 + k) → Bool, C A = lam * physNetCoeff k A) ∧
        (∀ mu : Int, (∀ A : Fin (6 + k) → Bool, C A = mu * physNetCoeff k A) → mu = lam)) ∧
    -- (5) Indecomposability into valid graph inequalities:
    (∀ (m : Nat), 0 < m →
      ∀ Q1 Q2 : (Fin (6 + k) → Bool) → Int,
        Q1 (fun _ => false) = 0 →
        Q2 (fun _ => false) = 0 →
        (∀ {V : Nat} (edges : List (Fin V × Fin V × Nat))
          (bdyRegion : Fin V → Option (Fin (6 + k + 1))),
          ValidBdyRegion bdyRegion → (∀ e ∈ edges, 0 < e.2.2) →
          0 ≤ evalPhys Q1 (fun X => Int.ofNat (minCutEntropy edges bdyRegion X))) →
        (∀ {V : Nat} (edges : List (Fin V × Fin V × Nat))
          (bdyRegion : Fin V → Option (Fin (6 + k + 1))),
          ValidBdyRegion bdyRegion → (∀ e ∈ edges, 0 < e.2.2) →
          0 ≤ evalPhys Q2 (fun X => Int.ofNat (minCutEntropy edges bdyRegion X))) →
        (∀ A : Fin (6 + k) → Bool, Int.ofNat m * physNetCoeff k A = Q1 A + Q2 A) →
        ∃ lam1 lam2 : Nat,
          lam1 + lam2 = m ∧
          (0 < lam1 ∨ 0 < lam2) ∧
          (∀ A : Fin (6 + k) → Bool, Q1 A = Int.ofNat lam1 * physNetCoeff k A) ∧
          (∀ A : Fin (6 + k) → Bool, Q2 A = Int.ofNat lam2 * physNetCoeff k A)) := by
  refine ⟨evalPhys_physNetCoeff_eq_closedFormDiff k,
          ⟨wStrictInteriorK4 k, all_k_strict_interior_star_witness k⟩,
          all_k_z_primitivity k,
          (all_k_facet_defining_and_primitive k).2,
          fun m hm Q1 Q2 h10 h20 h1v h2v hdec =>
            all_k_conical_indecomposability k m hm Q1 Q2 h10 h20 h1v h2v hdec⟩

end HECFacets
