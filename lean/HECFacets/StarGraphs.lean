import HECFacets.Spec

namespace HECFacets

/-!
Constructs single-hub weighted star graphs with positive edge weights on `P + 1` vertices
and proves that their `minCutEntropy` equals `min(w(X), w(total) - w(X))`.
-/

/-- Sum of star arm weights `w p` over parties `p : Fin P` inside `X` (`X p = true`). -/
def starSumTrue {P : Nat} (w : Fin P → Nat) (X : Fin P → Bool) : Nat :=
  sumFin P (fun p => if X p then w p else 0)

/-- Sum of star arm weights `w p` over parties `p : Fin P` outside `X` (`X p = false`). -/
def starSumFalse {P : Nat} (w : Fin P → Nat) (X : Fin P → Bool) : Nat :=
  sumFin P (fun p => if X p then 0 else w p)

/-- Total arm weight `∑_{p : Fin P} w p` of a star/flower weight assignment. -/
def starTotalWeight {P : Nat} (w : Fin P → Nat) : Nat :=
  sumFin P w

/-- Closed-form star/flower min-cut entropy formula `min(∑_{X p = true} w p, ∑_{X p = false} w p)`. -/
def starEntropy {P : Nat} (w : Fin P → Nat) (X : Fin P → Bool) : Nat :=
  Nat.min (starSumTrue w X) (starSumFalse w X)

theorem starSumTrue_add_starSumFalse {P : Nat} (w : Fin P → Nat) (X : Fin P → Bool) :
    starSumTrue w X + starSumFalse w X = starTotalWeight w := by
  unfold starSumTrue starSumFalse starTotalWeight
  induction P with
  | zero => rfl
  | succ n ih =>
    simp only [sumFin]
    have hprev := ih (fun i => w i.castSucc) (fun i => X i.castSucc)
    cases X (Fin.last n) <;> simp at * <;> omega

theorem starEntropy_eq_min_total_sub {P : Nat} (w : Fin P → Nat) (X : Fin P → Bool) :
    starEntropy w X = Nat.min (starSumTrue w X) (starTotalWeight w - starSumTrue w X) := by
  unfold starEntropy
  have hsum := starSumTrue_add_starSumFalse w X
  have hsub : starSumFalse w X = starTotalWeight w - starSumTrue w X := by omega
  rw [hsub]

theorem starEntropy_empty {P : Nat} (w : Fin P → Nat) :
    starEntropy w (fun _ => false) = 0 := by
  have hzero : starSumTrue w (fun _ => false) = 0 := by
    unfold starSumTrue
    induction P with
    | zero => rfl
    | succ n ih =>
      simp only [sumFin, ih (fun i => w i.castSucc)]
      rfl
  unfold starEntropy
  rw [hzero]
  exact Nat.zero_min _

theorem starEntropy_compl {P : Nat} (w : Fin P → Nat) (X : Fin P → Bool) :
    starEntropy w (fun p => !(X p)) = starEntropy w X := by
  have hT : starSumTrue w (fun p => !(X p)) = starSumFalse w X := by
    unfold starSumTrue starSumFalse
    apply sumFin_congr
    intro p
    cases hxp : X p <;> simp [hxp]
  have hF : starSumFalse w (fun p => !(X p)) = starSumTrue w X := by
    unfold starSumTrue starSumFalse
    apply sumFin_congr
    intro p
    cases hxp : X p <;> simp [hxp]
  unfold starEntropy
  rw [hT, hF]
  exact Nat.min_comm (starSumFalse w X) (starSumTrue w X)

/-! ## Boundary coloring and weighted star graphs -/

/-- Central bulk vertex `Fin.last P` in `Fin (P + 1)`. -/
def starFlowerCenter (P : Nat) : Fin (P + 1) :=
  Fin.last P

/-- Single-terminal boundary embedding `p ↦ p.castSucc : Fin (P + 1)`. -/
def starFlowerBdy (P : Nat) (p : Fin P) : Fin (P + 1) :=
  p.castSucc

/-- Multi-vertex boundary region coloring on `Fin (P + 1)`:
    vertices `0 .. P - 1` belong to boundary parties `0 .. P - 1`, and vertex `P` (`center`) is bulk (`none`). -/
def starFlowerBdyRegion (P : Nat) (v : Fin (P + 1)) : Option (Fin P) :=
  if h : v.val < P then some ⟨v.val, h⟩ else none

theorem starFlowerBdyRegion_center (P : Nat) :
    starFlowerBdyRegion P (Fin.last P) = none := by
  unfold starFlowerBdyRegion
  simp

theorem starFlowerBdyRegion_valid (P : Nat) :
    ValidBdyRegion (starFlowerBdyRegion P) := by
  have starFlowerBdyRegion_castSucc (P : Nat) (p : Fin P) :
      starFlowerBdyRegion P p.castSucc = some p := by
    unfold starFlowerBdyRegion
    simp
  intro p
  exact ⟨p.castSucc, starFlowerBdyRegion_castSucc P p⟩

theorem starFlowerBdyRegion_eq_terminalToRegion (P : Nat) :
    starFlowerBdyRegion P = terminalToRegion (starFlowerBdy P) := by
  have starFlowerBdy_injective (P : Nat) : Function.Injective (starFlowerBdy P) := by
    intro p1 p2 h
    exact Fin.ext (by simpa [starFlowerBdy] using congrArg Fin.val h)
  funext v
  by_cases hv : v.val < P
  · let p : Fin P := ⟨v.val, hv⟩
    have h1 : starFlowerBdyRegion P v = some p := by
      unfold starFlowerBdyRegion
      simp [hv, p]
    have h2 : terminalToRegion (starFlowerBdy P) v = some p :=
      (terminalToRegion_eq_some_iff (starFlowerBdy_injective P) v p).mpr
        (Fin.ext (by simp [starFlowerBdy, p]))
    rw [h1, h2]
  · have h1 : starFlowerBdyRegion P v = none := by
      unfold starFlowerBdyRegion
      simp [hv]
    rw [h1]
    cases ht : terminalToRegion (starFlowerBdy P) v with
    | none => rfl
    | some p =>
      have hbp : starFlowerBdy P p = v :=
        (terminalToRegion_eq_some_iff (starFlowerBdy_injective P) v p).mp ht
      have hlt : v.val < P := by
        rw [← hbp]
        exact p.isLt
      exact absurd hlt hv

/-- Raw unfiltered star edges `(p.castSucc, Fin.last P, w p)` for `p : Fin P`. -/
def starFlowerRawEdges {P : Nat} (w : Fin P → Nat) :
    List (Fin (P + 1) × Fin (P + 1) × Nat) :=
  listOfFin P (fun p => (p.castSucc, Fin.last P, w p))

/-- Single-hub star graph retaining only arms with positive weight `0 < w p`. -/
def starFlowerEdges {P : Nat} (w : Fin P → Nat) :
    List (Fin (P + 1) × Fin (P + 1) × Nat) :=
  (starFlowerRawEdges w).filter (fun e => decide (0 < e.2.2))

/-- Every edge in `starFlowerEdges w` has strictly positive weight `e.2.2 > 0`. -/
theorem starFlowerEdges_pos {P : Nat} (w : Fin P → Nat) :
    ∀ e ∈ starFlowerEdges w, 0 < e.2.2 := by
  intro e he
  unfold starFlowerEdges at he
  have hf := List.mem_filter.mp he
  exact of_decide_eq_true hf.2

/-- Every edge in `starFlowerEdges w` has non-negative weight `0 ≤ e.2.2`. -/
theorem starFlowerEdges_nonneg {P : Nat} (w : Fin P → Nat) :
    ∀ e ∈ starFlowerEdges w, (0 : Nat) ≤ e.2.2 := by
  intro e _
  exact Nat.zero_le _

/-- Whenever at least one arm has positive weight `0 < w p`, `starFlowerEdges w` is non-empty. -/
theorem starFlowerEdges_nonempty {P : Nat} (w : Fin P → Nat)
    (p : Fin P) (hp : 0 < w p) :
    starFlowerEdges w ≠ [] := by
  have hmem_listOfFin : ∀ (n : Nat) (g : Fin n → Fin (P + 1) × Fin (P + 1) × Nat) (i : Fin n),
      g i ∈ listOfFin n g := by
    intro n
    induction n with
    | zero => intro _ i; exact Fin.elim0 i
    | succ m ih =>
      intro g i
      simp only [listOfFin, List.mem_append, List.mem_singleton]
      refine Fin.lastCases ?_ ?_ i
      · exact Or.inr rfl
      · intro j
        exact Or.inl (ih (fun k => g k.castSucc) j)
  have hraw : (p.castSucc, Fin.last P, w p) ∈ starFlowerRawEdges w :=
    hmem_listOfFin P (fun q => (q.castSucc, Fin.last P, w q)) p
  have hfilt : (p.castSucc, Fin.last P, w p) ∈ starFlowerEdges w := by
    unfold starFlowerEdges
    exact List.mem_filter.mpr ⟨hraw, decide_eq_true hp⟩
  intro hnil
  rw [hnil] at hfilt
  cases hfilt

/-! ## Evaluation of `cutWeightW` and `minCutEntropy` on star graphs -/

/-- Homologous cut placing the central hub on the `false` side. -/
def starCutCenterFalse {P : Nat} (X : Fin P → Bool) (v : Fin (P + 1)) : Bool :=
  if h : v.val < P then X ⟨v.val, h⟩ else false

/-- Homologous cut placing the central hub on the `true` side. -/
def starCutCenterTrue {P : Nat} (X : Fin P → Bool) (v : Fin (P + 1)) : Bool :=
  if h : v.val < P then X ⟨v.val, h⟩ else true

/-- On `starFlowerEdges w`, `minCutEntropy` equals `starEntropy w` for all `P`, `w`, and `X`. -/
theorem minCutEntropy_starFlowerEdges_eq {P : Nat}
    (w : Fin P → Nat) (X : Fin P → Bool) :
    minCutEntropy (starFlowerEdges w) (starFlowerBdyRegion P) X = starEntropy w X := by
  have starCutCenterTrue_homologous {P : Nat} (X : Fin P → Bool) :
      IsHomologousRegion (starFlowerBdyRegion P) (starCutCenterTrue X) X := by
    intro v p hv
    unfold starFlowerBdyRegion at hv
    by_cases hlt : v.val < P
    · simp only [hlt, ↓reduceDIte, Option.some.injEq] at hv
      unfold starCutCenterTrue
      simp [hlt, hv]
    · simp [hlt] at hv
  have starCutCenterFalse_homologous {P : Nat} (X : Fin P → Bool) :
      IsHomologousRegion (starFlowerBdyRegion P) (starCutCenterFalse X) X := by
    intro v p hv
    unfold starFlowerBdyRegion at hv
    by_cases hlt : v.val < P
    · simp only [hlt, ↓reduceDIte, Option.some.injEq] at hv
      unfold starCutCenterFalse
      simp [hlt, hv]
    · simp [hlt] at hv
  have cutWeightW_starFlowerEdges_of_homologous {P : Nat}
      (w : Fin P → Nat) (X : Fin P → Bool) (cut : Fin (P + 1) → Bool)
      (hhom : IsHomologousRegion (starFlowerBdyRegion P) cut X) :
      cutWeightW (starFlowerEdges w) cut =
        if cut (Fin.last P) then starSumFalse w X else starSumTrue w X := by
    have cutWeightW_listOfFin_nat {V n : Nat}
        (g : Fin n → Fin V × Fin V × Nat) (cut : Fin V → Bool) :
        cutWeightW (listOfFin n g) cut =
          sumFin n (fun i => if cut (g i).1 != cut (g i).2.1 then (g i).2.2 else 0) := by
      have cutWeightW_append_nat {V : Nat}
          (L1 L2 : List (Fin V × Fin V × Nat)) (cut : Fin V → Bool) :
          cutWeightW (L1 ++ L2) cut = cutWeightW L1 cut + cutWeightW L2 cut := by
        induction L1 with
        | nil => simp [cutWeightW]
        | cons hd tl ih =>
          rcases hd with ⟨u, v, wt⟩
          simp only [List.cons_append, cutWeightW, ih, Nat.add_assoc]
      induction n with
      | zero => rfl
      | succ m ih =>
        simp only [listOfFin, sumFin]
        rw [cutWeightW_append_nat, ih (fun i => g i.castSucc)]
        rcases hlast : g (Fin.last m) with ⟨u, v, wt⟩
        simp [cutWeightW]
    have cutWeightW_filter_pos_nat {V : Nat}
        (L : List (Fin V × Fin V × Nat)) (cut : Fin V → Bool) :
        cutWeightW (L.filter (fun e => decide (0 < e.2.2))) cut = cutWeightW L cut := by
      induction L with
      | nil => rfl
      | cons hd tl ih =>
        rcases hd with ⟨u, v, wt⟩
        by_cases hpos : 0 < wt
        · simp [List.filter, decide_eq_true hpos, cutWeightW, ih]
        · have hzero : wt = 0 := by omega
          subst hzero
          simp [List.filter, cutWeightW, ih]
    have starFlowerBdyRegion_castSucc (P : Nat) (p : Fin P) :
        starFlowerBdyRegion P p.castSucc = some p := by
      unfold starFlowerBdyRegion
      simp
    unfold starFlowerEdges starFlowerRawEdges
    rw [cutWeightW_filter_pos_nat, cutWeightW_listOfFin_nat]
    have hbdy : ∀ p : Fin P, cut p.castSucc = X p := fun p =>
      hhom p.castSucc p (starFlowerBdyRegion_castSucc P p)
    cases hc : cut (Fin.last P)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      unfold starSumTrue
      apply sumFin_congr
      intro p
      rw [hbdy p, hc]
      cases X p <;> rfl
    · simp only [↓reduceIte]
      unfold starSumFalse
      apply sumFin_congr
      intro p
      rw [hbdy p, hc]
      cases X p <;> rfl
  unfold starEntropy
  apply Nat.le_antisymm
  · have hleF : minCutEntropy (starFlowerEdges w) (starFlowerBdyRegion P) X ≤ starSumTrue w X := by
      have h1 := minCutEntropy_le_of_homologous (starFlowerEdges w) (starFlowerBdyRegion P) X
        (starCutCenterFalse X) (starCutCenterFalse_homologous X)
      have hc0 : starCutCenterFalse X (Fin.last P) = false := by
        unfold starCutCenterFalse
        simp
      rw [cutWeightW_starFlowerEdges_of_homologous w X (starCutCenterFalse X)
            (starCutCenterFalse_homologous X), hc0] at h1
      simpa using h1
    have hleT : minCutEntropy (starFlowerEdges w) (starFlowerBdyRegion P) X ≤ starSumFalse w X := by
      have h1 := minCutEntropy_le_of_homologous (starFlowerEdges w) (starFlowerBdyRegion P) X
        (starCutCenterTrue X) (starCutCenterTrue_homologous X)
      have hc1 : starCutCenterTrue X (Fin.last P) = true := by
        unfold starCutCenterTrue
        simp
      rw [cutWeightW_starFlowerEdges_of_homologous w X (starCutCenterTrue X)
            (starCutCenterTrue_homologous X), hc1] at h1
      simpa using h1
    exact Nat.le_min.mpr ⟨hleF, hleT⟩
  · let opt := optimalHomologousCut (starFlowerEdges w) (starFlowerBdyRegion P) X
    have hopt_hom : IsHomologousRegion (starFlowerBdyRegion P) opt X :=
      optimalHomologousCut_homologous (starFlowerEdges w) (starFlowerBdyRegion P) X
    have hval : minCutEntropy (starFlowerEdges w) (starFlowerBdyRegion P) X =
        if opt (Fin.last P) then starSumFalse w X else starSumTrue w X :=
      cutWeightW_starFlowerEdges_of_homologous w X opt hopt_hom
    rw [hval]
    cases opt (Fin.last P)
    · exact Nat.min_le_left _ _
    · exact Nat.min_le_right _ _

/-- Specialization of `minCutEntropy_starFlowerEdges_eq` to `P = 6 + k + 1` parties. -/
theorem all_k_starFlower_minCutEntropy (k : Nat) (w : Fin (6 + k + 1) → Nat) :
    ValidBdyRegion (starFlowerBdyRegion (6 + k + 1)) ∧
    (∀ e ∈ starFlowerEdges w, 0 < e.2.2) ∧
    (∀ X : Fin (6 + k + 1) → Bool,
      minCutEntropy (starFlowerEdges w) (starFlowerBdyRegion (6 + k + 1)) X =
        Nat.min (starSumTrue w X) (starSumFalse w X)) :=
  ⟨starFlowerBdyRegion_valid (6 + k + 1),
   starFlowerEdges_pos w,
   fun X => minCutEntropy_starFlowerEdges_eq w X⟩

end HECFacets
