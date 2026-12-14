import HECFacets.Spec
import HECFacets.Facet

namespace HECFacets

/-!
Combines the validity proofs from `HECFacets.Spec` with the primitivity and
hyperplane-spanning proofs from `HECFacets.Facet` into the main theorem
`family_is_facet`.
-/

/-- `F_{6+k}` holds for min-cut entropies on graphs with non-negative rational weights. -/
theorem family_valid_rat (k : Nat) {V : Nat}
    (edges : List (Fin V × Fin V × RatWeight))
    (hw : ∀ e ∈ edges, (0 : RatWeight) ≤ e.2.2)
    (bdyRegion : Fin V → Option (Fin (6 + k + 1))) :
    closedFormRHS k (minCutEntropy edges bdyRegion) ≤
      closedFormLHS k (minCutEntropy edges bdyRegion) :=
  family_valid_region k edges hw bdyRegion

/-- `F_{6+k}` evaluates non-negatively on min-cut entropies of graphs with natural-number weights. -/
theorem family_valid_nat (k : Nat) {V : Nat}
    (edges : List (Fin V × Fin V × Nat))
    (hw : ∀ e ∈ edges, (0 : Nat) ≤ e.2.2)
    (bdyRegion : Fin V → Option (Fin (6 + k + 1))) :
    0 ≤ evalPhys (fun A => netCoeff k (extendPhys A))
          (fun X => Int.ofNat (minCutEntropy edges bdyRegion X)) := by
  let S_nat := minCutEntropy edges bdyRegion
  change 0 ≤ evalPhys (physNetCoeff k) (fun X => Int.ofNat (S_nat X))
  rw [evalPhys_physNetCoeff_eq_closedFormDiff k S_nat]
  have hle : closedFormRHS k S_nat ≤ closedFormLHS k S_nat :=
    family_valid_region k edges hw bdyRegion
  exact Int.sub_nonneg_of_le (Int.ofNat_le.mpr hle)

/-- A four-arm unit star graph with positive edge weights evaluates `F_{6+k}` to `6`. -/
theorem family_pos_on_star (k : Nat) :
    ∃ w : Fin (6 + k + 1) → Nat,
      starFlowerEdges w ≠ [] ∧
      (∀ e ∈ starFlowerEdges w, 0 < e.2.2) ∧
      ValidBdyRegion (starFlowerBdyRegion (6 + k + 1)) ∧
      evalPhys (fun A => netCoeff k (extendPhys A))
        (fun X => Int.ofNat (minCutEntropy (starFlowerEdges w) (starFlowerBdyRegion (6 + k + 1)) X)) = 6 := by
  rcases all_k_strict_interior_star_witness k with ⟨hne, hpos, hvbdy, heval6, _⟩
  exact ⟨wStrictInteriorK4 k, hne, hpos, hvbdy, heval6⟩

/-- The coefficient vector of `F_{6+k}` is primitive over `Int`. -/
theorem family_primitive (k : Nat) (d : Int)
    (hd : ∀ A : Fin (6 + k) → Bool, d ∣ netCoeff k (extendPhys A)) :
    d = 1 ∨ d = -1 :=
  (all_k_z_primitivity k).2.2.2 d hd

/-- Every integer functional vanishing on all positive-weight stars saturating `F_{6+k}` is a unique multiple of `F_{6+k}`. -/
theorem saturating_stars_span_hyperplane (k : Nat)
    (C : (Fin (6 + k) → Bool) → Int)
    (hC0 : C (fun _ => false) = 0)
    (hsatC : ∀ w : Fin (6 + k + 1) → Nat,
      (∀ e ∈ starFlowerEdges w, 0 < e.2.2) →
      closedFormLHS k (minCutEntropy (starFlowerEdges w) (starFlowerBdyRegion (6 + k + 1))) =
        closedFormRHS k (minCutEntropy (starFlowerEdges w) (starFlowerBdyRegion (6 + k + 1))) →
      evalPhys C (fun X => Int.ofNat (minCutEntropy (starFlowerEdges w) (starFlowerBdyRegion (6 + k + 1)) X)) = 0) :
    ∃ lam : Int,
      (∀ A : Fin (6 + k) → Bool, C A = lam * netCoeff k (extendPhys A)) ∧
      (∀ mu : Int, (∀ A : Fin (6 + k) → Bool, C A = mu * netCoeff k (extendPhys A)) → mu = lam) :=
  (all_k_codim1_unique_nullspace k C hC0 hsatC).1

/-- Any sum of two valid graph inequalities equal to a positive integer multiple of `F_{6+k}` consists of multiples of `F_{6+k}`. -/
theorem family_indecomposable (k : Nat)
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
    (hdecomp : ∀ A : Fin (6 + k) → Bool, Int.ofNat m * netCoeff k (extendPhys A) = Q1 A + Q2 A) :
    ∃ lam1 lam2 : Nat,
      lam1 + lam2 = m ∧
      (0 < lam1 ∨ 0 < lam2) ∧
      (∀ A : Fin (6 + k) → Bool, Q1 A = Int.ofNat lam1 * netCoeff k (extendPhys A)) ∧
      (∀ A : Fin (6 + k) → Bool, Q2 A = Int.ofNat lam2 * netCoeff k (extendPhys A)) :=
  all_k_conical_indecomposability k m hm Q1 Q2 hQ1_0 hQ2_0 hQ1_valid hQ2_valid hdecomp

/-- Packages validity, positivity on a star graph, primitivity, hyperplane spanning, and indecomposability for `F_{6+k}`. -/
structure FacetProperties (k : Nat) : Prop where
  valid_rat :
    ∀ {V : Nat} (edges : List (Fin V × Fin V × RatWeight)),
      (∀ e ∈ edges, (0 : RatWeight) ≤ e.2.2) →
      ∀ (bdyRegion : Fin V → Option (Fin (6 + k + 1))),
        closedFormRHS k (minCutEntropy edges bdyRegion) ≤
          closedFormLHS k (minCutEntropy edges bdyRegion)
  valid_nat :
    ∀ {V : Nat} (edges : List (Fin V × Fin V × Nat)),
      (∀ e ∈ edges, (0 : Nat) ≤ e.2.2) →
      ∀ (bdyRegion : Fin V → Option (Fin (6 + k + 1))),
        0 ≤ evalPhys (fun A => netCoeff k (extendPhys A))
              (fun X => Int.ofNat (minCutEntropy edges bdyRegion X))
  pos_on_star :
    ∃ w : Fin (6 + k + 1) → Nat,
      starFlowerEdges w ≠ [] ∧
      (∀ e ∈ starFlowerEdges w, 0 < e.2.2) ∧
      ValidBdyRegion (starFlowerBdyRegion (6 + k + 1)) ∧
      evalPhys (fun A => netCoeff k (extendPhys A))
        (fun X => Int.ofNat (minCutEntropy (starFlowerEdges w) (starFlowerBdyRegion (6 + k + 1)) X)) = 6
  primitive :
    ∀ (d : Int),
      (∀ A : Fin (6 + k) → Bool, d ∣ netCoeff k (extendPhys A)) →
      d = 1 ∨ d = -1
  stars_span_hyperplane :
    ∀ (C : (Fin (6 + k) → Bool) → Int),
      C (fun _ => false) = 0 →
      (∀ w : Fin (6 + k + 1) → Nat,
        (∀ e ∈ starFlowerEdges w, 0 < e.2.2) →
        closedFormLHS k (minCutEntropy (starFlowerEdges w) (starFlowerBdyRegion (6 + k + 1))) =
          closedFormRHS k (minCutEntropy (starFlowerEdges w) (starFlowerBdyRegion (6 + k + 1))) →
        evalPhys C (fun X => Int.ofNat (minCutEntropy (starFlowerEdges w) (starFlowerBdyRegion (6 + k + 1)) X)) = 0) →
      ∃ lam : Int,
        (∀ A : Fin (6 + k) → Bool, C A = lam * netCoeff k (extendPhys A)) ∧
        (∀ mu : Int, (∀ A : Fin (6 + k) → Bool, C A = mu * netCoeff k (extendPhys A)) → mu = lam)
  indecomposable :
    ∀ (m : Nat), 0 < m →
      ∀ (Q1 Q2 : (Fin (6 + k) → Bool) → Int),
        Q1 (fun _ => false) = 0 →
        Q2 (fun _ => false) = 0 →
        (∀ {V : Nat} (edges : List (Fin V × Fin V × Nat))
          (bdyRegion : Fin V → Option (Fin (6 + k + 1))),
          ValidBdyRegion bdyRegion →
          (∀ e ∈ edges, 0 < e.2.2) →
          0 ≤ evalPhys Q1 (fun X => Int.ofNat (minCutEntropy edges bdyRegion X))) →
        (∀ {V : Nat} (edges : List (Fin V × Fin V × Nat))
          (bdyRegion : Fin V → Option (Fin (6 + k + 1))),
          ValidBdyRegion bdyRegion →
          (∀ e ∈ edges, 0 < e.2.2) →
          0 ≤ evalPhys Q2 (fun X => Int.ofNat (minCutEntropy edges bdyRegion X))) →
        (∀ A : Fin (6 + k) → Bool, Int.ofNat m * netCoeff k (extendPhys A) = Q1 A + Q2 A) →
        ∃ lam1 lam2 : Nat,
          lam1 + lam2 = m ∧
          (0 < lam1 ∨ 0 < lam2) ∧
          (∀ A : Fin (6 + k) → Bool, Q1 A = Int.ofNat lam1 * netCoeff k (extendPhys A)) ∧
          (∀ A : Fin (6 + k) → Bool, Q2 A = Int.ofNat lam2 * netCoeff k (extendPhys A))

/-- `F_{6+k}` is a facet of the holographic entropy cone for every `k`, with a primitive coefficient vector. -/
theorem family_is_facet (k : Nat) : FacetProperties k where
  valid_rat := fun edges hw bdyRegion => family_valid_rat k edges hw bdyRegion
  valid_nat := fun edges hw bdyRegion => family_valid_nat k edges hw bdyRegion
  pos_on_star := family_pos_on_star k
  primitive := family_primitive k
  stars_span_hyperplane := saturating_stars_span_hyperplane k
  indecomposable := family_indecomposable k

end HECFacets
