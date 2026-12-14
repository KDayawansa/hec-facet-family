import HECFacets.StarGraphs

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


private theorem _flower_nat_arith {mc m d : Nat} (hcardL : mc = m + 1) (hcard : 4 ≤ mc) (hd_le : d ≤ m) :
    3 ≤ m ∧
    mc - 3 = m - 2 ∧
    m + (m - 2) = 2 * m - 2 ∧
    (∀ t f : Nat, t + f = 2 * m - 2 → t = d → f = (2 * m - 2) - d) ∧
    (∀ t f : Nat, t + f = 2 * m - 2 → f = d → t = (2 * m - 2) - d) ∧
    (d ≠ m → (if d ≤ (2 * m - 2) - d then d else (2 * m - 2) - d) + 2 * 0 = d) ∧
    ((if m ≤ (2 * m - 2) - m then m else (2 * m - 2) - m) + 2 * 1 = m) := by
  refine ⟨by omega, by omega, by omega, fun _ _ h1 h2 => by omega, fun _ _ h1 h2 => by omega,
          fun hne => by split <;> omega, by split <;> omega⟩

private theorem _bool_card_cases :
    (∀ b0 bO b5 : Bool, 6 ≤ 2 + 2 + (if b0 then 1 else 0) + 0 + 0 + (if b5 then 1 else 0) + (if bO then 1 else 0) →
      b0 = true ∨ bO = true) ∧
    (∀ b0 bO b5 : Bool, 6 ≤ 2 + 1 + (if b0 then 1 else 0) + 0 + 0 + (if b5 then 1 else 0) + (if bO then 1 else 0) →
      b0 = true ∧ bO = true) ∧
    (∀ b0 bO b5 : Bool, ¬ (6 ≤ 2 + 0 + (if b0 then 1 else 0) + 0 + 0 + (if b5 then 1 else 0) + (if bO then 1 else 0))) ∧
    (∀ b0 bO b5 : Bool, 6 ≤ 1 + 2 + (if b0 then 1 else 0) + 0 + 0 + (if b5 then 1 else 0) + (if bO then 1 else 0) →
      b0 = true ∧ bO = true) ∧
    (∀ b3 b4 b5 bO : Bool, 6 ≤ 1 + 1 + 0 + (if b3 then 1 else 0) + (if b4 then 1 else 0) + (if b5 then 1 else 0) + (if bO then 1 else 0) →
      b3 = true ∧ b4 = true ∧ b5 = true ∧ bO = true) ∧
    (∀ b3 b4 b5 : Bool, 6 ≤ 1 + 1 + 1 + (if b3 then 1 else 0) + (if b4 then 1 else 0) + (if b5 then 1 else 0) + 0 →
      b3 = true ∧ b4 = true ∧ b5 = true) ∧
    (∀ b0 b3 b4 b5 bO : Bool, 6 ≤ 1 + 0 + (if b0 then 1 else 0) + (if b3 then 1 else 0) + (if b4 then 1 else 0) + (if b5 then 1 else 0) + (if bO then 1 else 0) →
      b0 = true ∧ b3 = true ∧ b4 = true ∧ b5 = true ∧ bO = true) ∧
    (∀ b0 b5 bO : Bool, ¬ (6 ≤ 0 + 2 + (if b0 then 1 else 0) + 0 + 0 + (if b5 then 1 else 0) + (if bO then 1 else 0))) ∧
    (∀ b0 b3 b4 b5 bO : Bool, 6 ≤ 0 + 1 + (if b0 then 1 else 0) + (if b3 then 1 else 0) + (if b4 then 1 else 0) + (if b5 then 1 else 0) + (if bO then 1 else 0) →
      b0 = true ∧ b3 = true ∧ b4 = true ∧ b5 = true ∧ bO = true) ∧
    (∀ b0 b3 b4 b5 bO : Bool, ¬ (6 ≤ 0 + 0 + (if b0 then 1 else 0) + (if b3 then 1 else 0) + (if b4 then 1 else 0) + (if b5 then 1 else 0) + (if bO then 1 else 0))) :=
  ⟨fun b0 bO b5 => by cases b0 <;> cases bO <;> cases b5 <;> decide,
   fun b0 bO b5 => by cases b0 <;> cases bO <;> cases b5 <;> decide,
   fun b0 bO b5 => by cases b0 <;> cases bO <;> cases b5 <;> decide,
   fun b0 bO b5 => by cases b0 <;> cases bO <;> cases b5 <;> decide,
   fun b3 b4 b5 bO => by cases b3 <;> cases b4 <;> cases b5 <;> cases bO <;> decide,
   fun b3 b4 b5 => by cases b3 <;> cases b4 <;> cases b5 <;> decide,
   fun b0 b3 b4 b5 bO => by cases b0 <;> cases b3 <;> cases b4 <;> cases b5 <;> cases bO <;> decide,
   fun b0 b5 bO => by cases b0 <;> cases b5 <;> cases bO <;> decide,
   fun b0 b3 b4 b5 bO => by cases b0 <;> cases b3 <;> cases b4 <;> cases b5 <;> cases bO <;> decide,
   fun b0 b3 b4 b5 bO => by cases b0 <;> cases b3 <;> cases b4 <;> cases b5 <;> cases bO <;> decide⟩

/-!
Proves that the four families of positive-weight star graphs (two-arm stars, lifted base stars,
role-classified four- and five-arm stars, and `(2p - 3, 1, ..., 1)` weighted stars on even sets
of size `2p ≥ 6`) saturate `F_{6+k}` for every `k : Nat`.
-/

/-! ## Section 1: Subset Cardinality, `trueElems`, and Star/Flower Weight Constructors -/

/-- Number of parties `p : Fin P` satisfying `M p = true`. -/
def cardBool {P : Nat} (M : Fin P → Bool) : Nat :=
  sumFin P (fun p => if M p then 1 else 0)

/-- Strictly increasing list of elements `p : Fin P` with `pred p = true`. -/
def trueElems {P : Nat} (pred : Fin P → Bool) : List (Fin P) :=
  (listOfFin P id).filter pred

theorem mem_trueElems_iff {P : Nat} (pred : Fin P → Bool) (p : Fin P) :
    p ∈ trueElems pred ↔ pred p = true := by
  have mem_listOfFin_id {P : Nat} (p : Fin P) : p ∈ listOfFin P id := by
    have listOfFin_map {α β : Type} (n : Nat) (f : Fin n → α) (g : α → β) :
        listOfFin n (fun i => g (f i)) = (listOfFin n f).map g := by
      induction n with
      | zero => rfl
      | succ m ih =>
        simp only [listOfFin, List.map_append, List.map_cons, List.map_nil]
        rw [ih (fun i => f i.castSucc)]
    induction P with
    | zero => exact Fin.elim0 p
    | succ n ih =>
      simp only [listOfFin, List.mem_append, List.mem_singleton]
      refine Fin.lastCases ?_ ?_ p
      · exact Or.inr rfl
      · intro j
        have hmap : listOfFin n (fun i : Fin n => (id i.castSucc : Fin (n + 1))) =
            (listOfFin n id).map Fin.castSucc :=
          listOfFin_map n id Fin.castSucc
        rw [hmap]
        exact Or.inl (List.mem_map.mpr ⟨j, ih j, rfl⟩)
  unfold trueElems
  rw [List.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨mem_listOfFin_id p, h⟩⟩

theorem pairwise_lt_listOfFin_id (P : Nat) :
    List.Pairwise (fun a b : Fin P => a.val < b.val) (listOfFin P id) := by
  have listOfFin_map {α β : Type} (n : Nat) (f : Fin n → α) (g : α → β) :
      listOfFin n (fun i => g (f i)) = (listOfFin n f).map g := by
    induction n with
    | zero => rfl
    | succ m ih =>
      simp only [listOfFin, List.map_append, List.map_cons, List.map_nil]
      rw [ih (fun i => f i.castSucc)]
  induction P with
  | zero => exact List.Pairwise.nil
  | succ n ih =>
    have hmap : listOfFin n (fun i : Fin n => (id i.castSucc : Fin (n + 1))) =
        (listOfFin n id).map Fin.castSucc :=
      listOfFin_map n id Fin.castSucc
    simp only [listOfFin]
    rw [hmap, List.pairwise_append]
    refine ⟨List.Pairwise.map Fin.castSucc (fun a b h => h) ih,
            List.pairwise_singleton _ _, ?_⟩
    intro a ha b hb
    rcases List.mem_map.mp ha with ⟨j, _, rfl⟩
    rcases List.mem_singleton.mp hb with rfl
    exact j.isLt

theorem pairwise_lt_trueElems {P : Nat} (pred : Fin P → Bool) :
    List.Pairwise (fun a b : Fin P => a.val < b.val) (trueElems pred) :=
  List.Pairwise.filter pred (pairwise_lt_listOfFin_id P)

theorem length_trueElems {P : Nat} (pred : Fin P → Bool) :
    (trueElems pred).length = cardBool pred := by
  have listOfFin_map {α β : Type} (n : Nat) (f : Fin n → α) (g : α → β) :
      listOfFin n (fun i => g (f i)) = (listOfFin n f).map g := by
    induction n with
    | zero => rfl
    | succ m ih =>
      simp only [listOfFin, List.map_append, List.map_cons, List.map_nil]
      rw [ih (fun i => f i.castSucc)]
  unfold trueElems cardBool
  induction P with
  | zero => rfl
  | succ n ih =>
    have hmap : listOfFin n (fun i : Fin n => (id i.castSucc : Fin (n + 1))) =
        (listOfFin n id).map Fin.castSucc :=
      listOfFin_map n id Fin.castSucc
    have hfilt_map : ((listOfFin n id).map Fin.castSucc).filter pred =
        ((listOfFin n id).filter (fun i => pred i.castSucc)).map Fin.castSucc := by
      rw [List.filter_map]
      rfl
    simp only [listOfFin, sumFin, List.filter_append, hmap, hfilt_map,
               List.length_append, List.length_map]
    rw [ih (fun i => pred i.castSucc)]
    cases hlast : pred (Fin.last n) <;> simp [List.filter, hlast]

/-- 2-arm unit Bell-pair star weight assignment `K_2(u, v)` (`u ≠ v`). -/
def wBellPair {P : Nat} (u v : Fin P) (p : Fin P) : Nat :=
  (if p == u then 1 else 0) + (if p == v then 1 else 0)

/-- Unit-weight multi-arm star `K_m(M)` (`1` on `M`, `0` outside `M`). -/
def wUnitStar {P : Nat} (M : Fin P → Bool) (p : Fin P) : Nat :=
  if M p then 1 else 0

/-- Weighted star on `M` giving arm weight `|M| - 3` to `h` and `1` to each other element of `M`. -/
def wFlower {P : Nat} (M : Fin P → Bool) (h : Fin P) (p : Fin P) : Nat :=
  if M p then (if p == h then cardBool M - 3 else 1) else 0

theorem wFlower_eq_wUnitStar_of_card4 {P : Nat} (M : Fin P → Bool) (h : Fin P)
    (hcard : cardBool M = 4) :
    wFlower M h = wUnitStar M := by
  funext p
  unfold wFlower wUnitStar
  rw [hcard]
  cases M p <;> cases (p == h) <;> rfl

/-- Boolean predicate checking whether `X` strictly separates `h` from `M \ {h}`
    (i.e. `∀ q ∈ M, q ≠ h → X q ≠ X h`). -/
def isSeparating {P : Nat} (M : Fin P → Bool) (h : Fin P) (X : Fin P → Bool) : Bool :=
  allFin P (fun q => if M q && (q != h) then X q != X h else true)

/-- `0/1`-valued separation indicator `1[X separates h from M \ {h}]`. -/
def sepFun {P : Nat} (M : Fin P → Bool) (h : Fin P) (X : Fin P → Bool) : Nat :=
  if isSeparating M h X then 1 else 0

/-! ## Section 2: Two-arm stars and the weighted-star separation identity -/

theorem sumFin_ite_eq {P : Nat} (u : Fin P) (f : Fin P → Nat) :
    sumFin P (fun p => if p == u then f p else 0) = f u := by
  induction P with
  | zero => exact Fin.elim0 u
  | succ n ih =>
    simp only [sumFin]
    refine Fin.lastCases ?_ ?_ u
    · have h0 : sumFin n (fun i : Fin n => if i.castSucc == Fin.last n then f i.castSucc else 0) =
          sumFin n (fun _ => 0) := by
        apply sumFin_congr; intro i
        have hne : i.castSucc ≠ Fin.last n := fun h => Nat.ne_of_lt i.isLt (congrArg Fin.val h)
        simp [beq_false_of_ne hne]
      have hz : ∀ m : Nat, sumFin m (fun _ => 0) = 0 := by
        intro m; induction m with | zero => rfl | succ m ihm => simp [sumFin, ihm]
      rw [h0, hz]; simp
    · intro j
      have hlast : (Fin.last n == j.castSucc) = false :=
        beq_false_of_ne (fun h => Nat.ne_of_lt j.isLt (congrArg Fin.val h).symm)
      have hcast : sumFin n (fun i : Fin n => if i.castSucc == j.castSucc then f i.castSucc else 0) =
          sumFin n (fun i : Fin n => if i == j then f i.castSucc else 0) := by
        apply sumFin_congr; intro i
        by_cases hij : i = j
        · subst hij; simp
        · have hne : i.castSucc ≠ j.castSucc := fun h => hij (Fin.ext (by simpa using congrArg Fin.val h))
          simp [beq_false_of_ne hij, beq_false_of_ne hne]
      rw [hlast, hcast, ih j (fun i => f i.castSucc)]
      simp

theorem sumFin_add_nat (n : Nat) (f g : Fin n → Nat) :
    sumFin n (fun i => f i + g i) = sumFin n f + sumFin n g := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [sumFin, ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    omega

/-- For any two parties `u, v : Fin P`, `starEntropy (wBellPair u v) X = boolDist (X u) (X v)`. -/
theorem starEntropy_wBellPair {P : Nat} {u v : Fin P} (_hne : u ≠ v) (X : Fin P → Bool) :
    starEntropy (wBellPair u v) X = boolDist (X u) (X v) := by
  have hT : starSumTrue (wBellPair u v) X =
      (if X u then 1 else 0) + (if X v then 1 else 0) := by
    unfold starSumTrue wBellPair
    have hsplit : sumFin P (fun p => if X p then (if p == u then 1 else 0) + (if p == v then 1 else 0) else 0) =
        sumFin P (fun p => (if p == u then (if X p then 1 else 0) else 0) +
                           (if p == v then (if X p then 1 else 0) else 0)) := by
      apply sumFin_congr; intro p
      cases X p <;> cases (p == u) <;> cases (p == v) <;> rfl
    rw [hsplit, sumFin_add_nat, sumFin_ite_eq u, sumFin_ite_eq v]
  have hTot : starTotalWeight (wBellPair u v) = 2 := by
    unfold starTotalWeight wBellPair
    rw [sumFin_add_nat, sumFin_ite_eq u (fun _ => 1), sumFin_ite_eq v (fun _ => 1)]
  rw [starEntropy_eq_min_total_sub, hT, hTot]
  unfold boolDist
  cases X u <;> cases X v <;> decide

/-! ## Section 4: Party-role reduction for tuple star graphs -/

/-- Maps each party in `Fin (6 + k + 1)` to one of nine roles: base parties 1..6 (`0..5`), A-ladder (`6`), B-ladder (`7`), or purifier (`8`). -/
def partyRole (k : Nat) (p : Fin (6 + k + 1)) : Fin 9 :=
  if hlt : p.val < 6 then ⟨p.val, Nat.lt_trans hlt (by decide)⟩
  else if p.val = 6 + k then finOfNat9 8
  else if (p.val - 6) % 2 = 0 then finOfNat9 6
  else finOfNat9 7

/-- Map `partyRole` to its coarse `k = 0` representative in `Fin 7`. -/
def baseRepOfPartyRole (r : Fin 9) : Fin 7 :=
  if h : r.val < 6 then ⟨r.val, Nat.lt_trans h (by decide)⟩
  else if r.val = 6 then finOfNat7 1
  else if r.val = 7 then finOfNat7 2
  else finOfNat7 6

/-- Build a party weight assignment `Fin P → Nat` from a tuple `pts : Fin r → Fin P` and slot weights `slotW : Fin r → Nat`. -/
def tupleWeight {P r : Nat} (pts : Fin r → Fin P) (slotW : Fin r → Nat) (p : Fin P) : Nat :=
  sumFin r (fun i => if pts i == p then slotW i else 0)

/-- Local slot-entropy function on `r`-bit patterns `bits : Fin r → Bool`. -/
def slotStarEntropy {r : Nat} (slotW : Fin r → Nat) (bits : Fin r → Bool) : Nat :=
  Nat.min (sumFin r (fun i => if bits i then slotW i else 0))
          (sumFin r (fun i => if bits i then 0 else slotW i))

theorem starEntropy_tupleWeight {P r : Nat} (pts : Fin r → Fin P) (slotW : Fin r → Nat)
    (X : Fin P → Bool) :
    starEntropy (tupleWeight pts slotW) X = slotStarEntropy slotW (fun i => X (pts i)) := by
  have starSumTrue_tupleWeight {P r : Nat} (pts : Fin r → Fin P) (slotW : Fin r → Nat)
      (X : Fin P → Bool) :
      starSumTrue (tupleWeight pts slotW) X =
        sumFin r (fun i => if X (pts i) then slotW i else 0) := by
    unfold starSumTrue tupleWeight
    induction r with
    | zero =>
      have hz : sumFin P (fun p => if X p then 0 else 0) = 0 := by
        have hcongr : sumFin P (fun p => if X p then 0 else 0) = sumFin P (fun _ => 0) :=
          sumFin_congr P _ _ (fun p => by cases X p <;> rfl)
        rw [hcongr]
        have h0 : ∀ n, sumFin n (fun _ => 0) = 0 := fun n => by
          induction n with | zero => rfl | succ m ihm => simp [sumFin, ihm]
        exact h0 P
      exact hz
    | succ m ih =>
      simp only [sumFin]
      have hsplit : sumFin P (fun p =>
          if X p then
            sumFin m (fun i => if pts i.castSucc == p then slotW i.castSucc else 0) +
              (if pts (Fin.last m) == p then slotW (Fin.last m) else 0)
          else 0) =
        sumFin P (fun p =>
          (if X p then sumFin m (fun i => if pts i.castSucc == p then slotW i.castSucc else 0) else 0) +
          (if p == pts (Fin.last m) then (if X p then slotW (Fin.last m) else 0) else 0)) := by
        apply sumFin_congr; intro p
        by_cases hp : pts (Fin.last m) = p
        · subst hp; cases X (pts (Fin.last m)) <;> simp
        · have hne : p ≠ pts (Fin.last m) := fun h => hp h.symm
          cases X p <;> simp [beq_false_of_ne hp, beq_false_of_ne hne]
      rw [hsplit, sumFin_add_nat, ih (fun i => pts i.castSucc) (fun i => slotW i.castSucc),
          sumFin_ite_eq (pts (Fin.last m))]
  have hT := starSumTrue_tupleWeight pts slotW X
  have hF : starSumFalse (tupleWeight pts slotW) X =
      sumFin r (fun i => if X (pts i) then 0 else slotW i) := by
    have heq1 : starSumFalse (tupleWeight pts slotW) X =
        starSumTrue (tupleWeight pts slotW) (fun p => !(X p)) := by
      unfold starSumFalse starSumTrue
      apply sumFin_congr; intro p; cases hxp : X p <;> simp [hxp]
    rw [heq1, starSumTrue_tupleWeight pts slotW (fun p => !(X p))]
    apply sumFin_congr; intro i; cases X (pts i) <;> simp
  unfold starEntropy slotStarEntropy
  rw [hT, hF]

/-- Evaluates `F_{6+k}` on an `r`-slot functional using only the `partyRole` signature of a sorted `r`-tuple. -/
def evalPartyRoleFunctional (r : Nat) (sig : Fin r → Fin 9) (g : (Fin r → Bool) → Nat) : Int :=
  let gBase0 : (Fin 7 → Bool) → Nat := fun X0 => g (fun i => X0 (baseRepOfPartyRole (sig i)))
  let coarseVal : Int :=
    Int.ofNat (closedFormLHS 0 gBase0) - Int.ofNat (closedFormRHS 0 gBase0)
  let bZ0C : Fin r → Bool := fun i =>
    (sig i).val == 3 || (sig i).val == 4 || (sig i).val == 5 || (sig i).val == 6
  let bZ0  : Fin r → Bool := fun i =>
    (sig i).val == 3 || (sig i).val == 4 || (sig i).val == 6
  let b345 : Fin r → Bool := fun i =>
    (sig i).val == 3 || (sig i).val == 4 || (sig i).val == 5
  let b34  : Fin r → Bool := fun i =>
    (sig i).val == 3 || (sig i).val == 4
  let diffZ0 : Int :=
    (Int.ofNat (g bZ0C) - Int.ofNat (g bZ0)) - (Int.ofNat (g b345) - Int.ofNat (g b34))
  let stepTerm (idx : Fin r) : Int :=
    if (sig idx).val == 6 then
      let condBit (i : Fin r) : Bool :=
        if (sig i).val == 2 || (sig i).val == 3 || (sig i).val == 4 then true
        else if (sig i).val == 6 then decide (idx.val < i.val)
        else if (sig i).val == 7 then decide (i.val < idx.val)
        else false
      let c0  : Fin r → Bool := condBit
      let ca  : Fin r → Bool := fun i => condBit i || (i == idx)
      let c5  : Fin r → Bool := fun i => condBit i || ((sig i).val == 5)
      let ca5 : Fin r → Bool := fun i => condBit i || (i == idx) || ((sig i).val == 5)
      (Int.ofNat (g ca) + Int.ofNat (g c5)) - (Int.ofNat (g c0) + Int.ofNat (g ca5))
    else 0
  coarseVal + diffZ0 + sumFinW r stepTerm

/-- `k`-independent `partyRole` star/flower evaluator `F_{6+k}(Star(pts, slotW))`. -/
def evalPartyRoleStar (r : Nat) (sig : Fin r → Fin 9) (slotW : Fin r → Nat) : Int :=
  evalPartyRoleFunctional r sig (slotStarEntropy slotW)

private def fixedDiffInt (k : Nat) (S : (Fin (6 + k + 1) → Bool) → Nat) : Int :=
  (2 * Int.ofNat (S (sub_134B k)) + Int.ofNat (S (sub_136B k)) + 3 * Int.ofNat (S (sub_145 k)) +
   2 * Int.ofNat (S (sub_146 k)) + Int.ofNat (S (sub_246A k)) + Int.ofNat (S (sub_346B k)) +
   Int.ofNat (S (sub_356B k)) + 2 * Int.ofNat (S (sub_1256A k)) + Int.ofNat (S (sub_245A k)) +
   3 * Int.ofNat (S (sub_345B k))) -
  (Int.ofNat (S (sub_2A k)) + 2 * Int.ofNat (S (sub_14 k)) + Int.ofNat (S (sub_15 k)) +
   2 * Int.ofNat (S (sub_16 k)) + 2 * Int.ofNat (S (sub_34B k)) + Int.ofNat (S (sub_35B k)) +
   Int.ofNat (S (sub_36B k)) + Int.ofNat (S (sub_46 k)) + Int.ofNat (S (sub_256A k)) +
   2 * Int.ofNat (S (sub_1345B k)) + Int.ofNat (S (sub_1346B k)) + 2 * Int.ofNat (S (sub_12456A k)) +
   2 * Int.ofNat (S (sub_45 k)) + Int.ofNat (S (sub_3456B k)))

/-- Reduces the evaluation of `F_{6+k}` on any sorted `r`-tuple functional to `evalPartyRoleFunctional`. -/
theorem closedFormDiff_eq_evalPartyRoleFunctional (k r : Nat)
    (pts : Fin r → Fin (6 + k + 1))
    (hinc : ∀ i j : Fin r, i.val < j.val → (pts i).val < (pts j).val)
    (g : (Fin r → Bool) → Nat) :
    let S : (Fin (6 + k + 1) → Bool) → Nat := fun X => g (fun i => X (pts i))
    Int.ofNat (closedFormLHS k S) - Int.ofNat (closedFormRHS k S) =
      evalPartyRoleFunctional r (fun i => partyRole k (pts i)) g := by
  have partyRole_base0_atoms :
      ∀ q : Fin 9,
        let b0 := baseRepOfPartyRole q
        ((q.val == 0) = (b0.val == 0)) ∧
        ((q.val == 3) = (b0.val == 3)) ∧
        ((q.val == 4) = (b0.val == 4)) ∧
        ((q.val == 5) = (b0.val == 5)) ∧
        ((q.val == 1 || q.val == 6) = inAAll 0 b0) ∧
        ((q.val == 2 || q.val == 7) = inBAll 0 b0) ∧
        (sub_Z0C 0 b0 = (q.val == 3 || q.val == 4 || q.val == 5)) ∧
        (sub_Z0 0 b0 = (q.val == 3 || q.val == 4)) := by
    decide +revert
  have party_atoms_eq_base0 (k : Nat) (p : Fin (6 + k + 1)) :
      let b0 := baseRepOfPartyRole (partyRole k p)
      ((p.val == 0) = (b0.val == 0)) ∧
      ((p.val == 3) = (b0.val == 3)) ∧
      ((p.val == 4) = (b0.val == 4)) ∧
      ((p.val == 5) = (b0.val == 5)) ∧
      (inAAll k p = inAAll 0 b0) ∧
      (inBAll k p = inBAll 0 b0) ∧
      (sub_Z0C k p = ((partyRole k p).val == 3 || (partyRole k p).val == 4 || (partyRole k p).val == 5 || (partyRole k p).val == 6)) ∧
      (sub_Z0 k p = ((partyRole k p).val == 3 || (partyRole k p).val == 4 || (partyRole k p).val == 6)) := by
    have partyRole_val_formula (k : Nat) (p : Fin (6 + k + 1)) :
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
    have hrv := partyRole_val_formula k p
    rcases partyRole_base0_atoms (partyRole k p) with ⟨a0, a3, a4, a5, aA, aB, _, _⟩
    dsimp only at a0 a3 a4 a5 aA aB ⊢
    rw [← a0, ← a3, ← a4, ← a5, ← aA, ← aB, hrv]
    rcases p with ⟨pv, hpv⟩
    unfold sub_Z0C sub_Z0 inAAll inBAll inZRem; dsimp only
    by_cases h6 : pv < 6
    · have hn6 : ¬ (6 ≤ pv) := Nat.not_le_of_gt h6
      have hf6 : ∀ q : Fin 6,
          ((q.val == 1) = (q.val == 1 || q.val == 6)) ∧
          ((q.val == 2) = (q.val == 2 || q.val == 7)) ∧
          ((q.val == 3 || q.val == 4 || q.val == 5) = (q.val == 3 || q.val == 4 || q.val == 5 || q.val == 6)) ∧
          ((q.val == 3 || q.val == 4) = (q.val == 3 || q.val == 4 || q.val == 6)) := by decide +revert
      have hq := hf6 ⟨pv, h6⟩
      dsimp only at hq
      simp only [h6, decide_eq_false hn6, Bool.false_and, Bool.or_false, ↓reduceIte]
      exact ⟨trivial, trivial, trivial, trivial, hq.1, hq.2.1, hq.2.2.1, hq.2.2.2⟩
    · simp only [h6, ↓reduceIte]
      have hg : 6 ≤ pv := Nat.le_of_not_lt h6
      rcases _nat_ge6_props hg with ⟨_, n0, n1, n2, n3, n4, n5⟩
      by_cases hO : pv = 6 + k
      · subst hO
        simp [Nat.lt_irrefl, beq_false_of_ne n0, beq_false_of_ne n1, beq_false_of_ne n2,
              beq_false_of_ne n3, beq_false_of_ne n4, beq_false_of_ne n5]
      · have hlt : pv < 6 + k := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hpv) hO
        by_cases hev : (pv - 6) % 2 = 0
        · simp [hO, hg, hlt, hev, Nat.zero_le, beq_false_of_ne n0, beq_false_of_ne n1,
                beq_false_of_ne n2, beq_false_of_ne n3, beq_false_of_ne n4, beq_false_of_ne n5]
        · have hodd : (pv - 6) % 2 = 1 := by omega
          simp [hO, hg, hlt, hodd, beq_false_of_ne n0, beq_false_of_ne n1,
                beq_false_of_ne n2, beq_false_of_ne n3, beq_false_of_ne n4, beq_false_of_ne n5]
  have fixedDiffInt_eq_base0 (k r : Nat) (pts : Fin r → Fin (6 + k + 1))
      (g : (Fin r → Bool) → Nat) :
      fixedDiffInt k (fun X => g (fun i => X (pts i))) =
        fixedDiffInt 0 (fun X0 => g (fun i => X0 (baseRepOfPartyRole (partyRole k (pts i))))) := by
    have hsub : ∀ p : Fin (6 + k + 1),
        let b0 := baseRepOfPartyRole (partyRole k p)
        sub_134B k p = sub_134B 0 b0 ∧ sub_136B k p = sub_136B 0 b0 ∧
        sub_145 k p = sub_145 0 b0 ∧ sub_146 k p = sub_146 0 b0 ∧
        sub_246A k p = sub_246A 0 b0 ∧ sub_346B k p = sub_346B 0 b0 ∧
        sub_356B k p = sub_356B 0 b0 ∧ sub_1256A k p = sub_1256A 0 b0 ∧
        sub_245A k p = sub_245A 0 b0 ∧ sub_345B k p = sub_345B 0 b0 ∧
        sub_2A k p = sub_2A 0 b0 ∧ sub_14 k p = sub_14 0 b0 ∧
        sub_15 k p = sub_15 0 b0 ∧ sub_16 k p = sub_16 0 b0 ∧
        sub_34B k p = sub_34B 0 b0 ∧ sub_35B k p = sub_35B 0 b0 ∧
        sub_36B k p = sub_36B 0 b0 ∧ sub_46 k p = sub_46 0 b0 ∧
        sub_256A k p = sub_256A 0 b0 ∧ sub_1345B k p = sub_1345B 0 b0 ∧
        sub_1346B k p = sub_1346B 0 b0 ∧ sub_12456A k p = sub_12456A 0 b0 ∧
        sub_45 k p = sub_45 0 b0 ∧ sub_3456B k p = sub_3456B 0 b0 := by
      intro p
      rcases party_atoms_eq_base0 k p with ⟨h0, h3, h4, h5, hA, hB, _, _⟩
      dsimp only at h0 h3 h4 h5 hA hB ⊢
      unfold sub_134B sub_136B sub_145 sub_146 sub_246A sub_346B sub_356B sub_1256A sub_245A sub_345B
             sub_2A sub_14 sub_15 sub_16 sub_34B sub_35B sub_36B sub_46 sub_256A sub_1345B sub_1346B
             sub_12456A sub_45 sub_3456B
      rw [h0, h3, h4, h5, hA, hB]
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
             rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    unfold fixedDiffInt; dsimp only
    simp only [
      show (fun i => sub_134B k (pts i)) = (fun i => sub_134B 0 (baseRepOfPartyRole (partyRole k (pts i)))) from funext (fun i => (hsub (pts i)).1),
      show (fun i => sub_136B k (pts i)) = (fun i => sub_136B 0 (baseRepOfPartyRole (partyRole k (pts i)))) from funext (fun i => (hsub (pts i)).2.1),
      show (fun i => sub_145 k (pts i)) = (fun i => sub_145 0 (baseRepOfPartyRole (partyRole k (pts i)))) from funext (fun i => (hsub (pts i)).2.2.1),
      show (fun i => sub_146 k (pts i)) = (fun i => sub_146 0 (baseRepOfPartyRole (partyRole k (pts i)))) from funext (fun i => (hsub (pts i)).2.2.2.1),
      show (fun i => sub_246A k (pts i)) = (fun i => sub_246A 0 (baseRepOfPartyRole (partyRole k (pts i)))) from funext (fun i => (hsub (pts i)).2.2.2.2.1),
      show (fun i => sub_346B k (pts i)) = (fun i => sub_346B 0 (baseRepOfPartyRole (partyRole k (pts i)))) from funext (fun i => (hsub (pts i)).2.2.2.2.2.1),
      show (fun i => sub_356B k (pts i)) = (fun i => sub_356B 0 (baseRepOfPartyRole (partyRole k (pts i)))) from funext (fun i => (hsub (pts i)).2.2.2.2.2.2.1),
      show (fun i => sub_1256A k (pts i)) = (fun i => sub_1256A 0 (baseRepOfPartyRole (partyRole k (pts i)))) from funext (fun i => (hsub (pts i)).2.2.2.2.2.2.2.1),
      show (fun i => sub_245A k (pts i)) = (fun i => sub_245A 0 (baseRepOfPartyRole (partyRole k (pts i)))) from funext (fun i => (hsub (pts i)).2.2.2.2.2.2.2.2.1),
      show (fun i => sub_345B k (pts i)) = (fun i => sub_345B 0 (baseRepOfPartyRole (partyRole k (pts i)))) from funext (fun i => (hsub (pts i)).2.2.2.2.2.2.2.2.2.1),
      show (fun i => sub_2A k (pts i)) = (fun i => sub_2A 0 (baseRepOfPartyRole (partyRole k (pts i)))) from funext (fun i => (hsub (pts i)).2.2.2.2.2.2.2.2.2.2.1),
      show (fun i => sub_14 k (pts i)) = (fun i => sub_14 0 (baseRepOfPartyRole (partyRole k (pts i)))) from funext (fun i => (hsub (pts i)).2.2.2.2.2.2.2.2.2.2.2.1),
      show (fun i => sub_15 k (pts i)) = (fun i => sub_15 0 (baseRepOfPartyRole (partyRole k (pts i)))) from funext (fun i => (hsub (pts i)).2.2.2.2.2.2.2.2.2.2.2.2.1),
      show (fun i => sub_16 k (pts i)) = (fun i => sub_16 0 (baseRepOfPartyRole (partyRole k (pts i)))) from funext (fun i => (hsub (pts i)).2.2.2.2.2.2.2.2.2.2.2.2.2.1),
      show (fun i => sub_34B k (pts i)) = (fun i => sub_34B 0 (baseRepOfPartyRole (partyRole k (pts i)))) from funext (fun i => (hsub (pts i)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1),
      show (fun i => sub_35B k (pts i)) = (fun i => sub_35B 0 (baseRepOfPartyRole (partyRole k (pts i)))) from funext (fun i => (hsub (pts i)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1),
      show (fun i => sub_36B k (pts i)) = (fun i => sub_36B 0 (baseRepOfPartyRole (partyRole k (pts i)))) from funext (fun i => (hsub (pts i)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1),
      show (fun i => sub_46 k (pts i)) = (fun i => sub_46 0 (baseRepOfPartyRole (partyRole k (pts i)))) from funext (fun i => (hsub (pts i)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1),
      show (fun i => sub_256A k (pts i)) = (fun i => sub_256A 0 (baseRepOfPartyRole (partyRole k (pts i)))) from funext (fun i => (hsub (pts i)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1),
      show (fun i => sub_1345B k (pts i)) = (fun i => sub_1345B 0 (baseRepOfPartyRole (partyRole k (pts i)))) from funext (fun i => (hsub (pts i)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1),
      show (fun i => sub_1346B k (pts i)) = (fun i => sub_1346B 0 (baseRepOfPartyRole (partyRole k (pts i)))) from funext (fun i => (hsub (pts i)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1),
      show (fun i => sub_12456A k (pts i)) = (fun i => sub_12456A 0 (baseRepOfPartyRole (partyRole k (pts i)))) from funext (fun i => (hsub (pts i)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1),
      show (fun i => sub_45 k (pts i)) = (fun i => sub_45 0 (baseRepOfPartyRole (partyRole k (pts i)))) from funext (fun i => (hsub (pts i)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1),
      show (fun i => sub_3456B k (pts i)) = (fun i => sub_3456B 0 (baseRepOfPartyRole (partyRole k (pts i)))) from funext (fun i => (hsub (pts i)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)
    ]
  have partyRole_val_formula (k : Nat) (p : Fin (6 + k + 1)) :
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
  have closedFormDiff_decompose (k : Nat) (S : (Fin (6 + k + 1) → Bool) → Nat) :
      Int.ofNat (closedFormLHS k S) - Int.ofNat (closedFormRHS k S) =
        fixedDiffInt k S +
        (Int.ofNat (S (sub_Z0C k)) - Int.ofNat (S (sub_Z0 k))) +
        sumFinW (familySteps k) (fun t =>
          (Int.ofNat (S (sub_ZB_diag k t.val)) + Int.ofNat (S (sub_ZBC_stepL k t.val))) -
          (Int.ofNat (S (sub_ZB_stepR k t.val)) + Int.ofNat (S (sub_ZBC_stepR k t.val)))) := by
    have sumFinW_cast_succ_eq {n m : Nat} (h : m = n + 1) (f : Nat → Nat) :
        sumFinW m (fun t => f t.val) = sumFinW n (fun t => f t.val) + f n := by
      subst h; rfl
    have sumFinW_cast_eq {n m : Nat} (h : n = m) (f : Nat → Nat) :
        sumFinW n (fun t => f t.val) = sumFinW m (fun t => f t.val) := by
      subst h; rfl
    have sub_Z0_zero_eq_sub_45 : sub_Z0 0 = sub_45 0 := by
      funext ⟨pv, hpv⟩
      unfold sub_Z0 sub_45 inZRem; dsimp only
      by_cases hge : 6 ≤ pv
      · have hnl : ¬ (pv < 6) := Nat.not_lt_of_ge hge
        simp [hge, hnl]
      · simp [hge]
    have sub_ZB_stepR_last_odd (k : Nat) (hodd : k % 2 = 1) :
        sub_ZB_stepR k (bCount k) = sub_345B k := by
      funext ⟨pv, hpv⟩
      unfold sub_ZB_stepR sub_345B inZRem inBPre inBAll bCount; dsimp only
      by_cases h6 : 6 ≤ pv ∧ pv < 6 + k
      · rcases h6 with ⟨hge6, hlt⟩
        by_cases hev : (pv - 6) % 2 = 0
        · have hnle : ¬ (k / 2 + 1 ≤ (pv - 6) / 2) := by omega
          simp [hge6, hlt, hev, hnle]
        · have hodd_p : (pv - 6) % 2 = 1 ∧ (pv - 7) / 2 < k / 2 := by omega
          simp [hge6, hlt, hodd_p.1, hodd_p.2]
      · by_cases hge6 : 6 ≤ pv
        · have hnlt : ¬ (pv < 6 + k) := fun h => h6 ⟨hge6, h⟩
          simp [hge6, hnlt]
        · simp [hge6]
    have sub_ZBC_stepL_last_odd (k : Nat) (hodd : k % 2 = 1) :
        sub_ZBC_stepL k (bCount k) = sub_3456B k := by
      funext p
      have h1 : sub_ZBC_stepL k (bCount k) p = (sub_ZB_stepR k (bCount k) p || (p.val == 5)) := rfl
      rw [h1, sub_ZB_stepR_last_odd k hodd]
      unfold sub_345B sub_3456B
      cases (p.val == 3) <;> cases (p.val == 4) <;> cases (p.val == 5) <;> cases (inBAll k p) <;> rfl
    have evalWeightedTerms_listOfNat_one {α : Type} (S : α → Nat) (n : Nat) (f : Nat → α) :
        evalWeightedTerms S (listOfNat n (fun i => (1, f i))) = sumFinW n (fun t => S (f t.val)) := by
      unfold listOfNat
      induction n with
      | zero => rfl
      | succ m ih =>
        have hsnoc : listOfFin (m + 1) (fun i : Fin (m + 1) => (1, f i.val)) =
            listOfFin m (fun i : Fin m => (1, f i.val)) ++ [(1, f m)] := rfl
        rw [hsnoc, evalWeightedTerms_append, ih]
        simp only [sumFinW, evalWeightedTerms, nsmulW, Nat.zero_add, Nat.add_zero]
        rfl
    have sumFinW_int_sub {n : Nat} (f1 f2 : Fin n → Nat) :
        Int.ofNat (sumFinW n f1) - Int.ofNat (sumFinW n f2) =
          sumFinW n (fun i => Int.ofNat (f1 i) - Int.ofNat (f2 i)) := by
      induction n with
      | zero => rfl
      | succ m ih =>
        simp only [sumFinW]
        have hprev := ih (fun i => f1 i.castSucc) (fun i => f2 i.castSucc)
        change Int.ofNat (sumFinW m (fun i => f1 i.castSucc) + f1 (Fin.last m)) -
               Int.ofNat (sumFinW m (fun i => f2 i.castSucc) + f2 (Fin.last m)) =
               sumFinW m (fun i => Int.ofNat (f1 i.castSucc) - Int.ofNat (f2 i.castSucc)) +
               (Int.ofNat (f1 (Fin.last m)) - Int.ofNat (f2 (Fin.last m)))
        rw [← hprev]
        simp only [Int.ofNat_eq_natCast, Int.natCast_add]
        omega
    unfold closedFormLHS closedFormRHS closedFormTermsL closedFormTermsR fixedDiffInt
    simp only [evalWeightedTerms_append, evalWeightedTerms_listOfNat_one]
    have hz0_branch : evalWeightedTerms S (if k = 0 then [(3, sub_45 k)] else [(2, sub_45 k), (1, sub_Z0 k)]) =
        2 * S (sub_45 k) + S (sub_Z0 k) := by
      by_cases hk0 : k = 0
      · subst hk0
        simp only [↓reduceIte, evalWeightedTerms, nsmulW, sub_Z0_zero_eq_sub_45]
        omega
      · simp only [hk0, ↓reduceIte, evalWeightedTerms, nsmulW]
        omega
    rw [hz0_branch]
    have ha : aCount k = familySteps k := rfl
    rw [sumFinW_cast_eq ha (fun s => S (sub_ZB_diag k s)),
        sumFinW_cast_eq ha (fun s => S (sub_ZBC_stepR k s))]
    have hcmi :
        sumFinW (familySteps k) (fun t =>
          (Int.ofNat (S (sub_ZB_diag k t.val)) + Int.ofNat (S (sub_ZBC_stepL k t.val))) -
          (Int.ofNat (S (sub_ZB_stepR k t.val)) + Int.ofNat (S (sub_ZBC_stepR k t.val)))) =
        (Int.ofNat (sumFinW (familySteps k) (fun t => S (sub_ZB_diag k t.val))) +
         Int.ofNat (sumFinW (familySteps k) (fun t => S (sub_ZBC_stepL k t.val)))) -
        (Int.ofNat (sumFinW (familySteps k) (fun t => S (sub_ZB_stepR k t.val))) +
         Int.ofNat (sumFinW (familySteps k) (fun t => S (sub_ZBC_stepR k t.val)))) := by
      have h1 := sumFinW_int_sub (fun t : Fin (familySteps k) => S (sub_ZB_diag k t.val))
                                 (fun t : Fin (familySteps k) => S (sub_ZB_stepR k t.val))
      have h2 := sumFinW_int_sub (fun t : Fin (familySteps k) => S (sub_ZBC_stepL k t.val))
                                 (fun t : Fin (familySteps k) => S (sub_ZBC_stepR k t.val))
      have h3 := sumFinW_add (familySteps k)
        (fun t : Fin (familySteps k) => Int.ofNat (S (sub_ZB_diag k t.val)) - Int.ofNat (S (sub_ZB_stepR k t.val)))
        (fun t : Fin (familySteps k) => Int.ofNat (S (sub_ZBC_stepL k t.val)) - Int.ofNat (S (sub_ZBC_stepR k t.val)))
      have h4 : sumFinW (familySteps k) (fun t =>
          (Int.ofNat (S (sub_ZB_diag k t.val)) + Int.ofNat (S (sub_ZBC_stepL k t.val))) -
          (Int.ofNat (S (sub_ZB_stepR k t.val)) + Int.ofNat (S (sub_ZBC_stepR k t.val)))) =
        sumFinW (familySteps k) (fun t =>
          (Int.ofNat (S (sub_ZB_diag k t.val)) - Int.ofNat (S (sub_ZB_stepR k t.val))) +
          (Int.ofNat (S (sub_ZBC_stepL k t.val)) - Int.ofNat (S (sub_ZBC_stepR k t.val)))) :=
        sumFinW_congr _ _ _ (fun _ => by omega)
      rw [h4, h3, ← h1, ← h2]; omega
    rw [hcmi]
    by_cases hev : k % 2 = 0
    · have hb : bCount k = familySteps k := by unfold bCount familySteps; omega
      rw [sumFinW_cast_eq hb (fun t => S (sub_ZBC_stepL k t)),
          sumFinW_cast_eq hb (fun t => S (sub_ZB_stepR k t))]
      simp only [hev, ↓reduceIte, evalWeightedTerms, nsmulW, Int.ofNat_eq_natCast, Int.natCast_add]
      omega
    · have hodd : k % 2 = 1 := by omega
      have hb : familySteps k = bCount k + 1 := by unfold bCount familySteps; omega
      rw [sumFinW_cast_succ_eq hb (fun t => S (sub_ZBC_stepL k t)),
          sumFinW_cast_succ_eq hb (fun t => S (sub_ZB_stepR k t)),
          sub_ZBC_stepL_last_odd k hodd, sub_ZB_stepR_last_odd k hodd]
      simp only [hev, ↓reduceIte, evalWeightedTerms, nsmulW, Int.ofNat_eq_natCast, Int.natCast_add]
      omega
  intro S
  let sig : Fin r → Fin 9 := fun i => partyRole k (pts i)
  let gBase0 : (Fin 7 → Bool) → Nat := fun X0 => g (fun i => X0 (baseRepOfPartyRole (sig i)))
  let cmiStep (t : Fin (familySteps k)) : Int :=
    (Int.ofNat (S (sub_ZB_diag k t.val)) + Int.ofNat (S (sub_ZBC_stepL k t.val))) -
    (Int.ofNat (S (sub_ZB_stepR k t.val)) + Int.ofNat (S (sub_ZBC_stepR k t.val)))
  let roleStep (idx : Fin r) : Int :=
    if (sig idx).val == 6 then
      let condBit (i : Fin r) : Bool :=
        if (sig i).val == 2 || (sig i).val == 3 || (sig i).val == 4 then true
        else if (sig i).val == 6 then decide (idx.val < i.val)
        else if (sig i).val == 7 then decide (i.val < idx.val)
        else false
      let c0  : Fin r → Bool := condBit
      let ca  : Fin r → Bool := fun i => condBit i || (i == idx)
      let c5  : Fin r → Bool := fun i => condBit i || ((sig i).val == 5)
      let ca5 : Fin r → Bool := fun i => condBit i || (i == idx) || ((sig i).val == 5)
      (Int.ofNat (g ca) + Int.ofNat (g c5)) - (Int.ofNat (g c0) + Int.ofNat (g ca5))
    else 0
  have hstep_match : sumFinW (familySteps k) cmiStep = sumFinW r roleStep := by
    have hsum_one_int : ∀ (n : Nat) (u : Fin n) (F : Fin n → Int),
        sumFinW n (fun i => if i == u then F i else 0) = F u := by
      intro n; induction n with
      | zero => intro u; exact Fin.elim0 u
      | succ m ih =>
        intro u F; simp only [sumFinW]
        refine Fin.lastCases ?_ ?_ u
        · have h0 : sumFinW m (fun i : Fin m => if i.castSucc == Fin.last m then F i.castSucc else 0) =
              sumFinW m (fun _ => (0 : Int)) := by
            apply sumFinW_congr; intro i
            have hne : i.castSucc ≠ Fin.last m := fun h => Nat.ne_of_lt i.isLt (congrArg Fin.val h)
            simp [beq_false_of_ne hne]
          rw [h0, sumFinW_zero]; simp
        · intro j
          have hlast : (Fin.last m == j.castSucc) = false :=
            beq_false_of_ne (fun h => Nat.ne_of_lt j.isLt (congrArg Fin.val h).symm)
          have hcast : sumFinW m (fun i : Fin m => if i.castSucc == j.castSucc then F i.castSucc else 0) =
              sumFinW m (fun i : Fin m => if i == j then F i.castSucc else 0) := by
            apply sumFinW_congr; intro i
            by_cases hij : i = j
            · subst hij; simp
            · have hne : i.castSucc ≠ j.castSucc := fun h => hij (Fin.ext (by simpa using congrArg Fin.val h))
              simp [beq_false_of_ne hij, beq_false_of_ne hne]
          rw [hlast, hcast, ih j (fun i => F i.castSucc)]; simp
    have hpt_at : ∀ (t : Fin (familySteps k)) (p : Fin (6 + k + 1)),
        (sub_ZB_diag k t.val p = (sub_ZB_stepR k t.val p || (p.val == 6 + 2 * t.val))) ∧
        (sub_ZBC_stepL k t.val p = (sub_ZB_stepR k t.val p || (p.val == 5))) ∧
        (sub_ZBC_stepR k t.val p = (sub_ZB_stepR k t.val p || (p.val == 6 + 2 * t.val) || (p.val == 5))) := by
      intro t ⟨pv, hpv⟩
      have heqZ_ne : pv ≠ 6 + 2 * t.val → inZRem k t.val ⟨pv, hpv⟩ = inZRem k (t.val + 1) ⟨pv, hpv⟩ := by
        intro hne_pv
        unfold inZRem; dsimp only
        by_cases hc : 6 ≤ pv ∧ pv < 6 + k ∧ (pv - 6) % 2 = 0
        · rcases hc with ⟨hge, hlt, hev⟩
          have hiff : (t.val ≤ (pv - 6) / 2) ↔ (t.val + 1 ≤ (pv - 6) / 2) := by omega
          by_cases hle : t.val + 1 ≤ (pv - 6) / 2
          · simp [hge, hlt, hev, hle, hiff.mpr hle]
          · have hnle0 : ¬ (t.val ≤ (pv - 6) / 2) := fun h => hle (hiff.mp h)
            simp [hge, hlt, hev, hle, hnle0]
        · by_cases hge : 6 ≤ pv
          · by_cases hlt : pv < 6 + k
            · have hnev : ¬ ((pv - 6) % 2 = 0) := fun h => hc ⟨hge, hlt, h⟩
              simp [hge, hlt, hnev]
            · simp [hge, hlt]
          · simp [hge]
      by_cases hpv_eq : pv = 6 + 2 * t.val
      · subst hpv_eq
        have h6t : 6 + 2 * t.val < 6 + k := by have ht := t.isLt; unfold familySteps at ht; omega
        have hge : 6 ≤ 6 + 2 * t.val := Nat.le_add_right 6 (2 * t.val)
        rcases _nat_ge6_props hge with ⟨_, _, _, _h2, _h3, _h4, _h5⟩
        have hne : (6 + 2 * t.val ≠ 2) ∧ (6 + 2 * t.val ≠ 3) ∧ (6 + 2 * t.val ≠ 4) ∧ (6 + 2 * t.val ≠ 5) := ⟨_h2, _h3, _h4, _h5⟩
        have hz0 : inZRem k t.val ⟨6 + 2 * t.val, hpv⟩ = true := by
          unfold inZRem; dsimp only
          simp only [beq_false_of_ne hne.2.1, beq_false_of_ne hne.2.2.1, Bool.false_or,
                     Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨⟨⟨hge, h6t⟩, by omega⟩, by omega⟩
        have hz1 : inZRem k (t.val + 1) ⟨6 + 2 * t.val, hpv⟩ = false := by
          unfold inZRem; dsimp only
          apply Bool.eq_false_iff.mpr
          intro h
          simp only [beq_false_of_ne hne.2.1, beq_false_of_ne hne.2.2.1, Bool.false_or,
                     Bool.and_eq_true, decide_eq_true_eq] at h
          omega
        have hbp : inBPre k t.val ⟨6 + 2 * t.val, hpv⟩ = false := by
          unfold inBPre; dsimp only
          apply Bool.eq_false_iff.mpr
          intro h
          simp only [beq_false_of_ne hne.1, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at h
          omega
        unfold sub_ZB_diag sub_ZB_stepR sub_ZBC_stepL sub_ZBC_stepR
        rw [hz0, hz1, hbp]
        simp [beq_false_of_ne hne.2.2.2]
      · unfold sub_ZB_diag sub_ZB_stepR sub_ZBC_stepL sub_ZBC_stepR
        dsimp only
        rw [heqZ_ne hpv_eq]
        simp [beq_false_of_ne hpv_eq]
    have hcmi_t : ∀ t : Fin (familySteps k),
        cmiStep t = sumFinW r (fun idx => if (pts idx).val == 6 + 2 * t.val then roleStep idx else 0) := by
      intro t
      by_cases hex : ∃ idx : Fin r, (pts idx).val = 6 + 2 * t.val
      · rcases hex with ⟨slotIdx, hslotIdx⟩
        have huniq : ∀ idx : Fin r, ((pts idx).val == 6 + 2 * t.val) = (idx == slotIdx) := by
          intro idx
          by_cases heq : idx = slotIdx
          · subst heq; simp [hslotIdx]
          · have hval_ne : idx.val ≠ slotIdx.val := fun h => heq (Fin.ext h)
            have hp_ne : (pts idx).val ≠ 6 + 2 * t.val := by
              rcases Nat.lt_or_gt_of_ne hval_ne with hlt | hgt
              · have := hinc idx slotIdx hlt; omega
              · have := hinc slotIdx idx hgt; omega
            simp [beq_false_of_ne hp_ne, beq_false_of_ne heq]
        have hrhs : sumFinW r (fun idx => if (pts idx).val == 6 + 2 * t.val then roleStep idx else 0) =
            roleStep slotIdx := by
          rw [sumFinW_congr r _ _ (fun idx => by rw [huniq idx]), hsum_one_int r slotIdx roleStep]
        rw [hrhs]
        have hsig6 : (sig slotIdx).val = 6 := by
          dsimp only [sig]
          rw [partyRole_val_formula k (pts slotIdx), hslotIdx]
          have h6t : 6 + 2 * t.val < 6 + k := by have ht := t.isLt; unfold familySteps at ht; omega
          have hnlt6 : ¬ (6 + 2 * t.val < 6) := (_nat_ge6_props (Nat.le_add_right 6 _)).1
          have hneO : 6 + 2 * t.val ≠ 6 + k := Nat.ne_of_lt h6t
          have hev6 : (6 + 2 * t.val - 6) % 2 = 0 := by rw [Nat.add_sub_cancel_left, Nat.mul_mod_right]
          simp only [hnlt6, hneO, hev6, ↓reduceIte]
        have hcond : ∀ i : Fin r,
            sub_ZB_stepR k t.val (pts i) =
              (if (sig i).val == 2 || (sig i).val == 3 || (sig i).val == 4 then true
               else if (sig i).val == 6 then decide (slotIdx.val < i.val)
               else if (sig i).val == 7 then decide (i.val < slotIdx.val)
               else false) := by
          intro i
          have hsig_val : (sig i).val =
              if (pts i).val < 6 then (pts i).val
              else if (pts i).val = 6 + k then 8
              else if ((pts i).val - 6) % 2 = 0 then 6
              else 7 := partyRole_val_formula k (pts i)
          rw [hsig_val]
          have hmono_iff : ∀ a b : Fin r, a.val < b.val ↔ (pts a).val < (pts b).val := fun a b =>
            ⟨hinc a b, fun h => by
              by_cases hab : a.val < b.val
              · exact hab
              · by_cases heq : a = b
                · subst heq; exact absurd h (Nat.lt_irrefl _)
                · have hba : b.val < a.val := Nat.lt_of_le_of_ne (Nat.le_of_not_lt hab) (fun hv => heq (Fin.ext hv.symm))
                  exact absurd (Nat.lt_trans h (hinc b a hba)) (Nat.lt_irrefl _)⟩
          have hord : (slotIdx.val < i.val ↔ 6 + 2 * t.val < (pts i).val) ∧
                      (i.val < slotIdx.val ↔ (pts i).val < 6 + 2 * t.val) := by
            rw [← hslotIdx]; exact ⟨hmono_iff slotIdx i, hmono_iff i slotIdx⟩
          rcases hpt_i : pts i with ⟨pv, hpv⟩
          rw [hpt_i] at hord
          dsimp only at hord ⊢
          unfold sub_ZB_stepR inZRem inBPre; dsimp only
          by_cases h6 : pv < 6
          · have hn6 : ¬ (6 ≤ pv) := Nat.not_le_of_gt h6
            have hf6 : ∀ q : Fin 6,
                (q.val == 3 || q.val == 4 || q.val == 2) =
                  (if q.val == 2 || q.val == 3 || q.val == 4 then true
                   else if q.val == 6 then decide (slotIdx.val < i.val)
                   else if q.val == 7 then decide (i.val < slotIdx.val)
                   else false) := by
              intro q
              have hc : ∀ x : Fin 6,
                  (x.val == 3 || x.val == 4 || x.val == 2) = (x.val == 2 || x.val == 3 || x.val == 4) ∧
                  (x.val == 6) = false ∧ (x.val == 7) = false := by decide
              rcases hc q with ⟨e1, e6, e7⟩
              rw [e1, e6, e7]
              cases (q.val == 2 || q.val == 3 || q.val == 4) <;> rfl
            simp only [h6, decide_eq_false hn6, Bool.false_and, Bool.or_false, ↓reduceIte]
            exact hf6 ⟨pv, h6⟩
          · simp only [h6, ↓reduceIte]
            have hge6 : 6 ≤ pv := Nat.le_of_not_lt h6
            rcases _nat_ge6_props hge6 with ⟨_, _, _, _n2, _n3, _n4, _⟩
            have hne : pv ≠ 2 ∧ pv ≠ 3 ∧ pv ≠ 4 := ⟨_n2, _n3, _n4⟩
            by_cases hO : pv = 6 + k
            · subst hO
              simp [beq_false_of_ne hne.1, beq_false_of_ne hne.2.1, beq_false_of_ne hne.2.2, Nat.lt_irrefl]
            · have hltO : pv < 6 + k := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hpv) hO
              by_cases hev : (pv - 6) % 2 = 0
              · have hiff_ev : (t.val + 1 ≤ (pv - 6) / 2) ↔ slotIdx.val < i.val := by omega
                simp [hO, hge6, hltO, hev, beq_false_of_ne hne.1, beq_false_of_ne hne.2.1,
                      beq_false_of_ne hne.2.2]
                by_cases hc_lt : slotIdx.val < i.val
                · simp [hc_lt, hiff_ev.mpr hc_lt]
                · have hnc : ¬ (t.val + 1 ≤ (pv - 6) / 2) := fun h => hc_lt (hiff_ev.mp h)
                  simp [hc_lt, hnc]
              · have hodd : (pv - 6) % 2 = 1 := by omega
                have hiff_odd : ((pv - 7) / 2 < t.val) ↔ i.val < slotIdx.val := by omega
                simp [hO, hge6, hltO, hodd, beq_false_of_ne hne.1, beq_false_of_ne hne.2.1,
                      beq_false_of_ne hne.2.2]
                by_cases hc_lt : i.val < slotIdx.val
                · simp [hc_lt, hiff_odd.mpr hc_lt]
                · have hnc : ¬ ((pv - 7) / 2 < t.val) := fun h => hc_lt (hiff_odd.mp h)
                  simp [hc_lt, hnc]
        dsimp only [cmiStep, roleStep, S]
        rw [beq_iff_eq.mpr hsig6]
        simp only [↓reduceIte]
        have heq_ca : (fun i => sub_ZB_diag k t.val (pts i)) = fun i =>
            sub_ZB_stepR k t.val (pts i) || (i == slotIdx) := by
          funext i; rw [(hpt_at t (pts i)).1, huniq i]
        have heq_c5 : (fun i => sub_ZBC_stepL k t.val (pts i)) = fun i =>
            sub_ZB_stepR k t.val (pts i) || ((sig i).val == 5) := by
          funext i; rw [(hpt_at t (pts i)).2.1, (by rcases partyRole_base0_atoms (partyRole k (pts i)) with ⟨_, _, _, a5, _⟩; rcases party_atoms_eq_base0 k (pts i) with ⟨_, _, _, p5, _⟩; dsimp only [sig]; rw [p5, a5] : ((pts i).val == 5) = ((sig i).val == 5))]
        have heq_ca5 : (fun i => sub_ZBC_stepR k t.val (pts i)) = fun i =>
            sub_ZB_stepR k t.val (pts i) || (i == slotIdx) || ((sig i).val == 5) := by
          funext i; rw [(hpt_at t (pts i)).2.2, huniq i, (by rcases partyRole_base0_atoms (partyRole k (pts i)) with ⟨_, _, _, a5, _⟩; rcases party_atoms_eq_base0 k (pts i) with ⟨_, _, _, p5, _⟩; dsimp only [sig]; rw [p5, a5] : ((pts i).val == 5) = ((sig i).val == 5))]
        rw [heq_ca, heq_c5, heq_ca5]
        simp only [hcond]
      · have hnone : ∀ idx : Fin r, ((pts idx).val == 6 + 2 * t.val) = false :=
          fun idx => beq_false_of_ne (fun h => hex ⟨idx, h⟩)
        have hrhs0 : sumFinW r (fun idx => if (pts idx).val == 6 + 2 * t.val then roleStep idx else 0) = 0 := by
          rw [sumFinW_congr r _ (fun _ => (0 : Int)) (fun idx => by simp [hnone idx])]
          exact sumFinW_zero r
        rw [hrhs0]
        dsimp only [cmiStep, S]
        have h1 : (fun i => sub_ZB_diag k t.val (pts i)) = (fun i => sub_ZB_stepR k t.val (pts i)) := by
          funext i; rw [(hpt_at t (pts i)).1, hnone i, Bool.or_false]
        have h2 : (fun i => sub_ZBC_stepR k t.val (pts i)) = (fun i => sub_ZBC_stepL k t.val (pts i)) := by
          funext i; rw [(hpt_at t (pts i)).2.2, (hpt_at t (pts i)).2.1, hnone i, Bool.or_false]
        rw [h1, h2]; omega
    have hswap : ∀ (m n : Nat) (F : Fin m → Fin n → Int),
        sumFinW m (fun t => sumFinW n (fun i => F t i)) =
          sumFinW n (fun i => sumFinW m (fun t => F t i)) := by
      intro m n F; induction m with
      | zero =>
        simp only [sumFinW]
        exact (sumFinW_zero n).symm
      | succ m' ih =>
        simp only [sumFinW, ih (fun t => F t.castSucc), ← sumFinW_add]
    rw [sumFinW_congr (familySteps k) _ _ hcmi_t, hswap]
    apply sumFinW_congr; intro idx
    by_cases h6 : (sig idx).val = 6
    · have hp6 : 6 ≤ (pts idx).val ∧ (pts idx).val < 6 + k ∧ ((pts idx).val - 6) % 2 = 0 := by
        dsimp only [sig] at h6
        rw [partyRole_val_formula k (pts idx)] at h6
        by_cases hlt6 : (pts idx).val < 6
        · simp only [hlt6, ↓reduceIte] at h6; omega
        · simp only [hlt6, ↓reduceIte] at h6
          by_cases hO : (pts idx).val = 6 + k
          · simp only [hO, ↓reduceIte] at h6; cases h6
          · simp only [hO, ↓reduceIte] at h6
            by_cases hev : ((pts idx).val - 6) % 2 = 0
            · exact ⟨by omega, by omega, hev⟩
            · simp only [hev, ↓reduceIte] at h6; cases h6
      let t0 : Fin (familySteps k) := ⟨((pts idx).val - 6) / 2, by unfold familySteps; omega⟩
      have ht_eq : ∀ t : Fin (familySteps k),
          ((pts idx).val == 6 + 2 * t.val) = (t == t0) := by
        intro t
        by_cases hteq : t = t0
        · subst hteq; have hv : (pts idx).val = 6 + 2 * t0.val := by dsimp [t0]; omega
          simp [hv]
        · have htv : t.val ≠ t0.val := fun h => hteq (Fin.ext h)
          have hvne : (pts idx).val ≠ 6 + 2 * t.val := by dsimp [t0] at htv; omega
          simp [beq_false_of_ne hvne, beq_false_of_ne hteq]
      rw [sumFinW_congr _ _ _ (fun t => by rw [ht_eq t]), hsum_one_int _ t0 (fun _ => roleStep idx)]
    · have hrs0 : roleStep idx = 0 := by
        dsimp only [roleStep]; simp [beq_false_of_ne h6]
      rw [hrs0]
      rw [sumFinW_congr _ _ (fun _ => (0 : Int)) (fun _ => by split <;> rfl)]
      exact sumFinW_zero _
  have hdecK := closedFormDiff_decompose k S
  have hdec0 := closedFormDiff_decompose 0 gBase0
  have hfs0 : familySteps 0 = 0 := rfl
  rw [hfs0] at hdec0
  change Int.ofNat (closedFormLHS 0 gBase0) - Int.ofNat (closedFormRHS 0 gBase0) =
         fixedDiffInt 0 gBase0 + (Int.ofNat (gBase0 (sub_Z0C 0)) - Int.ofNat (gBase0 (sub_Z0 0))) + 0 at hdec0
  rw [Int.add_zero] at hdec0
  have hfix : fixedDiffInt k S = fixedDiffInt 0 gBase0 := fixedDiffInt_eq_base0 k r pts g
  have hZ0C_k : S (sub_Z0C k) =
      g (fun i => (sig i).val == 3 || (sig i).val == 4 || (sig i).val == 5 || (sig i).val == 6) :=
    congrArg g (funext (fun i => (party_atoms_eq_base0 k (pts i)).2.2.2.2.2.2.1))
  have hZ0_k : S (sub_Z0 k) =
      g (fun i => (sig i).val == 3 || (sig i).val == 4 || (sig i).val == 6) :=
    congrArg g (funext (fun i => (party_atoms_eq_base0 k (pts i)).2.2.2.2.2.2.2))
  have hZ0C_0 : gBase0 (sub_Z0C 0) =
      g (fun i => (sig i).val == 3 || (sig i).val == 4 || (sig i).val == 5) :=
    congrArg g (funext (fun i => (partyRole_base0_atoms (sig i)).2.2.2.2.2.2.1))
  have hZ0_0 : gBase0 (sub_Z0 0) =
      g (fun i => (sig i).val == 3 || (sig i).val == 4) :=
    congrArg g (funext (fun i => (partyRole_base0_atoms (sig i)).2.2.2.2.2.2.2))
  change Int.ofNat (closedFormLHS k S) - Int.ofNat (closedFormRHS k S) = _
  rw [hdecK, hfix]
  change fixedDiffInt 0 gBase0 + (Int.ofNat (S (sub_Z0C k)) - Int.ofNat (S (sub_Z0 k))) +
         sumFinW (familySteps k) cmiStep = evalPartyRoleFunctional r sig g
  rw [hstep_match, hZ0C_k, hZ0_k]
  unfold evalPartyRoleFunctional
  dsimp only
  change fixedDiffInt 0 gBase0 + _ + sumFinW r roleStep =
         (Int.ofNat (closedFormLHS 0 gBase0) - Int.ofNat (closedFormRHS 0 gBase0)) + _ + sumFinW r roleStep
  rw [hdec0, hZ0C_0, hZ0_0]
  omega

/-- All-`k` superbalance on `closedFormLHS` and `closedFormRHS`:
    `fun X => boolDist (X u) (X v)` saturates `F_{6+k}` for ALL `k : Nat` and ALL `u, v`. -/
theorem closedForm_boolDist_eq (k : Nat) (u v : Fin (6 + k + 1)) :
    closedFormLHS k (fun X => boolDist (X u) (X v)) =
      closedFormRHS k (fun X => boolDist (X u) (X v)) := by
  have evalWeightedTerms_zero_nat {α : Type} (L : List (Nat × α)) :
      evalWeightedTerms (fun _ : α => (0 : Nat)) L = 0 := by
    induction L with
    | nil => rfl
    | cons hd tl ih =>
      rcases hd with ⟨c, x⟩
      simp only [evalWeightedTerms, nsmulW_zero_right, Nat.zero_add, ih]
  have evalPartyRoleFunctional_boolDist_zero :
      ∀ r0 r1 : Fin 9,
        evalPartyRoleFunctional 2 (fun i : Fin 2 => if i.val == 0 then r0 else r1)
          (fun b : Fin 2 → Bool => boolDist (b ⟨0, Nat.le_of_ble_eq_true rfl⟩) (b ⟨1, Nat.le_of_ble_eq_true rfl⟩)) = 0 := by
    decide +revert
  have hlt_case : ∀ {a b : Fin (6 + k + 1)}, a.val < b.val →
      closedFormLHS k (fun X => boolDist (X a) (X b)) =
        closedFormRHS k (fun X => boolDist (X a) (X b)) := by
    intro a b hab
    let pts2 : Fin 2 → Fin (6 + k + 1) := fun i => if i.val == 0 then a else b
    have hinc2 : ∀ i j : Fin 2, i.val < j.val → (pts2 i).val < (pts2 j).val := by
      intro ⟨iv, hiv⟩ ⟨jv, hjv⟩ hij
      dsimp only at hij
      have hi : iv = 0 := by omega
      have hj : jv = 1 := by omega
      subst hi; subst hj; simpa [pts2] using hab
    let g2 : (Fin 2 → Bool) → Nat :=
      fun b2 => boolDist (b2 ⟨0, Nat.le_of_ble_eq_true rfl⟩) (b2 ⟨1, Nat.le_of_ble_eq_true rfl⟩)
    have hdiff := closedFormDiff_eq_evalPartyRoleFunctional k 2 pts2 hinc2 g2
    dsimp only [pts2, g2] at hdiff
    have hfn : (fun X : Fin (6 + k + 1) → Bool =>
        boolDist (X (if (0 == 0) = true then a else b)) (X (if (1 == 0) = true then a else b))) =
        (fun X => boolDist (X a) (X b)) := by
      funext X; simp
    rw [hfn] at hdiff
    have hsig2 : (fun i : Fin 2 => partyRole k (if i.val == 0 then a else b)) =
        (fun i : Fin 2 => if i.val == 0 then partyRole k a else partyRole k b) := by
      funext ⟨iv, hiv⟩
      have hc : iv = 0 ∨ iv = 1 := by omega
      rcases hc with rfl | rfl <;> rfl
    rw [hsig2, evalPartyRoleFunctional_boolDist_zero (partyRole k a) (partyRole k b)] at hdiff
    simp only [Int.ofNat_eq_natCast] at hdiff
    omega
  by_cases heq : u = v
  · subst heq
    have h0 : (fun X : Fin (6 + k + 1) → Bool => boolDist (X u) (X u)) = (fun _ => 0) := by
      funext X; exact boolDist_self (X u)
    rw [h0]
    unfold closedFormLHS closedFormRHS
    rw [evalWeightedTerms_zero_nat, evalWeightedTerms_zero_nat]
  · by_cases huv : u.val < v.val
    · exact hlt_case huv
    · have hvu : v.val < u.val := by
        have hne_val : u.val ≠ v.val := fun h => heq (Fin.ext h)
        omega
      have hsym : (fun X : Fin (6 + k + 1) → Bool => boolDist (X u) (X v)) =
          (fun X => boolDist (X v) (X u)) := by
        funext X; exact boolDist_symm (X u) (X v)
      rw [hsym]
      exact hlt_case hvu

/-- Every two-arm unit star graph `K_2(u, v)` saturates `F_{6+k}` for all `k`. -/
theorem bellPair_saturates_closedForm (k : Nat) {u v : Fin (6 + k + 1)} (hne : u ≠ v) :
    (∀ e ∈ starFlowerEdges (wBellPair u v), 0 < e.2.2) ∧
    closedFormLHS k (minCutEntropy (starFlowerEdges (wBellPair u v)) (starFlowerBdyRegion (6 + k + 1))) =
      closedFormRHS k (minCutEntropy (starFlowerEdges (wBellPair u v)) (starFlowerBdyRegion (6 + k + 1))) := by
  refine ⟨starFlowerEdges_pos (wBellPair u v), ?_⟩
  have hent : minCutEntropy (starFlowerEdges (wBellPair u v)) (starFlowerBdyRegion (6 + k + 1)) =
      (fun X => boolDist (X u) (X v)) := by
    funext X
    rw [minCutEntropy_starFlowerEdges_eq, starEntropy_wBellPair hne]
  rw [hent]
  exact closedForm_boolDist_eq k u v

/-- Pointwise relation between weighted-star entropy `wFlower M h`, pairwise distances from `h`, and the separation indicator `sepFun M h`. -/
theorem starEntropy_wFlower_add_two_sep {P : Nat}
    (M : Fin P → Bool) (h : Fin P) (hM : M h = true) (hcard : 4 ≤ cardBool M)
    (X : Fin P → Bool) :
    starEntropy (wFlower M h) X + 2 * sepFun M h X =
      sumFin P (fun q => if M q && (q != h) then boolDist (X h) (X q) else 0) := by
  have sumFin_sub_indicator_le_and_eq {P : Nat}
      (L : Fin P → Bool) (pred : Fin P → Bool) :
      sumFin P (fun q => if L q then (if pred q then 1 else 0) else 0) ≤
        sumFin P (fun q => if L q then 1 else 0) ∧
      (sumFin P (fun q => if L q then (if pred q then 1 else 0) else 0) =
        sumFin P (fun q => if L q then 1 else 0) ↔
        allFin P (fun q => if L q then pred q else true) = true) := by
    induction P with
    | zero => simp [sumFin, allFin]
    | succ n ih =>
      rcases ih (fun i => L i.castSucc) (fun i => pred i.castSucc) with ⟨hle, hiff⟩
      simp only [sumFin, allFin, Bool.and_eq_true]
      cases hL : L (Fin.last n) <;> cases hp : pred (Fin.last n)
      · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero, and_true]; exact ⟨hle, hiff⟩
      · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero, and_true]; exact ⟨hle, hiff⟩
      · simp only [↓reduceIte, Bool.false_eq_true, and_false, iff_false]; omega
      · simp only [↓reduceIte, and_true]
        exact ⟨by omega, ⟨fun h => hiff.mp (by omega), fun h => by have := hiff.mpr h; omega⟩⟩
  let L : Fin P → Bool := fun q => M q && (q != h)
  have hcardL : cardBool M = cardBool L + 1 := by
    unfold cardBool
    have hsplit : sumFin P (fun p => if M p then 1 else 0) =
        sumFin P (fun p => (if L p then 1 else 0) + (if p == h then (if M p then 1 else 0) else 0)) := by
      apply sumFin_congr; intro p
      dsimp only [L]
      by_cases hph : p = h
      · subst hph; simp [hM]
      · simp [beq_false_of_ne hph, bne_iff_ne.mpr hph]
    rw [hsplit, sumFin_add_nat, sumFin_ite_eq h]
    simp [hM]
  let m := cardBool L
  have hm3 : 3 ≤ m := (_flower_nat_arith hcardL hcard (Nat.zero_le m)).1
  have hcm : cardBool M - 3 = m - 2 := (_flower_nat_arith hcardL hcard (Nat.zero_le m)).2.1
  have hw_split : ∀ p : Fin P,
      wFlower M h p = (if L p then 1 else 0) + (if p == h then m - 2 else 0) := by
    intro p
    unfold wFlower
    rw [hcm]
    dsimp only [L]
    by_cases hph : p = h
    · subst hph; simp [hM]
    · simp [beq_false_of_ne hph, bne_iff_ne.mpr hph]
  let d := sumFin P (fun q => if L q then boolDist (X h) (X q) else 0)
  have hd_prop : d ≤ m ∧ (d = m ↔ isSeparating M h X = true) := by
    have hbd : d = sumFin P (fun q => if L q then (if (X q != X h) then 1 else 0) else 0) := by
      apply sumFin_congr; intro q; unfold boolDist
      cases L q <;> cases X h <;> cases X q <;> rfl
    rw [hbd]
    exact sumFin_sub_indicator_le_and_eq L (fun q => X q != X h)
  have hT_F : (X h = false → starSumTrue (wFlower M h) X = d ∧ starSumFalse (wFlower M h) X = (2 * m - 2) - d) ∧
              (X h = true  → starSumFalse (wFlower M h) X = d ∧ starSumTrue (wFlower M h) X = (2 * m - 2) - d) := by
    have htot : starTotalWeight (wFlower M h) = 2 * m - 2 := by
      unfold starTotalWeight
      have hs : sumFin P (wFlower M h) =
          sumFin P (fun p => (if L p then 1 else 0) + (if p == h then m - 2 else 0)) :=
        sumFin_congr P _ _ hw_split
      rw [hs, sumFin_add_nat, sumFin_ite_eq h (fun _ => m - 2)]
      exact (_flower_nat_arith hcardL hcard (Nat.zero_le m)).2.2.1
    have hsum := starSumTrue_add_starSumFalse (wFlower M h) X
    rw [htot] at hsum
    constructor
    · intro hxh
      have ht : starSumTrue (wFlower M h) X = d := by
        unfold starSumTrue
        have hs2 : sumFin P (fun p => if X p then wFlower M h p else 0) =
            sumFin P (fun p => (if L p then boolDist false (X p) else 0) +
                               (if p == h then (if X p then m - 2 else 0) else 0)) := by
          apply sumFin_congr; intro p; rw [hw_split p]; unfold boolDist
          cases X p <;> cases L p <;> cases (p == h) <;> simp
        rw [hs2, sumFin_add_nat, sumFin_ite_eq h]
        dsimp only [d]
        simp [hxh]
      exact ⟨ht, (_flower_nat_arith hcardL hcard hd_prop.1).2.2.2.1 _ _ hsum ht⟩
    · intro hxh
      have hf : starSumFalse (wFlower M h) X = d := by
        unfold starSumFalse
        have hs2 : sumFin P (fun p => if X p then 0 else wFlower M h p) =
            sumFin P (fun p => (if L p then boolDist true (X p) else 0) +
                               (if p == h then (if X p then 0 else m - 2) else 0)) := by
          apply sumFin_congr; intro p; rw [hw_split p]; unfold boolDist
          cases X p <;> cases L p <;> cases (p == h) <;> simp
        rw [hs2, sumFin_add_nat, sumFin_ite_eq h]
        dsimp only [d]
        simp [hxh]
      exact ⟨hf, (_flower_nat_arith hcardL hcard hd_prop.1).2.2.2.2.1 _ _ hsum hf⟩
  change Nat.min (starSumTrue (wFlower M h) X) (starSumFalse (wFlower M h) X) +
      2 * (if isSeparating M h X then 1 else 0) = d
  have hmin_ite : ∀ a b : Nat, Nat.min a b = if a ≤ b then a else b := fun _ _ => rfl
  rcases hd_prop with ⟨hd_le, hd_iff⟩
  cases hxh : X h
  · rcases hT_F.1 hxh with ⟨h1, h2⟩
    rw [h1, h2, hmin_ite]
    rcases _flower_nat_arith hcardL hcard hd_le with ⟨_, _, _, _, _, h_ne_m, h_eq_m⟩
    cases hsep : isSeparating M h X
    · have hne : d ≠ m := fun heq => by rw [hd_iff.mp heq] at hsep; cases hsep
      simp only [Bool.false_eq_true, ↓reduceIte]; exact h_ne_m hne
    · have heq : d = m := hd_iff.mpr hsep
      rw [heq]; simp only [↓reduceIte]; exact h_eq_m
  · rcases hT_F.2 hxh with ⟨h1, h2⟩
    have hmin_symm : Nat.min ((2 * m - 2) - d) d = Nat.min d ((2 * m - 2) - d) := Nat.min_comm _ _
    rw [h1, h2, hmin_symm, hmin_ite]
    rcases _flower_nat_arith hcardL hcard hd_le with ⟨_, _, _, _, _, h_ne_m, h_eq_m⟩
    cases hsep : isSeparating M h X
    · have hne : d ≠ m := fun heq => by rw [hd_iff.mp heq] at hsep; cases hsep
      simp only [Bool.false_eq_true, ↓reduceIte]; exact h_ne_m hne
    · have heq : d = m := hd_iff.mpr hsep
      rw [heq]; simp only [↓reduceIte]; exact h_eq_m

/-! ## Section 3: Weighted stars on even subsets of size `2p ≥ 6` -/

def party0 (k : Nat) : Fin (6 + k + 1) := ⟨0, by omega⟩
def party3 (k : Nat) : Fin (6 + k + 1) := ⟨3, by omega⟩
def party4 (k : Nat) : Fin (6 + k + 1) := ⟨4, by omega⟩
def party5 (k : Nat) : Fin (6 + k + 1) := ⟨5, by omega⟩
def partyO (k : Nat) : Fin (6 + k + 1) := ⟨6 + k, by omega⟩

/-- Selects the heavy arm `h ∈ M` for even subsets `M` with `|M| ≥ 6`. -/
def pickHeavyExact (k : Nat) (M : Fin (6 + k + 1) → Bool) : Fin (6 + k + 1) :=
  let mA := trueElems (fun p => M p && inAAll k p)
  let mB := trueElems (fun p => M p && inBAll k p)
  match mA with
  | _ :: a1 :: _ :: _ => a1
  | _ =>
    match mB with
    | _ :: b1 :: _ :: _ => b1
    | _ =>
      match mA with
      | [a0, a1] => if M (party3 k) || M (party4 k) then a1 else a0
      | _ =>
        match mB with
        | [b0, b1] => if M (party3 k) || M (party4 k) then b0 else b1
        | [] => party0 k
        | [b0] =>
          match mA with
          | [] => partyO k
          | [_] =>
            if !(M (party0 k)) then b0
            else if M (partyO k) then partyO k
            else party3 k
          | _ => party0 k
        | _ => party0 k

private theorem inAAll_disjoint_other (k : Nat) (p : Fin (6 + k + 1)) (hA : inAAll k p = true) :
    inBAll k p = false ∧ p.val ≠ 0 ∧ p.val ≠ 2 ∧ p.val ≠ 3 ∧ p.val ≠ 4 ∧ p.val ≠ 5 ∧ p.val ≠ 6 + k := by
  rcases p with ⟨pv, hpv⟩
  unfold inAAll inBAll at *; dsimp only at *
  by_cases hp1 : pv = 1
  · subst hp1
    refine ⟨by simp, by decide, by decide, by decide, by decide, by decide, ?_⟩
    exact fun h => (_nat_ge6_props (Nat.le_add_right 6 k)).2.2.1 h.symm
  · simp only [beq_false_of_ne hp1, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at hA
    rcases hA with ⟨⟨hge6, hlt⟩, hev⟩
    rcases _nat_ge6_props hge6 with ⟨_, n0, _, n2, n3, n4, n5⟩
    have hodd : ¬ ((pv - 6) % 2 = 1) := by rw [hev]; decide
    refine ⟨?_, n0, n2, n3, n4, n5, Nat.ne_of_lt hlt⟩
    simp [beq_false_of_ne n2, hodd]

private theorem inBAll_disjoint_other (k : Nat) (p : Fin (6 + k + 1)) (hB : inBAll k p = true) :
    inAAll k p = false ∧ p.val ≠ 0 ∧ p.val ≠ 1 ∧ p.val ≠ 3 ∧ p.val ≠ 4 ∧ p.val ≠ 5 ∧ p.val ≠ 6 + k := by
  rcases p with ⟨pv, hpv⟩
  unfold inAAll inBAll at *; dsimp only at *
  by_cases hp2 : pv = 2
  · subst hp2
    refine ⟨by simp, by decide, by decide, by decide, by decide, by decide, ?_⟩
    exact fun h => (_nat_ge6_props (Nat.le_add_right 6 k)).2.2.2.1 h.symm
  · simp only [beq_false_of_ne hp2, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at hB
    rcases hB with ⟨⟨hge6, hlt⟩, hodd⟩
    rcases _nat_ge6_props hge6 with ⟨_, n0, n1, _, n3, n4, n5⟩
    have hev : ¬ ((pv - 6) % 2 = 0) := by rw [hodd]; decide
    refine ⟨?_, n0, n1, n3, n4, n5, Nat.ne_of_lt hlt⟩
    simp [beq_false_of_ne n1, hev]

/-- Structural properties of EVERY subset `X` appearing in `closedFormTermsL k` or `closedFormTermsR k`,
    capturing everything needed for all 5 cases of `pickHeavyExact`. -/
theorem closedFormTerm_structure (k : Nat) {c : Nat} {X : Fin (6 + k + 1) → Bool}
    (hmem : (c, X) ∈ closedFormTermsL k ∨ (c, X) ∈ closedFormTermsR k) :
    X (partyO k) = false ∧
    (∀ a0 a1 : Fin (6 + k + 1), inAAll k a0 = true → inAAll k a1 = true → a0.val < a1.val →
      X a0 = X a1 ∨ (X a0 = false ∧ X a1 = true ∧ X (party0 k) = false ∧ X (party3 k) = true ∧ X (party4 k) = true)) ∧
    (∀ b0 b1 : Fin (6 + k + 1), inBAll k b0 = true → inBAll k b1 = true → b0.val < b1.val →
      X b0 = X b1 ∨ (X b0 = true ∧ X b1 = false ∧ X (party0 k) = false ∧ X (party3 k) = true ∧ X (party4 k) = true)) ∧
    (X (party0 k) = true → (X (party3 k) = true ∨ X (party4 k) = true ∨ X (party5 k) = true)) ∧
    (∀ b : Fin (6 + k + 1), inBAll k b = true →
      X b = true → (X (party3 k) = true ∨ X (party4 k) = true ∨ X (party5 k) = true)) ∧
    (∀ a b : Fin (6 + k + 1), inAAll k a = true → inBAll k b = true →
      ¬ (X (party0 k) = true ∧ X a = true ∧ X b = true)) ∧
    (∀ a b : Fin (6 + k + 1), inAAll k a = true → inBAll k b = true →
      X (party3 k) = true → (X (party0 k) = true ∨ X a = true ∨ X b = true ∨ X (party4 k) = true ∨ X (party5 k) = true)) ∧
    (∀ b : Fin (6 + k + 1), inBAll k b = true →
      ¬ (X (party0 k) = true ∧ X b = true ∧ X (party3 k) = true ∧ X (party4 k) = true ∧ X (party5 k) = true)) := by
  have hZRem_mono : ∀ (r z : Nat) (a0 a1 : Fin (6 + k + 1)),
      inAAll k a0 = true → inAAll k a1 = true → a0.val < a1.val →
      inBPre k r a0 = false ∧ inBPre k r a1 = false ∧
      (inZRem k z a0 = inZRem k z a1 ∨ (inZRem k z a0 = false ∧ inZRem k z a1 = true)) := by
    intro r z a0 a1 ha0 ha1 hlt
    rcases inAAll_disjoint_other k a0 ha0 with ⟨_, _, h0_2, h0_3, h0_4, _, _⟩
    rcases inAAll_disjoint_other k a1 ha1 with ⟨_, _, h1_2, h1_3, h1_4, _, _⟩
    have hb0 : inBPre k r a0 = false := by
      unfold inBPre; unfold inAAll at ha0
      by_cases h1 : a0.val = 1
      · simp [h1]
      · simp only [beq_false_of_ne h1, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at ha0
        have hnodd : ¬ ((a0.val - 6) % 2 = 1) := by omega
        simp [beq_false_of_ne h0_2, hnodd]
    have hb1 : inBPre k r a1 = false := by
      unfold inBPre; unfold inAAll at ha1
      by_cases h1 : a1.val = 1
      · omega
      · simp only [beq_false_of_ne h1, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at ha1
        have hnodd : ¬ ((a1.val - 6) % 2 = 1) := by omega
        simp [beq_false_of_ne h1_2, hnodd]
    refine ⟨hb0, hb1, ?_⟩
    cases hz0 : inZRem k z a0
    · cases hz1 : inZRem k z a1
      · exact Or.inl rfl
      · exact Or.inr ⟨rfl, rfl⟩
    · have hz1 : inZRem k z a1 = true := by
        unfold inZRem at hz0 ⊢
        simp only [beq_false_of_ne h0_3, beq_false_of_ne h0_4, Bool.false_or,
                   Bool.and_eq_true, decide_eq_true_eq] at hz0
        unfold inAAll at ha1
        have hne1 : a1.val ≠ 1 := by omega
        simp only [beq_false_of_ne hne1, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at ha1
        have hrs : z ≤ (a1.val - 6) / 2 := by omega
        simp [beq_false_of_ne h1_3, beq_false_of_ne h1_4, ha1.1.1, ha1.1.2, ha1.2, hrs]
      rw [hz1]; exact Or.inl rfl
  have hBPre_mono : ∀ (r z : Nat) (b0 b1 : Fin (6 + k + 1)),
      inBAll k b0 = true → inBAll k b1 = true → b0.val < b1.val →
      inZRem k z b0 = false ∧ inZRem k z b1 = false ∧
      (inBPre k r b0 = inBPre k r b1 ∨ (inBPre k r b0 = true ∧ inBPre k r b1 = false)) := by
    intro r z b0 b1 hb0 hb1 hlt
    rcases inBAll_disjoint_other k b0 hb0 with ⟨_, _, _, h0_3, h0_4, _, _⟩
    rcases inBAll_disjoint_other k b1 hb1 with ⟨_, _, _, h1_3, h1_4, _, _⟩
    have hz0 : inZRem k z b0 = false := by
      unfold inZRem; unfold inBAll at hb0
      by_cases h2 : b0.val = 2
      · simp [h2]
      · simp only [beq_false_of_ne h2, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at hb0
        have hnev : ¬ ((b0.val - 6) % 2 = 0) := by omega
        simp [beq_false_of_ne h0_3, beq_false_of_ne h0_4, hnev]
    have hz1 : inZRem k z b1 = false := by
      unfold inZRem; unfold inBAll at hb1
      have h2 : b1.val ≠ 2 := by omega
      simp only [beq_false_of_ne h2, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at hb1
      have hnev : ¬ ((b1.val - 6) % 2 = 0) := by omega
      simp [beq_false_of_ne h1_3, beq_false_of_ne h1_4, hnev]
    refine ⟨hz0, hz1, ?_⟩
    cases hp1 : inBPre k r b1
    · cases hp0 : inBPre k r b0
      · exact Or.inl rfl
      · exact Or.inr ⟨rfl, rfl⟩
    · have hp0 : inBPre k r b0 = true := by
        unfold inBPre at hp1 ⊢
        have h2_1 : b1.val ≠ 2 := by omega
        simp only [beq_false_of_ne h2_1, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at hp1
        by_cases h2_0 : b0.val = 2
        · simp [h2_0]
        · unfold inBAll at hb0
          simp only [beq_false_of_ne h2_0, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at hb0
          have hjr : (b0.val - 7) / 2 < r := by omega
          simp [beq_false_of_ne h2_0, hb0.1.1, hb0.1.2, hb0.2, hjr]
      rw [hp0]; exact Or.inl rfl
  have hZBC_all : ∀ (z : Nat) (useB : Bool) (r : Nat) (use5 : Bool),
      let Y : Fin (6 + k + 1) → Bool := fun p =>
        inZRem k z p || (if useB then inBPre k r p else false) || (if use5 then p.val == 5 else false)
      Y (partyO k) = false ∧
      (∀ a0 a1, inAAll k a0 = true → inAAll k a1 = true → a0.val < a1.val →
        Y a0 = Y a1 ∨ (Y a0 = false ∧ Y a1 = true ∧ Y (party0 k) = false ∧ Y (party3 k) = true ∧ Y (party4 k) = true)) ∧
      (∀ b0 b1, inBAll k b0 = true → inBAll k b1 = true → b0.val < b1.val →
        Y b0 = Y b1 ∨ (Y b0 = true ∧ Y b1 = false ∧ Y (party0 k) = false ∧ Y (party3 k) = true ∧ Y (party4 k) = true)) ∧
      (Y (party0 k) = true → (Y (party3 k) = true ∨ Y (party4 k) = true ∨ Y (party5 k) = true)) ∧
      (∀ b, inBAll k b = true → Y b = true → (Y (party3 k) = true ∨ Y (party4 k) = true ∨ Y (party5 k) = true)) ∧
      (∀ a b, inAAll k a = true → inBAll k b = true → ¬ (Y (party0 k) = true ∧ Y a = true ∧ Y b = true)) ∧
      (∀ a b, inAAll k a = true → inBAll k b = true →
        Y (party3 k) = true → (Y (party0 k) = true ∨ Y a = true ∨ Y b = true ∨ Y (party4 k) = true ∨ Y (party5 k) = true)) ∧
      (∀ b, inBAll k b = true →
        ¬ (Y (party0 k) = true ∧ Y b = true ∧ Y (party3 k) = true ∧ Y (party4 k) = true ∧ Y (party5 k) = true)) := by
    intro z useB r use5
    dsimp only
    have hpO : (inZRem k z (partyO k) || (if useB then inBPre k r (partyO k) else false) ||
        (if use5 then ((partyO k).val == 5) else false)) = false := by
      have hne : (6 + k ≠ 2) ∧ (6 + k ≠ 3) ∧ (6 + k ≠ 4) ∧ (6 + k ≠ 5) := by omega
      have h1 : inZRem k z (partyO k) = false := by
        unfold inZRem partyO; dsimp only
        simp [beq_false_of_ne hne.2.1, beq_false_of_ne hne.2.2.1, Nat.lt_irrefl]
      have h2 : inBPre k r (partyO k) = false := by
        unfold inBPre partyO; dsimp only
        simp [beq_false_of_ne hne.1, Nat.lt_irrefl]
      have h3 : ((partyO k).val == 5) = false := beq_false_of_ne hne.2.2.2
      rw [h1, h2, h3]
      cases useB <;> cases use5 <;> rfl
    have hp0 : (inZRem k z (party0 k) || (if useB then inBPre k r (party0 k) else false) ||
        (if use5 then ((party0 k).val == 5) else false)) = false := by
      cases useB <;> cases use5 <;> rfl
    have hp3 : (inZRem k z (party3 k) || (if useB then inBPre k r (party3 k) else false) ||
        (if use5 then ((party3 k).val == 5) else false)) = true := by
      simp [party3, inZRem]
    have hp4 : (inZRem k z (party4 k) || (if useB then inBPre k r (party4 k) else false) ||
        (if use5 then ((party4 k).val == 5) else false)) = true := by
      simp [party4, inZRem]
    refine ⟨hpO, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro a0 a1 ha0 ha1 hlt
      rcases hZRem_mono r z a0 a1 ha0 ha1 hlt with ⟨hb0, hb1, hz_or⟩
      have h5_0 : (a0.val == 5) = false := beq_false_of_ne (inAAll_disjoint_other k a0 ha0).2.2.2.2.2.1
      have h5_1 : (a1.val == 5) = false := beq_false_of_ne (inAAll_disjoint_other k a1 ha1).2.2.2.2.2.1
      rcases hz_or with heq | ⟨h0f, h1t⟩
      · refine Or.inl ?_
        rw [hb0, hb1, h5_0, h5_1, heq]
      · refine Or.inr ⟨?_, ?_, hp0, hp3, hp4⟩
        · rw [hb0, h5_0, h0f]; cases useB <;> cases use5 <;> rfl
        · rw [hb1, h5_1, h1t]; cases useB <;> cases use5 <;> rfl
    · intro b0 b1 hb0 hb1 hlt
      rcases hBPre_mono r z b0 b1 hb0 hb1 hlt with ⟨hz0, hz1, hb_or⟩
      have h5_0 : (b0.val == 5) = false := beq_false_of_ne (inBAll_disjoint_other k b0 hb0).2.2.2.2.2.1
      have h5_1 : (b1.val == 5) = false := beq_false_of_ne (inBAll_disjoint_other k b1 hb1).2.2.2.2.2.1
      cases useB
      · refine Or.inl ?_; rw [hz0, hz1, h5_0, h5_1]; rfl
      · rcases hb_or with heq | ⟨h0t, h1f⟩
        · refine Or.inl ?_; rw [hz0, hz1, h5_0, h5_1, heq]
        · refine Or.inr ⟨?_, ?_, hp0, hp3, hp4⟩
          · rw [hz0, h5_0, h0t]; cases use5 <;> rfl
          · rw [hz1, h5_1, h1f]; cases use5 <;> rfl
    · intro _; exact Or.inl hp3
    · intro _ _ _; exact Or.inl hp3
    · intro _ _ _ _ h; rw [hp0] at h; cases h.1
    · intro _ _ _ _ _; exact Or.inr (Or.inr (Or.inr (Or.inl hp4)))
    · intro _ _ h; rw [hp0] at h; cases h.1
  have hCoarse_all : ∀ (b0 bA bB b3 b4 b5 : Bool),
      (b0 = true → (b3 = true ∨ b4 = true ∨ b5 = true)) →
      (bB = true → (b3 = true ∨ b4 = true ∨ b5 = true)) →
      ¬ (b0 = true ∧ bA = true ∧ bB = true) →
      (b3 = true → (b0 = true ∨ bA = true ∨ bB = true ∨ b4 = true ∨ b5 = true)) →
      ¬ (b0 = true ∧ bB = true ∧ b3 = true ∧ b4 = true ∧ b5 = true) →
      let Y : Fin (6 + k + 1) → Bool := fun p =>
        (b0 && (p.val == 0)) || (b3 && (p.val == 3)) || (b4 && (p.val == 4)) ||
        (b5 && (p.val == 5)) || (bA && inAAll k p) || (bB && inBAll k p)
      Y (partyO k) = false ∧
      (∀ a0 a1, inAAll k a0 = true → inAAll k a1 = true → a0.val < a1.val →
        Y a0 = Y a1 ∨ (Y a0 = false ∧ Y a1 = true ∧ Y (party0 k) = false ∧ Y (party3 k) = true ∧ Y (party4 k) = true)) ∧
      (∀ q0 q1, inBAll k q0 = true → inBAll k q1 = true → q0.val < q1.val →
        Y q0 = Y q1 ∨ (Y q0 = true ∧ Y q1 = false ∧ Y (party0 k) = false ∧ Y (party3 k) = true ∧ Y (party4 k) = true)) ∧
      (Y (party0 k) = true → (Y (party3 k) = true ∨ Y (party4 k) = true ∨ Y (party5 k) = true)) ∧
      (∀ q, inBAll k q = true → Y q = true → (Y (party3 k) = true ∨ Y (party4 k) = true ∨ Y (party5 k) = true)) ∧
      (∀ a q, inAAll k a = true → inBAll k q = true → ¬ (Y (party0 k) = true ∧ Y a = true ∧ Y q = true)) ∧
      (∀ a q, inAAll k a = true → inBAll k q = true →
        Y (party3 k) = true → (Y (party0 k) = true ∨ Y a = true ∨ Y q = true ∨ Y (party4 k) = true ∨ Y (party5 k) = true)) ∧
      (∀ q, inBAll k q = true →
        ¬ (Y (party0 k) = true ∧ Y q = true ∧ Y (party3 k) = true ∧ Y (party4 k) = true ∧ Y (party5 k) = true)) := by
    intro b0 bA bB b3 b4 b5 hc0 hcB hc0AB hc3 hc5
    dsimp only
    let Y : Fin (6 + k + 1) → Bool := fun p =>
      (b0 && (p.val == 0)) || (b3 && (p.val == 3)) || (b4 && (p.val == 4)) ||
      (b5 && (p.val == 5)) || (bA && inAAll k p) || (bB && inBAll k p)
    have hYp0 : Y (party0 k) = b0 := by dsimp [Y, party0, inAAll, inBAll]; cases b0 <;> simp
    have hYp3 : Y (party3 k) = b3 := by dsimp [Y, party3, inAAll, inBAll]; cases b3 <;> simp
    have hYp4 : Y (party4 k) = b4 := by dsimp [Y, party4, inAAll, inBAll]; cases b4 <;> simp
    have hYp5 : Y (party5 k) = b5 := by dsimp [Y, party5, inAAll, inBAll]; cases b5 <;> simp
    have hYA : ∀ a, inAAll k a = true → Y a = bA := by
      intro a ha
      rcases inAAll_disjoint_other k a ha with ⟨hB, h0, _, h3, h4, h5, _⟩
      dsimp [Y]
      simp [ha, hB, beq_false_of_ne h0, beq_false_of_ne h3, beq_false_of_ne h4, beq_false_of_ne h5]
    have hYB : ∀ q, inBAll k q = true → Y q = bB := by
      intro q hq
      rcases inBAll_disjoint_other k q hq with ⟨hA, h0, _, h3, h4, h5, _⟩
      dsimp [Y]
      simp [hq, hA, beq_false_of_ne h0, beq_false_of_ne h3, beq_false_of_ne h4, beq_false_of_ne h5]
    have hYO : Y (partyO k) = false := by
      have hne : (6 + k ≠ 0) ∧ (6 + k ≠ 1) ∧ (6 + k ≠ 2) ∧ (6 + k ≠ 3) ∧ (6 + k ≠ 4) ∧ (6 + k ≠ 5) := by omega
      have hAO : inAAll k (partyO k) = false := by
        unfold inAAll partyO; dsimp only; simp [beq_false_of_ne hne.2.1, Nat.lt_irrefl]
      have hBO : inBAll k (partyO k) = false := by
        unfold inBAll partyO; dsimp only; simp [beq_false_of_ne hne.2.2.1, Nat.lt_irrefl]
      dsimp only [Y]
      rw [hAO, hBO]
      dsimp only [partyO]
      simp [beq_false_of_ne hne.1, beq_false_of_ne hne.2.2.2.1, beq_false_of_ne hne.2.2.2.2.1, beq_false_of_ne hne.2.2.2.2.2]
    refine ⟨hYO, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro a0 a1 ha0 ha1 _; change Y a0 = Y a1 ∨ _; rw [hYA a0 ha0, hYA a1 ha1]; exact Or.inl rfl
    · intro q0 q1 hq0 hq1 _; change Y q0 = Y q1 ∨ _; rw [hYB q0 hq0, hYB q1 hq1]; exact Or.inl rfl
    · change Y (party0 k) = true → (Y (party3 k) = true ∨ Y (party4 k) = true ∨ Y (party5 k) = true)
      rw [hYp0, hYp3, hYp4, hYp5]; exact hc0
    · intro q hq; change Y q = true → (Y (party3 k) = true ∨ Y (party4 k) = true ∨ Y (party5 k) = true)
      rw [hYB q hq, hYp3, hYp4, hYp5]; exact hcB
    · intro a q ha hq; change ¬ (Y (party0 k) = true ∧ Y a = true ∧ Y q = true)
      rw [hYp0, hYA a ha, hYB q hq]; exact hc0AB
    · intro a q ha hq; change Y (party3 k) = true → (Y (party0 k) = true ∨ Y a = true ∨ Y q = true ∨ Y (party4 k) = true ∨ Y (party5 k) = true)
      rw [hYp3, hYp0, hYA a ha, hYB q hq, hYp4, hYp5]; exact hc3
    · intro q hq; change ¬ (Y (party0 k) = true ∧ Y q = true ∧ Y (party3 k) = true ∧ Y (party4 k) = true ∧ Y (party5 k) = true)
      rw [hYp0, hYB q hq, hYp3, hYp4, hYp5]; exact hc5
  have checkCoarse : ∀ {X' : Fin (6 + k + 1) → Bool} (b0 bA bB b3 b4 b5 : Bool),
      ((b0 = true → (b3 = true ∨ b4 = true ∨ b5 = true)) ∧
       (bB = true → (b3 = true ∨ b4 = true ∨ b5 = true)) ∧
       ¬ (b0 = true ∧ bA = true ∧ bB = true) ∧
       (b3 = true → (b0 = true ∨ bA = true ∨ bB = true ∨ b4 = true ∨ b5 = true)) ∧
       ¬ (b0 = true ∧ bB = true ∧ b3 = true ∧ b4 = true ∧ b5 = true)) →
      (∀ p, X' p = ((b0 && (p.val == 0)) || (b3 && (p.val == 3)) || (b4 && (p.val == 4)) ||
                    (b5 && (p.val == 5)) || (bA && inAAll k p) || (bB && inBAll k p))) →
      X = X' →
      (X (partyO k) = false ∧
       (∀ a0 a1, inAAll k a0 = true → inAAll k a1 = true → a0.val < a1.val →
         X a0 = X a1 ∨ (X a0 = false ∧ X a1 = true ∧ X (party0 k) = false ∧ X (party3 k) = true ∧ X (party4 k) = true)) ∧
       (∀ q0 q1, inBAll k q0 = true → inBAll k q1 = true → q0.val < q1.val →
         X q0 = X q1 ∨ (X q0 = true ∧ X q1 = false ∧ X (party0 k) = false ∧ X (party3 k) = true ∧ X (party4 k) = true)) ∧
       (X (party0 k) = true → (X (party3 k) = true ∨ X (party4 k) = true ∨ X (party5 k) = true)) ∧
       (∀ q, inBAll k q = true → X q = true → (X (party3 k) = true ∨ X (party4 k) = true ∨ X (party5 k) = true)) ∧
       (∀ a q, inAAll k a = true → inBAll k q = true → ¬ (X (party0 k) = true ∧ X a = true ∧ X q = true)) ∧
       (∀ a q, inAAll k a = true → inBAll k q = true →
         X (party3 k) = true → (X (party0 k) = true ∨ X a = true ∨ X q = true ∨ X (party4 k) = true ∨ X (party5 k) = true)) ∧
       (∀ q, inBAll k q = true →
         ¬ (X (party0 k) = true ∧ X q = true ∧ X (party3 k) = true ∧ X (party4 k) = true ∧ X (party5 k) = true))) := by
    intro X' b0 bA bB b3 b4 b5 ⟨h1, h2, h3, h4, h5⟩ hEq hX
    have hfn : X = _ := hX.trans (funext hEq)
    rw [hfn]
    exact hCoarse_all b0 bA bB b3 b4 b5 h1 h2 h3 h4 h5
  rcases hmem with hmL | hmR
  · unfold closedFormTermsL at hmL
    rcases List.mem_append.mp hmL with hmL1 | hmStepL
    · rcases List.mem_append.mp hmL1 with hmFixed | hmDiag
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmFixed
        rcases hmFixed with h | h | h | h | h | h | h | h | h | h | h
        · exact checkCoarse true false true true false false (by decide) (fun p => by simp [sub_134B]) (congrArg Prod.snd h)
        · exact checkCoarse true false true false false true (by decide) (fun p => by simp [sub_136B]) (congrArg Prod.snd h)
        · exact checkCoarse true false false true true false (by decide) (fun p => by simp [sub_145]) (congrArg Prod.snd h)
        · exact checkCoarse true false false true false true (by decide) (fun p => by simp [sub_146]) (congrArg Prod.snd h)
        · exact checkCoarse false true false true false true (by decide) (fun p => by simp [sub_246A]) (congrArg Prod.snd h)
        · exact checkCoarse false false true true false true (by decide) (fun p => by simp [sub_346B]) (congrArg Prod.snd h)
        · exact checkCoarse false false true false true true (by decide) (fun p => by simp [sub_356B]) (congrArg Prod.snd h)
        · exact checkCoarse true true false false true true (by decide) (fun p => by simp [sub_1256A]) (congrArg Prod.snd h)
        · exact checkCoarse false true false true true false (by decide) (fun p => by simp [sub_245A]) (congrArg Prod.snd h)
        · have hX : X = sub_Z0C k := congrArg Prod.snd h
          have heq : sub_Z0C k = fun p => inZRem k 0 p || (if false then inBPre k 0 p else false) || (if true then p.val == 5 else false) := by
            funext p; simp [sub_Z0C]
          rw [hX, heq]; exact hZBC_all 0 false 0 true
        · exact checkCoarse false false true true true false (by decide) (fun p => by simp [sub_345B]) (congrArg Prod.snd h)
      · rcases mem_listOfNat_iff.mp hmDiag with ⟨s, _, heq⟩
        have hX : X = sub_ZB_diag k s := (congrArg Prod.snd heq).symm
        have hf : sub_ZB_diag k s = fun p => inZRem k s p || (if true then inBPre k s p else false) || (if false then p.val == 5 else false) := by
          funext p; simp [sub_ZB_diag]
        rw [hX, hf]; exact hZBC_all s true s false
    · rcases mem_listOfNat_iff.mp hmStepL with ⟨t, _, heq⟩
      have hX : X = sub_ZBC_stepL k t := (congrArg Prod.snd heq).symm
      have hf : sub_ZBC_stepL k t = fun p => inZRem k (t + 1) p || (if true then inBPre k t p else false) || (if true then p.val == 5 else false) := by
        funext p; simp [sub_ZBC_stepL]
      rw [hX, hf]; exact hZBC_all (t + 1) true t true
  · unfold closedFormTermsR at hmR
    rcases List.mem_append.mp hmR with hmR1 | hmEvenR
    · rcases List.mem_append.mp hmR1 with hmR2 | hmZBC_R
      · rcases List.mem_append.mp hmR2 with hmR3 | hmZB_R
        · rcases List.mem_append.mp hmR3 with hmFixed | hm45Z0
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmFixed
            rcases hmFixed with h | h | h | h | h | h | h | h | h | h | h | h
            · exact checkCoarse false true false false false false (by decide) (fun p => by simp [sub_2A]) (congrArg Prod.snd h)
            · exact checkCoarse true false false true false false (by decide) (fun p => by simp [sub_14]) (congrArg Prod.snd h)
            · exact checkCoarse true false false false true false (by decide) (fun p => by simp [sub_15]) (congrArg Prod.snd h)
            · exact checkCoarse true false false false false true (by decide) (fun p => by simp [sub_16]) (congrArg Prod.snd h)
            · exact checkCoarse false false true true false false (by decide) (fun p => by simp [sub_34B]) (congrArg Prod.snd h)
            · exact checkCoarse false false true false true false (by decide) (fun p => by simp [sub_35B]) (congrArg Prod.snd h)
            · exact checkCoarse false false true false false true (by decide) (fun p => by simp [sub_36B]) (congrArg Prod.snd h)
            · exact checkCoarse false false false true false true (by decide) (fun p => by simp [sub_46]) (congrArg Prod.snd h)
            · exact checkCoarse false true false false true true (by decide) (fun p => by simp [sub_256A]) (congrArg Prod.snd h)
            · exact checkCoarse true false true true true false (by decide) (fun p => by simp [sub_1345B]) (congrArg Prod.snd h)
            · exact checkCoarse true false true true false true (by decide) (fun p => by simp [sub_1346B]) (congrArg Prod.snd h)
            · exact checkCoarse true true false true true true (by decide) (fun p => by simp [sub_12456A]) (congrArg Prod.snd h)
          · by_cases hk0 : k = 0
            · simp only [hk0, ↓reduceIte, List.mem_singleton] at hm45Z0
              exact checkCoarse false false false true true false (by decide) (fun p => by simp [sub_45]) (congrArg Prod.snd hm45Z0)
            · simp only [hk0, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hm45Z0
              rcases hm45Z0 with h | h
              · exact checkCoarse false false false true true false (by decide) (fun p => by simp [sub_45]) (congrArg Prod.snd h)
              · have hX : X = sub_Z0 k := congrArg Prod.snd h
                have hf : sub_Z0 k = fun p => inZRem k 0 p || (if false then inBPre k 0 p else false) || (if false then p.val == 5 else false) := by
                  funext p; simp [sub_Z0]
                rw [hX, hf]; exact hZBC_all 0 false 0 false
        · rcases mem_listOfNat_iff.mp hmZB_R with ⟨t, _, heq⟩
          have hX : X = sub_ZB_stepR k t := (congrArg Prod.snd heq).symm
          have hf : sub_ZB_stepR k t = fun p => inZRem k (t + 1) p || (if true then inBPre k t p else false) || (if false then p.val == 5 else false) := by
            funext p; simp [sub_ZB_stepR]
          rw [hX, hf]; exact hZBC_all (t + 1) true t false
      · rcases mem_listOfNat_iff.mp hmZBC_R with ⟨t, _, heq⟩
        have hX : X = sub_ZBC_stepR k t := (congrArg Prod.snd heq).symm
        have hf : sub_ZBC_stepR k t = fun p => inZRem k t p || (if true then inBPre k t p else false) || (if true then p.val == 5 else false) := by
          funext p; simp [sub_ZBC_stepR]
        rw [hX, hf]; exact hZBC_all t true t true
    · by_cases hev : k % 2 = 0
      · simp only [hev, ↓reduceIte, List.mem_singleton] at hmEvenR
        exact checkCoarse false false true true true true (by decide) (fun p => by simp [sub_3456B]) (congrArg Prod.snd hmEvenR)
      · simp [hev] at hmEvenR

/-- For every even subset `M` with `|M| ≥ 6`, the weighted star with heavy arm `pickHeavyExact k M` saturates `F_{6+k}`. -/
theorem flower2p_pickHeavyExact_saturates_closedForm (k : Nat)
    (M : Fin (6 + k + 1) → Bool) (hcard6 : 6 ≤ cardBool M) (heven : cardBool M % 2 = 0) :
    let h := pickHeavyExact k M
    M h = true ∧
    (∀ e ∈ starFlowerEdges (wFlower M h), 0 < e.2.2) ∧
    closedFormLHS k (minCutEntropy (starFlowerEdges (wFlower M h)) (starFlowerBdyRegion (6 + k + 1))) =
      closedFormRHS k (minCutEntropy (starFlowerEdges (wFlower M h)) (starFlowerBdyRegion (6 + k + 1))) := by
  have pickHeavyExact_mem_and_zero_sep (k : Nat) (M : Fin (6 + k + 1) → Bool)
      (hcard6 : 6 ≤ cardBool M) (heven : cardBool M % 2 = 0) :
      M (pickHeavyExact k M) = true ∧
      (∀ e ∈ closedFormTermsL k, isSeparating M (pickHeavyExact k M) e.2 = false) ∧
      (∀ e ∈ closedFormTermsR k, isSeparating M (pickHeavyExact k M) e.2 = false) := by
    have cardBool_partition_AB_base5 (k : Nat) (M : Fin (6 + k + 1) → Bool) :
        cardBool M =
          (trueElems (fun p => M p && inAAll k p)).length +
          (trueElems (fun p => M p && inBAll k p)).length +
          (if M (party0 k) then 1 else 0) +
          (if M (party3 k) then 1 else 0) +
          (if M (party4 k) then 1 else 0) +
          (if M (party5 k) then 1 else 0) +
          (if M (partyO k) then 1 else 0) := by
      rw [length_trueElems, length_trueElems]
      unfold cardBool
      have hpart : ∀ p : Fin (6 + k + 1),
          (if M p then 1 else 0) =
            (if M p && inAAll k p then 1 else 0) +
            (if M p && inBAll k p then 1 else 0) +
            (if p == party0 k then (if M p then 1 else 0) else 0) +
            (if p == party3 k then (if M p then 1 else 0) else 0) +
            (if p == party4 k then (if M p then 1 else 0) else 0) +
            (if p == party5 k then (if M p then 1 else 0) else 0) +
            (if p == partyO k then (if M p then 1 else 0) else 0) := by
        intro ⟨pv, hpv⟩
        by_cases hM : M ⟨pv, hpv⟩ = true
        · simp only [hM, Bool.true_and, ↓reduceIte]
          by_cases hlt6 : pv < 6
          · have hc := _nat_lt6_cases hlt6
            have hn6 : ¬ (6 ≤ pv) := Nat.not_le_of_gt hlt6
            have hnO : pv ≠ 6 + k := Nat.ne_of_lt (Nat.lt_of_lt_of_le hlt6 (Nat.le_add_right 6 k))
            rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;>
              simp [inAAll, inBAll, party0, party3, party4, party5, partyO, hn6, Fin.ext_iff, hnO]
          · by_cases hO : pv = 6 + k
            · subst hO
              rcases _nat_ge6_props (Nat.le_add_right 6 k) with ⟨_, _, n1, n2, n3, n4, n5⟩
              simp [inAAll, inBAll, party0, party3, party4, party5, partyO, Fin.ext_iff, n1, n2, n3, n4, n5]
            · have hge6 : 6 ≤ pv := Nat.le_of_not_lt hlt6
              have hltO : pv < 6 + k := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hpv) hO
              rcases _nat_ge6_props hge6 with ⟨_, n0, n1, n2, n3, n4, n5⟩
              have hne : pv ≠ 0 ∧ pv ≠ 1 ∧ pv ≠ 2 ∧ pv ≠ 3 ∧ pv ≠ 4 ∧ pv ≠ 5 := ⟨n0, n1, n2, n3, n4, n5⟩
              by_cases hev : (pv - 6) % 2 = 0
              · simp [inAAll, inBAll, party0, party3, party4, party5, partyO, Fin.ext_iff,
                      hge6, hltO, hev, hO, hne.1, hne.2.2.1, hne.2.2.2.1, hne.2.2.2.2.1, hne.2.2.2.2.2]
              · have hodd : (pv - 6) % 2 = 1 := by omega
                simp [inAAll, inBAll, party0, party3, party4, party5, partyO, Fin.ext_iff,
                      hge6, hltO, hodd, hO, hne.1, hne.2.1, hne.2.2.2.1, hne.2.2.2.2.1, hne.2.2.2.2.2]
        · have hMf : M ⟨pv, hpv⟩ = false := Bool.eq_false_iff.mpr hM
          simp [hMf]
      have hcongr := sumFin_congr (6 + k + 1) _ _ hpart
      rw [hcongr]
      simp only [sumFin_add_nat, sumFin_ite_eq]
    have isSeparating_eq_false_of_partner {P : Nat}
        {M : Fin P → Bool} {h q : Fin P} {X : Fin P → Bool}
        (hqM : M q = true) (hqne : q ≠ h) (hX : X q = X h) :
        isSeparating M h X = false := by
      apply Bool.eq_false_iff.mpr
      intro hsep
      unfold isSeparating at hsep
      have hq := (allFin_eq_true_iff.mp hsep) q
      simp [hqM, bne_iff_ne.mpr hqne, hX] at hq
    have hpart := cardBool_partition_AB_base5 k M
    have hpwA := pairwise_lt_trueElems (fun p => M p && inAAll k p)
    have hpwB := pairwise_lt_trueElems (fun p => M p && inBAll k p)
    have hmemA : ∀ x ∈ trueElems (fun p => M p && inAAll k p), M x = true ∧ inAAll k x = true := by
      intro x hx; have h := (mem_trueElems_iff _ x).mp hx; simpa [Bool.and_eq_true] using h
    have hmemB : ∀ x ∈ trueElems (fun p => M p && inBAll k p), M x = true ∧ inBAll k x = true := by
      intro x hx; have h := (mem_trueElems_iff _ x).mp hx; simpa [Bool.and_eq_true] using h
    have hne_lt : ∀ {u v : Fin (6 + k + 1)}, u.val < v.val → u ≠ v ∧ v ≠ u :=
      fun {u v} hlt => ⟨fun h => Nat.ne_of_lt hlt (congrArg Fin.val h), fun h => Nat.ne_of_lt hlt (congrArg Fin.val h).symm⟩
    rcases _nat_ge6_props (Nat.le_add_right 6 k) with ⟨_, hO0, _, _, hO3, hO4, hO5⟩
    have h0_ne_O : party0 k ≠ partyO k ∧ partyO k ≠ party0 k :=
      ⟨fun h => hO0 (congrArg Fin.val h).symm, fun h => hO0 (congrArg Fin.val h)⟩
    have h3_ne_O : party3 k ≠ partyO k := fun h => hO3 (congrArg Fin.val h).symm
    have h4_ne_O : party4 k ≠ partyO k := fun h => hO4 (congrArg Fin.val h).symm
    have h5_ne_O : party5 k ≠ partyO k := fun h => hO5 (congrArg Fin.val h).symm
    suffices hmain : M (pickHeavyExact k M) = true ∧
        ∀ (c : Nat) (X : Fin (6 + k + 1) → Bool),
          ((c, X) ∈ closedFormTermsL k ∨ (c, X) ∈ closedFormTermsR k) →
          isSeparating M (pickHeavyExact k M) X = false by
      exact ⟨hmain.1, fun e he => hmain.2 e.1 e.2 (Or.inl he), fun e he => hmain.2 e.1 e.2 (Or.inr he)⟩
    unfold pickHeavyExact
    dsimp only
    cases hmA : trueElems (fun p => M p && inAAll k p) with
    | cons a0 tlA =>
      cases tlA with
      | cons a1 tlA2 =>
        cases tlA2 with
        | cons a2 tlA3 =>
          -- Case 1: |mA| ≥ 3 -> h = a1
          rw [hmA] at hpwA hmemA
          rcases List.pairwise_cons.mp hpwA with ⟨ha0_lt, hpwA1⟩
          rcases List.pairwise_cons.mp hpwA1 with ⟨ha1_lt, _⟩
          have h01 : a0.val < a1.val := ha0_lt a1 (.head _)
          have h12 : a1.val < a2.val := ha1_lt a2 (.head _)
          rcases hmemA a0 (.head _) with ⟨ha0M, ha0A⟩
          rcases hmemA a1 (.tail _ (.head _)) with ⟨ha1M, ha1A⟩
          rcases hmemA a2 (.tail _ (.tail _ (.head _))) with ⟨ha2M, ha2A⟩
          refine ⟨ha1M, fun c X hmem => ?_⟩
          rcases closedFormTerm_structure k hmem with ⟨_, hmonoA, _, _, _, _, _, _⟩
          rcases hmonoA a0 a1 ha0A ha1A h01 with heq01 | ⟨_, ha1t, _, _, _⟩
          · exact isSeparating_eq_false_of_partner ha0M (hne_lt h01).1 heq01
          · rcases hmonoA a1 a2 ha1A ha2A h12 with heq12 | ⟨ha1f, _, _, _, _⟩
            · exact isSeparating_eq_false_of_partner ha2M (hne_lt h12).2 heq12.symm
            · rw [ha1t] at ha1f; cases ha1f
        | nil =>
          -- |mA| = 2: check Case 2 (|mB| ≥ 3) vs Case 3 (|mB| ≤ 2)
          rw [hmA] at hpwA hmemA hpart
          rcases List.pairwise_cons.mp hpwA with ⟨ha0_lt, _⟩
          have h01 : a0.val < a1.val := ha0_lt a1 (.head _)
          rcases hmemA a0 (.head _) with ⟨ha0M, ha0A⟩
          rcases hmemA a1 (.tail _ (.head _)) with ⟨ha1M, ha1A⟩
          cases hmB : trueElems (fun p => M p && inBAll k p) with
          | cons b0 tlB =>
            cases tlB with
            | cons b1 tlB2 =>
              cases tlB2 with
              | cons b2 tlB3 =>
                -- Case 2: |mB| ≥ 3 -> h = b1
                rw [hmB] at hpwB hmemB
                rcases List.pairwise_cons.mp hpwB with ⟨hb0_lt, hpwB1⟩
                rcases List.pairwise_cons.mp hpwB1 with ⟨hb1_lt, _⟩
                have hb01 : b0.val < b1.val := hb0_lt b1 (.head _)
                have hb12 : b1.val < b2.val := hb1_lt b2 (.head _)
                rcases hmemB b0 (.head _) with ⟨hb0M, hb0B⟩
                rcases hmemB b1 (.tail _ (.head _)) with ⟨hb1M, hb1B⟩
                rcases hmemB b2 (.tail _ (.tail _ (.head _))) with ⟨hb2M, hb2B⟩
                refine ⟨hb1M, fun c X hmem => ?_⟩
                rcases closedFormTerm_structure k hmem with ⟨_, _, hmonoB, _, _, _, _, _⟩
                rcases hmonoB b0 b1 hb0B hb1B hb01 with heq01 | ⟨_, hb1f, _, _, _⟩
                · exact isSeparating_eq_false_of_partner hb0M (hne_lt hb01).1 heq01
                · rcases hmonoB b1 b2 hb1B hb2B hb12 with heq12 | ⟨hb1t, _, _, _, _⟩
                  · exact isSeparating_eq_false_of_partner hb2M (hne_lt hb12).2 heq12.symm
                  · rw [hb1f] at hb1t; cases hb1t
              | nil =>
                -- Case 3 with |mB| = 2
                rw [hmB] at hpart
                by_cases h34 : (M (party3 k) || M (party4 k)) = true
                · simp only [h34, ↓reduceIte]
                  refine ⟨ha1M, fun c X hmem => ?_⟩
                  rcases closedFormTerm_structure k hmem with ⟨_, hmonoA, _, _, _, _, _, _⟩
                  rcases hmonoA a0 a1 ha0A ha1A h01 with heq01 | ⟨_, ha1t, _, hp3t, hp4t⟩
                  · exact isSeparating_eq_false_of_partner ha0M (hne_lt h01).1 heq01
                  · rcases Bool.or_eq_true_iff.mp h34 with hm3 | hm4
                    · have hne : party3 k ≠ a1 := fun h => (inAAll_disjoint_other k a1 ha1A).2.2.2.1 (congrArg Fin.val h).symm
                      exact isSeparating_eq_false_of_partner hm3 hne (hp3t.trans ha1t.symm)
                    · have hne : party4 k ≠ a1 := fun h => (inAAll_disjoint_other k a1 ha1A).2.2.2.2.1 (congrArg Fin.val h).symm
                      exact isSeparating_eq_false_of_partner hm4 hne (hp4t.trans ha1t.symm)
                · have h34f : (M (party3 k) || M (party4 k)) = false := Bool.eq_false_iff.mpr h34
                  simp only [h34f, Bool.false_eq_true, ↓reduceIte]
                  have hm3f : M (party3 k) = false := by cases h : M (party3 k) <;> simp [h] at h34f ⊢
                  have hm4f : M (party4 k) = false := by cases h : M (party4 k) <;> simp [h] at h34f ⊢
                  have h0O : M (party0 k) = true ∨ M (partyO k) = true := by
                    rw [hm3f, hm4f] at hpart; dsimp [List.length] at hpart
                    exact _bool_card_cases.1 (M (party0 k)) (M (partyO k)) (M (party5 k)) (hpart ▸ hcard6)
                  refine ⟨ha0M, fun c X hmem => ?_⟩
                  rcases closedFormTerm_structure k hmem with ⟨hpOf, hmonoA, _, _, _, _, _, _⟩
                  rcases hmonoA a0 a1 ha0A ha1A h01 with heq01 | ⟨ha0f, _, hp0f, _, _⟩
                  · exact isSeparating_eq_false_of_partner ha1M (hne_lt h01).2 heq01.symm
                  · rcases h0O with hm0 | hmO
                    · have hne : party0 k ≠ a0 := fun h => (inAAll_disjoint_other k a0 ha0A).2.1 (congrArg Fin.val h).symm
                      exact isSeparating_eq_false_of_partner hm0 hne (hp0f.trans ha0f.symm)
                    · have hne : partyO k ≠ a0 := fun h => (inAAll_disjoint_other k a0 ha0A).2.2.2.2.2.2 (congrArg Fin.val h).symm
                      exact isSeparating_eq_false_of_partner hmO hne (hpOf.trans ha0f.symm)
            | nil =>
              -- Case 3 with |mB| = 1
              rw [hmB] at hpart
              by_cases h34 : (M (party3 k) || M (party4 k)) = true
              · simp only [h34, ↓reduceIte]
                refine ⟨ha1M, fun c X hmem => ?_⟩
                rcases closedFormTerm_structure k hmem with ⟨_, hmonoA, _, _, _, _, _, _⟩
                rcases hmonoA a0 a1 ha0A ha1A h01 with heq01 | ⟨_, ha1t, _, hp3t, hp4t⟩
                · exact isSeparating_eq_false_of_partner ha0M (hne_lt h01).1 heq01
                · rcases Bool.or_eq_true_iff.mp h34 with hm3 | hm4
                  · have hne : party3 k ≠ a1 := fun h => (inAAll_disjoint_other k a1 ha1A).2.2.2.1 (congrArg Fin.val h).symm
                    exact isSeparating_eq_false_of_partner hm3 hne (hp3t.trans ha1t.symm)
                  · have hne : party4 k ≠ a1 := fun h => (inAAll_disjoint_other k a1 ha1A).2.2.2.2.1 (congrArg Fin.val h).symm
                    exact isSeparating_eq_false_of_partner hm4 hne (hp4t.trans ha1t.symm)
              · have h34f : (M (party3 k) || M (party4 k)) = false := Bool.eq_false_iff.mpr h34
                simp only [h34f, Bool.false_eq_true, ↓reduceIte]
                have hm3f : M (party3 k) = false := by cases h : M (party3 k) <;> simp [h] at h34f ⊢
                have hm4f : M (party4 k) = false := by cases h : M (party4 k) <;> simp [h] at h34f ⊢
                have h0O : M (party0 k) = true ∧ M (partyO k) = true := by
                  rw [hm3f, hm4f] at hpart; dsimp [List.length] at hpart
                  exact _bool_card_cases.2.1 (M (party0 k)) (M (partyO k)) (M (party5 k)) (hpart ▸ hcard6)
                refine ⟨ha0M, fun c X hmem => ?_⟩
                rcases closedFormTerm_structure k hmem with ⟨hpOf, hmonoA, _, _, _, _, _, _⟩
                rcases hmonoA a0 a1 ha0A ha1A h01 with heq01 | ⟨ha0f, _, _, _, _⟩
                · exact isSeparating_eq_false_of_partner ha1M (hne_lt h01).2 heq01.symm
                · have hne : partyO k ≠ a0 := fun h => (inAAll_disjoint_other k a0 ha0A).2.2.2.2.2.2 (congrArg Fin.val h).symm
                  exact isSeparating_eq_false_of_partner h0O.2 hne (hpOf.trans ha0f.symm)
          | nil =>
            -- Case 3 with |mB| = 0
            rw [hmB] at hpart
            by_cases h34 : (M (party3 k) || M (party4 k)) = true
            · simp only [h34, ↓reduceIte]
              refine ⟨ha1M, fun c X hmem => ?_⟩
              rcases closedFormTerm_structure k hmem with ⟨_, hmonoA, _, _, _, _, _, _⟩
              rcases hmonoA a0 a1 ha0A ha1A h01 with heq01 | ⟨_, ha1t, _, hp3t, hp4t⟩
              · exact isSeparating_eq_false_of_partner ha0M (hne_lt h01).1 heq01
              · rcases Bool.or_eq_true_iff.mp h34 with hm3 | hm4
                · have hne : party3 k ≠ a1 := fun h => (inAAll_disjoint_other k a1 ha1A).2.2.2.1 (congrArg Fin.val h).symm
                  exact isSeparating_eq_false_of_partner hm3 hne (hp3t.trans ha1t.symm)
                · have hne : party4 k ≠ a1 := fun h => (inAAll_disjoint_other k a1 ha1A).2.2.2.2.1 (congrArg Fin.val h).symm
                  exact isSeparating_eq_false_of_partner hm4 hne (hp4t.trans ha1t.symm)
            · have h34f : (M (party3 k) || M (party4 k)) = false := Bool.eq_false_iff.mpr h34
              have hm3f : M (party3 k) = false := by cases h : M (party3 k) <;> simp [h] at h34f ⊢
              have hm4f : M (party4 k) = false := by cases h : M (party4 k) <;> simp [h] at h34f ⊢
              rw [hm3f, hm4f] at hpart; dsimp [List.length] at hpart
              exact absurd (hpart ▸ hcard6) (_bool_card_cases.2.2.1 (M (party0 k)) (M (partyO k)) (M (party5 k)))
      | nil =>
        -- |mA| = 1: check Case 2 (|mB| ≥ 3), Case 4 (|mB| = 2), Case 5a (|mB| = 0), Case 5c (|mB| = 1)
        rw [hmA] at hmemA hpart
        rcases hmemA a0 (.head _) with ⟨ha0M, ha0A⟩
        cases hmB : trueElems (fun p => M p && inBAll k p) with
        | cons b0 tlB =>
          cases tlB with
          | cons b1 tlB2 =>
            cases tlB2 with
            | cons b2 tlB3 =>
              -- Case 2: |mB| ≥ 3 -> h = b1
              rw [hmB] at hpwB hmemB
              rcases List.pairwise_cons.mp hpwB with ⟨hb0_lt, hpwB1⟩
              rcases List.pairwise_cons.mp hpwB1 with ⟨hb1_lt, _⟩
              have hb01 : b0.val < b1.val := hb0_lt b1 (.head _)
              have hb12 : b1.val < b2.val := hb1_lt b2 (.head _)
              rcases hmemB b0 (.head _) with ⟨hb0M, hb0B⟩
              rcases hmemB b1 (.tail _ (.head _)) with ⟨hb1M, hb1B⟩
              rcases hmemB b2 (.tail _ (.tail _ (.head _))) with ⟨hb2M, hb2B⟩
              refine ⟨hb1M, fun c X hmem => ?_⟩
              rcases closedFormTerm_structure k hmem with ⟨_, _, hmonoB, _, _, _, _, _⟩
              rcases hmonoB b0 b1 hb0B hb1B hb01 with heq01 | ⟨_, hb1f, _, _, _⟩
              · exact isSeparating_eq_false_of_partner hb0M (hne_lt hb01).1 heq01
              · rcases hmonoB b1 b2 hb1B hb2B hb12 with heq12 | ⟨hb1t, _, _, _, _⟩
                · exact isSeparating_eq_false_of_partner hb2M (hne_lt hb12).2 heq12.symm
                · rw [hb1f] at hb1t; cases hb1t
            | nil =>
              -- Case 4 with |mA| = 1, |mB| = 2
              rw [hmB] at hpwB hmemB hpart
              rcases List.pairwise_cons.mp hpwB with ⟨hb0_lt, _⟩
              have hb01 : b0.val < b1.val := hb0_lt b1 (.head _)
              rcases hmemB b0 (.head _) with ⟨hb0M, hb0B⟩
              rcases hmemB b1 (.tail _ (.head _)) with ⟨hb1M, hb1B⟩
              by_cases h34 : (M (party3 k) || M (party4 k)) = true
              · simp only [h34, ↓reduceIte]
                refine ⟨hb0M, fun c X hmem => ?_⟩
                rcases closedFormTerm_structure k hmem with ⟨_, _, hmonoB, _, _, _, _, _⟩
                rcases hmonoB b0 b1 hb0B hb1B hb01 with heq01 | ⟨hb0t, _, _, hp3t, hp4t⟩
                · exact isSeparating_eq_false_of_partner hb1M (hne_lt hb01).2 heq01.symm
                · rcases Bool.or_eq_true_iff.mp h34 with hm3 | hm4
                  · have hne : party3 k ≠ b0 := fun h => (inBAll_disjoint_other k b0 hb0B).2.2.2.1 (congrArg Fin.val h).symm
                    exact isSeparating_eq_false_of_partner hm3 hne (hp3t.trans hb0t.symm)
                  · have hne : party4 k ≠ b0 := fun h => (inBAll_disjoint_other k b0 hb0B).2.2.2.2.1 (congrArg Fin.val h).symm
                    exact isSeparating_eq_false_of_partner hm4 hne (hp4t.trans hb0t.symm)
              · have h34f : (M (party3 k) || M (party4 k)) = false := Bool.eq_false_iff.mpr h34
                simp only [h34f, Bool.false_eq_true, ↓reduceIte]
                have hm3f : M (party3 k) = false := by cases h : M (party3 k) <;> simp [h] at h34f ⊢
                have hm4f : M (party4 k) = false := by cases h : M (party4 k) <;> simp [h] at h34f ⊢
                have h0O : M (party0 k) = true ∧ M (partyO k) = true := by
                  rw [hm3f, hm4f] at hpart; dsimp [List.length] at hpart
                  exact _bool_card_cases.2.2.2.1 (M (party0 k)) (M (partyO k)) (M (party5 k)) (hpart ▸ hcard6)
                refine ⟨hb1M, fun c X hmem => ?_⟩
                rcases closedFormTerm_structure k hmem with ⟨hpOf, _, hmonoB, _, _, _, _, _⟩
                rcases hmonoB b0 b1 hb0B hb1B hb01 with heq01 | ⟨_, hb1f, _, _, _⟩
                · exact isSeparating_eq_false_of_partner hb0M (hne_lt hb01).1 heq01
                · have hne : partyO k ≠ b1 := fun h => (inBAll_disjoint_other k b1 hb1B).2.2.2.2.2.2 (congrArg Fin.val h).symm
                  exact isSeparating_eq_false_of_partner h0O.2 hne (hpOf.trans hb1f.symm)
          | nil =>
            -- Case 5c: |mA| = 1, |mB| = 1 -> |M ∩ {0,3,4,5,O}| = 4
            rw [hmB] at hmemB hpart
            rcases hmemB b0 (.head _) with ⟨hb0M, hb0B⟩
            cases hm0 : M (party0 k)
            · simp only [Bool.not_false, ↓reduceIte]
              have hall4 : M (party3 k) = true ∧ M (party4 k) = true ∧ M (party5 k) = true ∧ M (partyO k) = true := by
                rw [hm0] at hpart; dsimp [List.length] at hpart
                exact _bool_card_cases.2.2.2.2.1 (M (party3 k)) (M (party4 k)) (M (party5 k)) (M (partyO k)) (hpart ▸ hcard6)
              refine ⟨hb0M, fun c X hmem => ?_⟩
              rcases closedFormTerm_structure k hmem with ⟨hpOf, _, _, _, hb_imp, _, _, _⟩
              cases hxb : X b0
              · have hne : partyO k ≠ b0 := fun h => (inBAll_disjoint_other k b0 hb0B).2.2.2.2.2.2 (congrArg Fin.val h).symm
                exact isSeparating_eq_false_of_partner hall4.2.2.2 hne (hpOf.trans hxb.symm)
              · rcases hb_imp b0 hb0B hxb with h3t | h4t | h5t
                · have hne : party3 k ≠ b0 := fun h => (inBAll_disjoint_other k b0 hb0B).2.2.2.1 (congrArg Fin.val h).symm
                  exact isSeparating_eq_false_of_partner hall4.1 hne (h3t.trans hxb.symm)
                · have hne : party4 k ≠ b0 := fun h => (inBAll_disjoint_other k b0 hb0B).2.2.2.2.1 (congrArg Fin.val h).symm
                  exact isSeparating_eq_false_of_partner hall4.2.1 hne (h4t.trans hxb.symm)
                · have hne : party5 k ≠ b0 := fun h => (inBAll_disjoint_other k b0 hb0B).2.2.2.2.2.1 (congrArg Fin.val h).symm
                  exact isSeparating_eq_false_of_partner hall4.2.2.1 hne (h5t.trans hxb.symm)
            · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              cases hmO : M (partyO k)
              · simp only [Bool.false_eq_true, ↓reduceIte]
                have hall3 : M (party3 k) = true ∧ M (party4 k) = true ∧ M (party5 k) = true := by
                  rw [hm0, hmO] at hpart; dsimp [List.length] at hpart
                  exact _bool_card_cases.2.2.2.2.2.1 (M (party3 k)) (M (party4 k)) (M (party5 k)) (hpart ▸ hcard6)
                refine ⟨hall3.1, fun c X hmem => ?_⟩
                rcases closedFormTerm_structure k hmem with ⟨_, _, _, _, _, hno0AB, h3_imp, _⟩
                cases hx3 : X (party3 k)
                · cases hx0 : X (party0 k)
                  · exact isSeparating_eq_false_of_partner hm0 (by simp [party0, party3, Fin.ext_iff]) (hx0.trans hx3.symm)
                  · cases hxa : X a0
                    · have hne : a0 ≠ party3 k := fun h => (inAAll_disjoint_other k a0 ha0A).2.2.2.1 (congrArg Fin.val h)
                      exact isSeparating_eq_false_of_partner ha0M hne (hxa.trans hx3.symm)
                    · cases hxb : X b0
                      · have hne : b0 ≠ party3 k := fun h => (inBAll_disjoint_other k b0 hb0B).2.2.2.1 (congrArg Fin.val h)
                        exact isSeparating_eq_false_of_partner hb0M hne (hxb.trans hx3.symm)
                      · exact absurd ⟨hx0, hxa, hxb⟩ (hno0AB a0 b0 ha0A hb0B)
                · rcases h3_imp a0 b0 ha0A hb0B hx3 with hx0 | hxa | hxb | hx4 | hx5
                  · exact isSeparating_eq_false_of_partner hm0 (by simp [party0, party3, Fin.ext_iff]) (hx0.trans hx3.symm)
                  · have hne : a0 ≠ party3 k := fun h => (inAAll_disjoint_other k a0 ha0A).2.2.2.1 (congrArg Fin.val h)
                    exact isSeparating_eq_false_of_partner ha0M hne (hxa.trans hx3.symm)
                  · have hne : b0 ≠ party3 k := fun h => (inBAll_disjoint_other k b0 hb0B).2.2.2.1 (congrArg Fin.val h)
                    exact isSeparating_eq_false_of_partner hb0M hne (hxb.trans hx3.symm)
                  · exact isSeparating_eq_false_of_partner hall3.2.1 (by simp [party4, party3, Fin.ext_iff]) (hx4.trans hx3.symm)
                  · exact isSeparating_eq_false_of_partner hall3.2.2 (by simp [party5, party3, Fin.ext_iff]) (hx5.trans hx3.symm)
              · simp only [↓reduceIte]
                refine ⟨hmO, fun c X hmem => ?_⟩
                rcases closedFormTerm_structure k hmem with ⟨hpOf, _, _, _, _, hno0AB, _, _⟩
                cases hx0 : X (party0 k)
                · exact isSeparating_eq_false_of_partner hm0 h0_ne_O.1 (hx0.trans hpOf.symm)
                · cases hxa : X a0
                  · have hne : a0 ≠ partyO k := fun h => (inAAll_disjoint_other k a0 ha0A).2.2.2.2.2.2 (congrArg Fin.val h)
                    exact isSeparating_eq_false_of_partner ha0M hne (hxa.trans hpOf.symm)
                  · cases hxb : X b0
                    · have hne : b0 ≠ partyO k := fun h => (inBAll_disjoint_other k b0 hb0B).2.2.2.2.2.2 (congrArg Fin.val h)
                      exact isSeparating_eq_false_of_partner hb0M hne (hxb.trans hpOf.symm)
                    · exact absurd ⟨hx0, hxa, hxb⟩ (hno0AB a0 b0 ha0A hb0B)
        | nil =>
          -- Case 5a: |mA| = 1, |mB| = 0 -> M = {0, a0, 3, 4, 5, O}, h = party0 k
          rw [hmB] at hpart
          have hall5 : M (party0 k) = true ∧ M (party3 k) = true ∧ M (party4 k) = true ∧ M (party5 k) = true ∧ M (partyO k) = true := by
            dsimp [List.length] at hpart
            exact _bool_card_cases.2.2.2.2.2.2.1 (M (party0 k)) (M (party3 k)) (M (party4 k)) (M (party5 k)) (M (partyO k)) (hpart ▸ hcard6)
          refine ⟨hall5.1, fun c X hmem => ?_⟩
          rcases closedFormTerm_structure k hmem with ⟨hpOf, _, _, h0_imp, _, _, _, _⟩
          cases hx0 : X (party0 k)
          · exact isSeparating_eq_false_of_partner hall5.2.2.2.2 h0_ne_O.2 (hpOf.trans hx0.symm)
          · rcases h0_imp hx0 with h3t | h4t | h5t
            · exact isSeparating_eq_false_of_partner hall5.2.1 (by simp [party3, party0, Fin.ext_iff]) (h3t.trans hx0.symm)
            · exact isSeparating_eq_false_of_partner hall5.2.2.1 (by simp [party4, party0, Fin.ext_iff]) (h4t.trans hx0.symm)
            · exact isSeparating_eq_false_of_partner hall5.2.2.2.1 (by simp [party5, party0, Fin.ext_iff]) (h5t.trans hx0.symm)
    | nil =>
      -- |mA| = 0: check Case 2 (|mB| ≥ 3), Case 4 (|mB| = 2), Case 5b (|mB| = 1)
      rw [hmA] at hpart
      cases hmB : trueElems (fun p => M p && inBAll k p) with
      | cons b0 tlB =>
        cases tlB with
        | cons b1 tlB2 =>
          cases tlB2 with
          | cons b2 tlB3 =>
            -- Case 2: |mB| ≥ 3 -> h = b1
            rw [hmB] at hpwB hmemB
            rcases List.pairwise_cons.mp hpwB with ⟨hb0_lt, hpwB1⟩
            rcases List.pairwise_cons.mp hpwB1 with ⟨hb1_lt, _⟩
            have hb01 : b0.val < b1.val := hb0_lt b1 (.head _)
            have hb12 : b1.val < b2.val := hb1_lt b2 (.head _)
            rcases hmemB b0 (.head _) with ⟨hb0M, hb0B⟩
            rcases hmemB b1 (.tail _ (.head _)) with ⟨hb1M, hb1B⟩
            rcases hmemB b2 (.tail _ (.tail _ (.head _))) with ⟨hb2M, hb2B⟩
            refine ⟨hb1M, fun c X hmem => ?_⟩
            rcases closedFormTerm_structure k hmem with ⟨_, _, hmonoB, _, _, _, _, _⟩
            rcases hmonoB b0 b1 hb0B hb1B hb01 with heq01 | ⟨_, hb1f, _, _, _⟩
            · exact isSeparating_eq_false_of_partner hb0M (hne_lt hb01).1 heq01
            · rcases hmonoB b1 b2 hb1B hb2B hb12 with heq12 | ⟨hb1t, _, _, _, _⟩
              · exact isSeparating_eq_false_of_partner hb2M (hne_lt hb12).2 heq12.symm
              · rw [hb1f] at hb1t; cases hb1t
          | nil =>
            -- Case 4 with |mA| = 0, |mB| = 2 -> |M ∩ {0,3,4,5,O}| ≥ 4 -> M p3 || M p4 = true!
            rw [hmB] at hpwB hmemB hpart
            rcases List.pairwise_cons.mp hpwB with ⟨hb0_lt, _⟩
            have hb01 : b0.val < b1.val := hb0_lt b1 (.head _)
            rcases hmemB b0 (.head _) with ⟨hb0M, hb0B⟩
            rcases hmemB b1 (.tail _ (.head _)) with ⟨hb1M, hb1B⟩
            have h34 : (M (party3 k) || M (party4 k)) = true := by
              cases h3 : M (party3 k) <;> cases h4 : M (party4 k)
              · rw [h3, h4] at hpart; dsimp [List.length] at hpart
                exact absurd (hpart ▸ hcard6) (_bool_card_cases.2.2.2.2.2.2.2.1 (M (party0 k)) (M (party5 k)) (M (partyO k)))
              · rfl
              · rfl
              · rfl
            simp only [h34, ↓reduceIte]
            refine ⟨hb0M, fun c X hmem => ?_⟩
            rcases closedFormTerm_structure k hmem with ⟨_, _, hmonoB, _, _, _, _, _⟩
            rcases hmonoB b0 b1 hb0B hb1B hb01 with heq01 | ⟨hb0t, _, _, hp3t, hp4t⟩
            · exact isSeparating_eq_false_of_partner hb1M (hne_lt hb01).2 heq01.symm
            · rcases Bool.or_eq_true_iff.mp h34 with hm3 | hm4
              · have hne : party3 k ≠ b0 := fun h => (inBAll_disjoint_other k b0 hb0B).2.2.2.1 (congrArg Fin.val h).symm
                exact isSeparating_eq_false_of_partner hm3 hne (hp3t.trans hb0t.symm)
              · have hne : party4 k ≠ b0 := fun h => (inBAll_disjoint_other k b0 hb0B).2.2.2.2.1 (congrArg Fin.val h).symm
                exact isSeparating_eq_false_of_partner hm4 hne (hp4t.trans hb0t.symm)
        | nil =>
          -- Case 5b: |mA| = 0, |mB| = 1 -> M = {0, b0, 3, 4, 5, O}, h = partyO k
          rw [hmB] at hmemB hpart
          rcases hmemB b0 (.head _) with ⟨hb0M, hb0B⟩
          have hall5 : M (party0 k) = true ∧ M (party3 k) = true ∧ M (party4 k) = true ∧ M (party5 k) = true ∧ M (partyO k) = true := by
            dsimp [List.length] at hpart
            exact _bool_card_cases.2.2.2.2.2.2.2.2.1 (M (party0 k)) (M (party3 k)) (M (party4 k)) (M (party5 k)) (M (partyO k)) (hpart ▸ hcard6)
          refine ⟨hall5.2.2.2.2, fun c X hmem => ?_⟩
          rcases closedFormTerm_structure k hmem with ⟨hpOf, _, _, _, _, _, _, hno5B⟩
          cases hx0 : X (party0 k)
          · exact isSeparating_eq_false_of_partner hall5.1 h0_ne_O.1 (hx0.trans hpOf.symm)
          · cases hxb : X b0
            · have hne : b0 ≠ partyO k := fun h => (inBAll_disjoint_other k b0 hb0B).2.2.2.2.2.2 (congrArg Fin.val h)
              exact isSeparating_eq_false_of_partner hb0M hne (hxb.trans hpOf.symm)
            · cases hx3 : X (party3 k)
              · exact isSeparating_eq_false_of_partner hall5.2.1 h3_ne_O (hx3.trans hpOf.symm)
              · cases hx4 : X (party4 k)
                · exact isSeparating_eq_false_of_partner hall5.2.2.1 h4_ne_O (hx4.trans hpOf.symm)
                · cases hx5 : X (party5 k)
                  · exact isSeparating_eq_false_of_partner hall5.2.2.2.1 h5_ne_O (hx5.trans hpOf.symm)
                  · exact absurd ⟨hx0, hxb, hx3, hx4, hx5⟩ (hno5B b0 hb0B)
      | nil =>
        rw [hmB] at hpart; dsimp [List.length] at hpart
        exact absurd (hpart ▸ hcard6) (_bool_card_cases.2.2.2.2.2.2.2.2.2 (M (party0 k)) (M (party3 k)) (M (party4 k)) (M (party5 k)) (M (partyO k)))
  have wFlower_saturates_of_zero_sep (k : Nat)
      (M : Fin (6 + k + 1) → Bool) (h : Fin (6 + k + 1))
      (hM : M h = true) (hcard : 4 ≤ cardBool M)
      (hnoL : ∀ e ∈ closedFormTermsL k, isSeparating M h e.2 = false)
      (hnoR : ∀ e ∈ closedFormTermsR k, isSeparating M h e.2 = false) :
      closedFormLHS k (starEntropy (wFlower M h)) =
        closedFormRHS k (starEntropy (wFlower M h)) := by
    have closedForm_wFlower_balance (k : Nat)
        (M : Fin (6 + k + 1) → Bool) (h : Fin (6 + k + 1))
        (hM : M h = true) (hcard : 4 ≤ cardBool M) :
        closedFormLHS k (starEntropy (wFlower M h)) + 2 * closedFormLHS k (sepFun M h) =
          closedFormRHS k (starEntropy (wFlower M h)) + 2 * closedFormRHS k (sepFun M h) := by
      have evalWeightedTerms_add_nat {α : Type}
          (S1 S2 : α → Nat) (T : List (Nat × α)) :
          evalWeightedTerms (fun x => S1 x + S2 x) T =
            evalWeightedTerms S1 T + evalWeightedTerms S2 T := by
        have hnsmul : ∀ c a b : Nat, nsmulW c (a + b) = nsmulW c a + nsmulW c b :=
          fun c a b => nsmulW_add_right c a b
        induction T with
        | nil => rfl
        | cons hd tl ih =>
          rcases hd with ⟨c, x⟩
          simp only [evalWeightedTerms, hnsmul, ih]
          omega
      have evalWeightedTerms_sumFin_nat {α : Type} (n : Nat)
          (F : Fin n → α → Nat) (T : List (Nat × α)) :
          evalWeightedTerms (fun x => sumFin n (fun i => F i x)) T =
            sumFin n (fun i => evalWeightedTerms (F i) T) := by
        induction n with
        | zero =>
          have hz : ∀ L : List (Nat × α), evalWeightedTerms (fun _ : α => (0 : Nat)) L = 0 := by
            intro L; induction L with
            | nil => rfl
            | cons hd tl ihL => rcases hd with ⟨c, x⟩; simp [evalWeightedTerms, nsmulW_zero_right, ihL]
          exact hz T
        | succ m ih =>
          simp only [sumFin]
          rw [evalWeightedTerms_add_nat, ih (fun i => F i.castSucc)]
      have evalWeightedTerms_two_mul_nat {α : Type}
          (S : α → Nat) (T : List (Nat × α)) :
          evalWeightedTerms (fun x => 2 * S x) T = 2 * evalWeightedTerms S T := by
        have h2 : (fun x => 2 * S x) = (fun x => S x + S x) := by funext x; omega
        rw [h2, evalWeightedTerms_add_nat]
        omega
      let B : Fin (6 + k + 1) → (Fin (6 + k + 1) → Bool) → Nat :=
        fun q X => if M q && (q != h) then boolDist (X h) (X q) else 0
      have hpt : (fun X => starEntropy (wFlower M h) X + 2 * sepFun M h X) =
          (fun X => sumFin (6 + k + 1) (fun q => B q X)) :=
        funext (starEntropy_wFlower_add_two_sep M h hM hcard)
      have hB_eq : ∀ q : Fin (6 + k + 1), closedFormLHS k (B q) = closedFormRHS k (B q) := by
        intro q
        dsimp only [B]
        cases (M q && (q != h))
        · unfold closedFormLHS closedFormRHS
          have hz : ∀ L : List (Nat × (Fin (6 + k + 1) → Bool)),
              evalWeightedTerms (fun _ => (0 : Nat)) L = 0 := by
            intro L; induction L with
            | nil => rfl
            | cons hd tl ih => rcases hd with ⟨c, x⟩; simp [evalWeightedTerms, nsmulW_zero_right, ih]
          simp [hz]
        · simpa using closedForm_boolDist_eq k h q
      unfold closedFormLHS closedFormRHS
      have hL : evalWeightedTerms (starEntropy (wFlower M h)) (closedFormTermsL k) +
          2 * evalWeightedTerms (sepFun M h) (closedFormTermsL k) =
          evalWeightedTerms (fun X => sumFin (6 + k + 1) (fun q => B q X)) (closedFormTermsL k) := by
        rw [← evalWeightedTerms_two_mul_nat, ← evalWeightedTerms_add_nat, hpt]
      have hR : evalWeightedTerms (starEntropy (wFlower M h)) (closedFormTermsR k) +
          2 * evalWeightedTerms (sepFun M h) (closedFormTermsR k) =
          evalWeightedTerms (fun X => sumFin (6 + k + 1) (fun q => B q X)) (closedFormTermsR k) := by
        rw [← evalWeightedTerms_two_mul_nat, ← evalWeightedTerms_add_nat, hpt]
      rw [hL, hR, evalWeightedTerms_sumFin_nat, evalWeightedTerms_sumFin_nat]
      apply sumFin_congr
      exact hB_eq
    have heval0 : ∀ (T : List (Nat × (Fin (6 + k + 1) → Bool))),
        (∀ e ∈ T, isSeparating M h e.2 = false) → evalWeightedTerms (sepFun M h) T = 0 := by
      intro T hT
      induction T with
      | nil => rfl
      | cons hd tl ih =>
        rcases hd with ⟨c, X⟩
        have hx : isSeparating M h X = false := hT (c, X) (.head tl)
        simp [evalWeightedTerms, sepFun, hx, nsmulW_zero_right,
              ih (fun e he => hT e (.tail _ he))]
    have hbal := closedForm_wFlower_balance k M h hM hcard
    unfold closedFormLHS closedFormRHS at hbal ⊢
    rw [heval0 (closedFormTermsL k) hnoL, heval0 (closedFormTermsR k) hnoR] at hbal
    omega
  rcases pickHeavyExact_mem_and_zero_sep k M hcard6 heven with ⟨hM, hnoL, hnoR⟩
  refine ⟨hM, starFlowerEdges_pos _, ?_⟩
  have hent : minCutEntropy (starFlowerEdges (wFlower M (pickHeavyExact k M))) (starFlowerBdyRegion (6 + k + 1)) =
      starEntropy (wFlower M (pickHeavyExact k M)) :=
    funext (minCutEntropy_starFlowerEdges_eq _)
  rw [hent]
  exact wFlower_saturates_of_zero_sep k M (pickHeavyExact k M) hM (by omega) hnoL hnoR

/-! ## Section 4b: Base-Lifted & Role-Invariant Tuple Star Saturation -/

/-- Corollary for arbitrary sorted `r`-tuple star/flower weight assignments (`K_4`, `Flower_5`, `BaseFlower6`). -/
theorem closedFormDiff_tupleStar_eq_evalPartyRoleStar (k r : Nat)
    (pts : Fin r → Fin (6 + k + 1))
    (hinc : ∀ i j : Fin r, i.val < j.val → (pts i).val < (pts j).val)
    (slotW : Fin r → Nat) :
    Int.ofNat (closedFormLHS k (starEntropy (tupleWeight pts slotW))) -
      Int.ofNat (closedFormRHS k (starEntropy (tupleWeight pts slotW))) =
      evalPartyRoleStar r (fun i => partyRole k (pts i)) slotW := by
  have hent : starEntropy (tupleWeight pts slotW) =
      fun X => slotStarEntropy slotW (fun i => X (pts i)) :=
    funext (starEntropy_tupleWeight pts slotW)
  rw [hent]
  exact closedFormDiff_eq_evalPartyRoleFunctional k r pts hinc (slotStarEntropy slotW)

/-- Any sorted `r`-tuple weighted star whose `evalPartyRoleStar` value is zero saturates `F_{6+k}`. -/
theorem tupleStar_saturates_of_evalPartyRoleStar_eq_zero (k r : Nat)
    (pts : Fin r → Fin (6 + k + 1))
    (hinc : ∀ i j : Fin r, i.val < j.val → (pts i).val < (pts j).val)
    (slotW : Fin r → Nat)
    (hsat : evalPartyRoleStar r (fun i => partyRole k (pts i)) slotW = 0) :
    (∀ e ∈ starFlowerEdges (tupleWeight pts slotW), 0 < e.2.2) ∧
    closedFormLHS k (minCutEntropy (starFlowerEdges (tupleWeight pts slotW)) (starFlowerBdyRegion (6 + k + 1))) =
      closedFormRHS k (minCutEntropy (starFlowerEdges (tupleWeight pts slotW)) (starFlowerBdyRegion (6 + k + 1))) := by
  refine ⟨starFlowerEdges_pos _, ?_⟩
  have hent : minCutEntropy (starFlowerEdges (tupleWeight pts slotW)) (starFlowerBdyRegion (6 + k + 1)) =
      starEntropy (tupleWeight pts slotW) :=
    funext (minCutEntropy_starFlowerEdges_eq _)
  rw [hent]
  have hdiff := closedFormDiff_tupleStar_eq_evalPartyRoleStar k r pts hinc slotW
  rw [hsat] at hdiff
  simp only [Int.ofNat_eq_natCast] at hdiff
  omega

/-- Canonical embedding of the 7 base parties `Fin 7` into `Fin (6 + k + 1)` (`0..5 ↦ 0..5, 6 ↦ 6 + k`). -/
def liftBaseParty (k : Nat) (q : Fin 7) : Fin (6 + k + 1) :=
  if h : q.val < 6 then ⟨q.val, by omega⟩ else ⟨6 + k, by omega⟩

theorem liftBaseParty_strictMono (k : Nat) {q1 q2 : Fin 7} (hlt : q1.val < q2.val) :
    (liftBaseParty k q1).val < (liftBaseParty k q2).val := by
  unfold liftBaseParty
  have h1 : q1.val < 6 := by omega
  by_cases h2 : q2.val < 6 <;> simp [h1, h2] <;> omega

theorem partyRole_liftBaseParty (k : Nat) (q : Fin 7) :
    partyRole k (liftBaseParty k q) = partyRole 0 q := by
  unfold liftBaseParty partyRole
  by_cases h : q.val < 6
  · simp [h]
  · have hq6 : q.val = 6 := by omega
    have hn6k : ¬ (6 + k < 6) := by omega
    simp [hq6, hn6k]

/-- Every `k = 0` saturating star lifted to `{0..5, O}` via `liftBaseParty k` saturates `F_{6+k}` for all `k`. -/
theorem base_tupleStar_lift_saturates_closedForm (k r : Nat)
    (pts0 : Fin r → Fin 7)
    (hinc0 : ∀ i j : Fin r, i.val < j.val → (pts0 i).val < (pts0 j).val)
    (slotW : Fin r → Nat)
    (hsat0 : closedFormLHS 0 (starEntropy (tupleWeight pts0 slotW)) =
             closedFormRHS 0 (starEntropy (tupleWeight pts0 slotW))) :
    let pts := fun i => liftBaseParty k (pts0 i)
    (∀ e ∈ starFlowerEdges (tupleWeight pts slotW), 0 < e.2.2) ∧
    closedFormLHS k (minCutEntropy (starFlowerEdges (tupleWeight pts slotW)) (starFlowerBdyRegion (6 + k + 1))) =
      closedFormRHS k (minCutEntropy (starFlowerEdges (tupleWeight pts slotW)) (starFlowerBdyRegion (6 + k + 1))) := by
  have hinc : ∀ i j : Fin r, i.val < j.val → (liftBaseParty k (pts0 i)).val < (liftBaseParty k (pts0 j)).val :=
    fun i j hij => liftBaseParty_strictMono k (hinc0 i j hij)
  have hrole_eq : (fun i => partyRole k (liftBaseParty k (pts0 i))) = (fun i => partyRole 0 (pts0 i)) :=
    funext (fun i => partyRole_liftBaseParty k (pts0 i))
  have h0 := closedFormDiff_tupleStar_eq_evalPartyRoleStar 0 r pts0 hinc0 slotW
  rw [hsat0, Int.sub_self] at h0
  apply tupleStar_saturates_of_evalPartyRoleStar_eq_zero k r (fun i => liftBaseParty k (pts0 i)) hinc slotW
  rw [hrole_eq, ← h0]

/-- Slot weights `(2, 1, 1, 1, 1)` for a five-arm weighted star with heavy slot `hIdx : Fin 5`. -/
def flower5SlotW (hIdx : Fin 5) (i : Fin 5) : Nat :=
  if i == hIdx then 2 else 1

end HECFacets
