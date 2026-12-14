import HECFacets.K23Family

namespace HECFacets

def finOfNat4 (n : Nat) : Fin 4 := if h : n < 4 then ⟨n, h⟩ else ⟨0, by decide⟩
def finOfNat5 (n : Nat) : Fin 5 := if h : n < 5 then ⟨n, h⟩ else ⟨0, by decide⟩
def finOfNat6 (n : Nat) : Fin 6 := if h : n < 6 then ⟨n, h⟩ else ⟨0, by decide⟩
def finOfNat7 (n : Nat) : Fin 7 := if h : n < 7 then ⟨n, h⟩ else ⟨0, by decide⟩
def finOfNat9 (n : Nat) : Fin 9 := if h : n < 9 then ⟨n, h⟩ else ⟨0, by decide⟩
def finOfNat41 (n : Nat) : Fin 41 := if h : n < 41 then ⟨n, h⟩ else ⟨0, by decide⟩
def finOfNat42 (n : Nat) : Fin 42 := if h : n < 42 then ⟨n, h⟩ else ⟨0, by decide⟩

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


/-!
Defines ordered weight monoids (including `Nat`, `Int`, and rational weights `RatWeight`),
min-cut entropy over multi-vertex boundary regions, and the closed-form region lists for `F_{6+k}`.
Proves that `F_{6+k}` holds for min-cut entropies on graphs with non-negative weights and matches
the ground coefficient vectors for `k = 0..3`.
-/

/-! ## Section 1: Ordered weight monoids and boundary regions -/

/-- Linearly ordered commutative additive monoid with cancellative order used as an edge-weight domain (with non-negative edge weights). -/
class OrderedWeightMonoid (W : Type u) extends Zero W, Add W, LE W where
  add_assoc   : ∀ a b c : W, (a + b) + c = a + (b + c)
  add_comm    : ∀ a b : W, a + b = b + a
  zero_add    : ∀ a : W, 0 + a = a
  add_zero    : ∀ a : W, a + 0 = a
  le_refl     : ∀ a : W, a ≤ a
  le_trans    : ∀ {a b c : W}, a ≤ b → b ≤ c → a ≤ c
  le_antisymm : ∀ {a b : W}, a ≤ b → b ≤ a → a = b
  le_total    : ∀ a b : W, a ≤ b ∨ b ≤ a
  decLe       : DecidableRel (· ≤ · : W → W → Prop)
  add_le_add  : ∀ {a b c d : W}, a ≤ b → c ≤ d → a + c ≤ b + d
  le_of_add_le_add_right : ∀ {a b c : W}, a + c ≤ b + c → a ≤ b

/-- Canonical natural-number scalar multiple `n • w` in any additive weight type with `0` and `+`. -/
def nsmulW {W : Type u} [Zero W] [Add W] : Nat → W → W
  | 0, _ => 0
  | n + 1, w => nsmulW n w + w

section OrderedWeightMonoidLemmas
variable {W : Type u} [inst : OrderedWeightMonoid W]

theorem owm_add_assoc (a b c : W) : (a + b) + c = a + (b + c) := inst.add_assoc a b c
theorem owm_add_comm (a b : W) : a + b = b + a := inst.add_comm a b
theorem owm_zero_add (a : W) : (0 : W) + a = a := inst.zero_add a
theorem owm_add_zero (a : W) : a + (0 : W) = a := inst.add_zero a
theorem owm_le_refl (a : W) : a ≤ a := inst.le_refl a
theorem owm_le_trans {a b c : W} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := inst.le_trans h1 h2
theorem owm_le_antisymm {a b : W} (h1 : a ≤ b) (h2 : b ≤ a) : a = b := inst.le_antisymm h1 h2
theorem owm_le_total (a b : W) : a ≤ b ∨ b ≤ a := inst.le_total a b
theorem owm_add_le_add {a b c d : W} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d := inst.add_le_add h1 h2

theorem owm_add_left_comm (a b c : W) : a + (b + c) = b + (a + c) := by
  rw [← owm_add_assoc, owm_add_comm a b, owm_add_assoc]

theorem nsmulW_zero (w : W) : nsmulW 0 w = 0 := rfl

theorem nsmulW_one (w : W) : nsmulW 1 w = w := by
  simp [nsmulW, owm_zero_add]

theorem nsmulW_add (a b : Nat) (w : W) : nsmulW (a + b) w = nsmulW a w + nsmulW b w := by
  induction b with
  | zero => simp [nsmulW, owm_add_zero]
  | succ b ih =>
    have hsucc : a + (b + 1) = (a + b) + 1 := by omega
    rw [hsucc]
    simp only [nsmulW, ih, owm_add_assoc]

theorem nsmulW_zero_right (n : Nat) : nsmulW n (0 : W) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [nsmulW, ih, owm_add_zero]

theorem nsmulW_add_right (n : Nat) (u v : W) : nsmulW n (u + v) = nsmulW n u + nsmulW n v := by
  induction n with
  | zero => simp [nsmulW, owm_zero_add]
  | succ n ih =>
    simp only [nsmulW, ih]
    rw [owm_add_assoc, ← owm_add_assoc (nsmulW n v) u v, owm_add_comm (nsmulW n v) u,
        owm_add_assoc u (nsmulW n v) v, ← owm_add_assoc]

theorem nsmulW_nonneg (n : Nat) {w : W} (hw : (0 : W) ≤ w) : (0 : W) ≤ nsmulW n w := by
  induction n with
  | zero => exact owm_le_refl 0
  | succ n ih =>
    simpa [nsmulW, owm_zero_add] using owm_add_le_add ih hw

theorem nsmulW_mono_left {a b : Nat} (hab : a ≤ b) {w : W} (hw : (0 : W) ≤ w) :
    nsmulW a w ≤ nsmulW b w := by
  have hsplit : b = a + (b - a) := by omega
  rw [hsplit, nsmulW_add]
  have hnn : (0 : W) ≤ nsmulW (b - a) w := nsmulW_nonneg (b - a) hw
  have h0 : nsmulW a w + 0 ≤ nsmulW a w + nsmulW (b - a) w :=
    owm_add_le_add (owm_le_refl _) hnn
  rwa [owm_add_zero] at h0

end OrderedWeightMonoidLemmas

/-! ### Weight domain instances (`Nat`, `Int`, `RatWeight`, order embeddings) -/

instance : OrderedWeightMonoid Nat where
  add_assoc := Nat.add_assoc
  add_comm := Nat.add_comm
  zero_add := Nat.zero_add
  add_zero := Nat.add_zero
  le_refl := Nat.le_refl
  le_trans := Nat.le_trans
  le_antisymm := Nat.le_antisymm
  le_total := Nat.le_total
  decLe := inferInstance
  add_le_add := Nat.add_le_add
  le_of_add_le_add_right := Nat.le_of_add_le_add_right

instance : OrderedWeightMonoid Int where
  add_assoc := Int.add_assoc
  add_comm := Int.add_comm
  zero_add := Int.zero_add
  add_zero := Int.add_zero
  le_refl := Int.le_refl
  le_trans := fun h1 h2 => Int.le_trans h1 h2
  le_antisymm := fun h1 h2 => Int.le_antisymm h1 h2
  le_total := Int.le_total
  decLe := inferInstance
  add_le_add := fun h1 h2 => Int.add_le_add h1 h2
  le_of_add_le_add_right := Int.le_of_add_le_add_right

/-- Unreduced rational representative `(num, d)` denoting `num / (d + 1)`. -/
abbrev PreRat : Type := Int × Nat

private def preDen (a : PreRat) : Int := Int.ofNat a.2 + 1

private def preEquiv (a b : PreRat) : Prop :=
  a.1 * preDen b = b.1 * preDen a

private def preAdd (a b : PreRat) : PreRat :=
  (a.1 * preDen b + b.1 * preDen a, a.2 * b.2 + a.2 + b.2)

private def preLeBool (a b : PreRat) : Bool :=
  decide (a.1 * preDen b ≤ b.1 * preDen a)

private theorem preDen_pos (a : PreRat) : 0 < preDen a := by
  have h : 0 < a.2 + 1 := Nat.succ_pos a.2
  exact Int.ofNat_lt.mpr h

private theorem preDen_add (a b : PreRat) : preDen (preAdd a b) = preDen a * preDen b := by
  have h : (a.2 * b.2 + a.2 + b.2) + 1 = (a.2 + 1) * (b.2 + 1) := by
    rw [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
    omega
  exact congrArg Int.ofNat h

/-- Rational weight type `ℚ` constructed as a quotient of `PreRat`. -/
abbrev RatWeight : Type := Quot preEquiv

namespace RatWeight

/-- Constructs the rational number `num / den` for `0 < den`. -/
def mkRat (num : Int) (den : Nat) (_hpos : 0 < den) : RatWeight :=
  Quot.mk preEquiv (num, den - 1)

private theorem add_congr {a1 a2 b1 b2 : PreRat} (ha : preEquiv a1 a2) (hb : preEquiv b1 b2) :
    preEquiv (preAdd a1 b1) (preAdd a2 b2) := by
  unfold preEquiv at *
  rw [preDen_add, preDen_add]
  dsimp only [preAdd]
  have lhs1 : (a1.1 * preDen b1 + b1.1 * preDen a1) * (preDen a2 * preDen b2) =
      (a1.1 * preDen a2) * (preDen b1 * preDen b2) + (b1.1 * preDen b2) * (preDen a1 * preDen a2) := by
    rw [Int.add_mul]
    congr 1
    · rw [Int.mul_assoc, ← Int.mul_assoc (preDen b1) (preDen a2) (preDen b2),
          Int.mul_comm (preDen b1) (preDen a2), Int.mul_assoc (preDen a2) (preDen b1) (preDen b2), ← Int.mul_assoc]
    · rw [Int.mul_assoc, ← Int.mul_assoc (preDen a1) (preDen a2) (preDen b2),
          Int.mul_comm (preDen a1 * preDen a2) (preDen b2), ← Int.mul_assoc]
  have rhs1 : (a2.1 * preDen b2 + b2.1 * preDen a2) * (preDen a1 * preDen b1) =
      (a2.1 * preDen a1) * (preDen b1 * preDen b2) + (b2.1 * preDen b1) * (preDen a1 * preDen a2) := by
    rw [Int.add_mul]
    congr 1
    · rw [Int.mul_assoc, ← Int.mul_assoc (preDen b2) (preDen a1) (preDen b1),
          Int.mul_comm (preDen b2) (preDen a1), Int.mul_assoc (preDen a1) (preDen b2) (preDen b1),
          Int.mul_comm (preDen b2) (preDen b1), ← Int.mul_assoc]
    · rw [Int.mul_assoc, Int.mul_comm (preDen a1) (preDen b1),
          ← Int.mul_assoc (preDen a2) (preDen b1) (preDen a1),
          Int.mul_comm (preDen a2) (preDen b1), Int.mul_assoc (preDen b1) (preDen a2) (preDen a1),
          Int.mul_comm (preDen a2) (preDen a1), ← Int.mul_assoc]
  rw [lhs1, rhs1, ha, hb]

private theorem leBool_congr {a1 a2 b1 b2 : PreRat} (ha : preEquiv a1 a2) (hb : preEquiv b1 b2) :
    preLeBool a1 b1 = preLeBool a2 b2 := by
  unfold preEquiv at ha hb
  have hp1 : 0 < preDen a1 * preDen b1 := by
    simpa using Int.mul_lt_mul_of_pos_right (preDen_pos a1) (preDen_pos b1)
  have hp2 : 0 < preDen a2 * preDen b2 := by
    simpa using Int.mul_lt_mul_of_pos_right (preDen_pos a2) (preDen_pos b2)
  have hid1 : (a1.1 * preDen b1) * (preDen a2 * preDen b2) = (a2.1 * preDen b2) * (preDen a1 * preDen b1) := by
    have t1 : (a1.1 * preDen b1) * (preDen a2 * preDen b2) = (a1.1 * preDen a2) * (preDen b1 * preDen b2) := by
      rw [Int.mul_assoc, ← Int.mul_assoc (preDen b1) (preDen a2) (preDen b2),
          Int.mul_comm (preDen b1) (preDen a2), Int.mul_assoc (preDen a2) (preDen b1) (preDen b2), ← Int.mul_assoc]
    have t2 : (a2.1 * preDen b2) * (preDen a1 * preDen b1) = (a2.1 * preDen a1) * (preDen b1 * preDen b2) := by
      rw [Int.mul_assoc, ← Int.mul_assoc (preDen b2) (preDen a1) (preDen b1),
          Int.mul_comm (preDen b2) (preDen a1), Int.mul_assoc (preDen a1) (preDen b2) (preDen b1),
          Int.mul_comm (preDen b2) (preDen b1), ← Int.mul_assoc]
    rw [t1, t2, ha]
  have hid2 : (b1.1 * preDen a1) * (preDen a2 * preDen b2) = (b2.1 * preDen a2) * (preDen a1 * preDen b1) := by
    have t1 : (b1.1 * preDen a1) * (preDen a2 * preDen b2) = (b1.1 * preDen b2) * (preDen a1 * preDen a2) := by
      rw [Int.mul_assoc, ← Int.mul_assoc (preDen a1) (preDen a2) (preDen b2),
          Int.mul_comm (preDen a1 * preDen a2) (preDen b2), ← Int.mul_assoc]
    have t2 : (b2.1 * preDen a2) * (preDen a1 * preDen b1) = (b2.1 * preDen b1) * (preDen a1 * preDen a2) := by
      rw [Int.mul_assoc, Int.mul_comm (preDen a1) (preDen b1),
          ← Int.mul_assoc (preDen a2) (preDen b1) (preDen a1),
          Int.mul_comm (preDen a2) (preDen b1), Int.mul_assoc (preDen b1) (preDen a2) (preDen a1),
          Int.mul_comm (preDen a2) (preDen a1), ← Int.mul_assoc]
    rw [t1, t2, hb]
  have hiff : (a1.1 * preDen b1 ≤ b1.1 * preDen a1) ↔ (a2.1 * preDen b2 ≤ b2.1 * preDen a2) := by
    constructor
    · intro h; have hm := Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt hp2); rw [hid1, hid2] at hm
      exact Int.le_of_mul_le_mul_right hm hp1
    · intro h; have hm := Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt hp1); rw [← hid1, ← hid2] at hm
      exact Int.le_of_mul_le_mul_right hm hp2
  unfold preLeBool
  by_cases h : a1.1 * preDen b1 ≤ b1.1 * preDen a1
  · simp [h, hiff.mp h]
  · have h2 : ¬ (a2.1 * preDen b2 ≤ b2.1 * preDen a2) := fun hc => h (hiff.mpr hc)
    simp [h, h2]

def add : RatWeight → RatWeight → RatWeight :=
  Quot.lift
    (fun a => Quot.lift (fun b => Quot.mk preEquiv (preAdd a b))
      (fun _ _ hb => Quot.sound (add_congr rfl hb)))
    (fun _ _ ha => by funext q; refine Quot.inductionOn q (fun _ => Quot.sound (add_congr ha rfl)))

def leBool : RatWeight → RatWeight → Bool :=
  Quot.lift
    (fun a => Quot.lift (fun b => preLeBool a b) (fun _ _ hb => leBool_congr rfl hb))
    (fun _ _ ha => by funext q; refine Quot.inductionOn q (fun _ => leBool_congr ha rfl))

instance : Zero RatWeight := ⟨Quot.mk preEquiv (0, 0)⟩
instance : Add RatWeight := ⟨add⟩
instance : LE RatWeight := ⟨fun x y => leBool x y = true⟩

instance : OrderedWeightMonoid RatWeight := by
  have hle_iff : ∀ a b : PreRat,
      ((Quot.mk preEquiv a : RatWeight) ≤ (Quot.mk preEquiv b : RatWeight)) ↔
        a.1 * preDen b ≤ b.1 * preDen a := by
    intro a b; change preLeBool a b = true ↔ _; simp [preLeBool]
  have hmpos : ∀ a b : PreRat, 0 < preDen a * preDen b := fun a b => by
    simpa using Int.mul_lt_mul_of_pos_right (preDen_pos a) (preDen_pos b)
  refine
    { add_assoc := fun x y z => ?_
      add_comm := fun x y => ?_
      zero_add := fun x => ?_
      add_zero := fun x => ?_
      le_refl := fun x => ?_
      le_trans := fun {x y z} hxy hyz => ?_
      le_antisymm := fun {x y} hxy hyx => ?_
      le_total := fun x y => ?_
      decLe := fun x y => (inferInstance : Decidable (leBool x y = true))
      add_le_add := fun {x1 x2 y1 y2} hx hy => ?_
      le_of_add_le_add_right := fun {x y z} h => ?_ }
  · refine Quot.inductionOn x (fun a => Quot.inductionOn y (fun b => Quot.inductionOn z (fun c => ?_)))
    apply Quot.sound; unfold preEquiv
    rw [preDen_add (preAdd a b) c, preDen_add a b, preDen_add a (preAdd b c), preDen_add b c]
    have h1 : (preAdd (preAdd a b) c).1 =
        (a.1 * preDen b + b.1 * preDen a) * preDen c + c.1 * (preDen a * preDen b) := by
      change (preAdd a b).1 * preDen c + c.1 * preDen (preAdd a b) = _
      rw [preDen_add]; rfl
    have h2 : (preAdd a (preAdd b c)).1 =
        a.1 * (preDen b * preDen c) + (b.1 * preDen c + c.1 * preDen b) * preDen a := by
      change a.1 * preDen (preAdd b c) + (preAdd b c).1 * preDen a = _
      rw [preDen_add]; rfl
    rw [h1, h2]
    have hL : ((a.1 * preDen b + b.1 * preDen a) * preDen c + c.1 * (preDen a * preDen b)) =
              (a.1 * (preDen b * preDen c) + (b.1 * preDen c + c.1 * preDen b) * preDen a) := by
      rw [Int.add_mul, Int.add_mul, Int.mul_assoc, Int.mul_assoc b.1 (preDen a) (preDen c),
          Int.mul_comm (preDen a) (preDen c), ← Int.mul_assoc b.1 (preDen c) (preDen a),
          Int.mul_comm (preDen a) (preDen b), ← Int.mul_assoc c.1 (preDen b) (preDen a), Int.add_assoc]
    rw [hL, Int.mul_assoc (preDen a) (preDen b) (preDen c)]
  · refine Quot.inductionOn x (fun a => Quot.inductionOn y (fun b => ?_))
    apply Quot.sound; unfold preEquiv; rw [preDen_add, preDen_add]; dsimp only [preAdd]
    rw [Int.add_comm (a.1 * preDen b) (b.1 * preDen a), Int.mul_comm (preDen a) (preDen b)]
  · refine Quot.inductionOn x (fun a => ?_)
    apply Quot.sound; unfold preEquiv; rw [preDen_add]; dsimp only [preAdd]
    have hd0 : preDen (0, 0) = 1 := rfl
    rw [hd0]
    simp [Int.zero_mul, Int.one_mul, Int.mul_one, Int.zero_add]
  · refine Quot.inductionOn x (fun a => ?_)
    apply Quot.sound; unfold preEquiv; rw [preDen_add]; dsimp only [preAdd]
    have hd0 : preDen (0, 0) = 1 := rfl
    rw [hd0]
    simp [Int.zero_mul, Int.mul_one, Int.add_zero]
  · refine Quot.inductionOn x (fun a => ?_); rw [hle_iff]; exact Int.le_refl _
  · refine Quot.inductionOn x (fun a => Quot.inductionOn y (fun b => Quot.inductionOn z (fun c => ?_))) hxy hyz
    intro h1 h2; rw [hle_iff] at h1 h2 ⊢
    have hm1 := Int.mul_le_mul_of_nonneg_right h1 (Int.le_of_lt (preDen_pos c))
    have hm2 := Int.mul_le_mul_of_nonneg_right h2 (Int.le_of_lt (preDen_pos a))
    have e1 : (a.1 * preDen b) * preDen c = (a.1 * preDen c) * preDen b := by
      rw [Int.mul_assoc, Int.mul_comm (preDen b) (preDen c), ← Int.mul_assoc]
    have e2 : (b.1 * preDen a) * preDen c = (b.1 * preDen c) * preDen a := by
      rw [Int.mul_assoc, Int.mul_comm (preDen a) (preDen c), ← Int.mul_assoc]
    have e3 : (c.1 * preDen b) * preDen a = (c.1 * preDen a) * preDen b := by
      rw [Int.mul_assoc, Int.mul_comm (preDen b) (preDen a), ← Int.mul_assoc]
    rw [e1, e2] at hm1; rw [e3] at hm2
    exact Int.le_of_mul_le_mul_right (Int.le_trans hm1 hm2) (preDen_pos b)
  · refine Quot.inductionOn x (fun a => Quot.inductionOn y (fun b => ?_)) hxy hyx
    intro h1 h2; rw [hle_iff] at h1 h2; exact Quot.sound (Int.le_antisymm h1 h2)
  · refine Quot.inductionOn x (fun a => Quot.inductionOn y (fun b => ?_))
    rw [hle_iff, hle_iff]; exact Int.le_total _ _
  · refine Quot.inductionOn x1 (fun a1 => Quot.inductionOn x2 (fun a2 =>
      Quot.inductionOn y1 (fun b1 => Quot.inductionOn y2 (fun b2 => ?_)))) hx hy
    intro h1 h2; rw [hle_iff] at h1 h2
    change (Quot.mk preEquiv (preAdd a1 b1) : RatWeight) ≤ Quot.mk preEquiv (preAdd a2 b2)
    rw [hle_iff, preDen_add, preDen_add]; dsimp only [preAdd]
    have m1 := Int.mul_le_mul_of_nonneg_right h1 (Int.le_of_lt (hmpos b1 b2))
    have m2 := Int.mul_le_mul_of_nonneg_right h2 (Int.le_of_lt (hmpos a1 a2))
    have lhs_eq : (a1.1 * preDen b1 + b1.1 * preDen a1) * (preDen a2 * preDen b2) =
        (a1.1 * preDen a2) * (preDen b1 * preDen b2) + (b1.1 * preDen b2) * (preDen a1 * preDen a2) := by
      rw [Int.add_mul]; congr 1
      · rw [Int.mul_assoc, ← Int.mul_assoc (preDen b1) (preDen a2) (preDen b2),
            Int.mul_comm (preDen b1) (preDen a2), Int.mul_assoc (preDen a2) (preDen b1) (preDen b2), ← Int.mul_assoc]
      · rw [Int.mul_assoc, ← Int.mul_assoc (preDen a1) (preDen a2) (preDen b2),
            Int.mul_comm (preDen a1 * preDen a2) (preDen b2), ← Int.mul_assoc]
    have rhs_eq : (a2.1 * preDen b2 + b2.1 * preDen a2) * (preDen a1 * preDen b1) =
        (a2.1 * preDen a1) * (preDen b1 * preDen b2) + (b2.1 * preDen b1) * (preDen a1 * preDen a2) := by
      rw [Int.add_mul]; congr 1
      · rw [Int.mul_assoc, ← Int.mul_assoc (preDen b2) (preDen a1) (preDen b1),
            Int.mul_comm (preDen b2) (preDen a1), Int.mul_assoc (preDen a1) (preDen b2) (preDen b1),
            Int.mul_comm (preDen b2) (preDen b1), ← Int.mul_assoc]
      · rw [Int.mul_assoc, Int.mul_comm (preDen a1) (preDen b1),
            ← Int.mul_assoc (preDen a2) (preDen b1) (preDen a1),
            Int.mul_comm (preDen a2) (preDen b1), Int.mul_assoc (preDen b1) (preDen a2) (preDen a1),
            Int.mul_comm (preDen a2) (preDen a1), ← Int.mul_assoc]
    rw [lhs_eq, rhs_eq]; exact Int.add_le_add m1 m2
  · refine Quot.inductionOn x (fun a => Quot.inductionOn y (fun b => Quot.inductionOn z (fun c => ?_))) h
    intro hle
    change (Quot.mk preEquiv (preAdd a c) : RatWeight) ≤ Quot.mk preEquiv (preAdd b c) at hle
    rw [hle_iff] at hle ⊢; rw [preDen_add, preDen_add] at hle; dsimp only [preAdd] at hle
    have hc2 : 0 < preDen c * preDen c := hmpos c c
    have hL : (a.1 * preDen c + c.1 * preDen a) * (preDen b * preDen c) =
        (a.1 * preDen b) * (preDen c * preDen c) + (c.1 * preDen c) * (preDen a * preDen b) := by
      rw [Int.add_mul]; congr 1
      · rw [Int.mul_assoc, ← Int.mul_assoc (preDen c) (preDen b) (preDen c),
            Int.mul_comm (preDen c) (preDen b), Int.mul_assoc (preDen b) (preDen c) (preDen c), ← Int.mul_assoc]
      · rw [Int.mul_assoc, ← Int.mul_assoc (preDen a) (preDen b) (preDen c),
            Int.mul_comm (preDen a * preDen b) (preDen c), ← Int.mul_assoc]
    have hR : (b.1 * preDen c + c.1 * preDen b) * (preDen a * preDen c) =
        (b.1 * preDen a) * (preDen c * preDen c) + (c.1 * preDen c) * (preDen a * preDen b) := by
      rw [Int.add_mul]; congr 1
      · rw [Int.mul_assoc, ← Int.mul_assoc (preDen c) (preDen a) (preDen c),
            Int.mul_comm (preDen c) (preDen a), Int.mul_assoc (preDen a) (preDen c) (preDen c), ← Int.mul_assoc]
      · rw [Int.mul_assoc, Int.mul_comm (preDen a) (preDen c),
            ← Int.mul_assoc (preDen b) (preDen c) (preDen a),
            Int.mul_comm (preDen b) (preDen c), Int.mul_assoc (preDen c) (preDen b) (preDen a),
            Int.mul_comm (preDen b) (preDen a), ← Int.mul_assoc]
    rw [hL, hR] at hle
    have hsub : (a.1 * preDen b) * (preDen c * preDen c) ≤ (b.1 * preDen a) * (preDen c * preDen c) := by omega
    exact Int.le_of_mul_le_mul_right hsub hc2

end RatWeight

/-- Checks `1/3 + 1/6 = 1/2` in `RatWeight`. -/
theorem ratWeight_third_plus_sixth_eq_half :
    RatWeight.mkRat 1 3 (Nat.succ_pos 2) + RatWeight.mkRat 1 6 (Nat.succ_pos 5) =
      RatWeight.mkRat 1 2 (Nat.succ_pos 1) :=
  Quot.sound rfl

/-- Pullback of an `OrderedWeightMonoid` along an injective additive order-embedding. -/
@[instance_reducible]
def OrderedWeightMonoid.ofOrderEmbedding
    {R : Type v} {W : Type u} [Zero R] [Add R] [LE R]
    [instW : OrderedWeightMonoid W]
    (decLeR : DecidableRel (· ≤ · : R → R → Prop))
    (ι : R → W)
    (hInj  : Function.Injective ι)
    (hZero : ι 0 = 0)
    (hAdd  : ∀ x y : R, ι (x + y) = ι x + ι y)
    (hLe   : ∀ x y : R, x ≤ y ↔ ι x ≤ ι y) :
    OrderedWeightMonoid R where
  add_assoc := fun a b c => hInj (by simp only [hAdd, owm_add_assoc])
  add_comm := fun a b => hInj (by simp only [hAdd, owm_add_comm])
  zero_add := fun a => hInj (by simp only [hAdd, hZero, owm_zero_add])
  add_zero := fun a => hInj (by simp only [hAdd, hZero, owm_add_zero])
  le_refl := fun a => (hLe a a).mpr (owm_le_refl _)
  le_trans := fun h1 h2 => (hLe _ _).mpr (owm_le_trans ((hLe _ _).mp h1) ((hLe _ _).mp h2))
  le_antisymm := fun h1 h2 => hInj (owm_le_antisymm ((hLe _ _).mp h1) ((hLe _ _).mp h2))
  le_total := fun a b =>
    match owm_le_total (ι a) (ι b) with
    | Or.inl h => Or.inl ((hLe a b).mpr h)
    | Or.inr h => Or.inr ((hLe b a).mpr h)
  decLe := decLeR
  add_le_add := fun h1 h2 =>
    (hLe _ _).mpr (by rw [hAdd, hAdd]; exact owm_add_le_add ((hLe _ _).mp h1) ((hLe _ _).mp h2))
  le_of_add_le_add_right := fun h =>
    (hLe _ _).mpr (instW.le_of_add_le_add_right (by rw [← hAdd, ← hAdd]; exact (hLe _ _).mp h))

/-! ### Polymorphic Sums & Undirected Graph Cut Capacity `cutWeightW` -/

/-- Polymorphic finite sum `∑_{i : Fin n} g i` in any additive weight domain `W`. -/
def sumFinW {W : Type u} [Zero W] [Add W] : (n : Nat) → (Fin n → W) → W
  | 0, _ => 0
  | n + 1, g => sumFinW n (fun i => g i.castSucc) + g (Fin.last n)

section SumFinWLemmas
variable {W : Type u} [OrderedWeightMonoid W]

theorem sumFinW_zero (n : Nat) : sumFinW n (fun _ => (0 : W)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [sumFinW, ih, owm_add_zero]

theorem sumFinW_congr (n : Nat) (g h : Fin n → W) (heq : ∀ i, g i = h i) :
    sumFinW n g = sumFinW n h := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumFinW]
    rw [ih (fun i => g i.castSucc) (fun i => h i.castSucc) (fun i => heq i.castSucc), heq (Fin.last n)]

theorem sumFinW_add (n : Nat) (g h : Fin n → W) :
    sumFinW n (fun i => g i + h i) = sumFinW n g + sumFinW n h := by
  induction n with
  | zero => simp [sumFinW, owm_zero_add]
  | succ n ih =>
    simp only [sumFinW, ih (fun i => g i.castSucc) (fun i => h i.castSucc)]
    rw [owm_add_assoc, ← owm_add_assoc (sumFinW n (fun i => h i.castSucc)) (g (Fin.last n)) (h (Fin.last n)),
        owm_add_comm (sumFinW n (fun i => h i.castSucc)) (g (Fin.last n)),
        owm_add_assoc (g (Fin.last n)) _ _, ← owm_add_assoc]

theorem sumFinW_le (n : Nat) (g h : Fin n → W) (hle : ∀ i, g i ≤ h i) :
    sumFinW n g ≤ sumFinW n h := by
  induction n with
  | zero => exact owm_le_refl 0
  | succ n ih =>
    simp only [sumFinW]
    exact owm_add_le_add (ih _ _ (fun i => hle i.castSucc)) (hle (Fin.last n))

theorem sumFinW_nsmulW (n : Nat) (c : Fin n → Nat) (w : W) :
    sumFinW n (fun i => nsmulW (c i) w) = nsmulW (sumFin n c) w := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumFinW, sumFin, nsmulW_add]
    rw [ih (fun i => c i.castSucc)]

end SumFinWLemmas

/-- Polymorphic weighted cut capacity of `cut : Fin V → Bool` on an undirected edge list
    `edges : List (Fin V × Fin V × W)`. -/
def cutWeightW {W : Type u} [Zero W] [Add W] {V : Nat}
    (edges : List (Fin V × Fin V × W)) (cut : Fin V → Bool) : W :=
  match edges with
  | [] => 0
  | (u, v, w) :: rest =>
    (if cut u != cut v then w else 0) + cutWeightW rest cut

/-- Weighted contraction-map cut inequality over an `OrderedWeightMonoid W` with non-negative edge weights. -/
theorem weighted_contraction_implies_cut_inequality_W {W : Type u} [OrderedWeightMonoid W]
    {V M R : Nat}
    (alpha : Fin M → Nat)
    (f : Fin (2 ^ M) → Fin (2 ^ R))
    (hcontr : ∀ x y : Fin (2 ^ M),
      hammingDistNat R (f x).val (f y).val ≤ weightedHammingDistNat M alpha x.val y.val)
    (edges : List (Fin V × Fin V × W))
    (hw : ∀ e ∈ edges, (0 : W) ≤ e.2.2)
    (lhsCuts : Fin M → Fin V → Bool) :
    sumFinW R (fun r => cutWeightW edges (inducedRhsCut f lhsCuts r)) ≤
      sumFinW M (fun l => nsmulW (alpha l) (cutWeightW edges (lhsCuts l))) := by
  have sumFinW_weighted_cutWeightW_eq_edge_sum {W : Type u} [OrderedWeightMonoid W] {V m : Nat}
      (alpha : Fin m → Nat)
      (edges : List (Fin V × Fin V × W))
      (cuts : Fin m → Fin V → Bool) :
      sumFinW m (fun i => nsmulW (alpha i) (cutWeightW edges (cuts i))) =
        match edges with
        | [] => 0
        | (u, v, w) :: rest =>
          nsmulW (sumFin m (fun i => if cuts i u != cuts i v then alpha i else 0)) w +
          sumFinW m (fun i => nsmulW (alpha i) (cutWeightW rest (cuts i))) := by
    cases edges with
    | nil =>
      have h0 : sumFinW m (fun i => nsmulW (alpha i) (cutWeightW ([] : List (Fin V × Fin V × W)) (cuts i))) =
                sumFinW m (fun _ => (0 : W)) := by
        apply sumFinW_congr; intro i; simp [cutWeightW, nsmulW_zero_right]
      rw [h0, sumFinW_zero]
    | cons e rest =>
      rcases e with ⟨u, v, w⟩
      have hsplit : sumFinW m (fun i => nsmulW (alpha i) (cutWeightW ((u, v, w) :: rest) (cuts i))) =
          sumFinW m (fun i =>
            nsmulW (if cuts i u != cuts i v then alpha i else 0) w +
            nsmulW (alpha i) (cutWeightW rest (cuts i))) := by
        apply sumFinW_congr
        intro i
        simp only [cutWeightW, nsmulW_add_right]
        cases (cuts i u != cuts i v)
        · simp [nsmulW_zero_right, nsmulW_zero]
        · simp
      rw [hsplit, sumFinW_add, sumFinW_nsmulW]
  have sumFinW_cutWeightW_eq_edge_sum {W : Type u} [OrderedWeightMonoid W] {V m : Nat}
      (edges : List (Fin V × Fin V × W)) (cuts : Fin m → Fin V → Bool) :
      sumFinW m (fun i => cutWeightW edges (cuts i)) =
        match edges with
        | [] => 0
        | (u, v, w) :: rest =>
          nsmulW (sumFin m (fun i => if cuts i u != cuts i v then 1 else 0)) w +
          sumFinW m (fun i => cutWeightW rest (cuts i)) := by
    cases edges with
    | nil =>
      simpa [cutWeightW] using sumFinW_zero (W := W) m
    | cons e rest =>
      rcases e with ⟨u, v, w⟩
      simp only [cutWeightW]
      rw [sumFinW_add]
      have h1 : sumFinW m (fun i => if cuts i u != cuts i v then w else (0 : W)) =
                sumFinW m (fun i => nsmulW (if cuts i u != cuts i v then 1 else 0) w) := by
        apply sumFinW_congr
        intro i
        cases (cuts i u != cuts i v)
        · simp [nsmulW]
        · simp [nsmulW_one]
      rw [h1, sumFinW_nsmulW]
  induction edges with
  | nil =>
    rw [sumFinW_cutWeightW_eq_edge_sum, sumFinW_weighted_cutWeightW_eq_edge_sum]
    exact owm_le_refl 0
  | cons e rest ih =>
    rcases e with ⟨u, v, w⟩
    rw [sumFinW_cutWeightW_eq_edge_sum, sumFinW_weighted_cutWeightW_eq_edge_sum]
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
              hammingDistNat R (f xu).val (f xv).val := rfl
    rw [hL, hR]
    have hw0 : (0 : W) ≤ w := hw (u, v, w) (.head rest)
    have hedge : nsmulW (hammingDistNat R (f xu).val (f xv).val) w ≤
                 nsmulW (weightedHammingDistNat M alpha xu.val xv.val) w :=
      nsmulW_mono_left (hcontr xu xv) hw0
    exact owm_add_le_add hedge (ih (fun e' he' => hw e' (.tail _ he')))

/-- Cut inequality for the `m`-step `K_{2,3}` transducer over an `OrderedWeightMonoid W` with non-negative edge weights. -/
theorem transducer_cut_inequality_W {W : Type u} [OrderedWeightMonoid W] {V m : Nat}
    (edges : List (Fin V × Fin V × W))
    (hw : ∀ e ∈ edges, (0 : W) ≤ e.2.2)
    (initCuts : Fin 3 → Fin V → Bool)
    (stepCuts : Fin m → Fin 2 → Fin V → Bool)
    (capCuts  : Fin 9 → Fin V → Bool) :
    (cutWeightW edges (inducedInitCut initCuts stepCuts capCuts) +
      sumFinW m (fun t => sumFinW 2 (fun j => cutWeightW edges (inducedStepCut initCuts stepCuts capCuts t j)))) +
      sumFinW 20 (fun r => cutWeightW edges (inducedCapCut initCuts stepCuts capCuts r)) ≤
    (sumFinW 3 (fun i => cutWeightW edges (initCuts i)) +
      sumFinW m (fun t => sumFinW 2 (fun j => cutWeightW edges (stepCuts t j)))) +
      sumFinW 9 (fun c => nsmulW (capAlpha c) (cutWeightW edges (capCuts c))) := by
  have sumFinW2_cutWeightW_eq_edge_sum {W : Type u} [OrderedWeightMonoid W] {V m : Nat}
      (edges : List (Fin V × Fin V × W))
      (cuts : Fin m → Fin 2 → Fin V → Bool) :
      sumFinW m (fun t => sumFinW 2 (fun j => cutWeightW edges (cuts t j))) =
        match edges with
        | [] => 0
        | (u, v, w) :: rest =>
          nsmulW (sumFin m (fun t => sumFin 2 (fun j => if cuts t j u != cuts t j v then 1 else 0))) w +
          sumFinW m (fun t => sumFinW 2 (fun j => cutWeightW rest (cuts t j))) := by
    have sumFinW_cutWeightW_eq_edge_sum {W : Type u} [OrderedWeightMonoid W] {V m : Nat}
        (edges : List (Fin V × Fin V × W)) (cuts : Fin m → Fin V → Bool) :
        sumFinW m (fun i => cutWeightW edges (cuts i)) =
          match edges with
          | [] => 0
          | (u, v, w) :: rest =>
            nsmulW (sumFin m (fun i => if cuts i u != cuts i v then 1 else 0)) w +
            sumFinW m (fun i => cutWeightW rest (cuts i)) := by
      cases edges with
      | nil =>
        simpa [cutWeightW] using sumFinW_zero (W := W) m
      | cons e rest =>
        rcases e with ⟨u, v, w⟩
        simp only [cutWeightW]
        rw [sumFinW_add]
        have h1 : sumFinW m (fun i => if cuts i u != cuts i v then w else (0 : W)) =
                  sumFinW m (fun i => nsmulW (if cuts i u != cuts i v then 1 else 0) w) := by
          apply sumFinW_congr
          intro i
          cases (cuts i u != cuts i v)
          · simp [nsmulW]
          · simp [nsmulW_one]
        rw [h1, sumFinW_nsmulW]
    cases edges with
    | nil =>
      have h0 : sumFinW m (fun t => sumFinW 2 (fun j => cutWeightW ([] : List (Fin V × Fin V × W)) (cuts t j))) =
                sumFinW m (fun _ => (0 : W)) := by
        apply sumFinW_congr; intro t; simpa [cutWeightW] using sumFinW_zero (W := W) 2
      rw [h0, sumFinW_zero]
    | cons e rest =>
      rcases e with ⟨u, v, w⟩
      have hsplit : sumFinW m (fun t => sumFinW 2 (fun j => cutWeightW ((u, v, w) :: rest) (cuts t j))) =
          sumFinW m (fun t =>
            nsmulW (sumFin 2 (fun j => if cuts t j u != cuts t j v then 1 else 0)) w +
            sumFinW 2 (fun j => cutWeightW rest (cuts t j))) := by
        apply sumFinW_congr
        intro t
        exact sumFinW_cutWeightW_eq_edge_sum ((u, v, w) :: rest) (cuts t)
      rw [hsplit, sumFinW_add, sumFinW_nsmulW]
  have sumFinW_weighted_cutWeightW_eq_edge_sum {W : Type u} [OrderedWeightMonoid W] {V m : Nat}
      (alpha : Fin m → Nat)
      (edges : List (Fin V × Fin V × W))
      (cuts : Fin m → Fin V → Bool) :
      sumFinW m (fun i => nsmulW (alpha i) (cutWeightW edges (cuts i))) =
        match edges with
        | [] => 0
        | (u, v, w) :: rest =>
          nsmulW (sumFin m (fun i => if cuts i u != cuts i v then alpha i else 0)) w +
          sumFinW m (fun i => nsmulW (alpha i) (cutWeightW rest (cuts i))) := by
    cases edges with
    | nil =>
      have h0 : sumFinW m (fun i => nsmulW (alpha i) (cutWeightW ([] : List (Fin V × Fin V × W)) (cuts i))) =
                sumFinW m (fun _ => (0 : W)) := by
        apply sumFinW_congr; intro i; simp [cutWeightW, nsmulW_zero_right]
      rw [h0, sumFinW_zero]
    | cons e rest =>
      rcases e with ⟨u, v, w⟩
      have hsplit : sumFinW m (fun i => nsmulW (alpha i) (cutWeightW ((u, v, w) :: rest) (cuts i))) =
          sumFinW m (fun i =>
            nsmulW (if cuts i u != cuts i v then alpha i else 0) w +
            nsmulW (alpha i) (cutWeightW rest (cuts i))) := by
        apply sumFinW_congr
        intro i
        simp only [cutWeightW, nsmulW_add_right]
        cases (cuts i u != cuts i v)
        · simp [nsmulW_zero_right, nsmulW_zero]
        · simp
      rw [hsplit, sumFinW_add, sumFinW_nsmulW]
  have sumFinW_cutWeightW_eq_edge_sum {W : Type u} [OrderedWeightMonoid W] {V m : Nat}
      (edges : List (Fin V × Fin V × W)) (cuts : Fin m → Fin V → Bool) :
      sumFinW m (fun i => cutWeightW edges (cuts i)) =
        match edges with
        | [] => 0
        | (u, v, w) :: rest =>
          nsmulW (sumFin m (fun i => if cuts i u != cuts i v then 1 else 0)) w +
          sumFinW m (fun i => cutWeightW rest (cuts i)) := by
    cases edges with
    | nil =>
      simpa [cutWeightW] using sumFinW_zero (W := W) m
    | cons e rest =>
      rcases e with ⟨u, v, w⟩
      simp only [cutWeightW]
      rw [sumFinW_add]
      have h1 : sumFinW m (fun i => if cuts i u != cuts i v then w else (0 : W)) =
                sumFinW m (fun i => nsmulW (if cuts i u != cuts i v then 1 else 0) w) := by
        apply sumFinW_congr
        intro i
        cases (cuts i u != cuts i v)
        · simp [nsmulW]
        · simp [nsmulW_one]
      rw [h1, sumFinW_nsmulW]
  induction edges with
  | nil =>
    rw [sumFinW_cutWeightW_eq_edge_sum, sumFinW2_cutWeightW_eq_edge_sum,
        sumFinW_cutWeightW_eq_edge_sum, sumFinW2_cutWeightW_eq_edge_sum,
        sumFinW_weighted_cutWeightW_eq_edge_sum]
    simp [cutWeightW, owm_add_zero]
    exact owm_le_refl 0
  | cons e rest ih =>
    rcases e with ⟨u, v, w⟩
    rw [sumFinW_cutWeightW_eq_edge_sum, sumFinW2_cutWeightW_eq_edge_sum,
        sumFinW_cutWeightW_eq_edge_sum, sumFinW2_cutWeightW_eq_edge_sum,
        sumFinW_weighted_cutWeightW_eq_edge_sum]
    simp only [cutWeightW]
    let xu := encodeVertexInput initCuts stepCuts capCuts u
    let xv := encodeVertexInput initCuts stepCuts capCuts v
    have hL_init : sumFin 3 (fun i => if initCuts i u != initCuts i v then 1 else 0) =
        hammingDistNat 3 xu.initBits.val xv.initBits.val := by
      unfold hammingDistNat; apply sumFin_congr; intro i
      simp only [xu, xv, encodeVertexInput, bitAt_encodeBits]
    have hL_step : sumFin m (fun t => sumFin 2 (fun j => if stepCuts t j u != stepCuts t j v then 1 else 0)) =
        sumFin m (fun t => hammingDistNat 2 (xu.stepBits t).val (xv.stepBits t).val) := by
      apply sumFin_congr; intro t; unfold hammingDistNat; apply sumFin_congr; intro j
      simp only [xu, xv, encodeVertexInput, bitAt_encodeBits]
    have hL_cap : sumFin 9 (fun c => if capCuts c u != capCuts c v then capAlpha c else 0) =
        weightedHammingDistNat 9 capAlpha xu.capBits.val xv.capBits.val := by
      unfold weightedHammingDistNat; apply sumFin_congr; intro c
      simp only [xu, xv, encodeVertexInput, bitAt_encodeBits]
    have hR_init : (if inducedInitCut initCuts stepCuts capCuts u != inducedInitCut initCuts stepCuts capCuts v then w else (0 : W)) =
        nsmulW (boolDist (runTransducer m xu).initBit (runTransducer m xv).initBit) w := by
      unfold inducedInitCut boolDist
      cases ((runTransducer m xu).initBit != (runTransducer m xv).initBit)
      · simp [nsmulW]
      · simp [nsmulW_one]
    have hR_step : sumFin m (fun t => sumFin 2 (fun j =>
          if inducedStepCut initCuts stepCuts capCuts t j u != inducedStepCut initCuts stepCuts capCuts t j v then 1 else 0)) =
        sumFin m (fun t => hammingDistNat 2 ((runTransducer m xu).stepBits t).val ((runTransducer m xv).stepBits t).val) := rfl
    have hR_cap : sumFin 20 (fun r =>
          if inducedCapCut initCuts stepCuts capCuts r u != inducedCapCut initCuts stepCuts capCuts r v then 1 else 0) =
        hammingDistNat 20 (runTransducer m xu).capBits.val (runTransducer m xv).capBits.val := rfl
    rw [hL_init, hL_step, hL_cap, hR_init, hR_step, hR_cap]
    -- Regroup `(e1 + r1) + (e2 + r2) + (e3 + r3)` into `(e1 + e2 + e3) + (r1 + r2 + r3)`
    have regroup : ∀ (e1 r1 e2 r2 e3 r3 : W),
        ((e1 + r1) + (e2 + r2)) + (e3 + r3) = ((e1 + e2) + e3) + ((r1 + r2) + r3) := by
      intro e1 r1 e2 r2 e3 r3
      rw [owm_add_assoc e1 r1 (e2 + r2), ← owm_add_assoc r1 e2 r2, owm_add_comm r1 e2,
          owm_add_assoc e2 r1 r2, ← owm_add_assoc e1 e2 (r1 + r2),
          owm_add_assoc (e1 + e2) (r1 + r2) (e3 + r3),
          ← owm_add_assoc (r1 + r2) e3 r3, owm_add_comm (r1 + r2) e3,
          owm_add_assoc e3 (r1 + r2) r3, ← owm_add_assoc (e1 + e2) e3 ((r1 + r2) + r3)]
    rw [regroup, regroup]
    rw [← nsmulW_add, ← nsmulW_add, ← nsmulW_add, ← nsmulW_add]
    have hcontr := runTransducer_contraction m xu xv
    unfold outputDist inputDist at hcontr
    have hw0 : (0 : W) ≤ w := hw (u, v, w) (.head rest)
    have hedge := nsmulW_mono_left hcontr hw0
    exact owm_add_le_add hedge (ih (fun e' he' => hw e' (.tail _ he')))

/-! ### Disjoint Multi-Vertex Boundary Region Colorings & Single-Terminal Embeddings -/

/-- Well-formed disjoint multi-vertex boundary region coloring `bdyRegion : Fin V → Option (Fin P)`:
    every boundary party `p : Fin P` (including purifier) owns at least one boundary vertex in `Fin V`
    (disjointness across distinct parties is automatic because `bdyRegion` is single-valued). -/
def ValidBdyRegion {V P : Nat} (bdyRegion : Fin V → Option (Fin P)) : Prop :=
  ∀ p : Fin P, ∃ v : Fin V, bdyRegion v = some p

/-- A cut `cut : Fin V → Bool` is homologous to party subset `X : Fin P → Bool` under multi-vertex
    boundary region coloring `bdyRegion` iff `cut` agrees with `X p` on every vertex colored `some p`. -/
def IsHomologousRegion {V P : Nat}
    (bdyRegion : Fin V → Option (Fin P)) (cut : Fin V → Bool) (X : Fin P → Bool) : Prop :=
  ∀ (v : Fin V) (p : Fin P), bdyRegion v = some p → cut v = X p

/-- Single-terminal boundary homology for `bdy : Fin P → Fin V`. -/
def IsHomologousTerminal {V P : Nat}
    (bdy : Fin P → Fin V) (cut : Fin V → Bool) (X : Fin P → Bool) : Prop :=
  ∀ p : Fin P, cut (bdy p) = X p

/-- Constructive finite search over `Fin n` returning the first `i : Fin n` satisfying `pred i = true`. -/
def findFinOpt : (n : Nat) → (Fin n → Bool) → Option (Fin n)
  | 0, _ => none
  | n + 1, pred =>
    match findFinOpt n (fun i => pred i.castSucc) with
    | some i => some i.castSucc
    | none => if pred (Fin.last n) then some (Fin.last n) else none

/-- Canonical lift of a single-terminal boundary assignment `bdy : Fin P → Fin V` to a
    multi-vertex boundary region coloring `Fin V → Option (Fin P)`. -/
def terminalToRegion {V P : Nat} (bdy : Fin P → Fin V) (v : Fin V) : Option (Fin P) :=
  findFinOpt P (fun p => bdy p == v)

theorem terminalToRegion_eq_some_iff {V P : Nat} {bdy : Fin P → Fin V}
    (hbdy : Function.Injective bdy) (v : Fin V) (p : Fin P) :
    terminalToRegion bdy v = some p ↔ bdy p = v := by
  have hsome : ∀ {n : Nat} (pred : Fin n → Bool) {i : Fin n},
      findFinOpt n pred = some i → pred i = true := by
    intro n; induction n with
    | zero => intro pred i _; exact Fin.elim0 i
    | succ n ih =>
      intro pred i h; simp only [findFinOpt] at h
      cases hm : findFinOpt n (fun j => pred j.castSucc) with
      | some j => rw [hm] at h; injection h with hi; subst hi; exact ih _ hm
      | none =>
        rw [hm] at h; dsimp only at h
        by_cases hl : pred (Fin.last n) = true
        · rw [hl] at h; simp only [↓reduceIte] at h; injection h with hi; subst hi; exact hl
        · rw [Bool.eq_false_iff.mpr hl] at h; simp at h
  have hnone : ∀ {n : Nat} (pred : Fin n → Bool),
      findFinOpt n pred = none → ∀ i : Fin n, pred i = false := by
    intro n; induction n with
    | zero => intro pred _ i; exact Fin.elim0 i
    | succ n ih =>
      intro pred h i; simp only [findFinOpt] at h
      cases hm : findFinOpt n (fun j => pred j.castSucc) with
      | some j => rw [hm] at h; simp at h
      | none =>
        rw [hm] at h; dsimp only at h
        refine Fin.lastCases ?_ ?_ i
        · cases hl : pred (Fin.last n)
          · rfl
          · rw [hl] at h; simp at h
        · intro j; exact ih _ hm j
  unfold terminalToRegion
  constructor
  · intro h; exact eq_of_beq (hsome (fun q => bdy q == v) h)
  · intro h
    cases hf : findFinOpt P (fun q => bdy q == v) with
    | some q =>
      have hq : bdy q = v := eq_of_beq (hsome (fun r => bdy r == v) hf)
      have hpq : q = p := hbdy (hq.trans h.symm)
      subst hpq; rfl
    | none =>
      have hn := hnone (fun q => bdy q == v) hf p
      rw [beq_iff_eq.mpr h] at hn; cases hn

/-! ## Section 2: Finite cut enumeration, `minCutEntropy`, and contraction soundness -/

/-- Decode a bitmask `mask : Fin (2 ^ V)` into a vertex cut `Fin V → Bool` (inverse to `encodeBits V`). -/
def decodeCut (V : Nat) (mask : Fin (2 ^ V)) (v : Fin V) : Bool :=
  bitAt V mask.val v

/-- Boolean conjunction over `Fin n`. -/
def allFin : (n : Nat) → (Fin n → Bool) → Bool
  | 0, _ => true
  | n + 1, f => allFin n (fun i => f i.castSucc) && f (Fin.last n)


theorem allFin_eq_true_iff {n : Nat} {f : Fin n → Bool} :
    allFin n f = true ↔ ∀ i : Fin n, f i = true := by
  induction n with
  | zero =>
    simp only [allFin, true_iff]
    intro i; exact Fin.elim0 i
  | succ n ih =>
    simp only [allFin, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨hinit, hlast⟩ i
      refine Fin.lastCases hlast hinit i
    · intro hall
      exact ⟨fun i => hall i.castSucc, hall (Fin.last n)⟩

/-- Decidable boolean check for `IsHomologousRegion bdyRegion cut X`. -/
def isHomologousRegionBool {V P : Nat}
    (bdyRegion : Fin V → Option (Fin P)) (cut : Fin V → Bool) (X : Fin P → Bool) : Bool :=
  allFin V (fun v =>
    match bdyRegion v with
    | some p => cut v == X p
    | none   => true)

/-- Canonical cut homologous to `X` under `bdyRegion` (assigning `false` to bulk vertices). -/
def canonicalRegionCut {V P : Nat}
    (bdyRegion : Fin V → Option (Fin P)) (X : Fin P → Bool) (v : Fin V) : Bool :=
  match bdyRegion v with
  | some p => X p
  | none   => false

/-- Constructive scan over the first `m` cut bitmasks `0 .. m - 1` (`m ≤ 2 ^ V`), keeping a
    homologous cut of minimum `cutWeightW` in `W`. -/
def minHomologousScan {W : Type u} [inst : OrderedWeightMonoid W] {V P : Nat}
    (edges : List (Fin V × Fin V × W))
    (bdyRegion : Fin V → Option (Fin P))
    (X : Fin P → Bool) :
    Nat → (Fin V → Bool) → (Fin V → Bool)
  | 0, best => best
  | m + 1, best =>
    let prev := minHomologousScan edges bdyRegion X m best
    if hm : m < 2 ^ V then
      let cand := decodeCut V ⟨m, hm⟩
      if isHomologousRegionBool bdyRegion cand X then
        if @decide (cutWeightW edges cand ≤ cutWeightW edges prev) (inst.decLe _ _) then
          cand
        else
          prev
      else
        prev
    else
      prev

/-- Constructive minimum-weight homologous cut achieving `S_G(X)` over all `2 ^ V` cuts `Fin V → Bool`. -/
def optimalHomologousCut {W : Type u} [OrderedWeightMonoid W] {V P : Nat}
    (edges : List (Fin V × Fin V × W))
    (bdyRegion : Fin V → Option (Fin P))
    (X : Fin P → Bool) : Fin V → Bool :=
  minHomologousScan edges bdyRegion X (2 ^ V) (canonicalRegionCut bdyRegion X)

/-- Min-cut entropy `S_G(X) = min_{C ~ X} cutWeightW(C)` over all `2^V` cuts homologous to `X`. -/
def minCutEntropy {W : Type u} [OrderedWeightMonoid W] {V P : Nat}
    (edges : List (Fin V × Fin V × W))
    (bdyRegion : Fin V → Option (Fin P))
    (X : Fin P → Bool) : W :=
  cutWeightW edges (optimalHomologousCut edges bdyRegion X)

/-- Single-terminal specialization of `minCutEntropy` for `bdy : Fin P → Fin V`. -/
def minCutEntropyTerminal {W : Type u} [OrderedWeightMonoid W] {V P : Nat}
    (edges : List (Fin V × Fin V × W))
    (bdy : Fin P → Fin V)
    (X : Fin P → Bool) : W :=
  minCutEntropy edges (terminalToRegion bdy) X

theorem optimalHomologousCut_homologous {W : Type u} [OrderedWeightMonoid W] {V P : Nat}
    (edges : List (Fin V × Fin V × W))
    (bdyRegion : Fin V → Option (Fin P))
    (X : Fin P → Bool) :
    IsHomologousRegion bdyRegion (optimalHomologousCut edges bdyRegion X) X := by
  have isHomologousRegionBool_eq_true_iff {V P : Nat}
      (bdyRegion : Fin V → Option (Fin P)) (cut : Fin V → Bool) (X : Fin P → Bool) :
      isHomologousRegionBool bdyRegion cut X = true ↔ IsHomologousRegion bdyRegion cut X := by
    have allFin_eq_true_iff {n : Nat} {f : Fin n → Bool} :
        allFin n f = true ↔ ∀ i : Fin n, f i = true := by
      induction n with
      | zero =>
        simp only [allFin, true_iff]
        intro i; exact Fin.elim0 i
      | succ n ih =>
        simp only [allFin, Bool.and_eq_true, ih]
        constructor
        · rintro ⟨hinit, hlast⟩ i
          refine Fin.lastCases hlast hinit i
        · intro hall
          exact ⟨fun i => hall i.castSucc, hall (Fin.last n)⟩
    unfold isHomologousRegionBool IsHomologousRegion
    rw [allFin_eq_true_iff]
    constructor
    · intro h v p hv
      have hv' := h v
      rw [hv] at hv'
      exact eq_of_beq hv'
    · intro h v
      cases hv : bdyRegion v with
      | none => rfl
      | some p => exact beq_iff_eq.mpr (h v p hv)
  have hcan : IsHomologousRegion bdyRegion (canonicalRegionCut bdyRegion X) X := by
    intro v p hv; unfold canonicalRegionCut; rw [hv]
  have hscan : ∀ m : Nat, IsHomologousRegion bdyRegion
      (minHomologousScan edges bdyRegion X m (canonicalRegionCut bdyRegion X)) X := by
    intro m; induction m with
    | zero => exact hcan
    | succ m ih =>
      simp only [minHomologousScan]
      by_cases hm : m < 2 ^ V
      · simp only [hm, ↓reduceDIte]
        by_cases hhom : isHomologousRegionBool bdyRegion (decodeCut V ⟨m, hm⟩) X = true
        · simp only [hhom, ↓reduceIte]
          split
          · exact (isHomologousRegionBool_eq_true_iff bdyRegion _ X).mp hhom
          · exact ih
        · simp only [Bool.eq_false_iff.mpr hhom]; exact ih
      · simp only [hm, ↓reduceDIte]; exact ih
  exact hscan (2 ^ V)

/-- `minCutEntropy edges bdyRegion X` is at most the weight of any homologous cut. -/
theorem minCutEntropy_le_of_homologous {W : Type u} [inst : OrderedWeightMonoid W] {V P : Nat}
    (edges : List (Fin V × Fin V × W))
    (bdyRegion : Fin V → Option (Fin P))
    (X : Fin P → Bool)
    (cut : Fin V → Bool)
    (hhom : IsHomologousRegion bdyRegion cut X) :
    minCutEntropy edges bdyRegion X ≤ cutWeightW edges cut := by
  have isHomologousRegionBool_eq_true_iff {V P : Nat}
      (bdyRegion : Fin V → Option (Fin P)) (cut : Fin V → Bool) (X : Fin P → Bool) :
      isHomologousRegionBool bdyRegion cut X = true ↔ IsHomologousRegion bdyRegion cut X := by
    have allFin_eq_true_iff {n : Nat} {f : Fin n → Bool} :
        allFin n f = true ↔ ∀ i : Fin n, f i = true := by
      induction n with
      | zero =>
        simp only [allFin, true_iff]
        intro i; exact Fin.elim0 i
      | succ n ih =>
        simp only [allFin, Bool.and_eq_true, ih]
        constructor
        · rintro ⟨hinit, hlast⟩ i
          refine Fin.lastCases hlast hinit i
        · intro hall
          exact ⟨fun i => hall i.castSucc, hall (Fin.last n)⟩
    unfold isHomologousRegionBool IsHomologousRegion
    rw [allFin_eq_true_iff]
    constructor
    · intro h v p hv
      have hv' := h v
      rw [hv] at hv'
      exact eq_of_beq hv'
    · intro h v
      cases hv : bdyRegion v with
      | none => rfl
      | some p => exact beq_iff_eq.mpr (h v p hv)
  let best := canonicalRegionCut bdyRegion X
  have hstep : ∀ m : Nat,
      cutWeightW edges (minHomologousScan edges bdyRegion X (m + 1) best) ≤
        cutWeightW edges (minHomologousScan edges bdyRegion X m best) := by
    intro m; simp only [minHomologousScan]
    by_cases hm : m < 2 ^ V
    · simp only [hm, ↓reduceDIte]
      by_cases hh : isHomologousRegionBool bdyRegion (decodeCut V ⟨m, hm⟩) X = true
      · simp only [hh, ↓reduceIte]
        letI : Decidable (cutWeightW edges (decodeCut V ⟨m, hm⟩) ≤
            cutWeightW edges (minHomologousScan edges bdyRegion X m best)) := inst.decLe _ _
        by_cases hle : cutWeightW edges (decodeCut V ⟨m, hm⟩) ≤
            cutWeightW edges (minHomologousScan edges bdyRegion X m best)
        · simp only [decide_eq_true hle, ↓reduceIte]; exact hle
        · simp only [decide_eq_false hle]; exact owm_le_refl _
      · simp only [Bool.eq_false_iff.mpr hh]; exact owm_le_refl _
    · simp only [hm, ↓reduceDIte]; exact owm_le_refl _
  have hmask : ∀ (m j : Nat) (hj : j < 2 ^ V), j < m →
      IsHomologousRegion bdyRegion (decodeCut V ⟨j, hj⟩) X →
      cutWeightW edges (minHomologousScan edges bdyRegion X m best) ≤
        cutWeightW edges (decodeCut V ⟨j, hj⟩) := by
    intro m; induction m with
    | zero => intro j _ hlt; omega
    | succ m ih =>
      intro j hj hlt hh
      by_cases hjm : j < m
      · exact owm_le_trans (hstep m) (ih j hj hjm hh)
      · have heq : j = m := by omega
        subst heq
        simp only [minHomologousScan, hj, ↓reduceDIte]
        rw [(isHomologousRegionBool_eq_true_iff bdyRegion _ X).mpr hh]
        simp only [↓reduceIte]
        letI : Decidable (cutWeightW edges (decodeCut V ⟨j, hj⟩) ≤
            cutWeightW edges (minHomologousScan edges bdyRegion X j best)) := inst.decLe _ _
        by_cases hle : cutWeightW edges (decodeCut V ⟨j, hj⟩) ≤
            cutWeightW edges (minHomologousScan edges bdyRegion X j best)
        · simp only [decide_eq_true hle, ↓reduceIte]; exact owm_le_refl _
        · simp only [decide_eq_false hle]
          rcases owm_le_total (cutWeightW edges (decodeCut V ⟨j, hj⟩))
              (cutWeightW edges (minHomologousScan edges bdyRegion X j best)) with h1 | h2
          · exact absurd h1 hle
          · exact h2
  unfold minCutEntropy optimalHomologousCut
  let mask := encodeBits V cut
  have hdec : decodeCut V ⟨mask.val, mask.isLt⟩ = cut := by
    funext v; exact bitAt_encodeBits V cut v
  have hhom' : IsHomologousRegion bdyRegion (decodeCut V ⟨mask.val, mask.isLt⟩) X := by rwa [hdec]
  have hle := hmask (2 ^ V) mask.val mask.isLt mask.isLt hhom'
  rwa [hdec] at hle

/-- `optimalHomologousCut` is homologous to `X` and achieves `minCutEntropy`. -/
theorem minCutEntropy_exists_minimizer {W : Type u} [OrderedWeightMonoid W] {V P : Nat}
    (edges : List (Fin V × Fin V × W))
    (bdyRegion : Fin V → Option (Fin P))
    (X : Fin P → Bool) :
    ∃ C : Fin V → Bool,
      IsHomologousRegion bdyRegion C X ∧
      cutWeightW edges C = minCutEntropy edges bdyRegion X ∧
      ∀ C' : Fin V → Bool, IsHomologousRegion bdyRegion C' X →
        cutWeightW edges C ≤ cutWeightW edges C' :=
  ⟨optimalHomologousCut edges bdyRegion X,
   optimalHomologousCut_homologous edges bdyRegion X,
   rfl,
   fun C' hC' => minCutEntropy_le_of_homologous edges bdyRegion X C' hC'⟩

/-- Minimizer existence and optimality for `minCutEntropyTerminal` when `bdy` is injective. -/
theorem minCutEntropyTerminal_exists_minimizer {W : Type u} [OrderedWeightMonoid W] {V P : Nat}
    (edges : List (Fin V × Fin V × W))
    {bdy : Fin P → Fin V}
    (hbdy : Function.Injective bdy)
    (X : Fin P → Bool) :
    ∃ C : Fin V → Bool,
      IsHomologousTerminal bdy C X ∧
      cutWeightW edges C = minCutEntropyTerminal edges bdy X ∧
      ∀ C' : Fin V → Bool, IsHomologousTerminal bdy C' X →
        cutWeightW edges C ≤ cutWeightW edges C' := by
  have isHomologousRegion_terminalToRegion_iff {V P : Nat} {bdy : Fin P → Fin V}
      (hbdy : Function.Injective bdy) (cut : Fin V → Bool) (X : Fin P → Bool) :
      IsHomologousRegion (terminalToRegion bdy) cut X ↔ IsHomologousTerminal bdy cut X := by
    constructor
    · intro h p
      exact h (bdy p) p ((terminalToRegion_eq_some_iff hbdy (bdy p) p).mpr rfl)
    · intro h v p hv
      have hbp : bdy p = v := (terminalToRegion_eq_some_iff hbdy v p).mp hv
      rw [← hbp]
      exact h p
  refine ⟨optimalHomologousCut edges (terminalToRegion bdy) X, ?_, rfl, ?_⟩
  · exact (isHomologousRegion_terminalToRegion_iff hbdy _ X).mp
      (optimalHomologousCut_homologous edges (terminalToRegion bdy) X)
  · intro C' hC'
    exact minCutEntropy_le_of_homologous edges (terminalToRegion bdy) X C'
      ((isHomologousRegion_terminalToRegion_iff hbdy C' X).mpr hC')

/-- Empty boundary subset has zero min-cut entropy on any non-negatively weighted graph. -/
theorem minCutEntropy_empty_eq_zero {W : Type u} [OrderedWeightMonoid W] {V P : Nat}
    (edges : List (Fin V × Fin V × W))
    (hw : ∀ e ∈ edges, (0 : W) ≤ e.2.2)
    (bdyRegion : Fin V → Option (Fin P)) :
    minCutEntropy edges bdyRegion (fun _ => false) = 0 := by
  have hfalse : ∀ es : List (Fin V × Fin V × W), cutWeightW es (fun _ => false) = 0 := by
    intro es; induction es with
    | nil => rfl
    | cons e rest ih =>
      rcases e with ⟨u, v, w⟩
      change (if false != false then w else 0) + cutWeightW rest (fun _ => false) = 0
      rw [ih]; exact owm_zero_add 0
  have hnn : ∀ (es : List (Fin V × Fin V × W)),
      (∀ e ∈ es, (0 : W) ≤ e.2.2) → ∀ cut : Fin V → Bool, (0 : W) ≤ cutWeightW es cut := by
    intro es; induction es with
    | nil => intro _ _; exact owm_le_refl 0
    | cons e rest ih =>
      intro hwe cut; rcases e with ⟨u, v, w⟩
      have hw0 : (0 : W) ≤ w := hwe (u, v, w) (.head rest)
      have hhead : (0 : W) ≤ (if cut u != cut v then w else 0) := by
        cases (cut u != cut v)
        · exact owm_le_refl 0
        · exact hw0
      have hrest : (0 : W) ≤ cutWeightW rest cut := ih (fun e' he' => hwe e' (.tail _ he')) cut
      have hsum := owm_add_le_add hhead hrest
      rwa [owm_zero_add] at hsum
  have h1 : minCutEntropy edges bdyRegion (fun _ => false) ≤ 0 := by
    have hle := minCutEntropy_le_of_homologous edges bdyRegion (fun _ => false) (fun _ => false)
      (fun _ _ _ => rfl)
    rwa [hfalse edges] at hle
  exact owm_le_antisymm h1 (hnn edges hw _)

/-- Pure-state purification symmetry: `S_G(X^c) = S_G(X)` for all party subsets `X : Fin P → Bool`. -/
theorem minCutEntropy_compl_eq {W : Type u} [OrderedWeightMonoid W] {V P : Nat}
    (edges : List (Fin V × Fin V × W))
    (bdyRegion : Fin V → Option (Fin P))
    (X : Fin P → Bool) :
    minCutEntropy edges bdyRegion (fun p => !(X p)) = minCutEntropy edges bdyRegion X := by
  have hcompl : ∀ (es : List (Fin V × Fin V × W)) (cut : Fin V → Bool),
      cutWeightW es (fun v => !(cut v)) = cutWeightW es cut := by
    intro es cut; induction es with
    | nil => rfl
    | cons e rest ih =>
      rcases e with ⟨u, v, w⟩
      have hb : ((!cut u) != (!cut v)) = (cut u != cut v) := by
        cases cut u <;> cases cut v <;> rfl
      change (if (!cut u) != (!cut v) then w else 0) + cutWeightW rest (fun v => !(cut v)) =
             (if cut u != cut v then w else 0) + cutWeightW rest cut
      rw [hb, ih]
  apply owm_le_antisymm
  · let C := optimalHomologousCut edges bdyRegion X
    have hC : IsHomologousRegion bdyRegion (fun v => !(C v)) (fun p => !(X p)) := by
      intro v p hv; dsimp only [C]
      rw [optimalHomologousCut_homologous edges bdyRegion X v p hv]
    have hle := minCutEntropy_le_of_homologous edges bdyRegion (fun p => !(X p)) (fun v => !(C v)) hC
    rwa [hcompl] at hle
  · let C' := optimalHomologousCut edges bdyRegion (fun p => !(X p))
    have hC' : IsHomologousRegion bdyRegion (fun v => !(C' v)) X := by
      intro v p hv; dsimp only [C']
      rw [optimalHomologousCut_homologous edges bdyRegion (fun p => !(X p)) v p hv, Bool.not_not]
    have hle := minCutEntropy_le_of_homologous edges bdyRegion X (fun v => !(C' v)) hC'
    rwa [hcompl] at hle

/-! ### General Polymorphic Contraction-to-`minCutEntropy` Soundness Theorem -/

/-- A weighted Hamming contraction satisfying the party boundary conditions yields a valid inequality
    for `minCutEntropy` on every graph with non-negative weights in an `OrderedWeightMonoid W`. -/
theorem weighted_contraction_implies_minCutEntropy_inequality
    {W : Type u} [OrderedWeightMonoid W] {V P M R : Nat}
    (alpha : Fin M → Nat)
    (f : Fin (2 ^ M) → Fin (2 ^ R))
    (hcontr : ∀ x y : Fin (2 ^ M),
      hammingDistNat R (f x).val (f y).val ≤ weightedHammingDistNat M alpha x.val y.val)
    (occL : Fin P → Fin (2 ^ M))
    (occR : Fin P → Fin (2 ^ R))
    (hbdy_map : ∀ p : Fin P, f (occL p) = occR p)
    (edges : List (Fin V × Fin V × W))
    (hw : ∀ e ∈ edges, (0 : W) ≤ e.2.2)
    (bdyRegion : Fin V → Option (Fin P)) :
    sumFinW R (fun r => minCutEntropy edges bdyRegion (fun p => bitAt R (occR p).val r)) ≤
      sumFinW M (fun l => nsmulW (alpha l)
        (minCutEntropy edges bdyRegion (fun p => bitAt M (occL p).val l))) := by
  let lhsOpt : Fin M → Fin V → Bool :=
    fun l => optimalHomologousCut edges bdyRegion (fun p => bitAt M (occL p).val l)
  have hR_le : sumFinW R (fun r => minCutEntropy edges bdyRegion (fun p => bitAt R (occR p).val r)) ≤
      sumFinW R (fun r => cutWeightW edges (inducedRhsCut f lhsOpt r)) := by
    apply sumFinW_le
    intro r
    apply minCutEntropy_le_of_homologous
    intro v p hv
    unfold inducedRhsCut
    have henc : encodeBits M (fun l => lhsOpt l v) = occL p := by
      apply fin_eq_of_bitAt_eq
      intro l
      rw [bitAt_encodeBits]
      exact optimalHomologousCut_homologous edges bdyRegion (fun q => bitAt M (occL q).val l) v p hv
    rw [henc, hbdy_map p]
  have hCut_le := weighted_contraction_implies_cut_inequality_W alpha f hcontr edges hw lhsOpt
  exact owm_le_trans hR_le hCut_le

/-! ### Transducer Wire Subsets & All-`k` Polymorphic Wire Inequality on `minCutEntropy` -/

def wireInitL (k : Nat) (i : Fin 3) : Fin (6 + k + 1) → Bool :=
  fun p => bitAt 3 (familyOccL k p).initBits.val i

def wireStepL (k : Nat) (t : Fin (familySteps k)) (j : Fin 2) : Fin (6 + k + 1) → Bool :=
  fun p => bitAt 2 ((familyOccL k p).stepBits t).val j

def wireCapL (k : Nat) (c : Fin 9) : Fin (6 + k + 1) → Bool :=
  fun p => bitAt 9 (familyOccL k p).capBits.val c

def wireInitR (k : Nat) : Fin (6 + k + 1) → Bool :=
  fun p => (familyOccR k p).initBit

def wireStepR (k : Nat) (t : Fin (familySteps k)) (j : Fin 2) : Fin (6 + k + 1) → Bool :=
  fun p => bitAt 2 ((familyOccR k p).stepBits t).val j

def wireCapR (k : Nat) (r : Fin 20) : Fin (6 + k + 1) → Bool :=
  fun p => bitAt 20 (familyOccR k p).capBits.val r

/-- Raw transducer LHS wire evaluation on an arbitrary party-subset function `S`. -/
def rawTransducerLHS {W : Type u} [Zero W] [Add W] (k : Nat)
    (S : (Fin (6 + k + 1) → Bool) → W) : W :=
  (sumFinW 3 (fun i => S (wireInitL k i)) +
   sumFinW (familySteps k) (fun t => sumFinW 2 (fun j => S (wireStepL k t j)))) +
  sumFinW 9 (fun c => nsmulW (capAlpha c) (S (wireCapL k c)))

/-- Raw transducer RHS wire evaluation on an arbitrary party-subset function `S`. -/
def rawTransducerRHS {W : Type u} [Zero W] [Add W] (k : Nat)
    (S : (Fin (6 + k + 1) → Bool) → W) : W :=
  (S (wireInitR k) +
   sumFinW (familySteps k) (fun t => sumFinW 2 (fun j => S (wireStepR k t j)))) +
  sumFinW 20 (fun r => S (wireCapR k r))

/-- Raw `K_{2,3}` transducer inequality for `minCutEntropy` on non-negatively weighted graphs. -/
theorem transducer_minCutEntropy_inequality {W : Type u} [OrderedWeightMonoid W]
    (k : Nat) {V : Nat}
    (edges : List (Fin V × Fin V × W))
    (hw : ∀ e ∈ edges, (0 : W) ≤ e.2.2)
    (bdyRegion : Fin V → Option (Fin (6 + k + 1))) :
    rawTransducerRHS k (minCutEntropy edges bdyRegion) ≤
      rawTransducerLHS k (minCutEntropy edges bdyRegion) := by
  let initOpt : Fin 3 → Fin V → Bool :=
    fun i => optimalHomologousCut edges bdyRegion (wireInitL k i)
  let stepOpt : Fin (familySteps k) → Fin 2 → Fin V → Bool :=
    fun t j => optimalHomologousCut edges bdyRegion (wireStepL k t j)
  let capOpt : Fin 9 → Fin V → Bool :=
    fun c => optimalHomologousCut edges bdyRegion (wireCapL k c)
  have hEncRegion : ∀ (v : Fin V) (p : Fin (6 + k + 1)),
      bdyRegion v = some p →
      runTransducer (familySteps k) (encodeVertexInput initOpt stepOpt capOpt v) = familyOccR k p := by
    intro v p hv
    have henc : encodeVertexInput initOpt stepOpt capOpt v = familyOccL k p := by
      unfold encodeVertexInput
      cases hL : familyOccL k p with
      | mk ib sb cb =>
        congr 1
        · apply fin_eq_of_bitAt_eq; intro i
          rw [bitAt_encodeBits]
          dsimp only [initOpt]
          rw [optimalHomologousCut_homologous edges bdyRegion (wireInitL k i) v p hv]
          simp [wireInitL, hL]
        · funext t; apply fin_eq_of_bitAt_eq; intro j
          rw [bitAt_encodeBits]
          dsimp only [stepOpt]
          rw [optimalHomologousCut_homologous edges bdyRegion (wireStepL k t j) v p hv]
          simp [wireStepL, hL]
        · apply fin_eq_of_bitAt_eq; intro c
          rw [bitAt_encodeBits]
          dsimp only [capOpt]
          rw [optimalHomologousCut_homologous edges bdyRegion (wireCapL k c) v p hv]
          simp [wireCapL, hL]
    rw [henc, family_boundary_conditions k p]
  have hInitR : minCutEntropy edges bdyRegion (wireInitR k) ≤
      cutWeightW edges (inducedInitCut initOpt stepOpt capOpt) := by
    apply minCutEntropy_le_of_homologous
    intro v p hv
    unfold inducedInitCut wireInitR
    rw [hEncRegion v p hv]
  have hStepR : sumFinW (familySteps k) (fun t => sumFinW 2 (fun j => minCutEntropy edges bdyRegion (wireStepR k t j))) ≤
      sumFinW (familySteps k) (fun t => sumFinW 2 (fun j => cutWeightW edges (inducedStepCut initOpt stepOpt capOpt t j))) := by
    apply sumFinW_le; intro t; apply sumFinW_le; intro j
    apply minCutEntropy_le_of_homologous
    intro v p hv
    unfold inducedStepCut wireStepR
    rw [hEncRegion v p hv]
  have hCapR : sumFinW 20 (fun r => minCutEntropy edges bdyRegion (wireCapR k r)) ≤
      sumFinW 20 (fun r => cutWeightW edges (inducedCapCut initOpt stepOpt capOpt r)) := by
    apply sumFinW_le; intro r
    apply minCutEntropy_le_of_homologous
    intro v p hv
    unfold inducedCapCut wireCapR
    rw [hEncRegion v p hv]
  have hR_le : rawTransducerRHS k (minCutEntropy edges bdyRegion) ≤
      (cutWeightW edges (inducedInitCut initOpt stepOpt capOpt) +
       sumFinW (familySteps k) (fun t => sumFinW 2 (fun j => cutWeightW edges (inducedStepCut initOpt stepOpt capOpt t j)))) +
      sumFinW 20 (fun r => cutWeightW edges (inducedCapCut initOpt stepOpt capOpt r)) :=
    owm_add_le_add (owm_add_le_add hInitR hStepR) hCapR
  have hCut_le := transducer_cut_inequality_W edges hw initOpt stepOpt capOpt
  exact owm_le_trans hR_le hCut_le

/-! ## Multiplicity merging in `OrderedWeightMonoid W` -/

/-- Evaluate a list of weighted terms `[(c_1, X_1), ..., (c_r, X_r)]` on `S : α → W`. -/
def evalWeightedTerms {W : Type u} [Zero W] [Add W] {α : Type}
    (S : α → W) : List (Nat × α) → W
  | [] => 0
  | (c, x) :: rest => nsmulW c (S x) + evalWeightedTerms S rest

/-- Total natural-number multiplicity of `x : α` in `terms : List (Nat × α)` under boolean equality `eqB`. -/
def coeffOf {α : Type} (eqB : α → α → Bool) (terms : List (Nat × α)) (x : α) : Nat :=
  match terms with
  | [] => 0
  | (c, y) :: rest => (if eqB y x then c else 0) + coeffOf eqB rest x

def removeKey {α : Type} (eqB : α → α → Bool) (x : α) : List (Nat × α) → List (Nat × α)
  | [] => []
  | (c, y) :: rest => if eqB y x then removeKey eqB x rest else (c, y) :: removeKey eqB x rest

section EvalWeightedTermsLemmas
variable {W : Type u} [OrderedWeightMonoid W] {α : Type}

theorem evalWeightedTerms_append (S : α → W) (L1 L2 : List (Nat × α)) :
    evalWeightedTerms S (L1 ++ L2) = evalWeightedTerms S L1 + evalWeightedTerms S L2 := by
  induction L1 with
  | nil => simp [evalWeightedTerms, owm_zero_add]
  | cons hd tl ih =>
    rcases hd with ⟨c, x⟩
    simp only [List.cons_append, evalWeightedTerms, ih, owm_add_assoc]

theorem coeffOf_append (eqB : α → α → Bool) (L1 L2 : List (Nat × α)) (x : α) :
    coeffOf eqB (L1 ++ L2) x = coeffOf eqB L1 x + coeffOf eqB L2 x := by
  induction L1 with
  | nil => simp [coeffOf]
  | cons hd tl ih =>
    rcases hd with ⟨c, y⟩
    simp only [List.cons_append, coeffOf, ih]
    omega

/-- Two weighted term lists with equal multiplicities for every key evaluate to the same element of `W`. -/
theorem evalWeightedTerms_eq_of_coeffOf_eq (eqB : α → α → Bool)
    (heqB : ∀ a b : α, eqB a b = true ↔ a = b)
    (S : α → W) :
    ∀ (L1 L2 : List (Nat × α)),
      (∀ z : α, coeffOf eqB L1 z = coeffOf eqB L2 z) →
      evalWeightedTerms S L1 = evalWeightedTerms S L2 := by
  have rem_len : ∀ (x : α) (L : List (Nat × α)), (removeKey eqB x L).length ≤ L.length := by
    intro x L; induction L with
    | nil => exact Nat.le_refl 0
    | cons hd tl ih => rcases hd with ⟨c, y⟩; simp only [removeKey]; split <;> simp <;> omega
  have coeff_rem : ∀ (x : α) (L : List (Nat × α)) (z : α),
      coeffOf eqB (removeKey eqB x L) z = if eqB x z then 0 else coeffOf eqB L z := by
    intro x L z; induction L with
    | nil => simp only [removeKey, coeffOf]; split <;> rfl
    | cons hd tl ih =>
      rcases hd with ⟨c, y⟩; simp only [removeKey, coeffOf]
      by_cases hyx : eqB y x = true
      · simp only [hyx, ↓reduceIte, ih]
        have hyx_eq : y = x := (heqB y x).mp hyx; subst hyx_eq
        by_cases hyz : eqB y z = true
        · simp [hyz]
        · simp [Bool.eq_false_iff.mpr hyz]
      · have hyxf : eqB y x = false := Bool.eq_false_iff.mpr hyx
        simp only [hyxf, Bool.false_eq_true, ↓reduceIte, coeffOf, ih]
        by_cases hxz : eqB x z = true
        · have hxz_eq : x = z := (heqB x z).mp hxz; subst hxz_eq; simp [hxz, hyxf]
        · simp [Bool.eq_false_iff.mpr hxz]
  have eval_ext : ∀ (L : List (Nat × α)) (x : α),
      evalWeightedTerms S L =
        nsmulW (coeffOf eqB L x) (S x) + evalWeightedTerms S (removeKey eqB x L) := by
    intro L x; induction L with
    | nil => simp [evalWeightedTerms, coeffOf, removeKey, nsmulW, owm_zero_add]
    | cons hd tl ih =>
      rcases hd with ⟨c, y⟩; simp only [evalWeightedTerms, coeffOf, removeKey]
      by_cases hyx : eqB y x = true
      · have hyx_eq : y = x := (heqB y x).mp hyx; subst hyx_eq
        simp only [hyx, ↓reduceIte, ih, nsmulW_add, owm_add_assoc]
      · have hyxf : eqB y x = false := Bool.eq_false_iff.mpr hyx
        simp only [hyxf, Bool.false_eq_true, ↓reduceIte, Nat.zero_add, evalWeightedTerms, ih]
        exact owm_add_left_comm (nsmulW c (S y)) (nsmulW (coeffOf eqB tl x) (S x)) _
  have eval_zero : ∀ (L : List (Nat × α)), (∀ z : α, coeffOf eqB L z = 0) → evalWeightedTerms S L = 0 := by
    intro L h0; induction L with
    | nil => rfl
    | cons hd tl ih =>
      rcases hd with ⟨c, y⟩
      have hy := h0 y
      have hyy : eqB y y = true := (heqB y y).mpr rfl
      simp only [coeffOf, hyy, ↓reduceIte] at hy
      have hc : c = 0 := by omega
      subst hc
      have htl : ∀ z : α, coeffOf eqB tl z = 0 := by
        intro z; have hz := h0 z; simp only [coeffOf] at hz; cases eqB y z <;> simpa using hz
      simp [evalWeightedTerms, nsmulW, owm_zero_add, ih htl]
  suffices hlen : ∀ (n : Nat) (L1 L2 : List (Nat × α)),
      L1.length ≤ n →
      (∀ z : α, coeffOf eqB L1 z = coeffOf eqB L2 z) →
      evalWeightedTerms S L1 = evalWeightedTerms S L2 by
    intro L1 L2 h; exact hlen L1.length L1 L2 (Nat.le_refl _) h
  intro n; induction n with
  | zero =>
    intro L1 L2 hlen hcoeff
    cases L1 with
    | nil =>
      symm; apply eval_zero L2
      intro z; simpa [coeffOf] using (hcoeff z).symm
    | cons _ _ => simp at hlen
  | succ n ih =>
    intro L1 L2 hlen hcoeff
    cases L1 with
    | nil =>
      symm; apply eval_zero L2
      intro z; simpa [coeffOf] using (hcoeff z).symm
    | cons hd tl =>
      rcases hd with ⟨c, x⟩
      rw [eval_ext ((c, x) :: tl) x, eval_ext L2 x, hcoeff x]
      congr 1
      have hxx : eqB x x = true := (heqB x x).mpr rfl
      have hrem1 : removeKey eqB x ((c, x) :: tl) = removeKey eqB x tl := by simp [removeKey, hxx]
      rw [hrem1]
      have hlen' : (removeKey eqB x tl).length ≤ n := by
        have := rem_len x tl; simp at hlen; omega
      apply ih (removeKey eqB x tl) (removeKey eqB x L2) hlen'
      intro z
      rw [← hrem1, coeff_rem, coeff_rem, hcoeff z]

end EvalWeightedTermsLemmas

/-! ## Section 3: Closed-form region lists for `F_{6+k}` -/

/-- Decidable boolean equality on `(P)`-party subsets `Fin P → Bool`. -/
def subsetEqBool {P : Nat} (X Y : Fin P → Bool) : Bool :=
  allFin P (fun p => X p == Y p)


theorem subsetEqBool_eq_true_iff {P : Nat} (X Y : Fin P → Bool) :
    subsetEqBool X Y = true ↔ X = Y := by
  unfold subsetEqBool
  rw [allFin_eq_true_iff]
  constructor
  · intro h; funext p; exact eq_of_beq (h p)
  · intro h p; subst h; exact beq_self_eq_true (X p)

/-- Ladder party counts `aCount k = ⌊(k + 1) / 2⌋` (`= familySteps k`) and `bCount k = ⌊k / 2⌋`. -/
def aCount (k : Nat) : Nat := (k + 1) / 2
def bCount (k : Nat) : Nat := k / 2

theorem aCount_eq_familySteps (k : Nat) : aCount k = familySteps k := rfl

/-- Closed-form membership predicates on `Fin (6 + k + 1)` (purifier `6 + k` is always `false`). -/
def inAAll (k : Nat) (p : Fin (6 + k + 1)) : Bool :=
  p.val == 1 || (decide (6 ≤ p.val) && decide (p.val < 6 + k) && decide ((p.val - 6) % 2 = 0))

def inBAll (k : Nat) (p : Fin (6 + k + 1)) : Bool :=
  p.val == 2 || (decide (6 ≤ p.val) && decide (p.val < 6 + k) && decide ((p.val - 6) % 2 = 1))

def inZRem (k t : Nat) (p : Fin (6 + k + 1)) : Bool :=
  p.val == 3 || p.val == 4 ||
  (decide (6 ≤ p.val) && decide (p.val < 6 + k) && decide ((p.val - 6) % 2 = 0) &&
   decide (t ≤ (p.val - 6) / 2))

def inBPre (k t : Nat) (p : Fin (6 + k + 1)) : Bool :=
  p.val == 2 ||
  (decide (6 ≤ p.val) && decide (p.val < 6 + k) && decide ((p.val - 6) % 2 = 1) &&
   decide ((p.val - 7) / 2 < t))

/-! ### Explicit Closed-Form Subsets of `F_{6+k}` (`Fin (6 + k + 1) → Bool`) -/

def sub_134B (k : Nat) (p : Fin (6 + k + 1)) : Bool := p.val == 0 || p.val == 3 || inBAll k p
def sub_136B (k : Nat) (p : Fin (6 + k + 1)) : Bool := p.val == 0 || p.val == 5 || inBAll k p
def sub_145  (k : Nat) (p : Fin (6 + k + 1)) : Bool := p.val == 0 || p.val == 3 || p.val == 4
def sub_146  (k : Nat) (p : Fin (6 + k + 1)) : Bool := p.val == 0 || p.val == 3 || p.val == 5
def sub_246A (k : Nat) (p : Fin (6 + k + 1)) : Bool := p.val == 3 || p.val == 5 || inAAll k p
def sub_345B (k : Nat) (p : Fin (6 + k + 1)) : Bool := p.val == 3 || p.val == 4 || inBAll k p
def sub_346B (k : Nat) (p : Fin (6 + k + 1)) : Bool := p.val == 3 || p.val == 5 || inBAll k p
def sub_356B (k : Nat) (p : Fin (6 + k + 1)) : Bool := p.val == 4 || p.val == 5 || inBAll k p
def sub_1256A (k : Nat) (p : Fin (6 + k + 1)) : Bool := p.val == 0 || p.val == 4 || p.val == 5 || inAAll k p
def sub_245A (k : Nat) (p : Fin (6 + k + 1)) : Bool := p.val == 3 || p.val == 4 || inAAll k p
def sub_Z0C  (k : Nat) (p : Fin (6 + k + 1)) : Bool := inZRem k 0 p || p.val == 5
def sub_ZB_diag (k s : Nat) (p : Fin (6 + k + 1)) : Bool := inZRem k s p || inBPre k s p
def sub_ZBC_stepL (k t : Nat) (p : Fin (6 + k + 1)) : Bool := inZRem k (t + 1) p || inBPre k t p || p.val == 5

def sub_2A   (k : Nat) (p : Fin (6 + k + 1)) : Bool := inAAll k p
def sub_14   (k : Nat) (p : Fin (6 + k + 1)) : Bool := p.val == 0 || p.val == 3
def sub_15   (k : Nat) (p : Fin (6 + k + 1)) : Bool := p.val == 0 || p.val == 4
def sub_16   (k : Nat) (p : Fin (6 + k + 1)) : Bool := p.val == 0 || p.val == 5
def sub_34B  (k : Nat) (p : Fin (6 + k + 1)) : Bool := p.val == 3 || inBAll k p
def sub_35B  (k : Nat) (p : Fin (6 + k + 1)) : Bool := p.val == 4 || inBAll k p
def sub_36B  (k : Nat) (p : Fin (6 + k + 1)) : Bool := p.val == 5 || inBAll k p
def sub_45   (k : Nat) (p : Fin (6 + k + 1)) : Bool := p.val == 3 || p.val == 4
def sub_Z0   (k : Nat) (p : Fin (6 + k + 1)) : Bool := inZRem k 0 p
def sub_46   (k : Nat) (p : Fin (6 + k + 1)) : Bool := p.val == 3 || p.val == 5
def sub_256A (k : Nat) (p : Fin (6 + k + 1)) : Bool := p.val == 4 || p.val == 5 || inAAll k p
def sub_1345B (k : Nat) (p : Fin (6 + k + 1)) : Bool := p.val == 0 || p.val == 3 || p.val == 4 || inBAll k p
def sub_1346B (k : Nat) (p : Fin (6 + k + 1)) : Bool := p.val == 0 || p.val == 3 || p.val == 5 || inBAll k p
def sub_3456B (k : Nat) (p : Fin (6 + k + 1)) : Bool := p.val == 3 || p.val == 4 || p.val == 5 || inBAll k p
def sub_12456A (k : Nat) (p : Fin (6 + k + 1)) : Bool := p.val == 0 || p.val == 3 || p.val == 4 || p.val == 5 || inAAll k p
def sub_ZB_stepR (k t : Nat) (p : Fin (6 + k + 1)) : Bool := inZRem k (t + 1) p || inBPre k t p
def sub_ZBC_stepR (k t : Nat) (p : Fin (6 + k + 1)) : Bool := inZRem k t p || inBPre k t p || p.val == 5

/-! ### Finite Indexed List Builders `listOfFin` and `listOfNat` -/

def listOfFin {α : Type} : (n : Nat) → (Fin n → α) → List α
  | 0, _ => []
  | n + 1, f => listOfFin n (fun i => f i.castSucc) ++ [f (Fin.last n)]

def listOfNat {α : Type} (n : Nat) (f : Nat → α) : List α :=
  listOfFin n (fun i => f i.val)

theorem listOfNat_zero {α : Type} (f : Nat → α) : listOfNat 0 f = [] := rfl

theorem listOfNat_succ {α : Type} (n : Nat) (f : Nat → α) :
    listOfNat (n + 1) f = listOfNat n f ++ [f n] := rfl


theorem listOfFin_congr {α : Type} (n : Nat) (f g : Fin n → α) (h : ∀ i, f i = g i) :
    listOfFin n f = listOfFin n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [listOfFin]
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc) (fun i => h i.castSucc), h (Fin.last n)]

theorem listOfNat_succ_head {α : Type} (n : Nat) (f : Nat → α) :
    listOfNat (n + 1) f = f 0 :: listOfNat n (fun i => f (i + 1)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [listOfNat_succ (n + 1) f, ih, listOfNat_succ n (fun i => f (i + 1))]
    rfl

theorem mem_listOfNat_iff {α : Type} {n : Nat} {f : Nat → α} {x : α} :
    x ∈ listOfNat n f ↔ ∃ i, i < n ∧ f i = x := by
  induction n with
  | zero =>
    simp only [listOfNat_zero, List.not_mem_nil, false_iff]
    rintro ⟨i, hi, _⟩; omega
  | succ n ih =>
    rw [listOfNat_succ, List.mem_append, ih, List.mem_singleton]
    constructor
    · rintro (⟨i, hi, rfl⟩ | rfl)
      · exact ⟨i, by omega, rfl⟩
      · exact ⟨n, by omega, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      by_cases hlt : i < n
      · exact Or.inl ⟨i, hlt, rfl⟩
      · have heq : i = n := by omega
        subst heq
        exact Or.inr rfl

/-- Explicit closed-form net-cancelled LHS weighted subset list for `F_{6+k}` (`11 + k` distinct terms,
    total weight `18 + 2 * (k / 2)`). -/
def closedFormTermsL (k : Nat) : List (Nat × (Fin (6 + k + 1) → Bool)) :=
  [(2, sub_134B k),
   (1, sub_136B k),
   (3, sub_145 k),
   (2, sub_146 k),
   (1, sub_246A k),
   (1, sub_346B k),
   (1, sub_356B k),
   (2, sub_1256A k),
   (1, sub_245A k),
   (1, sub_Z0C k),
   (if k % 2 = 0 then 3 else 2, sub_345B k)] ++
  listOfNat (aCount k) (fun s => (1, sub_ZB_diag k s)) ++
  listOfNat (bCount k) (fun t => (1, sub_ZBC_stepL k t))

/-- Explicit closed-form net-cancelled RHS weighted subset list for `F_{6+k}` (`14` distinct terms
    at `k = 0` and `15 + 2 * (k / 2)` distinct terms for `k ≥ 1`, total weight `21 + 2 * (k / 2)`). -/
def closedFormTermsR (k : Nat) : List (Nat × (Fin (6 + k + 1) → Bool)) :=
  [(1, sub_2A k),
   (2, sub_14 k),
   (1, sub_15 k),
   (2, sub_16 k),
   (2, sub_34B k),
   (1, sub_35B k),
   (1, sub_36B k),
   (1, sub_46 k),
   (1, sub_256A k),
   (2, sub_1345B k),
   (1, sub_1346B k),
   (2, sub_12456A k)] ++
  (if k = 0 then [(3, sub_45 k)] else [(2, sub_45 k), (1, sub_Z0 k)]) ++
  listOfNat (bCount k) (fun t => (1, sub_ZB_stepR k t)) ++
  listOfNat (aCount k) (fun t => (1, sub_ZBC_stepR k t)) ++
  (if k % 2 = 0 then [(1, sub_3456B k)] else [])

/-- Closed-form LHS evaluation functional on any `S : (Fin (6 + k + 1) → Bool) → W`. -/
def closedFormLHS {W : Type u} [Zero W] [Add W] (k : Nat)
    (S : (Fin (6 + k + 1) → Bool) → W) : W :=
  evalWeightedTerms S (closedFormTermsL k)

/-- Closed-form RHS evaluation functional on any `S : (Fin (6 + k + 1) → Bool) → W`. -/
def closedFormRHS {W : Type u} [Zero W] [Add W] (k : Nat)
    (S : (Fin (6 + k + 1) → Bool) → W) : W :=
  evalWeightedTerms S (closedFormTermsR k)

/-- Opposite-side colliding terms at odd `k` (`Z ∪ B_all` and `Z ∪ B_all ∪ C`, empty at even `k`). -/
def oddCancelTerms (k : Nat) : List (Nat × (Fin (6 + k + 1) → Bool)) :=
  if k % 2 = 0 then [] else [(1, sub_345B k), (1, sub_3456B k)]

/-- Total natural-number weight sum of a weighted subset list. -/
def totalTermWeight {α : Type} (L : List (Nat × α)) : Nat :=
  L.foldr (fun p acc => p.1 + acc) 0

theorem closedFormTermsL_count (k : Nat) :
    (closedFormTermsL k).length = 11 + k := by
  have aCount_add_bCount (k : Nat) : aCount k + bCount k = k := by
    unfold aCount bCount
    omega
  have hlen : ∀ {α : Type} (n : Nat) (f : Nat → α), (listOfNat n f).length = n := by
    intro α n; induction n with
    | zero => intro _; rfl
    | succ n ih => intro f; rw [listOfNat_succ, List.length_append, ih]; rfl
  unfold closedFormTermsL
  simp only [List.length_append, hlen]
  have hk : aCount k + bCount k = k := aCount_add_bCount k
  change (11 + aCount k) + bCount k = 11 + k
  omega

theorem closedFormTermsL_weight_sum (k : Nat) :
    totalTermWeight (closedFormTermsL k) = 18 + 2 * (k / 2) := by
  have happ : ∀ {α : Type} (L1 L2 : List (Nat × α)),
      totalTermWeight (L1 ++ L2) = totalTermWeight L1 + totalTermWeight L2 := by
    intro α L1 L2; induction L1 with
    | nil => exact (Nat.zero_add _).symm
    | cons hd tl ih => change hd.1 + totalTermWeight (tl ++ L2) = (hd.1 + totalTermWeight tl) + totalTermWeight L2; omega
  have hunit : ∀ {α : Type} (n : Nat) (f : Nat → α),
      totalTermWeight (listOfNat n (fun i => (1, f i))) = n := by
    intro α n f; induction n with
    | zero => rfl
    | succ n ih => rw [listOfNat_succ, happ, ih]; rfl
  unfold closedFormTermsL aCount bCount
  rw [happ, happ, hunit, hunit]
  by_cases hev : k % 2 = 0
  · simp only [hev, ↓reduceIte]; change 18 + (k + 1) / 2 + k / 2 = 18 + 2 * (k / 2); omega
  · simp only [hev, ↓reduceIte]; change 17 + (k + 1) / 2 + k / 2 = 18 + 2 * (k / 2); omega

theorem closedFormTermsR_count (k : Nat) :
    (closedFormTermsR k).length = if k = 0 then 14 else 15 + 2 * (k / 2) := by
  have hlen : ∀ {α : Type} (n : Nat) (f : Nat → α), (listOfNat n f).length = n := by
    intro α n; induction n with
    | zero => intro _; rfl
    | succ n ih => intro f; rw [listOfNat_succ, List.length_append, ih]; rfl
  unfold closedFormTermsR aCount bCount
  simp only [List.length_append, hlen]
  by_cases hk0 : k = 0
  · subst hk0; rfl
  · by_cases hev : k % 2 = 0 <;> simp [hk0, hev] <;> omega

theorem closedFormTermsR_weight_sum (k : Nat) :
    totalTermWeight (closedFormTermsR k) = 21 + 2 * (k / 2) := by
  have happ : ∀ {α : Type} (L1 L2 : List (Nat × α)),
      totalTermWeight (L1 ++ L2) = totalTermWeight L1 + totalTermWeight L2 := by
    intro α L1 L2; induction L1 with
    | nil => exact (Nat.zero_add _).symm
    | cons hd tl ih => change hd.1 + totalTermWeight (tl ++ L2) = (hd.1 + totalTermWeight tl) + totalTermWeight L2; omega
  have hunit : ∀ {α : Type} (n : Nat) (f : Nat → α),
      totalTermWeight (listOfNat n (fun i => (1, f i))) = n := by
    intro α n f; induction n with
    | zero => rfl
    | succ n ih => rw [listOfNat_succ, happ, ih]; rfl
  unfold closedFormTermsR aCount bCount
  rw [happ, happ, happ, happ, hunit, hunit]
  by_cases hk0 : k = 0
  · subst hk0; rfl
  · by_cases hev : k % 2 = 0
    · simp only [hk0, hev, ↓reduceIte]
      change (((17 + 3) + k / 2) + (k + 1) / 2) + 1 = 21 + 2 * (k / 2); omega
    · simp only [hk0, hev, ↓reduceIte]
      change (((17 + 3) + k / 2) + (k + 1) / 2) + 0 = 21 + 2 * (k / 2); omega

/-! ### Wire-by-Wire Identification Between Transducer Wires and Closed-Form Subsets -/

private theorem partyBaseRep_characterize (k : Nat) (p : Fin (6 + k + 1)) :
    ((p.val == 0) = ((partyBaseRep k p).val == 0)) ∧
    (inAAll k p = ((partyBaseRep k p).val == 1)) ∧
    (inBAll k p = ((partyBaseRep k p).val == 2)) ∧
    ((p.val == 3) = ((partyBaseRep k p).val == 3)) ∧
    ((p.val == 4) = ((partyBaseRep k p).val == 4)) ∧
    ((p.val == 5) = ((partyBaseRep k p).val == 5)) := by
  rcases p with ⟨pv, hpv⟩
  unfold partyBaseRep inAAll inBAll
  by_cases h6 : pv < 6
  · simp only [h6, ↓reduceDIte]
    have hlow : ¬ (6 ≤ pv) ∧ (pv = 0 ∨ pv = 1 ∨ pv = 2 ∨ pv = 3 ∨ pv = 4 ∨ pv = 5) := by omega
    simp only [hlow.1, decide_false, Bool.false_and, Bool.or_false]
    rcases hlow.2 with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · simp only [h6, ↓reduceDIte]
    have hhi : 6 ≤ pv ∧ pv ≠ 0 ∧ pv ≠ 1 ∧ pv ≠ 2 ∧ pv ≠ 3 ∧ pv ≠ 4 ∧ pv ≠ 5 := by omega
    rcases hhi with ⟨hge6, h0, h1, h2, h3, h4, h5⟩
    have hne0 : (pv == 0) = false := beq_false_of_ne h0
    have hne1 : (pv == 1) = false := beq_false_of_ne h1
    have hne2 : (pv == 2) = false := beq_false_of_ne h2
    have hne3 : (pv == 3) = false := beq_false_of_ne h3
    have hne4 : (pv == 4) = false := beq_false_of_ne h4
    have hne5 : (pv == 5) = false := beq_false_of_ne h5
    by_cases hO : pv = 6 + k
    · subst hO
      simp [hge6, Nat.lt_irrefl, hne0, hne1, hne2, hne3, hne4, hne5]; decide
    · have hlt : pv < 6 + k := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hpv) hO
      by_cases hev : (pv - 6) % 2 = 0
      · simp [hO, hge6, hlt, hev, hne0, hne1, hne2, hne3, hne4, hne5]
      · have hodd : (pv - 6) % 2 = 1 := by omega
        simp [hO, hge6, hlt, hodd, hne0, hne1, hne2, hne3, hne4, hne5]

/-! ### Bridging `rawTransducerLHS` / `rawTransducerRHS` to `evalWeightedTerms` -/

private def mkFin0 (n i : Nat) : Fin (n + 1) :=
  ⟨i % (n + 1), Nat.mod_lt i (Nat.succ_pos n)⟩

def rawTermsL (k : Nat) : List (Nat × (Fin (6 + k + 1) → Bool)) :=
  listOfFin 3 (fun i => (1, wireInitL k i)) ++
  listOfFin (familySteps k) (fun t => (1, wireStepL k t (mkFin0 1 0))) ++
  listOfFin (familySteps k) (fun t => (1, wireStepL k t (mkFin0 1 1))) ++
  listOfFin 9 (fun c => (capAlpha c, wireCapL k c))

def rawTermsR (k : Nat) : List (Nat × (Fin (6 + k + 1) → Bool)) :=
  [(1, wireInitR k)] ++
  listOfFin (familySteps k) (fun t => (1, wireStepR k t (mkFin0 1 0))) ++
  listOfFin (familySteps k) (fun t => (1, wireStepR k t (mkFin0 1 1))) ++
  listOfFin 20 (fun r => (1, wireCapR k r))

/-- Relates raw transducer wire evaluations to `closedFormLHS` and `closedFormRHS` plus the odd-`k` cancelled terms. -/
theorem rawTransducer_eq_closedForm_plus_oddCancel {W : Type u} [OrderedWeightMonoid W]
    (k : Nat) (S : (Fin (6 + k + 1) → Bool) → W) :
    rawTransducerLHS k S = closedFormLHS k S + evalWeightedTerms S (oddCancelTerms k) ∧
    rawTransducerRHS k S = closedFormRHS k S + evalWeightedTerms S (oddCancelTerms k) := by
  have listOfNat_succ_head {α : Type} (n : Nat) (f : Nat → α) :
      listOfNat (n + 1) f = f 0 :: listOfNat n (fun i => f (i + 1)) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [listOfNat_succ (n + 1) f, ih, listOfNat_succ n (fun i => f (i + 1))]
      rfl
  have listOfFin_congr {α : Type} (n : Nat) (f g : Fin n → α) (h : ∀ i, f i = g i) :
      listOfFin n f = listOfFin n g := by
    induction n with
    | zero => rfl
    | succ n ih =>
      simp only [listOfFin]
      rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc) (fun i => h i.castSucc), h (Fin.last n)]
  have subsetEqBool_eq_true_iff {P : Nat} (X Y : Fin P → Bool) :
      subsetEqBool X Y = true ↔ X = Y := by
    have allFin_eq_true_iff {n : Nat} {f : Fin n → Bool} :
        allFin n f = true ↔ ∀ i : Fin n, f i = true := by
      induction n with
      | zero =>
        simp only [allFin, true_iff]
        intro i; exact Fin.elim0 i
      | succ n ih =>
        simp only [allFin, Bool.and_eq_true, ih]
        constructor
        · rintro ⟨hinit, hlast⟩ i
          refine Fin.lastCases hlast hinit i
        · intro hall
          exact ⟨fun i => hall i.castSucc, hall (Fin.last n)⟩
    unfold subsetEqBool
    rw [allFin_eq_true_iff]
    constructor
    · intro h; funext p; exact eq_of_beq (h p)
    · intro h p; subst h; exact beq_self_eq_true (X p)
  have hev_unit : ∀ (n : Nat) (g : Fin n → (Fin (6 + k + 1) → Bool)),
      evalWeightedTerms S (listOfFin n (fun i => (1, g i))) = sumFinW n (fun i => S (g i)) := by
    intro n; induction n with
    | zero => intro g; rfl
    | succ n ih =>
      intro g
      simp only [listOfFin, sumFinW, evalWeightedTerms_append, ih, evalWeightedTerms,
                 nsmulW_one, owm_add_zero]
  have hev_wt : ∀ (n : Nat) (w : Fin n → Nat) (g : Fin n → (Fin (6 + k + 1) → Bool)),
      evalWeightedTerms S (listOfFin n (fun i => (w i, g i))) =
        sumFinW n (fun i => nsmulW (w i) (S (g i))) := by
    intro n; induction n with
    | zero => intro w g; rfl
    | succ n ih =>
      intro w g
      simp only [listOfFin, sumFinW, evalWeightedTerms_append, ih, evalWeightedTerms, owm_add_zero]
  have hsum2 : ∀ (m : Nat) (f : Fin m → Fin 2 → W),
      sumFinW m (fun t => sumFinW 2 (fun j => f t j)) =
        sumFinW m (fun t => f t (mkFin0 1 0)) + sumFinW m (fun t => f t (mkFin0 1 1)) := by
    intro m f; rw [← sumFinW_add]; apply sumFinW_congr; intro t
    simp only [sumFinW, owm_zero_add]; rfl
  have hrawL : rawTransducerLHS k S = evalWeightedTerms S (rawTermsL k) := by
    unfold rawTransducerLHS rawTermsL
    simp only [evalWeightedTerms_append, hev_unit, hev_wt, hsum2, owm_add_assoc]
  have hrawR : rawTransducerRHS k S = evalWeightedTerms S (rawTermsR k) := by
    unfold rawTransducerRHS rawTermsR
    simp only [evalWeightedTerms_append, hev_unit, evalWeightedTerms, nsmulW_one,
               owm_add_zero, hsum2, owm_add_assoc]
  have hCapL7 : ∀ q : Fin 7,
      bitAt 9 (baseCapOccL q).val (mkFin0 8 0) = (q.val == 0 || q.val == 3 || q.val == 2) ∧
      bitAt 9 (baseCapOccL q).val (mkFin0 8 1) = (q.val == 0 || q.val == 5 || q.val == 2) ∧
      bitAt 9 (baseCapOccL q).val (mkFin0 8 2) = (q.val == 0 || q.val == 3 || q.val == 4) ∧
      bitAt 9 (baseCapOccL q).val (mkFin0 8 3) = (q.val == 0 || q.val == 3 || q.val == 5) ∧
      bitAt 9 (baseCapOccL q).val (mkFin0 8 4) = (q.val == 3 || q.val == 5 || q.val == 1) ∧
      bitAt 9 (baseCapOccL q).val (mkFin0 8 5) = (q.val == 3 || q.val == 4 || q.val == 2) ∧
      bitAt 9 (baseCapOccL q).val (mkFin0 8 6) = (q.val == 3 || q.val == 5 || q.val == 2) ∧
      bitAt 9 (baseCapOccL q).val (mkFin0 8 7) = (q.val == 4 || q.val == 5 || q.val == 2) ∧
      bitAt 9 (baseCapOccL q).val (mkFin0 8 8) = (q.val == 0 || q.val == 4 || q.val == 5 || q.val == 1) := by
    decide
  have hCapR7 : ∀ q : Fin 7,
      bitAt 20 (baseCapOccR q).val (mkFin0 19 0)  = (q.val == 1) ∧
      bitAt 20 (baseCapOccR q).val (mkFin0 19 1)  = (q.val == 0 || q.val == 3) ∧
      bitAt 20 (baseCapOccR q).val (mkFin0 19 2)  = (q.val == 0 || q.val == 3) ∧
      bitAt 20 (baseCapOccR q).val (mkFin0 19 3)  = (q.val == 0 || q.val == 4) ∧
      bitAt 20 (baseCapOccR q).val (mkFin0 19 4)  = (q.val == 0 || q.val == 5) ∧
      bitAt 20 (baseCapOccR q).val (mkFin0 19 5)  = (q.val == 0 || q.val == 5) ∧
      bitAt 20 (baseCapOccR q).val (mkFin0 19 6)  = (q.val == 3 || q.val == 2) ∧
      bitAt 20 (baseCapOccR q).val (mkFin0 19 7)  = (q.val == 3 || q.val == 2) ∧
      bitAt 20 (baseCapOccR q).val (mkFin0 19 8)  = (q.val == 4 || q.val == 2) ∧
      bitAt 20 (baseCapOccR q).val (mkFin0 19 9)  = (q.val == 5 || q.val == 2) ∧
      bitAt 20 (baseCapOccR q).val (mkFin0 19 10) = (q.val == 3 || q.val == 4) ∧
      bitAt 20 (baseCapOccR q).val (mkFin0 19 11) = (q.val == 3 || q.val == 4) ∧
      bitAt 20 (baseCapOccR q).val (mkFin0 19 12) = (q.val == 3 || q.val == 5) ∧
      bitAt 20 (baseCapOccR q).val (mkFin0 19 13) = (q.val == 4 || q.val == 5 || q.val == 1) ∧
      bitAt 20 (baseCapOccR q).val (mkFin0 19 14) = (q.val == 0 || q.val == 3 || q.val == 4 || q.val == 2) ∧
      bitAt 20 (baseCapOccR q).val (mkFin0 19 15) = (q.val == 0 || q.val == 3 || q.val == 4 || q.val == 2) ∧
      bitAt 20 (baseCapOccR q).val (mkFin0 19 16) = (q.val == 0 || q.val == 3 || q.val == 5 || q.val == 2) ∧
      bitAt 20 (baseCapOccR q).val (mkFin0 19 17) = (q.val == 3 || q.val == 4 || q.val == 5 || q.val == 2) ∧
      bitAt 20 (baseCapOccR q).val (mkFin0 19 18) = (q.val == 0 || q.val == 3 || q.val == 4 || q.val == 5 || q.val == 1) ∧
      bitAt 20 (baseCapOccR q).val (mkFin0 19 19) = (q.val == 0 || q.val == 3 || q.val == 4 || q.val == 5 || q.val == 1) := by
    decide
  have hCapLPt : ∀ p : Fin (6 + k + 1),
      wireCapL k (mkFin0 8 0) p = sub_134B k p ∧
      wireCapL k (mkFin0 8 1) p = sub_136B k p ∧
      wireCapL k (mkFin0 8 2) p = sub_145 k p ∧
      wireCapL k (mkFin0 8 3) p = sub_146 k p ∧
      wireCapL k (mkFin0 8 4) p = sub_246A k p ∧
      wireCapL k (mkFin0 8 5) p = sub_345B k p ∧
      wireCapL k (mkFin0 8 6) p = sub_346B k p ∧
      wireCapL k (mkFin0 8 7) p = sub_356B k p ∧
      wireCapL k (mkFin0 8 8) p = sub_1256A k p := by
    intro p
    rcases partyBaseRep_characterize k p with ⟨h0, h1, h2, h3, h4, h5⟩
    dsimp only [wireCapL, familyOccL, sub_134B, sub_136B, sub_145, sub_146, sub_246A,
                sub_345B, sub_346B, sub_356B, sub_1256A]
    rw [h0, h1, h2, h3, h4, h5]
    exact hCapL7 (partyBaseRep k p)
  have hCapRPt : ∀ p : Fin (6 + k + 1),
      wireCapR k (mkFin0 19 0)  p = sub_2A k p ∧
      wireCapR k (mkFin0 19 1)  p = sub_14 k p ∧
      wireCapR k (mkFin0 19 2)  p = sub_14 k p ∧
      wireCapR k (mkFin0 19 3)  p = sub_15 k p ∧
      wireCapR k (mkFin0 19 4)  p = sub_16 k p ∧
      wireCapR k (mkFin0 19 5)  p = sub_16 k p ∧
      wireCapR k (mkFin0 19 6)  p = sub_34B k p ∧
      wireCapR k (mkFin0 19 7)  p = sub_34B k p ∧
      wireCapR k (mkFin0 19 8)  p = sub_35B k p ∧
      wireCapR k (mkFin0 19 9)  p = sub_36B k p ∧
      wireCapR k (mkFin0 19 10) p = sub_45 k p ∧
      wireCapR k (mkFin0 19 11) p = sub_45 k p ∧
      wireCapR k (mkFin0 19 12) p = sub_46 k p ∧
      wireCapR k (mkFin0 19 13) p = sub_256A k p ∧
      wireCapR k (mkFin0 19 14) p = sub_1345B k p ∧
      wireCapR k (mkFin0 19 15) p = sub_1345B k p ∧
      wireCapR k (mkFin0 19 16) p = sub_1346B k p ∧
      wireCapR k (mkFin0 19 17) p = sub_3456B k p ∧
      wireCapR k (mkFin0 19 18) p = sub_12456A k p ∧
      wireCapR k (mkFin0 19 19) p = sub_12456A k p := by
    intro p
    rcases partyBaseRep_characterize k p with ⟨h0, h1, h2, h3, h4, h5⟩
    dsimp only [wireCapR, familyOccR, sub_2A, sub_14, sub_15, sub_16, sub_34B, sub_35B, sub_36B,
                sub_45, sub_46, sub_256A, sub_1345B, sub_1346B, sub_3456B, sub_12456A]
    rw [h0, h1, h2, h3, h4, h5]
    exact hCapR7 (partyBaseRep k p)
  have hInitLPt : ∀ p : Fin (6 + k + 1),
      wireInitL k (mkFin0 2 0) p = sub_245A k p ∧
      wireInitL k (mkFin0 2 1) p = sub_ZB_diag k 0 p ∧
      wireInitL k (mkFin0 2 2) p = sub_Z0C k p := by
    intro ⟨pv, hpv⟩
    dsimp only [wireInitL, familyOccL, sub_245A, sub_ZB_diag, sub_Z0C, inAAll, inZRem, inBPre, bitAt, mkFin0]
    by_cases hlt6 : pv < 6
    · have hp := _nat_lt6_cases hlt6
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;>
        (simp; repeat (first | rfl | refine ⟨?_, ?_⟩))
    · have hge6 : 6 ≤ pv := Nat.le_of_not_lt hlt6
      rcases _nat_ge6_props hge6 with ⟨_, _, hne1, hne2, hne3, hne4, hne5⟩
      have hb1 : (pv == 1) = false := beq_false_of_ne hne1
      have hb2 : (pv == 2) = false := beq_false_of_ne hne2
      have hb3 : (pv == 3) = false := beq_false_of_ne hne3
      have hb4 : (pv == 4) = false := beq_false_of_ne hne4
      have hb5 : (pv == 5) = false := beq_false_of_ne hne5
      by_cases hc2 : pv < 6 + k <;> by_cases hc3 : (pv - 6) % 2 = 0 <;>
        (simp [hne1, hne2, hne3, hne4, hne5, hb1, hb2, hb3, hb4, hb5, hge6, hc2, hc3];
         repeat (first | rfl | refine ⟨?_, ?_⟩))
  have hiR : wireInitR k = sub_Z0 k := by
    funext ⟨pv, hpv⟩
    dsimp only [wireInitR, familyOccR, sub_Z0, inZRem]
    have hle0 : ∀ n : Nat, decide (0 ≤ n) = true := fun _ => decide_eq_true (Nat.zero_le _)
    simp only [hle0, Bool.and_true]
    by_cases h3 : pv = 3
    · subst h3; rfl
    · by_cases h4 : pv = 4
      · subst h4; rfl
      · simp [h3, h4, beq_false_of_ne h3, beq_false_of_ne h4]
  have hStepPt : ∀ (t : Fin (familySteps k)) (p : Fin (6 + k + 1)),
      wireStepL k t (mkFin0 1 0) p = sub_ZB_diag k (t.val + 1) p ∧
      wireStepL k t (mkFin0 1 1) p = sub_ZBC_stepL k t.val p ∧
      wireStepR k t (mkFin0 1 0) p = sub_ZB_stepR k t.val p ∧
      wireStepR k t (mkFin0 1 1) p = sub_ZBC_stepR k t.val p := by
    intro t ⟨pv, hpv⟩
    dsimp only [wireStepL, wireStepR, familyOccL, familyOccR,
                sub_ZB_diag, sub_ZBC_stepL, sub_ZB_stepR, sub_ZBC_stepR,
                inZRem, inBPre, bitAt, mkFin0]
    by_cases hlt6 : pv < 6
    · have hp := _nat_lt6_cases hlt6
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;>
        (simp; repeat (first | rfl | refine ⟨?_, ?_⟩))
    · have hge6 : 6 ≤ pv := Nat.le_of_not_lt hlt6
      rcases _nat_ge6_props hge6 with ⟨_, hne0, hne1, hne2, hne3, hne4, hne5⟩
      have hb2 : (pv == 2) = false := beq_false_of_ne hne2
      have hb3 : (pv == 3) = false := beq_false_of_ne hne3
      have hb4 : (pv == 4) = false := beq_false_of_ne hne4
      have hb5 : (pv == 5) = false := beq_false_of_ne hne5
      by_cases hO : pv = 6 + k
      · subst hO
        simp [hne1, hne2, hne3, hne4, hne5, hb2, hb3, hb4, hb5, Nat.lt_irrefl]
        repeat (first | rfl | refine ⟨?_, ?_⟩)
      · have hlt : pv < 6 + k := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hpv) hO
        by_cases hev : (pv - 6) % 2 = 0
        · by_cases ht1 : t.val < (pv - 6) / 2
          · have hle : (t.val + 1 ≤ (pv - 6) / 2) ∧ (t.val ≤ (pv - 6) / 2) := ⟨ht1, Nat.le_of_lt ht1⟩
            simp [hne0, hne1, hne2, hne3, hne4, hne5, hO, hb2, hb3, hb4, hb5, hge6, hlt, hev, ht1, hle.1, hle.2]
            repeat (first | rfl | refine ⟨?_, ?_⟩)
          · by_cases ht2 : t.val = (pv - 6) / 2
            · have hnle1' : ¬ ((pv - 6) / 2 + 1 ≤ (pv - 6) / 2) := Nat.not_le_of_gt (Nat.lt_succ_self _)
              simp [hne0, hne1, hne2, hne3, hne4, hne5, hO, hb2, hb3, hb4, hb5, hge6, hlt, hev, ht2, hnle1']
              repeat (first | rfl | refine ⟨?_, ?_⟩)
            · have hnle : ¬ (t.val + 1 ≤ (pv - 6) / 2) ∧ ¬ (t.val ≤ (pv - 6) / 2) := by omega
              simp [hne0, hne1, hne2, hne3, hne4, hne5, hO, hb2, hb3, hb4, hb5, hge6, hlt, hev, ht1, ht2, hnle.1, hnle.2]
              repeat (first | rfl | refine ⟨?_, ?_⟩)
        · have hodd : (pv - 6) % 2 = 1 := by omega
          by_cases ht1 : t.val < (pv - 7) / 2
          · have hle : (t.val ≤ (pv - 7) / 2) ∧ ¬ ((pv - 7) / 2 < t.val + 1) ∧ ¬ ((pv - 7) / 2 < t.val) := by omega
            simp [hne0, hne1, hne2, hne3, hne4, hne5, hO, hb2, hb3, hb4, hb5, hge6, hlt, hodd, ht1, hle.1, hle.2.1, hle.2.2]
            repeat (first | rfl | refine ⟨?_, ?_⟩)
          · by_cases ht2 : t.val = (pv - 7) / 2
            · have hl1' : (pv - 7) / 2 < (pv - 7) / 2 + 1 := Nat.lt_succ_self _
              simp [hne0, hne1, hne2, hne3, hne4, hne5, hO, hb2, hb3, hb4, hb5, hge6, hlt, hodd, ht2, hl1', Nat.lt_irrefl]
              repeat (first | rfl | refine ⟨?_, ?_⟩)
            · have hnle : ¬ (t.val ≤ (pv - 7) / 2) ∧ ((pv - 7) / 2 < t.val + 1) ∧ ((pv - 7) / 2 < t.val) := by omega
              simp [hne0, hne1, hne2, hne3, hne4, hne5, hO, hb2, hb3, hb4, hb5, hge6, hlt, hodd, ht1, ht2, hnle.1, hnle.2.1, hnle.2.2]
              repeat (first | rfl | refine ⟨?_, ?_⟩)
  have hdiag_aCount : ∀ m : Nat, sub_ZB_diag m (aCount m) = sub_345B m := by
    intro m; funext ⟨pv, hpv⟩
    unfold sub_ZB_diag sub_345B inZRem inBPre inBAll aCount; dsimp only
    by_cases hc : 6 ≤ pv ∧ pv < 6 + m
    · rcases hc with ⟨hge6, hlt⟩
      have hne : pv ≠ 2 ∧ pv ≠ 3 ∧ pv ≠ 4 := ⟨(_nat_ge6_props hge6).2.2.2.1, (_nat_ge6_props hge6).2.2.2.2.1, (_nat_ge6_props hge6).2.2.2.2.2.1⟩
      by_cases hev : (pv - 6) % 2 = 0
      · have hnle : ¬ ((m + 1) / 2 ≤ (pv - 6) / 2) := by omega
        simp [beq_false_of_ne hne.1, beq_false_of_ne hne.2.1, beq_false_of_ne hne.2.2, hge6, hlt, hev, hnle]
      · have hodd : ((pv - 6) % 2 = 1) ∧ ((pv - 7) / 2 < (m + 1) / 2) := by omega
        simp [beq_false_of_ne hne.1, beq_false_of_ne hne.2.1, beq_false_of_ne hne.2.2, hge6, hlt, hodd.1, hodd.2]
    · by_cases hge6 : 6 ≤ pv
      · have hnlt : ¬ (pv < 6 + m) := fun h => hc ⟨hge6, h⟩
        simp [hge6, hnlt]
      · simp [hge6]
  have hZ0_0 : sub_Z0 0 = sub_45 0 := by
    funext ⟨pv, hpv⟩; unfold sub_Z0 sub_45 inZRem; dsimp only
    by_cases hge6 : 6 ≤ pv
    · have hnlt : ¬ (pv < 6 + 0) := Nat.not_lt_of_ge hge6
      simp [hge6, hnlt]
    · simp [hge6]
  have hstepR_odd : ¬ (k % 2 = 0) → sub_ZB_stepR k (bCount k) = sub_345B k := by
    intro hodd
    have heq : bCount k + 1 = aCount k := by unfold aCount bCount; omega
    funext ⟨pv, hpv⟩; unfold sub_ZB_stepR; rw [heq]
    have h1 := congrFun (hdiag_aCount k) ⟨pv, hpv⟩
    unfold sub_ZB_diag at h1; rw [← h1]
    unfold inZRem inBPre aCount bCount; dsimp only
    by_cases hc : 6 ≤ pv ∧ pv < 6 + k ∧ (pv - 6) % 2 = 1
    · rcases hc with ⟨hge6, hlt, hpar⟩
      have hb : ((pv - 7) / 2 < k / 2) ∧ ((pv - 7) / 2 < (k + 1) / 2) := by omega
      simp [hge6, hlt, hpar, hb.1, hb.2]
    · by_cases hge6 : 6 ≤ pv
      · by_cases hlt : pv < 6 + k
        · have hnpar : ¬ ((pv - 6) % 2 = 1) := fun h => hc ⟨hge6, hlt, h⟩
          simp [hge6, hlt, hnpar]
        · simp [hge6, hlt]
      · simp [hge6]
  have hstepL_odd : ¬ (k % 2 = 0) → sub_ZBC_stepL k (bCount k) = sub_3456B k := by
    intro hodd; funext p; unfold sub_ZBC_stepL sub_3456B
    have h := congrFun (hstepR_odd hodd) p
    unfold sub_ZB_stepR sub_345B at h; rw [h]
    cases (p.val == 3) <;> cases (p.val == 4) <;> cases (p.val == 5) <;> cases (inBAll k p) <;> rfl
  have hlf3 : ∀ {α : Type} (g : Fin 3 → α),
      listOfFin 3 g = [g (mkFin0 2 0), g (mkFin0 2 1), g (mkFin0 2 2)] := fun _ => rfl
  have hlf9 : ∀ {α : Type} (g : Fin 9 → α),
      listOfFin 9 g =
        [g (mkFin0 8 0), g (mkFin0 8 1), g (mkFin0 8 2),
         g (mkFin0 8 3), g (mkFin0 8 4), g (mkFin0 8 5),
         g (mkFin0 8 6), g (mkFin0 8 7), g (mkFin0 8 8)] := fun _ => rfl
  have hlf20 : ∀ {α : Type} (g : Fin 20 → α),
      listOfFin 20 g =
        [g (mkFin0 19 0),  g (mkFin0 19 1),  g (mkFin0 19 2),  g (mkFin0 19 3),  g (mkFin0 19 4),
         g (mkFin0 19 5),  g (mkFin0 19 6),  g (mkFin0 19 7),  g (mkFin0 19 8),  g (mkFin0 19 9),
         g (mkFin0 19 10), g (mkFin0 19 11), g (mkFin0 19 12), g (mkFin0 19 13), g (mkFin0 19 14),
         g (mkFin0 19 15), g (mkFin0 19 16), g (mkFin0 19 17), g (mkFin0 19 18), g (mkFin0 19 19)] := by
    intro α g; simp only [listOfFin, List.nil_append, List.cons_append]; rfl
  have hcapA :
      capAlpha (mkFin0 8 0) = 2 ∧ capAlpha (mkFin0 8 1) = 1 ∧ capAlpha (mkFin0 8 2) = 3 ∧
      capAlpha (mkFin0 8 3) = 2 ∧ capAlpha (mkFin0 8 4) = 1 ∧ capAlpha (mkFin0 8 5) = 2 ∧
      capAlpha (mkFin0 8 6) = 1 ∧ capAlpha (mkFin0 8 7) = 1 ∧ capAlpha (mkFin0 8 8) = 2 := by decide
  have hc_single : ∀ {α : Type} (eqB : α → α → Bool) (w : Nat) (a : α) (L : List (Nat × α)) (X : α),
      coeffOf eqB ((w, a) :: L) X = coeffOf eqB [(w, a)] X + coeffOf eqB L X := by
    intro α eqB w a L X; simp [coeffOf]
  have hc_two : ∀ {α : Type} (eqB : α → α → Bool) (p1 p2 : Nat × α) (L : List (Nat × α)) (X : α),
      coeffOf eqB (p1 :: p2 :: L) X = coeffOf eqB [p1] X + coeffOf eqB (p2 :: L) X := by
    intro α eqB ⟨w1, a1⟩ p2 L X; simp [coeffOf]
  have hm11 : ∀ {α : Type} (eqB : α → α → Bool) (a : α) (X : α),
      coeffOf eqB [(1, a)] X + coeffOf eqB [(1, a)] X = coeffOf eqB [(2, a)] X := by
    intro α eqB a X; simp only [coeffOf]; cases eqB a X <;> rfl
  have hm12_gen : ∀ {α : Type} (eqB : α → α → Bool) (a : α) (X : α),
      coeffOf eqB [(1, a)] X + coeffOf eqB [(2, a)] X = coeffOf eqB [(3, a)] X := by
    intro α eqB a X; simp only [coeffOf]; cases eqB a X <;> rfl
  have hm21_gen : ∀ {α : Type} (eqB : α → α → Bool) (a : α) (X : α),
      coeffOf eqB [(2, a)] X + coeffOf eqB [(1, a)] X = coeffOf eqB [(3, a)] X := by
    intro α eqB a X; simp only [coeffOf]; cases eqB a X <;> rfl
  have hlhs9 : ∀ {α : Type} (eqB : α → α → Bool) (c0 c1 c2 c3 c4 c5 c6 c7 c8 X : α),
      coeffOf eqB [(2, c0), (1, c1), (3, c2), (2, c3), (1, c4), (2, c5), (1, c6), (1, c7), (2, c8)] X =
      coeffOf eqB [(2, c0), (1, c1), (3, c2), (2, c3), (1, c4), (1, c6), (1, c7), (2, c8)] X +
      coeffOf eqB [(2, c5)] X := by
    intro α eqB c0 c1 c2 c3 c4 c5 c6 c7 c8 X; simp only [hc_two]; ac_rfl
  have hlhs11 : ∀ {α : Type} (eqB : α → α → Bool) (c0 c1 c2 c3 c4 c5 c6 c7 c8 i0 i2 : α) (w5 : Nat) (X : α),
      coeffOf eqB [(2, c0), (1, c1), (3, c2), (2, c3), (1, c4), (1, c6), (1, c7), (2, c8),
                   (1, i0), (1, i2), (w5, c5)] X =
      coeffOf eqB [(2, c0), (1, c1), (3, c2), (2, c3), (1, c4), (1, c6), (1, c7), (2, c8)] X +
      coeffOf eqB [(1, i0), (1, i2)] X + coeffOf eqB [(w5, c5)] X := by
    intro α eqB c0 c1 c2 c3 c4 c5 c6 c7 c8 i0 i2 w5 X; simp only [hc_two]; ac_rfl
  have h3head : ∀ {α : Type} (eqB : α → α → Bool) (a b c X : α),
      coeffOf eqB [(1, a), (1, b), (1, c)] X =
      coeffOf eqB [(1, a), (1, c)] X + coeffOf eqB [(1, b)] X := by
    intro α eqB a b c X; simp only [hc_two]; ac_rfl
  have h20capR : ∀ {α : Type} (eqB : α → α → Bool)
      (x0 x1 x3 x4 x6 x8 x9 x10 x12 x13 x14 x16 x17 x18 X : α),
      coeffOf eqB [(1, x0), (1, x1), (1, x1), (1, x3), (1, x4),
                   (1, x4), (1, x6), (1, x6), (1, x8), (1, x9),
                   (1, x10), (1, x10), (1, x12), (1, x13), (1, x14),
                   (1, x14), (1, x16), (1, x17), (1, x18), (1, x18)] X =
      coeffOf eqB [(1, x0), (2, x1), (1, x3), (2, x4), (2, x6),
                   (1, x8), (1, x9), (1, x12), (1, x13), (2, x14),
                   (1, x16), (2, x18)] X +
      coeffOf eqB [(2, x10), (1, x17)] X := by
    intro α eqB x0 x1 x3 x4 x6 x8 x9 x10 x12 x13 x14 x16 x17 x18 X
    simp only [hc_two]
    rw [← hm11 eqB x1 X, ← hm11 eqB x4 X, ← hm11 eqB x6 X,
        ← hm11 eqB x10 X, ← hm11 eqB x14 X, ← hm11 eqB x18 X]
    ac_rfl
  have hCoeffL : ∀ X : Fin (6 + k + 1) → Bool,
      coeffOf subsetEqBool (rawTermsL k) X =
        coeffOf subsetEqBool (closedFormTermsL k ++ oddCancelTerms k) X := by
    intro X
    have hInitList : listOfFin 3 (fun i => (1, wireInitL k i)) =
        [(1, sub_245A k), (1, sub_ZB_diag k 0), (1, sub_Z0C k)] := by
      rw [hlf3]
      rw [show wireInitL k (mkFin0 2 0) = sub_245A k from funext (fun p => (hInitLPt p).1),
          show wireInitL k (mkFin0 2 1) = sub_ZB_diag k 0 from funext (fun p => (hInitLPt p).2.1),
          show wireInitL k (mkFin0 2 2) = sub_Z0C k from funext (fun p => (hInitLPt p).2.2)]
    have hCapList : listOfFin 9 (fun c => (capAlpha c, wireCapL k c)) =
        [(2, sub_134B k), (1, sub_136B k), (3, sub_145 k), (2, sub_146 k), (1, sub_246A k),
         (2, sub_345B k), (1, sub_346B k), (1, sub_356B k), (2, sub_1256A k)] := by
      rcases hcapA with ⟨ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7, ha8⟩
      rw [hlf9, ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7, ha8]
      rw [show wireCapL k (mkFin0 8 0) = sub_134B k from funext (fun p => (hCapLPt p).1),
          show wireCapL k (mkFin0 8 1) = sub_136B k from funext (fun p => (hCapLPt p).2.1),
          show wireCapL k (mkFin0 8 2) = sub_145 k from funext (fun p => (hCapLPt p).2.2.1),
          show wireCapL k (mkFin0 8 3) = sub_146 k from funext (fun p => (hCapLPt p).2.2.2.1),
          show wireCapL k (mkFin0 8 4) = sub_246A k from funext (fun p => (hCapLPt p).2.2.2.2.1),
          show wireCapL k (mkFin0 8 5) = sub_345B k from funext (fun p => (hCapLPt p).2.2.2.2.2.1),
          show wireCapL k (mkFin0 8 6) = sub_346B k from funext (fun p => (hCapLPt p).2.2.2.2.2.2.1),
          show wireCapL k (mkFin0 8 7) = sub_356B k from funext (fun p => (hCapLPt p).2.2.2.2.2.2.2.1),
          show wireCapL k (mkFin0 8 8) = sub_1256A k from funext (fun p => (hCapLPt p).2.2.2.2.2.2.2.2)]
    have hStep0 : listOfFin (familySteps k) (fun t => (1, wireStepL k t (mkFin0 1 0))) =
        listOfNat (aCount k) (fun t => (1, sub_ZB_diag k (t + 1))) := by
      unfold listOfNat; rw [aCount_eq_familySteps]
      apply listOfFin_congr; intro t; exact congrArg (1, ·) (funext (fun p => (hStepPt t p).1))
    have hStep1 : listOfFin (familySteps k) (fun t => (1, wireStepL k t (mkFin0 1 1))) =
        listOfNat (aCount k) (fun t => (1, sub_ZBC_stepL k t)) := by
      unfold listOfNat; rw [aCount_eq_familySteps]
      apply listOfFin_congr; intro t; exact congrArg (1, ·) (funext (fun p => (hStepPt t p).2.1))
    unfold rawTermsL closedFormTermsL oddCancelTerms
    rw [hInitList, hCapList, hStep0, hStep1]
    by_cases hk0 : k = 0
    · subst hk0
      have hdiag0 : sub_ZB_diag 0 0 = sub_345B 0 := hdiag_aCount 0
      have ha0 : aCount 0 = 0 := rfl
      have hb0 : bCount 0 = 0 := rfl
      rw [hdiag0, ha0, hb0]
      simp only [listOfNat_zero, List.append_nil, ↓reduceIte, coeffOf_append]
      rw [h3head, hlhs9, hlhs11]
      have hm := hm12_gen subsetEqBool (sub_345B 0) X
      omega
    · have hm_pos : 0 < aCount k := by unfold aCount; omega
      have hm_split : aCount k = (aCount k - 1) + 1 := by omega
      have h0_tail : listOfNat (aCount k) (fun t => (1, sub_ZB_diag k (t + 1))) =
          listOfNat (aCount k - 1) (fun t => (1, sub_ZB_diag k (t + 1))) ++ [(1, sub_345B k)] := by
        conv => lhs; rw [hm_split]
        rw [listOfNat_succ]
        have hlast : (aCount k - 1) + 1 = aCount k := by omega
        rw [hlast, hdiag_aCount]
      have h0_head : listOfNat (aCount k) (fun s => (1, sub_ZB_diag k s)) =
          (1, sub_ZB_diag k 0) :: listOfNat (aCount k - 1) (fun t => (1, sub_ZB_diag k (t + 1))) := by
        conv => lhs; rw [hm_split]
        rw [listOfNat_succ_head]
      rw [h0_tail]
      have hhead_c : coeffOf subsetEqBool (listOfNat (aCount k) (fun s => (1, sub_ZB_diag k s))) X =
          coeffOf subsetEqBool [(1, sub_ZB_diag k 0)] X +
          coeffOf subsetEqBool (listOfNat (aCount k - 1) (fun t => (1, sub_ZB_diag k (t + 1)))) X := by
        rw [h0_head, hc_single]
      have hm12 := hm12_gen subsetEqBool (sub_345B k) X
      have hm21 := hm21_gen subsetEqBool (sub_345B k) X
      by_cases hev : k % 2 = 0
      · have hab : aCount k = bCount k := by unfold aCount bCount; omega
        simp only [hev, ↓reduceIte, List.append_nil, coeffOf_append]
        rw [h3head, hlhs9, hlhs11, hhead_c, hab]
        omega
      · have hab : aCount k = bCount k + 1 := by unfold aCount bCount; omega
        have h1_tail : listOfNat (aCount k) (fun t => (1, sub_ZBC_stepL k t)) =
            listOfNat (bCount k) (fun t => (1, sub_ZBC_stepL k t)) ++ [(1, sub_3456B k)] := by
          rw [hab, listOfNat_succ, hstepL_odd hev]
        rw [h1_tail]
        simp only [hev, ↓reduceIte, coeffOf_append]
        rw [h3head, hlhs9, hlhs11, hhead_c, hc_single subsetEqBool 1 (sub_345B k) [(1, sub_3456B k)] X]
        omega
  have hCoeffR : ∀ X : Fin (6 + k + 1) → Bool,
      coeffOf subsetEqBool (rawTermsR k) X =
        coeffOf subsetEqBool (closedFormTermsR k ++ oddCancelTerms k) X := by
    intro X
    have hCapRList : listOfFin 20 (fun r => (1, wireCapR k r)) =
        [(1, sub_2A k), (1, sub_14 k), (1, sub_14 k), (1, sub_15 k), (1, sub_16 k),
         (1, sub_16 k), (1, sub_34B k), (1, sub_34B k), (1, sub_35B k), (1, sub_36B k),
         (1, sub_45 k), (1, sub_45 k), (1, sub_46 k), (1, sub_256A k), (1, sub_1345B k),
         (1, sub_1345B k), (1, sub_1346B k), (1, sub_3456B k), (1, sub_12456A k), (1, sub_12456A k)] := by
      rw [hlf20]
      rw [show wireCapR k (mkFin0 19 0)  = sub_2A k from funext (fun p => (hCapRPt p).1),
          show wireCapR k (mkFin0 19 1)  = sub_14 k from funext (fun p => (hCapRPt p).2.1),
          show wireCapR k (mkFin0 19 2)  = sub_14 k from funext (fun p => (hCapRPt p).2.2.1),
          show wireCapR k (mkFin0 19 3)  = sub_15 k from funext (fun p => (hCapRPt p).2.2.2.1),
          show wireCapR k (mkFin0 19 4)  = sub_16 k from funext (fun p => (hCapRPt p).2.2.2.2.1),
          show wireCapR k (mkFin0 19 5)  = sub_16 k from funext (fun p => (hCapRPt p).2.2.2.2.2.1),
          show wireCapR k (mkFin0 19 6)  = sub_34B k from funext (fun p => (hCapRPt p).2.2.2.2.2.2.1),
          show wireCapR k (mkFin0 19 7)  = sub_34B k from funext (fun p => (hCapRPt p).2.2.2.2.2.2.2.1),
          show wireCapR k (mkFin0 19 8)  = sub_35B k from funext (fun p => (hCapRPt p).2.2.2.2.2.2.2.2.1),
          show wireCapR k (mkFin0 19 9)  = sub_36B k from funext (fun p => (hCapRPt p).2.2.2.2.2.2.2.2.2.1),
          show wireCapR k (mkFin0 19 10) = sub_45 k from funext (fun p => (hCapRPt p).2.2.2.2.2.2.2.2.2.2.1),
          show wireCapR k (mkFin0 19 11) = sub_45 k from funext (fun p => (hCapRPt p).2.2.2.2.2.2.2.2.2.2.2.1),
          show wireCapR k (mkFin0 19 12) = sub_46 k from funext (fun p => (hCapRPt p).2.2.2.2.2.2.2.2.2.2.2.2.1),
          show wireCapR k (mkFin0 19 13) = sub_256A k from funext (fun p => (hCapRPt p).2.2.2.2.2.2.2.2.2.2.2.2.2.1),
          show wireCapR k (mkFin0 19 14) = sub_1345B k from funext (fun p => (hCapRPt p).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1),
          show wireCapR k (mkFin0 19 15) = sub_1345B k from funext (fun p => (hCapRPt p).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1),
          show wireCapR k (mkFin0 19 16) = sub_1346B k from funext (fun p => (hCapRPt p).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1),
          show wireCapR k (mkFin0 19 17) = sub_3456B k from funext (fun p => (hCapRPt p).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1),
          show wireCapR k (mkFin0 19 18) = sub_12456A k from funext (fun p => (hCapRPt p).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1),
          show wireCapR k (mkFin0 19 19) = sub_12456A k from funext (fun p => (hCapRPt p).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)]
    have hStepR0 : listOfFin (familySteps k) (fun t => (1, wireStepR k t (mkFin0 1 0))) =
        listOfNat (aCount k) (fun t => (1, sub_ZB_stepR k t)) := by
      unfold listOfNat; rw [aCount_eq_familySteps]
      apply listOfFin_congr; intro t; exact congrArg (1, ·) (funext (fun p => (hStepPt t p).2.2.1))
    have hStepR1 : listOfFin (familySteps k) (fun t => (1, wireStepR k t (mkFin0 1 1))) =
        listOfNat (aCount k) (fun t => (1, sub_ZBC_stepR k t)) := by
      unfold listOfNat; rw [aCount_eq_familySteps]
      apply listOfFin_congr; intro t; exact congrArg (1, ·) (funext (fun p => (hStepPt t p).2.2.2))
    unfold rawTermsR closedFormTermsR oddCancelTerms
    rw [hiR, hCapRList, hStepR0, hStepR1]
    have hCapMerge := h20capR subsetEqBool
      (sub_2A k) (sub_14 k) (sub_15 k) (sub_16 k) (sub_34B k) (sub_35B k) (sub_36B k)
      (sub_45 k) (sub_46 k) (sub_256A k) (sub_1345B k) (sub_1346B k) (sub_3456B k) (sub_12456A k) X
    have hp45_17 := hc_single subsetEqBool 2 (sub_45 k) [(1, sub_3456B k)] X
    by_cases hk0 : k = 0
    · subst hk0
      have ha0 : aCount 0 = 0 := rfl
      have hb0 : bCount 0 = 0 := rfl
      rw [hZ0_0, ha0, hb0]
      simp only [listOfNat_zero, ↓reduceIte, List.append_nil, coeffOf_append]
      rw [hCapMerge, hp45_17]
      have hm45 := hm12_gen subsetEqBool (sub_45 0) X
      omega
    · have hp45_Z0 := hc_single subsetEqBool 2 (sub_45 k) [(1, sub_Z0 k)] X
      by_cases hev : k % 2 = 0
      · have hab : aCount k = bCount k := by unfold aCount bCount; omega
        simp only [hk0, hev, ↓reduceIte, List.append_nil, coeffOf_append]
        rw [hCapMerge, hp45_17, hp45_Z0, hab]
        omega
      · have hab : aCount k = bCount k + 1 := by unfold aCount bCount; omega
        have h0_tail : listOfNat (aCount k) (fun t => (1, sub_ZB_stepR k t)) =
            listOfNat (bCount k) (fun t => (1, sub_ZB_stepR k t)) ++ [(1, sub_345B k)] := by
          rw [hab, listOfNat_succ, hstepR_odd hev]
        rw [h0_tail]
        simp only [hk0, hev, ↓reduceIte, coeffOf_append]
        have hpair := hc_single subsetEqBool 1 (sub_345B k) [(1, sub_3456B k)] X
        have hnil : coeffOf subsetEqBool ([] : List (Nat × (Fin (6 + k + 1) → Bool))) X = 0 := rfl
        rw [hCapMerge, hp45_17, hp45_Z0, hpair]
        try rw [hnil]
        omega
  constructor
  · rw [hrawL,
        evalWeightedTerms_eq_of_coeffOf_eq subsetEqBool subsetEqBool_eq_true_iff S
          (rawTermsL k) (closedFormTermsL k ++ oddCancelTerms k) hCoeffL,
        evalWeightedTerms_append]
    rfl
  · rw [hrawR,
        evalWeightedTerms_eq_of_coeffOf_eq subsetEqBool subsetEqBool_eq_true_iff S
          (rawTermsR k) (closedFormTermsR k ++ oddCancelTerms k) hCoeffR,
        evalWeightedTerms_append]
    rfl

/-- Equivalence between the raw transducer wire inequality and the net-cancelled closed-form
    subset inequality on ANY function `S : (Fin (6 + k + 1) → Bool) → W` in ANY
    `OrderedWeightMonoid W`. -/
theorem closedForm_le_iff_rawTransducer_le {W : Type u} [inst : OrderedWeightMonoid W]
    (k : Nat) (S : (Fin (6 + k + 1) → Bool) → W) :
    closedFormRHS k S ≤ closedFormLHS k S ↔ rawTransducerRHS k S ≤ rawTransducerLHS k S := by
  rcases rawTransducer_eq_closedForm_plus_oddCancel k S with ⟨hL, hR⟩
  rw [hL, hR]
  constructor
  · intro h
    exact owm_add_le_add h (owm_le_refl _)
  · intro h
    exact inst.le_of_add_le_add_right h

/-- `F_{6+k}` holds for `minCutEntropy` on every graph with non-negative weights in any `OrderedWeightMonoid W`. -/
theorem family_valid_region
    {W : Type u} [OrderedWeightMonoid W]
    (k : Nat) {V : Nat}
    (edges : List (Fin V × Fin V × W))
    (hw : ∀ e ∈ edges, (0 : W) ≤ e.2.2)
    (bdyRegion : Fin V → Option (Fin (6 + k + 1))) :
    closedFormRHS k (minCutEntropy edges bdyRegion) ≤
      closedFormLHS k (minCutEntropy edges bdyRegion) :=
  (closedForm_le_iff_rawTransducer_le k (minCutEntropy edges bdyRegion)).mpr
    (transducer_minCutEntropy_inequality k edges hw bdyRegion)

/-- Specialization of `family_valid_region` to injective single-terminal boundary embeddings. -/
theorem family_valid_terminal
    {W : Type u} [OrderedWeightMonoid W]
    (k : Nat) {V : Nat}
    (edges : List (Fin V × Fin V × W))
    (hw : ∀ e ∈ edges, (0 : W) ≤ e.2.2)
    {bdy : Fin (6 + k + 1) → Fin V}
    (hbdy : Function.Injective bdy) :
    ValidBdyRegion (terminalToRegion bdy) ∧
    closedFormRHS k (minCutEntropyTerminal edges bdy) ≤
      closedFormLHS k (minCutEntropyTerminal edges bdy) :=
  ⟨fun p => ⟨bdy p, (terminalToRegion_eq_some_iff hbdy (bdy p) p).mpr rfl⟩,
   family_valid_region k edges hw (terminalToRegion bdy)⟩

/-! ### All-`k` Net Coefficients, Pairwise Distinctness, & LHS/RHS Disjointness -/

/-- Closed-form LHS coefficient of subset `X` in `F_{6+k}`. -/
def lhsCoeff (k : Nat) (X : Fin (6 + k + 1) → Bool) : Nat :=
  coeffOf subsetEqBool (closedFormTermsL k) X

/-- Closed-form RHS coefficient of subset `X` in `F_{6+k}`. -/
def rhsCoeff (k : Nat) (X : Fin (6 + k + 1) → Bool) : Nat :=
  coeffOf subsetEqBool (closedFormTermsR k) X

/-- Signed net coefficient `lhsCoeff k X - rhsCoeff k X` of subset `X` in `F_{6+k}`. -/
def netCoeff (k : Nat) (X : Fin (6 + k + 1) → Bool) : Int :=
  Int.ofNat (lhsCoeff k X) - Int.ofNat (rhsCoeff k X)

/-- Recursive predicate asserting all subset keys in `L : List (Nat × α)` are pairwise distinct. -/
def PairwiseDistinctKeys {α : Type} (L : List (Nat × α)) : Prop :=
  List.rec True (fun p tl ih => (∀ q ∈ tl, p.2 ≠ q.2) ∧ ih) L

private def fin6In (k : Nat) (i : Fin 6) : Fin (6 + k + 1) :=
  ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_trans (Nat.le_add_right 6 k) (Nat.le_succ (6 + k)))⟩

/-- 6-bit base projection code on `{0, 1, 2, 3, 4, 5}` used to separate closed-form subset classes. -/
def base6Code (k : Nat) (X : Fin (6 + k + 1) → Bool) : Nat :=
  (if X (fin6In k (mkFin0 5 0)) then 32 else 0) +
  (if X (fin6In k (mkFin0 5 1)) then 16 else 0) +
  (if X (fin6In k (mkFin0 5 2)) then 8 else 0) +
  (if X (fin6In k (mkFin0 5 3)) then 4 else 0) +
  (if X (fin6In k (mkFin0 5 4)) then 2 else 0) +
  (if X (fin6In k (mkFin0 5 5)) then 1 else 0)

private def noDupNat : List Nat → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && noDupNat xs

private def aParty (k s : Nat) (hs : s < aCount k) : Fin (6 + k + 1) :=
  ⟨6 + 2 * s, by unfold aCount at hs; omega⟩

private def bParty (k t : Nat) (ht : t < bCount k) : Fin (6 + k + 1) :=
  ⟨7 + 2 * t, by unfold bCount at ht; omega⟩

private theorem eval_on_aParty (k s : Nat) (hs : s < aCount k) (r : Nat) :
    inBAll k (aParty k s hs) = false ∧
    inBPre k r (aParty k s hs) = false ∧
    inZRem k r (aParty k s hs) = decide (r ≤ s) ∧
    sub_345B k (aParty k s hs) = false ∧
    sub_3456B k (aParty k s hs) = false ∧
    sub_ZB_diag k r (aParty k s hs) = decide (r ≤ s) ∧
    sub_ZB_stepR k r (aParty k s hs) = decide (r + 1 ≤ s) ∧
    sub_ZBC_stepR k r (aParty k s hs) = decide (r ≤ s) ∧
    sub_ZBC_stepL k r (aParty k s hs) = decide (r + 1 ≤ s) := by
  have ha : (6 + 2 * s < 6 + k) ∧ (6 ≤ 6 + 2 * s) ∧
      (6 + 2 * s ≠ 2) ∧ (6 + 2 * s ≠ 3) ∧ (6 + 2 * s ≠ 4) ∧ (6 + 2 * s ≠ 5) := by
    unfold aCount at hs; omega
  rcases ha with ⟨hlt, hge, h2, h3, h4, h5⟩
  unfold aParty sub_345B sub_3456B sub_ZB_diag sub_ZB_stepR sub_ZBC_stepR sub_ZBC_stepL
         inBAll inBPre inZRem
  dsimp only
  simp [hlt, hge, beq_false_of_ne h2, beq_false_of_ne h3, beq_false_of_ne h4, beq_false_of_ne h5]

private theorem eval_on_bParty (k t : Nat) (ht : t < bCount k) (r : Nat) :
    inBAll k (bParty k t ht) = true ∧
    inZRem k r (bParty k t ht) = false ∧
    inBPre k r (bParty k t ht) = decide (t < r) ∧
    sub_345B k (bParty k t ht) = true ∧
    sub_3456B k (bParty k t ht) = true ∧
    sub_ZB_diag k r (bParty k t ht) = decide (t < r) ∧
    sub_ZB_stepR k r (bParty k t ht) = decide (t < r) ∧
    sub_ZBC_stepR k r (bParty k t ht) = decide (t < r) ∧
    sub_ZBC_stepL k r (bParty k t ht) = decide (t < r) := by
  have hb : (7 + 2 * t < 6 + k) ∧ (6 ≤ 7 + 2 * t) ∧ (((7 + 2 * t) - 6) % 2 = 1) ∧
      (7 + 2 * t ≠ 2) ∧ (7 + 2 * t ≠ 3) ∧ (7 + 2 * t ≠ 4) ∧ (7 + 2 * t ≠ 5) := by
    unfold bCount at ht; omega
  rcases hb with ⟨hlt, hge, hodd, h2, h3, h4, h5⟩
  unfold bParty sub_345B sub_3456B sub_ZB_diag sub_ZB_stepR sub_ZBC_stepR sub_ZBC_stepL
         inBAll inBPre inZRem
  dsimp only
  simp [hlt, hge, hodd, beq_false_of_ne h2, beq_false_of_ne h3, beq_false_of_ne h4, beq_false_of_ne h5]

/-- Subsets within `closedFormTermsL k` and `closedFormTermsR k` are pairwise distinct and the two lists are disjoint. -/
theorem closedForm_distinct_and_disjoint (k : Nat) :
    PairwiseDistinctKeys (closedFormTermsL k) ∧
    PairwiseDistinctKeys (closedFormTermsR k) ∧
    (∀ a ∈ closedFormTermsL k, ∀ b ∈ closedFormTermsR k, a.2 ≠ b.2) := by
  have ne_of_code : ∀ {X Y : Fin (6 + k + 1) → Bool}, base6Code k X ≠ base6Code k Y → X ≠ Y :=
    fun hne h => by subst h; exact hne rfl
  have pw_append : ∀ {α : Type} {L1 L2 : List (Nat × α)},
      PairwiseDistinctKeys L1 → PairwiseDistinctKeys L2 →
      (∀ a ∈ L1, ∀ b ∈ L2, a.2 ≠ b.2) → PairwiseDistinctKeys (L1 ++ L2) := by
    intro α L1 L2 h1 h2 hdisj
    induction L1 with
    | nil => exact h2
    | cons p tl ih =>
      rcases h1 with ⟨hhead, htl⟩
      refine ⟨?_, ih htl (fun a ha b hb => hdisj a (.tail p ha) b hb)⟩
      intro q hq
      rcases List.mem_append.mp hq with hq1 | hq2
      · exact hhead q hq1
      · exact hdisj p (.head tl) q hq2
  have disj_of_pw : ∀ {α : Type} {L1 L2 : List (Nat × α)},
      PairwiseDistinctKeys (L1 ++ L2) → ∀ a ∈ L1, ∀ b ∈ L2, a.2 ≠ b.2 := by
    intro α L1 L2 h
    induction L1 with
    | nil => intro a ha; cases ha
    | cons hd tl ih =>
      rcases h with ⟨hhead, htl⟩
      intro a ha b hb
      rcases List.mem_cons.mp ha with rfl | ha'
      · exact hhead b (List.mem_append_right tl hb)
      · exact ih htl a ha' b hb
  have pw_nodup : ∀ (L : List (Nat × (Fin (6 + k + 1) → Bool))),
      noDupNat (L.map (fun e => base6Code k e.2)) = true → PairwiseDistinctKeys L := by
    have hcont : ∀ {x : Nat} {xs : List Nat}, x ∈ xs → xs.contains x = true := by
      intro x xs h
      induction xs with
      | nil => cases h
      | cons y ys ih =>
        simp only [List.contains]
        rcases List.mem_cons.mp h with rfl | htl
        · simp [List.elem]
        · simp only [List.elem]
          cases (x == y)
          · exact ih htl
          · rfl
    intro L hnd
    induction L with
    | nil => exact trivial
    | cons hd tl ih =>
      simp only [List.map, noDupNat, Bool.and_eq_true, Bool.not_eq_true'] at hnd
      refine ⟨?_, ih hnd.2⟩
      intro q hq heq
      have hmem : base6Code k q.2 ∈ tl.map (fun e => base6Code k e.2) :=
        List.mem_map.mpr ⟨q, hq, rfl⟩
      rw [← heq] at hmem
      rw [hcont hmem] at hnd
      cases hnd.1
  have pw_listOfNat : ∀ (n : Nat) (f : Nat → Nat × (Fin (6 + k + 1) → Bool)),
      (∀ i j, i < n → j < n → i ≠ j → (f i).2 ≠ (f j).2) →
      PairwiseDistinctKeys (listOfNat n f) := by
    intro n f hinj
    induction n with
    | zero => exact trivial
    | succ n ih =>
      rw [listOfNat_succ]
      refine pw_append (ih (fun i j hi hj hne => hinj i j (Nat.lt_succ_of_lt hi) (Nat.lt_succ_of_lt hj) hne))
        ⟨(fun _ h => nomatch h), trivial⟩ ?_
      intro a ha b hb
      rcases mem_listOfNat_iff.mp ha with ⟨i, hi, rfl⟩
      rcases List.mem_singleton.mp hb with rfl
      exact hinj i n (Nat.lt_succ_of_lt hi) (Nat.lt_succ_self n) (Nat.ne_of_lt hi)
  have c14_1 : ∀ s, s < aCount k → sub_345B k ≠ sub_ZB_diag k s := by
    intro s hs heq
    have h := congrFun heq (aParty k s hs)
    rw [(eval_on_aParty k s hs s).2.2.2.1, (eval_on_aParty k s hs s).2.2.2.2.2.1] at h
    simp at h
  have c14_2 : ∀ t, t < bCount k → sub_345B k ≠ sub_ZB_stepR k t := by
    intro t ht heq
    have h := congrFun heq (bParty k t ht)
    rw [(eval_on_bParty k t ht t).2.2.2.1, (eval_on_bParty k t ht t).2.2.2.2.2.2.1] at h
    simp at h
  have c14_3 : ∀ s1 s2, s1 < aCount k → s2 < aCount k → s1 ≠ s2 → sub_ZB_diag k s1 ≠ sub_ZB_diag k s2 := by
    intro s1 s2 h1 h2 hne heq
    by_cases hlt : s1 < s2
    · have h := congrFun heq (aParty k s1 h1)
      rw [(eval_on_aParty k s1 h1 s1).2.2.2.2.2.1, (eval_on_aParty k s1 h1 s2).2.2.2.2.2.1] at h
      have hns : ¬ (s2 ≤ s1) := Nat.not_le_of_gt hlt
      simp [hns] at h
    · have h := congrFun heq (aParty k s2 h2)
      rw [(eval_on_aParty k s2 h2 s1).2.2.2.2.2.1, (eval_on_aParty k s2 h2 s2).2.2.2.2.2.1] at h
      have hns : ¬ (s1 ≤ s2) := fun hle => hlt (Nat.lt_of_le_of_ne hle hne)
      simp [hns] at h
  have c14_4 : ∀ t1 t2, t1 < bCount k → t2 < bCount k → t1 ≠ t2 → sub_ZB_stepR k t1 ≠ sub_ZB_stepR k t2 := by
    intro t1 t2 h1 h2 hne heq
    by_cases hlt : t1 < t2
    · have h := congrFun heq (bParty k t1 h1)
      rw [(eval_on_bParty k t1 h1 t1).2.2.2.2.2.2.1, (eval_on_bParty k t1 h1 t2).2.2.2.2.2.2.1] at h
      simp [hlt] at h
    · have hlt2 : t2 < t1 := Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt) hne.symm
      have h := congrFun heq (bParty k t2 h2)
      rw [(eval_on_bParty k t2 h2 t1).2.2.2.2.2.2.1, (eval_on_bParty k t2 h2 t2).2.2.2.2.2.2.1] at h
      simp [hlt2] at h
  have c14_5 : ∀ s t, s < aCount k → t < bCount k → sub_ZB_diag k s ≠ sub_ZB_stepR k t := by
    intro s t hs ht heq
    by_cases hle : s ≤ t
    · have h := congrFun heq (aParty k s hs)
      rw [(eval_on_aParty k s hs s).2.2.2.2.2.1, (eval_on_aParty k s hs t).2.2.2.2.2.2.1] at h
      have hns : ¬ (t + 1 ≤ s) := Nat.not_le_of_gt (Nat.lt_succ_of_le hle)
      simp [hns] at h
    · have hgt : t < s := Nat.gt_of_not_le hle
      have h := congrFun heq (bParty k t ht)
      rw [(eval_on_bParty k t ht s).2.2.2.2.2.1, (eval_on_bParty k t ht t).2.2.2.2.2.2.1] at h
      simp [hgt] at h
  have c15_1 : ∀ s, s < aCount k → sub_3456B k ≠ sub_ZBC_stepR k s := by
    intro s hs heq
    have h := congrFun heq (aParty k s hs)
    rw [(eval_on_aParty k s hs s).2.2.2.2.1, (eval_on_aParty k s hs s).2.2.2.2.2.2.2.1] at h
    simp at h
  have c15_2 : ∀ t, t < bCount k → sub_3456B k ≠ sub_ZBC_stepL k t := by
    intro t ht heq
    have h := congrFun heq (bParty k t ht)
    rw [(eval_on_bParty k t ht t).2.2.2.2.1, (eval_on_bParty k t ht t).2.2.2.2.2.2.2.2] at h
    simp at h
  have c15_3 : ∀ s1 s2, s1 < aCount k → s2 < aCount k → s1 ≠ s2 → sub_ZBC_stepR k s1 ≠ sub_ZBC_stepR k s2 := by
    intro s1 s2 h1 h2 hne heq
    by_cases hlt : s1 < s2
    · have h := congrFun heq (aParty k s1 h1)
      rw [(eval_on_aParty k s1 h1 s1).2.2.2.2.2.2.2.1, (eval_on_aParty k s1 h1 s2).2.2.2.2.2.2.2.1] at h
      have hns : ¬ (s2 ≤ s1) := Nat.not_le_of_gt hlt
      simp [hns] at h
    · have h := congrFun heq (aParty k s2 h2)
      rw [(eval_on_aParty k s2 h2 s1).2.2.2.2.2.2.2.1, (eval_on_aParty k s2 h2 s2).2.2.2.2.2.2.2.1] at h
      have hns : ¬ (s1 ≤ s2) := fun hle => hlt (Nat.lt_of_le_of_ne hle hne)
      simp [hns] at h
  have c15_4 : ∀ t1 t2, t1 < bCount k → t2 < bCount k → t1 ≠ t2 → sub_ZBC_stepL k t1 ≠ sub_ZBC_stepL k t2 := by
    intro t1 t2 h1 h2 hne heq
    by_cases hlt : t1 < t2
    · have h := congrFun heq (bParty k t1 h1)
      rw [(eval_on_bParty k t1 h1 t1).2.2.2.2.2.2.2.2, (eval_on_bParty k t1 h1 t2).2.2.2.2.2.2.2.2] at h
      simp [hlt] at h
    · have hlt2 : t2 < t1 := Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt) hne.symm
      have h := congrFun heq (bParty k t2 h2)
      rw [(eval_on_bParty k t2 h2 t1).2.2.2.2.2.2.2.2, (eval_on_bParty k t2 h2 t2).2.2.2.2.2.2.2.2] at h
      simp [hlt2] at h
  have c15_5 : ∀ s t, s < aCount k → t < bCount k → sub_ZBC_stepR k s ≠ sub_ZBC_stepL k t := by
    intro s t hs ht heq
    by_cases hle : s ≤ t
    · have h := congrFun heq (aParty k s hs)
      rw [(eval_on_aParty k s hs s).2.2.2.2.2.2.2.1, (eval_on_aParty k s hs t).2.2.2.2.2.2.2.2] at h
      have hns : ¬ (t + 1 ≤ s) := Nat.not_le_of_gt (Nat.lt_succ_of_le hle)
      simp [hns] at h
    · have hgt : t < s := Nat.gt_of_not_le hle
      have h := congrFun heq (bParty k t ht)
      rw [(eval_on_bParty k t ht s).2.2.2.2.2.2.2.1, (eval_on_bParty k t ht t).2.2.2.2.2.2.2.2] at h
      simp [hgt] at h
  let fixedL10 : List (Nat × (Fin (6 + k + 1) → Bool)) :=
    [(2, sub_134B k), (1, sub_136B k), (3, sub_145 k), (2, sub_146 k), (1, sub_246A k),
     (1, sub_346B k), (1, sub_356B k), (2, sub_1256A k), (1, sub_245A k), (1, sub_Z0C k)]
  let fixedR12 : List (Nat × (Fin (6 + k + 1) → Bool)) :=
    [(1, sub_2A k), (2, sub_14 k), (1, sub_15 k), (2, sub_16 k), (2, sub_34B k),
     (1, sub_35B k), (1, sub_36B k), (1, sub_46 k), (1, sub_256A k), (2, sub_1345B k),
     (1, sub_1346B k), (2, sub_12456A k)]
  have h22_codes : ((fixedL10 ++ fixedR12).map (fun e => base6Code k e.2)) =
      [44, 41, 38, 37, 21, 13, 11, 51, 22, 7, 16, 36, 34, 33, 12, 10, 9, 5, 19, 46, 45, 55] := rfl
  have h22_facts :
      noDupNat [44, 41, 38, 37, 21, 13, 11, 51, 22, 7, 16, 36, 34, 33, 12, 10, 9, 5, 19, 46, 45, 55] = true ∧
      (∀ c ∈ ([44, 41, 38, 37, 21, 13, 11, 51, 22, 7, 16, 36, 34, 33, 12, 10, 9, 5, 19, 46, 45, 55] : List Nat),
        c ≠ 6 ∧ c ≠ 14 ∧ c ≠ 15) := by decide
  have havoid22 : ∀ {e}, e ∈ fixedL10 ++ fixedR12 →
      base6Code k e.2 ≠ 6 ∧ base6Code k e.2 ≠ 14 ∧ base6Code k e.2 ≠ 15 := by
    intro e he
    have hmem : base6Code k e.2 ∈ (fixedL10 ++ fixedR12).map (fun x => base6Code k x.2) :=
      List.mem_map.mpr ⟨e, he, rfl⟩
    rw [h22_codes] at hmem
    exact h22_facts.2 _ hmem
  have hpw22 : PairwiseDistinctKeys (fixedL10 ++ fixedR12) := by
    apply pw_nodup; rw [h22_codes]; exact h22_facts.1
  have hpwL10 : PairwiseDistinctKeys fixedL10 := by
    apply pw_nodup
    have hm : fixedL10.map (fun e => base6Code k e.2) = [44, 41, 38, 37, 21, 13, 11, 51, 22, 7] := rfl
    rw [hm]; decide
  have hpwR12 : PairwiseDistinctKeys fixedR12 := by
    apply pw_nodup
    have hm : fixedR12.map (fun e => base6Code k e.2) = [16, 36, 34, 33, 12, 10, 9, 5, 19, 46, 45, 55] := rfl
    rw [hm]; decide
  have hdisj22 : ∀ a ∈ fixedL10, ∀ b ∈ fixedR12, a.2 ≠ b.2 := disj_of_pw hpw22
  let grp14L := [(if k % 2 = 0 then 3 else 2, sub_345B k)] ++
                listOfNat (aCount k) (fun s => (1, sub_ZB_diag k s))
  let grp15L := listOfNat (bCount k) (fun t => (1, sub_ZBC_stepL k t))
  let grp6R  := if k = 0 then [(3, sub_45 k)] else [(2, sub_45 k), (1, sub_Z0 k)]
  let grp14R := listOfNat (bCount k) (fun t => (1, sub_ZB_stepR k t))
  let grp15R := listOfNat (aCount k) (fun t => (1, sub_ZBC_stepR k t)) ++
                (if k % 2 = 0 then [(1, sub_3456B k)] else [])
  have hcode14L : ∀ e ∈ grp14L, base6Code k e.2 = 14 := by
    intro e he; rcases List.mem_append.mp he with h1 | h2
    · rcases List.mem_singleton.mp h1 with rfl; rfl
    · rcases mem_listOfNat_iff.mp h2 with ⟨_, _, rfl⟩; rfl
  have hcode15L : ∀ e ∈ grp15L, base6Code k e.2 = 15 := by
    intro e he; rcases mem_listOfNat_iff.mp he with ⟨_, _, rfl⟩; rfl
  have hcode6R : ∀ e ∈ grp6R, base6Code k e.2 = 6 := by
    intro e he; dsimp only [grp6R] at he
    by_cases hk0 : k = 0
    · simp only [hk0, ↓reduceIte, List.mem_singleton] at he; subst he; rfl
    · simp only [hk0, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl <;> rfl
  have hcode14R : ∀ e ∈ grp14R, base6Code k e.2 = 14 := by
    intro e he; rcases mem_listOfNat_iff.mp he with ⟨_, _, rfl⟩; rfl
  have hcode15R : ∀ e ∈ grp15R, base6Code k e.2 = 15 := by
    intro e he; rcases List.mem_append.mp he with h1 | h2
    · rcases mem_listOfNat_iff.mp h1 with ⟨_, _, rfl⟩; rfl
    · by_cases hev : k % 2 = 0
      · simp only [hev, ↓reduceIte, List.mem_singleton] at h2; subst h2; rfl
      · simp [hev] at h2
  have hpw14L : PairwiseDistinctKeys grp14L := by
    refine pw_append ⟨(fun _ h => nomatch h), trivial⟩ (pw_listOfNat (aCount k) _ c14_3) ?_
    intro a ha b hb; rcases List.mem_singleton.mp ha with rfl
    rcases mem_listOfNat_iff.mp hb with ⟨s, hs, rfl⟩; exact c14_1 s hs
  have hpw15L : PairwiseDistinctKeys grp15L := pw_listOfNat (bCount k) _ c15_4
  have hpw6R : PairwiseDistinctKeys grp6R := by
    dsimp only [grp6R]
    by_cases hk0 : k = 0
    · simp only [hk0, ↓reduceIte]; exact ⟨(fun _ h => nomatch h), trivial⟩
    · simp only [hk0, ↓reduceIte]
      refine ⟨?_, ⟨(fun _ h => nomatch h), trivial⟩⟩
      intro q hq; rcases List.mem_singleton.mp hq with rfl
      have hs0 : 0 < aCount k := by unfold aCount; omega
      intro heq
      have hv := congrFun heq (aParty k 0 hs0)
      dsimp only at hv
      have hz : sub_Z0 k (aParty k 0 hs0) = true := by
        unfold sub_Z0; rw [(eval_on_aParty k 0 hs0 0).2.2.1]; rfl
      have h45 : sub_45 k (aParty k 0 hs0) = false := rfl
      rw [h45, hz] at hv; cases hv
  have hpw14R : PairwiseDistinctKeys grp14R := pw_listOfNat (bCount k) _ c14_4
  have hpw15R : PairwiseDistinctKeys grp15R := by
    refine pw_append (pw_listOfNat (aCount k) _ c15_3)
      (by by_cases hev : k % 2 = 0
          · simp only [hev, ↓reduceIte]; exact ⟨(fun _ h => nomatch h), trivial⟩
          · simp only [hev, ↓reduceIte]; exact trivial) ?_
    intro a ha b hb; rcases mem_listOfNat_iff.mp ha with ⟨s, hs, rfl⟩
    by_cases hev : k % 2 = 0
    · simp only [hev, ↓reduceIte, List.mem_singleton] at hb; subst hb; exact (c15_1 s hs).symm
    · simp [hev] at hb
  have hcfL_eq : closedFormTermsL k = fixedL10 ++ (grp14L ++ grp15L) := by
    unfold closedFormTermsL; simp [fixedL10, grp14L, grp15L]
  have hcfR_eq : closedFormTermsR k = fixedR12 ++ (grp6R ++ (grp14R ++ grp15R)) := by
    unfold closedFormTermsR; simp [fixedR12, grp6R, grp14R, grp15R, List.append_assoc]
  refine ⟨?_, ?_, ?_⟩
  · rw [hcfL_eq]
    refine pw_append hpwL10 (pw_append hpw14L hpw15L ?_) ?_
    · intro a ha b hb; apply ne_of_code; rw [hcode14L a ha, hcode15L b hb]; decide
    · intro a ha b hb; have hav := havoid22 (List.mem_append_left _ ha)
      apply ne_of_code
      rcases List.mem_append.mp hb with hb14 | hb15
      · rw [hcode14L b hb14]; exact hav.2.1
      · rw [hcode15L b hb15]; exact hav.2.2
  · rw [hcfR_eq]
    refine pw_append hpwR12 (pw_append hpw6R (pw_append hpw14R hpw15R ?_) ?_) ?_
    · intro a ha b hb; apply ne_of_code; rw [hcode14R a ha, hcode15R b hb]; decide
    · intro a ha b hb; apply ne_of_code; rw [hcode6R a ha]
      rcases List.mem_append.mp hb with hb14 | hb15
      · rw [hcode14R b hb14]; decide
      · rw [hcode15R b hb15]; decide
    · intro a ha b hb; have hav := havoid22 (List.mem_append_right _ ha)
      apply ne_of_code
      rcases List.mem_append.mp hb with hb6 | hb1415
      · rw [hcode6R b hb6]; exact hav.1
      · rcases List.mem_append.mp hb1415 with hb14 | hb15
        · rw [hcode14R b hb14]; exact hav.2.1
        · rw [hcode15R b hb15]; exact hav.2.2
  · rw [hcfL_eq, hcfR_eq]
    intro a ha b hb
    rcases List.mem_append.mp ha with ha10 | ha1415
    · rcases List.mem_append.mp hb with hb12 | hb61415
      · exact hdisj22 a ha10 b hb12
      · have hav := havoid22 (List.mem_append_left _ ha10)
        apply ne_of_code
        rcases List.mem_append.mp hb61415 with hb6 | hb1415
        · rw [hcode6R b hb6]; exact hav.1
        · rcases List.mem_append.mp hb1415 with hb14 | hb15
          · rw [hcode14R b hb14]; exact hav.2.1
          · rw [hcode15R b hb15]; exact hav.2.2
    · rcases List.mem_append.mp hb with hb12 | hb61415
      · have hbv := havoid22 (List.mem_append_right _ hb12)
        apply ne_of_code
        rcases List.mem_append.mp ha1415 with ha14 | ha15
        · rw [hcode14L a ha14]; exact hbv.2.1.symm
        · rw [hcode15L a ha15]; exact hbv.2.2.symm
      · rcases List.mem_append.mp hb61415 with hb6 | hb1415
        · apply ne_of_code; rw [hcode6R b hb6]
          rcases List.mem_append.mp ha1415 with ha14 | ha15
          · rw [hcode14L a ha14]; decide
          · rw [hcode15L a ha15]; decide
        · rcases List.mem_append.mp ha1415 with ha14 | ha15
          · rcases List.mem_append.mp hb1415 with hb14 | hb15
            · rcases List.mem_append.mp ha14 with ha_top | ha_diag
              · rcases List.mem_singleton.mp ha_top with rfl
                rcases mem_listOfNat_iff.mp hb14 with ⟨t, ht, rfl⟩; exact c14_2 t ht
              · rcases mem_listOfNat_iff.mp ha_diag with ⟨s, hs, rfl⟩
                rcases mem_listOfNat_iff.mp hb14 with ⟨t, ht, rfl⟩; exact c14_5 s t hs ht
            · apply ne_of_code; rw [hcode14L a ha14, hcode15R b hb15]; decide
          · rcases List.mem_append.mp hb1415 with hb14 | hb15
            · apply ne_of_code; rw [hcode15L a ha15, hcode14R b hb14]; decide
            · rcases mem_listOfNat_iff.mp ha15 with ⟨t, ht, rfl⟩
              rcases List.mem_append.mp hb15 with hb_step | hb_cap
              · rcases mem_listOfNat_iff.mp hb_step with ⟨s, hs, rfl⟩; exact (c15_5 s t hs ht).symm
              · by_cases hev : k % 2 = 0
                · simp only [hev, ↓reduceIte, List.mem_singleton] at hb_cap; subst hb_cap
                  exact (c15_2 t ht).symm
                · simp [hev] at hb_cap

/-! ### Ground-instance equalities (`k = 0, 1, 2, 3`) matching `data/family_coefficients.json` -/

/-- Generate all sorted `r`-element combinations from `xs : List Nat` in canonical lexicographic order. -/
def combinations : Nat → List Nat → List (List Nat)
  | 0, _ => [[]]
  | _ + 1, [] => []
  | r + 1, x :: xs => (combinations r xs).map (x :: ·) ++ combinations (r + 1) xs

/-- Non-empty subsets of `{1, ..., N}` ordered by size and then lexicographically, matching `data/family_coefficients.json`. -/
def canonicalNonEmptySubsets (N : Nat) : List (List Nat) :=
  let univ := (List.range N).map (· + 1)
  univ.flatMap (fun r => combinations r univ)

/-- Convert a 1-indexed physical party list `sub ⊆ {1, ..., 6 + k}` into `Fin (6 + k + 1) → Bool`
    (with purifier `6 + k` assigned `false`). -/
def subsetOf1Indexed (k : Nat) (sub : List Nat) (p : Fin (6 + k + 1)) : Bool :=
  sub.contains (p.val + 1)

/-- Canonical `2^(6+k) - 1`-element signed net-coefficient vector generated directly from
    `closedFormTermsL k` and `closedFormTermsR k`. -/
def closedFormCoeffs (k : Nat) : List Int :=
  (canonicalNonEmptySubsets (6 + k)).map (fun sub => netCoeff k (subsetOf1Indexed k sub))

private def coeffOfMask (L : List (Nat × Nat)) (m : Nat) : Nat :=
  L.foldr (fun p acc => (if p.2 == m then p.1 else 0) + acc) 0

private def closedFormCoeffsFast (k : Nat) : List Int :=
  let maskL := (closedFormTermsL k).map (fun e => (e.1, (encodeBits (6 + k + 1) e.2).val))
  let maskR := (closedFormTermsR k).map (fun e => (e.1, (encodeBits (6 + k + 1) e.2).val))
  (canonicalNonEmptySubsets (6 + k)).map (fun sub =>
    let xm := (encodeBits (6 + k + 1) (subsetOf1Indexed k sub)).val
    Int.ofNat (coeffOfMask maskL xm) - Int.ofNat (coeffOfMask maskR xm))

private theorem closedFormCoeffs_eq_fast (k : Nat) :
    closedFormCoeffs k = closedFormCoeffsFast k := by
  have subsetEqBool_eq_true_iff {P : Nat} (X Y : Fin P → Bool) :
      subsetEqBool X Y = true ↔ X = Y := by
    have allFin_eq_true_iff {n : Nat} {f : Fin n → Bool} :
        allFin n f = true ↔ ∀ i : Fin n, f i = true := by
      induction n with
      | zero =>
        simp only [allFin, true_iff]
        intro i; exact Fin.elim0 i
      | succ n ih =>
        simp only [allFin, Bool.and_eq_true, ih]
        constructor
        · rintro ⟨hinit, hlast⟩ i
          refine Fin.lastCases hlast hinit i
        · intro hall
          exact ⟨fun i => hall i.castSucc, hall (Fin.last n)⟩
    unfold subsetEqBool
    rw [allFin_eq_true_iff]
    constructor
    · intro h; funext p; exact eq_of_beq (h p)
    · intro h p; subst h; exact beq_self_eq_true (X p)
  have hbeq : ∀ {P : Nat} (X Y : Fin P → Bool),
      subsetEqBool X Y = ((encodeBits P X).val == (encodeBits P Y).val) := by
    intro P X Y
    by_cases h : X = Y
    · subst h; rw [(subsetEqBool_eq_true_iff X X).mpr rfl]; simp
    · have hsf : subsetEqBool X Y = false :=
        Bool.eq_false_iff.mpr (fun ht => h ((subsetEqBool_eq_true_iff X Y).mp ht))
      have hef : ((encodeBits P X).val == (encodeBits P Y).val) = false := by
        apply Bool.eq_false_iff.mpr; intro hbeq
        have hfin : encodeBits P X = encodeBits P Y := Fin.ext (eq_of_beq hbeq)
        apply h; funext p
        rw [← bitAt_encodeBits P X p, ← bitAt_encodeBits P Y p, hfin]
      rw [hsf, hef]
  have hmask : ∀ {P : Nat} (L : List (Nat × (Fin P → Bool))) (X : Fin P → Bool),
      coeffOf subsetEqBool L X =
        coeffOfMask (L.map (fun e => (e.1, (encodeBits P e.2).val))) (encodeBits P X).val := by
    intro P L X
    induction L with
    | nil => rfl
    | cons hd tl ih =>
      rcases hd with ⟨c, Y⟩
      change (if subsetEqBool Y X then c else 0) + coeffOf subsetEqBool tl X =
             (if (encodeBits P Y).val == (encodeBits P X).val then c else 0) +
             coeffOfMask (tl.map (fun e => (e.1, (encodeBits P e.2).val))) (encodeBits P X).val
      rw [hbeq, ih]
  unfold closedFormCoeffs closedFormCoeffsFast
  apply List.map_congr_left
  intro sub _
  unfold netCoeff lhsCoeff rhsCoeff
  rw [hmask, hmask]

def coeffsF6 : List Int := [0, -1, 0, 0, 0, 0, 0, 0, -2, -1, -2, 0, 0, 0, 0, -2, -1, -1, -3, -1, 0, 0, 0, 0, 0, 2, 0, 1, 3, 2, 0, 0, 0, 0, 1, 1, -1, 3, 1, 1, 1, 0, 0, 0, 0, 0, 2, -2, -1, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, -2, 0, 0, 0]

def coeffsF7 : List Int := [0, 0, 0, 0, 0, 0, 0, 0, 0, -2, -1, -2, 0, 0, 0, 0, 0, -1, -2, -1, -1, 0, -2, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 1, 0, 3, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 1, 0, 1, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, -1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, -2, 0, 0, 0]

def coeffsF8 : List Int := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, -1, -2, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, -2, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, -2, 0, 0, -1, 0, -1, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, -1, 0, 0, 0, 1, 1, 3, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, -2, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

def coeffsF9 : List Int := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, -1, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, -2, 0, 0, 0, -1, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, -1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, -1, 0, 0, 0, 0, 0, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

/-- Closed-form coefficients at `k = 0` (`N = 6`) equal `coeffsF6` (`data/family_coefficients.json`). -/
theorem closedForm_eq_coeffsF6 :
    (closedFormTermsL 0).length = 11 ∧
    totalTermWeight (closedFormTermsL 0) = 18 ∧
    (closedFormTermsR 0).length = 14 ∧
    totalTermWeight (closedFormTermsR 0) = 21 ∧
    closedFormCoeffs 0 = coeffsF6 := by
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  rw [closedFormCoeffs_eq_fast]
  decide

/-- Closed-form coefficients at `k = 1` (`N = 7`) equal `coeffsF7` (`data/family_coefficients.json`). -/
theorem closedForm_eq_coeffsF7 :
    (closedFormTermsL 1).length = 12 ∧
    totalTermWeight (closedFormTermsL 1) = 18 ∧
    (closedFormTermsR 1).length = 15 ∧
    totalTermWeight (closedFormTermsR 1) = 21 ∧
    closedFormCoeffs 1 = coeffsF7 := by
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  rw [closedFormCoeffs_eq_fast]
  decide

set_option maxRecDepth 4096 in
/-- Closed-form coefficients at `k = 2` (`N = 8`) equal `coeffsF8` (`data/family_coefficients.json`). -/
theorem closedForm_eq_coeffsF8 :
    (closedFormTermsL 2).length = 13 ∧
    totalTermWeight (closedFormTermsL 2) = 20 ∧
    (closedFormTermsR 2).length = 17 ∧
    totalTermWeight (closedFormTermsR 2) = 23 ∧
    closedFormCoeffs 2 = coeffsF8 := by
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  rw [closedFormCoeffs_eq_fast]
  rfl

set_option maxRecDepth 4096 in
/-- Closed-form coefficients at `k = 3` (`N = 9`) equal `coeffsF9` (`data/family_coefficients.json`). -/
theorem closedForm_eq_coeffsF9 :
    (closedFormTermsL 3).length = 14 ∧
    totalTermWeight (closedFormTermsL 3) = 20 ∧
    (closedFormTermsR 3).length = 17 ∧
    totalTermWeight (closedFormTermsR 3) = 23 ∧
    closedFormCoeffs 3 = coeffsF9 := by
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  rw [closedFormCoeffs_eq_fast]
  rfl

/-! ### Net-cancelled party separation for all `k` -/

/-- For every `k` and every pair of distinct parties `u ≠ v`, some subset with non-zero net coefficient in `F_{6+k}` separates `u` and `v`. -/
theorem family_net_party_separation (k : Nat)
    (u v : Fin (6 + k + 1)) (hne : u ≠ v) :
    ∃ X : Fin (6 + k + 1) → Bool, netCoeff k X ≠ 0 ∧ X u ≠ X v := by
  have subsetEqBool_eq_true_iff {P : Nat} (X Y : Fin P → Bool) :
      subsetEqBool X Y = true ↔ X = Y := by
    have allFin_eq_true_iff {n : Nat} {f : Fin n → Bool} :
        allFin n f = true ↔ ∀ i : Fin n, f i = true := by
      induction n with
      | zero =>
        simp only [allFin, true_iff]
        intro i; exact Fin.elim0 i
      | succ n ih =>
        simp only [allFin, Bool.and_eq_true, ih]
        constructor
        · rintro ⟨hinit, hlast⟩ i
          refine Fin.lastCases hlast hinit i
        · intro hall
          exact ⟨fun i => hall i.castSucc, hall (Fin.last n)⟩
    unfold subsetEqBool
    rw [allFin_eq_true_iff]
    constructor
    · intro h; funext p; exact eq_of_beq (h p)
    · intro h p; subst h; exact beq_self_eq_true (X p)
  rcases closedForm_distinct_and_disjoint k with ⟨hpwL, hpwR, hdisj⟩
  have hczero : ∀ {L : List (Nat × (Fin (6 + k + 1) → Bool))} {X : Fin (6 + k + 1) → Bool},
      (∀ e ∈ L, e.2 ≠ X) → coeffOf subsetEqBool L X = 0 := by
    intro L X hneX; induction L with
    | nil => rfl
    | cons hd tl ih =>
      rcases hd with ⟨c, Y⟩
      have hbf : subsetEqBool Y X = false :=
        Bool.eq_false_iff.mpr (fun ht => hneX (c, Y) (.head tl) ((subsetEqBool_eq_true_iff Y X).mp ht))
      simp only [coeffOf, hbf, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
      exact ih (fun e he => hneX e (.tail _ he))
  have hcpw : ∀ {L : List (Nat × (Fin (6 + k + 1) → Bool))}, PairwiseDistinctKeys L →
      ∀ {w : Nat} {X : Fin (6 + k + 1) → Bool}, (w, X) ∈ L → coeffOf subsetEqBool L X = w := by
    intro L; induction L with
    | nil => intro _ _ _ hm; cases hm
    | cons hd tl ih =>
      rcases hd with ⟨c, Y⟩; intro ⟨hhead, htl_pw⟩ w X hmem; simp only [coeffOf]
      rcases List.mem_cons.mp hmem with heq | htl
      · injection heq with hw hX; subst hw; subst hX
        rw [(subsetEqBool_eq_true_iff X X).mpr rfl, hczero (fun e he => (hhead e he).symm)]
        exact Nat.add_zero w
      · have hYX : Y ≠ X := fun hEq => by subst hEq; exact hhead (w, Y) htl rfl
        have hbf : subsetEqBool Y X = false :=
          Bool.eq_false_iff.mpr (fun ht => hYX ((subsetEqBool_eq_true_iff Y X).mp ht))
        rw [hbf, ih htl_pw htl]
        exact Nat.zero_add w
  have hwne : ∀ w : Nat, w ≠ 0 → (Int.ofNat w - Int.ofNat 0 ≠ 0 ∧ Int.ofNat 0 - Int.ofNat w ≠ 0) := by
    intro w hw; cases w with
    | zero => exact absurd rfl hw
    | succ n => constructor <;> (intro hc; cases hc)
  have hnetL : ∀ {w : Nat} {X : Fin (6 + k + 1) → Bool}, w ≠ 0 → (w, X) ∈ closedFormTermsL k → netCoeff k X ≠ 0 := by
    intro w X hw hm; unfold netCoeff lhsCoeff rhsCoeff
    rw [hcpw hpwL hm, hczero (fun b hb => (hdisj (w, X) hm b hb).symm)]
    exact (hwne w hw).1
  have hnetR : ∀ {w : Nat} {X : Fin (6 + k + 1) → Bool}, w ≠ 0 → (w, X) ∈ closedFormTermsR k → netCoeff k X ≠ 0 := by
    intro w X hw hm; unfold netCoeff lhsCoeff rhsCoeff
    rw [hczero (fun a ha => hdisj a ha (w, X) hm), hcpw hpwR hm]
    exact (hwne w hw).2
  have hrep12 : ∀ {p1 p2 : Fin (6 + k + 1)}, p1 ≠ p2 → partyBaseRep k p1 = partyBaseRep k p2 →
      (partyBaseRep k p1).val = 1 ∨ (partyBaseRep k p1).val = 2 := by
    intro p1 p2 hp_ne hp_rep
    have hval_ne : p1.val ≠ p2.val := fun h => hp_ne (Fin.ext h)
    have h_val : ∀ (p : Fin (6 + k + 1)) (c : Nat), c ≠ 1 → c ≠ 2 → (partyBaseRep k p).val = c →
        (c < 6 ∧ p.val = c) ∨ (c = 6 ∧ p.val = 6 + k) := by
      intro ⟨pv, hpv⟩ c hc1 hc2 hEq
      unfold partyBaseRep at hEq
      by_cases h6 : pv < 6
      · simp only [h6, ↓reduceDIte] at hEq; subst hEq; exact Or.inl ⟨h6, rfl⟩
      · simp only [h6, ↓reduceDIte] at hEq
        by_cases hO : pv = 6 + k
        · simp only [hO, ↓reduceDIte] at hEq; exact Or.inr ⟨hEq.symm, hO⟩
        · simp only [hO, ↓reduceDIte] at hEq
          by_cases hev : (pv - 6) % 2 = 0
          · simp only [hev, ↓reduceIte] at hEq; exact absurd hEq.symm hc1
          · simp only [hev, ↓reduceIte] at hEq; exact absurd hEq.symm hc2
    by_cases h1 : (partyBaseRep k p1).val = 1
    · exact Or.inl h1
    · by_cases h2 : (partyBaseRep k p1).val = 2
      · exact Or.inr h2
      · let c := (partyBaseRep k p1).val
        have hr1 : (partyBaseRep k p1).val = c := rfl
        have hr2 : (partyBaseRep k p2).val = c := by rw [← hp_rep]
        rcases h_val p1 c h1 h2 hr1 with ⟨_, h1_eq⟩ | ⟨_, h1_eq⟩ <;>
        rcases h_val p2 c h1 h2 hr2 with ⟨_, h2_eq⟩ | ⟨_, h2_eq⟩
        · exact absurd (h1_eq.trans h2_eq.symm) hval_ne
        · omega
        · omega
        · exact absurd (h1_eq.trans h2_eq.symm) hval_ne
  have hneq_of_bne : ∀ a b : Bool, (a != b) = true → a ≠ b := by
    intro a b h; cases a <;> cases b <;> cases h <;> intro hc <;> cases hc
  have hsep_lt : ∀ {p1 p2 : Fin (6 + k + 1)}, p1.val < p2.val →
      partyBaseRep k p1 = partyBaseRep k p2 →
      ∃ X : Fin (6 + k + 1) → Bool, netCoeff k X ≠ 0 ∧ X p1 ≠ X p2 := by
    intro p1 p2 hlt hrep
    have hp_ne : p1 ≠ p2 := fun h => Nat.lt_irrefl p1.val (by rw [← h] at hlt; exact hlt)
    rcases hrep12 hp_ne hrep with hrep1 | hrep2
    · have huA : inAAll k p1 = true := by
        rw [(partyBaseRep_characterize k p1).2.1]; exact beq_iff_eq.mpr hrep1
      have hvA : inAAll k p2 = true := by
        rw [(partyBaseRep_characterize k p2).2.1, ← hrep]; exact beq_iff_eq.mpr hrep1
      unfold inAAll at huA hvA
      have hv_ge6 : 6 ≤ p2.val ∧ p2.val < 6 + k ∧ (p2.val - 6) % 2 = 0 := by
        by_cases hv1 : p2.val = 1
        · rcases p1 with ⟨uv, huv⟩
          have hu0 : uv = 0 := by dsimp at hlt; omega
          subst hu0; cases hrep1
        · have hvf : (p2.val == 1) = false := beq_false_of_ne hv1
          simp only [hvf, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at hvA
          exact ⟨hvA.1.1, hvA.1.2, hvA.2⟩
      rcases hv_ge6 with ⟨hv6, hvk, hvev⟩
      by_cases hu1 : p1.val = 1
      · have hmZ0C : (1, sub_Z0C k) ∈ closedFormTermsL k :=
          List.mem_append_left _ (List.mem_append_left _
            (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))
        refine ⟨sub_Z0C k, hnetL (Nat.succ_ne_zero 0) hmZ0C, ?_⟩
        have hXu : sub_Z0C k p1 = false := by rcases p1 with ⟨uv, huv⟩; subst hu1; rfl
        have hXv : sub_Z0C k p2 = true := by
          unfold sub_Z0C inZRem
          rw [decide_eq_true hv6, decide_eq_true hvk, decide_eq_true hvev,
              decide_eq_true (Nat.zero_le ((p2.val - 6) / 2))]
          cases (p2.val == 3 || p2.val == 4) <;> rfl
        rw [hXu, hXv]; exact fun h => Bool.noConfusion h
      · have huf : (p1.val == 1) = false := beq_false_of_ne hu1
        simp only [huf, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at huA
        rcases huA with ⟨⟨hu6, huk⟩, huev⟩
        let i := (p1.val - 6) / 2
        let j := (p2.val - 6) / 2
        have har : i + 1 ≤ j ∧ j < aCount k ∧ i + 1 < aCount k ∧ i < aCount k ∧
            p1.val = 6 + 2 * i ∧ p2.val = 6 + 2 * j ∧ ¬ (i + 1 ≤ i) := by
          unfold aCount; omega
        rcases har with ⟨hij, hj_lt, hi1_lt, hi_lt, hu_v, hv_v, hni⟩
        have hmem : (1, sub_ZB_diag k (i + 1)) ∈ closedFormTermsL k :=
          List.mem_append_left _ (List.mem_append_right _ (mem_listOfNat_iff.mpr ⟨i + 1, hi1_lt, rfl⟩))
        refine ⟨sub_ZB_diag k (i + 1), hnetL (Nat.succ_ne_zero 0) hmem, ?_⟩
        rw [@Fin.ext _ p1 (aParty k i hi_lt) hu_v,
            @Fin.ext _ p2 (aParty k j hj_lt) hv_v,
            (eval_on_aParty k i hi_lt (i + 1)).2.2.2.2.2.1,
            (eval_on_aParty k j hj_lt (i + 1)).2.2.2.2.2.1,
            decide_eq_false hni, decide_eq_true hij]
        exact fun h => Bool.noConfusion h
    · have huB : inBAll k p1 = true := by
        rw [(partyBaseRep_characterize k p1).2.2.1]; exact beq_iff_eq.mpr hrep2
      have hvB : inBAll k p2 = true := by
        rw [(partyBaseRep_characterize k p2).2.2.1, ← hrep]; exact beq_iff_eq.mpr hrep2
      unfold inBAll at huB hvB
      have hv_ge6 : 6 ≤ p2.val ∧ p2.val < 6 + k ∧ (p2.val - 6) % 2 = 1 := by
        by_cases hv2 : p2.val = 2
        · rcases p1 with ⟨uv, huv⟩
          have hu01 : uv = 0 ∨ uv = 1 := by dsimp at hlt; omega
          rcases hu01 with rfl | rfl <;> cases hrep2
        · have hvf : (p2.val == 2) = false := beq_false_of_ne hv2
          simp only [hvf, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at hvB
          exact ⟨hvB.1.1, hvB.1.2, hvB.2⟩
      rcases hv_ge6 with ⟨hv6, hvk, hvodd⟩
      let j := (p2.val - 7) / 2
      have hjb : j < bCount k ∧ p2.val = 7 + 2 * j := by unfold bCount; omega
      rcases hjb with ⟨hj_lt, hv_v⟩
      have hmem : (1, sub_ZB_stepR k j) ∈ closedFormTermsR k :=
        List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
          (mem_listOfNat_iff.mpr ⟨j, hj_lt, rfl⟩)))
      refine ⟨sub_ZB_stepR k j, hnetR (Nat.succ_ne_zero 0) hmem, ?_⟩
      have hXv : sub_ZB_stepR k j p2 = false := by
        rw [@Fin.ext _ p2 (bParty k j hj_lt) hv_v, (eval_on_bParty k j hj_lt j).2.2.2.2.2.2.1]
        exact decide_eq_false (Nat.lt_irrefl j)
      have hXu : sub_ZB_stepR k j p1 = true := by
        by_cases hu2 : p1.val = 2
        · rcases p1 with ⟨uv, huv⟩; subst hu2; rfl
        · have huf : (p1.val == 2) = false := beq_false_of_ne hu2
          simp only [huf, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at huB
          rcases huB with ⟨⟨hu6, huk⟩, huodd⟩
          let i := (p1.val - 7) / 2
          have hib : i < j ∧ i < bCount k ∧ p1.val = 7 + 2 * i := by omega
          rcases hib with ⟨hij, hi_lt, hu_v⟩
          rw [@Fin.ext _ p1 (bParty k i hi_lt) hu_v, (eval_on_bParty k i hi_lt j).2.2.2.2.2.2.1]
          exact decide_eq_true hij
      rw [hXu, hXv]; exact fun h => Bool.noConfusion h
  by_cases hrep : partyBaseRep k u = partyBaseRep k v
  · have hval_ne : u.val ≠ v.val := fun h => hne (Fin.ext h)
    rcases Nat.lt_or_gt_of_ne hval_ne with hlt | hgt
    · exact hsep_lt hlt hrep
    · rcases hsep_lt hgt hrep.symm with ⟨X, hnet, hsep⟩
      exact ⟨X, hnet, hsep.symm⟩
  · have hbase7 : ∀ q1 q2 : Fin 7, q1 ≠ q2 →
        ((q1.val == 1) != (q2.val == 1)) = true ∨
        ((q1.val == 0 || q1.val == 3) != (q2.val == 0 || q2.val == 3)) = true ∨
        ((q1.val == 0 || q1.val == 4) != (q2.val == 0 || q2.val == 4)) = true ∨
        ((q1.val == 0 || q1.val == 5) != (q2.val == 0 || q2.val == 5)) = true ∨
        ((q1.val == 3 || q1.val == 2) != (q2.val == 3 || q2.val == 2)) = true ∨
        ((q1.val == 3 || q1.val == 5) != (q2.val == 3 || q2.val == 5)) = true := by decide
    rcases partyBaseRep_characterize k u with ⟨hu0, hu1, hu2, hu3, hu4, hu5⟩
    rcases partyBaseRep_characterize k v with ⟨hv0, hv1, hv2, hv3, hv4, hv5⟩
    have wrapR : ∀ {e : Nat × (Fin (6 + k + 1) → Bool)},
        e ∈ [(1, sub_2A k), (2, sub_14 k), (1, sub_15 k), (2, sub_16 k),
             (2, sub_34B k), (1, sub_35B k), (1, sub_36B k), (1, sub_46 k),
             (1, sub_256A k), (2, sub_1345B k), (1, sub_1346B k), (2, sub_12456A k)] →
        e ∈ closedFormTermsR k := fun h =>
      List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ h)))
    rcases hbase7 (partyBaseRep k u) (partyBaseRep k v) hrep with
      h1 | h2 | h3 | h4 | h5 | h6
    · exact ⟨sub_2A k, hnetR (Nat.succ_ne_zero 0) (wrapR (.head _)),
        by apply hneq_of_bne; unfold sub_2A; rw [hu1, hv1]; exact h1⟩
    · exact ⟨sub_14 k, hnetR (Nat.succ_ne_zero 1) (wrapR (.tail _ (.head _))),
        by apply hneq_of_bne; unfold sub_14; rw [hu0, hu3, hv0, hv3]; exact h2⟩
    · exact ⟨sub_15 k, hnetR (Nat.succ_ne_zero 0) (wrapR (.tail _ (.tail _ (.head _)))),
        by apply hneq_of_bne; unfold sub_15; rw [hu0, hu4, hv0, hv4]; exact h3⟩
    · exact ⟨sub_16 k, hnetR (Nat.succ_ne_zero 1) (wrapR (.tail _ (.tail _ (.tail _ (.head _))))),
        by apply hneq_of_bne; unfold sub_16; rw [hu0, hu5, hv0, hv5]; exact h4⟩
    · exact ⟨sub_34B k, hnetR (Nat.succ_ne_zero 1) (wrapR (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))),
        by apply hneq_of_bne; unfold sub_34B; rw [hu3, hu2, hv3, hv2]; exact h5⟩
    · exact ⟨sub_46 k, hnetR (Nat.succ_ne_zero 0) (wrapR (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))),
        by apply hneq_of_bne; unfold sub_46; rw [hu3, hu5, hv3, hv5]; exact h6⟩

end HECFacets
