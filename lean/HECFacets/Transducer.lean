import HECFacets.Spec

namespace HECFacets

/-!
Defines finite-state transducers whose states take values in arbitrary `Nat`-valued
pseudometric spaces. Proves that chaining contractive initializer, step, and cap cells
gives a contraction map and a valid `minCutEntropy` inequality over any `OrderedWeightMonoid`
with non-negative edge weights, and instantiates the result on `K_{2,3}`.
-/

/-- Pseudometric state space `(Q, phi)` with `Nat`-valued distance. -/
structure PseudometricSpace (Q : Type) where
  phi : Q → Q → Nat
  phi_self : ∀ q : Q, phi q q = 0
  phi_symm : ∀ q1 q2 : Q, phi q1 q2 = phi q2 q1
  phi_triangle : ∀ q1 q2 q3 : Q, phi q1 q3 ≤ phi q1 q2 + phi q2 q3

/-- `PseudometricSpace` instance for `(Fin 5, phiK23)`. -/
def phiK23Pseudometric : PseudometricSpace (Fin 5) where
  phi := phiK23
  phi_self := by decide
  phi_symm := by decide
  phi_triangle := by decide

/-- Weighted Hamming distance between boolean vectors `x y : Fin n → Bool` with weights `w : Fin n → Nat`. -/
def boolVecDist {n : Nat} (w : Fin n → Nat) (x y : Fin n → Bool) : Nat :=
  sumFin n (fun i => if x i != y i then w i else 0)

theorem boolVecDist_eq_weightedHamming {n : Nat} (w : Fin n → Nat) (x y : Fin n → Bool) :
    boolVecDist w x y = weightedHammingDistNat n w (encodeBits n x).val (encodeBits n y).val := by
  unfold boolVecDist weightedHammingDistNat
  apply sumFin_congr
  intro i
  rw [bitAt_encodeBits n x i, bitAt_encodeBits n y i]

theorem boolVecDist_eq_hammingDist_unit {n : Nat} (x y : Fin n → Bool) :
    boolVecDist (fun _ => 1) x y = hammingDistNat n (encodeBits n x).val (encodeBits n y).val := by
  unfold boolVecDist hammingDistNat
  apply sumFin_congr
  intro i
  rw [bitAt_encodeBits n x i, bitAt_encodeBits n y i]

/-- Initializer contraction condition: `phi_0(q1, q2) + d_R(y1, y2) ≤ d_L(x1, x2)`. -/
def ValidMetricInit {L0 R0 : Nat} {Q0 : Type}
    (M0 : PseudometricSpace Q0)
    (wL0 : Fin L0 → Nat) (wR0 : Fin R0 → Nat)
    (initFn : (Fin L0 → Bool) → Q0 × (Fin R0 → Bool)) : Prop :=
  ∀ x1 x2 : Fin L0 → Bool,
    M0.phi (initFn x1).1 (initFn x2).1 + boolVecDist wR0 (initFn x1).2 (initFn x2).2 ≤
      boolVecDist wL0 x1 x2

/-- Single heterogeneous step contraction condition from `(Q_in, M_in)` to `(Q_out, M_out)`:
    `phi_out(q1', q2') + d_R(y1, y2) ≤ phi_in(q1, q2) + d_L(u1, u2)`. -/
def ValidMetricStep {Ls Rs : Nat} {Qin Qout : Type}
    (Min : PseudometricSpace Qin) (Mout : PseudometricSpace Qout)
    (wLs : Fin Ls → Nat) (wRs : Fin Rs → Nat)
    (stepFn : Qin → (Fin Ls → Bool) → Qout × (Fin Rs → Bool)) : Prop :=
  ∀ (q1 q2 : Qin) (u1 u2 : Fin Ls → Bool),
    Mout.phi (stepFn q1 u1).1 (stepFn q2 u2).1 + boolVecDist wRs (stepFn q1 u1).2 (stepFn q2 u2).2 ≤
      Min.phi q1 q2 + boolVecDist wLs u1 u2

/-- Terminal cap contraction condition from `(Q_m, M_m)`:
    `d_R(y1, y2) ≤ phi_m(q1, q2) + d_L(z1, z2)`. -/
def ValidMetricCap {Lc Rc : Nat} {Qm : Type}
    (Mm : PseudometricSpace Qm)
    (wLc : Fin Lc → Nat) (wRc : Fin Rc → Nat)
    (capFn : Qm → (Fin Lc → Bool) → (Fin Rc → Bool)) : Prop :=
  ∀ (q1 q2 : Qm) (z1 z2 : Fin Lc → Bool),
    boolVecDist wRc (capFn q1 z1) (capFn q2 z2) ≤
      Mm.phi q1 q2 + boolVecDist wLc z1 z2

/-- Runs `m` heterogeneous steps over state spaces `Q t` with per-step widths `Ls t` and `Rs t`. -/
def runHeteroSteps (Q : Nat → Type) (Ls Rs : Nat → Nat)
    (stepFn : (t : Nat) → Q t → (Fin (Ls t) → Bool) → Q (t + 1) × (Fin (Rs t) → Bool)) :
    (m : Nat) → Q 0 → ((t : Fin m) → Fin (Ls t.val) → Bool) →
      Q m × ((t : Fin m) → Fin (Rs t.val) → Bool)
  | 0, q0, _ => (q0, fun t => Fin.elim0 t)
  | m + 1, q0, us =>
      let prev := runHeteroSteps Q Ls Rs stepFn m q0 (fun t => us t.castSucc)
      let cur := stepFn m prev.1 (us (Fin.last m))
      (cur.1, Fin.lastCases cur.2 (fun t => prev.2 t))

/-- Total step-chain weighted Hamming distance across `m` heterogeneous stages. -/
def heteroChainDist (m : Nat) (W_len : Nat → Nat)
    (wStep : (t : Nat) → Fin (W_len t) → Nat)
    (xs ys : (t : Fin m) → Fin (W_len t.val) → Bool) : Nat :=
  sumFin m (fun t => boolVecDist (wStep t.val) (xs t) (ys t))

/-- Running `m` contractive steps telescopes intermediate state distances `phi_1, ..., phi_{m-1}`. -/
theorem runSteps_telescopes
    (Q : Nat → Type) (M : (t : Nat) → PseudometricSpace (Q t))
    (Ls Rs : Nat → Nat)
    (wLs : (t : Nat) → Fin (Ls t) → Nat)
    (wRs : (t : Nat) → Fin (Rs t) → Nat)
    (stepFn : (t : Nat) → Q t → (Fin (Ls t) → Bool) → Q (t + 1) × (Fin (Rs t) → Bool))
    (m : Nat)
    (hsteps : ∀ t : Nat, t < m →
      ValidMetricStep (M t) (M (t + 1)) (wLs t) (wRs t) (stepFn t))
    (q1 q2 : Q 0)
    (us1 us2 : (t : Fin m) → Fin (Ls t.val) → Bool) :
    let r1 := runHeteroSteps Q Ls Rs stepFn m q1 us1
    let r2 := runHeteroSteps Q Ls Rs stepFn m q2 us2
    (M m).phi r1.1 r2.1 + heteroChainDist m Rs wRs r1.2 r2.2 ≤
      (M 0).phi q1 q2 + heteroChainDist m Ls wLs us1 us2 := by
  induction m with
  | zero =>
    simp [runHeteroSteps, heteroChainDist, sumFin]
  | succ m ih =>
    have hprev := ih (fun t ht => hsteps t (Nat.lt_succ_of_lt ht))
      (fun t => us1 t.castSucc) (fun t => us2 t.castSucc)
    dsimp only at hprev
    let p1 := runHeteroSteps Q Ls Rs stepFn m q1 (fun t => us1 t.castSucc)
    let p2 := runHeteroSteps Q Ls Rs stepFn m q2 (fun t => us2 t.castSucc)
    have hcur := hsteps m (Nat.lt_succ_self m) p1.1 p2.1 (us1 (Fin.last m)) (us2 (Fin.last m))
    simp only [runHeteroSteps, heteroChainDist, sumFin]
    have hcastR : sumFin m (fun i : Fin m =>
        boolVecDist (wRs i.castSucc.val)
          (Fin.lastCases (stepFn m p1.1 (us1 (Fin.last m))).2 (fun t => p1.2 t) i.castSucc)
          (Fin.lastCases (stepFn m p2.1 (us2 (Fin.last m))).2 (fun t => p2.2 t) i.castSucc)) =
      sumFin m (fun i : Fin m => boolVecDist (wRs i.val) (p1.2 i) (p2.2 i)) := by
      apply sumFin_congr
      intro i
      simp [Fin.lastCases_castSucc]
    have hlastR : boolVecDist (wRs (Fin.last m).val)
        (Fin.lastCases (stepFn m p1.1 (us1 (Fin.last m))).2 (fun t => p1.2 t) (Fin.last m))
        (Fin.lastCases (stepFn m p2.1 (us2 (Fin.last m))).2 (fun t => p2.2 t) (Fin.last m)) =
      boolVecDist (wRs m) (stepFn m p1.1 (us1 (Fin.last m))).2 (stepFn m p2.1 (us2 (Fin.last m))).2 := by
      rw [Fin.lastCases_last, Fin.lastCases_last]
      rfl
    rw [hcastR, hlastR]
    change (M (m + 1)).phi (stepFn m p1.1 (us1 (Fin.last m))).1 (stepFn m p2.1 (us2 (Fin.last m))).1 +
           (heteroChainDist m Rs wRs p1.2 p2.2 +
            boolVecDist (wRs m) (stepFn m p1.1 (us1 (Fin.last m))).2 (stepFn m p2.1 (us2 (Fin.last m))).2) ≤
           (M 0).phi q1 q2 +
           (heteroChainDist m Ls wLs (fun t => us1 t.castSucc) (fun t => us2 t.castSucc) +
            boolVecDist (wLs m) (us1 (Fin.last m)) (us2 (Fin.last m)))
    have h1 :
        (M (m + 1)).phi (stepFn m p1.1 (us1 (Fin.last m))).1 (stepFn m p2.1 (us2 (Fin.last m))).1 +
          (heteroChainDist m Rs wRs p1.2 p2.2 +
           boolVecDist (wRs m) (stepFn m p1.1 (us1 (Fin.last m))).2 (stepFn m p2.1 (us2 (Fin.last m))).2) =
        ((M (m + 1)).phi (stepFn m p1.1 (us1 (Fin.last m))).1 (stepFn m p2.1 (us2 (Fin.last m))).1 +
          boolVecDist (wRs m) (stepFn m p1.1 (us1 (Fin.last m))).2 (stepFn m p2.1 (us2 (Fin.last m))).2) +
          heteroChainDist m Rs wRs p1.2 p2.2 := by
      simp +arith
    rw [h1]
    have h2 := Nat.add_le_add_right hcur (heteroChainDist m Rs wRs p1.2 p2.2)
    have h3 : ((M m).phi p1.1 p2.1 + boolVecDist (wLs m) (us1 (Fin.last m)) (us2 (Fin.last m))) +
        heteroChainDist m Rs wRs p1.2 p2.2 =
      ((M m).phi p1.1 p2.1 + heteroChainDist m Rs wRs p1.2 p2.2) +
        boolVecDist (wLs m) (us1 (Fin.last m)) (us2 (Fin.last m)) := by
      simp +arith
    rw [h3] at h2
    have h4 := Nat.add_le_add_right hprev (boolVecDist (wLs m) (us1 (Fin.last m)) (us2 (Fin.last m)))
    have h5 : ((M 0).phi q1 q2 + heteroChainDist m Ls wLs (fun t => us1 t.castSucc) (fun t => us2 t.castSucc)) +
        boolVecDist (wLs m) (us1 (Fin.last m)) (us2 (Fin.last m)) =
      (M 0).phi q1 q2 +
        (heteroChainDist m Ls wLs (fun t => us1 t.castSucc) (fun t => us2 t.castSucc) +
         boolVecDist (wLs m) (us1 (Fin.last m)) (us2 (Fin.last m))) := by
      simp +arith
    rw [h5] at h4
    exact Nat.le_trans h2 h4

/-- Structured global input and output bundles for an `m`-stage heterogeneous Mealy transducer. -/
structure HeteroInput (L0 : Nat) (Ls : Nat → Nat) (Lc m : Nat) where
  xInit : Fin L0 → Bool
  xStep : (t : Fin m) → Fin (Ls t.val) → Bool
  xCap  : Fin Lc → Bool

structure HeteroOutput (R0 : Nat) (Rs : Nat → Nat) (Rc m : Nat) where
  yInit : Fin R0 → Bool
  yStep : (t : Fin m) → Fin (Rs t.val) → Bool
  yCap  : Fin Rc → Bool

def heteroInputDist {L0 Lc m : Nat} {Ls : Nat → Nat}
    (wL0 : Fin L0 → Nat) (wLs : (t : Nat) → Fin (Ls t) → Nat) (wLc : Fin Lc → Nat)
    (a b : HeteroInput L0 Ls Lc m) : Nat :=
  boolVecDist wL0 a.xInit b.xInit +
  heteroChainDist m Ls wLs a.xStep b.xStep +
  boolVecDist wLc a.xCap b.xCap

def heteroOutputDist {R0 Rc m : Nat} {Rs : Nat → Nat}
    (wR0 : Fin R0 → Nat) (wRs : (t : Nat) → Fin (Rs t) → Nat) (wRc : Fin Rc → Nat)
    (a b : HeteroOutput R0 Rs Rc m) : Nat :=
  boolVecDist wR0 a.yInit b.yInit +
  heteroChainDist m Rs wRs a.yStep b.yStep +
  boolVecDist wRc a.yCap b.yCap

/-- Flattened execution of an `m`-stage transducer (initializer, `m` steps, and cap). -/
def runHeteroTransducer {L0 R0 Lc Rc : Nat}
    (Q : Nat → Type) (Ls Rs : Nat → Nat)
    (initFn : (Fin L0 → Bool) → Q 0 × (Fin R0 → Bool))
    (stepFn : (t : Nat) → Q t → (Fin (Ls t) → Bool) → Q (t + 1) × (Fin (Rs t) → Bool))
    (capFn  : (m : Nat) → Q m → (Fin Lc → Bool) → (Fin Rc → Bool))
    (m : Nat) (inp : HeteroInput L0 Ls Lc m) : HeteroOutput R0 Rs Rc m :=
  let (q0, y0) := initFn inp.xInit
  let (qm, ys) := runHeteroSteps Q Ls Rs stepFn m q0 inp.xStep
  let yc := capFn m qm inp.xCap
  { yInit := y0, yStep := ys, yCap := yc }

/-- Composing contractive initializer, `m` step, and cap cells eliminates state distances and yields a contraction map. -/
theorem transducer_contraction
    {L0 R0 Lc Rc : Nat}
    (Q : Nat → Type) (M : (t : Nat) → PseudometricSpace (Q t))
    (Ls Rs : Nat → Nat)
    (wL0 : Fin L0 → Nat) (wR0 : Fin R0 → Nat)
    (wLs : (t : Nat) → Fin (Ls t) → Nat) (wRs : (t : Nat) → Fin (Rs t) → Nat)
    (wLc : Fin Lc → Nat) (wRc : Fin Rc → Nat)
    (initFn : (Fin L0 → Bool) → Q 0 × (Fin R0 → Bool))
    (stepFn : (t : Nat) → Q t → (Fin (Ls t) → Bool) → Q (t + 1) × (Fin (Rs t) → Bool))
    (capFn  : (m : Nat) → Q m → (Fin Lc → Bool) → (Fin Rc → Bool))
    (m : Nat)
    (hinit : ValidMetricInit (M 0) wL0 wR0 initFn)
    (hstep : ∀ t : Nat, t < m → ValidMetricStep (M t) (M (t + 1)) (wLs t) (wRs t) (stepFn t))
    (hcap  : ValidMetricCap (M m) wLc wRc (capFn m))
    (inp1 inp2 : HeteroInput L0 Ls Lc m) :
    heteroOutputDist wR0 wRs wRc
      (runHeteroTransducer Q Ls Rs initFn stepFn capFn m inp1)
      (runHeteroTransducer Q Ls Rs initFn stepFn capFn m inp2) ≤
    heteroInputDist wL0 wLs wLc inp1 inp2 := by
  unfold runHeteroTransducer heteroOutputDist heteroInputDist
  dsimp only
  let i1 := initFn inp1.xInit
  let i2 := initFn inp2.xInit
  let s1 := runHeteroSteps Q Ls Rs stepFn m i1.1 inp1.xStep
  let s2 := runHeteroSteps Q Ls Rs stepFn m i2.1 inp2.xStep
  have hi := hinit inp1.xInit inp2.xInit
  have hs := runSteps_telescopes Q M Ls Rs wLs wRs stepFn m hstep i1.1 i2.1 inp1.xStep inp2.xStep
  have hc := hcap s1.1 s2.1 inp1.xCap inp2.xCap
  dsimp only [i1, i2, s1, s2] at hi hs hc ⊢
  have h_sc :
      heteroChainDist m Rs wRs s1.2 s2.2 + boolVecDist wRc (capFn m s1.1 inp1.xCap) (capFn m s2.1 inp2.xCap) ≤
      (M 0).phi i1.1 i2.1 + heteroChainDist m Ls wLs inp1.xStep inp2.xStep + boolVecDist wLc inp1.xCap inp2.xCap := by
    have h1 := Nat.add_le_add_left hc (heteroChainDist m Rs wRs s1.2 s2.2)
    have h2 : heteroChainDist m Rs wRs s1.2 s2.2 + ((M m).phi s1.1 s2.1 + boolVecDist wLc inp1.xCap inp2.xCap) =
        ((M m).phi s1.1 s2.1 + heteroChainDist m Rs wRs s1.2 s2.2) + boolVecDist wLc inp1.xCap inp2.xCap := by
      simp +arith
    rw [h2] at h1
    exact Nat.le_trans h1 (Nat.add_le_add_right hs (boolVecDist wLc inp1.xCap inp2.xCap))
  have h_all := Nat.add_le_add_left h_sc (boolVecDist wR0 i1.2 i2.2)
  have h_mid :
      boolVecDist wR0 i1.2 i2.2 +
        ((M 0).phi i1.1 i2.1 + heteroChainDist m Ls wLs inp1.xStep inp2.xStep + boolVecDist wLc inp1.xCap inp2.xCap) =
      ((M 0).phi i1.1 i2.1 + boolVecDist wR0 i1.2 i2.2) +
        heteroChainDist m Ls wLs inp1.xStep inp2.xStep + boolVecDist wLc inp1.xCap inp2.xCap := by
    simp +arith
  rw [h_mid] at h_all
  have h_lhs :
      boolVecDist wR0 i1.2 i2.2 + heteroChainDist m Rs wRs s1.2 s2.2 +
        boolVecDist wRc (capFn m s1.1 inp1.xCap) (capFn m s2.1 inp2.xCap) =
      boolVecDist wR0 i1.2 i2.2 +
        (heteroChainDist m Rs wRs s1.2 s2.2 + boolVecDist wRc (capFn m s1.1 inp1.xCap) (capFn m s2.1 inp2.xCap)) := by
    simp +arith
  rw [h_lhs]
  exact Nat.le_trans h_all
    (Nat.add_le_add_right (Nat.add_le_add_right hi (heteroChainDist m Ls wLs inp1.xStep inp2.xStep))
      (boolVecDist wLc inp1.xCap inp2.xCap))

/-- A contractive flattened map satisfying the party boundary conditions yields a valid inequality
    for `minCutEntropy` on every graph with non-negative edge weights in an `OrderedWeightMonoid W`. -/
theorem transducer_soundness
    {W : Type u} [OrderedWeightMonoid W]
    {V P M_in R_out : Nat}
    (alpha : Fin M_in → Nat)
    (F : (Fin M_in → Bool) → (Fin R_out → Bool))
    (hcontract : ∀ x y : Fin M_in → Bool,
      boolVecDist (fun _ => 1) (F x) (F y) ≤ boolVecDist alpha x y)
    (subsetsL : Fin M_in → (Fin P → Bool))
    (subsetsR : Fin R_out → (Fin P → Bool))
    (hbdy : ∀ p : Fin P, F (fun i => subsetsL i p) = (fun j => subsetsR j p))
    (edges : List (Fin V × Fin V × W))
    (hw : ∀ e ∈ edges, (0 : W) ≤ e.2.2)
    (bdyRegion : Fin V → Option (Fin P)) :
    sumFinW R_out (fun j => minCutEntropy edges bdyRegion (subsetsR j)) ≤
      sumFinW M_in (fun i => nsmulW (alpha i) (minCutEntropy edges bdyRegion (subsetsL i))) := by
  let fFin : Fin (2 ^ M_in) → Fin (2 ^ R_out) :=
    fun x => encodeBits R_out (F (decodeCut M_in x))
  have hdec_enc : ∀ z : Fin (2 ^ M_in), encodeBits M_in (decodeCut M_in z) = z := by
    intro z; apply fin_eq_of_bitAt_eq; intro i
    rw [bitAt_encodeBits]; rfl
  have hf_contract : ∀ x y : Fin (2 ^ M_in),
      hammingDistNat R_out (fFin x).val (fFin y).val ≤
        weightedHammingDistNat M_in alpha x.val y.val := by
    intro x y
    have hc := hcontract (decodeCut M_in x) (decodeCut M_in y)
    rw [boolVecDist_eq_hammingDist_unit, boolVecDist_eq_weightedHamming] at hc
    dsimp only [fFin]
    rw [hdec_enc x, hdec_enc y] at hc
    exact hc
  let occL : Fin P → Fin (2 ^ M_in) := fun p => encodeBits M_in (fun i => subsetsL i p)
  let occR : Fin P → Fin (2 ^ R_out) := fun p => encodeBits R_out (fun j => subsetsR j p)
  have hf_bdy : ∀ p : Fin P, fFin (occL p) = occR p := by
    intro p
    dsimp only [fFin, occL, occR]
    have hdec_p : decodeCut M_in (encodeBits M_in (fun i => subsetsL i p)) = (fun i => subsetsL i p) := by
      funext i; unfold decodeCut; exact bitAt_encodeBits M_in _ i
    rw [hdec_p, hbdy p]
  have hmain := weighted_contraction_implies_minCutEntropy_inequality alpha fFin hf_contract
    occL occR hf_bdy edges hw bdyRegion
  have hsubR : ∀ j : Fin R_out, (fun p => bitAt R_out (occR p).val j) = subsetsR j := by
    intro j; funext p; exact bitAt_encodeBits R_out _ j
  have hsubL : ∀ i : Fin M_in, (fun p => bitAt M_in (occL p).val i) = subsetsL i := by
    intro i; funext p; exact bitAt_encodeBits M_in _ i
  simp only [hsubR, hsubL] at hmain
  exact hmain

/-! ## Instantiation on `(Fin 5, phiK23)` -/

def initK23Vec (x : Fin 3 → Bool) : Fin 5 × (Fin 1 → Bool) :=
  let r := initK23 (encodeBits 3 x)
  (r.1, fun _ => r.2)

def stepK23Vec (q : Fin 5) (u : Fin 2 → Bool) : Fin 5 × (Fin 2 → Bool) :=
  let r := stepK23 q (encodeBits 2 u)
  (r.1, decodeCut 2 r.2)

def capF6Vec (q : Fin 5) (z : Fin 9 → Bool) : Fin 20 → Bool :=
  decodeCut 20 (capF6 q (encodeBits 9 z))

private theorem decode_encode_self {n : Nat} (z : Fin (2 ^ n)) :
    encodeBits n (decodeCut n z) = z := by
  apply fin_eq_of_bitAt_eq; intro i; rw [bitAt_encodeBits]; rfl

theorem initK23Vec_valid :
    ValidMetricInit phiK23Pseudometric (fun _ => 1) (fun _ => 1) initK23Vec := by
  intro x1 x2
  rw [boolVecDist_eq_hammingDist_unit, boolVecDist_eq_hammingDist_unit]
  have hc := initK23_contraction (encodeBits 3 x1) (encodeBits 3 x2)
  have hd : hammingDistNat 1
      (encodeBits 1 (initK23Vec x1).2).val (encodeBits 1 (initK23Vec x2).2).val =
      boolDist (initK23 (encodeBits 3 x1)).2 (initK23 (encodeBits 3 x2)).2 := by
    unfold hammingDistNat initK23Vec boolDist
    simp only [sumFin, Nat.zero_add, bitAt_encodeBits]
  rw [hd]
  exact hc

theorem stepK23Vec_valid :
    ValidMetricStep phiK23Pseudometric phiK23Pseudometric (fun _ => 1) (fun _ => 1) stepK23Vec := by
  intro q1 q2 u1 u2
  rw [boolVecDist_eq_hammingDist_unit, boolVecDist_eq_hammingDist_unit]
  unfold stepK23Vec; dsimp only [phiK23Pseudometric]
  rw [decode_encode_self, decode_encode_self]
  exact stepK23_contraction q1 q2 (encodeBits 2 u1) (encodeBits 2 u2)

theorem capF6Vec_valid :
    ValidMetricCap phiK23Pseudometric capAlpha (fun _ => 1) capF6Vec := by
  intro q1 q2 z1 z2
  rw [boolVecDist_eq_hammingDist_unit, boolVecDist_eq_weightedHamming]
  unfold capF6Vec; dsimp only [phiK23Pseudometric]
  rw [decode_encode_self, decode_encode_self]
  exact capF6_contraction q1 q2 (encodeBits 9 z1) (encodeBits 9 z2)

/-- Instantiates `transducer_contraction` on `(Fin 5, phiK23)` with `initK23`, `stepK23`, and `capF6` for all `m`. -/
theorem k23_instantiates_metric_transducer (m : Nat)
    (inp1 inp2 : HeteroInput 3 (fun _ => 2) 9 m) :
    heteroOutputDist (fun _ => 1) (fun _ _ => 1) (fun _ => 1)
      (runHeteroTransducer (fun _ => Fin 5) (fun _ => 2) (fun _ => 2)
        initK23Vec (fun _ => stepK23Vec) (fun _ => capF6Vec) m inp1)
      (runHeteroTransducer (fun _ => Fin 5) (fun _ => 2) (fun _ => 2)
        initK23Vec (fun _ => stepK23Vec) (fun _ => capF6Vec) m inp2) ≤
    heteroInputDist (fun _ => 1) (fun _ _ => 1) capAlpha inp1 inp2 :=
  transducer_contraction
    (fun _ => Fin 5) (fun _ => phiK23Pseudometric)
    (fun _ => 2) (fun _ => 2)
    (fun _ => 1) (fun _ => 1)
    (fun _ _ => 1) (fun _ _ => 1)
    capAlpha (fun _ => 1)
    initK23Vec (fun _ => stepK23Vec) (fun _ => capF6Vec) m
    initK23Vec_valid (fun _ _ => stepK23Vec_valid) capF6Vec_valid inp1 inp2

end HECFacets
