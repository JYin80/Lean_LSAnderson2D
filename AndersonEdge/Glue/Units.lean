module

public import Anderson2D.Host.Entrance
public import AndersonEdge.Leg.Record
public import AndersonEdge.Lift.Point
public import AndersonEdge.Lists.EdgeLists
public import AndersonEdge.Returns.WarmLines

/-!
# The passage to the size `u` and to the input of the lift

§25.3 [sub:common-path-3]: the root and the bounds in the units `K = u/Y` of the comparison give the
data of Lemma 21 [lem:warm-lift] at the size `u`, on the primed grid and on the direct mesh.
-/

@[expose] public section

open Matrix
open Anderson2D Anderson2D.Flow Anderson2D.Spatial Anderson2D.Stage

noncomputable section

namespace AndersonEdge

/-- The deterministic part of the data of §23.3 [sub:warm-lift-3]: the two grids, the partitions of
the layers, the bound of the gap, the primed center and the bound of the field error. -/
structure GluePar (l l' : ℕ) where
  /-- The size `u`. -/
  u : ℝ
  /-- The distance `d` of the physical energy to the edge. -/
  d : ℝ
  /-- The physical mesh. -/
  h : ℝ
  /-- The distance `d'` of (23.2) [eq:G41]. -/
  d' : ℝ
  /-- The mesh of the construction. -/
  h' : ℝ
  /-- The side of the squares of (23.4) [eq:G43]. -/
  δ : ℝ
  /-- The tolerance of the map of the grids. -/
  η : ℝ
  /-- The map of the grids in one coordinate. -/
  a₀ : ZMod l → ZMod l'
  /-- The number of layers. -/
  nl : ℕ
  /-- The partitions of the layers. -/
  cg : Fin nl → CellGrid l'
  /-- The bound of the gap. -/
  q₀ : ℝ
  /-- The center on the lattice of the construction. -/
  m : ℂ
  /-- The bound of the field error. -/
  e : ℝ

/-- The point of §23.3 [sub:warm-lift-3] with the endpoint potentials `X`, `X'`, the signed blocks
`Bl`, the root `ν` and the real diagonal `q'`, which is `0` in §25 and the sum of the marked tiles
in §32.3 [sub:admission-4]. -/
def GluePar.point {l l' : ℕ} (G : GluePar l l') (X : Site l → ℝ) (X' : Site l' → ℝ)
    (Bl : Fin G.nl → Matrix (Site l') (Site l') ℂ) (ν : Site l' → ℂ) (q' : Site l' → ℝ := 0) :
    LiftData l l' where
  u := G.u
  d := G.d
  h := G.h
  d' := G.d'
  h' := G.h'
  δ := G.δ
  η := G.η
  a₀ := G.a₀
  X := X
  X' := X'
  nl := G.nl
  cg := G.cg
  Bl := Bl
  q := q'
  q₀ := G.q₀
  ν := ν
  m := G.m
  e := G.e

/-- The lattice of the construction as a direct mesh of §23.1 [sub:warm-lift-1]. -/
def GluePar.direct {l l' : ℕ} (G : GluePar l l') : GluePar l' l' :=
  { G with d := G.d', h := G.h', δ := 1, η := 0, a₀ := id }

/-- The bounds that the lift of Lemma 21 [lem:warm-lift] reads on the lattice of the construction:
the residual, the root, the gap, the center, the form with constants `b, B` on the partition
`part'`, the moments and the weighted norms of every order at most `M_o`, the passive diagonal, and
the range of the signed blocks. -/
structure HostGood {l l' : ℕ} [NeZero l] [NeZero l'] (c : LiftPar) (b B e₀ CP : ℝ) (Mo : ℕ)
    (Ck : ℕ → ℝ) (P : LiftData l l') (part' : CellGrid l') : Prop where
  /-- The inputs of Lemma 21 [lem:warm-lift]. -/
  host : P.Host c
  /-- The gap and the field error, both within the tolerance `e₀`. -/
  gap : P.q₀ ≤ min e₀ (1 / 2) ∧ P.e ≤ e₀
  /-- The center. -/
  center : 1 / 8 ≤ P.m.im ∧ P.m.im ≤ 1 / 2
  /-- The partition and the form comparison. -/
  form : part'.Comparable (1 / 3) 23 (ellOf P.dat') ∧ FormBounds P.dat' part' b B
  /-- The moments. -/
  moments : ∀ j ≤ Mo, P.dat'.J j ≤ Ck j
  /-- The high data (15.1) [eq:F35]. -/
  high : ∀ i, 2 * i ≤ Mo → EntranceHigh P.dat' i (Ck i) part'
  /-- The passive diagonal at every width. -/
  passive : PassiveDiagLine P.dat' CP
  /-- The cells of the signed blocks have the scaled diameter `O(ℓ')`, `ℓ' ≤ 32u^{31}`, of §23.1
  [sub:warm-lift-1]. -/
  range : ∀ (i : Fin P.nl) (x y : Site l'), (P.cg i).cell x = (P.cg i).cell y →
    P.h' * torusDist x y ≤ P.u ^ 31 * (1 + Real.log P.u)

/-- The constants of Lemma 21 [lem:warm-lift] for the output of §25.3 [sub:common-path-3]: the power
`κ = 64`, the constant `C_*` of the real diagonal in (23.1) [eq:localdiag], which is `0` in §25,
`C_l = 6c_T + 7` and `1/8 ≤ Im m ≤ 1/2`. -/
def gluePar (cT : ℝ) (Cq : ℝ := 0) : LiftPar := ⟨64, Cq, 6 * cT + 7, 1 / 8, 1 / 2⟩

/-- The constants of the low data at `s_w` on the lattice of the construction, §25.3
[sub:common-path-3]: the gap `1/2`, the form constants `b, B`, a partition with sides in `[1/3, 23]`
times the diffusion length at the size `u`, and the thresholds `K` of the orders in `low`. -/
def glueLow (ρ₀ b B Clab aH : ℝ) (low : Finset ℕ) (K : ℕ → ℝ) : LegLow :=
  ⟨1 / 2, ρ₀, b, B, 1 / 3, 23, 1 / 8, 1 / 2, Clab, aH, low, K⟩

/-- A right inverse of a multiple: if `c M` is invertible, then `M⁻¹ = c (c M)⁻¹`. -/
private theorem unit_inv_smul {n : Type*} [Fintype n] [DecidableEq n] (c : ℂ) (M : Matrix n n ℂ)
    (h : IsUnit (c • M).det) : IsUnit M.det ∧ M⁻¹ = c • (c • M)⁻¹ := by
  have hr : M * (c • (c • M)⁻¹) = 1 := by
    rw [Matrix.mul_smul, ← Matrix.smul_mul]
    exact mul_nonsing_inv _ h
  exact ⟨isUnit_det_of_right_inverse hr, inv_eq_right_inv hr⟩

/-- The matrix `Q` of (4.2) for a multiple of the resolvent. -/
private theorem unit_analyticQ {l : ℕ} (G : Matrix (Site l) (Site l) ℂ) (Y β : ℝ) :
    analyticQ ((Y : ℂ) • G) β = analyticQ G (Y ^ 2 * β) := by
  ext x z
  simp only [analyticQ, of_apply, Matrix.smul_apply, smul_eq_mul]
  push_cast
  ring

/-- Two response data with the same four entries are equal. -/
private theorem unit_data {l : ℕ} [NeZero l] {d d' : RespData l} (h1 : d.m = d'.m)
    (h2 : d.β = d'.β) (h3 : d.G = d'.G) (h4 : d.ν = d'.ν) : d = d' := by
  cases d
  cases d'
  subst h1 h2 h3 h4
  rfl

/-- For Markov node data the Laplacian form of §9.1.1 is the pair energy of (17.3) [eq:W3]. -/
private theorem unit_energy {l : ℕ} [NeZero l] (d : RespData l) (hm : d.m ≠ 0)
    (hM : (SpatialData.ofResp d).IsMarkov) (f : Site l → ℝ) :
    lapForm d f = Host.pairEnergy (SpatialData.ofResp d) Finset.univ f := by
  obtain ⟨hpos, hsym, -, hrow⟩ := hM
  have hmass : ∀ a, d.mass a ≠ 0 := fun a => (hpos a).ne'
  have hT : ∀ a b, d.T0 a b = d.mass a * (d.D a b * d.mass b) := fun a b => by
    have := hmass a
    have := hmass b
    simp only [RespData.T0, RespData.D]
    field_simp
  have hD : ∀ a b, d.D a b = d.D b a := fun a b => (congrFun (congrFun hsym a) b).symm
  have hTs : ∀ a b, d.T0 a b = d.T0 b a := fun a b => by
    rw [hT, hT, hD a b]
    ring
  have hTr : ∀ a, ∑ b, d.T0 a b = d.mass a := fun a => by
    have h1 : ∑ b, d.D a b * d.mass b = 1 := hrow a
    simp only [hT, ← Finset.mul_sum, h1, mul_one]
  have h2 : ∑ a, ∑ b, d.T0 a b * f b ^ 2 = ∑ a, d.mass a * f a ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← Finset.sum_mul, Finset.sum_congr rfl fun a _ => hTs a b, hTr b]
  have h3 : ∑ a, ∑ b, d.T0 a b * f a ^ 2 = ∑ a, d.mass a * f a ^ 2 :=
    Finset.sum_congr rfl fun a _ => by rw [← Finset.sum_mul, hTr a]
  have h4 : lapForm d f = (∑ a, d.mass a * f a ^ 2) - ∑ a, ∑ b, d.T0 a b * (f a * f b) := by
    unfold lapForm dotProduct
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    have e : (d.Lap *ᵥ f) a = d.mass a * f a - ∑ b, d.T0 a b * f b := by
      simp only [RespData.Lap, sub_mulVec, Pi.sub_apply, mulVec_diagonal]
      rfl
    have e' : ∑ b, d.T0 a b * (f a * f b) = f a * ∑ b, d.T0 a b * f b := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun b _ => by ring
    rw [e, e']
    ring
  have h5 : Host.pairEnergy (SpatialData.ofResp d) Finset.univ f =
      (∑ a, ∑ b, d.T0 a b * (f a - f b) ^ 2) / 2 := by
    unfold Host.pairEnergy
    refine congrArg (· / 2) (Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_)
    rw [hT]
    rfl
  have h6 : ∑ a, ∑ b, d.T0 a b * (f a - f b) ^ 2 =
      (∑ a, ∑ b, d.T0 a b * f a ^ 2) + (∑ a, ∑ b, d.T0 a b * f b ^ 2) -
        2 * ∑ a, ∑ b, d.T0 a b * (f a * f b) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  rw [h4, h5, h6, h2, h3]
  ring

/-- The form on cells when the masses are divided by `Y`: the cell means are the same, the part
inside the cells is divided by `Y` and the part between neighbors is unchanged. -/
private theorem unit_cells {l : ℕ} [NeZero l] (G : CellGrid l) (c f : Site l → ℝ) {Y am ap E : ℝ}
    (hc : ∀ a, 0 ≤ c a) (hY : 1 / 8 ≤ Y ∧ Y ≤ 1) (ha : 0 < am ∧ am ≤ ap)
    (h : am * G.form c f ≤ E ∧ E ≤ ap * G.form c f) :
    am * G.form (fun a => c a / Y) f ≤ E / Y ∧
      E / Y ≤ 8 * ap * G.form (fun a => c a / Y) f := by
  classical
  have hY0 : 0 < Y := by linarith [hY.1]
  have hmean : ∀ I, G.cellMean (fun a => c a / Y) f I = G.cellMean c f I := fun I => by
    have h1 : (∑ a, if G.cell a = I then c a / Y * f a else 0) =
        (∑ a, if G.cell a = I then c a * f a else 0) / Y := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun a _ => ?_
      split_ifs <;> ring
    have h2 : G.cellMass (fun a => c a / Y) I = G.cellMass c I / Y := by
      unfold CellGrid.cellMass
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun a _ => ?_
      split_ifs <;> ring
    unfold CellGrid.cellMean
    rw [h1, h2, div_div_div_cancel_right₀ hY0.ne']
  obtain ⟨F1, hF1⟩ : ∃ F, F = ∑ a, c a * (f a - G.cellMean c f (G.cell a)) ^ 2 := ⟨_, rfl⟩
  obtain ⟨F2, hF2⟩ : ∃ F, F = ∑ I, ∑ I', if G.Adj I I' then
      (G.cellMean c f I - G.cellMean c f I') ^ 2 else 0 := ⟨_, rfl⟩
  have e1 : G.form c f = F1 + F2 := by
    rw [hF1, hF2]
    rfl
  have e2 : G.form (fun a => c a / Y) f = F1 / Y + F2 := by
    have h1 : (∑ a, c a / Y * (f a - G.cellMean c f (G.cell a)) ^ 2) = F1 / Y := by
      rw [hF1, Finset.sum_div]
      exact Finset.sum_congr rfl fun a _ => by ring
    unfold CellGrid.form
    simp only [hmean]
    rw [h1, hF2]
  have p1 : 0 ≤ F1 := hF1 ▸ Finset.sum_nonneg fun a _ => mul_nonneg (hc a) (sq_nonneg _)
  have p2 : 0 ≤ F2 := hF2 ▸ Finset.sum_nonneg fun I _ => Finset.sum_nonneg fun I' _ => by
    split_ifs
    exacts [sq_nonneg _, le_rfl]
  have q2 : F2 ≤ F2 / Y := by
    rw [le_div_iff₀ hY0]
    exact mul_le_of_le_one_right p2 hY.2
  have q1 : F1 ≤ F1 / Y := by
    rw [le_div_iff₀ hY0]
    exact mul_le_of_le_one_right p1 hY.2
  have q3 : (F1 + F2) / Y ≤ 8 * (F1 / Y + F2) := by
    rw [div_le_iff₀ hY0]
    have e : 8 * (F1 / Y + F2) * Y = 8 * F1 + 8 * Y * F2 := by field_simp
    rw [e]
    nlinarith [mul_le_mul_of_nonneg_right hY.1 p2]
  rw [e1] at h
  rw [e2]
  constructor
  · calc am * (F1 / Y + F2) ≤ am * ((F1 + F2) / Y) := by
          refine mul_le_mul_of_nonneg_left ?_ ha.1.le
          rw [add_div]
          linarith
      _ = am * (F1 + F2) / Y := by ring
      _ ≤ E / Y := div_le_div_of_nonneg_right h.1 hY0.le
  · have hap : 0 ≤ ap := ha.1.le.trans ha.2
    calc E / Y ≤ ap * (F1 + F2) / Y := div_le_div_of_nonneg_right h.2 hY0.le
      _ = ap * ((F1 + F2) / Y) := by ring
      _ ≤ ap * (8 * (F1 / Y + F2)) := mul_le_mul_of_nonneg_left q3 hap
      _ = 8 * ap * (F1 / Y + F2) := by ring

/-- The norm `‖·‖_{4,c}` does not increase when the masses are divided by `Y ≤ 1`. -/
private theorem unit_four {l : ℕ} [NeZero l] {c : Site l → ℝ} (hc : ∀ a, 0 < c a) {Y T : ℝ}
    (hY : 0 < Y ∧ Y ≤ 1) (hT : 0 ≤ T) (x z : Site l → ℂ) (h : ∀ a, ‖x a‖ ≤ T * ‖z a‖) :
    wNorm 4 (fun a => c a / Y) x ≤ T * wNorm 4 c z := by
  unfold wNorm
  have h0 : 0 ≤ ∑ a, c a ^ (1 - 4 / 2 : ℝ) * ‖z a‖ ^ (4 : ℝ) := Finset.sum_nonneg fun a _ =>
    mul_nonneg (Real.rpow_nonneg (hc a).le _) (Real.rpow_nonneg (norm_nonneg _) _)
  have hle : ∑ a, (c a / Y) ^ (1 - 4 / 2 : ℝ) * ‖x a‖ ^ (4 : ℝ) ≤
      T ^ (4 : ℝ) * ∑ a, c a ^ (1 - 4 / 2 : ℝ) * ‖z a‖ ^ (4 : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    have h1 : (c a / Y) ^ (1 - 4 / 2 : ℝ) ≤ c a ^ (1 - 4 / 2 : ℝ) := by
      refine Real.rpow_le_rpow_of_nonpos (hc a) ?_ (by norm_num)
      rw [le_div_iff₀ hY.1]
      exact mul_le_of_le_one_right (hc a).le hY.2
    have h2 : ‖x a‖ ^ (4 : ℝ) ≤ T ^ (4 : ℝ) * ‖z a‖ ^ (4 : ℝ) := by
      rw [← Real.mul_rpow hT (norm_nonneg _)]
      exact Real.rpow_le_rpow (norm_nonneg _) (h a) (by norm_num)
    calc (c a / Y) ^ (1 - 4 / 2 : ℝ) * ‖x a‖ ^ (4 : ℝ)
        ≤ c a ^ (1 - 4 / 2 : ℝ) * (T ^ (4 : ℝ) * ‖z a‖ ^ (4 : ℝ)) :=
          mul_le_mul h1 h2 (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg (hc a).le _)
      _ = _ := by ring
  have hx : 0 ≤ ∑ a, (c a / Y) ^ (1 - 4 / 2 : ℝ) * ‖x a‖ ^ (4 : ℝ) := Finset.sum_nonneg fun a _ =>
    mul_nonneg (Real.rpow_nonneg (div_pos (hc a) hY.1).le _)
      (Real.rpow_nonneg (norm_nonneg _) _)
  refine (Real.rpow_le_rpow hx hle (by norm_num)).trans_eq ?_
  rw [Real.mul_rpow (Real.rpow_nonneg hT _) h0, ← Real.rpow_mul hT]
  norm_num

/-- The norm `‖·‖_{4/3,c}` does not decrease when the masses are divided by `Y ≤ 1`. -/
private theorem unit_dual {l : ℕ} [NeZero l] {c : Site l → ℝ} (hc : ∀ a, 0 < c a) {Y : ℝ}
    (hY : 0 < Y ∧ Y ≤ 1) (x : Site l → ℂ) :
    wNorm (4 / 3) c x ≤ wNorm (4 / 3) (fun a => c a / Y) x := by
  unfold wNorm
  refine Real.rpow_le_rpow (Finset.sum_nonneg fun a _ => mul_nonneg (Real.rpow_nonneg (hc a).le _)
    (Real.rpow_nonneg (norm_nonneg _) _)) (Finset.sum_le_sum fun a _ => ?_) (by norm_num)
  refine mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (hc a).le ?_ (by norm_num))
    (Real.rpow_nonneg (norm_nonneg _) _)
  rw [le_div_iff₀ hY.1]
  exact mul_le_of_le_one_right (hc a).le hY.2

/-- The weighted bound (9.3) on a set of sites at the masses divided by `Y`, from the weighted
matrix of (17.2) on that set. -/
private theorem unit_weighted {l : ℕ} [NeZero l] (d d' : RespData l) (hc : ∀ a, 0 < d.mass a)
    {Y T : ℝ} (hY : 1 / 8 ≤ Y ∧ Y ≤ 1) (hmass : d'.mass = fun a => d.mass a / Y)
    (hh : d'.h = d.h / Y ^ 3) (hh0 : 0 ≤ d.h) (S : Matrix (Site l) (Site l) ℂ)
    (B : Finset (Site l)) (hB : B.Nonempty) (i : ℕ) (x : Site l → ℂ)
    (hmix : Evol.MixLe d.mass (Host.weighted d i B S) T) :
    wNorm 4 d'.mass (fun y => ((1 + Probe.rhoSet d' B y) ^ i : ℝ) *
        (S *ᵥ Probe.restrictTo B x) y) ≤
      64 ^ i * |T| * wNorm (4 / 3) d'.mass (Probe.restrictTo B x) := by
  have hY0 : 0 < Y := by linarith [hY.1]
  have hsq : Real.sqrt d'.h ≤ 64 * Real.sqrt d.h := by
    have h1 : d'.h ≤ 64 ^ 2 * d.h := by
      rw [hh, div_le_iff₀ (pow_pos hY0 3)]
      have h2 : (1 / 8 : ℝ) ^ 3 ≤ Y ^ 3 := pow_le_pow_left₀ (by norm_num) hY.1 3
      nlinarith [mul_le_mul_of_nonneg_left h2 hh0]
    refine (Real.sqrt_le_sqrt h1).trans_eq ?_
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
  have hrho : ∀ y, 0 ≤ Probe.rhoSet d' B y ∧
      1 + Probe.rhoSet d' B y ≤ 64 * (1 + Host.setDist B y * Real.sqrt d.h) := by
    intro y
    have e : Probe.rhoSet d' B y = B.inf' hB (d'.rho y) := by
      unfold Probe.rhoSet
      rw [dite_eq_left_of_eq_true (eq_true hB)]
    obtain ⟨b, hbB, hb⟩ : ∃ b ∈ B, (Anderson2D.torusDist y b : ℝ) = Host.setDist B y :=
      (Set.Nonempty.image (fun z => (Anderson2D.torusDist y z : ℝ))
        (Finset.coe_nonempty.2 hB)).csInf_mem ((Finset.finite_toSet B).image _)
    refine ⟨?_, ?_⟩
    · rw [e]
      exact Finset.le_inf' _ _ fun z _ => mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)
    · have h1 : Probe.rhoSet d' B y ≤ Host.setDist B y * (64 * Real.sqrt d.h) := by
        rw [e]
        refine (Finset.inf'_le _ hbB).trans ?_
        unfold RespData.rho
        rw [hb]
        exact mul_le_mul_of_nonneg_left hsq (hb ▸ Nat.cast_nonneg _)
      nlinarith
  have hind : diagonal (fun z => if z ∈ B then (1 : ℂ) else 0) *ᵥ Probe.restrictTo B x =
      Probe.restrictTo B x := by
    funext z
    rw [mulVec_diagonal]
    unfold Probe.restrictTo
    split_ifs <;> simp
  have hw : ∀ y, (Host.weighted d i B S *ᵥ Probe.restrictTo B x) y =
      (((1 + Host.setDist B y * Real.sqrt d.h) ^ i : ℝ) : ℂ) *
        (S *ᵥ Probe.restrictTo B x) y := fun y => by
    unfold Host.weighted
    rw [← mulVec_mulVec, hind, ← mulVec_mulVec, mulVec_diagonal]
  have h1 : wNorm 4 d'.mass (fun y => ((1 + Probe.rhoSet d' B y) ^ i : ℝ) *
        (S *ᵥ Probe.restrictTo B x) y) ≤
      64 ^ i * wNorm 4 d.mass (Host.weighted d i B S *ᵥ Probe.restrictTo B x) := by
    rw [hmass]
    refine unit_four hc ⟨hY0, hY.2⟩ (by positivity) _ _ fun y => ?_
    obtain ⟨h0, hle⟩ := hrho y
    have h2 : 0 ≤ 1 + Host.setDist B y * Real.sqrt d.h := by linarith
    rw [hw, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (by linarith) i),
      abs_of_nonneg (pow_nonneg h2 i), ← mul_assoc, ← mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith) hle i) (norm_nonneg _)
  have hn : ∀ c : Site l → ℝ, (∀ a, 0 ≤ c a) →
      0 ≤ wNorm (4 / 3) c (Probe.restrictTo B x) := fun c h =>
    Real.rpow_nonneg (Finset.sum_nonneg fun a _ => mul_nonneg (Real.rpow_nonneg (h a) _)
      (Real.rpow_nonneg (norm_nonneg _) _)) _
  have h3 : wNorm 4 d.mass (Host.weighted d i B S *ᵥ Probe.restrictTo B x) ≤
      |T| * wNorm (4 / 3) d'.mass (Probe.restrictTo B x) := by
    refine (hmix _).trans (mul_le_mul (le_abs_self _) ?_ (hn _ fun a => (hc a).le) (abs_nonneg _))
    rw [hmass]
    exact unit_dual hc ⟨hY0, hY.2⟩ _
  refine h1.trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left h3 (by positivity)

/-- The change of units at `s_w`, §25.3 [sub:common-path-3]: a root `ν` of `Y(H − E)` at energy `0`
gives the root `Yν` of `H` at the energy `E`, the gap is the same, and the state of size `u` is the
one in physical units. -/
theorem unit_root {l l' : ℕ} [NeZero l] [NeZero l'] (P : LiftData l l') {Y q : ℝ} (hY : 0 < Y)
    (hu : 1 ≤ P.u) (hh : 0 < P.h') (hs : RealSym P.base') {ν : Site l' → ℂ}
    (hP : ∀ x, P.ν x = (Y : ℂ) * ν x)
    {H : Matrix (Site l') (Site l') ℂ} (hH : H = (Y : ℂ) • (respHam' P.base' P.X' -
      ((4 - P.d' : ℝ) : ℂ) • (1 : Matrix (Site l') (Site l') ℂ)))
    (hν : IsPositiveRoot H 0 (Y ^ 2 * warmBeta P.u P.h') ν) (hq : 0 ≤ q ∧ q < 1)
    (hg : AnalyticGap (analyticQ (Host.green H (Y ^ 2 * warmBeta P.u P.h') ν)
      (Y ^ 2 * warmBeta P.u P.h')) q) :
    IsPositiveRoot (respHam' P.base' P.X') (4 - P.d') (warmBeta P.u P.h') P.ν ∧
      OpNormLe (analyticQ P.pen'⁻¹ (warmBeta P.u P.h')) q ∧
      P.dat' = physData (Host.resp (P.u / Y) (Y ^ 2 * warmBeta P.u P.h') H ν) Y := by
  have hu0 : 0 < P.u := by linarith
  have hY0 := hY.ne'
  have hpen : fieldPencil H 0 (Y ^ 2 * warmBeta P.u P.h') ν = (Y : ℂ) • P.pen' := by
    subst hH
    ext x y
    simp only [LiftData.pen', fieldPencil, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
      diagonal_apply, smul_eq_mul, hP]
    push_cast
    split_ifs <;> ring
  obtain ⟨hdet, hinv⟩ := unit_inv_smul (Y : ℂ) P.pen' (hpen ▸ hν.1)
  rw [← hpen] at hinv
  have hg' : P.pen'⁻¹ = (Y : ℂ) • Host.green H (Y ^ 2 * warmBeta P.u P.h') ν := hinv
  have hroot : IsPositiveRoot (respHam' P.base' P.X') (4 - P.d') (warmBeta P.u P.h') P.ν := by
    refine ⟨hdet, fun x => ?_, fun x => ?_⟩
    · change P.ν x = P.pen'⁻¹ x x
      rw [hg', Matrix.smul_apply, hP, smul_eq_mul]
      exact congrArg ((Y : ℂ) * ·) (hν.2.1 x)
    · rw [hP, Complex.im_ofReal_mul]
      exact mul_pos hY (hν.2.2 x)
  have hQ : analyticQ P.pen'⁻¹ (warmBeta P.u P.h') =
      analyticQ (Host.green H (Y ^ 2 * warmBeta P.u P.h') ν) (Y ^ 2 * warmBeta P.u P.h') := by
    rw [hg', unit_analyticQ]
  have hgapQ : AnalyticGap (analyticQ P.pen'⁻¹ (warmBeta P.u P.h')) q := by
    rw [hQ]
    exact hg
  refine ⟨hroot, fun v => hgapQ v, ?_⟩
  have hβ : warmBeta P.u P.h' = Grid.remVar (1 / P.u) (liftTime P.u P.h') :=
    (point_scale (l := l') hu hh).2.1
  have hgap : IsGappedRoot (respHam' P.base' P.X') (4 - P.d')
      (Grid.remVar (1 / P.u) (liftTime P.u P.h')) q P.ν := by
    rw [← hβ]
    exact ⟨hroot, hq.1, hq.2, hgapQ⟩
  have hfield : rootField' P.base' (4 - P.d') (1 / P.u) (P.X', liftTime P.u P.h') = P.ν :=
    (rootField_eq' (p := (P.X', liftTime P.u P.h')) hs hgap (by positivity)).2
  have e1 : P.dat'.m = P.u := by
    simp only [LiftData.dat', stateData', one_div_one_div]
  have e2 : P.dat'.β = warmBeta P.u P.h' := by
    simp only [LiftData.dat', stateData']
    exact hβ.symm
  have e3 : P.dat'.G = P.pen'⁻¹ := by
    simp only [LiftData.dat', stateData', stateG', LiftData.pen', hfield, ← hβ]
  have e4 : P.dat'.ν = P.ν := by
    simp only [LiftData.dat', stateData']
    exact hfield
  have f1 : (physData (Host.resp (P.u / Y) (Y ^ 2 * warmBeta P.u P.h') H ν) Y).m = P.u := by
    simp only [physData, Host.resp]
    field_simp
  have f2 : (physData (Host.resp (P.u / Y) (Y ^ 2 * warmBeta P.u P.h') H ν) Y).β =
      warmBeta P.u P.h' := by
    simp only [physData, Host.resp]
    field_simp
  have f3 : (physData (Host.resp (P.u / Y) (Y ^ 2 * warmBeta P.u P.h') H ν) Y).G =
      (Y : ℂ) • Host.green H (Y ^ 2 * warmBeta P.u P.h') ν := by
    simp only [physData, Host.resp]
  have f4 : (physData (Host.resp (P.u / Y) (Y ^ 2 * warmBeta P.u P.h') H ν) Y).ν = P.ν := by
    funext x
    simp only [physData, Host.resp, hP]
  exact unit_data (e1.trans f1.symm) (e2.trans f2.symm) (e3.trans (hg'.trans f3.symm))
    (e4.trans f4.symm)

/-- The form on cells at the size `u`: with `1/8 ≤ Y ≤ 1` the constants change by the factor `8` at
most, §25.3 [sub:common-path-3]. -/
theorem glueUnit_form {l : ℕ} [NeZero l] {K β Y am ap : ℝ} (hK : 0 < K) (hβ : 0 < β)
    (hY : 1 / 8 ≤ Y ∧ Y ≤ 1) {H : Matrix (Site l) (Site l) ℂ} (hH : RealSym H) {ν : Site l → ℂ}
    (hν : IsPositiveRoot H 0 β ν) (ha : 0 < am ∧ am ≤ ap) {G : CellGrid l}
    (h : Host.FormEquiv (SpatialData.ofResp (Host.resp K β H ν)) G am ap) :
    FormBounds (physData (Host.resp K β H ν) Y) G am (8 * ap) ∧
      ellOf (physData (Host.resp K β H ν) Y) = Real.sqrt (Y ^ 3 * (K / β)) := by
  have hY0 : 0 < Y := by linarith [hY.1]
  have hM := Host.resp_isMarkov hH hK hβ hν
  obtain ⟨hC, hmass, -, hh, -, -⟩ :=
    physData_scale (Host.resp K β H ν) hY0 hK hβ fun x => hν.2.2 x
  obtain ⟨d, hd⟩ : ∃ d, d = Host.resp K β H ν := ⟨_, rfl⟩
  have hm : d.m = K := by
    rw [hd]
    rfl
  have hdh : d.h = β / K := by
    rw [hd]
    rfl
  rw [← hd] at hM h hC hmass hh ⊢
  have hm' : (physData d Y).m = d.m * Y := by simp only [physData]
  have hmass' : (physData d Y).mass = fun a => d.mass a / Y := funext hmass
  have hLap : (physData d Y).Lap = Y⁻¹ • d.Lap := by
    ext a b
    simp only [RespData.Lap, RespData.T0, Matrix.sub_apply, Matrix.smul_apply, of_apply,
      diagonal_apply, hC, hmass, hm', smul_eq_mul]
    split_ifs <;> ring
  have hform : ∀ f, lapForm (physData d Y) f = lapForm d f / Y := fun f => by
    unfold lapForm
    rw [hLap, smul_mulVec, dotProduct_smul, smul_eq_mul, inv_mul_eq_div]
  refine ⟨fun f => ?_, ?_⟩
  · rw [hform, hmass', unit_energy d (hm ▸ hK.ne') hM]
    exact unit_cells G d.mass f (fun a => (hM.1 a).le) hY ha (h f)
  · rw [ellOf, hh, hdh, one_div, ← Real.sqrt_inv]
    refine congrArg Real.sqrt ?_
    field_simp

/-- The moments, the high data (15.1) [eq:F35] and the passive diagonal at the size `u`, for a
partition with cells of sides at most the diffusion length, §25.3 [sub:common-path-3]. -/
theorem unit_spatial (Mo : ℕ) (Cb Cv : ℕ → ℝ) : ∃ Ck : ℕ → ℝ, (∀ i, 0 ≤ Ck i) ∧
    ∀ (l : ℕ) [NeZero l] (K β Y CP : ℝ) (H : Matrix (Site l) (Site l) ℂ) (ν : Site l → ℂ),
    0 < K → 0 < β → 1 / 8 ≤ Y → Y ≤ 1 → RealSym H → IsPositiveRoot H 0 β ν →
    (∀ x, 1 / 2 ≤ (ν x).im ∧ (ν x).im ≤ 2) →
    Host.SpatialBounds (Host.resp K β H ν) (Finset.range (Mo + 1)) (Finset.range (Mo + 1)) Cb Cv →
    PassiveDiagLine (Host.resp K β H ν) CP →
    ∀ G : CellGrid l, G.Comparable (1 / 3) 1 (Real.sqrt (K / β)) →
      (∀ j ≤ Mo, (physData (Host.resp K β H ν) Y).J j ≤ Ck j) ∧
      (∀ i, 2 * i ≤ Mo → EntranceHigh (physData (Host.resp K β H ν) Y) i (Ck i) G) ∧
      PassiveDiagLine (physData (Host.resp K β H ν) Y) CP := by
  refine ⟨fun i => 8 ^ (6 * i) * (|Cb i| + |Cb (2 * i)| + |Cv i|), fun i => by positivity, ?_⟩
  intro l _ K β Y CP H ν hK hβ hY1 hY2 _ hν _ hSB hPD G hG
  have hY0 : 0 < Y := by linarith
  obtain ⟨hC, hmass, -, hh, hJ, -⟩ :=
    physData_scale (Host.resp K β H ν) hY0 hK hβ fun x => hν.2.2 x
  obtain ⟨d, hd⟩ : ∃ d, d = Host.resp K β H ν := ⟨_, rfl⟩
  have hm : d.m = K := by
    rw [hd]
    rfl
  have hdh : d.h = β / K := by
    rw [hd]
    rfl
  have hy : ∀ a, 0 < d.y a := by
    rw [hd]
    exact hν.2.2
  rw [← hd] at hSB hPD hC hmass hh hJ ⊢
  have hh0 : 0 < d.h := hdh ▸ div_pos hβ hK
  have hc : ∀ a, 0 < d.mass a := fun a => mul_pos hh0 (pow_pos (hy a) 2)
  have hJ0 : ∀ j, 0 ≤ d.J j := fun j => Real.iSup_nonneg fun a => Finset.sum_nonneg fun b _ =>
    mul_nonneg (mul_nonneg (hc b).le (pow_nonneg
      (mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)) _)) (sq_nonneg _)
  have hmom : ∀ j ≤ Mo, (physData d Y).J j ≤ 8 ^ (3 * j) * |Cb j| := fun j hj => by
    have h1 : d.J j ≤ |Cb j| :=
      (hSB.1 j (Finset.mem_range.2 (Nat.lt_succ_of_le hj))).trans (le_abs_self _)
    have h2 : Y / Y ^ (3 * j) ≤ 8 ^ (3 * j) := by
      rw [div_le_iff₀ (pow_pos hY0 _), ← mul_pow]
      exact hY2.trans (one_le_pow₀ (by linarith))
    rw [hJ, mul_div_assoc, mul_comm (8 ^ (3 * j) : ℝ)]
    exact mul_le_mul h1 h2 (div_nonneg hY0.le (pow_nonneg hY0.le _)) (abs_nonneg _)
  have hCk : ∀ (i : ℕ) (a : ℝ), 0 ≤ a → a ≤ |Cb i| + |Cb (2 * i)| + |Cv i| → ∀ k ≤ 6 * i,
      8 ^ k * a ≤ 8 ^ (6 * i) * (|Cb i| + |Cb (2 * i)| + |Cv i|) := fun i a ha hle k hk =>
    mul_le_mul (pow_le_pow_right₀ (by norm_num) hk) hle ha (by positivity)
  refine ⟨fun j hj => ?_, fun i hi => ⟨?_, ?_⟩, fun w hw x => ?_⟩
  · refine (hmom j hj).trans (hCk j _ (abs_nonneg _) ?_ _ (by omega))
    linarith [abs_nonneg (Cb (2 * j)), abs_nonneg (Cv j)]
  · refine (hmom (2 * i) hi).trans (hCk i _ (abs_nonneg _) ?_ _ (by omega))
    linarith [abs_nonneg (Cb i), abs_nonneg (Cv i)]
  · intro S hS I x
    obtain ⟨a1, w1, h10, -, hmem1, -, hup1⟩ := hG.1 I.1
    obtain ⟨a2, w2, h20, -, hmem2, -, hup2⟩ := hG.2 I.2
    have hcell : Probe.cellSet G I = Host.rect (a1, a2) w1 w2 := by
      ext z
      simp only [Probe.cellSet, Host.rect, CellGrid.cell, Finset.mem_filter, Finset.mem_univ,
        true_and, Prod.ext_iff, hmem1, hmem2]
    have hne : (Host.rect (a1, a2) w1 w2).Nonempty := by
      refine ⟨(a1, a2), Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩⟩
      simp only [sub_self, ZMod.val_zero]
      exact ⟨h10, h20⟩
    have hside : ∀ w : ℕ, (w : ℝ) ≤ 1 * Real.sqrt (K / β) → (w : ℝ) * Real.sqrt d.h ≤ 1 := by
      intro w hw
      rw [one_mul] at hw
      refine (mul_le_mul_of_nonneg_right hw (Real.sqrt_nonneg _)).trans_eq ?_
      rw [hdh, ← Real.sqrt_mul (div_pos hK hβ).le,
        show K / β * (β / K) = 1 by field_simp, Real.sqrt_one]
    have hmix := (hSB.2 i (Finset.mem_range.2 (by omega))).2 (a1, a2) w1 w2 h10 h20
      (hside w1 hup1) (hside w2 hup2)
    have hS' : Evol.MixLe d.mass (Host.weighted d i (Host.rect (a1, a2) w1 w2) S) (Cv i) := by
      rcases hS with rfl | hS
      · rw [hC]
        exact hmix.1
      · rw [Set.mem_singleton_iff.1 hS, hC]
        exact hmix.2
    rw [hcell]
    refine (unit_weighted d (physData d Y) hc ⟨hY1, hY2⟩ (funext hmass) hh hh0.le S _ hne i x
      hS').trans (mul_le_mul_of_nonneg_right ?_ ?_)
    · have e : (64 : ℝ) ^ i = 8 ^ (2 * i) := by
        rw [pow_mul]
        norm_num
      rw [e]
      refine hCk i _ (abs_nonneg _) ?_ _ (by omega)
      linarith [abs_nonneg (Cb i), abs_nonneg (Cb (2 * i))]
    · exact Real.rpow_nonneg (Finset.sum_nonneg fun a _ => mul_nonneg
        (Real.rpow_nonneg (hmass a ▸ (div_pos (hc a) hY0).le) _)
        (Real.rpow_nonneg (norm_nonneg _) _)) _
  · have hm' : (physData d Y).m = d.m * Y := by simp only [physData]
    have e : d.m * Y * (d.mass x / Y) = d.m * d.mass x := by field_simp
    rw [hC, hmass, hm', e]
    exact hPD w hw x

/-- (20.5) [eq:L6] and (17.3) [eq:W3] at the size `u`: with `1/8 ≤ Y ≤ 1` the same number of
directions and the constant `8C_w`, §25.3 [sub:common-path-3]. -/
theorem unit_lists {l : ℕ} [NeZero l] {K β Y cw Cw : ℝ} (hK : 0 < K) (hβ : 0 < β)
    (hY : 1 / 8 ≤ Y ∧ Y ≤ 1) (hC : 0 < Cw) {H : Matrix (Site l) (Site l) ℂ} (hH : RealSym H)
    {ν : Site l → ℂ} (hν : IsPositiveRoot H 0 β ν) {q : ℕ} {S : Matrix (Site l) (Fin q) ℝ}
    (h : ListOut (Host.resp K β H ν) S cw Cw) :
    ListOut (physData (Host.resp K β H ν) Y) S cw (8 * Cw) := by
  have hY0 : 0 < Y := by linarith [hY.1]
  obtain ⟨-, hmass, -, -, -, hR⟩ :=
    physData_scale (Host.resp K β H ν) hY0 hK hβ fun x => hν.2.2 x
  obtain ⟨d, hd⟩ : ∃ d, d = Host.resp K β H ν := ⟨_, rfl⟩
  have hc : ∀ a, 0 ≤ d.mass a := by
    rw [hd]
    exact fun a => mul_nonneg (div_pos hβ hK).le (sq_nonneg _)
  rw [← hd] at h hmass hR ⊢
  obtain ⟨r, B, hr, hB, hU, hGr, h4⟩ := h
  have hs : Real.sqrt Y ≠ 0 := (Real.sqrt_pos.2 hY0).ne'
  have hss : Real.sqrt Y * Real.sqrt Y = Y := Real.mul_self_sqrt hY0.le
  have hU' : srcU (physData d Y) (S * ((Real.sqrt Y)⁻¹ • B)) = srcU d (S * B) := by
    have e : ∀ (e : RespData l) (M : Matrix (Site l) (Fin r) ℝ),
        srcU e M = Return.Rmat e * e.G * M.map Complex.ofReal := fun _ _ => rfl
    have e' : (S * ((Real.sqrt Y)⁻¹ • B)).map Complex.ofReal =
        ((Real.sqrt Y : ℂ))⁻¹ • (S * B).map Complex.ofReal := by
      rw [Matrix.mul_smul]
      ext a b
      simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_mul,
        Complex.ofReal_inv]
    rw [e, e, hR, e', Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      mul_inv_cancel₀ (by exact_mod_cast hs), one_smul]
  have hGr' : srcGram (physData d Y) (S * ((Real.sqrt Y)⁻¹ • B)) = 1 := by
    have e : (physData d Y).G.map Complex.im = Y • d.G.map Complex.im := by
      ext a b
      simp only [physData, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul,
        Complex.im_ofReal_mul]
    have e1 : (Real.sqrt Y)⁻¹ * (Real.sqrt Y)⁻¹ * Y = 1 := by
      field_simp
      rw [sq, hss]
    rw [← hGr]
    unfold srcGram
    rw [e, Matrix.mul_smul S, Matrix.transpose_smul, Matrix.smul_mul, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul, Matrix.mul_smul, Matrix.smul_mul, smul_smul, e1, one_smul]
  refine ⟨r, (Real.sqrt Y)⁻¹ • B, hr, fun v => ?_, ?_, hGr', fun v => ?_⟩
  · have e : ∑ j, (((Real.sqrt Y)⁻¹ • B) *ᵥ v) j ^ 2 = Y⁻¹ * ∑ j, (B *ᵥ v) j ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [smul_mulVec, Pi.smul_apply, smul_eq_mul, mul_pow, inv_pow, sq (Real.sqrt Y), hss]
    have hYi : Y⁻¹ ≤ 8 := by
      rw [inv_le_comm₀ hY0 (by norm_num)]
      linarith [hY.1]
    rw [e, mul_assoc]
    exact mul_le_mul hYi (hB v) (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by norm_num)
  · rw [hU']
    exact hU
  · have e : ∑ x, ‖(srcU d (S * B) *ᵥ v) x‖ ^ 4 / (physData d Y).mass x =
        Y * ∑ x, ‖(srcU d (S * B) *ᵥ v) x‖ ^ 4 / d.mass x := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [hmass, div_div_eq_mul_div]
      ring
    have h0 : 0 ≤ ∑ x, ‖(srcU d (S * B) *ᵥ v) x‖ ^ 4 / d.mass x :=
      Finset.sum_nonneg fun x _ => div_nonneg (pow_nonneg (norm_nonneg _) _) (hc x)
    rw [hU', e]
    calc _ ≤ ∑ x, ‖(srcU d (S * B) *ᵥ v) x‖ ^ 4 / d.mass x :=
          mul_le_of_le_one_left h0 hY.2
      _ ≤ Cw * (∑ j, ‖v j‖ ^ 2) ^ 2 := h4 v
      _ ≤ 8 * Cw * (∑ j, ‖v j‖ ^ 2) ^ 2 :=
          mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)

end AndersonEdge
