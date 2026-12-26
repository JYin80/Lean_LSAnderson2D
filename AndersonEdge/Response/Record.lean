module

public import AndersonEdge.Leg.Theorem
public import AndersonEdge.Sources.Start
public import AndersonEdge.Returns.Elapsed

/-!
# The incoming record of a leg

§34.1 [sub:response-1]: the incoming assumptions of Proposition 17 [pr:continuation] at one state,
with free constants, the passage to the hypotheses of a leg for all sites, and the output of a leg
as the record of the next one.
-/

@[expose] public section

open Matrix MeasureTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Probe

noncomputable section

namespace AndersonEdge

/-- The incoming record at one state `(Z, s)` of the matrix `H₀`: the assumptions of §15.1
[sub:continuation-1] in the form of §34.1 [sub:response-1], with the entry scale `b`, the empirical
error `e` around `m₀`, and the partition `G`. -/
structure StartState {l : ℕ} [NeZero l] (c : LegLow) (k : ℕ) (Ck b e : ℝ) (m₀ : ℂ)
    (G : Spatial.CellGrid l) (H0 : Matrix (Site l) (Site l) ℂ) (E γ s : ℝ) (Z : Site l → ℝ) :
    Prop where
  /-- There is a positive root with a strict gap. -/
  root : (Z, s) ∈ rootDomain' H0 E γ
  /-- `‖Q_r‖ ≤ q_i`. -/
  gap : OpNormLe (analyticQ (stateData' H0 E γ (Z, s)).G (stateData' H0 E γ (Z, s)).β) c.qin
  /-- `log(2 + |G_r(x, z)| + 1/y_x(r)) ≤ b_r`. -/
  cap : ∀ x z, Real.log (2 + (‖(stateData' H0 E γ (Z, s)).G x z‖ +
    1 / (stateData' H0 E γ (Z, s)).y x)) ≤ b
  /-- `y₋ ≤ Im m₀ ≤ Y_p`. -/
  center : c.ym ≤ m₀.im ∧ m₀.im ≤ c.Yp
  /-- The empirical error around `m₀`. -/
  emp : EmpErr (stateData' H0 E γ (Z, s)) m₀ c.ρ₀ e
  /-- The partition is comparable to the diffusion length. -/
  part_cmp : G.Comparable c.κm c.κp (ellOf (stateData' H0 E γ (Z, s)))
  /-- The two-sided form comparison. -/
  form : FormBounds (stateData' H0 E γ (Z, s)) G c.b c.B
  /-- The low moments. -/
  moments : ∀ j ∈ c.low, (stateData' H0 E γ (Z, s)).J j ≤ c.K j
  /-- The high data (15.1) [eq:F35]. -/
  high : EntranceHigh (stateData' H0 E γ (Z, s)) k Ck G

section Leg

variable {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

/-- The choice "all labels and the certain event" of §34.1 [sub:response-1], and the clock
`s_0 = r + X`, `r ≥ 60 log u`, of a leg that starts at the elapsed time `r`. -/
structure Leg.FromRest (L : Leg l n Ωs) (r X : ℝ) : Prop where
  /-- `p = 1 + log L²`. -/
  volume : L.p = pVol l
  /-- All sites are labels. -/
  lab : L.lab = id
  /-- `b_* = 0`. -/
  bs : L.bs = 0
  /-- The event of the labels is the certain event. -/
  sure : L.Hev = Set.univ
  /-- The first node is the elapsed time `r`. -/
  clock : 0 ≤ X ∧ L.t 0 = r + X
  /-- `r ≥ 60 log u`. -/
  late : 60 * Real.log L.uSize ≤ r

/-- The record of a leg on its entrance event. -/
def Leg.Starts (L : Leg l n Ωs) (c : LegLow) (k : ℕ) (Ck : ℝ) : Prop :=
  L.A.Nonempty ∧ ∀ ω ∈ L.A,
    StartState c k Ck L.bi L.ei L.m₀ L.part (L.H0 ω) L.E L.γ (L.t 0) (L.z₀ ω)

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The state at the index `0` is the state of the start potential at the first time. -/
private theorem record_dat_zero (L : Leg l n Ωs) (ω : GridSpace (Site l) n Ωs) :
    L.dat ω 0 = stateData' (L.H0 ω) L.E L.γ (L.z₀ ω, L.t 0) := by
  simp only [Run.dat, Run.st, frozenSeq]

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The correlation length of the state at a node is `ue^{s/2}`. -/
private theorem record_ellOf (L : Leg l n Ωs) (hγ : 0 < L.γ) (ω : GridSpace (Site l) n Ωs)
    (j : ℕ) : ellOf (L.dat ω j) = Spatial.ellAt L.uSize (L.t j) := by
  have hm : (L.dat ω j).m = L.uSize := by rw [Run.dat, stateData', Leg.uSize]
  have hβ : (L.dat ω j).β = Real.exp (-L.t j) / L.uSize := by
    rw [Run.dat, stateData', remVar, Leg.uSize]
    field_simp
  have hu : 0 < L.uSize := one_div_pos.2 hγ
  rw [Return.ellOf_eq_ellAt (L.dat ω j) (L.t j) (by rwa [hm]) (by rw [hβ, hm]), hm]

/-- The record on a nonempty event is the same as the low and the high data of Proposition 17
[pr:continuation]. -/
theorem starts_low {c : LegLow} {k : ℕ} {Ck : ℝ} (L : Leg l n Ωs) :
    L.Starts c k Ck ↔ L.A.Nonempty ∧ L.Low c ∧ L.High k Ck := by
  have h0 := record_dat_zero L
  constructor
  · rintro ⟨hne, h⟩
    refine ⟨hne, ?_, fun ω hω => by rw [h0]; exact (h ω hω).high⟩
    exact
      { root := fun ω hω => (h ω hω).root
        gap := fun ω hω => by rw [h0]; exact (h ω hω).gap
        cap := fun ω hω => by rw [h0]; exact (h ω hω).cap
        center := hne.elim fun ω hω => (h ω hω).center
        emp := fun ω hω => by rw [h0]; exact (h ω hω).emp
        part_cmp := fun ω hω => by rw [h0]; exact (h ω hω).part_cmp
        form := fun ω hω => by rw [h0]; exact (h ω hω).form
        moments := fun ω hω => by rw [h0]; exact (h ω hω).moments }
  · rintro ⟨hne, hl, hh⟩
    refine ⟨hne, fun ω hω => ?_⟩
    exact
      { root := hl.root ω hω
        gap := by rw [← h0]; exact hl.gap ω hω
        cap := by rw [← h0]; exact hl.cap ω hω
        center := hl.center
        emp := by rw [← h0]; exact hl.emp ω hω
        part_cmp := by rw [← h0]; exact hl.part_cmp ω hω
        form := by rw [← h0]; exact hl.form ω hω
        moments := by rw [← h0]; exact hl.moments ω hω
        high := by rw [← h0]; exact hh ω hω }

/-- For all sites the comparison (15.2) [eq:labels] holds for every list of orders up to every
index. -/
theorem starts_cmp (L : Leg l n Ωs) {r X : ℝ} (hF : L.FromRest r X) (orders : Finset ℕ)
    (τ : GridSpace (Site l) n Ωs → ℕ) : L.Cmp orders τ := by
  intro ω _ j _ _ _
  rw [hF.lab, hF.bs]
  refine labels_id (L.dat ω j) ?_ orders
  rw [hF.volume, pVol]
  have h : (1 : ℝ) ≤ (l : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast NeZero.one_le)
  linarith [Real.log_nonneg h]

/-- `x^m ≤ 1 + x^n` for `x ≥ 0` and `m ≤ n`. -/
private theorem record_pow_le {x : ℝ} (hx : 0 ≤ x) {m n : ℕ} (h : m ≤ n) : x ^ m ≤ 1 + x ^ n := by
  rcases le_total x 1 with h1 | h1
  · linarith [pow_le_one₀ hx h1 (n := m), pow_nonneg hx n]
  · linarith [pow_le_pow_right₀ h1 h]

/-- `J_i ≤ J_0 + J_j` for `i ≤ j` and nonnegative masses. -/
private theorem record_moment_le {d : RespData l} (hd : ∀ a, 0 ≤ d.mass a) {i j : ℕ}
    (h : i ≤ j) : d.J i ≤ d.J 0 + d.J j := by
  have hle : ∀ (k : ℕ) (a : Site l),
      ∑ b, d.mass b * d.rho a b ^ (2 * k) * d.D a b ^ 2 ≤ d.J k := fun k a =>
    le_ciSup (f := fun a => ∑ b, d.mass b * d.rho a b ^ (2 * k) * d.D a b ^ 2)
      (Set.finite_range _).bddAbove a
  refine ciSup_le fun a => le_trans ?_ (add_le_add (hle 0 a) (hle j a))
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun b _ => ?_
  have h1 := record_pow_le (detect_rho_nonneg d a b) (Nat.mul_le_mul_left 2 h)
  calc _ ≤ d.mass b * (1 + d.rho a b ^ (2 * j)) * d.D a b ^ 2 := by
        have := hd b
        gcongr
    _ = _ := by rw [Nat.mul_zero, pow_zero]; ring

/-- The weighted `L⁴` norm is monotone in the modulus. -/
private theorem record_wNorm_mono {c : Site l → ℝ} (hc : ∀ a, 0 ≤ c a) {x z : Site l → ℂ}
    (h : ∀ a, ‖x a‖ ≤ ‖z a‖) : wNorm 4 c x ≤ wNorm 4 c z := by
  unfold wNorm
  refine Real.rpow_le_rpow (Finset.sum_nonneg fun a _ => mul_nonneg (Real.rpow_nonneg (hc a) _)
    (Real.rpow_nonneg (norm_nonneg _) _)) (Finset.sum_le_sum fun a _ => ?_) (by norm_num)
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) (h a) (by norm_num))
    (Real.rpow_nonneg (hc a) _)

/-- The high data (15.1) [eq:F35] pass to a lower order, so that the orders of a fixed number of
legs may be chosen from the last leg to the first. -/
theorem high_mono {d : RespData l} (hd : ∀ a, 0 ≤ d.mass a) {k k' : ℕ} (hk : k' ≤ k) {C : ℝ}
    {G : Spatial.CellGrid l} (h : EntranceHigh d k C G) : EntranceHigh d k' (d.J 0 + C) G := by
  obtain ⟨hJ, hW⟩ := h
  refine ⟨(record_moment_le hd (Nat.mul_le_mul_left 2 hk)).trans (by linarith), ?_⟩
  intro S hS I x
  have hρ := detect_rhoSet_nonneg d (cellSet G I)
  refine (record_wNorm_mono hd fun y => ?_).trans ((hW S hS I x).trans
    (mul_le_mul_of_nonneg_right ?_ (continuationTheoremSteps_wNorm_nonneg _ hd _)))
  · rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (by linarith [hρ y]) _),
      abs_of_nonneg (pow_nonneg (by linarith [hρ y]) _)]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith [hρ y]) hk) (norm_nonneg _)
  · have h0 : 0 ≤ d.J 0 := Real.iSup_nonneg fun a => Finset.sum_nonneg fun b _ =>
      mul_nonneg (mul_nonneg (hd b) (pow_nonneg (detect_rho_nonneg d a b) _)) (sq_nonneg _)
    linarith

/-- The low data after a leg: the gap `q'`, the constants of the output and the wider partition. -/
def nextLow (c : LegLow) (O : LegOut) (q' : ℝ) : LegLow :=
  { c with qin := q', b := O.bf, B := O.Bf, κm := 1 / 4, κp := 4, K := O.K }

/-- The output constants are admissible low data of the next leg. -/
theorem nextLow_ok {c : LegLow} (hc : c.Ok) {O : LegOut} (hO : O.Holds) {q' : ℝ}
    (hq : 0 ≤ q' ∧ q' < 1) : (nextLow c O q').Ok :=
  { gap := hq
    side := hc.side
    form := hO.form
    part := by constructor <;> norm_num [nextLow]
    center := hc.center
    lab := hc.lab
    orders := hc.orders }

/-- The output of a leg at a node `j` is the record of the next leg, with the entry scale of (34.1)
[eq:L15] and the empirical error increased by `C_D√(p/u)`. -/
theorem next_start {c : LegLow} {O : LegOut} {q q' Ch CD ε N0 AF D : ℝ} {k : ℕ} (L : Leg l n Ωs)
    (hL : L.Adm c ε N0 AF D) (hc : c.ym ≤ L.m₀.im ∧ L.m₀.im ≤ c.Yp) {ω : GridSpace (Site l) n Ωs}
    {j : ℕ} (hj : j ≤ L.nT) (h : LegGood c O q k Ch CD L ω j)
    (hq : OpNormLe (analyticQ (L.dat ω j).G (L.dat ω j).β) q') :
    StartState (nextLow c O q') k Ch (O.C * (1 + L.bi + L.bs) + CD * L.dev j)
      (L.ei + CD * √(L.p / L.uSize)) L.m₀ (L.Gs j) (L.H0 ω) L.E L.γ (L.t j) (L.st ω j).2 := by
  have hγ : 0 < L.γ := hL.grid.1
  have hℓ := record_ellOf L hγ ω j
  have hcmp : (L.Gs j).Comparable (1 / 4) 4 (ellOf (L.dat ω j)) := by
    rw [hℓ]
    refine i9_comp_mono (L.Gs j) ?_ (by norm_num) (by norm_num) (hL.cells j hj)
    unfold Spatial.ellAt Leg.uSize
    positivity
  exact
    { root := h.root
      gap := hq
      cap := h.entry
      center := hc
      emp := h.emp
      part_cmp := hcmp
      form := h.form _ hcmp
      moments := h.moments
      high := h.high _ hcmp }

end Leg

end AndersonEdge
