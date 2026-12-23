module

public import Anderson2D.Spatial.Interp

/-!
# The action on a frozen node track

The jump maps at the returns, the node track with its step data and incoming traces, the
action and the free energy of a path, the epochs and pieces of §6.2.3, and the estimates
(6.8), (6.9), the transport bound and (6.13).
-/

@[expose] public section

open Matrix MeasureTheory
open Anderson2D Anderson2D.Flow

noncomputable section

namespace Anderson2D.Spatial

section Objects

variable {l : ℕ} [NeZero l]

namespace CellGrid

variable (G : CellGrid l)

/-- The jump map `𝒯f = F + (a⁺/a⁻)(f − F)` of (6.2), `a = √c`, `F` the
`c⁺`-means of `f` on the cells. -/
def jumpMap (cm cp f : Site l → ℝ) : Site l → ℝ := fun a =>
  G.cellMean cp f (G.cell a) +
    Real.sqrt (cp a) / Real.sqrt (cm a) * (f a - G.cellMean cp f (G.cell a))

/-- (6.2) at one return with error `λ`: `sup_I ‖1_I(a⁺ − a⁻)‖₂ ≤ λ` and
`|E⁺(f) − E⁻(𝒯f)| ≤ λ𝒟_{c⁺}(f)`. -/
def ReturnHyp (dm dp : SpatialData l) (lam : ℝ) : Prop :=
  (∀ I, Real.sqrt (∑ a, if G.cell a = I then
      (Real.sqrt (dp.c a) - Real.sqrt (dm.c a)) ^ 2 else 0) ≤ lam) ∧
    ∀ f, |dp.energy f - dm.energy (G.jumpMap dm.c dp.c f)| ≤ lam * G.form dp.c f

/-- (6.22) at one return: `sup_I √h ‖1_I(ν⁺ − ν⁻)‖₂ + ‖Q⁺ − Q⁻‖ ≤ λ`. -/
def ReturnFieldHyp (rm rp : RespData l) (lam : ℝ) : Prop :=
  ∃ t₁ t₂ : ℝ, t₁ + t₂ ≤ lam ∧
    (∀ I, Real.sqrt rp.h *
      Real.sqrt (∑ a, if G.cell a = I then ‖rp.ν a - rm.ν a‖ ^ 2 else 0) ≤ t₁) ∧
    OpNormLe (analyticQ rp.G rp.β - analyticQ rm.G rm.β) t₂

end CellGrid

/-- A node track: the data frozen on each step `[s_j, s_{j+1})`, the incoming trace at each
node, the node times, the return nodes and the grid of each jump map. -/
structure Track (l : ℕ) [NeZero l] where
  /-- The data on the step `[s_j, s_{j+1})`. -/
  dat : ℕ → SpatialData l
  /-- The incoming trace at node `j` (before a return at `j`). -/
  pre : ℕ → SpatialData l
  /-- The node times. -/
  s : ℕ → ℝ
  /-- The return nodes. -/
  ret : Finset ℕ
  /-- The comparable grid of the jump map at each return. -/
  grid : ℕ → CellGrid l

namespace Track

variable (T : Track l)

/-- Off the returns the incoming trace is the step data. -/
def Consistent : Prop := ∀ j, j ∉ T.ret → T.pre j = T.dat j

/-- An admissible path on nodes `0 … k` (§6.2.1): the piece `z j` is `C¹` on
`[s_j, s_{j+1}]`; at an interior node it is continuous, or `z(t_j^−) = 𝒯_j z(t_j^+)`. -/
def Admissible (k : ℕ) (z : ℕ → ℝ → Site l → ℝ) : Prop :=
  (∀ j < k, ContDiffOn ℝ 1 (z j) (Set.Icc (T.s j) (T.s (j + 1)))) ∧
    ∀ j, 0 < j → j < k → z (j - 1) (T.s j) =
      if j ∈ T.ret then (T.grid j).jumpMap (T.pre j).c (T.dat j).c (z j (T.s j))
      else z j (T.s j)

/-- The action `A_t(z) = E_i(z(i)) + ∫ ‖ż‖²_s ds` of §6.2.1, `c` frozen on each
step. -/
def action (k : ℕ) (z : ℕ → ℝ → Site l → ℝ) : ℝ :=
  (T.dat 0).energy (z 0 (T.s 0)) +
    ∑ j ∈ Finset.range k, ∫ u in T.s j..T.s (j + 1), (T.dat j).sqNorm (deriv (z j) u)

/-- The endpoint `z(t)` at node `k`: the left trace of the last step. -/
def endVal (k : ℕ) (z : ℕ → ℝ → Site l → ℝ) : Site l → ℝ := z (k - 1) (T.s k)

/-- `𝔉_t(g) = inf_{z(t) = g} A_t(z)` of §6.2.1. -/
def freeEnergy (k : ℕ) (g : Site l → ℝ) : ℝ :=
  sInf {A | ∃ z, T.Admissible k z ∧ T.endVal k z = g ∧ A = T.action k z}

/-- (6.1) between the outgoing trace at node `v` and the incoming trace at a
later node `u ≤ k`, with no return strictly between:
`|log(c_u^−(a)/c_v(a)) + (s_u − s_v)| ≤ η(1 + s_u − s_v)`. -/
def MassDrift (η : ℝ) (k : ℕ) : Prop :=
  ∀ v u, v < u → u ≤ k → (∀ j ∈ T.ret, ¬ (v < j ∧ j < u)) → ∀ a,
    |Real.log ((T.pre u).c a / (T.dat v).c a) + (T.s u - T.s v)| ≤ η * (1 + (T.s u - T.s v))

/-- The returns reached by node `k` (§6.2.1): (6.2) with errors `λ_j`
on comparable grids, gaps at least `d₀`, and `∑ λ_j ≤ Λ`. -/
def Returns (m κm κp d₀ Λ : ℝ) (lam : ℕ → ℝ) (k : ℕ) : Prop :=
  (∀ j ∈ T.ret, 0 < j → j ≤ k → (T.grid j).Comparable κm κp (ellAt m (T.s j)) ∧
    (T.grid j).ReturnHyp (T.pre j) (T.dat j) (lam j)) ∧
  (∀ j ∈ T.ret, ∀ j' ∈ T.ret, j < j' → d₀ ≤ T.s j' - T.s j) ∧
  ∑ j ∈ T.ret.filter (fun j => 0 < j ∧ j ≤ k), lam j ≤ Λ

/-- The basic data of §6.1.3 on nodes `0 … k`: Markov data, cell masses in
`[mlo, mhi]` on every comparable grid, the window `2 ≤ ℓ_i`, `ℓ_t ≤ L`, the incoming form
comparison `b_in𝒟 ≤ E_i ≤ B_in𝒟` on one comparable grid, and incoming `J₀ ≤ J0`, `J₆₀ ≤ J60`. -/
def BasicHyp (m κm κp mlo mhi bin Bin J0 J60 : ℝ) (k : ℕ) : Prop :=
  (∀ j ≤ k, (T.dat j).IsMarkov ∧ (T.pre j).IsMarkov) ∧
  (∀ j ≤ k, ∀ G : CellGrid l, G.Comparable κm κp (ellAt m (T.s j)) → ∀ I,
    mlo ≤ G.cellMass (T.dat j).c I ∧ G.cellMass (T.dat j).c I ≤ mhi ∧
    mlo ≤ G.cellMass (T.pre j).c I ∧ G.cellMass (T.pre j).c I ≤ mhi) ∧
  2 ≤ ellAt m (T.s 0) ∧ ellAt m (T.s k) ≤ l ∧
  (∃ G : CellGrid l, G.Comparable κm κp (ellAt m (T.s 0)) ∧ ∀ f,
    bin * G.form (T.dat 0).c f ≤ (T.dat 0).energy f ∧
      (T.dat 0).energy f ≤ Bin * G.form (T.dat 0).c f) ∧
  (T.dat 0).Jmom (ellAt m (T.s 0)) 0 ≤ J0 ∧ (T.dat 0).Jmom (ellAt m (T.s 0)) 60 ≤ J60

/-- The epoch of node `j` (§6.2.2): the `m` with
`s_0 + 2m log 2 ≤ s_j < s_0 + 2(m + 1) log 2`. -/
def epoch (j : ℕ) : ℕ := ⌊(T.s j - T.s 0) / (2 * Real.log 2)⌋₊

/-- Node `j` starts a piece (§6.2.3): `j = 0`, the epoch changes at `j`, or `j` is
a return. -/
def PieceStart (j : ℕ) : Prop := j = 0 ∨ T.epoch (j - 1) ≠ T.epoch j ∨ j ∈ T.ret

open scoped Classical in
/-- The piece starts among the nodes `0 … k − 1`. -/
def pieceStarts (k : ℕ) : Finset ℕ := (Finset.range k).filter fun j => T.PieceStart j

open scoped Classical in
/-- The steps `j < k` of the piece that starts at node `p`. -/
def pieceSteps (k p : ℕ) : Finset ℕ :=
  (Finset.range k).filter fun j => p ≤ j ∧ ∀ i ∈ Finset.Ioc p j, ¬ T.PieceStart i

/-- The lifted interpolant `u_m↑` of epoch `m` (§6.2.2) of the incoming cell means
of `f`, at dyadic depth `n`. -/
def epochField (n ep : ℕ) (f : Site l → ℝ) : Site l → ℝ :=
  interpLift l n (interpU n (interpCoarse l n (T.dat 0).c f) ep)

/-- `H_J(z)²` of §6.2.3 for the piece `J` that starts at node `p`: the squared
`L²(μ_J)` norm, `μ_J = c_{s_p}`, of `sup_{s ∈ J} |z(s) − u_m↑|`, `m` the epoch of `p`. -/
def pieceHsq (k n p : ℕ) (z : ℕ → ℝ → Site l → ℝ) : ℝ :=
  ∑ a, (T.dat p).c a * sSup {x | ∃ j ∈ T.pieceSteps k p, ∃ u ∈ Set.Icc (T.s j) (T.s (j + 1)),
    x = |z j u a - T.epochField n (T.epoch p) (z 0 (T.s 0)) a|} ^ 2

/-- `q_J(z)² = ∫_J ‖ż‖²` in `L²(μ_J)` of §6.2.3, for the piece that starts at
node `p`. -/
def pieceQsq (k p : ℕ) (z : ℕ → ℝ → Site l → ℝ) : ℝ :=
  ∑ j ∈ T.pieceSteps k p, ∫ u in T.s j..T.s (j + 1), ∑ a, (T.dat p).c a * deriv (z j) u a ^ 2


end Track

end Objects

/-! ### Auxiliary estimates -/

section ActionAux

variable {l : ℕ} [NeZero l]

/-- Minkowski's inequality for finite sums. -/
private theorem action_l2_add {ι : Type*} (s : Finset ι) (f g : ι → ℝ) :
    Real.sqrt (∑ i ∈ s, (f i + g i) ^ 2) ≤
      Real.sqrt (∑ i ∈ s, f i ^ 2) + Real.sqrt (∑ i ∈ s, g i ^ 2) := by
  have hf := Real.sqrt_nonneg (∑ i ∈ s, f i ^ 2)
  have hg := Real.sqrt_nonneg (∑ i ∈ s, g i ^ 2)
  have hf2 := Real.sq_sqrt (Finset.sum_nonneg (s := s) fun i _ => sq_nonneg (f i))
  have hg2 := Real.sq_sqrt (Finset.sum_nonneg (s := s) fun i _ => sq_nonneg (g i))
  have hcs : ∑ i ∈ s, f i * g i ≤
      Real.sqrt (∑ i ∈ s, f i ^ 2) * Real.sqrt (∑ i ∈ s, g i ^ 2) := by
    rw [← Real.sqrt_mul (Finset.sum_nonneg fun i _ => sq_nonneg (f i))]
    exact (le_abs_self _).trans (Real.abs_le_sqrt (Finset.sum_mul_sq_le_sq_mul_sq s f g))
  rw [Real.sqrt_le_left (by positivity)]
  have e : ∑ i ∈ s, (f i + g i) ^ 2 =
      (∑ i ∈ s, f i ^ 2) + 2 * (∑ i ∈ s, f i * g i) + ∑ i ∈ s, g i ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [e]
  nlinarith

/-- The Cauchy–Schwarz inequality for finite sums, with square roots. -/
private theorem action_abs_sum_mul {ι : Type*} (s : Finset ι) (f g : ι → ℝ) :
    |∑ i ∈ s, f i * g i| ≤ Real.sqrt (∑ i ∈ s, f i ^ 2) * Real.sqrt (∑ i ∈ s, g i ^ 2) := by
  rw [← Real.sqrt_mul (Finset.sum_nonneg fun i _ => sq_nonneg (f i))]
  exact Real.abs_le_sqrt (Finset.sum_mul_sq_le_sq_mul_sq s f g)

/-- The weighted norm `√(∑_a c(a) f_a²)`, `c ≥ 0`, is the norm of a continuous linear map into
`ℓ²`. -/
private theorem action_wnorm (c : Site l → ℝ) (hc : ∀ a, 0 ≤ c a) :
    ∃ L : (Site l → ℝ) →L[ℝ] EuclideanSpace ℝ (Site l),
      ∀ f, ‖L f‖ = Real.sqrt (∑ a, c a * f a ^ 2) := by
  refine ⟨(PiLp.continuousLinearEquiv 2 ℝ (fun _ : Site l => ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun a => Real.sqrt (c a) • ContinuousLinearMap.proj a), fun f => ?_⟩
  rw [EuclideanSpace.norm_eq]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  simp [Real.norm_eq_abs, sq_abs, mul_pow, Real.sq_sqrt (hc a)]

/-- A function that agrees on `(a, b)` with a function continuous on `[a, b]` is integrable on
`[a, b]`. -/
private theorem action_ii_of_eqOn {E : Type*} [NormedAddCommGroup E] {f g : ℝ → E} {a b : ℝ}
    (hab : a ≤ b) (hg : ContinuousOn g (Set.Icc a b)) (h : Set.EqOn f g (Set.Ioo a b)) :
    IntervalIntegrable f MeasureTheory.volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hab]
  exact (hg.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self).congr_fun h.symm measurableSet_Ioo

/-- On `(a, b)` the derivative of a `C¹` function on `[a, b]` is its derivative within
`[a, b]`. -/
private theorem action_deriv_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {a b : ℝ} : Set.EqOn (deriv f) (derivWithin f (Set.Icc a b)) (Set.Ioo a b) :=
  fun _ hu => (derivWithin_of_mem_nhds (Icc_mem_nhds hu.1 hu.2)).symm

/-- `u ↦ φ(u)√(∑_a c(a) ḟ(u)_a²)` is integrable on a step `[a, b]` of a `C¹` path. -/
private theorem action_ii_step (f : ℝ → Site l → ℝ) {a b : ℝ} (hab : a < b)
    (hf : ContDiffOn ℝ 1 f (Set.Icc a b)) (φ : ℝ → ℝ) (hφ : Continuous φ) (c : Site l → ℝ) :
    IntervalIntegrable (fun u => φ u * Real.sqrt (∑ x, c x * deriv f u x ^ 2))
      MeasureTheory.volume a b := by
  have hd : ContinuousOn (derivWithin f (Set.Icc a b)) (Set.Icc a b) :=
    hf.continuousOn_derivWithin (uniqueDiffOn_Icc hab) le_rfl
  refine action_ii_of_eqOn hab.le
    (g := fun u => φ u * Real.sqrt (∑ x, c x * derivWithin f (Set.Icc a b) u x ^ 2)) ?_ ?_
  · refine hφ.continuousOn.mul (ContinuousOn.sqrt (continuousOn_finsetSum _ fun x _ => ?_))
    exact continuousOn_const.mul ((continuous_apply x).comp_continuousOn hd |>.pow 2)
  · intro u hu
    simp only [action_deriv_eq hu]

/-- The transport along one `C¹` step `[a, b]`: if the target norm is at most `φ(u)` times the
source norm, then the target norm of `f(b) − f(a)` is at most `∫_a^b φ(u)‖ḟ(u)‖ du`. -/
private theorem action_step (f : ℝ → Site l → ℝ) {a b : ℝ} (hab : a < b)
    (hf : ContDiffOn ℝ 1 f (Set.Icc a b)) (cw cj : Site l → ℝ) (hcw : ∀ x, 0 ≤ cw x)
    (φ : ℝ → ℝ) (hφ : Continuous φ)
    (hw : ∀ u ∈ Set.Icc a b, ∀ g : Site l → ℝ,
      Real.sqrt (∑ x, cw x * g x ^ 2) ≤ φ u * Real.sqrt (∑ x, cj x * g x ^ 2)) :
    Real.sqrt (∑ x, cw x * (f b x - f a x) ^ 2) ≤
      ∫ u in a..b, φ u * Real.sqrt (∑ x, cj x * deriv f u x ^ 2) := by
  obtain ⟨L, hL⟩ := action_wnorm cw hcw
  have hd : ContinuousOn (derivWithin f (Set.Icc a b)) (Set.Icc a b) :=
    hf.continuousOn_derivWithin (uniqueDiffOn_Icc hab) le_rfl
  have hint : IntervalIntegrable (fun u => L (deriv f u)) MeasureTheory.volume a b := by
    refine action_ii_of_eqOn hab.le (g := fun u => L (derivWithin f (Set.Icc a b) u))
      (L.continuous.comp_continuousOn hd) fun u hu => ?_
    simp only [action_deriv_eq hu]
  have hftc : ∫ u in a..b, L (deriv f u) = L (f b) - L (f a) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab.le
      (L.continuous.comp_continuousOn hf.continuousOn) (fun u hu => ?_) hint
    have hdf : DifferentiableAt ℝ f u :=
      (hf.differentiableOn one_ne_zero u (Set.Ioo_subset_Icc_self hu)).differentiableAt
        (Icc_mem_nhds hu.1 hu.2)
    exact L.hasFDerivAt.comp_hasDerivAt u hdf.hasDerivAt
  have e : ∑ x, cw x * (f b x - f a x) ^ 2 = ∑ x, cw x * (f b - f a) x ^ 2 := rfl
  rw [e, ← hL, map_sub, ← hftc]
  refine (intervalIntegral.norm_integral_le_integral_norm hab.le).trans ?_
  refine intervalIntegral.integral_mono_on hab.le hint.norm (action_ii_step f hab hf φ hφ cj)
    fun u hu => ?_
  rw [hL]
  exact hw u hu _

/-- On a finite set `S` with positive weights `c`, the distance from `u(a)`, `a ∈ S`, to the
`c`-mean of `z` is at most `‖1_S(z − u)‖_c/√c(S)` plus the oscillation of `u` on `S`. -/
private theorem action_cell_dev {ι : Type*} (S : Finset ι) (c z u : ι → ℝ)
    (hc : ∀ b ∈ S, 0 < c b) (o : ℝ) (ho : ∀ a ∈ S, ∀ b ∈ S, u a - u b ≤ o) {a : ι}
    (ha : a ∈ S) :
    |u a - (∑ b ∈ S, c b * z b) / ∑ b ∈ S, c b| ≤
      Real.sqrt (∑ b ∈ S, c b * (z b - u b) ^ 2) / Real.sqrt (∑ b ∈ S, c b) + o := by
  have hW : 0 < ∑ b ∈ S, c b := Finset.sum_pos hc ⟨a, ha⟩
  have hsW := Real.sqrt_pos.2 hW
  have h1 : ∑ b ∈ S, c b * (u a - u b) = u a * (∑ b ∈ S, c b) - ∑ b ∈ S, c b * u b := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun b _ => by ring
  have h2 : ∑ b ∈ S, Real.sqrt (c b) * (Real.sqrt (c b) * (u b - z b)) =
      (∑ b ∈ S, c b * u b) - ∑ b ∈ S, c b * z b := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun b hb => ?_
    rw [← mul_assoc, Real.mul_self_sqrt (hc b hb).le]
    ring
  have e : u a - (∑ b ∈ S, c b * z b) / ∑ b ∈ S, c b =
      (∑ b ∈ S, c b * (u a - u b)) / (∑ b ∈ S, c b) +
        (∑ b ∈ S, Real.sqrt (c b) * (Real.sqrt (c b) * (u b - z b))) / ∑ b ∈ S, c b := by
    rw [h1, h2, ← add_div, eq_div_iff hW.ne']
    field_simp
    ring
  have hA : |∑ b ∈ S, c b * (u a - u b)| ≤ (∑ b ∈ S, c b) * o := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun b hb => ?_
    rw [abs_mul, abs_of_pos (hc b hb)]
    exact mul_le_mul_of_nonneg_left (abs_le.2 ⟨by linarith [ho b hb a ha], ho a ha b hb⟩)
      (hc b hb).le
  have hB : |∑ b ∈ S, Real.sqrt (c b) * (Real.sqrt (c b) * (u b - z b))| ≤
      Real.sqrt (∑ b ∈ S, c b) * Real.sqrt (∑ b ∈ S, c b * (z b - u b) ^ 2) := by
    refine (action_abs_sum_mul S _ _).trans (le_of_eq ?_)
    congr 2
    · exact Finset.sum_congr rfl fun b hb => Real.sq_sqrt (hc b hb).le
    · refine Finset.sum_congr rfl fun b hb => ?_
      rw [mul_pow, Real.sq_sqrt (hc b hb).le]
      ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_div, abs_div, abs_of_pos hW, add_comm]
  refine add_le_add ?_ ((div_le_iff₀ hW).2 (by linarith))
  rw [div_le_div_iff₀ hW hsW]
  calc _ ≤ Real.sqrt (∑ b ∈ S, c b) * Real.sqrt (∑ b ∈ S, c b * (z b - u b) ^ 2) *
        Real.sqrt (∑ b ∈ S, c b) := mul_le_mul_of_nonneg_right hB hsW.le
    _ = _ := by rw [mul_comm, ← mul_assoc, Real.mul_self_sqrt hW.le]; ring

/-- A cyclic arc touches at most three arcs of its partition, itself included. -/
private theorem action_arc_touch {k : ℕ} {cz : ZMod l → Fin k} {κm κp ℓ : ℝ}
    (h : ArcComparable cz κm κp ℓ) (i : Fin k) :
    (Finset.univ.filter fun j => ∃ x y, cz x = i ∧ cz y = j ∧ cyclicDist x y ≤ 1).card ≤ 3 := by
  obtain ⟨a, len, -, hlenl, hmem, -, -⟩ := h i
  have hin : ∀ n : ℕ, n < len → cz (a + n) = i := fun n hn => (hmem _).2 (by
    rwa [add_sub_cancel_left, ZMod.val_natCast_of_lt (hn.trans_le hlenl)])
  have hrep : ∀ x, cz x = i → ∃ s < len, x = a + (s : ZMod l) := fun x hx =>
    ⟨(x - a).val, (hmem x).1 hx, by rw [ZMod.natCast_zmod_val]; ring⟩
  have hunit : ∀ w : ZMod l, w.val ≤ 1 → w = 0 ∨ w = 1 := fun w hw => by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hw with h0 | h1
    · exact Or.inl ((ZMod.val_eq_zero w).1 h0)
    · exact Or.inr (by rw [← ZMod.natCast_zmod_val w, h1, Nat.cast_one])
  have hsub : (Finset.univ.filter fun j => ∃ x y, cz x = i ∧ cz y = j ∧ cyclicDist x y ≤ 1) ⊆
      {i, cz (a - 1), cz (a + len)} := fun j hj => by
    obtain ⟨x, y, hx, hy, hd⟩ := (Finset.mem_filter.1 hj).2
    have hy' : y = x ∨ y = x + 1 ∨ y = x - 1 := by
      rcases min_le_iff.1 hd with h1 | h1
      · rcases hunit _ h1 with h0 | h0
        · exact Or.inl (sub_eq_zero.1 h0).symm
        · exact Or.inr (Or.inr (by rw [← h0]; ring))
      · rcases hunit _ h1 with h0 | h0
        · exact Or.inl (sub_eq_zero.1 h0)
        · exact Or.inr (Or.inl (by rw [← h0]; ring))
    obtain ⟨s, hs, rfl⟩ := hrep x hx
    simp only [Finset.mem_insert, Finset.mem_singleton, ← hy]
    rcases hy' with rfl | rfl | rfl
    · exact Or.inl hx
    · rcases (Nat.succ_le_of_lt hs).lt_or_eq with hn | hn
      · refine Or.inl ?_
        rw [show a + (s : ZMod l) + 1 = a + ((s + 1 : ℕ) : ZMod l) by push_cast; ring]
        exact hin _ hn
      · refine Or.inr (Or.inr (congrArg cz ?_))
        rw [← hn]
        push_cast
        ring
    · cases s with
      | zero => exact Or.inr (Or.inl (congrArg cz (by simp)))
      | succ n =>
        refine Or.inl ?_
        rw [show a + ((n + 1 : ℕ) : ZMod l) - 1 = a + (n : ZMod l) by push_cast; ring]
        exact hin _ (by omega)
  exact (Finset.card_le_card hsub).trans Finset.card_le_three

omit [NeZero l] in
/-- The neighbour relation of a grid is symmetric. -/
private theorem action_adj_symm (G : CellGrid l) {I I' : Fin G.k₁ × Fin G.k₂}
    (h : G.Adj I I') : G.Adj I' I := by
  obtain ⟨hne, a, b, ha, hb, hd⟩ := h
  refine ⟨hne.symm, b, a, hb, ha, ?_⟩
  rw [← hd]
  simp only [torusDist, cyclicDist, min_comm]

open scoped Classical in
/-- Summing a nonnegative cell function over neighbour pairs costs a factor `18`. -/
private theorem action_adj_sum (G : CellGrid l) {κm κp ℓ : ℝ} (hG : G.Comparable κm κp ℓ)
    (h : Fin G.k₁ × Fin G.k₂ → ℝ) (hh : ∀ I, 0 ≤ h I) :
    ∑ I, ∑ I', (if G.Adj I I' then h I + h I' else 0) ≤ 18 * ∑ I, h I := by
  have hcard : ∀ I, (Finset.univ.filter fun I' => G.Adj I I').card ≤ 9 := fun I => by
    have hsub : (Finset.univ.filter fun I' => G.Adj I I') ⊆
        (Finset.univ.filter fun j => ∃ x y, G.cx x = I.1 ∧ G.cx y = j ∧ cyclicDist x y ≤ 1) ×ˢ
          (Finset.univ.filter fun j => ∃ x y, G.cy x = I.2 ∧ G.cy y = j ∧ cyclicDist x y ≤ 1) := by
      intro I' hI'
      obtain ⟨-, a, b, ha, hb, hd⟩ := (Finset.mem_filter.1 hI').2
      subst ha hb
      have h1 : cyclicDist a.1 b.1 ≤ 1 := hd ▸ le_max_left _ _
      have h2 : cyclicDist a.2 b.2 ≤ 1 := hd ▸ le_max_right _ _
      simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨⟨a.1, b.1, rfl, rfl, h1⟩, ⟨a.2, b.2, rfl, rfl, h2⟩⟩
    refine (Finset.card_le_card hsub).trans ?_
    rw [Finset.card_product]
    exact Nat.mul_le_mul (action_arc_touch hG.1 I.1) (action_arc_touch hG.2 I.2)
  have h1 : ∑ I, ∑ I', (if G.Adj I I' then h I else 0) ≤ 9 * ∑ I, h I := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun I _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard I) (hh I)
  have h2 : ∑ I, ∑ I', (if G.Adj I I' then h I' else 0) =
      ∑ I, ∑ I', (if G.Adj I I' then h I else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun I' _ => ?_
    exact if_congr ⟨action_adj_symm G, action_adj_symm G⟩ rfl rfl
  have h3 : ∀ I I', (if G.Adj I I' then h I + h I' else 0) =
      (if G.Adj I I' then h I else 0) + (if G.Adj I I' then h I' else 0) := fun I I' => by
    split_ifs <;> simp
  simp only [h3, Finset.sum_add_distrib]
  rw [h2]
  linarith

/-- A shift `d` with `|d| ≤ λD`, `0 ≤ λ ≤ 1`, changes a square by at most `λx² + 2λD²`. -/
private theorem action_sq_shift (x d D lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    (hd : |d| ≤ lam * D) : |(x + d) ^ 2 - x ^ 2| ≤ lam * x ^ 2 + 2 * lam * D ^ 2 := by
  have hD : 0 ≤ lam * D := (abs_nonneg d).trans hd
  have e : (x + d) ^ 2 - x ^ 2 = 2 * x * d + d ^ 2 := by ring
  have h2 : |2 * x * d + d ^ 2| ≤ 2 * |x| * |d| + d ^ 2 := by
    refine (abs_add_le _ _).trans (le_of_eq ?_)
    rw [abs_mul, abs_mul, abs_two, abs_of_nonneg (sq_nonneg d)]
  have h3 : 2 * |x| * |d| ≤ lam * (x ^ 2 + D ^ 2) := by
    have h4 : 2 * |x| * |d| ≤ 2 * |x| * (lam * D) :=
      mul_le_mul_of_nonneg_left hd (by positivity)
    have h5 : 2 * |x| * D ≤ x ^ 2 + D ^ 2 := by
      nlinarith [sq_nonneg (|x| - D), sq_abs x]
    nlinarith
  have h6 : d ^ 2 ≤ lam * D ^ 2 := by
    have h7 : d ^ 2 ≤ (lam * D) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg d) hd 2
    have h8 : (lam * D) ^ 2 ≤ lam * D ^ 2 := by
      nlinarith [mul_nonneg (mul_nonneg h0 (sub_nonneg.2 h1)) (sq_nonneg D)]
    linarith
  rw [e]
  linarith

/-- A finite set of nodes whose times lie in `[α, β]` with gaps at least `d₀ > 0` has at most
`1 + (β − α)/d₀` elements. -/
private theorem action_card_le (t : ℕ → ℝ) {d₀ : ℝ} (hd₀ : 0 < d₀) (A : Finset ℕ)
    (hgap : ∀ i ∈ A, ∀ j ∈ A, i < j → d₀ ≤ t j - t i) (α β : ℝ)
    (hA : ∀ i ∈ A, α ≤ t i ∧ t i ≤ β) (hαβ : α ≤ β) :
    (A.card : ℝ) ≤ 1 + (β - α) / d₀ := by
  classical
  suffices H : ∀ β, (∀ i ∈ A, α ≤ t i ∧ t i ≤ β) → α ≤ β + d₀ →
      (A.card : ℝ) ≤ 1 + (β - α) / d₀ from H β hA (by linarith)
  clear hA hαβ β
  induction A using Finset.induction_on_max with
  | empty =>
    intro β _ h
    simp only [Finset.card_empty, Nat.cast_zero]
    have : -1 ≤ (β - α) / d₀ := by rw [le_div_iff₀ hd₀]; linarith
    linarith
  | insert a A hlt ih =>
    intro β hβ _
    have ha : a ∉ A := fun h => lt_irrefl a (hlt a h)
    have hgA : ∀ i ∈ A, ∀ j ∈ A, i < j → d₀ ≤ t j - t i := fun i hi j hj =>
      hgap i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj)
    have hta := hβ a (Finset.mem_insert_self a A)
    have h1 := ih hgA (t a - d₀) (fun i hi => ⟨(hβ i (Finset.mem_insert_of_mem hi)).1, by
      have := hgap i (Finset.mem_insert_of_mem hi) a (Finset.mem_insert_self a A) (hlt i hi)
      linarith⟩) (by linarith)
    rw [Finset.card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one]
    have e : 1 + (t a - d₀ - α) / d₀ + 1 = 1 + (t a - α) / d₀ := by field_simp; ring
    have h2 : (t a - α) / d₀ ≤ (β - α) / d₀ := div_le_div_of_nonneg_right (by linarith) hd₀.le
    linarith

end ActionAux

section ActionPins

variable {l : ℕ} [NeZero l]

/-- (6.8): at a return on a grid of cyclic arcs with
`sup_I ‖1_I(a⁺ − a⁻)‖₂ ≤ λ ≤ 1` and incoming cell masses at least `mlo`,
`|𝒟_{c⁻}(𝒯f) − 𝒟_{c⁺}(f)| ≤ Cλ𝒟_{c⁺}(f)` with `C` depending only on `mlo`. -/
theorem spatial_jumpForm (mlo : ℝ) (hm : 0 < mlo) :
    ∃ C : ℝ, 0 < C ∧ ∀ (l : ℕ) [NeZero l] (G : CellGrid l) (κm κp ℓ : ℝ)
      (cm cp : Site l → ℝ) (lam : ℝ), G.Comparable κm κp ℓ → (∀ a, 0 < cm a) →
      (∀ a, 0 < cp a) → (∀ I, mlo ≤ G.cellMass cm I) → 0 ≤ lam → lam ≤ 1 →
      (∀ I, Real.sqrt (∑ a, if G.cell a = I then
        (Real.sqrt (cp a) - Real.sqrt (cm a)) ^ 2 else 0) ≤ lam) → ∀ f : Site l → ℝ,
        |G.form cm (G.jumpMap cm cp f) - G.form cp f| ≤ C * lam * G.form cp f := by
  classical
  refine ⟨1 + 1 / mlo + 72 / mlo ^ 2, by positivity, ?_⟩
  intro l _ G κm κp ℓ cm cp lam hG hcm hcp hmass hlam0 hlam1 hamp f
  set S := fun I : Fin G.k₁ × Fin G.k₂ => Finset.univ.filter (fun a => G.cell a = I) with hSdef
  have hcell : ∀ (c : Site l → ℝ) I, G.cellMass c I = ∑ a ∈ S I, c a := fun c I => by
    rw [CellGrid.cellMass, Finset.sum_filter]
  have hmem : ∀ I, ∀ a ∈ S I, G.cell a = I := fun I a ha => (Finset.mem_filter.1 ha).2
  have hmpos : ∀ I, 0 < G.cellMass cm I := fun I => hm.trans_le (hmass I)
  have hne : ∀ I, (S I).Nonempty := by
    intro I
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have := hmpos I
    rw [hcell, h, Finset.sum_empty] at this
    exact lt_irrefl _ this
  have hppos : ∀ I, 0 < G.cellMass cp I := fun I => by
    rw [hcell]
    exact Finset.sum_pos (fun b _ => hcp b) (hne I)
  have hfib : ∀ φ : Site l → ℝ, ∑ a, φ a = ∑ I, ∑ a ∈ S I, φ a := fun φ =>
    (Finset.sum_fiberwise Finset.univ G.cell φ).symm
  set F := G.cellMean cp f with hF
  set g := G.jumpMap cm cp f with hg
  set v : Site l → ℝ := fun a => Real.sqrt (cp a) * (f a - F (G.cell a)) with hv
  set dl : Site l → ℝ := fun a => Real.sqrt (cm a) - Real.sqrt (cp a) with hdl
  set h := fun I => ∑ a ∈ S I, v a ^ 2 with hh
  have hgv : ∀ a, Real.sqrt (cm a) * (g a - F (G.cell a)) = v a := by
    intro a
    have hs := (Real.sqrt_pos.2 (hcm a)).ne'
    simp only [hg, hv, CellGrid.jumpMap, hF]
    field_simp
    ring
  have hgv2 : ∀ a, cm a * (g a - F (G.cell a)) ^ 2 = v a ^ 2 := fun a => by
    rw [← hgv, mul_pow, Real.sq_sqrt (hcm a).le]
  have hfv2 : ∀ a, cp a * (f a - F (G.cell a)) ^ 2 = v a ^ 2 := fun a => by
    simp only [hv, mul_pow, Real.sq_sqrt (hcp a).le]
  -- `v` is orthogonal to `a⁺` on each cell
  have horth : ∀ I, ∑ a ∈ S I, Real.sqrt (cp a) * v a = 0 := by
    intro I
    have hFI : F I * G.cellMass cp I = ∑ a ∈ S I, cp a * f a := by
      rw [hF, CellGrid.cellMean, div_mul_cancel₀ _ (hppos I).ne', Finset.sum_filter]
    have e : ∀ a ∈ S I, Real.sqrt (cp a) * v a = cp a * f a - F I * cp a := fun a ha => by
      simp only [hv, hmem I a ha, ← mul_assoc, Real.mul_self_sqrt (hcp a).le]
      ring
    rw [Finset.sum_congr rfl e, Finset.sum_sub_distrib, ← Finset.mul_sum, ← hFI, hcell, sub_self]
  -- the mean shift `δ_I`
  set δ := fun I => (∑ a ∈ S I, dl a * v a) / G.cellMass cm I with hδdef
  have hshift : ∀ I, ∑ a ∈ S I, cm a * (g a - F I) = δ I * G.cellMass cm I := by
    intro I
    have e : ∀ a ∈ S I, cm a * (g a - F I) = dl a * v a + Real.sqrt (cp a) * v a :=
      fun a ha => by
        rw [show cm a * (g a - F I) = Real.sqrt (cm a) * (Real.sqrt (cm a) *
          (g a - F (G.cell a))) by rw [hmem I a ha, ← mul_assoc, Real.mul_self_sqrt (hcm a).le],
          hgv]
        simp only [hdl]
        ring
    rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, horth, add_zero, hδdef,
      div_mul_cancel₀ _ (hmpos I).ne']
  have hmeanm : ∀ I, G.cellMean cm g I = F I + δ I := by
    intro I
    have e : ∑ a ∈ S I, cm a * g a = (∑ a ∈ S I, cm a * (g a - F I)) + F I * G.cellMass cm I := by
      rw [hcell, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun a _ => by ring
    rw [CellGrid.cellMean, ← Finset.sum_filter, e, hshift, eq_comm, eq_div_iff (hmpos I).ne']
    ring
  have hvar : ∀ I, ∑ a ∈ S I, cm a * (g a - G.cellMean cm g I) ^ 2 =
      h I - δ I ^ 2 * G.cellMass cm I := by
    intro I
    have e : ∀ a ∈ S I, cm a * (g a - G.cellMean cm g I) ^ 2 =
        v a ^ 2 - 2 * δ I * (cm a * (g a - F I)) + δ I ^ 2 * cm a := fun a ha => by
      rw [hmeanm, ← hgv2, hmem I a ha]
      ring
    rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, hshift, ← hcell cm I]
    simp only [hh]
    ring
  -- the variance parts
  have hVm : ∑ a, cm a * (g a - G.cellMean cm g (G.cell a)) ^ 2 =
      (∑ a, v a ^ 2) - ∑ I, δ I ^ 2 * G.cellMass cm I := by
    rw [hfib, hfib (fun a => v a ^ 2), ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [← hvar I]
    exact Finset.sum_congr rfl fun a ha => by rw [hmem I a ha]
  have hVp : ∑ a, cp a * (f a - G.cellMean cp f (G.cell a)) ^ 2 = ∑ a, v a ^ 2 :=
    Finset.sum_congr rfl fun a _ => hfv2 a
  have hhs : ∑ I, h I = ∑ a, v a ^ 2 := (hfib _).symm
  -- bounds on the shifts
  have hdl2 : ∀ I, ∑ a ∈ S I, dl a ^ 2 ≤ lam ^ 2 := by
    intro I
    have := (Real.sqrt_le_left hlam0).1 (hamp I)
    rw [← Finset.sum_filter] at this
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun a _ => ?_)) this
    simp only [hdl]
    ring
  have hnum : ∀ I, |∑ a ∈ S I, dl a * v a| ≤ lam * Real.sqrt (h I) := by
    intro I
    refine (action_abs_sum_mul _ _ _).trans
      (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
    rw [Real.sqrt_le_left hlam0]
    exact hdl2 I
  have hδ : ∀ I, |δ I| ≤ lam * (Real.sqrt (h I) / mlo) := by
    intro I
    rw [hδdef, abs_div, abs_of_pos (hmpos I), div_le_iff₀ (hmpos I)]
    calc _ ≤ lam * Real.sqrt (h I) := hnum I
      _ = lam * (Real.sqrt (h I) / mlo) * mlo := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (hmass I) (by positivity)
  have hδ2 : ∀ I, δ I ^ 2 * G.cellMass cm I ≤ lam ^ 2 / mlo * h I := by
    intro I
    have hh0 : 0 ≤ h I := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hn2 : (∑ a ∈ S I, dl a * v a) ^ 2 ≤ lam ^ 2 * h I := by
      rw [← sq_abs]
      calc _ ≤ (lam * Real.sqrt (h I)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hnum I) 2
        _ = lam ^ 2 * h I := by rw [mul_pow, Real.sq_sqrt hh0]
    rw [hδdef, div_pow, sq (G.cellMass cm I), ← div_div, div_mul_cancel₀ _ (hmpos I).ne',
      div_le_iff₀ (hmpos I)]
    calc _ ≤ lam ^ 2 * h I := hn2
      _ = lam ^ 2 / mlo * h I * mlo := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (hmass I) (by positivity)
  -- the edge parts
  have hpair : ∀ I I', |((F I + δ I) - (F I' + δ I')) ^ 2 - (F I - F I') ^ 2| ≤
      lam * (F I - F I') ^ 2 + 4 * lam / mlo ^ 2 * (h I + h I') := by
    intro I I'
    have hh0 : ∀ J, 0 ≤ h J := fun J => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hd : |δ I - δ I'| ≤ lam * ((Real.sqrt (h I) + Real.sqrt (h I')) / mlo) := by
      refine (abs_sub _ _).trans ?_
      have := add_le_add (hδ I) (hδ I')
      rw [add_div, mul_add]
      exact this
    have hD : ((Real.sqrt (h I) + Real.sqrt (h I')) / mlo) ^ 2 ≤ 2 * (h I + h I') / mlo ^ 2 := by
      rw [div_pow]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      nlinarith [sq_nonneg (Real.sqrt (h I) - Real.sqrt (h I')), Real.sq_sqrt (hh0 I),
        Real.sq_sqrt (hh0 I')]
    have e : (F I + δ I) - (F I' + δ I') = (F I - F I') + (δ I - δ I') := by ring
    rw [e]
    refine (action_sq_shift _ _ _ lam hlam0 hlam1 hd).trans ?_
    have := mul_le_mul_of_nonneg_left hD (by positivity : (0 : ℝ) ≤ 2 * lam)
    have e2 : 2 * lam * (2 * (h I + h I') / mlo ^ 2) = 4 * lam / mlo ^ 2 * (h I + h I') := by
      ring
    linarith
  set Ep := ∑ I, ∑ I', if G.Adj I I' then (F I - F I') ^ 2 else 0 with hEp
  set Em := ∑ I, ∑ I', if G.Adj I I' then ((F I + δ I) - (F I' + δ I')) ^ 2 else 0 with hEm
  have hEp0 : 0 ≤ Ep := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by
    split_ifs <;> positivity
  have hedge : |Em - Ep| ≤ lam * Ep + 4 * lam / mlo ^ 2 * (18 * ∑ I, h I) := by
    have e : Em - Ep = ∑ I, ∑ I', if G.Adj I I' then
        ((F I + δ I) - (F I' + δ I')) ^ 2 - (F I - F I') ^ 2 else 0 := by
      rw [hEm, hEp, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun I _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun I' _ => ?_
      split_ifs <;> ring
    have hadj := action_adj_sum G hG h fun J => Finset.sum_nonneg fun _ _ => sq_nonneg _
    rw [e]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ I, ∑ I', (if G.Adj I I' then
          lam * (F I - F I') ^ 2 + 4 * lam / mlo ^ 2 * (h I + h I') else 0) := by
          refine Finset.sum_le_sum fun I _ => (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun I' _ => ?_)
          split_ifs
          · exact hpair I I'
          · simp
      _ = lam * Ep + 4 * lam / mlo ^ 2 *
          ∑ I, ∑ I', (if G.Adj I I' then h I + h I' else 0) := by
          rw [hEp, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun I _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun I' _ => ?_
          split_ifs <;> ring
      _ ≤ _ := by gcongr
  -- assembly
  have hformm : G.form cm g = ((∑ a, v a ^ 2) - ∑ I, δ I ^ 2 * G.cellMass cm I) + Em := by
    rw [CellGrid.form, hVm, hEm]
    simp only [hmeanm]
  have hformp : G.form cp f = (∑ a, v a ^ 2) + Ep := by
    rw [CellGrid.form, hVp, hEp]
  have hV0 : 0 ≤ ∑ a, v a ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hsδ : 0 ≤ ∑ I, δ I ^ 2 * G.cellMass cm I :=
    Finset.sum_nonneg fun I _ => mul_nonneg (sq_nonneg _) (hmpos I).le
  have hsδ' : ∑ I, δ I ^ 2 * G.cellMass cm I ≤ lam / mlo * ∑ a, v a ^ 2 := by
    calc _ ≤ ∑ I, lam ^ 2 / mlo * h I := Finset.sum_le_sum fun I _ => hδ2 I
      _ = lam ^ 2 / mlo * ∑ a, v a ^ 2 := by rw [← Finset.mul_sum, hhs]
      _ ≤ _ := by
        refine mul_le_mul_of_nonneg_right ?_ hV0
        rw [div_le_div_iff_of_pos_right hm]
        nlinarith
  rw [hformm, hformp]
  rw [hhs] at hedge
  have e : ((∑ a, v a ^ 2) - (∑ I, δ I ^ 2 * G.cellMass cm I) + Em) - ((∑ a, v a ^ 2) + Ep) =
      (Em - Ep) - ∑ I, δ I ^ 2 * G.cellMass cm I := by ring
  rw [e]
  refine (abs_sub _ _).trans ?_
  rw [abs_of_nonneg hsδ]
  have e2 : (1 + 1 / mlo + 72 / mlo ^ 2) * lam * ((∑ a, v a ^ 2) + Ep) =
      lam * Ep + 4 * lam / mlo ^ 2 * (18 * ∑ a, v a ^ 2) + lam / mlo * (∑ a, v a ^ 2) +
        lam * (∑ a, v a ^ 2) + (1 / mlo + 72 / mlo ^ 2) * lam * Ep := by
    field_simp
    ring
  rw [e2]
  have : 0 ≤ (1 / mlo + 72 / mlo ^ 2) * lam * Ep := by positivity
  nlinarith [mul_nonneg hlam0 hV0]

/-- (6.9) and its converse: for `z⁻ = 𝒯z⁺`, `H^± = ‖z^± − u‖_{c^±}`,
`sup_I ‖1_I(a⁺ − a⁻)‖₂ ≤ λ ≤ √mlo/2` and outgoing cell masses at least `mlo`,
`H⁺ ≤ (1 + 2λ/√mlo)H⁻ + 2λΩ(u)` and `H⁻ ≤ (1 + λ/√mlo)H⁺ + λΩ(u)`. -/
theorem spatial_jumpDist (G : CellGrid l) (dm dp : SpatialData l) (mlo lam : ℝ)
    (hm : 0 < mlo) (hcm : ∀ a, 0 < dm.c a) (hcp : ∀ a, 0 < dp.c a)
    (hmass : ∀ I, mlo ≤ G.cellMass dp.c I) (hlam : 0 ≤ lam)
    (hlam2 : lam ≤ Real.sqrt mlo / 2)
    (hamp : ∀ I, Real.sqrt (∑ a, if G.cell a = I then
      (Real.sqrt (dp.c a) - Real.sqrt (dm.c a)) ^ 2 else 0) ≤ lam)
    (u zp : Site l → ℝ) :
    Real.sqrt (dp.sqNorm (zp - u)) ≤
        (1 + 2 * lam / Real.sqrt mlo) * Real.sqrt (dm.sqNorm (G.jumpMap dm.c dp.c zp - u)) +
          2 * lam * Real.sqrt (G.oscSq u) ∧
      Real.sqrt (dm.sqNorm (G.jumpMap dm.c dp.c zp - u)) ≤
        (1 + lam / Real.sqrt mlo) * Real.sqrt (dp.sqNorm (zp - u)) +
          lam * Real.sqrt (G.oscSq u) := by
  classical
  have hsm := Real.sqrt_pos.2 hm
  -- every cell carries mass at least `mlo`
  have hcell : ∀ (c : Site l → ℝ) (I : Fin G.k₁ × Fin G.k₂),
      G.cellMass c I = ∑ a ∈ Finset.univ.filter (fun a => G.cell a = I), c a := fun c I => by
    rw [CellGrid.cellMass, Finset.sum_filter]
  -- the oscillation of `u` on a cell
  obtain ⟨o, ho⟩ : ∃ o : Fin G.k₁ × Fin G.k₂ → ℝ, ∀ I, o I =
      ⨆ a : {a // G.cell a = I}, ⨆ b : {b // G.cell b = I}, (u a - u b) := ⟨_, fun _ => rfl⟩
  have hosc : ∀ I, ∀ a ∈ Finset.univ.filter (fun a => G.cell a = I),
      ∀ b ∈ Finset.univ.filter (fun a => G.cell a = I), u a - u b ≤ o I := by
    intro I a ha b hb
    rw [Finset.mem_filter] at ha hb
    rw [ho]
    exact (le_ciSup (f := fun b' : {b // G.cell b = I} => u a - u b')
      (Set.finite_range _).bddAbove ⟨b, hb.2⟩).trans (le_ciSup (f := fun a' : {a // G.cell a = I} =>
        ⨆ b' : {b // G.cell b = I}, (u a' - u b')) (Set.finite_range _).bddAbove ⟨a, ha.2⟩)
  have hΩ : G.oscSq u = ∑ I, o I ^ 2 := by
    simp only [CellGrid.oscSq, ho]
  -- the jump identity `a⁻(z⁻ − u) = a⁺(z⁺ − u) + (a⁺ − a⁻)(u − F)` of §6.2.3
  set X : Site l → ℝ := fun a => Real.sqrt (dp.c a) * (zp a - u a) with hXdef
  set R : Site l → ℝ := fun a => (Real.sqrt (dp.c a) - Real.sqrt (dm.c a)) *
    (u a - G.cellMean dp.c zp (G.cell a)) with hRdef
  have hXY : ∀ a, Real.sqrt (dm.c a) * (G.jumpMap dm.c dp.c zp a - u a) = X a + R a := by
    intro a
    have hs := (Real.sqrt_pos.2 (hcm a)).ne'
    simp only [hXdef, hRdef, CellGrid.jumpMap]
    field_simp
    ring
  have hXn : dp.sqNorm (zp - u) = ∑ a, X a ^ 2 := Finset.sum_congr rfl fun a _ => by
    simp only [hXdef, Pi.sub_apply, mul_pow, Real.sq_sqrt (hcp a).le]
  have hYn : dm.sqNorm (G.jumpMap dm.c dp.c zp - u) = ∑ a, (X a + R a) ^ 2 :=
    Finset.sum_congr rfl fun a _ => by
      rw [← hXY, Pi.sub_apply, mul_pow, Real.sq_sqrt (hcm a).le]
  -- `‖(a⁺ − a⁻)(F − u)‖ ≤ λ(H⁺/√mlo + Ω(u))`
  have hR : Real.sqrt (∑ a, R a ^ 2) ≤
      lam * (Real.sqrt (∑ a, X a ^ 2) / Real.sqrt mlo + Real.sqrt (G.oscSq u)) := by
    set S := fun I : Fin G.k₁ × Fin G.k₂ => Finset.univ.filter (fun a => G.cell a = I)
    set h := fun I => ∑ a ∈ S I, X a ^ 2 with hhdef
    have hdev : ∀ I, ∀ a ∈ S I, |u a - G.cellMean dp.c zp I| ≤
        Real.sqrt (h I) / Real.sqrt mlo + o I := by
      intro I a ha
      have hpos : ∀ b ∈ S I, 0 < dp.c b := fun b _ => hcp b
      have hmean : G.cellMean dp.c zp I = (∑ b ∈ S I, dp.c b * zp b) / ∑ b ∈ S I, dp.c b := by
        rw [CellGrid.cellMean, ← Finset.sum_filter, hcell]
      have hW : 0 < ∑ b ∈ S I, dp.c b := Finset.sum_pos hpos ⟨a, ha⟩
      have hhI : ∑ b ∈ S I, dp.c b * (zp b - u b) ^ 2 = h I := Finset.sum_congr rfl fun b _ => by
        simp only [hXdef, mul_pow, Real.sq_sqrt (hcp b).le]
      rw [hmean]
      refine (action_cell_dev (S I) dp.c zp u hpos (o I) (hosc I) ha).trans ?_
      rw [hhI]
      gcongr
      rw [← hcell]
      exact hmass I
    have hamp' : ∀ I, ∑ a ∈ S I, (Real.sqrt (dp.c a) - Real.sqrt (dm.c a)) ^ 2 ≤ lam ^ 2 := by
      intro I
      have := (Real.sqrt_le_left hlam).1 (hamp I)
      rwa [← Finset.sum_filter] at this
    have hcellR : ∀ I, ∑ a ∈ S I, R a ^ 2 ≤
        lam ^ 2 * (Real.sqrt (h I) / Real.sqrt mlo + o I) ^ 2 := by
      intro I
      calc ∑ a ∈ S I, R a ^ 2 ≤ ∑ a ∈ S I, (Real.sqrt (dp.c a) - Real.sqrt (dm.c a)) ^ 2 *
            (Real.sqrt (h I) / Real.sqrt mlo + o I) ^ 2 := by
            refine Finset.sum_le_sum fun a ha => ?_
            have hI : G.cell a = I := (Finset.mem_filter.1 ha).2
            simp only [hRdef, mul_pow, hI]
            refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (hdev I a ha) 2
        _ ≤ lam ^ 2 * (Real.sqrt (h I) / Real.sqrt mlo + o I) ^ 2 := by
            rw [← Finset.sum_mul]
            exact mul_le_mul_of_nonneg_right (hamp' I) (sq_nonneg _)
    have hsum : ∑ a, R a ^ 2 ≤ lam ^ 2 * ∑ I, (Real.sqrt (h I) / Real.sqrt mlo + o I) ^ 2 := by
      rw [← Finset.sum_fiberwise Finset.univ G.cell, Finset.mul_sum]
      exact Finset.sum_le_sum fun I _ => hcellR I
    have hhs : ∑ I, h I = ∑ a, X a ^ 2 := Finset.sum_fiberwise Finset.univ G.cell _
    have hmin := action_l2_add Finset.univ (fun I => Real.sqrt (h I) / Real.sqrt mlo) o
    have hfirst : ∑ I, (Real.sqrt (h I) / Real.sqrt mlo) ^ 2 = (∑ a, X a ^ 2) / mlo := by
      rw [← hhs, Finset.sum_div]
      refine Finset.sum_congr rfl fun I _ => ?_
      rw [div_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
        Real.sq_sqrt hm.le]
    rw [hfirst, Real.sqrt_div' _ hm.le, ← hΩ] at hmin
    calc Real.sqrt (∑ a, R a ^ 2) ≤
          Real.sqrt (lam ^ 2 * ∑ I, (Real.sqrt (h I) / Real.sqrt mlo + o I) ^ 2) :=
          Real.sqrt_le_sqrt hsum
      _ = lam * Real.sqrt (∑ I, (Real.sqrt (h I) / Real.sqrt mlo + o I) ^ 2) := by
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hlam]
      _ ≤ _ := mul_le_mul_of_nonneg_left hmin hlam
  -- the two directions
  have hX0 := Real.sqrt_nonneg (∑ a, X a ^ 2)
  have hΩ0 := Real.sqrt_nonneg (G.oscSq u)
  have hfwd : Real.sqrt (∑ a, (X a + R a) ^ 2) ≤
      Real.sqrt (∑ a, X a ^ 2) + Real.sqrt (∑ a, R a ^ 2) := action_l2_add _ _ _
  have hbwd : Real.sqrt (∑ a, X a ^ 2) ≤
      Real.sqrt (∑ a, (X a + R a) ^ 2) + Real.sqrt (∑ a, R a ^ 2) := by
    have := action_l2_add Finset.univ (fun a => X a + R a) (fun a => -R a)
    simpa using this
  have hx : lam / Real.sqrt mlo ≤ 1 / 2 := by
    rw [div_le_iff₀ hsm]
    linarith
  have hx0 : 0 ≤ lam / Real.sqrt mlo := div_nonneg hlam hsm.le
  have hR' : Real.sqrt (∑ a, R a ^ 2) ≤
      lam / Real.sqrt mlo * Real.sqrt (∑ a, X a ^ 2) + lam * Real.sqrt (G.oscSq u) := by
    have e : lam * (Real.sqrt (∑ a, X a ^ 2) / Real.sqrt mlo + Real.sqrt (G.oscSq u)) =
        lam / Real.sqrt mlo * Real.sqrt (∑ a, X a ^ 2) + lam * Real.sqrt (G.oscSq u) := by ring
    linarith
  rw [hXn, hYn]
  constructor
  · rw [show 2 * lam / Real.sqrt mlo = 2 * (lam / Real.sqrt mlo) by ring]
    nlinarith [mul_nonneg hx0 hΩ0, mul_nonneg hlam hΩ0, Real.sqrt_nonneg (∑ a, (X a + R a) ^ 2),
      mul_nonneg hx0 (Real.sqrt_nonneg (∑ a, (X a + R a) ^ 2)), mul_nonneg hx0 hX0]
  · nlinarith

/-- The transport bound of §6.2.3 before (6.13), on a frozen track:
from node `v` to the incoming trace at node `w` with no return strictly between, for a fixed
field `U`, `0 ≤ η ≤ 1` and `H(s) = ‖z(s) − U‖_s`,
`H(t_w^−) ≤ e^{η/2 − (1−η)(s_w − s_v)/2}H(s_v) + ∫ e^{η/2 − (1−η)(s_w − s)/2}‖ż(s)‖_s ds`. -/
theorem spatial_massTransport (T : Track l) (k v w : ℕ) (hvw : v < w)
    (hwk : w ≤ k) (hs : ∀ j < k, T.s j < T.s (j + 1))
    (hM : ∀ j ≤ k, (T.dat j).IsMarkov ∧ (T.pre j).IsMarkov) {η : ℝ} (hη : 0 ≤ η) (hη1 : η ≤ 1)
    (hmd : T.MassDrift η k) (hret : ∀ j ∈ T.ret, ¬ (v < j ∧ j < w))
    (z : ℕ → ℝ → Site l → ℝ) (hz : T.Admissible k z) (U : Site l → ℝ) :
    Real.sqrt ((T.pre w).sqNorm (z (w - 1) (T.s w) - U)) ≤
      Real.exp (η / 2 - (1 - η) * (T.s w - T.s v) / 2) *
          Real.sqrt ((T.dat v).sqNorm (z v (T.s v) - U)) +
        ∑ j ∈ Finset.Ico v w, ∫ u in T.s j..T.s (j + 1),
          Real.exp (η / 2 - (1 - η) * (T.s w - u) / 2) *
            Real.sqrt ((T.dat j).sqNorm (deriv (z j) u)) := by
  have hpos : ∀ j ≤ k, ∀ a, 0 < (T.dat j).c a := fun j hj => (hM j hj).1.1
  have hposp : ∀ j ≤ k, ∀ a, 0 < (T.pre j).c a := fun j hj => (hM j hj).2.1
  -- (6.1) from node `j` to the incoming trace at `w`
  have hdrift : ∀ j, v ≤ j → j < w → ∀ a,
      (T.pre w).c a ≤ Real.exp (η - (1 - η) * (T.s w - T.s j)) * (T.dat j).c a := by
    intro j hvj hjw a
    have h := hmd j w hjw hwk (fun i hi hji => hret i hi ⟨hvj.trans_lt hji.1, hji.2⟩) a
    have hcj := hpos j (by omega) a
    have hcw := hposp w hwk a
    have hlog : Real.log ((T.pre w).c a / (T.dat j).c a) ≤ η - (1 - η) * (T.s w - T.s j) := by
      have := (abs_le.1 h).2
      linarith
    have h2 := Real.exp_le_exp.2 hlog
    rw [Real.exp_log (div_pos hcw hcj), div_le_iff₀ hcj] at h2
    exact h2
  have hcmp : ∀ j, v ≤ j → j < w → ∀ t, T.s j ≤ t → ∀ g : Site l → ℝ,
      Real.sqrt (∑ x, (T.pre w).c x * g x ^ 2) ≤
        Real.exp (η / 2 - (1 - η) * (T.s w - t) / 2) *
          Real.sqrt (∑ x, (T.dat j).c x * g x ^ 2) := by
    intro j hvj hjw t ht g
    have hK : Real.exp (η / 2 - (1 - η) * (T.s w - T.s j) / 2) ≤
        Real.exp (η / 2 - (1 - η) * (T.s w - t) / 2) :=
      Real.exp_le_exp.2 (by nlinarith)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hK (Real.sqrt_nonneg _))
    have e : Real.exp (η / 2 - (1 - η) * (T.s w - T.s j) / 2) =
        Real.sqrt (Real.exp (η - (1 - η) * (T.s w - T.s j))) := by
      rw [show η - (1 - η) * (T.s w - T.s j) = (η / 2 - (1 - η) * (T.s w - T.s j) / 2) +
        (η / 2 - (1 - η) * (T.s w - T.s j) / 2) by ring, Real.exp_add,
        Real.sqrt_mul_self (Real.exp_pos _).le]
    rw [e, ← Real.sqrt_mul (Real.exp_pos _).le]
    refine Real.sqrt_le_sqrt ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hdrift j hvj hjw x) (sq_nonneg _)
  -- the path telescopes across the nodes strictly between `v` and `w`
  have htel : ∀ n, v < n → n ≤ w → z (n - 1) (T.s n) - U =
      (z v (T.s v) - U) + ∑ j ∈ Finset.Ico v n, (z j (T.s (j + 1)) - z j (T.s j)) := by
    intro n hvn hnw
    induction n with
    | zero => omega
    | succ n ih =>
      rcases Nat.lt_or_ge v n with h | h
      · rw [Finset.sum_Ico_succ_top (by omega), ← add_assoc, ← ih h (by omega)]
        have hcont : z (n - 1) (T.s n) = z n (T.s n) := by
          have := hz.2 n (by omega) (by omega)
          rwa [ite_eq_right (fun hr => hret n hr ⟨h, by omega⟩)] at this
        rw [Nat.add_sub_cancel, hcont]
        abel
      · obtain rfl : n = v := by omega
        simp
  obtain ⟨L, hL⟩ := action_wnorm (T.pre w).c fun a => (hposp w hwk a).le
  simp only [SpatialData.sqNorm]
  rw [← hL, htel w hvw le_rfl, map_add, map_sum]
  refine (norm_add_le _ _).trans (add_le_add ?_ ((norm_sum_le _ _).trans
    (Finset.sum_le_sum fun j hj => ?_)))
  · rw [hL]
    exact hcmp v le_rfl hvw (T.s v) le_rfl _
  · rw [Finset.mem_Ico] at hj
    rw [map_sub, ← map_sub, hL]
    exact action_step (z j) (hs j (by omega)) (hz.1 j (by omega)) _ _
      (fun a => (hposp w hwk a).le) _ (by fun_prop) fun u hu g => hcmp j hj.1 hj.2 u hu.1 g

/-- Propagation from node `σ` to the incoming trace at `w > σ` through the returns in `(σ, w)`:
the transport bound of §6.2.3 on each return-free segment and a jump bound
`H⁺ ≤ P_r H⁻ + Q_r` at each return, with the factor `Γ_x = e^{ηN_x/2} ∏ P_r` over the `N_x`
returns `r` in `(x, w)`. -/
private theorem action_propagate_aux (T : Track l) (k w : ℕ) (hwk : w ≤ k)
    (hs : ∀ j < k, T.s j < T.s (j + 1))
    (hM : ∀ j ≤ k, (T.dat j).IsMarkov ∧ (T.pre j).IsMarkov) {η : ℝ} (hη : 0 ≤ η) (hη1 : η ≤ 1)
    (hmd : T.MassDrift η k) (z : ℕ → ℝ → Site l → ℝ) (hz : T.Admissible k z)
    (U : Site l → ℝ) (P Q : ℕ → ℝ) (hP : ∀ r ∈ T.ret, 0 < r → r < w → 0 ≤ P r)
    (hjump : ∀ r ∈ T.ret, 0 < r → r < w →
      Real.sqrt ((T.dat r).sqNorm (z r (T.s r) - U)) ≤
        P r * Real.sqrt ((T.pre r).sqNorm (z (r - 1) (T.s r) - U)) + Q r)
    (Γ : ℕ → ℝ) (hΓ : ∀ x, Γ x = Real.exp (η / 2) ^ ((Finset.Ioo x w).filter (· ∈ T.ret)).card *
      ∏ r ∈ (Finset.Ioo x w).filter (· ∈ T.ret), P r) (σ : ℕ) (hσ : σ < w) :
    Real.sqrt ((T.pre w).sqNorm (z (w - 1) (T.s w) - U)) ≤
      Γ σ * Real.exp (η / 2 - (1 - η) * (T.s w - T.s σ) / 2) *
          Real.sqrt ((T.dat σ).sqNorm (z σ (T.s σ) - U)) +
        (∑ r ∈ (Finset.Ioo σ w).filter (· ∈ T.ret),
          Γ r * Real.exp (η / 2 - (1 - η) * (T.s w - T.s r) / 2) * Q r) +
        ∑ j ∈ Finset.Ico σ w, Γ j * ∫ u in T.s j..T.s (j + 1),
          Real.exp (η / 2 - (1 - η) * (T.s w - u) / 2) *
            Real.sqrt ((T.dat j).sqNorm (deriv (z j) u)) := by
  classical
  have hsub : ∀ x y, x ≤ y → (Finset.Ioo y w).filter (· ∈ T.ret) ⊆
      (Finset.Ioo x w).filter (· ∈ T.ret) := fun x y hxy =>
    Finset.filter_subset_filter _ (Finset.Ioo_subset_Ioo_left hxy)
  have hΓ0 : ∀ x, 0 ≤ Γ x := fun x => by
    rw [hΓ]
    refine mul_nonneg (pow_nonneg (Real.exp_pos _).le _) (Finset.prod_nonneg fun r hr => ?_)
    rw [Finset.mem_filter, Finset.mem_Ioo] at hr
    exact hP r hr.2 (by omega) hr.1.2
  obtain ⟨n, hn⟩ : ∃ n, ((Finset.Ioo σ w).filter (· ∈ T.ret)).card = n := ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing σ with
  | _ n ih =>
  rcases Finset.eq_empty_or_nonempty ((Finset.Ioo σ w).filter (· ∈ T.ret)) with hemp | hne
  · -- no return in `(σ, w)`
    have hD := spatial_massTransport T k σ w hσ hwk hs hM hη hη1 hmd
      (fun j hj hj' => by
        have : j ∈ (Finset.Ioo σ w).filter (· ∈ T.ret) :=
          Finset.mem_filter.2 ⟨Finset.mem_Ioo.2 hj', hj⟩
        rw [hemp] at this
        exact Finset.notMem_empty _ this) z hz U
    have h1 : ∀ x, σ ≤ x → Γ x = 1 := fun x hx => by
      have h0 := hsub σ x hx
      rw [hemp] at h0
      rw [hΓ, Finset.subset_empty.1 h0]
      simp
    rw [h1 σ le_rfl, hemp, Finset.sum_empty, add_zero, one_mul]
    refine hD.trans (le_of_eq ?_)
    congr 1
    exact Finset.sum_congr rfl fun j hj => by rw [h1 j (Finset.mem_Ico.1 hj).1, one_mul]
  · -- the first return `r` in `(σ, w)`
    obtain ⟨r, hr⟩ : ∃ r, ((Finset.Ioo σ w).filter (· ∈ T.ret)).min' hne = r := ⟨_, rfl⟩
    have hrm := Finset.min'_mem _ hne
    rw [hr, Finset.mem_filter, Finset.mem_Ioo] at hrm
    obtain ⟨⟨hσr, hrw⟩, hret⟩ := hrm
    have hmin : ∀ x ∈ (Finset.Ioo σ w).filter (· ∈ T.ret), r ≤ x := fun x hx =>
      hr ▸ Finset.min'_le _ x hx
    have hins : (Finset.Ioo σ w).filter (· ∈ T.ret) =
        insert r ((Finset.Ioo r w).filter (· ∈ T.ret)) := by
      ext x
      simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_Ioo]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        rcases (hmin x (Finset.mem_filter.2 ⟨Finset.mem_Ioo.2 ⟨h1, h2⟩, h3⟩)).lt_or_eq with h | h
        · exact Or.inr ⟨⟨h, h2⟩, h3⟩
        · exact Or.inl h.symm
      · rintro (rfl | ⟨⟨h1, h2⟩, h3⟩)
        · exact ⟨⟨hσr, hrw⟩, hret⟩
        · exact ⟨⟨hσr.trans h1, h2⟩, h3⟩
    have hnot : r ∉ (Finset.Ioo r w).filter (· ∈ T.ret) := by simp
    have hcard : ((Finset.Ioo r w).filter (· ∈ T.ret)).card < n := by
      rw [← hn, hins, Finset.card_insert_of_notMem hnot]
      omega
    have IH := ih _ hcard r hrw rfl
    have hD := spatial_massTransport T k σ r hσr (by omega) hs hM hη hη1 hmd
      (fun j hj hj' => by
        have := hmin j (Finset.mem_filter.2 ⟨Finset.mem_Ioo.2 ⟨hj'.1, hj'.2.trans hrw⟩, hj⟩)
        omega) z hz U
    have hJ := hjump r hret (by omega) hrw
    have hPr := hP r hret (by omega) hrw
    have hΓσ : Γ σ = Real.exp (η / 2) * P r * Γ r := by
      rw [hΓ, hΓ r, hins, Finset.card_insert_of_notMem hnot, Finset.prod_insert hnot, pow_succ]
      ring
    have hΓj : ∀ j ∈ Finset.Ico σ r, Γ j = Γ σ := fun j hj => by
      rw [Finset.mem_Ico] at hj
      have hset : (Finset.Ioo j w).filter (· ∈ T.ret) = (Finset.Ioo σ w).filter (· ∈ T.ret) := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_Ioo]
        constructor
        · rintro ⟨⟨h1, h2⟩, h3⟩
          exact ⟨⟨by omega, h2⟩, h3⟩
        · rintro ⟨⟨h1, h2⟩, h3⟩
          have := hmin x (Finset.mem_filter.2 ⟨Finset.mem_Ioo.2 ⟨h1, h2⟩, h3⟩)
          exact ⟨⟨by omega, h2⟩, h3⟩
      rw [hΓ, hΓ σ, hset]
    have hK : ∀ t, Real.exp (η / 2 - (1 - η) * (T.s w - T.s r) / 2) *
        Real.exp (η / 2 - (1 - η) * (T.s r - t) / 2) =
          Real.exp (η / 2) * Real.exp (η / 2 - (1 - η) * (T.s w - t) / 2) := fun t => by
      rw [← Real.exp_add, ← Real.exp_add]
      ring_nf
    have hint : ∀ j, Real.exp (η / 2 - (1 - η) * (T.s w - T.s r) / 2) *
        (∫ u in T.s j..T.s (j + 1), Real.exp (η / 2 - (1 - η) * (T.s r - u) / 2) *
          Real.sqrt ((T.dat j).sqNorm (deriv (z j) u))) =
        Real.exp (η / 2) * ∫ u in T.s j..T.s (j + 1),
          Real.exp (η / 2 - (1 - η) * (T.s w - u) / 2) *
            Real.sqrt ((T.dat j).sqNorm (deriv (z j) u)) := fun j => by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
      congr 1
      ext u
      rw [← mul_assoc, hK, mul_assoc]
    have h2 : Real.sqrt ((T.dat r).sqNorm (z r (T.s r) - U)) ≤
        P r * (Real.exp (η / 2 - (1 - η) * (T.s r - T.s σ) / 2) *
          Real.sqrt ((T.dat σ).sqNorm (z σ (T.s σ) - U)) +
          ∑ j ∈ Finset.Ico σ r, ∫ u in T.s j..T.s (j + 1),
            Real.exp (η / 2 - (1 - η) * (T.s r - u) / 2) *
              Real.sqrt ((T.dat j).sqNorm (deriv (z j) u))) + Q r :=
      hJ.trans (add_le_add (mul_le_mul_of_nonneg_left hD hPr) le_rfl)
    have hsum : ∑ j ∈ Finset.Ico σ r, Γ j * ∫ u in T.s j..T.s (j + 1),
        Real.exp (η / 2 - (1 - η) * (T.s w - u) / 2) *
          Real.sqrt ((T.dat j).sqNorm (deriv (z j) u)) =
        Γ r * Real.exp (η / 2 - (1 - η) * (T.s w - T.s r) / 2) *
          (P r * ∑ j ∈ Finset.Ico σ r, ∫ u in T.s j..T.s (j + 1),
            Real.exp (η / 2 - (1 - η) * (T.s r - u) / 2) *
              Real.sqrt ((T.dat j).sqNorm (deriv (z j) u))) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [hΓj j hj, hΓσ, mul_mul_mul_comm, mul_comm (Real.exp _) (P r), mul_assoc (P r), hint j]
      ring
    have hfirst := hK (T.s σ)
    calc _ ≤ _ := IH
      _ ≤ Γ r * Real.exp (η / 2 - (1 - η) * (T.s w - T.s r) / 2) *
            (P r * (Real.exp (η / 2 - (1 - η) * (T.s r - T.s σ) / 2) *
              Real.sqrt ((T.dat σ).sqNorm (z σ (T.s σ) - U)) +
              ∑ j ∈ Finset.Ico σ r, ∫ u in T.s j..T.s (j + 1),
                Real.exp (η / 2 - (1 - η) * (T.s r - u) / 2) *
                  Real.sqrt ((T.dat j).sqNorm (deriv (z j) u))) + Q r) +
          (∑ r' ∈ (Finset.Ioo r w).filter (· ∈ T.ret),
            Γ r' * Real.exp (η / 2 - (1 - η) * (T.s w - T.s r') / 2) * Q r') +
          ∑ j ∈ Finset.Ico r w, Γ j * ∫ u in T.s j..T.s (j + 1),
            Real.exp (η / 2 - (1 - η) * (T.s w - u) / 2) *
              Real.sqrt ((T.dat j).sqNorm (deriv (z j) u)) := by
          gcongr
          exact mul_nonneg (hΓ0 r) (Real.exp_pos _).le
      _ = _ := by
          rw [hins, Finset.sum_insert hnot, ← Finset.sum_Ico_consecutive _ hσr.le hrw.le, hΓσ,
            hsum]
          linear_combination Γ r * P r * Real.sqrt ((T.dat σ).sqNorm (z σ (T.s σ) - U)) * hfirst

/-- (6.13) with (6.9) at the returns: for a fixed field `U`, nodes
`v < w ≤ k` and `H(s) = ‖z(s) − U‖_s`, `H(t_w^−)` is at most `C e^{−(s_w − s_v)/4}H(s_v)`
plus the return sources `C e^{−(s_w − t_j)/4}λ_jΩ_{t_j}(U)`, `v < j < w`, plus
`C∫ e^{−(s_w − s)/4}‖ż(s)‖_s ds`, once `η ≤ η₀` and `Λ ≤ Λ₀` (or, without returns,
`η ≤ 1/4`); `C, η₀, Λ₀` depend only on the basic data and `d₀`. -/
theorem spatial_propagate (κm κp mlo mhi bin Bin J0 J60 d₀ : ℝ)
    (hκ : 0 < κm ∧ κm ≤ 1 / 4 ∧ 4 ≤ κp)
    (hm : 0 < mlo ∧ mlo ≤ mhi) (hb : 0 < bin ∧ bin ≤ Bin) (hd₀ : 0 < d₀) :
    ∃ C η₀ Λ₀ : ℝ, 0 < C ∧ 0 < η₀ ∧ 0 < Λ₀ ∧
      ∀ (l : ℕ) [NeZero l] (T : Track l) (m η Λ : ℝ) (lam : ℕ → ℝ) (k : ℕ),
      T.Consistent → 0 < k → (∀ j < k, T.s j < T.s (j + 1)) →
      T.BasicHyp m κm κp mlo mhi bin Bin J0 J60 k → 0 ≤ η →
      (η ≤ η₀ ∨ (T.ret = ∅ ∧ η ≤ 1 / 4)) → T.MassDrift η k →
      0 ≤ Λ → Λ ≤ Λ₀ → T.Returns m κm κp d₀ Λ lam k →
      ∀ z : ℕ → ℝ → Site l → ℝ, T.Admissible k z → ∀ (U : Site l → ℝ) (v w : ℕ),
        v < w → w ≤ k →
        Real.sqrt ((T.pre w).sqNorm (z (w - 1) (T.s w) - U)) ≤
          C * Real.exp (-(T.s w - T.s v) / 4) * Real.sqrt ((T.dat v).sqNorm (z v (T.s v) - U)) +
            C * (∑ j ∈ (Finset.Ioo v w).filter (· ∈ T.ret),
              Real.exp (-(T.s w - T.s j) / 4) * lam j * Real.sqrt ((T.grid j).oscSq U)) +
            C * ∑ j ∈ Finset.Ico v w, ∫ u in T.s j..T.s (j + 1),
              Real.exp (-(T.s w - u) / 4) * Real.sqrt ((T.dat j).sqNorm (deriv (z j) u)) := by
  classical
  have hsm : 0 < Real.sqrt mlo := Real.sqrt_pos.2 hm.1
  refine ⟨2 * Real.exp 2, d₀ / (8 * (1 + d₀)), Real.sqrt mlo / 2, by positivity, by positivity,
    by positivity, ?_⟩
  intro l _ T m η Λ lam k _ _ hs hB hη0 hηc hmd _ hΛ hR z hz U v w hvw hwk
  obtain ⟨hBM, hBmass, -⟩ := hB
  obtain ⟨hRet, hgap, hsumΛ⟩ := hR
  have hη14 : η ≤ 1 / 4 := by
    rcases hηc with h | h
    · have : d₀ / (8 * (1 + d₀)) ≤ 1 / 8 := by
        rw [div_le_iff₀ (by positivity)]
        linarith
      linarith
    · exact h.2
  have hη1 : η ≤ 1 := by linarith
  -- the node times increase
  have hmono : ∀ i j, i ≤ j → j ≤ k → T.s i ≤ T.s j := by
    intro i j hij hjk
    induction j with
    | zero =>
      obtain rfl : i = 0 := by omega
      exact le_rfl
    | succ j ih =>
      rcases Nat.lt_or_ge j i with h | h
      · obtain rfl : i = j + 1 := by omega
        exact le_rfl
      · exact (ih h (by omega)).trans (hs j (by omega)).le
  -- the errors `λ_j` of the reached returns
  have hlam0 : ∀ j ∈ T.ret, 0 < j → j ≤ k → 0 ≤ lam j := by
    intro j hj hj0 hjk
    exact (Real.sqrt_nonneg _).trans (((hRet j hj hj0 hjk).2).1 ((T.grid j).cell 0))
  have hlamsum : ∀ A ⊆ T.ret.filter (fun j => 0 < j ∧ j ≤ k), ∑ j ∈ A, lam j ≤ Λ := fun A hA =>
    (Finset.sum_le_sum_of_subset_of_nonneg hA fun j hj _ => by
      rw [Finset.mem_filter] at hj
      exact hlam0 j hj.1 hj.2.1 hj.2.2).trans hsumΛ
  have hlamle : ∀ j ∈ T.ret, 0 < j → j ≤ k → lam j ≤ Real.sqrt mlo / 2 := by
    intro j hj hj0 hjk
    have := hlamsum {j} (by simp [hj, hj0, hjk])
    rw [Finset.sum_singleton] at this
    linarith
  -- (6.9) at each return in `(v, w)`
  have hjump : ∀ r ∈ T.ret, 0 < r → r < w →
      Real.sqrt ((T.dat r).sqNorm (z r (T.s r) - U)) ≤
        (1 + 2 * lam r / Real.sqrt mlo) * Real.sqrt ((T.pre r).sqNorm (z (r - 1) (T.s r) - U)) +
          2 * lam r * Real.sqrt ((T.grid r).oscSq U) := by
    intro r hr hr0 hrw
    obtain ⟨hcomp, hamp, -⟩ := hRet r hr hr0 (by omega)
    have hjmp := hz.2 r hr0 (by omega)
    rw [ite_eq_left hr] at hjmp
    rw [hjmp]
    exact (spatial_jumpDist (T.grid r) (T.pre r) (T.dat r) mlo (lam r) hm.1
      (hBM r (by omega)).2.1 (hBM r (by omega)).1.1
      (fun I => (hBmass r (by omega) (T.grid r) hcomp I).1) (hlam0 r hr hr0 (by omega))
      (hlamle r hr hr0 (by omega)) hamp U (z r (T.s r))).1
  obtain ⟨Γ, hΓ⟩ : ∃ Γ : ℕ → ℝ, ∀ x, Γ x =
      Real.exp (η / 2) ^ ((Finset.Ioo x w).filter (· ∈ T.ret)).card *
        ∏ r ∈ (Finset.Ioo x w).filter (· ∈ T.ret), (1 + 2 * lam r / Real.sqrt mlo) :=
    ⟨_, fun _ => rfl⟩
  have hmain := action_propagate_aux T k w hwk hs hBM hη0 hη1 hmd z hz U
    (fun r => 1 + 2 * lam r / Real.sqrt mlo) (fun r => 2 * lam r * Real.sqrt ((T.grid r).oscSq U))
    (fun r hr hr0 hrw => by
      have := hlam0 r hr hr0 (by omega)
      positivity) hjump Γ hΓ v hvw
  -- the factor of a source entering at time `t`
  have hfac : ∀ x (t : ℝ), (∀ r ∈ (Finset.Ioo x w).filter (· ∈ T.ret), t ≤ T.s r) →
      t ≤ T.s w → Γ x * Real.exp (η / 2 - (1 - η) * (T.s w - t) / 2) ≤
        Real.exp 2 * Real.exp (-(T.s w - t) / 4) := by
    intro x t ht htw
    obtain ⟨A, hA⟩ : ∃ A, (Finset.Ioo x w).filter (· ∈ T.ret) = A := ⟨_, rfl⟩
    rw [hA] at ht
    have hAmem : ∀ r ∈ A, r ∈ T.ret ∧ 0 < r ∧ r < w := fun r hr => by
      rw [← hA, Finset.mem_filter, Finset.mem_Ioo] at hr
      exact ⟨hr.2, by omega, hr.1.2⟩
    have hprod : ∏ r ∈ A, (1 + 2 * lam r / Real.sqrt mlo) ≤ Real.exp 1 := by
      calc _ ≤ ∏ r ∈ A, Real.exp (2 * lam r / Real.sqrt mlo) := by
            refine Finset.prod_le_prod₀ (fun r hr => ?_) fun r _ => ?_
            · have := hlam0 r (hAmem r hr).1 (hAmem r hr).2.1 (by have := (hAmem r hr).2.2; omega)
              positivity
            · linarith [Real.add_one_le_exp (2 * lam r / Real.sqrt mlo)]
        _ = Real.exp (∑ r ∈ A, 2 * lam r / Real.sqrt mlo) := (Real.exp_sum _ _).symm
        _ ≤ Real.exp 1 := by
            refine Real.exp_le_exp.2 ?_
            rw [← Finset.sum_div, ← Finset.mul_sum, div_le_one hsm]
            have := hlamsum A fun r hr => by
              obtain ⟨h1, h2, h3⟩ := hAmem r hr
              rw [Finset.mem_filter]
              exact ⟨h1, h2, by omega⟩
            linarith
    have hΔ : 0 ≤ T.s w - t := by linarith
    have hexp : η * (A.card : ℝ) / 2 + 1 + (η / 2 - (1 - η) * (T.s w - t) / 2) ≤
        2 + -(T.s w - t) / 4 := by
      rcases hηc with h | h
      · have hcard := action_card_le T.s hd₀ A
          (fun i hi j hj hij => hgap i (hAmem i hi).1 j (hAmem j hj).1 hij) t (T.s w)
          (fun i hi => ⟨ht i hi, hmono i w (hAmem i hi).2.2.le hwk⟩) htw
        have hηd : η * (8 * (1 + d₀)) ≤ d₀ := (le_div_iff₀ (by positivity)).1 h
        have h1 : η * (A.card : ℝ) ≤ η + (T.s w - t) / 8 := by
          calc η * A.card ≤ η * (1 + (T.s w - t) / d₀) := mul_le_mul_of_nonneg_left hcard hη0
            _ = η + η * (T.s w - t) / d₀ := by ring
            _ ≤ η + (T.s w - t) / 8 := by
              have : η * (T.s w - t) / d₀ ≤ (T.s w - t) / 8 := by
                rw [div_le_div_iff₀ hd₀ (by norm_num)]
                have h8 : 8 * η ≤ d₀ := by nlinarith [mul_nonneg hη0 hd₀.le]
                nlinarith [mul_le_mul_of_nonneg_right h8 hΔ]
              linarith
        have hη8 : η ≤ 1 / 8 := by nlinarith
        nlinarith
      · have hA0 : A = ∅ := by
          rw [← hA, h.1]
          simp
        rw [hA0, Finset.card_empty, Nat.cast_zero]
        nlinarith
    rw [hΓ, hA]
    calc Real.exp (η / 2) ^ A.card * (∏ r ∈ A, (1 + 2 * lam r / Real.sqrt mlo)) *
          Real.exp (η / 2 - (1 - η) * (T.s w - t) / 2) ≤
        Real.exp (η * A.card / 2) * Real.exp 1 * Real.exp (η / 2 - (1 - η) * (T.s w - t) / 2) := by
          rw [show η * (A.card : ℝ) / 2 = A.card * (η / 2) by ring, Real.exp_natCast_mul]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hprod
            (pow_nonneg (Real.exp_pos _).le _)) (Real.exp_pos _).le
      _ = Real.exp (η * A.card / 2 + 1 + (η / 2 - (1 - η) * (T.s w - t) / 2)) := by
          rw [Real.exp_add, Real.exp_add]
      _ ≤ Real.exp (2 + -(T.s w - t) / 4) := Real.exp_le_exp.2 hexp
      _ = Real.exp 2 * Real.exp (-(T.s w - t) / 4) := Real.exp_add _ _
  refine hmain.trans (add_le_add (add_le_add ?_ ?_) ?_)
  · have h1 := hfac v (T.s v) (fun r hr => by
      rw [Finset.mem_filter, Finset.mem_Ioo] at hr
      exact hmono v r hr.1.1.le (by omega)) (hmono v w hvw.le hwk)
    have h2 : Γ v * Real.exp (η / 2 - (1 - η) * (T.s w - T.s v) / 2) ≤
        2 * Real.exp 2 * Real.exp (-(T.s w - T.s v) / 4) := by
      nlinarith [Real.exp_pos 2, Real.exp_pos (-(T.s w - T.s v) / 4)]
    exact mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg _)
  · rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun r hr => ?_
    have hr' := hr
    rw [Finset.mem_filter, Finset.mem_Ioo] at hr'
    have hl := hlam0 r hr'.2 (by omega) (by omega)
    have h1 := hfac r (T.s r) (fun r' hr'' => by
      rw [Finset.mem_filter, Finset.mem_Ioo] at hr''
      exact hmono r r' hr''.1.1.le (by omega)) (hmono r w hr'.1.2.le hwk)
    have hΩ := Real.sqrt_nonneg ((T.grid r).oscSq U)
    calc Γ r * Real.exp (η / 2 - (1 - η) * (T.s w - T.s r) / 2) *
          (2 * lam r * Real.sqrt ((T.grid r).oscSq U)) =
        (Γ r * Real.exp (η / 2 - (1 - η) * (T.s w - T.s r) / 2)) * 2 *
          (lam r * Real.sqrt ((T.grid r).oscSq U)) := by ring
      _ ≤ (Real.exp 2 * Real.exp (-(T.s w - T.s r) / 4)) * 2 *
          (lam r * Real.sqrt ((T.grid r).oscSq U)) := by gcongr
      _ = _ := by ring
  · rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj => ?_
    rw [Finset.mem_Ico] at hj
    have hsj := hs j (by omega)
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    simp only [← mul_assoc]
    refine intervalIntegral.integral_mono_on hsj.le
      (action_ii_step (z j) hsj (hz.1 j (by omega))
        (fun u => Γ j * Real.exp (η / 2 - (1 - η) * (T.s w - u) / 2)) (by fun_prop) (T.dat j).c)
      (action_ii_step (z j) hsj (hz.1 j (by omega))
        (fun u => 2 * Real.exp 2 * Real.exp (-(T.s w - u) / 4)) (by fun_prop) (T.dat j).c)
      fun u hu => ?_
    have h1 := hfac j u (fun r hr => by
      rw [Finset.mem_filter, Finset.mem_Ioo] at hr
      exact hu.2.trans (hmono (j + 1) r hr.1.1 (by omega)))
      (hu.2.trans (hmono (j + 1) w (by omega) hwk))
    refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
    nlinarith [Real.exp_pos 2, Real.exp_pos (-(T.s w - u) / 4)]

end ActionPins

end Anderson2D.Spatial
