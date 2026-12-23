module

public import Anderson2D.Native.Rows
public import Anderson2D.Native.EntranceShift
public import Anderson2D.Native.History
public import Anderson2D.Sharp.ReturnTimes

/-!
# The native evolution on the second interval at real shifts

The shift at the mark time `i`, the entrance conversion and the continuation theorem on
`[i, T_g]`: for every real `|z| ≤ e^{P/8}` the run fails with conditional probability at most
`V_*^{−60}` on an event of the past at `i`.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory Complex
open scoped ENNReal
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Probe Anderson2D.Warm
open Anderson2D.Sampling Anderson2D.Transmission Anderson2D.Variation Anderson2D.Sharp
open Anderson2D.Boundary Anderson2D.Native
open Filter Anderson2D.Spatial

noncomputable section

namespace Anderson2D.Native

section Aux

variable {L : ℕ} [NeZero L]

/-- The adjacency part of the torus Hamiltonian is symmetric. -/
private theorem i2_hop_symm : ((hopping L).map Complex.re)ᵀ = (hopping L).map Complex.re := by
  ext x y
  have h₁ : ∀ e : Site L, (x = y + e) ↔ (y = x - e) := fun e => by
    constructor <;> rintro rfl <;> abel
  have h₂ : ∀ e : Site L, (x = y - e) ↔ (y = x + e) := fun e => by
    constructor <;> rintro rfl <;> abel
  simp only [Matrix.transpose_apply, Matrix.map_apply, hopping, Matrix.of_apply, h₁, h₂]
  ring_nf

/-- The torus Hamiltonian is symmetric. -/
private theorem i2_ham_symm (v : Site L → ℝ) : (torusHam L v)ᵀ = torusHam L v := by
  simp only [torusHam, Matrix.transpose_add, i2_hop_symm, Matrix.diagonal_transpose]

/-- The scaled native matrix is the complexification of a real matrix. -/
private theorem i2_ctNative_eq (Y E : ℝ) (v : Site L → ℝ) :
    ctNative Y E v = (Y • (torusHam L v - E • (1 : Matrix (Site L) (Site L) ℝ))).map
      (fun t : ℝ => (t : ℂ)) := by
  ext x z
  simp only [ctNative, Matrix.smul_apply, Matrix.map_apply, Matrix.sub_apply, Matrix.one_apply,
    smul_eq_mul]
  by_cases h : x = z <;> simp [h]

/-- The scaled native matrix is real symmetric. -/
private theorem i2_realSym (Y E : ℝ) (v : Site L → ℝ) : RealSym (ctNative Y E v) := by
  rw [i2_ctNative_eq]
  have hsym : (Y • (torusHam L v - E • (1 : Matrix (Site L) (Site L) ℝ)))ᵀ =
      Y • (torusHam L v - E • 1) := by
    rw [Matrix.transpose_smul, Matrix.transpose_sub, i2_ham_symm, Matrix.transpose_smul,
      Matrix.transpose_one]
  refine ⟨?_, fun x z => by simp⟩
  ext x z
  have h := congrFun (congrFun hsym z) x
  simp only [Matrix.transpose_apply] at h
  simp [Matrix.conjTranspose_apply, Matrix.map_apply, h]

/-- (9.2) at accuracy `e` implies (9.2) at every larger accuracy. -/
private theorem i2_empErr_mono {d : RespData L} {m : ℂ} {ρ₀ e e' : ℝ} (h : EmpErr d m ρ₀ e)
    (he : e ≤ e') : EmpErr d m ρ₀ e' := fun x₀ y₀ R hR =>
  (h x₀ y₀ R hR).trans (mul_le_mul_of_nonneg_right he (Nat.cast_nonneg R))

/-- `ContGood` at accuracy `e` implies `ContGood` at every larger accuracy. -/
private theorem i2_contGood_mono {d : RespData L} {q : ℝ} {m : ℂ} {ρ₀ e e' bf Bf mlo mhi : ℝ}
    {G : CellGrid L} {low : Finset ℕ} {K : ℕ → ℝ} {k : ℕ} {Chigh env : ℝ}
    (h : ContGood d q m ρ₀ e bf Bf mlo mhi G low K k Chigh env) (he : e ≤ e') :
    ContGood d q m ρ₀ e' bf Bf mlo mhi G low K k Chigh env :=
  ⟨h.1, i2_empErr_mono h.2.1 he, h.2.2⟩

/-- `EntranceLow` at accuracy `e` implies `EntranceLow` at every larger accuracy. -/
private theorem i2_entranceLow_mono {d : RespData L} {i qin εi Kf Cm ym : ℝ} {m : ℂ}
    {ρ₀ e e' b B κm κp : ℝ} {G : CellGrid L} {low : Finset ℕ} {K : ℕ → ℝ}
    (h : EntranceLow d i qin εi Kf Cm ym m ρ₀ e b B κm κp G low K) (he : e ≤ e') :
    EntranceLow d i qin εi Kf Cm ym m ρ₀ e' b B κm κp G low K :=
  ⟨h.1, h.2.1, ⟨h.2.2.1.1, h.2.2.1.2.1, i2_empErr_mono h.2.2.1.2.2 he⟩, h.2.2.2⟩

/-- The scale `ℓ` of the state at time `s` is `ellAt (1/γ) s`. -/
private theorem i2_ellOf {H0 : Matrix (Site L) (Site L) ℂ} {E γ : ℝ} (hγ : 0 < γ)
    (Z : Site L → ℝ) (s : ℝ) : ellOf (stateData' H0 E γ (Z, s)) = ellAt (1 / γ) s := by
  have h : (stateData' H0 E γ (Z, s)).h = (γ * Real.exp (-(s / 2))) ^ 2 := by
    change remVar γ s / (1 / γ) = _
    rw [mul_pow, ← Real.exp_natCast_mul]
    unfold remVar
    field_simp
    congr 1
    push_cast
    ring
  unfold ellOf
  rw [h, Real.sqrt_sq (by positivity)]
  unfold ellAt
  rw [Real.exp_neg]
  field_simp

omit [NeZero L] in
/-- The seed at a node `j ≤ k` is measurable for the past at `k`. -/
private theorem i2_meas_seed {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]
    (k : ℕ) (j : Fin (n + 1)) (hj : (j : ℕ) ≤ k) :
    Measurable[gridPast k] (fun ω : GridSpace (Site L) n Ωs => ω.1 j) :=
  Measurable.of_comap_le (le_sup_of_le_left (le_iSup₂_of_le j hj le_rfl))

omit [NeZero L] in
/-- The draw of a step `j < k` is measurable for the past at `k`. -/
private theorem i2_meas_draw {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]
    (j k : ℕ) (hjk : j < k) :
    Measurable[gridPast k] (fun ω : GridSpace (Site L) n Ωs => drawAt ω j) := by
  by_cases h : j < n
  · simp only [drawAt, dite_eq_left h]
    exact Measurable.of_comap_le (le_sup_of_le_right (le_iSup₂_of_le (⟨j, h⟩ : Fin n) hjk le_rfl))
  · simp only [drawAt, dite_eq_right h]
    exact measurable_const

omit [NeZero L] in
/-- The grid process at `k ≤ k'` is measurable for the past at `k'`. -/
private theorem i2_meas_gridZ {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]
    (g : GridNodes n) (γ : ℝ) {k k' : ℕ} (hk : k ≤ k') :
    Measurable[gridPast k'] (fun ω : GridSpace (Site L) n Ωs => ctGridZ g γ ω k) := by
  let _ : MeasurableSpace (GridSpace (Site L) n Ωs) := gridPast k'
  refine measurable_pi_iff.2 fun x => ?_
  simp only [ctGridZ]
  refine Finset.measurable_sum _ fun m hm => ?_
  exact measurable_const.mul ((measurable_pi_apply x).comp
    (i2_meas_draw m k' (lt_of_lt_of_le (Finset.mem_range.1 hm) hk)))

/-- The entry map `v ↦ ctNative Y E v` is measurable. -/
private theorem i2_meas_ctNative (Y E : ℝ) :
    Measurable (fun v : Site L → ℝ => ctNative Y E v) := by
  refine Measurable.of_eval_matrix _ fun x z => ?_
  simp only [i2_ctNative_eq, Matrix.map_apply, Matrix.smul_apply, Matrix.sub_apply,
    Matrix.one_apply, torusHam, Matrix.add_apply, Matrix.diagonal_apply, smul_eq_mul]
  refine Complex.measurable_ofReal.comp ?_
  by_cases h : x = z
  · subst h
    simp only [ite_true]
    exact measurable_const.mul ((measurable_const.add (measurable_pi_apply x)).sub measurable_const)
  · simp only [h, ite_false]
    exact measurable_const.mul ((measurable_const.add measurable_const).sub measurable_const)

omit [NeZero L] in
/-- The start `z₀ = Z_{k₁} − Z_{k₀} + Y(Φ₁ + zΦ₂)` of the continuation is measurable for the
past at `k₁`. -/
private theorem i2_meas_z0 {n : ℕ} (Y γ z : ℝ) (g : GridNodes n) (k₀ k₁ : Fin (n + 1))
    (hk : k₀ < k₁)
    (Φ : (Site L → ℝ) × (Site L → ℝ) → (Site L → ℝ) × (Site L → ℝ)) (hΦ : Measurable Φ) :
    Measurable[gridPast (k₁ : ℕ)] (fun ω : GridSpace (Site L) n fun _ => Site L → ℝ =>
      ctGridZ g γ ω k₁ - ctGridZ g γ ω k₀ +
        Y • ((Φ (ctHistVi Y γ g k₀ k₁ ω, ω.1 k₁)).1 +
          z • (Φ (ctHistVi Y γ g k₀ k₁ ω, ω.1 k₁)).2)) := by
  let _ : MeasurableSpace (GridSpace (Site L) n fun _ => Site L → ℝ) := gridPast (k₁ : ℕ)
  have hk' : (k₀ : ℕ) ≤ k₁ := Fin.le_iff_val_le_val.1 hk.le
  have h1 : Measurable fun ω : GridSpace (Site L) n fun _ => Site L → ℝ => ctGridZ g γ ω k₁ :=
    i2_meas_gridZ g γ le_rfl
  have h0 : Measurable fun ω : GridSpace (Site L) n fun _ => Site L → ℝ => ctGridZ g γ ω k₀ :=
    i2_meas_gridZ g γ hk'
  have hs0 : Measurable fun ω : GridSpace (Site L) n fun _ => Site L → ℝ => ω.1 k₀ :=
    i2_meas_seed _ _ hk'
  have hs1 : Measurable fun ω : GridSpace (Site L) n fun _ => Site L → ℝ => ω.1 k₁ :=
    i2_meas_seed _ _ le_rfl
  have hVi : Measurable fun ω : GridSpace (Site L) n fun _ => Site L → ℝ =>
      ctHistVi Y γ g k₀ k₁ ω := by
    unfold ctHistVi
    have hd : Measurable fun ω : GridSpace (Site L) n fun _ => Site L → ℝ =>
        ctGridZ g γ ω k₁ - ctGridZ g γ ω k₀ := h1.sub h0
    exact hs0.add (hd.const_smul Y⁻¹)
  have hΦω : Measurable fun ω : GridSpace (Site L) n fun _ => Site L → ℝ =>
      Φ (ctHistVi Y γ g k₀ k₁ ω, ω.1 k₁) := hΦ.comp (hVi.prodMk hs1)
  exact (h1.sub h0).add (((hΦω.fst).add ((hΦω.snd).const_smul z)).const_smul Y)

/-- The base of the continuation: `ctNative` on `A` (where its norm is at most `L²`) and `0` off
`A`; it is measurable for the past at `k₁` and real symmetric of norm at most `L²` everywhere. -/
private theorem i2_base {n : ℕ} (Y E : ℝ) (k₀ k₁ : Fin (n + 1)) (hk : k₀ < k₁)
    (A : Set (GridSpace (Site L) n fun _ => Site L → ℝ)) (hA : MeasurableSet[gridPast (k₁ : ℕ)] A)
    (hop : ∀ ω ∈ A, OpNormLe (ctNative Y E (ω.1 k₀)) ((L : ℝ) ^ 2)) :
    ∃ H0 : GridSpace (Site L) n (fun _ => Site L → ℝ) → Matrix (Site L) (Site L) ℂ,
      Measurable[gridPast (k₁ : ℕ)] H0 ∧ (∀ ω ∈ A, H0 ω = ctNative Y E (ω.1 k₀)) ∧
      ∀ ω, BaseMat (H0 ω) 1 ((L : ℝ) ^ 2) := by
  classical
  refine ⟨fun ω => if ω ∈ A then ctNative Y E (ω.1 k₀) else 0, ?_, fun ω hω => by simp [hω], ?_⟩
  · let _ : MeasurableSpace (GridSpace (Site L) n fun _ => Site L → ℝ) := gridPast (k₁ : ℕ)
    have hk' : (k₀ : ℕ) ≤ k₁ := Fin.le_iff_val_le_val.1 hk.le
    have hs0 : Measurable fun ω : GridSpace (Site L) n fun _ => Site L → ℝ => ω.1 k₀ :=
      i2_meas_seed _ _ hk'
    exact Measurable.ite hA ((i2_meas_ctNative Y E).comp hs0) measurable_const
  · intro ω
    by_cases hω : ω ∈ A
    · have e : (if ω ∈ A then ctNative Y E (ω.1 k₀) else 0) = ctNative Y E (ω.1 k₀) := by
        simp [hω]
      simp only [e, BaseMat, Real.rpow_one]
      exact ⟨i2_realSym Y E _, hop ω hω⟩
    · have e : (if ω ∈ A then ctNative Y E (ω.1 k₀) else 0) =
          (0 : Matrix (Site L) (Site L) ℂ) := by simp [hω]
      simp only [e, BaseMat, Real.rpow_one]
      refine ⟨⟨Matrix.isHermitian_zero, fun x z => by simp⟩, fun x => ?_⟩
      simp only [Matrix.zero_mulVec, Pi.zero_apply, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, Finset.sum_const_zero]
      positivity

/-- The shift `u = Y(Φ₁ + zΦ₂)` is entrywise at most `Y(σe^{−P/2} + e^{P/8}σ)` for `|z| ≤ e^{P/8}`,
`σ = e^{−P}`. -/
private theorem i2_shift_bound {M : ℝ} {c₀ : Site L}
    {Φ : (Site L → ℝ) × (Site L → ℝ) → (Site L → ℝ) × (Site L → ℝ)}
    (hΦ : CtShiftProps M L c₀ Φ) {Y z : ℝ} (hY : 0 < Y) (hz : |z| ≤ Real.exp (transP M / 8))
    (w : (Site L → ℝ) × (Site L → ℝ)) (x : Site L) :
    |(Y • ((Φ w).1 + z • (Φ w).2)) x| ≤
      Y * (markProb M * Real.exp (-transP M + transP M / 2) +
        Real.exp (transP M / 8) * markProb M) := by
  have h1 := hΦ.2.2.1 w x
  have hσ : 0 < markProb M := Real.exp_pos _
  have h2 : |(Φ w).2 x| ≤ markProb M := by
    rcases hΦ.2.2.2 w x with h | ⟨-, h⟩
    · rw [h, abs_zero]; exact hσ.le
    · rw [h, abs_of_pos hσ]
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  rw [abs_mul, abs_of_pos hY]
  refine mul_le_mul_of_nonneg_left ?_ hY.le
  calc |(Φ w).1 x + z * (Φ w).2 x| ≤ |(Φ w).1 x| + |z * (Φ w).2 x| := abs_add_le _ _
    _ ≤ markProb M * Real.exp (-transP M + transP M / 2) +
        Real.exp (transP M / 8) * markProb M := by
      rw [abs_mul]
      exact add_le_add h1 (mul_le_mul hz h2 (abs_nonneg _) (Real.exp_pos _).le)

/-- `2 log M ≤ C lastTime M` for large `M`, `C > 0`. -/
private theorem i2_eventually_log_le_lastTime {C : ℝ} (hC : 0 < C) :
    ∀ᶠ M in atTop, 2 * Real.log M ≤ C * lastTime M := by
  have h := (isLittleO_log_rpow_atTop (r := 1 - 1 / 10 ^ 8) (by norm_num)).bound
    (c := C / 2) (by positivity)
  filter_upwards [h, eventually_ge_atTop (1 : ℝ)] with M hM hM1
  have hM0 : 0 < M := by linarith
  have e : lastTime M = M ^ (1 - 1 / 10 ^ 8 : ℝ) := by
    unfold lastTime dPow Transmission.transD
    rw [← Real.rpow_mul hM0.le,
      show (1 - 1 / 10 ^ 8 : ℝ) = 1 + (1 / 10000 * -(1 / 10000)) by norm_num,
      Real.rpow_add hM0, Real.rpow_one]
  rw [e]
  rw [Real.norm_of_nonneg (Real.log_nonneg hM1), Real.norm_of_nonneg (by positivity)] at hM
  linarith

/-- The node time at a node `k : Fin (n + 1)` is `g.time k`. -/
private theorem i2_gridTime {n : ℕ} (g : GridNodes n) (k : Fin (n + 1)) :
    gridTime g k = g.time k := by
  unfold gridTime
  congr 1
  exact Fin.ext (min_eq_left (Nat.lt_succ_iff.mp k.isLt))

omit [NeZero L] in
/-- The conditional failure bound only sees the event `A`. -/
private theorem i2_condFail_congr {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (A bad bad' : Set Ω) (D : ℝ) (h : ∀ ω ∈ A, ω ∈ bad ↔ ω ∈ bad') (hc : CondFail L μ A bad' D) :
    CondFail L μ A bad D := by
  unfold CondFail at hc ⊢
  have e : A ∩ bad = A ∩ bad' := by
    ext ω
    exact ⟨fun ⟨hA, hb⟩ => ⟨hA, (h ω hA).1 hb⟩, fun ⟨hA, hb⟩ => ⟨hA, (h ω hA).2 hb⟩⟩
  rw [e]
  exact hc

end Aux
/-- (40.3) [ct:real] at real `z`: on `A ∈ ℱ_{k₁}` with the output on `[j, i]` at
order `o₁ ≥ o₂ + 10`, the continuation run from `z₀ = Z_i + Y(Φ₁ + zΦ₂)` at `i` (flow energy
`0`, `q_in = (1 + q₁)/2`, `ε_i = 1/5`, `K_f = 2`) fails with conditional probability
`≤ V_*^{−60}` for every real `|z| ≤ e^{P/8}`. -/
theorem ct_interval2 (q₁ ρ₀ bf Bf mlo mhi Cm κm κp cκ Cκ : ℝ) (Klow₁ : ℕ → ℝ)
    (hq : 0 ≤ q₁ ∧ q₁ < 1) (hρ : 0 < ρ₀ ∧ ρ₀ ≤ 1 / 16) (hb : 0 < bf ∧ bf ≤ Bf)
    (hm : 0 < mlo ∧ mlo ≤ mhi) (hκ : 0 < κm ∧ κm ≤ κp) (hc : 0 < cκ ∧ cκ ≤ Cκ) :
    ∃ q₂ J₂ KV₂ K40₂ : ℝ, (1 + q₁) / 2 < q₂ ∧ q₂ < 1 ∧
    ∃ bf₂ Bf₂ mlo₂ mhi₂ : ℝ, 0 < bf₂ ∧ bf₂ ≤ Bf₂ ∧ 0 < mlo₂ ∧ mlo₂ ≤ mhi₂ ∧
    ∃ Klow₂ : ℕ → ℝ, ∀ kmin : ℕ, ∃ o₂ : ℕ, kmin ≤ o₂ ∧ 600 ≤ o₂ ∧
    ∀ o₁ : ℕ, o₂ + 10 ≤ o₁ → ∀ Chigh₁ : ℝ, 0 < Chigh₁ →
    ∃ Ac₂ Chigh₂ C₂ Cs₂ : ℝ, 1 ≤ Ac₂ ∧ 0 < Chigh₂ ∧ 0 < Cs₂ ∧
    ∀ ef₂ : ℝ, 0 < ef₂ → ∃ ei₂ : ℝ, 0 < ei₂ ∧ ei₂ ≤ ef₂ / 2 ∧
    ∀ ε₁ : ℝ, 0 < ε₁ → ε₁ ≤ 1 → ε₁ ≤ ei₂ / 2 →
    ∃ AF₀ : ℝ, ∀ AF : ℝ, AF₀ ≤ AF → ∃ N₀ M₀ : ℝ, ∀ M : ℝ, M₀ ≤ M →
    ∀ E Y : ℝ, |E| ≤ 4 → cκ ≤ Y → Y ≤ Cκ * Real.log M → cκ * height M E ≤ Y →
      Y ≤ Cκ * height M E →
    ∀ (L : ℕ) [NeZero L], L = hostSide .transmission M →
    ∀ (n : ℕ) (g : GridNodes n) (k₀ k₁ : Fin (n + 1)) (Ng x : ℝ)
      (P : ∀ _ : Fin (n + 1), Measure (Site L → ℝ)) [∀ k, IsProbabilityMeasure (P k)]
      (Gr : ℕ → CellGrid L)
      (Φ : (Site L → ℝ) × (Site L → ℝ) → (Site L → ℝ) × (Site L → ℝ)) (c₀ : Site L) (m : ℂ)
      (A : Set (GridSpace (Site L) n fun _ => Site L → ℝ)),
      GridSizes L (Y / trialMass M) g Ng x N₀ AF 60 → k₀ < k₁ →
      g.time k₁ = markTime M Y → g.time (Fin.last n) = obsTime .transmission M Y →
      (∀ k, (Gr k).Comparable κm κp (ellAt (1 / (Y / trialMass M)) (gridTime g k))) →
      CtShiftProps M L c₀ Φ → ‖m‖ ≤ Cm → 1 ≤ m.im → MeasurableSet[gridPast k₁] A →
      (∀ ω ∈ A, OpNormLe (ctNative Y E (ω.1 k₀)) ((L : ℝ) ^ 2) ∧
        (ctGridZ g (Y / trialMass M) ω k₁ - ctGridZ g (Y / trialMass M) ω k₀, markTime M Y) ∈
          rootDomain' (ctNative Y E (ω.1 k₀)) 0 (Y / trialMass M) ∧
        ContGood (stateData' (ctNative Y E (ω.1 k₀)) 0 (Y / trialMass M)
            (ctGridZ g (Y / trialMass M) ω k₁ - ctGridZ g (Y / trialMass M) ω k₀,
              markTime M Y))
          q₁ m ρ₀ ε₁ bf Bf mlo mhi (Gr k₁) {0, 60} Klow₁ o₁ Chigh₁
          (markVar M ^ (-(1 / 10 : ℝ)))) →
    ∀ z : ℝ, |z| ≤ Real.exp (transP M / 8) →
      CondFail L (gridMeasure P) A {ω | ∃ j ≤ n - (k₁ : ℕ),
        ¬ ((frozenSeq g (Y / trialMass M)
              (respGuardSet' (ctNative Y E (ω.1 k₀)) 0 (Y / trialMass M) q₂ J₂ Ac₂ KV₂ K40₂
                ((L : ℝ) ^ 2) 40 g) x k₁
              (fun ω' => ctGridZ g (Y / trialMass M) ω' k₁ - ctGridZ g (Y / trialMass M) ω' k₀ +
                Y • ((Φ (ctHistVi Y (Y / trialMass M) g k₀ k₁ ω', ω'.1 k₁)).1 +
                  z • (Φ (ctHistVi Y (Y / trialMass M) g k₀ k₁ ω', ω'.1 k₁)).2)) ω j).1 = true ∧
          ((frozenSeq g (Y / trialMass M)
              (respGuardSet' (ctNative Y E (ω.1 k₀)) 0 (Y / trialMass M) q₂ J₂ Ac₂ KV₂ K40₂
                ((L : ℝ) ^ 2) 40 g) x k₁
              (fun ω' => ctGridZ g (Y / trialMass M) ω' k₁ - ctGridZ g (Y / trialMass M) ω' k₀ +
                Y • ((Φ (ctHistVi Y (Y / trialMass M) g k₀ k₁ ω', ω'.1 k₁)).1 +
                  z • (Φ (ctHistVi Y (Y / trialMass M) g k₀ k₁ ω', ω'.1 k₁)).2)) ω j).2,
            gridTime g (k₁ + j)) ∈ rootDomain' (ctNative Y E (ω.1 k₀)) 0 (Y / trialMass M) ∧
          ContGood (stateData' (ctNative Y E (ω.1 k₀)) 0 (Y / trialMass M)
              ((frozenSeq g (Y / trialMass M)
                (respGuardSet' (ctNative Y E (ω.1 k₀)) 0 (Y / trialMass M) q₂ J₂ Ac₂ KV₂ K40₂
                  ((L : ℝ) ^ 2) 40 g) x k₁
                (fun ω' => ctGridZ g (Y / trialMass M) ω' k₁ -
                  ctGridZ g (Y / trialMass M) ω' k₀ +
                  Y • ((Φ (ctHistVi Y (Y / trialMass M) g k₀ k₁ ω', ω'.1 k₁)).1 +
                    z • (Φ (ctHistVi Y (Y / trialMass M) g k₀ k₁ ω', ω'.1 k₁)).2)) ω j).2,
                gridTime g (k₁ + j)))
            q₂ m ρ₀ ef₂ bf₂ Bf₂ mlo₂ mhi₂ (Gr (k₁ + j)) {0, 60} Klow₂ o₂ Chigh₂
            (fieldEnv C₂ (1 / 5) (markTime M Y) Cs₂ (pVol L) (1 / (Y / trialMass M))
              (gridTime g (k₁ + j) - markTime M Y)))} 60 := by
  obtain ⟨q₂, J₂, KV₂, K40₂, hq2a, hq2b, bf₂, Bf₂, mlo₂, mhi₂, hbf₂, hbB₂, hmlo₂, hmm₂, Klow₂,
      hflow⟩ :=
    flow_continuation_low ((1 + q₁) / 2) (1 / 5) 2 Cm 1 ρ₀ (bf / 2) (2 * Bf) 1 κm κp 1 {0, 60}
      (fun j => Klow₁ j + 1) ⟨by linarith [hq.1], by linarith [hq.2]⟩ (by norm_num) (by norm_num)
      one_pos hρ ⟨by linarith [hb.1], by linarith [hb.1, hb.2]⟩ one_pos hκ
      ⟨by simp, by simp, by intro j hj; simp at hj; omega⟩ 60 (by norm_num)
  refine ⟨q₂, J₂, KV₂, K40₂, hq2a, hq2b, bf₂, Bf₂, mlo₂, mhi₂, hbf₂, hbB₂, hmlo₂, hmm₂, Klow₂,
    fun kmin => ?_⟩
  obtain ⟨o₂, hko, hk600, -, hflow2⟩ := hflow kmin
  refine ⟨o₂, hko, hk600, fun o₁ ho₁ Chigh₁ hCh₁ => ?_⟩
  have hc1 : 0 < min cκ 1 ∧ min cκ 1 ≤ 1 := ⟨lt_min hc.1 one_pos, min_le_right _ _⟩
  obtain ⟨b₀s, C', hb₀s, hC', hconvA⟩ := ct_entrance_of_contGood q₁ ρ₀ 1 bf Bf mlo mhi Chigh₁ Cm 1
    κm κp (min cκ 1) {0, 60} Klow₁ o₁ hq hρ.1 hb hm (by omega) hκ hc1 (by simp)
  obtain ⟨Ac₂, Chigh₂, C₂, Cs₂, ηin, hAc, hCh, hCs, hηin, hflow3⟩ := hflow2 C'
  refine ⟨Ac₂, Chigh₂, C₂, Cs₂, hAc, hCh, hCs, fun ef₂ hef₂ => ?_⟩
  obtain ⟨ei₂, cvol, hei, hei2, hcvol, AF₀, hAF⟩ := hflow3 ef₂ hef₂
  refine ⟨ei₂, hei, hei2, fun ε₁ hε₁ hε₁1 hε₁ei => ?_⟩
  obtain ⟨b₀e, C'e, hb₀e, hC'e, hconvB⟩ := ct_entrance_of_contGood q₁ ρ₀ ε₁ bf Bf mlo mhi Chigh₁
    Cm 1 κm κp (min cκ 1) {0, 60} Klow₁ o₁ hq hρ.1 hb hm (by omega) hκ hc1 (by simp)
  refine ⟨AF₀, fun AF hAF₀ => ?_⟩
  obtain ⟨N₀, hN⟩ := hAF AF hAF₀
  obtain ⟨b₀, hb₀pos, hb₀s', hb₀e', hb₀ei⟩ : ∃ b₀ : ℝ, 0 < b₀ ∧ b₀ ≤ b₀s ∧ b₀ ≤ b₀e ∧
      4 * b₀ ^ 95 ≤ ei₂ / 2 := by
    have hpos : 0 < min (min b₀s b₀e) (min 1 (ei₂ / 8)) :=
      lt_min (lt_min hb₀s hb₀e) (lt_min one_pos (by positivity))
    refine ⟨_, hpos, (min_le_left _ _).trans (min_le_left _ _),
      (min_le_left _ _).trans (min_le_right _ _), ?_⟩
    have h1 : min (min b₀s b₀e) (min 1 (ei₂ / 8)) ≤ 1 :=
      (min_le_right _ _).trans (min_le_left _ _)
    have h2 : min (min b₀s b₀e) (min 1 (ei₂ / 8)) ≤ ei₂ / 8 :=
      (min_le_right _ _).trans (min_le_right _ _)
    have h3 := pow_le_of_le_one hpos.le h1 (by norm_num : (95 : ℕ) ≠ 0)
    linarith
  have hrows := ct_rows cκ Cκ 2 1 1 ηin 1 cvol 0 0 0 0 0 q₁ b₀ 0 1 0 hc ⟨one_pos, one_lt_two⟩
    ⟨one_pos, hηin⟩ ⟨one_pos, hcvol⟩ hq.2 hb₀pos one_pos
  obtain ⟨M₀, hM₀⟩ := Filter.eventually_atTop.1
    (hrows.and (i2_eventually_log_le_lastTime (lt_of_lt_of_le hc.1 hc.2)))
  refine ⟨N₀, M₀, fun M hM E Y hE hY1 hY2 hY3 hY4 L _ hL n g k₀ k₁ Ng x P _ Gr Φ c₀ m A hGS hk
    hk1 hkn hcomp hshift hm1 hm2 hA hent z hz => ?_⟩
  subst hL
  obtain ⟨hR, hjlog⟩ := hM₀ M hM
  obtain ⟨⟨hγ0, hγ1, hγV⟩, -, -, -, hW2, ⟨-, hcv⟩, -, hrow8, -, hshiftrow, ⟨hS1a, hS1b, hC1⟩,
    ⟨hS4, -⟩, ⟨hC6, hrb, -⟩, -⟩ := hR E Y hY1 hY2 hY3 hY4 (Cκ * lastTime M) hjlog le_rfl
  have hY0 : 0 < Y := lt_of_lt_of_le hc.1 hY1
  have hr0 : 0 < markVar M := Real.exp_pos _
  have hk1n : (k₁ : ℕ) ≤ n := Nat.lt_succ_iff.mp k₁.isLt
  have hgt1 : gridTime g (k₁ : ℕ) = markTime M Y := by rw [i2_gridTime g k₁]; exact hk1
  have hgtn : gridTime g n = obsTime .transmission M Y := by
    have := i2_gridTime g (Fin.last n)
    rw [Fin.val_last] at this
    rw [this]; exact hkn
  have hgtn' : gridTime g ((k₁ : ℕ) + (n - (k₁ : ℕ))) = obsTime .transmission M Y := by
    rw [Nat.add_sub_cancel' hk1n]; exact hgtn
  obtain ⟨H0, hH0m, hH0A, hH0b⟩ := i2_base Y E k₀ k₁ hk A hA (fun ω hω => (hent ω hω).1)
  obtain ⟨z₀, hz₀⟩ : ∃ z₀ : GridSpace (Site (hostSide .transmission M)) n
      (fun _ => Site (hostSide .transmission M) → ℝ) → Site (hostSide .transmission M) → ℝ,
      z₀ = fun ω' => ctGridZ g (Y / trialMass M) ω' k₁ - ctGridZ g (Y / trialMass M) ω' k₀ +
        Y • ((Φ (ctHistVi Y (Y / trialMass M) g k₀ k₁ ω', ω'.1 k₁)).1 +
          z • (Φ (ctHistVi Y (Y / trialMass M) g k₀ k₁ ω', ω'.1 k₁)).2) := ⟨_, rfl⟩
  have hz₀m : Measurable[gridPast (k₁ : ℕ)] z₀ := by
    rw [hz₀]; exact i2_meas_z0 Y (Y / trialMass M) z g k₀ k₁ hk Φ hshift.1
  refine i2_condFail_congr _ A _ _ 60 ?_ (hN (hostSide .transmission M) n
    (fun _ => Site (hostSide .transmission M) → ℝ) P 0 (Y / trialMass M) g Ng x (k₁ : ℕ)
    (n - (k₁ : ℕ)) z₀ H0 (markTime M Y) (obsTime .transmission M Y) m (Gr k₁)
    (fun j => Gr ((k₁ : ℕ) + j)) A hGS (by norm_num) hW2 hcv hgt1 hgtn'
    (le_of_eq (Nat.add_sub_cancel' hk1n)) (hgtn.le.trans hW2.2.2.1) (fun j => hcomp _) hz₀m hH0m
    hH0b hA ?_)
  · intro ω hω
    subst hz₀
    simp only [Set.mem_ofPred_eq, hH0A ω hω]
  · intro ω hω
    obtain ⟨hop, hdom, hcg⟩ := hent ω hω
    obtain ⟨Z, hZ⟩ : ∃ Z : Site (hostSide .transmission M) → ℝ,
        Z = ctGridZ g (Y / trialMass M) ω k₁ - ctGridZ g (Y / trialMass M) ω k₀ := ⟨_, rfl⟩
    obtain ⟨u, hu⟩ : ∃ u : Site (hostSide .transmission M) → ℝ,
        u = Y • ((Φ (ctHistVi Y (Y / trialMass M) g k₀ k₁ ω, ω.1 k₁)).1 +
          z • (Φ (ctHistVi Y (Y / trialMass M) g k₀ k₁ ω, ω.1 k₁)).2) := ⟨_, rfl⟩
    have hzω : z₀ ω = Z + u := by rw [hz₀, hZ, hu]
    rw [← hZ] at hdom hcg
    have hub : ∀ x, |u x| ≤ markVar M ^ (100 : ℕ) := fun x => by
      rw [hu]
      exact (i2_shift_bound hshift hY0 hz _ x).trans hshiftrow
    have hcompZ : (Gr k₁).Comparable κm κp
        (ellOf (stateData' (ctNative Y E (ω.1 k₀)) 0 (Y / trialMass M) (Z, markTime M Y))) := by
      rw [i2_ellOf hγ0, ← hgt1]
      exact hcomp _
    obtain ⟨hdomA, -, hhighA⟩ := hconvA (markVar M) hr0 (hrb.trans hb₀s') _ hS4
      (ctNative Y E (ω.1 k₀)) 0 (Y / trialMass M) Z (markTime M Y) (markVar M ^ (-(1 / 10 : ℝ)))
      m (Gr k₁) (i2_realSym Y E _) (by norm_num) hγ0 hdom hS1a hS1b hC1 hm1 hm2
      (i2_contGood_mono hcg hε₁1) le_rfl hcompZ u hub
    obtain ⟨-, hlowB, -⟩ := hconvB (markVar M) hr0 (hrb.trans hb₀e') _ hS4
      (ctNative Y E (ω.1 k₀)) 0 (Y / trialMass M) Z (markTime M Y) (markVar M ^ (-(1 / 10 : ℝ)))
      m (Gr k₁) (i2_realSym Y E _) (by norm_num) hγ0 hdom hS1a hS1b hC1 hm1 hm2 hcg le_rfl
      hcompZ u hub
    have hacc : ε₁ + 4 * markVar M ^ (95 : ℕ) ≤ ei₂ := by
      have := pow_le_pow_left₀ hr0.le hrb 95
      linarith
    rw [hH0A ω hω, hzω]
    exact ⟨hdomA, i2_entranceLow_mono (hlowB ((1 + q₁) / 2) (1 / 5) 2 hC6
      (by linarith [hq.2]) hrow8) hacc, hhighA o₂ ho₁⟩

end Anderson2D.Native
