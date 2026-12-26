module

public import AndersonEdge.Volume.Change
public import AndersonEdge.Volume.Complete

/-!
# The kernel at infinite scaled side

The limit of the kernels of the tori at fixed mesh as the scaled side tends to infinity along all
periods, §69.4 [ss:limit:4]: "We write `s = ∞` for this kernel." The limit is taken in the
bounded-Lipschitz distance; its rate and its derivatives in the energy are those of the tori.
-/

@[expose] public section

open MeasureTheory Filter Topology

noncomputable section

namespace AndersonEdge

/-- `𝒞` is complete in the sup metric: "it is a closed subspace of the continuous functions there",
§69.3 [ss:limit:3]. -/
theorem curve_complete : CompleteSpace Curve := by
  have h : IsClosed {F : C(ENNReal, ℝ) | Monotone F ∧ F 0 = 0 ∧ F ⊤ = 1} :=
    (isClosed_monotone.preimage (continuous_pi fun a => continuous_eval_const a)).inter
      ((isClosed_eq (continuous_eval_const 0) continuous_const).inter
        (isClosed_eq (continuous_eval_const ⊤) continuous_const))
  exact h.completeSpace_coe

/-- A sequence of smooth functions on an open set whose derivatives of every order are uniformly
Cauchy and that converges pointwise has a smooth limit, and all derivatives converge,
§69.5 [ss:limit:5]. -/
theorem smooth_limit {I : Set ℝ} (hI : IsOpen I) {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ}
    (hf : ∀ n, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (f n))
    (hc : ∀ (m : ℕ) (ε : ℝ), 0 < ε → ∃ N, ∀ n k, N ≤ n → N ≤ k → ∀ u ∈ I,
      |iteratedDeriv m (f n) u - iteratedDeriv m (f k) u| ≤ ε)
    (hg : ∀ u ∈ I, Tendsto (fun n => f n u) atTop (𝓝 (g u))) :
    ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g I ∧ ∀ (m : ℕ), ∀ u ∈ I,
      Tendsto (fun n => iteratedDeriv m (f n) u) atTop (𝓝 (iteratedDeriv m g u)) := by
  -- the pointwise limit of the derivatives of order `m`
  set G : ℕ → ℝ → ℝ := fun m u => limUnder atTop fun n => iteratedDeriv m (f n) u with hGdef
  have lim : ∀ m, ∀ u ∈ I, Tendsto (fun n => iteratedDeriv m (f n) u) atTop (𝓝 (G m u)) := by
    intro m u hu
    refine tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete
      (Metric.cauchySeq_iff.2 fun ε hε => ?_))
    obtain ⟨N, hN⟩ := hc m (ε / 2) (half_pos hε)
    refine ⟨N, fun n hn k hk => ?_⟩
    rw [Real.dist_eq]
    exact (hN n k hn hk u hu).trans_lt (half_lt_self hε)
  have unif : ∀ m, TendstoUniformlyOn (fun n => iteratedDeriv m (f n)) (G m) atTop I := by
    intro m
    refine Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_
    obtain ⟨N, hN⟩ := hc m (ε / 2) (half_pos hε)
    refine eventually_atTop.2 ⟨N, fun n hn u hu => ?_⟩
    rw [Real.dist_eq]
    refine lt_of_le_of_lt ?_ (half_lt_self hε)
    refine le_of_tendsto ((lim m u hu).sub tendsto_const_nhds).abs ?_
    filter_upwards [eventually_ge_atTop N] with k hk
    exact hN k n hk hn u hu
  have der : ∀ m, ∀ u ∈ I, HasDerivAt (G m) (G (m + 1) u) u := by
    intro m u hu
    refine hasDerivAt_of_tendstoUniformlyOn (f := fun n => iteratedDeriv m (f n))
      (f' := fun n => iteratedDeriv (m + 1) (f n)) hI (unif (m + 1))
      (Eventually.of_forall fun n x _ => ?_) (lim m) hu
    rw [iteratedDeriv_succ]
    exact ((hf n).differentiable_iteratedDeriv m (by exact_mod_cast WithTop.coe_lt_top m)
      x).hasDerivAt
  have eq : ∀ m, Set.EqOn (iteratedDeriv m g) (G m) I := by
    intro m
    induction m with
    | zero =>
      intro u hu
      have h0 := lim 0 u hu
      simp only [iteratedDeriv_zero] at h0 ⊢
      exact tendsto_nhds_unique (hg u hu) h0
    | succ m ih =>
      intro u hu
      rw [iteratedDeriv_succ, (ih.eventuallyEq_of_mem (hI.mem_nhds hu)).deriv_eq]
      exact (der m u hu).deriv
  refine ⟨?_, fun m u hu => ?_⟩
  · refine contDiffOn_of_differentiableOn_deriv fun m _ => ?_
    refine DifferentiableOn.congr
      (fun u hu => (der m u hu).differentiableAt.differentiableWithinAt) fun u hu => ?_
    rw [iteratedDerivWithin_of_isOpen hI hu, eq m hu]
  · rw [eq m hu]
    exact lim m u hu

/-- The kernel `μ_{h,∞}(v)` on `𝒞` of the end of §69.4 [ss:limit:4]: the limit in the
bounded-Lipschitz distance of the kernels of all tori at the mesh `h` as the side tends to
infinity. -/
def limitKernel (h v : ℝ) : Measure Curve :=
  Classical.epsilon fun μ : Measure Curve => IsFiniteMeasure μ ∧
    Tendsto (fun n : ℕ => blDist (curveKernel 1 h (n + 1) v) μ) atTop (𝓝 0)

/-- A test of the curve, read at the curve of a torus state, is a mark, §69.3 [ss:limit:3]. -/
private theorem mark_curve {l : ℕ} [NeZero l] {h : ℝ} (hh : 0 < h) {G : Curve → ℝ}
    (hG : Measurable G) : IsMark fun (_ : Site l → ℝ) (ψ : Site l → ℂ) => G (torusCurve h ψ) where
  meas := hG.comp ((measurable_torusCurve hh).comp measurable_snd)
  phase _ ψ c hc := congrArg G
    (torusCurve_congr h fun x => by rw [Pi.smul_apply, smul_eq_mul, norm_mul, hc, one_mul])

/-- The mean of a test is smooth in the energy for a torus of any side, §69.3 [ss:limit:3]. -/
private theorem mean_smooth {l : ℕ} [NeZero l] {sg h : ℝ} (hsg : IsEdgeSign sg) (hh : 0 < h)
    {G : Curve → ℝ} (hG : IsBLTest G) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun u => ∫ F, G F ∂curveKernel sg h l u := by
  have hm := hG.lip.continuous.measurable
  have e : (fun u => ∫ F, G F ∂curveKernel sg h l u) =
      kernelMean (l := l) sg h fun _ ψ => G (torusCurve h ψ) :=
    funext fun u => integral_curveKernel sg hh hm hG.bound u
  rw [e]
  exact (kernelMean_frame hsg hh (mark_curve hh hm) (B := 1) fun _ _ => hG.bound _).1

/-- The error `C / s` at the sides `n + n₀ + 1` tends to zero, §69.4 [ss:limit:4]. -/
private theorem rpow_neg_one_tendsto {C h : ℝ} (hh : 0 < h) (n₀ : ℕ) :
    Tendsto (fun n : ℕ => C * (((n + n₀ + 1 : ℕ) : ℝ) * h) ^ (-(1 : ℝ))) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ => ((n + n₀ + 1 : ℕ) : ℝ) * h) atTop atTop := by
    refine Tendsto.atTop_mul_const hh (tendsto_natCast_atTop_atTop.comp ?_)
    exact tendsto_atTop_mono (fun n => by simp only [id]; omega) tendsto_id
  simpa using ((tendsto_rpow_neg_atTop (y := 1) one_pos).comp h1).const_mul C

/-- All large periods have scaled side at least `R`, §69.4 [ss:limit:4]. -/
private theorem exists_side {h R : ℝ} (hh : 0 < h) : ∃ n₀ : ℕ, ∀ n, n₀ ≤ n → R ≤ (n : ℝ) * h := by
  refine ⟨⌈R / h⌉₊, fun n hn => ?_⟩
  have h1 : R / h ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast hn)
  rwa [div_le_iff₀ hh] at h1

/-- From the comparison of all large sides with error `C / R`, the kernels at one energy converge to
`limitKernel`, which is finite, §69.4 [ss:limit:4]. -/
private theorem limit_conv {C₀ h₀ C₂ C : ℝ}
    (H : ∀ h R v : ℝ, 0 < h → h ≤ h₀ → StripRange C₀ C₂ h R v → ∀ (l₁ l₂ : ℕ) [NeZero l₁]
      [NeZero l₂], R ≤ l₁ * h → R ≤ l₂ * h → ∀ G : Curve → ℝ, IsBLTest G →
        |∫ F, G F ∂curveKernel 1 h l₁ v - ∫ F, G F ∂curveKernel 1 h l₂ v| ≤ C * R ^ (-(1 : ℝ)))
    {h v : ℝ} (hh : 0 < h) (hhh : h ≤ h₀) (hv : |v| + 3 ≤ C₀⁻¹ * Real.log (1 / h)) :
    IsFiniteMeasure (limitKernel h v) ∧ ∀ G : Curve → ℝ, IsBLTest G →
      Tendsto (fun n : ℕ => ∫ F, G F ∂curveKernel 1 h (n + 1) v) atTop
        (𝓝 (∫ F, G F ∂limitKernel h v)) := by
  have := curve_complete
  have := curve_polish
  obtain ⟨n₀, hn₀⟩ := exists_side (R := Real.exp (C₂ * (1 + |v|))) hh
  have hf : ∀ n : ℕ, IsFiniteMeasure (curveKernel 1 h (n + 1) v) := fun n =>
    (curveKernel_spec 1 hh v).1
  have cau : ∀ n k, n ≤ k →
      blDist (curveKernel 1 h (n + n₀ + 1) v) (curveKernel 1 h (k + n₀ + 1) v) ≤
        C * (((n + n₀ + 1 : ℕ) : ℝ) * h) ^ (-(1 : ℝ)) := fun n k hnk => by
    refine (blDist_le_iff _ _).2 fun G hG => ?_
    exact H h (((n + n₀ + 1 : ℕ) : ℝ) * h) v hh hhh ⟨hv, hn₀ _ (by omega)⟩ (n + n₀ + 1)
      (k + n₀ + 1) le_rfl (by gcongr) G hG
  obtain ⟨ν, hν, hr⟩ := blDist_complete (μ := fun n => curveKernel 1 h (n + n₀ + 1) v)
    (rpow_neg_one_tendsto hh n₀) cau
  have h0 : ∀ μ ν : Measure Curve, 0 ≤ blDist μ ν := fun μ ν =>
    Real.iSup_nonneg fun _ => abs_nonneg _
  have ht : Tendsto (fun n : ℕ => blDist (curveKernel 1 h (n + 1) v) ν) atTop (𝓝 0) := by
    rw [← tendsto_add_atTop_iff_nat n₀]
    exact squeeze_zero (fun n => h0 _ _) hr (rpow_neg_one_tendsto hh n₀)
  have hs : IsFiniteMeasure (limitKernel h v) ∧
      Tendsto (fun n : ℕ => blDist (curveKernel 1 h (n + 1) v) (limitKernel h v)) atTop (𝓝 0) :=
    Classical.epsilon_spec (p := fun μ : Measure Curve => IsFiniteMeasure μ ∧
      Tendsto (fun n : ℕ => blDist (curveKernel 1 h (n + 1) v) μ) atTop (𝓝 0)) ⟨ν, hν, ht⟩
  have := hs.1
  refine ⟨hs.1, fun G hG => ?_⟩
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun n => dist_nonneg) (fun n => ?_) hs.2
  rw [Real.dist_eq]
  exact (blDist_le_iff _ _).1 le_rfl G hG

/-- With the constants doubled, the strip condition at `v` covers every energy of the unit
neighbourhood of `v`, §69.2 [ss:limit:2]. -/
private theorem limit_strip_near {C₀ C₂ h R v u : ℝ} (hC₂ : 3 ≤ C₂)
    (hv : |v| + 3 ≤ (2 * C₀)⁻¹ * Real.log (1 / h)) (hu : u ∈ Set.Ioo (v - 1) (v + 1))
    (hR : Real.exp (2 * C₂ * (1 + |v|)) ≤ R) : StripRange C₀ C₂ h R u := by
  have h1 : |u| ≤ |v| + 1 := by
    have h2 : |u| - |v| ≤ |u - v| := abs_sub_abs_le_abs_sub u v
    have h3 : |u - v| < 1 := by rw [abs_lt]; constructor <;> linarith [hu.1, hu.2]
    linarith
  have h0 := abs_nonneg v
  refine ⟨?_, le_trans (Real.exp_le_exp.2 (by nlinarith)) hR⟩
  rw [mul_inv] at hv
  linarith

/-- **(69.5) [disp:limit:5] with one infinite side,** §69.4 [ss:limit:4]. In the strip of
§69.2 [ss:limit:2] the kernel at `s = ∞` is a finite measure, its mean of every test is smooth in
the energy, and for every order `m` of the derivative and every power `D` the kernels of all tori of
scaled side at least `R`, at both edges, differ from it by at most `C R^{-D}`. -/
theorem limitKernel_spec (hL : LastTest) (hG : GrowTest) : ∃ C₀ h₀ C₂ : ℝ, 2 * Real.pi ≤ C₀ ∧
    0 < h₀ ∧ h₀ ≤ 1 / 20 ∧ 3 ≤ C₂ ∧ (∀ h v : ℝ, 0 < h → h ≤ h₀ →
      |v| + 3 ≤ C₀⁻¹ * Real.log (1 / h) → IsFiniteMeasure (limitKernel h v) ∧
        ∀ G : Curve → ℝ, IsBLTest G → ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
          (fun u => ∫ F, G F ∂limitKernel h u) (Set.Ioo (v - 1) (v + 1))) ∧
    ∀ (m : ℕ) (D : ℝ), ∃ C : ℝ, 0 < C ∧ ∀ h R v : ℝ, 0 < h → h ≤ h₀ → StripRange C₀ C₂ h R v →
      ∀ (l : ℕ) [NeZero l], R ≤ l * h → ∀ sg, IsEdgeSign sg → ∀ G : Curve → ℝ, IsBLTest G →
        |iteratedDeriv m (fun u => ∫ F, G F ∂curveKernel sg h l u) v -
          iteratedDeriv m (fun u => ∫ F, G F ∂limitKernel h u) v| ≤ C * R ^ (-D) := by
  obtain ⟨C₀, h₀, C₂, a1, a2, a3, a4, H⟩ := volume_chain hL hG
  have conv : ∀ {h v : ℝ}, 0 < h → h ≤ h₀ → |v| + 3 ≤ C₀⁻¹ * Real.log (1 / h) →
      IsFiniteMeasure (limitKernel h v) ∧ ∀ G : Curve → ℝ, IsBLTest G →
        Tendsto (fun n : ℕ => ∫ F, G F ∂curveKernel 1 h (n + 1) v) atTop
          (𝓝 (∫ F, G F ∂limitKernel h v)) := by
    obtain ⟨C, _, H1⟩ := H 0 1
    refine fun hh hhh hv => limit_conv (C₀ := C₀) (h₀ := h₀) (C₂ := C₂) (C := C)
      (fun h R v hh hhh hS l₁ l₂ _ _ g1 g2 G hGt => ?_) hh hhh hv
    simpa only [iteratedDeriv_zero] using
      H1 h R v hh hhh hS l₁ l₂ g1 g2 1 1 (Or.inl rfl) (Or.inl rfl) G hGt
  have sm : ∀ h v : ℝ, 0 < h → h ≤ h₀ → |v| + 3 ≤ (2 * C₀)⁻¹ * Real.log (1 / h) →
      ∀ G : Curve → ℝ, IsBLTest G → ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
          (fun u => ∫ F, G F ∂limitKernel h u) (Set.Ioo (v - 1) (v + 1)) ∧ ∀ m : ℕ,
        ∀ u ∈ Set.Ioo (v - 1) (v + 1), Tendsto (fun n : ℕ => iteratedDeriv m
          (fun u => ∫ F, G F ∂curveKernel 1 h (n + 1) u) u) atTop
            (𝓝 (iteratedDeriv m (fun u => ∫ F, G F ∂limitKernel h u) u)) := by
    intro h v hh hhh hv G hGt
    refine smooth_limit isOpen_Ioo (fun n => ?_) (fun m ε hε => ?_) fun u hu => ?_
    · exact mean_smooth (Or.inl rfl) hh hGt
    · obtain ⟨C, hC, H⟩ := H m 1
      obtain ⟨n₀, hn₀⟩ := exists_side (h := h)
        (R := max (Real.exp (2 * C₂ * (1 + |v|))) (C / ε)) hh
      refine ⟨n₀, fun n k hn hk u hu => ?_⟩
      have := H h (max (Real.exp (2 * C₂ * (1 + |v|))) (C / ε)) u hh hhh
        (limit_strip_near a4 hv hu (le_max_left _ _)) (n + 1) (k + 1) (hn₀ _ (by omega))
        (hn₀ _ (by omega)) 1 1 (Or.inl rfl) (Or.inl rfl) G hGt
      refine this.trans ?_
      have hp : 0 < max (Real.exp (2 * C₂ * (1 + |v|))) (C / ε) :=
        lt_max_of_lt_left (Real.exp_pos _)
      rw [Real.rpow_neg_one, mul_inv_le_iff₀ hp]
      calc C = ε * (C / ε) := by field_simp
        _ ≤ _ := by gcongr; exact le_max_right _ _
    · exact (conv hh hhh (limit_strip_near (R := _) a4 hv hu le_rfl).strip).2 G hGt
  refine ⟨2 * C₀, h₀, 2 * C₂, by linarith [Real.pi_pos], a2, a3, by linarith,
    fun h v hh hhh hv => ⟨?_, ?_⟩, fun m D => ?_⟩
  · refine (conv hh hhh ?_).1
    exact (limit_strip_near (R := _) a4 hv (u := v) (by constructor <;> linarith) le_rfl).strip
  · exact fun G hGt => (sm h v hh hhh hv G hGt).1
  · obtain ⟨C, hC, H⟩ := H m D
    refine ⟨C, hC, fun h R v hh hhh hS l _ hl sg hsg G hGt => ?_⟩
    have hv : v ∈ Set.Ioo (v - 1) (v + 1) := by constructor <;> linarith
    have lim := (sm h v hh hhh hS.strip G hGt).2 m v hv
    obtain ⟨n₀, hn₀⟩ := exists_side (h := h) (R := R) hh
    refine le_of_tendsto (tendsto_const_nhds.sub lim).abs ?_
    filter_upwards [eventually_ge_atTop n₀] with n hn
    exact H h R v hh hhh (limit_strip_near a4 hS.strip hv hS.size) l (n + 1) hl (hn₀ _ (by omega))
      sg 1 hsg (Or.inl rfl) G hGt

/-- A family of finite measures on `𝒞` whose means of all tests are continuous in the parameter is
a measurable family. -/
theorem measurable_of_tests {T : Type*} [TopologicalSpace T] [MeasurableSpace T] [BorelSpace T]
    {κ : T → Measure Curve} (hκ : ∀ t, IsFiniteMeasure (κ t))
    (hc : ∀ G : Curve → ℝ, IsBLTest G → Continuous fun t => ∫ F, G F ∂κ t) : Measurable κ := by
  -- the mass of a closed set is a limit of means of thickened indicators
  have closed : ∀ S : Set Curve, IsClosed S → Measurable fun t => κ t S := by
    intro S hS
    set δ : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1) with hδ
    have δpos : ∀ n, 0 < δ n := fun n => by positivity
    have δle : ∀ n, δ n ≤ 1 := fun n => by
      rw [hδ]
      exact (div_le_one (by positivity)).2 (by linarith [n.cast_nonneg (α := ℝ)])
    refine ENNReal.measurable_of_tendsto
      (f := fun n t => ∫⁻ F, (thickenedIndicator (δpos n) S F : ENNReal) ∂κ t) (fun n => ?_) ?_
    · have test : IsBLTest fun F => δ n * (thickenedIndicator (δpos n) S F : ℝ) := by
        refine ⟨fun F => ?_, LipschitzWith.of_dist_le_mul fun F F' => ?_⟩
        · rw [abs_of_nonneg (mul_nonneg (δpos n).le (NNReal.coe_nonneg _))]
          have h1 : (thickenedIndicator (δpos n) S F : ℝ) ≤ 1 := by
            exact_mod_cast thickenedIndicator_le_one (δpos n) S F
          exact (mul_le_mul (δle n) h1 (NNReal.coe_nonneg _) zero_le_one).trans_eq (one_mul 1)
        · have := (lipschitzWith_thickenedIndicator (δpos n) S).dist_le_mul F F'
          rw [NNReal.dist_eq, NNReal.coe_inv, Real.coe_toNNReal _ (δpos n).le] at this
          rw [Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos (δpos n), NNReal.coe_one, one_mul]
          calc _ ≤ δ n * ((δ n)⁻¹ * dist F F') := mul_le_mul_of_nonneg_left this (δpos n).le
            _ = dist F F' := mul_inv_cancel_left₀ (δpos n).ne' _
      have e : (fun t => ∫⁻ F, (thickenedIndicator (δpos n) S F : ENNReal) ∂κ t) = fun t =>
          ENNReal.ofReal
            ((δ n)⁻¹ * ∫ F, δ n * (thickenedIndicator (δpos n) S F : ℝ) ∂κ t) := by
        funext t
        have := hκ t
        have hi : Integrable (fun F => (thickenedIndicator (δpos n) S F : ℝ)) (κ t) :=
          Integrable.of_bound (NNReal.continuous_coe.comp
            (thickenedIndicator (δpos n) S).continuous).aestronglyMeasurable 1
              (Eventually.of_forall fun F => by
                rw [Real.norm_eq_abs, abs_of_nonneg (NNReal.coe_nonneg _)]
                exact_mod_cast thickenedIndicator_le_one (δpos n) S F)
        rw [integral_const_mul, inv_mul_cancel_left₀ (δpos n).ne']
        exact lintegral_coe_eq_integral _ hi
      rw [e]
      exact (measurable_const.mul (hc _ test).measurable).ennreal_ofReal
    · refine tendsto_pi_nhds.2 fun t => ?_
      have := hκ t
      exact tendsto_lintegral_thickenedIndicator_of_isClosed (κ t) hS δpos
        tendsto_one_div_add_atTop_nhds_zero_nat
  refine Measure.measurable_of_measurable_coe κ fun s hs => ?_
  have hgen : (inferInstance : MeasurableSpace Curve) =
      MeasurableSpace.generateFrom {S : Set Curve | IsClosed S} :=
    BorelSpace.measurable_eq.trans borel_eq_generateFrom_isClosed
  induction s, hs using MeasurableSpace.induction_on_inter hgen isPiSystem_isClosed with
  | empty => simp
  | basic S hS => exact closed S hS
  | compl S hS ih =>
    have e : (fun t => κ t Sᶜ) = fun t => κ t Set.univ - κ t S := funext fun t => by
      have := hκ t
      exact measure_compl hS (measure_ne_top _ _)
    rw [e]
    exact (closed _ isClosed_univ).sub ih
  | iUnion f hd hm ih =>
    have e : (fun t => κ t (⋃ i, f i)) = fun t => ∑' i, κ t (f i) :=
      funext fun t => measure_iUnion hd hm
    rw [e]
    exact Measurable.tsum ih

end AndersonEdge
