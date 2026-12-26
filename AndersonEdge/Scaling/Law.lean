module

public import AndersonEdge.Remesh.Rate
public import AndersonEdge.Scaling.Complete

/-!
# The limiting intensity on the space of curves

The measure `μ(v)` of §69.5 [ss:limit:5], the limit of the intensity kernels as `h → 0`, `s → ∞`:
the rate of convergence, smoothness in `v`, and measurability.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal

noncomputable section

namespace AndersonEdge

/-- The limiting intensity `μ(v)` on `𝒞`, §69.5 [ss:limit:5]: the limit along the meshes `2⁻ᵏ` on
the tori of side `4ᵏ`, of scaled side `2ᵏ`, at the upper edge. By (69.6) [disp:limit:6] no other
choice gives another measure. -/
def limitLaw (v : ℝ) : Measure Curve :=
  Classical.epsilon fun μ : Measure Curve => IsFiniteMeasure μ ∧ ∀ G : Curve → ℝ, IsBLTest G →
    Tendsto (fun k : ℕ => curveMean 1 ((1 / 2) ^ k) (4 ^ k) G v) atTop (𝓝 (∫ F, G F ∂μ))

/-- The integral `μ(v)(G)` of a test, §69.5 [ss:limit:5]. -/
def limitMean (G : Curve → ℝ) (v : ℝ) : ℝ := ∫ F, G F ∂limitLaw v

/-! ### The defining sequence -/

/-- The torus with `4ᵏ` sites on a side at the mesh `2⁻ᵏ` has scaled side `2ᵏ`. -/
private theorem law_side (k : ℕ) : (((4 : ℕ) ^ k : ℕ) : ℝ) * (1 / 2) ^ k = 2 ^ k := by
  push_cast
  rw [← mul_pow]
  norm_num

/-- For all large `k` the mesh `2⁻ᵏ` is at most `R^{-A}` and the scaled side is at least `R`. -/
private theorem law_small {R A : ℝ} (hR : 0 < R) : ∀ᶠ k : ℕ in atTop,
    (1 / 2 : ℝ) ^ k ≤ R ^ (-A) ∧ R ≤ (((4 : ℕ) ^ k : ℕ) : ℝ) * (1 / 2) ^ k := by
  have h1 := (tendsto_pow_atTop_nhds_zero_of_lt_one (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    (by norm_num)).eventually_le_const (Real.rpow_pos_of_pos hR (-A))
  have h2 := (tendsto_pow_atTop_atTop_of_one_lt (show (1 : ℝ) < 2
    by norm_num)).eventually_ge_atTop R
  filter_upwards [h1, h2] with k h1 h2
  exact ⟨h1, by rwa [law_side]⟩

/-- Beyond any bound there is a size at which `C R⁻¹` is small. -/
private theorem law_size (a C : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℝ, a ≤ R ∧ C * R ^ (-(1 : ℝ)) ≤ ε ∧ 1 ≤ R := by
  have h : Tendsto (fun R : ℝ => C * R ^ (-(1 : ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_rpow_neg_atTop one_pos).const_mul C
  obtain ⟨R, h1, h2⟩ := ((h.eventually_le_const hε).and (eventually_ge_atTop (max a 1))).exists
  exact ⟨R, (le_max_left _ _).trans h2, h1, (le_max_right _ _).trans h2⟩

/-- The derivatives of every order along the defining sequence are Cauchy, uniformly on bounded
sets of energies and uniformly in the test, by (69.6) [disp:limit:6]. -/
private theorem law_cauchy (hL : LastTest) (hP : GrowTest) (m : ℕ) (V : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ i, N ≤ i → ∀ j, N ≤ j → ∀ v : ℝ, |v| ≤ V → ∀ G : Curve → ℝ, IsBLTest G →
      |iteratedDeriv m (curveMean 1 ((1 / 2) ^ i) (4 ^ i) G) v -
        iteratedDeriv m (curveMean 1 ((1 / 2) ^ j) (4 ^ j) G) v| ≤ ε := by
  obtain ⟨C₂, hC₂, H⟩ := mesh_rate hL hP
  obtain ⟨A, C, -, -, H⟩ := H m 1
  obtain ⟨R, hR1, hR3, hR2⟩ := law_size (Real.exp (C₂ * (1 + V))) C hε
  obtain ⟨N, hN⟩ := eventually_atTop.1 (law_small (R := R) (A := A) (by linarith))
  refine ⟨N, fun i hi j hj v hv G hG => ?_⟩
  have hC₂0 : 0 ≤ C₂ := by linarith
  have hRv : Real.exp (C₂ * (1 + |v|)) ≤ R := (Real.exp_le_exp.2 (by gcongr)).trans hR1
  exact (H R v _ _ hRv (by positivity) (hN i hi).1 (by positivity) (hN j hj).1 1 1 (Or.inl rfl)
    (Or.inl rfl) (4 ^ i) (4 ^ j) (hN i hi).2 (hN j hj).2 G hG).trans hR3

/-- The measure `μ(v)` is finite and the defining sequence converges to it: "the bounded-Lipschitz
comparisons with bounded masses give a unique weak limit", §69.5 [ss:limit:5]. -/
private theorem law_exists (hL : LastTest) (hP : GrowTest) (v : ℝ) :
    IsFiniteMeasure (limitLaw v) ∧ ∀ G : Curve → ℝ, IsBLTest G →
      Tendsto (fun k : ℕ => curveMean 1 ((1 / 2) ^ k) (4 ^ k) G v) atTop (𝓝 (limitMean G v)) := by
  have := curve_complete
  have := curve_polish
  let μ : ℕ → FiniteMeasure Curve := fun k =>
    ⟨curveKernel 1 ((1 / 2) ^ k) (4 ^ k) v, (curveKernel_spec 1 (by positivity) v).1⟩
  obtain ⟨ν, hν, -⟩ := finite_complete (μ := μ) fun ε hε => by
    obtain ⟨N, hN⟩ := law_cauchy hL hP 0 |v| hε
    refine ⟨N, fun i hi j hj G hG => ?_⟩
    have := hN i hi j hj v le_rfl G hG
    rwa [iteratedDeriv_zero, iteratedDeriv_zero] at this
  exact Classical.epsilon_spec (p := fun μ : Measure Curve => IsFiniteMeasure μ ∧
      ∀ G : Curve → ℝ, IsBLTest G →
        Tendsto (fun k : ℕ => curveMean 1 ((1 / 2) ^ k) (4 ^ k) G v) atTop (𝓝 (∫ F, G F ∂μ)))
    ⟨(ν : Measure Curve), inferInstance, fun G hG => finite_tendsto_iff.1 hν G hG⟩

/-- The integral `μ(v)(G)` is smooth in `v`, and all its derivatives are limits of those of the
defining sequence, §69.5 [ss:limit:5]. -/
private theorem law_smooth (hL : LastTest) (hP : GrowTest) {G : Curve → ℝ} (hG : IsBLTest G) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (limitMean G) ∧ ∀ (m : ℕ) (v : ℝ),
      Tendsto (fun k : ℕ => iteratedDeriv m (curveMean 1 ((1 / 2) ^ k) (4 ^ k) G) v) atTop
        (𝓝 (iteratedDeriv m (limitMean G) v)) := by
  have h : ∀ V : ℝ, ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (limitMean G) (Set.Ioo (-V) V) ∧
      ∀ (m : ℕ), ∀ u ∈ Set.Ioo (-V) V,
        Tendsto (fun k : ℕ => iteratedDeriv m (curveMean 1 ((1 / 2) ^ k) (4 ^ k) G) u) atTop
          (𝓝 (iteratedDeriv m (limitMean G) u)) := fun V => by
    refine smooth_limit isOpen_Ioo (fun k => curveMean_smooth (Or.inl rfl) (by positivity) hG)
      (fun m ε hε => ?_) (fun u _ => (law_exists hL hP u).2 G hG)
    obtain ⟨N, hN⟩ := law_cauchy hL hP m V hε
    exact ⟨N, fun i j hi hj u hu => hN i hi j hj u (abs_lt.2 hu).le G hG⟩
  have hv : ∀ v : ℝ, v ∈ Set.Ioo (-(|v| + 1)) (|v| + 1) := fun v => abs_lt.1 (lt_add_one _)
  exact ⟨contDiff_iff_contDiffAt.2 fun v => (h _).1.contDiffAt (isOpen_Ioo.mem_nhds (hv v)),
    fun m v => (h _).2 m v (hv v)⟩

/-! ### The limiting intensity -/

/-- The limiting measures are finite, and their integrals against the tests are smooth in `v`,
§69.5 [ss:limit:5]. -/
theorem limitLaw_spec (hL : LastTest) (hP : GrowTest) : (∀ v, IsFiniteMeasure (limitLaw v)) ∧
    ∀ G : Curve → ℝ, IsBLTest G → ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (limitMean G) := by
  exact ⟨fun v => (law_exists hL hP v).1, fun G hG => (law_smooth hL hP hG).1⟩

/-- **(69.6) [disp:limit:6] with one endpoint at the limit**: "taking one endpoint to that limit
retains the `C_D R^{-D}` estimate", §69.5 [ss:limit:5], for every order of the derivative, at both
edges and for every side at least `R`. -/
theorem limitLaw_rate (hL : LastTest) (hP : GrowTest) : ∃ C₂ : ℝ, 3 ≤ C₂ ∧ ∀ (m : ℕ) (D : ℝ),
    ∃ A C : ℝ, 0 < A ∧ 0 < C ∧ ∀ R v h : ℝ, Real.exp (C₂ * (1 + |v|)) ≤ R → 0 < h →
      h ≤ R ^ (-A) → ∀ sg, IsEdgeSign sg → ∀ (l : ℕ) [NeZero l], R ≤ l * h →
        ∀ G : Curve → ℝ, IsBLTest G →
          |iteratedDeriv m (curveMean sg h l G) v - iteratedDeriv m (limitMean G) v| ≤
            C * R ^ (-D) := by
  obtain ⟨C₂, hC₂, H⟩ := mesh_rate hL hP
  refine ⟨C₂, hC₂, fun m D => ?_⟩
  obtain ⟨A, C, hA, hC, H⟩ := H m D
  refine ⟨A, C, hA, hC, fun R v h hR hh hhA sg hsg l _ hl G hG => ?_⟩
  have hR0 : 0 < R := (Real.exp_pos _).trans_le hR
  refine le_of_tendsto (((law_smooth hL hP hG).2 m v).const_sub _).abs ?_
  filter_upwards [law_small (A := A) hR0] with k hk
  exact H R v h _ hR hh hhA (by positivity) hk.1 sg 1 hsg (Or.inl rfl) l (4 ^ k) hl hk.2 G hG

/-- (69.6) [disp:limit:6] with one endpoint at the limit and the plane at the other. -/
theorem limitLaw_rate_plane (hL : LastTest) (hP : GrowTest) : ∃ C₂ : ℝ, 3 ≤ C₂ ∧
    ∀ (m : ℕ) (D : ℝ), ∃ A C : ℝ, 0 < A ∧ 0 < C ∧ ∀ R v h : ℝ, Real.exp (C₂ * (1 + |v|)) ≤ R →
      0 < h → h ≤ R ^ (-A) → ∀ (I : Set ℝ) (κ : ℝ → Measure Curve), IsPlaneKernel h I κ → v ∈ I →
        ∀ G : Curve → ℝ, IsBLTest G →
          |iteratedDeriv m (fun u => ∫ F, G F ∂κ u) v - iteratedDeriv m (limitMean G) v| ≤
            C * R ^ (-D) := by
  obtain ⟨C₂, hC₂, H⟩ := mesh_rate_plane hL hP
  refine ⟨C₂, hC₂, fun m D => ?_⟩
  obtain ⟨A, C, hA, hC, H⟩ := H m D
  refine ⟨A, C, hA, hC, fun R v h hR hh hhA I κ hκ hv G hG => ?_⟩
  have hR0 : 0 < R := (Real.exp_pos _).trans_le hR
  refine le_of_tendsto (((law_smooth hL hP hG).2 m v).const_sub _).abs ?_
  filter_upwards [law_small (A := A) hR0] with k hk
  rw [abs_sub_comm]
  exact H R v _ h hR (by positivity) hk.1 hh hhA 1 (Or.inl rfl) (4 ^ k) hk.2 I κ hκ hv G hG

/-- `v ↦ μ(v)(S)` is Borel for every Borel set `S` of curves. -/
theorem measurable_limitLaw (hL : LastTest) (hP : GrowTest) : Measurable limitLaw := by
  obtain ⟨hf, hs⟩ := limitLaw_spec hL hP
  exact measurable_of_tests hf fun G hG => (hs G hG).continuous

end AndersonEdge
