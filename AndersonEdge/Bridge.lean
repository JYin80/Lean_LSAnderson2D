module

public import Anderson2D.Count.Radius
public import Anderson2D.MainDefs
public import Anderson2D.Plane.Construct
public import AndersonEdge.MainDefs

/-!
# Agreement with the definitions of Anderson2D, and first properties of the units

The model of (2.2) [eq:model], its radius and its spectral predicates are the same objects as in
`Anderson2D.MainDefs`, by definition. The second part has elementary facts on the units of
(2.1) [eq:shift], on the radius and on the sums over states, and three concrete checks of the
hypotheses of the main statements.
-/

@[expose] public section

/-! ### The common definitions -/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace AndersonEdge

/-- The density scale `height` of (2.14) [eq:fullscale] is the one of Anderson2D. -/
theorem bridge_height : @AndersonEdge.height = @Anderson2D.height := rfl

/-- The torus `Site` of §2 [sec:results] is the one of Anderson2D. -/
theorem bridge_Site : @AndersonEdge.Site = @Anderson2D.Site := rfl

/-- The periodic distance `cyclicDist` of §2 [sec:results] is the one of Anderson2D. -/
theorem bridge_cyclicDist : @AndersonEdge.cyclicDist = @Anderson2D.cyclicDist := rfl

/-- The max distance on the torus `torusDist` of (2.3) [eq:radius] is the one of Anderson2D. -/
theorem bridge_torusDist : @AndersonEdge.torusDist = @Anderson2D.torusDist := rfl

/-- The adjacency matrix `hopping` of (2.2) [eq:model] is the one of Anderson2D. -/
theorem bridge_hopping : @AndersonEdge.hopping = @Anderson2D.hopping := rfl

/-- The Gaussian law on the torus `noiseLaw` of (2.2) [eq:model] is the one of Anderson2D. -/
theorem bridge_noiseLaw : @AndersonEdge.noiseLaw = @Anderson2D.noiseLaw := rfl

/-- The torus operator `hamiltonian` of (2.2) [eq:model] is the one of Anderson2D. -/
theorem bridge_hamiltonian : @AndersonEdge.hamiltonian = @Anderson2D.hamiltonian := rfl

/-- The shifted torus operator `pencil` of (2.2) [eq:model] is the one of Anderson2D. -/
theorem bridge_pencil : @AndersonEdge.pencil = @Anderson2D.pencil := rfl

/-- The integrand of the fractional moment `greenHalf` of Theorem 8 [main:decay] is the one of
Anderson2D. -/
theorem bridge_greenHalf : @AndersonEdge.greenHalf = @Anderson2D.greenHalf := rfl

/-- The half-mass test on the torus `halfMassWithin` of (2.3) [eq:radius] is the one of
Anderson2D. -/
theorem bridge_halfMassWithin : @AndersonEdge.halfMassWithin = @Anderson2D.halfMassWithin := rfl

/-- The predicate of a simple eigenbasis `simpleFrame` of (2.4) [eq:intensity] is the one of
Anderson2D. -/
theorem bridge_simpleFrame : @AndersonEdge.simpleFrame = @Anderson2D.simpleFrame := rfl

/-- The spectral coefficient of a column `atomEntry` of (2.18) [main:variation] is the one of
Anderson2D. -/
theorem bridge_atomEntry : @AndersonEdge.atomEntry = @Anderson2D.atomEntry := rfl

/-- The plane `Plane` of (2.2) [eq:model] is the one of Anderson2D. -/
theorem bridge_Plane : @AndersonEdge.Plane = @Anderson2D.Plane := rfl

/-- The max distance on the plane `planeDist` of (2.3) [eq:radius] is the one of Anderson2D. -/
theorem bridge_planeDist : @AndersonEdge.planeDist = @Anderson2D.planeDist := rfl

/-- The Gaussian law on the plane `planeLaw` of (2.2) [eq:model] is the one of Anderson2D. -/
theorem bridge_planeLaw : @AndersonEdge.planeLaw = @Anderson2D.planeLaw := rfl

/-- The plane operator `planeApply` of (2.2) [eq:model] is the one of Anderson2D. -/
theorem bridge_planeApply : @AndersonEdge.planeApply = @Anderson2D.planeApply := rfl

/-- The predicate of an eigenvector on the plane `IsPlaneEigen` of (2.2) [eq:model] is the one of
Anderson2D. -/
theorem bridge_IsPlaneEigen : @AndersonEdge.IsPlaneEigen = @Anderson2D.IsPlaneEigen := rfl

/-- The predicate of a unit vector on the plane `IsUnitVec` of (2.3) [eq:radius] is the one of
Anderson2D. -/
theorem bridge_IsUnitVec : @AndersonEdge.IsUnitVec = @Anderson2D.IsUnitVec := rfl

/-- The predicate of a resolvent column `IsResolventColumn` of (2.2) [eq:model] is the one of
Anderson2D. -/
theorem bridge_IsResolventColumn :
    @AndersonEdge.IsResolventColumn = @Anderson2D.IsResolventColumn := rfl

/-- The predicate of the spectral kernel `IsSpectralKernel` of (2.18) [main:variation] is the one of
Anderson2D. -/
theorem bridge_IsSpectralKernel :
    @AndersonEdge.IsSpectralKernel = @Anderson2D.IsSpectralKernel := rfl

/-- The modulus of the evolution kernel `evolutionEntry` of (2.18) [main:variation] is the one of
Anderson2D. -/
theorem bridge_evolutionEntry : @AndersonEdge.evolutionEntry = @Anderson2D.evolutionEntry := rfl

/-- The predicate of pure point spectrum `PurePointOn` of Theorem 1 [th:scales] is the one of
Anderson2D. -/
theorem bridge_PurePointOn : @AndersonEdge.PurePointOn = @Anderson2D.PurePointOn := rfl

/-- The predicate of simple eigenvalues `SimpleOn` of Theorem 1 [th:scales] is the one of
Anderson2D. -/
theorem bridge_SimpleOn : @AndersonEdge.SimpleOn = @Anderson2D.SimpleOn := rfl

/-- The predicate of decaying eigenvectors `DecayOn` of Theorem 1 [th:scales] is the one of
Anderson2D. -/
theorem bridge_DecayOn : @AndersonEdge.DecayOn = @Anderson2D.DecayOn := rfl

/-- The half-mass test on the plane `planeHalfMassWithin` of (2.3) [eq:radius] is the one of
Anderson2D. -/
theorem bridge_planeHalfMassWithin :
    @AndersonEdge.planeHalfMassWithin = @Anderson2D.planeHalfMassWithin := rfl

/-! ### Units, radius and sums over states -/

/-- `√M = λ⁻¹`, for `M` of (2.1) [eq:shift]. -/
theorem sqrt_invDisorder {lam : ℝ} (h : 0 < lam) : Real.sqrt (invDisorder lam) = lam⁻¹ := by
  rw [invDisorder, ← inv_pow, Real.sqrt_sq (inv_nonneg.2 h.le)]

/-- `ω / √M = λ ω`, so the potential of `hamiltonian` is the one of (2.2) [eq:model]. -/
theorem hamiltonian_invDisorder {l : ℕ} [NeZero l] {lam : ℝ} (h : 0 < lam) (ω : Site l → ℝ) :
    hamiltonian (invDisorder lam) ω =
      hopping l + Matrix.diagonal fun x => ((lam * ω x : ℝ) : ℂ) := by
  have : ∀ x, ω x / Real.sqrt (invDisorder lam) = lam * ω x := fun x => by
    rw [sqrt_invDisorder h, div_inv_eq_mul, mul_comm]
  simp only [hamiltonian, this]

/-- The kernel `planeKernel` is the spectral kernel of the plane operator, in the sense of
(2.18) [main:variation], for every sample. -/
theorem planeKernel_spec (M : ℝ) (ω : Plane → ℝ) : IsSpectralKernel M ω (planeKernel M ω) :=
  Classical.epsilon_spec ⟨_, Anderson2D.isSpectralKernel_spectralKernel M ω⟩

/-- The kernel `planeKernel` of (2.18) [main:variation] is the spectral kernel constructed in
Anderson2D. -/
theorem planeKernel_eq (M : ℝ) (ω : Plane → ℝ) : planeKernel M ω = Anderson2D.spectralKernel M ω :=
  Anderson2D.isSpectralKernel_unique (planeKernel_spec M ω)
    (Anderson2D.isSpectralKernel_spectralKernel M ω)

/-- At the free edge `E = 4` the scaled energy is `u_E = c_λ`, (2.1) [eq:shift]. -/
theorem scaledEnergy_four {lam : ℝ} (h : 0 < lam) : scaledEnergy lam 4 = edgeShift lam := by
  have h2 : lam ^ 2 ≠ 0 := (pow_pos h 2).ne'
  simp [scaledEnergy, shiftedEdge, invDisorder, h2]

/-- On the branch of sign `sg` the scaled energy (2.1) [eq:shift] of `±(B_λ - λ² v)` is `v`, as long
as `λ² v ≤ B_λ`. -/
theorem scaledEnergy_branch {sg lam v : ℝ} (hs : IsEdgeSign sg) (h : 0 < lam)
    (hv : lam ^ 2 * v ≤ shiftedEdge lam) : scaledEnergy lam (branchEnergy sg lam v) = v := by
  have h2 : lam ^ 2 ≠ 0 := (pow_pos h 2).ne'
  have : |branchEnergy sg lam v| = shiftedEdge lam - lam ^ 2 * v := by
    rcases hs with rfl | rfl
    · rw [branchEnergy, one_mul, abs_of_nonneg (by linarith)]
    · rw [branchEnergy, neg_one_mul, abs_neg, abs_of_nonneg (by linarith)]
  rw [scaledEnergy, this, invDisorder]
  field_simp
  ring

/-- The radius (2.3) [eq:radius] of a unit vector on a torus, against every real `R`: `r < R` means
that some natural `j < R` passes the half-mass test, and `R < r` means that `R` fails it. -/
theorem torusRadius_tests {l : ℕ} [NeZero l] {ψ : Site l → ℂ} (hψ : ∑ y, ‖ψ y‖ ^ 2 = 1) (R : ℝ) :
    ((torusRadius ψ : ℝ) < R ↔ ∃ j : ℕ, (j : ℝ) < R ∧ halfMassWithin ψ j) ∧
      (R < torusRadius ψ ↔ ¬halfMassWithin ψ R) := by
  have hr : torusRadius ψ = Anderson2D.halfMassRadius ψ := by
    refine IsLeast.csInf_eq ⟨(Anderson2D.halfMassWithin_iff_radius_le hψ _).2 le_rfl,
      fun m hm => ?_⟩
    exact_mod_cast (Anderson2D.halfMassWithin_iff_radius_le hψ _).1 hm
  rw [hr]
  refine ⟨⟨fun h => ⟨_, h, (Anderson2D.halfMassWithin_iff_radius_le hψ _).2 le_rfl⟩,
    fun ⟨j, hj, h⟩ => ((Anderson2D.halfMassWithin_iff_radius_le hψ _).1 h).trans_lt hj⟩, ?_⟩
  change _ ↔ ¬Anderson2D.halfMassWithin ψ R
  rw [Anderson2D.halfMassWithin_iff_radius_le hψ, not_le]

open Classical in
/-- On a simple frame `torusSum`, the sum over states in (2.4) [eq:intensity], is the sum over the
columns, for every phase-invariant weight. -/
theorem torusSum_eq_frame {l : ℕ} [NeZero l] {M : ℝ} {ω v : Site l → ℝ}
    {U : Matrix (Site l) (Site l) ℂ} (h : simpleFrame M ω v U) (J : Set ℝ)
    {g : ℝ → (Site l → ℂ) → ℝ≥0∞} (hg : ∀ e ψ (c : ℂ), ‖c‖ = 1 → g e (c • ψ) = g e ψ) :
    torusSum M J g ω = ∑ j, if v j ∈ J then g (v j) (fun x => U x j) else 0 := by
  obtain ⟨hinj, hU, hH⟩ := h
  have hU' : U * U.conjTranspose = 1 := mul_eq_one_comm.1 hU
  have hH' : U.conjTranspose * hamiltonian M ω =
      Matrix.diagonal (fun j => (v j : ℂ)) * U.conjTranspose := by
    calc U.conjTranspose * hamiltonian M ω
        = U.conjTranspose * (hamiltonian M ω * U) * U.conjTranspose := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc, hU', Matrix.mul_one]
      _ = _ := by rw [hH, ← Matrix.mul_assoc, hU, Matrix.one_mul]
  -- coordinates of an eigenvector
  have key : ∀ e ψ, TorusState M ω e ψ → ∃ j, v j = e ∧ ∃ c : ℂ, ‖c‖ = 1 ∧
      ψ = c • fun x => U x j := by
    intro e ψ ⟨hψ, hn⟩
    set w := U.conjTranspose.mulVec ψ with hw
    have h1 : ∀ k, (v k : ℂ) * w k = e * w k := fun k => by
      have := congrFun (congrArg U.conjTranspose.mulVec hψ) k
      rw [Matrix.mulVec_mulVec, hH', ← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal,
        Matrix.mulVec_smul] at this
      simpa using this
    have h2 : U.mulVec w = ψ := by rw [hw, Matrix.mulVec_mulVec, hU', Matrix.one_mulVec]
    have h0 : ∃ j, w j ≠ 0 := by
      by_contra hc
      push Not at hc
      have : ψ = 0 := by rw [← h2, show w = 0 from funext hc, Matrix.mulVec_zero]
      simp [this] at hn
    obtain ⟨j, hj⟩ := h0
    have hvj : v j = e := by exact_mod_cast mul_right_cancel₀ hj (h1 j)
    have h3 : ∀ k, k ≠ j → w k = 0 := fun k hk => by
      by_contra hc
      exact hk (hinj (by rw [hvj]; exact_mod_cast mul_right_cancel₀ hc (h1 k)))
    have h4 : ψ = w j • fun x => U x j := by
      rw [← h2]
      funext x
      rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single j
        (fun k _ hk => by rw [h3 k hk, mul_zero]) (by simp)]
      simp [mul_comm]
    have h5 : ∑ x, ‖U x j‖ ^ 2 = 1 := by
      have := congrFun (congrFun hU j) j
      rw [Matrix.mul_apply, Matrix.one_apply_eq] at this
      have h6 : ((∑ x, ‖U x j‖ ^ 2 : ℝ) : ℂ) = 1 := by
        rw [← this]
        push_cast
        exact Finset.sum_congr rfl fun x _ => by
          rw [Matrix.conjTranspose_apply, ← Complex.conj_mul']; rfl
      exact_mod_cast h6
    refine ⟨j, hvj, w j, ?_, h4⟩
    rw [h4] at hn
    simp only [Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, ← Finset.mul_sum, h5, mul_one] at hn
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 hn
  have col : ∀ j, TorusState M ω (v j) fun x => U x j := fun j => by
    refine ⟨funext fun x => ?_, ?_⟩
    · have := congrFun (congrFun hH x) j
      rw [Matrix.mul_apply, Matrix.mul_diagonal] at this
      simpa [Matrix.mulVec, dotProduct, mul_comm] using this
    · have := congrFun (congrFun hU j) j
      rw [Matrix.mul_apply, Matrix.one_apply_eq] at this
      have h6 : ((∑ x, ‖U x j‖ ^ 2 : ℝ) : ℂ) = 1 := by
        rw [← this]
        push_cast
        exact Finset.sum_congr rfl fun x _ => by
          rw [Matrix.conjTranspose_apply, ← Complex.conj_mul']; rfl
      exact_mod_cast h6
  unfold torusSum
  rw [← hinj.tsum_eq, tsum_fintype]
  · refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs with hj
    · refine le_antisymm (iSup₂_le fun ψ hψ => ?_) (le_iSup₂_of_le _ ⟨hj, col j⟩ le_rfl)
      obtain ⟨k, hk, c, hc, rfl⟩ := key _ _ hψ.2
      rw [hinj hk, hg _ _ _ hc]
    · simp [hj]
  · intro e he
    by_contra hc
    refine he ?_
    simp only [ENNReal.iSup_eq_zero]
    exact fun ψ hψ => absurd (key _ _ hψ.2) fun ⟨j, hj, _⟩ => hc ⟨j, hj⟩

/-- The shift `c_λ` of (2.1) [eq:shift] tends to infinity as `λ` decreases to `0`. -/
theorem edgeShift_tendsto : Tendsto edgeShift (𝓝[>] 0) atTop := by
  have h1 : Tendsto (fun lam : ℝ => lam ^ 2) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · simpa using ((continuous_pow 2).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with x hx using pow_pos (Set.mem_Ioi.1 hx) 2
  exact (Real.tendsto_log_atTop.comp (tendsto_inv_nhdsGT_zero.comp h1)).const_mul_atTop
    (by positivity)

/-- The hypotheses of Theorem 1(i) [th:scales] hold together below every threshold, at the free edge
`u = c_λ` with `I = [u, u + 1]` cut at `c_λ + M d₀`. -/
theorem inner_nonempty {d₀ u₀ lam₀ : ℝ} (hd : 0 < d₀) (hl : 0 < lam₀) :
    ∃ lam u : ℝ, 0 < lam ∧ lam ≤ lam₀ ∧ u₀ ≤ u ∧ u ≤ edgeShift lam + invDisorder lam * d₀ ∧
      0 < volume (Set.Icc u (u + 1) ∩ Set.Iic (edgeShift lam + invDisorder lam * d₀)) := by
  have hev : ∀ᶠ lam in 𝓝[>] (0 : ℝ), u₀ ≤ edgeShift lam ∧ lam ≤ lam₀ ∧ 0 < lam :=
    (edgeShift_tendsto.eventually_ge_atTop u₀).and
      ((eventually_nhdsWithin_of_eventually_nhds (Iic_mem_nhds hl)).and self_mem_nhdsWithin)
  obtain ⟨lam, h1, h2, h3⟩ := hev.exists
  have hp : 0 < invDisorder lam * d₀ := mul_pos (inv_pos.2 (pow_pos h3 2)) hd
  refine ⟨lam, edgeShift lam, h3, h2, h1, by linarith, ?_⟩
  have : Set.Icc (edgeShift lam) (min (edgeShift lam + 1) (edgeShift lam + invDisorder lam * d₀)) ⊆
      Set.Icc (edgeShift lam) (edgeShift lam + 1) ∩
        Set.Iic (edgeShift lam + invDisorder lam * d₀) := fun v hv =>
    ⟨⟨hv.1, hv.2.trans (min_le_left _ _)⟩, hv.2.trans (min_le_right _ _)⟩
  refine lt_of_lt_of_le ?_ (measure_mono this)
  rw [Real.volume_Icc]
  exact ENNReal.ofReal_pos.2 (sub_pos.2 (lt_min (by linarith) (by linarith)))

/-- The concrete point `M = 100`, `E = 4` of (2.12) [eq:inward]: a one-sided window of positive
length, and the side threshold `e^K = 100` at `B = 1`. -/
example : 0 < volume (Set.Icc (4 - 1 / 100 : ℝ) 4) ∧
    Set.Icc (4 - 1 / 100 : ℝ) 4 ⊆ Set.Icc (4 - 1 / 100) (4 + 1 / 100) ∩
      {v | 0 ≤ 4 - |v| ∧ 4 - |v| ≤ 1 / 10} ∧ Real.exp (1 * edgeScale 100 4) = 100 := by
  refine ⟨by rw [Real.volume_Icc]; norm_num, fun v hv => ⟨⟨hv.1, hv.2.trans (by norm_num)⟩, ?_⟩, ?_⟩
  · have : |v| = v := abs_of_nonneg (by linarith [hv.1])
    rw [Set.mem_ofPred_eq, this]
    exact ⟨by linarith [hv.2], by linarith [hv.1]⟩
  · have h4 : |(4 : ℝ)| = 4 := abs_of_pos (by norm_num)
    rw [one_mul, edgeScale, h4, sub_self, mul_zero, zero_add, Real.exp_log (by norm_num)]

/-- The mesh budget (11.3) [eq:meshbudget] at a point with `d > 0`: `M = e^8`, `d = 8/M`. -/
example (cs J : ℝ) (h : 1 ≤ 2 * J * cs) :
    let M := Real.exp 8
    let d := 8 / M
    0 < d ∧ Real.log M ≤ 2 * J * (cs * (M * d + Real.log M / (4 * Real.pi))) := by
  have h1 : Real.exp 8 * (8 / Real.exp 8) = 8 := by field_simp
  have h2 : 0 ≤ 8 / (4 * Real.pi) := by positivity
  refine ⟨by positivity, ?_⟩
  simp only [Real.log_exp, h1]
  nlinarith

end AndersonEdge

end
