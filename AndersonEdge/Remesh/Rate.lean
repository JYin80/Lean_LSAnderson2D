module

public import AndersonEdge.Join.Premise
public import AndersonEdge.Remesh.Mean
public import AndersonEdge.Volume.Limit

/-!
# The kernels at two meshes

(69.6) [disp:limit:6] for the derivatives of every order in the energy, on tori of any side at least
`R`, at any signs of the edge, and with the plane on one side.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal

noncomputable section

namespace AndersonEdge

/-- The family `κ` is the kernel at `s = ∞` of the mesh `h` on an open set `I` of energies, end of
§69.4 [ss:limit:4]: finite measures, smooth in `v` on every test, and the limit of the kernels of
the tori, with all derivatives and at both edges. -/
structure IsPlaneKernel (h : ℝ) (I : Set ℝ) (κ : ℝ → Measure Curve) : Prop where
  /-- The measures are finite. -/
  finite : ∀ v ∈ I, IsFiniteMeasure (κ v)
  /-- The integrals of the tests are smooth. -/
  smooth : ∀ G : Curve → ℝ, IsBLTest G →
    ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun v => ∫ F, G F ∂κ v) I
  /-- The kernels of the tori converge with all derivatives. -/
  limit : ∀ (m : ℕ) (sg : ℝ), IsEdgeSign sg → ∀ G : Curve → ℝ, IsBLTest G → ∀ v ∈ I,
    Tendsto (fun l : ℕ => iteratedDeriv m (curveMean sg h (l + 1) G) v) atTop
      (𝓝 (iteratedDeriv m (fun u => ∫ F, G F ∂κ u) v))

/-! ### Numbers -/

/-- The number `e³` is at least `20`. -/
private theorem rate_exp : (20 : ℝ) ≤ Real.exp 3 := by
  have h := Real.exp_one_gt_d9
  have e : Real.exp 3 = Real.exp 1 ^ 3 := by
    rw [← Real.exp_natCast_mul]
    norm_num
  rw [e]
  calc (20 : ℝ) ≤ 2.7182818283 ^ 3 := by norm_num
    _ ≤ _ := by gcongr

/-- The comparison size is at least `20`, and `1 + |v|` is at most half of it. -/
private theorem rate_numbers {R v : ℝ} (h : Real.exp (3 * (1 + |v|)) ≤ R) :
    20 ≤ R ∧ |v| + 1 ≤ R / 2 := by
  have h0 := abs_nonneg v
  have h1 : Real.exp 3 ≤ Real.exp (3 * (1 + |v|)) := Real.exp_le_exp.2 (by linarith)
  have h2 := Real.add_one_le_exp (3 * (1 + |v|))
  exact ⟨rate_exp.trans (h1.trans h), by linarith⟩

/-- A period whose scaled side is within two spacings of `R` is in the range of the bounds for the
derivatives. -/
private theorem rate_gapRange {R h : ℝ} {n : ℕ} (hR : 20 ≤ R) (hh : 0 < h) (hh1 : h ≤ 1)
    (hs : |n * h - R| ≤ 2 * h) : GapRange h R R n := by
  have h1 := abs_le.1 hs
  exact ⟨hh, hh1, hR, le_rfl, by linarith, by linarith⟩

/-- An even period with scaled side between `R` and `R + 2h`. -/
private theorem rate_period {R h : ℝ} (hR : 20 ≤ R) (hh : 0 < h) (hh1 : h ≤ 1) :
    ∃ n : ℕ, 0 < n ∧ R ≤ n * h ∧ |n * h - R| ≤ 2 * h := by
  obtain ⟨n, hn, -, h1⟩ := exists_even_period (R := R + h) hh (by linarith)
  have h2 := abs_le.1 h1
  exact ⟨n, hn, by linarith, abs_le.2 ⟨by linarith, by linarith⟩⟩

/-- A mesh at most `R^{-A}` is at most `h₀` and in the logarithmic strip of §69.2 [ss:limit:2],
when `A` is large and `R ≥ e^{3(1+|v|)}`. -/
private theorem rate_small {C₀ h₀ A R v h : ℝ} (hC : 0 < C₀) (hh₀ : 0 < h₀) (hA1 : 2 * C₀ ≤ A)
    (hA2 : -Real.log h₀ ≤ A) (hR : Real.exp (3 * (1 + |v|)) ≤ R) (hh : 0 < h)
    (hhA : h ≤ R ^ (-A)) : h ≤ h₀ ∧ |v| + 3 < C₀⁻¹ * Real.log (1 / h) := by
  have hv := abs_nonneg v
  have hA : 0 < A := by linarith
  have hR0 : 0 < R := (Real.exp_pos _).trans_le hR
  have hl : 3 * (1 + |v|) ≤ Real.log R := (Real.le_log_iff_exp_le hR0).2 hR
  have h1 : Real.log h ≤ -A * Real.log R := by
    have := Real.log_le_log hh hhA
    rwa [Real.log_rpow hR0] at this
  have h2 : A * (3 * (1 + |v|)) ≤ A * Real.log R := by gcongr
  constructor
  · refine (Real.log_le_log_iff hh hh₀).1 ?_
    nlinarith
  · rw [one_div, Real.log_inv, inv_mul_eq_div, lt_div_iff₀ hC]
    have h3 : 2 * C₀ * (3 * (1 + |v|)) ≤ A * (3 * (1 + |v|)) := by gcongr
    nlinarith [mul_nonneg hC.le hv]

/-- All periods `k + 1` with `k` large have scaled side at least `R`. -/
private theorem rate_sides {h : ℝ} (hh : 0 < h) (R : ℝ) :
    ∀ᶠ k : ℕ in atTop, R ≤ ((k + 1 : ℕ) : ℝ) * h := by
  obtain ⟨N, hN⟩ := exists_nat_ge (R / h)
  rw [div_le_iff₀ hh] at hN
  filter_upwards [eventually_ge_atTop N] with k hk
  refine hN.trans ?_
  gcongr
  exact hk.trans (Nat.le_succ k)

/-! ### Normalized tests of the energy -/

/-- A normalized energy test is an energy test with `Λ = 1`. -/
private theorem rate_test {v : ℝ} {z : ℝ → ℝ} (hz : IsEnergyTest v z) : IsScaledTest v 1 z := by
  refine ⟨hz.test.bound, fun u w => ?_, hz.supp⟩
  have h := hz.test.lip.dist_le_mul u w
  rwa [NNReal.coe_one, Real.dist_eq, Real.dist_eq] at h

/-- A normalized energy test times a continuous function is integrable. -/
private theorem rate_integrable {v : ℝ} {z : ℝ → ℝ} (hz : IsEnergyTest v z) {f : ℝ → ℝ}
    (hf : Continuous f) : Integrable fun u => z u * f u := by
  have hs : HasCompactSupport z := HasCompactSupport.intro
    (isCompact_Icc (a := v - 1) (b := v + 1)) fun u hu => hz.supp u (not_le.1 fun h0 => hu
      ⟨by linarith [(abs_le.1 h0).1], by linarith [(abs_le.1 h0).2]⟩)
  exact (hz.test.lip.continuous.mul hf).integrable_of_hasCompactSupport hs.mul_right

/-! ### The kernels at two meshes -/

/-- (69.6) [disp:limit:6] at the two periods near `R`, for every order of the derivative:
"by exactly the preceding smoothing argument, also for fixed derivatives", §69.5 [ss:limit:5]. -/
theorem remesh_even (m : ℕ) (D : ℝ) : ∃ A C : ℝ, 0 < A ∧ 0 < C ∧ ∀ (R v h h' : ℝ) (n n' : ℕ)
    [NeZero n] [NeZero n'], MeshRange R v h h' n n' → h ≤ R ^ (-A) → h' ≤ R ^ (-A) →
      ∀ G : Curve → ℝ, IsBLTest G →
        |iteratedDeriv m (curveMean 1 h n G) v - iteratedDeriv m (curveMean 1 h' n' G) v| ≤
          C * R ^ (-D) := by
  set D₁ := max D 0 with hD
  have hD0 : 0 ≤ D₁ := le_max_right _ _
  set d : ℝ := D₁ + m + 3 with hd
  have hd0 : 0 ≤ d := by positivity
  obtain ⟨A, C, hA, hC, hI⟩ := remesh_integrated (D₁ + d * (m + 2))
  obtain ⟨Cs, hCs, hsm⟩ := smooth_compare m
  obtain ⟨Cd, hCd, hdv⟩ := curveMean_deriv (m + 1)
  refine ⟨A, Cs * (C + Cd), hA, by positivity, ?_⟩
  intro R v h h' n n' _ _ hR hhA hhA' G hG
  obtain ⟨r20, rv⟩ := rate_numbers hR.R_ge
  have hR0 : 0 < R := by linarith
  have hR1 : 1 ≤ R := by linarith
  obtain ⟨c1, b1⟩ := hdv h R n (rate_gapRange r20 hR.h_pos hR.h_le hR.side) 1 (Or.inl rfl) G hG
  obtain ⟨c2, b2⟩ := hdv h' R n' (rate_gapRange r20 hR.h_pos' hR.h_le' hR.side') 1 (Or.inl rfl) G hG
  have q1 : Continuous (curveMean 1 h n G) := c1.continuous
  have q2 : Continuous (curveMean 1 h' n' G) := c2.continuous
  have hu : ∀ u, |u - v| ≤ 1 → |u| ≤ R / 2 := fun u hu => by
    have := abs_sub_abs_le_abs_sub u v
    linarith
  have hw0 : 0 < R ^ (-d) := Real.rpow_pos_of_pos hR0 _
  have h1 := hsm (curveMean 1 h n G) (curveMean 1 h' n' G) v (R ^ (-d))
    (C * R ^ (-(D₁ + d * (m + 2)))) (Cd * R ^ (m + 1 + 2))
    (c1.of_le (by exact_mod_cast le_top)) (c2.of_le (by exact_mod_cast le_top)) hw0
    (Real.rpow_le_one_of_one_le_of_nonpos hR1 (by linarith))
    (fun z hz => by
      have h2 := hI R v h h' n n' hR hhA hhA' 1 z (rate_test hz) G hG
      rw [← integral_sub (rate_integrable hz q1) (rate_integrable hz q2), mul_one] at h2
      simpa only [mul_sub] using h2)
    (fun u h => ⟨b1 u (hu u h), b2 u (hu u h)⟩)
  refine h1.trans ?_
  have e1 : (R ^ (-d)) ^ (-(m + 2 : ℝ)) * (C * R ^ (-(D₁ + d * (m + 2)))) = C * R ^ (-D₁) := by
    rw [mul_left_comm, ← Real.rpow_mul hR0.le, ← Real.rpow_add hR0]
    ring_nf
  have e2 : R ^ (-d) * (Cd * R ^ (m + 1 + 2)) = Cd * R ^ (-D₁) := by
    rw [mul_left_comm, ← Real.rpow_natCast, ← Real.rpow_add hR0, hd]
    push_cast
    ring_nf
  rw [e1, e2, ← add_mul, ← mul_assoc]
  have h3 : R ^ (-D₁) ≤ R ^ (-D) :=
    Real.rpow_le_rpow_of_exponent_le hR1 (by linarith [le_max_left D 0])
  gcongr

/-- **(69.6) [disp:limit:6]** on tori, for every order `m` of the derivative in `v`, any two sides
at least `R` and any two signs of the edge. The constant `C₂` is chosen before `m` and `D`, and the
power `A` of the meshes after them. The condition of §69.2 [ss:limit:2] on `v` follows from the
other hypotheses. The premises are the periodic tests of §65.5 [ss:last-scale:5] and
§66.3 [ss:growing:3]. -/
theorem mesh_rate (hL : LastTest) (hP : GrowTest) : ∃ C₂ : ℝ, 3 ≤ C₂ ∧ ∀ (m : ℕ) (D : ℝ),
    ∃ A C : ℝ, 0 < A ∧ 0 < C ∧ ∀ R v h h' : ℝ, Real.exp (C₂ * (1 + |v|)) ≤ R → 0 < h →
      h ≤ R ^ (-A) → 0 < h' → h' ≤ R ^ (-A) → ∀ sg sg', IsEdgeSign sg → IsEdgeSign sg' →
      ∀ (l l' : ℕ) [NeZero l] [NeZero l'], R ≤ l * h → R ≤ l' * h' → ∀ G : Curve → ℝ, IsBLTest G →
        |iteratedDeriv m (curveMean sg h l G) v - iteratedDeriv m (curveMean sg' h' l' G) v| ≤
          C * R ^ (-D) := by
  obtain ⟨C₀, h₀, C₂, hC₀', hh₀, -, hC₂, H⟩ := volume_chain hL hP
  have hC₀ : 0 < C₀ := lt_of_lt_of_le (by positivity) hC₀'
  refine ⟨C₂, hC₂, fun m D => ?_⟩
  obtain ⟨Cv, hCv, hv⟩ := H m D
  obtain ⟨A₁, C₁, hA₁, hC₁, he⟩ := remesh_even m D
  set A := max A₁ (max (2 * C₀) (-Real.log h₀)) with hA
  refine ⟨A, 2 * Cv + C₁, lt_max_of_lt_left hA₁, by positivity, ?_⟩
  intro R v h h' hR hh hhA hh' hhA' sg sg' hsg hsg' l l' _ _ hl hl' G hG
  have hR3 : Real.exp (3 * (1 + |v|)) ≤ R := (Real.exp_le_exp.2 (by gcongr)).trans hR
  have r20 := (rate_numbers hR3).1
  have hR1 : 1 ≤ R := by linarith
  have hA0 : A₁ ≤ A := le_max_left _ _
  have hA1 : 2 * C₀ ≤ A := (le_max_left _ _).trans (le_max_right _ _)
  have hA2 : -Real.log h₀ ≤ A := (le_max_right _ _).trans (le_max_right _ _)
  have hA3 : R ^ (-A) ≤ R ^ (-A₁) := Real.rpow_le_rpow_of_exponent_le hR1 (by linarith)
  have hle1 : R ^ (-A) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hR1 (by linarith)
  obtain ⟨k1, k2⟩ := rate_small hC₀ hh₀ hA1 hA2 hR3 hh hhA
  obtain ⟨k1', k2'⟩ := rate_small hC₀ hh₀ hA1 hA2 hR3 hh' hhA'
  -- the two even periods
  obtain ⟨n, hn, n1, n2⟩ := rate_period r20 hh (hhA.trans hle1)
  obtain ⟨n', hn', n1', n2'⟩ := rate_period r20 hh' (hhA'.trans hle1)
  have : NeZero n := ⟨hn.ne'⟩
  have : NeZero n' := ⟨hn'.ne'⟩
  -- the three links of the chain
  have s1 : |iteratedDeriv m (curveMean sg h l G) v - iteratedDeriv m (curveMean 1 h n G) v| ≤
      Cv * R ^ (-D) := hv h R v hh k1 ⟨k2.le, hR⟩ l n hl n1 sg 1 hsg (Or.inl rfl) G hG
  have s2 := he R v h h' n n' ⟨hR3, hh, hhA.trans hle1, hh', hhA'.trans hle1, n2, n2'⟩
    (hhA.trans hA3) (hhA'.trans hA3) G hG
  have s3 : |iteratedDeriv m (curveMean 1 h' n' G) v -
      iteratedDeriv m (curveMean sg' h' l' G) v| ≤ Cv * R ^ (-D) :=
    hv h' R v hh' k1' ⟨k2'.le, hR⟩ n' l' n1' hl' 1 sg' (Or.inl rfl) hsg' G hG
  have s1' := abs_le.1 s1
  have s2' := abs_le.1 s2
  have s3' := abs_le.1 s3
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- (69.6) [disp:limit:6] "includes infinite sides": the second side is the plane at mesh `h'`. -/
theorem mesh_rate_plane (hL : LastTest) (hP : GrowTest) : ∃ C₂ : ℝ, 3 ≤ C₂ ∧ ∀ (m : ℕ) (D : ℝ),
    ∃ A C : ℝ, 0 < A ∧ 0 < C ∧ ∀ R v h h' : ℝ, Real.exp (C₂ * (1 + |v|)) ≤ R → 0 < h →
      h ≤ R ^ (-A) → 0 < h' → h' ≤ R ^ (-A) → ∀ sg, IsEdgeSign sg → ∀ (l : ℕ) [NeZero l],
      R ≤ l * h → ∀ (I : Set ℝ) (κ : ℝ → Measure Curve), IsPlaneKernel h' I κ → v ∈ I →
        ∀ G : Curve → ℝ, IsBLTest G → |iteratedDeriv m (curveMean sg h l G) v -
          iteratedDeriv m (fun u => ∫ F, G F ∂κ u) v| ≤ C * R ^ (-D) := by
  obtain ⟨C₂, hC₂, H⟩ := mesh_rate hL hP
  refine ⟨C₂, hC₂, fun m D => ?_⟩
  obtain ⟨A, C, hA, hC, H⟩ := H m D
  refine ⟨A, C, hA, hC, ?_⟩
  intro R v h h' hR hh hhA hh' hhA' sg hsg l _ hl I κ hκ hv G hG
  have h1 := hκ.limit m 1 (Or.inl rfl) G hG v hv
  refine le_of_tendsto (h1.const_sub _).abs ?_
  filter_upwards [rate_sides hh' R] with k hk
  exact H R v h h' hR hh hhA hh' hhA' sg 1 hsg (Or.inl rfl) l (k + 1) hl hk G hG

/-- The kernel `μ_{h,∞}` of §69.4 [ss:limit:4] is the kernel at `s = ∞` on the logarithmic strip of
§69.2 [ss:limit:2]. -/
theorem planeKernel_limit (hL : LastTest) (hP : GrowTest) : ∃ C₀ h₀ : ℝ, 0 < C₀ ∧ 0 < h₀ ∧
    ∀ h : ℝ, 0 < h → h ≤ h₀ →
      IsPlaneKernel h {v | |v| + 3 < C₀⁻¹ * Real.log (1 / h)} (limitKernel h) := by
  obtain ⟨C₀, h₀, C₂, hC₀, hh₀, -, -, H1, H2⟩ := limitKernel_spec hL hP
  refine ⟨C₀, h₀, lt_of_lt_of_le (by positivity) hC₀, hh₀, fun h hh hh' => ⟨?_, ?_, ?_⟩⟩
  · exact fun v hv => (H1 h v hh hh' (le_of_lt hv)).1
  · intro G hG v hv
    exact (((H1 h v hh hh' (le_of_lt hv)).2 G hG v ⟨by linarith, by linarith⟩).contDiffAt
      (Ioo_mem_nhds (by linarith) (by linarith))).contDiffWithinAt
  · intro m sg hsg G hG v hv
    obtain ⟨C, hC, H2⟩ := H2 m 1
    rw [Metric.tendsto_nhds]
    intro ε hε
    have t : Tendsto (fun R : ℝ => C * R ^ (-(1 : ℝ))) atTop (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_rpow_neg_atTop one_pos).const_mul C
    obtain ⟨R, hR1, hR2⟩ := ((t.eventually_lt_const hε).and
      (eventually_ge_atTop (Real.exp (C₂ * (1 + |v|))))).exists
    filter_upwards [rate_sides hh R] with k hk
    rw [Real.dist_eq]
    exact (H2 h R v hh hh' ⟨le_of_lt hv, hR2⟩ (k + 1) hk sg hsg G hG).trans_lt hR1

end AndersonEdge
