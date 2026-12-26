module

public import AndersonEdge.Final.Point

/-!
# The blocks of the inverse at the comparison mesh

§65.4 [ss:last-scale:4]: the measured entries and the point bound give the blocks of `D⁻¹` on the
torus of `N q` sites at every scaled distance from `N/20` on.
-/

@[expose] public section

open MeasureTheory

noncomputable section

namespace AndersonEdge

open Anderson2D.Transmission Anderson2D.Sampling

/-- The block bound of §65.4 [ss:last-scale:4] at the mesh `a` on the torus of `N` units with `q`
sites per unit: blocks of at most `9 q²` sites at distance at least `N/20` units have moment
`N^{-200}` of order `1/16`. -/
def ProxyBlock (a u : ℝ) (N q : ℕ) [NeZero (N * q)] : Prop :=
  ∀ X Y : Finset (Site (N * q)), (X.card : ℝ) ≤ 9 * (q : ℝ) ^ 2 → (Y.card : ℝ) ≤ 9 * (q : ℝ) ^ 2 →
    (∀ x ∈ X, ∀ y ∈ Y, (N : ℝ) / 20 ≤ (torusDist x y : ℝ) / q) →
    ∫⁻ V, ENNReal.ofReal (hsOn (meshK a u V)⁻¹ X Y ^ (1 / 16 : ℝ)) ∂noiseLaw (N * q) ≤
      ENNReal.ofReal ((N : ℝ) ^ (-200 : ℝ))

open Filter
open scoped ENNReal

/-! ### The measured entry -/

private theorem blk_hs_nonneg {n k : Type*} (G : Matrix n k ℂ) (X : Finset n) (Y : Finset k) :
    0 ≤ hsOn G X Y := Real.sqrt_nonneg _

private theorem blk_probe_nonneg {L : ℕ} {γ : ℝ} (hγ : 0 ≤ γ) (F : Finset (Site L))
    (z : Site L) : 0 ≤ probeStr γ F z := by
  unfold probeStr; split_ifs; exacts [hγ, le_rfl]

/-- The measured entry has modulus at most one, whether or not the matrix is invertible. -/
private theorem blk_measured_le {L : ℕ} [NeZero L] {H : Matrix (Site L) (Site L) ℝ}
    (hH : H.transpose = H) {b : Site L → ℝ} (hb : ∀ z, 0 ≤ b z) (E : ℝ) (x y : Site L) :
    ‖scatMatrix H b E 0 x y‖ ≤ 1 := by
  by_cases hu : IsUnit (scatArg H b E 0).det
  · exact entry_norm_bound_of_unitary (scatMatrix_mem_unitaryGroup hH hb E hu) x y
  · rw [scatMatrix, scatResolvent_eq, Matrix.nonsing_inv_apply_not_isUnit _ hu]
    simp only [Matrix.mul_zero, Matrix.zero_mul, smul_zero, add_zero, Matrix.one_apply]
    split_ifs <;> simp

private theorem blk_measurable {L : ℕ} [NeZero L] (M : ℝ) (b : Site L → ℝ) (E : ℝ) (x y : Site L) :
    Measurable fun g : Site L → ℝ =>
      ‖scatMatrix (torusHam L fun x => g x / Real.sqrt M) b E 0 x y‖ ^ (1 / 2 : ℝ) := by
  have h1 : ∀ s t, Measurable fun g : Site L → ℝ =>
      scatArg (torusHam L fun x => g x / Real.sqrt M) b E 0 s t := by
    intro s t
    by_cases h : s = t
    · subst h
      simp only [scatArg, torusHam, Matrix.sub_apply, Matrix.map_apply, Matrix.add_apply,
        Matrix.diagonal_apply_eq]
      fun_prop
    · simp only [scatArg, torusHam, Matrix.sub_apply, Matrix.map_apply, Matrix.add_apply,
        Matrix.diagonal_apply_ne _ h]
      fun_prop
  have h2 := matrix_inv_measurable h1
  have h3 := h2 x y
  have h4 : Measurable fun g : Site L → ℝ =>
      scatMatrix (torusHam L fun x => g x / Real.sqrt M) b E 0 x y := by
    simp only [scatMatrix, scatResolvent_eq, Matrix.add_apply, Matrix.smul_apply,
      Matrix.mul_diagonal, Matrix.diagonal_mul, smul_eq_mul]
    exact (((h3.const_mul _).mul_const _).const_mul _).const_add _
  exact h4.norm.pow_const _

/-! ### The exponent rows -/

/-- The three powers of §65.4 [ss:last-scale:4] with `b = 1000` and `B₀ = 10⁶`: the mean of the
square, its power `1/32` and the part off the event. -/
private theorem blk_sizes {N Cout Ci u : ℝ} (hN : 10 ≤ N) (h1 : 3888 * |Cout| ≤ N) (h2 : Ci ≤ N)
    (h0 : 0 < Ci) (hu : 1 + |u| ≤ N ^ (2 : ℕ)) :
    1296 * (((N ^ (4 * 1000 : ℝ)) ^ (3 / 2 : ℝ) * ((1 + 2 * N ^ (-2 : ℝ) * N ^ (4 * 1000 : ℝ)) ^ 2 /
      (2 * N ^ (-2 : ℝ))) ^ (1 / 2 : ℝ)) * (|Cout| * N ^ (-(10 ^ 6 + 1) : ℝ))) ≤
        N ^ (-989999 : ℝ) ∧
    N ^ (-989999 / 32 : ℝ) ≤ N ^ (-200 : ℝ) / 2 ∧
    (Ci * N ^ (4 : ℕ) * (1 + |u|) ^ (1 / 2 : ℝ)) ^ (1 / 8 : ℝ) * (N ^ (-1000 : ℝ)) ^ (7 / 8 : ℝ) ≤
        N ^ (-200 : ℝ) / 2 := by
  have hN0 : 0 < N := by linarith
  have hN1 : 1 ≤ N := by linarith
  have hhalf : N ^ (-201 : ℝ) ≤ N ^ (-200 : ℝ) / 2 := by
    rw [show (-201 : ℝ) = -200 + -1 by norm_num, Real.rpow_add hN0, div_eq_mul_inv]
    gcongr
    rw [Real.rpow_neg_one]
    gcongr
    linarith
  refine ⟨?_, ?_, ?_⟩
  · have hp : 0 < N ^ (4 * 1000 : ℝ) := by positivity
    have e1 : (N ^ (4 * 1000 : ℝ)) ^ (3 / 2 : ℝ) = N ^ (6000 : ℝ) := by
      rw [← Real.rpow_mul hN0.le]; norm_num
    have e2 : ((1 + 2 * N ^ (-2 : ℝ) * N ^ (4 * 1000 : ℝ)) ^ 2 / (2 * N ^ (-2 : ℝ))) ^ (1 / 2 : ℝ) ≤
        3 * N ^ (4001 : ℝ) := by
      have h3 : 1 + 2 * N ^ (-2 : ℝ) * N ^ (4 * 1000 : ℝ) ≤ 3 * N ^ (4000 : ℝ) := by
        have h4 : N ^ (-2 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hN1 (by norm_num)
        have h5 : 1 ≤ N ^ (4000 : ℝ) := Real.one_le_rpow hN1 (by norm_num)
        rw [show (4 * 1000 : ℝ) = 4000 by norm_num]
        nlinarith
      have h6 : (1 + 2 * N ^ (-2 : ℝ) * N ^ (4 * 1000 : ℝ)) ^ 2 / (2 * N ^ (-2 : ℝ)) ≤
          (3 * N ^ (4001 : ℝ)) ^ 2 := by
        rw [div_le_iff₀ (by positivity)]
        have h7 : (3 * N ^ (4001 : ℝ)) ^ 2 * (2 * N ^ (-2 : ℝ)) = 2 * (3 * N ^ (4000 : ℝ)) ^ 2 := by
          have h8 : N ^ (4001 : ℝ) = N ^ (4000 : ℝ) * N := by
            rw [show (4001 : ℝ) = 4000 + 1 by norm_num, Real.rpow_add hN0, Real.rpow_one]
          have h9 : N ^ (-2 : ℝ) = (N ^ 2)⁻¹ := by
            rw [Real.rpow_neg hN0.le]; norm_num
          rw [h8, h9]; field_simp
        rw [h7]
        have : (1 + 2 * N ^ (-2 : ℝ) * N ^ (4 * 1000 : ℝ)) ^ 2 ≤ (3 * N ^ (4000 : ℝ)) ^ 2 := by
          gcongr
        nlinarith [sq_nonneg (3 * N ^ (4000 : ℝ))]
      calc _ ≤ ((3 * N ^ (4001 : ℝ)) ^ 2) ^ (1 / 2 : ℝ) := by gcongr
        _ = _ := by rw [← Real.sqrt_eq_rpow, Real.sqrt_sq (by positivity)]
    rw [e1]
    calc _ ≤ 1296 * ((N ^ (6000 : ℝ) * (3 * N ^ (4001 : ℝ))) *
          (|Cout| * N ^ (-(10 ^ 6 + 1) : ℝ))) := by gcongr
      _ = 3888 * |Cout| * (N ^ (6000 : ℝ) * N ^ (4001 : ℝ) * N ^ (-(10 ^ 6 + 1) : ℝ)) := by ring
      _ ≤ N * (N ^ (6000 : ℝ) * N ^ (4001 : ℝ) * N ^ (-(10 ^ 6 + 1) : ℝ)) := by gcongr
      _ = N ^ (1 : ℝ) * (N ^ (6000 : ℝ) * N ^ (4001 : ℝ) * N ^ (-(10 ^ 6 + 1) : ℝ)) := by
          rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add hN0, ← Real.rpow_add hN0, ← Real.rpow_add hN0]; norm_num
  · exact (Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)).trans hhalf
  · have h3 : Ci * N ^ (4 : ℕ) * (1 + |u|) ^ (1 / 2 : ℝ) ≤ N ^ (6 : ℝ) := by
      have h4 : (1 + |u|) ^ (1 / 2 : ℝ) ≤ N := by
        calc _ ≤ (N ^ (2 : ℕ)) ^ (1 / 2 : ℝ) := by gcongr
          _ = N := by rw [← Real.sqrt_eq_rpow, Real.sqrt_sq hN0.le]
      calc _ ≤ N * N ^ (4 : ℕ) * N := by gcongr
        _ = N ^ (6 : ℕ) := by ring
        _ = _ := by rw [← Real.rpow_natCast]; norm_num
    calc _ ≤ (N ^ (6 : ℝ)) ^ (1 / 8 : ℝ) * (N ^ (-1000 : ℝ)) ^ (7 / 8 : ℝ) := by gcongr
      _ = N ^ (6 / 8 - 875 : ℝ) := by
          rw [← Real.rpow_mul hN0.le, ← Real.rpow_mul hN0.le, ← Real.rpow_add hN0]; norm_num
      _ ≤ N ^ (-201 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
      _ ≤ _ := hhalf

/-- The weight `a⁴` cancels the number of pairs of two blocks of at most `9 q²` sites. -/
private theorem blk_count {a q K w x y : ℝ} (hK : 0 ≤ K) (hw : 0 ≤ w) (hqa : 0 ≤ q * a)
    (h : q * a ≤ 2) (hy : 0 ≤ y) (hX : x ≤ 9 * q ^ 2) (hY : y ≤ 9 * q ^ 2) :
    a ^ 4 * K * (x * (y * w)) ≤ 1296 * (K * w) := by
  have h1 : a ^ 4 * K * (x * (y * w)) ≤ a ^ 4 * K * (9 * q ^ 2 * (9 * q ^ 2 * w)) := by gcongr
  have h2 : a ^ 4 * K * (9 * q ^ 2 * (9 * q ^ 2 * w)) = 81 * (q * a) ^ 4 * (K * w) := by ring
  have h3 : (q * a) ^ 4 ≤ 2 ^ 4 := by gcongr
  rw [h2] at h1
  exact h1.trans (mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hK hw))

/-! ### The blocks -/

/-- The blocks of `D⁻¹`, §65.4 [ss:last-scale:4], from the bound of the measured entries with
`B₀ = 10⁶` and the point bound at `b = 1000`. -/
theorem proxy_block (Cout A C : ℝ) (hA : 1 ≤ A) (hC : 1 ≤ C) :
    ∃ κ₀ : ℝ, ∀ κ a u : ℝ, κ₀ ≤ κ → 0 < a → a ≤ 1 → Real.log (1 / a) ≤ A * κ → |u| ≤ A * κ →
      ∀ (q : ℕ) [NeZero q], q = ⌈1 / a⌉₊ →
      let m := lastTiles C κ
      let N : ℝ := (100 * m : ℕ)
      (∀ i j : Site (100 * m * q), N / 20 ≤ unitDist i j →
        ∫ g, ‖scatMatrix (torusHam (100 * m * q) fun x => g x / Real.sqrt (a ^ 2)⁻¹)
          (probeStr (N ^ (-2 : ℝ)) {i, j}) (meshEnergy a u) 0 i j‖ ^ (1 / 2 : ℝ)
          ∂noiseLaw (100 * m * q) ≤ Cout * N ^ (-(10 ^ 6 + 1) : ℝ)) →
      ProxyBlock a u (100 * m) q := by
  obtain ⟨κ₁, hpoint_bound⟩ := point_bound 1000 A C (by norm_num) hA hC
  obtain ⟨Ci, hCi, hmoment⟩ := gauss_inverse_moment (A := 16) le_rfl
  refine ⟨max κ₁ (max (max A 10) (max (3888 * |Cout|) Ci)), ?_⟩
  intro κ a u hκ ha ha1 hlog hu q _ hq m N hmain X Y hX hY hdist
  simp only [max_le_iff] at hκ
  obtain ⟨hκ1, ⟨hκ2, hκ3⟩, hκ4, hκ5⟩ := hκ
  have hNe : κ + 1 ≤ N := by
    have h1 := Real.add_one_le_exp (C * κ)
    have h2 : Real.exp (C * κ) ≤ N := (lastTiles_size C κ).1
    nlinarith
  have hN0 : 0 < N := by linarith
  have hu' : 1 + |u| ≤ N ^ (2 : ℕ) := by nlinarith
  obtain ⟨s1, s2, s3⟩ := blk_sizes (N := N) (Cout := Cout) (Ci := Ci) (u := u) (by linarith)
    (by linarith) (by linarith) hCi hu'
  have hq0 : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_neZero q
  have hq1 : 1 / a ≤ q := hq ▸ Nat.le_ceil _
  have hq2 : (q : ℝ) < 1 / a + 1 := hq ▸ Nat.ceil_lt_add_one (by positivity)
  have hqa1 : 1 ≤ (q : ℝ) * a := by rwa [div_le_iff₀ ha] at hq1
  have hqa2 : (q : ℝ) * a ≤ 2 := by
    calc _ ≤ (1 / a + 1) * a := by gcongr
      _ = 1 + a := by field_simp
      _ ≤ 2 := by linarith
  set μ := noiseLaw (100 * m * q) with hμ
  have hprob : IsProbabilityMeasure μ := by rw [hμ]; unfold noiseLaw; infer_instance
  have hside : ((100 * m * q : ℕ) : ℝ) * a = N * (q * a) := by
    rw [Nat.cast_mul, mul_assoc]
  have hmesh : IsMesh 16 N a (100 * m * q) :=
    ⟨by linarith, ha, ha1, by rw [hside]; nlinarith, by rw [hside]; nlinarith⟩
  have hinv := hmoment N a (100 * m * q) hmesh u
  have hpt := hpoint_bound κ a u hκ1 ha ha1 hlog hu q hq
  set γ := N ^ (-2 : ℝ) with hγ
  have hγ0 : 0 < γ := by positivity
  set B := N ^ (4 * 1000 : ℝ) with hB
  set Kb := B ^ (3 / 2 : ℝ) * ((1 + 2 * γ * B) ^ 2 / (2 * γ)) ^ (1 / 2 : ℝ) with hKb
  have hKb0 : 0 ≤ Kb := by positivity
  set F : (Site (100 * m * q) → ℝ) → ℝ := fun V => hsOn (meshK a u V)⁻¹ X Y with hF
  have hF0 : ∀ V, 0 ≤ F V := fun V => blk_hs_nonneg _ _ _
  set Sx : Site (100 * m * q) → Site (100 * m * q) → (Site (100 * m * q) → ℝ) → ℝ := fun x y V =>
    ‖scatMatrix (torusHam (100 * m * q) fun z => V z / Real.sqrt (a ^ 2)⁻¹)
      (probeStr γ {x, y}) (meshEnergy a u) 0 x y‖ ^ (1 / 2 : ℝ) with hSx
  have hSm : ∀ x y, Measurable (Sx x y) := fun x y => blk_measurable _ _ _ x y
  have hS0 : ∀ x y V, 0 ≤ Sx x y V := fun x y V => by positivity
  set Z : (Site (100 * m * q) → ℝ) → ℝ := fun V =>
    a ^ 4 * ∑ x ∈ X, ∑ y ∈ Y, Kb * Sx x y V with hZ
  have hZm : Measurable Z := (Finset.measurable_sum _ fun x _ => Finset.measurable_sum _ fun y _ =>
    (hSm x y).const_mul _).const_mul _
  have hZ0 : ∀ V, 0 ≤ Z V := fun V => mul_nonneg (by positivity) (Finset.sum_nonneg fun x _ =>
    Finset.sum_nonneg fun y _ => mul_nonneg hKb0 (hS0 x y V))
  set Bad := {V : Site (100 * m * q) → ℝ | ¬ (IsUnit (meshK a u V).det ∧
    ∀ x y, ‖meshGreen a u V x y‖ ≤ N ^ (4 * 1000 : ℝ))} with hBad
  set T := toMeasurable μ Bad with hT
  have hTm : MeasurableSet T := measurableSet_toMeasurable _ _
  have hTμ : μ T ≤ ENNReal.ofReal (N ^ (-1000 : ℝ)) := by
    rw [hT, measure_toMeasurable]; exact hpt
  -- the square on the good event
  have hgood : ∀ V, V ∉ T → F V ^ 2 ≤ Z V := by
    intro V hV
    have hV' : V ∉ Bad := fun h => hV (subset_toMeasurable _ _ h)
    simp only [hBad, Set.mem_ofPred_eq, not_not] at hV'
    obtain ⟨hdet, hent⟩ := hV'
    rw [hF]
    dsimp only
    rw [hsOn, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _),
      hZ]
    dsimp only
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x hx => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun y hy => ?_
    have hxy : x ≠ y := by
      rintro rfl
      have h1 := hdist x hx x hy
      have h2 : torusDist x x = 0 := by simp [torusDist, cyclicDist]
      rw [h2, Nat.cast_zero, zero_div] at h1
      have : (0 : ℝ) < N / 20 := by positivity
      linarith
    have h1 := entry_sq_of_probe (torusHam_transpose fun z => V z / Real.sqrt (a ^ 2)⁻¹)
      (meshEnergy a u) hγ0 hxy ((meshK_isUnit_iff ha u V).1 hdet) (B := B) (fun i _ j _ => hent i j)
    rw [meshK_inv ha, Matrix.smul_apply, norm_smul, mul_pow, norm_neg, Complex.norm_real,
      Real.norm_of_nonneg (by positivity), ← pow_mul]
    exact mul_le_mul_of_nonneg_left h1 (by positivity)
  -- the mean of the square
  have hSi : ∀ x ∈ X, ∀ y ∈ Y, ∫⁻ V, ENNReal.ofReal (Sx x y V) ∂μ ≤
      ENNReal.ofReal (|Cout| * N ^ (-(10 ^ 6 + 1) : ℝ)) := by
    intro x hx y hy
    have hint : Integrable (Sx x y) μ := by
      refine Integrable.of_bound (hSm x y).aestronglyMeasurable 1 (Eventually.of_forall fun V => ?_)
      rw [Real.norm_of_nonneg (hS0 x y V)]
      exact Real.rpow_le_one (norm_nonneg _)
        (blk_measured_le (torusHam_transpose _) (blk_probe_nonneg hγ0.le _) _ _ _) (by norm_num)
    rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall (hS0 x y))]
    refine ENNReal.ofReal_le_ofReal ((hmain x y (hdist x hx y hy)).trans ?_)
    gcongr
    exact le_abs_self _
  have hZi : ∫⁻ V, ENNReal.ofReal (Z V) ∂μ ≤ ENNReal.ofReal (N ^ (-989999 : ℝ)) := by
    have e1 : ∀ V, ENNReal.ofReal (Z V) = ENNReal.ofReal (a ^ 4 * Kb) *
        ∑ x ∈ X, ∑ y ∈ Y, ENNReal.ofReal (Sx x y V) := by
      intro V
      have e2 : ENNReal.ofReal (∑ x ∈ X, ∑ y ∈ Y, Sx x y V) =
          ∑ x ∈ X, ∑ y ∈ Y, ENNReal.ofReal (Sx x y V) := by
        rw [ENNReal.ofReal_sum_of_nonneg fun x _ => Finset.sum_nonneg fun y _ => hS0 x y V]
        exact Finset.sum_congr rfl fun x _ => ENNReal.ofReal_sum_of_nonneg fun y _ => hS0 x y V
      rw [hZ]
      dsimp only
      simp only [← Finset.mul_sum]
      rw [← mul_assoc, ENNReal.ofReal_mul (by positivity), e2]
    simp only [e1]
    rw [lintegral_const_mul _ (Finset.measurable_sum _ fun x _ => Finset.measurable_sum _ fun y _ =>
        (hSm x y).ennreal_ofReal), lintegral_finsetSum _ fun x _ =>
          Finset.measurable_sum _ fun y _ => (hSm x y).ennreal_ofReal]
    simp only [lintegral_finsetSum Y fun y _ => (hSm _ y).ennreal_ofReal]
    calc _ ≤ ENNReal.ofReal (a ^ 4 * Kb) * ∑ x ∈ X, ∑ y ∈ Y,
          ENNReal.ofReal (|Cout| * N ^ (-(10 ^ 6 + 1) : ℝ)) := by
          gcongr with x hx y hy
          exact hSi x hx y hy
      _ = ENNReal.ofReal (a ^ 4 * Kb * (X.card * (Y.card *
          (|Cout| * N ^ (-(10 ^ 6 + 1) : ℝ))))) := by
          rw [Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul,
            ENNReal.ofReal_mul (by positivity : 0 ≤ a ^ 4 * Kb),
            ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_mul (Nat.cast_nonneg _),
            ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
      _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal (le_trans ?_ s1)
          exact blk_count hKb0 (mul_nonneg (abs_nonneg _) (Real.rpow_nonneg hN0.le _))
            (mul_nonneg hq0.le ha.le) hqa2 (Nat.cast_nonneg _) hX hY
  have hFm : Measurable F := measurable_meshBlock a u X Y
  -- the two parts
  have hpoint : ∀ V, ENNReal.ofReal (F V ^ (1 / 16 : ℝ)) ≤ ENNReal.ofReal (Z V) ^ (1 / 32 : ℝ) +
      ENNReal.ofReal (hsOn (meshK a u V)⁻¹ Finset.univ Finset.univ ^ (1 / 2 : ℝ)) ^ (1 / 8 : ℝ) *
        T.indicator (fun _ => (1 : ℝ≥0∞)) V ^ (7 / 8 : ℝ) := by
    intro V
    by_cases hV : V ∈ T
    · refine le_add_left ?_
      rw [Set.indicator_of_mem hV, ENNReal.one_rpow, mul_one,
        ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (blk_hs_nonneg _ _ _) _) (by norm_num),
        ← Real.rpow_mul (blk_hs_nonneg _ _ _), show (1 / 2 * (1 / 8) : ℝ) = 1 / 16 by norm_num]
      refine ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (hF0 V) ?_ (by norm_num))
      refine Real.sqrt_le_sqrt ?_
      refine (Finset.sum_le_sum fun x _ => Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.subset_univ Y) fun _ _ _ => sq_nonneg _).trans ?_
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ X) fun _ _ _ =>
        Finset.sum_nonneg fun _ _ => sq_nonneg _
    · refine le_add_right ?_
      rw [ENNReal.ofReal_rpow_of_nonneg (hZ0 V) (by norm_num)]
      refine ENNReal.ofReal_le_ofReal ?_
      calc F V ^ (1 / 16 : ℝ) = (F V ^ 2) ^ (1 / 32 : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (hF0 V)]; norm_num
        _ ≤ _ := Real.rpow_le_rpow (sq_nonneg _) (hgood V hV) (by norm_num)
  have hG : Measurable fun V : Site (100 * m * q) → ℝ =>
      ENNReal.ofReal (hsOn (meshK a u V)⁻¹ Finset.univ Finset.univ ^ (1 / 2 : ℝ)) :=
    ((measurable_meshBlock a u _ _).pow_const _).ennreal_ofReal
  have hind : Measurable (T.indicator fun _ => (1 : ℝ≥0∞)) := measurable_const.indicator hTm
  calc ∫⁻ V, ENNReal.ofReal (F V ^ (1 / 16 : ℝ)) ∂μ ≤ _ := lintegral_mono hpoint
    _ = ∫⁻ V, ENNReal.ofReal (Z V) ^ (1 / 32 : ℝ) ∂μ + _ :=
        lintegral_add_left (hZm.ennreal_ofReal.pow_const _) _
    _ ≤ ENNReal.ofReal (N ^ (-200 : ℝ) / 2) + ENNReal.ofReal (N ^ (-200 : ℝ) / 2) := by
        refine add_le_add ?_ ?_
        · have h1 := ENNReal.lintegral_mul_norm_pow_le (μ := μ) (f := fun V => ENNReal.ofReal (Z V))
            (g := fun _ => 1) hZm.ennreal_ofReal.aemeasurable aemeasurable_const
            (p := 1 / 32) (q := 31 / 32) (by norm_num) (by norm_num) (by norm_num)
          simp only [ENNReal.one_rpow, mul_one, lintegral_const, measure_univ] at h1
          refine h1.trans ?_
          calc _ ≤ ENNReal.ofReal (N ^ (-989999 : ℝ)) ^ (1 / 32 : ℝ) := by gcongr
            _ = ENNReal.ofReal (N ^ (-989999 / 32 : ℝ)) := by
                rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
                  ← Real.rpow_mul hN0.le]
                norm_num
            _ ≤ _ := ENNReal.ofReal_le_ofReal s2
        · refine (ENNReal.lintegral_mul_norm_pow_le (μ := μ) hG.aemeasurable hind.aemeasurable
            (p := 1 / 8) (q := 7 / 8) (by norm_num) (by norm_num) (by norm_num)).trans ?_
          rw [lintegral_indicator_const hTm, one_mul]
          refine le_trans ?_ (ENNReal.ofReal_le_ofReal s3)
          rw [ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_rpow_of_nonneg (by positivity)
            (by norm_num), ← ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num)]
          gcongr
    _ = _ := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]

end AndersonEdge
