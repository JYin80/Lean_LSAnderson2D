module

public import AndersonEdge.Heat.Count
public import AndersonEdge.Heat.Spectral
public import AndersonEdge.Mesh.Derived

/-!
# The limit of spectral tests at a fixed scaled side

On a torus whose scaled side tends to a fixed `R` the mean of a continuous test of compact support
has a limit as `h ↓ 0`, by (8.2) [disp:proxy:2] at `u = 0`, §9.1 [ss:density:1].
-/

@[expose] public section

open MeasureTheory Filter Topology Anderson2D.Grid
open scoped ENNReal NNReal

noncomputable section

namespace AndersonEdge

/-- The torus of scaled side `R`, rounded up to an integral period, §9.1 [ss:density:1]. -/
def edgeTorus (R h : ℝ) : Space := Space.torus (⌊R / h⌋₊ + 1) (Nat.succ_pos _)

/-- The scaled side of the rounded torus is in `(R, R + h]`, and two rounded tori are a pair of
meshes in the sense of (8.1) [disp:proxy:1]. -/
theorem edgeTorus_mesh {R h h' : ℝ} (hR : 2 ≤ R) (hh : 0 < h) (hhh : h ≤ h') (h1 : h' ≤ 1) :
    (R < ((⌊R / h⌋₊ + 1 : ℕ) : ℝ) * h ∧ ((⌊R / h⌋₊ + 1 : ℕ) : ℝ) * h ≤ R + h) ∧
      IsMeshPair 2 R h h' (⌊R / h⌋₊ + 1) (⌊R / h'⌋₊ + 1) := by
  have key : ∀ x : ℝ, 0 < x → R < ((⌊R / x⌋₊ + 1 : ℕ) : ℝ) * x ∧
      ((⌊R / x⌋₊ + 1 : ℕ) : ℝ) * x ≤ R + x := fun x hx => by
    have e1 := Nat.lt_floor_add_one (R / x)
    have e2 := Nat.floor_le (show 0 ≤ R / x by positivity)
    rw [div_lt_iff₀ hx] at e1
    rw [le_div_iff₀ hx] at e2
    push_cast
    exact ⟨e1, by linarith⟩
  have hh' : 0 < h' := hh.trans_le hhh
  obtain ⟨a1, a2⟩ := key h hh
  obtain ⟨b1, b2⟩ := key h' hh'
  refine ⟨⟨a1, a2⟩, ⟨hR, hh, hhh.trans h1, by linarith, by linarith⟩,
    ⟨hR, hh', h1, by linarith, by linarith⟩, hhh, ?_⟩
  rw [abs_le]
  constructor <;> nlinarith

/-- The event of (8.2) [disp:proxy:2] is monotone in the two errors. -/
private theorem limit_close_mono {ι : Type*} [Fintype ι] [DecidableEq ι] {N N' : ℕ} [NeZero N]
    [NeZero N'] {S : ι → Set (ℝ × ℝ)} {c : ι → Site N} {c' : ι → Site N'}
    {h h' u ε δ ε' δ' : ℝ} {g : ι → ℝ}
    (hg : MeshClose S c c' h h' u ε δ g) (h1 : ε ≤ ε') (h2 : δ ≤ δ') :
    MeshClose S c c' h h' u ε' δ' g := ⟨hg.fst, hg.snd, hg.op.trans h1, hg.hs.trans h2⟩

/-- (8.2) [disp:proxy:2] at `u = 0` for the rounded tori: at a fixed scaled side the extended
inverses of two fine meshes are close outside an event of small probability,
§9.1 [ss:density:1]. -/
theorem edgeTorus_close {R η δ : ℝ} (hR : 2 ≤ R) (hη : 0 < η) (hδ : 0 < δ) : ∃ h₁ : ℝ, 0 < h₁ ∧
    h₁ ≤ 1 ∧ ∀ h h' : ℝ, 0 < h → h ≤ h' → h' ≤ h₁ →
    ∃ (n : ℕ) (S : Fin n → Set (ℝ × ℝ)) (c : Fin n → Site (⌊R / h⌋₊ + 1))
      (c' : Fin n → Site (⌊R / h'⌋₊ + 1)), IsPieces S ∧ IsRefined (⌊R / h⌋₊ + 1) S c ∧
      IsRefined (⌊R / h'⌋₊ + 1) S c' ∧
      stdGauss (Fin n) {g | ¬MeshClose S c c' h h' 0 δ δ g} ≤ ENNReal.ofReal η := by
  have hR0 : 0 < R := by linarith
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / η)
  have hk0 : 0 < (k : ℝ) := (by positivity : (0 : ℝ) < 1 / η).trans hk
  obtain ⟨C, hC, hcmp⟩ := mesh_compare_ref (A := 2) one_le_two hk0
  have hb : R ^ (-(k : ℝ)) ≤ η := by
    rw [Real.rpow_neg hR0.le, Real.rpow_natCast, inv_le_comm₀ (by positivity) hη, ← one_div]
    have h2 : (k : ℝ) < 2 ^ k := by exact_mod_cast Nat.lt_two_pow_self
    exact (hk.trans (h2.trans_le (pow_le_pow_left₀ (by norm_num) hR k))).le
  have hlim : ∀ a : ℝ, 0 < a → Tendsto (fun n : ℕ => C * R ^ C * (n : ℝ) ^ (-a)) atTop (𝓝 0) :=
    fun a ha => by
      simpa using ((tendsto_rpow_neg_atTop ha).comp tendsto_natCast_atTop_atTop).const_mul
        (C * R ^ C)
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1
    (((hlim (1 / 128) (by norm_num)).eventually (ge_mem_nhds hδ)).and
      ((hlim (1 / 256) (by norm_num)).eventually (ge_mem_nhds hδ)))
  refine ⟨min 1 (R / (n₀ + 1)), by positivity, min_le_left _ _, fun h h' hh hhh h1 => ?_⟩
  obtain ⟨-, hpair⟩ := edgeTorus_mesh hR hh hhh (h1.trans (min_le_left _ _))
  obtain ⟨n, S, c, c', hS, hc, hc', hP⟩ := hcmp R h h' 0 (⌊R / h⌋₊ + 1) (⌊R / h'⌋₊ + 1) hpair
    (by rw [abs_zero]; positivity)
  refine ⟨n, S, c, c', hS, hc, hc', (measure_mono fun g hg => ?_).trans
    (hP.trans (ENNReal.ofReal_le_ofReal hb))⟩
  have side : ∀ x : ℝ, 0 < x → x ≤ h' → n₀ ≤ ⌊R / x⌋₊ + 1 := fun x hx hx' => by
    have e1 : x ≤ R / (n₀ + 1) := hx'.trans (h1.trans (min_le_right _ _))
    have e2 : (n₀ : ℝ) + 1 ≤ R / x := by
      rw [le_div_iff₀ hx]; rw [le_div_iff₀ (by positivity)] at e1; linarith
    have e3 : n₀ + 1 ≤ ⌊R / x⌋₊ := Nat.le_floor (by push_cast; exact e2)
    omega
  have hmin : n₀ ≤ min (⌊R / h⌋₊ + 1) (⌊R / h'⌋₊ + 1) :=
    le_min (side h hh hhh) (side h' (hh.trans_le hhh) le_rfl)
  obtain ⟨q1, q2⟩ := hn₀ _ hmin
  exact fun hcl => hg (limit_close_mono hcl q1 q2)

/-! ### The count of eigenvalues at a scaled side at least two -/

section Count

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The count is read off the roots of the characteristic polynomial, §4.1 [ext:3.1]. -/
private theorem limit_count_roots {m : Type*} [Fintype m] {K : Matrix n n ℂ}
    (hK : K.IsHermitian) {d : m → ℝ}
    (h : K.charpoly = ∏ j, (Polynomial.X - Polynomial.C (d j : ℂ))) (T : ℝ) :
    specCount hK T = (Finset.univ.filter fun j => d j ≤ T).card := by
  have hr := hK.roots_charpoly_eq_eigenvalues
  rw [h, Polynomial.roots_prod _ _
    (Finset.prod_ne_zero_iff.2 fun j _ => Polynomial.X_sub_C_ne_zero _)] at hr
  simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton] at hr
  have hm := congrArg (Multiset.countP fun z : ℂ => z.re ≤ T) hr
  rw [Multiset.countP_map, Multiset.countP_map] at hm
  simpa [specCount, Finset.card, Finset.filter] using hm.symm

/-- The count of a positive multiple, §4.1 [ext:3.1]. -/
private theorem limit_count_smul {K K' : Matrix n n ℂ} (hK : K.IsHermitian) (hK' : K'.IsHermitian)
    {s : ℝ} (hs : 0 < s) (h : K' = (s : ℂ) • K) (T : ℝ) :
    specCount hK' (s * T) = specCount hK T := by
  obtain ⟨U, hU⟩ : ∃ U : Matrix n n ℂ, U = (hK.eigenvectorUnitary : Matrix n n ℂ) := ⟨_, rfl⟩
  have h1 : star U * U = 1 := by rw [hU]; exact Unitary.coe_star_mul_self _
  have h2 : K = U * Matrix.diagonal (fun j => (hK.eigenvalues j : ℂ)) * star U := by
    rw [hU]; exact hK.spectral_theorem
  have h3 : (s : ℂ) • Matrix.diagonal (fun j => (hK.eigenvalues j : ℂ)) =
      Matrix.diagonal fun j => ((s * hK.eigenvalues j : ℝ) : ℂ) := by
    rw [← Matrix.diagonal_smul]
    refine congrArg Matrix.diagonal (funext fun j => ?_)
    rw [Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul]
  have h5 : K' = U * ((Matrix.diagonal fun j => ((s * hK.eigenvalues j : ℝ) : ℂ)) * star U) := by
    rw [← h3, Matrix.smul_mul, Matrix.mul_smul, ← Matrix.mul_assoc, h]
    exact congrArg _ h2
  have h4 : K'.charpoly = ∏ j, (Polynomial.X -
      Polynomial.C ((s * hK.eigenvalues j : ℝ) : ℂ)) := by
    rw [h5, Matrix.charpoly_mul_comm, Matrix.mul_assoc, h1, Matrix.mul_one,
      Matrix.charpoly_diagonal]
  rw [limit_count_roots hK' h4, specCount]
  simp only [mul_le_mul_iff_right₀ hs]

/-- The compression to the whole index set has the same count, §4.1 [ext:3.1]. -/
private theorem limit_count_univ {K : Matrix n n ℂ} (hK : K.IsHermitian) (T : ℝ) :
    specCount (compress_isHermitian hK Finset.univ) T = specCount hK T := by
  have h : compress K Finset.univ =
      Matrix.reindex (Equiv.subtypeUnivEquiv fun x : n => Finset.mem_univ x).symm
        (Equiv.subtypeUnivEquiv fun x : n => Finset.mem_univ x).symm K := by
    ext x y
    simp [compress]
  exact limit_count_roots _ (by rw [h, Matrix.charpoly_reindex, hK.charpoly_eq]; simp) T

end Count

/-- Every site of the torus of side `l` is in the ball of radius `l`, §4 [ext:3]. -/
private theorem limit_tball {l : ℕ} [NeZero l] (x : Site l) : Finset.univ ⊆ tball x l := by
  intro z _
  have h : ∀ a b : ZMod l, cyclicDist a b ≤ l := fun a b =>
    (min_le_left _ _).trans (ZMod.val_lt _).le
  exact Finset.mem_filter.2 ⟨Finset.mem_univ _, max_le (h _ _) (h _ _)⟩

/-- `K_N` of §8.1 [ss:proxy:1] at `u = 0` is the matrix `K` of §4 [ext:3] at the energy `B_h`. -/
private theorem limit_meshK {l : ℕ} [NeZero l] (h : ℝ) (V : Site l → ℝ) :
    meshK h 0 V = torusK 1 h (h ^ 2)⁻¹ (shiftedEdge h) V := by
  rw [meshK, mul_zero, sub_zero]

/-- All moments of the count on every torus of scaled side at least two: the weight of §4.1
[ext:3.1] for the matrix `K / 4`, at the mesh `2h`, §9.1 [ss:density:1]. -/
private theorem limit_count_moment : ∃ C : ℕ → ℝ, (∀ k, 0 ≤ C k) ∧ ∀ h : ℝ, 0 < h → h ≤ 1 / 2 →
    ∀ (l : ℕ) [NeZero l], 2 ≤ l * h → ∀ w : ℝ, 0 ≤ w → ∀ k : ℕ,
      ∫⁻ V, ENNReal.ofReal ((specCount (meshK_isHermitian (N := l) h 0 V) w : ℝ) ^ k)
          ∂noiseLaw l ≤ ENNReal.ofReal (C k * ((1 + w) * (2 * (l * h)) ^ 2) ^ k) := by
  obtain ⟨C, hC⟩ := dirWeight_moment
  refine ⟨fun k => max (C k) 0, fun k => le_max_right _ _, fun h hh h2 l _ hl w hw k => ?_⟩
  have hsq : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hlen : (scaleLen h 4 : ℝ) = ⌈1 / (h * 2)⌉₊ := by rw [scaleLen, formLen, hsq]
  have hL : 1 / (h * 2) ≤ (scaleLen h 4 : ℝ) := by rw [hlen]; exact Nat.le_ceil _
  have hL' : (scaleLen h 4 : ℝ) < 1 / (h * 2) + 1 := by
    rw [hlen]; exact Nat.ceil_lt_add_one (by positivity)
  have hL0 : (0 : ℝ) < scaleLen h 4 := lt_of_lt_of_le (by positivity) hL
  have e1 : 1 / (h * 2) * (2 * h) = 1 := by field_simp
  have hl' : 2 * scaleLen h 4 ≤ l := by
    have h3 : (2 * scaleLen h 4 : ℝ) ≤ l := by
      refine le_of_mul_le_mul_right ?_ hh
      nlinarith
    exact_mod_cast h3
  have hS : IsScale h 4 (4⁻¹ * (h ^ 2)⁻¹) := by
    refine ⟨hh, by linarith, by norm_num, by rw [hsq]; linarith, ?_, ?_⟩
    · rw [hsq]
      refine le_of_eq ?_
      field_simp
      norm_num
    · refine le_trans (le_of_eq ?_) (pow_le_pow_left₀ (by positivity) hL 2)
      field_simp
      norm_num
  have h0 := hC 1 h 4 (4⁻¹ * (h ^ 2)⁻¹) (shiftedEdge h) 1 (Or.inl rfl) hS le_rfl
    (by rw [sub_self, zero_mul, add_zero]) l hl' 0 l (by omega) Finset.univ (limit_tball 0) k
  have hK : ∀ V : Site l → ℝ, torusK 1 h (4⁻¹ * (h ^ 2)⁻¹) (shiftedEdge h) V =
      ((4⁻¹ : ℝ) : ℂ) • meshK h 0 V := fun V => by
    rw [limit_meshK, torusK, torusK, smul_smul, Complex.ofReal_mul]
  have hcount : ∀ V : Site l → ℝ, (specCount (meshK_isHermitian (N := l) h 0 V) w : ℝ) ≤
      boxWeight 1 h (4⁻¹ * (h ^ 2)⁻¹) (shiftedEdge h) Finset.univ V * (1 + w) := fun V => by
    have hT := torusK_isHermitian (l := l) 1 h (4⁻¹ * (h ^ 2)⁻¹) (shiftedEdge h) V
    have hW := opWeight_spec (compress_isHermitian hT Finset.univ)
    have h3 := hW.2.1 (4⁻¹ * w) (by positivity)
    rw [limit_count_univ hT,
      limit_count_smul (meshK_isHermitian h 0 V) hT (by norm_num) (hK V)] at h3
    exact h3.trans (mul_le_mul_of_nonneg_left (by linarith) (zero_le_one.trans hW.1))
  have h3 : ∀ V : Site l → ℝ,
      ENNReal.ofReal ((specCount (meshK_isHermitian (N := l) h 0 V) w : ℝ) ^ k) ≤
        ENNReal.ofReal ((1 + w) ^ k) * ENNReal.ofReal
          (boxWeight 1 h (4⁻¹ * (h ^ 2)⁻¹) (shiftedEdge h) Finset.univ V ^ k) := fun V => by
    rw [← ENNReal.ofReal_mul (by positivity), ← mul_pow, mul_comm (1 + w)]
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (Nat.cast_nonneg _) (hcount V) k)
  refine (lintegral_mono h3).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (mul_le_mul_right h0 _).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity), mul_one, mul_left_comm, ← mul_pow]
  refine ENNReal.ofReal_le_ofReal (mul_le_mul (le_max_left _ _) ?_ (by positivity)
    (le_max_right _ _))
  have hr : (l : ℝ) / scaleLen h 4 ≤ 2 * (l * h) := by
    rw [div_le_iff₀ hL0]
    have h4 : 1 ≤ (scaleLen h 4 : ℝ) * (2 * h) := by
      rw [← e1]; exact mul_le_mul_of_nonneg_right hL (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg (α := ℝ) l)]
  exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) hr 2) (by linarith)) k

/-! ### Sums over the eigenvalues as functions of the noise -/

/-- The sum of `φ` over the eigenvalues, with multiplicity, of `K_N` at `u = 0`,
§9.1 [ss:density:1]. -/
def meshLimit_sum {l : ℕ} [NeZero l] (h : ℝ) (φ : ℝ → ℝ) (V : Site l → ℝ) : ℝ :=
  ∑ i, φ ((meshK_isHermitian (N := l) h 0 V).eigenvalues i)

/-- The operator norm on the whole index sets is continuous in the matrix, §4 [ext:3]. -/
private theorem limit_op_continuous {n : Type*} [Fintype n] [DecidableEq n] :
    Continuous fun G : Matrix n n ℂ => opOn G Finset.univ Finset.univ := by
  have h1 : Continuous fun G : Matrix (Finset.univ : Finset n) (Finset.univ : Finset n) ℂ =>
      LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin G) := by
    let e := (Matrix.toEuclideanLin (𝕜 := ℂ) (m := (Finset.univ : Finset n))
      (n := (Finset.univ : Finset n))).trans LinearMap.toContinuousLinearMap
    exact LinearMap.continuous_of_finiteDimensional e.toLinearMap
  exact (h1.comp (continuous_id.matrix_submatrix _ _)).norm

/-- The sum of a uniformly continuous test over the eigenvalues is continuous in the noise,
§9.1 [ss:density:1]. -/
private theorem limit_sum_continuous {l : ℕ} [NeZero l] (h : ℝ) {φ : ℝ → ℝ}
    (hφ : UniformContinuous φ) : Continuous (meshLimit_sum (l := l) h φ) := by
  have hK : Continuous fun V : Site l → ℝ => meshK h 0 V := by
    unfold meshK torusK torusH
    fun_prop
  refine continuous_iff_continuousAt.2 fun V₀ => Metric.tendsto_nhds.2 fun ε hε => ?_
  have hc : (0 : ℝ) < Fintype.card (Site l) := by exact_mod_cast Fintype.card_pos
  obtain ⟨δ, hδ, h1⟩ := Metric.uniformContinuous_iff.1 hφ (ε / (4 * Fintype.card (Site l)))
    (by positivity)
  have h2 : Tendsto (fun V => opOn (meshK h 0 V - meshK h 0 V₀) Finset.univ Finset.univ) (𝓝 V₀)
      (𝓝 0) := by
    have h3 := (limit_op_continuous.comp (hK.sub continuous_const)).tendsto V₀
      (f := fun V => opOn (meshK h 0 V - meshK h 0 V₀) Finset.univ Finset.univ)
    simpa [opOn] using h3
  filter_upwards [h2.eventually (gt_mem_nhds (half_pos hδ))] with V hV
  have h3 := sum_eigen_close (meshK_isHermitian h 0 V) (meshK_isHermitian h 0 V₀) hV.le (G := φ)
    (ε := ε / (4 * Fintype.card (Site l))) fun x y hxy =>
      (h1 (a := x) (b := y) (by rw [Real.dist_eq]; linarith)).le
  rw [Real.dist_eq]
  refine lt_of_le_of_lt (h3.trans (mul_le_mul_of_nonneg_left (add_le_add
    (Nat.cast_le.2 (Finset.card_le_univ _)) (Nat.cast_le.2 (Finset.card_le_univ _)))
      (by positivity))) ?_
  field_simp
  linarith

/-- The mean of a test on the rounded torus through the eigenvalues of `K_N`,
§9.1 [ss:density:1]. -/
private theorem limit_total_eq {R h : ℝ} (hh : 0 < h) {f : ℝ → ℝ} (hf : Continuous f)
    (h0 : ∀ v, 0 ≤ f v) : edgeTotal (edgeTorus R h) 1 h (fun v => ENNReal.ofReal (f v)) =
      ENNReal.ofReal ((((⌊R / h⌋₊ + 1 : ℕ) : ℝ) * h) ^ 2)⁻¹ *
        ∫⁻ V, ENNReal.ofReal (meshLimit_sum (l := ⌊R / h⌋₊ + 1) h f V) ∂noiseLaw _ := by
  have hE : ∀ {n : Type} [Fintype n] [DecidableEq n] {A B : Matrix n n ℂ} (hA : A.IsHermitian)
      (hB : B.IsHermitian), A = B → ∀ i, hA.eigenvalues i = hB.eigenvalues i :=
    fun hA hB e i => congrFun ((hA.eigenvalues_eq_eigenvalues_iff hB).2 (by rw [e])) i
  rw [edgeTorus, edgeTotal_torus (Nat.succ_pos _) (Or.inl rfl) hh hf.measurable.ennreal_ofReal]
  refine congrArg _ (lintegral_congr fun V => ?_)
  rw [meshLimit_sum, ENNReal.ofReal_sum_of_nonneg fun i _ => h0 _]
  exact Finset.sum_congr rfl fun i _ => by
    rw [hE (torusK_isHermitian _ _ _ _ V) (meshK_isHermitian h 0 V) (limit_meshK h V).symm i]

/-- A continuous cutoff, one up to `S` and zero from `S + 1` on, §9.1 [ss:density:1]. -/
def meshLimit_cut (S x : ℝ) : ℝ := max 0 (min 1 (S + 1 - x))

/-- The cutoff is between the indicators of two half lines, §9.1 [ss:density:1]. -/
private theorem limit_cut_bounds (S x : ℝ) : 0 ≤ meshLimit_cut S x ∧ meshLimit_cut S x ≤ 1 ∧
    (x ≤ S → meshLimit_cut S x = 1) ∧ (S + 1 ≤ x → meshLimit_cut S x = 0) := by
  refine ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _), fun h => ?_, fun h => ?_⟩
  · rw [meshLimit_cut, min_eq_left (by linarith), max_eq_right zero_le_one]
  · rw [meshLimit_cut, max_eq_left ((min_le_right _ _).trans (by linarith))]

/-- The cutoff is uniformly continuous, §9.1 [ss:density:1]. -/
private theorem limit_cut_uniform (S : ℝ) : UniformContinuous (meshLimit_cut S) := by
  refine Metric.uniformContinuous_iff.2 fun ε hε => ⟨ε, hε, fun {x y} hxy => ?_⟩
  rw [Real.dist_eq] at hxy ⊢
  refine lt_of_le_of_lt ?_ hxy
  unfold meshLimit_cut
  refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le (by simp) ?_)
  refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le (by simp) ?_)
  rw [sub_sub_sub_cancel_left, abs_sub_comm]

/-- The sum of the cutoff is between two counts, §9.1 [ss:density:1]. -/
private theorem limit_cut_count {l : ℕ} [NeZero l] (h S : ℝ) (V : Site l → ℝ) :
    (specCount (meshK_isHermitian (N := l) h 0 V) S : ℝ) ≤ meshLimit_sum h (meshLimit_cut S) V ∧
      meshLimit_sum h (meshLimit_cut S) V ≤
        specCount (meshK_isHermitian (N := l) h 0 V) (S + 1) := by
  rw [meshLimit_sum, specCount, specCount, Finset.natCast_card_filter, Finset.natCast_card_filter]
  constructor <;> refine Finset.sum_le_sum fun i _ => ?_
  · split_ifs with hi
    · exact ((limit_cut_bounds S _).2.2.1 hi).ge
    · exact (limit_cut_bounds S _).1
  · split_ifs with hi
    · exact (limit_cut_bounds S _).2.1
    · exact ((limit_cut_bounds S _).2.2.2 (not_le.1 hi).le).le

/-- The sum of a test is at most its bound times the sum of the cutoff, §9.1 [ss:density:1]. -/
private theorem limit_sum_le {l : ℕ} [NeZero l] {f : ℝ → ℝ} {M S : ℝ} (hM : ∀ x, f x ≤ M)
    (hM0 : 0 ≤ M) (hS : ∀ x, S ≤ |x| → f x = 0) (h : ℝ) (V : Site l → ℝ) :
    meshLimit_sum h f V ≤ M * meshLimit_sum h (meshLimit_cut S) V := by
  rw [meshLimit_sum, meshLimit_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  set x := (meshK_isHermitian (N := l) h 0 V).eigenvalues i
  rcases le_total x S with hx | hx
  · rw [(limit_cut_bounds S x).2.2.1 hx, mul_one]
    exact hM x
  · rw [hS x (hx.trans (le_abs_self x))]
    exact mul_nonneg hM0 (limit_cut_bounds S x).1

/-! ### Two means over one Gaussian vector -/

/-- Two sums that are close outside a small event and are bounded by variables with two moments have
close means: truncation in §9.1 [ss:density:1]. -/
private theorem limit_mean_close {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {s s' c c' : α → ℝ} (hs' : Measurable s') (hc : Measurable c) (hc' : Measurable c')
    (hs0 : ∀ g, 0 ≤ s' g) (hc0 : ∀ g, 0 ≤ c g) (hc0' : ∀ g, 0 ≤ c' g) {B : Set α}
    {ω M a η m₁ m₂ : ℝ} (hω : 0 ≤ ω) (hM : 0 ≤ M) (ha : 0 < a) (hη : 0 ≤ η) (hm₁ : 0 ≤ m₁)
    (hm₂ : 0 ≤ m₂) (hgood : ∀ g, g ∉ B → s g ≤ s' g + ω * (c g + c' g))
    (hbad : ∀ g, s g ≤ M * (c g + c' g))
    (h1 : ∫⁻ g, ENNReal.ofReal (c g ^ 1) ∂μ ≤ ENNReal.ofReal m₁)
    (h1' : ∫⁻ g, ENNReal.ofReal (c' g ^ 1) ∂μ ≤ ENNReal.ofReal m₁)
    (h2 : ∫⁻ g, ENNReal.ofReal (c g ^ 2) ∂μ ≤ ENNReal.ofReal m₂)
    (h2' : ∫⁻ g, ENNReal.ofReal (c' g ^ 2) ∂μ ≤ ENNReal.ofReal m₂)
    (hB : μ B ≤ ENNReal.ofReal η) :
    ∫⁻ g, ENNReal.ofReal (s g) ∂μ ≤ ∫⁻ g, ENNReal.ofReal (s' g) ∂μ +
      ENNReal.ofReal (ω * (m₁ + m₁) + 2 * (M * a) * (m₂ + m₂) + M / (4 * a) * η) := by
  have key : ∀ g, ENNReal.ofReal (s g) ≤ ENNReal.ofReal (s' g) + (ENNReal.ofReal ω *
      (ENNReal.ofReal (c g ^ 1) + ENNReal.ofReal (c' g ^ 1)) + (ENNReal.ofReal (2 * (M * a)) *
        (ENNReal.ofReal (c g ^ 2) + ENNReal.ofReal (c' g ^ 2)) +
          B.indicator (fun _ => ENNReal.ofReal (M / (4 * a))) g)) := by
    intro g
    have p0 := hs0 g
    have p1 := hc0 g
    have p2 := hc0' g
    have p3 : 0 ≤ ω * (c g + c' g) := by positivity
    have p4 : 0 ≤ 2 * (M * a) * (c g ^ 2 + c' g ^ 2) := by positivity
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul hω,
      ← ENNReal.ofReal_mul (by positivity), pow_one, pow_one]
    by_cases hg : g ∈ B
    · rw [Set.indicator_of_mem hg, ← ENNReal.ofReal_add p4 (by positivity),
        ← ENNReal.ofReal_add p3 (by positivity), ← ENNReal.ofReal_add p0 (by positivity)]
      refine ENNReal.ofReal_le_ofReal ((hbad g).trans ?_)
      have q1 : c g + c' g ≤ a * (c g + c' g) ^ 2 + 1 / (4 * a) := by
        have : a * (c g + c' g) ^ 2 + 1 / (4 * a) - (c g + c' g) =
            (2 * a * (c g + c' g) - 1) ^ 2 / (4 * a) := by field_simp; ring
        have q2 : 0 ≤ (2 * a * (c g + c' g) - 1) ^ 2 / (4 * a) := by positivity
        linarith
      have q3 : M * (a * (c g + c' g) ^ 2) ≤ 2 * (M * a) * (c g ^ 2 + c' g ^ 2) := by
        nlinarith [mul_nonneg (mul_nonneg hM ha.le) (sq_nonneg (c g - c' g))]
      have q4 := mul_le_mul_of_nonneg_left q1 hM
      have q5 : M * (1 / (4 * a)) = M / (4 * a) := by ring
      rw [mul_add M (a * (c g + c' g) ^ 2), q5] at q4
      linarith
    · rw [Set.indicator_of_notMem hg, add_zero, ← ENNReal.ofReal_add p3 p4,
        ← ENNReal.ofReal_add p0 (by positivity)]
      exact ENNReal.ofReal_le_ofReal (by linarith [hgood g hg])
  have m1 : ∀ k : ℕ, Measurable fun g => ENNReal.ofReal (c g ^ k) :=
    fun k => (hc.pow_const k).ennreal_ofReal
  have m2 : ∀ k : ℕ, Measurable fun g => ENNReal.ofReal (c' g ^ k) :=
    fun k => (hc'.pow_const k).ennreal_ofReal
  have n1 : Measurable fun g => ENNReal.ofReal (c g ^ 1) + ENNReal.ofReal (c' g ^ 1) :=
    (m1 1).add (m2 1)
  have n2 : Measurable fun g => ENNReal.ofReal (c g ^ 2) + ENNReal.ofReal (c' g ^ 2) :=
    (m1 2).add (m2 2)
  have hM' : 0 ≤ M / (4 * a) * η := by positivity
  refine (lintegral_mono key).trans ?_
  rw [lintegral_add_left hs'.ennreal_ofReal, lintegral_add_left (n1.const_mul _),
    lintegral_add_left (n2.const_mul _), lintegral_const_mul _ n1,
    lintegral_const_mul _ n2, lintegral_add_left (m1 1), lintegral_add_left (m1 2),
    add_assoc (ω * _), ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_add (by positivity) hM', ENNReal.ofReal_mul hω,
    ENNReal.ofReal_mul (show 0 ≤ 2 * (M * a) by positivity),
    ENNReal.ofReal_mul (show 0 ≤ M / (4 * a) by positivity), ENNReal.ofReal_add hm₁ hm₁,
    ENNReal.ofReal_add hm₂ hm₂]
  gcongr
  exact (lintegral_indicator_const_le _ _).trans (by gcongr)

/-- The moments of the sum of the cutoff over the Gaussian vector of the pieces, by the law of the
field of §8.1 [ss:proxy:1]. -/
private theorem limit_cut_moment : ∃ C : ℕ → ℝ, (∀ k, 0 ≤ C k) ∧ ∀ h : ℝ, 0 < h → h ≤ 1 / 2 →
    ∀ (l : ℕ) [NeZero l], 2 ≤ l * h → ∀ S : ℝ, 0 ≤ S → ∀ k : ℕ, ∀ {n : ℕ}
      {P : Fin n → Set (ℝ × ℝ)} {c : Fin n → Site l}, IsPieces P → IsRefined l P c →
      ∫⁻ g, ENNReal.ofReal (meshLimit_sum h (meshLimit_cut S) (meshField P c g) ^ k)
          ∂stdGauss (Fin n) ≤
        ENNReal.ofReal (C k * ((2 + S) * (2 * (l * h)) ^ 2) ^ k) := by
  obtain ⟨C, hC, H⟩ := limit_count_moment
  refine ⟨C, hC, fun h hh h2 l _ hl S hS k n P c hP hc => ?_⟩
  have hm : Measurable fun V : Site l → ℝ =>
      ENNReal.ofReal (meshLimit_sum h (meshLimit_cut S) V ^ k) :=
    ((limit_sum_continuous h (limit_cut_uniform S)).measurable.pow_const k).ennreal_ofReal
  rw [(meshField_measurePreserving hP hc).lintegral_comp hm]
  refine (lintegral_mono fun V => ENNReal.ofReal_le_ofReal (pow_le_pow_left₀
    (Finset.sum_nonneg fun i _ => (limit_cut_bounds S _).1) (limit_cut_count h S V).2 k)).trans ?_
  refine (H h hh h2 l hl (S + 1) (by linarith) k).trans (le_of_eq ?_)
  rw [show 1 + (S + 1) = 2 + S by ring]

/-- The sums of a test on the two meshes are close on the event of (8.2) [disp:proxy:2], relative to
the two counts, §9.1 [ss:density:1]. -/
private theorem limit_sum_close {l l' n : ℕ} [NeZero l] [NeZero l'] {P : Fin n → Set (ℝ × ℝ)}
    {c : Fin n → Site l} {c' : Fin n → Site l'} (hP : IsPieces P) (hc : IsRefined l P c)
    (hc' : IsRefined l' P c') {h h' δ ω S : ℝ} {f : ℝ → ℝ} (hS : ∀ x, S ≤ |x| → f x = 0)
    (hf : ∀ x y : ℝ, x ≠ 0 → y ≠ 0 → |x⁻¹ - y⁻¹| ≤ δ → |f x - f y| ≤ ω)
    (hf0 : ∀ x : ℝ, x ≠ 0 → |x⁻¹| ≤ δ → |f x| ≤ ω) (hω : 0 ≤ ω) {g : Fin n → ℝ}
    (hg : MeshClose P c c' h h' 0 δ δ g) :
    |meshLimit_sum h f (meshField P c g) - meshLimit_sum h' f (meshField P c' g)| ≤
      ω * (meshLimit_sum h (meshLimit_cut S) (meshField P c g) +
        meshLimit_sum h' (meshLimit_cut S) (meshField P c' g)) := by
  have hop := hg.op
  rw [meshDiff, meshLift, meshLift] at hop
  exact (sum_inv_close (meshK_isHermitian h 0 _) (meshK_isHermitian h' 0 _) hg.fst hg.snd
    (meshIso_isometry hP hc) (meshIso_isometry hP hc') hop hS hf hf0 hω).trans
      (mul_le_mul_of_nonneg_left (add_le_add (limit_cut_count h S _).1 (limit_cut_count h' S _).1)
        hω)

/-- The factors of the areas of two tori of scaled sides at least two, §9.1 [ss:density:1]. -/
private theorem limit_area {r r' d : ℝ} (hr : 2 ≤ r) (hr' : 2 ≤ r') (hd : |r - r'| ≤ d) :
    (r ^ 2)⁻¹ ≤ (r' ^ 2)⁻¹ + d ∧ (r ^ 2)⁻¹ ≤ 1 := by
  have h0 : 0 < r := by linarith
  have h0' : 0 < r' := by linarith
  refine ⟨?_, inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))⟩
  have h1 : (r ^ 2)⁻¹ - (r' ^ 2)⁻¹ = (r' - r) * ((r + r') / (r ^ 2 * r' ^ 2)) := by
    field_simp
    ring
  have h2 : (r + r') / (r ^ 2 * r' ^ 2) ≤ 1 := by
    rw [div_le_one (by positivity)]
    have h3 : r + r' ≤ r * r' := by nlinarith
    have h4 : 1 ≤ r * r' := by nlinarith
    nlinarith
  have h3 : 0 ≤ (r + r') / (r ^ 2 * r' ^ 2) := by positivity
  have h4 : r' - r ≤ d := by linarith [(abs_le.1 hd).1]
  have h5 : 0 ≤ d := (abs_nonneg _).trans hd
  nlinarith [mul_le_mul_of_nonneg_right h4 h3, mul_le_mul_of_nonneg_left h2 h5]

/-- From the unnormalized sums to the means per unit area, §9.1 [ss:density:1]. -/
private theorem limit_combine {q q' d J e ε : ℝ} (hq' : 0 ≤ q') (hd : 0 ≤ d)
    (hq : q ≤ q' + d) (hq1 : q' ≤ 1) (hε : d * J + e ≤ ε) (he : 0 ≤ e) (hJ : 0 ≤ J) {I I' : ℝ≥0∞}
    (hI : I ≤ ENNReal.ofReal J) (hII : I ≤ I' + ENNReal.ofReal e) :
    ENNReal.ofReal q * I ≤ ENNReal.ofReal q' * I' + ENNReal.ofReal ε :=
  calc ENNReal.ofReal q * I ≤ (ENNReal.ofReal q' + ENNReal.ofReal d) * I := by
        rw [← ENNReal.ofReal_add hq' hd]
        gcongr
    _ ≤ ENNReal.ofReal q' * (I' + ENNReal.ofReal e) + ENNReal.ofReal d * ENNReal.ofReal J := by
        rw [add_mul]
        gcongr
    _ ≤ ENNReal.ofReal q' * I' + (1 * ENNReal.ofReal e + ENNReal.ofReal d * ENNReal.ofReal J) := by
        rw [mul_add, add_assoc]
        gcongr
        exact ENNReal.ofReal_le_one.2 hq1
    _ ≤ ENNReal.ofReal q' * I' + ENNReal.ofReal ε := by
        rw [one_mul, ← ENNReal.ofReal_mul hd, ← ENNReal.ofReal_add he (by positivity)]
        gcongr
        linarith

/-- The means of a test on two fine meshes of the same scaled side are close,
§9.1 [ss:density:1]. -/
theorem edgeTotal_close {R ε : ℝ} (hR : 2 ≤ R) (hε : 0 < ε) {f : ℝ → ℝ} (hf : Continuous f)
    (hs : HasCompactSupport f) (h0 : ∀ v, 0 ≤ f v) : ∃ h₁ : ℝ, 0 < h₁ ∧ ∀ h h' : ℝ, 0 < h →
    h ≤ h' → h' ≤ h₁ →
      edgeTotal (edgeTorus R h) 1 h (fun v => ENNReal.ofReal (f v)) ≤
          edgeTotal (edgeTorus R h') 1 h' (fun v => ENNReal.ofReal (f v)) + ENNReal.ofReal ε ∧
        edgeTotal (edgeTorus R h') 1 h' (fun v => ENNReal.ofReal (f v)) ≤
          edgeTotal (edgeTorus R h) 1 h (fun v => ENNReal.ofReal (f v)) + ENNReal.ofReal ε := by
  have hR0 : 0 < R := by linarith
  -- the bound and the support of the test
  obtain ⟨M, hM0, hM⟩ : ∃ M : ℝ, 0 < M ∧ ∀ x, f x ≤ M := by
    obtain ⟨M, hM⟩ := hf.bounded_above_of_compact_support hs
    exact ⟨max M 1, by positivity, fun x =>
      ((le_abs_self _).trans (hM x)).trans (le_max_left _ _)⟩
  obtain ⟨S, hS0, hS⟩ : ∃ S : ℝ, 0 ≤ S ∧ ∀ x, S ≤ |x| → f x = 0 := by
    obtain ⟨r, hr⟩ := hs.isCompact.isBounded.subset_closedBall 0
    refine ⟨max r 0 + 1, by positivity, fun x hx => image_eq_zero_of_notMem_tsupport fun h => ?_⟩
    have h1 := hr h
    rw [mem_closedBall_zero_iff, Real.norm_eq_abs] at h1
    linarith [le_max_left r 0]
  have hu : UniformContinuous f := hs.uniformContinuous_of_continuous hf
  -- the two moments, uniform in the mesh
  obtain ⟨C, hC, hmom⟩ := limit_cut_moment
  obtain ⟨m, hm⟩ : ∃ m : ℕ → ℝ, m = fun k => C k * ((2 + S) * (2 * (R + 1)) ^ 2) ^ k := ⟨_, rfl⟩
  have hm0 : ∀ k, 0 ≤ m k := fun k => by rw [hm]; exact mul_nonneg (hC k) (by positivity)
  have hm1 := hm0 1
  have hm2 := hm0 2
  -- the constants, in the order of §9.1
  obtain ⟨ω, hω⟩ : ∃ ω : ℝ, ω = ε / (12 * (m 1 + 1)) := ⟨_, rfl⟩
  have hω0 : 0 < ω := by rw [hω]; positivity
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = ε / (24 * M * (m 2 + 1)) := ⟨_, rfl⟩
  have ha0 : 0 < a := by rw [ha]; positivity
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = 2 * a * ε / (3 * M) := ⟨_, rfl⟩
  have hη0 : 0 < η := by rw [hη]; positivity
  have hsum : ω * (m 1 + m 1) + 2 * (M * a) * (m 2 + m 2) + M / (4 * a) * η ≤ ε / 2 := by
    have e1 : ω * (m 1 + m 1) ≤ ε / 6 := by
      rw [hω, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    have e2 : 2 * (M * a) * (m 2 + m 2) ≤ ε / 6 := by
      have : 2 * (M * a) * (m 2 + m 2) = ε * m 2 / (6 * (m 2 + 1)) := by
        rw [ha]; field_simp; ring
      rw [this, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    have e3 : M / (4 * a) * η = ε / 6 := by rw [hη]; field_simp; ring
    linarith
  obtain ⟨δ, hδ, hfδ, hfδ0⟩ := compact_test_inv hf hs hω0
  obtain ⟨h₁, hh₁, -, hcl⟩ := edgeTorus_close hR hη0 hδ
  refine ⟨min h₁ (min (1 / 2) (ε / (2 * (M * m 1 + 1)))), by positivity,
    fun h h' hh hhh hle => ?_⟩
  have hh' : 0 < h' := hh.trans_le hhh
  have l1 : h' ≤ h₁ := hle.trans (min_le_left _ _)
  have l2 : h' ≤ 1 / 2 := hle.trans ((min_le_right _ _).trans (min_le_left _ _))
  have l3 : h' * (M * m 1) ≤ ε / 2 := by
    have h3 := hle.trans ((min_le_right _ _).trans (min_le_right _ _))
    rw [le_div_iff₀ (by positivity)] at h3
    linarith
  obtain ⟨n, P, c, c', hP, hc, hc', hbad⟩ := hcl h h' hh hhh l1
  obtain ⟨⟨r1, r2⟩, -⟩ := edgeTorus_mesh hR hh hhh (l2.trans (by norm_num))
  obtain ⟨⟨r1', r2'⟩, -⟩ := edgeTorus_mesh hR hh' le_rfl (l2.trans (by norm_num))
  rw [limit_total_eq hh hf h0, limit_total_eq hh' hf h0]
  -- both means over the Gaussian vector of the pieces
  have hms : ∀ (l : ℕ) [NeZero l] (x : ℝ), Measurable (meshLimit_sum (l := l) x f) := fun l _ x =>
    (limit_sum_continuous x hu).measurable
  have hmc : ∀ (l : ℕ) [NeZero l] (x : ℝ),
      Measurable (meshLimit_sum (l := l) x (meshLimit_cut S)) :=
    fun l _ x => (limit_sum_continuous x (limit_cut_uniform S)).measurable
  have p1 := meshField_measurePreserving hP hc
  have p2 := meshField_measurePreserving hP hc'
  rw [← p1.lintegral_comp (hms _ h).ennreal_ofReal, ← p2.lintegral_comp (hms _ h').ennreal_ofReal]
  have hs0 : ∀ (l : ℕ) [NeZero l] (x : ℝ) (V : Site l → ℝ), 0 ≤ meshLimit_sum x f V :=
    fun l _ x V => Finset.sum_nonneg fun i _ => h0 _
  have hc0 : ∀ (l : ℕ) [NeZero l] (x : ℝ) (V : Site l → ℝ),
      0 ≤ meshLimit_sum x (meshLimit_cut S) V :=
    fun l _ x V => Finset.sum_nonneg fun i _ => (limit_cut_bounds S _).1
  have hbd : ∀ (l : ℕ) [NeZero l] (x : ℝ), 0 < x → x ≤ 1 / 2 → R < l * x → l * x ≤ R + x →
      ∀ e : Fin n → Site l, IsRefined l P e → ∀ k : ℕ, ∫⁻ g, ENNReal.ofReal
        (meshLimit_sum x (meshLimit_cut S) (meshField P e g) ^ k) ∂stdGauss (Fin n) ≤
          ENNReal.ofReal (m k) := by
    intro l _ x hx hx2 a1 a2 e he k
    refine (hmom x hx hx2 l (by linarith) S hS0 k hP he).trans (ENNReal.ofReal_le_ofReal ?_)
    simp only [hm]
    have a3 : (0 : ℝ) ≤ l * x := by positivity
    have := hC k
    have a4 : (l : ℝ) * x ≤ R + 1 := by linarith
    gcongr
  have b := hbd _ h hh (hhh.trans l2) r1 r2 c hc
  have b' := hbd _ h' hh' l2 r1' r2' c' hc'
  have hle1 : ∀ (l : ℕ) [NeZero l] (x : ℝ) (V : Site l → ℝ),
      meshLimit_sum x f V ≤ M * meshLimit_sum x (meshLimit_cut S) V := fun l _ x V =>
    limit_sum_le hM hM0.le hS x V
  have hJ : ∀ (l : ℕ) [NeZero l] (x : ℝ) (e : Fin n → Site l),
      ∫⁻ g, ENNReal.ofReal (meshLimit_sum x (meshLimit_cut S) (meshField P e g) ^ 1)
          ∂stdGauss (Fin n) ≤
        ENNReal.ofReal (m 1) →
      ∫⁻ g, ENNReal.ofReal (meshLimit_sum x f (meshField P e g)) ∂stdGauss (Fin n) ≤
        ENNReal.ofReal (M * m 1) := by
    intro l _ x e he
    rw [ENNReal.ofReal_mul hM0.le]
    refine le_trans (lintegral_mono fun g => ?_) ((lintegral_const_mul' _ _
      ENNReal.ofReal_ne_top).le.trans (mul_le_mul_right he _))
    rw [← ENNReal.ofReal_mul hM0.le, pow_one]
    exact ENNReal.ofReal_le_ofReal (hle1 l x _)
  -- the sums on the good event, in both directions
  have hgood : ∀ g, g ∉ {g | ¬MeshClose P c c' h h' 0 δ δ g} →
      |meshLimit_sum h f (meshField P c g) - meshLimit_sum h' f (meshField P c' g)| ≤
        ω * (meshLimit_sum h (meshLimit_cut S) (meshField P c g) +
          meshLimit_sum h' (meshLimit_cut S) (meshField P c' g)) := fun g hg =>
    limit_sum_close hP hc hc' hS hfδ hfδ0 hω0.le (not_not.1 hg)
  have q1 := limit_mean_close (s := fun g => meshLimit_sum h f (meshField P c g))
    ((hms _ h').comp p2.measurable) ((hmc _ h).comp p1.measurable) ((hmc _ h').comp p2.measurable)
    (fun g => hs0 _ h' _) (fun g => hc0 _ h _) (fun g => hc0 _ h' _) hω0.le hM0.le ha0 hη0.le
    hm1 hm2 (fun g hg => by
      have := (abs_le.1 (hgood g hg)).2
      simp only [Function.comp_apply]
      linarith)
    (fun g => by
      have := mul_nonneg hM0.le (hc0 _ h' (meshField P c' g))
      simp only [Function.comp_apply]
      linarith [hle1 _ h (meshField P c g)]) (b 1) (b' 1) (b 2) (b' 2) hbad
  have q2 := limit_mean_close (s := fun g => meshLimit_sum h' f (meshField P c' g))
    ((hms _ h).comp p1.measurable) ((hmc _ h).comp p1.measurable) ((hmc _ h').comp p2.measurable)
    (fun g => hs0 _ h _) (fun g => hc0 _ h _) (fun g => hc0 _ h' _) hω0.le hM0.le ha0 hη0.le
    hm1 hm2 (fun g hg => by
      have := (abs_le.1 (hgood g hg)).1
      simp only [Function.comp_apply]
      linarith)
    (fun g => by
      have := mul_nonneg hM0.le (hc0 _ h (meshField P c g))
      simp only [Function.comp_apply]
      linarith [hle1 _ h' (meshField P c' g)]) (b 1) (b' 1) (b 2) (b' 2) hbad
  have hd : |((⌊R / h⌋₊ + 1 : ℕ) : ℝ) * h - ((⌊R / h'⌋₊ + 1 : ℕ) : ℝ) * h'| ≤ h' :=
    abs_le.2 ⟨by linarith, by linarith⟩
  have t1 := limit_area (by linarith) (by linarith) hd
  have t2 := limit_area (by linarith) (by linarith) ((abs_sub_comm _ _).trans_le hd)
  have hE : 0 ≤ ε / 2 := by positivity
  have hJ0 : 0 ≤ M * m 1 := by positivity
  constructor
  · exact limit_combine (by positivity) hh'.le t1.1 t2.2 (by linarith) hE hJ0 (hJ _ h c (b 1))
      (q1.trans (by gcongr; simp))
  · exact limit_combine (by positivity) hh'.le t2.1 t1.2 (by linarith) hE hJ0 (hJ _ h' c' (b' 1))
      (q2.trans (by gcongr; simp))

/-- The mean of a compactly supported test is finite, §9 [density]. -/
private theorem limit_total_finite (X : Space) {sg h : ℝ} (hsg : IsEdgeSign sg) (hh : 0 < h)
    {f : ℝ → ℝ} (hf : Continuous f) (hs : HasCompactSupport f) :
    edgeTotal X sg h (fun v => ENNReal.ofReal (f v)) ≠ ∞ := by
  obtain ⟨μ, h1, h2, -⟩ := edgeTotal_measure X hsg hh
  obtain ⟨C, hC⟩ := hf.bounded_above_of_compact_support hs
  rw [h1 _ hf.measurable.ennreal_ofReal]
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := C))
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top h2)) ((lintegral_mono fun v =>
      ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (hC v))).trans (lintegral_const _).le)

/-- The mean of a test at a fixed scaled side has a finite limit as `h ↓ 0`,
§9.1 [ss:density:1]. -/
theorem edgeTotal_limit {R : ℝ} (hR : 2 ≤ R) {f : ℝ → ℝ} (hf : Continuous f)
    (hs : HasCompactSupport f) (h0 : ∀ v, 0 ≤ f v) : ∃ z : ℝ≥0,
      Tendsto (fun h : ℝ => edgeTotal (edgeTorus R h) 1 h fun v => ENNReal.ofReal (f v)) (𝓝[>] 0)
        (𝓝 (z : ℝ≥0∞)) := by
  set F := fun h : ℝ => edgeTotal (edgeTorus R h) 1 h fun v => ENNReal.ofReal (f v)
  have hfin : ∀ h : ℝ, 0 < h → F h ≠ ∞ := fun h hh => limit_total_finite _ (Or.inl rfl) hh hf hs
  have hle : limsup F (𝓝[>] 0) ≤ liminf F (𝓝[>] 0) := by
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
    obtain ⟨h₁, hh₁, h⟩ := edgeTotal_close hR (show (0 : ℝ) < ε by exact_mod_cast hε) hf hs h0
    rw [ENNReal.ofReal_coe_nnreal] at h
    have hnb : ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x ∧ x ≤ h₁ := by
      filter_upwards [Ioc_mem_nhdsGT hh₁] with x hx using hx
    have hcl : ∀ x y : ℝ, 0 < x ∧ x ≤ h₁ → 0 < y ∧ y ≤ h₁ → F x ≤ F y + ε := fun x y hx hy => by
      rcases le_total x y with hxy | hxy
      · exact (h x y hx.1 hxy hy.2).1
      · exact (h y x hy.1 hxy hx.2).2
    refine limsup_le_of_le (h := ?_)
    filter_upwards [hnb] with x hx
    have : F x - ε ≤ liminf F (𝓝[>] 0) := le_liminf_of_le (h := by
      filter_upwards [hnb] with y hy
      exact tsub_le_iff_right.2 (hcl x y hx hy))
    exact tsub_le_iff_right.1 this
  have hb : limsup F (𝓝[>] 0) ≠ ∞ := by
    obtain ⟨h₁, hh₁, h⟩ := edgeTotal_close hR one_pos hf hs h0
    have h3 : F h₁ + ENNReal.ofReal 1 ≠ ∞ :=
      ENNReal.add_ne_top.2 ⟨hfin h₁ hh₁, ENNReal.ofReal_ne_top⟩
    refine ne_top_of_le_ne_top h3 (limsup_le_of_le (h := ?_))
    filter_upwards [Ioc_mem_nhdsGT hh₁] with x hx
    exact (h x h₁ hx.1 hx.2 le_rfl).1
  refine ⟨(limsup F (𝓝[>] 0)).toNNReal, ?_⟩
  rw [ENNReal.coe_toNNReal hb]
  exact tendsto_of_le_liminf_of_limsup_le hle le_rfl

end AndersonEdge
