module

public import AndersonEdge.Chart.Domain
public import AndersonEdge.Chart.Interface
public import AndersonEdge.Chart.Move
public import AndersonEdge.Chart.Response

/-!
# Proposition 23 [pr:chart]

The response along a path of the vector field of the chart, Proposition 23 [pr:chart] on the fine
lattice, and its exterior part under a joint law with bounded density.
-/

@[expose] public section

open Matrix MeasureTheory Anderson2D.Grid

noncomputable section

namespace AndersonEdge.Chart

/-! ### Euclidean lengths -/

private lemma main_vlen_eq {ι 𝕜 : Type*} [Fintype ι] [RCLike 𝕜] (v : ι → 𝕜) :
    vlen v = ‖(WithLp.toLp 2 v : EuclideanSpace 𝕜 ι)‖ := by
  rw [EuclideanSpace.norm_eq]; rfl

private lemma main_vlen_nonneg {ι 𝕜 : Type*} [Fintype ι] [RCLike 𝕜] (v : ι → 𝕜) : 0 ≤ vlen v :=
  Real.sqrt_nonneg _

private lemma main_vlen_add {ι 𝕜 : Type*} [Fintype ι] [RCLike 𝕜] (v w : ι → 𝕜) :
    vlen (v + w) ≤ vlen v + vlen w := by
  simp only [main_vlen_eq, WithLp.toLp_add]; exact norm_add_le _ _

private lemma main_vlen_comm {ι 𝕜 : Type*} [Fintype ι] [RCLike 𝕜] (v w : ι → 𝕜) :
    vlen (v - w) = vlen (w - v) := by
  simp only [main_vlen_eq, WithLp.toLp_sub]; exact norm_sub_rev _ _

private lemma main_vlen_zero {ι 𝕜 : Type*} [Fintype ι] [RCLike 𝕜] : vlen (0 : ι → 𝕜) = 0 := by
  simp [vlen]

private lemma main_vlen_cvec {ι : Type*} [Fintype ι] (v : ι → ℝ) : vlen (cvec v) = vlen v := by
  simp [vlen, cvec]

private lemma main_norm_le_vlen {ι 𝕜 : Type*} [Fintype ι] [RCLike 𝕜] (v : ι → 𝕜) (i : ι) :
    ‖v i‖ ≤ vlen v := by
  refine Real.le_sqrt_of_sq_le ?_
  exact Finset.single_le_sum (f := fun j => ‖v j‖ ^ 2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ i)

private lemma main_vlen_le_sum {ι 𝕜 : Type*} [Fintype ι] [RCLike 𝕜] (v : ι → 𝕜) :
    vlen v ≤ ∑ i, ‖v i‖ := by
  refine Real.sqrt_le_iff.2 ⟨Finset.sum_nonneg fun _ _ => norm_nonneg _, ?_⟩
  exact Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => norm_nonneg _

private lemma main_opLe_mono {ι κ : Type*} [Fintype ι] [Fintype κ] {A : Matrix ι κ ℝ} {s t : ℝ}
    (h : OpLe A s) (hst : s ≤ t) : OpLe A t :=
  fun v => (h v).trans (mul_le_mul_of_nonneg_right hst (main_vlen_nonneg v))

/-! ### Real and complex matrices, §29.1 [sub:map-1] -/

private lemma main_inv_map {κ : Type*} [Fintype κ] [DecidableEq κ] (A : Matrix κ κ ℝ) :
    (A.map fun s => (s : ℂ))⁻¹ = A⁻¹.map fun s => (s : ℂ) := by
  have h1 : (A.map fun s => (s : ℂ)) = Complex.ofRealHom.mapMatrix A := by ext; simp
  have h2 : (A⁻¹.map fun s => (s : ℂ)) = Complex.ofRealHom.mapMatrix A⁻¹ := by ext; simp
  rw [h1, h2, inv_def, inv_def, Ring.inverse_eq_inv', Ring.inverse_eq_inv', ← RingHom.map_det,
    ← RingHom.map_adjugate]
  ext i j
  simp

private lemma main_mul_map {ι κ ρ : Type*} [Fintype κ] (A : Matrix ι κ ℝ) (B : Matrix κ ρ ℝ) :
    ((A * B).map fun s => (s : ℂ)) = (A.map fun s => (s : ℂ)) * B.map fun s => (s : ℂ) := by
  ext i j
  simp [Matrix.mul_apply]

private lemma main_dirKin_map (n : ℕ) : dirKin ℂ n = (dirKin ℝ n).map fun s => (s : ℂ) := by
  ext x z
  simp only [dirKin, Matrix.map_apply, Matrix.of_apply]
  split_ifs <;> simp

private lemma main_bdry_map (n : ℕ) : bdry ℂ n = (bdry ℝ n).map fun s => (s : ℂ) := by
  ext x z
  simp only [bdry, Matrix.map_apply, Matrix.of_apply]
  split_ifs <;> simp

private lemma main_symbol_map (M d : ℝ) (n : ℕ) (X : Sq n → ℝ) :
    (Matrix.diagonal fun x => ((d : ℝ) : ℂ) + cvec X x / ((Real.sqrt M : ℝ) : ℂ)) =
      (Matrix.diagonal fun x => d + X x / Real.sqrt M).map fun s => (s : ℂ) := by
  ext x z
  by_cases h : x = z
  · subst h; simp [cvec]
  · simp [h]

private lemma main_pencil_map (M d : ℝ) (n : ℕ) (X : Sq n → ℝ) :
    chartPencil M d n (cvec X) = (chartPencil M d n X).map fun s => (s : ℂ) := by
  have h : chartPencil M d n (cvec X) = dirKin ℂ n -
      Matrix.diagonal fun x => ((d : ℝ) : ℂ) + cvec X x / ((Real.sqrt M : ℝ) : ℂ) := by
    simp only [chartPencil, Complex.coe_algebraMap]
  rw [h, main_symbol_map, main_dirKin_map]
  ext x z
  by_cases h : x = z
  · subst h; simp [chartPencil]
  · simp [chartPencil, h]

private lemma main_neumann_map (M d : ℝ) (n k : ℕ) (X : Sq n → ℝ) :
    neumann M d n k (cvec X) = (neumann M d n k X).map fun s => (s : ℂ) := by
  have h : neumann M d n k (cvec X) = ∑ j ∈ Finset.range k, ((dirKin ℂ n)⁻¹ *
      Matrix.diagonal fun x => ((d : ℝ) : ℂ) + cvec X x / ((Real.sqrt M : ℝ) : ℂ)) ^ j *
        (dirKin ℂ n)⁻¹ := by
    simp only [neumann, RCLike.ofReal_eq_complex_ofReal]
  have h' : ∀ (A : Matrix (Sq n) (Sq n) ℝ), (A.map fun s => (s : ℂ)) =
      Complex.ofRealHom.mapMatrix A := by intro A; ext; simp
  rw [h, main_symbol_map, main_dirKin_map, main_inv_map, h', h', h', neumann, map_sum]
  simp only [map_mul, map_pow, RCLike.ofReal_real_eq_id, id]

private lemma main_cols_map {n r : ℕ} (o : Sq n) (G : Matrix (Sq n) (Sq n) ℝ)
    (Y : Matrix (Bd n) (Fin r) ℝ) :
    prodCols o (G.map fun s => (s : ℂ)) (Y.map fun s => (s : ℂ)) =
      (prodCols o G Y).map fun s => (s : ℂ) := by
  have h : ∀ x j, ((G.map fun s => (s : ℂ)) * bdry ℂ n * Y.map fun s => (s : ℂ)) x j =
      (((G * bdry ℝ n * Y) x j : ℝ) : ℂ) := by
    intro x j
    rw [main_bdry_map, ← main_mul_map, ← main_mul_map, Matrix.map_apply]
  ext x ⟨p, j⟩
  simp only [prodCols, Matrix.map_apply, Matrix.of_apply]
  split_ifs
  · rw [h]
    cases p with
    | none => simp
    | some i => simp only [Option.elim_some, h]; push_cast; ring
  · simp

private lemma main_ridge_map {σ κ : Type*} [Fintype σ] [Fintype κ] [DecidableEq κ] (η : ℝ)
    (J : Matrix σ κ ℝ) :
    ridgeProj η (J.map fun s => (s : ℂ)) = (ridgeProj η J).map fun s => (s : ℂ) := by
  have h : ((J.map fun s => (s : ℂ))ᵀ * (J.map fun s => (s : ℂ)) +
      (((η : ℝ) : ℂ) ^ 2) • (1 : Matrix κ κ ℂ)) =
      (Jᵀ * J + (η ^ 2) • (1 : Matrix κ κ ℝ)).map fun s => (s : ℂ) := by
    rw [← transpose_map, ← main_mul_map]
    ext i j
    by_cases h : i = j
    · subst h; simp
    · simp [h]
  rw [ridgeProj, ridgeProj, main_mul_map, main_mul_map, ← main_inv_map, transpose_map]
  simp only [RCLike.ofReal_eq_complex_ofReal] at h ⊢
  rw [h]
  rfl

private lemma main_field_map (M d : ℝ) {n r : ℕ} (o : Sq n) (k : ℕ) (η : ℝ)
    (Y : Matrix (Bd n) (Fin r) ℝ) (X : Sq n → ℝ) :
    chartField M d o k η (Y.map fun s => (s : ℂ)) (cvec X) = cvec (chartField M d o k η Y X) := by
  funext x
  simp only [chartField, chartDir]
  rw [main_neumann_map, main_cols_map, main_ridge_map, Matrix.map_apply]
  simp [cvec, chartField, chartDir]

/-- The real field given by the complex field of a real sketch. -/
private lemma main_reField (M d : ℝ) {n r : ℕ} (o : Sq n) (k : ℕ) (η : ℝ) (Y : Bd n × Fin r → ℝ)
    (X : Sq n → ℝ) :
    reField (chartFieldC M d o k η Y) X = chartField M d o k η (sketchMat Y) X := by
  funext x
  rw [reField, chartFieldC, main_field_map]
  exact Complex.ofReal_re _

/-- The observed function at a real field. -/
private lemma main_reObs (M d : ℝ) {n : ℕ} (o : Sq n) (X : Sq n → ℝ) :
    (chartObs M d o (cvec X)).re = (chartPencil M d n X)⁻¹ o o := by
  rw [chartObs, main_pencil_map, main_inv_map]
  exact Complex.ofReal_re _

private lemma main_pencil_symm (M d : ℝ) (n : ℕ) (X : Sq n → ℝ) :
    (chartPencil M d n X)ᵀ = chartPencil M d n X := by
  unfold chartPencil
  rw [transpose_sub, diagonal_transpose]
  congr 1
  ext x z
  simp only [dirKin, transpose_apply, of_apply]
  rw [abs_sub_comm (z.1.val : ℤ), abs_sub_comm (z.2.val : ℤ)]
  simp only [eq_comm]

private lemma main_unit {M d : ℝ} {n : ℕ} {X : Sq n → ℝ}
    (h : IsUnit (chartPencil M d n (cvec X)).det) : IsUnit (chartPencil M d n X).det := by
  refine isUnit_iff_ne_zero.2 fun h0 => h.ne_zero ?_
  have h2 : chartPencil M d n (cvec X) = Complex.ofRealHom.mapMatrix (chartPencil M d n X) := by
    rw [main_pencil_map]; ext; simp
  rw [h2, ← RingHom.map_det, h0, map_zero]

/-- The field vanishes off the central square. -/
private lemma main_field_supp (M d : ℝ) {n r : ℕ} (o : Sq n) (k : ℕ) (η : ℝ)
    (Y : Matrix (Bd n) (Fin r) ℝ) (X : Sq n → ℝ) {x : Sq n} (hx : ¬ InCenter o x) :
    chartField M d o k η Y X x = 0 := by
  have h : ∀ p, prodCols o (neumann M d n k X) Y x p = 0 := fun p => by
    simp only [prodCols, of_apply, ite_eq_right hx]
  rw [chartField, chartDir, ridgeProj, Matrix.mul_apply]
  rw [Finset.sum_eq_zero, mul_zero]
  intro p _
  rw [Matrix.mul_apply, Finset.sum_eq_zero fun q _ => by rw [h, zero_mul], zero_mul]

/-! ### Sizes at the parameters of Proposition 23 [pr:chart] -/

private lemma main_sizes {B Cr u₀ u M d : ℝ} {N n r : ℕ} (hP : ChartPar B Cr u₀ u M d N n r)
    (hB : 0 ≤ B) (hu : 1 ≤ u) : 0 < M ∧ 1 ≤ N ∧ 0 < n ∧ (n : ℝ) ≤ 40 * Real.sqrt M ∧
      Real.sqrt M ≤ Real.exp (7 * u) ∧ 1 + Real.log n ≤ 50 * u := by
  have hM : 0 < M := lt_of_lt_of_le one_pos hP.one_le
  have hN1 : 1 ≤ N := by
    have : (1 : ℝ) ≤ N := (Real.one_le_rpow hu (by linarith)).trans hP.fine
    exact_mod_cast this
  have hn0 : 0 < n := by have := hP.size_ge; omega
  have h2 : (N : ℝ) ≤ Real.sqrt M := by
    rw [hP.side]
    refine (Nat.floor_le (by positivity)).trans ?_
    exact mul_le_of_le_one_right (Real.sqrt_nonneg _)
      (Real.rpow_le_one_of_one_le_of_nonpos hu (by linarith))
  have h3 : (n : ℝ) ≤ 40 * Real.sqrt M := by
    have : n ≤ 40 * N := by have := hP.size_le; omega
    have : (n : ℝ) ≤ 40 * N := by exact_mod_cast this
    linarith
  have h4 : Real.sqrt M ≤ Real.exp (7 * u) := by
    refine Real.sqrt_le_iff.2 ⟨(Real.exp_pos _).le, ?_⟩
    rw [← Real.exp_natCast_mul]
    refine ((Real.log_le_iff_le_exp hM).1 hP.log_le).trans (Real.exp_le_exp.2 ?_)
    push_cast; linarith
  refine ⟨hM, hN1, hn0, h3, h4, ?_⟩
  have hn : (0 : ℝ) < n := by exact_mod_cast hn0
  have h5 : Real.log n ≤ Real.log 40 + 7 * u := by
    rw [← Real.log_exp (7 * u), ← Real.log_mul (by norm_num) (Real.exp_pos _).ne']
    exact Real.log_le_log hn (h3.trans (by linarith))
  have h6 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 40 by norm_num)
  linarith

private lemma main_schurV_le {n : ℕ} (G : Matrix (Sq n) (Sq n) ℝ) (o : Sq n) {g : ℝ}
    (h : ∀ x z, |G⁻¹ x z| ≤ g) : vlen (schurV (bdry ℝ n) G o) ≤ 4 * (n : ℝ) ^ 3 * g := by
  refine (main_vlen_le_sum _).trans ?_
  have h1 : ∀ e, ‖schurV (bdry ℝ n) G o e‖ ≤ (n : ℝ) ^ 2 * g := by
    intro e
    rw [schurV, Matrix.mul_apply]
    refine (norm_sum_le _ _).trans ?_
    have h2 : ∀ x ∈ (Finset.univ : Finset (Sq n)), ‖(bdry ℝ n)ᵀ e x * G⁻¹ x o‖ ≤ g := by
      intro x _
      rw [norm_mul, transpose_apply]
      have h3 : ‖bdry ℝ n x e‖ ≤ 1 := by
        simp only [bdry, of_apply]; split_ifs <;> simp
      exact (mul_le_of_le_one_left (norm_nonneg _) h3).trans (h x o)
    refine (Finset.sum_le_card_nsmul _ _ _ h2).trans (le_of_eq ?_)
    simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
    push_cast; ring
  refine (Finset.sum_le_card_nsmul _ _ _ fun e _ => h1 e).trans (le_of_eq ?_)
  simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
  push_cast; ring

/-- The solution of `Ṡ = -v vᵀ`, `v̇ = -g v` along a path of the field (29.4) [eq:P29], from every
time of the path, when the start satisfies the test (29.3) [eq:P28]; §29.3 [sub:map-3]. -/
theorem path_response (a₀ : ℝ) (ha : 1 < a₀) : ∃ Cn₀ : ℝ, ∀ Cn B Cr C : ℝ, Cn₀ ≤ Cn → 0 ≤ B →
    2 ≤ C → ∃ u₀ : ℝ, ∀ (u M d : ℝ) (N n r : ℕ), ChartPar B Cr u₀ u M d N n r →
    ∀ (o : Sq n) (Y : Matrix (Bd n) (Fin r) ℝ) (γ : ℝ → Sq n → ℝ),
    (∀ t : ℝ, |t| ≤ 3 * u ^ (-C) → FormLe M d n (cvec (γ t)) (1 / 2) ∧
      HasDerivAt γ (chartField M d o ⌈Cn * u⌉₊ (ridgeEta a₀ u) Y (γ t)) t ∧
      vlen (chartField M d o ⌈Cn * u⌉₊ (ridgeEta a₀ u) Y (γ t)) ≤ u ^ C) →
    SketchOK (2 * Real.exp (2 * accA a₀ * u)) (Real.exp (-(5 * accA a₀ * u)))
      (centerCols o (chartPencil M d n (γ 0))⁻¹) Y →
    ∀ s t : ℝ, |s| ≤ u ^ (-C) → |s + t| ≤ u ^ (-C) →
    let A := fun r => chartPencil M d n (γ r)
    let c := pathC fun r => (A (s + r))⁻¹ o o
    let v := schurV (bdry ℝ n) (A s) o
    IsUnit (A s).det ∧ IsUnit (A (s + t)).det ∧
      OpLe (schurS (bdry ℝ n) (A (s + t)) - (schurS (bdry ℝ n) (A s) -
        (∫ r in (0 : ℝ)..t, c r ^ 2) • vecMulVec v v)) (Real.exp (-(a₀ * u))) ∧
      vlen (schurV (bdry ℝ n) (A (s + t)) o - c t • v) ≤ Real.exp (-(a₀ * u)) := by
  obtain ⟨Cn₀, htest⟩ := chart_test a₀ ha
  obtain ⟨Cs, hCs, htrans⟩ := sketch_transport
  obtain ⟨Cf, hCf, hinv⟩ := form_inverse
  refine ⟨Cn₀, fun Cn B Cr C hCn hB hC => ?_⟩
  obtain ⟨Ct, u₁, htest⟩ := htest Cn B Cr hCn hB
  set Ct' := max Ct 0 with hCt'
  have hCt0 : 0 ≤ Ct' := le_max_right _ _
  set K := 20 * (1 + 4 * 40 ^ 3 * (50 * Cf)) * Ct' with hK
  have hK0 : 0 ≤ K := by positivity
  refine ⟨max (max 2 u₁) (max (1 + 120 * Cs) (max (100 * Cf) (max Ct' K))),
    fun u M d N n r hP o Y γ hγ hY s t hs hst => ?_⟩
  have hL := hP.large
  simp only [max_le_iff] at hL
  obtain ⟨⟨hu2, hu1⟩, huS, huF, huT, huK⟩ := hL
  have hu : 0 < u := by linarith
  have hu1' : 1 ≤ u := by linarith
  have hP' : ChartPar B Cr u₁ u M d N n r := { hP with large := hu1 }
  obtain ⟨hM, -, hn0, hnM, hMe, hlog⟩ := main_sizes hP' hB hu1'
  have hsM : 0 < Real.sqrt M := Real.sqrt_pos.2 hM
  have ha' : 100 * a₀ + 10000 = accA a₀ := by unfold accA; ring
  set a := accA a₀ with haa
  have ha1 : 10100 < a := by linarith
  have hexp : ∀ {x : ℝ}, x ≤ u → x ≤ Real.exp u := fun h => by
    linarith [Real.add_one_le_exp u]
  have hτ : u ^ (-C) ≤ (u ^ 2)⁻¹ := by
    have h : u ^ (-C) ≤ u ^ (-(2 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hu1' (by linarith)
    rwa [Real.rpow_neg hu.le 2, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h
  have hτ0 : 0 < u ^ (-C) := Real.rpow_pos_of_pos hu _
  have hτ1 : u ^ C * u ^ (-C) = 1 := by rw [← Real.rpow_add hu, add_neg_cancel, Real.rpow_zero]
  -- the displacement along the path
  have hdisp : ∀ t : ℝ, |t| ≤ 3 * u ^ (-C) → ∀ x, |γ t x - γ 0 x| ≤ 3 ∧
      (¬ InCenter o x → γ t x = γ 0 x) := by
    intro t ht x
    have hd : ∀ s ∈ Set.uIcc 0 t, HasDerivWithinAt (fun s => γ s x)
        (chartField M d o ⌈Cn * u⌉₊ (ridgeEta a₀ u) Y (γ s) x) (Set.uIcc 0 t) s := by
      intro s hs
      have hs' : |s| ≤ |t| := by simpa using Set.abs_sub_left_of_mem_uIcc hs
      exact (hasDerivAt_pi.1 (hγ s (hs'.trans ht)).2.1 x).hasDerivWithinAt
    have h0 : (0 : ℝ) ∈ Set.uIcc 0 t := Set.left_mem_uIcc
    have h1 : t ∈ Set.uIcc 0 t := Set.right_mem_uIcc
    constructor
    · have h := (convex_uIcc (0 : ℝ) t).norm_image_sub_le_of_norm_hasDerivWithin_le
        (C := u ^ C) hd (fun s hs => by
          have hs' : |s| ≤ |t| := by simpa using Set.abs_sub_left_of_mem_uIcc hs
          exact (main_norm_le_vlen _ x).trans (hγ s (hs'.trans ht)).2.2) h0 h1
      rw [sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at h
      refine h.trans ((mul_le_mul_of_nonneg_left ht (Real.rpow_nonneg hu.le _)).trans ?_)
      linarith
    · intro hx
      have h := (convex_uIcc (0 : ℝ) t).norm_image_sub_le_of_norm_hasDerivWithin_le
        (C := 0) hd (fun s _ => by rw [main_field_supp M d o _ _ Y _ hx, norm_zero]) h0 h1
      rw [zero_mul] at h
      exact sub_eq_zero.1 (norm_le_zero_iff.1 h)
  have hnn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h00 : |(0 : ℝ)| ≤ 3 * u ^ (-C) := by rw [abs_zero]; positivity
  -- the sketch at every time
  have hsk : ∀ t : ℝ, |t| ≤ 3 * u ^ (-C) → SketchOK (2 * Real.exp (2 * a * u))
      (Real.exp (-(4 * a * u))) (centerCols o (chartPencil M d n (γ t))⁻¹) Y := by
    intro t ht
    obtain ⟨T, s₁, s₂, g1, g2, g3, g4⟩ := htrans n r M d _ _ 3 (γ 0) (γ t) o Y hM (hγ 0 h00).1
      (hγ t ht).1 (fun x hx => (hdisp t ht x).2 hx) (fun x => (hdisp t ht x).1) hY
    refine ⟨T, s₁, s₂, g1, g2, g3, main_opLe_mono g4 ?_⟩
    have e1 : Cs * (n : ℝ) ^ 2 * (3 / Real.sqrt M) ≤ 4800 * Cs * Real.exp (7 * u) := by
      have : (n : ℝ) ^ 2 * (3 / Real.sqrt M) ≤ 4800 * Real.sqrt M := by
        rw [mul_div_assoc', div_le_iff₀ hsM]
        nlinarith [mul_self_le_mul_self hnn hnM]
      calc Cs * (n : ℝ) ^ 2 * (3 / Real.sqrt M) = Cs * ((n : ℝ) ^ 2 * (3 / Real.sqrt M)) := by ring
        _ ≤ Cs * (4800 * Real.exp (7 * u)) := mul_le_mul_of_nonneg_left (by linarith) hCs.le
        _ = _ := by ring
    have e2 : 1 + Cs * (n : ℝ) ^ 2 * (3 / Real.sqrt M) ≤ Real.exp (a * u) := by
      have e3 : 1 ≤ Real.exp (7 * u) := Real.one_le_exp (by positivity)
      have e4 : 40 * u ≤ Real.exp u * 40 := by linarith [hexp le_rfl]
      have e5 : (40 : ℝ) ≤ Real.exp (40 * u) := by linarith [Real.add_one_le_exp (40 * u)]
      calc 1 + Cs * (n : ℝ) ^ 2 * (3 / Real.sqrt M)
          ≤ Real.exp (7 * u) * (40 * (1 + 120 * Cs)) := by nlinarith
        _ ≤ Real.exp (7 * u) * (Real.exp (40 * u) * Real.exp u) := by
            gcongr; exact hexp huS
        _ = Real.exp (48 * u) := by rw [← Real.exp_add, ← Real.exp_add]; ring_nf
        _ ≤ _ := Real.exp_le_exp.2 (by gcongr; linarith)
    calc _ ≤ Real.exp (a * u) * Real.exp (-(5 * a * u)) := by gcongr
      _ = _ := by rw [← Real.exp_add]; ring_nf
  have hT0 : 0 ≤ 2 * u ^ (-C) := by positivity
  have hu2' : 4 ≤ u ^ 2 := by nlinarith
  have hT1 : 2 * u ^ (-C) ≤ 1 := by
    have : (u ^ 2)⁻¹ ≤ 1 / 4 := by rw [inv_le_comm₀ (by positivity) (by norm_num)]; linarith
    linarith
  have hrange : ∀ r : ℝ, |r| ≤ 2 * u ^ (-C) → |s + r| ≤ 3 * u ^ (-C) := fun r hr => by
    linarith [abs_add_le s r]
  have hform := fun r (hr : |r| ≤ 2 * u ^ (-C)) => (hγ _ (hrange r hr)).1
  have hreal : ∀ r : ℝ, |r| ≤ 2 * u ^ (-C) → IsUnit (chartPencil M d n (γ (s + r))).det ∧
      ∀ x z, |(chartPencil M d n (γ (s + r)))⁻¹ x z| ≤ 50 * Cf * u := by
    intro r hr
    obtain ⟨h1, -, h2, -⟩ := hinv n M d _ hn0 hM (hform r hr)
    refine ⟨main_unit h1, fun x z => ?_⟩
    have h3 := h2 x z
    rw [main_pencil_map, main_inv_map, Matrix.map_apply, Complex.norm_real] at h3
    refine h3.trans ((mul_le_mul_of_nonneg_left hlog hCf.le).trans (le_of_eq (by ring)))
  have h0T : |(0 : ℝ)| ≤ 2 * u ^ (-C) := by rw [abs_zero]; exact hT0
  have hV := main_schurV_le (chartPencil M d n (γ (s + 0))) o (g := 50 * Cf * u)
    (hreal 0 h0T).2
  have htT : |t| ≤ 2 * u ^ (-C) := by
    have h : t = (s + t) - s := by ring
    rw [h]
    exact (abs_sub _ _).trans (by linarith)
  have he0 : 0 ≤ Ct' * Real.exp (-(a * u)) := by positivity
  have he1 : Ct' * Real.exp (-(a * u)) ≤ 1 := by
    rw [Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos _), one_mul]
    refine (hexp huT).trans (Real.exp_le_exp.2 ?_)
    nlinarith
  have htst := fun r (hr : |r| ≤ 2 * u ^ (-C)) => htest u M d N n _ hP' o (γ (s + r)) Y (hform r hr)
    (hsk _ (hrange r hr))
  have hCtle : Ct * Real.exp (-(a * u)) ≤ Ct' * Real.exp (-(a * u)) :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
  have hode := response_ode (fun r => chartPencil M d n (γ (s + r)))
    (fun r => chartDir M d o ⌈Cn * u⌉₊ (ridgeEta a₀ u) Y (γ (s + r))) (bdry ℝ n) o
    (g₁ := 50 * Cf * u) hT0 hT1 (by
      have h1 : 50 * Cf * u * (2 * u ^ (-C)) ≤ 50 * Cf * u * (2 * (u ^ 2)⁻¹) := by gcongr
      refine h1.trans ?_
      have h2 : 50 * Cf * u * (2 * (u ^ 2)⁻¹) = 100 * Cf / u := by field_simp; ring
      rw [h2, div_le_one hu]; exact huF) he0 he1
    (fun r _ => main_pencil_symm M d n _) (fun r hr => (hreal r hr).1) (fun r hr x z => by
      have h1 := hasDerivAt_pi.1 ((hγ _ (hrange r hr)).2.1.comp_const_add s r) x
      by_cases h : x = z
      · subst h
        simp only [chartPencil, Matrix.sub_apply, diagonal_apply_eq, ite_true]
        have h2 := ((h1.div_const (Real.sqrt M)).const_add d).const_sub (dirKin ℝ n x x)
        refine h2.congr_deriv ?_
        rw [chartField]
        simp only [RCLike.ofReal_real_eq_id, id]
        field_simp
      · simpa [chartPencil, h] using hasDerivAt_const r (dirKin ℝ n x z))
    (fun r hr => (hreal r hr).2 o o) hV
    (fun r hr => main_opLe_mono (htst r hr).1 hCtle) (fun r hr => (htst r hr).2.trans hCtle) htT
  have hfin : 20 * (1 + 4 * (n : ℝ) ^ 3 * (50 * Cf * u)) * (Ct' * Real.exp (-(a * u))) ≤
      Real.exp (-(a₀ * u)) := by
    have e1 : (n : ℝ) ^ 3 ≤ 40 ^ 3 * Real.exp (21 * u) := by
      calc (n : ℝ) ^ 3 ≤ (40 * Real.exp (7 * u)) ^ 3 := by gcongr; linarith
        _ = _ := by rw [mul_pow, ← Real.exp_natCast_mul]; push_cast; ring_nf
    have e2 : 1 ≤ Real.exp (22 * u) := Real.one_le_exp (by positivity)
    have e3 : (n : ℝ) ^ 3 * u ≤ 40 ^ 3 * Real.exp (22 * u) := by
      calc (n : ℝ) ^ 3 * u ≤ 40 ^ 3 * Real.exp (21 * u) * Real.exp u := by
            gcongr; exact hexp le_rfl
        _ = _ := by rw [mul_assoc, ← Real.exp_add]; ring_nf
    have e4 : 1 + 4 * (n : ℝ) ^ 3 * (50 * Cf * u) ≤
        (1 + 4 * 40 ^ 3 * (50 * Cf)) * Real.exp (22 * u) := by
      have := mul_le_mul_of_nonneg_left e3 (show 0 ≤ 4 * (50 * Cf) by positivity)
      linarith
    calc 20 * (1 + 4 * (n : ℝ) ^ 3 * (50 * Cf * u)) * (Ct' * Real.exp (-(a * u)))
        ≤ 20 * ((1 + 4 * 40 ^ 3 * (50 * Cf)) * Real.exp (22 * u)) *
          (Ct' * Real.exp (-(a * u))) := by gcongr
      _ = K * (Real.exp (22 * u) * Real.exp (-(a * u))) := by rw [hK]; ring
      _ ≤ Real.exp u * (Real.exp (22 * u) * Real.exp (-(a * u))) := by gcongr; exact hexp huK
      _ = Real.exp ((23 - a) * u) := by rw [← Real.exp_add, ← Real.exp_add]; ring_nf
      _ ≤ _ := Real.exp_le_exp.2 (by nlinarith)
  simp only [add_zero] at hode
  intro A c v
  have hA0 := (hreal 0 h0T).1
  rw [add_zero] at hA0
  exact ⟨hA0, (hreal t htT).1, main_opLe_mono hode.1 hfin, hode.2.trans hfin⟩

/-! ### Measurability of the log Jacobian, (29.8) [eq:P33] -/

private lemma main_meas_int {W : Type*} [MeasurableSpace W] {h : W → ℝ → ℝ}
    (hh : Measurable (Function.uncurry h)) {T : W → ℝ} (hT : Measurable T) :
    Measurable fun w => ∫ s in (0 : ℝ)..T w, h w s := by
  have key : ∀ {E : Set (W × ℝ)}, MeasurableSet E →
      Measurable fun w => ∫ s, E.indicator (Function.uncurry h) (w, s) := fun hE =>
    (hh.indicator hE).stronglyMeasurable.integral_prod_right'.measurable
  have h1 : MeasurableSet {p : W × ℝ | 0 < p.2 ∧ p.2 ≤ T p.1} :=
    (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd (hT.comp measurable_fst))
  have h2 : MeasurableSet {p : W × ℝ | T p.1 < p.2 ∧ p.2 ≤ 0} :=
    (measurableSet_lt (hT.comp measurable_fst) measurable_snd).inter
      (measurableSet_le measurable_snd measurable_const)
  have e : (fun w => ∫ s in (0 : ℝ)..T w, h w s) = fun w =>
      (∫ s, {p : W × ℝ | 0 < p.2 ∧ p.2 ≤ T p.1}.indicator (Function.uncurry h) (w, s)) -
        ∫ s, {p : W × ℝ | T p.1 < p.2 ∧ p.2 ≤ 0}.indicator (Function.uncurry h) (w, s) := by
    funext w
    rw [intervalIntegral, ← integral_indicator measurableSet_Ioc,
      ← integral_indicator measurableSet_Ioc]
    congr 1
  rw [e]
  exact (key h1).sub (key h2)

open Classical in
/-- The log Jacobian (29.8) [eq:P33] of `Θ_y` for `|y| ≤ ε` and a pair with the field in `S`, and
zero otherwise. -/
def main_jac {n : ℕ} {Υ : Type} (ε : ℝ) (S : Υ → Set (Sq n → ℂ))
    (bc : Υ → (Sq n → ℂ) → Sq n → ℂ) (Φ : ℝ → (Sq n → ℝ) × Υ → Sq n → ℝ)
    (τ : ℝ → (Sq n → ℝ) × Υ → ℝ) (y : ℝ) (w : (Sq n → ℝ) × Υ) : ℝ :=
  if |y| ≤ ε ∧ cvec w.1 ∈ S w.2 then
    logJac (reField (bc w.2)) (fun t X => Φ t (X, w.2)) (fun y X => τ y (X, w.2)) y w.1 else 0

private lemma main_cvec_cont {ι : Type*} : Continuous (cvec : (ι → ℝ) → ι → ℂ) := by
  unfold cvec; fun_prop

section Family

variable {n : ℕ} {Υ : Type} [TopologicalSpace Υ] [SecondCountableTopology Υ] [MeasurableSpace Υ]
  [BorelSpace Υ] {S : Υ → Set (Sq n → ℂ)} {bc : Υ → (Sq n → ℂ) → Sq n → ℂ}
  {Φ : ℝ → (Sq n → ℝ) × Υ → Sq n → ℝ} {τ : ℝ → (Sq n → ℝ) × Υ → ℝ}

omit [SecondCountableTopology Υ] [MeasurableSpace Υ] [BorelSpace Υ] in
private lemma main_dom_open (hO : IsOpen {p : (Sq n → ℂ) × Υ | p.1 ∈ S p.2}) :
    IsOpen {w : (Sq n → ℝ) × Υ | cvec w.1 ∈ S w.2} :=
  hO.preimage ((main_cvec_cont.comp continuous_fst).prodMk continuous_snd)

private lemma main_meas_div
    (hbc : Continuous fun p : Υ × (Sq n → ℝ) => reField (bc p.1) p.2) :
    Measurable fun w : (Sq n → ℝ) × Υ => gaussDiv (reField (bc w.2)) w.1 := by
  have hb : Measurable fun w : (Sq n → ℝ) × Υ => reField (bc w.2) w.1 :=
    (hbc.comp continuous_swap).measurable
  unfold gaussDiv
  refine Finset.measurable_sum _ fun i _ => ?_
  have h1 : Measurable fun p : Υ × (Sq n → ℝ) =>
      fderiv ℝ (reField (bc p.1)) p.2 (Pi.single i 1) :=
    measurable_fderiv_apply_const_with_param ℝ (f := fun Y X => reField (bc Y) X) hbc _
  have h2 := (measurable_pi_iff.1 h1 i).comp (measurable_swap (α := Sq n → ℝ) (β := Υ))
  exact h2.sub (((measurable_pi_apply i).comp measurable_fst).mul (measurable_pi_iff.1 hb i))

omit [TopologicalSpace Υ] [SecondCountableTopology Υ] [BorelSpace Υ] in
/-- The derivative of the time along the field, on a measurable set where the time is
differentiable. -/
private lemma main_meas_dir {b : (Sq n → ℝ) × Υ → Sq n → ℝ} (hb : Measurable b)
    (hτm : Measurable fun p : ℝ × ((Sq n → ℝ) × Υ) => τ p.1 p.2)
    {E : Set (ℝ × ((Sq n → ℝ) × Υ))} (hE : MeasurableSet E)
    (hd : ∀ p ∈ E, DifferentiableAt ℝ (fun X => τ p.1 (X, p.2.2)) p.2.1) :
    Measurable (E.indicator fun p => fderiv ℝ (fun X => τ p.1 (X, p.2.2)) p.2.1 (b p.2)) := by
  classical
  have hm : ∀ m : ℕ, Measurable (E.indicator fun p : ℝ × ((Sq n → ℝ) × Υ) =>
      (m : ℝ) * (τ p.1 (p.2.1 + (m : ℝ)⁻¹ • b p.2, p.2.2) - τ p.1 p.2)) := by
    intro m
    have h1 : Measurable fun p : ℝ × ((Sq n → ℝ) × Υ) => p.2.1 + (m : ℝ)⁻¹ • b p.2 :=
      (measurable_fst.comp measurable_snd).add
        ((show Measurable fun p : ℝ × ((Sq n → ℝ) × Υ) => b p.2 from
          hb.comp measurable_snd).const_smul (m : ℝ)⁻¹)
    have h2 : Measurable fun p : ℝ × ((Sq n → ℝ) × Υ) =>
        τ p.1 (p.2.1 + (m : ℝ)⁻¹ • b p.2, p.2.2) :=
      hτm.comp (measurable_fst.prodMk (h1.prodMk (measurable_snd.comp measurable_snd)))
    exact ((h2.sub hτm).const_mul (m : ℝ)).indicator hE
  refine measurable_of_tendsto_metrizable hm (tendsto_pi_nhds.2 fun p => ?_)
  by_cases hp : p ∈ E
  · simp only [Set.indicator_of_mem hp]
    exact ((hd p hp).hasFDerivAt.lim_real (b p.2)).comp tendsto_natCast_atTop_atTop
  · simp only [Set.indicator_of_notMem hp]
    exact tendsto_const_nhds

omit [TopologicalSpace Υ] [SecondCountableTopology Υ] [BorelSpace Υ] in
private lemma main_meas_flowdiv {L : (Sq n → ℝ) × Υ → ℝ} (hL : Measurable L)
    (hΦm : Measurable fun p : ℝ × ((Sq n → ℝ) × Υ) => Φ p.1 p.2)
    (hτm : Measurable fun p : ℝ × ((Sq n → ℝ) × Υ) => τ p.1 p.2) :
    Measurable fun p : ℝ × ((Sq n → ℝ) × Υ) =>
      ∫ s in (0 : ℝ)..τ p.1 p.2, L (Φ s p.2, p.2.2) := by
  have h2 : Measurable fun q : (ℝ × ((Sq n → ℝ) × Υ)) × ℝ => Φ q.2 q.1.2 :=
    hΦm.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst))
  have h3 : Measurable fun q : (ℝ × ((Sq n → ℝ) × Υ)) × ℝ => q.1.2.2 :=
    measurable_snd.comp (measurable_snd.comp measurable_fst)
  exact main_meas_int (W := ℝ × ((Sq n → ℝ) × Υ)) (h := fun p s => L (Φ s p.2, p.2.2))
    (hL.comp (h2.prodMk h3)) hτm

private lemma main_meas_jac {ε : ℝ} (hO : IsOpen {p : (Sq n → ℂ) × Υ | p.1 ∈ S p.2})
    (hbc : Continuous fun p : Υ × (Sq n → ℝ) => reField (bc p.1) p.2)
    (hΦm : Measurable fun p : ℝ × ((Sq n → ℝ) × Υ) => Φ p.1 p.2)
    (hτm : Measurable fun p : ℝ × ((Sq n → ℝ) × Υ) => τ p.1 p.2)
    (hd : ∀ y : ℝ, |y| ≤ ε → ∀ Y, ∀ X ∈ rePts (S Y), DifferentiableAt ℝ (fun X => τ y (X, Y)) X) :
    Measurable fun p : ℝ × ((Sq n → ℝ) × Υ) => main_jac ε S bc Φ τ p.1 p.2 := by
  classical
  obtain ⟨E, hE⟩ : ∃ E : Set (ℝ × ((Sq n → ℝ) × Υ)), ∀ p, p ∈ E ↔
      |p.1| ≤ ε ∧ cvec p.2.1 ∈ S p.2.2 := ⟨{p | |p.1| ≤ ε ∧ cvec p.2.1 ∈ S p.2.2}, fun _ => Iff.rfl⟩
  have hEm : MeasurableSet E := by
    have h : E = {p | |p.1| ≤ ε} ∩ Prod.snd ⁻¹' {w | cvec w.1 ∈ S w.2} := Set.ext hE
    rw [h]
    exact (measurableSet_le (continuous_abs.measurable.comp measurable_fst) measurable_const).inter
      ((main_dom_open hO).measurableSet.preimage measurable_snd)
  have hb : Measurable fun w : (Sq n → ℝ) × Υ => reField (bc w.2) w.1 :=
    (hbc.comp continuous_swap).measurable
  have hF := main_meas_dir hb hτm hEm fun p hp =>
    hd p.1 ((hE p).1 hp).1 p.2.2 p.2.1 ((hE p).1 hp).2
  have hA := main_meas_flowdiv (main_meas_div hbc) hΦm hτm
  have h2 := (hA.add (Real.measurable_log.comp (hF.const_add 1))).indicator hEm
  refine (congrArg Measurable (funext fun p => ?_)).mp h2
  by_cases hp : p ∈ E
  · rw [Set.indicator_of_mem hp, main_jac, ite_eq_left ((hE p).1 hp), logJac]
    simp only [Pi.add_apply, Function.comp_apply]
    rw [Set.indicator_of_mem hp]
  · rw [Set.indicator_of_notMem hp, main_jac, ite_eq_right fun h => hp ((hE p).2 h)]

end Family

/-! ### Real points of a tube -/

section Tube

variable {ι : Type} [Fintype ι]

private lemma main_tube_open (S : Set (ι → ℂ)) (ρ : ℝ) : IsOpen (tube S ρ) := by
  have h : tube S ρ = ⋃ Z₀ ∈ S, {Z | vlen (Z - Z₀) < ρ} := by
    ext Z; simp [tube]
  rw [h]
  refine isOpen_biUnion fun Z₀ _ => isOpen_lt ?_ continuous_const
  unfold vlen
  fun_prop

private lemma main_tube_mono (S : Set (ι → ℂ)) {ρ ρ' : ℝ} (h : ρ ≤ ρ') : tube S ρ ⊆ tube S ρ' :=
  fun _ ⟨Z₀, h0, h1⟩ => ⟨Z₀, h0, h1.trans_le h⟩

private lemma main_tube_self {S : Set (ι → ℂ)} {ρ : ℝ} (h : 0 < ρ) : S ⊆ tube S ρ :=
  fun Z hZ => ⟨Z, hZ, by rw [sub_self, main_vlen_zero]; exact h⟩

private lemma main_tube_near {S : Set (ι → ℂ)} {ρ : ℝ} {X X' : ι → ℝ} (hX : cvec X ∈ S)
    (h : vlen (X' - X) < ρ) : cvec X' ∈ tube S ρ := by
  refine ⟨cvec X, hX, ?_⟩
  have e : cvec X' - cvec X = cvec (X' - X) := by funext i; simp [cvec]
  rwa [e, main_vlen_cvec]

private lemma main_real_point [DecidableEq ι] {Q : ℝ} {S : Set (ι → ℂ)}
    {b : (ι → ℂ) → ι → ℂ} {g : (ι → ℂ) → ℂ} (hF : TubeField Q S b g) {X : ι → ℝ}
    (hX : cvec X ∈ tube S Q⁻¹) : vlen (reField b X) ≤ Q ∧ DifferentiableAt ℝ (reField b) X ∧
      |gaussDiv (reField b) X| ≤ Q := by
  have h1 : HasFDerivAt b (fderiv ℂ b (cvec X)) (cvec X) :=
    (hF.hol.differentiableAt ((main_tube_open S _).mem_nhds hX)).hasFDerivAt
  let J : (ι → ℝ) →L[ℝ] ι → ℂ :=
    ContinuousLinearMap.pi fun i => Complex.ofRealCLM.comp (ContinuousLinearMap.proj i)
  let R : (ι → ℂ) →L[ℝ] ι → ℝ :=
    ContinuousLinearMap.pi fun i => Complex.reCLM.comp (ContinuousLinearMap.proj i)
  have h2 : HasFDerivAt (reField b)
      (R.comp (((fderiv ℂ b (cvec X)).restrictScalars ℝ).comp J)) X :=
    R.hasFDerivAt.comp X ((h1.restrictScalars ℝ).comp X J.hasFDerivAt)
  refine ⟨le_trans ?_ (hF.bound _ hX), h2.differentiableAt, ?_⟩
  · refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => ?_)
    exact pow_le_pow_left₀ (norm_nonneg _) (Complex.abs_re_le_norm _) 2
  have h3 : gaussDiv (reField b) X = (holDiv b (cvec X)).re := by
    rw [gaussDiv, holDiv, h2.fderiv, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have e : J (Pi.single i 1) = Pi.single i 1 := by
      funext j
      by_cases h : j = i
      · subst h; simp [J]
      · simp [J, h]
    have e2 : (R.comp (((fderiv ℂ b (cvec X)).restrictScalars ℝ).comp J)) (Pi.single i 1) i =
        (fderiv ℂ b (cvec X) (J (Pi.single i 1)) i).re := rfl
    rw [e2, e, Complex.sub_re]
    simp [cvec, reField]
  rw [h3]
  exact (Complex.abs_re_le_norm _).trans (hF.bound_div _ hX)

end Tube

/-! ### Real orbits, (29.6) [eq:P31] -/

private lemma main_prob (ι : Type*) [Fintype ι] : IsProbabilityMeasure (stdGauss ι) := by
  unfold stdGauss; infer_instance

/-- A pair with the orbit bound stays in the domain under every real displacement of length at most
`10 R`. -/
private lemma main_room {n : ℕ} {S : Set (Sq n → ℂ)} {u R : ℝ} (hu : 1 ≤ u) (hR : 0 ≤ R)
    {X₀ : Sq n → ℝ} (ho : ((stdGauss (Sq n)).prod (stdGauss (Sq n))) {p | ∃ (α : ℝ) (z : ℂ)
      (v' : Sq n → ℂ), |α| ≤ R ^ 2 ∧ ‖z‖ ≤ R ∧ vlen v' ≤ 10 * R ∧ orbitPt X₀ p.1 p.2 α z v' ∉ S} ≤
        ENNReal.ofReal (Real.exp (-(3 * u ^ 2)))) {X : Sq n → ℝ} (hX : vlen (X - X₀) ≤ 10 * R) :
    X ∈ rePts S := by
  have := main_prob (Sq n)
  by_contra hn
  have huniv : {p : (Sq n → ℝ) × (Sq n → ℝ) | ∃ (α : ℝ) (z : ℂ) (v' : Sq n → ℂ), |α| ≤ R ^ 2 ∧
      ‖z‖ ≤ R ∧ vlen v' ≤ 10 * R ∧ orbitPt X₀ p.1 p.2 α z v' ∉ S} = Set.univ := by
    refine Set.eq_univ_of_forall fun p => ⟨0, 0, cvec (X - X₀), by simpa using sq_nonneg R,
      by simpa using hR, by rwa [main_vlen_cvec], fun h => hn ?_⟩
    have e : orbitPt X₀ p.1 p.2 0 0 (cvec (X - X₀)) = cvec X := by
      funext x; simp [orbitPt, cvec]
    rw [e] at h
    exact h
  rw [huniv, measure_univ, ENNReal.one_le_ofReal] at ho
  have h2 : Real.exp (-(3 * u ^ 2)) < 1 := by
    rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 (by nlinarith)
  linarith

/-- The orbits (29.6) [eq:P31] at real angles: they stay in `S`, and `Θ_y` covers the real points of
`S` from a larger set with displacement at most `R`. -/
private lemma main_orbit_real {n : ℕ} (S : Set (Sq n → ℂ)) (S' : Set (Sq n → ℝ)) {q R ε : ℝ}
    (g : (Sq n → ℝ) → ℝ)
    (Φ : ℝ → (Sq n → ℝ) → Sq n → ℝ) (τ : ℝ → (Sq n → ℝ) → ℝ)
    (h : TimeMove q (rePts S) S' g Φ τ) (X₀ : Sq n → ℝ) {δ : ENNReal}
    (ho : ((stdGauss (Sq n)).prod (stdGauss (Sq n))) {p | ∃ (α : ℝ) (z : ℂ) (v' : Sq n → ℂ),
      |α| ≤ R ^ 2 ∧ ‖z‖ ≤ R ∧ vlen v' ≤ 10 * R ∧ orbitPt X₀ p.1 p.2 α z v' ∉ S} ≤ δ)
    (hε : ε ≤ (2 * q)⁻¹) (hq : 0 ≤ q) (hR : q * ε ≤ R) :
    ((stdGauss (Sq n)).prod (stdGauss (Sq n))) {p | ∃ (α θ : ℝ) (v' : Sq n → ℝ),
      |α| ≤ R ^ 2 ∧ |θ| ≤ R ∧ vlen v' ≤ 9 * R ∧
      let X : Sq n → ℝ := fun x =>
        (X₀ x * Real.cos α + p.1 x * Real.sin α) * Real.cos θ + p.2 x * Real.sin θ + v' x
      ¬ (X ∈ rePts S ∧ ∀ y : ℝ, |y| ≤ ε → ∃ X' ∈ rePts S, Φ (τ y X') X' = X)} ≤ δ := by
  refine le_trans (measure_mono ?_) ho
  rintro p ⟨α, θ, v', hα, hθ, hv, hX⟩
  by_contra hc
  have key : ∀ v : Sq n → ℝ, vlen v ≤ 10 * R → (fun x =>
      (X₀ x * Real.cos α + p.1 x * Real.sin α) * Real.cos θ + p.2 x * Real.sin θ + v x) ∈
        rePts S := by
    intro v hv
    by_contra hn
    refine hc ⟨α, θ, cvec v, hα, by simpa using hθ, by rwa [main_vlen_cvec], ?_⟩
    refine fun hs => hn ?_
    change cvec _ ∈ S
    convert hs using 1
    funext x
    simp [orbitPt, cvec]
  have hR0 : 0 ≤ R := (abs_nonneg θ).trans hθ
  have h0 := key v' (by linarith)
  refine hX ⟨h0, fun y hy => ?_⟩
  obtain ⟨X', hX', he⟩ := h.cover _ h0 y (hy.trans hε)
  refine ⟨X', ?_, he⟩
  have hd := h.disp X' hX' y (hy.trans hε)
  rw [he, main_vlen_comm] at hd
  have h1 := key (v' + (X' - fun x => (X₀ x * Real.cos α + p.1 x * Real.sin α) * Real.cos θ +
    p.2 x * Real.sin θ + v' x)) (by
      refine (main_vlen_add _ _).trans ?_
      have := mul_le_mul_of_nonneg_left hy hq
      linarith)
  convert h1 using 1
  funext x
  simp only [Pi.add_apply, Pi.sub_apply]
  ring

/-! ### Powers of `u` -/

/-- The conditions on the powers of `u` for `Q = u^p`, `q = Q^ℓ` and `C = 2 ℓ p + C₁ + 2`. -/
private lemma main_powers {u p C₁ C : ℝ} {ℓ : ℕ} (hu : 8 ≤ u) (hQ : 2 ≤ u ^ p) (hℓ : 1 ≤ ℓ)
    (hC₁ : 0 < C₁) (hC : C = 2 * (ℓ * p) + C₁ + 2) :
    3 * u ^ (-C) ≤ ((u ^ p) ^ ℓ)⁻¹ ∧ (u ^ p) ^ ℓ * (3 * u ^ (-C)) < (16 * u ^ p)⁻¹ ∧
    (u ^ p) ^ ℓ * u ^ (-C) ≤ u ^ (-C₁) ∧ (u ^ p) ^ ℓ ≤ u ^ C ∧ u ^ p ≤ u ^ C ∧
    u ^ (-(2 * C)) ≤ (2 * (u ^ p) ^ ℓ)⁻¹ ∧
    u ^ (-(2 * C)) + (u ^ p) ^ ℓ * (u ^ (-(2 * C))) ^ 2 ≤ u ^ (-C) ∧
    u ^ (-(2 * C)) ≤ u ^ (-C) := by
  have hu0 : 0 < u := by linarith
  set Q := u ^ p with hQd
  set q := Q ^ ℓ with hq
  set R := u ^ C₁ with hR
  set U := u ^ C with hU
  have hR1 : 1 ≤ R := Real.one_le_rpow (by linarith) hC₁.le
  have hQq : Q ≤ q := le_self_pow₀ (by linarith) (by omega)
  have hUe : U = q ^ 2 * R * u ^ 2 := by
    rw [hU, hC, Real.rpow_add hu0, Real.rpow_add hu0, hq, hQd, ← Real.rpow_natCast (u ^ p) ℓ,
      ← Real.rpow_mul hu0.le, ← Real.rpow_natCast (u ^ (p * ℓ)) 2, ← Real.rpow_mul hu0.le,
      ← Real.rpow_natCast u 2]
    congr 3
    push_cast; ring
  have hq2 : 2 ≤ q := hQ.trans hQq
  have hq0 : 0 < q := by linarith
  have hu2 : 64 ≤ u ^ 2 := by nlinarith
  have hU0 : 0 < U := Real.rpow_pos_of_pos hu0 _
  have e1 : u ^ (-C) = U⁻¹ := Real.rpow_neg hu0.le C
  have e2 : u ^ (-(2 * C)) = (U ^ 2)⁻¹ := by
    rw [Real.rpow_neg hu0.le, hU, ← Real.rpow_natCast (u ^ C) 2, ← Real.rpow_mul hu0.le]
    congr 2; push_cast; ring
  have e3 : u ^ (-C₁) = R⁻¹ := Real.rpow_neg hu0.le C₁
  have hqq : q ≤ q ^ 2 := le_self_pow₀ (by linarith) two_ne_zero
  have g1 : 64 * q ^ 2 * R ≤ U := by
    rw [hUe]
    have : 0 ≤ q ^ 2 * R := by positivity
    nlinarith
  have g2 : 64 * q ^ 2 ≤ U := le_trans (le_mul_of_one_le_right (by positivity) hR1) g1
  have g3 : 64 * q ≤ U := by linarith
  rw [e1, e2, e3]
  have hU1 : 1 ≤ U := by linarith
  have h7 : (U ^ 2)⁻¹ ≤ U⁻¹ := inv_anti₀ hU0 (le_self_pow₀ hU1 two_ne_zero)
  refine ⟨?_, ?_, ?_, by linarith, by linarith, ?_, ?_, h7⟩
  · rw [← div_eq_mul_inv, div_le_iff₀ hU0, inv_mul_eq_div, le_div_iff₀ hq0]; linarith
  · rw [show q * (3 * U⁻¹) = 3 * q / U by ring, ← one_div, div_lt_div_iff₀ hU0 (by positivity)]
    nlinarith
  · rw [← div_eq_mul_inv, div_le_iff₀ hU0, inv_mul_eq_div, le_div_iff₀ (by positivity)]
    nlinarith
  · refine inv_anti₀ (by positivity) ?_
    nlinarith
  · have h8 : q * ((U ^ 2)⁻¹) ^ 2 ≤ U⁻¹ / 2 := by
      have : q * ((U ^ 2)⁻¹) ^ 2 = q / U * (U⁻¹ * (U ^ 2)⁻¹) := by field_simp
      rw [this]
      have h9 : q / U ≤ 1 / 2 := by rw [div_le_div_iff₀ hU0 two_pos]; linarith
      have h10 : (U ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hU1)
      have h11 : 0 ≤ U⁻¹ := by positivity
      calc q / U * (U⁻¹ * (U ^ 2)⁻¹) ≤ 1 / 2 * (U⁻¹ * 1) := by gcongr
        _ = _ := by ring
    have h12 : (U ^ 2)⁻¹ ≤ U⁻¹ / 2 := by
      rw [div_eq_mul_inv, ← mul_inv]
      exact inv_anti₀ (by positivity) (by nlinarith)
    linarith

/-! ### The three parts of Proposition 23 [pr:chart] from the flow and the time change -/

section Parts

variable {n : ℕ} {Υ : Type} [TopologicalSpace Υ] [SecondCountableTopology Υ] [MeasurableSpace Υ]
  [BorelSpace Υ] {S : Υ → Set (Sq n → ℂ)} {bc : Υ → (Sq n → ℂ) → Sq n → ℂ}
  {g : Υ → (Sq n → ℂ) → ℂ} {Φ : ℝ → (Sq n → ℝ) × Υ → Sq n → ℝ} {τ : ℝ → (Sq n → ℝ) × Υ → ℝ}
  {u C C₁ D Q q : ℝ} {o : Sq n}

omit [SecondCountableTopology Υ] [MeasurableSpace Υ] [BorelSpace Υ] [TopologicalSpace Υ] in
/-- The path of a point of the domain for three times the range of times. -/
private lemma main_path {q' : ℝ} (hQ : 2 ≤ Q) (hT : ∀ Y, TubeField Q (S Y) (bc Y) (g Y))
    (hq : 0 ≤ q) (hΦ : ∀ Y, RealFlow q (rePts (S Y)) (rePts (tube (S Y) (4 * Q)⁻¹)) (reField (bc Y))
      fun t X => Φ t (X, Y))
    (h1 : 3 * q' ≤ q⁻¹) (h2 : q * (3 * q') < (16 * Q)⁻¹)
    {w : (Sq n → ℝ) × Υ} (hw : cvec w.1 ∈ S w.2) {t : ℝ} (ht : |t| ≤ 3 * q') :
    cvec (Φ t w) ∈ tube (S w.2) (16 * Q)⁻¹ ∧
      HasDerivAt (fun s => Φ s w) (reField (bc w.2) (Φ t w)) t ∧
      vlen (reField (bc w.2) (Φ t w)) ≤ Q ∧
      DifferentiableAt ℝ (reField (bc w.2)) (Φ t w) ∧
      |gaussDiv (reField (bc w.2)) (Φ t w)| ≤ Q := by
  have hQ0 : 0 < Q := by linarith
  have hw4 : w.1 ∈ rePts (tube (S w.2) (4 * Q)⁻¹) := main_tube_self (by positivity) hw
  have h3 : cvec (Φ t w) ∈ tube (S w.2) (16 * Q)⁻¹ := main_tube_near hw
    (((hΦ w.2).disp w.1 hw4 t (ht.trans h1)).trans_lt
      ((mul_le_mul_of_nonneg_left ht hq).trans_lt h2))
  have h4 : cvec (Φ t w) ∈ tube (S w.2) Q⁻¹ :=
    main_tube_mono _ (inv_anti₀ hQ0 (by linarith)) h3
  obtain ⟨g1, g2, g3⟩ := main_real_point (hT w.2) h4
  exact ⟨h3, (hΦ w.2).deriv w.1 hw4 t (ht.trans h1), g1, g2, g3⟩

/-- The first part of Proposition 23 [pr:chart] from the flow and the time change of
§29.3 [sub:map-3]. -/
private lemma main_map {μ : Measure Υ} {Ret : Set ((Sq n → ℝ) × Υ)} (hu : 1 ≤ u) (hQ : 2 ≤ Q)
    (hq : 0 < q) (hexp : 0 < C₁ ∧ C₁ + 1 ≤ C)
    (h1 : 3 * u ^ (-C) ≤ q⁻¹) (h2 : q * (3 * u ^ (-C)) < (16 * Q)⁻¹)
    (h3 : q * u ^ (-C) ≤ u ^ (-C₁)) (h4 : q ≤ u ^ C) (h5 : Q ≤ u ^ C)
    (h6 : u ^ (-(2 * C)) ≤ (2 * q)⁻¹)
    (h7 : u ^ (-(2 * C)) + q * (u ^ (-(2 * C))) ^ 2 ≤ u ^ (-C))
    (h8 : u ^ (-(2 * C)) ≤ u ^ (-C))
    (hT : ∀ Y, TubeField Q (S Y) (bc Y) (g Y)) (hO : IsOpen {p : (Sq n → ℂ) × Υ | p.1 ∈ S p.2})
    (hbc : Continuous fun p : Υ × (Sq n → ℝ) => reField (bc p.1) p.2)
    (hsupp : ∀ Y X x, ¬ InCenter o x → reField (bc Y) X x = 0)
    (hΦm : Measurable fun p : ℝ × ((Sq n → ℝ) × Υ) => Φ p.1 p.2)
    (hΦ : ∀ Y, RealFlow q (rePts (S Y)) (rePts (tube (S Y) (4 * Q)⁻¹)) (reField (bc Y))
      fun t X => Φ t (X, Y))
    (hτm : Measurable fun p : ℝ × ((Sq n → ℝ) × Υ) => τ p.1 p.2)
    (hτ : ∀ Y, TimeMove q (rePts (S Y)) (rePts (tube (S Y) (8 * Q)⁻¹)) (fun X => (g Y (cvec X)).re)
      (fun t X => Φ t (X, Y)) fun y X => τ y (X, Y))
    (hfd : ∀ Y, ∀ t : ℝ, |t| ≤ q⁻¹ → ∀ A ⊆ rePts (tube (S Y) (4 * Q)⁻¹), MeasurableSet A →
      stdGauss (Sq n) ((fun X => Φ t (X, Y)) '' A) = ∫⁻ X in A, ENNReal.ofReal (Real.exp
        (∫ s in (0 : ℝ)..t, gaussDiv (reField (bc Y)) (Φ s (X, Y)))) ∂stdGauss (Sq n))
    (hmd : ∀ Y, ∀ y : ℝ, |y| ≤ (2 * q)⁻¹ → (∀ X ∈ rePts (tube (S Y) (8 * Q)⁻¹),
        DifferentiableAt ℝ (fun X => τ y (X, Y)) X ∧
        |logJac (reField (bc Y)) (fun t X => Φ t (X, Y)) (fun y X => τ y (X, Y)) y X| ≤ q * |y|) ∧
      ∀ A ⊆ rePts (tube (S Y) (8 * Q)⁻¹), MeasurableSet A →
        stdGauss (Sq n) ((fun X => Φ (τ y (X, Y)) (X, Y)) '' A) = ∫⁻ X in A, ENNReal.ofReal
          (Real.exp (logJac (reField (bc Y)) (fun t X => Φ t (X, Y)) (fun y X => τ y (X, Y)) y X))
            ∂stdGauss (Sq n))
    (hRm : MeasurableSet Ret) (hRs : ∀ w ∈ Ret, cvec w.1 ∈ S w.2)
    (hRd : ((stdGauss (Sq n)).prod μ) Retᶜ ≤ ENNReal.ofReal (u ^ (-D)))
    (hRo : ∀ w ∈ Ret, ((stdGauss (Sq n)).prod (stdGauss (Sq n))) {q |
      ∃ (α : ℝ) (z : ℂ) (v' : Sq n → ℂ), |α| ≤ (u ^ (-C₁)) ^ 2 ∧ ‖z‖ ≤ u ^ (-C₁) ∧
        vlen v' ≤ 10 * u ^ (-C₁) ∧ orbitPt w.1 q.1 q.2 α z v' ∉ S w.2} ≤
      ENNReal.ofReal (Real.exp (-(3 * u ^ 2)))) :
    ChartMap u C C₁ D o μ {w | cvec w.1 ∈ S w.2} Ret (fun w => reField (bc w.2) w.1) Φ τ
      (main_jac (u ^ (-(2 * C))) S bc Φ τ) := by
  have hu0 : 0 < u := by linarith
  have hQ0 : 0 < Q := by linarith
  have hR0 : 0 < u ^ (-C₁) := Real.rpow_pos_of_pos hu0 _
  have hT0 : 0 < u ^ (-C) := Real.rpow_pos_of_pos hu0 _
  have h1' : u ^ (-C) ≤ q⁻¹ := by linarith
  have h13 : ∀ {t : ℝ}, |t| ≤ u ^ (-C) → |t| ≤ 3 * u ^ (-C) := fun h => by linarith
  have h4s : ∀ {Y X}, X ∈ rePts (S Y) → X ∈ rePts (tube (S Y) (4 * Q)⁻¹) := fun h =>
    main_tube_self (by positivity) h
  have h8s : ∀ {Y X}, X ∈ rePts (S Y) → X ∈ rePts (tube (S Y) (8 * Q)⁻¹) := fun h =>
    main_tube_self (by positivity) h
  have hyR : q * u ^ (-(2 * C)) ≤ u ^ (-C₁) := (mul_le_mul_of_nonneg_left h8 hq.le).trans h3
  have hJ : ∀ {y : ℝ} {w : (Sq n → ℝ) × Υ}, |y| ≤ u ^ (-(2 * C)) → cvec w.1 ∈ S w.2 →
      main_jac (u ^ (-(2 * C))) S bc Φ τ y w =
        logJac (reField (bc w.2)) (fun t X => Φ t (X, w.2)) (fun y X => τ y (X, w.2)) y w.1 :=
    fun hy hw => by rw [main_jac, ite_eq_left ⟨hy, hw⟩]
  have hpath := fun (w : (Sq n → ℝ) × Υ) (hw : cvec w.1 ∈ S w.2) (t : ℝ) (ht : |t| ≤ u ^ (-C)) =>
    main_path hQ hT hq.le hΦ h1 h2 hw (h13 ht)
  have hroom : ∀ w ∈ Ret, ∀ X, vlen (X - w.1) ≤ u ^ (-C₁) → cvec X ∈ S w.2 := fun w hw X hX =>
    main_room hu hR0.le (hRo w hw) (hX.trans (by linarith))
  have hprob := main_prob (Sq n)
  refine
    { exponents := hexp
      meas_dom := (main_dom_open hO).measurableSet
      meas_ret := hRm
      ret_sub := hRs
      meas_field := (hbc.comp continuous_swap).measurable
      meas_flow := hΦm
      meas_time := hτm
      meas_jac := main_meas_jac hO hbc hΦm hτm fun y hy Y X hX =>
        ((hmd Y y (hy.trans h6)).1 X (h8s hX)).1
      discard := hRd
      rotate := fun w hw => ?_
      supp := fun w x hx => hsupp _ _ x hx
      start := fun w hw => (hΦ w.2).zero w.1 (h4s hw)
      flow := fun w hw t ht => ?_
      flow_lip := fun w hw s t hs ht => ?_
      flow_group := fun w hw s t hst => (hΦ w.2).group w.1 hw s t (hst.trans h1')
      flow_density := fun t ht Y => ⟨((hΦ Y).inj t (ht.trans h1')).mono fun X hX => h4s hX,
        fun A hA hAm => hfd Y t (ht.trans h1') A (fun X hX => h4s (hA hX)) hAm⟩
      flow_cover := fun w hw t ht => ?_
      time_close := fun w hw y hy => ?_
      move_small := fun w hw y hy => ?_
      move_speed := fun w hw y hy => ?_
      move_density := fun y hy Y => ⟨((hτ Y).inj y (hy.trans h6)).mono fun X hX => h8s hX,
        fun A hA hAm => ?_⟩
      move_cover := fun w hw y hy => ?_
      orbit_real := fun w hw => ?_ }
  · refine le_trans ?_ (hRo w hw)
    set P : Set (Sq n → ℝ) := {W | ∃ α : ℝ, |α| ≤ (u ^ (-C₁)) ^ 2 ∧
      ((fun x => w.1 x * Real.cos α + W x * Real.sin α), w.2) ∉
        {w : (Sq n → ℝ) × Υ | cvec w.1 ∈ S w.2}} with hP
    have e : stdGauss (Sq n) P = ((stdGauss (Sq n)).prod (stdGauss (Sq n))) (P ×ˢ Set.univ) := by
      rw [Measure.prod_prod, measure_univ, mul_one]
    rw [e]
    refine measure_mono ?_
    rintro p ⟨⟨α, hα, hn⟩, -⟩
    refine ⟨α, 0, 0, hα, by simpa using hR0.le, by rw [main_vlen_zero]; positivity, fun h => hn ?_⟩
    have e2 : orbitPt w.1 p.1 p.2 α 0 0 =
        cvec fun x => w.1 x * Real.cos α + p.1 x * Real.sin α := by
      funext x; simp [orbitPt, cvec]
    rw [e2] at h
    exact h
  · obtain ⟨-, g1, g2, g3, g4⟩ := hpath w hw t ht
    exact ⟨g1, g2.trans h5, g3, g4.trans h5⟩
  · exact ((hΦ w.2).lip w.1 (h4s hw) s t (hs.trans h1') (ht.trans h1')).trans
      (mul_le_mul_of_nonneg_right h4 (abs_nonneg _))
  · have ht' : |(-t)| ≤ q⁻¹ := by rw [abs_neg]; exact ht.trans h1'
    refine ⟨Φ (-t) w, hroom w hw _ ?_, ?_⟩
    · refine ((hΦ w.2).disp w.1 (h4s (hRs w hw)) (-t) ht').trans ?_
      rw [abs_neg]
      exact (mul_le_mul_of_nonneg_left ht hq.le).trans h3
    · have h := (hΦ w.2).group w.1 (hRs w hw) (-t) t (by rw [abs_neg]; linarith)
      rw [neg_add_cancel] at h
      exact h.trans ((hΦ w.2).zero w.1 (h4s (hRs w hw)))
  · have h := (hτ w.2).time_close w.1 (h8s hw) y (hy.trans h6)
    have hy2 : y ^ 2 ≤ (u ^ (-(2 * C))) ^ 2 := by
      rw [← sq_abs y]; exact pow_le_pow_left₀ (abs_nonneg y) hy 2
    refine ⟨?_, h.trans (mul_le_mul_of_nonneg_right h4 (sq_nonneg y))⟩
    have h' := abs_add_le (τ y w - y) y
    rw [sub_add_cancel] at h'
    have h9 := mul_le_mul_of_nonneg_left hy2 hq.le
    have h10 : |τ y w - y| ≤ q * y ^ 2 := h
    linarith
  · rw [hJ hy hw]
    exact ⟨((hτ w.2).disp w.1 (h8s hw) y (hy.trans h6)).trans
        (mul_le_mul_of_nonneg_right h4 (abs_nonneg y)),
      ((hmd w.2 y (hy.trans h6)).1 w.1 (h8s hw)).2.trans
        (mul_le_mul_of_nonneg_right h4 (abs_nonneg y))⟩
  · obtain ⟨v, hv, hvl⟩ := (hτ w.2).speed w.1 (h8s hw) y (hy.trans h6)
    exact ⟨v, hv, hvl.trans h4⟩
  · refine ((hmd Y y (hy.trans h6)).2 A (fun X hX => h8s (hA hX)) hAm).trans ?_
    refine setLIntegral_congr_fun hAm fun X hX => ?_
    exact congrArg (fun s => ENNReal.ofReal (Real.exp s)) (hJ (w := (X, Y)) hy (hA hX)).symm
  · obtain ⟨X', hX', he⟩ := (hτ w.2).cover w.1 (hRs w hw) y (hy.trans h6)
    refine ⟨X', hroom w hw X' ?_, he⟩
    have hd := (hτ w.2).disp X' hX' y (hy.trans h6)
    rw [he, main_vlen_comm] at hd
    exact hd.trans ((mul_le_mul_of_nonneg_left hy hq.le).trans hyR)
  · exact main_orbit_real (S w.2) _ _ (fun t X => Φ t (X, w.2)) (fun y X => τ y (X, w.2)) (hτ w.2)
      w.1 (hRo w hw) h6 hq.le hyR

omit [TopologicalSpace Υ] [SecondCountableTopology Υ] [MeasurableSpace Υ] [BorelSpace Υ] in
/-- The second part of Proposition 23 [pr:chart] from the holomorphic inverse of
§29.3 [sub:map-3]. -/
private lemma main_complex {Ret : Set ((Sq n → ℝ) × Υ)} (hu : 0 < u) (hQ : 2 ≤ Q)
    (hq : 1 ≤ q) (h2 : q * (3 * u ^ (-C)) < (16 * Q)⁻¹) (h4 : q ≤ u ^ C) (h5 : Q ≤ u ^ C)
    (hT : ∀ Y, TubeField Q (S Y) (bc Y) (g Y))
    {Ψ : ℝ → Υ → (Sq n → ℂ) → Sq n → ℂ} {Λ : ℝ → Υ → (Sq n → ℂ) → ℂ}
    (hinv : ∀ y : ℝ, |y| ≤ u ^ (-(2 * C)) → ∀ Y,
      DifferentiableOn ℂ (Ψ y Y) (tube (S Y) (16 * Q)⁻¹) ∧
      DifferentiableOn ℂ (Λ y Y) (tube (S Y) (16 * Q)⁻¹) ∧
      (∀ Z ∈ tube (S Y) (16 * Q)⁻¹, vlen (Ψ y Y Z - Z) ≤ q * |y| ∧ ‖Λ y Y Z‖ ≤ q * |y|) ∧
      ∀ X ∈ rePts (S Y), Ψ y Y (cvec (Φ (τ y (X, Y)) (X, Y))) = cvec X ∧
        Λ y Y (cvec (Φ (τ y (X, Y)) (X, Y))) = ((-logJac (reField (bc Y)) (fun t X => Φ t (X, Y))
          (fun y X => τ y (X, Y)) y X : ℝ) : ℂ))
    (hRo : ∀ w ∈ Ret, ((stdGauss (Sq n)).prod (stdGauss (Sq n))) {q |
      ∃ (α : ℝ) (z : ℂ) (v' : Sq n → ℂ), |α| ≤ (u ^ (-C₁)) ^ 2 ∧ ‖z‖ ≤ u ^ (-C₁) ∧
        vlen v' ≤ 10 * u ^ (-C₁) ∧ orbitPt w.1 q.1 q.2 α z v' ∉ S w.2} ≤
      ENNReal.ofReal (Real.exp (-(3 * u ^ 2)))) :
    ChartComplex u C C₁ {w | cvec w.1 ∈ S w.2} Ret (fun w => reField (bc w.2) w.1) Φ τ
      (main_jac (u ^ (-(2 * C))) S bc Φ τ) (fun Y => tube (S Y) (16 * Q)⁻¹) bc Ψ Λ := by
  have hQ0 : 0 < Q := by linarith
  have hT0 : 0 < u ^ (-C) := Real.rpow_pos_of_pos hu _
  have hsub : ∀ Y, tube (S Y) (16 * Q)⁻¹ ⊆ tube (S Y) Q⁻¹ := fun Y =>
    main_tube_mono _ (inv_anti₀ hQ0 (by linarith))
  have hself : ∀ Y, S Y ⊆ tube (S Y) (16 * Q)⁻¹ := fun Y => main_tube_self (by positivity)
  refine
    { isOpen := fun Y => main_tube_open _ _
      ball := fun w hw Z hZ => ⟨cvec w.1, hw, hZ.trans_lt (lt_of_le_of_lt ?_ h2)⟩
      hol := fun Y => (hT Y).hol.mono (hsub Y)
      bound := fun Y Z hZ => ⟨((hT Y).bound Z (hsub Y hZ)).trans h5,
        ((hT Y).bound_div Z (hsub Y hZ)).trans h5⟩
      restrict := fun w hw => ?_
      orbit := fun w hw => le_trans (measure_mono ?_) (hRo w hw)
      hol_inv := fun y hy Y => ⟨(hinv y hy Y).1, (hinv y hy Y).2.1⟩
      inv_small := fun y hy Y Z hZ => ?_
      inv_apply := fun y hy w hw => ?_ }
  · nlinarith
  · funext x
    refine Complex.ext rfl ?_
    simp only [cvec, Complex.ofReal_im]
    exact (hT w.2).real w.1 (hsub _ (hself _ hw)) x
  · rintro p ⟨α, z, v', hα, hz, hv, hn⟩
    exact ⟨α, z, v', hα, hz, hv, fun h => hn (hself _ h)⟩
  · obtain ⟨k1, k2⟩ := (hinv y hy Y).2.2.1 Z hZ
    exact ⟨k1.trans (mul_le_mul_of_nonneg_right h4 (abs_nonneg y)),
      k2.trans (mul_le_mul_of_nonneg_right h4 (abs_nonneg y))⟩
  · rw [main_jac, ite_eq_left ⟨hy, hw⟩]
    exact (hinv y hy w.2).2.2.2 w.1 hw

end Parts

/-! ### Measurability of the field and of `g`, §29.3 [sub:map-3] -/

section Measurable

variable {W : Type*} [MeasurableSpace W]

private lemma main_me_mul {α β γ : Type*} [Fintype β] {A : W → Matrix α β ℂ} {B : W → Matrix β γ ℂ}
    (hA : ∀ i j, Measurable fun p => A p i j) (hB : ∀ i j, Measurable fun p => B p i j) (i : α)
    (j : γ) : Measurable fun p => (A p * B p) i j := by
  simp only [Matrix.mul_apply]
  exact Finset.measurable_sum _ fun k _ => (hA i k).mul (hB k j)

private lemma main_me_det {κ : Type*} [Fintype κ] [DecidableEq κ] {A : W → Matrix κ κ ℂ}
    (hA : ∀ i j, Measurable fun p => A p i j) : Measurable fun p => (A p).det := by
  simp only [Matrix.det_apply']
  exact Finset.measurable_sum _ fun σ _ =>
    (Finset.measurable_prod _ fun i _ => hA (σ i) i).const_mul _

private lemma main_me_inv {κ : Type*} [Fintype κ] [DecidableEq κ] {A : W → Matrix κ κ ℂ}
    (hA : ∀ i j, Measurable fun p => A p i j) (i j : κ) : Measurable fun p => (A p)⁻¹ i j := by
  simp only [inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul, adjugate_apply]
  refine (main_me_det hA).inv.mul (main_me_det fun a b => ?_)
  simp only [updateRow_apply]
  split_ifs
  · exact measurable_const
  · exact hA a b

private lemma main_me_symbol (M d : ℝ) {n : ℕ} {Z : W → Sq n → ℂ}
    (hZ : ∀ x, Measurable fun p => Z p x) (x z : Sq n) : Measurable fun p =>
      (Matrix.diagonal fun x => ((d : ℝ) : ℂ) + Z p x / ((Real.sqrt M : ℝ) : ℂ)) x z := by
  by_cases h : x = z
  · subst h
    simp only [Matrix.diagonal_apply_eq]
    exact ((hZ x).div_const _).const_add _
  · simp [h]

private lemma main_me_obs (M d : ℝ) {n : ℕ} (o : Sq n) {Z : W → Sq n → ℂ}
    (hZ : ∀ x, Measurable fun p => Z p x) : Measurable fun p => chartObs M d o (Z p) := by
  refine main_me_inv (A := fun p => chartPencil M d n (Z p)) (fun x z => ?_) o o
  simp only [chartPencil, Matrix.sub_apply]
  exact (main_me_symbol M d hZ x z).const_sub _

private lemma main_me_field (M d : ℝ) {n r : ℕ} (o : Sq n) (k : ℕ) (η : ℝ) {Z : W → Sq n → ℂ}
    {Y : W → Bd n × Fin r → ℝ} (hZ : ∀ x, Measurable fun p => Z p x)
    (hY : ∀ e, Measurable fun p => Y p e) :
    Measurable fun p => chartFieldC M d o k η (Y p) (Z p) := by
  have hY' : ∀ e j, Measurable fun p => ((sketchMat (Y p)).map fun t => (t : ℂ)) e j :=
    fun e j => Complex.measurable_ofReal.comp (hY (e, j))
  have hpow : ∀ (j : ℕ) (x z : Sq n), Measurable fun p => (((dirKin ℂ n)⁻¹ *
      Matrix.diagonal fun x => ((d : ℝ) : ℂ) + Z p x / ((Real.sqrt M : ℝ) : ℂ)) ^ j) x z := by
    intro j
    induction j with
    | zero => intro x z; simp
    | succ j ih =>
      intro x z
      simp only [pow_succ]
      exact main_me_mul ih (main_me_mul (A := fun _ => (dirKin ℂ n)⁻¹)
        (fun i j => measurable_const) (main_me_symbol M d hZ)) x z
  have hN : ∀ x z, Measurable fun p => neumann M d n k (Z p) x z := by
    intro x z
    simp only [neumann, Matrix.sum_apply]
    exact Finset.measurable_sum _ fun j _ => main_me_mul (B := fun _ => (dirKin ℂ n)⁻¹) (hpow j)
      (fun i j => measurable_const) x z
  have hF : ∀ x j, Measurable fun p =>
      (neumann M d n k (Z p) * bdry ℂ n * (sketchMat (Y p)).map fun t => (t : ℂ)) x j :=
    main_me_mul (main_me_mul (B := fun _ => bdry ℂ n) hN fun i j => measurable_const) hY'
  have hJ : ∀ x q, Measurable fun p =>
      prodCols o (neumann M d n k (Z p)) ((sketchMat (Y p)).map fun t => (t : ℂ)) x q := by
    rintro x ⟨q, j⟩
    by_cases h : InCenter o x
    · simp only [prodCols, Matrix.of_apply, ite_eq_left h]
      refine Measurable.mul ?_ (hF x j)
      cases q with
      | none => exact hN x o
      | some i => exact hF x i
    · simpa only [prodCols, Matrix.of_apply, ite_eq_right h] using measurable_const
  refine measurable_pi_iff.2 fun x => ?_
  simp only [chartFieldC, chartField, chartDir, ridgeProj]
  refine Measurable.const_mul (main_me_mul (main_me_mul hJ (main_me_inv fun i j => ?_))
    (B := fun p => (prodCols o (neumann M d n k (Z p))
      ((sketchMat (Y p)).map fun t => (t : ℂ)))ᵀ) (fun i j => hJ j i) x o) _
  simp only [Matrix.add_apply]
  exact (main_me_mul (A := fun p => (prodCols o (neumann M d n k (Z p))
    ((sketchMat (Y p)).map fun t => (t : ℂ)))ᵀ) (fun i j => hJ j i) hJ i j).add_const _

end Measurable

/-- The real field is continuous in the pair (sketch, field): the ridge matrix is invertible at
every real pair. -/
private lemma main_field_cont (M d : ℝ) {n r : ℕ} (o : Sq n) (k : ℕ) {η : ℝ} (hη : 0 < η) :
    Continuous fun p : (Bd n × Fin r → ℝ) × (Sq n → ℝ) =>
      reField (chartFieldC M d o k η p.1) p.2 := by
  simp only [main_reField]
  have hY : Continuous fun p : (Bd n × Fin r → ℝ) × (Sq n → ℝ) => sketchMat p.1 :=
    continuous_matrix fun e j => by simp only [sketchMat, Matrix.of_apply]; fun_prop
  have hN : Continuous fun p : (Bd n × Fin r → ℝ) × (Sq n → ℝ) => neumann M d n k p.2 := by
    unfold neumann
    refine continuous_finsetSum _ fun j _ => Continuous.matrix_mul (Continuous.pow ?_ j)
      continuous_const
    refine continuous_const.matrix_mul (Continuous.matrix_diagonal ?_)
    fun_prop
  have hF := (hN.matrix_mul (continuous_const (y := bdry ℝ n))).matrix_mul hY
  have hJ : Continuous fun p : (Bd n × Fin r → ℝ) × (Sq n → ℝ) =>
      prodCols o (neumann M d n k p.2) (sketchMat p.1) := by
    refine continuous_matrix fun x q => ?_
    obtain ⟨q, j⟩ := q
    simp only [prodCols, Matrix.of_apply]
    split_ifs
    · refine Continuous.mul ?_ (hF.matrix_elem x j)
      cases q with
      | none => exact hN.matrix_elem x o
      | some i => exact hF.matrix_elem x i
    · exact continuous_const
  have hK : Continuous fun p : (Bd n × Fin r → ℝ) × (Sq n → ℝ) =>
      ((prodCols o (neumann M d n k p.2) (sketchMat p.1))ᵀ *
        prodCols o (neumann M d n k p.2) (sketchMat p.1) + (η ^ 2) • (1 : Matrix _ _ ℝ))⁻¹ := by
    refine continuous_iff_continuousAt.2 fun p => ?_
    have h1 := ((ridgeProj_bounds hη (prodCols o (neumann M d n k p.2) (sketchMat p.1))).1).ne_zero
    refine ContinuousAt.comp (g := Inv.inv) (continuousAt_matrix_inv _ ?_)
      (((hJ.matrix_transpose.matrix_mul hJ).add continuous_const).continuousAt)
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ h1
  have hP := (hJ.matrix_mul hK).matrix_mul hJ.matrix_transpose
  refine continuous_pi fun x => ?_
  exact continuous_const.mul (hP.matrix_elem x o)

/-- The third part of Proposition 23 [pr:chart] from the flow, the time change and the response
along a path. -/
private lemma main_fine {n r : ℕ} {u C a₀ Cp M d Q q η : ℝ} {k : ℕ} {o : Sq n}
    {S : (Bd n × Fin r → ℝ) → Set (Sq n → ℂ)} {Sk : Set ((Sq n → ℝ) × (Bd n × Fin r → ℝ))}
    {Φ : ℝ → (Sq n → ℝ) × (Bd n × Fin r → ℝ) → Sq n → ℝ}
    {τ : ℝ → (Sq n → ℝ) × (Bd n × Fin r → ℝ) → ℝ} (hu : 0 < u) (hQ : 2 ≤ Q) (hq : 0 < q)
    (h1 : 3 * u ^ (-C) ≤ q⁻¹) (h2 : q * (3 * u ^ (-C)) < (16 * Q)⁻¹) (h5 : Q ≤ u ^ C)
    (h6 : u ^ (-(2 * C)) ≤ (2 * q)⁻¹)
    (h7 : u ^ (-(2 * C)) + q * (u ^ (-(2 * C))) ^ 2 ≤ u ^ (-C))
    (hT : ∀ Y, TubeField Q (S Y) (chartFieldC M d o k η Y) (chartObs M d o))
    (hF : ∀ Y, ∀ Z ∈ tube (S Y) Q⁻¹, FormLe M d n Z (1 / 2))
    (hΦ : ∀ Y, RealFlow q (rePts (S Y)) (rePts (tube (S Y) (4 * Q)⁻¹))
      (reField (chartFieldC M d o k η Y)) fun t X => Φ t (X, Y))
    (hτ : ∀ Y, TimeMove q (rePts (S Y)) (rePts (tube (S Y) (8 * Q)⁻¹))
      (fun X => (chartObs M d o (cvec X)).re) (fun t X => Φ t (X, Y)) fun y X => τ y (X, Y))
    (hSm : MeasurableSet Sk)
    (hSp : ((stdGauss (Sq n)).prod (stdGauss (Bd n × Fin r))) Skᶜ ≤
      ENNReal.ofReal (Cp * Real.exp (-(accA a₀ * u))))
    (hSk : ∀ w ∈ Sk, SketchOK (2 * Real.exp (2 * accA a₀ * u)) (Real.exp (-(5 * accA a₀ * u)))
      (centerCols o (chartPencil M d n w.1)⁻¹) (sketchMat w.2))
    (hpr : ∀ (Y : Matrix (Bd n) (Fin r) ℝ) (γ : ℝ → Sq n → ℝ),
      (∀ t : ℝ, |t| ≤ 3 * u ^ (-C) → FormLe M d n (cvec (γ t)) (1 / 2) ∧
        HasDerivAt γ (chartField M d o k η Y (γ t)) t ∧
        vlen (chartField M d o k η Y (γ t)) ≤ u ^ C) →
      SketchOK (2 * Real.exp (2 * accA a₀ * u)) (Real.exp (-(5 * accA a₀ * u)))
        (centerCols o (chartPencil M d n (γ 0))⁻¹) Y →
      ∀ s t : ℝ, |s| ≤ u ^ (-C) → |s + t| ≤ u ^ (-C) →
      let A := fun r => chartPencil M d n (γ r)
      let c := pathC fun r => (A (s + r))⁻¹ o o
      let v := schurV (bdry ℝ n) (A s) o
      IsUnit (A s).det ∧ IsUnit (A (s + t)).det ∧
        OpLe (schurS (bdry ℝ n) (A (s + t)) - (schurS (bdry ℝ n) (A s) -
          (∫ r in (0 : ℝ)..t, c r ^ 2) • vecMulVec v v)) (Real.exp (-(a₀ * u))) ∧
        vlen (schurV (bdry ℝ n) (A (s + t)) o - c t • v) ≤ Real.exp (-(a₀ * u))) :
    ChartFine u C a₀ Cp M d o (stdGauss (Bd n × Fin r)) {w | cvec w.1 ∈ S w.2} Sk Φ τ
      fun Y => tube (S Y) (16 * Q)⁻¹ := by
  have hQ0 : 0 < Q := by linarith
  have hT0 : 0 < u ^ (-C) := Real.rpow_pos_of_pos hu _
  have hsub : ∀ Y, tube (S Y) (16 * Q)⁻¹ ⊆ tube (S Y) Q⁻¹ := fun Y =>
    main_tube_mono _ (inv_anti₀ hQ0 (by linarith))
  have hpath := fun (w : (Sq n → ℝ) × (Bd n × Fin r → ℝ)) (hw : cvec w.1 ∈ S w.2) (t : ℝ)
    (ht : |t| ≤ 3 * u ^ (-C)) => main_path hQ hT hq.le hΦ h1 h2 hw ht
  have hstart : ∀ w : (Sq n → ℝ) × (Bd n × Fin r → ℝ), cvec w.1 ∈ S w.2 → Φ 0 w = w.1 :=
    fun w hw => (hΦ w.2).zero w.1 (main_tube_self (by positivity) hw)
  have h8s : ∀ w : (Sq n → ℝ) × (Bd n × Fin r → ℝ), cvec w.1 ∈ S w.2 →
      w.1 ∈ rePts (tube (S w.2) (8 * Q)⁻¹) := fun w hw => main_tube_self (by positivity) hw
  have htime : ∀ w : (Sq n → ℝ) × (Bd n × Fin r → ℝ), cvec w.1 ∈ S w.2 → ∀ y : ℝ,
      |y| ≤ u ^ (-(2 * C)) → 1 + y * (chartPencil M d n w.1)⁻¹ o o ≠ 0 ∧
      ∫ t in (0 : ℝ)..τ y w, pathC (fun s => (chartPencil M d n (Φ s w))⁻¹ o o) t ^ 2 =
        y / (1 + y * (chartPencil M d n w.1)⁻¹ o o) := by
    intro w hw y hy
    have h := (hτ w.2).time_eq w.1 (h8s w hw) y (hy.trans h6)
    simp only [main_reObs] at h
    exact h
  have hresp := fun (w : (Sq n → ℝ) × (Bd n × Fin r → ℝ)) (hw : cvec w.1 ∈ S w.2) (hs : w ∈ Sk) =>
    hpr (sketchMat w.2) (fun t => Φ t w) (fun t ht => by
      obtain ⟨g1, g2, g3, -⟩ := hpath w hw t ht
      rw [main_reField] at g2 g3
      exact ⟨hF _ _ (hsub _ g1), g2, g3.trans h5⟩) (by rw [hstart w hw]; exact hSk w hs)
  refine
    { form := fun Y Z hZ => hF Y Z (hsub Y hZ)
      stay := fun w hw t ht => (hpath w hw t (by linarith)).1
      meas_test := hSm
      test_prob := hSp
      time_eq := htime
      response := fun w hw s t hs hst => ?_
      exterior := fun w hw y hy => ?_ }
  · exact (hresp w hw.1 hw.2 s t hs hst).2.2
  · have hτy : |τ y w| ≤ u ^ (-C) := by
      have h : |τ y w - y| ≤ q * y ^ 2 := (hτ w.2).time_close w.1 (h8s w hw.1) y (hy.trans h6)
      have hy2 : y ^ 2 ≤ (u ^ (-(2 * C))) ^ 2 := by
        rw [← sq_abs y]; exact pow_le_pow_left₀ (abs_nonneg y) hy 2
      have h' := abs_add_le (τ y w - y) y
      rw [sub_add_cancel] at h'
      have h9 := mul_le_mul_of_nonneg_left hy2 hq.le
      linarith
    have h := hresp w hw.1 hw.2 0 (τ y w) (by rw [abs_zero]; exact hT0.le) (by rwa [zero_add])
    simp only [zero_add, hstart w hw.1] at h
    obtain ⟨k1, k2, k3, -⟩ := h
    obtain ⟨t1, t2⟩ := htime w hw.1 y hy
    obtain ⟨r1, r2⟩ := schur_rank_one (chartPencil M d n w.1) (bdry ℝ n) o
      (main_pencil_symm M d n w.1) k1 t1
    rw [t2, ← r2] at k3
    exact ⟨k2, r1, k3⟩

/-- Proposition 23 [pr:chart] on the fine lattice. The order of the constants: the accuracy `a₀`,
the power `B`, the discard exponent `D`, then the others. The sketch is a standard Gaussian matrix
with `4 n` rows and `r` columns, independent of the field. -/
theorem pr_chart (a₀ : ℝ) (ha : 1 < a₀) : ∃ B₁ : ℝ, ∀ B D : ℝ, B₁ ≤ B → 0 < D →
    ∃ C C₁ Cr Cp u₀ : ℝ, 0 < Cr ∧ ∀ (u M d : ℝ) (N n r : ℕ), ChartPar B Cr u₀ u M d N n r →
    ∀ o : Sq n, IsCenter o →
    let μ : Measure (Bd n × Fin r → ℝ) := stdGauss (Bd n × Fin r)
    ∃ (Dom Ret Sk : Set ((Sq n → ℝ) × (Bd n × Fin r → ℝ)))
      (b : (Sq n → ℝ) × (Bd n × Fin r → ℝ) → Sq n → ℝ)
      (Φ : ℝ → (Sq n → ℝ) × (Bd n × Fin r → ℝ) → Sq n → ℝ)
      (τ J : ℝ → (Sq n → ℝ) × (Bd n × Fin r → ℝ) → ℝ) (DomC : (Bd n × Fin r → ℝ) → Set (Sq n → ℂ))
      (bC : (Bd n × Fin r → ℝ) → (Sq n → ℂ) → Sq n → ℂ)
      (Ψ : ℝ → (Bd n × Fin r → ℝ) → (Sq n → ℂ) → Sq n → ℂ)
      (Λ : ℝ → (Bd n × Fin r → ℝ) → (Sq n → ℂ) → ℂ),
      ChartMap u C C₁ D o μ Dom Ret b Φ τ J ∧
        ChartComplex u C C₁ Dom Ret b Φ τ J DomC bC Ψ Λ ∧
        ChartFine u C a₀ Cp M d o μ Dom Sk Φ τ DomC := by
  obtain ⟨Cn₁, hpath⟩ := path_response a₀ ha
  obtain ⟨Cn₂, B₂, hdom⟩ := domain_exists a₀ ha
  obtain ⟨Cr, B₃, hCr, htest⟩ := test_exists a₀ ha
  obtain ⟨ℓ₁, hfe⟩ := flow_exists
  obtain ⟨ℓ₂, hfd⟩ := flow_density
  obtain ⟨ℓ₃, hme⟩ := move_exists
  obtain ⟨ℓ₄, hmd⟩ := move_density
  obtain ⟨ℓ₅, hmi⟩ := move_inverse
  set Cn := max Cn₁ Cn₂ with hCn
  refine ⟨max (max B₂ B₃) 0, fun B D hB hD => ?_⟩
  simp only [max_le_iff] at hB
  obtain ⟨⟨hB2, hB3⟩, hB0⟩ := hB
  obtain ⟨p, C₁, u₁, hp, hC₁, hdom⟩ := hdom Cn B Cr D (le_max_right _ _) hB2 hD
  obtain ⟨Cp, u₂, htest⟩ := htest Cr B le_rfl hB3
  obtain ⟨ℓ, l0, l1, l2, l3, l4, l5⟩ :
      ∃ ℓ : ℕ, 1 ≤ ℓ ∧ ℓ₁ ≤ ℓ ∧ ℓ₂ ≤ ℓ ∧ ℓ₃ ≤ ℓ ∧ ℓ₄ ≤ ℓ ∧ ℓ₅ ≤ ℓ :=
    ⟨1 + ℓ₁ + ℓ₂ + ℓ₃ + ℓ₄ + ℓ₅, by omega, by omega, by omega, by omega, by omega, by omega⟩
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = 2 * (ℓ * p) + C₁ + 2 := ⟨_, rfl⟩
  have hlp : 0 ≤ (ℓ : ℝ) * p := by positivity
  obtain ⟨u₃, hpath⟩ := hpath Cn B Cr C (le_max_left _ _) hB0 (by linarith)
  refine ⟨C, C₁, Cr, Cp, max (max u₁ u₂) (max u₃ (max 8 (2 ^ (1 / p)))), hCr,
    fun u M d N n r hP o ho => ?_⟩
  have hL := hP.large
  simp only [max_le_iff] at hL
  obtain ⟨⟨hu1, hu2⟩, hu3, hu8, hup⟩ := hL
  have hu : 0 < u := by linarith
  have hQ : 2 ≤ u ^ p := by
    have h := Real.rpow_le_rpow (by positivity) hup hp.le
    rwa [← Real.rpow_mul zero_le_two, one_div_mul_cancel hp.ne', Real.rpow_one] at h
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8⟩ := main_powers hu8 hQ l0 hC₁ hC
  obtain ⟨S, Ret, hO, hRm, hRs, hRd, hT, hF, hRo⟩ := hdom u M d N n r { hP with large := hu1 } o ho
  obtain ⟨Sk, hSm, hSp, hSk⟩ := htest u M d N n r { hP with large := hu2 } o ho
  have hpr := hpath u M d N n r { hP with large := hu3 } o
  have hη : 0 < ridgeEta a₀ u := Real.exp_pos _
  set k := ⌈Cn * u⌉₊
  set η := ridgeEta a₀ u
  set Q := u ^ p with hQd
  have hq : 1 ≤ Q ^ ℓ := one_le_pow₀ (by linarith)
  have hZm : ∀ x, Measurable fun p : (Sq n → ℂ) × (Bd n × Fin r → ℝ) => p.1 x := fun x =>
    (measurable_pi_apply x).comp measurable_fst
  have hYm : ∀ e, Measurable fun p : (Sq n → ℂ) × (Bd n × Fin r → ℝ) => p.2 e := fun e =>
    (measurable_pi_apply e).comp measurable_snd
  obtain ⟨Φ, hΦm, hΦ⟩ := hfe ℓ l1 (Sq n) (Bd n × Fin r → ℝ) Q hQ S (chartFieldC M d o k η)
    (fun _ => chartObs M d o) hT hO (main_me_field M d o k η hZm hYm)
  obtain ⟨τ, hτm, hτ⟩ := hme ℓ l3 (Sq n) (Bd n × Fin r → ℝ) Q hQ S (chartFieldC M d o k η)
    (fun _ => chartObs M d o) hT hO (main_me_obs M d o hZm) Φ hΦm hΦ
  have hinv := fun (y : ℝ) (Y : Bd n × Fin r → ℝ) (hy : |y| ≤ u ^ (-(2 * C))) =>
    hmi ℓ l5 (Sq n) Q hQ (S Y) _ _ (hT Y) _ (hΦ Y) _ (hτ Y) y (hy.trans n6)
  choose! Ψ Λ hinv using hinv
  refine ⟨{w | cvec w.1 ∈ S w.2}, Ret, Sk, fun w => reField (chartFieldC M d o k η w.2) w.1, Φ, τ,
    main_jac (u ^ (-(2 * C))) S (chartFieldC M d o k η) Φ τ, fun Y => tube (S Y) (16 * Q)⁻¹,
    chartFieldC M d o k η, Ψ, Λ, ?_, ?_, ?_⟩
  · refine main_map (by linarith) hQ (by linarith) ⟨hC₁, by linarith⟩ n1 n2 n3 n4 n5 n6 n7 n8 hT hO
      (main_field_cont M d o k hη) (fun Y X x hx => ?_) hΦm hΦ hτm hτ
      (fun Y t ht A hA hAm => (hfd ℓ l2 (Sq n) Q hQ (S Y) _ _ (hT Y) _ (hΦ Y) t ht A hA hAm).2)
      (fun Y y hy => ?_) hRm hRs hRd hRo
    · rw [main_reField]; exact main_field_supp M d o k η _ X hx
    · obtain ⟨g1, g2⟩ := hmd ℓ l4 (Sq n) Q hQ (S Y) _ _ (hT Y) _ (hΦ Y) _ (hτ Y) y hy
      exact ⟨fun X hX => ⟨(g1 X hX).1, (g1 X hX).2.2⟩, g2⟩
  · exact main_complex hu hQ hq n2 n4 n5 hT (fun y hy Y => hinv y Y hy) hRo
  · exact main_fine hu hQ (by linarith) n1 n2 n5 n6 n7 hT hF hΦ hτ hSm hSp
      (fun w hw => (hSk w hw).2) hpr

end AndersonEdge.Chart
