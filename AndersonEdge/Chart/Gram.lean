module

public import AndersonEdge.Chart.Green
public import AndersonEdge.Form.Gauss
public import Mathlib.Analysis.Complex.Isometry
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# The simultaneous Gaussian test, §28.3

The Fourier coefficients of the field, the number of rows, the fluctuation of the averaged products
of two columns, and the lower bound of the Gram matrix for all coefficients at once.
-/

@[expose] public section

open MeasureTheory Anderson2D.Grid

noncomputable section

namespace AndersonEdge.Chart

/-- The lower bound of §28.3 [sub:signal-3] at the field `X`, for all coefficients of a family on
the low frequencies and of a profile. -/
def GramGood {N : ℕ} [NeZero N] (cA A B u : ℝ) (X : Site N → ℝ) : Prop :=
  let δ := parMesh u B N
  ∀ (c : Site N → ℤ → ℂ) (q : ℤ → ℂ), (∀ κ ∉ lowSet N u B, ∀ l, c κ l = 0) →
    cA * (annulus N u δ).card * (1 + u) ^ (-(1 / 2) : ℝ) *
        ((∑ κ, coefSq (parDeg A u) (c κ)) + coefSq (parDeg A u) q) ≤
      ∑ κ ∈ annulus N u δ, ‖rowRead δ u B (parDeg A u) X c q κ‖ ^ 2

/-! ### Characters and Gaussian moments -/

open Anderson2D.Fourier in
/-- The characters of the grid are orthogonal, §28.3 [sub:signal-3]. -/
private lemma gram_phase_orth {N : ℕ} [NeZero N] (κ μ : Site N) :
    ∑ x, phase N κ x * star (phase N μ x) = if κ = μ then (N : ℂ) ^ 2 else 0 := by
  have h : ∀ x, phase N κ x * star (phase N μ x) = phase N (κ - μ) x := fun x => by
    have h : ∀ a b c : ZMod N, (ZMod.stdAddChar ((a - b) * c) : ℂ) =
        ZMod.stdAddChar (a * c) * star (ZMod.stdAddChar (b * c) : ℂ) := fun a b c => by
      rw [Complex.star_def, ← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul]
      congr 1
      ring
    simp only [phase, star_mul', Prod.fst_sub, Prod.snd_sub, h]
    ring
  simp only [h, phase_sum, sub_eq_zero]

open Anderson2D.Fourier in
private lemma gram_norm_phase {N : ℕ} [NeZero N] (κ x : Site N) : ‖phase N κ x‖ = 1 := by
  simp [phase]

/-- The coefficient of `X_x` in `dft X p`. -/
private lemma gram_dft {N : ℕ} [NeZero N] (X : Site N → ℝ) (p : Plane) :
    dft X p = ∑ x, (X x : ℂ) *
      ((N : ℂ)⁻¹ * star (Anderson2D.Fourier.phase N (toSite p) x)) := by
  rw [dft, Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => by ring

private lemma gram_dft_mul {N : ℕ} [NeZero N] (X : Site N → ℝ) (p p' : Plane) :
    star (dft X p) * dft X p' = ∑ x, ∑ y, ((X x * X y : ℝ) : ℂ) *
      (((N : ℂ) ^ 2)⁻¹ * (Anderson2D.Fourier.phase N (toSite p) x *
        star (Anderson2D.Fourier.phase N (toSite p') y))) := by
  rw [gram_dft, gram_dft, star_sum, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  simp only [star_mul', star_star, star_inv₀, star_natCast,
    show star (X x : ℂ) = X x from Complex.conj_ofReal _]
  push_cast
  ring

/-- The mean of the product of two Fourier coefficients. -/
private lemma gram_trace {N : ℕ} [NeZero N] (κ μ : Site N) :
    ∑ x, ((N : ℂ) ^ 2)⁻¹ * (Anderson2D.Fourier.phase N κ x *
        star (Anderson2D.Fourier.phase N μ x)) = if κ = μ then 1 else 0 := by
  have hN : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  rw [← Finset.mul_sum, gram_phase_orth]
  split_ifs
  · exact inv_mul_cancel₀ (pow_ne_zero _ hN)
  · simp

/-! ### Tails of linear and quadratic forms with complex coefficients -/

private lemma gram_exp_half : Real.exp (1 / 2) ≤ 2 ∧ Real.exp (1 / 8) ≤ 2 := by
  have h : Real.exp (1 / 2) ≤ 2 := by
    refine le_of_pow_le_pow_left₀ two_ne_zero zero_le_two ?_
    rw [← Real.exp_natCast_mul]
    have := Real.exp_one_lt_d9
    norm_num at this ⊢
    linarith
  exact ⟨h, (Real.exp_le_exp.2 (by norm_num)).trans h⟩

private lemma gram_quad_real {ι : Type*} [Fintype ι] [DecidableEq ι] (M : ι → ι → ℝ) {σ s : ℝ}
    (hσ : 0 ≤ σ) (hs : 0 ≤ s) (hM : ∑ x, ∑ y, M x y ^ 2 ≤ σ ^ 2) :
    stdGauss ι {X | 4 * s * σ < |∑ x, ∑ y, M x y * (X x * X y - if x = y then 1 else 0)|} ≤
      ENNReal.ofReal (4 * Real.exp (-s)) := by
  set A : Matrix ι ι ℝ := Matrix.of fun x y => (M x y + M y x) / 2 with hA
  have hsymm : A.IsSymm := by
    ext x y
    simp only [hA, Matrix.transpose_apply, Matrix.of_apply]
    ring
  have hswap : ∀ f : ι → ι → ℝ, ∑ x, ∑ y, f y x = ∑ x, ∑ y, f x y := fun f => Finset.sum_comm
  have hval : ∀ X : ι → ℝ, gaussChaos A X =
      ∑ x, ∑ y, M x y * (X x * X y - if x = y then 1 else 0) := by
    intro X
    have h1 := hswap fun x y => M x y * (X x * X y - if x = y then 1 else 0)
    have h2 : gaussChaos A X =
        ((∑ x, ∑ y, M x y * (X x * X y - if x = y then 1 else 0)) +
          ∑ x, ∑ y, M y x * (X y * X x - if y = x then 1 else 0)) / 2 := by
      rw [gaussChaos, ← Finset.sum_add_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.sum_add_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun y _ => ?_
      simp only [hA, Matrix.of_apply, eq_comm (a := y) (b := x)]
      ring
    rw [h2, h1]
    ring
  have hHS : matrixHS A ≤ σ := by
    refine Real.sqrt_le_iff.2 ⟨hσ, le_trans ?_ hM⟩
    have h1 := hswap fun x y => M x y ^ 2
    have h2 : ∑ x, ∑ y, A x y ^ 2 ≤
        ((∑ x, ∑ y, M x y ^ 2) + ∑ x, ∑ y, M y x ^ 2) / 2 := by
      rw [← Finset.sum_add_distrib, Finset.sum_div]
      refine Finset.sum_le_sum fun x _ => ?_
      rw [← Finset.sum_add_distrib, Finset.sum_div]
      refine Finset.sum_le_sum fun y _ => ?_
      simp only [hA, Matrix.of_apply]
      nlinarith [sq_nonneg (M x y - M y x)]
    linarith
  refine le_trans (measure_mono fun X hX => ?_) ((gaussChaos_tail_le hsymm (4 * s)).trans
    (ENNReal.ofReal_le_ofReal ?_))
  · rw [Set.mem_ofPred_eq, hval]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hHS (by positivity)) hX
  · rw [mul_div_cancel_left₀ _ (by norm_num : (4 : ℝ) ≠ 0)]
    have := gram_exp_half.2
    gcongr
    linarith

private lemma gram_lin_real {ι : Type*} [Fintype ι] (b : ι → ℝ) {σ s : ℝ}
    (hσ : 0 < σ) (hb : ∑ x, b x ^ 2 ≤ σ ^ 2) :
    stdGauss ι {X | s * σ < |∑ x, X x * b x|} ≤ ENNReal.ofReal (4 * Real.exp (-s)) := by
  have hprob : IsProbabilityMeasure (stdGauss ι) := by unfold stdGauss; infer_instance
  -- one side
  have hone : ∀ b : ι → ℝ, ∑ x, b x ^ 2 ≤ σ ^ 2 →
      stdGauss ι {X | s * σ < ∑ x, X x * b x} ≤ ENNReal.ofReal (2 * Real.exp (-s)) := by
    intro b hb
    have hlip : ∀ x y : ι → ℝ, |(∑ i, x i * b i) - ∑ i, y i * b i| ≤
        σ * Real.sqrt (∑ i, (x i - y i) ^ 2) := by
      intro x y
      rw [← Finset.sum_sub_distrib]
      have h1 : ∑ i, (x i * b i - y i * b i) = ∑ i, b i * (x i - y i) :=
        Finset.sum_congr rfl fun i _ => by ring
      rw [h1]
      refine abs_le_of_sq_le_sq ?_ (by positivity)
      rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)]
      exact (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans
        (mul_le_mul_of_nonneg_right hb (Finset.sum_nonneg fun i _ => sq_nonneg _))
    obtain ⟨-, h2, h3⟩ := gauss_conc (fun x : ι → ℝ => ∑ i, x i * b i) σ σ⁻¹ hσ.le hlip
    have hmean : ∫ y : ι → ℝ, ∑ i, y i * b i ∂stdGauss ι = 0 := by
      classical
      have hi : ∀ i, MeasurePreserving (fun g : ι → ℝ => g i) (stdGauss ι)
          (ProbabilityTheory.gaussianReal 0 1) := fun i => measurePreserving_eval _ i
      have hI : ∀ i, Integrable (fun g : ι → ℝ => g i) (stdGauss ι) := fun i =>
        (hi i).integrable_comp_of_integrable
          ((ProbabilityTheory.memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable le_rfl)
      rw [integral_finsetSum _ fun i _ => (hI i).mul_const _]
      refine Finset.sum_eq_zero fun i _ => ?_
      have h0 : ∫ g : ι → ℝ, g i ∂stdGauss ι = 0 := by
        rw [← ProbabilityTheory.integral_id_gaussianReal (μ := 0) (v := 1), ← (hi i).map_eq,
          integral_map (hi i).measurable.aemeasurable (by fun_prop)]
      rw [integral_mul_const, h0, zero_mul]
    simp only [hmean, sub_zero] at h2 h3
    have h4 : σ⁻¹ ^ 2 * σ ^ 2 / 2 = 1 / 2 := by field_simp
    rw [h4] at h3
    have hm := mul_meas_ge_le_integral_of_nonneg (Filter.Eventually.of_forall fun x : ι → ℝ =>
      (Real.exp_pos (σ⁻¹ * ∑ i, x i * b i)).le) h2 (Real.exp s)
    have h5 : (stdGauss ι).real {x | Real.exp s ≤ Real.exp (σ⁻¹ * ∑ i, x i * b i)} ≤
        2 * Real.exp (-s) := by
      rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos s), mul_comm]
      exact hm.trans (h3.trans gram_exp_half.1)
    refine le_trans (measure_mono fun X hX => ?_) (ENNReal.le_ofReal_iff_toReal_le
      (measure_ne_top _ _) (by positivity) |>.2 h5)
    rw [Set.mem_ofPred_eq, Real.exp_le_exp, inv_mul_eq_div, le_div_iff₀ hσ]
    exact (show s * σ < ∑ x, X x * b x from hX).le
  have h1 := hone b hb
  have h2 := hone (fun x => -b x) (by simpa using hb)
  have hsub : {X : ι → ℝ | s * σ < |∑ x, X x * b x|} ⊆
      {X | s * σ < ∑ x, X x * b x} ∪ {X | s * σ < ∑ x, X x * -b x} := by
    intro X hX
    rcases lt_abs.1 (show s * σ < |∑ x, X x * b x| from hX) with h | h
    · exact Or.inl h
    · refine Or.inr ?_
      simpa [Finset.sum_neg_distrib] using h
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ((add_le_add h1 h2).trans ?_))
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by linarith)

/-- The modulus of a complex variable is controlled by its two parts. -/
private lemma gram_re_im {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (Z : Ω → ℂ) {r a : ℝ}
    (ha : 0 ≤ a) (h1 : μ {ω | r < |(Z ω).re|} ≤ ENNReal.ofReal a)
    (h2 : μ {ω | r < |(Z ω).im|} ≤ ENNReal.ofReal a) :
    μ {ω | 2 * r < ‖Z ω‖} ≤ ENNReal.ofReal (2 * a) := by
  have hsub : {ω | 2 * r < ‖Z ω‖} ⊆ {ω | r < |(Z ω).re|} ∪ {ω | r < |(Z ω).im|} := by
    intro ω hω
    by_contra h
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt] at h hω
    have := Complex.norm_le_abs_re_add_abs_im (Z ω)
    linarith [h.1, h.2]
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ((add_le_add h1 h2).trans ?_))
  rw [← ENNReal.ofReal_add ha ha]
  exact ENNReal.ofReal_le_ofReal (by linarith)

private lemma gram_sq_parts (z : ℂ) : z.re ^ 2 ≤ ‖z‖ ^ 2 ∧ z.im ^ 2 ≤ ‖z‖ ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  constructor <;> nlinarith [mul_self_nonneg z.re, mul_self_nonneg z.im]

private lemma gram_quad {ι : Type*} [Fintype ι] (H : ι → ι → ℂ) {σ s : ℝ}
    (hσ : 0 ≤ σ) (hs : 0 ≤ s) (hH : ∑ x, ∑ y, ‖H x y‖ ^ 2 ≤ σ ^ 2) :
    stdGauss ι {X | 8 * s * σ < ‖(∑ x, ∑ y, ((X x * X y : ℝ) : ℂ) * H x y) - ∑ x, H x x‖} ≤
      ENNReal.ofReal (8 * Real.exp (-s)) := by
  classical
  have hZ : ∀ X : ι → ℝ, (∑ x, ∑ y, ((X x * X y : ℝ) : ℂ) * H x y) - ∑ x, H x x =
      ∑ x, ∑ y, ((X x * X y - if x = y then 1 else 0 : ℝ) : ℂ) * H x y := by
    intro X
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    have h : H x x = ∑ y, ((if x = y then 1 else 0 : ℝ) : ℂ) * H x y := by
      rw [Finset.sum_eq_single x (fun y _ hy => by rw [ite_eq_right hy.symm]; simp) (by simp)]
      simp
    rw [h, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    push_cast
    ring
  simp only [hZ]
  have e1 : 8 * s * σ = 2 * (4 * s * σ) := by ring
  have e2 : 8 * Real.exp (-s) = 2 * (4 * Real.exp (-s)) := by ring
  rw [e1, e2]
  refine gram_re_im _ _ (by positivity) ?_ ?_
  · have h := gram_quad_real (fun x y => (H x y).re) hσ hs ((Finset.sum_le_sum fun x _ =>
      Finset.sum_le_sum fun y _ => (gram_sq_parts (H x y)).1).trans hH)
    refine le_of_eq_of_le ?_ h
    congr 2 with X
    simp only [Complex.re_sum, Complex.re_ofReal_mul, mul_comm (H _ _).re]
  · have h := gram_quad_real (fun x y => (H x y).im) hσ hs ((Finset.sum_le_sum fun x _ =>
      Finset.sum_le_sum fun y _ => (gram_sq_parts (H x y)).2).trans hH)
    refine le_of_eq_of_le ?_ h
    congr 2 with X
    simp only [Complex.im_sum, Complex.im_ofReal_mul, mul_comm (H _ _).im]

private lemma gram_lin {ι : Type*} [Fintype ι] (b : ι → ℂ) {σ s : ℝ}
    (hσ : 0 < σ) (hs : 0 ≤ s) (hb : ∑ x, ‖b x‖ ^ 2 ≤ σ ^ 2) :
    stdGauss ι {X | 8 * s * σ < ‖∑ x, (X x : ℂ) * b x‖} ≤
      ENNReal.ofReal (8 * Real.exp (-s)) := by
  have e2 : 8 * Real.exp (-s) = 2 * (4 * Real.exp (-s)) := by ring
  have hsub : {X : ι → ℝ | 8 * s * σ < ‖∑ x, (X x : ℂ) * b x‖} ⊆
      {X | 2 * (s * σ) < ‖∑ x, (X x : ℂ) * b x‖} := fun X hX => by
    have h0 : 0 ≤ s * σ := by positivity
    exact lt_of_le_of_lt (by linarith) (show 8 * s * σ < ‖∑ x, (X x : ℂ) * b x‖ from hX)
  rw [e2]
  refine (measure_mono hsub).trans (gram_re_im _ _ (by positivity) ?_ ?_)
  · have h := gram_lin_real (s := s) (fun x => (b x).re) hσ
      ((Finset.sum_le_sum fun x _ => (gram_sq_parts (b x)).1).trans hb)
    simpa only [Complex.re_sum, Complex.re_ofReal_mul] using h
  · have h := gram_lin_real (s := s) (fun x => (b x).im) hσ
      ((Finset.sum_le_sum fun x _ => (gram_sq_parts (b x)).2).trans hb)
    simpa only [Complex.im_sum, Complex.im_ofReal_mul] using h

/-! ### Fluctuation of the averaged products -/

/-- The Parseval identity for the characters at the frequencies `κ - μ`, `κ ∈ S`. -/
private lemma gram_parseval {N : ℕ} [NeZero N] (S : Finset (Site N)) (μ : Site N)
    (a : Site N → ℂ) :
    ∑ x, ‖∑ κ ∈ S, a κ * star (Anderson2D.Fourier.phase N (κ - μ) x)‖ ^ 2 =
      (N : ℝ) ^ 2 * ∑ κ ∈ S, ‖a κ‖ ^ 2 := by
  have h : ((∑ x, ‖∑ κ ∈ S, a κ * star (Anderson2D.Fourier.phase N (κ - μ) x)‖ ^ 2 : ℝ) : ℂ) =
      (((N : ℝ) ^ 2 * ∑ κ ∈ S, ‖a κ‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    have e : ∀ x : Site N,
        ((‖∑ κ ∈ S, a κ * star (Anderson2D.Fourier.phase N (κ - μ) x)‖ : ℂ)) ^ 2 =
        ∑ κ ∈ S, ∑ κ' ∈ S, (star (a κ) * a κ') * (Anderson2D.Fourier.phase N (κ - μ) x *
          star (Anderson2D.Fourier.phase N (κ' - μ) x)) := by
      intro x
      rw [← Complex.conj_mul', map_sum, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun κ _ => Finset.sum_congr rfl fun κ' _ => ?_
      simp only [Complex.star_def, map_mul, Complex.conj_conj]
      ring
    simp only [e]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun κ hκ => ?_
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, gram_phase_orth, sub_left_inj, mul_ite, mul_zero,
      Finset.sum_ite_eq, hκ, ite_true]
    rw [Complex.star_def, Complex.conj_mul']
    ring
  exact_mod_cast h

/-- The averaged product of two columns, and of one column with a deterministic one, deviates from
its mean by `s / √|S|` with probability `exp (-s)`, §28.3 [sub:signal-3]. -/
theorem column_fluctuation : ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) [NeZero N] (S : Finset (Site N)),
    S.Nonempty → ∀ β : Site N → ℂ, (∀ κ, ‖β κ‖ ≤ 1) → ∀ (k k' : Plane) (s : ℝ), 0 ≤ s →
    stdGauss (Site N) {X | C * s / Real.sqrt S.card < ‖(S.card : ℂ)⁻¹ *
        (∑ κ ∈ S, β κ * star (dft X (lift κ - k)) * dft X (lift κ - k')) -
        if (toSite k : Site N) = toSite k' then (S.card : ℂ)⁻¹ * ∑ κ ∈ S, β κ else 0‖} ≤
      ENNReal.ofReal (C * Real.exp (-s)) ∧
    stdGauss (Site N) {X | C * s / Real.sqrt S.card <
        ‖(S.card : ℂ)⁻¹ * ∑ κ ∈ S, β κ * dft X (lift κ - k)‖} ≤
      ENNReal.ofReal (C * Real.exp (-s)) := by
  refine ⟨8, by norm_num, fun N _ S hS β hβ k k' s hs => ?_⟩
  have hc : 0 < (S.card : ℝ) := Nat.cast_pos.2 hS.card_pos
  have hN : (0 : ℝ) < N := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne N))
  have hσ0 : 0 < (Real.sqrt S.card)⁻¹ := inv_pos.2 (Real.sqrt_pos.2 hc)
  have hσ2 : (Real.sqrt S.card)⁻¹ ^ 2 = (S.card : ℝ)⁻¹ := by
    rw [inv_pow, Real.sq_sqrt hc.le]
  have hsite : ∀ (κ : Site N) (p : Plane), (toSite (lift κ - p) : Site N) = κ - toSite p := by
    intro κ p
    simp [toSite, lift, ZMod.coe_valMinAbs, Prod.ext_iff]
  have hsum : ∑ κ ∈ S, ‖(S.card : ℂ)⁻¹ * β κ‖ ^ 2 ≤ (S.card : ℝ)⁻¹ := by
    calc ∑ κ ∈ S, ‖(S.card : ℂ)⁻¹ * β κ‖ ^ 2 ≤ ∑ _κ ∈ S, (S.card : ℝ)⁻¹ ^ 2 := by
          refine Finset.sum_le_sum fun κ _ => ?_
          rw [norm_mul, norm_inv, Complex.norm_natCast]
          exact pow_le_pow_left₀ (by positivity)
            (mul_le_of_le_one_right (by positivity) (hβ κ)) 2
      _ = (S.card : ℝ)⁻¹ := by
          rw [Finset.sum_const, nsmul_eq_mul]
          field_simp
  constructor
  · set H : Site N → Site N → ℂ := fun x y => ∑ κ ∈ S, (S.card : ℂ)⁻¹ * β κ *
      (((N : ℂ) ^ 2)⁻¹ * (Anderson2D.Fourier.phase N (κ - toSite k) x *
        star (Anderson2D.Fourier.phase N (κ - toSite k') y))) with hH
    have hval : ∀ X : Site N → ℝ, (S.card : ℂ)⁻¹ *
        (∑ κ ∈ S, β κ * star (dft X (lift κ - k)) * dft X (lift κ - k')) =
        ∑ x, ∑ y, ((X x * X y : ℝ) : ℂ) * H x y := by
      intro X
      have h1 : ∀ κ, β κ * star (dft X (lift κ - k)) * dft X (lift κ - k') =
          ∑ x, ∑ y, β κ * (((X x * X y : ℝ) : ℂ) * (((N : ℂ) ^ 2)⁻¹ *
            (Anderson2D.Fourier.phase N (κ - toSite k) x *
              star (Anderson2D.Fourier.phase N (κ - toSite k') y)))) := fun κ => by
        rw [mul_assoc, gram_dft_mul, hsite, hsite]
        simp only [Finset.mul_sum]
      simp only [h1, hH, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun κ _ => by ring
    have htr : ∑ x, H x x =
        if (toSite k : Site N) = toSite k' then (S.card : ℂ)⁻¹ * ∑ κ ∈ S, β κ else 0 := by
      simp only [hH]
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum _ _ ((S.card : ℂ)⁻¹ * β _), gram_trace, sub_right_inj]
      split_ifs
      · simp [Finset.mul_sum]
      · simp
    simp only [hval, ← htr]
    have hHS : ∑ x, ∑ y, ‖H x y‖ ^ 2 ≤ (Real.sqrt S.card)⁻¹ ^ 2 := by
      have h1 : ∀ x, ∑ y, ‖H x y‖ ^ 2 =
          ((N : ℝ) ^ 2)⁻¹ * ∑ κ ∈ S, ‖(S.card : ℂ)⁻¹ * β κ‖ ^ 2 := by
        intro x
        have h2 := gram_parseval S (toSite k') fun κ => (S.card : ℂ)⁻¹ * β κ *
          (((N : ℂ) ^ 2)⁻¹ * Anderson2D.Fourier.phase N (κ - toSite k) x)
        have h3 : ∀ y, H x y = ∑ κ ∈ S, (S.card : ℂ)⁻¹ * β κ *
          (((N : ℂ) ^ 2)⁻¹ * Anderson2D.Fourier.phase N (κ - toSite k) x) *
            star (Anderson2D.Fourier.phase N (κ - toSite k') y) := fun y =>
          Finset.sum_congr rfl fun κ _ => by ring
        simp only [h3]
        rw [h2, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun κ _ => ?_
        rw [norm_mul _ (((N : ℂ) ^ 2)⁻¹ * _), norm_mul _ (Anderson2D.Fourier.phase _ _ _),
          gram_norm_phase, norm_inv, norm_pow, Complex.norm_natCast]
        field_simp
      simp only [h1]
      rw [hσ2, Finset.sum_const, Finset.card_univ, Fintype.card_prod, ZMod.card, nsmul_eq_mul]
      push_cast
      rw [← sq, mul_inv_cancel_left₀ (by positivity)]
      exact hsum
    have h := gram_quad H hσ0.le hs hHS
    simpa only [div_eq_mul_inv] using h
  · set b : Site N → ℂ := fun x => ∑ κ ∈ S, ((S.card : ℂ)⁻¹ * β κ * (N : ℂ)⁻¹) *
      star (Anderson2D.Fourier.phase N (κ - toSite k) x) with hb
    have hval : ∀ X : Site N → ℝ, (S.card : ℂ)⁻¹ * ∑ κ ∈ S, β κ * dft X (lift κ - k) =
        ∑ x, (X x : ℂ) * b x := by
      intro X
      simp only [hb, gram_dft, hsite, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun κ _ => by ring
    simp only [hval]
    have hb2 : ∑ x, ‖b x‖ ^ 2 ≤ (Real.sqrt S.card)⁻¹ ^ 2 := by
      rw [hσ2]
      refine le_trans (le_of_eq ?_) hsum
      rw [hb, gram_parseval, Finset.mul_sum]
      refine Finset.sum_congr rfl fun κ _ => ?_
      rw [norm_mul _ (N : ℂ)⁻¹, norm_inv (N : ℂ), Complex.norm_natCast]
      field_simp
    have h := gram_lin b hσ0 hs hb2
    simpa only [div_eq_mul_inv] using h

/-! ### Lattice points and unit cells -/

/-- The point of a lattice vector and the unit cells around it. -/
private lemma gram_round (z : ℂ) :
    ‖(⟨((round z.re : ℤ) : ℝ), ((round z.im : ℤ) : ℝ)⟩ : ℂ) - z‖ ≤ 1 := by
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  have h1 := abs_sub_round z.re
  have h2 := abs_sub_round z.im
  rw [abs_sub_comm] at h1 h2
  simp only [Complex.sub_re, Complex.sub_im]
  linarith

private lemma gram_round_meas : Measurable fun z : ℂ => (round z.re, round z.im) := by
  have h : Measurable fun x : ℝ => round x := by
    simp only [round_eq]
    exact Int.measurable_floor.comp (measurable_id.add_const _)
  exact (h.comp Complex.measurable_re).prodMk (h.comp Complex.measurable_im)

/-- Each unit cell has area one. -/
private lemma gram_cell_volume (n : Plane) :
    volume {z : ℂ | (round z.re, round z.im) = n} = 1 := by
  have h : ∀ m : ℤ, {x : ℝ | round x = m} = Set.Ico (m - 1 / 2 : ℝ) (m + 1 / 2) := by
    intro m
    ext x
    rw [Set.mem_ofPred_eq, round_eq, Int.floor_eq_iff, Set.mem_Ico]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  have he : {z : ℂ | (round z.re, round z.im) = n} = Complex.measurableEquivRealProd ⁻¹'
      ({x : ℝ | round x = n.1} ×ˢ {x : ℝ | round x = n.2}) := by
    ext z
    simp [Prod.ext_iff]
  rw [he, Complex.volume_preserving_equiv_real_prod.measure_preimage_equiv, h, h,
    Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ico, Real.volume_Ico]
  ring_nf
  simp

private lemma gram_norm_pt (n : Plane) : ‖(⟨(n.1 : ℝ), (n.2 : ℝ)⟩ : ℂ)‖ = lenZ n := by
  rw [Complex.norm_def, Complex.normSq_apply, lenZ]
  ring_nf

/-- The area of a ring of width two. -/
private lemma gram_ring {r : ℝ} (hr : 1 ≤ r) :
    volume {z : ℂ | r - 1 ≤ ‖z‖ ∧ ‖z‖ ≤ r + 1} = ENNReal.ofReal (4 * Real.pi * r) := by
  have he : {z : ℂ | r - 1 ≤ ‖z‖ ∧ ‖z‖ ≤ r + 1} =
      Metric.closedBall 0 (r + 1) \ Metric.ball 0 (r - 1) := by
    ext z
    simp [and_comm]
  rw [he, measure_sdiff (Metric.ball_subset_closedBall.trans
    (Metric.closedBall_subset_closedBall (by linarith))) measurableSet_ball.nullMeasurableSet
    measure_ball_lt_top.ne, Complex.volume_closedBall, Complex.volume_ball]
  rw [← ENNReal.ofReal_pow (by linarith), ← ENNReal.ofReal_pow (by linarith),
    ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_sub _ (by positivity)]
  congr 1
  simp only [NNReal.coe_real_pi]
  ring

/-- The area of the annulus. -/
private lemma gram_area {r₁ r₂ : ℝ} (h0 : 0 ≤ r₁) (h : r₁ ≤ r₂) :
    volume {z : ℂ | r₁ ≤ ‖z‖ ∧ ‖z‖ ≤ r₂} =
      ENNReal.ofReal (Real.pi * ((r₂ - r₁) * (r₁ + r₂))) := by
  have he : {z : ℂ | r₁ ≤ ‖z‖ ∧ ‖z‖ ≤ r₂} =
      Metric.closedBall 0 r₂ \ Metric.ball 0 r₁ := by
    ext z
    simp [and_comm]
  rw [he, measure_sdiff (Metric.ball_subset_closedBall.trans
    (Metric.closedBall_subset_closedBall h)) measurableSet_ball.nullMeasurableSet
    measure_ball_lt_top.ne, Complex.volume_closedBall, Complex.volume_ball]
  rw [← ENNReal.ofReal_pow (by linarith), ← ENNReal.ofReal_pow (by linarith),
    ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_sub _ (by positivity)]
  congr 1
  simp only [NNReal.coe_real_pi]
  ring

/-- Comparison of a sum over the lattice points of an annulus with an integral: the cells inside
cost the oscillation of `f`, the boundary cells have area `4 π (r₁ + r₂)`, §28.3 [sub:signal-3]. -/
private lemma gram_cells {r₁ r₂ F ℓ : ℝ} (T : Finset Plane)
    (hT : ∀ n, n ∈ T ↔ r₁ ≤ lenZ n ∧ lenZ n ≤ r₂) (h1 : 1 ≤ r₁) (h12 : r₁ ≤ r₂) (hF0 : 0 ≤ F)
    {f : ℂ → ℂ} (hf : Measurable f) (hF : ∀ z, r₁ - 1 ≤ ‖z‖ → ‖f z‖ ≤ F)
    (hℓ : ∀ z w, r₁ - 1 ≤ ‖z‖ → r₁ - 1 ≤ ‖w‖ → ‖z - w‖ ≤ 1 → ‖f z - f w‖ ≤ ℓ) :
    ‖(∑ n ∈ T, f ⟨(n.1 : ℝ), (n.2 : ℝ)⟩) - ∫ z in {z : ℂ | r₁ ≤ ‖z‖ ∧ ‖z‖ ≤ r₂}, f z‖ ≤
      ℓ * T.card + 4 * Real.pi * (r₁ + r₂) * F := by
  set A : Set ℂ := {z : ℂ | r₁ ≤ ‖z‖ ∧ ‖z‖ ≤ r₂} with hA
  set U : Set ℂ := {z : ℂ | (round z.re, round z.im) ∈ T} with hU
  set g : ℂ → ℂ := fun z => f ⟨((round z.re : ℤ) : ℝ), ((round z.im : ℤ) : ℝ)⟩ with hg
  set Q : Set ℂ := {z : ℂ | r₁ - 1 ≤ ‖z‖ ∧ ‖z‖ ≤ r₁ + 1} ∪
    {z : ℂ | r₂ - 1 ≤ ‖z‖ ∧ ‖z‖ ≤ r₂ + 1} with hQ
  have hcell : ∀ n : Plane, MeasurableSet {z : ℂ | (round z.re, round z.im) = n} := fun n =>
    gram_round_meas (measurableSet_singleton n)
  have hUu : U = ⋃ n ∈ T, {z : ℂ | (round z.re, round z.im) = n} := by
    ext z
    simp [hU]
  have hUm : MeasurableSet U := hUu ▸ T.measurableSet_biUnion fun n _ => hcell n
  have hAm : MeasurableSet A := by
    exact (measurableSet_le measurable_const measurable_norm).inter
      (measurableSet_le measurable_norm measurable_const)
  have hdisj : Set.PairwiseDisjoint (T : Set Plane)
      fun n => {z : ℂ | (round z.re, round z.im) = n} := by
    intro n _ m _ hnm
    refine Set.disjoint_left.2 fun z hz hz' => hnm ?_
    exact (show (round z.re, round z.im) = n from hz).symm.trans hz'
  have hUv : volume U = T.card := by
    rw [hUu, measure_biUnion_finset hdisj fun n _ => hcell n]
    simp [gram_cell_volume]
  have hAfin : volume A ≠ ⊤ := by
    rw [hA, gram_area (by linarith) h12]
    exact ENNReal.ofReal_ne_top
  have hnear : ∀ z : ℂ, |lenZ (round z.re, round z.im) - ‖z‖| ≤ 1 := by
    intro z
    rw [← gram_norm_pt]
    exact (abs_norm_sub_norm_le _ _).trans (gram_round z)
  have hUr : ∀ z ∈ U, r₁ ≤ lenZ (round z.re, round z.im) ∧
      lenZ (round z.re, round z.im) ≤ r₂ ∧ r₁ - 1 ≤ ‖z‖ := by
    intro z hz
    have h2 := (hT _).1 (show (round z.re, round z.im) ∈ T from hz)
    have h3 := (abs_le.1 (hnear z)).2
    exact ⟨h2.1, h2.2, by linarith [h2.1]⟩
  -- the values of `f` at the lattice points
  have hsum : ∑ n ∈ T, f ⟨(n.1 : ℝ), (n.2 : ℝ)⟩ = ∫ z in U, g z := by
    rw [hUu, integral_biUnion_finset T (fun n _ => hcell n) hdisj fun n _ => ?_]
    · refine Finset.sum_congr rfl fun n _ => ?_
      have : ∫ z in {z : ℂ | (round z.re, round z.im) = n}, g z =
          ∫ _z in {z : ℂ | (round z.re, round z.im) = n}, f ⟨(n.1 : ℝ), (n.2 : ℝ)⟩ := by
        refine setIntegral_congr_fun (hcell n) fun z hz => ?_
        have hz' : (round z.re, round z.im) = n := hz
        simp only [hg, ← hz']
      rw [this, setIntegral_const, Measure.real, gram_cell_volume]
      simp
    · have : IntegrableOn (fun _ : ℂ => f ⟨(n.1 : ℝ), (n.2 : ℝ)⟩)
          {z : ℂ | (round z.re, round z.im) = n} :=
        integrableOn_const (by rw [gram_cell_volume]; exact ENNReal.one_ne_top)
      refine this.congr_fun (fun z hz => ?_) (hcell n)
      have hz' : (round z.re, round z.im) = n := hz
      simp only [hg, ← hz']
  have hgm : Measurable g := by
    have h2 : Measurable fun p : Plane => f ⟨(p.1 : ℝ), (p.2 : ℝ)⟩ := measurable_of_countable _
    exact h2.comp gram_round_meas
  have hUfin : volume U ≠ ⊤ := by rw [hUv]; exact ENNReal.natCast_ne_top _
  have hfU : IntegrableOn f U := by
    refine Measure.integrableOn_of_bounded hUfin hf.aestronglyMeasurable (M := F) ?_
    exact (ae_restrict_iff' hUm).2 (Filter.Eventually.of_forall fun z hz => hF z (hUr z hz).2.2)
  have hgU : IntegrableOn g U := by
    refine Measure.integrableOn_of_bounded hUfin hgm.aestronglyMeasurable (M := F) ?_
    refine (ae_restrict_iff' hUm).2 (Filter.Eventually.of_forall fun z hz => hF _ ?_)
    rw [gram_norm_pt (round z.re, round z.im)]
    linarith [(hUr z hz).1]
  have hfA : IntegrableOn f A := by
    refine Measure.integrableOn_of_bounded hAfin hf.aestronglyMeasurable (M := F) ?_
    refine (ae_restrict_iff' hAm).2 (Filter.Eventually.of_forall fun z hz => hF z ?_)
    linarith [(show r₁ ≤ ‖z‖ ∧ ‖z‖ ≤ r₂ from hz).1]
  -- the oscillation inside the cells
  have e1 : ‖(∫ z in U, g z) - ∫ z in U, f z‖ ≤ ℓ * T.card := by
    rw [← integral_sub hgU hfU]
    refine (norm_setIntegral_le_of_norm_le_const (C := ℓ) hUfin.lt_top fun z hz => ?_).trans ?_
    · refine hℓ _ _ ?_ (hUr z hz).2.2 (gram_round z)
      rw [gram_norm_pt (round z.re, round z.im)]
      linarith [(hUr z hz).1]
    · rw [Measure.real, hUv, ENNReal.toReal_natCast]
  -- the boundary cells
  have hQfin : volume Q ≤ ENNReal.ofReal (4 * Real.pi * (r₁ + r₂)) := by
    refine (measure_union_le _ _).trans ?_
    rw [gram_ring h1, gram_ring (h1.trans h12), ← ENNReal.ofReal_add (by positivity)
      (by have := h1.trans h12; positivity)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hdiff : (∫ z in U, f z) - ∫ z in A, f z = (∫ z in U \ A, f z) - ∫ z in A \ U, f z := by
    rw [← integral_inter_add_sdiff hAm hfU, ← integral_inter_add_sdiff hUm hfA, Set.inter_comm A U]
    ring
  have hUA : U \ A ⊆ Q := by
    intro z hz
    obtain ⟨h2, h3, h4⟩ := hUr z hz.1
    obtain ⟨h5, h6⟩ := abs_le.1 (hnear z)
    by_cases h7 : r₁ ≤ ‖z‖
    · have h8 : ¬‖z‖ ≤ r₂ := fun h => hz.2 ⟨h7, h⟩
      exact Or.inr ⟨by linarith [not_le.1 h8], by linarith⟩
    · exact Or.inl ⟨h4, by linarith [not_le.1 h7]⟩
  have hAU : A \ U ⊆ Q := by
    intro z hz
    obtain ⟨h2, h3⟩ : r₁ ≤ ‖z‖ ∧ ‖z‖ ≤ r₂ := hz.1
    obtain ⟨h5, h6⟩ := abs_le.1 (hnear z)
    by_cases h7 : r₁ ≤ lenZ (round z.re, round z.im)
    · have h8 : ¬lenZ (round z.re, round z.im) ≤ r₂ := fun h => hz.2 ((hT _).2 ⟨h7, h⟩)
      exact Or.inr ⟨by linarith [not_le.1 h8], by linarith⟩
    · exact Or.inl ⟨by linarith, by linarith [not_le.1 h7]⟩
  have hQt : volume Q < ⊤ := hQfin.trans_lt ENNReal.ofReal_lt_top
  have e2 : ‖(∫ z in U, f z) - ∫ z in A, f z‖ ≤ 4 * Real.pi * (r₁ + r₂) * F := by
    rw [hdiff]
    have g1 : ‖∫ z in U \ A, f z‖ ≤ F * volume.real (U \ A) :=
      norm_setIntegral_le_of_norm_le_const ((measure_mono hUA).trans_lt hQt)
        fun z hz => hF z (hUr z hz.1).2.2
    have hAUF : ∀ z ∈ A \ U, ‖f z‖ ≤ F := fun z hz => by
      have h2 : r₁ ≤ ‖z‖ ∧ ‖z‖ ≤ r₂ := hz.1
      exact hF z (by linarith [h2.1])
    have g2 : ‖∫ z in A \ U, f z‖ ≤ F * volume.real (A \ U) :=
      norm_setIntegral_le_of_norm_le_const ((measure_mono hAU).trans_lt hQt) hAUF
    have g3 : volume.real (U \ A) + volume.real (A \ U) ≤ 4 * Real.pi * (r₁ + r₂) := by
      have hdj : Disjoint (U \ A) (A \ U) := disjoint_sdiff_sdiff
      rw [← measureReal_union hdj (hAm.diff hUm)
        ((measure_mono hUA).trans_lt hQt).ne ((measure_mono hAU).trans_lt hQt).ne]
      exact ENNReal.toReal_le_of_le_ofReal (by have := h1.trans h12; positivity)
        ((measure_mono (Set.union_subset hUA hAU)).trans hQfin)
    calc _ ≤ F * volume.real (U \ A) + F * volume.real (A \ U) :=
          (norm_sub_le _ _).trans (add_le_add g1 g2)
      _ = (volume.real (U \ A) + volume.real (A \ U)) * F := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right g3 hF0
  rw [hsum]
  calc _ = ‖((∫ z in U, g z) - ∫ z in U, f z) + ((∫ z in U, f z) - ∫ z in A, f z)‖ := by
        congr 1; ring
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add e1 e2)

/-- The number of lattice points of an annulus is close to its area. -/
private lemma gram_count {r₁ r₂ : ℝ} (T : Finset Plane)
    (hT : ∀ n, n ∈ T ↔ r₁ ≤ lenZ n ∧ lenZ n ≤ r₂) (h1 : 1 ≤ r₁) (h12 : r₁ + 8 ≤ r₂) :
    Real.pi / 2 * ((r₂ - r₁) * (r₁ + r₂)) ≤ T.card ∧
      (T.card : ℝ) ≤ 3 * Real.pi / 2 * ((r₂ - r₁) * (r₁ + r₂)) := by
  have h := gram_cells (F := 1) (ℓ := 0) T hT h1 (by linarith) zero_le_one
    (f := fun _ => 1) measurable_const (fun z _ => by simp) (fun z w _ _ _ => by simp)
  have hv : volume.real {z : ℂ | r₁ ≤ ‖z‖ ∧ ‖z‖ ≤ r₂} =
      Real.pi * ((r₂ - r₁) * (r₁ + r₂)) := by
    rw [Measure.real, gram_area (by linarith) (by linarith), ENNReal.toReal_ofReal]
    exact mul_nonneg Real.pi_pos.le (mul_nonneg (by linarith) (by linarith))
  rw [setIntegral_const, hv] at h
  have h2 : ‖((T.card - Real.pi * ((r₂ - r₁) * (r₁ + r₂)) : ℝ) : ℂ)‖ ≤
      4 * Real.pi * (r₁ + r₂) := by
    simpa using h
  rw [Complex.norm_real, Real.norm_eq_abs, abs_le] at h2
  have h3 : 8 * (r₁ + r₂) ≤ (r₂ - r₁) * (r₁ + r₂) :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have h4 := mul_le_mul_of_nonneg_left h3 Real.pi_pos.le
  constructor <;> linarith [h2.1, h2.2]

/-- The integral over an annulus vanishes for a function with a nontrivial character under a
rotation, §28.3 [sub:signal-3]. -/
private lemma gram_rotation {r₁ r₂ : ℝ} {f : ℂ → ℂ} (e : Circle) {ω : ℂ} (hω : ω ≠ 1)
    (hf : ∀ z, f (e * z) = ω * f z) :
    ∫ z in {z : ℂ | r₁ ≤ ‖z‖ ∧ ‖z‖ ≤ r₂}, f z = 0 := by
  have h1 := (rotation e).measurePreserving.setIntegral_preimage_emb
    (rotation e).toHomeomorph.measurableEmbedding f {z : ℂ | r₁ ≤ ‖z‖ ∧ ‖z‖ ≤ r₂}
  have h2 : (rotation e) ⁻¹' {z : ℂ | r₁ ≤ ‖z‖ ∧ ‖z‖ ≤ r₂} =
      {z : ℂ | r₁ ≤ ‖z‖ ∧ ‖z‖ ≤ r₂} := by
    ext z
    simp
  rw [h2] at h1
  simp only [rotation_apply, hf, integral_const_mul] at h1
  have h3 : (ω - 1) * ∫ z in {z : ℂ | r₁ ≤ ‖z‖ ∧ ‖z‖ ≤ r₂}, f z = 0 := by
    rw [sub_mul, h1]
    ring
  exact (mul_eq_zero.1 h3).resolve_left (sub_ne_zero.2 hω)

private lemma gram_lenR_freq {N : ℕ} [NeZero N] {δ : ℝ} (hδ : 0 < δ) (κ : Site N) :
    lenR (scaledFreq δ κ) = lenZ (lift κ) / (N * δ / Real.pi) := by
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne N))
  have hR : 0 < N * δ / Real.pi := by positivity
  have e : (scaledFreq δ κ).1 ^ 2 + (scaledFreq δ κ).2 ^ 2 =
      (((lift κ).1 : ℝ) ^ 2 + ((lift κ).2 : ℝ) ^ 2) / (N * δ / Real.pi) ^ 2 := by
    simp only [scaledFreq]
    field_simp
  rw [lenR, e, Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq hR.le, lenZ]

private lemma gram_lift_inj {N : ℕ} : Function.Injective (lift : Site N → Plane) := by
  intro κ μ h
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  exact Prod.ext (ZMod.injective_valMinAbs h1) (ZMod.injective_valMinAbs h2)

/-- The rows are the lattice points of an annulus of width `N δ / (π u)`. -/
private lemma gram_points {N : ℕ} [NeZero N] {u δ : ℝ} (hu : 2 ≤ u) (hδ : 0 < δ)
    (hδ4 : δ ≤ 1 / 4) (n : Plane) : n ∈ (annulus N u δ).image lift ↔
      N * δ / Real.pi * (1 + 2 / u) ≤ lenZ n ∧ lenZ n ≤ N * δ / Real.pi * (1 + 3 / u) := by
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne N))
  have hu0 : 0 < u := by linarith
  have hR : 0 < N * δ / Real.pi := by positivity
  have hmem : ∀ κ : Site N, κ ∈ annulus N u δ ↔
      N * δ / Real.pi * (1 + 2 / u) ≤ lenZ (lift κ) ∧
        lenZ (lift κ) ≤ N * δ / Real.pi * (1 + 3 / u) := by
    intro κ
    rw [annulus, Finset.mem_filter, gram_lenR_freq hδ]
    have e1 : u * (lenZ (lift κ) / (N * δ / Real.pi) - 1) =
        u / (N * δ / Real.pi) * (lenZ (lift κ) - N * δ / Real.pi) := by
      field_simp
    have e2 : (2 : ℝ) = u / (N * δ / Real.pi) * (N * δ / Real.pi * (2 / u)) := by field_simp
    have e3 : (3 : ℝ) = u / (N * δ / Real.pi) * (N * δ / Real.pi * (3 / u)) := by field_simp
    have hp : 0 < u / (N * δ / Real.pi) := by positivity
    rw [e1]
    constructor
    · rintro ⟨-, h1, h2⟩
      rw [e2] at h1
      rw [e3] at h2
      have g1 := le_of_mul_le_mul_left h1 hp
      have g2 := le_of_mul_le_mul_left h2 hp
      constructor <;> linarith
    · rintro ⟨h1, h2⟩
      refine ⟨Finset.mem_univ _, ?_, ?_⟩
      · conv_lhs => rw [e2]
        exact mul_le_mul_of_nonneg_left (by linarith) hp.le
      · conv_rhs => rw [e3]
        exact mul_le_mul_of_nonneg_left (by linarith) hp.le
  constructor
  · intro h
    obtain ⟨κ, hκ, rfl⟩ := Finset.mem_image.1 h
    exact (hmem κ).1 hκ
  · intro h
    have hπ := Real.pi_gt_three
    have h3 : 3 / u ≤ 3 / 2 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hu
    have h4 : 2 * lenZ n < N := by
      have g1 : N * δ / Real.pi * (1 + 3 / u) ≤ N * δ / Real.pi * (5 / 2) :=
        mul_le_mul_of_nonneg_left (by linarith) hR.le
      have g2 : N * δ / Real.pi ≤ N / 12 := by
        rw [div_le_div_iff₀ Real.pi_pos (by norm_num)]
        nlinarith [mul_le_mul_of_nonneg_left hδ4 hN0.le]
      linarith [h.2]
    have hco : ∀ m : ℤ, |(m : ℝ)| ≤ lenZ n → ((m : ZMod N)).valMinAbs = m := by
      intro m hm
      have h5 : |(m : ℝ)| * 2 < N := by linarith
      have h6 : |m| * 2 < N := by exact_mod_cast h5
      obtain ⟨h7, h8⟩ := abs_le.1 (le_refl |m|)
      exact (ZMod.valMinAbs_spec _ _).2 ⟨rfl, by omega, by omega⟩
    have hl : lift (toSite n : Site N) = n := by
      refine Prod.ext (hco _ ?_) (hco _ ?_)
      · exact Real.abs_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
      · exact Real.abs_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))
    exact Finset.mem_image.2 ⟨toSite n, (hmem _).2 (by rwa [hl]), hl⟩

/-- The sizes of the radii of the annulus in lattice steps. -/
private lemma gram_radii {u R : ℝ} (hu : 2 ≤ u) (hR : 8 * u ≤ R) :
    1 ≤ R * (1 + 2 / u) ∧ R * (1 + 2 / u) + 8 ≤ R * (1 + 3 / u) ∧
      R ≤ R * (1 + 2 / u) - 1 ∧ R * (1 + 3 / u) - R * (1 + 2 / u) = R / u ∧
      2 * R ≤ R * (1 + 2 / u) + R * (1 + 3 / u) ∧
      R * (1 + 2 / u) + R * (1 + 3 / u) ≤ 9 / 2 * R := by
  have hu0 : 0 < u := by linarith
  have h1 : 8 ≤ R / u := by rwa [le_div_iff₀ hu0]
  have h2 : R / u ≤ R / 2 := div_le_div_of_nonneg_left (by linarith) (by norm_num) hu
  have e2 : R * (1 + 2 / u) = R + 2 * (R / u) := by ring
  have e3 : R * (1 + 3 / u) = R + 3 * (R / u) := by ring
  rw [e2, e3]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- The number of frequencies in the annulus is comparable to `K² / u`, §28.3 [sub:signal-3]. -/
theorem annulus_card : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (N : ℕ) [NeZero N] (u δ : ℝ), 2 ≤ u → 0 < δ →
    δ ≤ 1 / 4 → C * u ≤ N * δ →
    c * (N * δ) ^ 2 / u ≤ (annulus N u δ).card ∧ (annulus N u δ).card ≤ C * (N * δ) ^ 2 / u := by
  refine ⟨1 / 4, 26, by norm_num, by norm_num, fun N _ u δ hu hδ hδ4 hC => ?_⟩
  have hu0 : 0 < u := by linarith
  have hπ := Real.pi_gt_three
  have hπ2 := Real.pi_lt_d2
  have hR : 8 * u ≤ N * δ / Real.pi := by
    rw [le_div_iff₀ Real.pi_pos]
    nlinarith
  obtain ⟨g1, g2, -, g4, g5, g6⟩ := gram_radii hu hR
  have hR0 : 0 ≤ N * δ / Real.pi := by linarith
  obtain ⟨h1, h2⟩ := gram_count _ (gram_points hu hδ hδ4) g1 g2
  rw [Finset.card_image_of_injective _ gram_lift_inj, g4] at h1 h2
  have e : N * δ = N * δ / Real.pi * Real.pi := by field_simp
  set R := N * δ / Real.pi with hRdef
  rw [e]
  have hq : 0 ≤ R / u := by positivity
  have hq2 : 0 ≤ R / u * R := by positivity
  constructor
  · refine le_trans ?_ h1
    have k1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left g5 hq)
      (by positivity : 0 ≤ Real.pi / 2)
    refine le_trans ?_ k1
    have e1 : 1 / 4 * (R * Real.pi) ^ 2 / u = Real.pi * (Real.pi / 4) * (R / u * R) := by ring
    have e2 : Real.pi / 2 * (R / u * (2 * R)) = Real.pi * 1 * (R / u * R) := by ring
    rw [e1, e2]
    gcongr
    linarith
  · refine h2.trans ?_
    have k1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left g6 hq)
      (by positivity : 0 ≤ 3 * Real.pi / 2)
    refine k1.trans ?_
    have e1 : 26 * (R * Real.pi) ^ 2 / u = Real.pi * (26 * Real.pi) * (R / u * R) := by ring
    have e2 : 3 * Real.pi / 2 * (R / u * (9 / 2 * R)) = Real.pi * (27 / 4) * (R / u * R) := by
      ring
    rw [e1, e2]
    gcongr
    linarith

/-! ### The principal part as a function on the plane -/

/-- The principal part of (28.4) [eq:P22] at `p = q / K` as a function of `z = q / K` in the
complex plane, with angular order `l`. -/
def gram_main (l : ℤ) (z : ℂ) : ℂ :=
  Complex.I ^ l.natAbs * ((l.natAbs.factorial : ℂ) / 2) *
    (hpow l (star z)⁻¹ * (((‖z‖ ^ 2)⁻¹ : ℝ) : ℂ))

private lemma gram_powNorm_pos (j : ℕ) : 0 < powNorm j := by
  unfold powNorm
  positivity

private lemma gram_main_eq {a : ℝ × ℝ} (ha : 0 < lenR a) (l : ℤ) :
    symMain (lenR a) a l = gram_main l ⟨a.1, a.2⟩ := by
  have hn : ‖(⟨a.1, a.2⟩ : ℂ)‖ = lenR a := by
    rw [Complex.norm_def, Complex.normSq_apply, lenR]
    ring_nf
  have hd : (powNorm l.natAbs : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (gram_powNorm_pos _).ne'
  have ha' : (lenR a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ha.ne'
  have hinv : ∀ z : ℂ, z⁻¹ = star z / ((‖z‖ ^ 2 : ℝ) : ℂ) := fun z => by
    rw [Complex.inv_def, Complex.sq_norm, div_eq_mul_inv, Complex.ofReal_inv, Complex.star_def]
  have hβ : (if 0 ≤ l then (star (⟨a.1, a.2⟩ : ℂ))⁻¹ else star (star (⟨a.1, a.2⟩ : ℂ))⁻¹) =
      ((a.1 : ℂ) + dirSign l * a.2) / (lenR a : ℂ) ^ 2 := by
    rw [hinv, star_star, norm_star, hn]
    unfold dirSign
    split_ifs
    · push_cast
      congr 1
      apply Complex.ext <;> simp
    · rw [star_div₀]
      push_cast
      rw [star_pow, show star (lenR a : ℂ) = lenR a from Complex.conj_ofReal _]
      congr 1
      apply Complex.ext <;> simp
  rw [gram_main, hpow, hβ, hn, symMain, show ((lenR a ^ 2 + lenR a ^ 2 : ℝ) : ℂ) =
    2 * (lenR a : ℂ) ^ 2 by push_cast; ring]
  push_cast
  rw [mul_pow, mul_pow, div_pow, pow_succ, pow_succ]
  field_simp

private lemma gram_unit_pow {w w' : ℂ} (hw : ‖w‖ ≤ 1) (hw' : ‖w'‖ ≤ 1) (n : ℕ) :
    ‖w ^ n - w' ^ n‖ ≤ n * ‖w - w'‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hid : w ^ (n + 1) - w' ^ (n + 1) = w ^ n * (w - w') + (w ^ n - w' ^ n) * w' := by ring
    rw [hid]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_pow]
    have h1 : ‖w‖ ^ n * ‖w - w'‖ ≤ 1 * ‖w - w'‖ :=
      mul_le_mul_of_nonneg_right (pow_le_one₀ (norm_nonneg _) hw) (norm_nonneg _)
    have h2 : ‖w ^ n - w' ^ n‖ * ‖w'‖ ≤ (n * ‖w - w'‖) * 1 :=
      mul_le_mul ih hw' (norm_nonneg _) (by positivity)
    push_cast
    linarith

/-- Size and variation of the principal part outside the unit disk. -/
private lemma gram_main_bounds {K : ℝ} {l : ℤ}
    (hK : (l.natAbs.factorial : ℝ) / (2 * powNorm l.natAbs) ≤ K) {z z' : ℂ} (hz : 1 ≤ ‖z‖)
    (hz' : 1 ≤ ‖z'‖) : ‖gram_main l z‖ ≤ K ∧
      ‖gram_main l z - gram_main l z'‖ ≤ K * ((l.natAbs + 2) * ‖z - z'‖) := by
  have hd := gram_powNorm_pos l.natAbs
  set E : ℂ → ℂ := fun z => (if 0 ≤ l then (star z)⁻¹ else star (star z)⁻¹) with hE
  set k : ℂ := Complex.I ^ l.natAbs * ((l.natAbs.factorial : ℂ) / (2 * powNorm l.natAbs)) with hk
  have hform : ∀ z, gram_main l z = k * (E z ^ l.natAbs * (((‖z‖⁻¹ ^ 2 : ℝ)) : ℂ)) := by
    intro z
    have hd' : (powNorm l.natAbs : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hd.ne'
    simp only [gram_main, hpow, hk, hE, inv_pow]
    field_simp
  have hkn : ‖k‖ ≤ K := by
    rw [hk, norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul, norm_div, norm_mul,
      Complex.norm_natCast, Complex.norm_two, Complex.norm_real, Real.norm_of_nonneg hd.le]
    exact hK
  have hK0 : 0 ≤ K := (norm_nonneg _).trans hkn
  have hEn : ∀ z, ‖E z‖ = ‖z‖⁻¹ := by
    intro z
    simp only [hE]
    split_ifs <;> simp
  have hi : ∀ {z : ℂ}, 1 ≤ ‖z‖ → ‖z‖⁻¹ ≤ 1 := fun h => inv_le_one_of_one_le₀ h
  have hi0 : ∀ z : ℂ, 0 ≤ ‖z‖⁻¹ := fun z => inv_nonneg.2 (norm_nonneg z)
  have hsub : ‖E z - E z'‖ ≤ ‖z - z'‖ := by
    have h0 : star z ≠ 0 := by
      rw [← norm_pos_iff, norm_star]; linarith
    have h0' : star z' ≠ 0 := by
      rw [← norm_pos_iff, norm_star]; linarith
    have h1 : ‖(star z)⁻¹ - (star z')⁻¹‖ ≤ ‖z - z'‖ := by
      rw [inv_sub_inv h0 h0', norm_div, norm_mul, norm_star, norm_star, ← star_sub, norm_star,
        norm_sub_rev]
      exact div_le_self (norm_nonneg _) (one_le_mul_of_one_le_of_one_le hz hz')
    simp only [hE]
    split_ifs
    · exact h1
    · rwa [← star_sub, norm_star]
  have hsq : ∀ z : ℂ, 1 ≤ ‖z‖ → ‖(((‖z‖⁻¹ ^ 2 : ℝ)) : ℂ)‖ ≤ 1 := fun z h => by
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact pow_le_one₀ (hi0 z) (hi h)
  have hEp : ∀ z : ℂ, 1 ≤ ‖z‖ → ‖E z ^ l.natAbs‖ ≤ 1 := fun z h => by
    rw [norm_pow, hEn]
    exact pow_le_one₀ (hi0 z) (hi h)
  constructor
  · rw [hform, norm_mul k, norm_mul (E z ^ l.natAbs)]
    calc _ ≤ K * (1 * 1) := mul_le_mul hkn
          (mul_le_mul (hEp z hz) (hsq z hz) (norm_nonneg _) zero_le_one)
          (by positivity) hK0
      _ = K := by ring
  · rw [hform, hform, ← mul_sub, norm_mul]
    refine mul_le_mul hkn ?_ (norm_nonneg _) hK0
    have e : E z ^ l.natAbs * (((‖z‖⁻¹ ^ 2 : ℝ)) : ℂ) -
        E z' ^ l.natAbs * (((‖z'‖⁻¹ ^ 2 : ℝ)) : ℂ) =
        (E z ^ l.natAbs - E z' ^ l.natAbs) * (((‖z‖⁻¹ ^ 2 : ℝ)) : ℂ) +
          E z' ^ l.natAbs * (((‖z‖⁻¹ ^ 2 - ‖z'‖⁻¹ ^ 2 : ℝ)) : ℂ) := by
      push_cast
      ring
    have h2 : ‖(((‖z‖⁻¹ ^ 2 - ‖z'‖⁻¹ ^ 2 : ℝ)) : ℂ)‖ ≤ 2 * ‖z - z'‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs, sq_sub_sq, abs_mul]
      have g1 : |‖z‖⁻¹ + ‖z'‖⁻¹| ≤ 2 := by
        rw [abs_of_nonneg (add_nonneg (hi0 z) (hi0 z'))]
        linarith [hi hz, hi hz']
      have g2 : |‖z‖⁻¹ - ‖z'‖⁻¹| ≤ ‖z - z'‖ := by
        rw [← hEn, ← hEn]
        exact (abs_norm_sub_norm_le _ _).trans hsub
      exact mul_le_mul g1 g2 (abs_nonneg _) zero_le_two
    have h3 : ‖E z ^ l.natAbs - E z' ^ l.natAbs‖ ≤ l.natAbs * ‖z - z'‖ :=
      (gram_unit_pow (by rw [hEn]; exact hi hz) (by rw [hEn]; exact hi hz') _).trans
        (mul_le_mul_of_nonneg_left hsub (Nat.cast_nonneg _))
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    have g3 := mul_le_mul h3 (hsq z hz) (norm_nonneg _) (by positivity)
    have g4 := mul_le_mul (hEp z' hz') h2 (norm_nonneg _) zero_le_one
    linarith

private lemma gram_main_meas (l : ℤ) : Measurable (gram_main l) := by
  have h : Measurable (hpow l) := by
    unfold hpow
    split_ifs <;> fun_prop
  have h1 : Measurable fun z : ℂ => (star z)⁻¹ := by fun_prop
  have h2 : Measurable fun z : ℂ => (((‖z‖ ^ 2)⁻¹ : ℝ) : ℂ) := by fun_prop
  exact ((h.comp h1).mul h2).const_mul _

/-- The principal part has angular order `l`. -/
private lemma gram_main_rot (l : ℤ) (e : Circle) (z : ℂ) :
    gram_main l (e * z) = ((e ^ l : Circle) : ℂ) * gram_main l z := by
  have hs : (star (e : ℂ))⁻¹ = e := by
    rw [Complex.star_def, ← Circle.coe_inv_eq_conj, ← Circle.coe_inv, inv_inv]
  have h1 : hpow l (star ((e : ℂ) * z))⁻¹ = ((e ^ l : Circle) : ℂ) * hpow l (star z)⁻¹ := by
    rw [star_mul', mul_inv, hs]
    unfold hpow
    split_ifs with h
    · lift l to ℕ using h
      simp only [Int.natAbs_natCast, zpow_natCast, Circle.coe_pow, mul_pow]
      ring
    · obtain ⟨n, rfl⟩ : ∃ n : ℕ, l = -n := ⟨l.natAbs, by omega⟩
      simp only [Int.natAbs_neg, Int.natAbs_natCast, zpow_neg, zpow_natCast, ← inv_pow,
        Circle.coe_pow, Circle.coe_inv_eq_conj, star_mul', mul_pow, Complex.star_def]
      ring
  rw [gram_main, gram_main, h1, norm_mul, Circle.norm_coe, one_mul]
  ring

/-- The constant of the principal part is bounded for `|l| ≤ c₀ u`. -/
private lemma gram_factor (c₀ : ℝ) : ∃ K : ℝ, 0 < K ∧ ∀ (u : ℝ) (l : ℤ), 1 ≤ u →
    |(l : ℝ)| ≤ c₀ * u → (l.natAbs.factorial : ℝ) / (2 * powNorm l.natAbs) ≤ K := by
  obtain ⟨c, C, hc, hC, h⟩ := symMain_at c₀
  refine ⟨C * Real.exp (2 * c₀ + 4), by positivity, fun u l hu hl => ?_⟩
  have hu0 : 0 < u := by linarith
  have hr : 0 ≤ 2 / u := by positivity
  have hr1 : 0 < 1 + 2 / u := by positivity
  have hlen : lenR (1 + 2 / u, 0) = 1 + 2 / u := by
    rw [lenR]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
    exact Real.sqrt_sq hr1.le
  have h23 : 2 / u ≤ 3 / u := div_le_div_of_nonneg_right (by norm_num) hu0.le
  obtain ⟨-, -, -, h4⟩ := h u (1 + 2 / u, 0) l hu hlen.ge (by rw [hlen]; linarith) hl
  have hd := gram_powNorm_pos l.natAbs
  have hz : ‖(⟨1 + 2 / u, 0⟩ : ℂ)‖ = 1 + 2 / u := by
    rw [show (⟨1 + 2 / u, 0⟩ : ℂ) = ((1 + 2 / u : ℝ) : ℂ) from rfl, Complex.norm_real,
      Real.norm_of_nonneg hr1.le]
  have hval : ‖symMain (lenR (1 + 2 / u, 0)) (1 + 2 / u, 0) l‖ =
      (l.natAbs.factorial : ℝ) / (2 * powNorm l.natAbs) * ((1 + 2 / u)⁻¹) ^ (l.natAbs + 2) := by
    rw [gram_main_eq (by rw [hlen]; exact hr1)]
    simp only [gram_main, hpow, norm_mul, norm_pow, norm_div, Complex.norm_I, one_pow,
      Complex.norm_natCast, Complex.norm_two, Complex.norm_real]
    rw [Real.norm_of_nonneg hd.le, Real.norm_of_nonneg (inv_nonneg.2 (sq_nonneg _)), hz]
    have : ‖(if 0 ≤ l then (star (⟨1 + 2 / u, 0⟩ : ℂ))⁻¹
        else star (star (⟨1 + 2 / u, 0⟩ : ℂ))⁻¹)‖ = (1 + 2 / u)⁻¹ := by
      split_ifs <;> simp only [norm_inv, norm_star, hz]
    rw [this, pow_add]
    field_simp
  rw [hval] at h4
  have h5 : (1 + 2 / u) ^ (l.natAbs + 2) ≤ Real.exp (2 * c₀ + 4) := by
    have g1 : 1 + 2 / u ≤ Real.exp (2 / u) := by
      rw [add_comm]; exact Real.add_one_le_exp _
    refine (pow_le_pow_left₀ hr1.le g1 _).trans ?_
    rw [← Real.exp_natCast_mul, Real.exp_le_exp, mul_div_assoc', div_le_iff₀ hu0]
    have g2 : (l.natAbs : ℝ) = |(l : ℝ)| := by rw [Nat.cast_natAbs, Int.cast_abs]
    push_cast
    rw [g2]
    nlinarith
  rw [inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity)] at h4
  exact h4.trans (mul_le_mul_of_nonneg_left h5 hC.le)

/-- Two principal parts of different angular order are almost orthogonal on the annulus: the
integral vanishes by rotation, the cells and the boundary cost `O(u / (N δ))`,
§28.3 [sub:signal-3]. -/
private lemma gram_offdiag (c₀ : ℝ) (hc₀ : 0 ≤ c₀) : ∃ K : ℝ, 0 < K ∧
    ∀ (N : ℕ) [NeZero N] (u δ : ℝ) (l l' : ℤ), 2 ≤ u → 0 < δ → δ ≤ 1 / 4 → 26 * u ≤ N * δ →
    l ≠ l' → |(l : ℝ)| ≤ c₀ * u → |(l' : ℝ)| ≤ c₀ * u →
    ‖∑ κ ∈ annulus N u δ, star (symMain (lenR (scaledFreq δ κ)) (scaledFreq δ κ) l) *
      symMain (lenR (scaledFreq δ κ)) (scaledFreq δ κ) l'‖ ≤
        K * (u / (N * δ)) * (annulus N u δ).card := by
  obtain ⟨K, hK, hfac⟩ := gram_factor c₀
  refine ⟨4 * K ^ 2 * (2 * c₀ + 10), by positivity,
    fun N _ u δ l l' hu hδ hδ4 hN hll hl hl' => ?_⟩
  have hu0 : 0 < u := by linarith
  have hπ := Real.pi_gt_three
  have hπ2 := Real.pi_lt_d2
  have hR8 : 8 * u ≤ N * δ / Real.pi := by
    rw [le_div_iff₀ Real.pi_pos]
    nlinarith
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := gram_radii hu hR8
  have hmem := gram_points (N := N) hu hδ hδ4
  obtain ⟨h1, -⟩ := gram_count _ hmem g1 g2
  rw [Finset.card_image_of_injective _ gram_lift_inj, g4] at h1
  have hNδ : N * δ = N * δ / Real.pi * Real.pi := by field_simp
  obtain ⟨R, hRdef⟩ : ∃ R, R = N * δ / Real.pi := ⟨_, rfl⟩
  rw [← hRdef] at hR8 g1 g2 g3 g4 g5 g6 hmem h1 hNδ
  have hR0 : 0 < R := by linarith
  have hKl := hfac u l (by linarith) hl
  have hKl' := hfac u l' (by linarith) hl'
  set f : ℂ → ℂ := fun z => star (gram_main l (z / R)) * gram_main l' (z / R) with hf
  have hone : ∀ z : ℂ, R * (1 + 2 / u) - 1 ≤ ‖z‖ → 1 ≤ ‖z / R‖ := fun z hz => by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hR0.le, one_le_div hR0]
    linarith
  have hfm : Measurable f := by
    have h : Measurable fun z : ℂ => z / R := by fun_prop
    exact (Complex.continuous_conj.measurable.comp ((gram_main_meas l).comp h)).mul
      ((gram_main_meas l').comp h)
  have hfF : ∀ z, R * (1 + 2 / u) - 1 ≤ ‖z‖ → ‖f z‖ ≤ K ^ 2 := fun z hz => by
    have h2 := (gram_main_bounds hKl (hone z hz) (hone z hz)).1
    have h3 := (gram_main_bounds hKl' (hone z hz) (hone z hz)).1
    rw [hf, norm_mul, norm_star, sq]
    exact mul_le_mul h2 h3 (norm_nonneg _) hK.le
  have hj : (l.natAbs : ℝ) ≤ c₀ * u := by rwa [Nat.cast_natAbs, Int.cast_abs]
  have hj' : (l'.natAbs : ℝ) ≤ c₀ * u := by rwa [Nat.cast_natAbs, Int.cast_abs]
  have hfℓ : ∀ z w, R * (1 + 2 / u) - 1 ≤ ‖z‖ → R * (1 + 2 / u) - 1 ≤ ‖w‖ → ‖z - w‖ ≤ 1 →
      ‖f z - f w‖ ≤ K ^ 2 * ((2 * c₀ + 2) * (u / R)) := by
    intro z w hz hw hzw
    obtain ⟨a1, a2⟩ := gram_main_bounds hKl (hone z hz) (hone w hw)
    obtain ⟨-, b2⟩ := gram_main_bounds hKl' (hone z hz) (hone w hw)
    have b1 := (gram_main_bounds hKl' (hone w hw) (hone w hw)).1
    have a3 := (gram_main_bounds hKl (hone z hz) (hone z hz)).1
    have hs : ‖z / R - w / R‖ ≤ 1 / R := by
      rw [← sub_div, norm_div, Complex.norm_real, Real.norm_of_nonneg hR0.le]
      exact div_le_div_of_nonneg_right hzw hR0.le
    have e : f z - f w =
        star (gram_main l (z / R)) * (gram_main l' (z / R) - gram_main l' (w / R)) +
        star (gram_main l (z / R) - gram_main l (w / R)) * gram_main l' (w / R) := by
      rw [hf, star_sub]
      ring
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_star, norm_star]
    have c2 : K * ((l'.natAbs + 2) * ‖z / R - w / R‖) ≤ K * ((c₀ * u + 2) * (1 / R)) := by
      gcongr
    have c1 : K * ((l.natAbs + 2) * ‖z / R - w / R‖) ≤ K * ((c₀ * u + 2) * (1 / R)) := by
      gcongr
    have d1 := mul_le_mul a3 (b2.trans c2) (norm_nonneg _) hK.le
    have d2 := mul_le_mul (a2.trans c1) b1 (norm_nonneg _) (by positivity)
    have d3 : K * (K * ((c₀ * u + 2) * (1 / R))) + K * ((c₀ * u + 2) * (1 / R)) * K =
        K ^ 2 * ((2 * c₀ * u + 4) * (1 / R)) := by ring
    have d4 : K ^ 2 * ((2 * c₀ * u + 4) * (1 / R)) ≤ K ^ 2 * (((2 * c₀ + 2) * u) * (1 / R)) := by
      gcongr
      linarith
    have d5 : K ^ 2 * (((2 * c₀ + 2) * u) * (1 / R)) = K ^ 2 * ((2 * c₀ + 2) * (u / R)) := by ring
    linarith
  have hint : ∫ z in {z : ℂ | R * (1 + 2 / u) ≤ ‖z‖ ∧ ‖z‖ ≤ R * (1 + 3 / u)}, f z = 0 := by
    have hne : ((l' - l : ℤ) : ℝ) ≠ 0 := by
      exact_mod_cast sub_ne_zero.2 hll.symm
    refine gram_rotation (Circle.exp (Real.pi / ((l' - l : ℤ) : ℝ))) (ω := -1) (by norm_num) ?_
    intro z
    have h2 : ∀ m : ℤ, gram_main m (Circle.exp (Real.pi / ((l' - l : ℤ) : ℝ)) * z / R) =
        ((Circle.exp (Real.pi / ((l' - l : ℤ) : ℝ)) ^ m : Circle) : ℂ) * gram_main m (z / R) :=
      fun m => by rw [mul_div_assoc, gram_main_rot]
    have h3 : star (((Circle.exp (Real.pi / ((l' - l : ℤ) : ℝ)) ^ l : Circle)) : ℂ) *
        ((Circle.exp (Real.pi / ((l' - l : ℤ) : ℝ)) ^ l' : Circle) : ℂ) = -1 := by
      rw [Complex.star_def, ← Circle.coe_inv_eq_conj, ← Circle.coe_mul, ← zpow_neg, ← zpow_add,
        neg_add_eq_sub, ← Circle.exp_intCast_mul, mul_div_cancel₀ _ hne, Circle.coe_exp,
        Complex.exp_pi_mul_I]
    simp only [hf, h2, star_mul']
    linear_combination (star (gram_main l (z / R)) * gram_main l' (z / R)) * h3
  have h := gram_cells _ hmem g1 (by linarith) (sq_nonneg K) hfm hfF hfℓ
  rw [hint, sub_zero, Finset.sum_image fun _ _ _ _ h => gram_lift_inj h,
    Finset.card_image_of_injective _ gram_lift_inj] at h
  have hterm : ∀ κ ∈ annulus N u δ, star (symMain (lenR (scaledFreq δ κ)) (scaledFreq δ κ) l) *
      symMain (lenR (scaledFreq δ κ)) (scaledFreq δ κ) l' =
      f ⟨((lift κ).1 : ℝ), ((lift κ).2 : ℝ)⟩ := by
    intro κ hκ
    have h2 := ((hmem _).1 (Finset.mem_image_of_mem lift hκ)).1
    have h3 : 0 < lenR (scaledFreq δ κ) := by
      rw [gram_lenR_freq hδ, ← hRdef]
      exact div_pos (by linarith) hR0
    have h4 : (⟨(scaledFreq δ κ).1, (scaledFreq δ κ).2⟩ : ℂ) =
        ⟨((lift κ).1 : ℝ), ((lift κ).2 : ℝ)⟩ / (R : ℂ) := by
      have hN0 : (N : ℝ) * δ ≠ 0 := by rw [hNδ]; positivity
      apply Complex.ext
      · rw [Complex.div_ofReal_re, hRdef, scaledFreq]
        field_simp
      · rw [Complex.div_ofReal_im, hRdef, scaledFreq]
        field_simp
    rw [gram_main_eq h3, gram_main_eq h3, h4]
  rw [Finset.sum_congr rfl hterm]
  refine h.trans ?_
  have hc : 4 * Real.pi * (R * (1 + 2 / u) + R * (1 + 3 / u)) ≤
      8 * (u / R) * (annulus N u δ).card := by
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h1 (by positivity))
    field_simp
    ring
  have hq : u / R ≤ 4 * (u / (N * δ)) := by
    have e : u / R = Real.pi * (u / (N * δ)) := by
      rw [hNδ]
      field_simp
    rw [e]
    have : 0 ≤ u / (N * δ) := by rw [hNδ]; positivity
    exact mul_le_mul_of_nonneg_right (by linarith) this
  have hcard : (0 : ℝ) ≤ (annulus N u δ).card := Nat.cast_nonneg _
  calc _ ≤ K ^ 2 * ((2 * c₀ + 2) * (u / R)) * (annulus N u δ).card +
        8 * (u / R) * (annulus N u δ).card * K ^ 2 :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_right hc (sq_nonneg K))
    _ = K ^ 2 * (2 * c₀ + 10) * (annulus N u δ).card * (u / R) := by ring
    _ ≤ K ^ 2 * (2 * c₀ + 10) * (annulus N u δ).card * (4 * (u / (N * δ))) :=
        mul_le_mul_of_nonneg_left hq (mul_nonneg (by positivity) hcard)
    _ = _ := by ring

/-! ### The matrix of the columns -/

/-- A matrix close to a diagonal one, entry by entry, is bounded below on every vector. -/
private lemma gram_form {ι σ : Type*} [DecidableEq ι] (I : Finset ι) (S : Finset σ)
    (Φ : ι → σ → ℂ) (v : ι → ℂ) (D : ι → ℝ) {d e : ℝ} (he : 0 ≤ e) (hd : ∀ i ∈ I, d ≤ D i)
    (h : ∀ i ∈ I, ∀ j ∈ I,
      ‖(∑ κ ∈ S, star (Φ i κ) * Φ j κ) - (if i = j then (D i : ℂ) else 0)‖ ≤ e) :
    (d - I.card * e) * ∑ i ∈ I, ‖v i‖ ^ 2 ≤ ∑ κ ∈ S, ‖∑ i ∈ I, v i * Φ i κ‖ ^ 2 := by
  set V : ℝ := ∑ i ∈ I, ‖v i‖ ^ 2 with hV
  have hexp : (((∑ κ ∈ S, ‖∑ i ∈ I, v i * Φ i κ‖ ^ 2) - ∑ i ∈ I, D i * ‖v i‖ ^ 2 : ℝ) : ℂ) =
      ∑ i ∈ I, ∑ j ∈ I, star (v i) * v j *
        ((∑ κ ∈ S, star (Φ i κ) * Φ j κ) - (if i = j then (D i : ℂ) else 0)) := by
    have e1 : ∀ κ, ((‖∑ i ∈ I, v i * Φ i κ‖ : ℂ)) ^ 2 =
        ∑ i ∈ I, ∑ j ∈ I, star (v i) * v j * (star (Φ i κ) * Φ j κ) := by
      intro κ
      rw [← Complex.conj_mul', map_sum, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      simp only [Complex.star_def, map_mul]
      ring
    push_cast
    simp only [e1, mul_sub, Finset.sum_sub_distrib]
    congr 1
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => (Finset.mul_sum _ _ _).symm
    · refine Finset.sum_congr rfl fun i hi => ?_
      simp only [mul_ite, mul_zero, Finset.sum_ite_eq, hi, ite_true]
      rw [Complex.star_def, Complex.conj_mul']
      ring
  have hbound : |(∑ κ ∈ S, ‖∑ i ∈ I, v i * Φ i κ‖ ^ 2) - ∑ i ∈ I, D i * ‖v i‖ ^ 2| ≤
      I.card * e * V := by
    rw [← Real.norm_eq_abs, ← Complex.norm_real, hexp]
    calc _ ≤ ∑ i ∈ I, ∑ j ∈ I, ‖v i‖ * ‖v j‖ * e := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj => ?_)
          rw [norm_mul, norm_mul, norm_star]
          exact mul_le_mul_of_nonneg_left (h i hi j hj) (by positivity)
      _ = (∑ i ∈ I, ‖v i‖) ^ 2 * e := by
          rw [sq, Finset.sum_mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ => (Finset.sum_mul _ _ _).symm
      _ ≤ (I.card * V) * e := mul_le_mul_of_nonneg_right sq_sum_le_card_mul_sum_sq he
      _ = _ := by ring
  have hdiag : d * V ≤ ∑ i ∈ I, D i * ‖v i‖ ^ 2 := by
    rw [hV, Finset.mul_sum]
    exact Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_right (hd i hi) (sq_nonneg _)
  have := (abs_le.1 hbound).1
  linarith

/-- The random factor of a column of (28.2) [eq:P20]: `Z_{q - k}` for the family, `1` for the
profile. -/
def gram_field {N : ℕ} [NeZero N] (X : Site N → ℝ) (k : Option (Site N)) (κ : Site N) : ℂ :=
  k.elim 1 fun μ => dft X (lift κ - lift μ)

/-- The momentum of a column of (28.2) [eq:P20]: `(q - k) / K` for the family, `-q / K` for the
profile. -/
def gram_mom {N : ℕ} (δ : ℝ) (k : Option (Site N)) (κ : Site N) : ℝ × ℝ :=
  k.elim (-scaledFreq δ κ) fun μ => scaledFreq δ κ - scaledFreq δ μ

/-- One reading of a harmonic polynomial is the sum of the readings of its powers. -/
private lemma gram_read {δ : ℝ} (hδ : 0 < δ) {a : ℝ × ℝ} (ha : a ≠ 0)
    (h₁ : δ * |a.1| ≤ Real.pi / 2) (h₂ : δ * |a.2| ≤ Real.pi / 2) (p : ℝ × ℝ) (J : ℕ)
    (c : ℤ → ℂ) : readT δ a p (harmPoly J c) =
      ∑ l ∈ Finset.Icc (-(J : ℤ)) J, c l * symRead δ a p l := by
  have hs : ∀ l : ℤ, Summable fun n : Plane => (greenQ δ a n : ℂ) *
      Complex.exp (Complex.I * ((δ * (p.1 * n.1 + p.2 * n.2) : ℝ) : ℂ)) *
        hpow l (latPt δ n) := by
    intro l
    refine Summable.of_norm ((readT_hpow hδ ha h₁ h₂ p l).1.abs.congr fun n => ?_)
    rw [norm_mul, norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (norm_nonneg (hpow l _))]
  have h : ∀ l : ℤ, c l * symRead δ a p l = (δ : ℂ) ^ 2 * ∑' n : Plane, c l *
      ((greenQ δ a n : ℂ) * Complex.exp (Complex.I * ((δ * (p.1 * n.1 + p.2 * n.2) : ℝ) : ℂ)) *
        hpow l (latPt δ n)) := by
    intro l
    rw [← (readT_hpow hδ ha h₁ h₂ p l).2, readT, tsum_mul_left]
    ring
  simp only [h]
  rw [← Finset.mul_sum, ← Summable.tsum_finsetSum fun l _ => (hs l).mul_left (c l), readT]
  congr 1
  refine tsum_congr fun n => ?_
  rw [harmPoly, Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ => by ring

/-- One pair of columns: the averaged product is close to its mean. -/
private lemma gram_entry : ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) [NeZero N] (S : Finset (Site N)),
    S.Nonempty → ∀ (C₁ : ℝ) (f g : Site N → ℂ), 0 < C₁ → (∀ κ ∈ S, ‖f κ‖ ≤ C₁) →
    (∀ κ ∈ S, ‖g κ‖ ≤ C₁) → ∀ (k k' : Option (Site N)) (s : ℝ), 0 ≤ s →
    stdGauss (Site N) {X | C₁ ^ 2 * (C * s / Real.sqrt S.card) * S.card <
        ‖(∑ κ ∈ S, star (gram_field X k κ * f κ) * (gram_field X k' κ * g κ)) -
          if k = k' then ∑ κ ∈ S, star (f κ) * g κ else 0‖} ≤
      ENNReal.ofReal (C * Real.exp (-s)) := by
  obtain ⟨C, hC, h⟩ := column_fluctuation
  refine ⟨C, hC, fun N _ S hS C₁ f g hC₁ hf hg k k' s hs => ?_⟩
  have hc : 0 < (S.card : ℝ) := Nat.cast_pos.2 hS.card_pos
  have hc' : (S.card : ℂ) ≠ 0 := by exact_mod_cast hS.card_pos.ne'
  have hC1' : ((C₁ ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by positivity)
  have hsite : ∀ κ : Site N, (toSite (lift κ) : Site N) = κ := fun κ => by
    simp [toSite, lift, ZMod.coe_valMinAbs]
  -- the weight of the pair
  have hbd : ∀ F G : Site N → ℂ, (∀ κ ∈ S, ‖F κ‖ ≤ C₁) → (∀ κ ∈ S, ‖G κ‖ ≤ C₁) →
      ∃ β : Site N → ℂ, (∀ κ, ‖β κ‖ ≤ 1) ∧
        ∀ κ ∈ S, star (F κ) * G κ = ((C₁ ^ 2 : ℝ) : ℂ) * β κ := by
    intro F G hF hG
    classical
    refine ⟨fun κ => if κ ∈ S then star (F κ) * G κ / ((C₁ ^ 2 : ℝ) : ℂ) else 0, fun κ => ?_,
      fun κ hκ => ?_⟩
    · by_cases hκ : κ ∈ S
      · simp only [hκ, ite_true]
        rw [norm_div, norm_mul, norm_star, Complex.norm_real, Real.norm_of_nonneg (by positivity),
          div_le_one (by positivity), sq]
        exact mul_le_mul (hF κ hκ) (hG κ hκ) (norm_nonneg _) hC₁.le
      · simp [hκ]
    · simp only [hκ, ite_true]
      field_simp
  -- the scale of the pair
  have hscale : ∀ (W Y : ℂ) (r : ℝ), W = ((C₁ ^ 2 : ℝ) : ℂ) * (S.card * Y) →
      C₁ ^ 2 * r * S.card < ‖W‖ → r < ‖Y‖ := by
    intro W Y r hW hlt
    rw [hW, norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_real,
      Real.norm_of_nonneg (by positivity), mul_assoc] at hlt
    have h1 := lt_of_mul_lt_mul_left hlt (by positivity)
    rw [mul_comm] at h1
    exact lt_of_mul_lt_mul_left h1 hc.le
  have hlin : ∀ (μ : Site N) (F G : Site N → ℂ), (∀ κ ∈ S, ‖F κ‖ ≤ C₁) →
      (∀ κ ∈ S, ‖G κ‖ ≤ C₁) →
      stdGauss (Site N) {X | C₁ ^ 2 * (C * s / Real.sqrt S.card) * S.card <
        ‖∑ κ ∈ S, star (F κ) * G κ * dft X (lift κ - lift μ)‖} ≤
        ENNReal.ofReal (C * Real.exp (-s)) := by
    intro μ F G hF hG
    obtain ⟨β, hβ, hβ2⟩ := hbd F G hF hG
    refine (measure_mono fun X hX => ?_).trans (h N S hS β hβ (lift μ) (lift μ) s hs).2
    refine hscale _ _ _ ?_ hX
    rw [mul_inv_cancel_left₀ hc', Finset.mul_sum]
    refine Finset.sum_congr rfl fun κ hκ => ?_
    rw [hβ2 κ hκ, mul_assoc]
  rcases k with _ | μ <;> rcases k' with _ | μ'
  · refine le_of_eq_of_le ?_ zero_le
    refine (congrArg _ (Set.eq_empty_of_forall_notMem fun X => ?_)).trans measure_empty
    simp only [gram_field, Option.elim_none, one_mul, ite_true, sub_self, norm_zero,
      Set.mem_ofPred_eq, not_lt]
    positivity
  · refine le_trans (le_of_eq ?_) (hlin μ' f g hf hg)
    congr 2 with X
    simp only [gram_field, Option.elim_none, Option.elim_some, one_mul, reduceCtorEq, ite_false,
      sub_zero]
    rw [Finset.sum_congr rfl fun κ _ => show star (f κ) * (dft X (lift κ - lift μ') * g κ) =
      star (f κ) * g κ * dft X (lift κ - lift μ') by ring]
  · refine le_trans (le_of_eq ?_) (hlin μ g f hg hf)
    congr 2 with X
    simp only [gram_field, Option.elim_none, Option.elim_some, one_mul, reduceCtorEq, ite_false,
      sub_zero]
    rw [← norm_star, star_sum, Finset.sum_congr rfl fun κ _ =>
      show star (star (dft X (lift κ - lift μ) * f κ) * g κ) =
        star (g κ) * f κ * dft X (lift κ - lift μ) by
          rw [star_mul', star_star]; ring]
  · obtain ⟨β, hβ, hβ2⟩ := hbd f g hf hg
    refine (measure_mono fun X hX => ?_).trans (h N S hS β hβ (lift μ) (lift μ') s hs).1
    refine hscale _ _ _ ?_ hX
    rw [mul_sub, mul_inv_cancel_left₀ hc', mul_sub, Finset.mul_sum]
    simp only [gram_field, Option.elim_some, Option.some.injEq, hsite]
    congr 1
    · refine Finset.sum_congr rfl fun κ hκ => ?_
      rw [star_mul', show star (dft X (lift κ - lift μ)) * star (f κ) *
        (dft X (lift κ - lift μ') * g κ) = star (f κ) * g κ * star (dft X (lift κ - lift μ)) *
          dft X (lift κ - lift μ') by ring, hβ2 κ hκ]
      ring
    · split_ifs
      · rw [mul_inv_cancel_left₀ hc', Finset.mul_sum]
        exact Finset.sum_congr rfl hβ2
      · simp

/-! ### The columns on the annulus -/

private lemma gram_annulus {N : ℕ} [NeZero N] {u δ : ℝ} (hu : 2 ≤ u) (hδ : 0 < δ)
    (hδ4 : δ ≤ 1 / 4) {κ : Site N} (hκ : κ ∈ annulus N u δ) :
    1 + 2 / u ≤ lenR (scaledFreq δ κ) ∧ lenR (scaledFreq δ κ) ≤ 1 + 3 / u ∧
      scaledFreq δ κ ≠ 0 ∧ δ * |(scaledFreq δ κ).1| ≤ Real.pi / 2 ∧
      δ * |(scaledFreq δ κ).2| ≤ Real.pi / 2 := by
  have hu0 : 0 < u := by linarith
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne N))
  have hR : 0 < N * δ / Real.pi := by positivity
  obtain ⟨h1, h2⟩ := (gram_points hu hδ hδ4 _).1 (Finset.mem_image_of_mem lift hκ)
  have h3 : 1 + 2 / u ≤ lenR (scaledFreq δ κ) := by
    rw [gram_lenR_freq hδ, le_div_iff₀ hR]
    linarith
  have h4 : lenR (scaledFreq δ κ) ≤ 1 + 3 / u := by
    rw [gram_lenR_freq hδ, div_le_iff₀ hR]
    linarith
  have h5 : 3 / u ≤ 3 / 2 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hu
  have h6 : δ * lenR (scaledFreq δ κ) ≤ Real.pi / 2 := by
    have := mul_le_mul hδ4 (h4.trans (by linarith : 1 + 3 / u ≤ 5 / 2)) (Real.sqrt_nonneg _)
      (by norm_num)
    linarith [Real.pi_gt_three]
  refine ⟨h3, h4, fun h0 => ?_, ?_, ?_⟩
  · have h7 : lenR (scaledFreq δ κ) = 0 := by rw [h0]; simp [lenR]
    have h8 : 0 < 2 / u := by positivity
    linarith
  · exact (mul_le_mul_of_nonneg_left (Real.abs_le_sqrt (le_add_of_nonneg_right (sq_nonneg _)))
      hδ.le).trans h6
  · exact (mul_le_mul_of_nonneg_left (Real.abs_le_sqrt (le_add_of_nonneg_left (sq_nonneg _)))
      hδ.le).trans h6

private lemma gram_lenR_sub (a b : ℝ × ℝ) : lenR (a - b) ≤ lenR a + lenR b := by
  have h : ∀ a : ℝ × ℝ, lenR a = ‖(⟨a.1, a.2⟩ : ℂ)‖ := fun a => by
    rw [Complex.norm_def, Complex.normSq_apply, lenR]
    ring_nf
  rw [h, h, h]
  exact norm_sub_le (⟨a.1, a.2⟩ : ℂ) ⟨b.1, b.2⟩

/-- The symbols of the columns are the principal parts up to `O(u^ℓ (L / K + δ²))`, with the sign
of the reflection for the profile, §28.2 [sub:signal-2]. -/
private lemma gram_close (c₀ : ℝ) : ∃ C ℓ : ℝ, 0 < C ∧ 0 ≤ ℓ ∧
    ∀ (N : ℕ) [NeZero N] (u δ B : ℝ), 6 ≤ u → 0 < δ → δ ≤ 1 / 4 → C * u * δ ≤ 1 →
    N * δ = parK u B / 2 → parL u B / parK u B ≤ 1 / 2 → 0 < parK u B →
    ∀ κ ∈ annulus N u δ, ∀ k ∈ (lowSet N u B).insertNone, ∀ l : ℤ, |(l : ℝ)| ≤ c₀ * u →
    ‖symRead δ (scaledFreq δ κ) (gram_mom δ k κ) l - k.elim ((-1) ^ l.natAbs) (fun _ => 1) *
      symMain (lenR (scaledFreq δ κ)) (scaledFreq δ κ) l‖ ≤
        C * u ^ ℓ * (parL u B / parK u B + δ ^ 2) := by
  obtain ⟨C₁, ℓ₁, hC₁, hℓ₁, h1⟩ := symRead_approx c₀
  obtain ⟨C₂, ℓ₂, hC₂, hℓ₂, h2⟩ := symMain_lipschitz c₀
  obtain ⟨_, _, _, _, h3⟩ := symMain_at c₀
  refine ⟨C₁ + C₂, max ℓ₁ ℓ₂, by positivity, le_max_of_le_left hℓ₁,
    fun N _ u δ B hu hδ hδ4 hC hN hLK hK κ hκ k hk l hl => ?_⟩
  have hu0 : 0 < u := by linarith
  have hu1 : 1 ≤ u := by linarith
  obtain ⟨a1, a2, -, -, -⟩ := gram_annulus (by linarith) hδ hδ4 hκ
  have h36 : 3 / u ≤ 1 / 2 := by rw [div_le_iff₀ hu0]; linarith
  have h20 : 0 < 2 / u := by positivity
  have hL0 : 0 ≤ parL u B / parK u B := div_nonneg (Real.rpow_nonneg hu0.le _) hK.le
  have hp1 : u ^ ℓ₁ ≤ u ^ max ℓ₁ ℓ₂ := Real.rpow_le_rpow_of_exponent_le hu1 (le_max_left _ _)
  have hp2 : u ^ ℓ₂ ≤ u ^ max ℓ₁ ℓ₂ := Real.rpow_le_rpow_of_exponent_le hu1 (le_max_right _ _)
  have hP : 0 < u ^ max ℓ₁ ℓ₂ := Real.rpow_pos_of_pos hu0 _
  have hCδ : C₁ * u * δ ≤ 1 := le_trans (by gcongr; linarith) hC
  -- the momentum
  have hmom : lenR (gram_mom δ k κ) ≤ 2 ∧
      ‖symMain (lenR (scaledFreq δ κ)) (gram_mom δ k κ) l - k.elim ((-1) ^ l.natAbs) (fun _ => 1) *
        symMain (lenR (scaledFreq δ κ)) (scaledFreq δ κ) l‖ ≤
        C₂ * u ^ ℓ₂ * (parL u B / parK u B) := by
    rcases k with _ | μ
    · simp only [gram_mom, Option.elim_none]
      refine ⟨by simp only [lenR, Prod.fst_neg, Prod.snd_neg, neg_sq]; exact a2.trans (by linarith),
        ?_⟩
      rw [(h3 u _ l hu1 a1 a2 hl).2.1, sub_self, norm_zero]
      positivity
    · have hμ := Finset.some_mem_insertNone.1 hk
      have hμ2 : lenR (scaledFreq δ μ) ≤ parL u B / parK u B := by
        rw [gram_lenR_freq hδ, hN, div_le_div_iff₀ (by positivity) hK]
        have h4 := (Finset.mem_filter.1 hμ).2.le
        have h5 := mul_le_mul_of_nonneg_right h4 hK.le
        have e : parL u B * (parK u B / 2 / Real.pi) =
          parL u B * parK u B / (2 * Real.pi) := by field_simp
        rw [e, le_div_iff₀ (by positivity)]
        linarith
      simp only [gram_mom, Option.elim_some, one_mul]
      have h5 : lenR (scaledFreq δ κ - scaledFreq δ μ) ≤ 2 :=
        (gram_lenR_sub _ _).trans (by linarith)
      refine ⟨h5, (h2 u (lenR (scaledFreq δ κ)) _ _ l hu1 (by linarith) (by linarith) h5
        (by linarith) hl).trans ?_⟩
      refine mul_le_mul_of_nonneg_left (le_trans (le_of_eq ?_) hμ2) (by positivity)
      simp only [lenR, sub_sub_cancel_left, Prod.fst_neg, Prod.snd_neg, neg_sq]
  have h6 := h1 u δ (scaledFreq δ κ) (gram_mom δ k κ) l (by linarith) hδ hCδ a1 a2 hmom.1 hl
  refine (norm_sub_le_norm_sub_add_norm_sub _
    (symMain (lenR (scaledFreq δ κ)) (gram_mom δ k κ) l) _).trans ((add_le_add h6 hmom.2).trans ?_)
  have h7 : C₁ * u ^ ℓ₁ * δ ^ 2 ≤ C₁ * u ^ max ℓ₁ ℓ₂ * δ ^ 2 := by gcongr
  have h8 : C₂ * u ^ ℓ₂ * (parL u B / parK u B) ≤ C₂ * u ^ max ℓ₁ ℓ₂ * (parL u B / parK u B) := by
    gcongr
  have h9 : 0 ≤ C₂ * u ^ max ℓ₁ ℓ₂ * δ ^ 2 := by positivity
  have h10 : 0 ≤ C₁ * u ^ max ℓ₁ ℓ₂ * (parL u B / parK u B) := by positivity
  linarith

/-- The parenthesis of (28.2) [eq:P20] as a sum over the columns. -/
private lemma gram_rowRead {N : ℕ} [NeZero N] {u δ B : ℝ} (hu : 2 ≤ u) (hδ : 0 < δ)
    (hδ4 : δ ≤ 1 / 4) (J : ℕ) (X : Site N → ℝ) (c : Site N → ℤ → ℂ) (q : ℤ → ℂ) {κ : Site N}
    (hκ : κ ∈ annulus N u δ) : rowRead δ u B J X c q κ =
      ∑ i ∈ (lowSet N u B).insertNone ×ˢ Finset.Icc (-(J : ℤ)) J, i.1.elim q c i.2 *
        (gram_field X i.1 κ * symRead δ (scaledFreq δ κ) (gram_mom δ i.1 κ) i.2) := by
  obtain ⟨-, -, a1, a2, a3⟩ := gram_annulus hu hδ hδ4 hκ
  rw [Finset.sum_product, Finset.sum_insertNone, rowRead, add_comm]
  simp only [gram_field, gram_mom, Option.elim_none, Option.elim_some, one_mul]
  congr 1
  · exact gram_read hδ a1 a2 a3 _ J q
  · refine Finset.sum_congr rfl fun μ _ => ?_
    rw [gram_read hδ a1 a2 a3 _ J (c μ), Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by ring

private lemma gram_coef {N : ℕ} [NeZero N] {u B : ℝ} (J : ℕ) (c : Site N → ℤ → ℂ) (q : ℤ → ℂ)
    (hc : ∀ κ ∉ lowSet N u B, ∀ l, c κ l = 0) :
    ∑ i ∈ (lowSet N u B).insertNone ×ˢ Finset.Icc (-(J : ℤ)) J, ‖i.1.elim q c i.2‖ ^ 2 =
      (∑ κ, coefSq J (c κ)) + coefSq J q := by
  rw [Finset.sum_product, Finset.sum_insertNone, add_comm]
  simp only [Option.elim_none, Option.elim_some, coefSq]
  congr 1
  refine Finset.sum_subset (Finset.subset_univ _) fun κ _ hκ => ?_
  exact Finset.sum_eq_zero fun l _ => by simp [hc κ hκ l]

/-! ### The Gram bound -/

private lemma gram_prod_close {S m S' m' σ σ' : ℂ} {C η : ℝ} (hσ : ‖σ‖ = 1) (hσ' : ‖σ'‖ = 1)
    (hη1 : η ≤ 1) (h : ‖S - σ * m‖ ≤ η) (h' : ‖S' - σ' * m'‖ ≤ η)
    (hm : ‖m‖ ≤ C) (hm' : ‖m'‖ ≤ C) :
    ‖star S * S' - star σ * σ' * (star m * m')‖ ≤ (2 * C + 1) * η := by
  have hη0 : 0 ≤ η := (norm_nonneg _).trans h
  have hC : 0 ≤ C := (norm_nonneg _).trans hm
  have e : star S * S' - star σ * σ' * (star m * m') =
      star (S - σ * m) * (S' - σ' * m') + star (S - σ * m) * (σ' * m') +
        star (σ * m) * (S' - σ' * m') := by
    simp only [star_sub, star_mul']
    ring
  have n1 : ‖σ * m‖ ≤ C := by rwa [norm_mul, hσ, one_mul]
  have n2 : ‖σ' * m'‖ ≤ C := by rwa [norm_mul, hσ', one_mul]
  rw [e]
  refine (norm_add₃_le).trans ?_
  rw [norm_mul (star (S - σ * m)), norm_mul (star (S - σ * m)), norm_mul (star (σ * m)),
    norm_star, norm_star]
  have b1 := mul_le_mul h (h'.trans hη1) (norm_nonneg _) hη0
  have b2 := mul_le_mul h n2 (norm_nonneg _) hη0
  have b3 := mul_le_mul n1 h' (norm_nonneg _) hC
  linarith

/-- The Gram bound at a field for which all averaged products are close to their means. -/
private lemma gram_det {N : ℕ} [NeZero N] {u δ B c₀ c₁ C₁ η K t : ℝ} (hu : 2 ≤ u) (hδ : 0 < δ)
    (hδ4 : δ ≤ 1 / 4) {J : ℕ} (hJ : (J : ℝ) ≤ c₀ * u) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (hC₁ : 0 < C₁)
    (hc₁ : 0 < c₁) (hK : 0 ≤ K) (ht : 0 ≤ t)
    (hmain : ∀ κ ∈ annulus N u δ, ∀ l : ℤ, |(l : ℝ)| ≤ c₀ * u →
      c₁ * (1 + u) ^ (-(1 / 4) : ℝ) ≤ ‖symMain (lenR (scaledFreq δ κ)) (scaledFreq δ κ) l‖ ∧
        ‖symMain (lenR (scaledFreq δ κ)) (scaledFreq δ κ) l‖ ≤ C₁)
    (hoff : ∀ l l' : ℤ, l ≠ l' → |(l : ℝ)| ≤ c₀ * u → |(l' : ℝ)| ≤ c₀ * u →
      ‖∑ κ ∈ annulus N u δ, star (symMain (lenR (scaledFreq δ κ)) (scaledFreq δ κ) l) *
        symMain (lenR (scaledFreq δ κ)) (scaledFreq δ κ) l'‖ ≤ K * (annulus N u δ).card)
    (hclose : ∀ κ ∈ annulus N u δ, ∀ k ∈ (lowSet N u B).insertNone, ∀ l : ℤ, |(l : ℝ)| ≤ c₀ * u →
      ‖symRead δ (scaledFreq δ κ) (gram_mom δ k κ) l - k.elim ((-1) ^ l.natAbs) (fun _ => 1) *
        symMain (lenR (scaledFreq δ κ)) (scaledFreq δ κ) l‖ ≤ η)
    (X : Site N → ℝ)
    (hX : ∀ i ∈ (lowSet N u B).insertNone ×ˢ Finset.Icc (-(J : ℤ)) J,
      ∀ j ∈ (lowSet N u B).insertNone ×ˢ Finset.Icc (-(J : ℤ)) J,
      ‖(∑ κ ∈ annulus N u δ,
          star (gram_field X i.1 κ * symRead δ (scaledFreq δ κ) (gram_mom δ i.1 κ) i.2) *
            (gram_field X j.1 κ * symRead δ (scaledFreq δ κ) (gram_mom δ j.1 κ) j.2)) -
          if i.1 = j.1 then ∑ κ ∈ annulus N u δ,
            star (symRead δ (scaledFreq δ κ) (gram_mom δ i.1 κ) i.2) *
              symRead δ (scaledFreq δ κ) (gram_mom δ j.1 κ) j.2 else 0‖ ≤
        t * (annulus N u δ).card)
    (c : Site N → ℤ → ℂ) (q : ℤ → ℂ) (hc : ∀ κ ∉ lowSet N u B, ∀ l, c κ l = 0) :
    ((annulus N u δ).card * (c₁ ^ 2 * (1 + u) ^ (-(1 / 2) : ℝ) - 2 * C₁ * η) -
        ((lowSet N u B).insertNone ×ˢ Finset.Icc (-(J : ℤ)) J).card *
          ((t + K + (2 * C₁ + 1) * η) * (annulus N u δ).card)) *
        ((∑ κ, coefSq J (c κ)) + coefSq J q) ≤
      ∑ κ ∈ annulus N u δ, ‖rowRead δ u B J X c q κ‖ ^ 2 := by
  classical
  have hu0 : 0 < u := by linarith
  have hcard : (0 : ℝ) ≤ (annulus N u δ).card := Nat.cast_nonneg _
  have hle : ∀ l ∈ Finset.Icc (-(J : ℤ)) J, |(l : ℝ)| ≤ c₀ * u := by
    intro l hl
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hl
    refine le_trans ?_ hJ
    rw [abs_le]
    exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
  have hsign : ∀ (k : Option (Site N)) (l : ℤ),
      ‖(k.elim ((-1) ^ l.natAbs) (fun _ => 1) : ℂ)‖ = 1 := by
    intro k l
    rcases k with _ | μ <;> simp
  have hrow : ∑ κ ∈ annulus N u δ, ‖rowRead δ u B J X c q κ‖ ^ 2 = ∑ κ ∈ annulus N u δ,
      ‖∑ i ∈ (lowSet N u B).insertNone ×ˢ Finset.Icc (-(J : ℤ)) J, i.1.elim q c i.2 *
        (gram_field X i.1 κ * symRead δ (scaledFreq δ κ) (gram_mom δ i.1 κ) i.2)‖ ^ 2 :=
    Finset.sum_congr rfl fun κ hκ => by rw [gram_rowRead hu hδ hδ4 J X c q hκ]
  rw [← gram_coef J c q hc, hrow]
  refine gram_form _ _ (fun (i : Option (Site N) × ℤ) κ => gram_field X i.1 κ *
    symRead δ (scaledFreq δ κ) (gram_mom δ i.1 κ) i.2) (fun i => i.1.elim q c i.2)
    (fun i : Option (Site N) × ℤ => ∑ κ ∈ annulus N u δ,
      ‖symRead δ (scaledFreq δ κ) (gram_mom δ i.1 κ) i.2‖ ^ 2) (by positivity) ?_ ?_
  · -- the diagonal
    intro i hi
    obtain ⟨hi1, hi2⟩ := Finset.mem_product.1 hi
    rw [← nsmul_eq_mul]
    refine Finset.card_nsmul_le_sum _ _ _ fun κ hκ => ?_
    have h1 := hclose κ hκ i.1 hi1 i.2 (hle _ hi2)
    obtain ⟨h2, h3⟩ := hmain κ hκ i.2 (hle _ hi2)
    have h4 : ‖symMain (lenR (scaledFreq δ κ)) (scaledFreq δ κ) i.2‖ -
        ‖symRead δ (scaledFreq δ κ) (gram_mom δ i.1 κ) i.2‖ ≤ η := by
      have h5 := (norm_sub_norm_le _ _).trans ((norm_sub_rev _ _).trans_le h1)
      rwa [norm_mul, hsign, one_mul] at h5
    have h6 : c₁ ^ 2 * (1 + u) ^ (-(1 / 2) : ℝ) ≤
        ‖symMain (lenR (scaledFreq δ κ)) (scaledFreq δ κ) i.2‖ ^ 2 := by
      have h7 := pow_le_pow_left₀ (by positivity) h2 2
      rwa [mul_pow, ← Real.rpow_mul_natCast (by positivity),
        show -(1 / 4) * ((2 : ℕ) : ℝ) = -(1 / 2) by norm_num] at h7
    have h8 := norm_nonneg (symMain (lenR (scaledFreq δ κ)) (scaledFreq δ κ) i.2)
    have h9 := norm_nonneg (symRead δ (scaledFreq δ κ) (gram_mom δ i.1 κ) i.2)
    refine (sub_le_sub_right h6 _).trans ?_
    generalize ‖symMain (lenR (scaledFreq δ κ)) (scaledFreq δ κ) i.2‖ = m at *
    generalize ‖symRead δ (scaledFreq δ κ) (gram_mom δ i.1 κ) i.2‖ = s at *
    have k1 : m * η ≤ C₁ * η := mul_le_mul_of_nonneg_right h3 hη0
    rcases le_total m s with hms | hms
    · nlinarith [mul_nonneg hC₁.le hη0]
    · nlinarith
  · -- the entries
    intro i hi j hj
    obtain ⟨hi1, hi2⟩ := Finset.mem_product.1 hi
    obtain ⟨hj1, hj2⟩ := Finset.mem_product.1 hj
    have h1 := hX i hi j hj
    refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add h1 (?_ : _ ≤
      (K + (2 * C₁ + 1) * η) * (annulus N u δ).card)).trans (le_of_eq (by ring)))
    have h0 : 0 ≤ (K + (2 * C₁ + 1) * η) * (annulus N u δ).card := by positivity
    by_cases h2 : i.1 = j.1
    · by_cases h3 : i.2 = j.2
      · have hij : i = j := Prod.ext h2 h3
        subst hij
        simp only [ite_true]
        refine le_of_eq_of_le ?_ h0
        rw [norm_eq_zero, sub_eq_zero]
        push_cast
        exact Finset.sum_congr rfl fun κ _ => Complex.conj_mul' _
      · have hij : i ≠ j := fun h => h3 (congrArg Prod.snd h)
        simp only [h2, hij, ite_true, ite_false, sub_zero]
        obtain ⟨σ, hσ⟩ : ∃ σ : ℂ, σ = star (j.1.elim ((-1) ^ i.2.natAbs) (fun _ => 1)) *
          j.1.elim ((-1) ^ j.2.natAbs) (fun _ => 1) := ⟨_, rfl⟩
        have hσ1 : ‖σ‖ = 1 := by rw [hσ, norm_mul, norm_star, hsign, hsign, one_mul]
        have h4 := hoff i.2 j.2 h3 (hle _ hi2) (hle _ hj2)
        have h5 : ‖∑ κ ∈ annulus N u δ,
            (star (symRead δ (scaledFreq δ κ) (gram_mom δ j.1 κ) i.2) *
              symRead δ (scaledFreq δ κ) (gram_mom δ j.1 κ) j.2 -
            σ * (star (symMain (lenR (scaledFreq δ κ)) (scaledFreq δ κ) i.2) *
              symMain (lenR (scaledFreq δ κ)) (scaledFreq δ κ) j.2))‖ ≤
            (annulus N u δ).card * ((2 * C₁ + 1) * η) := by
          rw [← nsmul_eq_mul]
          refine norm_sum_le_of_le _ (fun κ hκ => ?_) |>.trans_eq (Finset.sum_const _)
          rw [hσ]
          exact gram_prod_close (hsign _ _) (hsign _ _) hη1
            (hclose κ hκ j.1 hj1 i.2 (hle _ hi2)) (hclose κ hκ j.1 hj1 j.2 (hle _ hj2))
            (hmain κ hκ i.2 (hle _ hi2)).2 (hmain κ hκ j.2 (hle _ hj2)).2
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at h5
        have h6 := norm_le_norm_sub_add (∑ κ ∈ annulus N u δ,
            star (symRead δ (scaledFreq δ κ) (gram_mom δ j.1 κ) i.2) *
              symRead δ (scaledFreq δ κ) (gram_mom δ j.1 κ) j.2)
            (σ * ∑ κ ∈ annulus N u δ,
              star (symMain (lenR (scaledFreq δ κ)) (scaledFreq δ κ) i.2) *
              symMain (lenR (scaledFreq δ κ)) (scaledFreq δ κ) j.2)
        rw [norm_mul σ, hσ1, one_mul] at h6
        linarith
    · have hij : i ≠ j := fun h => h2 (congrArg Prod.fst h)
      simp only [h2, hij, ite_false, sub_self, norm_zero]
      exact h0

/-! ### The parameters -/

private lemma gram_par {B u₀ u M d : ℝ} {N : ℕ} [NeZero N] (hB : 1 ≤ B) (hu : 2 ≤ u)
    (h : TracePar B u₀ u M d N) : 0 < parMesh u B N ∧ N * parMesh u B N = parK u B / 2 ∧
      parMesh u B N ≤ 1 / parK u B ∧ u ^ 12 ≤ parK u B := by
  have hu0 : 0 < u := by linarith
  have hu1 : 1 ≤ u := by linarith
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne N))
  have hK : 0 < parK u B := Real.rpow_pos_of_pos hu0 _
  have hK2 : parK u B * parK u B ≤ N := by
    rw [parK, ← Real.rpow_add hu0]
    exact (Real.rpow_le_rpow_of_exponent_le hu1 (by linarith)).trans h.fine
  refine ⟨div_pos hK (by positivity), by rw [parMesh]; field_simp, ?_, ?_⟩
  · rw [parMesh, div_le_div_iff₀ (by positivity) hK]
    linarith
  · rw [parK, ← Real.rpow_natCast u 12]
    exact Real.rpow_le_rpow_of_exponent_le hu1 (by push_cast; linarith)

/-- There are `O(L²)` low frequencies. -/
private lemma gram_lowCard {N : ℕ} [NeZero N] {u B : ℝ} (hL : 1 ≤ parL u B) :
    ((lowSet N u B).card : ℝ) ≤ 9 * parL u B ^ 2 := by
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = ⌊parL u B⌋₊ := ⟨_, rfl⟩
  have hsub : (lowSet N u B).image lift ⊆
      Finset.Icc (-(m : ℤ)) m ×ˢ Finset.Icc (-(m : ℤ)) m := by
    intro n hn
    obtain ⟨κ, hκ, rfl⟩ := Finset.mem_image.1 hn
    have h1 := (Finset.mem_filter.1 hκ).2
    have h2 : lenZ (lift κ) ≤ parL u B := by
      have h3 : 0 ≤ lenZ (lift κ) := Real.sqrt_nonneg _
      nlinarith [Real.pi_gt_three]
    have h4 : ∀ a : ℤ, |(a : ℝ)| ≤ lenZ (lift κ) → a ∈ Finset.Icc (-(m : ℤ)) m := by
      intro a ha
      have h5 : a.natAbs ≤ m := by
        rw [hm]
        refine Nat.le_floor ?_
        rw [Nat.cast_natAbs, Int.cast_abs]
        exact ha.trans h2
      rw [Finset.mem_Icc]
      omega
    exact Finset.mem_product.2 ⟨h4 _ (Real.abs_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))),
      h4 _ (Real.abs_le_sqrt (le_add_of_nonneg_left (sq_nonneg _)))⟩
  have h := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ gram_lift_inj, Finset.card_product, Int.card_Icc,
    show ((m : ℤ) + 1 - -(m : ℤ)).toNat = 2 * m + 1 by omega] at h
  have h1 : (m : ℝ) ≤ parL u B := hm ▸ Nat.floor_le (by linarith)
  calc ((lowSet N u B).card : ℝ) ≤ (2 * m + 1) * (2 * m + 1) := by exact_mod_cast h
    _ ≤ (3 * parL u B) * (3 * parL u B) := by gcongr <;> linarith
    _ = 9 * parL u B ^ 2 := by ring

private lemma gram_rpow_le_exp (p : ℝ) {k : ℝ} (hk : 0 < k) :
    ∀ᶠ u : ℝ in Filter.atTop, u ^ p ≤ k * Real.exp u := by
  filter_upwards [(isLittleO_rpow_exp_pos_mul_atTop p one_pos).bound hk] with u hu
  exact (le_abs_self _).trans (by simpa using hu)

/-- The number of columns times the error of an entry, for large `u`. -/
private lemma gram_small {B ℓ : ℝ} (hℓ : 0 ≤ ℓ) (hB : ℓ + 7 ≤ B) {u : ℝ} (hu : 1 ≤ u) :
    u * parL u B ^ 2 * (u ^ ℓ * u ^ 4 * (parL u B / parK u B)) ≤ 1 / u ^ 2 := by
  have hu0 : 0 < u := by linarith
  have e : u * parL u B ^ 2 * (u ^ ℓ * u ^ 4 * (parL u B / parK u B)) =
      u ^ (1 + 2 * B + (ℓ + 4 + (B - 12 * B))) := by
    rw [Real.rpow_add hu0, Real.rpow_add hu0, Real.rpow_add hu0, Real.rpow_add hu0,
      Real.rpow_sub hu0, Real.rpow_one, parL, parK, ← Real.rpow_mul_natCast hu0.le,
      show B * ((2 : ℕ) : ℝ) = 2 * B by push_cast; ring,
      show u ^ (4 : ℝ) = u ^ 4 by exact_mod_cast Real.rpow_natCast u 4]
  have e2 : 1 / u ^ 2 = u ^ (-2 : ℝ) := by
    rw [Real.rpow_neg hu0.le, one_div]
    congr 1
    exact_mod_cast (Real.rpow_natCast u 2).symm
  rw [e, e2]
  exact Real.rpow_le_rpow_of_exponent_le hu (by linarith)

/-- The errors of all columns together are half of the diagonal. -/
private lemma gram_total {c₁ C₁ C₂ C₄ P T Q η t y u x n i : ℝ} (hu1 : 1 ≤ u) (hc₁ : 0 < c₁)
    (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hC₄ : 0 < C₄) (hP0 : 0 < P) (hT0 : 0 < T)
    (hQ : Q = 2 * C₁ * (2 * C₂) + P * (T + 2 * C₄ + (2 * C₁ + 1) * (2 * C₂)))
    (huQ : 4 * Q / c₁ ^ 2 ≤ u) (hη0 : 0 ≤ η) (ht0 : 0 ≤ t) (hy0 : 0 < y) (hn0 : 0 ≤ n)
    (hi0 : 0 ≤ i) (hηy : η ≤ 2 * C₂ * y) (hty : t ≤ T * y) (hyu : y ≤ 1 / u ^ 2)
    (hi : i ≤ P * x) (hxy : x * y ≤ 1 / u ^ 2) :
    c₁ ^ 2 / 2 * n * (1 + u) ^ (-(1 / 2) : ℝ) ≤
      n * (c₁ ^ 2 * (1 + u) ^ (-(1 / 2) : ℝ) - 2 * C₁ * η) -
        i * ((t + 2 * C₄ * y + (2 * C₁ + 1) * η) * n) := by
  have hu0 : 0 < u := by linarith
  have g1 : t + 2 * C₄ * y + (2 * C₁ + 1) * η ≤ (T + 2 * C₄ + (2 * C₁ + 1) * (2 * C₂)) * y := by
    have := mul_le_mul_of_nonneg_left hηy (by positivity : 0 ≤ 2 * C₁ + 1)
    linarith
  have g2 : i * (t + 2 * C₄ * y + (2 * C₁ + 1) * η) ≤
      P * (T + 2 * C₄ + (2 * C₁ + 1) * (2 * C₂)) * (1 / u ^ 2) := by
    calc _ ≤ P * x * ((T + 2 * C₄ + (2 * C₁ + 1) * (2 * C₂)) * y) :=
          mul_le_mul hi g1 (by positivity) (hi0.trans hi)
      _ = P * (T + 2 * C₄ + (2 * C₁ + 1) * (2 * C₂)) * (x * y) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hxy (by positivity)
  have g3 : 2 * C₁ * η ≤ 2 * C₁ * (2 * C₂) * (1 / u ^ 2) := by
    rw [mul_assoc (2 * C₁)]
    exact mul_le_mul_of_nonneg_left
      (hηy.trans (mul_le_mul_of_nonneg_left hyu (by positivity))) (by positivity)
  have g4 : Q * (1 / u ^ 2) ≤ c₁ ^ 2 / 2 * (1 + u) ^ (-(1 / 2) : ℝ) := by
    have k1 : 1 / (2 * u) ≤ (1 + u) ^ (-(1 / 2) : ℝ) := by
      calc 1 / (2 * u) ≤ 1 / (1 + u) := by
            apply div_le_div_of_nonneg_left zero_le_one (by positivity)
            linarith
        _ = (1 + u) ^ (-1 : ℝ) := by rw [Real.rpow_neg_one, one_div]
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left k1 (by positivity))
    rw [div_le_iff₀ (by positivity)] at huQ
    rw [mul_one_div, mul_one_div, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have k2 := mul_le_mul_of_nonneg_right huQ hu0.le
    linarith
  have g5 : 2 * C₁ * η + i * (t + 2 * C₄ * y + (2 * C₁ + 1) * η) ≤
      c₁ ^ 2 / 2 * (1 + u) ^ (-(1 / 2) : ℝ) := by
    refine (add_le_add g3 g2).trans (le_trans (le_of_eq ?_) g4)
    rw [hQ]
    ring
  have g6 := mul_le_mul_of_nonneg_left g5 hn0
  linarith

/-- The size of the fluctuation of one entry. -/
private lemma gram_fluct {c C C' u K y n : ℝ} (hu1 : 1 ≤ u) (hK0 : 0 < K) (hc : 0 < c)
    (hC : 0 < C) (hn : c * (K / 2) ^ 2 / u ≤ n) (hKy : u ^ 4 * (1 / K) ≤ y) :
    C' ^ 2 * (C * u ^ 3 / Real.sqrt n) ≤ C' ^ 2 * (C * (2 / Real.sqrt c)) * y := by
  have hu0 : 0 < u := by linarith
  have g1 : Real.sqrt c / 2 * (K / u) ≤ Real.sqrt n := by
    refine Real.le_sqrt_of_sq_le (le_trans ?_ hn)
    rw [mul_pow, div_pow, Real.sq_sqrt hc.le]
    have g2 : (K / u) ^ 2 ≤ K ^ 2 / u := by
      rw [div_pow]
      exact div_le_div_of_nonneg_left (by positivity) hu0 (le_self_pow₀ hu1 two_ne_zero)
    calc c / 2 ^ 2 * (K / u) ^ 2 ≤ c / 2 ^ 2 * (K ^ 2 / u) := by gcongr
      _ = _ := by ring
  have hsc : 0 < Real.sqrt c := Real.sqrt_pos.2 hc
  calc _ ≤ C' ^ 2 * (C * u ^ 3 / (Real.sqrt c / 2 * (K / u))) := by gcongr
    _ = C' ^ 2 * (C * (2 / Real.sqrt c)) * (u ^ 4 * (1 / K)) := by field_simp
    _ ≤ _ := by gcongr

set_option maxHeartbeats 800000 in
-- the parameters, the columns and the union bound are in one proof
/-- The Gram lower bound of §28.3 [sub:signal-3], outside probability `exp (-3 u²)`. -/
theorem gramGood_prob (A : ℝ) (hA : 20 < A) : ∃ cA B₁ : ℝ, 0 < cA ∧ ∀ B : ℝ, B₁ ≤ B → ∃ u₀ : ℝ,
    ∀ (u M d : ℝ) (N : ℕ) [NeZero N], TracePar B u₀ u M d N →
    stdGauss (Site N) {X | ¬ GramGood cA A B u X} ≤ ENNReal.ofReal (Real.exp (-(3 * u ^ 2))) := by
  obtain ⟨c₀, hc₀⟩ : ∃ c₀, c₀ = 100 * (10 ^ 5 * (A + 100)) := ⟨_, rfl⟩
  have hc₀0 : 0 < c₀ := by rw [hc₀]; linarith
  obtain ⟨c₁, C₁, hc₁, hC₁, hmain⟩ := symMain_at c₀
  obtain ⟨C₂, ℓ, hC₂, hℓ, hclose⟩ := gram_close c₀
  obtain ⟨C₃, hC₃, hentry⟩ := gram_entry
  obtain ⟨C₄, hC₄, hoff⟩ := gram_offdiag c₀ hc₀0.le
  obtain ⟨c₅, C₅, hc₅, hC₅, hcard⟩ := annulus_card
  refine ⟨c₁ ^ 2 / 2, ℓ + 7, by positivity, fun B hB => ?_⟩
  have hB1 : 1 ≤ B := by linarith
  -- the constants of the number of columns and of the errors
  obtain ⟨P, hP⟩ : ∃ P, P = 10 * (2 * c₀ + 1) := ⟨_, rfl⟩
  have hP0 : 0 < P := by rw [hP]; positivity
  obtain ⟨T, hT⟩ : ∃ T, T = (C₁ + 1) ^ 2 * (C₃ * (2 / Real.sqrt c₅)) := ⟨_, rfl⟩
  have hT0 : 0 < T := by rw [hT]; positivity
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = 2 * C₁ * (2 * C₂) + P * (T + 2 * C₄ + (2 * C₁ + 1) * (2 * C₂)) :=
    ⟨_, rfl⟩
  have hQ0 : 0 < Q := by rw [hQ]; positivity
  obtain ⟨u₁, h1⟩ := Filter.eventually_atTop.1 ((gram_rpow_le_exp (2 + 4 * B)
    (by positivity : 0 < 1 / (P ^ 2 * C₃))).and ((Filter.eventually_ge_atTop (30 : ℝ)).and
      ((Filter.eventually_ge_atTop (4 * Q / c₁ ^ 2)).and
        ((Filter.eventually_ge_atTop (2 * C₂)).and (Filter.eventually_ge_atTop C₅)))))
  refine ⟨u₁, fun u M d N _ hp => ?_⟩
  obtain ⟨hexp, hu30, huQ, huC₂, huC₅⟩ := h1 u hp.large
  have hu0 : 0 < u := by linarith
  have hu1 : 1 ≤ u := by linarith
  have hu2 : 2 ≤ u := by linarith
  obtain ⟨hδ0, hNδ, hδK, hK12⟩ := gram_par hB1 hu2 hp
  have hsmall := gram_small hℓ hB hu1
  have hL1 : 1 ≤ parL u B := Real.one_le_rpow hu1 (by linarith)
  have hlow := gram_lowCard (N := N) hL1
  have hJ : (parDeg A u : ℝ) ≤ c₀ * u := by
    rw [hc₀]
    refine (Nat.floor_le (by rw [parCut]; positivity)).trans (le_of_eq ?_)
    rw [parCut]
    ring
  have hLp : u * parL u B ^ 2 * (u * parL u B ^ 2) = u ^ (2 + 4 * B) := by
    rw [Real.rpow_add hu0, parL, ← Real.rpow_mul_natCast hu0.le,
      show u ^ (2 : ℝ) = u ^ 2 by exact_mod_cast Real.rpow_natCast u 2,
      show B * ((2 : ℕ) : ℝ) = 2 * B by push_cast; ring,
      show 4 * B = 2 * B + 2 * B by ring, Real.rpow_add hu0]
    ring
  set J := parDeg A u with hJdef
  set δ := parMesh u B N with hδdef
  set K := parK u B with hKdef
  set L := parL u B with hLdef
  have hK0 : 0 < K := lt_of_lt_of_le (by positivity) hK12
  have huq : u ≤ u ^ 2 := le_self_pow₀ hu1 two_ne_zero
  have hu3 : (900 : ℝ) ≤ u ^ 2 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 30) hu30 2
    linarith
  have hu12 : u ^ 2 * u ^ 2 ≤ u ^ 12 := by
    rw [← pow_add]
    exact pow_le_pow_right₀ hu1 (by norm_num)
  have hKu : 900 * u ^ 2 ≤ K := (mul_le_mul_of_nonneg_right hu3 (by positivity)).trans
    (hu12.trans hK12)
  have huu : u * 30 ≤ u ^ 2 := by
    rw [sq]
    exact mul_le_mul_of_nonneg_left hu30 hu0.le
  have hδ4 : δ ≤ 1 / 4 := hδK.trans (by
    rw [div_le_div_iff₀ hK0 (by norm_num)]; linarith)
  -- the basic size of the errors
  obtain ⟨y, hy⟩ : ∃ y, y = u ^ ℓ * u ^ 4 * (L / K) := ⟨_, rfl⟩
  have hy0 : 0 < y := by rw [hy]; positivity
  rw [← hy] at hsmall
  have hLK0 : 0 < L / K := by positivity
  have hKL : 1 / K ≤ L / K := div_le_div_of_nonneg_right hL1 hK0.le
  have huℓ : 1 ≤ u ^ ℓ := Real.one_le_rpow hu1 hℓ
  have hu4 : 1 ≤ u ^ 4 := one_le_pow₀ hu1
  have hyu : y ≤ 1 / u ^ 2 := by
    refine le_trans (le_mul_of_one_le_left hy0.le ?_) hsmall
    exact one_le_mul_of_one_le_of_one_le hu1 (one_le_pow₀ hL1)
  have hiu : 1 / u ^ 2 ≤ 1 / u := div_le_div_of_nonneg_left zero_le_one hu0 huq
  have hiu1 : 1 / u ≤ 1 / 30 := div_le_div_of_nonneg_left zero_le_one (by norm_num) hu30
  have hLKy : L / K ≤ y := by
    rw [hy]
    exact le_mul_of_one_le_left hLK0.le (one_le_mul_of_one_le_of_one_le huℓ hu4)
  have hKy : u ^ 4 * (1 / K) ≤ y := by
    rw [hy, mul_assoc]
    exact (mul_le_mul_of_nonneg_left hKL (by positivity)).trans
      (le_mul_of_one_le_left (by positivity) huℓ)
  -- the distance of the symbols
  obtain ⟨η, hη⟩ : ∃ η, η = C₂ * u ^ ℓ * (L / K + δ ^ 2) := ⟨_, rfl⟩
  have hη0 : 0 ≤ η := by rw [hη]; positivity
  have hηy : η ≤ 2 * C₂ * y := by
    have g1 : δ ^ 2 ≤ L / K := by
      have : δ ^ 2 ≤ 1 * δ := by rw [sq]; exact mul_le_mul_of_nonneg_right (by linarith) hδ0.le
      linarith
    have g2 : u ^ ℓ * (L / K) ≤ y := by
      rw [hy, mul_right_comm]
      exact le_mul_of_one_le_right (by positivity) hu4
    calc η ≤ C₂ * u ^ ℓ * (L / K + L / K) := by rw [hη]; gcongr
      _ = 2 * C₂ * (u ^ ℓ * (L / K)) := by ring
      _ ≤ _ := by gcongr
  have hη1 : η ≤ 1 := by
    refine hηy.trans ((mul_le_mul huC₂ (hyu.trans hiu) hy0.le hu0.le).trans (le_of_eq ?_))
    field_simp
  -- the number of rows
  obtain ⟨hn1, -⟩ := hcard N u δ hu2 hδ0 hδ4 (by
    rw [hNδ]
    have := mul_le_mul_of_nonneg_right huC₅ hu0.le
    rw [← sq] at this
    linarith)
  rw [hNδ] at hn1
  have hn0 : 0 < ((annulus N u δ).card : ℝ) := lt_of_lt_of_le (by positivity) hn1
  have hne : (annulus N u δ).Nonempty := Finset.card_pos.1 (by exact_mod_cast hn0)
  -- the fluctuation of an entry
  obtain ⟨t, ht⟩ : ∃ t, t = (C₁ + 1) ^ 2 * (C₃ * u ^ 3 / Real.sqrt (annulus N u δ).card) :=
    ⟨_, rfl⟩
  have ht0 : 0 ≤ t := by rw [ht]; positivity
  have hty : t ≤ T * y := by
    rw [ht, hT]
    exact gram_fluct hu1 hK0 hc₅ hC₃ hn1 hKy
  -- the columns
  set I := (lowSet N u B).insertNone ×ˢ Finset.Icc (-(J : ℤ)) J with hI
  have hIcard : (I.card : ℝ) ≤ P * (u * L ^ 2) := by
    rw [hI, Finset.card_product, Finset.card_insertNone, Int.card_Icc,
      show ((J : ℤ) + 1 - -(J : ℤ)).toNat = 2 * J + 1 by omega]
    push_cast
    have g1 : ((lowSet N u B).card : ℝ) + 1 ≤ 10 * L ^ 2 := by
      have := one_le_pow₀ (n := 2) hL1
      linarith
    have g2 : 2 * (J : ℝ) + 1 ≤ (2 * c₀ + 1) * u := by linarith
    refine (mul_le_mul g1 g2 (by positivity) (by positivity)).trans (le_of_eq ?_)
    rw [hP]
    ring
  have hle : ∀ l ∈ Finset.Icc (-(J : ℤ)) J, |(l : ℝ)| ≤ c₀ * u := by
    intro l hl
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hl
    refine le_trans ?_ hJ
    rw [abs_le]
    exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
  have hmain' : ∀ κ ∈ annulus N u δ, ∀ l : ℤ, |(l : ℝ)| ≤ c₀ * u →
      c₁ * (1 + u) ^ (-(1 / 4) : ℝ) ≤ ‖symMain (lenR (scaledFreq δ κ)) (scaledFreq δ κ) l‖ ∧
        ‖symMain (lenR (scaledFreq δ κ)) (scaledFreq δ κ) l‖ ≤ C₁ := fun κ hκ l hl => by
    obtain ⟨a1, a2, -⟩ := gram_annulus hu2 hδ0 hδ4 hκ
    exact (hmain u _ l hu1 a1 a2 hl).2.2
  have hclose' : ∀ κ ∈ annulus N u δ, ∀ k ∈ (lowSet N u B).insertNone, ∀ l : ℤ,
      |(l : ℝ)| ≤ c₀ * u →
      ‖symRead δ (scaledFreq δ κ) (gram_mom δ k κ) l - k.elim ((-1) ^ l.natAbs) (fun _ => 1) *
        symMain (lenR (scaledFreq δ κ)) (scaledFreq δ κ) l‖ ≤ η := by
    rw [hη]
    refine hclose N u δ B (by linarith) hδ0 hδ4 ?_ hNδ (by linarith) hK0
    calc C₂ * u * δ ≤ (2 * C₂) * u * (1 / K) := by gcongr; linarith
      _ ≤ u * u * (1 / K) := by gcongr
      _ ≤ 1 := by
        rw [mul_one_div, div_le_one hK0, ← sq]
        linarith
  have hoff' : ∀ l l' : ℤ, l ≠ l' → |(l : ℝ)| ≤ c₀ * u → |(l' : ℝ)| ≤ c₀ * u →
      ‖∑ κ ∈ annulus N u δ, star (symMain (lenR (scaledFreq δ κ)) (scaledFreq δ κ) l) *
        symMain (lenR (scaledFreq δ κ)) (scaledFreq δ κ) l'‖ ≤
          2 * C₄ * y * (annulus N u δ).card := by
    intro l l' hll hl hl'
    refine (hoff N u δ l l' hu2 hδ0 hδ4 (by rw [hNδ]; linarith) hll hl hl').trans ?_
    refine mul_le_mul_of_nonneg_right ?_ hn0.le
    have g1 : u / (N * δ) = 2 * (u * (1 / K)) := by rw [hNδ]; field_simp
    have g2 : u * (1 / K) ≤ y := le_trans (mul_le_mul_of_nonneg_right
      (le_self_pow₀ hu1 (by norm_num)) (by positivity)) hKy
    rw [g1]
    have g3 := mul_le_mul_of_nonneg_left g2 hC₄.le
    linarith
  -- the exceptional event of one pair of columns
  obtain ⟨F, hF⟩ : ∃ F : (Option (Site N) × ℤ) → Site N → ℂ, F = fun i κ =>
    symRead δ (scaledFreq δ κ) (gram_mom δ i.1 κ) i.2 := ⟨_, rfl⟩
  have hFb : ∀ i ∈ I, ∀ κ ∈ annulus N u δ, ‖F i κ‖ ≤ C₁ + 1 := by
    intro i hi κ hκ
    obtain ⟨hi1, hi2⟩ := Finset.mem_product.1 hi
    have g1 := hclose' κ hκ i.1 hi1 i.2 (hle _ hi2)
    have g2 := (hmain' κ hκ i.2 (hle _ hi2)).2
    have g3 := norm_le_norm_sub_add (symRead δ (scaledFreq δ κ) (gram_mom δ i.1 κ) i.2)
      (i.1.elim ((-1) ^ i.2.natAbs) (fun _ => 1) *
        symMain (lenR (scaledFreq δ κ)) (scaledFreq δ κ) i.2)
    have g4 : ‖(i.1.elim ((-1) ^ i.2.natAbs) (fun _ => 1) : ℂ)‖ = 1 := by
      rcases i.1 with _ | μ <;> simp
    rw [norm_mul (i.1.elim _ _ : ℂ), g4, one_mul] at g3
    rw [hF]
    linarith
  set bad : (Option (Site N) × ℤ) × (Option (Site N) × ℤ) → Set (Site N → ℝ) := fun p =>
    {X | t * (annulus N u δ).card <
      ‖(∑ κ ∈ annulus N u δ,
          star (gram_field X p.1.1 κ * F p.1 κ) * (gram_field X p.2.1 κ * F p.2 κ)) -
        if p.1.1 = p.2.1 then ∑ κ ∈ annulus N u δ, star (F p.1 κ) * F p.2 κ else 0‖} with hbad
  have hbadp : ∀ p ∈ I ×ˢ I, stdGauss (Site N) (bad p) ≤
      ENNReal.ofReal (C₃ * Real.exp (-u ^ 3)) := by
    intro p hp
    obtain ⟨hp1, hp2⟩ := Finset.mem_product.1 hp
    have := hentry N (annulus N u δ) hne (C₁ + 1) (F p.1) (F p.2) (by linarith) (hFb _ hp1)
      (hFb _ hp2) p.1.1 p.2.1 (u ^ 3) (by positivity)
    rwa [← ht] at this
  have hsub : {X : Site N → ℝ | ¬ GramGood (c₁ ^ 2 / 2) A B u X} ⊆ ⋃ p ∈ I ×ˢ I, bad p := by
    intro X hX
    by_contra hno
    refine hX ?_
    have hgood : ∀ i ∈ I, ∀ j ∈ I, X ∉ bad (i, j) := by
      intro i hi j hj hmem
      exact hno (Set.mem_biUnion (Finset.mem_product.2 ⟨hi, hj⟩) hmem)
    intro c q hc
    have hdet := gram_det (K := 2 * C₄ * y) hu2 hδ0 hδ4 hJ hη0 hη1 hC₁ hc₁ (by positivity) ht0
      hmain' hoff' hclose' X (fun i hi j hj => by
        have g1 : ¬ t * (annulus N u δ).card < _ := hgood i hi j hj
        rw [hF] at g1
        exact not_lt.1 g1) c q hc
    refine le_trans (mul_le_mul_of_nonneg_right ?_ ?_) hdet
    · exact gram_total hu1 hc₁ hC₁ hC₂ hC₄ hP0 hT0 hQ huQ hη0 ht0 hy0 hn0.le
        (Nat.cast_nonneg _) hηy hty hyu hIcard hsmall
    · exact add_nonneg (Finset.sum_nonneg fun κ _ => Finset.sum_nonneg fun l _ => sq_nonneg _)
        (Finset.sum_nonneg fun l _ => sq_nonneg _)
  -- the union bound
  calc stdGauss (Site N) {X | ¬ GramGood (c₁ ^ 2 / 2) A B u X}
      ≤ ∑ p ∈ I ×ˢ I, stdGauss (Site N) (bad p) :=
        (measure_mono hsub).trans (measure_biUnion_finset_le _ _)
    _ ≤ ∑ _p ∈ I ×ˢ I, ENNReal.ofReal (C₃ * Real.exp (-u ^ 3)) := Finset.sum_le_sum hbadp
    _ = ENNReal.ofReal (I.card * I.card * (C₃ * Real.exp (-u ^ 3))) := by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_product, ← Nat.cast_mul,
          ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    _ ≤ _ := ENNReal.ofReal_le_ofReal ?_
  have k1 : (I.card : ℝ) * I.card ≤ P ^ 2 * u ^ (2 + 4 * B) := by
    refine (mul_le_mul hIcard hIcard (by positivity) (by positivity)).trans (le_of_eq ?_)
    rw [← hLp]
    ring
  calc (I.card : ℝ) * I.card * (C₃ * Real.exp (-u ^ 3))
      ≤ P ^ 2 * (1 / (P ^ 2 * C₃) * Real.exp u) * (C₃ * Real.exp (-u ^ 3)) := by
        exact mul_le_mul_of_nonneg_right
          (k1.trans (mul_le_mul_of_nonneg_left hexp (by positivity))) (by positivity)
    _ = Real.exp (u + -u ^ 3) := by
        rw [Real.exp_add]
        field_simp
    _ ≤ _ := by
        rw [Real.exp_le_exp, pow_succ]
        have k2 := mul_le_mul_of_nonneg_left hu30 (sq_nonneg u)
        linarith

end AndersonEdge.Chart
