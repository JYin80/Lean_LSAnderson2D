module

public import AndersonEdge.Stage.ScalarPath
public import AndersonEdge.Stage.StartOrdinary
public import Anderson2D.PathWarm.TwScalar

/-!
# The form, the analytic part and the scalar lines of the warm stage (§17.3)
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory Filter
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Warm Anderson2D.CommonJump Anderson2D.Stage Anderson2D.PathWarm
open scoped Topology

noncomputable section

namespace AndersonEdge

section

variable {l : ℕ} [NeZero l]

/-! ### Forms -/

private theorem scalarForm_jump_forms {LP LD : Matrix (Site l) (Site l) ℝ} (hPT : LPᵀ = LP)
    (hPP : LP * constProj = 0) (hPdet : IsUnit (LP + constProj).det) (hP0 : LoewnerLe 0 LP)
    (hDT : LDᵀ = LD) (hDP : LD * constProj = 0) (hD0 : LoewnerLe 0 LD)
    (hDdet : IsUnit (LD + constProj).det) {ξ : ℝ} (hξ0 : 0 ≤ ξ) (hξ : ξ ≤ 1 / 2)
    (hlo : LoewnerLe ((1 - ξ) • LP) LD) (hhi : LoewnerLe LD ((1 + ξ) • LP)) (f : Site l → ℝ) :
    |f ⬝ᵥ (offConstInv LD *ᵥ f) - f ⬝ᵥ (offConstInv LP *ᵥ f)| ≤
      2 * ξ * (f ⬝ᵥ (offConstInv LP *ᵥ f)) := by
  have h1ξ : 0 < 1 - ξ := by linarith
  have h2ξ : 0 < 1 + ξ := by linarith
  have hK0 := tw_scalar_inv_nonneg hPT hPP hPdet hP0 f
  rw [Matrix.zero_mulVec, dotProduct_zero] at hK0
  have hsm : ∀ t : ℝ, (t • LP)ᵀ = t • LP ∧ (t • LP) * constProj = 0 := fun t =>
    ⟨by rw [transpose_smul, hPT], by rw [Matrix.smul_mul, hPP, smul_zero]⟩
  have a := loewner_offConstInv_anti (hsm (1 - ξ)).1 hDT (by simpa using stb_smul_mono hP0 h1ξ.le)
    (hsm (1 - ξ)).2 hDP (stb_offInv hPT hPP hPdet h1ξ.ne').2.1 hlo f
  have b := loewner_offConstInv_anti hDT (hsm (1 + ξ)).1 hD0 hDP (hsm (1 + ξ)).2 hDdet hhi f
  rw [(stb_offInv hPT hPP hPdet h1ξ.ne').1, smul_mulVec, dotProduct_smul, smul_eq_mul] at a
  rw [(stb_offInv hPT hPP hPdet h2ξ.ne').1, smul_mulVec, dotProduct_smul, smul_eq_mul] at b
  set q := f ⬝ᵥ (offConstInv LP *ᵥ f)
  set r := f ⬝ᵥ (offConstInv LD *ᵥ f)
  have a' : (1 - ξ) * r ≤ q := by
    rw [inv_mul_eq_div, le_div_iff₀ h1ξ] at a; linarith
  have b' : q ≤ (1 + ξ) * r := by
    rw [inv_mul_eq_div, div_le_iff₀ h2ξ] at b; linarith
  have r2 : r ≤ 2 * q := by
    rcases le_or_gt r 0 with h | h
    · linarith
    · nlinarith
  have e1 := mul_le_mul_of_nonneg_left r2 hξ0
  rw [abs_le]
  constructor <;> linarith

/-- The two form lines from the form bound of the inverses: for a Laplacian `L` and the reference
`U`, `|f·(𝒦 − U)f| ≤ η f·Uf` with `η(1 + Δ) ≤ Δ` gives `(1 − Δ)Ū ≼ L ≼ (1 + Δ)Ū` for
`Ū = offConstInv U` and `𝒦 = offConstInv L`. -/
private theorem scalarForm_forms_of_bound {U L : Matrix (Site l) (Site l) ℝ} (hUT : Uᵀ = U)
    (hU0 : LoewnerLe 0 U) (hUP : U * constProj = 0) (hUdet : IsUnit (U + constProj).det)
    (hLT : Lᵀ = L) (hLP : L * constProj = 0) {η Δ : ℝ} (hη : 0 ≤ η) (hΔ : 0 ≤ Δ)
    (hηΔ : η * (1 + Δ) ≤ Δ)
    (h : ∀ f : Site l → ℝ, |f ⬝ᵥ (offConstInv L *ᵥ f) - f ⬝ᵥ (U *ᵥ f)| ≤
      η * (f ⬝ᵥ (U *ᵥ f))) :
    LoewnerLe ((1 - Δ) • offConstInv U) L ∧ LoewnerLe L ((1 + Δ) • offConstInv U) := by
  have hη1 : η < 1 := by nlinarith
  have hdet : IsUnit (L + constProj).det := by
    rw [isUnit_iff_ne_zero]
    intro h0
    have hK : offConstInv L = -constProj := by
      rw [offConstInv, Matrix.nonsing_inv_apply_not_isUnit _ (by rw [h0]; exact not_isUnit_zero),
        zero_sub]
    have h2 : constProj *ᵥ (fun _ : Site l => (1 : ℝ)) = fun _ => 1 := by
      have hc : (Fintype.card (Site l) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
      funext x
      simp only [constProj, mulVec, dotProduct, of_apply, mul_one, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul]
      exact mul_inv_cancel₀ hc
    have h1 : U *ᵥ (fun _ : Site l => (1 : ℝ)) = 0 := by
      rw [← h2, mulVec_mulVec, hUP, zero_mulVec]
    have h3 := h (fun _ => 1)
    rw [hK, h1, dotProduct_zero, mul_zero, sub_zero, neg_mulVec, h2, dotProduct_neg,
      abs_neg] at h3
    have e : (fun _ : Site l => (1 : ℝ)) ⬝ᵥ (fun _ => 1) = (Fintype.card (Site l) : ℝ) := by
      simp [dotProduct]
    rw [e, abs_of_nonneg (Nat.cast_nonneg _)] at h3
    have : (0 : ℝ) < Fintype.card (Site l) := by exact_mod_cast Fintype.card_pos
    linarith
  obtain ⟨hKP, -, -, hKT⟩ := stb_K hLT hLP hdet
  obtain ⟨-, -, hKK, hKdet⟩ := stb_offInv hLT hLP hdet one_ne_zero
  have hU1 : ∀ f : Site l → ℝ, 0 ≤ f ⬝ᵥ (U *ᵥ f) := fun f => by
    have := hU0 f
    rwa [Matrix.zero_mulVec, dotProduct_zero] at this
  have hK0 : LoewnerLe 0 (offConstInv L) := fun f => by
    rw [Matrix.zero_mulVec, dotProduct_zero]
    have h1 := (abs_le.1 (h f)).1
    have h2 := mul_le_mul_of_nonneg_right hη1.le (hU1 f)
    linarith
  have h1η : 0 < 1 - η := by linarith
  have h2η : 0 < 1 + η := by linarith
  have hsm : ∀ t : ℝ, (t • U)ᵀ = t • U ∧ (t • U) * constProj = 0 := fun t =>
    ⟨by rw [transpose_smul, hUT], by rw [Matrix.smul_mul, hUP, smul_zero]⟩
  have a : LoewnerLe ((1 - η) • U) (offConstInv L) := fun f => by
    rw [smul_mulVec, dotProduct_smul, smul_eq_mul]
    have h1 := (abs_le.1 (h f)).1
    linarith
  have b : LoewnerLe (offConstInv L) ((1 + η) • U) := fun f => by
    rw [smul_mulVec, dotProduct_smul, smul_eq_mul]
    have h1 := (abs_le.1 (h f)).2
    linarith
  have a' := loewner_offConstInv_anti (hsm (1 - η)).1 hKT (by simpa using stb_smul_mono hU0 h1η.le)
    (hsm (1 - η)).2 hKP (stb_offInv hUT hUP hUdet h1η.ne').2.1 a
  have b' := loewner_offConstInv_anti hKT (hsm (1 + η)).1 hK0 hKP (hsm (1 + η)).2 hKdet b
  rw [hKK, (stb_offInv hUT hUP hUdet h1η.ne').1] at a'
  rw [hKK, (stb_offInv hUT hUP hUdet h2η.ne').1] at b'
  have hUb : LoewnerLe 0 (offConstInv U) := tw_scalar_inv_nonneg hUT hUP hUdet hU0
  have hq : ∀ f : Site l → ℝ, 0 ≤ f ⬝ᵥ (offConstInv U *ᵥ f) := fun f => by
    have := hUb f
    rwa [Matrix.zero_mulVec, dotProduct_zero] at this
  refine ⟨fun f => ?_, fun f => ?_⟩
  · have h1 := b' f
    rw [smul_mulVec, dotProduct_smul, smul_eq_mul] at h1 ⊢
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (hq f)) h1
    rw [inv_eq_one_div, le_div_iff₀ h2η]
    nlinarith
  · have h1 := a' f
    rw [smul_mulVec, dotProduct_smul, smul_eq_mul] at h1 ⊢
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ (hq f))
    rw [inv_eq_one_div, div_le_iff₀ h1η]
    nlinarith

/-- A matrix killing constants on both sides has the form of its compression to the range of
`Π₀`, and there the form is bounded by the entries: `|f·Mf| ≤ t |V| f·Π₀f`. -/
private theorem scalarForm_entry_form {M : Matrix (Site l) (Site l) ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hR : M * constProj = 0) (hL : constProj * M = 0) (hM : ∀ a b, |M a b| ≤ t)
    (f : Site l → ℝ) :
    |f ⬝ᵥ (M *ᵥ f)| ≤ (Fintype.card (Site l) : ℝ) * t * (f ⬝ᵥ (offConst *ᵥ f)) := by
  obtain ⟨-, -, -, -, hOO, hOT⟩ := stb_proj (l := l)
  set g := offConst *ᵥ f with hg
  have e : f ⬝ᵥ (M *ᵥ f) = g ⬝ᵥ (M *ᵥ g) := by
    have h1 : offConstᵀ * M * offConst = M := by
      rw [hOT, offConst, Matrix.sub_mul, Matrix.one_mul, hL, sub_zero, Matrix.mul_sub,
        Matrix.mul_one, hR, sub_zero]
    conv_lhs => rw [← h1]
    exact stb_dot_conj _ _ _
  have e2 : f ⬝ᵥ g = g ⬝ᵥ g := tw_scalar_proj_form hOT hOO f
  rw [e, e2]
  have h1 : |g ⬝ᵥ (M *ᵥ g)| ≤ t * (∑ a, |g a|) ^ 2 := by
    have e3 : g ⬝ᵥ (M *ᵥ g) = ∑ a, ∑ b, g a * (M a b * g b) := by
      simp only [dotProduct, mulVec, Finset.mul_sum]
    rw [e3, sq, Finset.sum_mul_sum, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
    rw [Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => ?_)
    rw [abs_mul, abs_mul]
    have := mul_le_mul_of_nonneg_right (hM a b) (mul_nonneg (abs_nonneg (g a)) (abs_nonneg (g b)))
    linarith
  have h2 : (∑ a, |g a|) ^ 2 ≤ (Fintype.card (Site l) : ℝ) * (g ⬝ᵥ g) := by
    have h := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun a => |g a|)
    simp only [sq_abs, Finset.card_univ] at h
    simpa only [dotProduct, sq] using h
  calc |g ⬝ᵥ (M *ᵥ g)| ≤ t * (∑ a, |g a|) ^ 2 := h1
    _ ≤ t * ((Fintype.card (Site l) : ℝ) * (g ⬝ᵥ g)) := mul_le_mul_of_nonneg_left h2 ht
    _ = _ := by ring

/-- A real matrix on a real vector. -/
private theorem scalarForm_ofReal_mulVec (A : Matrix (Site l) (Site l) ℝ) (f : Site l → ℝ) :
    (A.map Complex.ofReal) *ᵥ (fun x => ((f x : ℝ) : ℂ)) =
      fun x => (((A *ᵥ f) x : ℝ) : ℂ) := by
  funext x
  simp [mulVec, dotProduct]

/-- One step of the mass error: for `|y − 1| ≤ δ ≤ 1/8` and `0 ≤ Δ ≤ μ`,
`|Δe^t y^{−2} − (e^{t+Δ} − e^t)| ≤ (3δ + μ)(e^{t+Δ} − e^t)`. -/
private theorem scalarForm_time {δ y Δ μ t : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 8) (hy : |y - 1| ≤ δ)
    (hΔ0 : 0 ≤ Δ) (hΔ : Δ ≤ μ) :
    |Δ * Real.exp t * (y ^ 2)⁻¹ - (Real.exp (t + Δ) - Real.exp t)| ≤
      (3 * δ + μ) * (Real.exp (t + Δ) - Real.exp t) := by
  obtain ⟨hy1, hy2⟩ := abs_le.1 hy
  have hy0 : 0 < y := by linarith
  have h1 : (y ^ 2)⁻¹ ≤ 1 + 3 * δ := by
    have h2 : (1 - δ) ^ 2 ≤ y ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    have h3 : 1 ≤ (1 + 3 * δ) * (1 - δ) ^ 2 := by
      have h5 : 0 ≤ δ * (1 - 5 * δ) := mul_nonneg hδ0 (by linarith)
      have h6 : 0 ≤ δ ^ 3 := by positivity
      linear_combination h5 + 3 * h6
    have h4 := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ 1 + 3 * δ by linarith)
    rw [inv_eq_one_div, div_le_iff₀ (by positivity)]
    linarith
  have h1' : 1 - 3 * δ ≤ (y ^ 2)⁻¹ := by
    have h2 : y ^ 2 ≤ (1 + δ) ^ 2 := pow_le_pow_left₀ hy0.le (by linarith) 2
    have h3 : (1 - 3 * δ) * (1 + δ) ^ 2 ≤ 1 := by
      have h5 : 0 ≤ δ ^ 2 := sq_nonneg _
      have h6 : 0 ≤ δ ^ 3 := by positivity
      linear_combination hδ0 + 5 * h5 + 3 * h6
    have h4 := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ 1 - 3 * δ by linarith)
    rw [inv_eq_one_div, le_div_iff₀ (by positivity)]
    linarith
  set E := Real.exp t with hE
  set E' := Real.exp (t + Δ) - Real.exp t with hE'
  have hE0 : 0 < E := Real.exp_pos _
  have hlo : Δ * E ≤ E' := by
    have h := Real.add_one_le_exp Δ
    have e : E' = E * (Real.exp Δ - 1) := by rw [hE', Real.exp_add]; ring
    rw [e, mul_comm Δ]
    exact mul_le_mul_of_nonneg_left (by linarith) hE0.le
  have hhi : E' - Δ * E ≤ Δ * E' := by
    have h := Real.add_one_le_exp (-Δ)
    have e : E = Real.exp (t + Δ) * Real.exp (-Δ) := by
      rw [hE, ← Real.exp_add]; ring_nf
    have h2 : Real.exp (t + Δ) * (-Δ + 1) ≤ E := by
      rw [e]; exact mul_le_mul_of_nonneg_left h (Real.exp_pos _).le
    have e2 : E' = Real.exp (t + Δ) - E := rfl
    have h3 : E' ≤ Δ * Real.exp (t + Δ) := by nlinarith
    have e3 : Real.exp (t + Δ) = E' + E := by rw [e2]; ring
    rw [e3] at h3
    linarith
  have hE'0 : 0 ≤ E' := (mul_nonneg hΔ0 hE0.le).trans hlo
  have hμ : 0 ≤ μ := hΔ0.trans hΔ
  have h5 : |(y ^ 2)⁻¹ - 1| ≤ 3 * δ := abs_le.2 ⟨by linarith, by linarith⟩
  have e : Δ * E * (y ^ 2)⁻¹ - E' = Δ * E * ((y ^ 2)⁻¹ - 1) - (E' - Δ * E) := by ring
  have h6 : |Δ * E * ((y ^ 2)⁻¹ - 1)| ≤ E' * (3 * δ) := by
    rw [abs_mul, abs_of_nonneg (mul_nonneg hΔ0 hE0.le)]
    exact mul_le_mul hlo h5 (abs_nonneg _) hE'0
  have h7 : |E' - Δ * E| ≤ μ * E' := by
    rw [abs_of_nonneg (by linarith)]
    exact hhi.trans (mul_le_mul_of_nonneg_right hΔ hE'0)
  rw [e]
  refine (abs_sub _ _).trans ?_
  nlinarith

/-- The Laplacian of a positive solution is symmetric and kills constants. -/
private theorem scalarForm_lap (d : RespData l) (hd : RootState d) :
    d.Lapᵀ = d.Lap ∧ d.Lap * constProj = 0 := by
  obtain ⟨-, hrow, hrev, -, hmass, -, -⟩ := field_markov d hd
  have hm : d.m ≠ 0 := hd.2.1.ne'
  have hT : ∀ x z, d.T0 x z = d.mass x * d.P x z := fun x z => by
    have h1 := (hmass x).ne'
    have h2 := (hmass z).ne'
    simp only [RespData.T0, RespData.P, RespData.D]
    field_simp
  have hsym : ∀ x z, d.T0 x z = d.T0 z x := fun x z => by rw [hT, hT, hrev]
  have hsum : ∀ x, ∑ z, d.T0 x z = d.mass x := fun x => by
    simp only [hT, ← Finset.mul_sum, hrow, mul_one]
  have hLT : d.Lapᵀ = d.Lap := by
    rw [RespData.Lap, transpose_sub, diagonal_transpose]
    congr 1
    ext x z
    exact hsym z x
  refine ⟨hLT, ?_⟩
  ext x z
  simp only [Matrix.mul_apply, constProj, of_apply, Matrix.zero_apply]
  rw [← Finset.sum_mul]
  have h3 : ∑ c, d.Lap x c = 0 := by
    simp only [RespData.Lap, Matrix.sub_apply, of_apply, Finset.sum_sub_distrib]
    rw [hsum, Finset.sum_eq_single x (fun b _ hb => diagonal_apply_ne _ (Ne.symm hb))
      (fun h => absurd (Finset.mem_univ x) h), diagonal_apply_eq, sub_self]
  rw [h3, zero_mul]

/-- A complex matrix which is a sandwich with a real matrix killing constants on both sides kills
constants. -/
private theorem scalarForm_kills {K : Matrix (Site l) (Site l) ℝ} (hK : K * constProj = 0)
    (hK' : constProj * K = 0) (X : Matrix (Site l) (Site l) ℂ) :
    K.map Complex.ofReal * X * K.map Complex.ofReal * constProj.map Complex.ofReal = 0 ∧
      constProj.map Complex.ofReal * (K.map Complex.ofReal * X * K.map Complex.ofReal) = 0 := by
  have h0 : (0 : Matrix (Site l) (Site l) ℝ).map Complex.ofReal = 0 := by
    ext a b
    simp
  have h1 : K.map Complex.ofReal * constProj.map Complex.ofReal = 0 := by
    rw [← stb_ofReal_mul, hK, h0]
  have h2 : constProj.map Complex.ofReal * K.map Complex.ofReal = 0 := by
    rw [← stb_ofReal_mul, hK', h0]
  refine ⟨?_, ?_⟩
  · rw [Matrix.mul_assoc, h1, Matrix.mul_zero]
  · rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h2, Matrix.zero_mul, Matrix.zero_mul]

/-- The grid times are strictly increasing up to the last node. -/
private theorem scalarForm_time_lt {n : ℕ} (g : GridNodes n) {i j : ℕ} (hij : i < j) (hj : j ≤ n) :
    gridTime g i < gridTime g j :=
  g.strictMono (Fin.mk_lt_mk.2 (by omega))

/-! ### The free reference of §17.3 -/

/-- At a free root the free state has the constant mass `h₀ = Y³γ/𝔪`, its Laplacian `𝓛₀` is
symmetric and kills constants, `𝓛₀ + Π` is invertible and `𝓛₀⁻¹` is nonnegative on the range
of `Π₀` (§17.3). -/
private theorem scalarForm_free {E 𝔪 γ : ℝ} {m : ℂ} (h𝔪 : 0 < 𝔪) (hγ : 0 < γ)
    (hγ1 : γ ≤ 1) (hm : FreeRoot l E γ m) :
    let d := clData (l := l) E 𝔪 γ m.im (0, 0) (fun _ => m)
    RootState d ∧ (∀ x, d.mass x = symScale 𝔪 γ m) ∧ d.Lapᵀ = d.Lap ∧ d.Lap * constProj = 0 ∧
      IsUnit (d.Lap + constProj).det ∧
      ∀ f : Site l → ℝ, 0 ≤ f ⬝ᵥ (offConstInv d.Lap *ᵥ f) := by
  intro d
  have hY : 0 < m.im := edgeDefs_root_im hγ hm
  have hRS : RootState d :=
    edgeNode_rootState h𝔪 hγ hY _ _ (edgeDefs_margin_zero (cg := 1) h𝔪 hγ hγ1 hm)
  have hc0 : d.β / d.m = symScale 𝔪 γ m := tw_scalar_c0 h𝔪 hγ hY
  have hmass : ∀ x, d.mass x = symScale 𝔪 γ m := fun x => by
    have hy : d.y x = 1 := by
      have h2 : d.ν x = m / (m.im : ℂ) := rfl
      rw [RespData.y, h2, Complex.div_ofReal_im, div_self hY.ne']
    rw [RespData.mass, RespData.h, hy, hc0, one_pow, mul_one]
  obtain ⟨hLT, hLP⟩ := scalarForm_lap d hRS
  have hK0 : ∀ f : Site l → ℝ, 0 ≤ f ⬝ᵥ (offConstInv d.Lap *ᵥ f) := fun f => by
    have h := (edgeDefs_lap_zero (l := l) (E := E) h𝔪 hγ hγ1 hm).2.2 f
    rwa [zero_mulVec, dotProduct_zero] at h
  refine ⟨hRS, hmass, hLT, hLP, ?_, hK0⟩
  by_contra h
  have e : offConstInv d.Lap = -constProj := by
    rw [offConstInv, nonsing_inv_apply_not_isUnit _ h, zero_sub]
  have h1 := hK0 (fun _ => 1)
  have h2 : (0 : ℝ) < Fintype.card (Site l) := by exact_mod_cast Fintype.card_pos
  rw [e, neg_mulVec, dotProduct_neg] at h1
  have h3 : (fun _ : Site l => (1 : ℝ)) ⬝ᵥ (constProj *ᵥ fun _ => 1) =
      Fintype.card (Site l) := by
    simp only [dotProduct, mulVec, constProj, of_apply, mul_one, one_mul, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
    field_simp
  linarith

/-- At a free root and `r ≥ 0` the reference `U_r` is symmetric, nonnegative, vanishes on
constants and is invertible off the constants (§17.3). -/
private theorem scalarForm_Uref {E 𝔪 γ : ℝ} {m : ℂ} (h𝔪 : 0 < 𝔪) (hγ : 0 < γ)
    (hγ1 : γ ≤ 1) (hm : FreeRoot l E γ m) {r : ℝ} (hr : 0 ≤ r) :
    (stepTestBound_Uref (l := l) E 𝔪 γ m r)ᵀ = stepTestBound_Uref E 𝔪 γ m r ∧
      LoewnerLe 0 (stepTestBound_Uref (l := l) E 𝔪 γ m r) ∧
      stepTestBound_Uref (l := l) E 𝔪 γ m r * constProj = 0 ∧
      IsUnit (stepTestBound_Uref (l := l) E 𝔪 γ m r + constProj).det := by
  have hY : 0 < m.im := edgeDefs_root_im hγ hm
  obtain ⟨-, -, hLT, hLP, hdetL, hK0'⟩ := scalarForm_free h𝔪 hγ hγ1 hm
  have hc₀ : 0 < (clData (l := l) E 𝔪 γ m.im (0, 0) (fun _ => m)).β /
      (clData (l := l) E 𝔪 γ m.im (0, 0) (fun _ => m)).m := by
    rw [tw_scalar_c0 h𝔪 hγ hY]
    unfold symScale
    positivity
  set L := (clData (l := l) E 𝔪 γ m.im (0, 0) (fun _ => m)).Lap with hL
  obtain ⟨hPP, hPT, hoP, hPo, hoo, hoT⟩ := stb_proj (l := l)
  obtain ⟨hKP, hLK, -, hKT⟩ := stb_K hLT hLP hdetL
  set t := ((clData (l := l) E 𝔪 γ m.im (0, 0) (fun _ => m)).β /
    (clData (l := l) E 𝔪 γ m.im (0, 0) (fun _ => m)).m)⁻¹ * (Real.exp r - 1) with htdef
  have ht : 0 ≤ t := mul_nonneg (inv_nonneg.2 hc₀.le) (sub_nonneg.2 (Real.one_le_exp hr))
  have hU : stepTestBound_Uref (l := l) E 𝔪 γ m r = offConstInv L + t • offConst := by
    simp only [stepTestBound_Uref, refU, ← hL, ← htdef]
  have hform : ∀ f : Site l → ℝ, f ⬝ᵥ (stepTestBound_Uref (l := l) E 𝔪 γ m r *ᵥ f) =
      f ⬝ᵥ (offConstInv L *ᵥ f) + t * (f ⬝ᵥ (offConst *ᵥ f)) := fun f => by
    rw [hU, add_mulVec, dotProduct_add, smul_mulVec, dotProduct_smul, smul_eq_mul]
  have hT : (stepTestBound_Uref (l := l) E 𝔪 γ m r)ᵀ = stepTestBound_Uref E 𝔪 γ m r := by
    rw [hU, transpose_add, transpose_smul, hKT, hoT]
  have hP : stepTestBound_Uref (l := l) E 𝔪 γ m r * constProj = 0 := by
    rw [hU, Matrix.add_mul, hKP, Matrix.smul_mul, hoP, smul_zero, add_zero]
  refine ⟨hT, fun f => ?_, hP, ?_⟩
  · rw [zero_mulVec, dotProduct_zero, hform]
    exact add_nonneg (hK0' f) (mul_nonneg ht (stb_off_form f).1)
  rw [isUnit_iff_ne_zero]
  intro h0
  obtain ⟨g, hg, hg0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  have h1 : g ⬝ᵥ ((stepTestBound_Uref (l := l) E 𝔪 γ m r + constProj) *ᵥ g) = 0 := by
    rw [hg0, dotProduct_zero]
  have h2 : g ⬝ᵥ (constProj *ᵥ g) = (constProj *ᵥ g) ⬝ᵥ (constProj *ᵥ g) := by
    have h := stb_dot_conj constProj 1 g
    rwa [hPT, Matrix.mul_one, hPP, one_mulVec] at h
  have h4 : 0 ≤ (constProj *ᵥ g) ⬝ᵥ (constProj *ᵥ g) :=
    Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  rw [add_mulVec, dotProduct_add, hform, h2] at h1
  have h5 := hK0' g
  have h6 := mul_nonneg ht (stb_off_form g).1
  have hPg : constProj *ᵥ g = 0 := dotProduct_self_eq_zero.1 (by linarith)
  have hKg : g ⬝ᵥ (offConstInv L *ᵥ g) = 0 := by linarith
  have hpsd : (offConstInv L).PosSemidef := by
    refine posSemidef_iff_dotProduct_mulVec.2 ⟨?_, fun x => by rw [star_trivial]; exact hK0' x⟩
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, hKT]
  have hKg0 : offConstInv L *ᵥ g = 0 :=
    (hpsd.dotProduct_mulVec_zero_iff (x := g)).1 (by rwa [star_trivial])
  have h7 : offConst *ᵥ g = 0 := by
    rw [← hLK, ← mulVec_mulVec, hKg0, mulVec_zero]
  refine hg ?_
  rw [offConst, sub_mulVec, one_mulVec, hPg, sub_zero] at h7
  exact h7

/-- The references of a unit window are comparable: `U_r ≼ 8U_s` for `0 ≤ s` and `r ≤ s + 1`, from
`f·𝓛₀f ≤ 2h₀‖Π₀f‖²`, that is `𝓛₀⁻¹ ≽ (2h₀)⁻¹Π₀`, and `U_s = 𝓛₀⁻¹ + h₀⁻¹(e^s − 1)Π₀`
(§17.3 [sub:warm-3]). -/
private theorem scalarForm_window {E 𝔪 γ : ℝ} {m : ℂ} (h𝔪 : 0 < 𝔪) (hγ : 0 < γ)
    (hγ1 : γ ≤ 1) (hm : FreeRoot l E γ m) {s r : ℝ} (hs : 0 ≤ s) (hr : r ≤ s + 1) :
    LoewnerLe (stepTestBound_Uref (l := l) E 𝔪 γ m r)
      ((8 : ℝ) • stepTestBound_Uref E 𝔪 γ m s) := by
  intro f
  have hY : 0 < m.im := edgeDefs_root_im hγ hm
  have hfree := scalarForm_free (l := l) h𝔪 hγ hγ1 hm
  set d := clData (l := l) E 𝔪 γ m.im (0, 0) (fun _ => m) with hd
  obtain ⟨hRS, hmass, hLT, hLP, hdetL, hK0⟩ := hfree
  have h₀0 : 0 < symScale 𝔪 γ m := by unfold symScale; positivity
  set h₀ := symScale 𝔪 γ m with hh₀
  obtain ⟨hPP, hPT, hoP, hPo, hoo, hoT⟩ := stb_proj (l := l)
  obtain ⟨hKP, hLK, hKL, hKT⟩ := stb_K hLT hLP hdetL
  set K := offConstInv d.Lap with hK
  have hPK : constProj * K = 0 := stb_PX hKT hKP
  -- the upper form of the free Laplacian
  have hL2 : ∀ u : Site l → ℝ, u ⬝ᵥ (d.Lap *ᵥ u) ≤ 2 * h₀ * (u ⬝ᵥ u) := by
    intro u
    obtain ⟨hP0, hrow, hrev, -, -, -, -⟩ := field_markov d hRS
    have hsymP : ∀ x z, d.P z x = d.P x z := fun x z => by
      have h1 := hrev x z
      rw [hmass x, hmass z] at h1
      exact (mul_left_cancel₀ h₀0.ne' h1).symm
    have hT : ∀ x z, d.T0 x z = h₀ * d.P x z := fun x z => by
      have h1 : d.T0 x z = d.mass x * d.P x z := by
        have hm0 : d.m ≠ 0 := hRS.2.1.ne'
        have h1 : d.mass x ≠ 0 := by rw [hmass]; exact h₀0.ne'
        have h2 : d.mass z ≠ 0 := by rw [hmass]; exact h₀0.ne'
        simp only [RespData.T0, RespData.P, RespData.D]
        field_simp
      rw [h1, hmass]
    have hform : u ⬝ᵥ (d.Lap *ᵥ u) =
        h₀ * (∑ x, u x ^ 2) - h₀ * ∑ x, ∑ z, d.P x z * (u x * u z) := by
      have h1 : d.Lap *ᵥ u = fun x => h₀ * u x - h₀ * ∑ z, d.P x z * u z := by
        funext x
        have h2 : (diagonal d.mass *ᵥ u) x = h₀ * u x := by
          rw [mulVec_diagonal, hmass]
        have h3 : (of d.T0 *ᵥ u) x = h₀ * ∑ z, d.P x z * u z := by
          simp only [mulVec, dotProduct, of_apply, hT, Finset.mul_sum, mul_assoc]
        rw [RespData.Lap, sub_mulVec, Pi.sub_apply, h2, h3]
      rw [h1]
      simp only [dotProduct]
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [mul_sub]
      congr 1
      · ring
      · rw [show u x * (h₀ * ∑ z, d.P x z * u z) = h₀ * (u x * ∑ z, d.P x z * u z) by ring,
          Finset.mul_sum]
        congr 1
        exact Finset.sum_congr rfl fun z _ => by ring
    have hcross : -(∑ x, ∑ z, d.P x z * (u x * u z)) ≤ ∑ x, u x ^ 2 := by
      have h1 : ∀ x z, -(d.P x z * (u x * u z)) ≤
          d.P x z * u x ^ 2 / 2 + d.P x z * u z ^ 2 / 2 := fun x z => by
        have := mul_nonneg (hP0 x z) (sq_nonneg (u x + u z))
        nlinarith
      have h2 : ∑ x, ∑ z, d.P x z * u x ^ 2 = ∑ x, u x ^ 2 :=
        Finset.sum_congr rfl fun x _ => by rw [← Finset.sum_mul, hrow, one_mul]
      have h3 : ∑ x, ∑ z, d.P x z * u z ^ 2 = ∑ x, u x ^ 2 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [← Finset.sum_mul]
        have h4 : ∑ x, d.P x z = 1 := by
          rw [show (∑ x, d.P x z) = ∑ x, d.P z x from
            Finset.sum_congr rfl fun x _ => hsymP z x, hrow]
        rw [h4, one_mul]
      calc -(∑ x, ∑ z, d.P x z * (u x * u z))
          = ∑ x, ∑ z, -(d.P x z * (u x * u z)) := by simp only [Finset.sum_neg_distrib]
        _ ≤ ∑ x, ∑ z, (d.P x z * u x ^ 2 / 2 + d.P x z * u z ^ 2 / 2) :=
            Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun z _ => h1 x z
        _ = (∑ x, ∑ z, d.P x z * u x ^ 2) / 2 + (∑ x, ∑ z, d.P x z * u z ^ 2) / 2 := by
            simp only [Finset.sum_add_distrib, ← Finset.sum_div]
        _ = _ := by rw [h2, h3]; ring
    have huu : u ⬝ᵥ u = ∑ x, u x ^ 2 := by simp only [dotProduct, sq]
    rw [hform, huu]
    have := mul_le_mul_of_nonneg_left hcross h₀0.le
    nlinarith
  -- the lower form of the inverse
  set g := offConst *ᵥ f with hg
  set G := g ⬝ᵥ g with hG
  have hGf : f ⬝ᵥ (offConst *ᵥ f) = G := tw_scalar_proj_form hoT hoo f
  have hG0 : 0 ≤ G := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have hKfg : f ⬝ᵥ (K *ᵥ f) = g ⬝ᵥ (K *ᵥ g) := by
    have h1 : offConstᵀ * K * offConst = K := by
      rw [hoT, offConst, Matrix.sub_mul, Matrix.one_mul, hPK, sub_zero, Matrix.mul_sub,
        Matrix.mul_one, hKP, sub_zero]
    conv_lhs => rw [← h1]
    exact stb_dot_conj _ _ _
  have hlow : G / (2 * h₀) ≤ g ⬝ᵥ (K *ᵥ g) := by
    set w := K *ᵥ g with hw
    have hLw : d.Lap *ᵥ w = g := by
      rw [hw, mulVec_mulVec, hLK, hg, mulVec_mulVec, hoo]
    have h0 := (edgeDefs_lap_zero (l := l) (E := E) h𝔪 hγ hγ1 hm).2.1
    have hL0 : ∀ u : Site l → ℝ, 0 ≤ u ⬝ᵥ (d.Lap *ᵥ u) := fun u => by
      obtain ⟨-, -, -, -, -, hL, -⟩ := field_markov d hRS
      have h := hL u
      rwa [zero_mulVec, dotProduct_zero] at h
    have h1 := hL0 (w - (2 * h₀)⁻¹ • g)
    have hsym : w ⬝ᵥ (d.Lap *ᵥ g) = g ⬝ᵥ g := by
      rw [dotProduct_mulVec, ← mulVec_transpose, hLT, hLw]
    have h2 : (w - (2 * h₀)⁻¹ • g) ⬝ᵥ (d.Lap *ᵥ (w - (2 * h₀)⁻¹ • g)) =
        w ⬝ᵥ g - 2 * (2 * h₀)⁻¹ * G + (2 * h₀)⁻¹ ^ 2 * (g ⬝ᵥ (d.Lap *ᵥ g)) := by
      rw [mulVec_sub, mulVec_smul, hLw]
      simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul,
        smul_eq_mul, hsym, ← hG]
      ring
    have h3 := mul_le_mul_of_nonneg_left (hL2 g) (sq_nonneg (2 * h₀)⁻¹)
    rw [h2] at h1
    have h4 : (2 * h₀)⁻¹ ^ 2 * (2 * h₀ * (g ⬝ᵥ g)) = (2 * h₀)⁻¹ * G := by
      rw [← hG]
      field_simp
    have h5 : g ⬝ᵥ w = w ⬝ᵥ g := dotProduct_comm _ _
    have h6 : G / (2 * h₀) = (2 * h₀)⁻¹ * G := by rw [inv_mul_eq_div]
    rw [h5, h6]
    linarith
  -- the reference at `s` and at `r`
  have hUs : f ⬝ᵥ (stepTestBound_Uref (l := l) E 𝔪 γ m s *ᵥ f) =
      f ⬝ᵥ (K *ᵥ f) + h₀⁻¹ * (Real.exp s - 1) * G := by
    have hU : stepTestBound_Uref (l := l) E 𝔪 γ m s =
        K + (h₀⁻¹ * (Real.exp s - 1)) • offConst := by
      have h1 : d.β / d.m = h₀ := tw_scalar_c0 h𝔪 hγ hY
      simp only [stepTestBound_Uref, refU, ← hd, h1, ← hK]
    rw [hU, add_mulVec, dotProduct_add, smul_mulVec, dotProduct_smul, smul_eq_mul, hGf]
  have hdiff := tw_scalar_U_sub (l := l) (E := E) h𝔪 hγ hY s r f
  rw [hGf] at hdiff
  have hes : 1 ≤ Real.exp s := Real.one_le_exp hs
  have her : Real.exp r ≤ 3 * Real.exp s := by
    have h1 : Real.exp r ≤ Real.exp (s + 1) := Real.exp_le_exp.2 hr
    rw [Real.exp_add] at h1
    have h2 := Real.exp_one_lt_d9
    have h3 := mul_le_mul_of_nonneg_left (show Real.exp 1 ≤ 3 by linarith) (Real.exp_pos s).le
    linarith
  have h₀i : 0 < h₀⁻¹ := inv_pos.2 h₀0
  have hlow2 : h₀⁻¹ * (Real.exp s / 2) * G ≤
      f ⬝ᵥ (stepTestBound_Uref (l := l) E 𝔪 γ m s *ᵥ f) := by
    rw [hUs, hKfg]
    have e : G / (2 * h₀) = h₀⁻¹ * (1 / 2) * G := by field_simp
    rw [e] at hlow
    have h1 : h₀⁻¹ * (Real.exp s / 2) * G ≤
        h₀⁻¹ * (1 / 2) * G + h₀⁻¹ * (Real.exp s - 1) * G := by
      have h2 : Real.exp s / 2 ≤ 1 / 2 + (Real.exp s - 1) := by linarith
      have h3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 h₀i.le) hG0
      linarith
    linarith
  have hr2 : f ⬝ᵥ (stepTestBound_Uref (l := l) E 𝔪 γ m r *ᵥ f) =
      f ⬝ᵥ (stepTestBound_Uref (l := l) E 𝔪 γ m s *ᵥ f) + h₀⁻¹ * (Real.exp r - Real.exp s) * G := by
    linarith
  have h7 : h₀⁻¹ * (Real.exp r - Real.exp s) * G ≤
      4 * (h₀⁻¹ * (Real.exp s / 2) * G) := by
    have h1 : Real.exp r - Real.exp s ≤ 4 * (Real.exp s / 2) := by linarith
    have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 h₀i.le) hG0
    linarith
  have h8 : 0 ≤ h₀⁻¹ * (Real.exp s / 2) * G :=
    mul_nonneg (mul_nonneg h₀i.le (by positivity)) hG0
  rw [smul_mulVec, dotProduct_smul, smul_eq_mul, hr2]
  linarith

/-- The sizes of `L = l²` in the frame: `𝔟 ≤ L`, `60 log 𝔪 ≤ L`, `4 ≤ L`, and
`𝔪^{−1/2} ≤ 𝔟^{−dExp/100}`. -/
theorem tw_scalar_sizes {E 𝔪 γ 𝔟 ρ Δ cg Cg B₀ V : ℝ} {m : ℂ}
    (h : Tw_ScalarEnv l E 𝔪 γ 𝔟 ρ Δ cg Cg B₀ V m) :
    𝔟 ≤ (l : ℝ) ^ 2 ∧ 60 * Real.log 𝔪 ≤ (l : ℝ) ^ 2 ∧ 4 ≤ (l : ℝ) ^ 2 ∧
      𝔪 ^ (-(1 / 2 : ℝ)) ≤ 𝔟 ^ (-(dExp / 100)) := by
  have hm := h.h𝔪
  have hl64 : 𝔪 ^ 64 ≤ (l : ℝ) ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left h.hside (show 0 ≤ 𝔪 by linarith)
    have h2 := mul_le_mul_of_nonneg_right h.hγ𝔪 (sq_nonneg (l : ℝ))
    calc 𝔪 ^ 64 = 𝔪 * 𝔪 ^ 63 := by ring
      _ ≤ 𝔪 * (γ * (l : ℝ) ^ 2) := h1
      _ = γ * 𝔪 * (l : ℝ) ^ 2 := by ring
      _ ≤ 1 * (l : ℝ) ^ 2 := h2
      _ = (l : ℝ) ^ 2 := one_mul _
  have h1 : 𝔪 ^ 2 ≤ (l : ℝ) ^ 2 :=
    (pow_le_pow_right₀ (by linarith) (by norm_num)).trans hl64
  have h2 := Real.log_le_sub_one_of_pos (show 0 < 𝔪 by linarith)
  have h3 := h.h𝔟
  refine ⟨h.h𝔟𝔪.trans h1, by nlinarith, by nlinarith, ?_⟩
  calc 𝔪 ^ (-(1 / 2 : ℝ)) = (𝔪 ^ 2) ^ (-(1 / 4 : ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
        norm_num
    _ ≤ 𝔟 ^ (-(1 / 4 : ℝ)) := Real.rpow_le_rpow_of_nonpos (by linarith) h.h𝔟𝔪 (by norm_num)
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le h3.le (by norm_num [dExp])

/-- The time steps before the stopping index are at most `l^{−2}`. -/
theorem tw_scalar_step_le {E 𝔪 γ 𝔟 ρ Δ cg Cg B₀ V CP C Cp L₀ C₁ A₁ : ℝ} {m : ℂ} {n : ℕ}
    {Ωs : Fin (n + 1) → Type}
    [∀ k, MeasurableSpace (Ωs k)] (h : Tw_ScalarEnv l E 𝔪 γ 𝔟 ρ Δ cg Cg B₀ V m) {g : GridNodes n}
    {ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ} {k : ℕ → ℕ}
    {ω : GridSpace (Site l) n Ωs} {N j r e : ℕ}
    (R : Tw_ScalarRun E 𝔪 γ 𝔟 ρ Δ V CP C Cp L₀ C₁ A₁ m g ℰ k ω N j)
    (S : Tw_ScalarSeg E 𝔪 γ 𝔟 ρ Δ CP C Cp m g ℰ k ω j r e) (i : ℕ) (hi : k r ≤ i) (hie : i < e) :
    gridTime g (i + 1) - gridTime g i ≤ ((l : ℝ) ^ 2)⁻¹ := by
  have h1 := (R.hstep i (by have := S.hen; omega) (tw_scalar_draw R S i hi hie)).1
  have h2 := norm_nonneg (gridX g γ (i + 1) ω - gridX g γ i ω)
  have hL4 := (tw_scalar_sizes h).2.2.1
  have hV1 : 1 ≤ V := by linarith [h.hlV]
  have h3 : V ^ (-18 : ℝ) ≤ V⁻¹ := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hV1 (by norm_num)
  have h4 : V⁻¹ ≤ ((l : ℝ) ^ 2)⁻¹ := inv_anti₀ (by linarith) h.hlV
  have h5 : V ^ (-18 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hV1 (by norm_num)
  have h6 : 0 ≤ V ^ (-18 : ℝ) := Real.rpow_nonneg (by linarith) _
  have h8 := mul_le_mul_of_nonneg_left (show ρ ≤ 1 by linarith [h.hρV]) h6
  nlinarith

/-! ### A node of a stage -/

/-- The data of a node of a stage for the form lines: the drift of `𝒦` and the derivatives of `𝒦`
along the noise kill constants, and the form of the drift is `∑_a (Π₀f)_a²/c_a` up to
`2C_F(‖v‖_∞ + √ε + ε) + 4D(ε^{2/3} + ε + 𝔪^{−1/2})` times the reference form. -/
private theorem scalarForm_node_form (B₀ CI : ℝ) (hB₀ : 0 ≤ B₀) (hCI : 0 < CI) :
    ∃ CF : ℝ, 0 < CF ∧
    ∀ (l : ℕ) [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]
      {E 𝔪 γ 𝔟 ρ Δ cg Cg V CP C Cp : ℝ} {m : ℂ} (_ : Tw_ScalarEnv l E 𝔪 γ 𝔟 ρ Δ cg Cg B₀ V m)
      {g : GridNodes n} {ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ}
      {k : ℕ → ℕ} {ω : GridSpace (Site l) n Ωs} {r i : ℕ},
      (∀ (H0 : Matrix (Site l) (Site l) ℂ) (ν : (Site l → ℝ) × ℝ → Site l → ℂ)
        (U : Set ((Site l → ℝ) × ℝ)) (Z : Site l → ℝ) (s : ℝ), 0 ≤ s →
        let p : (Site l → ℝ) × ℝ := (Z, s + Real.log (1 / (𝔪 * γ)))
        BranchState' H0 E (1 / 𝔪) m.im (1 * (2 * B₀ + 64)) (4 / 3) 𝔪 ν U p →
        let d := Anderson2D.Stage.baseBranch H0 E (1 / 𝔪) m.im ν p
        let ε := d.J 0 / d.m
        (∀ x, 1 / 2 ≤ d.y x ∧ d.y x ≤ 2) →
        LoewnerLe (∑ j, (noiseM (1 / 𝔪) (baseLap H0 E (1 / 𝔪) m.im ν) p j).map Complex.re *
            stepTestBound_Uref E 𝔪 γ m s *
            (noiseM (1 / 𝔪) (baseLap H0 E (1 / 𝔪) m.im ν) p j).map Complex.re)
          ((CI * (ε ^ (2 / 3 : ℝ) + ε + 𝔪 ^ (-(1 / 2 : ℝ)))) • d.Lap)) →
      1 ≤ Cp →
      (∀ j ω, (ℰ j ω).IsSymm) → StrictMono k →
      k r ≤ i → i < k (r + 1) → gridTime g i ≤ 60 * Real.log 𝔪 →
      passDiagTests_stop E 𝔪 γ 𝔟 ρ CP C Δ Cp m g ℰ k ω i →
    let d := stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r i
    let X : RespData l → Matrix (Site l) (Site l) ℂ :=
      fun d => (offConstInv d.Lap).map fun r => (r : ℂ)
    let G := genM (1 / 𝔪) (baseObsFn (stageBaseE m.im ℰ ω (r + 1)) E (1 / 𝔪) m.im ρ X
      ((stageRunE E 𝔪 γ 𝔟 ρ m g ℰ k ω r i).getD 0))
      (gridX g γ i ω, gridTime g i + Real.log (1 / (𝔪 * γ)))
    let D : Site l → Matrix (Site l) (Site l) ℂ := fun y => of fun a b =>
      fderiv ℝ (fun Z => stageObsFnE E 𝔪 γ 𝔟 ρ m g ℰ k ω r (fun _ d => X d) i Z a b)
        (gridX g γ i ω) (Pi.single y 1)
    G * constProj.map Complex.ofReal = 0 ∧ constProj.map Complex.ofReal * G = 0 ∧
      (∀ y, D y * constProj.map Complex.ofReal = 0 ∧ constProj.map Complex.ofReal * D y = 0) ∧
      ∀ f : Site l → ℝ, |f ⬝ᵥ (G.map Complex.re *ᵥ f) -
          ∑ a, (offConst *ᵥ f) a ^ 2 / d.mass a| ≤
        (2 * (CF * (supNorm d.v + Real.sqrt (d.J 0 / d.m) + d.J 0 / d.m)) +
            4 * (CI * ((d.J 0 / d.m) ^ (2 / 3 : ℝ) + d.J 0 / d.m + 𝔪 ^ (-(1 / 2 : ℝ))))) *
          (f ⬝ᵥ (stepTestBound_Uref (l := l) E 𝔪 γ m (gridTime g i) *ᵥ f)) := by
  obtain ⟨CF, hCF, HF⟩ := cl_forms' (4 / 3) (1 * (2 * B₀ + 64)) (by norm_num) (by linarith)
  refine ⟨CF, hCF, ?_⟩
  intro l _ n Ωs _ E 𝔪 γ 𝔟 ρ Δ cg Cg V CP C Cp m h g ℰ k ω r i HI hCp hs hk hji hij ht hord d X G D
  have h𝔪0 : 0 < 𝔪 := by linarith [h.h𝔪]
  have h𝔪1 : 1 ≤ 𝔪 := by linarith [h.h𝔪]
  have hY0 : 0 < m.im := h.hY0
  have hγ0 : 0 < γ := h.hγ
  have hγ1 : γ ≤ 1 := by nlinarith [h.hγ𝔪, h.h𝔪]
  have hγ : (0 : ℝ) < 1 / 𝔪 := one_div_pos.2 h𝔪0
  obtain ⟨hc0, hshift⟩ := remVar_shift h𝔪0 hγ0 h.hγ𝔪 (gridTime g i)
  have ht0 : 0 ≤ gridTime g i := stb_time_nonneg g i
  obtain ⟨hst, hbd, hbs, ⟨T, hT⟩, hRSd, hQ, hy, hε, hε0, hunit, -, -, -, -, -,
    hK0, hKlo, hKhi⟩ :=
    tw_scalar_bundle h hCp g ℰ k ω hs hk r i hji hij ht hord
  set H0 := stageBaseE m.im ℰ ω (r + 1) with hH0
  set ν₀ := (stageRunE E 𝔪 γ 𝔟 ρ m g ℰ k ω r i).getD 0 with hν₀
  set p : (Site l → ℝ) × ℝ := (gridX g γ i ω, gridTime g i + Real.log (1 / (𝔪 * γ))) with hp
  set ν := stepTestBound_nu H0 E (1 / 𝔪) ρ ν₀ with hν
  set U := stepTestBound_U ((l : ℝ) ^ 2) ρ p with hU
  have hst' := hst
  obtain ⟨hRS, -, -, -, hbr, hpU, -, -⟩ := hst'
  set F : (Site l → ℝ) × ℝ → Matrix (Site l) (Site l) ℝ :=
    fun q => (Anderson2D.Stage.baseBranch H0 E (1 / 𝔪) m.im ν q).Lap with hFdef
  have hFp : F p = d.Lap := by
    change (Anderson2D.Stage.baseBranch H0 E (1 / 𝔪) m.im ν p).Lap = d.Lap
    rw [hbd]
  have hV1 : 1 ≤ (l : ℝ) ^ 2 := hT.one_le
  have hγY : 1 / 𝔪 * m.im ≤ ((l : ℝ) ^ 2) ^ 2 := by
    have h1 : 1 / 𝔪 * m.im ≤ 1 := by
      rw [div_mul_eq_mul_div, one_mul, div_le_one h𝔪0]
      exact h.hYm
    exact h1.trans (one_le_pow₀ hV1)
  have hF : ∀ a b, ContDiffOn ℝ 2 (fun q => F q a b) U := fun a b =>
    ((be_cap_lap hT hγ hY0 hγY a b).2.1).of_le (by norm_num)
  have hsym : ∀ q ∈ U, (F q)ᵀ = F q := fun q hq => (stb_lap (Y := m.im) hRS hγ hY0 hbr hq).1
  have hPi : ∀ q ∈ U, F q * constProj = 0 := fun q hq => (stb_lap (Y := m.im) hRS hγ hY0 hbr hq).2
  have hdet : IsUnit (F p + constProj).det := by rw [hFp]; exact hunit
  have hLT : d.Lapᵀ = d.Lap := by rw [← hFp]; exact hsym p hpU
  have hLP : d.Lap * constProj = 0 := by rw [← hFp]; exact hPi p hpU
  obtain ⟨hKP, hLK, hKL, hKT⟩ := stb_K hLT hLP hunit
  set K := offConstInv d.Lap with hKdef
  have hPK : constProj * K = 0 := stb_PX hKT hKP
  set Kc : (Site l → ℝ) × ℝ → Matrix (Site l) (Site l) ℂ :=
    fun q => (offConstInv (F q)).map Complex.ofReal with hKc
  have hKcp : Kc p = K.map Complex.ofReal := by
    change (offConstInv (F p)).map Complex.ofReal = _
    rw [hFp]
  set Fc : (Site l → ℝ) × ℝ → Matrix (Site l) (Site l) ℂ :=
    fun q => (F q).map Complex.ofReal with hFc
  have hFcp : Fc p = d.Lap.map Complex.ofReal := by
    change (F p).map Complex.ofReal = _
    rw [hFp]
  have hobs : baseObsFn H0 E (1 / 𝔪) m.im ρ X ν₀ = Kc := rfl
  have hGform : G = -(Kc p * genM (1 / 𝔪) Fc p * Kc p) +
      ∑ y, Kc p * noiseM (1 / 𝔪) Fc p y * Kc p * noiseM (1 / 𝔪) Fc p y * Kc p :=
    (offConstInv_rule hγ.le hbr.1 hpU hF hsym hPi hdet).2
  have hKn := fun y => stb_K_noise hγ hbr.1 hpU hF hsym hPi hdet y
  set Nr : Site l → Matrix (Site l) (Site l) ℝ :=
    fun y => (noiseM (1 / 𝔪) Fc p y).map Complex.re with hNr
  have hNreal : ∀ y, noiseM (1 / 𝔪) Fc p y = (Nr y).map Complex.ofReal := by
    intro y
    ext a b
    simp only [hNr, hFc, noiseM, noiseCoef, of_apply, Matrix.map_apply]
    rw [stb_fderiv_ofReal (fun Z => F (Z, p.2) a b), ← Complex.ofReal_mul, Complex.ofReal_re]
  have hNsym : ∀ y, (Nr y)ᵀ = Nr y := by
    intro y
    ext a b
    simp only [transpose_apply, hNr, hFc, noiseM, noiseCoef, of_apply, Matrix.map_apply]
    have hopen : IsOpen {Z : Site l → ℝ | (Z, p.2) ∈ U} :=
      hbr.1.preimage (continuous_id.prodMk continuous_const)
    have hev : (fun Z => ((F (Z, p.2) b a : ℝ) : ℂ)) =ᶠ[nhds p.1]
        fun Z => ((F (Z, p.2) a b : ℝ) : ℂ) := by
      filter_upwards [hopen.mem_nhds (show (p.1, p.2) ∈ U from hpU)] with Z hZ
      have h1 := congrFun (congrFun (hsym _ hZ) a) b
      simp only [transpose_apply] at h1
      rw [h1]
    rw [hev.fderiv_eq]
  -- the drift kills constants
  have hG0 : G * constProj.map Complex.ofReal = 0 ∧ constProj.map Complex.ofReal * G = 0 := by
    have h1 := fun X' => scalarForm_kills hKP hPK X'
    have e : G = K.map Complex.ofReal * (-(genM (1 / 𝔪) Fc p) +
        ∑ y, noiseM (1 / 𝔪) Fc p y * K.map Complex.ofReal * noiseM (1 / 𝔪) Fc p y) *
        K.map Complex.ofReal := by
      rw [hGform, hKcp, Matrix.mul_add, Matrix.add_mul, Matrix.mul_neg, Matrix.neg_mul,
        Matrix.mul_sum, Matrix.sum_mul]
      simp only [Matrix.mul_assoc]
    rw [e]
    exact h1 _
  have hD : ∀ y, D y = ((-(Real.sqrt (remVar (1 / 𝔪) p.2))⁻¹) •
        (K * Nr y * K)).map Complex.ofReal ∧ (K * Nr y * K) * constProj = 0 ∧
      constProj * (K * Nr y * K) = 0 := by
    intro y
    obtain ⟨h1, h2, h3⟩ := hKn y
    rw [hFp] at h1 h2 h3
    have hR1 : (K * Nr y * K) * constProj = 0 := h3
    have hR2 : constProj * (K * Nr y * K) = 0 := stb_PX h2 h3
    refine ⟨?_, hR1, hR2⟩
    have hβ : 0 < remVar (1 / 𝔪) p.2 := mul_pos hγ (Real.exp_pos _)
    have hsq : (Real.sqrt (remVar (1 / 𝔪) p.2) : ℝ) ≠ 0 := (Real.sqrt_pos.2 hβ).ne'
    have hfun : ∀ a b, (fun Z => stageObsFnE E 𝔪 γ 𝔟 ρ m g ℰ k ω r (fun _ d => X d) i Z a b) =
        fun Z => Kc (Z, p.2) a b := by
      intro a b
      funext Z
      rw [stageObsFnE_eq_run E 𝔪 γ 𝔟 ρ m g ℰ k hk ω r i hji hij X Z h𝔪0 hγ0, ← hH0, ← hν₀, hobs]
    ext a b
    have h4 : noiseM (1 / 𝔪) Kc p y a b =
        ((Real.sqrt (remVar (1 / 𝔪) p.2) : ℝ) : ℂ) *
          fderiv ℝ (fun Z => Kc (Z, p.2) a b) p.1 (Pi.single y 1) := rfl
    have h6 : noiseM (1 / 𝔪) Kc p y =
        ((Real.sqrt (remVar (1 / 𝔪) p.2) : ℝ) : ℂ) • ((-(Real.sqrt (remVar (1 / 𝔪) p.2))⁻¹) •
          (K * Nr y * K)).map Complex.ofReal := h1
    rw [h6, Matrix.smul_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul]
      at h4
    have h5 : fderiv ℝ (fun Z => Kc (Z, p.2) a b) p.1 (Pi.single y 1) =
        (((-(Real.sqrt (remVar (1 / 𝔪) p.2))⁻¹) * (K * Nr y * K) a b : ℝ) : ℂ) := by
      apply mul_left_cancel₀ (show ((Real.sqrt (remVar (1 / 𝔪) p.2) : ℝ) : ℂ) ≠ 0 by
        exact_mod_cast hsq)
      exact h4.symm
    change fderiv ℝ (fun Z => stageObsFnE E 𝔪 γ 𝔟 ρ m g ℰ k ω r (fun _ d => X d) i Z a b) p.1
      (Pi.single y 1) = _
    rw [hfun a b, h5]
    rfl
  refine ⟨hG0.1, hG0.2, fun y => ?_, fun f => ?_⟩
  · obtain ⟨e, h1, h2⟩ := hD y
    have h0 : (0 : Matrix (Site l) (Site l) ℝ).map Complex.ofReal = 0 := by
      ext a b
      simp
    rw [e]
    constructor
    · rw [← stb_ofReal_mul, Matrix.smul_mul, h1, smul_zero, h0]
    · rw [← stb_ofReal_mul, Matrix.mul_smul, h2, smul_zero, h0]
  -- the form of the drift
  set g' := offConst *ᵥ f with hg'
  set q := f ⬝ᵥ (stepTestBound_Uref (l := l) E 𝔪 γ m (gridTime g i) *ᵥ f) with hq
  set Uf := stepTestBound_Uref (l := l) E 𝔪 γ m (gridTime g i) with hUf
  have hU0 := (scalarForm_Uref h𝔪0 hγ0 hγ1 h.hm ht0).2.1
  have hq0 : 0 ≤ q := by
    have := hU0 f
    rwa [Matrix.zero_mulVec, dotProduct_zero] at this
  set w := K *ᵥ f with hw
  have hKf : w ⬝ᵥ (d.Lap *ᵥ w) = f ⬝ᵥ (K *ᵥ f) := by
    have h1 := stb_dot_conj K d.Lap f
    rw [hKT] at h1
    rw [hw, ← h1]
    congr 2
    rw [hKL, offConst, Matrix.sub_mul, Matrix.one_mul, hPK, sub_zero]
  have hKfq : f ⬝ᵥ (K *ᵥ f) ≤ 2 * q := by
    have := hKhi f
    rwa [smul_mulVec, dotProduct_smul, smul_eq_mul] at this
  set Γ : Matrix (Site l) (Site l) ℂ := diagonal fun x => (((d.mass x)⁻¹ : ℝ) : ℂ) with hΓ
  set Lc := Fc p with hLc
  set R := genM (1 / 𝔪) Fc p + Lc * Γ * Lc with hR
  have hRb : ‖(fun i => (w i : ℂ)) ⬝ᵥ (R *ᵥ fun i => (w i : ℂ))‖ ≤
      CF * (supNorm d.v + Real.sqrt (d.J 0 / d.m) + d.J 0 / d.m) *
        (w ⬝ᵥ (d.Lap *ᵥ w)) := by
    have h1 := HF l H0 E (1 / 𝔪) m.im 𝔪 ν U p hst w
    rw [hbd] at h1
    exact h1
  have hLKc : K.map Complex.ofReal * Lc = (offConst : Matrix (Site l) (Site l) ℝ).map
      Complex.ofReal := by
    change K.map Complex.ofReal * Fc p = _
    rw [show Fc p = d.Lap.map Complex.ofReal from hFcp, ← stb_ofReal_mul, hKL]
  have hKLc : Lc * K.map Complex.ofReal = (offConst : Matrix (Site l) (Site l) ℝ).map
      Complex.ofReal := by
    change Fc p * K.map Complex.ofReal = _
    rw [show Fc p = d.Lap.map Complex.ofReal from hFcp, ← stb_ofReal_mul, hLK]
  have hGsplit : G = (offConst : Matrix (Site l) (Site l) ℝ).map Complex.ofReal * Γ *
        (offConst : Matrix (Site l) (Site l) ℝ).map Complex.ofReal -
        K.map Complex.ofReal * R * K.map Complex.ofReal +
        ∑ y, K.map Complex.ofReal * (Nr y).map Complex.ofReal * K.map Complex.ofReal *
          (Nr y).map Complex.ofReal * K.map Complex.ofReal := by
    have e1 : genM (1 / 𝔪) Fc p = R - Lc * Γ * Lc := by rw [hR]; abel
    have e2 : K.map Complex.ofReal * (Lc * Γ * Lc) * K.map Complex.ofReal =
        (offConst : Matrix (Site l) (Site l) ℝ).map Complex.ofReal * Γ *
          (offConst : Matrix (Site l) (Site l) ℝ).map Complex.ofReal := by
      calc K.map Complex.ofReal * (Lc * Γ * Lc) * K.map Complex.ofReal
          = (K.map Complex.ofReal * Lc) * Γ * (Lc * K.map Complex.ofReal) := by
            simp only [Matrix.mul_assoc]
        _ = _ := by rw [hLKc, hKLc]
    rw [hGform, hKcp, e1, Matrix.mul_sub, Matrix.sub_mul, e2, neg_sub]
    simp only [hNreal]
  set fc : Site l → ℂ := fun x => ((f x : ℝ) : ℂ) with hfc
  have hsymC : ∀ (A : Matrix (Site l) (Site l) ℝ), Aᵀ = A → ∀ (Y : Matrix (Site l) (Site l) ℂ)
      (u : Site l → ℝ), (fun x => ((u x : ℝ) : ℂ)) ⬝ᵥ ((A.map Complex.ofReal * Y *
        A.map Complex.ofReal) *ᵥ fun x => ((u x : ℝ) : ℂ)) =
      (fun x => (((A *ᵥ u) x : ℝ) : ℂ)) ⬝ᵥ (Y *ᵥ fun x => (((A *ᵥ u) x : ℝ) : ℂ)) := by
    intro A hA Y u
    have h1 : (A.map Complex.ofReal)ᵀ = A.map Complex.ofReal := by
      ext a b
      have := congrFun (congrFun hA a) b
      simp only [transpose_apply] at this
      simp [this]
    rw [← mulVec_mulVec, ← mulVec_mulVec, scalarForm_ofReal_mulVec, dotProduct_mulVec,
      ← mulVec_transpose, h1, scalarForm_ofReal_mulVec]
  have hform1 : fc ⬝ᵥ (((offConst : Matrix (Site l) (Site l) ℝ).map Complex.ofReal * Γ *
      (offConst : Matrix (Site l) (Site l) ℝ).map Complex.ofReal) *ᵥ fc) =
      ((∑ a, g' a ^ 2 / d.mass a : ℝ) : ℂ) := by
    rw [hfc, hsymC offConst stb_proj.2.2.2.2.2 Γ f, ← hg']
    simp only [dotProduct, hΓ, mulVec_diagonal]
    push_cast
    exact Finset.sum_congr rfl fun a _ => by ring
  have hform2 : fc ⬝ᵥ ((K.map Complex.ofReal * R * K.map Complex.ofReal) *ᵥ fc) =
      (fun x => ((w x : ℝ) : ℂ)) ⬝ᵥ (R *ᵥ fun x => ((w x : ℝ) : ℂ)) := by
    rw [hfc, hsymC K hKT R f]
  have hform3 : ∀ y, fc ⬝ᵥ ((K.map Complex.ofReal * (Nr y).map Complex.ofReal *
      K.map Complex.ofReal * (Nr y).map Complex.ofReal * K.map Complex.ofReal) *ᵥ fc) =
      (((Nr y *ᵥ w) ⬝ᵥ (K *ᵥ (Nr y *ᵥ w)) : ℝ) : ℂ) := by
    intro y
    have e : K.map Complex.ofReal * (Nr y).map Complex.ofReal * K.map Complex.ofReal *
        (Nr y).map Complex.ofReal * K.map Complex.ofReal =
        K.map Complex.ofReal * ((Nr y).map Complex.ofReal * K.map Complex.ofReal *
          (Nr y).map Complex.ofReal) * K.map Complex.ofReal := by
      simp only [Matrix.mul_assoc]
    rw [e, hfc, hsymC K hKT _ f, ← hw, hsymC (Nr y) (hNsym y) _ w, scalarForm_ofReal_mulVec]
    simp [dotProduct]
  have hform : f ⬝ᵥ (G.map Complex.re *ᵥ f) = (∑ a, g' a ^ 2 / d.mass a) -
      ((fun x => ((w x : ℝ) : ℂ)) ⬝ᵥ (R *ᵥ fun x => ((w x : ℝ) : ℂ))).re +
      ∑ y, (Nr y *ᵥ w) ⬝ᵥ (K *ᵥ (Nr y *ᵥ w)) := by
    have hre : f ⬝ᵥ (G.map Complex.re *ᵥ f) = ((fun x => ((f x : ℝ) : ℂ)) ⬝ᵥ
        (G *ᵥ fun x => ((f x : ℝ) : ℂ))).re := by
      simp [dotProduct, mulVec, Complex.re_sum, Finset.mul_sum]
    rw [hre, ← hfc, hGsplit, add_mulVec, sub_mulVec, sum_mulVec, dotProduct_add,
      dotProduct_sub, dotProduct_sum, hform1, hform2]
    simp only [hform3, Complex.add_re, Complex.sub_re, Complex.ofReal_re, Complex.re_sum]
  -- the bounds
  set δR := CF * (supNorm d.v + Real.sqrt (d.J 0 / d.m) + d.J 0 / d.m) with hδR
  set δI := CI * ((d.J 0 / d.m) ^ (2 / 3 : ℝ) + d.J 0 / d.m + 𝔪 ^ (-(1 / 2 : ℝ))) with hδI
  have hsup0 : 0 ≤ supNorm d.v := Real.iSup_nonneg fun _ => norm_nonneg _
  have hδR0 : 0 ≤ δR :=
    mul_nonneg hCF.le (add_nonneg (add_nonneg hsup0 (Real.sqrt_nonneg _)) hε0)
  have hδI0 : 0 ≤ δI := mul_nonneg hCI.le (add_nonneg (add_nonneg (Real.rpow_nonneg hε0 _) hε0)
    (Real.rpow_nonneg h𝔪0.le _))
  have hB1 : |((fun x => ((w x : ℝ) : ℂ)) ⬝ᵥ (R *ᵥ fun x => ((w x : ℝ) : ℂ))).re| ≤
      2 * δR * q := by
    refine (Complex.abs_re_le_norm _).trans (hRb.trans ?_)
    rw [hKf]
    have := mul_le_mul_of_nonneg_left hKfq hδR0
    linarith
  have hB2 : 0 ≤ ∑ y, (Nr y *ᵥ w) ⬝ᵥ (K *ᵥ (Nr y *ᵥ w)) ∧
      ∑ y, (Nr y *ᵥ w) ⬝ᵥ (K *ᵥ (Nr y *ᵥ w)) ≤ 4 * δI * q := by
    refine ⟨Finset.sum_nonneg fun y _ => ?_, ?_⟩
    · have := hK0 (Nr y *ᵥ w)
      rwa [Matrix.zero_mulVec, dotProduct_zero] at this
    have hcl : LoewnerLe (∑ y, Nr y * Uf * Nr y) (δI • d.Lap) := by
      have h0 := HI H0 ν U (gridX g γ i ω) (gridTime g i) ht0 hst
        (by rw [hbd]; exact fun x => ⟨(hy x).1, by linarith [(hy x).2]⟩)
      rw [hbd] at h0
      exact h0
    have h1 : ∀ y, (Nr y *ᵥ w) ⬝ᵥ (K *ᵥ (Nr y *ᵥ w)) ≤
        2 * (w ⬝ᵥ ((Nr y * Uf * Nr y) *ᵥ w)) := by
      intro y
      have h2 := hKhi (Nr y *ᵥ w)
      rw [smul_mulVec, dotProduct_smul, smul_eq_mul] at h2
      have h3 := stb_dot_conj (Nr y) Uf w
      rw [hNsym y] at h3
      rw [h3]
      exact h2
    have h4 : ∑ y, w ⬝ᵥ ((Nr y * Uf * Nr y) *ᵥ w) ≤ δI * (w ⬝ᵥ (d.Lap *ᵥ w)) := by
      have h5 := hcl w
      rw [sum_mulVec, dotProduct_sum, smul_mulVec, dotProduct_smul, smul_eq_mul] at h5
      exact h5
    refine (Finset.sum_le_sum fun y _ => h1 y).trans ?_
    rw [← Finset.mul_sum]
    rw [hKf] at h4
    have h6 := mul_le_mul_of_nonneg_left hKfq hδI0
    linarith
  rw [hform]
  have h7 := abs_le.1 hB1
  rw [abs_le]
  have h8 : (2 * δR + 4 * δI) * q = 2 * δR * q + 4 * δI * q := by ring
  have h9 : 0 ≤ 4 * δI * q := by positivity
  have h10 : 0 ≤ 2 * δR * q := by positivity
  constructor
  · rw [show 2 * δR + 4 * δI = 2 * δR + 4 * δI from rfl]
    linarith [hB2.1]
  · linarith [hB2.2]


/-- The test of the form on the unit time windows of a stage (§17.3) gives
`|f·(Re P)f| ≤ ⌈2L₀⌉·8·tol·f·U_{t_e}f` for the primitive `P` of `𝒦` from the first node of the
stage up to the node `e`. -/
private theorem scalarForm_windows {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]
    {E 𝔪 γ 𝔟 ρ L₀ tol : ℝ} {m : ℂ} (h𝔪 : 0 < 𝔪) (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    (hm : FreeRoot l E γ m) (hY : 0 < m.im)
    (g : GridNodes n) (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ)
    (k : ℕ → ℕ) (ω : GridSpace (Site l) n Ωs) (OK : GridSpace (Site l) n Ωs → ℕ → Prop)
    (r e : ℕ) (hre : k r ≤ e) (her : e ≤ k (r + 1)) (hen : e ≤ n)
    (hlen : gridTime g (k (r + 1)) - gridTime g (k r) ≤ 2 * L₀) (htol : 0 ≤ tol)
    (hstop : e ≤ k r + stageStop (OK ω) k r)
    (htest : InvTestOKE E 𝔪 γ 𝔟 ρ m g ℰ k OK L₀ tol ω r) (f : Site l → ℝ) :
    |f ⬝ᵥ ((gridPrimitive g γ (stageObsFnE E 𝔪 γ 𝔟 ρ m g ℰ k ω r kObs) ω (k r) e).map
        Complex.re *ᵥ f)| ≤
      (⌈2 * L₀⌉₊ : ℝ) *
        (8 * tol * (f ⬝ᵥ (stepTestBound_Uref (l := l) E 𝔪 γ m (gridTime g e) *ᵥ f))) := by
  classical
  set F := stageObsFnE E 𝔪 γ 𝔟 ρ m g ℰ k ω r kObs with hF
  set q : ℝ → ℝ := fun t => f ⬝ᵥ (stepTestBound_Uref (l := l) E 𝔪 γ m t *ᵥ f) with hq
  have hq0 : ∀ t, 0 ≤ t → 0 ≤ q t := by
    intro t ht
    obtain ⟨-, hU0, -, -⟩ := scalarForm_Uref (l := l) h𝔪 hγ hγ1 hm ht
    have := hU0 f
    rwa [Matrix.zero_mulVec, dotProduct_zero] at this
  set s0 := gridTime g (k r) with hs0
  set Pred : ℕ → ℕ → Prop := fun w i => k r ≤ i ∧ (e ≤ i ∨ (w : ℝ) ≤ gridTime g i - s0)
    with hPred
  have hex : ∀ w, ∃ i, Pred w i := fun w => ⟨e, hre, Or.inl le_rfl⟩
  set c : ℕ → ℕ := fun w => Nat.find (hex w) with hc
  have hcspec : ∀ w, Pred w (c w) := fun w => Nat.find_spec (hex w)
  have hcle : ∀ w, c w ≤ e := fun w => Nat.find_min' (hex w) ⟨hre, Or.inl le_rfl⟩
  have hc0 : c 0 = k r := by
    refine le_antisymm (Nat.find_min' (hex 0) ⟨le_rfl, Or.inr ?_⟩) (hcspec 0).1
    rw [Nat.cast_zero, ← hs0, sub_self]
  have hcm : ∀ w, c w ≤ c (w + 1) := fun w => by
    have h1 := hcspec (w + 1)
    refine Nat.find_min' (hex w) ⟨h1.1, h1.2.imp id fun h => le_trans ?_ h⟩
    exact_mod_cast Nat.le_succ w
  set M : ℕ := ⌈2 * L₀⌉₊ with hM
  have hML : 2 * L₀ ≤ (M : ℝ) := Nat.le_ceil _
  have hcM : c M = e := by
    refine le_antisymm (hcle M) ?_
    by_contra hcon
    rw [not_le] at hcon
    rcases (hcspec M).2 with h | h
    · omega
    · have h1 := scalarForm_time_lt g hcon hen
      have h2 := stb_time_mono g her
      linarith
  have hsum : ∀ W : ℕ, ∑ w ∈ Finset.range W, gridPrimitive g γ F ω (c w) (c (w + 1)) =
      gridPrimitive g γ F ω (c 0) (c W) := by
    intro W
    have hmono : Monotone c := monotone_nat_of_le_succ hcm
    induction W with
    | zero => simp [gridPrimitive]
    | succ W ih =>
      rw [Finset.sum_range_succ, ih]
      unfold gridPrimitive
      exact Finset.sum_Ico_consecutive _ (hmono (Nat.zero_le W)) (hcm W)
  have hwin : ∀ w < M, |f ⬝ᵥ ((gridPrimitive g γ F ω (c w) (c (w + 1))).map Complex.re
      *ᵥ f)| ≤ 8 * tol * q (gridTime g e) := by
    intro w hw
    have hqe : 0 ≤ 8 * tol * q (gridTime g e) :=
      mul_nonneg (mul_nonneg (by norm_num) htol) (hq0 _ (stb_time_nonneg g e))
    rcases (hcm w).eq_or_lt with h | h
    · have h0 : gridPrimitive g γ F ω (c w) (c (w + 1)) = 0 := by
        rw [← h]
        simp [gridPrimitive]
      have h1 : (0 : Matrix (Site l) (Site l) ℂ).map Complex.re = 0 := by
        ext a b
        simp
      rw [h0, h1, Matrix.zero_mulVec, dotProduct_zero, abs_zero]
      exact hqe
    have hcwe : c w < e := lt_of_lt_of_le h (hcle _)
    have hlo : s0 + w ≤ gridTime g (c w) := by
      rcases (hcspec w).2 with h1 | h1
      · omega
      · linarith
    set rw' := min (s0 + ((w + 1 : ℕ) : ℝ)) (gridTime g (k (r + 1))) with hrw
    have hwindow : ∀ i ∈ Finset.Ico (c w) (c (w + 1)),
        rw' - 1 ≤ gridTime g i ∧ gridTime g i ≤ rw' := by
      intro i hi
      obtain ⟨hi1, hi2⟩ := Finset.mem_Ico.1 hi
      have hkri : k r ≤ i := (hcspec w).1.trans hi1
      have hie : i < e := lt_of_lt_of_le hi2 (hcle _)
      have h1 : ¬ Pred (w + 1) i := Nat.find_min (hex (w + 1)) hi2
      have h2 : gridTime g i - s0 < ((w + 1 : ℕ) : ℝ) := by
        by_contra hcon
        exact h1 ⟨hkri, Or.inr (not_lt.1 hcon)⟩
      have h3 := stb_time_mono g (show i ≤ k (r + 1) by omega)
      have h4 := stb_time_mono g hi1
      have h5 : rw' ≤ s0 + ((w + 1 : ℕ) : ℝ) := min_le_left _ _
      refine ⟨?_, le_min (by linarith) h3⟩
      push_cast at h5
      linarith
    have htst := htest (w + 1) (by omega) (by omega) (c w) (c (w + 1)) (hcspec w).1 (hcm w)
      ((hcle _).trans hstop) hwindow
    have h1 := htst.1 f
    have h2 := htst.2 f
    rw [smul_mulVec, dotProduct_smul, smul_eq_mul] at h1
    rw [neg_mulVec, dotProduct_neg, smul_mulVec, dotProduct_smul, smul_eq_mul] at h2
    have h3 : |f ⬝ᵥ ((gridPrimitive g γ F ω (c w) (c (w + 1))).map Complex.re *ᵥ f)| ≤
        tol * q rw' := abs_le.2 ⟨h2, h1⟩
    have hwc := hwindow (c w) (Finset.mem_Ico.2 ⟨le_rfl, h⟩)
    have h4 : rw' ≤ gridTime g (c w) + 1 := by
      have h5 : rw' ≤ s0 + ((w + 1 : ℕ) : ℝ) := min_le_left _ _
      push_cast at h5
      linarith
    have h6 := scalarForm_window (l := l) h𝔪 hγ hγ1 hm (stb_time_nonneg g (c w)) h4 f
    rw [smul_mulVec, dotProduct_smul, smul_eq_mul] at h6
    have h8 : q (gridTime g (c w)) ≤ q (gridTime g e) :=
      tw_scalar_U_mono (l := l) (E := E) h𝔪 hγ hY (stb_time_mono g hcwe.le) f
    have h9 : q rw' ≤ 8 * q (gridTime g e) :=
      h6.trans (mul_le_mul_of_nonneg_left h8 (by norm_num))
    refine h3.trans ?_
    calc tol * q rw' ≤ tol * (8 * q (gridTime g e)) := mul_le_mul_of_nonneg_left h9 htol
      _ = 8 * tol * q (gridTime g e) := by ring
  have htot : gridPrimitive g γ F ω (k r) e =
      ∑ w ∈ Finset.range M, gridPrimitive g γ F ω (c w) (c (w + 1)) := by
    rw [hsum, hc0, hcM]
  have hre' : (gridPrimitive g γ F ω (k r) e).map Complex.re =
      ∑ w ∈ Finset.range M,
        (gridPrimitive g γ F ω (c w) (c (w + 1))).map Complex.re := by
    rw [htot]
    ext a b
    simp only [Matrix.map_apply, Matrix.sum_apply, Complex.re_sum]
  rw [hre', sum_mulVec, dotProduct_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum fun w hw => hwin w (Finset.mem_range.1 hw)).trans ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- The change of `𝒦 = 𝓛⁻¹` along a stage, up to the change of the reference (§17.3, (17.7)
[eq:W7]): with `β = 𝔟^{−dExp/100}`,
`|f·(Δ𝒦 − ΔU)f| ≤ (3δ + l^{−2})Δq + ((2C_F(C(1 + log l) + 2) + 16D)β·Δt + 8⌈2L₀⌉β + 2l^{−2})q_{t_e}`
with `q_t = f·U_t f`. -/
private theorem scalarForm_stage {C₁ A₁ : ℝ} (htele : Tw_ScalarTele C₁ A₁) (B₀ CI : ℝ)
  (hB₀ : 0 ≤ B₀) (hCI : 0 < CI) :
    ∃ CF Cord : ℝ, 0 < CF ∧ 0 < Cord ∧
    ∀ (l : ℕ) [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]
      {E 𝔪 γ 𝔟 ρ Δ cg Cg V CP C Cp L₀ : ℝ} {m : ℂ} (_ : Tw_ScalarEnv l E 𝔪 γ 𝔟 ρ Δ cg Cg B₀ V m)
      {g : GridNodes n} {ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ}
      {k : ℕ → ℕ} {ω : GridSpace (Site l) n Ωs} {N j r e : ℕ} {δ : ℝ}
      (_ : Tw_ScalarRun E 𝔪 γ 𝔟 ρ Δ V CP C Cp L₀ C₁ A₁ m g ℰ k ω N j)
      (_ : Tw_ScalarSeg E 𝔪 γ 𝔟 ρ Δ CP C Cp m g ℰ k ω j r e),
      (∀ (H0 : Matrix (Site l) (Site l) ℂ) (ν : (Site l → ℝ) × ℝ → Site l → ℂ)
        (U : Set ((Site l → ℝ) × ℝ)) (Z : Site l → ℝ) (s : ℝ), 0 ≤ s →
        let p : (Site l → ℝ) × ℝ := (Z, s + Real.log (1 / (𝔪 * γ)))
        BranchState' H0 E (1 / 𝔪) m.im (1 * (2 * B₀ + 64)) (4 / 3) 𝔪 ν U p →
        let d := Anderson2D.Stage.baseBranch H0 E (1 / 𝔪) m.im ν p
        let ε := d.J 0 / d.m
        (∀ x, 1 / 2 ≤ d.y x ∧ d.y x ≤ 2) →
        LoewnerLe (∑ j, (noiseM (1 / 𝔪) (baseLap H0 E (1 / 𝔪) m.im ν) p j).map Complex.re *
            stepTestBound_Uref E 𝔪 γ m s *
            (noiseM (1 / 𝔪) (baseLap H0 E (1 / 𝔪) m.im ν) p j).map Complex.re)
          ((CI * (ε ^ (2 / 3 : ℝ) + ε + 𝔪 ^ (-(1 / 2 : ℝ)))) • d.Lap)) →
      k r < e →
      RootState (stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r e) →
      (∀ i, k r ≤ i → i < e → ∀ x, |(stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r i).y x - 1| ≤ δ) →
      0 ≤ δ → δ ≤ 1 / 8 →
    ∀ f : Site l → ℝ,
      let q : ℝ → ℝ := fun t => f ⬝ᵥ (stepTestBound_Uref (l := l) E 𝔪 γ m t *ᵥ f)
      let β := 𝔟 ^ (-(dExp / 100))
      |f ⬝ᵥ (offConstInv (stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r e).Lap *ᵥ f) -
          f ⬝ᵥ (offConstInv (stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r (k r)).Lap *ᵥ f) -
          (q (gridTime g e) - q (gridTime g (k r)))| ≤
        (3 * δ + ((l : ℝ) ^ 2)⁻¹) * (q (gridTime g e) - q (gridTime g (k r))) +
          ((2 * CF * (Cord * (1 + Real.log l) + 2) + 16 * CI) * β *
              (gridTime g e - gridTime g (k r)) +
            (8 * (⌈2 * L₀⌉₊ : ℝ) * β + 2 * ((l : ℝ) ^ 2)⁻¹)) * q (gridTime g e) := by
  obtain ⟨CF, hCF, hnode⟩ := scalarForm_node_form B₀ CI hB₀ hCI
  obtain ⟨Cord, hCord, Hord⟩ := ord_basic
  refine ⟨CF, Cord, hCF, hCord, ?_⟩
  intro l _ n Ωs _ E 𝔪 γ 𝔟 ρ Δ cg Cg V CP C Cp L₀ m h g ℰ k ω N j r e δ R S HI hre hRSB hy hδ0 hδ
    f q β
  have h𝔪0 : 0 < 𝔪 := by linarith [h.h𝔪]
  have h𝔪1 : 1 ≤ 𝔪 := by linarith [h.h𝔪]
  have hY0 : 0 < m.im := h.hY0
  have hγ0 : 0 < γ := h.hγ
  have hγ1 : γ ≤ 1 := by nlinarith [h.hγ𝔪, h.h𝔪]
  have h𝔟0 : 0 < 𝔟 := by linarith [h.h𝔟]
  obtain ⟨h𝔟L, hTL, hL4, h𝔪β'⟩ := tw_scalar_sizes h
  have hβ0 : 0 ≤ β := Real.rpow_nonneg h𝔟0.le _
  have h𝔪β : 𝔪 ^ (-(1 / 2 : ℝ)) ≤ 2 * β := by linarith
  have h24 := (tw_scalar_beta h.h𝔟 h𝔟L).1
  have hdr := tw_scalar_draw R S
  have hmesh' := tw_scalar_step_le h R S
  have htele' := htele l h R S
  obtain ⟨htest, hinv⟩ := R.htests r S.hrj
  have hlen := (R.hlen r (lt_of_le_of_lt S.hrj R.hj)).2
  obtain ⟨-, -, her, hen, htime, hord, hstop⟩ := S
  have hs := R.hs
  have hk := R.hk
  set L : ℝ := (l : ℝ) ^ 2 with hL
  have hL0 : 0 < L := by linarith
  set s := k r with hs'
  set A := stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r s with hA
  set B := stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r e with hB
  set X : RespData l → Matrix (Site l) (Site l) ℂ :=
    fun d => (offConstInv d.Lap).map Complex.ofReal with hX
  set G : ℕ → Matrix (Site l) (Site l) ℂ := fun i =>
    genM (1 / 𝔪) (baseObsFn (stageBaseE m.im ℰ ω (r + 1)) E (1 / 𝔪) m.im ρ X
      ((stageRunE E 𝔪 γ 𝔟 ρ m g ℰ k ω r i).getD 0))
      (gridX g γ i ω, gridTime g i + Real.log (1 / (𝔪 * γ))) with hG
  set D : ℕ → Site l → Matrix (Site l) (Site l) ℂ := fun i y => of fun a b =>
    fderiv ℝ (fun Z => stageObsFnE E 𝔪 γ 𝔟 ρ m g ℰ k ω r (fun _ d => X d) i Z a b)
      (gridX g γ i ω) (Pi.single y 1) with hD
  have hN : ∀ i, s ≤ i → i < e →
      G i * constProj.map Complex.ofReal = 0 ∧ constProj.map Complex.ofReal * G i = 0 ∧
      (∀ y, D i y * constProj.map Complex.ofReal = 0 ∧
        constProj.map Complex.ofReal * D i y = 0) ∧
      ∀ f' : Site l → ℝ, |f' ⬝ᵥ ((G i).map Complex.re *ᵥ f') -
          ∑ a, (offConst *ᵥ f') a ^ 2 / (stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r i).mass a| ≤
        (2 * (CF * (supNorm (stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r i).v +
            Real.sqrt ((stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r i).J 0 /
              (stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r i).m) +
            (stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r i).J 0 /
              (stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r i).m)) +
          4 * (CI * (((stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r i).J 0 /
              (stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r i).m) ^ (2 / 3 : ℝ) +
            (stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r i).J 0 /
              (stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r i).m + 𝔪 ^ (-(1 / 2 : ℝ))))) *
          (f' ⬝ᵥ (stepTestBound_Uref (l := l) E 𝔪 γ m (gridTime g i) *ᵥ f')) := by
    intro i hi1 hi2
    exact hnode l h HI R.hCp hs hk hi1 (by omega) (htime i hi2.le) (hord i hi1 hi2)
  have hμ0 : 0 ≤ L⁻¹ := by positivity
  have hmesh : ∀ i, s ≤ i → i < e → gridTime g (i + 1) - gridTime g i ≤ L⁻¹ := hmesh'
  -- the telescoping and the second-order sum
  have hXmem : X ∈ baseObs (l := l) 0 := Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  have htel := htele' X hXmem
  have hchaos : ∀ a b, ‖scalarField_chaos E 𝔪 γ 𝔟 ρ m g ℰ k ω r e X a b‖ ≤ L ^ (-(4 : ℝ)) :=
      fun a b =>
    htest.2.2 kObs (by simp) s e le_rfl hre.le
      (by omega) a b
  set Dm : Matrix (Site l) (Site l) ℂ :=
    of fun a b => scalarField_drift E 𝔪 γ 𝔟 ρ m g ℰ k ω r e X a b with hDm
  set Pm : Matrix (Site l) (Site l) ℂ :=
    gridPrimitive g γ (stageObsFnE E 𝔪 γ 𝔟 ρ m g ℰ k ω r (fun _ d => X d)) ω s e with hPm
  have hDmsum : Dm = ∑ i ∈ Finset.Ico s e,
      ((gridTime g (i + 1) - gridTime g i : ℝ) : ℂ) • G i := by
    ext a b
    simp only [hDm, of_apply, scalarField_drift, Matrix.sum_apply,
      Matrix.smul_apply, smul_eq_mul, hG, hs']
  set Mm : Matrix (Site l) (Site l) ℝ := (X B - X A - Dm - Pm).map Complex.re with hMm
  set τ : ℝ := L ^ (-(4 : ℝ)) + L ^ (-(3 : ℝ)) * (60 * Real.log 𝔪) with hτ
  have hMent : ∀ a b, |Mm a b| ≤ τ := by
    intro a b
    rw [hMm, Matrix.map_apply]
    refine (Complex.abs_re_le_norm _).trans ?_
    have h1 := htel a b
    have h2 := hchaos a b
    have h3 : (X B - X A - Dm - Pm) a b = (X B a b - X A a b -
        scalarField_drift E 𝔪 γ 𝔟 ρ m g ℰ k ω r e X a b - Pm a b -
        scalarField_chaos E 𝔪 γ 𝔟 ρ m g ℰ k ω r e X a b) +
        scalarField_chaos E 𝔪 γ 𝔟 ρ m g ℰ k ω r e X a b := by
      simp only [Matrix.sub_apply, hDm, of_apply]
      ring
    rw [h3]
    refine (norm_add_le _ _).trans ?_
    have h4 : gridTime g e - gridTime g s ≤ 60 * Real.log 𝔪 := by
      linarith [htime e le_rfl, stb_time_nonneg g s]
    have h5 := mul_le_mul_of_nonneg_left h4 (Real.rpow_nonneg hL0.le (-(3 : ℝ)))
    have h6 := h1.trans h5
    rw [hτ]
    linarith
  have hτ0 : 0 ≤ τ := by
    have : 0 ≤ Real.log 𝔪 := Real.log_nonneg h𝔪1
    have h1 := Real.rpow_nonneg hL0.le (-(4 : ℝ))
    have h2 := Real.rpow_nonneg hL0.le (-(3 : ℝ))
    positivity
  have hLτ : L * τ ≤ L⁻¹ ^ 3 + L⁻¹ := by
    have h3 : L ^ (-(3 : ℝ)) = L⁻¹ ^ 3 := by
      rw [Real.rpow_neg hL0.le, inv_pow]
      norm_num
    have h4 : L ^ (-(4 : ℝ)) = L⁻¹ ^ 4 := by
      rw [Real.rpow_neg hL0.le, inv_pow]
      norm_num
    have h5 : L * L⁻¹ = 1 := mul_inv_cancel₀ hL0.ne'
    have h6 : L * L⁻¹ ^ 4 = L⁻¹ ^ 3 := by
      rw [pow_succ' L⁻¹ 3, ← mul_assoc, h5, one_mul]
    have h7 : L * L⁻¹ ^ 3 * (60 * Real.log 𝔪) ≤ L⁻¹ := by
      have h8 : L * L⁻¹ ^ 3 = L⁻¹ ^ 2 := by
        rw [pow_succ' L⁻¹ 2, ← mul_assoc, h5, one_mul]
      rw [h8]
      have h9 := mul_le_mul_of_nonneg_left hTL (sq_nonneg L⁻¹)
      have h10 : L⁻¹ ^ 2 * L = L⁻¹ := by
        rw [sq, mul_assoc, inv_mul_cancel₀ hL0.ne', mul_one]
      linarith
    rw [hτ, h3, h4, mul_add, h6, ← mul_assoc]
    linarith
  have hinvL : L⁻¹ ≤ 1 / 4 := by
    rw [inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) hL4
  have hinv0 : 0 ≤ L⁻¹ := (inv_pos.2 hL0).le
  have hinv3 : L⁻¹ ^ 3 ≤ L⁻¹ := by
    have h1 : L⁻¹ ≤ 1 := hinvL.trans (by norm_num)
    calc L⁻¹ ^ 3 ≤ L⁻¹ ^ 1 := pow_le_pow_of_le_one hinv0 h1 (by norm_num)
      _ = L⁻¹ := pow_one _
  -- the drift and the primitive kill constants
  have hDm1 : Dm * constProj.map Complex.ofReal = 0 := by
    rw [hDmsum, Matrix.sum_mul]
    refine Finset.sum_eq_zero fun i hi => ?_
    obtain ⟨hi1, hi2⟩ := Finset.mem_Ico.1 hi
    rw [Matrix.smul_mul, (hN i hi1 hi2).1, smul_zero]
  have hDm2 : constProj.map Complex.ofReal * Dm = 0 := by
    rw [hDmsum, Matrix.mul_sum]
    refine Finset.sum_eq_zero fun i hi => ?_
    obtain ⟨hi1, hi2⟩ := Finset.mem_Ico.1 hi
    rw [Matrix.mul_smul, (hN i hi1 hi2).2.1, smul_zero]
  have hPmsum : Pm = ∑ i ∈ Finset.Ico s e,
      ((Real.sqrt (g.stepVarN γ i) : ℝ) : ℂ) •
        ∑ y, ((drawAt ω i y : ℝ) : ℂ) • D i y := rfl
  have hPm1 : Pm * constProj.map Complex.ofReal = 0 := by
    rw [hPmsum, Matrix.sum_mul]
    refine Finset.sum_eq_zero fun i hi => ?_
    obtain ⟨hi1, hi2⟩ := Finset.mem_Ico.1 hi
    rw [Matrix.smul_mul, Matrix.sum_mul, Finset.sum_eq_zero, smul_zero]
    intro y _
    rw [Matrix.smul_mul, ((hN i hi1 hi2).2.2.1 y).1, smul_zero]
  have hPm2 : constProj.map Complex.ofReal * Pm = 0 := by
    rw [hPmsum, Matrix.mul_sum]
    refine Finset.sum_eq_zero fun i hi => ?_
    obtain ⟨hi1, hi2⟩ := Finset.mem_Ico.1 hi
    rw [Matrix.mul_smul, Matrix.mul_sum, Finset.sum_eq_zero, smul_zero]
    intro y _
    rw [Matrix.mul_smul, ((hN i hi1 hi2).2.2.1 y).2, smul_zero]
  have h0re : (0 : Matrix (Site l) (Site l) ℂ).map Complex.re = 0 := by
    ext a b
    simp
  have hre1 : ∀ P : Matrix (Site l) (Site l) ℂ, P * constProj.map Complex.ofReal = 0 →
      P.map Complex.re * constProj = 0 := fun P hP => by
    rw [← (stb_re_mul constProj P).1, hP, h0re]
  have hre2 : ∀ P : Matrix (Site l) (Site l) ℂ, constProj.map Complex.ofReal * P = 0 →
      constProj * P.map Complex.re = 0 := fun P hP => by
    rw [← (stb_re_mul constProj P).2, hP, h0re]
  have hMsplit : Mm = offConstInv B.Lap - offConstInv A.Lap - Dm.map Complex.re -
      Pm.map Complex.re := by
    ext a b
    simp [hMm, hX, Matrix.sub_apply, Matrix.map_apply]
  -- the first node and the endpoint
  have hAn := tw_scalar_bundle h R.hCp g ℰ k ω hs hk r s le_rfl (by omega) (htime s (by omega))
    (hord s le_rfl hre)
  obtain ⟨-, -, -, -, hRSA, -, -, -, -, hunitA, -⟩ := hAn
  obtain ⟨hAT, hAP⟩ := scalarForm_lap A hRSA
  obtain ⟨hKAP, -, -, hKAT⟩ := stb_K hAT hAP hunitA
  have hPKA := stb_PX hKAT hKAP
  obtain ⟨hBT, hBP⟩ := scalarForm_lap B hRSB
  have hcard : (Fintype.card (Site l) : ℝ) = L := stb_card
  have hunitB : IsUnit (B.Lap + constProj).det := by
    rw [isUnit_iff_ne_zero]
    intro h0
    have hK : offConstInv B.Lap = -constProj := by
      rw [offConstInv, Matrix.nonsing_inv_apply_not_isUnit _ (by rw [h0]; exact not_isUnit_zero),
        zero_sub]
    set one : Site l → ℝ := fun _ => 1 with hone
    have h2 : constProj *ᵥ one = one := by
      funext a
      have hc : (Fintype.card (Site l) : ℝ) ≠ 0 := by rw [hcard]; exact hL0.ne'
      simp only [hone, constProj, mulVec, dotProduct, of_apply, mul_one, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul]
      exact mul_inv_cancel₀ hc
    have h3 : ∀ Z : Matrix (Site l) (Site l) ℝ, Z * constProj = 0 → Z *ᵥ one = 0 := by
      intro Z hZ
      rw [← h2, mulVec_mulVec, hZ, Matrix.zero_mulVec]
    have h4 : Mm *ᵥ one = -one := by
      rw [hMsplit, sub_mulVec, sub_mulVec, sub_mulVec, h3 _ hKAP, h3 _ (hre1 _ hDm1),
        h3 _ (hre1 _ hPm1), hK, neg_mulVec, h2]
      simp
    have h5 : one ⬝ᵥ one = L := by
      rw [← hcard]
      simp [hone, dotProduct]
    have h6 : |one ⬝ᵥ (Mm *ᵥ one)| ≤ L * (L * τ) := by
      simp only [dotProduct, mulVec, hone, one_mul, mul_one]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_sum fun a _ => (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun b _ => hMent a b)).trans (le_of_eq ?_)
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
    rw [h4, dotProduct_neg, h5, abs_neg, abs_of_pos hL0] at h6
    have h7 : L * τ < 1 := lt_of_le_of_lt hLτ (by linarith)
    have h8 := mul_lt_mul_of_pos_left h7 hL0
    linarith
  obtain ⟨hKBP, -, -, hKBT⟩ := stb_K hBT hBP hunitB
  have hPKB := stb_PX hKBT hKBP
  -- the remainder part
  have hMR : Mm * constProj = 0 := by
    rw [hMsplit, Matrix.sub_mul, Matrix.sub_mul, Matrix.sub_mul, hKBP, hKAP, hre1 _ hDm1,
      hre1 _ hPm1]
    simp
  have hML : constProj * Mm = 0 := by
    rw [hMsplit, Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_sub, hPKB, hPKA, hre2 _ hDm2,
      hre2 _ hPm2]
    simp
  have hqmono : ∀ a b : ℝ, a ≤ b → q a ≤ q b := fun a b hab =>
    tw_scalar_U_mono (l := l) (E := E) h𝔪0 hγ0 hY0 hab f
  have hq0 : 0 ≤ q 0 := le_trans (stb_off_form f).1 (h.hU1 f)
  have hqe : ∀ i, 0 ≤ q (gridTime g i) := fun i =>
    hq0.trans (hqmono _ _ (stb_time_nonneg g i))
  have hMf : |f ⬝ᵥ (Mm *ᵥ f)| ≤ 2 * L⁻¹ * q (gridTime g e) := by
    refine (scalarForm_entry_form hτ0 hMR hML hMent f).trans ?_
    rw [hcard]
    have h1 : f ⬝ᵥ (offConst *ᵥ f) ≤ q (gridTime g e) :=
      (h.hU1 f).trans (hqmono _ _ (stb_time_nonneg g e))
    have h2 : L * τ ≤ 2 * L⁻¹ := by linarith
    exact mul_le_mul h2 h1 (stb_off_form f).1 (by positivity)
  -- the primitive part
  have hPf : |f ⬝ᵥ (Pm.map Complex.re *ᵥ f)| ≤
      8 * (⌈2 * L₀⌉₊ : ℝ) * β * q (gridTime g e) := by
    have h1 := scalarForm_windows (l := l) (E := E) (𝔪 := 𝔪) (γ := γ) (𝔟 := 𝔟) (ρ := ρ)
      (L₀ := L₀) (tol := β) h𝔪0 hγ0 hγ1 h.hm hY0 g ℰ k ω
      (passDiagTests_stop E 𝔪 γ 𝔟 ρ CP C Δ Cp m g ℰ k) r e hre.le her hen hlen hβ0 (by omega)
      hinv f
    have e1 : (⌈2 * L₀⌉₊ : ℝ) * (8 * β * q (gridTime g e)) =
        8 * (⌈2 * L₀⌉₊ : ℝ) * β * q (gridTime g e) := by ring
    exact h1.trans e1.le
  -- the drift part
  set aK : ℝ := (2 * CF * (Cord * (1 + Real.log l) + 2) + 16 * CI) * β with haK
  set c₀ : ℝ := symScale 𝔪 γ m with hc₀
  have hc₀0 : 0 < c₀ := by
    rw [hc₀]
    unfold symScale
    positivity
  set g' := offConst *ᵥ f with hg'
  set W : ℕ → ℝ := fun i =>
    ∑ a, g' a ^ 2 / (stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r i).mass a with hW
  have hlogl : 0 ≤ Real.log l := Real.log_natCast_nonneg l
  have haK0 : 0 ≤ aK := by
    have h1 : 0 ≤ Cord * (1 + Real.log l) + 2 := by
      have := mul_nonneg hCord.le (show (0 : ℝ) ≤ 1 + Real.log l by linarith)
      linarith
    exact mul_nonneg (add_nonneg (mul_nonneg (mul_nonneg (by norm_num) hCF.le) h1)
      (mul_nonneg (by norm_num) hCI.le)) hβ0
  have hnodeK : ∀ i, s ≤ i → i < e →
      |f ⬝ᵥ ((G i).map Complex.re *ᵥ f) - W i| ≤ aK * q (gridTime g e) := by
    intro i hi1 hi2
    have hb := tw_scalar_bundle h R.hCp g ℰ k ω hs hk r i hi1 (by omega) (htime i hi2.le)
        (hord i hi1 hi2)
    obtain ⟨-, -, -, -, hRSd, hQ, hyy, hε, hε0, -⟩ := hb
    set d := stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r i with hd
    set ε := d.J 0 / d.m with hεdef
    have hv := (Hord l d hRSd hQ (1 / 2) le_rfl (fun x => by
      constructor <;> linarith [(hyy x).1, (hyy x).2])).1
    have h1 : 𝔟 ^ (-(dExp / 12)) ≤ 𝔟 ^ (-(dExp / 24)) :=
      Real.rpow_le_rpow_of_exponent_le h.h𝔟.le (by norm_num [dExp])
    have hεβ : ε ≤ β := hε.trans (h1.trans h24)
    have hsq : Real.sqrt ε ≤ β := by
      refine le_trans ((Real.sqrt_le_sqrt hε).trans_eq ?_) h24
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul h𝔟0.le]
      ring_nf
    have h23 : ε ^ (2 / 3 : ℝ) ≤ β := by
      refine le_trans (Real.rpow_le_rpow hε0 hε (by norm_num)) ?_
      rw [← Real.rpow_mul h𝔟0.le]
      exact (Real.rpow_le_rpow_of_exponent_le h.h𝔟.le (by norm_num [dExp])).trans h24
    have hsup : supNorm d.v ≤ Cord * (1 + Real.log l) * β := by
      refine ciSup_le fun x => (hv x).trans ?_
      exact mul_le_mul_of_nonneg_left hsq (mul_nonneg hCord.le (by linarith))
    have h2 := (hN i hi1 hi2).2.2.2 f
    refine h2.trans (mul_le_mul ?_ (hqmono _ _ (stb_time_mono g hi2.le)) (hqe i) haK0)
    have h3 := mul_le_mul_of_nonneg_left
      (add_le_add (add_le_add hsup hsq) hεβ) hCF.le
    have h4 := mul_le_mul_of_nonneg_left (add_le_add (add_le_add h23 hεβ) h𝔪β) hCI.le
    rw [haK]
    linarith
  have hWi : ∀ i, s ≤ i → i < e →
      |(gridTime g (i + 1) - gridTime g i) * W i -
          (q (gridTime g (i + 1)) - q (gridTime g i))| ≤
        (3 * δ + L⁻¹) * (q (gridTime g (i + 1)) - q (gridTime g i)) := by
    intro i hi1 hi2
    set τ' := gridTime g (i + 1) - gridTime g i with hτ'
    have hτ0' : 0 ≤ τ' := sub_nonneg.2 (stb_time_mono g (Nat.le_succ i))
    set d := stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r i with hd
    set t := gridTime g i with ht
    have hmass : ∀ a, d.mass a = c₀ * Real.exp (-t) * d.y a ^ 2 := by
      intro a
      have e1 : d.β = m.im ^ 2 * (γ * Real.exp (-t)) := by
        simp only [hd, ht, stageRunDataE, baseData, remVar]
      have e2 : d.m = 𝔪 / m.im := by simp only [hd, stageRunDataE, baseData]
      rw [RespData.mass, RespData.h, e1, e2, hc₀, symScale]
      field_simp
    have hq' : q (gridTime g (i + 1)) - q t =
        c₀⁻¹ * (Real.exp (t + τ') - Real.exp t) * ∑ a, g' a ^ 2 := by
      have h1 := tw_scalar_U_sub (l := l) (E := E) h𝔪0 hγ0 hY0 t (gridTime g (i + 1)) f
      have h2 : f ⬝ᵥ (offConst *ᵥ f) = ∑ a, g' a ^ 2 := by
        obtain ⟨-, -, -, -, hOO, hOT⟩ := stb_proj (l := l)
        rw [tw_scalar_proj_form hOT hOO, ← hg']
        exact Finset.sum_congr rfl fun a _ => (sq _).symm
      have e3 : t + τ' = gridTime g (i + 1) := by rw [hτ']; ring
      rw [e3, ← h2]
      exact h1
    have hW' : τ' * W i - (q (gridTime g (i + 1)) - q t) =
        ∑ a, c₀⁻¹ * g' a ^ 2 *
          (τ' * Real.exp t * (d.y a ^ 2)⁻¹ - (Real.exp (t + τ') - Real.exp t)) := by
      rw [hq', hW, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      change τ' * (g' a ^ 2 / d.mass a) - _ = _
      rw [hmass, Real.exp_neg, div_eq_mul_inv, mul_inv, mul_inv, inv_inv]
      ring
    rw [hW', hq', show c₀⁻¹ * (Real.exp (t + τ') - Real.exp t) * ∑ a, g' a ^ 2 =
      ∑ a, c₀⁻¹ * g' a ^ 2 * (Real.exp (t + τ') - Real.exp t) by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by ring, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
    have h0 : 0 ≤ c₀⁻¹ * g' a ^ 2 := mul_nonneg (inv_pos.2 hc₀0).le (sq_nonneg _)
    rw [abs_mul, abs_of_nonneg h0]
    refine (mul_le_mul_of_nonneg_left
      (scalarForm_time hδ0 hδ (hy i hi1 hi2 a) hτ0' (hmesh i hi1 hi2)) h0).trans_eq ?_
    ring
  have hDf : |f ⬝ᵥ (Dm.map Complex.re *ᵥ f) - (q (gridTime g e) - q (gridTime g s))| ≤
      (3 * δ + L⁻¹) * (q (gridTime g e) - q (gridTime g s)) +
        aK * (gridTime g e - gridTime g s) * q (gridTime g e) := by
    have h1 : f ⬝ᵥ (Dm.map Complex.re *ᵥ f) = ∑ i ∈ Finset.Ico s e,
        (gridTime g (i + 1) - gridTime g i) * (f ⬝ᵥ ((G i).map Complex.re *ᵥ f)) := by
      have h2 : Dm.map Complex.re = ∑ i ∈ Finset.Ico s e,
          (gridTime g (i + 1) - gridTime g i) • (G i).map Complex.re := by
        rw [hDmsum]
        ext a b
        simp only [Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply, Complex.re_sum,
          smul_eq_mul, Complex.re_ofReal_mul]
      rw [h2, sum_mulVec, dotProduct_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [smul_mulVec, dotProduct_smul, smul_eq_mul]
    have h3 : q (gridTime g e) - q (gridTime g s) =
        ∑ i ∈ Finset.Ico s e, (q (gridTime g (i + 1)) - q (gridTime g i)) :=
      (stb_tele (fun i => q (gridTime g i)) hre.le).symm
    have h4 : gridTime g e - gridTime g s =
        ∑ i ∈ Finset.Ico s e, (gridTime g (i + 1) - gridTime g i) :=
      (stb_tele (fun i => gridTime g i) hre.le).symm
    rw [h1, h3, h4, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
    obtain ⟨hi1, hi2⟩ := Finset.mem_Ico.1 hi
    have hτ0' : 0 ≤ gridTime g (i + 1) - gridTime g i :=
      sub_nonneg.2 (stb_time_mono g (Nat.le_succ i))
    have h5 := hWi i hi1 hi2
    have h6 := mul_le_mul_of_nonneg_left (hnodeK i hi1 hi2) hτ0'
    have h7 : |(gridTime g (i + 1) - gridTime g i) * (f ⬝ᵥ ((G i).map Complex.re *ᵥ f)) -
        (gridTime g (i + 1) - gridTime g i) * W i| ≤
        (gridTime g (i + 1) - gridTime g i) * (aK * q (gridTime g e)) := by
      rw [← mul_sub, abs_mul, abs_of_nonneg hτ0']
      exact h6
    refine (abs_sub_le _ ((gridTime g (i + 1) - gridTime g i) * W i) _).trans ?_
    have e1 : aK * (gridTime g (i + 1) - gridTime g i) * q (gridTime g e) =
        (gridTime g (i + 1) - gridTime g i) * (aK * q (gridTime g e)) := by ring
    linarith
  -- assembly
  have hsplit : f ⬝ᵥ (offConstInv B.Lap *ᵥ f) - f ⬝ᵥ (offConstInv A.Lap *ᵥ f) =
      f ⬝ᵥ (Mm *ᵥ f) + f ⬝ᵥ (Dm.map Complex.re *ᵥ f) + f ⬝ᵥ (Pm.map Complex.re *ᵥ f) := by
    have h1 : offConstInv B.Lap - offConstInv A.Lap =
        Mm + Dm.map Complex.re + Pm.map Complex.re := by
      rw [hMsplit]
      abel
    rw [← dotProduct_sub, ← sub_mulVec, h1, add_mulVec, add_mulVec, dotProduct_add,
      dotProduct_add]
  rw [hsplit]
  have h1 := abs_le.1 hMf
  have h2 := abs_le.1 hDf
  have h3 := abs_le.1 hPf
  have e1 : (aK * (gridTime g e - gridTime g s) +
        (8 * (⌈2 * L₀⌉₊ : ℝ) * β + 2 * L⁻¹)) * q (gridTime g e) =
      aK * (gridTime g e - gridTime g s) * q (gridTime g e) +
        8 * (⌈2 * L₀⌉₊ : ℝ) * β * q (gridTime g e) + 2 * L⁻¹ * q (gridTime g e) := by ring
  rw [e1, abs_le]
  constructor
  · linarith [h1.1, h2.1, h3.1]
  · linarith [h1.2, h2.2, h3.2]

/-- Induction over the stages of the prefix for one form (§17.3): the start bound, then a jump of
relative size `2ξ` and a stage step for every stage. -/
private theorem scalarForm_induct (s : ℕ) (A B P τ σ : ℕ → ℝ) (q : ℝ → ℝ) {δ₀ ξ α a b : ℝ}
    (hqm : ∀ x y : ℝ, x ≤ y → q x ≤ q y) (hq0 : ∀ r, 0 ≤ q (τ r))
    (hτσ : ∀ r ≤ s, τ r ≤ σ r) (hτ0 : ∀ r ≤ s, τ 0 ≤ τ r)
    (hξ : 0 ≤ ξ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hα : 2 * δ₀ ≤ α) (_hα0 : 0 ≤ α)
    (hP0 : |P 0 - q (τ 0)| ≤ 2 * δ₀ * q (τ 0))
    (hP : ∀ r < s, P (r + 1) = B r ∧ σ r = τ (r + 1))
    (hj : ∀ r ≤ s, |A r - P r| ≤ 2 * ξ * P r)
    (hst : ∀ r ≤ s, |B r - A r - (q (σ r) - q (τ r))| ≤
      α * (q (σ r) - q (τ r)) + (a * (σ r - τ r) + b) * q (σ r))
    (htot : ∀ r ≤ s, α + a * (σ r - τ 0) + (b + 4 * ξ) * (r + 1) ≤ 1) :
    ∀ r ≤ s, |B r - q (σ r)| ≤ (α + a * (σ r - τ 0) + (b + 4 * ξ) * (r + 1)) * q (σ r) := by
  -- one stage from a bound at its first incoming state
  have key : ∀ r ≤ s, ∀ η : ℝ, α ≤ η + 4 * ξ → η ≤ 1 → |P r - q (τ r)| ≤ η * q (τ r) →
      |B r - q (σ r)| ≤ (η + 4 * ξ + a * (σ r - τ r) + b) * q (σ r) := by
    intro r hr η hαη hη1 hPr
    have h0 := hq0 r
    have h1 := abs_le.1 hPr
    have h2 : P r ≤ 2 * q (τ r) := by
      have := mul_le_mul_of_nonneg_right hη1 h0
      linarith [h1.2]
    have h3 := (hj r hr).trans (mul_le_mul_of_nonneg_left h2 (show 0 ≤ 2 * ξ by linarith))
    have h4 : |A r - q (τ r)| ≤ (η + 4 * ξ) * q (τ r) := by
      refine (abs_sub_le _ (P r) _).trans ?_
      have e : (η + 4 * ξ) * q (τ r) = 2 * ξ * (2 * q (τ r)) + η * q (τ r) := by ring
      rw [e]
      exact add_le_add h3 hPr
    have h5 := hqm _ _ (hτσ r hr)
    have h6 := hst r hr
    have h7 : (η + 4 * ξ) * q (τ r) + α * (q (σ r) - q (τ r)) ≤ (η + 4 * ξ) * q (σ r) := by
      have := mul_le_mul_of_nonneg_left h5 (show 0 ≤ η + 4 * ξ - α by linarith)
      nlinarith
    have e : B r - q (σ r) = (A r - q (τ r)) + (B r - A r - (q (σ r) - q (τ r))) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    have e' : (η + 4 * ξ + a * (σ r - τ r) + b) * q (σ r) =
        (η + 4 * ξ) * q (σ r) + (a * (σ r - τ r) + b) * q (σ r) := by ring
    rw [e']
    linarith
  intro r
  induction r with
  | zero =>
    intro hr
    have hP' : |P 0 - q (τ 0)| ≤ α * q (τ 0) :=
      hP0.trans (mul_le_mul_of_nonneg_right hα (hq0 0))
    have hα1 : α ≤ 1 := by
      have h1 := htot 0 hr
      have h2 := hτσ 0 hr
      have h3 := mul_nonneg ha (sub_nonneg.2 h2)
      have h4 : 0 ≤ (b + 4 * ξ) * ((0 : ℕ) + 1) := by push_cast; linarith
      linarith
    refine (key 0 hr α (by linarith) hα1 hP').trans (le_of_eq ?_)
    push_cast
    ring
  | succ r ih =>
    intro hr
    have h0 := ih (by omega)
    obtain ⟨e1, e2⟩ := hP r (by omega)
    set η : ℝ := α + a * (σ r - τ 0) + (b + 4 * ξ) * (r + 1) with hη
    have hη1 : η ≤ 1 := htot r (by omega)
    have h1 : 0 ≤ a * (σ r - τ 0) := by
      refine mul_nonneg ha (sub_nonneg.2 ?_)
      exact (hτ0 r (by omega)).trans (hτσ r (by omega))
    have h2 : 0 ≤ (b + 4 * ξ) * ((r : ℝ) + 1) :=
      mul_nonneg (by linarith) (by positivity)
    have h3 : |P (r + 1) - q (τ (r + 1))| ≤ η * q (τ (r + 1)) := by
      rw [e1, ← e2]
      exact h0
    refine (key (r + 1) hr η (by linarith) hη1 h3).trans (le_of_eq ?_)
    rw [hη, e2]
    push_cast
    ring

/-- The form lines along the path (§17.3): at the state of stage `s` at the node `i'`,
`(1 − Δ)offConstInv U_t ≼ 𝓛 ≼ (1 + Δ)offConstInv U_t`, from the start with the relative error
`ε = 𝔟^{−dExp/200}`, the field line with `2ε`, the bracket of the noise
of `𝓛` with the constant `C_I`, and the errors of the stages and joins. -/
theorem tw_scalar_form_path {C₁ A₁ : ℝ} (htele : Tw_ScalarTele C₁ A₁) (B₀ CI : ℝ) (hB₀ : 0 ≤ B₀)
    (hCI : 0 < CI) :
    ∃ CF Cord : ℝ, 0 < CF ∧ 0 < Cord ∧
    ∀ (l : ℕ) [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]
      {E 𝔪 γ 𝔟 ρ Δ cg Cg V CP C Cp L₀ : ℝ} {m : ℂ} (_ : Tw_ScalarEnv l E 𝔪 γ 𝔟 ρ Δ cg Cg B₀ V m)
      {g : GridNodes n} {ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ}
      {k : ℕ → ℕ} {ω : GridSpace (Site l) n Ωs} {N j : ℕ}
      (_ : Tw_ScalarRun E 𝔪 γ 𝔟 ρ Δ V CP C Cp L₀ C₁ A₁ m g ℰ k ω N j),
      (∀ (H0 : Matrix (Site l) (Site l) ℂ) (ν : (Site l → ℝ) × ℝ → Site l → ℂ)
        (U : Set ((Site l → ℝ) × ℝ)) (Z : Site l → ℝ) (s : ℝ), 0 ≤ s →
        let p : (Site l → ℝ) × ℝ := (Z, s + Real.log (1 / (𝔪 * γ)))
        BranchState' H0 E (1 / 𝔪) m.im (1 * (2 * B₀ + 64)) (4 / 3) 𝔪 ν U p →
        let d := Anderson2D.Stage.baseBranch H0 E (1 / 𝔪) m.im ν p
        let ε := d.J 0 / d.m
        (∀ x, 1 / 2 ≤ d.y x ∧ d.y x ≤ 2) →
        LoewnerLe (∑ j, (noiseM (1 / 𝔪) (baseLap H0 E (1 / 𝔪) m.im ν) p j).map Complex.re *
            stepTestBound_Uref E 𝔪 γ m s *
            (noiseM (1 / 𝔪) (baseLap H0 E (1 / 𝔪) m.im ν) p j).map Complex.re)
          ((CI * (ε ^ (2 / 3 : ℝ) + ε + 𝔪 ^ (-(1 / 2 : ℝ)))) • d.Lap)) →
      let L : ℝ := (l : ℝ) ^ 2
      let β := 𝔟 ^ (-(dExp / 100))
      let ε := 𝔟 ^ (-(dExp / 200))
      let T := 60 * Real.log 𝔪
      (∀ s i', Tw_ScalarAt E 𝔪 γ 𝔟 ρ Δ CP C Cp m g ℰ k ω j s i' → ∀ x,
        ‖(stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω s i').ν x - m / (m.im : ℂ)‖ ≤ ε + ε) →
      LoewnerLe ((1 - ε) • offConstInv (stepTestBound_Uref (l := l) E 𝔪 γ m (gridTime g (k 0))))
        (stagePreE E 𝔪 γ 𝔟 ρ m g ℰ k ω 0).Lap →
      LoewnerLe (stagePreE E 𝔪 γ 𝔟 ρ m g ℰ k ω 0).Lap
        ((1 + ε) • offConstInv (stepTestBound_Uref (l := l) E 𝔪 γ m (gridTime g (k 0)))) →
      L⁻¹ + (2 * CF * (Cord * (1 + Real.log l) + 2) + 16 * CI) * β * T +
        (8 * (⌈2 * L₀⌉₊ : ℝ) * β + 2 * L⁻¹ + 4 * 𝔟 ^ (-bjExp)) * (T + 1) ≤ ε →
      14 * ε ≤ Δ →
    ∀ s i', Tw_ScalarAt E 𝔪 γ 𝔟 ρ Δ CP C Cp m g ℰ k ω j s i' →
      LoewnerLe ((1 - Δ) • offConstInv (stepTestBound_Uref (l := l) E 𝔪 γ m (gridTime g i')))
          (stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω s i').Lap ∧
        LoewnerLe (stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω s i').Lap
          ((1 + Δ) • offConstInv (stepTestBound_Uref (l := l) E 𝔪 γ m (gridTime g i'))) := by
  obtain ⟨CF, Cord, hCF, hCord, hstage⟩ := scalarForm_stage htele B₀ CI hB₀ hCI
  refine ⟨CF, Cord, hCF, hCord, ?_⟩
  intro l _ n Ωs _ E 𝔪 γ 𝔟 ρ Δ cg Cg V CP C Cp L₀ m h g ℰ k ω N j R HI L β δ₀ T hF hlo0 hhi0 hN hεΔ
    s i' P
  have h𝔪0 : 0 < 𝔪 := by linarith [h.h𝔪]
  have hY0 : 0 < m.im := h.hY0
  have hγ0 : 0 < γ := h.hγ
  have hγ1 : γ ≤ 1 := by nlinarith [h.hγ𝔪, h.h𝔪]
  have h𝔟1 : 1 < 𝔟 := h.h𝔟
  have h𝔟0 : 0 < 𝔟 := by linarith
  have hcg := h.hcg
  have hΔ0 := h.hΔ0
  have hΔhalf : Δ ≤ 1 / 2 := by linarith [h.hΔ]
  obtain ⟨-, hTL, hL4, -⟩ := tw_scalar_sizes h
  have hL1 : 1 ≤ L := by linarith
  have hL0 : 0 < L := by linarith
  have hβ0 : 0 ≤ β := Real.rpow_nonneg h𝔟0.le _
  set ξ : ℝ := 𝔟 ^ (-bjExp) with hξ
  have hξ0 : 0 ≤ ξ := Real.rpow_nonneg h𝔟0.le _
  have hinv0 : 0 ≤ L⁻¹ := (inv_pos.2 hL0).le
  have hδ₀0 : 0 ≤ δ₀ := Real.rpow_nonneg h𝔟0.le _
  have hδ₀56 : δ₀ ≤ 1 / 56 := by linarith [h.hΔ]
  have hT0 : 0 ≤ T := by
    have := Real.log_nonneg (show 1 ≤ 𝔪 by linarith [h.h𝔪])
    positivity
  set aK : ℝ := (2 * CF * (Cord * (1 + Real.log l) + 2) + 16 * CI) * β with haK
  set bK : ℝ := 8 * (⌈2 * L₀⌉₊ : ℝ) * β + 2 * L⁻¹ with hbK
  set α : ℝ := 3 * (δ₀ + δ₀) + L⁻¹ with hα
  have hlogl : 0 ≤ Real.log l := Real.log_natCast_nonneg l
  have haK0 : 0 ≤ aK := by positivity
  have hbK0 : 0 ≤ bK := by positivity
  have hα0 : 0 ≤ α := by positivity
  have hξ12 : ξ ≤ 1 / 2 := by
    have h1 := mul_nonneg haK0 hT0
    have h2 : 4 * ξ * 1 ≤ (bK + 4 * ξ) * (T + 1) :=
      mul_le_mul (by linarith) (by linarith) zero_le_one (by linarith)
    linarith
  set η : ℝ := 7 * δ₀ with hη
  have hηsum' : α + aK * T + (bK + 4 * ξ) * (T + 1) ≤ η := by linarith
  have hη0 : 0 ≤ η := by positivity
  have hηΔ : η * (1 + Δ) ≤ Δ := by nlinarith [h.hΔ]
  obtain ⟨hi'n, htime, hpath⟩ := tw_scalar_path h R P
  have hNT := tw_scalar_stages g k R.hL₀ R.hlen N le_rfl
  rw [R.hsw] at hNT
  have hNT' : (N : ℝ) ≤ T := by linarith [stb_time_nonneg g (k 0)]
  have hs := R.hs
  have hk := R.hk
  have hj := R.hj
  have hJA := R.hact
  have hcut : ∀ r ≤ s, ∀ i, k r ≤ i → i < min (k (r + 1)) i' →
      Tw_ScalarAt E 𝔪 γ 𝔟 ρ Δ CP C Cp m g ℰ k ω j r i := fun r hr i h1 h2 =>
    ⟨hr.trans P.hsj, h1, (h2.le.trans (min_le_left _ _)), fun hc => by
      have h3 := P.hsj
      have h4 := P.hlast (by omega)
      have h5 : r = s := by omega
      have h6 := min_le_right (k (r + 1)) i'
      rw [← h5] at h4
      omega,
      fun i₂ h3 h4 => P.hOrd i₂ h3 (h4.trans (h2.trans_le (min_le_right _ _))),
      fun r' hr' => P.hOrdP r' (hr'.trans hr)⟩
  obtain ⟨hsj, hlo, hhi, hlast, -, hOrdP⟩ := P
  have hker : ∀ r ≤ s, k r ≤ min (k (r + 1)) i' := fun r hr =>
    le_min (hk.monotone (Nat.le_succ r)) ((hk.monotone hr).trans hlo)
  have hsucc : ∀ r ≤ s, ∀ i, k r ≤ i → i ≤ min (k (r + 1)) i' →
      RootState (stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r i) := fun r hr i h1 h2 =>
    rowNode_rootState E 𝔪 γ 𝔟 ρ m g ℰ k ω hs hk hγ0 h𝔪0 hY0 h𝔟1 r i h1
      (h2.trans (min_le_left _ _)) ((hpath r hr).1 i h1 h2)
  have hrootP : ∀ r ≤ s, (stagePreRootE E 𝔪 γ 𝔟 ρ m g ℰ k ω r).isSome := by
    intro r hr
    cases r with
    | zero => exact R.hroot0
    | succ r =>
      rw [← stageRunE_eq_pre]
      exact (hpath r (by omega)).1 _ (hk.monotone (Nat.le_succ r))
        (le_min le_rfl ((hk.monotone hr).trans hlo))
  have hBs := hsucc s le_rfl i' hlo (le_min hhi le_rfl)
  obtain ⟨hLT, hLP⟩ := scalarForm_lap _ hBs
  obtain ⟨hUT, hU0, hUP, hUdet⟩ := scalarForm_Uref (l := l) h𝔪0 hγ0 hγ1 h.hm
    (stb_time_nonneg g i')
  refine scalarForm_forms_of_bound hUT hU0 hUP hUdet hLT hLP hη0 hΔ0 hηΔ fun f => ?_
  set q : ℝ → ℝ := fun t => f ⬝ᵥ (stepTestBound_Uref (l := l) E 𝔪 γ m t *ᵥ f) with hq
  set Φ : RespData l → ℝ := fun d => f ⬝ᵥ (offConstInv d.Lap *ᵥ f) with hΦ
  have hqm : ∀ x y : ℝ, x ≤ y → q x ≤ q y := fun x y hxy =>
    tw_scalar_U_mono (l := l) (E := E) h𝔪0 hγ0 hY0 hxy f
  have hq0 : ∀ t : ℝ, 0 ≤ t → 0 ≤ q t := fun t ht =>
    le_trans (stb_off_form f).1 (le_trans (h.hU1 f) (hqm 0 t ht))
  have hV1 : 1 ≤ V := hL1.trans h.hlV
  -- the gap of the incoming states
  have hgapP : ∀ r ≤ s, ∃ c : ℝ, 0 < c ∧
      LoewnerLe (c • offConst) (stagePreE E 𝔪 γ 𝔟 ρ m g ℰ k ω r).Lap := by
    intro r hr
    have hRS := rowBarrier_preRS (E := E) (ρ := ρ) (g := g) (ω := ω) hs hk hγ0 h𝔪0 hY0 h𝔟1 r
      (hrootP r hr)
    obtain ⟨hPT, hPP⟩ := scalarForm_lap _ hRS
    have hir : k r ≤ i' := (hk.monotone hr).trans hlo
    have ht0 := stb_time_nonneg g (k r)
    obtain ⟨hT, h0', hP', hdet'⟩ := scalarForm_Uref (l := l) h𝔪0 hγ0 hγ1 h.hm ht0
    obtain ⟨h0T, -, h0P, -⟩ := scalarForm_Uref (l := l) h𝔪0 hγ0 hγ1 h.hm (le_refl (0 : ℝ))
    have hcV := h.hcV _ ht0 (htime _ hir)
    rw [← tw_scalar_c0 (l := l) (E := E) h𝔪0 hγ0 hY0] at hcV
    have hUs := stb_refU_le h0T h0P h.hUV hcV
    have hlo1 := (hOrdP r hr).1.2.1
    have hhi1 := (hOrdP r hr).1.2.2.1
    obtain ⟨hgapL, -⟩ := stb_Kd hT h0' hP' hdet' hPT hPP hΔ0 hΔhalf (t := 2 * V)
      (by linarith) hUs hlo1 hhi1
    refine ⟨(2 * (2 * V))⁻¹, inv_pos.2 (by linarith), fun f' => ?_⟩
    rw [smul_mulVec, dotProduct_smul, smul_eq_mul]
    exact hgapL f'
  have hjumpf : ∀ r ≤ s, |Φ (stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r (k r)) -
      Φ (stagePreE E 𝔪 γ 𝔟 ρ m g ℰ k ω r)| ≤ 2 * ξ * Φ (stagePreE E 𝔪 γ 𝔟 ρ m g ℰ k ω r) := by
    intro r hr
    have hRSP := rowBarrier_preRS (E := E) (ρ := ρ) (g := g) (ω := ω) hs hk hγ0 h𝔪0 hY0 h𝔟1 r
      (hrootP r hr)
    have hRSA := hsucc r hr (k r) le_rfl (hker r hr)
    obtain ⟨hPT, hPP⟩ := scalarForm_lap _ hRSP
    obtain ⟨hDT, hDP⟩ := scalarForm_lap _ hRSA
    have hP0' := (field_markov _ hRSP).2.2.2.2.2.1
    have hD0' := (field_markov _ hRSA).2.2.2.2.2.1
    obtain ⟨c, hc, hgc⟩ := hgapP r hr
    have hPdet := tw_scalar_gap_unit hc hgc
    have hJA' := hJA r (le_trans hr hsj)
    have hAeq : stageDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω (k r) =
        stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r (k r) :=
      (stageRunDataE_eq_data E 𝔪 γ 𝔟 ρ m g ℰ k hk ω r (k r) le_rfl
        (hk (Nat.lt_succ_self r))).symm
    rw [hAeq] at hJA'
    have hlo' := hJA'.2.1
    have hhi' := hJA'.2.2
    have h1ξ : 0 < 1 - ξ := by linarith
    have hDdet : IsUnit ((stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r (k r)).Lap + constProj).det := by
      refine tw_scalar_gap_unit (mul_pos h1ξ hc) fun f' => ?_
      refine le_trans ?_ (hlo' f')
      have h1 := hgc f'
      rw [smul_mulVec, dotProduct_smul, smul_eq_mul] at h1
      rw [smul_mulVec, smul_mulVec, dotProduct_smul, dotProduct_smul, smul_eq_mul,
        smul_eq_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left h1 h1ξ.le
    exact scalarForm_jump_forms hPT hPP hPdet hP0' hDT hDP hD0' hDdet hξ0 hξ12 hlo' hhi' f
  -- the start
  have hstart : |Φ (stagePreE E 𝔪 γ 𝔟 ρ m g ℰ k ω 0) - q (gridTime g (k 0))| ≤
      2 * δ₀ * q (gridTime g (k 0)) := by
    have ht0 := stb_time_nonneg g (k 0)
    obtain ⟨hT, h0', hP', hdet'⟩ := scalarForm_Uref (l := l) h𝔪0 hγ0 hγ1 h.hm ht0
    obtain ⟨hKP, -, -, hKT⟩ := stb_K hT hP' hdet'
    obtain ⟨-, -, hKK, hKdet⟩ := stb_offInv hT hP' hdet' (t := 1) one_ne_zero
    have hRSP := rowBarrier_preRS (E := E) (ρ := ρ) (g := g) (ω := ω) hs hk hγ0 h𝔪0 hY0 h𝔟1 0
      (hrootP 0 (by omega))
    obtain ⟨hDT, hDP⟩ := scalarForm_lap _ hRSP
    have hD0' := (field_markov _ hRSP).2.2.2.2.2.1
    obtain ⟨c, hc, hgc⟩ := hgapP 0 (by omega)
    have h1 := scalarForm_jump_forms (LP := offConstInv (stepTestBound_Uref (l := l) E 𝔪 γ m
        (gridTime g (k 0)))) (LD := (stagePreE E 𝔪 γ 𝔟 ρ m g ℰ k ω 0).Lap) hKT hKP hKdet
      (tw_scalar_inv_nonneg hT hP' hdet' h0') hDT hDP hD0' (tw_scalar_gap_unit hc hgc) hδ₀0
      (by linarith) hlo0 hhi0 f
    have hKK' : offConstInv (offConstInv (stepTestBound_Uref (l := l) E 𝔪 γ m
        (gridTime g (k 0)))) = stepTestBound_Uref (l := l) E 𝔪 γ m (gridTime g (k 0)) := hKK
    rw [hKK'] at h1
    exact h1
  -- the stage step
  have hstagef : ∀ r ≤ s,
      |Φ (stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r (min (k (r + 1)) i')) -
        Φ (stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r (k r)) -
        (q (gridTime g (min (k (r + 1)) i')) - q (gridTime g (k r)))| ≤
      α * (q (gridTime g (min (k (r + 1)) i')) - q (gridTime g (k r))) +
        (aK * (gridTime g (min (k (r + 1)) i') - gridTime g (k r)) + bK) *
          q (gridTime g (min (k (r + 1)) i')) := by
    intro r hr
    rcases (hker r hr).eq_or_lt with h0 | h0
    · rw [← h0, sub_self, sub_self, sub_self, abs_zero, mul_zero, sub_self, mul_zero,
        zero_add, zero_add]
      exact mul_nonneg hbK0 (hq0 _ (stb_time_nonneg g _))
    have hrj : r ≤ j := by
      by_contra hc
      have hrs : r = s := by omega
      have h1 := hlast (by omega)
      rw [← hrs] at h1
      have h2 := min_le_right (k (r + 1)) i'
      omega
    set e := min (k (r + 1)) i' with he
    refine hstage l h R ((hpath r hr).2 hrj) HI h0 (hsucc r hr e h0.le le_rfl)
      (fun i hi1 hi2 x => ?_)
      (by positivity) (by linarith) f
    exact tw_scalar_y hY0 (hF r i (hcut r hr i hi1 hi2)) x
  have hbound : ∀ r ≤ s, α + aK * (gridTime g (min (k (r + 1)) i') - gridTime g (k 0)) +
      (bK + 4 * ξ) * (r + 1) ≤ η := by
    intro r hr
    have h1 : gridTime g (min (k (r + 1)) i') - gridTime g (k 0) ≤ T := by
      linarith [htime _ (min_le_right (k (r + 1)) i'), stb_time_nonneg g (k 0)]
    have h2 : (r : ℝ) + 1 ≤ T + 1 := by
      have : (r : ℝ) ≤ N := by exact_mod_cast le_trans hr (le_trans hsj hj)
      linarith
    have h3 := mul_le_mul_of_nonneg_left h1 haK0
    have h4 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ bK + 4 * ξ by linarith)
    linarith
  have hind := scalarForm_induct s
    (fun r => Φ (stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r (k r)))
    (fun r => Φ (stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r (min (k (r + 1)) i')))
    (fun r => Φ (stagePreE E 𝔪 γ 𝔟 ρ m g ℰ k ω r))
    (fun r => gridTime g (k r)) (fun r => gridTime g (min (k (r + 1)) i')) q
    (δ₀ := δ₀) (ξ := ξ) (α := α) (a := aK) (b := bK) hqm
    (fun r => hq0 _ (stb_time_nonneg g _))
    (fun r hr => stb_time_mono g (hker r hr))
    (fun r _ => stb_time_mono g (hk.monotone (Nat.zero_le r))) hξ0 haK0 hbK0
    (by rw [hα]; linarith) hα0 hstart
    (fun r hr => by
      have e : min (k (r + 1)) i' = k (r + 1) :=
        min_eq_left ((hk.monotone hr).trans hlo)
      rw [e]
      exact ⟨by rw [stageRunDataE_eq_pre], rfl⟩)
    hjumpf hstagef
  have hres := hind (fun r hr => (hbound r hr).trans (by linarith)) s le_rfl
  have hes : min (k (s + 1)) i' = i' := min_eq_right hhi
  have h1 := hbound s le_rfl
  rw [hes] at hres h1
  exact hres.trans (mul_le_mul_of_nonneg_right h1 (hq0 _ (stb_time_nonneg g _)))

/-! ### The analytic line -/

section

open scoped Matrix.Norms.L2Operator

/-- The damped recursion of the analytic line (§17.3) along a stage: from
`u_{i+1} ≤ (1 − Δ_i)u_i + Δ_iM` with `Δ_i = t_{i+1} − t_i ∈ [0, 1]`,
`u_e ≤ M + e^{−(t_e − t_a)} max(u_a − M, 0)`. -/
private theorem scalarForm_damp (u t : ℕ → ℝ) (M : ℝ) (a e : ℕ)
    (h : ∀ i, a ≤ i → i < e → 0 ≤ t (i + 1) - t i ∧ t (i + 1) - t i ≤ 1 ∧
      u (i + 1) ≤ (1 - (t (i + 1) - t i)) * u i + (t (i + 1) - t i) * M) :
    ∀ e', a ≤ e' → e' ≤ e → u e' ≤ M + Real.exp (-(t e' - t a)) * max (u a - M) 0 := by
  intro e' he'
  induction e', he' using Nat.le_induction with
  | base =>
    intro _
    rw [sub_self, neg_zero, Real.exp_zero, one_mul]
    linarith [le_max_left (u a - M) 0]
  | succ e' he ih =>
    intro hle
    have ih := ih (by omega)
    obtain ⟨h0, h1, h2⟩ := h e' he (by omega)
    set Δ := t (e' + 1) - t e' with hΔ
    have hE0 : 0 ≤ Real.exp (-(t e' - t a)) * max (u a - M) 0 :=
      mul_nonneg (Real.exp_pos _).le (le_max_right _ _)
    have hv : max (u e' - M) 0 ≤ Real.exp (-(t e' - t a)) * max (u a - M) 0 :=
      max_le (by linarith) hE0
    have hd : 1 - Δ ≤ Real.exp (-Δ) := by linarith [Real.add_one_le_exp (-Δ)]
    have h3 : (1 - Δ) * (u e' - M) ≤ (1 - Δ) * max (u e' - M) 0 :=
      mul_le_mul_of_nonneg_left (le_max_left _ _) (by linarith)
    have h4 : (1 - Δ) * max (u e' - M) 0 ≤
        Real.exp (-Δ) * (Real.exp (-(t e' - t a)) * max (u a - M) 0) :=
      mul_le_mul hd hv (le_max_right _ _) (Real.exp_pos _).le
    have e2 : Real.exp (-(t (e' + 1) - t a)) =
        Real.exp (-Δ) * Real.exp (-(t e' - t a)) := by
      rw [← Real.exp_add]
      congr 1
      rw [hΔ]
      ring
    rw [e2, mul_assoc]
    nlinarith

/-- The analytic line along a stage (§17.3, the damped equation of `Q` and the tests of `Q`):
`‖Q_e‖ ≤ e^{−(s_e − s_{k_r})}‖Q_{k_r}‖ + x² + R + 2N`, where `x = 𝔟^{−dExp/10⁴}`, `R` bounds the
drift error and `N = 𝔟^{−dExp/100} + l²(l^{−6}(s_e − s_{k_r}) + l^{−8})` the noise. -/
private theorem scalarForm_Q_stage {C₁ A₁ : ℝ} (htele : Tw_ScalarTele C₁ A₁) (B₀ : ℝ)
    (hB₀ : 0 ≤ B₀) :
    ∃ Cord CQ : ℝ, 0 < Cord ∧ 0 < CQ ∧
    ∀ (l : ℕ) [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]
      {E 𝔪 γ 𝔟 ρ Δ cg Cg V CP C Cp L₀ : ℝ} {m : ℂ} (_ : Tw_ScalarEnv l E 𝔪 γ 𝔟 ρ Δ cg Cg B₀ V m)
      {g : GridNodes n} {ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ}
      {k : ℕ → ℕ} {ω : GridSpace (Site l) n Ωs} {N j r e : ℕ}
      (_ : Tw_ScalarRun E 𝔪 γ 𝔟 ρ Δ V CP C Cp L₀ C₁ A₁ m g ℰ k ω N j)
      (_ : Tw_ScalarSeg E 𝔪 γ 𝔟 ρ Δ CP C Cp m g ℰ k ω j r e),
      ‖analyticQ (stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r e).G
          (stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r e).β‖ ≤
        Real.exp (-(gridTime g e - gridTime g (k r))) *
          ‖analyticQ (stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r (k r)).G
            (stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r (k r)).β‖ +
        ((𝔟 ^ (-(dExp / 10000))) ^ 2 +
          CQ * ((Cord * (1 + Real.log l) + 2) * 𝔟 ^ (-(dExp / 24))) +
          2 * (𝔟 ^ (-(dExp / 100)) + (l : ℝ) ^ 2 * (((l : ℝ) ^ 2) ^ (-(3 : ℝ)) *
            (gridTime g e - gridTime g (k r)) + ((l : ℝ) ^ 2) ^ (-(4 : ℝ))))) := by
  obtain ⟨Cord, hCord, Hord⟩ := ord_basic
  obtain ⟨CQ, hCQ, HQ⟩ := cl_analytic' (4 / 3) (1 * (2 * B₀ + 64)) (by norm_num) (by linarith)
  refine ⟨Cord, CQ, hCord, hCQ, ?_⟩
  intro l _ n Ωs _ E 𝔪 γ 𝔟 ρ Δ cg Cg V CP C Cp L₀ m h g ℰ k ω N j r e R S
  have htest := (R.htests r S.hrj).1
  have htele' := fun e' h1 h2 => htele l h R (S.cut (e' := e') h1 h2)
  have hstepL := tw_scalar_step_le h R S
  obtain ⟨-, hre, her, hen, htime, hord, hstop⟩ := S
  have hs := R.hs
  have hk := R.hk
  set κ : ℝ := ((l : ℝ) ^ 2) ^ (-(3 : ℝ)) with hκdef
  set τ : ℝ := ((l : ℝ) ^ 2) ^ (-(4 : ℝ)) with hτdef
  set β : ℝ := 𝔟 ^ (-(dExp / 100)) with hβdef
  have hκ : 0 ≤ κ := Real.rpow_nonneg (sq_nonneg _) _
  have hτ : 0 ≤ τ := Real.rpow_nonneg (sq_nonneg _) _
  have hβ : 0 ≤ β := Real.rpow_nonneg (by linarith [h.h𝔟]) _
  have h𝔟1 : 1 < 𝔟 := h.h𝔟
  have h𝔟0 : 0 < 𝔟 := by linarith
  set a := k r with ha
  set x : ℝ := 𝔟 ^ (-(dExp / 10000)) with hx
  have hx0 : 0 ≤ x := Real.rpow_nonneg h𝔟0.le _
  set T : ℝ := gridTime g e - gridTime g a with hT
  set Xq : RespData l → Matrix (Site l) (Site l) ℂ := fun d => analyticQ d.G d.β with hXq
  set Qf : ℕ → Matrix (Site l) (Site l) ℂ :=
    fun i => Xq (stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r i) with hQf
  set Δt : ℕ → ℝ := fun i => gridTime g (i + 1) - gridTime g i with hΔt
  set Gm : ℕ → Matrix (Site l) (Site l) ℂ := fun i =>
    genM (1 / 𝔪) (baseObsFn (stageBaseE m.im ℰ ω (r + 1)) E (1 / 𝔪) m.im ρ Xq
      ((stageRunE E 𝔪 γ 𝔟 ρ m g ℰ k ω r i).getD 0))
      (gridX g γ i ω, gridTime g i + Real.log (1 / (𝔪 * γ))) with hGm
  set Wv : ℕ → Matrix (Site l) (Site l) ℂ :=
    fun e' => Qf a + ∑ i ∈ Finset.Ico a e', ((Δt i : ℝ) : ℂ) • Gm i with hWv
  set Nv : ℕ → Matrix (Site l) (Site l) ℂ := fun e' => Qf e' - Wv e' with hNv
  set Rb : ℝ := CQ * ((Cord * (1 + Real.log l) + 2) * 𝔟 ^ (-(dExp / 24))) with hRb
  set Ns : ℝ := β + (l : ℝ) ^ 2 * (κ * T + τ) with hNs
  have hT0 : 0 ≤ T := sub_nonneg.2 (stb_time_mono g hre)
  have hlog : 0 ≤ Real.log l := Real.log_natCast_nonneg l
  have hRb0 : 0 ≤ Rb := mul_nonneg hCQ.le (mul_nonneg (by nlinarith)
    (Real.rpow_nonneg h𝔟0.le _))
  have hNs0 : 0 ≤ Ns := add_nonneg hβ (mul_nonneg (sq_nonneg _)
    (add_nonneg (mul_nonneg hκ hT0) hτ))
  have hXmem : Xq ∈ baseObs (l := l) 0 := Or.inr (Or.inl rfl)
  -- the noise of the stage
  have hWa : Wv a = Qf a := by simp [hWv]
  have hWent : ∀ e' a' b', Wv e' a' b' =
      Qf a a' b' + scalarField_drift E 𝔪 γ 𝔟 ρ m g ℰ k ω r e' Xq a' b' := by
    intro e' a' b'
    simp only [hWv, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      scalarField_drift]
    rfl
  have hN : ∀ e', a ≤ e' → e' ≤ e → ‖Nv e'‖ ≤ Ns := by
    intro e' h1 h2
    have htel := htele' e' h1 h2 Xq hXmem
    have hprim := htest.2.1 (fun _ d => analyticQ d.G d.β) (by simp [twScalarTests_obs]) a e'
        le_rfl h1 (by omega)
    set P := gridPrimitive g γ (stageObsFnE E 𝔪 γ 𝔟 ρ m g ℰ k ω r
      (fun _ d => Xq d)) ω a e' with hP
    have hPn : ‖P‖ ≤ β := by
      rw [← lateSmoothSteps_opNorm_eq]
      exact hprim
    have hTe : κ * (gridTime g e' - gridTime g a) ≤ κ * T :=
      mul_le_mul_of_nonneg_left (by linarith [stb_time_mono g h2]) hκ
    have hent : ∀ a' b', ‖(Nv e' - P) a' b'‖ ≤ κ * T + τ := by
      intro a' b'
      have hchaos : ‖scalarField_chaos E 𝔪 γ 𝔟 ρ m g ℰ k ω r e' Xq a' b'‖ ≤ τ :=
        htest.2.2 (fun _ d => analyticQ d.G d.β) (by simp [twScalarTests_obs]) a e' le_rfl h1
          (by omega) a' b'
      have e1 : (Nv e' - P) a' b' = (Xq (stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r e') a' b' -
          Xq (stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r a) a' b' -
          scalarField_drift E 𝔪 γ 𝔟 ρ m g ℰ k ω r e' Xq a' b' - P a' b' -
          scalarField_chaos E 𝔪 γ 𝔟 ρ m g ℰ k ω r e' Xq a' b') +
          scalarField_chaos E 𝔪 γ 𝔟 ρ m g ℰ k ω r e' Xq a' b' := by
        simp only [hNv, Matrix.sub_apply, hWent]
        ring
      rw [e1]
      exact (norm_add_le _ _).trans (add_le_add ((htel a' b').trans hTe) hchaos)
    have hcard := lateSmoothSteps_norm_le_entries (by positivity) hent
    rw [stb_card] at hcard
    calc ‖Nv e'‖ = ‖P + (Nv e' - P)‖ := by rw [add_sub_cancel]
      _ ≤ ‖P‖ + ‖Nv e' - P‖ := norm_add_le _ _
      _ ≤ Ns := by rw [hNs]; linarith
  -- the drift at a node
  have hnode : ∀ i, a ≤ i → i < e → ‖Qf i‖ ≤ x ∧ ‖Gm i + Qf i‖ ≤ Rb + x ^ 2 := by
    intro i hi hie
    have hi1 : i < k (r + 1) := lt_of_lt_of_le hie her
    obtain ⟨hst, hbd, -, -, hRSd, hQ14, hy, hε, hε0, -⟩ :=
      tw_scalar_bundle h R.hCp g ℰ k ω hs hk r i hi hi1 (htime i hie.le) (hord i hi hie)
    have hQx : ‖Qf i‖ ≤ x := by
      have h1 := (hord i hi hie).2.1.2.2.2.1
      rw [← stageRunDataE_eq_data E 𝔪 γ 𝔟 ρ m g ℰ k hk ω r i hi hi1] at h1
      exact lateSmoothSteps_norm_le hx0 h1
    have hv := (Hord l _ hRSd hQ14 (1 / 2) le_rfl (fun x => by
      constructor <;> linarith [(hy x).1, (hy x).2])).1
    have hG := (HQ l _ E (1 / 𝔪) m.im 𝔪 _ _ _ hst _ (Or.inl rfl)).1
    rw [hbd] at hG
    set d := stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r i with hd
    have hsq : Real.sqrt (d.J 0 / d.m) ≤ 𝔟 ^ (-(dExp / 24)) := by
      refine (Real.sqrt_le_sqrt hε).trans_eq ?_
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul h𝔟0.le]
      ring_nf
    have hε24 : d.J 0 / d.m ≤ 𝔟 ^ (-(dExp / 24)) :=
      hε.trans (Real.rpow_le_rpow_of_exponent_le h𝔟1.le (by norm_num [dExp]))
    have hsup : supNorm d.v ≤ Cord * (1 + Real.log l) * 𝔟 ^ (-(dExp / 24)) := by
      refine ciSup_le fun z => (hv z).trans ?_
      exact mul_le_mul_of_nonneg_left hsq (by nlinarith)
    have hR : CQ * (supNorm d.v + Real.sqrt (d.J 0 / d.m) + d.J 0 / d.m) ≤ Rb := by
      rw [hRb]
      refine mul_le_mul_of_nonneg_left ?_ hCQ.le
      nlinarith
    have hsv : 0 ≤ supNorm d.v := Real.iSup_nonneg fun z => norm_nonneg _
    have hGn : ‖Gm i - (-Qf i + Qf i * Qf i)‖ ≤ Rb :=
      (lateSmoothSteps_norm_le (mul_nonneg hCQ.le (by positivity)) hG).trans hR
    refine ⟨hQx, ?_⟩
    have e1 : Gm i + Qf i = (Gm i - (-Qf i + Qf i * Qf i)) + Qf i * Qf i := by abel
    rw [e1]
    refine (norm_add_le _ _).trans (add_le_add hGn ?_)
    refine (norm_mul_le _ _).trans ?_
    rw [sq]
    exact mul_le_mul hQx hQx (norm_nonneg _) hx0
  -- the damped recursion
  have hstep1 : ∀ i, a ≤ i → i < e → 0 ≤ Δt i ∧ Δt i ≤ 1 := fun i hi hie =>
    ⟨sub_nonneg.2 (stb_time_mono g (Nat.le_succ i)), (hstepL i hi hie).trans
      (inv_le_one_of_one_le₀ (by linarith [(tw_scalar_sizes h).2.2.1]))⟩
  have hrec : ∀ i, a ≤ i → i < e → 0 ≤ gridTime g (i + 1) - gridTime g i ∧
      gridTime g (i + 1) - gridTime g i ≤ 1 ∧
      ‖Wv (i + 1)‖ ≤ (1 - (gridTime g (i + 1) - gridTime g i)) * ‖Wv i‖ +
        (gridTime g (i + 1) - gridTime g i) * (Rb + x ^ 2 + Ns) := by
    intro i hi hie
    obtain ⟨h0, h1⟩ := hstep1 i hi hie
    refine ⟨h0, h1, ?_⟩
    change ‖Wv (i + 1)‖ ≤ (1 - Δt i) * ‖Wv i‖ + Δt i * (Rb + x ^ 2 + Ns)
    obtain ⟨-, hF⟩ := hnode i hi hie
    have hNi := hN i hi hie.le
    have e1 : Wv (i + 1) = ((1 - Δt i : ℝ) : ℂ) • Wv i +
        ((Δt i : ℝ) : ℂ) • ((Gm i + Qf i) - Nv i) := by
      have e2 : Wv (i + 1) = Wv i + ((Δt i : ℝ) : ℂ) • Gm i := by
        simp only [hWv]
        rw [Finset.sum_Ico_succ_top hi, add_assoc]
      rw [e2, hNv]
      simp only [smul_sub, smul_add, sub_smul, one_smul, Complex.ofReal_sub, Complex.ofReal_one]
      abel
    rw [e1]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_nonneg (by linarith), abs_of_nonneg h0]
    have h3 : ‖Gm i + Qf i - Nv i‖ ≤ Rb + x ^ 2 + Ns :=
      (norm_sub_le _ _).trans (by linarith)
    have h4 := mul_le_mul_of_nonneg_left h3 h0
    linarith
  have hD := scalarForm_damp (fun i => ‖Wv i‖) (fun i => gridTime g i) (Rb + x ^ 2 + Ns) a e hrec e
    hre le_rfl
  simp only [hWa] at hD
  have hM0 : 0 ≤ Rb + x ^ 2 + Ns := by positivity
  have hmax : max (‖Qf a‖ - (Rb + x ^ 2 + Ns)) 0 ≤ ‖Qf a‖ :=
    max_le (by linarith) (norm_nonneg _)
  have hD' := mul_le_mul_of_nonneg_left hmax (Real.exp_pos (-(gridTime g e - gridTime g a))).le
  have hNe := hN e hre le_rfl
  change ‖Qf e‖ ≤ Real.exp (-T) * ‖Qf a‖ + (x ^ 2 + Rb + 2 * Ns)
  calc ‖Qf e‖ = ‖Wv e + Nv e‖ := by rw [hNv, add_sub_cancel]
    _ ≤ ‖Wv e‖ + ‖Nv e‖ := norm_add_le _ _
    _ ≤ _ := by linarith

/-- The analytic line along the path (§17.3): `‖Q‖ ≤ x = 𝔟^{−dExp/10⁴}` at the state of stage `s` at
the node `i'`, from `‖Q‖ ≤ x/32` at the start and the errors `≤ ε = 𝔟^{−dExp/200}` of a stage. -/
theorem tw_scalar_Q_path {C₁ A₁ : ℝ} (htele : Tw_ScalarTele C₁ A₁) (B₀ : ℝ) (hB₀ : 0 ≤ B₀) :
    ∃ Cord CQ : ℝ, 0 < Cord ∧ 0 < CQ ∧
    ∀ (l : ℕ) [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]
      {E 𝔪 γ 𝔟 ρ Δ cg Cg V CP C Cp L₀ : ℝ} {m : ℂ} (_ : Tw_ScalarEnv l E 𝔪 γ 𝔟 ρ Δ cg Cg B₀ V m)
      {g : GridNodes n} {ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ}
      {k : ℕ → ℕ} {ω : GridSpace (Site l) n Ωs} {N j : ℕ}
      (_ : Tw_ScalarRun E 𝔪 γ 𝔟 ρ Δ V CP C Cp L₀ C₁ A₁ m g ℰ k ω N j),
      let L : ℝ := (l : ℝ) ^ 2
      let x := 𝔟 ^ (-(dExp / 10000))
      let ε := 𝔟 ^ (-(dExp / 200))
      opNorm (analyticQ (stagePreE E 𝔪 γ 𝔟 ρ m g ℰ k ω 0).G
        (stagePreE E 𝔪 γ 𝔟 ρ m g ℰ k ω 0).β) ≤ x / 32 →
      CQ * ((Cord * (1 + Real.log l) + 2) * 𝔟 ^ (-(dExp / 24))) +
        2 * (𝔟 ^ (-(dExp / 100)) + L * (L ^ (-(3 : ℝ)) * (60 * Real.log 𝔪) + L ^ (-(4 : ℝ)))) ≤ ε →
      64 * ε ≤ x → x ≤ 1 / 32 →
    ∀ s i', Tw_ScalarAt E 𝔪 γ 𝔟 ρ Δ CP C Cp m g ℰ k ω j s i' →
      opNorm (analyticQ (stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω s i').G
        (stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω s i').β) ≤ x := by
  obtain ⟨Cord, CQ, hCord, hCQ, hstage⟩ := scalarForm_Q_stage htele B₀ hB₀
  refine ⟨Cord, CQ, hCord, hCQ, ?_⟩
  intro l _ n Ωs _ E 𝔪 γ 𝔟 ρ Δ cg Cg V CP C Cp L₀ m h g ℰ k ω N j R L x ε hstart hE hεx hx32 s i' P
  rw [lateSmoothSteps_opNorm_eq] at hstart ⊢
  have h𝔟1 := h.h𝔟
  have h𝔟0 : 0 < 𝔟 := by linarith
  have hx0 : 0 ≤ x := Real.rpow_nonneg h𝔟0.le _
  have hxx : x ^ 2 ≤ x / 32 := by nlinarith
  have hξ : 𝔟 ^ (-bjExp) ≤ ε :=
    Real.rpow_le_rpow_of_exponent_le h𝔟1.le (by norm_num [bjExp, dExp])
  have hk := R.hk
  -- the error of a part of a stage
  have hst : ∀ r e, Tw_ScalarSeg E 𝔪 γ 𝔟 ρ Δ CP C Cp m g ℰ k ω j r e →
      ‖analyticQ (stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r e).G
          (stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r e).β‖ ≤
        Real.exp (-(gridTime g e - gridTime g (k r))) *
          ‖analyticQ (stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r (k r)).G
            (stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r (k r)).β‖ + (x / 32 + x / 64) := by
    intro r e S
    have h1 := hstage l h R S
    have hT : gridTime g e - gridTime g (k r) ≤ 60 * Real.log 𝔪 := by
      linarith [S.htime e le_rfl, stb_time_nonneg g (k r)]
    have h2 : L * (L ^ (-(3 : ℝ)) * (gridTime g e - gridTime g (k r)) + L ^ (-(4 : ℝ))) ≤
        L * (L ^ (-(3 : ℝ)) * (60 * Real.log 𝔪) + L ^ (-(4 : ℝ))) := by
      have : 0 ≤ L ^ (-(3 : ℝ)) := Real.rpow_nonneg (sq_nonneg _) _
      have : 0 ≤ L := sq_nonneg _
      gcongr
    linarith
  obtain ⟨hi'n, htime, hpath⟩ := tw_scalar_path h R P
  obtain ⟨hsj, hlo, hhi, hlast, hOrd, -⟩ := P
  -- the incoming state of the stage
  have hpre : ‖analyticQ (stagePreE E 𝔪 γ 𝔟 ρ m g ℰ k ω s).G
      (stagePreE E 𝔪 γ 𝔟 ρ m g ℰ k ω s).β‖ ≤ 27 / 64 * x := by
    rcases Nat.eq_zero_or_pos s with h0 | h0
    · rw [h0]; linarith
    obtain ⟨r, rfl⟩ : ∃ r, s = r + 1 := ⟨s - 1, by omega⟩
    have S := (hpath r (by omega)).2 (by omega)
    rw [min_eq_left hlo] at S
    have h1 := hst r _ S
    rw [stageRunDataE_eq_pre] at h1
    have hQr := lateSmoothSteps_norm_le hx0 (hOrd (k r) (hk.monotone (Nat.zero_le r))
      ((hk (Nat.lt_succ_self r)).trans_le hlo)).1.2.2.2.1
    rw [← stageRunDataE_eq_data E 𝔪 γ 𝔟 ρ m g ℰ k hk ω r (k r) le_rfl
      (hk (Nat.lt_succ_self r))] at hQr
    have hlen := R.hL₀.trans (R.hlen r (by have := R.hj; omega)).1
    have hexp : Real.exp (-(gridTime g (k (r + 1)) - gridTime g (k r))) ≤ 0.3678794412 :=
      (Real.exp_le_exp.2 (by linarith)).trans Real.exp_neg_one_lt_d9.le
    have h5 := mul_le_mul hexp hQr (norm_nonneg _) (by norm_num)
    linarith
  -- the jump at the join
  have hq : ‖analyticQ (stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω s (k s)).G
      (stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω s (k s)).β‖ ≤ 28 / 64 * x := by
    obtain ⟨⟨⟨t₁, t₂, ht, ht2, hG, hQ⟩, -⟩, -⟩ := R.hact s hsj
    rw [← stageRunDataE_eq_data E 𝔪 γ 𝔟 ρ m g ℰ k hk ω s (k s) le_rfl
      (hk (Nat.lt_succ_self s))] at hG hQ
    have h1 := (norm_nonneg _).trans (hG 0 0)
    have h2 := lateSmoothSteps_norm_le ht2 hQ
    have h3 := norm_le_norm_add_norm_sub' (analyticQ (stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω s (k s)).G
      (stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω s (k s)).β) (analyticQ (stagePreE E 𝔪 γ 𝔟 ρ m g ℰ k ω s).G
      (stagePreE E 𝔪 γ 𝔟 ρ m g ℰ k ω s).β)
    linarith
  rcases hlo.eq_or_lt with heq | hlt
  · rw [← heq]; linarith
  have S := (hpath s le_rfl).2 (by
    by_contra hc
    have := hlast (by omega)
    omega)
  rw [min_eq_right hhi] at S
  have h1 := hst s i' S
  have hexp : Real.exp (-(gridTime g i' - gridTime g (k s))) ≤ 1 :=
    Real.exp_le_one_iff.2 (by linarith [stb_time_mono g hlo])
  have h5 := mul_le_mul hexp hq (norm_nonneg _) zero_le_one
  linarith

end

end

/-! ### The scalar lines -/

/-- The scalar part of `Ordinary` at the variance `γ` and a state of mass `𝔪/Im m` gives the
ordinary bounds of the scalar lines (§17.3). -/
private theorem scalarForm_ok {l : ℕ} [NeZero l] {E 𝔪 γ 𝔟 CP C Δ Cp s A B : ℝ} {m : ℂ}
    (d : RespData l)
    (hdm : d.m = 𝔪 / m.im)
    (h : Ordinary d (clData E 𝔪 γ m.im (0, 0) fun _ => m)
      ((clData (l := l) E 𝔪 γ m.im (0, 0) fun _ => m).β /
        (clData (l := l) E 𝔪 γ m.im (0, 0) fun _ => m).m) s m 𝔟 (Real.log 𝔪) A B CP C Δ)
    (hCp : CP ≤ Cp) : Tw_ScalarOK E 𝔪 γ 𝔟 CP C Δ Cp m d s := by
  obtain ⟨⟨o1, o2, o3, o4, o5, o6, o7, o8, o9⟩, -, o10, -⟩ :=
    (ordinary_split _ _ _ _ _ _ _ _ _ _ _ _).1 h
  unfold Tw_ScalarOK passDiagData_OK
  rw [← hdm]
  exact ⟨⟨o1, o2, o3, o4, o5, o6.trans o7, le_rfl, o8, o9⟩, fun w hw x =>
    (o10 w (by exact_mod_cast hw) x).trans hCp⟩

/-- The reference `𝓛̄_s` of the free state is `offConstInv U_s` (§17.3). -/
private theorem scalarForm_refL {l : ℕ} [NeZero l] {E 𝔪 γ : ℝ} {m : ℂ} (s : ℝ) :
    refL (clData (l := l) E 𝔪 γ m.im (0, 0) fun _ => m).Lap
        ((clData (l := l) E 𝔪 γ m.im (0, 0) fun _ => m).β /
          (clData (l := l) E 𝔪 γ m.im (0, 0) fun _ => m).m) s =
      offConstInv (stepTestBound_Uref (l := l) E 𝔪 γ m s) := by
  simp only [refL, stepTestBound_Uref]

/-- `q 𝔟^{−e} ≤ 1` once `q^{1/e} ≤ 𝔟` (§17.3). -/
private theorem scalarForm_pow {q e 𝔟 : ℝ} (hq : 0 < q) (he : 0 < e) (h𝔟 : 0 < 𝔟)
    (h : q ^ (1 / e) ≤ 𝔟) : q * 𝔟 ^ (-e) ≤ 1 := by
  have h1 := Real.rpow_le_rpow (Real.rpow_nonneg hq.le _) h he.le
  rw [← Real.rpow_mul hq.le, one_div_mul_cancel he.ne', Real.rpow_one] at h1
  rw [Real.rpow_neg h𝔟.le, ← div_eq_mul_inv, div_le_one (Real.rpow_pos_of_pos h𝔟 _)]
  exact h1

/-- The errors of the field, form and analytic lines over the window `T = 60 log 𝔪` (§17.3) are at
most `ε = 𝔟^{−dExp/200}` for large `𝔟`, `ε` is small against `𝔟^{−ϑ}` and `x = 𝔟^{−dExp/10⁴}`, and
the errors at the start are at most `ε` and `x/32`. -/
private theorem scalarForm_num {Cf CF CI Cg Co CQ E₂ B₀ Ab ϑ : ℝ} (h1 : 0 < Cf) (h2 : 0 < CF)
    (h3 : 0 < CI) (h4 : 0 < Cg) (h5 : 0 < Co) (h6 : 0 < CQ) (h7 : 0 ≤ E₂) (hB₀ : 0 ≤ B₀)
    (hAb : 1 ≤ Ab) (hϑ : ϑ ≤ dExp / 400) :
    ∃ M : ℝ, ∀ 𝔪 𝔟 L w : ℝ, M ≤ 𝔟 → 1 < 𝔟 → 𝔟 ≤ L → 1 ≤ 𝔪 → 𝔟 ≤ 𝔪 ^ 2 →
      Real.log 𝔪 ≤ Ab * Real.log 𝔟 → 0 ≤ w → w ≤ (B₀ + 1) * Real.log 𝔪 →
      let β := 𝔟 ^ (-(dExp / 100))
      let ε := 𝔟 ^ (-(dExp / 200))
      let x := 𝔟 ^ (-(dExp / 10000))
      let T := 60 * Real.log 𝔪
      ((3 / 2 * (Cf * (1 + w) * 𝔟 ^ (-(dExp / 24))) + L ^ (-(3 : ℝ))) * T +
          (3 / 2 * tStar 𝔟 + (β + L ^ (-(4 : ℝ)))) * (T + 1) ≤ ε ∧
        L⁻¹ + (2 * CF * (Cg * (1 + w) + 2) + 16 * CI) * β * T +
          (8 * E₂ * β + 2 * L⁻¹ + 4 * 𝔟 ^ (-bjExp)) * (T + 1) ≤ ε ∧
        CQ * ((Co * (1 + w) + 2) * 𝔟 ^ (-(dExp / 24))) +
          2 * (β + L * (L ^ (-(3 : ℝ)) * T + L ^ (-(4 : ℝ)))) ≤ ε) ∧
      14 * ε ≤ 𝔟 ^ (-ϑ) ∧ 64 * ε ≤ x ∧ x ≤ 1 / 32 ∧ 𝔪 ^ (-(0.19 : ℝ)) ≤ ε ∧
      𝔪 ^ (-(0.45 : ℝ)) ≤ ε ∧ 𝔟 ^ (-(dExp / 4)) ≤ x / 32 := by
  set K₁ : ℝ := 90 * Cf * (B₀ + 2) + 274 with hK₁
  set K₂ : ℝ := 1 + 120 * CF * (Cg * (B₀ + 2) + 2) + 960 * CI + 61 * (8 * E₂ + 6) with hK₂
  set K₃ : ℝ := CQ * (Co * (B₀ + 2) + 2) + 124 with hK₃
  have hK1 : 0 ≤ K₁ := by positivity
  have hK2 : 0 ≤ K₂ := by positivity
  have hK3 : 0 ≤ K₃ := by positivity
  obtain ⟨M, -, hM⟩ := tw_scalar_small ((K₁ + K₂ + K₃) * Ab ^ 2) (by positivity)
  have hd : 0 < dExp := by norm_num [dExp]
  have he₀ : 0 < dExp / 200 - dExp / 10000 := by linarith
  refine ⟨max M (max ((14 : ℝ) ^ (1 / (dExp / 400))) (max
    ((64 : ℝ) ^ (1 / (dExp / 200 - dExp / 10000))) ((32 : ℝ) ^ (1 / (dExp / 10000))))), ?_⟩
  intro 𝔪 𝔟 L w hMb h𝔟 h𝔟L h𝔪 h𝔟𝔪 hlog hw0 hw β ε x T
  simp only [max_le_iff] at hMb
  obtain ⟨m1, m2, m3, m4⟩ := hMb
  have h𝔟0 : 0 < 𝔟 := by linarith
  have h𝔪0 : 0 < 𝔪 := by linarith
  have hL0 : 0 < L := by linarith
  have hmono : ∀ {a b : ℝ}, a ≤ b → 𝔟 ^ a ≤ 𝔟 ^ b := fun h =>
    Real.rpow_le_rpow_of_exponent_le h𝔟.le h
  have h𝔪ε : ∀ e : ℝ, dExp / 100 ≤ e → 𝔪 ^ (-e) ≤ ε := fun e he => by
    calc 𝔪 ^ (-e) ≤ 𝔪 ^ (-(dExp / 100)) := Real.rpow_le_rpow_of_exponent_le h𝔪 (by linarith)
      _ = (𝔪 ^ 2) ^ (-(dExp / 200)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul h𝔪0.le]; congr 1; push_cast; ring
      _ ≤ ε := Real.rpow_le_rpow_of_nonpos h𝔟0 h𝔟𝔪 (by linarith)
  have hx0 : 0 < x := Real.rpow_pos_of_pos h𝔟0 _
  have hx32 : x ≤ 1 / 32 := by have := scalarForm_pow (by norm_num) (by positivity) h𝔟0 m4; linarith
  refine ⟨?_, ?_, ?_, hx32, h𝔪ε _ (by norm_num [dExp]), h𝔪ε _ (by norm_num [dExp]), ?_⟩
  · obtain ⟨b24, bt, bt0, bL⟩ : 𝔟 ^ (-(dExp / 24)) ≤ β ∧ tStar 𝔟 ≤ β ∧ 0 ≤ tStar 𝔟 ∧
        ∀ e : ℝ, e ≤ -1 → L ^ e ≤ β := tw_scalar_beta h𝔟 h𝔟L
    have hβ0 : 0 ≤ β := Real.rpow_nonneg h𝔟0.le _
    have h240 : 0 ≤ 𝔟 ^ (-(dExp / 24)) := Real.rpow_nonneg h𝔟0.le _
    have hinv : L⁻¹ ≤ β := by rw [← Real.rpow_neg_one]; exact bL _ le_rfl
    have hξ : 𝔟 ^ (-bjExp) ≤ β := hmono (by norm_num [bjExp, dExp])
    have hξ0 : 0 ≤ 𝔟 ^ (-bjExp) := Real.rpow_nonneg h𝔟0.le _
    have hlogb := Real.log_nonneg h𝔟.le
    have hlogm := Real.log_nonneg h𝔪
    set u : ℝ := Ab * (1 + Real.log 𝔟) with hu
    have hu1 : 1 ≤ u := by nlinarith
    have hau : Real.log 𝔪 ≤ u := by nlinarith
    have hT0 : 0 ≤ T := by positivity
    have hT : T ≤ 60 * u := by linarith
    have hT1 : T + 1 ≤ 61 * u := by linarith
    have hw1 : 1 + w ≤ (B₀ + 2) * u := by nlinarith
    have hu2 : u ≤ u ^ 2 := by nlinarith
    have hsm : (K₁ + K₂ + K₃) * (u ^ 2 * β) ≤ ε := by
      refine le_trans (le_of_eq ?_) (hM 𝔟 m1)
      rw [hu]; ring
    clear_value β ε T u
    have hu0 : 0 ≤ u := by linarith
    have hB2 : 0 ≤ B₀ + 2 := by linarith
    have hu2β : 0 ≤ u ^ 2 * β := by positivity
    have hcu : ∀ c : ℝ, 0 ≤ c → c * β * u ≤ c * (u ^ 2 * β) ∧ c * β ≤ c * (u ^ 2 * β) :=
      fun c hc => ⟨by linarith [mul_le_mul_of_nonneg_left hu2 (mul_nonneg hc hβ0)],
        by linarith [mul_le_mul_of_nonneg_left (hu1.trans hu2) (mul_nonneg hc hβ0)]⟩
    have k1 := mul_nonneg hK1 hu2β
    have k2 := mul_nonneg hK2 hu2β
    have k3 := mul_nonneg hK3 hu2β
    have hpos : ∀ e : ℝ, 0 ≤ L ^ e := fun e => Real.rpow_nonneg hL0.le _
    refine ⟨?_, ?_, ?_⟩
    · have a1 : (3 / 2 * (Cf * (1 + w) * 𝔟 ^ (-(dExp / 24))) + L ^ (-(3 : ℝ))) * T ≤
          (3 / 2 * (Cf * ((B₀ + 2) * u) * β) + β) * (60 * u) := by
        have := bL (-3) (by norm_num)
        have := hpos (-3)
        gcongr
      have a2 : (3 / 2 * tStar 𝔟 + (β + L ^ (-(4 : ℝ)))) * (T + 1) ≤
          (3 / 2 * β + (β + β)) * (61 * u) := by
        have := bL (-4) (by norm_num)
        have := hpos (-4)
        gcongr
      have a3 := (hcu (547 / 2) (by norm_num)).1
      rw [hK₁] at hsm k1
      linarith
    · have a1 : (2 * CF * (Cg * (1 + w) + 2) + 16 * CI) * β * T ≤
          (2 * CF * (Cg * ((B₀ + 2) * u) + 2 * u) + 16 * CI) * β * (60 * u) := by
        gcongr
        linarith
      have a2 : (8 * E₂ * β + 2 * L⁻¹ + 4 * 𝔟 ^ (-bjExp)) * (T + 1) ≤
          (8 * E₂ * β + 2 * β + 4 * β) * (61 * u) := by gcongr
      have a3 := (hcu (960 * CI + 61 * (8 * E₂ + 6)) (by positivity)).1
      have a4 := (hcu 1 zero_le_one).2
      rw [hK₂] at hsm k2
      linarith
    · have hL3 : L * (L ^ (-(3 : ℝ)) * T + L ^ (-(4 : ℝ))) =
          L ^ (-(2 : ℝ)) * T + L ^ (-(3 : ℝ)) := by
        have e1 : L ^ (-(2 : ℝ)) = L * L ^ (-(3 : ℝ)) := by
          rw [show (-(2 : ℝ)) = 1 + (-(3 : ℝ)) by norm_num, Real.rpow_add hL0, Real.rpow_one]
        have e2 : L ^ (-(3 : ℝ)) = L * L ^ (-(4 : ℝ)) := by
          rw [show (-(3 : ℝ)) = 1 + (-(4 : ℝ)) by norm_num, Real.rpow_add hL0, Real.rpow_one]
        rw [mul_add, ← mul_assoc, ← e1, ← e2]
      have a1 : CQ * ((Co * (1 + w) + 2) * 𝔟 ^ (-(dExp / 24))) ≤
          CQ * ((Co * ((B₀ + 2) * u) + 2) * β) := by gcongr
      have a2 : L ^ (-(2 : ℝ)) * T ≤ β * (60 * u) :=
        mul_le_mul (bL _ (by norm_num)) hT hT0 hβ0
      have a3 := bL (-3) (by norm_num)
      have a4 := (hcu (CQ * (Co * (B₀ + 2)) + 120) (by positivity)).1
      have a5 := (hcu (CQ * 2 + 4) (by positivity)).2
      rw [hL3]
      rw [hK₃] at hsm k3
      linarith
  · have e : ε = 𝔟 ^ (-(dExp / 400)) * 𝔟 ^ (-(dExp / 400)) := by
      change 𝔟 ^ (-(dExp / 200)) = _
      rw [← Real.rpow_add h𝔟0]; congr 1; ring
    have a1 := scalarForm_pow (by norm_num) (by positivity) h𝔟0 m2
    have a2 : 𝔟 ^ (-(dExp / 400)) ≤ 𝔟 ^ (-ϑ) := hmono (by linarith)
    have a3 : 0 ≤ 𝔟 ^ (-(dExp / 400)) := Real.rpow_nonneg h𝔟0.le _
    rw [e]
    clear_value x ε
    nlinarith
  · have e : ε = 𝔟 ^ (-(dExp / 200 - dExp / 10000)) * x := by
      change 𝔟 ^ (-(dExp / 200)) = _ * 𝔟 ^ (-(dExp / 10000))
      rw [← Real.rpow_add h𝔟0]; congr 1; ring
    have a1 := scalarForm_pow (by norm_num) he₀ h𝔟0 m3
    have a2 := mul_le_mul_of_nonneg_right a1 hx0.le
    rw [e]
    linarith
  · have a1 : 𝔟 ^ (-(dExp / 4)) ≤ x * x := by
      rw [← Real.rpow_add h𝔟0]
      exact hmono (by norm_num [dExp])
    have a2 := mul_le_mul_of_nonneg_left hx32 hx0.le
    linarith

set_option maxHeartbeats 1000000 in
-- the constants of the three lines, the tests and the frame share one context
/-- The scalar lines of the ordinary bounds hold on `[s₀, 60 log u]` at the frame of the warm stage
(§17.3 [sub:warm-3]). -/
theorem edgeLines_scalar (c C ϑ₁ : ℝ) (CspF : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℕ → ℝ) (hc : 0 < c)
    (hC : 0 < C) (hϑ₁ : 0 < ϑ₁) : EdgeScLine c C ϑ₁ CspF := by
  intro t2 ht2 Ab hAb t4 _ Mo B₀ DS aρ CF Cc h5 t6 ht6
  obtain ⟨hB31, hDS, haρ, -, -⟩ := h5
  have hB₀ : 0 ≤ B₀ := by linarith
  have hd : 0 < dExp := by norm_num [dExp]
  refine ⟨0, fun L₀ hL₀s Cs jmax _ _ => ⟨1, dExp / 400, one_pos, by positivity, ?_⟩⟩
  intro C' ϑ h8 t8
  obtain ⟨-, -, -, hϑ, hϑd⟩ : 0 < Cs ∧ 0 ≤ jmax ∧ 1 ≤ C' ∧ 0 < ϑ ∧ ϑ ≤ dExp / 400 := h8
  have hL₀ : 1 ≤ L₀ := by
    have h1 : 2000 * Real.log 16 ≤ t6.L₀s := ht6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have h2 : 1 / 2 ≤ Real.log 16 := by
      have := Real.log_two_gt_d9
      have := Real.log_le_log two_pos (show (2 : ℝ) ≤ 16 by norm_num)
      linarith
    linarith
  set Cp : ℝ := max 1 t2.CP with hCp
  obtain ⟨C₁, A₁, hC₁, hA₁, htele⟩ := tw_scalar_tele
  obtain ⟨D, hD, hbrk⟩ := scalarBracket_noise (4 / 3) (1 * (2 * B₀ + 64)) c C (B₀ + 1)
    (by norm_num) (by linarith) hc hC
  obtain ⟨ub, hbr⟩ := hbrk Ab B₀ le_rfl
  obtain ⟨Cf, hCf, hField⟩ := tw_scalar_field_path htele
  obtain ⟨CK, Cg, hCK, hCg, hForm⟩ := tw_scalar_form_path htele B₀ D hB₀ hD
  obtain ⟨Co, CQ, hCo, hCQ, hQ⟩ := tw_scalar_Q_path htele B₀ hB₀
  obtain ⟨M, hM⟩ := scalarForm_num hCf hCK hD hCg hCo hCQ (Nat.cast_nonneg ⌈2 * L₀⌉₊) hB₀ hAb
    hϑd
  obtain ⟨ue, henv⟩ := tw_scalar_env c C Ab B₀ aρ ϑ hc hC hAb hB₀ haρ hϑ
  obtain ⟨Ag₀, ut, htest⟩ := twScalarTests_prob c C Ab B₀ DS aρ ϑ Cp L₀ hc hC hAb hB₀ hDS.le
    haρ hϑ (le_max_left _ _) (by linarith)
  obtain ⟨us, hstart⟩ := edgeStart_state c C ϑ₁ Ab B₀ aρ t2.Ca hc hC hAb hB₀ haρ ht2.1
  set K : ℝ := 2 / c + 1 with hK
  have hK0 : 0 < K := by positivity
  refine ⟨max Ag₀ (4 * (A₁ + aρ + 40)), max (max (max ub us) (max ue ut))
    (max (max 1 M ^ Ab) (max (8000 / 3 * K ^ 18) (2 * C₁ * K ^ A₁) + 1)), ?_⟩
  intro 𝔪 γ 𝔟 h𝔪 l _ E m n Ωs _ P _ g N k hfr Fam _ ρ s₀ Λ Start
  simp only [max_le_iff] at h𝔪
  obtain ⟨⟨⟨m1, m1'⟩, m2, m3⟩, m4, m5⟩ := h𝔪
  refine ⟨_, htest _ 𝔪 γ 𝔟 l E m n Ωs P g N k (le_max_left _ _) m3 hfr t2.CP C' Cc,
    fun ℰ hℰ => ?_⟩
  intro A B cx d₀ c₀
  have hs := hℰ.1.1
  have h1c : stageCorrE (oneCell ℰ) = ℰ :=
    funext fun j => funext fun ω => stageCorrE_oneCell ℰ hs j ω
  obtain ⟨h, -, -, -⟩ := henv _ _ 𝔪 γ 𝔟 l E m n g N k m2 hfr
  obtain ⟨-, hclean, hmesh, hdiv⟩ := hfr
  obtain ⟨hγ0, hγ𝔪, h𝔟0, -, h𝔪b, -, -, hlB, -⟩ := hclean.base
  obtain ⟨hk, hkN, hk0, hsw, hlen⟩ := hdiv
  have hγ1 : γ ≤ 1 := by nlinarith [h.h𝔪]
  have h𝔪0 : 0 < 𝔪 := by linarith [h.h𝔪]
  have h𝔪1 : 1 ≤ 𝔪 := by linarith [h.h𝔪]
  have h𝔟1 := h.h𝔟
  have hInv : ∀ (H0 : Matrix (Site l) (Site l) ℂ) (ν : (Site l → ℝ) × ℝ → Site l → ℂ)
      (U : Set ((Site l → ℝ) × ℝ)) (Z : Site l → ℝ) (s : ℝ), 0 ≤ s →
      let p : (Site l → ℝ) × ℝ := (Z, s + Real.log (1 / (𝔪 * γ)))
      BranchState' H0 E (1 / 𝔪) m.im (1 * (2 * B₀ + 64)) (4 / 3) 𝔪 ν U p →
      let d := Anderson2D.Stage.baseBranch H0 E (1 / 𝔪) m.im ν p
      let ε := d.J 0 / d.m
      (∀ x, 1 / 2 ≤ d.y x ∧ d.y x ≤ 2) →
      LoewnerLe (∑ j, (noiseM (1 / 𝔪) (baseLap H0 E (1 / 𝔪) m.im ν) p j).map Complex.re *
          stepTestBound_Uref E 𝔪 γ m s *
          (noiseM (1 / 𝔪) (baseLap H0 E (1 / 𝔪) m.im ν) p j).map Complex.re)
        ((D * (ε ^ (2 / 3 : ℝ) + ε + 𝔪 ^ (-(1 / 2 : ℝ)))) • d.Lap) :=
    fun H0 ν U Z s hs' hst hy => hbr 𝔪 γ 𝔟 m1 l E m hclean H0 ν U Z s hs' hst hy
  obtain ⟨h𝔟L, -, hL4, -⟩ := tw_scalar_sizes h
  have hL1 : 1 ≤ (l : ℝ) ^ 2 := by linarith
  have hMb : M ≤ 𝔟 := (le_max_right 1 M).trans
    ((Real.rpow_le_rpow_iff (by positivity) h𝔟0.le (by linarith)).1 (m4.trans h𝔪b))
  have hlog : Real.log 𝔪 ≤ Ab * Real.log 𝔟 := by
    rw [← Real.log_rpow h𝔟0]
    exact Real.log_le_log h𝔪0 h𝔪b
  have hl0 : (0 : ℝ) < l := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne l)
  have hlogl : Real.log l ≤ (B₀ + 1) * Real.log 𝔪 := by
    rw [← Real.log_rpow h𝔪0]
    exact Real.log_le_log hl0 hlB
  obtain ⟨⟨nF, nK, nQ⟩, nΔ, nx, nx32, n19, n45, nst⟩ := hM 𝔪 𝔟 ((l : ℝ) ^ 2) (Real.log l) hMb
    h𝔟1 h𝔟L h𝔪1 h.h𝔟𝔪 hlog (Real.log_natCast_nonneg l) hlogl
  set ε : ℝ := 𝔟 ^ (-(dExp / 200)) with hε
  have hε0 : 0 ≤ ε := Real.rpow_nonneg h𝔟0.le _
  have hbig := max_le_iff.1 (show max (8000 / 3 * K ^ 18) (2 * C₁ * K ^ A₁) ≤ 𝔪 - 1 by linarith)
  have h𝔪L : 𝔪 ≤ (l : ℝ) ^ 2 := by
    have h1 : 𝔪 * 𝔪 ^ 63 ≤ (l : ℝ) ^ 2 := by
      have h2 := mul_le_mul_of_nonneg_left h.hside h𝔪0.le
      have h3 := mul_le_mul_of_nonneg_right h.hγ𝔪 (sq_nonneg (l : ℝ))
      linarith
    have h4 : (1 : ℝ) ≤ 𝔪 ^ 63 := one_le_pow₀ h𝔪1
    exact (le_mul_of_one_le_right h𝔪0.le h4).trans h1
  have hAg := le_max_right Ag₀ (4 * (A₁ + aρ + 40))
  have hsteps := fun ω => tw_scalar_steps (l := l) (Ωs := Ωs) g ω hγ0 hγ1 hL1 hK0
    (by linarith : 0 < C₁) hA₁ haρ (by linarith [hbig.1]) (by linarith [hbig.2])
    (hmesh.trans (Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)))
  intro ω j hj hst hts hjn
  have hk0n : k 0 ≤ n := (hk.monotone (Nat.zero_le N)).trans hkN
  obtain ⟨-, ⟨b, hb0, hflow⟩, hQ0, -⟩ := hstart 𝔪 γ 𝔟 m1' l E m hclean n Ωs g k hk0n hk0
    t6.aS t6.bS (CspF Ab B₀ DS aρ t6.aS t6.bS CF t8.jmax) t8.jmax (↑Fam) ω hst ℰ
  have hroot0 : (rootPath E γ ρ m g ω (k 0)).isSome :=
    ((edgeStart_node hk0n hst).1 (k 0) le_rfl).1
  have R : Tw_ScalarRun E 𝔪 γ 𝔟 ρ (𝔟 ^ (-ϑ)) (K * (l : ℝ) ^ 2) t2.CP C' Cp L₀ C₁ A₁ m g ℰ k ω
      N j :=
    { hCp := le_max_left _ _, hs := hs, hk := hk, hj := hj, hkN := hkN, hsw := hsw, hL₀ := hL₀
      hlen := hlen, hroot0 := hroot0
      htests := fun r hr => by have h2 := hts r hr; dsimp only at h2; rwa [h1c] at h2
      hjump := fun r hr => (hjn r hr).1.1, hact := fun r hr => (hjn r hr).1.2.1
      hstep := hsteps ω }
  -- the bundle at an earlier state
  have hOK : ∀ (dF : RespData l) (sF : ℝ) (d : RespData l) (s : ℝ), d.m = 𝔪 / m.im →
      ProvBundleF t2 t4 t6 t8 cx (𝔟 ^ (-ϑ)) (↑Fam) Mo d₀ c₀ m dF sF d s →
      Tw_ScalarOK E 𝔪 γ 𝔟 t2.CP C' (𝔟 ^ (-ϑ)) Cp m d s := by
    intro dF sF d s hdm hP
    exact scalarForm_ok d hdm hP.1 (le_max_right _ _)
  have hDm : ∀ i, (stageDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω i).m = 𝔪 / m.im := fun i => by
    unfold stageDataE
    split_ifs <;> simp only [clData, baseData]
  have hPm : ∀ r, (stagePreE E 𝔪 γ 𝔟 ρ m g ℰ k ω r).m = 𝔪 / m.im := fun r => by
    simp only [stagePreE, stagePreOfE, baseData]
  -- the start in the form of the lines
  have hUr : refL d₀.Lap c₀ (dExp * Real.log 𝔟) =
      offConstInv (stepTestBound_Uref (l := l) E 𝔪 γ m (gridTime g (k 0))) := by
    rw [hk0]
    exact scalarForm_refL _
  have hν0 : ∀ x, ‖(stagePreE E 𝔪 γ 𝔟 ρ m g ℰ k ω 0).ν x - m / (m.im : ℂ)‖ ≤
      𝔪 ^ (-(0.45 : ℝ)) := fun x => by
    have h3 := le_ciSup (f := fun x => ‖(stagePreE E 𝔪 γ 𝔟 ρ m g ℰ k ω 0).ν x -
      m / (m.im : ℂ)‖) (Finite.bddAbove_range _) x
    refine h3.trans (le_trans ?_ hflow.2.2.1)
    exact le_add_of_nonneg_left (add_nonneg (tsEvent_bQty_nonneg _) hb0)
  have hlo0 := hflow.2.2.2.2.2.2.1
  have hhi0 := hflow.2.2.2.2.2.2.2
  rw [show (clData (l := l) E 𝔪 γ m.im (0, 0) (fun _ => m)) = d₀ from rfl] at hlo0 hhi0
  rw [show d₀.β / d₀.m = c₀ from rfl, hUr] at hlo0 hhi0
  obtain ⟨hUT, hU0, hUP, hUdet⟩ := scalarForm_Uref (l := l) h𝔪0 hγ0 hγ1 h.hm
    (stb_time_nonneg g (k 0))
  have hUb := tw_scalar_inv_nonneg hUT hUP hUdet hU0
  have hwid := fun (a b : ℝ) (hab : a ≤ b) => stb_smul_mono hUb hab
  have hF := fun s i' (hat : Tw_ScalarAt E 𝔪 γ 𝔟 ρ (𝔟 ^ (-ϑ)) t2.CP C' Cp m g ℰ k ω j s i') =>
    hField l h R hat (fun x => (hν0 x).trans n45) h𝔟L nF
  have hK' := hForm l h R hInv hF (fun f => (hwid _ _ (by linarith) f).trans (hlo0 f))
    (fun f => (hhi0 f).trans (hwid _ _ (by linarith) f)) nK nΔ
  have hQ' := hQ l h R (hQ0.trans nst) nQ nx nx32
  have hAll : ∀ s i', Tw_ScalarAt E 𝔪 γ 𝔟 ρ (𝔟 ^ (-ϑ)) t2.CP C' Cp m g ℰ k ω j s i' →
      ScalarLines (stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω s i') d₀ c₀ (gridTime g i') m 𝔟
        (𝔟 ^ (-ϑ)) := fun s i' hat =>
    ⟨fun x => (hF s i' hat x).trans (by linarith), (hK' s i' hat).1, (hK' s i' hat).2,
      (lateSmoothSteps_opNormLe_iff (Real.rpow_nonneg h𝔟0.le _)).2 (by
        rw [← lateSmoothSteps_opNorm_eq]; exact hQ' s i' hat)⟩
  constructor
  · intro i hi hik hOrd hOrdP
    change ScalarLines (stageDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω i) d₀ c₀ (gridTime g i) m 𝔟 (𝔟 ^ (-ϑ))
    set s := Nat.findGreatest (fun s => k s ≤ i) (j + 1) with hsdef
    have hsj : s ≤ j + 1 := Nat.findGreatest_le _
    have hks : k s ≤ i := Nat.findGreatest_spec (P := fun s => k s ≤ i) (Nat.zero_le _) hi
    have hlt : i < k (s + 1) := by
      rcases hsj.lt_or_eq with h' | h'
      · by_contra hc
        exact Nat.findGreatest_is_greatest (P := fun s => k s ≤ i) (n := j + 1) (k := s + 1)
          (by omega) (by omega) (not_lt.1 hc)
      · rw [h']
        exact lt_of_le_of_lt hik (hk (Nat.lt_succ_self _))
    rw [← stageRunDataE_eq_data E 𝔪 γ 𝔟 ρ m g ℰ k hk ω s i hks hlt]
    exact hAll s i ⟨hsj, hks, hlt.le, fun h' => le_antisymm (h' ▸ hik) hks,
      fun i' h1 h2 => hOK _ _ _ _ (hDm i') (hOrd i' h1 h2),
      fun r hr => hOK _ _ _ _ (hPm r) (hOrdP r ((hk.monotone hr).trans hks))⟩
  · intro j' hj1 hj' hOrd hOrdP
    obtain ⟨r, rfl⟩ : ∃ r, j' = r + 1 := ⟨j' - 1, by omega⟩
    change ScalarLines (stagePreE E 𝔪 γ 𝔟 ρ m g ℰ k ω (r + 1)) d₀ c₀ (gridTime g (k (r + 1))) m 𝔟
      (𝔟 ^ (-ϑ))
    rw [← stageRunDataE_eq_pre]
    exact hAll r _ ⟨by omega, hk.monotone (Nat.le_succ r), le_rfl, fun h' => by omega,
      fun i' h1 h2 => hOK _ _ _ _ (hDm i') (hOrd i' h1 h2),
      fun r' hr' => hOK _ _ _ _ (hPm r') (hOrdP r' (by omega))⟩

end AndersonEdge
