module

public import Anderson2D.WarmEnd.StageDir
public import Anderson2D.WarmEnd.Join
public import Anderson2D.Source.Defs
public import Anderson2D.PathWarm.TsEventMeas
public import Anderson2D.Stage.PropAssemblyPath

/-!
# The end of the warm run

Proposition of §26 for an abstract ordinary run: the terminal source (26.1) [low:B:1].
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Warm Anderson2D.CommonJump Anderson2D.Lists Anderson2D.Return
open Anderson2D.Stage Anderson2D.Regrade

noncomputable section

namespace Anderson2D.RLists

variable {l : ℕ} [NeZero l] {kk : ℕ}

/-! ### The parameters -/

section Params

open Filter

/-- A negative power is eventually below every positive number. -/
private theorem tr_neg {a K ε : ℝ} (ha : 0 < a) (hε : 0 < ε) :
    ∀ᶠ b : ℝ in atTop, K * b ^ (-a) ≤ ε := by
  have h := (tendsto_rpow_neg_atTop ha).const_mul K
  rw [mul_zero] at h
  exact h.eventually (ge_mem_nhds hε)

/-- The parameter rows of §26: for given constants and large `𝔪` the first fourth constant and the
bound of the recurrence (26.10) [low:B:10] stay below `𝔟^α/2`, its last contribution is at most one,
the product of the norm factors is at most two and each of the two losses is at most `δ/2`. -/
private theorem tr_params {C C₂ Cin CY C₁ Ab δ r₁ b₀ : ℝ} (hC : 1 ≤ C) (hCin : 1 ≤ Cin)
    (hCY : 1 ≤ CY) (hC₁ : 1 ≤ C₁) (hAb : 1 ≤ Ab) (hδ : 0 < δ) (hr₁ : 0 < r₁) :
    ∃ 𝔪₀ : ℝ, ∀ 𝔪 𝔟 Y : ℝ, 𝔪₀ ≤ 𝔪 → 0 < 𝔟 → 𝔟 ≤ 2 * 𝔪 → 𝔪 ≤ 𝔟 ^ Ab → 0 < Y →
      Y ≤ CY * Real.log 𝔪 →
      1 ≤ Real.log 𝔪 ∧ 1 ≤ 𝔟 ∧ b₀ ≤ 𝔟 ∧ Real.log 𝔪 ≤ 𝔟 ^ (1e-8 : ℝ) ∧
      C * Real.log 𝔪 ^ 10 * 𝔟 ^ (6 * aExp) + 4 * C₂ ≤ 𝔟 ^ alExp / 2 ∧
      Real.exp (-Real.log 𝔪) * (C * Real.log 𝔪 ^ 10 * 𝔟 ^ (6 * aExp)) ≤ 1 ∧
      (∀ i : ℕ, (i : ℝ) ≤ 9 * Real.log 𝔪 → (1 + 8 * 𝔟 ^ (-alExp)) ^ i ≤ 2) ∧
      2 * (Cin * Y) ≤ 𝔪 ∧ C * (Cin * Y) / Real.log 𝔪 ^ 3 ≤ δ / 2 ∧
      (∀ i : ℕ, (i : ℝ) ≤ 9 * Real.log 𝔪 →
        i * (2 * C₁ * (2 * (Cin * Y)) * 𝔟 ^ (-(bsExp / 2))) ≤ δ / 2) ∧
      𝔪 ^ (-(1 : ℝ)) ≤ r₁ := by
  have e1 : ∀ᶠ b : ℝ in atTop, Ab * Real.log b ≤ b ^ (1e-8 : ℝ) := by
    filter_upwards [(isLittleO_log_rpow_atTop (show (0 : ℝ) < 1e-8 by norm_num)).bound
      (show 0 < Ab⁻¹ by positivity), eventually_ge_atTop (1 : ℝ)] with x hx h1
    rw [Real.norm_of_nonneg (Real.log_nonneg h1),
      Real.norm_of_nonneg (Real.rpow_nonneg (zero_le_one.trans h1) _), inv_mul_eq_div,
      le_div_iff₀ (by linarith)] at hx
    linarith
  have e2 := tr_neg (a := 8e-7) (K := C) (ε := 1 / 4) (by norm_num) (by norm_num)
  have e3 : ∀ᶠ b : ℝ in atTop, 16 * C₂ ≤ b ^ alExp :=
    (tendsto_rpow_atTop (by norm_num [alExp])).eventually_ge_atTop _
  have e4 := tr_neg (a := 9e-7) (K := 144) (ε := 1) (by norm_num) one_pos
  have e5 := tr_neg (a := 1e-6) (K := 36 * C₁ * Cin * CY) (ε := δ / 2) (by norm_num) (by positivity)
  obtain ⟨b₁, hb₁⟩ := eventually_atTop.1 (e1.and (e2.and (e3.and (e4.and
    (e5.and (eventually_ge_atTop (max 1 b₀)))))))
  have e6 : ∀ᶠ x : ℝ in atTop, 2 * Cin * CY * Real.log x ≤ x := by
    filter_upwards [Real.isLittleO_log_id_atTop.bound
      (show 0 < (2 * Cin * CY)⁻¹ by positivity), eventually_ge_atTop (1 : ℝ)] with x hx h1
    rw [Real.norm_of_nonneg (Real.log_nonneg h1), id, Real.norm_of_nonneg (by linarith),
      inv_mul_eq_div, le_div_iff₀ (by positivity)] at hx
    linarith
  have e7 : ∀ᶠ x : ℝ in atTop, max 1 (2 * C * Cin * CY / δ) ≤ Real.log x :=
    Real.tendsto_log_atTop.eventually_ge_atTop _
  obtain ⟨m₁, hm₁⟩ := eventually_atTop.1 (e6.and (e7.and
    (eventually_ge_atTop (max 1 (max (1 / r₁) ((max b₁ 1) ^ Ab))))))
  refine ⟨m₁, fun 𝔪 𝔟 Y h𝔪 h𝔟 h𝔟2 h𝔪𝔟 hY hYΛ => ?_⟩
  obtain ⟨h6, h7, h8⟩ := hm₁ 𝔪 h𝔪
  have h𝔪1 : 1 ≤ 𝔪 := (le_max_left _ _).trans h8
  have h𝔪r : 1 / r₁ ≤ 𝔪 := (le_max_left _ _).trans ((le_max_right _ _).trans h8)
  have h𝔪b : (max b₁ 1) ^ Ab ≤ 𝔪 := (le_max_right _ _).trans ((le_max_right _ _).trans h8)
  have h𝔪0 : 0 < 𝔪 := by linarith
  have hbb : max b₁ 1 ≤ 𝔟 := by
    by_contra h
    have := Real.rpow_lt_rpow h𝔟.le (not_le.1 h) (show 0 < Ab by linarith)
    linarith
  obtain ⟨h1, h2, h3, h4, h5, h9⟩ := hb₁ 𝔟 ((le_max_left _ _).trans hbb)
  have h𝔟1 : 1 ≤ 𝔟 := (le_max_left _ _).trans h9
  have hΛ1 : 1 ≤ Real.log 𝔪 := (le_max_left _ _).trans h7
  have hΛδ : 2 * C * Cin * CY / δ ≤ Real.log 𝔪 := (le_max_right _ _).trans h7
  have hΛx : Real.log 𝔪 ≤ 𝔟 ^ (1e-8 : ℝ) := by
    refine le_trans ?_ h1
    rw [← Real.log_rpow h𝔟]
    exact Real.log_le_log h𝔪0 h𝔪𝔟
  obtain ⟨Λ, hΛ⟩ : ∃ Λ, Λ = Real.log 𝔪 := ⟨_, rfl⟩
  rw [← hΛ] at h6 hΛ1 hΛδ hΛx hYΛ
  have hexp : Real.exp (-Real.log 𝔪) = 𝔪⁻¹ := by rw [Real.exp_neg, Real.exp_log h𝔪0]
  rw [hexp, ← hΛ]
  have hΛ0 : 0 < Λ := by linarith
  have hpp : ∀ s : ℝ, 0 < 𝔟 ^ s := fun s => Real.rpow_pos_of_pos h𝔟 s
  have hf : C * Λ ^ 10 * 𝔟 ^ (6 * aExp) ≤ 𝔟 ^ alExp / 4 := by
    have a1 : Λ ^ 10 ≤ 𝔟 ^ (1e-7 : ℝ) := by
      refine (pow_le_pow_left₀ hΛ0.le hΛx 10).trans_eq ?_
      rw [← Real.rpow_natCast, ← Real.rpow_mul h𝔟.le]
      norm_num
    have a2 : 𝔟 ^ (1e-7 : ℝ) * 𝔟 ^ (6 * aExp) ≤ 𝔟 ^ (-(8e-7 : ℝ)) * 𝔟 ^ alExp := by
      rw [← Real.rpow_add h𝔟, ← Real.rpow_add h𝔟]
      exact Real.rpow_le_rpow_of_exponent_le h𝔟1 (by norm_num [aExp, alExp])
    calc C * Λ ^ 10 * 𝔟 ^ (6 * aExp) ≤ C * 𝔟 ^ (1e-7 : ℝ) * 𝔟 ^ (6 * aExp) := by
          have := hpp (6 * aExp)
          gcongr
      _ = C * (𝔟 ^ (1e-7 : ℝ) * 𝔟 ^ (6 * aExp)) := by ring
      _ ≤ C * (𝔟 ^ (-(8e-7 : ℝ)) * 𝔟 ^ alExp) := mul_le_mul_of_nonneg_left a2 (by linarith)
      _ = C * 𝔟 ^ (-(8e-7 : ℝ)) * 𝔟 ^ alExp := by ring
      _ ≤ 1 / 4 * 𝔟 ^ alExp := mul_le_mul_of_nonneg_right h2 (hpp _).le
      _ = 𝔟 ^ alExp / 4 := by ring
  have hBY : Cin * Y ≤ Cin * CY * Λ := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hYΛ (by linarith)
  refine ⟨hΛ1, h𝔟1, (le_max_right _ _).trans h9, hΛx, by linarith, ?_, fun i hi => ?_, by linarith,
    ?_, fun i hi => ?_, ?_⟩
  · rw [inv_mul_le_iff₀ h𝔪0, mul_one]
    have : 𝔟 ^ alExp ≤ 𝔟 := by
      conv_rhs => rw [← Real.rpow_one 𝔟]
      exact Real.rpow_le_rpow_of_exponent_le h𝔟1 (by norm_num [alExp])
    linarith
  · have hx := hpp (-alExp)
    have a1 : Λ * 𝔟 ^ (-alExp) ≤ 𝔟 ^ (-(9e-7 : ℝ)) := by
      refine (mul_le_mul_of_nonneg_right hΛx hx.le).trans ?_
      rw [← Real.rpow_add h𝔟]
      exact Real.rpow_le_rpow_of_exponent_le h𝔟1 (by norm_num [alExp])
    have a2 : (i : ℝ) * (8 * 𝔟 ^ (-alExp)) ≤ 1 / 2 := by
      have := mul_le_mul_of_nonneg_right hi (show 0 ≤ 8 * 𝔟 ^ (-alExp) by positivity)
      linarith
    have a3 : 1 + 8 * 𝔟 ^ (-alExp) ≤ Real.exp (8 * 𝔟 ^ (-alExp)) := by
      linarith [Real.add_one_le_exp (8 * 𝔟 ^ (-alExp))]
    calc (1 + 8 * 𝔟 ^ (-alExp)) ^ i ≤ Real.exp (8 * 𝔟 ^ (-alExp)) ^ i :=
          pow_le_pow_left₀ (by positivity) a3 i
      _ = Real.exp (i * (8 * 𝔟 ^ (-alExp))) := (Real.exp_natCast_mul _ _).symm
      _ ≤ Real.exp (1 / 2) := Real.exp_le_exp.2 a2
      _ ≤ 2 := by
          have b1 := Real.add_one_le_exp (-(1 / 2) : ℝ)
          rw [Real.exp_neg, le_inv_comm₀ (by norm_num) (Real.exp_pos _)] at b1
          exact b1.trans (by norm_num)
  · rw [div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ hδ] at hΛδ
    have a1 : C * (Cin * Y) ≤ C * (Cin * CY * Λ) := mul_le_mul_of_nonneg_left hBY (by linarith)
    have a2 : 2 * C * Cin * CY * Λ ≤ Λ * δ * Λ := mul_le_mul_of_nonneg_right hΛδ hΛ0.le
    have a3 : Λ ^ 2 * δ ≤ Λ ^ 3 * δ :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hΛ1 (by norm_num)) hδ.le
    nlinarith
  · have hz := hpp (-(bsExp / 2))
    have a1 : Λ ^ 2 * 𝔟 ^ (-(bsExp / 2)) ≤ 𝔟 ^ (-(1e-6 : ℝ)) := by
      have a0 : Λ ^ 2 ≤ 𝔟 ^ (2e-8 : ℝ) := by
        refine (pow_le_pow_left₀ hΛ0.le hΛx 2).trans_eq ?_
        rw [← Real.rpow_natCast, ← Real.rpow_mul h𝔟.le]
        norm_num
      refine (mul_le_mul_of_nonneg_right a0 hz.le).trans ?_
      rw [← Real.rpow_add h𝔟]
      exact Real.rpow_le_rpow_of_exponent_le h𝔟1 (by norm_num [bsExp])
    calc (i : ℝ) * (2 * C₁ * (2 * (Cin * Y)) * 𝔟 ^ (-(bsExp / 2)))
        ≤ 9 * Λ * (2 * C₁ * (2 * (Cin * CY * Λ)) * 𝔟 ^ (-(bsExp / 2))) := by gcongr
      _ = 36 * C₁ * Cin * CY * (Λ ^ 2 * 𝔟 ^ (-(bsExp / 2))) := by ring
      _ ≤ 36 * C₁ * Cin * CY * 𝔟 ^ (-(1e-6 : ℝ)) := mul_le_mul_of_nonneg_left a1 (by positivity)
      _ ≤ δ / 2 := h5
  · rw [Real.rpow_neg h𝔪0.le, Real.rpow_one, inv_le_comm₀ h𝔪0 hr₁, ← one_div]
    exact h𝔪r

/-- The fourth constants of (26.10) [low:B:10] after the joins `j₀ + i`: the bound (26.8) [low:B:8]
at the end of a stage of length `g i`, then the factor `1.1` and the term `1` of the join. -/
def term_f (Cdir f₀ : ℝ) (g : ℕ → ℝ) : ℕ → ℝ
  | 0 => f₀
  | i + 1 => 1.1 * (Real.exp (-(g i / 2)) * term_f Cdir f₀ g i + Cdir) + 1

/-- The fourth constants are nonnegative. -/
private theorem tr_f_nonneg {Cdir f₀ : ℝ} {g : ℕ → ℝ} (hC : 0 ≤ Cdir) (hf : 0 ≤ f₀) :
    ∀ i, 0 ≤ term_f Cdir f₀ g i
  | 0 => hf
  | i + 1 => by
    have := tr_f_nonneg (g := g) hC hf i
    unfold term_f
    positivity

/-- (26.10) [low:B:10] summed over the stages. -/
private theorem tr_f_le {Cdir f₀ : ℝ} {g : ℕ → ℝ} {M : ℕ} (hC : 0 ≤ Cdir) (hf : 0 ≤ f₀)
    (hg : ∀ i < M, 1 ≤ g i) : ∀ i ≤ M, term_f Cdir f₀ g i ≤
      Real.exp (-((∑ i' ∈ Finset.range i, g i') / 3)) * f₀ + 4 * (1.1 * Cdir + 1) := by
  refine join_rec (F := term_f Cdir f₀ g) (by positivity) hg fun i hi => ?_
  have h1 := mul_le_mul_of_nonneg_right (join_rate (hg i hi)) (tr_f_nonneg (g := g) hC hf i)
  have h2 : term_f Cdir f₀ g (i + 1) =
    1.1 * (Real.exp (-(g i / 2)) * term_f Cdir f₀ g i + Cdir) + 1 := rfl
  rw [h2]
  linarith

end Params

/-! ### Borel property -/

section Meas

open Anderson2D.PathWarm

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Measurability of a product of real matrices. -/
private theorem tr_mul_meas {α β γ : Type*} [Fintype β] {A : Ω → Matrix α β ℝ}
    {B : Ω → Matrix β γ ℝ} (hA : Measurable A) (hB : Measurable B) :
    Measurable fun ω => A ω * B ω := by
  refine Measurable.of_eval_matrix _ fun x z => ?_
  simp only [Matrix.mul_apply]
  exact Finset.measurable_sum _ fun a _ => (hA.eval_matrix).mul hB.eval_matrix

/-- Measurability of the Gram. -/
private theorem tr_gram_meas {D : Ω → RespData l} {S : Ω → Matrix (Site l) (Fin kk) ℝ}
    (hG : Measurable fun ω => (D ω).G) (hS : Measurable S) :
    Measurable fun ω => srcGram (D ω) (S ω) := by
  have hT : Measurable fun ω => (S ω)ᵀ := Measurable.of_eval_matrix _ fun x z => hS.eval_matrix
  have hI : Measurable fun ω => (D ω).G.map Complex.im :=
    Measurable.of_eval_matrix _ fun x z => Complex.measurable_im.comp hG.eval_matrix
  exact tr_mul_meas (tr_mul_meas hT hI) hS

omit [NeZero l] in
/-- The functional calculus of a continuous function on real matrices is Borel. -/
private theorem tr_cfc_meas {ι : Type*} [Fintype ι] [DecidableEq ι] {f : ℝ → ℝ}
    (hf : Continuous f) : Measurable fun V : Matrix ι ι ℝ => cfc f V := by
  obtain ⟨p, hp⟩ := tsEventMeas_poly_approx hf
  have hH : MeasurableSet {V : Matrix ι ι ℝ | V.IsHermitian} :=
    (isClosed_eq (continuous_id.matrix_conjTranspose) continuous_id).measurableSet
  have : TopologicalSpace.PseudoMetrizableSpace (Matrix ι ι ℝ) :=
    inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace (ι → ι → ℝ))
  refine measurable_of_tendsto_metrizable (f := fun k V => cfc (fun t => (p k).eval t) V)
    (fun k => ?_) (tendsto_pi_nhds.2 fun V => ?_)
  · have h : (fun V : Matrix ι ι ℝ => cfc (fun t => (p k).eval t) V) =
        fun V => if V.IsHermitian then Polynomial.aeval V (p k) else 0 := by
      funext V
      split_ifs with hV
      · exact cfc_polynomial (p k) V hV
      · exact cfc_apply_of_not_predicate V hV
    rw [h]
    exact Measurable.ite hH (Polynomial.continuous_aeval _).measurable measurable_const
  · by_cases hV : V.IsHermitian
    · have e : ∀ g : ℝ → ℝ, cfc g V = (hV.eigenvectorUnitary : Matrix ι ι ℝ) *
          diagonal (fun i => g (hV.eigenvalues i)) * star (hV.eigenvectorUnitary : Matrix ι ι ℝ) :=
        fun g => by
          rw [hV.cfc_eq, IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
          rfl
      simp only [e]
      have hc : Continuous fun D : ι → ℝ =>
          (hV.eigenvectorUnitary : Matrix ι ι ℝ) * diagonal D * star (hV.eigenvectorUnitary :
            Matrix ι ι ℝ) :=
        (continuous_const.matrix_mul (continuous_id.matrix_diagonal)).matrix_mul
          continuous_const
      exact (hc.tendsto _).comp (tendsto_pi_nhds.2 fun i => hp _)
    · have h0 : ∀ g : ℝ → ℝ, cfc g V = 0 := fun g => cfc_apply_of_not_predicate V hV
      simp only [h0]
      exact tendsto_const_nhds

variable {D : Ω → RespData l} {m₀ β₀ : ℝ} {q : Ω → Src l kk}

/-- The restrictions `absCut` and `srcCut` are Borel functions of the state and the source. -/
private theorem tr_cut_meas (τ : ℝ) (hD : TsEvent_DatOK D m₀ β₀) (hq : Measurable q) :
    (Measurable fun ω => absCut τ (D ω) (q ω)) ∧ Measurable fun ω => srcCut τ (D ω) (q ω) := by
  have hy := tsEvent_y hD
  have hC : Measurable fun ω => (D ω).C := Measurable.of_eval_matrix _ (tsEvent_C hD)
  have hL : Measurable fun ω => realL (D ω) := Measurable.of_eval_matrix _ fun x z => by
    simp only [realL, of_apply]
    exact Complex.measurable_re.comp (tsEvent_inv_meas hC).eval_matrix
  have hpw : ∀ p : ℝ, Measurable fun ω => dpow p (realL (D ω)) := fun p => by
    refine (tr_cfc_meas ?_).comp hL
    exact Continuous.rpow_const (by fun_prop) fun t => Or.inl (by positivity)
  have hR : Measurable fun ω => (diagonal (jumpRinv (D ω)) * (q ω).1 :
      Matrix (Site l) (Fin kk) ℝ) := Measurable.of_eval_matrix _ fun x z => by
    simp only [diagonal_mul, jumpRinv, hD.β]
    exact (((hy x).const_mul β₀).sqrt.inv).mul hq.fst.eval_matrix
  have hRT : Measurable fun ω => (diagonal (jumpRinv (D ω)) * (q ω).1 :
      Matrix (Site l) (Fin kk) ℝ)ᵀ := Measurable.of_eval_matrix _ fun x z => hR.eval_matrix
  exact ⟨tr_mul_meas hq.snd ((srcOps_measurable (kk := kk) 0 0 τ).2.2.comp
      (tr_mul_meas (tr_mul_meas hRT (hpw 1)) hR)),
    tr_mul_meas hq.snd ((srcOps_measurable (kk := kk) 0 0 τ).2.2.comp
      (tr_mul_meas (tr_mul_meas hRT (hpw 1.02)) hR))⟩

/-- The source after a join is a Borel function of the two states and the source before it. -/
private theorem tr_join_meas (τ : ℝ) {D' : Ω → RespData l} (hD : TsEvent_DatOK D m₀ β₀)
    (hG' : Measurable fun ω => (D' ω).G) (hq : Measurable q) :
    Measurable fun ω => srcJoin τ (D ω) (D' ω) (q ω) := by
  have hP := (tr_cut_meas τ hD hq).2
  have hSP := tr_mul_meas hq.fst hP
  exact (tr_mul_meas hSP ((srcOps_measurable (kk := kk) 0 0 0).2.1.comp
    ((tr_gram_meas hG' hSP).prodMk hP))).prodMk hP

omit [NeZero l] in
/-- An inequality between functions continuous in the direction holds for all directions on a
measurable set of histories. -/
private theorem tr_forall_meas {A B : Ω → (Fin kk → ℝ) → ℝ} (hA : ∀ ω, Continuous (A ω))
    (hB : ∀ ω, Continuous (B ω)) (hA' : ∀ v, Measurable fun ω => A ω v)
    (hB' : ∀ v, Measurable fun ω => B ω v) : MeasurableSet {ω | ∀ v, A ω v ≤ B ω v} := by
  obtain ⟨R, hRc, hRd⟩ := TopologicalSpace.exists_countable_dense (Fin kk → ℝ)
  have e : {ω | ∀ v, A ω v ≤ B ω v} = ⋂ v ∈ R, {ω | A ω v ≤ B ω v} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    refine ⟨fun h v _ => h v, fun h v => ?_⟩
    have h1 : closure R ⊆ {v | A ω v ≤ B ω v} :=
      closure_minimal h (isClosed_le (hA ω) (hB ω))
    exact h1 (hRd v)
  rw [e]
  exact MeasurableSet.biInter hRc fun v _ => measurableSet_le (hA' v) (hB' v)

/-- A coordinate of `RGSv` is measurable in the history. -/
private theorem tr_vec_meas (hD : TsEvent_DatOK D m₀ β₀) (hq : Measurable q) (v : Fin kk → ℝ)
    (x : Site l) :
    Measurable fun ω => ((Rmat (D ω) * (D ω).G) *ᵥ colVec (q ω).1 v) x := by
  have hy := tsEvent_y hD
  simp only [mulVec, dotProduct, Rmat, diagonal_mul, colVec, hD.β]
  refine Finset.measurable_sum _ fun a _ => Measurable.mul (Measurable.mul ?_ hD.G.eval_matrix) ?_
  · exact Complex.measurable_ofReal.comp (((hy x).const_mul β₀).sqrt)
  · exact Complex.measurable_ofReal.comp
      (Finset.measurable_sum _ fun j _ => (hq.fst.eval_matrix).mul_const _)

/-- A coordinate of `RGSv` is continuous in the direction. -/
private theorem tr_vec_cont (d : RespData l) (S : Matrix (Site l) (Fin kk) ℝ) (x : Site l) :
    Continuous fun v : Fin kk → ℝ => ((Rmat d * d.G) *ᵥ colVec S v) x := by
  simp only [mulVec, dotProduct, colVec]
  fun_prop

omit [NeZero l] in
/-- The square norm of the projection of a direction is measurable in the history. -/
private theorem tr_proj_meas {P : Ω → Matrix (Fin kk) (Fin kk) ℝ} (hP : Measurable P)
    (v : Fin kk → ℝ) : Measurable fun ω => ∑ j, (P ω *ᵥ v) j ^ 2 := by
  simp only [mulVec, dotProduct]
  exact Finset.measurable_sum _ fun j _ =>
    (Finset.measurable_sum _ fun i _ => (hP.eval_matrix).mul_const _).pow_const 2

omit [NeZero l] in
/-- The square norm of the image of a direction is continuous. -/
private theorem tr_proj_cont {ι : Type*} [Fintype ι] (P : Matrix ι (Fin kk) ℝ) :
    Continuous fun v : Fin kk → ℝ => ∑ j, (P *ᵥ v) j ^ 2 := by
  simp only [mulVec, dotProduct]
  fun_prop

/-- The uniform fourth bound is an event of the past. -/
private theorem tr_fourth_meas (hD : TsEvent_DatOK D m₀ β₀) (hq : Measurable q) (f : ℝ) :
    MeasurableSet {ω | DirFourth (D ω) f (q ω)} := by
  refine tr_forall_meas (A := fun ω v => Fq (D ω) (colVec (q ω).1 v))
    (B := fun ω v => f * (∑ j, ((q ω).2 *ᵥ v) j ^ 2) ^ 2) (fun ω => ?_) (fun ω => ?_)
    (fun v => ?_) fun v => ?_
  · unfold Fq fourthC
    exact _root_.continuous_finsetSum _ fun x _ =>
      ((tr_vec_cont (D ω) (q ω).1 x).norm.pow 4).div_const _
  · exact ((tr_proj_cont (q ω).2).pow 2).const_mul f
  · unfold Fq fourthC
    exact Finset.measurable_sum _ fun x _ =>
      ((tr_vec_meas hD hq v x).norm.pow_const 4).div (tsEvent_mass hD x)
  · exact ((tr_proj_meas hq.snd v).pow_const 2).const_mul f

/-- The Gram line of (26.8) [low:B:8] is an event of the past. -/
private theorem tr_dev_meas (hD : TsEvent_DatOK D m₀ β₀) (hq : Measurable q) (t : ℝ) :
    MeasurableSet {ω | ∀ v : Fin kk → ℝ, |Rq (D ω) (colVec (q ω).1 v) -
      ∑ j, ((q ω).2 *ᵥ v) j ^ 2| ≤ t * ∑ j, ((q ω).2 *ᵥ v) j ^ 2} := by
  refine tr_forall_meas (A := fun ω v => |Rq (D ω) (colVec (q ω).1 v) -
    ∑ j, ((q ω).2 *ᵥ v) j ^ 2|) (B := fun ω v => t * ∑ j, ((q ω).2 *ᵥ v) j ^ 2)
    (fun ω => ?_) (fun ω => ?_) (fun v => ?_) fun v => ?_
  · unfold Rq l2sq
    exact ((_root_.continuous_finsetSum _ fun x _ => (tr_vec_cont (D ω) (q ω).1 x).norm.pow 2).sub
      (tr_proj_cont (q ω).2)).abs
  · exact (tr_proj_cont (q ω).2).const_mul t
  · unfold Rq l2sq
    exact continuous_abs.measurable.comp ((Finset.measurable_sum _ fun x _ =>
      (tr_vec_meas hD hq v x).norm.pow_const 2).sub (tr_proj_meas hq.snd v))
  · exact (tr_proj_meas hq.snd v).const_mul t

/-- The conditions on the source at the start of a stage. -/
def term_ok (𝔪 f : ℝ) (d : RespData l) (q : Src l kk) : Prop :=
  IsOrthProj q.2 ∧ q.1 * q.2 = q.1 ∧ srcGram d q.1 = q.2 ∧ DirFourth d f q ∧
    ∀ v : Fin kk → ℝ, ∑ x, (q.1 *ᵥ v) x ^ 2 ≤ 𝔪 * ∑ i, v i ^ 2

omit [NeZero l] in
/-- Equality of two measurable real matrices is an event. -/
private theorem tr_eq_meas {α β : Type*} [Countable α] [Countable β] {A B : Ω → Matrix α β ℝ}
    (hA : Measurable A) (hB : Measurable B) : MeasurableSet {ω | A ω = B ω} := by
  have e : {ω | A ω = B ω} = ⋂ x, ⋂ z, {ω | A ω x z = B ω x z} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    exact ⟨fun h x z => by rw [h], fun h => Matrix.ext h⟩
  rw [e]
  exact MeasurableSet.iInter fun x => MeasurableSet.iInter fun z =>
    measurableSet_eq_fun hA.eval_matrix hB.eval_matrix

/-- The conditions at the start of a stage are an event of the past. -/
private theorem tr_ok_meas (hD : TsEvent_DatOK D m₀ β₀) (hq : Measurable q) (𝔪 f : ℝ) :
    MeasurableSet {ω | term_ok 𝔪 f (D ω) (q ω)} := by
  have hT : Measurable fun ω => ((q ω).2)ᵀ :=
    Measurable.of_eval_matrix _ fun x z => hq.snd.eval_matrix
  have hN : MeasurableSet {ω | ∀ v : Fin kk → ℝ, ∑ x, ((q ω).1 *ᵥ v) x ^ 2 ≤
      𝔪 * ∑ i, v i ^ 2} := by
    refine tr_forall_meas (A := fun ω v => ∑ x, ((q ω).1 *ᵥ v) x ^ 2)
      (B := fun _ v => 𝔪 * ∑ i, v i ^ 2) (fun ω => tr_proj_cont (q ω).1) (fun ω => by fun_prop)
      (fun v => ?_) fun v => measurable_const
    simp only [mulVec, dotProduct]
    exact Finset.measurable_sum _ fun j _ =>
      (Finset.measurable_sum _ fun i _ => (hq.fst.eval_matrix).mul_const _).pow_const 2
  have e : {ω | term_ok 𝔪 f (D ω) (q ω)} =
      ({ω | ((q ω).2)ᵀ = (q ω).2} ∩ {ω | (q ω).2 * (q ω).2 = (q ω).2}) ∩
      ({ω | (q ω).1 * (q ω).2 = (q ω).1} ∩ ({ω | srcGram (D ω) (q ω).1 = (q ω).2} ∩
        ({ω | DirFourth (D ω) f (q ω)} ∩
          {ω | ∀ v : Fin kk → ℝ, ∑ x, ((q ω).1 *ᵥ v) x ^ 2 ≤ 𝔪 * ∑ i, v i ^ 2}))) := rfl
  rw [e]
  exact ((tr_eq_meas hT hq.snd).inter (tr_eq_meas (tr_mul_meas hq.snd hq.snd) hq.snd)).inter
    ((tr_eq_meas (tr_mul_meas hq.fst hq.snd) hq.fst).inter
      ((tr_eq_meas (tr_gram_meas hD.G hq.fst) hq.snd).inter ((tr_fourth_meas hD hq f).inter hN)))

/-- (26.8) [low:B:8] is an event of the past at the end of the stage. -/
private theorem tr_test_meas {ds : Ω → ℕ → RespData l} {r : ℕ}
    (hD : ∀ i ≤ r, ∃ m₀ β₀ : ℝ, TsEvent_DatOK (fun ω => ds ω i) m₀ β₀) (hq : Measurable q)
    (𝔟 Cdir f : ℝ) (t : ℕ → ℝ) : MeasurableSet {ω | dirTest 𝔟 Cdir f (ds ω) t (q ω) r} := by
  have e : {ω | dirTest 𝔟 Cdir f (ds ω) t (q ω) r} = ⋂ i, ⋂ (_ : i ≤ r),
      ({ω | ∀ v : Fin kk → ℝ, |Rq (ds ω i) (colVec (q ω).1 v) - ∑ j, ((q ω).2 *ᵥ v) j ^ 2| ≤
        3 * 𝔟 ^ (-alExp) * ∑ j, ((q ω).2 *ᵥ v) j ^ 2} ∩
      {ω | DirFourth (ds ω i) (Real.exp (-(t i / 2)) * f + Cdir) (q ω)}) := by
    ext ω
    simp only [dirTest, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_inter_iff]
  rw [e]
  refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun hi => ?_
  obtain ⟨m₀, β₀, h⟩ := hD i hi
  exact (tr_dev_meas h hq _).inter (tr_fourth_meas h hq _)

end Meas

/-! ### The states of the process -/

section States

open Anderson2D.PathWarm

variable {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)] {κ : Type*}
  (E 𝔪 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n) (c : StageCorr' l (GridSpace (Site l) n Ωs) κ)
  {k : ℕ → ℕ}

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The mass scale of a state is `𝔪/Y`. -/
private theorem tr_data_m (ω : GridSpace (Site l) n Ωs) (i : ℕ) :
    (stageData' E 𝔪 𝔟 ρ m g c k ω i).m = 1 / (1 / 𝔪 * m.im) := by
  unfold stageData' stageDataE
  split_ifs <;> rfl

/-- The incoming states are measurable for the past at the join. -/
private theorem tr_pre_meas (hk : Monotone k)
    (hΦ : ∀ j i, Measurable[gridPast (k j)] (fun ω => c.Φ j ω i))
    (hV : ∀ j i, Measurable[gridPast (k j)] (fun ω => c.V j ω i)) (j : ℕ) :
    ∃ m₀ β₀ : ℝ, @TsEvent_DatOK l _ _ (gridPast (k j))
      (fun ω => stagePre' E 𝔪 𝔟 ρ m g c k ω j) m₀ β₀ := by
  have hs := stageCorrE'_isSymm c
  have hm := stageCorrE'_measurable k c hΦ hV
  obtain ⟨-, h2, h3⟩ := stagePre_measurable E 𝔪 𝔟 ρ m g (oneCell (stageCorrE' c)) k hk
    (fun j _ => hm j) (fun _ _ => measurable_const) j
  simp only [← stagePreE_oneCell E 𝔪 𝔟 ρ m g (stageCorrE' c) k hs] at h2 h3
  exact ⟨1 / (1 / 𝔪 * m.im), m.im ^ 2 * remVar (1 / 𝔪) (gridTime g (k j)),
    @TsEvent_DatOK.mk l _ _ (gridPast (k j)) _ _ _ (fun _ => rfl) (fun _ => rfl) h2 h3⟩

/-- The states at the nodes are measurable for the past. -/
private theorem tr_data_meas (hk : Monotone k)
    (hΦ : ∀ j i, Measurable[gridPast (k j)] (fun ω => c.Φ j ω i))
    (hV : ∀ j i, Measurable[gridPast (k j)] (fun ω => c.V j ω i)) {i i' : ℕ} (hi : i ≤ i') :
    ∃ m₀ β₀ : ℝ, @TsEvent_DatOK l _ _ (gridPast i')
      (fun ω => stageData' E 𝔪 𝔟 ρ m g c k ω i) m₀ β₀ := by
  have hs := stageCorrE'_isSymm c
  have hm := stageCorrE'_measurable k c hΦ hV
  obtain ⟨-, h2, h3⟩ := stageData_measurable E 𝔪 𝔟 ρ m g (oneCell (stageCorrE' c)) k hk
    (fun j _ => hm j) (fun _ _ => measurable_const) i
  simp only [← stageDataE_oneCell E 𝔪 𝔟 ρ m g (stageCorrE' c) k hs] at h2 h3
  refine ⟨1 / (1 / 𝔪 * m.im), m.im ^ 2 * remVar (1 / 𝔪) (gridTime g i),
    @TsEvent_DatOK.mk l _ _ (gridPast i') _ _ _ (fun ω => tr_data_m E 𝔪 𝔟 ρ m g c ω i)
      (fun ω => ?_) (h2.mono (gridPast_mono hi) le_rfl) (h3.mono (gridPast_mono hi) le_rfl)⟩
  unfold stageData' stageDataE
  split_ifs <;> rfl

/-- The states of a stage are measurable for the past at its end. -/
private theorem tr_ds_meas (hk : StrictMono k)
    (hΦ : ∀ j i, Measurable[gridPast (k j)] (fun ω => c.Φ j ω i))
    (hV : ∀ j i, Measurable[gridPast (k j)] (fun ω => c.V j ω i)) (j i : ℕ) :
    ∃ m₀ β₀ : ℝ, @TsEvent_DatOK l _ _ (gridPast (k (j + 1)))
      (fun ω => stageDs E 𝔪 𝔟 ρ m g c k ω j i) m₀ β₀ := by
  by_cases h : i < k (j + 1) - k j
  · simp only [stageDs, h, ↓reduceIte]
    exact tr_data_meas E 𝔪 𝔟 ρ m g c hk.monotone hΦ hV (by omega)
  · simp only [stageDs, h, ↓reduceIte]
    exact tr_pre_meas E 𝔪 𝔟 ρ m g c hk.monotone hΦ hV (j + 1)

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The last state of a stage is the incoming state of the next join. -/
private theorem tr_ds_end (ω : GridSpace (Site l) n Ωs) (j : ℕ) :
    stageDs E 𝔪 𝔟 ρ m g c k ω j (k (j + 1) - k j) = stagePre' E 𝔪 𝔟 ρ m g c k ω (j + 1) := by
  simp only [stageDs, lt_irrefl, ↓reduceIte]

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The first state of a stage is the outgoing state of its join. -/
private theorem tr_ds_zero (hk : StrictMono k) (ω : GridSpace (Site l) n Ωs) (j : ℕ) :
    stageDs E 𝔪 𝔟 ρ m g c k ω j 0 = stageData' E 𝔪 𝔟 ρ m g c k ω (k j) := by
  have h : 0 < k (j + 1) - k j := by
    have := hk (Nat.lt_add_one j)
    omega
  simp only [stageDs, h, ↓reduceIte, Nat.add_zero]

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- Two families that agree at the joins `≤ j` have the same installed corrections there. -/
private theorem tr_corr_congr {c c' : StageCorr' l (GridSpace (Site l) n Ωs) κ} {j : ℕ}
    {ω : GridSpace (Site l) n Ωs}
    (h : ∀ j' ≤ j, c.cell j' = c'.cell j' ∧ c.V j' ω = c'.V j' ω ∧ c.Φ j' ω = c'.Φ j' ω) :
    ∀ j' ≤ j, stageCorrE' c j' ω = stageCorrE' c' j' ω := fun j' hj' => by
  obtain ⟨h1, h2, h3⟩ := h j' hj'
  simp only [stageCorrE', h1, h2, h3]

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The states of stage `j` read the corrections at the joins `≤ j`. -/
private theorem tr_ds_congr (hk : StrictMono k)
    {c c' : StageCorr' l (GridSpace (Site l) n Ωs) κ} {j : ℕ} {ω : GridSpace (Site l) n Ωs}
    (h : ∀ j' ≤ j, stageCorrE' c j' ω = stageCorrE' c' j' ω) :
    stageDs E 𝔪 𝔟 ρ m g c k ω j = stageDs E 𝔪 𝔟 ρ m g c' k ω j := by
  funext i
  unfold stageDs
  split_ifs with hi
  · exact prop_asm_dataE_congr E 𝔪 𝔟 ρ m g hk (by omega) h
  · exact prop_asm_preE_congr E 𝔪 𝔟 ρ m g k fun j' hj' => h j' (by omega)

end States

/-! ### The run -/

section Run

open Anderson2D.PathWarm

variable {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)] {κ : Type*}

/-- The source after the join `j₀ + i`, §26: the incoming source restricted by `absCut` at the level
`σ` after the join `j₀`, then at each join the restriction and normalization of Lemma 10
[co:source] at the level `τ`. -/
def term_src (E 𝔪 𝔟 ρ σ τ : ℝ) (m : ℂ) (g : GridNodes n) (k : ℕ → ℕ) (j₀ : ℕ)
    (Qin : StageCorr' l (GridSpace (Site l) n Ωs) κ → GridSpace (Site l) n Ωs → Src l kk)
    (c : StageCorr' l (GridSpace (Site l) n Ωs) κ) (ω : GridSpace (Site l) n Ωs) : ℕ → Src l kk
  | 0 =>
    let P := absCut σ (stageData' E 𝔪 𝔟 ρ m g c k ω (k j₀)) (Qin c ω)
    ((Qin c ω).1 * P, P)
  | i + 1 => srcJoin τ (stagePre' E 𝔪 𝔟 ρ m g c k ω (j₀ + i + 1))
      (stageData' E 𝔪 𝔟 ρ m g c k ω (k (j₀ + i + 1))) (term_src E 𝔪 𝔟 ρ σ τ m g k j₀ Qin c ω i)

/-- The test (26.8) [low:B:8] of the stages `j₀ ≤ j < N`, with the fourth constants `f`; no
condition on the other stages. -/
def term_test (E 𝔪 𝔟 ρ σ τ Cdir : ℝ) (f : ℕ → ℝ) (m : ℂ) (g : GridNodes n) (k : ℕ → ℕ) (j₀ N : ℕ)
    (Qin : StageCorr' l (GridSpace (Site l) n Ωs) κ → GridSpace (Site l) n Ωs → Src l kk)
    (c : StageCorr' l (GridSpace (Site l) n Ωs) κ) (j : ℕ) : Set (GridSpace (Site l) n Ωs) :=
  {ω | j₀ ≤ j → j < N → dirTest 𝔟 Cdir (f (j - j₀)) (stageDs E 𝔪 𝔟 ρ m g c k ω j)
    (fun i => gridTime g (k j + i) - gridTime g (k j))
    (term_src E 𝔪 𝔟 ρ σ τ m g k j₀ Qin c ω (j - j₀)) (k (j + 1) - k j)}

variable (E 𝔪 𝔟 ρ σ τ Cdir : ℝ) (f : ℕ → ℝ) (m : ℂ) (g : GridNodes n) {k : ℕ → ℕ} {j₀ : ℕ}
  {Qin : StageCorr' l (GridSpace (Site l) n Ωs) κ → GridSpace (Site l) n Ωs → Src l kk}

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The source after the join `j₀ + i` reads the corrections at the joins `≤ j₀ + i`. -/
private theorem tr_src_congr (hk : StrictMono k)
    (hQ : SrcCausal (fun c j ω => if j₀ ≤ j then Qin c ω else 0))
    {c c' : StageCorr' l (GridSpace (Site l) n Ωs) κ} {ω : GridSpace (Site l) n Ωs} (i : ℕ)
    (h : ∀ j' ≤ j₀ + i,
      c.cell j' = c'.cell j' ∧ c.V j' ω = c'.V j' ω ∧ c.Φ j' ω = c'.Φ j' ω) :
    term_src E 𝔪 𝔟 ρ σ τ m g k j₀ Qin c ω i = term_src E 𝔪 𝔟 ρ σ τ m g k j₀ Qin c' ω i := by
  have h' := tr_corr_congr h
  induction i with
  | zero =>
    have h1 := hQ c c' j₀ ω h
    simp only [le_refl, ↓reduceIte] at h1
    have h2 : stageData' E 𝔪 𝔟 ρ m g c k ω (k j₀) = stageData' E 𝔪 𝔟 ρ m g c' k ω (k j₀) :=
      prop_asm_dataE_congr E 𝔪 𝔟 ρ m g hk (hk (Nat.lt_add_one j₀)) h'
    simp only [term_src, h1, h2]
  | succ i ih =>
    have h1 : stagePre' E 𝔪 𝔟 ρ m g c k ω (j₀ + i + 1) =
        stagePre' E 𝔪 𝔟 ρ m g c' k ω (j₀ + i + 1) :=
      prop_asm_preE_congr E 𝔪 𝔟 ρ m g k fun j' hj' => h' j' (by omega)
    have h2 : stageData' E 𝔪 𝔟 ρ m g c k ω (k (j₀ + i + 1)) =
        stageData' E 𝔪 𝔟 ρ m g c' k ω (k (j₀ + i + 1)) :=
      prop_asm_dataE_congr E 𝔪 𝔟 ρ m g hk (hk (Nat.lt_add_one (j₀ + i + 1))) h'
    simp only [term_src, h1, h2, ih (fun j' hj' => h j' (by omega)) fun j' hj' => h' j' (by omega)]

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The test of stage `j` reads the corrections at the joins `≤ j`. -/
private theorem tr_test_causal (hk : StrictMono k)
    (hQ : SrcCausal (fun c j ω => if j₀ ≤ j then Qin c ω else 0)) (N : ℕ) :
    TestCausal' (term_test E 𝔪 𝔟 ρ σ τ Cdir f m g k j₀ N Qin) := by
  intro c c' j ω h
  by_cases hj : j₀ ≤ j
  · have h1 := tr_src_congr E 𝔪 𝔟 ρ σ τ m g hk hQ (c := c) (c' := c') (ω := ω) (j - j₀)
      fun j' hj' => h j' (by omega)
    have h2 := tr_ds_congr E 𝔪 𝔟 ρ m g hk (tr_corr_congr h)
    simp only [term_test, Set.mem_ofPred_eq, h1, h2]
  · simp only [term_test, Set.mem_ofPred_eq, hj, false_implies]

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The last source reads the corrections at the joins `≤ N`. -/
private theorem tr_last_causal (hk : StrictMono k)
    (hQ : SrcCausal (fun c j ω => if j₀ ≤ j then Qin c ω else 0)) {N : ℕ} (hN : j₀ ≤ N) :
    SrcCausal (fun c j ω => if N ≤ j then
      term_src E 𝔪 𝔟 ρ σ τ m g k j₀ Qin c ω (N - j₀) else 0) := by
  intro c c' j ω h
  by_cases hj : N ≤ j
  · simp only [hj, ↓reduceIte]
    exact tr_src_congr E 𝔪 𝔟 ρ σ τ m g hk hQ _ fun j' hj' => h j' (by omega)
  · simp only [hj, ↓reduceIte]

variable (c : StageCorr' l (GridSpace (Site l) n Ωs) κ)

/-- The source after the join `j₀ + i` is measurable for the past there. -/
private theorem tr_src_meas (hk : StrictMono k) (hq : Measurable[gridPast (k j₀)] (Qin c))
    (hΦ : ∀ j i, Measurable[gridPast (k j)] (fun ω => c.Φ j ω i))
    (hV : ∀ j i, Measurable[gridPast (k j)] (fun ω => c.V j ω i)) (i : ℕ) :
    Measurable[gridPast (k (j₀ + i))]
      (fun ω => term_src E 𝔪 𝔟 ρ σ τ m g k j₀ Qin c ω i) := by
  induction i with
  | zero =>
    obtain ⟨m₀, β₀, h1⟩ := tr_data_meas E 𝔪 𝔟 ρ m g c hk.monotone hΦ hV (le_refl (k j₀))
    let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast (k j₀)
    have hP := (tr_cut_meas σ h1 hq).1
    exact (tr_mul_meas hq.fst hP).prodMk hP
  | succ i ih =>
    obtain ⟨m₀, β₀, h1⟩ := tr_pre_meas E 𝔪 𝔟 ρ m g c hk.monotone hΦ hV (j₀ + i + 1)
    obtain ⟨m₁, β₁, h2⟩ := tr_data_meas E 𝔪 𝔟 ρ m g c hk.monotone hΦ hV
      (le_refl (k (j₀ + i + 1)))
    have h3 := ih.mono (gridPast_mono (hk.monotone (Nat.le_succ (j₀ + i)))) le_rfl
    let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast (k (j₀ + i + 1))
    exact tr_join_meas τ h1 h2.G h3

/-- The test of stage `j` is an event of the past at its end. -/
private theorem tr_run_test_meas (hk : StrictMono k) (hq : Measurable[gridPast (k j₀)] (Qin c))
    (hΦ : ∀ j i, Measurable[gridPast (k j)] (fun ω => c.Φ j ω i))
    (hV : ∀ j i, Measurable[gridPast (k j)] (fun ω => c.V j ω i)) (N j : ℕ) :
    MeasurableSet[gridPast (k (j + 1))] (term_test E 𝔪 𝔟 ρ σ τ Cdir f m g k j₀ N Qin c j) := by
  by_cases hj : j₀ ≤ j ∧ j < N
  · have h1 := tr_src_meas E 𝔪 𝔟 ρ σ τ m g c hk hq hΦ hV (j - j₀)
    rw [Nat.add_sub_cancel' hj.1] at h1
    have h2 := h1.mono (gridPast_mono (hk.monotone (Nat.le_succ j))) le_rfl
    have h3 := tr_ds_meas E 𝔪 𝔟 ρ m g c hk hΦ hV j
    let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast (k (j + 1))
    simp only [term_test, hj.1, hj.2, true_implies]
    exact tr_test_meas (fun i _ => h3 i) h2 _ _ _ _
  · have e : term_test E 𝔪 𝔟 ρ σ τ Cdir f m g k j₀ N Qin c j = Set.univ :=
      Set.eq_univ_of_forall fun ω h h' => absurd ⟨h, h'⟩ hj
    rw [e]
    exact @MeasurableSet.univ _ (gridPast (k (j + 1)))

end Run

/-! ### The proposition -/

section Main

/-- The end of the warm run for an abstract ordinary run, §26. -/
theorem term_run (_h : StageDirStmt) : TermRunStmt := by
  intro Cst Cin hCst hCin
  obtain ⟨Cdir, hCdir, hst⟩ := _h Cst hCst
  refine ⟨max (4 * (1.1 * Cdir + 1) + 1) (2 * Cin), le_max_of_le_right (by linarith), ?_⟩
  intro CY Ab C₁ B₀ aρ L₀ r₁ δ hCY hAb hC₁ hB₀ haρ hL₀ hr₁ hδ
  obtain ⟨Ag, m₁, hst⟩ := hst CY Ab B₀ aρ L₀ 1 hCY hAb hB₀ haρ hL₀ one_pos
  obtain ⟨C, m₂, hC, hcut⟩ := abs_cut Cst CY hCst hCY
  obtain ⟨b₀, hjoin⟩ := dir_join Cst CY C₁ hCst hCY hC₁
  obtain ⟨m₃, hpar⟩ := tr_params (C := C) (C₂ := 1.1 * Cdir + 1) (Cin := Cin) (CY := CY) (C₁ := C₁)
    (Ab := Ab) (δ := δ) (r₁ := r₁) (b₀ := b₀) hC hCin hCY hC₁ hAb hδ hr₁
  refine ⟨Ag, max m₁ (max m₂ m₃), ?_⟩
  intro 𝔪 𝔟 h𝔪 l _ E m n Ωs _ P _ g N k hfr j₀ hj₀ ht51 ht57 κ kk p Qin hkk hkk' hQin ρ
  have h𝔪1 : m₁ ≤ 𝔪 := (le_max_left _ _).trans h𝔪
  have h𝔪2 : m₂ ≤ 𝔪 := (le_max_left _ _).trans ((le_max_right _ _).trans h𝔪)
  have h𝔪3 : m₃ ≤ 𝔪 := (le_max_right _ _).trans ((le_max_right _ _).trans h𝔪)
  obtain ⟨h𝔟, h𝔟2, h𝔪𝔟, -, -, -, -, hY, hY', -, -, hdiv⟩ := id hfr
  have hY0 : 0 < m.im := lt_of_lt_of_le (by positivity) hY
  obtain ⟨hΛ, h𝔟1, hb₀, hΛ𝔟, hcap, hlast, hprod, hB𝔪, hloss₀, hloss, hr⟩ :=
    hpar 𝔪 𝔟 m.im h𝔪3 h𝔟 h𝔟2 h𝔪𝔟 hY0 hY'
  obtain ⟨hk, -, -, htN, hlen⟩ := hdiv
  have h𝔪0 : 0 < 𝔪 := by linarith
  have hkk0 : (0 : ℝ) ≤ kk := Nat.cast_nonneg _
  -- the mass scale
  have hKlo : 𝔪 / (CY * Real.log 𝔪) ≤ 1 / (1 / 𝔪 * m.im) := by
    have e : 1 / (1 / 𝔪 * m.im) = 𝔪 / m.im := by field_simp
    rw [e]
    exact div_le_div_of_nonneg_left h𝔪0.le hY0 hY'
  have hKhi : 1 / (1 / 𝔪 * m.im) ≤ CY * 𝔪 := by
    have e : 1 / (1 / 𝔪 * m.im) = 𝔪 / m.im := by field_simp
    rw [e, div_le_iff₀ hY0]
    rw [div_le_iff₀ (by linarith)] at hY
    have := mul_le_mul_of_nonneg_left hY h𝔪0.le
    linarith
  -- the number of stages
  obtain ⟨G, hG⟩ : ∃ G : ℕ → ℝ, G = fun i =>
      gridTime g (k (j₀ + i + 1)) - gridTime g (k (j₀ + i)) := ⟨_, rfl⟩
  have hG1 : ∀ i < N - j₀, 1 ≤ G i := fun i hi => by
    rw [hG]
    exact hL₀.trans (hlen (j₀ + i) (by omega)).1
  have hGsum : ∀ i, ∑ i' ∈ Finset.range i, G i' =
      gridTime g (k (j₀ + i)) - gridTime g (k j₀) := fun i => by
    rw [hG]
    exact Finset.sum_range_sub (fun i => gridTime g (k (j₀ + i))) i
  have hcount : ∀ i ≤ N - j₀, (i : ℝ) ≤ 9 * Real.log 𝔪 := fun i hi => by
    have h1 : ∑ i' ∈ Finset.range i, (1 : ℝ) ≤ ∑ i' ∈ Finset.range i, G i' :=
      Finset.sum_le_sum fun i' hi' => hG1 i' (by have := Finset.mem_range.1 hi'; omega)
    rw [hGsum, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at h1
    have h2 := gridTime_mono g (hk.monotone (show j₀ + i ≤ N by omega))
    linarith
  -- the fourth constants
  obtain ⟨f₀, hf₀⟩ : ∃ f₀, f₀ = C * Real.log 𝔪 ^ 10 * 𝔟 ^ (6 * aExp) := ⟨_, rfl⟩
  have hf₀0 : 0 ≤ f₀ := by
    rw [hf₀]
    have := Real.rpow_nonneg h𝔟.le (6 * aExp)
    positivity
  rw [← hf₀] at hcap hlast
  obtain ⟨f, hf⟩ : ∃ f, f = term_f Cdir f₀ G := ⟨_, rfl⟩
  have hf0 : ∀ i, 0 ≤ f i := fun i => hf ▸ tr_f_nonneg (by linarith) hf₀0 i
  have hfle : ∀ i ≤ N - j₀, f i ≤ Real.exp (-((∑ i' ∈ Finset.range i, G i') / 3)) * f₀ +
      4 * (1.1 * Cdir + 1) := hf ▸ tr_f_le (by linarith) hf₀0 hG1
  have hfcap : ∀ i ≤ N - j₀, f i ≤ 𝔟 ^ alExp / 2 := fun i hi => by
    refine (hfle i hi).trans (le_trans ?_ hcap)
    have h1 : 0 ≤ ∑ i' ∈ Finset.range i, G i' := by
      rw [hGsum]
      exact sub_nonneg.2 (gridTime_mono g (hk.monotone (Nat.le_add_right _ _)))
    have h2 : Real.exp (-((∑ i' ∈ Finset.range i, G i') / 3)) ≤ 1 :=
      Real.exp_le_one_iff.2 (by linarith)
    have := mul_le_mul_of_nonneg_right h2 hf₀0
    linarith
  -- the tests and the source
  refine ⟨term_test E 𝔪 𝔟 ρ (Real.log 𝔪 ^ 4) (𝔟 ^ (bsExp / 2)) Cdir f m g k j₀ N Qin,
    fun c ω => term_src E 𝔪 𝔟 ρ (Real.log 𝔪 ^ 4) (𝔟 ^ (bsExp / 2)) m g k j₀ Qin c ω (N - j₀),
    tr_test_causal E 𝔪 𝔟 ρ _ _ Cdir f m g hk hQin N,
    tr_last_causal E 𝔪 𝔟 ρ _ _ m g hk hQin hj₀, ?_⟩
  intro c hΦ hV Start Pass r₀ dim hr₀ hreach hQm hin hstate hjoinOK hrej Pass'
  obtain ⟨S, hS⟩ : ∃ S, S = fun ω i =>
    term_src E 𝔪 𝔟 ρ (Real.log 𝔪 ^ 4) (𝔟 ^ (bsExp / 2)) m g k j₀ Qin c ω i := ⟨_, rfl⟩
  have hSm : ∀ i, Measurable[gridPast (k (j₀ + i))] (fun ω => S ω i) := fun i =>
    hS ▸ tr_src_meas E 𝔪 𝔟 ρ _ _ m g c hk hQm hΦ hV i
  have hTm := tr_run_test_meas E 𝔪 𝔟 ρ (Real.log 𝔪 ^ 4) (𝔟 ^ (bsExp / 2)) Cdir f m g c hk hQm hΦ
    hV N
  -- the reached histories of the two runs
  have hsub : ∀ j, stageReached Start Pass' j ⊆ stageReached Start Pass j := by
    intro j
    induction j with
    | zero => exact subset_rfl
    | succ j ih => exact Set.inter_subset_inter ih Set.inter_subset_left
  have hreach' : ∀ j ≤ N, MeasurableSet[gridPast (k j)] (stageReached Start Pass' j) := by
    intro j
    induction j with
    | zero => exact hreach 0
    | succ j ih =>
      intro hj
      have e : stageReached Start Pass' (j + 1) = stageReached Start Pass' j ∩
          (stageReached Start Pass (j + 1) ∩ term_test E 𝔪 𝔟 ρ (Real.log 𝔪 ^ 4)
            (𝔟 ^ (bsExp / 2)) Cdir f m g k j₀ N Qin c j) := by
        ext ω
        constructor
        · rintro ⟨h1, h2, h3⟩
          exact ⟨h1, ⟨hsub j h1, h2⟩, h3⟩
        · rintro ⟨h1, ⟨-, h2⟩, h3⟩
          exact ⟨h1, h2, h3⟩
      rw [e]
      exact MeasurableSet.inter (gridPast_mono (hk.monotone (Nat.le_succ j)) _ (ih (by omega)))
        (MeasurableSet.inter (hreach (j + 1) hj) (hTm j))
  -- the norm bounds and the losses
  obtain ⟨B, hB⟩ : ∃ B : ℕ → ℝ, B = fun i =>
    Cin * m.im * (1 + 8 * 𝔟 ^ (-alExp)) ^ i := ⟨_, rfl⟩
  have hx0 : 0 < 𝔟 ^ (-alExp) := Real.rpow_pos_of_pos h𝔟 _
  have hB0 : ∀ i, 0 ≤ B i := fun i => by rw [hB]; positivity
  have hB2 : ∀ i ≤ N - j₀, B i ≤ 2 * (Cin * m.im) := fun i hi => by
    have := mul_le_mul_of_nonneg_left (hprod i (hcount i hi)) (show 0 ≤ Cin * m.im by positivity)
    rw [hB]
    linarith
  obtain ⟨w, hw⟩ : ∃ w, w = 2 * C₁ * (2 * (Cin * m.im)) * 𝔟 ^ (-(bsExp / 2)) := ⟨_, rfl⟩
  rw [← hw] at hloss
  have hz0 : 0 < 𝔟 ^ (-(bsExp / 2)) := Real.rpow_pos_of_pos h𝔟 _
  -- the source after every join
  have hgood : ∀ i, j₀ + i ≤ N → ∀ ω ∈ stageReached Start Pass' (j₀ + i),
      (i = 0 → EndState (stageData' E 𝔪 𝔟 ρ m g c k ω (k j₀)) Cst 𝔪 𝔟) →
      SrcIn (stageData' E 𝔪 𝔟 ρ m g c k ω (k (j₀ + i))) p (B i)
        (dim - C * (Cin * m.im) * kk / Real.log 𝔪 ^ 3 - i * (w * kk)) (S ω i) ∧
      DirFourth (stageData' E 𝔪 𝔟 ρ m g c k ω (k (j₀ + i))) (f i) (S ω i) := by
    intro i
    induction i with
    | zero =>
      intro _ ω hω hE
      have h1 := hcut 𝔪 𝔟 h𝔪2 h𝔟1 h𝔟2 l _ (by rw [tr_data_m]; exact hKlo)
        (by rw [tr_data_m]; exact hKhi) (hE rfl) kk p (Cin * m.im) dim (Qin c ω) (by positivity)
        (hin ω (hsub _ hω))
      rw [hB, hf, hS]
      simp only [pow_zero, mul_one, Nat.cast_zero, zero_mul, sub_zero, term_f, term_src,
        Nat.add_zero]
      rw [hf₀]
      exact h1
    | succ i ih =>
      rintro hi ω ⟨hω, hpass, htest⟩ -
      change ω ∈ stageReached Start Pass' (j₀ + i) at hω
      change ω ∈ term_test E 𝔪 𝔟 ρ (Real.log 𝔪 ^ 4) (𝔟 ^ (bsExp / 2)) Cdir f m g k j₀ N Qin c
        (j₀ + i) at htest
      have hωO : ω ∈ stageReached Start Pass (j₀ + i + 1) := ⟨hsub _ hω, hpass⟩
      have hst' := hstate (j₀ + i) (by omega) (by omega) ω hωO
      have hE0 : i = 0 → EndState (stageData' E 𝔪 𝔟 ρ m g c k ω (k j₀)) Cst 𝔪 𝔟 := by
        rintro rfl
        have h := hst' 0 (Nat.zero_le _)
        rwa [tr_ds_zero E 𝔪 𝔟 ρ m g c hk] at h
      obtain ⟨⟨h1, h2, h3, h4, h5, h6⟩, h7⟩ := ih (by omega) ω hω hE0
      have hE := hst' _ le_rfl
      have ht := htest (Nat.le_add_right _ _) (by omega) _ le_rfl
      rw [tr_ds_end] at hE
      have hkr : k (j₀ + i) + (k (j₀ + i + 1) - k (j₀ + i)) = k (j₀ + i + 1) :=
        Nat.add_sub_cancel' (hk.monotone (Nat.le_succ _))
      simp only [tr_ds_end, Nat.add_sub_cancel_left, hkr] at ht
      obtain ⟨hgr, hfo⟩ := ht
      have hGi : G i = gridTime g (k (j₀ + i + 1)) - gridTime g (k (j₀ + i)) := by rw [hG]
      rw [← hGi] at hfo
      have hSi : term_src E 𝔪 𝔟 ρ (Real.log 𝔪 ^ 4) (𝔟 ^ (bsExp / 2)) m g k j₀ Qin c ω i =
          S ω i := by
        rw [hS]
      rw [hSi] at hgr hfo
      have h8 := hjoin 𝔪 𝔟 hb₀ h𝔟2 hΛ𝔟 l (stagePre' E 𝔪 𝔟 ρ m g c k ω (j₀ + i + 1))
        (stageData' E 𝔪 𝔟 ρ m g c k ω (k (j₀ + i + 1))) hKlo hKhi hE
        (hjoinOK (j₀ + i + 1) (by omega) hi ω hωO) kk p (B i)
        (Real.exp (-(G i / 2)) * f i + Cdir) _ (S ω i) (hB0 i)
        (add_nonneg (mul_nonneg (Real.exp_pos _).le (hf0 i)) (by linarith)) h1 h2 h3 h5 h6 hgr hfo
      have hS' : S ω (i + 1) = srcJoin (𝔟 ^ (bsExp / 2))
          (stagePre' E 𝔪 𝔟 ρ m g c k ω (j₀ + i + 1))
          (stageData' E 𝔪 𝔟 ρ m g c k ω (k (j₀ + i + 1))) (S ω i) := by
        rw [hS]
        rfl
      have hf' : f (i + 1) = 1.1 * (Real.exp (-(G i / 2)) * f i + Cdir) + 1 := by
        rw [hf]
        rfl
      have hB' : B (i + 1) = B i * (1 + 8 * 𝔟 ^ (-alExp)) := by
        rw [hB]
        simp only [pow_succ]
        ring
      rw [hS', hf', hB']
      obtain ⟨⟨a1, a2, a3, a4, a5, a6⟩, a7⟩ := h8
      refine ⟨⟨a1, a2, a3, a4, a5, le_trans ?_ a6⟩, a7⟩
      have h9 : 2 * C₁ * B i * kk * 𝔟 ^ (-(bsExp / 2)) ≤ w * kk := by
        calc 2 * C₁ * B i * kk * 𝔟 ^ (-(bsExp / 2))
            ≤ 2 * C₁ * (2 * (Cin * m.im)) * kk * 𝔟 ^ (-(bsExp / 2)) := by
              have := hB2 i (by omega)
              gcongr
          _ = w * kk := by rw [hw]; ring
      push_cast
      linarith
  -- the conditions at the start of a stage
  have hok : ∀ i, j₀ + i < N → ∀ ω ∈ stageReached Start Pass' (j₀ + i), ω ∈ Pass (j₀ + i) →
      term_ok 𝔪 (f i) (stageDs E 𝔪 𝔟 ρ m g c k ω (j₀ + i) 0) (S ω i) := by
    intro i hi ω hω hp
    have hE0 : i = 0 → EndState (stageData' E 𝔪 𝔟 ρ m g c k ω (k j₀)) Cst 𝔪 𝔟 := by
      rintro rfl
      have h := hstate j₀ le_rfl hi ω ⟨hsub _ hω, hp⟩ 0 (Nat.zero_le _)
      rwa [tr_ds_zero E 𝔪 𝔟 ρ m g c hk] at h
    obtain ⟨⟨-, h2, h3, h4, h5, -⟩, h7⟩ := hgood i hi.le ω hω hE0
    rw [tr_ds_zero E 𝔪 𝔟 ρ m g c hk]
    exact ⟨h2, h3, h4, h7, fun v => (h5 v).trans (mul_le_mul_of_nonneg_right
      ((hB2 i (by omega)).trans hB𝔪) (Finset.sum_nonneg fun _ _ => sq_nonneg _))⟩
  have hj₀N : j₀ < N := by
    refine lt_of_le_of_ne hj₀ fun h => ?_
    rw [h, htN] at ht57
    linarith
  refine ⟨fun j _ => hTm j, ?_, fun j hj A hA => ?_, fun ω hω => ?_⟩
  · have h1 := hSm (N - j₀)
    rw [Nat.add_sub_cancel' hj₀, hS] at h1
    exact h1
  · -- the rejection
    have hH := hreach' j hj.le
    have hold : gridMeasure P ((A ∩ stageReached Start Pass' j) ∩ stageRej Start Pass j) ≤
        ENNReal.ofReal r₀ * gridMeasure P A :=
      (hrej j hj _ (MeasurableSet.inter hA hH)).trans
        (mul_le_mul_right (measure_mono Set.inter_subset_left) _)
    by_cases hj0 : j₀ ≤ j
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hj0
      obtain ⟨H, hHdef⟩ : ∃ H, H = stageReached Start Pass' (j₀ + i) ∩
          {ω | term_ok 𝔪 (f i) (stageDs E 𝔪 𝔟 ρ m g c k ω (j₀ + i) 0) (S ω i)} := ⟨_, rfl⟩
      have hHm : MeasurableSet[gridPast (k (j₀ + i))] H := by
        rw [hHdef]
        refine MeasurableSet.inter hH ?_
        simp only [tr_ds_zero E 𝔪 𝔟 ρ m g c hk]
        obtain ⟨m₀, β₀, h1⟩ := tr_data_meas E 𝔪 𝔟 ρ m g c hk.monotone hΦ hV (le_refl (k (j₀ + i)))
        exact @tr_ok_meas l _ kk _ (gridPast (k (j₀ + i))) _ m₀ β₀ _ h1 (hSm i) 𝔪 (f i)
      have hest := hst 𝔪 𝔟 h𝔪1 l E m n Ωs P g N k hfr κ c hΦ hV kk (j₀ + i) (fun ω => S ω i) (f i)
        H hkk hkk' hj (hSm i) (hf0 i) (hfcap i (by omega)) hHm (fun ω hω => by
          rw [hHdef] at hω
          exact hω.2) A hA
      have hcov : A ∩ stageRej Start Pass' (j₀ + i) ⊆
          ((A ∩ stageReached Start Pass' (j₀ + i)) ∩ stageRej Start Pass (j₀ + i)) ∪
          (A ∩ (H ∩ {ω | (∀ i' ≤ k (j₀ + i + 1) - k (j₀ + i),
            EndState (stageDs E 𝔪 𝔟 ρ m g c k ω (j₀ + i) i') Cst 𝔪 𝔟) ∧
            ¬ dirTest 𝔟 Cdir (f i) (stageDs E 𝔪 𝔟 ρ m g c k ω (j₀ + i))
              (fun i' => gridTime g (k (j₀ + i) + i') - gridTime g (k (j₀ + i))) (S ω i)
              (k (j₀ + i + 1) - k (j₀ + i))})) := by
        rintro ω ⟨hωA, hωR, hωP⟩
        by_cases hp : ω ∈ Pass (j₀ + i)
        · refine Or.inr ⟨hωA, ?_, hstate (j₀ + i) hj0 hj ω ⟨hsub _ hωR, hp⟩, fun ht => ?_⟩
          · rw [hHdef]
            exact ⟨hωR, hok i hj ω hωR hp⟩
          · refine hωP ⟨hp, fun _ _ => ?_⟩
            rw [Nat.add_sub_cancel_left]
            rw [hS] at ht
            exact ht
        · exact Or.inl ⟨⟨hωA, hωR⟩, hsub _ hωR, hp⟩
      calc gridMeasure P (A ∩ stageRej Start Pass' (j₀ + i)) ≤ _ := measure_mono hcov
        _ ≤ _ := measure_union_le _ _
        _ ≤ ENNReal.ofReal r₀ * gridMeasure P A + ENNReal.ofReal r₁ * gridMeasure P A :=
            add_le_add hold (hest.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal hr) _))
        _ = ENNReal.ofReal (r₀ + r₁) * gridMeasure P A := by
            rw [← add_mul, ENNReal.ofReal_add hr₀ hr₁.le]
    · have hcov : A ∩ stageRej Start Pass' j ⊆
          (A ∩ stageReached Start Pass' j) ∩ stageRej Start Pass j := by
        rintro ω ⟨hωA, hωR, hωP⟩
        exact ⟨⟨hωA, hωR⟩, hsub j hωR, fun hp => hωP ⟨hp, fun h => absurd h hj0⟩⟩
      exact ((measure_mono hcov).trans hold).trans
        (mul_le_mul_left (ENNReal.ofReal_le_ofReal (by linarith)) _)
  · -- the source after the last correction
    obtain ⟨M, hM⟩ := Nat.exists_eq_add_of_le hj₀
    have hMN : N - j₀ = M := by omega
    have hω' : ω ∈ stageReached Start Pass' (j₀ + M) := hM ▸ hω
    obtain ⟨⟨h1, h2, h3, h4, h5, h6⟩, h7⟩ := hgood M hM.ge ω hω' fun h => absurd h (by omega)
    rw [← hM] at h4 h7
    have hSM : term_src E 𝔪 𝔟 ρ (Real.log 𝔪 ^ 4) (𝔟 ^ (bsExp / 2)) m g k j₀ Qin c ω (N - j₀) =
        S ω M := by rw [hS, hMN]
    change WarmEnd _ p _ m.im _ (term_src E 𝔪 𝔟 ρ (Real.log 𝔪 ^ 4) (𝔟 ^ (bsExp / 2)) m g k j₀ Qin c
      ω (N - j₀))
    rw [hSM]
    obtain ⟨Cw, hCw⟩ : ∃ Cw, Cw = max (4 * (1.1 * Cdir + 1) + 1) (2 * Cin) := ⟨_, rfl⟩
    rw [← hCw]
    have hCw1 : 4 * (1.1 * Cdir + 1) + 1 ≤ Cw := hCw ▸ le_max_left _ _
    have hCw2 : 2 * Cin ≤ Cw := hCw ▸ le_max_right _ _
    have hle : M ≤ N - j₀ := hMN.ge
    refine ⟨⟨h1, h2, h3, h4, fun v => (h5 v).trans (mul_le_mul_of_nonneg_right ?_
      (Finset.sum_nonneg fun _ _ => sq_nonneg _)), le_trans ?_ h6⟩, fun v => (h7 v).trans
      (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))⟩
    · refine (hB2 M hle).trans ?_
      have h8 : 2 * Cin ≤ Cw ^ 2 := by nlinarith
      have := mul_le_mul_of_nonneg_right h8 hY0.le
      linarith
    · have h8 := mul_le_mul_of_nonneg_right (hloss M (hcount M hle)) hkk0
      have h9 := mul_le_mul_of_nonneg_right hloss₀ hkk0
      have e : C * (Cin * m.im) * kk / Real.log 𝔪 ^ 3 =
        C * (Cin * m.im) / Real.log 𝔪 ^ 3 * kk := by ring
      rw [e]
      linarith
    · refine ((hfle M hle).trans ?_).trans hCw1
      have h8 : Real.exp (-((∑ i' ∈ Finset.range M, G i') / 3)) ≤
          Real.exp (-Real.log 𝔪) := by
        rw [hGsum, ← hM, htN]
        exact Real.exp_le_exp.2 (by linarith)
      have := mul_le_mul_of_nonneg_right h8 hf₀0
      linarith

end Main

end Anderson2D.RLists
