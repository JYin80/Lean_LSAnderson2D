module

public import Anderson2D.Native.Root
public import Anderson2D.Flow.ContinuationLow
public import Anderson2D.Sampling.SpecAvg

/-!
# The terminal bound (40.18)

The scattering average of the experiment at a deterministic exposure time `u` is at most
`12(e^{-u} + τ)`, for large `M`, uniformly in the side and the other parameters.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory Complex
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Probe Anderson2D.Warm
open Anderson2D.Sampling Anderson2D.Transmission Anderson2D.Variation Anderson2D.Sharp
open Anderson2D.Boundary Anderson2D.Native

noncomputable section

namespace Anderson2D.Native

open Anderson2D.Spatial

/-! ### The Ward identity at height zero -/

/-- The real hopping matrix of the torus is symmetric. -/
private theorem hg_hop_transpose (L : ℕ) [NeZero L] :
    ((hopping L).map Complex.re)ᵀ = (hopping L).map Complex.re := by
  ext x y
  have h₁ : ∀ e : Site L, (x = y + e) ↔ (y = x - e) := fun e => by
    constructor <;> rintro rfl <;> abel
  have h₂ : ∀ e : Site L, (x = y - e) ↔ (y = x + e) := fun e => by
    constructor <;> rintro rfl <;> abel
  simp only [Matrix.transpose_apply, Matrix.map_apply, hopping, Matrix.of_apply, h₁, h₂]
  ring_nf

/-- `Adj + diag v` is symmetric. -/
private theorem hg_ham_transpose {L : ℕ} [NeZero L] (v : Site L → ℝ) :
    ((hopping L).map Complex.re + Matrix.diagonal v)ᵀ =
      (hopping L).map Complex.re + Matrix.diagonal v := by
  rw [Matrix.transpose_add, hg_hop_transpose, Matrix.diagonal_transpose]

/-- The Ward identity at height `0` (§40, proof of (40.18) [eq:HG1]): for real symmetric `Ĥ` and
`a ≥ 0`, `α_x = 4 a_x (Im G_0)_{xx}`; both sides vanish when `Ĥ − E − iD` is singular. -/
private theorem hg_alpha_eq {L : ℕ} [NeZero L] {H : Matrix (Site L) (Site L) ℝ} (hH : Hᵀ = H)
    {a : Site L → ℝ} (ha : ∀ x, 0 ≤ a x) (E : ℝ) (x : Site L) :
    scatAlpha (scatMatrix H a E 0) x = 4 * a x * (scatResolvent H a E 0 x x).im := by
  by_cases hU : IsUnit (scatArg H a E 0).det
  · rw [scatAlpha_eq (scatMatrix_mem_unitaryGroup hH ha E hU) x]
    simp only [scatMatrix, add_sub_cancel_left, Matrix.smul_apply, Matrix.mul_diagonal,
      Matrix.diagonal_mul, smul_eq_mul]
    have hs : Real.sqrt (a x) * Real.sqrt (a x) = a x := Real.mul_self_sqrt (ha x)
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat]
    ring_nf
    rw [sq, hs]
    ring
  · have hG : scatResolvent H a E 0 = 0 := by
      rw [scatResolvent_eq]
      exact Matrix.nonsing_inv_apply_not_isUnit _ hU
    simp [scatAlpha, scatW, scatMatrix, hG]

/-! ### Measure-theoretic facts -/

/-- `ofReal ∫ f ≤ ∫⁻ ofReal f` for `f ≥ 0` (the Bochner integral of a non-integrable function
is `0`). -/
private theorem hg_ofReal_integral_le {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (f : X → ℝ) (hf : ∀ x, 0 ≤ f x) :
    ENNReal.ofReal (∫ x, f x ∂μ) ≤ ∫⁻ x, ENNReal.ofReal (f x) ∂μ := by
  by_cases hi : Integrable f μ
  · rw [ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall hf)]
  · rw [integral_undef hi, ENNReal.ofReal_zero]
    exact zero_le

/-- Domination at `x` survives a translation of the potential by a vector drawn with the other
data. -/
private theorem hg_siteDom_shift {ι α : Type*} [DecidableEq ι] [MeasurableSpace α]
    {μ : Measure ((ι → ℝ) × α)} {M K : ℝ} {x : ι} (h : SiteDominated μ M K x)
    (f : α → ι → ℝ) (hf : Measurable f) :
    SiteDominated (μ.map fun w => (w.1 + f w.2, w.2)) M K x := by
  obtain ⟨ν, hfin, hmass, hle⟩ := h
  set g := gaussianReal 0 (Real.toNNReal M⁻¹) with hg
  have hU : Measurable fun p : (((ι → ℝ) × α) × ℝ) × ℝ =>
      (Function.update p.1.1.1 x (p.2 + p.1.2), p.1.1.2) := by
    refine Measurable.prodMk ?_ (measurable_snd.comp (measurable_fst.comp measurable_fst))
    refine Measurable.of_eval fun z => ?_
    by_cases hz : z = x
    · subst hz
      simp only [Function.update_self]
      exact measurable_snd.add (measurable_snd.comp measurable_fst)
    · simp only [Function.update_of_ne hz]
      exact (measurable_pi_apply z).comp (measurable_fst.comp (measurable_fst.comp measurable_fst))
  have hT : Measurable fun w : (ι → ℝ) × α => (w.1 + f w.2, w.2) :=
    (measurable_fst.add (hf.comp measurable_snd)).prodMk measurable_snd
  have hΦ : Measurable fun q : ((ι → ℝ) × α) × ℝ =>
      ((q.1.1 + f q.1.2, q.1.2), q.2 + f q.1.2 x) :=
    (((measurable_fst.comp measurable_fst).add
      (hf.comp (measurable_snd.comp measurable_fst))).prodMk
      (measurable_snd.comp measurable_fst)).prodMk
      (measurable_snd.add
        ((measurable_pi_apply x).comp (hf.comp (measurable_snd.comp measurable_fst))))
  refine ⟨ν.map fun q => ((q.1.1 + f q.1.2, q.1.2), q.2 + f q.1.2 x), inferInstance, ?_, ?_⟩
  · rw [Measure.map_apply hΦ MeasurableSet.univ, Set.preimage_univ]
    exact hmass
  · have hprod := Measure.map_prod_map ν g hΦ measurable_id
    rw [Measure.map_id] at hprod
    rw [hprod, Measure.map_map hU (hΦ.prodMap measurable_id)]
    calc μ.map (fun w => (w.1 + f w.2, w.2))
        ≤ ((ν.prod g).map fun p => (Function.update p.1.1.1 x (p.2 + p.1.2), p.1.1.2)).map
            (fun w => (w.1 + f w.2, w.2)) := Measure.map_mono hle hT
      _ = _ := by
          rw [Measure.map_map hT hU]
          congr 1
          funext p
          refine Prod.ext (funext fun z => ?_) rfl
          by_cases hz : z = x
          · subst hz
            simp only [Function.comp_apply, Prod.map_fst, Prod.map_snd, id, Pi.add_apply,
              Function.update_self]
            ring
          · simp only [Function.comp_apply, Prod.map_fst, Prod.map_snd, id, Pi.add_apply,
              Function.update_of_ne hz]

/-- The determinant of a measurably varying matrix is measurable. -/
private theorem hg_meas_det {α n : Type*} [MeasurableSpace α] [Fintype n] [DecidableEq n]
    {A : α → Matrix n n ℂ} (hA : ∀ i j, Measurable fun a => A a i j) :
    Measurable fun a => (A a).det := by
  simp_rw [Matrix.det_apply']
  exact Finset.measurable_sum _ fun σ _ =>
    (Finset.measurable_prod _ fun i _ => hA _ _).const_mul _

/-- The entries of the inverse of a measurably varying matrix are measurable. -/
private theorem hg_meas_inv {α n : Type*} [MeasurableSpace α] [Fintype n] [DecidableEq n]
    {A : α → Matrix n n ℂ} (hA : ∀ i j, Measurable fun a => A a i j) (i j : n) :
    Measurable fun a => (A a)⁻¹ i j := by
  simp_rw [Matrix.inv_def, Matrix.smul_apply, Matrix.adjugate_apply, Ring.inverse_eq_inv',
    smul_eq_mul]
  refine (hg_meas_det hA).inv.mul (hg_meas_det fun k l => ?_)
  simp only [Matrix.updateRow_apply]
  by_cases h : k = j
  · simp only [h, ite_true]; exact measurable_const
  · simp only [h, ite_false]; exact hA _ _

/-- `(Im G_0)_{xx}` of `Adj + diag v` with damping `max(a_i c_i, 0)` is measurable in `(v, a)`. -/
private theorem hg_meas_im {L : ℕ} [NeZero L] (c : Site L → ℝ) (E : ℝ) (x : Site L) :
    Measurable fun p : (Site L → ℝ) × (Site L → ℝ) => ENNReal.ofReal
      ((scatResolvent ((hopping L).map Complex.re + Matrix.diagonal p.1)
        (fun i => max (p.2 i * c i) 0) E 0 x x).im) := by
  refine ENNReal.measurable_ofReal.comp (Complex.measurable_im.comp ?_)
  refine hg_meas_inv (fun i j => ?_) x x
  simp only [Matrix.sub_apply, Matrix.map_apply, Matrix.add_apply,
    Matrix.diagonal_apply, Matrix.smul_apply, Matrix.one_apply]
  split_ifs <;> fun_prop

/-- `2 √(π M / 2) ≤ 3 √M`. -/
private theorem hg_const {M : ℝ} (hM : 0 < M) :
    2 * Real.sqrt (Real.pi * M / 2) ≤ 3 * Real.sqrt M := by
  have h1 : 0 ≤ Real.pi * M / 2 := by positivity
  have hs1 := Real.sq_sqrt h1
  have hs2 := Real.sq_sqrt hM.le
  have := Real.pi_le_four
  nlinarith [Real.sqrt_nonneg (Real.pi * M / 2), Real.sqrt_nonneg M]

/-! ### The exposed law at time zero -/

/-- The cells with their statuses at the status law `δ_(1,0)` are σ-finite. -/
private theorem hg_cellState_sigmaFinite (χ : ℝ → ℝ) (M D₁ D₂ Db : ℝ)
    (cc : CellChoice (cellSide M)) :
    SigmaFinite (cellStateLaw (stdCellLaw χ M D₁ D₂ Db cc) (Measure.dirac ((1 : ℝ), (0 : ℝ)))) := by
  have : SigmaFinite (stdCellLaw χ M D₁ D₂ Db cc) := by
    unfold stdCellLaw cellLaw; infer_instance
  unfold cellStateLaw; infer_instance

/-- The exposed law at time zero is s-finite. -/
private theorem hg_law_sFinite (χ : ℝ → ℝ) (M D₁ D₂ Db : ℝ) (cc : CellChoice (cellSide M))
    (L : ℕ) [NeZero L] (c₀ : Site L) :
    SFinite (stdExposed χ M D₁ D₂ Db cc L c₀ fun _ => Measure.dirac ((1 : ℝ), (0 : ℝ))) := by
  have := hg_cellState_sigmaFinite χ M D₁ D₂ Db cc
  unfold stdExposed exposedLaw; infer_instance

/-- Under the exposed law at time zero every strength lies in `[0, σ]`: `σ` at a marked
candidate, `0` elsewhere (Lemma 24 [ph:law]). -/
private theorem hg_law_strength (χ : ℝ → ℝ) (M D₁ D₂ Db : ℝ) (cc : CellChoice (cellSide M))
    (L : ℕ) [NeZero L] (c₀ : Site L) :
    ∀ᵐ w ∂(stdExposed χ M D₁ D₂ Db cc L c₀ fun _ => Measure.dirac ((1 : ℝ), (0 : ℝ))),
      ∀ z, 0 ≤ w.2 z ∧ w.2 z ≤ markProb M := by
  have hσ : 0 ≤ markProb M := (Real.exp_pos _).le
  have := hg_cellState_sigmaFinite χ M D₁ D₂ Db cc
  have hS : MeasurableSet {w : (Site L → ℝ) × (Site L → ℝ) |
      ∀ z, 0 ≤ w.2 z ∧ w.2 z ≤ markProb M} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun z =>
      (measurableSet_le measurable_const ((measurable_pi_apply z).comp measurable_snd)).inter
        (measurableSet_le ((measurable_pi_apply z).comp measurable_snd) measurable_const)
  have hmeas := exposedMap_measurable L (cellSide M) (candPeriod M) c₀ (markProb M)
  unfold stdExposed exposedLaw
  rw [ae_map_iff hmeas.aemeasurable hS]
  refine (Measure.ae_prod_iff_ae_ae (hmeas hS)).2 ?_
  have hq1 : MeasurableSet {q : (Bool × CellCoord (cellSide M)) × (ℝ × ℝ) |
      0 ≤ q.2.1 ∧ q.2.1 ≤ 1} :=
    (measurableSet_le measurable_const (measurable_fst.comp measurable_snd)).inter
      (measurableSet_le (measurable_fst.comp measurable_snd) measurable_const)
  have hq : ∀ᵐ q ∂cellStateLaw (stdCellLaw χ M D₁ D₂ Db cc) (Measure.dirac ((1 : ℝ), (0 : ℝ))),
      0 ≤ q.2.1 ∧ q.2.1 ≤ 1 := by
    unfold cellStateLaw
    rw [ae_add_measure_iff, Measure.ae_prod_iff_ae_ae hq1, Measure.ae_prod_iff_ae_ae hq1]
    refine ⟨Filter.Eventually.of_forall fun _ => ?_, Filter.Eventually.of_forall fun _ => ?_⟩
    · rw [ae_dirac_eq]; exact Filter.eventually_pure.2 ⟨zero_le_one, le_rfl⟩
    · rw [ae_dirac_eq]; exact Filter.eventually_pure.2 ⟨le_rfl, zero_le_one⟩
  have hξ : ∀ᵐ ξ ∂(Measure.pi fun _ : candSet L (candPeriod M) c₀ =>
      cellStateLaw (stdCellLaw χ M D₁ D₂ Db cc) (Measure.dirac ((1 : ℝ), (0 : ℝ)))),
      ∀ c, 0 ≤ (ξ c).2.1 ∧ (ξ c).2.1 ≤ 1 :=
    ae_all_iff.2 fun c => (Measure.tendsto_eval_ae_ae (μ := fun _ : candSet L (candPeriod M) c₀ =>
      cellStateLaw (stdCellLaw χ M D₁ D₂ Db cc) (Measure.dirac ((1 : ℝ), (0 : ℝ))))
        (i := c)).eventually hq
  filter_upwards [hξ] with ξ hξ
  refine Filter.Eventually.of_forall fun W z => ?_
  simp only [exposedMap]
  split_ifs with h1 h2
  · obtain ⟨h0, h1'⟩ := hξ ⟨z, h1⟩
    exact ⟨mul_nonneg hσ h0, by nlinarith⟩
  · exact ⟨le_rfl, hσ⟩
  · exact ⟨le_rfl, hσ⟩

/-! ### The clock average -/

/-- `Σ_x t_x = N² (τ + (1 − τ)(m − |A|)/m)` for the closed set `A` of the `m = N² n_cp` copy
labels. -/
private theorem hg_sum_copyT (e : Experiment) (hncp : 0 < e.ncp) (A : Finset (Fin e.m)) :
    ∑ x, copyT e.τ (e.closed A) x =
      (e.N : ℝ) ^ 2 * (e.τ + (1 - e.τ) / e.m * ((e.m : ℝ) - A.card)) := by
  have hm : e.m = e.N * e.N * e.ncp := by
    simp [Experiment.m, Experiment.Lab, Fintype.card_prod, ZMod.card]
  have hcount : ∑ x, (openCount (e.closed A) x : ℝ) = (e.m : ℝ) - A.card := by
    have h1 : ∑ x, openCount (e.closed A) x = ((e.closed A)ᶜ).card := by
      simp only [openCount, Finset.card_filter]
      rw [← Fintype.sum_prod_type' (f := fun x k => if (x, k) ∉ e.closed A then 1 else 0),
        ← Finset.card_filter]
      congr 1
      ext p
      simp
    have h2 : (e.closed A).card = A.card := Finset.card_map _
    have hle : A.card ≤ e.m := by
      simpa using Finset.card_le_univ A
    rw [← Nat.cast_sum, h1, Finset.card_compl, h2, Nat.cast_sub hle]
  simp only [copyT, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Finset.mul_sum, hcount]
  have hN : (Fintype.card (Site e.N) : ℝ) = (e.N : ℝ) ^ 2 := by
    simp [Fintype.card_prod, ZMod.card, sq]
  have hmR : (e.m : ℝ) = (e.N : ℝ) ^ 2 * e.ncp := by rw [hm]; push_cast; ring
  rw [hN, copyBeta, hmR]
  have hn : (e.ncp : ℝ) ≠ 0 := by exact_mod_cast hncp.ne'
  have hN0 : (e.N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne e.N
  field_simp

/-- `σ √M ≤ 1` for `M ≥ 1`: `σ = e^{−P}` with `P = M^{1 − 5·10⁻⁹} ≥ √M` (37.1) [ph:scales]. -/
private theorem hg_sigma_sqrt {M : ℝ} (hM : 1 ≤ M) : markProb M * Real.sqrt M ≤ 1 := by
  have hM0 : 0 < M := by linarith
  have hP : Real.sqrt M ≤ transP M := by
    rw [transP_eq_rpow hM0, Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hM (by norm_num)
  have h1 : Real.sqrt M ≤ Real.exp (Real.sqrt M) := by
    linarith [Real.add_one_le_exp (Real.sqrt M)]
  unfold markProb
  calc Real.exp (-transP M) * Real.sqrt M ≤ Real.exp (-Real.sqrt M) * Real.exp (Real.sqrt M) := by
        gcongr
    _ = 1 := by rw [← Real.exp_add]; simp

/-- `ofReal (4 d g) ≤ ofReal (4 s) ofReal g` for `0 ≤ d ≤ s`. -/
private theorem hg_ofReal_le {d s g : ℝ} (hd : 0 ≤ d) (hds : d ≤ s) :
    ENNReal.ofReal (4 * d * g) ≤ ENNReal.ofReal (4 * s) * ENNReal.ofReal g := by
  rcases le_or_gt 0 g with hg | hg
  · rw [← ENNReal.ofReal_mul (by linarith)]
    exact ENNReal.ofReal_le_ofReal (by nlinarith)
  · rw [ENNReal.ofReal_of_nonpos (by nlinarith)]
    exact zero_le

/-- `α_x ≥ 0`. -/
private theorem hg_alpha_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Matrix ι ι ℂ)
    (x : ι) : 0 ≤ scatAlpha S x :=
  Finset.sum_nonneg fun j _ => by unfold scatW; positivity

/-- Tonelli with a bound in the second variable: if `∫⁻ F(·, y) dμ ≤ C` for every `y` and
`ν(univ) ≤ 1`, then `∫⁻∫⁻ F dν dμ ≤ C`. -/
private theorem hg_swap_le {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [SFinite μ] [SFinite ν] {F : X × Y → ENNReal}
    (hF : Measurable F) {C : ENNReal} (hν : ν Set.univ ≤ 1) (h : ∀ y, ∫⁻ w, F (w, y) ∂μ ≤ C) :
    ∫⁻ w, ∫⁻ y, F (w, y) ∂ν ∂μ ≤ C := by
  rw [lintegral_lintegral_swap (f := fun w y => F (w, y)) hF.aemeasurable]
  calc ∫⁻ y, ∫⁻ w, F (w, y) ∂μ ∂ν ≤ ∫⁻ _y, C ∂ν := lintegral_mono h
    _ = C * ν Set.univ := lintegral_const _
    _ ≤ C * 1 := by gcongr
    _ = C := mul_one _

/-! ### The terminal bound -/

/-- The terminal bound for one experiment (§40, proof of (40.18) [eq:HG1]): if the time-zero law
is dominated with mass `2` at every site and its strengths lie in `[0, σ]`, then
`E Σ_x α_x(u) ≤ 12 σ √M N² (τ + (1 − τ) e^{−u})`. -/
private theorem hg_mean_le (e : Experiment) (hM : 0 < e.M)
    (hdom : ∀ x, SiteDominated e.law e.M 2 x)
    (hgood : ∀ᵐ w ∂e.law, ∀ z, 0 ≤ w.2 z ∧ w.2 z ≤ markProb e.M) [SFinite e.law]
    (hncp : 0 < e.ncp) (hτ0 : 0 < e.τ) (hτ1 : e.τ ≤ 1) {u : ℝ} (hu : 0 ≤ u) :
    e.mean (fun w A y => ∑ x, scatAlpha (e.state w A y) x) u ≤
      12 * (markProb e.M * Real.sqrt e.M) *
        ((e.N : ℝ) ^ 2 * (e.τ + (1 - e.τ) * Real.exp (-u))) := by
  have hσ : 0 ≤ markProb e.M := (Real.exp_pos _).le
  -- the shift vector, the relative strengths and the integrand of the Poisson bound
  obtain ⟨sh, hsh⟩ : ∃ sh : Finset (Fin e.m) → (Site e.N → ℝ) → (Fin e.m → ℝ) → Site e.N → ℝ,
      sh = fun A a y x => ∑ k, if (x, k) ∈ e.closed A then a x * (y ∘ e.lab) (x, k) else 0 :=
    ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t : Finset (Fin e.m) → Site e.N → ℝ,
      t = fun A x => copyT e.τ (e.closed A) x := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K : Finset (Fin e.m) → Site e.N → (Site e.N → ℝ) × (Site e.N → ℝ) → ENNReal,
      K = fun A x p => ENNReal.ofReal ((scatResolvent ((hopping e.N).map Complex.re +
        Matrix.diagonal p.1) (fun i => max (p.2 i * t A i) 0) e.cc.E 0 x x).im) := ⟨_, rfl⟩
  obtain ⟨ρ, hρ⟩ : ∃ ρ : Finset (Fin e.m) → Measure (Fin e.m → ℝ),
      ρ = fun A => stateLaw (fun _ => e.shift) A := ⟨_, rfl⟩
  have ht0 : ∀ A x, 0 ≤ t A x := fun A x => by
    have hβ : 0 ≤ copyBeta e.τ e.ncp := div_nonneg (by linarith) (Nat.cast_nonneg _)
    rw [ht]
    exact add_nonneg hτ0.le (mul_nonneg hβ (Nat.cast_nonneg _))
  have hcw : ∀ A, 0 ≤ clockWeight e.m u A := fun A => by
    have h1 : 0 ≤ 1 - Real.exp (-u) := sub_nonneg.2 (Real.exp_le_one_iff.2 (by linarith))
    exact mul_nonneg (pow_nonneg h1 _) (pow_nonneg (Real.exp_pos _).le _)
  have hshm : ∀ A, Measurable fun q : (Site e.N → ℝ) × (Fin e.m → ℝ) => sh A q.1 q.2 := by
    intro A
    rw [hsh]
    refine Measurable.of_eval fun x => Finset.measurable_sum _ fun k _ => ?_
    split_ifs
    · exact ((measurable_pi_apply x).comp measurable_fst).mul
        ((measurable_pi_apply _).comp measurable_snd)
    · exact measurable_const
  have hKm : ∀ A x, Measurable (K A x) := fun A x => by
    rw [hK]; exact hg_meas_im (t A) e.cc.E x
  have hKT : ∀ A x, Measurable fun q : e.Sample × (Fin e.m → ℝ) =>
      K A x (q.1.1 + sh A q.1.2 q.2, q.1.2) := fun A x =>
    (hKm A x).comp (((measurable_fst.comp measurable_fst).add
      ((hshm A).comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))).prodMk
      (measurable_snd.comp measurable_fst))
  -- the shift law and the state laws have mass at most one
  have hshift : e.shift Set.univ ≤ 1 := by
    simp only [Experiment.shift, shiftLaw, smul_apply, smul_eq_mul]
    exact ENNReal.inv_mul_le_one _
  have : IsFiniteMeasure e.shift := ⟨lt_of_le_of_lt hshift ENNReal.one_lt_top⟩
  have hfac : ∀ (A : Finset (Fin e.m)) (a : Fin e.m),
      IsFiniteMeasure (if a ∈ A then e.shift else Measure.dirac (0 : ℝ)) := fun A a => by
    split_ifs <;> infer_instance
  have hρ1 : ∀ A, ρ A Set.univ ≤ 1 := fun A => by
    rw [hρ]
    simp only [stateLaw]
    rw [Measure.pi_univ]
    refine Finset.prod_le_one fun a _ => ?_
    split_ifs
    · exact hshift
    · simp
  have hρf : ∀ A, IsFiniteMeasure (ρ A) := fun A =>
    ⟨lt_of_le_of_lt (hρ1 A) ENNReal.one_lt_top⟩
  -- the fixed-clock Poisson bound
  have hpois : ∀ A x, ∫⁻ w, ∫⁻ y, K A x (w.1 + sh A w.2 y, w.2) ∂ρ A ∂e.law ≤
      ENNReal.ofReal (3 * Real.sqrt e.M) := by
    intro A x
    refine hg_swap_le e.law (ρ A) (hKT A x) (hρ1 A) fun y => ?_
    have hTy : Measurable fun w : e.Sample => (w.1 + sh A w.2 y, w.2) :=
      (measurable_fst.add ((hshm A).comp (measurable_snd.prodMk measurable_const))).prodMk
        measurable_snd
    rw [← lintegral_map (hKm A x) hTy]
    have hD : SiteDominated (e.law.map fun w : e.Sample => (w.1 + sh A w.2 y, w.2)) e.M 2 x :=
      hg_siteDom_shift (hdom x) (fun a => sh A a y)
        ((hshm A).comp (measurable_id.prodMk measurable_const))
    have hS := site_average ((hopping e.N).map Complex.re) (hg_hop_transpose _)
      (fun a i => max (a i * t A i) 0) (fun a i => le_max_right _ _) e.cc.E 0 e.M 2 le_rfl
      hM _ x hD
    rw [hK]
    exact hS.trans (ENNReal.ofReal_le_ofReal (hg_const hM))
  -- the pointwise bound at a sample with strengths in `[0, σ]`
  have hpt : ∀ w : e.Sample, (∀ z, 0 ≤ w.2 z ∧ w.2 z ≤ markProb e.M) →
      ENNReal.ofReal (clockMix (fun _ => e.shift)
        (fun A y => ∑ x, scatAlpha (e.state w A y) x) u) ≤
      ∑ A, ENNReal.ofReal (clockWeight e.m u A) *
        ∑ x, ENNReal.ofReal (4 * (markProb e.M * t A x)) *
          ∫⁻ y, K A x (w.1 + sh A w.2 y, w.2) ∂ρ A := by
    intro w hw
    have hα : ∀ A y x, scatAlpha (e.state w A y) x =
        4 * max (w.2 x * t A x) 0 * (scatResolvent ((hopping e.N).map Complex.re +
          Matrix.diagonal (w.1 + sh A w.2 y)) (fun i => max (w.2 i * t A i) 0) e.cc.E 0
            x x).im := by
      intro A y x
      have hab : physAbsorb w.2 e.τ (e.closed A) = fun i => max (w.2 i * t A i) 0 := by
        funext i
        rw [max_eq_left (mul_nonneg (hw i).1 (ht0 A i)), ht]
        rfl
      have hham : physHam (torusHam e.N w.1) w.2 (e.closed A) (y ∘ e.lab) =
          (hopping e.N).map Complex.re + Matrix.diagonal (w.1 + sh A w.2 y) := by
        rw [hsh]
        simp only [physHam, torusHam]
        rw [add_assoc, Matrix.diagonal_add]
        rfl
      simp only [Experiment.state, physCopyState]
      rw [hab, hham]
      exact hg_alpha_eq (hg_ham_transpose _) (fun i => le_max_right _ _) e.cc.E x
    have hG : ∀ A y, ENNReal.ofReal (∑ x, scatAlpha (e.state w A y) x) ≤
        ∑ x, ENNReal.ofReal (4 * (markProb e.M * t A x)) * K A x (w.1 + sh A w.2 y, w.2) := by
      intro A y
      rw [ENNReal.ofReal_sum_of_nonneg fun x _ => hg_alpha_nonneg _ _]
      refine Finset.sum_le_sum fun x _ => ?_
      have h0 : 0 ≤ w.2 x * t A x := mul_nonneg (hw x).1 (ht0 A x)
      rw [hα, hK, max_eq_left h0]
      exact hg_ofReal_le h0 (mul_le_mul_of_nonneg_right (hw x).2 (ht0 A x))
    unfold clockMix
    rw [ENNReal.ofReal_sum_of_nonneg fun A _ => mul_nonneg (hcw A)
      (integral_nonneg fun y => Finset.sum_nonneg fun x _ => hg_alpha_nonneg _ _)]
    refine Finset.sum_le_sum fun A _ => ?_
    rw [ENNReal.ofReal_mul (hcw A)]
    gcongr
    have hyK : ∀ x, Measurable fun y => K A x (w.1 + sh A w.2 y, w.2) := fun x =>
      (hKT A x).comp measurable_prodMk_left
    calc ENNReal.ofReal (∫ y, ∑ x, scatAlpha (e.state w A y) x ∂stateLaw (fun _ => e.shift) A)
        ≤ ∫⁻ y, ENNReal.ofReal (∑ x, scatAlpha (e.state w A y) x) ∂ρ A := by
          rw [hρ]
          exact hg_ofReal_integral_le _ _ fun y => Finset.sum_nonneg fun x _ => hg_alpha_nonneg _ _
      _ ≤ ∫⁻ y, ∑ x, ENNReal.ofReal (4 * (markProb e.M * t A x)) *
            K A x (w.1 + sh A w.2 y, w.2) ∂ρ A := lintegral_mono (hG A)
      _ = ∑ x, ENNReal.ofReal (4 * (markProb e.M * t A x)) *
            ∫⁻ y, K A x (w.1 + sh A w.2 y, w.2) ∂ρ A := by
          rw [lintegral_finsetSum _ fun x _ => (hyK x).const_mul _]
          exact Finset.sum_congr rfl fun x _ => lintegral_const_mul _ (hyK x)
  -- integration over the time-zero law
  have hmeasF : ∀ A x, Measurable fun w : e.Sample => ∫⁻ y, K A x (w.1 + sh A w.2 y, w.2) ∂ρ A :=
    fun A x => (hKT A x).lintegral_prod_right'
  have hm1 : 1 ≤ e.m := by
    have : Nonempty (Fin e.ncp) := ⟨⟨0, hncp⟩⟩
    exact Fintype.card_pos
  have hsumt : ∀ A, ∑ x, 4 * (markProb e.M * t A x) * (3 * Real.sqrt e.M) =
      12 * (markProb e.M * Real.sqrt e.M) *
        ((e.N : ℝ) ^ 2 * (e.τ + (1 - e.τ) / e.m * ((e.m : ℝ) - A.card))) := by
    intro A
    rw [← hg_sum_copyT e hncp A, Finset.mul_sum, ht]
    exact Finset.sum_congr rfl fun x _ => by ring
  have hRsum : ∑ A, clockWeight e.m u A *
      ∑ x, 4 * (markProb e.M * t A x) * (3 * Real.sqrt e.M) =
      12 * (markProb e.M * Real.sqrt e.M) *
        ((e.N : ℝ) ^ 2 * (e.τ + (1 - e.τ) * Real.exp (-u))) := by
    simp only [hsumt]
    rw [← mean_strength e.m hm1 e.τ u, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun A _ => by ring
  have hR0 : 0 ≤ 12 * (markProb e.M * Real.sqrt e.M) *
      ((e.N : ℝ) ^ 2 * (e.τ + (1 - e.τ) * Real.exp (-u))) := by
    have : 0 ≤ (1 - e.τ) * Real.exp (-u) := mul_nonneg (by linarith) (Real.exp_pos _).le
    positivity
  refine (ENNReal.ofReal_le_ofReal_iff hR0).1 ?_
  unfold Experiment.mean
  calc ENNReal.ofReal (∫ w, clockMix (fun _ => e.shift)
        (fun A y => ∑ x, scatAlpha (e.state w A y) x) u ∂e.law)
      ≤ ∫⁻ w, ENNReal.ofReal (clockMix (fun _ => e.shift)
          (fun A y => ∑ x, scatAlpha (e.state w A y) x) u) ∂e.law :=
        hg_ofReal_integral_le _ _ fun w => Finset.sum_nonneg fun A _ => mul_nonneg (hcw A)
          (integral_nonneg fun y => Finset.sum_nonneg fun x _ => hg_alpha_nonneg _ _)
    _ ≤ ∫⁻ w, ∑ A, ENNReal.ofReal (clockWeight e.m u A) *
          ∑ x, ENNReal.ofReal (4 * (markProb e.M * t A x)) *
            ∫⁻ y, K A x (w.1 + sh A w.2 y, w.2) ∂ρ A ∂e.law :=
        lintegral_mono_ae (hgood.mono fun w hw => hpt w hw)
    _ = ∑ A, ENNReal.ofReal (clockWeight e.m u A) *
          ∑ x, ENNReal.ofReal (4 * (markProb e.M * t A x)) *
            ∫⁻ w, ∫⁻ y, K A x (w.1 + sh A w.2 y, w.2) ∂ρ A ∂e.law := by
        have hin : ∀ A, Measurable fun w : e.Sample =>
            ∑ x, ENNReal.ofReal (4 * (markProb e.M * t A x)) *
              ∫⁻ y, K A x (w.1 + sh A w.2 y, w.2) ∂ρ A := fun A =>
          Finset.measurable_sum _ fun x _ => (hmeasF A x).const_mul _
        rw [lintegral_finsetSum _ fun A _ => (hin A).const_mul _]
        refine Finset.sum_congr rfl fun A _ => ?_
        rw [lintegral_const_mul _ (hin A),
          lintegral_finsetSum _ fun x _ => (hmeasF A x).const_mul _]
        congr 1
        exact Finset.sum_congr rfl fun x _ => lintegral_const_mul _ (hmeasF A x)
    _ ≤ ∑ A, ENNReal.ofReal (clockWeight e.m u A) *
          ∑ x, ENNReal.ofReal (4 * (markProb e.M * t A x)) *
            ENNReal.ofReal (3 * Real.sqrt e.M) := by
        gcongr with A _ x _
        exact hpois A x
    _ = ENNReal.ofReal (∑ A, clockWeight e.m u A *
          ∑ x, 4 * (markProb e.M * t A x) * (3 * Real.sqrt e.M)) := by
        have h4 : ∀ A x, 0 ≤ 4 * (markProb e.M * t A x) * (3 * Real.sqrt e.M) := fun A x =>
          mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg hσ (ht0 A x))) (by positivity)
        rw [ENNReal.ofReal_sum_of_nonneg fun A _ =>
          mul_nonneg (hcw A) (Finset.sum_nonneg fun x _ => h4 A x)]
        refine Finset.sum_congr rfl fun A _ => ?_
        rw [ENNReal.ofReal_mul (hcw A), ENNReal.ofReal_sum_of_nonneg fun x _ => h4 A x]
        congr 1
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [ENNReal.ofReal_mul (mul_nonneg (by norm_num) (mul_nonneg hσ (ht0 A x)))]
    _ = _ := by rw [hRsum]

/-- (40.18) [eq:HG1] with `C_HG = 12`: for large `M`, every admissible cell
choice, every side `N` with `P_* ∣ N`, every translate, `n_cp > 0`, `τ ∈ (0, 1]`, `u ≥ 0`. -/
theorem ct_hg1 {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) (κ C₀ C c D₁ D₂ Db : ℝ)
    (hκ : 0 < κ) (hC₀ : 0 ≤ C₀) (hC : 0 < C) (hc : 0 < c) (hD₁ : C₀ + 5 < D₁)
    (hD₂ : 2 * C₀ + 5 ≤ D₂) (hDb : 4 ≤ Db) :
    ∃ M₀ : ℝ, ∀ M : ℝ, M₀ ≤ M → ∀ cc : CellChoice (cellSide M), CellAdmissible κ C₀ C c M cc →
    ∀ (N : ℕ) [NeZero N], candPeriod M ∣ N → ∀ (c₀ : Site N) (ncp : ℕ), 0 < ncp →
    ∀ τ : ℝ, 0 < τ → τ ≤ 1 → ∀ u : ℝ, 0 ≤ u →
      ((N : ℝ) ^ 2)⁻¹ * (Experiment.mk χ M D₁ D₂ Db cc N c₀ ncp τ).mean
          (fun w A y => ∑ x, scatAlpha
            ((Experiment.mk χ M D₁ D₂ Db cc N c₀ ncp τ).state w A y) x) u ≤
        12 * (Real.exp (-u) + τ) := by
  obtain ⟨M₀, h⟩ := exposed_dominated hχ κ C₀ C c D₁ D₂ Db hκ hC₀ hC hc hD₁ hD₂ hDb
  refine ⟨max M₀ 1, fun M hM cc hadm N _ hN c₀ ncp hncp τ hτ0 hτ1 u hu => ?_⟩
  have hM1 : 1 ≤ M := le_trans (le_max_right _ _) hM
  have hM0 : 0 < M := by linarith
  obtain ⟨-, hdom⟩ := h M (le_trans (le_max_left _ _) hM) cc hadm N hN c₀
    (fun _ => Measure.dirac ((1 : ℝ), (0 : ℝ))) fun _ => inferInstance
  have : SFinite (Experiment.mk χ M D₁ D₂ Db cc N c₀ ncp τ).law :=
    hg_law_sFinite χ M D₁ D₂ Db cc N c₀
  have hmean := hg_mean_le (Experiment.mk χ M D₁ D₂ Db cc N c₀ ncp τ) hM0 hdom
    (hg_law_strength χ M D₁ D₂ Db cc N c₀) hncp hτ0 hτ1 hu
  have hs := hg_sigma_sqrt hM1
  have hs0 : 0 ≤ markProb M * Real.sqrt M :=
    mul_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _)
  have hN0 : (0 : ℝ) < (N : ℝ) ^ 2 := by
    have : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
    positivity
  have he : 0 < Real.exp (-u) := Real.exp_pos _
  have hq0 : 0 ≤ τ + (1 - τ) * Real.exp (-u) := by nlinarith
  have hq1 : τ + (1 - τ) * Real.exp (-u) ≤ Real.exp (-u) + τ := by nlinarith
  calc ((N : ℝ) ^ 2)⁻¹ * (Experiment.mk χ M D₁ D₂ Db cc N c₀ ncp τ).mean
          (fun w A y => ∑ x, scatAlpha
            ((Experiment.mk χ M D₁ D₂ Db cc N c₀ ncp τ).state w A y) x) u
      ≤ ((N : ℝ) ^ 2)⁻¹ * (12 * (markProb M * Real.sqrt M) *
          ((N : ℝ) ^ 2 * (τ + (1 - τ) * Real.exp (-u)))) :=
        mul_le_mul_of_nonneg_left hmean (inv_nonneg.2 hN0.le)
    _ = 12 * (markProb M * Real.sqrt M) * (τ + (1 - τ) * Real.exp (-u)) := by
        have hNn : (N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
        field_simp
    _ ≤ 12 * (Real.exp (-u) + τ) := by nlinarith

end Anderson2D.Native
