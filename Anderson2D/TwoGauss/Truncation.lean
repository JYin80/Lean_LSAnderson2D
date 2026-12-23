module

public import Anderson2D.TwoGauss.Extrapolation
public import Anderson2D.TwoGauss.Witness
public import Mathlib.Analysis.SpecialFunctions.Log.PosLog

/-!
# The truncation event

Orthonormal frames supported on a site set, the truncation event (31.7) [low:H:7], the coordinate
Gaussian tail, and the rows D, E of §31.3 [low:H:s3] that give the truncation bound.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace Anderson2D.TwoGauss

/-- An orthonormal frame supported on the site set `D`, as `U_D` in §31.1 [low:H:s1]. -/
def IsFrame {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] (U : Matrix (Fin n) ι ℂ)
    (D : Finset (Fin n)) : Prop :=
  Uᴴ * U = 1 ∧ ∀ i ∉ D, ∀ a, U i a = 0

/-- The good event of (31.7) [low:H:7] for one draw `x` of `X`: the coordinate cutoff
`|x_i| ≤ σ R n` and a truncated inverse `J` of `L = I + [d + x] C` with `‖J‖ ≤ e^R`, `J L` an
orthogonal projection whose kernel has dimension `< k/300`, and
`s_{⌊.48k⌋}(B J 1_D) ≥ e^{-R}` for every `D ∈ 𝒟`. -/
def TruncGood {n m : ℕ} (k : ℕ) (R σ : ℝ) (C : Matrix (Fin n) (Fin n) ℂ)
    (B : Matrix (Fin m) (Fin n) ℂ) (𝒟 : Finset (Finset (Fin n))) (d x : Fin n → ℝ) : Prop :=
  (∀ i, |x i| ≤ σ * R * n) ∧
    ∃ J : Matrix (Fin n) (Fin n) ℂ,
      ‖J‖ ≤ Real.exp R ∧ (J * (1 + rdiag (d + x) * C)).IsHermitian ∧
      J * (1 + rdiag (d + x) * C) * (J * (1 + rdiag (d + x) * C)) =
        J * (1 + rdiag (d + x) * C) ∧
      300 * Module.finrank ℂ (LinearMap.ker (toEuclideanLin (J * (1 + rdiag (d + x) * C)))) <
        k ∧
      ∀ D ∈ 𝒟, Real.exp (-R) ≤ sv (B * J * incl D) (12 * k / 25 - 1)

/-- The two-sided Gaussian tail: a centred Gaussian `Y` of standard deviation `σ` has
`|Y| > σ s` with probability at most `2 e^{-s²/2}`. -/
private theorem gauss_abs_tail (σ s : ℝ) (hσ : 0 < σ) (hs : 0 ≤ s) :
    gaussianReal 0 (σ ^ 2).toNNReal {y | σ * s < |y|} ≤
      ENNReal.ofReal (2 * Real.exp (-(s ^ 2 / 2))) := by
  set μ := gaussianReal 0 (σ ^ 2).toNNReal with hμ
  have hv : (((σ ^ 2).toNNReal : NNReal) : ℝ) = σ ^ 2 := Real.coe_toNNReal _ (sq_nonneg σ)
  have hmgf : ∀ t, mgf id μ t = Real.exp (σ ^ 2 * t ^ 2 / 2) := by
    intro t
    rw [hμ, mgf_id_gaussianReal, hv]
    simp only [zero_mul, zero_add]
  have ht : 0 ≤ s / σ := div_nonneg hs hσ.le
  have hup : μ.real {y | σ * s ≤ id y} ≤ Real.exp (-(s ^ 2 / 2)) := by
    refine (measure_ge_le_exp_mul_mgf (X := id) (μ := μ) (σ * s) ht
      (integrable_exp_mul_gaussianReal (s / σ))).trans_eq ?_
    rw [hmgf, ← Real.exp_add]
    congr 1
    field_simp
    ring
  have hlo : μ.real {y | id y ≤ -(σ * s)} ≤ Real.exp (-(s ^ 2 / 2)) := by
    refine (measure_le_le_exp_mul_mgf (X := id) (μ := μ) (t := -(s / σ)) (-(σ * s))
      (neg_nonpos.2 ht) (integrable_exp_mul_gaussianReal (-(s / σ)))).trans_eq ?_
    rw [hmgf, ← Real.exp_add]
    congr 1
    field_simp
    ring
  have hsub : {y : ℝ | σ * s < |y|} ⊆ {y | σ * s ≤ id y} ∪ {y | id y ≤ -(σ * s)} := by
    intro y hy
    simp only [Set.mem_ofPred_eq, id, Set.mem_union] at hy ⊢
    rcases le_or_gt 0 y with h | h
    · left
      rw [abs_of_nonneg h] at hy
      linarith
    · right
      rw [abs_of_neg h] at hy
      linarith
  have he : 0 ≤ Real.exp (-(s ^ 2 / 2)) := (Real.exp_pos _).le
  calc μ {y | σ * s < |y|} ≤ μ ({y | σ * s ≤ id y} ∪ {y | id y ≤ -(σ * s)}) := measure_mono hsub
    _ ≤ μ {y | σ * s ≤ id y} + μ {y | id y ≤ -(σ * s)} := measure_union_le _ _
    _ = ENNReal.ofReal (μ.real {y | σ * s ≤ id y}) +
          ENNReal.ofReal (μ.real {y | id y ≤ -(σ * s)}) := by
        rw [ofReal_measureReal, ofReal_measureReal]
    _ ≤ ENNReal.ofReal (Real.exp (-(s ^ 2 / 2))) + ENNReal.ofReal (Real.exp (-(s ^ 2 / 2))) :=
        add_le_add (ENNReal.ofReal_le_ofReal hup) (ENNReal.ofReal_le_ofReal hlo)
    _ = ENNReal.ofReal (2 * Real.exp (-(s ^ 2 / 2))) := by
        rw [← ENNReal.ofReal_add he he, two_mul]

/-- The coordinate cutoff of §31.2 [low:H:s2]: for `n` independent centred Gaussians of
standard deviation `σ`, some `|x_i|` exceeds `σ s` with probability at most `2 n e^{-s²/2}`. -/
theorem coord_tail (n : ℕ) (σ s : ℝ) (hσ : 0 < σ) (hs : 0 ≤ s) :
    (Measure.pi fun _ : Fin n => gaussianReal 0 (σ ^ 2).toNNReal)
        {x | ¬ ∀ i, |x i| ≤ σ * s} ≤
      ENNReal.ofReal (2 * n * Real.exp (-(s ^ 2 / 2))) := by
  set μ := gaussianReal 0 (σ ^ 2).toNNReal with hμ
  have hset : {x : Fin n → ℝ | ¬ ∀ i, |x i| ≤ σ * s} =
      ⋃ i, (Function.eval i) ⁻¹' {y : ℝ | σ * s < |y|} := by
    ext x
    simp [not_forall, not_le]
  have hA : MeasurableSet {y : ℝ | σ * s < |y|} :=
    measurableSet_lt measurable_const continuous_abs.measurable
  have hi : ∀ i : Fin n, (Measure.pi fun _ : Fin n => μ) ((Function.eval i) ⁻¹'
      {y : ℝ | σ * s < |y|}) = μ {y | σ * s < |y|} :=
    fun i => (measurePreserving_eval (fun _ => μ) i).measure_preimage hA.nullMeasurableSet
  rw [hset]
  refine (measure_iUnion_fintype_le _ _).trans ?_
  rw [Finset.sum_congr rfl fun i _ => hi i, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, show (2 : ℝ) * n * Real.exp (-(s ^ 2 / 2)) =
      n * (2 * Real.exp (-(s ^ 2 / 2))) by ring,
    ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  gcongr
  exact gauss_abs_tail σ s hσ hs

/-- Singular values are nonnegative. -/
private theorem tr_sv_nonneg {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℂ) (i : ℕ) : 0 ≤ sv M i :=
  (Matrix.toEuclideanLin M).singularValues_nonneg i

/-- Singular values are nonincreasing in the index. -/
private theorem tr_sv_anti {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℂ) {i i' : ℕ} (h : i ≤ i') :
    sv M i' ≤ sv M i :=
  (Matrix.toEuclideanLin M).singularValues_antitone h

/-- Each weight `w_i` is at most `‖W‖`. -/
private theorem tr_le_norm_rdiag {n : ℕ} (w : Fin n → ℝ) (i : Fin n) : w i ≤ ‖rdiag w‖ := by
  rw [rdiag, l2_opNorm_diagonal]
  calc w i ≤ ‖((w i : ℝ) : ℂ)‖ := by rw [Complex.norm_real, Real.norm_eq_abs]; exact le_abs_self _
    _ ≤ ‖fun i => ((w i : ℝ) : ℂ)‖ := norm_le_pi_norm (fun i => ((w i : ℝ) : ℂ)) i

/-- `‖W^{1/2}‖ ≤ √‖W‖`. -/
private theorem tr_norm_rdiag_sqrt_le {n : ℕ} (w : Fin n → ℝ) :
    ‖rdiag (fun i => √(w i))‖ ≤ √‖rdiag w‖ := by
  rw [rdiag, l2_opNorm_diagonal]
  refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => ?_
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact Real.sqrt_le_sqrt (tr_le_norm_rdiag w i)

/-- `‖W^{-1/2}‖ ≤ √‖W⁻¹‖`. -/
private theorem tr_norm_rdiag_sqrt_inv_le {n : ℕ} (w : Fin n → ℝ) :
    ‖rdiag (fun i => (√(w i))⁻¹)‖ ≤ √‖rdiag w⁻¹‖ := by
  rw [rdiag, l2_opNorm_diagonal]
  refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => ?_
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _)),
    ← Real.sqrt_inv]
  exact Real.sqrt_le_sqrt (by simpa using tr_le_norm_rdiag w⁻¹ i)

/-- `1 ≤ 1 + log n + log⁺(‖W‖/σ)`. -/
private theorem tr_one_le_logQ {n : ℕ} (σ : ℝ) (w : Fin n → ℝ) : 1 ≤ logQ σ w := by
  have h1 := Real.log_natCast_nonneg n
  have h2 := Real.posLog_nonneg (x := ‖rdiag w‖ / σ)
  rw [logQ]
  linarith

/-- `x ≤ exp (log⁺ x)`. -/
private theorem tr_le_exp_posLog (x : ℝ) : x ≤ Real.exp (Real.posLog x) := by
  rcases le_or_gt x 1 with h | h
  · exact h.trans (Real.one_le_exp Real.posLog_nonneg)
  · rw [Real.posLog_eq_log (by rw [abs_of_pos (by linarith)]; exact h.le),
      Real.exp_log (by linarith)]

/-- `W^{-1/2} W^{1/2} = I` for positive weights. -/
private theorem rdiag_sqrt_inv_mul {n : ℕ} (w : Fin n → ℝ) (hw : ∀ i, 0 < w i) :
    rdiag (fun i => (√(w i))⁻¹) * rdiag (fun i => √(w i)) = 1 := by
  rw [rdiag, rdiag, diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  funext i
  have := Real.sqrt_pos.2 (hw i)
  rw [← Complex.ofReal_mul, inv_mul_cancel₀ this.ne', Complex.ofReal_one]

/-- The similarity of §31.3 [low:H:s3]:
`W^{-1/2} (I + diag(v) C) W^{1/2} = I + diag(v/w) A` with `A = W^{1/2} C W^{1/2}`, for positive
weights. -/
private theorem conj_weight {n : ℕ} (C : Matrix (Fin n) (Fin n) ℂ) (v w : Fin n → ℝ)
    (hw : ∀ i, 0 < w i) :
    rdiag (fun i => (√(w i))⁻¹) * (1 + rdiag v * C) * rdiag (fun i => √(w i)) =
      1 + diagonal (fun i => ((v i / w i : ℝ) : ℂ)) * weightA w C := by
  have h2 : rdiag (fun i => (√(w i))⁻¹) * rdiag v =
      diagonal (fun i => ((v i / w i : ℝ) : ℂ)) * rdiag (fun i => √(w i)) := by
    rw [rdiag, rdiag, rdiag, diagonal_mul_diagonal, diagonal_mul_diagonal]
    congr 1
    funext i
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]
    congr 1
    have hs := Real.sqrt_pos.2 (hw i)
    have hsq : w i = √(w i) * √(w i) := (Real.mul_self_sqrt (hw i).le).symm
    set t := √(w i)
    rw [hsq]
    field_simp
  rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, rdiag_sqrt_inv_mul w hw, weightA]
  congr 1
  simp only [← Matrix.mul_assoc]
  rw [h2]

/-- §31.3 [low:H:s3]: on the cutoff, if `|det L| ≥ e^{-kR/400}` for `L = I + [d + x] C`, then
fewer than `⌈k/300⌉` singular values of `L` lie below `e^{-R}`, that is
`s_{n-⌈k/300⌉+1}(L) ≥ e^{-R}`. -/
theorem sv_lower_of_det_lower {n k : ℕ} (R ε : ℝ) (C : Matrix (Fin n) (Fin n) ℂ)
    (d x : Fin n → ℝ) (σ : ℝ) (w : Fin n → ℝ) (H : ℝ)
    (hR : 600 ≤ R) (hk : 9 ≤ k) (hkn : k ≤ n) (hε : 0 < ε) (hε' : ε ≤ 1 / 1000000)
    (hσ : 0 < σ) (hw : ∀ i, |d i| + σ * R * n ≤ w i) (hx : ∀ i, |x i| ≤ σ * R * n)
    (h4 : Real.posLog (‖rdiag w‖ + ‖rdiag w⁻¹‖) ≤ ε * R) (hH : 0 ≤ H)
    (h5 : (H + 1) * logQ σ w ≤ ε * k * R) (h7 : ExteriorBudget k C w H)
    (hdet : Real.exp (-(k * R / 400)) ≤ ‖(1 + rdiag (d + x) * C).det‖) :
    Real.exp (-R) ≤ sv (1 + rdiag (d + x) * C) (n - (k + 299) / 300) := by
  set L := 1 + rdiag (d + x) * C with hLdef
  set p := (k + 299) / 300 with hp
  have hp1 : 1 ≤ p := by omega
  have hpk : p ≤ k := by omega
  have hpn : p ≤ n := hpk.trans hkn
  have hn : 1 ≤ n := by omega
  have hR0 : 0 < R := by linarith
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hcut0 : 0 < σ * R * n := by positivity
  have hwpos : ∀ i, 0 < w i := fun i => by linarith [hw i, abs_nonneg (d i)]
  -- the conjugated matrix `I + diag(v/w) A`
  set D₀ : Fin n → ℂ := fun i => (((d + x) i / w i : ℝ) : ℂ) with hD₀def
  set Lt := 1 + diagonal D₀ * weightA w C with hLt
  have hconj : rdiag (fun i => (√(w i))⁻¹) * L * rdiag (fun i => √(w i)) = Lt :=
    conj_weight C (d + x) w hwpos
  have hD₀ : ∀ i, ‖D₀ i‖ ≤ 4 := by
    intro i
    simp only [hD₀def, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos (hwpos i)]
    rw [div_le_iff₀ (hwpos i)]
    have : |(d + x) i| ≤ w i := by
      simp only [Pi.add_apply]
      linarith [abs_add_le (d i) (x i), hw i, hx i]
    linarith [hwpos i]
  have hbud := h7 D₀ hD₀ p hpk
  -- `|det L̃| = |det L|`
  have hdetLt : ‖Lt.det‖ = ‖L.det‖ := by
    have h1 : (rdiag (fun i => (√(w i))⁻¹)).det * (rdiag (fun i => √(w i))).det = 1 := by
      rw [← det_mul, rdiag_sqrt_inv_mul w hwpos, det_one]
    rw [← hconj, det_mul, det_mul]
    calc ‖(rdiag (fun i => (√(w i))⁻¹)).det * L.det * (rdiag (fun i => √(w i))).det‖
        = ‖L.det * ((rdiag (fun i => (√(w i))⁻¹)).det * (rdiag (fun i => √(w i))).det)‖ := by
          ring_nf
      _ = ‖L.det‖ := by rw [h1, mul_one]
  -- `|det L̃| ≤ e^H s_{n-p+1}(L̃)^p`
  set s := sv Lt (n - p) with hsdef
  have hs0 : 0 ≤ s := tr_sv_nonneg _ _
  have hprod : ‖Lt.det‖ ≤ Real.exp H * s ^ p := by
    rw [norm_det_eq_prod_sv, ← Finset.prod_range_mul_prod_Ico _ (Nat.sub_le n p)]
    have htail : ∏ i ∈ Finset.Ico (n - p) n, sv Lt i ≤ s ^ p := by
      calc ∏ i ∈ Finset.Ico (n - p) n, sv Lt i ≤ ∏ i ∈ Finset.Ico (n - p) n, s :=
            Finset.prod_le_prod₀ (fun _ _ => tr_sv_nonneg _ _) fun i hi =>
              tr_sv_anti Lt (Finset.mem_Ico.1 hi).1
        _ = s ^ p := by
            rw [Finset.prod_const, Nat.card_Ico]
            congr 1
            omega
    exact mul_le_mul hbud htail (Finset.prod_nonneg fun _ _ => tr_sv_nonneg _ _)
      (Real.exp_pos _).le
  -- `s_{n-p+1}(L̃) ≤ ‖W^{-1/2}‖ ‖W^{1/2}‖ s_{n-p+1}(L)`
  have hcomp := sv_mul_mul_le (rdiag fun i => (√(w i))⁻¹) L (rdiag fun i => √(w i)) (n - p)
  rw [hconj] at hcomp
  set K := ‖rdiag fun i => (√(w i))⁻¹‖ * ‖rdiag fun i => √(w i)‖ with hKdef
  have hK : K ≤ Real.exp (ε * R) := by
    have h1 := tr_norm_rdiag_sqrt_inv_le w
    have h2 := tr_norm_rdiag_sqrt_le w
    have ha := norm_nonneg (rdiag w)
    have hb := norm_nonneg (rdiag w⁻¹)
    have h3 : √‖rdiag w⁻¹‖ * √‖rdiag w‖ ≤ ‖rdiag w‖ + ‖rdiag w⁻¹‖ := by
      rw [← Real.sqrt_mul hb]
      calc √(‖rdiag w⁻¹‖ * ‖rdiag w‖) ≤ √((‖rdiag w‖ + ‖rdiag w⁻¹‖) ^ 2) :=
            Real.sqrt_le_sqrt (by nlinarith)
        _ = ‖rdiag w‖ + ‖rdiag w⁻¹‖ := Real.sqrt_sq (by positivity)
    have h4' := (tr_le_exp_posLog _).trans (Real.exp_le_exp.2 h4)
    calc K ≤ √‖rdiag w⁻¹‖ * √‖rdiag w‖ :=
          mul_le_mul h1 h2 (norm_nonneg _) (Real.sqrt_nonneg _)
      _ ≤ _ := h3
      _ ≤ _ := h4'
  set t := sv L (n - p) with htdef
  have ht0 : 0 ≤ t := tr_sv_nonneg _ _
  by_contra hlt
  push Not at hlt
  have hst : s < Real.exp (ε * R - R) := by
    calc s ≤ K * t := hcomp
      _ ≤ Real.exp (ε * R) * t := mul_le_mul_of_nonneg_right hK ht0
      _ < Real.exp (ε * R) * Real.exp (-R) := mul_lt_mul_of_pos_left hlt (Real.exp_pos _)
      _ = Real.exp (ε * R - R) := by rw [← Real.exp_add]; ring_nf
  have hpow : s ^ p < Real.exp (ε * R - R) ^ p := pow_lt_pow_left₀ hst hs0 (by omega)
  rw [← Real.exp_natCast_mul] at hpow
  have hfin : Real.exp (-(k * R / 400)) < Real.exp (H + p * (ε * R - R)) := by
    calc Real.exp (-(k * R / 400)) ≤ ‖L.det‖ := hdet
      _ = ‖Lt.det‖ := hdetLt.symm
      _ ≤ Real.exp H * s ^ p := hprod
      _ < Real.exp H * Real.exp (p * (ε * R - R)) :=
          mul_lt_mul_of_pos_left hpow (Real.exp_pos _)
      _ = _ := (Real.exp_add _ _).symm
  rw [Real.exp_lt_exp] at hfin
  -- the exponent: `p R ≤ kR/400 + H + p ε R` fails since `k ≤ 300 p`, `H ≤ ε k R`
  have hQ1 := tr_one_le_logQ σ w
  have hHk : H ≤ ε * k * R := by nlinarith
  have hkp : (k : ℝ) ≤ 300 * p := by exact_mod_cast (show k ≤ 300 * p by omega)
  have hp1' : (1 : ℝ) ≤ p := by exact_mod_cast hp1
  have hεkR : ε * k * R ≤ 1 / 1000000 * (300 * p) * R := by
    have : ε * k ≤ 1 / 1000000 * (300 * p) :=
      mul_le_mul hε' hkp (Nat.cast_nonneg _) (by norm_num)
    exact mul_le_mul_of_nonneg_right this hR0.le
  have hεpR : (p : ℝ) * (ε * R) ≤ p * (1 / 1000000 * R) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hε' hR0.le) (by positivity)
  have hkR : (k : ℝ) * R ≤ 300 * p * R := mul_le_mul_of_nonneg_right hkp hR0.le
  have hpR : 0 < (p : ℝ) * R := by positivity
  nlinarith

/-- The identity matrix has operator norm at most one. -/
private theorem tr_norm_one_le {ι : Type*} [Fintype ι] [DecidableEq ι] :
    ‖(1 : Matrix ι ι ℂ)‖ ≤ 1 := by
  rw [← diagonal_one, l2_opNorm_diagonal]
  exact (pi_norm_le_iff_of_nonneg zero_le_one).2 fun _ => by simp

/-- A matrix with orthonormal columns has norm at most one. -/
private theorem tr_norm_le_one_of_isometry {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq κ] (U : Matrix ι κ ℂ) (hU : Uᴴ * U = 1) : ‖U‖ ≤ 1 := by
  have h := l2_opNorm_conjTranspose_mul_self U
  rw [hU] at h
  have h1 := tr_norm_one_le (ι := κ)
  nlinarith [norm_nonneg U]

/-- The map of a matrix product is the composition of the maps. -/
private theorem tr_tl_mul {l m o : Type*} [Fintype m] [DecidableEq m] [Fintype o]
    [DecidableEq o] (A : Matrix l m ℂ) (B : Matrix m o ℂ) (v : EuclideanSpace ℂ o) :
    toEuclideanLin (A * B) v = toEuclideanLin A (toEuclideanLin B v) := by
  rw [toEuclideanLin, Matrix.toLpLin_mul_same]
  rfl

/-- The operator bound `‖A v‖ ≤ ‖A‖ ‖v‖` for the `L²` operator norm. -/
private theorem tr_norm_tl_le {m o : Type*} [Fintype m] [Fintype o] [DecidableEq o]
    (A : Matrix m o ℂ) (v : EuclideanSpace ℂ o) :
    ‖toEuclideanLin A v‖ ≤ ‖A‖ * ‖v‖ :=
  (toEuclideanLin (n := o) (m := m) (𝕜 := ℂ)).trans LinearMap.toContinuousLinearMap A
    |>.le_opNorm v

/-- Compression of singular values by a map of norm at most `c` on the right. -/
private theorem tr_singularValues_comp_le {E E' F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] [NormedAddCommGroup E']
    [InnerProductSpace ℂ E'] [FiniteDimensional ℂ E'] [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] [FiniteDimensional ℂ F] (T : E →ₗ[ℂ] F) (S : E' →ₗ[ℂ] E) (c : ℝ)
    (hc : 0 ≤ c) (hS : ∀ y, ‖S y‖ ≤ c * ‖y‖) (k : ℕ) :
    (T ∘ₗ S).singularValues k ≤ c * T.singularValues k := by
  have hsT := T.singularValues_nonneg k
  by_cases hk : Module.finrank ℂ E' ≤ k
  · rw [LinearMap.singularValues_of_finrank_le _ hk]
    positivity
  push Not at hk
  obtain ⟨W, hW, hle⟩ := singularValues_exists_le T k
  have hW' : Module.finrank ℂ E' ≤ Module.finrank ℂ (W.comap S) + k := by
    have hker : W.comap S = LinearMap.ker (W.mkQ ∘ₗ S) := by
      rw [LinearMap.ker_comp, Submodule.ker_mkQ]
    have h₁ := (W.mkQ ∘ₗ S).finrank_range_add_finrank_ker
    have h₂ := Submodule.finrank_le (LinearMap.range (W.mkQ ∘ₗ S))
    have h₃ := Submodule.finrank_quotient_add_finrank W
    rw [hker]
    omega
  obtain ⟨v, hv, hv0, hge⟩ := singularValues_exists_ge (T ∘ₗ S) hk _ hW'
  refine le_of_mul_le_mul_right ?_ (norm_pos_iff.mpr hv0)
  calc _ ≤ ‖T (S v)‖ := hge
    _ ≤ T.singularValues k * ‖S v‖ := hle _ hv
    _ ≤ T.singularValues k * (c * ‖v‖) := by gcongr; exact hS v
    _ = _ := by ring

/-- The rank of a matrix is the dimension of the range of its Euclidean map. -/
private theorem rank_eq_finrank_range {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) :
    A.rank = Module.finrank ℂ (LinearMap.range (toEuclideanLin A)) := by
  rw [toEuclideanLin_eq_toLin_orthonormal]
  exact Matrix.rank_eq_finrank_range_toLin A _ _

/-- Rank and nullity of a square matrix add up to its order. -/
private theorem finrank_ker_add_rank {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℂ) :
    Module.finrank ℂ (LinearMap.ker (toEuclideanLin Q)) + Q.rank = n := by
  rw [rank_eq_finrank_range, add_comm, LinearMap.finrank_range_add_finrank_ker,
    finrank_euclideanSpace_fin]

/-- If `Q Y = 0`, the rank of `Y` is at most the nullity of `Q`. -/
private theorem rank_le_of_mul_eq_zero {n p : ℕ} (Q : Matrix (Fin n) (Fin n) ℂ)
    (Y : Matrix (Fin n) (Fin p) ℂ) (h : Q * Y = 0) :
    Y.rank ≤ Module.finrank ℂ (LinearMap.ker (toEuclideanLin Q)) := by
  rw [rank_eq_finrank_range]
  apply Submodule.finrank_mono
  rintro _ ⟨v, rfl⟩
  rw [LinearMap.mem_ker, ← tr_tl_mul, h]
  simp

/-- The first `j` right singular vectors of `M`: an orthonormal `P` with
`Mᴴ M P = P diag (s_1², …, s_j²)`. -/
private theorem exists_right_frame {m k : ℕ} (M : Matrix (Fin m) (Fin k) ℂ) (j : ℕ)
    (hj : j ≤ k) :
    ∃ P : Matrix (Fin k) (Fin j) ℂ, Pᴴ * P = 1 ∧
      Mᴴ * M * P = P * diagonal (fun l : Fin j => ((sv M l : ℝ) : ℂ) ^ 2) := by
  set T := toEuclideanLin M with hT
  have hn : Module.finrank ℂ (EuclideanSpace ℂ (Fin k)) = k := finrank_euclideanSpace_fin
  set b := T.isSymmetric_adjoint_comp_self.eigenvectorBasis hn with hb
  set P : Matrix (Fin k) (Fin j) ℂ := Matrix.of fun r l => b (Fin.castLE hj l) r with hP
  have hTT : toEuclideanLin (Mᴴ * M) = LinearMap.adjoint T ∘ₗ T := by
    rw [hT, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
    ext v r
    simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
  have hinner : ∀ l l' : Fin k, ∑ r, star (b l r) * b l' r = if l = l' then 1 else 0 := by
    intro l l'
    rw [← b.inner_eq_ite, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    simp [mul_comm]
  have hcol : ∀ r (l' : Fin j), ((Mᴴ * M) * P) r l' =
      ((sv M l' : ℝ) : ℂ) ^ 2 * b (Fin.castLE hj l') r := by
    intro r l'
    have h1 : ((Mᴴ * M) * P) r l' = (toEuclideanLin (Mᴴ * M) (b (Fin.castLE hj l'))) r := by
      simp [Matrix.toLpLin_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct, hP]
    have h3 := T.isSymmetric_adjoint_comp_self.apply_eigenvectorBasis hn (Fin.castLE hj l')
    rw [← hb] at h3
    rw [h1, hTT, h3]
    have h2 := T.sq_singularValues_fin hn (Fin.castLE hj l')
    simp only [Fin.val_castLE] at h2
    rw [sv, ← hT, ← h2]
    simp
  refine ⟨P, ?_, ?_⟩
  · ext l l'
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [conjTranspose_apply, hP, Matrix.of_apply]
    rw [hinner]
    simp [Fin.castLE_inj]
  · ext r l'
    rw [hcol, Matrix.mul_diagonal]
    simp [hP, mul_comm]

/-- The spectral truncation of §31.3 [low:H:s3]: if `L` is invertible and its first `r`
singular values are at least `c > 0`, then there is `J` with `‖J‖ ≤ c⁻¹` such that `Q = J L` is
an orthogonal projection of rank at least `r` and `J = Q L⁻¹`. -/
private theorem exists_trunc {n : ℕ} (L : Matrix (Fin n) (Fin n) ℂ) (hL : IsUnit L.det) (r : ℕ)
    (hr : r ≤ n) (c : ℝ) (hc : 0 < c) (hsv : ∀ l < r, c ≤ sv L l) :
    ∃ J Q : Matrix (Fin n) (Fin n) ℂ, ‖J‖ ≤ c⁻¹ ∧ J * L = Q ∧ Qᴴ = Q ∧ Q * Q = Q ∧
      r ≤ Q.rank ∧ J = Q * L⁻¹ := by
  obtain ⟨V, hV, hcol⟩ := exists_right_frame L r hr
  have hpos : ∀ l : Fin r, 0 < sv L l := fun l => hc.trans_le (hsv l l.isLt)
  have hne : ∀ l : Fin r, ((sv L l : ℝ) : ℂ) ≠ 0 := fun l =>
    Complex.ofReal_ne_zero.2 (hpos l).ne'
  set Si : Matrix (Fin r) (Fin r) ℂ := diagonal fun l => (((sv L l)⁻¹ : ℝ) : ℂ) with hSi
  set S2 : Matrix (Fin r) (Fin r) ℂ := diagonal fun l => ((sv L l : ℝ) : ℂ) ^ 2 with hS2
  have hSih : Siᴴ = Si := by
    rw [hSi, diagonal_conjTranspose]
    congr 1
    funext l
    simp
  have hS2h : S2ᴴ = S2 := by
    rw [hS2, diagonal_conjTranspose]
    congr 1
    funext l
    simp
  have hSiS : Si * Si * S2 = 1 := by
    rw [hSi, hS2, diagonal_mul_diagonal, diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext l
    have := hne l
    push_cast
    field_simp
  have hSiS' : Si * S2 * Si = 1 := by
    rw [hSi, hS2, diagonal_mul_diagonal, diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext l
    have := hne l
    push_cast
    field_simp
  have hrow : Vᴴ * (Lᴴ * L) = S2 * Vᴴ := by
    have h := congrArg conjTranspose hcol
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, hS2h] at h
    simpa only [Matrix.mul_assoc] using h
  set G := L * V * Si with hG
  have hGG : Gᴴ * G = 1 := by
    calc Gᴴ * G = Si * (Vᴴ * (Lᴴ * L)) * V * Si := by
          simp only [hG, conjTranspose_mul, hSih, Matrix.mul_assoc]
      _ = Si * S2 * (Vᴴ * V) * Si := by rw [hrow]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hV, Matrix.mul_one, hSiS']
  set J := V * Si * Gᴴ with hJ
  set Q := V * Vᴴ with hQ
  have hJL : J * L = Q := by
    calc J * L = V * Si * Si * (Vᴴ * (Lᴴ * L)) := by
          simp only [hJ, hG, conjTranspose_mul, hSih, Matrix.mul_assoc]
      _ = V * (Si * Si * S2) * Vᴴ := by rw [hrow]; simp only [Matrix.mul_assoc]
      _ = Q := by rw [hSiS, Matrix.mul_one]
  have hSin : ‖Si‖ ≤ c⁻¹ := by
    rw [hSi, l2_opNorm_diagonal]
    refine (pi_norm_le_iff_of_nonneg (inv_nonneg.2 hc.le)).2 fun l => ?_
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.2 (hpos l))]
    exact inv_anti₀ hc (hsv l l.isLt)
  refine ⟨J, Q, ?_, hJL, ?_, ?_, ?_, ?_⟩
  · have hVn := tr_norm_le_one_of_isometry V hV
    have hGn : ‖Gᴴ‖ ≤ 1 := by
      rw [l2_opNorm_conjTranspose]
      exact tr_norm_le_one_of_isometry G hGG
    calc ‖J‖ ≤ ‖V * Si‖ * ‖Gᴴ‖ := l2_opNorm_mul _ _
      _ ≤ (‖V‖ * ‖Si‖) * ‖Gᴴ‖ := by gcongr; exact l2_opNorm_mul _ _
      _ ≤ (1 * c⁻¹) * 1 := by gcongr
      _ = c⁻¹ := by ring
  · rw [hQ, conjTranspose_mul, conjTranspose_conjTranspose]
  · rw [hQ, Matrix.mul_assoc, ← Matrix.mul_assoc Vᴴ, hV, Matrix.one_mul]
  · have h1 : Vᴴ * Q * V = 1 := by
      rw [hQ, ← Matrix.mul_assoc, hV, Matrix.one_mul, hV]
    have h2 : (Vᴴ * Q * V).rank = r := by rw [h1, rank_one, Fintype.card_fin]
    calc r = (Vᴴ * Q * V).rank := h2.symm
      _ ≤ (Vᴴ * Q).rank := rank_mul_le_left _ _
      _ ≤ Q.rank := rank_mul_le_right _ _
  · calc J = J * (L * L⁻¹) := by rw [Matrix.mul_nonsing_inv L hL, Matrix.mul_one]
      _ = Q * L⁻¹ := by rw [← Matrix.mul_assoc, hJL]

/-- The inclusion `1_D` satisfies `1_Dᴴ 1_D = I`. -/
private theorem tr_incl_conjTranspose_mul_self {n : ℕ} (D : Finset (Fin n)) :
    (incl D)ᴴ * incl D = 1 := by
  refine Matrix.ext fun a b => ?_
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [conjTranspose_apply, incl]
  by_cases hab : a = b
  · subst hab
    simp
  · rw [ite_eq_right hab]
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases hi : i = a.val
    · simp [hi, hab]
    · simp [hi]

/-- The entries of `1_D 1_Dᴴ`: one on the diagonal at the sites of `D`, zero elsewhere. -/
private theorem incl_mul_conjTranspose_apply {n : ℕ} (D : Finset (Fin n)) (i b : Fin n) :
    (incl D * (incl D)ᴴ) i b = if i = b ∧ i ∈ D then 1 else 0 := by
  rw [Matrix.mul_apply]
  by_cases h : i = b ∧ i ∈ D
  · obtain ⟨rfl, hi⟩ := h
    rw [ite_eq_left ⟨rfl, hi⟩, Finset.sum_eq_single ⟨i, hi⟩]
    · simp [incl]
    · intro c _ hc
      have : i ≠ c.val := fun h => hc (Subtype.ext h.symm)
      simp [incl, this]
    · simp
  · rw [ite_eq_right h]
    refine Finset.sum_eq_zero fun c _ => ?_
    by_cases hc : i = c.val
    · have hbc : b ≠ c.val := by
        intro hb
        exact h ⟨hc.trans hb.symm, hc ▸ c.prop⟩
      simp [incl, conjTranspose_apply, hbc]
    · simp [incl, hc]

/-- A matrix whose rows off `D` vanish is fixed by `1_D 1_Dᴴ`. -/
private theorem incl_mul_conjTranspose_mul {n : ℕ} {ι : Type*} (D : Finset (Fin n))
    (U : Matrix (Fin n) ι ℂ) (hU : ∀ i ∉ D, ∀ a, U i a = 0) :
    incl D * ((incl D)ᴴ * U) = U := by
  refine Matrix.ext fun i a => ?_
  rw [← Matrix.mul_assoc, Matrix.mul_apply]
  simp_rw [incl_mul_conjTranspose_apply]
  by_cases hi : i ∈ D
  · rw [Finset.sum_eq_single i]
    · simp [hi]
    · intro b _ hb
      simp [Ne.symm hb]
    · simp
  · rw [hU i hi a]
    refine Finset.sum_eq_zero fun b _ => ?_
    simp [hi]

/-- (31.7) [low:H:7] from §31.2 [low:H:s2] and §31.3 [low:H:s3]: on the cutoff, if
`L = I + [d + x] C` is invertible with `s_{n-⌈k/300⌉+1}(L) ≥ e^{-R}` and
`s_{⌊k/2⌋+1}(B L⁻¹ U_D) ≥ e^{-R}` for every `D ∈ 𝒟`, then the truncated inverse of `L`
gives the good event. -/
theorem truncGood_of_sv {n m k : ℕ} (R σ : ℝ) (C : Matrix (Fin n) (Fin n) ℂ)
    (B : Matrix (Fin m) (Fin n) ℂ) (𝒟 : Finset (Finset (Fin n)))
    (U : Finset (Fin n) → Matrix (Fin n) (Fin k) ℂ) (d x : Fin n → ℝ)
    (hk : 1 ≤ k) (hkn : k ≤ n) (hx : ∀ i, |x i| ≤ σ * R * n)
    (hU : ∀ D ∈ 𝒟, IsFrame (U D) D) (hL : IsUnit (1 + rdiag (d + x) * C).det)
    (hsv : Real.exp (-R) ≤ sv (1 + rdiag (d + x) * C) (n - (k + 299) / 300))
    (hB : ∀ D ∈ 𝒟, Real.exp (-R) ≤ sv (B * (1 + rdiag (d + x) * C)⁻¹ * U D) (k / 2)) :
    TruncGood k R σ C B 𝒟 d x := by
  set L := 1 + rdiag (d + x) * C with hLdef
  set p := (k + 299) / 300 with hp
  have hp1 : 1 ≤ p := by omega
  have hpn : p ≤ n := by omega
  set r := n - p + 1 with hr
  have hrn : r ≤ n := by omega
  have hsvr : ∀ l < r, Real.exp (-R) ≤ sv L l := fun l hl =>
    hsv.trans (tr_sv_anti L (by omega))
  obtain ⟨J, Q, hJ, hJL, hQh, hQQ, hQr, hJQ⟩ :=
    exists_trunc L hL r hrn (Real.exp (-R)) (Real.exp_pos _) hsvr
  have hker : Module.finrank ℂ (LinearMap.ker (toEuclideanLin Q)) ≤ p - 1 := by
    have := finrank_ker_add_rank Q
    omega
  refine ⟨hx, J, ?_, ?_, ?_, ?_, ?_⟩
  · rwa [Real.exp_neg, inv_inv] at hJ
  · rw [hJL]
    exact hQh
  · rw [hJL, hQQ]
  · rw [hJL]
    omega
  · intro D hD
    obtain ⟨hU1, hU0⟩ := hU D hD
    set Y := B * (L⁻¹ - J) * U D with hY
    have hQY : Q * (L⁻¹ - J) = 0 := by
      rw [hJQ, Matrix.mul_sub, ← Matrix.mul_assoc, hQQ, sub_self]
    have hYrank : Y.rank ≤ p - 1 :=
      calc Y.rank ≤ (B * (L⁻¹ - J)).rank := rank_mul_le_left _ _
        _ ≤ (L⁻¹ - J).rank := rank_mul_le_right _ _
        _ ≤ _ := rank_le_of_mul_eq_zero Q _ hQY
        _ ≤ p - 1 := hker
    have hshift := sv_add_rank_le (B * L⁻¹ * U D) Y (12 * k / 25 - 1) (p - 1) hYrank
    have hXY : B * L⁻¹ * U D - Y = B * J * U D := by
      rw [hY, Matrix.mul_sub, Matrix.sub_mul, sub_sub_cancel]
    rw [hXY] at hshift
    have hidx := tr_sv_anti (B * L⁻¹ * U D) (show 12 * k / 25 - 1 + (p - 1) ≤ k / 2 by omega)
    -- from `U_D` to `1_D`
    have hfac : toEuclideanLin (B * J * U D) =
        toEuclideanLin (B * J * incl D) ∘ₗ toEuclideanLin ((incl D)ᴴ * U D) := by
      refine LinearMap.ext fun y => ?_
      rw [LinearMap.comp_apply, ← tr_tl_mul, Matrix.mul_assoc (B * J),
        incl_mul_conjTranspose_mul D (U D) hU0]
    have hSn : ∀ y, ‖toEuclideanLin ((incl D)ᴴ * U D) y‖ ≤ 1 * ‖y‖ := by
      intro y
      refine (tr_norm_tl_le _ _).trans ?_
      gcongr
      have h1 : ‖(incl D)ᴴ‖ ≤ 1 := by
        rw [l2_opNorm_conjTranspose]
        exact tr_norm_le_one_of_isometry _ (tr_incl_conjTranspose_mul_self D)
      have h2 := tr_norm_le_one_of_isometry (U D) hU1
      calc ‖(incl D)ᴴ * U D‖ ≤ ‖(incl D)ᴴ‖ * ‖U D‖ := l2_opNorm_mul _ _
        _ ≤ 1 * 1 := by gcongr
        _ = 1 := one_mul 1
    have hcomp : sv (B * J * U D) (12 * k / 25 - 1) ≤
        1 * sv (B * J * incl D) (12 * k / 25 - 1) := by
      unfold sv
      rw [hfac]
      exact tr_singularValues_comp_le _ _ 1 zero_le_one hSn _
    calc Real.exp (-R) ≤ sv (B * L⁻¹ * U D) (k / 2) := hB D hD
      _ ≤ _ := hidx
      _ ≤ _ := hshift
      _ ≤ _ := hcomp
      _ = _ := one_mul _

/-- The union bound of (31.7) [low:H:7]: with `kR ≥ 5400`, `n ≥ k`, `ε ≤ 10⁻⁶` and
`|𝒟| ≤ e^{εkR}`, the cutoff, the event for `det L` and the `|𝒟|` events for the bordered
determinants together have probability at most `e^{-kR/1500}`. -/
private theorem union_arith (R ε : ℝ) (k n : ℕ) (c : ℝ) (hR : 600 ≤ R) (hk : 9 ≤ k)
    (hkn : k ≤ n) (hε : 0 < ε) (hε' : ε ≤ 1 / 1000000) (hc0 : 0 ≤ c)
    (hc : Real.log c ≤ ε * k * R) :
    2 * n * Real.exp (-((R * n) ^ 2 / 2)) + Real.exp (-(k * R / 1000)) +
        c * Real.exp (-(k * R / 1000)) ≤ Real.exp (-(1 / 1500 * k * R)) := by
  have hk' : (9 : ℝ) ≤ k := by exact_mod_cast hk
  have hkn' : (k : ℝ) ≤ n := by exact_mod_cast hkn
  have hR0 : 0 < R := by linarith
  set E := Real.exp (-(1 / 1500 * k * R)) with hE
  have hE0 : 0 < E := Real.exp_pos _
  -- the cutoff term
  have h1 : 4 * n * Real.exp (-((R * n) ^ 2 / 2)) ≤ E := by
    have h4n : (4 * n : ℝ) ≤ Real.exp (4 * n) := by
      have := Real.add_one_le_exp (4 * n : ℝ)
      linarith
    have hRn : 600 * (n : ℝ) ≤ R * n := by nlinarith
    have hexp : 4 * (n : ℝ) + -((R * n) ^ 2 / 2) ≤ -(1 / 1500 * k * R) := by
      have hsq : 600 * (R * n) ≤ (R * n) ^ 2 := by nlinarith
      have hkR : (k : ℝ) * R ≤ n * R := mul_le_mul_of_nonneg_right hkn' hR0.le
      nlinarith
    calc 4 * n * Real.exp (-((R * n) ^ 2 / 2))
        ≤ Real.exp (4 * n) * Real.exp (-((R * n) ^ 2 / 2)) :=
          mul_le_mul_of_nonneg_right h4n (Real.exp_pos _).le
      _ = Real.exp (4 * n + -((R * n) ^ 2 / 2)) := (Real.exp_add _ _).symm
      _ ≤ E := Real.exp_le_exp.2 hexp
  -- the extrapolation terms
  have hcle : c ≤ Real.exp (ε * k * R) := by
    rcases hc0.eq_or_lt with h | h
    · rw [← h]
      exact (Real.exp_pos _).le
    · calc c = Real.exp (Real.log c) := (Real.exp_log h).symm
        _ ≤ _ := Real.exp_le_exp.2 hc
  have h1e : 1 ≤ Real.exp (ε * k * R) := Real.one_le_exp (by positivity)
  set y := k * R / 3000 - ε * k * R with hy
  have hkR : 5400 ≤ (k : ℝ) * R := by nlinarith
  have hεkR : ε * k * R ≤ 1 / 1000000 * (k * R) := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right hε' (by positivity)
  have hy1 : 179 / 100 ≤ y := by rw [hy]; nlinarith
  have hy4 : 4 ≤ Real.exp y := by
    have e1 := Real.exp_one_gt_d9
    have e2 := Real.add_one_le_exp (y - 1)
    have e3 : Real.exp y = Real.exp 1 * Real.exp (y - 1) := by rw [← Real.exp_add]; ring_nf
    have e4 : 0 < Real.exp (y - 1) := Real.exp_pos _
    nlinarith
  have h2 : 4 * Real.exp (ε * k * R) * Real.exp (-(k * R / 1000)) ≤ E := by
    have he : Real.exp (ε * k * R) * Real.exp (-(k * R / 1000)) = E * Real.exp (-y) := by
      rw [hE, ← Real.exp_add, ← Real.exp_add, hy]
      ring_nf
    have hey : 4 * Real.exp (-y) ≤ 1 := by
      rw [Real.exp_neg]
      have := Real.exp_pos y
      rw [mul_inv_le_iff₀ this]
      linarith
    calc 4 * Real.exp (ε * k * R) * Real.exp (-(k * R / 1000))
        = E * (4 * Real.exp (-y)) := by rw [mul_assoc, he]; ring
      _ ≤ E * 1 := mul_le_mul_of_nonneg_left hey hE0.le
      _ = E := mul_one E
  have hx0 : 0 ≤ Real.exp (-(k * R / 1000)) := (Real.exp_pos _).le
  have h3 : Real.exp (-(k * R / 1000)) + c * Real.exp (-(k * R / 1000)) ≤
      2 * Real.exp (ε * k * R) * Real.exp (-(k * R / 1000)) := by
    have : 1 + c ≤ 2 * Real.exp (ε * k * R) := by linarith
    nlinarith
  nlinarith

/-- (31.7) [low:H:7]: under the hypotheses of (31.4) [low:H:4] other than the second
perturbation, the first perturbation `X` is good except with probability `e^{-ckR}`. -/
theorem truncation_good :
    ∃ c : ℝ, 0 < c ∧ ∃ ε : ℝ, 0 < ε ∧ ∃ R₀ : ℝ, ∃ k₀ : ℕ,
      ∀ R : ℝ, R₀ ≤ R → ∀ k : ℕ, k₀ ≤ k → ∀ n : ℕ, k ≤ n → ∀ m : ℕ,
      ∀ (C : Matrix (Fin n) (Fin n) ℂ) (B : Matrix (Fin m) (Fin n) ℂ)
        (𝒟 : Finset (Finset (Fin n))) (U : Finset (Fin n) → Matrix (Fin n) (Fin k) ℂ)
        (d : Fin n → ℝ) (σ : ℝ) (w : Fin n → ℝ) (H ℓ : ℝ),
      0 < σ →
      Real.log n ≤ ε * R →
      Real.posLog (‖C‖ + ‖B‖) ≤ ε * R →
      Real.log 𝒟.card ≤ ε * k * R →
      (∀ D ∈ 𝒟, IsFrame (U D) D) →
      (∀ i, |d i| + σ * R * n ≤ w i) →
      Real.posLog (‖rdiag w‖ + ‖rdiag w⁻¹‖) ≤ ε * R →
      0 ≤ H →
      (H + 1) * logQ σ w ≤ ε * k * R →
      0 ≤ ℓ →
      (∀ D ∈ 𝒟, Real.exp (-ℓ) ≤ sv (B * U D) (k - 1)) →
      k * (1 + Real.posLog (‖B‖ * √(‖rdiag w‖ * ‖rdiag w⁻¹‖)) + ℓ) * logQ σ w ≤
        ε * k * R →
      ExteriorBudget k C w H →
      (Measure.pi fun _ : Fin n => gaussianReal 0 (σ ^ 2).toNNReal)
          {x | ¬ TruncGood k R σ C B 𝒟 d x} ≤
        ENNReal.ofReal (Real.exp (-(c * k * R))) := by
  obtain ⟨εA, hεA, hA⟩ := bordered_det_lower_event
  obtain ⟨εC, hεC, hC⟩ := det_lower_event
  refine ⟨1 / 1500, by norm_num, min (min εA εC) (1 / 1000000),
    lt_min (lt_min hεA hεC) (by norm_num), 600, 9, ?_⟩
  intro R hR k hk n hkn m C B 𝒟 U d σ w H ℓ hσ h1 h1' h2 hU hw h4 hH h5 hℓ hℓ' h6 h7
  have hε : 0 < min (min εA εC) (1 / 1000000 : ℝ) := lt_min (lt_min hεA hεC) (by norm_num)
  have hεA' : min (min εA εC) (1 / 1000000 : ℝ) ≤ εA :=
    (min_le_left _ _).trans (min_le_left _ _)
  have hεC' : min (min εA εC) (1 / 1000000 : ℝ) ≤ εC :=
    (min_le_left _ _).trans (min_le_right _ _)
  have hε6 : min (min εA εC) (1 / 1000000 : ℝ) ≤ 1 / 1000000 := min_le_right _ _
  have hV : ∀ D ∈ 𝒟, ∃ V : Matrix (Fin m) (Fin k) ℂ,
      Vᴴ * V = 1 ∧ V * Vᴴ * (B * U D) = B * U D :=
    fun D hD => exists_range_frame _ ((Real.exp_pos _).trans_le (hℓ' D hD))
  choose! V hV1 hV2 using hV
  -- the extrapolation event for every `D ∈ 𝒟`
  have hAev := fun D (hD : D ∈ 𝒟) =>
    hA _ hε hεA' R hR k hk n hkn m C B (U D) (V D) d σ w H ℓ hσ (hU D hD).1 (hV1 D hD)
      (hV2 D hD) hw hH h5 hℓ (hℓ' D hD) h6 h7
  -- the extrapolation event for `det L`
  have hCev := hC _ hε hεC' R hR k hk n hkn C d σ w H hσ hw hH h5 h7
  -- the coordinate cutoff
  have htail := coord_tail n σ (R * n) hσ (by positivity)
  -- off the three events, the good event holds
  have hgood : ∀ x : Fin n → ℝ, (∀ i, |x i| ≤ σ * R * n) →
      Real.exp (-(k * R / 400)) ≤ ‖(1 + rdiag (d + x) * C).det‖ →
      (∀ D ∈ 𝒟, Real.exp (-(k * R / 100)) ≤
        ‖(bordered (1 + rdiag (d + x) * C) (U D) ((V D)ᴴ * B)).det‖) →
      TruncGood k R σ C B 𝒟 d x := by
    intro x hx hdet hF
    have hL : IsUnit (1 + rdiag (d + x) * C).det :=
      isUnit_iff_ne_zero.mpr (norm_pos_iff.mp ((Real.exp_pos _).trans_le hdet))
    exact truncGood_of_sv R σ C B 𝒟 U d x (by omega) hkn hx hU hL
      (sv_lower_of_det_lower R _ C d x σ w H hR hk hkn hε hε6 hσ hw hx h4 hH h5 h7 hdet)
      (fun D hD => sv_resolvent_lower R _ C B (U D) (V D) d x σ w H ℓ hR hk hkn hε hε6 hσ
        (hU D hD).1 (hV1 D hD) hw hx hH h5 hℓ h6 h7 hL (hF D hD))
  -- the union bound over the cutoff, `det L` and the `|𝒟|` events
  set μ := Measure.pi fun _ : Fin n => gaussianReal 0 (σ ^ 2).toNNReal with hμ
  set Scut := {x : Fin n → ℝ | ¬ ∀ i, |x i| ≤ σ * (R * n)} with hScut
  set SC := {x : Fin n → ℝ | (∀ i, |x i| ≤ σ * R * n) ∧
    ‖(1 + rdiag (d + x) * C).det‖ < Real.exp (-(k * R / 400))} with hSC
  set SA := fun D => {x : Fin n → ℝ | (∀ i, |x i| ≤ σ * R * n) ∧
    ‖(bordered (1 + rdiag (d + x) * C) (U D) ((V D)ᴴ * B)).det‖ <
      Real.exp (-(k * R / 100))} with hSA
  have hsub : {x | ¬ TruncGood k R σ C B 𝒟 d x} ⊆ Scut ∪ SC ∪ ⋃ D ∈ 𝒟, SA D := by
    intro x hx
    by_contra hno
    simp only [Set.mem_union, Set.mem_iUnion, not_or, not_exists] at hno
    obtain ⟨⟨hcut, hdet⟩, hF⟩ := hno
    have hcut' : ∀ i, |x i| ≤ σ * R * n := by
      have := hcut
      simp only [hScut, Set.mem_ofPred_eq, not_not] at this
      intro i
      rw [mul_assoc]
      exact this i
    apply hx
    refine hgood x hcut' ?_ ?_
    · simp only [hSC, Set.mem_ofPred_eq, not_and, not_lt] at hdet
      exact hdet hcut'
    · intro D hD
      have := hF D hD
      simp only [hSA, Set.mem_ofPred_eq, not_and, not_lt] at this
      exact this hcut'
  have hcard : Real.log 𝒟.card ≤ min (min εA εC) (1 / 1000000 : ℝ) * k * R := h2
  have harith := union_arith R _ k n 𝒟.card (by linarith) hk hkn hε hε6 (Nat.cast_nonneg _) hcard
  have hx0 : 0 ≤ Real.exp (-(k * R / 1000)) := (Real.exp_pos _).le
  calc μ {x | ¬ TruncGood k R σ C B 𝒟 d x} ≤ μ (Scut ∪ SC ∪ ⋃ D ∈ 𝒟, SA D) := measure_mono hsub
    _ ≤ μ Scut + μ SC + ∑ D ∈ 𝒟, μ (SA D) := by
        refine (measure_union_le _ _).trans ?_
        gcongr
        · exact measure_union_le _ _
        · exact measure_biUnion_finset_le _ _
    _ ≤ ENNReal.ofReal (2 * n * Real.exp (-((R * n) ^ 2 / 2))) +
          ENNReal.ofReal (Real.exp (-(k * R / 1000))) +
          ∑ D ∈ 𝒟, ENNReal.ofReal (Real.exp (-(k * R / 1000))) := by
        gcongr with D hD
        exact hAev D hD
    _ = ENNReal.ofReal (2 * n * Real.exp (-((R * n) ^ 2 / 2)) + Real.exp (-(k * R / 1000)) +
          𝒟.card * Real.exp (-(k * R / 1000))) := by
        rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_add (by positivity) hx0,
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
    _ ≤ ENNReal.ofReal (Real.exp (-(1 / 1500 * k * R))) := ENNReal.ofReal_le_ofReal harith

/-! ### Checks -/

/-- The first nine columns of the identity of order ten. -/
local notation "trCols" => (Matrix.submatrix (1 : Matrix (Fin 10) (Fin 10) ℂ) id
  (Fin.castSucc : Fin 9 → Fin 10))

end Anderson2D.TwoGauss
