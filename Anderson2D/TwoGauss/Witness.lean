module

public import Anderson2D.TwoGauss.Net
public import Anderson2D.Return.JointSteps
public import Mathlib.Analysis.SpecialFunctions.Log.PosLog
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# The witness set and its reduction to a net

The coordinate inclusion, the witness set of (31.4) [low:H:4], the two-Gaussian law, the
closedness of the witness set, a net of a subspace, and the rows I, G of §31.4 [low:H:s4].
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace Anderson2D.TwoGauss

/-- The coordinate inclusion `1_D` of §31.3 [low:H:s3]. -/
def incl {n : ℕ} (D : Finset (Fin n)) : Matrix (Fin n) D ℂ :=
  fun i a => if i = a.1 then 1 else 0

/-- The exceptional set of (31.4) [low:H:4]: the pairs `(x, z)` for which some `η`, some
`f ∈ 𝒰` and some `D ∈ 𝒟` satisfy the three conditions, with `e^{R/100}` for `e^{o(R)}`. -/
def witnessSet {n m : ℕ} (R : ℝ) (C : Matrix (Fin n) (Fin n) ℂ) (B : Matrix (Fin m) (Fin n) ℂ)
    (𝒟 : Finset (Finset (Fin n))) (d : Fin n → ℝ) (𝒰 : Submodule ℂ (EuclideanSpace ℂ (Fin n))) :
    Set ((Fin n → ℝ) × (Fin n → ℝ)) :=
  {p | ∃ η : EuclideanSpace ℂ (Fin n), ∃ f ∈ 𝒰, ∃ D ∈ 𝒟,
    ‖η‖ + ‖f‖ ≤ Real.exp (R / 100) ∧
    ‖toEuclideanLin B η‖ +
        ‖toEuclideanLin (1 + rdiag (d + p.1) * C + rdiag p.2 * C) η - f‖ ≤
      Real.exp (-(90 * R)) ∧
    ∀ i ∈ D, Real.exp (-R) ≤ ‖toEuclideanLin C η i‖}

/-- The joint law of `(X, Z)` in §31.1 [low:H:s1]: independent centered coordinates with
standard deviations `σ` and `e^{-20R}`. -/
def twoGaussLaw (n : ℕ) (σ R : ℝ) : Measure ((Fin n → ℝ) × (Fin n → ℝ)) :=
  (Measure.pi fun _ : Fin n => gaussianReal 0 (σ ^ 2).toNNReal).prod
    (Measure.pi fun _ : Fin n => gaussianReal 0 (Real.exp (-(40 * R))).toNNReal)

/-- The map of a matrix product is the composition of the maps. -/
private theorem witness_tl_mul {l m o : Type*} [Fintype m] [DecidableEq m] [Fintype o]
    [DecidableEq o] (A : Matrix l m ℂ) (B : Matrix m o ℂ) (v : EuclideanSpace ℂ o) :
    toEuclideanLin (A * B) v = toEuclideanLin A (toEuclideanLin B v) := by
  rw [toEuclideanLin, Matrix.toLpLin_mul_same]
  rfl

/-- The operator bound `‖A v‖ ≤ ‖A‖ ‖v‖` for the `L²` operator norm. -/
private theorem witness_norm_tl_le {m o : Type*} [Fintype m] [Fintype o] [DecidableEq o]
    (A : Matrix m o ℂ) (v : EuclideanSpace ℂ o) :
    ‖toEuclideanLin A v‖ ≤ ‖A‖ * ‖v‖ :=
  (toEuclideanLin (n := o) (m := m) (𝕜 := ℂ)).trans LinearMap.toContinuousLinearMap A
    |>.le_opNorm v

/-- Products of exponential bounds. -/
private theorem witness_mul_le_exp {a b s t : ℝ} (ha : 0 ≤ a) (has : a ≤ Real.exp s)
    (hbt : b ≤ Real.exp t) : a * b ≤ Real.exp (s + t) := by
  rw [Real.exp_add]
  exact (mul_le_mul_of_nonneg_left hbt ha).trans
    (mul_le_mul_of_nonneg_right has (Real.exp_pos _).le)

/-- Sums of two exponential bounds, with `2 ≤ e`. -/
private theorem witness_add_le_exp {a b s : ℝ} (ha : a ≤ Real.exp s) (hb : b ≤ Real.exp s) :
    a + b ≤ Real.exp (s + 1) := by
  rw [Real.exp_add]
  have h1 := Real.add_one_le_exp 1
  nlinarith [mul_nonneg (Real.exp_pos s).le (by linarith : (0 : ℝ) ≤ Real.exp 1 - 2)]

/-- Monotonicity of an exponential bound in the exponent. -/
private theorem witness_le_exp_of_le {a s t : ℝ} (ha : a ≤ Real.exp s) (hst : s ≤ t) :
    a ≤ Real.exp t :=
  ha.trans (Real.exp_le_exp.mpr hst)

/-- The exceptional set of (31.4) [low:H:4] is closed. -/
theorem witnessSet_isClosed {n m : ℕ} (R : ℝ) (C : Matrix (Fin n) (Fin n) ℂ)
    (B : Matrix (Fin m) (Fin n) ℂ) (𝒟 : Finset (Finset (Fin n))) (d : Fin n → ℝ)
    (𝒰 : Submodule ℂ (EuclideanSpace ℂ (Fin n))) :
    IsClosed (witnessSet R C B 𝒟 d 𝒰) := by
  classical
  let K : Set (EuclideanSpace ℂ (Fin n) × EuclideanSpace ℂ (Fin n)) :=
    {q | q.2 ∈ 𝒰 ∧ ‖q.1‖ + ‖q.2‖ ≤ Real.exp (R / 100)}
  have hKc : IsCompact K := by
    refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
    · exact ((Submodule.isClosed_of_finiteDimensional 𝒰).preimage continuous_snd).inter
        (isClosed_le (continuous_fst.norm.add continuous_snd.norm) continuous_const)
    · refine (Metric.isBounded_closedBall (x := 0) (r := Real.exp (R / 100))).subset ?_
      intro q hq
      rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def]
      exact max_le (by linarith [hq.2, norm_nonneg q.2]) (by linarith [hq.2, norm_nonneg q.1])
  have : CompactSpace K := isCompact_iff_compactSpace.mp hKc
  let S : Finset (Fin n) → Set (((Fin n → ℝ) × (Fin n → ℝ)) × K) := fun D =>
    {w | ‖toEuclideanLin B w.2.val.fst‖ +
        ‖toEuclideanLin (1 + rdiag (d + w.1.fst) * C + rdiag w.1.snd * C) w.2.val.fst -
          w.2.val.snd‖ ≤ Real.exp (-(90 * R))} ∩
      {w | ∀ i ∈ D, Real.exp (-R) ≤ ‖toEuclideanLin C w.2.val.fst i‖}
  have hη : Continuous fun w : ((Fin n → ℝ) × (Fin n → ℝ)) × K => w.2.val.fst :=
    continuous_fst.comp (continuous_subtypeVal.comp continuous_snd)
  have hf : Continuous fun w : ((Fin n → ℝ) × (Fin n → ℝ)) × K => w.2.val.snd :=
    continuous_snd.comp (continuous_subtypeVal.comp continuous_snd)
  have hS : ∀ D, IsClosed (S D) := by
    intro D
    refine IsClosed.inter (isClosed_le ?_ continuous_const) ?_
    · refine ((toEuclideanLin B).continuous_of_finiteDimensional.comp hη).norm.add
        (Continuous.norm (Continuous.sub ?_ hf))
      change Continuous fun w : ((Fin n → ℝ) × (Fin n → ℝ)) × K =>
        WithLp.toLp 2 ((1 + rdiag (d + w.1.fst) * C + rdiag w.1.snd * C) *ᵥ
          WithLp.ofLp w.2.val.fst)
      refine (PiLp.continuous_toLp 2 _).comp (Continuous.matrix_mulVec ?_
        ((PiLp.continuous_ofLp 2 _).comp hη))
      unfold rdiag
      refine (continuous_const.add ((Continuous.matrix_diagonal ?_).matrix_mul
        continuous_const)).add ((Continuous.matrix_diagonal ?_).matrix_mul continuous_const)
      · exact continuous_pi fun i => Complex.continuous_ofReal.comp
          ((continuous_apply i).comp (continuous_const.add (continuous_fst.comp continuous_fst)))
      · exact continuous_pi fun i => Complex.continuous_ofReal.comp
          ((continuous_apply i).comp (continuous_snd.comp continuous_fst))
    · simp only [Set.ofPred_forall]
      refine isClosed_iInter fun i => isClosed_iInter fun _ => isClosed_le continuous_const ?_
      exact (((continuous_apply i).comp (PiLp.continuous_ofLp 2 _)).comp
        ((toEuclideanLin C).continuous_of_finiteDimensional.comp hη)).norm
  have heq : witnessSet R C B 𝒟 d 𝒰 = ⋃ D ∈ 𝒟, Prod.fst '' S D := by
    ext p
    simp only [witnessSet, S, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_image, Set.mem_inter_iff]
    constructor
    · rintro ⟨η, f, hf, D, hD, h1, h2, h3⟩
      exact ⟨D, hD, ⟨p, ⟨(η, f), hf, h1⟩⟩, ⟨h2, h3⟩, rfl⟩
    · rintro ⟨D, hD, ⟨p', q⟩, ⟨h2, h3⟩, rfl⟩
      exact ⟨q.val.fst, q.val.snd, q.prop.left, D, hD, q.prop.right, h2, h3⟩
  rw [heq]
  exact isClosed_biUnion_finset fun D _ => isClosedMap_fst_of_compactSpace _ (hS D)

/-- The nets of §31.4 [low:H:s4]: the `r`-ball of a complex subspace `V` of `ℂⁿ` has a
`δ`-net of at most `(3r/δ)^{2 dim V}` points when `0 < δ ≤ r`. -/
theorem exists_subspace_net {n : ℕ} (V : Submodule ℂ (EuclideanSpace ℂ (Fin n))) (r δ : ℝ)
    (hδ : 0 < δ) (hδr : δ ≤ r) :
    ∃ N : Finset (EuclideanSpace ℂ (Fin n)),
      (N.card : ℝ) ≤ (3 * r / δ) ^ (2 * Module.finrank ℂ V) ∧
      ∀ f ∈ V, ‖f‖ ≤ r → ∃ g ∈ N, ‖f - g‖ ≤ δ := by
  classical
  let _ : InnerProductSpace ℝ V := InnerProductSpace.complexToReal
  have : FiniteDimensional ℝ V := FiniteDimensional.complexToReal V
  obtain ⟨N, hN, hnet⟩ := exists_ball_net (E := V) r δ hδ hδr
  refine ⟨N.map (Function.Embedding.subtype _), ?_, fun f hf hfr => ?_⟩
  · rw [Finset.card_map, ← finrank_real_of_complex V]
    exact hN
  · obtain ⟨y, hy, hxy⟩ := hnet ⟨f, hf⟩ hfr
    exact ⟨y, Finset.mem_map_of_mem _ hy, hxy⟩

/-- The witness of §31.4 [low:H:s4]: let `J` satisfy `‖J‖ ≤ e^R` with `J L` an orthogonal
projection, let `|z_i| ≤ R n e^{-20R}`, and let `Nf`, `Nv` be `e^{-40R}`-nets of the
`e^{R/100}`-balls of `𝒰` and of `ker (J L)`. Every point `(x, z)` of the exceptional set of
(31.4) [low:H:4] then gives net points `f`, `v` and `D ∈ 𝒟` such that `ω = C (J f + v)`
has `min_{i ∈ D} |ω_i| ≥ e^{-R}/2` and `‖B (J f + v) - B J (diag ω) z‖ ≤ e^{-34R}`. -/
theorem witness_net_reduction {n m : ℕ} (R ε : ℝ) (C : Matrix (Fin n) (Fin n) ℂ)
    (B : Matrix (Fin m) (Fin n) ℂ) (𝒟 : Finset (Finset (Fin n))) (d : Fin n → ℝ)
    (𝒰 : Submodule ℂ (EuclideanSpace ℂ (Fin n))) (J : Matrix (Fin n) (Fin n) ℂ)
    (Nf Nv : Finset (EuclideanSpace ℂ (Fin n))) (x z : Fin n → ℝ)
    (hR : 600 ≤ R) (hε : 0 < ε) (hε' : ε ≤ 1 / 1000000) (h1 : Real.log n ≤ ε * R)
    (h1' : Real.posLog (‖C‖ + ‖B‖) ≤ ε * R) (hJ : ‖J‖ ≤ Real.exp R)
    (hJh : (J * (1 + rdiag (d + x) * C)).IsHermitian)
    (hJi : J * (1 + rdiag (d + x) * C) * (J * (1 + rdiag (d + x) * C)) =
      J * (1 + rdiag (d + x) * C))
    (hz : ∀ i, |z i| ≤ Real.exp (-(20 * R)) * (R * n))
    (hNf : ∀ f ∈ 𝒰, ‖f‖ ≤ Real.exp (R / 100) →
      ∃ g ∈ Nf, ‖f - g‖ ≤ Real.exp (-(40 * R)))
    (hNv : ∀ v ∈ LinearMap.ker (toEuclideanLin (J * (1 + rdiag (d + x) * C))),
      ‖v‖ ≤ Real.exp (R / 100) → ∃ g ∈ Nv, ‖v - g‖ ≤ Real.exp (-(40 * R)))
    (hxz : (x, z) ∈ witnessSet R C B 𝒟 d 𝒰) :
    ∃ f ∈ Nf, ∃ v ∈ Nv, ∃ D ∈ 𝒟,
      (∀ i ∈ D, Real.exp (-R) / 2 ≤ ‖toEuclideanLin C (toEuclideanLin J f + v) i‖) ∧
      ‖toEuclideanLin B (toEuclideanLin J f + v) -
          toEuclideanLin (B * J * diagonal fun i => toEuclideanLin C (toEuclideanLin J f + v) i)
            (WithLp.toLp 2 fun i => (z i : ℂ))‖ ≤ Real.exp (-(34 * R)) := by
  classical
  simp only [witnessSet, Set.mem_ofPred_eq] at hxz
  obtain ⟨η, f, hf, D, hD, hnorm, hres, hmin⟩ := hxz
  have hRpos : 0 < R := by linarith
  have hεR : ε * R ≤ R / 100 := by nlinarith
  -- the norms of `C`, `B`, the dimension, and the cutoff on `z`
  have hCB : ‖C‖ + ‖B‖ ≤ Real.exp (R / 100) := by
    rcases (add_nonneg (norm_nonneg C) (norm_nonneg B)).eq_or_lt with h0 | hpos
    · rw [← h0]; exact (Real.exp_pos _).le
    · calc ‖C‖ + ‖B‖ = Real.exp (Real.log (‖C‖ + ‖B‖)) := (Real.exp_log hpos).symm
        _ ≤ Real.exp (R / 100) := Real.exp_le_exp.mpr (by
            have : Real.log (‖C‖ + ‖B‖) ≤ Real.posLog (‖C‖ + ‖B‖) := le_max_right _ _
            linarith)
  have hCn : ‖C‖ ≤ Real.exp (R / 100) := by linarith [norm_nonneg B]
  have hBn : ‖B‖ ≤ Real.exp (R / 100) := by linarith [norm_nonneg C]
  have hn : (n : ℝ) ≤ Real.exp (R / 100) := by
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · rw [h0, Nat.cast_zero]; exact (Real.exp_pos _).le
    · have hn0 : (0 : ℝ) < n := by exact_mod_cast hpos
      calc (n : ℝ) = Real.exp (Real.log n) := (Real.exp_log hn0).symm
        _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
  have hRe : R ≤ Real.exp (R / 10) := by
    have h := Real.quadratic_le_exp_of_nonneg (x := R / 10) (by positivity)
    nlinarith
  have hZ : ‖rdiag z‖ ≤ Real.exp (-(39 * R / 2)) := by
    have hRn : R * n ≤ Real.exp (R / 10 + R / 100) :=
      witness_mul_le_exp hRpos.le hRe hn
    have hzi : ∀ i, |z i| ≤ Real.exp (-(39 * R / 2)) := fun i =>
      witness_le_exp_of_le ((hz i).trans
        (by rw [mul_comm]; exact witness_mul_le_exp (by positivity) hRn le_rfl))
        (by linarith)
    rw [rdiag, l2_opNorm_diagonal]
    refine (pi_norm_le_iff_of_nonneg (Real.exp_pos _).le).2 fun i => ?_
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact hzi i
  -- the witness and the projection `P = J L`
  set L : Matrix (Fin n) (Fin n) ℂ := 1 + rdiag (d + x) * C with hL
  set P : Matrix (Fin n) (Fin n) ℂ := J * L with hP
  clear_value P L
  have hη : ‖η‖ ≤ Real.exp (R / 100) := by linarith [norm_nonneg f]
  have hfn : ‖f‖ ≤ Real.exp (R / 100) := by linarith [norm_nonneg η]
  obtain ⟨r, hr_def⟩ : ∃ r, r = toEuclideanLin (L + rdiag z * C) η - f := ⟨_, rfl⟩
  rw [← hr_def] at hres
  have hr : ‖r‖ ≤ Real.exp (-(90 * R)) := by
    linarith [norm_nonneg (toEuclideanLin B η)]
  have hBη : ‖toEuclideanLin B η‖ ≤ Real.exp (-(90 * R)) := by linarith [norm_nonneg r]
  have hLη : toEuclideanLin L η =
      f + r - toEuclideanLin (rdiag z) (toEuclideanLin C η) := by
    rw [hr_def, map_add, LinearMap.add_apply, witness_tl_mul]
    abel
  obtain ⟨v, hv_def⟩ : ∃ v, v = η - toEuclideanLin P η := ⟨_, rfl⟩
  have hPP : toEuclideanLin P (toEuclideanLin P η) = toEuclideanLin P η := by
    rw [← witness_tl_mul, hJi]
  have hvker : v ∈ LinearMap.ker (toEuclideanLin P) := by
    rw [LinearMap.mem_ker, hv_def, map_sub, hPP, sub_self]
  have hsymm : ∀ a b : EuclideanSpace ℂ (Fin n),
      inner ℂ (toEuclideanLin P a) b = inner ℂ a (toEuclideanLin P b) := by
    intro a b
    have h : toEuclideanLin P = LinearMap.adjoint (toEuclideanLin P) := by
      rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hJh.eq]
    conv_rhs => rw [h]
    rw [LinearMap.adjoint_inner_right]
  have hvη : ‖v‖ ≤ ‖η‖ := by
    have hP0 : toEuclideanLin P v = 0 := LinearMap.mem_ker.mp hvker
    have h0 : inner ℂ v (toEuclideanLin P η) = 0 := by
      rw [← hsymm, hP0, inner_zero_left]
    have h2 : inner ℂ v (η - toEuclideanLin P η) = inner ℂ v η := by
      rw [inner_sub_right, h0, sub_zero]
    rw [← hv_def] at h2
    have h3 : ‖v‖ ^ 2 ≤ ‖v‖ * ‖η‖ := by
      have h4 := re_inner_le_norm (𝕜 := ℂ) v η
      rw [← h2, inner_self_eq_norm_sq_to_K] at h4
      simpa [← Complex.ofReal_pow] using h4
    nlinarith [norm_nonneg v, norm_nonneg η]
  have hvn : ‖v‖ ≤ Real.exp (R / 100) := hvη.trans hη
  obtain ⟨f', hf'N, hff'⟩ := hNf f hf hfn
  obtain ⟨v', hv'N, hvv'⟩ := hNv v hvker hvn
  refine ⟨f', hf'N, v', hv'N, D, hD, ?_⟩
  -- the reduction to the net point
  set u := toEuclideanLin J f + v with hu
  set u' := toEuclideanLin J f' + v' with hu'
  set ω := toEuclideanLin C u' with hω
  have key1 : η - u = toEuclideanLin J (r - toEuclideanLin (rdiag z) (toEuclideanLin C η)) := by
    have hPη : toEuclideanLin P η = toEuclideanLin J (toEuclideanLin L η) := by
      rw [hP, witness_tl_mul]
    rw [hu, hv_def, hPη, hLη]
    simp only [map_sub, map_add]
    abel
  have hZc : ‖toEuclideanLin (rdiag z) (toEuclideanLin C η)‖ ≤
      Real.exp (-(39 * R / 2) + R / 50) := by
    refine (witness_norm_tl_le _ _).trans ?_
    refine witness_le_exp_of_le (witness_mul_le_exp (norm_nonneg _) hZ
      ((witness_norm_tl_le _ _).trans (witness_mul_le_exp (norm_nonneg _) hCn hη))) ?_
    linarith
  have hηu : ‖η - u‖ ≤ Real.exp (-(18 * R)) := by
    rw [key1]
    refine (witness_norm_tl_le _ _).trans ?_
    have hsum : ‖r - toEuclideanLin (rdiag z) (toEuclideanLin C η)‖ ≤
        Real.exp (-(39 * R / 2) + R / 50 + 1) :=
      (norm_sub_le _ _).trans (witness_add_le_exp
        (witness_le_exp_of_le hr (by linarith)) hZc)
    exact witness_le_exp_of_le (witness_mul_le_exp (norm_nonneg _) hJ hsum) (by linarith)
  have huu' : ‖u' - u‖ ≤ Real.exp (-(38 * R)) := by
    have he : u' - u = toEuclideanLin J (f' - f) + (v' - v) := by
      rw [hu, hu', map_sub]; abel
    rw [he]
    have h1 : ‖toEuclideanLin J (f' - f)‖ ≤ Real.exp (-(39 * R)) := by
      refine (witness_norm_tl_le _ _).trans ?_
      rw [norm_sub_rev]
      exact witness_le_exp_of_le (witness_mul_le_exp (norm_nonneg _) hJ hff') (by linarith)
    have h2 : ‖v' - v‖ ≤ Real.exp (-(39 * R)) := by
      rw [norm_sub_rev]; exact witness_le_exp_of_le hvv' (by linarith)
    exact witness_le_exp_of_le ((norm_add_le _ _).trans (witness_add_le_exp h1 h2))
      (by linarith)
  have hu'η : ‖u' - η‖ ≤ Real.exp (-(18 * R) + 1) := by
    have he : u' - η = (u' - u) - (η - u) := by abel
    rw [he]
    exact (norm_sub_le _ _).trans
      (witness_add_le_exp (witness_le_exp_of_le huu' (by linarith)) hηu)
  have hωC : ‖ω - toEuclideanLin C η‖ ≤ Real.exp (-(17 * R)) := by
    rw [hω, ← map_sub]
    refine (witness_norm_tl_le _ _).trans ?_
    exact witness_le_exp_of_le (witness_mul_le_exp (norm_nonneg _) hCn hu'η) (by linarith)
  constructor
  · intro i hi
    have h1 := hmin i hi
    have h2 : ‖toEuclideanLin C η i‖ - ‖ω i‖ ≤ ‖ω - toEuclideanLin C η‖ := by
      rw [norm_sub_rev]
      refine (norm_sub_norm_le _ _).trans ?_
      have := PiLp.norm_apply_le (toEuclideanLin C η - ω) i
      rwa [PiLp.sub_apply] at this
    have h3 : Real.exp (-(17 * R)) + Real.exp (-(17 * R)) ≤ Real.exp (-R) :=
      witness_le_exp_of_le (witness_add_le_exp le_rfl le_rfl) (by linarith)
    linarith
  · have hdiag : toEuclideanLin (B * J * diagonal fun i => ω i)
        (WithLp.toLp 2 fun i => (z i : ℂ)) =
        toEuclideanLin B (toEuclideanLin J (toEuclideanLin (rdiag z) ω)) := by
      rw [witness_tl_mul, witness_tl_mul]
      congr 2
      ext i
      simp [rdiag, Matrix.toLpLin_apply, mulVec_diagonal, mul_comm]
    rw [hdiag]
    have e1 : toEuclideanLin B η - toEuclideanLin B u =
        toEuclideanLin B (toEuclideanLin J r) -
          toEuclideanLin B (toEuclideanLin J (toEuclideanLin (rdiag z) (toEuclideanLin C η))) := by
      rw [← map_sub, key1, map_sub, map_sub]
    have hid : toEuclideanLin B u' -
        toEuclideanLin B (toEuclideanLin J (toEuclideanLin (rdiag z) ω)) =
        toEuclideanLin B (u' - u) - toEuclideanLin B (toEuclideanLin J r) + toEuclideanLin B η +
          toEuclideanLin B (toEuclideanLin J (toEuclideanLin (rdiag z)
            (toEuclideanLin C η - ω))) := by
      rw [← sub_eq_zero]
      have h : toEuclideanLin B u' -
            toEuclideanLin B (toEuclideanLin J (toEuclideanLin (rdiag z) ω)) -
          (toEuclideanLin B (u' - u) - toEuclideanLin B (toEuclideanLin J r) +
            toEuclideanLin B η + toEuclideanLin B (toEuclideanLin J (toEuclideanLin (rdiag z)
              (toEuclideanLin C η - ω)))) =
          -((toEuclideanLin B η - toEuclideanLin B u) -
            (toEuclideanLin B (toEuclideanLin J r) -
              toEuclideanLin B (toEuclideanLin J (toEuclideanLin (rdiag z)
                (toEuclideanLin C η))))) := by
        simp only [map_sub]
        abel
      rw [h, e1, sub_self, neg_zero]
    rw [hid]
    have t1 : ‖toEuclideanLin B (u' - u)‖ ≤ Real.exp (-(35 * R)) :=
      (witness_norm_tl_le _ _).trans (witness_le_exp_of_le
        (witness_mul_le_exp (norm_nonneg _) hBn huu') (by linarith))
    have t2 : ‖toEuclideanLin B (toEuclideanLin J r)‖ ≤ Real.exp (-(35 * R)) :=
      (witness_norm_tl_le _ _).trans (witness_le_exp_of_le
        (witness_mul_le_exp (norm_nonneg _) hBn ((witness_norm_tl_le _ _).trans
          (witness_mul_le_exp (norm_nonneg _) hJ hr))) (by linarith))
    have t3 : ‖toEuclideanLin B η‖ ≤ Real.exp (-(35 * R)) :=
      witness_le_exp_of_le hBη (by linarith)
    have t4 : ‖toEuclideanLin B (toEuclideanLin J (toEuclideanLin (rdiag z)
        (toEuclideanLin C η - ω)))‖ ≤ Real.exp (-(35 * R)) := by
      have hω' : ‖toEuclideanLin C η - ω‖ ≤ Real.exp (-(17 * R)) := by
        rw [norm_sub_rev]; exact hωC
      refine (witness_norm_tl_le _ _).trans (witness_le_exp_of_le
        (witness_mul_le_exp (norm_nonneg _) hBn ((witness_norm_tl_le _ _).trans
          (witness_mul_le_exp (norm_nonneg _) hJ ((witness_norm_tl_le _ _).trans
            (witness_mul_le_exp (norm_nonneg _) hZ hω'))))) (by linarith))
    have h12 := witness_add_le_exp t1 t2
    have h34 := witness_add_le_exp t3 t4
    have hall := witness_le_exp_of_le (witness_add_le_exp h12 h34) (by linarith :
      -(35 * R) + 1 + 1 ≤ -(34 * R))
    calc _ ≤ ‖toEuclideanLin B (u' - u) - toEuclideanLin B (toEuclideanLin J r) +
            toEuclideanLin B η‖ + ‖toEuclideanLin B (toEuclideanLin J (toEuclideanLin (rdiag z)
              (toEuclideanLin C η - ω)))‖ := norm_add_le _ _
      _ ≤ ‖toEuclideanLin B (u' - u) - toEuclideanLin B (toEuclideanLin J r)‖ +
            ‖toEuclideanLin B η‖ + ‖toEuclideanLin B (toEuclideanLin J (toEuclideanLin (rdiag z)
              (toEuclideanLin C η - ω)))‖ := by gcongr; exact norm_add_le _ _
      _ ≤ _ := by
        have := norm_sub_le (toEuclideanLin B (u' - u)) (toEuclideanLin B (toEuclideanLin J r))
        linarith

/-- Compression of singular values by a map of norm at most `c` on the right. -/
private theorem witness_singularValues_comp_le {E E' F : Type*} [NormedAddCommGroup E]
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

/-- The inclusion `1_D` satisfies `1_Dᴴ 1_D = I`. -/
private theorem incl_conjTranspose_mul_self {n : ℕ} (D : Finset (Fin n)) :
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

/-- The inclusion `1_D` is an isometry. -/
private theorem incl_norm_apply {n : ℕ} (D : Finset (Fin n)) (y : EuclideanSpace ℂ D) :
    ‖toEuclideanLin (incl D) y‖ = ‖y‖ := by
  have h : inner ℂ (toEuclideanLin (incl D) y) (toEuclideanLin (incl D) y) = inner ℂ y y := by
    rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      ← witness_tl_mul, incl_conjTranspose_mul_self]
    simp
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
  have h2 : ‖toEuclideanLin (incl D) y‖ ^ 2 = ‖y‖ ^ 2 := by exact_mod_cast h
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h2

/-- One net point of §31.4 [low:H:s4]: if `s_{⌊.48k⌋}(B J 1_D) ≥ e^{-R}` and
`min_{i ∈ D} |ω_i| ≥ e^{-R}/2`, then for every `a` the Gaussian `Z` with coordinates of
standard deviation `e^{-20R}` has `‖a - B J (diag ω) Z‖ ≤ e^{-34R}` with probability at most
`e^{-4kR}`. -/
theorem smallBall_net_point {n m : ℕ} (R : ℝ) (k : ℕ) (B : Matrix (Fin m) (Fin n) ℂ)
    (J : Matrix (Fin n) (Fin n) ℂ) (D : Finset (Fin n)) (ω : Fin n → ℂ)
    (a : EuclideanSpace ℂ (Fin m)) (hR : 600 ≤ R) (hk : 9 ≤ k)
    (hJ : Real.exp (-R) ≤ sv (B * J * incl D) (12 * k / 25 - 1))
    (hω : ∀ i ∈ D, Real.exp (-R) / 2 ≤ ‖ω i‖) :
    (Measure.pi fun _ : Fin n => gaussianReal 0 (Real.exp (-(40 * R))).toNNReal)
        {z | ‖a - toEuclideanLin (B * J * diagonal ω) (WithLp.toLp 2 fun i => (z i : ℂ))‖ ≤
          Real.exp (-(34 * R))} ≤
      ENNReal.ofReal (Real.exp (-(4 * k * R))) := by
  classical
  have hRpos : 0 < R := by linarith
  set q := 12 * k / 25 with hq_def
  have hq4 : 4 ≤ q := by omega
  have hq11 : 4 * k ≤ 11 * q := by omega
  set M : Matrix (Fin m) (Fin n) ℂ := B * J * diagonal ω with hM
  -- the compression `B J 1_D = M 1_D (diag ω_D)⁻¹`
  have hω0 : ∀ a : D, ω a ≠ 0 := fun a h => by
    have h1 := hω a a.prop
    rw [h, norm_zero] at h1
    have h2 : 0 < Real.exp (-R) / 2 := by positivity
    linarith
  set S : Matrix (Fin n) D ℂ := incl D * diagonal fun a : D => (ω a)⁻¹ with hS
  have hdi : diagonal ω * (incl D * diagonal fun a : D => (ω a)⁻¹) = incl D := by
    refine Matrix.ext fun i a => ?_
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
    simp only [incl]
    by_cases h : i = a.val
    · subst h
      simp [hω0 a]
    · simp [h]
  have hMS : M * S = B * J * incl D := by
    rw [hM, hS, Matrix.mul_assoc (B * J), hdi]
  have hSn : ∀ y : EuclideanSpace ℂ D, ‖toEuclideanLin S y‖ ≤ 2 * Real.exp R * ‖y‖ := by
    intro y
    rw [hS, witness_tl_mul, incl_norm_apply]
    refine (witness_norm_tl_le _ _).trans ?_
    gcongr
    rw [l2_opNorm_diagonal]
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun a => ?_
    rw [norm_inv]
    have hpos : 0 < ‖ω a‖ := norm_pos_iff.mpr (hω0 a)
    rw [inv_le_comm₀ hpos (by positivity)]
    have h2 : (2 * Real.exp R)⁻¹ = Real.exp (-R) / 2 := by
      rw [Real.exp_neg]
      field_simp
    rw [h2]
    exact hω a a.prop
  have hcomp : sv (B * J * incl D) (q - 1) ≤ 2 * Real.exp R * sv M (q - 1) := by
    unfold sv
    have h : toEuclideanLin (B * J * incl D) = toEuclideanLin M ∘ₗ toEuclideanLin S := by
      rw [← hMS]
      exact LinearMap.ext fun y => witness_tl_mul _ _ _
    rw [h]
    exact witness_singularValues_comp_le _ _ _ (by positivity) hSn _
  -- the real protected subspace
  set s : ℝ := Real.exp (-R) / (2 * Real.exp R) with hs_def
  have hs : 0 < s := by positivity
  have hsv : s ≤ sv M (q - 1) := by
    rw [hs_def, div_le_iff₀ (by positivity)]
    have h := hJ.trans hcomp
    linarith
  obtain ⟨W, hWdim, hW⟩ := real_protected_of_sv M q s hs (by omega) hsv
  -- the small-ball bound for the scaled standard Gaussian
  set σ : ℝ := Real.exp (-(20 * R)) with hσ_def
  set ε : ℝ := Real.exp (-(34 * R)) with hε_def
  have hσ : 0 < σ := Real.exp_pos _
  have hsmall := Anderson2D.Return.smallBall_of_protected (E := EuclideanSpace ℝ (Fin n))
    (F := EuclideanSpace ℂ (Fin m)) (net_realT M) (-a) W (s / √2) σ ε (by positivity) hσ
    (Real.exp_pos _).le (fun v hv => hW v hv)
  have hgauss : (gaussianReal 0 1).map (σ * ·) =
      gaussianReal 0 (Real.exp (-(40 * R))).toNNReal := by
    rw [gaussianReal_map_const_mul, mul_zero, mul_one]
    congr 1
    apply NNReal.eq
    rw [NNReal.coe_mk, Real.coe_toNNReal _ (Real.exp_pos _).le, hσ_def, sq, ← Real.exp_add]
    ring_nf
  have hpi : (Measure.pi fun _ : Fin n => gaussianReal 0 1).map (fun x i => σ * x i) =
      Measure.pi fun _ : Fin n => gaussianReal 0 (Real.exp (-(40 * R))).toNNReal := by
    rw [Measure.pi_map_pi (f := fun _ => (σ * ·))
      (fun _ => (measurable_const_mul σ).aemeasurable), hgauss]
  have hA : MeasurableSet {z : Fin n → ℝ |
      ‖a - toEuclideanLin M (WithLp.toLp 2 fun i => (z i : ℂ))‖ ≤ ε} := by
    refine (isClosed_le (Continuous.norm (continuous_const.sub ?_))
      continuous_const).measurableSet
    exact (toEuclideanLin M).continuous_of_finiteDimensional.comp ((PiLp.continuous_toLp 2 _).comp
      (continuous_pi fun i => Complex.continuous_ofReal.comp (continuous_apply i)))
  have hS2 : MeasurableSet {x : EuclideanSpace ℝ (Fin n) | ‖-a + net_realT M x‖ ≤ ε} :=
    (isClosed_le (Continuous.norm (continuous_const.add
      (net_realT M).continuous_of_finiteDimensional)) continuous_const).measurableSet
  have hmeasg : Measurable (fun x : Fin n → ℝ => fun i => σ * x i) := by fun_prop
  rw [← map_pi_eq_stdGaussian, Measure.map_map (measurable_const_smul σ)
    (WithLp.measurable_toLp 2 _), Measure.map_apply ((measurable_const_smul σ).comp
      (WithLp.measurable_toLp 2 _)) hS2] at hsmall
  rw [← hpi, Measure.map_apply hmeasg hA]
  have hset : (fun x : Fin n → ℝ => fun i => σ * x i) ⁻¹'
      {z : Fin n → ℝ | ‖a - toEuclideanLin M (WithLp.toLp 2 fun i => (z i : ℂ))‖ ≤ ε} =
      ((fun x => σ • x) ∘ WithLp.toLp 2) ⁻¹'
        {x : EuclideanSpace ℝ (Fin n) | ‖-a + net_realT M x‖ ≤ ε} := by
    ext y
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Function.comp_apply]
    rw [neg_add_eq_sub, norm_sub_rev]
    rfl
  rw [hset]
  refine hsmall.trans (ENNReal.ofReal_le_ofReal ?_)
  -- the exponent: `(2√2 e^{-12R})^{⌊.48k⌋} ≤ e^{-4kR}`
  have hρ0 : 0 ≤ ε / (s / √2 * σ) := by positivity
  have h2 : 2 * √2 ≤ Real.exp R := by
    have h3 := Real.add_one_le_exp R
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
  have hρ : ε / (s / √2 * σ) ≤ Real.exp (-(11 * R)) := by
    have hsq : (0 : ℝ) < √2 := by positivity
    have e1 : ε / (s / √2 * σ) = 2 * √2 * Real.exp (-(12 * R)) := by
      have k1 : Real.exp (-(34 * R)) = Real.exp (-R) ^ 34 := by
        rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
      have k2 : Real.exp (-(20 * R)) = Real.exp (-R) ^ 20 := by
        rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
      have k3 : Real.exp (-(12 * R)) = Real.exp (-R) ^ 12 := by
        rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
      have k4 : Real.exp R = (Real.exp (-R))⁻¹ := by rw [Real.exp_neg, inv_inv]
      have hy : 0 < Real.exp (-R) := Real.exp_pos _
      rw [hε_def, hs_def, hσ_def, k1, k2, k3, k4]
      field_simp
    rw [e1]
    calc 2 * √2 * Real.exp (-(12 * R)) ≤ Real.exp R * Real.exp (-(12 * R)) := by gcongr
      _ = Real.exp (-(11 * R)) := by rw [← Real.exp_add]; ring_nf
  have hρ1 : ε / (s / √2 * σ) ≤ 1 := hρ.trans (Real.exp_le_one_iff.mpr (by linarith))
  calc (ε / (s / √2 * σ)) ^ Module.finrank ℝ W ≤ (ε / (s / √2 * σ)) ^ q :=
        pow_le_pow_of_le_one hρ0 hρ1 hWdim
    _ ≤ Real.exp (-(11 * R)) ^ q := pow_le_pow_left₀ hρ0 hρ q
    _ = Real.exp (q * (-(11 * R))) := (Real.exp_natCast_mul _ _).symm
    _ ≤ Real.exp (-(4 * k * R)) := Real.exp_le_exp.mpr (by
        have h4 : (4 * k : ℝ) ≤ 11 * q := by exact_mod_cast hq11
        nlinarith)

end Anderson2D.TwoGauss
