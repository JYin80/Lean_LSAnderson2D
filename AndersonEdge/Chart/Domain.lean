module

public import AndersonEdge.Chart.Trace
public import AndersonEdge.Chart.Rotation
public import AndersonEdge.Chart.Flow
public import AndersonEdge.Chart.Ridge
public import AndersonEdge.Chart.Sketch
public import Mathlib.Algebra.MvPolynomial.Funext

/-!
# The regular domain of the chart, §§28.5, 29.2–29.3

The bound (28.7) [eq:P25] of the vector field at the prescribed center, the form bound along the
orbits (29.6) [eq:P31], the working domain on which the vector field of the chart is holomorphic
and bounded with its retained set, and the additional test as a set of pairs (field, sketch).
-/

@[expose] public section

open Matrix MeasureTheory Anderson2D.Grid

noncomputable section

namespace AndersonEdge.Chart

/-- `g = G(o, o)` at a complex field, §29.1 [sub:map-1]. -/
def chartObs (M d : ℝ) {n : ℕ} (o : Sq n) (Z : Sq n → ℂ) : ℂ := (chartPencil M d n Z)⁻¹ o o

/-- The complex vector field for a real sketch, (29.4) [eq:P29]. -/
def chartFieldC (M d : ℝ) {n r : ℕ} (o : Sq n) (k : ℕ) (η : ℝ) (Y : Bd n × Fin r → ℝ)
    (Z : Sq n → ℂ) : Sq n → ℂ :=
  chartField M d o k η ((sketchMat Y).map fun t => (t : ℂ)) Z

/-! ### Euclidean lengths and operator bounds -/

private lemma domain_vlen_eq {ι 𝕜 : Type*} [Fintype ι] [RCLike 𝕜] (v : ι → 𝕜) :
    vlen v = ‖(WithLp.toLp 2 v : EuclideanSpace 𝕜 ι)‖ := by
  rw [EuclideanSpace.norm_eq]; rfl

private lemma domain_vlen_nonneg {ι 𝕜 : Type*} [Fintype ι] [RCLike 𝕜] (v : ι → 𝕜) : 0 ≤ vlen v :=
  Real.sqrt_nonneg _

private lemma domain_vlen_sq {ι 𝕜 : Type*} [Fintype ι] [RCLike 𝕜] (v : ι → 𝕜) :
    vlen v ^ 2 = ∑ i, ‖v i‖ ^ 2 := Real.sq_sqrt (by positivity)

private lemma domain_vlen_add {ι 𝕜 : Type*} [Fintype ι] [RCLike 𝕜] (v w : ι → 𝕜) :
    vlen (v + w) ≤ vlen v + vlen w := by
  simp only [domain_vlen_eq, WithLp.toLp_add]; exact norm_add_le _ _

private lemma domain_vlen_sub {ι 𝕜 : Type*} [Fintype ι] [RCLike 𝕜] (v w : ι → 𝕜) :
    vlen (v - w) ≤ vlen v + vlen w := by
  simp only [domain_vlen_eq, WithLp.toLp_sub]; exact norm_sub_le _ _

private lemma domain_vlen_smul {ι 𝕜 : Type*} [Fintype ι] [RCLike 𝕜] (c : 𝕜) (v : ι → 𝕜) :
    vlen (c • v) = ‖c‖ * vlen v := by
  simp only [domain_vlen_eq, WithLp.toLp_smul]; exact norm_smul _ _

private lemma domain_vlen_zero {ι 𝕜 : Type*} [Fintype ι] [RCLike 𝕜] : vlen (0 : ι → 𝕜) = 0 := by
  simp [vlen]

private lemma domain_vlen_cvec {ι : Type*} [Fintype ι] (v : ι → ℝ) : vlen (cvec v) = vlen v := by
  simp [vlen, cvec]

private lemma domain_norm_le_vlen {ι 𝕜 : Type*} [Fintype ι] [RCLike 𝕜] (v : ι → 𝕜) (i : ι) :
    ‖v i‖ ≤ vlen v :=
  Real.le_sqrt_of_sq_le (Finset.single_le_sum (f := fun j => ‖v j‖ ^ 2)
    (fun j _ => by positivity) (Finset.mem_univ i))

private lemma domain_vlen_single {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [RCLike 𝕜] (i : ι)
    (t : 𝕜) : vlen (Pi.single i t : ι → 𝕜) = ‖t‖ := by
  have h : ∑ j, ‖(Pi.single i t : ι → 𝕜) j‖ ^ 2 = ‖t‖ ^ 2 := by
    rw [Finset.sum_eq_single i (fun j _ hj => by rw [Pi.single_eq_of_ne hj]; simp) (by simp),
      Pi.single_eq_same]
  rw [vlen, h, Real.sqrt_sq (norm_nonneg t)]

private lemma domain_opLe_entry {ι κ 𝕜 : Type*} [Fintype ι] [Fintype κ] [RCLike 𝕜]
    {A : Matrix ι κ 𝕜} {t : ℝ} (h : OpLe A t) (i : ι) (k : κ) : ‖A i k‖ ≤ t := by
  classical
  have h1 := (domain_norm_le_vlen (A *ᵥ Pi.single k 1) i).trans (h (Pi.single k 1))
  rwa [mulVec_single_one, domain_vlen_single, norm_one, mul_one] at h1

private lemma domain_opLe_nonneg {ι κ 𝕜 : Type*} [Fintype ι] [Fintype κ] [Nonempty κ] [RCLike 𝕜]
    {A : Matrix ι κ 𝕜} {t : ℝ} (h : OpLe A t) : 0 ≤ t := by
  classical
  obtain ⟨k⟩ := ‹Nonempty κ›
  have h1 := (domain_vlen_nonneg _).trans (h (Pi.single k 1))
  rwa [domain_vlen_single, norm_one, mul_one] at h1

private lemma domain_vlen_split {ι : Type*} [Fintype ι] {w : ι → ℂ} {a b : ι → ℝ}
    (hw : ∀ i, w i = (a i : ℂ) + (b i : ℂ) * Complex.I) :
    vlen w ^ 2 = vlen a ^ 2 + vlen b ^ 2 := by
  rw [domain_vlen_sq, domain_vlen_sq, domain_vlen_sq, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hw i, Complex.sq_norm, Complex.normSq_add_mul_I, Real.norm_eq_abs, Real.norm_eq_abs,
    sq_abs, sq_abs]

private lemma domain_opLe_cast {ι κ : Type*} [Fintype ι] [Fintype κ] {A : Matrix ι κ ℝ} {t : ℝ}
    (h : OpLe A t) (ht : 0 ≤ t) : OpLe (A.map fun s => (s : ℂ)) t := by
  intro v
  have hre : ∀ i, ((A.map fun s => (s : ℂ)) *ᵥ v) i =
      ((A *ᵥ fun k => (v k).re) i : ℂ) + ((A *ᵥ fun k => (v k).im) i : ℂ) * Complex.I := by
    intro i
    simp only [mulVec, dotProduct, Matrix.map_apply, Complex.ofReal_sum, Complex.ofReal_mul,
      Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    conv_lhs => rw [← Complex.re_add_im (v k)]
    ring
  refine abs_le_of_sq_le_sq' ?_ (mul_nonneg ht (domain_vlen_nonneg v)) |>.2
  rw [mul_pow, domain_vlen_split hre, domain_vlen_split (w := v) (a := fun k => (v k).re)
    (b := fun k => (v k).im) (fun k => (Complex.re_add_im _).symm), mul_add, ← mul_pow, ← mul_pow]
  exact add_le_add (pow_le_pow_left₀ (domain_vlen_nonneg _) (h _) 2)
    (pow_le_pow_left₀ (domain_vlen_nonneg _) (h _) 2)

private lemma domain_opLe_mul {ι κ ρ 𝕜 : Type*} [Fintype ι] [Fintype κ] [Fintype ρ] [RCLike 𝕜]
    {A : Matrix ι κ 𝕜} {B : Matrix κ ρ 𝕜} {s t : ℝ} (hA : OpLe A s) (hB : OpLe B t)
    (hs : 0 ≤ s) : OpLe (A * B) (s * t) := by
  intro v
  rw [← mulVec_mulVec]
  refine (hA _).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hB v) hs

private lemma domain_opLe_hs {ι κ 𝕜 : Type*} [Fintype ι] [Fintype κ] [RCLike 𝕜]
    (A : Matrix ι κ 𝕜) : OpLe A (Real.sqrt (∑ i, ∑ k, ‖A i k‖ ^ 2)) := by
  intro v
  unfold vlen
  rw [← Real.sqrt_mul (by positivity), Finset.sum_mul]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => ?_)
  have h : ‖(A *ᵥ v) i‖ ≤ ∑ k, ‖A i k‖ * ‖v k‖ := by
    rw [Matrix.mulVec, dotProduct]
    exact (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun k _ => norm_mul _ _))
  calc ‖(A *ᵥ v) i‖ ^ 2 ≤ (∑ k, ‖A i k‖ * ‖v k‖) ^ 2 := by gcongr
    _ ≤ _ := Finset.sum_mul_sq_le_sq_mul_sq _ _ _

private lemma domain_prob (ι : Type*) [Fintype ι] : IsProbabilityMeasure (stdGauss ι) := by
  unfold stdGauss
  infer_instance

/-! ### Sizes -/

/-- The sizes that follow from the parameters of Proposition 23 [pr:chart]. -/
private lemma domain_sizes {B Cr u₀ u M d : ℝ} {N n r : ℕ} (h : ChartPar B Cr u₀ u M d N n r)
    (hB : 1 ≤ B) (hu : 8 ≤ u) :
    0 < Real.sqrt M ∧ 1 ≤ N ∧ 0 < n ∧
      (n : ℝ) * (1 + Real.log n) / Real.sqrt M * u ^ 2 ≤ 320 ∧
      |d| * (n : ℝ) ^ 2 * u ^ 5 ≤ 3200 ∧ 1 + Real.log n ≤ 8 * u ∧
      (n : ℝ) ^ 2 ≤ 1600 * Real.exp (13 * u) ∧ (r : ℝ) ≤ |Cr| * u ^ 3 + 1 ∧
      Real.sqrt M ≤ 2 * u ^ (24 * B) * N ∧ Real.sqrt M ≤ Real.exp (13 * u) := by
  have hu0 : 0 < u := by linarith
  have hu1 : 1 ≤ u := by linarith
  have hM : 0 < M := lt_of_lt_of_le one_pos h.one_le
  set R := Real.sqrt M with hR
  have hR0 : 0 < R := Real.sqrt_pos.2 hM
  have hR1 : 1 ≤ R := Real.one_le_sqrt.2 h.one_le
  have hRM : R ^ 2 = M := Real.sq_sqrt hM.le
  have hMe : M ≤ Real.exp (13 * u) := (Real.log_le_iff_le_exp hM).1 h.log_le
  set w := u ^ (-(24 * B)) with hw
  have hw0 : 0 < w := Real.rpow_pos_of_pos hu0 _
  have hwp : w * u ^ (24 * B) = 1 := by rw [hw, ← Real.rpow_add hu0]; simp
  have hw3 : w * u ^ 3 ≤ 1 := by
    have h1 : w ≤ u ^ (-((3 : ℕ) : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hu1 (by push_cast; linarith)
    rw [Real.rpow_neg hu0.le, Real.rpow_natCast] at h1
    have h2 := mul_le_mul_of_nonneg_right h1 (pow_nonneg hu0.le 3)
    rwa [inv_mul_cancel₀ (pow_ne_zero _ hu0.ne')] at h2
  have hw1 : w ≤ 1 := (le_mul_of_one_le_right hw0.le (one_le_pow₀ hu1)).trans hw3
  have hN1 : (1 : ℝ) ≤ N := (Real.one_le_rpow hu1 (by linarith)).trans h.fine
  have hN1' : 1 ≤ N := by exact_mod_cast hN1
  have hNle : (N : ℝ) ≤ R * w := by
    rw [h.side]; exact Nat.floor_le (mul_nonneg hR0.le hw0.le)
  have hNge : R * w ≤ 2 * N := by
    have h1 : R * w < N + 1 := by rw [h.side]; exact Nat.lt_floor_add_one _
    linarith
  have hn0 : 0 < n := by have := h.size_ge; omega
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn0
  have hnle : (n : ℝ) ≤ 40 * (R * w) := by
    have h1 : n ≤ 40 * N := by have := h.size_le; omega
    have h' : (n : ℝ) ≤ 40 * N := by exact_mod_cast h1
    linarith
  have hnR : (n : ℝ) ≤ 40 * R :=
    hnle.trans (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hR0.le hw1) (by norm_num))
  have hn2 : (n : ℝ) ^ 2 ≤ 1600 * (M * w ^ 2) := by
    refine (pow_le_pow_left₀ (Nat.cast_nonneg n) hnle 2).trans (le_of_eq ?_)
    rw [← hRM]; ring
  have hlog : 1 + Real.log n ≤ 8 * u := by
    have h1 : Real.log n ≤ Real.log (40 * R) := Real.log_le_log (by linarith) hnR
    rw [Real.log_mul (by norm_num) hR0.ne', hR, Real.log_sqrt hM.le] at h1
    have h2 : Real.log 40 ≤ 6 := by
      have h3 : Real.log 40 ≤ Real.log ((2 : ℝ) ^ 6) :=
        Real.log_le_log (by norm_num) (by norm_num)
      rw [Real.log_pow] at h3
      have h4 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
      push_cast at h3
      linarith
    have := h.log_le
    linarith
  have hl0 := Real.log_natCast_nonneg n
  refine ⟨hR0, hN1', hn0, ?_, ?_, hlog, ?_, ?_, ?_, ?_⟩
  · have h1 : (n : ℝ) * (1 + Real.log n) ≤ 40 * (R * w) * (8 * u) :=
      mul_le_mul hnle hlog (by linarith) (by positivity)
    rw [div_mul_eq_mul_div, div_le_iff₀ hR0]
    have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg u)
    have h3 := mul_le_mul_of_nonneg_left hw3 (show 0 ≤ 320 * R by positivity)
    linarith
  · have h1 := mul_le_mul_of_nonneg_left hn2 (abs_nonneg d)
    have h2 := mul_le_mul_of_nonneg_right h.shift_le (show 0 ≤ 1600 * w ^ 2 by positivity)
    have h3 : |d| * (n : ℝ) ^ 2 ≤ 3200 * (u * w ^ 2) := by linarith
    have h4 := mul_le_mul_of_nonneg_right h3 (show 0 ≤ u ^ 5 by positivity)
    have h5 : (w * u ^ 3) ^ 2 ≤ 1 := pow_le_one₀ (by positivity) hw3
    linarith
  · have h1 : w ^ 2 ≤ 1 := pow_le_one₀ hw0.le hw1
    have h2 : M * w ^ 2 ≤ Real.exp (13 * u) := (mul_le_of_le_one_right hM.le h1).trans hMe
    linarith
  · have h1 : r ≤ ⌈|Cr| * u ^ 3⌉₊ := by
      have : r ≤ ⌈Cr * u ^ 3⌉₊ := h.rank.trans_le (min_le_left _ _)
      exact this.trans (Nat.ceil_mono (mul_le_mul_of_nonneg_right (le_abs_self _)
        (pow_nonneg hu0.le _)))
    have h3 := Nat.ceil_lt_add_one (show 0 ≤ |Cr| * u ^ 3 by positivity)
    have h4 : (r : ℝ) ≤ ⌈|Cr| * u ^ 3⌉₊ := by exact_mod_cast h1
    linarith
  · have h1 := mul_le_mul_of_nonneg_right hNge (Real.rpow_nonneg hu0.le (24 * B))
    rw [mul_assoc, hwp, mul_one] at h1
    linarith
  · refine le_trans ?_ hMe
    rw [← hRM, sq]
    exact le_mul_of_one_le_left hR0.le hR1

/-! ### The form along the orbits (29.6) [eq:P31] -/

private lemma domain_formLe_mono {M d : ℝ} {n : ℕ} {X : Sq n → ℂ} {t t' : ℝ}
    (h : FormLe M d n X t) (ht : t ≤ t') : FormLe M d n X t' := fun f g =>
  (h f g).trans (mul_le_mul_of_nonneg_right ht (by positivity))

private lemma domain_formLe_const : ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (M d : ℝ), 0 < n →
    FormLe M d n (0 : Sq n → ℂ) (C * (|d| * (n : ℝ) ^ 2)) := by
  obtain ⟨C, hC, h⟩ := dirKin_inverse
  refine ⟨C, hC, fun n M d hn f f' => ?_⟩
  obtain ⟨-, h1, -⟩ := h n hn
  have hv : ∀ g : Sq n → ℂ, vlen g ≤ Real.sqrt (C * (n : ℝ) ^ 2) * Real.sqrt (kinForm g) := by
    intro g
    rw [← Real.sqrt_mul (by positivity)]
    exact Real.le_sqrt_of_sq_le (h1 g)
  have hs : ‖∑ x, star (f x) * ((d : ℂ) + (0 : Sq n → ℂ) x / (Real.sqrt M : ℂ)) * f' x‖ ≤
      |d| * (vlen f * vlen f') := by
    refine (norm_sum_le _ _).trans ?_
    have h2 : ∑ x, ‖f x‖ * ‖f' x‖ ≤ vlen f * vlen f' :=
      Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h2 (abs_nonneg d))
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Pi.zero_apply, zero_div, add_zero, norm_mul, norm_mul, norm_star, Complex.norm_real,
      Real.norm_eq_abs]
    ring
  refine hs.trans ?_
  have h3 := mul_le_mul (hv f) (hv f') (domain_vlen_nonneg _) (by positivity)
  refine (mul_le_mul_of_nonneg_left h3 (abs_nonneg d)).trans (le_of_eq ?_)
  have h4 : Real.sqrt (C * (n : ℝ) ^ 2) * Real.sqrt (C * (n : ℝ) ^ 2) = C * (n : ℝ) ^ 2 :=
    Real.mul_self_sqrt (by positivity)
  calc _ = |d| * (Real.sqrt (C * (n : ℝ) ^ 2) * Real.sqrt (C * (n : ℝ) ^ 2)) *
        (Real.sqrt (kinForm f) * Real.sqrt (kinForm f')) := by ring
    _ = _ := by rw [h4]; ring

/-- The form of the combination `κ (d + X) + (1 - κ) d + s W + t V`. -/
private lemma domain_form_comb {M d : ℝ} {n : ℕ} {X W V : Sq n → ℂ} {t₀ t₁ t₂ t₃ : ℝ}
    (h0 : FormLe M d n X t₀) (h1 : FormLe M d n (0 : Sq n → ℂ) t₁) (h2 : FormLe M 0 n W t₂)
    (h3 : FormLe M 0 n V t₃) (κ s t : ℂ) :
    FormLe M d n (κ • X + s • W + t • V)
      (‖κ‖ * t₀ + ‖1 - κ‖ * t₁ + ‖s‖ * t₂ + ‖t‖ * t₃) := by
  intro f f'
  have e : ∑ x, star (f x) * ((d : ℂ) + (κ • X + s • W + t • V) x / (Real.sqrt M : ℂ)) * f' x =
      κ * (∑ x, star (f x) * ((d : ℂ) + X x / (Real.sqrt M : ℂ)) * f' x) +
      (1 - κ) * (∑ x, star (f x) * ((d : ℂ) + (0 : Sq n → ℂ) x / (Real.sqrt M : ℂ)) * f' x) +
      s * (∑ x, star (f x) * (((0 : ℝ) : ℂ) + W x / (Real.sqrt M : ℂ)) * f' x) +
      t * ∑ x, star (f x) * (((0 : ℝ) : ℂ) + V x / (Real.sqrt M : ℂ)) * f' x := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Complex.ofReal_zero]
    ring
  rw [e]
  refine (norm_add_le _ _).trans ?_
  refine (add_le_add ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) le_rfl).trans
    ?_
  simp only [norm_mul]
  have g0 := mul_le_mul_of_nonneg_left (h0 f f') (norm_nonneg κ)
  have g1 := mul_le_mul_of_nonneg_left (h1 f f') (norm_nonneg (1 - κ))
  have g2 := mul_le_mul_of_nonneg_left (h2 f f') (norm_nonneg s)
  have g3 := mul_le_mul_of_nonneg_left (h3 f f') (norm_nonneg t)
  linarith

private lemma domain_cos_sin {z : ℂ} (hz : ‖z‖ ≤ 1 / 8) :
    ‖Complex.cos z - 1‖ ≤ 1 / 64 ∧ ‖Complex.sin z‖ ≤ 1 := by
  have h1 := Complex.cos_bound (x := z) (by linarith)
  have h2 := Complex.sin_bound (x := z) (by linarith)
  have h0 := norm_nonneg z
  have hp2 : ‖z‖ ^ 2 ≤ (1 / 8) ^ 2 := pow_le_pow_left₀ h0 hz 2
  have hp3 : ‖z‖ ^ 3 ≤ (1 / 8) ^ 3 := pow_le_pow_left₀ h0 hz 3
  have hp4 : ‖z‖ ^ 4 ≤ (1 / 8) ^ 4 := pow_le_pow_left₀ h0 hz 4
  have hp5 : ‖z‖ ^ 5 ≤ (1 / 8) ^ 5 := pow_le_pow_left₀ h0 hz 5
  constructor
  · have e : Complex.cos z - 1 = (Complex.cos z - (1 - z ^ 2 / 2)) - z ^ 2 / 2 := by ring
    have h3 : ‖z ^ 2 / 2‖ = ‖z‖ ^ 2 / 2 := by rw [norm_div, norm_pow]; norm_num
    rw [e]
    refine (norm_sub_le _ _).trans ?_
    rw [h3]; linarith
  · have e : Complex.sin z = (Complex.sin z - (z - z ^ 3 / 6)) + (z - z ^ 3 / 6) := by ring
    have h3 : ‖z ^ 3 / 6‖ = ‖z‖ ^ 3 / 6 := by rw [norm_div, norm_pow]; norm_num
    rw [e]
    refine (norm_add_le _ _).trans ?_
    have h4 := norm_sub_le z (z ^ 3 / 6)
    rw [h3] at h4
    linarith

/-- The form bound along the orbits (29.6) [eq:P31], from the bound `1/8` at the center. -/
theorem form_orbit : ∃ B₁ C₁ : ℝ, 0 < C₁ ∧ ∀ B Cr : ℝ, B₁ ≤ B → ∃ u₀ : ℝ,
    ∀ (u M d : ℝ) (N n r : ℕ), ChartPar B Cr u₀ u M d N n r → ∀ X : Sq n → ℝ,
    FormLe M d n (cvec X) (1 / 8) →
    ((stdGauss (Sq n)).prod (stdGauss (Sq n))) {q | ∃ (α : ℝ) (z : ℂ) (v' : Sq n → ℂ),
        |α| ≤ (u ^ (-C₁)) ^ 2 ∧ ‖z‖ ≤ u ^ (-C₁) ∧ vlen v' ≤ 10 * u ^ (-C₁) ∧
        ¬ FormLe M d n (orbitPt X q.1 q.2 α z v') (1 / 4)} ≤
      ENNReal.ofReal (Real.exp (-(4 * u ^ 2))) := by
  obtain ⟨C₀, hC₀, hconst⟩ := domain_formLe_const
  obtain ⟨C₂, hC₂, hnoise⟩ := noise_form_tail
  obtain ⟨C₃, hC₃, hdisp⟩ := form_displace
  refine ⟨1, 1, one_pos, fun B Cr hB => ⟨max 8 (100 * (3200 * C₀ + 1920 * C₂ + 3200 * C₃)),
    fun u M d N n r hP X hX => ?_⟩⟩
  have hu8 : 8 ≤ u := (le_max_left _ _).trans hP.large
  have huC : 100 * (3200 * C₀ + 1920 * C₂ + 3200 * C₃) ≤ u := (le_max_right _ _).trans hP.large
  have hu0 : 0 < u := by linarith
  have hu1 : 1 ≤ u := by linarith
  obtain ⟨hR0, -, hn0, hs1, hs2, -⟩ := domain_sizes hP hB hu8
  have hM : 0 < M := lt_of_lt_of_le one_pos hP.one_le
  set S := (n : ℝ) * (1 + Real.log n) / Real.sqrt M with hS
  have hS0 : 0 ≤ S := by have := Real.log_natCast_nonneg n; positivity
  have hSu : S * u ≤ 320 / u := by
    rw [le_div_iff₀ hu0]; linarith
  have hR : u ^ (-1 : ℝ) = 1 / u := by rw [Real.rpow_neg_one, one_div]
  set θ := C₂ * Real.sqrt (5 * u ^ 2) * n * (1 + Real.log n) / Real.sqrt M with hθ
  have hθ0 : 0 ≤ θ := by have := Real.log_natCast_nonneg n; positivity
  have hθ1 : θ ≤ 960 * C₂ / u := by
    have h1 : Real.sqrt (5 * u ^ 2) ≤ 3 * u := by
      rw [← Real.sqrt_sq (show 0 ≤ 3 * u by positivity)]
      exact Real.sqrt_le_sqrt (by nlinarith)
    have h2 : θ = C₂ * Real.sqrt (5 * u ^ 2) * S := by rw [hθ, hS]; ring
    rw [h2]
    calc _ ≤ C₂ * (3 * u) * S := by gcongr
      _ = 3 * C₂ * (S * u) := by ring
      _ ≤ 3 * C₂ * (320 / u) := by gcongr
      _ = _ := by ring
  have hprob := domain_prob (Sq n)
  set E := {W : Sq n → ℝ | ¬ FormLe M 0 n (cvec W) θ} with hE
  have hEp : stdGauss (Sq n) E ≤ ENNReal.ofReal (Real.exp (-(5 * u ^ 2))) :=
    hnoise n M (5 * u ^ 2) hn0 hM (by nlinarith)
  have hsub : {q : (Sq n → ℝ) × (Sq n → ℝ) | ∃ (α : ℝ) (z : ℂ) (v' : Sq n → ℂ),
        |α| ≤ (u ^ (-1 : ℝ)) ^ 2 ∧ ‖z‖ ≤ u ^ (-1 : ℝ) ∧ vlen v' ≤ 10 * u ^ (-1 : ℝ) ∧
        ¬ FormLe M d n (orbitPt X q.1 q.2 α z v') (1 / 4)} ⊆
      E ×ˢ Set.univ ∪ Set.univ ×ˢ E := by
    rintro ⟨W, V⟩ ⟨α, z, v', hα, hz, hv, hF⟩
    by_contra hcon
    simp only [Set.mem_union, Set.mem_prod, Set.mem_univ, and_true, true_and, not_or, hE,
      Set.mem_ofPred_eq, not_not] at hcon
    obtain ⟨hW, hV⟩ := hcon
    refine hF ?_
    rw [hR] at hα hz hv
    have hu8' : 1 / u ≤ 1 / 8 := one_div_le_one_div_of_le (by norm_num) hu8
    obtain ⟨hc, hsn⟩ := domain_cos_sin (hz.trans hu8')
    have hα1 : |α| ≤ 1 / 8 := by
      have h1 : 0 < 1 / u := by positivity
      nlinarith
    have hca : |Real.cos α - 1| ≤ 1 / 64 := by
      have := (domain_cos_sin (z := (α : ℂ)) (by rwa [Complex.norm_real])).1
      rwa [← Complex.ofReal_cos, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real]
        at this
    set κ : ℂ := (Real.cos α : ℂ) * Complex.cos z with hκ
    have hκ1 : ‖1 - κ‖ ≤ 1 / 16 := by
      have e : 1 - κ = -((Real.cos α : ℂ) * (Complex.cos z - 1)) - ((Real.cos α - 1 : ℝ) : ℂ) := by
        rw [hκ]; push_cast; ring
      rw [e]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_neg, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_eq_abs]
      have h1 := mul_le_mul (Real.abs_cos_le_one α) hc (norm_nonneg _) zero_le_one
      linarith
    have hκ2 : ‖κ‖ ≤ 17 / 16 := by
      have h1 := norm_sub_le (1 : ℂ) (1 - κ)
      rw [sub_sub_cancel, norm_one] at h1
      linarith
    have hs' : ‖(Real.sin α : ℂ) * Complex.cos z‖ ≤ 1 + 1 / 64 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have h1 : ‖Complex.cos z‖ ≤ 1 + 1 / 64 := by
        have := norm_add_le (Complex.cos z - 1) 1
        rw [sub_add_cancel, norm_one] at this
        linarith
      have h2 := mul_le_mul (Real.abs_sin_le_one α) h1 (norm_nonneg _) zero_le_one
      linarith
    have hcomb := domain_form_comb hX (hconst n M d hn0) hW hV κ
      ((Real.sin α : ℂ) * Complex.cos z) (Complex.sin z)
    have hpt : orbitPt X W V α z v' = (κ • cvec X + ((Real.sin α : ℂ) * Complex.cos z) • cvec W +
        Complex.sin z • cvec V) + v' := by
      funext x
      simp only [orbitPt, cvec, hκ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      push_cast
      ring
    rw [hpt]
    refine domain_formLe_mono (hdisp n M d _ _ v' hn0 hM hcomb) ?_
    have hd1 : C₀ * (|d| * (n : ℝ) ^ 2) ≤ 3200 * C₀ / u := by
      rw [le_div_iff₀ hu0]
      have h1 : |d| * (n : ℝ) ^ 2 * u ≤ |d| * (n : ℝ) ^ 2 * u ^ 5 :=
        mul_le_mul_of_nonneg_left (le_self_pow₀ hu1 (by norm_num)) (by positivity)
      have h2 := mul_le_mul_of_nonneg_left (h1.trans hs2) hC₀.le
      linarith
    have hv1 : C₃ * n * (1 + Real.log n) / Real.sqrt M * vlen v' ≤ 3200 * C₃ / u := by
      have e : C₃ * n * (1 + Real.log n) / Real.sqrt M = C₃ * S := by rw [hS]; ring
      rw [e]
      have h1 : S ≤ 320 := by
        refine le_trans (le_mul_of_one_le_right hS0 (one_le_pow₀ hu1 (n := 2))) hs1
      have h2 := domain_vlen_nonneg v'
      calc _ ≤ C₃ * 320 * (10 * (1 / u)) := by gcongr
        _ = _ := by ring
    have hsm : (3200 * C₀ + 1920 * C₂ + 3200 * C₃) / u ≤ 1 / 100 := by
      rw [div_le_iff₀ hu0]; linarith
    have hsp : (3200 * C₀ + 1920 * C₂ + 3200 * C₃) / u =
        3200 * C₀ / u + 2 * (960 * C₂ / u) + 3200 * C₃ / u := by ring
    have g0 : ‖κ‖ * (1 / 8) ≤ 17 / 16 * (1 / 8) := by gcongr
    have g1 : ‖1 - κ‖ * (C₀ * (|d| * (n : ℝ) ^ 2)) ≤ 1 * (3200 * C₀ / u) := by
      gcongr; linarith
    have g2 : ‖(Real.sin α : ℂ) * Complex.cos z‖ * θ ≤ 2 * (960 * C₂ / u) := by
      gcongr; linarith
    have g3 : ‖Complex.sin z‖ * θ ≤ 1 * (960 * C₂ / u) := by gcongr
    have p1 : 0 ≤ 960 * C₂ / u := by positivity
    have p2 : 0 ≤ 3200 * C₀ / u := by positivity
    have p3 : 0 ≤ 3200 * C₃ / u := by positivity
    linarith
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  rw [Measure.prod_prod, Measure.prod_prod, measure_univ, mul_one, one_mul]
  refine (add_le_add hEp hEp).trans ?_
  rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : Real.exp (-(4 * u ^ 2)) = Real.exp (u ^ 2) * Real.exp (-(5 * u ^ 2)) := by
    rw [← Real.exp_add]; ring_nf
  rw [h1, ← two_mul]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  have := Real.add_one_le_exp (u ^ 2)
  nlinarith

/-! ### Real and complex matrices -/

private lemma domain_inv_map {κ : Type*} [Fintype κ] [DecidableEq κ] (A : Matrix κ κ ℝ) :
    (A.map fun s => (s : ℂ))⁻¹ = A⁻¹.map fun s => (s : ℂ) := by
  have h1 : (A.map fun s => (s : ℂ)) = Complex.ofRealHom.mapMatrix A := by ext; simp
  have h2 : (A⁻¹.map fun s => (s : ℂ)) = Complex.ofRealHom.mapMatrix A⁻¹ := by ext; simp
  rw [h1, h2, inv_def, inv_def, Ring.inverse_eq_inv', Ring.inverse_eq_inv', ← RingHom.map_det,
    ← RingHom.map_adjugate]
  ext i j
  simp

private lemma domain_mul_map {ι κ ρ : Type*} [Fintype κ] (A : Matrix ι κ ℝ) (B : Matrix κ ρ ℝ) :
    ((A * B).map fun s => (s : ℂ)) = (A.map fun s => (s : ℂ)) * B.map fun s => (s : ℂ) := by
  ext i j
  simp [Matrix.mul_apply]

private lemma domain_dirKin_map (n : ℕ) :
    dirKin ℂ n = (dirKin ℝ n).map fun s => (s : ℂ) := by
  ext x z
  simp only [dirKin, Matrix.map_apply, Matrix.of_apply]
  split_ifs <;> simp

private lemma domain_bdry_map (n : ℕ) : bdry ℂ n = (bdry ℝ n).map fun s => (s : ℂ) := by
  ext x z
  simp only [bdry, Matrix.map_apply, Matrix.of_apply]
  split_ifs <;> simp

private lemma domain_symbol_map (M d : ℝ) (n : ℕ) (X : Sq n → ℝ) :
    (Matrix.diagonal fun x => ((d : ℝ) : ℂ) + cvec X x / ((Real.sqrt M : ℝ) : ℂ)) =
      (Matrix.diagonal fun x => d + X x / Real.sqrt M).map fun s => (s : ℂ) := by
  ext x z
  by_cases h : x = z
  · subst h; simp [cvec]
  · simp [h]

private lemma domain_pencil_map (M d : ℝ) (n : ℕ) (X : Sq n → ℝ) :
    chartPencil M d n (cvec X) = (chartPencil M d n X).map fun s => (s : ℂ) := by
  have h : chartPencil M d n (cvec X) = dirKin ℂ n -
      Matrix.diagonal fun x => ((d : ℝ) : ℂ) + cvec X x / ((Real.sqrt M : ℝ) : ℂ) := by
    simp only [chartPencil, Complex.coe_algebraMap]
  rw [h, domain_symbol_map, domain_dirKin_map]
  ext x z
  by_cases h : x = z
  · subst h; simp [chartPencil]
  · simp [chartPencil, h]

private lemma domain_neumann_map (M d : ℝ) (n k : ℕ) (X : Sq n → ℝ) :
    neumann M d n k (cvec X) = (neumann M d n k X).map fun s => (s : ℂ) := by
  have h : neumann M d n k (cvec X) = ∑ j ∈ Finset.range k, ((dirKin ℂ n)⁻¹ *
      Matrix.diagonal fun x => ((d : ℝ) : ℂ) + cvec X x / ((Real.sqrt M : ℝ) : ℂ)) ^ j *
        (dirKin ℂ n)⁻¹ := by
    simp only [neumann, RCLike.ofReal_eq_complex_ofReal]
  have h' : ∀ (A : Matrix (Sq n) (Sq n) ℝ), (A.map fun s => (s : ℂ)) =
      Complex.ofRealHom.mapMatrix A := by intro A; ext; simp
  rw [h, domain_symbol_map, domain_dirKin_map, domain_inv_map, h', h', h', neumann, map_sum]
  simp only [map_mul, map_pow, RCLike.ofReal_real_eq_id, id]

private lemma domain_cols_map {n r : ℕ} (o : Sq n) (G : Matrix (Sq n) (Sq n) ℝ)
    (Y : Matrix (Bd n) (Fin r) ℝ) :
    prodCols o (G.map fun s => (s : ℂ)) (Y.map fun s => (s : ℂ)) =
      (prodCols o G Y).map fun s => (s : ℂ) := by
  have h : ∀ x j, ((G.map fun s => (s : ℂ)) * bdry ℂ n * Y.map fun s => (s : ℂ)) x j =
      (((G * bdry ℝ n * Y) x j : ℝ) : ℂ) := by
    intro x j
    rw [domain_bdry_map, ← domain_mul_map, ← domain_mul_map, Matrix.map_apply]
  ext x ⟨p, j⟩
  simp only [prodCols, Matrix.map_apply, Matrix.of_apply]
  split_ifs
  · rw [h]
    cases p with
    | none => simp
    | some i => simp only [Option.elim_some, h]; push_cast; ring
  · simp

private lemma domain_ridge_map {σ κ : Type*} [Fintype σ] [Fintype κ] [DecidableEq κ] (η : ℝ)
    (J : Matrix σ κ ℝ) :
    ridgeProj η (J.map fun s => (s : ℂ)) = (ridgeProj η J).map fun s => (s : ℂ) := by
  have h : ((J.map fun s => (s : ℂ))ᵀ * (J.map fun s => (s : ℂ)) +
      (((η : ℝ) : ℂ) ^ 2) • (1 : Matrix κ κ ℂ)) =
      (Jᵀ * J + (η ^ 2) • (1 : Matrix κ κ ℝ)).map fun s => (s : ℂ) := by
    rw [← transpose_map, ← domain_mul_map]
    ext i j
    by_cases h : i = j
    · subst h; simp
    · simp [h]
  rw [ridgeProj, ridgeProj, domain_mul_map, domain_mul_map, ← domain_inv_map, transpose_map]
  simp only [RCLike.ofReal_eq_complex_ofReal] at h ⊢
  rw [h]
  rfl

private lemma domain_field_map (M d : ℝ) {n r : ℕ} (o : Sq n) (k : ℕ) (η : ℝ)
    (Y : Matrix (Bd n) (Fin r) ℝ) (X : Sq n → ℝ) :
    chartField M d o k η (Y.map fun s => (s : ℂ)) (cvec X) = cvec (chartField M d o k η Y X) := by
  funext x
  simp only [chartField, chartDir]
  rw [domain_neumann_map, domain_cols_map, domain_ridge_map, Matrix.map_apply]
  simp [cvec, chartField, chartDir]

/-! ### The square about the center and the torus -/

/-- The square of `N` sites per side about the center, as a map from the torus. -/
private lemma domain_embed {N n : ℕ} [NeZero N] (hn : 32 * N ≤ n) {o : Sq n} (ho : IsCenter o) :
    ∃ e : Site N → Sq n, Function.Injective e ∧ e 0 = o ∧ (∀ x, InCenter o (e x)) ∧
      ∀ x, ((e x).1.val : ℤ) = o.1.val + (lift x).1 ∧ ((e x).2.val : ℤ) = o.2.val + (lift x).2 := by
  have hN : 0 < N := Nat.pos_of_neZero N
  obtain ⟨h1, h2⟩ := ho
  rw [abs_le] at h1 h2
  have hb : ∀ s : ZMod N, -(N : ℤ) < s.valMinAbs * 2 ∧ s.valMinAbs * 2 ≤ N := fun s =>
    ZMod.valMinAbs_mem_Ioc s
  have key : ∀ (a : Fin n) (s : ZMod N), -2 ≤ (2 * a.val : ℤ) - n → (2 * a.val : ℤ) - n ≤ 2 →
      0 ≤ (a.val : ℤ) + s.valMinAbs ∧ ((a.val : ℤ) + s.valMinAbs).toNat < n := by
    intro a s h h'
    have := hb s
    omega
  let e : Site N → Sq n := fun x =>
    (⟨((o.1.val : ℤ) + x.1.valMinAbs).toNat, (key o.1 x.1 h1.1 h1.2).2⟩,
      ⟨((o.2.val : ℤ) + x.2.valMinAbs).toNat, (key o.2 x.2 h2.1 h2.2).2⟩)
  have he : ∀ x, ((e x).1.val : ℤ) = o.1.val + (lift x).1 ∧
      ((e x).2.val : ℤ) = o.2.val + (lift x).2 := fun x =>
    ⟨Int.toNat_of_nonneg (key o.1 x.1 h1.1 h1.2).1, Int.toNat_of_nonneg (key o.2 x.2 h2.1 h2.2).1⟩
  refine ⟨e, fun x y hxy => ?_, ?_, fun x => ?_, he⟩
  · have hx := he x
    have hy := he y
    rw [hxy] at hx
    have g1 : x.1.valMinAbs = y.1.valMinAbs := by
      have := hx.1.symm.trans hy.1
      simpa [lift] using this
    have g2 : x.2.valMinAbs = y.2.valMinAbs := by
      have := hx.2.symm.trans hy.2
      simpa [lift] using this
    exact Prod.ext (ZMod.injective_valMinAbs g1) (ZMod.injective_valMinAbs g2)
  · have h0 := he 0
    have hz : lift (0 : Site N) = 0 := by simp [lift]
    rw [hz] at h0
    refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
    · have := h0.1; simp only [Prod.fst_zero, add_zero] at this; exact_mod_cast this
    · have := h0.2; simp only [Prod.snd_zero, add_zero] at this; exact_mod_cast this
  · obtain ⟨g1, g2⟩ := he x
    have hx1 := hb x.1
    have hx2 := hb x.2
    unfold InCenter
    rw [g1, g2]
    simp only [lift, add_sub_cancel_left]
    have a1 : 2 * |x.1.valMinAbs| ≤ N := by
      rcases abs_cases x.1.valMinAbs with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> omega
    have a2 : 2 * |x.2.valMinAbs| ≤ N := by
      rcases abs_cases x.2.valMinAbs with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> omega
    constructor <;> omega

private lemma domain_lift_step {N : ℕ} [NeZero N] {x : Site N} (hx : Inner x) (i : Fin 4) :
    lift (x + toSite (unitStep i)) = lift x + unitStep i := by
  have key : ∀ (s : ZMod N) (t : ℤ), 2 * |s.valMinAbs| + 4 ≤ N → |t| ≤ 1 →
      (s + (t : ZMod N)).valMinAbs = s.valMinAbs + t := by
    intro s t h ht
    have h1 := abs_le.1 (le_refl |s.valMinAbs|)
    have h2 := abs_le.1 ht
    refine (ZMod.valMinAbs_spec _ _).2 ⟨?_, by omega, by omega⟩
    rw [Int.cast_add, ZMod.coe_valMinAbs]
  have hu : |(unitStep i).1| ≤ 1 ∧ |(unitStep i).2| ≤ 1 := by
    fin_cases i <;> simp [unitStep]
  exact Prod.ext (key x.1 _ hx.1 hu.1) (key x.2 _ hx.2 hu.2)

/-- The Dirichlet kinetic matrix at a site with four neighbors in the square. -/
private lemma domain_kin_apply {n : ℕ} (a : Sq n) (z : Fin 4 → Sq n)
    (hz : ∀ i, ((z i).1.val : ℤ) = a.1.val + (unitStep i).1 ∧
      ((z i).2.val : ℤ) = a.2.val + (unitStep i).2) (h : Sq n → ℂ) :
    (dirKin ℂ n *ᵥ h) a = ∑ i, (h a - h (z i)) := by
  have hk : ∀ w, dirKin ℂ n a w =
      (if a = w then 4 else 0) - ∑ i, if z i = w then (1 : ℂ) else 0 := by
    intro w
    have e0 : a = w ↔ (a.1.val : ℤ) = w.1.val ∧ (a.2.val : ℤ) = w.2.val := by
      rw [Prod.ext_iff, Fin.ext_iff, Fin.ext_iff]; norm_cast
    have e1 : ∀ i, z i = w ↔ (a.1.val : ℤ) + (unitStep i).1 = w.1.val ∧
        (a.2.val : ℤ) + (unitStep i).2 = w.2.val := by
      intro i
      rw [Prod.ext_iff, Fin.ext_iff, Fin.ext_iff, ← (hz i).1, ← (hz i).2]; norm_cast
    simp only [dirKin, Matrix.of_apply, Fin.sum_univ_four, e0, e1, unitStep, Matrix.cons_val]
    generalize (a.1.val : ℤ) = p
    generalize (a.2.val : ℤ) = q
    generalize (w.1.val : ℤ) = p'
    generalize (w.2.val : ℤ) = q'
    by_cases h1 : |p - p'| + |q - q'| = 1
    · have h0 : ¬ (p = p' ∧ q = q') := by rintro ⟨rfl, rfl⟩; simp at h1
      have h2 : (p' = p + 1 ∧ q' = q) ∨ (p' = p + -1 ∧ q' = q) ∨ (p' = p ∧ q' = q + 1) ∨
          (p' = p ∧ q' = q + -1) := by
        rcases abs_cases (p - p') with ⟨h, _⟩ | ⟨h, _⟩ <;>
        rcases abs_cases (q - q') with ⟨h', _⟩ | ⟨h', _⟩ <;> rw [h, h'] at h1 <;> omega
      rw [ite_eq_right h0, ite_eq_right h0, ite_eq_left h1]
      rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
    · have g1 : ¬ (p + 1 = p' ∧ q = q') := by rintro ⟨rfl, rfl⟩; simp at h1
      have g2 : ¬ (p + -1 = p' ∧ q = q') := by rintro ⟨rfl, rfl⟩; simp at h1
      have g3 : ¬ (p = p' ∧ q + 1 = q') := by rintro ⟨rfl, rfl⟩; simp at h1
      have g4 : ¬ (p = p' ∧ q + -1 = q') := by rintro ⟨rfl, rfl⟩; simp at h1
      rw [ite_eq_right h1]
      simp [g1, g2, g3, g4]
  simp only [mulVec, dotProduct, hk, sub_mul, Finset.sum_sub_distrib, Finset.sum_mul, ite_mul,
    zero_mul, one_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  simp

/-- The operator of §26 [sec:lattice] on a restriction to the square about the center. -/
private lemma domain_siteOp {N n : ℕ} [NeZero N] {o : Sq n} {e : Site N → Sq n}
    (he : ∀ x, ((e x).1.val : ℤ) = o.1.val + (lift x).1 ∧
      ((e x).2.val : ℤ) = o.2.val + (lift x).2) (M d : ℝ) (X : Sq n → ℝ) (h : Sq n → ℂ)
    {x : Site N} (hx : Inner x) :
    siteOp M d (fun y => X (e y)) (fun y => h (e y)) x =
      (N : ℂ) ^ 2 * (chartPencil M d n (cvec X) *ᵥ h) (e x) := by
  have h1 := domain_kin_apply (e x) (fun i => e (x + toSite (unitStep i))) (fun i => by
    rw [(he _).1, (he _).2, (he x).1, (he x).2, domain_lift_step hx i]
    constructor <;> simp [add_assoc]) h
  rw [siteOp, chartPencil, sub_mulVec, Pi.sub_apply, h1, mulVec_diagonal]
  simp [cvec]

/-! ### The symmetric lifts of the product columns, §28.5 [sub:signal-5] -/

/-- The value at the center of a combination of the product columns, from the bound of the
symmetric solutions on the torus. -/
private lemma domain_cols_center {N n r : ℕ} [NeZero N] {o : Sq n} {e : Site N → Sq n}
    (hinj : Function.Injective e) (h0 : e 0 = o) (hcen : ∀ x, InCenter o (e x))
    (he : ∀ x, ((e x).1.val : ℤ) = o.1.val + (lift x).1 ∧
      ((e x).2.val : ℤ) = o.2.val + (lift x).2)
    (hin : ∀ (x : Site N) (f : Bd n), Inner x → bdry ℂ n (e x) f = 0)
    {A u M d q : ℝ} {X : Sq n → ℝ} (hq : 0 ≤ q)
    (H : ∀ (W : Site N → Site N → ℂ) (v : Site N → ℂ), SymmSol A u M d (fun y => X (e y)) W v →
      ‖W 0 0‖ ≤ q * Real.sqrt (((N : ℝ) ^ 2)⁻¹ * ∑ x, ‖W x x‖ ^ 2) + Real.exp (-(A * u)))
    (hdet : IsUnit (chartPencil M d n (cvec X)).det) (Y : Matrix (Bd n) (Fin r) ℂ) {β : ℝ}
    (hβ : 1 ≤ β) (hβA : ((r : ℝ) + 1) ^ 2 * β ^ 2 ≤ Real.exp (A * u))
    (hG : ∀ x, ‖(chartPencil M d n (cvec X))⁻¹ x o‖ ≤ β)
    (hF : ∀ x j, ‖((chartPencil M d n (cvec X))⁻¹ * bdry ℂ n * Y) x j‖ ≤ β)
    (c : Option (Fin r) × Fin r → ℂ) (hc : vlen c = 1) :
    ‖(prodCols o (chartPencil M d n (cvec X))⁻¹ Y *ᵥ c) o‖ ≤
      q / N * vlen (prodCols o (chartPencil M d n (cvec X))⁻¹ Y *ᵥ c) + Real.exp (-(A * u)) := by
  set P := chartPencil M d n (cvec X) with hP
  set F := P⁻¹ * bdry ℂ n * Y with hFd
  set J := prodCols o P⁻¹ Y with hJ
  let L : Option (Fin r) → Sq n → ℂ := fun p x => p.elim (P⁻¹ x o) fun i => F x i
  have hL : ∀ p x, ‖L p x‖ ≤ β := by
    intro p x
    cases p with
    | none => exact hG x
    | some i => exact hF x i
  have hβ0 : 0 ≤ β := zero_le_one.trans hβ
  have hc1 : ∀ p, ‖c p‖ ≤ 1 := fun p => (domain_norm_le_vlen c p).trans_eq hc
  let W : Site N → Site N → ℂ := fun x y =>
    ∑ p, c p * (1 / 2) * (L p.1 (e x) * F (e y) p.2 + F (e x) p.2 * L p.1 (e y))
  let v : Site N → ℂ := fun y => ∑ j, c (none, j) * (1 / 2) * F (e y) j
  have hPF : ∀ (x : Site N) (j : Fin r), Inner x → (P *ᵥ fun z => F z j) (e x) = 0 := by
    intro x j hx
    have h1 : (P *ᵥ fun z => F z j) (e x) = (P * F) (e x) j := by
      simp [mulVec, dotProduct, Matrix.mul_apply]
    rw [h1, hFd, Matrix.mul_assoc, ← Matrix.mul_assoc P, mul_nonsing_inv _ hdet, Matrix.one_mul,
      Matrix.mul_apply]
    exact Finset.sum_eq_zero fun f _ => by rw [hin x f hx, zero_mul]
  have hPG : ∀ x : Site N, (P *ᵥ fun z => P⁻¹ z o) (e x) = if x = 0 then 1 else 0 := by
    intro x
    have h1 : (P *ᵥ fun z => P⁻¹ z o) (e x) = (P * P⁻¹) (e x) o := by
      simp [mulVec, dotProduct, Matrix.mul_apply]
    rw [h1, mul_nonsing_inv _ hdet, Matrix.one_apply]
    have : e x = o ↔ x = 0 := by rw [← h0]; exact hinj.eq_iff
    simp only [this]
  have hcard : (Fintype.card (Option (Fin r) × Fin r) : ℝ) ≤ ((r : ℝ) + 1) ^ 2 := by
    simp only [Fintype.card_prod, Fintype.card_option, Fintype.card_fin]
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) r]
  have hsol : SymmSol A u M d (fun y => X (e y)) W v := by
    refine ⟨fun x y => ?_, fun x y => ?_, fun x => ?_, fun x y hx hy => ?_, fun x hx => ?_⟩
    · exact Finset.sum_congr rfl fun p _ => by ring
    · refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (β ^ 2) fun p _ => ?_).trans ?_)
      · rw [norm_mul, norm_mul]
        have h1 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
        have h2 : ‖L p.1 (e x) * F (e y) p.2 + F (e x) p.2 * L p.1 (e y)‖ ≤ 2 * β ^ 2 := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_mul, norm_mul]
          have h3 := mul_le_mul (hL p.1 (e x)) (hF (e y) p.2) (norm_nonneg _) hβ0
          have h4 := mul_le_mul (hF (e x) p.2) (hL p.1 (e y)) (norm_nonneg _) hβ0
          linarith
        rw [h1]
        calc _ ≤ 1 * (1 / 2) * (2 * β ^ 2) := by
              gcongr
              exact hc1 p
          _ = _ := by ring
      · rw [nsmul_eq_mul]
        exact (mul_le_mul_of_nonneg_right hcard (sq_nonneg β)).trans hβA
    · refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (β ^ 2) fun j _ => ?_).trans ?_)
      · rw [norm_mul, norm_mul]
        have h1 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
        rw [h1]
        calc _ ≤ 1 * (1 / 2) * β := by
              gcongr
              · exact hc1 _
              · exact hF _ _
          _ ≤ _ := by nlinarith
      · rw [nsmul_eq_mul]
        refine le_trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg β)) hβA
        rw [Finset.card_univ, Fintype.card_fin]
        nlinarith [Nat.cast_nonneg (α := ℝ) r]
    · have hW : (fun x' => W x' y) = fun x' => (∑ p : Option (Fin r) × Fin r,
          ((c p * (1 / 2) * F (e y) p.2) • L p.1 +
            (c p * (1 / 2) * L p.1 (e y)) • fun z => F z p.2)) (e x') := by
        funext x'
        rw [Finset.sum_apply]
        refine Finset.sum_congr rfl fun p _ => ?_
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
      rw [hW, domain_siteOp he M d X _ hx, ← hP, mulVec_sum, Finset.sum_apply]
      simp only [mulVec_add, mulVec_smul, Pi.add_apply, Pi.smul_apply, hPF _ _ hx,
        smul_eq_mul]
      rw [Fintype.sum_prod_type, Fintype.sum_option]
      have hs : ∀ (i j : Fin r), c (some i, j) * (1 / 2) * F (e y) j *
          (P *ᵥ L (some i)) (e x) = 0 := by
        intro i j
        have : (P *ᵥ L (some i)) (e x) = 0 := hPF x i hx
        rw [this, mul_zero]
      have hnn : (P *ᵥ L none) (e x) = if x = 0 then 1 else 0 := hPG x
      simp only [hs, Finset.sum_const_zero, add_zero, hnn, mul_zero]
      split_ifs
      · simp only [mul_one, v]
      · simp
    · have hv : v = fun x' => (∑ j, (c (none, j) * (1 / 2)) • fun z => F z j) (e x') := by
        funext x'
        rw [Finset.sum_apply]
        rfl
      rw [hv, domain_siteOp he M d X _ hx, ← hP, mulVec_sum, Finset.sum_apply]
      simp only [mulVec_smul, Pi.smul_apply, hPF _ _ hx, smul_zero, Finset.sum_const_zero, mul_zero]
  have hdiag : ∀ x, W x x = (J *ᵥ c) (e x) := by
    intro x
    simp only [W, mulVec, dotProduct, hJ, prodCols, Matrix.of_apply, ite_eq_left (hcen x)]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [L]
    ring
  have h1 := H W v hsol
  rw [hdiag, h0] at h1
  refine h1.trans (add_le_add ?_ le_rfl)
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_neZero N
  have h2 : ∑ x, ‖W x x‖ ^ 2 ≤ ∑ z, ‖(J *ᵥ c) z‖ ^ 2 := by
    simp only [hdiag]
    rw [← Finset.sum_image (f := fun z => ‖(J *ᵥ c) z‖ ^ 2) (g := e) (s := Finset.univ)
      (fun a _ b _ h => hinj h)]
    exact Finset.sum_le_univ_sum_of_nonneg fun z => by positivity
  have h3 : Real.sqrt (((N : ℝ) ^ 2)⁻¹ * ∑ x, ‖W x x‖ ^ 2) ≤ (N : ℝ)⁻¹ * vlen (J *ᵥ c) := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_inv, Real.sqrt_sq hN.le]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h2) (by positivity)
  refine (mul_le_mul_of_nonneg_left h3 hq).trans (le_of_eq ?_)
  ring

/-! ### The bound (28.7) [eq:P25] -/

/-- The restriction of a standard Gaussian vector to a set of coordinates. -/
private lemma domain_restrict {ι κ : Type*} [Fintype ι] [Fintype κ] {e : κ → ι}
    (he : Function.Injective e) :
    (stdGauss ι).map (fun X k => X (e k)) = stdGauss κ := by
  have hp := domain_prob ι
  have h1 : ProbabilityTheory.iIndepFun (fun (i : ι) (X : ι → ℝ) => X i) (stdGauss ι) :=
    ProbabilityTheory.iIndepFun_pi (X := fun _ x => x) fun _ => aemeasurable_id
  have h2 := (ProbabilityTheory.iIndepFun_iff_map_fun_eq_pi_map
    (fun k => (measurable_pi_apply (e k)).aemeasurable)).1 (h1.precomp he)
  have h3 : ∀ i, (stdGauss ι).map (fun X => X i) = ProbabilityTheory.gaussianReal 0 1 := fun i =>
    (measurePreserving_eval (fun _ : ι => ProbabilityTheory.gaussianReal 0 1) i).map_eq
  rw [h2]
  simp only [h3]
  rfl

private lemma domain_bdry_opLe {n : ℕ} (hn : 0 < n) : OpLe (bdry ℂ n) (2 * (n : ℝ) ^ 2) := by
  have h1 : ∑ i, ∑ k, ‖bdry ℂ n i k‖ ^ 2 ≤ (2 * (n : ℝ) ^ 2) ^ 2 := by
    have h2 : ∀ i k, ‖bdry ℂ n i k‖ ^ 2 ≤ 1 := by
      intro i k
      simp only [bdry, Matrix.of_apply]
      split_ifs <;> simp
    refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => h2 i k).trans ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      nsmul_eq_mul]
    push_cast
    have h3 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have h4 : 0 ≤ (n : ℝ) ^ 3 * ((n : ℝ) - 1) := mul_nonneg (by positivity) (by linarith)
    linarith
  intro v
  refine (domain_opLe_hs _ v).trans (mul_le_mul_of_nonneg_right ?_ (domain_vlen_nonneg v))
  rw [← Real.sqrt_sq (show 0 ≤ 2 * (n : ℝ) ^ 2 by positivity)]
  exact Real.sqrt_le_sqrt h1

/-- A bound at the center for unit coefficient vectors holds for all by homogeneity. -/
private lemma domain_scale {σ κ : Type*} [Fintype σ] [Fintype κ] (J : Matrix σ κ ℂ) (o : σ)
    {α β : ℝ} (h : ∀ c, vlen c = 1 → ‖(J *ᵥ c) o‖ ≤ α * vlen (J *ᵥ c) + β) (c : κ → ℂ) :
    ‖(J *ᵥ c) o‖ ≤ α * vlen (J *ᵥ c) + β * vlen c := by
  rcases (domain_vlen_nonneg c).eq_or_lt with h0 | h0
  · have hc : c = 0 := by
      funext i
      have := domain_norm_le_vlen c i
      rw [← h0] at this
      exact norm_le_zero_iff.1 this
    subst hc
    simp [domain_vlen_zero]
  · set t := vlen c with ht
    have hn : ‖((t⁻¹ : ℝ) : ℂ)‖ = t⁻¹ := by
      rw [Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 h0.le)]
    have h1 := h (((t⁻¹ : ℝ) : ℂ) • c) (by
      rw [domain_vlen_smul, hn, ← ht, inv_mul_cancel₀ h0.ne'])
    rw [mulVec_smul, domain_vlen_smul, Pi.smul_apply, smul_eq_mul, norm_mul, hn] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 h0.le
    have e1 : t * (t⁻¹ * ‖(J *ᵥ c) o‖) = ‖(J *ᵥ c) o‖ := by field_simp
    have e2 : t * (α * (t⁻¹ * vlen (J *ᵥ c)) + β) = α * vlen (J *ᵥ c) + β * t := by field_simp
    rwa [e1, e2] at h2

/-- The powers in (28.7) [eq:P25]. -/
private lemma domain_ridge_size {u B CB a s : ℝ} {N : ℕ} (hu : 8 ≤ u) (hB : 1 ≤ B)
    (ha : 10100 < a) (hN : 1 ≤ N) (hs : 0 ≤ s) (hs1 : s ≤ 2 * u ^ (24 * B) * N)
    (hs2 : s ≤ Real.exp (13 * u)) :
    s * (u ^ CB / N + ((u ^ CB / N + 1) * Real.exp (-(24 * a * u)) +
      Real.exp (-((20 * a + 100) * u))) / Real.exp (-(10 * a * u))) ≤
      u ^ (|CB| + 24 * B + 1) := by
  have hu0 : 0 < u := by linarith
  have hu1 : 1 ≤ u := by linarith
  have hN0 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  set T := u ^ |CB| with hT
  set V := u ^ (24 * B) with hV
  have hT1 : 1 ≤ T := Real.one_le_rpow hu1 (abs_nonneg _)
  have hV1 : 1 ≤ V := Real.one_le_rpow hu1 (by linarith)
  have hCB : u ^ CB ≤ T := Real.rpow_le_rpow_of_exponent_le hu1 (le_abs_self _)
  have hCB0 : 0 ≤ u ^ CB := Real.rpow_nonneg hu0.le _
  have hq : u ^ CB / N ≤ T := (div_le_self hCB0 hN0).trans hCB
  have hq0 : 0 ≤ u ^ CB / N := by positivity
  have hE : u ^ (|CB| + 24 * B + 1) = T * V * u := by
    rw [Real.rpow_add hu0, Real.rpow_add hu0, Real.rpow_one]
  have h1 : s * (u ^ CB / N) ≤ 2 * V * T := by
    rw [mul_div_assoc', div_le_iff₀ (by linarith)]
    calc s * u ^ CB ≤ (2 * V * N) * T := mul_le_mul hs1 hCB hCB0 (by positivity)
      _ = _ := by ring
  have hdiv : ∀ x : ℝ, x / Real.exp (-(10 * a * u)) = x * Real.exp (10 * a * u) := by
    intro x; rw [Real.exp_neg, div_inv_eq_mul]
  have h2 : s * (Real.exp (-(24 * a * u)) * Real.exp (10 * a * u)) ≤ 1 := by
    calc _ ≤ Real.exp (13 * u) * (Real.exp (-(24 * a * u)) * Real.exp (10 * a * u)) := by gcongr
      _ = Real.exp ((13 - 14 * a) * u) := by rw [← Real.exp_add, ← Real.exp_add]; ring_nf
      _ ≤ 1 := Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg (by linarith) hu0.le)
  have h3 : s * (Real.exp (-((20 * a + 100) * u)) * Real.exp (10 * a * u)) ≤ 1 := by
    calc _ ≤ Real.exp (13 * u) * (Real.exp (-((20 * a + 100) * u)) * Real.exp (10 * a * u)) := by
          gcongr
      _ = Real.exp ((-87 - 10 * a) * u) := by rw [← Real.exp_add, ← Real.exp_add]; ring_nf
      _ ≤ 1 := Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg (by linarith) hu0.le)
  rw [hdiv, hE]
  have h4 : (u ^ CB / N + 1) * (s * (Real.exp (-(24 * a * u)) * Real.exp (10 * a * u))) ≤
      (T + 1) * 1 := mul_le_mul (by linarith) h2 (by positivity) (by positivity)
  have h5 : 1 ≤ T * V := one_le_mul_of_one_le_of_one_le hT1 hV1
  have h6 : T ≤ T * V := le_mul_of_one_le_right (by linarith) hV1
  have h7 : T * V * 8 ≤ T * V * u := mul_le_mul_of_nonneg_left hu (by linarith)
  linarith

/-- The suprema of the lifts against the exponent of Lemma 24 [lem:trace]. -/
private lemma domain_lift_size {u a C₁ Cr n r : ℝ} (hC₁ : 0 < C₁) (ha : 10100 < a) (hu : 8 ≤ u)
    (hK : 720 * (|Cr| + 2) ^ 2 * (16 * (C₁ + 1) ^ 2 * 1600 ^ 4) ≤ u)
    (hr0 : 0 ≤ r) (hn : n ^ 2 ≤ 1600 * Real.exp (13 * u)) (hr : r ≤ |Cr| * u ^ 3 + 1) :
    (r + 1) ^ 2 * ((C₁ + 1) * n ^ 2 * (2 * n ^ 2) * (2 * Real.exp (2 * a * u))) ^ 2 ≤
      Real.exp ((20 * a + 100) * u) := by
  have hu0 : 0 < u := by linarith
  have hu3 : 1 ≤ u ^ 3 := one_le_pow₀ (by linarith)
  have h1 : r + 1 ≤ (|Cr| + 2) * u ^ 3 := by linarith
  have h2 : (r + 1) ^ 2 ≤ (|Cr| + 2) ^ 2 * (720 * Real.exp u) := by
    have h3 : u ^ 6 ≤ 720 * Real.exp u := by
      have := Real.pow_div_factorial_le_exp u hu0.le 6
      norm_num [Nat.factorial] at this
      linarith
    calc (r + 1) ^ 2 ≤ ((|Cr| + 2) * u ^ 3) ^ 2 := pow_le_pow_left₀ (by linarith) h1 2
      _ = (|Cr| + 2) ^ 2 * u ^ 6 := by ring
      _ ≤ _ := by gcongr
  have h4 : (n ^ 2) ^ 4 ≤ (1600 * Real.exp (13 * u)) ^ 4 := pow_le_pow_left₀ (sq_nonneg n) hn 4
  have h5 : ((C₁ + 1) * n ^ 2 * (2 * n ^ 2) * (2 * Real.exp (2 * a * u))) ^ 2 =
      16 * (C₁ + 1) ^ 2 * (n ^ 2) ^ 4 * Real.exp (2 * a * u) ^ 2 := by ring
  rw [h5]
  have hue : u ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
  calc _ ≤ (|Cr| + 2) ^ 2 * (720 * Real.exp u) *
        (16 * (C₁ + 1) ^ 2 * (1600 * Real.exp (13 * u)) ^ 4 * Real.exp (2 * a * u) ^ 2) := by
        gcongr
    _ = (720 * (|Cr| + 2) ^ 2 * (16 * (C₁ + 1) ^ 2 * 1600 ^ 4)) *
        (Real.exp u * Real.exp (13 * u) ^ 4 * Real.exp (2 * a * u) ^ 2) := by ring
    _ ≤ Real.exp u * (Real.exp u * Real.exp (13 * u) ^ 4 * Real.exp (2 * a * u) ^ 2) := by
        gcongr; exact hK.trans hue
    _ = Real.exp ((4 * a + 54) * u) := by
        rw [← Real.exp_natCast_mul, ← Real.exp_natCast_mul, ← Real.exp_add, ← Real.exp_add,
          ← Real.exp_add]
        push_cast; ring_nf
    _ ≤ _ := Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by linarith) hu0.le)

/-- The bound (28.7) [eq:P25] of the vector field at the prescribed center. The event depends on `X`
only and serves all sketches of the stated size. -/
theorem chartField_le (a₀ : ℝ) (ha : 1 < a₀) : ∃ Cn₀ B₁ : ℝ, ∀ Cn B Cr : ℝ, Cn₀ ≤ Cn → B₁ ≤ B →
    ∃ C u₀ : ℝ, ∀ (u M d : ℝ) (N n r : ℕ), ChartPar B Cr u₀ u M d N n r → ∀ o : Sq n, IsCenter o →
    ∃ G : Set (Sq n → ℝ), MeasurableSet G ∧
      stdGauss (Sq n) Gᶜ ≤ ENNReal.ofReal (Real.exp (-u ^ 2)) ∧
      ∀ X ∈ G, FormLe M d n (cvec X) (1 / 2) → ∀ Y : Matrix (Bd n) (Fin r) ℝ,
        OpLe Y (2 * Real.exp (2 * accA a₀ * u)) →
        vlen (chartField M d o ⌈Cn * u⌉₊ (ridgeEta a₀ u) Y X) ≤ u ^ C := by
  have ha' : 10100 < accA a₀ := by unfold accA; linarith
  obtain ⟨Cn₀, hclose⟩ := prodCols_close a₀ ha
  obtain ⟨C₁, hC₁, hinv⟩ := form_inverse
  unfold ridgeEta
  set a := accA a₀ with haa
  obtain ⟨B₂, htr⟩ := lem_trace (20 * a + 100) (by linarith)
  refine ⟨Cn₀, max B₂ 1, fun Cn B Cr hCn hB => ?_⟩
  have hB1 : 1 ≤ B := (le_max_right _ _).trans hB
  obtain ⟨CB, u₁, htr⟩ := htr B ((le_max_left _ _).trans hB)
  obtain ⟨u₂, hclose⟩ := hclose Cn B Cr hCn (by linarith)
  refine ⟨|CB| + 24 * B + 1, max (max u₁ u₂) (max 8 (720 * (|Cr| + 2) ^ 2 *
    (16 * (C₁ + 1) ^ 2 * 1600 ^ 4))), fun u M d N n r hP o ho => ?_⟩
  have hu1 : u₁ ≤ u := ((le_max_left _ _).trans (le_max_left _ _)).trans hP.large
  have hu2 : u₂ ≤ u := ((le_max_right _ _).trans (le_max_left _ _)).trans hP.large
  have hu8 : 8 ≤ u := ((le_max_left _ _).trans (le_max_right _ _)).trans hP.large
  have hK := ((le_max_right _ _).trans (le_max_right _ _)).trans hP.large
  have hu0 : 0 < u := by linarith
  obtain ⟨hR0, hN1, hn0, -, -, -, hn2, hr, hs1, hs2⟩ := domain_sizes hP hB1 hu8
  have hM : 0 < M := lt_of_lt_of_le one_pos hP.one_le
  have : NeZero N := ⟨by omega⟩
  obtain ⟨G₀, hG₀, hp, hW⟩ := htr u M d N
    ⟨hu1, hP.one_le, hP.log_le, hP.shift_le, hP.side, hP.fine⟩
  obtain ⟨e, hinj, he0, hcen, he⟩ := domain_embed hP.size_ge ho
  have hme : Measurable fun (X : Sq n → ℝ) (k : Site N) => X (e k) :=
    Measurable.of_eval fun k => measurable_pi_apply (e k)
  refine ⟨(fun (X : Sq n → ℝ) (k : Site N) => X (e k)) ⁻¹' G₀, hme hG₀, ?_,
    fun X hX hF Y hY => ?_⟩
  · rw [← Set.preimage_compl, ← Measure.map_apply hme hG₀.compl, domain_restrict hinj]
    exact hp
  have hin : ∀ (x : Site N) (f : Bd n), Inner x → bdry ℂ n (e x) f = 0 := by
    intro x f _
    obtain ⟨g1, g2⟩ := he x
    obtain ⟨h1, h2⟩ := ho
    have h32 := hP.size_ge
    rw [abs_le] at h1 h2
    have hb1 := ZMod.valMinAbs_mem_Ioc x.1
    have hb2 := ZMod.valMinAbs_mem_Ioc x.2
    rw [Set.mem_Ioc] at hb1 hb2
    simp only [lift] at g1 g2
    simp only [bdry, Matrix.of_apply]
    refine ite_eq_right ?_
    rintro (⟨-, h, -⟩ | ⟨-, h, -⟩ | ⟨-, h, -⟩ | ⟨-, h, -⟩) <;> omega
  set s := 2 * Real.exp (2 * a * u) with hs
  have hs0 : 0 ≤ s := by positivity
  have hs1' : 1 ≤ s := by
    have : 1 ≤ Real.exp (2 * a * u) := Real.one_le_exp (by positivity)
    linarith
  set Yc : Matrix (Bd n) (Fin r) ℂ := Y.map fun s => (s : ℂ) with hYc
  have hYc' : OpLe Yc s := domain_opLe_cast hY hs0
  obtain ⟨hdet, hG, -, -⟩ := hinv n M d (cvec X) hn0 hM hF
  obtain ⟨-, hcl⟩ := hclose u M d N n r { hP with large := hu2 } o (cvec X) Yc hF hYc'
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn0
  have hn21 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := one_le_pow₀ hn1
  set β := (C₁ + 1) * (n : ℝ) ^ 2 * (2 * (n : ℝ) ^ 2) * s with hβ
  have hG' : OpLe (chartPencil M d n (cvec X))⁻¹ ((C₁ + 1) * (n : ℝ) ^ 2) := fun v =>
    (hG v).trans (mul_le_mul_of_nonneg_right (by linarith) (domain_vlen_nonneg v))
  have hg1 : 1 ≤ (C₁ + 1) * (n : ℝ) ^ 2 := one_le_mul_of_one_le_of_one_le (by linarith) hn21
  have h2s : 1 ≤ 2 * (n : ℝ) ^ 2 * s := one_le_mul_of_one_le_of_one_le (by linarith) hs1'
  have hβg : (C₁ + 1) * (n : ℝ) ^ 2 ≤ β := by
    rw [hβ, mul_assoc]; exact le_mul_of_one_le_right (by linarith) h2s
  have hFo : OpLe ((chartPencil M d n (cvec X))⁻¹ * bdry ℂ n * Yc) β :=
    domain_opLe_mul (domain_opLe_mul hG' (domain_bdry_opLe hn0) (by linarith)) hYc' (by positivity)
  have hq0 : 0 ≤ u ^ CB := Real.rpow_nonneg hu0.le _
  have hcenter := domain_scale _ o fun c hc =>
    domain_cols_center hinj he0 hcen he hin hq0 (hW _ hX) hdet Yc (hg1.trans hβg)
      (domain_lift_size hC₁ ha' hu8 hK (Nat.cast_nonneg r) hn2 hr)
      (fun x => (domain_opLe_entry hG' x o).trans hβg) (domain_opLe_entry hFo) c hc
  set J := prodCols o (chartPencil M d n (cvec X))⁻¹ Yc with hJ
  set J₀ := prodCols o (neumann M d n ⌈Cn * u⌉₊ X) Y with hJ₀
  set ε := Real.exp (-(24 * a * u)) with hε
  have hJJ : prodCols o (neumann M d n ⌈Cn * u⌉₊ (cvec X)) Yc = J₀.map fun s => (s : ℂ) := by
    rw [domain_neumann_map, domain_cols_map]
  rw [hJJ] at hcl
  have hη : 0 < Real.exp (-(10 * a * u)) := Real.exp_pos _
  set q := u ^ CB / N with hq
  have hq' : 0 ≤ q := by positivity
  have hridge := (ridgeProj_bounds hη J₀).2.2.2 o q
    ((q + 1) * ε + Real.exp (-((20 * a + 100) * u))) hq' (by positivity) fun c => by
      have e1 : (J₀.map fun s => (s : ℂ)) *ᵥ cvec c = cvec (J₀ *ᵥ c) := by
        funext i
        simp [mulVec, dotProduct, cvec]
      have h1 := hcl (cvec c)
      rw [sub_mulVec, e1, domain_vlen_cvec] at h1
      set w := J *ᵥ cvec c with hw
      have h2 := hcenter (cvec c)
      rw [← hw, domain_vlen_cvec] at h2
      have h3 : vlen w ≤ vlen (J₀ *ᵥ c) + ε * vlen c := by
        have h4 := domain_vlen_sub (cvec (J₀ *ᵥ c)) (cvec (J₀ *ᵥ c) - w)
        rw [sub_sub_cancel, domain_vlen_cvec] at h4
        linarith
      have h5 : |(J₀ *ᵥ c) o| ≤ ‖w o‖ + ε * vlen c := by
        have h6 := (domain_norm_le_vlen (cvec (J₀ *ᵥ c) - w) o).trans h1
        have h7 := norm_add_le ((cvec (J₀ *ᵥ c) - w) o) (w o)
        rw [Pi.sub_apply, sub_add_cancel] at h7
        rw [Pi.sub_apply] at h6
        have h8 : ‖cvec (J₀ *ᵥ c) o‖ = |(J₀ *ᵥ c) o| := by
          rw [cvec, Complex.norm_real, Real.norm_eq_abs]
        rw [h8] at h7
        linarith
      have h9 := mul_le_mul_of_nonneg_left h3 hq'
      linarith
  have hfield : chartField M d o ⌈Cn * u⌉₊ (Real.exp (-(10 * a * u))) Y X =
      (-Real.sqrt M) • fun x => ridgeProj (Real.exp (-(10 * a * u))) J₀ x o := rfl
  rw [hfield, domain_vlen_smul, norm_neg, Real.norm_of_nonneg hR0.le]
  exact (mul_le_mul_of_nonneg_left hridge hR0.le).trans
    (domain_ridge_size hu8 hB1 ha' hN1 hR0.le hs1 hs2)

/-! ### Polynomials of bounded degree -/

/-- `f` is a complex polynomial of degree at most `a`. -/
def domain_isPoly {ι : Type*} (a : ℕ) (f : (ι → ℂ) → ℂ) : Prop :=
  ∃ p : MvPolynomial ι ℂ, p.totalDegree ≤ a ∧ ∀ Z, f Z = MvPolynomial.eval Z p

private lemma domain_poly_const {ι : Type*} (a : ℕ) (c : ℂ) :
    domain_isPoly a fun _ : ι → ℂ => c :=
  ⟨MvPolynomial.C c, by simp, fun Z => by simp⟩

private lemma domain_poly_add {ι : Type*} {a : ℕ} {f g : (ι → ℂ) → ℂ} (hf : domain_isPoly a f)
    (hg : domain_isPoly a g) : domain_isPoly a fun Z => f Z + g Z := by
  obtain ⟨p, hp, hpe⟩ := hf
  obtain ⟨q, hq, hqe⟩ := hg
  exact ⟨p + q, (MvPolynomial.totalDegree_add _ _).trans (max_le hp hq), fun Z => by
    simp only [hpe, hqe, map_add]⟩

private lemma domain_poly_mul {ι : Type*} {a b : ℕ} {f g : (ι → ℂ) → ℂ} (hf : domain_isPoly a f)
    (hg : domain_isPoly b g) : domain_isPoly (a + b) fun Z => f Z * g Z := by
  obtain ⟨p, hp, hpe⟩ := hf
  obtain ⟨q, hq, hqe⟩ := hg
  exact ⟨p * q, (MvPolynomial.totalDegree_mul _ _).trans (add_le_add hp hq), fun Z => by
    simp only [hpe, hqe, map_mul]⟩

private lemma domain_poly_mono {ι : Type*} {a b : ℕ} {f : (ι → ℂ) → ℂ} (hf : domain_isPoly a f)
    (h : a ≤ b) : domain_isPoly b f := by
  obtain ⟨p, hp, hpe⟩ := hf
  exact ⟨p, hp.trans h, hpe⟩

private lemma domain_poly_sum {ι τ : Type*} {a : ℕ} (s : Finset τ) {f : τ → (ι → ℂ) → ℂ}
    (hf : ∀ t ∈ s, domain_isPoly a (f t)) : domain_isPoly a fun Z => ∑ t ∈ s, f t Z := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using domain_poly_const a 0
  | insert t s ht ih =>
    simp only [Finset.sum_insert ht]
    exact domain_poly_add (hf t (Finset.mem_insert_self t s))
      (ih fun t' h => hf t' (Finset.mem_insert_of_mem h))

private lemma domain_poly_prod {ι τ : Type*} {a : ℕ} (s : Finset τ) {f : τ → (ι → ℂ) → ℂ}
    (hf : ∀ t ∈ s, domain_isPoly a (f t)) : domain_isPoly (s.card * a) fun Z => ∏ t ∈ s, f t Z := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using domain_poly_const 0 1
  | insert t s ht ih =>
    simp only [Finset.prod_insert ht, Finset.card_insert_of_notMem ht]
    exact domain_poly_mono (domain_poly_mul (hf t (Finset.mem_insert_self t s))
      (ih fun t' h => hf t' (Finset.mem_insert_of_mem h))) (le_of_eq (by ring))

private lemma domain_poly_mat {ι α β γ : Type*} [Fintype β] {a b : ℕ}
    {A : (ι → ℂ) → Matrix α β ℂ} {B : (ι → ℂ) → Matrix β γ ℂ}
    (hA : ∀ i j, domain_isPoly a fun Z => A Z i j) (hB : ∀ i j, domain_isPoly b fun Z => B Z i j)
    (i : α) (j : γ) : domain_isPoly (a + b) fun Z => (A Z * B Z) i j := by
  simp only [Matrix.mul_apply]
  exact domain_poly_sum _ fun k _ => domain_poly_mul (hA i k) (hB k j)

private lemma domain_poly_det {ι κ : Type*} [Fintype κ] [DecidableEq κ] {a : ℕ}
    {A : (ι → ℂ) → Matrix κ κ ℂ} (hA : ∀ i j, domain_isPoly a fun Z => A Z i j) :
    domain_isPoly (Fintype.card κ * a) fun Z => (A Z).det := by
  simp only [Matrix.det_apply', ← Finset.card_univ]
  refine domain_poly_sum _ fun σ _ => ?_
  exact domain_poly_mono (domain_poly_mul (domain_poly_const 0 _)
    (domain_poly_prod Finset.univ fun i _ => hA (σ i) i)) (zero_add _).le

private lemma domain_poly_real {ι : Type*} {a : ℕ} (p : MvPolynomial ι ℝ) (hp : p.totalDegree ≤ a) :
    domain_isPoly a fun Z => MvPolynomial.aeval Z p := by
  refine ⟨MvPolynomial.map (algebraMap ℝ ℂ) p, le_trans ?_ hp, fun Z => ?_⟩
  · exact Finset.sup_mono (MvPolynomial.support_map_subset _ _)
  · simp only [MvPolynomial.eval_map, MvPolynomial.aeval_def]

/-! ### The denominator of the ridge -/

/-- The determinant of the ridge matrix `J₀ᵀ J₀ + η²` at complex fields and sketches,
(29.4) [eq:P29]. -/
def domain_den (M d : ℝ) {n r : ℕ} (o : Sq n) (k : ℕ) (η : ℝ) (Y : Matrix (Bd n) (Fin r) ℂ)
    (Z : Sq n → ℂ) : ℂ :=
  ((prodCols o (neumann M d n k Z) Y)ᵀ * prodCols o (neumann M d n k Z) Y +
    ((η : ℂ) ^ 2) • (1 : Matrix (Option (Fin r) × Fin r) (Option (Fin r) × Fin r) ℂ)).det

private lemma domain_den_poly (M d : ℝ) {n r : ℕ} (o : Sq n) (k : ℕ) (η : ℝ)
    (Y : Matrix (Bd n) (Fin r) ℂ) :
    domain_isPoly (4 * k * r * (r + 1)) (domain_den M d o k η Y) := by
  have hS : ∀ x z, domain_isPoly 1 fun Z : Sq n → ℂ =>
      (Matrix.diagonal fun x => ((d : ℝ) : ℂ) + Z x / ((Real.sqrt M : ℝ) : ℂ)) x z := by
    intro x z
    by_cases h : x = z
    · subst h
      simp only [Matrix.diagonal_apply_eq]
      refine domain_poly_add (domain_poly_const 1 _) ⟨MvPolynomial.C ((Real.sqrt M : ℝ) : ℂ)⁻¹ *
        MvPolynomial.X x, ?_, fun Z => ?_⟩
      · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
        simp
      · simp [div_eq_inv_mul]
    · simpa [h] using domain_poly_const (ι := Sq n) 1 0
  have hpow : ∀ (j : ℕ) (x z : Sq n), domain_isPoly j fun Z : Sq n → ℂ => (((dirKin ℂ n)⁻¹ *
      Matrix.diagonal fun x => ((d : ℝ) : ℂ) + Z x / ((Real.sqrt M : ℝ) : ℂ)) ^ j) x z := by
    intro j
    induction j with
    | zero => intro x z; simpa using domain_poly_const 0 _
    | succ j ih =>
      intro x z
      simp only [pow_succ]
      refine domain_poly_mat ih (fun x z => ?_) x z
      exact domain_poly_mono (domain_poly_mat (A := fun _ => (dirKin ℂ n)⁻¹)
        (fun i j => domain_poly_const 0 _) hS x z) (zero_add 1).le
  have hN : ∀ x z, domain_isPoly k fun Z : Sq n → ℂ => neumann M d n k Z x z := by
    intro x z
    simp only [neumann, Matrix.sum_apply]
    refine domain_poly_sum _ fun j hj => ?_
    exact domain_poly_mono (domain_poly_mat (B := fun _ => (dirKin ℂ n)⁻¹) (hpow j)
      (fun i j => domain_poly_const 0 _) x z) (Finset.mem_range.1 hj).le
  have hF : ∀ x j, domain_isPoly k fun Z : Sq n → ℂ => (neumann M d n k Z * bdry ℂ n * Y) x j :=
    fun x j => domain_poly_mat (B := fun _ => Y)
      (domain_poly_mat (B := fun _ => bdry ℂ n) hN fun i j => domain_poly_const 0 _)
      (fun i j => domain_poly_const 0 _) x j
  have hJ : ∀ x p, domain_isPoly (k + k) fun Z : Sq n → ℂ =>
      prodCols o (neumann M d n k Z) Y x p := by
    rintro x ⟨p, j⟩
    by_cases h : InCenter o x
    · simp only [prodCols, Matrix.of_apply, ite_eq_left h]
      refine domain_poly_mul ?_ (hF x j)
      cases p with
      | none => exact hN x o
      | some i => exact hF x i
    · simpa only [prodCols, Matrix.of_apply, ite_eq_right h] using domain_poly_const _ 0
  have hA : ∀ p q, domain_isPoly (k + k + (k + k)) fun Z : Sq n → ℂ =>
      ((prodCols o (neumann M d n k Z) Y)ᵀ * prodCols o (neumann M d n k Z) Y +
        ((η : ℂ) ^ 2) • (1 : Matrix (Option (Fin r) × Fin r) (Option (Fin r) × Fin r) ℂ)) p q := by
    intro p q
    simp only [Matrix.add_apply]
    exact domain_poly_add (domain_poly_mat (A := fun Z => (prodCols o (neumann M d n k Z) Y)ᵀ)
      (fun i j => hJ j i) hJ p q) (domain_poly_const _ _)
  refine domain_poly_mono (domain_poly_det hA) (le_of_eq ?_)
  simp only [Fintype.card_prod, Fintype.card_option, Fintype.card_fin]
  ring

private lemma domain_den_real (M d : ℝ) {n r : ℕ} (o : Sq n) (k : ℕ) {η : ℝ} (hη : 0 < η)
    (Y : Matrix (Bd n) (Fin r) ℝ) (X : Sq n → ℝ) :
    domain_den M d o k η (Y.map fun s => (s : ℂ)) (cvec X) ≠ 0 := by
  have h1 := (ridgeProj_bounds hη (prodCols o (neumann M d n k X) Y)).1
  set J := prodCols o (neumann M d n k X) Y with hJ
  have h2 : ((J.map fun s => (s : ℂ))ᵀ * (J.map fun s => (s : ℂ)) + (((η : ℝ) : ℂ) ^ 2) •
      (1 : Matrix (Option (Fin r) × Fin r) (Option (Fin r) × Fin r) ℂ)) =
      Complex.ofRealHom.mapMatrix (Jᵀ * J + (η ^ 2) • 1) := by
    rw [← transpose_map, ← domain_mul_map]
    ext i j
    by_cases h : i = j
    · subst h; simp
    · simp [h]
  rw [domain_den, domain_neumann_map, domain_cols_map, ← hJ, h2, ← RingHom.map_det]
  exact fun h => h1.ne_zero (Complex.ofReal_eq_zero.1 h)

/-! ### Smoothness in the pair (complex field, complex sketch) -/

section Smooth

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {p₀ : E}

private lemma domain_sm_mul {α β γ : Type*} [Fintype β] {A : E → Matrix α β ℂ}
    {B : E → Matrix β γ ℂ} (hA : ∀ i j, ContDiffAt ℂ 1 (fun p => A p i j) p₀)
    (hB : ∀ i j, ContDiffAt ℂ 1 (fun p => B p i j) p₀) (i : α) (j : γ) :
    ContDiffAt ℂ 1 (fun p => (A p * B p) i j) p₀ := by
  simp only [Matrix.mul_apply]
  exact ContDiffAt.sum fun k _ => (hA i k).mul (hB k j)

private lemma domain_sm_det {κ : Type*} [Fintype κ] [DecidableEq κ] {A : E → Matrix κ κ ℂ}
    (hA : ∀ i j, ContDiffAt ℂ 1 (fun p => A p i j) p₀) :
    ContDiffAt ℂ 1 (fun p => (A p).det) p₀ := by
  simp only [Matrix.det_apply']
  exact ContDiffAt.sum fun σ _ => contDiffAt_const.mul (contDiffAt_prod fun i _ => hA (σ i) i)

private lemma domain_sm_inv {κ : Type*} [Fintype κ] [DecidableEq κ] {A : E → Matrix κ κ ℂ}
    (hA : ∀ i j, ContDiffAt ℂ 1 (fun p => A p i j) p₀) (h0 : (A p₀).det ≠ 0) (i j : κ) :
    ContDiffAt ℂ 1 (fun p => (A p)⁻¹ i j) p₀ := by
  simp only [inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul, adjugate_apply]
  refine ((domain_sm_det hA).inv h0).mul (domain_sm_det fun a b => ?_)
  simp only [updateRow_apply]
  split_ifs
  · exact contDiffAt_const
  · exact hA a b

private lemma domain_sm_cols (M d : ℝ) {n r : ℕ} (o : Sq n) (k : ℕ) {Z : E → Sq n → ℂ}
    {Y : E → Matrix (Bd n) (Fin r) ℂ} (hZ : ∀ x, ContDiffAt ℂ 1 (fun p => Z p x) p₀)
    (hY : ∀ e j, ContDiffAt ℂ 1 (fun p => Y p e j) p₀) (x : Sq n) (q : Option (Fin r) × Fin r) :
    ContDiffAt ℂ 1 (fun p => prodCols o (neumann M d n k (Z p)) (Y p) x q) p₀ := by
  have hS : ∀ x z, ContDiffAt ℂ 1 (fun p =>
      (Matrix.diagonal fun x => ((d : ℝ) : ℂ) + Z p x / ((Real.sqrt M : ℝ) : ℂ)) x z) p₀ := by
    intro x z
    by_cases h : x = z
    · subst h
      simp only [Matrix.diagonal_apply_eq, div_eq_mul_inv]
      exact contDiffAt_const.add ((hZ x).mul contDiffAt_const)
    · simpa [h] using contDiffAt_const
  have hpow : ∀ (j : ℕ) (x z : Sq n), ContDiffAt ℂ 1 (fun p => (((dirKin ℂ n)⁻¹ *
      Matrix.diagonal fun x => ((d : ℝ) : ℂ) + Z p x / ((Real.sqrt M : ℝ) : ℂ)) ^ j) x z) p₀ := by
    intro j
    induction j with
    | zero => intro x z; simpa using contDiffAt_const
    | succ j ih =>
      intro x z
      simp only [pow_succ]
      exact domain_sm_mul ih (domain_sm_mul (A := fun _ => (dirKin ℂ n)⁻¹)
        (fun i j => contDiffAt_const) hS) x z
  have hN : ∀ x z, ContDiffAt ℂ 1 (fun p => neumann M d n k (Z p) x z) p₀ := by
    intro x z
    simp only [neumann, Matrix.sum_apply]
    exact ContDiffAt.sum fun j _ => domain_sm_mul (B := fun _ => (dirKin ℂ n)⁻¹) (hpow j)
      (fun i j => contDiffAt_const) x z
  have hF : ∀ x j, ContDiffAt ℂ 1 (fun p => (neumann M d n k (Z p) * bdry ℂ n * Y p) x j) p₀ :=
    domain_sm_mul (domain_sm_mul (B := fun _ => bdry ℂ n) hN fun i j => contDiffAt_const) hY
  obtain ⟨q, j⟩ := q
  by_cases h : InCenter o x
  · simp only [prodCols, Matrix.of_apply, ite_eq_left h]
    refine ContDiffAt.mul ?_ (hF x j)
    cases q with
    | none => exact hN x o
    | some i => exact hF x i
  · simpa only [prodCols, Matrix.of_apply, ite_eq_right h] using contDiffAt_const

private lemma domain_sm_ridge (M d : ℝ) {n r : ℕ} (o : Sq n) (k : ℕ) (η : ℝ) {Z : E → Sq n → ℂ}
    {Y : E → Matrix (Bd n) (Fin r) ℂ} (hZ : ∀ x, ContDiffAt ℂ 1 (fun p => Z p x) p₀)
    (hY : ∀ e j, ContDiffAt ℂ 1 (fun p => Y p e j) p₀) (i j : Option (Fin r) × Fin r) :
    ContDiffAt ℂ 1 (fun p => ((prodCols o (neumann M d n k (Z p)) (Y p))ᵀ *
      prodCols o (neumann M d n k (Z p)) (Y p) + ((η : ℂ) ^ 2) •
        (1 : Matrix (Option (Fin r) × Fin r) (Option (Fin r) × Fin r) ℂ)) i j) p₀ := by
  simp only [Matrix.add_apply]
  have hJ := domain_sm_cols (p₀ := p₀) M d o k hZ hY
  exact (domain_sm_mul (A := fun p => (prodCols o (neumann M d n k (Z p)) (Y p))ᵀ)
    (fun i j => hJ j i) hJ i j).add contDiffAt_const

private lemma domain_sm_den (M d : ℝ) {n r : ℕ} (o : Sq n) (k : ℕ) (η : ℝ) {Z : E → Sq n → ℂ}
    {Y : E → Matrix (Bd n) (Fin r) ℂ} (hZ : ∀ x, ContDiffAt ℂ 1 (fun p => Z p x) p₀)
    (hY : ∀ e j, ContDiffAt ℂ 1 (fun p => Y p e j) p₀) :
    ContDiffAt ℂ 1 (fun p => domain_den M d o k η (Y p) (Z p)) p₀ :=
  domain_sm_det (domain_sm_ridge M d o k η hZ hY)

private lemma domain_sm_field (M d : ℝ) {n r : ℕ} (o : Sq n) (k : ℕ) (η : ℝ) {Z : E → Sq n → ℂ}
    {Y : E → Matrix (Bd n) (Fin r) ℂ} (hZ : ∀ x, ContDiffAt ℂ 1 (fun p => Z p x) p₀)
    (hY : ∀ e j, ContDiffAt ℂ 1 (fun p => Y p e j) p₀)
    (h0 : domain_den M d o k η (Y p₀) (Z p₀) ≠ 0) :
    ContDiffAt ℂ 1 (fun p => chartField M d o k η (Y p) (Z p)) p₀ := by
  refine contDiffAt_pi.2 fun x => ?_
  have hJ := domain_sm_cols (p₀ := p₀) M d o k hZ hY
  have hI := domain_sm_inv (domain_sm_ridge (p₀ := p₀) M d o k η hZ hY) h0
  simp only [chartField, chartDir, ridgeProj]
  exact contDiffAt_const.mul (domain_sm_mul (domain_sm_mul hJ hI)
    (B := fun p => (prodCols o (neumann M d n k (Z p)) (Y p))ᵀ) (fun i j => hJ j i) x o)

private lemma domain_sm_obs (M d : ℝ) {n : ℕ} (o : Sq n) {Z : Sq n → ℂ}
    (h0 : (chartPencil M d n Z).det ≠ 0) : ContDiffAt ℂ 1 (chartObs M d o) Z := by
  refine domain_sm_inv (A := fun Z => chartPencil M d n Z) (fun x z => ?_) h0 o o
  simp only [chartPencil, Matrix.sub_apply]
  refine contDiffAt_const.sub ?_
  by_cases h : x = z
  · subst h
    simp only [Matrix.diagonal_apply_eq, div_eq_mul_inv]
    exact contDiffAt_const.add ((contDiffAt_pi.1 contDiffAt_id x).mul contDiffAt_const)
  · simpa [h] using contDiffAt_const

end Smooth

/-! ### The open set of regular pairs -/

private lemma domain_vlen_continuous {ι 𝕜 : Type*} [Fintype ι] [RCLike 𝕜] :
    Continuous fun v : ι → 𝕜 => vlen v := by
  unfold vlen
  fun_prop

private lemma domain_ball_compact {ι : Type*} [Fintype ι] (ρ : ℝ) :
    IsCompact {v : ι → ℂ | vlen v ≤ ρ} := by
  refine Metric.isCompact_of_isClosed_isBounded
    (isClosed_le domain_vlen_continuous continuous_const) ?_
  refine (Metric.isBounded_closedBall (x := (0 : ι → ℂ)) (r := max ρ 0)).subset fun v hv => ?_
  rw [mem_closedBall_zero_iff]
  exact (pi_norm_le_iff_of_nonneg (le_max_right _ _)).2 fun i =>
    ((domain_norm_le_vlen v i).trans hv).trans (le_max_left _ _)

private lemma domain_open_forall {α β : Type*} [TopologicalSpace α] [TopologicalSpace β] {K : Set β}
    (hK : IsCompact K) {U : Set (α × β)} (hU : IsOpen U) : IsOpen {a | ∀ b ∈ K, (a, b) ∈ U} := by
  rw [isOpen_iff_mem_nhds]
  intro a ha
  exact hK.eventually_forall_of_forall_eventually (P := fun a b => (a, b) ∈ U)
    fun b hb => hU.mem_nhds (ha b hb)

/-- The pairs (complex field, real sketch) at which the ridge is invertible, the vector field and
its Gaussian divergence are below `Q`, and the form (29.1) [eq:P26] is below `3/8`. -/
def domain_reg (M d : ℝ) {n r : ℕ} (o : Sq n) (k : ℕ) (η Q : ℝ) :
    Set ((Sq n → ℂ) × (Bd n × Fin r → ℝ)) :=
  {q | domain_den M d o k η ((sketchMat q.2).map fun s => (s : ℂ)) q.1 ≠ 0 ∧
    vlen (chartFieldC M d o k η q.2 q.1) < Q ∧ ‖holDiv (chartFieldC M d o k η q.2) q.1‖ < Q ∧
    ∃ s < (3 / 8 : ℝ), FormLe M d n q.1 s}

/-- The vector field and its Gaussian divergence are continuous in the pair where the ridge is
invertible. -/
private lemma domain_continuousAt (M d : ℝ) {n r : ℕ} (o : Sq n) (k : ℕ) (η : ℝ)
    (q₀ : (Sq n → ℂ) × (Bd n × Fin r → ℝ))
    (h0 : domain_den M d o k η ((sketchMat q₀.2).map fun s => (s : ℂ)) q₀.1 ≠ 0) :
    ContinuousAt (fun q : (Sq n → ℂ) × (Bd n × Fin r → ℝ) => chartFieldC M d o k η q.2 q.1) q₀ ∧
    ContinuousAt (fun q : (Sq n → ℂ) × (Bd n × Fin r → ℝ) =>
      holDiv (chartFieldC M d o k η q.2) q.1) q₀ := by
  let ψ : (Sq n → ℂ) × (Bd n × Fin r → ℝ) → (Sq n → ℂ) × (Bd n × Fin r → ℂ) :=
    fun q => (q.1, fun t => (q.2 t : ℂ))
  have hψ : Continuous ψ := by fun_prop
  let f : (Sq n → ℂ) × (Bd n × Fin r → ℂ) → (Sq n → ℂ) → Sq n → ℂ := fun p Z =>
    chartField M d o k η (Matrix.of fun e j => p.2 (e, j)) Z
  have hf : ∀ q Z, f (ψ q) Z = chartFieldC M d o k η q.2 Z := fun q Z => rfl
  have h1 : ContDiffAt ℂ 1 (Function.uncurry f) (ψ q₀, (ψ q₀).1) := by
    refine domain_sm_field (E := ((Sq n → ℂ) × (Bd n × Fin r → ℂ)) × (Sq n → ℂ)) M d o k η
      (Z := fun p => p.2) (Y := fun p => Matrix.of fun e j => p.1.2 (e, j)) (fun x => ?_)
      (fun e j => ?_) h0
    · fun_prop
    · simp only [Matrix.of_apply]
      fun_prop
  have h2 : ContDiffAt ℂ 0 (fun p : (Sq n → ℂ) × (Bd n × Fin r → ℂ) => fderiv ℂ (f p) p.1) (ψ q₀) :=
    ContDiffAt.fderiv (g := Prod.fst) h1 contDiffAt_fst (by norm_num)
  have h3 : ContinuousAt (fun q => fderiv ℂ (chartFieldC M d o k η q.2) q.1) q₀ :=
    ContinuousAt.comp (f := ψ) (g := fun p => fderiv ℂ (f p) p.1) h2.continuousAt hψ.continuousAt
  have h4 : ContinuousAt (fun q : (Sq n → ℂ) × (Bd n × Fin r → ℝ) =>
      chartFieldC M d o k η q.2 q.1) q₀ :=
    ContinuousAt.comp (f := fun q => (ψ q, (ψ q).1)) (g := Function.uncurry f) h1.continuousAt
      (hψ.prodMk (continuous_fst.comp hψ)).continuousAt
  refine ⟨h4, ?_⟩
  unfold holDiv
  refine tendsto_finsetSum _ fun i _ => ?_
  have h5 : ContinuousAt (fun q => fderiv ℂ (chartFieldC M d o k η q.2) q.1 (Pi.single i 1) i) q₀ :=
    (continuousAt_pi.1 (h3.clm_apply continuousAt_const) i)
  have h6 : ContinuousAt (fun q : (Sq n → ℂ) × (Bd n × Fin r → ℝ) => q.1 i) q₀ :=
    ((continuous_apply i).comp continuous_fst).continuousAt
  exact h5.sub (h6.mul (continuousAt_pi.1 h4 i))

private lemma domain_den_continuous (M d : ℝ) {n r : ℕ} (o : Sq n) (k : ℕ) (η : ℝ) :
    Continuous fun q : (Sq n → ℂ) × (Bd n × Fin r → ℝ) =>
      domain_den M d o k η ((sketchMat q.2).map fun s => (s : ℂ)) q.1 := by
  have h4 : Continuous fun p : (Sq n → ℂ) × (Bd n × Fin r → ℂ) =>
      domain_den M d o k η (Matrix.of fun e j => p.2 (e, j)) p.1 := by
    refine continuous_iff_continuousAt.2 fun p₀ => ?_
    have hZ : ∀ x, ContDiffAt ℂ 1 (fun p : (Sq n → ℂ) × (Bd n × Fin r → ℂ) => p.1 x) p₀ :=
      fun x => by fun_prop
    have hY : ∀ (e : Bd n) (j : Fin r), ContDiffAt ℂ 1
        (fun p : (Sq n → ℂ) × (Bd n × Fin r → ℂ) => p.2 (e, j)) p₀ := fun e j => by fun_prop
    have h := domain_sm_den M d o k η (Z := fun p : (Sq n → ℂ) × (Bd n × Fin r → ℂ) => p.1)
      (Y := fun p => Matrix.of fun e j => p.2 (e, j)) hZ hY
    exact h.continuousAt
  have h5 : Continuous fun q : (Sq n → ℂ) × (Bd n × Fin r → ℝ) =>
      ((q.1, fun t => (q.2 t : ℂ)) : (Sq n → ℂ) × (Bd n × Fin r → ℂ)) := by fun_prop
  have e : ∀ Y : Bd n × Fin r → ℝ, ((sketchMat Y).map fun s => (s : ℂ)) =
      Matrix.of fun e j => ((Y (e, j) : ℝ) : ℂ) := fun Y => rfl
  have h6 := h4.comp h5
  simp only [Function.comp_def] at h6
  simpa only [e] using h6

private lemma domain_reg_open {M d : ℝ} {n r : ℕ} (hn : 0 < n) (hM : 0 < M) (o : Sq n) (k : ℕ)
    (η Q : ℝ) : IsOpen (domain_reg (r := r) M d o k η Q) := by
  rw [isOpen_iff_mem_nhds]
  rintro q₀ ⟨h0, h1, h2, s, hs, h3⟩
  obtain ⟨hc1, hc2⟩ := domain_continuousAt M d o k η q₀ h0
  have hc0 := (domain_den_continuous (r := r) M d o k η).continuousAt (x := q₀)
  obtain ⟨C, hC, hdisp⟩ := form_displace
  set K := C * n * (1 + Real.log n) / Real.sqrt M with hK
  have hc3 : Continuous fun q : (Sq n → ℂ) × (Bd n × Fin r → ℝ) => s + K * vlen (q.1 - q₀.1) := by
    have := domain_vlen_continuous (ι := Sq n) (𝕜 := ℂ)
    fun_prop
  have h6 : s + K * vlen (q₀.1 - q₀.1) < 3 / 8 := by
    rw [sub_self, domain_vlen_zero, mul_zero, add_zero]; exact hs
  filter_upwards [hc0.eventually_ne h0,
    (domain_vlen_continuous.continuousAt.comp hc1).eventually_lt continuousAt_const h1,
    hc2.norm.eventually_lt continuousAt_const h2,
    hc3.continuousAt.eventually_lt continuousAt_const h6] with q g0 g1 g2 g3
  refine ⟨g0, g1, g2, _, g3, ?_⟩
  have := hdisp n M d s q₀.1 (q.1 - q₀.1) hn hM h3
  rwa [add_sub_cancel] at this

/-- The fields whose closed Euclidean ball of radius `ρ` consists of regular pairs with `Y`. -/
def domain_dom (M d : ℝ) {n r : ℕ} (o : Sq n) (k : ℕ) (η Q ρ : ℝ) (Y : Bd n × Fin r → ℝ) :
    Set (Sq n → ℂ) :=
  {Z | ∀ v : Sq n → ℂ, vlen v ≤ ρ → (Z + v, Y) ∈ domain_reg M d o k η Q}

private lemma domain_dom_open {M d : ℝ} {n r : ℕ} (hn : 0 < n) (hM : 0 < M) (o : Sq n) (k : ℕ)
    (η Q ρ : ℝ) : IsOpen {q : (Sq n → ℂ) × (Bd n × Fin r → ℝ) |
      q.1 ∈ domain_dom M d o k η Q ρ q.2} := by
  have h : Continuous fun p : ((Sq n → ℂ) × (Bd n × Fin r → ℝ)) × (Sq n → ℂ) =>
      (p.1.1 + p.2, p.1.2) := by fun_prop
  exact domain_open_forall (domain_ball_compact ρ)
    ((domain_reg_open (r := r) (d := d) hn hM o k η Q).preimage h)

private lemma domain_tube_reg {M d : ℝ} {n r : ℕ} {o : Sq n} {k : ℕ} {η Q ρ : ℝ}
    {Y : Bd n × Fin r → ℝ} {Z : Sq n → ℂ} (h : Z ∈ tube (domain_dom M d o k η Q ρ Y) ρ) :
    (Z, Y) ∈ domain_reg M d o k η Q := by
  obtain ⟨Z₀, h0, h1⟩ := h
  have := h0 (Z - Z₀) h1.le
  rwa [add_sub_cancel] at this

/-- The holomorphic data of §29.3 [sub:map-3] on the tube about the domain. -/
private lemma domain_tubeField {C₁ : ℝ} (hinv : ∀ (n : ℕ) (M d : ℝ) (X : Sq n → ℂ), 0 < n → 0 < M →
      FormLe M d n X (1 / 2) → IsUnit (chartPencil M d n X).det ∧
      ∀ x z, ‖(chartPencil M d n X)⁻¹ x z‖ ≤ C₁ * (1 + Real.log n))
    {M d : ℝ} {n r : ℕ} (hn : 0 < n) (hM : 0 < M) (o : Sq n) (k : ℕ) (η : ℝ) {Q : ℝ}
    (hQ : C₁ * (1 + Real.log n) ≤ Q) (Y : Bd n × Fin r → ℝ) :
    TubeField Q (domain_dom M d o k η Q Q⁻¹ Y) (chartFieldC M d o k η Y) (chartObs M d o) := by
  have hF : ∀ Z ∈ tube (domain_dom M d o k η Q Q⁻¹ Y) Q⁻¹, FormLe M d n Z (1 / 2) := by
    intro Z hZ
    obtain ⟨-, -, -, s, hs, h⟩ := domain_tube_reg hZ
    exact domain_formLe_mono h (by linarith)
  refine ⟨fun Z hZ => ?_, fun Z hZ => ?_, fun Z hZ => (domain_tube_reg hZ).2.1.le,
    fun Z hZ => (domain_tube_reg hZ).2.2.1.le, fun Z hZ => ?_, fun X _ i => ?_, fun X _ => ?_⟩
  · have h1 : ContDiffAt ℂ 1 (chartFieldC M d o k η Y) Z :=
      domain_sm_field M d o k η (Z := fun p => p)
        (Y := fun _ => (sketchMat Y).map fun s => (s : ℂ))
        (fun x => contDiffAt_pi.1 contDiffAt_id x)
        (fun e j => contDiffAt_const) (domain_tube_reg hZ).1
    exact (h1.differentiableAt (by norm_num)).differentiableWithinAt
  · exact ((domain_sm_obs M d o (hinv n M d Z hn hM (hF Z hZ)).1.ne_zero).differentiableAt
      (by norm_num)).differentiableWithinAt
  · exact ((hinv n M d Z hn hM (hF Z hZ)).2 o o).trans hQ
  · rw [chartFieldC, domain_field_map]
    exact Complex.ofReal_im _
  · rw [chartObs, domain_pencil_map, domain_inv_map]
    exact Complex.ofReal_im _

/-! ### The divergence of a quotient of polynomials at real and complex fields -/

private lemma domain_poly_deriv {ι 𝕜 : Type*} [Fintype ι] [RCLike 𝕜] (p : MvPolynomial ι ℝ)
    (Z : ι → 𝕜) : HasFDerivAt (𝕜 := 𝕜) (fun W : ι → 𝕜 => MvPolynomial.aeval W p)
      (∑ i, (MvPolynomial.aeval Z (MvPolynomial.pderiv i p) : 𝕜) •
        (ContinuousLinearMap.proj (R := 𝕜) (φ := fun _ : ι => 𝕜) i : (ι → 𝕜) →L[𝕜] 𝕜)) Z := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a =>
    simp only [MvPolynomial.aeval_C]
    refine (hasFDerivAt_const (𝕜 := 𝕜) (algebraMap ℝ 𝕜 a) Z).congr_fderiv ?_
    refine (Finset.sum_eq_zero fun i _ => ?_).symm
    rw [MvPolynomial.pderiv_C, map_zero]
    ext v
    simp
  | add p q hp hq =>
    simp only [map_add]
    refine (hp.fun_add hq).congr_fderiv ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => (add_smul _ _ _).symm
  | mul_X p m hp =>
    simp only [map_mul, MvPolynomial.aeval_X]
    refine (hp.fun_mul (hasFDerivAt_apply (𝕜 := 𝕜) m Z)).congr_fderiv ?_
    have h1 : ∀ i, MvPolynomial.aeval Z (MvPolynomial.pderiv i (p * MvPolynomial.X m)) =
        MvPolynomial.aeval Z (MvPolynomial.pderiv i p) * Z m +
          MvPolynomial.aeval Z p * if i = m then 1 else 0 := by
      intro i
      rw [MvPolynomial.pderiv_mul, map_add, map_mul, map_mul, MvPolynomial.aeval_X,
        MvPolynomial.pderiv_X, Pi.single_apply]
      by_cases h : i = m
      · subst h; simp [add_comm]
      · simp [h, Ne.symm h]
    ext v
    simp only [h1, _root_.add_apply, _root_.smul_apply, _root_.sum_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib, mul_ite,
      mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      Finset.mul_sum]
    rw [add_comm]
    refine congrArg₂ _ (Finset.sum_congr rfl fun i _ => by ring) rfl

/-- The polynomial `D² L_b` for the field with components `pᵢ / D`, (29.4) [eq:P29]. -/
def domain_div {ι : Type*} [Fintype ι] (num : ι → MvPolynomial ι ℝ) (den : MvPolynomial ι ℝ) :
    MvPolynomial ι ℝ :=
  ∑ i, (MvPolynomial.pderiv i (num i) * den - num i * MvPolynomial.pderiv i den -
    MvPolynomial.X i * num i * den)

private lemma domain_quot_div {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [RCLike 𝕜]
    (num : ι → MvPolynomial ι ℝ) (den : MvPolynomial ι ℝ) (Z : ι → 𝕜)
    (h0 : MvPolynomial.aeval Z den ≠ 0) :
    ∑ i, (fderiv 𝕜 (fun W i => MvPolynomial.aeval W (num i) / MvPolynomial.aeval W den) Z
        (Pi.single i 1) i - Z i * (MvPolynomial.aeval Z (num i) / MvPolynomial.aeval Z den)) =
      MvPolynomial.aeval Z (domain_div num den) / MvPolynomial.aeval Z den ^ 2 := by
  have h : ∀ i, ∃ L : (ι → 𝕜) →L[𝕜] 𝕜,
      HasFDerivAt (fun W => MvPolynomial.aeval W (num i) / MvPolynomial.aeval W den) L Z ∧
      L (Pi.single i 1) = (MvPolynomial.aeval Z (MvPolynomial.pderiv i (num i)) *
          MvPolynomial.aeval Z den - MvPolynomial.aeval Z (num i) *
          MvPolynomial.aeval Z (MvPolynomial.pderiv i den)) / MvPolynomial.aeval Z den ^ 2 := by
    intro i
    have h1 := (domain_poly_deriv (num i) Z).fun_mul
      ((hasDerivAt_inv h0).comp_hasFDerivAt Z (domain_poly_deriv den Z))
    simp only [div_eq_mul_inv]
    refine ⟨_, h1, ?_⟩
    simp only [Function.comp_apply, _root_.add_apply, _root_.smul_apply, _root_.sum_apply,
      ContinuousLinearMap.proj_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    field_simp
    ring
  choose L hL hLv using h
  have hD : HasFDerivAt (fun W i => MvPolynomial.aeval W (num i) / MvPolynomial.aeval W den)
      (ContinuousLinearMap.pi L) Z := hasFDerivAt_pi.2 hL
  rw [hD.fderiv, domain_div, map_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ContinuousLinearMap.pi_apply, hLv]
  simp only [map_sub, map_mul, MvPolynomial.aeval_X]
  field_simp

/-! ### Regular pairs near a retained center -/

private lemma domain_aeval_cvec {ι : Type*} (p : MvPolynomial ι ℝ) (X : ι → ℝ) :
    MvPolynomial.aeval (cvec X) p = ((MvPolynomial.eval X p : ℝ) : ℂ) := by
  have h := MvPolynomial.aeval_algebraMap_apply (B := ℂ) X p
  rw [MvPolynomial.aeval_eq_eval] at h
  exact h

/-- The divergence of the vector field at real fields. -/
private lemma domain_gaussDiv {ι : Type*} [Fintype ι] [DecidableEq ι] {b : (ι → ℝ) → ι → ℝ}
    {num : ι → MvPolynomial ι ℝ} {den : MvPolynomial ι ℝ} (hden : ∀ X, 0 < MvPolynomial.eval X den)
    (hb : ∀ X x, b X x = MvPolynomial.eval X (num x) / MvPolynomial.eval X den) (X : ι → ℝ) :
    gaussDiv b X =
      MvPolynomial.eval X (domain_div num den) / MvPolynomial.eval X den ^ 2 := by
  have h1 : b = fun X i => MvPolynomial.aeval X (num i) / MvPolynomial.aeval X den := by
    funext X x
    rw [hb, MvPolynomial.aeval_eq_eval]
  have h := domain_quot_div (𝕜 := ℝ) num den X (by
    rw [MvPolynomial.aeval_eq_eval]; exact (hden X).ne')
  rw [h1, gaussDiv]
  rw [MvPolynomial.aeval_eq_eval] at h ⊢
  exact h

/-- A pair near a real pair is regular when the four polynomials change by at most a tenth. -/
private lemma domain_reg_of_close {M d : ℝ} {n r : ℕ} {o : Sq n} {k : ℕ} {η : ℝ} (hη : 0 < η)
    (Y : Bd n × Fin r → ℝ) {num : Sq n → MvPolynomial (Sq n) ℝ} {den : MvPolynomial (Sq n) ℝ}
    (hden : ∀ X, 0 < MvPolynomial.eval X den)
    (hreal : ∀ X x, chartField M d o k η (sketchMat Y) X x =
      MvPolynomial.eval X (num x) / MvPolynomial.eval X den)
    (hcx : ∀ Z : Sq n → ℂ, MvPolynomial.aeval Z den ≠ 0 → ∀ x, chartFieldC M d o k η Y Z x =
      MvPolynomial.aeval Z (num x) / MvPolynomial.aeval Z den)
    {X : Sq n → ℝ} {Z : Sq n → ℂ} {b L Q : ℝ}
    (h1 : ‖domain_den M d o k η ((sketchMat Y).map fun s => (s : ℂ)) Z -
      domain_den M d o k η ((sketchMat Y).map fun s => (s : ℂ)) (cvec X)‖ ≤
      1 / 10 * ‖domain_den M d o k η ((sketchMat Y).map fun s => (s : ℂ)) (cvec X)‖)
    (h2 : ‖MvPolynomial.aeval Z den - MvPolynomial.aeval (cvec X) den‖ ≤
      1 / 10 * ‖MvPolynomial.aeval (cvec X) den‖)
    (h3 : vlen ((fun x => MvPolynomial.aeval Z (num x)) -
      fun x => MvPolynomial.aeval (cvec X) (num x)) ≤
      1 / 10 * vlen fun x => MvPolynomial.aeval (cvec X) (num x))
    (h4 : ‖MvPolynomial.aeval Z (domain_div num den) -
      MvPolynomial.aeval (cvec X) (domain_div num den)‖ ≤
      1 / 10 * ‖MvPolynomial.aeval (cvec X) (domain_div num den)‖)
    (hb : vlen (chartField M d o k η (sketchMat Y) X) ≤ b)
    (hL : |gaussDiv (chartField M d o k η (sketchMat Y)) X| ≤ L) (hQb : 2 * b < Q)
    (hQL : 2 * L < Q) (hF : FormLe M d n Z (1 / 4)) : (Z, Y) ∈ domain_reg M d o k η Q := by
  set a := MvPolynomial.eval X den with ha
  have ha0 : 0 < a := hden X
  have hna : ‖(MvPolynomial.aeval (cvec X) den : ℂ)‖ = a := by
    rw [domain_aeval_cvec, Complex.norm_real, Real.norm_of_nonneg ha0.le]
  rw [hna] at h2
  have hZ : 9 / 10 * a ≤ ‖(MvPolynomial.aeval Z den : ℂ)‖ := by
    have h5 := norm_sub_norm_le (MvPolynomial.aeval (cvec X) den : ℂ) (MvPolynomial.aeval Z den)
    rw [norm_sub_rev, hna] at h5
    linarith
  have hZ0 : (MvPolynomial.aeval Z den : ℂ) ≠ 0 := by
    rw [← norm_pos_iff]; linarith
  have hZp : 0 < ‖(MvPolynomial.aeval Z den : ℂ)‖ := norm_pos_iff.2 hZ0
  refine ⟨?_, ?_, ?_, 1 / 4, by norm_num, hF⟩
  · intro h
    simp only at h
    have h5 := domain_den_real M d o k hη (sketchMat Y) X
    rw [h, zero_sub, norm_neg] at h1
    have h6 := norm_pos_iff.2 h5
    linarith
  · refine lt_of_le_of_lt ?_ hQb
    have e1 : chartFieldC M d o k η Y Z = (MvPolynomial.aeval Z den : ℂ)⁻¹ •
        fun x => (MvPolynomial.aeval Z (num x) : ℂ) := by
      funext x
      rw [hcx Z hZ0, Pi.smul_apply, smul_eq_mul, div_eq_inv_mul]
    have e2 : (fun x => (MvPolynomial.aeval (cvec X) (num x) : ℂ)) =
        cvec (a • chartField M d o k η (sketchMat Y) X) := by
      funext x
      rw [domain_aeval_cvec, cvec, Pi.smul_apply, hreal, smul_eq_mul, mul_div_cancel₀ _ ha0.ne']
    have h5 : vlen (fun x => (MvPolynomial.aeval (cvec X) (num x) : ℂ)) =
        a * vlen (chartField M d o k η (sketchMat Y) X) := by
      rw [e2, domain_vlen_cvec, domain_vlen_smul, Real.norm_of_nonneg ha0.le]
    have h6 := domain_vlen_add ((fun x => (MvPolynomial.aeval Z (num x) : ℂ)) -
      fun x => MvPolynomial.aeval (cvec X) (num x)) fun x => MvPolynomial.aeval (cvec X) (num x)
    rw [sub_add_cancel] at h6
    rw [h5] at h3 h6
    rw [e1, domain_vlen_smul, norm_inv, inv_mul_le_iff₀ hZp]
    have h7 : 0 ≤ b := (domain_vlen_nonneg _).trans hb
    have h8 := mul_le_mul_of_nonneg_left hb ha0.le
    have h9 := mul_le_mul_of_nonneg_right hZ h7
    have h10 : 0 ≤ a * b := by positivity
    linarith
  · refine lt_of_le_of_lt ?_ hQL
    have hev : chartFieldC M d o k η Y =ᶠ[nhds Z] fun W i =>
        MvPolynomial.aeval W (num i) / MvPolynomial.aeval W den := by
      have hc : ContinuousAt (fun W : Sq n → ℂ => (MvPolynomial.aeval W den : ℂ)) Z :=
        (domain_poly_deriv den Z).continuousAt
      filter_upwards [hc.eventually_ne hZ0] with W hW
      exact funext fun x => hcx W hW x
    have h5 : holDiv (chartFieldC M d o k η Y) Z =
        MvPolynomial.aeval Z (domain_div num den) / MvPolynomial.aeval Z den ^ 2 := by
      rw [← domain_quot_div num den Z hZ0, holDiv, hev.fderiv_eq]
      exact Finset.sum_congr rfl fun i _ => by rw [hcx Z hZ0]
    set ℓ := MvPolynomial.eval X (domain_div num den) with hℓ
    have h6 : |ℓ| ≤ a ^ 2 * L := by
      rw [domain_gaussDiv hden hreal, abs_div, abs_of_pos (pow_pos ha0 2),
        div_le_iff₀ (pow_pos ha0 2)] at hL
      linarith
    have hnℓ : ‖(MvPolynomial.aeval (cvec X) (domain_div num den) : ℂ)‖ = |ℓ| := by
      rw [domain_aeval_cvec, Complex.norm_real, Real.norm_eq_abs]
    have h7 := norm_sub_norm_le (MvPolynomial.aeval Z (domain_div num den) : ℂ)
      (MvPolynomial.aeval (cvec X) (domain_div num den))
    rw [hnℓ] at h4 h7
    simp only
    rw [h5, norm_div, norm_pow, div_le_iff₀ (by positivity)]
    have h8 : (9 / 10 * a) ^ 2 ≤ ‖(MvPolynomial.aeval Z den : ℂ)‖ ^ 2 :=
      pow_le_pow_left₀ (by positivity) hZ 2
    have hL0 : 0 ≤ L := (abs_nonneg _).trans hL
    have h9 := mul_le_mul_of_nonneg_left h8 hL0
    have h10 : 0 ≤ a ^ 2 * L := by positivity
    linarith

/-! ### Measurability and the integral over one variable -/

private lemma domain_lintegral_le {β : Type*} [MeasurableSpace β] (ν : Measure β)
    [IsProbabilityMeasure ν] {f : β → ENNReal} {Bad : Set β} {ε δ : ENNReal} (h1 : ∀ y, f y ≤ 1)
    (hb : ν Bad ≤ δ) (h : ∀ y, y ∉ Bad → f y ≤ ε) : ∫⁻ y, f y ∂ν ≤ ε + δ := by
  set T := toMeasurable ν Bad with hT
  have hTm : MeasurableSet T := measurableSet_toMeasurable ν Bad
  have h2 : ∀ y, f y ≤ ε + T.indicator (fun _ => 1) y := by
    intro y
    by_cases hy : y ∈ Bad
    · rw [Set.indicator_of_mem (subset_toMeasurable ν Bad hy)]
      exact (h1 y).trans le_add_self
    · exact (h y hy).trans le_self_add
  refine (lintegral_mono h2).trans ?_
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
    lintegral_indicator_const hTm, one_mul, hT, measure_toMeasurable]
  exact add_le_add le_rfl hb

/-- The set of pairs whose orbits (29.6) [eq:P31] leave an open domain with small probability is
measurable. -/
private lemma domain_ret_measurable {n r : ℕ} {Dom : (Bd n × Fin r → ℝ) → Set (Sq n → ℂ)}
    (hD : IsOpen {q : (Sq n → ℂ) × (Bd n × Fin r → ℝ) | q.1 ∈ Dom q.2}) (R c : ℝ) (δ : ENNReal) :
    MeasurableSet {w : (Sq n → ℝ) × (Bd n × Fin r → ℝ) |
      ((stdGauss (Sq n)).prod (stdGauss (Sq n))) {q |
        ∃ (α : ℝ) (z : ℂ) (v' : Sq n → ℂ), |α| ≤ R ^ 2 ∧ ‖z‖ ≤ R ∧ vlen v' ≤ c ∧
          orbitPt w.1 q.1 q.2 α z v' ∉ Dom w.2} ≤ δ} := by
  have hp := domain_prob (Sq n)
  let K : Set (ℝ × ℂ × (Sq n → ℂ)) :=
    Set.Icc (-R ^ 2) (R ^ 2) ×ˢ (Metric.closedBall (0 : ℂ) R ×ˢ {v | vlen v ≤ c})
  have hK : IsCompact K :=
    isCompact_Icc.prod ((isCompact_closedBall _ _).prod (domain_ball_compact c))
  let φ : (((Sq n → ℝ) × (Bd n × Fin r → ℝ)) × ((Sq n → ℝ) × (Sq n → ℝ))) ×
      (ℝ × ℂ × (Sq n → ℂ)) → (Sq n → ℂ) × (Bd n × Fin r → ℝ) := fun p =>
    (orbitPt p.1.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2.1 p.2.2.2, p.1.1.2)
  have hφ : Continuous φ := by
    have h1 : Continuous fun p : (((Sq n → ℝ) × (Bd n × Fin r → ℝ)) × ((Sq n → ℝ) × (Sq n → ℝ))) ×
        (ℝ × ℂ × (Sq n → ℂ)) =>
        orbitPt p.1.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2.1 p.2.2.2 := by
      unfold orbitPt
      fun_prop
    exact h1.prodMk (by fun_prop)
  have hO := domain_open_forall hK (hD.preimage hφ)
  have hm := measurable_measure_prodMk_left (ν := (stdGauss (Sq n)).prod (stdGauss (Sq n)))
    hO.measurableSet.compl
  refine (measurableSet_le hm (measurable_const (a := δ))).congr ?_
  ext w
  simp only [Set.mem_ofPred_eq]
  have e : (Prod.mk w ⁻¹' {a | ∀ b ∈ K, (a, b) ∈ φ ⁻¹'
      {q : (Sq n → ℂ) × (Bd n × Fin r → ℝ) | q.1 ∈ Dom q.2}}ᶜ) =
      {q | ∃ (α : ℝ) (z : ℂ) (v' : Sq n → ℂ), |α| ≤ R ^ 2 ∧ ‖z‖ ≤ R ∧ vlen v' ≤ c ∧
          orbitPt w.1 q.1 q.2 α z v' ∉ Dom w.2} := by
    ext q
    simp only [K, φ, Set.mem_preimage, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall,
      exists_prop, Prod.exists, Set.mem_prod, Set.mem_Icc, mem_closedBall_zero_iff, abs_le,
      and_assoc]
  rw [e]

/-! ### The working domain and the retained set -/

private lemma domain_polyMap {ι κ : Type*} {m : ℕ} {P : (ι → ℂ) → κ → ℂ}
    (h : ∀ k, domain_isPoly m fun Z => P Z k) : PolyMap m P := by
  choose p hp hpe using h
  exact ⟨p, hp, fun X k => hpe k X⟩

private lemma domain_polyMap_single {ι : Type*} [DecidableEq ι] {m : ℕ} (o : ι)
    {f : (ι → ℂ) → ℂ} (h : domain_isPoly m f) : PolyMap m fun Z => (Pi.single o (f Z) : ι → ℂ) := by
  refine domain_polyMap fun k => ?_
  by_cases hk : k = o
  · subst hk; simpa only [Pi.single_eq_same] using h
  · simpa only [Pi.single_eq_of_ne hk] using domain_poly_const m 0

/-- The rank and the degree of the Neumann sum against the powers allowed for the polynomial
family. -/
private lemma domain_degree {u Cn Cr : ℝ} {r : ℕ} (hu : 8 ≤ u)
    (hK : 8 * (|Cn| + 1) * (|Cr| + 1) * (|Cr| + 2) + 1 ≤ u) (hr : (r : ℝ) ≤ |Cr| * u ^ 3 + 1) :
    ((8 * ⌈Cn * u⌉₊ * r * (r + 1) + 1 : ℕ) : ℝ) ≤ u ^ (8 : ℝ) := by
  have hu0 : 0 < u := by linarith
  have hu1 : 1 ≤ u := by linarith
  have hu3 : 1 ≤ u ^ 3 := one_le_pow₀ hu1
  have hk : (⌈Cn * u⌉₊ : ℝ) ≤ (|Cn| + 1) * u := by
    have h1 : ⌈Cn * u⌉₊ ≤ ⌈|Cn| * u⌉₊ :=
      Nat.ceil_mono (mul_le_mul_of_nonneg_right (le_abs_self _) hu0.le)
    have h2 := Nat.ceil_lt_add_one (show 0 ≤ |Cn| * u by positivity)
    have h3 : (⌈Cn * u⌉₊ : ℝ) ≤ ⌈|Cn| * u⌉₊ := by exact_mod_cast h1
    linarith
  have hr1 : (r : ℝ) ≤ (|Cr| + 1) * u ^ 3 := by linarith
  have hr2 : (r : ℝ) + 1 ≤ (|Cr| + 2) * u ^ 3 := by linarith
  rw [show (8 : ℝ) = ((8 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  push_cast
  calc (8 : ℝ) * ⌈Cn * u⌉₊ * r * (r + 1) + 1 ≤
        8 * ((|Cn| + 1) * u) * ((|Cr| + 1) * u ^ 3) * ((|Cr| + 2) * u ^ 3) + 1 * u ^ 7 := by
        have := one_le_pow₀ hu1 (n := 7)
        gcongr
        linarith
    _ = (8 * (|Cn| + 1) * (|Cr| + 1) * (|Cr| + 2) + 1) * u ^ 7 := by ring
    _ ≤ u * u ^ 7 := by gcongr
    _ = u ^ 8 := by ring

/-- The four polynomial maps to which (29.6) [eq:P31] is applied for one sketch: the determinant of
the ridge, the denominator, the numerators and the polynomial of the divergence. -/
def domain_fam (M d : ℝ) {n r : ℕ} (o : Sq n) (k : ℕ) (η : ℝ) (Y : Bd n × Fin r → ℝ)
    (num : Sq n → MvPolynomial (Sq n) ℝ) (den : MvPolynomial (Sq n) ℝ) :
    Fin 4 → (Sq n → ℂ) → Sq n → ℂ :=
  ![fun Z => Pi.single o (domain_den M d o k η ((sketchMat Y).map fun s => (s : ℂ)) Z),
    fun Z => Pi.single o (MvPolynomial.aeval Z den),
    fun Z x => MvPolynomial.aeval Z (num x),
    fun Z => Pi.single o (MvPolynomial.aeval Z (domain_div num den))]

private lemma domain_fam_poly (M d : ℝ) {n r m : ℕ} (o : Sq n) (k : ℕ) (η : ℝ)
    (Y : Bd n × Fin r → ℝ) {num : Sq n → MvPolynomial (Sq n) ℝ} {den : MvPolynomial (Sq n) ℝ}
    (hm : 4 * k * r * (r + 1) ≤ m) (hnum : ∀ x, (num x).totalDegree ≤ m)
    (hden : den.totalDegree ≤ m) (hdiv : (domain_div num den).totalDegree ≤ m) (i : Fin 4) :
    PolyMap m (domain_fam M d o k η Y num den i) := by
  fin_cases i
  · exact domain_polyMap_single o (domain_poly_mono (domain_den_poly M d o k η _) hm)
  · exact domain_polyMap_single o (domain_poly_real den hden)
  · exact domain_polyMap fun x => domain_poly_real (num x) (hnum x)
  · exact domain_polyMap_single o (domain_poly_real _ hdiv)

private lemma domain_fam_scalar {ι : Type*} [Fintype ι] [DecidableEq ι] (o : ι) (a b : ℂ)
    (h : vlen ((Pi.single o a : ι → ℂ) - Pi.single o b) ≤
      1 / 10 * vlen (Pi.single o b : ι → ℂ)) : ‖a - b‖ ≤ 1 / 10 * ‖b‖ := by
  rwa [← Pi.single_sub, domain_vlen_single, domain_vlen_single] at h

/-- The orbits (29.6) [eq:P31] of a pair at which the polynomial family and the form are controlled
leave the domain with small probability. -/
private lemma domain_ret_mem {M d u : ℝ} {n r : ℕ} {o : Sq n} {k : ℕ} {η : ℝ} (hη : 0 < η)
    (hu : 1 ≤ u) (Y : Bd n × Fin r → ℝ) {num : Sq n → MvPolynomial (Sq n) ℝ}
    {den : MvPolynomial (Sq n) ℝ} (hden : ∀ X, 0 < MvPolynomial.eval X den)
    (hreal : ∀ X x, chartField M d o k η (sketchMat Y) X x =
      MvPolynomial.eval X (num x) / MvPolynomial.eval X den)
    (hcx : ∀ Z : Sq n → ℂ, MvPolynomial.aeval Z den ≠ 0 → ∀ x, chartFieldC M d o k η Y Z x =
      MvPolynomial.aeval Z (num x) / MvPolynomial.aeval Z den)
    {X : Sq n → ℝ} {b L Q ρ R R₁ R₂ : ℝ}
    (hb : vlen (chartField M d o k η (sketchMat Y) X) ≤ b)
    (hL : |gaussDiv (chartField M d o k η (sketchMat Y)) X| ≤ L) (hQb : 2 * b < Q)
    (hQL : 2 * L < Q) (hR : 0 < R) (hρ : ρ ≤ R) (hR1 : 2 * R ≤ R₁) (hR2 : 2 * R ≤ R₂)
    (hE1 : ((stdGauss (Sq n)).prod (stdGauss (Sq n))) {q | ∃ (α : ℝ) (z : ℂ) (v' : Sq n → ℂ),
        |α| ≤ R₁ ^ 2 ∧ ‖z‖ ≤ R₁ ∧ vlen v' ≤ 10 * R₁ ∧
        ¬ FormLe M d n (orbitPt X q.1 q.2 α z v') (1 / 4)} ≤
      ENNReal.ofReal (Real.exp (-(4 * u ^ 2))))
    (hE2 : ((stdGauss (Sq n)).prod (stdGauss (Sq n))) {q |
        ∃ (i : Fin 4) (α : ℝ) (z : ℂ) (v' : Sq n → ℂ),
        |α| ≤ R₂ ^ 2 ∧ ‖z‖ ≤ R₂ ∧ vlen v' ≤ 10 * R₂ ∧
        1 / 10 * vlen (domain_fam M d o k η Y num den i (cvec X)) <
          vlen (domain_fam M d o k η Y num den i (orbitPt X q.1 q.2 α z v') -
            domain_fam M d o k η Y num den i (cvec X))} ≤
      ENNReal.ofReal (Real.exp (-(3 * (2 * u) ^ 2)))) :
    ((stdGauss (Sq n)).prod (stdGauss (Sq n))) {q |
        ∃ (α : ℝ) (z : ℂ) (v' : Sq n → ℂ), |α| ≤ R ^ 2 ∧ ‖z‖ ≤ R ∧ vlen v' ≤ 10 * R ∧
          orbitPt X q.1 q.2 α z v' ∉ domain_dom M d o k η Q ρ Y} ≤
      ENNReal.ofReal (Real.exp (-(3 * u ^ 2))) := by
  refine le_trans (measure_mono fun q hq => ?_) ((measure_union_le _ _).trans
    ((add_le_add hE1 hE2).trans ?_))
  · obtain ⟨α, z, v', hα, hz, hv, hq⟩ := hq
    by_contra hcon
    simp only [Set.mem_union, not_or, Set.mem_ofPred_eq, not_exists, not_and, not_not,
      not_lt] at hcon
    obtain ⟨hcon1, hcon2⟩ := hcon
    refine hq fun v hvQ => ?_
    have hpt : orbitPt X q.1 q.2 α z v' + v = orbitPt X q.1 q.2 α z (v' + v) := by
      funext x
      simp only [orbitPt, Pi.add_apply]
      ring
    rw [hpt]
    have hvv : vlen (v' + v) ≤ 11 * R := by
      have := domain_vlen_add v' v
      have := hvQ.trans hρ
      linarith
    have hcl := fun i => hcon2 i α z (v' + v)
      (hα.trans (pow_le_pow_left₀ hR.le (by linarith) 2)) (hz.trans (by linarith)) (by linarith)
    exact domain_reg_of_close hη Y hden hreal hcx (domain_fam_scalar o _ _ (hcl 0))
      (domain_fam_scalar o _ _ (hcl 1)) (hcl 2) (domain_fam_scalar o _ _ (hcl 3)) hb hL hQb hQL
      (hcon1 α z (v' + v) (hα.trans (pow_le_pow_left₀ hR.le (by linarith) 2))
        (hz.trans (by linarith)) (by linarith))
  · rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : Real.exp (-(3 * (2 * u) ^ 2)) ≤ Real.exp (-(4 * u ^ 2)) :=
      Real.exp_le_exp.2 (by nlinarith)
    have h2 : Real.exp (-(3 * u ^ 2)) = Real.exp (u ^ 2) * Real.exp (-(4 * u ^ 2)) := by
      rw [← Real.exp_add]; ring_nf
    have h3 := Real.add_one_le_exp (u ^ 2)
    have h4 : 2 * Real.exp (-(4 * u ^ 2)) ≤ Real.exp (u ^ 2) * Real.exp (-(4 * u ^ 2)) :=
      mul_le_mul_of_nonneg_right (by nlinarith) (Real.exp_pos _).le
    linarith

private lemma domain_radius {u c C : ℝ} (hu : 8 ≤ u) (hc : c + 2 ≤ C) :
    2 * u ^ (-C) ≤ u ^ (-c) ∧ (2 ^ c ≤ u → 2 * u ^ (-C) ≤ (2 * u) ^ (-c)) := by
  have hu0 : 0 < u := by linarith
  have hu1 : 1 ≤ u := by linarith
  have h2 : u⁻¹ ≤ 1 / 2 := by
    rw [inv_eq_one_div]; exact one_div_le_one_div_of_le two_pos (by linarith)
  have hp := Real.rpow_pos_of_pos hu0 (-c)
  have h1 : u ^ (-C) ≤ u ^ (-c) * u⁻¹ * u⁻¹ := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hu0, ← Real.rpow_add hu0]
    exact Real.rpow_le_rpow_of_exponent_le hu1 (by linarith)
  constructor
  · have h4 : u ^ (-c) * u⁻¹ * u⁻¹ ≤ u ^ (-c) * 1 * (1 / 2) := by
      gcongr; linarith
    linarith
  · intro huc
    have h3 : u⁻¹ ≤ 2 ^ (-c) := by
      rw [Real.rpow_neg two_pos.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos two_pos _) huc
    rw [Real.mul_rpow two_pos.le hu0.le]
    have h4 : u ^ (-c) * u⁻¹ * u⁻¹ ≤ u ^ (-c) * 2 ^ (-c) * (1 / 2) := by gcongr
    linarith

private lemma domain_power {u e p : ℝ} (hu : 8 ≤ u) (h : e + 1 ≤ p) : 2 * u ^ e < u ^ p := by
  have hu0 : 0 < u := by linarith
  have h1 : u ^ e * u ≤ u ^ p := by
    nth_rewrite 2 [← Real.rpow_one u]
    rw [← Real.rpow_add hu0]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) h
  have h2 := Real.rpow_pos_of_pos hu0 e
  nlinarith

/-- The sketches of large norm, row by row in powers of `exp u`. -/
private lemma domain_bad_size {u a Cr t n r : ℝ} (ha : 10100 < a) (hu : 8 ≤ u) (hn0 : 1 ≤ n)
    (hr0 : 0 ≤ r) (hn2 : n ^ 2 ≤ 1600 * Real.exp (13 * u)) (hr : r ≤ |Cr| * u ^ 3 + 1)
    (het : Real.exp (-u) * (1600 * (6 * |Cr| + 1)) ≤ t) :
    4 * n * r / (2 * Real.exp (2 * a * u)) ^ 2 ≤ t := by
  have hu0 : 0 < u := by linarith
  refine le_trans ?_ het
  have hs2 : (2 * Real.exp (2 * a * u)) ^ 2 = 4 * Real.exp (4 * a * u) := by
    rw [mul_pow, ← Real.exp_natCast_mul]; push_cast; ring_nf
  have hn1 : n ≤ 1600 * Real.exp (13 * u) := (le_self_pow₀ hn0 two_ne_zero).trans hn2
  have hr' : r ≤ (6 * |Cr| + 1) * Real.exp u := by
    have h5 : u ^ 3 ≤ 6 * Real.exp u := by
      have := Real.pow_div_factorial_le_exp u hu0.le 3
      norm_num [Nat.factorial] at this
      linarith
    have h6 := mul_le_mul_of_nonneg_left h5 (abs_nonneg Cr)
    have h7 : 1 ≤ Real.exp u := Real.one_le_exp hu0.le
    linarith
  rw [hs2, div_le_iff₀ (by positivity)]
  have h8 : Real.exp (13 * u) * Real.exp u ≤ Real.exp (-u) * Real.exp (4 * a * u) := by
    rw [← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have : 0 ≤ (4 * a - 15) * u := mul_nonneg (by linarith) hu0.le
    linarith
  calc 4 * n * r ≤ 4 * (1600 * Real.exp (13 * u)) * ((6 * |Cr| + 1) * Real.exp u) := by gcongr
    _ = 6400 * (6 * |Cr| + 1) * (Real.exp (13 * u) * Real.exp u) := by ring
    _ ≤ 6400 * (6 * |Cr| + 1) * (Real.exp (-u) * Real.exp (4 * a * u)) := by gcongr
    _ = _ := by ring

/-- A pair whose orbits stay in a set with positive probability starts in the set. -/
private lemma domain_ret_center {n : ℕ} {S : Set (Sq n → ℂ)} {X : Sq n → ℝ} {R u : ℝ} (hR : 0 ≤ R)
    (hu : 1 ≤ u) (h : ((stdGauss (Sq n)).prod (stdGauss (Sq n))) {q |
        ∃ (α : ℝ) (z : ℂ) (v' : Sq n → ℂ), |α| ≤ R ^ 2 ∧ ‖z‖ ≤ R ∧ vlen v' ≤ 10 * R ∧
          orbitPt X q.1 q.2 α z v' ∉ S} ≤ ENNReal.ofReal (Real.exp (-(3 * u ^ 2)))) :
    cvec X ∈ S := by
  have hprob := domain_prob (Sq n)
  by_contra hcon
  have huniv : {q : (Sq n → ℝ) × (Sq n → ℝ) |
      ∃ (α : ℝ) (z : ℂ) (v' : Sq n → ℂ), |α| ≤ R ^ 2 ∧ ‖z‖ ≤ R ∧ vlen v' ≤ 10 * R ∧
        orbitPt X q.1 q.2 α z v' ∉ S} = Set.univ := by
    refine Set.eq_univ_of_forall fun q => ⟨0, 0, 0, by simp [sq_nonneg], by simpa using hR,
      by rw [domain_vlen_zero]; positivity, ?_⟩
    have e : orbitPt X q.1 q.2 0 0 0 = cvec X := by
      funext x
      simp [orbitPt, cvec]
    rwa [e]
  rw [huniv, measure_univ, ENNReal.one_le_ofReal] at h
  have h2 : Real.exp (-(3 * u ^ 2)) < 1 := by
    rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 (by nlinarith)
  linarith

/-- The four exceptional events for one sketch. -/
private lemma domain_four {u D : ℝ} (hu : 1 ≤ u) (hD : 0 < D)
    (h : Real.exp (-u) ≤ u ^ (-(D + 1))) :
    ENNReal.ofReal (Real.exp (-u ^ 2)) + ENNReal.ofReal (Real.exp (-(4 * u ^ 2))) +
      ENNReal.ofReal ((2 * u) ^ (-(D + 1))) + ENNReal.ofReal (u ^ (-(D + 1))) ≤
      ENNReal.ofReal (4 * u ^ (-(D + 1))) := by
  have hu0 : 0 < u := by linarith
  have hu2 : u ≤ u ^ 2 := le_self_pow₀ hu two_ne_zero
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : Real.exp (-u ^ 2) ≤ u ^ (-(D + 1)) := (Real.exp_le_exp.2 (by linarith)).trans h
  have h2 : Real.exp (-(4 * u ^ 2)) ≤ u ^ (-(D + 1)) :=
    (Real.exp_le_exp.2 (by nlinarith)).trans h
  have h3 : (2 * u) ^ (-(D + 1)) ≤ u ^ (-(D + 1)) :=
    Real.rpow_le_rpow_of_nonpos hu0 (by linarith) (by linarith)
  linarith

/-- The working domain `Dom` and the retained set `Ret`, §29.3 [sub:map-3]. The domain is open in
the pair (complex field, sketch); on its tube of radius `u^(-p)` the field and `g` are holomorphic
and bounded with the divergence, and the form is at most `1/2`; the orbits (29.6) [eq:P31] of a
retained pair stay in the domain outside probability `exp (-3 u²)`. -/
theorem domain_exists (a₀ : ℝ) (ha : 1 < a₀) : ∃ Cn₀ B₁ : ℝ, ∀ Cn B Cr D : ℝ, Cn₀ ≤ Cn → B₁ ≤ B →
    0 < D → ∃ p C₁ u₀ : ℝ, 0 < p ∧ 0 < C₁ ∧
    ∀ (u M d : ℝ) (N n r : ℕ), ChartPar B Cr u₀ u M d N n r → ∀ o : Sq n, IsCenter o →
    ∃ (Dom : (Bd n × Fin r → ℝ) → Set (Sq n → ℂ)) (Ret : Set ((Sq n → ℝ) × (Bd n × Fin r → ℝ))),
      IsOpen {q : (Sq n → ℂ) × (Bd n × Fin r → ℝ) | q.1 ∈ Dom q.2} ∧ MeasurableSet Ret ∧
      (∀ w ∈ Ret, cvec w.1 ∈ Dom w.2) ∧
      ((stdGauss (Sq n)).prod (stdGauss (Bd n × Fin r))) Retᶜ ≤ ENNReal.ofReal (u ^ (-D)) ∧
      (∀ Y, TubeField (u ^ p) (Dom Y) (chartFieldC M d o ⌈Cn * u⌉₊ (ridgeEta a₀ u) Y)
        (chartObs M d o)) ∧
      (∀ Y, ∀ Z ∈ tube (Dom Y) (u ^ p)⁻¹, FormLe M d n Z (1 / 2)) ∧
      ∀ w ∈ Ret, ((stdGauss (Sq n)).prod (stdGauss (Sq n))) {q |
          ∃ (α : ℝ) (z : ℂ) (v' : Sq n → ℂ), |α| ≤ (u ^ (-C₁)) ^ 2 ∧ ‖z‖ ≤ u ^ (-C₁) ∧
            vlen v' ≤ 10 * u ^ (-C₁) ∧ orbitPt w.1 q.1 q.2 α z v' ∉ Dom w.2} ≤
        ENNReal.ofReal (Real.exp (-(3 * u ^ 2))) := by
  have ha' : 10100 < accA a₀ := by unfold accA; linarith
  obtain ⟨Cn₀, B₂, hfield⟩ := chartField_le a₀ ha
  obtain ⟨B₃, hform⟩ := form_prob
  obtain ⟨B₄, c₂, hc₂, horb⟩ := form_orbit
  obtain ⟨Ci, hCi, hinv⟩ := form_inverse
  refine ⟨Cn₀, max (max B₂ B₃) (max B₄ 1), fun Cn B Cr D hCn hB hD => ?_⟩
  have hB2 : B₂ ≤ B := ((le_max_left _ _).trans (le_max_left _ _)).trans hB
  have hB3 : B₃ ≤ B := ((le_max_right _ _).trans (le_max_left _ _)).trans hB
  have hB4 : B₄ ≤ B := ((le_max_left _ _).trans (le_max_right _ _)).trans hB
  have hB1 : 1 ≤ B := ((le_max_right _ _).trans (le_max_right _ _)).trans hB
  have hD1 : 0 < D + 1 := by linarith
  obtain ⟨Cb, u₁, hfield⟩ := hfield Cn B Cr hCn hB2
  obtain ⟨u₂, hform⟩ := hform B hB3 Cr
  obtain ⟨u₃, horb⟩ := horb B Cr hB4
  obtain ⟨c₁, u₄, hc₁, hreg⟩ := poly_regular 8 (D + 1) hD1
  obtain ⟨CL, u₅, hCL, hdiv⟩ := poly_divergence 8 (D + 1) hD1
  obtain ⟨u₆, hu₆⟩ := Filter.eventually_atTop.1
    ((isLittleO_rpow_exp_atTop (D + 1)).def (show (0 : ℝ) < 1 / (1600 * (6 * |Cr| + 1)) by
      positivity))
  set C₁ := max c₁ c₂ + 2 with hC₁
  have hC1c1 : c₁ + 2 ≤ C₁ := by rw [hC₁]; gcongr; exact le_max_left _ _
  have hC1c2 : c₂ + 2 ≤ C₁ := by rw [hC₁]; gcongr; exact le_max_right _ _
  set p := C₁ + |Cb| + CL + 2 with hp
  have hp0 : 0 < p := by positivity
  refine ⟨p, C₁, max (max (max u₁ u₂) (max u₃ u₄)) (max (max u₅ u₆) (max (max 8 (2 ^ c₁))
    (max (8 * Ci) (8 * (|Cn| + 1) * (|Cr| + 1) * (|Cr| + 2) + 1)))), hp0, by linarith,
    fun u M d N n r hP o ho => ?_⟩
  have hL := hP.large
  simp only [max_le_iff] at hL
  obtain ⟨⟨⟨hu1, hu2⟩, hu3, hu4⟩, ⟨hu5, hu6⟩, ⟨hu8, huc⟩, huCi, huK⟩ := hL
  have hu0 : 0 < u := by linarith
  have hu1' : 1 ≤ u := by linarith
  have hM : 0 < M := lt_of_lt_of_le one_pos hP.one_le
  obtain ⟨-, -, hn0, -, -, hlog, hn2, hr, -, -⟩ := domain_sizes hP hB1 hu8
  have hη : 0 < ridgeEta a₀ u := Real.exp_pos _
  set k := ⌈Cn * u⌉₊ with hk
  set η := ridgeEta a₀ u with hηd
  set Q := u ^ p with hQ
  have hQ0 : 0 < Q := Real.rpow_pos_of_pos hu0 _
  have hprob := domain_prob (Sq n)
  have hprob' := domain_prob (Bd n × Fin r)
  set R := u ^ (-C₁) with hR
  have hR0 : 0 < R := Real.rpow_pos_of_pos hu0 _
  let Dom : (Bd n × Fin r → ℝ) → Set (Sq n → ℂ) := domain_dom M d o k η Q Q⁻¹
  have hopen : IsOpen {q : (Sq n → ℂ) × (Bd n × Fin r → ℝ) | q.1 ∈ Dom q.2} :=
    domain_dom_open hn0 hM o k η Q Q⁻¹
  let Ret : Set ((Sq n → ℝ) × (Bd n × Fin r → ℝ)) := {w |
    ((stdGauss (Sq n)).prod (stdGauss (Sq n))) {q |
      ∃ (α : ℝ) (z : ℂ) (v' : Sq n → ℂ), |α| ≤ R ^ 2 ∧ ‖z‖ ≤ R ∧ vlen v' ≤ 10 * R ∧
        orbitPt w.1 q.1 q.2 α z v' ∉ Dom w.2} ≤ ENNReal.ofReal (Real.exp (-(3 * u ^ 2)))}
  have hRet : MeasurableSet Ret := domain_ret_measurable hopen R (10 * R) _
  have hu2sq : u ≤ u ^ 2 := le_self_pow₀ hu1' two_ne_zero
  -- the size of `g` and of the four radii
  have hgQ : Ci * (1 + Real.log n) ≤ Q := by
    have h1 : Ci * (1 + Real.log n) ≤ Ci * (8 * u) := mul_le_mul_of_nonneg_left hlog hCi.le
    have h2 : Ci * (8 * u) ≤ u ^ (2 : ℝ) := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      have := mul_le_mul_of_nonneg_right huCi hu0.le
      linarith
    refine h1.trans (h2.trans (Real.rpow_le_rpow_of_exponent_le hu1' ?_))
    have := abs_nonneg Cb
    linarith [hc₁, hC1c1]
  have hQR : Q⁻¹ ≤ R := by
    rw [hQ, hR, ← Real.rpow_neg hu0.le]
    refine Real.rpow_le_rpow_of_exponent_le hu1' ?_
    have := abs_nonneg Cb
    linarith
  have hRc₂ : 2 * R ≤ u ^ (-c₂) := (domain_radius hu8 hC1c2).1
  have hRc₁ : 2 * R ≤ (2 * u) ^ (-c₁) := (domain_radius hu8 hC1c1).2 huc
  refine ⟨Dom, Ret, hopen, hRet, fun w hw => domain_ret_center hR0.le hu1' hw, ?_,
    fun Y => ?_, fun Y Z hZ => ?_, fun w hw => hw⟩
  rotate_left
  · exact domain_tubeField (fun n M d X hn hM hX => ⟨(hinv n M d X hn hM hX).1,
      (hinv n M d X hn hM hX).2.2.1⟩) hn0 hM o k η hgQ Y
  · obtain ⟨-, -, -, s, hs, h⟩ := domain_tube_reg hZ
    exact domain_formLe_mono h (by linarith)
  -- the discard
  set s := 2 * Real.exp (2 * accA a₀ * u) with hs
  have hs0 : 0 < s := by positivity
  set t := u ^ (-(D + 1)) with ht
  have ht0 : 0 < t := Real.rpow_pos_of_pos hu0 _
  have huD : u ^ (D + 1) * (1600 * (6 * |Cr| + 1)) ≤ Real.exp u := by
    have h1 := hu₆ u hu6
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hu0.le _), Real.norm_of_nonneg (Real.exp_pos _).le,
      div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)] at h1
    exact h1
  have het : Real.exp (-u) * (1600 * (6 * |Cr| + 1)) ≤ t := by
    rw [ht, Real.rpow_neg hu0.le, Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _), ← div_eq_mul_inv,
      le_div_iff₀ (Real.rpow_pos_of_pos hu0 _)]
    linarith
  have het1 : Real.exp (-u) ≤ t := by
    refine le_trans (le_mul_of_one_le_right (Real.exp_pos _).le ?_) het
    have := abs_nonneg Cr
    linarith
  have hBad : stdGauss (Bd n × Fin r) {Y | ¬ OpLe (sketchMat Y) s} ≤ ENNReal.ofReal t := by
    exact (gauss_opLe hs0).trans (ENNReal.ofReal_le_ofReal (domain_bad_size ha' hu8
      (by exact_mod_cast hn0) (Nat.cast_nonneg r) hn2 hr het))
  have hgood : ∀ Y : Bd n × Fin r → ℝ, Y ∉ {Y | ¬ OpLe (sketchMat Y) s} →
      stdGauss (Sq n) ((fun X => (X, Y)) ⁻¹' Retᶜ) ≤ ENNReal.ofReal (4 * t) := by
    intro Y hY
    replace hY : OpLe (sketchMat Y) s := not_not.1 hY
    obtain ⟨G, -, hGp, hG⟩ := hfield u M d N n r { hP with large := hu1 } o ho
    have hF := hform u M d N n r { hP with large := hu2 }
    obtain ⟨num, den, ldiv, hnd, hdd, hld, hden, hreal, hgd, hcx⟩ :=
      chartField_rational M d o k hη (sketchMat Y)
    set m := 8 * k * r * (r + 1) + 1 with hm
    have hm4 : 4 * k * r * (r + 1) ≤ m := by rw [hm]; nlinarith [Nat.zero_le (k * r * (r + 1))]
    have hmu : (m : ℝ) ≤ u ^ (8 : ℝ) := domain_degree hu8 huK hr
    have hdivp : domain_div num den = ldiv := by
      refine MvPolynomial.funext fun X => ?_
      have h1 := (domain_gaussDiv hden hreal X).symm.trans (hgd X)
      exact (div_left_inj₀ (pow_ne_zero 2 (hden X).ne')).1 h1
    have hPm := domain_fam_poly M d o k η Y hm4 (fun x => (hnd x).trans hm4) (hdd.trans hm4)
      (hdivp ▸ hld)
    have h2u : u ^ (8 : ℝ) ≤ (2 * u) ^ (8 : ℝ) :=
      Real.rpow_le_rpow hu0.le (by linarith) (by norm_num)
    have h4card : (Fintype.card (Fin 4) : ℝ) ≤ (2 * u) ^ (8 : ℝ) := by
      refine le_trans ?_ h2u
      rw [show (8 : ℝ) = ((8 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Fintype.card_fin]
      have := le_self_pow₀ hu1' (show 8 ≠ 0 by norm_num)
      push_cast
      linarith
    obtain ⟨S₁, -, hS₁p, hS₁⟩ := hreg (2 * u) (by linarith) (Sq n) (Fin 4) (fun _ => Sq n) m h4card
      (hmu.trans h2u) (domain_fam M d o k η Y num den) hPm
    obtain ⟨S₂, -, hS₂p, hS₂⟩ := hdiv u hu5 (Sq n) m hmu num den (fun i => (hnd i).trans hm4)
      (hdd.trans hm4) fun X => (hden X).ne'
    have hsub : (fun X : Sq n → ℝ => (X, Y)) ⁻¹' Retᶜ ⊆
        ((Gᶜ ∪ {X | ¬ FormLe M d n (cvec X) (1 / 8)}) ∪ S₁ᶜ) ∪ S₂ᶜ := by
      intro X hX
      by_contra hcon
      simp only [Set.mem_union, not_or, Set.mem_compl_iff, not_not, Set.mem_ofPred_eq] at hcon
      obtain ⟨⟨⟨hXG, hXF⟩, hX1⟩, hX2⟩ := hcon
      refine hX ?_
      have hb := hG X hXG (domain_formLe_mono hXF (by norm_num)) (sketchMat Y) hY
      have hbeq : (fun X i => MvPolynomial.eval X (num i) / MvPolynomial.eval X den) =
          chartField M d o k η (sketchMat Y) := by
        funext X x
        exact (hreal X x).symm
      have hLb := hS₂ X hX2
      rw [hbeq] at hLb
      have hLb' : |gaussDiv (chartField M d o k η (sketchMat Y)) X| ≤ u ^ CL * u ^ Cb :=
        hLb.trans (mul_le_mul_of_nonneg_left hb (Real.rpow_nonneg hu0.le _))
      have hQb : 2 * u ^ Cb < Q := domain_power hu8 (by linarith [le_abs_self Cb])
      have hQL : 2 * (u ^ CL * u ^ Cb) < Q := by
        rw [← Real.rpow_add hu0]
        exact domain_power hu8 (by linarith [le_abs_self Cb])
      exact domain_ret_mem hη hu1' Y hden hreal hcx hb hLb' hQb hQL hR0 hQR hRc₂ hRc₁
        (horb u M d N n r { hP with large := hu3 } X hXF) (hS₁ X hX1)
    refine (measure_mono hsub).trans ?_
    refine (measure_union_le _ _).trans ((add_le_add ((measure_union_le _ _).trans (add_le_add
      ((measure_union_le _ _).trans (add_le_add hGp hF)) hS₁p)) hS₂p).trans ?_)
    exact domain_four hu1' hD het1
  rw [Measure.prod_apply_symm hRet.compl]
  refine (domain_lintegral_le _ (fun Y => prob_le_one) hBad hgood).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : t * u = u ^ (-D) := by
    rw [ht]
    nth_rewrite 2 [← Real.rpow_one u]
    rw [← Real.rpow_add hu0]
    ring_nf
  rw [← h1]
  nlinarith

/-! ### The additional test -/

private lemma domain_formLe_closed (M d t : ℝ) (n : ℕ) :
    IsClosed {X : Sq n → ℝ | FormLe M d n (cvec X) t} := by
  simp only [FormLe, Set.ofPred_forall]
  refine isClosed_iInter fun f => isClosed_iInter fun f' => isClosed_le ?_ continuous_const
  unfold cvec
  fun_prop

private lemma domain_opLe_closed {ι κ : Type*} [Fintype ι] [Fintype κ] :
    IsClosed {p : Matrix ι κ ℝ × ℝ | OpLe p.1 p.2} := by
  simp only [OpLe, Set.ofPred_forall]
  refine isClosed_iInter fun v => isClosed_le (domain_vlen_continuous.comp ?_) ?_
  · exact Continuous.matrix_mulVec continuous_fst continuous_const
  · exact continuous_snd.mul continuous_const

private lemma domain_cols_continuousAt {M d : ℝ} {n : ℕ} (o : Sq n) {X : Sq n → ℝ}
    (h : (chartPencil M d n X).det ≠ 0) :
    ContinuousAt (fun X : Sq n → ℝ => centerCols o (chartPencil M d n X)⁻¹) X := by
  have hP : Continuous fun X : Sq n → ℝ => chartPencil M d n X := by
    unfold chartPencil
    refine continuous_const.sub (Continuous.matrix_diagonal ?_)
    fun_prop
  have hI : ContinuousAt (fun X : Sq n → ℝ => (chartPencil M d n X)⁻¹) X := by
    refine ContinuousAt.comp (g := fun A : Matrix (Sq n) (Sq n) ℝ => A⁻¹)
      (continuousAt_matrix_inv _ ?_) hP.continuousAt
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ h
  refine continuousAt_pi.2 fun x => continuousAt_pi.2 fun e => ?_
  by_cases hx : InCenter o x
  · simp only [centerCols, Matrix.of_apply, ite_eq_left hx, Matrix.mul_apply]
    exact tendsto_finsetSum _ fun z _ =>
      (continuousAt_pi.1 (continuousAt_pi.1 hI x) z).mul continuousAt_const
  · simpa only [centerCols, Matrix.of_apply, ite_eq_right hx] using continuousAt_const

/-- The pairs with the form bound `1/8` that pass the sketch test (29.3) [eq:P28] form a closed
set. -/
private lemma domain_test_closed {M d s τ : ℝ} {n r : ℕ} (hr : 0 < r) (hn : 0 < n) (o : Sq n)
    (hdet : ∀ X : Sq n → ℝ, FormLe M d n (cvec X) (1 / 8) → (chartPencil M d n X).det ≠ 0) :
    IsClosed {w : (Sq n → ℝ) × (Bd n × Fin r → ℝ) | FormLe M d n (cvec w.1) (1 / 8) ∧
      SketchOK s τ (centerCols o (chartPencil M d n w.1)⁻¹) (sketchMat w.2)} := by
  have : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  have : Nonempty (Bd n) := ⟨(0, ⟨0, hn⟩)⟩
  let K : Set ((Fin r → Bd n → ℝ) × ℝ × ℝ) :=
    (Set.univ.pi fun _ => Set.univ.pi fun _ => Set.Icc (-s) s) ×ˢ (Set.Icc 0 s ×ˢ Set.Icc 0 s)
  have hK : IsCompact K :=
    (isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc).prod
      (isCompact_Icc.prod isCompact_Icc)
  let C : Set (((Sq n → ℝ) × (Bd n × Fin r → ℝ)) × ((Fin r → Bd n → ℝ) × ℝ × ℝ)) :=
    {p | FormLe M d n (cvec p.1.1) (1 / 8)} ∩ ({p | OpLe (sketchMat p.1.2) p.2.2.1} ∩
      ({p | OpLe (Matrix.of p.2.1) p.2.2.2} ∩ {p | p.2.2.1 + p.2.2.2 ≤ s}))
  have hY : Continuous fun p : ((Sq n → ℝ) × (Bd n × Fin r → ℝ)) ×
      ((Fin r → Bd n → ℝ) × ℝ × ℝ) => (sketchMat p.1.2 : Matrix (Bd n) (Fin r) ℝ) := by
    refine continuous_pi fun e => continuous_pi fun j => ?_
    simp only [sketchMat, Matrix.of_apply]
    fun_prop
  have hT : Continuous fun p : ((Sq n → ℝ) × (Bd n × Fin r → ℝ)) ×
      ((Fin r → Bd n → ℝ) × ℝ × ℝ) => (Matrix.of p.2.1 : Matrix (Fin r) (Bd n) ℝ) := by
    refine continuous_pi fun e => continuous_pi fun j => ?_
    simp only [Matrix.of_apply]
    fun_prop
  have hC : IsClosed C := by
    refine ((domain_formLe_closed M d (1 / 8) n).preimage (by fun_prop)).inter
      ((domain_opLe_closed.preimage (hY.prodMk (by fun_prop))).inter
        ((domain_opLe_closed.preimage (hT.prodMk (by fun_prop))).inter
          (isClosed_le (by fun_prop) continuous_const)))
  let f : ((Sq n → ℝ) × (Bd n × Fin r → ℝ)) × ((Fin r → Bd n → ℝ) × ℝ × ℝ) →
      Matrix (Sq n) (Bd n) ℝ := fun p =>
    centerCols o (chartPencil M d n p.1.1)⁻¹ -
      centerCols o (chartPencil M d n p.1.1)⁻¹ * sketchMat p.1.2 * Matrix.of p.2.1
  have hf : ContinuousOn f C := by
    intro p hp
    refine ContinuousAt.continuousWithinAt ?_
    have h1 : ContinuousAt (fun p : ((Sq n → ℝ) × (Bd n × Fin r → ℝ)) ×
        ((Fin r → Bd n → ℝ) × ℝ × ℝ) => centerCols o (chartPencil M d n p.1.1)⁻¹) p :=
      ContinuousAt.comp (f := fun p : ((Sq n → ℝ) × (Bd n × Fin r → ℝ)) ×
        ((Fin r → Bd n → ℝ) × ℝ × ℝ) => p.1.1)
        (g := fun X : Sq n → ℝ => centerCols o (chartPencil M d n X)⁻¹)
        (domain_cols_continuousAt o (hdet _ hp.1)) (by fun_prop)
    have hmul : ∀ {ι κ ρ : Type} [Fintype κ] {A : ((Sq n → ℝ) × (Bd n × Fin r → ℝ)) ×
        ((Fin r → Bd n → ℝ) × ℝ × ℝ) → Matrix ι κ ℝ} {B : ((Sq n → ℝ) × (Bd n × Fin r → ℝ)) ×
        ((Fin r → Bd n → ℝ) × ℝ × ℝ) → Matrix κ ρ ℝ}, ContinuousAt A p → ContinuousAt B p →
        ContinuousAt (fun q => A q * B q) p := by
      intro ι κ ρ _ A B hA hB
      refine continuousAt_pi.2 fun i => continuousAt_pi.2 fun j => ?_
      simp only [Matrix.mul_apply]
      exact tendsto_finsetSum _ fun z _ => (continuousAt_pi.1 (continuousAt_pi.1 hA i) z).mul
        (continuousAt_pi.1 (continuousAt_pi.1 hB z) j)
    exact h1.sub (hmul (hmul h1 hY.continuousAt) hT.continuousAt)
  have hτ : IsClosed {A : Matrix (Sq n) (Bd n) ℝ | OpLe A τ} :=
    domain_opLe_closed.preimage (continuous_id.prodMk continuous_const)
  have hP := hf.preimage_isClosed_of_isClosed hC hτ
  have hO := domain_open_forall hK hP.isOpen_compl
  convert hO.isClosed_compl using 1
  ext w
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_not, exists_prop]
  refine Iff.symm ⟨?_, ?_⟩
  · rintro ⟨⟨T, s₁, s₂⟩, -, ⟨h1, h2, h3, h4⟩, h5⟩
    exact ⟨h1, Matrix.of T, s₁, s₂, h2, h3, h4, h5⟩
  · rintro ⟨h1, T, s₁, s₂, h2, h3, h4, h5⟩
    have g1 := domain_opLe_nonneg h2
    have g2 := domain_opLe_nonneg h3
    refine ⟨(fun i e => T i e, s₁, s₂), ⟨fun i _ e _ => ?_, ⟨g1, by linarith⟩, g2, by linarith⟩,
      ⟨h1, h2, h3, h4⟩, h5⟩
    have := domain_opLe_entry h3 i e
    rw [Real.norm_eq_abs] at this
    exact abs_le.1 (this.trans (by linarith))

/-- The additional test of Proposition 23 [pr:chart] as a measurable set: the form bound (29.1)
[eq:P26] and the sketch test (29.3) [eq:P28] hold on it, and it fails with probability
`O(exp (-a u))` for the joint law. -/
theorem test_exists (a₀ : ℝ) (ha : 1 < a₀) : ∃ Cr₀ B₁ : ℝ, 0 < Cr₀ ∧ ∀ Cr B : ℝ, Cr₀ ≤ Cr →
    B₁ ≤ B → ∃ Cp u₀ : ℝ, ∀ (u M d : ℝ) (N n r : ℕ), ChartPar B Cr u₀ u M d N n r →
    ∀ o : Sq n, IsCenter o → ∃ Sk : Set ((Sq n → ℝ) × (Bd n × Fin r → ℝ)), MeasurableSet Sk ∧
      ((stdGauss (Sq n)).prod (stdGauss (Bd n × Fin r))) Skᶜ ≤
        ENNReal.ofReal (Cp * Real.exp (-(accA a₀ * u))) ∧
      ∀ w ∈ Sk, FormLe M d n (cvec w.1) (1 / 2) ∧
        SketchOK (2 * Real.exp (2 * accA a₀ * u)) (Real.exp (-(5 * accA a₀ * u)))
          (centerCols o (chartPencil M d n w.1)⁻¹) (sketchMat w.2) := by
  obtain ⟨Cr₀, hCr₀, hsk⟩ := sketch_prob a₀ ha
  obtain ⟨B₁, hform⟩ := form_prob
  obtain ⟨Ci, hCi, hinv⟩ := form_inverse
  refine ⟨Cr₀, max B₁ 1, hCr₀, fun Cr B hCr hB => ?_⟩
  have hB1 : 1 ≤ B := (le_max_right _ _).trans hB
  obtain ⟨C, u₁, hsk⟩ := hsk Cr B hCr (by linarith)
  obtain ⟨u₂, hform⟩ := hform B ((le_max_left _ _).trans hB) Cr
  refine ⟨max C 0 + 1, max (max u₁ u₂) (max 8 (accA a₀)), fun u M d N n r hP o ho => ?_⟩
  have hL := hP.large
  simp only [max_le_iff] at hL
  obtain ⟨⟨hu1, hu2⟩, hu8, hua⟩ := hL
  have hu0 : 0 < u := by linarith
  have hM : 0 < M := lt_of_lt_of_le one_pos hP.one_le
  obtain ⟨-, -, hn0, -⟩ := domain_sizes hP hB1 hu8
  have hr : 0 < r := by
    rw [hP.rank]
    have h1 : 0 < Cr * u ^ 3 := mul_pos (hCr₀.trans_le hCr) (pow_pos hu0 3)
    exact lt_min (Nat.ceil_pos.2 h1) (by omega)
  have hdet : ∀ X : Sq n → ℝ, FormLe M d n (cvec X) (1 / 8) → (chartPencil M d n X).det ≠ 0 := by
    intro X hX h0
    have h1 := (hinv n M d (cvec X) hn0 hM (domain_formLe_mono hX (by norm_num))).1.ne_zero
    refine h1 ?_
    have h2 : chartPencil M d n (cvec X) = Complex.ofRealHom.mapMatrix (chartPencil M d n X) := by
      rw [domain_pencil_map]; ext; simp
    rw [h2, ← RingHom.map_det, h0, map_zero]
  have hcl := domain_test_closed (s := 2 * Real.exp (2 * accA a₀ * u))
    (τ := Real.exp (-(5 * accA a₀ * u))) hr hn0 o hdet
  have hp := domain_prob (Sq n)
  have hp' := domain_prob (Bd n × Fin r)
  refine ⟨_, hcl.measurableSet, ?_, fun w hw => ⟨domain_formLe_mono hw.1 (by norm_num), hw.2⟩⟩
  rw [Measure.prod_apply hcl.measurableSet.compl]
  have hF := hform u M d N n r { hP with large := hu2 }
  refine (domain_lintegral_le (ε := ENNReal.ofReal (max C 0 * Real.exp (-(accA a₀ * u)))) _
    (fun X => prob_le_one) hF fun X hX => ?_).trans ?_
  · replace hX : FormLe M d n (cvec X) (1 / 8) := not_not.1 hX
    have h1 := hsk u M d N n r { hP with large := hu1 } o X ho
      (domain_formLe_mono hX (by norm_num))
    refine (measure_mono fun Y hY => ?_).trans (h1.trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)))
    exact fun h => hY ⟨hX, h⟩
  · have hc : 0 ≤ max C 0 := le_max_right _ _
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : Real.exp (-(4 * u ^ 2)) ≤ Real.exp (-(accA a₀ * u)) :=
      Real.exp_le_exp.2 (by nlinarith)
    linarith

end AndersonEdge.Chart
