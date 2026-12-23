module

public import Anderson2D.Statement.Plane
public import Anderson2D.Statement.Fractional
public import Anderson2D.Spectral.Measurable
public import Anderson2D.Count.LargeState
public import Anderson2D.Count.Fraction
public import Anderson2D.Count.SmallState
public import Anderson2D.Native.Interval1
public import Anderson2D.PathWarm.Defs
public import Anderson2D.Count.DensityDefs

/-!
# The Poisson mass of a side

The mean Poisson mass on the comparison side, §48.1 [win:mass].
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Filter
open scoped ENNReal
open Anderson2D.Native Anderson2D.Sharp Anderson2D.Flow Anderson2D.Spatial Anderson2D.Boundary

noncomputable section

namespace Anderson2D

variable {l : ℕ} [NeZero l]

/-! ### The Ward identities and the comparison at one sample -/

/-- The height factor is at least one. -/
private theorem poissonMass_one_le_height (M E : ℝ) : 1 ≤ height M E := by
  unfold height
  linarith [le_max_right (Real.log (1 / (|E| + M⁻¹))) 0]

/-- The torus Hamiltonian is a symmetric matrix. -/
private theorem poissonMass_transpose (M : ℝ) (ω : Site l → ℝ) :
    (hamiltonian M ω)ᵀ = hamiltonian M ω := by
  have h₁ : ∀ x y e : Site l, (x = y + e) ↔ (y = x - e) := fun x y e => by
    constructor <;> rintro rfl <;> abel
  have h₂ : ∀ x y e : Site l, (x = y - e) ↔ (y = x + e) := fun x y e => by
    constructor <;> rintro rfl <;> abel
  rw [hamiltonian, Matrix.transpose_add, Matrix.diagonal_transpose]
  congr 1
  ext x y
  simp only [hopping, Matrix.transpose_apply, Matrix.of_apply, h₁ x y, h₂ x y]
  ring

/-- The resolvent of the torus Hamiltonian is a symmetric matrix. -/
private theorem poissonMass_inv_symm (M : ℝ) (ω : Site l → ℝ) (z : ℂ) (x y : Site l) :
    (hamiltonian M ω - z • (1 : Matrix (Site l) (Site l) ℂ))⁻¹ x y =
      (hamiltonian M ω - z • (1 : Matrix (Site l) (Site l) ℂ))⁻¹ y x := by
  have h : ((hamiltonian M ω - z • (1 : Matrix (Site l) (Site l) ℂ))⁻¹)ᵀ =
      (hamiltonian M ω - z • (1 : Matrix (Site l) (Site l) ℂ))⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, Matrix.transpose_sub, poissonMass_transpose,
      Matrix.transpose_smul, Matrix.transpose_one]
  exact congrFun (congrFun h y) x

/-- The Ward identity of the inverse `F` in (48.3) [win:short]:
`Im F_xx = r ∑_z Im f_z |F_zx|²`. -/
private theorem poissonMass_ward {n : Type*} [Fintype n] [DecidableEq n] {A F : Matrix n n ℂ}
    (hA : A.IsHermitian) (r : ℝ) (f : n → ℂ)
    (hF : (A - (r : ℂ) • Matrix.diagonal f) * F = 1) (x : n) :
    (F x x).im = r * ∑ z, (f z).im * ‖F z x‖ ^ 2 := by
  set B := A - (r : ℂ) • Matrix.diagonal f with hB
  have h2 : Fᴴ * Bᴴ = 1 := by
    rw [← Matrix.conjTranspose_mul, hF, Matrix.conjTranspose_one]
  have h3 : Bᴴ = B + Matrix.diagonal (fun z => (((2 * r * (f z).im : ℝ) : ℂ)) * Complex.I) := by
    rw [hB, Matrix.conjTranspose_sub, hA.eq, Matrix.conjTranspose_smul,
      Matrix.diagonal_conjTranspose]
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_apply]
    split_ifs with hij
    · apply Complex.ext <;> simp
      ring
    · simp
  have h4 : F = Fᴴ + Fᴴ * (Matrix.diagonal
      (fun z => (((2 * r * (f z).im : ℝ) : ℂ)) * Complex.I) * F) := by
    calc F = Fᴴ * Bᴴ * F := by rw [h2, Matrix.one_mul]
      _ = _ := by rw [h3, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc, hF, Matrix.mul_one,
        Matrix.mul_assoc]
  have h5 : (Fᴴ * (Matrix.diagonal
      (fun z => (((2 * r * (f z).im : ℝ) : ℂ)) * Complex.I) * F)) x x =
      ((∑ z, 2 * r * (f z).im * ‖F z x‖ ^ 2 : ℝ) : ℂ) * Complex.I := by
    rw [Matrix.mul_apply, Complex.ofReal_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Matrix.diagonal_mul, Matrix.conjTranspose_apply, Complex.star_def]
    have h6 := Complex.conj_mul' (F z x)
    push_cast
    linear_combination 2 * (r : ℂ) * ((f z).im : ℂ) * Complex.I * h6
  have h6 := congrArg Complex.im (congrFun (congrFun h4 x) x)
  rw [Matrix.add_apply, h5, Matrix.conjTranspose_apply, Complex.add_im, Complex.star_def,
    Complex.conj_im, Complex.im_ofReal_mul, Complex.I_im, mul_one] at h6
  rw [Finset.mul_sum]
  have h7 : ∑ z, 2 * r * (f z).im * ‖F z x‖ ^ 2 = 2 * ∑ z, r * ((f z).im * ‖F z x‖ ^ 2) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun z _ => by ring
  linarith

/-- The squared comparison of §48.1 [win:mass]: `(q_x - Im f_x)² ≤ (1 + C₀)²(C₀/c₀) q_x h(E)` on
(48.3) [win:short]. -/
private theorem poissonMass_sq_le {N : ℕ} [NeZero N] {c₀ C₀ M E t : ℝ} {ω : Site N → ℝ}
    (hc : 0 < c₀) (hC : 0 < C₀) (hM : 0 < M) (ht : 0 < t) {f : Site N → ℂ}
    {F : Matrix (Site N) (Site N) ℂ}
    (hF : (hamiltonian M ω - (E : ℂ) • (1 : Matrix (Site N) (Site N) ℂ) -
        ((t / M : ℝ) : ℂ) • Matrix.diagonal f) * F = 1)
    (hf : ∀ x, f x = F x x)
    (hb : ∀ x, c₀ * height M E ≤ (f x).im ∧ ‖f x‖ ≤ C₀ * height M E) (x : Site N) :
    0 ≤ poissonDiag M E (t / scale M E) ω x ∧
      (poissonDiag M E (t / scale M E) ω x - (f x).im) ^ 2 ≤
        (1 + C₀) ^ 2 * (C₀ / c₀) * (poissonDiag M E (t / scale M E) ω x * height M E) := by
  have hh := poissonMass_one_le_height M E
  have hh0 : 0 < height M E := by linarith
  set h := height M E with hhdef
  set τ := t / scale M E with hτdef
  have hτe : t / M * h = τ := by
    rw [hτdef, scale, ← hhdef]
    field_simp
  have hτ : 0 < τ := by rw [← hτe]; positivity
  set z : ℂ := (E : ℂ) + (τ : ℂ) * Complex.I with hz
  have hzim : z.im = τ := by simp [hz]
  have hz0 : z.im ≠ 0 := by rw [hzim]; exact hτ.ne'
  set P := hamiltonian M ω - z • (1 : Matrix (Site N) (Site N) ℂ) with hP
  set U := P⁻¹ with hU
  have hq : poissonDiag M E τ ω x = (U x x).im := rfl
  have hUP : U * P = 1 := Matrix.nonsing_inv_mul P (coupling_isUnit_det M ω hz0)
  -- the two sums of squares
  have hrow : τ * ∑ y, ‖U x y‖ ^ 2 = (U x x).im := by
    have h1 := coupling_im_mul_sum M ω hz0 x
    rw [hzim] at h1
    rw [← h1]
    congr 1
    exact Finset.sum_congr rfl fun y _ => by rw [hU, hP, poissonMass_inv_symm]
  have hq0 : 0 ≤ (U x x).im := by rw [← hrow]; positivity
  have hAH : (hamiltonian M ω - (E : ℂ) • (1 : Matrix (Site N) (Site N) ℂ)).IsHermitian := by
    refine (hamiltonian_isHermitian M ω).sub ?_
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Complex.star_def,
      Complex.conj_ofReal]
  have hcol : c₀ * τ * ∑ y, ‖F y x‖ ^ 2 ≤ C₀ * h := by
    have h1 := poissonMass_ward hAH (t / M) f hF x
    rw [← hf x] at h1
    have h2 : (f x).im ≤ C₀ * h := (Complex.im_le_norm _).trans (hb x).2
    refine le_trans ?_ (h1.symm.le.trans h2)
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun y _ => ?_
    rw [← hτe]
    have h3 := mul_le_mul_of_nonneg_left (hb y).1 (div_pos ht hM).le
    have h4 := mul_le_mul_of_nonneg_right h3 (sq_nonneg ‖F y x‖)
    linarith
  -- the resolvent identity
  have hres : U x x - F x x = ∑ y, U x y * ((τ : ℂ) * Complex.I - ((t / M : ℝ) : ℂ) * f y) *
      F y x := by
    have h1 : U - F = U * (Matrix.diagonal
        fun y => (τ : ℂ) * Complex.I - ((t / M : ℝ) : ℂ) * f y) * F := by
      have h2 : (Matrix.diagonal fun y => (τ : ℂ) * Complex.I - ((t / M : ℝ) : ℂ) * f y) =
          (hamiltonian M ω - (E : ℂ) • (1 : Matrix (Site N) (Site N) ℂ) -
            ((t / M : ℝ) : ℂ) • Matrix.diagonal f) - P := by
        ext i j
        simp only [hP, hz, Matrix.sub_apply, Matrix.smul_apply, Matrix.diagonal_apply,
          Matrix.one_apply, smul_eq_mul]
        split_ifs <;> ring
      rw [h2, Matrix.mul_sub, Matrix.sub_mul, hUP, Matrix.one_mul, Matrix.mul_assoc, hF,
        Matrix.mul_one]
    have h3 := congrFun (congrFun h1 x) x
    rw [Matrix.sub_apply, Matrix.mul_apply] at h3
    rw [h3]
    exact Finset.sum_congr rfl fun y _ => by rw [Matrix.mul_diagonal]
  have hcoef : ∀ y, ‖(τ : ℂ) * Complex.I - ((t / M : ℝ) : ℂ) * f y‖ ≤ (1 + C₀) * τ := by
    intro y
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg hτ.le, Real.norm_of_nonneg (div_pos ht hM).le]
    have h1 := mul_le_mul_of_nonneg_left (hb y).2 (div_pos ht hM).le
    have h2 : t / M * (C₀ * h) = C₀ * τ := by rw [← hτe]; ring
    linarith
  have habs : |(U x x).im - (f x).im| ≤ (1 + C₀) * τ * ∑ y, ‖U x y‖ * ‖F y x‖ := by
    rw [hf x, ← Complex.sub_im]
    refine (Complex.abs_im_le_norm _).trans ?_
    rw [hres, Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun y _ => ?_)
    rw [norm_mul, norm_mul]
    have h1 := mul_le_mul_of_nonneg_left (hcoef y)
      (mul_nonneg (norm_nonneg (U x y)) (norm_nonneg (F y x)))
    linarith
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun y => ‖U x y‖) (fun y => ‖F y x‖)
  refine ⟨by rw [hq]; exact hq0, ?_⟩
  rw [hq]
  set S := ∑ y, ‖U x y‖ ^ 2
  set T := ∑ y, ‖F y x‖ ^ 2
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h1 : ((U x x).im - (f x).im) ^ 2 ≤ ((1 + C₀) * τ) ^ 2 * (S * T) := by
    rw [← sq_abs]
    refine (pow_le_pow_left₀ (abs_nonneg _) habs 2).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
  refine h1.trans ?_
  have h2 : τ * T ≤ C₀ / c₀ * h := by
    rw [div_mul_eq_mul_div C₀ c₀ h, le_div_iff₀ hc]
    linarith
  calc ((1 + C₀) * τ) ^ 2 * (S * T) = (1 + C₀) ^ 2 * (τ * S) * (τ * T) := by ring
    _ ≤ (1 + C₀) ^ 2 * (τ * S) * (C₀ / c₀ * h) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = (1 + C₀) ^ 2 * (C₀ / c₀) * ((U x x).im * h) := by rw [hrow]; ring

/-- §48.1 [win:mass]: on (48.3) [win:short] the resolvent at height `τ = t/K_E` has diagonal
imaginary part of order `h(E)`, with constants that do not depend on `t`. -/
theorem poissonMass_compare {c₀ C₀ : ℝ} (hc : 0 < c₀) (hcC : c₀ ≤ C₀) :
    ∃ c₁ C₁ : ℝ, 0 < c₁ ∧ c₁ ≤ C₁ ∧ ∀ (N : ℕ) [NeZero N] (M E t : ℝ) (ω : Site N → ℝ),
      1 ≤ M → 0 < t → t ≤ 1 → shortField_good N M E t c₀ C₀ ω → ∀ x : Site N,
        c₁ * height M E ≤ poissonDiag M E (t / scale M E) ω x ∧
          poissonDiag M E (t / scale M E) ω x ≤ C₁ * height M E := by
  have hC : 0 < C₀ := hc.trans_le hcC
  set K := (1 + C₀) ^ 2 * (C₀ / c₀) with hK
  have hK0 : 0 < K := by positivity
  refine ⟨min (c₀ / 2) (c₀ ^ 2 / (4 * K)), 2 * C₀ + 4 * K, by positivity,
    (min_le_left _ _).trans (by linarith), ?_⟩
  intro N _ M E t ω hM ht _ hg x
  obtain ⟨f, F, hF, hf, hb⟩ := hg
  obtain ⟨hq0, hsq⟩ := poissonMass_sq_le hc hC (by linarith) ht hF hf hb x
  have hh := poissonMass_one_le_height M E
  have hv1 := (hb x).1
  have hv2 : (f x).im ≤ C₀ * height M E := (Complex.im_le_norm _).trans (hb x).2
  rw [← hK] at hsq
  set q := poissonDiag M E (t / scale M E) ω x
  set v := (f x).im
  set h := height M E
  have hh0 : 0 < h := by linarith
  constructor
  · by_contra hlt
    push Not at hlt
    have h1 : q < c₀ / 2 * h :=
      hlt.trans_le (mul_le_mul_of_nonneg_right (min_le_left _ _) hh0.le)
    have h2 : q < c₀ ^ 2 / (4 * K) * h :=
      hlt.trans_le (mul_le_mul_of_nonneg_right (min_le_right _ _) hh0.le)
    have h3 : (c₀ / 2 * h) ^ 2 ≤ (q - v) ^ 2 := by
      rw [← neg_sq (q - v)]
      exact pow_le_pow_left₀ (by positivity) (by linarith) 2
    have h4 : K * (q * h) < K * (c₀ ^ 2 / (4 * K) * h * h) :=
      mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right h2 hh0) hK0
    have h5 : K * (c₀ ^ 2 / (4 * K) * h * h) = (c₀ / 2 * h) ^ 2 := by
      field_simp
      ring
    linarith
  · by_contra hlt
    push Not at hlt
    have h1 : 2 * (C₀ * h) < q := by nlinarith [mul_pos hK0 hh0]
    have h2 : 4 * (K * h) < q := by nlinarith [mul_pos hC hh0]
    have hq : 0 < q := by nlinarith [mul_pos hC hh0]
    have h3 : (q / 2) ^ 2 ≤ (q - v) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
    nlinarith [mul_lt_mul_of_pos_right h2 hq]

/-! ### The oscillation in one coordinate -/

/-- Layer-cake formula for one value `a ∈ [0, T]`. -/
private theorem poissonMass_layer {a T : ℝ} (ha : 0 ≤ a) (haT : a ≤ T) :
    ∫ s in Set.Ioc 0 T, (if s ≤ a then (1 : ℝ) else 0) = a := by
  have h1 : (fun s : ℝ => if s ≤ a then (1 : ℝ) else 0) = (Set.Iic a).indicator 1 := by
    funext s
    simp [Set.indicator_apply]
  have h2 : Set.Ioc 0 T ∩ Set.Iic a = Set.Ioc 0 a := by
    ext s
    simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Iic]
    constructor
    · rintro ⟨⟨h, _⟩, h'⟩; exact ⟨h, h'⟩
    · rintro ⟨h, h'⟩; exact ⟨⟨h, h'.trans haT⟩, h'⟩
  rw [h1, setIntegral_indicator measurableSet_Iic, h2]
  simp [ha]

/-- The superlevel set `{s ≤ τ/((u - E)² + τ²)}` is a closed interval centred at `E`. -/
private theorem poissonMass_level (E : ℝ) {τ s : ℝ} (hτ : 0 < τ) (hs : s ∈ Set.Ioc 0 (1 / τ))
    (u : ℝ) : s ≤ τ / ((u - E) ^ 2 + τ ^ 2) ↔
      u ∈ Set.Icc (E - Real.sqrt (τ / s - τ ^ 2)) (E + Real.sqrt (τ / s - τ ^ 2)) := by
  obtain ⟨h0, h1⟩ := hs
  have h2 : 0 ≤ τ / s - τ ^ 2 := by
    rw [sub_nonneg, le_div_iff₀ h0]
    rw [le_div_iff₀ hτ] at h1
    nlinarith
  rw [le_div_iff₀ (by positivity), Set.mem_Icc]
  have h3 : s * ((u - E) ^ 2 + τ ^ 2) ≤ τ ↔ (u - E) ^ 2 ≤ τ / s - τ ^ 2 := by
    rw [le_sub_iff_add_le, le_div_iff₀ h0, mul_comm]
  rw [h3, Real.sq_le h2]
  constructor <;> rintro ⟨h, h'⟩ <;> constructor <;> linarith

/-- Rank-one interlacing against the Poisson kernel: a diagonal change at one index moves
`∑_j τ/((λ_j - E)² + τ²)` by at most `2/τ`. -/
private theorem poissonMass_kernel_le {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℂ}
    (hA : A.IsHermitian) (x : n) (s : ℝ)
    (hB : (A + Matrix.diagonal (Pi.single x (s : ℂ))).IsHermitian) (E : ℝ) {τ : ℝ} (hτ : 0 < τ) :
    |(∑ j, τ / ((hA.eigenvalues j - E) ^ 2 + τ ^ 2)) -
        ∑ j, τ / ((hB.eigenvalues j - E) ^ 2 + τ ^ 2)| ≤ 2 / τ := by
  have hle : ∀ u : ℝ, τ / ((u - E) ^ 2 + τ ^ 2) ≤ 1 / τ := fun u => by
    rw [div_le_div_iff₀ (by positivity) hτ]
    nlinarith [sq_nonneg (u - E)]
  have hint : ∀ a : ℝ, IntegrableOn (fun s : ℝ => if s ≤ a then (1 : ℝ) else 0)
      (Set.Ioc 0 (1 / τ)) := fun a => by
    refine Measure.integrableOn_of_bounded (M := 1) (by simp)
      (Measurable.ite measurableSet_Iic measurable_const measurable_const).aestronglyMeasurable
      (ae_of_all _ fun s => ?_)
    split_ifs <;> simp
  have hsum : ∀ g : n → ℝ, ∑ j, τ / ((g j - E) ^ 2 + τ ^ 2) =
      ∫ s in Set.Ioc 0 (1 / τ), ∑ j, (if s ≤ τ / ((g j - E) ^ 2 + τ ^ 2) then (1 : ℝ) else 0) := by
    intro g
    rw [integral_finsetSum _ fun j _ => hint _]
    exact Finset.sum_congr rfl fun j _ => (poissonMass_layer (by positivity) (hle _)).symm
  rw [hsum, hsum, ← integral_sub (integrable_finsetSum _ fun j _ => hint _)
    (integrable_finsetSum _ fun j _ => hint _), ← Real.norm_eq_abs]
  refine (norm_setIntegral_le_of_norm_le_const (C := 2) (by simp) fun r hr => ?_).trans
    (le_of_eq ?_)
  · have hcard : ∀ g : n → ℝ,
        ∑ j, (if r ≤ τ / ((g j - E) ^ 2 + τ ^ 2) then (1 : ℝ) else 0) =
          ((Finset.univ.filter fun j => g j ∈ Set.Icc (E - Real.sqrt (τ / r - τ ^ 2))
            (E + Real.sqrt (τ / r - τ ^ 2))).card : ℝ) := fun g => by
      rw [Finset.sum_boole]
      congr 2
      exact Finset.filter_congr fun j _ => poissonMass_level E hτ hr (g j)
    rw [hcard, hcard, Real.norm_eq_abs]
    exact_mod_cast interlace_card_Icc hA x s hB _ _
  · rw [Real.volume_real_Ioc_of_le (by positivity)]
    ring

/-- The sum of the Poisson diagonal is the Poisson kernel summed over the spectrum. -/
private theorem poissonMass_sum_eq (M E : ℝ) {τ : ℝ} (hτ : 0 < τ) (ω : Site l → ℝ) :
    ∑ z, poissonDiag M E τ ω z =
      ∑ j, τ / (((hamiltonian_isHermitian M ω).eigenvalues j - E) ^ 2 + τ ^ 2) := by
  set hA := hamiltonian_isHermitian M ω
  set U : Matrix (Site l) (Site l) ℂ := (hA.eigenvectorUnitary : Matrix (Site l) (Site l) ℂ)
  have hU : Uᴴ * U = 1 := Unitary.coe_star_mul_self hA.eigenvectorUnitary
  have hH : hamiltonian M ω * U = U * Matrix.diagonal (fun j => (hA.eigenvalues j : ℂ)) := by
    have h : hamiltonian M ω = U * Matrix.diagonal (fun j => (hA.eigenvalues j : ℂ)) * Uᴴ := by
      conv_lhs => rw [hA.spectral_theorem]
      rfl
    conv_lhs => rw [h]
    rw [Matrix.mul_assoc, hU, Matrix.mul_one]
  have hz : ((E : ℂ) + (τ : ℂ) * Complex.I).im ≠ 0 := by simpa using hτ.ne'
  have h1 : ∀ z, poissonDiag M E τ ω z =
      ∑ j, τ / ((hA.eigenvalues j - E) ^ 2 + τ ^ 2) * ‖U z j‖ ^ 2 := by
    intro z
    rw [poissonDiag, ← coupling_frame_resolvent hU hH hz z z, frameIntegral, Complex.im_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h2 : atomEntry U z z j = ((‖U z j‖ ^ 2 : ℝ) : ℂ) := by
      rw [atomEntry, Complex.ofReal_pow, ← Complex.mul_conj']
      rfl
    rw [h2, Complex.im_mul_ofReal, Complex.inv_im, Complex.normSq_apply]
    congr 1
    simp
    ring
  simp only [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.mul_sum]
  have h3 : ∑ z, ‖U z j‖ ^ 2 = 1 := by
    have h4 := congrFun (congrFun hU j) j
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at h4
    simp only [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_mul'] at h4
    exact_mod_cast h4
  rw [h3, mul_one]

/-- §48.1 [win:mass]: the bounded difference `2/(N²τ)` of the averaged diagonal. -/
theorem poissonMass_update_le {N : ℕ} [NeZero N] (M E : ℝ) {τ : ℝ} (hτ : 0 < τ) (x : Site N)
    {ω ω' : Site N → ℝ} (h : ∀ y, y ≠ x → ω y = ω' y) :
    |((N : ℝ) ^ 2)⁻¹ * (∑ z, poissonDiag M E τ ω z) -
        ((N : ℝ) ^ 2)⁻¹ * (∑ z, poissonDiag M E τ ω' z)| ≤ 2 / ((N : ℝ) ^ 2 * τ) := by
  have hN : (0 : ℝ) < (N : ℝ) ^ 2 := by
    have : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
    positivity
  have hB : hamiltonian M ω' = hamiltonian M ω + Matrix.diagonal (Pi.single x
      (((ω' x / Real.sqrt M - ω x / Real.sqrt M : ℝ)) : ℂ)) := by
    rw [hamiltonian, hamiltonian, add_assoc, Matrix.diagonal_add]
    congr 2
    funext y
    rcases eq_or_ne y x with rfl | hy
    · simp
    · simp [hy, h y hy]
  have key : ∀ (A' : Matrix (Site N) (Site N) ℂ) (hA' : A'.IsHermitian),
      A' = hamiltonian M ω + Matrix.diagonal (Pi.single x
        (((ω' x / Real.sqrt M - ω x / Real.sqrt M : ℝ)) : ℂ)) →
      |(∑ j, τ / (((hamiltonian_isHermitian M ω).eigenvalues j - E) ^ 2 + τ ^ 2)) -
        ∑ j, τ / ((hA'.eigenvalues j - E) ^ 2 + τ ^ 2)| ≤ 2 / τ := by
    rintro A' hA' rfl
    exact poissonMass_kernel_le _ x _ hA' E hτ
  rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hN), poissonMass_sum_eq M E hτ,
    poissonMass_sum_eq M E hτ]
  refine (mul_le_mul_of_nonneg_left (key _ (hamiltonian_isHermitian M ω') hB)
    (inv_pos.mpr hN).le).trans (le_of_eq ?_)
  field_simp

/-! ### The mean on the comparison torus -/

/-- The Poisson diagonal is a Borel function of the potential. -/
private theorem poissonMass_measurable (M E τ : ℝ) (x : Site l) :
    Measurable fun ω : Site l → ℝ => poissonDiag M E τ ω x := by
  have hA : Continuous fun ω : Site l → ℝ =>
      hamiltonian M ω - ((E : ℂ) + (τ : ℂ) * Complex.I) • (1 : Matrix (Site l) (Site l) ℂ) := by
    unfold hamiltonian
    refine (continuous_const.add (Continuous.matrix_diagonal ?_)).sub continuous_const
    fun_prop
  unfold poissonDiag
  refine Complex.measurable_im.comp ?_
  simp only [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
  exact (hA.matrix_det.measurable.inv).mul (hA.matrix_adjugate.matrix_elem x x).measurable

/-- The Poisson diagonal at positive height is integrable. -/
private theorem poissonMass_integrable (M E : ℝ) {τ : ℝ} (hτ : 0 < τ) (x : Site l) :
    Integrable (fun ω : Site l → ℝ => poissonDiag M E τ ω x) (noiseLaw l) := by
  have := noiseLaw_isProbabilityMeasure (l := l)
  refine Integrable.of_bound (poissonMass_measurable M E τ x).aestronglyMeasurable (1 / τ)
    (ae_of_all _ fun ω => ?_)
  have hz : ((E : ℂ) + (τ : ℂ) * Complex.I).im = τ := by simp
  have h := coupling_entry_le M ω (z := (E : ℂ) + (τ : ℂ) * Complex.I)
    (by rw [hz]; exact hτ.ne') x x
  rw [hz, abs_of_pos hτ] at h
  exact (Complex.abs_im_le_norm _).trans h

/-- The Poisson diagonal at `x` is the one at the origin for the translated potential. -/
private theorem poissonMass_shift (M E τ : ℝ) (ω : Site l → ℝ) (x : Site l) :
    poissonDiag M E τ (fun i => ω (i + x)) 0 = poissonDiag M E τ ω x := by
  have h1 : hamiltonian M (fun i => ω (i + x)) - ((E : ℂ) + (τ : ℂ) * Complex.I) •
        (1 : Matrix (Site l) (Site l) ℂ) =
      (hamiltonian M ω - ((E : ℂ) + (τ : ℂ) * Complex.I) •
        (1 : Matrix (Site l) (Site l) ℂ)).submatrix (Equiv.addRight x) (Equiv.addRight x) := by
    have k1 : ∀ a b e : Site l, (b + x = a + x + e ↔ b = a + e) := fun a b e => by
      rw [add_right_comm, add_left_inj]
    have k2 : ∀ a b e : Site l, (b + x = a + x - e ↔ b = a - e) := fun a b e => by
      rw [add_sub_right_comm, add_left_inj]
    ext a b
    simp only [hamiltonian, hopping, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.submatrix_apply, Matrix.of_apply, Matrix.diagonal_apply, Matrix.one_apply,
      Equiv.coe_addRight, k1, k2, add_left_inj]
  have h2 : (Equiv.addRight x) (0 : Site l) = x := zero_add x
  rw [poissonDiag, h1, Matrix.inv_submatrix_equiv, Matrix.submatrix_apply, h2, poissonDiag]

/-- The noise law is invariant under the translations of the torus. -/
private theorem poissonMass_shift_law (x : Site l) :
    MeasurePreserving (fun (ω : Site l → ℝ) i => ω (i + x)) (noiseLaw l) (noiseLaw l) := by
  have h := measurePreserving_piCongrLeft
    (fun _ : Site l => ProbabilityTheory.gaussianReal 0 1) (Equiv.addRight x).symm
  unfold noiseLaw
  convert h using 1
  funext ω i
  obtain ⟨j, rfl⟩ := (Equiv.addRight x).symm.surjective i
  rw [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply]
  simp

/-- Translation invariance: the averaged diagonal has the mean of the diagonal at the origin. -/
private theorem poissonMass_mean_eq (M E : ℝ) {τ : ℝ} (hτ : 0 < τ) :
    ∫ ω, ((l : ℝ) ^ 2)⁻¹ * (∑ z, poissonDiag (l := l) M E τ ω z) ∂noiseLaw l =
      ∫ ω, poissonDiag (l := l) M E τ ω 0 ∂noiseLaw l := by
  have h1 : ∀ z : Site l, ∫ ω, poissonDiag (l := l) M E τ ω z ∂noiseLaw l =
      ∫ ω, poissonDiag (l := l) M E τ ω 0 ∂noiseLaw l := by
    intro z
    have h2 := (poissonMass_shift_law z).map_eq
    conv_rhs => rw [← h2]
    rw [integral_map (poissonMass_shift_law z).measurable.aemeasurable
      (poissonMass_measurable M E τ 0).aestronglyMeasurable]
    exact integral_congr_ae (ae_of_all _ fun ω => (poissonMass_shift M E τ ω z).symm)
  have hl : (l : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne l
  rw [integral_const_mul, integral_finsetSum _ fun z _ => poissonMass_integrable M E hτ z,
    Finset.sum_congr rfl fun z _ => h1 z, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
    ZMod.card, nsmul_eq_mul]
  push_cast
  field_simp

/-- The bounded difference inequality for the mean, §48.1 [win:mass]: if the averaged diagonal is
at most `a` outside probability `1/2` and `(Nτ)² ≥ 4`, its mean is at most `a + 1`. -/
private theorem poissonMass_mean_le {N : ℕ} [NeZero N] (M E : ℝ) {τ a : ℝ} (hτ : 0 < τ)
    (hN : 4 ≤ ((N : ℝ) * τ) ^ 2)
    (hp : noiseLaw N {ω | ¬ ((N : ℝ) ^ 2)⁻¹ * (∑ z, poissonDiag M E τ ω z) ≤ a} ≤
      ENNReal.ofReal (1 / 2)) :
    ∫ ω, poissonDiag (l := N) M E τ ω 0 ∂noiseLaw N ≤ a + 1 := by
  have := noiseLaw_isProbabilityMeasure (l := N)
  have hN0 : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  rw [← poissonMass_mean_eq M E hτ]
  by_contra hlt
  push Not at hlt
  set X : (Site N → ℝ) → ℝ := fun ω => ((N : ℝ) ^ 2)⁻¹ * (∑ z, poissonDiag M E τ ω z) with hX
  have hXm : Measurable X :=
    (Finset.measurable_sum _ fun z _ => poissonMass_measurable M E τ z).const_mul _
  have h1 := mcdiarmid_lower (ν := gaussianReal 0 1) hXm
    (c := fun _ : Site N => 2 / ((N : ℝ) ^ 2 * τ))
    (fun x ω ω' h => poissonMass_update_le M E hτ x h) zero_le_one
  have h2 : ∑ _i : Site N, (2 / ((N : ℝ) ^ 2 * τ)) ^ 2 = 4 / ((N : ℝ) * τ) ^ 2 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, ZMod.card, nsmul_eq_mul]
    push_cast
    field_simp
    norm_num
  rw [h2] at h1
  have h3 : Real.exp (-2 * 1 ^ 2 / (4 / ((N : ℝ) * τ) ^ 2)) < 1 / 2 := by
    have h4 : -2 * 1 ^ 2 / (4 / ((N : ℝ) * τ) ^ 2) ≤ -2 := by
      have : -2 * 1 ^ 2 / (4 / ((N : ℝ) * τ) ^ 2) = -(((N : ℝ) * τ) ^ 2 / 2) := by
        field_simp
        norm_num
      rw [this]
      linarith
    refine (Real.exp_le_exp.mpr h4).trans_lt ?_
    rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
    have := Real.add_one_lt_exp (x := 2) (by norm_num)
    linarith
  set G := {ω : Site N → ℝ | X ω ≤ (∫ ω', X ω' ∂Measure.pi fun _ : Site N => gaussianReal 0 1) - 1}
  have hcov : (Set.univ : Set (Site N → ℝ)) ⊆ {ω | ¬ X ω ≤ a} ∪ G := by
    intro ω _
    by_cases hω : X ω ≤ a
    · right
      change X ω ≤ (∫ ω', X ω' ∂noiseLaw N) - 1
      linarith
    · exact Or.inl hω
  have h5 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (1 / 2) + noiseLaw N G := by
    rw [← measure_univ (μ := noiseLaw N)]
    exact (measure_mono hcov).trans ((measure_union_le _ _).trans (add_le_add hp le_rfl))
  have h6 : noiseLaw N G < ENNReal.ofReal (1 / 2) := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top (noiseLaw N) G)]
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (h1.trans_lt h3)
  have h7 : ENNReal.ofReal (1 / 2) + noiseLaw N G < 1 := by
    have h8 := ENNReal.add_lt_add_left (a := ENNReal.ofReal (1 / 2)) ENNReal.ofReal_ne_top h6
    rwa [← ENNReal.ofReal_add (by norm_num) (by norm_num), add_halves, ENNReal.ofReal_one] at h8
  exact absurd h5 (not_le.mpr h7)

/-- §48.1 [win:mass] on the comparison torus: outside probability `δ` the diagonal at height
`t/K_E` is of order `h(E)` at every site, and its mean at the origin is at most `C₁h(E)`. -/
theorem poissonMass_of_shortField {κ : ℝ} (h : ShortFieldHyp κ) :
    ∃ c₁ C₁ : ℝ, 0 < c₁ ∧ c₁ ≤ C₁ ∧ ∀ t δ : ℝ, 0 < t → t ≤ 1 → 0 < δ → ∃ M₀ : ℝ, 1 < M₀ ∧
      ∀ M : ℝ, M₀ ≤ M → ∀ E ∈ bulk κ, ∀ (N : ℕ) [NeZero N], N = compSide M →
        noiseLaw N {ω | ¬ ∀ x : Site N,
          c₁ * height M E ≤ poissonDiag M E (t / scale M E) ω x ∧
            poissonDiag M E (t / scale M E) ω x ≤ C₁ * height M E} ≤ ENNReal.ofReal δ ∧
        Integrable (fun ω : Site N → ℝ => poissonDiag M E (t / scale M E) ω 0) (noiseLaw N) ∧
        ∫ ω, poissonDiag (l := N) M E (t / scale M E) ω 0 ∂noiseLaw N ≤
          C₁ * height M E := by
  obtain ⟨c₀, C₀, hc, hcC, hs⟩ := h
  obtain ⟨c₁, C₁, hc1, hcC1, hcomp⟩ := poissonMass_compare hc hcC
  refine ⟨c₁, C₁ + 1, hc1, by linarith, fun t δ ht ht1 hδ => ?_⟩
  obtain ⟨M₀, hM₀, hs⟩ := hs t (min δ (1 / 2)) ht ht1 (by positivity)
  refine ⟨max M₀ (1 / t), hM₀.trans_le (le_max_left _ _), fun M hM E hE N _ hN => ?_⟩
  have hM1 : M₀ ≤ M := (le_max_left _ _).trans hM
  have hM2 : 1 / t ≤ M := (le_max_right _ _).trans hM
  have hM3 : 1 ≤ M := by linarith
  have hM0 : 0 < M := by linarith
  have hh := poissonMass_one_le_height M E
  have hgood := hs M hM1 E hE N hN
  have hτ : 0 < t / scale M E := by
    unfold scale
    have : 0 < height M E := by linarith
    positivity
  refine ⟨?_, poissonMass_integrable M E hτ 0, ?_⟩
  · refine (measure_mono (Set.ofPred_subset_ofPred.mpr fun ω hω hg => hω fun x => ?_)).trans
      (hgood.trans (ENNReal.ofReal_le_ofReal (min_le_left _ _)))
    have h1 := hcomp N M E t ω hM3 ht ht1 hg x
    exact ⟨h1.1, h1.2.trans (mul_le_mul_of_nonneg_right (by linarith) (by linarith))⟩
  · have hN0 : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
    have hN1 : 10 * M ^ 2 ≤ N := by
      rw [hN, compSide]
      push_cast
      have h1 : M ^ 2 ≤ M ^ 200 := pow_le_pow_right₀ hM3 (by norm_num)
      linarith [Nat.le_ceil (M ^ 200)]
    have hNτ : 10 ≤ (N : ℝ) * (t / scale M E) := by
      have h1 : t / M ≤ t / scale M E := by
        rw [scale, div_div_eq_mul_div]
        exact div_le_div_of_nonneg_right (le_mul_of_one_le_right ht.le hh) hM0.le
      have h2 : 10 * M ^ 2 * (t / M) ≤ (N : ℝ) * (t / scale M E) :=
        mul_le_mul hN1 h1 (by positivity) hN0.le
      have h3 : 10 * M ^ 2 * (t / M) = 10 * (M * t) := by
        field_simp
      have h4 : 1 ≤ M * t := by rwa [div_le_iff₀ ht] at hM2
      linarith
    have h3 := poissonMass_mean_le (N := N) M E (a := C₁ * height M E) hτ (by nlinarith) ?_
    · linarith
    · refine (measure_mono (Set.ofPred_subset_ofPred.mpr fun ω hω hg => hω ?_)).trans
        (hgood.trans (ENNReal.ofReal_le_ofReal (min_le_right _ _)))
      have h1 := fun x => (hcomp N M E t ω hM3 ht ht1 hg x).2
      rw [inv_mul_le_iff₀ (by positivity)]
      refine (Finset.sum_le_sum fun x _ => h1 x).trans (le_of_eq ?_)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, ZMod.card, nsmul_eq_mul]
      push_cast
      ring

end Anderson2D
