module

public import AndersonEdge.Warm.EdgeDefs
public import Anderson2D.Flow.Root
public import Anderson2D.Return.TransferSquares
public import Anderson2D.Fourier.Torus
public import Mathlib.Order.Interval.Finset.Box

/-!
# Decay of the resolvent with the slope as a parameter (§§24.1, 25.5, 25.6)
-/

@[expose] public section

open Matrix
open Anderson2D Anderson2D.Flow Anderson2D.Return Anderson2D.Spatial
open scoped Real

noncomputable section

namespace AndersonEdge

variable {l : ℕ} [NeZero l]

/-! ### The form of `4 − A` -/

/-- A sum over the torus does not change under a translation. -/
private lemma sum_shift {M : Type*} [AddCommMonoid M] (e : Site l) (F : Site l → M) :
    ∑ x, F (x + e) = ∑ x, F x :=
  Equiv.sum_comp (Equiv.addRight e) F

/-- A sum against the adjacency as a sum over the bonds in both orientations. -/
private lemma hop_sum (g : Site l → Site l → ℂ) :
    ∑ x, ∑ y, hopping l x y * g x y =
      ∑ x, ((g x (x + (1, 0)) + g (x + (1, 0)) x) + (g x (x + (0, 1)) + g (x + (0, 1)) x)) := by
  have h1 : ∀ e : Site l, ∑ x, g x (x - e) = ∑ x, g (x + e) x := fun e => by
    rw [← sum_shift e fun x => g x (x - e)]
    simp only [add_sub_cancel_right]
  simp only [hopping, Matrix.of_apply, add_mul, ite_mul, one_mul, zero_mul,
    Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true, h1]
  ring

/-- `⟨f, Mf⟩` as a double sum. -/
private lemma form_eq (M : Matrix (Site l) (Site l) ℂ) (f : Site l → ℂ) :
    star f ⬝ᵥ (M *ᵥ f) = ∑ x, ∑ y, M x y * (star (f x) * f y) := by
  simp only [dotProduct, mulVec, Pi.star_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring

/-- `⟨f, f⟩ = ‖f‖²`. -/
private lemma form_one (f : Site l → ℂ) :
    star f ⬝ᵥ f = ((∑ x, ‖f x‖ ^ 2 : ℝ) : ℂ) := by
  simp only [dotProduct, Pi.star_apply, RCLike.star_def, Complex.conj_mul', Complex.ofReal_sum,
    Complex.ofReal_pow]

/-- `⟨f, diag(w)f⟩ = ∑ w_x|f_x|²`. -/
private lemma form_diag (w : Site l → ℂ) (f : Site l → ℂ) :
    star f ⬝ᵥ (diagonal w *ᵥ f) = ∑ x, w x * ((‖f x‖ ^ 2 : ℝ) : ℂ) := by
  simp only [dotProduct, Pi.star_apply, mulVec_diagonal]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Complex.ofReal_pow, ← Complex.conj_mul', RCLike.star_def]
  ring

/-- The form of `4 − A` is the sum of the squared differences over the bonds. -/
private lemma hop_energy (f : Site l → ℂ) :
    star f ⬝ᵥ (((4 : ℂ) • (1 : Matrix (Site l) (Site l) ℂ) - hopping l) *ᵥ f) =
      ((∑ x, (‖f x - f (x + (1, 0))‖ ^ 2 + ‖f x - f (x + (0, 1))‖ ^ 2) : ℝ) : ℂ) := by
  have hN : ∀ e : Site l, ∑ x, star (f (x + e)) * f (x + e) = ∑ x, star (f x) * f x :=
    fun e => sum_shift e fun x => star (f x) * f x
  rw [sub_mulVec, dotProduct_sub, smul_mulVec, one_mulVec, dotProduct_smul, form_eq, hop_sum]
  have hsq : ∀ a b : ℂ, ((‖a - b‖ ^ 2 : ℝ) : ℂ) =
      star a * a + star b * b - (star a * b + star b * a) := fun a b => by
    rw [Complex.ofReal_pow, ← Complex.conj_mul', ← RCLike.star_def, star_sub]
    ring
  simp only [Complex.ofReal_sum, Complex.ofReal_add, hsq, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, hN, dotProduct, Pi.star_apply, smul_eq_mul]
  ring

/-! ### Conjugation by the weight -/

/-- The entries of `e^φMe^{−φ}`. -/
private lemma conj_apply (φ : Site l → ℝ) (M : Matrix (Site l) (Site l) ℂ) (x y : Site l) :
    (diagonal (fun x => ((Real.exp (φ x) : ℝ) : ℂ)) * M *
      diagonal (fun x => ((Real.exp (-φ x) : ℝ) : ℂ))) x y =
      ((Real.exp (φ x - φ y) : ℝ) : ℂ) * M x y := by
  rw [mul_diagonal, diagonal_mul, sub_eq_add_neg, Real.exp_add]
  push_cast
  ring

/-- One bond of `e^φAe^{−φ} − A`, in both orientations. -/
private lemma bond_bound {s q θ : ℝ} (hs : |s| ≤ q) (hq : q ≤ 1) (hθ : 0 < θ) (a b : ℂ) :
    ‖((Real.exp s : ℝ) - 1 : ℂ) * (star a * b) + ((Real.exp (-s) : ℝ) - 1 : ℂ) * (star b * a)‖ ≤
      θ * ‖a - b‖ ^ 2 + q ^ 2 / θ * ‖a‖ ^ 2 + q ^ 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
  have hq0 : 0 ≤ q := (abs_nonneg s).trans hs
  have h1 := Real.abs_exp_sub_one_sub_id_le (hs.trans hq)
  have h2 := Real.abs_exp_sub_one_sub_id_le (x := -s) (by rw [abs_neg]; exact hs.trans hq)
  have hs2 : s ^ 2 ≤ q ^ 2 := sq_le_sq' (by linarith [neg_abs_le s]) ((le_abs_self s).trans hs)
  have e : ((Real.exp s : ℝ) - 1 : ℂ) * (star a * b) +
      ((Real.exp (-s) : ℝ) - 1 : ℂ) * (star b * a) =
      (s : ℂ) * (star a * (b - a)) + (s : ℂ) * (star (a - b) * a) +
      ((Real.exp s - 1 - s : ℝ) : ℂ) * (star a * b) +
      ((Real.exp (-s) - 1 - -s : ℝ) : ℂ) * (star b * a) := by
    rw [star_sub]
    push_cast
    ring
  rw [e]
  have hab : ‖a‖ * ‖b‖ ≤ (‖a‖ ^ 2 + ‖b‖ ^ 2) / 2 := by nlinarith [sq_nonneg (‖a‖ - ‖b‖)]
  have hab0 : 0 ≤ ‖a‖ * ‖b‖ := by positivity
  have ha0 : 0 ≤ ‖a‖ * ‖a - b‖ := by positivity
  have b1 : ‖(s : ℂ) * (star a * (b - a))‖ ≤ q * (‖a‖ * ‖a - b‖) := by
    rw [norm_mul, norm_mul, norm_star, Complex.norm_real, Real.norm_eq_abs, norm_sub_rev b a]
    exact mul_le_mul_of_nonneg_right hs ha0
  have b2 : ‖(s : ℂ) * (star (a - b) * a)‖ ≤ q * (‖a‖ * ‖a - b‖) := by
    rw [norm_mul, norm_mul, norm_star, Complex.norm_real, Real.norm_eq_abs, mul_comm ‖a - b‖]
    exact mul_le_mul_of_nonneg_right hs ha0
  have b3 : ‖((Real.exp s - 1 - s : ℝ) : ℂ) * (star a * b)‖ ≤ q ^ 2 * (‖a‖ * ‖b‖) := by
    rw [norm_mul, norm_mul, norm_star, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (h1.trans hs2) hab0
  have b4 : ‖((Real.exp (-s) - 1 - -s : ℝ) : ℂ) * (star b * a)‖ ≤ q ^ 2 * (‖a‖ * ‖b‖) := by
    rw [norm_mul, norm_mul, norm_star, Complex.norm_real, Real.norm_eq_abs, mul_comm ‖b‖]
    exact mul_le_mul_of_nonneg_right (h2.trans (by rw [neg_sq]; exact hs2)) hab0
  have b5 : 2 * (q * (‖a‖ * ‖a - b‖)) ≤ θ * ‖a - b‖ ^ 2 + q ^ 2 / θ * ‖a‖ ^ 2 := by
    have h := sq_nonneg (θ * ‖a - b‖ - q * ‖a‖)
    have : θ * ‖a - b‖ ^ 2 + q ^ 2 / θ * ‖a‖ ^ 2 - 2 * (q * (‖a‖ * ‖a - b‖)) =
        (θ * ‖a - b‖ - q * ‖a‖) ^ 2 / θ := by
      field_simp
      ring
    have h' := div_nonneg h hθ.le
    linarith
  have b6 := mul_le_mul_of_nonneg_left hab (sq_nonneg q)
  refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans
    (add_le_add (norm_add_le _ _) le_rfl)) le_rfl).trans ?_)
  linarith

omit [NeZero l] in
/-- The two unit steps have length at most one. -/
private lemma step_le (x : Site l) :
    torusDist x (x + (1, 0)) ≤ 1 ∧ torusDist x (x + (0, 1)) ≤ 1 := by
  have h : ∀ a : ZMod l, cyclicDist a (a + 1) ≤ 1 := fun a => by
    refine (min_le_right _ _).trans ?_
    rw [add_sub_cancel_left]
    calc (1 : ZMod l).val = ((1 : ℕ) : ZMod l).val := by rw [Nat.cast_one]
      _ ≤ 1 := by rw [ZMod.val_natCast]; exact Nat.mod_le _ _
  have h0 : ∀ a : ZMod l, cyclicDist a (a + 0) = 0 := fun a => by simp [cyclicDist]
  constructor
  · simp only [torusDist, Prod.fst_add, Prod.snd_add, h0]
    exact max_le (h _) (Nat.zero_le _)
  · simp only [torusDist, Prod.fst_add, Prod.snd_add, h0]
    exact max_le (Nat.zero_le _) (h _)

/-- The bond form of `e^φAe^{−φ} − A`. -/
private lemma hop_conj {q θ : ℝ} (hq : q ≤ 1) (hq0 : 0 ≤ q) (hθ : 0 < θ) (φ : Site l → ℝ)
    (hφ : ∀ x y, |φ x - φ y| ≤ q * torusDist x y) (f : Site l → ℂ) :
    ‖∑ x, ∑ y, hopping l x y * (((Real.exp (φ x - φ y) : ℝ) - 1 : ℂ) * (star (f x) * f y))‖ ≤
      (θ * ∑ x, (‖f x - f (x + (1, 0))‖ ^ 2 + ‖f x - f (x + (0, 1))‖ ^ 2)) +
        (2 * (q ^ 2 / θ) + 4 * q ^ 2) * ∑ x, ‖f x‖ ^ 2 := by
  have hstep : ∀ x y : Site l, torusDist x y ≤ 1 → |φ x - φ y| ≤ q := fun x y h => by
    have h' : (torusDist x y : ℝ) ≤ 1 := by exact_mod_cast h
    exact (hφ x y).trans (by nlinarith)
  have hN : ∀ e : Site l, ∑ x, ‖f (x + e)‖ ^ 2 = ∑ x, ‖f x‖ ^ 2 :=
    fun e => sum_shift e fun x => ‖f x‖ ^ 2
  have hb : ∀ x e : Site l, torusDist x (x + e) ≤ 1 →
      ‖((Real.exp (φ x - φ (x + e)) : ℝ) - 1 : ℂ) * (star (f x) * f (x + e)) +
        ((Real.exp (φ (x + e) - φ x) : ℝ) - 1 : ℂ) * (star (f (x + e)) * f x)‖ ≤
      θ * ‖f x - f (x + e)‖ ^ 2 + q ^ 2 / θ * ‖f x‖ ^ 2 +
        q ^ 2 * (‖f x‖ ^ 2 + ‖f (x + e)‖ ^ 2) := fun x e h => by
    have := bond_bound (hstep _ _ h) hq hθ (f x) (f (x + e))
    rwa [neg_sub] at this
  rw [hop_sum]
  calc _ ≤ ∑ x, ((θ * ‖f x - f (x + (1, 0))‖ ^ 2 + q ^ 2 / θ * ‖f x‖ ^ 2 +
          q ^ 2 * (‖f x‖ ^ 2 + ‖f (x + (1, 0))‖ ^ 2)) +
        (θ * ‖f x - f (x + (0, 1))‖ ^ 2 + q ^ 2 / θ * ‖f x‖ ^ 2 +
          q ^ 2 * (‖f x‖ ^ 2 + ‖f (x + (0, 1))‖ ^ 2))) :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => (norm_add_le _ _).trans
          (add_le_add (hb x _ (step_le x).1) (hb x _ (step_le x).2)))
    _ = _ := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hN]
        ring

/-- `|⟨u, Mv⟩| ≤ t‖u‖‖v‖`. -/
private lemma bil_le {M : Matrix (Site l) (Site l) ℂ} {t : ℝ} (h : OpNormLe M t) (ht : 0 ≤ t)
    (u v : Site l → ℂ) :
    ‖star u ⬝ᵥ (M *ᵥ v)‖ ≤ t * (Real.sqrt (l2sq u) * Real.sqrt (l2sq v)) := by
  refine (transferSquares_cs u _).trans ?_
  calc _ ≤ Real.sqrt (l2sq u) * (t * Real.sqrt (l2sq v)) :=
        mul_le_mul_of_nonneg_left (transferSquares_op_nrm h ht v) (Real.sqrt_nonneg _)
    _ = _ := by ring

/-- `|⟨f, Mf⟩| ≤ t‖f‖²`. -/
private lemma form_le {M : Matrix (Site l) (Site l) ℂ} {t : ℝ} (h : OpNormLe M t) (ht : 0 ≤ t)
    (f : Site l → ℂ) : ‖star f ⬝ᵥ (M *ᵥ f)‖ ≤ t * ∑ x, ‖f x‖ ^ 2 := by
  have h1 := bil_le h ht f f
  rwa [Real.mul_self_sqrt (transferSquares_l2_nonneg f)] at h1

/-- A pointwise bound gives a bound of the norms. -/
private lemma nrm_mono {u v : Site l → ℂ} {t : ℝ} (ht : 0 ≤ t) (h : ∀ x, ‖u x‖ ≤ t * ‖v x‖) :
    Real.sqrt (l2sq u) ≤ t * Real.sqrt (l2sq v) := by
  rw [← Real.sqrt_sq ht, ← Real.sqrt_mul (sq_nonneg t)]
  refine Real.sqrt_le_sqrt ?_
  rw [l2sq, l2sq, Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (h x) 2

/-- The form of `e^φBe^{−φ} − B` when `φ` moves by at most `δ` along the entries of `B`, by the
level sets of `φ` of height `δ`. -/
private lemma range_conj {κ δ : ℝ} (hκ : 0 ≤ κ) (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 4) (φ : Site l → ℝ)
    (B : Matrix (Site l) (Site l) ℂ) (hB : OpNormLe B κ)
    (hφ : ∀ x y, B x y ≠ 0 → |φ x - φ y| ≤ δ) (f : Site l → ℂ) :
    ‖∑ x, ∑ y, B x y * (((Real.exp (φ x - φ y) : ℝ) - 1 : ℂ) * (star (f x) * f y))‖ ≤
      16 * (κ * δ) * ∑ x, ‖f x‖ ^ 2 := by
  classical
  set n : Site l → ℤ := fun x => ⌊φ x / δ⌋ with hn
  set S : Finset ℤ := Finset.univ.image n with hS
  have hlo : ∀ x, (n x : ℝ) * δ ≤ φ x := fun x => by
    have := Int.floor_le (φ x / δ)
    rwa [le_div_iff₀ hδ] at this
  have hhi : ∀ x, φ x < ((n x : ℝ) + 1) * δ := fun x => by
    have := Int.lt_floor_add_one (φ x / δ)
    rwa [div_lt_iff₀ hδ] at this
  have hnear : ∀ x y, B x y ≠ 0 → n y ∈ Finset.Icc (n x - 1) (n x + 1) := fun x y h => by
    have h1 := abs_le.mp (hφ x y h)
    have e1 : φ x / δ - 1 ≤ φ y / δ := by
      rw [div_sub_one hδ.ne']
      exact div_le_div_of_nonneg_right (by linarith) hδ.le
    have e2 : φ y / δ ≤ φ x / δ + 1 := by
      rw [div_add_one hδ.ne']
      exact div_le_div_of_nonneg_right (by linarith) hδ.le
    rw [Finset.mem_Icc]
    constructor
    · rw [← Int.floor_sub_one]
      exact Int.floor_le_floor e1
    · rw [← Int.floor_add_one]
      exact Int.floor_le_floor e2
  set f1 : ℤ → Site l → ℂ := fun m x => if n x = m then f x else 0 with hf1
  set h1 : ℤ → Site l → ℂ :=
    fun m y => if n y ∈ Finset.Icc (m - 1) (m + 1) then f y else 0 with hh1
  set a : ℤ → Site l → ℂ :=
    fun m x => ((Real.exp (φ x - m * δ) - 1 : ℝ) : ℂ) * f1 m x with ha
  set d : ℤ → Site l → ℂ := fun m y => ((Real.exp (m * δ - φ y) : ℝ) : ℂ) * h1 m y with hd
  set d' : ℤ → Site l → ℂ :=
    fun m y => ((Real.exp (m * δ - φ y) - 1 : ℝ) : ℂ) * h1 m y with hd'
  have key : ∑ x, ∑ y, B x y * (((Real.exp (φ x - φ y) : ℝ) - 1 : ℂ) * (star (f x) * f y)) =
      ∑ m ∈ S, (star (a m) ⬝ᵥ (B *ᵥ d m) + star (f1 m) ⬝ᵥ (B *ᵥ d' m)) := by
    have hm : ∀ m, star (a m) ⬝ᵥ (B *ᵥ d m) + star (f1 m) ⬝ᵥ (B *ᵥ d' m) =
        ∑ x, ∑ y, B x y * (((Real.exp (φ x - φ y) : ℝ) - 1 : ℂ) *
          (star (f1 m x) * h1 m y)) := fun m => by
      simp only [dotProduct, mulVec, Pi.star_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      have e : φ x - φ y = (φ x - m * δ) + (m * δ - φ y) := by ring
      have es : star (a m x) = ((Real.exp (φ x - m * δ) - 1 : ℝ) : ℂ) * star (f1 m x) := by
        simp only [ha, star_mul', RCLike.star_def, Complex.conj_ofReal]
      rw [es, e, Real.exp_add]
      simp only [hd, hd']
      push_cast
      ring
    simp only [hm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_eq_single_of_mem (n x) (Finset.mem_image_of_mem n (Finset.mem_univ x))
      (fun m _ hm' => by simp only [hf1, ite_eq_right hm'.symm, star_zero, zero_mul, mul_zero])]
    by_cases hB0 : B x y = 0
    · rw [hB0, zero_mul, zero_mul]
    · simp only [hf1, hh1, ite_true, ite_eq_left (hnear x y hB0)]
  have hterm : ∀ m, ‖star (a m) ⬝ᵥ (B *ᵥ d m) + star (f1 m) ⬝ᵥ (B *ᵥ d' m)‖ ≤
      4 * (κ * δ) * (l2sq (f1 m) + l2sq (h1 m)) := fun m => by
    have ba : Real.sqrt (l2sq (a m)) ≤ 2 * δ * Real.sqrt (l2sq (f1 m)) := by
      refine nrm_mono (by positivity) fun x => ?_
      simp only [ha, hf1]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      split_ifs with h
      · refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        have h2 := hlo x
        have h3 := hhi x
        rw [h] at h2 h3
        have h4 : |φ x - m * δ| ≤ δ := abs_le.mpr ⟨by linarith, by linarith⟩
        exact (Real.abs_exp_sub_one_le (h4.trans (by linarith))).trans (by linarith)
      · simp
    have hsm : ∀ y, n y ∈ Finset.Icc (m - 1) (m + 1) → |m * δ - φ y| ≤ 2 * δ := fun y h => by
      have h2 := hlo y
      have h3 := hhi y
      rw [Finset.mem_Icc] at h
      have h4 : (m : ℝ) - 1 ≤ n y := by exact_mod_cast h.1
      have h5 : (n y : ℝ) ≤ m + 1 := by exact_mod_cast h.2
      exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
    have bd' : Real.sqrt (l2sq (d' m)) ≤ 4 * δ * Real.sqrt (l2sq (h1 m)) := by
      refine nrm_mono (by positivity) fun y => ?_
      simp only [hd', hh1]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      split_ifs with h
      · refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        have h4 := hsm y h
        exact (Real.abs_exp_sub_one_le (h4.trans (by linarith))).trans (by linarith)
      · simp
    have bd : Real.sqrt (l2sq (d m)) ≤ 2 * Real.sqrt (l2sq (h1 m)) := by
      refine nrm_mono (by positivity) fun y => ?_
      simp only [hd, hh1]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      split_ifs with h
      · refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        have h4 := hsm y h
        have h5 := (abs_le.mp (Real.abs_exp_sub_one_le (h4.trans (by linarith)))).2
        linarith
      · simp
    have s1 := Real.sqrt_nonneg (l2sq (f1 m))
    have s2 := Real.sqrt_nonneg (l2sq (h1 m))
    have q1 := Real.sq_sqrt (transferSquares_l2_nonneg (f1 m))
    have q2 := Real.sq_sqrt (transferSquares_l2_nonneg (h1 m))
    have t1 := (bil_le hB hκ (a m) (d m)).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul ba bd (Real.sqrt_nonneg _) (by positivity)) hκ)
    have t2 := (bil_le hB hκ (f1 m) (d' m)).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left bd' s1) hκ)
    have t3 : 8 * (κ * δ) * (Real.sqrt (l2sq (f1 m)) * Real.sqrt (l2sq (h1 m))) ≤
        4 * (κ * δ) * (l2sq (f1 m) + l2sq (h1 m)) := by
      have h6 : 2 * (Real.sqrt (l2sq (f1 m)) * Real.sqrt (l2sq (h1 m))) ≤
          l2sq (f1 m) + l2sq (h1 m) := by
        nlinarith [sq_nonneg (Real.sqrt (l2sq (f1 m)) - Real.sqrt (l2sq (h1 m)))]
      have h7 := mul_le_mul_of_nonneg_left h6 (show 0 ≤ 4 * (κ * δ) by positivity)
      linarith
    refine (norm_add_le _ _).trans ((add_le_add t1 t2).trans (le_trans (le_of_eq ?_) t3))
    ring
  have hs1 : ∑ m ∈ S, l2sq (f1 m) ≤ ∑ x, ‖f x‖ ^ 2 := by
    simp only [l2sq]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun x _ => le_of_eq ?_
    rw [Finset.sum_eq_single_of_mem (n x) (Finset.mem_image_of_mem n (Finset.mem_univ x))
      (fun m _ hm' => by simp [hf1, ite_eq_right hm'.symm])]
    simp only [hf1, ite_true]
  have hs2 : ∑ m ∈ S, l2sq (h1 m) ≤ 3 * ∑ x, ‖f x‖ ^ 2 := by
    simp only [l2sq]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    have e : ∀ m, ‖h1 m x‖ ^ 2 =
        if m ∈ Finset.Icc (n x - 1) (n x + 1) then ‖f x‖ ^ 2 else 0 := fun m => by
      have hiff : n x ∈ Finset.Icc (m - 1) (m + 1) ↔ m ∈ Finset.Icc (n x - 1) (n x + 1) := by
        rw [Finset.mem_Icc, Finset.mem_Icc]
        constructor <;> rintro ⟨_, _⟩ <;> constructor <;> linarith
      simp only [hh1, hiff]
      split_ifs <;> simp
    simp only [e]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have hc : (S.filter fun m => m ∈ Finset.Icc (n x - 1) (n x + 1)).card ≤ 3 := by
      refine (Finset.card_le_card (t := Finset.Icc (n x - 1) (n x + 1))
        fun m hm => (Finset.mem_filter.mp hm).2).trans ?_
      rw [Int.card_Icc]
      omega
    exact_mod_cast hc
  rw [key]
  calc _ ≤ ∑ m ∈ S, 4 * (κ * δ) * (l2sq (f1 m) + l2sq (h1 m)) :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => hterm m)
    _ = 4 * (κ * δ) * ((∑ m ∈ S, l2sq (f1 m)) + ∑ m ∈ S, l2sq (h1 m)) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib]
    _ ≤ 4 * (κ * δ) * ((∑ x, ‖f x‖ ^ 2) + 3 * ∑ x, ‖f x‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (add_le_add hs1 hs2) (by positivity)
    _ = _ := by ring

/-! ### The coercive bounds -/

/-- The two bounds behind the conjugated inverse, with `w = |⟨z, e^φPe^{−φ}z⟩|`:
`a‖z‖² ≤ 4w` and `⟨z, (4 − A)z⟩ ≤ 4w + 28κ‖z‖²`. -/
private lemma core_bounds {κ a q ϱ E : ℝ} (ha : 0 < a) (haκ : a ≤ κ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (h1 : q * Real.sqrt κ ≤ 1 / 100 * a) (h2 : q * ϱ * κ ≤ 1 / 100 * a)
    (hE : 4 - κ ≤ E) (hE4 : E ≤ 4) {Z₁ Z₂ : Site l → ℝ} {B : Matrix (Site l) (Site l) ℂ}
    (hZ₁ : PotForm κ Z₁) (hZ₂ : PotForm κ Z₂) (hBs : RealSym B) (hB : OpNormLe B κ)
    (hBr : ∀ x z, ϱ < (torusDist x z : ℝ) → B x z = 0) {ζ : Site l → ℂ}
    (hre : ∀ x, |(ζ x).re| ≤ κ) (him : ∀ x, a ≤ (ζ x).im) {φ : Site l → ℝ}
    (hφ : ∀ x y, |φ x - φ y| ≤ q * torusDist x y) (z : Site l → ℂ) :
    a * ∑ x, ‖z x‖ ^ 2 ≤ 4 * ‖star z ⬝ᵥ ((diagonal (fun x => ((Real.exp (φ x) : ℝ) : ℂ)) *
      fieldPencil (respHam (fun x => Z₁ x + Z₂ x) + B) E 1 ζ *
      diagonal (fun x => ((Real.exp (-φ x) : ℝ) : ℂ))) *ᵥ z)‖ ∧
    ∑ x, (‖z x - z (x + (1, 0))‖ ^ 2 + ‖z x - z (x + (0, 1))‖ ^ 2) ≤
      4 * ‖star z ⬝ᵥ ((diagonal (fun x => ((Real.exp (φ x) : ℝ) : ℂ)) *
        fieldPencil (respHam (fun x => Z₁ x + Z₂ x) + B) E 1 ζ *
        diagonal (fun x => ((Real.exp (-φ x) : ℝ) : ℂ))) *ᵥ z)‖ + 28 * κ * ∑ x, ‖z x‖ ^ 2 := by
  have hκ : 0 < κ := ha.trans_le haκ
  set P := fieldPencil (respHam (fun x => Z₁ x + Z₂ x) + B) E 1 ζ with hP
  set w := ‖star z ⬝ᵥ ((diagonal (fun x => ((Real.exp (φ x) : ℝ) : ℂ)) * P *
      diagonal (fun x => ((Real.exp (-φ x) : ℝ) : ℂ))) *ᵥ z)‖ with hw
  set N := ∑ x, ‖z x‖ ^ 2 with hN
  set En := ∑ x, (‖z x - z (x + (1, 0))‖ ^ 2 + ‖z x - z (x + (0, 1))‖ ^ 2) with hEn
  have hN0 : 0 ≤ N := Finset.sum_nonneg fun x _ => sq_nonneg _
  have hEn0 : 0 ≤ En := Finset.sum_nonneg fun x _ => by positivity
  set XA := ∑ x, ∑ y, hopping l x y *
    (((Real.exp (φ x - φ y) : ℝ) - 1 : ℂ) * (star (z x) * z y)) with hXA
  set XB := ∑ x, ∑ y, B x y *
    (((Real.exp (φ x - φ y) : ℝ) - 1 : ℂ) * (star (z x) * z y)) with hXB
  have hsplit : star z ⬝ᵥ ((diagonal (fun x => ((Real.exp (φ x) : ℝ) : ℂ)) * P *
      diagonal (fun x => ((Real.exp (-φ x) : ℝ) : ℂ))) *ᵥ z) =
      star z ⬝ᵥ (P *ᵥ z) + XA + XB := by
    rw [form_eq, form_eq, hXA, hXB, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [conj_apply]
    by_cases hxy : x = y
    · subst hxy
      simp
    · have : P x y = hopping l x y + B x y := by
        simp [hP, fieldPencil, respHam, hxy]
      rw [this]
      ring
  have hplain : star z ⬝ᵥ (P *ᵥ z) = -((En : ℝ) : ℂ) + ((∑ x, Z₁ x * ‖z x‖ ^ 2 : ℝ) : ℂ) +
      ((∑ x, Z₂ x * ‖z x‖ ^ 2 : ℝ) : ℂ) + star z ⬝ᵥ (B *ᵥ z) + (((4 - E) * N : ℝ) : ℂ) -
      ∑ x, ζ x * ((‖z x‖ ^ 2 : ℝ) : ℂ) := by
    have e : P = -((4 : ℂ) • (1 : Matrix (Site l) (Site l) ℂ) - hopping l) +
        diagonal (fun x => ((Z₁ x : ℝ) : ℂ)) + diagonal (fun x => ((Z₂ x : ℝ) : ℂ)) + B +
        ((4 - E : ℝ) : ℂ) • (1 : Matrix (Site l) (Site l) ℂ) - diagonal ζ := by
      have : diagonal (fun x => ((Z₁ x + Z₂ x : ℝ) : ℂ)) =
          diagonal (fun x => ((Z₁ x : ℝ) : ℂ)) + diagonal (fun x => ((Z₂ x : ℝ) : ℂ)) := by
        rw [diagonal_add]
        simp only [Complex.ofReal_add]
      rw [hP, fieldPencil, respHam, this, Complex.ofReal_one, one_smul, Complex.ofReal_sub,
        sub_smul, Complex.ofReal_ofNat]
      abel
    rw [e, sub_mulVec, add_mulVec, add_mulVec, add_mulVec, add_mulVec, neg_mulVec, dotProduct_sub,
      dotProduct_add, dotProduct_add, dotProduct_add, dotProduct_add, dotProduct_neg, hop_energy,
      form_diag, form_diag, form_diag, smul_mulVec, one_mulVec, dotProduct_smul, form_one]
    push_cast
    simp only [smul_eq_mul, hEn, hN]
    push_cast
    ring
  have hen : (star z ⬝ᵥ (((4 : ℂ) • (1 : Matrix (Site l) (Site l) ℂ) - hopping l) *ᵥ z)).re =
      En := by
    rw [hop_energy, Complex.ofReal_re]
  have p1 := abs_le.mp (hZ₁ z)
  have p2 := abs_le.mp (hZ₂ z)
  rw [hen] at p1 p2
  have hBn := form_le hB hκ.le z
  have hBim : (star z ⬝ᵥ (B *ᵥ z)).im = 0 := hBs.1.im_star_dotProduct_mulVec_self z
  have hBre := abs_le.mp ((Complex.abs_re_le_norm _).trans hBn)
  have hζre : |∑ x, (ζ x).re * ‖z x‖ ^ 2| ≤ κ * N := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [hN, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [abs_mul, abs_of_nonneg (sq_nonneg ‖z x‖)]
    exact mul_le_mul_of_nonneg_right (hre x) (sq_nonneg _)
  have hζim : a * N ≤ ∑ x, (ζ x).im * ‖z x‖ ^ 2 := by
    rw [hN, Finset.mul_sum]
    exact Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (him x) (sq_nonneg _)
  have hEN : (4 - E) * N ≤ κ * N := mul_le_mul_of_nonneg_right (by linarith) hN0
  have hEN0 : 0 ≤ (4 - E) * N := mul_nonneg (by linarith) hN0
  have hI : (star z ⬝ᵥ (P *ᵥ z)).im = -∑ x, (ζ x).im * ‖z x‖ ^ 2 := by
    rw [hplain]
    simp only [Complex.sub_im, Complex.add_im, Complex.neg_im, Complex.ofReal_im, hBim,
      Complex.im_sum, Complex.im_mul_ofReal]
    ring
  have hR : (star z ⬝ᵥ (P *ᵥ z)).re = -En + (∑ x, Z₁ x * ‖z x‖ ^ 2) + (∑ x, Z₂ x * ‖z x‖ ^ 2) +
      (star z ⬝ᵥ (B *ᵥ z)).re + (4 - E) * N - ∑ x, (ζ x).re * ‖z x‖ ^ 2 := by
    rw [hplain]
    simp only [Complex.sub_re, Complex.add_re, Complex.neg_re, Complex.ofReal_re,
      Complex.re_sum, Complex.re_mul_ofReal]
  set v := ‖star z ⬝ᵥ (P *ᵥ z)‖ with hv
  have v1 : a * N ≤ v := by
    have := (abs_le.mp (Complex.abs_im_le_norm (star z ⬝ᵥ (P *ᵥ z)))).1
    rw [hI] at this
    linarith
  have v2 : En / 2 ≤ v + 5 * κ * N := by
    have := (abs_le.mp (Complex.abs_re_le_norm (star z ⬝ᵥ (P *ᵥ z)))).1
    rw [hR] at this
    have h3 := abs_le.mp hζre
    linarith [p1.2, p2.2, hBre.2, h3.1]
  have hvw : v ≤ w + ‖XA‖ + ‖XB‖ := by
    have e : star z ⬝ᵥ (P *ᵥ z) = star z ⬝ᵥ ((diagonal (fun x => ((Real.exp (φ x) : ℝ) : ℂ)) *
        P * diagonal (fun x => ((Real.exp (-φ x) : ℝ) : ℂ))) *ᵥ z) - XA - XB := by
      rw [hsplit]
      ring
    rw [hv, e]
    exact (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
  have hq2 : q ^ 2 * κ ≤ (1 / 100 * a) ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) h1 2
    rwa [mul_pow, Real.sq_sqrt hκ.le] at this
  have hXBn : ‖XB‖ ≤ 16 / 100 * a * N := by
    have hδ : 0 < a / (100 * κ) := by positivity
    have hδ1 : a / (100 * κ) ≤ 1 / 4 := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    have := range_conj hκ.le hδ hδ1 φ B hB (fun x y h => by
      have hd : (torusDist x y : ℝ) ≤ ϱ := not_lt.mp fun h' => h (hBr x y h')
      refine (hφ x y).trans ((mul_le_mul_of_nonneg_left hd hq0).trans ?_)
      rw [le_div_iff₀ (by positivity)]
      linarith) z
    have e : κ * (a / (100 * κ)) = a / 100 := by field_simp
    rw [e] at this
    exact this.trans (le_of_eq (by ring))
  have hqa : q ^ 2 ≤ a / 10000 := by
    have h3 : q ^ 2 * κ ≤ a / 10000 * κ := hq2.trans (by nlinarith)
    exact le_of_mul_le_mul_right h3 hκ
  have hE1 : En ≤ 4 * w + 28 * κ * N := by
    have h3 := hop_conj hq1 hq0 (show (0 : ℝ) < 1 / 4 by norm_num) φ hφ z
    have h4 : (2 * (q ^ 2 / (1 / 4)) + 4 * q ^ 2) * N ≤ κ * N :=
      mul_le_mul_of_nonneg_right (by linarith) hN0
    have h5 : 16 / 100 * a * N ≤ κ * N := mul_le_mul_of_nonneg_right (by linarith) hN0
    linarith
  refine ⟨?_, hE1⟩
  have hθ : 0 < a / (100 * κ) := by positivity
  have h3 := hop_conj hq1 hq0 hθ φ hφ z
  have h4 : a / (100 * κ) * En ≤ w + 28 / 100 * a * N := by
    have h5 := mul_le_mul_of_nonneg_left hE1 hθ.le
    have h6 : a / (100 * κ) * (4 * w) ≤ w := by
      have : a / (100 * κ) ≤ 1 / 4 := by
        rw [div_le_iff₀ (by positivity)]
        linarith
      nlinarith [norm_nonneg (star z ⬝ᵥ ((diagonal (fun x => ((Real.exp (φ x) : ℝ) : ℂ)) * P *
        diagonal (fun x => ((Real.exp (-φ x) : ℝ) : ℂ))) *ᵥ z))]
    have h7 : a / (100 * κ) * (28 * κ * N) = 28 / 100 * a * N := by field_simp
    linarith
  have h5 : (2 * (q ^ 2 / (a / (100 * κ))) + 4 * q ^ 2) * N ≤ 3 / 100 * a * N := by
    refine mul_le_mul_of_nonneg_right ?_ hN0
    have : q ^ 2 / (a / (100 * κ)) ≤ a / 100 := by
      rw [div_le_iff₀ hθ]
      have : a / 100 * (a / (100 * κ)) = (1 / 100 * a) ^ 2 / κ := by field_simp
      rw [this, le_div_iff₀ hκ]
      exact hq2
    linarith
  have haN : 0 ≤ a * N := by positivity
  linarith

/-! ### The point bound by the Green function of `4 − A + κ` -/

/-- The character is symmetric in the frequency and the site. -/
private lemma phase_comm (k x : Site l) : Fourier.phase l k x = Fourier.phase l x k := by
  simp only [Fourier.phase, mul_comm]

/-- The character is multiplicative in the site. -/
private lemma phase_add (k x y : Site l) :
    Fourier.phase l k (x + y) = Fourier.phase l k x * Fourier.phase l k y := by
  simp only [Fourier.phase, Prod.fst_add, Prod.snd_add, mul_add, AddChar.map_add_eq_mul]
  ring

/-- Fourier inversion on the torus. -/
private lemma fourier_inv (f : Site l → ℂ) (b : Site l) :
    ((l : ℂ) ^ 2)⁻¹ * ∑ k : Site l, Fourier.phase l k (0 - b) *
      ∑ c, Fourier.phase l k c * f c = f b := by
  have hL : (l : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr (NeZero.ne l))
  have e : ∑ k : Site l, Fourier.phase l k (0 - b) * ∑ c, Fourier.phase l k c * f c =
      ∑ c, (∑ k, Fourier.phase l (c - b) k) * f c := by
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun k _ => ?_
    rw [← mul_assoc, ← phase_add, phase_comm (c - b)]
    congr 2
    abel
  rw [e]
  simp only [Fourier.phase_sum, sub_eq_zero, ite_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  rw [inv_mul_cancel_left₀ hL]

/-- Parseval on the torus. -/
private lemma fourier_norm (f : Site l → ℂ) :
    ∑ b, ‖f b‖ ^ 2 = ((l : ℝ) ^ 2)⁻¹ * ∑ k : Site l, ‖∑ c, Fourier.phase l k c * f c‖ ^ 2 := by
  rw [← Fourier.sum_norm_sq_fourier (fun k => ∑ c, Fourier.phase l k c * f c) 0]
  simp only [fourier_inv]

/-- Parseval for a difference along a step. -/
private lemma fourier_step (f : Site l → ℂ) (e : Site l) :
    ∑ b, ‖f b - f (b + e)‖ ^ 2 = ((l : ℝ) ^ 2)⁻¹ * ∑ k : Site l,
      ‖1 - Fourier.phase l k (-e)‖ ^ 2 * ‖∑ c, Fourier.phase l k c * f c‖ ^ 2 := by
  rw [fourier_norm fun b => f b - f (b + e)]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← mul_pow, ← norm_mul]
  congr 2
  have h : ∑ c, Fourier.phase l k c * f (c + e) =
      Fourier.phase l k (-e) * ∑ c, Fourier.phase l k c * f c := by
    rw [← sum_shift e fun c => Fourier.phase l k c * f c, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← mul_assoc, ← phase_add]
    congr 2
    abel
  simp only [mul_sub, Finset.sum_sub_distrib, h]
  ring

/-- `|1 − e^{−2πij/l}|² ≥ 16j²/l²` for the least residue `j`. -/
private lemma char_gap (a : ZMod l) :
    16 * (a.valMinAbs.natAbs : ℝ) ^ 2 / (l : ℝ) ^ 2 ≤ ‖1 - (ZMod.stdAddChar (-a) : ℂ)‖ ^ 2 := by
  have hl : (0 : ℝ) < l := Nat.cast_pos.mpr (NeZero.pos l)
  set j : ℤ := a.valMinAbs with hj
  have ea : -a = ((-j : ℤ) : ZMod l) := by
    rw [Int.cast_neg, hj, ZMod.coe_valMinAbs]
  have hjl : |(j : ℝ)| ≤ l / 2 := by
    have h := ZMod.natAbs_valMinAbs_le a
    have h' : 2 * j.natAbs ≤ l := by omega
    have h2 : (2 : ℝ) * (j.natAbs : ℝ) ≤ l := by exact_mod_cast h'
    rw [Nat.cast_natAbs, Int.cast_abs] at h2
    linarith
  set θ : ℝ := π * j / l with hθ
  have hθ1 : |θ| = π * |(j : ℝ)| / l := by
    rw [hθ, abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos hl]
  have hθ2 : |θ| ≤ π / 2 := by
    rw [hθ1, div_le_iff₀ hl]
    nlinarith [Real.pi_pos]
  have hs := Real.mul_abs_le_abs_sin hθ2
  have hn : ‖1 - (ZMod.stdAddChar (-a) : ℂ)‖ = 2 * |Real.sin θ| := by
    have e2 : 2 * (π : ℂ) * Complex.I * ((-j : ℤ) : ℂ) / l =
        Complex.I * ((-(2 * θ) : ℝ) : ℂ) := by
      rw [hθ]
      push_cast
      ring
    rw [ea, ZMod.stdAddChar_coe, e2, norm_sub_rev, Complex.norm_exp_I_mul_ofReal_sub_one,
      norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_two]
    congr 1
    rw [show -(2 * θ) / 2 = -θ by ring, Real.sin_neg, abs_neg]
  have h3 : 4 * (j.natAbs : ℝ) / l ≤ 2 * |Real.sin θ| := by
    have e3 : 2 / π * |θ| = 2 * |(j : ℝ)| / l := by
      rw [hθ1]
      field_simp
    rw [e3] at hs
    rw [Nat.cast_natAbs, Int.cast_abs]
    calc 4 * |(j : ℝ)| / l = 2 * (2 * |(j : ℝ)| / l) := by ring
      _ ≤ _ := by linarith
  rw [hn]
  calc _ = (4 * (j.natAbs : ℝ) / l) ^ 2 := by ring
    _ ≤ _ := pow_le_pow_left₀ (by positivity) h3 2

/-- The frequencies whose largest least residue is `m`, `m ≥ 1`, are at most `8m`. -/
private lemma shell_card {m : ℕ} (hm : m ≠ 0) :
    (Finset.univ.filter fun k : Site l =>
      max k.1.valMinAbs.natAbs k.2.valMinAbs.natAbs = m).card ≤ 8 * m := by
  rw [← Int.card_box hm]
  refine Finset.card_le_card_of_injOn (fun k => (k.1.valMinAbs, k.2.valMinAbs))
    (fun k hk => ?_) (fun k _ k' _ h => ?_)
  · exact Int.mem_box.mpr (Finset.mem_filter.mp hk).2
  · have h' := Prod.ext_iff.mp h
    exact Prod.ext (ZMod.injective_valMinAbs h'.1) (ZMod.injective_valMinAbs h'.2)

/-- One shell against a difference of logarithms. -/
private lemma shell_log {A : ℝ} (hA : 0 < A) (m : ℕ) :
    8 * ((m : ℝ) + 1) / (A + 16 * ((m : ℝ) + 1) ^ 2) ≤
      (Real.log (A + 16 * ((m : ℝ) + 1) ^ 2) - Real.log (A + 16 * (m : ℝ) ^ 2)) / 2 := by
  have h1 : 0 < A + 16 * ((m : ℝ) + 1) ^ 2 := by positivity
  have h2 : 0 < A + 16 * (m : ℝ) ^ 2 := by positivity
  have h3 := Real.one_sub_inv_le_log_of_pos (div_pos h1 h2)
  rw [Real.log_div h1.ne' h2.ne', inv_div] at h3
  refine le_trans ?_ (div_le_div_of_nonneg_right h3 (by norm_num))
  rw [one_sub_div h1.ne', div_div, div_le_div_iff₀ h1 (by positivity)]
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have h5 : 8 * ((m : ℝ) + 1) * 2 ≤
      A + 16 * ((m : ℝ) + 1) ^ 2 - (A + 16 * (m : ℝ) ^ 2) := by nlinarith
  calc _ = (8 * ((m : ℝ) + 1) * 2) * (A + 16 * ((m : ℝ) + 1) ^ 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h5 h1.le

/-- The Green function of `4 − A + κ` at one point is at most `1 + |log κ| + 1/(l²κ)`; its
denominators are not zero. -/
private lemma green_le {κ : ℝ} (hκ : 0 < κ) :
    (∀ k : Site l, κ + (‖1 - Fourier.phase l k (-(1, 0))‖ ^ 2 +
      ‖1 - Fourier.phase l k (-(0, 1))‖ ^ 2) ≠ 0) ∧
    ((l : ℝ) ^ 2)⁻¹ * ∑ k : Site l, (κ + (‖1 - Fourier.phase l k (-(1, 0))‖ ^ 2 +
      ‖1 - Fourier.phase l k (-(0, 1))‖ ^ 2))⁻¹ ≤
      1 + |Real.log κ| + 1 / ((l : ℝ) ^ 2 * κ) := by
  refine ⟨fun k => (by positivity : 0 < κ + (‖1 - Fourier.phase l k (-(1, 0))‖ ^ 2 +
    ‖1 - Fourier.phase l k (-(0, 1))‖ ^ 2)).ne', ?_⟩
  classical
  have hl : (0 : ℝ) < l := Nat.cast_pos.mpr (NeZero.pos l)
  have hl2 : (0 : ℝ) < (l : ℝ) ^ 2 := by positivity
  set A : ℝ := (l : ℝ) ^ 2 * κ with hA
  have hA0 : 0 < A := by positivity
  set r : Site l → ℕ := fun k => max k.1.valMinAbs.natAbs k.2.valMinAbs.natAbs with hr
  have hterm : ∀ k : Site l, ((l : ℝ) ^ 2)⁻¹ * (κ + (‖1 - Fourier.phase l k (-(1, 0))‖ ^ 2 +
      ‖1 - Fourier.phase l k (-(0, 1))‖ ^ 2))⁻¹ ≤ (A + 16 * (r k : ℝ) ^ 2)⁻¹ := fun k => by
    have e1 : Fourier.phase l k (-(1, 0)) = ZMod.stdAddChar (-k.1) := by
      simp [Fourier.phase]
    have e2 : Fourier.phase l k (-(0, 1)) = ZMod.stdAddChar (-k.2) := by
      simp [Fourier.phase]
    have g1 := char_gap k.1
    have g2 := char_gap k.2
    rw [← mul_inv]
    refine inv_anti₀ (by positivity) ?_
    rw [e1, e2, hA, mul_add]
    refine add_le_add le_rfl ?_
    have g3 : 16 * (r k : ℝ) ^ 2 / (l : ℝ) ^ 2 ≤ ‖1 - (ZMod.stdAddChar (-k.1) : ℂ)‖ ^ 2 +
        ‖1 - (ZMod.stdAddChar (-k.2) : ℂ)‖ ^ 2 := by
      rcases max_choice k.1.valMinAbs.natAbs k.2.valMinAbs.natAbs with h | h
      · rw [hr]
        simp only [h]
        linarith [sq_nonneg ‖1 - (ZMod.stdAddChar (-k.2) : ℂ)‖]
      · rw [hr]
        simp only [h]
        linarith [sq_nonneg ‖1 - (ZMod.stdAddChar (-k.1) : ℂ)‖]
    rw [div_le_iff₀ hl2] at g3
    linarith
  have hrl : ∀ k, r k ∈ Finset.range (l / 2 + 1) := fun k =>
    Finset.mem_range.mpr (Nat.lt_succ_of_le
      (max_le (ZMod.natAbs_valMinAbs_le _) (ZMod.natAbs_valMinAbs_le _)))
  have hsum : ∑ k : Site l, (A + 16 * (r k : ℝ) ^ 2)⁻¹ ≤
      1 / A + ∑ m ∈ Finset.range (l / 2),
        8 * ((m : ℝ) + 1) / (A + 16 * ((m : ℝ) + 1) ^ 2) := by
    rw [← Finset.sum_fiberwise_of_maps_to (fun k _ => hrl k), Finset.sum_range_succ', add_comm]
    refine add_le_add ?_ (Finset.sum_le_sum fun m _ => ?_)
    · have h0 : (Finset.univ.filter fun k : Site l => r k = 0) ⊆ {0} := fun k hk => by
        have h1 := (Finset.mem_filter.mp hk).2
        have h2 : k.1.valMinAbs.natAbs = 0 := Nat.le_zero.mp (h1 ▸ le_max_left _ _)
        have h3 : k.2.valMinAbs.natAbs = 0 := Nat.le_zero.mp (h1 ▸ le_max_right _ _)
        rw [Int.natAbs_eq_zero, ZMod.valMinAbs_eq_zero] at h2 h3
        exact Finset.mem_singleton.mpr (Prod.ext h2 h3)
      refine (Finset.sum_le_sum_of_subset_of_nonneg h0 fun k _ _ => by positivity).trans ?_
      rw [Finset.sum_singleton, one_div]
      exact inv_anti₀ hA0 (by linarith [sq_nonneg (r 0 : ℝ)])
    · rw [Finset.sum_congr rfl fun k hk => by rw [(Finset.mem_filter.mp hk).2],
        Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
      push_cast
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      exact_mod_cast shell_card (l := l) (Nat.succ_ne_zero m)
  have htel : ∑ m ∈ Finset.range (l / 2), 8 * ((m : ℝ) + 1) / (A + 16 * ((m : ℝ) + 1) ^ 2) ≤
      (Real.log (A + 16 * ((l / 2 : ℕ) : ℝ) ^ 2) - Real.log A) / 2 := by
    refine (Finset.sum_le_sum fun m _ => shell_log hA0 m).trans (le_of_eq ?_)
    rw [← Finset.sum_div]
    have := Finset.sum_range_sub (fun m : ℕ => Real.log (A + 16 * (m : ℝ) ^ 2)) (l / 2)
    push_cast at this ⊢
    rw [this]
    norm_num
  have hlog : (Real.log (A + 16 * ((l / 2 : ℕ) : ℝ) ^ 2) - Real.log A) / 2 ≤
      1 + |Real.log κ| := by
    have h1 : ((l / 2 : ℕ) : ℝ) ≤ l / 2 := Nat.cast_div_le
    have h2 : ((l / 2 : ℕ) : ℝ) ^ 2 ≤ (l / 2) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) h1 2
    have h3 : A + 16 * ((l / 2 : ℕ) : ℝ) ^ 2 ≤ A * (1 + 4 / κ) := by
      have : A * (1 + 4 / κ) = A + 4 * (l : ℝ) ^ 2 := by
        rw [hA]
        field_simp
      rw [this]
      linarith
    have h4 := Real.log_le_log (by positivity) h3
    rw [Real.log_mul hA0.ne' (by positivity)] at h4
    have h5 : 1 + 4 / κ ≤ 5 * Real.exp |Real.log κ| := by
      have a1 : 1 ≤ Real.exp |Real.log κ| := Real.one_le_exp (abs_nonneg _)
      have a2 : 1 / κ ≤ Real.exp |Real.log κ| := by
        rw [one_div, ← Real.exp_log (inv_pos.mpr hκ), Real.log_inv]
        exact Real.exp_le_exp.mpr (neg_le_abs _)
      have : 4 / κ = 4 * (1 / κ) := by ring
      linarith
    have h6 := Real.log_le_log (by positivity) h5
    rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp] at h6
    have h7 : Real.log 5 ≤ 2 := by
      rw [Real.log_le_iff_le_exp (by norm_num)]
      have h8 : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      calc (5 : ℝ) ≤ 2.7 * 2.7 := by norm_num
        _ ≤ Real.exp 1 * Real.exp 1 := mul_le_mul h8 h8 (by norm_num) (Real.exp_pos _).le
        _ = Real.exp 2 := by rw [← Real.exp_add]; norm_num
    linarith [abs_nonneg (Real.log κ)]
  rw [Finset.mul_sum]
  calc _ ≤ ∑ k : Site l, (A + 16 * (r k : ℝ) ^ 2)⁻¹ := Finset.sum_le_sum fun k _ => hterm k
    _ ≤ _ := by linarith

/-- `|f_x|² ≤ (1 + |log κ| + 1/(l²κ))(⟨f, (4 − A)f⟩ + κ‖f‖²)`. -/
private lemma point_le {κ : ℝ} (hκ : 0 < κ) (f : Site l → ℂ) (x : Site l) :
    ‖f x‖ ^ 2 ≤ (1 + |Real.log κ| + 1 / ((l : ℝ) ^ 2 * κ)) *
      ((∑ y, (‖f y - f (y + (1, 0))‖ ^ 2 + ‖f y - f (y + (0, 1))‖ ^ 2)) +
        κ * ∑ y, ‖f y‖ ^ 2) := by
  have hl : (0 : ℝ) < l := Nat.cast_pos.mpr (NeZero.pos l)
  have hl2 : (0 : ℝ) < (l : ℝ) ^ 2 := by positivity
  set g : Site l → ℂ := fun k => ∑ c, Fourier.phase l k c * f c with hg
  set μ : Site l → ℝ := fun k => κ + (‖1 - Fourier.phase l k (-(1, 0))‖ ^ 2 +
    ‖1 - Fourier.phase l k (-(0, 1))‖ ^ 2) with hμ
  have hμ0 : ∀ k, 0 < μ k := fun k => by positivity
  have hE : (∑ y, (‖f y - f (y + (1, 0))‖ ^ 2 + ‖f y - f (y + (0, 1))‖ ^ 2)) +
      κ * ∑ y, ‖f y‖ ^ 2 = ((l : ℝ) ^ 2)⁻¹ * ∑ k, μ k * ‖g k‖ ^ 2 := by
    rw [Finset.sum_add_distrib, fourier_step, fourier_step, fourier_norm f]
    simp only [hμ, add_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  have hphase : ∀ k y : Site l, ‖Fourier.phase l k y‖ = 1 := fun k y => by
    simp only [Fourier.phase, norm_mul, AddChar.norm_apply, mul_one]
  have h1 : ‖f x‖ ≤ ((l : ℝ) ^ 2)⁻¹ * ∑ k, ‖g k‖ := by
    rw [← fourier_inv f x, norm_mul, norm_inv, norm_pow, Complex.norm_natCast]
    refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (le_of_eq ?_)) (by positivity)
    exact Finset.sum_congr rfl fun k _ => by rw [norm_mul, hphase, one_mul]
  have h2 : (∑ k, ‖g k‖) ^ 2 ≤ (∑ k, (μ k)⁻¹) * ∑ k, μ k * ‖g k‖ ^ 2 := by
    refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
      (fun k _ => (inv_pos.mpr (hμ0 k)).le) (fun k _ => mul_nonneg (hμ0 k).le (sq_nonneg _))
      fun k _ => le_of_eq ?_
    rw [inv_mul_cancel_left₀ (hμ0 k).ne']
  have hW : 0 ≤ ∑ k, μ k * ‖g k‖ ^ 2 :=
    Finset.sum_nonneg fun k _ => mul_nonneg (hμ0 k).le (sq_nonneg _)
  rw [hE]
  calc ‖f x‖ ^ 2 ≤ (((l : ℝ) ^ 2)⁻¹ * ∑ k, ‖g k‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ = (((l : ℝ) ^ 2)⁻¹) ^ 2 * (∑ k, ‖g k‖) ^ 2 := mul_pow _ _ _
    _ ≤ (((l : ℝ) ^ 2)⁻¹) ^ 2 * ((∑ k, (μ k)⁻¹) * ∑ k, μ k * ‖g k‖ ^ 2) :=
        mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
    _ = (((l : ℝ) ^ 2)⁻¹ * ∑ k, (μ k)⁻¹) * (((l : ℝ) ^ 2)⁻¹ * ∑ k, μ k * ‖g k‖ ^ 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (green_le hκ).2 (by positivity)

/-! ### Columns of the inverse -/

/-- A matrix with trivial kernel is invertible. -/
private lemma det_unit {P : Matrix (Site l) (Site l) ℂ} (h : ∀ z, P *ᵥ z = 0 → z = 0) :
    IsUnit P.det := by
  rw [← isUnit_iff_isUnit_det, ← mulVec_injective_iff_isUnit]
  intro u v huv
  refine sub_eq_zero.mp (h _ ?_)
  rw [mulVec_sub]
  exact sub_eq_zero.mpr huv

/-- The weight `q|· − y|` has slope `q`. -/
private lemma weight_slope {q : ℝ} (hq : 0 ≤ q) (y : Site l) :
    ∀ x x' : Site l, |q * torusDist x y - q * torusDist x' y| ≤ q * torusDist x x' :=
  fun x x' => by
    rw [← mul_sub, abs_mul, abs_of_nonneg hq]
    exact mul_le_mul_of_nonneg_left (transferSquares_dist_lipschitz x x' y) hq

/-- The unit vector has norm one. -/
private lemma single_sum (y : Site l) :
    ∑ x, ‖(Pi.single y 1 : Site l → ℂ) x‖ ^ 2 = 1 := by
  rw [Finset.sum_eq_single y (fun b _ hb => by simp [hb]) (by simp)]
  simp

/-- The weighted column `z_x = e^{q|x−y|}P⁻¹(x, y)` solves the conjugated equation with the unit
vector at `y` on the right. -/
private lemma column_weight {P : Matrix (Site l) (Site l) ℂ} (hP : IsUnit P.det) (q : ℝ)
    (y : Site l) : ∃ z : Site l → ℂ,
      (diagonal (fun x => ((Real.exp (q * torusDist x y) : ℝ) : ℂ)) * P *
        diagonal (fun x => ((Real.exp (-(q * torusDist x y)) : ℝ) : ℂ))) *ᵥ z = Pi.single y 1 ∧
      ∀ x, ‖P⁻¹ x y‖ = ‖z x‖ * Real.exp (-(q * torusDist x y)) := by
  refine ⟨fun x => ((Real.exp (q * torusDist x y) : ℝ) : ℂ) * P⁻¹ x y, ?_, fun x => ?_⟩
  · have e : diagonal (fun x => ((Real.exp (-(q * torusDist x y)) : ℝ) : ℂ)) *ᵥ
        (fun x => ((Real.exp (q * torusDist x y) : ℝ) : ℂ) * P⁻¹ x y) =
        P⁻¹ *ᵥ Pi.single y 1 := by
      funext x
      rw [mulVec_diagonal, mulVec_single_one, ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add,
        neg_add_cancel, Real.exp_zero, Complex.ofReal_one, one_mul]
      rfl
    rw [← mulVec_mulVec, e, ← mulVec_mulVec, mulVec_mulVec _ P, mul_nonsing_inv _ hP, one_mulVec]
    funext x
    rw [mulVec_diagonal]
    by_cases h : x = y
    · subst h
      simp [torusDist, cyclicDist]
    · simp [h]
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
      mul_right_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]

/-! ### The conjugated inverse and the kernel -/

/-- The conjugated pencil of (24.3) [eq:G61] and (25.6) [eq:G100] in neutral parameters: the
potential `Z₁ + Z₂` is small against the form of `4 − A` at the scale `κ`, the signed part `B` has
norm at most `κ` and range at most `ϱ`, `Im ζ ≥ a`, and the weight `φ` has slope `q` per bond with
`q√κ ≤ ca` and `qϱκ ≤ ca`. Then the pencil conjugated by `e^φ` satisfies `a‖z‖ ≤ C‖g‖`. -/
theorem formConj_inverse : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ (l : ℕ) [NeZero l] (κ a q ϱ E : ℝ), 0 < a → a ≤ κ → 0 ≤ q → q ≤ 1 → 1 ≤ ϱ →
    q * Real.sqrt κ ≤ c * a → q * ϱ * κ ≤ c * a → 4 - κ ≤ E → E ≤ 4 →
    ∀ (Z₁ Z₂ : Site l → ℝ) (B : Matrix (Site l) (Site l) ℂ), PotForm κ Z₁ → PotForm κ Z₂ →
    RealSym B → OpNormLe B κ → (∀ x z, ϱ < (torusDist x z : ℝ) → B x z = 0) →
    ∀ ζ : Site l → ℂ, (∀ x, |(ζ x).re| ≤ κ) → (∀ x, a ≤ (ζ x).im) →
    ∀ φ : Site l → ℝ, (∀ x y, |φ x - φ y| ≤ q * torusDist x y) → ∀ z g : Site l → ℂ,
    (diagonal (fun x => ((Real.exp (φ x) : ℝ) : ℂ)) *
      fieldPencil (respHam (fun x => Z₁ x + Z₂ x) + B) E 1 ζ *
      diagonal (fun x => ((Real.exp (-φ x) : ℝ) : ℂ))) *ᵥ z = g →
      a ^ 2 * ∑ x, ‖z x‖ ^ 2 ≤ C * ∑ x, ‖g x‖ ^ 2 := by
  refine ⟨1 / 100, 16, by norm_num, by norm_num, ?_⟩
  intro l _ κ a q ϱ E ha haκ hq0 hq1 _ h1 h2 hE hE4 Z₁ Z₂ B hZ₁ hZ₂ hBs hB hBr ζ hre him φ hφ z g hz
  have h := (core_bounds ha haκ hq0 hq1 h1 h2 hE hE4 hZ₁ hZ₂ hBs hB hBr hre him hφ z).1
  rw [hz] at h
  have hw := transferSquares_cs z g
  have n0 := Real.sqrt_nonneg (l2sq z)
  have g0 := Real.sqrt_nonneg (l2sq g)
  have n2 := Real.sq_sqrt (transferSquares_l2_nonneg z)
  have g2 := Real.sq_sqrt (transferSquares_l2_nonneg g)
  change a * l2sq z ≤ _ at h
  change a ^ 2 * l2sq z ≤ 16 * l2sq g
  set n := Real.sqrt (l2sq z) with hn
  set m := Real.sqrt (l2sq g) with hm
  have h3 : n * (a * n) ≤ n * (4 * m) := by
    calc n * (a * n) = a * l2sq z := by rw [← n2]; ring
      _ ≤ 4 * (n * m) := h.trans (mul_le_mul_of_nonneg_left hw (by norm_num))
      _ = _ := by ring
  have h4 : a * n ≤ 4 * m := by
    rcases n0.eq_or_lt with h0 | h0
    · rw [← h0, mul_zero]
      positivity
    · exact le_of_mul_le_mul_left h3 h0
  calc a ^ 2 * l2sq z = (a * n) ^ 2 := by rw [← n2]; ring
    _ ≤ (4 * m) ^ 2 := pow_le_pow_left₀ (by positivity) h4 2
    _ = 16 * l2sq g := by rw [← g2]; ring

/-- The kernel bound from `formConj_inverse`: `|P⁻¹(x, y)| ≤ (C/a)e^{−q|x−y|}`. -/
theorem formConj_kernel : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ (l : ℕ) [NeZero l] (κ a q ϱ E : ℝ), 0 < a → a ≤ κ → 0 ≤ q → q ≤ 1 → 1 ≤ ϱ →
    q * Real.sqrt κ ≤ c * a → q * ϱ * κ ≤ c * a → 4 - κ ≤ E → E ≤ 4 →
    ∀ (Z₁ Z₂ : Site l → ℝ) (B : Matrix (Site l) (Site l) ℂ), PotForm κ Z₁ → PotForm κ Z₂ →
    RealSym B → OpNormLe B κ → (∀ x z, ϱ < (torusDist x z : ℝ) → B x z = 0) →
    ∀ ζ : Site l → ℂ, (∀ x, |(ζ x).re| ≤ κ) → (∀ x, a ≤ (ζ x).im) →
      IsUnit (fieldPencil (respHam (fun x => Z₁ x + Z₂ x) + B) E 1 ζ).det ∧ ∀ x y : Site l,
        ‖(fieldPencil (respHam (fun x => Z₁ x + Z₂ x) + B) E 1 ζ)⁻¹ x y‖ ≤
          C / a * Real.exp (-(q * torusDist x y)) := by
  obtain ⟨c, C, hc, hC, H⟩ := formConj_inverse
  refine ⟨c, Real.sqrt C, hc, Real.sqrt_pos.mpr hC, ?_⟩
  intro l _ κ a q ϱ E ha haκ hq0 hq1 hϱ h1 h2 hE hE4 Z₁ Z₂ B hZ₁ hZ₂ hBs hB hBr ζ hre him
  have H' := H l κ a q ϱ E ha haκ hq0 hq1 hϱ h1 h2 hE hE4 Z₁ Z₂ B hZ₁ hZ₂ hBs hB hBr ζ hre him
  have hU := det_unit fun z hz => by
    have h := H' (fun _ => 0) (fun x y => by
      rw [sub_self, abs_zero]
      positivity) z 0 (by simpa using hz)
    simp only [Pi.zero_apply, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      Finset.sum_const_zero, mul_zero] at h
    have h0 : ∑ x, ‖z x‖ ^ 2 = 0 := le_antisymm
      (le_of_mul_le_mul_left (h.trans (mul_zero _).ge) (pow_pos ha 2))
      (Finset.sum_nonneg fun x _ => sq_nonneg _)
    funext x
    have h5 := (Finset.sum_eq_zero_iff_of_nonneg fun x _ => sq_nonneg _).mp h0 x
      (Finset.mem_univ x)
    exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h5)
  refine ⟨hU, fun x y => ?_⟩
  obtain ⟨z, hz, hzx⟩ := column_weight hU q y
  have h := H' _ (weight_slope hq0 y) z _ hz
  rw [single_sum, mul_one] at h
  have h5 : (a * ‖z x‖) ^ 2 ≤ C := by
    refine le_trans ?_ h
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun x => ‖z x‖ ^ 2)
      (fun x _ => sq_nonneg _) (Finset.mem_univ x)) (sq_nonneg _)
  rw [hzx]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  rw [le_div_iff₀ ha, mul_comm]
  exact Real.le_sqrt_of_sq_le h5

/-- The kernel bound with the prefactor of (24.3) [eq:G61] and (25.6) [eq:G100]:
`C(κ/a)(1 + |log κ| + 1/(l²κ))` in place of `C/a`, by the two-dimensional Green function of
`4 − A + κ` at one point. -/
theorem formConj_kernel_sharp : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ (l : ℕ) [NeZero l] (κ a q ϱ E : ℝ), 0 < a → a ≤ κ → 0 ≤ q → q ≤ 1 → 1 ≤ ϱ →
    q * Real.sqrt κ ≤ c * a → q * ϱ * κ ≤ c * a → 4 - κ ≤ E → E ≤ 4 →
    ∀ (Z₁ Z₂ : Site l → ℝ) (B : Matrix (Site l) (Site l) ℂ), PotForm κ Z₁ → PotForm κ Z₂ →
    RealSym B → OpNormLe B κ → (∀ x z, ϱ < (torusDist x z : ℝ) → B x z = 0) →
    ∀ ζ : Site l → ℂ, (∀ x, |(ζ x).re| ≤ κ) → (∀ x, a ≤ (ζ x).im) → ∀ x y : Site l,
      ‖(fieldPencil (respHam (fun x => Z₁ x + Z₂ x) + B) E 1 ζ)⁻¹ x y‖ ≤
        C * (κ / a) * (1 + |Real.log κ| + 1 / ((l : ℝ) ^ 2 * κ)) *
          Real.exp (-(q * torusDist x y)) := by
  obtain ⟨c, C, hc, hC, H⟩ := formConj_kernel
  refine ⟨min c (1 / 100), 120, lt_min hc (by norm_num), by norm_num, ?_⟩
  intro l _ κ a q ϱ E ha haκ hq0 hq1 hϱ h1 h2 hE hE4 Z₁ Z₂ B hZ₁ hZ₂ hBs hB hBr ζ hre him x y
  have hκ : 0 < κ := ha.trans_le haκ
  have c1 : min c (1 / 100) * a ≤ c * a := mul_le_mul_of_nonneg_right (min_le_left _ _) ha.le
  have c2 : min c (1 / 100) * a ≤ 1 / 100 * a :=
    mul_le_mul_of_nonneg_right (min_le_right _ _) ha.le
  have hU := (H l κ a q ϱ E ha haκ hq0 hq1 hϱ (h1.trans c1) (h2.trans c1) hE hE4 Z₁ Z₂ B hZ₁ hZ₂
    hBs hB hBr ζ hre him).1
  obtain ⟨z, hz, hzx⟩ := column_weight hU q y
  obtain ⟨k1, k2⟩ := core_bounds ha haκ hq0 hq1 (h1.trans c2) (h2.trans c2) hE hE4 hZ₁ hZ₂ hBs hB
    hBr hre him (weight_slope hq0 y) z
  rw [hz] at k1 k2
  have hw : ‖star z ⬝ᵥ (Pi.single y 1 : Site l → ℂ)‖ = ‖z y‖ := by
    rw [dotProduct_single, mul_one, Pi.star_apply, norm_star]
  rw [hw] at k1 k2
  set G := 1 + |Real.log κ| + 1 / ((l : ℝ) ^ 2 * κ) with hG
  have hG0 : 0 ≤ G := by positivity
  set N := ∑ x, ‖z x‖ ^ 2 with hN
  have hκa : 1 ≤ κ / a := (one_le_div ha).mpr haκ
  have k3 : κ * N ≤ 4 * (κ / a) * ‖z y‖ := by
    have e : κ * N = κ / a * (a * N) := by field_simp
    rw [e]
    calc _ ≤ κ / a * (4 * ‖z y‖) := mul_le_mul_of_nonneg_left k1 (by positivity)
      _ = _ := by ring
  have k4 : 4 * ‖z y‖ ≤ 4 * (κ / a) * ‖z y‖ :=
    mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
  have hpt : ∀ x, ‖z x‖ ^ 2 ≤ 120 * (κ / a) * G * ‖z y‖ := fun x => by
    refine (point_le hκ z x).trans ?_
    calc _ ≤ G * (120 * (κ / a) * ‖z y‖) := by
          refine mul_le_mul_of_nonneg_left ?_ hG0
          linarith
      _ = _ := by ring
  set R := 120 * (κ / a) * G with hR
  have hR0 : 0 ≤ R := by positivity
  have hy : ‖z y‖ ≤ R := by
    rcases (norm_nonneg (z y)).eq_or_lt with h0 | h0
    · rw [← h0]
      exact hR0
    · refine le_of_mul_le_mul_right ?_ h0
      rw [← sq]
      exact hpt y
  have hx : ‖z x‖ ≤ R := by
    refine le_of_sq_le_sq ?_ hR0
    calc ‖z x‖ ^ 2 ≤ R * ‖z y‖ := hpt x
      _ ≤ R * R := mul_le_mul_of_nonneg_left hy hR0
      _ = R ^ 2 := (sq R).symm
  rw [hzx]
  exact mul_le_mul_of_nonneg_right hx (Real.exp_pos _).le

/-- The conjugated inverse of `I − Q̄` in the remote estimate of §25.6: `|Q̄| ≤ K̄` entrywise,
`‖K̄‖ ≤ 2`, `‖Q̄‖ ≤ (1+q)/2`, a weight of slope `s` with `e^{sR₀} − 1 ≤ (1−q)/16`, and weighted row
and column sums at most `(1−q)/16` beyond `R₀`. -/
theorem formConj_average {l : ℕ} [NeZero l] {q s R₀ : ℝ} (hq : 0 ≤ q) (hq1 : q < 1) (hs : 0 ≤ s)
    (hR : Real.exp (s * R₀) - 1 ≤ (1 - q) / 16) (Q : Matrix (Site l) (Site l) ℂ)
    (Kb : Matrix (Site l) (Site l) ℝ) (hQK : ∀ x y, ‖Q x y‖ ≤ Kb x y)
    (hK : OpNormLe (Kb.map Complex.ofReal) 2) (hQ : OpNormLe Q ((1 + q) / 2))
    (hrow : ∀ x, ∑ y, (if R₀ < (torusDist x y : ℝ) then
      Real.exp (s * torusDist x y) * ‖Q x y‖ else 0) ≤ (1 - q) / 16)
    (hcol : ∀ y, ∑ x, (if R₀ < (torusDist x y : ℝ) then
      Real.exp (s * torusDist x y) * ‖Q x y‖ else 0) ≤ (1 - q) / 16)
    (φ : Site l → ℝ) (hφ : ∀ x y, |φ x - φ y| ≤ s * torusDist x y) (z g : Site l → ℂ)
    (hz : ∀ x, z x - ∑ y, ((Real.exp (φ x - φ y) : ℝ) : ℂ) * Q x y * z y = g x) :
    ∑ x, ‖z x‖ ^ 2 ≤ (4 / (1 - q)) ^ 2 * ∑ x, ‖g x‖ ^ 2 := by
  classical
  set P1 : Matrix (Site l) (Site l) ℂ := Matrix.of fun x y =>
    if R₀ < (torusDist x y : ℝ) then 0 else ((Real.exp (φ x - φ y) - 1 : ℝ) : ℂ) * Q x y with hP1
  set P2 : Matrix (Site l) (Site l) ℂ := Matrix.of fun x y =>
    if R₀ < (torusDist x y : ℝ) then ((Real.exp (φ x - φ y) - 1 : ℝ) : ℂ) * Q x y else 0 with hP2
  have h1q : 0 < 1 - q := by linarith
  have hexp : ∀ r t : ℝ, |r| ≤ t → |Real.exp r - 1| ≤ Real.exp t - 1 := fun r t h => by
    have h1 := Real.exp_le_exp.mpr ((le_abs_self r).trans h)
    have h2 := Real.exp_le_exp.mpr ((neg_le_abs r).trans h)
    have h3 := Real.add_one_le_exp r
    have h4 := Real.add_one_le_exp (-r)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have n1 : OpNormLe P1 ((1 - q) / 8) := by
    intro v
    have hv : ∀ x, ‖(P1 *ᵥ v) x‖ ≤ (1 - q) / 16 *
        ‖(Kb.map Complex.ofReal *ᵥ fun y => ((‖v y‖ : ℝ) : ℂ)) x‖ := fun x => by
      have e : (Kb.map Complex.ofReal *ᵥ fun y => ((‖v y‖ : ℝ) : ℂ)) x =
          ((∑ y, Kb x y * ‖v y‖ : ℝ) : ℂ) := by
        simp only [mulVec, dotProduct, map_apply, Complex.ofReal_sum, Complex.ofReal_mul]
      rw [e, Complex.norm_real, Real.norm_eq_abs]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_abs_self _) (by linarith))
      rw [Finset.mul_sum]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun y _ => ?_)
      have hK0 : 0 ≤ Kb x y := (norm_nonneg _).trans (hQK x y)
      rw [norm_mul, ← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      simp only [hP1, of_apply]
      split_ifs with h
      · rw [norm_zero]
        exact mul_nonneg (by linarith) hK0
      · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        refine mul_le_mul ?_ (hQK x y) (norm_nonneg _) (by linarith)
        have h2 : |φ x - φ y| ≤ s * R₀ :=
          (hφ x y).trans (mul_le_mul_of_nonneg_left (not_lt.mp h) hs)
        exact (hexp _ _ h2).trans hR
    calc _ ≤ ∑ x, ((1 - q) / 16) ^ 2 *
          ‖(Kb.map Complex.ofReal *ᵥ fun y => ((‖v y‖ : ℝ) : ℂ)) x‖ ^ 2 :=
          Finset.sum_le_sum fun x _ => by
            rw [← mul_pow]
            exact pow_le_pow_left₀ (norm_nonneg _) (hv x) 2
      _ ≤ ((1 - q) / 16) ^ 2 * (2 ^ 2 * ∑ x, ‖((‖v x‖ : ℝ) : ℂ)‖ ^ 2) := by
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left (hK _) (sq_nonneg _)
      _ = _ := by
          simp only [Complex.norm_real, norm_norm]
          ring
  have hfar : ∀ x y, ‖P2 x y‖ ≤ if R₀ < (torusDist x y : ℝ) then
      Real.exp (s * torusDist x y) * ‖Q x y‖ else 0 := fun x y => by
    simp only [hP2, of_apply]
    split_ifs with h
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right ((hexp _ _ (hφ x y)).trans (by linarith)) (norm_nonneg _)
    · rw [norm_zero]
  have n2 : OpNormLe P2 ((1 - q) / 16) :=
    transferSquares_schur P2 _ (by linarith)
      (fun x => (Finset.sum_le_sum fun y _ => hfar x y).trans (hrow x))
      (fun y => (Finset.sum_le_sum fun x _ => hfar x y).trans (hcol y))
  have ez : z = g + (Q *ᵥ z + (P1 *ᵥ z + P2 *ᵥ z)) := by
    funext x
    have h := hz x
    have e : ∑ y, ((Real.exp (φ x - φ y) : ℝ) : ℂ) * Q x y * z y =
        (Q *ᵥ z) x + ((P1 *ᵥ z) x + (P2 *ᵥ z) x) := by
      simp only [mulVec, dotProduct, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun y _ => ?_
      simp only [hP1, hP2, of_apply]
      split_ifs <;> push_cast <;> ring
    rw [e] at h
    simp only [Pi.add_apply]
    rw [← h]
    ring
  have b0 := transferSquares_op_nrm hQ (by linarith) z
  have b1 := transferSquares_op_nrm n1 (by linarith) z
  have b2 := transferSquares_op_nrm n2 (by linarith) z
  have t0 := transferSquares_nrm_add g (Q *ᵥ z + (P1 *ᵥ z + P2 *ᵥ z))
  have t1 := transferSquares_nrm_add (Q *ᵥ z) (P1 *ᵥ z + P2 *ᵥ z)
  have t2 := transferSquares_nrm_add (P1 *ᵥ z) (P2 *ᵥ z)
  rw [← ez] at t0
  have z0 := Real.sqrt_nonneg (l2sq z)
  have g0 := Real.sqrt_nonneg (l2sq g)
  have h5 : (1 - q) * Real.sqrt (l2sq z) ≤ 4 * Real.sqrt (l2sq g) := by linarith
  have h6 : Real.sqrt (l2sq z) ≤ 4 / (1 - q) * Real.sqrt (l2sq g) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ h1q]
    linarith
  have h7 := pow_le_pow_left₀ z0 h6 2
  rwa [mul_pow, Real.sq_sqrt (transferSquares_l2_nonneg z),
    Real.sq_sqrt (transferSquares_l2_nonneg g)] at h7

end AndersonEdge
