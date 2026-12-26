module

public import AndersonEdge.Restart.LocalForm
public import AndersonEdge.Annular.Energy

/-!
# From local forms to the form on the torus

§22.1 [sub:restart-1]: (22.3) [eq:G29] from (22.2) [eq:G28] on rectangles of side `r` and cutoffs,
or from the maximum of the potential on a coarse mesh, and the probability of both bounds at one
time.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Grid Anderson2D.Spatial
open AndersonEdge.Annular AndersonEdge.Packet

noncomputable section

namespace AndersonEdge

/-! ### The energy form -/

/-- `Re⟨f, (4 − A)f⟩` is the sum of the squared bond differences, the gradient term of
(22.3) [eq:G29]. -/
private lemma formSum_energy {l : ℕ} [NeZero l] (f : Site l → ℂ) :
    (star f ⬝ᵥ (((4 : ℂ) • (1 : Matrix (Site l) (Site l) ℂ) - Anderson2D.hopping l) *ᵥ f)).re =
      gridEnergy f := by
  have hmul : ∀ x : Site l, (Anderson2D.hopping l *ᵥ f) x =
      f (x + (1, 0)) + f (x - (1, 0)) + f (x + (0, 1)) + f (x - (0, 1)) := fun x => by
    simp [Anderson2D.hopping, mulVec, dotProduct, add_mul, Finset.sum_add_distrib]
  set c : Site l → Site l → ℝ := fun e x => (star (f x) * f (x + e)).re with hc
  have hshift : ∀ e : Site l, ∑ x, ‖f (x + e)‖ ^ 2 = ∑ x, ‖f x‖ ^ 2 := fun e =>
    Equiv.sum_comp (Equiv.addRight e) (fun x => ‖f x‖ ^ 2)
  have hback : ∀ e : Site l, ∑ x, (star (f x) * f (x - e)).re = ∑ x, c e x := fun e => by
    rw [← Equiv.sum_comp (Equiv.addRight e) (fun x => (star (f x) * f (x - e)).re)]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [Equiv.coe_addRight, add_sub_cancel_right, hc, Complex.star_def, Complex.mul_re,
      Complex.conj_re, Complex.conj_im]
    ring
  have hsq : ∀ e x : Site l, ‖f (x + e) - f x‖ ^ 2 =
      ‖f (x + e)‖ ^ 2 + ‖f x‖ ^ 2 - 2 * c e x := fun e x => by
    simp only [hc, Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  have hE : gridEnergy f = 4 * (∑ x, ‖f x‖ ^ 2) -
      (2 * (∑ x, c (1, 0) x) + 2 * (∑ x, c (0, 1) x)) := by
    simp only [gridEnergy, hsq, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      hshift]
    ring
  have hterm : ∀ x, (star (f x) *
      (((4 : ℂ) • (1 : Matrix (Site l) (Site l) ℂ) - Anderson2D.hopping l) *ᵥ f) x).re =
      4 * ‖f x‖ ^ 2 - (c (1, 0) x + (star (f x) * f (x - (1, 0))).re +
        c (0, 1) x + (star (f x) * f (x - (0, 1))).re) := fun x => by
    rw [sub_mulVec, smul_mulVec, one_mulVec, Pi.sub_apply, Pi.smul_apply, hmul]
    simp only [hc, smul_eq_mul, Complex.sq_norm, Complex.normSq_apply, Complex.sub_re,
      Complex.sub_im, Complex.add_re, Complex.add_im, Complex.star_def, Complex.mul_re,
      Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.re_ofNat, Complex.im_ofNat]
    ring
  rw [dotProduct, Complex.re_sum]
  simp only [Pi.star_apply, hterm]
  rw [hE, Finset.sum_sub_distrib, ← Finset.mul_sum]
  simp only [Finset.sum_add_distrib, hback]
  ring

/-- The energy of a function on the torus is nonnegative. -/
private lemma formSum_energy_nonneg {l : ℕ} [NeZero l] (f : Site l → ℂ) : 0 ≤ gridEnergy f := by
  unfold gridEnergy
  positivity

/-! ### Boxes -/

/-- A square of `m × m` sites with `m ≤ L` has `m²` sites. -/
private lemma formSum_box_card {l : ℕ} [NeZero l] (a : Site l) {m : ℕ} (hm : m ≤ l) :
    (latBox a m m).card = m * m := by
  rw [latBox, Finset.card_image_of_injOn, Finset.card_product, Finset.card_range]
  intro p hp q hq hpq
  simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio] at hp hq
  simp only [Prod.mk.injEq, add_right_inj] at hpq
  have e1 := congrArg ZMod.val hpq.1
  have e2 := congrArg ZMod.val hpq.2
  rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at e1 e2
  exact Prod.ext e1 e2

/-- The sites `(i, j)`, `i, j ≤ n`, are within distance `n` of the origin. -/
private lemma formSum_dist_le {l : ℕ} [NeZero l] {n : ℕ} (hn : n < l) {y : Site l}
    (hy : y ∈ latBox (0 : Site l) (n + 1) (n + 1)) : torusDist 0 y ≤ n := by
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hy
  rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
  have key : ∀ i : ℕ, i < n + 1 → cyclicDist (0 : ZMod l) (0 + (i : ZMod l)) ≤ n := fun i hi => by
    unfold cyclicDist
    refine (min_le_right _ _).trans ?_
    rw [zero_add, sub_zero, ZMod.val_natCast_of_lt (by omega)]
    omega
  exact max_le (key _ hp.1) (key _ hp.2)

/-- The ball of radius `k` about the origin is the square with corner `(−k, −k)` and `2k + 1` sites
per side. -/
private lemma formSum_ball_box {l : ℕ} [NeZero l] {k : ℕ} {y : Site l} (hy : torusDist 0 y ≤ k) :
    y ∈ latBox (-(k : ZMod l), -(k : ZMod l)) (2 * k + 1) (2 * k + 1) := by
  have key : ∀ t : ZMod l, cyclicDist 0 t ≤ k →
      ∃ j : ℕ, j < 2 * k + 1 ∧ -(k : ZMod l) + (j : ZMod l) = t := fun t ht => by
    unfold cyclicDist at ht
    rw [zero_sub, sub_zero] at ht
    rcases min_le_iff.1 ht with h | h
    · refine ⟨k - (-t).val, by omega, ?_⟩
      rw [Nat.cast_sub h, ZMod.natCast_zmod_val]
      ring
    · refine ⟨k + t.val, by omega, ?_⟩
      rw [Nat.cast_add, ZMod.natCast_zmod_val]
      ring
  obtain ⟨i, hi, ei⟩ := key y.1 ((le_max_left _ _).trans hy)
  obtain ⟨j, hj, ej⟩ := key y.2 ((le_max_right _ _).trans hy)
  exact Finset.mem_image.2 ⟨(i, j), by simp [hi, hj], Prod.ext ei ej⟩

/-- A translate of a point of a box lies in the translated box. -/
private lemma formSum_box_shift {l : ℕ} {b x a : Site l} {m : ℕ} (h : x - a ∈ latBox b m m) :
    x ∈ latBox (a + b) m m := by
  obtain ⟨p, hp, e⟩ := Finset.mem_image.1 h
  refine Finset.mem_image.2 ⟨p, hp, ?_⟩
  have e1 := congrArg Prod.fst e
  have e2 := congrArg Prod.snd e
  simp only [Prod.fst_sub, Prod.snd_sub] at e1 e2
  refine Prod.ext ?_ ?_
  · simp only [Prod.fst_add]
    linear_combination e1
  · simp only [Prod.snd_add]
    linear_combination e2

/-! ### Averaging over the translates of one cutoff -/

/-- The squared `H¹` norms of the products `φ(· − a)f`, summed over all translates `a`. -/
private lemma formSum_translates {l : ℕ} [NeZero l] (h : ℝ) (φ : Site l → ℝ) (f : Site l → ℂ)
    {G : ℝ} (hG : ∀ e : Site l, e = (1, 0) ∨ e = (0, 1) →
      ∑ y, (φ (y + e) - φ y) ^ 2 ≤ G) :
    ∑ a, h1Sq h (fun x => (φ (x - a) : ℂ) * f x) ≤
      2 * (∑ y, φ y ^ 2) * gridEnergy f +
        (h ^ 2 * (∑ y, φ y ^ 2) + 4 * G) * ∑ x, ‖f x‖ ^ 2 := by
  set Φ := ∑ y, φ y ^ 2 with hΦ
  have hshift : ∀ (F : Site l → ℝ) (x : Site l), ∑ a, F (x - a) = ∑ y, F y := fun F x =>
    Equiv.sum_comp (Equiv.subLeft x) F
  have hmass : ∑ a, ∑ x, ‖(φ (x - a) : ℂ) * f x‖ ^ 2 = Φ * ∑ x, ‖f x‖ ^ 2 := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [hΦ, ← hshift (fun y => φ y ^ 2) x, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hbond : ∀ e : Site l, e = (1, 0) ∨ e = (0, 1) →
      ∑ a, ∑ x, ‖(φ (x + e - a) : ℂ) * f (x + e) - (φ (x - a) : ℂ) * f x‖ ^ 2 ≤
        2 * Φ * (∑ x, ‖f (x + e) - f x‖ ^ 2) + 2 * G * ∑ x, ‖f x‖ ^ 2 := fun e he => by
    have hdist : 2 * Φ * (∑ x, ‖f (x + e) - f x‖ ^ 2) + 2 * G * ∑ x, ‖f x‖ ^ 2 =
        ∑ x, (2 * Φ * ‖f (x + e) - f x‖ ^ 2 + 2 * G * ‖f x‖ ^ 2) := by
      rw [Finset.sum_add_distrib, Finset.mul_sum _ _ (2 * Φ), Finset.mul_sum _ _ (2 * G)]
    rw [Finset.sum_comm, hdist]
    refine Finset.sum_le_sum fun x _ => ?_
    have hone : ∀ a, ‖(φ (x + e - a) : ℂ) * f (x + e) - (φ (x - a) : ℂ) * f x‖ ^ 2 ≤
        2 * φ (x + e - a) ^ 2 * ‖f (x + e) - f x‖ ^ 2 +
          2 * (φ (x - a + e) - φ (x - a)) ^ 2 * ‖f x‖ ^ 2 := fun a => by
      rw [show x - a + e = x + e - a by abel]
      set p := φ (x + e - a)
      set q := φ (x - a)
      have e1 : (p : ℂ) * f (x + e) - (q : ℂ) * f x =
          (p : ℂ) * (f (x + e) - f x) + ((p - q : ℝ) : ℂ) * f x := by
        push_cast
        ring
      have e2 : ∀ (t : ℝ) (z : ℂ), ‖(t : ℂ) * z‖ ^ 2 = t ^ 2 * ‖z‖ ^ 2 := fun t z => by
        rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      rw [e1]
      have h1 := pow_le_pow_left₀ (norm_nonneg _)
        (norm_add_le ((p : ℂ) * (f (x + e) - f x)) (((p - q : ℝ) : ℂ) * f x)) 2
      have h2 := add_sq_le (a := ‖(p : ℂ) * (f (x + e) - f x)‖) (b := ‖((p - q : ℝ) : ℂ) * f x‖)
      rw [e2, e2] at h2
      linarith
    refine (Finset.sum_le_sum fun a _ => hone a).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum,
      ← Finset.mul_sum, hshift (fun y => φ y ^ 2) (x + e),
      hshift (fun y => (φ (y + e) - φ y) ^ 2) x]
    have := mul_le_mul_of_nonneg_right (hG e he) (sq_nonneg ‖f x‖)
    linarith
  have h1 := hbond (1, 0) (Or.inl rfl)
  have h2 := hbond (0, 1) (Or.inr rfl)
  have hsum : ∑ a, h1Sq h (fun x => (φ (x - a) : ℂ) * f x) =
      h ^ 2 * (∑ a, ∑ x, ‖(φ (x - a) : ℂ) * f x‖ ^ 2) +
      ((∑ a, ∑ x, ‖(φ (x + (1, 0) - a) : ℂ) * f (x + (1, 0)) - (φ (x - a) : ℂ) * f x‖ ^ 2) +
      ∑ a, ∑ x, ‖(φ (x + (0, 1) - a) : ℂ) * f (x + (0, 1)) - (φ (x - a) : ℂ) * f x‖ ^ 2) := by
    simp only [h1Sq, gridEnergy, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hE : gridEnergy f = (∑ x, ‖f (x + (1, 0)) - f x‖ ^ 2) +
      ∑ x, ‖f (x + (0, 1)) - f x‖ ^ 2 := by
    rw [gridEnergy, Finset.sum_add_distrib]
  rw [hsum, hmass, hE]
  linarith

/-- (22.3) [eq:G29] from the forms on squares only: the forms on all squares of scaled side at most
`4r` are at most `c`. -/
theorem formSum_potForm_square : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (l : ℕ) [NeZero l] (h r : ℝ)
    (Z : Site l → ℝ), 0 < h → 2 ≤ h * l → 8 * h ≤ r → r ≤ 1 / 8 →
    (∀ (x : Site l) (m : ℕ), 1 ≤ m → m ≤ l → h * m ≤ 4 * r → FormOn h (latBox x m m) Z c) →
    PotForm (C * r⁻¹ ^ 2 * h ^ 2) Z := by
  obtain ⟨C₁, hC₁, Hcut⟩ := cut_exists
  refine ⟨1 / 16, 1 + 512 * C₁ ^ 2, by norm_num, by positivity,
    fun l _ h r Z hh hl hr hr1 hZ f => ?_⟩
  have hr0 : 0 < r := by linarith
  obtain ⟨φ, h01, hone, hzero, hlip⟩ := Hcut l h (r / 2) r 0 hh (by linarith) (by linarith)
    (by linarith)
  set t : ℝ := r / h with ht
  have hrt : r = t * h := by rw [ht]; field_simp
  have ht8 : 8 ≤ t := by rw [ht, le_div_iff₀ hh]; exact hr
  -- the support of the cutoff
  set k : ℕ := ⌊3 * t / 2⌋₊ with hk
  have hk1 : (k : ℝ) ≤ 3 * t / 2 := Nat.floor_le (by linarith)
  set m : ℕ := 2 * k + 1 with hm
  have hmr : (m : ℝ) ≤ 4 * t := by
    rw [hm]
    push_cast
    linarith
  have hhm : h * m ≤ 4 * r := by
    rw [hrt]
    have := mul_le_mul_of_nonneg_left hmr hh.le
    linarith
  have hml : m ≤ l := by
    have h1 : h * m ≤ h * l := by linarith
    exact_mod_cast le_of_mul_le_mul_left h1 hh
  set b : Site l := (-(k : ZMod l), -(k : ZMod l)) with hb
  have hsupp : ∀ y, y ∉ latBox b m m → φ y = 0 := fun y hy => by
    refine hzero y ?_
    by_contra hlt
    push Not at hlt
    refine hy (formSum_ball_box (Nat.le_floor ?_))
    have h1 : h * (torusDist 0 y : ℝ) < h * (3 * t / 2) := by
      rw [hrt] at hlt
      linarith
    exact (lt_of_mul_lt_mul_left h1 hh.le).le
  -- the lower bound of the sum of the squares
  set Φ : ℝ := ∑ y, φ y ^ 2 with hΦ
  have hΦ1 : t ^ 2 / 4 ≤ Φ := by
    set n : ℕ := ⌊t / 2⌋₊ with hn
    have hn1 : (n : ℝ) ≤ t / 2 := Nat.floor_le (by linarith)
    have hn2 : t / 2 < n + 1 := Nat.lt_floor_add_one _
    have hnl : n + 1 ≤ l := by
      have : ((n + 1 : ℕ) : ℝ) ≤ m := by
        have h3 : 3 * t / 2 < k + 1 := Nat.lt_floor_add_one _
        rw [hm]
        push_cast
        linarith
      exact (by exact_mod_cast this : n + 1 ≤ m).trans hml
    have hin : ∀ y ∈ latBox (0 : Site l) (n + 1) (n + 1), φ y ^ 2 = 1 := fun y hy => by
      have h1 : (torusDist 0 y : ℝ) ≤ n := by
        exact_mod_cast formSum_dist_le (by omega) hy
      have h2 := mul_le_mul_of_nonneg_left (h1.trans hn1) hh.le
      rw [hone y (by rw [hrt]; linarith), one_pow]
    calc t ^ 2 / 4 = (t / 2) * (t / 2) := by ring
      _ ≤ ((n : ℝ) + 1) * (n + 1) :=
        mul_le_mul hn2.le hn2.le (by linarith) (by positivity)
      _ = ∑ y ∈ latBox (0 : Site l) (n + 1) (n + 1), φ y ^ 2 := by
        rw [Finset.sum_congr rfl hin, Finset.sum_const, formSum_box_card _ hnl, nsmul_eq_mul,
          mul_one]
        push_cast
        ring
      _ ≤ Φ := Finset.sum_le_univ_sum_of_nonneg fun y => sq_nonneg _
  -- the bonds on which the cutoff changes
  have hgrad : ∀ e : Site l, e = (1, 0) ∨ e = (0, 1) →
      ∑ y, (φ (y + e) - φ y) ^ 2 ≤ 32 * C₁ ^ 2 := fun e he => by
    set I : Site l → ℝ := fun y => if y ∈ latBox b m m then 1 else 0 with hI
    have hI0 : ∀ y, 0 ≤ I y := fun y => by
      simp only [hI]
      split_ifs <;> norm_num
    have hIsum : ∑ y, I y = (m : ℝ) * m := by
      simp only [hI, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul,
        mul_one, formSum_box_card b hml, Nat.cast_mul]
    have hpt : ∀ y, (φ (y + e) - φ y) ^ 2 ≤ (C₁ / t) ^ 2 * (I (y + e) + I y) := fun y => by
      have hs : 0 ≤ (C₁ / t) ^ 2 := sq_nonneg _
      by_cases h1 : y ∈ latBox b m m ∨ y + e ∈ latBox b m m
      · have h2 : 1 ≤ I (y + e) + I y := by
          have a1 := hI0 y
          have a2 := hI0 (y + e)
          rcases h1 with h1 | h1
          · have : I y = 1 := ite_eq_left h1
            linarith
          · have : I (y + e) = 1 := ite_eq_left h1
            linarith
        have h3 := (hlip y e he).1
        have h4 : C₁ * (h / r) = C₁ / t := by
          rw [ht]
          field_simp
        rw [h4] at h3
        have h5 := pow_le_pow_left₀ (abs_nonneg _) h3 2
        rw [sq_abs] at h5
        exact h5.trans (le_mul_of_one_le_right hs h2)
      · push Not at h1
        rw [hsupp _ h1.1, hsupp _ h1.2, sub_zero, zero_pow two_ne_zero]
        exact mul_nonneg hs (add_nonneg (hI0 _) (hI0 _))
    have hIe : ∑ y, I (y + e) = ∑ y, I y := Equiv.sum_comp (Equiv.addRight e) I
    calc _ ≤ ∑ y, (C₁ / t) ^ 2 * (I (y + e) + I y) := Finset.sum_le_sum fun y _ => hpt y
      _ = (C₁ / t) ^ 2 * (2 * ((m : ℝ) * m)) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, hIe, hIsum]
        ring
      _ ≤ (C₁ / t) ^ 2 * (2 * ((4 * t) * (4 * t))) := by gcongr
      _ = 32 * C₁ ^ 2 := by
        have : t ≠ 0 := by linarith
        field_simp
        ring
  -- the premise at every translate
  set S : ℝ := ∑ x, Z x * ‖f x‖ ^ 2 with hS
  set N : ℝ := ∑ x, ‖f x‖ ^ 2 with hN
  have hloc : ∀ a : Site l, |∑ x, Z x * (φ (x - a) ^ 2 * ‖f x‖ ^ 2)| ≤
      1 / 16 * h1Sq h (fun x => (φ (x - a) : ℂ) * f x) := fun a => by
    have h1 := hZ (a + b) m (by omega) hml hhm (fun x => (φ (x - a) : ℂ) * f x)
      (fun x => (φ (x - a) : ℂ) * f x)
    have hnn : 0 ≤ h1Sq h (fun x => (φ (x - a) : ℂ) * f x) :=
      add_nonneg (by positivity) (formSum_energy_nonneg _)
    rw [Real.mul_self_sqrt hnn] at h1
    have h2 : ∑ x ∈ latBox (a + b) m m, star ((φ (x - a) : ℂ) * f x) * ((Z x : ℝ) : ℂ) *
        ((φ (x - a) : ℂ) * f x) = ((∑ x, Z x * (φ (x - a) ^ 2 * ‖f x‖ ^ 2) : ℝ) : ℂ) := by
      have h3 : ∀ x, star ((φ (x - a) : ℂ) * f x) * ((Z x : ℝ) : ℂ) * ((φ (x - a) : ℂ) * f x) =
          ((Z x * (φ (x - a) ^ 2 * ‖f x‖ ^ 2) : ℝ) : ℂ) := fun x => by
        have h4 : star (f x) * f x = ((‖f x‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
        rw [star_mul', Complex.star_def, Complex.conj_ofReal, ← Complex.star_def]
        push_cast at h4 ⊢
        linear_combination (φ (x - a) : ℂ) ^ 2 * (Z x : ℂ) * h4
      simp only [h3]
      rw [Complex.ofReal_sum]
      refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx => ?_
      rw [hsupp (x - a) fun h5 => hx (formSum_box_shift h5)]
      simp
    rw [h2, Complex.norm_real, Real.norm_eq_abs] at h1
    exact h1
  have havg : Φ * S = ∑ a, ∑ x, Z x * (φ (x - a) ^ 2 * ‖f x‖ ^ 2) := by
    rw [Finset.sum_comm, hS, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    have h1 : ∑ a, φ (x - a) ^ 2 = Φ := Equiv.sum_comp (Equiv.subLeft x) fun y => φ y ^ 2
    rw [← Finset.mul_sum, ← Finset.sum_mul, h1]
    ring
  have hΦ0 : 0 < Φ := lt_of_lt_of_le (by positivity) hΦ1
  have hE0 := formSum_energy_nonneg f
  have hN0 : 0 ≤ N := by positivity
  have hmain : Φ * |S| ≤
      1 / 16 * (2 * Φ * gridEnergy f + (h ^ 2 * Φ + 4 * (32 * C₁ ^ 2)) * N) := by
    calc Φ * |S| = |Φ * S| := by rw [abs_mul, abs_of_pos hΦ0]
      _ ≤ ∑ a, |∑ x, Z x * (φ (x - a) ^ 2 * ‖f x‖ ^ 2)| := by
        rw [havg]
        exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ a, 1 / 16 * h1Sq h (fun x => (φ (x - a) : ℂ) * f x) :=
        Finset.sum_le_sum fun a _ => hloc a
      _ ≤ _ := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (formSum_translates h φ f hgrad) (by norm_num)
  -- the constants
  have hK : (1 + 512 * C₁ ^ 2) * r⁻¹ ^ 2 * h ^ 2 = (1 + 512 * C₁ ^ 2) / t ^ 2 := by
    rw [ht]
    field_simp
  have ht0 : 0 < t := by linarith
  have hht : h ^ 2 ≤ 1 / t ^ 2 := by
    rw [le_div_iff₀ (by positivity), ← mul_pow, mul_comm h t, ← hrt]
    exact pow_le_one₀ hr0.le (by linarith)
  have hCΦ : 128 * C₁ ^ 2 ≤ Φ * (512 * C₁ ^ 2 / t ^ 2) := by
    calc 128 * C₁ ^ 2 = t ^ 2 / 4 * (512 * C₁ ^ 2 / t ^ 2) := by
          field_simp
          ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hΦ1 (by positivity)
  rw [formSum_energy, hK]
  refine le_of_mul_le_mul_left ?_ hΦ0
  have hsplit : (1 + 512 * C₁ ^ 2) / t ^ 2 = 1 / t ^ 2 + 512 * C₁ ^ 2 / t ^ 2 := by ring
  have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hht hΦ0.le) hN0
  have h2 := mul_le_mul_of_nonneg_right hCΦ hN0
  have h3 := mul_nonneg hΦ0.le hE0
  have h4 : 0 ≤ Φ * (1 / t ^ 2) * N := by positivity
  have h5 : 0 ≤ Φ * (512 * C₁ ^ 2 / t ^ 2) * N := by positivity
  rw [hsplit]
  linarith

/-- (22.3) [eq:G29] from the forms on rectangles: if the form on every rectangle of scaled side at
most `4r` has norm at most `c`, then the potential is small against `4 − A` at the scale
`Cr^{−2}h²`. -/
theorem restart_potForm : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (l : ℕ) [NeZero l] (u h E r : ℝ)
    (Z : Site l → ℝ), RestartScale l u h E → 8 * h ≤ r → r ≤ 1 / 8 →
    (∀ (x : Site l) (m₁ m₂ : ℕ), 1 ≤ m₁ → 1 ≤ m₂ → m₁ ≤ l → m₂ ≤ l →
      h * max (m₁ : ℝ) m₂ ≤ 4 * r → FormOn h (latBox x m₁ m₂) Z c) →
    PotForm (C * r⁻¹ ^ 2 * h ^ 2) Z := by
  obtain ⟨c, C, hc, hC, H⟩ := formSum_potForm_square
  exact ⟨c, C, hc, hC, fun l _ u h E r Z hs h1 h2 hZ => H l h r Z hs.mesh.1 hs.side h1 h2
    fun x m hm hl hr => hZ x m m hm hm hl hl (by rwa [max_self])⟩

/-- (22.3) [eq:G29] from the maximum, used on a coarse mesh. -/
theorem restart_potForm_sup {l : ℕ} [NeZero l] {κ : ℝ} {Z : Site l → ℝ} (hZ : ∀ x, |Z x| ≤ κ) :
    PotForm κ Z := by
  intro f
  have h1 : |∑ x, Z x * ‖f x‖ ^ 2| ≤ κ * ∑ x, ‖f x‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
    rw [abs_mul, abs_of_nonneg (sq_nonneg ‖f x‖)]
    exact mul_le_mul_of_nonneg_right (hZ x) (sq_nonneg _)
  rw [formSum_energy]
  exact h1.trans (le_add_of_nonneg_left (div_nonneg (formSum_energy_nonneg f) (by norm_num)))

/-! ### Both bounds at one time -/

/-- The form norm of (22.2) [eq:G28] may be increased. -/
private lemma formSum_form_mono {l : ℕ} [NeZero l] {h a b : ℝ} {S : Finset (Site l)}
    {Z : Site l → ℝ} (hZ : FormOn h S Z a) (hab : a ≤ b) : FormOn h S Z b := fun f g =>
  (hZ f g).trans (mul_le_mul_of_nonneg_right hab
    (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))

/-- The coefficient of the mass in (22.3) [eq:G29] may be increased. -/
private lemma formSum_pot_mono {l : ℕ} [NeZero l] {κ κ' : ℝ} {Z : Site l → ℝ} (hZ : PotForm κ Z)
    (hκ : κ ≤ κ') : PotForm κ' Z := fun f =>
  (hZ f).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hκ (by positivity)))

/-- The value of the potential at a site from the form on that site: `|Z_x| ≤ 9a` for `h ≤ 1`; the
maximum of the potential on a coarse mesh before (22.3) [eq:G29]. -/
private lemma formSum_site {l : ℕ} [NeZero l] {h a : ℝ} (hh : 0 < h) (hh1 : h ≤ 1) (ha : 0 ≤ a)
    {Z : Site l → ℝ} {x : Site l} (hZ : FormOn h (latBox x 1 1) Z a) : |Z x| ≤ 9 * a := by
  set f : Site l → ℂ := Pi.single x 1 with hf
  have hN : ∑ y, ‖f y‖ ^ 2 = 1 := by
    rw [Finset.sum_eq_single x]
    · rw [hf, Pi.single_eq_same, norm_one, one_pow]
    · intro y _ hy
      rw [hf, Pi.single_eq_of_ne hy, norm_zero, zero_pow two_ne_zero]
    · simp
  have hbond : ∀ e : Site l, ∑ y, ‖f (y + e) - f y‖ ^ 2 ≤ 4 := fun e => by
    have h1 : ∑ y, ‖f (y + e)‖ ^ 2 = 1 := by
      rw [← hN]
      exact Equiv.sum_comp (Equiv.addRight e) fun y => ‖f y‖ ^ 2
    calc _ ≤ ∑ y, (2 * ‖f (y + e)‖ ^ 2 + 2 * ‖f y‖ ^ 2) := by
          refine Finset.sum_le_sum fun y _ => ?_
          have h2 := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (f (y + e)) (f y)) 2
          have h3 := add_sq_le (a := ‖f (y + e)‖) (b := ‖f y‖)
          linarith
      _ = 4 := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h1, hN]
          norm_num
  have hE : h1Sq h f ≤ 9 := by
    have h1 := hbond (1, 0)
    have h2 := hbond (0, 1)
    have h3 : h ^ 2 ≤ 1 := pow_le_one₀ hh.le hh1
    rw [h1Sq, gridEnergy, Finset.sum_add_distrib, hN]
    linarith
  have hE0 : 0 ≤ h1Sq h f := add_nonneg (by positivity) (formSum_energy_nonneg f)
  have hbox : latBox x 1 1 = {x} := by
    simp [latBox]
  have h1 := hZ f f
  rw [hbox, Finset.sum_singleton, Real.mul_self_sqrt hE0, hf, Pi.single_eq_same, star_one, one_mul,
    mul_one, Complex.norm_real, Real.norm_eq_abs, ← hf] at h1
  have h2 := mul_le_mul_of_nonneg_left hE ha
  linarith

/-- The deterministic step from (22.2) [eq:G28] to (22.3) [eq:G29]: if the form on every rectangle
is at most `C₁√(qu)(r₀ + δ)`, then the potential satisfies both bounds, with a constant that depends
on `C₁` only. -/
theorem formSum_localGood (C₁ : ℝ) (hC₁ : 0 < C₁) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ (l : ℕ) [NeZero l] (u h E δ q : ℝ) (Z : Site l → ℝ), RestartScale l u h E → 0 ≤ δ →
    (δ = 0 ∨ h ≤ δ ^ 2 ∧ C * Real.sqrt (q * u) * δ ≤ 1) → u ≤ q →
    (∀ (x : Site l) (m₁ m₂ : ℕ), 1 ≤ m₁ → 1 ≤ m₂ → m₁ ≤ l → m₂ ≤ l →
      FormOn h (latBox x m₁ m₂) Z (C₁ * Real.sqrt (q * u) * (h * max (m₁ : ℝ) m₂ + δ))) →
      LocalGood h (C * Real.sqrt (q * u)) δ (C * (q * u)) Z := by
  obtain ⟨c, Cp, hc, hCp, H⟩ := restart_potForm
  set c₀ : ℝ := min (1 / 8) (c / (8 * C₁)) with hc₀
  have hc0 : 0 < c₀ := lt_min (by norm_num) (by positivity)
  have hc8 : c₀ ≤ 1 / 8 := min_le_left _ _
  have hcC : C₁ * c₀ ≤ c / 8 := by
    have h1 := mul_le_mul_of_nonneg_left (min_le_right (1 / 8) (c / (8 * C₁))) hC₁.le
    refine h1.trans_eq ?_
    field_simp
  have a1 : 0 < 2 * C₁ / c := by positivity
  have a2 : 0 < 8 / c₀ := by positivity
  have a3 : 0 < Cp / c₀ ^ 2 := by positivity
  have a4 : 0 < 72 * C₁ / c₀ := by positivity
  set C : ℝ := 1 + C₁ + 2 * C₁ / c + 8 / c₀ + Cp / c₀ ^ 2 + 72 * C₁ / c₀ with hC
  have hC1 : 1 ≤ C := by linarith
  have hCC₁ : C₁ ≤ C := by linarith
  refine ⟨C, hC1, fun l _ u h E δ q Z hs hδ hor hq hbox => ?_⟩
  obtain ⟨hh, hh1⟩ := hs.mesh
  have hqu : 1 ≤ q * u := one_le_mul_of_one_le_of_one_le (hs.size.trans hq) hs.size
  set s : ℝ := Real.sqrt (q * u) with hsdef
  have hs2 : s ^ 2 = q * u := Real.sq_sqrt (by linarith)
  have hs1 : 1 ≤ s := Real.one_le_sqrt.2 hqu
  have hs0 : 0 < s := by linarith
  refine ⟨fun x m₁ m₂ h1 h2 h3 h4 => ?_, ?_⟩
  · refine formSum_form_mono (hbox x m₁ m₂ h1 h2 h3 h4) (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hCC₁ hs0.le) ?_)
    exact add_nonneg (mul_nonneg hh.le (le_max_of_le_left (Nat.cast_nonneg _))) hδ
  rw [← hs2]
  rcases le_or_gt (8 * h) (c₀ / s) with hfine | hcoarse
  · -- the mesh is fine against `r = c₀/√(qu)`
    have hr8 : c₀ / s ≤ 1 / 8 := (div_le_self hc0.le hs1).trans hc8
    have hsδ : C₁ * s * δ ≤ c / 2 := by
      rcases hor with h0 | ⟨-, h0⟩
      · rw [h0, mul_zero]
        positivity
      · have h1 : 2 * C₁ / c * (s * δ) ≤ 1 := by
          refine le_trans ?_ (h0.trans_eq' (mul_assoc C s δ))
          exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ c / 2)
        calc C₁ * s * δ = c / 2 * (2 * C₁ / c * (s * δ)) := by field_simp
          _ ≤ c / 2 := by linarith
    have hP := H l u h E (c₀ / s) Z hs hfine hr8 fun x m₁ m₂ h1 h2 h3 h4 h5 => by
      refine formSum_form_mono (hbox x m₁ m₂ h1 h2 h3 h4) ?_
      have h6 := mul_le_mul_of_nonneg_left h5 (by positivity : 0 ≤ C₁ * s)
      have h7 : C₁ * s * (4 * (c₀ / s)) = 4 * (C₁ * c₀) := by field_simp
      rw [mul_add]
      linarith
    refine formSum_pot_mono hP (mul_le_mul_of_nonneg_right ?_ (sq_nonneg h))
    calc Cp * (c₀ / s)⁻¹ ^ 2 = Cp / c₀ ^ 2 * s ^ 2 := by field_simp
      _ ≤ C * s ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg s)
  · -- on a coarse mesh `δ = 0` and the maximum suffices
    have hδ0 : δ = 0 := by
      rcases hor with h0 | ⟨h1, h2⟩
      · exact h0
      · exfalso
        have h3 : (C * s * δ) ^ 2 ≤ 1 := pow_le_one₀ (by positivity) h2
        have h4 : 8 ≤ C * c₀ := by
          have h5 : 8 / c₀ ≤ C := by linarith
          rwa [div_le_iff₀ hc0] at h5
        have h6 : c₀ < 8 * h * s := by rwa [div_lt_iff₀ hs0] at hcoarse
        have h7 : 8 * h * s ≤ 8 * δ ^ 2 * s := by gcongr
        have h8 : C ^ 2 * s * (8 * δ ^ 2 * s) ≤ 8 := by
          have : C ^ 2 * s * (8 * δ ^ 2 * s) = 8 * (C * s * δ) ^ 2 := by ring
          linarith
        have h9 : C ^ 2 * s * c₀ < 8 :=
          (mul_lt_mul_of_pos_left (h6.trans_le h7) (by positivity)).trans_le h8
        have h10 : 1 ≤ C * s := one_le_mul_of_one_le_of_one_le hC1 hs1
        have h11 : 8 * 1 ≤ C * c₀ * (C * s) := mul_le_mul h4 h10 zero_le_one (by positivity)
        linarith [show C ^ 2 * s * c₀ = C * c₀ * (C * s) by ring]
    refine restart_potForm_sup fun x => ?_
    have hl : 1 ≤ l := NeZero.one_le
    have h1 := hbox x 1 1 le_rfl le_rfl hl hl
    rw [hδ0, Nat.cast_one, max_self, mul_one, add_zero] at h1
    refine (formSum_site hh hh1 (by positivity) h1).trans ?_
    have h2 : 1 ≤ 8 * h * s / c₀ := by
      rw [one_le_div hc0]
      rw [div_lt_iff₀ hs0] at hcoarse
      exact hcoarse.le
    calc 9 * (C₁ * s * h) ≤ 9 * (C₁ * s * h) * (8 * h * s / c₀) :=
          le_mul_of_one_le_right (by positivity) h2
      _ = 72 * C₁ / c₀ * s ^ 2 * h ^ 2 := by ring
      _ ≤ C * s ^ 2 * h ^ 2 := by
          gcongr
          linarith

/-- (22.2) [eq:G28] and (22.3) [eq:G29] for one potential with independent coordinates: outside
probability `e^{−q}`, `q ≥ u`, the local forms are at most `C√(qu)(r₀ + δ)` and the lower order
coefficient is at most `Cqu·h²`. For `δ > 0` the premises are `h ≤ δ²` and `δ ≤ 1/(C√(qu))`; for the
original field `δ = 0` and every mesh `h ≤ 1` is allowed. -/
theorem localGood_tail (Cv Cl : ℝ) (hCv : 0 < Cv) (hCl : 0 < Cl) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ (l : ℕ) [NeZero l] (u h E δ q : ℝ) (v : Site l → ℝ), RestartScale l u h E →
    Real.log l ≤ Cl * u → 0 ≤ δ → (δ = 0 ∨ h ≤ δ ^ 2 ∧ C * Real.sqrt (q * u) * δ ≤ 1) →
    (∀ x, 0 ≤ v x) → PackVar h u δ Cv v → u ≤ q →
      fieldLaw v {Z | ¬ LocalGood h (C * Real.sqrt (q * u)) δ (C * (q * u)) Z} ≤
        ENNReal.ofReal (Real.exp (-q)) := by
  obtain ⟨Cb, hCb, Hb⟩ := restart_form_box Cv hCv
  set D : ℝ := 4 * Cl + 2 with hD
  have hD0 : 0 < D := by linarith
  obtain ⟨C, hC, HC⟩ := formSum_localGood (Cb * Real.sqrt D)
    (mul_pos hCb (Real.sqrt_pos.2 hD0))
  refine ⟨C, hC, fun l _ u h E δ q v hs hlog hδ hor hv hP hq => ?_⟩
  have hu1 := hs.size
  have hq1 : 1 ≤ q := hu1.trans hq
  have hl0 : (0 : ℝ) < l := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne l))
  set bad : Site l × ℕ × ℕ → Set (Site l → ℝ) := fun p => {Z | ¬ FormOn h (latBox p.1 p.2.1 p.2.2) Z
    (Cb * Real.sqrt D * Real.sqrt (q * u) * (h * max (p.2.1 : ℝ) p.2.2 + δ))} with hbad
  set T : Finset (Site l × ℕ × ℕ) :=
    Finset.univ ×ˢ (Finset.Icc 1 l ×ˢ Finset.Icc 1 l) with hT
  have hsub : {Z | ¬ LocalGood h (C * Real.sqrt (q * u)) δ (C * (q * u)) Z} ⊆
      ⋃ p ∈ T, bad p := fun Z hZ => by
    by_contra hnot
    refine hZ (HC l u h E δ q Z hs hδ hor hq fun x m₁ m₂ h1 h2 h3 h4 => ?_)
    by_contra hF
    refine hnot (Set.mem_iUnion₂.2 ⟨(x, m₁, m₂), ?_, hF⟩)
    simp only [hT, Finset.mem_product, Finset.mem_univ, Finset.mem_Icc, true_and]
    exact ⟨⟨h1, h3⟩, h2, h4⟩
  have hone : ∀ p ∈ T, fieldLaw v (bad p) ≤ ENNReal.ofReal (Real.exp (-(D * q))) := by
    intro p hp
    simp only [hT, Finset.mem_product, Finset.mem_univ, Finset.mem_Icc, true_and] at hp
    have h2 : 2 ≤ D * q := by nlinarith
    have h3 := Hb l u h E δ (D * q) v hs hδ hv hP h2 p.1 p.2.1 p.2.2 hp.1.1 hp.2.1 hp.1.2 hp.2.2
    have e : Cb * Real.sqrt (D * q) * Real.sqrt u = Cb * Real.sqrt D * Real.sqrt (q * u) := by
      rw [Real.sqrt_mul hD0.le, Real.sqrt_mul (by linarith : (0 : ℝ) ≤ q)]
      ring
    rw [e] at h3
    exact h3
  have hcard : (T.card : ℝ) = (l : ℝ) ^ 4 := by
    simp only [hT, Finset.card_product, Finset.card_univ, Nat.card_Icc, Fintype.card_prod,
      ZMod.card, add_tsub_cancel_right]
    push_cast
    ring
  have hexp : (T.card : ℝ) * Real.exp (-(D * q)) ≤ Real.exp (-q) := by
    rw [hcard, ← Real.exp_log (pow_pos hl0 4), Real.log_pow, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h1 : Cl * u ≤ Cl * q := mul_le_mul_of_nonneg_left hq hCl.le
    push_cast
    rw [hD]
    linarith
  calc _ ≤ fieldLaw v (⋃ p ∈ T, bad p) := measure_mono hsub
    _ ≤ ∑ p ∈ T, fieldLaw v (bad p) := measure_biUnion_finset_le _ _
    _ ≤ ∑ _p ∈ T, ENNReal.ofReal (Real.exp (-(D * q))) := Finset.sum_le_sum hone
    _ = ENNReal.ofReal (T.card * Real.exp (-(D * q))) := by
      rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
        ENNReal.ofReal_natCast]
    _ ≤ _ := ENNReal.ofReal_le_ofReal hexp

end AndersonEdge
