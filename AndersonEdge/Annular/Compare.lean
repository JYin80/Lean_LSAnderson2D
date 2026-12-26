module

public import AndersonEdge.Annular.Conjugate
public import AndersonEdge.Annular.Mean
public import AndersonEdge.Annular.Weight

/-!
# The form of the conjugated operator

The replacement of the coefficients in the bond expansion of §21.3 [sub:propagate-3], for one real
function `Y`. No probability occurs.
-/

@[expose] public section

noncomputable section

namespace AndersonEdge.Annular

open Anderson2D (torusDist cyclicDist)

variable {N : ℕ} [NeZero N]

/-! ### Elementary bounds -/

/-- On `|s| ≤ 2t` with `t ≤ 1` the exponential differs from one by at most `7t`. -/
private lemma compare_exp_sub_one {t s : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ 1) (hs : |s| ≤ 2 * t) :
    |Real.exp s - 1| ≤ 7 * t := by
  have h2 : Real.exp 2 ≤ 8 := by
    have h1 := Real.exp_one_lt_d9
    have e : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    nlinarith [Real.exp_pos 1]
  have hc := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (2 : ℝ)) (sub_nonneg.mpr ht) ht0
    (sub_add_cancel 1 t)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at hc
  have h3 : Real.exp (2 * t) - 1 ≤ 7 * t := by
    rw [mul_comm 2 t]
    nlinarith
  rw [abs_le] at hs ⊢
  have h4 : Real.exp s ≤ Real.exp (2 * t) := Real.exp_le_exp.mpr hs.2
  have h5 : Real.exp (-(2 * t)) ≤ Real.exp s := Real.exp_le_exp.mpr hs.1
  have h6 := Real.add_one_le_exp (2 * t)
  have h7 := Real.add_one_le_exp (-(2 * t))
  have h8 : 2 - Real.exp (2 * t) ≤ Real.exp (-(2 * t)) := by
    have e : Real.exp (-(2 * t)) * Real.exp (2 * t) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    nlinarith [Real.exp_pos (2 * t), sq_nonneg (Real.exp (2 * t) - 1)]
  constructor <;> linarith

/-- Cauchy–Schwarz with mass `h²` per site. -/
private lemma compare_cs (h : ℝ) (a b : Site N → ℝ) :
    h ^ 2 * ∑ x, a x * b x ≤
      Real.sqrt (h ^ 2 * ∑ x, a x ^ 2) * Real.sqrt (h ^ 2 * ∑ x, b x ^ 2) := by
  refine (mul_le_mul_of_nonneg_left (Real.sum_mul_le_sqrt_mul_sqrt Finset.univ a b)
    (sq_nonneg h)).trans (le_of_eq ?_)
  rw [Real.sqrt_mul (sq_nonneg h), Real.sqrt_mul (sq_nonneg h), mul_mul_mul_comm,
    Real.mul_self_sqrt (sq_nonneg h)]

/-- Hölder with the exponents `2, 4, 4` at mass `h²`, with the fourth norms bounded by the
weighted norms (§21.3 [sub:propagate-3]). -/
private lemma compare_holder {h K R K₄ F G : ℝ} (hK : 0 ≤ K) (hR : 0 ≤ R) (hF : 0 ≤ F)
    (hG : 0 ≤ G) (X : Site N → ℝ) (f g : Site N → ℂ)
    (hX : h ^ 2 * ∑ x, X x ^ 2 ≤ K * R ^ 2) (hf : h ^ 2 * ∑ x, ‖f x‖ ^ 4 ≤ K₄ * F ^ 2)
    (hg : h ^ 2 * ∑ x, ‖g x‖ ^ 4 ≤ K₄ * G ^ 2) :
    h ^ 2 * ∑ x, |X x| * (‖f x‖ * ‖g x‖) ≤
      Real.sqrt (K * K₄) * R * (Real.sqrt F * Real.sqrt G) := by
  have h1 := compare_cs h (fun x => |X x|) (fun x => ‖f x‖ * ‖g x‖)
  simp only [sq_abs] at h1
  have h2 : Real.sqrt (h ^ 2 * ∑ x, X x ^ 2) ≤ Real.sqrt K * R := by
    refine (Real.sqrt_le_sqrt hX).trans (le_of_eq ?_)
    rw [Real.sqrt_mul hK, Real.sqrt_sq hR]
  have h4 : ∀ (l : Site N → ℂ) (E : ℝ), 0 ≤ E → h ^ 2 * ∑ x, ‖l x‖ ^ 4 ≤ K₄ * E ^ 2 →
      Real.sqrt (h ^ 2 * ∑ x, (‖l x‖ ^ 2) ^ 2) ≤ Real.sqrt K₄ * E := by
    intro l E hE hl
    simp only [← pow_mul]
    refine (Real.sqrt_le_sqrt hl).trans (le_of_eq ?_)
    rw [Real.sqrt_mul' K₄ (sq_nonneg E), Real.sqrt_sq hE]
  have h3 : Real.sqrt (h ^ 2 * ∑ x, (‖f x‖ * ‖g x‖) ^ 2) ≤
      Real.sqrt K₄ * (Real.sqrt F * Real.sqrt G) := by
    have h5 := compare_cs h (fun x => ‖f x‖ ^ 2) (fun x => ‖g x‖ ^ 2)
    simp only [← mul_pow] at h5
    have h6 := h5.trans (mul_le_mul (by simpa only [mul_pow] using h4 f F hF hf)
      (by simpa only [mul_pow] using h4 g G hG hg) (Real.sqrt_nonneg _)
      (mul_nonneg (Real.sqrt_nonneg _) hF))
    refine (Real.sqrt_le_sqrt h6).trans (le_of_eq ?_)
    rw [mul_mul_mul_comm, ← sq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Real.sqrt_nonneg _),
      Real.sqrt_mul hF]
  refine (h1.trans (mul_le_mul h2 h3 (Real.sqrt_nonneg _)
    (mul_nonneg (Real.sqrt_nonneg _) hR))).trans (le_of_eq ?_)
  rw [Real.sqrt_mul hK]
  ring

/-- The pairing of a multiplication operator is bounded by the pairing of the absolute values. -/
private lemma compare_pair_le (h : ℝ) (P : Site N → ℝ) (f g : Site N → ℂ) :
    ‖(h : ℂ) ^ 2 * ∑ x, star (f x) * (((P x : ℝ) : ℂ) * g x)‖ ≤
      h ^ 2 * ∑ x, |P x| * (‖f x‖ * ‖g x‖) := by
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  refine mul_le_mul_of_nonneg_left
    ((norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => le_of_eq ?_)) (sq_nonneg h)
  rw [norm_mul, norm_star, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  ring

/-! ### The norms -/

/-- The weighted norm of a positive weight is not negative. -/
private lemma compare_wForm_nonneg (R : ℝ) {w : Site N → ℝ} (hw : ∀ k, 0 < w k)
    (f : Site N → ℂ) : 0 ≤ wForm R w f :=
  mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun k _ => mul_nonneg (hw k).le (sq_nonneg _))

/-- The kinetic energy is not negative. -/
private lemma compare_energy_nonneg (f : Site N → ℂ) : 0 ≤ gridEnergy f := by
  unfold gridEnergy
  positivity

/-- The second norm at mass `h²` is at most the discrete `H¹` norm (§21.2 [sub:propagate-2]). -/
private lemma compare_mass_le {h : ℝ} (hh : 0 < h) (f : Site N → ℂ) :
    h ^ 2 * ∑ x, ‖f x‖ ^ 2 ≤ wForm (h * N) (perW (h * N)) f := by
  rw [wForm_periodic hh]
  exact le_add_of_nonneg_right (compare_energy_nonneg f)

/-- The constant of the embedding of the weighted space into `H¹` is not negative. -/
private lemma compare_const_nonneg {h H : ℝ} (hh : 0 < h) {w : Site N → ℝ} (hw : ∀ k, 0 < w k)
    (hH : ∀ f : Site N → ℂ, wForm (h * N) (perW (h * N)) f ≤ H * wForm (h * N) w f) :
    0 ≤ H := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  have h1 := (compare_mass_le hh (fun _ : Site N => (1 : ℂ))).trans (hH _)
  have h2 : (0 : ℝ) < h ^ 2 * ∑ _x : Site N, ‖(1 : ℂ)‖ ^ 2 := by
    refine mul_pos (pow_pos hh 2) (Finset.sum_pos (fun _ _ => ?_) Finset.univ_nonempty)
    rw [norm_one]
    norm_num
  exact (pos_of_mul_pos_left (h2.trans_le h1) (compare_wForm_nonneg _ hw _)).le

/-! ### The bond term -/

/-- The sum of the squares of the two bond factors `|Δ₁f| + 5h |f(x+e₁)|` and `|Δ₂f|` is at most
`50` times the discrete `H¹` norm. -/
private lemma compare_bond_sq {h : ℝ} (f : Site N → ℂ) :
    ∑ i : Site N ⊕ Site N,
        (Sum.elim (fun x => ‖f (x + (1, 0)) - f x‖ + 5 * h * ‖f (x + (1, 0))‖)
          (fun x => ‖f (x + (0, 1)) - f x‖) i) ^ 2 ≤
      50 * (h ^ 2 * (∑ x, ‖f x‖ ^ 2) + gridEnergy f) := by
  have hshift : ∑ x : Site N, ‖f (x + (1, 0))‖ ^ 2 = ∑ x, ‖f x‖ ^ 2 :=
    Equiv.sum_comp (Equiv.addRight ((1, 0) : Site N)) fun x => ‖f x‖ ^ 2
  have h1 : ∀ x : Site N, (‖f (x + (1, 0)) - f x‖ + 5 * h * ‖f (x + (1, 0))‖) ^ 2 +
      ‖f (x + (0, 1)) - f x‖ ^ 2 ≤
      2 * (‖f (x + (1, 0)) - f x‖ ^ 2 + ‖f (x + (0, 1)) - f x‖ ^ 2) +
        50 * h ^ 2 * ‖f (x + (1, 0))‖ ^ 2 := by
    intro x
    nlinarith [sq_nonneg (‖f (x + (1, 0)) - f x‖ - 5 * h * ‖f (x + (1, 0))‖),
      sq_nonneg ‖f (x + (0, 1)) - f x‖]
  have h2 := Finset.sum_le_sum (s := Finset.univ) fun x (_ : x ∈ Finset.univ) => h1 x
  rw [Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr]
  rw [← Finset.sum_add_distrib]
  refine h2.trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hshift]
  have h3 : 0 ≤ gridEnergy f := compare_energy_nonneg f
  unfold gridEnergy at h3 ⊢
  linarith

/-- The divergence form with coefficients of absolute value at most `δ`, after summation by parts
(§21.3 [sub:propagate-3]). -/
private lemma compare_bond {h δ : ℝ} (hh : 0 ≤ h) {ζ : ℂ} (hζ : ‖ζ - 1‖ ≤ 5 * h)
    (hζ' : ‖ζ⁻¹ - 1‖ ≤ 5 * h) {c₁ c₂ : Site N → ℝ} (h₁ : ∀ x, |c₁ x| ≤ δ)
    (h₂ : ∀ x, |c₂ x| ≤ δ) (f g : Site N → ℂ) :
    ‖∑ x, ((c₁ x : ℂ) * ((ζ⁻¹ * star (f (x + (1, 0))) - star (f x)) *
          (ζ * g (x + (1, 0)) - g x)) +
        (c₂ x : ℂ) * ((star (f (x + (0, 1))) - star (f x)) * (g (x + (0, 1)) - g x)))‖ ≤
      δ * (50 * (Real.sqrt (h ^ 2 * (∑ x, ‖f x‖ ^ 2) + gridEnergy f) *
        Real.sqrt (h ^ 2 * (∑ x, ‖g x‖ ^ 2) + gridEnergy g))) := by
  have hδ : 0 ≤ δ := (abs_nonneg _).trans (h₁ 0)
  set A : (Site N → ℂ) → Site N ⊕ Site N → ℝ := fun l =>
    Sum.elim (fun x => ‖l (x + (1, 0)) - l x‖ + 5 * h * ‖l (x + (1, 0))‖)
      (fun x => ‖l (x + (0, 1)) - l x‖) with hA
  have hfwd : ∀ (η a b : ℂ), ‖η - 1‖ ≤ 5 * h → ‖η * a - b‖ ≤ ‖a - b‖ + 5 * h * ‖a‖ := by
    intro η a b hη
    have e : η * a - b = (a - b) + (η - 1) * a := by ring
    rw [e]
    refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right hη (norm_nonneg _)
  have hpt : ∀ x, ‖(c₁ x : ℂ) * ((ζ⁻¹ * star (f (x + (1, 0))) - star (f x)) *
          (ζ * g (x + (1, 0)) - g x)) +
        (c₂ x : ℂ) * ((star (f (x + (0, 1))) - star (f x)) * (g (x + (0, 1)) - g x))‖ ≤
      δ * (A f (Sum.inl x) * A g (Sum.inl x)) + δ * (A f (Sum.inr x) * A g (Sum.inr x)) := by
    intro x
    have hb : ‖ζ⁻¹ * star (f (x + (1, 0))) - star (f x)‖ ≤
        ‖f (x + (1, 0)) - f x‖ + 5 * h * ‖f (x + (1, 0))‖ := by
      have := hfwd ζ⁻¹ (star (f (x + (1, 0)))) (star (f x)) hζ'
      rwa [← star_sub, norm_star, norm_star] at this
    have hc : ‖star (f (x + (0, 1))) - star (f x)‖ = ‖f (x + (0, 1)) - f x‖ := by
      rw [← star_sub, norm_star]
    simp only [hA, Sum.elim_inl, Sum.elim_inr]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      refine mul_le_mul (h₁ x) (mul_le_mul hb (hfwd ζ _ _ hζ) (norm_nonneg _) ?_)
        (by positivity) hδ
      positivity
    · rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, hc]
      exact mul_le_mul_of_nonneg_right (h₂ x) (by positivity)
  have hsum : ∑ x, (δ * (A f (Sum.inl x) * A g (Sum.inl x)) +
      δ * (A f (Sum.inr x) * A g (Sum.inr x))) = δ * ∑ i, A f i * A g i := by
    rw [Fintype.sum_sum_type, Finset.sum_add_distrib, mul_add, Finset.mul_sum, Finset.mul_sum]
  refine ((norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => hpt x)).trans ?_
  rw [hsum]
  refine mul_le_mul_of_nonneg_left ?_ hδ
  refine (Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (A f) (A g)).trans ?_
  have h50 : ∀ l : Site N → ℂ, Real.sqrt (∑ i, A l i ^ 2) ≤
      Real.sqrt 50 * Real.sqrt (h ^ 2 * (∑ x, ‖l x‖ ^ 2) + gridEnergy l) := by
    intro l
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 50)]
    exact Real.sqrt_le_sqrt (compare_bond_sq l)
  refine (mul_le_mul (h50 f) (h50 g) (Real.sqrt_nonneg _) (by positivity)).trans (le_of_eq ?_)
  rw [mul_mul_mul_comm, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 50)]

/-! ### The local bounds summed over the square -/

/-- On a square of scaled side at least one, at least `h⁻²` centres lie within scaled distance one
of a given site. -/
private lemma compare_card {h : ℝ} (h0 : 0 < h) (hN : 1 ≤ h * N) (x : Site N) :
    1 ≤ h ^ 2 * ((Finset.univ.filter fun a : Site N => h * torusDist a x ≤ 1).card : ℝ) := by
  set r : ℕ := ⌊1 / h⌋₊ with hr
  set n : ℕ := min N (r + 1) with hn
  have hnN : n ≤ N := min_le_left _ _
  have hhn : 1 ≤ h * n := by
    rcases le_total N (r + 1) with hc | hc
    · rw [hn, min_eq_left hc]
      exact hN
    · rw [hn, min_eq_right hc]
      have h1 := Nat.lt_floor_add_one (1 / h)
      rw [← hr, div_lt_iff₀ h0, mul_comm] at h1
      push_cast
      exact h1.le
  have hr' : h * r ≤ 1 := by
    have h1 := Nat.floor_le (show 0 ≤ 1 / h by positivity)
    rw [← hr, le_div_iff₀ h0, mul_comm] at h1
    exact h1
  have hcard : n * n ≤ (Finset.univ.filter fun a : Site N => h * torusDist a x ≤ 1).card := by
    have h1 : ((Finset.range n ×ˢ Finset.range n).image
        fun p : ℕ × ℕ => x + ((p.1 : ZMod N), (p.2 : ZMod N))) ⊆
        Finset.univ.filter fun a : Site N => h * torusDist a x ≤ 1 := by
      intro a ha
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp ha
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
      have hc : ∀ (y : ZMod N) (i : ℕ), i < n → cyclicDist (y + (i : ZMod N)) y ≤ r := by
        intro y i hi
        unfold cyclicDist
        refine (min_le_left _ _).trans ?_
        rw [add_sub_cancel_left, ZMod.val_natCast_of_lt (lt_of_lt_of_le hi hnN)]
        omega
      have hd : torusDist (x + ((p.1 : ZMod N), (p.2 : ZMod N))) x ≤ r :=
        max_le (hc x.1 p.1 hp.1) (hc x.2 p.2 hp.2)
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hd) h0.le).trans hr'
    refine le_trans (le_of_eq ?_) (Finset.card_le_card h1)
    rw [Finset.card_image_of_injOn, Finset.card_product, Finset.card_range]
    intro p hp p' hp' he
    rw [Finset.mem_coe, Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp hp'
    have he' := add_left_cancel he
    rw [Prod.mk.injEq] at he'
    have hinj : ∀ i j : ℕ, i < n → j < n → (i : ZMod N) = (j : ZMod N) → i = j := by
      intro i j hi hj hij
      have := congrArg ZMod.val hij
      rwa [ZMod.val_natCast_of_lt (lt_of_lt_of_le hi hnN),
        ZMod.val_natCast_of_lt (lt_of_lt_of_le hj hnN)] at this
    exact Prod.ext (hinj _ _ hp.1 hp'.1 he'.1) (hinj _ _ hp.2 hp'.2 he'.2)
  have h2 : (n : ℝ) * n ≤
      ((Finset.univ.filter fun a : Site N => h * torusDist a x ≤ 1).card : ℝ) := by
    exact_mod_cast hcard
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h2 (sq_nonneg h))
  have e : h ^ 2 * ((n : ℝ) * n) = (h * n) * (h * n) := by ring
  rw [e]
  exact one_le_mul_of_one_le_of_one_le hhn hhn

/-- The local bounds (21.6) [eq:W30] summed over the whole square: the constant is not negative,
and the second norms of `V = uY` and of `Q` at mass `h²` are at most `K R²`. -/
private lemma compare_local {h u K : ℝ} (h0 : 0 < h) (hN : 1 ≤ h * N) {Y : Site N → ℝ}
    (hK : CorrLoc K h u Y) :
    0 ≤ K ∧ h ^ 2 * ∑ x, (u * Y x) ^ 2 ≤ K * (h * N) ^ 2 ∧
      h ^ 2 * ∑ x, corrQ h Y x ^ 2 ≤ K * (h * N) ^ 2 := by
  set S : Site N → ℝ := fun x => (u * Y x) ^ 2 + corrQ h Y x ^ 2 with hS
  have hS0 : ∀ x, 0 ≤ S x := fun x => add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hball : ∀ a : Site N, h ^ 2 * ∑ x with h * torusDist a x ≤ 1, S x ≤ K := by
    intro a
    refine le_trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => ?_) (sq_nonneg h))
      (hK a)
    have h4 : ∀ z : ℝ, 0 ≤ z ^ 4 := fun z => Even.pow_nonneg (by decide) z
    simp only [hS]
    linarith [h4 ((Y (x + (1, 0)) - Y x) / h), h4 ((Y (x + (0, 1)) - Y x) / h)]
  have hswap : ∑ a : Site N, ∑ x with h * torusDist a x ≤ 1, S x =
      ∑ x, ((Finset.univ.filter fun a : Site N => h * torusDist a x ≤ 1).card : ℝ) * S x := by
    simp only [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have htot : ∑ x, S x ≤ (N : ℝ) ^ 2 * K := by
    have h1 : ∑ x, S x ≤ h ^ 2 * ∑ a : Site N, ∑ x with h * torusDist a x ≤ 1, S x := by
      rw [hswap, Finset.mul_sum]
      refine Finset.sum_le_sum fun x _ => ?_
      rw [← mul_assoc]
      exact le_mul_of_one_le_left (hS0 x) (compare_card h0 hN x)
    rw [Finset.mul_sum] at h1
    refine h1.trans ((Finset.sum_le_sum fun a _ => hball a).trans (le_of_eq ?_))
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, ZMod.card, nsmul_eq_mul]
    push_cast
    ring
  have hmain : h ^ 2 * ∑ x, S x ≤ K * (h * N) ^ 2 := by
    refine (mul_le_mul_of_nonneg_left htot (sq_nonneg h)).trans (le_of_eq ?_)
    ring
  have hK0 : 0 ≤ K :=
    le_trans (mul_nonneg (sq_nonneg h) (Finset.sum_nonneg fun x _ => hS0 x)) (hball 0)
  refine ⟨hK0, le_trans ?_ hmain, le_trans ?_ hmain⟩
  · exact mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun x _ => le_add_of_nonneg_right (sq_nonneg _)) (sq_nonneg h)
  · exact mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun x _ => le_add_of_nonneg_left (sq_nonneg _)) (sq_nonneg h)

/-! ### The form -/

/-- The form of `𝓑 - (L_τ - m)` with `m = m₀ + q̄`, §21.3 [sub:propagate-3]: the two terms of the
potential enter with their form bounds `a`, `b`, and the replacement of `e^{2Y}`, of the bond
coefficients and of the remainder costs the supremum `t` of `Y`. The norm is of weight `w`; it
bounds the `H¹` norm with the constant `H` and the fourth norm with the constant `K₄`. -/
theorem conj_form_le : ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) [NeZero N] (h u m₀ q t a b K H K₄ : ℝ) (ζ : ℂ)
    (w Y Z : Site N → ℝ), 0 < h → h ≤ 1 / 2 → 1 ≤ h * N → ζ ≠ 0 → ‖ζ - 1‖ ≤ 5 * h →
    ‖ζ⁻¹ - 1‖ ≤ 5 * h → (∀ k, 0 < w k) →
    (∀ x, gridLap Y x / (h * N) ^ 2 + u * Y x = Z x) → (∀ x, |Y x| ≤ t) → t ≤ 1 →
    CorrLoc K h u Y → FormLe h w (fun x => corrQ h Y x - q) a → FormLe h w (fun x => u * Y x) b →
    (∀ f : Site N → ℂ, wForm (h * N) (perW (h * N)) f ≤ H * wForm (h * N) w f) →
    (∀ f : Site N → ℂ, h ^ 2 * ∑ x, ‖f x‖ ^ 4 ≤ K₄ * wForm (h * N) w f ^ 2) →
    ∀ f g : Site N → ℂ, ‖(h : ℂ) ^ 2 * ∑ x, star (f x) *
        (conjOp h ζ m₀ Y Z g x - (annLap h ζ g x - ((m₀ + q : ℝ) : ℂ) * g x))‖ ≤
      (a + b + C * t * ((1 + |m₀|) * H + Real.sqrt (K * K₄) * (h * N))) *
        (Real.sqrt (wForm (h * N) w f) * Real.sqrt (wForm (h * N) w g)) := by
  refine ⟨400, by norm_num, fun N _ h u m₀ q t a b K H K₄ ζ w Y Z h0 _ hN hζ hζ1 hζ2 hw hY hYt
    ht hK ha hb hH hK4 f g => ?_⟩
  have ht0 : 0 ≤ t := (abs_nonneg _).trans (hYt 0)
  have hR0 : 0 ≤ h * N := mul_nonneg h0.le (Nat.cast_nonneg N)
  have hH0 : 0 ≤ H := compare_const_nonneg h0 hw hH
  obtain ⟨hK0, hV, hQ⟩ := compare_local h0 hN hK
  have hF : 0 ≤ wForm (h * N) w f := compare_wForm_nonneg _ hw f
  have hG : 0 ≤ wForm (h * N) w g := compare_wForm_nonneg _ hw g
  -- the coefficients of the bonds and of the potential
  set c₁ : Site N → ℝ := fun x => Real.exp (Y x + Y (x + (1, 0))) - 1 with hc₁
  set c₂ : Site N → ℝ := fun x => Real.exp (Y x + Y (x + (0, 1))) - 1 with hc₂
  set P : Site N → ℝ := fun x =>
    (Real.exp (2 * Y x) - 1) * (m₀ + u * Y x + corrQ h Y x) +
      Real.exp (2 * Y x) * (gridRem Y x / (h * N) ^ 2) with hP
  have hsplit : ∀ x, conjOp h ζ m₀ Y Z g x - (annLap h ζ g x - ((m₀ + q : ℝ) : ℂ) * g x) =
      annDiv h ζ c₁ c₂ g x - (P x : ℂ) * g x - ((u * Y x : ℝ) : ℂ) * g x -
        ((corrQ h Y x - q : ℝ) : ℂ) * g x := by
    intro x
    rw [conj_identity h0.ne' ζ u m₀ hY g x]
    simp only [hP, hc₁, hc₂, corrQ, annDiv, annLap]
    push_cast
    ring
  have hE : (h : ℂ) ^ 2 * ∑ x, star (f x) *
        (conjOp h ζ m₀ Y Z g x - (annLap h ζ g x - ((m₀ + q : ℝ) : ℂ) * g x)) =
      (h : ℂ) ^ 2 * (∑ x, star (f x) * annDiv h ζ c₁ c₂ g x) -
        (h : ℂ) ^ 2 * (∑ x, star (f x) * ((P x : ℂ) * g x)) -
        (h : ℂ) ^ 2 * (∑ x, star (f x) * (((u * Y x : ℝ) : ℂ) * g x)) -
        (h : ℂ) ^ 2 * (∑ x, star (f x) * (((corrQ h Y x - q : ℝ) : ℂ) * g x)) := by
    simp only [hsplit, mul_sub, Finset.sum_sub_distrib]
  -- the bond term
  have hnorm : ∀ l : Site N → ℂ,
      Real.sqrt (h ^ 2 * (∑ x, ‖l x‖ ^ 2) + gridEnergy l) ≤
        Real.sqrt H * Real.sqrt (wForm (h * N) w l) := by
    intro l
    rw [← Real.sqrt_mul hH0, ← wForm_periodic h0]
    exact Real.sqrt_le_sqrt (hH l)
  have hHH : Real.sqrt H * Real.sqrt H = H := Real.mul_self_sqrt hH0
  have hbond : ‖(h : ℂ) ^ 2 * ∑ x, star (f x) * annDiv h ζ c₁ c₂ g x‖ ≤
      350 * t * H * (Real.sqrt (wForm (h * N) w f) * Real.sqrt (wForm (h * N) w g)) := by
    have hc : ∀ x y : Site N, |Real.exp (Y x + Y y) - 1| ≤ 7 * t := fun x y =>
      compare_exp_sub_one ht0 ht ((abs_add_le _ _).trans (by linarith [hYt x, hYt y]))
    rw [annDiv_pair h0.ne' hζ]
    refine (compare_bond h0.le hζ1 hζ2 (δ := 7 * t) (fun x => hc x _) (fun x => hc x _) f g).trans
      ?_
    have h1 := mul_le_mul (hnorm f) (hnorm g) (Real.sqrt_nonneg _)
      (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    rw [mul_mul_mul_comm, hHH] at h1
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (by norm_num))
      (by positivity)).trans (le_of_eq ?_)
    ring
  -- the second norms
  have hmass : h ^ 2 * ∑ x, ‖f x‖ * ‖g x‖ ≤
      H * (Real.sqrt (wForm (h * N) w f) * Real.sqrt (wForm (h * N) w g)) := by
    have h1 : ∀ l : Site N → ℂ, Real.sqrt (h ^ 2 * ∑ x, ‖l x‖ ^ 2) ≤
        Real.sqrt H * Real.sqrt (wForm (h * N) w l) := fun l => by
      refine le_trans (Real.sqrt_le_sqrt ?_) (hnorm l)
      exact le_add_of_nonneg_right (compare_energy_nonneg l)
    refine (compare_cs h (fun x => ‖f x‖) (fun x => ‖g x‖)).trans
      ((mul_le_mul (h1 f) (h1 g) (Real.sqrt_nonneg _)
        (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).trans (le_of_eq ?_))
    rw [mul_mul_mul_comm, hHH]
  have hIV := compare_holder hK0 hR0 hF hG (fun x => u * Y x) f g hV (hK4 f) (hK4 g)
  have hIQ := compare_holder hK0 hR0 hF hG (fun x => corrQ h Y x) f g hQ (hK4 f) (hK4 g)
  -- the potential term
  have hQ0 : ∀ x, 0 ≤ corrQ h Y x := fun x => by
    unfold corrQ gridQuad nbrSum
    positivity
  have hPx : ∀ x, |P x| ≤ 7 * t * |m₀| + 7 * t * |u * Y x| + 71 * t * |corrQ h Y x| := by
    intro x
    have h2Y : |2 * Y x| ≤ 2 * t := by
      rw [abs_mul, abs_two]
      linarith [hYt x]
    have h1 := compare_exp_sub_one ht0 ht h2Y
    have h2 : Real.exp (2 * Y x) ≤ 8 := by
      have h3 := compare_exp_sub_one zero_le_one le_rfl (h2Y.trans (by linarith))
      linarith [(abs_le.mp h3).2]
    have h4 : |m₀ + u * Y x + corrQ h Y x| ≤ |m₀| + |u * Y x| + corrQ h Y x := by
      refine (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) ?_)
      rw [abs_of_nonneg (hQ0 x)]
    have h5 : |gridRem Y x / (h * N) ^ 2| ≤ 8 * t * corrQ h Y x := by
      rw [abs_div, abs_of_nonneg (sq_nonneg (h * N)), corrQ, mul_div_assoc']
      exact div_le_div_of_nonneg_right (rem_le_quad ht hYt x) (sq_nonneg _)
    have h6 : |P x| ≤ 7 * t * (|m₀| + |u * Y x| + corrQ h Y x) + 8 * (8 * t * corrQ h Y x) := by
      simp only [hP]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul]
        exact mul_le_mul h1 h4 (abs_nonneg _) (by positivity)
      · rw [abs_mul, abs_of_pos (Real.exp_pos _)]
        exact mul_le_mul h2 h5 (abs_nonneg _) (by norm_num)
    rw [abs_of_nonneg (hQ0 x)]
    linarith
  have hpot : ‖(h : ℂ) ^ 2 * ∑ x, star (f x) * ((P x : ℂ) * g x)‖ ≤
      7 * t * |m₀| * (h ^ 2 * ∑ x, ‖f x‖ * ‖g x‖) +
        7 * t * (h ^ 2 * ∑ x, |u * Y x| * (‖f x‖ * ‖g x‖)) +
        71 * t * (h ^ 2 * ∑ x, |corrQ h Y x| * (‖f x‖ * ‖g x‖)) := by
    refine (compare_pair_le h P f g).trans ?_
    refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ =>
      mul_le_mul_of_nonneg_right (hPx x) (mul_nonneg (norm_nonneg (f x)) (norm_nonneg (g x))))
      (sq_nonneg h)).trans (le_of_eq ?_)
    simp only [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
    ring
  -- the two terms with form bounds
  have hB : ‖(h : ℂ) ^ 2 * ∑ x, star (f x) * (((u * Y x : ℝ) : ℂ) * g x)‖ ≤
      b * (Real.sqrt (wForm (h * N) w f) * Real.sqrt (wForm (h * N) w g)) := by
    simp only [← mul_assoc (star _)]
    exact hb f g
  have hA : ‖(h : ℂ) ^ 2 * ∑ x, star (f x) * (((corrQ h Y x - q : ℝ) : ℂ) * g x)‖ ≤
      a * (Real.sqrt (wForm (h * N) w f) * Real.sqrt (wForm (h * N) w g)) := by
    simp only [← mul_assoc (star _)]
    exact ha f g
  rw [hE]
  refine (norm_sub_le _ _).trans ((add_le_add ((norm_sub_le _ _).trans (add_le_add
    ((norm_sub_le _ _).trans (add_le_add hbond hpot)) hB)) hA).trans ?_)
  set W := Real.sqrt (wForm (h * N) w f) * Real.sqrt (wForm (h * N) w g) with hW
  have hW0 : 0 ≤ W := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  set D := Real.sqrt (K * K₄) * (h * N) with hD
  have hD0 : 0 ≤ D := mul_nonneg (Real.sqrt_nonneg _) hR0
  have e1 := mul_le_mul_of_nonneg_left hmass (show 0 ≤ 7 * t * |m₀| by positivity)
  have e2 := mul_le_mul_of_nonneg_left hIV (show 0 ≤ 7 * t by positivity)
  have e3 := mul_le_mul_of_nonneg_left hIQ (show 0 ≤ 71 * t by positivity)
  have e4 : 0 ≤ t * H * W := mul_nonneg (mul_nonneg ht0 hH0) hW0
  have e5 : 0 ≤ t * |m₀| * H * W :=
    mul_nonneg (mul_nonneg (mul_nonneg ht0 (abs_nonneg _)) hH0) hW0
  have e6 : 0 ≤ t * D * W := mul_nonneg (mul_nonneg ht0 hD0) hW0
  linear_combination e1 + e2 + e3 + 50 * e4 + 393 * e5 + 322 * e6

end AndersonEdge.Annular
