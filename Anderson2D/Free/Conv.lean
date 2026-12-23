module

public import Anderson2D.Free.Profile

/-!
# Lemma 5: convolution bounds for the column profile

The bounds (12.6)–(12.7) of Lemma 5 for the free kernel and its square, in master form for every
level and at the free root of Lemma 2.
-/

@[expose] public section

open scoped Real
open Filter Topology MeasureTheory
open Anderson2D.Fourier

noncomputable section

namespace Anderson2D.Free

/-! ### Cyclic distances -/

/-- The cyclic distance is the absolute value of the least residue of the difference. -/
private lemma conv_cyclicDist_eq {L : ℕ} [NeZero L] (a b : ZMod L) :
    cyclicDist a b = (a - b).valMinAbs.natAbs := by
  rw [ZMod.valMinAbs_natAbs_eq_min, cyclicDist, ← neg_sub a b]
  rcases eq_or_ne (a - b) 0 with h | h
  · simp [h]
  · rw [ZMod.neg_val, ite_eq_right h]

/-- The cyclic distance is symmetric. -/
private lemma conv_cyclicDist_comm {L : ℕ} [NeZero L] (a b : ZMod L) :
    cyclicDist a b = cyclicDist b a := by
  simp only [cyclicDist, min_comm]

/-- The triangle inequality for the cyclic distance. -/
private lemma conv_cyclicDist_triangle {L : ℕ} [NeZero L] (a b c : ZMod L) :
    cyclicDist a c ≤ cyclicDist a b + cyclicDist b c := by
  rw [conv_cyclicDist_eq, conv_cyclicDist_eq, conv_cyclicDist_eq,
    show a - c = (a - b) + (b - c) by ring]
  exact (ZMod.natAbs_valMinAbs_add_le _ _).trans (Int.natAbs_add_le _ _)

/-- At most `2r` points of `ℤ/L` are at cyclic distance `< r` from `a`. -/
private lemma conv_card_ball {L : ℕ} [NeZero L] (a : ZMod L) (r : ℕ) :
    (Finset.univ.filter fun k : ZMod L => cyclicDist a k < r).card ≤ 2 * r := by
  have hsub : (Finset.univ.filter fun k : ZMod L => cyclicDist a k < r) ⊆
      (Finset.Ioo (-(r : ℤ)) r).image fun v : ℤ => a - (v : ZMod L) := by
    intro k hk
    rw [Finset.mem_filter, conv_cyclicDist_eq] at hk
    rw [Finset.mem_image]
    refine ⟨(a - k).valMinAbs, Finset.mem_Ioo.2 ⟨by omega, by omega⟩, ?_⟩
    rw [ZMod.coe_valMinAbs]
    ring
  refine (Finset.card_le_card hsub).trans (Finset.card_image_le.trans ?_)
  rw [Int.card_Ioo]
  omega

/-- The real count of the points at cyclic distance `< r` from `c` and `< r'` from `d`: at most
`2 min(r, r')`, and none unless `c` and `d` are at cyclic distance `< r + r'`. -/
private lemma conv_sum_strip {L : ℕ} [NeZero L] (c d : ZMod L) (r r' : ℕ) :
    (∑ j : ZMod L, if cyclicDist c j < r ∧ cyclicDist j d < r' then (1 : ℝ) else 0) ≤
        2 * min (r : ℝ) r' ∧
      (r + r' ≤ cyclicDist c d →
        (∑ j : ZMod L, if cyclicDist c j < r ∧ cyclicDist j d < r' then (1 : ℝ) else 0) = 0) := by
  rw [Finset.sum_boole]
  refine ⟨?_, fun h => ?_⟩
  · have h1 : (Finset.univ.filter fun j : ZMod L =>
        cyclicDist c j < r ∧ cyclicDist j d < r').card ≤ 2 * min r r' := by
      rcases le_total r r' with hr | hr
      · rw [min_eq_left hr]
        refine (Finset.card_le_card fun j hj => ?_).trans (conv_card_ball c r)
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        exact hj.1
      · rw [min_eq_right hr]
        refine (Finset.card_le_card fun j hj => ?_).trans (conv_card_ball d r')
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        rw [conv_cyclicDist_comm]
        exact hj.2
    have h2 : ((2 * min r r' : ℕ) : ℝ) = 2 * min (r : ℝ) r' := by push_cast; rfl
    rw [← h2]
    exact_mod_cast h1
  · have he : (Finset.univ.filter fun j : ZMod L =>
        cyclicDist c j < r ∧ cyclicDist j d < r') = ∅ := by
      refine Finset.filter_false_of_mem fun j _ hj => ?_
      have := conv_cyclicDist_triangle c j d
      omega
    rw [he, Finset.card_empty, Nat.cast_zero]

/-! ### Sums over the sites in the coordinates `j`, `n` -/

/-- In `ℤ/L` the equation `a + a = c` has at most two solutions. -/
private lemma conv_card_double {L : ℕ} [NeZero L] (c : ZMod L) :
    (Finset.univ.filter fun a : ZMod L => a + a = c).card ≤ 2 := by
  rcases (Finset.univ.filter fun a : ZMod L => a + a = c).eq_empty_or_nonempty with h | ⟨a₀, ha₀⟩
  · rw [h]
    simp
  rw [Finset.mem_filter] at ha₀
  have hsub : (Finset.univ.filter fun a : ZMod L => a + a = c) ⊆
      ({0, L / 2} : Finset ℕ).image fun k : ℕ => a₀ + (k : ZMod L) := by
    intro a ha
    rw [Finset.mem_filter] at ha
    rw [Finset.mem_image]
    have h2 : (a - a₀) + (a - a₀) = 0 := by
      rw [show (a - a₀) + (a - a₀) = (a + a) - (a₀ + a₀) by ring, ha.2, ha₀.2, sub_self]
    have hv := congrArg ZMod.val h2
    rw [ZMod.val_add, ZMod.val_zero] at hv
    have hlt := (a - a₀).val_lt
    refine ⟨(a - a₀).val, ?_, by rw [ZMod.natCast_zmod_val]; ring⟩
    have hdvd := Nat.dvd_of_mod_eq_zero hv
    obtain ⟨q, hq⟩ := hdvd
    have hq2 : q < 2 := by
      by_contra hq2
      have : L * 2 ≤ L * q := Nat.mul_le_mul_left L (by omega)
      omega
    rw [Finset.mem_insert, Finset.mem_singleton]
    interval_cases q <;> omega
  refine (Finset.card_le_card hsub).trans (Finset.card_image_le.trans ?_)
  exact Finset.card_insert_le _ _

/-- A sum over the sites of a nonnegative function of `(j, n) = (y₁ + y₂, y₁ − y₂)` is at most
twice its sum over all pairs. -/
private lemma conv_sum_sites {L : ℕ} [NeZero L] (F : ZMod L × ZMod L → ℝ) (hF : ∀ p, 0 ≤ F p) :
    ∑ y : Site L, F (y.1 + y.2, y.1 - y.2) ≤ 2 * ∑ p : ZMod L × ZMod L, F p := by
  classical
  set φ : Site L → ZMod L × ZMod L := fun y => (y.1 + y.2, y.1 - y.2) with hφ
  have hfib : ∀ p : ZMod L × ZMod L, (Finset.univ.filter fun y : Site L => φ y = p).card ≤ 2 := by
    intro p
    have hsub : (Finset.univ.filter fun y : Site L => φ y = p) ⊆
        (Finset.univ.filter fun a : ZMod L => a + a = p.1 + p.2).image
          fun a : ZMod L => (a, p.1 - a) := by
      intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hφ, Prod.ext_iff] at hy
      rw [Finset.mem_image]
      refine ⟨y.1, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [← hy.1, ← hy.2]
        ring
      · rw [← hy.1]
        ext <;> simp
    exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (conv_card_double _))
  calc ∑ y : Site L, F (φ y)
      = ∑ p : ZMod L × ZMod L, ∑ y ∈ Finset.univ.filter (fun y : Site L => φ y = p), F (φ y) :=
        (Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _).symm
    _ = ∑ p : ZMod L × ZMod L,
          ((Finset.univ.filter fun y : Site L => φ y = p).card : ℝ) * F p := by
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.sum_congr rfl fun y hy => by rw [(Finset.mem_filter.1 hy).2],
          Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ p : ZMod L × ZMod L, 2 * F p :=
        Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_right (by exact_mod_cast hfib p) (hF p)
    _ = 2 * ∑ p : ZMod L × ZMod L, F p := (Finset.mul_sum _ _ _).symm

/-! ### Rectangle densities -/

/-- The rectangle density `1[|j(x−y)| < 2^i, |n(x−y)| < 2^l]/(η 2^{i+l})` at the index `I = (i, l)`
in the proof of Lemma 5 [fr:conv], `j = x₁ + x₂`, `n = x₁ − x₂`, cyclic distances. -/
def conv_rect (L : ℕ) [NeZero L] (η : ℝ) (I : ℕ × ℕ) (x y : Site L) : ℝ :=
  if cyclicDist (x.1 + x.2) (y.1 + y.2) < 2 ^ I.1 ∧ cyclicDist (x.1 - x.2) (y.1 - y.2) < 2 ^ I.2
  then (η * 2 ^ (I.1 + I.2))⁻¹ else 0

/-- The index `(max(i, i') + 1, max(l, l') + 1)` of the rectangle that dominates the convolution of
the rectangles of indices `(i, l)` and `(i', l')`. -/
def conv_join (I J : ℕ × ℕ) : ℕ × ℕ := (max I.1 J.1 + 1, max I.2 J.2 + 1)

/-- The rectangle density is nonnegative. -/
private lemma conv_rect_nonneg {L : ℕ} [NeZero L] {η : ℝ} (hη : 0 ≤ η) (I : ℕ × ℕ)
    (x y : Site L) : 0 ≤ conv_rect L η I x y := by
  unfold conv_rect
  split_ifs
  · positivity
  · exact le_rfl

/-- The rectangle density is symmetric. -/
private lemma conv_rect_comm {L : ℕ} [NeZero L] (η : ℝ) (I : ℕ × ℕ) (x y : Site L) :
    conv_rect L η I x y = conv_rect L η I y x := by
  simp only [conv_rect, conv_cyclicDist_comm (x.1 + x.2), conv_cyclicDist_comm (x.1 - x.2)]

/-- `μ`-convolution of two rectangle densities:
`η Σ_y R_I(x, y) R_J(y, w) ≤ 32 R_{I ∨ J + 1}(x, w)`. -/
private lemma conv_rect_conv {L : ℕ} [NeZero L] {η : ℝ} (hη : 0 < η) (I J : ℕ × ℕ)
    (x w : Site L) :
    η * ∑ y : Site L, conv_rect L η I x y * conv_rect L η J y w ≤
      32 * conv_rect L η (conv_join I J) x w := by
  set c : ℝ := (η * 2 ^ (I.1 + I.2))⁻¹ * (η * 2 ^ (J.1 + J.2))⁻¹ with hc
  set f : ZMod L → ℝ := fun j => if cyclicDist (x.1 + x.2) j < 2 ^ I.1 ∧
    cyclicDist j (w.1 + w.2) < 2 ^ J.1 then 1 else 0 with hf
  set g : ZMod L → ℝ := fun n => if cyclicDist (x.1 - x.2) n < 2 ^ I.2 ∧
    cyclicDist n (w.1 - w.2) < 2 ^ J.2 then 1 else 0 with hg
  have hf0 : ∀ j, 0 ≤ f j := fun j => by simp only [hf]; split_ifs <;> norm_num
  have hg0 : ∀ n, 0 ≤ g n := fun n => by simp only [hg]; split_ifs <;> norm_num
  have hterm : ∀ y : Site L, conv_rect L η I x y * conv_rect L η J y w =
      c * (f (y.1 + y.2) * g (y.1 - y.2)) := fun y => by
    simp only [conv_rect, hc, hf, hg]
    split_ifs <;> first | (exfalso; tauto) | ring
  have hsum : ∑ y : Site L, conv_rect L η I x y * conv_rect L η J y w ≤
      c * (2 * ((∑ j : ZMod L, f j) * ∑ n : ZMod L, g n)) := by
    rw [Finset.sum_congr rfl fun y _ => hterm y, ← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine (conv_sum_sites (fun p => f p.1 * g p.2) fun p => mul_nonneg (hf0 _) (hg0 _)).trans ?_
    simp only [Fintype.sum_prod_type, Fintype.sum_mul_sum, le_refl]
  have h1 := conv_sum_strip (x.1 + x.2) (w.1 + w.2) (2 ^ I.1) (2 ^ J.1)
  have h2 := conv_sum_strip (x.1 - x.2) (w.1 - w.2) (2 ^ I.2) (2 ^ J.2)
  push_cast at h1 h2
  have hpow : ∀ a b : ℕ, 2 ^ a + 2 ^ b ≤ 2 ^ (max a b + 1) := fun a b => by
    have ha : 2 ^ a ≤ 2 ^ (max a b) := Nat.pow_le_pow_right two_pos (le_max_left _ _)
    have hb : 2 ^ b ≤ 2 ^ (max a b) := Nat.pow_le_pow_right two_pos (le_max_right _ _)
    have he : 2 ^ (max a b + 1) = 2 * 2 ^ (max a b) := by ring
    omega
  have hmin : ∀ a b : ℕ, min ((2 : ℝ) ^ a) (2 ^ b) * 2 ^ (max a b) =
      2 ^ a * 2 ^ b := fun a b => by
    rcases le_total a b with hab | hab
    · rw [max_eq_right hab, min_eq_left (pow_le_pow_right₀ (by norm_num) hab)]
    · rw [max_eq_left hab, min_eq_right (pow_le_pow_right₀ (by norm_num) hab), mul_comm]
  have hc0 : 0 ≤ c := by positivity
  by_cases hb : cyclicDist (x.1 + x.2) (w.1 + w.2) < 2 ^ (max I.1 J.1 + 1) ∧
      cyclicDist (x.1 - x.2) (w.1 - w.2) < 2 ^ (max I.2 J.2 + 1)
  · have hR : conv_rect L η (conv_join I J) x w =
        (η * 2 ^ (max I.1 J.1 + 1 + (max I.2 J.2 + 1)))⁻¹ := by
      simp only [conv_rect, conv_join]
      exact ite_eq_left hb
    rw [hR]
    have hfg : (∑ j : ZMod L, f j) * ∑ n : ZMod L, g n ≤
        (2 * min ((2 : ℝ) ^ I.1) (2 ^ J.1)) *
          (2 * min ((2 : ℝ) ^ I.2) (2 ^ J.2)) :=
      mul_le_mul h1.1 h2.1 (Finset.sum_nonneg fun n _ => hg0 n) (by positivity)
    calc η * ∑ y : Site L, conv_rect L η I x y * conv_rect L η J y w
        ≤ η * (c * (2 * ((2 * min ((2 : ℝ) ^ I.1) (2 ^ J.1)) *
          (2 * min ((2 : ℝ) ^ I.2) (2 ^ J.2))))) :=
          mul_le_mul_of_nonneg_left (hsum.trans (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hfg (by norm_num)) hc0)) hη.le
      _ = 32 * (η * 2 ^ (max I.1 J.1 + 1 + (max I.2 J.2 + 1)))⁻¹ := by
          have e1 := hmin I.1 J.1
          have e2 := hmin I.2 J.2
          rw [hc]
          have hP : (0 : ℝ) < 2 ^ (max I.1 J.1) := by positivity
          have hQ : (0 : ℝ) < 2 ^ (max I.2 J.2) := by positivity
          have hm1 : 0 < min ((2 : ℝ) ^ I.1) (2 ^ J.1) :=
            lt_min (by positivity) (by positivity)
          have hm2 : 0 < min ((2 : ℝ) ^ I.2) (2 ^ J.2) :=
            lt_min (by positivity) (by positivity)
          have e3 : (η * 2 ^ (I.1 + I.2))⁻¹ * (η * 2 ^ (J.1 + J.2))⁻¹ =
              (η * η * ((min ((2 : ℝ) ^ I.1) (2 ^ J.1) * 2 ^ (max I.1 J.1)) *
                (min ((2 : ℝ) ^ I.2) (2 ^ J.2) * 2 ^ (max I.2 J.2))))⁻¹ := by
            rw [e1, e2, ← mul_inv, pow_add, pow_add]
            ring_nf
          rw [e3, show (2 : ℝ) ^ (max I.1 J.1 + 1 + (max I.2 J.2 + 1)) =
              4 * (2 ^ (max I.1 J.1) * 2 ^ (max I.2 J.2)) by ring]
          field_simp
          ring
  · have hR : conv_rect L η (conv_join I J) x w = 0 := by
      simp only [conv_rect, conv_join]
      exact ite_eq_right hb
    rw [hR, mul_zero]
    have hz : (∑ j : ZMod L, f j) * ∑ n : ZMod L, g n = 0 := by
      rcases not_and_or.1 hb with hb | hb
      · rw [h1.2 (by have := hpow I.1 J.1; omega), zero_mul]
      · rw [h2.2 (by have := hpow I.2 J.2; omega), mul_zero]
    rw [hz, mul_zero, mul_zero] at hsum
    exact mul_nonpos_of_nonneg_of_nonpos hη.le hsum

/-! ### Geometric sums -/

/-- A sum of `r^{f(i)}` with `f` injective is at most `(1 − r)⁻¹`. -/
private lemma conv_geom_inj {ι : Type*} {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1)
    (s : Finset ι) (f : ι → ℕ) (hf : Set.InjOn f s) : ∑ i ∈ s, r ^ f i ≤ (1 - r)⁻¹ := by
  classical
  rw [← Finset.sum_image hf]
  exact sum_le_hasSum _ (fun i _ => pow_nonneg h0 _) (hasSum_geometric_of_lt_one h0 h1)

/-- The two-sided geometric sum `Σ_{n ∈ s} r^{|n + k|} ≤ 2(1 − r)⁻¹`. -/
private lemma conv_geom_abs {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) (k : ℤ) (s : Finset ℕ) :
    ∑ n ∈ s, r ^ ((n : ℤ) + k).natAbs ≤ 2 * (1 - r)⁻¹ := by
  rw [← Finset.sum_filter_add_sum_filter_not s (fun n : ℕ => 0 ≤ (n : ℤ) + k)]
  have e1 := conv_geom_inj h0 h1 (s.filter fun n : ℕ => 0 ≤ (n : ℤ) + k)
    (fun n : ℕ => ((n : ℤ) + k).natAbs) fun n hn m hm h => by
      simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hn hm
      simp only at h
      omega
  have e2 := conv_geom_inj h0 h1 (s.filter fun n : ℕ => ¬ 0 ≤ (n : ℤ) + k)
    (fun n : ℕ => ((n : ℤ) + k).natAbs) fun n hn m hm h => by
      simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hn hm
      simp only at h
      omega
  linarith

/-- `2 max(a, b) = a + b + |a − b|`. -/
private lemma conv_two_max (a b : ℕ) : 2 * max a b = a + b + ((a : ℤ) - b).natAbs := by
  omega

/-! ### The Gram bound -/

/-- The overlap of two rectangle densities at one centre:
`η Σ_x R_I(x, u) R_J(x, u) ≤ 8/(η 2^{max(i,i') + max(l,l')})`. -/
private lemma conv_rect_overlap {L : ℕ} [NeZero L] {η : ℝ} (hη : 0 < η) (I J : ℕ × ℕ)
    (u : Site L) :
    η * ∑ x : Site L, conv_rect L η I x u * conv_rect L η J x u ≤
      8 / (η * 2 ^ (max I.1 J.1 + max I.2 J.2)) := by
  have h := conv_rect_conv hη I J u u
  simp_rw [conv_rect_comm η I _ u]
  refine h.trans_eq ?_
  have hd : ∀ a : ZMod L, cyclicDist a a = 0 := fun a => by simp [cyclicDist]
  have hc : conv_rect L η (conv_join I J) u u =
      (η * 2 ^ (max I.1 J.1 + 1 + (max I.2 J.2 + 1)))⁻¹ := by
    simp only [conv_rect, conv_join, hd]
    exact ite_eq_left ⟨Nat.two_pow_pos _, Nat.two_pow_pos _⟩
  rw [hc, show max I.1 J.1 + 1 + (max I.2 J.2 + 1) = (max I.1 J.1 + max I.2 J.2) + 2 by ring,
    pow_add]
  field_simp
  norm_num

/-- The Schur step of the Gram bound: `D_I D_J/2^{M} ≤ ((A_I + A_J)/2) ρ^{d}` with
`A_I = D_I²/2^{i+l}`, `M = max(i,i') + max(l,l')`, `d = |i − i'| + |l − l'|`, `ρ² = 1/2`. -/
private lemma conv_schur_pair (I J : ℕ × ℕ) (a b : ℝ) :
    a * b / 2 ^ (max I.1 J.1 + max I.2 J.2) ≤
      (a ^ 2 / 2 ^ (I.1 + I.2) + b ^ 2 / 2 ^ (J.1 + J.2)) / 2 *
        Real.sqrt 2⁻¹ ^ (((I.1 : ℤ) - J.1).natAbs + ((I.2 : ℤ) - J.2).natAbs) := by
  set d : ℕ := ((I.1 : ℤ) - J.1).natAbs + ((I.2 : ℤ) - J.2).natAbs with hd
  have hM : 2 * (max I.1 J.1 + max I.2 J.2) = (I.1 + I.2) + (J.1 + J.2) + d := by
    have := conv_two_max I.1 J.1
    have := conv_two_max I.2 J.2
    omega
  clear_value d
  set ρ : ℝ := Real.sqrt 2⁻¹ with hρ
  have hρ2 : (ρ ^ d) ^ 2 * 2 ^ d = 1 := by
    rw [← pow_mul, mul_comm d 2, pow_mul, hρ, Real.sq_sqrt (by norm_num), ← mul_pow]
    norm_num
  have hρ0 : 0 ≤ ρ := Real.sqrt_nonneg _
  clear_value ρ
  have hP : (0 : ℝ) < 2 ^ (I.1 + I.2) := by positivity
  have hQ : (0 : ℝ) < 2 ^ (J.1 + J.2) := by positivity
  have hR : (0 : ℝ) < 2 ^ d := by positivity
  have hX : ((2 : ℝ) ^ (max I.1 J.1 + max I.2 J.2)) ^ 2 =
      2 ^ (I.1 + I.2) * 2 ^ (J.1 + J.2) * 2 ^ d := by
    rw [← pow_mul, mul_comm, hM, pow_add, pow_add]
  refine le_of_pow_le_pow_left₀ two_ne_zero
    (mul_nonneg (by positivity) (pow_nonneg hρ0 _)) ?_
  set A := a ^ 2 / 2 ^ (I.1 + I.2) with hA
  set B := b ^ 2 / 2 ^ (J.1 + J.2) with hB
  have hl : (a * b / 2 ^ (max I.1 J.1 + max I.2 J.2)) ^ 2 = A * B * (ρ ^ d) ^ 2 := by
    rw [div_pow, hX, hA, hB, eq_inv_of_mul_eq_one_left hρ2]
    field_simp
  rw [hl, mul_pow]
  have hAB : A * B ≤ ((A + B) / 2) ^ 2 := by nlinarith [sq_nonneg (A - B)]
  exact mul_le_mul_of_nonneg_right hAB (by positivity)

/-- The Gram bound for a nonnegative combination of rectangle densities at the centre `u`:
`‖Σ_I D_I R_I(·, u)‖²_{2,μ} ≤ 8K² Σ_I D_I²/(η 2^{i+l})`, `K = 2(1 − 2^{−1/2})⁻¹`. -/
private lemma conv_gram {L : ℕ} [NeZero L] {η : ℝ} (hη : 0 < η) (u : Site L)
    (t : Finset (ℕ × ℕ)) (D : ℕ × ℕ → ℝ) (hD : ∀ I, 0 ≤ D I) :
    η * ∑ x : Site L, (∑ I ∈ t, D I * conv_rect L η I x u) ^ 2 ≤
      8 * (2 * (1 - Real.sqrt 2⁻¹)⁻¹) ^ 2 * ∑ I ∈ t, D I ^ 2 / (η * 2 ^ (I.1 + I.2)) := by
  set ρ : ℝ := Real.sqrt 2⁻¹ with hρ
  have hρ0 : 0 ≤ ρ := Real.sqrt_nonneg _
  have hρ1 : ρ < 1 := by
    rw [hρ, Real.sqrt_lt' one_pos]
    norm_num
  set K : ℝ := 2 * (1 - ρ)⁻¹ with hK
  set d : ℕ × ℕ → ℕ × ℕ → ℕ := fun I J =>
    ((I.1 : ℤ) - J.1).natAbs + ((I.2 : ℤ) - J.2).natAbs with hd
  set A : ℕ × ℕ → ℝ := fun I => D I ^ 2 / 2 ^ (I.1 + I.2) with hA
  have hA0 : ∀ I, 0 ≤ A I := fun I => by positivity
  have hrow : ∀ I : ℕ × ℕ, ∑ J ∈ t, ρ ^ d I J ≤ K ^ 2 := by
    intro I
    have hsub : t ⊆ t.image Prod.fst ×ˢ t.image Prod.snd := fun J hJ =>
      Finset.mem_product.2 ⟨Finset.mem_image_of_mem _ hJ, Finset.mem_image_of_mem _ hJ⟩
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => pow_nonneg hρ0 _).trans ?_
    rw [Finset.sum_product]
    simp only [hd, pow_add]
    rw [← Finset.sum_mul_sum, sq]
    have e : ∀ (a : ℕ) (s : Finset ℕ), ∑ j ∈ s, ρ ^ ((a : ℤ) - j).natAbs ≤ K := fun a s => by
      refine (Finset.sum_congr rfl fun j _ => ?_).trans_le (conv_geom_abs hρ0 hρ1 (-a) s)
      congr 1
      omega
    exact mul_le_mul (e _ _) (e _ _) (Finset.sum_nonneg fun _ _ => pow_nonneg hρ0 _)
      (by positivity)
  calc η * ∑ x : Site L, (∑ I ∈ t, D I * conv_rect L η I x u) ^ 2
      = ∑ I ∈ t, ∑ J ∈ t, D I * D J *
          (η * ∑ x : Site L, conv_rect L η I x u * conv_rect L η J x u) := by
        simp_rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun I _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun J _ => Finset.sum_congr rfl fun x _ => ?_
        ring
    _ ≤ ∑ I ∈ t, ∑ J ∈ t, D I * D J * (8 / (η * 2 ^ (max I.1 J.1 + max I.2 J.2))) :=
        Finset.sum_le_sum fun I _ => Finset.sum_le_sum fun J _ =>
          mul_le_mul_of_nonneg_left (conv_rect_overlap hη I J u)
            (mul_nonneg (hD I) (hD J))
    _ ≤ ∑ I ∈ t, ∑ J ∈ t, 8 / η * ((A I + A J) / 2 * ρ ^ d I J) := by
        refine Finset.sum_le_sum fun I _ => Finset.sum_le_sum fun J _ => ?_
        have h := conv_schur_pair I J (D I) (D J)
        calc D I * D J * (8 / (η * 2 ^ (max I.1 J.1 + max I.2 J.2)))
            = 8 / η * (D I * D J / 2 ^ (max I.1 J.1 + max I.2 J.2)) := by
              field_simp
          _ ≤ 8 / η * ((A I + A J) / 2 * ρ ^ d I J) :=
              mul_le_mul_of_nonneg_left h (by positivity)
    _ = 8 / η * ∑ I ∈ t, A I * ∑ J ∈ t, ρ ^ d I J := by
        simp_rw [← Finset.mul_sum]
        congr 1
        have hsym : ∀ I J, d I J = d J I := fun I J => by simp only [hd]; omega
        have e1 : ∑ I ∈ t, ∑ J ∈ t, A J * ρ ^ d I J = ∑ I ∈ t, ∑ J ∈ t, A I * ρ ^ d I J := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun J _ => by rw [hsym]
        have e2 : ∑ I ∈ t, ∑ J ∈ t, (A I + A J) / 2 * ρ ^ d I J =
            ((∑ I ∈ t, ∑ J ∈ t, A I * ρ ^ d I J) + ∑ I ∈ t, ∑ J ∈ t, A J * ρ ^ d I J) / 2 := by
          rw [← Finset.sum_add_distrib, Finset.sum_div]
          refine Finset.sum_congr rfl fun I _ => ?_
          rw [← Finset.sum_add_distrib, Finset.sum_div]
          exact Finset.sum_congr rfl fun J _ => by ring
        rw [e2, e1]
        simp_rw [Finset.mul_sum]
        ring
    _ ≤ 8 / η * ∑ I ∈ t, A I * K ^ 2 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun I _ =>
          mul_le_mul_of_nonneg_left (hrow I) (hA0 I)) (by positivity)
    _ = 8 * K ^ 2 * ∑ I ∈ t, D I ^ 2 / (η * 2 ^ (I.1 + I.2)) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun I _ => ?_
        simp only [hA]
        field_simp

/-! ### The rectangle coefficients -/

/-- The weight `θ(t) = min(t^{1/2}, t^{1/16})` of the rectangle coefficients in the proof of
Lemma 5 [fr:conv]. -/
def conv_theta (t : ℝ) : ℝ := min (Real.sqrt t) (t ^ (1 / 16 : ℝ))

/-- The weight is nonnegative. -/
private lemma conv_theta_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ conv_theta t :=
  le_min (Real.sqrt_nonneg _) (Real.rpow_nonneg ht _)

/-- `p(r)² t ≤ 4θ(t)` for `0 < t ≤ 4r`. -/
private lemma conv_profile_weight {R r t : ℝ} (hR : 0 < R) (hr : 0 < r) (ht : 0 < t)
    (htr : t ≤ 4 * r) : convProfile R r ^ 2 * t ≤ 4 * conv_theta t := by
  obtain ⟨hlo, hp1⟩ := convProfile_bounds R hR r hr (1 / 4) ⟨by norm_num, by norm_num⟩
  obtain ⟨-, hp2⟩ := convProfile_bounds R hR r hr (1 / 2) ⟨by norm_num, by norm_num⟩
  set P := convProfile R r with hP
  have hP0 : 0 ≤ P := (le_min (Real.rpow_nonneg hr.le _) (inv_nonneg.2 hr.le)).trans hlo
  have h4 : P ^ 4 ≤ r⁻¹ := by
    refine (pow_le_pow_left₀ hP0 hp1 4).trans_eq ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul hr.le]
    norm_num [Real.rpow_neg_one]
  have h2 : P ^ 2 ≤ r⁻¹ := by
    refine (pow_le_pow_left₀ hP0 hp2 2).trans_eq ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul hr.le]
    norm_num [Real.rpow_neg_one]
  have htr' : r⁻¹ * t ≤ 4 := by
    rw [inv_mul_le_iff₀ hr]
    linarith
  have hB : P ^ 2 * t ≤ 4 := (mul_le_mul_of_nonneg_right h2 ht.le).trans htr'
  have hA : P ^ 2 * t ≤ 2 * Real.sqrt t := by
    rw [show 2 * Real.sqrt t = Real.sqrt (4 * t) by
      rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]]
    refine Real.le_sqrt_of_sq_le ?_
    calc (P ^ 2 * t) ^ 2 = P ^ 4 * t * t := by ring
      _ ≤ r⁻¹ * t * t := by gcongr
      _ ≤ 4 * t := by nlinarith
  have hB' : P ^ 2 * t ≤ 4 * t ^ (1 / 16 : ℝ) := by
    rcases le_or_gt t 1 with h1 | h1
    · have : Real.sqrt t ≤ t ^ (1 / 16 : ℝ) := by
        rw [Real.sqrt_eq_rpow]
        exact Real.rpow_le_rpow_of_exponent_ge ht h1 (by norm_num)
      linarith [Real.sqrt_nonneg t]
    · have : 1 ≤ t ^ (1 / 16 : ℝ) := Real.one_le_rpow h1.le (by norm_num)
      linarith
  rw [conv_theta, mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 4)]
  exact le_min (by linarith [Real.sqrt_nonneg t]) hB'

/-- `t ≤ 4Tθ(t)` for `0 < t ≤ 4T` and `T ≥ 1`. -/
private lemma conv_one_weight {T t : ℝ} (hT : 1 ≤ T) (ht : 0 < t) (htT : t ≤ 4 * T) :
    t ≤ 4 * T * conv_theta t := by
  have hs : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt ht.le
  have hs0 := Real.sqrt_nonneg t
  rw [conv_theta, mul_min_of_nonneg _ _ (by linarith : (0 : ℝ) ≤ 4 * T)]
  rcases le_or_gt t 1 with h1 | h1
  · have hs1 : Real.sqrt t ≤ 1 := Real.sqrt_le_one.mpr h1
    have h16 : Real.sqrt t ≤ t ^ (1 / 16 : ℝ) := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_ge ht h1 (by norm_num)
    refine le_min (by nlinarith) (by nlinarith)
  · have hs1 : Real.sqrt t ≤ t := by nlinarith [Real.one_le_sqrt.2 h1.le]
    have h16 : 1 ≤ t ^ (1 / 16 : ℝ) := Real.one_le_rpow h1.le (by norm_num)
    refine le_min (by nlinarith) (by nlinarith)

/-- A nonnegative quantity `v` with `v t ≤ cθ(t)` at every `0 < t ≤ 4ρ_y(x)` is dominated by the
rectangle combination `c Σ_I θ(η 2^{i+l}) R_I(x, y)` over `0 ≤ i, l < L + 2`. -/
private lemma conv_majorant {L : ℕ} [NeZero L] {η : ℝ} (hη : 0 < η) (x y : Site L) {v c : ℝ}
    (hc : 0 ≤ c)
    (h : ∀ t : ℝ, 0 < t → t ≤ 4 * (η * crossWeight L x y) → v * t ≤ c * conv_theta t) :
    v ≤ c * ∑ I ∈ Finset.range (L + 2) ×ˢ Finset.range (L + 2),
      conv_theta (η * 2 ^ (I.1 + I.2)) * conv_rect L η I x y := by
  set a := cyclicDist (x.1 + x.2) (y.1 + y.2) with ha
  set b := cyclicDist (x.1 - x.2) (y.1 - y.2) with hb
  have hι : ∀ n : ℕ, n < 2 ^ (Nat.log 2 (n + 1) + 1) ∧
      2 ^ (Nat.log 2 (n + 1) + 1) ≤ 2 * (n + 1) := fun n => by
    have h1 := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (n + 1)
    have h2 := Nat.pow_log_le_self 2 (by omega : n + 1 ≠ 0)
    rw [Nat.succ_eq_add_one] at h1
    refine ⟨by omega, ?_⟩
    rw [pow_succ]
    omega
  have hcd : ∀ a b : ZMod L, cyclicDist a b < L := fun a b =>
    (min_le_left _ _).trans_lt (ZMod.val_lt _)
  have hlog : ∀ n, n < L → Nat.log 2 (n + 1) + 1 < L + 2 := fun n hn => by
    have := Nat.log_le_self 2 (n + 1)
    omega
  set I : ℕ × ℕ := (Nat.log 2 (a + 1) + 1, Nat.log 2 (b + 1) + 1) with hI
  have hIS : I ∈ Finset.range (L + 2) ×ˢ Finset.range (L + 2) := by
    simp only [Finset.mem_product, Finset.mem_range, hI]
    exact ⟨hlog a (hcd _ _), hlog b (hcd _ _)⟩
  set t : ℝ := η * 2 ^ (I.1 + I.2) with ht
  have ht0 : 0 < t := by positivity
  have htw : t ≤ 4 * (η * crossWeight L x y) := by
    have h1 : (2 : ℝ) ^ I.1 ≤ 2 * ((a : ℝ) + 1) := by exact_mod_cast (hι a).2
    have h2 : (2 : ℝ) ^ I.2 ≤ 2 * ((b : ℝ) + 1) := by exact_mod_cast (hι b).2
    have h3 := mul_le_mul h1 h2 (by positivity) (by positivity)
    rw [ht, pow_add, crossWeight, ← ha, ← hb]
    nlinarith
  have hR : conv_rect L η I x y = t⁻¹ := by
    simp only [conv_rect]
    exact ite_eq_left ⟨(hι a).1, (hι b).1⟩
  calc v = v * t * t⁻¹ := by field_simp
    _ ≤ c * conv_theta t * t⁻¹ :=
        mul_le_mul_of_nonneg_right (h t ht0 htw) (inv_nonneg.2 ht0.le)
    _ = c * (conv_theta t * conv_rect L η I x y) := by rw [hR]; ring
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left ?_ hc
        exact Finset.single_le_sum (f := fun J : ℕ × ℕ =>
          conv_theta (η * 2 ^ (J.1 + J.2)) * conv_rect L η J x y)
          (fun J _ => mul_nonneg (conv_theta_nonneg (by positivity))
            (conv_rect_nonneg hη.le _ _ _)) hIS

/-- `(2^n)^a = (2^a)^n`. -/
private lemma conv_two_rpow (n : ℕ) (a : ℝ) : ((2 : ℝ) ^ n) ^ a = ((2 : ℝ) ^ a) ^ n := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm, Real.rpow_mul (by norm_num),
    Real.rpow_natCast]

/-- `Σ_{j < i, j' < l} (η 2^{j+j'})^a ≤ (2^a − 1)^{−2} (η 2^{i+l})^a` for `a > 0`. -/
private lemma conv_cumul {a η : ℝ} (ha : 0 < a) (hη : 0 ≤ η) (I : ℕ × ℕ) :
    ∑ J ∈ Finset.range I.1 ×ˢ Finset.range I.2, (η * 2 ^ (J.1 + J.2)) ^ a ≤
      ((2 : ℝ) ^ a - 1)⁻¹ ^ 2 * (η * 2 ^ (I.1 + I.2)) ^ a := by
  set q : ℝ := (2 : ℝ) ^ a with hq
  have hq1 : 1 < q := Real.one_lt_rpow (by norm_num) ha
  have hq0 : 0 < (q - 1)⁻¹ := inv_pos.2 (by linarith)
  have e : ∀ n : ℕ, (η * 2 ^ n) ^ a = η ^ a * q ^ n := fun n => by
    rw [Real.mul_rpow hη (by positivity), conv_two_rpow]
  have hg : ∀ n : ℕ, ∑ j ∈ Finset.range n, q ^ j ≤ (q - 1)⁻¹ * q ^ n := fun n => by
    rw [geom_sum_eq hq1.ne', div_eq_mul_inv, mul_comm]
    have : 0 ≤ (q - 1)⁻¹ := hq0.le
    nlinarith
  have hηa : 0 ≤ η ^ a := Real.rpow_nonneg hη _
  calc ∑ J ∈ Finset.range I.1 ×ˢ Finset.range I.2, (η * 2 ^ (J.1 + J.2)) ^ a
      = η ^ a * ((∑ j ∈ Finset.range I.1, q ^ j) * ∑ j ∈ Finset.range I.2, q ^ j) := by
        rw [Finset.sum_product, Finset.sum_mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [e, pow_add]
    _ ≤ η ^ a * (((q - 1)⁻¹ * q ^ I.1) * ((q - 1)⁻¹ * q ^ I.2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul (hg _) (hg _)
          (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)) hηa
    _ = (q - 1)⁻¹ ^ 2 * (η * 2 ^ (I.1 + I.2)) ^ a := by
        rw [e, pow_add]
        ring

/-- The cumulative weight `Σ_{j < i, j' < l} θ(η 2^{j+j'})` is at most `c₁ t^{1/2}` and at most
`c₂ t^{1/16}`, `t = η 2^{i+l}`. -/
private lemma conv_theta_cumul {η : ℝ} (hη : 0 ≤ η) (I : ℕ × ℕ) :
    ∑ J ∈ Finset.range I.1 ×ˢ Finset.range I.2, conv_theta (η * 2 ^ (J.1 + J.2)) ≤
        ((2 : ℝ) ^ (1 / 2 : ℝ) - 1)⁻¹ ^ 2 * Real.sqrt (η * 2 ^ (I.1 + I.2)) ∧
      ∑ J ∈ Finset.range I.1 ×ˢ Finset.range I.2, conv_theta (η * 2 ^ (J.1 + J.2)) ≤
        ((2 : ℝ) ^ (1 / 16 : ℝ) - 1)⁻¹ ^ 2 * (η * 2 ^ (I.1 + I.2)) ^ (1 / 16 : ℝ) := by
  refine ⟨?_, ?_⟩
  · rw [Real.sqrt_eq_rpow]
    refine (Finset.sum_le_sum fun J _ => ?_).trans (conv_cumul (by norm_num) hη I)
    rw [← Real.sqrt_eq_rpow]
    exact min_le_left _ _
  · exact (Finset.sum_le_sum fun J _ => min_le_right _ _).trans (conv_cumul (by norm_num) hη I)

/-- The coefficient of `R_I` in a product of two rectangle combinations is at most the square of
the cumulative weight below `I`. -/
private lemma conv_coef_two (S : Finset (ℕ × ℕ)) (θ : ℕ × ℕ → ℝ) (hθ : ∀ J, 0 ≤ θ J)
    (I : ℕ × ℕ) :
    ∑ p ∈ (S ×ˢ S).filter (fun p => conv_join p.1 p.2 = I), θ p.1 * θ p.2 ≤
      (∑ J ∈ Finset.range I.1 ×ˢ Finset.range I.2, θ J) ^ 2 := by
  set B := Finset.range I.1 ×ˢ Finset.range I.2
  have hsub : (S ×ˢ S).filter (fun p => conv_join p.1 p.2 = I) ⊆ B ×ˢ B := by
    intro p hp
    simp only [Finset.mem_filter, conv_join, Prod.ext_iff] at hp
    simp only [B, Finset.mem_product, Finset.mem_range]
    omega
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun p _ _ =>
    mul_nonneg (hθ _) (hθ _)).trans_eq ?_
  rw [Finset.sum_product, sq, Finset.sum_mul_sum]

/-- The coefficient of `R_I` in a product of three rectangle combinations is at most the cube of
the cumulative weight below `I`. -/
private lemma conv_coef_three (S : Finset (ℕ × ℕ)) (θ : ℕ × ℕ → ℝ) (hθ : ∀ J, 0 ≤ θ J)
    (I : ℕ × ℕ) :
    ∑ p ∈ (S ×ˢ (S ×ˢ S)).filter (fun p => conv_join p.1 (conv_join p.2.1 p.2.2) = I),
        θ p.1 * (θ p.2.1 * θ p.2.2) ≤
      (∑ J ∈ Finset.range I.1 ×ˢ Finset.range I.2, θ J) ^ 3 := by
  set B := Finset.range I.1 ×ˢ Finset.range I.2
  have hsub : (S ×ˢ (S ×ˢ S)).filter (fun p => conv_join p.1 (conv_join p.2.1 p.2.2) = I) ⊆
      B ×ˢ (B ×ˢ B) := by
    intro p hp
    simp only [Finset.mem_filter, conv_join, Prod.ext_iff] at hp
    simp only [B, Finset.mem_product, Finset.mem_range]
    omega
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun p _ _ =>
    mul_nonneg (hθ _) (mul_nonneg (hθ _) (hθ _))).trans_eq ?_
  rw [Finset.sum_product, pow_succ, mul_comm, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_product, sq, Finset.sum_mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ => by rw [Finset.mul_sum]

/-- The weight `ψ(t) = t` for `t ≤ 1` and `ψ(t) = t^{−1/2}` for `t > 1` of the `L²(μ)` sums in the
proof of Lemma 5 [fr:conv]. -/
def conv_psi (t : ℝ) : ℝ := if t ≤ 1 then t else (Real.sqrt t)⁻¹

/-- From `X ≤ c₁ t^{1/2}`, `X ≤ c₂ t^{1/16}` and `0 ≤ D ≤ X^k`, `2 ≤ k ≤ 4`:
`D²/t ≤ (c₁^{2k} + c₂^{2k}) ψ(t)` with `ψ(t) = t` for `t ≤ 1` and `ψ(t) = t^{−1/2}` above. -/
private lemma conv_psi_bound {t X D c₁ c₂ : ℝ} {k : ℕ} (hk2 : 2 ≤ k) (hk4 : k ≤ 4) (ht : 0 < t)
    (hX0 : 0 ≤ X) (hD0 : 0 ≤ D) (hDX : D ≤ X ^ k) (h1 : X ≤ c₁ * Real.sqrt t)
    (h2 : X ≤ c₂ * t ^ (1 / 16 : ℝ)) :
    D ^ 2 / t ≤ (c₁ ^ (2 * k) + c₂ ^ (2 * k)) * conv_psi t := by
  unfold conv_psi
  have hD2 : D ^ 2 ≤ X ^ (2 * k) := by
    rw [mul_comm, pow_mul]
    exact pow_le_pow_left₀ hD0 hDX 2
  have hc1 : 0 ≤ c₁ ^ (2 * k) := by rw [pow_mul]; positivity
  have hc2 : 0 ≤ c₂ ^ (2 * k) := by rw [pow_mul]; positivity
  have hs : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt ht.le
  have hs0 : 0 < Real.sqrt t := Real.sqrt_pos.2 ht
  split_ifs with h
  · have hX : X ^ (2 * k) ≤ c₁ ^ (2 * k) * t ^ k := by
      refine (pow_le_pow_left₀ hX0 h1 _).trans_eq ?_
      rw [mul_pow, pow_mul (Real.sqrt t), sq, hs]
    have htk : t ^ k ≤ t ^ 2 := pow_le_pow_of_le_one ht.le h hk2
    rw [div_le_iff₀ ht]
    calc D ^ 2 ≤ c₁ ^ (2 * k) * t ^ 2 :=
          hD2.trans (hX.trans (mul_le_mul_of_nonneg_left htk hc1))
      _ ≤ (c₁ ^ (2 * k) + c₂ ^ (2 * k)) * t * t := by nlinarith
  · have h1t : 1 ≤ t := (not_le.1 h).le
    have hX : X ^ (2 * k) ≤ c₂ ^ (2 * k) * Real.sqrt t := by
      refine (pow_le_pow_left₀ hX0 h2 _).trans ?_
      rw [mul_pow]
      refine mul_le_mul_of_nonneg_left ?_ hc2
      rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le, Real.sqrt_eq_rpow]
      refine Real.rpow_le_rpow_of_exponent_le h1t ?_
      have : (k : ℝ) ≤ 4 := by exact_mod_cast hk4
      push_cast
      linarith
    rw [div_le_iff₀ ht]
    calc D ^ 2 ≤ c₂ ^ (2 * k) * Real.sqrt t := hD2.trans hX
      _ = c₂ ^ (2 * k) * (Real.sqrt t)⁻¹ * t := by
          field_simp
          rw [sq, hs]
      _ ≤ (c₁ ^ (2 * k) + c₂ ^ (2 * k)) * (Real.sqrt t)⁻¹ * t := by
          gcongr
          linarith

/-- `ψ(η 2^n) ≤ 2ρ^{|n + k|}` with `k = ⌊log₂ η⌋` and `ρ = 2^{−1/2}`. -/
private lemma conv_psi_point {η : ℝ} (hη : 0 < η) (n : ℕ) :
    conv_psi (η * 2 ^ n) ≤ 2 * Real.sqrt 2⁻¹ ^ (((n : ℤ) + Int.log 2 η).natAbs) := by
  unfold conv_psi
  set k := Int.log 2 η with hk
  have hk1 : (2 : ℝ) ^ k ≤ η := by
    have := Int.zpow_log_le_self (b := 2) (by norm_num) hη
    exact_mod_cast this
  have hk2 : η < (2 : ℝ) ^ (k + 1) := by
    have := Int.lt_zpow_succ_log_self (b := 2) (by norm_num) η
    exact_mod_cast this
  set ρ := Real.sqrt 2⁻¹ with hρdef
  have hρ : ρ = (Real.sqrt 2)⁻¹ := Real.sqrt_inv 2
  have hρ0 : 0 ≤ ρ := Real.sqrt_nonneg _
  have hspos : 0 < Real.sqrt 2 := by positivity
  have hs1 : 1 ≤ Real.sqrt 2 := Real.one_le_sqrt.2 (by norm_num)
  have hs2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hpow : ∀ m : ℤ, (2 : ℝ) ^ m * 2 ^ n = 2 ^ (m + n) := fun m => by
    rw [zpow_add₀ two_ne_zero, zpow_natCast]
  set t := η * 2 ^ n with ht
  set m := ((n : ℤ) + k).natAbs with hmdef
  rcases le_or_gt 0 ((n : ℤ) + k) with h | h
  · have hm : (m : ℤ) = n + k := Int.natAbs_of_nonneg h
    have htm : (2 : ℝ) ^ m ≤ t := by
      have e : (2 : ℝ) ^ (m : ℤ) = 2 ^ k * 2 ^ n := by rw [hpow, hm, add_comm]
      rw [← zpow_natCast, e]
      exact mul_le_mul_of_nonneg_right hk1 (by positivity)
    have ht1 : 1 ≤ t := (one_le_pow₀ (by norm_num)).trans htm
    have hψ : (if t ≤ 1 then t else (Real.sqrt t)⁻¹) ≤ (Real.sqrt t)⁻¹ := by
      split_ifs with h'
      · rw [le_antisymm h' ht1, Real.sqrt_one, inv_one]
      · exact le_rfl
    have hsq : Real.sqrt (2 ^ m) = Real.sqrt 2 ^ m := by
      rw [← Real.sqrt_sq (pow_nonneg hspos.le m), ← pow_mul, mul_comm, pow_mul,
        Real.sq_sqrt (by norm_num)]
    calc (if t ≤ 1 then t else (Real.sqrt t)⁻¹) ≤ (Real.sqrt t)⁻¹ := hψ
      _ ≤ (Real.sqrt (2 ^ m))⁻¹ :=
          inv_anti₀ (Real.sqrt_pos.2 (by positivity)) (Real.sqrt_le_sqrt htm)
      _ = ρ ^ m := by rw [hsq, hρ, inv_pow]
      _ ≤ 2 * ρ ^ m := by linarith [pow_nonneg hρ0 m]
  · have hm : (m : ℤ) = -(n + k) := by omega
    have hm1 : 1 ≤ m := by omega
    have e : (2 : ℝ) ^ (k + 1) * 2 ^ n = 2 * (2⁻¹) ^ m := by
      rw [hpow, show k + 1 + n = 1 + -(m : ℤ) by omega, zpow_add₀ two_ne_zero, zpow_one,
        zpow_neg, zpow_natCast, inv_pow]
    have htlt : t < 2 * (2⁻¹ : ℝ) ^ m := by
      rw [← e]
      exact mul_lt_mul_of_pos_right hk2 (by positivity)
    have hle : 2 * (2⁻¹ : ℝ) ^ m ≤ 1 := by
      have := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num) hm1
      rw [pow_one] at this
      linarith
    rw [ite_eq_left (htlt.le.trans hle)]
    have h2ρ : (2⁻¹ : ℝ) ≤ ρ := by
      rw [hρ]
      exact inv_anti₀ hspos (by nlinarith)
    calc t ≤ 2 * (2⁻¹ : ℝ) ^ m := htlt.le
      _ ≤ 2 * ρ ^ m := by gcongr

/-- `Σ_{I} ψ(η 2^{i+l}) ≤ K (1 + |log η|)` over any finite set of indices. -/
private lemma conv_psi_sum : ∃ K : ℝ, 0 ≤ K ∧ ∀ η : ℝ, 0 < η → ∀ t : Finset (ℕ × ℕ),
    ∑ I ∈ t, conv_psi (η * 2 ^ (I.1 + I.2)) ≤ K * (1 + |Real.log η|) := by
  set ρ : ℝ := Real.sqrt 2⁻¹ with hρ
  have hρ0 : 0 ≤ ρ := Real.sqrt_nonneg _
  have hρ1 : ρ < 1 := by
    rw [hρ, Real.sqrt_lt' one_pos]
    norm_num
  set G : ℝ := 2 * (1 - ρ)⁻¹ with hG
  have hG0 : 0 ≤ G := by have : 0 < 1 - ρ := by linarith
                         positivity
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨2 * G * (2 + G + (Real.log 2)⁻¹), by positivity, fun η hη t => ?_⟩
  set k := Int.log 2 η with hk
  set t₁ := t.image Prod.fst
  set t₂ := t.image Prod.snd
  have hsub : t ⊆ t₁ ×ˢ t₂ := fun J hJ =>
    Finset.mem_product.2 ⟨Finset.mem_image_of_mem _ hJ, Finset.mem_image_of_mem _ hJ⟩
  have hinner : ∀ i : ℕ, ∑ j ∈ t₂, ρ ^ (((i + j : ℕ) : ℤ) + k).natAbs ≤
      G * ((if i ≤ k.natAbs then 1 else 0) + ρ ^ ((i : ℤ) + k).natAbs) := by
    intro i
    by_cases hi : i ≤ k.natAbs
    · rw [ite_eq_left hi]
      have e : ∑ j ∈ t₂, ρ ^ (((i + j : ℕ) : ℤ) + k).natAbs =
          ∑ j ∈ t₂, ρ ^ ((j : ℤ) + (i + k)).natAbs :=
        Finset.sum_congr rfl fun j _ => by congr 1; omega
      rw [e]
      calc ∑ j ∈ t₂, ρ ^ ((j : ℤ) + (i + k)).natAbs ≤ G :=
            conv_geom_abs hρ0 hρ1 (i + k) t₂
        _ ≤ G * (1 + ρ ^ ((i : ℤ) + k).natAbs) :=
            le_mul_of_one_le_right hG0 (by linarith [pow_nonneg hρ0 ((i : ℤ) + k).natAbs])
    · rw [ite_eq_right hi, zero_add]
      have e : ∀ j : ℕ, ρ ^ (((i + j : ℕ) : ℤ) + k).natAbs =
          ρ ^ ((i : ℤ) + k).natAbs * ρ ^ j := fun j => by
        rw [← pow_add]
        congr 1
        omega
      rw [Finset.sum_congr rfl fun j _ => e j, ← Finset.mul_sum]
      have hg := conv_geom_inj hρ0 hρ1 t₂ id (fun _ _ _ _ h => h)
      simp only [id] at hg
      have hρk := pow_nonneg hρ0 ((i : ℤ) + k).natAbs
      have : (1 - ρ)⁻¹ ≤ G := by
        have : 0 < (1 - ρ)⁻¹ := inv_pos.2 (by linarith)
        linarith
      calc ρ ^ ((i : ℤ) + k).natAbs * ∑ j ∈ t₂, ρ ^ j ≤ ρ ^ ((i : ℤ) + k).natAbs * G :=
            mul_le_mul_of_nonneg_left (hg.trans this) hρk
        _ = G * ρ ^ ((i : ℤ) + k).natAbs := mul_comm _ _
  have hcount : ∑ i ∈ t₁, (if i ≤ k.natAbs then (1 : ℝ) else 0) ≤ k.natAbs + 1 := by
    rw [Finset.sum_boole]
    have : (t₁.filter fun i => i ≤ k.natAbs).card ≤ k.natAbs + 1 := by
      refine (Finset.card_le_card fun i hi => ?_).trans (Finset.card_range _).le
      rw [Finset.mem_filter] at hi
      exact Finset.mem_range.2 (Nat.lt_succ_of_le hi.2)
    exact_mod_cast this
  have hkabs : (k.natAbs : ℝ) ≤ 1 + |Real.log η| / Real.log 2 := by
    have h1 : (k : ℝ) * Real.log 2 ≤ Real.log η := by
      have := Int.zpow_log_le_self (b := 2) (R := ℝ) (by norm_num) hη
      push_cast at this
      rw [← Real.log_zpow]
      exact Real.log_le_log (by positivity) this
    have h2 : Real.log η < ((k : ℝ) + 1) * Real.log 2 := by
      have := Int.lt_zpow_succ_log_self (b := 2) (R := ℝ) (by norm_num) η
      push_cast at this
      rw [← Int.cast_one, ← Int.cast_add, ← Real.log_zpow]
      exact Real.log_lt_log hη this
    rw [Nat.cast_natAbs, Int.cast_abs]
    have hlog := abs_nonneg (Real.log η)
    rcases le_or_gt 0 k with hk0 | hk0
    · rw [abs_of_nonneg (by exact_mod_cast hk0)]
      have : (k : ℝ) ≤ |Real.log η| / Real.log 2 := by
        rw [le_div_iff₀ hl2]
        linarith [le_abs_self (Real.log η)]
      linarith [div_nonneg hlog hl2.le]
    · have hk0' : (k : ℝ) < 0 := by exact_mod_cast hk0
      rw [abs_of_neg hk0']
      have : -((k : ℝ) + 1) ≤ |Real.log η| / Real.log 2 := by
        rw [le_div_iff₀ hl2]
        linarith [neg_abs_le (Real.log η)]
      linarith
  calc ∑ I ∈ t, conv_psi (η * 2 ^ (I.1 + I.2))
      ≤ ∑ I ∈ t, 2 * ρ ^ (((I.1 + I.2 : ℕ) : ℤ) + k).natAbs :=
        Finset.sum_le_sum fun I _ => conv_psi_point hη _
    _ ≤ ∑ I ∈ t₁ ×ˢ t₂, 2 * ρ ^ (((I.1 + I.2 : ℕ) : ℤ) + k).natAbs :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ =>
          mul_nonneg two_pos.le (pow_nonneg hρ0 _)
    _ = 2 * ∑ i ∈ t₁, ∑ j ∈ t₂, ρ ^ (((i + j : ℕ) : ℤ) + k).natAbs := by
        rw [Finset.sum_product, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]
    _ ≤ 2 * ∑ i ∈ t₁, G * ((if i ≤ k.natAbs then 1 else 0) + ρ ^ ((i : ℤ) + k).natAbs) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hinner i) (by norm_num)
    _ = 2 * G * ((∑ i ∈ t₁, (if i ≤ k.natAbs then (1 : ℝ) else 0)) +
          ∑ i ∈ t₁, ρ ^ ((i : ℤ) + k).natAbs) := by
        rw [← Finset.mul_sum, ← Finset.sum_add_distrib]
        ring
    _ ≤ 2 * G * ((k.natAbs + 1) + G) :=
        mul_le_mul_of_nonneg_left (add_le_add hcount (conv_geom_abs hρ0 hρ1 k t₁))
          (by positivity)
    _ ≤ 2 * G * ((2 + G + (Real.log 2)⁻¹) * (1 + |Real.log η|)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hlog := abs_nonneg (Real.log η)
        have hinv : 0 ≤ (Real.log 2)⁻¹ := inv_nonneg.2 hl2.le
        rw [div_eq_mul_inv] at hkabs
        nlinarith [mul_nonneg hinv hlog, mul_nonneg hG0 hlog]
    _ = 2 * G * (2 + G + (Real.log 2)⁻¹) * (1 + |Real.log η|) := by ring

/-! ### `L²(μ)` bounds of rectangle combinations -/

/-- A nonnegative combination `Σ_i w_i R_{g(i)}(·, u)` whose grouped coefficients obey
`D_I²/(η 2^{i+l}) ≤ B ψ(η 2^{i+l})` has `‖·‖²_{2,μ} ≤ 8K² B K' (1 + |log η|)`. -/
private lemma conv_family_l2 {ι : Type*} {L : ℕ} [NeZero L] {η : ℝ}
    (hη : 0 < η) (u : Site L) (s : Finset ι) (w : ι → ℝ) (g : ι → ℕ × ℕ) (hw : ∀ i, 0 ≤ w i)
    {B K : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ I : ℕ × ℕ, (∑ i ∈ s.filter (fun i => g i = I), w i) ^ 2 / (η * 2 ^ (I.1 + I.2)) ≤
      B * conv_psi (η * 2 ^ (I.1 + I.2)))
    (hK : ∀ t : Finset (ℕ × ℕ), ∑ I ∈ t, conv_psi (η * 2 ^ (I.1 + I.2)) ≤ K * (1 + |Real.log η|)) :
    η * ∑ x : Site L, (∑ i ∈ s, w i * conv_rect L η (g i) x u) ^ 2 ≤
      8 * (2 * (1 - Real.sqrt 2⁻¹)⁻¹) ^ 2 * (B * (K * (1 + |Real.log η|))) := by
  classical
  set D : ℕ × ℕ → ℝ := fun I => ∑ i ∈ s.filter (fun i => g i = I), w i with hD
  have hD0 : ∀ I, 0 ≤ D I := fun I => Finset.sum_nonneg fun i _ => hw i
  have hreg : ∀ x : Site L, ∑ i ∈ s, w i * conv_rect L η (g i) x u =
      ∑ I ∈ s.image g, D I * conv_rect L η I x u := by
    intro x
    rw [← Finset.sum_fiberwise_of_maps_to (fun i hi => Finset.mem_image_of_mem g hi)]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [hD, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.1 hi).2]
  simp_rw [hreg]
  refine (conv_gram hη u _ D hD0).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  exact (Finset.sum_le_sum fun I _ => hB I).trans (by rw [← Finset.mul_sum]; gcongr; exact hK _)

/-- The `L²(μ)` bound `O(1 + |log η|)` of the product combination
`Σ_{I, J} θ_I θ_J R_{I ∨ J + 1}(·, u)` over `0 ≤ i, l < L + 2`. -/
private lemma conv_l2_two : ∃ M : ℝ, 0 ≤ M ∧ ∀ (L : ℕ) [NeZero L] (η : ℝ), 0 < η →
    ∀ u : Site L, η * ∑ x : Site L, (∑ p ∈ (Finset.range (L + 2) ×ˢ Finset.range (L + 2)) ×ˢ
      (Finset.range (L + 2) ×ˢ Finset.range (L + 2)),
        conv_theta (η * 2 ^ (p.1.1 + p.1.2)) * conv_theta (η * 2 ^ (p.2.1 + p.2.2)) *
          conv_rect L η (conv_join p.1 p.2) x u) ^ 2 ≤ M * (1 + |Real.log η|) := by
  obtain ⟨K, hK0, hK⟩ := conv_psi_sum
  set c₁ : ℝ := ((2 : ℝ) ^ (1 / 2 : ℝ) - 1)⁻¹ ^ 2
  set c₂ : ℝ := ((2 : ℝ) ^ (1 / 16 : ℝ) - 1)⁻¹ ^ 2
  have hB0 : 0 ≤ c₁ ^ (2 * 2) + c₂ ^ (2 * 2) := by positivity
  refine ⟨8 * (2 * (1 - Real.sqrt 2⁻¹)⁻¹) ^ 2 * ((c₁ ^ (2 * 2) + c₂ ^ (2 * 2)) * K),
    ?_, fun L _ η hη u => ?_⟩
  · have : 0 < 1 - Real.sqrt 2⁻¹ := by
      rw [sub_pos, Real.sqrt_lt' one_pos]
      norm_num
    positivity
  have hθ : ∀ J : ℕ × ℕ, 0 ≤ conv_theta (η * 2 ^ (J.1 + J.2)) := fun J =>
    conv_theta_nonneg (by positivity)
  set S := Finset.range (L + 2) ×ˢ Finset.range (L + 2)
  have hB : ∀ I : ℕ × ℕ, (∑ p ∈ (S ×ˢ S).filter (fun p => conv_join p.1 p.2 = I),
      conv_theta (η * 2 ^ (p.1.1 + p.1.2)) * conv_theta (η * 2 ^ (p.2.1 + p.2.2))) ^ 2 /
        (η * 2 ^ (I.1 + I.2)) ≤ (c₁ ^ (2 * 2) + c₂ ^ (2 * 2)) *
      conv_psi (η * 2 ^ (I.1 + I.2)) := fun I => by
    have hX0 : 0 ≤ ∑ J ∈ Finset.range I.1 ×ˢ Finset.range I.2,
        conv_theta (η * 2 ^ (J.1 + J.2)) := Finset.sum_nonneg fun J _ => hθ J
    obtain ⟨h1, h2⟩ := conv_theta_cumul hη.le I
    exact conv_psi_bound le_rfl (by norm_num) (by positivity) hX0
      (Finset.sum_nonneg fun p _ => mul_nonneg (hθ _) (hθ _))
      (conv_coef_two _ (fun J => conv_theta (η * 2 ^ (J.1 + J.2))) hθ I) h1 h2
  refine (conv_family_l2 hη u (S ×ˢ S)
    (fun p : (ℕ × ℕ) × (ℕ × ℕ) =>
      conv_theta (η * 2 ^ (p.1.1 + p.1.2)) * conv_theta (η * 2 ^ (p.2.1 + p.2.2)))
    (fun p => conv_join p.1 p.2) (fun p => mul_nonneg (hθ _) (hθ _)) hB0 hB
    (hK η hη)).trans_eq ?_
  ring

/-- The `L²(μ)` bound `O(1 + |log η|)` of the triple product combination
`Σ_{I, J, J'} θ_I θ_J θ_{J'} R_{I ∨ (J ∨ J' + 1) + 1}(·, u)` over `0 ≤ i, l < L + 2`. -/
private lemma conv_l2_three : ∃ M : ℝ, 0 ≤ M ∧ ∀ (L : ℕ) [NeZero L] (η : ℝ), 0 < η →
    ∀ u : Site L, η * ∑ x : Site L, (∑ p ∈ (Finset.range (L + 2) ×ˢ Finset.range (L + 2)) ×ˢ
      ((Finset.range (L + 2) ×ˢ Finset.range (L + 2)) ×ˢ
        (Finset.range (L + 2) ×ˢ Finset.range (L + 2))),
        conv_theta (η * 2 ^ (p.1.1 + p.1.2)) * (conv_theta (η * 2 ^ (p.2.1.1 + p.2.1.2)) *
          conv_theta (η * 2 ^ (p.2.2.1 + p.2.2.2))) *
          conv_rect L η (conv_join p.1 (conv_join p.2.1 p.2.2)) x u) ^ 2 ≤
        M * (1 + |Real.log η|) := by
  obtain ⟨K, hK0, hK⟩ := conv_psi_sum
  set c₁ : ℝ := ((2 : ℝ) ^ (1 / 2 : ℝ) - 1)⁻¹ ^ 2
  set c₂ : ℝ := ((2 : ℝ) ^ (1 / 16 : ℝ) - 1)⁻¹ ^ 2
  have hB0 : 0 ≤ c₁ ^ (2 * 3) + c₂ ^ (2 * 3) := by positivity
  refine ⟨8 * (2 * (1 - Real.sqrt 2⁻¹)⁻¹) ^ 2 * ((c₁ ^ (2 * 3) + c₂ ^ (2 * 3)) * K),
    ?_, fun L _ η hη u => ?_⟩
  · have : 0 < 1 - Real.sqrt 2⁻¹ := by
      rw [sub_pos, Real.sqrt_lt' one_pos]
      norm_num
    positivity
  have hθ : ∀ J : ℕ × ℕ, 0 ≤ conv_theta (η * 2 ^ (J.1 + J.2)) := fun J =>
    conv_theta_nonneg (by positivity)
  set S := Finset.range (L + 2) ×ˢ Finset.range (L + 2)
  have hB : ∀ I : ℕ × ℕ, (∑ p ∈ (S ×ˢ (S ×ˢ S)).filter
      (fun p => conv_join p.1 (conv_join p.2.1 p.2.2) = I),
      conv_theta (η * 2 ^ (p.1.1 + p.1.2)) * (conv_theta (η * 2 ^ (p.2.1.1 + p.2.1.2)) *
        conv_theta (η * 2 ^ (p.2.2.1 + p.2.2.2)))) ^ 2 /
        (η * 2 ^ (I.1 + I.2)) ≤ (c₁ ^ (2 * 3) + c₂ ^ (2 * 3)) *
      conv_psi (η * 2 ^ (I.1 + I.2)) := fun I => by
    have hX0 : 0 ≤ ∑ J ∈ Finset.range I.1 ×ˢ Finset.range I.2,
        conv_theta (η * 2 ^ (J.1 + J.2)) := Finset.sum_nonneg fun J _ => hθ J
    obtain ⟨h1, h2⟩ := conv_theta_cumul hη.le I
    exact conv_psi_bound (by norm_num) (by norm_num) (by positivity) hX0
      (Finset.sum_nonneg fun p _ => mul_nonneg (hθ _) (mul_nonneg (hθ _) (hθ _)))
      (conv_coef_three _ (fun J => conv_theta (η * 2 ^ (J.1 + J.2))) hθ I) h1 h2
  refine (conv_family_l2 hη u (S ×ˢ (S ×ˢ S))
    (fun p : (ℕ × ℕ) × ((ℕ × ℕ) × (ℕ × ℕ)) =>
      conv_theta (η * 2 ^ (p.1.1 + p.1.2)) * (conv_theta (η * 2 ^ (p.2.1.1 + p.2.1.2)) *
        conv_theta (η * 2 ^ (p.2.2.1 + p.2.2.2))))
    (fun p => conv_join p.1 (conv_join p.2.1 p.2.2))
    (fun p => mul_nonneg (hθ _) (mul_nonneg (hθ _) (hθ _))) hB0 hB
    (hK η hη)).trans_eq ?_
  ring

/-! ### Convolution of rectangle combinations -/

/-- If `f(x, y) ≤ α Σ_a θ_a R_a(x, y)` and `G(y) ≤ γ Σ_i w_i R_{g(i)}(y, u)`, then
`η Σ_y f(x, y) G(y) ≤ 32αγ Σ_{a, i} θ_a w_i R_{a ∨ g(i) + 1}(x, u)`. -/
private lemma conv_family_conv {ι : Type*} {L : ℕ} [NeZero L] {η : ℝ} (hη : 0 < η)
    (u : Site L) (s : Finset ι) (w : ι → ℝ) (g : ι → ℕ × ℕ) (hw : ∀ i, 0 ≤ w i)
    (f : Site L → Site L → ℝ) (G : Site L → ℝ) {α γ : ℝ} (hα : 0 ≤ α) (hγ : 0 ≤ γ)
    (hf0 : ∀ x y, 0 ≤ f x y) (hG0 : ∀ y, 0 ≤ G y)
    (hf : ∀ x y, f x y ≤ α * ∑ a ∈ Finset.range (L + 2) ×ˢ Finset.range (L + 2),
      conv_theta (η * 2 ^ (a.1 + a.2)) * conv_rect L η a x y)
    (hG : ∀ y, G y ≤ γ * ∑ i ∈ s, w i * conv_rect L η (g i) y u) (x : Site L) :
    η * ∑ y : Site L, f x y * G y ≤
      32 * α * γ * ∑ p ∈ (Finset.range (L + 2) ×ˢ Finset.range (L + 2)) ×ˢ s,
        conv_theta (η * 2 ^ (p.1.1 + p.1.2)) * w p.2 *
          conv_rect L η (conv_join p.1 (g p.2)) x u := by
  set S := Finset.range (L + 2) ×ˢ Finset.range (L + 2)
  set θ : ℕ × ℕ → ℝ := fun a => conv_theta (η * 2 ^ (a.1 + a.2)) with hθdef
  have hθ : ∀ a, 0 ≤ θ a := fun a => conv_theta_nonneg (by positivity)
  have step : ∀ y, f x y * G y ≤
      α * γ * ∑ a ∈ S, ∑ i ∈ s, θ a * w i * (conv_rect L η a x y * conv_rect L η (g i) y u) := by
    intro y
    refine (mul_le_mul (hf x y) (hG y) (hG0 y) ((hf0 x y).trans (hf x y))).trans_eq ?_
    rw [mul_mul_mul_comm, Finset.sum_mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ => by ring
  calc η * ∑ y : Site L, f x y * G y
      ≤ η * ∑ y : Site L, α * γ * ∑ a ∈ S, ∑ i ∈ s,
          θ a * w i * (conv_rect L η a x y * conv_rect L η (g i) y u) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ => step y) hη.le
    _ = α * γ * ∑ a ∈ S, ∑ i ∈ s, θ a * w i *
          (η * ∑ y : Site L, conv_rect L η a x y * conv_rect L η (g i) y u) := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun y _ => by ring
    _ ≤ α * γ * ∑ a ∈ S, ∑ i ∈ s, θ a * w i * (32 * conv_rect L η (conv_join a (g i)) x u) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_left (conv_rect_conv hη a (g i) x u)
            (mul_nonneg (hθ a) (hw i))) (mul_nonneg hα hγ)
    _ = _ := by
        rw [Finset.sum_product S s, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring

/-! ### Norms of the integral operators -/

/-- `|(K f)(x)| ≤ η Σ_y |K(x, y)| |f(y)|`. -/
private lemma conv_norm_apply {L : ℕ} [NeZero L] {η : ℝ} (hη : 0 ≤ η)
    (K : Matrix (Site L) (Site L) ℂ) (f : Site L → ℂ) (x : Site L) :
    ‖muApply L η K f x‖ ≤ η * ∑ y : Site L, ‖K x y‖ * ‖f y‖ := by
  simp only [muApply]
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hη]
  exact mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
    (Finset.sum_le_sum fun y _ => (norm_mul _ _).le)) hη

/-- `|(KK')(x, u)| ≤ η Σ_y |K(x, y)| |K'(y, u)|`. -/
private lemma conv_norm_comp {L : ℕ} [NeZero L] {η : ℝ} (hη : 0 ≤ η)
    (K K' : Matrix (Site L) (Site L) ℂ) (x u : Site L) :
    ‖muComp L η K K' x u‖ ≤ η * ∑ y : Site L, ‖K x y‖ * ‖K' y u‖ := by
  simp only [muComp, Matrix.of_apply]
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hη]
  exact mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
    (Finset.sum_le_sum fun y _ => (norm_mul _ _).le)) hη

/-- `|(K²f)(x)| ≤ η Σ_w |K(x, w)| (η Σ_y |K(w, y)| |f(y)|)`. -/
private lemma conv_norm_comp_apply {L : ℕ} [NeZero L] {η : ℝ} (hη : 0 ≤ η)
    (K : Matrix (Site L) (Site L) ℂ) (f : Site L → ℂ) (x : Site L) :
    ‖muApply L η (muComp L η K K) f x‖ ≤
      η * ∑ w : Site L, ‖K x w‖ * (η * ∑ y : Site L, ‖K w y‖ * ‖f y‖) := by
  refine (conv_norm_apply hη _ f x).trans ?_
  calc η * ∑ y : Site L, ‖muComp L η K K x y‖ * ‖f y‖
      ≤ η * ∑ y : Site L, (η * ∑ w : Site L, ‖K x w‖ * ‖K w y‖) * ‖f y‖ :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ =>
          mul_le_mul_of_nonneg_right (conv_norm_comp hη K K x y) (norm_nonneg _)) hη
    _ = η * ∑ w : Site L, ‖K x w‖ * (η * ∑ y : Site L, ‖K w y‖ * ‖f y‖) := by
        congr 1
        simp only [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun y _ => by ring

/-- `‖f‖_{2,μ} ≤ c √B` when `|f| ≤ cV` and `η Σ V² ≤ B`. -/
private lemma conv_muNorm_le {L : ℕ} [NeZero L] {η : ℝ} (hη : 0 ≤ η) (f : Site L → ℂ)
    (V : Site L → ℝ) {c B : ℝ} (hc : 0 ≤ c) (hf : ∀ x, ‖f x‖ ≤ c * V x)
    (hB : η * ∑ x : Site L, V x ^ 2 ≤ B) : muNorm L η 2 f ≤ c * Real.sqrt B := by
  have hS : η * ∑ x : Site L, ‖f x‖ ^ (2 : ℝ) ≤ c ^ 2 * B := by
    simp_rw [Real.rpow_two]
    calc η * ∑ x : Site L, ‖f x‖ ^ 2 ≤ η * ∑ x : Site L, c ^ 2 * V x ^ 2 :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => by
            rw [← mul_pow]
            exact pow_le_pow_left₀ (norm_nonneg _) (hf x) 2) hη
      _ = c ^ 2 * (η * ∑ x : Site L, V x ^ 2) := by rw [← Finset.mul_sum]; ring
      _ ≤ c ^ 2 * B := mul_le_mul_of_nonneg_left hB (sq_nonneg c)
  rw [muNorm, ← Real.sqrt_eq_rpow]
  refine (Real.sqrt_le_sqrt hS).trans_eq ?_
  rw [Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]

/-! ### Lemma 5 -/

/-- (12.6) [fr:profile] and (12.7) [fr:squared] of Lemma 5 [fr:conv] for every `z` with `0 < η`,
`|α| + η ≤ r₀` and `η²L ≥ 1`, with `1 + |log η|` in place of `Y` and every level `T ≥ 1`. -/
theorem colProfile_conv_le : ∃ r₀ C : ℝ, 0 < r₀ ∧ 0 < C ∧
    ∀ (L : ℕ) [NeZero L] (z : ℂ), 0 < z.im → |z.re| + z.im ≤ r₀ → 1 ≤ z.im ^ 2 * L →
    ∀ u : Site L,
      let η : ℝ := z.im
      let p : Site L → ℝ := colProfile L z u
      let p2 : Site L → ℂ := fun x => ((p x ^ 2 : ℝ) : ℂ)
      let F₀ : Matrix (Site L) (Site L) ℂ := kernelSq L z
      let Λ : ℝ := 1 + |Real.log η|
      (∀ x : Site L, ‖freeKernel L z x u‖ ≤ C * p x) ∧
      muNorm L η 2 (fun x => (p x : ℂ)) ^ 2 + muNorm L η 4 (fun x => (p x : ℂ)) ^ 4 ≤ C * Λ ∧
      (∀ T : ℝ, 1 ≤ T → η * (lowSet L z u T).card ≤ C * T * (Λ + Real.log T)) ∧
      (∀ x : Site L, ‖muApply L η F₀ p2 x‖ ≤ C * (1 + p x ^ 2)) ∧
      muNorm L η 2 (fun y => muComp L η F₀ F₀ u y) + muNorm L η 2 (muApply L η F₀ p2) +
          muNorm L η 2 (muApply L η (muComp L η F₀ F₀) p2) ≤ C * Real.sqrt Λ ∧
      (∀ T : ℝ, 1 ≤ T → muNorm L η 2 (muApply L η (muComp L η F₀ F₀)
          (fun x => if x ∈ lowSet L z u T then 1 else 0)) ≤ C * T * Real.sqrt Λ) := by
  obtain ⟨r₁, C₁, hr₁, hC₁, hP⟩ := colProfile_le
  obtain ⟨r₂, C₂, hr₂, hC₂, hΩ⟩ := lowSet_card_le
  obtain ⟨M₂, hM₂, hV₂⟩ := conv_l2_two
  obtain ⟨M₃, hM₃, hV₃⟩ := conv_l2_three
  set A : ℝ := 4 * C₁ ^ 2 with hA
  have hA0 : 0 ≤ A := by positivity
  set C₅ : ℝ := 32 * A * A * Real.sqrt M₂ + 32 * A * 4 * Real.sqrt M₂ +
    32 * A * (32 * A * 4) * Real.sqrt M₃ with hC₅
  set C₆ : ℝ := 32 * A * (32 * A * 4) * Real.sqrt M₃ with hC₆
  have hC₅0 : 0 ≤ C₅ := by positivity
  have hC₆0 : 0 ≤ C₆ := by positivity
  refine ⟨min r₁ r₂, C₁ + C₂ + C₅ + C₆, lt_min hr₁ hr₂, by positivity,
    fun L _ z hz hr hL u => ?_⟩
  intro η p p2 F₀ Λ
  have hη : 0 < η := hz
  have hΛ0 : 0 ≤ Λ := by positivity
  have hsΛ : 0 ≤ Real.sqrt Λ := Real.sqrt_nonneg _
  have hR0 : 0 < kernelRatio z := div_pos (by positivity) hz
  have hcw : ∀ x y : Site L, 0 < η * crossWeight L x y := fun x y =>
    mul_pos hη (mul_pos (by positivity) (by positivity))
  have hp0 : ∀ x, 0 ≤ p x := fun x =>
    (le_min (Real.rpow_nonneg (hcw x u).le _) (inv_nonneg.2 (hcw x u).le)).trans
      (convProfile_bounds _ hR0 _ (hcw x u) (1 / 32) ⟨le_rfl, by norm_num⟩).1
  obtain ⟨hP1, hP2, hP4⟩ := hP L z hz (hr.trans (min_le_left _ _)) hL u
  set S := Finset.range (L + 2) ×ˢ Finset.range (L + 2) with hS
  set θ : ℕ × ℕ → ℝ := fun a => conv_theta (η * 2 ^ (a.1 + a.2)) with hθdef
  have hθ : ∀ a, 0 ≤ θ a := fun a => conv_theta_nonneg (by positivity)
  set k : Site L → Site L → ℝ := fun x y => ‖F₀ x y‖ with hkdef
  have hk_eq : ∀ x y, k x y = ‖freeKernel L z x y‖ ^ 2 := fun x y => by
    simp only [hkdef, F₀, kernelSq, Matrix.of_apply, Complex.norm_real]
    exact Real.norm_of_nonneg (sq_nonneg _)
  have hk0 : ∀ x y, 0 ≤ k x y := fun x y => norm_nonneg _
  have hk : ∀ x y, k x y ≤ A * ∑ a ∈ S, θ a * conv_rect L η a x y := fun x y => by
    have h1 : ‖freeKernel L z x y‖ ≤
        C₁ * convProfile (kernelRatio z) (η * crossWeight L x y) :=
      (hP L z hz (hr.trans (min_le_left _ _)) hL y).1 x
    have h2 : convProfile (kernelRatio z) (η * crossWeight L x y) ^ 2 ≤
        4 * ∑ a ∈ S, θ a * conv_rect L η a x y :=
      conv_majorant hη x y (by norm_num) fun t ht htw =>
        conv_profile_weight hR0 (hcw x y) ht htw
    rw [hk_eq, hA, mul_assoc]
    calc ‖freeKernel L z x y‖ ^ 2
        ≤ (C₁ * convProfile (kernelRatio z) (η * crossWeight L x y)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ = C₁ ^ 2 * convProfile (kernelRatio z) (η * crossWeight L x y) ^ 2 := mul_pow _ _ _
      _ ≤ C₁ ^ 2 * (4 * ∑ a ∈ S, θ a * conv_rect L η a x y) :=
          mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
      _ = 4 * (C₁ ^ 2 * ∑ a ∈ S, θ a * conv_rect L η a x y) := by ring
  have hp2 : ∀ y, p y ^ 2 ≤ 4 * ∑ a ∈ S, θ a * conv_rect L η ((fun a => a) a) y u := fun y =>
    conv_majorant hη y u (by norm_num) fun t ht htw => conv_profile_weight hR0 (hcw y u) ht htw
  have hnp2 : ∀ y, ‖p2 y‖ = p y ^ 2 := fun y => by
    simp only [p2, Complex.norm_real]
    exact Real.norm_of_nonneg (sq_nonneg _)
  -- the combinations of two and three rectangle densities at the centre `u`
  set V₂ : Site L → ℝ := fun x => ∑ q ∈ S ×ˢ S,
    θ q.1 * θ q.2 * conv_rect L η (conv_join q.1 q.2) x u with hV₂def
  set V₃ : Site L → ℝ := fun x => ∑ q ∈ S ×ˢ (S ×ˢ S),
    θ q.1 * (θ q.2.1 * θ q.2.2) * conv_rect L η (conv_join q.1 (conv_join q.2.1 q.2.2)) x u
    with hV₃def
  have hV₂0 : ∀ x, 0 ≤ V₂ x := fun x => Finset.sum_nonneg fun q _ =>
    mul_nonneg (mul_nonneg (hθ _) (hθ _)) (conv_rect_nonneg hη.le _ _ _)
  have hL₂ : η * ∑ x : Site L, V₂ x ^ 2 ≤ M₂ * Λ := hV₂ L η hη u
  have hL₃ : η * ∑ x : Site L, V₃ x ^ 2 ≤ M₃ * Λ := hV₃ L η hη u
  -- `η Σ_y |F_xy|² p_u(y)²`
  have hG₂ : ∀ x, η * ∑ y : Site L, k x y * p y ^ 2 ≤ 32 * A * 4 * V₂ x := fun x =>
    conv_family_conv hη u S θ (fun a => a) hθ k (fun y => p y ^ 2) hA0 (by norm_num) hk0
      (fun y => sq_nonneg _) hk hp2 x
  have hii : ∀ x, ‖muApply L η F₀ p2 x‖ ≤ 32 * A * 4 * V₂ x := fun x => by
    refine (conv_norm_apply hη.le F₀ p2 x).trans ?_
    simp_rw [hnp2]
    exact hG₂ x
  have hi : ∀ y, ‖muComp L η F₀ F₀ u y‖ ≤ 32 * A * A * V₂ y := fun y => by
    refine (conv_norm_comp hη.le F₀ F₀ u y).trans ?_
    have e : η * ∑ w : Site L, ‖F₀ u w‖ * ‖F₀ w y‖ = η * ∑ w : Site L, k w y * k u w := by
      simp only [hkdef, mul_comm]
    rw [e]
    refine conv_family_conv hη u S θ (fun a => a) hθ (fun y w => k w y) (fun w => k u w) hA0 hA0
      (fun _ _ => hk0 _ _) (fun _ => hk0 _ _) (fun y w => ?_) (fun w => ?_) y
    · exact (hk w y).trans_eq (congrArg (A * ·)
        (Finset.sum_congr rfl fun a _ => by rw [conv_rect_comm]))
    · exact (hk u w).trans_eq (congrArg (A * ·)
        (Finset.sum_congr rfl fun a _ => by rw [conv_rect_comm]))
  have hiii : ∀ x, ‖muApply L η (muComp L η F₀ F₀) p2 x‖ ≤ 32 * A * (32 * A * 4) * V₃ x :=
    fun x => by
      refine (conv_norm_comp_apply hη.le F₀ p2 x).trans ?_
      simp_rw [hnp2]
      exact conv_family_conv hη u (S ×ˢ S) (fun q => θ q.1 * θ q.2) (fun q => conv_join q.1 q.2)
        (fun q => mul_nonneg (hθ _) (hθ _)) k (fun w => η * ∑ y : Site L, k w y * p y ^ 2)
        hA0 (by positivity) hk0
        (fun w => mul_nonneg hη.le (Finset.sum_nonneg fun y _ =>
          mul_nonneg (hk0 _ _) (sq_nonneg _))) hk hG₂ x
  have hiv : ∀ T : ℝ, 1 ≤ T → ∀ x, ‖muApply L η (muComp L η F₀ F₀)
      (fun x => if x ∈ lowSet L z u T then 1 else 0) x‖ ≤
        32 * A * (32 * A * (4 * T)) * V₃ x := fun T hT x => by
    set ind : Site L → ℝ := fun y => if y ∈ lowSet L z u T then 1 else 0 with hind
    have hind0 : ∀ y, 0 ≤ ind y := fun y => by simp only [hind]; split_ifs <;> norm_num
    have hnind : ∀ y, ‖(if y ∈ lowSet L z u T then (1 : ℂ) else 0)‖ = ind y := fun y => by
      simp only [hind]
      split_ifs <;> simp
    have hmaj : ∀ y, ind y ≤ 4 * T * ∑ a ∈ S, θ a * conv_rect L η ((fun a => a) a) y u :=
      fun y => conv_majorant hη y u (by linarith) fun t ht htw => by
        simp only [hind]
        split_ifs with hy
        · have hy' : η * crossWeight L y u ≤ T := (Finset.mem_filter.1 hy).2
          rw [one_mul]
          exact conv_one_weight hT ht (htw.trans (by linarith))
        · rw [zero_mul]
          exact mul_nonneg (by linarith) (conv_theta_nonneg ht.le)
    have hG₄ : ∀ w, η * ∑ y : Site L, k w y * ind y ≤ 32 * A * (4 * T) * V₂ w := fun w =>
      conv_family_conv hη u S θ (fun a => a) hθ k ind hA0 (by linarith) hk0 hind0 hk hmaj w
    refine (conv_norm_comp_apply hη.le F₀ _ x).trans ?_
    simp_rw [hnind]
    exact conv_family_conv hη u (S ×ˢ S) (fun q => θ q.1 * θ q.2) (fun q => conv_join q.1 q.2)
      (fun q => mul_nonneg (hθ _) (hθ _)) k (fun w => η * ∑ y : Site L, k w y * ind y)
      hA0 (by positivity) hk0
      (fun w => mul_nonneg hη.le (Finset.sum_nonneg fun y _ =>
        mul_nonneg (hk0 _ _) (hind0 _))) hk hG₄ x
  have hsq₂ : Real.sqrt (M₂ * Λ) = Real.sqrt M₂ * Real.sqrt Λ := Real.sqrt_mul hM₂ _
  have hsq₃ : Real.sqrt (M₃ * Λ) = Real.sqrt M₃ * Real.sqrt Λ := Real.sqrt_mul hM₃ _
  have hC : 0 ≤ C₂ + C₅ + C₆ := by positivity
  refine ⟨fun x => (hP1 x).trans (mul_le_mul_of_nonneg_right (by linarith) (hp0 x)),
    hP2.trans (mul_le_mul_of_nonneg_right (by linarith) hΛ0), fun T hT => ?_,
    fun x => (hP4 x).trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity)), ?_,
    fun T hT => ?_⟩
  · have hlogT : 0 ≤ Real.log T := Real.log_nonneg hT
    refine (hΩ L z hz (hr.trans (min_le_right _ _)) hL u T hT).trans ?_
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (by linarith))
      (by positivity)
  · have e1 := conv_muNorm_le hη.le (fun y => muComp L η F₀ F₀ u y) V₂ (by positivity) hi hL₂
    have e2 := conv_muNorm_le hη.le (muApply L η F₀ p2) V₂ (by positivity) hii hL₂
    have e3 := conv_muNorm_le hη.le (muApply L η (muComp L η F₀ F₀) p2) V₃ (by positivity)
      hiii hL₃
    rw [hsq₂] at e1 e2
    rw [hsq₃] at e3
    calc _ ≤ 32 * A * A * (Real.sqrt M₂ * Real.sqrt Λ) +
          32 * A * 4 * (Real.sqrt M₂ * Real.sqrt Λ) +
          32 * A * (32 * A * 4) * (Real.sqrt M₃ * Real.sqrt Λ) := by linarith
      _ = C₅ * Real.sqrt Λ := by rw [hC₅]; ring
      _ ≤ (C₁ + C₂ + C₅ + C₆) * Real.sqrt Λ :=
          mul_le_mul_of_nonneg_right (by linarith) hsΛ
  · have e := conv_muNorm_le hη.le _ V₃ (by positivity) (hiv T hT) hL₃
    rw [hsq₃] at e
    refine e.trans ?_
    calc 32 * A * (32 * A * (4 * T)) * (Real.sqrt M₃ * Real.sqrt Λ) = C₆ * T * Real.sqrt Λ := by
          rw [hC₆]; ring
      _ ≤ (C₁ + C₂ + C₅ + C₆) * T * Real.sqrt Λ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (by linarith)) hsΛ

/-- (12.7) [fr:squared] of Lemma 5 [fr:conv] at the free root of Lemma 2 [fr:root], window
`|E| ≤ 𝔪^{−a}`, `L ≥ 𝔪⁴`, with `a_* = 1/100` and `Ω_u = {ρ_u ≤ Y^{a_*}}`. -/
theorem colProfile_conv (a : ℝ) (ha : 0 < a) : ∃ C 𝔪₀ : ℝ, 0 < C ∧ ∀ 𝔪 : ℝ, 𝔪₀ ≤ 𝔪 →
    ∀ (L : ℕ) [NeZero L], 𝔪 ^ 4 ≤ (L : ℝ) →
    ∀ E : ℝ, |E| ≤ 𝔪 ^ (-a) → ∀ m : ℂ, FreeRoot L E (1 / 𝔪) m →
      let z : ℂ := E + ((1 / 𝔪 : ℝ) : ℂ) * m
      let η : ℝ := z.im
      let Y : ℝ := m.im
      let T : ℝ := Y ^ (1 / 100 : ℝ)
      ∀ u : Site L,
      let p : Site L → ℝ := colProfile L z u
      let p2 : Site L → ℂ := fun x => ((p x ^ 2 : ℝ) : ℂ)
      let F₀ : Matrix (Site L) (Site L) ℂ := kernelSq L z
      muNorm L η 2 (fun x => (p x : ℂ)) ^ 2 + muNorm L η 4 (fun x => (p x : ℂ)) ^ 4 ≤ C * Y ∧
      η * (lowSet L z u T).card ≤ C * Y ^ (1 + 1 / 100 : ℝ) ∧
      (∀ x : Site L, ‖muApply L η F₀ p2 x‖ ≤ C * (1 + p x ^ 2)) ∧
      muNorm L η 2 (fun y => muComp L η F₀ F₀ u y) + muNorm L η 2 (muApply L η F₀ p2) +
          muNorm L η 2 (muApply L η (muComp L η F₀ F₀) p2) ≤ C * Real.sqrt Y ∧
      muNorm L η 2 (muApply L η (muComp L η F₀ F₀)
          (fun x => if x ∈ lowSet L z u T then 1 else 0)) ≤ C * Y ^ (1 / 2 + 1 / 100 : ℝ) := by
  obtain ⟨r₀, CM, hr₀, hCM, hM⟩ := colProfile_conv_le
  obtain ⟨Ca, hCa, hW⟩ := freeRoot_window a ha
  obtain ⟨𝔪₀, h𝔪₀⟩ := hW (min r₀ (Real.exp (-Ca))) (lt_min hr₀ (Real.exp_pos _))
  refine ⟨CM * (Ca + 1), 𝔪₀, by positivity, fun 𝔪 h𝔪 L _ hL E hE m hm => ?_⟩
  intro z η Y T u p p2 F₀
  obtain ⟨hη, hr, hL2, hΛ⟩ := h𝔪₀ 𝔪 h𝔪 L hL E hE m hm
  obtain ⟨-, c2, c3, c4, c5, c6⟩ := hM L z hη (hr.trans (min_le_left _ _)) hL2 u
  change 0 < η at hη
  change 1 + |Real.log η| ≤ Ca * Y at hΛ
  have hηe : η ≤ Real.exp (-Ca) := by
    have := hr.trans (min_le_right _ _)
    change |z.re| + η ≤ Real.exp (-Ca) at this
    linarith [abs_nonneg z.re]
  have hlog : Ca ≤ |Real.log η| := by
    have h1 : Real.log η ≤ -Ca := by
      rw [← Real.log_exp (-Ca)]
      exact Real.log_le_log hη hηe
    linarith [neg_abs_le (Real.log η)]
  have hY1 : 1 ≤ Y := by
    by_contra h
    have : Ca * Y < Ca * 1 := mul_lt_mul_of_pos_left (not_le.1 h) hCa
    linarith
  have hY0 : 0 < Y := one_pos.trans_le hY1
  have hT1 : 1 ≤ T := Real.one_le_rpow hY1 (by norm_num)
  have hTY : T ≤ Y := by
    refine (Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num : (1 / 100 : ℝ) ≤ 1)).trans_eq ?_
    exact Real.rpow_one Y
  have hΛ0 : 0 ≤ 1 + |Real.log η| := by positivity
  have hsCa : Real.sqrt Ca ≤ Ca + 1 := by
    rw [show Ca + 1 = Real.sqrt ((Ca + 1) ^ 2) from (Real.sqrt_sq (by linarith)).symm]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have hsΛ : Real.sqrt (1 + |Real.log η|) ≤ (Ca + 1) * Real.sqrt Y := by
    calc Real.sqrt (1 + |Real.log η|) ≤ Real.sqrt (Ca * Y) := Real.sqrt_le_sqrt hΛ
      _ = Real.sqrt Ca * Real.sqrt Y := Real.sqrt_mul hCa.le _
      _ ≤ (Ca + 1) * Real.sqrt Y := mul_le_mul_of_nonneg_right hsCa (Real.sqrt_nonneg _)
  have hC1 : CM ≤ CM * (Ca + 1) := le_mul_of_one_le_right hCM.le (by linarith)
  refine ⟨?_, ?_, fun x => (c4 x).trans (mul_le_mul_of_nonneg_right hC1 (by positivity)), ?_, ?_⟩
  · refine c2.trans ?_
    calc CM * (1 + |Real.log η|) ≤ CM * (Ca * Y) := mul_le_mul_of_nonneg_left hΛ hCM.le
      _ ≤ CM * (Ca + 1) * Y := by nlinarith
  · refine (c3 T hT1).trans ?_
    have hlogT : Real.log T ≤ Y := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
    have hT0 : 0 ≤ T := by linarith
    calc CM * T * (1 + |Real.log η| + Real.log T) ≤ CM * T * ((Ca + 1) * Y) :=
          mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
      _ = CM * (Ca + 1) * (Y ^ (1 : ℝ) * T) := by rw [Real.rpow_one]; ring
      _ = CM * (Ca + 1) * Y ^ (1 + 1 / 100 : ℝ) := by rw [Real.rpow_add hY0]
  · refine c5.trans ?_
    calc CM * Real.sqrt (1 + |Real.log η|) ≤ CM * ((Ca + 1) * Real.sqrt Y) :=
          mul_le_mul_of_nonneg_left hsΛ hCM.le
      _ = CM * (Ca + 1) * Real.sqrt Y := by ring
  · refine (c6 T hT1).trans ?_
    calc CM * T * Real.sqrt (1 + |Real.log η|) ≤ CM * T * ((Ca + 1) * Real.sqrt Y) :=
          mul_le_mul_of_nonneg_left hsΛ (by positivity)
      _ = CM * (Ca + 1) * (Y ^ (1 / 2 : ℝ) * T) := by rw [Real.sqrt_eq_rpow]; ring
      _ = CM * (Ca + 1) * Y ^ (1 / 2 + 1 / 100 : ℝ) := by rw [Real.rpow_add hY0]

end Anderson2D.Free
