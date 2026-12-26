module

public import AndersonEdge.Bridge
public import Anderson2D.Native.CombesThomas

/-!
# The chord coordinates of the torus

The coordinates `X_x` of §75.2 [up:kinetic]: comparison with the max distance, translations, the
first and second differences along the bonds, and the bound `C_X^* C_X ≤ C(𝓛 + l⁻²)` for the
commutator with `𝓛 = 4 - σA`, `σ = 1` or `-1`.
-/

@[expose] public section

noncomputable section

namespace AndersonEdge

variable {l : ℕ} [NeZero l]

/-! ### Distances -/

/-- The cosine of the angle between two points of `ℤ/lℤ` depends only on the representative of least
modulus of their difference. -/
private theorem chord_cos_sub (x y : ZMod l) :
    Real.cos (2 * Real.pi * x.val / l - 2 * Real.pi * y.val / l) =
      Real.cos (2 * Real.pi * ((x - y).valMinAbs : ℝ) / l) := by
  have hl : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne l)
  have h : (((x - y).valMinAbs : ℤ) : ZMod l) = (((x.val : ℤ) - (y.val : ℤ) : ℤ) : ZMod l) := by
    rw [ZMod.coe_valMinAbs]
    push_cast
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 h
  have hk' : (x.val : ℝ) - y.val - ((x - y).valMinAbs : ℝ) = l * k := by exact_mod_cast hk
  have : 2 * Real.pi * x.val / l - 2 * Real.pi * y.val / l =
      2 * Real.pi * ((x - y).valMinAbs : ℝ) / l + k * (2 * Real.pi) := by
    rw [show (x.val : ℝ) = y.val + ((x - y).valMinAbs : ℝ) + l * k by linarith]
    field_simp
    ring
  rw [this, Real.cos_add_int_mul_two_pi]

/-- The squared distance of two points of one circle of radius `l / π`. -/
private theorem chord_sq_circle (r a b : ℝ) :
    (r * Real.cos a - r * Real.cos b) ^ 2 + (r * Real.sin a - r * Real.sin b) ^ 2 =
      r ^ 2 * (2 - 2 * Real.cos (a - b)) := by
  rw [Real.cos_sub]
  linear_combination r ^ 2 * Real.sin_sq_add_cos_sq a + r ^ 2 * Real.sin_sq_add_cos_sq b

/-- The squared chord distance as a function of the difference of the two sites. -/
private theorem chord_dist_sq (x y : Site l) :
    ‖chord x - chord y‖ ^ 2 =
      (l / Real.pi) ^ 2 *
        ((2 - 2 * Real.cos (2 * Real.pi * ((x.1 - y.1).valMinAbs : ℝ) / l)) +
          (2 - 2 * Real.cos (2 * Real.pi * ((x.2 - y.2).valMinAbs : ℝ) / l))) := by
  rw [mul_add, ← chord_cos_sub, ← chord_cos_sub, ← chord_sq_circle, ← chord_sq_circle,
    EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
  simp [chord, add_assoc]

/-- The chord distance is at most `2√2` times the max distance, §75.2 [up:kinetic]. -/
theorem chord_dist_le (x y : Site l) :
    ‖chord x - chord y‖ ≤ 2 * Real.sqrt 2 * (torusDist x y : ℝ) := by
  have hl : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne l)
  have key : ∀ a b : ZMod l, cyclicDist a b ≤ torusDist x y →
      (l / Real.pi) ^ 2 * (2 - 2 * Real.cos (2 * Real.pi * ((a - b).valMinAbs : ℝ) / l)) ≤
        4 * (torusDist x y : ℝ) ^ 2 := by
    intro a b hab
    have hc : cyclicDist a b = (a - b).valMinAbs.natAbs :=
      Anderson2D.Native.combesThomas_cyc_eq a b
    have hsq : ((a - b).valMinAbs : ℝ) ^ 2 ≤ (torusDist x y : ℝ) ^ 2 := by
      have h1 : |((a - b).valMinAbs : ℝ)| ≤ (torusDist x y : ℝ) := by
        rw [← Int.cast_abs, ← Nat.cast_natAbs]
        exact_mod_cast hc ▸ hab
      exact sq_le_sq' (abs_le.1 h1).1 (abs_le.1 h1).2
    have hcos := Real.one_sub_sq_div_two_le_cos
      (x := 2 * Real.pi * ((a - b).valMinAbs : ℝ) / l)
    calc (l / Real.pi) ^ 2 * (2 - 2 * Real.cos (2 * Real.pi * ((a - b).valMinAbs : ℝ) / l))
        ≤ (l / Real.pi) ^ 2 * (2 * Real.pi * ((a - b).valMinAbs : ℝ) / l) ^ 2 := by
          gcongr
          linarith
      _ = 4 * ((a - b).valMinAbs : ℝ) ^ 2 := by
          field_simp
          ring
      _ ≤ 4 * (torusDist x y : ℝ) ^ 2 := by linarith
  have h1 := key x.1 y.1 (le_max_left _ _)
  have h2 := key x.2 y.2 (le_max_right _ _)
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
  rw [chord_dist_sq, mul_add, mul_pow, mul_pow, Real.sq_sqrt zero_le_two]
  linarith

/-- The chord distance is invariant under translations, §75.2 [up:kinetic]. -/
theorem chord_dist_shift (x y a : Site l) :
    ‖chord (x + a) - chord (y + a)‖ = ‖chord x - chord y‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  simp only [chord_dist_sq, Prod.fst_add, Prod.snd_add, add_sub_add_right_eq_sub]

/-! ### Bonds -/

/-- A sum weighted by one row of the adjacency matrix is the sum over the four neighbours. -/
private theorem chord_hop_sum (g : Site l → ℝ) (x : Site l) :
    ∑ y, (hopping l x y).re * g y =
      g (x + (1, 0)) + g (x - (1, 0)) + g (x + (0, 1)) + g (x - (0, 1)) := by
  simp [hopping, add_mul, Finset.sum_add_distrib, apply_ite Complex.re, ite_mul]

/-- The entries of the adjacency matrix are real. -/
private theorem chord_hop_real (x y : Site l) : hopping l x y = ((hopping l x y).re : ℂ) :=
  Complex.ext (by simp) (by simp [hopping, apply_ite Complex.im])

/-- The entries of the adjacency matrix are nonnegative. -/
private theorem chord_hop_nonneg (x y : Site l) : 0 ≤ (hopping l x y).re := by
  simp only [hopping, Matrix.of_apply, Complex.add_re, apply_ite Complex.re, Complex.one_re,
    Complex.zero_re]
  refine add_nonneg (add_nonneg (add_nonneg ?_ ?_) ?_) ?_ <;> split_ifs <;> norm_num

/-- One chord coordinate is `l / π` times the real part of a character of one direction, and the
two directions of the bonds act on it as `1` and `0`. -/
private theorem chord_coord (i : Fin 4) :
    ∃ (p : Site l →+ ZMod l) (c : ℂ), ‖c‖ = 1 ∧
      (∀ x : Site l, chord x i = l / Real.pi * (c * (ZMod.toCircle (p x) : ℂ)).re) ∧
      (p (1, 0) = 1 ∧ p (0, 1) = 0 ∨ p (1, 0) = 0 ∧ p (0, 1) = 1) := by
  have h : ∀ v : ZMod l, (ZMod.toCircle v : ℂ) =
      Complex.exp (((2 * Real.pi * v.val / l : ℝ) : ℂ) * Complex.I) := by
    intro v
    rw [ZMod.toCircle_apply]
    congr 1
    push_cast
    ring
  have hre : ∀ v : ZMod l, ((1 : ℂ) * (ZMod.toCircle v : ℂ)).re =
      Real.cos (2 * Real.pi * v.val / l) := by
    intro v
    rw [one_mul, h, Complex.exp_ofReal_mul_I_re]
  have him : ∀ v : ZMod l, (-Complex.I * (ZMod.toCircle v : ℂ)).re =
      Real.sin (2 * Real.pi * v.val / l) := by
    intro v
    rw [neg_mul, Complex.neg_re, Complex.I_mul_re, neg_neg, h, Complex.exp_ofReal_mul_I_im]
  fin_cases i
  · refine ⟨AddMonoidHom.fst _ _, 1, by simp, fun x => ?_, Or.inl ⟨rfl, rfl⟩⟩
    rw [AddMonoidHom.coe_fst, hre]
    simp [chord]
  · refine ⟨AddMonoidHom.fst _ _, -Complex.I, by simp, fun x => ?_, Or.inl ⟨rfl, rfl⟩⟩
    rw [AddMonoidHom.coe_fst, him]
    simp [chord]
  · refine ⟨AddMonoidHom.snd _ _, 1, by simp, fun x => ?_, Or.inr ⟨rfl, rfl⟩⟩
    rw [AddMonoidHom.coe_snd, hre]
    simp [chord]
  · refine ⟨AddMonoidHom.snd _ _, -Complex.I, by simp, fun x => ?_, Or.inr ⟨rfl, rfl⟩⟩
    rw [AddMonoidHom.coe_snd, him]
    simp [chord]

/-- A function of the differences of one chord coordinate, summed over the bonds at a site: only the
two bonds of its direction contribute, and they multiply the phase by `e^{±2πi/l}`. -/
private theorem chord_bonds (i : Fin 4) (x : Site l) :
    ∃ u : ℂ, ‖u‖ = 1 ∧ ∀ F : ℝ → ℝ, F 0 = 0 →
      ∑ y, (hopping l x y).re * F (chord x i - chord y i) =
        F (l / Real.pi * (u.re - (u * (ZMod.toCircle (1 : ZMod l) : ℂ)).re)) +
        F (l / Real.pi *
          (u.re - (u * (starRingEnd ℂ) (ZMod.toCircle (1 : ZMod l) : ℂ)).re)) := by
  obtain ⟨p, c, hc, hX, hp⟩ := chord_coord (l := l) i
  refine ⟨c * (ZMod.toCircle (p x) : ℂ), by rw [norm_mul, hc, Circle.norm_coe, one_mul],
    fun F hF => ?_⟩
  have hadd : ∀ v : ZMod l, (ZMod.toCircle (v + 1) : ℂ) =
      ZMod.toCircle v * (ZMod.toCircle (1 : ZMod l) : ℂ) := by
    intro v
    rw [AddChar.map_add_eq_mul, Circle.coe_mul]
  have hsub : ∀ v : ZMod l, (ZMod.toCircle (v - 1) : ℂ) =
      ZMod.toCircle v * (starRingEnd ℂ) (ZMod.toCircle (1 : ZMod l) : ℂ) := by
    intro v
    rw [sub_eq_add_neg, AddChar.map_add_eq_mul, AddChar.map_neg_eq_inv, Circle.coe_mul,
      Circle.coe_inv_eq_conj]
  rw [chord_hop_sum (fun y => F (chord x i - chord y i))]
  rcases hp with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    simp only [hX, map_add, map_sub, h1, h2, add_zero, sub_zero, sub_self, hF, zero_add,
      hadd, hsub, mul_sub, mul_assoc]

/-- The differences of one chord coordinate along the four bonds at a site: the sum of the squares
is at most `8`, and `|(4 - A) X| ≤ 4π / l`, proof of Proposition 37 [up:dense]. -/
theorem chord_step (i : Fin 4) (x : Site l) :
    ∑ y, (hopping l x y).re * (chord x i - chord y i) ^ 2 ≤ 8 ∧
      |∑ y, (hopping l x y).re * (chord x i - chord y i)| ≤ 4 * Real.pi / l := by
  have hl : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne l)
  obtain ⟨u, hu, h⟩ := chord_bonds i x
  set q : ℂ := (ZMod.toCircle (1 : ZMod l) : ℂ) with hq
  have hqe : q = Complex.exp (((2 * Real.pi / l : ℝ) : ℂ) * Complex.I) := by
    have h1 := ZMod.toCircle_intCast (N := l) 1
    rw [Int.cast_one, Int.cast_one] at h1
    rw [hq, h1]
    congr 1
    push_cast
    ring
  have hqre : q.re = Real.cos (2 * Real.pi / l) := by rw [hqe, Complex.exp_ofReal_mul_I_re]
  have hqim : q.im = Real.sin (2 * Real.pi / l) := by rw [hqe, Complex.exp_ofReal_mul_I_im]
  have hcos : 2 - 2 * q.re ≤ (2 * Real.pi / l) ^ 2 := by
    have := Real.one_sub_sq_div_two_le_cos (x := 2 * Real.pi / l)
    rw [hqre]
    linarith
  have hsq : ∀ w : ℂ, w.re = q.re → w.im ^ 2 = q.im ^ 2 →
      (l / Real.pi * (u.re - (u * w).re)) ^ 2 ≤ 4 := by
    intro w hre him
    have h1 : (u.re - (u * w).re) ^ 2 ≤ ‖u * (1 - w)‖ ^ 2 := by
      rw [show u.re - (u * w).re = (u * (1 - w)).re by rw [mul_sub, mul_one, Complex.sub_re]]
      exact sq_le_sq' (abs_le.1 (Complex.abs_re_le_norm _)).1
        (abs_le.1 (Complex.abs_re_le_norm _)).2
    have h2 : ‖u * (1 - w)‖ ^ 2 = 2 - 2 * q.re := by
      have h3 : q.re ^ 2 + q.im ^ 2 = 1 := by
        rw [hqre, hqim]
        exact Real.cos_sq_add_sin_sq _
      rw [norm_mul, hu, one_mul, Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, hre]
      linear_combination h3 + him
    calc (l / Real.pi * (u.re - (u * w).re)) ^ 2
        = (l / Real.pi) ^ 2 * (u.re - (u * w).re) ^ 2 := mul_pow _ _ _
      _ ≤ (l / Real.pi) ^ 2 * (2 * Real.pi / l) ^ 2 :=
          mul_le_mul_of_nonneg_left ((h1.trans_eq h2).trans hcos) (sq_nonneg _)
      _ = 4 := by
          field_simp
          ring
  refine ⟨?_, ?_⟩
  · rw [h (fun t => t ^ 2) (by norm_num)]
    have h1 := hsq q rfl rfl
    have h2 := hsq ((starRingEnd ℂ) q) (Complex.conj_re _) (by rw [Complex.conj_im, neg_sq])
    linarith
  · rw [h (fun t => t) rfl]
    have hsum : l / Real.pi * (u.re - (u * q).re) +
        l / Real.pi * (u.re - (u * (starRingEnd ℂ) q).re) =
        l / Real.pi * u.re * (2 - 2 * q.re) := by
      simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
      ring
    have hq1 : q.re ≤ 1 := hqre ▸ Real.cos_le_one _
    have hu1 : |u.re| ≤ 1 := hu ▸ Complex.abs_re_le_norm u
    rw [hsum, abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ l / Real.pi),
      abs_of_nonneg (by linarith : (0 : ℝ) ≤ 2 - 2 * q.re)]
    calc l / Real.pi * |u.re| * (2 - 2 * q.re)
        ≤ l / Real.pi * 1 * (2 * Real.pi / l) ^ 2 := by
          gcongr
          linarith
      _ = 4 * Real.pi / l := by
          field_simp
          ring

/-! ### The quadratic form and the commutator -/

/-- The quadratic form of `4 - σA` as a sum over the bonds, for both signs, proof of
Proposition 37 [up:dense]. -/
theorem hopping_form {sg : ℝ} (hs : IsEdgeSign sg) (f : Site l → ℂ) :
    ∑ x, ∑ y, (hopping l x y).re * ‖f y - sg * f x‖ ^ 2 =
      2 * (∑ x, star (f x) * (4 * f x - sg * ∑ y, hopping l x y * f y)).re := by
  have hs2 : sg ^ 2 = 1 := by
    rcases hs with rfl | rfl <;> norm_num
  set c : Site l → Site l → ℝ := fun x y => ((starRingEnd ℂ) (f x) * f y).re with hc
  have hL : ∀ x y : Site l, (hopping l x y).re * ‖f y - sg * f x‖ ^ 2 =
      (hopping l x y).re * ‖f y‖ ^ 2 + (hopping l x y).re * ‖f x‖ ^ 2 -
        2 * sg * ((hopping l x y).re * c x y) := by
    intro x y
    have : ‖f y - sg * f x‖ ^ 2 = ‖f y‖ ^ 2 + ‖f x‖ ^ 2 - 2 * sg * c x y := by
      simp only [hc, Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
        Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
        Complex.ofReal_im]
      linear_combination ((f x).re ^ 2 + (f x).im ^ 2) * hs2
    rw [this]
    ring
  have hR : ∀ x : Site l,
      (star (f x) * (4 * f x - sg * ∑ y, hopping l x y * f y)).re =
        4 * ‖f x‖ ^ 2 - sg * ∑ y, (hopping l x y).re * c x y := by
    intro x
    have h1 : (star (f x) * ∑ y, hopping l x y * f y).re = ∑ y, (hopping l x y).re * c x y := by
      rw [Finset.mul_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [chord_hop_real x y, mul_left_comm, Complex.re_ofReal_mul, Complex.ofReal_re]
      rfl
    have h2 : (star (f x) * (4 * f x)).re = 4 * ‖f x‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp [Complex.mul_re, Complex.mul_im]
      ring
    rw [mul_sub, Complex.sub_re, h2, mul_left_comm, Complex.re_ofReal_mul, h1]
  have hrow : ∑ x : Site l, ∑ y, (hopping l x y).re * ‖f y‖ ^ 2 = 4 * ∑ x, ‖f x‖ ^ 2 := by
    simp only [chord_hop_sum (fun y => ‖f y‖ ^ 2), Finset.sum_add_distrib]
    rw [Anderson2D.Native.combesThomas_sum_add (fun y => ‖f y‖ ^ 2),
      Anderson2D.Native.combesThomas_sum_sub (fun y => ‖f y‖ ^ 2),
      Anderson2D.Native.combesThomas_sum_add (fun y => ‖f y‖ ^ 2),
      Anderson2D.Native.combesThomas_sum_sub (fun y => ‖f y‖ ^ 2)]
    ring
  have hcol : ∑ x : Site l, ∑ y, (hopping l x y).re * ‖f x‖ ^ 2 = 4 * ∑ x, ‖f x‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [chord_hop_sum (fun _ => ‖f x‖ ^ 2)]
    ring
  simp only [hL, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, Complex.re_sum,
    hR]
  rw [hrow, hcol]
  ring

/-- The commutator bound `C_X^* C_X ≤ 32 (4 - σA) + 32 π² l⁻²` as a quadratic form, for both signs,
proof of Proposition 37 [up:dense]. -/
theorem chord_commutator {sg : ℝ} (hs : IsEdgeSign sg) (i : Fin 4) (f : Site l → ℂ) :
    ∑ x, ‖∑ y, hopping l x y * ((chord x i - chord y i : ℝ) : ℂ) * f y‖ ^ 2 ≤
      32 * (∑ x, star (f x) * (4 * f x - sg * ∑ y, hopping l x y * f y)).re +
        32 * Real.pi ^ 2 / (l : ℝ) ^ 2 * ∑ x, ‖f x‖ ^ 2 := by
  have hsg : ‖(sg : ℂ)‖ = 1 := by
    rcases hs with rfl | rfl <;> simp
  have hx : ∀ x : Site l,
      ‖∑ y, hopping l x y * ((chord x i - chord y i : ℝ) : ℂ) * f y‖ ^ 2 ≤
        16 * (∑ y, (hopping l x y).re * ‖f y - sg * f x‖ ^ 2) +
          32 * Real.pi ^ 2 / (l : ℝ) ^ 2 * ‖f x‖ ^ 2 := by
    intro x
    obtain ⟨hsq, hlin⟩ := chord_step i x
    set a : Site l → ℝ := fun y => (hopping l x y).re with ha
    set d : Site l → ℝ := fun y => chord x i - chord y i with hd
    set g : Site l → ℂ := fun y => f y - sg * f x with hg
    have ha0 : ∀ y, 0 ≤ a y := fun y => chord_hop_nonneg x y
    have hsplit : ∑ y, hopping l x y * ((chord x i - chord y i : ℝ) : ℂ) * f y =
        (∑ y, ((a y * d y : ℝ) : ℂ) * g y) + ((∑ y, a y * d y : ℝ) : ℂ) * (sg * f x) := by
      rw [Complex.ofReal_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [chord_hop_real x y]
      simp only [ha, hd, hg]
      push_cast
      ring
    set s : ℝ := ∑ y, a y * |d y| * ‖g y‖ with hsdef
    set t : ℝ := |∑ y, a y * d y| * ‖f x‖ with htdef
    have hnorm : ‖∑ y, hopping l x y * ((chord x i - chord y i : ℝ) : ℂ) * f y‖ ≤ s + t := by
      rw [hsplit]
      refine (norm_add_le _ _).trans (add_le_add ?_ (le_of_eq ?_))
      · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun y _ => le_of_eq ?_)
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (ha0 y)]
      · rw [norm_mul, norm_mul, hsg, one_mul, Complex.norm_real, Real.norm_eq_abs]
    have hcs : s ^ 2 ≤ (∑ y, a y * d y ^ 2) * ∑ y, a y * ‖g y‖ ^ 2 :=
      Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _
        (fun y _ => mul_nonneg (ha0 y) (sq_nonneg _))
        (fun y _ => mul_nonneg (ha0 y) (sq_nonneg _))
        (fun y _ => le_of_eq (by rw [mul_pow, mul_pow, sq_abs]; ring))
    have hs2 : s ^ 2 ≤ 8 * ∑ y, a y * ‖g y‖ ^ 2 :=
      hcs.trans (mul_le_mul_of_nonneg_right hsq
        (Finset.sum_nonneg fun y _ => mul_nonneg (ha0 y) (sq_nonneg _)))
    have ht : t ≤ 4 * Real.pi / l * ‖f x‖ :=
      mul_le_mul_of_nonneg_right hlin (norm_nonneg _)
    have ht2 : t ^ 2 ≤ (4 * Real.pi / l * ‖f x‖) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) (norm_nonneg _)) ht 2
    calc ‖∑ y, hopping l x y * ((chord x i - chord y i : ℝ) : ℂ) * f y‖ ^ 2
        ≤ (s + t) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
      _ ≤ 2 * (s ^ 2 + t ^ 2) := add_sq_le
      _ ≤ 16 * (∑ y, a y * ‖g y‖ ^ 2) + 2 * (4 * Real.pi / l * ‖f x‖) ^ 2 := by linarith
      _ = _ := by ring
  refine (Finset.sum_le_sum fun x _ => hx x).trans_eq ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hopping_form hs]
  ring

end AndersonEdge
