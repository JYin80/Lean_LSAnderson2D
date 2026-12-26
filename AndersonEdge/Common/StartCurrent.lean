module

public import AndersonEdge.Common.MarkRun
public import AndersonEdge.Current.Tests
public import Anderson2D.Native.TwoCopy

/-!
# The current at the start `i`

The three inputs of §§52.5 and 53.2 at the node `i` from Proposition 22 [pr:common]: the moment of
the mixed channels, the second moment of the current, and the tests of (A) [eq:gap] and
(B) [eq:regular] on `[i, T]`.
-/

@[expose] public section

open Matrix MeasureTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Native Anderson2D.Spatial
open AndersonEdge.Current

noncomputable section

namespace AndersonEdge

/-! ### The tests of §52.5 -/

section Tests

variable {l : ℕ} [NeZero l]

/-- The masses of a state with `β, 𝔪 > 0` are nonnegative. -/
private lemma startCurrent_mass_nonneg {d : RespData l} (hm : 0 < d.m) (hβ : 0 < d.β)
    (x : Site l) : 0 ≤ d.mass x := by
  unfold RespData.mass RespData.h
  exact mul_nonneg (div_nonneg hβ.le hm.le) (sq_nonneg _)

omit [NeZero l] in
/-- A real symmetric matrix plus a real diagonal is real symmetric. -/
private lemma startCurrent_realSym {A : Matrix (Site l) (Site l) ℂ} (hA : RealSym A)
    (X : Site l → ℝ) : RealSym (A + diagonal fun x => ((X x : ℝ) : ℂ)) := by
  refine ⟨hA.1.add (isHermitian_diagonal_of_self_adjoint _
    (funext fun x => Complex.conj_ofReal (X x))), fun x z => ?_⟩
  rw [Matrix.add_apply, Complex.add_im, hA.2 x z, zero_add]
  by_cases h : x = z
  · subst h; simp
  · simp [diagonal_apply_ne _ h]

/-- The data of a state on the domain: the field is a positive root of (4.2) and `G` is the
resolvent at it. -/
private lemma startCurrent_state {H : Matrix (Site l) (Site l) ℂ} (hH : RealSym H) {E γ : ℝ}
    (hγ : 0 < γ) {p : (Site l → ℝ) × ℝ} (hp : p ∈ rootDomain' H E γ) :
    IsPositiveRoot (respHam' H p.1) E (remVar γ p.2) (stateData' H E γ p).ν ∧
      (stateData' H E γ p).G =
        (fieldPencil (respHam' H p.1) E (remVar γ p.2) (stateData' H E γ p).ν)⁻¹ := by
  obtain ⟨ν, q, hν⟩ := hp
  obtain ⟨-, e⟩ := rootField_eq' hH hν hγ
  have e' : (stateData' H E γ p).ν = ν := by
    simp only [stateData']
    exact e
  rw [e']
  refine ⟨hν.1, ?_⟩
  simp only [stateData', stateG', e]

/-- The length of a state with `𝔪 = u` and `β = e^{−s}/u` is `ue^{s/2}`, (15.4)
[eq:dictionary]. -/
private lemma startCurrent_ell {d : RespData l} {u s : ℝ} (hu : 0 < u) (hm : d.m = u)
    (hβ : d.β = 1 / u * Real.exp (-s)) : ellOf d = u * Real.exp (s / 2) := by
  have e : d.h = (Real.exp (-(s / 2)) / u) ^ 2 := by
    unfold RespData.h
    rw [hm, hβ, div_pow, ← Real.exp_natCast_mul]
    have : ((2 : ℕ) : ℝ) * -(s / 2) = -s := by push_cast; ring
    rw [this]
    field_simp
  unfold ellOf
  rw [e, Real.sqrt_sq (by positivity), one_div_div, Real.exp_neg, div_inv_eq_mul]

end Tests

/-! ### The distance, the boxes and the kernel sums -/

section Sums

open Packet (latBox)

variable {l : ℕ} [NeZero l]

omit [NeZero l] in
/-- The two max distances on the torus have the same value. -/
private lemma startCurrent_dist (x y : Site l) : Anderson2D.torusDist x y = torusDist x y := rfl

omit [NeZero l] in
/-- The max distance is symmetric. -/
private lemma startCurrent_dist_comm (x y : Site l) : torusDist x y = torusDist y x := by
  unfold torusDist cyclicDist
  rw [min_comm (x.1 - y.1).val, min_comm (x.2 - y.2).val]

/-- The max distance is at most the side. -/
private lemma startCurrent_dist_le (x y : Site l) : torusDist x y ≤ l :=
  max_le ((min_le_left _ _).trans (ZMod.val_lt _).le)
    ((min_le_left _ _).trans (ZMod.val_lt _).le)

omit [NeZero l] in
/-- Two points of a window of `m` consecutive points are at cyclic distance at most `m`. -/
private lemma startCurrent_cyc (a : ZMod l) {i j m : ℕ} (hi : i < m) (hj : j < m) :
    cyclicDist (a + (i : ZMod l)) (a + (j : ZMod l)) ≤ m := by
  have key : ∀ {i j : ℕ}, i < m → j ≤ i →
      ((a + (i : ZMod l)) - (a + (j : ZMod l))).val ≤ m := by
    intro i j hi hji
    rw [add_sub_add_left_eq_sub, ← Nat.cast_sub hji, ZMod.val_natCast]
    exact (Nat.mod_le _ _).trans (by omega)
  rcases le_total j i with h | h
  · exact (min_le_left _ _).trans (key hi h)
  · exact (min_le_right _ _).trans (key hj h)

omit [NeZero l] in
/-- Two sites of a square of side `m` are at distance at most `m`. -/
private lemma startCurrent_box {x y z : Site l} {m : ℕ} (hy : y ∈ latBox x m m)
    (hz : z ∈ latBox x m m) : torusDist y z ≤ m := by
  unfold Packet.latBox at hy hz
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hy
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hz
  rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hi hj
  exact max_le (startCurrent_cyc x.1 hi.1 hj.1) (startCurrent_cyc x.2 hi.2 hj.2)

omit [NeZero l] in
/-- A square of side `m` has at most `m²` sites. -/
private lemma startCurrent_box_card (x : Site l) (m : ℕ) : (latBox x m m).card ≤ m * m := by
  unfold Packet.latBox
  refine Finset.card_image_le.trans ?_
  rw [Finset.card_product, Finset.card_range]

/-- Every site lies in `m²` of the squares of side `m`. -/
private lemma startCurrent_average (f : Site l → ℝ) {m : ℕ} (hm : m ≤ l) :
    ∑ x, ∑ y ∈ latBox x m m, f y = (m : ℝ) ^ 2 * ∑ y, f y := by
  have h1 : ∀ x : Site l, ∑ y ∈ latBox x m m, f y =
      ∑ i ∈ Finset.range m ×ˢ Finset.range m, f (x + ((i.1 : ZMod l), (i.2 : ZMod l))) := by
    intro x
    unfold Packet.latBox
    rw [Finset.sum_image]
    · rfl
    · intro i hi j hj hij
      rw [Finset.coe_product, Set.mem_prod] at hi hj
      simp only [Finset.coe_range, Set.mem_Iio] at hi hj
      have key : ∀ {a b : ℕ}, a < m → b < m → (a : ZMod l) = (b : ZMod l) → a = b := by
        intro a b ha hb hab
        have h2 := congrArg ZMod.val hab
        rwa [ZMod.val_natCast_of_lt (lt_of_lt_of_le ha hm),
          ZMod.val_natCast_of_lt (lt_of_lt_of_le hb hm)] at h2
      have h3 := Prod.mk.inj hij
      exact Prod.ext (key hi.1 hj.1 (add_left_cancel h3.1))
        (key hi.2 hj.2 (add_left_cancel h3.2))
  rw [Finset.sum_congr rfl fun x _ => h1 x, Finset.sum_comm]
  have h4 : ∀ v : Site l, ∑ x, f (x + v) = ∑ y, f y := fun v =>
    Equiv.sum_comp (Equiv.addRight v) f
  rw [Finset.sum_congr rfl fun i _ => h4 _, Finset.sum_const, Finset.card_product,
    Finset.card_range, nsmul_eq_mul]
  push_cast
  ring

/-- The sum of a weight of mass `μ` on scaled unit squares against the kernel
`exp(−e^{−2b}r/2)`, §22.3 [sub:restart-5]. -/
private lemma startCurrent_kernel : ∃ C : ℝ, 1 ≤ C ∧ ∀ (l : ℕ) [NeZero l] (h b μ : ℝ)
    (V : Site l → ℂ), 0 < h → h ≤ 1 → 2 ≤ h * l → 0 ≤ b → UnitMass h V μ → ∀ x,
      ∑ y, ‖V y‖ * Real.exp (-(Real.exp (-(2 * b)) * (h * torusDist x y) / 2)) ≤
        C * Real.exp (4 * b) * μ := by
  obtain ⟨C, hC, H⟩ := unitMass_sum
  refine ⟨C, hC, fun l _ h b μ V hh hh1 hl hb hV x => ?_⟩
  obtain ⟨G, hG⟩ : ∃ G : Matrix (Site l) (Site l) ℂ, G = Matrix.of fun x y =>
      ((Real.exp (2 * b) * Real.exp (-(Real.exp (-(2 * b)) * (h * torusDist x y))) : ℝ) : ℂ) :=
    ⟨_, rfl⟩
  have hn : ∀ x y, ‖G x y‖ =
      Real.exp (2 * b) * Real.exp (-(Real.exp (-(2 * b)) * (h * torusDist x y))) := by
    intro x y
    rw [hG, Matrix.of_apply, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hK : ExpKernel h (2 * b) G := fun x y => (hn x y).le
  have h1 := (H l h (2 * b) μ G V hh hh1 hl (by linarith) hK hV x).1
  have e : ∀ y, ‖G x y‖ * ‖V y‖ * Real.exp (Real.exp (-(2 * b)) * (h * torusDist x y) / 2) =
      Real.exp (2 * b) *
        (‖V y‖ * Real.exp (-(Real.exp (-(2 * b)) * (h * torusDist x y) / 2))) := by
    intro y
    have e1 : Real.exp (-(Real.exp (-(2 * b)) * (h * torusDist x y))) *
        Real.exp (Real.exp (-(2 * b)) * (h * torusDist x y) / 2) =
        Real.exp (-(Real.exp (-(2 * b)) * (h * torusDist x y) / 2)) := by
      rw [← Real.exp_add]; ring_nf
    rw [hn, ← e1]; ring
  rw [Finset.sum_congr rfl fun y _ => e y, ← Finset.mul_sum] at h1
  have e2 : C * Real.exp (3 * (2 * b)) * μ = Real.exp (2 * b) * (C * Real.exp (4 * b) * μ) := by
    have : Real.exp (3 * (2 * b)) = Real.exp (2 * b) * Real.exp (4 * b) := by
      rw [← Real.exp_add]; ring_nf
    rw [this]; ring
  rw [e2] at h1
  exact le_of_mul_le_mul_left h1 (Real.exp_pos _)

/-- A power of the scaled distance is paid by the kernel. -/
private lemma startCurrent_pow (k : ℕ) {b r : ℝ} (hr : 0 ≤ r) :
    r ^ k * Real.exp (-(2 * (Real.exp (-(2 * b)) * r))) ≤
      k.factorial * Real.exp (2 * b * k) * Real.exp (-(Real.exp (-(2 * b)) * r / 2)) := by
  have h1 := Real.pow_div_factorial_le_exp (Real.exp (-(2 * b)) * r) (by positivity) k
  rw [div_le_iff₀ (by positivity), mul_pow] at h1
  have h2 : Real.exp (-(2 * b)) ^ k * Real.exp (2 * b * k) = 1 := by
    rw [← Real.exp_natCast_mul, ← Real.exp_add]
    have : (k : ℝ) * -(2 * b) + 2 * b * k = 0 := by ring
    rw [this, Real.exp_zero]
  have h3 : r ^ k ≤ k.factorial * Real.exp (2 * b * k) * Real.exp (Real.exp (-(2 * b)) * r) := by
    calc r ^ k = Real.exp (-(2 * b)) ^ k * r ^ k * Real.exp (2 * b * k) := by
          rw [mul_right_comm, h2, one_mul]
      _ ≤ Real.exp (Real.exp (-(2 * b)) * r) * k.factorial * Real.exp (2 * b * k) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = _ := by ring
  have h4 : 0 ≤ Real.exp (-(2 * b)) * r := mul_nonneg (Real.exp_pos _).le hr
  calc r ^ k * Real.exp (-(2 * (Real.exp (-(2 * b)) * r)))
      ≤ k.factorial * Real.exp (2 * b * k) * Real.exp (Real.exp (-(2 * b)) * r) *
          Real.exp (-(2 * (Real.exp (-(2 * b)) * r))) :=
        mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le
    _ = k.factorial * Real.exp (2 * b * k) * Real.exp (-(Real.exp (-(2 * b)) * r)) := by
        rw [mul_assoc, ← Real.exp_add]; ring_nf
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) (by positivity)

end Sums

/-! ### The operator norm -/

section Norm

variable {l : ℕ} [NeZero l]

/-- The Schur test for a matrix with entries below a symmetric majorant with row sums at most
`s`. -/
private lemma startCurrent_schur {M : Matrix (Site l) (Site l) ℂ} {A : Site l → Site l → ℝ}
    (hA : ∀ x y, ‖M x y‖ ≤ A x y) (hsym : ∀ x y, A x y = A y x) {s : ℝ}
    (hs : ∀ x, ∑ y, A x y ≤ s) : OpNormLe M s := by
  intro v
  have hA0 : ∀ x y, 0 ≤ A x y := fun x y => (norm_nonneg _).trans (hA x y)
  have hs0 : 0 ≤ s := (Finset.sum_nonneg fun y _ => hA0 0 y).trans (hs 0)
  have h1 : ∀ a, ‖(M *ᵥ v) a‖ ^ 2 ≤ s * ∑ b, A a b * ‖v b‖ ^ 2 := by
    intro a
    have h2 : ‖(M *ᵥ v) a‖ ≤ ∑ b, A a b * ‖v b‖ := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => ?_)
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hA a b) (norm_nonneg _)
    have h3 : (∑ b, A a b * ‖v b‖) ^ 2 ≤ (∑ b, A a b) * ∑ b, A a b * ‖v b‖ ^ 2 :=
      Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ (fun b _ => hA0 a b)
        (fun b _ => mul_nonneg (hA0 a b) (sq_nonneg _)) fun b _ => le_of_eq (by ring)
    exact (pow_le_pow_left₀ (norm_nonneg _) h2 2).trans (h3.trans
      (mul_le_mul_of_nonneg_right (hs a) (Finset.sum_nonneg fun b _ =>
        mul_nonneg (hA0 a b) (sq_nonneg _))))
  refine (Finset.sum_le_sum fun a _ => h1 a).trans ?_
  rw [← Finset.mul_sum, Finset.sum_comm, pow_two, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hs0
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun b _ => ?_
  rw [← Finset.sum_mul]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  rw [Finset.sum_congr rfl fun a _ => hsym a b]
  exact hs b

/-- The operator bound is subadditive. -/
private lemma startCurrent_opAdd {M N : Matrix (Site l) (Site l) ℂ} {s t : ℝ} (hs : 0 < s)
    (ht : 0 < t) (hM : OpNormLe M s) (hN : OpNormLe N t) : OpNormLe (M + N) (s + t) := by
  intro v
  have key : ∀ a b : ℂ, ‖a + b‖ ^ 2 ≤ (s + t) / s * ‖a‖ ^ 2 + (s + t) / t * ‖b‖ ^ 2 := by
    intro a b
    have h2 : (‖a‖ + ‖b‖) ^ 2 ≤ (s + t) / s * ‖a‖ ^ 2 + (s + t) / t * ‖b‖ ^ 2 := by
      have e : (s + t) / s * ‖a‖ ^ 2 + (s + t) / t * ‖b‖ ^ 2 - (‖a‖ + ‖b‖) ^ 2 =
          (t * ‖a‖ - s * ‖b‖) ^ 2 / (s * t) := by
        field_simp
        ring
      have : 0 ≤ (t * ‖a‖ - s * ‖b‖) ^ 2 / (s * t) := by positivity
      linarith
    exact (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le a b) 2).trans h2
  rw [Matrix.add_mulVec]
  refine (Finset.sum_le_sum fun a _ => key ((M *ᵥ v) a) ((N *ᵥ v) a)).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have h3 := mul_le_mul_of_nonneg_left (hM v) (show 0 ≤ (s + t) / s by positivity)
  have h4 := mul_le_mul_of_nonneg_left (hN v) (show 0 ≤ (s + t) / t by positivity)
  refine (add_le_add h3 h4).trans_eq ?_
  field_simp

/-- The gap at the marked root: the kernel moves by `ηe^{−e^{−2b}r}`, so `Q` moves by at most
`3ηe^{b}S` in norm, §22.3 [sub:restart-5]. -/
private lemma startCurrent_gap {G G' : Matrix (Site l) (Site l) ℂ} {h b η β S : ℝ} (hh : 0 < h)
    (hβ : 0 ≤ β) (hβh : β ≤ h ^ 2) (hη : 0 ≤ η) (hη1 : η ≤ 1) (hb : 0 ≤ b)
    (hG : ∀ x y, ‖G x y‖ ≤ Real.exp b)
    (hd : ∀ x y, ‖G' x y - G x y‖ ≤
      η * Real.exp (-(Real.exp (-(2 * b)) * (h * torusDist x y))))
    (hS : ∀ x : Site l, ∑ y, Real.exp (-(Real.exp (-(2 * b)) * (h * torusDist x y) / 2)) ≤
      S / h ^ 2)
    (hgap : OpNormLe (analyticQ G β) (3 / 4)) (hsmall : 3 * η * Real.exp b * S ≤ 1 / 8) :
    OpNormLe (analyticQ G' β) (7 / 8) := by
  have hS0 : 0 ≤ S := by
    have h1 := (Finset.sum_nonneg fun (y : Site l) _ => (Real.exp_pos
      (-(Real.exp (-(2 * b)) * (h * torusDist (0 : Site l) y) / 2))).le).trans (hS 0)
    have h2 := mul_nonneg h1 (sq_nonneg h)
    rwa [div_mul_cancel₀ _ (pow_pos hh 2).ne'] at h2
  have heb : 1 ≤ Real.exp b := Real.one_le_exp hb
  have hQ : OpNormLe (analyticQ G' β - analyticQ G β) (1 / 8) := by
    refine startCurrent_schur (A := fun x y => β * (η * Real.exp
      (-(Real.exp (-(2 * b)) * (h * torusDist x y)))) * (3 * Real.exp b)) (fun x y => ?_)
      (fun x y => by rw [startCurrent_dist_comm x y]) (fun x => ?_)
    · have e : (analyticQ G' β - analyticQ G β) x y =
          (β : ℂ) * (G' x y - G x y) * (G' x y + G x y) := by
        simp only [analyticQ, Matrix.sub_apply, Matrix.of_apply]
        ring
      have h1 : ‖G' x y - G x y‖ ≤ 1 := by
        refine (hd x y).trans ((mul_le_of_le_one_right hη ?_).trans hη1)
        exact Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))
      have h2 : ‖G' x y + G x y‖ ≤ 3 * Real.exp b := by
        have e2 : G' x y + G x y = (G' x y - G x y) + (G x y + G x y) := by ring
        rw [e2]
        refine (norm_add_le _ _).trans ?_
        have := (norm_add_le (G x y) (G x y)).trans (add_le_add (hG x y) (hG x y))
        linarith
      rw [e, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hβ]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hd x y) hβ) h2 (norm_nonneg _)
        (mul_nonneg hβ (mul_nonneg hη (Real.exp_pos _).le))
    · have h1 : ∑ y, Real.exp (-(Real.exp (-(2 * b)) * (h * torusDist x y))) ≤ S / h ^ 2 := by
        refine le_trans (Finset.sum_le_sum fun y _ => Real.exp_le_exp.2 ?_) (hS x)
        have : 0 ≤ Real.exp (-(2 * b)) * (h * torusDist x y) := by positivity
        linarith
      have e : ∑ y, β * (η * Real.exp (-(Real.exp (-(2 * b)) * (h * torusDist x y)))) *
          (3 * Real.exp b) = β * η * (3 * Real.exp b) *
            ∑ y, Real.exp (-(Real.exp (-(2 * b)) * (h * torusDist x y))) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun y _ => by ring
      rw [e]
      have h3 : β * η * (3 * Real.exp b) ≤ h ^ 2 * η * (3 * Real.exp b) := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hβh hη) ?_
        positivity
      refine (mul_le_mul h3 h1 (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)
        (mul_nonneg (mul_nonneg (sq_nonneg _) hη) (by positivity))).trans ?_
      have e3 : h ^ 2 * η * (3 * Real.exp b) * (S / h ^ 2) = 3 * η * Real.exp b * S := by
        field_simp
      rw [e3]
      exact hsmall
  have e : analyticQ G' β = analyticQ G β + (analyticQ G' β - analyticQ G β) := by abel
  rw [e, show (7 / 8 : ℝ) = 3 / 4 + 1 / 8 by norm_num]
  exact startCurrent_opAdd (by norm_num) (by norm_num) hgap hQ

end Norm

/-! ### The two-copy matrix -/

section Current

variable {l : ℕ} [NeZero l]

/-- The squared entries of the two-copy matrix of §52.5 [sub:integer-current-5]. -/
private lemma startCurrent_entry {a : Site l → ℝ} {δ : ℝ} {d : RespData l}
    (hw : ∀ i, 0 ≤ Sum.elim (fun x => d.β * d.y x) (fun x => a x + δ) i) (i j : Site l ⊕ Site l) :
    ‖ctTwo 1 δ a d i j‖ ^ 2 = Sum.elim (fun x => d.β * d.y x) (fun x => a x + δ) i *
      ‖d.G (twoSite i) (twoSite j)‖ ^ 2 *
        Sum.elim (fun x => d.β * d.y x) (fun x => a x + δ) j := by
  have h : ∀ i, twoW 1 δ a d i =
      Real.sqrt (Sum.elim (fun x => d.β * d.y x) (fun x => a x + δ) i) := by
    rintro (x | x) <;> simp [twoW]
  simp only [ctTwo, Matrix.of_apply, h, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (hw _)]

/-- The mixed moment of §52.5 [sub:integer-current-5] from the decay of the kernel. -/
private lemma startCurrent_J (k : ℕ) {a : Site l → ℝ} {δ h b B Y S W : ℝ} {d : RespData l}
    (hh : 0 < h) (hβ : 0 < d.β) (hρ : Real.sqrt d.h ≤ h) (hy : ∀ x, 0 ≤ d.y x ∧ d.y x ≤ Y)
    (hG : ∀ x y, ‖d.G x y‖ ≤ B * Real.exp (-(Real.exp (-(2 * b)) * (h * torusDist x y))))
    (hw : ∀ x, 0 ≤ a x + δ)
    (hS : ∀ x : Site l,
      ∑ y, Real.exp (-(Real.exp (-(2 * b)) * (h * torusDist x y) / 2)) ≤ S)
    (hW : ∑ x, (a x + δ) ≤ W) :
    ctJ k d (ctTwo 1 δ a d) ≤
      W * (Y * B ^ 2 * (k.factorial * Real.exp (2 * b * k)) * S) / (l : ℝ) ^ 2 := by
  have hw' : ∀ i, 0 ≤ Sum.elim (fun x => d.β * d.y x) (fun x => a x + δ) i := by
    rintro (x | x)
    · exact mul_nonneg hβ.le (hy x).1
    · exact hw x
  have hY : 0 ≤ Y := (hy 0).1.trans (hy 0).2
  have hS0 : 0 ≤ S := (Finset.sum_nonneg fun (y : Site l) _ => (Real.exp_pos _).le).trans (hS 0)
  obtain ⟨F, hF⟩ : ∃ F, F = (k.factorial : ℝ) * Real.exp (2 * b * k) := ⟨_, rfl⟩
  have hF0 : 0 ≤ F := hF ▸ by positivity
  have h1 : ∀ x z : Site l, d.rho z x ^ k * ‖ctTwo 1 δ a d (Sum.inr z) (Sum.inl x)‖ ^ 2 ≤
      (a z + δ) * (d.β * Y * B ^ 2 * F) *
        Real.exp (-(Real.exp (-(2 * b)) * (h * torusDist z x) / 2)) := by
    intro x z
    obtain ⟨r, hr⟩ : ∃ r, r = h * torusDist z x := ⟨_, rfl⟩
    have hr0 : 0 ≤ r := hr ▸ mul_nonneg hh.le (Nat.cast_nonneg _)
    have hρ0 : 0 ≤ d.rho z x := mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)
    have hρr : d.rho z x ≤ r := by
      unfold RespData.rho
      rw [startCurrent_dist, hr, mul_comm h]
      exact mul_le_mul_of_nonneg_left hρ (Nat.cast_nonneg _)
    have hg := hG z x
    rw [← hr] at hg ⊢
    have hg2 : ‖d.G z x‖ ^ 2 ≤ B ^ 2 * Real.exp (-(2 * (Real.exp (-(2 * b)) * r))) := by
      refine (pow_le_pow_left₀ (norm_nonneg _) hg 2).trans_eq ?_
      rw [mul_pow, ← Real.exp_natCast_mul]
      push_cast
      ring_nf
    rw [startCurrent_entry hw']
    simp only [Sum.elim_inl, Sum.elim_inr, twoSite, id]
    have h2 := startCurrent_pow k (b := b) hr0
    rw [← hF] at h2
    have h3 : d.rho z x ^ k ≤ r ^ k := pow_le_pow_left₀ hρ0 hρr k
    have h4 : d.β * d.y x ≤ d.β * Y := mul_le_mul_of_nonneg_left (hy x).2 hβ.le
    have h5 : ‖d.G z x‖ ^ 2 * (d.β * d.y x) ≤
        B ^ 2 * Real.exp (-(2 * (Real.exp (-(2 * b)) * r))) * (d.β * Y) :=
      mul_le_mul hg2 h4 (mul_nonneg hβ.le (hy x).1) (by positivity)
    calc d.rho z x ^ k * ((a z + δ) * ‖d.G z x‖ ^ 2 * (d.β * d.y x))
        = d.rho z x ^ k * ((a z + δ) * (‖d.G z x‖ ^ 2 * (d.β * d.y x))) := by ring
      _ ≤ r ^ k * ((a z + δ) * (B ^ 2 * Real.exp (-(2 * (Real.exp (-(2 * b)) * r))) *
            (d.β * Y))) := by
          refine mul_le_mul h3 (mul_le_mul_of_nonneg_left h5 (hw z)) ?_ (pow_nonneg hr0 _)
          exact mul_nonneg (hw z) (mul_nonneg (sq_nonneg _) (mul_nonneg hβ.le (hy x).1))
      _ = (a z + δ) * (d.β * Y * B ^ 2) *
            (r ^ k * Real.exp (-(2 * (Real.exp (-(2 * b)) * r)))) := by ring
      _ ≤ (a z + δ) * (d.β * Y * B ^ 2) *
            (F * Real.exp (-(Real.exp (-(2 * b)) * r / 2))) :=
          mul_le_mul_of_nonneg_left h2 (mul_nonneg (hw z)
            (mul_nonneg (mul_nonneg hβ.le hY) (sq_nonneg _)))
      _ = _ := by ring
  have h6 : ∑ z, ∑ x, d.rho z x ^ k * ‖ctTwo 1 δ a d (Sum.inr z) (Sum.inl x)‖ ^ 2 ≤
      W * (d.β * Y * B ^ 2 * F * S) := by
    have h7 : ∀ z, ∑ x, d.rho z x ^ k * ‖ctTwo 1 δ a d (Sum.inr z) (Sum.inl x)‖ ^ 2 ≤
        (a z + δ) * (d.β * Y * B ^ 2 * F * S) := by
      intro z
      refine (Finset.sum_le_sum fun x _ => h1 x z).trans ?_
      rw [← Finset.mul_sum, mul_assoc]
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hS z) ?_) (hw z)
      exact mul_nonneg (mul_nonneg (mul_nonneg hβ.le hY) (sq_nonneg _)) hF0
    refine (Finset.sum_le_sum fun z _ => h7 z).trans ?_
    rw [← Finset.sum_mul]
    refine mul_le_mul_of_nonneg_right hW ?_
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hβ.le hY) (sq_nonneg _)) hF0) hS0
  have hl0 : (0 : ℝ) < l := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne l)
  unfold ctJ
  rw [← hF, div_le_iff₀ (mul_pos hβ (pow_pos hl0 2))]
  refine h6.trans_eq ?_
  field_simp

/-- The second moment of the current from the decay of the kernel and a bound `M` of the part of
the active copy, §52.5 [sub:integer-current-5]. -/
private lemma startCurrent_energy {a f : Site l → ℝ} {δ h b B Y S T W M : ℝ} {d : RespData l}
    (hh : 0 < h) (hβ : 0 < d.β) (hy : ∀ x, 0 ≤ d.y x ∧ d.y x ≤ Y)
    (hG : ∀ x y, ‖d.G x y‖ ≤ B * Real.exp (-(Real.exp (-(2 * b)) * (h * torusDist x y))))
    (hw : ∀ x, 0 ≤ a x + δ) (hf : ∀ x y, |f x - f y| ≤ torusDist x y)
    (hS : ∀ x : Site l,
      ∑ y, Real.exp (-(Real.exp (-(2 * b)) * (h * torusDist x y) / 2)) ≤ S)
    (hT : ∀ x : Site l,
      ∑ y, (a y + δ) * Real.exp (-(Real.exp (-(2 * b)) * (h * torusDist x y) / 2)) ≤ T)
    (hW : ∑ x, (a x + δ) ≤ W)
    (hM : ∑ x, ∑ x', (d.β * d.y x) * ‖d.G x x'‖ ^ 2 * (d.β * d.y x') * (f x - f x') ^ 2 ≤ M) :
    ctEnergy (ctTwo 1 δ a d) f ≤
      (M + 2 * (W * (d.β * Y * B ^ 2 * (2 * Real.exp (4 * b)) * S / h ^ 2)) +
        W * (B ^ 2 * (2 * Real.exp (4 * b)) * T / h ^ 2)) / 2 := by
  have hw' : ∀ i, 0 ≤ Sum.elim (fun x => d.β * d.y x) (fun x => a x + δ) i := by
    rintro (x | x)
    · exact mul_nonneg hβ.le (hy x).1
    · exact hw x
  have hY : 0 ≤ Y := (hy 0).1.trans (hy 0).2
  have hS0 : 0 ≤ S := (Finset.sum_nonneg fun (y : Site l) _ => (Real.exp_pos _).le).trans (hS 0)
  have hT0 : 0 ≤ T :=
    (Finset.sum_nonneg fun y _ => mul_nonneg (hw y) (Real.exp_pos _).le).trans (hT 0)
  have hW0 : 0 ≤ W := (Finset.sum_nonneg fun y _ => hw y).trans hW
  obtain ⟨F, hF⟩ : ∃ F, F = 2 * Real.exp (4 * b) := ⟨_, rfl⟩
  have hF0 : 0 ≤ F := hF ▸ by positivity
  obtain ⟨K, hK⟩ : ∃ K : Site l → Site l → ℝ, K = fun x y =>
      Real.exp (-(Real.exp (-(2 * b)) * (h * torusDist x y) / 2)) := ⟨_, rfl⟩
  have hK0 : ∀ x y, 0 ≤ K x y := fun x y => hK ▸ (Real.exp_pos _).le
  have hKs : ∀ x y, K x y = K y x := fun x y => by
    rw [hK]
    simp only [startCurrent_dist_comm x y]
  have hKS : ∀ x, ∑ y, K x y ≤ S := fun x => hK ▸ hS x
  have hKT : ∀ x, ∑ y, (a y + δ) * K x y ≤ T := fun x => hK ▸ hT x
  -- the pair of a squared entry and a squared difference
  have hg : ∀ x y, ‖d.G x y‖ ^ 2 * (f x - f y) ^ 2 ≤ B ^ 2 * F / h ^ 2 * K x y := by
    intro x y
    obtain ⟨r, hr⟩ : ∃ r, r = h * torusDist x y := ⟨_, rfl⟩
    have hr0 : 0 ≤ r := hr ▸ mul_nonneg hh.le (Nat.cast_nonneg _)
    have h1 := hG x y
    rw [← hr] at h1
    have hg2 : ‖d.G x y‖ ^ 2 ≤ B ^ 2 * Real.exp (-(2 * (Real.exp (-(2 * b)) * r))) := by
      refine (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans_eq ?_
      rw [mul_pow, ← Real.exp_natCast_mul]
      push_cast
      ring_nf
    have hf2 : (f x - f y) ^ 2 ≤ r ^ 2 / h ^ 2 := by
      have e : r ^ 2 / h ^ 2 = (torusDist x y : ℝ) ^ 2 := by
        rw [hr]; field_simp
      rw [e, ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hf x y) 2
    have h2 := startCurrent_pow 2 (b := b) hr0
    have e2 : ((2 : ℕ).factorial : ℝ) * Real.exp (2 * b * (2 : ℕ)) = F := by
      rw [hF, Nat.factorial_two]
      push_cast
      ring_nf
    rw [e2] at h2
    have e3 : K x y = Real.exp (-(Real.exp (-(2 * b)) * r / 2)) := by rw [hK, hr]
    rw [e3]
    calc ‖d.G x y‖ ^ 2 * (f x - f y) ^ 2
        ≤ B ^ 2 * Real.exp (-(2 * (Real.exp (-(2 * b)) * r))) * (r ^ 2 / h ^ 2) :=
          mul_le_mul hg2 hf2 (sq_nonneg _) (by positivity)
      _ = B ^ 2 / h ^ 2 * (r ^ 2 * Real.exp (-(2 * (Real.exp (-(2 * b)) * r)))) := by ring
      _ ≤ B ^ 2 / h ^ 2 * (F * Real.exp (-(Real.exp (-(2 * b)) * r / 2))) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = _ := by ring
  have hC0 : 0 ≤ B ^ 2 * F / h ^ 2 := by positivity
  -- active against permanent
  have hAB : ∑ x, ∑ z, (d.β * d.y x) * ‖d.G x z‖ ^ 2 * (a z + δ) * (f x - f z) ^ 2 ≤
      W * (d.β * Y * B ^ 2 * F * S / h ^ 2) := by
    have h1 : ∀ x z, (d.β * d.y x) * ‖d.G x z‖ ^ 2 * (a z + δ) * (f x - f z) ^ 2 ≤
        (a z + δ) * (d.β * Y * (B ^ 2 * F / h ^ 2)) * K z x := by
      intro x z
      have h2 : (d.β * d.y x) * (‖d.G x z‖ ^ 2 * (f x - f z) ^ 2) ≤
          (d.β * Y) * (B ^ 2 * F / h ^ 2 * K x z) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (hy x).2 hβ.le) (hg x z) (by positivity)
          (mul_nonneg hβ.le hY)
      have h3 := mul_le_mul_of_nonneg_left h2 (hw z)
      rw [hKs z x]
      calc _ = (a z + δ) * ((d.β * d.y x) * (‖d.G x z‖ ^ 2 * (f x - f z) ^ 2)) := by ring
        _ ≤ _ := h3
        _ = _ := by ring
    rw [Finset.sum_comm]
    have h4 : ∀ z, ∑ x, (d.β * d.y x) * ‖d.G x z‖ ^ 2 * (a z + δ) * (f x - f z) ^ 2 ≤
        (a z + δ) * (d.β * Y * (B ^ 2 * F / h ^ 2) * S) := by
      intro z
      refine (Finset.sum_le_sum fun x _ => h1 x z).trans ?_
      rw [← Finset.mul_sum, mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hKS z)
        (mul_nonneg (mul_nonneg hβ.le hY) hC0)) (hw z)
    refine (Finset.sum_le_sum fun z _ => h4 z).trans ?_
    rw [← Finset.sum_mul]
    refine (mul_le_mul_of_nonneg_right hW (mul_nonneg (mul_nonneg (mul_nonneg hβ.le hY) hC0)
      hS0)).trans_eq ?_
    ring
  -- permanent against permanent
  have hBB : ∑ z, ∑ z', (a z + δ) * ‖d.G z z'‖ ^ 2 * (a z' + δ) * (f z - f z') ^ 2 ≤
      W * (B ^ 2 * F * T / h ^ 2) := by
    have h4 : ∀ z, ∑ z', (a z + δ) * ‖d.G z z'‖ ^ 2 * (a z' + δ) * (f z - f z') ^ 2 ≤
        (a z + δ) * (B ^ 2 * F / h ^ 2 * T) := by
      intro z
      have h1 : ∀ z', (a z + δ) * ‖d.G z z'‖ ^ 2 * (a z' + δ) * (f z - f z') ^ 2 ≤
          (a z + δ) * (B ^ 2 * F / h ^ 2) * ((a z' + δ) * K z z') := by
        intro z'
        have h2 := mul_le_mul_of_nonneg_left (hg z z') (mul_nonneg (hw z) (hw z'))
        calc _ = (a z + δ) * (a z' + δ) * (‖d.G z z'‖ ^ 2 * (f z - f z') ^ 2) := by ring
          _ ≤ _ := h2
          _ = _ := by ring
      refine (Finset.sum_le_sum fun z' _ => h1 z').trans ?_
      rw [← Finset.mul_sum, mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hKT z) hC0) (hw z)
    refine (Finset.sum_le_sum fun z _ => h4 z).trans ?_
    rw [← Finset.sum_mul]
    refine (mul_le_mul_of_nonneg_right hW (mul_nonneg hC0 hT0)).trans_eq ?_
    ring
  have hBA : ∑ z, ∑ x, (a z + δ) * ‖d.G z x‖ ^ 2 * (d.β * d.y x) * (f z - f x) ^ 2 ≤
      W * (d.β * Y * B ^ 2 * F * S / h ^ 2) := by
    have h1 : ∀ z x, (a z + δ) * ‖d.G z x‖ ^ 2 * (d.β * d.y x) * (f z - f x) ^ 2 ≤
        (a z + δ) * (d.β * Y * (B ^ 2 * F / h ^ 2)) * K z x := by
      intro z x
      have h2 : (d.β * d.y x) * (‖d.G z x‖ ^ 2 * (f z - f x) ^ 2) ≤
          (d.β * Y) * (B ^ 2 * F / h ^ 2 * K z x) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (hy x).2 hβ.le) (hg z x) (by positivity)
          (mul_nonneg hβ.le hY)
      have h3 := mul_le_mul_of_nonneg_left h2 (hw z)
      calc _ = (a z + δ) * ((d.β * d.y x) * (‖d.G z x‖ ^ 2 * (f z - f x) ^ 2)) := by ring
        _ ≤ _ := h3
        _ = _ := by ring
    have h4 : ∀ z, ∑ x, (a z + δ) * ‖d.G z x‖ ^ 2 * (d.β * d.y x) * (f z - f x) ^ 2 ≤
        (a z + δ) * (d.β * Y * (B ^ 2 * F / h ^ 2) * S) := by
      intro z
      refine (Finset.sum_le_sum fun x _ => h1 z x).trans ?_
      rw [← Finset.mul_sum, mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hKS z)
        (mul_nonneg (mul_nonneg hβ.le hY) hC0)) (hw z)
    refine (Finset.sum_le_sum fun z _ => h4 z).trans ?_
    rw [← Finset.sum_mul]
    refine (mul_le_mul_of_nonneg_right hW (mul_nonneg (mul_nonneg (mul_nonneg hβ.le hY) hC0)
      hS0)).trans_eq ?_
    ring
  unfold ctEnergy
  have e : ∑ i, ∑ j, ‖ctTwo 1 δ a d i j‖ ^ 2 * (f (twoSite i) - f (twoSite j)) ^ 2 =
      (∑ x, ∑ x', (d.β * d.y x) * ‖d.G x x'‖ ^ 2 * (d.β * d.y x') * (f x - f x') ^ 2) +
      (∑ x, ∑ z, (d.β * d.y x) * ‖d.G x z‖ ^ 2 * (a z + δ) * (f x - f z) ^ 2) +
      ((∑ z, ∑ x, (a z + δ) * ‖d.G z x‖ ^ 2 * (d.β * d.y x) * (f z - f x) ^ 2) +
      ∑ z, ∑ z', (a z + δ) * ‖d.G z z'‖ ^ 2 * (a z' + δ) * (f z - f z') ^ 2) := by
    simp only [startCurrent_entry hw', Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, twoSite,
      id, Finset.sum_add_distrib]
    abel
  rw [e, ← hF]
  linarith

end Current

/-! ### The native state -/

section Native

variable {l : ℕ} [NeZero l]

/-- `∑_b c_b(1 + ρ_ab)^{−4} ≤ 2K_V` under the mass cap `c(B_{Rℓ}) ≤ K_V R²`. -/
private lemma startCurrent_shell {d : RespData l} (hc : ∀ a, 0 < d.mass a) {KV : ℝ}
    (hcap : MassCap d KV) (hKV : 0 ≤ KV) (a : Site l) :
    ∑ b, d.mass b / (1 + d.rho a b) ^ 4 ≤ 2 * KV := by
  have hρ : ∀ b, 0 ≤ d.rho a b := fun b => mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)
  set n : Site l → ℕ := fun b => ⌊d.rho a b⌋₊ with hn
  set N : ℕ := Finset.univ.sup n + 1 with hN
  have hmaps : ∀ b ∈ (Finset.univ : Finset (Site l)), n b ∈ Finset.range N := fun b hb =>
    Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.le_sup hb))
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hshell : ∀ j ∈ Finset.range N,
      ∑ b ∈ Finset.univ.filter (fun b => n b = j), d.mass b / (1 + d.rho a b) ^ 4 ≤
        KV * (((1 + j : ℕ) : ℝ) ^ 2)⁻¹ := by
    intro j _
    have hj : (0 : ℝ) < (j : ℝ) + 1 := by positivity
    have h1 : ∑ b ∈ Finset.univ.filter (fun b => n b = j), d.mass b / (1 + d.rho a b) ^ 4 ≤
        ∑ b ∈ Finset.univ.filter (fun b => n b = j), d.mass b / ((j : ℝ) + 1) ^ 4 := by
      refine Finset.sum_le_sum fun b hb => ?_
      rw [Finset.mem_filter] at hb
      refine div_le_div_of_nonneg_left (hc b).le (pow_pos hj 4) (pow_le_pow_left₀ hj.le ?_ 4)
      have h2 : (j : ℝ) ≤ d.rho a b := by
        rw [← hb.2]
        exact Nat.floor_le (hρ b)
      linarith
    have h3 : ∑ b ∈ Finset.univ.filter (fun b => n b = j), d.mass b ≤
        KV * ((j : ℝ) + 1) ^ 2 := by
      refine le_trans ?_ (hcap a ((j : ℝ) + 1) (by linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]))
      rw [Finset.sum_filter]
      refine Finset.sum_le_sum fun b _ => ?_
      by_cases hb : n b = j
      · have h4 : d.rho a b ≤ (j : ℝ) + 1 := by
          rw [← hb]
          exact (Nat.lt_floor_add_one _).le
        rw [ite_eq_left hb, ite_eq_left h4]
      · rw [ite_eq_right hb]
        split_ifs
        exacts [(hc b).le, le_rfl]
    refine h1.trans ?_
    rw [← Finset.sum_div]
    refine (div_le_div_of_nonneg_right h3 (pow_nonneg hj.le 4)).trans (le_of_eq ?_)
    have h5 : (j : ℝ) + 1 ≠ 0 := hj.ne'
    push_cast
    rw [add_comm (1 : ℝ)]
    field_simp
  refine (Finset.sum_le_sum hshell).trans ?_
  rw [← Finset.mul_sum, mul_comm 2 KV]
  refine mul_le_mul_of_nonneg_left ?_ hKV
  have h1 := sum_Ioo_inv_sq_le (α := ℝ) 0 (N + 1)
  have h2 : Finset.Ioo 0 (N + 1) = Finset.Ico 1 (N + 1) := by
    ext i
    simp only [Finset.mem_Ioo, Finset.mem_Ico]
    omega
  rw [h2, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel] at h1
  simpa using h1

/-- The second moment of the current at the native state: it is at most `4uΣy²S` with
`S_x = Σ_b c_bρ_xb²D_xb`, and the masses, the second and the fourth moments bound it by `Cul²`,
§52.5 [sub:integer-current-5]. -/
private lemma startCurrent_native {d : RespData l} {mhi K2 : ℝ} (hm : 0 < d.m) (hβ : 0 < d.β)
    (hy : ∀ x, 0 < d.y x) (hmhi : 0 ≤ mhi) (h1 : 1 ≤ ellOf d) (hl : ellOf d ≤ l)
    {G : CellGrid l} (hG : G.Comparable (1 / 4) 4 (ellOf d))
    (hmass : ∀ I, G.cellMass d.mass I ≤ mhi) (hJ : d.J 2 + d.J 4 ≤ K2) :
    ∑ x, ∑ x', (d.β * d.y x) * ‖d.G x x'‖ ^ 2 * (d.β * d.y x') * (torusDist x x' : ℝ) ^ 2 ≤
      d.m * (100 * mhi * (l : ℝ) ^ 2) * Real.sqrt (200 * mhi * (8 * K2)) := by
  have hh : 0 < d.h := div_pos hβ hm
  have hc : ∀ x, 0 < d.mass x := fun x => mul_pos hh (pow_pos (hy x) 2)
  have hρ : ∀ x y, 0 ≤ d.rho x y := fun x y =>
    mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)
  have hD : ∀ x y, 0 ≤ d.D x y := fun x y => div_nonneg (sq_nonneg _)
    (mul_nonneg (mul_nonneg hm.le (hc x).le) (hc y).le)
  have hcap : MassCap d (100 * mhi) := by
    have h2 := massCap_of_cells (1 / 4) 4 mhi (by norm_num) hmhi l d G hc hh h1 hG hmass
    have e : (2 / (1 / 4 : ℝ) + 2) ^ 2 * mhi = 100 * mhi := by norm_num
    rwa [e] at h2
  have hℓ : 0 < ellOf d := lt_of_lt_of_le one_pos h1
  have hℓh : ellOf d ^ 2 * d.h = 1 := by
    unfold ellOf
    rw [div_pow, one_pow, Real.sq_sqrt hh.le, one_div_mul_cancel hh.ne']
  -- the total of `y²`
  have hy2 : ∑ x, d.y x ^ 2 ≤ 100 * mhi * (l : ℝ) ^ 2 := by
    have hR : (1 : ℝ) ≤ l / ellOf d := by rw [one_le_div hℓ]; exact hl
    have h2 := hcap 0 _ hR
    have h3 : ∀ b : Site l, d.rho 0 b ≤ l / ellOf d := by
      intro b
      have e : d.rho 0 b = (torusDist 0 b : ℝ) / ellOf d := by
        unfold RespData.rho ellOf
        rw [startCurrent_dist, one_div, div_inv_eq_mul]
      rw [e]
      exact div_le_div_of_nonneg_right (by exact_mod_cast startCurrent_dist_le 0 b) hℓ.le
    rw [Finset.sum_congr rfl fun b _ => ite_eq_left (h3 b)] at h2
    have e2 : ∑ x, d.y x ^ 2 = ellOf d ^ 2 * ∑ x, d.mass x := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      unfold RespData.mass
      rw [← mul_assoc, hℓh, one_mul]
    rw [e2]
    refine (mul_le_mul_of_nonneg_left h2 (sq_nonneg _)).trans_eq ?_
    rw [div_pow]
    field_simp
  -- the sum `S_x`
  have hS : ∀ x, ∑ b, d.mass b * d.rho x b ^ 2 * d.D x b ≤
      Real.sqrt (200 * mhi * (8 * K2)) := by
    intro x
    have hA : ∑ b, d.mass b / (1 + d.rho x b) ^ 4 ≤ 200 * mhi := by
      have := startCurrent_shell hc hcap (by positivity) x
      linarith
    have hB : ∑ b, d.mass b * (1 + d.rho x b) ^ 4 * d.rho x b ^ 4 * d.D x b ^ 2 ≤ 8 * K2 := by
      have hsup : ∀ k : ℕ, ∑ b, d.mass b * d.rho x b ^ (2 * k) * d.D x b ^ 2 ≤ d.J k := fun k =>
        le_ciSup (f := fun a => ∑ b, d.mass b * d.rho a b ^ (2 * k) * d.D a b ^ 2)
          (Finite.bddAbove_range _) x
      have h2 : ∀ b, d.mass b * (1 + d.rho x b) ^ 4 * d.rho x b ^ 4 * d.D x b ^ 2 ≤
          8 * (d.mass b * d.rho x b ^ (2 * 2) * d.D x b ^ 2) +
            8 * (d.mass b * d.rho x b ^ (2 * 4) * d.D x b ^ 2) := by
        intro b
        obtain ⟨t, ht⟩ : ∃ t, t = d.rho x b := ⟨_, rfl⟩
        have ht0 : 0 ≤ t := ht ▸ hρ x b
        have h3 : (1 + t) ^ 4 ≤ 8 * (1 + t ^ 4) := by
          have h4 : (1 + t) ^ 2 ≤ 2 * (1 + t ^ 2) := by nlinarith [sq_nonneg (1 - t)]
          have h5 : ((1 + t) ^ 2) ^ 2 ≤ (2 * (1 + t ^ 2)) ^ 2 :=
            pow_le_pow_left₀ (sq_nonneg _) h4 2
          nlinarith [sq_nonneg (1 - t ^ 2)]
        have h6 := mul_le_mul_of_nonneg_left h3 (mul_nonneg (mul_nonneg (hc b).le
          (pow_nonneg ht0 4)) (sq_nonneg (d.D x b)))
        rw [← ht]
        calc _ = d.mass b * t ^ 4 * d.D x b ^ 2 * (1 + t) ^ 4 := by ring
          _ ≤ _ := h6
          _ = _ := by ring
      refine (Finset.sum_le_sum fun b _ => h2 b).trans ?_
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      have h7 := hsup 2
      have h8 := hsup 4
      linarith
    have hCS : (∑ b, d.mass b * d.rho x b ^ 2 * d.D x b) ^ 2 ≤
        (∑ b, d.mass b / (1 + d.rho x b) ^ 4) *
          ∑ b, d.mass b * (1 + d.rho x b) ^ 4 * d.rho x b ^ 4 * d.D x b ^ 2 := by
      refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
        (fun b _ => div_nonneg (hc b).le (pow_nonneg (by linarith [hρ x b]) _))
        (fun b _ => mul_nonneg (mul_nonneg (mul_nonneg (hc b).le
          (pow_nonneg (by linarith [hρ x b]) _)) (pow_nonneg (hρ x b) _)) (sq_nonneg _))
        fun b _ => le_of_eq ?_
      have h9 : (1 + d.rho x b) ^ 4 ≠ 0 := pow_ne_zero _ (by linarith [hρ x b])
      rw [div_mul_eq_mul_div, eq_div_iff h9]
      ring
    have h10 := hCS.trans (mul_le_mul hA hB (Finset.sum_nonneg fun b _ =>
      mul_nonneg (mul_nonneg (mul_nonneg (hc b).le (pow_nonneg (by linarith [hρ x b]) _))
        (pow_nonneg (hρ x b) _)) (sq_nonneg _)) (by positivity))
    exact Real.le_sqrt_of_sq_le h10
  -- the identity with `D`
  have e : ∀ x x', (d.β * d.y x) * ‖d.G x x'‖ ^ 2 * (d.β * d.y x') * (torusDist x x' : ℝ) ^ 2 =
      d.m * (d.y x ^ 2 * (d.mass x' * d.rho x x' ^ 2 * d.D x x')) := by
    intro x x'
    have hC : ‖d.C x x'‖ ^ 2 = d.β ^ 2 * d.y x * d.y x' * ‖d.G x x'‖ ^ 2 := by
      have e1 : d.C x x' = (d.β : ℂ) * (Real.sqrt (d.y x) : ℂ) * d.G x x' *
          (Real.sqrt (d.y x') : ℂ) := rfl
      rw [e1, norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Complex.norm_real, Real.norm_of_nonneg hβ.le, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, mul_pow, mul_pow,
        Real.sq_sqrt (hy x).le, Real.sq_sqrt (hy x').le]
      ring
    have hρ2 : d.rho x x' ^ 2 = (torusDist x x' : ℝ) ^ 2 * d.h := by
      unfold RespData.rho
      rw [startCurrent_dist, mul_pow, Real.sq_sqrt hh.le]
    unfold RespData.D
    rw [hC, hρ2]
    unfold RespData.mass RespData.h
    have := (hy x).ne'
    have := (hy x').ne'
    have := hm.ne'
    have := hβ.ne'
    field_simp
  rw [Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun x' _ => e x x']
  have h11 : ∀ x, ∑ x', d.m * (d.y x ^ 2 * (d.mass x' * d.rho x x' ^ 2 * d.D x x')) ≤
      d.m * (d.y x ^ 2 * Real.sqrt (200 * mhi * (8 * K2))) := by
    intro x
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hS x) (sq_nonneg _)) hm.le
  refine (Finset.sum_le_sum fun x _ => h11 x).trans ?_
  rw [← Finset.mul_sum, ← Finset.sum_mul]
  have h12 := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hy2 (Real.sqrt_nonneg (200 * mhi * (8 * K2)))) hm.le
  refine h12.trans_eq ?_
  ring

end Native

/-! ### The state at `z = −i` -/

section Start

variable {l : ℕ} [NeZero l]

/-- The state at `z = −i` with the potential `Z + Δ` and the strengths `a` is the positive root of
(4.2) for the operator `A + diag(Z)` with the diagonal `Δ − ia − iδ`, §22.3 [sub:restart-5]. -/
private lemma startCurrent_regState (u δ s E : ℝ) (Z Δ a : Site l → ℝ) (ν : Site l → ℂ)
    (hu : 0 < u) (hδ : 0 < δ) (ha : ∀ x, 0 ≤ a x)
    (hν : IsPositiveRoot
      (respHam Z + diagonal fun x => (Δ x : ℂ) - Complex.I * a x - Complex.I * δ) E
      (remVar (1 / u) s) ν) :
    (ctRegState 1 E δ (1 / u) s (Z + Δ) a (-Complex.I)).ν = ν ∧
      (ctRegState 1 E δ (1 / u) s (Z + Δ) a (-Complex.I)).G =
        (fieldPencil
          (respHam Z + diagonal fun x => (Δ x : ℂ) - Complex.I * a x - Complex.I * δ) E
          (remVar (1 / u) s) ν)⁻¹ := by
  have hβ : 0 ≤ remVar (1 / u) s := mul_nonneg (one_div_pos.2 hu).le (Real.exp_pos _).le
  have hsym : (Sampling.torusHam l (Z + Δ)).IsSymm := by
    refine Matrix.IsSymm.ext fun i j => ?_
    have h1 := congrArg Complex.re ((Probe.realSym_hopping (l := l)).1.apply i j)
    rw [Complex.star_def, Complex.conj_re] at h1
    simp only [Sampling.torusHam, Matrix.add_apply, Matrix.map_apply]
    rw [h1]
    by_cases h : i = j
    · subst h; rfl
    · rw [diagonal_apply_ne _ h, diagonal_apply_ne _ (Ne.symm h)]
  have hpen : ∀ ν : Site l → ℂ,
      ctPencil (Sampling.torusHam l (Z + Δ)) a E δ (remVar (1 / u) s) (-Complex.I) ν =
        fieldPencil (respHam Z + diagonal fun x => (Δ x : ℂ) - Complex.I * a x - Complex.I * δ)
          E (remVar (1 / u) s) ν := by
    intro ν
    ext i j
    have h1 : (((Anderson2D.hopping l i j).re : ℝ) : ℂ) = Anderson2D.hopping l i j :=
      Complex.ext rfl (by
        rw [Complex.ofReal_im, (Probe.realSym_hopping (l := l)).2 i j])
    simp only [ctPencil, fieldPencil, respHam, Sampling.torusHam, Matrix.sub_apply,
      Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, Complex.ofReal_add, h1, smul_eq_mul]
    by_cases h : i = j
    · subst h
      simp only [diagonal_apply_eq, Matrix.one_apply_eq, Pi.add_apply, Complex.ofReal_add]
      ring
    · simp only [diagonal_apply_ne _ h, Matrix.one_apply_ne h]
      simp
  have hroot : IsCtRoot (Sampling.torusHam l (Z + Δ)) a E δ (remVar (1 / u) s) (-Complex.I) ν :=
    ⟨by rw [hpen]; exact hν.1, fun x => (hν.2.2 x).le, fun x => by
      rw [hpen]; exact hν.2.1 x⟩
  have e : ctRoot (Sampling.torusHam l (Z + Δ)) a E δ (remVar (1 / u) s) (-Complex.I) = ν :=
    (ctRoot_exists_unique _ hsym a ha E δ _ hδ hβ (-Complex.I) (by simp)).unique
      (rootAnalytic_isCtRoot _ hsym a ha E δ _ hδ hβ (-Complex.I) (by simp)) hroot
  constructor
  · funext x
    simp only [ctRegState, inv_one, Complex.ofReal_one, one_pow, div_one, one_mul, e]
  · simp only [ctRegState, inv_one, Complex.ofReal_one, one_pow, div_one, one_smul, e, hpen]

/-- The ranges of §25.1 [sub:common-path-1] for all small `ε`: `1`, `log u` and `i = T/log u` are
small against `T`, and `T` is small against `u`. -/
private lemma startCurrent_sizes (δ : ℝ) (hδ : 0 < δ) : ∃ ε : ℝ, 0 < ε ∧ ∀ (l : ℕ) (u h E : ℝ),
    NatScale ε l u h E (upT u) → 3 ≤ u ∧ 1 ≤ Real.log u ∧ 1 ≤ δ * upT u ∧
      Real.log u ≤ δ * upT u ∧ markT u ≤ δ * upT u ∧ upT u ≤ δ * u := by
  obtain ⟨ε, hε⟩ : ∃ ε, ε = min (min δ (1 / 3)) (1 / Real.exp (1 / δ)) := ⟨_, rfl⟩
  have hε0 : 0 < ε := hε ▸ by positivity
  have e1 : ε ≤ δ := hε ▸ (min_le_left _ _).trans (min_le_left _ _)
  have e2 : ε ≤ 1 / 3 := hε ▸ (min_le_left _ _).trans (min_le_right _ _)
  have e3 : ε ≤ 1 / Real.exp (1 / δ) := hε ▸ min_le_right _ _
  refine ⟨ε, hε0, fun l u h E hs => ?_⟩
  have big : ∀ {a : ℝ}, 0 < a → ε ≤ 1 / a → a ≤ u := fun {a} ha he =>
    ((le_one_div ha hε0).2 he).trans hs.large
  have hu3 : 3 ≤ u := big (by norm_num) e2
  have huδ : Real.exp (1 / δ) ≤ u := big (Real.exp_pos _) e3
  have hu0 : 0 < u := by linarith
  have hΛ : 1 ≤ Real.log u := by
    rw [Real.le_log_iff_exp_le hu0]
    linarith [Real.exp_one_lt_d9]
  have hΛδ : 1 / δ ≤ Real.log u := (Real.le_log_iff_exp_le hu0).2 huδ
  have hT0 : 0 ≤ upT u := mul_nonneg (by norm_num) (Real.rpow_nonneg hu0.le _)
  have hlog : Real.log u ≤ δ * upT u :=
    hs.log_small.trans (mul_le_mul_of_nonneg_right e1 hT0)
  refine ⟨hu3, hΛ, hΛ.trans hlog, hlog, ?_, ?_⟩
  · unfold markT
    rw [div_le_iff₀ (by linarith)]
    have h1 : 1 ≤ δ * Real.log u := by rwa [div_le_iff₀' hδ] at hΛδ
    calc upT u = upT u * 1 := (mul_one _).symm
      _ ≤ upT u * (δ * Real.log u) := mul_le_mul_of_nonneg_left h1 hT0
      _ = _ := by ring
  · exact hs.clock.trans (mul_le_mul_of_nonneg_right e1 hu0.le)

omit [NeZero l] in
/-- Arcs with ratios in `[1/2, 2]` have ratios in `[1/4, 4]`. -/
private lemma startCurrent_arc {k : ℕ} {cz : ZMod l → Fin k} {ℓ : ℝ}
    (H : ArcComparable cz (1 / 2) 2 ℓ) (hℓ : 0 ≤ ℓ) : ArcComparable cz (1 / 4) 4 ℓ := fun i => by
  obtain ⟨a, len, h1, h2, h3, h4, h5⟩ := H i
  exact ⟨a, len, h1, h2, h3, h4.imp (fun h6 => by linarith) id, by linarith⟩

/-- The active part of the current at the marked state: the field is at most twice the native one
and the kernel moves by `ηe^{−e^{−2b}r}`, §22.3 [sub:restart-5]. -/
private lemma startCurrent_active {d d0 : RespData l} {f : Site l → ℝ} {h b η β C : ℝ}
    (hh : 0 < h) (hβ0 : 0 < β) (hβh : β ≤ h ^ 2) (hη0 : 0 ≤ η) (hC : 1 ≤ C)
    (hη5 : η * Real.exp (5 * b) * (24 * C) ≤ 1) (hdβ : d.β = β)
    (hf : ∀ x y, |f x - f y| ≤ torusDist x y) (hyd0 : ∀ x, 0 ≤ d.y x)
    (hy0 : ∀ x, 0 ≤ d0.y x) (hy2 : ∀ x, d.y x ≤ 2 * d0.y x) (hy0b : ∀ x, d0.y x ≤ Real.exp b)
    (hdiff : ∀ x y, ‖d.G x y - d0.G x y‖ ≤
      η * Real.exp (-(Real.exp (-(2 * b)) * (h * torusDist x y))))
    (hS : ∀ x : Site l, ∑ y, Real.exp (-(Real.exp (-(2 * b)) * (h * torusDist x y) / 2)) ≤
      C * Real.exp (4 * b) / h ^ 2) :
    ∑ x, ∑ x', (d.β * d.y x) * ‖d.G x x'‖ ^ 2 * (d.β * d.y x') * (f x - f x') ^ 2 ≤
      8 * (∑ x, ∑ x', (β * d0.y x) * ‖d0.G x x'‖ ^ 2 * (β * d0.y x') *
        (torusDist x x' : ℝ) ^ 2) + 16 * C * (l : ℝ) ^ 2 := by
  have hterm : ∀ x x', (d.β * d.y x) * ‖d.G x x'‖ ^ 2 * (d.β * d.y x') * (f x - f x') ^ 2 ≤
      8 * ((β * d0.y x) * ‖d0.G x x'‖ ^ 2 * (β * d0.y x') * (torusDist x x' : ℝ) ^ 2) +
        16 * (β ^ 2 * Real.exp b ^ 2 * η ^ 2 * Real.exp (4 * b) / h ^ 2) *
          Real.exp (-(Real.exp (-(2 * b)) * (h * torusDist x x') / 2)) := by
    intro x x'
    obtain ⟨r, hr⟩ : ∃ r, r = h * torusDist x x' := ⟨_, rfl⟩
    have hr0' : 0 ≤ r := hr ▸ mul_nonneg hh.le (Nat.cast_nonneg _)
    have hdist : (torusDist x x' : ℝ) = r / h := by rw [hr]; field_simp
    have hf2 : (f x - f x') ^ 2 ≤ (torusDist x x' : ℝ) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hf x x') 2
    obtain ⟨g0, hg0⟩ : ∃ g0, g0 = ‖d0.G x x'‖ := ⟨_, rfl⟩
    obtain ⟨g1, hg1⟩ : ∃ g1, g1 = ‖d.G x x' - d0.G x x'‖ := ⟨_, rfl⟩
    have hg : ‖d.G x x'‖ ^ 2 ≤ 2 * g0 ^ 2 + 2 * g1 ^ 2 := by
      have h1 := norm_le_insert' (d.G x x') (d0.G x x')
      rw [← hg0, ← hg1] at h1
      have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      nlinarith [sq_nonneg (g0 - g1)]
    have hyy : (β * d.y x) * (β * d.y x') ≤ 4 * ((β * d0.y x) * (β * d0.y x')) := by
      have h1 := mul_le_mul (mul_le_mul_of_nonneg_left (hy2 x) hβ0.le)
        (mul_le_mul_of_nonneg_left (hy2 x') hβ0.le) (mul_nonneg hβ0.le (hyd0 x'))
        (mul_nonneg hβ0.le (mul_nonneg zero_le_two (hy0 x)))
      calc _ ≤ _ := h1
        _ = _ := by ring
    have hyy0 : 0 ≤ (β * d0.y x) * (β * d0.y x') :=
      mul_nonneg (mul_nonneg hβ0.le (hy0 x)) (mul_nonneg hβ0.le (hy0 x'))
    have hmain : (d.β * d.y x) * ‖d.G x x'‖ ^ 2 * (d.β * d.y x') * (f x - f x') ^ 2 ≤
        8 * ((β * d0.y x) * g0 ^ 2 * (β * d0.y x') * (torusDist x x' : ℝ) ^ 2) +
          8 * ((β * d0.y x) * (β * d0.y x') * (g1 ^ 2 * (torusDist x x' : ℝ) ^ 2)) := by
      rw [hdβ]
      have h1 : (β * d.y x) * (β * d.y x') * (‖d.G x x'‖ ^ 2 * (f x - f x') ^ 2) ≤
          4 * ((β * d0.y x) * (β * d0.y x')) *
            ((2 * g0 ^ 2 + 2 * g1 ^ 2) * (torusDist x x' : ℝ) ^ 2) :=
        mul_le_mul hyy (mul_le_mul hg hf2 (sq_nonneg _) (by positivity))
          (by positivity) (mul_nonneg (by norm_num) hyy0)
      calc _ = (β * d.y x) * (β * d.y x') * (‖d.G x x'‖ ^ 2 * (f x - f x') ^ 2) := by ring
        _ ≤ _ := h1
        _ = _ := by ring
    have herr : (β * d0.y x) * (β * d0.y x') * (g1 ^ 2 * (torusDist x x' : ℝ) ^ 2) ≤
        2 * (β ^ 2 * Real.exp b ^ 2 * η ^ 2 * Real.exp (4 * b) / h ^ 2) *
          Real.exp (-(Real.exp (-(2 * b)) * r / 2)) := by
      have h1 : (β * d0.y x) * (β * d0.y x') ≤ (β * Real.exp b) * (β * Real.exp b) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (hy0b x) hβ0.le)
          (mul_le_mul_of_nonneg_left (hy0b x') hβ0.le) (mul_nonneg hβ0.le (hy0 x'))
          (mul_nonneg hβ0.le (Real.exp_pos _).le)
      have h2 : g1 ^ 2 ≤ η ^ 2 * Real.exp (-(2 * (Real.exp (-(2 * b)) * r))) := by
        have h3 := hdiff x x'
        rw [← hg1, ← hr] at h3
        have h4 := pow_le_pow_left₀ (hg1 ▸ norm_nonneg _) h3 2
        refine h4.trans_eq ?_
        rw [mul_pow, ← Real.exp_natCast_mul]
        push_cast
        ring_nf
      have h5 := startCurrent_pow 2 (b := b) hr0'
      have e5 : ((2 : ℕ).factorial : ℝ) * Real.exp (2 * b * (2 : ℕ)) =
          2 * Real.exp (4 * b) := by
        rw [Nat.factorial_two]
        push_cast
        ring_nf
      rw [e5] at h5
      rw [hdist]
      calc (β * d0.y x) * (β * d0.y x') * (g1 ^ 2 * (r / h) ^ 2)
          ≤ (β * Real.exp b) * (β * Real.exp b) *
            (η ^ 2 * Real.exp (-(2 * (Real.exp (-(2 * b)) * r))) * (r / h) ^ 2) :=
            mul_le_mul h1 (mul_le_mul_of_nonneg_right h2 (sq_nonneg _)) (by positivity)
              (by positivity)
        _ = β ^ 2 * Real.exp b ^ 2 * η ^ 2 / h ^ 2 *
            (r ^ 2 * Real.exp (-(2 * (Real.exp (-(2 * b)) * r)))) := by ring
        _ ≤ β ^ 2 * Real.exp b ^ 2 * η ^ 2 / h ^ 2 *
            (2 * Real.exp (4 * b) * Real.exp (-(Real.exp (-(2 * b)) * r / 2))) :=
            mul_le_mul_of_nonneg_left h5 (by positivity)
        _ = _ := by ring
    rw [← hg0, ← hr]
    linarith
  refine (Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun x' _ => hterm x x').trans ?_
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  refine add_le_add le_rfl ?_
  have h1 : ∑ x : Site l, ∑ x', Real.exp
      (-(Real.exp (-(2 * b)) * (h * torusDist x x') / 2)) ≤
      (l : ℝ) ^ 2 * (C * Real.exp (4 * b) / h ^ 2) := by
    refine (Finset.sum_le_sum fun x _ => hS x).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_prod, ZMod.card]
    push_cast
    ring
  refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans ?_
  have h2 : β ^ 2 ≤ h ^ 4 := by
    have := pow_le_pow_left₀ hβ0.le hβh 2
    rwa [← pow_mul] at this
  have h3 : η ^ 2 * (Real.exp b ^ 2 * Real.exp (4 * b) * Real.exp (4 * b)) ≤ 1 := by
    have e1 : η ^ 2 * (Real.exp b ^ 2 * Real.exp (4 * b) * Real.exp (4 * b)) =
        (η * Real.exp (5 * b)) ^ 2 := by
      have : Real.exp (5 * b) = Real.exp b * Real.exp (4 * b) := by
        rw [← Real.exp_add]; ring_nf
      rw [this]; ring
    rw [e1]
    refine pow_le_one₀ (mul_nonneg hη0 (Real.exp_pos _).le) ?_
    have h4 : 0 ≤ η * Real.exp (5 * b) := mul_nonneg hη0 (Real.exp_pos _).le
    have h5 := le_mul_of_one_le_right h4 (show 1 ≤ 24 * C by linarith)
    linarith
  have hC0 : 0 ≤ C := by linarith
  have e2 : 16 * (β ^ 2 * Real.exp b ^ 2 * η ^ 2 * Real.exp (4 * b) / h ^ 2) *
      ((l : ℝ) ^ 2 * (C * Real.exp (4 * b) / h ^ 2)) =
      16 * C * (l : ℝ) ^ 2 * (β ^ 2 / h ^ 4 *
        (η ^ 2 * (Real.exp b ^ 2 * Real.exp (4 * b) * Real.exp (4 * b)))) := by
    field_simp
  rw [e2]
  refine mul_le_of_le_one_right (by positivity)
    ((mul_le_of_le_one_left (by positivity) ?_).trans h3)
  rwa [div_le_one (pow_pos hh 4)]

omit [NeZero l] in
/-- The three parts of `½E₂`: the active pairs, the mixed pairs and the permanent pairs sum to at
most `C_iul²`, §52.5 [sub:integer-current-5]. -/
private lemma startCurrent_total {h b β P u C X Ci m : ℝ} (hh : 0 < h)
    (hβh : β ≤ h ^ 2) (hb : 0 ≤ b) (hbP : 11 * b ≤ P) (hu : 1 ≤ u) (hC : 0 ≤ C)
    (hCi : 4 * X + 200 * C ≤ Ci)
    (hm : m ≤ 8 * (u * (X * (l : ℝ) ^ 2)) + 16 * C * (l : ℝ) ^ 2) :
    (m + 2 * (8 * (h * l) ^ 2 * Real.exp (-P) *
          (β * (2 * Real.exp b) * (2 * Real.exp b) ^ 2 * (2 * Real.exp (4 * b)) *
            (C * Real.exp (4 * b) / h ^ 2) / h ^ 2)) +
        8 * (h * l) ^ 2 * Real.exp (-P) *
          ((2 * Real.exp b) ^ 2 * (2 * Real.exp (4 * b)) *
            (C * Real.exp (4 * b) * (2 * Real.exp (-P))) / h ^ 2)) / 2 ≤
      Ci * (u * (l : ℝ) ^ 2) := by
  have hex : ∀ n : ℝ, n * b ≤ P → Real.exp (n * b - P) ≤ 1 := fun n hn =>
    Real.exp_le_one_iff.2 (by linarith)
  have hAB : 8 * (h * l) ^ 2 * Real.exp (-P) *
      (β * (2 * Real.exp b) * (2 * Real.exp b) ^ 2 * (2 * Real.exp (4 * b)) *
        (C * Real.exp (4 * b) / h ^ 2) / h ^ 2) ≤ 128 * C * (l : ℝ) ^ 2 := by
    have e1 : 8 * (h * l) ^ 2 * Real.exp (-P) *
        (β * (2 * Real.exp b) * (2 * Real.exp b) ^ 2 * (2 * Real.exp (4 * b)) *
          (C * Real.exp (4 * b) / h ^ 2) / h ^ 2) = 128 * C * (l : ℝ) ^ 2 *
        (β / h ^ 2 * (Real.exp b ^ 3 * Real.exp (4 * b) * Real.exp (4 * b) *
          Real.exp (-P))) := by
      field_simp
      ring
    have e2 : Real.exp b ^ 3 * Real.exp (4 * b) * Real.exp (4 * b) * Real.exp (-P) =
        Real.exp (11 * b - P) := by
      rw [← Real.exp_natCast_mul, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      push_cast
      ring_nf
    rw [e1, e2]
    refine mul_le_of_le_one_right (by positivity)
      ((mul_le_of_le_one_left (Real.exp_pos _).le ?_).trans (hex 11 hbP))
    rwa [div_le_one (pow_pos hh 2)]
  have hBB : 8 * (h * l) ^ 2 * Real.exp (-P) *
      ((2 * Real.exp b) ^ 2 * (2 * Real.exp (4 * b)) *
        (C * Real.exp (4 * b) * (2 * Real.exp (-P))) / h ^ 2) ≤ 128 * C * (l : ℝ) ^ 2 := by
    have e1 : 8 * (h * l) ^ 2 * Real.exp (-P) *
        ((2 * Real.exp b) ^ 2 * (2 * Real.exp (4 * b)) *
          (C * Real.exp (4 * b) * (2 * Real.exp (-P))) / h ^ 2) =
        128 * C * (l : ℝ) ^ 2 * (Real.exp b ^ 2 * Real.exp (4 * b) * Real.exp (4 * b) *
          Real.exp (-P) * Real.exp (-P)) := by
      field_simp
      ring
    have e2 : Real.exp b ^ 2 * Real.exp (4 * b) * Real.exp (4 * b) * Real.exp (-P) *
        Real.exp (-P) = Real.exp (10 * b - P) * Real.exp (-P) := by
      rw [← Real.exp_natCast_mul, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add,
        ← Real.exp_add]
      exact (congrArg Real.exp (by push_cast; ring)).trans (Real.exp_add _ _)
    rw [e1, e2]
    refine mul_le_of_le_one_right (by positivity)
      ((mul_le_of_le_one_left (Real.exp_pos _).le (hex 10 (by linarith))).trans ?_)
    exact Real.exp_le_one_iff.2 (by linarith)
  have h2 : 200 * C * (l : ℝ) ^ 2 ≤ 200 * C * (u * (l : ℝ) ^ 2) :=
    mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (sq_nonneg _) hu) (by positivity)
  have h3 := mul_le_mul_of_nonneg_right hCi
    (show 0 ≤ u * (l : ℝ) ^ 2 from mul_nonneg (by linarith) (sq_nonneg _))
  have e1 : (4 * X + 200 * C) * (u * (l : ℝ) ^ 2) =
      4 * (u * (X * (l : ℝ) ^ 2)) + 200 * C * (u * (l : ℝ) ^ 2) := by ring
  have h4 : 0 ≤ C * (l : ℝ) ^ 2 := mul_nonneg hC (sq_nonneg _)
  linarith

end Start

/-- The start bounds of §52.5 at the time `i`, with the marks and the damping `δ` at the absorbing
point `z = −i`: `J^{(k)}(i) ≤ C_i` for the mixed channels and `½E₂(i) ≤ C_i uL²`, for one order `k`
with `k + 2` at most the order of (B) [eq:regular] at `i`. The state is `𝔪 = u`, `Y = 1`,
`γ = 1/u` at the clock `i − 2 log h`. -/
theorem start_current (O : LegOut) (hO : O.Holds) (ρ₀ : ℝ) (low : Finset ℕ)
    (hl : 0 ∈ low ∧ 60 ∈ low) (k ki : ℕ) (Ch : ℝ) (hk : 12 ≤ k ∧ k + 2 ≤ ki) :
    ∃ Ci ε : ℝ, 0 < Ci ∧ 0 < ε ∧ ∀ (l : ℕ) [NeZero l] (u M dd h e δ κp : ℝ) (m₀ : ℂ)
      (Z Δ a : Site l → ℝ) (cg : CellGrid l) (f : Site l → ℝ),
      let s := markT u - 2 * Real.log h
      let P := upT u / 32
      let d := ctRegState 1 (4 - dd) δ (1 / u) s (Z + Δ) a (-Complex.I)
      NatScale ε l u h (4 - dd) (upT u) → EdgeGrid u (upT u) M dd h →
      (Z, s) ∈ rootDomain' (Anderson2D.hopping l) (4 - dd) (1 / u) →
      LocalGood h (u ^ (3 : ℝ)) 0 (u ^ (3 : ℝ)) Z →
      StateGood ⟨O, 3 / 4, ρ₀, low, ki, Ch⟩ m₀ e (ε * markT u)
        (stateData' (Anderson2D.hopping l) (4 - dd) (1 / u) (Z, s)) →
      cg.Comparable 4 κp (1 / h) →
      (∀ I, Real.sqrt (∑ x with cg.cell x = I, Δ x ^ 2) ≤ h * Real.exp (-(3 / 2 * P))) →
      (∀ x, 0 ≤ a x ∧ a x ≤ Real.exp (-P)) →
      (∀ x y, a x ≠ 0 → a y ≠ 0 → h * torusDist x y ≤ 1 → x = y) →
      0 < δ → δ ≤ h ^ 2 * Real.exp (-P) → (∀ x y, |f x - f y| ≤ torusDist x y) →
        OpNormLe (analyticQ d.G d.β) (7 / 8) ∧
        ctEnergy (ctTwo 1 δ a d) f ≤ Ci * (u * (l : ℝ) ^ 2) ∧ ctJ k d (ctTwo 1 δ a d) ≤ Ci := by
  obtain ⟨Cd, hCd, HD⟩ := restart_decay_native
  obtain ⟨C₀, hC₀, HR⟩ := restart_markedRoot
  obtain ⟨Cu, hCu, HK⟩ := startCurrent_kernel
  obtain ⟨Cm, hCm, HM⟩ := marks_mass
  obtain ⟨εc, hεc, HC⟩ := natCuts_exist
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = 2 * k + 4 * C₀ + 40 := ⟨_, rfl⟩
  obtain ⟨P₁, hP₁⟩ : ∃ P₁ : ℝ, P₁ = 16 + 48 * Cu + 2 * Cm := ⟨_, rfl⟩
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hN0 : 0 < N := by rw [hN]; positivity
  have hP₁0 : 0 < P₁ := by rw [hP₁]; positivity
  obtain ⟨δ₀, hδ₀⟩ : ∃ δ₀ : ℝ, δ₀ = min (min (1 / (224 * Cd * N)) (1 / (32 * P₁))) 1 := ⟨_, rfl⟩
  have hCd0 : 0 < Cd := by linarith
  have hδ0 : 0 < δ₀ := by
    rw [hδ₀]
    exact lt_min (lt_min (div_pos one_pos (by positivity)) (div_pos one_pos (by positivity)))
      one_pos
  have hδN : δ₀ ≤ 1 / (224 * Cd * N) := hδ₀ ▸ (min_le_left _ _).trans (min_le_left _ _)
  have hδP : δ₀ ≤ 1 / (32 * P₁) := hδ₀ ▸ (min_le_left _ _).trans (min_le_right _ _)
  have hδ1 : δ₀ ≤ 1 := hδ₀ ▸ min_le_right _ _
  obtain ⟨εs, hεs, HS⟩ := startCurrent_sizes δ₀ hδ0
  obtain ⟨Ci, hCi⟩ : ∃ Ci : ℝ, Ci = 64 * Cu * k.factorial +
      400 * O.mhi * Real.sqrt (3200 * O.mhi * (O.K 0 + O.K 60)) + 200 * Cu := ⟨_, rfl⟩
  have hmhi : 0 ≤ O.mhi := hO.cells.1.le.trans hO.cells.2
  have hCu0 : 0 < Cu := by linarith
  have hfac : (0 : ℝ) < k.factorial := by exact_mod_cast k.factorial_pos
  have hCim : 0 ≤ 400 * O.mhi * Real.sqrt (3200 * O.mhi * (O.K 0 + O.K 60)) :=
    mul_nonneg (mul_nonneg (by norm_num) hmhi) (Real.sqrt_nonneg _)
  have hCiJ : 64 * Cu * k.factorial ≤ Ci := by rw [hCi]; linarith
  have hCiE : 4 * (100 * O.mhi * Real.sqrt (3200 * O.mhi * (O.K 0 + O.K 60))) + 200 * Cu ≤
      Ci := by
    have : 0 ≤ 64 * Cu * k.factorial := by positivity
    rw [hCi]; linarith
  refine ⟨Ci, min (min εs εc) 1, ?_, lt_min (lt_min hεs hεc) one_pos, ?_⟩
  · exact lt_of_lt_of_le (by positivity) hCiJ
  intro l _ u M dd h e δ κp m₀ Z Δ a cg f s P d hs _ hdom hloc hgood hcg hΔ ha hap hδ hδh hf
  obtain ⟨ε, hε⟩ : ∃ ε, ε = min (min εs εc) 1 := ⟨_, rfl⟩
  rw [← hε] at hs hgood
  have hε0 : 0 < ε := hε ▸ lt_min (lt_min hεs hεc) one_pos
  have hε1 : ε ≤ 1 := hε ▸ min_le_right _ _
  have hu1 : 1 ≤ u := hs.base.size
  have hu0 : 0 < u := by linarith
  have hT0 : 0 ≤ upT u := mul_nonneg (by norm_num) (Real.rpow_nonneg hu0.le _)
  obtain ⟨hu3, hΛ1, h1T, hΛT, hiT, hTu⟩ := HS l u h (4 - dd)
    (hs.mono hε0 (hε ▸ (min_le_left _ _).trans (min_le_left _ _)) hT0)
  have hsc : NatScale εc l u h (4 - dd) (upT u) :=
    hs.mono hε0 (hε ▸ (min_le_left _ _).trans (min_le_right _ _)) hT0
  have hΛ0 : 0 < Real.log u := by linarith
  obtain ⟨hh, hh1⟩ := hs.base.mesh
  have hhl : 2 ≤ h * l := hs.base.side
  have hP : upT u = 32 * P := by simp only [P]; ring
  have hP0 : 0 ≤ P := by simp only [P]; positivity
  have hi0 : 0 ≤ markT u := div_nonneg hT0 hΛ0.le
  -- the lower bound of `P`
  have hPP : P₁ ≤ P := by
    have h1 : 1 ≤ 1 / (32 * P₁) * upT u :=
      h1T.trans (mul_le_mul_of_nonneg_right hδP hT0)
    have e1 : 1 / (32 * P₁) * upT u = P / P₁ := by rw [hP]; field_simp
    rw [e1, one_le_div hP₁0] at h1
    exact h1
  have hP16 : 16 ≤ P := by rw [hP₁] at hPP; linarith
  have hPu : 48 * Cu ≤ P := by rw [hP₁] at hPP; linarith
  have hPm : 2 * Cm ≤ P := by rw [hP₁] at hPP; linarith
  -- the parameter of the decay and its size
  obtain ⟨b₀, hb₀⟩ : ∃ b₀, b₀ = ε * markT u := ⟨_, rfl⟩
  have hb₀0 : 0 ≤ b₀ := hb₀ ▸ mul_nonneg hε0.le hi0
  have hb₀i : b₀ ≤ markT u := hb₀ ▸ mul_le_of_le_one_left hi0 hε1
  have hlogK : Real.log (u ^ (3 : ℝ)) = 3 * Real.log u := Real.log_rpow hu0 _
  obtain ⟨b, hb⟩ : ∃ b, b = Cd * (1 + markT u + b₀ + Real.log u + Real.log (u ^ (3 : ℝ))) :=
    ⟨_, rfl⟩
  have hsum0 : 0 ≤ 1 + markT u + b₀ + 4 * Real.log u := by positivity
  have hbe : b = Cd * (1 + markT u + b₀ + 4 * Real.log u) := by rw [hb, hlogK]; ring
  have hbsum : 1 + markT u + b₀ + 4 * Real.log u ≤ b := by
    rw [hbe]; exact le_mul_of_one_le_left hsum0 hCd
  have hb1 : 1 ≤ b := by linarith
  have hb0 : 0 ≤ b := by linarith
  have hNb : N * b ≤ P := by
    have h1 : 1 + markT u + b₀ + 4 * Real.log u ≤ 7 * (δ₀ * upT u) := by linarith
    have h2 : b ≤ Cd * (7 * (δ₀ * upT u)) := by
      rw [hbe]; exact mul_le_mul_of_nonneg_left h1 hCd0.le
    have h3 : δ₀ * (224 * Cd * N) ≤ 1 := by
      rwa [le_div_iff₀ (by positivity)] at hδN
    have h4 := mul_le_mul_of_nonneg_left h2 hN0.le
    have e1 : N * (Cd * (7 * (δ₀ * upT u))) = δ₀ * (224 * Cd * N) * P := by rw [hP]; ring
    rw [e1] at h4
    exact h4.trans (mul_le_of_le_one_left hP0 h3)
  have hNb' : 2 * (k : ℝ) * b + 4 * C₀ * b + 40 * b ≤ P := by
    have : N * b = 2 * (k : ℝ) * b + 4 * C₀ * b + 40 * b := by rw [hN]; ring
    linarith
  have hkb : 0 ≤ (k : ℝ) * b := mul_nonneg hk0 hb0
  have hCb : b ≤ C₀ * b := le_mul_of_one_le_left hb0 hC₀
  have hC0m : C₀ * b ≤ 13 * P / 16 := by linarith
  -- the native state
  have hγ : 0 < 1 / u := one_div_pos.2 hu0
  obtain ⟨d0, hd0⟩ : ∃ d0 : RespData l,
      d0 = stateData' (Anderson2D.hopping l) (4 - dd) (1 / u) (Z, s) := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β, β = remVar (1 / u) s := ⟨_, rfl⟩
  have hd0m : d0.m = u := by rw [hd0]; simp only [stateData', one_div_one_div]
  have hd0β : d0.β = β := by rw [hd0, hβ]; simp only [stateData']
  have hβs : β = 1 / u * Real.exp (-s) := by rw [hβ]; rfl
  have hβe : β = h ^ 2 * Real.exp (-markT u) / u := by
    have e1 : Real.exp (-s) = Real.exp (-markT u) * h ^ 2 := by
      have e2 : -s = -markT u + ((2 : ℕ) : ℝ) * Real.log h := by
        simp only [s]; push_cast; ring
      rw [e2, Real.exp_add, Real.exp_natCast_mul, Real.exp_log hh]
    rw [hβs, e1]; ring
  have hβ0 : 0 < β := by rw [hβs]; positivity
  have hβh : β ≤ h ^ 2 := by
    rw [hβe, div_le_iff₀ hu0]
    have h1 : Real.exp (-markT u) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    exact mul_le_mul_of_nonneg_left (h1.trans hu1) (sq_nonneg _)
  have hroot := startCurrent_state Probe.realSym_hopping hγ hdom
  rw [← hd0, ← hβ] at hroot
  have eH : respHam' (Anderson2D.hopping l) Z = respHam Z := rfl
  obtain ⟨hr0, hG0⟩ := hroot
  rw [eH] at hr0 hG0
  rw [← hd0] at hgood
  have hcap : ∀ x z, ‖d0.G x z‖ + 1 / d0.y x ≤ Real.exp b₀ := by
    intro x z
    have h1 := hgood.cap x z
    have h2 : 0 ≤ ‖d0.G x z‖ + 1 / d0.y x := by
      have : 0 < d0.y x := hr0.2.2 x
      positivity
    rw [Real.log_le_iff_le_exp (by linarith), ← hb₀] at h1
    linarith
  have hy0 : ∀ x, 0 < d0.y x := fun x => hr0.2.2 x
  have hν0 : ∀ x, d0.ν x = d0.G x x := fun x => by rw [hG0]; exact hr0.2.1 x
  have hνn : ∀ x, ‖d0.ν x‖ ≤ Real.exp b₀ := fun x => by
    have := hcap x x
    have h2 : 0 ≤ 1 / d0.y x := (one_div_pos.2 (hy0 x)).le
    rw [hν0 x]; linarith
  have hyl : ∀ x, Real.exp (-b₀) ≤ d0.y x := fun x => by
    have h1 := hcap x x
    have h2 : 1 / d0.y x ≤ Real.exp b₀ := le_trans (le_add_of_nonneg_left (norm_nonneg _)) h1
    rw [Real.exp_neg]
    refine inv_le_of_inv_le₀ (hy0 x) ?_
    rwa [one_div] at h2
  -- the decay of the native kernel
  have hK1 : 1 ≤ u ^ (3 : ℝ) := Real.one_le_rpow hu1 (by norm_num)
  have hdec := (HD l u h (4 - dd) (u ^ (3 : ℝ)) β (markT u) b₀ Z d0.ν hs.base hK1 hi0 hb₀0
    hβe.symm.le hβh hloc.full (fun x => (Complex.abs_re_le_norm _).trans (hνn x))
    (fun x => hyl x)).2
  rw [← hb, ← hG0] at hdec
  have hG0b : ∀ x y, ‖d0.G x y‖ ≤ Real.exp b := fun x y => by
    refine (hdec x y).trans (mul_le_of_le_one_right (Real.exp_pos _).le
      (Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))))
  have hb₀b : b₀ ≤ b := by linarith
  have hb₀e : Real.exp b₀ ≤ Real.exp b := Real.exp_le_exp.2 hb₀b
  have heb : Real.exp (-b) ≤ Real.exp (-b₀) := Real.exp_le_exp.2 (by linarith)
  -- the diagonal and its mass
  obtain ⟨U, hUd⟩ : ∃ U : Site l → ℂ,
      U = fun x => (Δ x : ℂ) - Complex.I * a x - Complex.I * δ := ⟨_, rfl⟩
  have hw : ∀ x, 0 ≤ a x + δ := fun x => add_nonneg (ha x).1 hδ.le
  have hwbox : ∀ (x : Site l) (m : ℕ), 1 ≤ m → m ≤ l → h * m ≤ 1 →
      ∑ y ∈ Packet.latBox x m m, (a y + δ) ≤ 2 * Real.exp (-P) := by
    intro x m _ _ hhm
    rw [Finset.sum_add_distrib, two_mul]
    refine add_le_add ?_ ?_
    · by_cases hex : ∃ y ∈ Packet.latBox x m m, a y ≠ 0
      · obtain ⟨y, hy, hy0'⟩ := hex
        rw [Finset.sum_eq_single_of_mem y hy fun y' hy' hne => ?_]
        · exact (ha y).2
        · by_contra hc
          refine hne (hap y' y hc hy0' (le_trans ?_ hhm))
          exact mul_le_mul_of_nonneg_left (by exact_mod_cast startCurrent_box hy' hy) hh.le
      · push Not at hex
        rw [Finset.sum_eq_zero hex]
        exact (Real.exp_pos _).le
    · rw [Finset.sum_const, nsmul_eq_mul]
      have h1 : ((Packet.latBox x m m).card : ℝ) ≤ (m : ℝ) ^ 2 := by
        rw [sq]; exact_mod_cast startCurrent_box_card x m
      refine (mul_le_mul h1 hδh hδ.le (sq_nonneg _)).trans ?_
      have h2 : ((m : ℝ) * h) ^ 2 ≤ 1 := by
        rw [mul_comm]; exact pow_le_one₀ (by positivity) hhm
      have e1 : (m : ℝ) ^ 2 * (h ^ 2 * Real.exp (-P)) = ((m : ℝ) * h) ^ 2 * Real.exp (-P) := by
        ring
      rw [e1]
      exact mul_le_of_le_one_left (Real.exp_pos _).le h2
  have hU : UnitMass h U (Real.exp (-(13 * P / 16))) := by
    intro x m hm hml hhm
    have h1 : ∑ y ∈ Packet.latBox x m m, ‖((Δ y : ℝ) : ℂ)‖ ≤ Cm * Real.exp (-(3 / 2 * P)) := by
      have := HM l h κp (Real.exp (-(3 / 2 * P))) 0 cg (fun x => ((Δ x : ℝ) : ℂ)) (fun _ => 0) 0
        hh hh1 (Real.exp_pos _).le le_rfl hcg (fun I => by
          simpa only [Complex.norm_real, Real.norm_eq_abs, sq_abs] using hΔ I)
        (fun x => by rw [norm_zero]) (fun x y hx => absurd rfl hx) x m hm hml hhm
      simpa only [mul_zero, add_zero] using this
    have h2 : ∀ y, ‖U y‖ ≤ ‖((Δ y : ℝ) : ℂ)‖ + (a y + δ) := by
      intro y
      have e1 : U y = ((Δ y : ℝ) : ℂ) - Complex.I * ((a y + δ : ℝ) : ℂ) := by
        rw [hUd]; push_cast; ring
      rw [e1]
      refine (norm_sub_le _ _).trans_eq ?_
      rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real (a y + δ),
        Real.norm_of_nonneg (hw y)]
    refine (Finset.sum_le_sum fun y _ => h2 y).trans ?_
    rw [Finset.sum_add_distrib]
    refine (add_le_add h1 (hwbox x m hm hml hhm)).trans ?_
    have h3 : Cm * Real.exp (-(3 / 2 * P)) ≤ Real.exp (-P) := by
      have h4 : Cm ≤ Real.exp (P / 2) := by
        have := Real.add_one_le_exp (P / 2)
        linarith
      have e1 : Real.exp (-P) = Real.exp (P / 2) * Real.exp (-(3 / 2 * P)) := by
        rw [← Real.exp_add]; ring_nf
      rw [e1]
      exact mul_le_mul_of_nonneg_right h4 (Real.exp_pos _).le
    have h5 : 3 ≤ Real.exp (3 * P / 16) := by
      have := Real.add_one_le_exp (3 * P / 16)
      linarith
    have e2 : Real.exp (-(13 * P / 16)) = Real.exp (3 * P / 16) * Real.exp (-P) := by
      rw [← Real.exp_add]; ring_nf
    rw [e2]
    have := mul_le_mul_of_nonneg_right h5 (Real.exp_pos (-P)).le
    linarith
  -- the marked root
  have hlog : Real.log l ≤ Real.exp b := by
    have hl0 : (0 : ℝ) < l := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne l)
    have h1 : Real.log (h * l) ≤ 6 * upT u := by
      have := Real.log_le_log (by positivity) hs.side.2
      rwa [Real.log_exp] at this
    rw [Real.log_mul hh.ne' hl0.ne'] at h1
    have h2 := hs.base.log_le
    rw [one_div, Real.log_inv] at h2
    have h3 : upT u ≤ u := hTu.trans (mul_le_of_le_one_left hu0.le hδ1)
    have h4 : u ^ 4 ≤ Real.exp b := by
      have e1 : u ^ 4 = Real.exp (((4 : ℕ) : ℝ) * Real.log u) := by
        rw [Real.exp_natCast_mul, Real.exp_log hu0]
      rw [e1]
      refine Real.exp_le_exp.2 ?_
      push_cast
      linarith
    have h5 : 14 * u ≤ u ^ 4 := by
      have h6 : (3 : ℝ) ^ 3 ≤ u ^ 3 := pow_le_pow_left₀ (by norm_num) hu3 3
      have e1 : u ^ 4 = u ^ 3 * u := by ring
      rw [e1]
      exact mul_le_mul_of_nonneg_right (by linarith) hu0.le
    linarith
  have hgap0 : IsGappedRoot (respHam Z) (4 - dd) β (3 / 4) d0.ν := by
    refine ⟨hr0, by norm_num, by norm_num, ?_⟩
    have := hgood.gap
    rw [hG0, hd0β] at this
    exact this
  have h14 : Real.exp (-b) ≤ 1 - 3 / 4 := by
    have h1 : 4 ≤ Real.exp b := by
      have := Real.add_one_le_exp b
      linarith
    rw [Real.exp_neg]
    refine (inv_anti₀ (by norm_num) h1).trans (by norm_num)
  have hyb : ∀ x, Real.exp (-b) ≤ (d0.ν x).im := fun x => heb.trans (hyl x)
  have hH : RealSym (respHam Z : Matrix (Site l) (Site l) ℂ) :=
    startCurrent_realSym Probe.realSym_hopping Z
  have hker : ExpKernel h b (fieldPencil (respHam Z) (4 - dd) β d0.ν)⁻¹ := by
    rw [← hG0]; exact hdec
  obtain ⟨ν', hν', hdν, hdG, -⟩ := HR l h (4 - dd) β b (13 * P / 16) (3 / 4) (respHam Z) d0.ν U
    hh hh1 hhl hβ0 hβh hb1 hlog hH hgap0 h14 hyb hker hU hC0m
  -- the marked state
  rw [hUd] at hν' hdG
  have hreg := startCurrent_regState u δ s (4 - dd) Z Δ a ν' hu0 hδ (fun x => (ha x).1)
    (by rw [← hβ]; exact hν')
  have hdm : d.m = u := by simp only [d, ctRegState, one_div_one_div]
  have hdβ : d.β = β := by rw [hβ]; simp only [d, ctRegState]
  have hdy : ∀ x, d.y x = (ν' x).im := fun x => by
    have : d.ν = ν' := hreg.1
    simp only [RespData.y, this]
  have hdG' : ∀ x y, d.G x y = (fieldPencil (respHam Z + diagonal fun x =>
      (Δ x : ℂ) - Complex.I * a x - Complex.I * δ) (4 - dd) β ν')⁻¹ x y := fun x y => by
    have := hreg.2
    rw [← hβ] at this
    exact congrFun (congrFun this x) y
  obtain ⟨η, hη⟩ : ∃ η, η = Real.exp (-(13 * P / 16) + C₀ * b) := ⟨_, rfl⟩
  have hη0 : 0 ≤ η := hη ▸ (Real.exp_pos _).le
  have hdiff : ∀ x y, ‖d.G x y - d0.G x y‖ ≤
      η * Real.exp (-(Real.exp (-(2 * b)) * (h * torusDist x y))) := fun x y => by
    rw [hdG', hG0, hη]
    exact hdG x y
  have hηb₀ : η ≤ Real.exp (-b₀) := by
    rw [hη]
    refine Real.exp_le_exp.2 ?_
    linarith
  have hη1 : η ≤ 1 := hηb₀.trans (Real.exp_le_one_iff.2 (by linarith))
  have hη5 : η * Real.exp (5 * b) * (24 * Cu) ≤ 1 := by
    have h1 : η * Real.exp (5 * b) ≤ Real.exp (-(9 * P / 16)) := by
      rw [hη, ← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      linarith
    have h2 : 24 * Cu ≤ Real.exp (9 * P / 16) := by
      have := Real.add_one_le_exp (9 * P / 16)
      linarith
    refine (mul_le_mul h1 h2 (by positivity) (Real.exp_pos _).le).trans_eq ?_
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hG'b : ∀ x y, ‖d.G x y‖ ≤
      2 * Real.exp b * Real.exp (-(Real.exp (-(2 * b)) * (h * torusDist x y))) := by
    intro x y
    have h1 : ‖d0.G x y‖ ≤
        Real.exp b * Real.exp (-(Real.exp (-(2 * b)) * (h * torusDist x y))) := by
      refine (hdec x y).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg ?_))
        (Real.exp_pos _).le)
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (by linarith)) (by positivity)
    have h2 : η ≤ Real.exp b := hη1.trans (Real.one_le_exp hb0)
    have h3 := hdiff x y
    have h4 := norm_le_insert' (d.G x y) (d0.G x y)
    have h5 := mul_le_mul_of_nonneg_right h2
      (Real.exp_pos (-(Real.exp (-(2 * b)) * (h * torusDist x y)))).le
    linarith
  have hyd : ∀ x, |d.y x - d0.y x| ≤ η := fun x => by
    have h1 := hdν x
    rw [← hη] at h1
    have h2 := Complex.abs_im_le_norm (ν' x - d0.ν x)
    rw [Complex.sub_im] at h2
    rw [hdy]
    exact h2.trans h1
  have hyd0 : ∀ x, 0 < d.y x := fun x => by rw [hdy]; exact hν'.2.2 x
  have hy2 : ∀ x, d.y x ≤ 2 * d0.y x := fun x => by
    have h1 := (abs_le.1 (hyd x)).2
    have h2 := hηb₀.trans (hyl x)
    linarith
  have hy0b : ∀ x, d0.y x ≤ Real.exp b := fun x =>
    (le_abs_self _).trans ((Complex.abs_im_le_norm _).trans ((hνn x).trans hb₀e))
  have hyY : ∀ x, 0 ≤ d.y x ∧ d.y x ≤ 2 * Real.exp b := fun x =>
    ⟨(hyd0 x).le, (hy2 x).trans (mul_le_mul_of_nonneg_left (hy0b x) zero_le_two)⟩
  -- the kernel sums
  have hS : ∀ x : Site l,
      ∑ y, Real.exp (-(Real.exp (-(2 * b)) * (h * torusDist x y) / 2)) ≤
        Cu * Real.exp (4 * b) / h ^ 2 := by
    intro x
    have hV : UnitMass h (fun _ : Site l => ((h ^ 2 : ℝ) : ℂ)) 1 := by
      intro y m _ _ hhm
      rw [Finset.sum_const, nsmul_eq_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg h)]
      have h1 : ((Packet.latBox y m m).card : ℝ) ≤ (m : ℝ) ^ 2 := by
        rw [sq]; exact_mod_cast startCurrent_box_card y m
      refine (mul_le_mul_of_nonneg_right h1 (sq_nonneg h)).trans ?_
      rw [← mul_pow, mul_comm]
      exact pow_le_one₀ (by positivity) hhm
    have h1 := HK l h b 1 _ hh hh1 hhl hb0 hV x
    rw [le_div_iff₀ (pow_pos hh 2), Finset.sum_mul]
    rw [mul_one] at h1
    refine le_of_eq_of_le (Finset.sum_congr rfl fun y _ => ?_) h1
    rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg h), mul_comm]
  have hT : ∀ x : Site l,
      ∑ y, (a y + δ) * Real.exp (-(Real.exp (-(2 * b)) * (h * torusDist x y) / 2)) ≤
        Cu * Real.exp (4 * b) * (2 * Real.exp (-P)) := by
    intro x
    have hV : UnitMass h (fun y => ((a y + δ : ℝ) : ℂ)) (2 * Real.exp (-P)) := by
      intro y m hm hml hhm
      refine le_of_eq_of_le (Finset.sum_congr rfl fun z _ => ?_) (hwbox y m hm hml hhm)
      rw [Complex.norm_real, Real.norm_of_nonneg (hw z)]
    have h1 := HK l h b _ _ hh hh1 hhl hb0 hV x
    refine le_of_eq_of_le (Finset.sum_congr rfl fun y _ => ?_) h1
    rw [Complex.norm_real, Real.norm_of_nonneg (hw y)]
  have hl0 : (0 : ℝ) < l := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne l)
  have hW : ∑ x, (a x + δ) ≤ 8 * (h * l) ^ 2 * Real.exp (-P) := by
    obtain ⟨m, hm⟩ : ∃ m : ℕ, m = ⌊1 / h⌋₊ := ⟨_, rfl⟩
    have h1h : 1 ≤ 1 / h := by rw [le_div_iff₀ hh, one_mul]; exact hh1
    have hm1 : 1 ≤ m := hm ▸ Nat.le_floor (by exact_mod_cast h1h)
    have hmh : (m : ℝ) ≤ 1 / h := hm ▸ Nat.floor_le (by positivity)
    have hmh' : h * m ≤ 1 := by rwa [le_div_iff₀ hh, mul_comm] at hmh
    have hml : m ≤ l := by
      have h2 : 1 ≤ h * l := by linarith
      have h3 : 1 / h ≤ l := by rwa [div_le_iff₀ hh, mul_comm]
      exact_mod_cast hmh.trans h3
    have h2m : 1 ≤ 2 * (h * m) := by
      have h2 : 1 / h < (m : ℝ) + 1 := hm ▸ Nat.lt_floor_add_one _
      rw [div_lt_iff₀ hh] at h2
      have h3 : h ≤ h * m := le_mul_of_one_le_right hh.le (by exact_mod_cast hm1)
      have e1 : ((m : ℝ) + 1) * h = h * m + h := by ring
      linarith
    have h4 : (m : ℝ) ^ 2 * ∑ x, (a x + δ) ≤ (l : ℝ) ^ 2 * (2 * Real.exp (-P)) := by
      rw [← startCurrent_average (fun x => a x + δ) hml]
      refine (Finset.sum_le_sum fun x _ => hwbox x m hm1 hml hmh').trans_eq ?_
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_prod, ZMod.card]
      push_cast
      ring
    have h5 : ∑ x, (a x + δ) ≤ (2 * (h * m)) ^ 2 * ∑ x, (a x + δ) :=
      le_mul_of_one_le_left (Finset.sum_nonneg fun x _ => hw x) (one_le_pow₀ h2m)
    refine h5.trans ?_
    have e1 : (2 * (h * m)) ^ 2 * ∑ x, (a x + δ) =
        4 * h ^ 2 * ((m : ℝ) ^ 2 * ∑ x, (a x + δ)) := by ring
    rw [e1]
    refine (mul_le_mul_of_nonneg_left h4 (by positivity)).trans_eq ?_
    ring
  -- the gap
  have hgap' : OpNormLe (analyticQ d.G d.β) (7 / 8) := by
    rw [hdβ]
    refine startCurrent_gap (G := d0.G) (S := Cu * Real.exp (4 * b)) hh hβ0.le hβh hη0 hη1 hb0
      hG0b hdiff hS (hd0β ▸ hgood.gap) ?_
    have e1 : 3 * η * Real.exp b * (Cu * Real.exp (4 * b)) =
        η * Real.exp (5 * b) * (24 * Cu) / 8 := by
      have : Real.exp (5 * b) = Real.exp b * Real.exp (4 * b) := by
        rw [← Real.exp_add]; ring_nf
      rw [this]; ring
    rw [e1]
    linarith
  -- the mixed moment
  have hdh : d.h ≤ h ^ 2 := by
    unfold RespData.h
    rw [hdβ, hdm, div_le_iff₀ hu0]
    exact hβh.trans (le_mul_of_one_le_right (sq_nonneg _) hu1)
  have hρh : Real.sqrt d.h ≤ h := by
    refine (Real.sqrt_le_sqrt hdh).trans_eq (Real.sqrt_sq hh.le)
  have hJ : ctJ k d (ctTwo 1 δ a d) ≤ Ci := by
    have h1 := startCurrent_J k (a := a) (δ := δ) (d := d) (h := h) (b := b)
      (B := 2 * Real.exp b) (Y := 2 * Real.exp b) (S := Cu * Real.exp (4 * b) / h ^ 2)
      (W := 8 * (h * l) ^ 2 * Real.exp (-P)) hh (hdβ.symm ▸ hβ0) hρh hyY hG'b hw hS hW
    refine h1.trans (le_trans ?_ hCiJ)
    have e1 : 8 * (h * l) ^ 2 * Real.exp (-P) *
        (2 * Real.exp b * (2 * Real.exp b) ^ 2 * (k.factorial * Real.exp (2 * b * k)) *
          (Cu * Real.exp (4 * b) / h ^ 2)) / (l : ℝ) ^ 2 =
        64 * Cu * k.factorial *
          (Real.exp (-P) * (Real.exp b ^ 3 * Real.exp (2 * b * k) * Real.exp (4 * b))) := by
      field_simp
      ring
    have e2 : Real.exp (-P) * (Real.exp b ^ 3 * Real.exp (2 * b * k) * Real.exp (4 * b)) =
        Real.exp (-P + (((3 : ℕ) : ℝ) * b + 2 * b * k + 4 * b)) := by
      rw [← Real.exp_natCast_mul, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    rw [e1, e2]
    refine mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.2 ?_)
    have h2 : 0 ≤ C₀ * b := hb0.trans hCb
    push_cast
    linarith
  -- the second moment of the current
  have hell : ellOf d0 = u * Real.exp (s / 2) :=
    startCurrent_ell hu0 hd0m (hd0β.trans hβs)
  have hellA : ellOf d0 = ellAt u (markT u - 2 * Real.log h) := hell
  have hell1 : 1 ≤ ellOf d0 := by
    have e1 : Real.exp (s / 2) = Real.exp (markT u / 2) / h := by
      have e2 : s / 2 = markT u / 2 - Real.log h := by simp only [s]; ring
      rw [e2, Real.exp_sub, Real.exp_log hh]
    have h1 : 1 ≤ Real.exp (s / 2) := by
      rw [e1, one_le_div hh]
      exact hh1.trans (Real.one_le_exp (by linarith))
    rw [hell]
    exact one_le_mul_of_one_le_of_one_le hu1 h1
  have hiT' : markT u ≤ upT u := hiT.trans (mul_le_of_le_one_left hT0 hδ1)
  have helll : ellOf d0 ≤ l := by
    have h1 : u ≤ Real.exp (upT u) := by
      rw [← Real.log_le_iff_le_exp hu0]
      exact hΛT.trans (mul_le_of_le_one_left hT0 hδ1)
    have e2 : s / 2 = markT u / 2 - Real.log h := by simp only [s]; ring
    rw [hell, e2, Real.exp_sub, Real.exp_log hh, ← mul_div_assoc, div_le_iff₀ hh,
      mul_comm (l : ℝ)]
    have h2 : Real.exp (markT u / 2) ≤ Real.exp (upT u) := Real.exp_le_exp.2 (by linarith)
    refine (mul_le_mul h1 h2 (Real.exp_pos _).le (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add]
    exact (Real.exp_le_exp.2 (by linarith)).trans hs.side.1
  obtain ⟨cut, -, Hcut⟩ := HC l u h (4 - dd) (upT u) (markT u) hsc hi0 hiT'
  obtain ⟨G, hG, -⟩ := Hcut (markT u) le_rfl hiT'
  rw [← hellA] at hG
  have hℓ0 : 0 ≤ ellOf d0 := by linarith
  have hG4 : G.Comparable (1 / 4) 4 (ellOf d0) :=
    ⟨startCurrent_arc hG.1 hℓ0, startCurrent_arc hG.2 hℓ0⟩
  have hmass0 : ∀ x, 0 ≤ d0.mass x :=
    startCurrent_mass_nonneg (hd0m.symm ▸ hu0) (hd0β.symm ▸ hβ0)
  have hJ0 : d0.J 0 ≤ O.K 0 := hgood.moments 0 hl.1
  have hJ60 : d0.J 60 ≤ O.K 60 := hgood.moments 60 hl.2
  have hJ2 : d0.J 2 ≤ O.K 0 + O.K 60 :=
    (moment_between hmass0 (show 2 ≤ 60 by norm_num)).trans (add_le_add hJ0 hJ60)
  have hJ4 : d0.J 4 ≤ O.K 0 + O.K 60 :=
    (moment_between hmass0 (show 4 ≤ 60 by norm_num)).trans (add_le_add hJ0 hJ60)
  have hnat := startCurrent_native (d := d0) (mhi := O.mhi) (K2 := 2 * (O.K 0 + O.K 60))
    (hd0m.symm ▸ hu0) (hd0β.symm ▸ hβ0) hy0 hmhi hell1 helll hG4
    (fun I => (hgood.cells G hG4 I).2) (by linarith)
  rw [hd0m, hd0β] at hnat
  have eK : 200 * O.mhi * (8 * (2 * (O.K 0 + O.K 60))) = 3200 * O.mhi * (O.K 0 + O.K 60) := by
    ring
  rw [eK] at hnat
  have hM : ∑ x, ∑ x', (d.β * d.y x) * ‖d.G x x'‖ ^ 2 * (d.β * d.y x') * (f x - f x') ^ 2 ≤
      8 * (u * (100 * O.mhi * (l : ℝ) ^ 2) * Real.sqrt (3200 * O.mhi * (O.K 0 + O.K 60))) +
        16 * Cu * (l : ℝ) ^ 2 := by
    refine (startCurrent_active (d := d) (d0 := d0) hh hβ0 hβh hη0 hCu hη5 hdβ hf
      (fun x => (hyd0 x).le) (fun x => (hy0 x).le) hy2 hy0b hdiff hS).trans ?_
    exact add_le_add (mul_le_mul_of_nonneg_left hnat (by norm_num)) le_rfl
  have hE : ctEnergy (ctTwo 1 δ a d) f ≤ Ci * (u * (l : ℝ) ^ 2) := by
    have h1 := startCurrent_energy (a := a) (δ := δ) (d := d) (h := h) (b := b) (f := f)
      (B := 2 * Real.exp b) (Y := 2 * Real.exp b) (S := Cu * Real.exp (4 * b) / h ^ 2)
      (T := Cu * Real.exp (4 * b) * (2 * Real.exp (-P)))
      (W := 8 * (h * l) ^ 2 * Real.exp (-P)) hh (hdβ.symm ▸ hβ0) hyY hG'b hw hf hS hT hW hM
    refine h1.trans ?_
    rw [hdβ]
    refine startCurrent_total (X := 100 * O.mhi * Real.sqrt (3200 * O.mhi * (O.K 0 + O.K 60)))
      hh hβh hb0 (by linarith) hu1 (by positivity) hCiE ?_
    exact le_of_eq (by ring)
  exact ⟨hgap', hE, hJ⟩

end AndersonEdge
