module

public import AndersonEdge.Annular.Packet
public import AndersonEdge.Annular.Sobolev
public import AndersonEdge.Chart.Form
public import AndersonEdge.Packet.Background
public import AndersonEdge.Packet.Profile
public import AndersonEdge.Packet.Saddle
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# The compact approximate solution on the good background

The controls of §45.3 [sub:packet-3], the value at the centre and the residual of §45.4
[sub:packet-4]. The controls vanish on a deterministic mask of small area. The energy may lie on
either side of four, as in §66.1 [ss:growing:1].
-/

@[expose] public section

open MeasureTheory Anderson2D.Grid

noncomputable section

namespace AndersonEdge.Packet

variable {N : ℕ} [NeZero N]

/-- The four steps of the square lattice. -/
def solve_stp {R : Type*} [Ring R] (i : Fin 4) : R × R := ![(1, 0), (0, 1), -(1, 0), -(0, 1)] i

omit [NeZero N] in
private lemma solve_lap (h : ℝ) (f : Site N → ℝ) (x : Site N) :
    latLap h f x = (h ^ 2)⁻¹ * ∑ i, (f x - f (x + solve_stp i)) := by
  simp only [latLap, Fin.sum_univ_four, solve_stp, Matrix.cons_val, ← sub_eq_add_neg]
  ring

private lemma solve_shift (F : Site N → ℝ) (v : Site N) : ∑ x, F (x + v) = ∑ x, F x :=
  Equiv.sum_comp (Equiv.addRight v) F

/-- A sum over the bonds of one step is a part of the sum over all bonds. -/
private lemma solve_step_sum (P : ℝ → ℝ) (hP : ∀ t, 0 ≤ P t) (hP' : ∀ t, P (-t) = P t)
    (f : Site N → ℝ) (i : Fin 4) : ∑ x, P (f (x + solve_stp i) - f x) ≤
      ∑ x, (P (f (x + (1, 0)) - f x) + P (f (x + (0, 1)) - f x)) := by
  rw [Finset.sum_add_distrib]
  have h1 : 0 ≤ ∑ x, P (f (x + (1, 0)) - f x) := Finset.sum_nonneg fun x _ => hP _
  have h2 : 0 ≤ ∑ x, P (f (x + (0, 1)) - f x) := Finset.sum_nonneg fun x _ => hP _
  have h3 : ∀ v : Site N, ∑ x, P (f (x + -v) - f x) = ∑ x, P (f (x + v) - f x) := by
    intro v
    rw [← solve_shift (fun x => P (f (x + -v) - f x)) v]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [add_neg_cancel_right, ← hP', neg_sub]
  fin_cases i <;> simp only [solve_stp, Matrix.cons_val, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  · linarith
  · linarith
  · rw [h3]; linarith
  · rw [h3]; linarith

private lemma solve_step_grad (f : Site N → ℝ) (i : Fin 4) :
    ∑ x, (f (x + solve_stp i) - f x) ^ 2 ≤ latGrad f :=
  solve_step_sum (fun t => t ^ 2) (fun t => sq_nonneg t) (fun t => by ring) f i

private lemma solve_mass_nonneg (h : ℝ) (f : Site N → ℝ) : 0 ≤ latMass h f :=
  mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

private lemma solve_grad_nonneg (f : Site N → ℝ) : 0 ≤ latGrad f :=
  Finset.sum_nonneg fun _ _ => by positivity

private lemma solve_h1_nonneg (h : ℝ) (f : Site N → ℝ) : 0 ≤ latH1 h f :=
  add_nonneg (solve_mass_nonneg h f) (solve_grad_nonneg f)

private lemma solve_mass_le (h : ℝ) (f : Site N → ℝ) : latMass h f ≤ latH1 h f :=
  le_add_of_nonneg_right (solve_grad_nonneg f)

private lemma solve_grad_le (h : ℝ) (f : Site N → ℝ) : latGrad f ≤ latH1 h f :=
  le_add_of_nonneg_left (solve_mass_nonneg h f)

private lemma solve_mass_mono (h : ℝ) {f g : Site N → ℝ} (H : ∀ x, |f x| ≤ |g x|) :
    latMass h f ≤ latMass h g :=
  mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => sq_le_sq.2 (H x)) (sq_nonneg _)

private lemma solve_mass_smul (h r : ℝ) (f : Site N → ℝ) :
    latMass h (fun x => r * f x) = r ^ 2 * latMass h f := by
  simp only [latMass, mul_pow, ← Finset.mul_sum]
  ring

private lemma solve_mass_shift (h : ℝ) (f : Site N → ℝ) (v : Site N) :
    latMass h (fun x => f (x + v)) = latMass h f := by
  simp only [latMass, solve_shift (fun x => f x ^ 2) v]

/-- The Cauchy-Schwarz inequality for the pairing of absolute values. -/
private lemma solve_cs {h A B : ℝ} {f g : Site N → ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hf : latMass h f ≤ A ^ 2) (hg : latMass h g ≤ B ^ 2) :
    h ^ 2 * ∑ x, |f x| * |g x| ≤ A * B := by
  refine abs_le_of_sq_le_sq' ?_ (mul_nonneg hA hB) |>.2
  have h1 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun x => |f x|) (fun x => |g x|)
  simp only [sq_abs] at h1
  have h2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg (h ^ 2))
  have h3 := mul_le_mul hf hg (solve_mass_nonneg h g) (sq_nonneg A)
  simp only [latMass] at h3
  calc _ = (h ^ 2) ^ 2 * (∑ x, |f x| * |g x|) ^ 2 := by ring
    _ ≤ _ := h2
    _ = _ := by ring
    _ ≤ _ := h3
    _ = _ := by ring

/-- The Hölder inequality for the mass of a product. -/
private lemma solve_four_mul {h A B : ℝ} {f g : Site N → ℝ} (hf : h ^ 2 * ∑ x, f x ^ 4 ≤ A ^ 4)
    (hg : h ^ 2 * ∑ x, g x ^ 4 ≤ B ^ 4) : latMass h (fun x => f x * g x) ≤ (A * B) ^ 2 := by
  have e : ∀ f : Site N → ℝ, latMass h (fun x => f x ^ 2) = h ^ 2 * ∑ x, f x ^ 4 := fun f => by
    simp only [latMass, ← pow_mul]
  have h1 := solve_cs (f := fun x => f x ^ 2) (g := fun x => g x ^ 2) (sq_nonneg A) (sq_nonneg B)
    (by rw [e]; exact hf.trans (by ring_nf; rfl)) (by rw [e]; exact hg.trans (by ring_nf; rfl))
  simp only [abs_pow, sq_abs] at h1
  simpa only [latMass, mul_pow] using h1

private lemma solve_sq4 (a b c d : ℝ) : (a + b + c + d) ^ 2 ≤
    4 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (a - d), sq_nonneg (b - c),
    sq_nonneg (b - d), sq_nonneg (c - d)]

/-- The embedding into the fourth norm with a numerical bound. -/
private lemma solve_lady : ∃ C : ℝ, 1 ≤ C ∧ ∀ (N : ℕ) [NeZero N] (h : ℝ), 0 < h → h ≤ 1 →
    1 ≤ h * N → ∀ f : Site N → ℝ, h ^ 2 * ∑ x, f x ^ 4 ≤ C * latMass h f * latH1 h f ∧
      ∀ A : ℝ, latH1 h f ≤ A ^ 2 → h ^ 2 * ∑ x, f x ^ 4 ≤ (C * A) ^ 4 := by
  obtain ⟨C, hC, H⟩ := lat_ladyzhenskaya
  refine ⟨max 1 C, le_max_left _ _, fun N _ h hh h1 hN f => ?_⟩
  have h2 : h ^ 2 * ∑ x, f x ^ 4 ≤ max 1 C * latMass h f * latH1 h f :=
    (H N h hh h1 hN f).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_max_right _ _) (solve_mass_nonneg h f)) (solve_h1_nonneg h f))
  refine ⟨h2, fun A hA => h2.trans ?_⟩
  have hD : 1 ≤ max 1 C := le_max_left _ _
  set D := max 1 C
  have h3 := (solve_mass_le h f).trans hA
  calc D * latMass h f * latH1 h f ≤ D * A ^ 2 * A ^ 2 :=
        mul_le_mul (mul_le_mul_of_nonneg_left h3 (by linarith)) hA (solve_h1_nonneg h f)
          (by positivity)
    _ = D ^ 1 * A ^ 4 := by ring
    _ ≤ D ^ 4 * A ^ 4 := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hD (by norm_num))
        (by positivity)
    _ = _ := by ring

private lemma solve_h1_add (h : ℝ) (f g : Site N → ℝ) :
    latH1 h (fun x => f x + g x) ≤ 2 * latH1 h f + 2 * latH1 h g := by
  have h1 : latMass h (fun x => f x + g x) ≤ 2 * latMass h f + 2 * latMass h g := by
    simp only [latMass]
    have : ∑ x, (f x + g x) ^ 2 ≤ ∑ x, (2 * f x ^ 2 + 2 * g x ^ 2) :=
      Finset.sum_le_sum fun x _ => by nlinarith [sq_nonneg (f x - g x)]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at this
    nlinarith [sq_nonneg h]
  have h2 : latGrad (fun x => f x + g x) ≤ 2 * latGrad f + 2 * latGrad g := by
    simp only [latGrad, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun x _ => ?_
    nlinarith [sq_nonneg ((f (x + (1, 0)) - f x) - (g (x + (1, 0)) - g x)),
      sq_nonneg ((f (x + (0, 1)) - f x) - (g (x + (0, 1)) - g x))]
  unfold latH1
  linarith

private lemma solve_h1_smul (h r : ℝ) (f : Site N → ℝ) :
    latH1 h (fun x => r * f x) = r ^ 2 * latH1 h f := by
  have : latGrad (fun x => r * f x) = r ^ 2 * latGrad f := by
    simp only [latGrad, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by ring
  rw [latH1, latH1, solve_mass_smul, this]
  ring

/-- A slowly varying bounded factor preserves `H¹`. -/
private lemma solve_h1_mul {h K : ℝ} {q : Site N → ℝ} (hq : ∀ x, |q x| ≤ 1)
    (hq' : ∀ x, |q (x + (1, 0)) - q x| ≤ K * h ∧ |q (x + (0, 1)) - q x| ≤ K * h)
    (f : Site N → ℝ) : latH1 h (fun x => q x * f x) ≤ (2 + 4 * K ^ 2) * latH1 h f := by
  have h1 : latMass h (fun x => q x * f x) ≤ latMass h f := solve_mass_mono h fun x => by
    rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (hq x)
  have key : ∀ q0 q1 f0 f1 : ℝ, |q1| ≤ 1 → |q1 - q0| ≤ K * h →
      (q1 * f1 - q0 * f0) ^ 2 ≤ 2 * (f1 - f0) ^ 2 + 2 * K ^ 2 * h ^ 2 * f0 ^ 2 := by
    intro q0 q1 f0 f1 a b
    have a1 : (q1 * (f1 - f0)) ^ 2 ≤ (f1 - f0) ^ 2 := by
      rw [mul_pow]
      exact mul_le_of_le_one_left (sq_nonneg _) ((sq_le_one_iff_abs_le_one _).2 a)
    have b1 : ((q1 - q0) * f0) ^ 2 ≤ K ^ 2 * h ^ 2 * f0 ^ 2 := by
      rw [mul_pow, ← mul_pow K]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) b 2
    have e : q1 * f1 - q0 * f0 = q1 * (f1 - f0) + (q1 - q0) * f0 := by ring
    rw [e]
    nlinarith [sq_nonneg (q1 * (f1 - f0) - (q1 - q0) * f0)]
  have h2 : latGrad (fun x => q x * f x) ≤ 2 * latGrad f + 4 * K ^ 2 * latMass h f := by
    simp only [latGrad, latMass, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun x _ => ?_
    linarith [key _ _ (f x) (f (x + (1, 0))) (hq (x + (1, 0))) (hq' x).1,
      key _ _ (f x) (f (x + (0, 1))) (hq (x + (0, 1))) (hq' x).2]
  have h3 := solve_mass_nonneg h f
  have h4 := solve_grad_nonneg f
  have h5 := mul_nonneg (sq_nonneg K) h4
  unfold latH1
  nlinarith

/-- A bound on all unit boxes gives a bound on the square. -/
private lemma solve_average {h C : ℝ} (hh : 0 < h) (hh1 : h ≤ 1) (hN : 2 ≤ h * N) {g : Site N → ℝ}
    (hg : ∀ x, 0 ≤ g x)
    (H : ∀ a : Site N, h ^ 2 * ∑ x with h * torusDist a x ≤ 1, g x ≤ C) :
    h ^ 2 * ∑ x, g x ≤ (h * N) ^ 2 * C := by
  classical
  set m := ⌊1 / h⌋₊ + 1 with hm
  have hm1 : 1 / h ≤ m := by
    rw [hm]; push_cast; exact (Nat.lt_floor_add_one _).le
  have hmh : ∀ i < m, h * i ≤ 1 := fun i hi => by
    have h1 : (i : ℝ) ≤ 1 / h :=
      (Nat.cast_le.2 (Nat.lt_succ_iff.1 hi)).trans (Nat.floor_le (by positivity))
    rw [le_div_iff₀ hh] at h1
    linarith
  have hmN : m ≤ N := by
    have h1 : ((⌊1 / h⌋₊ : ℕ) : ℝ) ≤ 1 / h := Nat.floor_le (by positivity)
    have h2 : (m : ℝ) ≤ N := by
      rw [hm]; push_cast
      have h3 : 2 / h ≤ N := by rw [div_le_iff₀ hh]; linarith
      have h4 : 1 ≤ 1 / h := by rw [le_div_iff₀ hh]; linarith
      have h5 : 2 / h = 1 / h + 1 / h := by ring
      linarith
    exact_mod_cast h2
  have hdist : ∀ (x : ZMod N) (i : ℕ), cyclicDist (x + (i : ZMod N)) x ≤ i := fun x i => by
    unfold cyclicDist
    refine (min_le_left _ _).trans ?_
    rw [add_sub_cancel_left]
    rw [ZMod.val_natCast]
    exact Nat.mod_le _ _
  have hcount : ∀ x : Site N, 1 / h ^ 2 ≤
      ((Finset.univ.filter fun a : Site N => h * torusDist a x ≤ 1).card : ℝ) := by
    intro x
    have h1 : ((Finset.range m ×ˢ Finset.range m).image
        fun i : ℕ × ℕ => (x.1 + (i.1 : ZMod N), x.2 + (i.2 : ZMod N))) ⊆
        Finset.univ.filter fun a : Site N => h * torusDist a x ≤ 1 := by
      intro a ha
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 ha
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hi
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      have h2 : torusDist ((x.1 + (i.1 : ZMod N), x.2 + (i.2 : ZMod N)) : Site N) x ≤
          max i.1 i.2 := max_le_max (hdist _ _) (hdist _ _)
      have h3 := hmh (max i.1 i.2) (max_lt hi.1 hi.2)
      exact (mul_le_mul_of_nonneg_left (Nat.cast_le.2 h2) hh.le).trans h3
    have h2 := Finset.card_le_card h1
    rw [Finset.card_image_of_injOn, Finset.card_product, Finset.card_range] at h2
    · have h3 := (Nat.cast_le (α := ℝ)).2 h2
      rw [Nat.cast_mul] at h3
      refine le_trans ?_ h3
      have := mul_le_mul hm1 hm1 (by positivity) (by positivity)
      calc 1 / h ^ 2 = 1 / h * (1 / h) := by ring
        _ ≤ _ := this
    · intro i hi j hj hij
      simp only [Finset.coe_product, Set.mem_prod, Finset.coe_range, Set.mem_Iio] at hi hj
      rw [Prod.mk.injEq, add_right_inj, add_right_inj] at hij
      have e1 := congrArg ZMod.val hij.1
      have e2 := congrArg ZMod.val hij.2
      rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at e1 e2
      exact Prod.ext e1 e2
  have h1 : ∑ a : Site N, h ^ 2 * ∑ x with h * torusDist a x ≤ 1, g x ≤ (N : ℝ) ^ 2 * C := by
    refine (Finset.sum_le_sum fun a _ => H a).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, ZMod.card, nsmul_eq_mul]
    push_cast; ring
  have h2 : ∑ a : Site N, h ^ 2 * ∑ x with h * torusDist a x ≤ 1, g x =
      h ^ 2 * ∑ x, ((Finset.univ.filter fun a : Site N => h * torusDist a x ≤ 1).card : ℝ) * g x :=
          by
    rw [← Finset.mul_sum]
    simp only [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine congrArg _ (Finset.sum_congr rfl fun x _ => ?_)
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have h3 : ∑ x, g x ≤
      h ^ 2 * ∑ x, ((Finset.univ.filter fun a : Site N => h * torusDist a x ≤ 1).card : ℝ) * g x :=
          by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    have h4 := mul_le_mul_of_nonneg_right (hcount x) (mul_nonneg (sq_nonneg h) (hg x))
    have h5 : 1 / h ^ 2 * (h ^ 2 * g x) = g x := by field_simp
    rw [h5] at h4
    linarith
  rw [h2] at h1
  have h4 := mul_le_mul_of_nonneg_left (h3.trans h1) (sq_nonneg h)
  rw [mul_pow, mul_assoc]
  exact h4

omit [NeZero N] in
/-- The one-sided form of the conjugated operator, §45.4 [sub:packet-4]. -/
private lemma solve_one_sided {h u : ℝ} {Y Z : Site N → ℝ} (hY : ∀ x, latLap h Y x + u * Y x = Z x)
    (m : ℝ) (v : Site N → ℝ) (x : Site N) :
    latLap h (fun y => Real.exp (Y y) * v y) x - (m + Z x) * (Real.exp (Y x) * v x) =
      Real.exp (Y x) * (latLap h v x -
        (h ^ 2)⁻¹ * (∑ i, (Real.exp (Y (x + solve_stp i) - Y x) - 1) *
          (v (x + solve_stp i) - v x)) -
        (m + u * Y x + (h ^ 2)⁻¹ * ∑ i, (Real.exp (Y (x + solve_stp i) - Y x) - 1 -
          (Y (x + solve_stp i) - Y x))) * v x) := by
  have e : ∀ y, Real.exp (Y y) = Real.exp (Y x) * Real.exp (Y y - Y x) := fun y => by
    rw [← Real.exp_add]; ring_nf
  rw [← hY x, solve_lap, solve_lap, solve_lap]
  simp only [Fin.sum_univ_four]
  rw [e (x + solve_stp 0), e (x + solve_stp 1), e (x + solve_stp 2), e (x + solve_stp 3)]
  ring

omit [NeZero N] in
/-- The remainder of the exponential on the four bonds is at most `2 Q`. -/
private lemma solve_rem {h : ℝ} {Y : Site N → ℝ} (hY : ∀ x, |Y x| ≤ 1 / 100) (x : Site N) :
    |(h ^ 2)⁻¹ * ∑ i, (Real.exp (Y (x + solve_stp i) - Y x) - 1 - (Y (x + solve_stp i) - Y x))| ≤
      2 * packQ h Y x := by
  have e : 2 * packQ h Y x = (h ^ 2)⁻¹ * ∑ i, (Y (x + solve_stp i) - Y x) ^ 2 := by
    simp only [packQ, nbrSum, solve_stp, Fin.sum_univ_four, Matrix.cons_val, ← sub_eq_add_neg,
      mul_inv]
    ring
  rw [e, abs_mul, abs_of_nonneg (inv_nonneg.2 (sq_nonneg h))]
  refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun i _ => Real.abs_exp_sub_one_sub_id_le ?_)) (inv_nonneg.2 (sq_nonneg h))
  have h1 := abs_le.1 (hY (x + solve_stp i))
  have h2 := abs_le.1 (hY x)
  rw [abs_le]; constructor <;> linarith

omit [NeZero N] in
private lemma solve_exp_sub {Y : Site N → ℝ} (hY : ∀ x, |Y x| ≤ 1 / 100) (x y : Site N) :
    |Real.exp (Y y - Y x) - 1| ≤ 2 * |Y y - Y x| := by
  refine Real.abs_exp_sub_one_le ?_
  have h1 := abs_le.1 (hY y)
  have h2 := abs_le.1 (hY x)
  rw [abs_le]; constructor <;> linarith

private lemma solve_exp_le {t : ℝ} (ht : |t| ≤ 1 / 100) : Real.exp t ≤ 1.0102 ∧ 0.98 ≤
    Real.exp t := by
  have h1 := Real.abs_exp_sub_one_sub_id_le (x := t) (by linarith)
  have h2 := abs_le.1 ht
  have h3 := abs_le.1 h1
  have h4 : t ^ 2 ≤ 1 / 10000 := by nlinarith
  constructor <;> linarith

/-- The factor `e^Y` changes the gradient by a factor close to one, up to the mass. -/
private lemma solve_exp_grad : ∃ C : ℝ, 1 ≤ C ∧ ∀ (N : ℕ) [NeZero N] (h D : ℝ) (Y : Site N → ℝ),
    0 < h →
    h ≤ 1 → 1 ≤ h * N → 1 ≤ D → (∀ x, |Y x| ≤ 1 / 100) →
    (∀ i : Fin 4, h ^ 2 * ∑ x, ((Y (x + solve_stp i) - Y x) / h) ^ 4 ≤ D) →
    ∀ f : Site N → ℝ, latGrad (fun x => Real.exp (Y x) * f x) ≤
        1.1 * latGrad f + C * D * latMass h f ∧
      ∀ i, latMass h (fun x => f x * ((Y (x + solve_stp i) - Y x) / h)) ≤
        1 / 10000 * latH1 h f + C * D * latMass h f := by
  obtain ⟨C, hC, HC⟩ := solve_lady
  refine ⟨1000000 * C, by linarith, fun N _ h D Y hh hh1 hN hD hY hD4 f => ?_⟩
  have hm := solve_mass_nonneg h f
  have hG := solve_grad_nonneg f
  have hCD : 1 ≤ C * D := one_le_mul_of_one_le_of_one_le hC hD
  have key : ∀ i, latMass h (fun x => f x * ((Y (x + solve_stp i) - Y x) / h)) ≤
      1 / 10000 * latH1 h f + 2500 * (C * D) * latMass h f := by
    intro i
    set k : Site N → ℝ := fun x => (Y (x + solve_stp i) - Y x) / h with hk
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun x => f x ^ 2) (fun x => k x ^ 2)
    simp only [← pow_mul, ← mul_pow] at h1
    have h2 : latMass h (fun x => f x * k x) ^ 2 ≤
        (C * latMass h f * latH1 h f) * D := by
      calc _ = (h ^ 2) ^ 2 * (∑ x, (f x * k x) ^ 2) ^ 2 := by rw [latMass]; ring
        _ ≤ (h ^ 2) ^ 2 * ((∑ x, f x ^ (2 * 2)) * ∑ x, k x ^ (2 * 2)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = (h ^ 2 * ∑ x, f x ^ 4) * (h ^ 2 * ∑ x, k x ^ 4) := by norm_num; ring
        _ ≤ _ := mul_le_mul ((HC N h hh hh1 hN f).1) (hD4 i) (by positivity)
          (mul_nonneg (mul_nonneg (by linarith) hm) (solve_h1_nonneg h f))
    have h0 := solve_h1_nonneg h f
    refine (abs_le_of_sq_le_sq' (h2.trans ?_) ?_).2
    · have h3 := sq_nonneg (1 / 10000 * latH1 h f - 2500 * (C * D) * latMass h f)
      nlinarith
    · have := mul_nonneg (by linarith : 0 ≤ C * D) hm
      nlinarith
  refine ⟨?_, fun i => (key i).trans ?_⟩
  · have hb : ∀ x (i : Fin 4), (Real.exp (Y (x + solve_stp i)) * f (x + solve_stp i) -
        Real.exp (Y x) * f x) ^ 2 ≤ 1.08 * (f (x + solve_stp i) - f x) ^ 2 +
          90 * (h ^ 2 * (f x * ((Y (x + solve_stp i) - Y x) / h)) ^ 2) := by
      intro x i
      set y := x + solve_stp i
      have e1 : h ^ 2 * (f x * ((Y y - Y x) / h)) ^ 2 = (f x * (Y y - Y x)) ^ 2 := by
        field_simp
      have e2 : Real.exp (Y y) * f y - Real.exp (Y x) * f x =
          Real.exp (Y y) * (f y - f x) + Real.exp (Y x) * (f x * (Real.exp (Y y - Y x) - 1)) := by
        rw [Real.exp_sub]
        have := (Real.exp_pos (Y x)).ne'
        field_simp
        ring
      have a1 := solve_exp_le (hY y)
      have a2 := solve_exp_le (hY x)
      have b1 : (Real.exp (Y y) * (f y - f x)) ^ 2 ≤ 1.0206 * (f y - f x) ^ 2 := by
        rw [mul_pow]; exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
      have b2 : (Real.exp (Y x) * (f x * (Real.exp (Y y - Y x) - 1))) ^ 2 ≤
          4.1 * (f x * (Y y - Y x)) ^ 2 := by
        have c1 : (Real.exp (Y y - Y x) - 1) ^ 2 ≤ 4 * (Y y - Y x) ^ 2 := by
          have := pow_le_pow_left₀ (abs_nonneg _) (solve_exp_sub hY x y) 2
          rwa [sq_abs, mul_pow, sq_abs, show (2 : ℝ) ^ 2 = 4 by norm_num] at this
        have c2 : Real.exp (Y x) ^ 2 ≤ 1.0206 := by nlinarith
        calc _ = Real.exp (Y x) ^ 2 * (f x ^ 2 * (Real.exp (Y y - Y x) - 1) ^ 2) := by ring
          _ ≤ 1.0206 * (f x ^ 2 * (4 * (Y y - Y x) ^ 2)) :=
            mul_le_mul c2 (mul_le_mul_of_nonneg_left c1 (sq_nonneg _)) (by positivity) (by norm_num)
          _ ≤ _ := by nlinarith [sq_nonneg (f x * (Y y - Y x))]
      rw [e1, e2]
      set a := Real.exp (Y y) * (f y - f x)
      set b := Real.exp (Y x) * (f x * (Real.exp (Y y - Y x) - 1))
      nlinarith [sq_nonneg (a - 20 * b), sq_nonneg (f x * (Y y - Y x)), sq_nonneg (f y - f x)]
    have h0 : latGrad (fun x => Real.exp (Y x) * f x) ≤ 1.08 * latGrad f +
        90 * (latMass h (fun x => f x * ((Y (x + solve_stp 0) - Y x) / h)) +
          latMass h (fun x => f x * ((Y (x + solve_stp 1) - Y x) / h))) := by
      simp only [latGrad, latMass, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun x _ => ?_
      have h1 := hb x 0
      have h2 := hb x 1
      simp only [solve_stp, Matrix.cons_val] at h1 h2 ⊢
      linarith
    have k0 := key 0
    have k1 := key 1
    have h5 := mul_nonneg (by linarith : 0 ≤ C * D) hm
    have h6 := mul_le_mul_of_nonneg_right hCD hm
    unfold latH1 at k0 k1
    linarith
  · have h5 := mul_nonneg (by linarith : 0 ≤ C * D) hm
    nlinarith

private lemma solve_pair_abs (h : ℝ) (f g : Site N → ℝ) :
    |latPair h f g| ≤ h ^ 2 * ∑ x, |f x| * |g x| := by
  rw [latPair, abs_mul, abs_of_nonneg (sq_nonneg h)]
  refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_))
    (sq_nonneg h)
  exact Finset.sum_congr rfl fun x _ => abs_mul _ _

private lemma solve_pair_le (h : ℝ) (f g : Site N → ℝ) :
    |latPair h f g| ≤ Real.sqrt (latMass h f) * Real.sqrt (latMass h g) :=
  (solve_pair_abs h f g).trans (solve_cs (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    (Real.sq_sqrt (solve_mass_nonneg h f)).ge (Real.sq_sqrt (solve_mass_nonneg h g)).ge)

private lemma solve_pair_h1 (h : ℝ) (f g : Site N → ℝ) :
    |latPair h f g| ≤ Real.sqrt (latH1 h f) * Real.sqrt (latH1 h g) :=
  (solve_pair_le h f g).trans (mul_le_mul (Real.sqrt_le_sqrt (solve_mass_le h f))
    (Real.sqrt_le_sqrt (solve_mass_le h g)) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

/-- A pairing with a bounded factor. -/
private lemma solve_pair_bdd {h B : ℝ} (hB : 0 ≤ B) {q : Site N → ℝ} (hq : ∀ x, |q x| ≤ B)
    (f g : Site N → ℝ) : |latPair h f (fun x => q x * g x)| ≤
      B * (Real.sqrt (latH1 h f) * Real.sqrt (latH1 h g)) := by
  have h1 : latMass h (fun x => q x * g x) ≤ B ^ 2 * latMass h g := by
    rw [← solve_mass_smul]
    refine solve_mass_mono h fun x => ?_
    rw [abs_mul, abs_mul, abs_of_nonneg hB]
    exact mul_le_mul_of_nonneg_right (hq x) (abs_nonneg _)
  refine (solve_pair_le h f _).trans ?_
  have h2 := Real.sqrt_le_sqrt h1
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hB] at h2
  calc _ ≤ Real.sqrt (latH1 h f) * (B * Real.sqrt (latH1 h g)) :=
        mul_le_mul (Real.sqrt_le_sqrt (solve_mass_le h f)) (h2.trans
          (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (solve_mass_le h g)) hB))
          (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ = _ := by ring

/-- The form of `L_h - 1`. -/
private lemma solve_free_form {h : ℝ} (hh : h ≠ 0) (f g : Site N → ℝ) :
    latPair h f (fun x => latLap h f x - f x) = latGrad f - latMass h f ∧
      |latPair h f (fun x => latLap h g x - g x)| ≤
        2 * (Real.sqrt (latH1 h f) * Real.sqrt (latH1 h g)) := by
  have e : ∀ g : Site N → ℝ, latPair h f (fun x => latLap h g x - g x) =
      latPair h f (latLap h g) - latPair h f g := fun g => by
    simp only [latPair, mul_sub, Finset.sum_sub_distrib]
  constructor
  · rw [e, latPair_latLap hh]
    simp only [latGrad, latMass, latPair, sq]
  · rw [e]
    have h1 := solve_pair_h1 h f g
    have h2 : |latPair h f (latLap h g)| ≤ Real.sqrt (latH1 h f) * Real.sqrt (latH1 h g) := by
      rw [latPair_latLap hh]
      have h3 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ ×ˢ (Finset.univ : Finset Bool))
        (fun p : Site N × Bool => f (p.1 + if p.2 then (1, 0) else (0, 1)) - f p.1)
        (fun p => g (p.1 + if p.2 then (1, 0) else (0, 1)) - g p.1)
      simp only [Finset.sum_product, Fintype.sum_bool, ite_true, Bool.false_eq_true,
          ite_false] at h3
      refine abs_le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      rw [mul_pow, Real.sq_sqrt (solve_h1_nonneg h f), Real.sq_sqrt (solve_h1_nonneg h g)]
      exact h3.trans (mul_le_mul (solve_grad_le h f) (solve_grad_le h g) (solve_grad_nonneg g)
        (solve_h1_nonneg h f))
    linarith [abs_sub (latPair h f (latLap h g)) (latPair h f g)]

/-- Bounds of the corrector on the good background, for large `u`. -/
private lemma solve_background {Cb : ℝ} (hCb : 0 < Cb) : ∃ P u₀ : ℝ, 1 ≤ P ∧ 1 ≤ u₀ ∧
    ∀ (M d : ℝ) (X : Site (coreSide M) → ℝ), 1 ≤ M → d ≤ 1 / 5 → u₀ ≤ edgeU M (4 - d) →
      BackgroundOK Cb M d X → (∀ x, |packY M d X x| ≤ edgeU M (4 - d) ^ (-0.47 : ℝ)) ∧
        (∀ x, |packY M d X x| ≤ 1 / 100) ∧ Cb * edgeU M (4 - d) ^ (-0.47 : ℝ) ≤ 1 / 100 ∧
        ∀ i : Fin 4, packH M d ^ 2 * ∑ x,
          ((packY M d X (x + solve_stp i) - packY M d X x) / packH M d) ^ 4 ≤
            P * edgeU M (4 - d) := by
  have h1 : ∀ᶠ u : ℝ in Filter.atTop, Cb * Real.sqrt (Real.log u) / u ≤ u ^ (-0.47 : ℝ) := by
    have h2 := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 by norm_num)).bound
      (show (0 : ℝ) < 1 by norm_num)
    have h3 := tendsto_rpow_atTop (show (0 : ℝ) < 0.03 by norm_num)
    filter_upwards [h2, h3.eventually_ge_atTop Cb, Filter.eventually_ge_atTop 1] with u h2 h3 h4
    have hu : 0 < u := by linarith
    rw [Real.rpow_one, one_mul, Real.norm_of_nonneg (Real.log_nonneg h4),
      Real.norm_of_nonneg hu.le] at h2
    rw [div_le_iff₀ hu]
    have e : u ^ (-0.47 : ℝ) * u = u ^ (0.03 : ℝ) * Real.sqrt u := by
      rw [← Real.rpow_add_one hu.ne', Real.sqrt_eq_rpow, ← Real.rpow_add hu]; norm_num
    rw [e]
    exact mul_le_mul h3 (Real.sqrt_le_sqrt h2) (Real.sqrt_nonneg _) (by positivity)
  have h2 : ∀ᶠ u : ℝ in Filter.atTop, u ^ (-0.47 : ℝ) ≤ min (1 / 100) (1 / (100 * Cb)) :=
    (tendsto_rpow_neg_atTop (show (0 : ℝ) < 0.47 by norm_num)).eventually
      (eventually_le_nhds (by positivity))
  obtain ⟨u₀, hu₀⟩ := Filter.eventually_atTop.1 (h1.and h2)
  refine ⟨max 1 (324 * Cb), max 1 u₀, le_max_left _ _, le_max_left _ _,
    fun M d X hM hd' hu H => ?_⟩
  set u := edgeU M (4 - d) with hudef
  obtain ⟨k1, k2⟩ := hu₀ u ((le_max_right _ _).trans hu)
  have hu1 : 1 ≤ u := (le_max_left _ _).trans hu
  obtain ⟨hR, hR1, hR2⟩ := Annular.core_range' hM hd' hu1
  have hsu : 1 ≤ Real.sqrt u := Real.one_le_sqrt.2 hu1
  have c1 : ∀ x, |packY M d X x| ≤ u ^ (-0.47 : ℝ) := fun x => (H.sup x).trans k1
  refine ⟨c1, fun x => (c1 x).trans (k2.trans (min_le_left _ _)), ?_, fun i => ?_⟩
  · have := k2.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  · have hh := hR.h_pos
    have h3 := solve_average (C := Cb) hR.h_pos (hR.h_le.trans (by norm_num)) (by linarith)
      (g := fun x => ((packY M d X (x + (1, 0)) - packY M d X x) / packH M d) ^ 4 +
        ((packY M d X (x + (0, 1)) - packY M d X x) / packH M d) ^ 4) (fun x => by positivity)
      fun a => by
        refine le_trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => ?_)
          (sq_nonneg _)) (H.loc a)
        have : 0 ≤ (u * packY M d X x) ^ 2 + packQ (packH M d) (packY M d X) x ^ 2 := by positivity
        linarith
    have h4 := solve_step_sum (fun t => (t / packH M d) ^ 4) (fun t => by positivity)
      (fun t => by ring) (packY M d X) i
    refine (mul_le_mul_of_nonneg_left h4 (sq_nonneg _)).trans (h3.trans ?_)
    have h5 : (packH M d * coreSide M) ^ 2 ≤ 324 * u := by
      have := pow_le_pow_left₀ (by positivity) hR2 2
      rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith)] at this
      rw [mul_pow]; linarith
    calc _ ≤ 324 * u * Cb := mul_le_mul_of_nonneg_right h5 hCb.le
      _ = 324 * Cb * u := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith)

/-- The form bounds with slack, end of §45.4 [sub:packet-4]: bounded potentials are added to the
good background. -/
private lemma solve_form_ok {Cb C₀ : ℝ} (hCb : 0 < Cb) (hC₀ : 0 < C₀) : ∃ u₀ : ℝ, ∀ (M d : ℝ)
    (X X' Θ : Site (coreSide M) → ℝ), 1 ≤ M → d ≤ 1 / 5 → u₀ ≤ edgeU M (4 - d) →
      BackgroundOK Cb M d X → (∀ x, |Θ x| ≤ C₀) →
      (∀ f x, packOp M d X' f x = packOp M d X f x + Θ x * f x) →
      FormOK (3 / 4) (edgeU M (4 - d) ^ 6 / 2) M d X' := by
  obtain ⟨P, u₁, hP, hu₁, HP⟩ := solve_background hCb
  obtain ⟨C, hC, HC⟩ := solve_exp_grad
  set K : ℝ := 10 * (C * P) + 2 * C₀ + 20 with hK
  have hCP : 1 ≤ C * P := one_le_mul_of_one_le_of_one_le hC hP
  refine ⟨max u₁ K, fun M d X X' Θ hM hd' hu H hΘ hX' f g _ _ => ?_⟩
  have hu' := (le_max_left _ _).trans hu
  have huK := (le_max_right _ _).trans hu
  obtain ⟨-, hY, hη, hD⟩ := HP M d X hM hd' hu' H
  have hform := H.form
  set u := edgeU M (4 - d) with hudef
  have hu1 : 1 ≤ u := hu₁.trans hu'
  obtain ⟨hR, hR1, hR2⟩ := Annular.core_range' hM hd' hu1
  set h := packH M d with hhdef
  set Y := packY M d X with hYdef
  have hh := hR.h_pos
  have hh1 : h ≤ 1 := hR.h_le.trans (by norm_num)
  have hPu : 1 ≤ P * u := one_le_mul_of_one_le_of_one_le hP hu1
  have H1 := fun f => (HC _ h (P * u) Y hh hh1 hR.side hPu hY hD f).1
  have H2 := fun f => (HC _ h (P * u) (fun x => -Y x) hh hh1 hR.side hPu
    (fun x => by rw [abs_neg]; exact hY x) (fun i => by
      refine le_trans (le_of_eq ?_) (hD i)
      refine congrArg _ (Finset.sum_congr rfl fun x _ => ?_)
      ring) f).1
  set V : (Site (coreSide M) → ℝ) → Site (coreSide M) → ℝ :=
    fun f x => Real.exp (-Y x) * f x with hV
  have hVf : ∀ f, (fun x => Real.exp (Y x) * V f x) = f := fun f => funext fun x => by
    rw [hV]; simp only
    rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  have hpair : ∀ f g, latPair h f (packOp M d X g) = latPair h (V f) (fun x => Real.exp (Y x) *
      packOp M d X (fun y => Real.exp (Y y) * V g y) x) := by
    intro f g
    rw [hVf g]
    simp only [latPair]
    refine congrArg _ (Finset.sum_congr rfl fun x _ => ?_)
    have : Real.exp (Y x) * V f x = f x := congrFun (hVf f) x
    calc f x * _ = (Real.exp (Y x) * V f x) * packOp M d X g x := by rw [this]
      _ = _ := by ring
  have hmV : ∀ f, latMass h (V f) ≤ 2 * latMass h f := by
    intro f
    have : latMass h (V f) ≤ latMass h (fun x => 1.0102 * f x) := solve_mass_mono h fun x => by
      rw [hV]; simp only
      rw [abs_mul, abs_mul, Real.abs_exp, abs_of_pos (by norm_num : (0 : ℝ) < 1.0102)]
      exact mul_le_mul_of_nonneg_right (solve_exp_le (by rw [abs_neg]; exact hY x)).1 (abs_nonneg _)
    rw [solve_mass_smul] at this
    have := solve_mass_nonneg h f
    linarith
  have hu6 : K * u ≤ u ^ 6 / 2 := by
    have h1 : 2 ≤ u := by linarith
    have h2 : 2 ≤ u ^ 4 := by
      calc (2 : ℝ) ≤ 2 ^ 4 := by norm_num
        _ ≤ _ := pow_le_pow_left₀ (by norm_num) h1 4
    have h3 : K * u ≤ u * u := mul_le_mul_of_nonneg_right huK (by linarith)
    have h4 : 2 * (u * u) ≤ u ^ 4 * (u * u) := mul_le_mul_of_nonneg_right h2 (by positivity)
    have e : u ^ 6 = u ^ 4 * (u * u) := by ring
    linarith
  have hsplit : ∀ f g, latPair h f (packOp M d X' g) =
      latPair h f (packOp M d X g) + latPair h f (fun x => Θ x * g x) := fun f g => by
    simp only [latPair, hX', mul_add, Finset.sum_add_distrib]
  have hKu : 10 * (C * (P * u)) + 2 * C₀ + 20 ≤ K * u := by
    rw [hK]; nlinarith
  constructor
  · have h1 := abs_le.1 (hform (V f) (V f))
    rw [← hpair, (solve_free_form hh.ne' (V f) (V f)).1, ← Real.sqrt_mul (solve_h1_nonneg _ _),
      Real.sqrt_mul_self (solve_h1_nonneg _ _)] at h1
    have h2 : |latPair h f (fun x => Θ x * f x)| ≤ C₀ * latMass h f := by
      rw [latPair, abs_mul, abs_of_nonneg (sq_nonneg h), latMass, mul_left_comm]
      refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans ?_) (sq_nonneg h)
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun x _ => ?_
      rw [show f x * (Θ x * f x) = Θ x * f x ^ 2 by ring, abs_mul, abs_of_nonneg (sq_nonneg (f x))]
      exact mul_le_mul_of_nonneg_right (hΘ x) (sq_nonneg _)
    have h3 := H1 (V f)
    rw [hVf f] at h3
    have h4 := hmV f
    have m0 := solve_mass_nonneg h f
    have m1 := solve_mass_nonneg h (V f)
    have g1 := solve_grad_nonneg (V f)
    have g0 := solve_grad_nonneg f
    rw [hsplit]
    have h5 := abs_le.1 h2
    have h6 : Cb * u ^ (-0.47 : ℝ) * latH1 h (V f) ≤ 1 / 100 * latH1 h (V f) :=
      mul_le_mul_of_nonneg_right hη (solve_h1_nonneg _ _)
    have e : latH1 h (V f) = latMass h (V f) + latGrad (V f) := rfl
    rw [e] at h6 h1
    have h7 : C * (P * u) * latMass h (V f) ≤ C * (P * u) * (2 * latMass h f) :=
      mul_le_mul_of_nonneg_left h4 (by positivity)
    have h8 := mul_le_mul_of_nonneg_right (hKu.trans hu6) m0
    have h9 := mul_nonneg hC₀.le m0
    have h10 : 0 ≤ C * (P * u) * latMass h f := by positivity
    linarith [h1.1, h5.1]
  · rw [hsplit]
    have h1 := hform (V f) (V g)
    rw [← hpair] at h1
    have h2 := (solve_free_form hh.ne' (V f) (V g)).2
    have h3 := solve_pair_bdd hC₀.le hΘ f g (h := h)
    have h4 : ∀ f, latH1 h (V f) ≤ (4 * (C * (P * u))) * latH1 h f := by
      intro f
      have a := H2 f
      have b := hmV f
      have m0 := solve_mass_nonneg h f
      have g0 := solve_grad_nonneg f
      have c : 1 ≤ C * (P * u) := one_le_mul_of_one_le_of_one_le hC hPu
      have c1 := mul_le_mul_of_nonneg_right c m0
      have c2 := mul_le_mul_of_nonneg_right c g0
      unfold latH1
      have a' : latGrad (V f) ≤ 1.1 * latGrad f + C * (P * u) * latMass h f := a
      linarith
    have h5 : ∀ f, Real.sqrt (latH1 h (V f)) ≤
        Real.sqrt (4 * (C * (P * u))) * Real.sqrt (latH1 h f) := fun f => by
      rw [← Real.sqrt_mul (by positivity)]
      exact Real.sqrt_le_sqrt (h4 f)
    have h6 : Real.sqrt (latH1 h (V f)) * Real.sqrt (latH1 h (V g)) ≤
        4 * (C * (P * u)) * (Real.sqrt (latH1 h f) * Real.sqrt (latH1 h g)) := by
      refine (mul_le_mul (h5 f) (h5 g) (Real.sqrt_nonneg _) (by positivity)).trans (le_of_eq ?_)
      rw [mul_mul_mul_comm, Real.mul_self_sqrt (by positivity)]
    set S := Real.sqrt (latH1 h f) * Real.sqrt (latH1 h g) with hS
    set S' := Real.sqrt (latH1 h (V f)) * Real.sqrt (latH1 h (V g)) with hS'
    have hS0 : 0 ≤ S := by positivity
    have hS1 : 0 ≤ S' := by positivity
    have h7 : Cb * u ^ (-0.47 : ℝ) * S' ≤ 1 / 100 * S' := mul_le_mul_of_nonneg_right hη hS1
    have h8 := mul_le_mul_of_nonneg_right (hKu.trans hu6) hS0
    refine (abs_add_le _ _).trans ?_
    have h9 := abs_sub_abs_le_abs_sub (latPair h f (packOp M d X g))
      (latPair h (V f) (fun x => latLap h (V g) x - V g x))
    nlinarith

/-- The pairing of a conjugated bond with a slow weight. -/
private lemma solve_bond {h τ f f' g g' : ℝ} (hh1 : h ≤ 1) (hτ : |τ| ≤ h) :
    |(Real.exp (-τ) - 1) * (f * g') + (Real.exp τ - 1) * (f' * g)| ≤
      h * (|f' - f| * |g|) + h * (|f| * |g' - g|) + h ^ 2 * (|f| * |g'|) + h ^ 2 * (|f'| * |g|) :=
          by
  have h1 := Real.abs_exp_sub_one_sub_id_le (hτ.trans hh1)
  have h2 := Real.abs_exp_sub_one_sub_id_le (x := -τ) (by rw [abs_neg]; exact hτ.trans hh1)
  have h3 : τ ^ 2 ≤ h ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hτ 2
  rw [neg_sq] at h2
  have e : (Real.exp (-τ) - 1) * (f * g') + (Real.exp τ - 1) * (f' * g) =
      τ * ((f' - f) * g) + -τ * (f * (g' - g)) + (Real.exp (-τ) - 1 - -τ) * (f * g') +
        (Real.exp τ - 1 - τ) * (f' * g) := by ring
  rw [e]
  refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
    ((abs_add_le _ _).trans (add_le_add ?_ ?_)) ?_)) ?_)
  · rw [abs_mul, abs_mul]; exact mul_le_mul_of_nonneg_right hτ (by positivity)
  · rw [abs_mul, abs_mul, abs_neg]; exact mul_le_mul_of_nonneg_right hτ (by positivity)
  · rw [abs_mul, abs_mul]; exact mul_le_mul_of_nonneg_right (h2.trans h3) (by positivity)
  · rw [abs_mul, abs_mul]; exact mul_le_mul_of_nonneg_right (h1.trans h3) (by positivity)

/-- The four pairings of one step. -/
private lemma solve_bond_sum {h : ℝ} (hh : 0 < h) (f g : Site N → ℝ) (i : Fin 4) :
    ∑ x, (h * (|f (x + solve_stp i) - f x| * |g x|) + h * (|f x| * |g (x + solve_stp i) - g x|) +
      h ^ 2 * (|f x| * |g (x + solve_stp i)|) + h ^ 2 * (|f (x + solve_stp i)| * |g x|)) ≤
      4 * (Real.sqrt (latH1 h f) * Real.sqrt (latH1 h g)) := by
  have a := Real.sqrt_nonneg (latH1 h f)
  have b := Real.sqrt_nonneg (latH1 h g)
  have sa := (Real.sq_sqrt (solve_h1_nonneg h f)).ge
  have sb := (Real.sq_sqrt (solve_h1_nonneg h g)).ge
  have hd : ∀ f : Site N → ℝ, latMass h (fun x => (f (x + solve_stp i) - f x) / h) ≤
      latH1 h f := fun f => by
    refine le_trans (le_of_eq ?_) ((solve_step_grad f i).trans (solve_grad_le h f))
    rw [latMass, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    field_simp
  have t1 := solve_cs a b ((hd f).trans sa) ((solve_mass_le h g).trans sb)
  have t2 := solve_cs a b ((solve_mass_le h f).trans sa) ((hd g).trans sb)
  have t3 := solve_cs a b ((solve_mass_le h f).trans sa)
    ((solve_mass_shift h g (solve_stp i)).le.trans ((solve_mass_le h g).trans sb))
  have t4 := solve_cs a b ((solve_mass_shift h f (solve_stp i)).le.trans
    ((solve_mass_le h f).trans sa)) ((solve_mass_le h g).trans sb)
  have e : ∀ t : ℝ, h ^ 2 * (|t / h|) = h * |t| := fun t => by
    rw [abs_div, abs_of_pos hh]; field_simp
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
  have e1 : h ^ 2 * ∑ x, |(f (x + solve_stp i) - f x) / h| * |g x| =
      h * ∑ x, |f (x + solve_stp i) - f x| * |g x| := by
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by rw [← mul_assoc, e, mul_assoc]
  have e2 : h ^ 2 * ∑ x, |f x| * |(g (x + solve_stp i) - g x) / h| =
      h * ∑ x, |f x| * |g (x + solve_stp i) - g x| := by
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by rw [mul_left_comm, e, mul_left_comm]
  rw [e1] at t1
  rw [e2] at t2
  linarith

/-- The error of the background conjugated by a slow weight, after (45.5) [eq:P46]: the potentials
commute with the weight and the bonds give neighbouring ratios. -/
private lemma solve_weight_form {M d s κ : ℝ} {X W : Site N → ℝ} (hh : 0 < packH M d)
    (hh1 : packH M d ≤ 1) (hs : ∀ x, |packY M d X x| ≤ s) (hs1 : s ≤ 1 / 100)
    (hform : ∀ f g : Site N → ℝ, |latPair (packH M d) f (fun x => Real.exp (packY M d X x) *
        packOp M d X (fun y => Real.exp (packY M d X y) * g y) x) -
      latPair (packH M d) f (fun x => latLap (packH M d) g x - g x)| ≤
        κ * (Real.sqrt (latH1 (packH M d) f) * Real.sqrt (latH1 (packH M d) g)))
    (hW : ∀ x, 0 < W x)
    (hWs : ∀ x i, |Real.log (W (x + solve_stp i)) - Real.log (W x)| ≤ packH M d)
    (f g : Site N → ℝ) :
    |latPair (packH M d) f (fun x => W x * (Real.exp (packY M d X x) *
        packOp M d X (fun y => Real.exp (packY M d X y) * ((W y)⁻¹ * g y)) x -
        (latLap (packH M d) (fun y => (W y)⁻¹ * g y) x - (W x)⁻¹ * g x)))| ≤
      (κ + 32 * s) * (Real.sqrt (latH1 (packH M d) f) * Real.sqrt (latH1 (packH M d) g)) := by
  set h := packH M d with hhdef
  set Y := packY M d X with hYdef
  have hs0 : 0 ≤ s := (abs_nonneg _).trans (hs 0)
  set τ : Site N → Site N → ℝ := fun x y => Real.log (W y) - Real.log (W x) with hτ
  have hr : ∀ x y, W x * (W y)⁻¹ = Real.exp (-τ x y) := fun x y => by
    simp only [hτ]
    rw [neg_sub, Real.exp_sub, Real.exp_log (hW x), Real.exp_log (hW y), div_eq_mul_inv]
  have hpt : ∀ x, W x * (Real.exp (Y x) *
        packOp M d X (fun y => Real.exp (Y y) * ((W y)⁻¹ * g y)) x -
        (latLap h (fun y => (W y)⁻¹ * g y) x - (W x)⁻¹ * g x)) =
      (Real.exp (Y x) * packOp M d X (fun y => Real.exp (Y y) * g y) x -
        (latLap h g x - g x)) - (h ^ 2)⁻¹ * ∑ i, (Real.exp (Y x + Y (x + solve_stp i)) - 1) *
          ((Real.exp (-τ x (x + solve_stp i)) - 1) * g (x + solve_stp i)) := by
    intro x
    have hx := mul_inv_cancel₀ (hW x).ne'
    simp only [packOp, ← hhdef, solve_lap, Fin.sum_univ_four, ← hr, Real.exp_add]
    linear_combination (Real.exp (Y x) * ((h ^ 2)⁻¹ * (4 * (Real.exp (Y x) * g x)) -
      (d / h ^ 2 + X x / (h * Real.sqrt (edgeU M (4 - d)))) * (Real.exp (Y x) * g x)) -
      ((h ^ 2)⁻¹ * (4 * g x) - g x)) * hx
  have hsum : latPair h f (fun x => (h ^ 2)⁻¹ * ∑ i, (Real.exp (Y x + Y (x + solve_stp i)) - 1) *
          ((Real.exp (-τ x (x + solve_stp i)) - 1) * g (x + solve_stp i))) =
      ∑ i ∈ ({0, 1} : Finset (Fin 4)), ∑ x, (Real.exp (Y x + Y (x + solve_stp i)) - 1) *
        ((Real.exp (-τ x (x + solve_stp i)) - 1) * (f x * g (x + solve_stp i)) +
          (Real.exp (τ x (x + solve_stp i)) - 1) * (f (x + solve_stp i) * g x)) := by
    have h1 : latPair h f (fun x => (h ^ 2)⁻¹ * ∑ i, (Real.exp (Y x + Y (x + solve_stp i)) - 1) *
          ((Real.exp (-τ x (x + solve_stp i)) - 1) * g (x + solve_stp i))) =
        ∑ i, ∑ x, (Real.exp (Y x + Y (x + solve_stp i)) - 1) *
          ((Real.exp (-τ x (x + solve_stp i)) - 1) * (f x * g (x + solve_stp i))) := by
      rw [latPair, Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [mul_left_comm (f x), ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hh.ne'), one_mul,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    have h2 : ∀ v : Site N, ∑ x, (Real.exp (Y x + Y (x + -v)) - 1) *
          ((Real.exp (-τ x (x + -v)) - 1) * (f x * g (x + -v))) =
        ∑ x, (Real.exp (Y x + Y (x + v)) - 1) *
          ((Real.exp (τ x (x + v)) - 1) * (f (x + v) * g x)) := by
      intro v
      rw [← solve_shift (fun x => (Real.exp (Y x + Y (x + -v)) - 1) *
          ((Real.exp (-τ x (x + -v)) - 1) * (f x * g (x + -v)))) v]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [hτ, add_neg_cancel_right, neg_sub]
      rw [add_comm (Y (x + v))]
    rw [h1, Fin.sum_univ_four, Finset.sum_pair (by decide)]
    simp only [mul_add, Finset.sum_add_distrib]
    have h3 := h2 (1, 0)
    have h4 := h2 (0, 1)
    simp only [solve_stp, Matrix.cons_val] at h3 h4 ⊢
    rw [h3, h4]
    ring
  have e : latPair h f (fun x => W x * (Real.exp (Y x) *
        packOp M d X (fun y => Real.exp (Y y) * ((W y)⁻¹ * g y)) x -
        (latLap h (fun y => (W y)⁻¹ * g y) x - (W x)⁻¹ * g x))) =
      (latPair h f (fun x => Real.exp (Y x) * packOp M d X (fun y => Real.exp (Y y) * g y) x) -
        latPair h f (fun x => latLap h g x - g x)) -
      latPair h f (fun x => (h ^ 2)⁻¹ * ∑ i, (Real.exp (Y x + Y (x + solve_stp i)) - 1) *
          ((Real.exp (-τ x (x + solve_stp i)) - 1) * g (x + solve_stp i))) := by
    simp only [hpt, latPair, ← mul_sub, ← Finset.sum_sub_distrib]
  rw [e, hsum]
  have hdir : ∀ i, |∑ x, (Real.exp (Y x + Y (x + solve_stp i)) - 1) *
        ((Real.exp (-τ x (x + solve_stp i)) - 1) * (f x * g (x + solve_stp i)) +
          (Real.exp (τ x (x + solve_stp i)) - 1) * (f (x + solve_stp i) * g x))| ≤
      16 * s * (Real.sqrt (latH1 h f) * Real.sqrt (latH1 h g)) := by
    intro i
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have h1 := mul_le_mul_of_nonneg_left (solve_bond_sum hh f g i) (by positivity : 0 ≤ 4 * s)
    rw [Finset.mul_sum] at h1
    refine le_trans (Finset.sum_le_sum fun x _ => ?_) (h1.trans (le_of_eq (by ring)))
    rw [abs_mul]
    refine mul_le_mul ?_ (solve_bond hh1 (hWs x i)) (abs_nonneg _) (by positivity)
    have h2 : |Y x + Y (x + solve_stp i)| ≤ 2 * s := (abs_add_le _ _).trans (by
      linarith [hs x, hs (x + solve_stp i)])
    exact (Real.abs_exp_sub_one_le (h2.trans (by linarith))).trans (by linarith)
  rw [Finset.sum_pair (by decide)]
  refine (abs_sub _ _).trans ?_
  have h1 := hform f g
  have h2 := (abs_add_le _ _).trans (add_le_add (hdir 0) (hdir 1))
  linarith

/-- A pairing with a potential that is small outside a set of small area. -/
private lemma solve_pair_mask : ∃ C : ℝ, 1 ≤ C ∧ ∀ (N : ℕ) [NeZero N] (h s B δ : ℝ) (H :
    Finset (Site N))
    (q : Site N → ℝ), 0 < h → h ≤ 1 → 1 ≤ h * N → 0 ≤ s → 0 ≤ B → 0 ≤ δ → h ^ 2 * H.card ≤ δ ^ 2 →
    (∀ x ∉ H, |q x| ≤ s) → (∀ x, |q x| ≤ B) → ∀ f g : Site N → ℝ,
      |latPair h f (fun x => q x * g x)| ≤
        (s + C * B * δ) * (Real.sqrt (latH1 h f) * Real.sqrt (latH1 h g)) ∧
      ∀ G : ℝ, 0 ≤ G → (∀ x, |g x| ≤ G) → |latPair h f (fun x => q x * g x)| ≤
        s * (Real.sqrt (latH1 h f) * Real.sqrt (latMass h g)) +
          B * δ * (Real.sqrt (latH1 h f) * G) := by
  classical
  obtain ⟨C, hC, HC⟩ := solve_lady
  refine ⟨C ^ 2, one_le_pow₀ hC, fun N _ h s B δ H q hh hh1 hN hs hB hδ hH hq hq' f g => ?_⟩
  have a := Real.sqrt_nonneg (latH1 h f)
  have b := Real.sqrt_nonneg (latH1 h g)
  have c := Real.sqrt_nonneg (latMass h g)
  have sa := (Real.sq_sqrt (solve_h1_nonneg h f)).ge
  have sb := (Real.sq_sqrt (solve_h1_nonneg h g)).ge
  have sc := (Real.sq_sqrt (solve_mass_nonneg h g)).ge
  have hind : latMass h (fun x => if x ∈ H then (1 : ℝ) else 0) ≤ δ ^ 2 := by
    refine le_trans (le_of_eq ?_) hH
    simp [latMass]
  have h0 : |latPair h f (fun x => q x * g x)| ≤ s * (h ^ 2 * ∑ x, |f x| * |g x|) +
      B * (h ^ 2 * ∑ x, |if x ∈ H then (1 : ℝ) else 0| * |f x * g x|) := by
    refine (solve_pair_abs h f _).trans ?_
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun x _ => ?_
    have hfg : 0 ≤ h ^ 2 * (|f x| * |g x|) := by positivity
    rw [abs_mul, abs_mul]
    by_cases hx : x ∈ H
    · rw [ite_eq_left hx, abs_one, one_mul]
      have := mul_le_mul_of_nonneg_right (hq' x) hfg
      have := mul_nonneg hs hfg
      linarith
    · rw [ite_eq_right hx, abs_zero, zero_mul, mul_zero, mul_zero, add_zero]
      have := mul_le_mul_of_nonneg_right (hq x hx) hfg
      linarith
  constructor
  · have h1 := solve_cs a b ((solve_mass_le h f).trans sa) ((solve_mass_le h g).trans sb)
    have h2 := solve_cs hδ (by positivity) hind (solve_four_mul ((HC N h hh hh1 hN f).2 _ sa)
      ((HC N h hh hh1 hN g).2 _ sb))
    refine h0.trans ((add_le_add (mul_le_mul_of_nonneg_left h1 hs)
      (mul_le_mul_of_nonneg_left h2 hB)).trans (le_of_eq (by ring)))
  · intro G hG hg
    have h1 := solve_cs a c ((solve_mass_le h f).trans sa) sc
    have h2 : latMass h (fun x => f x * g x) ≤ (Real.sqrt (latH1 h f) * G) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (solve_h1_nonneg h f), mul_comm _ (G ^ 2)]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (solve_mass_le h f) (sq_nonneg G))
      rw [← solve_mass_smul]
      refine solve_mass_mono h fun x => ?_
      rw [abs_mul, abs_mul, abs_of_nonneg hG, mul_comm]
      exact mul_le_mul_of_nonneg_right (hg x) (abs_nonneg _)
    have h3 := solve_cs hδ (by positivity) hind h2
    refine h0.trans ((add_le_add (mul_le_mul_of_nonneg_left h1 hs)
      (mul_le_mul_of_nonneg_left h3 hB)).trans (le_of_eq (by ring)))

/-- The value at a site of a function with small `H¹` norm that solves an equation with local
drift and potential, §45.4 [sub:packet-4]: the drift is in `L⁴` and the potential in `L²`. -/
private lemma solve_sup {P : ℝ} (hP : 1 ≤ P) : ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) [NeZero N] (h ε : ℝ)
    (f a b : Site N → ℝ) (A : Fin 4 → Site N → ℝ), 0 < h → h ≤ 1 → 1 ≤ h * N → 0 ≤ ε → ε ≤ 1 →
    latH1 h f ≤ ε ^ 2 → latMass h a ≤ P ^ 2 → latMass h b ≤ P ^ 2 →
    (∀ i, h ^ 2 * ∑ x, A i x ^ 4 ≤ P ^ 4) →
    (∀ x, |f x + latLap h f x| ≤ |a x| + |b x * f x| +
      ∑ i, |A i x * ((f (x + solve_stp i) - f x) / h)|) → ∀ x, f x ^ 2 ≤ C * ε := by
  obtain ⟨C₁, hC₁, H1⟩ := Annular.sup_interp
  obtain ⟨C₂, hC₂, H2⟩ := Annular.grad_interp
  set K : ℝ := 3 * P ^ 2 * C₁ + 48 * P ^ 2 * Real.sqrt C₂ with hK
  have hK0 : 0 ≤ K := by positivity
  refine ⟨C₁ * (K + 2 * P), by positivity,
    fun N _ h ε f a b A hh hh1 hN hε hε1 hf ha hb hA hF x => ?_⟩
  set F : Site N → ℝ := fun x => f x + latLap h f x with hFdef
  set S := Real.sqrt (latMass h F) with hS
  have hS0 : 0 ≤ S := Real.sqrt_nonneg _
  have hS2 : S ^ 2 = latMass h F := Real.sq_sqrt (solve_mass_nonneg h F)
  have e1 : Annular.h1Sq h (fun x => (f x : ℂ)) = latH1 h f := by
    simp only [Annular.h1Sq, latH1, latMass, latGrad, gridEnergy, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have e2 : Annular.h2Sq h (fun x => (f x : ℂ)) = latMass h F := by
    rw [Annular.h2Sq, latMass]
    refine congrArg _ (Finset.sum_congr rfl fun x _ => ?_)
    have : (f x : ℂ) + Annular.annLap h 1 (fun x => (f x : ℂ)) x = ((F x : ℝ) : ℂ) := by
      simp only [hFdef, Annular.annLap, latLap, inv_one]
      push_cast; ring
    rw [this, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hf1 : Real.sqrt (latH1 h f) ≤ ε := Real.sqrt_le_iff.2 ⟨hε, hf⟩
  have hsup : ∀ x, f x ^ 2 ≤ C₁ * (ε * S) := by
    intro x
    have h1 := H1 N h hh hN (fun x => (f x : ℂ)) x
    rw [e1, e2, Complex.norm_real, Real.norm_eq_abs, sq_abs] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hf1 hS0) hC₁.le)
  have hεS : ε * S ≤ S := mul_le_of_le_one_left hS0 hε1
  set T := Real.sqrt (Real.sqrt C₂ * (ε * S)) with hT
  have hT2 : T ^ 2 = Real.sqrt C₂ * (ε * S) := Real.sq_sqrt (by positivity)
  have hgr : ∀ i, h ^ 2 * ∑ x, ((f (x + solve_stp i) - f x) / h) ^ 4 ≤ T ^ 4 := by
    intro i
    have h1 := H2 N h hh hh1 hN (fun x => (f x : ℂ))
    rw [e1, e2, ← hS2] at h1
    have h2 := solve_step_sum (fun t => (t / h) ^ 4) (fun t => by positivity)
      (fun t => by ring) f i
    refine (mul_le_mul_of_nonneg_left h2 (sq_nonneg _)).trans (le_trans (le_of_eq ?_) (h1.trans ?_))
    · refine congrArg _ (Finset.sum_congr rfl fun x _ => ?_)
      have e : ∀ t : ℝ, |t| ^ 4 = t ^ 4 := fun t => by
        rw [show 4 = 2 * 2 by norm_num, pow_mul, sq_abs, ← pow_mul]
      simp only [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, div_pow, e]
    · calc C₂ * latH1 h f * S ^ 2 ≤ C₂ * ε ^ 2 * S ^ 2 := by gcongr
        _ = Real.sqrt C₂ ^ 2 * (ε * S) ^ 2 := by rw [Real.sq_sqrt hC₂.le]; ring
        _ = (T ^ 2) ^ 2 := by rw [hT2]; ring
        _ = T ^ 4 := by ring
  have hmass : S ^ 2 ≤ 3 * P ^ 2 + K * S := by
    have h1 : latMass h F ≤ 3 * latMass h a + 3 * (C₁ * (ε * S)) * latMass h b +
        12 * ∑ i, latMass h (fun x => A i x * ((f (x + solve_stp i) - f x) / h)) := by
      simp only [latMass, Finset.mul_sum]
      rw [Finset.sum_comm (s := Finset.univ (α := Fin 4)), ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun x _ => ?_
      have h2 := hF x
      simp only [Fin.sum_univ_four] at h2 ⊢
      set z0 := A 0 x * ((f (x + solve_stp 0) - f x) / h)
      set z1 := A 1 x * ((f (x + solve_stp 1) - f x) / h)
      set z2 := A 2 x * ((f (x + solve_stp 2) - f x) / h)
      set z3 := A 3 x * ((f (x + solve_stp 3) - f x) / h)
      have h3 := solve_sq4 |z0| |z1| |z2| |z3|
      simp only [sq_abs] at h3
      have h4 : F x ^ 2 ≤ (|a x| + |b x * f x| + (|z0| + |z1| + |z2| + |z3|)) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h2 2
      have h5 : (|a x| + |b x * f x| + (|z0| + |z1| + |z2| + |z3|)) ^ 2 ≤
          3 * (a x ^ 2 + (b x * f x) ^ 2 + (|z0| + |z1| + |z2| + |z3|) ^ 2) := by
        rw [← sq_abs (a x), ← sq_abs (b x * f x)]
        set p := |a x|
        set q := |b x * f x|
        set r := |z0| + |z1| + |z2| + |z3|
        nlinarith [sq_nonneg (p - q), sq_nonneg (p - r), sq_nonneg (q - r)]
      have h6 : (b x * f x) ^ 2 ≤ C₁ * (ε * S) * b x ^ 2 := by
        rw [mul_pow, mul_comm]
        exact mul_le_mul_of_nonneg_right (hsup x) (sq_nonneg _)
      have h7 : F x ^ 2 ≤ 3 * a x ^ 2 + 3 * (C₁ * (ε * S)) * b x ^ 2 +
          12 * (z0 ^ 2 + z1 ^ 2 + z2 ^ 2 + z3 ^ 2) := by linarith
      have h8 := mul_le_mul_of_nonneg_left h7 (sq_nonneg h)
      linarith
    have h2 : ∀ i, latMass h (fun x => A i x * ((f (x + solve_stp i) - f x) / h)) ≤
        P ^ 2 * (Real.sqrt C₂ * S) := by
      intro i
      refine (solve_four_mul (hA i) (hgr i)).trans ?_
      rw [mul_pow, hT2]
      gcongr
    have h3 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ (α := Fin 4)) => h2 i
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h3
    have hb0 := solve_mass_nonneg h b
    have h4 : 3 * (C₁ * (ε * S)) * latMass h b ≤ 3 * (C₁ * S) * P ^ 2 := by gcongr
    rw [hS2, hK]
    push_cast at h3
    linarith
  have hfin : S ≤ K + 2 * P := by
    by_contra hcon
    rw [not_le] at hcon
    have hP0 : 0 < P := by linarith
    nlinarith
  calc f x ^ 2 ≤ C₁ * (ε * S) := hsup x
    _ ≤ C₁ * (ε * (K + 2 * P)) := by gcongr
    _ = _ := by ring

/-! ### Centred coordinates -/

private lemma solve_cen_one (n : ZMod N) :
    ((n + 1).valMinAbs = n.valMinAbs + 1 ∨
      ((N : ℤ) - 2 ≤ 2 * |n.valMinAbs| ∧ (N : ℤ) - 2 ≤ 2 * |(n + 1).valMinAbs|)) ∧
    ((n + -1).valMinAbs = n.valMinAbs + -1 ∨
      ((N : ℤ) - 2 ≤ 2 * |n.valMinAbs| ∧ (N : ℤ) - 2 ≤ 2 * |(n + -1).valMinAbs|)) := by
  have hm := (Set.mem_Ioc.mp (ZMod.valMinAbs_mem_Ioc n))
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  constructor
  · by_cases h : (n.valMinAbs + 1) * 2 ≤ N
    · left
      rw [ZMod.valMinAbs_spec]
      refine ⟨by push_cast [ZMod.coe_valMinAbs]; rfl, ?_, ?_⟩ <;> omega
    · right
      have h' : (n + 1).valMinAbs = n.valMinAbs + 1 - N := by
        rw [ZMod.valMinAbs_spec]
        refine ⟨by push_cast [ZMod.coe_valMinAbs]; simp, ?_, ?_⟩ <;> omega
      rw [h']
      constructor
      · have := le_abs_self n.valMinAbs; omega
      · have := neg_abs_le (n.valMinAbs + 1 - (N : ℤ)); omega
  · by_cases h : -(N : ℤ) < (n.valMinAbs + -1) * 2
    · left
      rw [ZMod.valMinAbs_spec]
      refine ⟨by push_cast [ZMod.coe_valMinAbs]; rfl, ?_, ?_⟩ <;> omega
    · right
      have h' : (n + -1).valMinAbs = n.valMinAbs + -1 + N := by
        rw [ZMod.valMinAbs_spec]
        refine ⟨by push_cast [ZMod.coe_valMinAbs]; simp, ?_, ?_⟩ <;> omega
      rw [h']
      constructor
      · have := neg_abs_le n.valMinAbs; omega
      · have := le_abs_self (n.valMinAbs + -1 + (N : ℤ)); omega

/-- A step in centred coordinates; across the seam both sites are far from the centre. -/
private lemma solve_cen (x : Site N) (i : Fin 4) : cen (x + solve_stp i) = cen x + solve_stp i ∨
    ((N : ℤ) - 2 ≤ 2 * (|(cen x).1| + |(cen x).2|) ∧
      (N : ℤ) - 2 ≤ 2 * (|(cen (x + solve_stp i)).1| + |(cen (x + solve_stp i)).2|)) := by
  have h1 := solve_cen_one x.1
  have h2 := solve_cen_one x.2
  have a1 := abs_nonneg x.1.valMinAbs
  have a2 := abs_nonneg x.2.valMinAbs
  have b1 := abs_nonneg (x.1 + 1).valMinAbs
  have b2 := abs_nonneg (x.2 + 1).valMinAbs
  have c1 := abs_nonneg (x.1 + -1).valMinAbs
  have c2 := abs_nonneg (x.2 + -1).valMinAbs
  fin_cases i <;> simp only [solve_stp, Matrix.cons_val, Fin.zero_eta, Fin.mk_one,
    Fin.reduceFinMk, cen, Prod.fst_add, Prod.snd_add, Prod.neg_mk, add_zero, neg_zero,
    Prod.ext_iff, and_true, true_and]
  · rcases h1.1 with h | h
    exacts [Or.inl h, Or.inr (by omega)]
  · rcases h2.1 with h | h
    exacts [Or.inl h, Or.inr (by omega)]
  · rcases h1.2 with h | h
    exacts [Or.inl h, Or.inr (by omega)]
  · rcases h2.2 with h | h
    exacts [Or.inl h, Or.inr (by omega)]

private lemma solve_step_abs (z : ℤ × ℤ) (i : Fin 4) :
    |(|(z + solve_stp i).1| + |(z + solve_stp i).2|) - (|z.1| + |z.2|)| ≤ 1 := by
  fin_cases i <;> simp only [solve_stp, Matrix.cons_val, Fin.zero_eta, Fin.mk_one,
    Fin.reduceFinMk, Prod.fst_add, Prod.snd_add, Prod.neg_mk, add_zero, neg_zero]
  · have := abs_abs_sub_abs_le (z.1 + 1) z.1
    simp only [add_sub_cancel_left, abs_one] at this
    simpa only [add_sub_add_right_eq_sub] using this
  · have := abs_abs_sub_abs_le (z.2 + 1) z.2
    simp only [add_sub_cancel_left, abs_one] at this
    simpa only [add_sub_add_left_eq_sub] using this
  · have := abs_abs_sub_abs_le (z.1 + -1) z.1
    simp only [add_sub_cancel_left, abs_neg, abs_one] at this
    simpa only [add_sub_add_right_eq_sub] using this
  · have := abs_abs_sub_abs_le (z.2 + -1) z.2
    simp only [add_sub_cancel_left, abs_neg, abs_one] at this
    simpa only [add_sub_add_left_eq_sub] using this

/-- A function on the plane lattice that vanishes far from the centre commutes with the steps. -/
private lemma solve_lift {F : ℤ × ℤ → ℝ} {R : ℝ} (hF : ∀ z : ℤ × ℤ, R ≤ |(z.1 : ℝ)| + |(z.2 : ℝ)| →
    F z = 0)
    (hR : 2 * R + 4 ≤ N) (x : Site N) (i : Fin 4) :
    F (cen (x + solve_stp i)) = F (cen x + solve_stp i) := by
  rcases solve_cen x i with h | ⟨h1, h2⟩
  · rw [h]
  · have h3 := (abs_le.1 (solve_step_abs (cen x) i)).1
    have h2' : (N : ℝ) - 2 ≤ 2 * (|((cen (x + solve_stp i)).1 : ℝ)| +
        |((cen (x + solve_stp i)).2 : ℝ)|) := by exact_mod_cast h2
    have h4 : (N : ℤ) - 4 ≤ 2 * (|(cen x + solve_stp i).1| + |(cen x + solve_stp i).2|) := by
      linarith
    have h4' : (N : ℝ) - 4 ≤ 2 * (|((cen x + solve_stp i).1 : ℝ)| +
        |((cen x + solve_stp i).2 : ℝ)|) := by exact_mod_cast h4
    rw [hF _ (by linarith), hF _ (by linarith)]

omit [NeZero N] in
private lemma solve_cen_inj : Function.Injective (cen (N := N)) := by
  intro x y h
  have h1 := congrArg (fun z : ℤ × ℤ => ((z.1 : ZMod N), (z.2 : ZMod N))) h
  simpa only [cen, ZMod.coe_valMinAbs] using h1

private lemma solve_cen_cast {z : ℤ × ℤ} (h1 : 2 * |z.1| < N) (h2 : 2 * |z.2| < N) :
    cen (((z.1 : ZMod N), (z.2 : ZMod N)) : Site N) = z := by
  have a1 := le_abs_self z.1
  have a2 := neg_abs_le z.1
  have b1 := le_abs_self z.2
  have b2 := neg_abs_le z.2
  refine Prod.ext ?_ ?_
  · exact (ZMod.valMinAbs_spec _ _).2 ⟨rfl, by omega, by omega⟩
  · exact (ZMod.valMinAbs_spec _ _).2 ⟨rfl, by omega, by omega⟩

omit [NeZero N] in
private lemma solve_cen_zero : cen (0 : Site N) = 0 := by
  simp [cen]

/-- The number of sites of a rectangle in the diagonal coordinates. -/
private lemma solve_count {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (S : Finset (ℤ × ℤ))
    (hS : ∀ z ∈ S, |(z.1 + z.2 : ℝ)| ≤ a ∧ |(z.1 - z.2 : ℝ)| ≤ b) :
    (S.card : ℝ) ≤ (2 * a + 1) * (2 * b + 1) := by
  classical
  have h1 : ∀ (c : ℝ) (n : ℤ), |(n : ℝ)| ≤ c → n ∈ Finset.Icc (-⌊c⌋) ⌊c⌋ := by
    intro c n hn
    have h := abs_le.1 hn
    rw [Finset.mem_Icc]
    refine ⟨neg_le.1 (Int.le_floor.2 ?_), Int.le_floor.2 h.2⟩
    push_cast; linarith
  have h2 : S.card ≤ (Finset.Icc (-⌊a⌋) ⌊a⌋ ×ˢ Finset.Icc (-⌊b⌋) ⌊b⌋).card := by
    refine Finset.card_le_card_of_injOn (fun z => (z.1 + z.2, z.1 - z.2)) (fun z hz => ?_) ?_
    · have h := hS z hz
      rw [Finset.mem_coe, Finset.mem_product]
      exact ⟨h1 _ _ (by push_cast; exact h.1), h1 _ _ (by push_cast; exact h.2)⟩
    · intro z _ w _ hzw
      simp only [Prod.mk.injEq] at hzw
      exact Prod.ext (by omega) (by omega)
  have h3 : ∀ c : ℝ, 0 ≤ c → ((Finset.Icc (-⌊c⌋) ⌊c⌋).card : ℝ) ≤ 2 * c + 1 := by
    intro c hc
    have h := Int.floor_nonneg.2 hc
    have h' : (((⌊c⌋ + 1 - -⌊c⌋).toNat : ℤ) : ℝ) = 2 * (⌊c⌋ : ℝ) + 1 := by
      rw [Int.toNat_of_nonneg (by omega)]; push_cast; ring
    rw [Int.card_Icc, ← Int.cast_natCast, h']
    linarith [Int.floor_le c]
  calc (S.card : ℝ) ≤ ((Finset.Icc (-⌊a⌋) ⌊a⌋).card : ℝ) * (Finset.Icc (-⌊b⌋) ⌊b⌋).card := by
        rw [← Nat.cast_mul, ← Finset.card_product]; exact_mod_cast h2
    _ ≤ _ := mul_le_mul (h3 a ha) (h3 b hb) (Nat.cast_nonneg _) (by linarith)

/-! ### Cutoffs -/

/-- A smooth step function with bounded first and second differences. -/
private lemma solve_bump : ∃ (S : ℝ → ℝ) (K : ℝ), 1 ≤ K ∧ (∀ s, 0 ≤ S s ∧ S s ≤ 1) ∧
    (∀ s, |s| ≤ 2 / 3 → S s = 1) ∧ (∀ s, 3 / 4 ≤ |s| → S s = 0) ∧
    (∀ s t, |S (s + t) - S s| ≤ K * |t|) ∧ ∀ s t, |S (s + t) + S (s - t) - 2 * S s| ≤ K * t ^ 2 :=
        by
  let B : ContDiffBump (0 : ℝ) := ⟨2 / 3, 3 / 4, by norm_num, by norm_num⟩
  have hB : ContDiff ℝ 2 B := B.contDiff
  have hc : HasCompactSupport B := B.hasCompactSupport
  obtain ⟨K₁, h1⟩ := (hB.of_le (m := 1) (by norm_num)).lipschitzWith_of_hasCompactSupport hc
      (by norm_num)
  have hB' : ContDiff ℝ 1 (deriv B) := by
    have : ContDiff ℝ (1 + 1) B := hB
    exact (contDiff_succ_iff_deriv.1 this).2.2
  obtain ⟨K₂, h2⟩ := hB'.lipschitzWith_of_hasCompactSupport hc.deriv (by norm_num)
  have hd : Differentiable ℝ B := hB.differentiable (by norm_num)
  refine ⟨B, 1 + K₁ + 2 * K₂, by linarith [K₁.property, K₂.property, K₁.coe_nonneg, K₂.coe_nonneg],
    fun s => ⟨B.nonneg, B.le_one⟩, fun s hs => B.one_of_mem_closedBall (by simpa using hs),
    fun s hs => B.zero_of_le_dist (by simpa using hs), fun s t => ?_, fun s t => ?_⟩
  · have h := h1.dist_le_mul (s + t) s
    rw [Real.dist_eq, Real.dist_eq, add_sub_cancel_left] at h
    refine h.trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg t))
    linarith [K₂.coe_nonneg]
  · have hg : ∀ r ∈ Set.Icc (-|t|) |t|, HasDerivWithinAt (fun r => B (s + r) + B (s - r))
        (deriv B (s + r) - deriv B (s - r)) (Set.Icc (-|t|) |t|) r := by
      intro r _
      have a1 : HasDerivAt (fun r => B (s + r)) (deriv B (s + r)) r :=
        (hd (s + r)).hasDerivAt.comp_const_add s r
      have a2 : HasDerivAt (fun r => B (s - r)) (-deriv B (s - r)) r :=
        (hd (s - r)).hasDerivAt.comp_const_sub s r
      have := a1.add a2
      rw [← sub_eq_add_neg] at this
      exact this.hasDerivWithinAt
    have hb : ∀ r ∈ Set.Icc (-|t|) |t|, ‖deriv B (s + r) - deriv B (s - r)‖ ≤ K₂ * (2 * |t|) := by
      intro r hr
      have h := h2.dist_le_mul (s + r) (s - r)
      rw [Real.dist_eq, Real.dist_eq] at h
      refine h.trans (mul_le_mul_of_nonneg_left ?_ K₂.coe_nonneg)
      rw [show s + r - (s - r) = 2 * r by ring, abs_mul, abs_two]
      exact mul_le_mul_of_nonneg_left (abs_le.2 hr) zero_le_two
    have h := (convex_Icc (-|t|) |t|).norm_image_sub_le_of_norm_hasDerivWithin_le hg hb
      (show (0 : ℝ) ∈ _ from ⟨by simp, abs_nonneg t⟩) (show t ∈ _ from ⟨neg_abs_le t,
          le_abs_self t⟩)
    simp only [Real.norm_eq_abs, add_zero, sub_zero] at h
    rw [show B (s + t) + B (s - t) - 2 * B s = B (s + t) + B (s - t) - (B s + B s) by ring]
    refine h.trans ?_
    have : |t| * |t| = t ^ 2 := by rw [← sq, sq_abs]
    have h3 := mul_nonneg K₁.coe_nonneg (sq_nonneg t)
    calc (K₂ : ℝ) * (2 * |t|) * |t| = 2 * K₂ * t ^ 2 := by rw [← this]; ring
      _ ≤ _ := by nlinarith [sq_nonneg t]

/-- The product of two cutoffs in the coordinates `t = h (z₁ + z₂)` and `z = h (z₁ - z₂)`. -/
def solve_cutoff (S : ℝ → ℝ) (h a b : ℝ) (z : ℤ × ℤ) : ℝ :=
  S (h * (z.1 + z.2) / a) * S (h * (z.1 - z.2) / b)

private lemma solve_cut_second {K h s y δ₁ δ₂ : ℝ} (hK : 1 ≤ K) (hh : 0 < h) (hh1 : h ≤ 1) (hs :
    0 ≤ s)
    (hs1 : s ≤ 1) (hy : 0 ≤ y) (hy1 : y ≤ 1) (d1' : |δ₁| ≤ 4 * K * h ^ 2)
    (d2' : |δ₂| ≤ 4 * K * h ^ 2) :
    |2 * (s * δ₂) + 2 * (y * δ₁) + δ₁ * δ₂| ≤ h ^ 2 * (32 * K ^ 2) := by
  have c1 : |s * δ₂| ≤ 4 * K * h ^ 2 := by
    rw [abs_mul, abs_of_nonneg hs]
    exact (mul_le_of_le_one_left (abs_nonneg _) hs1).trans d2'
  have c2 : |y * δ₁| ≤ 4 * K * h ^ 2 := by
    rw [abs_mul, abs_of_nonneg hy]
    exact (mul_le_of_le_one_left (abs_nonneg _) hy1).trans d1'
  have h2 : h ^ 2 * h ^ 2 ≤ h ^ 2 := mul_le_of_le_one_left (sq_nonneg h) (pow_le_one₀ hh.le hh1)
  have c3 : |δ₁ * δ₂| ≤ 16 * (K ^ 2 * h ^ 2) := by
    rw [abs_mul]
    refine (mul_le_mul d1' d2' (abs_nonneg _) (by positivity)).trans ?_
    calc 4 * K * h ^ 2 * (4 * K * h ^ 2) = 16 * (K ^ 2 * (h ^ 2 * h ^ 2)) := by ring
      _ ≤ _ := by gcongr
  have c4 := abs_add_le (2 * (s * δ₂) + 2 * (y * δ₁)) (δ₁ * δ₂)
  have c5 := abs_add_le (2 * (s * δ₂)) (2 * (y * δ₁))
  rw [abs_mul 2, abs_mul 2, abs_two] at c5
  have : K * h ^ 2 ≤ K ^ 2 * h ^ 2 := mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg h)
  linarith

/-- The bounds of the product cutoff. -/
private lemma solve_cut {S : ℝ → ℝ} {K : ℝ} (hK : 1 ≤ K) (h01 : ∀ s, 0 ≤ S s ∧ S s ≤ 1)
    (h1 : ∀ s t, |S (s + t) - S s| ≤ K * |t|)
    (h2 : ∀ s t, |S (s + t) + S (s - t) - 2 * S s| ≤ K * t ^ 2) {h a b : ℝ} (hh : 0 < h)
    (hh1 : h ≤ 1) (ha : 1 / 2 ≤ a) (hb : 1 / 2 ≤ b) (z : ℤ × ℤ) :
    (0 ≤ solve_cutoff S h a b z ∧ solve_cutoff S h a b z ≤ 1) ∧
      (∀ i, |solve_cutoff S h a b (z + solve_stp i) - solve_cutoff S h a b z| ≤ 4 * K * h) ∧
      |(h ^ 2)⁻¹ * ∑ i, (solve_cutoff S h a b z - solve_cutoff S h a b (z + solve_stp i))| ≤
        32 * K ^ 2 := by
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  set t := h * ((z.1 : ℝ) + z.2) / a with ht
  set y := h * ((z.1 : ℝ) - z.2) / b with hy
  set p := h / a with hp
  set q := h / b with hq
  have hp0 : 0 < p := by positivity
  have hq0 : 0 < q := by positivity
  have hp2 : p ≤ 2 * h := by rw [hp, div_le_iff₀ ha0]; nlinarith
  have hq2 : q ≤ 2 * h := by rw [hq, div_le_iff₀ hb0]; nlinarith
  have e0 : solve_cutoff S h a b (z + solve_stp 0) = S (t + p) * S (y + q) := by
    simp only [solve_cutoff, solve_stp, Matrix.cons_val, Prod.fst_add, Prod.snd_add, ht, hy, hp, hq]
    push_cast; ring_nf
  have e1 : solve_cutoff S h a b (z + solve_stp 1) = S (t + p) * S (y - q) := by
    simp only [solve_cutoff, solve_stp, Matrix.cons_val, Prod.fst_add, Prod.snd_add, ht, hy, hp, hq]
    push_cast; ring_nf
  have e2 : solve_cutoff S h a b (z + solve_stp 2) = S (t - p) * S (y - q) := by
    simp only [solve_cutoff, solve_stp, Matrix.cons_val, Prod.fst_add, Prod.snd_add, Prod.neg_mk,
      ht, hy, hp, hq]
    push_cast; ring_nf
  have e3 : solve_cutoff S h a b (z + solve_stp 3) = S (t - p) * S (y + q) := by
    simp only [solve_cutoff, solve_stp, Matrix.cons_val, Prod.fst_add, Prod.snd_add, Prod.neg_mk,
      ht, hy, hp, hq]
    push_cast; ring_nf
  have e : solve_cutoff S h a b z = S t * S y := rfl
  have t1 : |S (t + p) - S t| ≤ 2 * K * h := (h1 t p).trans (by
    rw [abs_of_pos hp0]; nlinarith)
  have t2 : |S (t - p) - S t| ≤ 2 * K * h := by
    have := h1 t (-p)
    rw [abs_neg, abs_of_pos hp0, ← sub_eq_add_neg] at this
    nlinarith
  have y1 : |S (y + q) - S y| ≤ 2 * K * h := (h1 y q).trans (by
    rw [abs_of_pos hq0]; nlinarith)
  have y2 : |S (y - q) - S y| ≤ 2 * K * h := by
    have := h1 y (-q)
    rw [abs_neg, abs_of_pos hq0, ← sub_eq_add_neg] at this
    nlinarith
  have key : ∀ A B : ℝ, 0 ≤ B → B ≤ 1 → |A - S t| ≤ 2 * K * h → |B - S y| ≤ 2 * K * h →
      |A * B - S t * S y| ≤ 4 * K * h := by
    intro A B hB0 hB1 hA hB
    have e : A * B - S t * S y = (A - S t) * B + S t * (B - S y) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg hB0, abs_of_nonneg (h01 t).1]
    have a1 := mul_le_of_le_one_right (abs_nonneg (A - S t)) hB1
    have a2 := mul_le_of_le_one_left (abs_nonneg (B - S y)) (h01 t).2
    linarith
  refine ⟨⟨mul_nonneg (h01 _).1 (h01 _).1, (mul_le_of_le_one_left (h01 _).1 (h01 _).2).trans
      (h01 _).2⟩,
    fun i => ?_, ?_⟩
  · fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    · rw [e0, e]; exact key _ _ (h01 _).1 (h01 _).2 t1 y1
    · rw [e1, e]; exact key _ _ (h01 _).1 (h01 _).2 t1 y2
    · rw [e2, e]; exact key _ _ (h01 _).1 (h01 _).2 t2 y2
    · rw [e3, e]; exact key _ _ (h01 _).1 (h01 _).2 t2 y1
  · rw [Fin.sum_univ_four, e0, e1, e2, e3, e]
    have d1 := h2 t p
    have d2 := h2 y q
    set δ₁ := S (t + p) + S (t - p) - 2 * S t with hδ₁
    set δ₂ := S (y + q) + S (y - q) - 2 * S y with hδ₂
    have hp4 : p ^ 2 ≤ 4 * h ^ 2 := by nlinarith
    have hq4 : q ^ 2 ≤ 4 * h ^ 2 := by nlinarith
    have d1' : |δ₁| ≤ 4 * K * h ^ 2 := d1.trans (by nlinarith)
    have d2' : |δ₂| ≤ 4 * K * h ^ 2 := d2.trans (by nlinarith)
    have hsum : S t * S y - S (t + p) * S (y + q) + (S t * S y - S (t + p) * S (y - q)) +
        (S t * S y - S (t - p) * S (y - q)) + (S t * S y - S (t - p) * S (y + q)) =
        -(2 * (S t * δ₂) + 2 * (S y * δ₁) + δ₁ * δ₂) := by rw [hδ₁, hδ₂]; ring
    rw [hsum, abs_mul, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < (h ^ 2)⁻¹),
      inv_mul_le_iff₀ (by positivity)]
    exact solve_cut_second hK hh hh1 (h01 t).1 (h01 t).2 (h01 y).1 (h01 y).2 d1' d2'

/-- Where the product cutoff is one and where it is zero. -/
private lemma solve_cut_val {S : ℝ → ℝ} (h1 : ∀ s, |s| ≤ 2 / 3 → S s = 1) (h0 : ∀ s, 3 / 4 ≤ |s| →
    S s = 0)
    {h a b : ℝ} (hh : 0 < h) (ha : 0 < a) (hb : 0 < b) (z : ℤ × ℤ) :
    (h * |(z.1 + z.2 : ℝ)| ≤ 2 / 3 * a → h * |(z.1 - z.2 : ℝ)| ≤ 2 / 3 * b →
      solve_cutoff S h a b z = 1) ∧
    (solve_cutoff S h a b z ≠ 0 → h * |(z.1 + z.2 : ℝ)| < 3 / 4 * a ∧
      h * |(z.1 - z.2 : ℝ)| < 3 / 4 * b) := by
  have e : ∀ (r c : ℝ), 0 < c → |h * r / c| = h * |r| / c := fun r c hc => by
    rw [abs_div, abs_mul, abs_of_pos hh, abs_of_pos hc]
  constructor
  · intro k1 k2
    rw [solve_cutoff, h1, h1, one_mul]
    · rw [e _ _ hb, div_le_iff₀ hb]; exact k2
    · rw [e _ _ ha, div_le_iff₀ ha]; exact k1
  · intro hne
    constructor
    · by_contra hcon
      refine hne ?_
      rw [solve_cutoff, h0, zero_mul]
      rw [e _ _ ha, le_div_iff₀ ha]; exact not_lt.1 hcon
    · by_contra hcon
      refine hne ?_
      rw [solve_cutoff, h0 (h * (z.1 - z.2) / b), mul_zero]
      rw [e _ _ hb, le_div_iff₀ hb]; exact not_lt.1 hcon

/-! ### The carrier -/

private lemma solve_theta {h : ℝ} (hh : 0 < h) (hh1 : h ≤ 1) :
    h / 2 ≤ Real.arccos (1 - h ^ 2 / 4) ∧ Real.arccos (1 - h ^ 2 / 4) ≤ 2 * h := by
  set θ := Real.arccos (1 - h ^ 2 / 4) with hθ
  have h0 : 0 ≤ θ := Real.arccos_nonneg _
  have hπ : θ ≤ Real.pi := Real.arccos_le_pi _
  have hc : Real.cos θ = 1 - h ^ 2 / 4 := Real.cos_arccos (by nlinarith) (by nlinarith)
  have hs : Real.sin (θ / 2) ^ 2 = h ^ 2 / 8 := by
    have := Real.cos_two_mul (θ / 2)
    have h2 := Real.sin_sq_add_cos_sq (θ / 2)
    rw [mul_div_cancel₀ θ two_ne_zero, hc] at this
    linarith
  have hs0 : 0 ≤ Real.sin (θ / 2) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  constructor
  · have h1 : Real.sin (θ / 2) ≤ θ / 2 := Real.sin_le (by linarith)
    have h2 := pow_le_pow_left₀ hs0 h1 2
    by_contra hcon
    rw [not_le] at hcon
    nlinarith
  · have h1 := Real.mul_le_sin (x := θ / 2) (by linarith) (by linarith)
    have hp := Real.pi_le_four
    have hp0 := Real.pi_pos
    have h2 : θ / 4 ≤ Real.sin (θ / 2) := by
      refine le_trans ?_ h1
      rw [show 2 / Real.pi * (θ / 2) = θ / Real.pi by ring]
      exact div_le_div_of_nonneg_left h0 hp0 hp
    have h3 := pow_le_pow_left₀ (by linarith) h2 2
    by_contra hcon
    rw [not_le] at hcon
    nlinarith

private lemma solve_carrier_le (h α : ℝ) (n : ℤ) : |carrier h α n| ≤ 1 := Real.abs_cos_le_one _

private lemma solve_carrier_lip {h : ℝ} (α : ℝ) (hh : 0 < h) (hh1 : h ≤ 1) (n m : ℤ) :
    |carrier h α n - carrier h α m| ≤ 2 * (h * |((n - m : ℤ) : ℝ)|) := by
  have h1 := Real.lipschitzWith_cos.dist_le_mul (n * Real.arccos (1 - h ^ 2 / 4) + α)
    (m * Real.arccos (1 - h ^ 2 / 4) + α)
  rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul, add_sub_add_right_eq_sub, ← sub_mul,
    abs_mul, abs_of_nonneg (Real.arccos_nonneg _)] at h1
  refine h1.trans ?_
  have h2 := mul_le_mul_of_nonneg_left (solve_theta hh hh1).2 (abs_nonneg ((n : ℝ) - m))
  push_cast
  linarith

/-- The carrier cannot be small at two points at moderate distance. -/
private lemma solve_carrier_pair (h α : ℝ) (n q : ℤ) :
    Real.sin (q * Real.arccos (1 - h ^ 2 / 4)) ≤ |carrier h α n| + |carrier h α (n + q)| := by
  set θ := Real.arccos (1 - h ^ 2 / 4) with hθ
  set A := (n : ℝ) * θ + α with hA
  set A' := ((n + q : ℤ) : ℝ) * θ + α with hA'
  have e : q * θ = A' - A := by rw [hA, hA']; push_cast; ring
  have e1 : carrier h α n = Real.cos A := rfl
  have e2 : carrier h α (n + q) = Real.cos A' := rfl
  have h1 : |Real.sin A' * Real.cos A| ≤ |Real.cos A| := by
    rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one _)
  have h2 : |Real.cos A' * Real.sin A| ≤ |Real.cos A'| := by
    rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)
  rw [e, e1, e2, Real.sin_sub]
  exact (le_abs_self _).trans ((abs_sub _ _).trans (add_le_add h1 h2))

/-- The equation of the profile. -/
private lemma solve_profile_eq (h α B₀ : ℝ) (z : ℤ × ℤ) (hz : profPhi h α B₀ z ≠ 0) :
    (h ^ 2)⁻¹ * (∑ i, (profPhi h α B₀ z - profPhi h α B₀ (z + solve_stp i))) - profPhi h α B₀ z +
      profV h α B₀ z * profPhi h α B₀ z = 0 := by
  have e1 : z + solve_stp 0 = (z.1 + 1, z.2) := by ext <;> simp [solve_stp]
  have e2 : z + solve_stp 1 = (z.1, z.2 + 1) := by ext <;> simp [solve_stp]
  have e3 : z + solve_stp 2 = (z.1 - 1, z.2) := by ext <;> simp [solve_stp, sub_eq_add_neg]
  have e4 : z + solve_stp 3 = (z.1, z.2 - 1) := by ext <;> simp [solve_stp, sub_eq_add_neg]
  rw [Fin.sum_univ_four, e1, e2, e3, e4, profV, div_mul_cancel₀ _ hz]
  ring

/-! ### The weight on the torus -/

/-- The weight of §45.3 [sub:packet-3] on the periodic square: the logarithm is cut far from the
centre, where the profile is not used. -/
def solve_wght (h α u ε : ℝ) (x : Site N) : ℝ :=
  Real.exp (min (Real.log (profW h α (u ^ (0.4 : ℝ)) (cen x)))
    (max 0 (ε * (6 * Real.sqrt u - h * (|((cen x).1 : ℝ)| + |((cen x).2 : ℝ)|)))))

private lemma solve_diag (z : ℤ × ℤ) (h : ℝ) (hh : 0 < h) {a : ℝ} (h1 : h * |(z.1 + z.2 : ℝ)| ≤ a)
    (h2 : h * |(z.1 - z.2 : ℝ)| ≤ a) : h * (|(z.1 : ℝ)| + |(z.2 : ℝ)|) ≤ a := by
  have : |(z.1 : ℝ)| + |(z.2 : ℝ)| ≤ max |(z.1 + z.2 : ℝ)| |(z.1 - z.2 : ℝ)| := by
    rcases abs_cases (z.1 : ℝ) with ⟨a1, _⟩ | ⟨a1, _⟩ <;>
      rcases abs_cases (z.2 : ℝ) with ⟨a2, _⟩ | ⟨a2, _⟩ <;> rw [a1, a2]
    · exact (le_abs_self _).trans (le_max_left _ _)
    · exact le_trans (by linarith [le_abs_self ((z.1 : ℝ) - z.2)]) (le_max_right _ _)
    · exact le_trans (by linarith [neg_abs_le ((z.1 : ℝ) - z.2)]) (le_max_right _ _)
    · exact le_trans (by linarith [neg_abs_le ((z.1 : ℝ) + z.2)]) (le_max_left _ _)
  refine (mul_le_mul_of_nonneg_left this hh.le).trans ?_
  rw [mul_max_of_nonneg _ _ hh.le]
  exact max_le h1 h2

private lemma solve_weight {ε : ℝ} (hε : 0 < ε) : ∃ h₀ u₀ : ℝ, 0 < h₀ ∧ 1 ≤ u₀ ∧ ∀ (N :
    ℕ) [NeZero N]
    (h α u : ℝ), 0 < h → h ≤ h₀ → u₀ ≤ u → 16 * Real.sqrt u ≤ h * N →
    (∀ n : ℤ, carrier h α n ≠ 0) →
    (∀ x : Site N, 1 ≤ solve_wght h α u ε x) ∧
    (∀ (x : Site N) i, |Real.log (solve_wght h α u ε (x + solve_stp i)) -
      Real.log (solve_wght h α u ε x)| ≤ ε * h) ∧
    (∀ x : Site N, h * |((cen x).1 + (cen x).2 : ℝ)| ≤ 2 * Real.sqrt u →
      h * |((cen x).1 - (cen x).2 : ℝ)| ≤ 2 * Real.sqrt u →
      solve_wght h α u ε x = profW h α (u ^ (0.4 : ℝ)) (cen x)) ∧
    ∀ z : ℤ × ℤ, |profV h α (u ^ (0.4 : ℝ)) z| ≤ ε := by
  obtain ⟨C, B₁, h₁, hC, hB₁, hh₁, HP⟩ := profile_bounds
  obtain ⟨c, C', h₂, hc, hh₂, HS⟩ := stretch_bounds
  have t1 : ∀ᶠ u : ℝ in Filter.atTop, B₁ ≤ u ^ (0.4 : ℝ) :=
    (tendsto_rpow_atTop (by norm_num)).eventually_ge_atTop B₁
  have t2 : ∀ᶠ u : ℝ in Filter.atTop, C * (u ^ (0.4 : ℝ)) ^ (0.01 - 1 / 2 : ℝ) ≤ ε := by
    have h1 := ((tendsto_rpow_neg_atTop (show (0 : ℝ) < 1 / 2 - 0.01 by norm_num)).comp
      (tendsto_rpow_atTop (show (0 : ℝ) < 0.4 by norm_num))).const_mul C
    rw [mul_zero] at h1
    filter_upwards [h1.eventually (eventually_le_nhds hε)] with u hu
    rwa [Function.comp, neg_sub] at hu
  have t3 : ∀ᶠ u : ℝ in Filter.atTop, C * (u ^ (0.4 : ℝ)) ^ (2 * 0.01 - 1 : ℝ) ≤ ε := by
    have h1 := ((tendsto_rpow_neg_atTop (show (0 : ℝ) < 1 - 2 * 0.01 by norm_num)).comp
      (tendsto_rpow_atTop (show (0 : ℝ) < 0.4 by norm_num))).const_mul C
    rw [mul_zero] at h1
    filter_upwards [h1.eventually (eventually_le_nhds hε)] with u hu
    rwa [Function.comp, neg_sub] at hu
  have t4 : ∀ᶠ u : ℝ in Filter.atTop, (7 * u) ^ (0.01 : ℝ) ≤ 4 * ε * Real.sqrt u := by
    have h1 := (tendsto_rpow_atTop (show (0 : ℝ) < 0.49 by norm_num)).const_mul_atTop
      (show 0 < 4 * ε by positivity)
    filter_upwards [h1.eventually_ge_atTop ((7 : ℝ) ^ (0.01 : ℝ)), Filter.eventually_gt_atTop 0]
      with u hu hu0
    rw [Real.mul_rpow (by norm_num) hu0.le, Real.sqrt_eq_rpow,
      show (1 / 2 : ℝ) = 0.49 + 0.01 by norm_num, Real.rpow_add hu0, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hu (by positivity)
  obtain ⟨u₀, hu₀⟩ := Filter.eventually_atTop.1 (t1.and (t2.and (t3.and t4)))
  refine ⟨min 1 (min h₁ h₂), max 1 u₀, by positivity, le_max_left _ _,
    fun N _ h α u hh hh' hu hN hcar => ?_⟩
  have hu1 : 1 ≤ u := (le_max_left _ _).trans hu
  obtain ⟨k1, k2, k3, k4⟩ := hu₀ u ((le_max_right _ _).trans hu)
  have hh1 : h ≤ 1 := hh'.trans (min_le_left _ _)
  have hhP := hh'.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hhS := hh'.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hsu : 1 ≤ Real.sqrt u := Real.one_le_sqrt.2 hu1
  set B := u ^ (0.4 : ℝ) with hB
  have hB1 : 1 ≤ B := hB₁.trans k1
  have hA : ∀ z, B ≤ profA h α B z := fun z => by
    have h1 := (HS h α hh hhS (z.1 + z.2)).1
    unfold profA
    nlinarith [sq_nonneg (h * ((z.1 : ℝ) - z.2))]
  have hlog0 : ∀ z, 0 ≤ Real.log (profW h α B z) := fun z => by
    rw [profW, Real.log_exp, sub_nonneg]
    exact Real.rpow_le_rpow (by linarith) (hA z) (by norm_num)
  have e : ∀ x : Site N, Real.log (solve_wght h α u ε x) = _ := fun x => Real.log_exp _
  refine ⟨fun x => ?_, fun x i => ?_, fun x h1 h2 => ?_, fun z => ?_⟩
  · exact Real.one_le_exp (le_min (hlog0 _) (le_max_left _ _))
  · rw [e, e, ← hB]
    rcases solve_cen x i with hc | ⟨h1, h2⟩
    · rw [hc]
      refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le ?_ ?_)
      · refine ((HP h α B hh hhP k1 hcar (cen x)).1 _ ?_).trans ?_
        · fin_cases i <;> simp [solve_stp]
        · calc C * h * B ^ (0.01 - 1 / 2 : ℝ) = C * B ^ (0.01 - 1 / 2 : ℝ) * h := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_right k2 hh.le
      · rw [max_comm 0, max_comm 0]
        refine (abs_max_sub_max_le_abs _ _ _).trans ?_
        have h3 := solve_step_abs (cen x) i
        have h3' : |(|((cen x + solve_stp i).1 : ℝ)| + |((cen x + solve_stp i).2 : ℝ)|) -
            (|((cen x).1 : ℝ)| + |((cen x).2 : ℝ)|)| ≤ 1 := by exact_mod_cast h3
        rw [← mul_sub, abs_mul, abs_of_pos hε, sub_sub_sub_cancel_left, ← mul_sub, abs_mul,
          abs_of_pos hh, abs_sub_comm]
        exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hh.le h3') hε.le
    · have key : ∀ y : Site N, (N : ℤ) - 2 ≤ 2 * (|(cen y).1| + |(cen y).2|) →
          max 0 (ε * (6 * Real.sqrt u - h * (|((cen y).1 : ℝ)| + |((cen y).2 : ℝ)|))) = 0 := by
        intro y hy
        have hy' : (N : ℝ) - 2 ≤ 2 * (|((cen y).1 : ℝ)| + |((cen y).2 : ℝ)|) := by exact_mod_cast hy
        have h3 := mul_le_mul_of_nonneg_left hy' hh.le
        exact max_eq_left (mul_nonpos_of_nonneg_of_nonpos hε.le (by linarith))
      rw [key _ h1, key _ h2, min_eq_right (hlog0 _), min_eq_right (hlog0 _), sub_zero, abs_zero]
      positivity
  · have h3 := solve_diag (cen x) h hh h1 h2
    rw [solve_wght, min_eq_left, Real.exp_log (show 0 < profW h α B (cen x) from Real.exp_pos _)]
    refine le_trans ?_ (le_max_right _ _)
    have h4 : 4 * ε * Real.sqrt u ≤
        ε * (6 * Real.sqrt u - h * (|((cen x).1 : ℝ)| + |((cen x).2 : ℝ)|)) := by
      calc 4 * ε * Real.sqrt u = ε * (4 * Real.sqrt u) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) hε.le
    refine le_trans ?_ h4
    refine le_trans ?_ k4
    rw [profW, Real.log_exp, ← hB]
    have h5 : profA h α B (cen x) ≤ 7 * u := by
      have h6 := (HS h α hh hhS ((cen x).1 + (cen x).2)).2.1
      push_cast at h6
      have h7 : B ≤ u := by
        rw [hB]; exact (Real.rpow_le_rpow_of_exponent_le hu1 (by norm_num)).trans_eq
            (Real.rpow_one u)
      have h8 : Real.sqrt u ≤ u := Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
      have h9 : (h * (((cen x).1 : ℝ) - (cen x).2)) ^ 2 ≤ 4 * u := by
        have := pow_le_pow_left₀ (by positivity) h2 2
        have e4 : (2 * Real.sqrt u) ^ 2 = 4 * u := by
          rw [mul_pow, Real.sq_sqrt (by linarith)]; norm_num
        rwa [mul_pow, sq_abs, ← mul_pow, e4] at this
      unfold profA
      linarith
    have h6 := Real.rpow_le_rpow (by linarith [hA (cen x)]) h5 (show (0 : ℝ) ≤ 0.01 by norm_num)
    have h7 : 0 ≤ B ^ (0.01 : ℝ) := by positivity
    linarith
  · refine ((HP h α B hh hhP k1 hcar z).2).trans (le_trans ?_ k3)
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by linarith) (hA z)
      (by norm_num)) hC.le

/-! ### The cut carrier -/

/-- The carrier cut off far from the rectangle, §45.3 [sub:packet-3]. -/
def solve_cutCarrier (S : ℝ → ℝ) (h α u : ℝ) (z : ℤ × ℤ) : ℝ :=
  carrier h α (z.1 + z.2) * solve_cutoff S h (4 * Real.sqrt u) (4 * Real.sqrt (Real.sqrt u)) z

private lemma solve_quarter {u : ℝ} (hu : 0 ≤ u) :
    Real.sqrt u * Real.sqrt (Real.sqrt u) = u ^ (0.75 : ℝ) := by
  rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hu, ← Real.rpow_add' hu (by norm_num)]
  norm_num

private lemma solve_step_diag (z : ℤ × ℤ) (i : Fin 4) :
    |((z + solve_stp i).1 + (z + solve_stp i).2 : ℝ) - (z.1 + z.2)| ≤ 1 ∧
      |((z + solve_stp i).1 - (z + solve_stp i).2 : ℝ) - (z.1 - z.2)| ≤ 1 ∧
      (z + solve_stp i).1 + (z + solve_stp i).2 - (z.1 + z.2) ∈ ({1, -1} : Set ℤ) := by
  fin_cases i <;> refine ⟨?_, ?_, ?_⟩ <;>
    simp only [solve_stp, Matrix.cons_val, Fin.zero_eta, Fin.mk_one,
    Fin.reduceFinMk, Prod.fst_add, Prod.snd_add, Prod.neg_mk, add_zero, neg_zero,
    Set.mem_insert_iff, Set.mem_singleton_iff] <;> push_cast <;>
    first | omega | (rw [abs_le]; constructor <;> linarith)

private lemma solve_carrier {S : ℝ → ℝ} {K : ℝ} (hK : 1 ≤ K) (h01 : ∀ s, 0 ≤ S s ∧ S s ≤ 1)
    (hS1 : ∀ s, |s| ≤ 2 / 3 → S s = 1) (hS0 : ∀ s, 3 / 4 ≤ |s| → S s = 0)
    (h1 : ∀ s t, |S (s + t) - S s| ≤ K * |t|)
    (h2 : ∀ s t, |S (s + t) + S (s - t) - 2 * S s| ≤ K * t ^ 2) {h u : ℝ} (α : ℝ) (hh : 0 < h)
    (hh1 : h ≤ 1) (hu : 1 ≤ u) (hN : 16 * Real.sqrt u ≤ h * N) :
    (∀ z, |solve_cutCarrier S h α u z| ≤ 1) ∧
    (∀ (x : Site N) i, solve_cutCarrier S h α u (cen (x + solve_stp i)) =
      solve_cutCarrier S h α u (cen x + solve_stp i)) ∧
    (∀ z : ℤ × ℤ, h * |(z.1 + z.2 : ℝ)| ≤ 2 * Real.sqrt u →
      h * |(z.1 - z.2 : ℝ)| ≤ 2 * Real.sqrt (Real.sqrt u) →
      solve_cutCarrier S h α u z = carrier h α (z.1 + z.2)) ∧
    (∀ z i, |solve_cutCarrier S h α u (z + solve_stp i) - solve_cutCarrier S h α u z| ≤ 6 * K * h) ∧
    latH1 h (fun x : Site N => solve_cutCarrier S h α u (cen x)) ≤
      9000 * K ^ 2 * u ^ (0.75 : ℝ) := by
  classical
  have hsu : 1 ≤ Real.sqrt u := Real.one_le_sqrt.2 hu
  have hssu : 1 ≤ Real.sqrt (Real.sqrt u) := Real.one_le_sqrt.2 hsu
  have hssu' : Real.sqrt (Real.sqrt u) ≤ Real.sqrt u :=
    Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
  have hcut := fun z => solve_cut hK h01 h1 h2 hh hh1 (a := 4 * Real.sqrt u)
    (b := 4 * Real.sqrt (Real.sqrt u)) (by linarith) (by linarith) z
  have hval := fun z => solve_cut_val hS1 hS0 hh (a := 4 * Real.sqrt u)
    (b := 4 * Real.sqrt (Real.sqrt u)) (by linarith) (by linarith) z
  have hb : ∀ z, |solve_cutCarrier S h α u z| ≤ 1 := fun z => by
    rw [solve_cutCarrier, abs_mul, abs_of_nonneg (hcut z).1.1]
    exact (mul_le_of_le_one_left (hcut z).1.1 (solve_carrier_le _ _ _)).trans (hcut z).1.2
  have hzero : ∀ z : ℤ × ℤ, solve_cutCarrier S h α u z ≠ 0 →
      h * |(z.1 + z.2 : ℝ)| ≤ 3 * Real.sqrt u ∧
      h * |(z.1 - z.2 : ℝ)| ≤ 3 * Real.sqrt (Real.sqrt u) := fun z hz => by
    have h3 := (hval z).2 (right_ne_zero_of_mul hz)
    exact ⟨by linarith [h3.1], by linarith [h3.2]⟩
  have hlift : ∀ (x : Site N) i, solve_cutCarrier S h α u (cen (x + solve_stp i)) =
      solve_cutCarrier S h α u (cen x + solve_stp i) := by
    refine solve_lift (R := 4 * Real.sqrt u / h) (fun z hz => ?_) ?_
    · by_contra hne
      obtain ⟨k1, k2⟩ := hzero z hne
      have := solve_diag z h hh k1 (k2.trans (by linarith))
      rw [div_le_iff₀ hh] at hz
      linarith
    · have e : 2 * (4 * Real.sqrt u / h) + 4 = (8 * Real.sqrt u + 4 * h) / h := by
        field_simp; ring
      rw [e, div_le_iff₀ hh]
      linarith
  have hlip : ∀ z i, |solve_cutCarrier S h α u (z + solve_stp i) - solve_cutCarrier S h α u z| ≤
      6 * K * h := by
    intro z i
    have e : solve_cutCarrier S h α u (z + solve_stp i) - solve_cutCarrier S h α u z =
        (carrier h α ((z + solve_stp i).1 + (z + solve_stp i).2) - carrier h α (z.1 + z.2)) *
          solve_cutoff S h (4 * Real.sqrt u) (4 * Real.sqrt (Real.sqrt u)) (z + solve_stp i) +
        carrier h α (z.1 + z.2) *
          (solve_cutoff S h (4 * Real.sqrt u) (4 * Real.sqrt (Real.sqrt u)) (z + solve_stp i) -
            solve_cutoff S h (4 * Real.sqrt u) (4 * Real.sqrt (Real.sqrt u)) z) := by
      simp only [solve_cutCarrier]; ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (hcut (z + solve_stp i)).1.1]
    have a1 := mul_le_of_le_one_right (abs_nonneg (carrier h α ((z + solve_stp i).1 +
      (z + solve_stp i).2) - carrier h α (z.1 + z.2))) (hcut (z + solve_stp i)).1.2
    have a2 := mul_le_of_le_one_left (abs_nonneg
      (solve_cutoff S h (4 * Real.sqrt u) (4 * Real.sqrt (Real.sqrt u)) (z + solve_stp i) -
            solve_cutoff S h (4 * Real.sqrt u) (4 * Real.sqrt (Real.sqrt u)) z))
      (solve_carrier_le h α (z.1 + z.2))
    have a3 := (hcut z).2.1 i
    have a4 := solve_carrier_lip α hh hh1 ((z + solve_stp i).1 + (z + solve_stp i).2)
      (z.1 + z.2)
    have a5 : |(((z + solve_stp i).1 + (z + solve_stp i).2 - (z.1 + z.2) : ℤ) : ℝ)| = 1 := by
      rcases (solve_step_diag z i).2.2 with h5 | h5 <;> rw [h5] <;> simp
    rw [a5, mul_one] at a4
    nlinarith
  refine ⟨hb, hlift, fun z k1 k2 => ?_, hlip, ?_⟩
  · rw [solve_cutCarrier, (hval z).1 (by linarith) (by linarith), mul_one]
  · set T : Finset (Site N) := Finset.univ.filter fun x =>
      h * |((cen x).1 + (cen x).2 : ℝ)| ≤ 4 * Real.sqrt u ∧
        h * |((cen x).1 - (cen x).2 : ℝ)| ≤ 4 * Real.sqrt (Real.sqrt u) with hT
    have hcard : h ^ 2 * (T.card : ℝ) ≤ 81 * u ^ (0.75 : ℝ) := by
      have h3 := solve_count (a := 4 * Real.sqrt u / h) (b := 4 * Real.sqrt (Real.sqrt u) / h)
        (by positivity) (by positivity) (T.image cen) (fun z hz => by
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hz
          have h4 := (Finset.mem_filter.1 hx).2
          rw [le_div_iff₀ hh, le_div_iff₀ hh]
          exact ⟨by linarith [h4.1], by linarith [h4.2]⟩)
      rw [Finset.card_image_of_injective _ solve_cen_inj] at h3
      have h4 : ∀ a : ℝ, 1 ≤ a → 2 * (4 * a / h) + 1 ≤ 9 * a / h := fun a ha => by
        rw [le_div_iff₀ hh]
        have : (2 * (4 * a / h) + 1) * h = 8 * a + h := by field_simp; ring
        rw [this]; linarith
      have h5 := h3.trans (mul_le_mul (h4 _ hsu) (h4 _ hssu) (by positivity) (by positivity))
      calc h ^ 2 * (T.card : ℝ) ≤ h ^ 2 * (9 * Real.sqrt u / h * (9 * Real.sqrt (Real.sqrt u) / h))
          :=
            mul_le_mul_of_nonneg_left h5 (sq_nonneg h)
        _ = 81 * (Real.sqrt u * Real.sqrt (Real.sqrt u)) := by field_simp; ring
        _ = _ := by rw [solve_quarter (by linarith)]
    have hsum : ∀ g : Site N → ℝ, (∀ x, g x ≤ (6 * K) ^ 2 * h ^ 2) → (∀ x ∉ T, g x = 0) →
        ∑ x, g x ≤ (6 * K) ^ 2 * (81 * u ^ (0.75 : ℝ)) := by
      intro g hg hg0
      rw [← Finset.sum_subset (Finset.subset_univ T) fun x _ hx => hg0 x hx]
      refine (Finset.sum_le_sum fun x _ => hg x).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      calc (T.card : ℝ) * ((6 * K) ^ 2 * h ^ 2) = (6 * K) ^ 2 * (h ^ 2 * T.card) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hcard (sq_nonneg _)
    have hmass : latMass h (fun x : Site N => solve_cutCarrier S h α u (cen x)) ≤
        (6 * K) ^ 2 * (81 * u ^ (0.75 : ℝ)) := by
      rw [latMass, Finset.mul_sum]
      refine hsum _ (fun x => ?_) (fun x hx => ?_)
      · have h3 : solve_cutCarrier S h α u (cen x) ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one _).2 (hb _)
        have h4 : 1 ≤ (6 * K) ^ 2 := one_le_pow₀ (by linarith)
        nlinarith [sq_nonneg h]
      · have : solve_cutCarrier S h α u (cen x) = 0 := by
          by_contra hne
          obtain ⟨k1, k2⟩ := hzero _ hne
          exact hx (Finset.mem_filter.2 ⟨Finset.mem_univ _, k1.trans (by linarith),
            k2.trans (by linarith)⟩)
        rw [this]; ring
    have hgrad : ∀ i, ∑ x : Site N, (solve_cutCarrier S h α u (cen (x + solve_stp i)) -
        solve_cutCarrier S h α u (cen x)) ^ 2 ≤ (6 * K) ^ 2 * (81 * u ^ (0.75 : ℝ)) := by
      intro i
      refine hsum _ (fun x => ?_) (fun x hx => ?_)
      · rw [hlift]
        rw [← sq_abs, ← mul_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (hlip (cen x) i) 2
      · have hno := fun hc => hx (Finset.mem_filter.2 ⟨Finset.mem_univ x, hc⟩)
        have e1 : solve_cutCarrier S h α u (cen x) = 0 := by
          by_contra hne
          obtain ⟨k1, k2⟩ := hzero _ hne
          exact hno ⟨k1.trans (by linarith), k2.trans (by linarith)⟩
        have e2 : solve_cutCarrier S h α u (cen x + solve_stp i) = 0 := by
          by_contra hne
          obtain ⟨k1, k2⟩ := hzero _ hne
          obtain ⟨s1, s2, -⟩ := solve_step_diag (cen x) i
          have b1 : |((cen x).1 + (cen x).2 : ℝ)| ≤
              |((cen x + solve_stp i).1 + (cen x + solve_stp i).2 : ℝ)| + 1 := by
            have := abs_sub_abs_le_abs_sub ((cen x).1 + (cen x).2 : ℝ)
              ((cen x + solve_stp i).1 + (cen x + solve_stp i).2 : ℝ)
            linarith [(abs_sub_comm _ _).trans_le s1]
          have b2 : |((cen x).1 - (cen x).2 : ℝ)| ≤
              |((cen x + solve_stp i).1 - (cen x + solve_stp i).2 : ℝ)| + 1 := by
            have := abs_sub_abs_le_abs_sub ((cen x).1 - (cen x).2 : ℝ)
              ((cen x + solve_stp i).1 - (cen x + solve_stp i).2 : ℝ)
            linarith [(abs_sub_comm _ _).trans_le s2]
          have c1 := mul_le_mul_of_nonneg_left b1 hh.le
          have c2 := mul_le_mul_of_nonneg_left b2 hh.le
          exact hno ⟨by linarith, by linarith⟩
        rw [hlift, e1, e2]; ring
    have g0 := hgrad 0
    have g1 := hgrad 1
    have e : latGrad (fun x : Site N => solve_cutCarrier S h α u (cen x)) =
        (∑ x : Site N, (solve_cutCarrier S h α u (cen (x + solve_stp 0)) -
          solve_cutCarrier S h α u (cen x)) ^ 2) +
        ∑ x : Site N, (solve_cutCarrier S h α u (cen (x + solve_stp 1)) -
          solve_cutCarrier S h α u (cen x)) ^ 2 := by
      rw [← Finset.sum_add_distrib]; rfl
    rw [latH1, e]
    have : 0 ≤ K ^ 2 * u ^ (0.75 : ℝ) := by positivity
    nlinarith

/-! ### The boxes and the control profiles -/

/-- A profile of one variable: one on `|z| ≤ ρ`, zero for `|z| ≥ 2ρ`, with slope `1/ρ`. -/
def solve_tentFn (ρ : ℕ) (z : ℤ) : ℝ := max 0 (min 1 (2 - |(z : ℝ)| / ρ))

private lemma solve_tent {ρ : ℕ} (hρ : 0 < ρ) (z : ℤ) :
    (0 ≤ solve_tentFn ρ z ∧ solve_tentFn ρ z ≤ 1) ∧
    (|z| ≤ ρ → solve_tentFn ρ z = 1) ∧ (solve_tentFn ρ z ≠ 0 → |z| < 2 * ρ) ∧
      |solve_tentFn ρ (z + 1) - solve_tentFn ρ z| ≤ 1 / ρ := by
  have hk : (0 : ℝ) < ρ := Nat.cast_pos.2 hρ
  refine ⟨⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩, fun hz => ?_, fun hz => ?_, ?_⟩
  · have h1 : |(z : ℝ)| / ρ ≤ 1 := by
      rw [div_le_one hk]
      exact_mod_cast hz
    rw [solve_tentFn, min_eq_left (by linarith), max_eq_right zero_le_one]
  · by_contra hcon
    rw [not_lt] at hcon
    have h1 : 2 ≤ |(z : ℝ)| / ρ := by
      rw [le_div_iff₀ hk]
      exact_mod_cast hcon
    exact hz (max_eq_left ((min_le_right _ _).trans (by linarith)))
  · unfold solve_tentFn
    rw [max_comm 0, max_comm 0]
    refine (abs_max_sub_max_le_abs _ _ _).trans ((abs_min_sub_min_le_max _ _ _ _).trans ?_)
    rw [sub_self, abs_zero, max_eq_right (abs_nonneg _), sub_sub_sub_cancel_left, ← sub_div,
      abs_div, abs_of_pos hk]
    refine div_le_div_of_nonneg_right ?_ hk.le
    rw [abs_sub_comm]
    refine (abs_abs_sub_abs_le _ _).trans ?_
    push_cast
    rw [add_sub_cancel_left, abs_one]

/-- The centre of the disk of a box, away from the zeros of the carrier. -/
private lemma solve_centre {h ℓ : ℝ} (α : ℝ) (hh : 0 < h) (hℓ : ℓ ≤ 1) (hhℓ : h ≤ ℓ / 2048)
    {s ρ : ℕ} (hs1 : ℓ ≤ h * s) (hs2 : h * s ≤ 2 * ℓ) (hρ : 2 * ρ ≤ s / 4) (c : ℤ × ℤ) :
    ∃ m : ℤ × ℤ, c.1 + 2 * ρ ≤ m.1 ∧ m.1 + 2 * ρ ≤ c.1 + s ∧ c.2 + 2 * ρ ≤ m.2 ∧
      m.2 + 2 * ρ ≤ c.2 + s ∧ ℓ / 64 ≤ |carrier h α (m.1 + m.2)| := by
  have hℓ0 : 0 < ℓ := by linarith
  have hh1 : h ≤ 1 := by linarith
  obtain ⟨t1, t2⟩ := solve_theta hh hh1
  set θ := Real.arccos (1 - h ^ 2 / 4) with hθ
  set q : ℕ := s / 4 with hq
  have q1 : (s : ℝ) ≤ 4 * q + 3 := by
    have : s ≤ 4 * q + 3 := by omega
    exact_mod_cast this
  have q2 : 4 * (q : ℝ) ≤ s := by
    have : 4 * q ≤ s := by omega
    exact_mod_cast this
  have a1 : ℓ / 16 ≤ q * θ := by
    have h1 := mul_le_mul_of_nonneg_left q1 hh.le
    have h2 := mul_le_mul_of_nonneg_left t1 (Nat.cast_nonneg (α := ℝ) q)
    linarith
  have a2 : q * θ ≤ 1 := by
    have h1 := mul_le_mul_of_nonneg_left q2 hh.le
    have h2 := mul_le_mul_of_nonneg_left t2 (Nat.cast_nonneg (α := ℝ) q)
    linarith
  have a3 : ℓ / 32 ≤ Real.sin (q * θ) := by
    have h1 := (Real.sin_gt_sub_cube (x := q * θ) (by linarith)).le
    set y := q * θ
    have : y ^ 3 ≤ y := by
      have : y ^ 2 ≤ 1 := by nlinarith
      nlinarith
    linarith
  have h1 := solve_carrier_pair h α ((c.1 + q) + (c.2 + 2 * q)) q
  rw [← hθ, Int.cast_natCast] at h1
  by_cases h2 : ℓ / 64 ≤ |carrier h α ((c.1 + q) + (c.2 + 2 * q))|
  · exact ⟨(c.1 + q, c.2 + 2 * q), by simp only; omega, by simp only; omega, by simp only; omega,
      by simp only; omega, h2⟩
  · refine ⟨(c.1 + 2 * q, c.2 + 2 * q), by simp only; omega, by simp only; omega,
      by simp only; omega, by simp only; omega, ?_⟩
    simp only
    rw [show c.1 + 2 * (q : ℤ) + (c.2 + 2 * q) = c.1 + q + (c.2 + 2 * q) + q by ring]
    linarith

private lemma solve_box_mem {s : ℕ} {c : ℤ × ℤ}
    (hc : ∀ z : ℤ × ℤ, c.1 ≤ z.1 → z.1 < c.1 + s → c.2 ≤ z.2 → z.2 < c.2 + s →
      2 * |z.1| < N ∧ 2 * |z.2| < N) (x : Site N) :
    x ∈ latBox (((c.1 : ZMod N), (c.2 : ZMod N)) : Site N) s s ↔
      c.1 ≤ (cen x).1 ∧ (cen x).1 < c.1 + s ∧ c.2 ≤ (cen x).2 ∧ (cen x).2 < c.2 + s := by
  simp only [latBox, Finset.mem_image, Finset.mem_product, Finset.mem_range]
  constructor
  · rintro ⟨i, ⟨h1, h2⟩, rfl⟩
    have h3 := hc (c.1 + i.1, c.2 + i.2) (by simp only; omega) (by simp only; omega)
      (by simp only; omega) (by simp only; omega)
    have h4 := solve_cen_cast (N := N) h3.1 h3.2
    push_cast at h4
    rw [h4]
    exact ⟨by simp only; omega, by simp only; omega, by simp only; omega, by simp only; omega⟩
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨(((cen x).1 - c.1).toNat, ((cen x).2 - c.2).toNat), ⟨by simp only; omega,
      by simp only; omega⟩, ?_⟩
    have key : ∀ (y : ZMod N) (d : ℤ), d ≤ y.valMinAbs →
        (d : ZMod N) + ((y.valMinAbs - d).toNat : ZMod N) = y := by
      intro y d hd
      have h5 : (((y.valMinAbs - d).toNat : ℤ) : ZMod N) = ((y.valMinAbs - d : ℤ) : ZMod N) := by
        rw [Int.toNat_of_nonneg (by omega)]
      rw [Int.cast_natCast] at h5
      rw [h5, Int.cast_sub, ZMod.coe_valMinAbs]
      ring
    exact Prod.ext (key x.1 c.1 h1) (key x.2 c.2 h3)

/-- The boxes of §45.3 [sub:packet-3] with their profiles, supported where the carrier is not
small. -/
private lemma solve_boxes {h ℓ u : ℝ} (α : ℝ) (hh : 0 < h) (hℓ : 0 < ℓ) (hℓ1 : ℓ ≤ 1) (hhℓ : h ≤
    ℓ / 2048)
    (hu : 1 ≤ u) (hN : 16 * Real.sqrt u ≤ h * N) :
    ∃ (J : ℕ) (D : Finset (Site N)) (a : Fin J → Site N) (s : ℕ) (χ : Fin J → Site N → ℝ),
      ControlSystem h ℓ (4096 ^ 2) D a (fun _ => s) (fun _ => s) χ ∧
      (J : ℝ) ≤ 9 / ℓ ^ 2 * u ^ (0.75 : ℝ) ∧
      (∀ x : Site N, h * |((cen x).1 + (cen x).2 : ℝ)| ≤ Real.sqrt u - 4 →
        h * |((cen x).1 - (cen x).2 : ℝ)| ≤ Real.sqrt (Real.sqrt u) - 4 → x ∈ D) ∧
      (∀ x ∈ D, h * |((cen x).1 + (cen x).2 : ℝ)| ≤ Real.sqrt u + 4 ∧
        h * |((cen x).1 - (cen x).2 : ℝ)| ≤ Real.sqrt (Real.sqrt u) + 4) ∧
      (∀ j x, χ j x ≠ 0 → ℓ / 128 ≤ |carrier h α ((cen x).1 + (cen x).2)|) ∧
      ∀ j, (ℓ / (4096 * h)) ^ 2 ≤ ((Finset.univ.filter fun x => χ j x = 1).card : ℝ) := by
  classical
  have hh1 : h ≤ 1 := by linarith
  have hsu : 1 ≤ Real.sqrt u := Real.one_le_sqrt.2 hu
  have hssu : 1 ≤ Real.sqrt (Real.sqrt u) := Real.one_le_sqrt.2 hsu
  have hssu' : Real.sqrt (Real.sqrt u) ≤ Real.sqrt u :=
    Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
  set s : ℕ := ⌈ℓ / h⌉₊ with hs
  have hs1 : ℓ ≤ h * s := by
    have := Nat.le_ceil (ℓ / h)
    rw [div_le_iff₀ hh] at this
    linarith
  have hs2 : h * s ≤ 2 * ℓ := by
    have := (Nat.ceil_lt_add_one (show 0 ≤ ℓ / h by positivity)).le
    have h2 := mul_le_mul_of_nonneg_left this hh.le
    rw [mul_add, mul_div_cancel₀ _ hh.ne'] at h2
    linarith
  have hs3 : 2048 ≤ s := by
    have h1 : h * 2048 ≤ h * s := by linarith
    exact_mod_cast le_of_mul_le_mul_left h1 hh
  have hs0 : (0 : ℝ) < s := by
    have : 0 < s := by omega
    exact_mod_cast this
  have hhs : 0 < h * s := by positivity
  set ρ : ℕ := s / 4096 + 1 with hρ
  have hρ0 : 0 < ρ := by omega
  have hρ1 : (s : ℝ) ≤ 4096 * ρ := by
    have : s ≤ 4096 * ρ := by omega
    exact_mod_cast this
  have hρ2 : h * ρ ≤ ℓ / 1024 := by
    have h1 : 4096 * (ρ : ℝ) ≤ s + 4096 := by
      have : 4096 * ρ ≤ s + 4096 := by omega
      exact_mod_cast this
    have h2 := mul_le_mul_of_nonneg_left h1 hh.le
    linarith
  have hρ3 : 2 * ρ ≤ s / 4 := by omega
  have hρ' : (0 : ℝ) < ρ := Nat.cast_pos.2 hρ0
  set I : Finset (ℤ × ℤ) := (Finset.Icc (-(N : ℤ)) N ×ˢ Finset.Icc (-(N : ℤ)) N).filter fun p =>
    h * s * |(p.1 + p.2 : ℝ)| ≤ Real.sqrt u ∧
      h * s * |(p.1 - p.2 : ℝ)| ≤ Real.sqrt (Real.sqrt u) with hI
  have hImem : ∀ p : ℤ × ℤ, p ∈ I ↔ (h * s * |(p.1 + p.2 : ℝ)| ≤ Real.sqrt u ∧
      h * s * |(p.1 - p.2 : ℝ)| ≤ Real.sqrt (Real.sqrt u)) := by
    intro p
    rw [hI, Finset.mem_filter, and_iff_right_iff_imp]
    rintro ⟨h1, h2⟩
    have h3 := solve_diag p (h * s) hhs h1 (h2.trans hssu')
    have h4 : h * (|(p.1 : ℝ)| + |(p.2 : ℝ)|) ≤ h * N := by
      refine le_trans ?_ (h3.trans (by linarith))
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      exact le_mul_of_one_le_right hh.le (by exact_mod_cast (by omega : 1 ≤ s))
    have h5 := le_of_mul_le_mul_left h4 hh
    have h6 : |p.1| + |p.2| ≤ N := by exact_mod_cast h5
    have a1 := abs_nonneg p.1
    have a2 := abs_nonneg p.2
    rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
    exact ⟨abs_le.1 (by omega), abs_le.1 (by omega)⟩
  -- coordinates inside a box
  have hbox : ∀ p : ℤ × ℤ, ∀ z : ℤ × ℤ, (s : ℤ) * p.1 ≤ z.1 → z.1 < s * p.1 + s → s * p.2 ≤ z.2 →
      z.2 < s * p.2 + s →
      |h * (z.1 + z.2 : ℝ) - h * s * (p.1 + p.2 : ℝ)| ≤ 4 ∧
        |h * (z.1 - z.2 : ℝ) - h * s * (p.1 - p.2 : ℝ)| ≤ 4 := by
    intro p z h1 h2 h3 h4
    have h1' : (s : ℝ) * p.1 ≤ z.1 := by exact_mod_cast h1
    have h2' : (z.1 : ℝ) ≤ s * p.1 + s := by exact_mod_cast h2.le
    have h3' : (s : ℝ) * p.2 ≤ z.2 := by exact_mod_cast h3
    have h4' : (z.2 : ℝ) ≤ s * p.2 + s := by exact_mod_cast h4.le
    have k1 := mul_le_mul_of_nonneg_left h1' hh.le
    have k2 := mul_le_mul_of_nonneg_left h2' hh.le
    have k3 := mul_le_mul_of_nonneg_left h3' hh.le
    have k4 := mul_le_mul_of_nonneg_left h4' hh.le
    rw [abs_le, abs_le]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  have hboxI : ∀ p ∈ I, ∀ z : ℤ × ℤ, (s : ℤ) * p.1 ≤ z.1 → z.1 < s * p.1 + s → s * p.2 ≤ z.2 →
      z.2 < s * p.2 + s → h * |(z.1 + z.2 : ℝ)| ≤ Real.sqrt u + 4 ∧
        h * |(z.1 - z.2 : ℝ)| ≤ Real.sqrt (Real.sqrt u) + 4 := by
    intro p hp z h1 h2 h3 h4
    obtain ⟨b1, b2⟩ := hbox p z h1 h2 h3 h4
    obtain ⟨p1, p2⟩ := (hImem p).1 hp
    have e : ∀ r : ℝ, h * |r| = |h * r| := fun r => by rw [abs_mul, abs_of_pos hh]
    have e' : ∀ r : ℝ, h * s * |r| = |h * s * r| := fun r => by rw [abs_mul, abs_of_pos hhs]
    rw [e'] at p1 p2
    rw [e, e]
    have c1 := abs_sub_abs_le_abs_sub (h * (z.1 + z.2 : ℝ)) (h * s * (p.1 + p.2 : ℝ))
    have c2 := abs_sub_abs_le_abs_sub (h * (z.1 - z.2 : ℝ)) (h * s * (p.1 - p.2 : ℝ))
    constructor <;> linarith
  have hfit : ∀ p ∈ I, ∀ z : ℤ × ℤ, (s : ℤ) * p.1 ≤ z.1 → z.1 < s * p.1 + s → s * p.2 ≤ z.2 →
      z.2 < s * p.2 + s → 2 * |z.1| < N ∧ 2 * |z.2| < N := by
    intro p hp z h1 h2 h3 h4
    obtain ⟨b1, b2⟩ := hboxI p hp z h1 h2 h3 h4
    have h5 := solve_diag z h hh (a := 5 * Real.sqrt u) (by linarith) (by linarith)
    have h6 : h * (2 * (|(z.1 : ℝ)| + |(z.2 : ℝ)|)) < h * N := by linarith
    have h7 := lt_of_mul_lt_mul_left h6 hh.le
    have h8 : 2 * (|z.1| + |z.2|) < N := by exact_mod_cast h7
    have a1 := abs_nonneg z.1
    have a2 := abs_nonneg z.2
    constructor <;> omega
  choose m hm1 hm2 hm3 hm4 hm5 using fun p : ℤ × ℤ =>
    solve_centre α hh hℓ1 hhℓ hs1 hs2 hρ3 ((s : ℤ) * p.1, (s : ℤ) * p.2)
  simp only at hm1 hm2 hm3 hm4
  let e := I.equivFin
  set p : Fin I.card → ℤ × ℤ := fun j => (e.symm j).val with hp
  have hpI : ∀ j, p j ∈ I := fun j => (e.symm j).property
  have hpinj : ∀ i j, p i = p j → i = j := fun i j hij => e.symm.injective (Subtype.ext hij)
  set a : Fin I.card → Site N := fun j => (((s : ℤ) * (p j).1 : ℤ), ((s : ℤ) * (p j).2 : ℤ)) with ha
  have hmem : ∀ j x, x ∈ latBox (a j) s s ↔ (s : ℤ) * (p j).1 ≤ (cen x).1 ∧
      (cen x).1 < s * (p j).1 + s ∧ s * (p j).2 ≤ (cen x).2 ∧ (cen x).2 < s * (p j).2 + s :=
    fun j x => solve_box_mem (c := ((s : ℤ) * (p j).1, (s : ℤ) * (p j).2)) (hfit _ (hpI j)) x
  set F : Fin I.card → ℤ × ℤ → ℝ := fun j z =>
    solve_tentFn ρ (z.1 - (m (p j)).1) * solve_tentFn ρ (z.2 - (m (p j)).2) with hF
  set χ : Fin I.card → Site N → ℝ := fun j x => F j (cen x) with hχ
  have hF0 : ∀ j z, F j z ≠ 0 → |z.1 - (m (p j)).1| < 2 * ρ ∧ |z.2 - (m (p j)).2| < 2 * ρ :=
    fun j z hz => ⟨(solve_tent hρ0 _).2.2.1 (left_ne_zero_of_mul hz),
      (solve_tent hρ0 _).2.2.1 (right_ne_zero_of_mul hz)⟩
  have hFbox : ∀ j z, F j z ≠ 0 → (s : ℤ) * (p j).1 ≤ z.1 ∧
      z.1 < s * (p j).1 + s ∧ s * (p j).2 ≤ z.2 ∧ z.2 < s * (p j).2 + s := by
    intro j z hz
    obtain ⟨h1, h2⟩ := hF0 j z hz
    rw [abs_lt] at h1 h2
    have := hm1 (p j)
    have := hm2 (p j)
    have := hm3 (p j)
    have := hm4 (p j)
    omega
  have hlift : ∀ j (x : Site N) i, χ j (x + solve_stp i) = F j (cen x + solve_stp i) := by
    intro j
    refine solve_lift (F := F j) (R := 6 * Real.sqrt u / h) (fun z hz => ?_) ?_
    · by_contra hne
      obtain ⟨h1, h2, h3, h4⟩ := hFbox j z hne
      obtain ⟨b1, b2⟩ := hboxI _ (hpI j) z h1 h2 h3 h4
      have := solve_diag z h hh (a := 5 * Real.sqrt u) (by linarith) (by linarith)
      rw [div_le_iff₀ hh] at hz
      linarith
    · have e : 2 * (6 * Real.sqrt u / h) + 4 = (12 * Real.sqrt u + 4 * h) / h := by
        field_simp; ring
      rw [e, div_le_iff₀ hh]
      linarith
  have hslope : (1 : ℝ) / ρ ≤ 4096 ^ 2 * h / ℓ := by
    rw [div_le_div_iff₀ hρ' hℓ]
    have h1 := mul_le_mul_of_nonneg_left hρ1 hh.le
    have : 0 ≤ h * ρ := by positivity
    linarith
  have hdisj : ∀ i j, i ≠ j → Disjoint (latBox (a i) s s) (latBox (a j) s s) := by
    intro i j hij
    refine Finset.disjoint_left.2 fun x hx hy => hij (hpinj i j ?_)
    obtain ⟨h1, h2, h3, h4⟩ := (hmem i x).1 hx
    obtain ⟨h1', h2', h3', h4'⟩ := (hmem j x).1 hy
    have key : ∀ a b z : ℤ, (s : ℤ) * a ≤ z → z < s * a + s → s * b ≤ z → z < s * b + s →
        a = b := by
      intro a b z k1 k2 k3 k4
      have hs' : (0 : ℤ) < s := by omega
      have l1 : (s : ℤ) * a < s * (b + 1) := by linarith
      have l2 : (s : ℤ) * b < s * (a + 1) := by linarith
      have := lt_of_mul_lt_mul_left l1 hs'.le
      have := lt_of_mul_lt_mul_left l2 hs'.le
      omega
    exact Prod.ext (key _ _ _ h1 h2 h1' h2') (key _ _ _ h3 h4 h3' h4')
  have hcount : ∀ j, ρ ^ 2 ≤ (Finset.univ.filter fun x => χ j x = 1).card := by
    intro j
    have h1 : ((Finset.range ρ ×ˢ Finset.range ρ).image fun i : ℕ × ℕ =>
        ((((m (p j)).1 + i.1 : ℤ), ((m (p j)).2 + i.2 : ℤ)) : Site N)) ⊆
        Finset.univ.filter fun x => χ j x = 1 := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hx
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hi
      have := hm1 (p j)
      have := hm2 (p j)
      have := hm3 (p j)
      have := hm4 (p j)
      have h3 := hfit _ (hpI j) ((m (p j)).1 + i.1, (m (p j)).2 + i.2) (by simp only; omega)
        (by simp only; omega) (by simp only; omega) (by simp only; omega)
      have h4 := solve_cen_cast (N := N) h3.1 h3.2
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      simp only [hχ, hF]
      rw [h4]
      simp only [add_sub_cancel_left]
      rw [(solve_tent hρ0 _).2.1 (by rw [abs_of_nonneg (by omega)]; omega),
        (solve_tent hρ0 _).2.1 (by rw [abs_of_nonneg (by omega)]; omega), one_mul]
    have h2 := Finset.card_le_card h1
    rw [Finset.card_image_of_injOn, Finset.card_product, Finset.card_range] at h2
    · rw [sq]; exact h2
    · intro i hi i' hi' hii
      simp only [Finset.coe_product, Set.mem_prod, Finset.coe_range, Set.mem_Iio] at hi hi'
      have := hm1 (p j)
      have := hm2 (p j)
      have := hm3 (p j)
      have := hm4 (p j)
      have h3 := hfit _ (hpI j) ((m (p j)).1 + i.1, (m (p j)).2 + i.2) (by simp only; omega)
        (by simp only; omega) (by simp only; omega) (by simp only; omega)
      have h3' := hfit _ (hpI j) ((m (p j)).1 + i'.1, (m (p j)).2 + i'.2) (by simp only; omega)
        (by simp only; omega) (by simp only; omega) (by simp only; omega)
      have h4 := solve_cen_cast (N := N) h3.1 h3.2
      have h4' := solve_cen_cast (N := N) h3'.1 h3'.2
      have h5 := h4.symm.trans ((congrArg cen hii).trans h4')
      rw [Prod.mk.injEq] at h5
      exact Prod.ext (by omega) (by omega)
  refine ⟨I.card, Finset.univ.filter fun x => ∃ j, x ∈ latBox (a j) s s, a, s, χ, ?_, ?_,
    fun x h1 h2 => ?_, fun x hx => ?_, fun j x hx => ?_, fun j => ?_⟩
  · have hside : s ≤ N ∧ ℓ ≤ h * (s : ℝ) ∧ h * (s : ℝ) ≤ 2 * ℓ := by
      refine ⟨?_, hs1, hs2⟩
      have h1 : h * (s : ℝ) ≤ h * N := by linarith
      exact_mod_cast le_of_mul_le_mul_left h1 hh
    exact
      { side₁ := fun _ => hside
        side₂ := fun _ => hside
        disj := hdisj
        cover := fun x => by simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        range := fun j x => ⟨mul_nonneg (solve_tent hρ0 _).1.1 (solve_tent hρ0 _).1.1,
          (mul_le_of_le_one_right (solve_tent hρ0 _).1.1 (solve_tent hρ0 _).1.2).trans
            (solve_tent hρ0 _).1.2⟩
        supp := fun j x hx => by
          by_contra hne
          exact hx ((hmem j x).2 (hFbox j _ hne))
        mean := fun j => by
          have h1 : (ρ : ℝ) ^ 2 ≤ ∑ x, χ j x := by
            calc (ρ : ℝ) ^ 2 ≤ ((Finset.univ.filter fun x => χ j x = 1).card : ℝ) := by
                  exact_mod_cast hcount j
              _ = ∑ x with χ j x = 1, χ j x := by
                  rw [Finset.sum_congr rfl fun x hx => (Finset.mem_filter.1 hx).2]
                  simp
              _ ≤ _ := Finset.sum_le_univ_sum_of_nonneg fun x =>
                  mul_nonneg (solve_tent hρ0 _).1.1 (solve_tent hρ0 _).1.1
          have h2 := mul_le_mul hρ1 hρ1 hs0.le (by positivity)
          nlinarith
        lip := fun j x => by
          have a1 := hlift j x 0
          have a2 := hlift j x 1
          simp only [solve_stp, Matrix.cons_val] at a1 a2
          have key : ∀ A B c : ℝ, |A - B| ≤ 1 / ρ → 0 ≤ c → c ≤ 1 →
              |A * c - B * c| ≤ 4096 ^ 2 * h / ℓ := by
            intro A B c h1 h2 h3
            rw [← sub_mul, abs_mul, abs_of_nonneg h2]
            exact (mul_le_of_le_one_right (abs_nonneg _) h3).trans (h1.trans hslope)
          constructor
          · rw [a1]
            simp only [hχ, hF, Prod.fst_add, Prod.snd_add, add_zero, add_sub_right_comm]
            exact key _ _ _ (solve_tent hρ0 _).2.2.2 (solve_tent hρ0 _).1.1 (solve_tent hρ0 _).1.2
          · rw [a2]
            simp only [hχ, hF, Prod.fst_add, Prod.snd_add, add_zero, add_sub_right_comm]
            rw [mul_comm, mul_comm (solve_tentFn ρ ((cen x).1 - _))]
            exact key _ _ _ (solve_tent hρ0 _).2.2.2 (solve_tent hρ0 _).1.1
              (solve_tent hρ0 _).1.2 }
  · have h1 := solve_count (a := Real.sqrt u / (h * s)) (b := Real.sqrt (Real.sqrt u) / (h * s))
      (by positivity) (by positivity) I (fun z hz => by
        obtain ⟨h1, h2⟩ := (hImem z).1 hz
        rw [le_div_iff₀ hhs, le_div_iff₀ hhs]
        exact ⟨by linarith, by linarith⟩)
    have h2 : ∀ b : ℝ, 1 ≤ b → 2 * (b / (h * s)) + 1 ≤ 3 * b / ℓ := fun b hb => by
      have h3 : b / (h * s) ≤ b / ℓ := div_le_div_of_nonneg_left (by linarith) hℓ hs1
      have h4 : 1 ≤ b / ℓ := by rw [le_div_iff₀ hℓ]; linarith
      calc _ ≤ 2 * (b / ℓ) + b / ℓ := by linarith
        _ = _ := by ring
    refine (h1.trans (mul_le_mul (h2 _ hsu) (h2 _ hssu) (by positivity) (by positivity))).trans
      (le_of_eq ?_)
    rw [← solve_quarter (by linarith : 0 ≤ u)]
    field_simp
    ring
  · set z := cen x with hz
    have hs' : (0 : ℤ) < s := by omega
    set p' : ℤ × ℤ := (z.1 / s, z.2 / s) with hp'
    have b1 : (s : ℤ) * p'.1 ≤ z.1 := Int.mul_ediv_self_le hs'.ne'
    have b2 : z.1 < s * p'.1 + s := Int.lt_mul_ediv_self_add hs'
    have b3 : (s : ℤ) * p'.2 ≤ z.2 := Int.mul_ediv_self_le hs'.ne'
    have b4 : z.2 < s * p'.2 + s := Int.lt_mul_ediv_self_add hs'
    have hpI' : p' ∈ I := by
      obtain ⟨c1, c2⟩ := hbox p' z b1 b2 b3 b4
      have e : ∀ r : ℝ, h * |r| = |h * r| := fun r => by rw [abs_mul, abs_of_pos hh]
      have e' : ∀ r : ℝ, h * s * |r| = |h * s * r| := fun r => by rw [abs_mul, abs_of_pos hhs]
      rw [hImem, e', e']
      rw [e] at h1 h2
      have d1 := abs_sub_abs_le_abs_sub (h * s * (p'.1 + p'.2 : ℝ)) (h * (z.1 + z.2 : ℝ))
      have d2 := abs_sub_abs_le_abs_sub (h * s * (p'.1 - p'.2 : ℝ)) (h * (z.1 - z.2 : ℝ))
      rw [abs_sub_comm (h * s * _)] at d1 d2
      constructor <;> linarith
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, e ⟨p', hpI'⟩, ?_⟩
    have : p (e ⟨p', hpI'⟩) = p' := by rw [hp]; simp only [Equiv.symm_apply_apply]
    rw [hmem, this]
    exact ⟨b1, b2, b3, b4⟩
  · obtain ⟨j, hj⟩ := (Finset.mem_filter.1 hx).2
    obtain ⟨h1, h2, h3, h4⟩ := (hmem j x).1 hj
    exact hboxI _ (hpI j) _ h1 h2 h3 h4
  · obtain ⟨h1, h2⟩ := hF0 j _ hx
    have h3 := solve_carrier_lip α hh hh1 ((m (p j)).1 + (m (p j)).2) ((cen x).1 + (cen x).2)
    have h4 : |((((m (p j)).1 + (m (p j)).2 - ((cen x).1 + (cen x).2) : ℤ)) : ℝ)| ≤ 4 * ρ := by
      have : |(m (p j)).1 + (m (p j)).2 - ((cen x).1 + (cen x).2)| ≤ 4 * ρ := by
        rw [abs_lt] at h1 h2
        rw [abs_le]; constructor <;> omega
      exact_mod_cast this
    have h5 := mul_le_mul_of_nonneg_left h4 hh.le
    have h6 := hm5 (p j)
    have h7 := abs_sub_abs_le_abs_sub (carrier h α ((m (p j)).1 + (m (p j)).2))
      (carrier h α ((cen x).1 + (cen x).2))
    linarith
  · have h1 : ℓ / (4096 * h) ≤ ρ := by
      rw [div_le_iff₀ (by positivity)]
      have := mul_le_mul_of_nonneg_left hρ1 hh.le
      linarith
    calc (ℓ / (4096 * h)) ^ 2 ≤ (ρ : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
      _ ≤ _ := by exact_mod_cast hcount j

/-! ### The system on the background -/

private lemma solve_disj_sq {J : Type*} [Fintype J] {g : J → ℝ} (hg : ∀ j k, j ≠ k → g j * g k = 0)
    (c : J → ℝ) : (∑ j, c j * g j) ^ 2 = ∑ j, c j ^ 2 * g j ^ 2 := by
  classical
  rw [sq, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · ring
  · intro j _ hj
    rw [show c i * g i * (c j * g j) = c i * c j * (g i * g j) by ring, hg i j (Ne.symm hj),
      mul_zero]
  · exact fun h => absurd (Finset.mem_univ i) h

private lemma solve_disj_le {J : Type*} [Fintype J] {g : J → ℝ} (hg : ∀ j k, j ≠ k → g j * g k = 0)
    (c : J → ℝ) {G : ℝ} (hG : 0 ≤ G) (hG' : ∀ j, |g j| ≤ G) :
    |∑ j, c j * g j| ≤ G * Real.sqrt (∑ j, c j ^ 2) := by
  have h0 : 0 ≤ ∑ j, c j ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  refine abs_le_of_sq_le_sq ?_ (by positivity)
  rw [solve_disj_sq hg, mul_pow, Real.sq_sqrt h0, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (hG' j) 2

/-- The profiles of different boxes have disjoint supports. -/
private lemma solve_disj {J : Type*} {h ℓ C₁ : ℝ} {D : Finset (Site N)} {a : J → Site N}
    {m₁ m₂ : J → ℕ} {χ : J → Site N → ℝ} (hS : ControlSystem h ℓ C₁ D a m₁ m₂ χ) (j k : J)
    (hjk : j ≠ k) (x : Site N) : χ j x * χ k x = 0 := by
  by_cases h1 : x ∈ latBox (a j) (m₁ j) (m₂ j)
  · rw [hS.supp k x (Finset.disjoint_left.1 (hS.disj j k hjk) h1), mul_zero]
  · rw [hS.supp j x h1, zero_mul]

/-- The mass of a combination of disjoint functions carried by the boxes. -/
private lemma solve_comb_mass {J : Type*} [Fintype J] {h ℓ C₁ G : ℝ} (hh : 0 < h) (hℓ : 0 < ℓ)
    (hℓ1 : ℓ ≤ 1) {D : Finset (Site N)} {a : J → Site N} {m₁ m₂ : J → ℕ} {χ : J → Site N → ℝ}
    (hS : ControlSystem h ℓ C₁ D a m₁ m₂ χ) (g : J → Site N → ℝ)
    (hg : ∀ j x, |g j x| ≤ G) (hg0 : ∀ j x, χ j x = 0 → g j x = 0) (c : J → ℝ) :
    latMass h (fun x => ∑ j, c j * g j x) ≤ 4 * G ^ 2 * ∑ j, c j ^ 2 := by
  classical
  have hd : ∀ x j k, j ≠ k → g j x * g k x = 0 := by
    intro x j k hjk
    rcases mul_eq_zero.1 (show χ j x * χ k x = 0 from solve_disj hS j k hjk x) with h1 | h1
    · rw [hg0 j x h1, zero_mul]
    · rw [hg0 k x h1, mul_zero]
  simp only [latMass]
  rw [Finset.sum_congr rfl fun x _ => solve_disj_sq (hd x) c, Finset.sum_comm, Finset.mul_sum,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have h1 : ∑ x, c j ^ 2 * g j x ^ 2 ≤ (m₁ j * m₂ j : ℝ) * (c j ^ 2 * G ^ 2) := by
    rw [← Finset.sum_subset (Finset.subset_univ (latBox (a j) (m₁ j) (m₂ j))) fun x _ hx => by
      rw [hg0 j x (hS.supp j x hx)]; ring]
    refine (Finset.sum_le_card_nsmul _ _ (c j ^ 2 * G ^ 2) fun x _ => ?_).trans ?_
    · refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hg j x) 2
    · rw [nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have h2 : (latBox (a j) (m₁ j) (m₂ j)).card ≤ m₁ j * m₂ j := by
        refine Finset.card_image_le.trans (le_of_eq ?_)
        rw [Finset.card_product, Finset.card_range, Finset.card_range]
      exact_mod_cast h2
  have h2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg h)
  obtain ⟨-, s1, s2⟩ := hS.side₁ j
  obtain ⟨-, s3, s4⟩ := hS.side₂ j
  have h3 : h * m₁ j * (h * m₂ j) ≤ 4 := by
    have := mul_le_mul s2 s4 (by positivity) (by positivity)
    nlinarith
  calc _ ≤ _ := h2
    _ = h * m₁ j * (h * m₂ j) * (c j ^ 2 * G ^ 2) := by ring
    _ ≤ 4 * (c j ^ 2 * G ^ 2) := mul_le_mul_of_nonneg_right h3 (by positivity)
    _ = _ := by ring

/-- The saddle system of §45.3 [sub:packet-3] with the error (45.8) [eq:P49], for one realization
of the background. The unknowns are the solution `ξ` and the coefficients of the controls. -/
private lemma solve_system (C₁ : ℝ) (hC₁ : 1 ≤ C₁) : ∃ ℓ₀ : ℝ, 0 < ℓ₀ ∧ ∀ ℓ G : ℝ, 0 < ℓ → ℓ ≤ ℓ₀ →
    ℓ ≤ 1 → 0 < G → ∃ C Cm ε₀ h₀ : ℝ, 0 < C ∧ 1 ≤ Cm ∧ 0 < ε₀ ∧ ε₀ ≤ 1 ∧ 0 < h₀ ∧ h₀ ≤ 1 ∧
    ∀ (N : ℕ) [NeZero N] (J : Type) [Fintype J] (M d s κ δ η A : ℝ) (X : Site N → ℝ)
      (D H : Finset (Site N)) (a : J → Site N) (m₁ m₂ : J → ℕ) (χ β : J → Site N → ℝ)
      (W V g ind : Site N → ℝ), 0 < packH M d → packH M d ≤ h₀ → 1 ≤ packH M d * N →
      ControlSystem (packH M d) ℓ C₁ D a m₁ m₂ χ → (∀ x, 0 < W x) →
      (∀ x i, |Real.log (W (x + solve_stp i)) - Real.log (W x)| ≤ ε₀ * packH M d) →
      (∀ x, |V x| ≤ ε₀) → (∀ x, |packY M d X x| ≤ s) → s ≤ 1 / 100 → 0 ≤ κ →
      (∀ f g : Site N → ℝ, |latPair (packH M d) f (fun x => Real.exp (packY M d X x) *
          packOp M d X (fun y => Real.exp (packY M d X y) * g y) x) -
        latPair (packH M d) f (fun x => latLap (packH M d) g x - g x)| ≤
          κ * (Real.sqrt (latH1 (packH M d) f) * Real.sqrt (latH1 (packH M d) g))) →
      (∀ x, (x ∈ H → ind x = 0) ∧ (x ∉ H → ind x = 1)) → 0 ≤ δ →
      packH M d ^ 2 * H.card ≤ δ ^ 2 → κ + 36 * s + Cm * δ ≤ η → η ≤ ε₀ → 0 ≤ A →
      latH1 (packH M d) g ≤ A ^ 2 → η * A ≤ ε₀ → (∀ x ∈ D, conjOp (packH M d) W V g x = 0) →
      (∀ j x, χ j x = β j x * g x) → (∀ j x, |β j x| ≤ G) → (∀ j x, χ j x = 0 → β j x = 0) →
      ∃! p : (Site N → ℝ) × (J → ℝ), SuppIn D p.1 ∧ (∀ j, latPair (packH M d) (χ j) p.1 = 0) ∧
        Real.sqrt (latH1 (packH M d) p.1) + Real.sqrt (∑ j, p.2 j ^ 2) ≤ C * (η * A) ∧
        ∀ x ∈ D, packOp M d X
            (fun y => Real.exp (packY M d X y) * ((W y)⁻¹ * (g y + p.1 y))) x +
          ind x * (V x + ∑ j, p.2 j * β j x) *
            (Real.exp (packY M d X x) * ((W x)⁻¹ * (g x + p.1 x))) = 0 := by
  classical
  obtain ⟨ℓ₀, hℓ₀, HS⟩ := saddle_fixed C₁ hC₁
  obtain ⟨Cm, hCm, HM⟩ := solve_pair_mask
  refine ⟨ℓ₀, hℓ₀, fun ℓ G hℓ hℓ' hℓ1 hG => ?_⟩
  obtain ⟨C, ε₀, h₀, hC, hε₀, hh₀, HS⟩ := HS ℓ (2 * G) hℓ hℓ' (by positivity)
  refine ⟨C, Cm, min ε₀ 1, min h₀ 1, hC, hCm, by positivity, min_le_right _ _, by positivity,
    min_le_right _ _, ?_⟩
  intro N _ J _ M d s κ δ η A X D H a m₁ m₂ χ β W V g ind hh hhh hN hS hW hWs hV hY hs hκ hform
    hind hδ hH hη hη1 hA hg hηA hcar hβχ hβ hβ0
  have hh1 : packH M d ≤ 1 := hhh.trans (min_le_right _ _)
  set h := packH M d with hhdef
  set Y := packY M d X with hYdef
  have hs0 : 0 ≤ s := (abs_nonneg _).trans (hY 0)
  have hη0 : 0 ≤ η := by
    have : 0 ≤ Cm * δ := by positivity
    linarith
  have hWh : ∀ x i, |Real.log (W (x + solve_stp i)) - Real.log (W x)| ≤ h := fun x i =>
    (hWs x i).trans (mul_le_of_le_one_left hh.le (min_le_right _ _))
  have hT := solve_weight_form hh hh1 hY hs hform hW hWh
  -- the three perturbations
  let P₁ : (Site N → ℝ) →ₗ[ℝ] Site N → ℝ :=
    { toFun := fun ξ x => W x * (Real.exp (Y x) *
          packOp M d X (fun y => Real.exp (Y y) * ((W y)⁻¹ * ξ y)) x -
          (latLap h (fun y => (W y)⁻¹ * ξ y) x - (W x)⁻¹ * ξ x)) +
          (Real.exp (2 * Y x) * ind x - 1) * V x * ξ x
      map_add' := fun ξ ξ' => funext fun x => by
        simp only [packOp, latLap, Pi.add_apply]; ring
      map_smul' := fun r ξ => funext fun x => by
        simp only [packOp, latLap, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  have hP₁ : ∀ ξ x, P₁ ξ x = W x * (Real.exp (Y x) *
          packOp M d X (fun y => Real.exp (Y y) * ((W y)⁻¹ * ξ y)) x -
          (latLap h (fun y => (W y)⁻¹ * ξ y) x - (W x)⁻¹ * ξ x)) +
          (Real.exp (2 * Y x) * ind x - 1) * V x * ξ x := fun _ _ => rfl
  let P₂ : (J → ℝ) →ₗ[ℝ] Site N → ℝ :=
    { toFun := fun c x => (Real.exp (2 * Y x) * ind x - 1) * ∑ j, c j * χ j x
      map_add' := fun c c' => funext fun x => by
        simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, mul_add]
      map_smul' := fun r c => funext fun x => by
        simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, RingHom.id_apply]
        ring }
  have hP₂ : ∀ c x, P₂ c x = (Real.exp (2 * Y x) * ind x - 1) * ∑ j, c j * χ j x := fun _ _ => rfl
  let G₃ : (J → ℝ) →ₗ[ℝ] Site N → ℝ :=
    { toFun := fun c x => Real.exp (2 * Y x) * ind x * ∑ j, c j * β j x
      map_add' := fun c c' => funext fun x => by
        simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, mul_add]
      map_smul' := fun r c => funext fun x => by
        simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, RingHom.id_apply]
        ring }
  let P₃ : (J → ℝ) →ₗ[ℝ] (Site N → ℝ) →ₗ[ℝ] Site N → ℝ :=
    (LinearMap.mul ℝ (Site N → ℝ)).comp G₃
  have hP₃ : ∀ c ξ x, P₃ c ξ x = Real.exp (2 * Y x) * ind x * (∑ j, c j * β j x) * ξ x :=
    fun _ _ _ => rfl
  have h2Y : ∀ x, |Real.exp (2 * Y x) - 1| ≤ 4 * s ∧ Real.exp (2 * Y x) ≤ 1.04 := fun x => by
    have h1 : |2 * Y x| ≤ 2 * s := by rw [abs_mul, abs_two]; linarith [hY x]
    have h2 := (Real.abs_exp_sub_one_le (h1.trans (by linarith))).trans
      (mul_le_mul_of_nonneg_left h1 zero_le_two)
    exact ⟨by linarith, by linarith [(abs_le.1 h2).2]⟩
  have hq1 : ∀ x ∉ H, |Real.exp (2 * Y x) * ind x - 1| ≤ 4 * s := fun x hx => by
    rw [(hind x).2 hx, mul_one]; exact (h2Y x).1
  have hq2 : ∀ x, |Real.exp (2 * Y x) * ind x - 1| ≤ 1 := fun x => by
    by_cases hx : x ∈ H
    · rw [(hind x).1 hx, mul_zero, zero_sub, abs_neg, abs_one]
    · exact (hq1 x hx).trans (by linarith)
  have hV1 : ∀ x, |V x| ≤ 1 := fun x => (hV x).trans (min_le_right _ _)
  have hnn : ∀ f : Site N → ℝ, 0 ≤ Real.sqrt (latH1 h f) := fun f => Real.sqrt_nonneg _
  have b1 : ∀ ξ f : Site N → ℝ, |latPair h f (P₁ ξ)| ≤
      η * Real.sqrt (latH1 h ξ) * Real.sqrt (latH1 h f) := by
    intro ξ f
    have h1 := hT f ξ
    have h2 := (HM N h (4 * s) 1 δ H (fun x => (Real.exp (2 * Y x) * ind x - 1) * V x) hh hh1 hN
      (by positivity) zero_le_one hδ hH (fun x hx => by
        rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _) (hV1 x)).trans (hq1 x hx))
      (fun x => by
        rw [abs_mul]
        exact (mul_le_of_le_one_right (abs_nonneg _) (hV1 x)).trans (hq2 x)) f ξ).1
    have e : latPair h f (P₁ ξ) = latPair h f (fun x => W x * (Real.exp (Y x) *
          packOp M d X (fun y => Real.exp (Y y) * ((W y)⁻¹ * ξ y)) x -
          (latLap h (fun y => (W y)⁻¹ * ξ y) x - (W x)⁻¹ * ξ x))) +
        latPair h f (fun x => (Real.exp (2 * Y x) * ind x - 1) * V x * ξ x) := by
      simp only [latPair, hP₁, mul_add, Finset.sum_add_distrib]
    rw [e]
    refine (abs_add_le _ _).trans ((add_le_add h1 h2).trans ?_)
    have h3 := mul_nonneg (hnn f) (hnn ξ)
    have h4 := mul_le_mul_of_nonneg_right hη h3
    linarith
  have hsc : ∀ c : J → ℝ, 0 ≤ Real.sqrt (∑ j, c j ^ 2) := fun c => Real.sqrt_nonneg _
  have hcc : ∀ c : J → ℝ, 0 ≤ ∑ j, c j ^ 2 := fun c => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hχ1 : ∀ j x, |χ j x| ≤ 1 := fun j x => by
    rw [abs_of_nonneg (hS.range j x).1]; exact (hS.range j x).2
  have b2 : ∀ (c : J → ℝ) (f : Site N → ℝ), |latPair h f (P₂ c)| ≤
      η * Real.sqrt (∑ j, c j ^ 2) * Real.sqrt (latH1 h f) := by
    intro c f
    have h1 := (HM N h (4 * s) 1 δ H (fun x => Real.exp (2 * Y x) * ind x - 1) hh hh1 hN
      (by positivity) zero_le_one hδ hH hq1 hq2 f (fun x => ∑ j, c j * χ j x)).2
      (Real.sqrt (∑ j, c j ^ 2)) (hsc c) (fun x => by
        have := solve_disj_le (fun j k hjk => solve_disj hS j k hjk x) c zero_le_one
          (fun j => hχ1 j x)
        rwa [one_mul] at this)
    have h2 := Real.sqrt_le_sqrt (solve_comb_mass hh hℓ hℓ1 hS χ hχ1
      (fun _ _ h => h) c)
    rw [one_pow, mul_one, Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.sqrt_sq zero_le_two] at h2
    have h3 := mul_nonneg (hnn f) (hsc c)
    refine h1.trans ?_
    have h4 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (hnn f))
      (by positivity : 0 ≤ 4 * s)
    have h5 : δ ≤ Cm * δ := le_mul_of_one_le_left hδ hCm
    have h6 := mul_le_mul_of_nonneg_right (show 8 * s + δ ≤ η by linarith) h3
    linarith
  have b3 : ∀ (c : J → ℝ) (ξ f : Site N → ℝ), |latPair h f (P₃ c ξ)| ≤
      2 * G * Real.sqrt (∑ j, c j ^ 2) * Real.sqrt (latH1 h ξ) * Real.sqrt (latH1 h f) := by
    intro c ξ f
    have h1 := solve_pair_bdd (h := h) (B := 2 * G * Real.sqrt (∑ j, c j ^ 2)) (by positivity)
      (q := fun x => Real.exp (2 * Y x) * ind x * ∑ j, c j * β j x) (fun x => by
        have h1 := solve_disj_le (g := fun j => β j x) (fun j k hjk => by
          rcases mul_eq_zero.1 (show χ j x * χ k x = 0 from solve_disj hS j k hjk x) with h1 | h1
          · rw [hβ0 j x h1, zero_mul]
          · rw [hβ0 k x h1, mul_zero]) c hG.le (fun j => hβ j x)
        have h2 : |Real.exp (2 * Y x) * ind x| ≤ 2 := by
          have := abs_sub_abs_le_abs_sub (Real.exp (2 * Y x) * ind x) 1
          rw [abs_one] at this
          linarith [hq2 x]
        rw [abs_mul]
        exact (mul_le_mul h2 h1 (abs_nonneg _) zero_le_two).trans (le_of_eq (by ring))) f ξ
    exact h1.trans (le_of_eq (by ring))
  -- the equation
  have key : ∀ (p : (Site N → ℝ) × (J → ℝ)), ∀ x ∈ D,
      (conjOp h W V p.1 x + (∑ j, p.2 j * χ j x) + P₁ p.1 x + P₂ p.2 x + P₃ p.2 p.1 x = -P₁ g x ↔
        packOp M d X (fun y => Real.exp (Y y) * ((W y)⁻¹ * (g y + p.1 y))) x +
          ind x * (V x + ∑ j, p.2 j * β j x) *
            (Real.exp (Y x) * ((W x)⁻¹ * (g x + p.1 x))) = 0) := by
    intro p x hx
    have hW0 := (hW x).ne'
    have e2 : ∑ j, p.2 j * χ j x = (∑ j, p.2 j * β j x) * g x := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => by rw [hβχ j x]; ring
    have e : conjOp h W V p.1 x + (∑ j, p.2 j * χ j x) + P₁ p.1 x + P₂ p.2 x + P₃ p.2 p.1 x +
        P₁ g x + conjOp h W V g x = W x * Real.exp (Y x) *
        (packOp M d X (fun y => Real.exp (Y y) * ((W y)⁻¹ * (g y + p.1 y))) x +
          ind x * (V x + ∑ j, p.2 j * β j x) *
            (Real.exp (Y x) * ((W x)⁻¹ * (g x + p.1 x)))) := by
      rw [hP₁, hP₁, hP₂, hP₃, e2]
      have e3 : Real.exp (2 * Y x) = Real.exp (Y x) * Real.exp (Y x) := by
        rw [two_mul, Real.exp_add]
      have e4 := mul_inv_cancel₀ hW0
      simp only [conjOp, packOp, latLap, ← hhdef]
      rw [e3]
      linear_combination (Real.exp (Y x) * Real.exp (Y x) * ind x *
        (V x + ∑ j, p.2 j * β j x) * (g x + p.1 x) * (-1) + V x * (p.1 x + g x)) * e4
    rw [hcar x hx, add_zero] at e
    constructor
    · intro h1
      have h2 : W x * Real.exp (Y x) * _ = 0 := e.symm.trans (by rw [h1]; ring)
      exact (mul_eq_zero.1 h2).resolve_left (mul_ne_zero hW0 (Real.exp_pos _).ne')
    · intro h1
      rw [h1, mul_zero] at e
      linarith
  have hεle : min ε₀ 1 ≤ ε₀ := min_le_left _ _
  have hslow : SlowWeight h ε₀ W V := by
    refine ⟨hW, fun x => ?_, fun x => (hV x).trans hεle⟩
    have h1 := hWs x 0
    have h2 := hWs x 1
    simp only [solve_stp, Matrix.cons_val] at h1 h2
    have h3 : min ε₀ 1 * h ≤ ε₀ * h := mul_le_mul_of_nonneg_right hεle hh.le
    exact ⟨h1.trans h3, h2.trans h3⟩
  have hgA : Real.sqrt (latH1 h g) ≤ A := Real.sqrt_le_iff.2 ⟨hA, hg⟩
  obtain ⟨p, ⟨p1, p2, p3, p4⟩, hu⟩ := HS N J h D a m₁ m₂ χ W V hh (hhh.trans (min_le_left _ _)) hS
    hslow (η * A) η (fun x => -P₁ g x) P₁ P₂ P₃ (by positivity) (hηA.trans hεle) hη0
    (hη1.trans hεle) (fun f _ => by
      have e : latPair h f (fun x => -P₁ g x) = -latPair h f (P₁ g) := by
        simp only [latPair, mul_neg, Finset.sum_neg_distrib]
      rw [e, abs_neg]
      refine (b1 g f).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hgA hη0) (hnn f)))
    (fun ξ _ f _ => b1 ξ f) (fun c f _ => b2 c f) (fun c ξ _ f _ => b3 c ξ f)
  refine ⟨p, ⟨p1, p2, p3, fun x hx => (key p x hx).1 (p4 x hx)⟩, ?_⟩
  rintro p' ⟨q1, q2, q3, q4⟩
  exact hu p' ⟨q1, q2, q3, fun x hx => (key p' x hx).2 (q4 x hx)⟩

/-! ### Measurable choice of the controls -/

/-- A closed relation with unique values in a compact set over a closed set has a measurable
selection. -/
private lemma solve_select {α β : Type*} [TopologicalSpace α] [MeasurableSpace α] [BorelSpace α]
    [TopologicalSpace β] [MeasurableSpace β] [BorelSpace β] {R : Set (α × β)} {A : Set α}
    {K : Set β} (hR : IsClosed R) (hA : IsClosed A) (hK : IsCompact K)
    (h1 : ∀ x ∈ A, ∃! y, (x, y) ∈ R) (h2 : ∀ x ∈ A, ∀ y, (x, y) ∈ R → y ∈ K) (y₀ : β) :
    ∃ f : α → β, Measurable f ∧ ∀ x ∈ A, (x, f x) ∈ R := by
  classical
  have : Nonempty β := ⟨y₀⟩
  choose! f hf hu using h1
  refine ⟨fun x => if x ∈ A then f x else y₀, measurable_of_isClosed fun F hF => ?_, fun x hx => ?_⟩
  · have hc : IsClosed (Prod.fst '' {p : α × K | (p.1, (p.2 : β)) ∈ R ∧ p.1 ∈ A ∧ (p.2 :
      β) ∈ F}) := by
      have : CompactSpace K := isCompact_iff_compactSpace.1 hK
      refine isClosedMap_fst_of_compactSpace _ ?_
      refine (hR.preimage (by fun_prop)).inter ((hA.preimage continuous_fst).inter
        (hF.preimage (by fun_prop)))
    have e : (fun x => if x ∈ A then f x else y₀) ⁻¹' F =
        (Prod.fst '' {p : α × K | (p.1, (p.2 : β)) ∈ R ∧ p.1 ∈ A ∧ (p.2 : β) ∈ F}) ∪
          (Aᶜ ∩ {_x | y₀ ∈ F}) := by
      ext x
      simp only [Set.mem_preimage, Set.mem_union, Set.mem_image, Set.mem_ofPred_eq,
          Set.mem_inter_iff,
        Set.mem_compl_iff]
      by_cases hx : x ∈ A
      · simp only [hx, ite_true, not_true_eq_false, false_and, or_false]
        constructor
        · exact fun h => ⟨(x, ⟨f x, h2 x hx _ (hf x hx)⟩), ⟨hf x hx, hx, h⟩, rfl⟩
        · rintro ⟨p, ⟨a1, a2, a3⟩, rfl⟩
          rw [← hu _ hx _ a1]; exact a3
      · simp only [hx, ite_false, not_false_eq_true, true_and]
        constructor
        · exact fun h => Or.inr h
        · rintro (⟨p, ⟨_, a2, _⟩, rfl⟩ | h)
          exacts [absurd a2 hx, h]
    rw [e]
    exact hc.measurableSet.union (hA.measurableSet.compl.inter (MeasurableSet.const _))
  · simp only [hx, ite_true]
    exact hf x hx

private lemma solve_packY_cont (M d : ℝ) (x : Site N) :
    Continuous fun X : Site N → ℝ => packY M d X x := by
  refine Complex.continuous_re.comp (continuous_finsetSum _ fun k _ => ?_)
  refine (continuous_const.mul ?_).mul continuous_const
  refine continuous_const.mul (continuous_finsetSum _ fun y _ => continuous_const.mul ?_)
  exact Complex.continuous_ofReal.comp (continuous_const.mul (continuous_apply y))

/-- The good background is a closed set of fields. -/
private lemma solve_background_closed (C M d : ℝ) : IsClosed {X : Site N →
    ℝ | BackgroundOK C M d X} := by
  have hY := solve_packY_cont (N := N) M d
  have e : {X : Site N → ℝ | BackgroundOK C M d X} =
      (⋂ x, {X | |packY M d X x| ≤ C * Real.sqrt (Real.log (edgeU M (4 - d))) / edgeU M (4 - d)}) ∩
      ((⋂ a : Site N, {X | packH M d ^ 2 * ∑ x with packH M d * torusDist a x ≤ 1,
        (((packY M d X (x + (1, 0)) - packY M d X x) / packH M d) ^ 4 +
          ((packY M d X (x + (0, 1)) - packY M d X x) / packH M d) ^ 4 +
          (edgeU M (4 - d) * packY M d X x) ^ 2 + packQ (packH M d) (packY M d X) x ^ 2) ≤ C}) ∩
      ⋂ f : Site N → ℝ, ⋂ g : Site N → ℝ, {X |
        |latPair (packH M d) f (fun x => Real.exp (packY M d X x) *
          packOp M d X (fun y => Real.exp (packY M d X y) * g y) x) -
        latPair (packH M d) f (fun x => latLap (packH M d) g x - g x)| ≤
      C * edgeU M (4 - d) ^ (-0.47 : ℝ) *
        (Real.sqrt (latH1 (packH M d) f) * Real.sqrt (latH1 (packH M d) g))}) := by
    ext X
    simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    exact ⟨fun h => ⟨h.sup, h.loc, h.form⟩, fun h => ⟨h.1, h.2.1, h.2.2⟩⟩
  rw [e]
  refine (isClosed_iInter fun x => ?_).inter ((isClosed_iInter fun a => ?_).inter
    (isClosed_iInter fun f => isClosed_iInter fun g => ?_))
  · exact isClosed_le (by fun_prop) continuous_const
  · refine isClosed_le ?_ continuous_const
    unfold packQ nbrSum
    fun_prop
  · refine isClosed_le ?_ continuous_const
    unfold latPair packOp latLap
    fun_prop

/-- The relation between the field and the solution of the saddle system is closed, and the
coefficients are a measurable function of the field. -/
private lemma solve_controls {J : Type*} [Fintype J] {Cb M d B : ℝ} (hh : 0 < packH M d)
    (D : Finset (Site N)) (χ β : J → Site N → ℝ) (W V g ind : Site N → ℝ)
    (H : ∀ X : Site N → ℝ, BackgroundOK Cb M d X → ∃! p : (Site N → ℝ) × (J → ℝ),
      SuppIn D p.1 ∧ (∀ j, latPair (packH M d) (χ j) p.1 = 0) ∧
        Real.sqrt (latH1 (packH M d) p.1) + Real.sqrt (∑ j, p.2 j ^ 2) ≤ B ∧
        ∀ x ∈ D, packOp M d X
            (fun y => Real.exp (packY M d X y) * ((W y)⁻¹ * (g y + p.1 y))) x +
          ind x * (V x + ∑ j, p.2 j * β j x) *
            (Real.exp (packY M d X x) * ((W x)⁻¹ * (g x + p.1 x))) = 0) :
    ∃ sol : (Site N → ℝ) → (Site N → ℝ) × (J → ℝ), Measurable sol ∧
      ∀ X : Site N → ℝ, BackgroundOK Cb M d X →
      SuppIn D (sol X).1 ∧ (∀ j, latPair (packH M d) (χ j) (sol X).1 = 0) ∧
        Real.sqrt (latH1 (packH M d) (sol X).1) + Real.sqrt (∑ j, (sol X).2 j ^ 2) ≤ B ∧
        ∀ x ∈ D, packOp M d X
            (fun y => Real.exp (packY M d X y) * ((W y)⁻¹ * (g y + (sol X).1 y))) x +
          ind x * (V x + ∑ j, (sol X).2 j * β j x) *
            (Real.exp (packY M d X x) * ((W x)⁻¹ * (g x + (sol X).1 x))) = 0 := by
  have hY : ∀ x : Site N, Continuous fun X : Site N → ℝ => packY M d X x :=
    solve_packY_cont M d
  refine solve_select (α := Site N → ℝ) (β := (Site N → ℝ) × (J → ℝ)) (R := {q : (Site N →
      ℝ) × ((Site N → ℝ) × (J → ℝ)) |
      SuppIn D q.2.1 ∧ (∀ j, latPair (packH M d) (χ j) q.2.1 = 0) ∧
        Real.sqrt (latH1 (packH M d) q.2.1) + Real.sqrt (∑ j, q.2.2 j ^ 2) ≤ B ∧
        ∀ x ∈ D, packOp M d q.1
            (fun y => Real.exp (packY M d q.1 y) * ((W y)⁻¹ * (g y + q.2.1 y))) x +
          ind x * (V x + ∑ j, q.2.2 j * β j x) *
            (Real.exp (packY M d q.1 x) * ((W x)⁻¹ * (g x + q.2.1 x))) = 0})
    (K := Metric.closedBall 0 (B / packH M d + B)) ?_ (solve_background_closed Cb M d)
    (isCompact_closedBall _ _) H ?_ 0
  · have hY' : ∀ x, Continuous fun q : (Site N → ℝ) × ((Site N → ℝ) × (J → ℝ)) =>
        packY M d q.1 x := fun x =>
      show Continuous ((fun X : Site N → ℝ => packY M d X x) ∘ Prod.fst) from
        (hY x).comp continuous_fst
    have c1 : IsClosed {q : (Site N → ℝ) × ((Site N → ℝ) × (J → ℝ)) | SuppIn D q.2.1} := by
      unfold SuppIn
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun x => isClosed_iInter fun _ =>
        isClosed_eq (by fun_prop) continuous_const
    have c2 : IsClosed {q : (Site N → ℝ) × ((Site N → ℝ) × (J → ℝ)) |
        ∀ j, latPair (packH M d) (χ j) q.2.1 = 0} := by
      simp only [Set.ofPred_forall]
      refine isClosed_iInter fun j => isClosed_eq ?_ continuous_const
      unfold latPair
      fun_prop
    have c3 : IsClosed {q : (Site N → ℝ) × ((Site N → ℝ) × (J → ℝ)) |
        Real.sqrt (latH1 (packH M d) q.2.1) + Real.sqrt (∑ j, q.2.2 j ^ 2) ≤ B} := by
      refine isClosed_le ?_ continuous_const
      unfold latH1 latMass latGrad
      fun_prop
    have c4 : IsClosed {q : (Site N → ℝ) × ((Site N → ℝ) × (J → ℝ)) |
        ∀ x ∈ D, packOp M d q.1
            (fun y => Real.exp (packY M d q.1 y) * ((W y)⁻¹ * (g y + q.2.1 y))) x +
          ind x * (V x + ∑ j, q.2.2 j * β j x) *
            (Real.exp (packY M d q.1 x) * ((W x)⁻¹ * (g x + q.2.1 x))) = 0} := by
      simp only [Set.ofPred_forall]
      refine isClosed_iInter fun x => isClosed_iInter fun _ => isClosed_eq ?_ continuous_const
      unfold packOp latLap
      fun_prop
    exact c1.inter (c2.inter (c3.inter c4))
  · rintro X - p ⟨-, -, h3, -⟩
    have h1 := Real.sqrt_nonneg (latH1 (packH M d) p.1)
    have h2 := Real.sqrt_nonneg (∑ j, p.2 j ^ 2)
    have hB : 0 ≤ B := by linarith
    have hB' : 0 ≤ B / packH M d := by positivity
    rw [mem_closedBall_zero_iff, Prod.norm_def]
    refine max_le ?_ ?_
    · refine le_trans ((pi_norm_le_iff_of_nonneg hB').2 fun x => ?_) (le_add_of_nonneg_right hB)
      rw [Real.norm_eq_abs, le_div_iff₀ hh]
      have h4 : (|p.1 x| * packH M d) ^ 2 ≤ latH1 (packH M d) p.1 := by
        refine le_trans ?_ (solve_mass_le _ _)
        rw [mul_pow, sq_abs, latMass, mul_comm]
        exact mul_le_mul_of_nonneg_left
          (Finset.single_le_sum (fun y _ => sq_nonneg (p.1 y)) (Finset.mem_univ x)) (sq_nonneg _)
      exact (Real.le_sqrt_of_sq_le h4).trans (by linarith)
    · refine le_trans ((pi_norm_le_iff_of_nonneg hB).2 fun j => ?_) (le_add_of_nonneg_left hB')
      rw [Real.norm_eq_abs]
      have h4 : |p.2 j| ^ 2 ≤ ∑ j, p.2 j ^ 2 := by
        rw [sq_abs]
        exact Finset.single_le_sum (f := fun j => p.2 j ^ 2) (fun y _ => sq_nonneg (p.2 y))
          (Finset.mem_univ j)
      exact (Real.le_sqrt_of_sq_le h4).trans (by linarith)

/-! ### Sums and commutators -/

private lemma solve_mass_add {h A B : ℝ} {f g : Site N → ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hf : latMass h f ≤ A ^ 2) (hg : latMass h g ≤ B ^ 2) :
    latMass h (fun x => |f x| + |g x|) ≤ (A + B) ^ 2 := by
  have h1 := solve_cs hA hB hf hg
  have e : latMass h (fun x => |f x| + |g x|) = latMass h f + 2 * (h ^ 2 * ∑ x, |f x| * |g x|) +
      latMass h g := by
    simp only [latMass, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← sq_abs (f x), ← sq_abs (g x)]; ring
  rw [e]
  linarith

private lemma solve_mass_four {h A : ℝ} {f : Fin 4 → Site N → ℝ}
    (hf : ∀ i, latMass h (f i) ≤ A ^ 2) :
    latMass h (fun x => ∑ i, |f i x|) ≤ (4 * A) ^ 2 := by
  have h1 : latMass h (fun x => ∑ i, |f i x|) ≤ 4 * ∑ i, latMass h (f i) := by
    simp only [latMass, Finset.mul_sum, Fin.sum_univ_four, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun x _ => ?_
    have := solve_sq4 |f 0 x| |f 1 x| |f 2 x| |f 3 x|
    simp only [sq_abs] at this
    nlinarith [sq_nonneg h]
  have h2 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ (α := Fin 4)) => hf i
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
  push_cast at h2
  nlinarith

private lemma solve_mass_abs_le {h A : ℝ} {f g : Site N → ℝ} (hfg : ∀ x, |f x| ≤ |g x|)
    (hg : latMass h g ≤ A ^ 2) : latMass h f ≤ A ^ 2 := (solve_mass_mono h hfg).trans hg

private lemma solve_mass_smul_le {h r A : ℝ} {f : Site N → ℝ} (hf : latMass h f ≤ A ^ 2) :
    latMass h (fun x => r * f x) ≤ (r * A) ^ 2 := by
  rw [solve_mass_smul, mul_pow]
  exact mul_le_mul_of_nonneg_left hf (sq_nonneg r)

private lemma solve_mass_diff {h A : ℝ} (hh : 0 < h) {f : Site N → ℝ} (hf : latH1 h f ≤ A ^ 2)
    (i : Fin 4) : latMass h (fun x => (f (x + solve_stp i) - f x) / h) ≤ A ^ 2 := by
  refine le_trans (le_of_eq ?_) (((solve_step_grad f i).trans (solve_grad_le h f)).trans hf)
  rw [latMass, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  field_simp

omit [NeZero N] in
/-- The commutator of the Laplacian with a cutoff. -/
private lemma solve_comm {h K₁ K₂ : ℝ} (hh : 0 < h) {κ : Site N → ℝ}
    (h1 : ∀ x i, |κ (x + solve_stp i) - κ x| ≤ K₁ * h)
    (h2 : ∀ x, |(h ^ 2)⁻¹ * ∑ i, (κ x - κ (x + solve_stp i))| ≤ K₂) (f : Site N → ℝ) (x : Site N) :
    |latLap h (fun y => κ y * f y) x - κ x * latLap h f x| ≤
      K₂ * |f x| + K₁ * ∑ i, |(f (x + solve_stp i) - f x) / h| := by
  have e : latLap h (fun y => κ y * f y) x - κ x * latLap h f x =
      (h ^ 2)⁻¹ * (∑ i, (κ x - κ (x + solve_stp i))) * f x +
        ∑ i, (κ x - κ (x + solve_stp i)) / h * ((f (x + solve_stp i) - f x) / h) := by
    rw [solve_lap, solve_lap]
    simp only [Fin.sum_univ_four]
    field_simp
    ring
  rw [e]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul]; exact mul_le_mul_of_nonneg_right (h2 x) (abs_nonneg _)
  · rw [Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    rw [abs_div, abs_of_pos hh, div_le_iff₀ hh, abs_sub_comm]
    exact h1 x i

omit [NeZero N] in
private lemma solve_inv_slow {h : ℝ} (hh1 : h ≤ 1) {W : Site N → ℝ} (hW : ∀ x, 0 < W x)
    (hWs : ∀ x i, |Real.log (W (x + solve_stp i)) - Real.log (W x)| ≤ h) (x : Site N) (i : Fin 4) :
    |(W (x + solve_stp i))⁻¹ - (W x)⁻¹| ≤ 2 * h * (W x)⁻¹ := by
  have e : (W (x + solve_stp i))⁻¹ - (W x)⁻¹ = (W x)⁻¹ *
      (Real.exp (-(Real.log (W (x + solve_stp i)) - Real.log (W x))) - 1) := by
    rw [neg_sub, Real.exp_sub, Real.exp_log (hW x), Real.exp_log (hW _)]
    have := (hW x).ne'
    have := (hW (x + solve_stp i)).ne'
    field_simp
  have h1 := Real.abs_exp_sub_one_le (x := -(Real.log (W (x + solve_stp i)) - Real.log (W x)))
    (by rw [abs_neg]; exact (hWs x i).trans hh1)
  rw [abs_neg] at h1
  rw [e, abs_mul, abs_of_pos (inv_pos.2 (hW x)), mul_comm]
  refine mul_le_mul_of_nonneg_right (h1.trans ?_) (inv_pos.2 (hW x)).le
  exact mul_le_mul_of_nonneg_left (hWs x i) zero_le_two

/-- Division by a slow weight that is at least one. -/
private lemma solve_inv_h1 {h : ℝ} (hh1 : h ≤ 1) {W : Site N → ℝ} (hW : ∀ x, 1 ≤ W x)
    (hWs : ∀ x i, |Real.log (W (x + solve_stp i)) - Real.log (W x)| ≤ h) (f : Site N → ℝ) :
    latH1 h (fun x => (W x)⁻¹ * f x) ≤ 18 * latH1 h f := by
  have hW0 : ∀ x, 0 < W x := fun x => one_pos.trans_le (hW x)
  have hW1 : ∀ x, (W x)⁻¹ ≤ 1 := fun x => inv_le_one_of_one_le₀ (hW x)
  have hh0 : 0 ≤ h := (abs_nonneg _).trans (hWs 0 0)
  have key : ∀ x i, |(W (x + solve_stp i))⁻¹ - (W x)⁻¹| ≤ 2 * h := fun x i =>
    (solve_inv_slow hh1 hW0 hWs x i).trans (mul_le_of_le_one_right (by positivity) (hW1 x))
  refine (solve_h1_mul (q := fun x => (W x)⁻¹) (K := 2) (fun x => ?_) (fun x => ⟨key x 0,
      key x 1⟩) f).trans
    (le_of_eq (by norm_num))
  rw [abs_of_pos (inv_pos.2 (hW0 x))]; exact hW1 x

/-! ### The value at the centre -/

/-- The unit disk about the centre: sites and their neighbours lie in the unit box of the
background bounds. -/
private lemma solve_near {h : ℝ} (hh : 0 < h) (hh1 : h ≤ 1 / 4) (hN : 6 ≤ h * N) (x : Site N)
    (hx : h * (|((cen x).1 : ℝ)| + |((cen x).2 : ℝ)|) ≤ 3 / 4) :
    h * torusDist 0 x ≤ 1 ∧ ∀ i, h * torusDist 0 (x + solve_stp i) ≤ 1 ∧
      cen (x + solve_stp i) = cen x + solve_stp i := by
  have hd : ∀ y : Site N, (torusDist 0 y : ℝ) ≤ |((cen y).1 : ℝ)| + |((cen y).2 : ℝ)| := by
    intro y
    have h1 : ∀ n : ZMod N, cyclicDist 0 n ≤ n.valMinAbs.natAbs := by
      intro n
      unfold cyclicDist
      rw [zero_sub, sub_zero, ZMod.valMinAbs_natAbs_eq_min]
      by_cases hn : n = 0
      · simp [hn]
      · have : NeZero n := ⟨hn⟩
        rw [ZMod.val_neg_of_ne_zero, min_comm]
    have h2 : torusDist 0 y ≤ (cen y).1.natAbs + (cen y).2.natAbs :=
      max_le ((h1 y.1).trans (Nat.le_add_right _ _)) ((h1 y.2).trans (Nat.le_add_left _ _))
    have h3 : ((torusDist 0 y : ℕ) : ℝ) ≤ (((cen y).1.natAbs + (cen y).2.natAbs : ℕ) : ℝ) :=
      Nat.cast_le.2 h2
    refine h3.trans (le_of_eq ?_)
    rw [Nat.cast_add, Nat.cast_natAbs, Nat.cast_natAbs]
    push_cast; rfl
  have hc : ∀ i, cen (x + solve_stp i) = cen x + solve_stp i := by
    intro i
    rcases solve_cen x i with h1 | ⟨h1, -⟩
    · exact h1
    · have h1' : (N : ℝ) - 2 ≤ 2 * (|((cen x).1 : ℝ)| + |((cen x).2 : ℝ)|) := by exact_mod_cast h1
      have := mul_le_mul_of_nonneg_left h1' hh.le
      linarith
  refine ⟨(mul_le_mul_of_nonneg_left (hd x) hh.le).trans (by linarith), fun i => ⟨?_, hc i⟩⟩
  refine (mul_le_mul_of_nonneg_left (hd _) hh.le).trans ?_
  rw [hc i]
  have h3 := (abs_le.1 (solve_step_abs (cen x) i)).2
  have h3' : (|((cen x + solve_stp i).1 : ℝ)| + |((cen x + solve_stp i).2 : ℝ)|) -
      (|((cen x).1 : ℝ)| + |((cen x).2 : ℝ)|) ≤ 1 := by exact_mod_cast h3
  have := mul_le_mul_of_nonneg_left h3' hh.le
  linarith

/-- The local bounds of the background on the unit disk. -/
private lemma solve_local {C M d : ℝ} (hC : 0 ≤ C) {X : Site N → ℝ} (hX : BackgroundOK C M d X)
    {T : Finset (Site N)}
    (hT : ∀ x ∈ T, packH M d * torusDist 0 x ≤ 1 ∧
      ∀ i, packH M d * torusDist 0 (x + solve_stp i) ≤ 1) :
    (∀ i, packH M d ^ 2 * ∑ x, (if x ∈ T then
        2 * |(packY M d X (x + solve_stp i) - packY M d X x) / packH M d| else 0) ^ 4 ≤
      (2 * (1 + C)) ^ 4) ∧
    latMass (packH M d) (fun x => if x ∈ T then edgeU M (4 - d) * packY M d X x else 0) ≤
      (1 + C) ^ 2 ∧
    latMass (packH M d) (fun x => if x ∈ T then packQ (packH M d) (packY M d X) x else 0) ≤
      (1 + C) ^ 2 := by
  classical
  set h := packH M d with hhdef
  set Y := packY M d X with hYdef
  have hloc := hX.loc 0
  rw [← hhdef, ← hYdef] at hloc
  have hCC : C ≤ (1 + C) ^ 2 := by nlinarith
  have key : ∀ G : Site N → ℝ, (∀ x, G x ≤ (((Y (x + (1, 0)) - Y x) / h) ^ 4 +
      ((Y (x + (0, 1)) - Y x) / h) ^ 4 +
      (edgeU M (4 - d) * Y x) ^ 2 + packQ h Y x ^ 2)) → (∀ x, 0 ≤ G x) →
      ∀ S : Finset (Site N), (∀ x ∈ S, h * torusDist 0 x ≤ 1) → h ^ 2 * ∑ x ∈ S, G x ≤ C := by
    intro G hG hG0 S hS
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg h)) hloc
    refine (Finset.sum_le_sum fun x _ => hG x).trans (Finset.sum_le_sum_of_subset_of_nonneg
      (fun x hx => Finset.mem_filter.2 ⟨Finset.mem_univ x, hS x hx⟩) fun x _ _ =>
        (hG0 x).trans (hG x))
  refine ⟨fun i => ?_, ?_, ?_⟩
  · have hfwd : ∀ (v : Site N), (v = (1, 0) ∨ v = (0, 1)) → ∀ S : Finset (Site N),
        (∀ x ∈ S, h * torusDist 0 x ≤ 1) → h ^ 2 * ∑ x ∈ S, ((Y (x + v) - Y x) / h) ^ 4 ≤ C := by
      intro v hv S hS
      refine key _ (fun x => ?_) (fun x => by positivity) S hS
      have a1 : 0 ≤ ((Y (x + (1, 0)) - Y x) / h) ^ 4 := by positivity
      have a2 : 0 ≤ ((Y (x + (0, 1)) - Y x) / h) ^ 4 := by positivity
      rcases hv with rfl | rfl <;> nlinarith [sq_nonneg (edgeU M (4 - d) * Y x),
        sq_nonneg (packQ h Y x)]
    have hbwd : ∀ (v : Site N), (v = (1, 0) ∨ v = (0, 1)) → ∀ S : Finset (Site N),
        (∀ x ∈ S, h * torusDist 0 (x + -v) ≤ 1) →
          h ^ 2 * ∑ x ∈ S, ((Y (x + -v) - Y x) / h) ^ 4 ≤ C := by
      intro v hv S hS
      have h1 := hfwd v hv (S.image fun x => x + -v) (fun y hy => by
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
        exact hS x hx)
      rw [Finset.sum_image fun a _ b _ hab => add_right_cancel hab] at h1
      refine le_trans (le_of_eq ?_) h1
      refine congrArg _ (Finset.sum_congr rfl fun x _ => ?_)
      rw [neg_add_cancel_right]; ring
    have hall : h ^ 2 * ∑ x ∈ T, ((Y (x + solve_stp i) - Y x) / h) ^ 4 ≤ C := by
      have k0 : ∀ x ∈ T, h * torusDist 0 x ≤ 1 := fun x hx => (hT x hx).1
      have k1 := fun x hx => (hT x hx).2 i
      fin_cases i
      · exact hfwd _ (Or.inl rfl) T k0
      · exact hfwd _ (Or.inr rfl) T k0
      · exact hbwd _ (Or.inl rfl) T k1
      · exact hbwd _ (Or.inr rfl) T k1
    have e : ∑ x, (if x ∈ T then 2 * |(Y (x + solve_stp i) - Y x) / h| else 0) ^ 4 =
        16 * ∑ x ∈ T, ((Y (x + solve_stp i) - Y x) / h) ^ 4 := by
      rw [Finset.mul_sum, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x => x ∈ T)]
      rw [Finset.sum_eq_zero (s := Finset.univ.filter fun x => x ∉ T) (fun x hx => by
        rw [ite_eq_right (Finset.mem_filter.1 hx).2]; norm_num), add_zero,
        Finset.filter_univ_mem]
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [ite_eq_left hx, mul_pow, show ∀ t : ℝ, |t| ^ 4 = t ^ 4 from fun t => by
        rw [show 4 = 2 * 2 by norm_num, pow_mul, sq_abs, ← pow_mul]]
      norm_num
    rw [e]
    calc h ^ 2 * (16 * ∑ x ∈ T, ((Y (x + solve_stp i) - Y x) / h) ^ 4)
        = 16 * (h ^ 2 * ∑ x ∈ T, ((Y (x + solve_stp i) - Y x) / h) ^ 4) := by ring
      _ ≤ 16 * (1 + C) ^ 4 := by
          refine mul_le_mul_of_nonneg_left (hall.trans ?_) (by norm_num)
          have : 1 ≤ (1 + C) ^ 2 := one_le_pow₀ (by linarith)
          nlinarith
      _ = _ := by ring
  · have e : latMass h (fun x => if x ∈ T then edgeU M (4 - d) * Y x else 0) =
        h ^ 2 * ∑ x ∈ T, (edgeU M (4 - d) * Y x) ^ 2 := by
      simp only [latMass, ite_pow, zero_pow two_ne_zero]
      rw [← Finset.sum_filter, Finset.filter_univ_mem]
    rw [e]
    refine (key _ (fun x => ?_) (fun x => sq_nonneg _) T fun x hx => (hT x hx).1).trans hCC
    have a1 : 0 ≤ ((Y (x + (1, 0)) - Y x) / h) ^ 4 := by positivity
    have a2 : 0 ≤ ((Y (x + (0, 1)) - Y x) / h) ^ 4 := by positivity
    linarith [sq_nonneg (packQ h Y x)]
  · have e : latMass h (fun x => if x ∈ T then packQ h Y x else 0) =
        h ^ 2 * ∑ x ∈ T, packQ h Y x ^ 2 := by
      simp only [latMass, ite_pow, zero_pow two_ne_zero]
      rw [← Finset.sum_filter, Finset.filter_univ_mem]
    rw [e]
    refine (key _ (fun x => ?_) (fun x => sq_nonneg _) T fun x hx => (hT x hx).1).trans hCC
    have a1 : 0 ≤ ((Y (x + (1, 0)) - Y x) / h) ^ 4 := by positivity
    have a2 : 0 ≤ ((Y (x + (0, 1)) - Y x) / h) ^ 4 := by positivity
    linarith [sq_nonneg (edgeU M (4 - d) * Y x)]

private lemma solve_mass_tri {h A B : ℝ} {f g : Site N → ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hf : latMass h f ≤ A ^ 2) (hg : latMass h g ≤ B ^ 2) :
    latMass h (fun x => f x + g x) ≤ (A + B) ^ 2 :=
  solve_mass_abs_le (g := fun x => |f x| + |g x|) (fun _ => (abs_add_le _ _).trans (le_abs_self _))
    (solve_mass_add hA hB hf hg)

private lemma solve_mass_abs {h A : ℝ} {f : Site N → ℝ} (hf : latMass h f ≤ A ^ 2) :
    latMass h (fun x => |f x|) ≤ A ^ 2 :=
  solve_mass_abs_le (fun _ => (abs_abs _).le) hf

private lemma solve_mass_sum {h A : ℝ} {f : Fin 4 → Site N → ℝ}
    (hf : ∀ i, latMass h (f i) ≤ A ^ 2) :
    latMass h (fun x => ∑ i, f i x) ≤ (4 * A) ^ 2 :=
  solve_mass_abs_le (g := fun x => ∑ i, |f i x|) (fun _ =>
    (Finset.abs_sum_le_sum_abs _ _).trans (le_abs_self _)) (solve_mass_four hf)

/-- The number of sites of the unit disk. -/
private lemma solve_disk_card {h : ℝ} (hh : 0 < h) (hh1 : h ≤ 1 / 4) :
    h ^ 2 * ((Finset.univ.filter fun x : Site N =>
      h * (|((cen x).1 : ℝ)| + |((cen x).2 : ℝ)|) ≤ 3 / 4).card : ℝ) ≤ 4 := by
  classical
  set T := Finset.univ.filter fun x : Site N =>
      h * (|((cen x).1 : ℝ)| + |((cen x).2 : ℝ)|) ≤ 3 / 4
  have h1 := solve_count (a := 3 / 4 / h) (b := 3 / 4 / h) (by positivity) (by positivity)
    (T.image cen) (fun z hz => by
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hz
      have h2 := (Finset.mem_filter.1 hx).2
      rw [le_div_iff₀ hh, le_div_iff₀ hh]
      have h3 := mul_le_mul_of_nonneg_left (abs_add_le ((cen x).1 : ℝ) (cen x).2) hh.le
      have h4 := mul_le_mul_of_nonneg_left (abs_sub ((cen x).1 : ℝ) (cen x).2) hh.le
      constructor <;> linarith)
  rw [Finset.card_image_of_injective _ solve_cen_inj] at h1
  have h2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg h)
  refine h2.trans ?_
  have e : h ^ 2 * ((2 * (3 / 4 / h) + 1) * (2 * (3 / 4 / h) + 1)) = (3 / 2 + h) ^ 2 := by
    field_simp; ring
  rw [e]
  nlinarith

/-- The value at the centre: the perturbation of the profile is small there, for `|d|/h² ≤ D`. -/
private lemma solve_value {Cb Kp D : ℝ} (hCb : 0 < Cb) (hKp : 1 ≤ Kp) (hD : 0 ≤ D) :
    ∃ C ε₁ : ℝ, 0 < C ∧ 0 < ε₁ ∧
    ∀ (N : ℕ) [NeZero N] (M d ε : ℝ) (X Θ V φ δ : Site N → ℝ), 1 ≤ M → 0 < edgeU M (4 - d) →
      0 < packH M d → packH M d ≤ 1 / 4 → 6 ≤ packH M d * N → |d / packH M d ^ 2| ≤ D →
      BackgroundOK Cb M d X → (∀ x, |packY M d X x| ≤ 1 / 100) → (∀ x, |Θ x| ≤ 2) →
      (∀ x, |V x| ≤ 1) → 0 ≤ ε → ε ≤ ε₁ → latH1 (packH M d) δ ≤ ε ^ 2 → (∀ x, |φ x| ≤ 1) →
      (∀ x i, |φ (x + solve_stp i) - φ x| ≤ Kp * packH M d) →
      (∀ x : Site N, packH M d * (|((cen x).1 : ℝ)| + |((cen x).2 : ℝ)|) ≤ 3 / 4 →
        packOp M d X (fun y => Real.exp (packY M d X y) * (φ y + δ y)) x +
            Θ x * (Real.exp (packY M d X x) * (φ x + δ x)) = 0 ∧
          latLap (packH M d) φ x = (1 - V x) * φ x) → δ 0 ^ 2 ≤ C * ε := by
  classical
  obtain ⟨S, K, hK, h01, hS1, hS0, hb1, hb2⟩ := solve_bump
  obtain ⟨CL, hCL, HL⟩ := solve_lady
  set K₁ : ℝ := 4 * K with hK₁
  set K₂ : ℝ := 32 * K ^ 2 with hK₂
  set A₀ : ℝ := 2 * (1 + Cb) with hA₀
  set B₀ : ℝ := 2 * (D + 2) + 3 * (1 + Cb) with hB₀
  have hK0 : 0 < K := by linarith
  have hA0 : 0 < A₀ := by positivity
  have hB0 : 0 < B₀ := by positivity
  set P : ℝ := (K₂ + 1) * 1 + K₁ * (4 * 1) + 4 * (Kp * (A₀ * 2) + K₁ * (A₀ * (CL * 1))) + B₀ + 2 * 2
    with hP
  have hP1 : 1 ≤ P ∧ B₀ ≤ P ∧ A₀ ≤ P := by
    have a1 : 0 < K₁ * (A₀ * (CL * 1)) := by positivity
    have a2 : A₀ ≤ Kp * A₀ := le_mul_of_one_le_left hA0.le hKp
    have a3 : 0 < K₁ := by positivity
    have a4 : 0 < K₂ := by positivity
    refine ⟨?_, ?_, ?_⟩ <;> linarith
  obtain ⟨C, hC, HS⟩ := solve_sup hP1.1
  set C₁ : ℝ := 2 + 4 * K₁ ^ 2 with hC₁
  have hC₁1 : 1 ≤ C₁ := by nlinarith [sq_nonneg K₁]
  refine ⟨C * C₁, C₁⁻¹, by positivity, by positivity, ?_⟩
  intro N _ M d ε X Θ V φ δ hM hu hh hh4 hN hd1 hX hY hΘ hV hε hε1 hδ hφ hφ' heq
  have hYeq := packY_eq hM hu X
  set h := packH M d with hhdef
  set Y := packY M d X with hYdef
  set u := edgeU M (4 - d) with hudef
  have hh1 : h ≤ 1 := by linarith
  have hN1 : 1 ≤ h * N := by linarith
  have hεC : C₁ * ε ≤ 1 := by
    have := mul_le_mul_of_nonneg_left hε1 (by linarith : 0 ≤ C₁)
    rwa [mul_inv_cancel₀ (by linarith : C₁ ≠ 0)] at this
  have hε1' : ε ≤ 1 := le_trans (le_mul_of_one_le_left hε hC₁1) hεC
  have hδ1 : latH1 h δ ≤ 1 ^ 2 := hδ.trans (pow_le_pow_left₀ hε hε1' 2)
  set T := Finset.univ.filter fun x : Site N =>
      h * (|((cen x).1 : ℝ)| + |((cen x).2 : ℝ)|) ≤ 3 / 4 with hT
  have hTm : ∀ x, x ∈ T ↔ h * (|((cen x).1 : ℝ)| + |((cen x).2 : ℝ)|) ≤ 3 / 4 := fun x => by
    rw [hT, Finset.mem_filter]; exact and_iff_right (Finset.mem_univ x)
  obtain ⟨hA4, hV2, hQ2⟩ := solve_local hCb.le hX (T := T) (fun x hx => by
    have := solve_near hh hh4 hN x ((hTm x).1 hx)
    exact ⟨this.1, fun i => (this.2 i).1⟩)
  rw [← hhdef, ← hYdef] at hA4 hQ2
  rw [← hhdef, ← hYdef, ← hudef] at hV2
  -- the cutoff
  set F : ℤ × ℤ → ℝ := solve_cutoff S h (1 / 2) (1 / 2) with hF
  set χ : Site N → ℝ := fun x => F (cen x) with hχ
  have hFs : ∀ z : ℤ × ℤ, F z ≠ 0 → h * (|(z.1 : ℝ)| + |(z.2 : ℝ)|) ≤ 3 / 8 := fun z hz => by
    obtain ⟨h1, h2⟩ := (solve_cut_val hS1 hS0 hh one_half_pos one_half_pos z).2 hz
    exact solve_diag z h hh (by linarith) (by linarith)
  have hlift : ∀ (x : Site N) i, F (cen (x + solve_stp i)) = F (cen x + solve_stp i) := by
    refine solve_lift (F := F) (R := 1 / h) (fun z hz => ?_) ?_
    · by_contra hne
      have := hFs z hne
      rw [div_le_iff₀ hh] at hz
      linarith
    · rw [show 2 * (1 / h) + 4 = (2 + 4 * h) / h by field_simp, div_le_iff₀ hh]
      linarith
  have hcut := fun z => solve_cut hK h01 hb1 hb2 hh hh1 (le_refl (1 / 2)) (le_refl (1 / 2)) z
  have hχ0 : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1 := fun x => (hcut (cen x)).1
  have hχ1 : ∀ x i, |χ (x + solve_stp i) - χ x| ≤ K₁ * h := fun x i => by
    simp only [hχ]; rw [hlift]; exact (hcut (cen x)).2.1 i
  have hχ2 : ∀ x, |(h ^ 2)⁻¹ * ∑ i, (χ x - χ (x + solve_stp i))| ≤ K₂ := fun x => by
    simp only [hχ, hlift]; exact (hcut (cen x)).2.2
  have hχT : ∀ x ∉ T, χ x = 0 := fun x hx => by
    by_contra hne
    exact hx ((hTm x).2 ((hFs _ hne).trans (by norm_num)))
  have hχ00 : χ 0 = 1 := by
    refine (solve_cut_val hS1 hS0 hh one_half_pos one_half_pos (cen (0 : Site N))).1 ?_ ?_ <;>
      rw [solve_cen_zero] <;> simp
  have hχa : ∀ x, |χ x| ≤ 1 := fun x => by rw [abs_of_nonneg (hχ0 x).1]; exact (hχ0 x).2
  set f : Site N → ℝ := fun x => χ x * δ x with hf
  have hfH : latH1 h f ≤ (C₁ * ε) ^ 2 := by
    have h1 := solve_h1_mul (K := K₁) hχa (fun x => ⟨hχ1 x 0, hχ1 x 1⟩) δ
    refine h1.trans ((mul_le_mul_of_nonneg_left hδ (by linarith)).trans ?_)
    rw [← hC₁, mul_pow C₁]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg ε)
    rw [sq]
    exact le_mul_of_one_le_left (by linarith) hC₁1
  -- the coefficients
  set r : Site N → ℝ := fun x => if x ∈ T then 1 else 0 with hr
  set A : Fin 4 → Site N → ℝ := fun i x =>
    if x ∈ T then 2 * |(Y (x + solve_stp i) - Y x) / h| else 0 with hA
  set v₁ : Site N → ℝ := fun x => if x ∈ T then u * Y x else 0 with hv₁
  set q₁ : Site N → ℝ := fun x => if x ∈ T then packQ h Y x else 0 with hq₁
  set b : Site N → ℝ := fun x => (D + 2) * r x + (|v₁ x| + 2 * |q₁ x|) with hb
  have hr4 : h ^ 2 * ∑ x, r x ^ 4 ≤ 2 ^ 4 := by
    have e : ∑ x, r x ^ 4 = (T.card : ℝ) := by
      simp only [hr, ite_pow, one_pow, zero_pow (by norm_num : (4 : ℕ) ≠ 0)]
      rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [e]
    exact (solve_disk_card hh hh4).trans (by norm_num)
  have hr2 : latMass h r ≤ 2 ^ 2 := by
    have e : ∑ x, r x ^ 2 = (T.card : ℝ) := by
      simp only [hr, ite_pow, one_pow, zero_pow (by norm_num : (2 : ℕ) ≠ 0)]
      rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [latMass, e]
    exact (solve_disk_card hh hh4).trans (by norm_num)
  have hbm : latMass h b ≤ B₀ ^ 2 := by
    have h1 := solve_mass_tri (by positivity) (by positivity) (solve_mass_smul_le (r := D + 2) hr2)
      (solve_mass_tri (by positivity) (by positivity) (solve_mass_abs hV2)
        (solve_mass_smul_le (r := 2) (solve_mass_abs hQ2)))
    refine h1.trans (le_of_eq ?_)
    rw [hB₀]; ring
  set g : Fin 4 → Site N → ℝ := fun i x =>
    |Kp * (A i x * r x)| + |K₁ * (A i x * δ (x + solve_stp i))| with hg
  set a : Site N → ℝ := fun x => (K₂ + 1) * |δ x| +
    K₁ * (∑ i, |(δ (x + solve_stp i) - δ x) / h|) + (∑ i, |g i x|) + b x + 2 * r x with ha
  have hδ4 : ∀ i, h ^ 2 * ∑ x, δ (x + solve_stp i) ^ 4 ≤ (CL * 1) ^ 4 := fun i => by
    rw [solve_shift (fun x => δ x ^ 4) (solve_stp i)]
    exact (HL N h hh hh1 hN1 δ).2 1 hδ1
  have ham : latMass h a ≤ P ^ 2 := by
    have hd2 : latMass h δ ≤ 1 ^ 2 := (solve_mass_le h δ).trans hδ1
    refine solve_mass_tri (by positivity) (by positivity) (solve_mass_tri (by positivity)
      (by positivity) (solve_mass_tri (by positivity) (by positivity)
      (solve_mass_tri (by positivity) (by positivity) (solve_mass_smul_le (solve_mass_abs hd2))
        (solve_mass_smul_le (solve_mass_four fun i => solve_mass_diff hh hδ1 i)))
      (solve_mass_four fun i => ?_)) hbm) (solve_mass_smul_le hr2)
    exact solve_mass_tri (by positivity) (by positivity)
      (solve_mass_abs (solve_mass_smul_le (solve_four_mul (hA4 i) hr4)))
      (solve_mass_abs (solve_mass_smul_le (solve_four_mul (hA4 i) (hδ4 i))))
  have hr0 : ∀ x, 0 ≤ r x := fun x => by simp only [hr]; split_ifs <;> norm_num
  have hb0 : ∀ x, 0 ≤ b x := fun x => by have := hr0 x; positivity
  have key : ∀ x, |f x + latLap h f x| ≤ |a x| + |b x * f x| +
      ∑ i, |A i x * ((f (x + solve_stp i) - f x) / h)| := by
    intro x
    have hcom := solve_comm hh hχ1 hχ2 δ x
    have e0 : f x + latLap h f x = (latLap h (fun y => χ y * δ y) x - χ x * latLap h δ x) +
        χ x * (δ x + latLap h δ x) := by simp only [hf]; ring
    have h0 : 0 ≤ ∑ i, |g i x| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have h1 : 0 ≤ ∑ i, |A i x * ((f (x + solve_stp i) - f x) / h)| :=
      Finset.sum_nonneg fun _ _ => abs_nonneg _
    have h2 := abs_nonneg (δ x)
    have h3 := le_abs_self (a x)
    have h4 := hr0 x
    have h5 := hb0 x
    rw [e0]
    refine (abs_add_le _ _).trans ?_
    have hax : a x = (K₂ + 1) * |δ x| +
      K₁ * (∑ i, |(δ (x + solve_stp i) - δ x) / h|) + (∑ i, |g i x|) + b x + 2 * r x := rfl
    by_cases hx : x ∈ T
    swap
    · rw [hχT x hx, zero_mul] at hcom ⊢
      rw [zero_mul, abs_zero, add_zero]
      have := abs_nonneg (b x * f x)
      linarith
    obtain ⟨q1, q2⟩ := heq x ((hTm x).1 hx)
    have q3 := solve_one_sided hYeq (d / h ^ 2) (fun y => φ y + δ y) x
    set R := (h ^ 2)⁻¹ * ∑ i, (Real.exp (Y (x + solve_stp i) - Y x) - 1 -
      (Y (x + solve_stp i) - Y x)) with hR
    have hRb : |R| ≤ 2 * packQ h Y x := solve_rem hY x
    set E := (h ^ 2)⁻¹ * ∑ i, (Real.exp (Y (x + solve_stp i) - Y x) - 1) *
      ((fun y => φ y + δ y) (x + solve_stp i) - (fun y => φ y + δ y) x) with hE
    have q4 : latLap h (fun y => φ y + δ y) x = E + (d / h ^ 2 + u * Y x + R - Θ x) *
        (φ x + δ x) := by
      have h6 : Real.exp (Y x) * (latLap h (fun y => φ y + δ y) x - E -
          (d / h ^ 2 + u * Y x + R - Θ x) * (φ x + δ x)) = 0 := by
        have h7 : packOp M d X (fun y => Real.exp (Y y) * (φ y + δ y)) x =
          latLap h (fun y => Real.exp (Y y) * (φ y + δ y)) x - (d / h ^ 2 + X x /
            (h * Real.sqrt u)) * (Real.exp (Y x) * (φ x + δ x)) := rfl
        rw [h7] at q1
        linear_combination q1 - q3
      have := (mul_eq_zero.1 h6).resolve_left (Real.exp_pos _).ne'
      linarith
    have q5 : latLap h (fun y => φ y + δ y) x = latLap h φ x + latLap h δ x := by
      simp only [latLap]; ring
    have e1 : χ x * (δ x + latLap h δ x) = χ x * E + (d / h ^ 2 + u * Y x + R - Θ x) *
        (χ x * φ x + f x) + χ x * (δ x - (1 - V x) * φ x) := by
      have : latLap h δ x = E + (d / h ^ 2 + u * Y x + R - Θ x) *
        (φ x + δ x) - (1 - V x) * φ x := by rw [← q2, ← q4, q5]; ring
      rw [this]; simp only [hf]; ring
    have hrx : r x = 1 := ite_eq_left hx
    have hvx : v₁ x = u * Y x := ite_eq_left hx
    have hqx : q₁ x = packQ h Y x := ite_eq_left hx
    have hbx : b x = (D + 2) * r x + (|v₁ x| + 2 * |q₁ x|) := rfl
    have hqb : |d / h ^ 2 + u * Y x + R - Θ x| ≤ b x := by
      have a2 := le_abs_self (packQ h Y x)
      rw [hbx, hrx, hvx, hqx]
      refine (abs_sub _ _).trans ?_
      have := abs_add_three (d / h ^ 2) (u * Y x) R
      linarith [hΘ x]
    have t1 : |χ x * E| ≤ (∑ i, |g i x|) +
        ∑ i, |A i x * ((f (x + solve_stp i) - f x) / h)| := by
      have e2 : χ x * E = ∑ i, (Real.exp (Y (x + solve_stp i) - Y x) - 1) / h *
          (χ x * ((φ (x + solve_stp i) + δ (x + solve_stp i)) - (φ x + δ x)) / h) := by
        rw [hE, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        field_simp
      rw [e2, ← Finset.sum_add_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      have hAx : A i x = 2 * |(Y (x + solve_stp i) - Y x) / h| := ite_eq_left hx
      have hA0' : 0 ≤ A i x := by rw [hAx]; positivity
      have b1 : |(Real.exp (Y (x + solve_stp i) - Y x) - 1) / h| ≤ A i x := by
        rw [hAx, abs_div, abs_div, abs_of_pos hh, ← mul_div_assoc]
        exact div_le_div_of_nonneg_right (solve_exp_sub hY x _) hh.le
      have e3 : χ x * ((φ (x + solve_stp i) + δ (x + solve_stp i)) - (φ x + δ x)) / h =
          χ x * ((φ (x + solve_stp i) - φ x) / h) + (f (x + solve_stp i) - f x) / h -
            (χ (x + solve_stp i) - χ x) / h * δ (x + solve_stp i) := by
        simp only [hf]; ring
      have b2 : |χ x * ((φ (x + solve_stp i) - φ x) / h)| ≤ Kp := by
        rw [abs_mul, abs_div, abs_of_pos hh]
        refine (mul_le_of_le_one_left (by positivity) (hχa x)).trans ?_
        rw [div_le_iff₀ hh]; exact hφ' x i
      have b3 : |(χ (x + solve_stp i) - χ x) / h * δ (x + solve_stp i)| ≤
          K₁ * |δ (x + solve_stp i)| := by
        rw [abs_mul, abs_div, abs_of_pos hh]
        refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
        rw [div_le_iff₀ hh]; exact hχ1 x i
      rw [abs_mul, e3]
      have b4 := abs_sub (χ x * ((φ (x + solve_stp i) - φ x) / h) + (f (x + solve_stp i) - f x) / h)
        ((χ (x + solve_stp i) - χ x) / h * δ (x + solve_stp i))
      have b5 := abs_add_le (χ x * ((φ (x + solve_stp i) - φ x) / h))
        ((f (x + solve_stp i) - f x) / h)
      have b6 : A i x * (Kp + K₁ * |δ (x + solve_stp i)|) = |Kp * (A i x * r x)| +
          |K₁ * (A i x * δ (x + solve_stp i))| := by
        rw [hrx, abs_mul Kp, abs_mul K₁, abs_mul (A i x), abs_mul (A i x), abs_one,
          abs_of_nonneg hA0', abs_of_pos (by linarith : 0 < Kp), abs_of_pos (by positivity :
              0 < K₁)]
        ring
      refine (mul_le_mul b1 (b4.trans (add_le_add_left b5 _)) (abs_nonneg _) hA0').trans ?_
      have b7 : |g i x| = A i x * (Kp + K₁ * |δ (x + solve_stp i)|) := by
        rw [b6]; exact abs_of_nonneg (by positivity)
      rw [b7, abs_mul (A i x), abs_of_nonneg hA0']
      have b8 := mul_le_mul_of_nonneg_left (add_le_add b2 b3) hA0'
      linarith
    have t2 : |(d / h ^ 2 + u * Y x + R - Θ x) * (χ x * φ x + f x)| ≤ b x + |b x * f x| := by
      rw [abs_mul, abs_mul, abs_of_nonneg h5]
      have b1 : |χ x * φ x| ≤ 1 := by
        rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) (hχa x)).trans (hφ x)
      have b2 := (abs_add_le (χ x * φ x) (f x)).trans (add_le_add_left b1 _)
      refine (mul_le_mul hqb b2 (abs_nonneg _) h5).trans (le_of_eq (by ring))
    have t3 : |χ x * (δ x - (1 - V x) * φ x)| ≤ |δ x| + 2 := by
      rw [abs_mul]
      refine (mul_le_of_le_one_left (abs_nonneg _) (hχa x)).trans ((abs_sub _ _).trans ?_)
      have b1 : |1 - V x| ≤ 2 := (abs_sub _ _).trans (by rw [abs_one]; linarith [hV x])
      have b2 := mul_le_mul b1 (hφ x) (abs_nonneg _) zero_le_two
      rw [abs_mul]; linarith
    rw [e1]
    refine (add_le_add hcom (abs_add_three _ _ _)).trans ?_
    linarith
  have hfin := HS N h (C₁ * ε) f a b A hh hh1 hN1 (by positivity) hεC hfH ham
    (hbm.trans (pow_le_pow_left₀ hB0.le hP1.2.1 2))
    (fun i => (hA4 i).trans (pow_le_pow_left₀ hA0.le hP1.2.2 4)) key 0
  have e : f 0 = δ 0 := by simp only [hf]; rw [hχ00, one_mul]
  rw [e] at hfin
  linarith

/-! ### The witness -/

omit [NeZero N] in
/-- The difference of the solution along a step. -/
private lemma solve_step_bound {h : ℝ} (hh : 0 < h) (hh1 : h ≤ 1) {Y W : Site N → ℝ}
    (hY : ∀ x, |Y x| ≤ 1 / 100) (hW : ∀ x, 0 < W x)
    (hWs : ∀ x i, |Real.log (W (x + solve_stp i)) - Real.log (W x)| ≤ h) (G : Site N → ℝ)
    (x : Site N) (i : Fin 4) :
    |(Real.exp (Y (x + solve_stp i)) * ((W (x + solve_stp i))⁻¹ * G (x + solve_stp i)) -
      Real.exp (Y x) * ((W x)⁻¹ * G x)) / h| ≤
      (W x)⁻¹ * (4 * (|(G (x + solve_stp i) - G x) / h| +
        (|G x| + |G x * ((Y (x + solve_stp i) - Y x) / h)|))) := by
  set y := x + solve_stp i
  have hx := inv_pos.2 (hW x)
  have h1 := solve_inv_slow hh1 hW hWs x i
  have h2 : (W y)⁻¹ ≤ 3 * (W x)⁻¹ := by
    have := (abs_le.1 h1).2
    have := mul_le_mul_of_nonneg_right hh1 hx.le
    linarith
  have hy := inv_pos.2 (hW y)
  have ex := Real.exp_pos (Y x)
  have ey := Real.exp_pos (Y y)
  have hx1 := (solve_exp_le (hY x)).1
  have hy1 := (solve_exp_le (hY y)).1
  have h3 : |Real.exp (Y y) - Real.exp (Y x)| ≤ 4 * |Y y - Y x| := by
    have e : Real.exp (Y y) - Real.exp (Y x) = Real.exp (Y x) * (Real.exp (Y y - Y x) - 1) := by
      rw [mul_sub, ← Real.exp_add, mul_one]; ring_nf
    rw [e, abs_mul, abs_of_pos ex]
    have := mul_le_mul (hx1.trans (by norm_num : (1.0102 : ℝ) ≤ 2)) (solve_exp_sub hY x y)
      (abs_nonneg _) zero_le_two
    linarith
  have e : Real.exp (Y y) * ((W y)⁻¹ * G y) - Real.exp (Y x) * ((W x)⁻¹ * G x) =
      Real.exp (Y y) * (W y)⁻¹ * (G y - G x) + Real.exp (Y y) * ((W y)⁻¹ - (W x)⁻¹) * G x +
        (Real.exp (Y y) - Real.exp (Y x)) * (W x)⁻¹ * G x := by ring
  rw [abs_div, abs_of_pos hh, div_le_iff₀ hh, e]
  refine (abs_add_three _ _ _).trans ?_
  have t1 : |Real.exp (Y y) * (W y)⁻¹ * (G y - G x)| ≤ 4 * (W x)⁻¹ * |G y - G x| := by
    rw [abs_mul, abs_of_pos (mul_pos ey hy)]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    have := mul_le_mul hy1 h2 hy.le (by norm_num)
    linarith
  have t2 : |Real.exp (Y y) * ((W y)⁻¹ - (W x)⁻¹) * G x| ≤ 4 * (h * (W x)⁻¹) * |G x| := by
    rw [abs_mul, abs_mul, abs_of_pos ey]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    have h4 := mul_le_mul hy1 h1 (abs_nonneg _) (by norm_num)
    have : 0 ≤ h * (W x)⁻¹ := by positivity
    linarith
  have t3 : |(Real.exp (Y y) - Real.exp (Y x)) * (W x)⁻¹ * G x| ≤
      4 * |Y y - Y x| * (W x)⁻¹ * |G x| := by
    rw [abs_mul, abs_mul, abs_of_pos hx]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h3 hx.le) (abs_nonneg _)
  have e2 : (W x)⁻¹ * (4 * (|(G y - G x) / h| + (|G x| + |G x * ((Y y - Y x) / h)|))) * h =
      4 * (W x)⁻¹ * |G y - G x| + 4 * (h * (W x)⁻¹) * |G x| +
        4 * |Y y - Y x| * (W x)⁻¹ * |G x| := by
    rw [abs_mul, abs_div, abs_div, abs_of_pos hh]
    field_simp
    ring
  rw [e2]
  linarith

/-- The witness of (45.2) [eq:P42] built from a solution on the inner rectangle. -/
private lemma solve_witness {S : ℝ → ℝ} {K : ℝ} (hK : 1 ≤ K) (h01 : ∀ s, 0 ≤ S s ∧ S s ≤ 1)
    (hS1 : ∀ s, |s| ≤ 2 / 3 → S s = 1) (hS0 : ∀ s, 3 / 4 ≤ |s| → S s = 0)
    (hb1 : ∀ s t, |S (s + t) - S s| ≤ K * |t|)
    (hb2 : ∀ s t, |S (s + t) + S (s - t) - 2 * S s| ≤ K * t ^ 2) {M d a B ω τ : ℝ}
    {X X' Θ₀ Θ₁ W G : Site N → ℝ} (hh : 0 < packH M d) (hh1 : packH M d ≤ 1 / 8)
    (hu : 65536 ≤ edgeU M (4 - d)) (hN : 16 * Real.sqrt (edgeU M (4 - d)) ≤ packH M d * N)
    (hY : ∀ x, |packY M d X x| ≤ 1 / 100) (hW : ∀ x, 1 ≤ W x)
    (hWs : ∀ x i, |Real.log (W (x + solve_stp i)) - Real.log (W x)| ≤ packH M d)
    (hω : 0 ≤ ω) (hτ : 0 ≤ τ)
    (hfar : ∀ x : Site N, packH M d * |((cen x).1 + (cen x).2 : ℝ)| ≤
        2 * Real.sqrt (edgeU M (4 - d)) → packH M d * |((cen x).1 - (cen x).2 : ℝ)| ≤
        2 * Real.sqrt (edgeU M (4 - d)) →
      (Real.sqrt (edgeU M (4 - d)) / 2 ≤ packH M d * |((cen x).1 + (cen x).2 : ℝ)| ∨
        Real.sqrt (Real.sqrt (edgeU M (4 - d))) / 2 ≤
          packH M d * |((cen x).1 - (cen x).2 : ℝ)|) → (W x)⁻¹ ≤ ω)
    (heq : ∀ x : Site N, packH M d * |((cen x).1 + (cen x).2 : ℝ)| ≤
        Real.sqrt (edgeU M (4 - d)) - 4 → packH M d * |((cen x).1 - (cen x).2 : ℝ)| ≤
        Real.sqrt (Real.sqrt (edgeU M (4 - d))) - 4 →
      packOp M d X (fun y => Real.exp (packY M d X y) * ((W y)⁻¹ * G y)) x +
        Θ₀ x * (Real.exp (packY M d X x) * ((W x)⁻¹ * G x)) = 0)
    (hX' : ∀ f x, packOp M d X' f x = packOp M d X f x + (Θ₀ x + Θ₁ x) * f x)
    (hΘ : ∀ x, |Θ₁ x| ≤ τ) (ha : 0 ≤ a) (haB : a ≤ B) (hG : latH1 (packH M d) G ≤ a ^ 2)
    (hGY : ∀ i, latMass (packH M d) (fun x => G x *
      ((packY M d X (x + solve_stp i) - packY M d X x) / packH M d)) ≤ B ^ 2)
    (h0 : 1 / 2 ≤ Real.exp (packY M d X 0) * ((W 0)⁻¹ * G 0)) :
    ∃ ψ, SuppIn (innerSq M d 1) ψ ∧ ψ 0 = 1 ∧ latH1 (packH M d) ψ ≤ (400 * K * B) ^ 2 ∧
      latMass (packH M d) (packOp M d X' ψ) ≤ (600 * K ^ 2 * (ω + τ) * B) ^ 2 := by
  set h := packH M d with hhdef
  set Y := packY M d X with hYdef
  set u := edgeU M (4 - d) with hudef
  set sq1 := Real.sqrt u with hsq1
  set sq2 := Real.sqrt sq1 with hsq2
  have hu1 : 256 ≤ sq1 := Real.le_sqrt_of_sq_le (by linarith)
  have hu2 : 16 ≤ sq2 := Real.le_sqrt_of_sq_le (by linarith)
  have hu21 : sq2 ≤ sq1 := Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
  have hh1' : h ≤ 1 := by linarith
  have hB : 0 ≤ B := ha.trans haB
  have hK0 : 0 < K := by linarith
  have hW0 : ∀ x, 0 < W x := fun x => one_pos.trans_le (hW x)
  have hWi : ∀ x, 0 < (W x)⁻¹ := fun x => inv_pos.2 (hW0 x)
  have hW1 : ∀ x, (W x)⁻¹ ≤ 1 := fun x => inv_le_one_of_one_le₀ (hW x)
  set w : Site N → ℝ := fun y => Real.exp (Y y) * ((W y)⁻¹ * G y) with hw
  set H : Fin 4 → Site N → ℝ := fun i x => 4 * (|(G (x + solve_stp i) - G x) / h| +
        (|G x| + |G x * ((Y (x + solve_stp i) - Y x) / h)|)) with hH
  have hstep : ∀ x i, |(w (x + solve_stp i) - w x) / h| ≤ (W x)⁻¹ * H i x := fun x i =>
    solve_step_bound hh hh1' hY hW0 hWs G x i
  have hH0 : ∀ i x, 0 ≤ H i x := fun i x => by simp only [hH]; positivity
  have hGm : latMass h G ≤ B ^ 2 :=
    ((solve_mass_le h G).trans hG).trans (pow_le_pow_left₀ ha haB 2)
  have hHm : ∀ i, latMass h (H i) ≤ (4 * (B + (B + B))) ^ 2 := fun i =>
    solve_mass_smul_le (solve_mass_tri hB (by positivity)
      (solve_mass_abs ((solve_mass_diff hh hG i).trans (pow_le_pow_left₀ ha haB 2)))
      (solve_mass_tri hB hB (solve_mass_abs hGm) (solve_mass_abs (hGY i))))
  have hwb : ∀ x, |w x| ≤ (W x)⁻¹ * (2 * |G x|) := fun x => by
    simp only [hw]
    rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos (hWi x)]
    have := mul_le_mul_of_nonneg_right ((solve_exp_le (hY x)).1.trans
      (by norm_num : (1.0102 : ℝ) ≤ 2)) (mul_nonneg (hWi x).le (abs_nonneg (G x)))
    linarith
  have hwb1 : ∀ x, |w x| ≤ 2 * |G x| := fun x =>
    (hwb x).trans (mul_le_of_le_one_left (by positivity) (hW1 x))
  have hG2 : latMass h (fun x => 2 * |G x|) ≤ (2 * B) ^ 2 := solve_mass_smul_le (solve_mass_abs hGm)
  -- the cutoff
  set F : ℤ × ℤ → ℝ := solve_cutoff S h sq1 sq2 with hF
  set κ : Site N → ℝ := fun x => F (cen x) with hκ
  have hval := fun z => solve_cut_val hS1 hS0 hh (by linarith : 0 < sq1) (by linarith : 0 < sq2) z
  have hsd : ∀ (z : ℤ × ℤ) (i : Fin 4), |h * |((z + solve_stp i).1 + (z + solve_stp i).2 : ℝ)| -
      (h * |(z.1 + z.2 : ℝ)|)| ≤ h ∧ |h * |((z + solve_stp i).1 - (z + solve_stp i).2 : ℝ)| -
      (h * |(z.1 - z.2 : ℝ)|)| ≤ h := by
    intro z i
    have key : ∀ p q : ℝ, |p - q| ≤ 1 → |h * |p| - (h * |q|)| ≤ h := fun p q hpq => by
      rw [← mul_sub, abs_mul, abs_of_pos hh]
      exact mul_le_of_le_one_right hh.le ((abs_abs_sub_abs_le p q).trans hpq)
    exact ⟨key _ _ (solve_step_diag z i).1, key _ _ (solve_step_diag z i).2.1⟩
  have hlift : ∀ (x : Site N) i, F (cen (x + solve_stp i)) = F (cen x + solve_stp i) := by
    refine solve_lift (F := F) (R := sq1 / h) (fun z hz => ?_) ?_
    · by_contra hne
      obtain ⟨b1, b2⟩ := (hval z).2 hne
      have := solve_diag z h hh (a := 3 / 4 * sq1) b1.le (by linarith)
      rw [div_le_iff₀ hh] at hz
      linarith
    · rw [show 2 * (sq1 / h) + 4 = (2 * sq1 + 4 * h) / h by field_simp, div_le_iff₀ hh]
      linarith
  have hcut := fun z => solve_cut hK h01 hb1 hb2 hh hh1' (by linarith : 1 / 2 ≤ sq1)
    (by linarith : 1 / 2 ≤ sq2) z
  have hκa : ∀ x, |κ x| ≤ 1 := fun x => by
    rw [abs_of_nonneg (hcut (cen x)).1.1]; exact (hcut (cen x)).1.2
  have hκ1 : ∀ x i, |κ (x + solve_stp i) - κ x| ≤ 4 * K * h := fun x i => by
    simp only [hκ]; rw [hlift]; exact (hcut (cen x)).2.1 i
  have hκ2 : ∀ x, |(h ^ 2)⁻¹ * ∑ i, (κ x - κ (x + solve_stp i))| ≤ 32 * K ^ 2 := fun x => by
    simp only [hκ, hlift]; exact (hcut (cen x)).2.2
  have hκ0 : κ 0 = 1 := by
    refine (hval (cen (0 : Site N))).1 ?_ ?_ <;> rw [solve_cen_zero] <;>
      simp only [Prod.fst_zero, Int.cast_zero, Prod.snd_zero, add_zero, sub_self, abs_zero,
        mul_zero] <;> positivity
  have hcase : ∀ x, (∀ i, κ (x + solve_stp i) = κ x) ∨ (W x)⁻¹ ≤ ω := by
    intro x
    by_cases hf : sq1 / 2 ≤ h * |((cen x).1 + (cen x).2 : ℝ)| ∨
        sq2 / 2 ≤ h * |((cen x).1 - (cen x).2 : ℝ)|
    · by_cases hall : ∀ i, κ (x + solve_stp i) = κ x
      · exact Or.inl hall
      · refine Or.inr ?_
        obtain ⟨i, hi⟩ := not_forall.1 hall
        have b := hsd (cen x) i
        rw [abs_le, abs_le] at b
        by_cases h1 : κ x = 0
        · rw [h1] at hi
          have h2 : F (cen x + solve_stp i) ≠ 0 := by rw [← hlift]; exact hi
          obtain ⟨b1, b2⟩ := (hval _).2 h2
          exact hfar x (by linarith [b.1.1]) (by linarith [b.2.1]) hf
        · obtain ⟨b1, b2⟩ := (hval _).2 h1
          exact hfar x (by linarith) (by linarith) hf
    · left
      rw [not_or, not_le, not_le] at hf
      intro i
      have b := hsd (cen x) i
      rw [abs_le, abs_le] at b
      have c1 : κ x = 1 := (hval _).1 (by linarith) (by linarith)
      have c2 : κ (x + solve_stp i) = 1 := by
        simp only [hκ]; rw [hlift]
        exact (hval _).1 (by linarith [b.1.2]) (by linarith [b.2.2])
      rw [c1, c2]
  -- the commutator
  set E : Site N → ℝ := fun x => latLap h (fun y => κ y * w y) x - κ x * latLap h w x with hE
  have hEb : ∀ x, |E x| ≤ ω * (32 * K ^ 2 * (2 * |G x|) + 4 * K * ∑ i, H i x) := by
    intro x
    have hs0 : 0 ≤ ∑ i, H i x := Finset.sum_nonneg fun i _ => hH0 i x
    have hp : 0 ≤ 32 * K ^ 2 * (2 * |G x|) + 4 * K * ∑ i, H i x := by positivity
    rcases hcase x with h1 | h1
    · have : E x = 0 := by
        have e : E x = (h ^ 2)⁻¹ * ∑ i, (κ x - κ (x + solve_stp i)) * w (x + solve_stp i) := by
          simp only [hE]
          rw [solve_lap, solve_lap]
          simp only [Fin.sum_univ_four]
          ring
        rw [e, Finset.sum_eq_zero fun i _ => by rw [h1 i, sub_self, zero_mul], mul_zero]
      rw [this, abs_zero]
      positivity
    · refine (solve_comm hh hκ1 hκ2 w x).trans (le_trans ?_ (mul_le_mul_of_nonneg_right h1 hp))
      have c1 := mul_le_mul_of_nonneg_left (hwb x) (by positivity : 0 ≤ 32 * K ^ 2)
      have c2 := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
        hstep x i) (by positivity : 0 ≤ 4 * K)
      rw [← Finset.mul_sum] at c2
      linarith
  have hEm : latMass h E ≤ (ω * (32 * K ^ 2 * (2 * B) + 4 * K * (4 * (4 * (B + (B + B)))))) ^ 2 :=
    solve_mass_abs_le (g := fun x => ω * (32 * K ^ 2 * (2 * |G x|) + 4 * K * ∑ i, H i x))
      (fun x => (hEb x).trans (le_abs_self _)) (solve_mass_smul_le (solve_mass_tri (by positivity)
        (by positivity) (solve_mass_smul_le hG2) (solve_mass_smul_le (solve_mass_sum hHm))))
  have hres : ∀ x, packOp M d X' (fun y => κ y * w y) x = E x + Θ₁ x * (κ x * w x) := by
    intro x
    have h1 : κ x * (packOp M d X w x + Θ₀ x * w x) = 0 := by
      by_cases h2 : κ x = 0
      · rw [h2, zero_mul]
      · obtain ⟨b1, b2⟩ := (hval _).2 h2
        rw [heq x (by linarith) (by linarith), mul_zero]
    rw [hX']
    simp only [packOp, hE, ← hhdef] at h1 ⊢
    linear_combination h1
  set w₀ := w 0 with hw0
  have hw0' : 0 < w₀ := by linarith
  have hwi : w₀⁻¹ ≤ 2 := by
    have := inv_anti₀ one_half_pos h0
    rwa [one_div, inv_inv] at this
  have hwi0 : 0 < w₀⁻¹ := inv_pos.2 hw0'
  refine ⟨fun x => w₀⁻¹ * (κ x * w x), fun x hx => ?_, ?_, ?_, ?_⟩
  · by_contra hne
    refine hx ?_
    obtain ⟨b1, b2⟩ := (hval _).2 (left_ne_zero_of_mul (right_ne_zero_of_mul hne))
    have b3 := solve_diag (cen x) h hh (a := 3 / 4 * sq1) b1.le (by linarith)
    have b4 := mul_nonneg hh.le (abs_nonneg ((cen x).1 : ℝ))
    have b5 := mul_nonneg hh.le (abs_nonneg ((cen x).2 : ℝ))
    exact ⟨show h * |((cen x).1 : ℝ)| ≤ 4 * sq1 - 1 by linarith,
      show h * |((cen x).2 : ℝ)| ≤ 4 * sq1 - 1 by linarith⟩
  · simp only
    rw [hκ0, one_mul, inv_mul_cancel₀ hw0'.ne']
  · have c1 : latH1 h w ≤ 292 * B ^ 2 := by
      have c2 : latMass h w ≤ (2 * B) ^ 2 :=
        solve_mass_abs_le (g := fun x => 2 * |G x|) (fun x => (hwb1 x).trans (le_abs_self _)) hG2
      have c3 : ∀ i, latMass h (fun x => (w (x + solve_stp i) - w x) / h) ≤
          (4 * (B + (B + B))) ^ 2 := fun i =>
        solve_mass_abs_le (g := H i) (fun x => ((hstep x i).trans (mul_le_of_le_one_left (hH0 i x)
          (hW1 x))).trans (le_abs_self _)) (hHm i)
      have c4 : latGrad w = latMass h (fun x => (w (x + solve_stp 0) - w x) / h) +
          latMass h (fun x => (w (x + solve_stp 1) - w x) / h) := by
        simp only [latGrad, latMass, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x _ => ?_
        simp only [solve_stp, Matrix.cons_val]
        field_simp
      have := c3 0
      have := c3 1
      rw [latH1, c4]
      linarith
    have c5 := solve_h1_mul (K := 4 * K) hκa (fun x => ⟨hκ1 x 0, hκ1 x 1⟩) w
    rw [solve_h1_smul]
    have c6 : w₀⁻¹ ^ 2 ≤ 4 := by nlinarith
    have c7 : 1 ≤ K ^ 2 := one_le_pow₀ hK
    have c8 : (2 + 4 * (4 * K) ^ 2) * latH1 h w ≤ (66 * K ^ 2) * (292 * B ^ 2) :=
      mul_le_mul (by nlinarith) c1 (solve_h1_nonneg h w) (by positivity)
    have c9 := mul_le_mul c6 (c5.trans c8) (solve_h1_nonneg h _) (by norm_num)
    refine c9.trans ?_
    have : 0 ≤ K ^ 2 * B ^ 2 := by positivity
    nlinarith
  · have c1 : packOp M d X' (fun x => w₀⁻¹ * (κ x * w x)) =
        fun x => w₀⁻¹ * (E x + Θ₁ x * (κ x * w x)) := by
      funext x
      rw [← hres]
      simp only [packOp, latLap]; ring
    have c2 : latMass h (fun x => Θ₁ x * (κ x * w x)) ≤ (τ * (2 * B)) ^ 2 := by
      refine solve_mass_abs_le (g := fun x => τ * (2 * |G x|)) (fun x => ?_)
        (solve_mass_smul_le hG2)
      refine le_trans ?_ (le_abs_self _)
      rw [abs_mul, abs_mul]
      exact mul_le_mul (hΘ x) ((mul_le_of_le_one_left (abs_nonneg _) (hκa x)).trans (hwb1 x))
        (by positivity) hτ
    rw [c1]
    refine (solve_mass_smul_le (solve_mass_tri (by positivity) (by positivity) hEm c2)).trans ?_
    refine pow_le_pow_left₀ (by positivity) ?_ 2
    have c3 : K ≤ K ^ 2 := by nlinarith
    have c4 : 1 ≤ K ^ 2 := one_le_pow₀ hK
    have c5 : 0 ≤ ω * B := by positivity
    have c6 : 0 ≤ τ * B := by positivity
    refine (mul_le_mul_of_nonneg_right hwi (by positivity)).trans ?_
    have d1 := mul_le_mul_of_nonneg_right c3 c5
    have d2 := mul_le_mul_of_nonneg_right c4 c6
    have d3 := mul_nonneg (sq_nonneg K) c5
    have d4 := mul_nonneg (sq_nonneg K) c6
    linarith

/-! ### Large scales -/

/-- The mesh is small when `|d|` is small and `u` is large. -/
private lemma solve_mesh' {h₀ : ℝ} (hh₀ : 0 < h₀) : ∃ d₁ u₁ : ℝ, 0 < d₁ ∧ d₁ ≤ 1 / 5 ∧ ∀ M d : ℝ,
    1 ≤ M → |d| ≤ d₁ → u₁ ≤ edgeU M (4 - d) → packH M d ≤ h₀ := by
  refine ⟨min (1 / 5) (h₀ ^ 2 / 2), max 1 (32 / h₀ ^ 4), by positivity, min_le_left _ _,
    fun M d hM hda hu => ?_⟩
  have hM0 : 0 < M := by linarith
  have hd' := (le_abs_self d).trans hda
  have hd1 := hd'.trans (min_le_left _ _)
  have hd2 := hd'.trans (min_le_right _ _)
  have e : edgeU M (4 - d) = M * d + Real.log M / (4 * Real.pi) := by
    rw [edgeU, abs_of_nonneg (by linarith)]; ring
  have hs : 0 < Real.sqrt M := Real.sqrt_pos.2 hM0
  have hss := Real.mul_self_sqrt hM0.le
  have hl : Real.log M ≤ 2 * Real.sqrt M := by
    have h1 := Real.log_le_sub_one_of_pos hs
    have h2 := Real.log_sqrt hM0.le
    linarith
  have hl0 := Real.log_nonneg hM
  have hp : Real.log M / (4 * Real.pi) ≤ Real.sqrt M / 4 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have := Real.pi_gt_three
    nlinarith
  have hs1 : 1 ≤ Real.sqrt M := Real.one_le_sqrt.2 hM
  have huM : edgeU M (4 - d) ≤ M := by
    rw [e]
    have := mul_le_mul_of_nonneg_left hd1 hM0.le
    nlinarith
  have hMb : 32 / h₀ ^ 4 ≤ M := (le_max_right _ _).trans (hu.trans huM)
  have h3 : 1 / (4 * Real.sqrt M) ≤ h₀ ^ 2 / 2 := by
    rw [div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ (by positivity)] at hMb
    have h4 : 1 ≤ h₀ ^ 2 * Real.sqrt M := by
      by_contra hcon
      rw [not_le] at hcon
      have h5 : 0 ≤ h₀ ^ 2 * Real.sqrt M := by positivity
      have h6 : M * h₀ ^ 4 = (h₀ ^ 2 * Real.sqrt M) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hM0.le]; ring
      nlinarith
    linarith
  refine Real.sqrt_le_iff.2 ⟨hh₀.le, ?_⟩
  rw [e, div_le_iff₀ hM0]
  have h4 := mul_le_mul_of_nonneg_left hd2 hM0.le
  have h5 := mul_le_mul_of_nonneg_left h3 hM0.le
  have h6 : M * (1 / (4 * Real.sqrt M)) = Real.sqrt M / 4 := by
    rw [mul_one_div, div_eq_div_iff (by positivity) (by norm_num)]
    linear_combination (-4) * hss
  linarith

/-- `solve_mesh'` for `0 ≤ d`. -/
private lemma solve_mesh {h₀ : ℝ} (hh₀ : 0 < h₀) : ∃ d₁ u₁ : ℝ, 0 < d₁ ∧ d₁ ≤ 1 / 5 ∧ ∀ M d : ℝ,
    1 ≤ M →
    0 ≤ d → d ≤ d₁ → u₁ ≤ edgeU M (4 - d) → packH M d ≤ h₀ := by
  obtain ⟨d₁, u₁, hd₁, hd₁', H⟩ := solve_mesh' hh₀
  exact ⟨d₁, u₁, hd₁, hd₁', fun M d hM hd hd' => H M d hM ((abs_of_nonneg hd).le.trans hd')⟩

/-- A negative power beats a constant. -/
private lemma solve_small (C : ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ u₀ : ℝ, ∀ u, u₀ ≤ u →
    C * u ^ (-0.095 : ℝ) ≤ ε := by
  have h1 : Filter.Tendsto (fun u : ℝ => C * u ^ (-0.095 : ℝ)) Filter.atTop (nhds (C * 0)) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 0.095)).const_mul C
  rw [mul_zero] at h1
  obtain ⟨u₀, H⟩ := Filter.eventually_atTop.1 (h1.eventually (gt_mem_nhds hε))
  exact ⟨u₀, fun u hu => (H u hu).le⟩

/-- The exponential of `u^{0.005}` beats a multiple of `u`. -/
private lemma solve_big (C : ℝ) {c : ℝ} (hc : 0 < c) : ∃ u₀ : ℝ, ∀ u, u₀ ≤ u →
    C * u ≤ Real.exp (c * u ^ (0.005 : ℝ)) := by
  have h1 := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 200 c hc).comp
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 0.005))
  have h2 := h1.const_mul C
  rw [mul_zero] at h2
  obtain ⟨u₀, H⟩ := Filter.eventually_atTop.1 (h2.eventually (gt_mem_nhds one_pos))
  refine ⟨max u₀ 0, fun u hu => ?_⟩
  have h3 := (H u ((le_max_left _ _).trans hu)).le
  have hu0 : 0 ≤ u := (le_max_right _ _).trans hu
  simp only [Function.comp_apply] at h3
  rw [← Real.rpow_mul hu0, show (0.005 : ℝ) * 200 = 1 by norm_num, Real.rpow_one, neg_mul,
    Real.exp_neg, ← mul_assoc, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)] at h3
  exact h3

/-! ### The deterministic data -/

/-- The weight, the potential, the cut carrier, the boxes and the control profiles of
§45.3 [sub:packet-3] on the periodic square, with their bounds. -/
structure Solve_Data {J : Type} [Fintype J] (h u ℓ ε K c C : ℝ) (D : Finset (Site N))
    (V W g : Site N → ℝ) (χ β : J → Site N → ℝ) : Prop where
  /-- The weight is at least one. -/
  one_le : ∀ x, 1 ≤ W x
  /-- The weight is slow. -/
  slow : ∀ x i, |Real.log (W (x + solve_stp i)) - Real.log (W x)| ≤ ε * h
  /-- The potential is small. -/
  pot : ∀ x, |V x| ≤ ε
  /-- The mass of the potential. -/
  potMass : latMass h V ≤ C * u ^ (-0.184 : ℝ)
  /-- The weight far from the centre. -/
  far : ∀ x : Site N, h * |((cen x).1 + (cen x).2 : ℝ)| ≤ 2 * Real.sqrt u →
    h * |((cen x).1 - (cen x).2 : ℝ)| ≤ 2 * Real.sqrt u →
      (Real.sqrt u / 2 ≤ h * |((cen x).1 + (cen x).2 : ℝ)| ∨
        Real.sqrt (Real.sqrt u) / 2 ≤ h * |((cen x).1 - (cen x).2 : ℝ)|) →
          (W x)⁻¹ ≤ Real.exp (-(c * u ^ (0.005 : ℝ)))
  /-- The equation of the profile. -/
  prof : ∀ x : Site N, h * |((cen x).1 + (cen x).2 : ℝ)| ≤ Real.sqrt u + 4 →
    h * |((cen x).1 - (cen x).2 : ℝ)| ≤ Real.sqrt (Real.sqrt u) + 4 →
      latLap h (fun y => (W y)⁻¹ * g y) x = (1 - V x) * ((W x)⁻¹ * g x)
  /-- The size of the cut carrier. -/
  size : latH1 h g ≤ (95 * K * u ^ (0.375 : ℝ)) ^ 2
  /-- The cut carrier is at most one. -/
  le_one : ∀ x, |g x| ≤ 1
  /-- The cut carrier is Lipschitz. -/
  lip : ∀ x i, |g (x + solve_stp i) - g x| ≤ 6 * K * h
  /-- The value at the centre. -/
  centre : W 0 = 1 ∧ 0.99 ≤ g 0
  /-- The boxes. -/
  boxes : ∃ (a : J → Site N) (s : ℕ), ControlSystem h ℓ (4096 ^ 2) D a (fun _ => s) (fun _ => s) χ
  /-- The number of the boxes. -/
  card : (Fintype.card J : ℝ) ≤ 9 / ℓ ^ 2 * u ^ (0.75 : ℝ)
  /-- The boxes cover the inner rectangle. -/
  covers : ∀ x : Site N, h * |((cen x).1 + (cen x).2 : ℝ)| ≤ Real.sqrt u - 4 →
    h * |((cen x).1 - (cen x).2 : ℝ)| ≤ Real.sqrt (Real.sqrt u) - 4 → x ∈ D
  /-- The boxes lie in the outer rectangle. -/
  inside : ∀ x ∈ D, h * |((cen x).1 + (cen x).2 : ℝ)| ≤ Real.sqrt u + 4 ∧
    h * |((cen x).1 - (cen x).2 : ℝ)| ≤ Real.sqrt (Real.sqrt u) + 4
  /-- The controls are the profiles over the carrier. -/
  quot : ∀ j x, χ j x = β j x * g x
  /-- The controls are bounded. -/
  ctl_le : ∀ j x, |β j x| ≤ 128 / ℓ
  /-- The controls have the supports of the profiles. -/
  ctl_supp : ∀ j x, χ j x = 0 → β j x = 0
  /-- The number of sites where a profile is one. -/
  count : ∀ j, (ℓ / (4096 * h)) ^ 2 ≤ ((Finset.univ.filter fun x => χ j x = 1).card : ℝ)

private lemma solve_setup {ε : ℝ} (hε : 0 < ε) (ℓ : ℝ) (hℓ : 0 < ℓ) (hℓ1 : ℓ ≤ 1) :
    ∃ K c C h₀ u₀ : ℝ, 1 ≤ K ∧ 0 < c ∧ 0 < C ∧ 0 < h₀ ∧ 65536 ≤ u₀ ∧ ∀ (N : ℕ) [NeZero N] (h u : ℝ),
      0 < h → h ≤ h₀ → u₀ ≤ u → 16 * Real.sqrt u ≤ h * N →
      ∃ (J : ℕ) (D : Finset (Site N)) (V W g : Site N → ℝ) (χ β : Fin J → Site N → ℝ),
        Solve_Data h u ℓ ε K c C D V W g χ β := by
  classical
  obtain ⟨S, K, hK, h01, hS1, hS0, hb1, hb2⟩ := solve_bump
  obtain ⟨h₁, u₁, hh₁, hu₁, HW⟩ := solve_weight hε
  obtain ⟨C, B₁, h₂, hC, hB₁, hh₂, HM⟩ := profile_mass
  obtain ⟨c, u₃, h₃, hc, hh₃, HF⟩ := profile_weight
  refine ⟨K, c, C, min (min h₁ h₂) (min h₃ (ℓ / 2048)), max (max 65536 u₁) (max u₃ (B₁ ^ (2.5 :
      ℝ))),
    hK, hc, hC, by positivity, (le_max_left _ _).trans (le_max_left _ _), ?_⟩
  intro N _ h u hh hhh huu hN
  simp only [le_min_iff] at hhh
  simp only [max_le_iff] at huu
  obtain ⟨⟨hh1, hh2⟩, hh3, hh4⟩ := hhh
  obtain ⟨⟨hu1, hu2⟩, hu3, hu4⟩ := huu
  have hh8 : h ≤ 1 / 8 := by linarith
  have hh1' : h ≤ 1 := by linarith
  have hu0 : 0 < u := by linarith
  have hu1' : 1 ≤ u := by linarith
  have hsq1 : 256 ≤ Real.sqrt u := Real.le_sqrt_of_sq_le (by linarith)
  have hsq2 : 16 ≤ Real.sqrt (Real.sqrt u) := Real.le_sqrt_of_sq_le (by linarith)
  have hsq21 : Real.sqrt (Real.sqrt u) ≤ Real.sqrt u :=
    Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
  obtain ⟨α, hα, hcar⟩ := exists_phase h
  obtain ⟨w1, w2, w3, w4⟩ := HW N h α u hh hh1 hu2 hN hcar
  obtain ⟨g1, g2, g3, g4, g5⟩ := solve_carrier hK h01 hS1 hS0 hb1 hb2 (N := N) α hh hh1' hu1' hN
  obtain ⟨J, D, a, s, χ, b1, b2, b3, b4, b5, b6⟩ := solve_boxes (N := N) α hh hℓ hℓ1 hh4 hu1' hN
  have hB : B₁ ≤ u ^ (0.4 : ℝ) := by
    have h1 := Real.rpow_le_rpow (by positivity) hu4 (by norm_num : (0 : ℝ) ≤ 0.4)
    rwa [← Real.rpow_mul (by linarith), show (2.5 : ℝ) * 0.4 = 1 by norm_num, Real.rpow_one] at h1
  have hcn : ∀ (x : Site N), h * |((cen x).1 + (cen x).2 : ℝ)| ≤ Real.sqrt u + 4 →
      h * |((cen x).1 - (cen x).2 : ℝ)| ≤ Real.sqrt (Real.sqrt u) + 4 → ∀ i,
        cen (x + solve_stp i) = cen x + solve_stp i := by
    intro x h1 h2 i
    rcases solve_cen x i with h3 | ⟨h3, -⟩
    · exact h3
    · exfalso
      have h4 : (N : ℝ) - 2 ≤ 2 * (|((cen x).1 : ℝ)| + |((cen x).2 : ℝ)|) := by exact_mod_cast h3
      have h5 := mul_le_mul_of_nonneg_left h4 hh.le
      have h6 := solve_diag (cen x) h hh h1 (h2.trans (by linarith))
      linarith
  have hstep : ∀ (z : ℤ × ℤ) (i : Fin 4), h * |((z + solve_stp i).1 + (z + solve_stp i).2 : ℝ)| ≤
      h * |(z.1 + z.2 : ℝ)| + h ∧ h * |((z + solve_stp i).1 - (z + solve_stp i).2 : ℝ)| ≤
      h * |(z.1 - z.2 : ℝ)| + h := by
    intro z i
    have key : ∀ p q : ℝ, |p - q| ≤ 1 → h * |p| ≤ h * |q| + h := fun p q hpq => by
      have h1 := (abs_sub_abs_le_abs_sub p q).trans hpq
      have := mul_le_mul_of_nonneg_left h1 hh.le
      linarith
    exact ⟨key _ _ (solve_step_diag z i).1, key _ _ (solve_step_diag z i).2.1⟩
  have hquot : ∀ j x, χ j x ≠ 0 → solve_cutCarrier S h α u (cen x) =
      carrier h α ((cen x).1 + (cen x).2) := by
    intro j x hx
    have hxD : x ∈ D := by
      by_contra hne
      exact hx (b1.supp j x fun hm => hne ((b1.cover x).2 ⟨j, hm⟩))
    obtain ⟨h1, h2⟩ := b4 x hxD
    exact g3 (cen x) (by linarith) (by linarith)
  refine ⟨J, D, fun x => profV h α (u ^ (0.4 : ℝ)) (cen x), solve_wght h α u ε,
    fun x => solve_cutCarrier S h α u (cen x), χ, fun j x => χ j x / carrier h α ((cen x).1 +
        (cen x).2),
    ?_⟩
  exact
    { one_le := w1
      slow := w2
      pot := fun x => w4 _
      potMass := by
        have h1 := HM h α (u ^ (0.4 : ℝ)) hh hh2 hB hcar (Finset.univ.image (cen (N := N)))
        rw [Finset.sum_image fun x _ y _ hxy => solve_cen_inj hxy, ← Real.rpow_mul hu0.le,
          show (0.4 : ℝ) * (4 * 0.01 - 1 / 2) = -0.184 by norm_num] at h1
        exact h1
      far := fun x h1 h2 h3 => by
        rw [w3 x h1 h2, Real.exp_neg]
        exact inv_anti₀ (Real.exp_pos _) (HF h α u hh hh3 hu3 (cen x) h3)
      prof := fun x h1 h2 => by
        have hcx := hcn x h1 h2
        have p0 : (solve_wght h α u ε x)⁻¹ * solve_cutCarrier S h α u (cen x) =
            profPhi h α (u ^ (0.4 : ℝ)) (cen x) := by
          rw [w3 x (by linarith) (by linarith), g3 (cen x) (by linarith) (by linarith), profPhi]
        have p1 : ∀ i, (solve_wght h α u ε (x + solve_stp i))⁻¹ *
            solve_cutCarrier S h α u (cen (x + solve_stp i)) =
              profPhi h α (u ^ (0.4 : ℝ)) (cen x + solve_stp i) := by
          intro i
          obtain ⟨k1, k2⟩ := hstep (cen x) i
          rw [← hcx i] at k1 k2 ⊢
          rw [w3 _ (by linarith) (by linarith), g3 _ (by linarith) (by linarith), profPhi]
        have p2 := solve_profile_eq h α (u ^ (0.4 : ℝ)) (cen x) (by
          rw [profPhi]
          exact mul_ne_zero (inv_ne_zero (Real.exp_pos _).ne') (hcar _))
        rw [solve_lap]
        simp only [p1]
        rw [p0]
        linarith
      size := by
        refine g5.trans (le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_right
          (by nlinarith [sq_nonneg K] : 9000 * K ^ 2 ≤ (95 * K) ^ 2)
          (by positivity : 0 ≤ (u ^ (0.375 : ℝ)) ^ 2)) |>.trans_eq (by rw [mul_pow (95 * K)]))
        rw [← Real.rpow_natCast (u ^ (0.375 : ℝ)) 2, ← Real.rpow_mul hu0.le]
        norm_num
      le_one := fun x => g1 _
      lip := fun x i => by rw [g2]; exact g4 _ i
      centre := by
        have z1 : h * |((cen (0 : Site N)).1 + (cen (0 : Site N)).2 : ℝ)| = 0 := by
          rw [solve_cen_zero]; simp
        have z2 : h * |((cen (0 : Site N)).1 - (cen (0 : Site N)).2 : ℝ)| = 0 := by
          rw [solve_cen_zero]; simp
        constructor
        · rw [w3 0 (by rw [z1]; positivity) (by rw [z2]; positivity), solve_cen_zero]
          simp [profW, profA, stretch]
        · rw [g3 _ (by rw [z1]; positivity) (by rw [z2]; positivity), solve_cen_zero, carrier]
          simp only [Prod.fst_zero, Prod.snd_zero, add_zero, Int.cast_zero, zero_mul, zero_add]
          have := Real.one_sub_sq_div_two_le_cos (x := α)
          have h2 : α ^ 2 ≤ (1 / 10) ^ 2 := by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hα 2
          linarith
      boxes := ⟨a, s, b1⟩
      card := by rw [Fintype.card_fin]; exact b2
      covers := b3
      inside := b4
      quot := fun j x => by
        by_cases hx : χ j x = 0
        · rw [hx, zero_div, zero_mul]
        · rw [hquot j x hx, div_mul_cancel₀ _ (hcar _)]
      ctl_le := fun j x => by
        by_cases hx : χ j x = 0
        · rw [hx, zero_div, abs_zero]; positivity
        · have h1 := b5 j x hx
          have h2 : |χ j x| ≤ 1 := by
            rw [abs_of_nonneg (b1.range j x).1]; exact (b1.range j x).2
          rw [abs_div, div_le_div_iff₀ (abs_pos.2 (hcar _)) hℓ]
          have := mul_le_mul_of_nonneg_right h2 hℓ.le
          linarith
      ctl_supp := fun j x hx => by rw [hx, zero_div]
      count := b6 }

/-! ### The controls -/

private lemma solve_powers {u : ℝ} (hu : 1 ≤ u) : u ^ (-0.47 : ℝ) * u ^ (0.375 : ℝ) = u ^ (-0.095 :
    ℝ) ∧
    u ^ (-30 : ℝ) ≤ u ^ (-0.47 : ℝ) ∧ (u ^ (-30 : ℝ)) ^ 2 = u ^ (-60 : ℝ) ∧
    u ^ (-0.47 : ℝ) ≤ u ^ (-0.095 : ℝ) ∧ u ^ (-0.095 : ℝ) ≤ 1 := by
  have hu0 : 0 < u := by linarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [← Real.rpow_add hu0]; norm_num
  · exact Real.rpow_le_rpow_of_exponent_le hu (by norm_num)
  · rw [← Real.rpow_natCast, ← Real.rpow_mul hu0.le]; norm_num
  · exact Real.rpow_le_rpow_of_exponent_le hu (by norm_num)
  · exact Real.rpow_le_one_of_one_le_of_nonpos hu (by norm_num)

/-- The solution of the system with its bound, as a measurable function of the field. -/
private lemma solve_exists_sol' :
    ∃ ℓ ε h₀ : ℝ, 0 < ℓ ∧ ℓ ≤ 1 ∧ 0 < ε ∧ ε ≤ 1 ∧ 0 < h₀ ∧ h₀ ≤ 1 / 8 ∧
    ∀ Cb K : ℝ, 0 < Cb → 1 ≤ K → ∃ C u₀ : ℝ, 0 < C ∧ ∀ (J : ℕ) (M d c Cp : ℝ)
      (D mask : Finset (Site (coreSide M))) (V W g : Site (coreSide M) → ℝ)
      (χ β : Fin J → Site (coreSide M) → ℝ), 1 ≤ M → d ≤ 1 / 5 → packH M d ≤ h₀ →
      u₀ ≤ edgeU M (4 - d) →
      packH M d ^ 2 * mask.card ≤ edgeU M (4 - d) ^ (-60 : ℝ) →
      Solve_Data (packH M d) (edgeU M (4 - d)) ℓ ε K c Cp D V W g χ β →
      ∃ sol : (Site (coreSide M) → ℝ) → (Site (coreSide M) → ℝ) × (Fin J → ℝ), Measurable sol ∧
        ∀ X, BackgroundOK Cb M d X →
          Real.sqrt (latH1 (packH M d) (sol X).1) + Real.sqrt (∑ j, (sol X).2 j ^ 2) ≤
            C * edgeU M (4 - d) ^ (-0.095 : ℝ) ∧
          ∀ x ∈ D, packOp M d X
              (fun y => Real.exp (packY M d X y) * ((W y)⁻¹ * (g y + (sol X).1 y))) x +
            (if x ∈ mask then 0 else 1) * (V x + ∑ j, (sol X).2 j * β j x) *
              (Real.exp (packY M d X x) * ((W x)⁻¹ * (g x + (sol X).1 x))) = 0 := by
  classical
  obtain ⟨ℓ₀, hℓ₀, HS⟩ := solve_system (4096 ^ 2) (by norm_num)
  set ℓ := min ℓ₀ 1 with hℓdef
  have hℓ : 0 < ℓ := by positivity
  have hℓ1 : ℓ ≤ 1 := min_le_right _ _
  obtain ⟨C, Cm, ε, h₀, hC, hCm, hε, hε1, hh₀, hh₀1, HS⟩ := HS ℓ (128 / ℓ) hℓ (min_le_left _ _) hℓ1
    (by positivity)
  refine ⟨ℓ, ε, min h₀ (1 / 8), hℓ, hℓ1, hε, hε1, by positivity, min_le_right _ _,
    fun Cb K hCb hK => ?_⟩
  obtain ⟨P, u₁, hP, hu₁, HB⟩ := solve_background hCb
  set E : ℝ := Cb + 36 + Cm with hE
  have hE0 : 0 < E := by positivity
  obtain ⟨u₂, H2⟩ := solve_small (E * (95 * K)) hε
  obtain ⟨u₃, H3⟩ := solve_small 1 (by norm_num : (0 : ℝ) < 1 / 100)
  refine ⟨C * (E * (95 * K)), max u₁ (max 1 (max u₂ u₃)), by positivity, ?_⟩
  intro J M d c Cp D mask V W g χ β hM hd' hhh hu hmask hdat
  simp only [max_le_iff] at hu
  obtain ⟨hu1, hu2, hu3, hu4⟩ := hu
  obtain ⟨hrange, hN1, -⟩ := Annular.core_range' hM hd' hu2
  set u := edgeU M (4 - d) with hudef
  have hh := hrange.h_pos
  have hu0 : 0 < u := by linarith
  obtain ⟨p1, p2, p3, p4, p5⟩ := solve_powers hu2
  have h47 : 0 < u ^ (-0.47 : ℝ) := Real.rpow_pos_of_pos hu0 _
  have h95 : 0 < u ^ (-0.095 : ℝ) := Real.rpow_pos_of_pos hu0 _
  have h375 : 0 < u ^ (0.375 : ℝ) := Real.rpow_pos_of_pos hu0 _
  have hK0 : 0 < K := by linarith
  have hprod : E * u ^ (-0.47 : ℝ) * (95 * K * u ^ (0.375 : ℝ)) =
      E * (95 * K) * u ^ (-0.095 : ℝ) := by rw [← p1]; ring
  have hsm := H2 u hu3
  have hs100 := H3 u hu4
  rw [one_mul] at hs100
  obtain ⟨a, s, hbox⟩ := hdat.boxes
  have hEε : E * u ^ (-0.47 : ℝ) ≤ ε := by
    refine le_trans ?_ hsm
    have h1 := mul_le_mul_of_nonneg_left p4 hE0.le
    have h2 : E * u ^ (-0.095 : ℝ) ≤ E * u ^ (-0.095 : ℝ) * (95 * K) :=
      le_mul_of_one_le_right (by positivity) (by linarith)
    linarith
  have hnear : ∀ x ∈ D, conjOp (packH M d) W V g x = 0 := fun x hx => by
    obtain ⟨h1, h2⟩ := hdat.inside x hx
    rw [conjOp, hdat.prof x h1 h2]
    ring
  have Hsol := fun (X : Site (coreSide M) → ℝ) (hX : BackgroundOK Cb M d X) => by
    obtain ⟨y1, y2, y3, y4⟩ := HB M d X hM hd' hu1 hX
    exact HS (coreSide M) (Fin J) M d (u ^ (-0.47 : ℝ)) (Cb * u ^ (-0.47 : ℝ)) (u ^ (-30 : ℝ))
      (E * u ^ (-0.47 : ℝ)) (95 * K * u ^ (0.375 : ℝ)) X D mask a (fun _ => s) (fun _ => s)
          χ β W V g
      (fun x => if x ∈ mask then 0 else 1) hh (hhh.trans (min_le_left _ _)) hrange.side hbox
      (fun x => one_pos.trans_le (hdat.one_le x)) hdat.slow hdat.pot y1 (p4.trans hs100)
          (by positivity) hX.form
      (fun x => ⟨fun h => ite_eq_left h, fun h => ite_eq_right h⟩) (by positivity)
      (by rw [p3]; exact hmask) (by
        have := mul_le_mul_of_nonneg_left p2 (by linarith : 0 ≤ Cm)
        rw [hE]; linarith) hEε (by positivity) hdat.size (by rw [hprod]; exact hsm) hnear hdat.quot
        hdat.ctl_le hdat.ctl_supp
  obtain ⟨sol, hm, hsol⟩ := solve_controls hh D χ β W V g (fun x => if x ∈ mask then 0 else 1) Hsol
  refine ⟨sol, hm, fun X hX => ?_⟩
  obtain ⟨-, -, h3, h4⟩ := hsol X hX
  refine ⟨h3.trans (le_of_eq (by rw [hprod]; ring)), h4⟩

/-- `solve_exists_sol'` for `0 ≤ d`. -/
private lemma solve_exists_sol : ∃ ℓ ε h₀ : ℝ, 0 < ℓ ∧ ℓ ≤ 1 ∧ 0 < ε ∧ ε ≤ 1 ∧ 0 < h₀ ∧ h₀ ≤ 1 / 8 ∧
    ∀ Cb K : ℝ, 0 < Cb → 1 ≤ K → ∃ C u₀ : ℝ, 0 < C ∧ ∀ (J : ℕ) (M d c Cp : ℝ)
      (D mask : Finset (Site (coreSide M))) (V W g : Site (coreSide M) → ℝ)
      (χ β : Fin J → Site (coreSide M) → ℝ), 1 ≤ M → 0 ≤ d → d ≤ 1 / 5 → packH M d ≤ h₀ →
      u₀ ≤ edgeU M (4 - d) →
      packH M d ^ 2 * mask.card ≤ edgeU M (4 - d) ^ (-60 : ℝ) →
      Solve_Data (packH M d) (edgeU M (4 - d)) ℓ ε K c Cp D V W g χ β →
      ∃ sol : (Site (coreSide M) → ℝ) → (Site (coreSide M) → ℝ) × (Fin J → ℝ), Measurable sol ∧
        ∀ X, BackgroundOK Cb M d X →
          Real.sqrt (latH1 (packH M d) (sol X).1) + Real.sqrt (∑ j, (sol X).2 j ^ 2) ≤
            C * edgeU M (4 - d) ^ (-0.095 : ℝ) ∧
          ∀ x ∈ D, packOp M d X
              (fun y => Real.exp (packY M d X y) * ((W y)⁻¹ * (g y + (sol X).1 y))) x +
            (if x ∈ mask then 0 else 1) * (V x + ∑ j, (sol X).2 j * β j x) *
              (Real.exp (packY M d X x) * ((W x)⁻¹ * (g x + (sol X).1 x))) = 0 := by
  obtain ⟨ℓ, ε, h₀, hℓ, hℓ1, hε, hε1, hh₀, hh₀1, H⟩ := solve_exists_sol'
  refine ⟨ℓ, ε, h₀, hℓ, hℓ1, hε, hε1, hh₀, hh₀1, fun Cb K hCb hK => ?_⟩
  obtain ⟨C, u₀, hC, H⟩ := H Cb K hCb hK
  exact ⟨C, u₀, hC, fun J M d c Cp D mask V W g χ β hM _ => H J M d c Cp D mask V W g χ β hM⟩

/-! ### The form bounds and the witness for one field -/

/-- `|d|/h² ≤ 1 + Λ/(4π)` for `d` of either sign, from `M d = u - log M/(4π)` and
`0 ≤ log M ≤ Λ u`. -/
private lemma solve_d_le {M d Λ : ℝ} (hM : 1 ≤ M) (hd' : d ≤ 1 / 5) (hΛ : 0 ≤ Λ)
    (hu : 1 ≤ edgeU M (4 - d)) (hΛM : Real.log M ≤ Λ * edgeU M (4 - d)) :
    |d / packH M d ^ 2| ≤ 1 + Λ / (4 * Real.pi) := by
  have hM0 : 0 < M := by linarith
  have e : edgeU M (4 - d) = M * d + Real.log M / (4 * Real.pi) := by
    rw [edgeU, abs_of_nonneg (by linarith)]; ring
  have h1 : 0 ≤ Real.log M / (4 * Real.pi) := div_nonneg (Real.log_nonneg hM) (by positivity)
  have hu0 : 0 < edgeU M (4 - d) := by linarith
  have h2 : Real.log M / (4 * Real.pi) ≤ Λ / (4 * Real.pi) * edgeU M (4 - d) := by
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right hΛM (by positivity)
  have h3 : 0 ≤ Λ / (4 * Real.pi) * edgeU M (4 - d) := by positivity
  rw [packH, Real.sq_sqrt (by positivity), div_div_eq_mul_div, abs_div, abs_of_pos hu0,
    div_le_iff₀ hu0, abs_le]
  constructor <;> linarith

/-- The residual is smaller than the target exponential. -/
private lemma solve_rate {c Ct Q B Bu u v : ℝ} (hCt : 0 ≤ Ct) (hQ : 0 ≤ Q) (hBu0 : 0 ≤ Bu)
    (hBu : Bu ≤ B * u) (hv : 0 ≤ v) (h1 : Q * (1 + Ct) * B * u ≤ Real.exp (min c 1 / 2 * v)) :
    Q * (Real.exp (-(c * v)) + Ct * Real.exp (-v)) * Bu ≤ Real.exp (-(min c 1 / 2 * v)) := by
  set c' := min c 1 / 2 with hc'
  have h2 : Real.exp (-(c * v)) ≤ Real.exp (-(c' * v)) * Real.exp (-(c' * v)) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h3 : 2 * c' ≤ c := by rw [hc']; linarith [min_le_left c 1]
    have := mul_le_mul_of_nonneg_right h3 hv
    linarith
  have h3 : Real.exp (-v) ≤ Real.exp (-(c' * v)) * Real.exp (-(c' * v)) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h3 : 2 * c' ≤ 1 := by rw [hc']; linarith [min_le_right c 1]
    have := mul_le_mul_of_nonneg_right h3 hv
    linarith
  have h4 : Real.exp (-(c' * v)) * Real.exp (c' * v) = 1 := by rw [← Real.exp_add]; simp
  set e := Real.exp (-(c' * v)) with he
  have he0 : 0 < e := Real.exp_pos _
  have h5 : Real.exp (-(c * v)) + Ct * Real.exp (-v) ≤ (1 + Ct) * (e * e) := by
    have := mul_le_mul_of_nonneg_left h3 hCt
    linarith
  calc Q * (Real.exp (-(c * v)) + Ct * Real.exp (-v)) * Bu
      ≤ Q * ((1 + Ct) * (e * e)) * (B * u) :=
        mul_le_mul (mul_le_mul_of_nonneg_left h5 hQ) hBu hBu0 (by positivity)
    _ = e * (e * (Q * (1 + Ct) * B * u)) := by ring
    _ ≤ e * (e * Real.exp (c' * v)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 he0.le) he0.le
    _ = e := by rw [h4, mul_one]

/-- The added potential is bounded. -/
private lemma solve_added {J : Type} [Fintype J] {h u ℓ ε K c Cp q : ℝ} {D : Finset (Site N)}
    {V W g : Site N → ℝ} {χ β : J → Site N → ℝ} (hdat : Solve_Data h u ℓ ε K c Cp D V W g χ β)
    (hℓ : 0 < ℓ) (mask : Finset (Site N)) (r : J → ℝ) (hr : Real.sqrt (∑ j, r j ^ 2) ≤ q)
    (x : Site N) : |(if x ∈ mask then 0 else 1) * ∑ j, r j * β j x| ≤ 128 / ℓ * q ∧
      |(if x ∈ mask then 0 else 1) * (V x + ∑ j, r j * β j x)| ≤ ε + 128 / ℓ * q := by
  obtain ⟨a, s, hbox⟩ := hdat.boxes
  have h1 := solve_disj_le (g := fun j => β j x) (fun j k hjk => by
    rcases mul_eq_zero.1 (show χ j x * χ k x = 0 from solve_disj hbox j k hjk x) with h1 | h1
    · rw [hdat.ctl_supp j x h1, zero_mul]
    · rw [hdat.ctl_supp k x h1, mul_zero]) r (by positivity) (fun j => hdat.ctl_le j x)
  have h2 := h1.trans (mul_le_mul_of_nonneg_left hr (by positivity : 0 ≤ 128 / ℓ))
  have h4 := abs_add_le (V x) (∑ j, r j * β j x)
  have h5 := hdat.pot x
  have h7 := (abs_nonneg _).trans h2
  have h8 := (abs_nonneg _).trans h5
  split_ifs
  · rw [zero_mul, zero_mul, abs_zero]
    exact ⟨h7, by linarith⟩
  · rw [one_mul, one_mul]
    exact ⟨h2, by linarith⟩

set_option maxHeartbeats 600000 in
-- the value at the centre and the residual use the same bounds, so they are in one proof
/-- The witness of (45.2) [eq:P42] with slack, from the solution of the system, for `log M ≤ Λ u`
and `d` of either sign. -/
private lemma solve_field' {Cb Cs Ct K c Λ : ℝ} (hΛ : 0 < Λ) (hCb : 0 < Cb) (hCs : 0 < Cs)
    (hCt : 0 < Ct) (hK : 1 ≤ K) (hc : 0 < c) {ℓ ε : ℝ} (hℓ : 0 < ℓ) (hε1 : ε ≤ 1) :
    ∃ u₀ : ℝ, ∀ (J : ℕ) (M d Cp : ℝ)
      (D mask : Finset (Site (coreSide M))) (V W g : Site (coreSide M) → ℝ)
      (χ β : Fin J → Site (coreSide M) → ℝ) (X X' ξ Θ₁ : Site (coreSide M) → ℝ) (r : Fin J → ℝ),
      1 ≤ M → d ≤ 1 / 5 → packH M d ≤ 1 / 8 → u₀ ≤ edgeU M (4 - d) →
      Real.log M ≤ Λ * edgeU M (4 - d) →
      Solve_Data (packH M d) (edgeU M (4 - d)) ℓ ε K c Cp D V W g χ β → BackgroundOK Cb M d X →
      Real.sqrt (latH1 (packH M d) ξ) + Real.sqrt (∑ j, r j ^ 2) ≤
        Cs * edgeU M (4 - d) ^ (-0.095 : ℝ) →
      (∀ x ∈ D, packOp M d X (fun y => Real.exp (packY M d X y) * ((W y)⁻¹ * (g y + ξ y))) x +
        (if x ∈ mask then 0 else 1) * (V x + ∑ j, r j * β j x) *
          (Real.exp (packY M d X x) * ((W x)⁻¹ * (g x + ξ x))) = 0) →
      (∀ x, |Θ₁ x| ≤ Ct * Real.exp (-edgeU M (4 - d) ^ (0.005 : ℝ))) →
      (∀ f x, packOp M d X' f x = packOp M d X f x +
        ((if x ∈ mask then 0 else 1) * (V x + ∑ j, r j * β j x) + Θ₁ x) * f x) →
      FormOK (3 / 4) (edgeU M (4 - d) ^ 6 / 2) M d X' ∧
        ∃ ψ, IsWitness (Real.exp (-(min c 1 / 2 * edgeU M (4 - d) ^ (0.005 : ℝ)))) M d X' ψ := by
  classical
  set G : ℝ := 128 / ℓ with hG
  have hG0 : 0 < G := by positivity
  have hK0 : 0 < K := by linarith
  obtain ⟨S, Kb, hKb, h01, hS1, hS0, hb1, hb2⟩ := solve_bump
  have hKb0 : 0 < Kb := by linarith
  obtain ⟨P, u₁, hP, hu₁, HB⟩ := solve_background hCb
  obtain ⟨Ce, hCe, HE⟩ := solve_exp_grad
  obtain ⟨u₂, HF⟩ := solve_form_ok hCb (by positivity : 0 < 2 + Ct)
  obtain ⟨Cv, ε₁, hCv, hε₁, HV⟩ := solve_value hCb (by linarith : 1 ≤ 2 + 6 * K)
    (by positivity : 0 ≤ 1 + Λ / (4 * Real.pi))
  obtain ⟨u₃, H3⟩ := solve_small (G * Cs) one_pos
  obtain ⟨u₄, H4⟩ := solve_small (5 * Cs) hε₁
  obtain ⟨u₅, H5⟩ := solve_small (Cv * (5 * Cs)) (by norm_num : (0 : ℝ) < 1 / 100)
  set A : ℝ := 2 * (95 * K) + 2 * Cs with hA
  set B : ℝ := (1 + Ce * P) * A with hB
  have hCP : 0 < Ce * P := by positivity
  have hA0 : 0 < A := by positivity
  have hB0 : 0 < B := by positivity
  have hc2 : 0 < min c 1 / 2 := by positivity
  obtain ⟨u₆, H6⟩ := solve_big (600 * Kb ^ 2 * (1 + Ct) * B) hc2
  refine ⟨max (max u₁ (max u₂ u₃)) (max (max u₄ u₅) (max u₆ (max 65536 (400 * Kb * B)))), ?_⟩
  intro J M d Cp D mask V W g χ β X X' ξ Θ₁ r hM hd' hh8 hu hΛM hdat hX hsol heq hΘ hX'
  simp only [max_le_iff] at hu
  obtain ⟨⟨hu1, hu2, hu3⟩, ⟨hu4, hu5⟩, hu6, hu7, hu8⟩ := hu
  have hu1' : 1 ≤ edgeU M (4 - d) := by linarith
  obtain ⟨hrange, hN1, -⟩ := Annular.core_range' hM hd' hu1'
  obtain ⟨y1, y2, -, y4⟩ := HB M d X hM hd' hu1 hX
  have hdh := solve_d_le hM hd' hΛ.le hu1' hΛM
  clear hΛM hΛ
  have HF' := HF M d X X' (fun x => (if x ∈ mask then 0 else 1) * (V x + ∑ j, r j * β j x) + Θ₁ x)
    hM hd' hu2 hX
  set u := edgeU M (4 - d) with hudef
  have hh := hrange.h_pos
  set h := packH M d with hhdef
  set Y := packY M d X with hYdef
  have hu0 : 0 < u := by linarith
  have hh1 : h ≤ 1 := by linarith
  obtain ⟨p1, p2, p3, p4, p5⟩ := solve_powers hu1'
  have h95 : 0 < u ^ (-0.095 : ℝ) := Real.rpow_pos_of_pos hu0 _
  have h375 : 1 ≤ u ^ (0.375 : ℝ) := Real.one_le_rpow hu1' (by norm_num)
  have hsq1 : 256 ≤ Real.sqrt u := Real.le_sqrt_of_sq_le (by linarith)
  have hsq2 : 16 ≤ Real.sqrt (Real.sqrt u) := Real.le_sqrt_of_sq_le (by linarith)
  have hr0 := Real.sqrt_nonneg (∑ j, r j ^ 2)
  have hξ0 := Real.sqrt_nonneg (latH1 h ξ)
  set q := Cs * u ^ (-0.095 : ℝ) with hq
  have hq0 : 0 ≤ q := by positivity
  have hξ : latH1 h ξ ≤ q ^ 2 := (Real.sqrt_le_left hq0).1 (by linarith)
  have hW0 : ∀ x, 0 < W x := fun x => one_pos.trans_le (hdat.one_le x)
  have hWs : ∀ x i, |Real.log (W (x + solve_stp i)) - Real.log (W x)| ≤ h := fun x i =>
    (hdat.slow x i).trans (mul_le_of_le_one_left hh.le hε1)
  -- the potential
  set Θ₀ : Site (coreSide M) → ℝ := fun x =>
    (if x ∈ mask then 0 else 1) * (V x + ∑ j, r j * β j x) with hΘ₀
  have hΘ0 : ∀ x, |Θ₀ x| ≤ 2 := by
    intro x
    refine (solve_added hdat hℓ mask r (show Real.sqrt (∑ j, r j ^ 2) ≤ q by linarith) x).2.trans ?_
    have h3 := H3 u hu3
    have : 128 / ℓ * q = G * Cs * u ^ (-0.095 : ℝ) := by rw [hq]; ring
    linarith
  have hu5' : 0 < u ^ (0.005 : ℝ) := Real.rpow_pos_of_pos hu0 _
  set τ := Real.exp (-u ^ (0.005 : ℝ)) with hτ
  have hτ1 : τ ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hτ0 : 0 < τ := Real.exp_pos _
  have hΘ1 : ∀ x, |Θ₁ x| ≤ Ct := fun x => (hΘ x).trans (mul_le_of_le_one_right hCt.le hτ1)
  refine ⟨HF' (fun x => (abs_add_le _ _).trans (add_le_add (hΘ0 x) (hΘ1 x))) hX', ?_⟩
  -- the value at the centre
  set φ : Site (coreSide M) → ℝ := fun x => (W x)⁻¹ * g x with hφ
  set δ : Site (coreSide M) → ℝ := fun x => (W x)⁻¹ * ξ x with hδ
  have hWi : ∀ x, 0 < (W x)⁻¹ := fun x => inv_pos.2 (hW0 x)
  have hW1 : ∀ x, (W x)⁻¹ ≤ 1 := fun x => inv_le_one_of_one_le₀ (hdat.one_le x)
  have hval := HV (coreSide M) M d (5 * q) X Θ₀ V φ δ hM hu0 hh (by linarith) (by linarith) hdh
    hX y2 hΘ0 (fun x => (hdat.pot x).trans hε1) (by positivity)
    (by rw [hq, ← mul_assoc]; exact H4 u hu4)
    (by
      refine (solve_inv_h1 hh1 hdat.one_le hWs ξ).trans ?_
      have := mul_le_mul_of_nonneg_left hξ (by norm_num : (0 : ℝ) ≤ 18)
      nlinarith [sq_nonneg q])
    (fun x => by
      simp only [hφ]
      rw [abs_mul, abs_of_pos (hWi x)]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hW1 x)).trans (hdat.le_one x))
    (fun x i => by
      have e : φ (x + solve_stp i) - φ x = (W (x + solve_stp i))⁻¹ * (g (x + solve_stp i) - g x) +
          ((W (x + solve_stp i))⁻¹ - (W x)⁻¹) * g x := by simp only [hφ]; ring
      rw [e]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_pos (hWi _)]
      have h1 := (mul_le_of_le_one_left (abs_nonneg _) (hW1 (x + solve_stp i))).trans
        (hdat.lip x i)
      have h2 := (mul_le_of_le_one_right (abs_nonneg _) (hdat.le_one x)).trans
        (solve_inv_slow hh1 hW0 hWs x i)
      have h3 := mul_le_mul_of_nonneg_left (hW1 x) (by positivity : 0 ≤ 2 * h)
      linarith)
    (fun x hx => by
      have k1 := mul_le_mul_of_nonneg_left (abs_add_le ((cen x).1 : ℝ) (cen x).2) hh.le
      have k2 := mul_le_mul_of_nonneg_left (abs_sub ((cen x).1 : ℝ) (cen x).2) hh.le
      have hxD := hdat.covers x (by linarith) (by linarith)
      have e : ∀ y, (W y)⁻¹ * (g y + ξ y) = φ y + δ y := fun y => by simp only [hφ, hδ]; ring
      have h1 := heq x hxD
      simp only [e] at h1
      exact ⟨h1, hdat.prof x (by linarith) (by linarith)⟩)
  have hw0 : 1 / 2 ≤ Real.exp (Y 0) * ((W 0)⁻¹ * (g 0 + ξ 0)) := by
    have h1 : δ 0 ^ 2 ≤ 1 / 100 := by
      have := H5 u hu5
      have e : Cv * (5 * q) = Cv * (5 * Cs) * u ^ (-0.095 : ℝ) := by rw [hq]; ring
      linarith
    have h2 : -(1 / 10) ≤ δ 0 := by
      have := abs_le_of_sq_le_sq (a := δ 0) (b := 1 / 10) (by linarith) (by norm_num)
      exact (abs_le.1 this).1
    have h3 : δ 0 = ξ 0 := by simp only [hδ]; rw [hdat.centre.1, inv_one, one_mul]
    rw [hdat.centre.1, inv_one, one_mul]
    have h4 := (solve_exp_le (y2 0)).2
    have h5 := hdat.centre.2
    have h6 : 0.89 ≤ g 0 + ξ 0 := by linarith
    have := mul_le_mul h4 h6 (by norm_num) (Real.exp_pos _).le
    linarith
  -- the residual
  set b := A * u ^ (0.375 : ℝ) with hb
  have hb0 : 0 ≤ b := by positivity
  have hGm : latH1 h (fun x => g x + ξ x) ≤ b ^ 2 := by
    refine (solve_h1_add h g ξ).trans ?_
    have h1 := hdat.size
    have h2 : 2 * (95 * K * u ^ (0.375 : ℝ)) + 2 * q ≤ b := by
      have h3 : q ≤ Cs * u ^ (0.375 : ℝ) := mul_le_mul_of_nonneg_left (p5.trans h375) hCs.le
      rw [hb, hA]; linarith
    have h3 : 0 ≤ 95 * K * u ^ (0.375 : ℝ) := by positivity
    have h4 := pow_le_pow_left₀ (by positivity) h2 2
    nlinarith [mul_nonneg h3 hq0]
  have hsu : 1 ≤ Real.sqrt u := by linarith
  set Bu := (1 + Ce * P) * Real.sqrt u * b with hBu
  have hbB : b ≤ Bu := by
    rw [hBu]
    exact le_mul_of_one_le_left hb0 (one_le_mul_of_one_le_of_one_le (by linarith) hsu)
  have hGY : ∀ i, latMass h (fun x => (g x + ξ x) * ((Y (x + solve_stp i) - Y x) / h)) ≤ Bu ^ 2 :=
      by
    intro i
    have h1 := ((HE (coreSide M) h (P * u) Y hh hh1 hrange.side
      (one_le_mul_of_one_le_of_one_le hP hu1') y2 y4 (fun x => g x + ξ x)).2 i)
    have h2 := (solve_mass_le h _).trans hGm
    have h3 := mul_le_mul_of_nonneg_left hGm (by norm_num : (0 : ℝ) ≤ 1 / 10000)
    have h4 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ Ce * (P * u))
    have h5 : Bu ^ 2 = (1 + Ce * P) ^ 2 * u * b ^ 2 := by
      rw [hBu, mul_pow, mul_pow, Real.sq_sqrt hu0.le]
    have h6 : 1 / 10000 + Ce * (P * u) ≤ (1 + Ce * P) ^ 2 * u := by nlinarith [sq_nonneg (Ce * P)]
    have h7 := mul_le_mul_of_nonneg_right h6 (sq_nonneg b)
    rw [h5]
    linarith
  have hω0 := Real.exp_pos (-(c * u ^ (0.005 : ℝ)))
  obtain ⟨ψ, s1, s2, s3, s4⟩ := solve_witness (M := M) (d := d) (a := b) (B := Bu)
    (ω := Real.exp (-(c * u ^ (0.005 : ℝ)))) (τ := Ct * τ) (X := X) (X' := X') (Θ₀ := Θ₀)
    (Θ₁ := Θ₁) (W := W) (G := fun x => g x + ξ x)
        hKb h01 hS1 hS0 hb1 hb2 hh hh8 hu7 hN1 y2 hdat.one_le hWs hω0.le
    (by positivity) hdat.far (fun x h1 h2 => heq x (hdat.covers x h1 h2)) hX' hΘ hb0 hbB hGm hGY hw0
  have hBu1 : Bu ≤ B * u := by
    have h1 : Real.sqrt u * u ^ (0.375 : ℝ) ≤ u := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hu0]
      exact (Real.rpow_le_rpow_of_exponent_le hu1' (by norm_num)).trans_eq (Real.rpow_one u)
    have h2 := mul_le_mul_of_nonneg_left h1 hB0.le
    refine le_trans (le_of_eq ?_) h2
    rw [hBu, hb, hB]; ring
  have hBu0 : 0 ≤ Bu := hb0.trans hbB
  refine ⟨ψ, s1, s2, s3.trans (pow_le_pow_left₀ (by positivity) ?_ 2),
    s4.trans (pow_le_pow_left₀ (by positivity) ?_ 2)⟩
  · have h1 := mul_le_mul_of_nonneg_left hBu1 (by positivity : 0 ≤ 400 * Kb)
    have h2 := mul_le_mul_of_nonneg_right hu8 hu0.le
    have h3 : u ^ 2 ≤ u ^ 6 := pow_le_pow_right₀ hu1' (by norm_num)
    linarith
  · exact solve_rate hCt.le (by positivity) hBu0 hBu1 hu5'.le (H6 u hu6)

/-- `log M ≤ 4π u` for `0 ≤ d`. -/
private lemma solve_log_le {M d : ℝ} (hM : 1 ≤ M) (hd : 0 ≤ d) (hd' : d ≤ 1 / 5) :
    Real.log M ≤ 4 * Real.pi * edgeU M (4 - d) := by
  have h : 0 ≤ 4 * Real.pi * (M * d) := by positivity
  have e : 4 * Real.pi * edgeU M (4 - d) = 4 * Real.pi * (M * d) + Real.log M := by
    rw [edgeU, abs_of_nonneg (by linarith)]
    field_simp
    ring
  linarith

/-- `solve_field'` for `0 ≤ d`, with `Λ = 4π`. -/
private lemma solve_field {Cb Cs Ct K c : ℝ} (hCb : 0 < Cb) (hCs : 0 < Cs) (hCt : 0 < Ct) (hK : 1 ≤
    K)
    (hc : 0 < c) {ℓ ε : ℝ} (hℓ : 0 < ℓ) (hε1 : ε ≤ 1) :
    ∃ u₀ : ℝ, ∀ (J : ℕ) (M d Cp : ℝ)
      (D mask : Finset (Site (coreSide M))) (V W g : Site (coreSide M) → ℝ)
      (χ β : Fin J → Site (coreSide M) → ℝ) (X X' ξ Θ₁ : Site (coreSide M) → ℝ) (r : Fin J → ℝ),
      1 ≤ M → 0 ≤ d → d ≤ 1 / 5 → packH M d ≤ 1 / 8 → u₀ ≤ edgeU M (4 - d) →
      Solve_Data (packH M d) (edgeU M (4 - d)) ℓ ε K c Cp D V W g χ β → BackgroundOK Cb M d X →
      Real.sqrt (latH1 (packH M d) ξ) + Real.sqrt (∑ j, r j ^ 2) ≤
        Cs * edgeU M (4 - d) ^ (-0.095 : ℝ) →
      (∀ x ∈ D, packOp M d X (fun y => Real.exp (packY M d X y) * ((W y)⁻¹ * (g y + ξ y))) x +
        (if x ∈ mask then 0 else 1) * (V x + ∑ j, r j * β j x) *
          (Real.exp (packY M d X x) * ((W x)⁻¹ * (g x + ξ x))) = 0) →
      (∀ x, |Θ₁ x| ≤ Ct * Real.exp (-edgeU M (4 - d) ^ (0.005 : ℝ))) →
      (∀ f x, packOp M d X' f x = packOp M d X f x +
        ((if x ∈ mask then 0 else 1) * (V x + ∑ j, r j * β j x) + Θ₁ x) * f x) →
      FormOK (3 / 4) (edgeU M (4 - d) ^ 6 / 2) M d X' ∧
        ∃ ψ, IsWitness (Real.exp (-(min c 1 / 2 * edgeU M (4 - d) ^ (0.005 : ℝ)))) M d X' ψ := by
  obtain ⟨u₀, H⟩ := solve_field' (Λ := 4 * Real.pi) (by positivity) hCb hCs hCt hK hc hℓ hε1
  exact ⟨u₀, fun J M d Cp D mask V W g χ β X X' ξ Θ₁ r hM hd hd' hh hu =>
    H J M d Cp D mask V W g χ β X X' ξ Θ₁ r hM hd' hh hu (solve_log_le hM hd hd')⟩

/-! ### The compact approximate solution -/

private lemma solve_vlen (f : Site N → ℝ) : Chart.vlen f ^ 2 = ∑ x, f x ^ 2 := by
  rw [Chart.vlen, Real.sq_sqrt (Finset.sum_nonneg fun x _ => sq_nonneg _)]
  exact Finset.sum_congr rfl fun x _ => by rw [Real.norm_eq_abs, sq_abs]

/-- The control fields are not small. -/
private lemma solve_ctl_norm {J : Type} [Fintype J] {h u ℓ ε K c Cp : ℝ} {D : Finset (Site N)}
    {V W g : Site N → ℝ} {χ β : J → Site N → ℝ} (hdat : Solve_Data h u ℓ ε K c Cp D V W g χ β)
    (hh : 0 < h) (hℓ : 0 < ℓ) (mask : Finset (Site N))
    (hmask : h ^ 2 * mask.card ≤ 3 / 4 * (ℓ / 4096) ^ 2) (j : J) :
    ℓ / (8192 * h) ≤ Chart.vlen fun x => if x ∈ mask then 0 else β j x := by
  classical
  refine Real.le_sqrt_of_sq_le ?_
  set T := Finset.univ.filter fun x => χ j x = 1 with hT
  have h1 : ((T \ mask).card : ℝ) ≤ ∑ x, ‖if x ∈ mask then 0 else β j x‖ ^ 2 := by
    refine le_trans ?_ (Finset.sum_le_univ_sum_of_nonneg (s := T \ mask) fun x => sq_nonneg _)
    rw [Finset.card_eq_sum_ones, Nat.cast_sum]
    refine Finset.sum_le_sum fun x hx => ?_
    obtain ⟨hx1, hx2⟩ := Finset.mem_sdiff.1 hx
    have h2 := hdat.quot j x
    rw [(Finset.mem_filter.1 hx1).2] at h2
    have h3 : 1 ≤ |β j x| := by
      have h4 := hdat.le_one x
      have h5 : |β j x| * |g x| = 1 := by rw [← abs_mul, ← h2, abs_one]
      calc (1 : ℝ) = |β j x| * |g x| := h5.symm
        _ ≤ |β j x| := mul_le_of_le_one_right (abs_nonneg _) h4
    rw [ite_eq_right hx2, Real.norm_eq_abs, Nat.cast_one]
    exact one_le_pow₀ h3
  have h2 : (T.card : ℝ) - mask.card ≤ (T \ mask).card := by
    rw [sub_le_iff_le_add]
    exact_mod_cast Finset.card_le_card_sdiff_add_card
  have h3 := hdat.count j
  have h4 : (mask.card : ℝ) ≤ 3 / 4 * (ℓ / (4096 * h)) ^ 2 := by
    have e : 3 / 4 * (ℓ / (4096 * h)) ^ 2 = 3 / 4 * (ℓ / 4096) ^ 2 / h ^ 2 := by field_simp
    rw [e, le_div_iff₀ (by positivity)]
    linarith
  have h5 : (ℓ / (8192 * h)) ^ 2 = 1 / 4 * (ℓ / (4096 * h)) ^ 2 := by field_simp; norm_num
  rw [h5]
  linarith

/-- §§45.3, 45.4: the translation `dst`, the control fields `b` and their number do not depend on
the field; the controls `c` are measurable functions of the field. On the good background the field
`X + dst + Σ_j (c_j + θ_j/|b_j|) b_j` has the form bounds and the witness (45.2) [eq:P42] with
slack, for every `θ` in the ball of radius `e^{-u^{0.005}}`. -/
theorem packet_solve : ∃ d₀ c : ℝ, 0 < d₀ ∧ 0 < c ∧ ∀ Cb : ℝ, 0 < Cb → ∃ C u₀ : ℝ, 0 < C ∧
    ∀ M d : ℝ, 1 ≤ M → 0 ≤ d → d ≤ d₀ → u₀ ≤ edgeU M (4 - d) →
    ∀ mask : Finset (Site (coreSide M)), packH M d ^ 2 * mask.card ≤ edgeU M (4 - d) ^ (-60 : ℝ) →
    ∃ (J : ℕ) (dst : Site (coreSide M) → ℝ) (b : Fin J → Site (coreSide M) → ℝ)
      (ctl : (Site (coreSide M) → ℝ) → Fin J → ℝ),
      let u := edgeU M (4 - d)
      (J : ℝ) ≤ C * u ^ (0.75 : ℝ) ∧ Chart.vlen dst ^ 2 ≤ C * u ^ (0.816 : ℝ) ∧ Measurable ctl ∧
      (∀ j, b j ≠ 0) ∧ (∀ j k, j ≠ k → ∀ x, b j x * b k x = 0) ∧
      (∀ x ∈ mask, dst x = 0 ∧ ∀ j, b j x = 0) ∧
      ∀ X, BackgroundOK Cb M d X → Chart.vlen (fun x => ∑ j, ctl X j * b j x) ^ 2 ≤
          C * u ^ (0.81 : ℝ) ∧
        ∀ θ : Fin J → ℝ, ∑ j, θ j ^ 2 ≤ Real.exp (-u ^ (0.005 : ℝ)) ^ 2 →
          let X' := fun x => X x + dst x + ∑ j, (ctl X j + θ j / Chart.vlen (b j)) * b j x
          (∀ x, |X' x - X x| ≤ u) ∧ FormOK (3 / 4) (u ^ 6 / 2) M d X' ∧
            ∃ ψ, IsWitness (Real.exp (-(c * u ^ (0.005 : ℝ)))) M d X' ψ := by
  classical
  obtain ⟨ℓ, ε, h₀, hℓ, hℓ1, hε, hε1, hh₀, hh₀1, HE⟩ := solve_exists_sol
  obtain ⟨K, c, Cp, h₁, u₁, hK, hc, hCp, hh₁, hu₁, HD⟩ := solve_setup hε ℓ hℓ hℓ1
  obtain ⟨d₁, u₂, hd₁, hd₁', HM⟩ := solve_mesh (lt_min hh₀ hh₁)
  refine ⟨d₁, min c 1 / 2, hd₁, by positivity, fun Cb hCb => ?_⟩
  obtain ⟨Cs, u₃, hCs, HE⟩ := HE Cb K hCb hK
  set G : ℝ := 128 / ℓ with hG
  have hG0 : 0 < G := by positivity
  set Ct : ℝ := G * (8192 / ℓ) with hCt
  have hCt0 : 0 < Ct := by positivity
  obtain ⟨u₄, HF⟩ := solve_field hCb hCs hCt0 hK hc hℓ hε1
  obtain ⟨u₅, H5⟩ := solve_small (G * Cs) one_pos
  obtain ⟨u₆, H6⟩ := solve_small 1 (by positivity : 0 < 3 / 4 * (ℓ / 4096) ^ 2)
  refine ⟨9 / ℓ ^ 2 + Cp + 4 * G ^ 2 * Cs ^ 2,
    max (max u₁ (max u₂ u₃)) (max (max u₄ u₅) (max u₆ ((2 + Ct) ^ 2))), by positivity, ?_⟩
  intro M d hM hd hd' hu mask hmask
  simp only [max_le_iff] at hu
  obtain ⟨⟨hu1, hu2, hu3⟩, ⟨hu4, hu5⟩, hu6, hu7⟩ := hu
  have hd5 := hd'.trans hd₁'
  have hu65 := hu₁.trans hu1
  have hu1' : 1 ≤ edgeU M (4 - d) := by linarith
  obtain ⟨hrange, hN1, -⟩ := Annular.core_range hM hd hd5 hu1'
  have hhh := HM M d hM hd hd' hu2
  rw [le_min_iff] at hhh
  have hh := hrange.h_pos
  obtain ⟨J, D, V, W, g, χ, β, hdat⟩ := HD (coreSide M) (packH M d) (edgeU M (4 - d))
      hh hhh.2 hu1 hN1
  obtain ⟨sol, hsm, hsol⟩ := HE J M d c Cp D mask V W g χ β hM hd hd5 hhh.1 hu3 hmask hdat
  set u := edgeU M (4 - d) with hudef
  set h := packH M d with hhdef
  have hu0 : 0 < u := by linarith
  have hsu : 1 ≤ Real.sqrt u := Real.one_le_sqrt.2 hu1'
  have hss := Real.mul_self_sqrt hu0.le
  set s := h * Real.sqrt u with hs
  have hs0 : 0 < s := by positivity
  have hs2 : s ^ 2 = h ^ 2 * u := by rw [hs, mul_pow, Real.sq_sqrt hu0.le]
  obtain ⟨p1, p2, p3, p4, p5⟩ := solve_powers hu1'
  have hmask' : h ^ 2 * mask.card ≤ 3 / 4 * (ℓ / 4096) ^ 2 := by
    refine hmask.trans (le_trans ?_ (H6 u hu6))
    rw [one_mul]
    exact Real.rpow_le_rpow_of_exponent_le hu1' (by norm_num)
  set b : Fin J → Site (coreSide M) → ℝ := fun j x => if x ∈ mask then 0 else β j x with hb
  have hbn : ∀ j, ℓ / (8192 * h) ≤ Chart.vlen (b j) := solve_ctl_norm hdat hh hℓ mask hmask'
  have hbn0 : ∀ j, 0 < Chart.vlen (b j) := fun j => lt_of_lt_of_le (by positivity) (hbn j)
  have hbsupp : ∀ j x, χ j x = 0 → b j x = 0 := fun j x hx => by
    simp only [hb]; split_ifs
    · rfl
    · exact hdat.ctl_supp j x hx
  have hble : ∀ j x, |b j x| ≤ G := fun j x => by
    simp only [hb]; split_ifs
    · rw [abs_zero]; exact hG0.le
    · exact hdat.ctl_le j x
  have hbsum : ∀ (r : Fin J → ℝ) x, ∑ j, r j * b j x =
      (if x ∈ mask then 0 else 1) * ∑ j, r j * β j x := fun r x => by
    simp only [hb]; split_ifs
    · simp
    · rw [one_mul]
  obtain ⟨a₀, s₀, hbox⟩ := hdat.boxes
  refine ⟨J, fun x => -s * ((if x ∈ mask then 0 else 1) * V x), b, fun X j => -s * (sol X).2 j,
    ?_, ?_, ?_, fun j hj => ?_, fun j k hjk x => ?_, fun x hx => ⟨?_, fun j => ?_⟩, fun X hX => ?_⟩
  · have h1 := hdat.card
    rw [Fintype.card_fin] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right
        (by linarith [show 0 < 4 * G ^ 2 * Cs ^ 2 by positivity])
      (by positivity))
  · rw [solve_vlen]
    have h1 : ∑ x, (-s * ((if x ∈ mask then 0 else 1) * V x)) ^ 2 ≤ u * latMass h V := by
      rw [latMass, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun x _ => ?_
      split_ifs
      · have : 0 ≤ u * (h ^ 2 * V x ^ 2) := by positivity
        simpa using this
      · rw [one_mul, mul_pow, neg_sq, hs2]
        exact le_of_eq (by ring)
    have h2 := mul_le_mul_of_nonneg_left hdat.potMass hu0.le
    have h3 : u * (Cp * u ^ (-0.184 : ℝ)) = Cp * u ^ (0.816 : ℝ) := by
      have : u * u ^ (-0.184 : ℝ) = u ^ (0.816 : ℝ) := by
        rw [← Real.rpow_one_add' hu0.le (by norm_num)]; norm_num
      rw [← this]; ring
    rw [h3] at h2
    refine (h1.trans h2).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    have : 0 < 9 / ℓ ^ 2 := by positivity
    have : 0 < 4 * G ^ 2 * Cs ^ 2 := by positivity
    linarith
  · exact Measurable.of_eval fun j =>
      Measurable.const_mul ((measurable_pi_apply j).comp hsm.snd) (-s)
  · have h1 := hbn0 j
    rw [hj, Chart.vlen] at h1
    simp at h1
  · rcases mul_eq_zero.1 (show χ j x * χ k x = 0 from solve_disj hbox j k hjk x) with h1 | h1
    · rw [hbsupp j x h1, zero_mul]
    · rw [hbsupp k x h1, mul_zero]
  · simp only [hx, ite_true, zero_mul, mul_zero]
  · exact ite_eq_left hx
  · obtain ⟨hn, heq⟩ := hsol X hX
    have hn1 := Real.sqrt_nonneg (latH1 h (sol X).1)
    have h95 : 0 < u ^ (-0.095 : ℝ) := Real.rpow_pos_of_pos hu0 _
    have hr : Real.sqrt (∑ j, (sol X).2 j ^ 2) ≤ Cs * u ^ (-0.095 : ℝ) := by linarith
    constructor
    · rw [solve_vlen]
      have h1 := solve_comb_mass hh hℓ hℓ1 hbox b hble hbsupp (sol X).2
      have h2 : ∑ x, (∑ j, -s * (sol X).2 j * b j x) ^ 2 =
          u * latMass h (fun x => ∑ j, (sol X).2 j * b j x) := by
        rw [latMass, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        simp only [mul_assoc]
        rw [← Finset.mul_sum, mul_pow, neg_sq, hs2]; ring
      have h3 : ∑ j, (sol X).2 j ^ 2 ≤ (Cs * u ^ (-0.095 : ℝ)) ^ 2 :=
        (Real.sqrt_le_left (by positivity)).1 hr
      have h4 : u * (u ^ (-0.095 : ℝ)) ^ 2 = u ^ (0.81 : ℝ) := by
        rw [← Real.rpow_natCast (u ^ (-0.095 : ℝ)) 2, ← Real.rpow_mul hu0.le,
          ← Real.rpow_one_add' hu0.le (by norm_num)]
        norm_num
      have h5 := mul_le_mul_of_nonneg_left (h1.trans
        (mul_le_mul_of_nonneg_left h3 (by positivity))) hu0.le
      rw [h2]
      refine h5.trans (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
        (show 4 * G ^ 2 * Cs ^ 2 ≤ 9 / ℓ ^ 2 + Cp + 4 * G ^ 2 * Cs ^ 2 by
          linarith [show 0 < 9 / ℓ ^ 2 by positivity]) (by positivity)))
      rw [← h4]; ring
    · intro θ hθ
      set τ := Real.exp (-u ^ (0.005 : ℝ)) with hτ
      have hτ0 : 0 < τ := Real.exp_pos _
      have hτ1 : τ ≤ 1 := Real.exp_le_one_iff.2 (by
        have := Real.rpow_pos_of_pos hu0 0.005; linarith)
      set Θ₁ : Site (coreSide M) → ℝ := fun x =>
        -(s⁻¹ * ∑ j, θ j / Chart.vlen (b j) * b j x) with hΘ₁
      have hq : Real.sqrt (∑ j, (θ j / Chart.vlen (b j)) ^ 2) ≤ 8192 * h / ℓ * τ := by
        refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
        rw [mul_pow]
        refine le_trans ?_ (mul_le_mul_of_nonneg_left hθ (sq_nonneg _))
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun j _ => ?_
        rw [div_eq_inv_mul, mul_pow]
        refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (inv_pos.2 (hbn0 j)).le ?_ 2)
          (sq_nonneg _)
        have h1 := inv_anti₀ (by positivity) (hbn j)
        rwa [inv_div] at h1
      have hΘb : ∀ x, |Θ₁ x| ≤ Ct * τ := by
        intro x
        have h1 := (solve_added hdat hℓ mask (fun j => θ j / Chart.vlen (b j)) hq x).1
        simp only [hΘ₁]
        rw [abs_neg, abs_mul, abs_of_pos (inv_pos.2 hs0), hbsum]
        rw [inv_mul_le_iff₀ hs0]
        refine h1.trans ?_
        have h2 : 128 / ℓ * (8192 * h / ℓ * τ) = Ct * τ * h := by rw [hCt, hG]; ring
        rw [h2, hs]
        have h3 : 0 ≤ Ct * τ * h := by positivity
        nlinarith
      set Θ₀ : Site (coreSide M) → ℝ := fun x =>
        (if x ∈ mask then 0 else 1) * (V x + ∑ j, (sol X).2 j * β j x) with hΘ₀
      have hΘ0 : ∀ x, |Θ₀ x| ≤ 2 := fun x => by
        refine (solve_added hdat hℓ mask (sol X).2 hr x).2.trans ?_
        have h1 := H5 u hu5
        have h2 : 128 / ℓ * (Cs * u ^ (-0.095 : ℝ)) = G * Cs * u ^ (-0.095 : ℝ) := by ring
        linarith
      have hX' : ∀ x, X x + -s * ((if x ∈ mask then 0 else 1) * V x) +
          ∑ j, (-s * (sol X).2 j + θ j / Chart.vlen (b j)) * b j x = X x - s * (Θ₀ x + Θ₁ x) := by
        intro x
        have e : ∑ j, (-s * (sol X).2 j + θ j / Chart.vlen (b j)) * b j x =
            -s * ((if x ∈ mask then 0 else 1) * ∑ j, (sol X).2 j * β j x) +
              ∑ j, θ j / Chart.vlen (b j) * b j x := by
          rw [← hbsum, Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun j _ => by ring
        have e2 := mul_inv_cancel₀ hs0.ne'
        rw [e]
        simp only [hΘ₀, hΘ₁]
        linear_combination (∑ j, θ j / Chart.vlen (b j) * b j x) * (-e2)
      intro X'
      have hXe : ∀ x, X' x = X x - s * (Θ₀ x + Θ₁ x) := hX'
      refine ⟨fun x => ?_, ?_⟩
      · rw [hXe, show X x - s * (Θ₀ x + Θ₁ x) - X x = -(s * (Θ₀ x + Θ₁ x)) by ring, abs_neg,
          abs_mul, abs_of_pos hs0]
        have h1 : |Θ₀ x + Θ₁ x| ≤ 2 + Ct := (abs_add_le _ _).trans
          (add_le_add (hΘ0 x) ((hΘb x).trans (mul_le_of_le_one_right hCt0.le hτ1)))
        have h2 : 2 + Ct ≤ Real.sqrt u := Real.le_sqrt_of_sq_le hu7
        have h3 : s ≤ Real.sqrt u := mul_le_of_le_one_left (by linarith) (by linarith)
        calc s * |Θ₀ x + Θ₁ x| ≤ Real.sqrt u * Real.sqrt u :=
              mul_le_mul h3 (h1.trans h2) (abs_nonneg _) (by linarith)
          _ = u := hss
      · refine HF J M d Cp D mask V W g χ β X X' (sol X).1 Θ₁ (sol X).2 hM hd hd5 (by linarith) hu4
          hdat hX hn heq hΘb fun f x => ?_
        have e2 := mul_inv_cancel₀ hs0.ne'
        simp only [packOp]
        rw [hXe x, ← hudef, ← hhdef, ← hs]
        field_simp
        ring

/-- §§45.3, 45.4 for a distance `d` of either sign with `|d| ≤ d₀` and for `log M ≤ Λ u`: the
translation `dst`, the control fields `b` and their number do not depend on the field; the controls
are measurable functions of the field. On the good background the field with controls and with any
`θ` in the ball of radius `e^{-u^{0.005}}` has the form bounds and the witness (45.2) [eq:P42].
The distance enters through `|d|/h² ≤ 1 + Λ/(4π)` only. -/
theorem packet_solve' (Λ : ℝ) (hΛ : 0 < Λ) : ∃ d₀ c : ℝ, 0 < d₀ ∧ 0 < c ∧ ∀ Cb : ℝ, 0 < Cb →
    ∃ C u₀ : ℝ, 0 < C ∧
    ∀ M d : ℝ, 1 ≤ M → |d| ≤ d₀ → u₀ ≤ edgeU M (4 - d) → Real.log M ≤ Λ * edgeU M (4 - d) →
    ∀ mask : Finset (Site (coreSide M)), packH M d ^ 2 * mask.card ≤ edgeU M (4 - d) ^ (-60 : ℝ) →
    ∃ (J : ℕ) (dst : Site (coreSide M) → ℝ) (b : Fin J → Site (coreSide M) → ℝ)
      (ctl : (Site (coreSide M) → ℝ) → Fin J → ℝ),
      let u := edgeU M (4 - d)
      (J : ℝ) ≤ C * u ^ (0.75 : ℝ) ∧ Chart.vlen dst ^ 2 ≤ C * u ^ (0.816 : ℝ) ∧ Measurable ctl ∧
      (∀ j, b j ≠ 0) ∧ (∀ j k, j ≠ k → ∀ x, b j x * b k x = 0) ∧
      (∀ x ∈ mask, dst x = 0 ∧ ∀ j, b j x = 0) ∧
      ∀ X, BackgroundOK Cb M d X → Chart.vlen (fun x => ∑ j, ctl X j * b j x) ^ 2 ≤
          C * u ^ (0.81 : ℝ) ∧
        ∀ θ : Fin J → ℝ, ∑ j, θ j ^ 2 ≤ Real.exp (-u ^ (0.005 : ℝ)) ^ 2 →
          let X' := fun x => X x + dst x + ∑ j, (ctl X j + θ j / Chart.vlen (b j)) * b j x
          (∀ x, |X' x - X x| ≤ u) ∧ FormOK (3 / 4) (u ^ 6 / 2) M d X' ∧
            ∃ ψ, IsWitness (Real.exp (-(c * u ^ (0.005 : ℝ)))) M d X' ψ := by
  classical
  obtain ⟨ℓ, ε, h₀, hℓ, hℓ1, hε, hε1, hh₀, hh₀1, HE⟩ := solve_exists_sol'
  obtain ⟨K, c, Cp, h₁, u₁, hK, hc, hCp, hh₁, hu₁, HD⟩ := solve_setup hε ℓ hℓ hℓ1
  obtain ⟨d₁, u₂, hd₁, hd₁', HM⟩ := solve_mesh' (lt_min hh₀ hh₁)
  refine ⟨d₁, min c 1 / 2, hd₁, by positivity, fun Cb hCb => ?_⟩
  obtain ⟨Cs, u₃, hCs, HE⟩ := HE Cb K hCb hK
  set G : ℝ := 128 / ℓ with hG
  have hG0 : 0 < G := by positivity
  set Ct : ℝ := G * (8192 / ℓ) with hCt
  have hCt0 : 0 < Ct := by positivity
  obtain ⟨u₄, HF⟩ := solve_field' hΛ hCb hCs hCt0 hK hc hℓ hε1
  obtain ⟨u₅, H5⟩ := solve_small (G * Cs) one_pos
  obtain ⟨u₆, H6⟩ := solve_small 1 (by positivity : 0 < 3 / 4 * (ℓ / 4096) ^ 2)
  refine ⟨9 / ℓ ^ 2 + Cp + 4 * G ^ 2 * Cs ^ 2,
    max (max u₁ (max u₂ u₃)) (max (max u₄ u₅) (max u₆ ((2 + Ct) ^ 2))), by positivity, ?_⟩
  intro M d hM hda hu hΛM mask hmask
  simp only [max_le_iff] at hu
  obtain ⟨⟨hu1, hu2, hu3⟩, ⟨hu4, hu5⟩, hu6, hu7⟩ := hu
  have hd5 := (le_abs_self d).trans (hda.trans hd₁')
  have hu65 := hu₁.trans hu1
  have hu1' : 1 ≤ edgeU M (4 - d) := by linarith
  obtain ⟨hrange, hN1, -⟩ := Annular.core_range' hM hd5 hu1'
  have hhh := HM M d hM hda hu2
  rw [le_min_iff] at hhh
  have hh := hrange.h_pos
  obtain ⟨J, D, V, W, g, χ, β, hdat⟩ := HD (coreSide M) (packH M d) (edgeU M (4 - d))
      hh hhh.2 hu1 hN1
  obtain ⟨sol, hsm, hsol⟩ := HE J M d c Cp D mask V W g χ β hM hd5 hhh.1 hu3 hmask hdat
  set u := edgeU M (4 - d) with hudef
  set h := packH M d with hhdef
  have hu0 : 0 < u := by linarith
  have hsu : 1 ≤ Real.sqrt u := Real.one_le_sqrt.2 hu1'
  have hss := Real.mul_self_sqrt hu0.le
  set s := h * Real.sqrt u with hs
  have hs0 : 0 < s := by positivity
  have hs2 : s ^ 2 = h ^ 2 * u := by rw [hs, mul_pow, Real.sq_sqrt hu0.le]
  obtain ⟨p1, p2, p3, p4, p5⟩ := solve_powers hu1'
  have hmask' : h ^ 2 * mask.card ≤ 3 / 4 * (ℓ / 4096) ^ 2 := by
    refine hmask.trans (le_trans ?_ (H6 u hu6))
    rw [one_mul]
    exact Real.rpow_le_rpow_of_exponent_le hu1' (by norm_num)
  set b : Fin J → Site (coreSide M) → ℝ := fun j x => if x ∈ mask then 0 else β j x with hb
  have hbn : ∀ j, ℓ / (8192 * h) ≤ Chart.vlen (b j) := solve_ctl_norm hdat hh hℓ mask hmask'
  have hbn0 : ∀ j, 0 < Chart.vlen (b j) := fun j => lt_of_lt_of_le (by positivity) (hbn j)
  have hbsupp : ∀ j x, χ j x = 0 → b j x = 0 := fun j x hx => by
    simp only [hb]; split_ifs
    · rfl
    · exact hdat.ctl_supp j x hx
  have hble : ∀ j x, |b j x| ≤ G := fun j x => by
    simp only [hb]; split_ifs
    · rw [abs_zero]; exact hG0.le
    · exact hdat.ctl_le j x
  have hbsum : ∀ (r : Fin J → ℝ) x, ∑ j, r j * b j x =
      (if x ∈ mask then 0 else 1) * ∑ j, r j * β j x := fun r x => by
    simp only [hb]; split_ifs
    · simp
    · rw [one_mul]
  obtain ⟨a₀, s₀, hbox⟩ := hdat.boxes
  refine ⟨J, fun x => -s * ((if x ∈ mask then 0 else 1) * V x), b, fun X j => -s * (sol X).2 j,
    ?_, ?_, ?_, fun j hj => ?_, fun j k hjk x => ?_, fun x hx => ⟨?_, fun j => ?_⟩, fun X hX => ?_⟩
  · have h1 := hdat.card
    rw [Fintype.card_fin] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right
        (by linarith [show 0 < 4 * G ^ 2 * Cs ^ 2 by positivity])
      (by positivity))
  · rw [solve_vlen]
    have h1 : ∑ x, (-s * ((if x ∈ mask then 0 else 1) * V x)) ^ 2 ≤ u * latMass h V := by
      rw [latMass, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun x _ => ?_
      split_ifs
      · have : 0 ≤ u * (h ^ 2 * V x ^ 2) := by positivity
        simpa using this
      · rw [one_mul, mul_pow, neg_sq, hs2]
        exact le_of_eq (by ring)
    have h2 := mul_le_mul_of_nonneg_left hdat.potMass hu0.le
    have h3 : u * (Cp * u ^ (-0.184 : ℝ)) = Cp * u ^ (0.816 : ℝ) := by
      have : u * u ^ (-0.184 : ℝ) = u ^ (0.816 : ℝ) := by
        rw [← Real.rpow_one_add' hu0.le (by norm_num)]; norm_num
      rw [← this]; ring
    rw [h3] at h2
    refine (h1.trans h2).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    have : 0 < 9 / ℓ ^ 2 := by positivity
    have : 0 < 4 * G ^ 2 * Cs ^ 2 := by positivity
    linarith
  · exact Measurable.of_eval fun j =>
      Measurable.const_mul ((measurable_pi_apply j).comp hsm.snd) (-s)
  · have h1 := hbn0 j
    rw [hj, Chart.vlen] at h1
    simp at h1
  · rcases mul_eq_zero.1 (show χ j x * χ k x = 0 from solve_disj hbox j k hjk x) with h1 | h1
    · rw [hbsupp j x h1, zero_mul]
    · rw [hbsupp k x h1, mul_zero]
  · simp only [hx, ite_true, zero_mul, mul_zero]
  · exact ite_eq_left hx
  · obtain ⟨hn, heq⟩ := hsol X hX
    have hn1 := Real.sqrt_nonneg (latH1 h (sol X).1)
    have h95 : 0 < u ^ (-0.095 : ℝ) := Real.rpow_pos_of_pos hu0 _
    have hr : Real.sqrt (∑ j, (sol X).2 j ^ 2) ≤ Cs * u ^ (-0.095 : ℝ) := by linarith
    constructor
    · rw [solve_vlen]
      have h1 := solve_comb_mass hh hℓ hℓ1 hbox b hble hbsupp (sol X).2
      have h2 : ∑ x, (∑ j, -s * (sol X).2 j * b j x) ^ 2 =
          u * latMass h (fun x => ∑ j, (sol X).2 j * b j x) := by
        rw [latMass, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        simp only [mul_assoc]
        rw [← Finset.mul_sum, mul_pow, neg_sq, hs2]; ring
      have h3 : ∑ j, (sol X).2 j ^ 2 ≤ (Cs * u ^ (-0.095 : ℝ)) ^ 2 :=
        (Real.sqrt_le_left (by positivity)).1 hr
      have h4 : u * (u ^ (-0.095 : ℝ)) ^ 2 = u ^ (0.81 : ℝ) := by
        rw [← Real.rpow_natCast (u ^ (-0.095 : ℝ)) 2, ← Real.rpow_mul hu0.le,
          ← Real.rpow_one_add' hu0.le (by norm_num)]
        norm_num
      have h5 := mul_le_mul_of_nonneg_left (h1.trans
        (mul_le_mul_of_nonneg_left h3 (by positivity))) hu0.le
      rw [h2]
      refine h5.trans (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
        (show 4 * G ^ 2 * Cs ^ 2 ≤ 9 / ℓ ^ 2 + Cp + 4 * G ^ 2 * Cs ^ 2 by
          linarith [show 0 < 9 / ℓ ^ 2 by positivity]) (by positivity)))
      rw [← h4]; ring
    · intro θ hθ
      set τ := Real.exp (-u ^ (0.005 : ℝ)) with hτ
      have hτ0 : 0 < τ := Real.exp_pos _
      have hτ1 : τ ≤ 1 := Real.exp_le_one_iff.2 (by
        have := Real.rpow_pos_of_pos hu0 0.005; linarith)
      set Θ₁ : Site (coreSide M) → ℝ := fun x =>
        -(s⁻¹ * ∑ j, θ j / Chart.vlen (b j) * b j x) with hΘ₁
      have hq : Real.sqrt (∑ j, (θ j / Chart.vlen (b j)) ^ 2) ≤ 8192 * h / ℓ * τ := by
        refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
        rw [mul_pow]
        refine le_trans ?_ (mul_le_mul_of_nonneg_left hθ (sq_nonneg _))
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun j _ => ?_
        rw [div_eq_inv_mul, mul_pow]
        refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (inv_pos.2 (hbn0 j)).le ?_ 2)
          (sq_nonneg _)
        have h1 := inv_anti₀ (by positivity) (hbn j)
        rwa [inv_div] at h1
      have hΘb : ∀ x, |Θ₁ x| ≤ Ct * τ := by
        intro x
        have h1 := (solve_added hdat hℓ mask (fun j => θ j / Chart.vlen (b j)) hq x).1
        simp only [hΘ₁]
        rw [abs_neg, abs_mul, abs_of_pos (inv_pos.2 hs0), hbsum]
        rw [inv_mul_le_iff₀ hs0]
        refine h1.trans ?_
        have h2 : 128 / ℓ * (8192 * h / ℓ * τ) = Ct * τ * h := by rw [hCt, hG]; ring
        rw [h2, hs]
        have h3 : 0 ≤ Ct * τ * h := by positivity
        nlinarith
      set Θ₀ : Site (coreSide M) → ℝ := fun x =>
        (if x ∈ mask then 0 else 1) * (V x + ∑ j, (sol X).2 j * β j x) with hΘ₀
      have hΘ0 : ∀ x, |Θ₀ x| ≤ 2 := fun x => by
        refine (solve_added hdat hℓ mask (sol X).2 hr x).2.trans ?_
        have h1 := H5 u hu5
        have h2 : 128 / ℓ * (Cs * u ^ (-0.095 : ℝ)) = G * Cs * u ^ (-0.095 : ℝ) := by ring
        linarith
      have hX' : ∀ x, X x + -s * ((if x ∈ mask then 0 else 1) * V x) +
          ∑ j, (-s * (sol X).2 j + θ j / Chart.vlen (b j)) * b j x = X x - s * (Θ₀ x + Θ₁ x) := by
        intro x
        have e : ∑ j, (-s * (sol X).2 j + θ j / Chart.vlen (b j)) * b j x =
            -s * ((if x ∈ mask then 0 else 1) * ∑ j, (sol X).2 j * β j x) +
              ∑ j, θ j / Chart.vlen (b j) * b j x := by
          rw [← hbsum, Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun j _ => by ring
        have e2 := mul_inv_cancel₀ hs0.ne'
        rw [e]
        simp only [hΘ₀, hΘ₁]
        linear_combination (∑ j, θ j / Chart.vlen (b j) * b j x) * (-e2)
      intro X'
      have hXe : ∀ x, X' x = X x - s * (Θ₀ x + Θ₁ x) := hX'
      refine ⟨fun x => ?_, ?_⟩
      · rw [hXe, show X x - s * (Θ₀ x + Θ₁ x) - X x = -(s * (Θ₀ x + Θ₁ x)) by ring, abs_neg,
          abs_mul, abs_of_pos hs0]
        have h1 : |Θ₀ x + Θ₁ x| ≤ 2 + Ct := (abs_add_le _ _).trans
          (add_le_add (hΘ0 x) ((hΘb x).trans (mul_le_of_le_one_right hCt0.le hτ1)))
        have h2 : 2 + Ct ≤ Real.sqrt u := Real.le_sqrt_of_sq_le hu7
        have h3 : s ≤ Real.sqrt u := mul_le_of_le_one_left (by linarith) (by linarith)
        calc s * |Θ₀ x + Θ₁ x| ≤ Real.sqrt u * Real.sqrt u :=
              mul_le_mul h3 (h1.trans h2) (abs_nonneg _) (by linarith)
          _ = u := hss
      · refine HF J M d Cp D mask V W g χ β X X' (sol X).1 Θ₁ (sol X).2 hM hd5 (by linarith) hu4 hΛM
          hdat hX hn heq hΘb fun f x => ?_
        have e2 := mul_inv_cancel₀ hs0.ne'
        simp only [packOp]
        rw [hXe x, ← hudef, ← hhdef, ← hs]
        field_simp
        ring

end AndersonEdge.Packet
