module

public import AndersonEdge.Warm.CleanDrift
public import AndersonEdge.Warm.CleanStep

/-!
# The relative comparison of the forms (§17.3)

The references `U_s` and `𝓛̄_s`, inverse to each other on the range of `Π₀`, of §17.3 [sub:warm-3]
(`edgeForm_ref`), and the inverse forms `𝒦 = 𝓛⁻¹` at the nodes of a run before its stop
(`edgeForm_run`): outside a small event `(1 − t)U_s ≼ 𝒦 ≼ (1 + t)U_s` with
`t = C₃(log u)²b₀^{1/3}`.

At the free state `𝓛` is the form of a symmetric nonnegative kernel with all row sums `c₀ = β/K`,
so that `𝓛 ≼ 2c₀Π₀`.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory Filter
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Fourier Anderson2D.Stage Anderson2D.Spatial Anderson2D.PathWarm
open Anderson2D.Warm
open scoped Real

noncomputable section

namespace AndersonEdge

variable {l : ℕ} [NeZero l]

/-! ### The data at a positive root -/

/-- A symmetric matrix that kills the constants has the same form at `f` and at `Π₀f`. -/
private theorem cleanForm_reduce {A : Matrix (Site l) (Site l) ℝ} (hA : Aᵀ = A)
    (hAP : A * constProj = 0) (f : Site l → ℝ) :
    f ⬝ᵥ (A *ᵥ f) = (offConst *ᵥ f) ⬝ᵥ (A *ᵥ (offConst *ᵥ f)) := by
  have hPA := stb_PX hA hAP
  have e : offConstᵀ * A * offConst = A := by
    rw [stb_proj.2.2.2.2.2, offConst, Matrix.sub_mul, Matrix.one_mul, hPA, sub_zero,
      Matrix.mul_sub, Matrix.mul_one, hAP, sub_zero]
  rw [← stb_dot_conj, e]

/-- The form order between symmetric matrices that kill the constants is decided on the range of
`Π₀`. -/
private theorem cleanForm_loewner_off {A B : Matrix (Site l) (Site l) ℝ} (hA : Aᵀ = A)
    (hB : Bᵀ = B) (hAP : A * constProj = 0) (hBP : B * constProj = 0)
    (h : ∀ f : Site l → ℝ, offConst *ᵥ f = f → f ⬝ᵥ (A *ᵥ f) ≤ f ⬝ᵥ (B *ᵥ f)) :
    LoewnerLe A B := fun f => by
  rw [cleanForm_reduce hA hAP, cleanForm_reduce hB hBP]
  exact h _ (by rw [mulVec_mulVec, stb_proj.2.2.2.2.1])

/-- The form of `diag(T1) − T` for a symmetric `T`. -/
private theorem cleanForm_lapForm {T : Matrix (Site l) (Site l) ℝ} (hT : ∀ a b, T a b = T b a)
    (f : Site l → ℝ) :
    f ⬝ᵥ ((diagonal (fun a => ∑ b, T a b) - T) *ᵥ f) =
      (∑ a, ∑ b, T a b * (f a - f b) ^ 2) / 2 := by
  have h1 : f ⬝ᵥ ((diagonal (fun a => ∑ b, T a b) - T) *ᵥ f) =
      (∑ a, ∑ b, T a b * f a ^ 2) - ∑ a, ∑ b, T a b * (f a * f b) := by
    rw [sub_mulVec, dotProduct_sub]
    congr 1
    · refine Finset.sum_congr rfl fun a _ => ?_
      rw [mulVec_diagonal, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun b _ => by ring
    · refine Finset.sum_congr rfl fun a _ => ?_
      rw [mulVec, dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun b _ => by ring
  have h2 : ∑ a, ∑ b, T a b * f b ^ 2 = ∑ a, ∑ b, T a b * f a ^ 2 := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by rw [hT b a]
  have h3 : ∑ a, ∑ b, T a b * (f a - f b) ^ 2 = ((∑ a, ∑ b, T a b * f a ^ 2) +
      ∑ a, ∑ b, T a b * f b ^ 2) - 2 * ∑ a, ∑ b, T a b * (f a * f b) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  rw [h1, h3, h2]
  ring

/-- At a positive root the kernel `T⁰` of the data of §17.2 is symmetric and its row sums are the
masses (the Ward identities). -/
private theorem cleanForm_ward {E u γ Y : ℝ} (hu : 0 < u) (hγ : 0 < γ) (hY : 0 < Y)
    {p : (Site l → ℝ) × ℝ} {ν : Site l → ℂ}
    (hr : IsPositiveRoot (respHam p.1) E (remVar γ p.2) ν) :
    (∀ a b, (clData E u γ Y p ν).T0 a b = (clData E u γ Y p ν).T0 b a) ∧
      ∀ a, ∑ b, (clData E u γ Y p ν).T0 a b = (clData E u γ Y p ν).mass a := by
  set br : RespData l := ⟨1 / γ, remVar γ p.2, (fieldPencil (respHam p.1) E (remVar γ p.2) ν)⁻¹,
    ν⟩ with hbr
  have hbm : br.m = 1 / γ := by simp only [hbr]
  have hbβ : br.β = remVar γ p.2 := by simp only [hbr]
  have hbν : br.ν = ν := by simp only [hbr]
  have hbG : br.G = (fieldPencil (respHam p.1) E br.β br.ν)⁻¹ := by simp only [hbr]
  have hm0 : 0 < br.m := by rw [hbm]; positivity
  have hβ0 : 0 < br.β := by rw [hbβ]; exact mul_pos hγ (Real.exp_pos _)
  have hr' : IsPositiveRoot (respHam p.1) E br.β br.ν := by rw [hbβ, hbν]; exact hr
  obtain ⟨-, hCs, hrow⟩ := typicalImproveSteps_wardC (gen_herm p.1) (gen_real p.1) br hm0 hβ0
    hr' hbG
  have hC : ∀ a b, (clData E u γ Y p ν).C a b = br.C a b := by
    intro a b
    have hY' : (Y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hY.ne'
    have hsq : (Real.sqrt Y : ℂ) ^ 2 = (Y : ℂ) := by exact_mod_cast Real.sq_sqrt hY.le
    have hsY : (Real.sqrt Y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hY).ne'
    have hya : ∀ x, ((Real.sqrt ((clData E u γ Y p ν).y x) : ℝ) : ℂ) =
        (Real.sqrt (ν x).im : ℂ) / (Real.sqrt Y : ℂ) := by
      intro x
      have h1 : (clData E u γ Y p ν).y x = (ν x).im / Y := by
        simp only [RespData.y, clData, Complex.div_ofReal_im]
      rw [h1, Real.sqrt_div (hr.2.2 x).le, Complex.ofReal_div]
    have hβ : (clData E u γ Y p ν).β = Y ^ 2 * remVar γ p.2 := by simp only [clData]
    have hG : (clData E u γ Y p ν).G a b =
        ((Y⁻¹ : ℝ) : ℂ) * (fieldPencil (respHam p.1) E (remVar γ p.2) ν)⁻¹ a b := by
      simp only [clData, Matrix.smul_apply, smul_eq_mul]
    have h1 : (clData E u γ Y p ν).C a b = ((clData E u γ Y p ν).β : ℂ) *
        (Real.sqrt ((clData E u γ Y p ν).y a) : ℂ) * (clData E u γ Y p ν).G a b *
        (Real.sqrt ((clData E u γ Y p ν).y b) : ℂ) := by
      simp only [RespData.C, of_apply]
    have h2 : br.C a b = (remVar γ p.2 : ℂ) * (Real.sqrt (ν a).im : ℂ) *
        (fieldPencil (respHam p.1) E (remVar γ p.2) ν)⁻¹ a b * (Real.sqrt (ν b).im : ℂ) := by
      simp only [RespData.C, RespData.y, hbr, of_apply]
    rw [h1, h2, hya a, hya b, hβ, hG]
    push_cast
    field_simp
    rw [hsq]
    ring
  have hmd : (clData E u γ Y p ν).m = u / Y := by simp only [clData]
  have hmass : ∀ a, (clData E u γ Y p ν).mass a = Y * remVar γ p.2 * (ν a).im ^ 2 / u := by
    intro a
    have hβ : (clData E u γ Y p ν).β = Y ^ 2 * remVar γ p.2 := by simp only [clData]
    have hy : (clData E u γ Y p ν).y a = (ν a).im / Y := by
      simp only [RespData.y, clData, Complex.div_ofReal_im]
    simp only [RespData.mass, RespData.h, hβ, hmd, hy]
    field_simp
  refine ⟨fun a b => ?_, fun a => ?_⟩
  · simp only [RespData.T0, hC]
    rw [hCs a b]
  · have h1 : ∑ b, (clData E u γ Y p ν).T0 a b = (∑ b, ‖br.C a b‖ ^ 2) / (u / Y) := by
      simp only [RespData.T0, hC, hmd, Finset.sum_div]
    have hbmass : br.mass a = remVar γ p.2 * γ * (ν a).im ^ 2 := by
      simp only [RespData.mass, RespData.h, RespData.y, hbm, hbβ, hbν]
      field_simp
    rw [h1, hrow a, hbm, hbmass, hmass]
    field_simp

/-- On the torus, a function `f` with `f_a = f_b` wherever the resolvent of the pencil has a nonzero
entry `(a, b)` is constant: the diagonal matrix of `f` commutes with the pencil, hence with the
hopping. -/
private theorem cleanForm_const {E β : ℝ} {Z : Site l → ℝ} {ν : Site l → ℂ} {f : Site l → ℝ}
    (hdet : IsUnit (fieldPencil (respHam Z) E β ν).det)
    (hG : ∀ a b, (fieldPencil (respHam Z) E β ν)⁻¹ a b ≠ 0 → f a = f b) (x : Site l) :
    f x = f 0 := by
  set P := fieldPencil (respHam Z) E β ν with hP
  set D : Matrix (Site l) (Site l) ℂ := diagonal fun a => (f a : ℂ) with hD
  have hGD : P⁻¹ * D = D * P⁻¹ := by
    ext a b
    rw [hD, mul_diagonal, diagonal_mul]
    by_cases h : P⁻¹ a b = 0
    · rw [h, zero_mul, mul_zero]
    · rw [hG a b h, mul_comm]
  have hPD : P * D = D * P := by
    calc P * D = P * D * (P⁻¹ * P) := by rw [nonsing_inv_mul _ hdet, Matrix.mul_one]
      _ = P * (D * P⁻¹) * P := by simp only [Matrix.mul_assoc]
      _ = P * (P⁻¹ * D) * P := by rw [hGD]
      _ = D * P := by rw [← Matrix.mul_assoc P, mul_nonsing_inv _ hdet, Matrix.one_mul]
  have hstep : ∀ a e : Site l, hopping l a (a + e) ≠ 0 → f (a + e) = f a := by
    intro a e hne
    by_cases hae : a + e = a
    · rw [hae]
    have hae' : a ≠ a + e := fun h' => hae h'.symm
    have h := congrFun (congrFun hPD a) (a + e)
    rw [hD, mul_diagonal, diagonal_mul] at h
    have hPa : P a (a + e) = hopping l a (a + e) := by
      simp only [hP, fieldPencil, respHam, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
        diagonal_apply_ne _ hae', one_apply_ne hae', smul_zero, add_zero, sub_zero]
    rw [hPa, mul_comm (f a : ℂ)] at h
    exact_mod_cast mul_left_cancel₀ hne h
  have hone : ∀ a : Site l, f (a + (1, 0)) = f a ∧ f (a + (0, 1)) = f a := by
    intro a
    have hnn : ∀ (Q : Prop) [Decidable Q], (0 : ℝ) ≤ (if Q then (1 : ℂ) else 0).re := by
      intro Q _
      split_ifs <;> simp
    refine ⟨hstep a (1, 0) fun h => ?_, hstep a (0, 1) fun h => ?_⟩
    · have h' := congrArg Complex.re h
      simp only [hopping, of_apply, Complex.add_re, Complex.zero_re] at h'
      simp only [ite_true, Complex.one_re] at h'
      linarith [hnn (a + (1, 0) = a - (1, 0)), hnn (a + (1, 0) = a + (0, 1)),
        hnn (a + (1, 0) = a - (0, 1))]
    · have h' := congrArg Complex.re h
      simp only [hopping, of_apply, Complex.add_re, Complex.zero_re] at h'
      simp only [ite_true, Complex.one_re] at h'
      linarith [hnn (a + (0, 1) = a + (1, 0)), hnn (a + (0, 1) = a - (1, 0)),
        hnn (a + (0, 1) = a - (0, 1))]
  have h10 : ∀ (n : ℕ) (a : Site l), f (a + n • ((1, 0) : Site l)) = f a := by
    intro n a
    induction n with
    | zero => rw [zero_nsmul, add_zero]
    | succ n ih => rw [succ_nsmul, ← add_assoc, (hone _).1, ih]
  have h01 : ∀ (n : ℕ) (a : Site l), f (a + n • ((0, 1) : Site l)) = f a := by
    intro n a
    induction n with
    | zero => rw [zero_nsmul, add_zero]
    | succ n ih => rw [succ_nsmul, ← add_assoc, (hone _).2, ih]
  have hx : x = 0 + x.1.val • ((1, 0) : Site l) + x.2.val • ((0, 1) : Site l) := by
    ext <;> simp
  have h := (h01 x.2.val (0 + x.1.val • ((1, 0) : Site l))).trans (h10 x.1.val 0)
  rwa [← hx] at h

/-- At a positive root `𝓛` of the data of §17.2 is symmetric, kills the constants, is `≽ 0` with
`𝓛 + Π` invertible, and `𝓛 ≼ 2κΠ₀` if all masses are at most `κ`. -/
private theorem cleanForm_rootLap {E u γ Y : ℝ} (hu : 0 < u) (hγ : 0 < γ) (hY : 0 < Y)
    {p : (Site l → ℝ) × ℝ} {ν : Site l → ℂ}
    (hr : IsPositiveRoot (respHam p.1) E (remVar γ p.2) ν) :
    (clData E u γ Y p ν).Lapᵀ = (clData E u γ Y p ν).Lap ∧
      (clData E u γ Y p ν).Lap * constProj = 0 ∧
      IsUnit ((clData E u γ Y p ν).Lap + constProj).det ∧
      LoewnerLe 0 (clData E u γ Y p ν).Lap ∧
      ∀ κ, (∀ a, (clData E u γ Y p ν).mass a ≤ κ) →
        LoewnerLe (clData E u γ Y p ν).Lap ((2 * κ) • offConst) := by
  obtain ⟨hTs, hrow⟩ := cleanForm_ward hu hγ hY hr
  set d := clData E u γ Y p ν with hd
  have hmd : d.m = u / Y := by simp only [hd, clData]
  have hm0 : 0 < d.m := by rw [hmd]; positivity
  set T : Matrix (Site l) (Site l) ℝ := of d.T0 with hT
  have hTa : ∀ a b, T a b = d.T0 a b := fun a b => by rw [hT, of_apply]
  have hTs' : ∀ a b, T a b = T b a := fun a b => by rw [hTa, hTa, hTs a b]
  have hrow' : ∀ a, ∑ b, T a b = d.mass a := fun a => by simp only [hTa, hrow a]
  have hLap : d.Lap = diagonal (fun a => ∑ b, T a b) - T := by
    have e : (fun a => ∑ b, T a b) = d.mass := funext hrow'
    rw [e, hT, RespData.Lap]
  have hform : ∀ f : Site l → ℝ,
      f ⬝ᵥ (d.Lap *ᵥ f) = (∑ a, ∑ b, T a b * (f a - f b) ^ 2) / 2 := fun f => by
    rw [hLap]
    exact cleanForm_lapForm hTs' f
  have hT0 : ∀ a b, 0 ≤ T a b := fun a b => by
    rw [hTa]
    exact div_nonneg (sq_nonneg _) hm0.le
  have hsym : d.Lapᵀ = d.Lap := by
    rw [hLap, transpose_sub, diagonal_transpose]
    congr 1
    ext a b
    exact hTs' b a
  have hkill : d.Lap * constProj = 0 := by
    ext a b
    rw [hLap]
    simp only [Matrix.mul_apply, constProj, of_apply, Matrix.zero_apply, ← Finset.sum_mul,
      Matrix.sub_apply, Finset.sum_sub_distrib, diagonal_apply, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true, sub_self, zero_mul]
  have h0 : LoewnerLe 0 d.Lap := fun f => by
    rw [zero_mulVec, dotProduct_zero, hform]
    exact div_nonneg (Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
      mul_nonneg (hT0 a b) (sq_nonneg _)) zero_le_two
  refine ⟨hsym, hkill, ?_, h0, fun κ hκ f => ?_⟩
  · rw [isUnit_iff_ne_zero]
    intro h
    obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
    have h1 : v ⬝ᵥ (d.Lap *ᵥ v) + v ⬝ᵥ (constProj *ᵥ v) = 0 := by
      rw [← dotProduct_add, ← add_mulVec, hv, dotProduct_zero]
    have hP : v ⬝ᵥ (constProj *ᵥ v) = (Fintype.card (Site l) : ℝ)⁻¹ * (∑ x, v x) ^ 2 := by
      have e : (constProj : Matrix (Site l) (Site l) ℝ) *ᵥ v =
          fun _ => (Fintype.card (Site l) : ℝ)⁻¹ * ∑ b, v b := by
        ext a
        simp [constProj, mulVec, dotProduct, Finset.mul_sum]
      rw [e, dotProduct, ← Finset.sum_mul]
      ring
    have hP0 : 0 ≤ v ⬝ᵥ (constProj *ᵥ v) := by
      rw [hP]
      exact mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) (sq_nonneg _)
    have hL0 : 0 ≤ v ⬝ᵥ (d.Lap *ᵥ v) := by
      have := h0 v
      rwa [zero_mulVec, dotProduct_zero] at this
    have hL : ∑ a, ∑ b, T a b * (v a - v b) ^ 2 = 0 := by
      have := hform v
      linarith
    have hterm : ∀ a b, T a b * (v a - v b) ^ 2 = 0 := by
      intro a b
      have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
        mul_nonneg (hT0 a b) (sq_nonneg _)).1 hL a (Finset.mem_univ _)
      exact (Finset.sum_eq_zero_iff_of_nonneg fun b _ =>
        mul_nonneg (hT0 a b) (sq_nonneg _)).1 h2 b (Finset.mem_univ _)
    have hG : ∀ a b, (fieldPencil (respHam p.1) E (remVar γ p.2) ν)⁻¹ a b ≠ 0 → v a = v b := by
      intro a b hab
      by_contra hne
      have hT1 : T a b = 0 :=
        (mul_eq_zero.1 (hterm a b)).resolve_right (pow_ne_zero 2 (sub_ne_zero.2 hne))
      have hC : d.C a b = 0 := by
        rw [hTa, RespData.T0, div_eq_zero_iff] at hT1
        exact norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 (hT1.resolve_right hm0.ne'))
      have hy : ∀ x, 0 < d.y x := fun x => by
        have h1 : d.y x = (ν x).im / Y := by
          simp only [hd, RespData.y, clData, Complex.div_ofReal_im]
        rw [h1]
        exact div_pos (hr.2.2 x) hY
      have hβ : 0 < d.β := by
        have e : d.β = Y ^ 2 * remVar γ p.2 := by simp only [hd, clData]
        rw [e]
        exact mul_pos (pow_pos hY 2) (mul_pos hγ (Real.exp_pos _))
      have hGd : d.G a b =
          ((Y⁻¹ : ℝ) : ℂ) * (fieldPencil (respHam p.1) E (remVar γ p.2) ν)⁻¹ a b := by
        simp only [hd, clData, Matrix.smul_apply, smul_eq_mul]
      have hs : ∀ x, ((Real.sqrt (d.y x) : ℝ) : ℂ) ≠ 0 := fun x =>
        Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (hy x)).ne'
      have hG0 : d.G a b = 0 := by
        have h' : (d.β : ℂ) * (Real.sqrt (d.y a) : ℂ) * d.G a b * (Real.sqrt (d.y b) : ℂ) = 0 := by
          rw [← hC]
          simp only [RespData.C, of_apply]
        have h1 := (mul_eq_zero.1 h').resolve_right (hs b)
        exact (mul_eq_zero.1 h1).resolve_left
          (mul_ne_zero (Complex.ofReal_ne_zero.2 hβ.ne') (hs a))
      rw [hGd] at hG0
      exact hab ((mul_eq_zero.1 hG0).resolve_left (Complex.ofReal_ne_zero.2 (inv_ne_zero hY.ne')))
    have hconst := cleanForm_const hr.1 hG
    have hsum : ∑ x, v x = (Fintype.card (Site l) : ℝ) * v 0 := by
      rw [Finset.sum_congr rfl fun x _ => hconst x, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul]
    have hv00 : v 0 = 0 := by
      have hN : (0 : ℝ) < Fintype.card (Site l) := by exact_mod_cast Fintype.card_pos
      have h2 : (Fintype.card (Site l) : ℝ)⁻¹ * (∑ x, v x) ^ 2 = 0 := by
        rw [← hP]
        linarith
      rw [hsum] at h2
      have h3 : (Fintype.card (Site l) : ℝ) * v 0 ^ 2 = 0 := by
        rw [← h2]
        field_simp
      exact (pow_eq_zero_iff two_ne_zero).1 ((mul_eq_zero.1 h3).resolve_left hN.ne')
    exact hv0 (funext fun x => (hconst x).trans hv00)
  · have hred := cleanForm_reduce hsym hkill f
    set g := offConst *ᵥ f with hg
    have hgg : f ⬝ᵥ (offConst *ᵥ f) = g ⬝ᵥ g := by
      have h2 := stb_dot_conj offConst 1 f
      rw [stb_proj.2.2.2.2.2, Matrix.mul_one, stb_proj.2.2.2.2.1, one_mulVec] at h2
      exact h2
    rw [smul_mulVec, dotProduct_smul, smul_eq_mul, hred, ← hg, hgg, hform]
    have h1 : ∑ a, ∑ b, T a b * (g a - g b) ^ 2 ≤
        ∑ a, ∑ b, (2 * (T a b * g a ^ 2) + 2 * (T a b * g b ^ 2)) :=
      Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => by
        nlinarith [mul_nonneg (hT0 a b) (sq_nonneg (g a + g b))]
    have h2 : ∑ a, ∑ b, T a b * g b ^ 2 = ∑ a, ∑ b, T a b * g a ^ 2 := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by rw [hTs' b a]
    have h3 : ∑ a, ∑ b, T a b * g a ^ 2 ≤ κ * (g ⬝ᵥ g) := by
      rw [dotProduct, Finset.mul_sum]
      refine Finset.sum_le_sum fun a _ => ?_
      rw [← Finset.sum_mul, hrow' a, sq]
      exact mul_le_mul_of_nonneg_right (hκ a) (mul_self_nonneg _)
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at h1
    rw [h2] at h1
    linarith

/-- The data at time zero: `c₀ = β/K = Y³γ/u > 0`, and every mass is `c₀`. -/
private theorem cleanForm_point {E u γ : ℝ} (hu : 0 < u) (hγ : 0 < γ) {m : ℂ}
    (hm : FreeRoot l E γ m) :
    (clData (l := l) E u γ m.im (0, 0) (fun _ => m)).β /
        (clData (l := l) E u γ m.im (0, 0) (fun _ => m)).m = m.im ^ 3 * γ / u ∧
      0 < m.im ^ 3 * γ / u ∧
      ∀ a, (clData (l := l) E u γ m.im (0, 0) (fun _ => m)).mass a =
        (clData (l := l) E u γ m.im (0, 0) (fun _ => m)).β /
          (clData (l := l) E u γ m.im (0, 0) (fun _ => m)).m := by
  have hY := edgeDefs_root_im hγ hm
  refine ⟨?_, by positivity, fun a => ?_⟩
  · simp only [clData, remVar, neg_zero, Real.exp_zero, mul_one]
    field_simp
  · have hy : (clData (l := l) E u γ m.im (0, 0) (fun _ => m)).y a = 1 := by
      simp only [RespData.y, clData, Complex.div_ofReal_im, div_self hY.ne']
    rw [RespData.mass, hy, one_pow, mul_one, RespData.h]

/-- The form of `U_s` of §17.3: `U_s = 𝓛₀⁻¹ + c₀⁻¹(e^s − 1)Π₀`. -/
private theorem cleanForm_refU_form (L₀ : Matrix (Site l) (Site l) ℝ) (c₀ s : ℝ)
    (f : Site l → ℝ) :
    f ⬝ᵥ (refU L₀ c₀ s *ᵥ f) =
      f ⬝ᵥ (offConstInv L₀ *ᵥ f) + c₀⁻¹ * (Real.exp s - 1) * (f ⬝ᵥ (offConst *ᵥ f)) := by
  simp only [refU, add_mulVec, dotProduct_add, smul_mulVec, dotProduct_smul, smul_eq_mul]

/-- For `s ≥ 0` the reference `U_s` of §17.3 is symmetric, kills the constants, has `U_s + Π`
invertible and is `≽ (2c₀)⁻¹Π₀`. -/
private theorem cleanForm_refU {E u γ : ℝ} (hu : 0 < u) (hγ : 0 < γ) {m : ℂ}
    (hm : FreeRoot l E γ m) {s : ℝ} (hs : 0 ≤ s) :
    let d0 := clData (l := l) E u γ m.im (0, 0) (fun _ => m)
    let c₀ := d0.β / d0.m
    (refU d0.Lap c₀ s)ᵀ = refU d0.Lap c₀ s ∧ refU d0.Lap c₀ s * constProj = 0 ∧
      IsUnit (refU d0.Lap c₀ s + constProj).det ∧
      LoewnerLe ((2 * c₀)⁻¹ • offConst) (refU d0.Lap c₀ s) := by
  intro d0 c₀
  have hY := edgeDefs_root_im hγ hm
  obtain ⟨hce, hcpos, hmass⟩ := cleanForm_point (u := u) hu hγ hm
  have hc₀ : 0 < c₀ := lt_of_lt_of_eq hcpos hce.symm
  obtain ⟨hLT, hLP, hLdet, hL0, hLup⟩ := cleanForm_rootLap (u := u) hu hγ hY
    (p := ((0 : Site l → ℝ), (0 : ℝ))) (edgeDefs_root_zero hγ hm)
  have hle : LoewnerLe d0.Lap ((2 * c₀) • offConst) := hLup c₀ fun a => (hmass a).le
  have h2c : (2 * c₀) ≠ 0 := mul_ne_zero two_ne_zero hc₀.ne'
  have hB : ((2 * c₀) • (offConst : Matrix (Site l) (Site l) ℝ))ᵀ = (2 * c₀) • offConst := by
    rw [transpose_smul, stb_proj.2.2.2.2.2]
  have hBP : ((2 * c₀) • (offConst : Matrix (Site l) (Site l) ℝ)) * constProj = 0 := by
    rw [Matrix.smul_mul, stb_proj.2.2.1, smul_zero]
  have hanti := loewner_offConstInv_anti hLT hB hL0 hLP hBP hLdet hle
  rw [stb_offInv_off h2c] at hanti
  obtain ⟨hKP, -, -, hKT⟩ := stb_K hLT hLP hLdet
  have hUd : refU d0.Lap c₀ s =
      offConstInv d0.Lap + (c₀⁻¹ * (Real.exp s - 1)) • offConst := by
    rw [refU]
  have hUT : (refU d0.Lap c₀ s)ᵀ = refU d0.Lap c₀ s := by
    rw [hUd, transpose_add, hKT, transpose_smul, stb_proj.2.2.2.2.2]
  have hUP : refU d0.Lap c₀ s * constProj = 0 := by
    rw [hUd, Matrix.add_mul, hKP, Matrix.smul_mul, stb_proj.2.2.1, smul_zero, add_zero]
  have hUge : LoewnerLe ((2 * c₀)⁻¹ • offConst) (refU d0.Lap c₀ s) := fun f => by
    have h1 := hanti f
    have h2 : 0 ≤ c₀⁻¹ * (Real.exp s - 1) * (f ⬝ᵥ (offConst *ᵥ f)) :=
      mul_nonneg (mul_nonneg (inv_nonneg.2 hc₀.le) (by linarith [Real.one_le_exp hs]))
        (stb_off_form f).1
    rw [cleanForm_refU_form]
    exact h1.trans (le_add_of_nonneg_right h2)
  refine ⟨hUT, hUP, ?_, hUge⟩
  refine (be_gap_inv (V := max 1 (2 * c₀)) (le_max_left _ _) hUT fun f => ?_).1
  have h1 := hUge f
  rw [smul_mulVec, dotProduct_smul, smul_eq_mul] at h1
  exact le_trans (mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity) (le_max_right _ _))
    (stb_off_form f).1) h1

/-! ### The references and the passage to the forms -/

/-- The references of §17.3: `U_s𝓛̄_s = Π₀`, `U_s` increases in `s`, and `U_r ≼ 2e^{r−s}U_s` for
`s ≤ r`. -/
theorem edgeForm_ref {c C Ab B₀ u γ 𝔟 : ℝ} {L : ℕ} [NeZero L] {E : ℝ} {m : ℂ} (hc : 0 < c)
    (hu : 0 < u) (h : EdgeClean Ab B₀ c C u γ 𝔟 L E m) {s r : ℝ} (hs : 0 ≤ s) (hr : s ≤ r) :
    let d0 := clData (l := L) E u γ m.im (0, 0) (fun _ => m)
    let c₀ := d0.β / d0.m
    refU d0.Lap c₀ s * refL d0.Lap c₀ s = offConst ∧
      LoewnerLe (refU d0.Lap c₀ s) (refU d0.Lap c₀ r) ∧
      LoewnerLe (refU d0.Lap c₀ r) ((2 * Real.exp (r - s)) • refU d0.Lap c₀ s) := by
  intro d0 c₀
  have hγ : 0 < γ := h.base.1
  have hm : FreeRoot L E γ m := h.base.2.2.2.2.2.2.2.2
  obtain ⟨hce, hcpos, -⟩ := cleanForm_point (u := u) hu hγ hm
  have hc₀ : 0 < c₀ := lt_of_lt_of_eq hcpos hce.symm
  obtain ⟨hUT, hUP, hUdet, -⟩ := cleanForm_refU hu hγ hm hs
  refine ⟨?_, fun f => ?_, fun f => ?_⟩
  · rw [refL]
    exact (stb_K hUT hUP hUdet).2.1
  · rw [cleanForm_refU_form d0.Lap c₀ s f, cleanForm_refU_form d0.Lap c₀ r f]
    have h1 := Real.exp_le_exp.2 hr
    have h2 : c₀⁻¹ * (Real.exp s - 1) ≤ c₀⁻¹ * (Real.exp r - 1) :=
      mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.2 hc₀.le)
    have h3 := mul_le_mul_of_nonneg_right h2 (stb_off_form f).1
    linarith
  · have hlow := (cleanForm_refU hu hγ hm (s := 0) le_rfl).2.2.2 f
    rw [cleanForm_refU_form, Real.exp_zero, sub_self, mul_zero, zero_mul, add_zero, smul_mulVec,
      dotProduct_smul, smul_eq_mul] at hlow
    rw [smul_mulVec, dotProduct_smul, smul_eq_mul, cleanForm_refU_form, cleanForm_refU_form]
    change (2 * c₀)⁻¹ * _ ≤ _ at hlow
    set a := f ⬝ᵥ (offConstInv d0.Lap *ᵥ f)
    set b := f ⬝ᵥ (offConst *ᵥ f) with hb
    have hb0 : 0 ≤ b := (stb_off_form f).1
    have hx1 : 1 ≤ Real.exp (r - s) := Real.one_le_exp (by linarith)
    have hxr : Real.exp (r - s) ≤ Real.exp r := Real.exp_le_exp.2 (by linarith)
    have her : Real.exp r = Real.exp (r - s) * Real.exp s := by
      rw [← Real.exp_add, sub_add_cancel]
    have h1 : (2 * c₀)⁻¹ * b = c₀⁻¹ * b / 2 := by
      rw [mul_inv]
      ring
    rw [h1] at hlow
    have hcb : 0 ≤ c₀⁻¹ * b := mul_nonneg (inv_nonneg.2 hc₀.le) hb0
    have h2 := mul_le_mul_of_nonneg_left hlow (by linarith : (0 : ℝ) ≤ 2 * Real.exp (r - s) - 1)
    have h3 := mul_nonneg hcb (sub_nonneg.2 hxr)
    rw [her] at h3 ⊢
    nlinarith

/-! ### The Riemann sum of the drift -/

/-- `xe^s ≤ e^{s+x} − e^s`. -/
private theorem cleanForm_exp_step {x s : ℝ} :
    x * Real.exp s ≤ Real.exp (s + x) - Real.exp s := by
  have h := Real.add_one_le_exp x
  rw [Real.exp_add]
  nlinarith [Real.exp_pos s]

/-- `|e^{s+x} − e^s − xe^s| ≤ x²e^s` for `0 ≤ x ≤ 1`. -/
private theorem cleanForm_exp_step2 {x s : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    |Real.exp (s + x) - Real.exp s - x * Real.exp s| ≤ x ^ 2 * Real.exp s := by
  have h := Real.abs_exp_sub_one_sub_id_le (x := x) (by rw [abs_of_nonneg hx0]; exact hx1)
  have e : Real.exp (s + x) - Real.exp s - x * Real.exp s =
      Real.exp s * (Real.exp x - 1 - x) := by rw [Real.exp_add]; ring
  rw [e, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm (x ^ 2)]
  exact mul_le_mul_of_nonneg_left h (Real.exp_pos _).le

/-- The Riemann sum of the drift `c₀⁻¹e^s` of the inverse rule of §17.3 up to the relative errors
of the masses and of the drift. -/
private theorem cleanForm_riemann {s φ a : ℕ → ℝ} {c₀ F u δ μ e : ℝ} {k : ℕ} (hc₀ : 0 < c₀)
    (hF : 0 ≤ F) (hδ : 0 ≤ δ) (hs0 : s 0 = 0) (hΔ0 : ∀ j, 0 ≤ s (j + 1) - s j)
    (hΔ1 : ∀ j, s (j + 1) - s j ≤ μ) (hμ0 : 0 ≤ μ) (hμ : μ ≤ 1)
    (hu : c₀⁻¹ * (Real.exp (s k) - 1) * F ≤ u)
    (hφ : ∀ j < k, |φ j - a j| ≤ e * u)
    (ha : ∀ j < k, |a j - Real.exp (s j) / c₀ * F| ≤ 3 * δ * (Real.exp (s j) / c₀) * F) :
    |(∑ j ∈ Finset.range k, (s (j + 1) - s j) * φ j) - c₀⁻¹ * (Real.exp (s k) - 1) * F| ≤
      (3 * δ + μ + s k * e) * u := by
  have hci : 0 < c₀⁻¹ := inv_pos.2 hc₀
  have hstep : ∀ j < k, |(s (j + 1) - s j) * φ j -
      c₀⁻¹ * (Real.exp (s (j + 1)) - Real.exp (s j)) * F| ≤
      (3 * δ + μ) * (c₀⁻¹ * (Real.exp (s (j + 1)) - Real.exp (s j)) * F) +
        (s (j + 1) - s j) * (e * u) := by
    intro j hj
    have hexp1 := cleanForm_exp_step (x := s (j + 1) - s j) (s := s j)
    have hexp2 := cleanForm_exp_step2 (s := s j) (hΔ0 j) ((hΔ1 j).trans hμ)
    rw [add_sub_cancel] at hexp1 hexp2
    have h1 := hφ j hj
    have h2 := ha j hj
    have hΔ := hΔ0 j
    have hΔμ := hΔ1 j
    set Δ := s (j + 1) - s j
    set Ej := Real.exp (s j) with hEj
    set Ej1 := Real.exp (s (j + 1))
    have hEj0 : 0 < Ej := Real.exp_pos _
    have hcF : 0 ≤ c₀⁻¹ * F := mul_nonneg hci.le hF
    have hA : |Δ * φ j - Δ * (Ej / c₀ * F)| ≤ Δ * (3 * δ * (Ej / c₀) * F + e * u) := by
      rw [← mul_sub, abs_mul, abs_of_nonneg hΔ]
      refine mul_le_mul_of_nonneg_left ?_ hΔ
      have := abs_sub_le (φ j) (a j) (Ej / c₀ * F)
      linarith
    have hB : |Δ * (Ej / c₀ * F) - c₀⁻¹ * (Ej1 - Ej) * F| ≤ μ * (c₀⁻¹ * (Ej1 - Ej) * F) := by
      have e1 : Δ * (Ej / c₀ * F) - c₀⁻¹ * (Ej1 - Ej) * F =
          -(c₀⁻¹ * F) * (Ej1 - Ej - Δ * Ej) := by rw [div_eq_mul_inv]; ring
      rw [e1, abs_mul, abs_neg, abs_of_nonneg hcF]
      have h3 : Δ ^ 2 * Ej ≤ μ * (Ej1 - Ej) := by
        calc Δ ^ 2 * Ej = Δ * (Δ * Ej) := by ring
          _ ≤ μ * (Δ * Ej) := mul_le_mul_of_nonneg_right hΔμ (mul_nonneg hΔ hEj0.le)
          _ ≤ μ * (Ej1 - Ej) := mul_le_mul_of_nonneg_left hexp1 hμ0
      calc c₀⁻¹ * F * |Ej1 - Ej - Δ * Ej| ≤ c₀⁻¹ * F * (μ * (Ej1 - Ej)) :=
            mul_le_mul_of_nonneg_left (hexp2.trans h3) hcF
        _ = _ := by ring
    have hC : Δ * (3 * δ * (Ej / c₀) * F) ≤ 3 * δ * (c₀⁻¹ * (Ej1 - Ej) * F) := by
      have := mul_le_mul_of_nonneg_left hexp1 (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3)
        hδ) hcF)
      calc Δ * (3 * δ * (Ej / c₀) * F) = 3 * δ * (c₀⁻¹ * F) * (Δ * Ej) := by
            rw [div_eq_mul_inv]; ring
        _ ≤ 3 * δ * (c₀⁻¹ * F) * (Ej1 - Ej) := this
        _ = _ := by ring
    have := abs_sub_le (Δ * φ j) (Δ * (Ej / c₀ * F)) (c₀⁻¹ * (Ej1 - Ej) * F)
    linarith
  have htel : c₀⁻¹ * (Real.exp (s k) - 1) * F =
      ∑ j ∈ Finset.range k, c₀⁻¹ * (Real.exp (s (j + 1)) - Real.exp (s j)) * F := by
    rw [← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_range_sub (fun j => Real.exp (s j)), hs0,
      Real.exp_zero]
  rw [htel, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum fun j hj => hstep j (Finset.mem_range.1 hj)).trans ?_)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← htel, ← Finset.sum_mul, Finset.sum_range_sub, hs0,
    sub_zero]
  have := mul_le_mul_of_nonneg_left hu (by linarith : 0 ≤ 3 * δ + μ)
  linarith

/-! ### Forms of complex matrices -/

/-- A complex operator bound at a real vector, in the real part of the form. -/
private theorem cleanForm_re_form {M : Matrix (Site l) (Site l) ℂ} {t : ℝ} (ht : 0 ≤ t)
    (h : OpNormLe M t) (f : Site l → ℝ) :
    |f ⬝ᵥ (M.map Complex.re *ᵥ f)| ≤ t * (f ⬝ᵥ f) :=
  (stb_re_form M f).trans (mul_le_mul_of_nonneg_right ((tsEvent_opNorm_le_iff M ht).2 h)
    (Finset.sum_nonneg fun _ _ => mul_self_nonneg _))

/-- The real-part form `f·(Re M)f` is subtractive. -/
private theorem cleanForm_re_sub (A B : Matrix (Site l) (Site l) ℂ) (f : Site l → ℝ) :
    f ⬝ᵥ ((A - B).map Complex.re *ᵥ f) =
      f ⬝ᵥ (A.map Complex.re *ᵥ f) - f ⬝ᵥ (B.map Complex.re *ᵥ f) := by
  rw [show (A - B).map Complex.re = A.map Complex.re - B.map Complex.re by ext; simp,
    sub_mulVec, dotProduct_sub]

/-- The real-part form `f·(Re M)f` is real-homogeneous. -/
private theorem cleanForm_re_smul (r : ℝ) (A : Matrix (Site l) (Site l) ℂ) (f : Site l → ℝ) :
    f ⬝ᵥ (((r : ℂ) • A).map Complex.re *ᵥ f) = r * f ⬝ᵥ (A.map Complex.re *ᵥ f) := by
  rw [show ((r : ℂ) • A).map Complex.re = r • A.map Complex.re by ext; simp, smul_mulVec,
    dotProduct_smul, smul_eq_mul]

/-- The real-part form `f·(Re M)f` commutes with finite sums. -/
private theorem cleanForm_re_sum (k : ℕ) (A : ℕ → Matrix (Site l) (Site l) ℂ) (f : Site l → ℝ) :
    f ⬝ᵥ ((∑ i ∈ Finset.range k, A i).map Complex.re *ᵥ f) =
      ∑ i ∈ Finset.range k, f ⬝ᵥ ((A i).map Complex.re *ᵥ f) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ← ih,
      show ((∑ i ∈ Finset.range k, A i) + A k).map Complex.re =
        (∑ i ∈ Finset.range k, A i).map Complex.re + (A k).map Complex.re by ext; simp,
      add_mulVec, dotProduct_add]

/-- The `𝒦` part of the comparison of §17.3 at one node by the inverse rule: from the normalized
expansion at a reference time `r`, the drift bounds and the masses at the earlier nodes, on the
range of `Π₀` the form of `Re 𝒦_k` is that of `U_{s_k}` up to a relative error. -/
private theorem cleanForm_Kcmp {k : ℕ} {s : ℕ → ℝ} {L₀ S W : Matrix (Site l) (Site l) ℝ}
    {c₀ δ μ e τ r : ℝ} (hc₀ : 0 < c₀) (hs0 : s 0 = 0) (hΔ0 : ∀ j, 0 ≤ s (j + 1) - s j)
    (hΔ1 : ∀ j, s (j + 1) - s j ≤ μ) (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) (hsmono : Monotone s)
    (hsnn : ∀ j, 0 ≤ s j) (hδ0 : 0 ≤ δ) (he : 0 ≤ e) (hτ : 0 ≤ τ)
    (hU0 : LoewnerLe 0 (offConstInv L₀)) (K G : ℕ → Matrix (Site l) (Site l) ℂ)
    (Γ : ℕ → Matrix (Site l) (Site l) ℝ) (hK0 : K 0 = (offConstInv L₀).map Complex.ofReal)
    (hdr : ∀ j < k, LoewnerLe (Γ j - e • refU L₀ c₀ (s j)) ((G j).map Complex.re) ∧
      LoewnerLe ((G j).map Complex.re) (Γ j + e • refU L₀ c₀ (s j)))
    (f : Site l → ℝ) (hf : offConst *ᵥ f = f)
    (hΓ : ∀ j < k, |f ⬝ᵥ (Γ j *ᵥ f) - Real.exp (s j) / c₀ * (f ⬝ᵥ f)| ≤
      3 * δ * (Real.exp (s j) / c₀) * (f ⬝ᵥ f))
    (hST : Sᵀ = S) (hWT : Wᵀ = W) (hSS : S * S = refU L₀ c₀ r) (hSW : S * W = offConst)
    (hUr : LoewnerLe (refU L₀ c₀ r) ((6 : ℝ) • refU L₀ c₀ (s k)))
    (hop : OpNormLe (W.map Complex.ofReal * (K k - K 0 -
      ∑ j ∈ Finset.range k, ((s (j + 1) - s j : ℝ) : ℂ) • G j) * W.map Complex.ofReal) τ) :
    |f ⬝ᵥ ((K k).map Complex.re *ᵥ f) - f ⬝ᵥ (refU L₀ c₀ (s k) *ᵥ f)| ≤
      (3 * δ + μ + s k * e + 6 * τ) * (f ⬝ᵥ (refU L₀ c₀ (s k) *ᵥ f)) := by
  have hff : 0 ≤ f ⬝ᵥ f := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have hUform : ∀ t, f ⬝ᵥ (refU L₀ c₀ t *ᵥ f) =
      f ⬝ᵥ (offConstInv L₀ *ᵥ f) + c₀⁻¹ * (Real.exp t - 1) * (f ⬝ᵥ f) := fun t => by
    have := cleanForm_refU_form L₀ c₀ t f
    rwa [hf] at this
  have hK00 : 0 ≤ f ⬝ᵥ (offConstInv L₀ *ᵥ f) := by
    have h := hU0 f
    rwa [zero_mulVec, dotProduct_zero] at h
  have hci : 0 < c₀⁻¹ := inv_pos.2 hc₀
  have hUnn : ∀ j, 0 ≤ f ⬝ᵥ (refU L₀ c₀ (s j) *ᵥ f) := fun j => by
    rw [hUform]
    have := Real.one_le_exp (hsnn j)
    have : 0 ≤ c₀⁻¹ * (Real.exp (s j) - 1) * (f ⬝ᵥ f) :=
      mul_nonneg (mul_nonneg hci.le (by linarith)) hff
    linarith
  set uk := f ⬝ᵥ (refU L₀ c₀ (s k) *ᵥ f) with huk
  have hUle : ∀ j < k, f ⬝ᵥ (refU L₀ c₀ (s j) *ᵥ f) ≤ uk := fun j hj => by
    rw [huk, hUform, hUform (s k)]
    have := Real.exp_le_exp.2 (hsmono hj.le)
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith :
      Real.exp (s j) - 1 ≤ Real.exp (s k) - 1) hci.le) hff
    linarith
  have hWS : W * S = offConst := by
    have := congrArg Matrix.transpose hSW
    rwa [transpose_mul, hST, hWT, stb_proj.2.2.2.2.2] at this
  have hWSf : W *ᵥ (S *ᵥ f) = f := by rw [mulVec_mulVec, hWS, hf]
  have hprim : ∀ M : Matrix (Site l) (Site l) ℂ,
      OpNormLe (W.map Complex.ofReal * M * W.map Complex.ofReal) τ →
      |f ⬝ᵥ (M.map Complex.re *ᵥ f)| ≤ 6 * τ * uk := fun M hM => by
    have h1 := cleanForm_re_form hτ hM (S *ᵥ f)
    rw [(stb_re_mul W _).1, (stb_re_mul W M).2] at h1
    have h2 := stb_dot_conj W (M.map Complex.re) (S *ᵥ f)
    rw [hWT, hWSf] at h2
    have h3 := stb_dot_conj S 1 f
    rw [hST, Matrix.mul_one, one_mulVec, hSS] at h3
    rw [h2, ← h3] at h1
    have h4 := hUr f
    rw [smul_mulVec, dotProduct_smul, smul_eq_mul] at h4
    calc _ ≤ τ * _ := h1
      _ ≤ τ * (6 * uk) := mul_le_mul_of_nonneg_left h4 hτ
      _ = 6 * τ * uk := by ring
  have hP := hprim _ hop
  rw [cleanForm_re_sub, cleanForm_re_sub, cleanForm_re_sum] at hP
  simp only [cleanForm_re_smul] at hP
  have hK0f : f ⬝ᵥ ((K 0).map Complex.re *ᵥ f) = f ⬝ᵥ (offConstInv L₀ *ᵥ f) := by
    have e : ((offConstInv L₀).map Complex.ofReal).map Complex.re = offConstInv L₀ := by
      ext a b
      simp
    rw [hK0, e]
  rw [hK0f] at hP
  have hR := cleanForm_riemann (s := s) (φ := fun j => f ⬝ᵥ ((G j).map Complex.re *ᵥ f))
    (a := fun j => f ⬝ᵥ (Γ j *ᵥ f)) (k := k) (u := uk) (e := e) hc₀ hff hδ0 hs0 hΔ0 hΔ1 hμ0 hμ1
    (by rw [huk, hUform]; linarith)
    (fun j hj => by
      obtain ⟨h1, h2⟩ := hdr j hj
      have h1 := h1 f
      have h2 := h2 f
      rw [sub_mulVec, dotProduct_sub, smul_mulVec, dotProduct_smul, smul_eq_mul] at h1
      rw [add_mulVec, dotProduct_add, smul_mulVec, dotProduct_smul, smul_eq_mul] at h2
      have h3 : e * (f ⬝ᵥ (refU L₀ c₀ (s j) *ᵥ f)) ≤ e * uk :=
        mul_le_mul_of_nonneg_left (hUle j hj) he
      exact abs_le.2 ⟨by linarith, by linarith⟩)
    hΓ
  rw [show f ⬝ᵥ ((K k).map Complex.re *ᵥ f) - uk =
    (f ⬝ᵥ ((K k).map Complex.re *ᵥ f) - f ⬝ᵥ (offConstInv L₀ *ᵥ f) -
      ∑ j ∈ Finset.range k, (s (j + 1) - s j) * f ⬝ᵥ ((G j).map Complex.re *ᵥ f)) +
    ((∑ j ∈ Finset.range k, (s (j + 1) - s j) * f ⬝ᵥ ((G j).map Complex.re *ᵥ f)) -
      c₀⁻¹ * (Real.exp (s k) - 1) * (f ⬝ᵥ f)) by rw [huk, hUform (s k)]; ring]
  refine (abs_add_le _ _).trans ((add_le_add hP hR).trans (le_of_eq (by ring)))

/-! ### Conjugation of an observable by a fixed real matrix -/

/-- The entries of `WMW`. -/
private theorem cleanForm_sand_apply (W : Matrix (Site l) (Site l) ℝ)
    (M : Matrix (Site l) (Site l) ℂ) (a b : Site l) :
    (W.map Complex.ofReal * M * W.map Complex.ofReal) a b =
      ∑ d, ((W d b : ℝ) : ℂ) * ∑ c, ((W a c : ℝ) : ℂ) * M c d := by
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Matrix.mul_apply, mul_comm]
  simp only [Matrix.map_apply]

/-- Regularity and derivative caps of `WFW` for a real matrix `W` with entries at most `1`. -/
private theorem cleanForm_sand_caps {S : Set ((Site l → ℝ) × ℝ)} (hS : IsOpen S)
    {W : Matrix (Site l) (Site l) ℝ} (hW : ∀ a b, |W a b| ≤ 1)
    {F : (Site l → ℝ) × ℝ → Matrix (Site l) (Site l) ℂ} {K : ℝ}
    (hF : ∀ a b, ContDiffOn ℝ 3 (fun q => F q a b) S ∧
      ∀ q ∈ S, ∀ i ∈ Finset.Icc 1 3, ‖iteratedFDeriv ℝ i (fun q' => F q' a b) q‖ ≤ K)
    (a b : Site l) :
    ContDiffOn ℝ 3 (fun q => (W.map Complex.ofReal * F q * W.map Complex.ofReal) a b) S ∧
      ∀ q ∈ S, ∀ i ∈ Finset.Icc 1 3, ‖iteratedFDeriv ℝ i
        (fun q' => (W.map Complex.ofReal * F q' * W.map Complex.ofReal) a b) q‖ ≤
          (l : ℝ) ^ 2 * ((l : ℝ) ^ 2 * K) := by
  have hn : ∀ a b, ‖((W a b : ℝ) : ℂ)‖ ≤ 1 := fun a b => by
    rw [Complex.norm_real, Real.norm_eq_abs]; exact hW a b
  have h1 := fun d => typicalImproveSteps_sumCaps hS (fun c => ((W a c : ℝ) : ℂ))
    (fun c q => F q c d) (fun c => (hF c d).1) (fun c => hn a c) (fun c => (hF c d).2)
  have h2 := typicalImproveSteps_sumCaps hS (fun d => ((W d b : ℝ) : ℂ))
    (fun d q => ∑ c, ((W a c : ℝ) : ℂ) * F q c d) (fun d => (h1 d).1) (fun d => hn d b)
    (fun d => (h1 d).2)
  simp only [cleanForm_sand_apply]
  exact h2

/-- The first-order coefficient of `WFW` at a point of differentiability of `F`. -/
private theorem cleanForm_sand_lin (W : Matrix (Site l) (Site l) ℝ)
    {F : (Site l → ℝ) × ℝ → Matrix (Site l) (Site l) ℂ} {p : (Site l → ℝ) × ℝ}
    (hF : ∀ a b, DifferentiableAt ℝ (fun Z => F (Z, p.2) a b) p.1) (y : Site l) :
    comparisonStep_lin (fun q => W.map Complex.ofReal * F q * W.map Complex.ofReal) p y =
      W.map Complex.ofReal * comparisonStep_lin F p y * W.map Complex.ofReal := by
  ext a b
  rw [cleanForm_sand_apply]
  simp only [comparisonStep_lin, of_apply, cleanForm_sand_apply]
  have h1 : ∀ d, HasFDerivAt (fun Z => ∑ c, ((W a c : ℝ) : ℂ) * F (Z, p.2) c d)
      (∑ c, ((W a c : ℝ) : ℂ) • fderiv ℝ (fun Z => F (Z, p.2) c d) p.1) p.1 := fun d =>
    HasFDerivAt.fun_sum fun c _ => (hF c d).hasFDerivAt.const_mul _
  have h2 : HasFDerivAt (fun Z => ∑ d, ((W d b : ℝ) : ℂ) * ∑ c, ((W a c : ℝ) : ℂ) * F (Z, p.2) c d)
      (∑ d, ((W d b : ℝ) : ℂ) • ∑ c, ((W a c : ℝ) : ℂ) • fderiv ℝ (fun Z => F (Z, p.2) c d) p.1)
      p.1 := HasFDerivAt.fun_sum fun d _ => (h1 d).const_mul _
  rw [h2.fderiv]
  simp

/-- The generator of a finite linear combination. -/
private theorem cleanForm_gen_sum (γ : ℝ) (k : Site l → ℂ)
    {f : Site l → (Site l → ℝ) × ℝ → ℂ} {p : (Site l → ℝ) × ℝ}
    (hf : ∀ c, ContDiffAt ℝ 2 (f c) p) :
    ContDiffAt ℝ 2 (fun q => ∑ c, k c * f c q) p ∧
      gen γ (fun q => ∑ c, k c * f c q) p = ∑ c, k c * gen γ (f c) p := by
  have hs : ∀ c, HasDerivAt (fun s => f c (p.1, s)) (deriv (fun s => f c (p.1, s)) p.2) p.2 :=
    fun c => (((hf c).comp p.2 (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt
      (by norm_num)).hasDerivAt
  have hZ : ∀ c, ContDiffAt ℝ 2 (fun Z => f c (Z, p.2)) p.1 := fun c =>
    (hf c).comp p.1 (contDiffAt_id.prodMk contDiffAt_const)
  refine ⟨ContDiffAt.sum fun c _ => contDiffAt_const.mul (hf c), ?_⟩
  have e1 : deriv (fun s => ∑ c, k c * f c (p.1, s)) p.2 =
      ∑ c, k c * deriv (fun s => f c (p.1, s)) p.2 :=
    (HasDerivAt.fun_sum fun c _ => (hs c).const_mul (k c)).deriv
  have e2 : ∀ v : Fin 2 → Site l → ℝ, iteratedFDeriv ℝ 2 (fun Z => ∑ c, k c * f c (Z, p.2)) p.1 v =
      ∑ c, k c * iteratedFDeriv ℝ 2 (fun Z => f c (Z, p.2)) p.1 v := fun v => by
    have h := iteratedFDeriv_fun_sum_apply (𝕜 := ℝ) (f := fun c Z => k c • f c (Z, p.2))
      (u := Finset.univ) (n := 2) (x := p.1) fun c _ => by exact_mod_cast (hZ c).const_smul (k c)
    simp only [smul_eq_mul] at h
    rw [h, sum_apply]
    refine Finset.sum_congr rfl fun c _ => ?_
    have h' := iteratedFDeriv_const_smul_apply' (𝕜 := ℝ) (a := k c) (i := 2)
      (f := fun Z => f c (Z, p.2)) (x := p.1) (by exact_mod_cast hZ c)
    simp only [smul_eq_mul] at h'
    rw [h', smul_apply, smul_eq_mul]
  simp only [gen, e1, e2]
  rw [Finset.sum_comm, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← Finset.mul_sum]
  ring

/-- The generator of `WFW`. -/
private theorem cleanForm_sand_gen (W : Matrix (Site l) (Site l) ℝ) (γ : ℝ)
    {F : (Site l → ℝ) × ℝ → Matrix (Site l) (Site l) ℂ} {p : (Site l → ℝ) × ℝ}
    (hF : ∀ a b, ContDiffAt ℝ 2 (fun q => F q a b) p) :
    genM γ (fun q => W.map Complex.ofReal * F q * W.map Complex.ofReal) p =
      W.map Complex.ofReal * genM γ F p * W.map Complex.ofReal := by
  ext a b
  rw [cleanForm_sand_apply]
  simp only [genM, of_apply, cleanForm_sand_apply]
  have h1 := fun d => cleanForm_gen_sum γ (fun c => ((W a c : ℝ) : ℂ)) fun c => hF c d
  rw [(cleanForm_gen_sum γ (fun d => ((W d b : ℝ) : ℂ)) fun d => (h1 d).1).2]
  exact Finset.sum_congr rfl fun d _ => by rw [(h1 d).2]

/-- For `U ≽ Π₀` on the range of `Π₀` and `W² = U⁻¹` there, `W` symmetric, the entries of `W` are
at most `1`. -/
private theorem cleanForm_W_entry {U W : Matrix (Site l) (Site l) ℝ}
    (hUT : Uᵀ = U) (hUP : U * constProj = 0) (hle : LoewnerLe offConst U) (hWT : Wᵀ = W)
    (hWW : W * W = offConstInv U) (a b : Site l) : |W a b| ≤ 1 := by
  obtain ⟨-, -, hOP, -, -, hOT⟩ := stb_proj (l := l)
  have hoff : offConstInv (offConst : Matrix (Site l) (Site l) ℝ) = offConst := by
    have := stb_offInv_off (l := l) one_ne_zero
    simpa using this
  have hod : IsUnit ((offConst : Matrix (Site l) (Site l) ℝ) + constProj).det := by
    rw [offConst, sub_add_cancel, det_one]
    exact isUnit_one
  have h0 : LoewnerLe 0 (offConst : Matrix (Site l) (Site l) ℝ) := fun f => by
    rw [zero_mulVec, dotProduct_zero]
    exact (stb_off_form f).1
  have h1 := loewner_offConstInv_anti hOT hUT h0 hOP hUP hod hle (Pi.single b 1)
  rw [hoff, ← hWW] at h1
  have h2 := h1.trans (stb_off_form (Pi.single b (1 : ℝ))).2
  have h3 := stb_dot_conj W 1 (Pi.single b 1)
  rw [hWT, Matrix.mul_one, one_mulVec] at h3
  rw [h3] at h2
  have e1 : (Pi.single b (1 : ℝ) : Site l → ℝ) ⬝ᵥ Pi.single b 1 = 1 := by simp
  have e2 : (W *ᵥ (Pi.single b (1 : ℝ) : Site l → ℝ)) a = W a b := by simp [mulVec_single]
  rw [e1] at h2
  have h4 := Finset.single_le_sum (f := fun i => (W *ᵥ (Pi.single b 1 : Site l → ℝ)) i *
    (W *ᵥ (Pi.single b 1 : Site l → ℝ)) i) (fun i _ => mul_self_nonneg _) (Finset.mem_univ a)
  simp only [e2] at h4
  have h5 : W a b * W a b ≤ 1 := h4.trans h2
  rw [abs_le_one_iff_mul_self_le_one]
  exact h5

/-! ### The normalized bracket as an operator bound -/

/-- A real form bound `0 ≼ M ≼ tΠ₀` with `MΠ = 0` is a complex operator bound. -/
private theorem cleanForm_op_of_form {M : Matrix (Site l) (Site l) ℝ} (hMT : Mᵀ = M)
    (hM0 : LoewnerLe 0 M) (hMP : M * constProj = 0) {t : ℝ} (ht : 0 ≤ t)
    (h : LoewnerLe M (t • offConst)) : OpNormLe (M.map Complex.ofReal) t := by
  obtain ⟨-, -, hOP, -, hOO, hOT⟩ := stb_proj (l := l)
  have hoff : offConstInv (offConst : Matrix (Site l) (Site l) ℝ) = offConst := by
    have := stb_offInv_off (l := l) one_ne_zero
    simpa using this
  have hod : IsUnit ((offConst : Matrix (Site l) (Site l) ℝ) + constProj).det := by
    rw [offConst, sub_add_cancel, det_one]
    exact isUnit_one
  have hs := loewner_sandwich ht hMT hOT hM0 hMP hOP hod h
  have hMO : M * offConst = M := by rw [offConst, Matrix.mul_sub, Matrix.mul_one, hMP, sub_zero]
  rw [hoff, hMO] at hs
  have hr : ∀ f : Site l → ℝ, (M *ᵥ f) ⬝ᵥ (M *ᵥ f) ≤ t ^ 2 * (f ⬝ᵥ f) := fun f => by
    have h1 := hs f
    have h2 := h f
    have h3 := stb_dot_conj M 1 f
    rw [hMT, Matrix.mul_one, one_mulVec] at h3
    rw [h3, smul_mulVec, dotProduct_smul, smul_eq_mul] at h1
    rw [smul_mulVec, dotProduct_smul, smul_eq_mul] at h2
    have h4 := mul_le_mul_of_nonneg_left h2 ht
    have h5 := mul_le_mul_of_nonneg_left (stb_off_form f).2 (sq_nonneg t)
    calc _ ≤ _ := h1
      _ ≤ _ := h4
      _ = t ^ 2 * (f ⬝ᵥ (offConst *ᵥ f)) := by ring
      _ ≤ _ := h5
  intro w
  set a : Site l → ℝ := fun q => (w q).re with ha
  set b : Site l → ℝ := fun q => (w q).im with hb
  have e1 : ∑ p, ‖((M.map Complex.ofReal) *ᵥ w) p‖ ^ 2 =
      (M *ᵥ a) ⬝ᵥ (M *ᵥ a) + (M *ᵥ b) ⬝ᵥ (M *ᵥ b) := by
    simp only [dotProduct, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    have hre : (((M.map Complex.ofReal) *ᵥ w) p).re = (M *ᵥ a) p := by
      simp [ha, mulVec, dotProduct, Complex.re_sum]
    have him : (((M.map Complex.ofReal) *ᵥ w) p).im = (M *ᵥ b) p := by
      simp [hb, mulVec, dotProduct, Complex.im_sum]
    rw [Complex.sq_norm, Complex.normSq_apply, hre, him]
  have e2 : ∑ p, ‖w p‖ ^ 2 = a ⬝ᵥ a + b ⬝ᵥ b := by
    simp only [dotProduct, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p _ => by rw [Complex.sq_norm, Complex.normSq_apply]
  rw [e1, e2, mul_add]
  exact add_le_add (hr a) (hr b)

/-- The two brackets of real symmetric coefficients that kill the constants, from the form bound. -/
private theorem cleanForm_brackets {ι : Type*} [Fintype ι] {B : ι → Matrix (Site l) (Site l) ℝ}
    (hB : ∀ y, (B y)ᵀ = B y) (hBP : ∀ y, B y * constProj = 0) {v t : ℝ} (hv : 0 ≤ v)
    (ht : 0 ≤ t) (h : LoewnerLe (v • ∑ y, B y * B y) (t • offConst)) :
    OpNormLe ((v : ℂ) • ∑ y, ((B y).map Complex.ofReal)ᴴ * (B y).map Complex.ofReal) t ∧
      OpNormLe ((v : ℂ) • ∑ y, (B y).map Complex.ofReal * ((B y).map Complex.ofReal)ᴴ) t := by
  have e : (v • ∑ y, B y * B y).map Complex.ofReal =
      (v : ℂ) • ∑ y, (B y).map Complex.ofReal * (B y).map Complex.ofReal := by
    ext a b
    simp [Matrix.sum_apply, Matrix.mul_apply]
  have h1 : OpNormLe ((v • ∑ y, B y * B y).map Complex.ofReal) t := by
    refine cleanForm_op_of_form ?_ (fun f => ?_) ?_ ht h
    · rw [transpose_smul, transpose_sum]
      simp only [transpose_mul, hB]
    · rw [zero_mulVec, dotProduct_zero, smul_mulVec, dotProduct_smul, smul_eq_mul, sum_mulVec,
        dotProduct_sum]
      refine mul_nonneg hv (Finset.sum_nonneg fun y _ => ?_)
      have h3 := stb_dot_conj (B y) 1 f
      rw [hB, Matrix.mul_one, one_mulVec] at h3
      rw [h3]
      exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    · rw [Matrix.smul_mul, Matrix.sum_mul]
      simp only [Matrix.mul_assoc, hBP, Matrix.mul_zero, Finset.sum_const_zero, smul_zero]
  rw [e] at h1
  simp only [stb_ofReal_conjT, hB]
  exact ⟨h1, h1⟩

/-- A diagonal matrix with entries at most `t` has operator norm at most `t`. -/
private theorem cleanForm_diag_le {w : Site l → ℂ} {t : ℝ} (h : ∀ a, ‖w a‖ ≤ t) :
    OpNormLe (diagonal w) t := fun x => by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [mulVec_diagonal, norm_mul, mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (h a) 2) (sq_nonneg _)

/-- The two brackets of diagonal coefficients, from the bound of each diagonal entry. -/
private theorem cleanForm_diag_bracket (M : Site l → Matrix (Site l) (Site l) ℂ)
    (hM : ∀ y a b, a ≠ b → M y a b = 0) {v t : ℝ} (hv : 0 ≤ v)
    (h : ∀ a, v * ∑ y, ‖M y a a‖ ^ 2 ≤ t) :
    OpNormLe ((v : ℂ) • ∑ y, (M y)ᴴ * M y) t ∧ OpNormLe ((v : ℂ) • ∑ y, M y * (M y)ᴴ) t := by
  have key : ∀ d : Site l → ℂ,
      (diagonal d)ᴴ * diagonal d = diagonal (fun a => ((‖d a‖ ^ 2 : ℝ) : ℂ)) ∧
        diagonal d * (diagonal d)ᴴ = diagonal (fun a => ((‖d a‖ ^ 2 : ℝ) : ℂ)) := by
    intro d
    rw [diagonal_conjTranspose, diagonal_mul_diagonal, diagonal_mul_diagonal]
    refine ⟨?_, ?_⟩ <;> congr 1 <;> funext a <;>
      simp [Complex.conj_mul', Complex.mul_conj']
  have e : ∀ y, (M y)ᴴ * M y = diagonal (fun a => ((‖M y a a‖ ^ 2 : ℝ) : ℂ)) ∧
      M y * (M y)ᴴ = diagonal (fun a => ((‖M y a a‖ ^ 2 : ℝ) : ℂ)) := by
    intro y
    have hd : M y = diagonal (fun a => M y a a) := by
      ext a b
      by_cases hab : a = b
      · subst hab
        rw [diagonal_apply_eq]
      · rw [diagonal_apply_ne _ hab, hM y a b hab]
    have := key (fun a => M y a a)
    rwa [← hd] at this
  have e1 : (v : ℂ) • ∑ y, diagonal (fun a => ((‖M y a a‖ ^ 2 : ℝ) : ℂ)) =
      diagonal (fun a => ((v * ∑ y, ‖M y a a‖ ^ 2 : ℝ) : ℂ)) := by
    ext a b
    by_cases hab : a = b
    · subst hab
      simp [Matrix.sum_apply, Finset.mul_sum]
    · simp [Matrix.sum_apply, diagonal_apply_ne _ hab]
  rw [Finset.sum_congr rfl fun y _ => (e y).1, Finset.sum_congr rfl fun y _ => (e y).2, e1]
  have h2 : OpNormLe (diagonal fun a => ((v * ∑ y, ‖M y a a‖ ^ 2 : ℝ) : ℂ)) t :=
    cleanForm_diag_le fun a => by
      rw [Complex.norm_real, Real.norm_of_nonneg
        (mul_nonneg hv (Finset.sum_nonneg fun _ _ => sq_nonneg _))]
      exact h a
  exact ⟨h2, h2⟩

/-- A diagonal entry is at most the operator norm. -/
private theorem cleanForm_entry_le {M : Matrix (Site l) (Site l) ℂ} {t : ℝ} (ht : 0 ≤ t)
    (h : OpNormLe M t) (a : Site l) : ‖M a a‖ ≤ t := by
  have h1 := h (Pi.single a 1)
  have e1 : ∀ b, (M *ᵥ Pi.single a 1) b = M b a := fun b => by simp [mulVec_single]
  have e2 : ∑ b, ‖(Pi.single a 1 : Site l → ℂ) b‖ ^ 2 = 1 := by
    rw [Finset.sum_eq_single a]
    · simp
    · intro b _ hb
      simp [hb]
    · simp
  simp only [e1] at h1
  rw [e2, mul_one] at h1
  have h2 := (Finset.single_le_sum (f := fun b => ‖M b a‖ ^ 2) (fun b _ => sq_nonneg _)
    (Finset.mem_univ a)).trans h1
  exact (sq_le_sq₀ (norm_nonneg _) ht).1 h2

/-! ### The data of §17.2 along the run -/

/-- `G` of the data of §17.2 is symmetric at every state. -/
private theorem cleanForm_G_symm (E u γ Y : ℝ) (q : (Site l → ℝ) × ℝ) (ν : Site l → ℂ)
    (a b : Site l) : (clData E u γ Y q ν).G b a = (clData E u γ Y q ν).G a b := by
  simp only [clData, Matrix.smul_apply]
  congr 1
  by_cases h : IsUnit (fieldPencil (respHam q.1) E (remVar γ q.2) ν).det
  · exact root_resolvent_symm (gen_herm q.1) (gen_real q.1) h a b
  · simp [Matrix.nonsing_inv_apply_not_isUnit _ h]

/-- `𝓛` of the data of §17.2 is symmetric at every state. -/
private theorem cleanForm_lapT (E u γ Y : ℝ) (q : (Site l → ℝ) × ℝ) (ν : Site l → ℂ) :
    (clData E u γ Y q ν).Lapᵀ = (clData E u γ Y q ν).Lap := by
  have hC : ∀ a b, (clData E u γ Y q ν).C b a = (clData E u γ Y q ν).C a b := fun a b => by
    simp only [RespData.C, of_apply, cleanForm_G_symm E u γ Y q ν a b]
    ring
  rw [RespData.Lap, transpose_sub, diagonal_transpose]
  congr 1
  ext a b
  simp only [transpose_apply, of_apply, RespData.T0, hC]

/-- The first-order coefficients of `𝒦 = 𝓛⁻¹` along the continuation step are real and
symmetric. -/
private theorem cleanForm_K_lin (E u γ Y ρ : ℝ) (ν₀ : Site l → ℂ) (p : (Site l → ℝ) × ℝ)
    (y : Site l) :
    let M := comparisonStep_lin (comparisonNode_fn E u γ Y ρ
      (fun d => (offConstInv d.Lap).map fun r => (r : ℂ)) ν₀) p y
    (M.map Complex.re).map Complex.ofReal = M ∧ (M.map Complex.re)ᵀ = M.map Complex.re := by
  intro M
  set K : (Site l → ℝ) × ℝ → Matrix (Site l) (Site l) ℝ := fun q =>
    offConstInv (clData E u γ Y q ((contStep E γ ρ q ν₀).getD 0)).Lap with hK
  have hKT : ∀ q a b, K q b a = K q a b := fun q a b => by
    have h : (K q)ᵀ = K q := by
      simp only [hK, offConstInv]
      rw [transpose_sub, transpose_nonsing_inv, transpose_add, cleanForm_lapT, stb_proj.2.1]
    exact congrFun (congrFun h a) b
  have hM : ∀ a b, M a b = ((fderiv ℝ (fun Z => K (Z, p.2) a b) p.1 (Pi.single y 1) : ℝ) : ℂ) :=
    fun a b => stb_fderiv_ofReal (fun Z => K (Z, p.2) a b) p.1 (Pi.single y 1)
  refine ⟨?_, ?_⟩
  · ext a b
    simp only [Matrix.map_apply, hM, Complex.ofReal_re]
  · ext a b
    simp only [Matrix.map_apply, transpose_apply, hM, Complex.ofReal_re]
    rw [show (fun Z => K (Z, p.2) b a) = fun Z => K (Z, p.2) a b from funext fun Z => hKT _ a b]

/-- The first-order coefficients of the field are diagonal. -/
private theorem cleanForm_lin_diag (E u γ Y ρ : ℝ) (ν₀ : Site l → ℂ) (p : (Site l → ℝ) × ℝ)
    (y a b : Site l) (hab : a ≠ b) :
    comparisonStep_lin (comparisonNode_fn E u γ Y ρ (fun d => diagonal d.ν) ν₀) p y a b = 0 := by
  have e : (fun Z => comparisonNode_fn E u γ Y ρ (fun d => diagonal d.ν) ν₀ (Z, p.2) a b) =
      fun _ => 0 := funext fun Z => by
    simp only [comparisonNode_fn, diagonal_apply_ne _ hab]
  simp only [comparisonStep_lin, of_apply, e, fderiv_fun_const, Pi.zero_apply,
    zero_apply]

omit [NeZero l] in
/-- The noise coefficient is `√β` times the first-order coefficient. -/
private theorem cleanForm_noise (γ : ℝ) (F : (Site l → ℝ) × ℝ → Matrix (Site l) (Site l) ℂ)
    (p : (Site l → ℝ) × ℝ) (y a b : Site l) :
    noiseM γ F p y a b = (Real.sqrt (remVar γ p.2) : ℂ) * comparisonStep_lin F p y a b := by
  simp only [noiseM, noiseCoef, comparisonStep_lin, of_apply]

/-- `ε = J₀/K ≥ 0` for the data of §17.2. -/
private theorem cleanForm_eps {E u γ Y : ℝ} (hu : 0 < u) (hγ : 0 < γ) (hY : 0 < Y)
    (p : (Site l → ℝ) × ℝ) (ν : Site l → ℂ) :
    0 ≤ (clData E u γ Y p ν).J 0 / (clData E u γ Y p ν).m := by
  set d := clData E u γ Y p ν with hd
  have hm : 0 < d.m := by
    have e : d.m = u / Y := by simp only [hd, clData]
    rw [e]
    positivity
  have hβ : 0 ≤ d.β := by
    have e : d.β = Y ^ 2 * remVar γ p.2 := by simp only [hd, clData]
    rw [e]
    exact mul_nonneg (sq_nonneg _) (mul_nonneg hγ.le (Real.exp_pos _).le)
  refine div_nonneg (Real.iSup_nonneg fun a => Finset.sum_nonneg fun b _ => ?_) hm.le
  have hmass : 0 ≤ d.mass b := mul_nonneg (div_nonneg hβ hm.le) (sq_nonneg _)
  rw [mul_zero, pow_zero, mul_one]
  exact mul_nonneg hmass (sq_nonneg _)

/-- The masses of the data of §17.2: `c_x = h_s y_x²` with `h_s = (Y³γ/u)e^{−s}`. -/
private theorem cleanForm_mass {E u γ Y : ℝ} (hu : 0 < u) (hY : 0 < Y) (p : (Site l → ℝ) × ℝ)
    (ν : Site l → ℂ) (x : Site l) :
    (clData E u γ Y p ν).mass x =
      Y ^ 3 * γ / u * Real.exp (-p.2) * (clData E u γ Y p ν).y x ^ 2 := by
  have h1 : (clData E u γ Y p ν).β = Y ^ 2 * remVar γ p.2 := by simp only [clData]
  have h2 : (clData E u γ Y p ν).m = u / Y := by simp only [clData]
  rw [RespData.mass, RespData.h, h1, h2, remVar]
  field_simp

/-- `Π₀Γ⁻¹Π₀`, `Γ` the masses, is `κ⁻¹` on the range of `Π₀` up to the relative error `3δ` when
`c_x = κy_x²` and `|y_x − 1| ≤ δ ≤ 1/8`. -/
private theorem cleanForm_massInv (d : RespData l) {κ δ : ℝ} (hκ : 0 < κ) (hδ : δ ≤ 1 / 8)
    (hy : ∀ x, |d.y x - 1| ≤ δ) (hm : ∀ x, d.mass x = κ * d.y x ^ 2) (f : Site l → ℝ)
    (hf : offConst *ᵥ f = f) :
    |f ⬝ᵥ ((offConst * diagonal (fun x => (d.mass x)⁻¹) * offConst) *ᵥ f) - κ⁻¹ * (f ⬝ᵥ f)| ≤
      3 * δ * κ⁻¹ * (f ⬝ᵥ f) := by
  have h1 := stb_dot_conj offConst (diagonal fun x => (d.mass x)⁻¹) f
  rw [stb_proj.2.2.2.2.2, hf] at h1
  rw [h1]
  have h2 : f ⬝ᵥ (diagonal (fun x => (d.mass x)⁻¹) *ᵥ f) - κ⁻¹ * (f ⬝ᵥ f) =
      ∑ x, κ⁻¹ * ((d.y x ^ 2)⁻¹ - 1) * (f x * f x) := by
    simp only [dotProduct, mulVec_diagonal, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [hm x, mul_inv]
    ring
  rw [h2, dotProduct, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
  have hδ0 : 0 ≤ δ := (abs_nonneg _).trans (hy x)
  have h3 : |(d.y x ^ 2)⁻¹ - 1| ≤ 3 * δ := by
    obtain ⟨h4, h5⟩ := abs_le.1 (hy x)
    have hy0 : 0 < d.y x := by linarith
    have hy2 : 0 < d.y x ^ 2 := pow_pos hy0 2
    have h6 : (1 - δ) ^ 2 ≤ d.y x ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    have h7 : d.y x ^ 2 ≤ (1 + δ) ^ 2 := pow_le_pow_left₀ hy0.le (by linarith) 2
    have h8 := mul_le_mul_of_nonneg_left h7 (show (0 : ℝ) ≤ 1 - 3 * δ by linarith)
    have h9 := mul_le_mul_of_nonneg_left h6 (show (0 : ℝ) ≤ 1 + 3 * δ by linarith)
    rw [abs_le]
    constructor
    · rw [le_sub_iff_add_le, ← one_div, le_div_iff₀ hy2]
      nlinarith [mul_nonneg hδ0 hδ0, mul_nonneg (mul_nonneg hδ0 hδ0) hδ0]
    · rw [sub_le_iff_le_add, ← one_div, div_le_iff₀ hy2]
      nlinarith [mul_nonneg (mul_nonneg hδ0 hδ0) hδ0,
        mul_nonneg hδ0 (show (0 : ℝ) ≤ 1 - 5 * δ by linarith)]
  rw [abs_mul, abs_mul, abs_of_pos (inv_pos.2 hκ), abs_mul_self]
  calc κ⁻¹ * |(d.y x ^ 2)⁻¹ - 1| * (f x * f x) ≤ κ⁻¹ * (3 * δ) * (f x * f x) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 (inv_nonneg.2 hκ.le))
          (mul_self_nonneg _)
    _ = 3 * δ * κ⁻¹ * (f x * f x) := by ring

/-! ### Measurability along the run -/

/-- The resolvent, the field and `𝓛` of the data of §17.2 are Borel functions of the state and the
root. -/
private theorem cleanForm_data_meas (E u γ Y : ℝ) :
    Measurable (fun q : ((Site l → ℝ) × ℝ) × (Site l → ℂ) => (clData E u γ Y q.1 q.2).G) ∧
      Measurable (fun q : ((Site l → ℝ) × ℝ) × (Site l → ℂ) => (clData E u γ Y q.1 q.2).ν) ∧
      Measurable (fun q : ((Site l → ℝ) × ℝ) × (Site l → ℂ) => (clData E u γ Y q.1 q.2).Lap) := by
  set d := fun q : ((Site l → ℝ) × ℝ) × (Site l → ℂ) => clData E u γ Y q.1 q.2 with hd
  have hP : Continuous fun q : ((Site l → ℝ) × ℝ) × (Site l → ℂ) =>
      fieldPencil (respHam q.1.1) E (remVar γ q.1.2) q.2 := by
    simp only [fieldPencil, respHam, remVar]
    fun_prop
  have hG : Measurable fun q => (d q).G := by
    simp only [hd, clData]
    exact (continuous_const_smul ((Y⁻¹ : ℝ) : ℂ)).measurable.comp (tsEvent_meas_inv hP.measurable)
  have hβ : Measurable fun q => (d q).β := by
    simp only [hd, clData, remVar]
    fun_prop
  have hν : Measurable fun q => (d q).ν := by
    refine measurable_pi_iff.mpr fun a => ?_
    simp only [hd, clData]
    fun_prop
  have hm : ∀ q, (d q).m = u / Y := fun q => by simp only [hd, clData]
  have hy : ∀ a, Measurable fun q => (d q).y a := fun a => by
    simp only [RespData.y]
    exact Complex.measurable_im.comp ((measurable_pi_apply a).comp hν)
  have hmass : ∀ a, Measurable fun q => (d q).mass a := fun a => by
    simp only [RespData.mass, RespData.h, hm]
    exact (hβ.div_const _).mul ((hy a).pow_const 2)
  have hC : ∀ a b, Measurable fun q => (d q).C a b := fun a b => by
    simp only [RespData.C, of_apply]
    have := hG.eval_matrix (i := a) (j := b)
    have h1 := Real.continuous_sqrt.measurable.comp (hy a)
    have h2 := Real.continuous_sqrt.measurable.comp (hy b)
    fun_prop
  have hL : Measurable fun q => (d q).Lap := by
    refine Measurable.of_eval_matrix _ fun a b => ?_
    simp only [RespData.Lap, RespData.T0, Matrix.sub_apply, diagonal_apply, of_apply, hm]
    refine Measurable.sub ?_ (((hC a b).norm.pow_const 2).div_const _)
    split_ifs
    · exact hmass a
    · exact measurable_const
  exact ⟨hG, hν, hL⟩

/-- The set of the samples at which the stop of §17.3 is not reached at node `k` belongs to the
past at `k`. -/
private theorem cleanForm_node_meas {n : ℕ} {Ωs : Fin (n + 1) → Type}
    [∀ k, MeasurableSpace (Ωs k)] (E u γ 𝔟 cg ρ : ℝ) (m : ℂ) (g : GridNodes n) (k : ℕ) :
    MeasurableSet[gridPast k]
      {ω : GridSpace (Site l) n Ωs | EdgeNode E u γ 𝔟 cg ρ m g ω k} := by
  let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast k
  have : SecondCountableTopology (Matrix (Site l) (Site l) ℂ) :=
    inferInstanceAs (SecondCountableTopology (Site l → Site l → ℂ))
  have : SecondCountableTopology (Matrix (Site l) (Site l) ℝ) :=
    inferInstanceAs (SecondCountableTopology (Site l → Site l → ℝ))
  obtain ⟨hZ, hV, hA⟩ := tsEvent_node_data (l := l) (Ωs := Ωs) E γ ρ m g k
  have hq : Measurable fun ω : GridSpace (Site l) n Ωs =>
      (((gridX g γ k ω, gridTime g k), (rootPath E γ ρ m g ω k).getD 0) :
        ((Site l → ℝ) × ℝ) × (Site l → ℂ)) := (hZ.prodMk measurable_const).prodMk hV
  obtain ⟨hG0, hν0, hL0⟩ := cleanForm_data_meas (l := l) E u γ m.im
  have hG : Measurable fun ω : GridSpace (Site l) n Ωs => (clData E u γ m.im
      (gridX g γ k ω, gridTime g k) ((rootPath E γ ρ m g ω k).getD 0)).G := by
    have h := hG0.comp hq
    exact h
  have hν : Measurable fun ω : GridSpace (Site l) n Ωs => (clData E u γ m.im
      (gridX g γ k ω, gridTime g k) ((rootPath E γ ρ m g ω k).getD 0)).ν := by
    have h := hν0.comp hq
    exact h
  have hL : Measurable fun ω : GridSpace (Site l) n Ωs => (clData E u γ m.im
      (gridX g γ k ω, gridTime g k) ((rootPath E γ ρ m g ω k).getD 0)).Lap := by
    have h := hL0.comp hq
    exact h
  have hP : Measurable fun ω : GridSpace (Site l) n Ωs => fieldPencil
      (respHam (gridX g γ k ω)) E (remVar γ (gridTime g k))
      ((rootPath E γ ρ m g ω k).getD 0) := by
    have hc : Continuous fun q : ((Site l → ℝ) × ℝ) × (Site l → ℂ) =>
        fieldPencil (respHam q.1.1) E (remVar γ q.1.2) q.2 := by
      simp only [fieldPencil, respHam, remVar]
      fun_prop
    have h := hc.measurable.comp hq
    exact h
  have h1 : Measurable fun ω : GridSpace (Site l) n Ωs => IsPositiveRoot
      (respHam (gridX g γ k ω)) E (remVar γ (gridTime g k))
      ((rootPath E γ ρ m g ω k).getD 0) := by
    simp only [IsPositiveRoot, isUnit_iff_ne_zero]
    refine Measurable.and (Measurable.not ?_) (Measurable.and ?_ ?_)
    · exact measurableSet_setOfPred.mp (measurableSet_eq_fun
        (continuous_id.matrix_det.measurable.comp hP) measurable_const)
    · refine Measurable.forall fun x => measurableSet_setOfPred.mp (measurableSet_eq_fun ?_ ?_)
      · exact (measurable_pi_apply x).comp hV
      · exact (tsEvent_meas_inv hP).eval_matrix
    · exact Measurable.forall fun x => measurableSet_setOfPred.mp
        (measurableSet_lt measurable_const
          (Complex.measurable_im.comp ((measurable_pi_apply x).comp hV)))
  have h2 : Measurable fun ω : GridSpace (Site l) n Ωs => supNorm (fun x =>
      (clData E u γ m.im (gridX g γ k ω, gridTime g k)
        ((rootPath E γ ρ m g ω k).getD 0)).ν x - m / (m.im : ℂ)) ≤ 1 / 8 := by
    refine measurableSet_setOfPred.mp (measurableSet_le ?_ measurable_const)
    simp only [supNorm]
    exact Measurable.iSup fun x => (((measurable_pi_apply x).comp hν).sub_const _).norm
  have hOp : ∀ t : ℝ, IsClosed {M : Matrix (Site l) (Site l) ℂ | OpNormLe M t} := fun t => by
    simp only [OpNormLe, Set.ofPred_forall]
    exact isClosed_iInter fun x => isClosed_le (continuous_finsetSum _ fun a _ =>
      ((continuous_apply a).comp (continuous_id.matrix_mulVec continuous_const)).norm.pow 2)
      continuous_const
  have hlow : ∀ B : Matrix (Site l) (Site l) ℝ,
      IsClosed {A : Matrix (Site l) (Site l) ℝ | LoewnerLe B A} := fun B => by
    simp only [LoewnerLe, Set.ofPred_forall]
    exact isClosed_iInter fun f => isClosed_le continuous_const
      (continuous_const.dotProduct (continuous_id.matrix_mulVec continuous_const))
  have hupp : ∀ B : Matrix (Site l) (Site l) ℝ,
      IsClosed {A : Matrix (Site l) (Site l) ℝ | LoewnerLe A B} := fun B => by
    simp only [LoewnerLe, Set.ofPred_forall]
    exact isClosed_iInter fun f => isClosed_le
      (continuous_const.dotProduct (continuous_id.matrix_mulVec continuous_const))
      continuous_const
  have hβ : ∀ (p : (Site l → ℝ) × ℝ) (ν : Site l → ℂ),
      (clData E u γ m.im p ν).β = m.im ^ 2 * remVar γ p.2 := fun p ν => by simp only [clData]
  have hQ : ∀ B : Matrix (Site l) (Site l) ℂ,
      Measurable fun ω : GridSpace (Site l) n Ωs => analyticQ
        (clData E u γ m.im (gridX g γ k ω, gridTime g k)
          ((rootPath E γ ρ m g ω k).getD 0)).G
        (m.im ^ 2 * remVar γ (gridTime g k)) - B := by
    intro B
    refine Measurable.of_eval_matrix _ fun a b => ?_
    simp only [Matrix.sub_apply, analyticQ, of_apply]
    have := hG.eval_matrix (i := a) (j := b)
    fun_prop
  have hmar : MeasurableSet {ω : GridSpace (Site l) n Ωs | comparisonNode_margin E u γ cg m
      (gridX g γ k ω, gridTime g k) ((rootPath E γ ρ m g ω k).getD 0)} := by
    refine measurableSet_setOfPred.mpr ?_
    simp only [comparisonNode_margin, hβ]
    refine h1.and (h2.and (Measurable.and ?_ (Measurable.and ?_ ?_)))
    · exact measurableSet_setOfPred.mp (hQ _ (hOp _).measurableSet)
    · exact measurableSet_setOfPred.mp (hL (hlow _).measurableSet)
    · exact measurableSet_setOfPred.mp (hL (hupp _).measurableSet)
  have hok : TsEvent_DatOK (fun ω : GridSpace (Site l) n Ωs => clData E u γ m.im
      (gridX g γ k ω, gridTime g k) ((rootPath E γ ρ m g ω k).getD 0)) (u / m.im)
      (m.im ^ 2 * remVar γ (gridTime g k)) :=
    { m := fun ω => by simp only [clData]
      β := fun ω => by simp only [hβ]
      G := hG
      ν := hν }
  have e : {ω : GridSpace (Site l) n Ωs | EdgeNode E u γ 𝔟 cg ρ m g ω k} =
      {ω | (rootPath E γ ρ m g ω k).isSome = true} ∩
      {ω | comparisonNode_margin E u γ cg m (gridX g γ k ω, gridTime g k)
        ((rootPath E γ ρ m g ω k).getD 0)} ∩
      {ω | (clData E u γ m.im (gridX g γ k ω, gridTime g k)
        ((rootPath E γ ρ m g ω k).getD 0)).J 0 ≤
          𝔟 ^ (0.0032 : ℝ) * Real.exp (7 * gridTime g k)} := by
    ext ω
    simp only [EdgeNode, comparisonStep_good, edgeDk, Set.mem_inter_iff, Set.mem_ofPred_eq]
  rw [e]
  exact (hA.inter hmar).inter (measurableSet_le (tsEvent_J hok 0) measurable_const)

/-! ### The continued solution -/

/-- A successful continuation step gives a positive root. -/
private theorem cleanForm_cont_root {E γ ρ : ℝ} {p : (Site l → ℝ) × ℝ} {ν₀ ν : Site l → ℂ}
    (h : contStep E γ ρ p ν₀ = some ν) :
    IsPositiveRoot (respHam p.1) E (remVar γ p.2) ν := by
  unfold contStep at h
  split_ifs at h with hx
  obtain rfl := Option.some.inj h
  exact hx.exists.choose_spec.1

/-- The continued solution at node `j + 1` is the continuation step from that at node `j`. -/
private theorem cleanForm_path {n : ℕ} {Ωs : Fin (n + 1) → Type*} [∀ k, MeasurableSpace (Ωs k)]
    {E γ ρ : ℝ} {m : ℂ} (g : GridNodes n) (ω : GridSpace (Site l) n Ωs) (j : ℕ)
    (h : (rootPath E γ ρ m g ω j).isSome = true) :
    rootPath E γ ρ m g ω (j + 1) = contStep E γ ρ (gridX g γ (j + 1) ω, gridTime g (j + 1))
      ((rootPath E γ ρ m g ω j).getD 0) := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 h
  simp only [rootPath, hv, Option.bind_some, Option.getD_some]

/-- A node of the continued solution carries a positive root. -/
private theorem cleanForm_path_root {n : ℕ} {Ωs : Fin (n + 1) → Type*}
    [∀ k, MeasurableSpace (Ωs k)] {E γ ρ : ℝ} {m : ℂ} (g : GridNodes n)
    (ω : GridSpace (Site l) n Ωs) (j : ℕ) (h : (rootPath E γ ρ m g ω j).isSome = true) :
    IsPositiveRoot (respHam (gridX g γ j ω)) E (remVar γ (gridTime g j))
      ((rootPath E γ ρ m g ω j).getD 0) := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 h
  rw [hv, Option.getD_some]
  cases j with
  | zero =>
    exact cleanForm_cont_root (p := (gridX g γ 0 ω, gridTime g 0)) (ν₀ := fun _ => m) (ρ := ρ)
      (by simpa only [rootPath] using hv)
  | succ j =>
    simp only [rootPath, Option.bind_eq_some_iff] at hv
    obtain ⟨w, -, hw⟩ := hv
    exact cleanForm_cont_root (p := (gridX g γ (j + 1) ω, gridTime g (j + 1))) hw

/-! ### The martingale event -/

open scoped Matrix.Norms.L2Operator in
/-- Telescoping of a matrix sequence whose increments are drift, increment of a primitive and
remainder. -/
private theorem cleanForm_telescope {A D N : ℕ → Matrix (Site l) (Site l) ℂ} {R : ℕ → ℝ} {k : ℕ}
    (h : ∀ j < k, OpNormLe (A (j + 1) - A j - D j - (N (j + 1) - N j)) (R j))
    (hR : ∀ j, 0 ≤ R j) (hN0 : N 0 = 0) {a r : ℝ} (ha : 0 ≤ a) (hN : OpNormLe (N k) a)
    (hr : ∑ j ∈ Finset.range k, R j ≤ r) :
    OpNormLe (A k - A 0 - ∑ j ∈ Finset.range k, D j) (a + r) := by
  have hr0 : 0 ≤ r := (Finset.sum_nonneg fun j _ => hR j).trans hr
  rw [lateSmoothSteps_opNormLe_iff (add_nonneg ha hr0)]
  rw [lateSmoothSteps_opNormLe_iff ha] at hN
  have e : A k - A 0 - ∑ j ∈ Finset.range k, D j =
      N k + ∑ j ∈ Finset.range k, (A (j + 1) - A j - D j - (N (j + 1) - N j)) := by
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_range_sub, Finset.sum_range_sub,
      hN0]
    abel
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add hN ((norm_sum_le _ _).trans
    ((Finset.sum_le_sum fun j hj => ?_).trans hr)))
  exact (lateSmoothSteps_opNormLe_iff (hR j)).1 (h j (Finset.mem_range.1 hj))

/-- The expansion along the stopped run of an observable of the continued solution: outside a small
event the steps stay in the balls of the caps, and while the earlier nodes are in the gate, `X_k −
X_0 − ∑_{j<k} Δs_j 𝒢X_j` is small. -/
private theorem cleanForm_expand {n : ℕ} {Ωs : Fin (n + 1) → Type}
    [∀ k, MeasurableSpace (Ωs k)] (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)]
    (g : GridNodes n) (E ρ : ℝ) (m : ℂ) {γ C₁ A DS σ lam : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    (hC₁ : 1 ≤ C₁) (hA : 0 ≤ A) (hDS : 0 ≤ DS) (hV : 6 * C₁ ≤ (l : ℝ) ^ 2)
    (hmesh : g.MeshCond ((l : ℝ) ^ 2) (8 * A + 2 * DS + 40))
    (hT : g.time (Fin.last n) ≤ (l : ℝ) ^ 2) (hσ : 0 < σ) (hlam : 0 ≤ lam)
    (G : ℕ → Set (GridSpace (Site l) n Ωs)) (hG : ∀ j, MeasurableSet[gridPast j] (G j))
    (Φ : (Site l → ℂ) → (Site l → ℝ) × ℝ → Matrix (Site l) (Site l) ℂ)
    (hΦ : ∀ (s : ℝ) (a b : Site l),
      Measurable fun r : (Site l → ℝ) × (Site l → ℂ) => Φ r.2 (r.1, s) a b)
    (hF : ∀ j, ∀ ω ∈ G j, ∀ a b,
      ContDiffOn ℝ 3 (fun q => Φ ((rootPath E γ ρ m g ω j).getD 0) q a b)
        {q | ‖q.1 - gridX g γ j ω‖ + |q.2 - gridTime g j| < 1 / C₁ * ((l : ℝ) ^ 2) ^ (-A)} ∧
      ∀ q ∈ {q : (Site l → ℝ) × ℝ | ‖q.1 - gridX g γ j ω‖ + |q.2 - gridTime g j| <
          1 / C₁ * ((l : ℝ) ^ 2) ^ (-A)}, ∀ i ∈ Finset.Icc 1 3,
        ‖iteratedFDeriv ℝ i (fun q => Φ ((rootPath E γ ρ m g ω j).getD 0) q a b) q‖ ≤
          C₁ * ((l : ℝ) ^ 2) ^ A)
    (br : ℕ → ℝ) (hbr0 : ∀ j, 0 ≤ br j) (hbrs : ∑ j ∈ Finset.range n, br j ≤ σ ^ 2)
    (hbr : ∀ j, ∀ ω ∈ G j,
      OpNormLe ((g.stepVarN γ j : ℂ) • ∑ y, (comparisonStep_lin
          (Φ ((rootPath E γ ρ m g ω j).getD 0)) (gridX g γ j ω, gridTime g j) y)ᴴ *
        comparisonStep_lin (Φ ((rootPath E γ ρ m g ω j).getD 0))
          (gridX g γ j ω, gridTime g j) y) (br j) ∧
      OpNormLe ((g.stepVarN γ j : ℂ) • ∑ y, comparisonStep_lin
          (Φ ((rootPath E γ ρ m g ω j).getD 0)) (gridX g γ j ω, gridTime g j) y *
        (comparisonStep_lin (Φ ((rootPath E γ ρ m g ω j).getD 0))
          (gridX g γ j ω, gridTime g j) y)ᴴ) (br j)) :
    ∃ Bad : Set (GridSpace (Site l) n Ωs),
      (gridMeasure P).real Bad ≤ 300 * C₁ ^ 4 * ((l : ℝ) ^ 2) ^ (-(DS + 1)) +
        2 * (l : ℝ) ^ 2 * Real.exp (-lam ^ 2 / (2 * σ ^ 2)) ∧
      ∀ ω ∉ Bad,
        (∀ j < n, ‖gridX g γ (j + 1) ω - gridX g γ j ω‖ + (gridTime g (j + 1) - gridTime g j) <
          1 / C₁ * ((l : ℝ) ^ 2) ^ (-A)) ∧
        ∀ (X : ℕ → Matrix (Site l) (Site l) ℂ) (k : ℕ), k ≤ n → (∀ j < k, ω ∈ G j) →
          (∀ j < k, Φ ((rootPath E γ ρ m g ω j).getD 0) (gridX g γ j ω, gridTime g j) = X j ∧
            Φ ((rootPath E γ ρ m g ω j).getD 0) (gridX g γ (j + 1) ω, gridTime g (j + 1)) =
              X (j + 1)) →
          OpNormLe (X k - X 0 - ∑ j ∈ Finset.range k,
              ((gridTime g (j + 1) - gridTime g j : ℝ) : ℂ) •
                genM γ (Φ ((rootPath E γ ρ m g ω j).getD 0)) (gridX g γ j ω, gridTime g j))
            (lam + 2 * ((l : ℝ) ^ 2) ^ (-3 : ℝ)) := by
  obtain ⟨Bad, hBad, hoff⟩ := tsCompareSteps_observable P g E ρ m (Φ := Φ) (A := A) hγ hγ1 hC₁
    hA hDS hV hmesh hT hσ hlam G hG hΦ hF br hbr0 hbrs hbr
  refine ⟨Bad, hBad, fun ω hω => ?_⟩
  obtain ⟨hstep, N, R, hN0, hN, hR0, hRs, hinc⟩ := hoff ω hω
  refine ⟨hstep, fun X k hk hgate hX => ?_⟩
  have htel := cleanForm_telescope (k := k) (A := X)
    (D := fun j => ((gridTime g (j + 1) - gridTime g j : ℝ) : ℂ) •
      genM γ (Φ ((rootPath E γ ρ m g ω j).getD 0)) (gridX g γ j ω, gridTime g j))
    (N := N) (R := R)
    (fun j hj => by
      have h := hinc j (hj.trans_le hk) (hgate j hj)
      rwa [(hX j hj).1, (hX j hj).2] at h)
    hR0 hN0 (add_nonneg hlam (by positivity)) (hN k hk)
    ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hk) fun j _ _ => hR0 j).trans hRs)
  have e : lam + 2 * ((l : ℝ) ^ 2) ^ (-3 : ℝ) =
      lam + ((l : ℝ) ^ 2) ^ (-3 : ℝ) + ((l : ℝ) ^ 2) ^ (-3 : ℝ) := by ring
  rw [e]
  exact htel

/-! ### The inverse forms along the run -/

set_option maxHeartbeats 400000 in
-- one long assembly: the field event, the events of the inverse and the comparison
/-- The inverse forms along the run (§17.3): outside probability `u^{−D_*}`, at every node all of
whose predecessors are before the stop, `(1 − t)U_s ≼ 𝓛⁻¹ ≼ (1 + t)U_s`,
`t = C₃(log u)²b₀^{1/3}`. -/
theorem edgeForm_run (c C : ℝ) (hc : 0 < c) (hC : 0 < C) :
    ∀ Ab B₀ DS aρ : ℝ, 1 ≤ Ab → 40 < B₀ → 0 < DS → 19 ≤ aρ →
    ∃ C₃ Ag u₀ : ℝ, 0 < C₃ ∧ ∀ u γ 𝔟 : ℝ, u₀ ≤ u → ∀ (L : ℕ) [NeZero L] (E : ℝ) (m : ℂ),
    EdgeClean Ab B₀ c C u γ 𝔟 L E m →
    ∀ (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (g : GridNodes n),
    g.time (Fin.last n) = dExp * Real.log 𝔟 → g.MeshCond ((L : ℝ) ^ 2) Ag →
    let ρ := ((L : ℝ) ^ 2) ^ (-aρ)
    let d0 := clData (l := L) E u γ m.im (0, 0) (fun _ => m)
    let c₀ := d0.β / d0.m
    let b₀ := 2 * (𝔟 ^ (0.0032 : ℝ) * Real.exp (7 * (dExp * Real.log 𝔟))) * (m.im / u)
    let t := C₃ * Real.log u ^ 2 * b₀ ^ (1 / 3 : ℝ)
    ∃ Bad : Set (GridSpace (Site L) n Ωs), (gridMeasure P).real Bad ≤ u ^ (-DS) ∧
      ∀ ω ∉ Bad, ∀ k ≤ n, (∀ j < k, EdgeNode E u γ 𝔟 c ρ m g ω j) →
        LoewnerLe ((1 - t) • refU d0.Lap c₀ (gridTime g k))
            (offConstInv (edgeDk E u γ ρ m g ω k).Lap) ∧
          LoewnerLe (offConstInv (edgeDk E u γ ρ m g ω k).Lap)
            ((1 + t) • refU d0.Lap c₀ (gridTime g k)) := by
  intro Ab B₀ DS aρ hAb hB₀ hDS haρ
  obtain ⟨C₂, u₁, hC₂, hdrift⟩ := edgeNode_drift c C Ab B₀ aρ hc hC hAb hB₀ haρ
  obtain ⟨u₂, hbranch⟩ := edgeNode_branch c C Ab B₀ aρ hc hC hAb hB₀ haρ
  obtain ⟨C₁, A₁, u₃, hC₁, hA₁, hcaps⟩ := edgeNode_caps c C Ab B₀ aρ hc hC hAb hB₀ haρ
  obtain ⟨C₄, u₄, hC₄, hnode⟩ := edgeStep_node c C Ab B₀ aρ hc hC hAb hB₀ haρ
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = DS + 2 * B₀ + 4 := ⟨_, rfl⟩
  have hD0 : 0 < D := by rw [hD]; linarith
  obtain ⟨Cδ, hCδ⟩ : ∃ Cδ : ℝ, Cδ = 2 * C₄ + Real.sqrt (2 * D * C₂) + 1 / c := ⟨_, rfl⟩
  obtain ⟨Cl, hCl⟩ : ∃ Cl : ℝ, Cl = Real.sqrt (2 * D * (C₂ * (2 + 1 / c))) := ⟨_, rfl⟩
  obtain ⟨C₃, hC₃⟩ : ∃ C₃ : ℝ, C₃ = 3 * Cδ + C₂ * (C₄ + 3 + 1 / c) + 6 * Cl + 7 / c :=
    ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 8 * Cδ + 6 * C₁ + 300 * C₁ ^ 4 + 2 * C ^ 3 + 10 := ⟨_, rfl⟩
  have hc1 : 0 < 1 / c := by positivity
  have hCδ0 : 0 < Cδ := by
    rw [hCδ]
    have := Real.sqrt_nonneg (2 * D * C₂)
    linarith
  have hCl0 : 0 ≤ Cl := by rw [hCl]; exact Real.sqrt_nonneg _
  have hC₃0 : 0 < C₃ := by
    rw [hC₃]
    have h1 : 0 < C₂ * (C₄ + 3 + 1 / c) := mul_pos hC₂ (by linarith)
    have h2 : 0 < 7 / c := by positivity
    linarith
  have hC1p : (0 : ℝ) ≤ 300 * C₁ ^ 4 := by positivity
  have hC3p : (0 : ℝ) ≤ 2 * C ^ 3 := by positivity
  have hK10 : 10 ≤ K := by rw [hK]; linarith
  have hKδ : 8 * Cδ ≤ K := by rw [hK]; linarith
  have hK1 : 6 * C₁ ≤ K := by rw [hK]; linarith
  have hK2 : 300 * C₁ ^ 4 ≤ K := by rw [hK]; linarith
  have hK3 : 2 * C ^ 3 ≤ K := by rw [hK]; linarith
  obtain ⟨u₅, hlarge⟩ := edgeStep_large C Ab K hC hAb (by linarith)
  refine ⟨C₃, 8 * (A₁ + 2) + 2 * DS + 40, max (max u₁ u₂) (max (max u₃ u₄) u₅), hC₃0, ?_⟩
  intro u γ 𝔟 hu L _ E m h n Ωs _ P _ g hT hmesh ρ d0 c₀ b₀ t
  simp only [max_le_iff] at hu
  obtain ⟨⟨hu1, hu2⟩, ⟨hu3, hu4⟩, hu5⟩ := hu
  obtain ⟨hγ, hγu, h𝔟0, h𝔟u, huAb, -, hV63, hLu, hm⟩ := h.base
  obtain ⟨hKu, hΛ1, h𝔟1, hs00, hsΛ0, hsmall⟩ := hlarge u 𝔟 hu5 h𝔟0 h𝔟u huAb
  have hu10 : 10 ≤ u := hK10.trans hKu
  have hu0 : 0 < u := by linarith
  have hY : 0 < m.im := edgeDefs_root_im hγ hm
  have hcY : c ≤ m.im := h.free.im_ge
  have hYC : m.im ≤ C := h.free.im_le
  have hγ1 : γ ≤ 1 := (le_mul_of_one_le_right hγ.le (by linarith)).trans hγu
  have hΛ0 : 0 ≤ Real.log u := by linarith
  have hΛu : Real.log u ≤ u := Real.log_le_self hu0.le
  have hVu : u ^ 64 ≤ (L : ℝ) ^ 2 := by
    calc u ^ 64 = u ^ 63 * u := pow_succ u 63
      _ ≤ γ * (L : ℝ) ^ 2 * u := mul_le_mul_of_nonneg_right hV63 hu0.le
      _ = (L : ℝ) ^ 2 * (γ * u) := by ring
      _ ≤ (L : ℝ) ^ 2 * 1 := mul_le_mul_of_nonneg_left hγu (sq_nonneg _)
      _ = (L : ℝ) ^ 2 := mul_one _
  have hVB : (L : ℝ) ^ 2 ≤ u ^ (2 * B₀ + 2) := by
    rw [show 2 * B₀ + 2 = (B₀ + 1) * ((2 : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_mul_natCast hu0.le]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) hLu 2
  have huV : u ≤ (L : ℝ) ^ 2 := (le_self_pow₀ (by linarith) (by norm_num)).trans hVu
  have hV1 : (1 : ℝ) ≤ (L : ℝ) ^ 2 := by linarith
  have hV0 : (0 : ℝ) < (L : ℝ) ^ 2 := by linarith
  obtain ⟨hs0, hmesh0, hΔ0, hΔm, hΔs, hsmono, hsb⟩ := lateSteps_grid g
  have hsT : ∀ j, gridTime g j ≤ dExp * Real.log 𝔟 := fun j => (hsb j).2.trans hT.le
  have hsΛ : ∀ j, gridTime g j ≤ Real.log u := fun j => (hsT j).trans hsΛ0
  have hTΛ : g.time (Fin.last n) ≤ Real.log u := hT.le.trans hsΛ0
  -- the free state
  obtain ⟨hce, hcpos, -⟩ := cleanForm_point (u := u) hu0 hγ hm
  have hce' : c₀ = m.im ^ 3 * γ / u := hce
  have hc₀ : 0 < c₀ := lt_of_lt_of_eq hcpos hce.symm
  have h2c₀ : 2 * c₀ ≤ 1 := by
    have h1 : m.im ^ 3 ≤ C ^ 3 := pow_le_pow_left₀ hY.le hYC 3
    have h2 : m.im ^ 3 * γ ≤ C ^ 3 * 1 := mul_le_mul h1 hγ1 hγ.le (by positivity)
    have h3 : 2 * (m.im ^ 3 * γ) ≤ u := by linarith
    rw [hce', ← mul_div_assoc, div_le_one hu0]
    exact h3
  -- the size `q = b₀^{1/3}`
  have h𝔟p : (1 : ℝ) ≤ 𝔟 ^ (0.0032 : ℝ) * Real.exp (7 * (dExp * Real.log 𝔟)) :=
    one_le_mul_of_one_le_of_one_le (Real.one_le_rpow h𝔟1 (by norm_num))
      (Real.one_le_exp (by linarith))
  have hb0 : 0 < b₀ := by
    have h1 : 0 < m.im / u := div_pos hY hu0
    exact mul_pos (by linarith) h1
  have hbc : 2 * c / u ≤ b₀ := by
    have h1 : c / u ≤ m.im / u := div_le_div_of_nonneg_right hcY hu0.le
    have h2 : 0 ≤ c / u := div_nonneg hc.le hu0.le
    calc 2 * c / u = 2 * 1 * (c / u) := by ring
      _ ≤ 2 * (𝔟 ^ (0.0032 : ℝ) * Real.exp (7 * (dExp * Real.log 𝔟))) * (m.im / u) :=
        mul_le_mul (by linarith) h1 h2 (by linarith)
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = b₀ ^ (1 / 3 : ℝ) := ⟨_, rfl⟩
  have hq0 : 0 < q := by rw [hq]; exact Real.rpow_pos_of_pos hb0 _
  have hbq : b₀ = q ^ 3 := by
    rw [hq, ← Real.rpow_mul_natCast hb0.le]
    norm_num
  have hKq : K * (Real.log u ^ 2 * q) ≤ 1 := by
    rw [hq]
    exact hsmall m.im hY hYC
  have hΛ2 : 1 ≤ Real.log u ^ 2 := one_le_pow₀ hΛ1
  have hΛΛ : Real.log u ≤ Real.log u ^ 2 := le_self_pow₀ hΛ1 two_ne_zero
  have hΛ2q : Real.log u ^ 2 * q ≤ 1 := by
    have h1 : 1 * (Real.log u ^ 2 * q) ≤ K * (Real.log u ^ 2 * q) :=
      mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg (sq_nonneg _) hq0.le)
    linarith
  have hΛq : Real.log u * q ≤ 1 := (mul_le_mul_of_nonneg_right hΛΛ hq0.le).trans hΛ2q
  have hq1 : q ≤ 1 := le_trans (le_mul_of_one_le_left hq0.le hΛ1) hΛq
  have hqΛ : q ≤ Real.log u ^ 2 * q := le_mul_of_one_le_left hq0.le hΛ2
  have hΛqΛ : Real.log u * q ≤ Real.log u ^ 2 * q := mul_le_mul_of_nonneg_right hΛΛ hq0.le
  have hq2 : q ^ 2 ≤ q := pow_le_of_le_one hq0.le hq1 two_ne_zero
  have hq3 : q ^ 3 ≤ q := pow_le_of_le_one hq0.le hq1 three_ne_zero
  have hsqrt : Real.sqrt b₀ ≤ q := by
    rw [Real.sqrt_le_left hq0.le, hbq]
    exact pow_le_pow_of_le_one hq0.le hq1 (by norm_num)
  have hb23 : b₀ ^ (2 / 3 : ℝ) = q ^ 2 := by
    rw [hq, ← Real.rpow_mul_natCast hb0.le]
    norm_num
  have huinv : u⁻¹ ≤ q ^ 3 / (2 * c) := by
    have h1 := hbc
    rw [hbq] at h1
    rw [le_div_iff₀ (by positivity), inv_mul_eq_div]
    exact h1
  have huq : u⁻¹ ≤ q / c / 2 := by
    refine huinv.trans ?_
    rw [div_div, mul_comm c 2]
    exact div_le_div_of_nonneg_right hq3 (by positivity)
  have hqc : q / c ≤ Real.log u ^ 2 * q / c := div_le_div_of_nonneg_right hqΛ hc.le
  -- the mesh and the powers of `V`
  have hVinv : ∀ a : ℝ, 1 ≤ a → ((L : ℝ) ^ 2) ^ (-a) ≤ u⁻¹ := fun a ha => by
    have h1 : ((L : ℝ) ^ 2) ^ (-a) ≤ ((L : ℝ) ^ 2) ^ (-1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hV1 (by linarith)
    rw [Real.rpow_neg_one] at h1
    exact h1.trans (inv_anti₀ hu0 huV)
  have hmeshu : g.mesh ≤ u⁻¹ := hmesh.trans (hVinv _ (by linarith))
  have hV3 : ((L : ℝ) ^ 2) ^ (-3 : ℝ) ≤ u⁻¹ := hVinv 3 (by norm_num)
  have hV30 : 0 ≤ ((L : ℝ) ^ 2) ^ (-3 : ℝ) := Real.rpow_nonneg hV0.le _
  have h6V : 6 * C₁ ≤ (L : ℝ) ^ 2 := (hK1.trans hKu).trans huV
  have hTV : g.time (Fin.last n) ≤ (L : ℝ) ^ 2 := (hTΛ.trans hΛu).trans huV
  -- the radius of the caps
  have hC₁0 : 0 < C₁ := by linarith
  have hrad : 1 / C₁ * ((L : ℝ) ^ 2) ^ (-(A₁ + 2)) ≤ 1 / C₁ * ((L : ℝ) ^ 2) ^ (-A₁) :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hV1 (by linarith))
      (by positivity)
  have hrad0 : 0 < 1 / C₁ * ((L : ℝ) ^ 2) ^ (-(A₁ + 2)) :=
    mul_pos (by positivity) (Real.rpow_pos_of_pos hV0 _)
  have hopen : ∀ (p : (Site L → ℝ) × ℝ) (x : ℝ),
      IsOpen {q : (Site L → ℝ) × ℝ | ‖q.1 - p.1‖ + |q.2 - p.2| < x} := fun p x =>
    isOpen_lt (by fun_prop) continuous_const
  -- the two observables
  obtain ⟨XK, hXK⟩ : ∃ XK : RespData L → Matrix (Site L) (Site L) ℂ,
      XK = fun d => (offConstInv d.Lap).map fun r => (r : ℂ) := ⟨_, rfl⟩
  obtain ⟨Xν, hXν⟩ : ∃ Xν : RespData L → Matrix (Site L) (Site L) ℂ,
      Xν = fun d => diagonal d.ν := ⟨_, rfl⟩
  have hXKm : XK ∈ comparisonNode_obs (l := L) := by
    rw [hXK]
    exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl)
  have hXνm : Xν ∈ comparisonNode_obs (l := L) := by
    rw [hXν]
    exact Set.mem_insert _ _
  obtain ⟨F, hF⟩ : ∃ F : (RespData L → Matrix (Site L) (Site L) ℂ) → (Site L → ℂ) →
      (Site L → ℝ) × ℝ → Matrix (Site L) (Site L) ℂ,
      F = fun X ν₀ => comparisonNode_fn E u γ m.im ρ X ν₀ := ⟨_, rfl⟩
  have hFmeas : ∀ s : ℝ, Measurable fun r : (Site L → ℝ) × (Site L → ℂ) =>
      (((r.1, s), (contStep E γ ρ (r.1, s) r.2).getD 0) :
        ((Site L → ℝ) × ℝ) × (Site L → ℂ)) := fun s => by
    have h1 : Measurable fun r : (Site L → ℝ) × (Site L → ℂ) =>
        (((r.1, s), r.2) : ((Site L → ℝ) × ℝ) × (Site L → ℂ)) :=
      (measurable_fst.prodMk measurable_const).prodMk measurable_snd
    have h2 := (contStep_measurable (l := L) E γ ρ).2.comp h1
    exact (measurable_fst.prodMk measurable_const).prodMk h2
  obtain ⟨-, hνmeas, hLmeas⟩ := cleanForm_data_meas (l := L) E u γ m.im
  have hFνmeas : ∀ (s : ℝ) (a b : Site L),
      Measurable fun r : (Site L → ℝ) × (Site L → ℂ) => F Xν r.2 (r.1, s) a b := by
    intro s a b
    have h1 : Measurable fun r : (Site L → ℝ) × (Site L → ℂ) =>
        (clData E u γ m.im (r.1, s) ((contStep E γ ρ (r.1, s) r.2).getD 0)).ν := by
      have h := hνmeas.comp (hFmeas s)
      exact h
    have h2 : Measurable fun r : (Site L → ℝ) × (Site L → ℂ) => diagonal
        (clData E u γ m.im (r.1, s) ((contStep E γ ρ (r.1, s) r.2).getD 0)).ν :=
      (continuous_id.matrix_diagonal).measurable.comp h1
    simp only [hF, hXν, comparisonNode_fn]
    exact h2.eval_matrix
  have hFKmeas : ∀ (s : ℝ) (a b : Site L),
      Measurable fun r : (Site L → ℝ) × (Site L → ℂ) => F XK r.2 (r.1, s) a b := by
    intro s a b
    have h1 : Measurable fun r : (Site L → ℝ) × (Site L → ℂ) =>
        (clData E u γ m.im (r.1, s) ((contStep E γ ρ (r.1, s) r.2).getD 0)).Lap +
          (constProj : Matrix (Site L) (Site L) ℝ) := by
      refine Measurable.of_eval_matrix _ fun a b => ?_
      simp only [Matrix.add_apply]
      have h := hLmeas.comp (hFmeas s)
      exact (h.eval_matrix (i := a) (j := b)).add measurable_const
    simp only [hF, hXK, comparisonNode_fn, Matrix.map_apply, offConstInv, Matrix.sub_apply]
    exact Complex.measurable_ofReal.comp ((tsEvent_meas_invR h1).eval_matrix.sub measurable_const)
  -- regularity at the good nodes
  have hreg : ∀ X ∈ comparisonNode_obs (l := L), ∀ j (ω : GridSpace (Site L) n Ωs),
      EdgeNode E u γ 𝔟 c ρ m g ω j → ∀ a b,
      ContDiffOn ℝ 3 (fun q' => F X ((rootPath E γ ρ m g ω j).getD 0) q' a b)
        {q' | ‖q'.1 - gridX g γ j ω‖ + |q'.2 - gridTime g j| <
          1 / C₁ * ((L : ℝ) ^ 2) ^ (-(A₁ + 2))} ∧
      ∀ q' ∈ {q' : (Site L → ℝ) × ℝ | ‖q'.1 - gridX g γ j ω‖ + |q'.2 - gridTime g j| <
          1 / C₁ * ((L : ℝ) ^ 2) ^ (-(A₁ + 2))}, ∀ i ∈ Finset.Icc 1 3,
        ‖iteratedFDeriv ℝ i (fun q' => F X ((rootPath E γ ρ m g ω j).getD 0) q' a b) q'‖ ≤
          C₁ * ((L : ℝ) ^ 2) ^ A₁ := by
    intro X hX j ω hω a b
    have h1 := (hcaps u γ 𝔟 hu3 L E m h (gridX g γ j ω, gridTime g j)
      ((rootPath E γ ρ m g ω j).getD 0) (hsb j).1 (hsΛ j) hω.1.2).2 X (Or.inl hX) a b
    simp only [hF]
    exact ⟨h1.1.mono fun q' hq' => lt_of_lt_of_le hq' hrad,
      fun q' hq' => h1.2 q' (lt_of_lt_of_le hq' hrad)⟩
  have hin : ∀ j (ω : GridSpace (Site L) n Ωs), (gridX g γ j ω, gridTime g j) ∈
      {q' : (Site L → ℝ) × ℝ | ‖q'.1 - gridX g γ j ω‖ + |q'.2 - gridTime g j| <
        1 / C₁ * ((L : ℝ) ^ 2) ^ (-(A₁ + 2))} := fun j ω => by
    simpa only [Set.mem_ofPred_eq, sub_self, norm_zero, abs_zero, add_zero] using hrad0
  have hat : ∀ X ∈ comparisonNode_obs (l := L), ∀ j (ω : GridSpace (Site L) n Ωs),
      EdgeNode E u γ 𝔟 c ρ m g ω j → ∀ a b, ContDiffAt ℝ 3
        (fun q' => F X ((rootPath E γ ρ m g ω j).getD 0) q' a b)
        (gridX g γ j ω, gridTime g j) := fun X hX j ω hω a b =>
    (hreg X hX j ω hω a b).1.contDiffAt
      ((hopen (gridX g γ j ω, gridTime g j) _).mem_nhds (hin j ω))
  -- the node quantities
  have hbound : ∀ j (ω : GridSpace (Site L) n Ωs), EdgeNode E u γ 𝔟 c ρ m g ω j →
      (edgeDk E u γ ρ m g ω j).J 0 / (edgeDk E u γ ρ m g ω j).m ≤ b₀ ∧
      0 ≤ (edgeDk E u γ ρ m g ω j).J 0 / (edgeDk E u γ ρ m g ω j).m ∧
      supNorm (edgeDk E u γ ρ m g ω j).v ≤ C₄ * Real.log u * q := by
    intro j ω hω
    obtain ⟨h1, h2⟩ := hnode u γ 𝔟 hu4 L E m h n Ωs g hTΛ ω j (hsT j) hω
    refine ⟨h1, ?_, ?_⟩
    · exact cleanForm_eps hu0 hγ hY _ _
    · have h3 : supNorm (edgeDk E u γ ρ m g ω j).v ≤ bQty (edgeDk E u γ ρ m g ω j) := by
        unfold bQty
        have h4 := Real.sqrt_nonneg
          ((edgeDk E u γ ρ m g ω j).J 0 / (edgeDk E u γ ρ m g ω j).m)
        have h5 := tsEvent_opNorm_nonneg (edgeDk E u γ ρ m g ω j).Vc
        linarith
      exact (h3.trans h2).trans (mul_le_mul_of_nonneg_left hsqrt (mul_nonneg hC₄.le hΛ0))
  have hdr := fun j (ω : GridSpace (Site L) n Ωs) (hω : EdgeNode E u γ 𝔟 c ρ m g ω j) =>
    hdrift u γ 𝔟 hu1 L E m h (gridX g γ j ω, gridTime g j)
      ((rootPath E γ ρ m g ω j).getD 0) (hsb j).1 (hsΛ j) hω.1.2
  have hv0 : ∀ j, 0 ≤ g.stepVarN γ j := fun j => (stb_stepVar g hγ.le j).1
  have hβ0 : ∀ j, 0 ≤ remVar γ (gridTime g j) := fun j =>
    mul_nonneg hγ.le (Real.exp_pos _).le
  -- the parameters of the two martingale events
  have hw : 0 ≤ (1 + Real.log u) / u := div_nonneg (by linarith) hu0.le
  have hwq : (1 + Real.log u) / u ≤ Real.log u * q ^ 3 / c := by
    have h1 : (1 + Real.log u) / u ≤ 2 * Real.log u * u⁻¹ := by
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right (by linarith) (inv_nonneg.2 hu0.le)
    refine h1.trans ((mul_le_mul_of_nonneg_left huinv (by linarith)).trans (le_of_eq ?_))
    field_simp
  obtain ⟨sν, hsν⟩ : ∃ sν : ℝ, sν = Real.sqrt (C₂ * q ^ 3 * Real.log u) := ⟨_, rfl⟩
  obtain ⟨sK, hsK⟩ : ∃ sK : ℝ,
      sK = Real.sqrt (C₂ * (q ^ 2 + q ^ 3 + (1 + Real.log u) / u) * Real.log u) := ⟨_, rfl⟩
  have hq30 : 0 < q ^ 3 := pow_pos hq0 3
  have hsν2 : sν ^ 2 = C₂ * q ^ 3 * Real.log u := by
    rw [hsν, Real.sq_sqrt (mul_nonneg (mul_nonneg hC₂.le hq30.le) hΛ0)]
  have hrate0 : 0 < q ^ 2 + q ^ 3 + (1 + Real.log u) / u := by
    have := pow_pos hq0 2
    linarith
  have hsK2 : sK ^ 2 = C₂ * (q ^ 2 + q ^ 3 + (1 + Real.log u) / u) * Real.log u := by
    rw [hsK, Real.sq_sqrt (mul_nonneg (mul_nonneg hC₂.le hrate0.le) hΛ0)]
  have hsν0 : 0 < sν := by
    rw [hsν]
    exact Real.sqrt_pos.2 (mul_pos (mul_pos hC₂ hq30) (by linarith))
  have hsK0 : 0 < sK := by
    rw [hsK]
    exact Real.sqrt_pos.2 (mul_pos (mul_pos hC₂ hrate0) (by linarith))
  obtain ⟨lν, hlν⟩ : ∃ lν : ℝ, lν = Real.sqrt (2 * D * Real.log u) * sν := ⟨_, rfl⟩
  obtain ⟨lK, hlK⟩ : ∃ lK : ℝ, lK = Real.sqrt (2 * D * Real.log u) * sK := ⟨_, rfl⟩
  have hlν0 : 0 ≤ lν := by rw [hlν]; exact mul_nonneg (Real.sqrt_nonneg _) hsν0.le
  have hlK0 : 0 ≤ lK := by rw [hlK]; exact mul_nonneg (Real.sqrt_nonneg _) hsK0.le
  have h2D : 0 ≤ 2 * D * Real.log u := mul_nonneg (by linarith) hΛ0
  have hlν2 : lν ^ 2 = 2 * D * Real.log u * sν ^ 2 := by
    rw [hlν, mul_pow, Real.sq_sqrt h2D]
  have hlK2 : lK ^ 2 = 2 * D * Real.log u * sK ^ 2 := by
    rw [hlK, mul_pow, Real.sq_sqrt h2D]
  have hlνq : lν ≤ Real.sqrt (2 * D * C₂) * (Real.log u * q) := by
    refine (sq_le_sq₀ hlν0 (mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg hΛ0 hq0.le))).1 ?_
    rw [hlν2, hsν2, mul_pow, Real.sq_sqrt (mul_nonneg (by linarith) hC₂.le)]
    have h1 : q ^ 3 ≤ q ^ 2 := pow_le_pow_of_le_one hq0.le hq1 (by norm_num)
    have h2 : 0 ≤ 2 * D * C₂ * Real.log u ^ 2 :=
      mul_nonneg (mul_nonneg (by linarith) hC₂.le) (sq_nonneg _)
    calc 2 * D * Real.log u * (C₂ * q ^ 3 * Real.log u)
        = 2 * D * C₂ * Real.log u ^ 2 * q ^ 3 := by ring
      _ ≤ 2 * D * C₂ * Real.log u ^ 2 * q ^ 2 := mul_le_mul_of_nonneg_left h1 h2
      _ = 2 * D * C₂ * (Real.log u * q) ^ 2 := by ring
  have hlKq : lK ≤ Cl * (Real.log u * q) := by
    refine (sq_le_sq₀ hlK0 (mul_nonneg hCl0 (mul_nonneg hΛ0 hq0.le))).1 ?_
    have h0 : 0 ≤ 2 * D * (C₂ * (2 + 1 / c)) :=
      mul_nonneg (by linarith) (mul_nonneg hC₂.le (by linarith))
    rw [hlK2, hsK2, hCl, mul_pow, Real.sq_sqrt h0]
    have h1 : q ^ 3 ≤ q ^ 2 := pow_le_pow_of_le_one hq0.le hq1 (by norm_num)
    have h2 : Real.log u * q ^ 3 / c ≤ q ^ 2 / c := by
      refine div_le_div_of_nonneg_right ?_ hc.le
      have h3 := mul_le_mul_of_nonneg_right hΛq (sq_nonneg q)
      calc Real.log u * q ^ 3 = Real.log u * q * q ^ 2 := by ring
        _ ≤ 1 * q ^ 2 := h3
        _ = q ^ 2 := one_mul _
    have h4 : q ^ 2 + q ^ 3 + (1 + Real.log u) / u ≤ (2 + 1 / c) * q ^ 2 := by
      have e : (2 + 1 / c) * q ^ 2 = q ^ 2 + q ^ 2 + q ^ 2 / c := by ring
      rw [e]
      exact add_le_add (add_le_add le_rfl h1) (hwq.trans h2)
    have h5 : 0 ≤ 2 * D * C₂ * Real.log u ^ 2 :=
      mul_nonneg (mul_nonneg (by linarith) hC₂.le) (sq_nonneg _)
    calc 2 * D * Real.log u * (C₂ * (q ^ 2 + q ^ 3 + (1 + Real.log u) / u) * Real.log u)
        = 2 * D * C₂ * Real.log u ^ 2 * (q ^ 2 + q ^ 3 + (1 + Real.log u) / u) := by ring
      _ ≤ 2 * D * C₂ * Real.log u ^ 2 * ((2 + 1 / c) * q ^ 2) := mul_le_mul_of_nonneg_left h4 h5
      _ = 2 * D * (C₂ * (2 + 1 / c)) * (Real.log u * q) ^ 2 := by ring
  obtain ⟨pe, hpe⟩ : ∃ pe : ℝ, pe = 300 * C₁ ^ 4 * ((L : ℝ) ^ 2) ^ (-(DS + 1)) +
      2 * (L : ℝ) ^ 2 * Real.exp (-(D * Real.log u)) := ⟨_, rfl⟩
  have hexp : ∀ σ lam : ℝ, 0 < σ → lam ^ 2 = 2 * D * Real.log u * σ ^ 2 →
      -lam ^ 2 / (2 * σ ^ 2) = -(D * Real.log u) := fun σ lam hσ h1 => by
    rw [h1]
    field_simp
  have hsum : ∀ (a : ℝ), 0 ≤ a → (∑ j ∈ Finset.range n,
      a * (gridTime g (j + 1) - gridTime g j)) ≤ a * Real.log u := fun a ha => by
    rw [← Finset.mul_sum, hΔs]
    exact mul_le_mul_of_nonneg_left (hsΛ n) ha
  -- the martingale event of the field
  have hFdiag : ∀ j (ω : GridSpace (Site L) n Ωs), EdgeNode E u γ 𝔟 c ρ m g ω j →
      ∀ a : Site L, g.stepVarN γ j * ∑ y, ‖comparisonStep_lin
        (F Xν ((rootPath E γ ρ m g ω j).getD 0)) (gridX g γ j ω, gridTime g j) y a a‖ ^ 2 ≤
          C₂ * q ^ 3 * (gridTime g (j + 1) - gridTime g j) := by
    intro j ω hω a
    have h1 : ∑ y, ‖noiseM γ (F Xν ((rootPath E γ ρ m g ω j).getD 0))
        (gridX g γ j ω, gridTime g j) y a a‖ ^ 2 ≤
        C₂ * ((edgeDk E u γ ρ m g ω j).J 0 / (edgeDk E u γ ρ m g ω j).m) := by
      have h := (hdr j ω hω).2.1 a
      simp only [hF, hXν]
      exact h
    have h2 : ∀ y, ‖noiseM γ (F Xν ((rootPath E γ ρ m g ω j).getD 0))
        (gridX g γ j ω, gridTime g j) y a a‖ ^ 2 = remVar γ (gridTime g j) *
          ‖comparisonStep_lin (F Xν ((rootPath E γ ρ m g ω j).getD 0))
            (gridX g γ j ω, gridTime g j) y a a‖ ^ 2 := fun y => by
      rw [cleanForm_noise, norm_mul, mul_pow, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (hβ0 j)]
    rw [Finset.sum_congr rfl fun y _ => h2 y, ← Finset.mul_sum] at h1
    have h3 := h1.trans (mul_le_mul_of_nonneg_left (hbound j ω hω).1 hC₂.le)
    rw [hbq] at h3
    have hS : 0 ≤ ∑ y, ‖comparisonStep_lin (F Xν ((rootPath E γ ρ m g ω j).getD 0))
        (gridX g γ j ω, gridTime g j) y a a‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    refine (mul_le_mul_of_nonneg_right (stb_stepVar g hγ.le j).2 hS).trans ?_
    have h4 := mul_le_mul_of_nonneg_right h3 (hΔ0 j)
    exact le_trans (le_of_eq (by ring)) h4
  have hGm : ∀ j, MeasurableSet[gridPast j]
      {ω : GridSpace (Site L) n Ωs | EdgeNode E u γ 𝔟 c ρ m g ω j} := fun j =>
    cleanForm_node_meas E u γ 𝔟 c ρ m g j
  have hbν0 : ∀ j, 0 ≤ C₂ * q ^ 3 * (gridTime g (j + 1) - gridTime g j) := fun j =>
    mul_nonneg (mul_nonneg hC₂.le hq30.le) (hΔ0 j)
  have hbνs : ∑ j ∈ Finset.range n, C₂ * q ^ 3 * (gridTime g (j + 1) - gridTime g j) ≤
      sν ^ 2 := by
    rw [hsν2]
    exact hsum _ (mul_nonneg hC₂.le hq30.le)
  obtain ⟨Bν, hBν, hoffν⟩ := cleanForm_expand (l := L) P g E ρ m (γ := γ) (C₁ := C₁)
    (A := A₁ + 2) (DS := DS) (σ := sν) (lam := lν) hγ hγ1 hC₁ (by linarith) hDS.le h6V hmesh
    hTV hsν0 hlν0 (fun j => {ω | EdgeNode E u γ 𝔟 c ρ m g ω j}) hGm (F Xν) hFνmeas
    (fun j ω hω a b => by
      have h1 := hreg Xν hXνm j ω hω a b
      refine ⟨h1.1, fun q' hq' i hi => (h1.2 q' hq' i hi).trans ?_⟩
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hV1 (by linarith))
        hC₁0.le)
    (fun j => C₂ * q ^ 3 * (gridTime g (j + 1) - gridTime g j)) hbν0 hbνs
    (fun j ω hω => by
      refine cleanForm_diag_bracket _ (fun y a b hab => ?_) (hv0 j) (hFdiag j ω hω)
      have h := cleanForm_lin_diag E u γ m.im ρ ((rootPath E γ ρ m g ω j).getD 0)
        (gridX g γ j ω, gridTime g j) y a b hab
      simp only [hF, hXν]
      exact h)
  have hBνp : (gridMeasure P).real Bν ≤ pe := by
    rw [hpe, ← hexp sν lν hsν0 hlν2]
    exact hBν
  -- the martingale events of the inverse, one for each reference time
  have hKev : ∀ i : ℕ, ∃ (S W : Matrix (Site L) (Site L) ℝ)
      (Bad : Set (GridSpace (Site L) n Ωs)), Sᵀ = S ∧ Wᵀ = W ∧
      S * S = refU d0.Lap c₀ (min ((i : ℝ) + 1) (dExp * Real.log 𝔟)) ∧ S * W = offConst ∧
      (gridMeasure P).real Bad ≤ pe ∧
      ∀ ω ∉ Bad, ∀ k ≤ n, gridTime g k ≤ min ((i : ℝ) + 1) (dExp * Real.log 𝔟) →
        (∀ j < k, EdgeNode E u γ 𝔟 c ρ m g ω j) →
        (∀ j < k, F XK ((rootPath E γ ρ m g ω j).getD 0) (gridX g γ j ω, gridTime g j) =
            XK (edgeDk E u γ ρ m g ω j) ∧
          F XK ((rootPath E γ ρ m g ω j).getD 0) (gridX g γ (j + 1) ω, gridTime g (j + 1)) =
            XK (edgeDk E u γ ρ m g ω (j + 1))) →
        OpNormLe (W.map Complex.ofReal * (XK (edgeDk E u γ ρ m g ω k) -
          XK (edgeDk E u γ ρ m g ω 0) - ∑ j ∈ Finset.range k,
            ((gridTime g (j + 1) - gridTime g j : ℝ) : ℂ) •
              genM γ (F XK ((rootPath E γ ρ m g ω j).getD 0)) (gridX g γ j ω, gridTime g j)) *
          W.map Complex.ofReal) (lK + 2 * ((L : ℝ) ^ 2) ^ (-3 : ℝ)) := by
    intro i
    obtain ⟨r, hr⟩ : ∃ r : ℝ, r = min ((i : ℝ) + 1) (dExp * Real.log 𝔟) := ⟨_, rfl⟩
    have hr0 : 0 ≤ r := by
      rw [hr]
      exact le_min (by positivity) hs00
    obtain ⟨hUT, hUP, hUdet, hUge⟩ := cleanForm_refU (u := u) hu0 hγ hm hr0
    have hle : LoewnerLe offConst (refU d0.Lap c₀ r) := fun f => by
      refine le_trans ?_ (hUge f)
      rw [smul_mulVec, dotProduct_smul, smul_eq_mul]
      refine le_mul_of_one_le_left (stb_off_form f).1 ?_
      exact (one_le_inv₀ (mul_pos two_pos hc₀)).2 h2c₀
    have hU0 : LoewnerLe 0 (refU d0.Lap c₀ r) := fun f => by
      refine le_trans ?_ (hle f)
      rw [zero_mulVec, dotProduct_zero]
      exact (stb_off_form f).1
    obtain ⟨S, W, hST, hWT, hSS, hWW, hSW, -, hWP⟩ := offConst_sqrt hUT hU0 hUP hUdet
    have hW1 := cleanForm_W_entry hUT hUP hle hWT hWW
    obtain ⟨Φ, hΦ⟩ : ∃ Φ : (Site L → ℂ) → (Site L → ℝ) × ℝ → Matrix (Site L) (Site L) ℂ,
        Φ = fun ν₀ q' => W.map Complex.ofReal * F XK ν₀ q' * W.map Complex.ofReal := ⟨_, rfl⟩
    have hGKm : ∀ j, MeasurableSet[gridPast j] {ω : GridSpace (Site L) n Ωs |
        gridTime g j ≤ r ∧ EdgeNode E u γ 𝔟 c ρ m g ω j} := fun j => by
      by_cases h : gridTime g j ≤ r
      · simpa only [h, true_and] using hGm j
      · have e : {ω : GridSpace (Site L) n Ωs |
            gridTime g j ≤ r ∧ EdgeNode E u γ 𝔟 c ρ m g ω j} = ∅ := by
          ext ω
          simp [h]
        rw [e]
        exact @MeasurableSet.empty _ (gridPast j)
    have hΦmeas : ∀ (s : ℝ) (a b : Site L),
        Measurable fun x : (Site L → ℝ) × (Site L → ℂ) => Φ x.2 (x.1, s) a b := fun s a b => by
      simp only [hΦ, cleanForm_sand_apply]
      exact Finset.measurable_fun_sum _ fun d _ => measurable_const.mul
        (Finset.measurable_fun_sum _ fun e _ => measurable_const.mul (hFKmeas s e d))
    have hcap : ∀ j, ∀ ω ∈ {ω : GridSpace (Site L) n Ωs |
          gridTime g j ≤ r ∧ EdgeNode E u γ 𝔟 c ρ m g ω j}, ∀ a b,
        ContDiffOn ℝ 3 (fun q' => Φ ((rootPath E γ ρ m g ω j).getD 0) q' a b)
          {q' | ‖q'.1 - gridX g γ j ω‖ + |q'.2 - gridTime g j| <
            1 / C₁ * ((L : ℝ) ^ 2) ^ (-(A₁ + 2))} ∧
        ∀ q' ∈ {q' : (Site L → ℝ) × ℝ | ‖q'.1 - gridX g γ j ω‖ + |q'.2 - gridTime g j| <
            1 / C₁ * ((L : ℝ) ^ 2) ^ (-(A₁ + 2))}, ∀ i ∈ Finset.Icc 1 3,
          ‖iteratedFDeriv ℝ i (fun q' => Φ ((rootPath E γ ρ m g ω j).getD 0) q' a b) q'‖ ≤
            C₁ * ((L : ℝ) ^ 2) ^ (A₁ + 2) := by
      intro j ω hω a b
      have h1 := cleanForm_sand_caps (hopen (gridX g γ j ω, gridTime g j)
        (1 / C₁ * ((L : ℝ) ^ 2) ^ (-(A₁ + 2)))) hW1 (hreg XK hXKm j ω hω.2) a b
      simp only [hΦ]
      refine ⟨h1.1, fun q' hq' i hi => (h1.2 q' hq' i hi).trans (le_of_eq ?_)⟩
      rw [Real.rpow_add hV0, Real.rpow_two]
      ring
    have hbK0 : ∀ j, 0 ≤ C₂ * (q ^ 2 + q ^ 3 + (1 + Real.log u) / u) *
        (gridTime g (j + 1) - gridTime g j) := fun j =>
      mul_nonneg (mul_nonneg hC₂.le hrate0.le) (hΔ0 j)
    have hbKs : ∑ j ∈ Finset.range n, C₂ * (q ^ 2 + q ^ 3 + (1 + Real.log u) / u) *
        (gridTime g (j + 1) - gridTime g j) ≤ sK ^ 2 := by
      rw [hsK2]
      exact hsum _ (mul_nonneg hC₂.le hrate0.le)
    have hlin : ∀ j (ω : GridSpace (Site L) n Ωs), EdgeNode E u γ 𝔟 c ρ m g ω j → ∀ y,
        comparisonStep_lin (Φ ((rootPath E γ ρ m g ω j).getD 0))
          (gridX g γ j ω, gridTime g j) y =
        (W * (comparisonStep_lin (F XK ((rootPath E γ ρ m g ω j).getD 0))
          (gridX g γ j ω, gridTime g j) y).map Complex.re * W).map Complex.ofReal := by
      intro j ω hω y
      have h1 := cleanForm_sand_lin W (F := F XK ((rootPath E γ ρ m g ω j).getD 0))
        (p := (gridX g γ j ω, gridTime g j)) (fun a b =>
          ((hat XK hXKm j ω hω a b).comp (gridX g γ j ω) (contDiffAt_id.prodMk
            contDiffAt_const)).differentiableAt (by norm_num)) y
      have h2 : ((comparisonStep_lin (F XK ((rootPath E γ ρ m g ω j).getD 0))
          (gridX g γ j ω, gridTime g j) y).map Complex.re).map Complex.ofReal =
          comparisonStep_lin (F XK ((rootPath E γ ρ m g ω j).getD 0))
            (gridX g γ j ω, gridTime g j) y := by
        have h := (cleanForm_K_lin E u γ m.im ρ ((rootPath E γ ρ m g ω j).getD 0)
          (gridX g γ j ω, gridTime g j) y).1
        simp only [hF, hXK]
        exact h
      rw [stb_ofReal_mul, stb_ofReal_mul, h2]
      simp only [hΦ]
      exact h1
    have hbrK : ∀ j, ∀ ω ∈ {ω : GridSpace (Site L) n Ωs |
          gridTime g j ≤ r ∧ EdgeNode E u γ 𝔟 c ρ m g ω j},
        OpNormLe ((g.stepVarN γ j : ℂ) • ∑ y, (comparisonStep_lin
            (Φ ((rootPath E γ ρ m g ω j).getD 0)) (gridX g γ j ω, gridTime g j) y)ᴴ *
          comparisonStep_lin (Φ ((rootPath E γ ρ m g ω j).getD 0))
            (gridX g γ j ω, gridTime g j) y)
          (C₂ * (q ^ 2 + q ^ 3 + (1 + Real.log u) / u) * (gridTime g (j + 1) - gridTime g j)) ∧
        OpNormLe ((g.stepVarN γ j : ℂ) • ∑ y, comparisonStep_lin
            (Φ ((rootPath E γ ρ m g ω j).getD 0)) (gridX g γ j ω, gridTime g j) y *
          (comparisonStep_lin (Φ ((rootPath E γ ρ m g ω j).getD 0))
            (gridX g γ j ω, gridTime g j) y)ᴴ)
          (C₂ * (q ^ 2 + q ^ 3 + (1 + Real.log u) / u) *
            (gridTime g (j + 1) - gridTime g j)) := by
      intro j ω hω
      obtain ⟨hjr, hjn⟩ := hω
      obtain ⟨M, hM⟩ : ∃ M : Site L → Matrix (Site L) (Site L) ℝ,
          M = fun y => (comparisonStep_lin (F XK ((rootPath E γ ρ m g ω j).getD 0))
            (gridX g γ j ω, gridTime g j) y).map Complex.re := ⟨_, rfl⟩
      have hMT : ∀ y, (M y)ᵀ = M y := fun y => by
        have h := (cleanForm_K_lin E u γ m.im ρ ((rootPath E γ ρ m g ω j).getD 0)
          (gridX g γ j ω, gridTime g j) y).2
        simp only [hM, hF, hXK]
        exact h
      have hN : ∀ y, (noiseM γ (F XK ((rootPath E γ ρ m g ω j).getD 0))
          (gridX g γ j ω, gridTime g j) y).map Complex.re =
          Real.sqrt (remVar γ (gridTime g j)) • M y := fun y => by
        ext a b
        rw [Matrix.map_apply, cleanForm_noise, Matrix.smul_apply, smul_eq_mul]
        simp only [hM, Matrix.map_apply, Complex.re_ofReal_mul]
      have hdrK : LoewnerLe (∑ y, W * (noiseM γ (F XK ((rootPath E γ ρ m g ω j).getD 0))
            (gridX g γ j ω, gridTime g j) y).map Complex.re * W *
          (W * (noiseM γ (F XK ((rootPath E γ ρ m g ω j).getD 0))
            (gridX g γ j ω, gridTime g j) y).map Complex.re * W))
          ((C₂ * (((edgeDk E u γ ρ m g ω j).J 0 / (edgeDk E u γ ρ m g ω j).m) ^ (2 / 3 : ℝ) +
            (edgeDk E u γ ρ m g ω j).J 0 / (edgeDk E u γ ρ m g ω j).m +
              (1 + Real.log u) / u)) • offConst) := by
        have hWL : W * W = refL d0.Lap c₀ r := by rw [hWW, refL]
        have h := (hdr j ω hjn).2.2.2.2.2.2.2 r hjr W hWT hWL
        simp only [hF, hXK]
        exact h
      have e1 : ∑ y, W * (noiseM γ (F XK ((rootPath E γ ρ m g ω j).getD 0))
            (gridX g γ j ω, gridTime g j) y).map Complex.re * W *
          (W * (noiseM γ (F XK ((rootPath E γ ρ m g ω j).getD 0))
            (gridX g γ j ω, gridTime g j) y).map Complex.re * W) =
          remVar γ (gridTime g j) • ∑ y, W * M y * W * (W * M y * W) := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [hN y]
        simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, Real.mul_self_sqrt (hβ0 j)]
      rw [e1] at hdrK
      have hBT : ∀ y, (W * M y * W)ᵀ = W * M y * W := fun y => by
        rw [transpose_mul, transpose_mul, hWT, hMT, Matrix.mul_assoc]
      have hBP : ∀ y, W * M y * W * constProj = 0 := fun y => by
        rw [Matrix.mul_assoc, hWP, Matrix.mul_zero]
      have hsq0 : ∀ f : Site L → ℝ,
          0 ≤ f ⬝ᵥ ((∑ y, W * M y * W * (W * M y * W)) *ᵥ f) := fun f => by
        rw [sum_mulVec, dotProduct_sum]
        refine Finset.sum_nonneg fun y _ => ?_
        have h3 := stb_dot_conj (W * M y * W) 1 f
        rw [hBT, Matrix.mul_one, one_mulVec] at h3
        rw [h3]
        exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _
      have hrate : ((edgeDk E u γ ρ m g ω j).J 0 / (edgeDk E u γ ρ m g ω j).m) ^ (2 / 3 : ℝ) +
          (edgeDk E u γ ρ m g ω j).J 0 / (edgeDk E u γ ρ m g ω j).m + (1 + Real.log u) / u ≤
          q ^ 2 + q ^ 3 + (1 + Real.log u) / u := by
        refine add_le_add (add_le_add ?_ ?_) le_rfl
        · rw [← hb23]
          exact Real.rpow_le_rpow (hbound j ω hjn).2.1 (hbound j ω hjn).1 (by norm_num)
        · rw [← hbq]
          exact (hbound j ω hjn).1
      have hform : LoewnerLe (g.stepVarN γ j • ∑ y, W * M y * W * (W * M y * W))
          ((C₂ * (q ^ 2 + q ^ 3 + (1 + Real.log u) / u) *
            (gridTime g (j + 1) - gridTime g j)) • offConst) := by
        intro f
        have h1 := hdrK f
        rw [smul_mulVec, dotProduct_smul, smul_eq_mul, smul_mulVec, dotProduct_smul,
          smul_eq_mul] at h1
        rw [smul_mulVec, dotProduct_smul, smul_eq_mul, smul_mulVec, dotProduct_smul, smul_eq_mul]
        have hP := (stb_off_form f).1
        refine (mul_le_mul_of_nonneg_right (stb_stepVar g hγ.le j).2 (hsq0 f)).trans ?_
        have h2 := h1.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hrate hC₂.le) hP)
        have h3 := mul_le_mul_of_nonneg_right h2 (hΔ0 j)
        exact le_trans (le_of_eq (by ring)) (h3.trans (le_of_eq (by ring)))
      have hb := cleanForm_brackets hBT hBP (hv0 j) (hbK0 j) hform
      have e2 : ∀ y, comparisonStep_lin (Φ ((rootPath E γ ρ m g ω j).getD 0))
          (gridX g γ j ω, gridTime g j) y = (W * M y * W).map Complex.ofReal := fun y => by
        rw [hlin j ω hjn y, hM]
      simp only [e2]
      exact hb
    obtain ⟨Bad, hBad, hoff⟩ := cleanForm_expand (l := L) P g E ρ m (γ := γ) (C₁ := C₁)
      (A := A₁ + 2) (DS := DS) (σ := sK) (lam := lK) hγ hγ1 hC₁ (by linarith) hDS.le h6V hmesh
      hTV hsK0 hlK0 _ hGKm Φ hΦmeas hcap
      (fun j => C₂ * (q ^ 2 + q ^ 3 + (1 + Real.log u) / u) *
        (gridTime g (j + 1) - gridTime g j)) hbK0 hbKs hbrK
    have hBadp : (gridMeasure P).real Bad ≤ pe := by
      rw [hpe, ← hexp sK lK hsK0 hlK2]
      exact hBad
    rw [← hr]
    refine ⟨S, W, Bad, hST, hWT, hSS, hSW, hBadp, fun ω hω k hk hkr hgood hX => ?_⟩
    have h1 := (hoff ω hω).2 (fun j => W.map Complex.ofReal * XK (edgeDk E u γ ρ m g ω j) *
      W.map Complex.ofReal) k hk (fun j hj => ⟨(hsmono hj.le).trans hkr, hgood j hj⟩)
      (fun j hj => by
        simp only [hΦ]
        exact ⟨by rw [(hX j hj).1], by rw [(hX j hj).2]⟩)
    have h2 : ∀ j < k, genM γ (Φ ((rootPath E γ ρ m g ω j).getD 0))
        (gridX g γ j ω, gridTime g j) = W.map Complex.ofReal *
          genM γ (F XK ((rootPath E γ ρ m g ω j).getD 0)) (gridX g γ j ω, gridTime g j) *
          W.map Complex.ofReal := fun j hj => by
      simp only [hΦ]
      exact cleanForm_sand_gen W γ fun a b =>
        (hat XK hXKm j ω (hgood j hj) a b).of_le (by norm_num)
    rw [Finset.sum_congr rfl fun j hj => by rw [h2 j (Finset.mem_range.1 hj)]] at h1
    simpa only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul,
      Matrix.smul_mul] using h1
  choose S W Bad hST hWT hSS hSW hBadp hoff using hKev
  refine ⟨Bν ∪ ⋃ i ∈ Finset.range (⌊Real.log u⌋₊ + 1), Bad i, ?_, fun ω hω k hk hgood => ?_⟩
  · have hp0 : 0 ≤ pe := measureReal_nonneg.trans hBνp
    have h1 : (gridMeasure P).real
        (Bν ∪ ⋃ i ∈ Finset.range (⌊Real.log u⌋₊ + 1), Bad i) ≤
        ((⌊Real.log u⌋₊ : ℝ) + 2) * pe := by
      refine (measureReal_union_le _ _).trans ?_
      refine (add_le_add hBνp (measureReal_biUnion_finset_le _ _)).trans ?_
      refine (add_le_add le_rfl (Finset.sum_le_sum fun i _ => hBadp i)).trans (le_of_eq ?_)
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      push_cast
      ring
    have h2 : (⌊Real.log u⌋₊ : ℝ) + 2 ≤ 3 * u := by
      have := Nat.floor_le hΛ0
      linarith
    have hu1' : (1 : ℝ) ≤ u := by linarith
    have h3 : pe ≤ 3 * u ^ (-(DS + 2)) := by
      have h4 : 300 * C₁ ^ 4 * ((L : ℝ) ^ 2) ^ (-(DS + 1)) ≤ u ^ (-(DS + 2)) := by
        have h5 : ((L : ℝ) ^ 2) ^ (-(DS + 1)) ≤ u ^ ((64 : ℕ) * -(DS + 1) : ℝ) := by
          rw [Real.rpow_natCast_mul hu0.le]
          exact Real.rpow_le_rpow_of_nonpos (pow_pos hu0 _) hVu (by linarith)
        have h6 : 300 * C₁ ^ 4 ≤ u ^ (1 : ℝ) := by
          rw [Real.rpow_one]
          exact hK2.trans hKu
        refine (mul_le_mul h6 h5 (Real.rpow_nonneg hV0.le _)
          (Real.rpow_nonneg hu0.le _)).trans ?_
        rw [← Real.rpow_add hu0]
        refine Real.rpow_le_rpow_of_exponent_le hu1' ?_
        push_cast
        linarith
      have h7 : 2 * (L : ℝ) ^ 2 * Real.exp (-(D * Real.log u)) ≤ 2 * u ^ (-(DS + 2)) := by
        have h8 : Real.exp (-(D * Real.log u)) = u ^ (-D) := by
          rw [Real.rpow_def_of_pos hu0]
          ring_nf
        have h9 : u ^ (-(DS + 2)) = u ^ (2 * B₀ + 2) * u ^ (-D) := by
          rw [← Real.rpow_add hu0, hD]
          congr 1
          ring
        rw [h8, h9, mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hVB (Real.rpow_nonneg hu0.le _)) zero_le_two
      rw [hpe]
      linarith
    have h10 : u ^ (-(DS + 2)) * u ^ (2 : ℕ) = u ^ (-DS) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hu0]
      congr 1
      push_cast
      ring
    refine h1.trans ((mul_le_mul h2 h3 hp0 (by linarith)).trans ?_)
    rw [← h10]
    have h11 : 9 * u ≤ u ^ (2 : ℕ) := by
      rw [sq]
      exact mul_le_mul_of_nonneg_right (by linarith) hu0.le
    have h12 := mul_le_mul_of_nonneg_left h11 (Real.rpow_nonneg hu0.le (-(DS + 2)))
    exact le_trans (le_of_eq (by ring)) h12
  -- the deterministic comparison
  have hων : ω ∉ Bν := fun h' => hω (Set.mem_union_left _ h')
  have hωi : ∀ i < ⌊Real.log u⌋₊ + 1, ω ∉ Bad i := fun i hi h' =>
    hω (Set.mem_union_right _ (Set.mem_biUnion (Finset.mem_range.2 hi) h'))
  obtain ⟨hstep, hfield⟩ := hoffν ω hων
  -- node zero
  have hZ0 : gridX g γ 0 ω = 0 := (lateSteps_node0 g γ ω).1
  have hmar0 : comparisonNode_margin E u γ c m ((0 : Site L → ℝ), 0) (fun _ => m) :=
    edgeDefs_margin_zero hu0 hγ hγ1 hm
  have h00 : (rootPath E γ ρ m g ω 0).isSome = true ∧
      (rootPath E γ ρ m g ω 0).getD 0 = fun _ => m := by
    obtain ⟨-, hνp, hsome, -⟩ := hbranch u γ 𝔟 hu2 L E m h (0, 0) (fun _ => m) le_rfl hΛ0 hmar0
    have e : rootPath E γ ρ m g ω 0 = contStep E γ ρ (0, 0) (fun _ => m) := by
      simp only [rootPath, hZ0, hs0]
    rw [e]
    refine ⟨hsome (0, 0) ?_, hνp⟩
    simp only [Set.mem_ofPred_eq, sub_self, norm_zero, abs_zero, add_zero]
    have h1 : 0 < ((L : ℝ) ^ 2) ^ (-aρ) := Real.rpow_pos_of_pos hV0 _
    have h2 : 0 < ((L : ℝ) ^ 2) ^ (-18 : ℝ) := Real.rpow_pos_of_pos hV0 _
    have h3 : 0 < min (1 : ℝ) c := lt_min one_pos hc
    positivity
  have hsome : ∀ j ≤ k, (rootPath E γ ρ m g ω j).isSome = true := by
    intro j hj
    cases j with
    | zero => exact h00.1
    | succ i =>
      have hik : i < k := hj
      have hi := hgood i hik
      rw [cleanForm_path g ω i hi.1.1]
      refine (hcaps u γ 𝔟 hu3 L E m h (gridX g γ i ω, gridTime g i)
        ((rootPath E γ ρ m g ω i).getD 0) (hsb i).1 (hsΛ i) hi.1.2).1 _ ?_
      have h1 := hstep i (hik.trans_le hk)
      refine lt_of_lt_of_le ?_ hrad
      change ‖gridX g γ (i + 1) ω - gridX g γ i ω‖ +
        |gridTime g (i + 1) - gridTime g i| < _
      rwa [abs_of_nonneg (hΔ0 i)]
  have hself : ∀ j < k, (contStep E γ ρ (gridX g γ j ω, gridTime g j)
      ((rootPath E γ ρ m g ω j).getD 0)).getD 0 = (rootPath E γ ρ m g ω j).getD 0 :=
    fun j hj => (hbranch u γ 𝔟 hu2 L E m h (gridX g γ j ω, gridTime g j)
      ((rootPath E γ ρ m g ω j).getD 0) (hsb j).1 (hsΛ j) (hgood j hj).1.2).2.1
  have hX : ∀ X : RespData L → Matrix (Site L) (Site L) ℂ, ∀ j < k,
      F X ((rootPath E γ ρ m g ω j).getD 0) (gridX g γ j ω, gridTime g j) =
        X (edgeDk E u γ ρ m g ω j) ∧
      F X ((rootPath E γ ρ m g ω j).getD 0) (gridX g γ (j + 1) ω, gridTime g (j + 1)) =
        X (edgeDk E u γ ρ m g ω (j + 1)) := by
    intro X j hj
    constructor
    · simp only [hF, comparisonNode_fn, edgeDk, hself j hj]
    · simp only [hF, comparisonNode_fn, edgeDk]
      rw [← cleanForm_path g ω j (hgood j hj).1.1]
  -- the field
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = Cδ * (Real.log u ^ 2 * q) := ⟨_, rfl⟩
  have hδ0 : 0 ≤ δ := by rw [hδ]; exact mul_nonneg hCδ0.le (mul_nonneg (sq_nonneg _) hq0.le)
  have hδ8 : δ ≤ 1 / 8 := by
    have h1 := mul_le_mul_of_nonneg_right hKδ (mul_nonneg (sq_nonneg (Real.log u)) hq0.le)
    rw [hδ]
    linarith
  have h0ν : ∀ x, (edgeDk E u γ ρ m g ω 0).ν x = m / (m.im : ℂ) := fun x => by
    simp only [edgeDk, clData, h00.2]
  have hy : ∀ j < k, ∀ x, |(edgeDk E u γ ρ m g ω j).y x - 1| ≤ δ := by
    intro j hj x
    have h1 := hfield (fun i => Xν (edgeDk E u γ ρ m g ω i)) j (hj.le.trans hk)
      (fun i hi => hgood i (hi.trans hj)) (fun i hi => hX Xν i (hi.trans hj))
    have h2 := cleanForm_entry_le (add_nonneg hlν0 (mul_nonneg zero_le_two hV30)) h1 x
    have h3 : ‖∑ i ∈ Finset.range j, ((gridTime g (i + 1) - gridTime g i : ℝ) : ℂ) *
        genM γ (F Xν ((rootPath E γ ρ m g ω i).getD 0)) (gridX g γ i ω, gridTime g i) x x‖ ≤
        2 * (C₄ * Real.log u * q) * gridTime g j := by
      refine (norm_sum_le _ _).trans ?_
      rw [← hΔs j, Finset.mul_sum]
      refine Finset.sum_le_sum fun i hi => ?_
      have hik : i < k := (Finset.mem_range.1 hi).trans hj
      have h4 : ‖genM γ (F Xν ((rootPath E γ ρ m g ω i).getD 0))
          (gridX g γ i ω, gridTime g i) x x‖ ≤ 2 * supNorm (edgeDk E u γ ρ m g ω i).v := by
        have h := (hdr i ω (hgood i hik)).1 x
        simp only [hF, hXν]
        exact h
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hΔ0 i), mul_comm]
      refine mul_le_mul_of_nonneg_right (h4.trans ?_) (hΔ0 i)
      exact mul_le_mul_of_nonneg_left (hbound i ω (hgood i hik)).2.2 zero_le_two
    have hXd : ∀ d : RespData L, Xν d x x = d.ν x := fun d => by
      simp only [hXν, diagonal_apply_eq]
    simp only [Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, hXd, h0ν] at h2
    have h5 : |(edgeDk E u γ ρ m g ω j).y x - 1| ≤
        ‖(edgeDk E u γ ρ m g ω j).ν x - m / (m.im : ℂ)‖ := by
      have e : (edgeDk E u γ ρ m g ω j).y x - 1 =
          ((edgeDk E u γ ρ m g ω j).ν x - m / (m.im : ℂ)).im := by
        rw [Complex.sub_im, Complex.div_ofReal_im, div_self hY.ne', RespData.y]
      rw [e]
      exact Complex.abs_im_le_norm _
    have h6 := norm_le_norm_sub_add ((edgeDk E u γ ρ m g ω j).ν x - m / (m.im : ℂ))
      (∑ i ∈ Finset.range j, ((gridTime g (i + 1) - gridTime g i : ℝ) : ℂ) *
        genM γ (F Xν ((rootPath E γ ρ m g ω i).getD 0)) (gridX g γ i ω, gridTime g i) x x)
    have h7 : 2 * (C₄ * Real.log u * q) * gridTime g j ≤ 2 * C₄ * (Real.log u ^ 2 * q) := by
      have h8 := mul_le_mul_of_nonneg_left (hsΛ j)
        (show 0 ≤ 2 * (C₄ * Real.log u * q) from
          mul_nonneg zero_le_two (mul_nonneg (mul_nonneg hC₄.le hΛ0) hq0.le))
      exact h8.trans (le_of_eq (by ring))
    have h9 : lν ≤ Real.sqrt (2 * D * C₂) * (Real.log u ^ 2 * q) :=
      hlνq.trans (mul_le_mul_of_nonneg_left hΛqΛ (Real.sqrt_nonneg _))
    have h10 : 2 * ((L : ℝ) ^ 2) ^ (-3 : ℝ) ≤ 1 / c * (Real.log u ^ 2 * q) := by
      have e : 1 / c * (Real.log u ^ 2 * q) = Real.log u ^ 2 * q / c := by ring
      rw [e]
      linarith
    have e : δ = 2 * C₄ * (Real.log u ^ 2 * q) + Real.sqrt (2 * D * C₂) * (Real.log u ^ 2 * q) +
        1 / c * (Real.log u ^ 2 * q) := by
      rw [hδ, hCδ]
      ring
    linarith
  -- the reference time
  have hskΛ := hsΛ k
  obtain ⟨i, hi⟩ : ∃ i : ℕ, i = ⌊gridTime g k⌋₊ := ⟨_, rfl⟩
  have hiN : i < ⌊Real.log u⌋₊ + 1 := by
    rw [hi]
    exact Nat.lt_succ_of_le (Nat.floor_le_floor hskΛ)
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = min ((i : ℝ) + 1) (dExp * Real.log 𝔟) := ⟨_, rfl⟩
  have hkr : gridTime g k ≤ r := by
    rw [hr, hi]
    exact le_min (Nat.lt_floor_add_one _).le (hsT k)
  have hrk : r ≤ gridTime g k + 1 := by
    have h1 : (i : ℝ) ≤ gridTime g k := by
      rw [hi]
      exact Nat.floor_le (hsb k).1
    rw [hr]
    exact (min_le_left _ _).trans (by linarith)
  have hopK := hoff i ω (hωi i hiN) k hk (hr ▸ hkr) hgood (hX XK)
  have hSSr := hSS i
  rw [← hr] at hSSr
  -- the drift
  obtain ⟨e, he⟩ : ∃ e : ℝ, e = C₂ * (C₄ * Real.log u * q + q + (q ^ 2 + q ^ 3) +
      (1 + Real.log u) / u) := ⟨_, rfl⟩
  have he0 : 0 ≤ e := by
    rw [he]
    have h1 : 0 ≤ C₄ * Real.log u * q := mul_nonneg (mul_nonneg hC₄.le hΛ0) hq0.le
    have h2 := pow_pos hq0 2
    exact mul_nonneg hC₂.le (by linarith)
  obtain ⟨Γ, hΓ⟩ : ∃ Γ : ℕ → Matrix (Site L) (Site L) ℝ, Γ = fun j => offConst *
      diagonal (fun x => ((edgeDk E u γ ρ m g ω j).mass x)⁻¹) * offConst := ⟨_, rfl⟩
  have hUnn : ∀ s : ℝ, 0 ≤ s → LoewnerLe 0 (refU d0.Lap c₀ s) := fun s hs f => by
    have h1 := (cleanForm_refU (u := u) hu0 hγ hm hs).2.2.2 f
    refine le_trans ?_ h1
    rw [zero_mulVec, dotProduct_zero, smul_mulVec, dotProduct_smul, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.2 (mul_nonneg zero_le_two hc₀.le)) (stb_off_form f).1
  have hdrj : ∀ j < k,
      LoewnerLe (Γ j - e • refU d0.Lap c₀ (gridTime g j))
        ((genM γ (F XK ((rootPath E γ ρ m g ω j).getD 0))
          (gridX g γ j ω, gridTime g j)).map Complex.re) ∧
      LoewnerLe ((genM γ (F XK ((rootPath E γ ρ m g ω j).getD 0))
          (gridX g γ j ω, gridTime g j)).map Complex.re)
        (Γ j + e • refU d0.Lap c₀ (gridTime g j)) := by
    intro j hj
    have hjn := hgood j hj
    obtain ⟨h1, h2, h3⟩ := hbound j ω hjn
    have h4 := (hdr j ω hjn).2.2.2.2.2.1
    have h5 := (hdr j ω hjn).2.2.2.2.2.2.1
    obtain ⟨e', he'⟩ : ∃ e' : ℝ, e' = C₂ * (supNorm (edgeDk E u γ ρ m g ω j).v +
        Real.sqrt ((edgeDk E u γ ρ m g ω j).J 0 / (edgeDk E u γ ρ m g ω j).m) +
        (((edgeDk E u γ ρ m g ω j).J 0 / (edgeDk E u γ ρ m g ω j).m) ^ (2 / 3 : ℝ) +
          (edgeDk E u γ ρ m g ω j).J 0 / (edgeDk E u γ ρ m g ω j).m) +
        (1 + Real.log u) / u) := ⟨_, rfl⟩
    have hee : e' ≤ e := by
      rw [he, he']
      refine mul_le_mul_of_nonneg_left (add_le_add (add_le_add (add_le_add h3 ?_)
        (add_le_add ?_ ?_)) le_rfl) hC₂.le
      · exact (Real.sqrt_le_sqrt h1).trans hsqrt
      · rw [← hb23]
        exact Real.rpow_le_rpow h2 h1 (by norm_num)
      · rw [← hbq]
        exact h1
    have h6 : LoewnerLe (Γ j - e' • refU d0.Lap c₀ (gridTime g j))
        ((genM γ (F XK ((rootPath E γ ρ m g ω j).getD 0))
          (gridX g γ j ω, gridTime g j)).map Complex.re) := by
      rw [hΓ, he']
      simp only [hF, hXK]
      exact h4
    have h7 : LoewnerLe ((genM γ (F XK ((rootPath E γ ρ m g ω j).getD 0))
          (gridX g γ j ω, gridTime g j)).map Complex.re)
        (Γ j + e' • refU d0.Lap c₀ (gridTime g j)) := by
      rw [hΓ, he']
      simp only [hF, hXK]
      exact h5
    have h8 := stb_smul_mono (hUnn _ (hsb j).1) hee
    refine ⟨fun f => le_trans ?_ (h6 f), fun f => (h7 f).trans ?_⟩
    · have h9 := h8 f
      rw [sub_mulVec, dotProduct_sub, sub_mulVec, dotProduct_sub]
      linarith
    · have h9 := h8 f
      rw [add_mulVec, dotProduct_add, add_mulVec, dotProduct_add]
      linarith
  have hUr : LoewnerLe (refU d0.Lap c₀ r) ((6 : ℝ) • refU d0.Lap c₀ (gridTime g k)) := by
    have h1 := (edgeForm_ref hc hu0 h (hsb k).1 hkr).2.2
    have h2 : 2 * Real.exp (r - gridTime g k) ≤ 6 := by
      have h3 : Real.exp (r - gridTime g k) ≤ Real.exp 1 := Real.exp_le_exp.2 (by linarith)
      have := Real.exp_one_lt_three
      linarith
    exact fun f => (h1 f).trans (stb_smul_mono (hUnn _ (hsb k).1) h2 f)
  have hK0 : XK (edgeDk E u γ ρ m g ω 0) = (offConstInv d0.Lap).map Complex.ofReal := by
    have e0 : edgeDk E u γ ρ m g ω 0 = d0 := by
      simp only [edgeDk, hZ0, hs0, h00.2, d0]
    rw [e0, hXK]
  have hK00 : LoewnerLe 0 (offConstInv d0.Lap) := by
    have e0 : refU d0.Lap c₀ 0 = offConstInv d0.Lap := by
      rw [refU, Real.exp_zero, sub_self, mul_zero, zero_smul, add_zero]
    rw [← e0]
    exact hUnn 0 le_rfl
  have hmesh1 : g.mesh ≤ 1 := hmeshu.trans (inv_le_one_of_one_le₀ (by linarith))
  obtain ⟨τ, hτ⟩ : ∃ τ : ℝ, τ = lK + 2 * ((L : ℝ) ^ 2) ^ (-3 : ℝ) := ⟨_, rfl⟩
  have hτ0 : 0 ≤ τ := by rw [hτ]; exact add_nonneg hlK0 (mul_nonneg zero_le_two hV30)
  rw [← hτ] at hopK
  -- the constant
  have hη : 3 * δ + g.mesh + gridTime g k * e + 6 * τ ≤ t := by
    have h1 : t = C₃ * (Real.log u ^ 2 * q) := by
      change C₃ * Real.log u ^ 2 * b₀ ^ (1 / 3 : ℝ) = C₃ * (Real.log u ^ 2 * q)
      rw [← hq, mul_assoc]
    have h2 : g.mesh ≤ 1 / c * (Real.log u ^ 2 * q) := by
      have e1 : 1 / c * (Real.log u ^ 2 * q) = Real.log u ^ 2 * q / c := by ring
      have h3 : 0 ≤ q / c := div_nonneg hq0.le hc.le
      rw [e1]
      linarith
    have h3 : e ≤ C₂ * (C₄ + 3 + 1 / c) * (Real.log u * q) := by
      have h4 : (1 + Real.log u) / u ≤ 1 / c * (Real.log u * q) := by
        refine hwq.trans ?_
        have e1 : 1 / c * (Real.log u * q) = Real.log u * q / c := by ring
        rw [e1]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hq3 hΛ0) hc.le
      have h5 : q ≤ Real.log u * q := le_mul_of_one_le_left hq0.le hΛ1
      have h6 : C₄ * Real.log u * q + q + (q ^ 2 + q ^ 3) + (1 + Real.log u) / u ≤
          (C₄ + 3 + 1 / c) * (Real.log u * q) := by
        have e1 : (C₄ + 3 + 1 / c) * (Real.log u * q) = C₄ * Real.log u * q + Real.log u * q +
            (Real.log u * q + Real.log u * q) + 1 / c * (Real.log u * q) := by ring
        rw [e1]
        exact add_le_add (add_le_add (add_le_add le_rfl h5)
          (add_le_add (hq2.trans h5) (hq3.trans h5))) h4
      rw [he, mul_assoc C₂]
      exact mul_le_mul_of_nonneg_left h6 hC₂.le
    have h7 : gridTime g k * e ≤ C₂ * (C₄ + 3 + 1 / c) * (Real.log u ^ 2 * q) := by
      have h8 := mul_le_mul (hsΛ k) h3 he0 hΛ0
      exact h8.trans (le_of_eq (by ring))
    have h9 : 6 * τ ≤ 6 * Cl * (Real.log u ^ 2 * q) + 6 / c * (Real.log u ^ 2 * q) := by
      have h10 : lK ≤ Cl * (Real.log u ^ 2 * q) :=
        hlKq.trans (mul_le_mul_of_nonneg_left hΛqΛ hCl0)
      have h11 : 2 * ((L : ℝ) ^ 2) ^ (-3 : ℝ) ≤ 1 / c * (Real.log u ^ 2 * q) := by
        have e1 : 1 / c * (Real.log u ^ 2 * q) = Real.log u ^ 2 * q / c := by ring
        rw [e1]
        linarith
      have e1 : 6 * Cl * (Real.log u ^ 2 * q) + 6 / c * (Real.log u ^ 2 * q) =
          6 * (Cl * (Real.log u ^ 2 * q) + 1 / c * (Real.log u ^ 2 * q)) := by ring
      rw [e1, hτ]
      exact mul_le_mul_of_nonneg_left (add_le_add h10 h11) (by norm_num)
    have e2 : C₃ * (Real.log u ^ 2 * q) = 3 * δ + 1 / c * (Real.log u ^ 2 * q) +
        C₂ * (C₄ + 3 + 1 / c) * (Real.log u ^ 2 * q) +
        (6 * Cl * (Real.log u ^ 2 * q) + 6 / c * (Real.log u ^ 2 * q)) := by
      rw [hC₃, hδ]
      ring
    rw [h1, e2]
    exact add_le_add (add_le_add (add_le_add le_rfl h2) h7) h9
  -- the forms on the range of `Π₀`
  have hrootk : IsPositiveRoot (respHam (gridX g γ k ω)) E (remVar γ (gridTime g k))
      ((rootPath E γ ρ m g ω k).getD 0) := cleanForm_path_root g ω k (hsome k le_rfl)
  obtain ⟨hLT, hLP, hLdet, -, -⟩ := cleanForm_rootLap (u := u) hu0 hγ hY
    (p := (gridX g γ k ω, gridTime g k)) hrootk
  have hLk : (edgeDk E u γ ρ m g ω k).Lap = (clData E u γ m.im (gridX g γ k ω, gridTime g k)
      ((rootPath E γ ρ m g ω k).getD 0)).Lap := by simp only [edgeDk]
  rw [← hLk] at hLT hLP hLdet
  obtain ⟨hKP, -, -, hKT⟩ := stb_K hLT hLP hLdet
  obtain ⟨hUT, hUP, -, -⟩ := cleanForm_refU (u := u) hu0 hγ hm (hsb k).1
  have hcmp : ∀ f : Site L → ℝ, offConst *ᵥ f = f →
      |f ⬝ᵥ (offConstInv (edgeDk E u γ ρ m g ω k).Lap *ᵥ f) -
        f ⬝ᵥ (refU d0.Lap c₀ (gridTime g k) *ᵥ f)| ≤
          t * (f ⬝ᵥ (refU d0.Lap c₀ (gridTime g k) *ᵥ f)) := by
    intro f hf
    have hΓf : ∀ j < k, |f ⬝ᵥ (Γ j *ᵥ f) - Real.exp (gridTime g j) / c₀ * (f ⬝ᵥ f)| ≤
        3 * δ * (Real.exp (gridTime g j) / c₀) * (f ⬝ᵥ f) := by
      intro j hj
      have hκ : 0 < c₀ * Real.exp (-gridTime g j) := mul_pos hc₀ (Real.exp_pos _)
      have hmass : ∀ x, (edgeDk E u γ ρ m g ω j).mass x =
          c₀ * Real.exp (-gridTime g j) * (edgeDk E u γ ρ m g ω j).y x ^ 2 := fun x => by
        have h := cleanForm_mass (E := E) (γ := γ) hu0 hY (gridX g γ j ω, gridTime g j)
          ((rootPath E γ ρ m g ω j).getD 0) x
        rw [hce']
        exact h
      have h1 := cleanForm_massInv (edgeDk E u γ ρ m g ω j) hκ hδ8 (hy j hj) hmass f hf
      have e1 : (c₀ * Real.exp (-gridTime g j))⁻¹ = Real.exp (gridTime g j) / c₀ := by
        rw [mul_inv, Real.exp_neg, inv_inv, div_eq_inv_mul]
      rw [e1] at h1
      rw [hΓ]
      exact h1
    have h2 := cleanForm_Kcmp (k := k) (s := gridTime g) (L₀ := d0.Lap) (S := S i) (W := W i)
      (c₀ := c₀) (δ := δ) (μ := g.mesh) (e := e) (τ := τ) (r := r) hc₀ hs0 hΔ0 hΔm hmesh0
      hmesh1 hsmono (fun j => (hsb j).1) hδ0 he0 hτ0 hK00
      (fun j => XK (edgeDk E u γ ρ m g ω j))
      (fun j => genM γ (F XK ((rootPath E γ ρ m g ω j).getD 0)) (gridX g γ j ω, gridTime g j))
      Γ hK0 hdrj f hf hΓf (hST i) (hWT i) hSSr (hSW i) hUr hopK
    have e1 : (XK (edgeDk E u γ ρ m g ω k)).map Complex.re =
        offConstInv (edgeDk E u γ ρ m g ω k).Lap := by
      rw [hXK]
      ext a b
      simp
    rw [e1] at h2
    refine h2.trans (mul_le_mul_of_nonneg_right hη ?_)
    have h3 := hUnn _ (hsb k).1 f
    rwa [zero_mulVec, dotProduct_zero] at h3
  have hsm : ∀ a : ℝ, (a • refU d0.Lap c₀ (gridTime g k))ᵀ = a • refU d0.Lap c₀ (gridTime g k) ∧
      (a • refU d0.Lap c₀ (gridTime g k)) * constProj = 0 := fun a =>
    ⟨by rw [transpose_smul, hUT], by rw [Matrix.smul_mul, hUP, smul_zero]⟩
  refine ⟨cleanForm_loewner_off (hsm _).1 hKT (hsm _).2 hKP fun f hf => ?_,
    cleanForm_loewner_off hKT (hsm _).1 hKP (hsm _).2 fun f hf => ?_⟩
  · rw [smul_mulVec, dotProduct_smul, smul_eq_mul]
    linarith [(abs_le.1 (hcmp f hf)).1]
  · rw [smul_mulVec, dotProduct_smul, smul_eq_mul]
    linarith [(abs_le.1 (hcmp f hf)).2]

end AndersonEdge
