module

public import Anderson2D.Stage.PairTestsSum
public import Anderson2D.Stage.FixedShiftPath
public import Anderson2D.Stage.RowNode

/-!
# The start of the pair tests, the joins and one grid step

The three places of §14.9 where the pair line (14.18) [wa:pair] is not carried by a test. At the
first stage start `j ≥ 31Λ` it follows from the scalar bound (14.7) [wa:scalar] and the moment
`∫H₁^{40}D²` by interpolation. Across a join the ratios to the new allowance are at most `1/128`.
Over one grid step the state, its moments and the pair line change by numerical factors, including
the admission of the new rectangles.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Warm Anderson2D.CommonJump

noncomputable section

namespace Anderson2D.Stage

/-! ### A small change of state -/

section Near

variable {l : ℕ} [NeZero l]

/-- Two states one grid step apart, §14.9: positive solutions with equal `𝔪`, widths
`β' ≤ β ≤ (1 + η)β'`, and pencils that differ by a diagonal matrix with entries at most `η`. -/
structure Pair_Near (d d' : RespData l) (η : ℝ) : Prop where
  /-- The first state is a positive solution. -/
  root : RootState d
  /-- The second state is a positive solution. -/
  root' : RootState d'
  /-- The scale `𝔪` is constant. -/
  m_eq : d'.m = d.m
  /-- The width does not increase. -/
  β_le : d'.β ≤ d.β
  /-- The width changes by a factor at most `1 + η`. -/
  β_ge : d.β ≤ (1 + η) * d'.β
  /-- The pencils differ by a small diagonal matrix. -/
  rel : ∃ e : Site l → ℂ, d'.G⁻¹ = d.G⁻¹ + diagonal e ∧ ∀ x, ‖e x‖ ≤ η

/-- The sizes of a state against one scale `V`. -/
structure Pair_Size (d : RespData l) (V : ℝ) : Prop where
  /-- `V ≥ 1`. -/
  one : 1 ≤ V
  /-- The number of sites. -/
  card : (Fintype.card (Site l) : ℝ) ≤ V
  /-- The side. -/
  side : (l : ℝ) ≤ V
  /-- The scale `𝔪`. -/
  m_le : d.m ≤ V
  /-- The width. -/
  β_inv : d.β⁻¹ ≤ V

/-- The size of the inverse grid step that makes one step harmless: `2^{10+p}K³C₀V^{kp+20}` with
`K = e^p(C_M + 1)`. -/
def pair_small (p k : ℕ) (C₀ CM V : ℝ) : ℝ :=
  1024 * 2 ^ p * (Real.exp p * (CM + 1)) ^ 3 * C₀ * V ^ (k * p + 20)

/-- `ν = diag G` at a positive solution. -/
private theorem ps_diag {d : RespData l} (hd : RootState d) (x : Site l) : d.G x x = d.ν x := by
  obtain ⟨-, -, H, E, -, hν, hG⟩ := hd
  rw [hG, hν.2.1 x]

/-- A small diagonal change of the pencil in a submultiplicative weight `g ≥ 1`: if `g|G| ≤ P` and
`|sites|Pη ≤ 1/2`, then `g|G' − G| ≤ 2|sites|P²η`. -/
theorem pair_near_G {d d' : RespData l} {η : ℝ} (h : Pair_Near d d' η) {g : Site l → Site l → ℝ}
    (hg1 : ∀ x z, 1 ≤ g x z) (hgt : ∀ x a z, g x z ≤ g x a * g a z) {P : ℝ}
    (hP : ∀ x z, g x z * ‖d.G x z‖ ≤ P)
    (hη : Fintype.card (Site l) * P * η ≤ 1 / 2) (x z : Site l) :
    g x z * ‖d'.G x z - d.G x z‖ ≤ 2 * Fintype.card (Site l) * P ^ 2 * η := by
  obtain ⟨e, he, heη⟩ := h.rel
  have hη0 : 0 ≤ η := (norm_nonneg _).trans (heη x)
  have hP0 : 0 ≤ P := (mul_nonneg (zero_le_one.trans (hg1 x z)) (norm_nonneg _)).trans (hP x z)
  have hu := (fixed_pencil h.root).2.1
  have hu' := (fixed_pencil h.root').2.1
  have e1 : ∀ x z, d'.G x z - d.G x z = -∑ a, d.G x a * e a * d'.G a z := by
    intro x z
    have e2 : d.G * d'.G⁻¹ * d'.G = d.G := by
      rw [Matrix.mul_assoc, nonsing_inv_mul _ hu', Matrix.mul_one]
    rw [he, Matrix.mul_add, mul_nonsing_inv _ hu, Matrix.add_mul, Matrix.one_mul] at e2
    have e3 := congrFun (congrFun e2 x) z
    rw [Matrix.add_apply, Matrix.mul_apply] at e3
    simp only [mul_diagonal] at e3
    rw [← e3]; ring
  have hstep : ∀ N : ℝ, (∀ x z, g x z * ‖d'.G x z‖ ≤ N) → ∀ x z,
      g x z * ‖d'.G x z - d.G x z‖ ≤ Fintype.card (Site l) * P * η * N := by
    intro N hN x z
    have hg0 : ∀ x z, 0 ≤ g x z := fun x z => zero_le_one.trans (hg1 x z)
    rw [e1, norm_neg]
    calc g x z * ‖∑ a, d.G x a * e a * d'.G a z‖
        ≤ g x z * ∑ a, ‖d.G x a * e a * d'.G a z‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (hg0 x z)
      _ ≤ ∑ _a : Site l, P * η * N := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun a _ => ?_
          rw [norm_mul, norm_mul]
          calc g x z * (‖d.G x a‖ * ‖e a‖ * ‖d'.G a z‖)
              ≤ (g x a * g a z) * (‖d.G x a‖ * ‖e a‖ * ‖d'.G a z‖) :=
                mul_le_mul_of_nonneg_right (hgt x a z) (by positivity)
            _ = (g x a * ‖d.G x a‖) * ‖e a‖ * (g a z * ‖d'.G a z‖) := by ring
            _ ≤ P * η * N := mul_le_mul (mul_le_mul (hP x a) (heη a) (norm_nonneg _) hP0) (hN a z)
                (mul_nonneg (hg0 _ _) (norm_nonneg _)) (mul_nonneg hP0 hη0)
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  obtain ⟨⟨x₀, z₀⟩, -, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset (Site l × Site l))
    (fun q => g q.1 q.2 * ‖d'.G q.1 q.2‖) ⟨(x, z), Finset.mem_univ _⟩
  set N := g x₀ z₀ * ‖d'.G x₀ z₀‖ with hN
  have hN' : ∀ x z, g x z * ‖d'.G x z‖ ≤ N := fun x z => hmax (x, z) (Finset.mem_univ _)
  have hN0 : 0 ≤ N := mul_nonneg (zero_le_one.trans (hg1 _ _)) (norm_nonneg _)
  have h1 := hstep N hN' x₀ z₀
  have h2 : N ≤ P + Fintype.card (Site l) * P * η * N := by
    have h3 : ‖d'.G x₀ z₀‖ ≤ ‖d.G x₀ z₀‖ + ‖d'.G x₀ z₀ - d.G x₀ z₀‖ := by
      have := norm_add_le (d.G x₀ z₀) (d'.G x₀ z₀ - d.G x₀ z₀)
      rwa [add_sub_cancel] at this
    have h4 := mul_le_mul_of_nonneg_left h3 (zero_le_one.trans (hg1 x₀ z₀))
    rw [mul_add] at h4
    linarith [hP x₀ z₀]
  have h3 : N ≤ 2 * P := by
    have := mul_le_mul_of_nonneg_right hη hN0
    linarith
  refine (hstep N hN' x z).trans ?_
  calc Fintype.card (Site l) * P * η * N ≤ Fintype.card (Site l) * P * η * (2 * P) :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = _ := by ring

/-- `D_sC'D_s = C + β[√y](G' − G)[√y]` for `D_s = R/R'`. -/
theorem pair_near_freeze {d d' : RespData l} (hd : RootState d) (hd' : RootState d')
    (x z : Site l) :
    (ratioDiag d d' * d'.C * ratioDiag d d') x z = d.C x z +
      ((d.β * Real.sqrt (d.y x) * Real.sqrt (d.y z) : ℝ) : ℂ) * (d'.G x z - d.G x z) := by
  have hy := fun x => fixed_y_pos hd x
  have hy' := fun x => fixed_y_pos hd' x
  have hβ := hd.1
  have hβ' := hd'.1
  have e : Real.sqrt (d.β * d.y x) / Real.sqrt (d'.β * d'.y x) *
      (d'.β * Real.sqrt (d'.y x) * Real.sqrt (d'.y z)) *
      (Real.sqrt (d.β * d.y z) / Real.sqrt (d'.β * d'.y z)) =
      d.β * Real.sqrt (d.y x) * Real.sqrt (d.y z) := by
    rw [Real.sqrt_mul hβ.le, Real.sqrt_mul hβ.le, Real.sqrt_mul hβ'.le, Real.sqrt_mul hβ'.le]
    have h1 := Real.sqrt_pos.2 (hy' x)
    have h2 := Real.sqrt_pos.2 (hy' z)
    have h3 := Real.sqrt_pos.2 hβ'
    have h4 := Real.mul_self_sqrt hβ.le
    have h5 := Real.mul_self_sqrt hβ'.le
    have e1 : Real.sqrt d.β * Real.sqrt (d.y x) / (Real.sqrt d'.β * Real.sqrt (d'.y x)) *
        (d'.β * Real.sqrt (d'.y x) * Real.sqrt (d'.y z)) *
        (Real.sqrt d.β * Real.sqrt (d.y z) / (Real.sqrt d'.β * Real.sqrt (d'.y z))) =
        (Real.sqrt d.β * Real.sqrt d.β) * (d'.β / (Real.sqrt d'.β * Real.sqrt d'.β)) *
          Real.sqrt (d.y x) * Real.sqrt (d.y z) := by field_simp
    rw [e1, h4, h5, div_self hβ'.ne', mul_one]
  rw [ratioDiag, mul_diagonal, diagonal_mul]
  simp only [RespData.C, of_apply]
  have e2 := congrArg (fun t : ℝ => (t : ℂ)) e
  push_cast at e2 ⊢
  linear_combination d'.G x z * e2

/-- A matrix with small entries has a small mixed norm: `|X_ab| ≤ ε` gives
`‖X‖_mix ≤ εΣ1/c` when `Σ1/c ≥ 1`. -/
theorem pair_mix_entry {c : Site l → ℝ} (hc : ∀ a, 0 < c a) {X : Matrix (Site l) (Site l) ℂ}
    {ε S : ℝ} (hε : 0 ≤ ε) (hX : ∀ a b, ‖X a b‖ ≤ ε) (hS : ∑ a, 1 / c a ≤ S) (hS1 : 1 ≤ S) :
    MixLe c X (ε * S) := fun x => by
  have hx := pair_w_nonneg (4 / 3) hc x
  set u : Site l → ℂ := fun _ => 1 with hu
  have hu0 := pair_w_nonneg 4 hc u
  have hu4 : wNorm 4 c u ^ 4 ≤ S := by
    rw [pair_w_four_pow hc]
    simpa [hu] using hS
  have hu2 : wNorm 4 c u ^ 2 ≤ S := by
    refine le_of_pow_le_pow_left₀ two_ne_zero (by linarith) ?_
    have e : (wNorm 4 c u ^ 2) ^ 2 = wNorm 4 c u ^ 4 := by ring
    rw [e]
    nlinarith
  have h1 : ∑ a, ‖x a‖ ≤ wNorm 4 c u * wNorm (4 / 3) c x := by
    have := pair_holder hc u x
    simpa [hu] using this
  have h2 : ∀ a, ‖(X *ᵥ x) a‖ ≤ ε * (wNorm 4 c u * wNorm (4 / 3) c x) * ‖u a‖ := by
    intro a
    rw [hu, norm_one, mul_one]
    refine le_trans (norm_sum_le _ _) (le_trans ?_ (mul_le_mul_of_nonneg_left h1 hε))
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun b _ => by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hX a b) (norm_nonneg _)
  have h3 : wNorm 4 c (X *ᵥ x) ≤ ε * (wNorm 4 c u * wNorm (4 / 3) c x) * wNorm 4 c u := by
    have ht : 0 ≤ ε * (wNorm 4 c u * wNorm (4 / 3) c x) := by positivity
    have h4 := pair_w_smul (p := 4) (by norm_num) hc
      ((ε * (wNorm 4 c u * wNorm (4 / 3) c x) : ℝ) : ℂ) u
    rw [Complex.norm_real, Real.norm_of_nonneg ht] at h4
    rw [← h4]
    refine pair_w_mono (by norm_num) hc fun a => ?_
    rw [Pi.smul_apply, norm_smul, Complex.norm_real, Real.norm_of_nonneg ht]
    exact h2 a
  refine h3.trans ?_
  calc _ = ε * wNorm 4 c u ^ 2 * wNorm (4 / 3) c x := by ring
    _ ≤ _ := by gcongr

/-- The operator bound in the norm `‖·‖₂`. -/
private theorem ps_op {c : Site l → ℝ} (hc : ∀ a, 0 < c a) {A : Matrix (Site l) (Site l) ℂ}
    {t : ℝ} (ht : 0 ≤ t) (h : OpNormLe A t) (v : Site l → ℂ) :
    wNorm 2 c (A *ᵥ v) ≤ t * wNorm 2 c v := by
  have := pair_w_nonneg 2 hc v
  refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
  rw [mul_pow, pair_w_two_sq, pair_w_two_sq]
  exact h v

/-- A small change of `I − Q` keeps the inverse: `‖(I − Q)⁻¹‖ ≤ C₀`, `|Q' − Q| ≤ ε` entrywise and
`C₀ε|sites| ≤ 1/2` give `‖(I − Q')⁻¹‖ ≤ 2C₀`. -/
theorem pair_inv_step {Q Q' : Matrix (Site l) (Site l) ℂ} {C₀ ε : ℝ} (hC₀ : 0 < C₀)
    (hu : IsUnit (1 - Q).det) (h : OpNormLe (1 - Q)⁻¹ C₀) (hε : 0 ≤ ε)
    (hQ : ∀ a b, ‖Q' a b - Q a b‖ ≤ ε) (hs : C₀ * (ε * Fintype.card (Site l)) ≤ 1 / 2) :
    IsUnit (1 - Q').det ∧ OpNormLe (1 - Q')⁻¹ (2 * C₀) := by
  set c : Site l → ℝ := fun _ => 1 with hc'
  have hc : ∀ a, 0 < c a := fun _ => one_pos
  set n : ℝ := (Fintype.card (Site l) : ℝ) with hn
  have hn0 : 0 ≤ n := Nat.cast_nonneg _
  have hE : OpNormLe (Q' - Q) (ε * n) := fun v => by
    have h1 : ∀ a, ‖((Q' - Q) *ᵥ v) a‖ ^ 2 ≤ ε ^ 2 * n * ∑ b, ‖v b‖ ^ 2 := by
      intro a
      have h2 : ‖((Q' - Q) *ᵥ v) a‖ ≤ ∑ b, ε * ‖v b‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => by
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_right (hQ a b) (norm_nonneg _))
      have h3 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Site l => ε) fun b => ‖v b‖
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h3
      calc _ ≤ (∑ b, ε * ‖v b‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
        _ ≤ _ := h3.trans_eq (by rw [hn]; ring)
    calc _ ≤ ∑ _a : Site l, ε ^ 2 * n * ∑ b, ‖v b‖ ^ 2 := Finset.sum_le_sum fun a _ => h1 a
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hn]; ring
  have hlow : ∀ v : Site l → ℂ, wNorm 2 c v ≤ 2 * C₀ * wNorm 2 c ((1 - Q') *ᵥ v) := by
    intro v
    have h1 := ps_op hc hC₀.le h ((1 - Q) *ᵥ v)
    rw [mulVec_mulVec, nonsing_inv_mul _ hu, one_mulVec] at h1
    have h2 := ps_op hc (by positivity) hE v
    have e : (1 - Q) *ᵥ v = (1 - Q') *ᵥ v + (Q' - Q) *ᵥ v := by
      rw [← add_mulVec]; congr 1; abel
    have h3 := pair_w_add (p := 2) (by norm_num) hc ((1 - Q') *ᵥ v) ((Q' - Q) *ᵥ v)
    rw [← e] at h3
    have h4 := h1.trans (mul_le_mul_of_nonneg_left (h3.trans (add_le_add le_rfl h2)) hC₀.le)
    have h5 := mul_le_mul_of_nonneg_right hs (pair_w_nonneg 2 hc v)
    nlinarith
  have hdet : IsUnit (1 - Q').det := by
    refine isUnit_iff_ne_zero.mpr fun h0 => ?_
    obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    have h1 := hlow v
    rw [hv] at h1
    have h2 : wNorm 2 c (0 : Site l → ℂ) = 0 := pair_w_zero (by norm_num) c
    rw [h2, mul_zero] at h1
    have h3 := pair_w_two_sq c v
    rw [le_antisymm h1 (pair_w_nonneg 2 hc v)] at h3
    apply hv0
    funext a
    have h4 := (Finset.sum_eq_zero_iff_of_nonneg fun a _ => sq_nonneg ‖v a‖).1
      (h3.symm.trans (by norm_num)) a (Finset.mem_univ a)
    simpa using h4
  refine ⟨hdet, fun v => ?_⟩
  have h1 := hlow ((1 - Q')⁻¹ *ᵥ v)
  rw [mulVec_mulVec, mul_nonsing_inv _ hdet, one_mulVec] at h1
  rw [← pair_w_two_sq c, ← pair_w_two_sq c, ← mul_pow]
  exact pow_le_pow_left₀ (pair_w_nonneg 2 hc _) h1 2

/-! ### The moments and the pair line over one step -/

/-- The weight `exp((p/4)(δ₁ζρ_xz)^b)` in which the resolvents of two near states are compared. -/
def pair_gs_g (d : RespData l) (δ ζ b : ℝ) (p : ℕ) (x z : Site l) : ℝ :=
  Real.exp (p / 4 * (δ * ζ * d.rho x z) ^ b)

variable {d d' : RespData l} {δ ζ b : ℝ} {p k : ℕ}

private theorem ps_g_one (hδ : 0 ≤ δ) (hζ : 0 ≤ ζ) (x z : Site l) : 1 ≤ pair_gs_g d δ ζ b p x z :=
  Real.one_le_exp (mul_nonneg (by positivity)
    (Real.rpow_nonneg (mul_nonneg (mul_nonneg hδ hζ) (pair_rho_nonneg d x z)) _))

private theorem ps_g_tri (hδ : 0 ≤ δ) (hζ : 0 ≤ ζ) (hb : 0 ≤ b) (hb1 : b ≤ 1) (x a z : Site l) :
    pair_gs_g d δ ζ b p x z ≤ pair_gs_g d δ ζ b p x a * pair_gs_g d δ ζ b p a z := by
  unfold pair_gs_g
  rw [← Real.exp_add, ← mul_add]
  refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have h0 : 0 ≤ δ * ζ := mul_nonneg hδ hζ
  have h1 := pair_rho_nonneg d x a
  have h2 := pair_rho_nonneg d a z
  calc (δ * ζ * d.rho x z) ^ b ≤ (δ * ζ * d.rho x a + δ * ζ * d.rho a z) ^ b := by
        refine Real.rpow_le_rpow (mul_nonneg h0 (pair_rho_nonneg d x z)) ?_ hb
        rw [← mul_add]
        exact mul_le_mul_of_nonneg_left (pair_rho_triangle d x a z) h0
    _ ≤ _ := Real.rpow_add_le_add_rpow (by positivity) (by positivity) hb hb1

/-- `exp((δ₁ζr)^b) ≤ eH₁(r)`. -/
private theorem ps_exp_le (hδ : 0 ≤ δ) (hζ : 0 ≤ ζ) (hζ1 : ζ ≤ 1) (hb : 0 ≤ b) {r : ℝ}
    (hr : 0 ≤ r) : Real.exp ((δ * ζ * r) ^ b) ≤ Real.exp 1 * pair_H δ ζ b k r := by
  have hE := Real.exp_pos ((δ * ζ * r) ^ b)
  have he : 1 ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
  have hH := pair_one_le_H (ζ := ζ) (b := b) (k := k) hδ hr
  have h0 : 0 ≤ δ * r := mul_nonneg hδ hr
  have h1 : 0 ≤ δ * ζ * r := mul_nonneg (mul_nonneg hδ hζ) hr
  rcases le_total (δ * r) 1 with h | h
  · have h2 : δ * ζ * r ≤ 1 := by nlinarith
    calc Real.exp ((δ * ζ * r) ^ b) ≤ Real.exp 1 :=
          Real.exp_le_exp.2 (Real.rpow_le_one h1 h2 hb)
      _ ≤ _ := le_mul_of_one_le_right (by positivity) hH
  · have h2 : Real.exp ((δ * ζ * r) ^ b) ≤ pair_H δ ζ b k r := by
      unfold pair_H pair_W
      have := le_mul_of_one_le_left hE.le (one_le_pow₀ (n := k) h)
      linarith
    exact h2.trans (le_mul_of_one_le_left (by linarith) he)

private theorem ps_h (hd : RootState d) (hℓ : 24 ≤ 1 / Real.sqrt d.h) :
    0 < d.h ∧ d.h ≤ 1 / 576 := by
  have hh : 0 < d.h := div_pos hd.1 hd.2.1
  have h1 := Real.sqrt_pos.2 hh
  rw [le_div_iff₀ h1] at hℓ
  have h2 := Real.sq_sqrt hh.le
  exact ⟨hh, by nlinarith⟩

/-- The entries of `C` in the weight, from the moment. -/
private theorem ps_C (hd : RootState d) (hℓ : 24 ≤ 1 / Real.sqrt d.h)
    (hy : ∀ x, |d.y x - 1| ≤ 1 / 4) (hδ : 0 ≤ δ) (hζ : 0 ≤ ζ) (hζ1 : ζ ≤ 1) (hb : 0 ≤ b)
    {V CM : ℝ} (hV : Pair_Size d V) (hCM : 0 ≤ CM)
    (hmom : ∀ x, ∑ z, d.mass z * pair_H δ ζ b k (d.rho x z) ^ p * d.D x z ^ 2 ≤ CM)
    (x z : Site l) :
    pair_gs_g d δ ζ b p x z * ‖d.C x z‖ ≤ Real.exp p * (CM + 1) * V ^ 2 := by
  obtain ⟨hh, hh1⟩ := ps_h hd hℓ
  have hc := (pair_ward d hd).2.1
  have hm := hd.2.1
  have hV1 := hV.one
  have hc1 : ∀ a, d.mass a ≤ 1 := fun a => by
    have h1 := abs_le.1 (hy a)
    have h2 : d.y a ^ 2 ≤ 25 / 16 := by nlinarith
    unfold RespData.mass
    nlinarith [sq_nonneg (d.y a)]
  set H := pair_H δ ζ b k (d.rho x z) with hH
  have hr := pair_rho_nonneg d x z
  have hH1 : 1 ≤ H := pair_one_le_H hδ hr
  have h1 : d.mass z * H ^ p * d.D x z ^ 2 ≤ CM :=
    (Finset.single_le_sum (f := fun z => d.mass z * pair_H δ ζ b k (d.rho x z) ^ p * d.D x z ^ 2)
      (fun z _ => mul_nonneg (mul_nonneg (hc z).le (pow_nonneg (zero_le_one.trans
        (pair_one_le_H hδ (pair_rho_nonneg d x z))) _)) (sq_nonneg _))
      (Finset.mem_univ z)).trans (hmom x)
  have h2 : H ^ p * ‖d.C x z‖ ^ 4 ≤ V ^ 2 * CM := by
    have e : H ^ p * ‖d.C x z‖ ^ 4 =
        d.m ^ 2 * (d.mass x ^ 2 * d.mass z) * (d.mass z * H ^ p * d.D x z ^ 2) := by
      rw [show ‖d.C x z‖ ^ 4 = (‖d.C x z‖ ^ 2) ^ 2 by ring, pair_C_sq hd]; ring
    rw [e]
    have h3 : d.m ^ 2 * (d.mass x ^ 2 * d.mass z) ≤ V ^ 2 * 1 := by
      have h4 : d.mass x ^ 2 * d.mass z ≤ 1 :=
        (mul_le_mul (pow_le_one₀ (hc x).le (hc1 x)) (hc1 z) (hc z).le zero_le_one).trans_eq
          (one_mul 1)
      exact mul_le_mul (pow_le_pow_left₀ hm.le hV.m_le 2) h4
        (mul_nonneg (sq_nonneg _) (hc z).le) (sq_nonneg _)
    rw [mul_one] at h3
    exact mul_le_mul h3 h1 (mul_nonneg (mul_nonneg (hc z).le (by positivity)) (sq_nonneg _))
      (sq_nonneg _)
  have h3 : pair_gs_g d δ ζ b p x z ^ 4 ≤ Real.exp p * H ^ p := by
    have h4 := pow_le_pow_left₀ (Real.exp_pos _).le (ps_exp_le (k := k) hδ hζ hζ1 hb hr) p
    rw [mul_pow, ← Real.exp_natCast_mul, ← Real.exp_natCast_mul, mul_one] at h4
    refine le_trans (le_of_eq ?_) h4
    unfold pair_gs_g
    rw [← Real.exp_natCast_mul]
    congr 1; push_cast; ring
  have hK : 1 ≤ Real.exp p * (CM + 1) :=
    one_le_mul_of_one_le_of_one_le (Real.one_le_exp (Nat.cast_nonneg _)) (by linarith)
  have hK2 : 1 ≤ Real.exp p * (CM + 1) * V ^ 2 :=
    one_le_mul_of_one_le_of_one_le hK (one_le_pow₀ hV1)
  refine le_of_pow_le_pow_left₀ (n := 4) (by norm_num) (by linarith) ?_
  calc (pair_gs_g d δ ζ b p x z * ‖d.C x z‖) ^ 4
      = pair_gs_g d δ ζ b p x z ^ 4 * ‖d.C x z‖ ^ 4 := mul_pow _ _ _
    _ ≤ Real.exp p * H ^ p * ‖d.C x z‖ ^ 4 := mul_le_mul_of_nonneg_right h3 (by positivity)
    _ = Real.exp p * (H ^ p * ‖d.C x z‖ ^ 4) := by ring
    _ ≤ Real.exp p * (V ^ 2 * CM) := mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
    _ ≤ Real.exp p * (CM + 1) * V ^ 2 := by
        have : 0 ≤ Real.exp p * V ^ 2 := by positivity
        nlinarith
    _ ≤ _ := le_self_pow₀ hK2 (by norm_num)

/-- The entries of `G` in the weight. -/
private theorem ps_G (hd : RootState d) (hℓ : 24 ≤ 1 / Real.sqrt d.h)
    (hy : ∀ x, |d.y x - 1| ≤ 1 / 4) (hδ : 0 ≤ δ) (hζ : 0 ≤ ζ) (hζ1 : ζ ≤ 1) (hb : 0 ≤ b)
    {V CM : ℝ} (hV : Pair_Size d V) (hCM : 0 ≤ CM)
    (hmom : ∀ x, ∑ z, d.mass z * pair_H δ ζ b k (d.rho x z) ^ p * d.D x z ^ 2 ≤ CM)
    (x z : Site l) :
    pair_gs_g d δ ζ b p x z * ‖d.G x z‖ ≤ 2 * (Real.exp p * (CM + 1)) * V ^ 3 := by
  have h1 := ps_C hd hℓ hy hδ hζ hζ1 hb hV hCM hmom x z
  have hβ := hd.1
  have hg := zero_le_one.trans (ps_g_one (d := d) (b := b) (p := p) hδ hζ x z)
  have hs : ∀ a, 3 / 4 ≤ Real.sqrt (d.y a) := fun a => by
    have := abs_le.1 (hy a)
    exact Real.le_sqrt_of_sq_le (by norm_num; linarith)
  have h2 : ‖d.C x z‖ = d.β * (Real.sqrt (d.y x) * Real.sqrt (d.y z)) * ‖d.G x z‖ := by
    simp only [RespData.C, of_apply, norm_mul, Complex.norm_real]
    rw [Real.norm_of_nonneg hβ.le, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    ring
  have h3 : 1 / 2 ≤ Real.sqrt (d.y x) * Real.sqrt (d.y z) := by nlinarith [hs x, hs z]
  have h4 : ‖d.G x z‖ ≤ 2 * V * ‖d.C x z‖ := by
    have h5 : 1 ≤ V * d.β := by
      have := hV.β_inv
      rwa [inv_eq_one_div, div_le_iff₀ hβ] at this
    have h6 : 1 ≤ 2 * V * (d.β * (Real.sqrt (d.y x) * Real.sqrt (d.y z))) := by nlinarith
    rw [h2, ← mul_assoc]
    exact le_mul_of_one_le_left (norm_nonneg _) h6
  have hV0 : 0 ≤ V := zero_le_one.trans hV.one
  calc _ ≤ pair_gs_g d δ ζ b p x z * (2 * V * ‖d.C x z‖) := mul_le_mul_of_nonneg_left h4 hg
    _ = 2 * V * (pair_gs_g d δ ζ b p x z * ‖d.C x z‖) := by ring
    _ ≤ 2 * V * (Real.exp p * (CM + 1) * V ^ 2) := by gcongr
    _ = _ := by ring

/-- The error of the comparison. -/
def pair_gs_e (p k : ℕ) (C₀ CM V : ℝ) : ℝ :=
  1 / (128 * 2 ^ p * (Real.exp p * (CM + 1)) * C₀ * V ^ (k * p + 13))

/-- The change of `G` in the weight, for a step with `pair_small·η ≤ 1`. -/
private theorem ps_near {η C₀ : ℝ} (h : Pair_Near d d' η) (hℓ : 24 ≤ 1 / Real.sqrt d.h)
    (hy : ∀ x, |d.y x - 1| ≤ 1 / 4) (hδ : 0 ≤ δ) (hζ : 0 ≤ ζ) (hζ1 : ζ ≤ 1) (hb : 0 ≤ b)
    (hb1 : b ≤ 1) {V CM : ℝ} (hV : Pair_Size d V) (hCM : 0 ≤ CM) (hC₀ : 1 ≤ C₀)
    (hmom : ∀ x, ∑ z, d.mass z * pair_H δ ζ b k (d.rho x z) ^ p * d.D x z ^ 2 ≤ CM)
    (hη : pair_small p k C₀ CM V * η ≤ 1) (x z : Site l) :
    pair_gs_g d δ ζ b p x z * ‖d'.G x z - d.G x z‖ ≤ pair_gs_e p k C₀ CM V := by
  have hV1 := hV.one
  have hV0 : 0 < V := by linarith
  set K := Real.exp p * (CM + 1) with hK
  have hK1 : 1 ≤ K :=
    one_le_mul_of_one_le_of_one_le (Real.one_le_exp (Nat.cast_nonneg _)) (by linarith)
  have hη0 : 0 ≤ η := by
    obtain ⟨e, -, he⟩ := h.rel
    exact (norm_nonneg _).trans (he x)
  have h2p : (1 : ℝ) ≤ 2 ^ p := one_le_pow₀ (by norm_num)
  have hVp : (1 : ℝ) ≤ V ^ (k * p) := one_le_pow₀ hV1
  have hsm : 1024 * 2 ^ p * K ^ 3 * C₀ * (V ^ (k * p) * V ^ 20) * η ≤ 1 := by
    rw [← pow_add]; exact hη
  have hmain := pair_near_G h (ps_g_one (d := d) (b := b) (p := p) hδ hζ)
    (ps_g_tri hδ hζ hb hb1) (ps_G h.root hℓ hy hδ hζ hζ1 hb hV hCM hmom) ?_ x z
  · refine hmain.trans ?_
    rw [pair_gs_e, ← hK, le_div_iff₀ (by positivity), pow_add]
    calc 2 * (Fintype.card (Site l) : ℝ) * (2 * K * V ^ 3) ^ 2 * η *
          (128 * 2 ^ p * K * C₀ * (V ^ (k * p) * V ^ 13))
        ≤ 2 * V * (2 * K * V ^ 3) ^ 2 * η * (128 * 2 ^ p * K * C₀ * (V ^ (k * p) * V ^ 13)) := by
          have := hV.card
          gcongr
      _ = 1024 * 2 ^ p * K ^ 3 * C₀ * (V ^ (k * p) * V ^ 20) * η := by ring
      _ ≤ 1 := hsm
  · have h1 : (Fintype.card (Site l) : ℝ) * (2 * K * V ^ 3) * η ≤ V * (2 * K * V ^ 3) * η := by
      have := hV.card
      gcongr
    refine h1.trans ?_
    have h2 : V * (2 * K * V ^ 3) * η ≤
        1 / 512 * (1024 * 2 ^ p * K ^ 3 * C₀ * (V ^ (k * p) * V ^ 20) * η) := by
      have e : V * (2 * K * V ^ 3) * η = 2 * (1 * K * 1 * (1 * V ^ 4)) * η := by ring
      rw [e]
      have h3 : K ≤ K ^ 3 := le_self_pow₀ hK1 (by norm_num)
      have h4 : V ^ 4 ≤ V ^ 20 := pow_le_pow_right₀ hV1 (by norm_num)
      calc _ ≤ 2 * (2 ^ p * K ^ 3 * C₀ * (V ^ (k * p) * V ^ 20)) * η := by gcongr
        _ = _ := by ring
    linarith

/-- One grid step for the pair tests, §14.9: two near states, the first with `|y − 1| ≤ 1/4`,
`ℓ_s ≥ 24` and the moment `∫H₁^pD² ≤ C_M`, `p ≥ 4`, and a change `η` of the pencil below a power of
the size `V`. -/
structure Pair_Grid (d d' : RespData l) (η δ ζ b : ℝ) (p k : ℕ) (C₀ CM V : ℝ) : Prop where
  /-- The two states. -/
  near : Pair_Near d d' η
  /-- `ℓ_s ≥ 24`. -/
  ell : 24 ≤ 1 / Real.sqrt d.h
  /-- `|y − 1| ≤ 1/4`. -/
  y : ∀ x, |d.y x - 1| ≤ 1 / 4
  /-- `0 ≤ δ₁ ≤ 1`. -/
  δ_mem : 0 ≤ δ ∧ δ ≤ 1
  /-- `0 ≤ ζ ≤ 1`. -/
  ζ_mem : 0 ≤ ζ ∧ ζ ≤ 1
  /-- `0 ≤ b ≤ 1`. -/
  b_mem : 0 ≤ b ∧ b ≤ 1
  /-- `p ≥ 4`. -/
  p_ge : 4 ≤ p
  /-- The sizes. -/
  size : Pair_Size d V
  /-- `C_M ≥ 0`. -/
  CM_nonneg : 0 ≤ CM
  /-- `C₀ ≥ 1`. -/
  C₀_ge : 1 ≤ C₀
  /-- The fourth moment. -/
  moment : ∀ x, ∑ z, d.mass z * pair_H δ ζ b k (d.rho x z) ^ p * d.D x z ^ 2 ≤ CM
  /-- The step is short. -/
  small : pair_small p k C₀ CM V * η ≤ 1

variable {η C₀ CM V : ℝ}

/-- The consequences of the size of the step. -/
private theorem ps_e_facts (hV : 1 ≤ V) (hCM : 0 ≤ CM) (hC₀ : 1 ≤ C₀) :
    0 < pair_gs_e p k C₀ CM V ∧
      pair_gs_e p k C₀ CM V * (128 * 2 ^ p * (Real.exp p * (CM + 1)) * C₀ * V ^ (k * p + 13)) = 1 ∧
      1 ≤ Real.exp p * (CM + 1) ∧ pair_gs_e p k C₀ CM V ≤ 1 / 128 := by
  have hK1 : 1 ≤ Real.exp p * (CM + 1) :=
    one_le_mul_of_one_le_of_one_le (Real.one_le_exp (Nat.cast_nonneg _)) (by linarith)
  set K := Real.exp p * (CM + 1)
  have h2p : (1 : ℝ) ≤ 2 ^ p := one_le_pow₀ (by norm_num)
  have hVp : (1 : ℝ) ≤ V ^ (k * p + 13) := one_le_pow₀ hV
  have h1 : 1 ≤ 2 ^ p * K * C₀ * V ^ (k * p + 13) :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le h2p hK1) hC₀) hVp
  refine ⟨by unfold pair_gs_e; positivity, ?_, hK1, ?_⟩
  · unfold pair_gs_e
    exact one_div_mul_cancel (by positivity)
  · unfold pair_gs_e
    refine one_div_le_one_div_of_le (by norm_num) ?_
    nlinarith

variable (T : Pair_Grid d d' η δ ζ b p k C₀ CM V)

include T

private theorem Pair_Grid.ps_dG (x z : Site l) :
    pair_gs_g d δ ζ b p x z * ‖d'.G x z - d.G x z‖ ≤ pair_gs_e p k C₀ CM V :=
  ps_near T.near T.ell T.y T.δ_mem.1 T.ζ_mem.1 T.ζ_mem.2 T.b_mem.1 T.b_mem.2 T.size T.CM_nonneg
    T.C₀_ge T.moment T.small x z

private theorem Pair_Grid.ps_dG' (x z : Site l) :
    ‖d'.G x z - d.G x z‖ ≤ pair_gs_e p k C₀ CM V :=
  (le_mul_of_one_le_left (norm_nonneg _) (ps_g_one T.δ_mem.1 T.ζ_mem.1 x z)).trans (T.ps_dG x z)

/-- The field after the step. -/
theorem Pair_Grid.pair_y (x : Site l) : |d'.y x - d.y x| ≤ 1 / 128 ∧ |d'.y x - 1| ≤ 1 / 2 ∧
    d.y x ≤ 2 * d'.y x := by
  have h1 := T.ps_dG' x x
  rw [ps_diag T.near.root, ps_diag T.near.root'] at h1
  have h2 := (Complex.abs_im_le_norm _).trans (h1.trans
    (ps_e_facts T.size.one T.CM_nonneg T.C₀_ge).2.2.2)
  rw [Complex.sub_im] at h2
  have h3 := abs_le.1 h2
  have h4 := abs_le.1 (T.y x)
  change -(1 / 128) ≤ d'.y x - d.y x ∧ d'.y x - d.y x ≤ 1 / 128 at h3
  exact ⟨h2, abs_le.2 ⟨by linarith, by linarith⟩, by linarith⟩

omit T in
/-- The length scale after the step. -/
theorem Pair_Near.pair_h (h : Pair_Near d d' η) : 0 < d'.h ∧ d'.h ≤ d.h ∧
    d.h ≤ (1 + η) * d'.h := by
  have hm := h.root.2.1
  refine ⟨div_pos h.root'.1 h.root'.2.1, ?_, ?_⟩
  · unfold RespData.h
    rw [h.m_eq]
    exact div_le_div_of_nonneg_right h.β_le hm.le
  · unfold RespData.h
    rw [h.m_eq, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right h.β_ge hm.le

private theorem Pair_Grid.ps_eta : 0 ≤ η ∧ η ≤ 1 / 1024 := by
  have hη0 : 0 ≤ η := by
    obtain ⟨e, -, he⟩ := T.near.rel
    exact (norm_nonneg _).trans (he 0)
  have hK1 := (ps_e_facts (p := p) (k := k) T.size.one T.CM_nonneg T.C₀_ge).2.2.1
  have h1 : 1024 ≤ pair_small p k C₀ CM V := by
    unfold pair_small
    have h2p : (1 : ℝ) ≤ 2 ^ p := one_le_pow₀ (by norm_num)
    have h2 : 1 ≤ 2 ^ p * (Real.exp p * (CM + 1)) ^ 3 * C₀ * V ^ (k * p + 20) :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le h2p (one_le_pow₀ hK1)) T.C₀_ge) (one_le_pow₀ T.size.one)
    linarith
  refine ⟨hη0, ?_⟩
  rw [le_div_iff₀ (by norm_num)]
  have := mul_le_mul_of_nonneg_right h1 hη0
  linarith [T.small]

/-- The masses after the step. -/
theorem Pair_Grid.pair_mass (x : Site l) : d'.mass x ≤ 2 * d.mass x ∧ d.mass x ≤ 2 * d'.mass x := by
  obtain ⟨h1, h2, h3⟩ := T.near.pair_h
  obtain ⟨y1, y2, -⟩ := T.pair_y x
  obtain ⟨hη0, hη⟩ := T.ps_eta
  have y1 := abs_le.1 y1
  have y3 := abs_le.1 (T.y x)
  have hh := h1.trans_le h2
  unfold RespData.mass
  constructor
  · have h4 : d'.y x ^ 2 ≤ 2 * d.y x ^ 2 := by nlinarith
    calc _ ≤ d.h * (2 * d.y x ^ 2) := mul_le_mul h2 h4 (sq_nonneg _) hh.le
      _ = _ := by ring
  · have h4 : d.y x ^ 2 ≤ 3 / 2 * d'.y x ^ 2 := by nlinarith
    have h5 : d.h ≤ 4 / 3 * d'.h := h3.trans (by nlinarith)
    calc _ ≤ 4 / 3 * d'.h * (3 / 2 * d'.y x ^ 2) := mul_le_mul h5 h4 (sq_nonneg _) (by positivity)
      _ = _ := by ring

omit T [NeZero l] in
private theorem ps_dist [NeZero l] (x z : Site l) : (torusDist x z : ℝ) ≤ l := by
  have h : ∀ a b : ZMod l, cyclicDist a b ≤ l := fun a b =>
    (min_le_left _ _).trans (ZMod.val_lt _).le
  exact_mod_cast max_le (h x.1 z.1) (h x.2 z.2)

private theorem Pair_Grid.ps_rho (x z : Site l) : δ * d.rho x z ≤ V := by
  obtain ⟨hh, hh1⟩ := ps_h T.near.root T.ell
  have h1 : Real.sqrt d.h ≤ 1 := Real.sqrt_le_one.2 (by linarith)
  have h2 := ps_dist x z
  have h3 := pair_rho_nonneg d x z
  have h4 : d.rho x z ≤ l := by
    unfold RespData.rho
    calc _ ≤ (l : ℝ) * 1 := mul_le_mul h2 h1 (Real.sqrt_nonneg _) (Nat.cast_nonneg _)
      _ = _ := mul_one _
  calc δ * d.rho x z ≤ 1 * d.rho x z := mul_le_mul_of_nonneg_right T.δ_mem.2 h3
    _ ≤ V := by rw [one_mul]; exact h4.trans T.size.side

/-- The weight against its exponential. -/
private theorem Pair_Grid.ps_W (x z : Site l) :
    pair_W δ ζ b k (d.rho x z) ≤ V ^ k * Real.exp ((δ * ζ * d.rho x z) ^ b) ∧
      pair_H δ ζ b k (d.rho x z) ≤ 2 * V ^ k * Real.exp ((δ * ζ * d.rho x z) ^ b) := by
  have hr := pair_rho_nonneg d x z
  have h1 : pair_W δ ζ b k (d.rho x z) ≤ V ^ k * Real.exp ((δ * ζ * d.rho x z) ^ b) :=
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (mul_nonneg T.δ_mem.1 hr) (T.ps_rho x z) k)
      (Real.exp_pos _).le
  have h2 : 1 ≤ V ^ k * Real.exp ((δ * ζ * d.rho x z) ^ b) :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ T.size.one) (Real.one_le_exp
      (Real.rpow_nonneg (mul_nonneg (mul_nonneg T.δ_mem.1 T.ζ_mem.1) hr) _))
  refine ⟨h1, ?_⟩
  unfold pair_H
  linarith

/-- The weights decrease over the step. -/
theorem Pair_Grid.pair_W_step {ζ' : ℝ} (hζ' : 0 ≤ ζ') (hζζ : ζ' * Real.sqrt d'.h ≤
    ζ * Real.sqrt d.h) : (∀ x z, pair_W δ ζ' b k (d'.rho x z) ≤ pair_W δ ζ b k (d.rho x z)) ∧
      ∀ I J, pair_W δ ζ' b k (rhoPair d' I J) ≤ pair_W δ ζ b k (rhoPair d I J) := by
  obtain ⟨h1, h2, -⟩ := T.near.pair_h
  have hs := Real.sqrt_pos.2 (h1.trans_le h2)
  set q := Real.sqrt d'.h / Real.sqrt d.h with hq
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q ≤ 1 := (div_le_one hs).2 (Real.sqrt_le_sqrt h2)
  have e : Real.sqrt d'.h = q * Real.sqrt d.h := by rw [hq]; field_simp
  have hq2 : ζ' * q ≤ ζ := by
    rw [hq, ← mul_div_assoc, div_le_iff₀ hs]; exact hζζ
  have key : ∀ r, 0 ≤ r → pair_W δ ζ' b k (q * r) ≤ pair_W δ ζ b k r := fun r hr =>
    (pair_W_scale T.δ_mem.1 hζ' T.b_mem.1 hq0 hq2 hr).trans
      (mul_le_of_le_one_left (pair_W_nonneg T.δ_mem.1 hr) (pow_le_one₀ hq0 hq1))
  refine ⟨fun x z => ?_, fun I J => ?_⟩
  · have : d'.rho x z = q * d.rho x z := by unfold RespData.rho; rw [e]; ring
    rw [this]; exact key _ (pair_rho_nonneg d x z)
  · rw [pair_rhoPair_scale d d' hq0 e]; exact key _ (pair_rhoPair_nonneg d I J)

/-- The entries of the comparison term of `C`. -/
private theorem Pair_Grid.ps_F (x z : Site l) :
    pair_gs_g d δ ζ b p x z * ‖((d.β * Real.sqrt (d.y x) * Real.sqrt (d.y z) : ℝ) : ℂ) *
      (d'.G x z - d.G x z)‖ ≤ 2 * V * pair_gs_e p k C₀ CM V := by
  obtain ⟨hh, hh1⟩ := ps_h T.near.root T.ell
  have hm := T.near.root.2.1
  have hβ : d.β ≤ V := by
    have e : d.β = d.h * d.m := by unfold RespData.h; field_simp
    rw [e]; nlinarith [T.size.m_le]
  have hs : ∀ a, Real.sqrt (d.y a) ≤ 5 / 4 := fun a => by
    have := abs_le.1 (T.y a)
    exact Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num; linarith⟩
  have hβ0 := T.near.root.1
  have h1 : d.β * Real.sqrt (d.y x) * Real.sqrt (d.y z) ≤ 2 * V := by
    calc _ ≤ V * (5 / 4) * (5 / 4) := by
          have := hs x; have := hs z; have := T.size.one
          gcongr
      _ ≤ _ := by linarith [T.size.one]
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hg := zero_le_one.trans (ps_g_one (d := d) (b := b) (p := p) T.δ_mem.1 T.ζ_mem.1 x z)
  calc _ = d.β * Real.sqrt (d.y x) * Real.sqrt (d.y z) *
        (pair_gs_g d δ ζ b p x z * ‖d'.G x z - d.G x z‖) := by ring
    _ ≤ _ := mul_le_mul h1 (T.ps_dG x z) (mul_nonneg hg (norm_nonneg _))
        (by linarith [T.size.one])

/-- `D'_xz ≤ 8(D_xz + |F_xz|²/(𝔪c_xc_z))` with the comparison term `F` of `C`. -/
private theorem Pair_Grid.ps_D (x z : Site l) :
    d'.D x z ≤ 8 * (d.D x z + ‖((d.β * Real.sqrt (d.y x) * Real.sqrt (d.y z) : ℝ) : ℂ) *
      (d'.G x z - d.G x z)‖ ^ 2 / (d.m * d.mass x * d.mass z)) := by
  have hc := (pair_ward d T.near.root).2.1
  have hc' := (pair_ward d' T.near.root').2.1
  have hy := (pair_ward d T.near.root).1
  have hy' := (pair_ward d' T.near.root').1
  have hm := T.near.root.2.1
  have hβ := T.near.root.1
  have hβ' := T.near.root'.1
  set F := ((d.β * Real.sqrt (d.y x) * Real.sqrt (d.y z) : ℝ) : ℂ) * (d'.G x z - d.G x z) with hF
  have h1 := pair_near_freeze T.near.root T.near.root' x z
  rw [← hF, ratioDiag, mul_diagonal, diagonal_mul] at h1
  set t : Site l → ℝ := fun x => Real.sqrt (d.β * d.y x) / Real.sqrt (d'.β * d'.y x) with ht
  have h2 : t x * t z * ‖d'.C x z‖ = ‖d.C x z + F‖ := by
    have ht0 : ∀ a, 0 ≤ t a := fun a => by positivity
    rw [← h1, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (ht0 x), Real.norm_of_nonneg (ht0 z)]
    ring
  have h3 : ∀ a, d.mass a ≤ 2 * (t a ^ 2 * d'.mass a) := fun a => by
    have e : t a ^ 2 * d'.mass a = d.β / d.m * d.y a * d'.y a := by
      have h4 := hy a
      have h5 := hy' a
      rw [ht]
      simp only
      rw [div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      unfold RespData.mass RespData.h
      rw [T.near.m_eq]
      field_simp
    rw [e]
    have h6 := (T.pair_y a).2.2
    have h7 : 0 ≤ d.β / d.m * d.y a := by have := hy a; positivity
    calc d.mass a = d.β / d.m * d.y a * d.y a := by unfold RespData.mass RespData.h; ring
      _ ≤ d.β / d.m * d.y a * (2 * d'.y a) := mul_le_mul_of_nonneg_left h6 h7
      _ = _ := by ring
  have h4 : ‖d.C x z + F‖ ^ 2 ≤ 2 * (‖d.C x z‖ ^ 2 + ‖F‖ ^ 2) := by
    have h5 := norm_add_le (d.C x z) F
    nlinarith [norm_nonneg (d.C x z + F), sq_nonneg (‖d.C x z‖ - ‖F‖)]
  have hP := mul_pos (mul_pos hm (hc x)) (hc z)
  have h5 : d'.D x z * (d.m * d.mass x * d.mass z) ≤ 4 * ‖d.C x z + F‖ ^ 2 := by
    rw [← h2]
    have h6 : d.mass x * d.mass z ≤ 2 * (t x ^ 2 * d'.mass x) * (2 * (t z ^ 2 * d'.mass z)) :=
      mul_le_mul (h3 x) (h3 z) (hc z).le
        (mul_nonneg (by norm_num) (mul_nonneg (sq_nonneg _) (hc' x).le))
    have hc1 := hc' x
    have hc2 := hc' z
    unfold RespData.D
    rw [T.near.m_eq, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    calc ‖d'.C x z‖ ^ 2 * (d.m * d.mass x * d.mass z)
        = ‖d'.C x z‖ ^ 2 * d.m * (d.mass x * d.mass z) := by ring
      _ ≤ ‖d'.C x z‖ ^ 2 * d.m * (2 * (t x ^ 2 * d'.mass x) * (2 * (t z ^ 2 * d'.mass z))) :=
          mul_le_mul_of_nonneg_left h6 (by positivity)
      _ = _ := by ring
  have h6 : 8 * (d.D x z + ‖F‖ ^ 2 / (d.m * d.mass x * d.mass z)) =
      8 * (‖d.C x z‖ ^ 2 + ‖F‖ ^ 2) / (d.m * d.mass x * d.mass z) := by
    unfold RespData.D; ring
  rw [h6, le_div_iff₀ hP]
  linarith

/-- The inverse masses. -/
private theorem Pair_Grid.ps_mass_ge (x : Site l) : 1 ≤ 2 * V * (d.m * d.mass x) ∧
    1 / d.mass x ≤ 2 * V ^ 2 := by
  have hm := T.near.root.2.1
  have hβ := T.near.root.1
  have hc := (pair_ward d T.near.root).2.1 x
  have hV := T.size.one
  have h1 : 1 ≤ V * d.β := by
    have := T.size.β_inv
    rwa [inv_eq_one_div, div_le_iff₀ hβ] at this
  have h2 := abs_le.1 (T.y x)
  have e : d.m * d.mass x = d.β * d.y x ^ 2 := by
    unfold RespData.mass RespData.h; field_simp
  have h3 : 1 / 2 ≤ d.y x ^ 2 := by nlinarith
  have h4 : 1 ≤ 2 * V * (d.m * d.mass x) := by
    rw [e]
    calc (1 : ℝ) ≤ 2 * (V * d.β) * (1 / 2) := by linarith
      _ ≤ 2 * (V * d.β) * d.y x ^ 2 := mul_le_mul_of_nonneg_left h3 (by linarith)
      _ = _ := by ring
  refine ⟨h4, ?_⟩
  rw [div_le_iff₀ hc]
  calc (1 : ℝ) ≤ 2 * V * (d.m * d.mass x) := h4
    _ ≤ 2 * V * (V * d.mass x) := by
        have := T.size.m_le
        gcongr
    _ = _ := by ring

/-- The moments over one grid step: `∫H₁^pD² ≤ 256(C_M + 1)` at the next state. -/
theorem Pair_Grid.pair_moment_step {ζ' : ℝ} (hζ' : 0 ≤ ζ')
    (hζζ : ζ' * Real.sqrt d'.h ≤ ζ * Real.sqrt d.h) (x : Site l) :
    ∑ z, d'.mass z * pair_H δ ζ' b k (d'.rho x z) ^ p * d'.D x z ^ 2 ≤ 256 * (CM + 1) := by
  have hc := (pair_ward d T.near.root).2.1
  have hc' := (pair_ward d' T.near.root').2.1
  have hm := T.near.root.2.1
  have hV := T.size.one
  have hV0 : 0 < V := by linarith
  obtain ⟨he0, he1, hK, he2⟩ := ps_e_facts (p := p) (k := k) T.size.one T.CM_nonneg T.C₀_ge
  set e := pair_gs_e p k C₀ CM V with he
  set F : Site l → ℂ := fun z => ((d.β * Real.sqrt (d.y x) * Real.sqrt (d.y z) : ℝ) : ℂ) *
    (d'.G x z - d.G x z) with hF
  have hterm : ∀ z, d'.mass z * pair_H δ ζ' b k (d'.rho x z) ^ p * d'.D x z ^ 2 ≤
      256 * (d.mass z * pair_H δ ζ b k (d.rho x z) ^ p * d.D x z ^ 2 + 1 / V) := by
    intro z
    have hr := pair_rho_nonneg d x z
    set H := pair_H δ ζ b k (d.rho x z) with hH
    have hH1 : 1 ≤ H := pair_one_le_H T.δ_mem.1 hr
    have hH' : pair_H δ ζ' b k (d'.rho x z) ≤ H := by
      have := (T.pair_W_step hζ' hζζ).1 x z
      rw [hH]; unfold pair_H; linarith
    have hH'0 := zero_le_one.trans (pair_one_le_H (ζ := ζ') (b := b) (k := k) T.δ_mem.1
      (pair_rho_nonneg d' x z))
    have hD' := (pair_D_symm T.near.root' x z).2
    have hD := (pair_D_symm T.near.root x z).2
    set f := ‖F z‖ ^ 2 / (d.m * d.mass x * d.mass z) with hf
    have hcx := hc x
    have hcz := hc z
    have hf0 : 0 ≤ f := by positivity
    have h1 : d'.D x z ^ 2 ≤ 128 * (d.D x z ^ 2 + f ^ 2) := by
      have h2 := pow_le_pow_left₀ hD' (T.ps_D x z) 2
      refine h2.trans ?_
      nlinarith [sq_nonneg (d.D x z - f)]
    -- the comparison term
    have h2 : d.mass z * H ^ p * f ^ 2 ≤ 1 / V := by
      have h3 : H ^ p * ‖F z‖ ^ 4 ≤ (2 * V ^ k) ^ p * (2 * V * e) ^ 4 := by
        have h4 := pow_le_pow_left₀ (zero_le_one.trans hH1) (T.ps_W x z).2 p
        have h5 := pow_le_pow_left₀ (mul_nonneg (zero_le_one.trans
          (ps_g_one (d := d) (b := b) (p := p) T.δ_mem.1 T.ζ_mem.1 x z)) (norm_nonneg _))
          (T.ps_F x z) 4
        have h6 : pair_gs_g d δ ζ b p x z ^ 4 = Real.exp ((δ * ζ * d.rho x z) ^ b) ^ p := by
          unfold pair_gs_g
          rw [← Real.exp_natCast_mul, ← Real.exp_natCast_mul]
          congr 1; push_cast; ring
        rw [mul_pow, h6] at h5
        rw [mul_pow] at h4
        calc _ ≤ (2 * V ^ k) ^ p * Real.exp ((δ * ζ * d.rho x z) ^ b) ^ p * ‖F z‖ ^ 4 :=
              mul_le_mul_of_nonneg_right h4 (by positivity)
          _ = (2 * V ^ k) ^ p * (Real.exp ((δ * ζ * d.rho x z) ^ b) ^ p * ‖F z‖ ^ 4) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left h5 (by positivity)
      have e1 : d.mass z * H ^ p * f ^ 2 =
          H ^ p * ‖F z‖ ^ 4 * (1 / (d.m * d.mass x) ^ 2 * (1 / d.mass z)) := by
        rw [hf]; field_simp
      have h4 : 1 / (d.m * d.mass x) ^ 2 * (1 / d.mass z) ≤ (2 * V) ^ 2 * (2 * V ^ 2) := by
        refine mul_le_mul ?_ (T.ps_mass_ge z).2 (by positivity) (by positivity)
        have h5 := (T.ps_mass_ge x).1
        rw [div_le_iff₀ (by positivity), ← mul_pow]
        exact one_le_pow₀ h5
      rw [e1]
      calc _ ≤ (2 * V ^ k) ^ p * (2 * V * e) ^ 4 * ((2 * V) ^ 2 * (2 * V ^ 2)) :=
            mul_le_mul h3 h4 (by positivity) (by positivity)
        _ = 128 * 2 ^ p * V ^ (k * p + 8) * e ^ 3 * e := by
            rw [mul_pow, ← pow_mul, pow_add]; ring
        _ ≤ 128 * 2 ^ p * V ^ (k * p + 8) * 1 * e := by
            have : e ^ 3 ≤ 1 := pow_le_one₀ he0.le (by linarith)
            gcongr
        _ ≤ 1 / V := by
            rw [le_div_iff₀ hV0]
            calc 128 * 2 ^ p * V ^ (k * p + 8) * 1 * e * V
                = e * (128 * 2 ^ p * 1 * 1 * (V ^ (k * p + 8) * V)) := by ring
              _ ≤ e * (128 * 2 ^ p * (Real.exp p * (CM + 1)) * C₀ * V ^ (k * p + 13)) := by
                  have h6 : V ^ (k * p + 8) * V ≤ V ^ (k * p + 13) := by
                    rw [← pow_succ]
                    exact pow_le_pow_right₀ hV (by omega)
                  have := T.C₀_ge
                  gcongr
              _ = 1 := he1
    calc _ ≤ 2 * d.mass z * H ^ p * (128 * (d.D x z ^ 2 + f ^ 2)) := by
          have h3 := (T.pair_mass z).1
          have h4 := pow_le_pow_left₀ hH'0 hH' p
          have h5 := hc' z
          gcongr
      _ = 256 * (d.mass z * H ^ p * d.D x z ^ 2 + d.mass z * H ^ p * f ^ 2) := by ring
      _ ≤ _ := by gcongr
  calc _ ≤ ∑ z, 256 * (d.mass z * pair_H δ ζ b k (d.rho x z) ^ p * d.D x z ^ 2 + 1 / V) :=
        Finset.sum_le_sum fun z _ => hterm z
    _ = 256 * ((∑ z, d.mass z * pair_H δ ζ b k (d.rho x z) ^ p * d.D x z ^ 2) +
        Fintype.card (Site l) * (1 / V)) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
          nsmul_eq_mul]
    _ ≤ _ := by
        have h1 := T.moment x
        have h2 : (Fintype.card (Site l) : ℝ) * (1 / V) ≤ 1 := by
          rw [mul_one_div, div_le_one hV0]; exact T.size.card
        gcongr

/-- The inverse `𝒮` over one grid step: `‖𝒮'‖_{L²(c)} ≤ 2C₀`. -/
theorem Pair_Grid.pair_invBound (h : InvBound d C₀) : InvBound d' (2 * C₀) := by
  have hy := (pair_ward d T.near.root).1
  have hy' := (pair_ward d' T.near.root').1
  have hm := T.near.root.2.1
  have hβ := T.near.root.1
  have hβ' := T.near.root'.1
  have hV := T.size.one
  have hV0 : 0 < V := by linarith
  obtain ⟨hh, hh1⟩ := ps_h T.near.root T.ell
  obtain ⟨h1', -, -⟩ := T.near.pair_h
  obtain ⟨he0, he1, hK, he2⟩ := ps_e_facts (p := p) (k := k) T.size.one T.CM_nonneg T.C₀_ge
  obtain ⟨hη0, hη⟩ := T.ps_eta
  have hC0 : 0 < C₀ := by linarith [T.C₀_ge]
  obtain ⟨hu, hop⟩ := (invBound_iff_opNormLe d C₀ hh hy).1 h
  refine (invBound_iff_opNormLe d' (2 * C₀) h1' hy').2 ?_
  set K := Real.exp p * (CM + 1) with hKd
  set e := pair_gs_e p k C₀ CM V with he
  set P := 2 * K * V ^ 3 with hP
  have hP1 : 1 ≤ P := by
    have : 1 ≤ K * V ^ 3 := one_le_mul_of_one_le_of_one_le hK (one_le_pow₀ hV)
    rw [hP, mul_assoc]; linarith
  have hG : ∀ a b, ‖d.G a b‖ ≤ P := fun x z =>
    (le_mul_of_one_le_left (norm_nonneg _)
      (ps_g_one (b := b) (p := p) T.δ_mem.1 T.ζ_mem.1 x z)).trans
      (ps_G T.near.root T.ell T.y T.δ_mem.1 T.ζ_mem.1 T.ζ_mem.2 T.b_mem.1 T.size T.CM_nonneg
        T.moment x z)
  have hβV : d.β ≤ V := by
    have e : d.β = d.h * d.m := by unfold RespData.h; field_simp
    rw [e]; nlinarith [T.size.m_le]
  have hent : ∀ a b, ‖analyticQ d'.G d'.β a b - analyticQ d.G d.β a b‖ ≤
      4 * η * V * P ^ 2 + 3 * V * P * e := by
    intro a b
    have h2 := T.ps_dG' a b
    have h3 := hG a b
    have h4 : ‖d'.G a b‖ ≤ 2 * P := by
      have := norm_add_le (d.G a b) (d'.G a b - d.G a b)
      rw [add_sub_cancel] at this
      linarith
    have e2 : analyticQ d'.G d'.β a b - analyticQ d.G d.β a b =
        ((d'.β - d.β : ℝ) : ℂ) * d'.G a b ^ 2 +
          (d.β : ℂ) * ((d'.G a b - d.G a b) * (d'.G a b + d.G a b)) := by
      simp only [analyticQ, of_apply]; push_cast; ring
    rw [e2]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow, abs_sub_comm,
        abs_of_nonneg (sub_nonneg.2 T.near.β_le)]
      have h5 : d.β - d'.β ≤ η * V := by
        have := T.near.β_ge
        have := T.near.β_le
        nlinarith
      calc _ ≤ η * V * (2 * P) ^ 2 := by gcongr
        _ = _ := by ring
    · rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hβ.le]
      have h5 := (norm_add_le (d'.G a b) (d.G a b)).trans (add_le_add h4 h3)
      calc _ ≤ V * (e * (2 * P + P)) := by gcongr
        _ = _ := by ring
  refine pair_inv_step hC0 hu hop (by positivity) hent ?_
  have hsm := T.small
  unfold pair_small at hsm
  rw [← hKd] at hsm
  have h2p : (1 : ℝ) ≤ 2 ^ p := one_le_pow₀ (by norm_num)
  calc C₀ * ((4 * η * V * P ^ 2 + 3 * V * P * e) * (Fintype.card (Site l) : ℝ))
      ≤ C₀ * ((4 * η * V * P ^ 2 + 3 * V * P * e) * V) := by
        have := T.size.card
        gcongr
    _ = 1 / 64 * (1024 * 1 * (1 * K ^ 2) * C₀ * V ^ 8 * η) +
        3 / 64 * (e * (128 * 1 * K * C₀ * V ^ 5)) := by rw [hP]; ring
    _ ≤ 1 / 64 * (1024 * 2 ^ p * K ^ 3 * C₀ * V ^ (k * p + 20) * η) +
        3 / 64 * (e * (128 * 2 ^ p * K * C₀ * V ^ (k * p + 13))) := by
        have h3 : 1 * K ^ 2 ≤ K ^ 3 := by nlinarith [sq_nonneg K]
        have h4 : V ^ 8 ≤ V ^ (k * p + 20) := pow_le_pow_right₀ hV (by omega)
        have h5 : V ^ 5 ≤ V ^ (k * p + 13) := pow_le_pow_right₀ hV (by omega)
        gcongr
    _ ≤ 1 / 64 * 1 + 3 / 64 * 1 := by rw [he1]; gcongr
    _ ≤ 1 / 2 := by norm_num

/-- The pair line over one grid step, with the admission of the new rectangles, §14.9: (14.18)
[wa:pair] with the bound `A` gives (14.18) at the next state with the bound `6A`. -/
theorem Pair_Grid.pair_line_step {ζ' A : ℝ} (hζ' : 0 ≤ ζ')
    (hζζ : ζ' * Real.sqrt d'.h ≤ ζ * Real.sqrt d.h) (hA : 1 ≤ A)
    (h : PairLine d (pair_W δ ζ b k) A) : PairLine d' (pair_W δ ζ' b k) (6 * A) := by
  have hc := (pair_ward d T.near.root).2.1
  have hc' := (pair_ward d' T.near.root').2.1
  have hV := T.size.one
  have hV0 : 0 < V := by linarith
  obtain ⟨hh, hh1⟩ := ps_h T.near.root T.ell
  obtain ⟨h1', h2', h3'⟩ := T.near.pair_h
  obtain ⟨he0, he1, hK, he2⟩ := ps_e_facts (p := p) (k := k) T.size.one T.CM_nonneg T.C₀_ge
  obtain ⟨hη0, hη⟩ := T.ps_eta
  set e := pair_gs_e p k C₀ CM V with he
  set F : Matrix (Site l) (Site l) ℂ := of fun x z =>
    ((d.β * Real.sqrt (d.y x) * Real.sqrt (d.y z) : ℝ) : ℂ) * (d'.G x z - d.G x z) with hF
  have hfr : ratioDiag d d' * d'.C * ratioDiag d d' = d.C + F := by
    ext x z
    rw [pair_near_freeze T.near.root T.near.root', Matrix.add_apply]; rfl
  have hback : ∀ {X : Matrix (Site l) (Site l) ℂ} {t : ℝ}, 0 ≤ t →
      MixLe d.mass (ratioDiag d d' * X * ratioDiag d d') t → MixLe d'.mass X t := by
    intro X t ht hX
    refine (pair_freeze_mix T.near.root T.near.root' T.near.m_eq.symm X t).1
      (pair_mix_le hc hX (le_mul_of_one_le_left ht ?_))
    exact Real.one_le_sqrt.2 ((one_le_div T.near.root'.1).2 T.near.β_le)
  -- the comparison term
  have hS : ∑ a, 1 / d.mass a ≤ 2 * V ^ 3 := by
    calc _ ≤ ∑ _a : Site l, 2 * V ^ 2 := Finset.sum_le_sum fun a _ => (T.ps_mass_ge a).2
      _ = (Fintype.card (Site l) : ℝ) * (2 * V ^ 2) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ V * (2 * V ^ 2) := by have := T.size.card; gcongr
      _ = _ := by ring
  have hS1 : (1 : ℝ) ≤ 2 * V ^ 3 := by linarith [one_le_pow₀ (n := 3) hV]
  have hsize : V ^ k * (2 * V * e) * (2 * V ^ 3) ≤ 1 := by
    calc _ = e * (4 * 1 * 1 * 1 * V ^ (k + 4)) := by rw [pow_add]; ring
      _ ≤ e * (128 * 2 ^ p * (Real.exp p * (CM + 1)) * C₀ * V ^ (k * p + 13)) := by
          have h1 : V ^ (k + 4) ≤ V ^ (k * p + 13) := pow_le_pow_right₀ hV (by
            have := T.p_ge; nlinarith)
          have h2p : (1 : ℝ) ≤ 2 ^ p := one_le_pow₀ (by norm_num)
          have := T.C₀_ge
          gcongr
          norm_num
      _ = 1 := he1
  have hent : ∀ x z, pair_W δ ζ b k (d.rho x z) * ‖F z x‖ ≤ V ^ k * (2 * V * e) := by
    intro x z
    rw [pair_rho_comm d x z]
    have h1 := (T.ps_W z x).1
    have h2 := T.ps_F z x
    have hr := pair_rho_nonneg d z x
    have h0 : 0 ≤ (δ * ζ * d.rho z x) ^ b :=
      Real.rpow_nonneg (mul_nonneg (mul_nonneg T.δ_mem.1 T.ζ_mem.1) hr) _
    have h3 : Real.exp ((δ * ζ * d.rho z x) ^ b) ≤ pair_gs_g d δ ζ b p z x := by
      refine Real.exp_le_exp.2 (le_mul_of_one_le_left h0 ?_)
      have : (4 : ℝ) ≤ p := by exact_mod_cast T.p_ge
      linarith
    calc _ ≤ V ^ k * Real.exp ((δ * ζ * d.rho z x) ^ b) * ‖F z x‖ :=
          mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
      _ = V ^ k * (Real.exp ((δ * ζ * d.rho z x) ^ b) * ‖F z x‖) := by ring
      _ ≤ V ^ k * (pair_gs_g d δ ζ b p z x * ‖F z x‖) := by gcongr
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)
  have hA2 : 1 ≤ A ^ 2 := one_le_pow₀ hA
  have hA3 : 1 ≤ A ^ (2.2 : ℝ) := Real.one_le_rpow hA (by norm_num)
  have h6A : 36 * A ^ (2.2 : ℝ) ≤ (6 * A) ^ (2.2 : ℝ) := by
    rw [Real.mul_rpow (by norm_num) (by linarith)]
    refine mul_le_mul_of_nonneg_right ?_ (by linarith)
    calc (36 : ℝ) = 6 ^ (2 : ℝ) := by norm_num
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  constructor
  · refine hback (by positivity) ?_
    rw [hfr]
    have h1 : MixLe d.mass F (V ^ k * (2 * V * e) * (2 * V ^ 3)) := by
      refine pair_mix_entry hc (by positivity) (fun a b => ?_) hS hS1
      have h2 := (T.ps_F a b)
      refine ((le_mul_of_one_le_left (norm_nonneg _) (ps_g_one T.δ_mem.1 T.ζ_mem.1 a b)).trans
        h2).trans (le_mul_of_one_le_left (by positivity) (one_le_pow₀ hV))
    refine pair_mix_le hc (pair_mix_add hc h.1 (pair_mix_le hc h1 hsize)) ?_
    nlinarith
  · intro x₀ y₀ a b' a' b'' h1 h2 h3 h4
    have hratio : 1 / Real.sqrt d'.h ≤ (3 / 2) / Real.sqrt d.h := by
      have hs' := Real.sqrt_pos.2 h1'
      have hs := Real.sqrt_pos.2 hh
      rw [div_le_div_iff₀ hs' hs, one_mul]
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      rw [mul_pow, Real.sq_sqrt h1'.le]
      nlinarith
    have hI : Pair_Rect d (3 / 2) (rect x₀ a b') :=
      ⟨x₀, a, b', h1.trans hratio, h2.trans hratio, rfl⟩
    have hJ : Pair_Rect d (3 / 2) (rect y₀ a' b'') :=
      ⟨y₀, a', b'', h3.trans hratio, h4.trans hratio, rfl⟩
    set I := rect x₀ a b'
    set J := rect y₀ a' b''
    obtain ⟨Ip, hIp, hIc⟩ := pair_rect_split hI le_rfl T.ell
    obtain ⟨Jp, hJp, hJc⟩ := pair_rect_split hJ le_rfl T.ell
    set w := pair_W δ ζ' b k (rhoPair d' I J) with hw
    have hw0 : 0 ≤ w := pair_W_nonneg T.δ_mem.1 (pair_rhoPair_nonneg d' I J)
    refine hback (by positivity) ?_
    rw [Matrix.mul_smul, Matrix.smul_mul, ← pair_freeze_restr, hfr, ← Matrix.smul_mul,
      ← Matrix.mul_smul]
    refine pair_mix_le hc (pair_mix_cover hc hIc hJc (t := 2 * A ^ (2.2 : ℝ)) fun i j => ?_) ?_
    · by_cases hE : (Ip i).Nonempty ∧ (Jp j).Nonempty
      · have h5 : w ≤ pair_W δ ζ b k (rhoPair d (Ip i) (Jp j)) :=
          ((T.pair_W_step hζ' hζζ).2 I J).trans (pair_W_mono T.δ_mem.1 T.ζ_mem.1 T.b_mem.1
            (pair_rhoPair_nonneg d I J) (pair_rhoPair_anti d (hIp i).2 (hJp j).2 hE.1 hE.2))
        rw [Matrix.mul_smul, Matrix.smul_mul]
        refine pair_mix_weight hc hw0 h5 ?_
        rw [Matrix.mul_add, Matrix.add_mul, smul_add]
        obtain ⟨u, a₁, b₁, i1, i2, e1⟩ := (hIp i).1
        obtain ⟨v, a₂, b₂, i3, i4, e2⟩ := (hJp j).1
        have h6 := h.2 u v a₁ b₁ a₂ b₂ i1 i2 i3 i4
        rw [← e1, ← e2] at h6
        have h7 : MixLe d.mass (((pair_W δ ζ b k (rhoPair d (Ip i) (Jp j)) : ℝ) : ℂ) •
            (restr (Jp j) * F * restr (Ip i))) (V ^ k * (2 * V * e) * (2 * V ^ 3)) := by
          refine pair_mix_entry hc (by positivity) (fun z x => ?_) hS hS1
          rw [Matrix.smul_apply, norm_smul, Complex.norm_real, Real.norm_of_nonneg
            (pair_W_nonneg T.δ_mem.1 (pair_rhoPair_nonneg d _ _))]
          have e3 : (restr (Jp j) * F * restr (Ip i)) z x =
              if z ∈ Jp j ∧ x ∈ Ip i then F z x else 0 := by
            rw [restr, restr, mul_diagonal, diagonal_mul]
            by_cases h8 : z ∈ Jp j <;> by_cases h9 : x ∈ Ip i <;> simp [h8, h9]
          rw [e3]
          split_ifs with h8
          · exact (mul_le_mul_of_nonneg_right (pair_W_mono T.δ_mem.1 T.ζ_mem.1 T.b_mem.1
              (pair_rhoPair_nonneg d _ _) (pair_rhoPair_le d h8.2 h8.1)) (norm_nonneg _)).trans
              (hent x z)
          · rw [norm_zero, mul_zero]; positivity
        refine pair_mix_le hc (pair_mix_add hc h6 (pair_mix_le hc h7 hsize)) ?_
        linarith
      · have h5 : restr (Jp j) * ((w : ℂ) • (d.C + F)) * restr (Ip i) = 0 := by
          rcases not_and_or.1 hE with h6 | h6
          · rw [Finset.not_nonempty_iff_eq_empty.1 h6, pair_restr_empty, Matrix.mul_zero]
          · rw [Finset.not_nonempty_iff_eq_empty.1 h6, pair_restr_empty, Matrix.zero_mul,
              Matrix.zero_mul]
        rw [h5]
        exact pair_mix_zero hc (by positivity)
    · refine le_trans (le_of_eq ?_) (le_trans (mul_le_mul_of_nonneg_right
        (by norm_num : (32 : ℝ) ≤ 36) (by linarith)) h6A)
      simp only [Fintype.card_prod, Fintype.card_bool]
      push_cast; ring

omit T

/-- §14.9: a state of a window stays a state over one grid step, with the bounds
`(2C₀, 256(C_M + 1), 6A)` in place of `(C₀, C_M, A)`. The sizes at the next state are premises. -/
theorem Pair_Grid.pair_state_step {a M A ζ' : ℝ} (T : Pair_Grid d d' η δ ζ b 5 k C₀ CM V)
    (h : Pair_State d C₀ a M δ ζ b k CM A) (hζ' : 0 ≤ ζ')
    (hζζ : ζ' * Real.sqrt d'.h ≤ ζ * Real.sqrt d.h) (hsize : PolySize d' M a)
    (hℓ : 1 / Real.sqrt d'.h ≤ l) :
    Pair_State d' (2 * C₀) a M δ ζ' b k (256 * (CM + 1)) (6 * A) := by
  have hA := h.A_ge
  obtain ⟨h1, h2, -⟩ := T.near.pair_h
  have hy := fun x => abs_le.1 (T.pair_y x).2.1
  exact ⟨T.near.root', T.pair_invBound h.inv, h.M_gt, hsize, fun x => by linarith [(hy x).1],
    fun x => by linarith [(hy x).2], T.ell.trans (one_div_le_one_div_of_le (Real.sqrt_pos.2 h1)
      (Real.sqrt_le_sqrt h2)), hℓ, T.pair_moment_step hζ' hζζ, T.pair_line_step hζ' hζζ hA h.line,
    by linarith⟩

/-- The sizes of a positive solution with `1/2 ≤ y ≤ 3/2` from those of `𝔪` and `h = β/𝔪`. -/
theorem pair_polySize {M a : ℝ} (hd : RootState d) (hy : ∀ x, 1 / 2 ≤ d.y x ∧ d.y x ≤ 3 / 2)
    (hcard : (Fintype.card (Site l) : ℝ) ≤ M ^ a) (hm : M ^ (-a) ≤ d.m ∧ d.m ≤ M ^ a)
    (hh : M ^ (-a) ≤ d.h / 4 ∧ 9 / 4 * d.h ≤ M ^ a) : PolySize d M a := by
  have h0 : 0 < d.h := div_pos hd.1 hd.2.1
  refine ⟨hcard, fun x => ⟨hh.1.trans ?_, le_trans ?_ hh.2⟩, hm⟩ <;> unfold RespData.mass <;>
    obtain ⟨h1, h2⟩ := hy x
  · have : 1 / 4 ≤ d.y x ^ 2 := by nlinarith
    nlinarith
  · have : d.y x ^ 2 ≤ 9 / 4 := by nlinarith
    nlinarith

end Near

/-! ### The first stage start -/

section First

variable {l : ℕ} [NeZero l]

/-- The column bound of the start of the pair test, §14.9: with `∫H₁^{40}D² ≤ Q`,
`w₁(ρ_IJ)^{10}‖1_JC1_I‖_mix ≤ 2(Q + 1)√K` for rectangles of mass at most `9/4`. -/
theorem pair_first_column {d : RespData l} (hd : RootState d) {δ ζ b Q : ℝ} {k : ℕ} (hδ : 0 ≤ δ)
    (hζ : 0 ≤ ζ) (hb : 0 ≤ b)
    (hQ : ∀ x, ∑ z, d.mass z * pair_H δ ζ b k (d.rho x z) ^ 40 * d.D x z ^ 2 ≤ Q)
    {I J : Finset (Site l)} (hI : ∑ x ∈ I, d.mass x ≤ 9 / 4) (x : Site l → ℂ) :
    pair_W δ ζ b k (rhoPair d I J) ^ 10 *
      wNorm 4 d.mass ((restr J * d.C * restr I) *ᵥ x) ≤
        2 * (Q + 1) * Real.sqrt d.m * wNorm (4 / 3) d.mass x := by
  classical
  obtain ⟨-, hc, hsym, -⟩ := pair_ward d hd
  have hm := hd.2.1
  set w := pair_W δ ζ b k (rhoPair d I J) with hw
  have hw0 : 0 ≤ w := pair_W_nonneg hδ (pair_rhoPair_nonneg d I J)
  have hQ0 : 0 ≤ Q := (Finset.sum_nonneg fun z _ => mul_nonneg (mul_nonneg (hc z).le (pow_nonneg
    (zero_le_one.trans (pair_one_le_H hδ (pair_rho_nonneg d 0 z))) _)) (sq_nonneg _)).trans (hQ 0)
  set v : Site l → Site l → ℂ := fun z a =>
    ((w ^ 10 : ℝ) : ℂ) * ((restr J * d.C * restr I) a z * x z) with hv
  have e1 : ((w ^ 10 : ℝ) : ℂ) • ((restr J * d.C * restr I) *ᵥ x) = ∑ z, v z := by
    funext a
    rw [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mulVec, dotProduct, Finset.mul_sum]
  have hent : ∀ a z, (restr J * d.C * restr I) a z = if a ∈ J ∧ z ∈ I then d.C a z else 0 := by
    intro a z
    rw [restr, restr, mul_diagonal, diagonal_mul]
    by_cases h8 : a ∈ J <;> by_cases h9 : z ∈ I <;> simp [h8, h9]
  set s : Site l → ℂ := fun z => if z ∈ I then ((Real.sqrt (d.mass z) : ℝ) : ℂ) else 0 with hs
  have hsn : ∀ z, ‖s z‖ = if z ∈ I then Real.sqrt (d.mass z) else 0 := fun z => by
    simp only [hs]
    split_ifs
    · rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    · exact norm_zero
  have hcol : ∀ z, wNorm 4 d.mass (v z) ≤ (Q + 1) * Real.sqrt d.m * (‖s z‖ * ‖x z‖) := by
    intro z
    refine le_of_pow_le_pow_left₀ (n := 4) (by norm_num) (by positivity) ?_
    rw [pair_w_four_pow hc]
    by_cases hz : z ∈ I
    · have h1 : ∀ a, ‖v z a‖ ^ 4 / d.mass a ≤ (d.m ^ 2 * d.mass z ^ 2 * ‖x z‖ ^ 4) *
          (d.mass a * pair_H δ ζ b k (d.rho z a) ^ 40 * d.D z a ^ 2) := by
        intro a
        have hca := hc a
        have hH0 := zero_le_one.trans (pair_one_le_H (ζ := ζ) (b := b) (k := k) hδ
          (pair_rho_nonneg d z a))
        have h2 : ‖v z a‖ ≤ pair_H δ ζ b k (d.rho z a) ^ 10 * (‖d.C z a‖ * ‖x z‖) := by
          simp only [hv]
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), hent]
          split_ifs with ha
          · rw [hsym a z]
            refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hw0 ?_ 10) (by positivity)
            exact (pair_W_mono hδ hζ hb (pair_rhoPair_nonneg d I J)
              (pair_rhoPair_le d ha.2 ha.1)).trans pair_W_le_H
          · rw [norm_zero, zero_mul, mul_zero]; positivity
        have h3 := pow_le_pow_left₀ (norm_nonneg _) h2 4
        rw [div_le_iff₀ hca]
        refine h3.trans (le_of_eq ?_)
        rw [mul_pow, mul_pow, show ‖d.C z a‖ ^ 4 = (‖d.C z a‖ ^ 2) ^ 2 by ring, pair_C_sq hd]
        ring
      calc _ ≤ ∑ a, (d.m ^ 2 * d.mass z ^ 2 * ‖x z‖ ^ 4) *
            (d.mass a * pair_H δ ζ b k (d.rho z a) ^ 40 * d.D z a ^ 2) :=
            Finset.sum_le_sum fun a _ => h1 a
        _ ≤ (d.m ^ 2 * d.mass z ^ 2 * ‖x z‖ ^ 4) * (Q + 1) ^ 4 := by
            rw [← Finset.mul_sum]
            refine mul_le_mul_of_nonneg_left ((hQ z).trans ?_) (by positivity)
            have : Q + 1 ≤ (Q + 1) ^ 4 := le_self_pow₀ (by linarith) (by norm_num)
            linarith
        _ = _ := by
            rw [hsn, ite_eq_left hz, mul_pow, mul_pow, mul_pow,
              show Real.sqrt d.m ^ 4 = (Real.sqrt d.m ^ 2) ^ 2 by ring,
              show Real.sqrt (d.mass z) ^ 4 = (Real.sqrt (d.mass z) ^ 2) ^ 2 by ring,
              Real.sq_sqrt hm.le, Real.sq_sqrt (hc z).le]
            ring
    · refine le_trans (le_of_eq (Finset.sum_eq_zero fun a _ => ?_)) (by positivity)
      simp only [hv]
      rw [hent, ite_eq_right fun h => hz h.2]
      simp
  have hs4 : wNorm 4 d.mass s ≤ 2 := by
    refine le_of_pow_le_pow_left₀ (n := 4) (by norm_num) (by norm_num) ?_
    rw [pair_w_four_pow hc]
    have h1 : ∀ a, ‖s a‖ ^ 4 / d.mass a = if a ∈ I then d.mass a else 0 := fun a => by
      rw [hsn]
      split_ifs
      · rw [show Real.sqrt (d.mass a) ^ 4 = (Real.sqrt (d.mass a) ^ 2) ^ 2 by ring,
          Real.sq_sqrt (hc a).le]
        have := (hc a).ne'
        field_simp
      · simp
    simp_rw [h1]
    rw [Finset.sum_ite_mem, Finset.univ_inter]
    exact hI.trans (by norm_num)
  have hx := pair_w_nonneg (4 / 3) hc x
  have e2 := pair_w_smul (p := 4) (by norm_num) hc ((w ^ 10 : ℝ) : ℂ)
    ((restr J * d.C * restr I) *ᵥ x)
  rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)] at e2
  rw [← e2, e1]
  calc _ ≤ ∑ z, wNorm 4 d.mass (v z) := pair_w_sum (by norm_num) hc _ _
    _ ≤ ∑ z, (Q + 1) * Real.sqrt d.m * (‖s z‖ * ‖x z‖) := Finset.sum_le_sum fun z _ => hcol z
    _ = (Q + 1) * Real.sqrt d.m * ∑ z, ‖s z‖ * ‖x z‖ := (Finset.mul_sum _ _ _).symm
    _ ≤ (Q + 1) * Real.sqrt d.m * (2 * wNorm (4 / 3) d.mass x) := by
        refine mul_le_mul_of_nonneg_left ((pair_holder hc s x).trans ?_) (by positivity)
        exact mul_le_mul_of_nonneg_right hs4 hx
    _ = _ := by ring

omit l in
/-- Interpolation of two bounds at the fraction `.1`. -/
private theorem ps_interp {w N X Y : ℝ} (hw : 0 ≤ w) (hN : 0 ≤ N) (h1 : w ^ 10 * N ≤ X)
    (h2 : N ≤ Y) : w * N ≤ X ^ (0.1 : ℝ) * Y ^ (0.9 : ℝ) := by
  have e : w * N = (w ^ 10 * N) ^ (0.1 : ℝ) * N ^ (0.9 : ℝ) := by
    rw [Real.mul_rpow (by positivity) hN, ← Real.rpow_natCast, ← Real.rpow_mul hw, mul_assoc,
      ← Real.rpow_add_of_nonneg hN (by norm_num) (by norm_num)]
    norm_num
  rw [e]
  have h0 : 0 ≤ w ^ 10 * N := by positivity
  exact mul_le_mul (Real.rpow_le_rpow h0 h1 (by norm_num)) (Real.rpow_le_rpow hN h2 (by norm_num))
    (Real.rpow_nonneg hN _) (Real.rpow_nonneg (h0.trans h1) _)

/-- §14.9, the start at the first stage start `j`: for a positive solution with `y ≤ 3/2` and
`∫H₁^{40}D² ≤ Q`, and `K` large after `Q`, the pair line (14.18) [wa:pair] holds with every
`A ≥ K^{.17}`. The global bound is (14.7) [wa:scalar], of size `K^{1/3}` against `K^{.34}`; the
bound on pairs interpolates it with the column bound `√K` at the fraction `.1`, of size `K^{.35}`
against `K^{.374}`. -/
theorem pair_first_start (Q : ℝ) (hQ0 : 0 ≤ Q) : ∃ K₀ : ℝ, 1 ≤ K₀ ∧ ∀ (l : ℕ) [NeZero l]
    (d : RespData l) (δ ζ b A : ℝ) (k : ℕ), RootState d → (∀ x, d.y x ≤ 3 / 2) → 0 ≤ δ → 0 ≤ ζ →
    0 ≤ b → (∀ x, ∑ z, d.mass z * pair_H δ ζ b k (d.rho x z) ^ 40 * d.D x z ^ 2 ≤ Q) →
    K₀ ≤ d.m → d.m ^ (0.17 : ℝ) ≤ A → PairLine d (pair_W δ ζ b k) A := by
  obtain ⟨C, hC, hsc⟩ := wa_scalar
  set C₂ := C * (Q + 1) with hC₂
  set C₁ := 2 * (Q + 1) with hC₁
  have hC₁0 : 0 < C₁ := by positivity
  have hC₂0 : 0 < C₂ := by positivity
  obtain ⟨B, hB1, hB₁, hB₂⟩ : ∃ B : ℝ, 1 ≤ B ∧ C₁ ≤ B ∧ C₂ ≤ B :=
    ⟨1 + C₁ + C₂, by linarith, by linarith, by linarith⟩
  refine ⟨B ^ (150 : ℝ), Real.one_le_rpow hB1 (by norm_num), ?_⟩
  intro l _ d δ ζ b A k hd hy hδ hζ hb hQ hK hA
  obtain ⟨hy0, hc, -⟩ := pair_ward d hd
  have hm := hd.2.1
  have hh : 0 < d.h := div_pos hd.1 hm
  have hm1 : 1 ≤ d.m := (Real.one_le_rpow hB1 (by norm_num)).trans hK
  have hB0 : 0 ≤ B := zero_le_one.trans hB1
  have hmB : B ≤ d.m ^ (1 / 150 : ℝ) := by
    calc B = (B ^ (150 : ℝ)) ^ (1 / 150 : ℝ) := by
          rw [← Real.rpow_mul hB0, mul_one_div_cancel (by norm_num), Real.rpow_one]
      _ ≤ _ := Real.rpow_le_rpow (Real.rpow_nonneg hB0 _) hK (by norm_num)
  clear hK
  have hJ : d.J 0 ≤ Q + 1 := by
    unfold RespData.J
    refine ciSup_le fun x => ?_
    refine (Finset.sum_le_sum fun z _ => ?_).trans ((hQ x).trans (by linarith))
    rw [mul_zero, pow_zero, mul_one]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    exact le_mul_of_one_le_right (hc z).le (one_le_pow₀ (pair_one_le_H hδ (pair_rho_nonneg d x z)))
  have hJ0 : 0 ≤ d.J 0 := by
    unfold RespData.J
    exact Real.iSup_nonneg fun x => Finset.sum_nonneg fun z _ => by
      rw [mul_zero, pow_zero, mul_one]; exact mul_nonneg (hc z).le (sq_nonneg _)
  have hglob : MixLe d.mass d.C (C₂ * d.m ^ (1 / 3 : ℝ)) := by
    refine pair_mix_le hc (hsc l d hd).2 ?_
    have h1 : (d.J 0 / d.m) ^ (1 / 6 : ℝ) ≤ (Q + 1) * d.m ^ (-(1 / 6) : ℝ) := by
      rw [Real.div_rpow hJ0 hm.le, Real.rpow_neg hm.le, ← div_eq_mul_inv]
      refine div_le_div_of_nonneg_right ?_ (Real.rpow_nonneg hm.le _)
      calc d.J 0 ^ (1 / 6 : ℝ) ≤ (Q + 1) ^ (1 / 6 : ℝ) :=
            Real.rpow_le_rpow hJ0 hJ (by norm_num)
        _ ≤ (Q + 1) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        _ = _ := Real.rpow_one _
    calc C * Real.sqrt d.m * (d.J 0 / d.m) ^ (1 / 6 : ℝ)
        ≤ C * Real.sqrt d.m * ((Q + 1) * d.m ^ (-(1 / 6) : ℝ)) := by gcongr
      _ = C₂ * (d.m ^ (1 / 2 : ℝ) * d.m ^ (-(1 / 6) : ℝ)) := by rw [Real.sqrt_eq_rpow]; ring
      _ = _ := by rw [← Real.rpow_add hm]; norm_num
  have hA0 : 0 ≤ d.m ^ (0.17 : ℝ) := Real.rpow_nonneg hm.le _
  constructor
  · refine pair_mix_le hc hglob ?_
    calc C₂ * d.m ^ (1 / 3 : ℝ) ≤ d.m ^ (1 / 150 : ℝ) * d.m ^ (1 / 3 : ℝ) := by
          gcongr; exact hB₂.trans hmB
      _ = (d.m ^ (0.17 : ℝ)) ^ 2 := by
          rw [← Real.rpow_add hm, ← Real.rpow_natCast, ← Real.rpow_mul hm.le]; norm_num
      _ ≤ A ^ 2 := pow_le_pow_left₀ hA0 hA 2
  · intro x₀ y₀ a a' b₁ b₂ h1 h2 h3 h4 x
    have hI := pair_rect_mass d hh (fun x => ⟨(hy0 x).le, hy x⟩) x₀ h1 h2
    set I := rect x₀ a a'
    set J := rect y₀ b₁ b₂
    set w := pair_W δ ζ b k (rhoPair d I J) with hw
    have hw0 : 0 ≤ w := pair_W_nonneg hδ (pair_rhoPair_nonneg d I J)
    have hx := pair_w_nonneg (4 / 3) hc x
    set N := wNorm 4 d.mass ((restr J * d.C * restr I) *ᵥ x) with hN
    have hN0 : 0 ≤ N := pair_w_nonneg 4 hc _
    have h5 := pair_first_column hd hδ hζ hb hQ (I := I) (J := J) hI x
    have h6 : N ≤ C₂ * d.m ^ (1 / 3 : ℝ) * wNorm (4 / 3) d.mass x := by
      rw [hN, ← mulVec_mulVec, ← mulVec_mulVec]
      refine (pair_restr_le (by norm_num) hc J _).trans ((hglob _).trans ?_)
      exact mul_le_mul_of_nonneg_left (pair_restr_le (by norm_num) hc I x) (by positivity)
    rw [smul_mulVec, pair_w_smul (by norm_num) hc, Complex.norm_real, Real.norm_of_nonneg hw0]
    refine (ps_interp hw0 hN0 h5 h6).trans ?_
    rw [Real.mul_rpow (by positivity) hx, Real.mul_rpow (by positivity) hx,
      Real.mul_rpow hC₁0.le (Real.sqrt_nonneg _), Real.mul_rpow hC₂0.le (by positivity),
      Real.sqrt_eq_rpow, ← Real.rpow_mul hm.le, ← Real.rpow_mul hm.le]
    have e1 : wNorm (4 / 3) d.mass x ^ (0.1 : ℝ) * wNorm (4 / 3) d.mass x ^ (0.9 : ℝ) =
        wNorm (4 / 3) d.mass x := by
      rw [← Real.rpow_add_of_nonneg hx (by norm_num) (by norm_num)]; norm_num
    have e2 : d.m ^ (1 / 2 * 0.1 : ℝ) * d.m ^ (1 / 3 * 0.9 : ℝ) = d.m ^ (0.35 : ℝ) := by
      rw [← Real.rpow_add hm]; norm_num
    have h7 : C₁ ^ (0.1 : ℝ) * C₂ ^ (0.9 : ℝ) ≤ B := by
      calc _ ≤ B ^ (0.1 : ℝ) * B ^ (0.9 : ℝ) := by
            gcongr
        _ = B := by rw [← Real.rpow_add (zero_lt_one.trans_le hB1)]; norm_num
    calc _ = C₁ ^ (0.1 : ℝ) * C₂ ^ (0.9 : ℝ) *
          (d.m ^ (1 / 2 * 0.1 : ℝ) * d.m ^ (1 / 3 * 0.9 : ℝ)) *
          (wNorm (4 / 3) d.mass x ^ (0.1 : ℝ) * wNorm (4 / 3) d.mass x ^ (0.9 : ℝ)) := by ring
      _ = C₁ ^ (0.1 : ℝ) * C₂ ^ (0.9 : ℝ) * d.m ^ (0.35 : ℝ) * wNorm (4 / 3) d.mass x := by
          rw [e1, e2]
      _ ≤ A ^ (2.2 : ℝ) * wNorm (4 / 3) d.mass x := by
          refine mul_le_mul_of_nonneg_right ?_ hx
          calc _ ≤ d.m ^ (0.024 : ℝ) * d.m ^ (0.35 : ℝ) := by
                refine mul_le_mul_of_nonneg_right (h7.trans (hmB.trans ?_)) (by positivity)
                exact Real.rpow_le_rpow_of_exponent_le hm1 (by norm_num)
            _ = (d.m ^ (0.17 : ℝ)) ^ (2.2 : ℝ) := by
                rw [← Real.rpow_add hm, ← Real.rpow_mul hm.le]; norm_num
            _ ≤ _ := Real.rpow_le_rpow hA0 hA (by norm_num)

end First

/-! ### The joins -/

section Join

variable {l : ℕ} [NeZero l]

/-- A mixed bound is nonnegative. -/
theorem pair_mix_nonneg {c : Site l → ℝ} (hc : ∀ a, 0 < c a) {X : Matrix (Site l) (Site l) ℂ}
    {t : ℝ} (h : MixLe c X t) : 0 ≤ t := by
  set u : Site l → ℂ := fun _ => 1 with hu
  have h1 := pair_holder hc u u
  have h2 : 0 < ∑ a, ‖u a‖ * ‖u a‖ := by
    refine Finset.sum_pos (fun a _ => ?_) ⟨0, Finset.mem_univ 0⟩
    simp [hu]
  have h3 := pair_w_nonneg 4 hc u
  have h4 := pair_w_nonneg (4 / 3) hc u
  have h5 : 0 < wNorm (4 / 3) c u := by
    rcases h4.eq_or_lt with h6 | h6
    · rw [← h6, mul_zero] at h1; linarith
    · exact h6
  exact nonneg_of_mul_nonneg_left ((pair_w_nonneg 4 hc _).trans (h u)) h5

/-- The mixed norm under a change of the masses: `c ≤ κc'` costs the factor `√κ`. -/
theorem pair_mix_mass {c c' : Site l → ℝ} (hc : ∀ a, 0 < c a) (hc' : ∀ a, 0 < c' a) {κ : ℝ}
    (hκ : 0 < κ) (h : ∀ a, c a ≤ κ * c' a) {X : Matrix (Site l) (Site l) ℂ} {t : ℝ}
    (hX : MixLe c X t) : MixLe c' X (Real.sqrt κ * t) := fun x => by
  have ht := pair_mix_nonneg hc hX
  set q := κ ^ (1 / 4 : ℝ) with hq
  have hq0 : 0 < q := Real.rpow_pos_of_pos hκ _
  have hq4 : q ^ 4 = κ := by
    rw [hq, ← Real.rpow_natCast, ← Real.rpow_mul hκ.le]; norm_num
  have hqq : Real.sqrt κ = q * q := by
    rw [hq, ← Real.rpow_add hκ, Real.sqrt_eq_rpow]; norm_num
  have h4 : ∀ z : Site l → ℂ, wNorm 4 c' z ≤ q * wNorm 4 c z := fun z => by
    have hz := pair_w_nonneg 4 hc z
    refine le_of_pow_le_pow_left₀ (n := 4) (by norm_num) (by positivity) ?_
    rw [mul_pow, hq4, pair_w_four_pow hc, pair_w_four_pow hc', Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    have h1 := hc a
    have h2 := hc' a
    rw [div_le_iff₀ h2, mul_assoc, div_mul_eq_mul_div, ← mul_div_assoc, le_div_iff₀ h1]
    calc ‖z a‖ ^ 4 * c a ≤ ‖z a‖ ^ 4 * (κ * c' a) := by have := h a; gcongr
      _ = _ := by ring
  have h43 : wNorm (4 / 3) c x ≤ q * wNorm (4 / 3) c' x := by
    unfold wNorm
    have hS : 0 ≤ ∑ a, c' a ^ (1 - (4 / 3 : ℝ) / 2) * ‖x a‖ ^ (4 / 3 : ℝ) :=
      Finset.sum_nonneg fun a _ => mul_nonneg (Real.rpow_nonneg (hc' a).le _)
        (Real.rpow_nonneg (norm_nonneg _) _)
    have h1 : ∑ a, c a ^ (1 - (4 / 3 : ℝ) / 2) * ‖x a‖ ^ (4 / 3 : ℝ) ≤
        κ ^ (1 / 3 : ℝ) * ∑ a, c' a ^ (1 - (4 / 3 : ℝ) / 2) * ‖x a‖ ^ (4 / 3 : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun a _ => ?_
      rw [← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (norm_nonneg _) _)
      rw [show (1 : ℝ) - 4 / 3 / 2 = 1 / 3 by norm_num, ← Real.mul_rpow hκ.le (hc' a).le]
      exact Real.rpow_le_rpow (hc a).le (h a) (by norm_num)
    refine (Real.rpow_le_rpow (Finset.sum_nonneg fun a _ => mul_nonneg
      (Real.rpow_nonneg (hc a).le _) (Real.rpow_nonneg (norm_nonneg _) _)) h1
      (by norm_num)).trans (le_of_eq ?_)
    rw [Real.mul_rpow (by positivity) hS, ← Real.rpow_mul hκ.le, hq]
    norm_num
  have hx' := pair_w_nonneg (4 / 3) hc' x
  calc _ ≤ q * wNorm 4 c (X *ᵥ x) := h4 _
    _ ≤ q * (t * (q * wNorm (4 / 3) c' x)) := by
        refine mul_le_mul_of_nonneg_left ((hX x).trans ?_) hq0.le
        exact mul_le_mul_of_nonneg_left h43 ht
    _ = _ := by rw [hqq]; ring

/-- `ρ_{IJ} ≤ ρ_{zI}` for `z ∈ J`. -/
theorem pair_rhoPair_le_set (d : RespData l) (I : Finset (Site l)) {J : Finset (Site l)}
    {z : Site l} (hz : z ∈ J) : rhoPair d I J ≤ rhoSet d z I :=
  csInf_le ((J.finite_toSet.image _).bddBelow) ⟨z, hz, rfl⟩

/-- The pair line across a join, §14.9: if (14.18) [wa:pair] holds before the join with the bound
`A₋`, the masses change by a factor at most two, and the mixed norms of the jump of `C` in the
weighted estimate (15.5) [co:weighted] are small, then after the join the ratios to `(16A₋)²` and
`(16A₋)^{2.2}` are at most `1/128`. -/
theorem pair_join_line {dp d : RespData l} (hp : RootState dp) (hd : RootState d)
    (hm : d.m = dp.m) (hβ : d.β = dp.β) (hmass : ∀ x, dp.mass x ≤ 2 * d.mass x)
    {ξ A q δ ζ b C Ap : ℝ} {k : ℕ} (hJ : ∃ t₁ t₂ : ℝ, t₁ + t₂ ≤ ξ * A ^ 2 ∧
      MixLe d.mass (d.C - dp.C) t₁ ∧ ∀ I : Finset (Site l), I.Nonempty →
        MixLe d.mass (setWeight dp q b 1 I * (d.C - dp.C) * restr I) t₂) (hδ : 0 ≤ δ)
    (hq : 0 ≤ q) (hb : 0 ≤ b) (hC : 1 ≤ C)
    (hW : ∀ r, 0 ≤ r → pair_W δ ζ b k r ≤ C * Real.exp (q * r ^ b)) (hAp : 1 ≤ Ap)
    (hs : C * (ξ * A ^ 2) ≤ 1 / 2) (h : PairLine dp (pair_W δ ζ b k) Ap) :
    MixLe d.mass d.C (1 / 128 * (16 * Ap) ^ 2) ∧
      ∀ I J, Pair_Rect d 1 I → Pair_Rect d 1 J → MixLe d.mass
        (((pair_W δ ζ b k (rhoPair d I J) : ℝ) : ℂ) • (restr J * d.C * restr I))
          (1 / 128 * (16 * Ap) ^ (2.2 : ℝ)) := by
  have hc := (pair_ward dp hp).2.1
  have hc' := (pair_ward d hd).2.1
  obtain ⟨t₁, t₂, ht, h1, h2⟩ := hJ
  have ht1 := pair_mix_nonneg hc' h1
  have ht2 := pair_mix_nonneg hc' (h2 {0} (Finset.singleton_nonempty 0))
  have hξ : 0 ≤ ξ * A ^ 2 := by linarith
  have hξ2 : ξ * A ^ 2 ≤ 1 / 2 := by nlinarith
  have hs2 : Real.sqrt 2 ≤ 3 / 2 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  have hh : d.h = dp.h := by unfold RespData.h; rw [hm, hβ]
  have hAp2 : 1 ≤ Ap ^ 2 := one_le_pow₀ hAp
  have hAp3 : 1 ≤ Ap ^ (2.2 : ℝ) := Real.one_le_rpow hAp (by norm_num)
  have e0 : d.C = dp.C + (d.C - dp.C) := by abel
  constructor
  · rw [e0]
    refine pair_mix_le hc' (pair_mix_add hc' (pair_mix_mass hc hc' two_pos hmass h.1) h1) ?_
    nlinarith
  · intro I J hI hJ'
    obtain ⟨x₀, a₁, b₁, i1, i2, eI⟩ := hI
    obtain ⟨y₀, a₂, b₂, i3, i4, eJ⟩ := hJ'
    have hρ : rhoPair d I J = rhoPair dp I J := by
      have := pair_rhoPair_scale dp d (q := 1) zero_le_one (by rw [hh, one_mul]) I J
      rwa [one_mul] at this
    rw [hh] at i1 i2 i3 i4
    have h3 := h.2 x₀ y₀ a₁ b₁ a₂ b₂ i1 i2 i3 i4
    rw [← eI, ← eJ, ← hρ] at h3
    set w := pair_W δ ζ b k (rhoPair d I J) with hw
    have hw0 : 0 ≤ w := pair_W_nonneg hδ (pair_rhoPair_nonneg d I J)
    have h16 : 2 * Ap ^ (2.2 : ℝ) ≤ 1 / 128 * (16 * Ap) ^ (2.2 : ℝ) := by
      rw [Real.mul_rpow (by norm_num) (by linarith), ← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (by linarith)
      have : (256 : ℝ) ≤ 16 ^ (2.2 : ℝ) := by
        calc (256 : ℝ) = 16 ^ (2 : ℝ) := by norm_num
          _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      linarith
    have h4 : MixLe d.mass ((w : ℂ) • (restr J * (d.C - dp.C) * restr I)) (1 / 2) := by
      by_cases hIe : I.Nonempty
      · refine pair_mix_le hc' (t := C * t₂) (fun x => ?_) (le_trans
          (mul_le_mul_of_nonneg_left (by linarith) (by linarith)) hs)
        have h5 := h2 I hIe x
        have h6 := pair_w_smul (p := 4) (by norm_num) hc' ((C : ℝ) : ℂ)
          ((setWeight dp q b 1 I * (d.C - dp.C) * restr I) *ᵥ x)
        rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)] at h6
        rw [mul_assoc C t₂]
        refine le_trans ?_ (mul_le_mul_of_nonneg_left h5 (by linarith))
        rw [← h6]
        refine pair_w_mono (by norm_num) hc' fun a => ?_
        rw [smul_mulVec, Pi.smul_apply, Pi.smul_apply, norm_smul, norm_smul, Complex.norm_real,
          Complex.norm_real, Real.norm_of_nonneg hw0, Real.norm_of_nonneg (by linarith : 0 ≤ C),
          show (setWeight dp q b 1 I * (d.C - dp.C) * restr I) *ᵥ x =
            setWeight dp q b 1 I *ᵥ ((d.C - dp.C) *ᵥ (restr I *ᵥ x)) by
              rw [mulVec_mulVec, mulVec_mulVec],
          show (restr J * (d.C - dp.C) * restr I) *ᵥ x =
            restr J *ᵥ ((d.C - dp.C) *ᵥ (restr I *ᵥ x)) by rw [mulVec_mulVec, mulVec_mulVec],
          pair_restr_apply, setWeight, mulVec_diagonal, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (Real.exp_pos _).le, div_one, ← mul_assoc]
        split_ifs with ha
        · refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          have h7 := pair_rhoPair_nonneg d I J
          refine (hW _ h7).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2
            (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow h7 ?_ hb) hq)) (by linarith))
          rw [hρ]
          exact pair_rhoPair_le_set dp I ha
        · rw [norm_zero, mul_zero]; positivity
      · rw [Finset.not_nonempty_iff_eq_empty.1 hIe, pair_restr_empty, Matrix.mul_zero, smul_zero]
        exact pair_mix_zero hc' (by norm_num)
    have e1 : (w : ℂ) • (restr J * d.C * restr I) = (w : ℂ) • (restr J * dp.C * restr I) +
        (w : ℂ) • (restr J * (d.C - dp.C) * restr I) := by
      rw [← smul_add, ← Matrix.add_mul, ← Matrix.mul_add, ← e0]
    rw [e1]
    refine pair_mix_le hc' (pair_mix_add hc' (pair_mix_mass hc hc' two_pos hmass h3) h4) ?_
    refine le_trans ?_ h16
    nlinarith

/-- §14.9, the joins under (15.5) [co:weighted] and the incoming pair line, for a weight with
`W(r) ≤ C e^{q₀r^b}`, `q₀ = a_endκ_w/(1600A_b)`: for `𝔟` large after `C`, the ratios after the join
to every `A_s ≥ 16A₋` are at most `1/128`. -/
theorem pair_join_of_weight {Ab aEnd b CA C : ℝ} (hAb : 1 ≤ Ab) (haE : 0 < aEnd) (hb : 0 < b)
    (hC : 0 < C) (k : ℕ) : ∃ 𝔟₀ : ℝ, 1 ≤ 𝔟₀ ∧ ∀ (l : ℕ) [NeZero l]
      (dp d : RespData l) (ℰ : Matrix (Site l) (Site l) ℝ) (𝔟 s₀ s δ ζ Ap As : ℝ) (A : ℝ → ℝ),
      (∀ r, 0 ≤ r → pair_W δ ζ b k r ≤ C * Real.exp (aEnd * kwExp / (1600 * Ab) * r ^ b)) →
      𝔟₀ ≤ 𝔟 → RootState dp → RootState d → d.m = dp.m → d.β = dp.β →
      (∀ x, d.ν x = (jumpState dp ℰ (tStar 𝔟)).ν x) → JoinOK 𝔟 Ab aEnd b A s₀ dp d ℰ s →
      capLen 𝔟 s₀ s = 1 → 0 ≤ A s → A s ≤ CA * 𝔟 ^ aExp → 0 ≤ δ →
      1 ≤ Ap → 16 * Ap ≤ As → PairLine dp (pair_W δ ζ b k) Ap →
      MixLe d.mass d.C (1 / 128 * As ^ 2) ∧
        ∀ I J, Pair_Rect d 1 I → Pair_Rect d 1 J → MixLe d.mass
          (((pair_W δ ζ b k (rhoPair d I J) : ℝ) : ℂ) • (restr J * d.C * restr I))
            (1 / 128 * As ^ (2.2 : ℝ)) := by
  set q := aEnd * kwExp / (1600 * Ab) with hq
  have hq0 : 0 < q := by rw [hq]; unfold kwExp; positivity
  have e1 : (0 : ℝ) < bjExp - 2 * aExp := by norm_num [bjExp, aExp]
  have e2 : (0 : ℝ) < bcExp - 50 * kwExp := by norm_num [bcExp, kwExp]
  have h1 := (tendsto_rpow_neg_atTop e1).eventually
    (Iic_mem_nhds (by positivity : (0 : ℝ) < 1 / (2 * (C + 1) * (CA ^ 2 + 1))))
  have h2 := (tendsto_rpow_neg_atTop e2).eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 10))
  obtain ⟨B, hB⟩ := Filter.eventually_atTop.1 (h1.and h2)
  refine ⟨max 1 B, le_max_left _ _, ?_⟩
  intro l _ dp d ℰ 𝔟 s₀ s δ ζ Ap As A hW0 h𝔟 hp hd hm hβ hν hJ hcap hA0 hA hδ hAp hAs hline
  have hb1 : 1 ≤ 𝔟 := (le_max_left _ _).trans h𝔟
  have hb0 : 0 < 𝔟 := by linarith
  obtain ⟨g1, g2⟩ := hB 𝔟 ((le_max_right _ _).trans h𝔟)
  change 𝔟 ^ (-(bjExp - 2 * aExp)) ≤ 1 / (2 * (C + 1) * (CA ^ 2 + 1)) at g1
  change tStar 𝔟 ≤ 1 / 10 at g2
  obtain ⟨hok, -, -, hw⟩ := hJ
  have hJ' := (hw q hq0.le le_rfl).2
  rw [hcap] at hJ'
  have hyp := (pair_ward dp hp).1
  have hc' := (pair_ward d hd).2.1
  have hh : d.h = dp.h := by unfold RespData.h; rw [hm, hβ]
  have hh0 : 0 < dp.h := div_pos hp.1 hp.2.1
  have hmass : ∀ x, dp.mass x ≤ 2 * d.mass x := by
    intro x
    have h3 := (Complex.abs_im_le_norm _).trans (rowNode_jump_nu dp ℰ hok x)
    rw [← hν, Complex.sub_im, abs_of_pos (hyp x)] at h3
    have h4 : |d.y x - dp.y x| ≤ dp.y x * (1 / 10) :=
      h3.trans (mul_le_mul_of_nonneg_left g2 (hyp x).le)
    have h5 := abs_le.1 h4
    have h6 := hyp x
    unfold RespData.mass
    rw [hh]
    have h7 : dp.y x ^ 2 ≤ 2 * d.y x ^ 2 := by nlinarith
    calc _ ≤ dp.h * (2 * d.y x ^ 2) := mul_le_mul_of_nonneg_left h7 hh0.le
      _ = _ := by ring
  have hW : ∀ r, 0 ≤ r → pair_W δ ζ b k r ≤ (C + 1) * Real.exp (q * r ^ b) := fun r hr =>
    (hW0 r hr).trans (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le)
  have hsm : (C + 1) * (𝔟 ^ (-bjExp) * A s ^ 2) ≤ 1 / 2 := by
    have h3 : 𝔟 ^ (-bjExp) * A s ^ 2 ≤ CA ^ 2 * 𝔟 ^ (-(bjExp - 2 * aExp)) := by
      calc _ ≤ 𝔟 ^ (-bjExp) * (CA * 𝔟 ^ aExp) ^ 2 := by gcongr
        _ = CA ^ 2 * (𝔟 ^ (-bjExp) * (𝔟 ^ aExp) ^ 2) := by ring
        _ = _ := by
            rw [← Real.rpow_natCast (𝔟 ^ aExp), ← Real.rpow_mul hb0.le, ← Real.rpow_add hb0]
            congr 2; push_cast; ring
    calc _ ≤ (C + 1) * (CA ^ 2 * (1 / (2 * (C + 1) * (CA ^ 2 + 1)))) := by
          refine mul_le_mul_of_nonneg_left (h3.trans ?_) (by linarith)
          exact mul_le_mul_of_nonneg_left g1 (sq_nonneg _)
      _ = CA ^ 2 / (CA ^ 2 + 1) * (1 / 2) := by field_simp
      _ ≤ 1 * (1 / 2) := by
          refine mul_le_mul_of_nonneg_right ?_ (by norm_num)
          rw [div_le_one (by positivity)]; linarith
      _ = _ := one_mul _
  obtain ⟨k1, k2⟩ := pair_join_line hp hd hm hβ hmass hJ'.2.2 hδ hq0.le hb.le (by linarith) hW
    hAp hsm hline
  refine ⟨pair_mix_le hc' k1 (by gcongr), fun I J hI hJ => pair_mix_le hc' (k2 I J hI hJ) ?_⟩
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by linarith) hAs (by norm_num)) (by norm_num)

/-- §14.9, the joins under (15.5) [co:weighted] and the incoming pair line: for `δ₁` small after
the rate `q₀ = a_endκ_w/(1600A_b)` and `𝔟` large after `k, δ_*`, the ratios after the join to every
`A_s ≥ 16A₋` are at most `1/128`. -/
theorem pair_join_ok {Ab aEnd b CA : ℝ} (hAb : 1 ≤ Ab) (haE : 0 < aEnd) (hb : 0 < b)
    (k : ℕ) : ∃ δs : ℝ, 0 < δs ∧ ∃ 𝔟₀ : ℝ, 1 ≤ 𝔟₀ ∧ ∀ (l : ℕ) [NeZero l]
      (dp d : RespData l) (ℰ : Matrix (Site l) (Site l) ℝ) (𝔟 s₀ s δ ζ Ap As : ℝ) (A : ℝ → ℝ),
      𝔟₀ ≤ 𝔟 → RootState dp → RootState d → d.m = dp.m → d.β = dp.β →
      (∀ x, d.ν x = (jumpState dp ℰ (tStar 𝔟)).ν x) → JoinOK 𝔟 Ab aEnd b A s₀ dp d ℰ s →
      capLen 𝔟 s₀ s = 1 → 0 ≤ A s → A s ≤ CA * 𝔟 ^ aExp → 0 ≤ δ → δ ≤ δs → 0 ≤ ζ → ζ ≤ 1 →
      1 ≤ Ap → 16 * Ap ≤ As → PairLine dp (pair_W δ ζ b k) Ap →
      MixLe d.mass d.C (1 / 128 * As ^ 2) ∧
        ∀ I J, Pair_Rect d 1 I → Pair_Rect d 1 J → MixLe d.mass
          (((pair_W δ ζ b k (rhoPair d I J) : ℝ) : ℂ) • (restr J * d.C * restr I))
            (1 / 128 * As ^ (2.2 : ℝ)) := by
  obtain ⟨δs, C, hδs, hC, hH⟩ := pair_H_pow_le_exp (q := aEnd * kwExp / (1600 * Ab)) 1 k hb
    (by unfold kwExp; positivity)
  obtain ⟨𝔟₀, h1, h⟩ := pair_join_of_weight (CA := CA) hAb haE hb hC k
  refine ⟨δs, hδs, 𝔟₀, h1, ?_⟩
  intro l _ dp d ℰ 𝔟 s₀ s δ ζ Ap As A h𝔟 hp hd hm hβ hν hJ hcap hA0 hA hδ hδs' hζ hζ1
  refine h l dp d ℰ 𝔟 s₀ s δ ζ Ap As A (fun r hr => ?_) h𝔟 hp hd hm hβ hν hJ hcap hA0 hA hδ
  have h3 := hH δ ζ r hδ hδs' hζ hζ1 hr
  rw [pow_one] at h3
  exact pair_W_le_H.trans h3

/-- §14.9, the joins of the polynomial weight `(δ₁r)^k`: `δ₁` is any number `≥ 0` given before
`b` and `a_end`, and `𝔟` is large after all of them; the ratios after the join to every
`A_s ≥ 16A₋` are at most `1/128`. -/
theorem pair_join_ok_poly {Ab aEnd b CA δ : ℝ} (hAb : 1 ≤ Ab) (haE : 0 < aEnd) (hb : 0 < b)
    (hδ : 0 ≤ δ) (k : ℕ) : ∃ 𝔟₀ : ℝ, 1 ≤ 𝔟₀ ∧ ∀ (l : ℕ) [NeZero l]
      (dp d : RespData l) (ℰ : Matrix (Site l) (Site l) ℝ) (𝔟 s₀ s Ap As : ℝ) (A : ℝ → ℝ),
      𝔟₀ ≤ 𝔟 → RootState dp → RootState d → d.m = dp.m → d.β = dp.β →
      (∀ x, d.ν x = (jumpState dp ℰ (tStar 𝔟)).ν x) → JoinOK 𝔟 Ab aEnd b A s₀ dp d ℰ s →
      capLen 𝔟 s₀ s = 1 → 0 ≤ A s → A s ≤ CA * 𝔟 ^ aExp →
      1 ≤ Ap → 16 * Ap ≤ As → PairLine dp (pair_W δ 0 b k) Ap →
      MixLe d.mass d.C (1 / 128 * As ^ 2) ∧
        ∀ I J, Pair_Rect d 1 I → Pair_Rect d 1 J → MixLe d.mass
          (((pair_W δ 0 b k (rhoPair d I J) : ℝ) : ℂ) • (restr J * d.C * restr I))
            (1 / 128 * As ^ (2.2 : ℝ)) := by
  obtain ⟨δs, C, hδs, hC, hH⟩ := pair_H_pow_le_exp (q := aEnd * kwExp / (1600 * Ab)) 1 k hb
    (by unfold kwExp; positivity)
  -- `(δr)^k = (δ/δ_*)^k(δ_*r)^k`
  obtain ⟨𝔟₀, h1, h⟩ := pair_join_of_weight (CA := CA) (C := (δ / δs) ^ k * C + C) hAb haE hb
    (by positivity) k
  refine ⟨𝔟₀, h1, ?_⟩
  intro l _ dp d ℰ 𝔟 s₀ s Ap As A h𝔟 hp hd hm hβ hν hJ hcap hA0 hA
  refine h l dp d ℰ 𝔟 s₀ s δ 0 Ap As A (fun r hr => ?_) h𝔟 hp hd hm hβ hν hJ hcap hA0 hA hδ
  have h3 := hH δs 0 r hδs.le le_rfl le_rfl zero_le_one hr
  rw [pow_one] at h3
  have h4 := pair_W_le_H.trans h3
  have h5 : pair_W δ 0 b k r = (δ / δs) ^ k * pair_W δs 0 b k r := by
    unfold pair_W
    rw [mul_zero, zero_mul, mul_zero, zero_mul, ← mul_assoc, ← mul_pow]
    congr 2
    field_simp
  rw [h5]
  calc _ ≤ (δ / δs) ^ k * (C * Real.exp (aEnd * kwExp / (1600 * Ab) * r ^ b)) :=
        mul_le_mul_of_nonneg_left h4 (by positivity)
    _ ≤ _ := by nlinarith [Real.exp_pos (aEnd * kwExp / (1600 * Ab) * r ^ b)]

variable {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

/-- The states on the two sides of the join `r`: positive solutions with the same `𝔪` and `β`, and
the field after the join is that of the jump. -/
theorem pair_join_run {E 𝔪 𝔟 ρ : ℝ} {m : ℂ} {g : GridNodes n}
    {ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ} {k : ℕ → ℕ}
    {ω : GridSpace (Site l) n Ωs} (hs : ∀ j ω, (ℰ j ω).IsSymm) (hk : StrictMono k) (h𝔪 : 0 < 𝔪)
    (hY : 0 < m.im) (h𝔟 : 1 < 𝔟) (r : ℕ)
    (hy : ∀ x, |(stagePreE E 𝔪 𝔟 ρ m g ℰ k ω r).y x - 1| ≤ 1 / 1000)
    (hok : JumpOk (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω r) (ℰ r ω) (tStar 𝔟)) :
    RootState (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω r) ∧
      RootState (stageDataE E 𝔪 𝔟 ρ m g ℰ k ω (k r)) ∧
      (stageDataE E 𝔪 𝔟 ρ m g ℰ k ω (k r)).m = (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω r).m ∧
      (stageDataE E 𝔪 𝔟 ρ m g ℰ k ω (k r)).β = (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω r).β ∧
      ∀ x, (stageDataE E 𝔪 𝔟 ρ m g ℰ k ω (k r)).ν x =
        (jumpState (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω r) (ℰ r ω) (tStar 𝔟)).ν x := by
  obtain ⟨hsome, hroot⟩ := fixed_pre_root (E := E) (𝔪 := 𝔪) (𝔟 := 𝔟) (ρ := ρ) (m := m) (g := g)
    (ω := ω) hs hk h𝔪 hY h𝔟 r hy
  have hpost := rowNode_post E 𝔪 𝔟 ρ m g ℰ k ω r hsome hok
  have hrun : (stageRunE E 𝔪 𝔟 ρ m g ℰ k ω r (k r)).isSome := by rw [hpost]; rfl
  have e := stageRunDataE_eq_data E 𝔪 𝔟 ρ m g ℰ k hk ω r (k r) le_rfl (hk (Nat.lt_add_one r))
  rw [← e]
  refine ⟨hroot, rowNode_rootState E 𝔪 𝔟 ρ m g ℰ k ω hs hk h𝔪 hY h𝔟 r (k r) le_rfl
    (hk.monotone (Nat.le_succ r)) hrun, rfl, rfl, fun x => ?_⟩
  have hYc : (m.im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hY.ne'
  simp only [stageRunDataE, hpost, baseData, Option.getD_some]
  field_simp

end Join

/-! ### One grid step of the process -/

section Run

variable {l : ℕ} [NeZero l]

omit [NeZero l] in
/-- The analytic matrix does not change with the scale of the height. -/
private theorem ps_Q_scale {Y : ℝ} (hY : Y ≠ 0) (G : Matrix (Site l) (Site l) ℂ) (β : ℝ) :
    analyticQ (((Y⁻¹ : ℝ) : ℂ) • G) (Y ^ 2 * β) = analyticQ G β := by
  have hY0 : (Y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hY
  ext x z
  simp only [analyticQ, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  push_cast
  field_simp

/-- The inverse of the resolvent of a base state is the scaled pencil. -/
private theorem ps_base_inv {H0 : Matrix (Site l) (Site l) ℂ} {E γ Y : ℝ} (hY : 0 < Y)
    {p : (Site l → ℝ) × ℝ} {ν : Site l → ℂ}
    (h : IsPositiveRoot (respHam' H0 p.1) E (remVar γ p.2) ν) :
    (baseData H0 E γ Y p ν).G⁻¹ =
      (Y : ℂ) • fieldPencil (respHam' H0 p.1) E (remVar γ p.2) ν := by
  have hY0 : (Y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hY.ne'
  refine inv_eq_left_inv ?_
  change (Y : ℂ) • fieldPencil (respHam' H0 p.1) E (remVar γ p.2) ν *
    (((Y⁻¹ : ℝ) : ℂ) • (fieldPencil (respHam' H0 p.1) E (remVar γ p.2) ν)⁻¹) = 1
  rw [Matrix.smul_mul, Matrix.mul_smul, mul_nonsing_inv _ h.1, smul_smul, Complex.ofReal_inv,
    mul_inv_cancel₀ hY0, one_smul]

variable {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

/-- §14.9, one grid step of the run of stage `r`, including the step to the state before the join
`r + 1`: from a node with a root at which `‖𝒬‖ ≤ 1/4` and `|ν − m/Y| ≤ 1/2`, a short step gives a
root, and the pencil and the width change by at most a power of the sizes times the length of the
step. -/
theorem pair_run_near : ∃ C₁ A₁ C₂ A₂ : ℝ, 1 ≤ C₁ ∧ 18 ≤ A₁ ∧ 1 ≤ C₂ ∧ 0 ≤ A₂ ∧
    ∀ (l : ℕ) [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]
      (E 𝔪 𝔟 ρ V : ℝ) (m : ℂ) (g : GridNodes n)
      (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
      (ω : GridSpace (Site l) n Ωs) (r i : ℕ),
    (∀ j ω, (ℰ j ω).IsSymm) → StrictMono k → 0 < 𝔪 → 0 < m.im → 1 < 𝔟 → k r ≤ i →
    i < k (r + 1) → V⁻¹ ≤ m.im → m.im ≤ V → (l : ℝ) ^ 2 ≤ V → 1 / 𝔪 ≤ V →
    (remVar (1 / 𝔪) (gridTime g i))⁻¹ ≤ V → ‖m‖ + m.im + 2 / m.im ≤ V → 0 < ρ →
    ρ ≤ 1 / (1000 * (4 / 3)) * V ^ (-18 : ℝ) →
    (stageRunE E 𝔪 𝔟 ρ m g ℰ k ω r i).isSome →
    fixed_Good m (stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω r i) →
    ‖gridX g (1 / 𝔪) (i + 1) ω - gridX g (1 / 𝔪) i ω‖ + (gridTime g (i + 1) - gridTime g i) <
      1 / C₁ * V ^ (-A₁) * ρ →
    (stageRunE E 𝔪 𝔟 ρ m g ℰ k ω r (i + 1)).isSome ∧
      Pair_Near (stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω r i) (stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω r (i + 1))
        (C₂ * V ^ A₂ * (‖gridX g (1 / 𝔪) (i + 1) ω - gridX g (1 / 𝔪) i ω‖ +
          (gridTime g (i + 1) - gridTime g i))) := by
  obtain ⟨C₁, A₁, hC₁, hA₁, hnode⟩ := fixed_node (4 / 3) (by norm_num)
  have hC1 : 1 ≤ C₁ := by linarith
  refine ⟨C₁, A₁, 8 * C₁, A₁ + 4, hC1, hA₁, by linarith, by linarith, ?_⟩
  intro l _ n Ωs _ E 𝔪 𝔟 ρ V m g ℰ k ω r i hs hk h𝔪 hY h𝔟 hri hir hVY hYV hlV hγV hβV hVm hρ hρle
    hsome hgood hball
  set γ := 1 / 𝔪 with hγd
  have hγ : 0 < γ := one_div_pos.2 h𝔪
  set H0 := stageBaseE m.im ℰ ω (r + 1) with hH0
  set ν₀ := (stageRunE E 𝔪 𝔟 ρ m g ℰ k ω r i).getD 0 with hν₀
  set p : (Site l → ℝ) × ℝ := (gridX g γ i ω, gridTime g i) with hp
  have hdd : stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω r i = baseData H0 E γ m.im p ν₀ := rfl
  have hRS : RealSym H0 := passDiagTests_base_realSym m.im ℰ hs ω (r + 1)
  have hRd : RootState (baseData H0 E γ m.im p ν₀) :=
    smoothWindow_rootState E 𝔪 𝔟 ρ m g ℰ k ω hs hk h𝔪 hY h𝔟 r i hri hir.le hsome
  have hroot : IsPositiveRoot (respHam' H0 p.1) E (remVar γ p.2) ν₀ :=
    passDiagData_posRoot hY _ _ hRd
  rw [hdd] at hgood ⊢
  have hQ' := hgood.1
  set P := fieldPencil (respHam' H0 p.1) E (remVar γ p.2) ν₀ with hP
  have hQP : OpNormLe (analyticQ P⁻¹ (remVar γ p.2)) (1 / 4) := by
    rw [← ps_Q_scale hY.ne']
    exact hQ'
  obtain ⟨hdet, hop⟩ := stp_invCap hQP
  have hβ : 0 < remVar γ p.2 := mul_pos hγ (Real.exp_pos _)
  have hinv : InvBound (branchData' H0 (1 / γ) E γ (fun _ => ν₀) p) (4 / 3) := by
    refine (invBound_iff_opNormLe ⟨1 / γ, remVar γ p.2, P⁻¹, ν₀⟩ (4 / 3) ?_ ?_).mpr ⟨hdet, hop⟩
    · simp only [RespData.h]
      positivity
    · exact fun x => hroot.2.2 x
  have hYc : (m.im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hY.ne'
  have hν3 : ∀ x, ‖ν₀ x - m‖ ≤ m.im / 2 := fun x => by
    have h1 := hgood.2 x
    rw [show (baseData H0 E γ m.im p ν₀).ν x = ν₀ x / (m.im : ℂ) from rfl,
      show ν₀ x / (m.im : ℂ) - m / (m.im : ℂ) = (ν₀ x - m) / (m.im : ℂ) by ring, norm_div,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hY, div_le_iff₀ hY] at h1
    linarith
  have hν4 : ∀ x, ‖ν₀ x‖ ≤ ‖m‖ + m.im / 2 := fun x => by
    have := norm_sub_norm_le (ν₀ x) m
    linarith [hν3 x]
  have h2Y : 0 < 2 / m.im := by positivity
  have hcap : FieldCap (branchData' H0 (1 / γ) E γ (fun _ => ν₀) p) V := by
    intro x
    change ‖ν₀ x‖ + 1 / (ν₀ x).im ≤ V
    have h4 : m.im / 2 ≤ (ν₀ x).im := by
      have := Complex.abs_im_le_norm (ν₀ x - m)
      rw [Complex.sub_im] at this
      have := (abs_le.1 (this.trans (hν3 x))).1
      linarith
    have h5 : 1 / (ν₀ x).im ≤ 2 / m.im := by
      rw [div_le_div_iff₀ (by linarith) hY]
      linarith
    linarith [hν4 x]
  obtain ⟨-, hνp, hpW, hWo, hWc, hstep, hexp⟩ := hnode l H0 E γ m.im V ρ p ν₀ hRS hγ
    hY hVY hYV hlV hβV hroot hinv hcap hρ hρle
  set t := ‖gridX g γ (i + 1) ω - gridX g γ i ω‖ + (gridTime g (i + 1) - gridTime g i) with ht
  have hs0 : 0 ≤ gridTime g (i + 1) - gridTime g i := sub_nonneg.2 (stb_time_mono g (Nat.le_succ i))
  have hX0 := norm_nonneg (gridX g γ (i + 1) ω - gridX g γ i ω)
  have ht0 : 0 ≤ t := by linarith
  set p' : (Site l → ℝ) × ℝ := (gridX g γ (i + 1) ω, gridTime g (i + 1)) with hp'
  have hp'W : p' ∈ fixed_ball (1 / C₁ * V ^ (-A₁) * ρ) p := by
    simp only [fixed_ball, Set.mem_ofPred_eq, hp, hp']
    rw [abs_of_nonneg hs0]
    exact hball
  obtain ⟨hs1, -⟩ := hstep p' hp'W
  have hrun : stageRunE E 𝔪 𝔟 ρ m g ℰ k ω r i = some ν₀ := by
    obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 hsome
    rw [hν₀, hu, Option.getD_some]
  set ν₁ := fixed_nu H0 E γ ρ ν₀ p' with hν₁
  have hrun' : stageRunE E 𝔪 𝔟 ρ m g ℰ k ω r (i + 1) = some ν₁ := by
    rw [stageRunE_succ E 𝔪 𝔟 ρ m g ℰ k ω r i hri, hrun, Option.bind_some]
    exact hs1
  have hd' : stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω r (i + 1) = baseData H0 E γ m.im p' ν₁ := by
    change baseData H0 E γ m.im p' ((stageRunE E 𝔪 𝔟 ρ m g ℰ k ω r (i + 1)).getD 0) = _
    rw [hrun', Option.getD_some]
  have hsome' : (stageRunE E 𝔪 𝔟 ρ m g ℰ k ω r (i + 1)).isSome := by rw [hrun']; rfl
  have hRd' : RootState (baseData H0 E γ m.im p' ν₁) := by
    rw [← hd']
    exact smoothWindow_rootState E 𝔪 𝔟 ρ m g ℰ k ω hs hk h𝔪 hY h𝔟 r (i + 1) (by omega) hir hsome'
  have hroot' : IsPositiveRoot (respHam' H0 p'.1) E (remVar γ p'.2) ν₁ :=
    passDiagData_posRoot hY _ _ hRd'
  refine ⟨hsome', ?_⟩
  rw [hd']
  set d := baseData H0 E γ m.im p ν₀ with hd
  set d' := baseData H0 E γ m.im p' ν₁ with hdd'
  -- the sizes
  have hl1 : 1 ≤ l := Nat.one_le_iff_ne_zero.mpr (NeZero.ne l)
  have hV1 : 1 ≤ V := (one_le_pow₀ (by exact_mod_cast hl1)).trans hlV
  have hV0 : 0 < V := by linarith
  set L := C₁ * V ^ A₁ with hL
  have hVA : 1 ≤ V ^ A₁ := Real.one_le_rpow hV1 (by linarith)
  have hL1 : 1 ≤ L := one_le_mul_of_one_le_of_one_le hC1 hVA
  have hρ1 : ρ ≤ 1 := by
    exact hρle.trans ((mul_le_mul (by norm_num) (Real.rpow_le_one_of_one_le_of_nonpos hV1
      (by norm_num)) (Real.rpow_nonneg hV0.le _) zero_le_one).trans_eq (one_mul 1))
  have hLt : L * t ≤ 1 := by
    have h1 : L * t ≤ L * (1 / C₁ * V ^ (-A₁) * ρ) :=
      mul_le_mul_of_nonneg_left hball.le (by linarith)
    have h2 : L * (1 / C₁ * V ^ (-A₁) * ρ) = ρ := by
      rw [hL, Real.rpow_neg hV0.le]
      have : V ^ A₁ ≠ 0 := by positivity
      field_simp
    linarith
  have ht1 : t ≤ 1 := le_trans (le_mul_of_one_le_left ht0 hL1) hLt
  -- the change of the resolvent
  have hG : ∀ a b, ‖d'.G a b - d.G a b‖ ≤ L * t := by
    intro a b
    obtain ⟨⟨-, hcd, hbd⟩, -⟩ := hexp 0 le_rfl a b
    have h1 := hWc.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
      (f := fun q => baseObsFn H0 E γ m.im ρ (fun d => fixed_G d 0) ν₀ q a b) (C := L)
      (fun q hq => ((hcd.contDiffAt (hWo.mem_nhds hq)).differentiableAt (by norm_num)))
      (fun q hq => by rw [← norm_iteratedFDeriv_one]; exact hbd q hq 1 (by norm_num)) hpW hp'W
    have e1 : baseObsFn H0 E γ m.im ρ (fun d => fixed_G d 0) ν₀ p' = d'.G := fixed_G_zero hRd'
    have e2 : baseObsFn H0 E γ m.im ρ (fun d => fixed_G d 0) ν₀ p = d.G := by
      change fixed_G (baseData H0 E γ m.im p (fixed_nu H0 E γ ρ ν₀ p)) 0 = _
      rw [hνp]
      exact fixed_G_zero hRd
    simp only [e1, e2] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by linarith))
    rw [Prod.norm_def]
    refine max_le ?_ ?_
    · change ‖gridX g γ (i + 1) ω - gridX g γ i ω‖ ≤ _
      linarith
    · change ‖gridTime g (i + 1) - gridTime g i‖ ≤ _
      rw [Real.norm_of_nonneg hs0]; linarith
  have hdν : ∀ x, ‖ν₁ x - ν₀ x‖ ≤ V * (L * t) := fun x => by
    have h1 := hG x x
    rw [ps_diag hRd, ps_diag hRd'] at h1
    change ‖ν₁ x / (m.im : ℂ) - ν₀ x / (m.im : ℂ)‖ ≤ _ at h1
    rw [← sub_div, norm_div, Complex.norm_real, Real.norm_of_nonneg hY.le, div_le_iff₀ hY] at h1
    refine h1.trans ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right hYV (mul_nonneg (by linarith) ht0)
  -- the width
  set β := remVar γ p.2 with hβd
  set β' := remVar γ p'.2 with hβd'
  have hβ' : β = Real.exp (gridTime g (i + 1) - gridTime g i) * β' := by
    simp only [hβd, hβd', remVar, hp, hp']
    rw [mul_left_comm, ← Real.exp_add]
    congr 2; ring
  have hβ'0 : 0 < β' := mul_pos hγ (Real.exp_pos _)
  have hββ : β' ≤ β := by
    rw [hβ']; exact le_mul_of_one_le_left hβ'0.le (Real.one_le_exp hs0)
  have hβV' : β ≤ V := by
    refine le_trans ?_ hγV
    simp only [hβd, remVar]
    exact mul_le_of_le_one_right hγ.le (Real.exp_le_one_iff.2
      (by linarith [stb_time_nonneg g i]))
  have hexp2 : Real.exp (gridTime g (i + 1) - gridTime g i) ≤ 1 + 2 * t := by
    have h1 : gridTime g (i + 1) - gridTime g i ≤ t := by linarith
    have h2 := Real.abs_exp_sub_one_le (x := gridTime g (i + 1) - gridTime g i)
      (by rw [abs_of_nonneg hs0]; linarith)
    rw [abs_of_nonneg hs0] at h2
    linarith [(abs_le.1 h2).2]
  have hη : 8 * C₁ * V ^ (A₁ + 4) * t = 8 * V ^ 4 * (L * t) := by
    rw [Real.rpow_add hV0, hL]
    norm_num
    ring
  have hLt0 : 0 ≤ L * t := mul_nonneg (by linarith) ht0
  have htL : t ≤ L * t := le_mul_of_one_le_left ht0 hL1
  have hV4 : ∀ j : ℕ, j ≤ 4 → V ^ j ≤ V ^ 4 := fun j hj => pow_le_pow_right₀ hV1 hj
  have hV41 : 1 ≤ V ^ 4 := one_le_pow₀ hV1
  rw [hη]
  refine ⟨hRd, hRd', Eq.trans (b := 1 / (γ * m.im)) rfl rfl, ?_, ?_, fun x => (m.im : ℂ) * (((gridX g γ (i + 1) ω x -
    gridX g γ i ω x : ℝ) : ℂ) - ((β' : ℂ) * ν₁ x - (β : ℂ) * ν₀ x)), ?_, fun x => ?_⟩
  · exact mul_le_mul_of_nonneg_left hββ (sq_nonneg _)
  · change m.im ^ 2 * β ≤ (1 + 8 * V ^ 4 * (L * t)) * (m.im ^ 2 * β')
    rw [hβ']
    have h1 : 1 + 2 * t ≤ 1 + 8 * V ^ 4 * (L * t) := by nlinarith
    have h2 : 0 ≤ m.im ^ 2 * β' := by positivity
    calc _ = Real.exp (gridTime g (i + 1) - gridTime g i) * (m.im ^ 2 * β') := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (hexp2.trans h1) h2
  · rw [hd, hdd', ps_base_inv hY hroot, ps_base_inv hY hroot', ← hβd, ← hβd']
    ext a b
    simp only [fieldPencil, respHam', hp, hp', Matrix.smul_apply, Matrix.add_apply,
      Matrix.sub_apply, Matrix.diagonal_apply, smul_eq_mul]
    split_ifs with hab
    · subst hab; push_cast; ring
    · ring
  · have h1 : ‖((gridX g γ (i + 1) ω x - gridX g γ i ω x : ℝ) : ℂ)‖ ≤ t := by
      rw [Complex.norm_real]
      have := norm_le_pi_norm (gridX g γ (i + 1) ω - gridX g γ i ω) x
      rw [Pi.sub_apply] at this
      linarith
    have h2 : ‖(β' : ℂ) * ν₁ x - (β : ℂ) * ν₀ x‖ ≤ V * (V * (L * t)) + V * (2 * t) * V := by
      have e1 : (β' : ℂ) * ν₁ x - (β : ℂ) * ν₀ x =
          (β' : ℂ) * (ν₁ x - ν₀ x) + ((β' - β : ℝ) : ℂ) * ν₀ x := by push_cast; ring
      rw [e1]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hβ'0.le]
        exact mul_le_mul (hββ.trans hβV') (hdν x) (norm_nonneg _) hV0.le
      · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm,
          abs_of_nonneg (sub_nonneg.2 hββ)]
        refine mul_le_mul ?_ ?_ (norm_nonneg _) (by positivity)
        · have h3 : β - β' ≤ 2 * t * β' := by
            have := mul_le_mul_of_nonneg_right hexp2 hβ'0.le
            linarith
          refine h3.trans ?_
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_right (hββ.trans hβV') (by linarith)
        · linarith [hν4 x]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hY.le]
    calc _ ≤ V * (t + (V * (V * (L * t)) + V * (2 * t) * V)) :=
          mul_le_mul hYV ((norm_sub_le _ _).trans (add_le_add h1 h2)) (norm_nonneg _) hV0.le
      _ = V ^ 1 * t + V ^ 3 * (L * t) + 2 * V ^ 3 * t := by ring
      _ ≤ V ^ 4 * (L * t) + V ^ 4 * (L * t) + 2 * V ^ 4 * (L * t) := by
          have := hV4 1 (by norm_num)
          have := hV4 3 (by norm_num)
          gcongr
      _ ≤ _ := by nlinarith

end Run

/-! ### The first start and the joins from the stopped bundle -/

section Bundle

variable {l : ℕ} [NeZero l]

/-- The allowance after a join is `16` times the allowance before it, for stages of length at least
`2000 log 16`. -/
theorem pair_cap_join {B0' K i j s : ℝ} (h : 2000 * Real.log 16 ≤ s - i) :
    pairCap B0' K s j s = 16 * pairCap B0' K i j s := by
  rw [pair_cap_end h, pair_cap_start]

/-- The allowance at the first stage start `j` is at least `K^{.17}`. -/
theorem pair_cap_ge {B0' K i j : ℝ} (hB : 0 ≤ B0') (hK : 0 ≤ K) :
    K ^ (0.17 : ℝ) ≤ pairCap B0' K i j j := by
  have h1 : 0 ≤ K ^ (0.17 : ℝ) := Real.rpow_nonneg hK _
  unfold pairCap
  rw [sub_self, mul_zero, neg_zero, Real.exp_zero, mul_one]
  calc K ^ (0.17 : ℝ) ≤ 1 * (B0' + K ^ (0.17 : ℝ)) := by linarith
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)

/-- Over one step inside a stage the ramp grows more slowly than the length scale:
`ζ(s')√h' ≤ ζ(s)√h`. -/
theorem pair_zeta_step {d d' : RespData l} {ζm s₁ s s' : ℝ} (hζ : 0 ≤ ζm) (hss : s ≤ s')
    (h : d'.h = Real.exp (-(s' - s)) * d.h) :
    zetaRamp ζm s₁ s' * Real.sqrt d'.h ≤ zetaRamp ζm s₁ s * Real.sqrt d.h := by
  have h1 := (pair_zeta_rate hζ s₁ hss).2
  have h2 : Real.sqrt d'.h = Real.exp (-(s' - s) / 2) * Real.sqrt d.h := by
    rw [h, Real.sqrt_mul (Real.exp_pos _).le, ← Real.exp_half]
  have h0 : 0 ≤ zetaRamp ζm s₁ s := le_min zero_le_one (mul_nonneg hζ (Real.exp_pos _).le)
  rw [h2]
  calc _ ≤ Real.exp ((s' - s) / 16) * zetaRamp ζm s₁ s *
        (Real.exp (-(s' - s) / 2) * Real.sqrt d.h) := by gcongr
    _ = Real.exp ((s' - s) / 16 + -(s' - s) / 2) * (zetaRamp ζm s₁ s * Real.sqrt d.h) := by
        rw [Real.exp_add]; ring
    _ ≤ 1 * (zetaRamp ζm s₁ s * Real.sqrt d.h) := by
        refine mul_le_mul_of_nonneg_right (Real.exp_le_one_iff.2 ?_) (by positivity)
        linarith
    _ = _ := one_mul _

/-- The field and the inverse at a state of the stopped bundle: `|y − 1| ≤ 1/4`,
`‖𝒮‖_{L²(c)} ≤ 4/3` and the node condition of the grid step. -/
theorem pair_bundle_state {t2 : Tier2} {t4 : Tier4} {t6 : Tier6} {t8 : Tier8} {c : Ctx} {Δ : ℝ}
    {Fam : Set (Site l → ℝ)} {Mo : ℕ} {d₀ : RespData l} {c₀ : ℝ} {m : ℂ} {dF : RespData l} {sF : ℝ}
    {d : RespData l} {s : ℝ} (hB : ProvBundleF t2 t4 t6 t8 c Δ Fam Mo d₀ c₀ m dF sF d s)
    (hd : RootState d) (hm : 0 < m.im) (hΔ : Δ ≤ 1 / 4) (hb0 : 0 < c.𝔟)
    (hq : c.𝔟 ^ (-(dExp / 10000)) ≤ 1 / 4) :
    (∀ x, |d.y x - 1| ≤ 1 / 4) ∧ InvBound d (4 / 3) ∧ fixed_Good m d := by
  obtain ⟨hO, -⟩ := hB
  obtain ⟨hν, -, -, hQ, -⟩ := hO
  have hh : 0 < d.h := div_pos hd.1 hd.2.1
  have hQ4 : OpNormLe (analyticQ d.G d.β) (1 / 4) := fun v =>
    (hQ v).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (Real.rpow_nonneg hb0.le _) hq 2)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  refine ⟨fun x => ?_, (invBound_iff_opNormLe d (4 / 3) hh (pair_ward d hd).1).mpr
    (stp_invCap hQ4), hQ4, fun x => (hν x).trans (hΔ.trans (by norm_num))⟩
  have h1 := (Complex.abs_im_le_norm _).trans ((hν x).trans hΔ)
  rw [Complex.sub_im, Complex.div_ofReal_im, div_self hm.ne'] at h1
  exact h1

/-- §14.9: the moments `∫H₁^pD²` of the **polynomial** weight at a state of the stopped bundle, at
the length factor `1`: at most `2^{p+1}δ_{l'}^{−pk}Q` for an order `l'` of the fourth tests with
`pk ≤ 4l'`. The constant does not depend on the parameters of the exponential weight. -/
theorem pair_bundle_moment_poly {t2 : Tier2} {t4 : Tier4} {t6 : Tier6} {t8 : Tier8} {c : Ctx}
    {Δ : ℝ} {Fam : Set (Site l → ℝ)} {Mo : ℕ} {d₀ : RespData l} {c₀ : ℝ} {m : ℂ} {dF : RespData l}
    {sF : ℝ} {d : RespData l} {s δ b Q : ℝ} {p k l' : ℕ}
    (hB : ProvBundleF t2 t4 t6 t8 c Δ Fam Mo d₀ c₀ m dF sF d s) (hl' : 100 ≤ l')
    (hl'M : l' ≤ fourthMax t4 Mo) (hk : p * k ≤ 4 * l') (hδl : 0 < t4.δl l') (hδl1 : t4.δl l' ≤ 1)
    (hb : 0 < b) (hd : RootState d) (hs : c.j30 ≤ s) (hcap : capLen c.𝔟 c.s₀ s = 1)
    (hBQ : c.B s ≤ Q) (hB4 : rowB4 c.𝔪 c.j30 s ≤ Q) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) (x : Site l) :
    ∑ z, d.mass z * pair_H δ 0 b k (d.rho x z) ^ p * d.D x z ^ 2 ≤
      2 ^ (p + 1) / t4.δl l' ^ (p * k) * Q := by
  obtain ⟨m1, m2, -⟩ := pair_bundle_moments hB hs hcap hBQ hB4
  have hc := (pair_ward d hd).2.1
  set dl := t4.δl l'
  have key : ∀ r : ℝ, 0 ≤ r →
      pair_H δ 0 b k r ^ p ≤ 2 ^ p / dl ^ (p * k) * (1 + (dl * r) ^ (4 * l')) := by
    intro r hr
    have e : pair_H δ 0 b k r = 1 + (δ * r) ^ k := by
      rw [pair_H, pair_W_zero hb.ne']; rfl
    have hy0 : 0 ≤ dl * r := by positivity
    have h1 : dl ^ k * (1 + (δ * r) ^ k) ≤ 2 * max 1 (dl * r) ^ k := by
      have h2 : dl ^ k ≤ max 1 (dl * r) ^ k :=
        pow_le_pow_left₀ hδl.le (hδl1.trans (le_max_left _ _)) k
      have h3 : dl ^ k * (δ * r) ^ k ≤ max 1 (dl * r) ^ k := by
        rw [← mul_pow]
        refine pow_le_pow_left₀ (by positivity) (le_trans ?_ (le_max_right 1 (dl * r))) k
        calc dl * (δ * r) = δ * (dl * r) := by ring
          _ ≤ 1 * (dl * r) := by gcongr
          _ = _ := one_mul _
      linarith
    have h4 := pow_le_pow_left₀ (by positivity) h1 p
    have h5 : (max 1 (dl * r) ^ k) ^ p ≤ 1 + (dl * r) ^ (4 * l') := by
      rw [← pow_mul, mul_comm k p]
      rcases le_total (dl * r) 1 with h | h
      · rw [max_eq_left h, one_pow]
        have : 0 ≤ (dl * r) ^ (4 * l') := by positivity
        linarith
      · rw [max_eq_right h]
        have := pow_le_pow_right₀ h hk
        linarith
    rw [e, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    calc _ = (dl ^ k * (1 + (δ * r) ^ k)) ^ p := by
          rw [mul_pow (dl ^ k), ← pow_mul, mul_comm k p]; ring
      _ ≤ (2 * max 1 (dl * r) ^ k) ^ p := h4
      _ = 2 ^ p * (max 1 (dl * r) ^ k) ^ p := mul_pow _ _ _
      _ ≤ _ := by gcongr
  calc _ ≤ ∑ z, 2 ^ p / dl ^ (p * k) * (d.mass z * d.D x z ^ 2 +
        d.mass z * (dl * d.rho x z) ^ (4 * l') * d.D x z ^ 2) := by
        refine Finset.sum_le_sum fun z _ => ?_
        have := mul_le_mul_of_nonneg_left (key _ (pair_rho_nonneg d x z))
          (mul_nonneg (hc z).le (sq_nonneg (d.D x z)))
        linarith
    _ ≤ 2 ^ p / dl ^ (p * k) * (Q + Q) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib]
        have := m1 x
        have := m2 l' hl' hl'M x
        gcongr
    _ = _ := by rw [pow_succ]; ring

/-- §14.9: the moments `∫H₁^pD²` of the exponential weight at a state of the stopped bundle, at
the length factor `1`, for `pk < 4l'` and `δ₁` small after the parameters of the row weight of
(14.12) [wa:decline]. The constants `δ_*` and `C` depend only on `p, k, l'`, the row-weight
parameters `δ, τ, b` and `δ_{l'}`. -/
theorem pair_bundle_moment_exp {δR τ b dl : ℝ} {p k l' : ℕ} (hl' : 100 ≤ l')
    (hk : p * k < 4 * l') (hδR : 0 < δR) (hδl : 0 < dl) (hδl1 : dl ≤ 1)
    (hb : 0 < b) (hτ : 0 < τ) :
    ∃ δs C : ℝ, 0 < δs ∧ 0 < C ∧ ∀ (l : ℕ) [NeZero l] (t2 : Tier2) (t4 : Tier4) (t6 : Tier6)
      (t8 : Tier8) (c : Ctx)
      (Δ : ℝ) (Fam : Set (Site l → ℝ)) (Mo : ℕ) (d₀ : RespData l) (c₀ : ℝ) (m : ℂ)
      (dF : RespData l) (sF : ℝ) (d : RespData l) (s δ ζ Q : ℝ),
      t6.δR = δR → t6.τ = τ → t6.bS = b → t4.δl l' = dl →
      ProvBundleF t2 t4 t6 t8 c Δ Fam Mo d₀ c₀ m dF sF d s → l' ≤ fourthMax t4 Mo →
      RootState d → c.j30 ≤ s → capLen c.𝔟 c.s₀ s = 1 → c.B s ≤ Q → rowB4 c.𝔪 c.j30 s ≤ Q →
      0 ≤ δ → δ ≤ δs → 0 ≤ ζ → ζ ≤ zetaRamp t6.ζm sF s →
      ∀ x, ∑ z, d.mass z * pair_H δ ζ t6.bS k (d.rho x z) ^ p * d.D x z ^ 2 ≤ C * Q := by
  obtain ⟨δs, C, hδs, hC, h⟩ := pair_moment (p := p) (k := k) (N := 4 * l') hk hδR hδl hδl1 hb hτ
  refine ⟨δs, C, hδs, hC, ?_⟩
  intro l _ t2 t4 t6 t8 c Δ Fam Mo d₀ c₀ m dF sF d s δ ζ Q e1 e2 e3 e4 hB hl'M hd hs hcap hBQ hB4
    hδ hδs' hζ hζ' x
  subst e1 e2 e3 e4
  obtain ⟨m1, m2, m3⟩ := pair_bundle_moments hB hs hcap hBQ hB4
  exact h l d x δ ζ _ Q (fun z => ((pair_ward d hd).2.1 z).le) hδ hδs' hζ hζ' (m1 x)
    (m2 l' hl' hl'M x) (m3 x)

/-- §14.9, the state before the first join `t(k_{j'}) = j ≥ 31Λ`: one grid step after a state with
`∫H₁^{40}D² ≤ Q`, for `K` large after `Q`, the pair line (14.18) [wa:pair] holds with the allowance
`A₀(j)`, for every start `i` of its first factor and every floor `B'₀ ≥ 0`. -/
theorem pair_start_step (Q : ℝ) (hQ : 0 ≤ Q) : ∃ K₀ : ℝ, 1 ≤ K₀ ∧ ∀ (l : ℕ) [NeZero l]
    (d d' : RespData l) (η δ ζ ζ' b C₀ V B0' i j : ℝ) (k : ℕ),
    Pair_Grid d d' η δ ζ b 40 k C₀ Q V → 0 ≤ ζ' → ζ' * Real.sqrt d'.h ≤ ζ * Real.sqrt d.h →
    K₀ ≤ d'.m → 0 ≤ B0' → PairLine d' (pair_W δ ζ' b k) (pairCap B0' d'.m i j j) := by
  obtain ⟨K₀, hK₀, h⟩ := pair_first_start (256 * (Q + 1)) (by positivity)
  refine ⟨K₀, hK₀, ?_⟩
  intro l _ d d' η δ ζ ζ' b C₀ V B0' i j k T hζ' hζζ hK hB
  exact h l d' δ ζ' b _ k T.near.root' (fun x => by linarith [(abs_le.1 (T.pair_y x).2.1).2])
    T.δ_mem.1 hζ' T.b_mem.1 (T.pair_moment_step hζ' hζζ) hK (pair_cap_ge hB T.near.root'.2.1.le)

end Bundle

end Anderson2D.Stage
