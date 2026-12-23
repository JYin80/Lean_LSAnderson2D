module

public import Anderson2D.Unif.Dynamics
public import Anderson2D.Return.PathDet
public import Anderson2D.Return.JointSteps
public import Anderson2D.Return.Joint
public import Anderson2D.Unif.Uniform

/-!
# One step of the relative norms

The relative one-step bounds behind (10.6) for a real input.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Return Anderson2D.Unif

noncomputable section

namespace Anderson2D.RLists

/-! ### Conditional moments -/

section Moments

variable {Ω : Type*} {m m0 : MeasurableSpace Ω} {μ : Measure Ω}

/-- A measurable function with an a.e. bounded modulus is integrable. -/
private theorem relStep_int [IsFiniteMeasure μ] {X : Ω → ℝ} (hX : AEStronglyMeasurable X μ)
    (C : ℝ) (h : ∀ᵐ ω ∂μ, |X ω| ≤ C) : Integrable X μ :=
  Integrable.of_bound hX C (h.mono fun ω hω => by rwa [Real.norm_eq_abs])

/-- Sums of integrable functions with known conditional expectations. -/
private theorem relStep_add {X Y x y : Ω → ℝ} (hX : Integrable X μ ∧ μ[X | m] =ᵐ[μ] x)
    (hY : Integrable Y μ ∧ μ[Y | m] =ᵐ[μ] y) :
    Integrable (fun ω => X ω + Y ω) μ ∧
      μ[fun ω => X ω + Y ω | m] =ᵐ[μ] fun ω => x ω + y ω := by
  refine ⟨hX.1.add hY.1, ?_⟩
  filter_upwards [condExp_add hX.1 hY.1 m, hX.2, hY.2] with ω h1 h2 h3
  change μ[X + Y | m] ω = _
  rw [h1, Pi.add_apply, h2, h3]

/-- Differences of integrable functions with known conditional expectations. -/
private theorem relStep_sub {X Y x y : Ω → ℝ} (hX : Integrable X μ ∧ μ[X | m] =ᵐ[μ] x)
    (hY : Integrable Y μ ∧ μ[Y | m] =ᵐ[μ] y) :
    Integrable (fun ω => X ω - Y ω) μ ∧
      μ[fun ω => X ω - Y ω | m] =ᵐ[μ] fun ω => x ω - y ω := by
  refine ⟨hX.1.sub hY.1, ?_⟩
  filter_upwards [condExp_sub hX.1 hY.1 m, hX.2, hY.2] with ω h1 h2 h3
  change μ[X - Y | m] ω = _
  rw [h1, Pi.sub_apply, h2, h3]

/-- A bounded factor measurable for the past leaves the conditional expectation. -/
private theorem relStep_mul (hm : m ≤ m0) {a X x : Ω → ℝ} (ha : StronglyMeasurable[m] a)
    (C : ℝ) (haC : ∀ ω, |a ω| ≤ C) (hX : Integrable X μ ∧ μ[X | m] =ᵐ[μ] x) :
    Integrable (fun ω => a ω * X ω) μ ∧
      μ[fun ω => a ω * X ω | m] =ᵐ[μ] fun ω => a ω * x ω := by
  have hai : Integrable (fun ω => a ω * X ω) μ :=
    hX.1.bdd_mul (c := C) (ha.mono hm).aestronglyMeasurable
      (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact haC ω)
  refine ⟨hai, ?_⟩
  filter_upwards [condExp_mul_of_stronglyMeasurable_left ha hai hX.1, hX.2] with ω h1 h2
  change μ[a * X | m] ω = _
  rw [h1, Pi.mul_apply, h2]

/-- A bounded function measurable for the past is its own conditional expectation. -/
private theorem relStep_past [IsFiniteMeasure μ] (hm : m ≤ m0) {a : Ω → ℝ}
    (ha : StronglyMeasurable[m] a) (C : ℝ) (haC : ∀ᵐ ω ∂μ, |a ω| ≤ C) :
    Integrable a μ ∧ μ[a | m] =ᵐ[μ] a := by
  have hi : Integrable a μ := relStep_int (ha.mono hm).aestronglyMeasurable C haC
  exact ⟨hi, (condExp_of_stronglyMeasurable hm ha hi).symm ▸ Filter.EventuallyEq.rfl⟩

/-- The conditional variance of a bounded function is the conditional second moment minus the
square of the conditional mean. -/
private theorem relStep_var [IsProbabilityMeasure μ] (hm : m ≤ m0) {X : Ω → ℝ}
    (hX : Measurable X) (C : ℝ) (hXC : ∀ ω, |X ω| ≤ C) :
    μ[fun ω => (X ω - μ[X | m] ω) ^ 2 | m] =ᵐ[μ]
      fun ω => μ[fun ω => X ω ^ 2 | m] ω - μ[X | m] ω ^ 2 := by
  set c := μ[X | m] with hcdef
  have hcb : ∀ᵐ ω ∂μ, |c ω| ≤ C := ae_bdd_abs_condExp_of_ae_bdd_abs (ae_of_all _ hXC)
  have hcs : StronglyMeasurable[m] c := stronglyMeasurable_condExp
  have hC0 : 0 ≤ C := by
    obtain ⟨ω⟩ := nonempty_of_isProbabilityMeasure μ
    exact (abs_nonneg _).trans (hXC ω)
  have hXi : Integrable X μ := relStep_int hX.aestronglyMeasurable C (ae_of_all _ hXC)
  have hX2 : Integrable (fun ω => X ω ^ 2) μ :=
    relStep_int (hX.pow_const 2).aestronglyMeasurable (C ^ 2) (ae_of_all _ fun ω => by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hXC ω) 2)
  have hcX : Integrable (fun ω => c ω * X ω) μ :=
    hXi.bdd_mul (c := C) (hcs.mono hm).aestronglyMeasurable
      (hcb.mono fun ω hω => by rwa [Real.norm_eq_abs])
  have hc2 : Integrable (fun ω => c ω ^ 2) μ :=
    relStep_int ((hcs.mono hm).aestronglyMeasurable.pow 2) (C ^ 2) (hcb.mono fun ω hω => by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hω 2)
  have e : (fun ω => (X ω - c ω) ^ 2) =
      fun ω => (X ω ^ 2 - 2 * (c ω * X ω)) + c ω ^ 2 := by
    funext ω; ring
  have h3 := condExp_smul (μ := μ) (2 : ℝ) (fun ω => c ω * X ω) m
  have h4 := condExp_mul_of_stronglyMeasurable_left (μ := μ) (m := m) (f := c) (g := X)
    hcs hcX hXi
  have h5 := (relStep_past hm (a := fun ω => c ω ^ 2) (hcs.pow 2) (C ^ 2)
    (hcb.mono fun ω hω => by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hω 2)).2
  have h2X : Integrable (fun ω => 2 * (c ω * X ω)) μ := hcX.const_mul 2
  have h1 := relStep_add (relStep_sub (m := m) (μ := μ) (X := fun ω => X ω ^ 2)
    (Y := fun ω => 2 * (c ω * X ω)) ⟨hX2, Filter.EventuallyEq.rfl⟩
    ⟨h2X, Filter.EventuallyEq.rfl⟩) ⟨hc2, Filter.EventuallyEq.rfl⟩
  rw [e]
  filter_upwards [h1.2, h3, h4, h5] with ω a1 a3 a4 a5
  have e3 : μ[fun ω => 2 * (c ω * X ω) | m] ω = 2 * μ[fun ω => c ω * X ω | m] ω := a3
  have e4 : μ[fun ω => c ω * X ω | m] ω = c ω * c ω := a4
  rw [a1, e3, e4, a5]
  ring

/-- On a past event `B`, a factor `ρ` measurable for the past and bounded on `B` leaves the
conditional expectation of `Y = ρT`. -/
private theorem relStep_pull (hm : m ≤ m0) {B : Set Ω} (hB : MeasurableSet[m] B) {ρ : Ω → ℝ}
    (hρ : Measurable[m] ρ) (M : ℝ) (hρM : ∀ ω ∈ B, |ρ ω| ≤ M) {Y T : Ω → ℝ}
    (hY : Integrable Y μ) (hT : Integrable T μ) (h : ∀ᵐ ω ∂μ, ω ∈ B → Y ω = ρ ω * T ω) :
    ∀ᵐ ω ∂μ, ω ∈ B → μ[Y | m] ω = ρ ω * μ[T | m] ω := by
  have h1 := condExp_indicator (m := m) hY hB
  have h2 : B.indicator Y =ᵐ[μ] fun ω => B.indicator ρ ω * B.indicator T ω := by
    filter_upwards [h] with ω hω
    by_cases hb : ω ∈ B
    · rw [Set.indicator_of_mem hb, Set.indicator_of_mem hb, Set.indicator_of_mem hb, hω hb]
    · rw [Set.indicator_of_notMem hb, Set.indicator_of_notMem hb, zero_mul]
  have h3 := condExp_congr_ae (m := m) h2
  have hρs : StronglyMeasurable[m] (B.indicator ρ) := (hρ.indicator hB).stronglyMeasurable
  have h4 := relStep_mul (μ := μ) hm hρs (max M 0) (fun ω => by
    by_cases hb : ω ∈ B
    · rw [Set.indicator_of_mem hb]; exact (hρM ω hb).trans (le_max_left _ _)
    · rw [Set.indicator_of_notMem hb, abs_zero]; exact le_max_right _ _)
    ⟨hT.indicator (hm _ hB), condExp_indicator (m := m) hT hB⟩
  filter_upwards [h1, h3, h4.2] with ω a1 a3 a4 hω
  have e := a3
  rw [a1, a4, Set.indicator_of_mem hω, Set.indicator_of_mem hω, Set.indicator_of_mem hω] at e
  exact e

end Moments

/-! ### The two forms on a guard state -/

section State

variable {l : ℕ} [NeZero l]

/-- On a guard state with field cap `V = L²` the form `R(ξ) = ‖RGξ‖₂²` is at most `3V⁶` for
`‖ξ‖₂ ≤ 1`, and `1 ≤ 60V^{2a+9}R(ξ)` for `‖ξ‖₂ = 1`, for a base matrix of norm at most
`V^a`. -/
private theorem relStep_quad {H0 : Matrix (Site l) (Site l) ℂ} {E γ V s a : ℝ} {Z : Site l → ℝ}
    (hH : RealSym H0) (hop : OpNormLe H0 (V ^ a)) (ha : 0 ≤ a) (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    (hV : 1 ≤ V) (hγV : 1 / γ ≤ V) (hcard : (Fintype.card (Site l) : ℝ) = V) (hs0 : 0 ≤ s)
    (hsV : s ≤ 1 + Real.log V) (hp : (Z, s) ∈ rootDomain' H0 E γ)
    (hcap : FieldCap (stateData' H0 E γ (Z, s)) V) (ξ : Site l → ℂ) :
    (∑ x, ‖ξ x‖ ^ 2 ≤ 1 → Rq (stateData' H0 E γ (Z, s)) ξ ≤ 3 * V ^ 6) ∧
      (∑ x, ‖ξ x‖ ^ 2 = 1 → 1 ≤ 60 * V ^ (2 * a + 9) * Rq (stateData' H0 E γ (Z, s)) ξ) := by
  obtain ⟨-, hβ, hν, hG, -⟩ := dynGenR_state H0 E γ Z s hH hγ hp
  obtain ⟨hHh, -⟩ := dynGenR_ham H0 hH Z
  obtain ⟨d, hd⟩ : ∃ d, d = stateData' H0 E γ (Z, s) := ⟨_, rfl⟩
  have hβe : d.β = γ * Real.exp (-s) := by rw [hd]; rfl
  rw [← hd] at hβ hν hG hcap ⊢
  have hV0 : 0 < V := by linarith
  have hy : ∀ x, 0 < d.y x := fun x => hν.2.2 x
  have hβ1 : d.β ≤ 1 := by
    rw [hβe]
    have := Real.exp_le_one_iff.2 (neg_nonpos.2 hs0)
    have h := mul_le_mul hγ1 this (Real.exp_pos _).le zero_le_one
    rwa [one_mul] at h
  have hβV : 1 ≤ 3 * V ^ 2 * d.β := by
    have h1 : 1 ≤ γ * V := by
      have := (div_le_iff₀ hγ).1 hγV
      linarith
    have h2 : 1 ≤ 3 * V * Real.exp (-s) := by
      have h3 : Real.exp (-(1 + Real.log V)) ≤ Real.exp (-s) :=
        Real.exp_le_exp.2 (by linarith)
      rw [neg_add, Real.exp_add, Real.exp_neg (Real.log V), Real.exp_log hV0] at h3
      have h4 : 1 / 3 ≤ Real.exp (-1) := by
        rw [Real.exp_neg, one_div]
        exact inv_anti₀ (Real.exp_pos _) (le_of_lt (Real.exp_one_lt_d9.trans (by norm_num)))
      have h5 : 1 / 3 * V⁻¹ ≤ Real.exp (-s) :=
        (mul_le_mul_of_nonneg_right h4 (inv_nonneg.2 hV0.le)).trans h3
      have h6 := mul_le_mul_of_nonneg_left h5 (by linarith : (0 : ℝ) ≤ 3 * V)
      have e : 3 * V * (1 / 3 * V⁻¹) = 1 := by field_simp
      linarith
    rw [hβe]
    have := mul_le_mul h1 h2 zero_le_one (mul_nonneg hγ.le hV0.le)
    nlinarith
  have hyl : ∀ x, 1 ≤ V * d.y x := fun x => by
    have h1 : 1 / d.y x ≤ V := (le_add_of_nonneg_left (norm_nonneg _)).trans (hcap x)
    have := (div_le_iff₀ (hy x)).1 h1
    linarith
  have hνV : ∀ x, ‖d.ν x‖ ≤ V := fun x =>
    (le_add_of_nonneg_right (one_div_pos.2 (hy x)).le).trans (hcap x)
  have hyu : ∀ x, d.y x ≤ V := fun x => (Complex.im_le_norm _).trans (hνV x)
  have hPG : fieldPencil (respHam' H0 Z) E d.β d.ν * d.G = 1 := by
    rw [hG]; exact mul_nonsing_inv _ hν.1
  have hGx : ∀ x, d.G x x = d.ν x := fun x => by rw [hG]; exact (hν.2.1 x).symm
  -- the Ward identity bounds the columns of `G`
  have hHs : (respHam' H0 Z - (E : ℂ) • (1 : Matrix (Site l) (Site l) ℂ)).IsHermitian :=
    hHh.sub (isHermitian_one.smul (show IsSelfAdjoint (E : ℂ) from Complex.conj_ofReal E))
  have hGK : (respHam' H0 Z - (E : ℂ) • (1 : Matrix (Site l) (Site l) ℂ) -
      diagonal (fun z => (d.β : ℂ) * d.ν z)) * d.G = 1 := by
    have e : fieldPencil (respHam' H0 Z) E d.β d.ν = respHam' H0 Z -
        (E : ℂ) • (1 : Matrix (Site l) (Site l) ℂ) - diagonal (fun z => (d.β : ℂ) * d.ν z) := by
      rw [fieldPencil, ← diagonal_smul]
      rfl
    rw [← e]
    exact hPG
  have hcol : ∀ x, ∑ z, ‖d.G z x‖ ^ 2 ≤ 3 * V ^ 4 := by
    intro x
    have hw := Anderson2D.Ward.weighted_column hHs hGK x
    have him : ∀ z, ((d.β : ℂ) * d.ν z).im = d.β * d.y z := fun z => Complex.im_ofReal_mul _ _
    simp only [him] at hw
    have h1 : d.β * ∑ z, ‖d.G z x‖ ^ 2 ≤ V * ∑ z, d.β * d.y z * ‖d.G z x‖ ^ 2 := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun z _ => ?_
      have h2 := mul_le_mul_of_nonneg_left (hyl z)
        (mul_nonneg hβ.le (sq_nonneg ‖d.G z x‖))
      linarith
    have h3 : (d.G x x).im ≤ V := by rw [hGx]; exact hyu x
    rw [← hw] at h1
    have h4 := h1.trans (mul_le_mul_of_nonneg_left h3 hV0.le)
    have h5 := mul_le_mul_of_nonneg_left hβV
      (Finset.sum_nonneg fun z (_ : z ∈ Finset.univ) => sq_nonneg ‖d.G z x‖)
    have h6 := mul_le_mul_of_nonneg_left h4 (by positivity : (0 : ℝ) ≤ 3 * V ^ 2)
    nlinarith
  obtain ⟨u, hu⟩ : ∃ u : Site l → ℂ, u = d.G *ᵥ ξ := ⟨_, rfl⟩
  have hR : Rq d ξ = ∑ x, d.β * d.y x * ‖u x‖ ^ 2 := by
    rw [hu]
    unfold Rq l2sq
    exact Finset.sum_congr rfl fun x _ => dynGenR_RG_sq d hβ.le hy ξ x
  refine ⟨fun hξ => ?_, fun hξ => ?_⟩
  · have hux : ∀ x, ‖u x‖ ^ 2 ≤ (∑ z, ‖d.G x z‖ ^ 2) * ∑ z, ‖ξ z‖ ^ 2 := by
      intro x
      have h1 : ‖u x‖ ≤ ∑ z, ‖d.G x z‖ * ‖ξ z‖ := by
        rw [hu]
        refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun z _ => norm_mul _ _)
      exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans
        (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)
    have hsum : ∑ x, ‖u x‖ ^ 2 ≤ 3 * V ^ 5 := by
      have h1 : ∑ x, ∑ z, ‖d.G x z‖ ^ 2 ≤ ∑ _z : Site l, 3 * V ^ 4 := by
        rw [Finset.sum_comm]
        exact Finset.sum_le_sum fun z _ => hcol z
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard] at h1
      have h2 : ∑ x, ‖u x‖ ^ 2 ≤ ∑ x, ∑ z, ‖d.G x z‖ ^ 2 := by
        refine Finset.sum_le_sum fun x _ => (hux x).trans ?_
        exact mul_le_of_le_one_right (Finset.sum_nonneg fun _ _ => sq_nonneg _) hξ
      calc _ ≤ V * (3 * V ^ 4) := h2.trans h1
        _ = 3 * V ^ 5 := by ring
    have h3 : Rq d ξ ≤ V * ∑ x, ‖u x‖ ^ 2 := by
      rw [hR, Finset.mul_sum]
      refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      calc d.β * d.y x ≤ 1 * V := mul_le_mul hβ1 (hyu x) (hy x).le zero_le_one
        _ = V := one_mul V
    calc Rq d ξ ≤ V * (3 * V ^ 5) := h3.trans (mul_le_mul_of_nonneg_left hsum hV0.le)
      _ = 3 * V ^ 6 := by ring
  · -- the pencil is `H₀` plus a diagonal of size `3V^{a+3}`
    obtain ⟨A, hA⟩ : ∃ A, A = V ^ a := ⟨_, rfl⟩
    have hA1 : 1 ≤ A := hA ▸ Real.one_le_rpow hV ha
    have hA0 : 0 ≤ A := zero_le_one.trans hA1
    rw [← hA] at hop
    obtain ⟨D0, hD0⟩ : ∃ D0 : Site l → ℂ,
        D0 = fun x => ((Z x : ℝ) : ℂ) - E - (d.β : ℂ) * d.ν x := ⟨_, rfl⟩
    have hPe : fieldPencil (respHam' H0 Z) E d.β d.ν = H0 + diagonal D0 := by
      ext x z
      simp only [fieldPencil, respHam', hD0, Matrix.add_apply, Matrix.sub_apply,
        Matrix.smul_apply, smul_eq_mul, diagonal_apply, Matrix.one_apply]
      split_ifs <;> ring
    rw [hPe] at hPG
    have hHu : ∀ c : Site l → ℂ, ∑ x, ‖(H0 *ᵥ c) x‖ ^ 2 ≤ A ^ 2 * ∑ x, ‖c x‖ ^ 2 := hop
    have hD0b : ∀ x, ‖D0 x‖ ≤ 3 * A * V ^ 3 := by
      intro x
      have h1 : (H0 *ᵥ fun z => d.G z x) x + D0 x * d.ν x = 1 := by
        have := congrFun (congrFun hPG x) x
        rw [add_mul, Matrix.add_apply, diagonal_mul, one_apply_eq, hGx] at this
        exact this
      have h2 : ‖(H0 *ᵥ fun z => d.G z x) x‖ ≤ 2 * A * V ^ 2 := by
        have h3 : ‖(H0 *ᵥ fun z => d.G z x) x‖ ^ 2 ≤ (2 * A * V ^ 2) ^ 2 := by
          refine (Finset.single_le_sum (f := fun y => ‖(H0 *ᵥ fun z => d.G z x) y‖ ^ 2)
            (fun _ _ => sq_nonneg _) (Finset.mem_univ x)).trans ?_
          refine (hHu _).trans ?_
          have h4 := mul_le_mul_of_nonneg_left (hcol x) (sq_nonneg A)
          have h5 : 0 ≤ A ^ 2 * V ^ 4 := by positivity
          nlinarith
        have h4 := sq_le_sq.1 h3
        rwa [abs_of_nonneg (norm_nonneg _),
          abs_of_nonneg (mul_nonneg (mul_nonneg zero_le_two hA0) (sq_nonneg V))] at h4
      have h4 : D0 x * d.ν x = 1 - (H0 *ᵥ fun z => d.G z x) x := eq_sub_of_add_eq' h1
      have h5 : ‖D0 x‖ * ‖d.ν x‖ ≤ 3 * A * V ^ 2 := by
        rw [← norm_mul, h4]
        refine (norm_sub_le _ _).trans ?_
        rw [norm_one]
        have : 1 ≤ A * V ^ 2 := one_le_mul_of_one_le_of_one_le hA1 (one_le_pow₀ hV)
        nlinarith
      have h6 : 1 ≤ V * ‖d.ν x‖ :=
        (hyl x).trans (mul_le_mul_of_nonneg_left (Complex.im_le_norm _) hV0.le)
      have h7 := mul_le_mul_of_nonneg_left h6 (norm_nonneg (D0 x))
      have h8 := mul_le_mul_of_nonneg_left h5 hV0.le
      nlinarith
    have hPu : (H0 + diagonal D0) *ᵥ u = ξ := by
      rw [hu, mulVec_mulVec, hPG, one_mulVec]
    have hξu : 1 ≤ 20 * (A ^ 2 * V ^ 6) * ∑ x, ‖u x‖ ^ 2 := by
      have h1 : ∀ x, ‖ξ x‖ ^ 2 ≤
          2 * ‖(H0 *ᵥ u) x‖ ^ 2 + 2 * ((3 * A * V ^ 3) ^ 2 * ‖u x‖ ^ 2) := by
        intro x
        have e : ξ x = (H0 *ᵥ u) x + D0 x * u x := by
          rw [← hPu, add_mulVec, Pi.add_apply, mulVec_diagonal]
        have h2 : ‖ξ x‖ ≤ ‖(H0 *ᵥ u) x‖ + 3 * A * V ^ 3 * ‖u x‖ := by
          rw [e]
          refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_right (hD0b x) (norm_nonneg _)
        refine (pow_le_pow_left₀ (norm_nonneg _) h2 2).trans ?_
        have := sq_nonneg (‖(H0 *ᵥ u) x‖ - 3 * A * V ^ 3 * ‖u x‖)
        nlinarith
      have h3 := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => h1 x
      rw [hξ, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum] at h3
      have h4 := hHu u
      have h5 : 0 ≤ ∑ x, ‖u x‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have h6 : 1 ≤ V ^ 6 := one_le_pow₀ hV
      have h7 : A ^ 2 * ∑ x, ‖u x‖ ^ 2 ≤ A ^ 2 * V ^ 6 * ∑ x, ‖u x‖ ^ 2 := by
        have := mul_le_mul_of_nonneg_left h6 (mul_nonneg (sq_nonneg A) h5)
        linarith
      nlinarith
    have hRl : ∑ x, ‖u x‖ ^ 2 ≤ 3 * V ^ 3 * Rq d ξ := by
      have h1 : d.β * ∑ x, ‖u x‖ ^ 2 ≤ V * Rq d ξ := by
        rw [hR, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_le_sum fun x _ => ?_
        have h2 := mul_le_mul_of_nonneg_left (hyl x) (mul_nonneg hβ.le (sq_nonneg ‖u x‖))
        linarith
      have h3 := mul_le_mul_of_nonneg_left hβV
        (Finset.sum_nonneg fun x (_ : x ∈ Finset.univ) => sq_nonneg ‖u x‖)
      have h4 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 3 * V ^ 2)
      nlinarith
    have e : V ^ (2 * a + 9) = A ^ 2 * V ^ 9 := by
      rw [Real.rpow_add hV0, show (2 : ℝ) * a = a * (2 : ℕ) by push_cast; ring,
        Real.rpow_mul_natCast hV0.le, ← hA, show (9 : ℝ) = ((9 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast]
    rw [e]
    have h := hξu.trans (mul_le_mul_of_nonneg_left hRl (by positivity))
    nlinarith

/-- A real scalar factor in the input: `R` is quadratic and `F` quartic. -/
private theorem relStep_scale (d : RespData l) (t : ℝ) (ξ : Site l → ℂ) :
    Rq d ((t : ℂ) • ξ) = t ^ 2 * Rq d ξ ∧ Fq d ((t : ℂ) • ξ) = t ^ 4 * Fq d ξ := by
  have h : ∀ a, ‖((Rmat d * d.G) *ᵥ ((t : ℂ) • ξ)) a‖ = |t| * ‖((Rmat d * d.G) *ᵥ ξ) a‖ := by
    intro a
    rw [mulVec_smul, Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  constructor
  · unfold Rq l2sq
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by rw [h, mul_pow, sq_abs]
  · unfold Fq fourthC
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by
      rw [h, mul_pow, show |t| ^ 4 = t ^ 4 from Even.pow_abs ⟨2, rfl⟩ t, mul_div_assoc]

/-- The quartic form of the state data is jointly measurable in the base matrix, the input and
the state `(Z, s)`. -/
private theorem relStep_meas (E γ : ℝ) (hγ : 0 < γ) :
    Measurable fun p : ({H : Matrix (Site l) (Site l) ℂ // RealSym H} × (Site l → ℂ)) ×
        ((Site l → ℝ) × ℝ) => Fq (stateData' p.1.1.val E γ p.2) p.1.2 := by
  obtain ⟨-, hν, hG⟩ := rootField_smooth' (l := l) E γ hγ
  have hq : Measurable fun p : ({H : Matrix (Site l) (Site l) ℂ // RealSym H} × (Site l → ℂ)) ×
      ((Site l → ℝ) × ℝ) => (p.1.1, p.2) := measurable_fst.fst.prodMk measurable_snd
  have h1 := hG.comp hq
  have h2 := hν.comp hq
  have hβ : Measurable fun p : ({H : Matrix (Site l) (Site l) ℂ // RealSym H} × (Site l → ℂ)) ×
      ((Site l → ℝ) × ℝ) => remVar γ p.2.2 := by
    unfold remVar
    exact measurable_const.mul (Real.measurable_exp.comp measurable_snd.snd.neg)
  have hy : ∀ a, Measurable fun p : ({H : Matrix (Site l) (Site l) ℂ // RealSym H} ×
      (Site l → ℂ)) × ((Site l → ℝ) × ℝ) => (stateData' p.1.1.val E γ p.2).y a := fun a =>
    Complex.measurable_im.comp (h2.eval (a := a))
  have hz : ∀ a, Measurable fun p : ({H : Matrix (Site l) (Site l) ℂ // RealSym H} ×
      (Site l → ℂ)) × ((Site l → ℝ) × ℝ) =>
      ((Rmat (stateData' p.1.1.val E γ p.2) * (stateData' p.1.1.val E γ p.2).G) *ᵥ p.1.2) a := by
    intro a
    have e : (fun p : ({H : Matrix (Site l) (Site l) ℂ // RealSym H} × (Site l → ℂ)) ×
        ((Site l → ℝ) × ℝ) =>
        ((Rmat (stateData' p.1.1.val E γ p.2) * (stateData' p.1.1.val E γ p.2).G) *ᵥ p.1.2) a) =
        fun p => ∑ b, (((Real.sqrt (remVar γ p.2.2 * (stateData' p.1.1.val E γ p.2).y a) : ℝ) : ℂ) *
          stateG' p.1.1.val E γ p.2 a b * p.1.2 b) := by
      funext p
      simp [Rmat, Matrix.mulVec, dotProduct, Matrix.diagonal_mul, mul_assoc, stateData']
    rw [e]
    refine Finset.measurable_sum _ fun b _ => ?_
    have h3 : Measurable fun p : ({H : Matrix (Site l) (Site l) ℂ // RealSym H} × (Site l → ℂ)) ×
        ((Site l → ℝ) × ℝ) =>
        ((Real.sqrt (remVar γ p.2.2 * (stateData' p.1.1.val E γ p.2).y a) : ℝ) : ℂ) :=
      Complex.measurable_ofReal.comp ((hβ.mul (hy a)).sqrt)
    exact (h3.mul h1.eval_matrix).mul ((measurable_pi_apply b).comp measurable_fst.snd)
  unfold Fq fourthC
  refine Finset.measurable_sum _ fun a _ => ?_
  have hmass : Measurable fun p : ({H : Matrix (Site l) (Site l) ℂ // RealSym H} × (Site l → ℂ)) ×
      ((Site l → ℝ) × ℝ) => (stateData' p.1.1.val E γ p.2).mass a := by
    change Measurable fun p : ({H : Matrix (Site l) (Site l) ℂ // RealSym H} × (Site l → ℂ)) ×
      ((Site l → ℝ) × ℝ) => remVar γ p.2.2 / (1 / γ) * (stateData' p.1.1.val E γ p.2).y a ^ 2
    exact (hβ.div_const _).mul ((hy a).pow_const 2)
  exact ((hz a).norm.pow_const 4).div hmass

end State

/-! ### One grid step -/

section Step

/-- The mean value bound of a joint cap. -/
private theorem relStep_lip {l : ℕ} [NeZero l] (F : (Site l → ℝ) × ℝ → ℝ) (Z : Site l → ℝ)
    (s r K : ℝ) (hF : JointCap F Z s r K) (Z' : Site l → ℝ) (s' : ℝ) (h1 : ‖Z' - Z‖ ≤ r)
    (h2 : |s' - s| ≤ r) : |F (Z', s') - F (Z, s)| ≤ K * max ‖Z' - Z‖ |s' - s| := by
  have hr : 0 ≤ r := (norm_nonneg _).trans h1
  have hmem : ∀ p ∈ Metric.closedBall (Z, s) r, ‖p.1 - Z‖ ≤ r ∧ |p.2 - s| ≤ r := fun p hp => by
    rw [Metric.mem_closedBall, dist_eq_norm, Prod.norm_def] at hp
    exact ⟨le_of_max_le_left hp, by simpa [Real.norm_eq_abs] using le_of_max_le_right hp⟩
  have hin : ∀ (Z'' : Site l → ℝ) (s'' : ℝ), ‖Z'' - Z‖ ≤ r → |s'' - s| ≤ r →
      (Z'', s'') ∈ Metric.closedBall (Z, s) r := fun Z'' s'' h1 h2 => by
    rw [Metric.mem_closedBall, dist_eq_norm, Prod.mk_sub_mk, Prod.norm_mk, Real.norm_eq_abs]
    exact max_le h1 h2
  have h := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := F)
    (s := Metric.closedBall (Z, s) r)
    (fun p hp => ((hF p.1 p.2 (hmem p hp).1 (hmem p hp).2).1).differentiableAt (by simp))
    (fun p hp => by
      rw [← norm_iteratedFDeriv_one]
      exact (hF p.1 p.2 (hmem p hp).1 (hmem p hp).2).2 1 (by simp))
    (convex_closedBall _ _) (hin Z s (by simp [hr]) (by simp [hr])) (hin Z' s' h1 h2)
  rw [Real.norm_eq_abs, Prod.mk_sub_mk, Prod.norm_mk, Real.norm_eq_abs] at h
  exact h

/-- The unit vector `e_y` has sup norm at most `1`, for any decidable equality. -/
private theorem relStep_single {ι : Type*} [Fintype ι] [DecidableEq ι] (y : ι) :
    ‖(Pi.single y (1 : ℝ) : ι → ℝ)‖ ≤ 1 := by
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun z => ?_
  by_cases h : z = y
  · subst h
    simp
  · simp [h]

open Classical in
/-- The Laplacian is at most `|ι|‖D²F‖`. -/
private theorem relStep_lap {ι : Type*} [Fintype ι] {F : (ι → ℝ) → ℝ} {b : ι → ℝ} {K : ℝ}
    (h : ‖iteratedFDeriv ℝ 2 F b‖ ≤ K) : |laplacianAt F b| ≤ (Fintype.card ι : ℝ) * K := by
  unfold laplacianAt
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ y : ι, |iteratedFDeriv ℝ 2 F b (fun _ => Pi.single y 1)| ≤ K := fun y => by
    rw [← Real.norm_eq_abs]
    refine ((iteratedFDeriv ℝ 2 F b).le_opNorm _).trans ?_
    have hp : ∏ _i : Fin 2, ‖(Pi.single y (1 : ℝ) : ι → ℝ)‖ ≤ 1 := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      exact pow_le_one₀ (norm_nonneg _) (relStep_single y)
    calc ‖iteratedFDeriv ℝ 2 F b‖ * ∏ _i : Fin 2, ‖(Pi.single y (1 : ℝ) : ι → ℝ)‖
        ≤ ‖iteratedFDeriv ℝ 2 F b‖ * 1 := mul_le_mul_of_nonneg_left hp (norm_nonneg _)
      _ ≤ K := by rw [mul_one]; exact h
  calc ∑ y, |iteratedFDeriv ℝ 2 F b (fun _ => Pi.single y 1)| ≤ ∑ _y : ι, K :=
        Finset.sum_le_sum fun y _ => hterm y
    _ = (Fintype.card ι : ℝ) * K := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

variable {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

/-- The step variance before the last node: `v_k = β_{s_k}(1 − e^{−Δ})`. -/
private theorem relStep_stepVar (g : GridNodes n) (γ : ℝ) {k : ℕ} (hk : k < n) :
    g.stepVarN γ k =
      remVar γ (gridTime g k) * (1 - Real.exp (-(gridTime g (k + 1) - gridTime g k))) := by
  have e1 : gridTime g (k + 1) = g.time (⟨k, hk⟩ : Fin n).succ := by
    unfold gridTime
    congr 1
    ext
    simp only [Fin.val_succ]
    omega
  have e0 : gridTime g k = g.time (⟨k, hk⟩ : Fin n).castSucc := by
    unfold gridTime
    congr 1
    ext
    simp only [Fin.val_castSucc]
    omega
  have h : g.stepVarN γ k = remVar γ (gridTime g k) - remVar γ (gridTime g (k + 1)) := by
    rw [e0, e1]
    simp [GridNodes.stepVarN, hk, GridNodes.stepVar]
  rw [h]
  unfold remVar
  rw [show -gridTime g (k + 1) = -gridTime g k + -(gridTime g (k + 1) - gridTime g k) by ring,
    Real.exp_add]
  ring

omit [∀ k, MeasurableSpace (Ωs k)] in
open Classical in
/-- One step of the frozen run while alive and inside the guard, before the last node. -/
private theorem relStep_st_succ (r : Run l n Ωs) (ω : GridSpace (Site l) n Ωs) (j : ℕ)
    (hk : r.k₀ + j < n) (h1 : (r.st ω j).1 = true) (h2 : (r.st ω j).2 ∈ r.guard ω (r.k₀ + j)) :
    (r.st ω (j + 1)).2 = (r.st ω j).2 + (if ω.2.1 ⟨r.k₀ + j, hk⟩ ∈ gaussFreezeSet r.x then
      Real.sqrt (r.g.stepVarN r.γ (r.k₀ + j)) • ω.2.1 ⟨r.k₀ + j, hk⟩ else 0) := by
  have hd : drawAt ω (r.k₀ + j) = ω.2.1 ⟨r.k₀ + j, hk⟩ := dite_eq_left hk
  change (frozenSeq r.g r.γ (r.guard ω) r.x r.k₀ r.z₀ ω (j + 1)).2 = _
  rw [frozenSeq]
  simp only
  rw [hd]
  split_ifs with hc hb hb
  · rfl
  · exact absurd hc.2.2 hb
  · exact absurd ⟨h1, h2, hb⟩ hc
  · rw [add_zero]
    rfl

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- After the last node the frozen run and the clock do not move. -/
private theorem relStep_st_end (r : Run l n Ωs) (ω : GridSpace (Site l) n Ωs) (j : ℕ)
    (hk : ¬ r.k₀ + j < n) : (r.st ω (j + 1)).2 = (r.st ω j).2 ∧ r.t (j + 1) = r.t j := by
  constructor
  · have hd : drawAt ω (r.k₀ + j) = 0 := dite_eq_right hk
    change (frozenSeq r.g r.γ (r.guard ω) r.x r.k₀ r.z₀ ω (j + 1)).2 = _
    rw [frozenSeq]
    simp only
    rw [hd]
    split_ifs <;> simp [Run.st]
  · unfold Run.t gridTime
    congr 1
    ext
    simp only
    omega

open Classical in
/-- The conditional mean of the increment of one frozen grid step of a functional with a joint
cap `K`: at most `K(Δ + vd/2 + d^{3/2}v^{3/2}/2 + v·gaussTail(d, x))`, `d = |Site l|`. -/
private theorem relStep_mean {Θ : Type*} [MeasurableSpace Θ]
    (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (k : Fin n)
    (θ : GridSpace (Site l) n Ωs → Θ) (hθ : Measurable[gridPast k] θ)
    (Z : GridSpace (Site l) n Ωs → Site l → ℝ) (hZ : Measurable[gridPast k] Z)
    (A : Set (GridSpace (Site l) n Ωs)) (hA : MeasurableSet[gridPast k] A)
    (Φ : Θ → (Site l → ℝ) × ℝ → ℝ)
    (hΦ : Measurable fun p : Θ × ((Site l → ℝ) × ℝ) => Φ p.1 p.2)
    {s Δ v x r Kb : ℝ} (hΔ : 0 ≤ Δ) (hv : 0 ≤ v) (hx : 1 ≤ x) (hΔr : Δ ≤ r)
    (hvr : Real.sqrt v * x ≤ r) (K : GridSpace (Site l) n Ωs → ℝ)
    (hK : ∀ ω ∈ A, JointCap (Φ (θ ω)) (Z ω) s r (K ω)) (hKb : ∀ ω ∈ A, K ω ≤ Kb)
    (D : GridSpace (Site l) n Ωs → ℝ)
    (hD : ∀ ω ∈ A, D ω = Φ (θ ω) (Z ω + (if ω.2.1 k ∈ gaussFreezeSet x then
      Real.sqrt v • ω.2.1 k else 0), s + Δ) - Φ (θ ω) (Z ω, s)) :
    Integrable (A.indicator D) (gridMeasure P) ∧ ∀ᵐ ω ∂gridMeasure P, ω ∈ A →
      |(gridMeasure P)[A.indicator D | gridPast k] ω| ≤
        K ω * (Δ + v * (Fintype.card (Site l) : ℝ) / 2 +
          ((Fintype.card (Site l) : ℝ) ^ (3 / 2 : ℝ) * v ^ (3 / 2 : ℝ) / 2 +
            v * gaussTail (Fintype.card (Site l)) x)) := by
  have : IsProbabilityMeasure (stdGauss (Site l)) := by unfold stdGauss; infer_instance
  have : IsProbabilityMeasure (gridMeasure (ι := Site l) P) := by
    unfold gridMeasure; infer_instance
  have hm := gridPast_le (ι := Site l) (n := n) (Ωs := Ωs) k
  have hr0 : 0 ≤ r := hΔ.trans hΔr
  have hx0 : 0 ≤ x := by linarith
  have hBm : MeasurableSet (gaussFreezeSet (ι := Site l) x) := by
    have e : gaussFreezeSet (ι := Site l) x = ⋂ y, {w : Site l → ℝ | |w y| ≤ x} := by
      ext w
      simp [gaussFreezeSet]
    rw [e]
    exact MeasurableSet.iInter fun y =>
      measurableSet_le (continuous_abs.measurable.comp (measurable_pi_apply y)) measurable_const
  have hmove : ∀ w : Site l → ℝ,
      ‖(if w ∈ gaussFreezeSet x then Real.sqrt v • w else 0)‖ ≤ r := by
    intro w
    split_ifs with hw
    · rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      refine le_trans (mul_le_mul_of_nonneg_left ((pi_norm_le_iff_of_nonneg hx0).2 fun y => ?_)
        (Real.sqrt_nonneg _)) hvr
      rw [Real.norm_eq_abs]
      exact hw y
    · rw [norm_zero]; exact hr0
  have htime : |s + Δ - s| ≤ r := by rw [add_sub_cancel_left, abs_of_nonneg hΔ]; exact hΔr
  have hself : ∀ z : Site l → ℝ, ‖z - z‖ ≤ r := fun z => by rw [sub_self, norm_zero]; exact hr0
  have hincr : ∀ ω ∈ A, ∀ w : Site l → ℝ,
      |Φ (θ ω) (Z ω + (if w ∈ gaussFreezeSet x then Real.sqrt v • w else 0), s + Δ) -
        Φ (θ ω) (Z ω, s)| ≤ max Kb 0 * r := by
    intro ω hω w
    have h1 : ‖Z ω + (if w ∈ gaussFreezeSet x then Real.sqrt v • w else 0) - Z ω‖ ≤ r := by
      rw [add_sub_cancel_left]; exact hmove w
    refine (relStep_lip _ _ _ _ _ (hK ω hω) _ _ h1 htime).trans ?_
    exact mul_le_mul ((hKb ω hω).trans (le_max_left _ _)) (max_le h1 htime)
      (le_max_of_le_left (norm_nonneg _)) (le_max_right _ _)
  set f : ℝ × Θ × (Site l → ℝ) → (Site l → ℝ) → ℝ := fun p w => p.1 *
    (Φ p.2.1 (p.2.2 + (if w ∈ gaussFreezeSet x then Real.sqrt v • w else 0), s + Δ) -
      Φ p.2.1 (p.2.2, s)) with hfdef
  set Y : GridSpace (Site l) n Ωs → ℝ × Θ × (Site l → ℝ) :=
    fun ω => (A.indicator (fun _ => (1 : ℝ)) ω, θ ω, Z ω) with hYdef
  have hY : Measurable[gridPast k] Y := by
    let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast k
    exact (measurable_const.indicator hA).prodMk (hθ.prodMk hZ)
  have hf : Measurable (Function.uncurry f) := by
    have hite : Measurable fun q : (ℝ × Θ × (Site l → ℝ)) × (Site l → ℝ) =>
        if q.2 ∈ gaussFreezeSet x then Real.sqrt v • q.2 else 0 :=
      Measurable.ite (hBm.preimage measurable_snd)
        (show Measurable fun q : (ℝ × Θ × (Site l → ℝ)) × (Site l → ℝ) => Real.sqrt v • q.2 from
          measurable_snd.const_smul (Real.sqrt v)) measurable_const
    have h1 : Measurable fun q : (ℝ × Θ × (Site l → ℝ)) × (Site l → ℝ) =>
        Φ q.1.2.1 (q.1.2.2 + (if q.2 ∈ gaussFreezeSet x then Real.sqrt v • q.2 else 0),
          s + Δ) :=
      hΦ.comp ((measurable_fst.comp (measurable_snd.comp measurable_fst)).prodMk
        ((measurable_fst.snd.snd.add hite).prodMk measurable_const))
    have h2 : Measurable fun q : (ℝ × Θ × (Site l → ℝ)) × (Site l → ℝ) =>
        Φ q.1.2.1 (q.1.2.2, s) :=
      hΦ.comp ((measurable_fst.comp (measurable_snd.comp measurable_fst)).prodMk
        (measurable_fst.snd.snd.prodMk measurable_const))
    exact measurable_fst.fst.mul (h1.sub h2)
  have hG : Measurable fun ω : GridSpace (Site l) n Ωs => ω.2.1 k :=
    (measurable_pi_apply k).comp (measurable_fst.comp measurable_snd)
  have hsplit : A.indicator D = fun ω => f (Y ω) (ω.2.1 k) := by
    funext ω
    by_cases hω : ω ∈ A
    · simp only [hfdef, hYdef, Set.indicator_of_mem hω, one_mul, hD ω hω]
    · simp only [hfdef, hYdef, Set.indicator_of_notMem hω, zero_mul]
  have hWm : Measurable fun ω => f (Y ω) (ω.2.1 k) := hf.comp ((hY.mono hm le_rfl).prodMk hG)
  have hWb : ∀ ω, |f (Y ω) (ω.2.1 k)| ≤ max Kb 0 * r := by
    intro ω
    by_cases hω : ω ∈ A
    · simp only [hfdef, hYdef, Set.indicator_of_mem hω, one_mul]
      exact hincr ω hω _
    · simp only [hfdef, hYdef, Set.indicator_of_notMem hω, zero_mul, abs_zero]
      exact mul_nonneg (le_max_right _ _) hr0
  have hWi : Integrable (fun ω => f (Y ω) (ω.2.1 k)) (gridMeasure P) :=
    relStep_int hWm.aestronglyMeasurable _ (ae_of_all _ hWb)
  have hfz := grid_freeze P k Y hY f hf hWi
  refine ⟨hsplit ▸ hWi, ?_⟩
  filter_upwards [hfz] with ω h1 hωA
  rw [hsplit, h1]
  obtain ⟨cap1, -, -, -, -⟩ := jointCap_step (Φ (θ ω)) (Z ω) s r (K ω) Δ
    (Real.sqrt v * x) (hK ω hωA) hΔ hΔr hvr
  set U : Set (Site l → ℝ) := {z | ContDiffAt ℝ 3 (fun Z' => Φ (θ ω) (Z', s + Δ)) z} with hUdef
  have hU : IsOpen U := isOpen_iff_mem_nhds.2 fun z hz =>
    (show ContDiffAt ℝ 3 (fun Z' => Φ (θ ω) (Z', s + Δ)) z from hz).eventually (by decide)
  have hF3 : ContDiffOn ℝ 3 (fun Z' => Φ (θ ω) (Z', s + Δ)) U := fun z hz =>
    (show ContDiffAt ℝ 3 (fun Z' => Φ (θ ω) (Z', s + Δ)) z from hz).contDiffWithinAt
  have hball : Metric.closedBall (Z ω) (Real.sqrt v * x) ⊆ U := fun z hz => (cap1 z hz).1
  have hKz : ∀ z ∈ Metric.closedBall (Z ω) (Real.sqrt v * x), ∀ i ∈ Finset.Icc 1 3,
      ‖iteratedFDeriv ℝ i (fun Z' => Φ (θ ω) (Z', s + Δ)) z‖ ≤ K ω := fun z hz => (cap1 z hz).2
  have htay := gaussStep_taylor_sharp hU hF3 (Z ω) hv hx hball hKz
  have hcen : Z ω ∈ Metric.closedBall (Z ω) (Real.sqrt v * x) :=
    Metric.mem_closedBall_self (mul_nonneg (Real.sqrt_nonneg _) hx0)
  have hlap := relStep_lap (hKz (Z ω) hcen 2 (by simp))
  have htm : |Φ (θ ω) (Z ω, s + Δ) - Φ (θ ω) (Z ω, s)| ≤ K ω * Δ := by
    have h := relStep_lip _ _ _ _ _ (hK ω hωA) (Z ω) (s + Δ) (hself _) htime
    rwa [sub_self, norm_zero, add_sub_cancel_left, abs_of_nonneg hΔ, max_eq_right hΔ] at h
  have hΦm : Measurable fun Z' : Site l → ℝ => Φ (θ ω) (Z', s + Δ) :=
    hΦ.comp (measurable_const.prodMk (measurable_id.prodMk measurable_const))
  set g : (Site l → ℝ) → ℝ := fun w => if w ∈ gaussFreezeSet x then
    Φ (θ ω) (Z ω + Real.sqrt v • w, s + Δ) else Φ (θ ω) (Z ω, s + Δ) with hgdef
  have hge : ∀ w, g w = Φ (θ ω) (Z ω + (if w ∈ gaussFreezeSet x then Real.sqrt v • w else 0),
      s + Δ) := fun w => by
    simp only [hgdef]
    split_ifs
    · rfl
    · rw [add_zero]
  have hgm : Measurable g := Measurable.ite hBm
    (hΦm.comp (measurable_const.add (show Measurable fun w : Site l → ℝ => Real.sqrt v • w from
      measurable_id.const_smul (Real.sqrt v)))) measurable_const
  have hgi : Integrable g (stdGauss (Site l)) := by
    refine relStep_int hgm.aestronglyMeasurable (max Kb 0 * r + |Φ (θ ω) (Z ω, s)|)
      (ae_of_all _ fun w => ?_)
    have h := hincr ω hωA w
    rw [← hge] at h
    have h' := abs_sub_abs_le_abs_sub (g w) (Φ (θ ω) (Z ω, s))
    linarith
  have hfy : ∀ w, f (Y ω) w = g w - Φ (θ ω) (Z ω, s) := fun w => by
    simp only [hfdef, hYdef, Set.indicator_of_mem hωA, one_mul, hge]
  have hint : ∫ w, f (Y ω) w ∂stdGauss (Site l) =
      (∫ w, g w ∂stdGauss (Site l)) - Φ (θ ω) (Z ω, s) := by
    rw [integral_congr_ae (ae_of_all _ hfy), integral_sub hgi (integrable_const _),
      integral_const, probReal_univ, one_smul]
  have hv2 : 0 ≤ v / 2 := by linarith
  have e : (∫ w, g w ∂stdGauss (Site l)) - Φ (θ ω) (Z ω, s) =
      ((∫ w, g w ∂stdGauss (Site l)) - Φ (θ ω) (Z ω, s + Δ) -
          v / 2 * laplacianAt (fun Z' => Φ (θ ω) (Z', s + Δ)) (Z ω)) +
        v / 2 * laplacianAt (fun Z' => Φ (θ ω) (Z', s + Δ)) (Z ω) +
        (Φ (θ ω) (Z ω, s + Δ) - Φ (θ ω) (Z ω, s)) := by ring
  have h2 : |v / 2 * laplacianAt (fun Z' => Φ (θ ω) (Z', s + Δ)) (Z ω)| ≤
      v / 2 * ((Fintype.card (Site l) : ℝ) * K ω) := by
    rw [abs_mul, abs_of_nonneg hv2]
    exact mul_le_mul_of_nonneg_left hlap hv2
  rw [hint, e]
  refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
  refine (add_le_add (add_le_add htay h2) htm).trans_eq ?_
  ring

end Step

/-! ### The quotient of two relative increments -/

/-- The second order remainder `(1 + s)⁻² − 1 + 2s − 3s²`, at most `22|s|³` for `|s| ≤ 1/2`. -/
private theorem relStep_taylor2 {s : ℝ} (hs : |s| ≤ 1 / 2) :
    |1 / (1 + s) ^ 2 - (1 - 2 * s + 3 * s ^ 2)| ≤ 22 * |s| ^ 3 := by
  have h1 : 1 / 2 ≤ 1 + s := by have := (abs_le.1 hs).1; linarith
  have h2 : (0 : ℝ) < (1 + s) ^ 2 := by positivity
  have h3 : (1 / 4 : ℝ) ≤ (1 + s) ^ 2 := by nlinarith
  have e : 1 / (1 + s) ^ 2 - (1 - 2 * s + 3 * s ^ 2) = -(4 * s ^ 3 + 3 * s ^ 4) / (1 + s) ^ 2 := by
    have : (1 : ℝ) + s ≠ 0 := by linarith
    field_simp
    ring
  rw [e, abs_div, abs_neg, abs_of_pos h2, div_le_iff₀ h2]
  have h4 : |4 * s ^ 3 + 3 * s ^ 4| ≤ 4 * |s| ^ 3 + 3 * |s| ^ 4 := by
    refine (abs_add_le _ _).trans (le_of_eq ?_)
    rw [abs_mul, abs_mul, abs_pow, abs_pow]
    norm_num
  have h5 : 3 * |s| ^ 4 ≤ 3 / 2 * |s| ^ 3 := by
    have : |s| ^ 4 = |s| ^ 3 * |s| := pow_succ _ _
    rw [this]
    have := mul_le_mul_of_nonneg_left hs (pow_nonneg (abs_nonneg s) 3)
    linarith
  have h6 := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ 22 * |s| ^ 3)
  have h7 : 0 ≤ |s| ^ 3 := pow_nonneg (abs_nonneg s) 3
  linarith

/-- Pointwise bounds for `D = (u + w)/(1 + s)² − u`, with `|s|, |w| ≤ σ` and `0 ≤ u ≤ H`:
its size, its square and a quadratic majorant centred at `(sb, wb)`. -/
private theorem relStep_point {s w u σ H : ℝ} (hH : 32 ≤ H) (hσ0 : 0 ≤ σ)
    (hσ1 : 47 * H * σ ≤ 1) (hs : |s| ≤ σ) (hw : |w| ≤ σ) (hu0 : 0 ≤ u) (huH : u ≤ H) :
    |(u + w) / (1 + s) ^ 2 - u| ≤ 4 * |w| + 10 * H * |s| ∧
      ((u + w) / (1 + s) ^ 2 - u) ^ 2 ≤ 32 * w ^ 2 + 200 * H ^ 2 * s ^ 2 ∧
      ∀ sb wb : ℝ, (u + w) / (1 + s) ^ 2 - u ≤ w - 2 * u * s + (3 * u + 1) * s ^ 2 +
        1 / H * (w - wb) ^ 2 + H * (s - sb) ^ 2 - 2 * wb * s - 2 * sb * w + 2 * wb * sb := by
  have hH1 : 1 ≤ H := by linarith
  have hH0 : 0 < H := by linarith
  have hσh : σ ≤ 1 / 2 := by
    have h32 : 32 * σ ≤ H * σ := mul_le_mul_of_nonneg_right hH hσ0
    nlinarith
  have hs2 : |s| ≤ 1 / 2 := hs.trans hσh
  have h1s : 1 / 2 ≤ 1 + s := by have := (abs_le.1 hs2).1; linarith
  have h1s0 : (1 : ℝ) + s ≠ 0 := by linarith
  have hpos : (0 : ℝ) < (1 + s) ^ 2 := by positivity
  have h4 : (1 / 4 : ℝ) ≤ (1 + s) ^ 2 := by nlinarith
  have hsize : |(u + w) / (1 + s) ^ 2 - u| ≤ 4 * |w| + 10 * H * |s| := by
    have e : (u + w) / (1 + s) ^ 2 - u = (w - u * (2 * s + s ^ 2)) / (1 + s) ^ 2 := by
      field_simp
      ring
    have hnum : |w - u * (2 * s + s ^ 2)| ≤ |w| + H * (5 / 2 * |s|) := by
      refine (abs_sub _ _).trans (add_le_add le_rfl ?_)
      rw [abs_mul, abs_of_nonneg hu0]
      refine mul_le_mul huH ?_ (abs_nonneg _) hH0.le
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_two, abs_pow]
      have := mul_le_mul_of_nonneg_left hs2 (abs_nonneg s)
      nlinarith
    rw [e, abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
    have h0 : 0 ≤ 4 * |w| + 10 * H * |s| := by positivity
    have := mul_le_mul_of_nonneg_left h4 h0
    linarith
  refine ⟨hsize, ?_, fun sb wb => ?_⟩
  · have h' := pow_le_pow_left₀ (abs_nonneg _) hsize 2
    rw [sq_abs] at h'
    have h2 : (4 * |w| + 10 * H * |s|) ^ 2 ≤ 2 * ((4 * |w|) ^ 2 + (10 * H * |s|) ^ 2) := by
      have := sq_nonneg (4 * |w| - 10 * H * |s|)
      linarith
    rw [mul_pow, mul_pow, mul_pow, sq_abs, sq_abs] at h2
    linarith
  · have hθb := relStep_taylor2 hs2
    obtain ⟨θ, hθ⟩ : ∃ θ, θ = 1 / (1 + s) ^ 2 - (1 - 2 * s + 3 * s ^ 2) := ⟨_, rfl⟩
    rw [← hθ] at hθb
    have e : (u + w) / (1 + s) ^ 2 - u = w - 2 * u * s + 3 * u * s ^ 2 - 2 * w * s +
        (3 * w * s ^ 2 + (u + w) * θ) := by
      rw [hθ]
      field_simp
      ring
    have hR : |3 * w * s ^ 2 + (u + w) * θ| ≤ s ^ 2 := by
      have hS2 : 0 ≤ s ^ 2 := sq_nonneg _
      have h3S : |s| ^ 3 ≤ σ * s ^ 2 := by
        rw [pow_succ, sq_abs, mul_comm]
        exact mul_le_mul_of_nonneg_right hs hS2
      have hθ' : |θ| ≤ 22 * (σ * s ^ 2) :=
        hθb.trans (mul_le_mul_of_nonneg_left h3S (by norm_num))
      have huW : |u + w| ≤ H + σ :=
        (abs_add_le _ _).trans (add_le_add (by rwa [abs_of_nonneg hu0]) hw)
      have h1' : |3 * w * s ^ 2| ≤ 3 * σ * s ^ 2 := by
        rw [abs_mul, abs_mul, abs_of_nonneg hS2, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw (by norm_num)) hS2
      have h2' : |(u + w) * θ| ≤ (H + σ) * (22 * (σ * s ^ 2)) := by
        rw [abs_mul]
        exact mul_le_mul huW hθ' (abs_nonneg _) (by positivity)
      have hcoef : 3 * σ + (H + σ) * (22 * σ) ≤ 1 := by
        have hσσ : σ * σ ≤ H * σ := mul_le_mul_of_nonneg_right (by linarith) hσ0
        have hσH : σ ≤ H * σ := le_mul_of_one_le_left hσ0 hH1
        linarith
      calc _ ≤ 3 * σ * s ^ 2 + (H + σ) * (22 * (σ * s ^ 2)) :=
            (abs_add_le _ _).trans (add_le_add h1' h2')
        _ = (3 * σ + (H + σ) * (22 * σ)) * s ^ 2 := by ring
        _ ≤ 1 * s ^ 2 := mul_le_mul_of_nonneg_right hcoef hS2
        _ = s ^ 2 := one_mul _
    have hcross : -2 * (w - wb) * (s - sb) ≤ 1 / H * (w - wb) ^ 2 + H * (s - sb) ^ 2 := by
      have h := sq_nonneg ((w - wb) + H * (s - sb))
      have e' : 1 / H * (w - wb) ^ 2 + H * (s - sb) ^ 2 =
          ((w - wb) ^ 2 + H ^ 2 * (s - sb) ^ 2) / H := by
        field_simp
      rw [e', le_div_iff₀ hH0]
      linarith
    rw [e]
    linarith [(abs_le.1 hR).2]

/-- The smallness of `γ = 1/𝔪` against `H`: `√γ ≤ 1/(16(Cs+1)H²)` and its consequences. -/
private theorem relStep_gamma {Cs γ H : ℝ} (hCs : 0 < Cs) (hγ : 0 < γ) (hH : 1 ≤ H)
    (hγ0 : γ ≤ (1 / (16 * (Cs + 1) * H ^ 2)) ^ 2) :
    Real.sqrt γ ≤ 1 / (16 * (Cs + 1) * H ^ 2) ∧ Real.sqrt γ ≤ 1 ∧ γ ≤ 1 ∧
      γ ≤ Real.sqrt γ ∧ γ ^ 2 ≤ γ := by
  have hden : 1 ≤ 16 * (Cs + 1) * H ^ 2 := by
    have h1 : 1 ≤ H ^ 2 := one_le_pow₀ hH
    have h2 := mul_le_mul (show (1 : ℝ) ≤ 16 * (Cs + 1) by linarith) h1 zero_le_one
      (by linarith)
    linarith
  have hsγ0 : 0 ≤ Real.sqrt γ := Real.sqrt_nonneg _
  have hsγ : Real.sqrt γ ≤ 1 / (16 * (Cs + 1) * H ^ 2) :=
    (Real.sqrt_le_sqrt hγ0).trans_eq (Real.sqrt_sq (one_div_nonneg.2 (by linarith)))
  have hsγ1 : Real.sqrt γ ≤ 1 :=
    hsγ.trans (by rw [div_le_one (by linarith)]; exact hden)
  have hsq : Real.sqrt γ ^ 2 = γ := Real.sq_sqrt hγ.le
  have hγ1 : γ ≤ 1 := by rw [← hsq]; exact pow_le_one₀ hsγ0 hsγ1
  have hγsγ : γ ≤ Real.sqrt γ := by
    have := mul_le_mul_of_nonneg_left hsγ1 hsγ0
    rw [mul_one, ← sq, hsq] at this
    exact this
  refine ⟨hsγ, hsγ1, hγ1, hγsγ, ?_⟩
  rw [sq]
  exact mul_le_of_le_one_left hγ.le hγ1

/-- The second moment of `S` and of its mean, from the variance. -/
private theorem relStep_second {Cs γ Δ H u sb q vS : ℝ} (hCs : 0 < Cs) (hγ : 0 < γ)
    (hΔ : 0 ≤ Δ) (hH : 1 ≤ H) (hγ0 : γ ≤ (1 / (16 * (Cs + 1) * H ^ 2)) ^ 2)
    (hΔ1 : (Cs + 1) ^ 2 * Δ ≤ 1) (huH : u ≤ H) (hs : |sb| ≤ (Cs * Real.sqrt γ + γ ^ 2) * Δ)
    (hvS : vS ≤ Cs * u * γ * Δ + γ ^ 2 * Δ) (hq : q = vS + sb ^ 2) :
    |sb| ≤ (Cs + 1) * Real.sqrt γ * Δ ∧ sb ^ 2 ≤ γ * Δ ∧ q ≤ (Cs * H + 2) * γ * Δ ∧
      vS ≤ Cs * H * γ * Δ + γ * Δ := by
  obtain ⟨-, -, -, hγsγ, hγ2⟩ := relStep_gamma hCs hγ hH hγ0
  have hsq : Real.sqrt γ ^ 2 = γ := Real.sq_sqrt hγ.le
  have hγΔ : 0 ≤ γ * Δ := mul_nonneg hγ.le hΔ
  have hγ2Δ : γ ^ 2 * Δ ≤ γ * Δ := mul_le_mul_of_nonneg_right hγ2 hΔ
  have hs' : |sb| ≤ (Cs + 1) * Real.sqrt γ * Δ := by
    refine hs.trans (mul_le_mul_of_nonneg_right ?_ hΔ)
    have := hγ2.trans hγsγ
    linarith
  have hsb2 : sb ^ 2 ≤ γ * Δ := by
    have h := pow_le_pow_left₀ (abs_nonneg _) hs' 2
    rw [sq_abs] at h
    refine h.trans ?_
    have e : ((Cs + 1) * Real.sqrt γ * Δ) ^ 2 = ((Cs + 1) ^ 2 * Δ) * (γ * Δ) := by
      rw [mul_pow, mul_pow, hsq]; ring
    rw [e]
    exact (mul_le_mul_of_nonneg_right hΔ1 hγΔ).trans_eq (one_mul _)
  have h6 : Cs * u * γ * Δ ≤ Cs * H * γ * Δ :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left huH hCs.le) hγ.le) hΔ
  have hvS' : vS ≤ Cs * H * γ * Δ + γ * Δ := by linarith
  refine ⟨hs', hsb2, ?_, hvS'⟩
  linarith

/-- The drift of `F/R²`: `−U/2 + H/16` from the moments of the relative increments. -/
private theorem relStep_drift {Cs γ Δ σ H u sb wb q vS vW : ℝ} (hCs : 0 < Cs) (hγ : 0 < γ)
    (hΔ : 0 ≤ Δ) (hH : 32 * (Cs ^ 2 + 1) ≤ H)
    (hγ0 : γ ≤ (1 / (16 * (Cs + 1) * H ^ 2)) ^ 2) (hσ0 : 0 ≤ σ)
    (hσ2 : σ * (Cs + 1) ≤ Real.sqrt γ) (hu0 : 0 ≤ u) (huH : u ≤ H)
    (hs : |sb| ≤ (Cs + 1) * Real.sqrt γ * Δ) (hwσ : |wb| ≤ σ)
    (hw : wb ≤ (-u + Cs * Real.sqrt u + Cs * Real.sqrt γ * u ^ (3 / 4 : ℝ)) * Δ + γ ^ 2 * Δ)
    (hq0 : 0 ≤ q) (hq : q ≤ (Cs * H + 2) * γ * Δ) (hvS : vS ≤ Cs * H * γ * Δ + γ * Δ)
    (hvW : vW ≤ Cs * u ^ 2 * γ * Δ + γ ^ 2 * Δ) :
    wb - 2 * u * sb + (3 * u + 1) * q + 1 / H * vW + H * vS - 2 * wb * sb - 2 * sb * wb +
      2 * wb * sb ≤ (-u / 2 + H / 16) * Δ := by
  have hH32 : 32 ≤ H := by nlinarith [sq_nonneg Cs]
  have hH1 : 1 ≤ H := by linarith
  have hH0 : 0 < H := by linarith
  obtain ⟨hsγ, -, -, -, hγ2⟩ := relStep_gamma hCs hγ hH1 hγ0
  have hsγ0 : 0 ≤ Real.sqrt γ := Real.sqrt_nonneg _
  have hsq : Real.sqrt γ ^ 2 = γ := Real.sq_sqrt hγ.le
  have hγΔ : 0 ≤ γ * Δ := mul_nonneg hγ.le hΔ
  have hγ2Δ : γ ^ 2 * Δ ≤ γ * Δ := mul_le_mul_of_nonneg_right hγ2 hΔ
  have hvW' : 1 / H * vW ≤ Cs * H * γ * Δ + γ * Δ := by
    rw [one_div, inv_mul_le_iff₀ hH0]
    refine hvW.trans ?_
    have h6 : Cs * u ^ 2 * γ * Δ ≤ Cs * H ^ 2 * γ * Δ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu0 huH 2) hCs.le) hγ.le) hΔ
    have h7 : γ * Δ ≤ H * (γ * Δ) := le_mul_of_one_le_left hγΔ hH1
    have e : H * (Cs * H * γ * Δ + γ * Δ) = Cs * H ^ 2 * γ * Δ + H * (γ * Δ) := by ring
    rw [e]
    linarith
  have hcrs : -(2 * wb * sb) ≤ 2 * γ * Δ := by
    have h1' : |wb * sb| ≤ σ * ((Cs + 1) * Real.sqrt γ * Δ) := by
      rw [abs_mul]
      exact mul_le_mul hwσ hs (abs_nonneg _) hσ0
    have h2' : σ * ((Cs + 1) * Real.sqrt γ * Δ) ≤ γ * Δ := by
      have e1 : σ * ((Cs + 1) * Real.sqrt γ * Δ) = σ * (Cs + 1) * (Real.sqrt γ * Δ) := by ring
      have e2 : γ * Δ = Real.sqrt γ * (Real.sqrt γ * Δ) := by rw [← mul_assoc, ← sq, hsq]
      rw [e1, e2]
      exact mul_le_mul_of_nonneg_right hσ2 (mul_nonneg hsγ0 hΔ)
    have h3' := (abs_le.1 (h1'.trans h2')).1
    linarith
  have hus : -(2 * u * sb) ≤ 2 * H * ((Cs + 1) * Real.sqrt γ * Δ) := by
    have h1' : |u * sb| ≤ H * ((Cs + 1) * Real.sqrt γ * Δ) := by
      rw [abs_mul, abs_of_nonneg hu0]
      exact mul_le_mul huH hs (abs_nonneg _) hH0.le
    have h3' := (abs_le.1 h1').1
    linarith
  have h3q : (3 * u + 1) * q ≤ (3 * H + 1) * ((Cs * H + 2) * γ * Δ) :=
    mul_le_mul (by linarith) hq hq0 (by linarith)
  have hHvS : H * vS ≤ H * (Cs * H * γ * Δ + γ * Δ) := mul_le_mul_of_nonneg_left hvS hH0.le
  have hu34 : u ^ (3 / 4 : ℝ) ≤ H := by
    refine (Real.rpow_le_rpow hu0 huH (by norm_num)).trans ?_
    conv_rhs => rw [← Real.rpow_one H]
    exact Real.rpow_le_rpow_of_exponent_le hH1 (by norm_num)
  have hw' : wb ≤ (-u + Cs * Real.sqrt u) * Δ + Cs * H * (Real.sqrt γ * Δ) + γ * Δ := by
    have h6 := mul_le_mul_of_nonneg_left hu34 (mul_nonneg (mul_nonneg hCs.le hsγ0) hΔ)
    have e : (-u + Cs * Real.sqrt u + Cs * Real.sqrt γ * u ^ (3 / 4 : ℝ)) * Δ =
        (-u + Cs * Real.sqrt u) * Δ + Cs * Real.sqrt γ * Δ * u ^ (3 / 4 : ℝ) := by ring
    have e' : Cs * Real.sqrt γ * Δ * H = Cs * H * (Real.sqrt γ * Δ) := by ring
    linarith
  have e1 : Cs * H * (Real.sqrt γ * Δ) + 2 * H * ((Cs + 1) * Real.sqrt γ * Δ) ≤
      (3 * (Cs + 1) * H * Real.sqrt γ) * Δ := by
    have h0 : 0 ≤ H * (Real.sqrt γ * Δ) := mul_nonneg hH0.le (mul_nonneg hsγ0 hΔ)
    have e : (3 * (Cs + 1) * H * Real.sqrt γ) * Δ =
        Cs * H * (Real.sqrt γ * Δ) + 2 * H * ((Cs + 1) * Real.sqrt γ * Δ) +
          H * (Real.sqrt γ * Δ) := by ring
    linarith
  have e2 : γ * Δ + (3 * H + 1) * ((Cs * H + 2) * γ * Δ) + (Cs * H * γ * Δ + γ * Δ) +
      H * (Cs * H * γ * Δ + γ * Δ) + 2 * γ * Δ ≤ (13 * (Cs + 1) * H ^ 2 * γ) * Δ := by
    have hH2 : H ≤ H ^ 2 := le_self_pow₀ hH1 two_ne_zero
    have h12 : 1 ≤ H ^ 2 := one_le_pow₀ hH1
    have hk : 1 + (3 * H + 1) * (Cs * H + 2) + (Cs * H + 1) + H * (Cs * H + 1) + 2 ≤
        13 * (Cs + 1) * H ^ 2 := by
      have hCH : Cs * H ≤ Cs * H ^ 2 := mul_le_mul_of_nonneg_left hH2 hCs.le
      have hC2 : 0 ≤ Cs * H ^ 2 := mul_nonneg hCs.le (sq_nonneg _)
      have e : 1 + (3 * H + 1) * (Cs * H + 2) + (Cs * H + 1) + H * (Cs * H + 1) + 2 =
          4 * (Cs * H ^ 2) + 2 * (Cs * H) + 7 * H + 6 := by ring
      rw [e]
      linarith
    have h := mul_le_mul_of_nonneg_right hk hγΔ
    have e : γ * Δ + (3 * H + 1) * ((Cs * H + 2) * γ * Δ) + (Cs * H * γ * Δ + γ * Δ) +
        H * (Cs * H * γ * Δ + γ * Δ) + 2 * γ * Δ =
        (1 + (3 * H + 1) * (Cs * H + 2) + (Cs * H + 1) + H * (Cs * H + 1) + 2) * (γ * Δ) := by
      ring
    have e' : (13 * (Cs + 1) * H ^ 2 * γ) * Δ = 13 * (Cs + 1) * H ^ 2 * (γ * Δ) := by ring
    rw [e, e']
    exact h
  have hb1 : 3 * (Cs + 1) * H * Real.sqrt γ ≤ 3 / 16 := by
    refine (mul_le_mul_of_nonneg_left hsγ
      (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) hH0.le)).trans ?_
    rw [mul_one_div, div_le_div_iff₀ (mul_pos (by linarith : (0 : ℝ) < 16 * (Cs + 1))
      (pow_pos hH0 2)) (by norm_num)]
    have hH2 : H ≤ H ^ 2 := le_self_pow₀ hH1 two_ne_zero
    have := mul_le_mul_of_nonneg_left hH2 (by linarith : (0 : ℝ) ≤ 48 * (Cs + 1))
    linarith
  have hb2 : 13 * (Cs + 1) * H ^ 2 * γ ≤ 13 / 256 := by
    refine (mul_le_mul_of_nonneg_left hγ0
      (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (sq_nonneg _))).trans ?_
    have h12 : 1 ≤ H ^ 2 := one_le_pow₀ hH1
    have h13 : 1 ≤ (Cs + 1) * H ^ 2 := one_le_mul_of_one_le_of_one_le (by linarith) h12
    have hpos : 0 < (Cs + 1) * H ^ 2 := by linarith
    have e : 13 * (Cs + 1) * H ^ 2 * (1 / (16 * (Cs + 1) * H ^ 2)) ^ 2 =
        13 / (256 * ((Cs + 1) * H ^ 2)) := by
      have h1 : Cs + 1 ≠ 0 := by linarith
      field_simp
      ring
    rw [e]
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
  have hsu : Cs * Real.sqrt u ≤ (u + Cs ^ 2) / 2 := by
    have h := sq_nonneg (Real.sqrt u - Cs)
    rw [sub_sq, Real.sq_sqrt hu0] at h
    linarith
  have hfin : -u + Cs * Real.sqrt u + 3 / 16 + 13 / 256 ≤ -u / 2 + H / 16 := by
    have := sq_nonneg Cs
    linarith
  have htot : wb - 2 * u * sb + (3 * u + 1) * q + 1 / H * vW + H * vS - 2 * wb * sb -
      2 * sb * wb + 2 * wb * sb ≤ (-u + Cs * Real.sqrt u) * Δ +
      (3 * (Cs + 1) * H * Real.sqrt γ) * Δ + (13 * (Cs + 1) * H ^ 2 * γ) * Δ := by
    have e : 2 * sb * wb = 2 * wb * sb := by ring
    linarith only [hw', hcrs, hus, h3q, hvW', hHvS, e1, e2, e]
  refine htot.trans ?_
  have h6 := mul_le_mul_of_nonneg_right hb1 hΔ
  have h7 := mul_le_mul_of_nonneg_right hb2 hΔ
  have h8 := mul_le_mul_of_nonneg_right hfin hΔ
  have e : (-u + Cs * Real.sqrt u + 3 / 16 + 13 / 256) * Δ =
      (-u + Cs * Real.sqrt u) * Δ + 3 / 16 * Δ + 13 / 256 * Δ := by ring
  linarith only [h6, h7, h8, e]

/-- The second moment of `Δ(F/R²)`. -/
private theorem relStep_moment {Cs γ Δ H u wb q vW : ℝ} (hCs : 0 < Cs) (hγ : 0 < γ)
    (hΔ : 0 ≤ Δ) (hH : 1 ≤ H) (hγ0 : γ ≤ (1 / (16 * (Cs + 1) * H ^ 2)) ^ 2) (hu0 : 0 ≤ u)
    (huH : u ≤ H) (hw2 : wb ^ 2 ≤ γ * Δ) (hq : q ≤ (Cs * H + 2) * γ * Δ)
    (hvW : vW ≤ Cs * u ^ 2 * γ * Δ + γ ^ 2 * Δ) :
    32 * (vW + wb ^ 2) + 200 * H ^ 2 * q ≤
      (32 * (Cs * H ^ 2 + 2) + 200 * H ^ 2 * (Cs * H + 2)) * γ * Δ := by
  obtain ⟨-, -, -, -, hγ2⟩ := relStep_gamma hCs hγ hH hγ0
  have hγ2Δ : γ ^ 2 * Δ ≤ γ * Δ := mul_le_mul_of_nonneg_right hγ2 hΔ
  have h6 : Cs * u ^ 2 * γ * Δ ≤ Cs * H ^ 2 * γ * Δ :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu0 huH 2) hCs.le) hγ.le) hΔ
  have hvw' : vW + wb ^ 2 ≤ (Cs * H ^ 2 + 2) * γ * Δ := by
    have e : (Cs * H ^ 2 + 2) * γ * Δ = Cs * H ^ 2 * γ * Δ + γ * Δ + γ * Δ := by ring
    linarith
  have h7 := mul_le_mul_of_nonneg_left hvw' (by norm_num : (0 : ℝ) ≤ 32)
  have h8 := mul_le_mul_of_nonneg_left hq
    (mul_nonneg (by norm_num) (sq_nonneg H) : (0 : ℝ) ≤ 200 * H ^ 2)
  have e : (32 * (Cs * H ^ 2 + 2) + 200 * H ^ 2 * (Cs * H + 2)) * γ * Δ =
      32 * ((Cs * H ^ 2 + 2) * γ * Δ) + 200 * H ^ 2 * ((Cs * H + 2) * γ * Δ) := by ring
  linarith

/-- The conditional moments of `S = ΔR/R` and of `D = Δ(F/R²)` from the moments of `S` and
`W = ΔF/R²` on the past event `B`, with `u = F/R² ≤ H`. -/
private theorem relStep_quot {Ω : Type*} {m m0 : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hm : m ≤ m0) {B : Set Ω} (hB : MeasurableSet[m] B)
    {S W u : Ω → ℝ} (hS : Measurable S) (hW : Measurable W) (hu : Measurable[m] u)
    {Cs γ Δ σ H : ℝ} (hCs : 0 < Cs) (hγ : 0 < γ) (hΔ : 0 ≤ Δ) (hH : 32 * (Cs ^ 2 + 1) ≤ H)
    (hγ0 : γ ≤ (1 / (16 * (Cs + 1) * H ^ 2)) ^ 2) (hσ0 : 0 ≤ σ) (hσ1 : 47 * H * σ ≤ 1)
    (hσ2 : σ * (Cs + 1) ≤ Real.sqrt γ) (hΔ1 : (Cs + 1) ^ 2 * Δ ≤ 1)
    (hSb : ∀ ω, |S ω| ≤ σ) (hWb : ∀ ω, |W ω| ≤ σ) (hS0 : ∀ ω ∉ B, S ω = 0)
    (hW0 : ∀ ω ∉ B, W ω = 0) (hub : ∀ ω ∈ B, 0 ≤ u ω ∧ u ω ≤ H)
    (h1 : ∀ᵐ ω ∂μ, ω ∈ B → |μ[S | m] ω| ≤ (Cs * Real.sqrt γ + γ ^ 2) * Δ)
    (h2 : ∀ᵐ ω ∂μ, ω ∈ B → μ[fun ω => (S ω - μ[S | m] ω) ^ 2 | m] ω ≤
      Cs * u ω * γ * Δ + γ ^ 2 * Δ)
    (h3 : ∀ᵐ ω ∂μ, ω ∈ B → μ[W | m] ω ≤
      (-u ω + Cs * Real.sqrt (u ω) + Cs * Real.sqrt γ * u ω ^ (3 / 4 : ℝ)) * Δ + γ ^ 2 * Δ)
    (h4 : ∀ᵐ ω ∂μ, ω ∈ B → μ[fun ω => (W ω - μ[W | m] ω) ^ 2 | m] ω ≤
      Cs * u ω ^ 2 * γ * Δ + γ ^ 2 * Δ)
    (h5 : ∀ᵐ ω ∂μ, ω ∈ B → (μ[W | m] ω) ^ 2 ≤ γ * Δ) :
    ∀ᵐ ω ∂μ, ω ∈ B →
      |μ[S | m] ω| ≤ (Cs + 1) * Real.sqrt γ * Δ ∧
      μ[fun ω => S ω ^ 2 | m] ω ≤ (Cs * H + 2) * γ * Δ ∧
      μ[B.indicator (fun ω => (u ω + W ω) / (1 + S ω) ^ 2 - u ω) | m] ω ≤
        (-u ω / 2 + H / 16) * Δ ∧
      μ[fun ω => (B.indicator (fun ω => (u ω + W ω) / (1 + S ω) ^ 2 - u ω) ω) ^ 2 | m] ω ≤
        (32 * (Cs * H ^ 2 + 2) + 200 * H ^ 2 * (Cs * H + 2)) * γ * Δ := by
  have hH32 : 32 ≤ H := by nlinarith [sq_nonneg Cs]
  have hH1 : 1 ≤ H := by linarith
  have hH0 : 0 < H := by linarith
  -- the conditional means
  obtain ⟨sb, hsbdef⟩ : ∃ f : Ω → ℝ, f = μ[S | m] := ⟨_, rfl⟩
  obtain ⟨wb, hwbdef⟩ : ∃ f : Ω → ℝ, f = μ[W | m] := ⟨_, rfl⟩
  have hsbs : StronglyMeasurable[m] sb := hsbdef ▸ stronglyMeasurable_condExp
  have hwbs : StronglyMeasurable[m] wb := hwbdef ▸ stronglyMeasurable_condExp
  have hsbb : ∀ᵐ ω ∂μ, |sb ω| ≤ σ :=
    hsbdef ▸ ae_bdd_abs_condExp_of_ae_bdd_abs (ae_of_all _ hSb)
  have hwbb : ∀ᵐ ω ∂μ, |wb ω| ≤ σ :=
    hwbdef ▸ ae_bdd_abs_condExp_of_ae_bdd_abs (ae_of_all _ hWb)
  have hSi : Integrable S μ := relStep_int hS.aestronglyMeasurable σ (ae_of_all _ hSb)
  have hWi : Integrable W μ := relStep_int hW.aestronglyMeasurable σ (ae_of_all _ hWb)
  have hzero : ∀ {X : Ω → ℝ}, Integrable X μ → (∀ ω ∉ B, X ω = 0) →
      ∀ᵐ ω ∂μ, ω ∉ B → μ[X | m] ω = 0 := by
    intro X hXi hX0
    have e : B.indicator X = X := by
      funext ω
      by_cases h : ω ∈ B
      · rw [Set.indicator_of_mem h]
      · rw [Set.indicator_of_notMem h, hX0 ω h]
    have h := condExp_indicator (m := m) hXi hB
    rw [e] at h
    filter_upwards [h] with ω hω hb
    exact hω.trans (Set.indicator_of_notMem hb _)
  have hsb0 : ∀ᵐ ω ∂μ, ω ∉ B → sb ω = 0 := hsbdef ▸ hzero hSi hS0
  have hwb0 : ∀ᵐ ω ∂μ, ω ∉ B → wb ω = 0 := hwbdef ▸ hzero hWi hW0
  -- the cut off `u`
  obtain ⟨ut, hutdef⟩ : ∃ f : Ω → ℝ, f = B.indicator u := ⟨_, rfl⟩
  have huts : StronglyMeasurable[m] ut := hutdef ▸ (hu.indicator hB).stronglyMeasurable
  have hutb : ∀ ω, 0 ≤ ut ω ∧ ut ω ≤ H := fun ω => by
    by_cases h : ω ∈ B
    · rw [hutdef, Set.indicator_of_mem h]; exact hub ω h
    · rw [hutdef, Set.indicator_of_notMem h]; exact ⟨le_rfl, hH0.le⟩
  -- basic integrabilities
  have hS2i : Integrable (fun ω => S ω ^ 2) μ :=
    relStep_int (hS.pow_const 2).aestronglyMeasurable (σ ^ 2) (ae_of_all _ fun ω => by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hSb ω) 2)
  have hW2i : Integrable (fun ω => W ω ^ 2) μ :=
    relStep_int (hW.pow_const 2).aestronglyMeasurable (σ ^ 2) (ae_of_all _ fun ω => by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hWb ω) 2)
  have hvS : Integrable (fun ω => (S ω - sb ω) ^ 2) μ :=
    relStep_int ((hS.aestronglyMeasurable.sub (hsbs.mono hm).aestronglyMeasurable).pow 2)
      ((2 * σ) ^ 2) (hsbb.mono fun ω hω => by
        rw [abs_pow]
        refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
        exact (abs_sub _ _).trans (by linarith [hSb ω]))
  have hvW : Integrable (fun ω => (W ω - wb ω) ^ 2) μ :=
    relStep_int ((hW.aestronglyMeasurable.sub (hwbs.mono hm).aestronglyMeasurable).pow 2)
      ((2 * σ) ^ 2) (hwbb.mono fun ω hω => by
        rw [abs_pow]
        refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
        exact (abs_sub _ _).trans (by linarith [hWb ω]))
  obtain ⟨D, hDdef⟩ : ∃ f : Ω → ℝ,
      f = B.indicator (fun ω => (u ω + W ω) / (1 + S ω) ^ 2 - u ω) := ⟨_, rfl⟩
  have hum : Measurable u := hu.mono hm le_rfl
  have hDm : Measurable D := hDdef ▸
    (((hum.add hW).div ((measurable_const.add hS).pow_const 2)).sub hum).indicator (hm _ hB)
  have hpt := fun (ω : Ω) (hω : ω ∈ B) =>
    relStep_point hH32 hσ0 hσ1 (hSb ω) (hWb ω) (hub ω hω).1 (hub ω hω).2
  have hDsq : ∀ ω, D ω ^ 2 ≤ 32 * W ω ^ 2 + 200 * H ^ 2 * S ω ^ 2 := by
    intro ω
    by_cases hω : ω ∈ B
    · rw [hDdef, Set.indicator_of_mem hω]; exact (hpt ω hω).2.1
    · rw [hDdef, Set.indicator_of_notMem hω, zero_pow two_ne_zero]
      exact add_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))
        (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (sq_nonneg _))
  have hDb : ∀ ω, |D ω| ≤ 4 * σ + 10 * H * σ := by
    intro ω
    by_cases hω : ω ∈ B
    · rw [hDdef, Set.indicator_of_mem hω]
      exact (hpt ω hω).1.trans (add_le_add (mul_le_mul_of_nonneg_left (hWb ω) (by norm_num))
        (mul_le_mul_of_nonneg_left (hSb ω) (mul_nonneg (by norm_num) hH0.le)))
    · rw [hDdef, Set.indicator_of_notMem hω, abs_zero]
      exact add_nonneg (mul_nonneg (by norm_num) hσ0)
        (mul_nonneg (mul_nonneg (by norm_num) hH0.le) hσ0)
  have hDi : Integrable D μ := relStep_int hDm.aestronglyMeasurable _ (ae_of_all _ hDb)
  have hD2i : Integrable (fun ω => D ω ^ 2) μ :=
    relStep_int (hDm.pow_const 2).aestronglyMeasurable ((4 * σ + 10 * H * σ) ^ 2)
      (ae_of_all _ fun ω => by
        rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hDb ω) 2)
  -- truncated versions of the means, bounded everywhere
  obtain ⟨sc, hscdef⟩ : ∃ f : Ω → ℝ, f = fun ω => max (-σ) (min σ (sb ω)) := ⟨_, rfl⟩
  obtain ⟨wc, hwcdef⟩ : ∃ f : Ω → ℝ, f = fun ω => max (-σ) (min σ (wb ω)) := ⟨_, rfl⟩
  have hscs : StronglyMeasurable[m] sc :=
    hscdef ▸ (measurable_const.max (measurable_const.min hsbs.measurable)).stronglyMeasurable
  have hwcs : StronglyMeasurable[m] wc :=
    hwcdef ▸ (measurable_const.max (measurable_const.min hwbs.measurable)).stronglyMeasurable
  have hclamp : ∀ x : ℝ, |max (-σ) (min σ x)| ≤ σ := fun x =>
    abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hscb : ∀ ω, |sc ω| ≤ σ := fun ω => by rw [hscdef]; exact hclamp _
  have hwcb : ∀ ω, |wc ω| ≤ σ := fun ω => by rw [hwcdef]; exact hclamp _
  have hsce : ∀ᵐ ω ∂μ, sc ω = sb ω := hsbb.mono fun ω hω => by
    obtain ⟨a, b⟩ := abs_le.1 hω
    rw [hscdef]
    simp only [min_eq_right b, max_eq_right a]
  have hwce : ∀ᵐ ω ∂μ, wc ω = wb ω := hwbb.mono fun ω hω => by
    obtain ⟨a, b⟩ := abs_le.1 hω
    rw [hwcdef]
    simp only [min_eq_right b, max_eq_right a]
  -- the conditional expectation of the majorant of `D`
  have utX : ∀ ω, |2 * ut ω| ≤ 2 * H := fun ω => by
    rw [abs_of_nonneg (by linarith [(hutb ω).1])]; linarith [(hutb ω).2]
  have utY : ∀ ω, |3 * ut ω + 1| ≤ 3 * H + 1 := fun ω => by
    rw [abs_of_nonneg (by linarith [(hutb ω).1])]; linarith [(hutb ω).2]
  have t1 : Integrable W μ ∧ μ[W | m] =ᵐ[μ] wb := ⟨hWi, hwbdef ▸ Filter.EventuallyEq.rfl⟩
  have tS : Integrable S μ ∧ μ[S | m] =ᵐ[μ] sb := ⟨hSi, hsbdef ▸ Filter.EventuallyEq.rfl⟩
  have tq : Integrable (fun ω => S ω ^ 2) μ ∧
      μ[fun ω => S ω ^ 2 | m] =ᵐ[μ] μ[fun ω => S ω ^ 2 | m] := ⟨hS2i, Filter.EventuallyEq.rfl⟩
  have t2 := relStep_mul (μ := μ) hm (huts.const_mul 2) (2 * H) utX tS
  have t3 := relStep_mul (μ := μ) hm ((huts.const_mul 3).add_const 1) (3 * H + 1) utY tq
  have t4 := relStep_mul (μ := μ) hm (a := fun _ => 1 / H) stronglyMeasurable_const (1 / H)
    (fun _ => (abs_of_nonneg (one_div_nonneg.2 hH0.le)).le)
    (X := fun ω => (W ω - wb ω) ^ 2) ⟨hvW, Filter.EventuallyEq.rfl⟩
  have t5 := relStep_mul (μ := μ) hm (a := fun _ => H) stronglyMeasurable_const H
    (fun _ => (abs_of_nonneg hH0.le).le)
    (X := fun ω => (S ω - sb ω) ^ 2) ⟨hvS, Filter.EventuallyEq.rfl⟩
  have t6 := relStep_mul (μ := μ) hm (hwcs.const_mul 2) (2 * σ) (fun ω => by
    rw [abs_mul, abs_two]; linarith [hwcb ω]) tS
  have t7 := relStep_mul (μ := μ) hm (hscs.const_mul 2) (2 * σ) (fun ω => by
    rw [abs_mul, abs_two]; linarith [hscb ω]) t1
  have t8 := relStep_past (μ := μ) hm (a := fun ω => 2 * wc ω * sc ω)
    ((hwcs.const_mul 2).mul hscs) (2 * σ * σ) (ae_of_all _ fun ω => by
      rw [abs_mul, abs_mul, abs_two]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hwcb ω) zero_le_two) (hscb ω) (abs_nonneg _)
        (mul_nonneg zero_le_two hσ0))
  have tall := relStep_add (relStep_sub (relStep_sub (relStep_add (relStep_add (relStep_add
    (relStep_sub t1 t2) t3) t4) t5) t6) t7) t8
  have hDle : D ≤ᵐ[μ] fun ω => W ω - 2 * ut ω * S ω + (3 * ut ω + 1) * S ω ^ 2 +
      1 / H * (W ω - wb ω) ^ 2 + H * (S ω - sb ω) ^ 2 - 2 * wc ω * S ω - 2 * sc ω * W ω +
      2 * wc ω * sc ω := by
    filter_upwards [hsb0, hwb0, hsce, hwce] with ω a1 a2 a3 a4
    rw [a3, a4]
    by_cases hω : ω ∈ B
    · have hut : ut ω = u ω := by rw [hutdef, Set.indicator_of_mem hω]
      rw [hDdef, Set.indicator_of_mem hω, hut]
      exact (hpt ω hω).2.2 (sb ω) (wb ω)
    · rw [hDdef, Set.indicator_of_notMem hω, hS0 ω hω, hW0 ω hω, a1 hω, a2 hω]
      simp
  have hDE := condExp_mono (m := m) hDi tall.1 hDle
  have hsq1 := relStep_var (μ := μ) hm hS σ hSb
  have hsq2 := relStep_var (μ := μ) hm hW σ hWb
  rw [← hsbdef] at hsq1
  rw [← hwbdef] at hsq2
  have hD2le : (fun ω => D ω ^ 2) ≤ᵐ[μ] fun ω => 32 * W ω ^ 2 + 200 * H ^ 2 * S ω ^ 2 :=
    ae_of_all _ hDsq
  have d1 := relStep_mul (μ := μ) hm (a := fun _ => (32 : ℝ)) stronglyMeasurable_const 32
    (fun _ => (abs_of_nonneg (by norm_num)).le) (X := fun ω => W ω ^ 2)
    (x := μ[fun ω => W ω ^ 2 | m]) ⟨hW2i, Filter.EventuallyEq.rfl⟩
  have d2 := relStep_mul (μ := μ) hm (a := fun _ => 200 * H ^ 2) stronglyMeasurable_const
    (200 * H ^ 2) (fun _ => (abs_of_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))).le) tq
  have dall := relStep_add d1 d2
  have hD2E := condExp_mono (m := m) hD2i dall.1 hD2le
  have hqnn : 0 ≤ᵐ[μ] μ[fun ω => S ω ^ 2 | m] :=
    condExp_nonneg (ae_of_all _ fun ω => sq_nonneg _)
  rw [← hsbdef, ← hDdef]
  rw [← hsbdef] at h1 h2
  rw [← hwbdef] at h3 h4 h5
  filter_upwards [h1, h2, h3, h4, h5, hDE, hD2E, tall.2, dall.2, hsq1, hsq2, hsce, hwce, hqnn]
    with ω a1 a2 a3 a4 a5 aD aD2 aT aT2 av1 av2 a6 a7 a8 hω
  obtain ⟨hu0, huH⟩ := hub ω hω
  have hut : ut ω = u ω := by rw [hutdef, Set.indicator_of_mem hω]
  obtain ⟨q, hqdef⟩ : ∃ q, q = μ[fun ω => S ω ^ 2 | m] ω := ⟨_, rfl⟩
  have hq0 : 0 ≤ q := hqdef ▸ a8
  have hqe : q = μ[fun ω => (S ω - sb ω) ^ 2 | m] ω + sb ω ^ 2 := by
    rw [av1, hqdef]; ring
  obtain ⟨hs', hsb2, hq, hvS'⟩ := relStep_second hCs hγ hΔ hH1 hγ0 hΔ1 huH (a1 hω) (a2 hω) hqe
  rw [← hqdef]
  refine ⟨hs', hq, ?_, ?_⟩
  · have haD := aD.trans_eq aT
    rw [hut, a6, a7, ← hqdef] at haD
    have hwσ : |wb ω| ≤ σ := a7 ▸ hwcb ω
    exact haD.trans (relStep_drift hCs hγ hΔ hH hγ0 hσ0 hσ2 hu0 huH hs' hwσ (a3 hω) hq0 hq
      hvS' (a4 hω))
  · have haD := aD2.trans_eq aT2
    rw [← hqdef] at haD
    have e : μ[fun ω => W ω ^ 2 | m] ω =
        μ[fun ω => (W ω - wb ω) ^ 2 | m] ω + wb ω ^ 2 := by
      rw [av2]; ring
    rw [e] at haD
    exact haD.trans (relStep_moment hCs hγ hΔ hH1 hγ0 hu0 huH (a5 hω) hq (a4 hω))

/-! ### Mesh sizes and increments -/

/-- `x^{3/2} = x√x`. -/
private theorem relStep_rpow32 {x : ℝ} (hx : 0 ≤ x) : x ^ (3 / 2 : ℝ) = x * Real.sqrt x := by
  rw [Real.sqrt_eq_rpow, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num]
  rcases hx.eq_or_lt with h | h
  · subst h
    rw [Real.zero_rpow (by norm_num), zero_mul]
  · rw [Real.rpow_add h, Real.rpow_one]

/-- The sizes of one mesh step against `N = N_g`: with `Δ ≤ N^{−(2A_F+36)}`, `v ≤ γΔ`,
`x² ≤ N` and `V = L² ≤ N`, the increments are small against the cap radius, `γ` and the
remainders. -/
private theorem relStep_sizes {N V γ Δ v x AF a a₀ C' c Cc H Cs κ : ℝ} (hN : 60 ≤ N)
    (hV1 : 1 ≤ V) (hVN : V ≤ N) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (hγV : 1 / γ ≤ V) (hΔ0 : 0 ≤ Δ)
    (hΔ : Δ ≤ N ^ (-(2 * AF + 36))) (hv0 : 0 ≤ v) (hv : v ≤ γ * Δ) (hx1 : 1 ≤ x)
    (hxN : x ^ 2 ≤ N) (hκ : 0 ≤ κ)
    (hAF : max C' 0 + 3 * κ + max a₀ 0 + max a 0 + 30 ≤ AF) (hc : 0 < c) (hcN : 1 / c ≤ N)
    (hCc : max Cc 1 ≤ N) (hH : 47 * H ≤ N) (hCs : 0 < Cs) (hCsN : Cs + 1 ≤ N)
    (hsH : 1 + Real.sqrt H ≤ N) :
    Δ ≤ c * V ^ (-a₀) ∧ Real.sqrt v * x ≤ c * V ^ (-a₀) ∧
      (0 ≤ max Cc 1 * V ^ (max a 0) * max (Real.sqrt v * x) Δ ∧
        47 * H * (max Cc 1 * V ^ (max a 0) * max (Real.sqrt v * x) Δ) ≤ 1 ∧
        max Cc 1 * V ^ (max a 0) * max (Real.sqrt v * x) Δ * (Cs + 1) ≤ Real.sqrt γ) ∧
      (Cs + 1) ^ 2 * Δ ≤ 1 ∧
      v ^ (3 / 2 : ℝ) * V ^ C' * (1 + Real.sqrt H) ≤ γ ^ 2 * Δ * (N ^ (-κ)) ^ 3 ∧
      (max Cc 1 * V ^ (max a 0) * (Δ + v * V / 2 +
        (V ^ (3 / 2 : ℝ) * v ^ (3 / 2 : ℝ) / 2 + v * gaussTail V x))) ^ 2 ≤ γ * Δ := by
  have hN1 : 1 ≤ N := by linarith
  have hN0 : 0 < N := by linarith
  have hmono : ∀ {p q : ℝ}, p ≤ q → N ^ p ≤ N ^ q := fun h =>
    Real.rpow_le_rpow_of_exponent_le hN1 h
  have he : 0 ≤ max C' 0 := le_max_right _ _
  have hm : 0 ≤ max a₀ 0 := le_max_right _ _
  have hb : 0 ≤ max a 0 := le_max_right _ _
  have hAF0 : 30 ≤ AF := by linarith
  have hNinv : N ^ (-1 : ℝ) = N⁻¹ := Real.rpow_neg_one N
  have hvΔ : v ≤ Δ := hv.trans (mul_le_of_le_one_left hΔ0 hγ1)
  have hΔ1 : Δ ≤ 1 := hΔ.trans
    ((hmono (show -(2 * AF + 36) ≤ 0 by linarith)).trans_eq (Real.rpow_zero N))
  have hsΔ : Real.sqrt Δ ≤ N ^ (-(AF + 18)) := by
    refine (Real.sqrt_le_left (Real.rpow_nonneg hN0.le _)).2 (hΔ.trans_eq ?_)
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le]
    congr 1
    push_cast
    ring
  have hxle : x ≤ N := (le_self_pow₀ hx1 two_ne_zero).trans hxN
  have hvx : Real.sqrt v * x ≤ N ^ (-(AF + 17)) := by
    have h1 := mul_le_mul ((Real.sqrt_le_sqrt hvΔ).trans hsΔ) hxle (by linarith)
      (Real.rpow_nonneg hN0.le _)
    refine h1.trans_eq ?_
    rw [← Real.rpow_add_one hN0.ne']
    congr 1
    ring
  have hΔδ : Δ ≤ N ^ (-(AF + 17)) := hΔ.trans (hmono (by linarith))
  have hmax : max (Real.sqrt v * x) Δ ≤ N ^ (-(AF + 17)) := max_le hvx hΔδ
  have hmax0 : 0 ≤ max (Real.sqrt v * x) Δ := le_max_of_le_right hΔ0
  have hcap : N ^ (-(AF + 17)) ≤ c * V ^ (-a₀) := by
    have h1 : N ^ (-1 : ℝ) ≤ c := by
      rw [hNinv]
      refine inv_le_of_inv_le₀ hc ?_
      rwa [one_div] at hcN
    have h2 : N ^ (-max a₀ 0) ≤ V ^ (-a₀) :=
      (Real.rpow_le_rpow_of_nonpos (by linarith) hVN (by linarith)).trans
        (Real.rpow_le_rpow_of_exponent_le hV1 (neg_le_neg (le_max_left _ _)))
    refine le_trans ?_ (mul_le_mul h1 h2 (Real.rpow_nonneg hN0.le _) hc.le)
    rw [← Real.rpow_add hN0]
    exact hmono (by linarith)
  have hVb : V ^ (max a 0) ≤ N ^ (max a 0) := Real.rpow_le_rpow (by linarith) hVN hb
  have hVb0 : 0 ≤ V ^ (max a 0) := Real.rpow_nonneg (by linarith) _
  have hcc : 0 ≤ max Cc 1 := le_max_of_le_right zero_le_one
  have hccb : max Cc 1 * V ^ (max a 0) ≤ N ^ (max a 0 + 1) := by
    rw [Real.rpow_add_one hN0.ne', mul_comm (N ^ (max a 0))]
    exact mul_le_mul hCc hVb hVb0 hN0.le
  have hγN : N⁻¹ ≤ γ := by
    refine inv_le_of_inv_le₀ hγ0 ?_
    rw [← one_div]
    exact hγV.trans hVN
  have hγs : γ ≤ Real.sqrt γ :=
    Real.le_sqrt_of_sq_le (by rw [sq]; exact mul_le_of_le_one_left hγ0.le hγ1)
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = max Cc 1 * V ^ (max a 0) * max (Real.sqrt v * x) Δ := ⟨_, rfl⟩
  have hσ0 : 0 ≤ σ := hσ ▸ mul_nonneg (mul_nonneg hcc hVb0) hmax0
  have hσN : σ ≤ N ^ (-16 : ℝ) := by
    have h1 := mul_le_mul hccb hmax hmax0 (Real.rpow_nonneg hN0.le _)
    rw [← Real.rpow_add hN0, ← hσ] at h1
    exact h1.trans (hmono (by
      have := le_max_left a 0
      linarith))
  have h15 : N * N ^ (-16 : ℝ) ≤ N⁻¹ := by
    rw [mul_comm, ← Real.rpow_add_one hN0.ne', ← hNinv]
    exact hmono (by norm_num)
  have hNi1 : N⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hN1
  have hσ1 : 47 * H * σ ≤ 1 :=
    (mul_le_mul hH hσN hσ0 hN0.le).trans (h15.trans hNi1)
  have hσ2 : σ * (Cs + 1) ≤ Real.sqrt γ := by
    refine le_trans ?_ (hγN.trans hγs)
    refine (mul_le_mul hσN hCsN (by linarith) (Real.rpow_nonneg hN0.le _)).trans ?_
    rw [mul_comm]
    exact h15
  have hΔC : (Cs + 1) ^ 2 * Δ ≤ 1 := by
    have h1 := mul_le_mul (pow_le_pow_left₀ (by linarith) hCsN 2) hΔδ hΔ0 (sq_nonneg N)
    refine h1.trans ?_
    rw [← Real.rpow_natCast, ← Real.rpow_add hN0]
    refine (hmono (show ((2 : ℕ) : ℝ) + -(AF + 17) ≤ 0 by push_cast; linarith)).trans_eq
      (Real.rpow_zero N)
  have hv32 : v ^ (3 / 2 : ℝ) ≤ Δ * N ^ (-(AF + 18)) := by
    refine (Real.rpow_le_rpow hv0 hvΔ (by norm_num)).trans ?_
    rw [relStep_rpow32 hΔ0]
    exact mul_le_mul_of_nonneg_left hsΔ hΔ0
  have hv320 : 0 ≤ v ^ (3 / 2 : ℝ) := Real.rpow_nonneg hv0 _
  have hrem : v ^ (3 / 2 : ℝ) * V ^ C' * (1 + Real.sqrt H) ≤ γ ^ 2 * Δ * (N ^ (-κ)) ^ 3 := by
    have h1 : V ^ C' ≤ N ^ (max C' 0) :=
      (Real.rpow_le_rpow_of_exponent_le hV1 (le_max_left _ _)).trans
        (Real.rpow_le_rpow (by linarith) hVN he)
    have h2 := mul_le_mul (mul_le_mul hv32 h1 (Real.rpow_nonneg (by linarith) _)
      (mul_nonneg hΔ0 (Real.rpow_nonneg hN0.le _))) hsH
      (add_nonneg zero_le_one (Real.sqrt_nonneg _))
      (mul_nonneg (mul_nonneg hΔ0 (Real.rpow_nonneg hN0.le _)) (Real.rpow_nonneg hN0.le _))
    have h3 : Δ * N ^ (-(AF + 18)) * N ^ (max C' 0) * N =
        Δ * N ^ (-(AF + 18) + max C' 0 + 1) := by
      rw [Real.rpow_add_one hN0.ne', Real.rpow_add hN0]
      ring
    have h4 : Δ * (N⁻¹ ^ 2 * (N ^ (-κ)) ^ 3) ≤ Δ * (γ ^ 2 * (N ^ (-κ)) ^ 3) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (inv_nonneg.2 hN0.le) hγN 2)
        (pow_nonneg (Real.rpow_nonneg hN0.le _) 3)) hΔ0
    have h5 : N⁻¹ ^ 2 * (N ^ (-κ)) ^ 3 = N ^ (-2 - 3 * κ) := by
      rw [← hNinv, ← Real.rpow_natCast (N ^ (-1 : ℝ)), ← Real.rpow_natCast (N ^ (-κ)),
        ← Real.rpow_mul hN0.le, ← Real.rpow_mul hN0.le, ← Real.rpow_add hN0]
      congr 1
      push_cast
      ring
    have h6 : Δ * N ^ (-(AF + 18) + max C' 0 + 1) ≤ Δ * N ^ (-2 - 3 * κ) :=
      mul_le_mul_of_nonneg_left (hmono (by linarith)) hΔ0
    rw [h5] at h4
    refine (h2.trans (h3.le.trans (h6.trans h4))).trans_eq ?_
    ring
  have hbr : (max Cc 1 * V ^ (max a 0) * (Δ + v * V / 2 +
      (V ^ (3 / 2 : ℝ) * v ^ (3 / 2 : ℝ) / 2 + v * gaussTail V x))) ^ 2 ≤ γ * Δ := by
    have hV32 : V ^ (3 / 2 : ℝ) ≤ N ^ 2 := by
      refine (Real.rpow_le_rpow_of_exponent_le hV1 (show (3 / 2 : ℝ) ≤ (2 : ℕ) by
        norm_num)).trans ?_
      rw [Real.rpow_natCast]
      exact pow_le_pow_left₀ (by linarith) hVN 2
    have hv32' : v ^ (3 / 2 : ℝ) ≤ Δ := by
      have h : N ^ (-(AF + 18)) ≤ 1 :=
        (hmono (show -(AF + 18) ≤ 0 by linarith)).trans_eq (Real.rpow_zero N)
      exact hv32.trans (mul_le_of_le_one_right hΔ0 h)
    have hgt0 : 0 ≤ gaussTail V x := by
      unfold gaussTail
      exact mul_nonneg (mul_nonneg (by linarith) (by linarith)) (Real.exp_pos _).le
    have hgt : gaussTail V x ≤ 3 * N ^ 2 := by
      unfold gaussTail
      have h1 : Real.exp (-x ^ 2 / 2) ≤ 1 := Real.exp_le_one_iff.2 (by
        have := sq_nonneg x
        linarith)
      have h2 : V * (x + 1 + V) ≤ N * (3 * N) :=
        mul_le_mul hVN (by linarith) (by linarith) hN0.le
      have h3 := mul_le_mul h2 h1 (Real.exp_pos _).le (by positivity)
      linarith
    have hbr0 : 0 ≤ Δ + v * V / 2 + (V ^ (3 / 2 : ℝ) * v ^ (3 / 2 : ℝ) / 2 +
        v * gaussTail V x) := by
      have h1 : 0 ≤ v * V := mul_nonneg hv0 (by linarith)
      have h2 : 0 ≤ V ^ (3 / 2 : ℝ) * v ^ (3 / 2 : ℝ) :=
        mul_nonneg (Real.rpow_nonneg (by linarith) _) hv320
      have h3 : 0 ≤ v * gaussTail V x := mul_nonneg hv0 hgt0
      linarith
    have hbr5 : Δ + v * V / 2 + (V ^ (3 / 2 : ℝ) * v ^ (3 / 2 : ℝ) / 2 + v * gaussTail V x) ≤
        N ^ 3 * Δ := by
      have h1 : v * V ≤ Δ * N := mul_le_mul hvΔ hVN (by linarith) hΔ0
      have h2 : V ^ (3 / 2 : ℝ) * v ^ (3 / 2 : ℝ) ≤ N ^ 2 * Δ :=
        mul_le_mul hV32 hv32' hv320 (sq_nonneg N)
      have h3 : v * gaussTail V x ≤ Δ * (3 * N ^ 2) := mul_le_mul hvΔ hgt hgt0 hΔ0
      have hNN : N ≤ N ^ 2 := le_self_pow₀ hN1 two_ne_zero
      have h12 : 1 ≤ N ^ 2 := one_le_pow₀ hN1
      have h4 : Δ ≤ Δ * N ^ 2 := le_mul_of_one_le_right hΔ0 h12
      have h5 : Δ * N ≤ Δ * N ^ 2 := mul_le_mul_of_nonneg_left hNN hΔ0
      have h6 : 5 * (Δ * N ^ 2) ≤ N * (Δ * N ^ 2) :=
        mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hΔ0 (sq_nonneg N))
      have e : N * (Δ * N ^ 2) = N ^ 3 * Δ := by ring
      linarith
    have h1 := mul_le_mul hccb hbr5 hbr0 (Real.rpow_nonneg hN0.le _)
    have e : N ^ (max a 0 + 1) * (N ^ 3 * Δ) = N ^ (max a 0 + 4) * Δ := by
      rw [show max a 0 + 4 = (max a 0 + 1) + (3 : ℕ) by push_cast; ring,
        Real.rpow_add_natCast hN0.ne']
      ring
    rw [e] at h1
    refine (pow_le_pow_left₀ (mul_nonneg (mul_nonneg hcc hVb0) hbr0) h1 2).trans ?_
    have h2 : (N ^ (max a 0 + 4)) ^ 2 * Δ ≤ N⁻¹ := by
      have h3 := mul_le_mul_of_nonneg_left hΔ (sq_nonneg (N ^ (max a 0 + 4)))
      refine h3.trans ?_
      rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le, ← Real.rpow_add hN0, ← hNinv]
      refine hmono ?_
      have := le_max_left a 0
      push_cast
      linarith
    have e2 : (N ^ (max a 0 + 4) * Δ) ^ 2 = ((N ^ (max a 0 + 4)) ^ 2 * Δ) * Δ := by ring
    rw [e2]
    exact mul_le_mul_of_nonneg_right (h2.trans hγN) hΔ0
  rw [← hσ]
  exact ⟨hΔδ.trans hcap, hvx.trans hcap, ⟨hσ0, hσ1, hσ2⟩, hΔC, hrem, hbr⟩

/-- The relative increments of `R` and `F` over a move of size `ρ` and a time step `Δ` inside the
cap radius. -/
private theorem relStep_incr {l : ℕ} [NeZero l] {H0 : Matrix (Site l) (Site l) ℂ}
    {E γ V s Δ ρ r a Cc : ℝ} {Z Z' : Site l → ℝ} (ξ : Site l → ℂ) (hV : 1 ≤ V) (hΔ0 : 0 ≤ Δ)
    (hΔr : Δ ≤ r) (hρr : ρ ≤ r) (hZ : ‖Z' - Z‖ ≤ ρ)
    (hR : JointCap (fun p => Rq (stateData' H0 E γ p) ξ) Z s r
      (Cc * V ^ a * Rq (stateData' H0 E γ (Z, s)) ξ))
    (hF : JointCap (fun p => Fq (stateData' H0 E γ p) ξ) Z s r
      (Cc * V ^ a * Rq (stateData' H0 E γ (Z, s)) ξ ^ 2)) :
    |Rq (stateData' H0 E γ (Z', s + Δ)) ξ - Rq (stateData' H0 E γ (Z, s)) ξ| ≤
        max Cc 1 * V ^ (max a 0) * max ρ Δ * Rq (stateData' H0 E γ (Z, s)) ξ ∧
      |Fq (stateData' H0 E γ (Z', s + Δ)) ξ - Fq (stateData' H0 E γ (Z, s)) ξ| ≤
        max Cc 1 * V ^ (max a 0) * max ρ Δ * Rq (stateData' H0 E γ (Z, s)) ξ ^ 2 := by
  have htime : |s + Δ - s| = Δ := by rw [add_sub_cancel_left, abs_of_nonneg hΔ0]
  have h1 : ‖Z' - Z‖ ≤ r := hZ.trans hρr
  have h2 : |s + Δ - s| ≤ r := htime.le.trans hΔr
  have hm : max ‖Z' - Z‖ |s + Δ - s| ≤ max ρ Δ := by rw [htime]; exact max_le_max hZ le_rfl
  have hm0 : 0 ≤ max ‖Z' - Z‖ |s + Δ - s| := le_max_of_le_left (norm_nonneg _)
  have hK : ∀ M : ℝ, 0 ≤ M → Cc * V ^ a * M * max ‖Z' - Z‖ |s + Δ - s| ≤
      max Cc 1 * V ^ (max a 0) * max ρ Δ * M := by
    intro M hM
    have hcc : 0 ≤ max Cc 1 := le_max_of_le_right zero_le_one
    have hVa : 0 ≤ V ^ a := Real.rpow_nonneg (by linarith) _
    have h3 : Cc * V ^ a ≤ max Cc 1 * V ^ (max a 0) :=
      mul_le_mul (le_max_left _ _) (Real.rpow_le_rpow_of_exponent_le hV (le_max_left _ _)) hVa hcc
    have h4 := mul_le_mul (mul_le_mul_of_nonneg_right h3 hM) hm hm0
      (mul_nonneg (mul_nonneg hcc (Real.rpow_nonneg (by linarith) _)) hM)
    refine h4.trans_eq ?_
    ring
  have hR0 : 0 ≤ Rq (stateData' H0 E γ (Z, s)) ξ := dynGenR_Rq_nonneg _ _
  exact ⟨(relStep_lip _ _ _ _ _ hR Z' (s + Δ) h1 h2).trans (hK _ hR0),
    (relStep_lip _ _ _ _ _ hF Z' (s + Δ) h1 h2).trans (hK _ (sq_nonneg _))⟩

/-- `(uR²)^{3/4}√R = u^{3/4}R²`. -/
private theorem relStep_pow34 {u R : ℝ} (hu : 0 ≤ u) (hR : 0 < R) :
    (u * R ^ 2) ^ (3 / 4 : ℝ) * Real.sqrt R = u ^ (3 / 4 : ℝ) * R ^ 2 := by
  rw [Real.mul_rpow hu (sq_nonneg R), Real.sqrt_eq_rpow, mul_assoc]
  congr 1
  rw [← Real.rpow_natCast R 2, ← Real.rpow_mul hR.le, ← Real.rpow_add hR]
  congr 1
  norm_num

/-- Relative one-step bounds behind (10.6) at one grid step of a leg, for a real input chosen at a
past node, on the set where the run is alive and `F ≤ HR²`. -/
theorem rel_step (gp : GuardPar) (hgp : 0 < gp.q ∧ gp.q < 1 ∧ 1 ≤ gp.J ∧ 1 ≤ gp.Ac)
    (aH D : ℝ) (hD : 0 < D) : ∃ C H₀ : ℝ, 1 ≤ C ∧ 1 ≤ H₀ ∧ ∀ H : ℝ, H₀ ≤ H →
    ∃ CH γ₀ : ℝ, 1 ≤ CH ∧ 0 < γ₀ ∧ ∃ AF0 : ℝ, ∀ AF : ℝ, AF0 ≤ AF → ∃ N0 : ℝ,
    ∀ (l : ℕ) [NeZero l] (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (r : Run l n Ωs) (Ng : ℝ)
      (v : GridSpace (Site l) n Ωs → Site l → ℝ) (j₀ j : ℕ),
      RunHyps r gp aH Ng N0 AF D → r.γ ≤ γ₀ → j₀ ≤ j → Measurable[gridPast (r.k₀ + j₀)] v →
      (∀ ω, ∑ x, v ω x ^ 2 ≤ 1) →
      let μ := gridMeasure P
      let R : ℕ → GridSpace (Site l) n Ωs → ℝ := fun i ω => Rq (r.dat ω i) (realVec (v ω))
      let U : ℕ → GridSpace (Site l) n Ωs → ℝ := fun i ω =>
        Fq (r.dat ω i) (realVec (v ω)) / R i ω ^ 2
      let dt := r.t (j + 1) - r.t j
      let A := {ω : GridSpace (Site l) n Ωs | (r.st ω j).1 = true ∧
        (r.st ω j).2 ∈ r.guard ω (r.k₀ + j) ∧ 0 < R j ω ∧ U j ω ≤ H}
      let 𝔼 : (GridSpace (Site l) n Ωs → ℝ) → GridSpace (Site l) n Ωs → ℝ := fun X =>
        μ[A.indicator X | gridPast (r.k₀ + j)]
      ∀ᵐ ω ∂μ, ω ∈ A →
        |𝔼 (fun ω => R (j + 1) ω / R j ω - 1) ω| ≤ C * Real.sqrt r.γ * dt ∧
        𝔼 (fun ω => (R (j + 1) ω / R j ω - 1) ^ 2) ω ≤ CH * r.γ * dt ∧
        𝔼 (fun ω => U (j + 1) ω - U j ω) ω ≤ (-U j ω / 2 + H / 16) * dt ∧
        𝔼 (fun ω => (U (j + 1) ω - U j ω) ^ 2) ω ≤ CH * r.γ * dt := by
  obtain ⟨Cs, C', hCs, AF1, hdyn⟩ := dynamics_step gp hgp aH D
  obtain ⟨c, hc, a₀, a, Cc, hcaps⟩ := dynamics_caps gp.q ⟨hgp.1.le, hgp.2.1⟩ aH
  refine ⟨Cs + 1, 32 * (Cs ^ 2 + 1), by linarith, by nlinarith [sq_nonneg Cs], fun H hH => ?_⟩
  have hH32 : 32 ≤ H := by nlinarith [sq_nonneg Cs]
  have hH0 : 0 ≤ H := by linarith
  have hCsH : 0 ≤ Cs * H := mul_nonneg hCs.le hH0
  have hCH2 : Cs * H + 2 ≤ 32 * (Cs * H ^ 2 + 2) + 200 * H ^ 2 * (Cs * H + 2) := by
    have h1 : 0 ≤ Cs * H ^ 2 := mul_nonneg hCs.le (sq_nonneg _)
    have h2 : 1 ≤ 200 * H ^ 2 := by
      have : 1 ≤ H ^ 2 := one_le_pow₀ (by linarith)
      linarith
    have h3 := le_mul_of_one_le_left (show 0 ≤ Cs * H + 2 by linarith) h2
    linarith
  refine ⟨32 * (Cs * H ^ 2 + 2) + 200 * H ^ 2 * (Cs * H + 2),
    (1 / (16 * (Cs + 1) * H ^ 2)) ^ 2, by linarith, ?_, ?_⟩
  · have : 0 < H := by linarith
    positivity
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = 2 * max aH 0 + 10 := ⟨_, rfl⟩
  have hκ0 : 0 ≤ κ := by
    have := le_max_right aH 0
    linarith
  refine ⟨max AF1 0 + max C' 0 + 3 * κ + max a₀ 0 + max a 0 + 30, fun AF hAF => ?_⟩
  have hAFs : max C' 0 + 3 * κ + max a₀ 0 + max a 0 + 30 ≤ AF := by
    have := le_max_right AF1 0
    linarith
  obtain ⟨N1, hN1⟩ := hdyn AF (by
    have h1 := le_max_left AF1 0
    have h2 := le_max_right C' 0
    have h3 := le_max_right a₀ 0
    have h4 := le_max_right a 0
    linarith)
  refine ⟨max N1 (max 60 (max (1 / c) (max (max Cc 1) (max (47 * H)
    (max (Cs + 1) (1 + Real.sqrt H)))))), ?_⟩
  intro l _ n Ωs _ P _ r Ng v j₀ j hRH hγH hj hv hnorm μ R U dt A 𝔼
  classical
  have h𝔼 : ∀ X, 𝔼 X = (gridMeasure P)[A.indicator X | gridPast (r.k₀ + j)] := fun _ => rfl
  have hμe : μ = gridMeasure P := rfl
  rw [hμe]
  by_cases hk : r.k₀ + j < n
  swap
  · have hdat : ∀ ω, r.dat ω (j + 1) = r.dat ω j := fun ω => by
      unfold Run.dat
      rw [(relStep_st_end r ω j hk).1, (relStep_st_end r ω j hk).2]
    have hE0 : ∀ X : GridSpace (Site l) n Ωs → ℝ, (∀ ω ∈ A, X ω = 0) → 𝔼 X = 0 := by
      intro X hX
      have e : A.indicator X = 0 := by
        funext ω
        by_cases h : ω ∈ A
        · rw [Set.indicator_of_mem h, hX ω h]; rfl
        · rw [Set.indicator_of_notMem h]; rfl
      rw [h𝔼, e, condExp_zero]
    have hRe : ∀ ω, R (j + 1) ω = R j ω := fun ω => by
      change Rq (r.dat ω (j + 1)) (realVec (v ω)) = Rq (r.dat ω j) (realVec (v ω))
      rw [hdat]
    have hUe : ∀ ω, U (j + 1) ω = U j ω := fun ω => by
      change Fq (r.dat ω (j + 1)) (realVec (v ω)) / R (j + 1) ω ^ 2 =
        Fq (r.dat ω j) (realVec (v ω)) / R j ω ^ 2
      rw [hdat, hRe]
    have h1 : ∀ ω ∈ A, R (j + 1) ω / R j ω - 1 = 0 := fun ω h => by
      rw [hRe, div_self h.2.2.1.ne', sub_self]
    have h2 : ∀ ω ∈ A, (R (j + 1) ω / R j ω - 1) ^ 2 = 0 := fun ω h => by
      rw [h1 ω h, zero_pow two_ne_zero]
    have h3 : ∀ ω ∈ A, U (j + 1) ω - U j ω = 0 := fun ω _ => by rw [hUe, sub_self]
    have h4 : ∀ ω ∈ A, (U (j + 1) ω - U j ω) ^ 2 = 0 := fun ω h => by
      rw [h3 ω h, zero_pow two_ne_zero]
    refine ae_of_all _ fun ω _ => ?_
    have hdt : dt = 0 := by
      change r.t (j + 1) - r.t j = 0
      rw [(relStep_st_end r ω j hk).2, sub_self]
    rw [hE0 _ h1, hE0 _ h2, hE0 _ h3, hE0 _ h4, hdt]
    simp
  have hRH2 := hRH
  obtain ⟨hgpr, hbase, -, hmat, ⟨hγ0, hγ1, hγV, hNN, hVN, hmesh, hx1, htr, hxN⟩, hE, hT⟩ := hRH2
  simp only [max_le_iff] at hNN
  obtain ⟨hN1N, hN60, hNc, hNCc, hNH, hNCs, hNsH⟩ := hNN
  have : IsProbabilityMeasure (stdGauss (Site l)) := by unfold stdGauss; infer_instance
  have : IsProbabilityMeasure (gridMeasure (ι := Site l) P) := by
    unfold gridMeasure; infer_instance
  obtain ⟨V, hVdef⟩ : ∃ V : ℝ, V = (l : ℝ) ^ 2 := ⟨_, rfl⟩
  have hV1 : 1 ≤ V := by
    rw [hVdef]
    exact one_le_pow₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne l))
  have hcard : (Fintype.card (Site l) : ℝ) = V := by
    rw [hVdef, Fintype.card_prod, ZMod.card]
    push_cast
    ring
  rw [← hVdef] at hγV hVN
  have hm := gridPast_le (ι := Site l) (n := n) (Ωs := Ωs) (r.k₀ + j)
  -- the run restarted at node `k₀ + j`
  obtain ⟨hzj, hGj, -, -⟩ :=
    run_adapted gp aH D l n Ωs r Ng _ AF (fun _ _ => 1) j hRH measurable_const
  let r' : Run l n Ωs := { r with k₀ := r.k₀ + j, z₀ := fun ω => (r.st ω j).2 }
  have hRH' : RunHyps r' gp aH Ng N1 AF D :=
    ⟨hgpr, ⟨hbase.1.mono (gridPast_mono (Nat.le_add_right _ _)) le_rfl, hbase.2⟩, hzj, hmat,
      ⟨hγ0, hγ1, by rw [← hVdef]; exact hγV, hN1N, by rw [← hVdef]; exact hVN, hmesh, hx1, htr,
        hxN⟩, hE, hT⟩
  -- the input of norm one
  have hvm : Measurable[gridPast (r.k₀ + j)] v :=
    hv.mono (gridPast_mono (Nat.add_le_add_left hj _)) le_rfl
  obtain ⟨tv, htv⟩ : ∃ tv : GridSpace (Site l) n Ωs → ℝ,
      tv = fun ω => Real.sqrt (∑ x, v ω x ^ 2) := ⟨_, rfl⟩
  obtain ⟨ξ, hξ⟩ : ∃ ξ : GridSpace (Site l) n Ωs → Site l → ℂ,
      ξ = fun ω x => ((v ω x / tv ω : ℝ) : ℂ) := ⟨_, rfl⟩
  have hξm : Measurable[gridPast (r.k₀ + j)] ξ := by
    let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast (r.k₀ + j)
    have h1 : ∀ y, Measurable fun ω => v ω y := fun y => (measurable_pi_apply y).comp hvm
    rw [hξ, htv]
    refine Measurable.of_eval fun x => Complex.measurable_ofReal.comp ?_
    exact (h1 x).div (Finset.measurable_sum _ fun y _ => (h1 y).pow_const 2).sqrt
  have hrvm : Measurable[gridPast (r.k₀ + j)] (fun ω => realVec (v ω)) := by
    let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast (r.k₀ + j)
    exact Measurable.of_eval fun x =>
      Complex.measurable_ofReal.comp ((measurable_pi_apply x).comp hvm)
  have htv2 : ∀ ω, tv ω ^ 2 = ∑ x, v ω x ^ 2 := fun ω => by
    rw [htv]; exact Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hsc : ∀ ω, realVec (v ω) = (tv ω : ℂ) • ξ ω := by
    intro ω
    funext x
    simp only [realVec, hξ, Pi.smul_apply, smul_eq_mul]
    rw [← Complex.ofReal_mul]
    congr 1
    by_cases h : tv ω = 0
    · have h0 : ∑ y, v ω y ^ 2 = 0 := by rw [← htv2, h, zero_pow two_ne_zero]
      have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun y _ => sq_nonneg (v ω y))).1 h0 x
        (Finset.mem_univ _)
      rw [h, zero_mul]
      exact (pow_eq_zero_iff two_ne_zero).1 h1
    · field_simp
  have hξn : ∀ ω, ∑ x, ‖ξ ω x‖ ^ 2 = (∑ x, v ω x ^ 2) / tv ω ^ 2 := by
    intro ω
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [hξ]
    simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow]
  have hξ1 : ∀ ω, ∑ x, ‖ξ ω x‖ ^ 2 ≤ 1 := fun ω => by
    rw [hξn, ← htv2]; exact div_self_le_one _
  have hξim : ∀ ω x, (ξ ω x).im = 0 := fun ω x => by rw [hξ]; exact Complex.ofReal_im _
  obtain ⟨R0, hR0⟩ : ∃ f : GridSpace (Site l) n Ωs → ℝ, f = fun ω => Rq (r'.dat ω 0) (ξ ω) :=
    ⟨_, rfl⟩
  obtain ⟨R1, hR1⟩ : ∃ f : GridSpace (Site l) n Ωs → ℝ, f = fun ω => Rq (r'.dat ω 1) (ξ ω) :=
    ⟨_, rfl⟩
  obtain ⟨F0, hF0⟩ : ∃ f : GridSpace (Site l) n Ωs → ℝ, f = fun ω => Fq (r'.dat ω 0) (ξ ω) :=
    ⟨_, rfl⟩
  obtain ⟨F1, hF1⟩ : ∃ f : GridSpace (Site l) n Ωs → ℝ, f = fun ω => Fq (r'.dat ω 1) (ξ ω) :=
    ⟨_, rfl⟩
  -- the guard event at the node
  obtain ⟨G, hGdef⟩ : ∃ G : Set (GridSpace (Site l) n Ωs),
      G = {ω | (r'.st ω 0).1 = true ∧ (r'.st ω 0).2 ∈ r'.guard ω (r'.k₀ + 0)} := ⟨_, rfl⟩
  have hGmem : ∀ ω, ω ∈ G ↔ (r.st ω j).2 ∈ r.guard ω (r.k₀ + j) := fun ω => by
    rw [hGdef]; exact ⟨fun h => h.2, fun h => ⟨rfl, h⟩⟩
  obtain ⟨-, hGm, hR0m', hF0m'⟩ :=
    run_adapted gp aH D l n Ωs r' Ng _ AF ξ 0 hRH' hξm
  have hR0m : Measurable[gridPast (r.k₀ + j)] R0 := hR0 ▸ hR0m'
  have hF0m : Measurable[gridPast (r.k₀ + j)] F0 := hF0 ▸ hF0m'
  replace hGm : MeasurableSet[gridPast (r.k₀ + j)] G := hGdef ▸ hGm
  obtain ⟨-, -, hR1m', hF1m'⟩ :=
    run_adapted gp aH D l n Ωs r' Ng _ AF ξ 1 hRH' hξm
  have hR1m : Measurable R1 := hR1 ▸ hR1m'.mono (gridPast_le _) le_rfl
  have hF1m : Measurable F1 := hF1 ▸ hF1m'.mono (gridPast_le _) le_rfl
  have hR0m0 : Measurable R0 := hR0m.mono hm le_rfl
  have hF0m0 : Measurable F0 := hF0m.mono hm le_rfl
  -- the move of the step
  obtain ⟨vv, hvv⟩ : ∃ vv : ℝ, vv = r.g.stepVarN r.γ (r.k₀ + j) := ⟨_, rfl⟩
  have hmove : ∀ ω, (r.st ω j).2 ∈ r.guard ω (r.k₀ + j) →
      (r'.st ω 1).2 = (r.st ω j).2 + (if ω.2.1 ⟨r.k₀ + j, hk⟩ ∈ gaussFreezeSet r.x then
        Real.sqrt vv • ω.2.1 ⟨r.k₀ + j, hk⟩ else 0) := fun ω h => by
    rw [hvv]; exact relStep_st_succ r' ω 0 hk rfl h
  have hx0 : 0 ≤ r.x := by linarith
  have hmsize : ∀ ω, (r.st ω j).2 ∈ r.guard ω (r.k₀ + j) →
      ‖(r'.st ω 1).2 - (r.st ω j).2‖ ≤ Real.sqrt vv * r.x := fun ω h => by
    rw [hmove ω h, add_sub_cancel_left]
    split_ifs with hw
    · rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      refine mul_le_mul_of_nonneg_left ((pi_norm_le_iff_of_nonneg hx0).2 fun y => ?_)
        (Real.sqrt_nonneg _)
      rw [Real.norm_eq_abs]
      exact hw y
    · rw [norm_zero]; exact mul_nonneg (Real.sqrt_nonneg _) hx0
  -- sizes of the step
  have hstep := i9_step r.g hk
  have hΔ0 : 0 ≤ dt := by
    change 0 ≤ gridTime r.g (r.k₀ + j + 1) - gridTime r.g (r.k₀ + j)
    exact sub_nonneg.2 hstep.1.le
  have hΔm : dt ≤ Ng ^ (-(2 * AF + 36)) := hstep.2.trans hmesh
  have hs0 : 0 ≤ r.t j := chain_time_nonneg _ _
  have hsV : r.t j ≤ 1 + Real.log V := by
    rw [hVdef]; exact (i9_time_le_end r.g (r.k₀ + j)).trans hT
  have hvve : vv = remVar r.γ (r.t j) * (1 - Real.exp (-dt)) := by
    rw [hvv]; exact relStep_stepVar r.g r.γ hk
  have he1 : 0 ≤ 1 - Real.exp (-dt) :=
    sub_nonneg.2 (Real.exp_le_one_iff.2 (neg_nonpos.2 hΔ0))
  have hβ0 : 0 ≤ remVar r.γ (r.t j) := mul_nonneg hγ0.le (Real.exp_pos _).le
  have hβγ : remVar r.γ (r.t j) ≤ r.γ :=
    mul_le_of_le_one_right hγ0.le (Real.exp_le_one_iff.2 (neg_nonpos.2 hs0))
  have hvv0 : 0 ≤ vv := hvve ▸ mul_nonneg hβ0 he1
  have hvvγ : vv ≤ r.γ * dt := by
    rw [hvve]
    refine mul_le_mul hβγ ?_ he1 hγ0.le
    have := Real.add_one_le_exp (-dt)
    linarith
  obtain ⟨hΔρ, hvρ, ⟨hσ0, hσ1, hσ2⟩, hΔC, hrem, hbr⟩ :=
    relStep_sizes (κ := κ) (C' := C') (a := a) (a₀ := a₀) hN60 hV1 hVN hγ0 hγ1 hγV hΔ0 hΔm
      hvv0 hvvγ hx1 hxN hκ0 hAFs hc hNc (max_le hNCc.1 hNCc.2) hNH hCs hNCs hNsH
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = max Cc 1 * V ^ (max a 0) * max (Real.sqrt vv * r.x) dt :=
    ⟨_, rfl⟩
  rw [← hσ] at hσ0 hσ1 hσ2
  -- caps at the guard states
  have hcapG : ∀ ω, (r.st ω j).2 ∈ r.guard ω (r.k₀ + j) →
      JointCap (fun p => Rq (stateData' (r.H0 ω) r.E r.γ p) (ξ ω)) (r.st ω j).2 (r.t j)
          (c * V ^ (-a₀)) (Cc * V ^ a * Rq (stateData' (r.H0 ω) r.E r.γ
            ((r.st ω j).2, r.t j)) (ξ ω)) ∧
        JointCap (fun p => Fq (stateData' (r.H0 ω) r.E r.γ p) (ξ ω)) (r.st ω j).2 (r.t j)
          (c * V ^ (-a₀)) (Cc * V ^ a * Rq (stateData' (r.H0 ω) r.E r.γ
            ((r.st ω j).2, r.t j)) (ξ ω) ^ 2) := by
    intro ω h
    have hpt : CappedPt (r.H0 ω) r.E r.γ gp.q V ((r.st ω j).2) (r.t j) := by
      rw [← hgpr, hVdef]
      exact ⟨h.1, h.2.1.1, h.2.2⟩
    have h' := hcaps l (r.H0 ω) r.E r.γ V (r.t j) (r.st ω j).2 (ξ ω) (hVdef ▸ hmat ω) hE hγ0
      hγ1 hV1 hγV hVdef.ge hs0 hsV hpt
    exact ⟨h'.1, h'.2.1⟩
  have hquad : ∀ ω, (r.st ω j).2 ∈ r.guard ω (r.k₀ + j) →
      R0 ω ≤ 3 * V ^ 6 ∧ (∑ x, ‖ξ ω x‖ ^ 2 = 1 → Ng ^ (-κ) ≤ R0 ω) := by
    intro ω h
    have h1 : (r.st ω j).2 ∈ r.guard ω (r.k₀ + j) := h
    have hop : OpNormLe (r.H0 ω) (V ^ (max aH 0)) := by
      intro x
      have h2 := (hmat ω).2 x
      rw [← hVdef] at h2
      refine h2.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ?_ ?_ 2)
        (Finset.sum_nonneg fun _ _ => sq_nonneg _))
      · exact Real.rpow_nonneg (by linarith) _
      · exact Real.rpow_le_rpow_of_exponent_le hV1 (le_max_left _ _)
    have hcap : FieldCap (stateData' (r.H0 ω) r.E r.γ ((r.st ω j).2, r.t j)) V := by
      rw [hVdef]; exact h1.2.2
    have hq := relStep_quad (hbase.2 ω) hop (le_max_right aH 0) hγ0 hγ1 hV1 hγV hcard hs0 hsV
      h1.1 hcap (ξ ω)
    have hR0e : R0 ω = Rq (stateData' (r.H0 ω) r.E r.γ ((r.st ω j).2, r.t j)) (ξ ω) := by
      rw [hR0]; rfl
    rw [hR0e]
    refine ⟨hq.1 (hξ1 ω), fun h2 => ?_⟩
    have h3 := hq.2 h2
    have hNg0 : 0 < Ng := by linarith
    have h4 : 60 * V ^ (2 * max aH 0 + 9) ≤ Ng ^ κ := by
      have h5 : V ^ (2 * max aH 0 + 9) ≤ Ng ^ (2 * max aH 0 + 9) :=
        Real.rpow_le_rpow (by linarith) hVN (by
          have := le_max_right aH 0
          linarith)
      refine (mul_le_mul hN60 h5 (Real.rpow_nonneg (by linarith) _) hNg0.le).trans_eq ?_
      rw [hκ, show 2 * max aH 0 + 10 = (2 * max aH 0 + 9) + 1 by ring,
        Real.rpow_add_one hNg0.ne', mul_comm]
    have h6 := h3.trans (mul_le_mul_of_nonneg_right h4 (dynGenR_Rq_nonneg _ _))
    rw [Real.rpow_neg hNg0.le, inv_eq_one_div,
      div_le_iff₀ (Real.rpow_pos_of_pos hNg0 _), mul_comm]
    exact h6
  have hincr : ∀ ω, (r.st ω j).2 ∈ r.guard ω (r.k₀ + j) →
      |R1 ω - R0 ω| ≤ σ * R0 ω ∧ |F1 ω - F0 ω| ≤ σ * R0 ω ^ 2 := by
    intro ω h
    have hcp := hcapG ω h
    have h' := relStep_incr (Δ := dt) (ρ := Real.sqrt vv * r.x) (ξ ω) hV1 hΔ0 hΔρ hvρ
      (hmsize ω h) hcp.1 hcp.2
    have ht : r.t j + dt = r.t (j + 1) := add_sub_cancel _ _
    rw [ht, ← hσ] at h'
    rw [hR0, hR1, hF0, hF1]
    exact h'
  have hR00 : ∀ ω, 0 ≤ R0 ω := fun ω => by rw [hR0]; exact dynGenR_Rq_nonneg _ _
  -- the facts on the event `A`
  have hRj : ∀ ω, R j ω = tv ω ^ 2 * R0 ω := fun ω => by
    change Rq (r'.dat ω 0) (realVec (v ω)) = _
    rw [hsc, (relStep_scale _ _ _).1, hR0]
  have hA : ∀ ω ∈ A, (r.st ω j).2 ∈ r.guard ω (r.k₀ + j) ∧ tv ω ≠ 0 ∧ 0 < R0 ω ∧
      Ng ^ (-κ) ≤ R0 ω ∧ R (j + 1) ω = tv ω ^ 2 * R1 ω ∧ U j ω = F0 ω / R0 ω ^ 2 ∧
      U (j + 1) ω = F1 ω / R1 ω ^ 2 := by
    intro ω h
    obtain ⟨halive, hg, hpos, -⟩ := h
    rw [hRj] at hpos
    have ht : tv ω ≠ 0 := fun h0 => by
      rw [h0, zero_pow two_ne_zero, zero_mul] at hpos
      exact lt_irrefl _ hpos
    have hR0p : 0 < R0 ω := pos_of_mul_pos_right hpos (sq_nonneg _)
    have hone : ∑ x, ‖ξ ω x‖ ^ 2 = 1 := by
      rw [hξn, ← htv2, div_self (pow_ne_zero 2 ht)]
    have hdat1 : r.dat ω (j + 1) = r'.dat ω 1 := by
      have e : (r'.st ω 1).2 = (r.st ω (j + 1)).2 := by
        rw [hmove ω hg, hvv, relStep_st_succ r ω j hk halive hg]
      unfold Run.dat
      rw [e]
      rfl
    have hR1e : R (j + 1) ω = tv ω ^ 2 * R1 ω := by
      change Rq (r.dat ω (j + 1)) (realVec (v ω)) = _
      rw [hdat1, hsc, (relStep_scale _ _ _).1, hR1]
    have hU0 : U j ω = F0 ω / R0 ω ^ 2 := by
      change Fq (r'.dat ω 0) (realVec (v ω)) / R j ω ^ 2 = _
      rw [hRj, hsc, (relStep_scale _ _ _).2, hF0, mul_pow, ← pow_mul,
        mul_div_mul_left _ _ (pow_ne_zero 4 ht)]
    have hU1 : U (j + 1) ω = F1 ω / R1 ω ^ 2 := by
      change Fq (r.dat ω (j + 1)) (realVec (v ω)) / R (j + 1) ω ^ 2 = _
      rw [hR1e, hdat1, hsc, (relStep_scale _ _ _).2, hF1, mul_pow, ← pow_mul,
        mul_div_mul_left _ _ (pow_ne_zero 4 ht)]
    exact ⟨hg, ht, hR0p, (hquad ω hg).2 hone, hR1e, hU0, hU1⟩
  have hAm : MeasurableSet[gridPast (r.k₀ + j)] A := by
    obtain ⟨-, -, hRm, hFm⟩ :=
      run_adapted gp aH D l n Ωs r' Ng _ AF (fun ω => realVec (v ω)) 0 hRH' hrvm
    replace hRm : Measurable[gridPast (r.k₀ + j)] (R j) := hRm
    have hUm : Measurable[gridPast (r.k₀ + j)] (U j) := by
      let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast (r.k₀ + j)
      change Measurable fun ω => Fq (r'.dat ω 0) (realVec (v ω)) / R j ω ^ 2
      exact Measurable.div hFm (hRm.pow_const 2)
    have h2 : MeasurableSet[gridPast (r.k₀ + j)] {ω | 0 < R j ω} := by
      let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast (r.k₀ + j)
      exact measurableSet_lt measurable_const hRm
    have h3 : MeasurableSet[gridPast (r.k₀ + j)] {ω | U j ω ≤ H} := by
      let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast (r.k₀ + j)
      exact measurableSet_le hUm measurable_const
    have e : A = {ω | (r.st ω j).1 = true ∧ (r.st ω j).2 ∈ r.guard ω (r.k₀ + j)} ∩
        ({ω | 0 < R j ω} ∩ {ω | U j ω ≤ H}) := by
      ext ω
      exact ⟨fun h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩, fun h => ⟨h.1.1, h.1.2, h.2⟩⟩
    rw [e]
    exact hGj.inter (h2.inter h3)
  -- the normalized increments
  obtain ⟨S, hS⟩ : ∃ f : GridSpace (Site l) n Ωs → ℝ,
      f = A.indicator (fun ω => (R1 ω - R0 ω) / R0 ω) := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ f : GridSpace (Site l) n Ωs → ℝ,
      f = A.indicator (fun ω => (F1 ω - F0 ω) / R0 ω ^ 2) := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ f : GridSpace (Site l) n Ωs → ℝ, f = fun ω => F0 ω / R0 ω ^ 2 := ⟨_, rfl⟩
  have hSm : Measurable S :=
    hS ▸ ((hR1m.sub hR0m0).div hR0m0).indicator (hm _ hAm)
  have hWm : Measurable W :=
    hW ▸ ((hF1m.sub hF0m0).div (hR0m0.pow_const 2)).indicator (hm _ hAm)
  have hum : Measurable[gridPast (r.k₀ + j)] u := by
    let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast (r.k₀ + j)
    rw [hu]
    exact hF0m.div (hR0m.pow_const 2)
  have hSb : ∀ ω, |S ω| ≤ σ := fun ω => by
    by_cases h : ω ∈ A
    · obtain ⟨hg, -, hp, -⟩ := hA ω h
      rw [hS, Set.indicator_of_mem h, abs_div, abs_of_pos hp, div_le_iff₀ hp]
      exact (hincr ω hg).1
    · rw [hS, Set.indicator_of_notMem h, abs_zero]; exact hσ0
  have hWb : ∀ ω, |W ω| ≤ σ := fun ω => by
    by_cases h : ω ∈ A
    · obtain ⟨hg, -, hp, -⟩ := hA ω h
      rw [hW, Set.indicator_of_mem h, abs_div, abs_of_pos (pow_pos hp 2),
        div_le_iff₀ (pow_pos hp 2)]
      exact (hincr ω hg).2
    · rw [hW, Set.indicator_of_notMem h, abs_zero]; exact hσ0
  have hS0 : ∀ ω ∉ A, S ω = 0 := fun ω h => by rw [hS, Set.indicator_of_notMem h]
  have hW0 : ∀ ω ∉ A, W ω = 0 := fun ω h => by rw [hW, Set.indicator_of_notMem h]
  have hub : ∀ ω ∈ A, 0 ≤ u ω ∧ u ω ≤ H := fun ω h => by
    have h' := hA ω h
    have hF00 : 0 ≤ F0 ω := by
      rw [hF0]
      exact dynGenR_Fq_nonneg _ (one_div_pos.2 hγ0) (mul_nonneg hγ0.le (Real.exp_pos _).le) _
    refine ⟨by rw [hu]; exact div_nonneg hF00 (sq_nonneg _), ?_⟩
    rw [hu]
    change F0 ω / R0 ω ^ 2 ≤ H
    rw [← h'.2.2.2.2.2.1]
    exact h.2.2.2
  have hSi : Integrable S (gridMeasure P) :=
    relStep_int hSm.aestronglyMeasurable σ (ae_of_all _ hSb)
  have hWi : Integrable W (gridMeasure P) :=
    relStep_int hWm.aestronglyMeasurable σ (ae_of_all _ hWb)
  -- bounds on the guard event
  have hGA : ∀ ω ∈ A, ω ∈ G := fun ω h => (hGmem ω).2 h.2.1
  have hR0A : ∀ ω ∈ A, |R0 ω| ≤ 3 * V ^ 6 := fun ω h => by
    rw [abs_of_nonneg (hR00 ω)]; exact (hquad ω h.2.1).1
  have hGR : ∀ ω, |G.indicator (fun ω => R1 ω - R0 ω) ω| ≤ σ * (3 * V ^ 6) := fun ω => by
    by_cases h : ω ∈ G
    · have hg := (hGmem ω).1 h
      rw [Set.indicator_of_mem h]
      exact (hincr ω hg).1.trans (mul_le_mul_of_nonneg_left (hquad ω hg).1 hσ0)
    · rw [Set.indicator_of_notMem h, abs_zero]
      exact mul_nonneg hσ0 (mul_nonneg (by norm_num) (pow_nonneg (by linarith) _))
  have hGF : ∀ ω, |G.indicator (fun ω => F1 ω - F0 ω) ω| ≤ σ * (3 * V ^ 6) ^ 2 := fun ω => by
    by_cases h : ω ∈ G
    · have hg := (hGmem ω).1 h
      rw [Set.indicator_of_mem h]
      exact (hincr ω hg).2.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (hR00 ω) (hquad ω hg).1 2) hσ0)
    · rw [Set.indicator_of_notMem h, abs_zero]
      exact mul_nonneg hσ0 (sq_nonneg _)
  -- the dynamics of `R` and `F` from the restarted run
  obtain ⟨mR, hmR⟩ : ∃ f : GridSpace (Site l) n Ωs → ℝ,
      f = (gridMeasure P)[G.indicator (fun ω => R1 ω - R0 ω) | gridPast (r.k₀ + j)] := ⟨_, rfl⟩
  obtain ⟨mF, hmF⟩ : ∃ f : GridSpace (Site l) n Ωs → ℝ,
      f = (gridMeasure P)[G.indicator (fun ω => F1 ω - F0 ω) | gridPast (r.k₀ + j)] := ⟨_, rfl⟩
  have hdyn' : ∀ᵐ ω ∂gridMeasure P, ω ∈ G →
      |mR ω| ≤ Cs * R0 ω * Real.sqrt r.γ * dt +
          vv ^ (3 / 2 : ℝ) * V ^ C' * (R0 ω + Real.sqrt (F0 ω)) ∧
        mF ω ≤ (-F0 ω + Cs * Real.sqrt (F0 ω) * R0 ω +
          Cs * Real.sqrt r.γ * F0 ω ^ (3 / 4 : ℝ) * Real.sqrt (R0 ω)) * dt +
          vv ^ (3 / 2 : ℝ) * V ^ C' * (R0 ω + Real.sqrt (F0 ω)) ∧
        (gridMeasure P)[G.indicator (fun ω => (R1 ω - R0 ω - mR ω) ^ 2) |
            gridPast (r.k₀ + j)] ω ≤
          Cs * F0 ω * r.γ * dt + vv ^ (3 / 2 : ℝ) * V ^ C' * (R0 ω + Real.sqrt (F0 ω)) ∧
        (gridMeasure P)[G.indicator (fun ω => (F1 ω - F0 ω - mF ω) ^ 2) |
            gridPast (r.k₀ + j)] ω ≤
          Cs * F0 ω ^ 2 * r.γ * dt +
            vv ^ (3 / 2 : ℝ) * V ^ C' * (R0 ω + Real.sqrt (F0 ω)) := by
    have h := hN1 l n Ωs P r' Ng ξ 0 hRH' hξm hξim hξ1
    subst hmR hmF hR0 hR1 hF0 hF1 hGdef hvv hVdef
    exact h
  have hmRb : ∀ᵐ ω ∂gridMeasure P, |mR ω| ≤ σ * (3 * V ^ 6) :=
    hmR ▸ ae_bdd_abs_condExp_of_ae_bdd_abs (ae_of_all _ hGR)
  have hmFb : ∀ᵐ ω ∂gridMeasure P, |mF ω| ≤ σ * (3 * V ^ 6) ^ 2 :=
    hmF ▸ ae_bdd_abs_condExp_of_ae_bdd_abs (ae_of_all _ hGF)
  have hGm0 : MeasurableSet G := hm _ hGm
  have hdRm : Measurable fun ω => R1 ω - R0 ω := hR1m.sub hR0m0
  have hdFm : Measurable fun ω => F1 ω - F0 ω := hF1m.sub hF0m0
  have hmRm : Measurable mR :=
    hmR ▸ (stronglyMeasurable_condExp.mono hm).measurable
  have hmFm : Measurable mF :=
    hmF ▸ (stronglyMeasurable_condExp.mono hm).measurable
  have hGRi : Integrable (G.indicator (fun ω => R1 ω - R0 ω)) (gridMeasure P) :=
    relStep_int (hdRm.indicator hGm0).aestronglyMeasurable _ (ae_of_all _ hGR)
  have hGFi : Integrable (G.indicator (fun ω => F1 ω - F0 ω)) (gridMeasure P) :=
    relStep_int (hdFm.indicator hGm0).aestronglyMeasurable _ (ae_of_all _ hGF)
  -- integrability of the centred squares
  have hcen : ∀ {X m' : GridSpace (Site l) n Ωs → ℝ} {B : Set (GridSpace (Site l) n Ωs)}
      {M M' : ℝ}, Measurable X → Measurable m' → MeasurableSet B → 0 ≤ M →
      (∀ ω, |B.indicator X ω| ≤ M) → (∀ᵐ ω ∂gridMeasure P, |m' ω| ≤ M') →
      Integrable (B.indicator (fun ω => (X ω - m' ω) ^ 2)) (gridMeasure P) := by
    intro X m' B M M' hX hm' hB hM hXb hmb
    refine relStep_int (((hX.sub hm').pow_const 2).indicator hB).aestronglyMeasurable
      ((M + |M'|) ^ 2) (hmb.mono fun ω hω => ?_)
    by_cases h : ω ∈ B
    · have h1 := hXb ω
      rw [Set.indicator_of_mem h] at h1
      rw [Set.indicator_of_mem h, abs_pow]
      refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
      exact (abs_sub _ _).trans (add_le_add h1 (hω.trans (le_abs_self _)))
    · rw [Set.indicator_of_notMem h, abs_zero]
      exact sq_nonneg _
  have hsbS : ∀ᵐ ω ∂gridMeasure P, |(gridMeasure P)[S | gridPast (r.k₀ + j)] ω| ≤ σ :=
    ae_bdd_abs_condExp_of_ae_bdd_abs (ae_of_all _ hSb)
  have hsbW : ∀ᵐ ω ∂gridMeasure P, |(gridMeasure P)[W | gridPast (r.k₀ + j)] ω| ≤ σ :=
    ae_bdd_abs_condExp_of_ae_bdd_abs (ae_of_all _ hWb)
  have hvari : ∀ {X : GridSpace (Site l) n Ωs → ℝ}, Measurable X → (∀ ω, |X ω| ≤ σ) →
      (∀ᵐ ω ∂gridMeasure P, |(gridMeasure P)[X | gridPast (r.k₀ + j)] ω| ≤ σ) →
      Integrable (fun ω => (X ω - (gridMeasure P)[X | gridPast (r.k₀ + j)] ω) ^ 2)
        (gridMeasure P) := by
    intro X hX hXb hXm
    refine relStep_int ((hX.sub (stronglyMeasurable_condExp.mono hm).measurable).pow_const
      2).aestronglyMeasurable ((2 * σ) ^ 2) (hXm.mono fun ω hω => ?_)
    rw [abs_pow]
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
    exact (abs_sub _ _).trans (by linarith [hXb ω])
  -- pulling the past factors out
  have hp1 : ∀ᵐ ω ∂gridMeasure P, ω ∈ A →
      mR ω = R0 ω * (gridMeasure P)[S | gridPast (r.k₀ + j)] ω := by
    rw [hmR]
    refine relStep_pull hm hAm hR0m (3 * V ^ 6) hR0A hGRi hSi (ae_of_all _ fun ω h => ?_)
    rw [Set.indicator_of_mem (hGA ω h), hS, Set.indicator_of_mem h,
      mul_div_cancel₀ _ (hA ω h).2.2.1.ne']
  have hp2 : ∀ᵐ ω ∂gridMeasure P, ω ∈ A →
      mF ω = R0 ω ^ 2 * (gridMeasure P)[W | gridPast (r.k₀ + j)] ω := by
    rw [hmF]
    refine relStep_pull hm hAm (hR0m.pow_const 2) ((3 * V ^ 6) ^ 2) (fun ω h => by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hR0A ω h) 2) hGFi hWi
      (ae_of_all _ fun ω h => ?_)
    rw [Set.indicator_of_mem (hGA ω h), hW, Set.indicator_of_mem h,
      mul_div_cancel₀ _ (pow_ne_zero 2 (hA ω h).2.2.1.ne')]
  have hp3 : ∀ᵐ ω ∂gridMeasure P, ω ∈ A →
      (gridMeasure P)[G.indicator (fun ω => (R1 ω - R0 ω - mR ω) ^ 2) |
          gridPast (r.k₀ + j)] ω =
        R0 ω ^ 2 * (gridMeasure P)[fun ω => (S ω -
          (gridMeasure P)[S | gridPast (r.k₀ + j)] ω) ^ 2 | gridPast (r.k₀ + j)] ω := by
    refine relStep_pull hm hAm (hR0m.pow_const 2) ((3 * V ^ 6) ^ 2) (fun ω h => by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hR0A ω h) 2)
      (hcen hdRm hmRm hGm0 (mul_nonneg hσ0 (mul_nonneg (by norm_num)
        (pow_nonneg (by linarith) _))) hGR hmRb) (hvari hSm hSb hsbS) ?_
    filter_upwards [hp1] with ω h1 h
    have e : S ω = (R1 ω - R0 ω) / R0 ω := by rw [hS, Set.indicator_of_mem h]
    have hne := (hA ω h).2.2.1.ne'
    rw [Set.indicator_of_mem (hGA ω h), h1 h, e]
    field_simp
  have hp4 : ∀ᵐ ω ∂gridMeasure P, ω ∈ A →
      (gridMeasure P)[G.indicator (fun ω => (F1 ω - F0 ω - mF ω) ^ 2) |
          gridPast (r.k₀ + j)] ω =
        R0 ω ^ 4 * (gridMeasure P)[fun ω => (W ω -
          (gridMeasure P)[W | gridPast (r.k₀ + j)] ω) ^ 2 | gridPast (r.k₀ + j)] ω := by
    refine relStep_pull hm hAm (hR0m.pow_const 4) ((3 * V ^ 6) ^ 4) (fun ω h => by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hR0A ω h) 4)
      (hcen hdFm hmFm hGm0 (mul_nonneg hσ0 (sq_nonneg _)) hGF hmFb) (hvari hWm hWb hsbW) ?_
    filter_upwards [hp2] with ω h1 h
    have e : W ω = (F1 ω - F0 ω) / R0 ω ^ 2 := by rw [hW, Set.indicator_of_mem h]
    have hne := (hA ω h).2.2.1.ne'
    rw [Set.indicator_of_mem (hGA ω h), h1 h, e]
    field_simp
  -- the square of the drift of `F/R²`, from the two-sided mean of the step
  have hw5 : ∀ᵐ ω ∂gridMeasure P, ω ∈ A →
      ((gridMeasure P)[W | gridPast (r.k₀ + j)] ω) ^ 2 ≤ r.γ * dt := by
    obtain ⟨k, hkv⟩ : ∃ k : Fin n, (k : ℕ) = r.k₀ + j := ⟨⟨r.k₀ + j, hk⟩, rfl⟩
    have hke : k = ⟨r.k₀ + j, hk⟩ := Fin.ext hkv
    obtain ⟨Θ, hΘ⟩ : ∃ θ : GridSpace (Site l) n Ωs →
        {H : Matrix (Site l) (Site l) ℂ // RealSym H} × (Site l → ℂ),
        θ = fun ω => (⟨r.H0 ω, hbase.2 ω⟩, ξ ω) := ⟨_, rfl⟩
    have hΘm : Measurable[gridPast (k : ℕ)] Θ := by
      rw [hkv, hΘ]
      let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast (r.k₀ + j)
      exact ((hbase.1.mono (gridPast_mono (Nat.le_add_right _ _)) le_rfl).subtype_mk).prodMk hξm
    have hcc : 0 ≤ max Cc 1 * V ^ (max a 0) :=
      mul_nonneg (le_max_of_le_right zero_le_one) (Real.rpow_nonneg (by linarith) _)
    have h := relStep_mean P k Θ hΘm (fun ω => (r.st ω j).2) (by rw [hkv]; exact hzj) A
      (by rw [hkv]; exact hAm) (fun θ p => Fq (stateData' θ.1.val r.E r.γ p) θ.2)
      (relStep_meas r.E r.γ hγ0) (s := r.t j) (Δ := dt) (v := vv) (x := r.x)
      (r := c * V ^ (-a₀)) (Kb := max Cc 1 * V ^ (max a 0) * (3 * V ^ 6) ^ 2) hΔ0 hvv0 hx1
      hΔρ hvρ (fun ω => max Cc 1 * V ^ (max a 0) * R0 ω ^ 2)
      (fun ω h Z' s' h1 h2 => by
        have hcp := (hcapG ω h.2.1).2 Z' s' h1 h2
        have e : Θ ω = (⟨r.H0 ω, hbase.2 ω⟩, ξ ω) := by rw [hΘ]
        have hR0e : R0 ω = Rq (stateData' (r.H0 ω) r.E r.γ ((r.st ω j).2, r.t j)) (ξ ω) := by
          rw [hR0]; rfl
        rw [e, hR0e]
        refine ⟨hcp.1, fun i hi => (hcp.2 i hi).trans (mul_le_mul_of_nonneg_right ?_
          (sq_nonneg _))⟩
        exact mul_le_mul (le_max_left _ _) (Real.rpow_le_rpow_of_exponent_le hV1
          (le_max_left _ _)) (Real.rpow_nonneg (by linarith) _)
          (le_max_of_le_right zero_le_one))
      (fun ω h => mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (hR00 ω) (hquad ω h.2.1).1 2) hcc)
      (fun ω => F1 ω - F0 ω)
      (fun ω h => by
        have e : Θ ω = (⟨r.H0 ω, hbase.2 ω⟩, ξ ω) := by rw [hΘ]
        have ht : r.t j + dt = r.t (j + 1) := add_sub_cancel _ _
        rw [e, hF1, hF0, hke, ht, ← hmove ω h.2.1]
        rfl)
    have hdFA : ∀ ω, |A.indicator (fun ω => F1 ω - F0 ω) ω| ≤ σ * (3 * V ^ 6) ^ 2 := by
      intro ω
      by_cases h : ω ∈ A
      · have h1 := hGF ω
        rw [Set.indicator_of_mem (hGA ω h)] at h1
        rwa [Set.indicator_of_mem h]
      · rw [Set.indicator_of_notMem h, abs_zero]
        exact mul_nonneg hσ0 (sq_nonneg _)
    have hp5 : ∀ᵐ ω ∂gridMeasure P, ω ∈ A →
        (gridMeasure P)[A.indicator (fun ω => F1 ω - F0 ω) | gridPast (r.k₀ + j)] ω =
          R0 ω ^ 2 * (gridMeasure P)[W | gridPast (r.k₀ + j)] ω := by
      refine relStep_pull hm hAm (hR0m.pow_const 2) ((3 * V ^ 6) ^ 2) (fun ω h => by
        rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hR0A ω h) 2) h.1 hWi
        (ae_of_all _ fun ω h => ?_)
      rw [Set.indicator_of_mem h, hW, Set.indicator_of_mem h,
        mul_div_cancel₀ _ (pow_ne_zero 2 (hA ω h).2.2.1.ne')]
    have h2 := h.2
    rw [hkv, hcard] at h2
    filter_upwards [h2, hp5] with ω h3 h4 hω
    have h5 := h3 hω
    rw [h4 hω, abs_mul, abs_of_nonneg (sq_nonneg (R0 ω))] at h5
    have hp := pow_pos (hA ω hω).2.2.1 2
    have h6 : |(gridMeasure P)[W | gridPast (r.k₀ + j)] ω| ≤ max Cc 1 * V ^ (max a 0) *
        (dt + vv * V / 2 + (V ^ (3 / 2 : ℝ) * vv ^ (3 / 2 : ℝ) / 2 + vv * gaussTail V r.x)) := by
      refine le_of_mul_le_mul_left (h5.trans_eq ?_) hp
      ring
    have h7 := pow_le_pow_left₀ (abs_nonneg _) h6 2
    rw [sq_abs] at h7
    exact h7.trans hbr
  -- the four hypotheses of the quotient step
  have hrem' : ∀ ω ∈ A,
      vv ^ (3 / 2 : ℝ) * V ^ C' * (R0 ω + Real.sqrt (F0 ω)) ≤ r.γ ^ 2 * dt * R0 ω ∧
      vv ^ (3 / 2 : ℝ) * V ^ C' * (R0 ω + Real.sqrt (F0 ω)) ≤ r.γ ^ 2 * dt * R0 ω ^ 2 ∧
      vv ^ (3 / 2 : ℝ) * V ^ C' * (R0 ω + Real.sqrt (F0 ω)) ≤ r.γ ^ 2 * dt * R0 ω ^ 4 := by
    intro ω h
    obtain ⟨-, -, hp, hlow, -⟩ := hA ω h
    obtain ⟨hu0, huH⟩ := hub ω h
    have hFu : F0 ω = u ω * R0 ω ^ 2 := by
      rw [hu]; exact (div_mul_cancel₀ _ (pow_ne_zero 2 hp.ne')).symm
    have hsq : Real.sqrt (F0 ω) = Real.sqrt (u ω) * R0 ω := by
      rw [hFu, Real.sqrt_mul hu0, Real.sqrt_sq hp.le]
    have hNg0 : 0 < Ng := by linarith
    obtain ⟨nk, hnk⟩ : ∃ nk, nk = Ng ^ (-κ) := ⟨_, rfl⟩
    have hnk0 : 0 ≤ nk := hnk ▸ Real.rpow_nonneg hNg0.le _
    have hnk1 : nk ≤ 1 := hnk ▸ Real.rpow_le_one_of_one_le_of_nonpos (by linarith)
      (neg_nonpos.2 hκ0)
    rw [← hnk] at hlow hrem
    have hw0 : 0 ≤ vv ^ (3 / 2 : ℝ) * V ^ C' :=
      mul_nonneg (Real.rpow_nonneg hvv0 _) (Real.rpow_nonneg (by linarith) _)
    have hγd : 0 ≤ r.γ ^ 2 * dt := mul_nonneg (sq_nonneg _) hΔ0
    have h1 : vv ^ (3 / 2 : ℝ) * V ^ C' * (R0 ω + Real.sqrt (F0 ω)) ≤
        r.γ ^ 2 * dt * (nk ^ 3 * R0 ω) := by
      have h2 : R0 ω + Real.sqrt (F0 ω) ≤ (1 + Real.sqrt H) * R0 ω := by
        rw [hsq, add_mul, one_mul]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt huH) hp.le)
      refine (mul_le_mul_of_nonneg_left h2 hw0).trans ?_
      have h3 := mul_le_mul_of_nonneg_right hrem hp.le
      refine le_trans (le_of_eq (by ring)) (h3.trans_eq (by ring))
    have h31 : nk ^ 3 ≤ 1 := pow_le_one₀ hnk0 hnk1
    have h32 : nk ^ 3 ≤ R0 ω := (pow_le_of_le_one hnk0 hnk1 three_ne_zero).trans hlow
    have h33 : nk ^ 3 ≤ R0 ω ^ 3 := pow_le_pow_left₀ hnk0 hlow 3
    refine ⟨h1.trans (mul_le_mul_of_nonneg_left ?_ hγd),
      h1.trans (mul_le_mul_of_nonneg_left ?_ hγd),
      h1.trans (mul_le_mul_of_nonneg_left ?_ hγd)⟩
    · exact mul_le_of_le_one_left hp.le h31
    · rw [sq]; exact mul_le_mul_of_nonneg_right h32 hp.le
    · rw [pow_succ]; exact mul_le_mul_of_nonneg_right h33 hp.le
  have hq1 : ∀ᵐ ω ∂gridMeasure P, ω ∈ A →
      |(gridMeasure P)[S | gridPast (r.k₀ + j)] ω| ≤
        (Cs * Real.sqrt r.γ + r.γ ^ 2) * dt := by
    filter_upwards [hdyn', hp1] with ω h1 h2 h
    have hp := (hA ω h).2.2.1
    have h3 := (h1 (hGA ω h)).1
    rw [h2 h, abs_mul, abs_of_pos hp] at h3
    refine le_of_mul_le_mul_left ?_ hp
    refine h3.trans ((add_le_add le_rfl (hrem' ω h).1).trans_eq ?_)
    ring
  have hq2 : ∀ᵐ ω ∂gridMeasure P, ω ∈ A →
      (gridMeasure P)[fun ω => (S ω - (gridMeasure P)[S | gridPast (r.k₀ + j)] ω) ^ 2 |
          gridPast (r.k₀ + j)] ω ≤ Cs * u ω * r.γ * dt + r.γ ^ 2 * dt := by
    filter_upwards [hdyn', hp3] with ω h1 h2 h
    have hp := (hA ω h).2.2.1
    have hFu : F0 ω = u ω * R0 ω ^ 2 := by
      rw [hu]; exact (div_mul_cancel₀ _ (pow_ne_zero 2 hp.ne')).symm
    have h3 := (h1 (hGA ω h)).2.2.1
    rw [h2 h] at h3
    refine le_of_mul_le_mul_left ?_ (pow_pos hp 2)
    refine h3.trans ((add_le_add le_rfl (hrem' ω h).2.1).trans_eq ?_)
    rw [hFu]
    ring
  have hq3 : ∀ᵐ ω ∂gridMeasure P, ω ∈ A →
      (gridMeasure P)[W | gridPast (r.k₀ + j)] ω ≤
        (-u ω + Cs * Real.sqrt (u ω) + Cs * Real.sqrt r.γ * u ω ^ (3 / 4 : ℝ)) * dt +
          r.γ ^ 2 * dt := by
    filter_upwards [hdyn', hp2] with ω h1 h2 h
    have hp := (hA ω h).2.2.1
    obtain ⟨hu0, -⟩ := hub ω h
    have hFu : F0 ω = u ω * R0 ω ^ 2 := by
      rw [hu]; exact (div_mul_cancel₀ _ (pow_ne_zero 2 hp.ne')).symm
    have hsq : Real.sqrt (F0 ω) = Real.sqrt (u ω) * R0 ω := by
      rw [hFu, Real.sqrt_mul hu0, Real.sqrt_sq hp.le]
    have h34 : F0 ω ^ (3 / 4 : ℝ) * Real.sqrt (R0 ω) = u ω ^ (3 / 4 : ℝ) * R0 ω ^ 2 := by
      rw [hFu]; exact relStep_pow34 hu0 hp
    have h3 := (h1 (hGA ω h)).2.1
    rw [h2 h] at h3
    refine le_of_mul_le_mul_left ?_ (pow_pos hp 2)
    refine h3.trans ((add_le_add le_rfl (hrem' ω h).2.1).trans_eq ?_)
    have e : Cs * Real.sqrt r.γ * F0 ω ^ (3 / 4 : ℝ) * Real.sqrt (R0 ω) =
        Cs * Real.sqrt r.γ * (u ω ^ (3 / 4 : ℝ) * R0 ω ^ 2) := by
      rw [← h34]; ring
    rw [e, hsq, hFu]
    ring
  have hq4 : ∀ᵐ ω ∂gridMeasure P, ω ∈ A →
      (gridMeasure P)[fun ω => (W ω - (gridMeasure P)[W | gridPast (r.k₀ + j)] ω) ^ 2 |
          gridPast (r.k₀ + j)] ω ≤ Cs * u ω ^ 2 * r.γ * dt + r.γ ^ 2 * dt := by
    filter_upwards [hdyn', hp4] with ω h1 h2 h
    have hp := (hA ω h).2.2.1
    have hFu : F0 ω = u ω * R0 ω ^ 2 := by
      rw [hu]; exact (div_mul_cancel₀ _ (pow_ne_zero 2 hp.ne')).symm
    have h3 := (h1 (hGA ω h)).2.2.2
    rw [h2 h] at h3
    refine le_of_mul_le_mul_left ?_ (pow_pos hp 4)
    refine h3.trans ((add_le_add le_rfl (hrem' ω h).2.2).trans_eq ?_)
    rw [hFu]
    ring
  have hfin := relStep_quot hm hAm hSm hWm hum hCs hγ0 hΔ0 hH hγH hσ0 hσ1 hσ2 hΔC hSb hWb
    hS0 hW0 hub hq1 hq2 hq3 hq4 hw5
  -- translation to `R` and `U`
  have hratio : ∀ ω ∈ A, R (j + 1) ω / R j ω - 1 = (R1 ω - R0 ω) / R0 ω := fun ω h => by
    obtain ⟨-, ht, hp, -, hR1e, -⟩ := hA ω h
    rw [hR1e, hRj, mul_div_mul_left _ _ (pow_ne_zero 2 ht), sub_div, div_self hp.ne']
  have hdiff : ∀ ω ∈ A, U (j + 1) ω - U j ω = (u ω + W ω) / (1 + S ω) ^ 2 - u ω := by
    intro ω h
    obtain ⟨-, -, hp, -, -, hU0, hU1⟩ := hA ω h
    have e1 : S ω = (R1 ω - R0 ω) / R0 ω := by rw [hS, Set.indicator_of_mem h]
    have e2 : W ω = (F1 ω - F0 ω) / R0 ω ^ 2 := by rw [hW, Set.indicator_of_mem h]
    have e3 : u ω = F0 ω / R0 ω ^ 2 := by rw [hu]
    have e4 : u ω + W ω = F1 ω / R0 ω ^ 2 := by
      rw [e2, e3, ← add_div, add_sub_cancel]
    have e5 : 1 + S ω = R1 ω / R0 ω := by
      rw [e1, sub_div, div_self hp.ne', add_sub_cancel]
    have e6 : F1 ω / R0 ω ^ 2 / (R1 ω / R0 ω) ^ 2 = F1 ω / R1 ω ^ 2 := by
      rw [div_pow, div_div_div_cancel_right₀ (pow_ne_zero 2 hp.ne')]
    rw [hU0, hU1, e4, e5, e6, e3]
  have c1 : A.indicator (fun ω => R (j + 1) ω / R j ω - 1) = S := by
    funext ω
    by_cases h : ω ∈ A
    · rw [Set.indicator_of_mem h, hratio ω h, hS, Set.indicator_of_mem h]
    · rw [Set.indicator_of_notMem h, hS0 ω h]
  have c2 : A.indicator (fun ω => (R (j + 1) ω / R j ω - 1) ^ 2) = fun ω => S ω ^ 2 := by
    funext ω
    by_cases h : ω ∈ A
    · rw [Set.indicator_of_mem h, hratio ω h, hS, Set.indicator_of_mem h]
    · rw [Set.indicator_of_notMem h, hS0 ω h, zero_pow two_ne_zero]
  have c3 : A.indicator (fun ω => U (j + 1) ω - U j ω) =
      A.indicator (fun ω => (u ω + W ω) / (1 + S ω) ^ 2 - u ω) := Set.indicator_congr hdiff
  have c4 : A.indicator (fun ω => (U (j + 1) ω - U j ω) ^ 2) =
      fun ω => (A.indicator (fun ω => (u ω + W ω) / (1 + S ω) ^ 2 - u ω) ω) ^ 2 := by
    funext ω
    by_cases h : ω ∈ A
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem h, hdiff ω h]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, zero_pow two_ne_zero]
  filter_upwards [hfin] with ω h hω
  obtain ⟨g1, g2, g3, g4⟩ := h hω
  rw [h𝔼, h𝔼, h𝔼, h𝔼, c1, c2, c3, c4]
  have hUu : U j ω = u ω := by rw [(hA ω hω).2.2.2.2.2.1, hu]
  rw [hUu]
  refine ⟨g1, g2.trans ?_, g3, g4⟩
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCH2 hγ0.le) hΔ0

end Anderson2D.RLists
