module

public import Anderson2D.Source.Defs
public import Anderson2D.Source.Drift
public import Anderson2D.Source.Step
public import Anderson2D.Source.PairOps
public import Anderson2D.Source.Scalar
public import Anderson2D.Stage.PairTestsDrift
public import Anderson2D.PathWarm.TsEventMeas

/-!
# The run of a source from time zero

The process of §16.3 before the first join: a source `S` fixed at time zero, a projection `P` that
loses the directions whose Gram leaves `(1/2, 2)` at a node, and the state of the grid path. The
main result `first_run` bounds the means of `F` and of the number of deletions at the last node,
given the past at time zero, from the rates of (16.7) [pa:ito].

* `first_Node`: a node with a positive solution, `1/2 ≤ y ≤ 3/2` and a stable `1 − Q`;
* `first_Inv`: what the deletions keep;
* `first_Good`: the histories on which the integrals of `b` and `b²` are bounded;
* `first_run`: the bounds at the last node.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Warm Anderson2D.CommonJump Anderson2D.Lists
open Anderson2D.PathWarm

noncomputable section

namespace Anderson2D.Stage

/-! ### Two windows of a scalar recursion -/

section Scalar

variable {Ω : Type*} {m0 : MeasurableSpace Ω}

/-- `√x ≤ x/(2δ) + δ/2`. -/
private theorem first_sqrt_le {x δ : ℝ} (hx : 0 ≤ x) (hδ : 0 < δ) :
    Real.sqrt x ≤ x / (2 * δ) + δ / 2 := by
  have h1 := Real.sq_sqrt hx
  have h2 : x / (2 * δ) + δ / 2 - Real.sqrt x = (Real.sqrt x - δ) ^ 2 / (2 * δ) := by
    field_simp
    linear_combination -h1
  have h3 : 0 ≤ (Real.sqrt x - δ) ^ 2 / (2 * δ) := by positivity
  linarith

/-- The window `[0, s_*]` of (16.8) [pa:early]: for `X = e^{−s}F` the coefficient of the growth is
`Cb/(2δ)`, with integral at most `CC_s/2`. -/
private theorem first_early (μ : Measure Ω) [IsProbabilityMeasure μ] (ℱ : Filtration ℕ m0) (n : ℕ)
    (X b : ℕ → Ω → ℝ) (h s : ℕ → ℝ) (C C₀ Cs δ κ : ℝ) (hC : 0 ≤ C) (hδ : 0 < δ) (hκ : 0 ≤ κ)
    (hh : ∀ i, 0 ≤ h i) (hs0 : s 0 = 0) (hs : ∀ i, s (i + 1) = s i + h i)
    (hX0 : ∀ i ω, 0 ≤ X i ω) (hX : ∀ i, StronglyMeasurable[ℱ i] (X i))
    (hXi : ∀ i, Integrable (X i) μ) (hb : ∀ i, StronglyMeasurable[ℱ i] (b i))
    (hb0 : ∀ i ω, 0 ≤ b i ω) (hb1 : ∀ ω, ∑ i ∈ Finset.range n, h i * b i ω ≤ Cs * δ)
    (hb2 : ∀ ω, ∑ i ∈ Finset.range n, h i * b i ω ^ 2 ≤ Cs * δ ^ 2)
    (hstep : ∀ i < n, μ[X (i + 1) | ℱ i] ≤ᵐ[μ] fun ω => X i ω +
      h i * (X i ω + C * b i ω * Real.sqrt (X i ω) + C * b i ω ^ 2 + κ))
    (hstart : ∀ ω, X 0 ω ≤ C₀ * δ ^ 2) (hκs : s n * κ ≤ δ ^ 2)
    (E : Set Ω) (hE : MeasurableSet[ℱ 0] E) :
    ∫ ω in E, X n ω ∂μ ≤
      Real.exp (s n) * (Real.exp (C * Cs) * (C₀ + 2 * (C * Cs) + 1) * δ ^ 2 * μ.real E) := by
  have hsnn : ∀ i, 0 ≤ s i := by
    intro i
    induction i with
    | zero => exact hs0.ge
    | succ i ih => rw [hs]; linarith [hh i]
  have hsum : ∀ m, ∑ i ∈ Finset.range m, h i = s m := by
    intro m
    induction m with
    | zero => simp [hs0]
    | succ m ih => rw [Finset.sum_range_succ, ih, hs]
  have hCs : 0 ≤ Cs := by
    obtain ⟨ω⟩ : Nonempty Ω := nonempty_of_isProbabilityMeasure μ
    have h1 : 0 ≤ Cs * δ := le_trans
      (Finset.sum_nonneg fun i _ => mul_nonneg (hh i) (hb0 i ω)) (hb1 ω)
    exact nonneg_of_mul_nonneg_left h1 hδ
  have hT : 0 ≤ C * Cs := mul_nonneg hC hCs
  have key := super_growth μ ℱ n (fun i ω => Real.exp (-s i) * X i ω)
    (fun i ω => C * b i ω / (2 * δ)) (fun i ω => C * b i ω * δ / 2 + C * b i ω ^ 2 + κ) h 0
    (C * Cs) ((2 * (C * Cs) + 1) * δ ^ 2) le_rfl hh
    (fun i ω => mul_nonneg (Real.exp_pos _).le (hX0 i ω))
    (fun i => (hX i).const_mul _) (fun i => (hXi i).const_mul _)
    (fun i => by
      have h1 := ((hb i).const_mul C).const_mul (2 * δ)⁻¹
      convert h1 using 1
      funext ω
      ring)
    (fun i => by
      have h1 := (((hb i).const_mul C).const_mul (δ / 2)).add (((hb i).pow 2).const_mul C)
      have h2 := h1.add (stronglyMeasurable_const (b := κ))
      convert h2 using 1
      funext ω
      simp only [Pi.add_apply, Pi.pow_apply]
      ring)
    (fun i ω => by have := hb0 i ω; positivity) (fun i ω => by have := hb0 i ω; positivity)
    (fun ω => ?_) (fun ω => ?_) (fun i hi => ?_) E hE
  · rw [zero_mul, add_zero, integral_const_mul] at key
    have h0 : ∫ ω in E, Real.exp (-s 0) * X 0 ω ∂μ ≤ C₀ * δ ^ 2 * μ.real E := by
      rw [hs0, neg_zero, Real.exp_zero]
      simp only [one_mul]
      calc ∫ ω in E, X 0 ω ∂μ ≤ ∫ _ω in E, C₀ * δ ^ 2 ∂μ :=
            integral_mono (hXi 0).integrableOn (integrable_const _) hstart
        _ = _ := by rw [setIntegral_const, smul_eq_mul, mul_comm]
    have h1 : ∫ ω in E, X n ω ∂μ = Real.exp (s n) * (Real.exp (-s n) * ∫ ω in E, X n ω ∂μ) := by
      rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    rw [h1]
    refine mul_le_mul_of_nonneg_left (key.trans ?_) (Real.exp_pos _).le
    calc _ ≤ Real.exp (C * Cs) * (C₀ * δ ^ 2 * μ.real E +
          (2 * (C * Cs) + 1) * δ ^ 2 * μ.real E) :=
        mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
      _ = _ := by ring
  · have e : ∑ i ∈ Finset.range n, h i * (C * b i ω / (2 * δ)) =
        C / (2 * δ) * ∑ i ∈ Finset.range n, h i * b i ω := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [e]
    calc _ ≤ C / (2 * δ) * (Cs * δ) := mul_le_mul_of_nonneg_left (hb1 ω) (by positivity)
      _ = C * Cs / 2 := by field_simp
      _ ≤ _ := by linarith
  · have e : ∑ i ∈ Finset.range n, h i * (C * b i ω * δ / 2 + C * b i ω ^ 2 + κ) =
        C * δ / 2 * (∑ i ∈ Finset.range n, h i * b i ω) +
          C * (∑ i ∈ Finset.range n, h i * b i ω ^ 2) + s n * κ := by
      rw [← hsum, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [e]
    have h1 := mul_le_mul_of_nonneg_left (hb1 ω) (by positivity : 0 ≤ C * δ / 2)
    have h2 := mul_le_mul_of_nonneg_left (hb2 ω) hC
    have h3 : 0 ≤ C * Cs * δ ^ 2 := by positivity
    nlinarith
  · have h1 : μ[fun ω => Real.exp (-s (i + 1)) * X (i + 1) ω | ℱ i] =ᵐ[μ]
        fun ω => Real.exp (-s (i + 1)) * (μ[X (i + 1) | ℱ i]) ω :=
      condExp_smul (Real.exp (-s (i + 1))) (X (i + 1)) (ℱ i)
    filter_upwards [h1, hstep i hi] with ω hω1 hω2
    rw [hω1]
    refine (mul_le_mul_of_nonneg_left hω2 (Real.exp_pos _).le).trans ?_
    have hx := hX0 i ω
    have hbi := hb0 i ω
    have hhi := hh i
    have e1 : Real.exp (-s (i + 1)) = Real.exp (-s i) * Real.exp (-h i) := by
      rw [← Real.exp_add, hs]
      congr 1
      ring
    have h2 : Real.exp (-h i) * (1 + h i) ≤ 1 := by
      have := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (h i)) (Real.exp_pos (-h i)).le
      rwa [← Real.exp_add, neg_add_cancel, Real.exp_zero, add_comm (h i)] at this
    have h3 : Real.exp (-h i) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have h4 : Real.exp (-s i) ≤ 1 := Real.exp_le_one_iff.2 (by linarith [hsnn i])
    have h5 := first_sqrt_le hx hδ
    set p := Real.exp (-s i) with hp
    have hp0 : 0 < p := Real.exp_pos _
    have hq0 : 0 < Real.exp (-h i) := Real.exp_pos _
    set q := Real.exp (-h i) with hq
    have hR : 0 ≤ C * b i ω * Real.sqrt (X i ω) + C * b i ω ^ 2 + κ := by positivity
    rw [e1]
    calc p * q * (X i ω + h i * (X i ω + C * b i ω * Real.sqrt (X i ω) + C * b i ω ^ 2 + κ))
        = p * ((q * (1 + h i)) * X i ω +
            q * (h i * (C * b i ω * Real.sqrt (X i ω) + C * b i ω ^ 2 + κ))) := by ring
      _ ≤ p * (1 * X i ω +
            1 * (h i * (C * b i ω * Real.sqrt (X i ω) + C * b i ω ^ 2 + κ))) := by
          gcongr
      _ = p * X i ω + h i * (C * b i ω * (p * Real.sqrt (X i ω)) +
            p * (C * b i ω ^ 2 + κ)) := by ring
      _ ≤ p * X i ω + h i * (C * b i ω * (p * X i ω / (2 * δ) + δ / 2) +
            1 * (C * b i ω ^ 2 + κ)) := by
          have h6 : p * Real.sqrt (X i ω) ≤ p * X i ω / (2 * δ) + δ / 2 := by
            have := mul_le_mul_of_nonneg_left h5 hp0.le
            have h7 : p * (δ / 2) ≤ 1 * (δ / 2) := by gcongr
            calc _ ≤ p * (X i ω / (2 * δ) + δ / 2) := this
              _ = p * X i ω / (2 * δ) + p * (δ / 2) := by ring
              _ ≤ _ := by linarith
          gcongr
      _ = _ := by ring

/-- Both windows of §16.3: from `X₀ ≤ C₀δ²` and `e^{s_*}δ² ≤ θ`, the bounds behind (16.8)
[pa:early] at `s_*`, and at the end the mean of `F` and of its time integral are at most `Kθ`, on
every past event. -/
private theorem first_windows (μ : Measure Ω) [IsProbabilityMeasure μ] (ℱ : Filtration ℕ m0)
    (n i₁ : ℕ) (hi₁ : i₁ ≤ n) (X b : ℕ → Ω → ℝ) (h s : ℕ → ℝ) (C C₀ Cs δ θ κ₁ κ₂ : ℝ)
    (hC : 0 ≤ C) (hC₀ : 0 ≤ C₀) (hδ : 0 < δ) (hδθ : δ ≤ θ) (hθ : θ ≤ 1) (hκ₁ : 0 ≤ κ₁)
    (hκ₂ : 0 ≤ κ₂) (hh : ∀ i, 0 ≤ h i) (hs0 : s 0 = 0) (hs : ∀ i, s (i + 1) = s i + h i)
    (hX0 : ∀ i ω, 0 ≤ X i ω) (hX : ∀ i, StronglyMeasurable[ℱ i] (X i))
    (hXi : ∀ i, Integrable (X i) μ) (hb : ∀ i, StronglyMeasurable[ℱ i] (b i))
    (hb0 : ∀ i ω, 0 ≤ b i ω) (hb1 : ∀ ω, ∑ i ∈ Finset.range n, h i * b i ω ≤ Cs * δ)
    (hb2 : ∀ ω, ∑ i ∈ Finset.range n, h i * b i ω ^ 2 ≤ Cs * δ ^ 2)
    (hstep1 : ∀ i < i₁, μ[X (i + 1) | ℱ i] ≤ᵐ[μ] fun ω => X i ω +
      h i * (X i ω + C * b i ω * Real.sqrt (X i ω) + C * b i ω ^ 2 + κ₁))
    (hstep2 : ∀ i, i₁ ≤ i → i < n → μ[X (i + 1) | ℱ i] ≤ᵐ[μ] fun ω => X i ω +
      h i * (-(3 / 4) * X i ω + C * b i ω * Real.sqrt (X i ω) + C * b i ω ^ 2 + κ₂))
    (hstart : ∀ ω, X 0 ω ≤ C₀ * δ ^ 2) (hκs₁ : s i₁ * κ₁ ≤ δ ^ 2) (hκs₂ : s n * κ₂ ≤ θ)
    (hwin : Real.exp (s i₁) * δ ^ 2 ≤ θ) (E : Set Ω) (hE : MeasurableSet[ℱ 0] E) :
    ∫ ω in E, X n ω ∂μ ≤
        4 * Real.exp (2 * (C * Cs)) * (C₀ + 4 * (C * Cs) + 2) * θ * μ.real E ∧
      ∫ ω in E, ∑ i ∈ Finset.range n, h i * X i ω ∂μ ≤
        4 * Real.exp (2 * (C * Cs)) * (C₀ + 4 * (C * Cs) + 2) * θ * μ.real E := by
  have hsum : ∀ m, ∑ i ∈ Finset.range m, h i = s m := by
    intro m
    induction m with
    | zero => simp [hs0]
    | succ m ih => rw [Finset.sum_range_succ, ih, hs]
  have hsmono : Monotone s := monotone_nat_of_le_succ fun i => by rw [hs]; linarith [hh i]
  have hsnn : ∀ i, 0 ≤ s i := fun i => hs0.ge.trans (hsmono (Nat.zero_le i))
  have hθ0 : 0 < θ := hδ.trans_le hδθ
  have hCs : 0 ≤ Cs := by
    obtain ⟨ω⟩ : Nonempty Ω := nonempty_of_isProbabilityMeasure μ
    have h1 : 0 ≤ Cs * δ := le_trans
      (Finset.sum_nonneg fun i _ => mul_nonneg (hh i) (hb0 i ω)) (hb1 ω)
    exact nonneg_of_mul_nonneg_left h1 hδ
  obtain ⟨T, hTdef⟩ : ∃ T, T = C * Cs := ⟨_, rfl⟩
  have hT : 0 ≤ T := hTdef ▸ mul_nonneg hC hCs
  have hpart : ∀ (u : ℕ → ℝ), (∀ i, 0 ≤ u i) → ∀ m ≤ n,
      ∑ i ∈ Finset.range m, u i ≤ ∑ i ∈ Finset.range n, u i := fun u hu m hm =>
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hm) fun i _ _ => hu i
  obtain ⟨η, hη⟩ : ∃ η, η = Real.exp T * (C₀ + 2 * T + 1) := ⟨_, rfl⟩
  have hη0 : 0 ≤ η := by rw [hη]; positivity
  have hμE : 0 ≤ μ.real E := measureReal_nonneg
  -- the first window, at every node
  have hearly : ∀ m ≤ i₁, ∫ ω in E, X m ω ∂μ ≤ Real.exp (s m) * (η * δ ^ 2 * μ.real E) := by
    intro m hm
    have h1 := first_early μ ℱ m X b h s C C₀ Cs δ κ₁ hC hδ hκ₁ hh hs0 hs hX0 hX hXi hb hb0
      (fun ω => (hpart _ (fun i => mul_nonneg (hh i) (hb0 i ω)) m (hm.trans hi₁)).trans (hb1 ω))
      (fun ω => (hpart _ (fun i => mul_nonneg (hh i) (sq_nonneg _)) m (hm.trans hi₁)).trans
        (hb2 ω)) (fun i hi => hstep1 i (by omega)) hstart
      ((mul_le_mul_of_nonneg_right (hsmono hm) hκ₁).trans hκs₁) E hE
    rw [hη, hTdef]
    exact h1
  have hint : ∀ m, IntegrableOn (fun ω => h m * X m ω) E μ := fun m =>
    ((hXi m).const_mul _).integrableOn
  have hfirst : ∫ ω in E, ∑ i ∈ Finset.range i₁, h i * X i ω ∂μ ≤ η * θ * μ.real E := by
    rw [integral_finsetSum _ fun i _ => hint i]
    have h1 : ∀ m ≤ i₁, ∑ i ∈ Finset.range m, ∫ ω in E, h i * X i ω ∂μ ≤
        (Real.exp (s m) - 1) * (η * δ ^ 2 * μ.real E) := by
      intro m
      induction m with
      | zero => intro _; simp [hs0]
      | succ m ih =>
        intro hm
        rw [Finset.sum_range_succ, integral_const_mul]
        have h2 := ih (by omega)
        have h3 := mul_le_mul_of_nonneg_left (hearly m (by omega)) (hh m)
        have h4 : Real.exp (s m) * (1 + h m) ≤ Real.exp (s (m + 1)) := by
          rw [hs, Real.exp_add]
          exact mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (h m)])
            (Real.exp_pos _).le
        have h5 := mul_le_mul_of_nonneg_right h4 (by positivity : 0 ≤ η * δ ^ 2 * μ.real E)
        linarith
    refine (h1 i₁ le_rfl).trans ?_
    calc _ ≤ Real.exp (s i₁) * (η * δ ^ 2 * μ.real E) := by
          have : 0 ≤ η * δ ^ 2 * μ.real E := by positivity
          nlinarith
      _ = η * (Real.exp (s i₁) * δ ^ 2) * μ.real E := by ring
      _ ≤ _ := by gcongr
  have hmid : ∫ ω in E, X i₁ ω ∂μ ≤ η * θ * μ.real E := by
    refine (hearly i₁ le_rfl).trans ?_
    calc _ = η * (Real.exp (s i₁) * δ ^ 2) * μ.real E := by ring
      _ ≤ _ := by gcongr
  -- the second window
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hi₁
  let 𝒢 : Filtration ℕ m0 :=
    { seq := fun j => ℱ (i₁ + j)
      mono' := fun a b hab => ℱ.mono (by omega)
      le' := fun j => ℱ.le _ }
  have hsplit : ∀ u : ℕ → ℝ, ∑ i ∈ Finset.range (i₁ + r), u i =
      (∑ i ∈ Finset.range i₁, u i) + ∑ j ∈ Finset.range r, u (i₁ + j) := fun u =>
    Finset.sum_range_add u i₁ r
  have htail : ∀ u : ℕ → ℝ, (∀ i, 0 ≤ u i) →
      ∑ j ∈ Finset.range r, u (i₁ + j) ≤ ∑ i ∈ Finset.range (i₁ + r), u i := fun u hu => by
    rw [hsplit]
    linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.range i₁) => hu i]
  have key := super_growth μ 𝒢 r (fun j => X (i₁ + j)) (fun j ω => C * b (i₁ + j) ω)
    (fun j ω => C * b (i₁ + j) ω + C * b (i₁ + j) ω ^ 2 + κ₂) (fun j => h (i₁ + j)) (3 / 4) T
    ((2 * T + 1) * θ) (by norm_num) (fun j => hh _) (fun j ω => hX0 _ ω) (fun j => hX _)
    (fun j => hXi _) (fun j => (hb _).const_mul C)
    (fun j => (((hb _).const_mul C).add (((hb _).pow 2).const_mul C)).add
      stronglyMeasurable_const)
    (fun j ω => mul_nonneg hC (hb0 _ ω)) (fun j ω => by have := hb0 (i₁ + j) ω; positivity)
    (fun ω => ?_) (fun ω => ?_) (fun j hj => ?_) E (ℱ.mono (Nat.zero_le _) _ hE)
  · have hrest0 : 0 ≤ ∫ ω in E, ∑ j ∈ Finset.range r, h (i₁ + j) * X (i₁ + j) ω ∂μ :=
      integral_nonneg fun ω => Finset.sum_nonneg fun j _ => mul_nonneg (hh _) (hX0 _ ω)
    have hend0 : 0 ≤ ∫ ω in E, X (i₁ + r) ω ∂μ := integral_nonneg fun ω => hX0 _ ω
    have hR : Real.exp T * (∫ ω in E, X (i₁ + 0) ω ∂μ + (2 * T + 1) * θ * μ.real E) ≤
        Real.exp (2 * T) * (C₀ + 4 * T + 2) * θ * μ.real E := by
      have h1 : 1 ≤ Real.exp T := Real.one_le_exp hT
      have h2 : (2 * T + 1) ≤ Real.exp T * (2 * T + 1) := le_mul_of_one_le_left (by linarith) h1
      calc _ ≤ Real.exp T * (η * θ * μ.real E + Real.exp T * (2 * T + 1) * θ * μ.real E) := by
            have h3 : (2 * T + 1) * θ * μ.real E ≤ Real.exp T * (2 * T + 1) * θ * μ.real E := by
              gcongr
            exact mul_le_mul_of_nonneg_left (add_le_add hmid h3) (Real.exp_pos _).le
        _ = Real.exp T * Real.exp T * (C₀ + 4 * T + 2) * θ * μ.real E := by rw [hη]; ring
        _ = _ := by rw [← Real.exp_add, two_mul T]
    have hK0 : 0 ≤ Real.exp (2 * T) * (C₀ + 4 * T + 2) * θ * μ.real E := by positivity
    have hηK : η * θ * μ.real E ≤ Real.exp (2 * T) * (C₀ + 4 * T + 2) * θ * μ.real E := by
      have h1 : Real.exp T ≤ Real.exp (2 * T) := Real.exp_le_exp.2 (by linarith)
      rw [hη]
      gcongr
      · linarith
      · norm_num
    have key' := key.trans hR
    rw [← hTdef]
    refine ⟨by linarith, ?_⟩
    have e : ∫ ω in E, ∑ i ∈ Finset.range (i₁ + r), h i * X i ω ∂μ =
        ∫ ω in E, ∑ i ∈ Finset.range i₁, h i * X i ω ∂μ +
          ∫ ω in E, ∑ j ∈ Finset.range r, h (i₁ + j) * X (i₁ + j) ω ∂μ := by
      rw [← integral_add (integrable_finsetSum _ fun i _ => hint i)
        (integrable_finsetSum _ fun i _ => hint (i₁ + i))]
      exact integral_congr_ae (ae_of_all _ fun ω => hsplit _)
    rw [e]
    linarith
  · have e : ∑ j ∈ Finset.range r, h (i₁ + j) * (C * b (i₁ + j) ω) =
        C * ∑ j ∈ Finset.range r, h (i₁ + j) * b (i₁ + j) ω := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [e, hTdef]
    refine mul_le_mul_of_nonneg_left (((htail _ fun i => mul_nonneg (hh i) (hb0 i ω)).trans
      (hb1 ω)).trans ?_) hC
    exact mul_le_of_le_one_right hCs (hδθ.trans hθ)
  · have e : ∑ j ∈ Finset.range r,
          h (i₁ + j) * (C * b (i₁ + j) ω + C * b (i₁ + j) ω ^ 2 + κ₂) =
        C * (∑ j ∈ Finset.range r, h (i₁ + j) * b (i₁ + j) ω) +
          C * (∑ j ∈ Finset.range r, h (i₁ + j) * b (i₁ + j) ω ^ 2) +
          (∑ j ∈ Finset.range r, h (i₁ + j)) * κ₂ := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [e]
    have h1 := mul_le_mul_of_nonneg_left
      ((htail _ fun i => mul_nonneg (hh i) (hb0 i ω)).trans (hb1 ω)) hC
    have h2 := mul_le_mul_of_nonneg_left
      ((htail _ fun i => mul_nonneg (hh i) (sq_nonneg (b i ω))).trans (hb2 ω)) hC
    have h3 := mul_le_mul_of_nonneg_right ((htail h hh).trans (hsum _).le) hκ₂
    have h4 : C * (Cs * δ) ≤ T * θ := by
      rw [← mul_assoc, ← hTdef]
      exact mul_le_mul_of_nonneg_left hδθ hT
    have h5 : C * (Cs * δ ^ 2) ≤ T * θ := by
      rw [← mul_assoc, ← hTdef]
      exact mul_le_mul_of_nonneg_left (by nlinarith) hT
    linarith
  · refine (hstep2 (i₁ + j) (by omega) (by omega)).trans (ae_of_all _ fun ω => ?_)
    have hx := hX0 (i₁ + j) ω
    have hbi := hb0 (i₁ + j) ω
    have hhi := hh (i₁ + j)
    have h1 : Real.sqrt (X (i₁ + j) ω) ≤ X (i₁ + j) ω + 1 := by
      have := first_sqrt_le hx one_pos
      linarith
    have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg hC hbi)
    have h3 := mul_le_mul_of_nonneg_left h2 hhi
    change _ ≤ (1 + h (i₁ + j) * (C * b (i₁ + j) ω) - 3 / 4 * h (i₁ + j)) * X (i₁ + j) ω +
      h (i₁ + j) * (C * b (i₁ + j) ω + C * b (i₁ + j) ω ^ 2 + κ₂)
    linarith

/-- The sum of the one-step bounds of a process with rate `c(X + b) + κ`: the expected deleted
fraction of §16.3. -/
private theorem first_tele (μ : Measure Ω) [IsProbabilityMeasure μ] (ℱ : Filtration ℕ m0) (n : ℕ)
    (Z X b : ℕ → Ω → ℝ) (h : ℕ → ℝ) (c κ β t : ℝ) (hc : 0 ≤ c) (hκ : 0 ≤ κ) (hh : ∀ i, 0 ≤ h i)
    (hZi : ∀ i, Integrable (Z i) μ) (hXi : ∀ i, Integrable (X i) μ)
    (hb : ∀ i, StronglyMeasurable[ℱ i] (b i)) (hb0 : ∀ i ω, 0 ≤ b i ω)
    (hb1 : ∀ ω, ∑ i ∈ Finset.range n, h i * b i ω ≤ β) (ht : ∑ i ∈ Finset.range n, h i ≤ t)
    (hstep : ∀ i < n, μ[Z (i + 1) | ℱ i] ≤ᵐ[μ] fun ω =>
      Z i ω + h i * (c * (X i ω + b i ω) + κ))
    (E : Set Ω) (hE : MeasurableSet[ℱ 0] E) :
    ∫ ω in E, Z n ω ∂μ ≤ ∫ ω in E, Z 0 ω ∂μ +
      c * (∫ ω in E, ∑ i ∈ Finset.range n, h i * X i ω ∂μ + β * μ.real E) +
        t * κ * μ.real E := by
  have hbi : ∀ i < n, Integrable (fun ω => h i * b i ω) μ := fun i hi => by
    refine Integrable.of_bound (((hb i).mono (ℱ.le i)).aestronglyMeasurable.const_mul _) β
      (ae_of_all _ fun ω => ?_)
    have h0 := mul_nonneg (hh i) (hb0 i ω)
    rw [Real.norm_of_nonneg h0]
    exact (Finset.single_le_sum (f := fun j => h j * b j ω)
      (fun j _ => mul_nonneg (hh j) (hb0 j ω)) (Finset.mem_range.2 hi)).trans (hb1 ω)
  have hhX : ∀ i, Integrable (fun ω => h i * X i ω) μ := fun i => (hXi i).const_mul _
  have hone : ∀ i < n, ∫ ω in E, Z (i + 1) ω ∂μ ≤ ∫ ω in E, Z i ω ∂μ +
      c * (∫ ω in E, h i * X i ω ∂μ + ∫ ω in E, h i * b i ω ∂μ) + h i * κ * μ.real E := by
    intro i hi
    rw [← setIntegral_condExp (ℱ.le i) (hZi (i + 1)) (ℱ.mono (Nat.zero_le i) _ hE)]
    have h1 : Integrable (fun ω => c * (h i * X i ω + h i * b i ω)) μ :=
      ((hhX i).add (hbi i hi)).const_mul c
    have h2 : Integrable (fun ω => Z i ω + c * (h i * X i ω + h i * b i ω)) μ := (hZi i).add h1
    have h3 : Integrable (fun ω => Z i ω + c * (h i * X i ω + h i * b i ω) + h i * κ) μ :=
      h2.add (integrable_const _)
    calc _ ≤ ∫ ω in E, (Z i ω + c * (h i * X i ω + h i * b i ω) + h i * κ) ∂μ := by
          refine setIntegral_mono_ae integrable_condExp.integrableOn h3.integrableOn ?_
          filter_upwards [hstep i hi] with ω hω
          exact hω.trans (le_of_eq (by ring))
      _ = _ := by
          rw [integral_add h2.integrableOn (integrable_const _),
            integral_add (hZi i).integrableOn h1.integrableOn, integral_const_mul,
            integral_add (hhX i).integrableOn (hbi i hi).integrableOn, setIntegral_const,
            smul_eq_mul]
          ring
  have hall : ∀ m ≤ n, ∫ ω in E, Z m ω ∂μ ≤ ∫ ω in E, Z 0 ω ∂μ +
      c * (∑ i ∈ Finset.range m, ∫ ω in E, h i * X i ω ∂μ +
        ∑ i ∈ Finset.range m, ∫ ω in E, h i * b i ω ∂μ) +
      (∑ i ∈ Finset.range m, h i) * κ * μ.real E := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      have h1 := ih (by omega)
      have h2 := hone m (by omega)
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
      linarith
  have hbsum : ∑ i ∈ Finset.range n, ∫ ω in E, h i * b i ω ∂μ ≤ β * μ.real E := by
    have hint : ∀ i ∈ Finset.range n, Integrable (fun ω => h i * b i ω) (μ.restrict E) :=
      fun i hi => (hbi i (Finset.mem_range.1 hi)).integrableOn
    rw [← integral_finsetSum _ hint, mul_comm β, ← smul_eq_mul, ← setIntegral_const]
    exact integral_mono (integrable_finsetSum _ hint) (integrable_const _) hb1
  have h1 := hall n le_rfl
  rw [integral_finsetSum _ fun i _ => (hhX i).integrableOn]
  have h2 := mul_le_mul_of_nonneg_left hbsum hc
  have h3 : (∑ i ∈ Finset.range n, h i) * κ * μ.real E ≤ t * κ * μ.real E := by
    have : 0 ≤ μ.real E := measureReal_nonneg
    gcongr
  linarith

/-- Markov's inequality on a past event. -/
theorem first_markov (μ : Measure Ω) [IsProbabilityMeasure μ] {X : Ω → ℝ}
    (hX0 : ∀ ω, 0 ≤ X ω) (hXi : Integrable X μ) {a η : ℝ} (ha : 0 < a) (E A : Set Ω)
    (hE : MeasurableSet E) (hA : ∀ ω ∈ A, a ≤ X ω)
    (hint : ∫ ω in E, X ω ∂μ ≤ a * η * μ.real E) (hη : 0 ≤ η) :
    μ (E ∩ A) ≤ ENNReal.ofReal η * μ E := by
  have h1 : ENNReal.ofReal a * μ (E ∩ A) ≤ ENNReal.ofReal a * (ENNReal.ofReal η * μ E) := by
    calc ENNReal.ofReal a * μ (E ∩ A)
        ≤ ENNReal.ofReal a * μ.restrict E {ω | ENNReal.ofReal a ≤ ENNReal.ofReal (X ω)} := by
          refine mul_le_mul_of_nonneg_left ?_ zero_le
          rw [Measure.restrict_apply' hE, Set.inter_comm]
          exact measure_mono (Set.inter_subset_inter_left _ fun ω hω =>
            ENNReal.ofReal_le_ofReal (hA ω hω))
      _ ≤ ∫⁻ ω in E, ENNReal.ofReal (X ω) ∂μ :=
          mul_meas_ge_le_lintegral₀ hXi.aestronglyMeasurable.aemeasurable.ennreal_ofReal.restrict _
      _ = ENNReal.ofReal (∫ ω in E, X ω ∂μ) :=
          (ofReal_integral_eq_lintegral_ofReal hXi.integrableOn (ae_of_all _ hX0)).symm
      _ ≤ ENNReal.ofReal (a * η * μ.real E) := ENNReal.ofReal_le_ofReal hint
      _ = _ := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul ha.le, mul_assoc,
            Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.2 ha).ne' ENNReal.ofReal_ne_top).1 h1

end Scalar

/-! ### The algebra of a source at a state -/

section State

variable {l : ℕ} [NeZero l] {kk : ℕ}

/-- The state at a positive root: it is a positive solution, also in the form `C⁻¹ = L − i`. -/
theorem first_root {E γ Y s : ℝ} {Z : Site l → ℝ} {ν : Site l → ℂ} (hγ : 0 < γ)
    (hY : 0 < Y) (hr : IsPositiveRoot (respHam Z) E (remVar γ s) ν) :
    RootState (clData E γ Y (Z, s) ν) ∧ SrcRoot (clData E γ Y (Z, s) ν) := by
  have hY' : (Y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hY.ne'
  have hβ0 : 0 < remVar γ s := mul_pos hγ (Real.exp_pos _)
  obtain ⟨d, hd⟩ : ∃ d, d = clData E γ Y (Z, s) ν := ⟨_, rfl⟩
  have hdβ : d.β = Y ^ 2 * remVar γ s := by rw [hd]; rfl
  have hdν : d.ν = fun x => ν x / (Y : ℂ) := by rw [hd]; rfl
  have hdG : d.G = ((Y⁻¹ : ℝ) : ℂ) • (fieldPencil (respHam Z) E (remVar γ s) ν)⁻¹ := by
    rw [hd]; rfl
  have hdm : 0 < d.m := by rw [hd]; change 0 < 1 / (γ * Y); positivity
  have hP : fieldPencil ((Y : ℂ) • respHam Z) (Y * E) d.β d.ν =
      (Y : ℂ) • fieldPencil (respHam Z) E (remVar γ s) ν := by
    rw [hdβ, hdν]
    ext x z
    by_cases h : x = z
    · subst h
      simp only [fieldPencil, Matrix.sub_apply, Matrix.smul_apply, one_apply_eq,
        diagonal_apply_eq, smul_eq_mul]
      push_cast
      field_simp
    · simp only [fieldPencil, Matrix.sub_apply, Matrix.smul_apply, one_apply_ne h,
        diagonal_apply_ne _ h, smul_eq_mul]
      ring
  have hmul : fieldPencil ((Y : ℂ) • respHam Z) (Y * E) d.β d.ν * d.G = 1 := by
    rw [hP, hdG, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_nonsing_inv _ hr.1]
    push_cast
    rw [mul_inv_cancel₀ hY', one_smul]
  have hinv : d.G = (fieldPencil ((Y : ℂ) • respHam Z) (Y * E) d.β d.ν)⁻¹ :=
    (Matrix.inv_eq_right_inv hmul).symm
  have hH : RealSym (respHam Z) := by
    have h0 : RealSym (hopping l) := Probe.realSym_hopping
    refine ⟨h0.1.add (isHermitian_diagonal_of_self_adjoint _
      (funext fun x => Complex.conj_ofReal (Z x))), fun x z => ?_⟩
    rw [respHam, Matrix.add_apply, Complex.add_im, h0.2 x z, zero_add]
    by_cases h : x = z
    · subst h; simp
    · simp [diagonal_apply_ne _ h]
  have hH' : RealSym ((Y : ℂ) • respHam Z) := by
    refine ⟨?_, fun x z => ?_⟩
    · rw [Matrix.IsHermitian, conjTranspose_smul, hH.1.eq, Complex.star_def, Complex.conj_ofReal]
    · rw [Matrix.smul_apply, smul_eq_mul, Complex.im_ofReal_mul, hH.2, mul_zero]
  have hνG : ∀ x, d.ν x = d.G x x := fun x => by
    rw [hdν, hdG, Matrix.smul_apply, smul_eq_mul, ← hr.2.1 x]
    push_cast
    rw [div_eq_inv_mul]
  have hy : ∀ x, 0 < (d.ν x).im := fun x => by
    rw [hdν]
    simp only
    rw [Complex.div_ofReal_im]
    exact div_pos (hr.2.2 x) hY
  have hRS : RootState d := by
    refine ⟨by rw [hdβ]; positivity, hdm, (Y : ℂ) • respHam Z, Y * E, hH', ⟨?_, ?_, hy⟩, ?_⟩
    · exact Matrix.isUnit_det_of_right_inverse hmul
    · intro x
      rw [← hinv]
      exact hνG x
    · exact hinv
  rw [← hd]
  refine ⟨hRS, ?_⟩
  obtain ⟨hyp, -, hsym, hskew, -⟩ := pair_ward d hRS
  have hdet : IsUnit d.C.det := by
    have hGd : IsUnit d.G.det := Matrix.isUnit_det_of_left_inverse hmul
    have hR : d.C = diagonal (fun a => ((d.β * Real.sqrt (d.y a) : ℝ) : ℂ)) * d.G *
        diagonal (fun a => ((Real.sqrt (d.y a) : ℝ) : ℂ)) := by
      ext a b
      simp only [RespData.C, mul_diagonal, diagonal_mul, of_apply]
      push_cast
      ring
    rw [hR, det_mul, det_mul, det_diagonal, det_diagonal]
    refine ((IsUnit.mk0 _ ?_).mul hGd).mul (IsUnit.mk0 _ ?_)
    · exact Finset.prod_ne_zero_iff.2 fun a _ =>
        Complex.ofReal_ne_zero.mpr (mul_pos hRS.1 (Real.sqrt_pos.mpr (hyp a))).ne'
    · exact Finset.prod_ne_zero_iff.2 fun a _ =>
        Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hyp a)).ne'
  have hXs : ∀ a b, d.C⁻¹ b a = d.C⁻¹ a b := fun a b => by
    have h1 : d.Cᵀ = d.C := by ext a b; exact hsym b a
    have h : (d.C⁻¹)ᵀ = d.C⁻¹ := by rw [transpose_nonsing_inv, h1]
    exact congrFun (congrFun h a) b
  have hCX : d.C * d.C⁻¹ = 1 := mul_nonsing_inv _ hdet
  have h1 : (d.C⁻¹)ᴴ - d.C⁻¹ = (2 * Complex.I) • (1 : Matrix (Site l) (Site l) ℂ) := by
    have hXC : (d.C⁻¹)ᴴ * d.Cᴴ = 1 := by rw [← conjTranspose_mul, hCX, conjTranspose_one]
    have e := congrArg (fun M => (d.C⁻¹)ᴴ * (M * d.C⁻¹)) hskew
    simp only [Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_assoc, hCX, Matrix.mul_one,
      Matrix.mul_sub, Matrix.mul_smul] at e
    rw [← Matrix.mul_assoc, hXC, Matrix.one_mul] at e
    exact e
  refine ⟨hdm, hRS.1, hyp, hνG, ?_, ?_⟩
  · ext a b
    simp only [transpose_apply, realL, of_apply, hXs a b]
  · ext a b
    have e := congrArg Complex.im (congrFun (congrFun h1 a) b)
    rw [Matrix.sub_apply, conjTranspose_apply, hXs a b, Matrix.smul_apply] at e
    have hre : ((realL d).map Complex.ofReal - Complex.I • (1 : Matrix (Site l) (Site l) ℂ)) a b =
        (((d.C⁻¹ a b).re : ℝ) : ℂ) - Complex.I * (1 : Matrix (Site l) (Site l) ℂ) a b := by
      simp [realL]
    rw [hre]
    by_cases hab : a = b
    · subst hab
      simp at e
      apply Complex.ext <;> simp
      linarith
    · simp [hab] at e
      apply Complex.ext <;> simp [hab]
      linarith

/-- The resolvent of a positive solution is symmetric. -/
private theorem first_G_symm {d : RespData l} (hd : RootState d) (a b : Site l) :
    d.G a b = d.G b a := by
  obtain ⟨-, -, H, E, hH, hν, hG⟩ := hd
  rw [hG]
  exact root_resolvent_symm hH.1 hH.2 hν.1 b a

/-- The Gram of a source is symmetric. -/
private theorem first_gram_symm {d : RespData l} (hd : RootState d)
    (S : Matrix (Site l) (Fin kk) ℝ) : (srcGram d S).IsSymm := by
  have h : (d.G.map Complex.im)ᵀ = d.G.map Complex.im := by
    ext a b
    simp only [transpose_apply, map_apply, first_G_symm hd b a]
  rw [IsSymm, srcGram, transpose_mul, transpose_mul, transpose_transpose, h, Matrix.mul_assoc]

/-- The Gram of `SM` is `Mᵀ𝒜M`. -/
private theorem first_gram_mul (d : RespData l) (S : Matrix (Site l) (Fin kk) ℝ)
    (M : Matrix (Fin kk) (Fin kk) ℝ) : srcGram d (S * M) = Mᵀ * srcGram d S * M := by
  simp only [srcGram, transpose_mul, Matrix.mul_assoc]

/-- `Σ_x |U_xi|² = 𝒜_ii`. -/
private theorem first_col {d : RespData l} (hd : RootState d) (S : Matrix (Site l) (Fin kk) ℝ)
    (i : Fin kk) : ∑ x, ‖srcU d S x i‖ ^ 2 = srcGram d S i i := by
  obtain ⟨hy, -, -, hskew, -⟩ := pair_ward d hd
  have hβ := hd.1
  obtain ⟨r, hr⟩ : ∃ r : Site l → ℝ, r = fun x => Real.sqrt (d.β * d.y x) := ⟨_, rfl⟩
  have hr0 : ∀ x, (r x : ℂ) ≠ 0 := fun x => by
    rw [hr]
    exact Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (mul_pos hβ (hy x))).ne'
  have hCr : ∀ a b, d.C a b = r a * d.G a b * r b := fun a b => by
    have hsq : (Real.sqrt d.β : ℂ) * (Real.sqrt d.β : ℂ) = (d.β : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hβ.le]
    simp only [hr, RespData.C, of_apply, Real.sqrt_mul hβ.le]
    push_cast
    linear_combination -(Real.sqrt (d.y a) : ℂ) * d.G a b * (Real.sqrt (d.y b) : ℂ) * hsq
  have hGs := first_G_symm hd
  -- the Ward identity `Gᴴ[r²]G = Im G`
  have hW : ∀ a b, ∑ x, star (r x * d.G x a) * (r x * d.G x b) = ((d.G a b).im : ℂ) :=
    fun a b => by
    have h1 := congrFun (congrFun hskew a) b
    rw [Matrix.sub_apply, Matrix.smul_apply, conjTranspose_apply, Matrix.mul_apply,
      smul_eq_mul] at h1
    simp only [conjTranspose_apply, hCr, star_mul', Complex.star_def, Complex.conj_ofReal] at h1
    have h2 : d.G b a = d.G a b := hGs b a
    have h3 : d.G a b - (starRingEnd ℂ) (d.G a b) = 2 * Complex.I * ((d.G a b).im : ℂ) := by
      rw [Complex.sub_conj]; push_cast; ring
    have h4 : (r a * r b * (2 * Complex.I) : ℂ) *
        ∑ x, star (r x * d.G x a) * (r x * d.G x b) =
        (r a * r b * (2 * Complex.I) : ℂ) * ((d.G a b).im : ℂ) := by
      have h5 : ∑ x, (r x : ℂ) * (starRingEnd ℂ) (d.G x a) * r a * (r x * d.G x b * r b) =
          (r a * r b : ℂ) * ∑ x, star (r x * d.G x a) * (r x * d.G x b) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        simp only [star_mul', Complex.star_def, Complex.conj_ofReal]
        ring
      rw [h5, h2] at h1
      linear_combination -h1 + (r a * r b : ℂ) * h3
    exact mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (hr0 a) (hr0 b))
      (mul_ne_zero two_ne_zero Complex.I_ne_zero)) h4
  have hU : ∀ x, srcU d S x i = ∑ a, (r x * d.G x a) * (S a i : ℂ) := fun x => by
    rw [srcU, Matrix.mul_apply]
    simp only [diagonal_mul, map_apply, hr]
  have e1 : ((∑ x, ‖srcU d S x i‖ ^ 2 : ℝ) : ℂ) =
      ∑ x, ∑ a, ∑ b, (S a i : ℂ) * (star (r x * d.G x a) * (r x * d.G x b)) * (S b i : ℂ) := by
    push_cast
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Complex.conj_mul', ← Complex.star_def, hU, star_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    simp only [star_mul', Complex.star_def, Complex.conj_ofReal]
    ring
  have e2 : (srcGram d S i i : ℂ) = ∑ a, ∑ b, (S a i : ℂ) * ((d.G a b).im : ℂ) * (S b i : ℂ) := by
    simp only [srcGram, Matrix.mul_apply, transpose_apply, map_apply, Finset.sum_mul]
    push_cast
    exact Finset.sum_comm
  have e3 : ((∑ x, ‖srcU d S x i‖ ^ 2 : ℝ) : ℂ) = (srcGram d S i i : ℂ) := by
    rw [e1, e2, Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← hW, Finset.mul_sum, Finset.sum_mul]
  exact_mod_cast e3

/-- The weight `w_x = Kc_x` is positive. -/
private theorem first_w_pos {d : RespData l} (hd : RootState d) (x : Site l) : 0 < jumpW d x :=
  mul_pos hd.1 (pow_pos ((pair_ward d hd).1 x) 2)

/-- `F ≥ 0`. -/
theorem first_F_nonneg {d : RespData l} (hβ : 0 ≤ d.β) (S : Matrix (Site l) (Fin kk) ℝ) :
    0 ≤ srcF d S :=
  Finset.sum_nonneg fun _ _ => div_nonneg (sq_nonneg _)
    (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hβ (sq_nonneg _)))

/-- `ℋ ≥ 0`. -/
private theorem first_H_nonneg (d : RespData l) (q : Src l kk) : 0 ≤ srcH d q :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- A symmetric factor of norm `√c` on the right changes `F` by at most `c²`. -/
private theorem first_F_mul {d : RespData l} (hβ : 0 ≤ d.β) (S : Matrix (Site l) (Fin kk) ℝ)
    {M : Matrix (Fin kk) (Fin kk) ℝ} (hM : M.IsSymm) {c : ℝ}
    (hc : ∀ v : Fin kk → ℝ, ∑ j, (M *ᵥ v) j ^ 2 ≤ c * ∑ j, v j ^ 2) :
    srcF d (S * M) ≤ c ^ 2 * srcF d S := by
  have hU : srcU d (S * M) = srcU d S * M.map Complex.ofReal := by
    have : (S * M).map Complex.ofReal = S.map Complex.ofReal * M.map Complex.ofReal :=
      Matrix.map_mul (f := Complex.ofRealHom)
    rw [srcU, this, ← Matrix.mul_assoc]
    rfl
  have hrow : ∀ x, ∑ j, ‖srcU d (S * M) x j‖ ^ 2 ≤ c * ∑ j, ‖srcU d S x j‖ ^ 2 := fun x => by
    have h1 := hc fun j => (srcU d S x j).re
    have h2 := hc fun j => (srcU d S x j).im
    have e : ∀ j, ‖srcU d (S * M) x j‖ ^ 2 = (M *ᵥ fun j => (srcU d S x j).re) j ^ 2 +
        (M *ᵥ fun j => (srcU d S x j).im) j ^ 2 := fun j => by
      rw [Complex.sq_norm, Complex.normSq_apply, hU, Matrix.mul_apply, Complex.re_sum,
        Complex.im_sum, ← sq, ← sq]
      simp only [map_apply, Complex.re_mul_ofReal, Complex.im_mul_ofReal, mulVec, dotProduct]
      congr 2 <;> exact Finset.sum_congr rfl fun i _ => by rw [hM.apply i j]; ring
    have e' : ∑ j, ‖srcU d S x j‖ ^ 2 =
        (∑ j, (srcU d S x j).re ^ 2) + ∑ j, (srcU d S x j).im ^ 2 := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by rw [Complex.sq_norm, Complex.normSq_apply]; ring
    simp only [e, e', Finset.sum_add_distrib]
    linarith
  unfold srcF fourth
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [← mul_div_assoc, ← mul_pow]
  have h0 : 0 ≤ ∑ j, ‖srcU d (S * M) x j‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ h0 (hrow x) 2)
    (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hβ (sq_nonneg _)))

/-- An orthogonal projection does not increase the norm. -/
private theorem first_proj_le {P : Matrix (Fin kk) (Fin kk) ℝ} (hP : IsOrthProj P)
    (v : Fin kk → ℝ) : ∑ j, (P *ᵥ v) j ^ 2 ≤ ∑ j, v j ^ 2 := by
  have h1 : (P *ᵥ v) ⬝ᵥ (P *ᵥ v) = v ⬝ᵥ (P *ᵥ v) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hP.1.eq, mulVec_mulVec, hP.2, dotProduct_comm]
  have h2 : 0 ≤ (v - P *ᵥ v) ⬝ᵥ (v - P *ᵥ v) := by
    simp only [dotProduct, ← sq]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, h1, dotProduct_comm (P *ᵥ v) v] at h2
  simp only [sq]
  change (P *ᵥ v) ⬝ᵥ (P *ᵥ v) ≤ v ⬝ᵥ v
  linarith

/-- The entries of an orthogonal projection are at most `1`. -/
private theorem first_proj_entry {P : Matrix (Fin kk) (Fin kk) ℝ} (hP : IsOrthProj P)
    (i j : Fin kk) : |P i j| ≤ 1 := by
  have h1 := first_proj_le hP (Pi.single j 1)
  have h2 : ∑ i, (Pi.single j (1 : ℝ) : Fin kk → ℝ) i ^ 2 = 1 := by
    rw [Finset.sum_eq_single j] <;> simp +contextual
  rw [h2] at h1
  simp only [mulVec_single_one, col_apply] at h1
  have h3 := (Finset.single_le_sum (f := fun i => P i j ^ 2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ i)).trans h1
  exact (sq_le_one_iff_abs_le_one _).1 h3

/-- The rank of a projection is its trace. -/
theorem first_rank {M : Matrix (Fin kk) (Fin kk) ℝ} (h : M * M = M) :
    (M.rank : ℝ) = M.trace := by
  have hp : LinearMap.IsProj (LinearMap.range (Matrix.toLin' M)) (Matrix.toLin' M) :=
    ⟨fun x => LinearMap.mem_range_self _ x, by
      rintro x ⟨y, rfl⟩
      rw [← LinearMap.comp_apply, ← Matrix.toLin'_mul, h]⟩
  have ht := hp.trace
  rw [Matrix.trace_toLin'_eq] at ht
  rw [ht, Matrix.toLin'_apply', Matrix.finrank_range_mulVecLin]

/-- What the deletions of §16.3 keep: `P` is a projection below `P₀`, and the Gram of `SP` lies
between `1/2` and `2` on the range of `P`. -/
def first_Inv (d : RespData l) (S : Matrix (Site l) (Fin kk) ℝ)
    (P₀ P : Matrix (Fin kk) (Fin kk) ℝ) : Prop :=
  IsOrthProj P ∧ P₀ * P = P ∧ ∀ v : Fin kk → ℝ,
    1 / 2 * ∑ j, (P *ᵥ v) j ^ 2 ≤ v ⬝ᵥ (srcGram d (S * P) *ᵥ v) ∧
      v ⬝ᵥ (srcGram d (S * P) *ᵥ v) ≤ 2 * ∑ j, (P *ᵥ v) j ^ 2

/-- One deletion at the barriers `1/2, 2`: the Gram returns between the barriers, each deleted
direction lowers `ℋ` by at least `1/4`, and `F` does not increase. -/
private theorem first_del {d : RespData l} (hd : RootState d) {S : Matrix (Site l) (Fin kk) ℝ}
    {P₀ P : Matrix (Fin kk) (Fin kk) ℝ} (hP : IsOrthProj P) (hP₀ : P₀ * P = P) :
    let P' := srcDel (1 / 2) 2 (srcGram d (S * P)) P
    first_Inv d S P₀ P' ∧
      srcH d (S * P', P') + 1 / 4 * (P.trace - P'.trace) ≤ srcH d (S * P, P) ∧
      srcF d (S * P') ≤ srcF d (S * P) := by
  intro P'
  have hA := first_gram_symm hd (S * P)
  have hPA : P * srcGram d (S * P) = srcGram d (S * P) := by
    rw [first_gram_mul, hP.1.eq, Matrix.mul_assoc P, ← Matrix.mul_assoc P P, hP.2]
  obtain ⟨h1, h2, h3, h4, h5⟩ := srcDel_spec hA hP hPA (lo := 1 / 2) (hi := 2) (by norm_num)
    (by norm_num)
  change IsOrthProj P' at h1
  change P * P' = P' at h2
  have hS : S * P' = S * P * P' := by rw [Matrix.mul_assoc, h2]
  have hG : srcGram d (S * P') = P' * srcGram d (S * P) * P' := by
    rw [hS, first_gram_mul, h1.1.eq]
  refine ⟨⟨h1, ?_, fun v => ?_⟩, ?_, ?_⟩
  · calc P₀ * P' = P₀ * (P * P') := by rw [h2]
      _ = P' := by rw [← Matrix.mul_assoc, hP₀, h2]
  · rw [hG]
    exact h4 v
  · have h6 := h5 (1 / 2) (by norm_num) (by norm_num) (by norm_num)
    rw [first_rank hP.2, first_rank h1.2] at h6
    unfold srcH
    simp only
    rw [hG]
    have e : ((1 : ℝ) / 2) ^ 2 = 1 / 4 := by norm_num
    rw [e] at h6
    linarith
  · have h6 := first_F_mul hd.1.le (S * P) h1.1 (c := 1) fun v => by
      rw [one_mul]; exact first_proj_le h1 v
    rw [hS]
    linarith

/-- The normalization at the end: the Gram becomes the identity on the range of `P`, the norm grows
by at most `√2` and `F` by at most `4`. -/
theorem first_norm {d : RespData l} (hd : RootState d) {S : Matrix (Site l) (Fin kk) ℝ}
    {P₀ P : Matrix (Fin kk) (Fin kk) ℝ} (h : first_Inv d S P₀ P) {B : ℝ} (hB : 0 ≤ B)
    (hS : ∀ v : Fin kk → ℝ, ∑ x, (S *ᵥ v) x ^ 2 ≤ B * ∑ j, v j ^ 2) :
    let N := srcNorm (srcGram d (S * P)) P
    S * P * N * P = S * P * N ∧ srcGram d (S * P * N) = P ∧
      (∀ v : Fin kk → ℝ, ∑ x, ((S * P * N) *ᵥ v) x ^ 2 ≤ 2 * B * ∑ j, v j ^ 2) ∧
      srcF d (S * P * N) ≤ 4 * srcF d (S * P) := by
  intro N
  obtain ⟨hP, -, hform⟩ := h
  have hA := first_gram_symm hd (S * P)
  have hPA : P * srcGram d (S * P) = srcGram d (S * P) := by
    rw [first_gram_mul, hP.1.eq, Matrix.mul_assoc P, ← Matrix.mul_assoc P P, hP.2]
  obtain ⟨h1, h2, h3, h4⟩ := srcNorm_spec hA hP hPA (c := 1 / 2) (by norm_num)
    fun v => (hform v).1
  change N.IsSymm at h1
  change P * N = N at h2
  have h5 : N * P = N := by
    have := congrArg transpose h2
    rwa [transpose_mul, h1.eq, hP.1.eq] at this
  refine ⟨by rw [Matrix.mul_assoc, h5], ?_, fun v => ?_, ?_⟩
  · rw [first_gram_mul, h1.eq]
    exact h3
  · have e : (S * P * N) *ᵥ v = S *ᵥ (N *ᵥ v) := by
      rw [Matrix.mul_assoc, h2, mulVec_mulVec]
    rw [e]
    refine (hS _).trans ?_
    have := mul_le_mul_of_nonneg_left (h4 v) hB
    refine this.trans (le_of_eq ?_)
    ring
  · have := first_F_mul hd.1.le (S * P) h1 (c := 2) fun v => (h4 v).trans (le_of_eq (by ring))
    refine this.trans (le_of_eq ?_)
    norm_num

end State

/-! ### The rates of `F` and `ℋ` at a state -/

section Rate

variable {l : ℕ} [NeZero l] {kk : ℕ}

/-- `⟨φ, 𝒫φ⟩_c ≤ ‖φ‖²` in `L²(c)`: the contraction used on `[0, s_*]`. -/
private theorem first_contract {d : RespData l} (hd : RootState d) (φ : Site l → ℝ) :
    ∑ x, d.mass x * φ x * ∑ z, d.P x z * φ z ≤ ∑ x, d.mass x * φ x ^ 2 := by
  obtain ⟨hP0, hP1, hrev, -, hmass, -, -⟩ := field_markov d hd
  have h1 : ∑ x, ∑ z, d.mass x * d.P x z * φ x ^ 2 = ∑ x, d.mass x * φ x ^ 2 := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_mul, ← Finset.mul_sum, hP1, mul_one]
  have h2 : ∑ x, ∑ z, d.mass x * d.P x z * φ z ^ 2 = ∑ x, d.mass x * φ x ^ 2 := by
    rw [Finset.sum_comm, ← h1]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun z _ => by rw [hrev]
  have h3 : ∑ x, d.mass x * φ x * ∑ z, d.P x z * φ z ≤
      ∑ x, ∑ z, (d.mass x * d.P x z * φ x ^ 2 + d.mass x * d.P x z * φ z ^ 2) / 2 := by
    refine Finset.sum_le_sum fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun z _ => ?_
    have h4 : 0 ≤ d.mass x * d.P x z := mul_nonneg (hmass x).le (hP0 x z)
    nlinarith [mul_nonneg h4 (sq_nonneg (φ x - φ z))]
  refine h3.trans_eq ?_
  simp only [← Finset.sum_div, Finset.sum_add_distrib]
  rw [h1, h2]
  ring

/-- `Σ_x c_xφ_x ≤ 2μ` when the Gram is at most `2`. -/
private theorem first_mass_phi {d : RespData l} (hd : RootState d) (S : Matrix (Site l) (Fin kk) ℝ)
    (hA : ∀ v : Fin kk → ℝ, v ⬝ᵥ (srcGram d S *ᵥ v) ≤ 2 * ∑ j, v j ^ 2) :
    ∑ x, d.mass x * |srcPhi d S x| ≤ 2 * (kk / d.m) := by
  have hm := hd.2.1
  have h1 : ∀ x, d.mass x * |srcPhi d S x| = (∑ j, ‖srcU d S x j‖ ^ 2) / d.m := fun x => by
    have hw := first_w_pos hd x
    have h0 : 0 ≤ srcPhi d S x := div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) hw.le
    have e : d.mass x = jumpW d x / d.m := by unfold RespData.mass RespData.h jumpW; ring
    rw [abs_of_nonneg h0, e, srcPhi]
    field_simp
  have h2 : ∀ i, srcGram d S i i ≤ 2 := fun i => by
    have h := hA (Pi.single i 1)
    have h3 : ∑ j, (Pi.single i (1 : ℝ) : Fin kk → ℝ) j ^ 2 = 1 := by
      rw [Finset.sum_eq_single i] <;> simp +contextual
    rw [h3, mul_one] at h
    simpa using h
  simp only [h1]
  rw [← Finset.sum_div, Finset.sum_comm]
  calc (∑ i, ∑ x, ‖srcU d S x i‖ ^ 2) / d.m ≤ (∑ _i : Fin kk, (2 : ℝ)) / d.m := by
        refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => ?_) hm.le
        rw [first_col hd]
        exact h2 i
    _ = _ := by simp; ring

/-- The rates of (16.7) [pa:ito] per unit of `μ = kk/K` in terms of `b`: by the contraction the
rate of `F` is at most `F + Cb√F + Cb²`, under an injection bound with `1/8` it is at most
`−3F/4 + Cb√F + Cb² + 8Rμ`, and the rate of `ℋ` is at most `Ckk(F + b)`. -/
private theorem first_rate (C₁ : ℝ) (hC₁ : 1 ≤ C₁) : ∃ C : ℝ, 0 < C ∧
    ∀ (l : ℕ) [NeZero l] (kk : ℕ) (d : RespData l) (q : Src l kk), 1 ≤ kk → RootState d →
    SrcRoot d → IsUnit (1 - analyticQ d.G d.β).det → OpNormLe (1 - analyticQ d.G d.β)⁻¹ C₁ →
    IsOrthProj q.2 → q.1 * q.2 = q.1 →
    (∀ v : Fin kk → ℝ, v ⬝ᵥ (srcGram d q.1 *ᵥ v) ≤ 2 * ∑ j, v j ^ 2) →
    driftI d q.1 / (kk / d.m) ≤ srcF d q.1 + C * bQty d * Real.sqrt (srcF d q.1) +
        C * bQty d ^ 2 ∧
      driftH d q ≤ C * kk * (srcF d q.1 + bQty d) ∧
      ∀ R : ℝ, 0 ≤ R → (∀ f : Site l → ℝ, ∑ x, d.mass x * f x * ∑ z, d.P x z * f z ≤
          1 / 8 * (∑ x, d.mass x * f x ^ 2) + R * (∑ x, d.mass x * |f x|) ^ 2) →
        driftI d q.1 / (kk / d.m) ≤ -(3 / 4) * srcF d q.1 +
          C * bQty d * Real.sqrt (srcF d q.1) + C * bQty d ^ 2 + 8 * R * (kk / d.m) := by
  obtain ⟨C, hC, hdr⟩ := src_drift C₁ hC₁
  refine ⟨C, hC, ?_⟩
  intro l _ kk d q hk hd hsd hu hop hP hSP hA
  obtain ⟨h1, h2⟩ := hdr l kk d q hk hsd hu hop hP hSP hA
  have hm := hd.2.1
  have hk0 : (0 : ℝ) < kk := by exact_mod_cast hk
  have hmass := (field_markov d hd).2.2.2.2.1
  obtain ⟨F, hF⟩ : ∃ F, F = srcF d q.1 := ⟨_, rfl⟩
  have hF0 : 0 ≤ F := hF ▸ first_F_nonneg hd.1.le q.1
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = (kk : ℝ) / d.m := ⟨_, rfl⟩
  have hμ0 : 0 < μ := by rw [hμ]; positivity
  have hI : srcI d q.1 = μ * F := by rw [srcI_eq _ _ hm.ne' hk, hμ, hF]
  have hJ : 0 ≤ d.J 0 / d.m := by
    refine div_nonneg (Real.iSup_nonneg fun a => Finset.sum_nonneg fun b _ => ?_) hm.le
    have := (hmass b).le
    simp only [mul_zero, pow_zero, mul_one]
    positivity
  have hV0 := tsEvent_opNorm_nonneg d.Vc
  have hv0 := tsEvent_supNorm_nonneg d.v
  have hs0 := Real.sqrt_nonneg (d.J 0 / d.m)
  obtain ⟨b, hb⟩ : ∃ b, b = bQty d := ⟨_, rfl⟩
  have hb1 : Real.sqrt (d.J 0 / d.m) + opNorm d.Vc ≤ b := by rw [hb, bQty]; linarith
  have hb2 : opNorm d.Vc ≤ b := by linarith
  have hb0 : 0 ≤ b := hV0.trans hb2
  have hb3 : d.J 0 / d.m ≤ b ^ 2 := by
    rw [← Real.sq_sqrt hJ]
    exact pow_le_pow_left₀ hs0 (by linarith) 2
  have hsq : Real.sqrt (μ * srcI d q.1) = μ * Real.sqrt F := by
    rw [hI, ← mul_assoc, Real.sqrt_mul (by positivity), Real.sqrt_mul_self hμ0.le]
  rw [← hF, ← hb, ← hμ]
  rw [← hμ, hsq, hI] at h1
  have e : ∀ x, (pKer d *ᵥ srcPhi d q.1) x = ∑ z, d.P x z * srcPhi d q.1 z := fun x => rfl
  simp only [e] at h1
  have hIF : ∑ x, d.mass x * srcPhi d q.1 x ^ 2 = μ * F := hI
  have h3 : C * (Real.sqrt (d.J 0 / d.m) + opNorm d.Vc) * (μ * Real.sqrt F) ≤
      μ * (C * b * Real.sqrt F) := by
    have : C * (Real.sqrt (d.J 0 / d.m) + opNorm d.Vc) * (μ * Real.sqrt F) ≤
        C * b * (μ * Real.sqrt F) := by gcongr
    linarith
  have h4 : C * (d.J 0 / d.m) * μ ≤ μ * (C * b ^ 2) := by
    have : C * (d.J 0 / d.m) * μ ≤ C * b ^ 2 * μ := by gcongr
    linarith
  refine ⟨?_, ?_, fun R hR hinj => ?_⟩
  · rw [div_le_iff₀ hμ0]
    have h5 := first_contract hd (srcPhi d q.1)
    rw [hIF] at h5
    linarith
  · have h5 : C * d.m * srcI d q.1 = C * kk * F := by
      rw [hI, hμ]
      field_simp
    have h6 : C * kk * opNorm d.Vc ≤ C * kk * b := by gcongr
    have h7 := min_le_left (C * kk * opNorm d.Vc) (srcH d q + C * kk * opNorm d.Vc ^ 2)
    rw [h5] at h2
    linarith
  · rw [div_le_iff₀ hμ0]
    have h5 := hinj (srcPhi d q.1)
    have h6 := first_mass_phi hd q.1 hA
    rw [← hμ] at h6
    have h7 : 0 ≤ ∑ x, d.mass x * |srcPhi d q.1 x| :=
      Finset.sum_nonneg fun x _ => mul_nonneg (hmass x).le (abs_nonneg _)
    have h8 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h7 h6 2) hR
    rw [hIF] at h5
    nlinarith

/-- Crude bounds of `F` and `ℋ` at a state with `1/4 ≤ y ≤ 2`, for sources with bounded entries. -/
private theorem first_bdd (l : ℕ) [NeZero l] (kk : ℕ) (β₀ T : ℝ) (hβ₀ : 0 < β₀) (hT : 0 ≤ T) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (d : RespData l) (q : Src l kk), 1 ≤ kk → RootState d → d.β = β₀ →
      (∀ x, 1 / 4 ≤ d.y x ∧ d.y x ≤ 2) → (∀ x j, |q.1 x j| ≤ T) → (∀ i j, |q.2 i j| ≤ 1) →
      srcF d q.1 ≤ M ∧ srcH d q ≤ M := by
  obtain ⟨g, hg⟩ : ∃ g : ℝ, g = ∑ _b : Site l, (∑ _a : Site l, T * (8 / β₀ + 1)) * T := ⟨_, rfl⟩
  have hg0 : 0 ≤ g := by rw [hg]; positivity
  refine ⟨(kk * g) ^ 2 / (β₀ / 16) + ∑ _i : Fin kk, ∑ _j : Fin kk, (g + 1) ^ 2, by positivity, ?_⟩
  intro d q hk hd hβ hy hS hP
  obtain ⟨-, -, -, -, hward⟩ := pair_ward d hd
  have hG : ∀ a b, |(d.G a b).im| ≤ 8 / β₀ + 1 := fun a b => by
    have hya := hy a
    have hyb := hy b
    have h1 : ‖d.C a b‖ ^ 2 ≤ d.β * d.y a ^ 2 := by
      refine (Finset.single_le_sum (f := fun b => ‖d.C a b‖ ^ 2) (fun _ _ => sq_nonneg _)
        (Finset.mem_univ b)).trans (le_of_eq ?_)
      rw [hward a, RespData.mass, RespData.h]
      have := hd.2.1.ne'
      field_simp
    have h2 : ‖d.C a b‖ ^ 2 = d.β ^ 2 * d.y a * d.y b * ‖d.G a b‖ ^ 2 := by
      simp only [RespData.C, of_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow,
        sq_abs]
      rw [Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith)]
      ring
    rw [h2, hβ] at h1
    have h3 : β₀ * (1 / 4) * ‖d.G a b‖ ^ 2 ≤ 2 := by
      have h4 : (β₀ * d.y a) * (β₀ * d.y b * ‖d.G a b‖ ^ 2) ≤ (β₀ * d.y a) * d.y a := by
        linarith
      have h5 := le_of_mul_le_mul_left h4 (by nlinarith)
      have h6 : β₀ * (1 / 4) * ‖d.G a b‖ ^ 2 ≤ β₀ * d.y b * ‖d.G a b‖ ^ 2 := by
        have := hyb.1
        gcongr
      linarith
    have h4 : ‖d.G a b‖ ^ 2 ≤ 8 / β₀ := by
      rw [le_div_iff₀ hβ₀]
      linarith
    have h5 : ‖d.G a b‖ ≤ ‖d.G a b‖ ^ 2 + 1 := by nlinarith [sq_nonneg (‖d.G a b‖ - 1 / 2)]
    linarith [Complex.abs_im_le_norm (d.G a b)]
  have hgram : ∀ i j, |srcGram d q.1 i j| ≤ g := fun i j => by
    rw [srcGram, Matrix.mul_apply, hg]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => ?_)
    rw [abs_mul, Matrix.mul_apply]
    refine mul_le_mul ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_))
      (hS b j) (abs_nonneg _) (by positivity)
    rw [abs_mul, transpose_apply, map_apply]
    exact mul_le_mul (hS a i) (hG a b) (abs_nonneg _) hT
  have hF : srcF d q.1 ≤ (kk * g) ^ 2 / (β₀ / 16) := by
    have h1 : ∑ x, ∑ j, ‖srcU d q.1 x j‖ ^ 2 ≤ kk * g := by
      rw [Finset.sum_comm]
      calc ∑ i, ∑ x, ‖srcU d q.1 x i‖ ^ 2 ≤ ∑ _i : Fin kk, g := by
            refine Finset.sum_le_sum fun i _ => ?_
            rw [first_col hd]
            exact (le_abs_self _).trans (hgram i i)
        _ = _ := by simp
    have h0 : ∀ x, 0 ≤ ∑ j, ‖srcU d q.1 x j‖ ^ 2 := fun x =>
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    calc srcF d q.1 ≤ ∑ x, (∑ j, ‖srcU d q.1 x j‖ ^ 2) ^ 2 / (β₀ / 16) := by
          refine Finset.sum_le_sum fun x _ => ?_
          refine div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) ?_
          have h2 : (1 : ℝ) ≤ kk := by exact_mod_cast hk
          have h3 : β₀ / 16 ≤ jumpW d x := by
            rw [jumpW, hβ]
            have h5 : (1 : ℝ) / 16 ≤ d.y x ^ 2 := by nlinarith [(hy x).1]
            have := mul_le_mul_of_nonneg_left h5 hβ₀.le
            linarith
          have h4 := mul_le_mul_of_nonneg_right h2 (first_w_pos hd x).le
          linarith
      _ = (∑ x, (∑ j, ‖srcU d q.1 x j‖ ^ 2) ^ 2) / (β₀ / 16) := by rw [Finset.sum_div]
      _ ≤ (∑ x, ∑ j, ‖srcU d q.1 x j‖ ^ 2) ^ 2 / (β₀ / 16) := by
          gcongr
          exact Finset.sum_sq_le_sq_sum_of_nonneg fun x _ => h0 x
      _ ≤ _ := by
          gcongr
  have hH : srcH d q ≤ ∑ _i : Fin kk, ∑ _j : Fin kk, (g + 1) ^ 2 := by
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    rw [← sq_abs]
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
    rw [Matrix.sub_apply]
    exact (abs_sub _ _).trans (add_le_add (hgram i j) (hP i j))
  have h1 : 0 ≤ (kk * g) ^ 2 / (β₀ / 16) := by positivity
  have h2 : 0 ≤ ∑ _i : Fin kk, ∑ _j : Fin kk, (g + 1) ^ 2 := by positivity
  exact ⟨by linarith, by linarith⟩

end Rate

/-! ### Measurability of the source quantities -/

section Meas

variable {l : ℕ} [NeZero l] {kk : ℕ} {Ω : Type*} [MeasurableSpace Ω] {d : Ω → RespData l}
  {m₀ β₀ : ℝ} {S : Ω → Matrix (Site l) (Fin kk) ℝ}

private theorem first_U_meas (h : TsEvent_DatOK d m₀ β₀) (hS : Measurable S) (x : Site l)
    (j : Fin kk) : Measurable fun ω => srcU (d ω) (S ω) x j := by
  have e : ∀ ω, srcU (d ω) (S ω) x j = ∑ a, ((Real.sqrt (β₀ * (d ω).y x) : ℝ) : ℂ) *
      (d ω).G x a * (S ω a j : ℂ) := fun ω => by
    rw [srcU, Matrix.mul_apply]
    simp only [diagonal_mul, map_apply, h.β]
  simp only [e]
  refine Finset.measurable_sum _ fun a _ => ?_
  have h1 := tsEvent_y h x
  have h2 : Measurable fun ω => (d ω).G x a := h.G.eval_matrix
  have h3 : Measurable fun ω => S ω a j := hS.eval_matrix
  exact ((Complex.measurable_ofReal.comp (Real.continuous_sqrt.measurable.comp
    (h1.const_mul β₀))).mul h2).mul (Complex.measurable_ofReal.comp h3)

theorem first_F_meas (h : TsEvent_DatOK d m₀ β₀) (hS : Measurable S) :
    Measurable fun ω => srcF (d ω) (S ω) := by
  simp only [srcF, fourth, jumpW, h.β]
  refine Finset.measurable_sum _ fun x _ => ?_
  have h1 := tsEvent_y h x
  have h2 : Measurable fun ω => ∑ j, ‖srcU (d ω) (S ω) x j‖ ^ 2 :=
    Finset.measurable_sum _ fun j _ => (first_U_meas h hS x j).norm.pow_const 2
  exact (h2.pow_const 2).div (measurable_const.mul (measurable_const.mul (h1.pow_const 2)))

theorem first_gram_meas (h : TsEvent_DatOK d m₀ β₀) (hS : Measurable S) :
    Measurable fun ω => srcGram (d ω) (S ω) := by
  refine measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun j => ?_
  simp only [srcGram, Matrix.mul_apply, transpose_apply, map_apply]
  refine Finset.measurable_sum _ fun b _ => (Finset.measurable_sum _ fun a _ => ?_).mul
    hS.eval_matrix
  have h2 : Measurable fun ω => (d ω).G a b := h.G.eval_matrix
  exact (hS.eval_matrix (i := a) (j := i)).mul (Complex.measurable_im.comp h2)

private theorem first_H_meas (h : TsEvent_DatOK d m₀ β₀) (hS : Measurable S)
    {P : Ω → Matrix (Fin kk) (Fin kk) ℝ} (hP : Measurable P) :
    Measurable fun ω => srcH (d ω) (S ω, P ω) := by
  simp only [srcH, Matrix.sub_apply]
  refine Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ => ?_
  exact (((first_gram_meas h hS).eval_matrix (i := i) (j := j)).sub
    (hP.eval_matrix (i := i) (j := j))).pow_const 2

omit [NeZero l] in
theorem first_mulR_meas (hS : Measurable S) {P : Ω → Matrix (Fin kk) (Fin kk) ℝ}
    (hP : Measurable P) : Measurable fun ω => S ω * P ω := by
  refine measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun j => ?_
  simp only [Matrix.mul_apply]
  exact Finset.measurable_sum _ fun a _ => hS.eval_matrix.mul hP.eval_matrix

end Meas

/-! ### One grid step -/

section Step

/-- The state after a step of variance `v` with draw `w`, continued from the root `ν`. -/
def first_next {l : ℕ} [NeZero l] (E γ Y ρ s' v : ℝ) (Z : Site l → ℝ) (ν : Site l → ℂ)
    (w : Site l → ℝ) : RespData l :=
  clData E γ Y (Z + Real.sqrt v • w, s') ((contStep E γ ρ (Z + Real.sqrt v • w, s') ν).getD 0)

private theorem first_next_ok {l : ℕ} [NeZero l] (E γ Y ρ s' v : ℝ) {Ω : Type*}
    [MeasurableSpace Ω] {Z : Ω → Site l → ℝ} {ν : Ω → Site l → ℂ} {w : Ω → Site l → ℝ}
    (hZ : Measurable Z) (hν : Measurable ν) (hw : Measurable w) :
    TsEvent_DatOK (fun ω => first_next E γ Y ρ s' v (Z ω) (ν ω) (w ω)) (1 / (γ * Y))
      (Y ^ 2 * remVar γ s') := by
  have h1 : Measurable fun ω => Z ω + Real.sqrt v • w ω := hZ.add
    (show Measurable fun ω => Real.sqrt v • w ω from
      (measurable_const_smul (Real.sqrt v)).comp hw)
  have h2 : Measurable fun ω => (((Z ω + Real.sqrt v • w ω, s'), ν ω) :
      ((Site l → ℝ) × ℝ) × (Site l → ℂ)) := (h1.prodMk (measurable_const (a := s'))).prodMk hν
  have h3 := (contStep_measurable (l := l) E γ ρ).2.comp h2
  have h4 := tsEvent_clDat_ok E γ Y s' h1 h3
  exact h4

/-- The norm bound of a source bounds its entries. -/
private theorem first_entry {l kk : ℕ} [NeZero l] {S : Matrix (Site l) (Fin kk) ℝ} {B : ℝ}
    (hB : 0 ≤ B) (hS : ∀ v : Fin kk → ℝ, ∑ x, (S *ᵥ v) x ^ 2 ≤ B * ∑ j, v j ^ 2) (x : Site l)
    (j : Fin kk) : |S x j| ≤ B + 1 := by
  have h1 := hS (Pi.single j 1)
  have h2 : ∑ i, (Pi.single j (1 : ℝ) : Fin kk → ℝ) i ^ 2 = 1 := by
    rw [Finset.sum_eq_single j] <;> simp +contextual
  rw [h2, mul_one] at h1
  simp only [mulVec_single_one, col_apply] at h1
  have h3 := (Finset.single_le_sum (f := fun i => S i j ^ 2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ x)).trans h1
  rw [← sq_abs] at h3
  nlinarith [abs_nonneg (S x j), sq_nonneg (|S x j| - 1)]

/-- One step of the grid at a state with `1/2 ≤ y ≤ 3/2` and a stable `1 − Q`: on the set of small
draws the continuation gives a positive solution with `1/4 ≤ y ≤ 2`, and the means of `F` and `ℋ`
over this set grow at most by the rates of (16.7) [pa:ito], up to `V^{−1}`. -/
private theorem first_step (C₁ aρ : ℝ) (hC₁ : 1 ≤ C₁) (haρ : 19 ≤ aρ) :
    ∃ Ag 𝔪₀ : ℝ, ∀ 𝔪 : ℝ, 𝔪₀ ≤ 𝔪 → ∀ (l : ℕ) [NeZero l], 𝔪 ^ 32 ≤ (l : ℝ) →
    ∀ (E Y : ℝ), 1 / C₁ ≤ Y →
    ∀ (Z : Site l → ℝ) (s s' : ℝ) (ν : Site l → ℂ), 0 ≤ s → s < s' →
    s' ≤ 60 * Real.log 𝔪 → s' - s ≤ ((l : ℝ) ^ 2) ^ (-Ag) →
    IsPositiveRoot (respHam Z) E (remVar (1 / 𝔪) s) ν →
    let d := clData E (1 / 𝔪) Y (Z, s) ν
    let v := remVar (1 / 𝔪) s - remVar (1 / 𝔪) s'
    let ρ := ((l : ℝ) ^ 2) ^ (-aρ)
    let Fr : Set (Site l → ℝ) := gaussFreezeSet (v ^ (-(1 / 12) : ℝ))
    let X := first_next E (1 / 𝔪) Y ρ s' v Z ν
    (∀ x, 1 / 2 ≤ d.y x ∧ d.y x ≤ 3 / 2) → IsUnit (1 - analyticQ d.G d.β).det →
    OpNormLe (1 - analyticQ d.G d.β)⁻¹ C₁ →
    (∀ w ∈ Fr, RootState (X w) ∧ ∀ x, 1 / 4 ≤ (X w).y x ∧ (X w).y x ≤ 2) ∧
    ∀ (kk : ℕ) (q : Src l kk) (B : ℝ), 1 ≤ kk → (kk : ℝ) ≤ 𝔪 → 0 ≤ B → B ≤ 𝔪 → IsOrthProj q.2 →
    (∀ v : Fin kk → ℝ, ∑ x, (q.1 *ᵥ v) x ^ 2 ≤ B * ∑ j, v j ^ 2) →
    ∫ w, Fr.indicator (fun w => srcF (X w) q.1) w ∂stdGauss (Site l) ≤
        srcF d q.1 + (s' - s) * (driftI d q.1 / (kk / d.m) + ((l : ℝ) ^ 2) ^ (-(1 : ℝ))) ∧
      ∫ w, Fr.indicator (fun w => srcH (X w) q) w ∂stdGauss (Site l) ≤
        srcH d q + (s' - s) * (driftH d q + ((l : ℝ) ^ 2) ^ (-(1 : ℝ))) := by
  obtain ⟨Ag, 𝔪₁, hcore⟩ := step_core C₁ aρ hC₁ haρ
  refine ⟨Ag, max 𝔪₁ (4 * C₁), ?_⟩
  intro 𝔪 h𝔪 l _ hl E Y hY Z s s' ν hs0 hs hs' hδ hroot d v ρ Fr X hy hu hC
  have hRSym : RealSym (hopping l) := Probe.realSym_hopping
  have hc := hcore 𝔪 ((le_max_left _ _).trans h𝔪) l hl (hopping l) E Y hRSym hY Z s s' ν hs0 hs hs'
    hδ hroot
  have h𝔪C : 4 * C₁ ≤ 𝔪 := (le_max_right _ _).trans h𝔪
  have h𝔪1 : 1 ≤ 𝔪 := by linarith
  have h𝔪0 : 0 < 𝔪 := by linarith
  have hγ : 0 < 1 / 𝔪 := by positivity
  have hYi : 0 < 1 / C₁ := by positivity
  have hY0 : 0 < Y := by linarith
  have hRd := (first_root hγ hY0 hroot).1
  -- the radius is small against `Y`
  have hV1 : 𝔪 ≤ (l : ℝ) ^ 2 := by
    have h1 : 𝔪 ≤ (l : ℝ) := (le_self_pow₀ h𝔪1 (by norm_num)).trans hl
    nlinarith
  have hρ : ρ ≤ 1 / (4 * C₁) := by
    have hV0 : 1 ≤ (l : ℝ) ^ 2 := h𝔪1.trans hV1
    calc ρ ≤ ((l : ℝ) ^ 2) ^ (-(1 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hV0 (by linarith)
      _ = 1 / (l : ℝ) ^ 2 := by rw [Real.rpow_neg_one, one_div]
      _ ≤ _ := one_div_le_one_div_of_le (by positivity) (h𝔪C.trans hV1)
  have hρY : ρ / Y ≤ 1 / 4 := by
    rw [div_le_iff₀ hY0]
    refine hρ.trans ?_
    have : 1 / (4 * C₁) = 1 / 4 * (1 / C₁) := by field_simp
    rw [this]
    linarith
  -- one instance of the step gives the success on the set of small draws
  have hsome : ∀ w ∈ Fr, (contStep E (1 / 𝔪) ρ (Z + Real.sqrt v • w, s') ν).isSome := by
    have hq := hc 1 ((0, 0) : Src l 1) 0 le_rfl (by simpa using h𝔪1) h𝔪0.le
      ⟨by simp [IsSymm], by simp⟩ (by simp)
      (fun x => (hy x).1) hu hC
    exact hq.1
  have hgood : ∀ w ∈ Fr, RootState (X w) ∧ ∀ x, 1 / 4 ≤ (X w).y x ∧ (X w).y x ≤ 2 := by
    intro w hw
    obtain ⟨ν', hν'⟩ := Option.isSome_iff_exists.1 (hsome w hw)
    obtain ⟨h1, h2⟩ := contStep_spec hν'
    have hX : X w = clData E (1 / 𝔪) Y (Z + Real.sqrt v • w, s') ν' := by
      simp only [X, first_next, hν', Option.getD_some]
    rw [hX]
    refine ⟨(first_root hγ hY0 h1).1, fun x => ?_⟩
    have e1 : (clData E (1 / 𝔪) Y (Z + Real.sqrt v • w, s') ν').y x = (ν' x).im / Y := by
      change (ν' x / (Y : ℂ)).im = _
      rw [Complex.div_ofReal_im]
    have e2 : d.y x = (ν x).im / Y := by
      change (ν x / (Y : ℂ)).im = _
      rw [Complex.div_ofReal_im]
    have h3 : |(ν' x).im - (ν x).im| ≤ ρ := by
      rw [← Complex.sub_im]
      exact (Complex.abs_im_le_norm _).trans (h2 x)
    have h4 : |(ν' x).im / Y - (ν x).im / Y| ≤ 1 / 4 := by
      rw [← sub_div, abs_div, abs_of_pos hY0]
      exact (div_le_div_of_nonneg_right h3 hY0.le).trans hρY
    have h5 := hy x
    rw [e2] at h5
    rw [e1]
    rw [abs_le] at h4
    constructor <;> linarith [h4.1, h4.2, h5.1, h5.2]
  refine ⟨hgood, ?_⟩
  intro kk q B hk hk𝔪 hB0 hB hP hS
  obtain ⟨-, hF, hH⟩ := hc kk q B hk hk𝔪 hB hP hS (fun x => (hy x).1) hu hC
  have : IsProbabilityMeasure (stdGauss (Site l)) := by unfold stdGauss; infer_instance
  have hβ : 0 < Y ^ 2 * remVar (1 / 𝔪) s' :=
    mul_pos (pow_pos hY0 2) (mul_pos hγ (Real.exp_pos _))
  obtain ⟨M, hM0, hM⟩ := first_bdd l kk (Y ^ 2 * remVar (1 / 𝔪) s') (B + 1) hβ (by linarith)
  have hFrm : MeasurableSet Fr := by
    have : Fr = ⋂ y, {w : Site l → ℝ | |w y| ≤ v ^ (-(1 / 12) : ℝ)} := by
      ext w
      simp [Fr, gaussFreezeSet]
    rw [this]
    exact MeasurableSet.iInter fun y =>
      measurableSet_le (continuous_abs.measurable.comp (measurable_pi_apply y)) measurable_const
  have hdat := first_next_ok (l := l) E (1 / 𝔪) Y ρ s' v (Ω := Site l → ℝ) (Z := fun _ => Z)
    (ν := fun _ => ν) (w := id) measurable_const measurable_const measurable_id
  -- a nonnegative quantity that is bounded on the set of small draws
  have key : ∀ (Φ : RespData l → ℝ) (D : ℝ), (∀ w ∈ Fr, 0 ≤ Φ (X w) ∧ Φ (X w) ≤ M) → 0 ≤ Φ d →
      Measurable (fun w => Φ (X w)) →
      |∫ w, Fr.indicator (fun w => Φ (X w) - Φ d) w ∂stdGauss (Site l) - (s' - s) * D| ≤
        (s' - s) * ((l : ℝ) ^ 2) ^ (-(1 : ℝ)) →
      ∫ w, Fr.indicator (fun w => Φ (X w)) w ∂stdGauss (Site l) ≤
        Φ d + (s' - s) * (D + ((l : ℝ) ^ 2) ^ (-(1 : ℝ))) := by
    intro Φ D hb h0 hmeas hint
    have hi1 : Integrable (Fr.indicator fun w => Φ (X w)) (stdGauss (Site l)) := by
      refine Integrable.of_bound (hmeas.indicator hFrm).aestronglyMeasurable M
        (ae_of_all _ fun w => ?_)
      by_cases hw : w ∈ Fr
      · rw [Set.indicator_of_mem hw, Real.norm_eq_abs, abs_of_nonneg (hb w hw).1]
        exact (hb w hw).2
      · rw [Set.indicator_of_notMem hw, norm_zero]
        exact hM0
    have hi2 : Integrable (Fr.indicator fun _ => Φ d) (stdGauss (Site l)) :=
      (integrable_const _).indicator hFrm
    have e : ∫ w, Fr.indicator (fun w => Φ (X w) - Φ d) w ∂stdGauss (Site l) =
        ∫ w, Fr.indicator (fun w => Φ (X w)) w ∂stdGauss (Site l) -
          ∫ w, Fr.indicator (fun _ => Φ d) w ∂stdGauss (Site l) := by
      rw [← integral_sub hi1 hi2]
      congr 1
      funext w
      by_cases hw : w ∈ Fr <;> simp [hw]
    have h3 : ∫ w, Fr.indicator (fun _ => Φ d) w ∂stdGauss (Site l) ≤ Φ d := by
      calc _ ≤ ∫ _w, Φ d ∂stdGauss (Site l) := by
            refine integral_mono hi2 (integrable_const _) fun w => ?_
            exact Set.indicator_le_self' (fun _ _ => h0) w
        _ = Φ d := by simp
    rw [e] at hint
    have := (abs_le.1 hint).2
    linarith
  have hSe := first_entry hB0 hS
  have hPe := first_proj_entry hP
  refine ⟨key (fun D => srcF D q.1) _ (fun w hw => ?_) (first_F_nonneg hRd.1.le _)
      (first_F_meas hdat measurable_const) hF,
    key (fun D => srcH D q) _ (fun w hw => ?_) (first_H_nonneg _ _)
      (first_H_meas hdat measurable_const measurable_const) hH⟩
  · obtain ⟨h1, h2⟩ := hgood w hw
    exact ⟨first_F_nonneg h1.1.le _, (hM (X w) q hk h1 rfl h2 hSe hPe).1⟩
  · obtain ⟨h1, h2⟩ := hgood w hw
    exact ⟨first_H_nonneg _ _, (hM (X w) q hk h1 rfl h2 hSe hPe).2⟩

end Step

/-! ### One step of the process -/

section Cond

/-- A step of the grid is at most the mesh. -/
theorem first_mesh {n : ℕ} (g : GridNodes n) {i : ℕ} (hi : i < n) :
    gridTime g i < gridTime g (i + 1) ∧ gridTime g (i + 1) - gridTime g i ≤ g.mesh := by
  have h1 := gridTime_succ_sub g ⟨i, hi⟩
  simp only at h1
  have h2 := g.strictMono (Fin.castSucc_lt_succ (i := (⟨i, hi⟩ : Fin n)))
  refine ⟨by linarith, ?_⟩
  rw [h1]
  exact le_ciSup (f := fun k : Fin n => g.time k.succ - g.time k.castSucc)
    (Set.finite_range _).bddAbove ⟨i, hi⟩

/-- The states of a run follow the one-step map as long as the root continues. -/
private theorem first_succ {l n : ℕ} [NeZero l] {Ωs : Fin (n + 1) → Type} (E 𝔪 ρ : ℝ) (m : ℂ)
    (g : GridNodes n) {i : ℕ} (hi : i < n) (ω : GridSpace (Site l) n Ωs)
    (h : (rootPath E (1 / 𝔪) ρ m g ω i).isSome = true) :
    tsDk E 𝔪 ρ m g ω (i + 1) = first_next E (1 / 𝔪) m.im ρ (gridTime g (i + 1))
      (remVar (1 / 𝔪) (gridTime g i) - remVar (1 / 𝔪) (gridTime g (i + 1)))
      (gridX g (1 / 𝔪) i ω) ((rootPath E (1 / 𝔪) ρ m g ω i).getD 0) (ω.2.1 ⟨i, hi⟩) := by
  let _ : ∀ k, MeasurableSpace (Ωs k) := fun _ => ⊤
  obtain ⟨ν, hν⟩ := Option.isSome_iff_exists.1 h
  have hv : g.stepVarN (1 / 𝔪) i =
      remVar (1 / 𝔪) (gridTime g i) - remVar (1 / 𝔪) (gridTime g (i + 1)) := by
    have h1 : gridTime g (i + 1) = g.time (⟨i, hi⟩ : Fin n).succ := by
      simp only [gridTime]
      congr 1
      ext
      simp [Nat.succ_le_of_lt hi]
    rw [GridNodes.stepVarN, dite_eq_left hi, GridNodes.stepVar, tsEvent_time_eq g hi, h1]
  have hX : gridX g (1 / 𝔪) (i + 1) ω = gridX g (1 / 𝔪) i ω +
      Real.sqrt (remVar (1 / 𝔪) (gridTime g i) - remVar (1 / 𝔪) (gridTime g (i + 1))) •
        ω.2.1 ⟨i, hi⟩ := by
    have h1 := gridX_succ_sub g (1 / 𝔪) i hi ω
    rw [hv] at h1
    funext y
    have h2 := congrFun h1 y
    simp only [Pi.sub_apply, drawAt, dite_eq_left hi] at h2
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith
  have hr : rootPath E (1 / 𝔪) ρ m g ω (i + 1) =
      contStep E (1 / 𝔪) ρ (gridX g (1 / 𝔪) (i + 1) ω, gridTime g (i + 1)) ν := by
    rw [rootPath, hν, Option.bind_some]
  rw [tsDk, first_next, hr, hν, Option.getD_some, hX]

/-- A state that the first proposal steps from: the root continues, `1/2 ≤ y ≤ 3/2`, and `1 − Q`
has an inverse of norm at most `C₁`. -/
def first_Node {l n : ℕ} [NeZero l] {Ωs : Fin (n + 1) → Type} (E 𝔪 ρ C₁ : ℝ) (m : ℂ)
    (g : GridNodes n) (i : ℕ) (ω : GridSpace (Site l) n Ωs) : Prop :=
  (rootPath E (1 / 𝔪) ρ m g ω i).isSome = true ∧
    (∀ x, 1 / 2 ≤ (tsDk E 𝔪 ρ m g ω i).y x ∧ (tsDk E 𝔪 ρ m g ω i).y x ≤ 3 / 2) ∧
    IsUnit (1 - analyticQ (tsDk E 𝔪 ρ m g ω i).G (tsDk E 𝔪 ρ m g ω i).β).det ∧
    OpNormLe (1 - analyticQ (tsDk E 𝔪 ρ m g ω i).G (tsDk E 𝔪 ρ m g ω i).β)⁻¹ C₁

/-- (16.7) [pa:ito] for one step of the grid, given the past, on an event of the past where the
state is good and with the draw restricted to its typical size. -/
private theorem first_cond (C₁ aρ : ℝ) (hC₁ : 1 ≤ C₁) (haρ : 19 ≤ aρ) :
    ∃ Ag 𝔪₀ : ℝ, ∀ 𝔪 : ℝ, 𝔪₀ ≤ 𝔪 → ∀ (l : ℕ) [NeZero l], 𝔪 ^ 32 ≤ (l : ℝ) →
    ∀ (E : ℝ) (m : ℂ), 1 / C₁ ≤ m.im → ∀ (n : ℕ) (Ωs : Fin (n + 1) → Type)
      [∀ k, MeasurableSpace (Ωs k)] (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)]
      (g : GridNodes n), g.MeshCond ((l : ℝ) ^ 2) Ag → ∀ i : ℕ, i < n →
    gridTime g (i + 1) ≤ 60 * Real.log 𝔪 →
    ∀ (kk : ℕ) (G : Set (GridSpace (Site l) n Ωs)) (q : GridSpace (Site l) n Ωs → Src l kk)
      (B : ℝ), 1 ≤ kk → (kk : ℝ) ≤ 𝔪 → 0 ≤ B → B ≤ 𝔪 → MeasurableSet[gridPast i] G →
      Measurable[gridPast i] q →
    let ρ := ((l : ℝ) ^ 2) ^ (-aρ)
    let V1 := ((l : ℝ) ^ 2) ^ (-(1 : ℝ))
    let h := gridTime g (i + 1) - gridTime g i
    let A : Set (GridSpace (Site l) n Ωs) :=
      G ∩ {ω | ∀ y, |drawAt ω i y| ≤ g.stepVarN (1 / 𝔪) i ^ (-(1 / 12 : ℝ))}
    (∀ ω ∈ G, first_Node E 𝔪 ρ C₁ m g i ω ∧ IsOrthProj (q ω).2 ∧
      ∀ v : Fin kk → ℝ, ∑ x, ((q ω).1 *ᵥ v) x ^ 2 ≤ B * ∑ j, v j ^ 2) →
    (Integrable (A.indicator fun ω => srcF (tsDk E 𝔪 ρ m g ω (i + 1)) (q ω).1) (gridMeasure P) ∧
      (gridMeasure P)[A.indicator fun ω => srcF (tsDk E 𝔪 ρ m g ω (i + 1)) (q ω).1 | gridPast i]
        ≤ᵐ[gridMeasure P] G.indicator fun ω => srcF (tsDk E 𝔪 ρ m g ω i) (q ω).1 +
          h * (driftI (tsDk E 𝔪 ρ m g ω i) (q ω).1 / (kk / (tsDk E 𝔪 ρ m g ω i).m) + V1)) ∧
    (Integrable (A.indicator fun ω => srcH (tsDk E 𝔪 ρ m g ω (i + 1)) (q ω)) (gridMeasure P) ∧
      (gridMeasure P)[A.indicator fun ω => srcH (tsDk E 𝔪 ρ m g ω (i + 1)) (q ω) | gridPast i]
        ≤ᵐ[gridMeasure P] G.indicator fun ω => srcH (tsDk E 𝔪 ρ m g ω i) (q ω) +
          h * (driftH (tsDk E 𝔪 ρ m g ω i) (q ω) + V1)) := by
  obtain ⟨Ag, 𝔪₁, hstep⟩ := first_step C₁ aρ hC₁ haρ
  refine ⟨Ag, max 𝔪₁ 1, ?_⟩
  intro 𝔪 h𝔪 l _ hl E m hY n Ωs _ P _ g hmesh i hi hs' kk G q B hk hk𝔪 hB0 hB hG hq ρ V1 h A hgood
  have h𝔪0 : 0 < 𝔪 := by linarith [(le_max_right _ _).trans h𝔪]
  have hγ : 0 < 1 / 𝔪 := by positivity
  have hYi : 0 < 1 / C₁ := by positivity
  have hY0 : 0 < m.im := by linarith
  obtain ⟨hlt, hle⟩ := first_mesh g hi
  obtain ⟨v, hv⟩ : ∃ v, v = remVar (1 / 𝔪) (gridTime g i) - remVar (1 / 𝔪) (gridTime g (i + 1)) :=
    ⟨_, rfl⟩
  have hvN : g.stepVarN (1 / 𝔪) i = v := by
    have h1 : gridTime g (i + 1) = g.time (⟨i, hi⟩ : Fin n).succ := by
      simp only [gridTime]
      congr 1
      ext
      simp [Nat.succ_le_of_lt hi]
    rw [hv, GridNodes.stepVarN, dite_eq_left hi, GridNodes.stepVar, tsEvent_time_eq g hi, h1]
  obtain ⟨Fr, hFr⟩ : ∃ Fr : Set (Site l → ℝ), Fr = gaussFreezeSet (v ^ (-(1 / 12) : ℝ)) := ⟨_, rfl⟩
  have hFrm : MeasurableSet Fr := by
    have : Fr = ⋂ y, {w : Site l → ℝ | |w y| ≤ v ^ (-(1 / 12) : ℝ)} := by
      ext w
      simp [hFr, gaussFreezeSet]
    rw [this]
    exact MeasurableSet.iInter fun y =>
      measurableSet_le (continuous_abs.measurable.comp (measurable_pi_apply y)) measurable_const
  -- the deterministic step at every history of `G`
  have hdet : ∀ ω ∈ G, _ := fun ω hω => hstep 𝔪 ((le_max_left _ _).trans h𝔪) l hl E m.im hY
    (gridX g (1 / 𝔪) i ω) (gridTime g i) (gridTime g (i + 1))
    ((rootPath E (1 / 𝔪) ρ m g ω i).getD 0) (tsEvent_time_nonneg g i) hlt hs' (hle.trans hmesh)
    (tsEventMeas_root E (1 / 𝔪) ρ m g ω i (hgood ω hω).1.1) (hgood ω hω).1.2.1
    (hgood ω hω).1.2.2.1 (hgood ω hω).1.2.2.2
  rw [← hv, ← hFr] at hdet
  have hβ : 0 < m.im ^ 2 * remVar (1 / 𝔪) (gridTime g (i + 1)) :=
    mul_pos (pow_pos hY0 2) (mul_pos hγ (Real.exp_pos _))
  obtain ⟨M, hM0, hM⟩ := first_bdd l kk (m.im ^ 2 * remVar (1 / 𝔪) (gridTime g (i + 1))) (B + 1)
    hβ (by linarith)
  have hμ : IsProbabilityMeasure (gridMeasure (ι := Site l) P) := by
    have : IsProbabilityMeasure (stdGauss (Site l)) := by unfold stdGauss; infer_instance
    unfold gridMeasure; infer_instance
  -- the data of the past
  obtain ⟨hZ, hν, -⟩ := tsEvent_node_data (l := l) (Ωs := Ωs) E (1 / 𝔪) ρ m g i
  let β := (Site l → ℝ) × (Site l → ℂ) × Src l kk × ℝ
  let W : GridSpace (Site l) n Ωs → β := fun ω =>
    (gridX g (1 / 𝔪) i ω, (rootPath E (1 / 𝔪) ρ m g ω i).getD 0, q ω, G.indicator (fun _ => 1) ω)
  have hW : Measurable[gridPast i] W :=
    hZ.prodMk (hν.prodMk (hq.prodMk (measurable_const.indicator hG)))
  let X : β → (Site l → ℝ) → RespData l := fun z w =>
    first_next E (1 / 𝔪) m.im ρ (gridTime g (i + 1)) v z.1 z.2.1 w
  have hXd : TsEvent_DatOK (fun p : β × (Site l → ℝ) => X p.1 p.2) (1 / (1 / 𝔪 * m.im))
      (m.im ^ 2 * remVar (1 / 𝔪) (gridTime g (i + 1))) :=
    first_next_ok (l := l) E (1 / 𝔪) m.im ρ (gridTime g (i + 1)) v
      (Z := fun p : β × (Site l → ℝ) => p.1.1) (ν := fun p => p.1.2.1) (w := fun p => p.2)
      (measurable_fst.comp measurable_fst)
      (measurable_fst.comp (measurable_snd.comp measurable_fst))
      measurable_snd
  have hqm : Measurable fun p : β × (Site l → ℝ) => p.1.2.2.1 :=
    measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_fst))
  have hXA : ∀ ω ∈ G, tsDk E 𝔪 ρ m g ω (i + 1) = X (W ω) (ω.2.1 ⟨i, hi⟩) := fun ω hω => by
    rw [first_succ E 𝔪 ρ m g hi ω (hgood ω hω).1.1, ← hv]
  have hA : ∀ ω, ω ∈ A ↔ ω ∈ G ∧ ω.2.1 ⟨i, hi⟩ ∈ Fr := fun ω => by
    have e : (-(1 / 12) : ℝ) = -(1 / 12 : ℝ) := rfl
    simp only [A, Set.mem_inter_iff, Set.mem_ofPred_eq, hFr, gaussFreezeSet, hvN, drawAt,
      dite_eq_left hi]
  -- one nonnegative quantity
  have key : ∀ (Φ : RespData l → Src l kk → ℝ) (D : RespData l → Src l kk → ℝ),
      Measurable (fun p : β × (Site l → ℝ) => Φ (X p.1 p.2) p.1.2.2.1) →
      (∀ ω ∈ G, ∀ w ∈ Fr, 0 ≤ Φ (X (W ω) w) (q ω) ∧ Φ (X (W ω) w) (q ω) ≤ M) →
      (∀ ω ∈ G, ∫ w, Fr.indicator (fun w => Φ (X (W ω) w) (q ω)) w ∂stdGauss (Site l) ≤
        Φ (tsDk E 𝔪 ρ m g ω i) (q ω) + h * (D (tsDk E 𝔪 ρ m g ω i) (q ω) + V1)) →
      Integrable (A.indicator fun ω => Φ (tsDk E 𝔪 ρ m g ω (i + 1)) (q ω)) (gridMeasure P) ∧
        (gridMeasure P)[A.indicator fun ω => Φ (tsDk E 𝔪 ρ m g ω (i + 1)) (q ω) | gridPast i]
          ≤ᵐ[gridMeasure P] G.indicator fun ω => Φ (tsDk E 𝔪 ρ m g ω i) (q ω) +
            h * (D (tsDk E 𝔪 ρ m g ω i) (q ω) + V1) := by
    intro Φ D hmeas hb hint
    let f : β → (Site l → ℝ) → ℝ := fun z w =>
      z.2.2.2 * Fr.indicator (fun w => Φ (X z w) z.2.2.1) w
    have hf : Measurable (Function.uncurry f) := by
      have h1 : Measurable fun p : β × (Site l → ℝ) => p.1.2.2.2 :=
        measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_fst))
      have h2 := h1.mul (hmeas.indicator (measurable_snd hFrm))
      exact h2
    have e : (A.indicator fun ω => Φ (tsDk E 𝔪 ρ m g ω (i + 1)) (q ω)) =
        fun ω => f (W ω) (ω.2.1 ⟨i, hi⟩) := by
      funext ω
      by_cases h1 : ω ∈ G
      · by_cases h2 : ω.2.1 ⟨i, hi⟩ ∈ Fr
        · rw [Set.indicator_of_mem ((hA ω).2 ⟨h1, h2⟩), hXA ω h1]
          simp [f, W, h1, h2]
        · rw [Set.indicator_of_notMem fun h3 => h2 ((hA ω).1 h3).2]
          simp [f, h2]
      · rw [Set.indicator_of_notMem fun h3 => h1 ((hA ω).1 h3).1]
        simp [f, W, h1]
    have hWm : Measurable W := hW.mono (gridPast_le i) le_rfl
    have hdraw : Measurable fun ω : GridSpace (Site l) n Ωs => ω.2.1 ⟨i, hi⟩ :=
      (measurable_pi_apply (⟨i, hi⟩ : Fin n)).comp (measurable_fst.comp measurable_snd)
    have hbd : Integrable (fun ω => f (W ω) (ω.2.1 ⟨i, hi⟩)) (gridMeasure P) := by
      refine Integrable.of_bound (hf.comp (hWm.prodMk hdraw)).aestronglyMeasurable M
        (ae_of_all _ fun ω => ?_)
      by_cases h1 : ω ∈ G
      · by_cases h2 : ω.2.1 ⟨i, hi⟩ ∈ Fr
        · obtain ⟨h3, h4⟩ := hb ω h1 _ h2
          have h5 : f (W ω) (ω.2.1 ⟨i, hi⟩) = Φ (X (W ω) (ω.2.1 ⟨i, hi⟩)) (q ω) := by
            simp [f, W, h1, h2]
          rw [h5, Real.norm_eq_abs, abs_of_nonneg h3]
          exact h4
        · have h5 : f (W ω) (ω.2.1 ⟨i, hi⟩) = 0 := by simp [f, h2]
          rw [h5, norm_zero]
          exact hM0
      · have h5 : f (W ω) (ω.2.1 ⟨i, hi⟩) = 0 := by simp [f, W, h1]
        rw [h5, norm_zero]
        exact hM0
    rw [e]
    refine ⟨hbd, ?_⟩
    have h1 := grid_freeze (ι := Site l) P ⟨i, hi⟩ W hW f hf hbd
    filter_upwards [h1] with ω hω
    rw [hω]
    by_cases h1 : ω ∈ G
    · rw [Set.indicator_of_mem h1]
      have h2 : (fun w => f (W ω) w) = fun w => Fr.indicator (fun w => Φ (X (W ω) w) (q ω)) w := by
        funext w
        simp [f, W, h1]
      rw [h2]
      exact hint ω h1
    · rw [Set.indicator_of_notMem h1]
      have h2 : (fun w => f (W ω) w) = fun _ => 0 := by
        funext w
        simp [f, W, h1]
      rw [h2, integral_zero]
  have hSe : ∀ ω ∈ G, _ := fun ω hω => first_entry hB0 (hgood ω hω).2.2
  have hPe : ∀ ω ∈ G, _ := fun ω hω => first_proj_entry (hgood ω hω).2.1
  refine ⟨key (fun d q => srcF d q.1) (fun d q => driftI d q.1 / (kk / d.m))
      (first_F_meas hXd (measurable_fst.comp hqm)) (fun ω hω w hw => ?_) (fun ω hω => ?_),
    key (fun d q => srcH d q) (fun d q => driftH d q)
      (first_H_meas hXd (measurable_fst.comp hqm) (measurable_snd.comp hqm))
      (fun ω hω w hw => ?_) (fun ω hω => ?_)⟩
  · obtain ⟨h1, h2⟩ := (hdet ω hω).1 w hw
    exact ⟨first_F_nonneg h1.1.le _, (hM _ (q ω) hk h1 rfl h2 (hSe ω hω) (hPe ω hω)).1⟩
  · exact ((hdet ω hω).2 kk (q ω) B hk hk𝔪 hB0 hB (hgood ω hω).2.1 (hgood ω hω).2.2).1
  · obtain ⟨h1, h2⟩ := (hdet ω hω).1 w hw
    exact ⟨first_H_nonneg _ _, (hM _ (q ω) hk h1 rfl h2 (hSe ω hω) (hPe ω hω)).2⟩
  · exact ((hdet ω hω).2 kk (q ω) B hk hk𝔪 hB0 hB (hgood ω hω).2.1 (hgood ω hω).2.2).2

end Cond

/-! ### The run from time zero -/

section Run

/-- The good histories up to node `i ≤ k₀`: the node conditions `Nd`, the draw conditions `Dr` of
the steps before, and the partial sums of `b` and `b²` at most `B₁` and `B₂`. -/
def first_Good {Ω : Type*} (k₀ : ℕ) (Nd Dr : ℕ → Set Ω) (b : ℕ → Ω → ℝ) (h : ℕ → ℝ) (B₁ B₂ : ℝ)
    (i : ℕ) : Set Ω :=
  {ω | i ≤ k₀ ∧ ∀ j ≤ i, ω ∈ Nd j ∧ (∀ r < j, ω ∈ Dr r) ∧
    ∑ r ∈ Finset.range (j + 1), h r * b r ω ≤ B₁ ∧
    ∑ r ∈ Finset.range (j + 1), h r * b r ω ^ 2 ≤ B₂}

private theorem first_Good_succ {Ω : Type*} {k₀ : ℕ} {Nd Dr : ℕ → Set Ω} {b : ℕ → Ω → ℝ}
    {h : ℕ → ℝ} {B₁ B₂ : ℝ} {i : ℕ} {ω : Ω} (hω : ω ∈ first_Good k₀ Nd Dr b h B₁ B₂ (i + 1)) :
    ω ∈ first_Good k₀ Nd Dr b h B₁ B₂ i ∧ ω ∈ Dr i ∧ i < k₀ :=
  ⟨⟨by have := hω.1; omega, fun j hj => hω.2 j (by omega)⟩, (hω.2 (i + 1) le_rfl).2.1 i (by omega),
    hω.1⟩

private theorem first_Good_mono {Ω : Type*} {k₀ : ℕ} {Nd Dr : ℕ → Set Ω} {b : ℕ → Ω → ℝ}
    {h : ℕ → ℝ} {B₁ B₂ : ℝ} {i j : ℕ} (hij : i ≤ j) :
    first_Good k₀ Nd Dr b h B₁ B₂ j ⊆ first_Good k₀ Nd Dr b h B₁ B₂ i :=
  fun _ hω => ⟨hij.trans hω.1, fun r hr => hω.2 r (hr.trans hij)⟩

/-- The sums of `b` cut off at the good histories stay below the bound. -/
private theorem first_Good_sum {Ω : Type*} {k₀ : ℕ} {Nd Dr : ℕ → Set Ω} {b : ℕ → Ω → ℝ}
    {h : ℕ → ℝ} {B₁ B₂ : ℝ} (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂) (ω : Ω) (m : ℕ) :
    ∑ r ∈ Finset.range m, h r * (first_Good k₀ Nd Dr b h B₁ B₂ r).indicator (b r) ω ≤ B₁ ∧
      ∑ r ∈ Finset.range m, h r * (first_Good k₀ Nd Dr b h B₁ B₂ r).indicator (b r) ω ^ 2 ≤
        B₂ := by
  induction m with
  | zero => simp [hB₁, hB₂]
  | succ m ih =>
    by_cases hm : ω ∈ first_Good k₀ Nd Dr b h B₁ B₂ m
    · have h1 : ∀ r ∈ Finset.range (m + 1),
          (first_Good k₀ Nd Dr b h B₁ B₂ r).indicator (b r) ω = b r ω := fun r hr =>
        Set.indicator_of_mem (first_Good_mono (by have := Finset.mem_range.1 hr; omega) hm) _
      obtain ⟨-, -, h2, h3⟩ := hm.2 m le_rfl
      constructor
      · rw [Finset.sum_congr rfl fun r hr => by rw [h1 r hr]]
        exact h2
      · rw [Finset.sum_congr rfl fun r hr => by rw [h1 r hr]]
        exact h3
    · rw [Finset.sum_range_succ, Finset.sum_range_succ, Set.indicator_of_notMem hm]
      simpa using ih

/-- §16.3 on the window `[0, s_{k₀}]`: with the source `S` fixed and deletions at the barriers
`1/2, 2`, the means of `F` and of the number of deletions at the last node, given the past at time
zero, on the good histories. The rate `F + Cb√F + Cb²` is used up to node `i₁`, and an injection
bound at `1/8` after it. -/
theorem first_run (C₁ aρ : ℝ) (hC₁ : 1 ≤ C₁) (haρ : 19 ≤ aρ) :
    ∃ C Ag 𝔪₀ : ℝ, 0 < C ∧ ∀ 𝔪 : ℝ, 𝔪₀ ≤ 𝔪 → ∀ (l : ℕ) [NeZero l], 𝔪 ^ 32 ≤ (l : ℝ) →
    ∀ (E : ℝ) (m : ℂ), 1 / C₁ ≤ m.im → FreeRoot l E (1 / 𝔪) m →
    ∀ (n : ℕ) (Ωs : Fin (n + 1) → Type)
      [∀ k, MeasurableSpace (Ωs k)] (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)]
      (g : GridNodes n), g.MeshCond ((l : ℝ) ^ 2) Ag → ∀ k₀ : ℕ, k₀ ≤ n →
    gridTime g k₀ ≤ 60 * Real.log 𝔪 →
    ∀ (kk : ℕ) (q₀ : GridSpace (Site l) n Ωs → Src l kk) (B : ℝ), 1 ≤ kk → (kk : ℝ) ≤ 𝔪 →
      0 ≤ B → B ≤ 𝔪 → Measurable[gridPast 0] q₀ →
    ∀ (C₀ Cs δ θ R : ℝ) (i₁ : ℕ) (Nd : ℕ → Set (GridSpace (Site l) n Ωs)), 0 ≤ C₀ → 0 ≤ Cs →
      0 < δ → δ ≤ θ → θ ≤ 1 → 0 ≤ R → i₁ ≤ k₀ →
    let ρ := ((l : ℝ) ^ 2) ^ (-aρ)
    let V1 := ((l : ℝ) ^ 2) ^ (-(1 : ℝ))
    let dk := fun (i : ℕ) (ω : GridSpace (Site l) n Ωs) => tsDk E 𝔪 ρ m g ω i
    let Dr := fun i : ℕ => {ω : GridSpace (Site l) n Ωs |
      ∀ y, |drawAt ω i y| ≤ g.stepVarN (1 / 𝔪) i ^ (-(1 / 12 : ℝ))}
    let K := 4 * Real.exp (2 * (C * Cs)) * (C₀ + 4 * (C * Cs) + 2)
    (∀ ω, IsOrthProj (q₀ ω).2 ∧ (q₀ ω).1 * (q₀ ω).2 = (q₀ ω).1 ∧
      srcGram (clData E (1 / 𝔪) m.im (0, 0) (fun _ => m)) (q₀ ω).1 = (q₀ ω).2 ∧
      (∀ v : Fin kk → ℝ, ∑ x, ((q₀ ω).1 *ᵥ v) x ^ 2 ≤ B * ∑ j, v j ^ 2) ∧
      srcF (clData E (1 / 𝔪) m.im (0, 0) (fun _ => m)) (q₀ ω).1 ≤ C₀ * δ ^ 2) →
    (∀ i, MeasurableSet[gridPast i] (Nd i)) → (∀ i ω, ω ∈ Nd i → first_Node E 𝔪 ρ C₁ m g i ω) →
    (∀ i ω, ω ∈ Nd i → i₁ ≤ i → ∀ f : Site l → ℝ,
      ∑ x, (dk i ω).mass x * f x * ∑ z, (dk i ω).P x z * f z ≤
        1 / 8 * (∑ x, (dk i ω).mass x * f x ^ 2) + R * (∑ x, (dk i ω).mass x * |f x|) ^ 2) →
    gridTime g k₀ * V1 ≤ δ ^ 2 → gridTime g k₀ * (8 * R * (kk * m.im / 𝔪) + V1) ≤ θ →
    Real.exp (gridTime g i₁) * δ ^ 2 ≤ θ →
    ∃ (Gd : Set (GridSpace (Site l) n Ωs))
      (Pf : GridSpace (Site l) n Ωs → Matrix (Fin kk) (Fin kk) ℝ), Measurable[gridPast k₀] Pf ∧
      MeasurableSet[gridPast k₀] Gd ∧
      (∀ ω, (∀ j ≤ k₀, ω ∈ Nd j) → (∀ r < k₀, ω ∈ Dr r) →
        ∑ r ∈ Finset.range k₀, (gridTime g (r + 1) - gridTime g r) * bQty (dk r ω) ≤ Cs * δ →
        ∑ r ∈ Finset.range k₀, (gridTime g (r + 1) - gridTime g r) * bQty (dk r ω) ^ 2 ≤
          Cs * δ ^ 2 → ω ∈ Gd) ∧
      (∀ ω ∈ Gd, first_Inv (dk k₀ ω) (q₀ ω).1 (q₀ ω).2 (Pf ω)) ∧
      Integrable (Gd.indicator fun ω => srcF (dk k₀ ω) ((q₀ ω).1 * Pf ω)) (gridMeasure P) ∧
      Integrable (Gd.indicator fun ω => 1 / 4 * ((q₀ ω).2.trace - (Pf ω).trace))
        (gridMeasure P) ∧
      ∀ T : Set (GridSpace (Site l) n Ωs), MeasurableSet[gridPast 0] T →
        ∫ ω in T, Gd.indicator (fun ω => srcF (dk k₀ ω) ((q₀ ω).1 * Pf ω)) ω ∂gridMeasure P ≤
            K * θ * (gridMeasure P).real T ∧
          ∫ ω in T, Gd.indicator (fun ω => 1 / 4 * ((q₀ ω).2.trace - (Pf ω).trace)) ω
              ∂gridMeasure P ≤
            kk * (C * (K * θ + Cs * δ) + δ ^ 2) * (gridMeasure P).real T := by
  obtain ⟨Ag, 𝔪₁, hcond⟩ := first_cond C₁ aρ hC₁ haρ
  obtain ⟨C, hC, hrate⟩ := first_rate C₁ hC₁
  refine ⟨C, Ag, max 𝔪₁ 1, hC, ?_⟩
  intro 𝔪 h𝔪 l _ hl E m hY hm n Ωs _ P _ g hmesh k₀ hk₀ hs60 kk q₀ B hk hk𝔪 hB0 hB hq₀ C₀ Cs δ θ R
    i₁ Nd hC₀ hCs hδ hδθ hθ hR hi₁ ρ V1 dk Dr K hsrc hNdm hNd hinj hκ₁ hκ₂ hwin
  have h𝔪0 : 0 < 𝔪 := by linarith [(le_max_right _ _).trans h𝔪]
  have hγ : 0 < 1 / 𝔪 := by positivity
  have hYi : 0 < 1 / C₁ := by positivity
  have hY0 : 0 < m.im := by linarith
  have hk0 : (0 : ℝ) < kk := by exact_mod_cast hk
  have hρ0 : 0 ≤ ρ := Real.rpow_nonneg (by positivity) _
  have hV1 : 0 ≤ V1 := Real.rpow_nonneg (by positivity) _
  have hμ : IsProbabilityMeasure (gridMeasure (ι := Site l) P) := by
    have : IsProbabilityMeasure (stdGauss (Site l)) := by unfold stdGauss; infer_instance
    unfold gridMeasure; infer_instance
  -- step lengths, cut off at `k₀`
  obtain ⟨h, hh⟩ : ∃ h : ℕ → ℝ, h = fun i => if i < k₀ then gridTime g (i + 1) - gridTime g i
    else 0 := ⟨_, rfl⟩
  have hh1 : ∀ i < k₀, h i = gridTime g (i + 1) - gridTime g i := fun i hi => by
    rw [hh]; simp [hi]
  have hh0 : ∀ i, 0 ≤ h i := fun i => by
    rw [hh]
    simp only
    split_ifs
    · linarith [tsEvent_time_mono g (Nat.le_succ i)]
    · exact le_rfl
  obtain ⟨s, hs⟩ : ∃ s : ℕ → ℝ, s = fun i => gridTime g (min i k₀) := ⟨_, rfl⟩
  have hs0 : s 0 = 0 := by
    obtain ⟨ω⟩ : Nonempty (GridSpace (Site l) n Ωs) :=
      nonempty_of_isProbabilityMeasure (gridMeasure (ι := Site l) P)
    rw [hs]
    simp only [Nat.zero_min]
    exact (lateSteps_node0 g 1 ω).2
  have hss : ∀ i, s (i + 1) = s i + h i := fun i => by
    rw [hs]
    by_cases hi : i < k₀
    · simp only [hh1 i hi, min_eq_left hi.le, min_eq_left (Nat.succ_le_of_lt hi)]
      ring
    · have h1 : min (i + 1) k₀ = k₀ := by omega
      have h2 : min i k₀ = k₀ := by omega
      simp only [hh, hi, ite_false, h1, h2, add_zero]
  have hsk : s k₀ = gridTime g k₀ := by rw [hs]; simp
  have hsi : s i₁ = gridTime g i₁ := by rw [hs]; simp [min_eq_left hi₁]
  have hsum : ∑ i ∈ Finset.range k₀, h i = s k₀ := by
    have : ∀ m, ∑ i ∈ Finset.range m, h i = s m := by
      intro m
      induction m with
      | zero => simp [hs0]
      | succ m ih => rw [Finset.sum_range_succ, ih, hss]
    exact this k₀
  have hnn : 0 ≤ s k₀ := by rw [hsk]; exact tsEvent_time_nonneg g k₀
  -- the good histories
  obtain ⟨b₀, hb₀⟩ : ∃ b₀ : ℕ → GridSpace (Site l) n Ωs → ℝ, b₀ = fun i ω => bQty (dk i ω) :=
    ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G : ℕ → Set (GridSpace (Site l) n Ωs),
      G = first_Good k₀ Nd Dr b₀ h (Cs * δ) (Cs * δ ^ 2) := ⟨_, rfl⟩
  have hGN : ∀ i, ∀ ω ∈ G i, ω ∈ Nd i := fun i ω hω => by
    rw [hG] at hω
    exact (hω.2 i le_rfl).1
  have hGs : ∀ i, ∀ ω ∈ G (i + 1), ω ∈ G i ∧ ω ∈ Dr i ∧ i < k₀ := fun i ω hω => by
    rw [hG] at hω ⊢
    exact first_Good_succ hω
  have hok : ∀ i j : ℕ, i ≤ j → @TsEvent_DatOK l _ (GridSpace (Site l) n Ωs) (gridPast j)
      (fun ω => dk i ω) (1 / ((1 / 𝔪) * m.im)) (m.im ^ 2 * remVar (1 / 𝔪) (gridTime g i)) :=
    fun i j hij => tsEvent_dk_ok E 𝔪 ρ m g hij
  have hbm : ∀ i j : ℕ, i ≤ j → Measurable[gridPast j] (b₀ i) := fun i j hij => by
    rw [hb₀]
    exact @tsEvent_bQty_meas l _ _ (gridPast j) _ _ _ (hok i j hij)
  have hDrm : ∀ i j : ℕ, i < j → MeasurableSet[gridPast j] (Dr i) := fun i j hij => by
    let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast j
    have : Dr i = ⋂ y, {ω | |drawAt ω i y| ≤ g.stepVarN (1 / 𝔪) i ^ (-(1 / 12 : ℝ))} := by
      ext ω
      simp [Dr]
    rw [this]
    exact MeasurableSet.iInter fun y =>
      measurableSet_le (continuous_abs.measurable.comp (tsEventMeas_draw hij y)) measurable_const
  have hGm : ∀ i, MeasurableSet[gridPast i] (G i) := fun i => by
    let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast i
    have e : G i = {ω | i ≤ k₀} ∩ ⋂ j ∈ Finset.range (i + 1), (Nd j ∩
        ((⋂ r ∈ Finset.range j, Dr r) ∩
          ({ω | ∑ r ∈ Finset.range (j + 1), h r * b₀ r ω ≤ Cs * δ} ∩
            {ω | ∑ r ∈ Finset.range (j + 1), h r * b₀ r ω ^ 2 ≤ Cs * δ ^ 2}))) := by
      ext ω
      simp only [hG, first_Good, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter,
        Finset.mem_range, Nat.lt_succ_iff]
    rw [e]
    refine (MeasurableSet.const _).inter (Finset.measurableSet_biInter _ fun j hj => ?_)
    have hji : j ≤ i := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    refine (gridPast_mono hji _ (hNdm j)).inter
      ((Finset.measurableSet_biInter _ fun r hr => ?_).inter
        ((measurableSet_le (Finset.measurable_sum _ fun r hr => ?_) measurable_const).inter
        (measurableSet_le (Finset.measurable_sum _ fun r hr => ?_) measurable_const)))
    · exact hDrm r i (lt_of_lt_of_le (Finset.mem_range.1 hr) hji)
    · exact (hbm r i (by have := Finset.mem_range.1 hr; omega)).const_mul _
    · exact ((hbm r i (by have := Finset.mem_range.1 hr; omega)).pow_const 2).const_mul _
  -- positive solutions
  have hroot : ∀ i, ∀ ω ∈ G i, RootState (dk i ω) ∧ SrcRoot (dk i ω) := fun i ω hω =>
    first_root hγ hY0 (tsEventMeas_root E (1 / 𝔪) ρ m g ω i (hNd i ω (hGN i ω hω)).1)
  -- the projections
  obtain ⟨Q, hQ⟩ : ∃ Q : ℕ → GridSpace (Site l) n Ωs → Matrix (Fin kk) (Fin kk) ℝ,
      Q = fun i ω => srcRun (1 / 2) 2 (fun j => dk j ω) (q₀ ω) i := ⟨_, rfl⟩
  have hQ0 : ∀ ω, Q 0 ω = (q₀ ω).2 := fun ω => by rw [hQ]; rfl
  have hQs : ∀ i ω, Q (i + 1) ω =
      srcDel (1 / 2) 2 (srcGram (dk (i + 1) ω) ((q₀ ω).1 * Q i ω)) (Q i ω) := fun i ω => by
    rw [hQ]; rfl
  have hq₀m : ∀ i, Measurable[gridPast i] q₀ := fun i =>
    hq₀.mono (gridPast_mono (Nat.zero_le i)) le_rfl
  have hQm : ∀ i, Measurable[gridPast i] (Q i) := by
    intro i
    induction i with
    | zero =>
      have : Q 0 = fun ω => (q₀ ω).2 := funext hQ0
      rw [this]
      exact measurable_snd.comp hq₀
    | succ i ih =>
      let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast (i + 1)
      have : Q (i + 1) = fun ω =>
          srcDel (1 / 2) 2 (srcGram (dk (i + 1) ω) ((q₀ ω).1 * Q i ω)) (Q i ω) := funext (hQs i)
      rw [this]
      have h1 : Measurable (Q i) := ih.mono (gridPast_mono (Nat.le_succ i)) le_rfl
      have h2 := first_gram_meas (hok (i + 1) (i + 1) le_rfl)
        (first_mulR_meas (measurable_fst.comp (hq₀m (i + 1))) h1)
      exact (srcOps_measurable (kk := kk) (1 / 2) 2 0).1.comp (h2.prodMk h1)
  -- the state at node zero
  have hd0 : ∀ ω ∈ G 0, dk 0 ω = clData E (1 / 𝔪) m.im (0, 0) (fun _ => m) := fun ω hω => by
    have h1 := (hNd 0 ω (hGN 0 ω hω)).1
    obtain ⟨h2, h3⟩ := lateSteps_node0 g (1 / 𝔪) ω
    simp only [dk, tsDk]
    rw [lateSteps_path0 E (1 / 𝔪) ρ hγ hρ0 m hm g ω h1, h2, h3]
  have hinv : ∀ i, ∀ ω ∈ G i, first_Inv (dk i ω) (q₀ ω).1 (q₀ ω).2 (Q i ω) := by
    intro i
    induction i with
    | zero =>
      intro ω hω
      obtain ⟨h1, h2, h3, -, -⟩ := hsrc ω
      rw [hQ0, hd0 ω hω]
      refine ⟨h1, h1.2, fun v => ?_⟩
      rw [h2, h3]
      have h4 : v ⬝ᵥ ((q₀ ω).2 *ᵥ v) = ∑ j, ((q₀ ω).2 *ᵥ v) j ^ 2 := by
        have : ((q₀ ω).2 *ᵥ v) ⬝ᵥ ((q₀ ω).2 *ᵥ v) = v ⬝ᵥ ((q₀ ω).2 *ᵥ v) := by
          rw [dotProduct_mulVec, ← mulVec_transpose, h1.1.eq, mulVec_mulVec, h1.2, dotProduct_comm]
        rw [← this]
        simp only [dotProduct, sq]
      have h5 : 0 ≤ ∑ j, ((q₀ ω).2 *ᵥ v) j ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      rw [h4]
      constructor <;> linarith
    | succ i ih =>
      intro ω hω
      obtain ⟨h1, h2, -⟩ := ih ω (hGs i ω hω).1
      rw [hQs]
      exact (first_del (hroot (i + 1) ω hω).1 h1 h2).1
  have hSQ : ∀ i, ∀ ω ∈ G i, ∀ v : Fin kk → ℝ,
      ∑ x, (((q₀ ω).1 * Q i ω) *ᵥ v) x ^ 2 ≤ B * ∑ j, v j ^ 2 := fun i ω hω v => by
    rw [← mulVec_mulVec]
    exact ((hsrc ω).2.2.2.1 _).trans
      (mul_le_mul_of_nonneg_left (first_proj_le (hinv i ω hω).1 v) hB0)
  have htr : ∀ i, ∀ ω ∈ G i, 0 ≤ (q₀ ω).2.trace - (Q i ω).trace ∧
      (q₀ ω).2.trace - (Q i ω).trace ≤ kk := fun i ω hω => by
    obtain ⟨h1, h2, -⟩ := hinv i ω hω
    rw [← first_rank h1.2, ← first_rank (hsrc ω).1.2]
    have h3 : (Q i ω).rank ≤ (q₀ ω).2.rank := by
      conv_lhs => rw [← h2]
      exact rank_mul_le_left _ _
    have h4 : (q₀ ω).2.rank ≤ kk := by simpa using rank_le_width (q₀ ω).2
    have h3' : ((Q i ω).rank : ℝ) ≤ (q₀ ω).2.rank := by exact_mod_cast h3
    have h4' : ((q₀ ω).2.rank : ℝ) ≤ kk := by exact_mod_cast h4
    have h5 : (0 : ℝ) ≤ (Q i ω).rank := Nat.cast_nonneg _
    constructor <;> linarith
  -- the processes
  obtain ⟨X, hX⟩ : ∃ X : ℕ → GridSpace (Site l) n Ωs → ℝ,
      X = fun i => (G i).indicator fun ω => srcF (dk i ω) ((q₀ ω).1 * Q i ω) := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W : ℕ → GridSpace (Site l) n Ωs → ℝ,
      W = fun i => (G i).indicator fun ω => 1 / 4 * ((q₀ ω).2.trace - (Q i ω).trace) := ⟨_, rfl⟩
  obtain ⟨Z, hZ⟩ : ∃ Z : ℕ → GridSpace (Site l) n Ωs → ℝ,
      Z = fun i => (G i).indicator fun ω => srcH (dk i ω) ((q₀ ω).1 * Q i ω, Q i ω) +
        1 / 4 * ((q₀ ω).2.trace - (Q i ω).trace) := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ℕ → GridSpace (Site l) n Ωs → ℝ,
      b = fun i => (G i).indicator (b₀ i) := ⟨_, rfl⟩
  have hXe : ∀ i, X i = (G i).indicator fun ω => srcF (dk i ω) ((q₀ ω).1 * Q i ω) := fun i => by
    rw [hX]
  have hWe : ∀ i, W i = (G i).indicator fun ω => 1 / 4 * ((q₀ ω).2.trace - (Q i ω).trace) :=
    fun i => by rw [hW]
  have hZe : ∀ i, Z i = (G i).indicator fun ω => srcH (dk i ω) ((q₀ ω).1 * Q i ω, Q i ω) +
      1 / 4 * ((q₀ ω).2.trace - (Q i ω).trace) := fun i => by rw [hZ]
  have hbe : ∀ i, b i = (G i).indicator (b₀ i) := fun i => by rw [hb]
  have hqm : ∀ i, Measurable[gridPast i] fun ω => ((q₀ ω).1 * Q i ω, Q i ω) := fun i => by
    let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast i
    exact (first_mulR_meas (measurable_fst.comp (hq₀m i)) (hQm i)).prodMk (hQm i)
  have hX0 : ∀ i ω, 0 ≤ X i ω := fun i ω => by
    rw [hXe]
    exact Set.indicator_nonneg (fun ω hω => first_F_nonneg (hroot i ω hω).1.1.le _) ω
  have hb0 : ∀ i ω, 0 ≤ b i ω := fun i ω => by
    rw [hbe, hb₀]
    exact Set.indicator_nonneg (fun ω _ => tsEvent_bQty_nonneg _) ω
  have hXm : ∀ i, Measurable[gridPast i] (X i) := fun i => by
    let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast i
    rw [hXe]
    exact (first_F_meas (hok i i le_rfl) (measurable_fst.comp (hqm i))).indicator (hGm i)
  have htrm : ∀ i, Measurable[gridPast i] fun ω => 1 / 4 * ((q₀ ω).2.trace - (Q i ω).trace) :=
    fun i => by
    let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast i
    have h1 : ∀ M : GridSpace (Site l) n Ωs → Matrix (Fin kk) (Fin kk) ℝ, Measurable M →
        Measurable fun ω => (M ω).trace := fun M hM => by
      simp only [trace, diag_apply]
      exact Finset.measurable_sum _ fun a _ => hM.eval_matrix
    exact ((h1 _ (measurable_snd.comp (hq₀m i))).sub (h1 _ (hQm i))).const_mul _
  have hWm : ∀ i, Measurable[gridPast i] (W i) := fun i => by
    rw [hWe]
    exact (htrm i).indicator (hGm i)
  have hZm : ∀ i, Measurable[gridPast i] (Z i) := fun i => by
    let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast i
    rw [hZe]
    exact ((first_H_meas (hok i i le_rfl) (measurable_fst.comp (hqm i)) (hQm i)).add
      (htrm i)).indicator (hGm i)
  have hbm' : ∀ i, Measurable[gridPast i] (b i) := fun i => by
    rw [hbe]
    exact (hbm i i le_rfl).indicator (hGm i)
  have hWb : ∀ i ω, 0 ≤ W i ω ∧ W i ω ≤ kk := fun i ω => by
    rw [hWe]
    by_cases hω : ω ∈ G i
    · simp only [Set.indicator_of_mem hω]
      obtain ⟨h1, h2⟩ := htr i ω hω
      constructor <;> linarith
    · simp only [Set.indicator_of_notMem hω]
      exact ⟨le_rfl, hk0.le⟩
  have hWi : ∀ i, Integrable (W i) (gridMeasure P) := fun i =>
    Integrable.of_bound ((hWm i).mono (gridPast_le i) le_rfl).aestronglyMeasurable kk
      (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hWb i ω).1]
        exact (hWb i ω).2)
  -- one step of the grid
  have hone : ∀ i < k₀, _ := fun i hi => hcond 𝔪 ((le_max_left _ _).trans h𝔪) l hl E m hY n Ωs P g
    hmesh i (by omega) ((tsEvent_time_mono g (by omega)).trans hs60) kk (G i)
    (fun ω => ((q₀ ω).1 * Q i ω, Q i ω)) B hk hk𝔪 hB0 hB (hGm i) (hqm i)
    fun ω hω => ⟨hNd i ω (hGN i ω hω), (hinv i ω hω).1, hSQ i ω hω⟩
  have hXle : ∀ i < k₀, ∀ ω, X (i + 1) ω ≤ (G i ∩ Dr i).indicator
      (fun ω => srcF (dk (i + 1) ω) ((q₀ ω).1 * Q i ω)) ω := fun i hi ω => by
    rw [hXe]
    by_cases hω : ω ∈ G (i + 1)
    · obtain ⟨h1, h2, -⟩ := hGs i ω hω
      obtain ⟨h3, h4, -⟩ := hinv i ω h1
      rw [Set.indicator_of_mem hω, Set.indicator_of_mem (show ω ∈ G i ∩ Dr i from ⟨h1, h2⟩),
        hQs]
      exact (first_del (hroot (i + 1) ω hω).1 h3 h4).2.2
    · rw [Set.indicator_of_notMem hω]
      refine Set.indicator_nonneg (fun ω _ => first_F_nonneg ?_ _) ω
      exact mul_nonneg (sq_nonneg _) (mul_nonneg hγ.le (Real.exp_pos _).le)
  have hZle : ∀ i < k₀, ∀ ω, Z (i + 1) ω ≤ (G i ∩ Dr i).indicator
      (fun ω => srcH (dk (i + 1) ω) ((q₀ ω).1 * Q i ω, Q i ω)) ω + W i ω := fun i hi ω => by
    rw [hZe]
    by_cases hω : ω ∈ G (i + 1)
    · obtain ⟨h1, h2, -⟩ := hGs i ω hω
      obtain ⟨h3, h4, -⟩ := hinv i ω h1
      have h5 := (first_del (S := (q₀ ω).1) (hroot (i + 1) ω hω).1 h3 h4).2.1
      rw [← hQs] at h5
      rw [hWe]
      simp only [Set.indicator_of_mem hω, Set.indicator_of_mem h1,
        Set.indicator_of_mem (show ω ∈ G i ∩ Dr i from ⟨h1, h2⟩)]
      linarith
    · rw [Set.indicator_of_notMem hω]
      exact add_nonneg (Set.indicator_nonneg (fun ω _ => first_H_nonneg _ _) ω) (hWb i ω).1
  have hZ0 : ∀ i ω, 0 ≤ Z i ω := fun i ω => by
    rw [hZe]
    exact Set.indicator_nonneg (fun ω hω => add_nonneg (first_H_nonneg _ _)
      (mul_nonneg (by norm_num) (htr i ω hω).1)) ω
  have hX00 : ∀ ω, X 0 ω ≤ C₀ * δ ^ 2 := fun ω => by
    rw [hXe]
    by_cases hω : ω ∈ G 0
    · rw [Set.indicator_of_mem hω, hd0 ω hω, hQ0, (hsrc ω).2.1]
      exact (hsrc ω).2.2.2.2
    · rw [Set.indicator_of_notMem hω]
      positivity
  have hZ00 : ∀ ω, Z 0 ω = 0 := fun ω => by
    rw [hZe]
    by_cases hω : ω ∈ G 0
    · rw [Set.indicator_of_mem hω, hd0 ω hω, hQ0, (hsrc ω).2.1]
      simp only [srcH]
      rw [(hsrc ω).2.2.1]
      simp
    · rw [Set.indicator_of_notMem hω]
  have hGe : ∀ i, k₀ < i → ∀ ω, ω ∉ G i := fun i hi ω hω => by
    rw [hG] at hω
    exact absurd hω.1 (by omega)
  have hXi : ∀ i, Integrable (X i) (gridMeasure P) := by
    intro i
    rcases i with _ | i
    · refine Integrable.of_bound ((hXm 0).mono (gridPast_le 0) le_rfl).aestronglyMeasurable
        (C₀ * δ ^ 2) (ae_of_all _ fun ω => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (hX0 0 ω)]
      exact hX00 ω
    · by_cases hi : i < k₀
      · refine (hone i hi).1.1.mono' ((hXm _).mono (gridPast_le _) le_rfl).aestronglyMeasurable
          (ae_of_all _ fun ω => ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (hX0 _ ω)]
        exact hXle i hi ω
      · have : X (i + 1) = fun _ => 0 := funext fun ω => by
          rw [hXe]
          exact Set.indicator_of_notMem (hGe (i + 1) (by omega) ω) _
        rw [this]
        exact integrable_zero _ _ _
  have hZi : ∀ i, Integrable (Z i) (gridMeasure P) := by
    intro i
    rcases i with _ | i
    · have : Z 0 = fun _ => 0 := funext hZ00
      rw [this]
      exact integrable_zero _ _ _
    · by_cases hi : i < k₀
      · refine ((hone i hi).2.1.add (hWi i)).mono'
          ((hZm _).mono (gridPast_le _) le_rfl).aestronglyMeasurable (ae_of_all _ fun ω => ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (hZ0 _ ω)]
        exact hZle i hi ω
      · have : Z (i + 1) = fun _ => 0 := funext fun ω => by
          rw [hZe]
          exact Set.indicator_of_notMem (hGe (i + 1) (by omega) ω) _
        rw [this]
        exact integrable_zero _ _ _
  -- the rates on the good histories
  have hdm : ∀ i ω, (kk : ℝ) / (dk i ω).m = kk * m.im / 𝔪 := fun i ω => by
    change (kk : ℝ) / (1 / (1 / 𝔪 * m.im)) = _
    field_simp
  have hrt : ∀ i, ∀ ω ∈ G i, _ := fun i ω hω => hrate l kk (dk i ω)
    ((q₀ ω).1 * Q i ω, Q i ω) hk (hroot i ω hω).1 (hroot i ω hω).2
    (hNd i ω (hGN i ω hω)).2.2.1 (hNd i ω (hGN i ω hω)).2.2.2 (hinv i ω hω).1
    (by simp only; rw [Matrix.mul_assoc, (hinv i ω hω).1.2])
    fun v => ((hinv i ω hω).2.2 v).2.trans
      (mul_le_mul_of_nonneg_left (first_proj_le (hinv i ω hω).1 v) (by norm_num))
  have hstep : ∀ i < k₀, ∀ (c κ : ℝ), 0 ≤ κ → (∀ ω ∈ G i,
      driftI (dk i ω) ((q₀ ω).1 * Q i ω) / (kk / (dk i ω).m) + V1 ≤
        c * srcF (dk i ω) ((q₀ ω).1 * Q i ω) +
          C * bQty (dk i ω) * Real.sqrt (srcF (dk i ω) ((q₀ ω).1 * Q i ω)) +
          C * bQty (dk i ω) ^ 2 + κ) →
      (gridMeasure P)[X (i + 1) | gridFiltration i] ≤ᵐ[gridMeasure P] fun ω => X i ω +
        h i * (c * X i ω + C * b i ω * Real.sqrt (X i ω) + C * b i ω ^ 2 + κ) := by
    intro i hi c κ hκ hc
    have h1 := condExp_mono (m := gridPast i) (hXi (i + 1)) (hone i hi).1.1
      (ae_of_all _ (hXle i hi))
    filter_upwards [h1, (hone i hi).1.2] with ω h2 h3
    refine (h2.trans h3).trans ?_
    rw [hXe, hbe, hb₀, hh1 i hi]
    by_cases hω : ω ∈ G i
    · simp only [Set.indicator_of_mem hω]
      have h4 := mul_le_mul_of_nonneg_left (hc ω hω) (hh0 i)
      rw [hh1 i hi] at h4
      linarith
    · simp only [Set.indicator_of_notMem hω]
      have h4 := mul_nonneg (hh0 i) hκ
      rw [hh1 i hi] at h4
      simpa using h4
  have hstepZ : ∀ i < k₀, (gridMeasure P)[Z (i + 1) | gridFiltration i] ≤ᵐ[gridMeasure P]
      fun ω => Z i ω + h i * (C * kk * (X i ω + b i ω) + V1) := by
    intro i hi
    have h1 := condExp_mono (m := gridPast i) (hZi (i + 1)) ((hone i hi).2.1.add (hWi i))
      (ae_of_all _ (hZle i hi))
    have h2 := condExp_add (m := gridPast i) (hone i hi).2.1 (hWi i)
    have h3 := condExp_of_stronglyMeasurable (gridPast_le i) (hWm i).stronglyMeasurable (hWi i)
    filter_upwards [h1, h2, (hone i hi).2.2] with ω h4 h5 h6
    refine h4.trans ?_
    rw [h5, Pi.add_apply, h3]
    refine (add_le_add_left h6 _).trans ?_
    rw [hXe, hZe, hWe, hbe, hb₀, hh1 i hi]
    by_cases hω : ω ∈ G i
    · simp only [Set.indicator_of_mem hω]
      have h7 := mul_le_mul_of_nonneg_left (add_le_add_left (hrt i ω hω).2.1 V1) (hh0 i)
      rw [hh1 i hi] at h7
      linarith
    · simp only [Set.indicator_of_notMem hω]
      have h7 := mul_nonneg (hh0 i) hV1
      rw [hh1 i hi] at h7
      simpa using h7
  have hsums := fun ω => first_Good_sum (k₀ := k₀) (Nd := Nd) (Dr := Dr) (b := b₀) (h := h)
    (B₁ := Cs * δ) (B₂ := Cs * δ ^ 2) (by positivity) (by positivity) ω k₀
  rw [← hG] at hsums
  have hb1 : ∀ ω, ∑ i ∈ Finset.range k₀, h i * b i ω ≤ Cs * δ := fun ω => by
    rw [hb]; exact (hsums ω).1
  have hb2 : ∀ ω, ∑ i ∈ Finset.range k₀, h i * b i ω ^ 2 ≤ Cs * δ ^ 2 := fun ω => by
    rw [hb]; exact (hsums ω).2
  have hκ₂0 : 0 ≤ 8 * R * (kk * m.im / 𝔪) + V1 := by positivity
  have hmono : gridTime g i₁ ≤ gridTime g k₀ := tsEvent_time_mono g hi₁
  have hwindows := first_windows (gridMeasure P) gridFiltration k₀ i₁ hi₁ X b h s C C₀ Cs δ θ V1
    (8 * R * (kk * m.im / 𝔪) + V1) hC.le hC₀ hδ hδθ hθ hV1 hκ₂0 hh0 hs0 hss hX0
    (fun i => (hXm i).stronglyMeasurable) hXi (fun i => (hbm' i).stronglyMeasurable) hb0 hb1 hb2
    (fun i hi => by
      have := hstep i (by omega) 1 V1 hV1 fun ω hω => by
        rw [one_mul]
        exact add_le_add_left (hrt i ω hω).1 V1
      simpa only [one_mul] using this)
    (fun i hi hi' => hstep i hi' (-(3 / 4)) _ hκ₂0 fun ω hω => by
      have h1 := (hrt i ω hω).2.2 R hR (hinj i ω (hGN i ω hω) hi)
      rw [hdm] at h1 ⊢
      linarith)
    hX00 (by rw [hsi]; exact (mul_le_mul_of_nonneg_right hmono hV1).trans hκ₁)
    (by rw [hsk]; exact hκ₂) (by rw [hsi]; exact hwin)
  refine ⟨G k₀, Q k₀, hQm k₀, hGm k₀, fun ω h1 h2 h3 h4 => ?_, hinv k₀, ?_, ?_, fun T hT => ?_⟩
  · rw [hG]
    have hpart : ∀ (u : ℕ → ℝ), (∀ i, 0 ≤ u i) → ∀ j ≤ k₀, ∑ r ∈ Finset.range (j + 1), h r * u r ≤
        ∑ r ∈ Finset.range k₀, (gridTime g (r + 1) - gridTime g r) * u r := fun u hu j hj => by
      have e1 : ∑ r ∈ Finset.range (k₀ + 1), h r * u r =
          ∑ r ∈ Finset.range k₀, (gridTime g (r + 1) - gridTime g r) * u r := by
        rw [Finset.sum_range_succ]
        have : h k₀ = 0 := by rw [hh]; simp
        rw [this, zero_mul, add_zero]
        exact Finset.sum_congr rfl fun r hr => by rw [hh1 r (Finset.mem_range.1 hr)]
      rw [← e1]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
        fun r _ _ => mul_nonneg (hh0 r) (hu r)
    refine ⟨le_rfl, fun j hj => ⟨h1 j hj, fun r hr => h2 r (by omega), ?_, ?_⟩⟩
    · rw [hb₀]
      exact (hpart (fun r => bQty (dk r ω)) (fun r => tsEvent_bQty_nonneg _) j hj).trans h3
    · rw [hb₀]
      exact (hpart (fun r => bQty (dk r ω) ^ 2) (fun r => sq_nonneg _) j hj).trans h4
  · have := hXi k₀
    rw [hXe] at this
    exact this
  · have := hWi k₀
    rw [hWe] at this
    exact this
  · obtain ⟨h1, h2⟩ := hwindows T hT
    refine ⟨?_, ?_⟩
    · rw [hXe] at h1
      exact h1
    · have h3 := first_tele (gridMeasure P) gridFiltration k₀ Z X b h (C * kk) V1 (Cs * δ)
        (gridTime g k₀) (by positivity) hV1 hh0 hZi hXi (fun i => (hbm' i).stronglyMeasurable) hb0
        hb1 (by rw [hsum, hsk]) hstepZ T hT
      have h4 : ∫ ω in T, W k₀ ω ∂gridMeasure P ≤ ∫ ω in T, Z k₀ ω ∂gridMeasure P := by
        refine setIntegral_mono (hWi k₀).integrableOn (hZi k₀).integrableOn fun ω => ?_
        rw [hWe, hZe]
        by_cases hω : ω ∈ G k₀
        · simp only [Set.indicator_of_mem hω]
          linarith [first_H_nonneg (dk k₀ ω) ((q₀ ω).1 * Q k₀ ω, Q k₀ ω)]
        · simp only [Set.indicator_of_notMem hω, le_refl]
      have h5 : ∫ ω in T, Z 0 ω ∂gridMeasure P = 0 := by simp [hZ00]
      have hμT : 0 ≤ (gridMeasure P).real T := measureReal_nonneg
      have h6 : C * kk * (∫ ω in T, ∑ i ∈ Finset.range k₀, h i * X i ω ∂gridMeasure P +
          Cs * δ * (gridMeasure P).real T) ≤
          C * kk * (K * θ * (gridMeasure P).real T + Cs * δ * (gridMeasure P).real T) := by
        gcongr
      have h7 : gridTime g k₀ * V1 * (gridMeasure P).real T ≤
          kk * δ ^ 2 * (gridMeasure P).real T := by
        refine mul_le_mul_of_nonneg_right (hκ₁.trans ?_) hμT
        exact le_mul_of_one_le_left (sq_nonneg _) (by exact_mod_cast hk)
      have h8 : ∫ ω in T, W k₀ ω ∂gridMeasure P ≤
          kk * (C * (K * θ + Cs * δ) + δ ^ 2) * (gridMeasure P).real T := by
        rw [h5] at h3
        linarith
      rw [hWe] at h8
      exact h8

end Run

end Anderson2D.Stage
