module

public import AndersonEdge.Leg.Record
public import AndersonEdge.Leg.Cells

/-!
# The empirical error and the cell masses

§15.3 [sub:continuation-3]: the empirical error on the eligible squares is at most
`e_i + C_D√(p/u)`, and the cell masses are bounded above and below. The real part of `m₀` does not
occur.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Probe Anderson2D.Warm

noncomputable section

namespace AndersonEdge

/-! ### One square -/

section Square

open Anderson2D.Spatial

/-- A capped telescoping bound for a left Riemann sum of `e^{κS}`: when every counted step ends
below the cap, `∑ e^{κS_j}(S_{j+1} − S_j) ≤ C/κ`. -/
private theorem empirical_riemann (S : ℕ → ℝ) (hS : Monotone S) {κ C : ℝ} (hκ : 0 < κ) (hC : 0 ≤ C)
    (c : ℕ → Prop) [DecidablePred c] (hc : ∀ j, c j → Real.exp (κ * S (j + 1)) ≤ C) (N : ℕ) :
    ∑ j ∈ Finset.range N, (if c j then Real.exp (κ * S j) * (S (j + 1) - S j) else 0) ≤
      C / κ := by
  set E : ℕ → ℝ := fun j => min (Real.exp (κ * S j)) C with hEdef
  have hE : Monotone E := fun a b h =>
    min_le_min_right _ (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (hS h) hκ.le))
  have hterm : ∀ j, (if c j then Real.exp (κ * S j) * (S (j + 1) - S j) else 0) ≤
      (E (j + 1) - E j) / κ := by
    intro j
    split_ifs with h
    · have h1 := hc j h
      have h0 : Real.exp (κ * S j) ≤ C :=
        (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (hS (Nat.le_succ j)) hκ.le)).trans h1
      simp only [hEdef, min_eq_left h1, min_eq_left h0]
      rw [le_div_iff₀ hκ]
      have h2 := Real.add_one_le_exp (κ * (S (j + 1) - S j))
      have he : Real.exp (κ * S (j + 1)) =
          Real.exp (κ * S j) * Real.exp (κ * (S (j + 1) - S j)) := by
        rw [← Real.exp_add]; ring_nf
      rw [he]
      nlinarith [Real.exp_pos (κ * S j)]
    · exact div_nonneg (sub_nonneg.2 (hE (Nat.le_succ j))) hκ.le
  calc _ ≤ ∑ j ∈ Finset.range N, (E (j + 1) - E j) / κ := Finset.sum_le_sum fun j _ => hterm j
    _ = (E N - E 0) / κ := by rw [← Finset.sum_div, Finset.sum_range_sub]
    _ ≤ C / κ := by
        refine div_le_div_of_nonneg_right ?_ hκ.le
        have h1 : E N ≤ C := min_le_right _ _
        have h2 : 0 ≤ E 0 := le_min (Real.exp_pos _).le hC
        linarith

/-- Conditional Azuma with an upper bound `S₀ > 0` on `∑_{j<K} c_j²`:
`P(A ∩ {max_{j ≤ K}|Y_j| ≥ r}) ≤ 2e^{−r²/(2S₀)} P(A)`. -/
private theorem empirical_azuma {ι : Type} [Fintype ι] {n : ℕ} {Ωs : Fin (n + 1) → Type}
    [∀ k, MeasurableSpace (Ωs k)] (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)]
    (k₀ K : ℕ) (Y : ℕ → GridSpace ι n Ωs → ℝ) (c : ℕ → ℝ) (A : Set (GridSpace ι n Ωs))
    (hY : ∀ j, Measurable[gridPast (k₀ + j)] (Y j)) (hY0 : ∀ ω, Y 0 ω = 0)
    (hc : ∀ j ω, |Y (j + 1) ω - Y j ω| ≤ c j)
    (hmean : ∀ j, (gridMeasure P)[fun ω => Y (j + 1) ω - Y j ω | gridPast (k₀ + j)]
      =ᵐ[gridMeasure P] 0)
    (hA : MeasurableSet[gridPast k₀] A) {S0 r : ℝ} (hS : ∑ j ∈ Finset.range K, c j ^ 2 ≤ S0)
    (hr : 0 < r) :
    (gridMeasure P).real (A ∩ {ω | ∃ j ≤ K, r ≤ |Y j ω|}) ≤
      2 * Real.exp (-r ^ 2 / (2 * S0)) * (gridMeasure P).real A := by
  have hA0 : 0 ≤ (gridMeasure P).real A := measureReal_nonneg
  by_cases hz : ∑ j ∈ Finset.range K, c j ^ 2 = 0
  · have hc0 : ∀ j < K, c j = 0 := fun j hj =>
      pow_eq_zero_iff (n := 2) (by norm_num) |>.1
        ((Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg (c i)).1 hz j
          (Finset.mem_range.2 hj))
    have hYz : ∀ j ≤ K, ∀ ω, Y j ω = 0 := by
      intro j
      induction j with
      | zero => exact fun _ ω => hY0 ω
      | succ j ih =>
        intro hj ω
        have h1 := hc j ω
        rw [hc0 j (by omega)] at h1
        have h2 : Y (j + 1) ω - Y j ω = 0 := abs_nonpos_iff.1 h1
        rw [ih (by omega) ω] at h2
        linarith
    have hempty : A ∩ {ω | ∃ j ≤ K, r ≤ |Y j ω|} = ∅ := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
        not_and, not_exists]
      intro _ j hj hrj
      rw [hYz j hj ω, abs_zero] at hrj
      linarith
    rw [hempty, measureReal_empty]
    positivity
  · have hpos : 0 < ∑ j ∈ Finset.range K, c j ^ 2 :=
      lt_of_le_of_ne (Finset.sum_nonneg fun i _ => sq_nonneg (c i)) (Ne.symm hz)
    refine (grid_condAzuma ι n Ωs P k₀ K Y c A hY hY0 hc hmean hA r hr).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ hA0
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by norm_num)
    rw [neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left (sq_nonneg r) (by positivity) (by linarith)

/-- §15.3 [sub:continuation-3], one square of side `R ≥ 1` with corner `o`: the level
`θ = K²(p/u)R²` is crossed by `‖1_U X‖₂²` at some node `t ≤ τ` with `ρ₀ℓ_t ≤ R` with conditional
probability at most `4e^{−κp}`, if the elapsed time up to `τ` is at most `p`. -/
private theorem empirical_square (Cs ρ₀ κ K2 p : ℝ) (hCs : 0 < Cs) (hρ₀ : 0 < ρ₀)
    (hκ : 0 < κ) (hK2ge : 24 * Cs ≤ K2) (hK2 : K2 * ρ₀ ^ 2 = 8 * Cs * κ)
    {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]
    (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (g : GridNodes n)
    (γ m x Ng : ℝ) (k₀ : ℕ) (X : GridSpace (Site l) n Ωs → ℕ → Site l → ℂ)
    (τ : GridSpace (Site l) n Ωs → ℕ) (dr dd ee : ℕ → GridSpace (Site l) n Ωs → ℝ)
    (a : ℕ → GridSpace (Site l) n Ωs → Site l → ℝ) (ddc : ℕ → ℝ)
    (A : Set (GridSpace (Site l) n Ωs)) (o : Site l) (R : ℕ) (hR : 1 ≤ R)
    (hγ : 0 < γ) (hm0 : 0 < m) (hmN : m ≤ Ng) (hN1 : 1 ≤ Ng) (hp1 : 1 ≤ p) (hpN : p ≤ Ng)
    (hKp : K2 * (p / m) ≤ 1) (hκN : κ ≤ 12 * Cs ^ 2 * Ng) (hNCs : 1 ≤ 5 * Cs * Ng)
    (htime : ∀ ω, gridTime g (k₀ + τ ω) - gridTime g k₀ ≤ p)
    (hτ : ∀ j, MeasurableSet[gridPast (k₀ + j)] {ω | τ ω ≤ j}) (hτn : ∀ ω, k₀ + τ ω ≤ n)
    (hA : MeasurableSet[gridPast k₀] A) (hX0 : ∀ ω, X ω 0 = 0)
    (hXm : ∀ j b, Measurable[gridPast (k₀ + j)] fun ω => X ω j b)
    (ham : ∀ j y, Measurable[gridPast (k₀ + j)] fun ω => a j ω y)
    (hddm : ∀ j, Measurable[gridPast (k₀ + j + 1)] (dd j))
    (hdd0 : ∀ j, (gridMeasure P)[dd j | gridPast (k₀ + j)] =ᵐ[gridMeasure P] 0)
    (hddc : ∀ j ω, |dd j ω| ≤ ddc j) (hddsum : ∑ j ∈ Finset.range n, ddc j ^ 2 ≤ (Ng ^ 16)⁻¹)
    (hstep : ∀ ω ∈ A, ∀ j < τ ω, ρ₀ * ellAt m (gridTime g (k₀ + j + 1)) ≤ R →
        (∑ b ∈ sqrW o.1 o.2 R, ‖X ω (j + 1) b‖ ^ 2) - ∑ b ∈ sqrW o.1 o.2 R, ‖X ω j b‖ ^ 2 =
            (gridTime g (k₀ + j + 1) - gridTime g (k₀ + j)) * dr j ω +
              boxInd x (drawAt ω (k₀ + j)) * Real.sqrt (g.stepVarN γ (k₀ + j)) *
                (∑ y, a j ω y * drawAt ω (k₀ + j) y) + dd j ω + ee j ω ∧
          |dr j ω| ≤
            Cs * ((R : ℝ) ^ 2 + Real.sqrt (∑ b ∈ sqrW o.1 o.2 R, ‖X ω j b‖ ^ 2) * R) / m ∧
          g.stepVarN γ (k₀ + j) * ∑ y, a j ω y ^ 2 ≤
            Cs * (∑ b ∈ sqrW o.1 o.2 R, ‖X ω j b‖ ^ 2) * ellAt m (gridTime g (k₀ + j)) ^ 2 /
              m * (gridTime g (k₀ + j + 1) - gridTime g (k₀ + j)))
    (hee : ∀ ω ∈ A, ∑ j ∈ Finset.range (τ ω), |ee j ω| ≤ (Ng ^ 16)⁻¹) :
    (gridMeasure P).real (A ∩ {ω | ∃ t ≤ τ ω,
      ρ₀ * ellAt m (gridTime g (k₀ + t)) ≤ R ∧
        K2 * (p / m) * (R : ℝ) ^ 2 < ∑ b ∈ sqrW o.1 o.2 R, ‖X ω t b‖ ^ 2}) ≤
      4 * Real.exp (-κ * p) * (gridMeasure P).real A := by
  classical
  have : IsProbabilityMeasure (stdGauss (Site l)) := by unfold stdGauss; infer_instance
  have : IsProbabilityMeasure (gridMeasure (ι := Site l) P) := by
    unfold gridMeasure; infer_instance
  have hNg0 : 0 < Ng := by linarith
  have hK2pos : 0 < K2 := by linarith
  have hR1 : (1 : ℝ) ≤ R := Nat.one_le_cast.2 hR
  have hθ0 : 0 < K2 * (p / m) * (R : ℝ) ^ 2 := by positivity
  have hθR : K2 * (p / m) * (R : ℝ) ^ 2 ≤ (R : ℝ) ^ 2 := by
    have := mul_le_mul_of_nonneg_right hKp (sq_nonneg (R : ℝ))
    rwa [one_mul] at this
  have hell : ∀ {i j : ℕ}, i ≤ j → ellAt m (gridTime g i) ≤ ellAt m (gridTime g j) := fun hij => by
    unfold ellAt
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.2 (by linarith [empiricalStep_time_mono g hij])) hm0.le
  have hZm : ∀ j, Measurable[gridPast (k₀ + j)]
      fun ω => ∑ b ∈ sqrW o.1 o.2 R, ‖X ω j b‖ ^ 2 := fun j =>
    Finset.measurable_sum _ fun b _ => (measurable_norm.pow_const 2).comp (hXm j b)
  -- the truncated coefficients, indexed by absolute nodes
  obtain ⟨at', hat'⟩ : ∃ at' : ℕ → GridSpace (Site l) n Ωs → Site l → ℝ, at' = fun j' ω y =>
      if k₀ ≤ j' then (if ω ∈ A ∧ j' - k₀ < τ ω ∧
        ∑ b ∈ sqrW o.1 o.2 R, ‖X ω (j' - k₀) b‖ ^ 2 ≤ K2 * (p / m) * (R : ℝ) ^ 2 ∧
        ρ₀ * ellAt m (gridTime g (k₀ + (j' - k₀) + 1)) ≤ R then a (j' - k₀) ω y else 0)
      else 0 := ⟨_, rfl⟩
  have hat_k : ∀ j ω y, at' (k₀ + j) ω y = if ω ∈ A ∧ j < τ ω ∧
      ∑ b ∈ sqrW o.1 o.2 R, ‖X ω j b‖ ^ 2 ≤ K2 * (p / m) * (R : ℝ) ^ 2 ∧
      ρ₀ * ellAt m (gridTime g (k₀ + j + 1)) ≤ R then a j ω y else 0 := by
    intro j ω y
    rw [hat']
    simp only [Nat.le_add_right, ite_true, Nat.add_sub_cancel_left]
  have hatm : ∀ j' y, Measurable[gridPast j'] fun ω => at' j' ω y := by
    intro j' y
    by_cases hj : k₀ ≤ j'
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hj
      simp only [hat_k]
      have hset : MeasurableSet[gridPast (k₀ + j)] {ω | ω ∈ A ∧ j < τ ω ∧
          ∑ b ∈ sqrW o.1 o.2 R, ‖X ω j b‖ ^ 2 ≤ K2 * (p / m) * (R : ℝ) ^ 2 ∧
          ρ₀ * ellAt m (gridTime g (k₀ + j + 1)) ≤ R} := by
        have he : {ω | ω ∈ A ∧ j < τ ω ∧
            ∑ b ∈ sqrW o.1 o.2 R, ‖X ω j b‖ ^ 2 ≤ K2 * (p / m) * (R : ℝ) ^ 2 ∧
            ρ₀ * ellAt m (gridTime g (k₀ + j + 1)) ≤ R} =
            A ∩ ({ω | τ ω ≤ j}ᶜ ∩ ({ω | ∑ b ∈ sqrW o.1 o.2 R, ‖X ω j b‖ ^ 2 ≤
              K2 * (p / m) * (R : ℝ) ^ 2} ∩
                {_ω | ρ₀ * ellAt m (gridTime g (k₀ + j + 1)) ≤ R})) := by
          ext ω
          simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_compl_iff, not_le]
        rw [he]
        exact (gridPast_mono (Nat.le_add_right k₀ j) _ hA).inter ((hτ j).compl.inter
          ((measurableSet_le (hZm j) measurable_const).inter (MeasurableSet.const _)))
      exact Measurable.ite hset (ham j y) measurable_const
    · rw [hat']
      simp only [hj, ite_false]
      exact measurable_const
  -- the bracket cap of the truncated noise
  set σsq : ℝ := Cs * (K2 * (p / m) * (R : ℝ) ^ 2) / m * ((R : ℝ) ^ 2 / ρ₀ ^ 2) with hσsq
  have hσsq0 : 0 < σsq := by positivity
  set σ : ℝ := Real.sqrt σsq with hσ
  have hσ0 : 0 < σ := Real.sqrt_pos.2 hσsq0
  have hσ2 : σ ^ 2 = σsq := Real.sq_sqrt hσsq0.le
  obtain ⟨u, hu⟩ : ∃ u : ℕ → ℕ, u = fun i => if i = 0 then k₀ else max k₀ n := ⟨_, rfl⟩
  have hu0 : u 0 = k₀ := by rw [hu]; rfl
  have hu1 : u 1 = max k₀ n := by rw [hu]; rfl
  have humono : Monotone u := by
    intro i j hij
    rw [hu]
    simp only
    split_ifs <;> omega
  have hcap : ∀ i < (1 : ℕ), ∀ ω, ∑ j' ∈ Finset.Ico (u i) (u (i + 1)),
      g.stepVarN γ j' * ∑ y, at' j' ω y ^ 2 ≤ σ ^ 2 := by
    intro i hi ω
    obtain rfl : i = 0 := by omega
    rw [zero_add, hu0, hu1, Finset.sum_Ico_eq_sum_range, hσ2]
    have hterm : ∀ j, g.stepVarN γ (k₀ + j) * ∑ y, at' (k₀ + j) ω y ^ 2 ≤
        Cs * (K2 * (p / m) * (R : ℝ) ^ 2) / m *
          (m ^ 2 * (if ρ₀ * ellAt m (gridTime g (k₀ + j + 1)) ≤ R then
            Real.exp (1 * gridTime g (k₀ + j)) *
              (gridTime g (k₀ + (j + 1)) - gridTime g (k₀ + j)) else 0)) := by
      intro j
      have e1 : gridTime g (k₀ + (j + 1)) = gridTime g (k₀ + j + 1) := rfl
      have hΔ : 0 ≤ gridTime g (k₀ + j + 1) - gridTime g (k₀ + j) :=
        sub_nonneg.2 (empiricalStep_time_mono g (Nat.le_succ _))
      simp only [hat_k, e1]
      by_cases hc : ω ∈ A ∧ j < τ ω ∧
          ∑ b ∈ sqrW o.1 o.2 R, ‖X ω j b‖ ^ 2 ≤ K2 * (p / m) * (R : ℝ) ^ 2 ∧
          ρ₀ * ellAt m (gridTime g (k₀ + j + 1)) ≤ R
      · simp only [hc, and_self, ite_true]
        have h1 := (hstep ω hc.1 j hc.2.1 hc.2.2.2).2.2
        have hell2 : ellAt m (gridTime g (k₀ + j)) ^ 2 =
            m ^ 2 * Real.exp (1 * gridTime g (k₀ + j)) := by
          unfold ellAt
          rw [mul_pow, ← Real.exp_natCast_mul, one_mul]
          congr 2
          push_cast
          ring
        refine h1.trans ?_
        calc Cs * (∑ b ∈ sqrW o.1 o.2 R, ‖X ω j b‖ ^ 2) * ellAt m (gridTime g (k₀ + j)) ^ 2 /
              m * (gridTime g (k₀ + j + 1) - gridTime g (k₀ + j))
            = Cs * (m ^ 2 * Real.exp (1 * gridTime g (k₀ + j))) / m *
                (gridTime g (k₀ + j + 1) - gridTime g (k₀ + j)) *
                  (∑ b ∈ sqrW o.1 o.2 R, ‖X ω j b‖ ^ 2) := by rw [hell2]; ring
          _ ≤ Cs * (m ^ 2 * Real.exp (1 * gridTime g (k₀ + j))) / m *
                (gridTime g (k₀ + j + 1) - gridTime g (k₀ + j)) *
                  (K2 * (p / m) * (R : ℝ) ^ 2) :=
              mul_le_mul_of_nonneg_left hc.2.2.1 (by positivity)
          _ = _ := by ring
      · simp only [hc, ite_false]
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
          Finset.sum_const_zero, mul_zero]
        have : 0 ≤ (if ρ₀ * ellAt m (gridTime g (k₀ + j + 1)) ≤ R then
            Real.exp (1 * gridTime g (k₀ + j)) *
              (gridTime g (k₀ + j + 1) - gridTime g (k₀ + j)) else 0) := by
          split_ifs
          · exact mul_nonneg (Real.exp_pos _).le hΔ
          · exact le_rfl
        positivity
    refine (Finset.sum_le_sum fun j _ => hterm j).trans ?_
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    have hriem := empirical_riemann (fun j => gridTime g (k₀ + j))
      (fun i j hij => empiricalStep_time_mono g (by omega)) one_pos
      (show (0 : ℝ) ≤ (R : ℝ) ^ 2 / (ρ₀ ^ 2 * m ^ 2) by positivity)
      (fun j => ρ₀ * ellAt m (gridTime g (k₀ + j + 1)) ≤ R) (fun j hj => by
        have h2 : (ρ₀ * ellAt m (gridTime g (k₀ + j + 1))) ^ 2 ≤ (R : ℝ) ^ 2 :=
          pow_le_pow_left₀ (by unfold ellAt; positivity) hj 2
        rw [le_div_iff₀ (by positivity), one_mul]
        have he : (ρ₀ * ellAt m (gridTime g (k₀ + j + 1))) ^ 2 =
            Real.exp (gridTime g (k₀ + (j + 1))) * (ρ₀ ^ 2 * m ^ 2) := by
          unfold ellAt
          rw [mul_pow, mul_pow, ← Real.exp_natCast_mul]
          push_cast
          ring_nf
        linarith) (max k₀ n - k₀)
    have h3 : m ^ 2 * ∑ j ∈ Finset.range (max k₀ n - k₀),
        (if ρ₀ * ellAt m (gridTime g (k₀ + j + 1)) ≤ R then
          Real.exp (1 * gridTime g (k₀ + j)) *
            (gridTime g (k₀ + (j + 1)) - gridTime g (k₀ + j)) else 0) ≤
        (R : ℝ) ^ 2 / ρ₀ ^ 2 := by
      refine (mul_le_mul_of_nonneg_left hriem (sq_nonneg m)).trans (le_of_eq ?_)
      field_simp
    exact mul_le_mul_of_nonneg_left h3 (by positivity)
  have hA' : MeasurableSet[gridPast (u 0)] A := by rw [hu0]; exact hA
  have hnoise := grid_condUnitMax (Site l) n Ωs P g γ x σ (K2 * (p / m) * (R : ℝ) ^ 2 / 2) 1 u
    at' A hγ hσ0 (by positivity) humono hatm hcap hA'
  have hexp : -(K2 * (p / m) * (R : ℝ) ^ 2 / 2) ^ 2 / (2 * σ ^ 2) = -κ * p := by
    rw [hσ2, hσsq]
    have hρ2 : ρ₀ ^ 2 ≠ 0 := by positivity
    field_simp
    linear_combination -hK2
  rw [hexp] at hnoise
  -- the second chaos
  obtain ⟨Y, hY⟩ : ∃ Y : ℕ → GridSpace (Site l) n Ωs → ℝ,
      Y = fun j ω => ∑ i ∈ Finset.range j, dd i ω := ⟨_, rfl⟩
  have hYm : ∀ j, Measurable[gridPast (k₀ + j)] (Y j) := fun j => by
    rw [hY]
    exact Finset.measurable_sum _ fun i hi =>
      (hddm i).mono (gridPast_mono (by have := Finset.mem_range.1 hi; omega)) le_rfl
  have hYinc : ∀ j ω, Y (j + 1) ω - Y j ω = dd j ω := fun j ω => by
    simp only [hY, Finset.sum_range_succ, add_sub_cancel_left]
  have hraz : 0 < 5 * Cs / Ng := by positivity
  have hazuma := empirical_azuma P k₀ n Y ddc A hYm (fun ω => by simp [hY])
    (fun j ω => by rw [hYinc]; exact hddc j ω)
    (fun j => by
      have : (fun ω => Y (j + 1) ω - Y j ω) = dd j := funext fun ω => hYinc j ω
      rw [this]; exact hdd0 j) hA hddsum hraz
  have hazexp : Real.exp (-(5 * Cs / Ng) ^ 2 / (2 * (Ng ^ 16)⁻¹)) ≤
      Real.exp (-κ * p) := by
    refine Real.exp_le_exp.2 ?_
    have he : (5 * Cs / Ng) ^ 2 / (2 * (Ng ^ 16)⁻¹) = 25 * Cs ^ 2 * Ng ^ 14 / 2 := by
      field_simp
      ring
    rw [neg_div, he, neg_mul, neg_le_neg_iff]
    have h14 : Ng ^ 2 ≤ Ng ^ 14 := pow_le_pow_right₀ hN1 (by norm_num)
    have hpκ : κ * p ≤ κ * Ng := mul_le_mul_of_nonneg_left hpN hκ.le
    have h1 : κ * Ng ≤ 12 * Cs ^ 2 * Ng * Ng := mul_le_mul_of_nonneg_right hκN (by linarith)
    have h2 : 12 * Cs ^ 2 * Ng ^ 2 ≤ 12 * Cs ^ 2 * Ng ^ 14 :=
      mul_le_mul_of_nonneg_left h14 (by positivity)
    have h3 : 0 ≤ Cs ^ 2 * Ng ^ 14 := by positivity
    have e : 12 * Cs ^ 2 * Ng * Ng = 12 * Cs ^ 2 * Ng ^ 2 := by ring
    linarith
  set θ := K2 * (p / m) * (R : ℝ) ^ 2 with hθ
  -- the decomposition
  have hsub : A ∩ {ω | ∃ t ≤ τ ω, ρ₀ * ellAt m (gridTime g (k₀ + t)) ≤ R ∧
      θ < ∑ b ∈ sqrW o.1 o.2 R, ‖X ω t b‖ ^ 2} ⊆
      (A ∩ {ω | ∃ i < (1 : ℕ), ∃ k, u i ≤ k ∧ k ≤ u (i + 1) ∧ θ / 2 ≤
        |∑ j ∈ Finset.Ico (u i) k, boxInd x (drawAt ω j) * Real.sqrt (g.stepVarN γ j) *
          ∑ y, at' j ω y * drawAt ω j y|}) ∪ (A ∩ {ω | ∃ j ≤ n, 5 * Cs / Ng ≤ |Y j ω|}) := by
    rintro ω ⟨hωA, hex⟩
    obtain ⟨htsτ, htsR, htsZ⟩ := Nat.find_spec hex
    have hmin : ∀ j < Nat.find hex, ∑ b ∈ sqrW o.1 o.2 R, ‖X ω j b‖ ^ 2 ≤ θ := by
      intro j hj
      have h := Nat.find_min hex hj
      by_contra hc
      exact h ⟨by omega, le_trans (mul_le_mul_of_nonneg_left (hell (by omega)) hρ₀.le) htsR,
        not_le.1 hc⟩
    have helig : ∀ j < Nat.find hex, ρ₀ * ellAt m (gridTime g (k₀ + j + 1)) ≤ R := fun j hj =>
      le_trans (mul_le_mul_of_nonneg_left (hell (show k₀ + j + 1 ≤ k₀ + Nat.find hex by omega))
        hρ₀.le) htsR
    generalize Nat.find hex = ts at htsτ htsR htsZ hmin helig
    have hZ0 : ∑ b ∈ sqrW o.1 o.2 R, ‖X ω 0 b‖ ^ 2 = 0 := by simp [hX0]
    have htel : ∑ b ∈ sqrW o.1 o.2 R, ‖X ω ts b‖ ^ 2 = ∑ j ∈ Finset.range ts,
        ((∑ b ∈ sqrW o.1 o.2 R, ‖X ω (j + 1) b‖ ^ 2) - ∑ b ∈ sqrW o.1 o.2 R, ‖X ω j b‖ ^ 2) := by
      rw [Finset.sum_range_sub (fun j => ∑ b ∈ sqrW o.1 o.2 R, ‖X ω j b‖ ^ 2), hZ0, sub_zero]
    have hinc : ∀ j ∈ Finset.range ts,
        (∑ b ∈ sqrW o.1 o.2 R, ‖X ω (j + 1) b‖ ^ 2) - ∑ b ∈ sqrW o.1 o.2 R, ‖X ω j b‖ ^ 2 =
          (gridTime g (k₀ + j + 1) - gridTime g (k₀ + j)) * dr j ω +
            boxInd x (drawAt ω (k₀ + j)) * Real.sqrt (g.stepVarN γ (k₀ + j)) *
              (∑ y, a j ω y * drawAt ω (k₀ + j) y) + dd j ω + ee j ω := by
      intro j hj
      have hj' := Finset.mem_range.1 hj
      exact (hstep ω hωA j (by omega) (helig j hj')).1
    rw [Finset.sum_congr rfl hinc, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_add_distrib] at htel
    have hSDD : ∑ j ∈ Finset.range ts, dd j ω = Y ts ω := by rw [hY]
    -- the drift
    have hSDb : |∑ j ∈ Finset.range ts, (gridTime g (k₀ + j + 1) - gridTime g (k₀ + j)) * dr j ω|
        ≤ 2 * Cs * p * (R : ℝ) ^ 2 / m := by
      have hdr : ∀ j ∈ Finset.range ts, |dr j ω| ≤ 2 * Cs * (R : ℝ) ^ 2 / m := by
        intro j hj
        have hj' := Finset.mem_range.1 hj
        have h1 := (hstep ω hωA j (by omega) (helig j hj')).2.1
        have hsq : Real.sqrt (∑ b ∈ sqrW o.1 o.2 R, ‖X ω j b‖ ^ 2) ≤ R := by
          calc Real.sqrt (∑ b ∈ sqrW o.1 o.2 R, ‖X ω j b‖ ^ 2) ≤ Real.sqrt θ :=
                Real.sqrt_le_sqrt (hmin j hj')
            _ ≤ Real.sqrt ((R : ℝ) ^ 2) := Real.sqrt_le_sqrt hθR
            _ = R := Real.sqrt_sq (by positivity)
        refine h1.trans ?_
        rw [div_le_div_iff_of_pos_right hm0]
        have : Real.sqrt (∑ b ∈ sqrW o.1 o.2 R, ‖X ω j b‖ ^ 2) * R ≤ (R : ℝ) * R :=
          mul_le_mul_of_nonneg_right hsq (by positivity)
        refine (mul_le_mul_of_nonneg_left (add_le_add_right this _) hCs.le).trans (le_of_eq ?_)
        ring
      have htime' : ∑ j ∈ Finset.range ts,
          (gridTime g (k₀ + j + 1) - gridTime g (k₀ + j)) ≤ p := by
        have h1 : ∑ j ∈ Finset.range ts, (gridTime g (k₀ + j + 1) - gridTime g (k₀ + j)) =
            gridTime g (k₀ + ts) - gridTime g k₀ := by
          have := Finset.sum_range_sub (fun j => gridTime g (k₀ + j)) ts
          simpa [add_assoc] using this
        rw [h1]
        have := empiricalStep_time_mono g (Nat.add_le_add_left htsτ k₀)
        have := htime ω
        linarith
      calc _ ≤ ∑ j ∈ Finset.range ts,
            |(gridTime g (k₀ + j + 1) - gridTime g (k₀ + j)) * dr j ω| :=
              Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j ∈ Finset.range ts, (gridTime g (k₀ + j + 1) - gridTime g (k₀ + j)) *
              (2 * Cs * (R : ℝ) ^ 2 / m) := by
            refine Finset.sum_le_sum fun j hj => ?_
            have hΔ : 0 ≤ gridTime g (k₀ + j + 1) - gridTime g (k₀ + j) :=
              sub_nonneg.2 (empiricalStep_time_mono g (Nat.le_succ _))
            rw [abs_mul, abs_of_nonneg hΔ]
            exact mul_le_mul_of_nonneg_left (hdr j hj) hΔ
        _ = (∑ j ∈ Finset.range ts, (gridTime g (k₀ + j + 1) - gridTime g (k₀ + j))) *
              (2 * Cs * (R : ℝ) ^ 2 / m) := by rw [Finset.sum_mul]
        _ ≤ p * (2 * Cs * (R : ℝ) ^ 2 / m) :=
            mul_le_mul_of_nonneg_right htime' (by positivity)
        _ = 2 * Cs * p * (R : ℝ) ^ 2 / m := by ring
    have hSEb : |∑ j ∈ Finset.range ts, ee j ω| ≤ (Ng ^ 16)⁻¹ := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine le_trans ?_ (hee ω hωA)
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono htsτ)
        fun _ _ _ => abs_nonneg _
    -- the noise in absolute nodes
    have hSN' : ∑ j ∈ Finset.Ico (u 0) (k₀ + ts), boxInd x (drawAt ω j) *
        Real.sqrt (g.stepVarN γ j) * ∑ y, at' j ω y * drawAt ω j y =
        ∑ j ∈ Finset.range ts, boxInd x (drawAt ω (k₀ + j)) *
          Real.sqrt (g.stepVarN γ (k₀ + j)) * (∑ y, a j ω y * drawAt ω (k₀ + j) y) := by
      rw [hu0, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' := Finset.mem_range.1 hj
      have hc : ω ∈ A ∧ j < τ ω ∧ ∑ b ∈ sqrW o.1 o.2 R, ‖X ω j b‖ ^ 2 ≤ θ ∧
          ρ₀ * ellAt m (gridTime g (k₀ + j + 1)) ≤ R :=
        ⟨hωA, by omega, hmin j hj', helig j hj'⟩
      simp only [hat_k, hc, and_self, ite_true]
    -- the thresholds
    have hthr : 5 * Cs / Ng + (Ng ^ 16)⁻¹ ≤ θ / 2 - 2 * Cs * p * (R : ℝ) ^ 2 / m := by
      have hpR : 1 ≤ p * (R : ℝ) ^ 2 := one_le_mul_of_one_le_of_one_le hp1 (one_le_pow₀ hR1)
      have h2 : 10 * Cs * (p * (R : ℝ) ^ 2) / m ≤ θ / 2 - 2 * Cs * p * (R : ℝ) ^ 2 / m := by
        have e : θ / 2 - 2 * Cs * p * (R : ℝ) ^ 2 / m =
            (K2 / 2 - 2 * Cs) * (p * (R : ℝ) ^ 2) / m := by
          rw [hθ]; field_simp
        rw [e]
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) hm0.le
      have h3 : 10 * Cs / Ng ≤ 10 * Cs * (p * (R : ℝ) ^ 2) / m := by
        rw [div_le_div_iff₀ (by linarith) hm0]
        have e1 := mul_le_mul_of_nonneg_left hmN (show 0 ≤ 10 * Cs by positivity)
        have e2 := mul_le_mul_of_nonneg_left hpR (show 0 ≤ 10 * Cs * Ng by positivity)
        linarith
      have h4 : (Ng ^ 16)⁻¹ ≤ 5 * Cs / Ng := by
        rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by linarith), one_mul]
        have h15 : Ng ≤ Ng ^ 15 := by
          calc Ng = Ng ^ 1 := (pow_one Ng).symm
            _ ≤ Ng ^ 15 := pow_le_pow_right₀ hN1 (by norm_num)
        have e : 5 * Cs * Ng ^ 16 = Ng ^ 15 * (5 * Cs * Ng) := by ring
        rw [e]
        exact h15.trans (le_mul_of_one_le_right (by positivity) hNCs)
      have : 10 * Cs / Ng = 5 * Cs / Ng + 5 * Cs / Ng := by ring
      linarith
    by_cases hcase : θ / 2 ≤ ∑ j ∈ Finset.range ts, boxInd x (drawAt ω (k₀ + j)) *
        Real.sqrt (g.stepVarN γ (k₀ + j)) * (∑ y, a j ω y * drawAt ω (k₀ + j) y)
    · refine Or.inl ⟨hωA, 0, one_pos, k₀ + ts, by rw [hu0]; omega, ?_, ?_⟩
      · rw [zero_add, hu1]
        have := hτn ω
        omega
      · rw [hSN']
        exact hcase.trans (le_abs_self _)
    · refine Or.inr ⟨hωA, ts, by have := hτn ω; omega, ?_⟩
      rw [← hSDD]
      have h1 := neg_abs_le (∑ j ∈ Finset.range ts,
        (gridTime g (k₀ + j + 1) - gridTime g (k₀ + j)) * dr j ω)
      have h2 := le_abs_self (∑ j ∈ Finset.range ts, ee j ω)
      have h3 := not_le.1 hcase
      have h4 := le_abs_self (∑ j ∈ Finset.range ts,
        (gridTime g (k₀ + j + 1) - gridTime g (k₀ + j)) * dr j ω)
      rw [htel] at htsZ
      refine le_trans ?_ (le_abs_self _)
      linarith
  -- the two events together
  have hA0 : 0 ≤ (gridMeasure P).real A := measureReal_nonneg
  refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans ?_)
  calc _ ≤ 2 * (1 : ℕ) * Real.exp (-κ * p) * (gridMeasure P).real A +
        2 * Real.exp (-κ * p) * (gridMeasure P).real A := by
        refine add_le_add hnoise (hazuma.trans ?_)
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hazexp (by norm_num)) hA0
    _ = 4 * Real.exp (-κ * p) * (gridMeasure P).real A := by push_cast; ring

/-- §15.3 [sub:continuation-3], one square along the run: the increment `ν_t − ν_0` of the
root field crosses the level `K²(p/u)R²` on a fixed square of side `R` at some node `t ≤ τ` with
`ρ₀ℓ_t ≤ R` with conditional probability at most `4e^{−κp}`. The scale `p` is a parameter; it only
has to bound the elapsed time up to `τ`. -/
private theorem empirical_run_square (q J Ac KV C8 ρ₀ κ : ℝ) (hq : 0 < q ∧ q < 1) (hJ : 1 ≤ J)
    (hA : 1 ≤ Ac) (hρ₀ : 0 < ρ₀) (hρ₁ : ρ₀ ≤ 1 / 2) (hκ : 3 ≤ κ) :
    ∃ K2 : ℝ, 0 < K2 ∧ ∀ AF : ℝ, 0 ≤ AF → ∃ N0 : ℝ, ∀ (l : ℕ) [NeZero l]
      (E γ : ℝ) (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (g : GridNodes n)
      (Ng x p : ℝ) (k₀ : ℕ) (z₀ : GridSpace (Site l) n Ωs → Site l → ℝ)
      (H0 : GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℂ)
      (G : Matrix (Site l) (Site l) ℂ → ℕ → Set (Site l → ℝ)) (τ : GridSpace (Site l) n Ωs → ℕ)
      (A : Set (GridSpace (Site l) n Ωs)) (o : Site l) (R : ℕ), 1 ≤ R →
      0 < γ → γ ≤ 1 → 1 / γ ≤ (l : ℝ) ^ 2 → N0 ≤ Ng → (l : ℝ) ^ 2 ≤ Ng →
      g.MeshCond Ng (4 * AF + 41) → 1 ≤ x →
      truncCap (Fintype.card (Site l)) n Ng (2 * AF + 19) ≤ x → x ^ 2 ≤ Ng →
      Measurable[gridPast k₀] z₀ → Measurable[gridPast k₀] H0 → (∀ ω, RealSym (H0 ω)) →
      (∀ k, MeasurableSet {p : {H : Matrix (Site l) (Site l) ℂ // RealSym H} × (Site l → ℝ) |
        p.2 ∈ G p.1.val k}) →
      (∀ ω k, G (H0 ω) k ⊆ respGuardSet' (H0 ω) E γ q J Ac KV C8 ((l : ℝ) ^ 2) 8 g k) →
      1 ≤ p → p ≤ Ng → K2 * (p / (1 / γ)) ≤ 1 →
      (∀ ω, gridTime g (k₀ + τ ω) - gridTime g k₀ ≤ p) →
      (∀ j, MeasurableSet[gridPast (k₀ + j)] {ω | τ ω ≤ j}) → (∀ ω, k₀ + τ ω ≤ n) →
      (∀ ω j, j < τ ω → (famSt g γ G x k₀ z₀ H0 ω j).1 = true ∧
        (famSt g γ G x k₀ z₀ H0 ω j).2 ∈ G (H0 ω) (k₀ + j)) →
      MeasurableSet[gridPast k₀] A →
      (∀ a, FamCap g γ x Ng AF G H0 fun H s Z => (rootField' H E γ (Z, s) a).re) →
      (∀ a, FamCap g γ x Ng AF G H0 fun H s Z => (rootField' H E γ (Z, s) a).im) →
      (gridMeasure P).real (A ∩ {ω | ∃ t ≤ τ ω, ρ₀ * ellAt (1 / γ) (gridTime g (k₀ + t)) ≤ R ∧
        K2 * (p / (1 / γ)) * (R : ℝ) ^ 2 < ∑ a ∈ sqrW o.1 o.2 R,
          ‖(famDat E γ g G x k₀ z₀ H0 ω t).ν a - (famDat E γ g G x k₀ z₀ H0 ω 0).ν a‖ ^ 2}) ≤
        4 * Real.exp (-κ * p) * (gridMeasure P).real A := by
  obtain ⟨Cs, C₁, hCs, hC₁, hstep⟩ := empiricalLineRun_step q J Ac KV C8 ρ₀ hq hJ hA hρ₀ hρ₁
  have hκ0 : 0 < κ := by linarith
  obtain ⟨K2, hK2⟩ : ∃ K2, K2 = 8 * Cs * κ / ρ₀ ^ 2 := ⟨_, rfl⟩
  have hK2pos : 0 < K2 := by rw [hK2]; positivity
  have hK2' : K2 * ρ₀ ^ 2 = 8 * Cs * κ := by rw [hK2]; field_simp
  have hK2ge : 24 * Cs ≤ K2 := by
    rw [hK2, le_div_iff₀ (by positivity)]
    have h1 : ρ₀ ^ 2 ≤ 1 := by nlinarith
    have h2 : 24 * Cs * ρ₀ ^ 2 ≤ 24 * Cs * 1 := mul_le_mul_of_nonneg_left h1 (by positivity)
    have h3 : 8 * Cs * 3 ≤ 8 * Cs * κ := mul_le_mul_of_nonneg_left hκ (by positivity)
    linarith
  refine ⟨K2, hK2pos, fun AF hAF => ⟨max 35 (max (2 * C₁ ^ 2) (max (4 * C₁)
    (max (1 / (5 * Cs)) (κ / (12 * Cs ^ 2))))), ?_⟩⟩
  intro l _ E γ n Ωs _ P _ g Ng x p k₀ z₀ H0 G τ A o₀ R₀ hR₀ hγ hγ1 hγl hN0 hlN hmesh hx hxt hxN
    hz₀ hH0 hsym hGm hGsub hp1 hpN hKp hspan hτ hτn hrun hA hcapRe hcapIm
  classical
  -- sizes
  have hN35 : 35 ≤ Ng := (le_max_left _ _).trans hN0
  have hN34 : 34 ≤ Ng := by linarith
  have hN1 : 1 ≤ Ng := by linarith
  have hNpos : 0 < Ng := by linarith
  have hC1 : 2 * C₁ ^ 2 ≤ Ng :=
    (le_max_left _ _).trans ((le_max_right _ _).trans hN0)
  have hC2 : 4 * C₁ ≤ Ng :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hN0))
  have hNCs : 1 / (5 * Cs) ≤ Ng := (le_max_left _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hN0)))
  have hNκ : κ / (12 * Cs ^ 2) ≤ Ng := (le_max_right _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hN0)))
  set d : ℝ := ((Fintype.card (Site l) : ℕ) : ℝ) with hd
  have hdl : d = (l : ℝ) ^ 2 := empiricalLineRun_card
  have hl1 : (1 : ℝ) ≤ l := Nat.one_le_cast.2 (Nat.pos_of_ne_zero (NeZero.ne l))
  have hd1 : 1 ≤ d := by rw [hdl]; exact one_le_pow₀ hl1
  have hdN : d ≤ Ng := by rw [hdl]; exact hlN
  set Pw : ℝ := Ng ^ AF with hPw
  have hP : 1 ≤ Pw := Real.one_le_rpow hN1 hAF
  have hmesh' : ∀ k, (gridTime g (k + 1) - gridTime g k) * (Ng ^ 41 * Pw ^ 4) ≤ 1 := fun k => by
    have h1 := empiricalStep_step_le_mesh g k
    have h2 : g.mesh ≤ Ng ^ (-(4 * AF + 41)) := hmesh
    calc (gridTime g (k + 1) - gridTime g k) * (Ng ^ 41 * Pw ^ 4)
        ≤ Ng ^ (-(4 * AF + 41)) * (Ng ^ 41 * Pw ^ 4) :=
          mul_le_mul_of_nonneg_right (h1.trans h2) (by positivity)
      _ = 1 := empiricalLineRun_mesh hNpos
  have hvΔ : ∀ k, 0 ≤ g.stepVarN γ k ∧
      g.stepVarN γ k ≤ gridTime g (k + 1) - gridTime g k := fun k => by
    obtain ⟨h1, h2⟩ := empiricalStep_stepVar_le g hγ.le k
    refine ⟨h1, h2.trans (mul_le_of_le_one_left ?_ hγ1)⟩
    exact sub_nonneg.2 (empiricalStep_time_mono g (Nat.le_succ k))
  have hΔ12 : ∀ k, gridTime g (k + 1) - gridTime g k ≤ 1 / 2 := fun k =>
    (empiricalStep_small hN34 hP hd1 hdN hx hxN (hvΔ k).1 (hvΔ k).2 (hmesh' k) hC₁ hC1 hC2).1
  have hstep' := fun (o : Site l) (R j : ℕ) (ω : GridSpace (Site l) n Ωs) =>
    hstep l E γ n Ωs g Ng x AF k₀ z₀ H0 hsym G o R j ω hγ hγ1 hAF hN34 hC1 hC2 hlN hmesh hx hxt
      hxN (hGsub ω) hcapRe hcapIm
  -- the field increment
  set X : GridSpace (Site l) n Ωs → ℕ → Site l → ℂ := fun ω j b =>
    (famDat E γ g G x k₀ z₀ H0 ω j).ν b - (famDat E γ g G x k₀ z₀ H0 ω 0).ν b with hXdef
  have hXeq : ∀ ω j b, X ω j b =
      (empiricalLineRun_Xr E γ g G x k₀ z₀ H0 j ω (b, true) : ℂ) +
        (empiricalLineRun_Xr E γ g G x k₀ z₀ H0 j ω (b, false) : ℂ) * Complex.I := by
    intro ω j b
    apply Complex.ext <;> simp [hXdef, empiricalLineRun_Xr, empiricalStep_F, famDat, famSt,
      stateData', frozenSeq]
  have hZX : ∀ ω j (o : Site l) (R : ℕ), ∑ b ∈ sqrW o.1 o.2 R, ‖X ω j b‖ ^ 2 =
      empiricalLineRun_Z E γ g G x k₀ z₀ H0 o R j ω := fun ω j o R => by
    have h := empiricalLineRun_normsq (H0 ω) E γ (gridTime g (k₀ + j)) (gridTime g k₀)
      (famSt g γ G x k₀ z₀ H0 ω j).2 (z₀ ω) (sqrW o.1 o.2 R)
    exact h
  -- the bound of the centered integrand
  set B : ℕ → ℝ := fun j =>
    2 * d * (2 * (2 * Ng) * Pw + Pw ^ 2) * (g.stepVarN γ (k₀ + j) * x ^ 2) with hB
  have hB0 : ∀ j, 0 ≤ B j := fun j => by
    have := (hvΔ (k₀ + j)).1
    have : 0 ≤ d := by linarith
    simp only [hB]
    positivity
  have hfWb : ∀ (o : Site l) (R j : ℕ) ω w, empiricalLineRun_win γ ρ₀ g k₀ R j →
      |empiricalLineRun_fW E γ g x k₀ o R j (empiricalLineRun_Y E γ g G x k₀ z₀ H0 hsym j ω) w| ≤
        B j := by
    intro o R j ω w hw
    by_cases hact : frozenActive g γ (G (H0 ω)) x k₀ z₀ j ω
    · exact (hstep' o R j ω hw hact).1 w
    · have h0 : (empiricalLineRun_Y E γ g G x k₀ z₀ H0 hsym j ω).2 = 0 := by
        simp [empiricalLineRun_Y, hact]
      simp only [empiricalLineRun_fW, h0, zero_mul, abs_zero]
      exact hB0 j
  have hcent := fun (o : Site l) (R j : ℕ) (hw : empiricalLineRun_win γ ρ₀ g k₀ R j) =>
    empiricalStep_center P hw.1 (empiricalLineRun_Y E γ g G x k₀ z₀ H0 hsym j)
      (empiricalLineRun_Y_meas hγ hsym hH0 hz₀ hGm j) (empiricalLineRun_fW E γ g x k₀ o R j)
      (empiricalLineRun_fW_meas hγ o R j) (fun ω w => hfWb o R j ω w hw)
  have hddw : ∀ (o : Site l) (R j : ℕ), empiricalLineRun_win γ ρ₀ g k₀ R j →
      empiricalLineRun_dd ρ₀ E γ g G x k₀ z₀ H0 hsym o R j = fun ω =>
        empiricalLineRun_fW E γ g x k₀ o R j (empiricalLineRun_Y E γ g G x k₀ z₀ H0 hsym j ω)
          (drawAt ω (k₀ + j)) - ∫ w, empiricalLineRun_fW E γ g x k₀ o R j
            (empiricalLineRun_Y E γ g G x k₀ z₀ H0 hsym j ω) w ∂stdGauss (Site l) := by
    intro o R j hw
    funext ω
    simp only [empiricalLineRun_dd, hw, ite_true]
  have hddn : ∀ (o : Site l) (R j : ℕ), ¬ empiricalLineRun_win γ ρ₀ g k₀ R j →
      empiricalLineRun_dd ρ₀ E γ g G x k₀ z₀ H0 hsym o R j = fun _ => 0 := by
    intro o R j hw
    funext ω
    simp only [empiricalLineRun_dd, hw, ite_false]
  -- the error budget of the run
  set e : ℕ → ℝ := fun j => 14 * (gridTime g (k₀ + j + 1) - gridTime g (k₀ + j)) / Ng ^ 18 +
    11 * g.stepVarN γ (k₀ + j) / Ng ^ 17 + 1 / (n * Ng ^ 17) with he
  have he0 : ∀ j, 0 ≤ e j := fun j => by
    have h0 := (hvΔ (k₀ + j)).1
    have h1 : 0 ≤ 14 * (gridTime g (k₀ + j + 1) - gridTime g (k₀ + j)) / Ng ^ 18 :=
      div_nonneg (by linarith [(hvΔ (k₀ + j)).2]) (by positivity)
    have h2 : 0 ≤ 11 * g.stepVarN γ (k₀ + j) / Ng ^ 17 := div_nonneg (by linarith) (by positivity)
    have h3 : 0 ≤ 1 / ((n : ℝ) * Ng ^ 17) := by positivity
    simp only [he]
    linarith
  have hee : ∀ ω ∈ A, ∀ (o : Site l) (R : ℕ), ∑ j ∈ Finset.range (τ ω),
      |empiricalLineRun_ee Cs ρ₀ E γ g G x k₀ z₀ H0 hsym o R j ω| ≤ Ng ^ (-16 : ℝ) := by
    intro ω _ o R
    have hτn' := hτn ω
    refine empiricalLineRun_budget (n := n) (t := τ ω) hN35 (by omega)
      (fun j => gridTime g (k₀ + j + 1) - gridTime g (k₀ + j))
      (fun j => g.stepVarN γ (k₀ + j)) _ ?_ ?_ ?_ ?_
    · have h1 := Finset.sum_range_sub (fun j => gridTime g (k₀ + j)) (τ ω)
      simp only [← add_assoc] at h1
      rw [h1]
      have h2 := hspan ω
      simp only [add_zero]
      linarith
    · have h1 := empiricalStep_sum_stepVar g hγ.le (Nat.le_add_right k₀ (τ ω))
      rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left] at h1
      linarith
    · intro j hj
      by_cases hw : empiricalLineRun_win γ ρ₀ g k₀ R j
      · have hact := hrun ω j (by omega)
        have hnext := (hrun ω (j + 1) hj).2
        exact (hstep' o R j ω hw hact).2.2 hnext
      · have h0 : empiricalLineRun_ee Cs ρ₀ E γ g G x k₀ z₀ H0 hsym o R j ω = 0 := by
          simp only [empiricalLineRun_ee, hw, ite_false]
        rw [h0, abs_zero]
        exact he0 j
    · intro j hj
      by_cases hw : empiricalLineRun_win γ ρ₀ g k₀ R j
      · exact (hstep' o R j ω hw (hrun ω j hj)).2.1
      · have h0 : empiricalLineRun_ee Cs ρ₀ E γ g G x k₀ z₀ H0 hsym o R j ω = 0 := by
          simp only [empiricalLineRun_ee, hw, ite_false]
        rw [h0, abs_zero]
        have h1 : 0 ≤ e j := he0 j
        simp only [he] at h1
        have : (0 : ℝ) ≤ 9 / Ng ^ 17 := by positivity
        linarith
  -- the hypotheses for one square
  have hX0 : ∀ ω, X ω 0 = 0 := fun ω => by funext b; simp [hXdef]
  have hXm : ∀ j b, Measurable[gridPast (k₀ + j)] fun ω => X ω j b := by
    intro j b
    have e : (fun ω => X ω j b) = fun ω =>
        (empiricalLineRun_Xr E γ g G x k₀ z₀ H0 j ω (b, true) : ℂ) +
          (empiricalLineRun_Xr E γ g G x k₀ z₀ H0 j ω (b, false) : ℂ) * Complex.I :=
      funext fun ω => hXeq ω j b
    rw [e]
    exact (Complex.measurable_ofReal.comp (empiricalLineRun_Xr_meas hγ hsym hH0 hz₀ hGm j _)).add
      ((Complex.measurable_ofReal.comp
        (empiricalLineRun_Xr_meas hγ hsym hH0 hz₀ hGm j _)).mul_const _)
  have ham := fun (o : Site l) (R j : ℕ) (y : Site l) =>
    empiricalLineRun_a_meas (E := E) (g := g) (G := G) (x := x) (k₀ := k₀) (z₀ := z₀) Cs ρ₀ hγ
      hsym hH0 hz₀ hGm o R j y
  have hddm : ∀ (o : Site l) (R j : ℕ), Measurable[gridPast (k₀ + j + 1)]
      (empiricalLineRun_dd ρ₀ E γ g G x k₀ z₀ H0 hsym o R j) := by
    intro o R j
    by_cases hw : empiricalLineRun_win γ ρ₀ g k₀ R j
    · rw [hddw o R j hw]; exact (hcent o R j hw).2.2.1
    · rw [hddn o R j hw]; exact measurable_const
  have hdd0 : ∀ (o : Site l) (R j : ℕ),
      (gridMeasure P)[empiricalLineRun_dd ρ₀ E γ g G x k₀ z₀ H0 hsym o R j | gridPast (k₀ + j)]
        =ᵐ[gridMeasure P] 0 := by
    intro o R j
    by_cases hw : empiricalLineRun_win γ ρ₀ g k₀ R j
    · rw [hddw o R j hw]; exact (hcent o R j hw).2.2.2
    · rw [hddn o R j hw]
      rw [show (fun _ => (0 : ℝ)) = (0 : GridSpace (Site l) n Ωs → ℝ) from rfl, condExp_zero]
  have hddc : ∀ (o : Site l) (R j : ℕ) ω,
      |empiricalLineRun_dd ρ₀ E γ g G x k₀ z₀ H0 hsym o R j ω| ≤ 2 * B j := by
    intro o R j ω
    by_cases hw : empiricalLineRun_win γ ρ₀ g k₀ R j
    · rw [hddw o R j hw]
      have h1 := hfWb o R j ω (drawAt ω (k₀ + j)) hw
      have h2 := (hcent o R j hw).2.1 ω
      calc _ ≤ _ := abs_sub _ _
        _ ≤ B j + B j := add_le_add h1 h2
        _ = 2 * B j := by ring
    · rw [hddn o R j hw, abs_zero]
      linarith [hB0 j]
  have hsumv : ∑ j ∈ Finset.range n, g.stepVarN γ (k₀ + j) ≤ 1 := by
    have h1 := empiricalStep_sum_stepVar g hγ.le (Nat.le_add_right k₀ n)
    rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left] at h1
    linarith
  have hddsum : ∑ j ∈ Finset.range n, (2 * B j) ^ 2 ≤ Ng ^ (-16 : ℝ) :=
    empiricalStep_ddc hN34 hP hd1 hdN hx hxN (fun j => g.stepVarN γ (k₀ + j)) n
      (fun j => (hvΔ _).1)
      (fun j => (mul_le_mul_of_nonneg_right (hvΔ _).2 (by positivity)).trans (hmesh' _)) hsumv
  have hstepg : ∀ ω ∈ A, ∀ (o : Site l) (R : ℕ), ∀ j < τ ω,
      ρ₀ * ellAt (1 / γ) (gridTime g (k₀ + j + 1)) ≤ R →
      (∑ b ∈ sqrW o.1 o.2 R, ‖X ω (j + 1) b‖ ^ 2) - ∑ b ∈ sqrW o.1 o.2 R, ‖X ω j b‖ ^ 2 =
          (gridTime g (k₀ + j + 1) - gridTime g (k₀ + j)) *
              empiricalLineRun_dr Cs ρ₀ E γ g G x k₀ z₀ H0 hsym o R j ω +
            boxInd x (drawAt ω (k₀ + j)) * Real.sqrt (g.stepVarN γ (k₀ + j)) *
              (∑ y, empiricalLineRun_a Cs ρ₀ E γ g G x k₀ z₀ H0 o R j ω y *
                drawAt ω (k₀ + j) y) +
            empiricalLineRun_dd ρ₀ E γ g G x k₀ z₀ H0 hsym o R j ω +
            empiricalLineRun_ee Cs ρ₀ E γ g G x k₀ z₀ H0 hsym o R j ω ∧
        |empiricalLineRun_dr Cs ρ₀ E γ g G x k₀ z₀ H0 hsym o R j ω| ≤
          Cs * ((R : ℝ) ^ 2 + Real.sqrt (∑ b ∈ sqrW o.1 o.2 R, ‖X ω j b‖ ^ 2) * R) / (1 / γ) ∧
        g.stepVarN γ (k₀ + j) * ∑ y, empiricalLineRun_a Cs ρ₀ E γ g G x k₀ z₀ H0 o R j ω y ^ 2 ≤
          Cs * (∑ b ∈ sqrW o.1 o.2 R, ‖X ω j b‖ ^ 2) *
            ellAt (1 / γ) (gridTime g (k₀ + j)) ^ 2 / (1 / γ) *
            (gridTime g (k₀ + j + 1) - gridTime g (k₀ + j)) := by
    intro ω _ o R j hj hR
    have hw : empiricalLineRun_win γ ρ₀ g k₀ R j := ⟨by have := hτn ω; omega, hR⟩
    simp only [hZX]
    refine ⟨?_, ?_, empiricalLineRun_a_ok hCs.le hγ o R j ω⟩
    · simp only [empiricalLineRun_ee, hw, ite_true, empiricalLineRun_Q]
      ring
    · simp only [empiricalLineRun_dr, hw, ite_true]
      have hr : 0 ≤ Cs * ((R : ℝ) ^ 2 +
          Real.sqrt (empiricalLineRun_Z E γ g G x k₀ z₀ H0 o R j ω) * R) / (1 / γ) := by
        positivity
      exact abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hN16 : Ng ^ (-16 : ℝ) = (Ng ^ 16)⁻¹ := by
    rw [Real.rpow_neg hNpos.le]
    norm_cast
  have hκN : κ ≤ 12 * Cs ^ 2 * Ng := by
    rwa [div_le_iff₀ (by positivity), mul_comm] at hNκ
  have hNCs' : 1 ≤ 5 * Cs * Ng := by
    rw [div_le_iff₀ (by positivity)] at hNCs
    linarith
  exact empirical_square Cs ρ₀ κ K2 p hCs hρ₀ hκ0 hK2ge hK2' P g γ (1 / γ) x Ng k₀ X τ
    (empiricalLineRun_dr Cs ρ₀ E γ g G x k₀ z₀ H0 hsym o₀ R₀)
    (empiricalLineRun_dd ρ₀ E γ g G x k₀ z₀ H0 hsym o₀ R₀)
    (empiricalLineRun_ee Cs ρ₀ E γ g G x k₀ z₀ H0 hsym o₀ R₀)
    (empiricalLineRun_a Cs ρ₀ E γ g G x k₀ z₀ H0 o₀ R₀) (fun j => 2 * B j) A o₀ R₀ hR₀ hγ
    (by positivity) (hγl.trans hlN) hN1 hp1 hpN hKp hκN hNCs' hspan hτ hτn hA hX0 hXm
    (ham o₀ R₀) (hddm o₀ R₀) (hdd0 o₀ R₀) (hddc o₀ R₀) (hN16 ▸ hddsum)
    (fun ω hω j hj hR => hstepg ω hω o₀ R₀ j hj hR) (fun ω hω => hN16 ▸ hee ω hω o₀ R₀)

end Square

/-! ### The run of an interval -/

section Interval

variable {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The states of a run are those of the process of its guard family. -/
private theorem empirical_famSt (r : Run l n Ωs) (ω : GridSpace (Site l) n Ωs) (j : ℕ) :
    Spatial.famSt r.g r.γ (Spatial.runFam r.E r.γ r.gp.q r.gp.J r.gp.Ac r.gp.KV r.gp.K40 r.g) r.x
      r.k₀ r.z₀ r.H0 ω j = r.st ω j := by
  simp only [Spatial.famSt, Spatial.runFam, Run.st, Run.guard]

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The state data of a run are those of the process of its guard family. -/
private theorem empirical_famDat (r : Run l n Ωs) (ω : GridSpace (Site l) n Ωs) (j : ℕ) :
    Spatial.famDat r.E r.γ r.g
      (Spatial.runFam r.E r.γ r.gp.q r.gp.J r.gp.Ac r.gp.KV r.gp.K40 r.g) r.x r.k₀ r.z₀ r.H0 ω j =
      r.dat ω j := by
  simp only [Spatial.famDat, empirical_famSt, Run.dat, Run.t]

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The correlation length at a node is `ue^{s/2}`. -/
private theorem empirical_ellOf (L : Leg l n Ωs) (hγ : 0 < L.γ) (ω : GridSpace (Site l) n Ωs)
    (j : ℕ) : ellOf (L.dat ω j) = Spatial.ellAt L.uSize (L.t j) := by
  simp only [Run.dat, Spatial.empiricalLineRun_ellOf (L.H0 ω) L.E hγ, Leg.uSize]

/-- The hypotheses of an estimate are monotone in the smallness `ε`. -/
private theorem empirical_run_mono {c : LegLow} {gp : GuardPar} {η ε ε' N0 AF D : ℝ}
    {L : Leg l n Ωs} {τ : GridSpace (Site l) n Ωs → ℕ} (hε : ε ≤ ε')
    (h : LegRun c gp η ε N0 AF D L τ) : LegRun c gp η ε' N0 AF D L τ := by
  have hu : 0 ≤ L.uSize := (one_div_pos.2 h.adm.grid.1).le
  have hp : 0 ≤ L.p := zero_le_one.trans h.adm.one_le_p
  have h1 := mul_le_mul_of_nonneg_right hε hp
  exact { h with adm := { h.adm with
    p_small := h.adm.p_small.trans (mul_le_mul_of_nonneg_right hε hu)
    log_small := h.adm.log_small.trans h1
    bi_small := ⟨h.adm.bi_small.1, h.adm.bi_small.2.trans h1⟩
    bs_small := ⟨h.adm.bs_small.1, h.adm.bs_small.2.trans h1⟩
    ei_small := ⟨h.adm.ei_small.1, h.adm.ei_small.2.trans hε⟩ } }

/-- The union over the squares: `C(1 + L/(ρ₀ℓ))²` tests with failure `4e^{−κp}` cost `e^{−Dp}` when
`log(2 + L/ℓ) ≤ C_lab p` and `κ = D + 2C_lab + log(4C/ρ₀²)`. -/
private theorem empirical_union {C ρ₀ ℓ V Cl D p κ N : ℝ} (hC : 1 ≤ C) (hρ : 0 < ρ₀ ∧ ρ₀ ≤ 1)
    (hℓ : 0 < ℓ) (hV : 0 ≤ V) (hp : 1 ≤ p) (hside : Real.log (2 + V / ℓ) ≤ Cl * p)
    (hκ : D + 2 * Cl + Real.log (4 * C / ρ₀ ^ 2) ≤ κ) (hN : N ≤ C * (1 + V / (ρ₀ * ℓ)) ^ 2) :
    N * (4 * Real.exp (-κ * p)) ≤ Real.exp (-(D * p)) := by
  obtain ⟨hρ0, hρ1⟩ := hρ
  have hx : 0 ≤ V / ℓ := div_nonneg hV hℓ.le
  have h1 : 1 + V / (ρ₀ * ℓ) ≤ ρ₀⁻¹ * Real.exp (Cl * p) := by
    have h2 : 2 + V / ℓ ≤ Real.exp (Cl * p) := (Real.log_le_iff_le_exp (by linarith)).1 hside
    have h3 : 1 ≤ ρ₀⁻¹ := (one_le_inv₀ hρ0).2 hρ1
    have h4 : V / (ρ₀ * ℓ) = ρ₀⁻¹ * (V / ℓ) := by field_simp
    rw [h4]
    nlinarith [mul_le_mul_of_nonneg_left h2 (by linarith : 0 ≤ ρ₀⁻¹)]
  have h0 : 0 ≤ 1 + V / (ρ₀ * ℓ) := by positivity
  have h5 : 1 ≤ 4 * C / ρ₀ ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  have h6 := Real.log_nonneg h5
  have h7 : 4 * C / ρ₀ ^ 2 ≤ Real.exp (Real.log (4 * C / ρ₀ ^ 2) * p) := by
    calc 4 * C / ρ₀ ^ 2 = Real.exp (Real.log (4 * C / ρ₀ ^ 2)) :=
          (Real.exp_log (by linarith)).symm
      _ ≤ _ := Real.exp_le_exp.2 (le_mul_of_one_le_right h6 hp)
  calc N * (4 * Real.exp (-κ * p))
      ≤ C * (ρ₀⁻¹ * Real.exp (Cl * p)) ^ 2 * (4 * Real.exp (-κ * p)) := by
        refine mul_le_mul_of_nonneg_right (hN.trans ?_) (by positivity)
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 h1 2) (by linarith)
    _ = 4 * C / ρ₀ ^ 2 * (Real.exp (2 * (Cl * p)) * Real.exp (-κ * p)) := by
        rw [mul_pow, ← Real.exp_natCast_mul]
        push_cast
        field_simp
    _ ≤ Real.exp (Real.log (4 * C / ρ₀ ^ 2) * p) *
          (Real.exp (2 * (Cl * p)) * Real.exp (-κ * p)) :=
        mul_le_mul_of_nonneg_right h7 (by positivity)
    _ = Real.exp ((2 * Cl + Real.log (4 * C / ρ₀ ^ 2) - κ) * p) := by
        rw [← Real.exp_add, ← Real.exp_add]
        ring_nf
    _ ≤ Real.exp (-(D * p)) := by
        refine Real.exp_le_exp.2 ?_
        have := mul_le_mul_of_nonneg_right
          (show 2 * Cl + Real.log (4 * C / ρ₀ ^ 2) - κ ≤ -D by linarith)
          (show (0 : ℝ) ≤ p by linarith)
        linarith

/-- Minkowski's inequality for the `ℓ²` norm over a finite set of sites. -/
private theorem empirical_l2_triangle {ι : Type*} (s : Finset ι) (u v : ι → ℂ) :
    Real.sqrt (∑ a ∈ s, ‖u a + v a‖ ^ 2) ≤
      Real.sqrt (∑ a ∈ s, ‖u a‖ ^ 2) + Real.sqrt (∑ a ∈ s, ‖v a‖ ^ 2) := by
  have h := Real.Lp_add_le_of_nonneg (p := 2) s (f := fun a => ‖u a‖) (g := fun a => ‖v a‖)
    (by norm_num) (fun _ _ => norm_nonneg _) (fun _ _ => norm_nonneg _)
  simp only [Real.rpow_two, Real.sqrt_eq_rpow] at h ⊢
  refine le_trans (Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ => by positivity) ?_
    (by norm_num)) h
  exact Finset.sum_le_sum fun a _ => pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2

/-- A large norm on a square of side `R ≤ L` is large on a square of the family that contains it,
with a side at most `4R`. -/
private theorem empirical_cover {fam : Finset ((ZMod l × ZMod l) × ℕ)} {r₀ r K2 b : ℝ}
    (hb : 0 ≤ b) (hK : 0 ≤ K2) (hr : r₀ ≤ r) (hrl : r ≤ l)
    (hfam : ∀ (x₀ y₀ : ZMod l) (R : ℕ), r₀ ≤ R → R ≤ l → ∃ q ∈ fam, R ≤ q.2 ∧ q.2 ≤ 4 * R ∧
      sqrW x₀ y₀ R ⊆ sqrW q.1.1 q.1.2 q.2) (f : Site l → ℂ) {x₀ y₀ : ZMod l} {R : ℕ}
    (hR : r ≤ R) (hlt : 4 * Real.sqrt K2 * Real.sqrt b * R <
      Real.sqrt (∑ a ∈ sqrW x₀ y₀ R, ‖f a‖ ^ 2)) :
    ∃ q ∈ fam, r ≤ q.2 ∧ K2 * b * (q.2 : ℝ) ^ 2 < ∑ a ∈ sqrW q.1.1 q.1.2 q.2, ‖f a‖ ^ 2 := by
  obtain ⟨R', hR', hR'l, hR'R, hsub⟩ : ∃ R' : ℕ, r ≤ R' ∧ R' ≤ l ∧ R' ≤ R ∧
      sqrW x₀ y₀ R ⊆ sqrW x₀ y₀ R' := by
    rcases le_total R l with h | h
    · exact ⟨R, hR, h, le_rfl, Finset.Subset.refl _⟩
    · refine ⟨l, hrl, le_rfl, h, fun a _ => ?_⟩
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, ZMod.val_lt _, ZMod.val_lt _⟩
  obtain ⟨q, hq, hq1, hq2, hqs⟩ := hfam x₀ y₀ R' (hr.trans hR') hR'l
  refine ⟨q, hq, hR'.trans (by exact_mod_cast hq1), ?_⟩
  have h1 : (q.2 : ℝ) ≤ 4 * R := by exact_mod_cast hq2.trans (Nat.mul_le_mul_left 4 hR'R)
  have h2 : ∑ a ∈ sqrW x₀ y₀ R, ‖f a‖ ^ 2 ≤ ∑ a ∈ sqrW q.1.1 q.1.2 q.2, ‖f a‖ ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (hsub.trans hqs) fun _ _ _ => by positivity
  have e : Real.sqrt (K2 * b * (q.2 : ℝ) ^ 2) = Real.sqrt K2 * Real.sqrt b * q.2 := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul hK, Real.sqrt_sq (by positivity)]
  refine (Real.sqrt_lt_sqrt_iff (by positivity)).1 (lt_of_le_of_lt ?_
    (hlt.trans_le (Real.sqrt_le_sqrt h2)))
  rw [e]
  have := mul_le_mul_of_nonneg_left h1
    (mul_nonneg (Real.sqrt_nonneg K2) (Real.sqrt_nonneg b))
  linarith

end Interval

/-! ### The empirical error along an interval -/

/-- §15.3 [sub:continuation-3]: the increment of the field on the eligible squares has second norm
at most `C_D√(p/u)R`. -/
theorem leg_increment (c : LegLow) (hc : c.Ok) (gp : GuardPar)
    (hgp : 0 < gp.q ∧ gp.q < 1 ∧ 1 ≤ gp.J ∧ 1 ≤ gp.Ac) (η D : ℝ) (hη : 0 < η ∧ η ≤ 1 / 8)
    (hD : 0 < D) : ∃ CD : ℝ, 0 < CD ∧ LegFails c gp η D (fun _ _ _ _ _ _ _ => True)
      fun _ _ _ _ _ L ω j => ∃ x₀ y₀, ∃ R : ℕ, c.ρ₀ * ellOf (L.dat ω j) ≤ R ∧
        CD * Real.sqrt (L.p / L.uSize) * R <
          Real.sqrt (∑ a ∈ sqrW x₀ y₀ R, ‖(L.dat ω j).ν a - (L.dat ω 0).ν a‖ ^ 2) := by
  classical
  obtain ⟨hq0, hq1, hJ1, hA1⟩ := hgp
  obtain ⟨hρ0, hρ1⟩ := hc.side
  have hCl := hc.lab
  obtain ⟨Cq, hCq, hsquares⟩ := cells_squares
  obtain ⟨C, hCdef⟩ : ∃ C, C = max Cq 1 := ⟨_, rfl⟩
  have hC1 : 1 ≤ C := hCdef ▸ le_max_right _ _
  have hlog : 0 ≤ Real.log (4 * C / c.ρ₀ ^ 2) := by
    refine Real.log_nonneg ?_
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = D + 3 + 2 * c.Clab + Real.log (4 * C / c.ρ₀ ^ 2) := ⟨_, rfl⟩
  obtain ⟨K2, hK2, hsq⟩ := empirical_run_square gp.q gp.J gp.Ac gp.KV gp.K40 c.ρ₀ κ ⟨hq0, hq1⟩
    hJ1 hA1 hρ0 (by linarith) (by linarith)
  refine ⟨4 * Real.sqrt K2, by positivity, 1 / K2, by positivity, ?_⟩
  obtain ⟨cr, hcr, a₀, a₂, Cr, hst⟩ := derivCaps_state' gp.q ⟨hq0.le, hq1⟩ c.aH
  obtain ⟨AF1, H1⟩ := flow_derivCap gp c.aH cr a₀ a₂ Cr hcr
  refine ⟨max (2 * AF1 + 15) 15, fun AF hAF => ?_⟩
  have hAF1 : 2 * AF1 + 15 ≤ AF := (le_max_left _ _).trans hAF
  have hAF2 : 15 ≤ AF := (le_max_right _ _).trans hAF
  obtain ⟨N1, H1⟩ := H1 ((AF - 15) / 2) (by linarith)
  obtain ⟨N2, hsq⟩ := hsq ((AF - 15) / 2) (by linarith)
  refine ⟨max N1 N2, ?_⟩
  intro l _ n Ωs _ P _ L τ h _
  have hsz := h.adm.grid
  have hgpe := h.gp_eq
  obtain ⟨hγ, hγ1, hγl, hN0, hlN, hmesh, hx, -, hxN⟩ := id hsz
  obtain ⟨hNg1, -, htr⟩ := i9_probeSizes hsz
  have hp1 := h.adm.one_le_p
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne l)
  have hV1 : (1 : ℝ) ≤ (l : ℝ) ^ 2 := one_le_pow₀ hl1
  have hpN : L.p ≤ L.Ng := by
    have h1 := h.adm.p_le
    have h2 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (l : ℝ) ^ 2 by positivity)
    unfold pVol at h1
    linarith
  have hu : 0 < L.uSize := one_div_pos.2 hγ
  have hKp : K2 * (L.p / (1 / L.γ)) ≤ 1 := by
    have h1 := h.adm.p_small
    have h2 : L.p / L.uSize ≤ 1 / K2 := (div_le_iff₀ hu).2 h1
    unfold Leg.uSize at h2
    calc K2 * (L.p / (1 / L.γ)) ≤ K2 * (1 / K2) := mul_le_mul_of_nonneg_left h2 hK2.le
      _ = 1 := mul_one_div_cancel hK2.ne'
  obtain ⟨-, -, hel⟩ := Leg.sizes (by positivity) L h.adm
  have hcapAll : ∀ F : Matrix (Site l) (Site l) ℂ → ℝ → (Site l → ℝ) → ℝ, _ := fun F =>
    H1 l n Ωs L.toRun L.Ng D F
      (i9_sizesAF hsz ((le_max_left _ _).trans hN0) (by linarith)) hgpe h.adm.norm h.adm.time
  have hJC := fun (H0' : Matrix (Site l) (Site l) ℂ) (s : ℝ) (Z : Site l → ℝ)
      (hB : BaseMat H0' c.aH ((l : ℝ) ^ 2)) (hs : 0 ≤ s) (hsp : s ≤ pVol l)
      (hcp : CappedPt H0' L.E L.γ gp.q ((l : ℝ) ^ 2) Z s) (a : Site l) =>
    hst l H0' L.E L.γ ((l : ℝ) ^ 2) s Z hB h.adm.energy hγ hγ1 hV1 hγl le_rfl hs hsp hcp a a
  have hRe := fun a => hcapAll (fun H s Z => (rootField' H L.E L.γ (Z, s) a).re)
    fun H0' s Z hB hs hsp hcp => (hJC H0' s Z hB hs hsp hcp a).2.1
  have hIm := fun a => hcapAll (fun H s Z => (rootField' H L.E L.γ (Z, s) a).im)
    fun H0' s Z hB hs hsp hcp => (hJC H0' s Z hB hs hsp hcp a).2.2.1
  -- one square of the family
  have hone : ∀ q : (ZMod l × ZMod l) × ℕ, 1 ≤ q.2 → (gridMeasure P).real (L.A ∩ {ω | ∃ j ≤ τ ω,
      c.ρ₀ * Spatial.ellAt L.uSize (L.t j) ≤ q.2 ∧ K2 * (L.p / L.uSize) * (q.2 : ℝ) ^ 2 <
        ∑ a ∈ sqrW q.1.1 q.1.2 q.2, ‖(L.dat ω j).ν a - (L.dat ω 0).ν a‖ ^ 2}) ≤
      4 * Real.exp (-κ * L.p) * (gridMeasure P).real L.A := by
    intro q hq
    have h1 := hsq l L.E L.γ n Ωs P L.g L.Ng L.x L.p L.k₀ L.z₀ L.H0
      (Spatial.runFam L.E L.γ L.gp.q L.gp.J L.gp.Ac L.gp.KV L.gp.K40 L.g) τ L.A q.1 q.2 hq hγ hγ1
      hγl ((le_max_right _ _).trans hN0) hlN
      (hmesh.trans (Real.rpow_le_rpow_of_exponent_le hNg1 (by linarith))) hx
      ((i9_truncCap_mono _ _ hNg1 (by linarith)).trans htr) hxN h.adm.meas_z h.adm.base.1
      h.adm.base.2
      (fun k => stopRun_guard_measurable L.E L.γ hγ _ _ _ _ _ ((l : ℝ) ^ 2) 40 L.g k)
      (fun ω k => by
        rw [hgpe]
        exact i9_guard_order (L.H0 ω) L.E L.γ gp.q gp.J gp.Ac gp.KV gp.K40 _ hγ L.g k)
      hp1 hpN hKp (fun ω => ?_) h.stop.1 h.stop.2 (fun ω j hj => ?_) h.adm.meas_A hRe hIm
    · simpa only [empirical_famDat, Run.t, Leg.uSize] using h1
    · obtain ⟨-, h2, h3, -⟩ := hel (τ ω) L.nT (h.le_nT ω) le_rfl
      exact h2.trans h3
    · rw [empirical_famSt]
      exact h.alive ω j hj
  -- the family
  obtain ⟨r₀, hr₀⟩ : ∃ r₀, r₀ = c.ρ₀ * Spatial.ellAt L.uSize (L.t 0) := ⟨_, rfl⟩
  have hℓ0 : 0 < Spatial.ellAt L.uSize (L.t 0) := by unfold Spatial.ellAt; positivity
  have hr₀0 : 0 < r₀ := by rw [hr₀]; positivity
  obtain ⟨fam, hcard, hfamR, hfam⟩ := hsquares l r₀ hr₀0
  have hfam1 : ∀ q ∈ fam, 1 ≤ q.2 := fun q hq => by
    have h1 := hr₀0.trans_le (hfamR q hq).1
    exact_mod_cast h1
  have hsub : L.A ∩ (L.Hev ∩ {ω | ∃ j ≤ τ ω, (L.st ω j).1 = true ∧ ∃ x₀ y₀, ∃ R : ℕ,
      c.ρ₀ * ellOf (L.dat ω j) ≤ R ∧ 4 * Real.sqrt K2 * Real.sqrt (L.p / L.uSize) * R <
        Real.sqrt (∑ a ∈ sqrW x₀ y₀ R, ‖(L.dat ω j).ν a - (L.dat ω 0).ν a‖ ^ 2)}) ⊆
      ⋃ q ∈ fam, L.A ∩ {ω | ∃ j ≤ τ ω, c.ρ₀ * Spatial.ellAt L.uSize (L.t j) ≤ q.2 ∧
        K2 * (L.p / L.uSize) * (q.2 : ℝ) ^ 2 <
          ∑ a ∈ sqrW q.1.1 q.1.2 q.2, ‖(L.dat ω j).ν a - (L.dat ω 0).ν a‖ ^ 2} := by
    rintro ω ⟨hωA, -, j, hjτ, -, x₀, y₀, R, hR, hlt⟩
    rw [empirical_ellOf L hγ] at hR
    have hjT := hjτ.trans (h.le_nT ω)
    obtain ⟨-, h1, -, -, h2⟩ := hel 0 j (Nat.zero_le _) hjT
    have hℓj : 0 < Spatial.ellAt L.uSize (L.t j) := by unfold Spatial.ellAt; positivity
    have h3 : Spatial.ellAt L.uSize (L.t 0) ≤ Spatial.ellAt L.uSize (L.t j) := by
      unfold Spatial.ellAt
      unfold Leg.el at h1
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) hu.le
    have h4 : c.ρ₀ * Spatial.ellAt L.uSize (L.t j) ≤ l :=
      (mul_le_of_le_one_left hℓj.le (by linarith)).trans h2
    obtain ⟨q, hq, hq1, hq2⟩ := empirical_cover (by positivity) hK2.le
      (hr₀.le.trans (mul_le_mul_of_nonneg_left h3 hρ0.le)) h4 hfam
      (fun a => (L.dat ω j).ν a - (L.dat ω 0).ν a) hR hlt
    exact Set.mem_iUnion₂.2 ⟨q, hq, hωA, j, hjτ, hq1, hq2⟩
  have : IsProbabilityMeasure (stdGauss (Site l)) := by unfold stdGauss; infer_instance
  have : IsProbabilityMeasure (gridMeasure (ι := Site l) P) := by
    unfold gridMeasure; infer_instance
  unfold CondFailP
  rw [← ofReal_measureReal (measure_ne_top _ _), ← ofReal_measureReal (s := L.A)
    (measure_ne_top _ _), ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hμA : 0 ≤ (gridMeasure P).real L.A := measureReal_nonneg
  have hun := empirical_union (κ := κ) (D := D) hC1 ⟨hρ0, by linarith⟩ hℓ0 (Nat.cast_nonneg l) hp1
    h.adm.side (by linarith) (N := fam.card) (by
      rw [hr₀] at hcard
      exact hcard.trans (mul_le_mul_of_nonneg_right (hCdef ▸ le_max_left _ _) (by positivity)))
  calc (gridMeasure P).real _ ≤ _ := measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ ∑ q ∈ fam, 4 * Real.exp (-κ * L.p) * (gridMeasure P).real L.A :=
        (measureReal_biUnion_finset_le _ _).trans
          (Finset.sum_le_sum fun q hq => hone q (hfam1 q hq))
    _ = fam.card * (4 * Real.exp (-κ * L.p)) * (gridMeasure P).real L.A := by
        rw [Finset.sum_const, nsmul_eq_mul]
        ring
    _ ≤ Real.exp (-(D * L.p)) * (gridMeasure P).real L.A :=
        mul_le_mul_of_nonneg_right hun hμA

/-- Proposition 17 [pr:continuation]: on every eligible square the empirical error is at most
`e_i + C_D√(p/u)`. -/
theorem leg_empirical (c : LegLow) (hc : c.Ok) (gp : GuardPar)
    (hgp : 0 < gp.q ∧ gp.q < 1 ∧ 1 ≤ gp.J ∧ 1 ≤ gp.Ac) (η D : ℝ) (hη : 0 < η ∧ η ≤ 1 / 8)
    (hD : 0 < D) : ∃ CD : ℝ, 0 < CD ∧ LegFails c gp η D (fun _ _ _ _ _ _ _ => True)
      fun _ _ _ _ _ L ω j =>
        ¬ EmpErr (L.dat ω j) L.m₀ c.ρ₀ (L.ei + CD * Real.sqrt (L.p / L.uSize)) := by
  obtain ⟨CD, hCD, ε, hε, AF0, H⟩ := leg_increment c hc gp hgp η D hη hD
  refine ⟨CD, hCD, ε, hε, AF0, fun AF hAF => ?_⟩
  obtain ⟨N0, H⟩ := H AF hAF
  refine ⟨N0, fun l _ n Ωs _ P _ L τ h _ => (measure_mono ?_).trans (H l n Ωs P L τ h trivial)⟩
  rintro ω ⟨hωA, hωH, j, hjτ, halive, hbad⟩
  refine ⟨hωA, hωH, j, hjτ, halive, ?_⟩
  by_contra hno
  push Not at hno
  refine hbad fun x₀ y₀ R hR => ?_
  have hγ := h.adm.grid.1
  have hu : 0 < L.uSize := one_div_pos.2 hγ
  obtain ⟨-, -, hel⟩ := Leg.sizes hε L h.adm
  obtain ⟨-, h1, -, -, -⟩ := hel 0 j (Nat.zero_le _) (hjτ.trans (h.le_nT ω))
  have h2 : ellOf (L.dat ω 0) ≤ ellOf (L.dat ω j) := by
    rw [empirical_ellOf L hγ, empirical_ellOf L hγ]
    unfold Spatial.ellAt
    unfold Leg.el at h1
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) hu.le
  have h3 := h.low.emp ω hωA x₀ y₀ R ((mul_le_mul_of_nonneg_left h2 hc.side.1.le).trans hR)
  have h4 := empirical_l2_triangle (sqrW x₀ y₀ R) (fun a => (L.dat ω j).ν a - (L.dat ω 0).ν a)
    (fun a => (L.dat ω 0).ν a - L.m₀)
  simp only [sub_add_sub_cancel] at h4
  linarith [hno x₀ y₀ R hR]

/-! ### The cell masses -/

/-- §15.3 [sub:continuation-3]: an empirical error at most `e_geo` around `m₀` gives upper and lower
masses of the cells of every partition with comparable sides. Only `Im m₀` enters the bounds; its
real part is arbitrary. -/
theorem cells_empirical (ym Yp κm κp ρ₀ : ℝ) (hy : 0 < ym) (hκ : 0 < κm ∧ κm ≤ κp)
    (hρ : 0 < ρ₀ ∧ ρ₀ ≤ 1 / 16) (l : ℕ) [NeZero l] (d : RespData l) (m₀ : ℂ) (e : ℝ)
    (Gr : Spatial.CellGrid l) (hh : 0 < d.h) (hℓ : 1 ≤ ellOf d) (hL : ellOf d ≤ l)
    (h₀ : ym ≤ m₀.im ∧ m₀.im ≤ Yp) (he : e ≤ egeo ym κm κp) (hE : EmpErr d m₀ ρ₀ e)
    (hGr : Gr.Comparable (kapW κm / 2) (2 * kapE κp) (ellOf d))
    (I : Fin Gr.k₁ × Fin Gr.k₂) :
    mloM1 ym κm ≤ Gr.cellMass d.mass I ∧ Gr.cellMass d.mass I ≤ mhiM1 ym Yp κm κp := by
  -- the masses and the error do not change when `Re m₀` is subtracted from the field
  obtain ⟨d', hd'⟩ : ∃ d' : RespData l, d' = { d with ν := fun a => d.ν a - (m₀.re : ℂ) } :=
    ⟨_, rfl⟩
  have hh' : d'.h = d.h := by simp only [hd', RespData.h]
  have hell : ellOf d' = ellOf d := by simp only [ellOf, hh']
  have hmass : d'.mass = d.mass := by
    funext a
    simp only [RespData.mass, hh', RespData.y]
    simp only [hd', Complex.sub_im, Complex.ofReal_im, sub_zero]
  have hν : ∀ a, d'.ν a - (m₀.im : ℂ) * Complex.I = d.ν a - m₀ := fun a => by
    rw [← sub_eq_zero]
    simp only [hd']
    linear_combination -(Complex.re_add_im m₀)
  have h := cells_M1 ym Yp κm κp ρ₀ hy hκ hρ l d' ((m₀.im : ℂ) * Complex.I) e Gr (hh' ▸ hh)
    (hell ▸ hℓ) (hell ▸ hL)
    (by
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (hy.le.trans h₀.1)]
      exact h₀.2)
    (by simpa using h₀.1) he
    (fun x₀ y₀ R hR => by
      rw [hell] at hR
      simp only [hν]
      exact hE x₀ y₀ R hR)
    (hell ▸ hGr) I
  rwa [hmass] at h

/-- §15.3 [sub:continuation-3]: the cell masses at every node, with bounds from the low data. -/
theorem leg_cells (c : LegLow) (hc : c.Ok) : ∃ mlo mhi : ℝ, 0 < mlo ∧ mlo ≤ mhi ∧
    ∀ gp : GuardPar, 0 < gp.q ∧ gp.q < 1 ∧ 1 ≤ gp.J ∧ 1 ≤ gp.Ac → ∀ η D : ℝ,
      0 < η ∧ η ≤ 1 / 8 → 0 < D →
      LegFails c gp η D (fun _ _ _ _ _ _ _ => True) fun l _ _ _ _ L ω j =>
        ¬ ∀ Gr : Spatial.CellGrid l, Gr.Comparable (1 / 4) 4 (ellOf (L.dat ω j)) → ∀ I,
          mlo ≤ Gr.cellMass (L.dat ω j).mass I ∧ Gr.cellMass (L.dat ω j).mass I ≤ mhi := by
  obtain ⟨hy, hyY⟩ := hc.center
  obtain ⟨hρ0, hρ1⟩ := hc.side
  have e1 : kapW (1 / 4) = 1 / 4 := by unfold kapW; norm_num
  have e2 : kapE 4 = 4 := by unfold kapE; norm_num
  have egeo_eq : egeo c.ym (1 / 4) 4 = c.ym / 144 := by
    unfold egeo
    rw [e1, e2]
    ring
  refine ⟨mloM1 c.ym (1 / 4), mhiM1 c.ym c.Yp (1 / 4) 4, ?_, ?_, fun gp hgp η D hη hD => ?_⟩
  · unfold mloM1
    rw [e1]
    positivity
  · unfold mloM1 mhiM1
    rw [e1, e2, abs_of_pos (hy.trans_le hyY)]
    nlinarith
  obtain ⟨CD, hCD, ε, hε, AF0, H⟩ := leg_empirical c hc gp hgp η D hη hD
  obtain ⟨w, hw⟩ : ∃ w, w = c.ym / (288 * CD) := ⟨_, rfl⟩
  have hw0 : 0 < w := by rw [hw]; positivity
  refine ⟨min ε (min (c.ym / 288) (w ^ 2)), by positivity, AF0, fun AF hAF => ?_⟩
  obtain ⟨N0, H⟩ := H AF hAF
  refine ⟨N0, fun l _ n Ωs _ P _ L τ h _ => (measure_mono ?_).trans
    (H l n Ωs P L τ (empirical_run_mono (min_le_left _ _) h) trivial)⟩
  rintro ω ⟨hωA, hωH, j, hjτ, halive, hbad⟩
  refine ⟨hωA, hωH, j, hjτ, halive, fun hE => hbad fun Gr hGr I => ?_⟩
  have hγ := h.adm.grid.1
  have hγ1 := h.adm.grid.2.1
  have hu : 0 < L.uSize := one_div_pos.2 hγ
  have hu1 : 1 ≤ L.uSize := (one_le_div hγ).2 hγ1
  obtain ⟨-, -, hel⟩ := Leg.sizes (by positivity) L h.adm
  obtain ⟨-, -, -, h1, h2⟩ := hel 0 j (Nat.zero_le _) (hjτ.trans (h.le_nT ω))
  have hh : 0 < (L.dat ω j).h := by
    simp only [Run.dat, stateData', RespData.h, remVar]
    positivity
  have hℓ : 0 < ellOf (L.dat ω j) := by unfold ellOf; positivity
  have h3 : L.ei ≤ c.ym / 288 :=
    h.adm.ei_small.2.trans ((min_le_right _ _).trans (min_le_left _ _))
  have h4 : Real.sqrt (L.p / L.uSize) ≤ w := by
    rw [Real.sqrt_le_left hw0.le, div_le_iff₀ hu]
    exact h.adm.p_small.trans (mul_le_mul_of_nonneg_right
      ((min_le_right _ _).trans (min_le_right _ _)) hu.le)
  have h5 : CD * Real.sqrt (L.p / L.uSize) ≤ c.ym / 288 := by
    refine (mul_le_mul_of_nonneg_left h4 hCD.le).trans (le_of_eq ?_)
    rw [hw]
    field_simp
  have hmono : ∀ {k : ℕ} {cz : ZMod l → Fin k},
      Spatial.ArcComparable cz (1 / 4) 4 (ellOf (L.dat ω j)) →
      Spatial.ArcComparable cz (kapW (1 / 4) / 2) (2 * kapE 4) (ellOf (L.dat ω j)) :=
    fun hz i => by
      obtain ⟨a, len, a0, a1, a2, a3, a4⟩ := hz i
      rw [e1, e2]
      exact ⟨a, len, a0, a1, a2, a3.imp_left fun h => by linarith, by linarith⟩
  exact cells_empirical c.ym c.Yp (1 / 4) 4 c.ρ₀ hy (by norm_num) ⟨hρ0, by linarith⟩ l
    (L.dat ω j) L.m₀ _ Gr hh (by rw [empirical_ellOf L hγ]; exact hu1.trans h1)
    (by rw [empirical_ellOf L hγ]; exact h2) h.low.center (by rw [egeo_eq]; linarith) hE
    ⟨hmono hGr.1, hmono hGr.2⟩ I

end AndersonEdge
