module

public import AndersonEdge.Response.Step
public import AndersonEdge.Response.Centered
public import AndersonEdge.Response.Maps

/-!
# The last quarter of the leg

§34.2 [sub:response-2]: for one frame fixed at the start, the drift of `g + K a f` on `[3v/4, v]`
and the martingale bound give `g(v) ≤ −c₅av/3`, except with probability `e^{−c₀u}`. The time tests
of the frame are conditions of the event and enter no stop.
-/

@[expose] public section

open Matrix MeasureTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Return Anderson2D.Probe Anderson2D.Resp

noncomputable section

namespace AndersonEdge

/-- The hypotheses of Lemma 25 [lem:rank] on the leg and on a real matrix `W` that is a function of
the past at the start `r`: the end is the relative node `jv` at the elapsed time `v`. -/
structure RankRun (c : LegLow) (S : LegStop) (ε N0 AF Dt ε₁ a₀ r X v a : ℝ) {l : ℕ} [NeZero l]
    {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)] (L : Leg l n Ωs) (jv : ℕ)
    {N : ℕ} (W : GridSpace (Site l) n Ωs → Matrix (Site l) (Fin N) ℝ) : Prop where
  /-- The sizes of the leg. -/
  adm : L.Adm c ε N0 AF Dt
  /-- The parameters of the guard. -/
  gp_eq : L.gp = S.gp
  /-- `p = 1 + log L²`. -/
  volume : L.p = pVol l
  /-- The clock at the start. -/
  start : 0 ≤ X ∧ L.t 0 = r + X
  /-- The clock at the end. -/
  finish : jv ≤ L.nT ∧ L.t jv = v + X
  /-- (34.5) [eq:L18]. -/
  ratios : RankRatios ε₁ a₀ a r v L.uSize L.bi
  /-- The matrix is a function of the past at the start. -/
  meas : Measurable[gridPast L.k₀] W

/-- The physical guards of Lemma 25 [lem:rank] at a node `j`: the tests of the common stop, the mass
constant `K_V`, `J₀, J_ν ≤ K_J`, the gap `1/8`, and (34.1) [eq:L15] with one constant. They are
functions of the path and not of the frame. -/
structure RankGuard (c : LegLow) (S : LegStop) (KV KJ Ce : ℝ) (ν : ℕ) {l : ℕ} [NeZero l] {n : ℕ}
    {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)] (L : Leg l n Ωs)
    (ω : GridSpace (Site l) n Ωs) (j : ℕ) : Prop where
  /-- The tests of the common stop. -/
  node : L.NodeOK c S ω j
  /-- The masses of balls of radius `Rℓ`. -/
  mass : ∀ a, ∀ R : ℝ, 1 ≤ R →
    ∑ b, (if (L.dat ω j).rho a b ≤ R then (L.dat ω j).mass b else 0) ≤ KV * R ^ 2
  /-- The low moments. -/
  moments : (L.dat ω j).J 0 ≤ KJ ∧ (L.dat ω j).J ν ≤ KJ
  /-- `‖Q‖ ≤ 1/8`. -/
  gap : OpNormLe (analyticQ (L.dat ω j).G (L.dat ω j).β) (1 / 8)
  /-- (34.1) [eq:L15] with the constant `C_e`. -/
  entry : ∀ x z, Real.log (2 + (‖(L.dat ω j).G x z‖ + 1 / (L.dat ω j).y x)) ≤
    Ce * (1 + L.bi + √(1 + L.el j) + (1 + L.el j) / √L.uSize)

/-- The amplitude `κ₀ = e^{C_κ(1+r) + λ(r+X)}` of the regularizer in the clock of the state. -/
def rankK0 (Cκ lam r X : ℝ) : ℝ := Real.exp (Cκ * (1 + r) + lam * (r + X))

open Classical in
/-- The length of the times in `[jb, jv)` at which one of the four centered chord errors of the
frame exceeds one. -/
def badLength {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]
    (L : Leg l n Ωs) (κ₀ lam : ℝ) (jb jv : ℕ) {d₁ : ℕ} (U : Matrix (Site l) (Fin d₁) ℝ)
    (x₁ : Site l) (ω : GridSpace (Site l) n Ωs) : ℝ :=
  ∑ j ∈ Finset.Ico jb jv with ∃ i, 1 < centErr κ₀ lam (L.dat ω j) U x₁ i, (L.t (j + 1) - L.t j)

/-- The start of the last quarter: `g ≤ log(100 max y ∑_j‖x_j‖₁² + κ)` and `K a f ≤ Ca` are together
at most `5c₅av/12`, from (34.5) [eq:L18] only. -/
theorem quarter_numeric (c₅ lam Cκ Ce : ℝ) (e : ℕ) (hc : 0 < c₅) (hlam : 0 < lam) (hCκ : 0 ≤ Cκ)
    (hCe : 0 ≤ Ce) : ∃ ε₂ : ℝ, 0 < ε₂ ∧ ∀ ε₁ a₀ a r v u b : ℝ, 0 < ε₁ → ε₁ ≤ ε₂ → a₀ ≤ 1 → 0 ≤ b →
      1 ≤ u → RankRatios ε₁ a₀ a r v u b →
      Real.log (100 * Real.exp (Ce * (1 + b + √v + v / √u)) * u ^ e +
          Real.exp (Cκ * (1 + r) - lam * (3 / 4 * v - r))) + Ce * a ≤ 5 / 12 * (c₅ * (a * v)) := by
  have hK : 0 < 4 * (Cκ + 1) := by linarith
  have hS : 0 < 12 * (5 + 2 * Ce + e) := by positivity
  refine ⟨min (lam / (4 * (Cκ + 1))) (min (1 / 4) (5 * c₅ / (12 * (5 + 2 * Ce + e)))),
    lt_min (by positivity) (lt_min (by norm_num) (by positivity)), ?_⟩
  intro ε₁ a₀ a r v u b hε hε2 ha₀ hb hu h
  obtain ⟨hε3, hε4⟩ := le_min_iff.1 hε2
  obtain ⟨hε5, hε6⟩ := le_min_iff.1 hε4
  obtain ⟨hv, -, -, -⟩ := ratios_large h hε ha₀ hu
  obtain ⟨⟨ha0, haa⟩, hsmall, hstart, hlate, -⟩ := h
  have ha1 : a ≤ 1 := haa.trans ha₀
  have hl : 0 ≤ Real.log u := Real.log_nonneg hu
  have hq1 : 0 ≤ √v := Real.sqrt_nonneg _
  have hq2 : 0 ≤ v / √u := div_nonneg hv.le (Real.sqrt_nonneg _)
  obtain ⟨M, hM⟩ : ∃ M, M = ε₁ * (a * v) := ⟨_, rfl⟩
  rw [← hM] at hsmall
  have hM1 : 1 ≤ M := by linarith
  have hMv : M ≤ ε₁ * v := by
    rw [hM]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hv.le ha1) hε.le
  -- the decayed regularizer is at most one
  have hκ : Real.exp (Cκ * (1 + r) - lam * (3 / 4 * v - r)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    rw [le_div_iff₀ hK] at hε3
    have h1 : Cκ * (1 + r) ≤ Cκ * (2 * (ε₁ * v)) :=
      mul_le_mul_of_nonneg_left (by linarith) hCκ
    have h2 : lam * r ≤ lam * (1 / 4 * v) :=
      mul_le_mul_of_nonneg_left (hstart.trans (mul_le_mul_of_nonneg_right hε5 hv.le)) hlam.le
    have h3 := mul_le_mul_of_nonneg_right hε3 hv.le
    have h4 : 0 ≤ ε₁ * v := by positivity
    linarith
  have hpow : u ^ e ≤ Real.exp (e * M) := by
    rw [← Real.exp_log (show 0 < u by linarith), ← Real.exp_natCast_mul]
    exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _))
  have hent : Real.exp (Ce * (1 + b + √v + v / √u)) ≤ Real.exp (Ce * M) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by linarith) hCe)
  have hE : 1 ≤ Real.exp (Ce * M + e * M) := Real.one_le_exp (by positivity)
  have h101 : (101 : ℝ) ≤ Real.exp (5 * M) := by
    refine le_trans ?_ (Real.exp_le_exp.2 (show ((5 : ℕ) : ℝ) * 1 ≤ 5 * M by push_cast; linarith))
    rw [Real.exp_natCast_mul]
    have := Real.exp_one_gt_d9
    exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) this.le 5)
  have hlog : Real.log (100 * Real.exp (Ce * (1 + b + √v + v / √u)) * u ^ e +
      Real.exp (Cκ * (1 + r) - lam * (3 / 4 * v - r))) ≤ 5 * M + (Ce * M + e * M) := by
    rw [Real.log_le_iff_le_exp (by positivity), Real.exp_add (5 * M)]
    calc _ ≤ 100 * Real.exp (Ce * M) * Real.exp (e * M) + 1 := by gcongr
      _ = 100 * Real.exp (Ce * M + e * M) + 1 := by rw [Real.exp_add]; ring
      _ ≤ 101 * Real.exp (Ce * M + e * M) := by linarith
      _ ≤ _ := by gcongr
  have hCa : Ce * a ≤ Ce * M := mul_le_mul_of_nonneg_left (ha1.trans hM1) hCe
  have hav : 0 < a * v := mul_pos ha0 hv
  rw [le_div_iff₀ hS] at hε6
  have h5 := mul_le_mul_of_nonneg_right hε6 hav.le
  have h6 : (5 + 2 * Ce + e) * M ≤ 5 / 12 * (c₅ * (a * v)) := by
    rw [hM]
    linarith
  linarith

/-! ### The two stochastic sums -/

/-- The law of the grid is a probability measure. -/
private theorem quarter_prob {ι : Type} [Fintype ι] {n : ℕ} {Ωs : Fin (n + 1) → Type}
    [∀ k, MeasurableSpace (Ωs k)] (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] :
    IsProbabilityMeasure (gridMeasure (ι := ι) P) := by
  have : IsProbabilityMeasure (stdGauss ι) := by unfold stdGauss; infer_instance
  unfold gridMeasure
  infer_instance

/-- The linear part of the noise on the last quarter, conditionally on an event of the past at
`k₀`: where the variances are at most `b_i` with `∑ b_i ≤ σ²`, the sum reaches `ρ` with probability
at most `2e^{−ρ²/(2σ²)}`. -/
private theorem quarter_linear {ι : Type} [Fintype ι] {n : ℕ} {Ωs : Fin (n + 1) → Type}
    [∀ k, MeasurableSpace (Ωs k)] (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)]
    (g : GridNodes n) {γ σ ρ : ℝ} (x : ℝ) (hγ : 0 < γ) (hσ : 0 < σ) (hρ : 0 ≤ ρ) {k₀ jb jv : ℕ}
    (hj : jb ≤ jv) (a : ℕ → GridSpace ι n Ωs → ι → ℝ)
    (ha : ∀ i, jb ≤ i → ∀ y, Measurable[gridPast (k₀ + i)] fun ω => a i ω y) (b : ℕ → ℝ)
    (hb : ∀ i, 0 ≤ b i) (hbσ : ∑ i ∈ Finset.Ico jb jv, b i ≤ σ ^ 2) {A : Set (GridSpace ι n Ωs)}
    (hA : MeasurableSet[gridPast k₀] A) :
    (gridMeasure P).real (A ∩ {ω | (∀ i ∈ Finset.Ico jb jv,
        g.stepVarN γ (k₀ + i) * ∑ y, a i ω y ^ 2 ≤ b i) ∧
      ρ ≤ |∑ i ∈ Finset.Ico jb jv, boxInd x (drawAt ω (k₀ + i)) * √(g.stepVarN γ (k₀ + i)) *
        ∑ y, a i ω y * drawAt ω (k₀ + i) y|}) ≤
      2 * Real.exp (-ρ ^ 2 / (2 * σ ^ 2)) * (gridMeasure P).real A := by
  classical
  have : IsProbabilityMeasure (gridMeasure (ι := ι) P) := quarter_prob P
  have hshift : ∀ f : ℕ → ℝ, ∑ j ∈ Finset.Ico (k₀ + jb) (k₀ + jv), f j =
      ∑ i ∈ Finset.Ico jb jv, f (k₀ + i) := fun f => by
    rw [Finset.sum_Ico_add, Nat.add_comm jb, Nat.add_comm jv]
  -- the coefficients, set to zero where the variance is too large
  obtain ⟨T, hT⟩ : ∃ T : ℕ → Set (GridSpace ι n Ωs), T = fun k =>
      {ω | k₀ + jb ≤ k ∧ g.stepVarN γ k * ∑ z, a (k - k₀) ω z ^ 2 ≤ b (k - k₀)} := ⟨_, rfl⟩
  obtain ⟨a', ha'⟩ : ∃ a' : ℕ → GridSpace ι n Ωs → ι → ℝ, a' = fun k ω y =>
      (T k).indicator (fun ω => a (k - k₀) ω y) ω := ⟨_, rfl⟩
  have hin : ∀ k ω, ω ∈ T k → ∀ y, a' k ω y = a (k - k₀) ω y := fun k ω h y => by
    rw [ha']
    exact Set.indicator_of_mem h _
  have hout : ∀ k ω, ω ∉ T k → ∀ y, a' k ω y = 0 := fun k ω h y => by
    rw [ha']
    exact Set.indicator_of_notMem h _
  have hmeas : ∀ k y, Measurable[gridPast k] fun ω => a' k ω y := by
    intro k y
    by_cases hk : k₀ + jb ≤ k
    · have hm : ∀ z, Measurable[gridPast k] fun ω => a (k - k₀) ω z := fun z => by
        have := ha (k - k₀) (by omega) z
        rwa [show k₀ + (k - k₀) = k by omega] at this
      have hTm : MeasurableSet[gridPast k] (T k) := by
        have e : T k = {ω | g.stepVarN γ k * ∑ z, a (k - k₀) ω z ^ 2 ≤ b (k - k₀)} := by
          rw [hT]
          ext ω
          simp only [Set.mem_ofPred_eq, hk, true_and]
        rw [e]
        exact measurableSet_le ((Finset.measurable_sum _ fun z _ =>
          (hm z).pow_const 2).const_mul _) measurable_const
      rw [ha']
      exact (hm y).indicator hTm
    · have e : (fun ω => a' k ω y) = fun _ => 0 := funext fun ω =>
        hout k ω (fun h => hk (by rw [hT] at h; exact h.1)) y
      rw [e]
      exact measurable_const
  have hterm : ∀ k ω, k₀ + jb ≤ k → g.stepVarN γ k * ∑ y, a' k ω y ^ 2 ≤ b (k - k₀) := by
    intro k ω hk
    by_cases h : ω ∈ T k
    · simp only [hin k ω h]
      rw [hT] at h
      exact h.2
    · simp only [hout k ω h]
      simpa using hb _
  obtain ⟨u, hu⟩ : ∃ u : ℕ → ℕ, u = fun i => k₀ + if i = 0 then jb else jv := ⟨_, rfl⟩
  have hu0 : u 0 = k₀ + jb := by simp [hu]
  have hu1 : u 1 = k₀ + jv := by simp [hu]
  have humono : Monotone u := by
    intro i i' h
    rw [hu]
    dsimp only
    split_ifs <;> omega
  have key := grid_condUnitMax ι n Ωs P g γ x σ ρ 1 u a' A hγ hσ hρ humono hmeas
    (fun i hi ω => by
      obtain rfl : i = 0 := by omega
      rw [zero_add, hu0, hu1, hshift]
      refine (Finset.sum_le_sum fun i hi => ?_).trans hbσ
      have := hterm (k₀ + i) ω (by have := (Finset.mem_Ico.1 hi).1; omega)
      rwa [Nat.add_sub_cancel_left] at this)
    (by rw [hu0]; exact gridPast_mono (Nat.le_add_right _ _) _ hA)
  rw [Nat.cast_one, mul_one] at key
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans key
  rintro ω ⟨hωA, hω, hρω⟩
  refine ⟨hωA, 0, Nat.zero_lt_one, k₀ + jv, ?_, ?_, ?_⟩
  · rw [hu0]; omega
  · rw [zero_add, hu1]
  · rw [hu0, hshift]
    refine hρω.trans_eq (congrArg abs (Finset.sum_congr rfl fun i hi => ?_))
    have hmem : ω ∈ T (k₀ + i) := by
      rw [hT]
      refine ⟨by have := (Finset.mem_Ico.1 hi).1; omega, ?_⟩
      rw [Nat.add_sub_cancel_left]
      exact hω i hi
    simp only [hin _ ω hmem, Nat.add_sub_cancel_left]

/-- The centered bounded remainders on the last quarter, conditionally on an event of the past at
`k₀`: their sum reaches `1` with probability at most `2e^{−1/(2S)}` if the squares of their bounds
have a sum at most `S`. -/
private theorem quarter_rem {ι : Type} [Fintype ι] {n : ℕ} {Ωs : Fin (n + 1) → Type}
    [∀ k, MeasurableSpace (Ωs k)] (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)]
    {k₀ jb jv : ℕ} (hjv : jv ≤ n) (dd : ℕ → GridSpace ι n Ωs → ℝ) (c : ℕ → ℝ)
    (hm : ∀ i, jb ≤ i → Measurable[gridPast (k₀ + i + 1)] (dd i))
    (h0 : ∀ i, jb ≤ i → (gridMeasure P)[dd i | gridPast (k₀ + i)] =ᵐ[gridMeasure P] 0)
    (hc : ∀ i ω, |dd i ω| ≤ c i) {S : ℝ} (hS : ∑ i ∈ Finset.range n, c i ^ 2 ≤ S)
    {A : Set (GridSpace ι n Ωs)} (hA : MeasurableSet[gridPast k₀] A) :
    (gridMeasure P).real (A ∩ {ω | 1 ≤ |∑ i ∈ Finset.Ico jb jv, dd i ω|}) ≤
      2 * Real.exp (-1 / (2 * S)) * (gridMeasure P).real A := by
  have : IsProbabilityMeasure (gridMeasure (ι := ι) P) := quarter_prob P
  obtain ⟨Y, hY⟩ : ∃ Y : ℕ → GridSpace ι n Ωs → ℝ,
      Y = fun j ω => ∑ i ∈ Finset.range j, dd (jb + i) ω := ⟨_, rfl⟩
  have hinc : ∀ j ω, Y (j + 1) ω - Y j ω = dd (jb + j) ω := fun j ω => by
    rw [hY]
    dsimp only
    rw [Finset.sum_range_succ, add_sub_cancel_left]
  have hYv : ∀ ω, ∑ i ∈ Finset.Ico jb jv, dd i ω = Y (jv - jb) ω := fun ω => by
    rw [hY]
    exact Finset.sum_Ico_eq_sum_range _ _ _
  obtain ⟨S', hS'⟩ : ∃ S', S' = ∑ j ∈ Finset.range (jv - jb), c (jb + j) ^ 2 := ⟨_, rfl⟩
  have hS0 : 0 ≤ S' := hS' ▸ Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hSS : S' ≤ S := by
    rw [hS', ← Finset.sum_Ico_eq_sum_range (fun i => c i ^ 2)]
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (fun i hi => ?_)
      fun _ _ _ => sq_nonneg _) hS
    exact Finset.mem_range.2 ((Finset.mem_Ico.1 hi).2.trans_le hjv)
  rcases hS0.eq_or_lt with h | hpos
  · -- all remainders vanish
    have hz : A ∩ {ω | 1 ≤ |∑ i ∈ Finset.Ico jb jv, dd i ω|} = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun ω hω => ?_
      have h1 : ∑ i ∈ Finset.Ico jb jv, dd i ω = 0 := by
        rw [hYv, hY]
        refine Finset.sum_eq_zero fun j hj => ?_
        have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).1
          (hS'.symm.trans h.symm) j hj
        have h3 := hc (jb + j) ω
        rw [pow_eq_zero_iff two_ne_zero] at h2
        rw [h2] at h3
        exact abs_nonpos_iff.1 h3
      have h2 := hω.2
      rw [Set.mem_ofPred_eq, h1, abs_zero] at h2
      linarith
    rw [hz, measureReal_empty]
    positivity
  · have key := grid_condAzuma ι n Ωs P (k₀ + jb) (jv - jb) Y (fun j => c (jb + j)) A
      (fun j => by
        rw [hY]
        refine Finset.measurable_sum _ fun i hi => ?_
        have h2 := Finset.mem_range.1 hi
        exact (hm (jb + i) (by omega)).mono (gridPast_mono (by omega)) le_rfl)
      (fun ω => by rw [hY]; exact Finset.sum_range_zero _)
      (fun j ω => by rw [hinc]; exact hc _ ω)
      (fun j => by
        have e : (fun ω => Y (j + 1) ω - Y j ω) = dd (jb + j) := funext (hinc j)
        rw [e, Nat.add_assoc]
        exact h0 _ (Nat.le_add_right _ _))
      (gridPast_mono (Nat.le_add_right _ _) _ hA) 1 one_pos
    refine (measureReal_mono ?_ (measure_ne_top _ _)).trans (key.trans ?_)
    · rintro ω ⟨hωA, hω⟩
      refine ⟨hωA, jv - jb, le_rfl, ?_⟩
      rw [← hYv]
      exact hω
    · refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_)
        zero_le_two) measureReal_nonneg
      rw [← hS', one_pow, neg_div, neg_div, neg_le_neg_iff]
      exact one_div_le_one_div_of_le (by linarith) (by linarith)

/-! ### Measurability -/

/-- The fields of the state `p = (Z, s)`. -/
private theorem quarter_fields {l : ℕ} [NeZero l] (H0 : Matrix (Site l) (Site l) ℂ) (E γ : ℝ)
    (p : (Site l → ℝ) × ℝ) :
    (stateData' H0 E γ p).m = 1 / γ ∧ (stateData' H0 E γ p).β = remVar γ p.2 ∧
      (stateData' H0 E γ p).G = stateG' H0 E γ p := by
  simp only [stateData', stateG', and_self]

/-- The determinant of a matrix with measurable entries is measurable. -/
private theorem quarter_det_meas {Ω n : Type*} [MeasurableSpace Ω] [Fintype n] [DecidableEq n]
    (M : Ω → Matrix n n ℝ) (hM : ∀ i j, Measurable fun ω => M ω i j) :
    Measurable fun ω => (M ω).det := by
  simp_rw [Matrix.det_apply']
  exact Finset.measurable_sum _ fun σ _ =>
    measurable_const.mul (Finset.measurable_prod _ fun i _ => hM _ _)

/-- `log det B` and `F/n²` are measurable along a family of states. -/
private theorem quarter_meas_data {α : Type*} [MeasurableSpace α] {l : ℕ} [NeZero l] {m : ℕ}
    (d : α → RespData l) (U : α → Matrix (Site l) (Fin m) ℝ) (κ₀ lam : ℝ)
    (hm : Measurable fun q => (d q).m) (hβ : Measurable fun q => (d q).β)
    (hGe : ∀ a b, Measurable fun q => (d q).G a b) (hν : ∀ a, Measurable fun q => (d q).ν a)
    (hUe : ∀ a i, Measurable fun q => U q a i) :
    (Measurable fun q => frameLog κ₀ lam (U q) (d q)) ∧
      Measurable fun q => frameFn κ₀ lam (U q) (d q) := by
  have hy : ∀ a, Measurable fun q => (d q).y a := fun a => Complex.measurable_im.comp (hν a)
  have hreg : Measurable fun q => regOf κ₀ lam (d q) :=
    ((hm.mul hβ).pow_const lam).const_mul κ₀
  have hM : ∀ i j, Measurable fun q => frameB κ₀ lam (U q) (d q) i j := by
    intro i j
    have e : (fun q => frameB κ₀ lam (U q) (d q) i j) = fun q =>
        (∑ b, ∑ a, U q a i * ((d q).G a b).im * U q b j) +
          regOf κ₀ lam (d q) * (1 : Matrix (Fin m) (Fin m) ℝ) i j := by
      funext q
      simp only [frameB, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
        Matrix.transpose_apply, Matrix.map_apply, Finset.sum_mul]
    rw [e]
    refine Measurable.add (Finset.measurable_sum _ fun b _ => Finset.measurable_sum _ fun a _ =>
      ?_) (hreg.mul_const _)
    exact ((hUe a i).mul (Complex.measurable_im.comp (hGe a b))).mul (hUe b j)
  have hdet := quarter_det_meas (fun q => frameB κ₀ lam (U q) (d q)) hM
  refine ⟨Real.measurable_log.comp hdet, ?_⟩
  have hinv : ∀ i j, Measurable fun q => (frameB κ₀ lam (U q) (d q))⁻¹ i j := by
    intro i j
    simp_rw [Matrix.inv_def, Matrix.smul_apply, Matrix.adjugate_apply, Ring.inverse_eq_inv',
      smul_eq_mul]
    refine hdet.inv.mul (quarter_det_meas _ fun a b => ?_)
    simp only [Matrix.updateRow_apply]
    split_ifs
    · exact measurable_const
    · exact hM a b
  have hX : ∀ x i, Measurable fun q => frameX (U q) (d q) x i := by
    intro x i
    have e : (fun q => frameX (U q) (d q) x i) = fun q =>
        ((Real.sqrt ((d q).β * (d q).y x) : ℝ) : ℂ) * ∑ b, (d q).G x b * (U q b i : ℂ) := by
      funext q
      rw [frameX, Matrix.mul_assoc, Rmat, Matrix.diagonal_mul, Matrix.mul_apply]
      rfl
    rw [e]
    exact (Complex.measurable_ofReal.comp ((hβ.mul (hy x)).sqrt)).mul
      (Finset.measurable_sum _ fun b _ => (hGe x b).mul (Complex.measurable_ofReal.comp (hUe b i)))
  have hu : ∀ x, Measurable fun q => frameu κ₀ lam (U q) (d q) x := by
    intro x
    simp_rw [frameu, Matrix.mul_apply, Matrix.transpose_apply, frameBi, Matrix.map_apply]
    exact Finset.measurable_sum _ fun j _ => (Finset.measurable_sum _ fun i _ =>
      (hX x i).mul (Complex.measurable_ofReal.comp (hinv i j))).mul (hX x j)
  have hmass : ∀ x, Measurable fun q => (d q).mass x := fun x =>
    (hβ.div hm).mul ((hy x).pow_const 2)
  have hF : Measurable fun q => frameF κ₀ lam (U q) (d q) :=
    Finset.measurable_sum _ fun x _ => ((hu x).norm.pow_const 2).div (hmass x)
  exact hF.div_const _

/-- The observable is Borel in the base matrix, the frame and the potential. -/
private theorem quarter_obs_meas {l : ℕ} [NeZero l] (m : ℕ) (E γ : ℝ) (hγ : 0 < γ)
    (κ₀ lam K t : ℝ) :
    Measurable fun q : ({H : Matrix (Site l) (Site l) ℂ // RealSym H} ×
        Matrix (Site l) (Fin m) ℝ) × (Site l → ℝ) =>
      respObs κ₀ lam K q.1.2 (stateData' q.1.1.val E γ (q.2, t)) := by
  obtain ⟨-, hν, hG⟩ := rootField_smooth' (l := l) E γ hγ
  have hq : Measurable fun q : ({H : Matrix (Site l) (Site l) ℂ // RealSym H} ×
      Matrix (Site l) (Fin m) ℝ) × (Site l → ℝ) => (q.1.1, (q.2, t)) :=
    (measurable_fst.comp measurable_fst).prodMk (measurable_snd.prodMk measurable_const)
  have h1 := hG.comp hq
  have h2 := hν.comp hq
  have hf := fun q : ({H : Matrix (Site l) (Site l) ℂ // RealSym H} ×
      Matrix (Site l) (Fin m) ℝ) × (Site l → ℝ) => quarter_fields q.1.1.val E γ (q.2, t)
  have hm : Measurable fun q : ({H : Matrix (Site l) (Site l) ℂ // RealSym H} ×
      Matrix (Site l) (Fin m) ℝ) × (Site l → ℝ) => (stateData' q.1.1.val E γ (q.2, t)).m := by
    simp only [(hf _).1]
    exact measurable_const
  have hβ : Measurable fun q : ({H : Matrix (Site l) (Site l) ℂ // RealSym H} ×
      Matrix (Site l) (Fin m) ℝ) × (Site l → ℝ) => (stateData' q.1.1.val E γ (q.2, t)).β := by
    simp only [(hf _).2.1]
    exact measurable_const
  have h := quarter_meas_data
    (fun q : ({H : Matrix (Site l) (Site l) ℂ // RealSym H} × Matrix (Site l) (Fin m) ℝ) ×
      (Site l → ℝ) => stateData' q.1.1.val E γ (q.2, t))
    (fun q => q.1.2) κ₀ lam hm hβ (fun _ _ => h1.eval_matrix)
    (fun _ => h2.eval) fun _ _ => (measurable_snd.comp measurable_fst).eval_matrix
  have e : ∀ q : ({H : Matrix (Site l) (Site l) ℂ // RealSym H} × Matrix (Site l) (Fin m) ℝ) ×
      (Site l → ℝ), respObs κ₀ lam K q.1.2 (stateData' q.1.1.val E γ (q.2, t)) =
      frameLog κ₀ lam q.1.2 (stateData' q.1.1.val E γ (q.2, t)) / m +
        K * (m * γ) * frameFn κ₀ lam q.1.2 (stateData' q.1.1.val E γ (q.2, t)) := fun q => by
    rw [respObs, (quarter_fields q.1.1.val E γ (q.2, t)).1, div_div_eq_mul_div, div_one]
  simp only [e]
  exact (h.1.div_const _).add (h.2.const_mul _)

/-- The derivatives of the observable at a node, restricted to the alive runs inside the guard, are
functions of the past at the node. -/
private theorem quarter_grad {gp : GuardPar} {aH Ng N0 AF D Cr κ₀ lam : ℝ} {l : ℕ} [NeZero l]
    {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)] {r : Run l n Ωs}
    (hR : Unif.RunHyps r gp aH Ng N0 AF D) (hgp : 0 < gp.q ∧ gp.q < 1) {m : ℕ} (hm : 1 ≤ m)
    (hmγ : m * r.γ ≤ 1) (hκ : r.γ ≤ κ₀) (hκC : κ₀ ≤ Real.exp (Cr * pVol l)) (hlam : 0 < lam)
    (hlam1 : lam ≤ 1 / 100) {U : GridSpace (Site l) n Ωs → Matrix (Site l) (Fin m) ℝ}
    (hU : Measurable[gridPast r.k₀] U) (hUs : ∀ ω, hsSq (toC (U ω)) ≤ Real.exp (Cr * pVol l))
    (i : ℕ) (y : Site l) : Measurable[gridPast (r.k₀ + i)] fun ω =>
      {ω | (r.st ω i).1 = true ∧ (r.st ω i).2 ∈ r.guard ω (r.k₀ + i)}.indicator (fun ω =>
        fderiv ℝ (fOf (r.H0 ω) r.E r.γ (respObs κ₀ lam 2 (U ω)) (r.t i)) (r.st ω i).2
          (Pi.single y 1)) ω := by
  obtain ⟨c, hc, a₀, a₂, C, H⟩ := respObs_cap gp.q ⟨hgp.1.le, hgp.2⟩ aH Cr
  obtain ⟨hZ, hAm, -, -⟩ :=
    Unif.run_adapted gp aH D l n Ωs r Ng N0 AF (fun _ => 0) i hR measurable_const
  obtain ⟨hgpr, hB, -, hBM, ⟨hγ, hγ1, hγV, -⟩, hE, hT⟩ := hR
  obtain ⟨B, hBdef⟩ : ∃ B : Set (GridSpace (Site l) n Ωs), B =
      {ω | (r.st ω i).1 = true ∧ (r.st ω i).2 ∈ r.guard ω (r.k₀ + i)} := ⟨_, rfl⟩
  rw [← hBdef] at hAm ⊢
  have hl : (0 : ℝ) < (l : ℝ) ^ 2 := pow_pos (Nat.cast_pos.2 (NeZero.pos l)) 2
  -- the observable is differentiable at the points of the guard
  have hdiff : ∀ ω ∈ B, DifferentiableAt ℝ
      (fOf (r.H0 ω) r.E r.γ (respObs κ₀ lam 2 (U ω)) (r.t i)) (r.st ω i).2 := by
    intro ω hω
    rw [hBdef] at hω
    have hcp := derivCaps_guard_capped r ω (r.k₀ + i) _ hω.2
    rw [hgpr] at hcp
    have h0 : 0 ≤ gridTime r.g (r.k₀ + i) := by
      rw [← r.g.time_zero]
      exact r.g.strictMono.monotone (Fin.zero_le _)
    have hle : gridTime r.g (r.k₀ + i) ≤ gridTime r.g n :=
      r.g.strictMono.monotone (Fin.mk_le_mk.2 ((min_le_right _ n).trans (min_self n).ge))
    have hJ := H l m (r.H0 ω) r.E r.γ (gridTime r.g (r.k₀ + i)) κ₀ lam 2 _ (U ω) (hBM ω) hE hγ hγ1
      hγV h0 (hle.trans hT) hcp hκ hκC hlam hlam1 hm hmγ (hUs ω) zero_le_two le_rfl
    have hrad : 0 ≤ c * ((l : ℝ) ^ 2) ^ (-a₀) := by positivity
    have h3 := (hJ (r.st ω i).2 (gridTime r.g (r.k₀ + i)) (by rw [sub_self, norm_zero]; exact hrad)
      (by rw [sub_self, abs_zero]; exact hrad)).1
    have h4 : ContDiffAt ℝ 3 (fun Z : Site l → ℝ => (Z, gridTime r.g (r.k₀ + i))) (r.st ω i).2 :=
      contDiffAt_id.prodMk contDiffAt_const
    exact (ContDiffAt.comp (g := fun p => respObs κ₀ lam 2 (U ω) (stateData' (r.H0 ω) r.E r.γ p))
      (r.st ω i).2 h3 h4).differentiableAt (by norm_num)
  have hθ : Measurable[gridPast (r.k₀ + i)] fun ω =>
      ((⟨r.H0 ω, hB.2 ω⟩, U ω) : {H : Matrix (Site l) (Site l) ℂ // RealSym H} ×
        Matrix (Site l) (Fin m) ℝ) :=
    ((hB.1.mono (gridPast_mono (Nat.le_add_right _ _)) le_rfl).subtype_mk).prodMk
      (hU.mono (gridPast_mono (Nat.le_add_right _ _)) le_rfl)
  have hF := quarter_obs_meas (l := l) m r.E r.γ hγ κ₀ lam 2 (r.t i)
  let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast (r.k₀ + i)
  obtain ⟨f, hf⟩ : ∃ f : GridSpace (Site l) n Ωs → (Site l → ℝ) → ℝ, f = fun ω =>
      fOf (r.H0 ω) r.E r.γ (respObs κ₀ lam 2 (U ω)) (r.t i) := ⟨_, rfl⟩
  have hfm : ∀ w : Site l → ℝ, Measurable fun ω => f ω ((r.st ω i).2 + w) := fun w => by
    have h := hF.comp (hθ.prodMk (hZ.add_const w))
    simp only [Function.comp_def] at h
    simp only [hf, fOf]
    exact h
  have hdiff' : ∀ ω ∈ B, DifferentiableAt ℝ (f ω) (r.st ω i).2 := by
    rw [hf]
    exact hdiff
  have hgoal : Measurable fun ω => B.indicator (fun ω =>
      fderiv ℝ (f ω) (r.st ω i).2 (Pi.single y 1)) ω := by
    -- the limit of the difference quotients
    obtain ⟨h, hh⟩ : ∃ h : ℕ → ℝ, h = fun N : ℕ => 1 / ((N : ℝ) + 1) := ⟨_, rfl⟩
    have hQ : ∀ N, Measurable (B.indicator fun ω =>
        (h N)⁻¹ • (f ω ((r.st ω i).2 + h N • Pi.single y 1) - f ω ((r.st ω i).2 + 0))) :=
      fun N => by
        refine Measurable.indicator ?_ hAm
        exact ((hfm (h N • Pi.single y 1)).sub (hfm 0)).const_mul _
    refine measurable_of_tendsto_metrizable hQ
      (tendsto_pi_nhds.2 fun ω => ?_)
    by_cases hω : ω ∈ B
    · have hline : HasDerivAt (fun τ : ℝ => (r.st ω i).2 + τ • Pi.single y (1 : ℝ))
          (Pi.single y 1) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single y (1 : ℝ))).const_add
          (r.st ω i).2
      have hF0 : HasFDerivAt (f ω) (fderiv ℝ (f ω) (r.st ω i).2)
          ((r.st ω i).2 + (0 : ℝ) • Pi.single y (1 : ℝ)) := by
        rw [zero_smul, add_zero]
        exact (hdiff' ω hω).hasFDerivAt
      have hl := (hF0.comp_hasDerivAt (0 : ℝ) hline).tendsto_slope_zero
      simp only [Function.comp_def, zero_add, zero_smul] at hl
      have hh0 : Filter.Tendsto h Filter.atTop (nhdsWithin 0 {0}ᶜ) := by
        rw [hh]
        refine tendsto_nhdsWithin_iff.2
          ⟨tendsto_one_div_add_atTop_nhds_zero_nat, Filter.Eventually.of_forall fun N => ?_⟩
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
        positivity
      simp only [Set.indicator_of_mem hω]
      exact hl.comp hh0
    · simp only [Set.indicator_of_notMem hω]
      exact tendsto_const_nhds
  rw [hf] at hgoal
  exact hgoal

/-! ### The drift along the last quarter -/

/-- The increment of time at a step, and the variance of the draw against the bracket rate. -/
private theorem quarter_time {n : ℕ} (g : GridNodes n) {γ : ℝ} (hγ : 0 < γ) (k : ℕ) :
    0 ≤ gridTime g (k + 1) - gridTime g k ∧
      g.stepVarN γ k ≤ (gridTime g (k + 1) - gridTime g k) * remVar γ (gridTime g k) := by
  have hmono : gridTime g k ≤ gridTime g (k + 1) :=
    g.strictMono.monotone (Fin.mk_le_mk.2 (min_le_min_right n (Nat.le_succ k)))
  have hβ : 0 ≤ remVar γ (gridTime g k) := mul_nonneg hγ.le (Real.exp_pos _).le
  refine ⟨sub_nonneg.2 hmono, ?_⟩
  by_cases hk : k < n
  · have e1 : gridTime g k = g.time (Fin.castSucc ⟨k, hk⟩) :=
      congrArg g.time (Fin.ext (Nat.min_eq_left hk.le))
    have e2 : gridTime g (k + 1) = g.time (Fin.succ ⟨k, hk⟩) :=
      congrArg g.time (Fin.ext (Nat.min_eq_left (Nat.succ_le_of_lt hk)))
    have hsv : g.stepVarN γ k = remVar γ (gridTime g k) - remVar γ (gridTime g (k + 1)) := by
      rw [e1, e2]
      simp [GridNodes.stepVarN, hk, GridNodes.stepVar]
    obtain ⟨δ, hδ⟩ : ∃ δ, δ = gridTime g (k + 1) - gridTime g k := ⟨_, rfl⟩
    have hexp : remVar γ (gridTime g (k + 1)) = remVar γ (gridTime g k) * Real.exp (-δ) := by
      unfold remVar
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      rw [hδ]
      ring
    rw [hsv, hexp, ← hδ]
    have h1 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-δ)) hβ
    linarith
  · have hsv : g.stepVarN γ k = 0 := by simp [GridNodes.stepVarN, hk]
    rw [hsv]
    exact mul_nonneg (sub_nonneg.2 hmono) hβ

/-- The drift of the observable at one node: at most `c₄a/100`, and at most `−.99c₄a` if
`Tr W*W ≥ n/2` implies `D₂ ≥ c₃n²`; here `c₄ = c₂c₃/2` and `a/2 ≤ n/u ≤ a`. -/
private theorem quarter_rate {lam c₂ c₃ c₄ a tr D₂ n u γ Ce G : ℝ} (hlam : 0 < lam) (hc₂ : 0 < c₂)
    (hc₃ : 0 < c₃) (hc₄ : c₄ = c₂ * c₃ / 2) (hn : 0 < n) (hu : 0 < u) (hγ : γ = 1 / u)
    (ha1 : a / 2 ≤ n / u) (ha2 : n / u ≤ a) (hal : 2 * (c₂ * c₃) * a ≤ lam)
    (herr : Ce * √(1 / u) + Ce * (n / u) * (lam ^ 2 + n / u + 1 / n) ≤ c₄ * (n / u) / 100)
    (htr : tr ≤ n) (hD : 0 ≤ D₂)
    (hG : G ≤ Ce * √γ + Ce * (n * γ) * (lam ^ 2 + n * γ + 1 / n) - lam * (1 - tr / n) -
      c₂ * (D₂ * γ / n)) :
    G ≤ c₄ * a / 100 ∧ ((n / 2 ≤ tr → c₃ * n ^ 2 ≤ D₂) → G ≤ -(99 / 100 * (c₄ * a))) := by
  have hcc : 0 < c₂ * c₃ := mul_pos hc₂ hc₃
  have h40 : 0 < c₄ := by rw [hc₄]; positivity
  have e : n * γ = n / u := by rw [hγ]; ring
  rw [e, hγ] at hG
  have h1 : c₄ * (n / u) ≤ c₄ * a := mul_le_mul_of_nonneg_left ha2 h40.le
  constructor
  · have h2 : 0 ≤ lam * (1 - tr / n) :=
      mul_nonneg hlam.le (sub_nonneg.2 ((div_le_one hn).2 htr))
    have h3 : 0 ≤ c₂ * (D₂ * (1 / u) / n) := by positivity
    linarith
  · intro h
    have h2 := good_drift hlam ⟨hc₂, hc₃⟩ hn hu rfl
      ((mul_le_mul_of_nonneg_left ha2 (by positivity)).trans hal) htr hD h
    have h3 : c₄ * (a / 2) ≤ c₄ * (n / u) := mul_le_mul_of_nonneg_left ha1 h40.le
    have h4 : c₂ * c₃ * (n / u) = 2 * (c₄ * (n / u)) := by rw [hc₄]; ring
    have h5 := mul_pos h40 (show 0 < n / u by positivity)
    linarith

/-- The sum of the steps: a drift at most `−p` outside the bad steps and at most `q` on them. -/
private theorem quarter_path {Φ t G Lin dd er : ℕ → ℝ} {bad : ℕ → Prop} [DecidablePred bad]
    {jb jv : ℕ} (hj : jb ≤ jv) {p q : ℝ} (ht : ∀ i, 0 ≤ t (i + 1) - t i)
    (hstep : ∀ i ∈ Finset.Ico jb jv,
      |Φ (i + 1) - Φ i - ((t (i + 1) - t i) * G i + Lin i + dd i)| ≤ er i)
    (hq : ∀ i ∈ Finset.Ico jb jv, G i ≤ q) (hp : ∀ i ∈ Finset.Ico jb jv, ¬ bad i → G i ≤ -p) :
    Φ jv - Φ jb ≤ -(p * (t jv - t jb)) +
      (p + q) * (∑ i ∈ Finset.Ico jb jv with bad i, (t (i + 1) - t i)) +
      (∑ i ∈ Finset.Ico jb jv, Lin i) + (∑ i ∈ Finset.Ico jb jv, dd i) +
      (∑ i ∈ Finset.Ico jb jv, er i) := by
  have h1 : ∀ i ∈ Finset.Ico jb jv, Φ (i + 1) - Φ i ≤ -(p * (t (i + 1) - t i)) +
      (p + q) * (if bad i then t (i + 1) - t i else 0) + Lin i + dd i + er i := by
    intro i hi
    have h2 := (abs_le.1 (hstep i hi)).2
    split_ifs with hb
    · have h3 := mul_le_mul_of_nonneg_left (hq i hi) (ht i)
      linarith
    · have h3 := mul_le_mul_of_nonneg_left (hp i hi hb) (ht i)
      linarith
  have h2 := Finset.sum_le_sum h1
  rw [Finset.sum_Ico_sub Φ hj] at h2
  refine h2.trans_eq ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    Finset.sum_Ico_sub t hj, Finset.sum_filter]

/-- The balance of the last quarter in units of `c₅av`, `c₅ = .23c₄`. -/
private theorem quarter_balance {c₄ c₅ a v ε₁ T B Φb Φv g : ℝ} (hc₄ : 0 < c₄)
    (hc₅ : c₅ = 23 / 100 * c₄) (ha : 0 < a) (hε : 0 < ε₁) (hε1 : ε₁ ≤ 1 / 431)
    (hε2 : ε₁ ≤ c₅ / 100) (hv : 1 / ε₁ ≤ v) (hav : 1 / ε₁ ≤ a * v) (hT : v / 4 - 1 ≤ T)
    (hB : B ≤ v / 100) (hb : Φb ≤ 5 / 12 * (c₅ * (a * v)))
    (hΦ : Φv - Φb ≤ -(99 / 100 * (c₄ * a) * T) +
      (99 / 100 * (c₄ * a) + c₄ * a / 100) * B + c₅ * (a * v) / 4 + 1 + 1) (hg : g ≤ Φv) :
    g ≤ -(c₅ * (a * v) / 3) := by
  have hc0 : 0 < c₅ := by rw [hc₅]; positivity
  have hca : 0 < c₄ * a := mul_pos hc₄ ha
  rw [div_le_iff₀ hε] at hv hav
  have hv0 : 431 ≤ v := by
    have hv1 : 0 < v := pos_of_mul_pos_left (one_pos.trans_le hv) hε.le
    have := mul_le_mul_of_nonneg_left hε1 hv1.le
    linarith
  have h2 : 100 ≤ c₅ * (a * v) := by
    have := mul_le_mul_of_nonneg_left hε2 (mul_pos ha (by linarith : 0 < v)).le
    linarith
  have h3 := mul_le_mul_of_nonneg_left hT hca.le
  have h4 := mul_le_mul_of_nonneg_left hB hca.le
  have h5 := mul_le_mul_of_nonneg_left hv0 hca.le
  have e : c₅ * (a * v) = 23 / 100 * (c₄ * a * v) := by rw [hc₅]; ring
  rw [e] at hb hΦ h2 ⊢
  linarith

/-- The two failures together: `a²v ≥ 1/ε₁` and `u ≥ 2/c₀`, `u ≥ 4c₀` for
`c₀ = c₅²/(16Cε₁)`. -/
private theorem quarter_tail {c₅ C ε₁ c₀ a u v Ng : ℝ} (hc₅ : 0 < c₅) (hC : 0 < C) (hε : 0 < ε₁)
    (hc₀ : c₀ = c₅ ^ 2 / (16 * C * ε₁)) (hu : 1 ≤ u) (hu1 : 2 / c₀ ≤ u) (hu2 : 4 * c₀ ≤ u)
    (hv : 0 < v) (hav : 1 / ε₁ ≤ a ^ 2 * v) (hNg : u ^ 2 ≤ Ng) :
    2 * Real.exp (-(c₅ * (a * v) / 4) ^ 2 / (2 * √(C * (1 / u) * (v / 4)) ^ 2)) +
      2 * Real.exp (-1 / (2 * Ng ^ (-7 : ℝ))) ≤ Real.exp (-(c₀ * u)) := by
  have hu0 : 0 < u := by linarith
  have hc0 : 0 < c₀ := by rw [hc₀]; positivity
  have h1 : 2 * (c₀ * u) ≤ (c₅ * (a * v) / 4) ^ 2 / (2 * √(C * (1 / u) * (v / 4)) ^ 2) := by
    rw [Real.sq_sqrt (by positivity)]
    have e : (c₅ * (a * v) / 4) ^ 2 / (2 * (C * (1 / u) * (v / 4))) =
        c₅ ^ 2 / (8 * C) * u * (a ^ 2 * v) := by
      field_simp
      ring
    have e2 : 2 * (c₀ * u) = c₅ ^ 2 / (8 * C) * u * (1 / ε₁) := by
      rw [hc₀]
      field_simp
      ring
    rw [e, e2]
    exact mul_le_mul_of_nonneg_left hav (by positivity)
  have hNg1 : 1 ≤ Ng := le_trans (one_le_pow₀ hu) hNg
  have h2 : 2 * (c₀ * u) ≤ 1 / (2 * Ng ^ (-7 : ℝ)) := by
    have e : Ng ^ (-7 : ℝ) = (Ng ^ 7)⁻¹ := by
      rw [Real.rpow_neg (by linarith)]
      norm_cast
    rw [e, show 1 / (2 * (Ng ^ 7)⁻¹) = Ng ^ 7 / 2 by field_simp]
    have h3 : Ng ≤ Ng ^ 7 := le_self_pow₀ hNg1 (by norm_num)
    have h4 := mul_le_mul_of_nonneg_right hu2 hu0.le
    rw [← sq] at h4
    linarith
  have h3 : Real.exp (-(c₀ * u)) ≤ 1 / 4 := by
    rw [div_le_iff₀ hc0] at hu1
    have h4 : (4 : ℝ) ≤ Real.exp (c₀ * u) := by
      refine le_trans ?_ (Real.exp_le_exp.2 (show ((2 : ℕ) : ℝ) * 1 ≤ c₀ * u by
        push_cast; linarith))
      rw [Real.exp_natCast_mul]
      nlinarith [Real.exp_one_gt_d9]
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) h4
  have h5 : Real.exp (-(2 * (c₀ * u))) = Real.exp (-(c₀ * u)) * Real.exp (-(c₀ * u)) := by
    rw [← Real.exp_add]
    ring_nf
  have h6 := Real.exp_pos (-(c₀ * u))
  have h7 : Real.exp (-(c₅ * (a * v) / 4) ^ 2 / (2 * √(C * (1 / u) * (v / 4)) ^ 2)) ≤
      Real.exp (-(2 * (c₀ * u))) := Real.exp_le_exp.2 (by rw [neg_div]; linarith)
  have h8 : Real.exp (-1 / (2 * Ng ^ (-7 : ℝ))) ≤ Real.exp (-(2 * (c₀ * u))) :=
    Real.exp_le_exp.2 (by rw [neg_div]; linarith)
  have h9 := mul_le_mul_of_nonneg_left h3 h6.le
  linarith

/-! ### The event of the last quarter -/

/-- A potential in the guard gives a frozen state. -/
private theorem quarter_statePt {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type}
    [∀ k, MeasurableSpace (Ωs k)] {r : Run l n Ωs} (hB : r.BaseOK) (hγ : 0 < r.γ)
    {ω : GridSpace (Site l) n Ωs} {j : ℕ} (h : (r.st ω j).2 ∈ r.guard ω (r.k₀ + j)) :
    StatePt (respHam' (r.H0 ω) (r.st ω j).2) r.E (r.dat ω j) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := commOps_root (hB.2 ω) hγ h.1
  exact ⟨⟨h1, h2⟩, h3, h4, h5, h6⟩

/-- `f ≥ 0`, so that `g ≤ g + 2af`. -/
private theorem quarter_log_le {l : ℕ} [NeZero l] {H : Matrix (Site l) (Site l) ℂ} {E : ℝ}
    {d : RespData l} (hd : StatePt H E d) (κ₀ lam : ℝ) {m : ℕ} (U : Matrix (Site l) (Fin m) ℝ) :
    frameLog κ₀ lam U d / m ≤ respObs κ₀ lam 2 U d := by
  have hf : 0 ≤ frameFn κ₀ lam U d := div_nonneg (Finset.sum_nonneg fun y _ =>
    div_nonneg (sq_nonneg _) (frameRate_massPos hd y).le) (sq_nonneg _)
  have h1 : 0 ≤ 2 * ((m : ℝ) / d.m) * frameFn κ₀ lam U d :=
    mul_nonneg (mul_nonneg zero_le_two (div_nonneg (Nat.cast_nonneg _) hd.2.1.le)) hf
  rw [respObs]
  linarith

/-- The event of the last quarter for a frame of `m` columns, from the drift and the bracket at the
nodes and the decomposition of a step: it has at most the probability of the two stochastic sums. -/
private theorem quarter_event {c : LegLow} {S : LegStop} {KV KJ Ce κ₀ lam a v c₄ c₅ C' ε₁ : ℝ}
    {ν : ℕ} {C : ℕ → ℝ} {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type}
    [∀ k, MeasurableSpace (Ωs k)] (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)]
    {L : Leg l n Ωs} {jb jv m : ℕ} {U : GridSpace (Site l) n Ωs → Matrix (Site l) (Fin m) ℝ}
    (hB : L.BaseOK) (hγ : 0 < L.γ) (hNg : 1 ≤ L.Ng) (hA : MeasurableSet[gridPast L.k₀] L.A)
    (hjj : jb ≤ jv) (hjn : jv ≤ n) (hm : 1 ≤ m) (hC' : 0 < C') (hc₄ : 0 < c₄)
    (hc₅ : c₅ = 23 / 100 * c₄) (ha : 0 < a) (hv0 : 0 < v) (hε : 0 < ε₁) (hε1 : ε₁ ≤ 1 / 431)
    (hε2 : ε₁ ≤ c₅ / 100) (hv : 1 / ε₁ ≤ v) (hav : 1 / ε₁ ≤ a * v)
    (hT1 : v / 4 - 1 ≤ L.t jv - L.t jb) (hT2 : L.t jv - L.t jb ≤ v / 4)
    (hstep : StepDecomp P L.toRun jb L.Ng fun ω => respObs κ₀ lam 2 (U ω))
    (hgrad : ∀ i y, Measurable[gridPast (L.k₀ + i)] fun ω =>
      {ω | (L.st ω i).1 = true ∧ (L.st ω i).2 ∈ L.guard ω (L.k₀ + i)}.indicator (fun ω =>
        fderiv ℝ (fOf (L.H0 ω) L.E L.γ (respObs κ₀ lam 2 (U ω)) (L.t i)) (L.st ω i).2
          (Pi.single y 1)) ω)
    (hnode : ∀ ω i, RankGuard c S KV KJ Ce ν L ω i →
      RestrAt (L.dat ω i) (regOf κ₀ lam (L.dat ω i)) 1 C (U ω) →
      genAt (L.H0 ω) L.E L.γ (respObs κ₀ lam 2 (U ω)) (L.st ω i).2 (L.t i) ≤ c₄ * a / 100 ∧
      (∀ x₁, (∀ k, centErr κ₀ lam (L.dat ω i) (U ω) x₁ k ≤ 1) →
        genAt (L.H0 ω) L.E L.γ (respObs κ₀ lam 2 (U ω)) (L.st ω i).2 (L.t i) ≤
          -(99 / 100 * (c₄ * a))) ∧
      bracketAt (L.H0 ω) L.E L.γ (respObs κ₀ lam 2 (U ω)) (L.st ω i).2 (L.t i) ≤ C' * L.γ) :
    (gridMeasure P).real (L.A ∩ {ω | (∀ j ≤ jv, RankGuard c S KV KJ Ce ν L ω j) ∧
        (∀ j, jb ≤ j → j ≤ jv → RestrAt (L.dat ω j) (regOf κ₀ lam (L.dat ω j)) 1 C (U ω)) ∧
        respObs κ₀ lam 2 (U ω) (L.dat ω jb) ≤ 5 / 12 * (c₅ * (a * v)) ∧
        (∃ x₁, badLength L κ₀ lam jb jv (U ω) x₁ ω ≤ v / 100) ∧
        -(c₅ * (a * v) / 3) * m < frameLog κ₀ lam (U ω) (L.dat ω jv)}) ≤
      (2 * Real.exp (-(c₅ * (a * v) / 4) ^ 2 / (2 * √(C' * L.γ * (v / 4)) ^ 2)) +
        2 * Real.exp (-1 / (2 * L.Ng ^ (-7 : ℝ)))) * (gridMeasure P).real L.A := by
  classical
  have : IsProbabilityMeasure (gridMeasure (ι := Site l) P) := quarter_prob P
  obtain ⟨dd, ddc, er, hd1, hd2, hd3, hd4, her0, her, hinc⟩ := hstep
  have hc50 : 0 < c₅ := by rw [hc₅]; positivity
  have hσ0 : 0 < C' * L.γ * (v / 4) := by positivity
  obtain ⟨D, hD⟩ : ∃ D : ℕ → GridSpace (Site l) n Ωs → Site l → ℝ, D = fun i ω y =>
      {ω | (L.st ω i).1 = true ∧ (L.st ω i).2 ∈ L.guard ω (L.k₀ + i)}.indicator (fun ω =>
        fderiv ℝ (fOf (L.H0 ω) L.E L.γ (respObs κ₀ lam 2 (U ω)) (L.t i)) (L.st ω i).2
          (Pi.single y 1)) ω := ⟨_, rfl⟩
  have hDin : ∀ ω i, RankGuard c S KV KJ Ce ν L ω i → ∀ y, D i ω y =
      fderiv ℝ (fOf (L.H0 ω) L.E L.γ (respObs κ₀ lam 2 (U ω)) (L.t i)) (L.st ω i).2
        (Pi.single y 1) := fun ω i h y => by
    rw [hD]
    exact Set.indicator_of_mem (s := {ω | (L.st ω i).1 = true ∧
      (L.st ω i).2 ∈ L.guard ω (L.k₀ + i)}) ⟨h.node.alive, h.node.guard⟩ _
  have htime : ∀ i, 0 ≤ L.t (i + 1) - L.t i ∧ L.g.stepVarN L.γ (L.k₀ + i) ≤
      (L.t (i + 1) - L.t i) * remVar L.γ (L.t i) := fun i => quarter_time L.g hγ (L.k₀ + i)
  have h1 := quarter_linear P L.g L.x hγ (Real.sqrt_pos.2 hσ0)
    (show 0 ≤ c₅ * (a * v) / 4 by positivity) (k₀ := L.k₀) hjj D
    (fun i _ y => by rw [hD]; exact hgrad i y) (fun i => C' * L.γ * (L.t (i + 1) - L.t i))
    (fun i => mul_nonneg (by positivity) (htime i).1)
    (by
      rw [← Finset.mul_sum, Finset.sum_Ico_sub L.t hjj, Real.sq_sqrt hσ0.le]
      exact mul_le_mul_of_nonneg_left hT2 (by positivity)) hA
  have h2 := quarter_rem P (k₀ := L.k₀) (jb := jb) hjn dd ddc hd1 hd2 hd3 hd4 hA
  rw [add_mul]
  refine le_trans ?_ (add_le_add h1 h2)
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans (measureReal_union_le _ _)
  rintro ω ⟨hωA, hG, hU, hstart, ⟨x₁, hbad⟩, hend⟩
  rw [← Set.inter_union_distrib_left]
  refine ⟨hωA, ?_⟩
  by_contra hcon
  rw [Set.mem_union, not_or] at hcon
  obtain ⟨hc1, hc2⟩ := hcon
  have hmem : ∀ i ∈ Finset.Ico jb jv, jb ≤ i ∧ i < jv := fun i hi => Finset.mem_Ico.1 hi
  have hN : ∀ i ∈ Finset.Ico jb jv, _ := fun i hi =>
    hnode ω i (hG i (hmem i hi).2.le) (hU i (hmem i hi).1 (hmem i hi).2.le)
  -- the variances are below their bounds on the event
  have hvar : ∀ i ∈ Finset.Ico jb jv,
      L.g.stepVarN L.γ (L.k₀ + i) * ∑ y, D i ω y ^ 2 ≤ C' * L.γ * (L.t (i + 1) - L.t i) := by
    intro i hi
    have hb := (hN i hi).2.2
    rw [bracketAt] at hb
    simp only [hDin ω i (hG i (hmem i hi).2.le)]
    refine (mul_le_mul_of_nonneg_right (htime i).2 (Finset.sum_nonneg fun _ _ =>
      sq_nonneg _)).trans ?_
    rw [mul_assoc, mul_comm (C' * L.γ)]
    exact mul_le_mul_of_nonneg_left hb (htime i).1
  have hLin := lt_of_not_ge fun h => hc1 ⟨hvar, h⟩
  have hdd : |∑ i ∈ Finset.Ico jb jv, dd i ω| < 1 := lt_of_not_ge fun h => hc2 h
  have herr : ∑ i ∈ Finset.Ico jb jv, er i ≤ 1 := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg (fun i hi => Finset.mem_range.2
      ((hmem i hi).2.trans_le hjn)) fun i _ _ => her0 i).trans (her.trans ?_)
    exact Real.rpow_le_one_of_one_le_of_nonpos hNg (by norm_num)
  have hpath := quarter_path (Φ := fun i => respObs κ₀ lam 2 (U ω) (L.dat ω i)) (t := L.t)
    (G := fun i => genAt (L.H0 ω) L.E L.γ (respObs κ₀ lam 2 (U ω)) (L.st ω i).2 (L.t i))
    (Lin := fun i => boxInd L.x (drawAt ω (L.k₀ + i)) * √(L.g.stepVarN L.γ (L.k₀ + i)) *
      ∑ y, D i ω y * drawAt ω (L.k₀ + i) y) (dd := fun i => dd i ω) (er := er)
    (bad := fun i => ∃ k, 1 < centErr κ₀ lam (L.dat ω i) (U ω) x₁ k) hjj
    (p := 99 / 100 * (c₄ * a)) (q := c₄ * a / 100) (fun i => (htime i).1)
    (fun i hi => by
      have hg := hG i (hmem i hi).2.le
      simp only [hDin ω i hg]
      exact hinc ω i (hmem i hi).1 ((hmem i hi).2.trans_le hjn) hg.node.alive hg.node.guard)
    (fun i hi => (hN i hi).1)
    (fun i hi hb => (hN i hi).2.1 x₁ fun k => not_lt.1 fun h => hb ⟨k, h⟩)
  have hd := quarter_statePt (r := L.toRun) hB hγ (hG jv le_rfl).node.guard
  have hbad' : ∑ i ∈ Finset.Ico jb jv with ∃ k, 1 < centErr κ₀ lam (L.dat ω i) (U ω) x₁ k,
      (L.t (i + 1) - L.t i) ≤ v / 100 := by
    refine le_trans (le_of_eq ?_) hbad
    unfold badLength
    exact Finset.sum_congr (Finset.filter_congr fun _ _ => Iff.rfl) fun _ _ => rfl
  have hfin := quarter_balance hc₄ hc₅ ha hε hε1 hε2 hv hav hT1 hbad' hstart
    (by linarith [hpath, (abs_lt.1 hLin).2, (abs_lt.1 hdd).2])
    (quarter_log_le hd κ₀ lam (U ω))
  rw [div_le_iff₀ (by exact_mod_cast hm)] at hfin
  exact absurd hend (not_lt.2 hfin)

/-- The last quarter for a frame `U` of `d₁ = ⌊au⌋` columns fixed at the start. The rate `c₅`
depends on the source constant `S₀` and the mass constant only; `λ` and then `a₀` depend also on the
stop; `ε₁` and `c₀` come after `C_κ`. The event contains the guards up to `v`, (34.2) [eq:restr] at
the nodes of the last quarter, the start value, and at most `v/100` bad time. -/
theorem quarter_drop (KV S₀ : ℝ) (hKV : 1 ≤ KV) (hS₀ : 1 ≤ S₀) : ∃ c₅ : ℝ, 0 < c₅ ∧
    ∀ (S : LegStop) (low : Finset ℕ), S.Ok low → ∃ lam₀ : ℝ, 0 < lam₀ ∧ lam₀ ≤ 1 / 100 ∧
    ∀ lam : ℝ, 0 < lam → lam ≤ lam₀ → ∃ a₀ : ℝ, 0 < a₀ ∧ a₀ ≤ 1 ∧ ∀ Cκ Cs : ℝ, 0 ≤ Cκ →
    ∃ ε₁ c₀ ε : ℝ, 0 < ε₁ ∧ 0 < c₀ ∧ 0 < ε ∧ ∀ (c : LegLow) (Dt : ℝ), 0 < Dt →
    ∃ AF0 : ℝ, ∀ AF : ℝ, AF0 ≤ AF → ∃ N0 : ℝ,
      ∀ (l : ℕ) [NeZero l] (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
        (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (L : Leg l n Ωs) (jb jv : ℕ)
        (r X v a KJ Ce : ℝ) (ν : ℕ) (C : ℕ → ℝ)
        (U : GridSpace (Site l) n Ωs → Matrix (Site l) (Fin ⌊a * L.uSize⌋₊) ℝ),
        RankRun c S ε N0 AF Dt ε₁ a₀ r X v a L jv U → jb ≤ jv →
        3 / 4 * v + X ≤ L.t jb → L.t jb ≤ 3 / 4 * v + X + 1 → C 0 ≤ S₀ → C 1 ≤ S₀ →
        (∀ ω, hsSq (toC (U ω)) ≤ Real.exp (Cs * L.p)) →
      gridMeasure P (L.A ∩ {ω | (∀ j ≤ jv, RankGuard c S KV KJ Ce ν L ω j) ∧
          (∀ j, jb ≤ j → j ≤ jv →
            RestrAt (L.dat ω j) (regOf (rankK0 Cκ lam r X) lam (L.dat ω j)) 1 C (U ω)) ∧
          respObs (rankK0 Cκ lam r X) lam 2 (U ω) (L.dat ω jb) ≤ 5 / 12 * (c₅ * (a * v)) ∧
          (∃ x₁, badLength L (rankK0 Cκ lam r X) lam jb jv (U ω) x₁ ω ≤ v / 100) ∧
          -(c₅ * (a * v) / 3) * ⌊a * L.uSize⌋₊ <
            frameLog (rankK0 Cκ lam r X) lam (U ω) (L.dat ω jv)}) ≤
        ENNReal.ofReal (Real.exp (-(c₀ * L.uSize))) * gridMeasure P L.A := by
  obtain ⟨c₃, hc₃, -, Hgood⟩ := frame_goodtime S₀ KV hS₀ hKV
  obtain ⟨c₂, hc₂⟩ : ∃ c₂, c₂ = noiseRate (1 / 8) := ⟨_, rfl⟩
  have hc₂0 : 0 < c₂ := by rw [hc₂]; norm_num [noiseRate]
  obtain ⟨c₄, hc₄⟩ : ∃ c₄, c₄ = c₂ * c₃ / 2 := ⟨_, rfl⟩
  have hc₄0 : 0 < c₄ := by rw [hc₄]; positivity
  obtain ⟨c₅, hc₅⟩ : ∃ c₅, c₅ = 23 / 100 * c₄ := ⟨_, rfl⟩
  have hc₅0 : 0 < c₅ := by rw [hc₅]; positivity
  refine ⟨c₅, hc₅0, fun S low hS => ?_⟩
  obtain ⟨C', m₁, hC', Hdrift⟩ := respObs_drift S.gp.q S.gp.J S.gp.Ac S.gp.KV S.gp.K40 S₀
    ⟨hS.guard.1.le, hS.guard.2.1⟩ hS.guard.2.2.1 hS.guard.2.2.2 hS₀
  have hC'0 : 0 < C' := by linarith
  obtain ⟨lamE, aE, n₀, w₀, hlamE, haE, Herr⟩ := error_drift hC' hc₄0
  refine ⟨min (1 / 100) lamE, lt_min (by norm_num) hlamE, min_le_left _ _,
    fun lam hlam hlam1 => ?_⟩
  obtain ⟨hlam2, hlam3⟩ := le_min_iff.1 hlam1
  refine ⟨min 1 (min aE (lam / (2 * (c₂ * c₃)))), by positivity, min_le_left _ _,
    fun Cκ Cs hCκ => ?_⟩
  -- the smallness of `ε₁`
  obtain ⟨ε₁, hε, hε2, hε3, hε4, hε5⟩ : ∃ ε₁ : ℝ, 0 < ε₁ ∧ ε₁ ≤ 1 / 431 ∧ ε₁ ≤ c₅ / 100 ∧
      ε₁ ≤ 1 / (2 * max n₀ 1) ∧ ε₁ ≤ 1 / (4 * max w₀ 1 ^ 2) :=
    ⟨min (1 / 431) (min (c₅ / 100) (min (1 / (2 * max n₀ 1)) (1 / (4 * max w₀ 1 ^ 2)))),
      by positivity, min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)),
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))⟩
  obtain ⟨c₀, hc₀⟩ : ∃ c₀, c₀ = c₅ ^ 2 / (16 * C' * ε₁) := ⟨_, rfl⟩
  have hc₀0 : 0 < c₀ := by rw [hc₀]; positivity
  obtain ⟨M, hM⟩ : ∃ M, M = 2 + |m₁| + 2 / c₀ + 4 * c₀ := ⟨_, rfl⟩
  have hM1 : 2 ≤ M ∧ m₁ ≤ M ∧ 2 / c₀ ≤ M ∧ 4 * c₀ ≤ M := by
    have h1 : 0 < 2 / c₀ := by positivity
    have h2 := abs_nonneg m₁
    have h3 := le_abs_self m₁
    rw [hM]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  have hM0 : 0 < M := by linarith [hM1.1]
  refine ⟨ε₁, c₀, 1 / M, hε, hc₀0, one_div_pos.2 hM0, fun c Dt hDt => ?_⟩
  obtain ⟨Cr, hCr⟩ : ∃ Cr, Cr = max Cs (2 * Cκ + 1) := ⟨_, rfl⟩
  obtain ⟨AF0, Hstep⟩ := respObs_step S.gp c.aH Dt Cr hS.guard hDt
  refine ⟨AF0, fun AF hAF => ?_⟩
  obtain ⟨N0, Hstep⟩ := Hstep AF hAF
  refine ⟨N0, ?_⟩
  intro l _ n Ωs _ P _ L jb jv r X v a KJ Ce ν C U hRun hjj ht1 ht2 hC0 hC1 hUs
  have adm := hRun.adm
  have hRH : Unif.RunHyps L.toRun S.gp c.aH L.Ng N0 AF Dt :=
    ⟨hRun.gp_eq, adm.base, adm.meas_z, adm.norm, adm.grid, adm.energy, adm.time⟩
  obtain ⟨hγ, hγ1, -, -, hlN, -⟩ := adm.grid
  obtain ⟨hu1, hul, hsz⟩ := L.sizes (one_div_pos.2 hM0) adm
  rw [one_div_one_div] at hu1
  have hγu : L.γ = 1 / L.uSize := by rw [Leg.uSize, one_div_one_div]
  have hu : 1 ≤ L.uSize := by linarith [hM1.1]
  have hu0 : 0 < L.uSize := by linarith
  -- the ranges of the parameters
  obtain ⟨hX, ht0⟩ := hRun.start
  obtain ⟨hjT, htv⟩ := hRun.finish
  have hrat := hRun.ratios
  obtain ⟨hv0, hav, -, hau⟩ := ratios_large hrat hε (min_le_left _ _) hu
  have hr : 0 ≤ r := (mul_nonneg (by norm_num) (Real.log_nonneg hu)).trans hrat.late
  have ha0 : 0 < a := hrat.slope.1
  obtain ⟨ha1, ha2, ha3⟩ : a ≤ 1 ∧ a ≤ aE ∧ a ≤ lam / (2 * (c₂ * c₃)) := by
    have h := hrat.slope.2
    rw [le_min_iff, le_min_iff] at h
    exact h
  have hp : L.p ≤ L.uSize / 2 := by
    refine adm.p_small.trans ?_
    rw [one_div_mul_eq_div]
    exact div_le_div_of_nonneg_left hu0.le two_pos hM1.1
  have hvu : v ≤ L.uSize := by
    have h1 : v - r ≤ L.p := by
      have h2 := (hsz jv jv le_rfl hjT).2.2.1
      unfold Leg.el at h2
      linarith
    have h3 := mul_le_mul_of_nonneg_right hε2 hv0.le
    have h4 := hrat.start
    have h5 := adm.one_le_p
    by_contra hcon
    linarith
  have hau := hau hvu
  have hau1 : 1 / ε₁ ≤ a * L.uSize := hau.trans (by
    rw [sq, mul_assoc]
    exact mul_le_of_le_one_left (by positivity) ha1)
  have hv1 : 1 / ε₁ ≤ v := hav.trans (mul_le_of_le_one_left hv0.le ha1)
  -- the number of columns
  have hn1 : 2 * max n₀ 1 ≤ a * L.uSize := ((le_one_div hε (by positivity)).1 hε4).trans hau1
  have hfl1 : (⌊a * L.uSize⌋₊ : ℝ) ≤ a * L.uSize := Nat.floor_le (by positivity)
  have hfl2 : a * L.uSize / 2 ≤ ⌊a * L.uSize⌋₊ := by
    have h1 := Nat.lt_floor_add_one (a * L.uSize)
    have h2 := le_max_right n₀ 1
    linarith
  have hd1 : (1 : ℝ) ≤ ⌊a * L.uSize⌋₊ := by linarith [le_max_right n₀ 1]
  have hd0 : (0 : ℝ) < ⌊a * L.uSize⌋₊ := by linarith
  have hd1' : 1 ≤ ⌊a * L.uSize⌋₊ := by exact_mod_cast hd1
  have hdn : n₀ ≤ ⌊a * L.uSize⌋₊ := by linarith [le_max_left n₀ 1]
  have hr1 : a / 2 ≤ ⌊a * L.uSize⌋₊ / L.uSize := by
    rw [le_div_iff₀ hu0]
    linarith
  have hr2 : ⌊a * L.uSize⌋₊ / L.uSize ≤ a := (div_le_iff₀ hu0).2 hfl1
  have hdγ : ⌊a * L.uSize⌋₊ * L.γ ≤ 1 := by
    rw [hγu, mul_one_div]
    exact hr2.trans ha1
  have hw : w₀ ≤ ⌊a * L.uSize⌋₊ / L.uSize * √L.uSize := by
    have h1 : 4 * max w₀ 1 ^ 2 ≤ a ^ 2 * L.uSize :=
      ((le_one_div hε (by positivity)).1 hε5).trans hau
    have h2 : 2 * max w₀ 1 ≤ a * √L.uSize := by
      refine (sq_le_sq₀ (by positivity) (by positivity)).1 ?_
      rw [mul_pow, mul_pow, Real.sq_sqrt hu0.le]
      linarith
    have h3 := mul_le_mul_of_nonneg_right hr1 (Real.sqrt_nonneg L.uSize)
    linarith [le_max_left w₀ 1]
  have hal : 2 * (c₂ * c₃) * a ≤ lam := by
    rw [le_div_iff₀ (by positivity)] at ha3
    linarith
  have herr := Herr lam (⌊a * L.uSize⌋₊ / L.uSize) ⌊a * L.uSize⌋₊ L.uSize hlam hlam3
    (by positivity) (hr2.trans ha2) hdn hd0 hu0 hw
  -- the regularizer
  have hpV : r + X ≤ pVol l := by
    rw [← ht0]
    exact le_trans (L.g.strictMono.monotone (Fin.mk_le_mk.2
      ((min_le_right _ n).trans (min_self n).ge))) adm.time
  have hpV1 : 1 ≤ pVol l := adm.one_le_p.trans adm.p_le
  obtain ⟨κ₀, hκ₀⟩ : ∃ κ₀, κ₀ = rankK0 Cκ lam r X := ⟨_, rfl⟩
  have hκ1 : 1 ≤ κ₀ := by
    rw [hκ₀, rankK0]
    exact Real.one_le_exp (by positivity)
  have hκ0 : 0 < κ₀ := by linarith
  have hκC : κ₀ ≤ Real.exp (Cr * pVol l) := by
    rw [hκ₀, rankK0]
    refine Real.exp_le_exp.2 ?_
    have h1 : Cκ * (1 + r) ≤ Cκ * (2 * pVol l) := mul_le_mul_of_nonneg_left (by linarith) hCκ
    have h2 : lam * (r + X) ≤ 1 * pVol l := mul_le_mul (by linarith) hpV (by linarith) zero_le_one
    have h3 : (2 * Cκ + 1) * pVol l ≤ Cr * pVol l :=
      mul_le_mul_of_nonneg_right (by rw [hCr]; exact le_max_right _ _) (by linarith)
    linarith
  have hUC : ∀ ω, hsSq (toC (U ω)) ≤ Real.exp (Cr * pVol l) := fun ω => by
    refine (hUs ω).trans (Real.exp_le_exp.2 ?_)
    rw [hRun.volume]
    exact mul_le_mul_of_nonneg_right (by rw [hCr]; exact le_max_left _ _) (by linarith)
  have hstep := Hstep l n Ωs P L.toRun L.Ng jb ⌊a * L.uSize⌋₊ κ₀ lam 2 U hRH hd1' hdγ
    (hγ1.trans hκ1) hκC hlam hlam2 zero_le_two le_rfl
    (hRun.meas.mono (gridPast_mono (Nat.le_add_right _ _)) le_rfl) hUC
  have hgrad := quarter_grad (κ₀ := κ₀) (lam := lam) hRH ⟨hS.guard.1, hS.guard.2.1⟩ hd1' hdγ
    (hγ1.trans hκ1) hκC hlam hlam2 hRun.meas hUC
  rw [← hκ₀]
  have key := quarter_event (KV := KV) (KJ := KJ) (Ce := Ce) (S := S) (c := c) (ν := ν) (C := C)
    (κ₀ := κ₀) (lam := lam) (U := U) (jb := jb) P adm.base hγ
    ((one_le_pow₀ (by exact_mod_cast NeZero.one_le)).trans hlN) adm.meas_A hjj
    ((Nat.le_add_left _ _).trans ((Nat.add_le_add_left hjT _).trans adm.nodes)) hd1' hC'0 hc₄0 hc₅
    ha0 hv0 hε hε2 hε3 hv1 hav (by linarith) (by linarith) hstep hgrad
    (fun ω i hG hR => by
      have hgd := hG.node.guard
      have hd := quarter_statePt (r := L.toRun) adm.base hγ hgd
      have hrg := hgd.2.1
      rw [hRun.gp_eq] at hrg
      obtain ⟨h1, h2⟩ := Hdrift l ⌊a * L.uSize⌋₊ (L.H0 ω) L.E L.γ (L.t i) κ₀ lam 2 (1 / 8)
        (L.st ω i).2 (U ω) C (adm.base.2 ω) hγ (hM1.2.1.trans hu1) hgd.1 hκ0 hlam hlam2 hd1' hdγ
        hC0 hC1 (by norm_num) le_rfl hrg (by norm_num) le_rfl hG.gap hR
      rw [← hc₂] at h1
      have hfg := frame_gram (lam := lam) hd hκ0 (U ω)
      have htr : ∑ x, framel κ₀ lam (U ω) (L.dat ω i) x ≤ ⌊a * L.uSize⌋₊ := by
        have h3 : 0 ≤ regOf κ₀ lam (L.dat ω i) :=
          mul_nonneg hκ0.le (Real.rpow_nonneg (mul_pos hd.2.1 hd.2.2.1).le _)
        have h4 := hfg.2.1.inv.posSemidef.trace_nonneg
        rw [hfg.2.2.1]
        linarith [mul_nonneg h3 h4]
      have hD : 0 ≤ frameD κ₀ lam (U ω) (L.dat ω i) := Finset.sum_nonneg fun x _ =>
        div_nonneg (sq_nonneg _) (frameRate_massPos hd x).le
      obtain ⟨h5, h6⟩ := quarter_rate hlam hc₂0 hc₃ hc₄ hd0 hu0 hγu hr1 hr2 hal herr htr hD h1
      exact ⟨h5, fun x₁ hx => h6 fun h => Hgood l _ _ _ _ κ₀ lam (U ω) C x₁ hd hκ0 hd1' hC1 hR
        hG.mass hx h, h2⟩)
  have : IsProbabilityMeasure (gridMeasure (ι := Site l) P) := quarter_prob P
  have htail := quarter_tail hc₅0 hC'0 hε hc₀ hu (hM1.2.2.1.trans hu1) (hM1.2.2.2.trans hu1) hv0
    hrat.rate (hul.trans hlN)
  rw [← hγu] at htail
  have hfin := key.trans (mul_le_mul_of_nonneg_right htail measureReal_nonneg)
  rw [← ofReal_measureReal (measure_ne_top _ _), ← ofReal_measureReal (s := L.A)
    (measure_ne_top _ _), ← ENNReal.ofReal_mul (Real.exp_pos _).le]
  exact ENNReal.ofReal_le_ofReal hfin

end AndersonEdge
