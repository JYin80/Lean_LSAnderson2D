module

public import Anderson2D.PathWarm.TwUnitFrame
public import Anderson2D.PathWarm.TwCaps
public import Anderson2D.PathWarm.TwLines
public import Anderson2D.PathWarm.TwSmoothTests

/-!
# The smoothing line at the transition

§20 [tw:sec], the last estimate of (20.2) [tw:bounds], by the Riccati comparison on windows of
length `(d/5000) log 𝔟`. For a node `I` at or after `s₀ = d log 𝔟` the window starts at a node
`r` with `w ≤ s_I − s_r ≤ w + 1`, `w = (d/5000) log 𝔟`. Before `s₀` it uses the nodes of the
clean run on `g|k₀` of Proposition 15 [ts:clean], after `s₀` the nodes of the stages. Both
martingale parts are compared with their tests, (13.41) [cl:heat] is applied at `r`, and duality
gives the line.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Fourier Anderson2D.CommonJump Anderson2D.Stage
open Anderson2D.Warm

noncomputable section

namespace Anderson2D.PathWarm

variable {l : ℕ} [NeZero l]

/-! ### Indices and windows -/

/-- The last join of a node of stage `j` is `j`. -/
private theorem TwSmooth_lastJoin {k : ℕ → ℕ} (hk : StrictMono k) {j i : ℕ} (hi : k j ≤ i)
    (hi' : i < k (j + 1)) : lastJoin k i = j := by
  unfold lastJoin
  rw [Nat.findGreatest_eq_iff]
  refine ⟨(hk.le_apply).trans hi, fun _ => hi, fun j' hj' _ h => ?_⟩
  exact absurd (hi'.trans_le ((hk.monotone (Nat.succ_le_of_lt hj')).trans h)) (lt_irrefl _)

/-- A node `i ≥ k₀` lies in the stage of its last join. -/
private theorem TwSmooth_lastJoin_mem {k : ℕ → ℕ} (hk : StrictMono k) {i : ℕ} (hi : k 0 ≤ i) :
    k (lastJoin k i) ≤ i ∧ i < k (lastJoin k i + 1) := by
  have h1 : k (lastJoin k i) ≤ i := by
    unfold lastJoin
    exact Nat.findGreatest_spec (P := fun j => k j ≤ i) (Nat.zero_le i) hi
  refine ⟨h1, ?_⟩
  by_contra h
  push Not at h
  have h2 : lastJoin k i + 1 ≤ i := (hk.le_apply).trans h
  have h3 : lastJoin k i + 1 ≤ lastJoin k i := by
    unfold lastJoin at h2 h ⊢
    exact Nat.le_findGreatest h2 h
  omega

/-- The last join of a node `i ≤ k_{j+1}` is at most `j + 1`. -/
private theorem TwSmooth_lastJoin_le {k : ℕ → ℕ} (hk : StrictMono k) {i j : ℕ} (hi0 : k 0 ≤ i)
    (hi : i ≤ k (j + 1)) : lastJoin k i ≤ j + 1 := by
  have h := (TwSmooth_lastJoin_mem hk hi0).1
  by_contra h'
  push Not at h'
  have := hk h'
  omega

/-- The first node of a window of length `w`: for a time with `s₀ = 0`, steps at most `1` and
`w ≤ s_I`, the last node `r` with `s_r ≤ s_I − w` has `w ≤ s_I − s_r ≤ w + 1`. -/
private theorem TwSmooth_pickR (s : ℕ → ℝ) (h0 : s 0 = 0) (hμ : ∀ i, s (i + 1) - s i ≤ 1)
    {w : ℝ} (hw : 0 < w) {I : ℕ} (hI : w ≤ s I) :
    ∃ r < I, w ≤ s I - s r ∧ s I - s r ≤ w + 1 := by
  classical
  set r := Nat.findGreatest (fun i => s i ≤ s I - w) I with hr
  have hP : s r ≤ s I - w :=
    Nat.findGreatest_spec (P := fun i => s i ≤ s I - w) (Nat.zero_le I) (by rw [h0]; linarith)
  have hrI : r ≤ I := Nat.findGreatest_le I
  have hrI' : r < I := by
    rcases hrI.lt_or_eq with h | h
    · exact h
    · rw [h] at hP; linarith
  have hnot : ¬ s (r + 1) ≤ s I - w :=
    Nat.findGreatest_is_greatest (P := fun i => s i ≤ s I - w) (Nat.lt_succ_self r) hrI'
  push Not at hnot
  refine ⟨r, hrI', by linarith, ?_⟩
  have := hμ r
  linarith

/-- The index of the run at the node after `i`: `q` or `q + 1`, the latter only at the join
`k_{q+1}`. -/
private theorem TwSmooth_sigNext {k : ℕ → ℕ} (hk : StrictMono k) {sI I i : ℕ} (hlo : k sI ≤ I)
    (hhi : I ≤ k (sI + 1)) (hi0 : k 0 ≤ i) (hiI : i < I) :
    (if i + 1 < I then lastJoin k (i + 1) else sI) = lastJoin k i ∨
      ((if i + 1 < I then lastJoin k (i + 1) else sI) = lastJoin k i + 1 ∧
        i + 1 = k (lastJoin k i + 1)) := by
  obtain ⟨h1, h2⟩ := TwSmooth_lastJoin_mem hk hi0
  set q := lastJoin k i with hq
  have hk2 : k (q + 1) < k (q + 1 + 1) := hk (by omega)
  have hk3 : k (q + 1 + 1) = k (q + 2) := rfl
  split_ifs with hI
  · rcases (show i + 1 ≤ k (q + 1) by omega).lt_or_eq with h3 | h3
    · exact Or.inl (TwSmooth_lastJoin hk (by omega) h3)
    · exact Or.inr ⟨TwSmooth_lastJoin (j := q + 1) hk h3.ge (by omega), h3⟩
  · have hiI' : i + 1 = I := by omega
    have hsq : q ≤ sI := by
      by_contra h
      have := hk.monotone (show sI + 1 ≤ q by omega)
      omega
    have hsq' : sI ≤ q + 1 := by
      by_contra h
      have := hk.monotone (show q + 2 ≤ sI by omega)
      omega
    rcases (show sI = q ∨ sI = q + 1 by omega) with h | h
    · exact Or.inl h
    · refine Or.inr ⟨h, ?_⟩
      have := hk.monotone (show q + 1 ≤ sI by omega)
      omega

open scoped Matrix.Norms.L2Operator in
/-- A step followed by a jump: the step bound of `X` to the incoming state `P` plus the jump
`‖X(W') − X(P)‖`. -/
private theorem TwSmooth_jumpStep (A P W' I : Matrix (Site l) (Site l) ℂ) (Δs : ℝ) {a b : ℝ}
    (h1 : ‖P - A - (Δs : ℂ) • (-A + A * A) - I‖ ≤ a) (h2 : ‖W' - P‖ ≤ b) :
    ‖W' - A - (Δs : ℂ) • (-A + A * A) - I‖ ≤ a + b := by
  have e : W' - A - (Δs : ℂ) • (-A + A * A) - I =
      (P - A - (Δs : ℂ) • (-A + A * A) - I) + (W' - P) := by abel
  rw [e]
  exact (norm_add_le _ _).trans (add_le_add h1 h2)

/-! ### The scalar facts of the window -/

/-- A step of `y` from `|y − 1| ≤ 1/20` by at most `3/8000`. -/
private theorem TwSmooth_ystep {y y' e : ℝ} (h1 : |y - 1| ≤ 1 / 20) (h2 : |y' - y| ≤ e)
    (h3 : e ≤ 3 / 8000) : |y' - 1| ≤ 1 / 20 + 3 / 8000 := by
  have := abs_sub_le y' y 1
  linarith

/-- After a jump `|y_D − y_P| ≤ T y_P` with `T ≤ 1/100` from `|y_P − 1| ≤ 1/20 + 3/8000`,
`y_D ≥ 9/16`. -/
private theorem TwSmooth_yjump {yP yD T : ℝ} (hP : |yP - 1| ≤ 1 / 20 + 3 / 8000)
    (hD : |yD - yP| ≤ T * yP) (hT : T ≤ 1 / 100) : 9 / 16 ≤ yD := by
  have h1 := abs_le.1 hP
  have h2 := abs_le.1 hD
  have h3 : T * yP ≤ 1 / 100 * (1 + 1 / 20 + 3 / 8000) :=
    mul_le_mul hT (by linarith) (by linarith) (by norm_num)
  linarith

/-- `y ≥ 9/16` from `|y − 1| ≤ 1/20 + 3/8000`. -/
private theorem TwSmooth_ylow {y : ℝ} (h : |y - 1| ≤ 1 / 20 + 3 / 8000) : 9 / 16 ≤ y := by
  have := abs_le.1 h
  linarith

/-- `A/2 ≤ Ay² ≤ 2A` for `A ≥ 0` and `|y − 1| ≤ 1/20`. -/
private theorem TwSmooth_massBounds {A y : ℝ} (hA : 0 ≤ A) (hy : |y - 1| ≤ 1 / 20) :
    A / 2 ≤ A * y ^ 2 ∧ A * y ^ 2 ≤ 2 * A := by
  have h := abs_le.1 hy
  have h1 : 1 / 2 ≤ y ^ 2 := by nlinarith
  have h2 : y ^ 2 ≤ 2 := by nlinarith
  constructor <;> nlinarith

/-- The length `ℓ = (c₀e^{−s})^{−1/2}` of (13.41) [cl:heat] with `c₀ = Y³/𝔪²`, `Y ≥ c`,
`c³𝔪 ≥ 1` and `s ≤ 60 log 𝔪`: `ℓ ≤ 𝔪^{32}` and `ℓ√𝔪 ≤ l` once `𝔪^{32} ≤ l`. -/
private theorem TwSmooth_ell {𝔪 Y s c c₀ L : ℝ} (h𝔪 : 1 ≤ 𝔪) (hc : 0 < c) (hcY : c ≤ Y)
    (hc𝔪 : 1 ≤ c ^ 3 * 𝔪) (hc₀ : c₀ = Y ^ 3 / 𝔪 ^ 2) (hs : s ≤ 60 * Real.log 𝔪)
    (hl : 𝔪 ^ 32 ≤ L) :
    0 ≤ (c₀ * Real.exp (-s)) ^ (-(1 / 2 : ℝ)) ∧
      (c₀ * Real.exp (-s)) ^ (-(1 / 2 : ℝ)) ≤ 𝔪 ^ (32 : ℝ) ∧
      (c₀ * Real.exp (-s)) ^ (-(1 / 2 : ℝ)) * Real.sqrt 𝔪 ≤ L := by
  have h𝔪0 : 0 < 𝔪 := by linarith
  have hY0 : 0 < Y := lt_of_lt_of_le hc hcY
  have hc1 : 𝔪 ^ (-3 : ℝ) ≤ c₀ := by
    have e : 𝔪 ^ (-3 : ℝ) = 1 / 𝔪 ^ 3 := by
      rw [Real.rpow_neg h𝔪0.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
        one_div]
    rw [e, hc₀, div_le_div_iff₀ (by positivity) (by positivity)]
    have h3 : c ^ 3 ≤ Y ^ 3 := pow_le_pow_left₀ hc.le hcY 3
    have h4 : 1 ≤ Y ^ 3 * 𝔪 := hc𝔪.trans (mul_le_mul_of_nonneg_right h3 h𝔪0.le)
    have h5 := mul_le_mul_of_nonneg_right h4 (sq_nonneg 𝔪)
    nlinarith only [h5]
  have h2 : 𝔪 ^ (-60 : ℝ) ≤ Real.exp (-s) := by
    rw [Real.rpow_def_of_pos h𝔪0]
    exact Real.exp_le_exp.2 (by linarith)
  have hpos : 0 < 𝔪 ^ (-63 : ℝ) := Real.rpow_pos_of_pos h𝔪0 _
  have hA : 𝔪 ^ (-63 : ℝ) ≤ c₀ * Real.exp (-s) := by
    rw [show (-63 : ℝ) = -3 + -60 by norm_num, Real.rpow_add h𝔪0]
    exact mul_le_mul hc1 h2 (Real.rpow_nonneg h𝔪0.le _)
      (le_trans (Real.rpow_nonneg h𝔪0.le _) hc1)
  have h31 : (c₀ * Real.exp (-s)) ^ (-(1 / 2 : ℝ)) ≤ 𝔪 ^ (63 / 2 : ℝ) := by
    refine (Real.rpow_le_rpow_of_nonpos hpos hA (by norm_num)).trans (le_of_eq ?_)
    rw [← Real.rpow_mul h𝔪0.le]
    norm_num
  have h32 : 𝔪 ^ (63 / 2 : ℝ) ≤ 𝔪 ^ (32 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le h𝔪 (by norm_num)
  refine ⟨Real.rpow_nonneg (le_trans hpos.le hA) _, h31.trans h32, ?_⟩
  calc (c₀ * Real.exp (-s)) ^ (-(1 / 2 : ℝ)) * Real.sqrt 𝔪
      ≤ 𝔪 ^ (63 / 2 : ℝ) * Real.sqrt 𝔪 := mul_le_mul_of_nonneg_right h31 (Real.sqrt_nonneg _)
    _ = 𝔪 ^ (32 : ℝ) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add h𝔪0]
        norm_num
    _ = 𝔪 ^ 32 := by
        rw [show (32 : ℝ) = ((32 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    _ ≤ L := hl

/-! ### The states of the runs -/

section Frame

variable {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The incoming state of the first join is the data of §13 at `k₀` on `g|k₀`. -/
private theorem TwSmooth_pre0 (E 𝔪 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n)
    (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
    (ω : GridSpace (Site l) n Ωs) (hk0 : k 0 ≤ n) :
    stagePreE E 𝔪 𝔟 ρ m g ℰ k ω 0 =
      smooth_cl E 𝔪 ρ m (truncNodes g (k 0)) (truncSpace (k 0) ω) (k 0) := by
  have hmin : k 0 ≤ min (k 0) n := le_min le_rfl hk0
  have e : stageBaseE (l := l) m.im ℰ ω 0 = hopping l := by
    simp [stageBaseE]
  simp only [smooth_cl]
  rw [trunc_root E (1 / 𝔪) ρ m g (k 0) ω (k 0) hmin, trunc_X g (k 0) (1 / 𝔪) ω (k 0) hmin,
    trunc_time g (k 0) (k 0) hmin]
  change baseData (stageBaseE m.im ℰ ω 0) E (1 / 𝔪) m.im
    (gridX g (1 / 𝔪) (k 0) ω, gridTime g (k 0)) ((rootPath E (1 / 𝔪) ρ m g ω (k 0)).getD 0) = _
  rw [e]
  rfl

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The mass of a state of a run is `c₀e^{−s}y²`. -/
private theorem TwSmooth_massRun (E 𝔪 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n)
    (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
    (ω : GridSpace (Site l) n Ωs) (j i : ℕ) (h𝔪 : 0 < 𝔪) (hY : 0 < m.im) (a : Site l) :
    (stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω j i).mass a =
      (clData E (1 / 𝔪) m.im ((0 : Site l → ℝ), 0) fun _ => m).β /
        (clData E (1 / 𝔪) m.im ((0 : Site l → ℝ), 0) fun _ => m).m *
        Real.exp (-gridTime g i) * (stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω j i).y a ^ 2 := by
  have e1 : (stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω j i).mass a =
      (stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω j i).β / (stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω j i).m *
        (stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω j i).y a ^ 2 := rfl
  have e2 : (stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω j i).β =
      m.im ^ 2 * (1 / 𝔪 * Real.exp (-gridTime g i)) := rfl
  have e3 : (stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω j i).m = 1 / (1 / 𝔪 * m.im) := rfl
  have e4 : (clData E (1 / 𝔪) m.im ((0 : Site l → ℝ), 0) fun _ => m).β =
      m.im ^ 2 * (1 / 𝔪 * Real.exp (-0)) := rfl
  have e5 : (clData E (1 / 𝔪) m.im ((0 : Site l → ℝ), 0) fun _ => m).m = 1 / (1 / 𝔪 * m.im) :=
    rfl
  rw [e1, e2, e3, e4, e5, neg_zero, Real.exp_zero]
  field_simp

/-- The incoming state of a join with a root is a positive solution. -/
private theorem TwSmooth_preRoot (E 𝔪 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n)
    (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
    (ω : GridSpace (Site l) n Ωs) (hs : ∀ j ω, (ℰ j ω).IsSymm) (hk : StrictMono k)
    (h𝔪 : 0 < 𝔪) (hY : 0 < m.im) (h𝔟 : 1 < 𝔟) (r : ℕ)
    (hsome : (stagePreRootE E 𝔪 𝔟 ρ m g ℰ k ω r).isSome) :
    RootState (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω r) := by
  have hE : stageCorrE (oneCell ℰ) = ℰ :=
    funext fun j => funext fun ω => stageCorrE_oneCell ℰ hs j ω
  have hrs := stage_rootState E 𝔪 𝔟 ρ m g (oneCell ℰ) k hk h𝔪 hY h𝔟 ω
  have hP : stagePreRoot E 𝔪 𝔟 ρ m g (oneCell ℰ) k ω r =
      stagePreRootE E 𝔪 𝔟 ρ m g ℰ k ω r := by rw [stagePreRoot_eq_E, hE]
  have h1 := hrs.1 r (by rw [hP]; exact hsome)
  rwa [← stagePreE_oneCell E 𝔪 𝔟 ρ m g ℰ k hs ω r] at h1

end Frame

/-! ### The clean nodes before `s₀` -/

section Clean

variable {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

open scoped Matrix.Norms.L2Operator

/-- The facts of the window at a node of the clean run: the node conditions of §13.9, a positive
reversible stochastic `𝒫`, `|y − 1| ≤ 1/20`, `c = c₀e^{−s}y²`, `‖𝒫^♮‖ ≤ 1`, `‖Q‖ ≤ 1/2` once
`e^{−s}/min(1, c) ≤ 1/4`, `𝓛̄_s/2 ≼ 𝓛` and `J/m ≤ 𝔪^{−.99}`. -/
structure TwSmooth_CleanFacts (E 𝔪 c ρ : ℝ) (m : ℂ) (g : GridNodes n)
    (ω : GridSpace (Site l) n Ωs) (i : ℕ) : Prop where
  /-- The node conditions of §13.9 at the node `i`: a root and the margins of the comparison. -/
  good : comparisonStep_good E 𝔪 c ρ m g ω i
  /-- The mass parameter of the state is positive. -/
  hm : 0 < (smooth_cl E 𝔪 ρ m g ω i).m
  /-- The variance parameter of the state is positive. -/
  hβ : 0 < (smooth_cl E 𝔪 ρ m g ω i).β
  /-- `y > 0` at every site. -/
  hy : ∀ a, 0 < (smooth_cl E 𝔪 ρ m g ω i).y a
  /-- `𝒫` has nonnegative entries. -/
  hP : ∀ a b, 0 ≤ (smooth_cl E 𝔪 ρ m g ω i).P a b
  /-- `𝒫` is reversible for the mass `c`. -/
  hrev : ∀ a b, (smooth_cl E 𝔪 ρ m g ω i).mass a * (smooth_cl E 𝔪 ρ m g ω i).P a b =
    (smooth_cl E 𝔪 ρ m g ω i).mass b * (smooth_cl E 𝔪 ρ m g ω i).P b a
  /-- The rows of `𝒫` sum to one. -/
  hrow : ∀ a, ∑ b, (smooth_cl E 𝔪 ρ m g ω i).P a b = 1
  /-- `|y − 1| ≤ 1/20` at every site. -/
  hy1 : ∀ a, |(smooth_cl E 𝔪 ρ m g ω i).y a - 1| ≤ 1 / 20
  /-- The mass is `c₀e^{−s}y²`. -/
  hmass : ∀ a, (smooth_cl E 𝔪 ρ m g ω i).mass a =
    (clData E (1 / 𝔪) m.im ((0 : Site l → ℝ), 0) fun _ => m).β /
      (clData E (1 / 𝔪) m.im ((0 : Site l → ℝ), 0) fun _ => m).m *
      Real.exp (-gridTime g i) * (smooth_cl E 𝔪 ρ m g ω i).y a ^ 2
  /-- `‖𝒫^♮‖ ≤ 1` in operator norm. -/
  hpn : ‖pNat (smooth_cl E 𝔪 ρ m g ω i)‖ ≤ 1
  /-- `‖Q‖ ≤ 1/2` once `e^{−s}/min(1, c) ≤ 1/4`. -/
  hQ : Real.exp (-gridTime g i) / min 1 c ≤ 1 / 4 →
    ‖analyticQ (smooth_cl E 𝔪 ρ m g ω i).G (smooth_cl E 𝔪 ρ m g ω i).β‖ ≤ 1 / 2
  /-- `𝓛̄_s/2 ≼ 𝓛`. -/
  hL : LoewnerLe ((1 / 2 : ℝ) • refL (clData E (1 / 𝔪) m.im ((0 : Site l → ℝ), 0) fun _ => m).Lap
    ((clData E (1 / 𝔪) m.im ((0 : Site l → ℝ), 0) fun _ => m).β /
      (clData E (1 / 𝔪) m.im ((0 : Site l → ℝ), 0) fun _ => m).m) (gridTime g i))
    (smooth_cl E 𝔪 ρ m g ω i).Lap
  /-- `J/m ≤ 𝔪^{−.99}`, from (19.4) [ts:flow]. -/
  hJ : (smooth_cl E 𝔪 ρ m g ω i).J 0 / (smooth_cl E 𝔪 ρ m g ω i).m ≤ 𝔪 ^ (-(0.99 : ℝ))

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The window facts at a node of the clean run from the node conditions and the flow bounds
(19.4) [ts:flow]. -/
private theorem TwSmooth_cleanNode {E 𝔪 𝔟 ρ Ca c bI : ℝ} {m : ℂ} {g : GridNodes n}
    {ω : GridSpace (Site l) n Ωs} {i : ℕ} (h𝔪 : 1 ≤ 𝔪) (hc : 0 < c) (hY : 0 < m.im)
    (hm : FreeRoot l E (1 / 𝔪) m) (hgap : TsGapAux l 𝔪 E m c)
    (hgood : comparisonStep_good E 𝔪 c ρ m g ω i)
    (hflow : TsFlowAt (smooth_cl E 𝔪 ρ m g ω i)
      (clData E (1 / 𝔪) m.im (0, 0) (fun _ => m)) m (gridTime g i) 𝔪 𝔟 Ca bI)
    (hbI : 0 ≤ bI) (h45 : 𝔪 ^ (-(0.45 : ℝ)) ≤ 1 / 20) :
    TwSmooth_CleanFacts E 𝔪 c ρ m g ω i := by
  have h𝔪0 : 0 < 𝔪 := by linarith
  have hγ : (0 : ℝ) < 1 / 𝔪 := one_div_pos.2 h𝔪0
  have hmarg := hgood.2
  obtain ⟨hroot, -, hQ8, hL1, hL2⟩ := hmarg
  obtain ⟨-, hJ, h3, -⟩ := hflow
  obtain ⟨hy, -, -, -, hP0, hrev, hrow, -⟩ :=
    highRatioSteps_node (q := (gridX g (1 / 𝔪) i ω, gridTime g i)) hγ hY hroot
  set d := smooth_cl E 𝔪 ρ m g ω i with hd
  have hm' : 0 < d.m := by change 0 < 1 / (1 / 𝔪 * m.im); positivity
  have hβ : 0 < d.β := by
    change 0 < m.im ^ 2 * remVar (1 / 𝔪) (gridTime g i)
    exact mul_pos (by positivity) (mul_pos hγ (Real.exp_pos _))
  have hsup : supNorm (fun x => d.ν x - m / (m.im : ℂ)) ≤ 1 / 20 := by
    have := tsEvent_bQty_nonneg d
    linarith
  refine
    { good := hgood, hm := hm', hβ := hβ, hy := hy, hP := hP0, hrev := hrev, hrow := hrow
      hy1 := fun a => ?_, hmass := fun a => ?_
      hpn := lateSmoothSteps_pnat_le d hm' hβ hy hrev hrow
      hQ := fun hq => ?_, hL := fun f => ?_, hJ := hJ }
  · have h1 : ‖d.ν a - m / (m.im : ℂ)‖ ≤ supNorm (fun x => d.ν x - m / (m.im : ℂ)) :=
      le_ciSup (f := fun x => ‖d.ν x - m / (m.im : ℂ)‖) (Set.finite_range _).bddAbove a
    have h2 : |d.y a - 1| ≤ ‖d.ν a - m / (m.im : ℂ)‖ := by
      have e : d.y a - 1 = (d.ν a - m / (m.im : ℂ)).im := by
        simp only [RespData.y, Complex.sub_im, Complex.div_ofReal_im, div_self hY.ne']
      rw [e]
      exact Complex.abs_im_le_norm _
    exact h2.trans (h1.trans hsup)
  · have e1 : d.mass a = d.β / d.m * d.y a ^ 2 := rfl
    have e2 : d.β = m.im ^ 2 * (1 / 𝔪 * Real.exp (-gridTime g i)) := rfl
    have e3 : d.m = 1 / (1 / 𝔪 * m.im) := rfl
    have e4 : (clData E (1 / 𝔪) m.im ((0 : Site l → ℝ), 0) fun _ => m).β =
        m.im ^ 2 * (1 / 𝔪 * Real.exp (-0)) := rfl
    have e5 : (clData E (1 / 𝔪) m.im ((0 : Site l → ℝ), 0) fun _ => m).m =
        1 / (1 / 𝔪 * m.im) := rfl
    rw [e1, e2, e3, e4, e5, neg_zero, Real.exp_zero]
    field_simp
    rfl
  · have hmc : 0 < min 1 c := lt_min one_pos hc
    have h8 : min 1 c / 8 ≤ 1 / 8 := by
      have := min_le_left 1 c
      linarith
    have hQR := lateSmoothSteps_norm_le (by positivity) hQ8
    have hR := tsSmoothHeat_refQ E (1 / 𝔪) c hγ hc m hm hY (fun ξ => (hgap ξ).1) (gridTime g i)
      (stb_time_nonneg g i)
    have hRn := lateSmoothSteps_norm_le (div_nonneg (Real.exp_pos _).le hmc.le) hR
    have htri := norm_le_norm_sub_add (analyticQ d.G d.β)
      (refQ (analyticQ (clData E (1 / 𝔪) m.im ((0 : Site l → ℝ), 0) (fun _ => m)).G
        (clData E (1 / 𝔪) m.im ((0 : Site l → ℝ), 0) (fun _ => m)).β) (gridTime g i))
    exact htri.trans (by linarith only [hQR, hRn, hq, h8])
  · have h1 := hL1 f
    have h2 := hL2 f
    simp only [smul_mulVec, dotProduct_smul, smul_eq_mul] at h1 h2 ⊢
    generalize f ⬝ᵥ (refL (clData E (1 / 𝔪) m.im ((0 : Site l → ℝ), 0) fun _ => m).Lap
      ((clData E (1 / 𝔪) m.im ((0 : Site l → ℝ), 0) fun _ => m).β /
        (clData E (1 / 𝔪) m.im ((0 : Site l → ℝ), 0) fun _ => m).m) (gridTime g i) *ᵥ f) = x
      at h1 h2 ⊢
    generalize f ⬝ᵥ (d.Lap *ᵥ f) = z at h1 h2 ⊢
    have hx : 0 ≤ x := by linarith
    linarith

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- One step of the clean comparison (§13.9, the proof of (13.5) [cl:smooth]): the entrywise
expansion with remainder `R` and the drift defect `D` give the step of `dX = (−X + X²)ds + dS`
up to `|Λ|R + ΔsD`. -/
private theorem TwSmooth_cleanEntry {E 𝔪 ρ R D : ℝ} {m : ℂ} {g : GridNodes n}
    {ω : GridSpace (Site l) n Ωs} {i : ℕ} {X : RespData l → Matrix (Site l) (Site l) ℂ}
    (hR : 0 ≤ R) (hΔ : 0 ≤ gridTime g (i + 1) - gridTime g i)
    (hexp : ∀ a b,
      let F := comparisonNode_fn E (1 / 𝔪) m.im ρ X ((rootPath E (1 / 𝔪) ρ m g ω i).getD 0)
      let p : (Site l → ℝ) × ℝ := (gridX g (1 / 𝔪) i ω, gridTime g i)
      let H := comparisonStep_quad F p a b
      let w : Site l → ℂ := fun y => (drawAt ω i y : ℂ)
      ‖X (smooth_cl E 𝔪 ρ m g ω (i + 1)) a b - X (smooth_cl E 𝔪 ρ m g ω i) a b -
          ((gridTime g (i + 1) - gridTime g i : ℝ) : ℂ) * genM (1 / 𝔪) F p a b -
          (∑ y, (((gridX g (1 / 𝔪) (i + 1) ω - gridX g (1 / 𝔪) i ω) y : ℝ) : ℂ) *
            comparisonStep_lin F p y a b) -
          ((g.stepVarN (1 / 𝔪) i / 2 : ℝ) : ℂ) * (w ⬝ᵥ (H *ᵥ w) - H.trace)‖ ≤ R)
    (hdr : ‖genM (1 / 𝔪) (comparisonNode_fn E (1 / 𝔪) m.im ρ X
        ((rootPath E (1 / 𝔪) ρ m g ω i).getD 0)) (gridX g (1 / 𝔪) i ω, gridTime g i) -
      (-X (smooth_cl E 𝔪 ρ m g ω i) +
        X (smooth_cl E 𝔪 ρ m g ω i) * X (smooth_cl E 𝔪 ρ m g ω i))‖ ≤ D) :
    ‖X (smooth_cl E 𝔪 ρ m g ω (i + 1)) - X (smooth_cl E 𝔪 ρ m g ω i) -
        ((gridTime g (i + 1) - gridTime g i : ℝ) : ℂ) •
          (-X (smooth_cl E 𝔪 ρ m g ω i) +
            X (smooth_cl E 𝔪 ρ m g ω i) * X (smooth_cl E 𝔪 ρ m g ω i)) -
        smooth_inc E 𝔪 ρ m g X ω i‖ ≤
      (Fintype.card (Site l) : ℝ) * R + (gridTime g (i + 1) - gridTime g i) * D := by
  set G := genM (1 / 𝔪) (comparisonNode_fn E (1 / 𝔪) m.im ρ X
    ((rootPath E (1 / 𝔪) ρ m g ω i).getD 0)) (gridX g (1 / 𝔪) i ω, gridTime g i) with hG
  set Δs := gridTime g (i + 1) - gridTime g i with hΔs
  set X0 := X (smooth_cl E 𝔪 ρ m g ω i) with hX0
  have e : X (smooth_cl E 𝔪 ρ m g ω (i + 1)) - X0 - (Δs : ℂ) • (-X0 + X0 * X0) -
      smooth_inc E 𝔪 ρ m g X ω i =
      (X (smooth_cl E 𝔪 ρ m g ω (i + 1)) - X0 - (Δs : ℂ) • G - smooth_inc E 𝔪 ρ m g X ω i) +
        (Δs : ℂ) • (G - (-X0 + X0 * X0)) := by
    rw [smul_sub]
    abel
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · refine lateSmoothSteps_norm_le_entries hR fun a b => ?_
    have h := hexp a b
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, smooth_inc, of_apply] at h ⊢
    convert h using 2
    ring
  · rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hΔ]
    exact mul_le_mul_of_nonneg_left hdr hΔ

end Clean

open scoped Matrix.Norms.L2Operator in
/-- One clean step of the window at the transition: at a good node with a good draw on a mesh
`≤ L^{−4(A₁+a_ρ+40)}`, `L = l²`, the step of `X ∈ {Q, 𝒫^♮}` is `Δs(−X + X²)` plus the clean
increment up to `Δs(L^{−2} + C₃(1 + log 𝔪)√ε₀)`, `J/m ≤ ε₀ ≤ 1`. -/
private theorem TwSmooth_cleanStep (c C CL aρ : ℝ) (hc : 0 < c) (hC : 0 < C) (hCL : 7 ≤ CL)
    (haρ : 19 ≤ aρ) : ∃ C₁ A₁ C₃ 𝔪₁ : ℝ, 1 ≤ C₁ ∧ 0 ≤ A₁ ∧ 0 < C₃ ∧ ∀ 𝔪 : ℝ, 𝔪₁ ≤ 𝔪 →
    ∀ (l : ℕ) [NeZero l], Even l → 𝔪 ^ 7 ≤ (l : ℝ) → (l : ℝ) ≤ 𝔪 ^ CL →
    ∀ (E : ℝ) (m : ℂ), TsNodeFrame l 𝔪 𝔪 E m c C →
    8000 / 3 < (l : ℝ) ^ 2 → 2 * C₁ < (l : ℝ) ^ 2 →
    ∀ (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)] (g : GridNodes n),
    g.time (Fin.last n) ≤ Real.log 𝔪 → g.mesh ≤ ((l : ℝ) ^ 2) ^ (-(4 * (A₁ + aρ + 40))) →
    ∀ (ω : GridSpace (Site l) n Ωs) (i : ℕ) (ε₀ : ℝ), i < n →
    comparisonStep_good E 𝔪 c (((l : ℝ) ^ 2) ^ (-aρ)) m g ω i →
    (∀ y, |drawAt ω i y| ≤ g.stepVarN (1 / 𝔪) i ^ (-(1 / 12 : ℝ))) →
    (smooth_cl E 𝔪 (((l : ℝ) ^ 2) ^ (-aρ)) m g ω i).J 0 /
      (smooth_cl E 𝔪 (((l : ℝ) ^ 2) ^ (-aρ)) m g ω i).m ≤ ε₀ → ε₀ ≤ 1 →
    ∀ X : RespData l → Matrix (Site l) (Site l) ℂ,
    (X = (fun d => analyticQ d.G d.β) ∨ X = fun d => pNat d) →
    ‖X (smooth_cl E 𝔪 (((l : ℝ) ^ 2) ^ (-aρ)) m g ω (i + 1)) -
        X (smooth_cl E 𝔪 (((l : ℝ) ^ 2) ^ (-aρ)) m g ω i) -
        ((gridTime g (i + 1) - gridTime g i : ℝ) : ℂ) •
          (-X (smooth_cl E 𝔪 (((l : ℝ) ^ 2) ^ (-aρ)) m g ω i) +
            X (smooth_cl E 𝔪 (((l : ℝ) ^ 2) ^ (-aρ)) m g ω i) *
              X (smooth_cl E 𝔪 (((l : ℝ) ^ 2) ^ (-aρ)) m g ω i)) -
        smooth_inc E 𝔪 (((l : ℝ) ^ 2) ^ (-aρ)) m g X ω i‖ ≤
      (gridTime g (i + 1) - gridTime g i) *
        (((l : ℝ) ^ 2) ^ (-(2 : ℝ)) + C₃ * (1 + Real.log 𝔪) * Real.sqrt ε₀) := by
  obtain ⟨C₁, A₁, 𝔪e, hC₁, hA₁, hexp⟩ := tsSmoothHeat_expand c C CL aρ hc hC hCL haρ
  obtain ⟨_, _, _, C₃, 𝔪c, -, -, -, hC₃, hcaps⟩ :=
    tsSmoothHeat_nodeCaps c C CL aρ hc hC hCL haρ
  obtain ⟨𝔪b, -, hbr⟩ := tsNode_branch c C CL aρ hc hC hCL haρ
  refine ⟨C₁, A₁, C₃, max (max 𝔪e 𝔪c) (max 𝔪b 1), hC₁, hA₁, hC₃, ?_⟩
  intro 𝔪 h𝔪 l _ hev hl hlC E m hfr hK1 hK2 n Ωs _ g hT hmesh ω i ε₀ hin hgood hd hε hε1 X hX
  have h𝔪e : 𝔪e ≤ 𝔪 := (le_max_left _ _).trans ((le_max_left _ _).trans h𝔪)
  have h𝔪c : 𝔪c ≤ 𝔪 := (le_max_right _ _).trans ((le_max_left _ _).trans h𝔪)
  have h𝔪b : 𝔪b ≤ 𝔪 := (le_max_left _ _).trans ((le_max_right _ _).trans h𝔪)
  have h𝔪1 : 1 ≤ 𝔪 := (le_max_right _ _).trans ((le_max_right _ _).trans h𝔪)
  set L : ℝ := (l : ℝ) ^ 2 with hL
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne l)
  have hL1 : 1 ≤ L := one_le_pow₀ hl1
  have hL0 : 0 < L := by linarith
  obtain ⟨-, hball, hrem⟩ := smoothWindow_steps (C₁ := C₁) (A₁ := A₁) (aρ := aρ) g ω h𝔪1 hL1
    (K := 1) one_pos (by linarith) hA₁ haρ (by rw [one_pow, mul_one]; exact hK1)
    (by rw [Real.one_rpow, mul_one]; exact hK2) hmesh i hin hd
  rw [one_mul] at hball hrem
  have hρ1 : L ^ (-aρ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hL1 (by linarith)
  have hball' : ‖gridX g (1 / 𝔪) (i + 1) ω - gridX g (1 / 𝔪) i ω‖ +
      (gridTime g (i + 1) - gridTime g i) < 1 / C₁ * L ^ (-A₁) := by
    refine lt_of_lt_of_le hball ?_
    have h0 : 0 ≤ 1 / C₁ * L ^ (-A₁) :=
      mul_nonneg (by positivity) (Real.rpow_nonneg hL0.le _)
    exact (mul_le_mul_of_nonneg_left hρ1 h0).trans_eq (mul_one _)
  have htsgood : tsStep_good E 𝔪 c (L ^ (-aρ)) m g ω i := ⟨hgood.1, tsEvent_margin_ts hgood.2⟩
  have hsT : gridTime g i ≤ Real.log 𝔪 := (tsEvent_time_le g i).trans hT
  have hexpX := (hexp 𝔪 h𝔪e l hev hl hlC E m hfr n Ωs g hT ω i hin htsgood hball').2 X hX
  have hdrift := (hcaps 𝔪 h𝔪c l hev hl hlC E m hfr n Ωs g hT ω i X hX).2.2.2 htsgood
    (hε.trans hε1)
  have hνp : (contStep E (1 / 𝔪) (L ^ (-aρ)) (gridX g (1 / 𝔪) i ω, gridTime g i)
      ((rootPath E (1 / 𝔪) (L ^ (-aρ)) m g ω i).getD 0)).getD 0 =
      (rootPath E (1 / 𝔪) (L ^ (-aρ)) m g ω i).getD 0 :=
    (hbr 𝔪 h𝔪b 𝔪 l hev hl hlC E m hfr (gridX g (1 / 𝔪) i ω, gridTime g i) _
      (stb_time_nonneg g i) hsT htsgood.2).2.1
  have hF : comparisonNode_fn E (1 / 𝔪) m.im (L ^ (-aρ)) X
      ((rootPath E (1 / 𝔪) (L ^ (-aρ)) m g ω i).getD 0) (gridX g (1 / 𝔪) i ω, gridTime g i) =
      X (smooth_cl E 𝔪 (L ^ (-aρ)) m g ω i) := by
    unfold comparisonNode_fn
    rw [hνp]
  have hΔ : 0 ≤ gridTime g (i + 1) - gridTime g i :=
    sub_nonneg.2 (stb_time_mono g (Nat.le_succ i))
  have hlog : 0 ≤ Real.log 𝔪 := Real.log_nonneg h𝔪1
  have hsq : Real.sqrt ((smooth_cl E 𝔪 (L ^ (-aρ)) m g ω i).J 0 /
      (smooth_cl E 𝔪 (L ^ (-aρ)) m g ω i).m) ≤ Real.sqrt ε₀ := Real.sqrt_le_sqrt hε
  have hdr : ‖genM (1 / 𝔪) (comparisonNode_fn E (1 / 𝔪) m.im (L ^ (-aρ)) X
        ((rootPath E (1 / 𝔪) (L ^ (-aρ)) m g ω i).getD 0))
        (gridX g (1 / 𝔪) i ω, gridTime g i) -
      (-X (smooth_cl E 𝔪 (L ^ (-aρ)) m g ω i) +
        X (smooth_cl E 𝔪 (L ^ (-aρ)) m g ω i) * X (smooth_cl E 𝔪 (L ^ (-aρ)) m g ω i))‖ ≤
      C₃ * (1 + Real.log 𝔪) * Real.sqrt ε₀ := by
    rw [← hF]
    refine le_trans (lateSmoothSteps_norm_le ?_ hdrift) ?_
    · exact mul_nonneg (mul_nonneg hC₃.le (by linarith)) (Real.sqrt_nonneg _)
    · exact mul_le_mul_of_nonneg_left hsq (mul_nonneg hC₃.le (by linarith))
  have hR0 : 0 ≤ ‖gridX g (1 / 𝔪) (i + 1) ω - gridX g (1 / 𝔪) i ω‖ ^ 3 +
      (gridTime g (i + 1) - gridTime g i) ^ (3 / 2 : ℝ) := by
    have := Real.rpow_nonneg hΔ (3 / 2 : ℝ)
    positivity
  have hmain := TwSmooth_cleanEntry (R := C₁ * L ^ A₁ *
      (‖gridX g (1 / 𝔪) (i + 1) ω - gridX g (1 / 𝔪) i ω‖ ^ 3 +
        (gridTime g (i + 1) - gridTime g i) ^ (3 / 2 : ℝ)))
    (mul_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg hL0.le _)) hR0) hΔ hexpX hdr
  refine hmain.trans ?_
  have hcard : (Fintype.card (Site l) : ℝ) = L := typicalImproveSteps_card
  have hLL : L * (L ^ (-(3 : ℝ)) * (gridTime g (i + 1) - gridTime g i)) =
      (gridTime g (i + 1) - gridTime g i) * L ^ (-(2 : ℝ)) := by
    rw [show (-(2 : ℝ)) = 1 + (-(3 : ℝ)) by norm_num, Real.rpow_add hL0, Real.rpow_one]
    ring
  rw [hcard]
  have h2 := mul_le_mul_of_nonneg_left hrem hL0.le
  rw [hLL] at h2
  nlinarith only [h2]

/-! ### The window at a node -/

section Target

variable {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]
  {n' : ℕ} {Ωs' : Fin (n' + 1) → Type} [∀ k, MeasurableSpace (Ωs' k)]

open scoped Matrix.Norms.L2Operator

omit [∀ k, MeasurableSpace (Ωs' k)] in
/-- The last estimate of (20.2) [tw:bounds] at the state `d_I` of the run of stage `s_I` at the
node `I ∈ [k_{s_I}, k_{s_I+1}]`: on the smoothing tests of the stages up to `j`, under the joins
up to `j + 1` and the scalar conditions at the nodes `k₀ ≤ i < I`, from the comparison on the
window of length `w = (d/5000) log 𝔟` before `I`, with the nodes before `s₀` taken from a clean
run `(g', ω')` agreeing with `g` up to `k₀`. -/
private theorem TwSmooth_target {E 𝔪 𝔟 c C Δ Ab B₀ aρ CP Cv L₀ Ch C'' κs κc : ℝ} {B : ℝ → ℝ}
    {m : ℂ} {g : GridNodes n} {N : ℕ} {k : ℕ → ℕ}
    {ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ}
    {ω : GridSpace (Site l) n Ωs} {g' : GridNodes n'} {ω' : GridSpace (Site l) n' Ωs'}
    {j sI I : ℕ}
    (hEnv : TwSmoothNode_Env l E 𝔪 𝔟 c C Δ Ab B₀ m)
    (hs : ∀ j ω, (ℰ j ω).IsSymm)
    (hdiv : IsStageDiv g L₀ (dExp * Real.log 𝔟) (60 * Real.log 𝔪) N k) (hL₀ : 1 ≤ L₀)
    (hmesh : g.mesh ≤ 1) (hl32 : 𝔪 ^ 32 ≤ (l : ℝ)) (hc𝔪 : 1 ≤ c ^ 3 * 𝔪)
    (hΔ20 : Δ ≤ 1 / 20) (hT : tStar 𝔟 ≤ 1 / 100)
    (hw : dExp / 5000 * Real.log 𝔟 + 1 ≤ dExp * Real.log 𝔟 / 2)
    (hYe : m.im ≤ Real.exp (dExp * Real.log 𝔟 / 2))
    (hQcl : Real.exp (-(dExp * Real.log 𝔟 / 2)) / min 1 c ≤ 1 / 4)
    (hρ : 0 < ((l : ℝ) ^ 2) ^ (-aρ))
    (hρV : ((l : ℝ) ^ 2) ^ (-aρ) ≤
      1 / (1000 * (4 / 3)) * (TwSmoothNode_K c * (l : ℝ) ^ 2) ^ (-18 : ℝ))
    (hρY : ((l : ℝ) ^ 2) ^ (-aρ) / 2 / m.im ≤ 3 / 8000)
    (hn' : k 0 ≤ n') (htt : ∀ i ≤ k 0, gridTime g' i = gridTime g i)
    (hpre0 : stagePreE E 𝔪 𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) m g ℰ k ω 0 =
      smooth_cl E 𝔪 (((l : ℝ) ^ 2) ^ (-aρ)) m g' ω' (k 0))
    (hroot0 : (rootPath E (1 / 𝔪) (((l : ℝ) ^ 2) ^ (-aρ)) m g ω (k 0)).isSome)
    (hcN : ∀ i ≤ k 0, TwSmooth_CleanFacts E 𝔪 c (((l : ℝ) ^ 2) ^ (-aρ)) m g' ω' i)
    (hLP : ∀ a b, a ≤ b → b ≤ k 0 → dExp * Real.log 𝔟 / 2 ≤ gridTime g' a →
      LatePrimTests E (1 / 𝔪) (((l : ℝ) ^ 2) ^ (-aρ)) (𝔟 ^ (-(dExp / 100))) m g' ω' a b)
    (hchi : ∀ O : RespData l → Matrix (Site l) (Site l) ℂ,
      (O = (fun d => analyticQ d.G d.β) ∨ O = pNat) → ∀ a b, a ≤ b → b ≤ k 0 →
      dExp * Real.log 𝔟 / 2 ≤ gridTime g' a → ∀ a' b' : Site l,
      ‖∑ i ∈ Finset.Ico a b, ((g'.stepVarN (1 / 𝔪) i / 2 : ℝ) : ℂ) *
        ((fun y => (drawAt ω' i y : ℂ)) ⬝ᵥ
            (comparisonStep_quadProc E 𝔪 c (((l : ℝ) ^ 2) ^ (-aρ)) m g' O i a' b' ω' *ᵥ
              fun y => (drawAt ω' i y : ℂ)) -
          (comparisonStep_quadProc E 𝔪 c (((l : ℝ) ^ 2) ^ (-aρ)) m g' O i a' b' ω').trace)‖ ≤
        ((l : ℝ) ^ 2) ^ (-(4 : ℝ)))
    (hClW : ∀ (i : ℕ) (O : RespData l → Matrix (Site l) (Site l) ℂ), i < k 0 →
      (O = (fun d => analyticQ d.G d.β) ∨ O = pNat) →
      ‖O (smooth_cl E 𝔪 (((l : ℝ) ^ 2) ^ (-aρ)) m g' ω' (i + 1)) -
          O (smooth_cl E 𝔪 (((l : ℝ) ^ 2) ^ (-aρ)) m g' ω' i) -
          ((gridTime g' (i + 1) - gridTime g' i : ℝ) : ℂ) •
            (-O (smooth_cl E 𝔪 (((l : ℝ) ^ 2) ^ (-aρ)) m g' ω' i) +
              O (smooth_cl E 𝔪 (((l : ℝ) ^ 2) ^ (-aρ)) m g' ω' i) *
                O (smooth_cl E 𝔪 (((l : ℝ) ^ 2) ^ (-aρ)) m g' ω' i)) -
          smooth_inc E 𝔪 (((l : ℝ) ^ 2) ^ (-aρ)) m g' O ω' i‖ ≤
        (gridTime g' (i + 1) - gridTime g' i) * κc)
    (hStW : ∀ (q i : ℕ) (O : RespData l → Matrix (Site l) (Site l) ℂ), k q ≤ i → i < k (q + 1) →
      i < n → dExp * Real.log 𝔟 ≤ gridTime g i → gridTime g i ≤ 60 * Real.log 𝔪 →
      (∀ y, |drawAt ω i y| ≤ g.stepVarN (1 / 𝔪) i ^ (-(1 / 12 : ℝ))) →
      TwSmoothNode_OK E 𝔪 𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) CP Cv Δ B m g ℰ k ω i →
      (O = (fun d => analyticQ d.G d.β) ∨ O = pNat) →
      ‖O (stageRunDataE E 𝔪 𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) m g ℰ k ω q (i + 1)) -
          O (stageRunDataE E 𝔪 𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) m g ℰ k ω q i) -
          ((gridTime g (i + 1) - gridTime g i : ℝ) : ℂ) •
            (-O (stageRunDataE E 𝔪 𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) m g ℰ k ω q i) +
              O (stageRunDataE E 𝔪 𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) m g ℰ k ω q i) *
                O (stageRunDataE E 𝔪 𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) m g ℰ k ω q i)) -
          smStepN E 𝔪 𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) m g ℰ k ω q O i‖ ≤
        (gridTime g (i + 1) - gridTime g i) * κs)
    (hsteps : ∀ i < n, (∀ y, |drawAt ω i y| ≤ g.stepVarN (1 / 𝔪) i ^ (-(1 / 12 : ℝ))) →
      ‖gridX g (1 / 𝔪) (i + 1) ω - gridX g (1 / 𝔪) i ω‖ + (gridTime g (i + 1) - gridTime g i) <
        1 / (1000 * (4 / 3)) * (TwSmoothNode_K c * (l : ℝ) ^ 2) ^ (-18 : ℝ) *
          ((l : ℝ) ^ 2) ^ (-aρ))
    (hheat : ∀ (r : ℝ) (d : RespData l),
      let d0 := clData E (1 / 𝔪) m.im (0, 0) (fun _ => m)
      let c₀ := d0.β / d0.m
      let ℓ := (c₀ * Real.exp (-r)) ^ (-(1 / 2 : ℝ))
      (∀ x, c₀ * Real.exp (-r) / 2 ≤ d.mass x ∧ d.mass x ≤ 2 * c₀ * Real.exp (-r)) →
      (∀ a b, d.mass a * d.P a b = d.mass b * d.P b a) → (∀ a b, 0 ≤ d.P a b) →
      (∀ a, ∑ b, d.P a b = 1) →
      LoewnerLe ((1 / 2 : ℝ) • refL d0.Lap c₀ r) d.Lap → 0 ≤ r → m.im ≤ Real.exp r → ℓ ≤ l →
      ℓ ≤ 𝔪 ^ (32 : ℝ) →
      ∀ j : ℕ, C'' * Real.log 𝔪 ≤ j → ∀ f : Site l → ℝ,
        ∑ x, d.mass x * ((lazyP (of d.P) ^ j) *ᵥ f) x ^ 2 ≤
          (Ch * ((j : ℝ) ^ (-(1 / 2 : ℝ)) + Ch * ℓ / l)) ^ 2 * (∑ x, d.mass x * |f x|) ^ 2)
    (hCh : 0 < Ch)
    (hChm : Ch / Real.sqrt 𝔪 ≤ Real.sqrt (Real.exp (-(dExp / 5000 * Real.log 𝔟 + 1))))
    (hCP : 16 * Ch ≤ CP) (hκs : 0 ≤ κs) (hκc : 0 ≤ κc)
    (hη : ∀ t : ℝ, dExp / 5000 * Real.log 𝔟 ≤ t → t ≤ dExp / 5000 * Real.log 𝔟 + 1 →
      2 * ((t + 2) * (𝔟 ^ (-(dExp / 100)) + (Fintype.card (Site l) : ℝ) *
          ((l : ℝ) ^ 2) ^ (-(4 : ℝ))) +
        (3 * ((t + 2) * (𝔟 ^ (-(dExp / 100)) + (Fintype.card (Site l) : ℝ) *
          ((l : ℝ) ^ 2) ^ (-(4 : ℝ)))) * t + (κs + κc) * t +
          (3 * 𝔟 ^ (-bjExp) + 4 * tStar 𝔟) * (t + 1) +
          6 * (Fintype.card (Site l) : ℝ) ^ 2 * g.mesh * t) * Real.exp (3 * t)) +
        Real.exp (-t) * (4 + 2 * (⌈C'' * Real.log 𝔪⌉₊ : ℝ)) ≤ 𝔟 ^ (-(dExp / 10000)))
    (htests : ∀ j' ≤ j, ω ∈ TwSmoothTests_set E 𝔪 𝔟 aρ CP Cv Δ B m g k ℰ j')
    (hjoin : ∀ j' ≤ j + 1,
      JumpOk (stagePreE E 𝔪 𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) m g ℰ k ω j') (ℰ j' ω) (tStar 𝔟) ∧
        JumpActive (stagePreE E 𝔪 𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) m g ℰ k ω j')
          (stageDataE E 𝔪 𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) m g ℰ k ω (k j')) (𝔟 ^ (-bjExp)))
    (hj : j < N) (hsI : sI ≤ j + 1) (hlo : k sI ≤ I) (hhi : I ≤ k (sI + 1))
    (hlast : sI = j + 1 → I = k sI)
    (hOrd : ∀ i', k 0 ≤ i' → i' < I →
      TwSmoothNode_Ord E 𝔪 𝔟 CP Cv Δ B m
        (stageDataE E 𝔪 𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) m g ℰ k ω i') (gridTime g i')) :
    SmoothLine (stageRunDataE E 𝔪 𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) m g ℰ k ω sI I) 𝔟 CP := by
  set ρ : ℝ := ((l : ℝ) ^ 2) ^ (-aρ) with hρdef
  obtain ⟨hk, hkN, hs0, hsN, hlenD⟩ := hdiv
  have h𝔪 : 2 ≤ 𝔪 := hEnv.h𝔪
  have h𝔪0 : 0 < 𝔪 := by linarith
  have h𝔪1 : (1 : ℝ) ≤ 𝔪 := by linarith
  have hY0 : 0 < m.im := hEnv.hc.trans_le hEnv.hcY
  have h𝔟1 : 1 < 𝔟 := hEnv.h𝔟
  have h𝔟0 : 0 < 𝔟 := by linarith
  have hk0n : k 0 ≤ n := (hk.monotone (Nat.zero_le N)).trans hkN
  have hk0I : k 0 ≤ I := (hk.monotone (Nat.zero_le sI)).trans hlo
  have hIj : I ≤ k (j + 1) := by
    rcases hsI.lt_or_eq with h | h
    · exact hhi.trans (hk.monotone (by omega))
    · rw [hlast h, h]
  have hT2 : tStar 𝔟 ≤ 1 / 2 := by linarith
  have hT0 : 0 ≤ tStar 𝔟 := Real.rpow_nonneg h𝔟0.le _
  set ξ' : ℝ := 3 * 𝔟 ^ (-bjExp) + 4 * tStar 𝔟 with hξ'
  have hξ'0 : 0 ≤ ξ' := by have := Real.rpow_nonneg h𝔟0.le (-bjExp); positivity
  have hd0 : (0 : ℝ) < dExp := by norm_num [dExp]
  have hlog𝔟 : 0 < Real.log 𝔟 := Real.log_pos h𝔟1
  obtain ⟨hIn, htime, hrun⟩ := TwSmoothNode_path (CP := CP) (Cv := Cv) (B := B) hEnv g ℰ k ω hs
    hk N j sI I hj hkN hs0 hsN hρ hρV hroot0
    (fun r hr i h1 h2 h3 => (htests r hr).1 i h1 h2 h3) (fun r hr => (hjoin r hr).1) hsteps
    hsI hlo hhi hlast hOrd
  have hsge : ∀ i, k 0 ≤ i → dExp * Real.log 𝔟 ≤ gridTime g i := fun i hi =>
    hs0 ▸ stb_time_mono g hi
  -- the window `[r, I]` of length `t ∈ [w, w + 1]`
  have hgt0 : gridTime g 0 = 0 := by
    unfold gridTime
    simpa using g.time_zero
  have hsI0 : dExp * Real.log 𝔟 ≤ gridTime g I := hsge I hk0I
  have hw0 : 0 < dExp / 5000 * Real.log 𝔟 := by positivity
  obtain ⟨r, hrI, hw1, hw2⟩ := TwSmooth_pickR (gridTime g) hgt0
    (fun i => (stb_step_le_mesh g i).trans hmesh) hw0 (w := dExp / 5000 * Real.log 𝔟)
    (I := I) (by nlinarith)
  have hsr : dExp * Real.log 𝔟 / 2 ≤ gridTime g r := by linarith
  have hs0r : 0 ≤ dExp * Real.log 𝔟 / 2 := by positivity
  obtain ⟨K, rfl⟩ : ∃ K, I = r + K := ⟨I - r, by omega⟩
  -- the run index of the window states
  set σ : ℕ → ℕ := fun i => if i < r + K then lastJoin k i else sI with hσ
  have hσrange : ∀ i, k 0 ≤ i → i ≤ r + K →
      σ i ≤ sI ∧ k (σ i) ≤ i ∧ i ≤ k (σ i + 1) ∧ (i < r + K → σ i = lastJoin k i) := by
    intro i hi0 hiI
    rcases hiI.lt_or_eq with h | h
    · have e : σ i = lastJoin k i := by simp only [hσ, h, ite_true]
      obtain ⟨h1, h2⟩ := TwSmooth_lastJoin_mem hk hi0
      refine ⟨?_, e ▸ h1, e ▸ h2.le, fun _ => e⟩
      rw [e]
      by_contra hcon
      have := hk.monotone (show sI + 1 ≤ lastJoin k i by omega)
      omega
    · have e : σ i = sI := by simp only [hσ, h, lt_irrefl, ite_false]
      rw [e, h]
      exact ⟨le_rfl, hlo, hhi, fun h' => absurd h' (lt_irrefl _)⟩
  have hσj : ∀ i, k 0 ≤ i → i < r + K → lastJoin k i ≤ j := by
    intro i hi0 hiI
    obtain ⟨h1, h2, -, h4⟩ := hσrange i hi0 hiI.le
    rw [h4 hiI] at h1 h2
    by_contra hcon
    have hq : lastJoin k i = j + 1 := by omega
    have := hlast (by omega)
    rw [hq] at h2
    omega
  have hsome : ∀ i, k 0 ≤ i → i ≤ r + K →
      (stageRunE E 𝔪 𝔟 ρ m g ℰ k ω (σ i) i).isSome := by
    intro i hi0 hiI
    obtain ⟨h1, h2, h3, -⟩ := hσrange i hi0 hiI
    exact (hrun (σ i) h1).1 i h2 (le_min h3 hiI)
  have hRS : ∀ i, k 0 ≤ i → i ≤ r + K →
      RootState (stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω (σ i) i) := by
    intro i hi0 hiI
    obtain ⟨-, h2, h3, -⟩ := hσrange i hi0 hiI
    exact smoothWindow_rootState E 𝔪 𝔟 ρ m g ℰ k ω hs hk h𝔪0 hY0 h𝔟1 (σ i) i h2 h3
      (hsome i hi0 hiI)
  have hordS : ∀ i, k 0 ≤ i → i < r + K →
      TwSmoothNode_OK E 𝔪 𝔟 ρ CP Cv Δ B m g ℰ k ω i := by
    intro i hi0 hiI
    obtain ⟨h1, h2⟩ := TwSmooth_lastJoin_mem hk hi0
    obtain ⟨hq, -, -, h4⟩ := hσrange i hi0 hiI.le
    rw [h4 hiI] at hq
    exact (hrun (lastJoin k i) hq).2.1 i h1 (lt_min h2 hiI)
  have hdrawS : ∀ i, k 0 ≤ i → i < r + K →
      ∀ y, |drawAt ω i y| ≤ g.stepVarN (1 / 𝔪) i ^ (-(1 / 12 : ℝ)) := by
    intro i hi0 hiI
    obtain ⟨h1, h2⟩ := TwSmooth_lastJoin_mem hk hi0
    obtain ⟨hq, -, -, h4⟩ := hσrange i hi0 hiI.le
    rw [h4 hiI] at hq
    have hst := (hrun (lastJoin k i) hq).2.2
    have hmn : i < min (k (lastJoin k i + 1)) (r + K) := lt_min h2 hiI
    have hlt : i < k (lastJoin k i) +
        stageStop (TwSmoothNode_OK E 𝔪 𝔟 ρ CP Cv Δ B m g ℰ k ω) k (lastJoin k i) := by omega
    exact (htests (lastJoin k i) (hσj i hi0 hiI)).1 i h1 hlt (by omega)
  -- the window sequence
  obtain ⟨W, hWc, hWs⟩ : ∃ W : ℕ → RespData l,
      (∀ i, i < k 0 → W i = smooth_cl E 𝔪 ρ m g' ω' i) ∧
      (∀ i, k 0 ≤ i → W i = stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω (σ i) i) :=
    ⟨fun i => if i < k 0 then smooth_cl E 𝔪 ρ m g' ω' i
      else stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω (σ i) i,
      fun i h => by simp only [h, ite_true], fun i h => by simp only [not_lt.2 h, ite_false]⟩
  have hnode : ∀ i, r ≤ i → i < r + K →
      0 < (W i).m ∧ 0 < (W i).β ∧ (∀ a, 0 < (W i).y a) ∧ (∀ a b, 0 ≤ (W i).P a b) ∧
      (∀ a b, (W i).mass a * (W i).P a b = (W i).mass b * (W i).P b a) ∧
      (∀ a, ∑ b, (W i).P a b = 1) ∧ (∀ a, |(W i).y a - 1| ≤ 1 / 20) ∧
      (∀ a, (W i).mass a =
        (clData E (1 / 𝔪) m.im ((0 : Site l → ℝ), 0) fun _ => m).β /
          (clData E (1 / 𝔪) m.im ((0 : Site l → ℝ), 0) fun _ => m).m *
          Real.exp (-gridTime g i) * (W i).y a ^ 2) ∧
      ‖analyticQ (W i).G (W i).β‖ ≤ 1 / 2 ∧
      LoewnerLe ((1 / 2 : ℝ) • refL (clData E (1 / 𝔪) m.im ((0 : Site l → ℝ), 0) fun _ => m).Lap
        ((clData E (1 / 𝔪) m.im ((0 : Site l → ℝ), 0) fun _ => m).β /
          (clData E (1 / 𝔪) m.im ((0 : Site l → ℝ), 0) fun _ => m).m) (gridTime g i))
        (W i).Lap := by
    intro i hri hiI
    by_cases hi0 : i < k 0
    · rw [hWc i hi0]
      have h := hcN i hi0.le
      have e := htt i hi0.le
      have hsi : dExp * Real.log 𝔟 / 2 ≤ gridTime g' i := by
        rw [e]; exact hsr.trans (stb_time_mono g hri)
      have hmc : 0 < min 1 c := lt_min one_pos hEnv.hc
      have hqcl : Real.exp (-gridTime g' i) / min 1 c ≤ 1 / 4 :=
        (div_le_div_of_nonneg_right (Real.exp_le_exp.2 (by linarith)) hmc.le).trans hQcl
      exact ⟨h.hm, h.hβ, h.hy, h.hP, h.hrev, h.hrow, h.hy1, fun a => by rw [h.hmass a, ← e],
        h.hQ hqcl, by rw [← e]; exact h.hL⟩
    · have hi0' : k 0 ≤ i := not_lt.1 hi0
      obtain ⟨h1, h2⟩ := TwSmooth_lastJoin_mem hk hi0'
      have hσi : σ i = lastJoin k i := (hσrange i hi0' hiI.le).2.2.2 hiI
      rw [hWs i hi0', hσi]
      have hN := TwSmoothNode_node hEnv g ℰ k ω hs hk (lastJoin k i) i h1 h2 (hsge i hi0')
        (htime i hiI.le) hρ hρV (hordS i hi0' hiI)
      dsimp only at hN
      obtain ⟨-, -, -, -, -, -, -, hRSd, hQ4, hy, -, -, -, -, hLo⟩ := hN
      obtain ⟨hP, hrow, hrev, -, -, -, -⟩ := field_markov _ hRSd
      have hy0 : ∀ a, 0 < (stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω (lastJoin k i) i).y a := by
        obtain ⟨-, -, -, -, -, ⟨-, -, hy'⟩, -⟩ := id hRSd
        exact hy'
      have hQn := lateSmoothSteps_norm_le (by norm_num) hQ4
      refine ⟨hRSd.2.1, hRSd.1, hy0, hP, hrev, hrow, fun a => (hy a).trans hΔ20,
        TwSmooth_massRun E 𝔪 𝔟 ρ m g ℰ k ω _ i h𝔪0 hY0, by linarith, ?_⟩
      rw [smoothWindow_c0 (l := l) (E := E) h𝔪0 hY0,
        show m.im ^ 3 / 𝔪 ^ 2 = (1 / 𝔪) ^ 2 * m.im ^ 3 by ring]
      exact hLo
  -- the norms along the window
  have hnorm : ∀ i, k 0 ≤ i ∨ r ≤ i → i ≤ r + K →
      ‖analyticQ (W i).G (W i).β‖ ≤ 1 ∧ ‖pNat (W i)‖ ≤ 1 := by
    intro i _ hiI
    by_cases hi0 : i < k 0
    · rw [hWc i hi0]
      have h := hcN i hi0.le
      exact ⟨(smoothWindow_QlePNat _ h.hβ.le).trans h.hpn, h.hpn⟩
    · rw [hWs i (not_lt.1 hi0)]
      exact (smoothWindow_rootNorms _ (hRS i (not_lt.1 hi0) hiI)).symm
  -- the joins
  have hjoinF : ∀ j', j' ≤ j + 1 → (stagePreRootE E 𝔪 𝔟 ρ m g ℰ k ω j').isSome →
      (∀ x, |(stageDataE E 𝔪 𝔟 ρ m g ℰ k ω (k j')).y x - (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω j').y x| ≤
        tStar 𝔟 * (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω j').y x) ∧
      ∀ O : RespData l → Matrix (Site l) (Site l) ℂ,
        (O = (fun d => analyticQ d.G d.β) ∨ O = pNat) →
        ‖O (stageDataE E 𝔪 𝔟 ρ m g ℰ k ω (k j')) - O (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω j')‖ ≤ ξ' := by
    intro j' hj' hroot
    have h := smoothWindow_join hk h𝔪0 hY0 h𝔟0 hT2 hroot
      (TwSmooth_preRoot E 𝔪 𝔟 ρ m g ℰ k ω hs hk h𝔪0 hY0 h𝔟1 j' hroot) (hjoin j' hj').1
      (hjoin j' hj').2
    refine ⟨h.1, fun O hO => ?_⟩
    rcases hO with rfl | rfl
    · exact h.2.1
    · exact h.2.2
  have hD0 : stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω 0 (k 0) = stageDataE E 𝔪 𝔟 ρ m g ℰ k ω (k 0) :=
    stageRunDataE_eq_data E 𝔪 𝔟 ρ m g ℰ k hk ω 0 (k 0) le_rfl (hk (Nat.lt_succ_self 0))
  -- the state at the end of the window
  have hσI : σ (r + K) = sI := by simp only [hσ, lt_irrefl, ite_false]
  have hyI : ∀ a, 9 / 16 ≤ (W (r + K)).y a := by
    obtain ⟨p, hp⟩ : ∃ p, r + K = p + 1 := ⟨r + K - 1, by omega⟩
    by_cases hp0 : p < k 0
    · have hI0 : r + K = k 0 := by omega
      have hsI0' : sI = 0 := by
        by_contra h
        have := hk (show 0 < sI by omega)
        omega
      rw [hWs _ hk0I, hσI, hsI0', hI0, hD0]
      intro a
      have hj0 := hjoinF 0 (Nat.zero_le _) hroot0
      have h3 : |(stagePreE E 𝔪 𝔟 ρ m g ℰ k ω 0).y a - 1| ≤ 1 / 20 + 3 / 8000 := by
        rw [hpre0]
        have := (hcN (k 0) le_rfl).hy1 a
        linarith only [this]
      exact TwSmooth_yjump h3 (hj0.1 a) hT
    · have hp0' : k 0 ≤ p := not_lt.1 hp0
      have hpI : p < r + K := by omega
      have hrp : r ≤ p := by omega
      obtain ⟨h1, h2⟩ := TwSmooth_lastJoin_mem hk hp0'
      set q := lastJoin k p with hq
      have hσp : σ p = q := (hσrange p hp0' hpI.le).2.2.2 hpI
      have hnp := hnode p hrp hpI
      rw [hWs p hp0', hσp] at hnp
      obtain ⟨-, -, -, -, -, -, hy1p, -⟩ := hnp
      have hNp := TwSmoothNode_node hEnv g ℰ k ω hs hk q p h1 h2 (hsge p hp0') (htime p hpI.le)
        hρ hρV (hordS p hp0' hpI)
      dsimp only at hNp
      have hsp : (stageRunE E 𝔪 𝔟 ρ m g ℰ k ω q p).isSome := by
        have := hsome p hp0' hpI.le
        rwa [hσp] at this
      obtain ⟨hsp1, hyst⟩ := smoothWindow_stepY hY0 h1 hsp hNp.1
        (hsteps p (by omega) (hdrawS p hp0' hpI))
      have hnext := TwSmooth_sigNext hk hlo hhi hp0' hpI
      rw [← hp] at hnext
      simp only [lt_irrefl, ite_false] at hnext
      rw [hWs _ hk0I, hσI]
      rcases hnext with h | ⟨h, hk1⟩
      · rw [h, hp]
        exact fun a => TwSmooth_ylow (TwSmooth_ystep (hy1p a) (hyst a) hρY)
      · rw [h, hk1, stageRunDataE_eq_data E 𝔪 𝔟 ρ m g ℰ k hk ω (q + 1) (k (q + 1)) le_rfl
          (hk (Nat.lt_succ_self _))]
        have hqj : q + 1 ≤ j + 1 := by have := hσj p hp0' hpI; omega
        rw [← hp, hk1] at hsp1 hyst
        rw [stageRunDataE_eq_pre] at hyst
        have hj1 := hjoinF (q + 1) hqj hsp1
        exact fun a => TwSmooth_yjump (TwSmooth_ystep (hy1p a) (hyst a) hρY) (hj1.1 a) hT
  -- the increments
  obtain ⟨inc, hIc, hIs⟩ : ∃ inc : (RespData l → Matrix (Site l) (Site l) ℂ) → ℕ →
      Matrix (Site l) (Site l) ℂ,
      (∀ O i, i < k 0 → inc O i = smooth_inc E 𝔪 ρ m g' O ω' i) ∧
      (∀ O i, k 0 ≤ i → inc O i = smStepN E 𝔪 𝔟 ρ m g ℰ k ω (lastJoin k i) O i) :=
    ⟨fun O i => if i < k 0 then smooth_inc E 𝔪 ρ m g' O ω' i
      else smStepN E 𝔪 𝔟 ρ m g ℰ k ω (lastJoin k i) O i,
      fun O i h => by simp only [h, ite_true], fun O i h => by simp only [not_lt.2 h, ite_false]⟩
  -- the steps of the window
  have hstepW : ∀ O : RespData l → Matrix (Site l) (Site l) ℂ,
      (O = (fun d => analyticQ d.G d.β) ∨ O = pNat) → ∀ i, r ≤ i → i < r + K →
      ‖O (W (i + 1)) - O (W i) - ((gridTime g (i + 1) - gridTime g i : ℝ) : ℂ) •
          (-O (W i) + O (W i) * O (W i)) - inc O i‖ ≤
        (gridTime g (i + 1) - gridTime g i) * (κs + κc) +
          (if i + 1 ∈ (Finset.range (N + 1)).image k then ξ' else 0) := by
    intro O hO i hri hiI
    have hΔs : 0 ≤ gridTime g (i + 1) - gridTime g i :=
      sub_nonneg.2 (stb_time_mono g (Nat.le_succ i))
    have hite : 0 ≤ (if i + 1 ∈ (Finset.range (N + 1)).image k then ξ' else 0) := by
      split_ifs
      · exact hξ'0
      · exact le_rfl
    have hκs' : (gridTime g (i + 1) - gridTime g i) * κs ≤
        (gridTime g (i + 1) - gridTime g i) * (κs + κc) :=
      mul_le_mul_of_nonneg_left (by linarith only [hκc]) hΔs
    have hκc' : (gridTime g (i + 1) - gridTime g i) * κc ≤
        (gridTime g (i + 1) - gridTime g i) * (κs + κc) :=
      mul_le_mul_of_nonneg_left (by linarith only [hκs]) hΔs
    by_cases hcl1 : i + 1 < k 0
    · rw [hWc i (by omega), hWc (i + 1) hcl1, hIc O i (by omega)]
      have hb := hClW i O (by omega) hO
      rw [htt (i + 1) hcl1.le, htt i (by omega)] at hb
      exact hb.trans (by linarith only [hκc', hite])
    by_cases hcl2 : i + 1 = k 0
    · have hσ0 : σ (k 0) = 0 := by
        have h := (hσrange (k 0) le_rfl hk0I).2.1
        exact Nat.le_zero.1 (hk.le_iff_le.1 (h.trans (hk.monotone (Nat.zero_le 0))))
      have hb := hClW i O (by omega) hO
      rw [hWc i (by omega), hIc O i (by omega)]
      rw [hcl2] at hb hκc' ⊢
      rw [hWs (k 0) le_rfl, hσ0, hD0]
      rw [← hpre0, htt (k 0) le_rfl, htt i (by omega)] at hb
      have hj := (hjoinF 0 (Nat.zero_le _) hroot0).2 O hO
      have h3 := TwSmooth_jumpStep _ _ _ _ _ hb hj
      have hmem : k 0 ∈ (Finset.range (N + 1)).image k :=
        Finset.mem_image.2 ⟨0, Finset.mem_range.2 (Nat.succ_pos N), rfl⟩
      simp only [hmem, ite_true]
      exact h3.trans (by linarith only [hκc'])
    have hi0 : k 0 ≤ i := by omega
    obtain ⟨h1, h2⟩ := TwSmooth_lastJoin_mem hk hi0
    have hσi : σ i = lastJoin k i := (hσrange i hi0 hiI.le).2.2.2 hiI
    have hqsI : lastJoin k i ≤ sI := by have := (hσrange i hi0 hiI.le).1; rwa [hσi] at this
    have hqj := hσj i hi0 hiI
    rw [hWs i hi0, hWs (i + 1) (by omega), hσi, hIs O i hi0]
    have hb := hStW (lastJoin k i) i O h1 h2 (by omega) (hsge i hi0) (htime i hiI.le)
      (hdrawS i hi0 hiI) (hordS i hi0 hiI) hO
    have hnext := TwSmooth_sigNext hk hlo hhi hi0 hiI
    have hσn : σ (i + 1) = (if i + 1 < r + K then lastJoin k (i + 1) else sI) := rfl
    rw [hσn]
    rcases hnext with h | ⟨h, hk1⟩
    · rw [h]
      exact hb.trans (by linarith only [hκs', hite])
    · rw [h]
      have hP : stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω (lastJoin k i) (i + 1) =
          stagePreE E 𝔪 𝔟 ρ m g ℰ k ω (lastJoin k i + 1) := by
        rw [hk1]; exact stageRunDataE_eq_pre E 𝔪 𝔟 ρ m g ℰ k ω _
      have hD : stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω (lastJoin k i + 1) (i + 1) =
          stageDataE E 𝔪 𝔟 ρ m g ℰ k ω (k (lastJoin k i + 1)) := by
        rw [hk1]
        exact stageRunDataE_eq_data E 𝔪 𝔟 ρ m g ℰ k hk ω _ _ le_rfl (hk (Nat.lt_succ_self _))
      rw [hP] at hb
      rw [hD]
      have hroot : (stagePreRootE E 𝔪 𝔟 ρ m g ℰ k ω (lastJoin k i + 1)).isSome := by
        rw [← stageRunE_eq_pre]
        exact (hrun _ hqsI).1 _ (hk.monotone (Nat.le_succ _)) (le_min le_rfl (by omega))
      have hj := (hjoinF _ (by omega) hroot).2 O hO
      have h3 := TwSmooth_jumpStep _ _ _ _ _ hb hj
      have hmem : i + 1 ∈ (Finset.range (N + 1)).image k :=
        Finset.mem_image.2 ⟨lastJoin k i + 1, Finset.mem_range.2 (by omega), hk1.symm⟩
      simp only [hmem, ite_true]
      exact h3.trans (by linarith only [hκs'])
  -- the martingale pieces between joins
  have hτ4 : (0 : ℝ) ≤ ((l : ℝ) ^ 2) ^ (-(4 : ℝ)) := Real.rpow_nonneg (by positivity) _
  have hpiece : ∀ O : RespData l → Matrix (Site l) (Site l) ℂ,
      (O = (fun d => analyticQ d.G d.β) ∨ O = pNat) → ∀ a b, r ≤ a → a ≤ b → b ≤ r + K →
      (∀ j' ≤ N, ¬ (a < k j' ∧ k j' < b)) →
      ‖∑ i ∈ Finset.Ico a b, inc O i‖ ≤
        𝔟 ^ (-(dExp / 100)) + (Fintype.card (Site l) : ℝ) * ((l : ℝ) ^ 2) ^ (-(4 : ℝ)) := by
    intro O hO a b hra hab hbI hnj
    by_cases hb0 : b ≤ k 0
    · rw [Finset.sum_congr rfl fun i hi => hIc O i (by have := Finset.mem_Ico.1 hi; omega)]
      have hsa : dExp * Real.log 𝔟 / 2 ≤ gridTime g' a := by
        rw [htt a (by omega)]; exact hsr.trans (stb_time_mono g hra)
      exact smoothWindow_cleanSigma hY0 (hb0.trans hn')
        (fun i _ hib => (hcN i (by omega)).good) (hLP a b hab hb0 hsa) hO
        (fun a' b' => hchi O hO a b hab hb0 hsa a' b') hτ4
    by_cases ha0 : k 0 ≤ a
    · rcases hab.lt_or_eq with hab' | hab'
      · obtain ⟨h1, h2⟩ := TwSmooth_lastJoin_mem hk ha0
        have haI : a < r + K := by omega
        have hσa : σ a = lastJoin k a := (hσrange a ha0 haI.le).2.2.2 haI
        have hqsI : lastJoin k a ≤ sI := by have := (hσrange a ha0 haI.le).1; rwa [hσa] at this
        have hqj := hσj a ha0 haI
        have hbq : b ≤ k (lastJoin k a + 1) := by
          by_contra hcon
          exact hnj (lastJoin k a + 1) (by omega) ⟨h2, by omega⟩
        rw [Finset.sum_congr rfl fun i hi => by
          have := Finset.mem_Ico.1 hi
          rw [hIs O i (by omega), TwSmooth_lastJoin hk (by omega : k (lastJoin k a) ≤ i)
            (by omega : i < k (lastJoin k a + 1))]]
        have hst := (hrun _ hqsI).2.2
        have hmn : b ≤ min (k (lastJoin k a + 1)) (r + K) := le_min hbq hbI
        have hb' : b ≤ k (lastJoin k a) +
            stageStop (TwSmoothNode_OK E 𝔪 𝔟 ρ CP Cv Δ B m g ℰ k ω) k (lastJoin k a) := by omega
        exact smoothWindow_stageSigma (htests _ hqj) h1 hab hb' hO hτ4
      · subst hab'
        simp only [Finset.Ico_self, Finset.sum_empty, norm_zero]
        have := Real.rpow_nonneg h𝔟0.le (-(dExp / 100))
        positivity
    · exact absurd ⟨by omega, by omega⟩ (hnj 0 (Nat.zero_le N))
  -- the facts at the first node `r` and the heat bound there
  obtain ⟨hmr, hβr, hyr, hPr, hrevr, hrowr, hy1r, hmassr, hQr, hLr⟩ := hnode r le_rfl hrI
  have hc0e := smoothWindow_c0 (l := l) (E := E) h𝔪0 hY0
  obtain ⟨hℓ0, hℓ32, hℓl⟩ := TwSmooth_ell (𝔪 := 𝔪) (Y := m.im) (s := gridTime g r) h𝔪1 hEnv.hc
    hEnv.hcY hc𝔪 hc0e (htime r hrI.le) hl32
  have hlpos : (0 : ℝ) < l := lt_of_lt_of_le (by positivity) hl32
  have hsq𝔪 : 0 < Real.sqrt 𝔪 := Real.sqrt_pos.2 h𝔪0
  have hsq1 : 1 ≤ Real.sqrt 𝔪 := by
    rw [Real.le_sqrt (by norm_num) h𝔪0.le]
    linarith
  have hc₀0 : 0 ≤ (clData E (1 / 𝔪) m.im ((0 : Site l → ℝ), 0) fun _ => m).β /
      (clData E (1 / 𝔪) m.im ((0 : Site l → ℝ), 0) fun _ => m).m := by
    rw [hc0e]; positivity
  have hmassB : ∀ x, (clData E (1 / 𝔪) m.im ((0 : Site l → ℝ), 0) fun _ => m).β /
        (clData E (1 / 𝔪) m.im ((0 : Site l → ℝ), 0) fun _ => m).m * Real.exp (-gridTime g r) /
          2 ≤ (W r).mass x ∧
      (W r).mass x ≤ 2 * ((clData E (1 / 𝔪) m.im ((0 : Site l → ℝ), 0) fun _ => m).β /
        (clData E (1 / 𝔪) m.im ((0 : Site l → ℝ), 0) fun _ => m).m) *
          Real.exp (-gridTime g r) := by
    intro x
    rw [hmassr x]
    have hA : 0 ≤ (clData E (1 / 𝔪) m.im ((0 : Site l → ℝ), 0) fun _ => m).β /
        (clData E (1 / 𝔪) m.im ((0 : Site l → ℝ), 0) fun _ => m).m *
          Real.exp (-gridTime g r) := mul_nonneg hc₀0 (Real.exp_pos _).le
    rw [mul_assoc 2]
    exact TwSmooth_massBounds hA (hy1r x)
  have hYr : m.im ≤ Real.exp (gridTime g r) := hYe.trans (Real.exp_le_exp.2 hsr)
  have hheatr := hheat (gridTime g r) (W r) hmassB hrevr hPr hrowr hLr (stb_time_nonneg g r) hYr
    (by
      refine le_trans ?_ hℓl
      exact le_mul_of_one_le_right hℓ0 hsq1)
    hℓ32
  -- the state at the end of the window
  have hRSI := hRS (r + K) hk0I le_rfl
  rw [← hWs (r + K) hk0I] at hRSI
  obtain ⟨-, -, hrevI, -, -, -, -⟩ := field_markov _ hRSI
  have hmassI : ∀ a, (W (r + K)).mass a =
      (clData E (1 / 𝔪) m.im ((0 : Site l → ℝ), 0) fun _ => m).β /
        (clData E (1 / 𝔪) m.im ((0 : Site l → ℝ), 0) fun _ => m).m *
        Real.exp (-gridTime g (r + K)) * (W (r + K)).y a ^ 2 := by
    rw [hWs (r + K) hk0I]
    exact TwSmooth_massRun E 𝔪 𝔟 ρ m g ℰ k ω _ _ h𝔪0 hY0
  -- the error of the window
  have hL0t : Ch * ((clData E (1 / 𝔪) m.im ((0 : Site l → ℝ), 0) fun _ => m).β /
        (clData E (1 / 𝔪) m.im ((0 : Site l → ℝ), 0) fun _ => m).m *
          Real.exp (-gridTime g r)) ^ (-(1 / 2 : ℝ)) / l ≤
      Real.sqrt (Real.exp (-(gridTime g (r + K) - gridTime g r))) := by
    refine le_trans ?_ (hChm.trans (Real.sqrt_le_sqrt (Real.exp_le_exp.2 (by linarith))))
    rw [div_le_div_iff₀ hlpos hsq𝔪]
    calc Ch * ((clData E (1 / 𝔪) m.im ((0 : Site l → ℝ), 0) fun _ => m).β /
          (clData E (1 / 𝔪) m.im ((0 : Site l → ℝ), 0) fun _ => m).m *
            Real.exp (-gridTime g r)) ^ (-(1 / 2 : ℝ)) * Real.sqrt 𝔪 =
        Ch * (((clData E (1 / 𝔪) m.im ((0 : Site l → ℝ), 0) fun _ => m).β /
          (clData E (1 / 𝔪) m.im ((0 : Site l → ℝ), 0) fun _ => m).m *
            Real.exp (-gridTime g r)) ^ (-(1 / 2 : ℝ)) * Real.sqrt 𝔪) := by ring
      _ ≤ Ch * l := mul_le_mul_of_nonneg_left hℓl hCh.le
  have hline := smoothWindow_line (W := W) (s := gridTime g) (k := k) (N := N) (r := r) (K := K)
    (incQ := inc fun d => analyticQ d.G d.β) (incP := inc pNat) (κ := κs + κc) (ξ := ξ')
    (μ := g.mesh) (C'' := C'') (CP := CP) (𝔟 := 𝔟) (𝔪 := 𝔪)
    hk (fun i => stb_time_mono g (Nat.le_succ i)) (fun i => stb_step_le_mesh g i)
    (fun j' hj' => hL₀.trans (hlenD j' hj').1)
    (fun i hi => (hnorm (r + i) (Or.inr (by omega)) (by omega)).1)
    (fun i hi => (hnorm (r + i) (Or.inr (by omega)) (by omega)).2)
    (fun a b h1 h2 h3 h4 => hpiece _ (Or.inl rfl) a b h1 h2 h3 h4)
    (fun a b h1 h2 h3 h4 => hpiece _ (Or.inr rfl) a b h1 h2 h3 h4)
    (fun i hi => hstepW _ (Or.inl rfl) (r + i) (by omega) (by omega))
    (fun i hi => hstepW _ (Or.inr rfl) (r + i) (by omega) (by omega))
    (by have := Real.rpow_nonneg h𝔟0.le (-(dExp / 100)); positivity) hξ'0 hc₀0 hmr hβr hyr
    hrevr (fun a => by have := abs_le.1 (hy1r a); linarith only [this.2]) hmassr hQr
    hRSI.2.1 hRSI.1 hyI hrevI hmassI hheatr hCh (by positivity) hL0t hCP
    (hη _ (by linarith) (by linarith))
  rwa [hWs (r + K) hk0I, hσI] at hline

end Target

/-! ### The constants -/

/-- `𝔟^{−d/8}`, `𝔟^{−d/2}` and `𝔟^{d/2}` as exponentials. -/
private theorem TwSmooth_expRpow {𝔟 : ℝ} (h𝔟 : 0 < 𝔟) :
    Real.exp (-(dExp * Real.log 𝔟 / 2)) = 𝔟 ^ (-(dExp / 2)) ∧
      Real.exp (dExp * Real.log 𝔟 / 2) = 𝔟 ^ (dExp / 2) := by
  refine ⟨?_, ?_⟩ <;> rw [Real.rpow_def_of_pos h𝔟] <;> congr 1 <;> ring

/-- The drift rate of the window: `κ_s + κ_c ≤ K_κ(1 + log 𝔟)²𝔟^{−d/100}` with the stage rate
`κ_s = L^{−2} + C₂(1 + log l)√(𝔟^{−d/12})` and the clean rate
`κ_c = L^{−2} + C₃(1 + log 𝔪)√(5𝔟^{−d/8})`, `L = l²`. -/
private theorem TwSmooth_kappa {𝔟 L ll lm C₂ C₃ B₀ Ab : ℝ} (h𝔟 : 1 ≤ 𝔟) (hL : 𝔟 ≤ L)
    (hll0 : 0 ≤ ll) (hll : ll ≤ (B₀ + 1) * Ab * Real.log 𝔟) (hlm0 : 0 ≤ lm)
    (hlm : lm ≤ Ab * Real.log 𝔟) (hC₂ : 0 ≤ C₂) (hC₃ : 0 ≤ C₃) (hB₀ : 0 ≤ B₀) (hAb : 1 ≤ Ab) :
    L ^ (-(2 : ℝ)) + C₂ * (1 + ll) * Real.sqrt (𝔟 ^ (-(dExp / 12))) +
        (L ^ (-(2 : ℝ)) + C₃ * (1 + lm) * Real.sqrt (5 * 𝔟 ^ (-(dExp / 8)))) ≤
      (2 + C₂ * (1 + (B₀ + 1) * Ab) + C₃ * (1 + Ab) * 5) * (1 + Real.log 𝔟) ^ 2 *
        𝔟 ^ (-(dExp / 100)) := by
  have h𝔟0 : 0 < 𝔟 := by linarith
  have hlb : 0 ≤ Real.log 𝔟 := Real.log_nonneg h𝔟
  set P := 1 + Real.log 𝔟 with hP
  have hP1 : 1 ≤ P := by linarith
  have hP2 : P ≤ P ^ 2 := le_self_pow₀ hP1 (by norm_num)
  set x := 𝔟 ^ (-(dExp / 100)) with hx
  have hx0 : 0 ≤ x := Real.rpow_nonneg h𝔟0.le _
  have hL2 : L ^ (-(2 : ℝ)) ≤ x := by
    calc L ^ (-(2 : ℝ)) ≤ 𝔟 ^ (-(2 : ℝ)) := Real.rpow_le_rpow_of_nonpos h𝔟0 hL (by norm_num)
      _ ≤ x := Real.rpow_le_rpow_of_exponent_le h𝔟 (by norm_num [dExp])
  have hs1 : Real.sqrt (𝔟 ^ (-(dExp / 12))) ≤ x := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul h𝔟0.le]
    exact Real.rpow_le_rpow_of_exponent_le h𝔟 (by norm_num [dExp])
  have hs2 : Real.sqrt (5 * 𝔟 ^ (-(dExp / 8))) ≤ 5 * x := by
    rw [Real.sqrt_mul (by norm_num)]
    have h1 : Real.sqrt 5 ≤ 5 := by
      rw [Real.sqrt_le_left (by norm_num)]
      norm_num
    have h2 : Real.sqrt (𝔟 ^ (-(dExp / 8))) ≤ x := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul h𝔟0.le]
      exact Real.rpow_le_rpow_of_exponent_le h𝔟 (by norm_num [dExp])
    exact mul_le_mul h1 h2 (Real.sqrt_nonneg _) (by norm_num)
  have hll' : 1 + ll ≤ (1 + (B₀ + 1) * Ab) * P := by
    have : (B₀ + 1) * Ab * Real.log 𝔟 ≤ (1 + (B₀ + 1) * Ab) * Real.log 𝔟 :=
      mul_le_mul_of_nonneg_right (by linarith) hlb
    have h1 : 1 ≤ 1 + (B₀ + 1) * Ab := by nlinarith
    nlinarith
  have hlm' : 1 + lm ≤ (1 + Ab) * P := by nlinarith
  have hA : C₂ * (1 + ll) * Real.sqrt (𝔟 ^ (-(dExp / 12))) ≤
      C₂ * (1 + (B₀ + 1) * Ab) * P ^ 2 * x := by
    have h1 : (1 + ll) * Real.sqrt (𝔟 ^ (-(dExp / 12))) ≤ ((1 + (B₀ + 1) * Ab) * P ^ 2) * x := by
      refine mul_le_mul ?_ hs1 (Real.sqrt_nonneg _) (by positivity)
      have : 0 ≤ 1 + (B₀ + 1) * Ab := by positivity
      nlinarith
    calc C₂ * (1 + ll) * Real.sqrt (𝔟 ^ (-(dExp / 12)))
        = C₂ * ((1 + ll) * Real.sqrt (𝔟 ^ (-(dExp / 12)))) := by ring
      _ ≤ C₂ * (((1 + (B₀ + 1) * Ab) * P ^ 2) * x) := mul_le_mul_of_nonneg_left h1 hC₂
      _ = _ := by ring
  have hB : C₃ * (1 + lm) * Real.sqrt (5 * 𝔟 ^ (-(dExp / 8))) ≤
      C₃ * (1 + Ab) * 5 * P ^ 2 * x := by
    have h1 : (1 + lm) * Real.sqrt (5 * 𝔟 ^ (-(dExp / 8))) ≤ ((1 + Ab) * P ^ 2) * (5 * x) := by
      refine mul_le_mul ?_ hs2 (Real.sqrt_nonneg _) (by positivity)
      nlinarith
    calc C₃ * (1 + lm) * Real.sqrt (5 * 𝔟 ^ (-(dExp / 8)))
        = C₃ * ((1 + lm) * Real.sqrt (5 * 𝔟 ^ (-(dExp / 8)))) := by ring
      _ ≤ C₃ * (((1 + Ab) * P ^ 2) * (5 * x)) := mul_le_mul_of_nonneg_left h1 hC₃
      _ = _ := by ring
  have hCx : 2 * x ≤ 2 * P ^ 2 * x := by nlinarith
  nlinarith

/-- `⌈C'' log 𝔪⌉ ≤ max(C'', 0)A_b log 𝔟 + 1` for `log 𝔪 ≤ A_b log 𝔟`. -/
private theorem TwSmooth_ceil {C'' lm lb Ab : ℝ} (hlm0 : 0 ≤ lm) (hlm : lm ≤ Ab * lb) :
    (⌈C'' * lm⌉₊ : ℝ) ≤ max C'' 0 * Ab * lb + 1 := by
  have h1 : C'' * lm ≤ max C'' 0 * Ab * lb := by
    calc C'' * lm ≤ max C'' 0 * lm := mul_le_mul_of_nonneg_right (le_max_left _ _) hlm0
      _ ≤ max C'' 0 * (Ab * lb) := mul_le_mul_of_nonneg_left hlm (le_max_right _ _)
      _ = _ := by ring
  have h2 : 0 ≤ max C'' 0 * Ab * lb := by
    have : 0 ≤ max C'' 0 * lm := mul_nonneg (le_max_right _ _) hlm0
    calc (0 : ℝ) ≤ max C'' 0 * lm := this
      _ ≤ max C'' 0 * (Ab * lb) := mul_le_mul_of_nonneg_left hlm (le_max_right _ _)
      _ = _ := by ring
  have h3 : (⌈C'' * lm⌉₊ : ℝ) ≤ ⌈max C'' 0 * Ab * lb⌉₊ := by exact_mod_cast Nat.ceil_mono h1
  have h4 := Nat.ceil_lt_add_one h2
  linarith

/-- The martingale level `τ = 𝔟^{−d/100} + |Λ|L^{−4} ≤ 2𝔟^{−d/100}`, the jump
`3𝔟^{−b_j} + 4t_* ≤ 𝔟^{−d/100}` and the mesh term `6|Λ|²μ ≤ 𝔟^{−d/100}` for
`μ ≤ L^{−A}`, `A ≥ 4`, `6 ≤ 𝔟 ≤ L`, `|Λ| = L`. -/
private theorem TwSmooth_levels {𝔟 L μ A : ℝ} (h𝔟 : 6 ≤ 𝔟) (hL : 𝔟 ≤ L) (hA : 4 ≤ A)
    (hμ : μ ≤ L ^ (-A)) (h7 : 7 * 𝔟 ^ (-bjExp) ≤ 𝔟 ^ (-(dExp / 100))) :
    L * L ^ (-(4 : ℝ)) ≤ 𝔟 ^ (-(dExp / 100)) ∧
      3 * 𝔟 ^ (-bjExp) + 4 * tStar 𝔟 ≤ 𝔟 ^ (-(dExp / 100)) ∧
      6 * L ^ 2 * μ ≤ 𝔟 ^ (-(dExp / 100)) := by
  have h𝔟0 : 0 < 𝔟 := by linarith
  have h𝔟1 : 1 ≤ 𝔟 := by linarith
  have hL0 : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hb1 : 𝔟 ^ (-(1 : ℝ)) ≤ 𝔟 ^ (-(dExp / 100)) :=
    Real.rpow_le_rpow_of_exponent_le h𝔟1 (by norm_num [dExp])
  have hLb : L ^ (-(1 : ℝ)) ≤ 𝔟 ^ (-(1 : ℝ)) := Real.rpow_le_rpow_of_nonpos h𝔟0 hL (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · have e : L * L ^ (-(4 : ℝ)) = L ^ (-(3 : ℝ)) := by
      rw [show (-(3 : ℝ)) = 1 + -(4 : ℝ) by norm_num, Real.rpow_add hL0, Real.rpow_one]
    rw [e]
    have : L ^ (-(3 : ℝ)) ≤ L ^ (-(1 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
    linarith
  · have hT : tStar 𝔟 ≤ 𝔟 ^ (-bjExp) := by
      unfold tStar
      exact Real.rpow_le_rpow_of_exponent_le h𝔟1 (by norm_num [bcExp, kwExp, bjExp])
    linarith
  · have h1 : μ ≤ L ^ (-(4 : ℝ)) :=
      hμ.trans (Real.rpow_le_rpow_of_exponent_le hL1 (by linarith))
    have e : L ^ 2 * L ^ (-(4 : ℝ)) = L ^ (-(2 : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hL0]
      norm_num
    have h2 : 6 * L ^ (-(2 : ℝ)) ≤ L ^ (-(1 : ℝ)) := by
      have e2 : L ^ (-(2 : ℝ)) = L ^ (-(1 : ℝ)) * L ^ (-(1 : ℝ)) := by
        rw [← Real.rpow_add hL0]; norm_num
      have h3 : L ^ (-(1 : ℝ)) ≤ 1 / 6 := by
        rw [Real.rpow_neg_one]
        rw [inv_le_comm₀ hL0 (by norm_num)]
        linarith
      have h4 : 0 ≤ L ^ (-(1 : ℝ)) := Real.rpow_nonneg hL0.le _
      rw [e2]
      nlinarith
    calc 6 * L ^ 2 * μ ≤ 6 * L ^ 2 * L ^ (-(4 : ℝ)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 6 * L ^ (-(2 : ℝ)) := by rw [mul_assoc, e]
      _ ≤ _ := by linarith

/-- A constant and a constant times `log x` are below `x^e` for large `x`. -/
private theorem TwSmooth_big (K e : ℝ) (hK : 0 ≤ K) (he : 0 < e) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ x : ℝ, M ≤ x → K ≤ x ^ e ∧ K * Real.log x ≤ x ^ e := by
  obtain ⟨M, hM1, hM⟩ := smoothWindow_poly K e he
  refine ⟨M, hM1, fun x hx => ?_⟩
  have hl : 0 ≤ Real.log x := Real.log_nonneg (hM1.trans hx)
  have h1 : 1 ≤ (1 + Real.log x) ^ 3 := one_le_pow₀ (by linarith)
  have h2 : Real.log x ≤ (1 + Real.log x) ^ 3 := by
    have : 1 + Real.log x ≤ (1 + Real.log x) ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
    linarith
  have h := hM x hx
  exact ⟨le_trans (le_mul_of_one_le_right hK h1) h,
    le_trans (mul_le_mul_of_nonneg_left h2 hK) h⟩

/-- `x^{−e} ≤ c` once `c⁻¹ ≤ x^e`. -/
private theorem TwSmooth_negpow {x e c : ℝ} (hx : 0 < x) (hc : 0 < c) (h : c⁻¹ ≤ x ^ e) :
    x ^ (-e) ≤ c := by
  rw [Real.rpow_neg hx.le]
  have h0 : 0 < c⁻¹ := inv_pos.2 hc
  calc (x ^ e)⁻¹ ≤ (c⁻¹)⁻¹ := inv_anti₀ h0 h
    _ = c := inv_inv c

/-- The numerical facts of the window in `𝔪` and `𝔟` alone, for `𝔪` large and
`𝔪^{1/A_b} ≤ 𝔟 ≤ 2𝔪`, `d = 10⁻¹⁰`. -/
private theorem TwSmooth_numbers (Ab ϑ Ch C c M : ℝ) (hAb : 1 ≤ Ab) (hϑ : 0 < ϑ)
    (hCh : 0 < Ch) (hC : 0 < C) (hc : 0 < c) :
    ∃ 𝔪₁ : ℝ, 2 ≤ 𝔪₁ ∧ ∀ 𝔪 𝔟 : ℝ, 𝔪₁ ≤ 𝔪 → 𝔪 ^ (1 / Ab) ≤ 𝔟 → 𝔟 ≤ 2 * 𝔪 →
    M ≤ 𝔟 ∧ 6 ≤ 𝔟 ∧ 𝔟 ^ (-ϑ) ≤ 1 / 40 ∧ tStar 𝔟 ≤ 1 / 100 ∧
      7 * 𝔟 ^ (-bjExp) ≤ 𝔟 ^ (-(dExp / 100)) ∧
      dExp / 5000 * Real.log 𝔟 + 1 ≤ dExp * Real.log 𝔟 / 2 ∧
      C * (2 + Ab * Real.log 𝔟) ≤ 𝔟 ^ (dExp / 2) ∧
      5 * 𝔟 ^ (-(dExp / 8)) ≤ 1 ∧
      2 * Ch / Real.sqrt 𝔪 ≤ 𝔟 ^ (-(dExp / 10000)) ∧ 𝔟 ^ (-(dExp / 2)) ≤ min 1 c / 4 ∧
      dExp * Real.log 𝔟 ≤ Real.log 𝔪 ∧ 1 ≤ c ^ 3 * 𝔪 ∧ 4000 / (3 * c) ≤ 𝔪 := by
  have hd : (0 : ℝ) < dExp := by norm_num [dExp]
  have hc0 : 0 < min 1 c := lt_min one_pos hc
  have hAb0 : 0 < Ab := by linarith
  obtain ⟨M₁, hM₁, h₁⟩ := TwSmooth_big 40 ϑ (by norm_num) hϑ
  obtain ⟨M₂, hM₂, h₂⟩ := TwSmooth_big 100 (bcExp - 50 * kwExp) (by norm_num)
    (by norm_num [bcExp, kwExp])
  obtain ⟨M₃, hM₃, h₃⟩ := TwSmooth_big 7 (bjExp - dExp / 100) (by norm_num)
    (by norm_num [bjExp, dExp])
  obtain ⟨M₄, hM₄, h₄⟩ := TwSmooth_big (4 * C + 2 * C * Ab) (dExp / 2) (by positivity)
    (by positivity)
  obtain ⟨M₅, hM₅, h₅⟩ := TwSmooth_big 5 (dExp / 8) (by norm_num) (by positivity)
  obtain ⟨M₆, hM₆, h₆⟩ := TwSmooth_big (4 / min 1 c) (dExp / 2) (by positivity) (by positivity)
  set Mb : ℝ := max (max (max M (max M₁ M₂)) (max M₃ M₄)) (max (max M₅ M₆)
    (max 6 (Real.exp (1 / (dExp / 2 - dExp / 5000))))) with hMb
  have hMb1 : 1 ≤ Mb := le_trans (by norm_num) ((le_max_left _ _).trans (le_max_right _ _) |>.trans
    (le_max_right _ _))
  refine ⟨max (max (Mb ^ Ab) ((2 * Ch) ^ 4)) (max (max (1 / c ^ 3) (4000 / (3 * c))) 2),
    (le_max_right _ _).trans (le_max_right _ _), ?_⟩
  intro 𝔪 𝔟 h𝔪 h𝔟l h𝔟u
  have h𝔪2 : 2 ≤ 𝔪 := ((le_max_right _ _).trans (le_max_right _ _)).trans h𝔪
  have h𝔪0 : 0 < 𝔪 := by linarith
  have hMb𝔟 : Mb ≤ 𝔟 := by
    calc Mb = (Mb ^ Ab) ^ (1 / Ab) := by
          rw [← Real.rpow_mul (by linarith), mul_one_div_cancel hAb0.ne', Real.rpow_one]
      _ ≤ 𝔪 ^ (1 / Ab) := Real.rpow_le_rpow (Real.rpow_nonneg (by linarith) _)
          (((le_max_left _ _).trans (le_max_left _ _)).trans h𝔪) (by positivity)
      _ ≤ 𝔟 := h𝔟l
  have hge : ∀ y, y ≤ Mb → y ≤ 𝔟 := fun y hy => hy.trans hMb𝔟
  have hM𝔟 : M ≤ 𝔟 := hge _ (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _))
  have hM₁𝔟 : M₁ ≤ 𝔟 := hge _ ((le_max_left _ _).trans (((le_max_right _ _).trans
    (le_max_left _ _)).trans (le_max_left _ _)))
  have hM₂𝔟 : M₂ ≤ 𝔟 := hge _ ((le_max_right _ _).trans (((le_max_right _ _).trans
    (le_max_left _ _)).trans (le_max_left _ _)))
  have hM₃𝔟 : M₃ ≤ 𝔟 := hge _ (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _))
  have hM₄𝔟 : M₄ ≤ 𝔟 := hge _ (((le_max_right _ _).trans (le_max_right _ _)).trans
    (le_max_left _ _))
  have hM₅𝔟 : M₅ ≤ 𝔟 := hge _ (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _))
  have hM₆𝔟 : M₆ ≤ 𝔟 := hge _ (((le_max_right _ _).trans (le_max_left _ _)).trans
    (le_max_right _ _))
  have h6𝔟 : 6 ≤ 𝔟 := hge _ (((le_max_left _ _).trans (le_max_right _ _)).trans
    (le_max_right _ _))
  have hexp𝔟 : Real.exp (1 / (dExp / 2 - dExp / 5000)) ≤ 𝔟 := hge _ (((le_max_right _ _).trans
    (le_max_right _ _)).trans (le_max_right _ _))
  have h𝔟0 : 0 < 𝔟 := by linarith
  have h𝔟1 : 1 ≤ 𝔟 := by linarith
  have hl𝔟 : 0 ≤ Real.log 𝔟 := Real.log_nonneg h𝔟1
  have h𝔟sq : 𝔟 ≤ 𝔪 ^ 2 := by nlinarith
  have hlog𝔟 : Real.log 𝔟 ≤ 2 * Real.log 𝔪 := by
    have := Real.log_le_log h𝔟0 h𝔟sq
    rwa [Real.log_pow, Nat.cast_ofNat] at this
  refine ⟨hM𝔟, h6𝔟, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact TwSmooth_negpow h𝔟0 (by norm_num) (by norm_num; exact (h₁ 𝔟 hM₁𝔟).1)
  · unfold tStar
    exact TwSmooth_negpow h𝔟0 (by norm_num) (by norm_num; exact (h₂ 𝔟 hM₂𝔟).1)
  · have h7 := (h₃ 𝔟 hM₃𝔟).1
    have e : 𝔟 ^ (-bjExp) = 𝔟 ^ (-(dExp / 100)) * (𝔟 ^ (bjExp - dExp / 100))⁻¹ := by
      rw [← Real.rpow_neg h𝔟0.le, ← Real.rpow_add h𝔟0]
      ring_nf
    rw [e]
    have hp : 0 < 𝔟 ^ (bjExp - dExp / 100) := Real.rpow_pos_of_pos h𝔟0 _
    have hq : 0 ≤ 𝔟 ^ (-(dExp / 100)) := Real.rpow_nonneg h𝔟0.le _
    calc 7 * (𝔟 ^ (-(dExp / 100)) * (𝔟 ^ (bjExp - dExp / 100))⁻¹)
        = 𝔟 ^ (-(dExp / 100)) * (7 / 𝔟 ^ (bjExp - dExp / 100)) := by ring
      _ ≤ 𝔟 ^ (-(dExp / 100)) * 1 := by
          refine mul_le_mul_of_nonneg_left ?_ hq
          rw [div_le_one hp]
          exact h7
      _ = _ := mul_one _
  · have hlog : 1 / (dExp / 2 - dExp / 5000) ≤ Real.log 𝔟 := by
      rw [← Real.log_exp (1 / (dExp / 2 - dExp / 5000))]
      exact Real.log_le_log (Real.exp_pos _) hexp𝔟
    have hpos : 0 < dExp / 2 - dExp / 5000 := by norm_num [dExp]
    rw [div_le_iff₀ hpos] at hlog
    linarith
  · obtain ⟨h4a, h4b⟩ := h₄ 𝔟 hM₄𝔟
    have h1 : C * Ab * Real.log 𝔟 * 2 ≤ (4 * C + 2 * C * Ab) * Real.log 𝔟 := by
      have : 0 ≤ 4 * C * Real.log 𝔟 := by positivity
      nlinarith
    have h2 : C * 4 ≤ 4 * C + 2 * C * Ab := by
      have : 0 ≤ 2 * C * Ab := by positivity
      linarith
    nlinarith
  · have h1 := (h₅ 𝔟 hM₅𝔟).1
    have hp : 0 < 𝔟 ^ (dExp / 8) := Real.rpow_pos_of_pos h𝔟0 _
    rw [Real.rpow_neg h𝔟0.le, ← div_eq_mul_inv, div_le_one hp]
    exact h1
  · have h1 : 2 * Ch ≤ 𝔪 ^ (1 / 4 : ℝ) := by
      have h4 : (2 * Ch) ^ 4 ≤ 𝔪 := ((le_max_right _ _).trans (le_max_left _ _)).trans h𝔪
      have h5 : (𝔪 ^ (1 / 4 : ℝ)) ^ 4 = 𝔪 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul h𝔪0.le]
        norm_num
      exact (pow_le_pow_iff_left₀ (by positivity) (Real.rpow_nonneg h𝔪0.le _)
        (by norm_num : (4 : ℕ) ≠ 0)).1 (h4.trans_eq h5.symm)
    have h2 : 𝔟 ^ (dExp / 10000) ≤ 𝔪 ^ (1 / 4 : ℝ) := by
      calc 𝔟 ^ (dExp / 10000) ≤ (𝔪 ^ 2) ^ (dExp / 10000) :=
            Real.rpow_le_rpow h𝔟0.le h𝔟sq (by positivity)
        _ = 𝔪 ^ (2 * (dExp / 10000)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul h𝔪0.le]
            norm_num
        _ ≤ 𝔪 ^ (1 / 4 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num [dExp])
    have hp : 0 < 𝔟 ^ (dExp / 10000) := Real.rpow_pos_of_pos h𝔟0 _
    have hsq : 0 < Real.sqrt 𝔪 := Real.sqrt_pos.2 h𝔪0
    have h3 : 𝔪 ^ (1 / 4 : ℝ) * 𝔪 ^ (1 / 4 : ℝ) = Real.sqrt 𝔪 := by
      rw [← Real.rpow_add h𝔪0, Real.sqrt_eq_rpow]
      norm_num
    rw [Real.rpow_neg h𝔟0.le, div_le_iff₀ hsq, ← div_eq_inv_mul, le_div_iff₀ hp, ← h3]
    exact mul_le_mul h1 h2 hp.le (Real.rpow_nonneg h𝔪0.le _)
  · exact TwSmooth_negpow h𝔟0 (by positivity) (by rw [inv_div]; exact (h₆ 𝔟 hM₆𝔟).1)
  · have : dExp * 2 ≤ 1 := by norm_num [dExp]
    nlinarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ 𝔪)]
  · have h1 : 1 / c ^ 3 ≤ 𝔪 :=
      (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans h𝔪
    rw [div_le_iff₀ (pow_pos hc 3)] at h1
    linarith
  · exact (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans h𝔪

/-! ### The line -/

set_option maxHeartbeats 1000000 in
-- the window estimate is instantiated with all the facts of the runs
/-- §20 [tw:sec]: the smoothing line at the transition frame. -/
theorem twLines_smooth (κ c C ϑ₁ : ℝ) (CspF : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℕ → ℝ)
    (hκ : 0 < κ ∧ κ < 4) (hc : 0 < c) (hC : 0 < C) (hϑ₁ : 0 < ϑ₁) :
    TwSmLine κ c C ϑ₁ CspF := by
  obtain ⟨Ch, C'', hCh, -, hheat⟩ := tsSmoothHeat_heat c 32 hc (by norm_num)
  refine ⟨16 * Ch, by positivity, fun t2 ht2 hCP Ab hAb t4 _ Mo B₀ DS aρ CF Cc h5 t6 ht6 => ?_⟩
  obtain ⟨hB₀, hDS, haρ, -, -⟩ := h5
  refine ⟨0, fun L₀ hL₀ Cs jmax _ _ => ⟨1, 1, one_pos, one_pos, fun C' ϑ h8 => ?_⟩⟩
  obtain ⟨-, -, -, hϑ, -⟩ := h8
  intro t8
  have ht8C : t8.C = C' := rfl
  have hL₀1 : 1 ≤ L₀ := by
    have h16 : (1 : ℝ) ≤ Real.log 16 := by
      rw [Real.le_log_iff_exp_le (by norm_num)]
      linarith [Real.exp_one_lt_d9]
    have := ht6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    linarith
  have hB₀0 : 0 ≤ B₀ := by linarith
  have hCL : (7 : ℝ) ≤ B₀ + 1 := by linarith
  obtain ⟨Ag₀, 𝔪t, htst⟩ := TwSmoothTests_steps κ c C Ab ϑ B₀ DS aρ L₀ hc hC hAb hϑ hB₀0
    hDS.le haρ (by linarith)
  obtain ⟨𝔪e, henv⟩ := TwSmoothNode_env κ c C Ab ϑ hc hC hAb hϑ
  obtain ⟨C₁, A₁, hC₁, hA₁, hstw⟩ := TwSmoothNode_stageStep
  obtain ⟨C₂, hC₂, hstw2⟩ := hstw Ab B₀ (by linarith) hB₀0
  obtain ⟨C₁', A₁', C₃, 𝔪c, hC₁', hA₁', hC₃, hclw⟩ :=
    TwSmooth_cleanStep c C (B₀ + 1) aρ hc hC hCL haρ
  obtain ⟨_, _, 𝔪n, -, -, -, hncap⟩ := tsEvent_node_caps c C (B₀ + 1) aρ hc hC hCL haρ
  obtain ⟨Mf, -, hfin⟩ := smoothWindow_final
    (2 + C₂ * (1 + (B₀ + 1) * Ab) + C₃ * (1 + Ab) * 5) (max C'' 0 * Ab)
    (by have : 0 ≤ (B₀ + 1) * Ab := by positivity
        positivity)
    (mul_nonneg (le_max_right _ _) (by linarith))
  obtain ⟨𝔪u, -, hnum⟩ := TwSmooth_numbers Ab ϑ Ch C c Mf hAb hϑ hCh hC hc
  obtain ⟨M45, -, h45⟩ := tsEvent_small (1 / 20) (by norm_num)
  have hK1 := TwSmoothNode_one_le_K hc
  have hK0 : 0 < TwSmoothNode_K c := lt_of_lt_of_le one_pos hK1
  set Kside : ℝ := 8000 / 3 * TwSmoothNode_K c ^ 18 + 2 * C₁ * TwSmoothNode_K c ^ A₁ + 2 * C₁' +
    3000 with hKside
  refine ⟨max Ag₀ (4 * (max A₁ A₁' + aρ + 40)),
    max (max (max 𝔪t 𝔪e) (max 𝔪c 𝔪n)) (max (max 𝔪u M45) (max (Real.exp 1) Kside)), ?_⟩
  intro 𝔪 𝔟 h𝔪 l _ E m n Ωs _ P _ g N k hF Fam _
  dsimp only
  have h𝔪t : 𝔪t ≤ 𝔪 :=
    (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans h𝔪
  have h𝔪e : 𝔪e ≤ 𝔪 :=
    (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans h𝔪
  have h𝔪c : 𝔪c ≤ 𝔪 :=
    (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans h𝔪
  have h𝔪n : 𝔪n ≤ 𝔪 :=
    (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans h𝔪
  have h𝔪u : 𝔪u ≤ 𝔪 :=
    (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans h𝔪
  have h𝔪45 : M45 ≤ 𝔪 :=
    (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans h𝔪
  have h𝔪exp : Real.exp 1 ≤ 𝔪 :=
    (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans h𝔪
  have h𝔪K : Kside ≤ 𝔪 :=
    (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans h𝔪
  set s₀ : ℝ := dExp * Real.log 𝔟 with hs₀
  refine ⟨TwSmoothTests_set E 𝔪 𝔟 aρ t2.CP C' (𝔟 ^ (-ϑ)) (twBflat t2.Bs 𝔪 𝔟 s₀) m g k,
    htst _ 𝔪 𝔟 (le_max_left _ _) h𝔪t l E m n Ωs P g N k hF _ _ _ _, fun ℰ hℰ => ?_⟩
  have hEnv := henv B₀ L₀ _ 𝔪 𝔟 l E m n g N k h𝔪e hF
  obtain ⟨h𝔟0, h𝔟2, h𝔪𝔟, hev, hl32, hlB, hwin, hm, hfree, hmeshg, hdiv⟩ := hF
  have hs : ∀ j ω, (ℰ j ω).IsSymm := hℰ.1.1
  have hdiv' := hdiv
  obtain ⟨hk, hkN, hs0, hsN, -⟩ := hdiv
  have h𝔪2 : 2 ≤ 𝔪 := hEnv.h𝔪
  have h𝔪0 : 0 < 𝔪 := by linarith
  have h𝔪1 : 1 ≤ 𝔪 := by linarith
  have hY0 : 0 < m.im := hc.trans_le hEnv.hcY
  have hE4 : |E| ≤ 4 := hwin.2.trans (by linarith [hκ.1])
  obtain ⟨hroot𝔪, haux, -⟩ := hfree.2 𝔪 (TwUnitFrame_cube_root_le h𝔪1) le_rfl m hm
  have hfr : TsNodeFrame l 𝔪 𝔪 E m c C :=
    ⟨TwUnitFrame_cube_root_le h𝔪1, le_rfl, hE4, hm, hroot𝔪, haux⟩
  have h𝔪b : 𝔪 ^ (1 / Ab) ≤ 𝔟 := by
    calc 𝔪 ^ (1 / Ab) ≤ (𝔟 ^ Ab) ^ (1 / Ab) :=
          Real.rpow_le_rpow h𝔪0.le h𝔪𝔟 (by positivity)
      _ = 𝔟 := by
          rw [← Real.rpow_mul h𝔟0.le, mul_one_div_cancel (by linarith : Ab ≠ 0), Real.rpow_one]
  obtain ⟨hM𝔟, h6𝔟, hϑ40, hT, h7ξ, hw, hYC, h5𝔟, hChm', hQd, hs₀m, hc𝔪, hc4⟩ :=
    hnum 𝔪 𝔟 h𝔪u h𝔪b h𝔟2
  have h𝔟1 : 1 ≤ 𝔟 := by linarith
  have hlogm0 : 0 ≤ Real.log 𝔪 := Real.log_nonneg h𝔪1
  have hlogb0 : 0 ≤ Real.log 𝔟 := Real.log_nonneg h𝔟1
  have hlog𝔪 : Real.log 𝔪 ≤ Ab * Real.log 𝔟 := by
    have := Real.log_le_log h𝔪0 h𝔪𝔟
    rwa [Real.log_rpow h𝔟0] at this
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne l)
  have hlogl0 : 0 ≤ Real.log l := Real.log_nonneg hl1
  have hlogl : Real.log l ≤ (B₀ + 1) * Ab * Real.log 𝔟 := by
    have h1 := Real.log_le_log (by linarith) hlB
    rw [Real.log_rpow h𝔪0] at h1
    calc Real.log l ≤ (B₀ + 1) * Real.log 𝔪 := h1
      _ ≤ (B₀ + 1) * (Ab * Real.log 𝔟) := mul_le_mul_of_nonneg_left hlog𝔪 (by linarith)
      _ = _ := by ring
  -- the side
  have hL1 : 1 ≤ (l : ℝ) ^ 2 := one_le_pow₀ hl1
  have h𝔪l : 𝔪 ≤ (l : ℝ) := (le_self_pow₀ h𝔪1 (by norm_num : 32 ≠ 0)).trans hl32
  have h𝔪L : 𝔪 ≤ (l : ℝ) ^ 2 := h𝔪l.trans (le_self_pow₀ hl1 (by norm_num))
  have hKL : Kside ≤ (l : ℝ) ^ 2 := h𝔪K.trans h𝔪L
  have hKA : 0 ≤ 2 * C₁ * TwSmoothNode_K c ^ A₁ := by
    have := Real.rpow_nonneg hK0.le A₁
    have : (0 : ℝ) ≤ 2 * C₁ := by linarith only [hC₁]
    positivity
  have hK18 : 0 ≤ 8000 / 3 * TwSmoothNode_K c ^ 18 := by positivity
  have hKs1 : 8000 / 3 * TwSmoothNode_K c ^ 18 < (l : ℝ) ^ 2 := by
    linarith only [hKL, hKside, hKA, hC₁']
  have hKs2 : 2 * C₁ * TwSmoothNode_K c ^ A₁ < (l : ℝ) ^ 2 := by
    linarith only [hKL, hKside, hK18, hC₁']
  have hKc1 : 8000 / 3 < (l : ℝ) ^ 2 := by linarith only [hKL, hKside, hKA, hK18, hC₁']
  have hKc2 : 2 * C₁' < (l : ℝ) ^ 2 := by linarith only [hKL, hKside, hKA, hK18]
  -- the mesh
  have hAg : 4 * (A₁ + aρ + 40) ≤ max Ag₀ (4 * (max A₁ A₁' + aρ + 40)) := by
    refine le_trans ?_ (le_max_right _ _)
    have := le_max_left A₁ A₁'; linarith
  have hAg' : 4 * (A₁' + aρ + 40) ≤ max Ag₀ (4 * (max A₁ A₁' + aρ + 40)) := by
    refine le_trans ?_ (le_max_right _ _)
    have := le_max_right A₁ A₁'; linarith
  have hmeshS : g.mesh ≤ ((l : ℝ) ^ 2) ^ (-(4 * (A₁ + aρ + 40))) :=
    hmeshg.trans (Real.rpow_le_rpow_of_exponent_le hL1 (by linarith))
  have hmeshC : (truncNodes g (k 0)).mesh ≤ ((l : ℝ) ^ 2) ^ (-(4 * (A₁' + aρ + 40))) := by
    have hnn : 0 ≤ g.mesh :=
      Real.iSup_nonneg fun k => sub_nonneg.2 (g.strictMono (Fin.castSucc_lt_succ (i := k))).le
    have htm : (truncNodes g (k 0)).mesh ≤ g.mesh := by
      rcases isEmpty_or_nonempty (Fin (min (k 0) n)) with hK | hK
      · rw [GridNodes.mesh, Real.iSup_of_isEmpty]
        exact hnn
      · refine ciSup_le fun i => ?_
        exact le_ciSup (f := fun i : Fin n => g.time i.succ - g.time i.castSucc)
          (Set.finite_range _).bddAbove (Fin.castLE (Nat.min_le_right (k 0) n) i)
    exact htm.trans (hmeshg.trans (Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)))
  have hAg0 : 4 ≤ max Ag₀ (4 * (max A₁ A₁' + aρ + 40)) := by
    refine le_trans ?_ (le_max_right _ _)
    have := le_max_left A₁ A₁'; linarith
  have hmesh1 : g.mesh ≤ 1 :=
    hmeshg.trans (Real.rpow_le_one_of_one_le_of_nonpos hL1 (by linarith))
  -- the clean grid
  have hk0n : k 0 ≤ n := (hk.monotone (Nat.zero_le N)).trans hkN
  have hmin : min (k 0) n = k 0 := min_eq_left hk0n
  have htt : ∀ i ≤ k 0, gridTime (truncNodes g (k 0)) i = gridTime g i := fun i hi =>
    trunc_time g (k 0) i (by rw [hmin]; exact hi)
  have hlastC : (truncNodes g (k 0)).time (Fin.last (min (k 0) n)) ≤ Real.log 𝔪 := by
    have e : (truncNodes g (k 0)).time (Fin.last (min (k 0) n)) =
        gridTime (truncNodes g (k 0)) (min (k 0) n) := by
      simp only [gridTime]
      congr 1
      ext
      simp
    rw [e, trunc_time g (k 0) _ le_rfl, hmin, hs0]
    exact hs₀m
  have hρ := TwSmoothNode_rho (l := l) hc haρ hKs1
  have hρ32 : ((l : ℝ) ^ 2) ^ (-aρ) ≤ 𝔪⁻¹ := by
    have h1 : ((l : ℝ) ^ 2) ^ (-aρ) ≤ ((l : ℝ) ^ 2) ^ (-(1 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
    rw [Real.rpow_neg_one] at h1
    exact h1.trans (inv_anti₀ h𝔪0 h𝔪L)
  have hρY : ((l : ℝ) ^ 2) ^ (-aρ) / 2 / m.im ≤ 3 / 8000 := by
    have h1 : 𝔪⁻¹ ≤ 3 * c / 4000 := by
      rw [inv_le_comm₀ h𝔪0 (by positivity), inv_div]
      exact hc4
    have h2 := hρ32.trans h1
    have h3 := hEnv.hcY
    rw [div_le_iff₀ hY0]
    linarith
  -- the start event and the tests
  intro ω j hj hω htests hjoin
  have hω' : truncSpace (k 0) ω ∈
      TsGood (l := l) (Ωs := truncΩ Ωs (k 0)) E 𝔪 𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) t2.Ca ϑ₁ t6.aS
          t6.bS (CspF (B₀ + 1) DS Ab aρ t6.aS t6.bS CF t8.jmax) t8.jmax m (truncNodes g (k 0))
          ↑Fam ∩
        tsCleanTests (l := l) (Ωs := truncΩ Ωs (k 0)) E 𝔪 𝔟 c (((l : ℝ) ^ 2) ^ (-aρ)) t8.jmax m
          (truncNodes g (k 0)) := hω
  obtain ⟨⟨-, hflow, -, hLPg, -⟩, hdrawC, hchiC⟩ := hω'
  have hcN : ∀ i ≤ k 0, TwSmooth_CleanFacts E 𝔪 c (((l : ℝ) ^ 2) ^ (-aρ)) m
      (truncNodes g (k 0)) (truncSpace (k 0) ω) i := by
    intro i hi
    obtain ⟨hsome, hfl⟩ := hflow i (by rw [hmin]; exact hi)
    obtain ⟨ν, hν⟩ := Option.isSome_iff_exists.mp hsome
    have hroot := typicalImproveSteps_rootPath_root E (1 / 𝔪) (((l : ℝ) ^ 2) ^ (-aρ)) m
      (truncNodes g (k 0)) (truncSpace (k 0) ω) i hν
    have hνd : (rootPath E (1 / 𝔪) (((l : ℝ) ^ 2) ^ (-aρ)) m (truncNodes g (k 0))
        (truncSpace (k 0) ω) i).getD 0 = ν := by rw [hν]; rfl
    rw [← hνd] at hroot
    have hti : gridTime (truncNodes g (k 0)) i ≤ Real.log 𝔪 := by
      rw [htt i hi]
      exact (stb_time_mono g hi).trans (hs0.trans_le hs₀m)
    have hbI : ∀ (dk : ℕ → RespData l), 0 ≤ bSum (truncNodes g (k 0)) dk i := fun dk =>
      Finset.sum_nonneg fun k' _ => mul_nonneg
        (sub_nonneg.2 (stb_time_mono _ (Nat.le_succ k'))) (tsEvent_bQty_nonneg _)
    have hmarg := (hncap 𝔪 h𝔪n 𝔟 l hev ((pow_le_pow_right₀ h𝔪1 (by norm_num)).trans hl32) hlB E m
      hE4 hm hfree
      (gridX (truncNodes g (k 0)) (1 / 𝔪) i (truncSpace (k 0) ω), gridTime (truncNodes g (k 0)) i)
      ((rootPath E (1 / 𝔪) (((l : ℝ) ^ 2) ^ (-aρ)) m (truncNodes g (k 0))
        (truncSpace (k 0) ω) i).getD 0) t2.Ca _ (stb_time_nonneg (truncNodes g (k 0)) i) hti
      (hbI _) hroot hfl).1
    exact TwSmooth_cleanNode h𝔪1 hc hY0 hm haux ⟨hsome, hmarg⟩ hfl (hbI _)
      (h45 𝔪 h𝔪45 0.45 (by norm_num))
  have hLP : ∀ a b, a ≤ b → b ≤ k 0 → dExp * Real.log 𝔟 / 2 ≤ gridTime (truncNodes g (k 0)) a →
      LatePrimTests E (1 / 𝔪) (((l : ℝ) ^ 2) ^ (-aρ)) (𝔟 ^ (-(dExp / 100))) m
        (truncNodes g (k 0)) (truncSpace (k 0) ω) a b := by
    intro a b hab hb hsa
    exact hLPg a b hab (by rw [hmin]; exact hb) hsa
  have hroot0 : (rootPath E (1 / 𝔪) (((l : ℝ) ^ 2) ^ (-aρ)) m g ω (k 0)).isSome := by
    have h := (hflow (k 0) (by rw [hmin])).1
    rwa [trunc_root E (1 / 𝔪) _ m g (k 0) ω (k 0) (by rw [hmin])] at h
  have hτ4 : (Fintype.card (Site l) : ℝ) = (l : ℝ) ^ 2 := typicalImproveSteps_card
  have hmesh0 : 0 ≤ g.mesh :=
    Real.iSup_nonneg fun k => sub_nonneg.2 (g.strictMono (Fin.castSucc_lt_succ (i := k))).le
  obtain ⟨he2, he2'⟩ := TwSmooth_expRpow h𝔟0
  -- the heat bound
  have hChm : Ch / Real.sqrt 𝔪 ≤
      Real.sqrt (Real.exp (-(dExp / 5000 * Real.log 𝔟 + 1))) := by
    have he : Real.exp (-(dExp / 5000 * Real.log 𝔟 + 1)) =
        Real.exp (-1) * (𝔟 ^ (-(dExp / 10000))) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul h𝔟0.le, Real.rpow_def_of_pos h𝔟0,
        ← Real.exp_add]
      congr 1
      push_cast
      ring
    have he1 : (1 : ℝ) / 4 ≤ Real.exp (-1) := by
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
    have hsq : 0 < Real.sqrt 𝔪 := Real.sqrt_pos.2 h𝔪0
    rw [he, Real.le_sqrt (by positivity) (by positivity)]
    have h1 : Ch / Real.sqrt 𝔪 ≤ 𝔟 ^ (-(dExp / 10000)) / 2 := by
      have : 2 * Ch / Real.sqrt 𝔪 = 2 * (Ch / Real.sqrt 𝔪) := by ring
      linarith only [this, hChm']
    have h2 : 0 ≤ Ch / Real.sqrt 𝔪 := by positivity
    have h3 : (Ch / Real.sqrt 𝔪) ^ 2 ≤ (𝔟 ^ (-(dExp / 10000)) / 2) ^ 2 := pow_le_pow_left₀ h2 h1 2
    have h4 : 0 ≤ (𝔟 ^ (-(dExp / 10000))) ^ 2 := sq_nonneg _
    have h5 : (𝔟 ^ (-(dExp / 10000)) / 2) ^ 2 = 1 / 4 * (𝔟 ^ (-(dExp / 10000))) ^ 2 := by ring
    have h6 := mul_le_mul_of_nonneg_right he1 h4
    linarith only [h3, h5, h6]
  have h6L : 𝔟 ≤ (l : ℝ) ^ 2 := by
    have h1 : 𝔟 ≤ 𝔪 ^ 2 := by nlinarith
    exact h1.trans (pow_le_pow_left₀ h𝔪0.le h𝔪l 2)
  obtain ⟨hlv1, hlv2, hlv3⟩ := TwSmooth_levels h6𝔟 h6L hAg0 hmeshg h7ξ
  have hε99 : 𝔪 ^ (-(0.99 : ℝ)) ≤ 5 * 𝔟 ^ (-(dExp / 8)) := by
    have h1 : 𝔟 ^ (dExp / 8) ≤ 2 * 𝔪 ^ (dExp / 8) := by
      refine (Real.rpow_le_rpow h𝔟0.le h𝔟2 (by norm_num [dExp])).trans ?_
      rw [Real.mul_rpow (by norm_num) h𝔪0.le]
      refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg h𝔪0.le _)
      exact (Real.rpow_le_rpow_of_exponent_le one_le_two
        (by norm_num [dExp] : dExp / 8 ≤ 1)).trans (Real.rpow_one 2).le
    have h2 : 𝔪 ^ (-(0.99 : ℝ)) * 𝔪 ^ (dExp / 8) ≤ 1 := by
      rw [← Real.rpow_add h𝔪0]
      exact Real.rpow_le_one_of_one_le_of_nonpos h𝔪1 (by norm_num [dExp])
    have hp : 0 < 𝔟 ^ (dExp / 8) := Real.rpow_pos_of_pos h𝔟0 _
    rw [Real.rpow_neg h𝔟0.le, ← div_eq_mul_inv, le_div_iff₀ hp]
    have h3 := mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg h𝔪0.le (-(0.99 : ℝ)))
    nlinarith only [h3, h2]
  have hkey : ∀ (sI I : ℕ), sI ≤ j + 1 → k sI ≤ I → I ≤ k (sI + 1) →
      (sI = j + 1 → I = k sI) → (∀ i', k 0 ≤ i' → i' < I →
        TwSmoothNode_Ord E 𝔪 𝔟 t2.CP C' (𝔟 ^ (-ϑ)) (twBflat t2.Bs 𝔪 𝔟 s₀) m
          (stageDataE E 𝔪 𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) m g ℰ k ω i') (gridTime g i')) →
      SmoothLine (stageRunDataE E 𝔪 𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) m g ℰ k ω sI I) 𝔟 t2.CP :=
    fun sI I h1 h2 h3 h4 hO =>
      TwSmooth_target (κs := ((l : ℝ) ^ 2) ^ (-(2 : ℝ)) + C₂ * (1 + Real.log l) *
          Real.sqrt (𝔟 ^ (-(dExp / 12))))
        (κc := ((l : ℝ) ^ 2) ^ (-(2 : ℝ)) + C₃ * (1 + Real.log 𝔪) *
          Real.sqrt (5 * 𝔟 ^ (-(dExp / 8))))
        (g' := truncNodes g (k 0)) (ω' := truncSpace (k 0) ω) (Ch := Ch) (C'' := C'')
        hEnv hs hdiv' hL₀1 hmesh1 hl32 hc𝔪 (by linarith) hT hw
        (by
          rw [he2']
          have h1 : m.im ≤ C * heightFn 𝔪 E := hroot𝔪.2.2.1
          have h2 := TwUnitFrame_heightFn_le E h𝔪1
          exact h1.trans ((mul_le_mul_of_nonneg_left (by linarith) hC.le).trans hYC))
        (by
          rw [he2, div_le_iff₀ (lt_min one_pos hc)]
          linarith)
        hρ.1 hρ.2 hρY (hmin.ge) htt
        (TwSmooth_pre0 E 𝔪 𝔟 _ m g ℰ k ω hk0n) hroot0 hcN hLP
        (fun O hOb a b hab hb hsa a' b' =>
          hchiC O (by rcases hOb with rfl | rfl <;> simp [tsCleanObs]) a b hab
            (by rw [hmin]; exact hb) hsa a' b')
        (fun i X hi hX =>
          hclw 𝔪 h𝔪c l hev ((pow_le_pow_right₀ h𝔪1 (by norm_num)).trans hl32) hlB E m hfr hKc1
            hKc2 (min (k 0) n) (truncΩ Ωs (k 0)) (truncNodes g (k 0)) hlastC hmeshC
            (truncSpace (k 0) ω) i _ (by rw [hmin]; exact hi) (hcN i hi.le).good
            (hdrawC i (by rw [hmin]; exact hi)) ((hcN i hi.le).hJ.trans hε99) h5𝔟 X hX)
        (fun q i O h1 h2 h3 h4 h5 h6 h7 hOb =>
          hstw2 l E 𝔪 𝔟 c C (𝔟 ^ (-ϑ)) t2.CP C' aρ (twBflat t2.Bs 𝔪 𝔟 s₀) m g ℰ k ω q i O
            hEnv haρ hKs1 hKs2 hmeshS hs hk h1 h2 h3 h4 h5 h6 h7 hOb)
        (fun i hi hd => (smoothWindow_steps g ω h𝔪1 hL1 hK0 (by linarith) hA₁ haρ hKs1 hKs2
          hmeshS i hi hd).1)
        (fun r d h1 h2 h3 h4 h5 h6 h7 h8 h9 =>
          (hheat C 𝔪 h𝔪exp l E m hm hfree.1 r d h1 h2 h3 h4 h5 h6 h7 h8 h9).2)
        hCh hChm hCP (by
          have := Real.sqrt_nonneg (𝔟 ^ (-(dExp / 12)))
          have := Real.rpow_nonneg (sq_nonneg (l : ℝ)) (-(2 : ℝ))
          positivity)
        (by
          have := Real.sqrt_nonneg (5 * 𝔟 ^ (-(dExp / 8)))
          have := Real.rpow_nonneg (sq_nonneg (l : ℝ)) (-(2 : ℝ))
          positivity)
        (fun t ht1 ht2 => by
          have hτ : 𝔟 ^ (-(dExp / 100)) + (Fintype.card (Site l) : ℝ) *
              ((l : ℝ) ^ 2) ^ (-(4 : ℝ)) ≤ 2 * 𝔟 ^ (-(dExp / 100)) := by
            rw [hτ4]; linarith
          have hκ' := TwSmooth_kappa (C₂ := C₂) (C₃ := C₃) h𝔟1 h6L hlogl0 hlogl hlogm0 hlog𝔪
            hC₂.le hC₃.le hB₀0 hAb
          have hμ : 6 * (Fintype.card (Site l) : ℝ) ^ 2 * g.mesh ≤ 𝔟 ^ (-(dExp / 100)) := by
            rw [hτ4]; exact hlv3
          exact hfin 𝔟 hM𝔟 t _ _ _ _ _ ht1 ht2 (by positivity) hτ
            (by
              have := Real.sqrt_nonneg (𝔟 ^ (-(dExp / 12)))
              have := Real.sqrt_nonneg (5 * 𝔟 ^ (-(dExp / 8)))
              have := Real.rpow_nonneg (sq_nonneg (l : ℝ)) (-(2 : ℝ))
              positivity) hκ'
            (by have := Real.rpow_nonneg h𝔟0.le (-bjExp)
                have := Real.rpow_nonneg h𝔟0.le (-(bcExp - 50 * kwExp))
                unfold tStar; positivity) hlv2
            (by positivity) hμ (by positivity) (TwSmooth_ceil hlogm0 hlog𝔪))
        htests (fun j' h => ⟨(hjoin j' h).1.1, jumpActive'_jumpActive (hjoin j' h).1.2.1⟩)
        hj h1 h2 h3 h4 hO
  refine ⟨fun i hi0 hij hOrd' _ => ?_, fun j' hj'1 hj'j hOrd' _ => ?_⟩
  · obtain ⟨h1, h2⟩ := TwSmooth_lastJoin_mem hk hi0
    have h := hkey (lastJoin k i) i (TwSmooth_lastJoin_le hk hi0 hij) h1 h2.le
      (fun hq => by rw [hq] at h1 ⊢; omega)
      (fun i' hi'0 hi' => ((ordinary_split _ _ _ _ _ _ _ _ _ _ _ _).1 (hOrd' i' hi'0 hi').1).1)
    rwa [stageRunDataE_eq_data E 𝔪 𝔟 _ m g ℰ k hk ω _ i h1 h2] at h
  · obtain ⟨j'', rfl⟩ : ∃ j'', j' = j'' + 1 := ⟨j' - 1, by omega⟩
    have h := hkey j'' (k (j'' + 1)) (by omega) (hk.monotone (Nat.le_succ _)) le_rfl
      (fun h => by omega)
      (fun i' hi'0 hi' => ((ordinary_split _ _ _ _ _ _ _ _ _ _ _ _).1 (hOrd' i' hi'0 hi').1).1)
    rwa [stageRunDataE_eq_pre] at h

end Anderson2D.PathWarm
