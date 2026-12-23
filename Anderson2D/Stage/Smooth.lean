module

public import Anderson2D.Stage.Scalar
public import Anderson2D.Stage.ProcessE
public import Anderson2D.Stage.StartClean
public import Anderson2D.Stage.SmoothWindow

/-!
# The smoothing step of a stage

The last line of (14.2) [wa:ordinary] at every node of a stage and at the incoming state of
the next join, with causal smoothing tests, on the start event with the clean tests.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Warm Anderson2D.CommonJump

noncomputable section

namespace Anderson2D.Stage

variable {l : ℕ} [NeZero l]

/-- The last join of a node of stage `j` is `j`. -/
private theorem smooth_lastJoin {k : ℕ → ℕ} (hk : StrictMono k) {j i : ℕ} (hi : k j ≤ i)
    (hi' : i < k (j + 1)) : lastJoin k i = j := by
  unfold lastJoin
  rw [Nat.findGreatest_eq_iff]
  refine ⟨(hk.le_apply).trans hi, fun _ => hi, fun j' hj' _ h => ?_⟩
  exact absurd (hi'.trans_le ((hk.monotone (Nat.succ_le_of_lt hj')).trans h)) (lt_irrefl _)

/-- A node `i ≥ k₀` lies in the stage of its last join. -/
private theorem smooth_lastJoin_mem {k : ℕ → ℕ} (hk : StrictMono k) {i : ℕ} (hi : k 0 ≤ i) :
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
private theorem smooth_lastJoin_le {k : ℕ → ℕ} (hk : StrictMono k) {i j : ℕ} (hi0 : k 0 ≤ i)
    (hi : i ≤ k (j + 1)) : lastJoin k i ≤ j + 1 := by
  have h := (smooth_lastJoin_mem hk hi0).1
  by_contra h'
  push Not at h'
  have := hk h'
  omega

/-- The first node of a window of length `w`: for a monotone time with `s₀ = 0`, steps at most
`1` and `w ≤ s_I`, the last node `r` with `s_r ≤ s_I − w` has `w ≤ s_I − s_r ≤ w + 1`. -/
private theorem smooth_pickR (s : ℕ → ℝ) (h0 : s 0 = 0) (hμ : ∀ i, s (i + 1) - s i ≤ 1)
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

omit [NeZero l] in
/-- The mesh of `g|k₀` is at most the mesh of `g`. -/
private theorem smooth_truncMesh {n : ℕ} (g : GridNodes n) (k₀ : ℕ) :
    (truncNodes g k₀).mesh ≤ g.mesh := by
  have hnn : 0 ≤ g.mesh :=
    Real.iSup_nonneg fun k => sub_nonneg.2 (g.strictMono (Fin.castSucc_lt_succ (i := k))).le
  rcases isEmpty_or_nonempty (Fin (min k₀ n)) with hK | hK
  · rw [GridNodes.mesh, Real.iSup_of_isEmpty]
    exact hnn
  · refine ciSup_le fun k => ?_
    exact le_ciSup (f := fun k : Fin n => g.time k.succ - g.time k.castSucc)
      (Set.finite_range _).bddAbove (Fin.castLE (Nat.min_le_right k₀ n) k)

omit [NeZero l] in
/-- The last time of `g|k₀` is `s_{k₀}` for `k₀ ≤ n`. -/
private theorem smooth_truncLast {n : ℕ} (g : GridNodes n) {k₀ : ℕ} (hk : k₀ ≤ n) :
    (truncNodes g k₀).time (Fin.last (min k₀ n)) = gridTime g k₀ := by
  have e : (truncNodes g k₀).time (Fin.last (min k₀ n)) =
      gridTime (truncNodes g k₀) (min k₀ n) := by
    simp only [gridTime]
    congr 1
    ext
    simp
  rw [e, trunc_time g k₀ _ le_rfl, min_eq_left hk]

section Frame

variable {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The incoming state of the first join is the data of §13 at `k₀` on `g|k₀`. -/
private theorem smooth_pre0 (E 𝔪 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n)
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
private theorem smooth_massRun (E 𝔪 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n)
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
private theorem smooth_preRoot (E 𝔪 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n)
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

open scoped Matrix.Norms.L2Operator in
/-- A step followed by a jump: the step bound of `X` to the incoming state `P` plus the jump
`‖X(W') − X(P)‖`. -/
private theorem smooth_jumpStep (A P W' I : Matrix (Site l) (Site l) ℂ) (Δs : ℝ) {a b : ℝ}
    (h1 : ‖P - A - (Δs : ℂ) • (-A + A * A) - I‖ ≤ a) (h2 : ‖W' - P‖ ≤ b) :
    ‖W' - A - (Δs : ℂ) • (-A + A * A) - I‖ ≤ a + b := by
  have e : W' - A - (Δs : ℂ) • (-A + A * A) - I =
      (P - A - (Δs : ℂ) • (-A + A * A) - I) + (W' - P) := by abel
  rw [e]
  exact (norm_add_le _ _).trans (add_le_add h1 h2)


/-- The index of the run at the node after `i`: `q` or `q + 1`, the latter only at the join
`k_{q+1}`. -/
private theorem smooth_sigNext {k : ℕ → ℕ} (hk : StrictMono k) {sI I i : ℕ} (hlo : k sI ≤ I)
    (hhi : I ≤ k (sI + 1)) (hi0 : k 0 ≤ i) (hiI : i < I) :
    (if i + 1 < I then lastJoin k (i + 1) else sI) = lastJoin k i ∨
      ((if i + 1 < I then lastJoin k (i + 1) else sI) = lastJoin k i + 1 ∧
        i + 1 = k (lastJoin k i + 1)) := by
  obtain ⟨h1, h2⟩ := smooth_lastJoin_mem hk hi0
  set q := lastJoin k i with hq
  have hk2 : k (q + 1) < k (q + 1 + 1) := hk (by omega)
  have hk3 : k (q + 1 + 1) = k (q + 2) := rfl
  split_ifs with hI
  · rcases (show i + 1 ≤ k (q + 1) by omega).lt_or_eq with h3 | h3
    · exact Or.inl (smooth_lastJoin hk (by omega) h3)
    · exact Or.inr ⟨smooth_lastJoin (j := q + 1) hk h3.ge (by omega), h3⟩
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

section Clean

variable {n : ℕ} {Ωs : Fin (n + 1) → Type*}

/-- The node conditions of §13.9 at every node of a history in `LateGood`, with
`Δ = C_*Y^{−.15}`. -/
private theorem smooth_lateNode {E 𝔪 𝔟 ρ Ca Cs Bs : ℝ} {m : ℂ} {g : GridNodes n}
    {ω : GridSpace (Site l) n Ωs} (hω : ω ∈ LateGood (l := l) (Ωs := Ωs) E 𝔪 𝔟 ρ Ca Cs Bs m g)
    (i : ℕ) (hi : i ≤ n) : LateNode E 𝔪 ρ (Cs * m.im ^ (-(0.15 : ℝ))) Bs m g ω i := by
  obtain ⟨a, b, -, -, c, d, -, e⟩ := hω.1 i hi
  exact ⟨a, b, c, d, fun hs => (e hs).1⟩

end Clean

/-- `J/m ≤ (C_a + 5)e^{−s/4}` at a node of time `≥ s` from the two ranges of (13.4). -/
private theorem smooth_cleanJm {Ca Bc Y M s s' J mm : ℝ} (hY : 1 ≤ Y) (hs : s ≤ s') (hs0 : 0 ≤ s)
    (hCa : 0 < Ca) (hM : 0 < M) (hmm : mm = 1 / (1 / M * Y))
    (hBcY : Bc * Y / M ≤ Real.exp (-s / 4))
    (h1 : s' ≤ 3 * Real.log Y → J / mm ≤ Ca * Real.exp (-s') / Y ^ 2)
    (h2 : 3 * Real.log Y ≤ s' → J / mm ≤ envPlus Bc mm Y (3 * Real.log Y) s') :
    J / mm ≤ (Ca + 5) * Real.exp (-s / 4) := by
  have he : Real.exp (-s') ≤ Real.exp (-s / 4) := Real.exp_le_exp.2 (by linarith)
  have he0 := Real.exp_pos (-s / 4)
  rcases le_total s' (3 * Real.log Y) with h | h
  · refine (h1 h).trans ?_
    have hY2 : 1 ≤ Y ^ 2 := one_le_pow₀ hY
    have h3 : Ca * Real.exp (-s') / Y ^ 2 ≤ Ca * Real.exp (-s') :=
      div_le_self (by positivity) hY2
    nlinarith
  · refine (h2 h).trans ?_
    have hY0 : 0 < Y := by linarith
    have hlY : 0 ≤ Real.log Y := Real.log_nonneg hY
    have e1 : Bc / mm = Bc * Y / M := by rw [hmm]; field_simp
    have e2 : 4 * Y ^ (-4 : ℝ) * Real.exp (-(s' - 3 * Real.log Y) / 4) =
        4 * Real.exp (-s' / 4 - 13 / 4 * Real.log Y) := by
      rw [Real.rpow_def_of_pos hY0, mul_assoc, ← Real.exp_add]
      congr 2
      ring
    have e3 : Real.exp (-s' / 4 - 13 / 4 * Real.log Y) ≤ Real.exp (-s / 4) :=
      Real.exp_le_exp.2 (by nlinarith)
    unfold envPlus
    rw [e1, e2]
    nlinarith

open scoped Matrix.Norms.L2Operator in
/-- `½𝓛̄ ≼ 𝓛` from `(1 − Δ)𝓛̄ ≼ 𝓛 ≼ (1 + Δ)𝓛̄` with `0 < Δ ≤ 1/2`. -/
private theorem smooth_half {A B : Matrix (Site l) (Site l) ℝ} {Δ : ℝ} (hΔ0 : 0 < Δ)
    (hΔ : Δ ≤ 1 / 2) (h1 : LoewnerLe ((1 - Δ) • A) B) (h2 : LoewnerLe B ((1 + Δ) • A)) :
    LoewnerLe ((1 / 2 : ℝ) • A) B := fun f => by
  have h1 := h1 f
  have h2 := h2 f
  simp only [smul_mulVec, dotProduct_smul, smul_eq_mul] at h1 h2 ⊢
  generalize f ⬝ᵥ (A *ᵥ f) = x at h1 h2 ⊢
  generalize f ⬝ᵥ (B *ᵥ f) = z at h1 h2 ⊢
  have hx : 0 ≤ x := by nlinarith
  nlinarith

open scoped Matrix.Norms.L2Operator in
/-- One clean step of the window in window form (§13.9, the proof of (13.5) [cl:smooth]): at a
good node with a good draw on a mesh `≤ L^{−4(A₁+a_ρ+40)}`, `L = l²`, the step of
`X ∈ {Q, 𝒫^♮}` is `Δs(−X + X²)` plus the clean increment up to `Δs(L^{−2} + C₃(1 + log 𝔪)√ε₀)`. -/
private theorem smooth_cleanW (aE cg Cg CL aρ : ℝ) (haE : 0 < aE) (hcg : 0 < cg)
    (hCL : 4 ≤ CL) (haρ : 19 ≤ aρ) :
    ∃ C₁ A₁ C₃ 𝔪₁ : ℝ, 1 ≤ C₁ ∧ 0 ≤ A₁ ∧ 0 < C₃ ∧ ∀ 𝔪 : ℝ, 𝔪₁ ≤ 𝔪 →
    ∀ (l : ℕ) [NeZero l], 𝔪 ^ 4 ≤ (l : ℝ) → (l : ℝ) ≤ 𝔪 ^ CL →
    ∀ E : ℝ, |E| ≤ 𝔪 ^ (-aE) → ∀ m : ℂ, FreeRoot l E (1 / 𝔪) m → FreeGapHyp l 𝔪 E m cg Cg →
    ∀ K : ℝ, 1 ≤ K → 8000 / 3 * K ^ 18 < (l : ℝ) ^ 2 → 2 * C₁ * K ^ A₁ < (l : ℝ) ^ 2 →
    ∀ (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)] (g : GridNodes n),
    g.time (Fin.last n) ≤ 1 * Real.log 𝔪 →
    g.mesh ≤ ((l : ℝ) ^ 2) ^ (-(4 * (A₁ + aρ + 40))) →
    ∀ (ω : GridSpace (Site l) n Ωs) (i : ℕ) (ε₀ : ℝ), i < n →
    comparisonStep_good E 𝔪 cg (((l : ℝ) ^ 2) ^ (-aρ)) m g ω i →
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
  obtain ⟨C₁, A₁, C₃, 𝔪₁, hC₁, hA₁, hC₃, hcl⟩ :=
    smoothWindow_cleanStep aE cg Cg CL aρ haE hcg hCL haρ
  refine ⟨C₁, A₁, C₃, max 𝔪₁ 1, hC₁, hA₁, hC₃, ?_⟩
  intro 𝔪 h𝔪 l _ hl hlC E hE m hm hgap K hK hK1 hK2 n Ωs _ g hT hmesh ω i ε₀ hin hgood hd hε hε1
    X hX
  have h𝔪1 : 1 ≤ 𝔪 := (le_max_right _ _).trans h𝔪
  set L : ℝ := (l : ℝ) ^ 2 with hL
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne l)
  have hL1 : 1 ≤ L := one_le_pow₀ hl1
  have hL0 : 0 < L := by linarith
  obtain ⟨-, hball, hrem⟩ := smoothWindow_steps g ω h𝔪1 hL1 (by linarith) (by linarith) hA₁ haρ
    hK1 hK2 hmesh i hin hd
  have hKA : 1 ≤ K ^ A₁ := Real.one_le_rpow hK hA₁
  have hKL : (K * L) ^ (-A₁) ≤ L ^ (-A₁) := by
    rw [Real.mul_rpow (by linarith) hL0.le]
    have h1 : K ^ (-A₁) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hK (by linarith)
    have h2 : 0 ≤ L ^ (-A₁) := Real.rpow_nonneg hL0.le _
    nlinarith
  have hρ1 : L ^ (-aρ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hL1 (by linarith)
  have hball' : ‖gridX g (1 / 𝔪) (i + 1) ω - gridX g (1 / 𝔪) i ω‖ +
      (gridTime g (i + 1) - gridTime g i) < 1 / C₁ * L ^ (-A₁) := by
    refine lt_of_lt_of_le hball ?_
    have hC : 0 ≤ 1 / C₁ := by positivity
    have h0 : 0 ≤ (K * L) ^ (-A₁) := Real.rpow_nonneg (by positivity) _
    calc 1 / C₁ * (K * L) ^ (-A₁) * L ^ (-aρ) ≤ 1 / C₁ * (K * L) ^ (-A₁) * 1 :=
          mul_le_mul_of_nonneg_left hρ1 (mul_nonneg hC h0)
      _ ≤ 1 / C₁ * L ^ (-A₁) := by rw [mul_one]; exact mul_le_mul_of_nonneg_left hKL hC
  have hmain := hcl 𝔪 ((le_max_left _ _).trans h𝔪) l hl hlC E hE m hm hgap n Ωs g hT ω i ε₀ hin
    hgood hball' hε hε1 X hX
  refine hmain.trans ?_
  have hcard : (Fintype.card (Site l) : ℝ) = L := typicalImproveSteps_card
  have hΔ : 0 ≤ gridTime g (i + 1) - gridTime g i :=
    sub_nonneg.2 (stb_time_mono g (Nat.le_succ i))
  have hR0 : 0 ≤ ‖gridX g (1 / 𝔪) (i + 1) ω - gridX g (1 / 𝔪) i ω‖ ^ 3 +
      (gridTime g (i + 1) - gridTime g i) ^ (3 / 2 : ℝ) := by
    have := Real.rpow_nonneg hΔ (3 / 2 : ℝ)
    positivity
  have hLA : L ^ A₁ ≤ (K * L) ^ A₁ := by
    rw [Real.mul_rpow (by linarith) hL0.le]
    have h2 : 0 ≤ L ^ A₁ := Real.rpow_nonneg hL0.le _
    nlinarith
  have h1 : C₁ * L ^ A₁ * (‖gridX g (1 / 𝔪) (i + 1) ω - gridX g (1 / 𝔪) i ω‖ ^ 3 +
      (gridTime g (i + 1) - gridTime g i) ^ (3 / 2 : ℝ)) ≤
      L ^ (-(3 : ℝ)) * (gridTime g (i + 1) - gridTime g i) := by
    refine le_trans ?_ hrem
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLA (by linarith)) hR0
  have hLL : L * (L ^ (-(3 : ℝ)) * (gridTime g (i + 1) - gridTime g i)) =
      (gridTime g (i + 1) - gridTime g i) * L ^ (-(2 : ℝ)) := by
    rw [show (-(2 : ℝ)) = 1 + (-(3 : ℝ)) by norm_num, Real.rpow_add hL0, Real.rpow_one]
    ring
  rw [hcard]
  have h2 := mul_le_mul_of_nonneg_left h1 hL0.le
  rw [hLL] at h2
  nlinarith

/-- A step of `y` from `|y − 1| ≤ 1/20` by at most `3/8000`. -/
private theorem smooth_ystep {y y' e : ℝ} (h1 : |y - 1| ≤ 1 / 20) (h2 : |y' - y| ≤ e)
    (h3 : e ≤ 3 / 8000) : |y' - 1| ≤ 1 / 20 + 3 / 8000 := by
  have := abs_sub_le y' y 1
  linarith

/-- After a jump `|y_D − y_P| ≤ T y_P` with `T ≤ 1/100` from `|y_P − 1| ≤ 1/20 + 3/8000`,
`y_D ≥ 9/16`. -/
private theorem smooth_yjump {yP yD T : ℝ} (hP : |yP - 1| ≤ 1 / 20 + 3 / 8000)
    (hD : |yD - yP| ≤ T * yP) (hT : T ≤ 1 / 100) : 9 / 16 ≤ yD := by
  have h1 := abs_le.1 hP
  have h2 := abs_le.1 hD
  have h3 : T * yP ≤ 1 / 100 * (1 + 1 / 20 + 3 / 8000) :=
    mul_le_mul hT (by linarith) (by linarith) (by norm_num)
  linarith

/-- `y ≥ 9/16` from `|y − 1| ≤ 1/20 + 3/8000`. -/
private theorem smooth_ylow {y : ℝ} (h : |y - 1| ≤ 1 / 20 + 3 / 8000) : 9 / 16 ≤ y := by
  have := abs_le.1 h
  linarith

/-- The length `ℓ = (c₀e^{−s})^{−1/2}` of (13.41) [cl:heat] with `c₀ = Y³/𝔪²`, `Y ≥ 1` and
`s ≤ 60 log 𝔪`: `ℓ ≤ 𝔪^{31}` and `ℓ𝔪 ≤ l` once `𝔪^{32} ≤ l`. -/
private theorem smooth_ell {𝔪 Y s c₀ L : ℝ} (h𝔪 : 1 ≤ 𝔪) (hY : 1 ≤ Y) (hc₀ : c₀ = Y ^ 3 / 𝔪 ^ 2)
    (hs : s ≤ 60 * Real.log 𝔪) (hl : 𝔪 ^ 32 ≤ L) :
    0 ≤ (c₀ * Real.exp (-s)) ^ (-(1 / 2 : ℝ)) ∧
      (c₀ * Real.exp (-s)) ^ (-(1 / 2 : ℝ)) ≤ 𝔪 ^ (31 : ℝ) ∧
      (c₀ * Real.exp (-s)) ^ (-(1 / 2 : ℝ)) * 𝔪 ≤ L := by
  have h𝔪0 : 0 < 𝔪 := by linarith
  have hc1 : 1 / 𝔪 ^ 2 ≤ c₀ := by
    rw [hc₀]
    exact div_le_div_of_nonneg_right (one_le_pow₀ hY) (by positivity)
  have h2 : 𝔪 ^ (-60 : ℝ) ≤ Real.exp (-s) := by
    rw [Real.rpow_def_of_pos h𝔪0]
    exact Real.exp_le_exp.2 (by linarith)
  have h3 : 𝔪 ^ (-62 : ℝ) = 1 / 𝔪 ^ 2 * 𝔪 ^ (-60 : ℝ) := by
    rw [show (-62 : ℝ) = -2 + -60 by norm_num, Real.rpow_add h𝔪0, Real.rpow_neg h𝔪0.le,
      Real.rpow_two, one_div]
  have hpos : 0 < 𝔪 ^ (-62 : ℝ) := Real.rpow_pos_of_pos h𝔪0 _
  have hA : 𝔪 ^ (-62 : ℝ) ≤ c₀ * Real.exp (-s) := by
    rw [h3]
    exact mul_le_mul hc1 h2 (Real.rpow_nonneg h𝔪0.le _) (le_trans (by positivity) hc1)
  have h31 : (c₀ * Real.exp (-s)) ^ (-(1 / 2 : ℝ)) ≤ 𝔪 ^ (31 : ℝ) := by
    refine (Real.rpow_le_rpow_of_nonpos hpos hA (by norm_num)).trans (le_of_eq ?_)
    rw [← Real.rpow_mul h𝔪0.le]
    norm_num
  have h32 : 𝔪 ^ (31 : ℝ) * 𝔪 = 𝔪 ^ 32 := by
    rw [← Real.rpow_natCast, ← Real.rpow_add_one h𝔪0.ne']
    norm_num
  refine ⟨Real.rpow_nonneg (le_trans hpos.le hA) _, h31, ?_⟩
  calc (c₀ * Real.exp (-s)) ^ (-(1 / 2 : ℝ)) * 𝔪 ≤ 𝔪 ^ (31 : ℝ) * 𝔪 :=
        mul_le_mul_of_nonneg_right h31 h𝔪0.le
    _ = 𝔪 ^ 32 := h32
    _ ≤ L := hl

/-- `A/2 ≤ Ay² ≤ 2A` for `A ≥ 0` and `|y − 1| ≤ 1/20`. -/
private theorem smooth_massBounds {A y : ℝ} (hA : 0 ≤ A) (hy : |y - 1| ≤ 1 / 20) :
    A / 2 ≤ A * y ^ 2 ∧ A * y ^ 2 ≤ 2 * A := by
  have h := abs_le.1 hy
  have h1 : 1 / 2 ≤ y ^ 2 := by nlinarith
  have h2 : y ^ 2 ≤ 2 := by nlinarith
  constructor <;> nlinarith

section Target

variable {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

open scoped Matrix.Norms.L2Operator

/-- The last line of (14.2) [wa:ordinary] at the state `d_I` of the run of stage `s_I` at the
node `I ∈ [k_{s_I}, k_{s_I+1}]` (§14.1, the smoothing paragraph): on the start event with the
clean tests, the smoothing tests of the stages up to `j`, the joins up to `j + 1` and the
ordinary conditions at the nodes `k₀ ≤ i < I`, from the comparison on the window of length
`w = (d/5000) log 𝔟` before `I`, under the numerical facts of the window. -/
private theorem smooth_target {E 𝔪 𝔟 C ϑ cg Cg B₀ aρ CP Bs Ca Cs Bc L₀ Ch C'' κs κc : ℝ}
    {jmax : ℕ} {m : ℂ} {g : GridNodes n} {N : ℕ} {k : ℕ → ℕ}
    {ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ}
    {ω : GridSpace (Site l) n Ωs} {j sI I : ℕ}
    (hEnv : scalarField_Env l E 𝔪 𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) C ϑ cg Cg B₀
      ((4 / cg + 1) * (l : ℝ) ^ 2) m)
    (hs : ∀ j ω, (ℰ j ω).IsSymm)
    (hdiv : IsStageDiv g L₀ (dExp * Real.log 𝔟) (60 * Real.log 𝔪) N k) (hL₀ : 1 ≤ L₀)
    (hmesh : g.mesh ≤ 1) (hl32 : 𝔪 ^ 32 ≤ (l : ℝ)) (hY1 : 1 ≤ m.im)
    (hΔ : C * m.im ^ (-(0.15 : ℝ)) + 𝔟 ^ (-ϑ) ≤ 1 / 20)
    (hΔcl : Cs * m.im ^ (-(0.15 : ℝ)) ≤ min (1 / 40) (min 1 cg / 8)) (hCs : 0 < Cs)
    (hT : tStar 𝔟 ≤ 1 / 100)
    (hw : dExp / 5000 * Real.log 𝔟 + 1 ≤ dExp * Real.log 𝔟 / 2)
    (hYe : m.im ≤ Real.exp (dExp * Real.log 𝔟 / 2))
    (hQcl : Real.exp (-(dExp * Real.log 𝔟 / 2)) / min 1 cg ≤ 1 / 4)
    (hBcY : Bc * m.im / 𝔪 ≤ Real.exp (-(dExp * Real.log 𝔟 / 2) / 4))
    (hCa : 0 < Ca)
    (hfree : FreeGapHyp l 𝔪 E m cg Cg) (hC : 0 < C)
    (hStW : ∀ (q i : ℕ) (O : RespData l → Matrix (Site l) (Site l) ℂ), k q ≤ i → i < k (q + 1) →
      i < n → gridTime g i ≤ 60 * Real.log 𝔪 →
      (∀ y, |drawAt ω i y| ≤ g.stepVarN (1 / 𝔪) i ^ (-(1 / 12 : ℝ))) →
      stageOrdE E 𝔪 𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) CP Bs C ϑ m g ℰ k ω i →
      (O = (fun d => analyticQ d.G d.β) ∨ O = pNat) →
      ‖O (stageRunDataE E 𝔪 𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) m g ℰ k ω q (i + 1)) -
          O (stageRunDataE E 𝔪 𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) m g ℰ k ω q i) -
          ((gridTime g (i + 1) - gridTime g i : ℝ) : ℂ) •
            (-O (stageRunDataE E 𝔪 𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) m g ℰ k ω q i) +
              O (stageRunDataE E 𝔪 𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) m g ℰ k ω q i) *
                O (stageRunDataE E 𝔪 𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) m g ℰ k ω q i)) -
          smStepN E 𝔪 𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) m g ℰ k ω q O i‖ ≤
        (gridTime g (i + 1) - gridTime g i) * κs)
    (hClW : ∀ (i : ℕ) (X : RespData l → Matrix (Site l) (Site l) ℂ), i < min (k 0) n →
      comparisonStep_good E 𝔪 cg (((l : ℝ) ^ 2) ^ (-aρ)) m (truncNodes g (k 0))
        (truncSpace (k 0) ω) i →
      (∀ y, |drawAt (truncSpace (k 0) ω) i y| ≤
        (truncNodes g (k 0)).stepVarN (1 / 𝔪) i ^ (-(1 / 12 : ℝ))) →
      (smooth_cl E 𝔪 (((l : ℝ) ^ 2) ^ (-aρ)) m (truncNodes g (k 0)) (truncSpace (k 0) ω) i).J 0 /
        (smooth_cl E 𝔪 (((l : ℝ) ^ 2) ^ (-aρ)) m (truncNodes g (k 0))
          (truncSpace (k 0) ω) i).m ≤ (Ca + 5) * Real.exp (-(dExp * Real.log 𝔟 / 2) / 4) →
      (X = (fun d => analyticQ d.G d.β) ∨ X = fun d => pNat d) →
      ‖X (smooth_cl E 𝔪 (((l : ℝ) ^ 2) ^ (-aρ)) m (truncNodes g (k 0)) (truncSpace (k 0) ω)
            (i + 1)) -
          X (smooth_cl E 𝔪 (((l : ℝ) ^ 2) ^ (-aρ)) m (truncNodes g (k 0))
            (truncSpace (k 0) ω) i) -
          ((gridTime (truncNodes g (k 0)) (i + 1) - gridTime (truncNodes g (k 0)) i : ℝ) : ℂ) •
            (-X (smooth_cl E 𝔪 (((l : ℝ) ^ 2) ^ (-aρ)) m (truncNodes g (k 0))
                (truncSpace (k 0) ω) i) +
              X (smooth_cl E 𝔪 (((l : ℝ) ^ 2) ^ (-aρ)) m (truncNodes g (k 0))
                (truncSpace (k 0) ω) i) *
              X (smooth_cl E 𝔪 (((l : ℝ) ^ 2) ^ (-aρ)) m (truncNodes g (k 0))
                (truncSpace (k 0) ω) i)) -
          smooth_inc E 𝔪 (((l : ℝ) ^ 2) ^ (-aρ)) m (truncNodes g (k 0)) X
            (truncSpace (k 0) ω) i‖ ≤
        (gridTime (truncNodes g (k 0)) (i + 1) - gridTime (truncNodes g (k 0)) i) * κc)
    (hsteps : ∀ i < n, (∀ y, |drawAt ω i y| ≤ g.stepVarN (1 / 𝔪) i ^ (-(1 / 12 : ℝ))) →
      ‖gridX g (1 / 𝔪) (i + 1) ω - gridX g (1 / 𝔪) i ω‖ + (gridTime g (i + 1) - gridTime g i) <
        1 / (1000 * (4 / 3)) * ((4 / cg + 1) * (l : ℝ) ^ 2) ^ (-18 : ℝ) *
          ((l : ℝ) ^ 2) ^ (-aρ))
    (hheat : ∀ (r : ℝ) (d : RespData l),
      let d0 := clData E (1 / 𝔪) m.im (0, 0) (fun _ => m)
      let c₀ := d0.β / d0.m
      let ℓ := (c₀ * Real.exp (-r)) ^ (-(1 / 2 : ℝ))
      (∀ x, c₀ * Real.exp (-r) / 2 ≤ d.mass x ∧ d.mass x ≤ 2 * c₀ * Real.exp (-r)) →
      (∀ a b, d.mass a * d.P a b = d.mass b * d.P b a) → (∀ a b, 0 ≤ d.P a b) →
      (∀ a, ∑ b, d.P a b = 1) →
      LoewnerLe ((1 / 2 : ℝ) • refL d0.Lap c₀ r) d.Lap → m.im ≤ Real.exp r → ℓ ≤ l →
      ℓ ≤ 𝔪 ^ (31 : ℝ) →
      ∀ j : ℕ, C'' * Real.log 𝔪 ≤ j → ∀ f : Site l → ℝ,
        ∑ x, d.mass x * ((lazyP (of d.P) ^ j) *ᵥ f) x ^ 2 ≤
          (Ch * ((j : ℝ) ^ (-(1 / 2 : ℝ)) + Ch * ℓ / l)) ^ 2 * (∑ x, d.mass x * |f x|) ^ 2)
    (hCh : 0 < Ch) (hChm : Ch / 𝔪 ≤ Real.sqrt (Real.exp (-(dExp / 5000 * Real.log 𝔟 + 1))))
    (hCP : 16 * Ch ≤ CP) (hκs : 0 ≤ κs) (hκc : 0 ≤ κc)
    (hη : ∀ t : ℝ, dExp / 5000 * Real.log 𝔟 ≤ t → t ≤ dExp / 5000 * Real.log 𝔟 + 1 →
      2 * ((t + 2) * (𝔟 ^ (-(dExp / 100)) + (Fintype.card (Site l) : ℝ) *
          ((l : ℝ) ^ 2) ^ (-(4 : ℝ))) +
        (3 * ((t + 2) * (𝔟 ^ (-(dExp / 100)) + (Fintype.card (Site l) : ℝ) *
          ((l : ℝ) ^ 2) ^ (-(4 : ℝ)))) * t + (κs + κc) * t +
          (3 * 𝔟 ^ (-bjExp) + 4 * tStar 𝔟) * (t + 1) +
          6 * (Fintype.card (Site l) : ℝ) ^ 2 * g.mesh * t) * Real.exp (3 * t)) +
        Real.exp (-t) * (4 + 2 * (⌈C'' * Real.log 𝔪⌉₊ : ℝ)) ≤ 𝔟 ^ (-(dExp / 10000)))
    (hω : ω ∈ startEvent' (l := l) (Ωs := Ωs) E 𝔪 𝔟 cg (((l : ℝ) ^ 2) ^ (-aρ)) Ca Cs Bc jmax m g
      (k 0))
    (htests : ∀ j' ≤ j, ω ∈ smTestsE E 𝔪 𝔟 aρ CP Bs C ϑ m g k ℰ j')
    (hjoin : ∀ j' ≤ j + 1,
      JumpOk (stagePreE E 𝔪 𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) m g ℰ k ω j') (ℰ j' ω) (tStar 𝔟) ∧
        JumpActive (stagePreE E 𝔪 𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) m g ℰ k ω j')
          (stageDataE E 𝔪 𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) m g ℰ k ω (k j')) (𝔟 ^ (-bjExp)))
    (hj : j < N) (hsI : sI ≤ j + 1) (hlo : k sI ≤ I) (hhi : I ≤ k (sI + 1))
    (hlast : sI = j + 1 → I = k sI)
    (hOrd : ∀ i', k 0 ≤ i' → i' < I →
      scalarField_Ord E 𝔪 𝔟 CP Bs C ϑ m
        (stageDataE E 𝔪 𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) m g ℰ k ω i') (gridTime g i')) :
    SmoothLine (stageRunDataE E 𝔪 𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) m g ℰ k ω sI I) 𝔟 CP := by
  set ρ : ℝ := ((l : ℝ) ^ 2) ^ (-aρ) with hρdef
  set g' := truncNodes g (k 0) with hg'
  set ω' := truncSpace (k 0) ω with hω'
  obtain ⟨hk, hkN, hs0, hsN, hlenD⟩ := hdiv
  have h𝔪 : 2048 ≤ 𝔪 := hEnv.h𝔪
  have h𝔪0 : 0 < 𝔪 := by linarith
  have hY0 : 0 < m.im := by linarith
  have h𝔟1 : 1 < 𝔟 := hEnv.h𝔟
  have h𝔟0 : 0 < 𝔟 := by linarith
  have hk0n : k 0 ≤ n := (hk.monotone (Nat.zero_le N)).trans hkN
  have hmin : min (k 0) n = k 0 := min_eq_left hk0n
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
  have hroot0 := (smoothWindow_start g ℰ k ω hk0n hω.1).1
  have hstartν := (smoothWindow_start g ℰ k ω hk0n hω.1).2.1
  obtain ⟨⟨hLG, -, hLP, -⟩, -⟩ := hω.1
  obtain ⟨hdrawC, hchiC⟩ := hω.2
  obtain ⟨hIn, htime, hrun⟩ := smoothWindow_path hEnv g ℰ k ω hs hk N j sI I hj hkN hsN hroot0
    (fun r hr i h1 h2 h3 => (htests r hr).1 i h1 h2 h3) (fun r hr => (hjoin r hr).1) hsteps
    hsI hlo hhi hlast hOrd
  -- the window `[r, I]` of length `t ∈ [w, w + 1]`
  have hgt0 : gridTime g 0 = 0 := by
    unfold gridTime
    simpa using g.time_zero
  have hsI0 : dExp * Real.log 𝔟 ≤ gridTime g I := hs0 ▸ stb_time_mono g hk0I
  have hw0 : 0 < dExp / 5000 * Real.log 𝔟 := by positivity
  obtain ⟨r, hrI, hw1, hw2⟩ := smooth_pickR (gridTime g) hgt0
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
      obtain ⟨h1, h2⟩ := smooth_lastJoin_mem hk hi0
      refine ⟨?_, e ▸ h1, e ▸ h2.le, fun _ => e⟩
      rw [e]
      by_contra hc
      have := hk.monotone (show sI + 1 ≤ lastJoin k i by omega)
      omega
    · have e : σ i = sI := by simp only [hσ, h, lt_irrefl, ite_false]
      rw [e, h]
      exact ⟨le_rfl, hlo, hhi, fun h' => absurd h' (lt_irrefl _)⟩
  have hσj : ∀ i, k 0 ≤ i → i < r + K → lastJoin k i ≤ j := by
    intro i hi0 hiI
    obtain ⟨h1, h2, -, h4⟩ := hσrange i hi0 hiI.le
    rw [h4 hiI] at h1 h2
    by_contra hc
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
  have hordS : ∀ i, k 0 ≤ i → i < r + K → stageOrdE E 𝔪 𝔟 ρ CP Bs C ϑ m g ℰ k ω i := by
    intro i hi0 hiI
    obtain ⟨h1, h2⟩ := smooth_lastJoin_mem hk hi0
    obtain ⟨hq, -, -, h4⟩ := hσrange i hi0 hiI.le
    rw [h4 hiI] at hq
    exact (hrun (lastJoin k i) hq).2.1 i h1 (lt_min h2 hiI)
  have hdrawS : ∀ i, k 0 ≤ i → i < r + K →
      ∀ y, |drawAt ω i y| ≤ g.stepVarN (1 / 𝔪) i ^ (-(1 / 12 : ℝ)) := by
    intro i hi0 hiI
    obtain ⟨h1, h2⟩ := smooth_lastJoin_mem hk hi0
    obtain ⟨hq, -, -, h4⟩ := hσrange i hi0 hiI.le
    rw [h4 hiI] at hq
    have hst := (hrun (lastJoin k i) hq).2.2
    have hmn : i < min (k (lastJoin k i + 1)) (r + K) := lt_min h2 hiI
    have hlt : i < k (lastJoin k i) +
        stageStop (stageOrdE E 𝔪 𝔟 ρ CP Bs C ϑ m g ℰ k ω) k (lastJoin k i) := by omega
    exact (htests (lastJoin k i) (hσj i hi0 hiI)).1 i h1 hlt (by omega)
  -- the clean nodes
  have hΔc0 : 0 < Cs * m.im ^ (-(0.15 : ℝ)) := mul_pos hCs (Real.rpow_pos_of_pos hY0 _)
  have hΔc8 : Cs * m.im ^ (-(0.15 : ℝ)) ≤ min 1 cg / 8 := hΔcl.trans (min_le_right _ _)
  have hΔc40 : Cs * m.im ^ (-(0.15 : ℝ)) ≤ 1 / 40 := hΔcl.trans (min_le_left _ _)
  have hcN := fun i (hi : i ≤ k 0) => lsm_nodeLate (cg := cg) h𝔪0 hY0 hΔc0 hΔc8
    (smooth_lateNode hLG i (by rw [hmin]; exact hi))
  have htt : ∀ i, i ≤ k 0 → gridTime g' i = gridTime g i := fun i hi =>
    trunc_time g (k 0) i (by rw [hmin]; exact hi)
  -- the window sequence
  obtain ⟨W, hWc, hWs⟩ : ∃ W : ℕ → RespData l,
      (∀ i, i < k 0 → W i = smooth_cl E 𝔪 ρ m g' ω' i) ∧
      (∀ i, k 0 ≤ i → W i = stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω (σ i) i) :=
    ⟨fun i => if i < k 0 then smooth_cl E 𝔪 ρ m g' ω' i
      else stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω (σ i) i,
      fun i h => by simp only [h, ite_true], fun i h => by simp only [not_lt.2 h, ite_false]⟩
  have hΔ0 : 0 < C * m.im ^ (-(0.15 : ℝ)) + 𝔟 ^ (-ϑ) :=
    add_pos (mul_pos hC (Real.rpow_pos_of_pos hY0 _)) (Real.rpow_pos_of_pos h𝔟0 _)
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
      obtain ⟨-, hm, hβ, hy, hP, hrev, hrow, hy1, hmass, -, hQ, hL⟩ := hcN i hi0.le
      have e := htt i hi0.le
      have hsi : dExp * Real.log 𝔟 / 2 ≤ gridTime g' i := by
        rw [e]; exact hsr.trans (stb_time_mono g hri)
      have hmc : 0 < min 1 cg := lt_min one_pos hEnv.hcg
      have hrefQ := (refQ_multiplier 𝔪 h𝔪0 l E m cg Cg hEnv.hcg hEnv.hm hfree (gridTime g' i)
        (hs0r.trans hsi)).2.1
      have hrq := lateSmoothSteps_norm_le (div_nonneg (Real.exp_pos _).le hmc.le) hrefQ
      have he : Real.exp (-gridTime g' i) / min 1 cg ≤
          Real.exp (-(dExp * Real.log 𝔟 / 2)) / min 1 cg :=
        div_le_div_of_nonneg_right (Real.exp_le_exp.2 (by linarith)) hmc.le
      refine ⟨hm, hβ, hy, hP, hrev, hrow, fun a => (hy1 a).trans (by linarith),
        fun a => by rw [hmass a, ← e], ?_, by rw [← e]; exact hL⟩
      have h3 := norm_sub_norm_le (analyticQ (smooth_cl E 𝔪 ρ m g' ω' i).G
        (smooth_cl E 𝔪 ρ m g' ω' i).β) (refQ (analyticQ
          (clData E (1 / 𝔪) m.im ((0 : Site l → ℝ), 0) fun _ => m).G
          (clData E (1 / 𝔪) m.im ((0 : Site l → ℝ), 0) fun _ => m).β) (gridTime g' i))
      linarith
    · have hi0' : k 0 ≤ i := not_lt.1 hi0
      obtain ⟨h1, h2⟩ := smooth_lastJoin_mem hk hi0'
      have hσi : σ i = lastJoin k i := (hσrange i hi0' hiI.le).2.2.2 hiI
      rw [hWs i hi0', hσi]
      obtain ⟨-, -, -, -, -, -, -, hRSd, hQ4, hy, -, -⟩ := smoothWindow_bundle hEnv g ℰ k ω hs hk
        (lastJoin k i) i h1 h2 (htime i hiI.le) (hordS i hi0' hiI)
      obtain ⟨hP, hrow, hrev, -, -, -, -⟩ := field_markov _ hRSd
      have hy0 : ∀ a, 0 < (stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω (lastJoin k i) i).y a := by
        obtain ⟨-, -, -, -, -, ⟨-, -, hy'⟩, -⟩ := id hRSd
        exact hy'
      have hdE := stageRunDataE_eq_data E 𝔪 𝔟 ρ m g ℰ k hk ω (lastJoin k i) i h1 h2
      have hO := hOrd i hi0' hiI
      rw [← hdE] at hO
      obtain ⟨-, hL1, hL2, -⟩ := hO
      have hQn := lateSmoothSteps_norm_le (by norm_num) hQ4
      refine ⟨hRSd.2.1, hRSd.1, hy0, hP, hrev, hrow, fun a => (hy a).trans (by linarith),
        smooth_massRun E 𝔪 𝔟 ρ m g ℰ k ω _ i h𝔪0 hY0, by linarith,
        smooth_half hΔ0 (by linarith) hL1 hL2⟩
  -- the norms along the window
  have hnorm : ∀ i, k 0 ≤ i ∨ r ≤ i → i ≤ r + K →
      ‖analyticQ (W i).G (W i).β‖ ≤ 1 ∧ ‖pNat (W i)‖ ≤ 1 := by
    intro i _ hiI
    by_cases hi0 : i < k 0
    · rw [hWc i hi0]
      obtain ⟨-, -, hβ, -, -, -, -, -, -, hPn, -, -⟩ := hcN i hi0.le
      exact ⟨(smoothWindow_QlePNat _ hβ.le).trans hPn, hPn⟩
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
      (smooth_preRoot E 𝔪 𝔟 ρ m g ℰ k ω hs hk h𝔪0 hY0 h𝔟1 j' hroot) (hjoin j' hj').1
      (hjoin j' hj').2
    refine ⟨h.1, fun O hO => ?_⟩
    rcases hO with rfl | rfl
    · exact h.2.1
    · exact h.2.2
  have hpre0 := smooth_pre0 E 𝔪 𝔟 ρ m g ℰ k ω hk0n
  have hD0 : stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω 0 (k 0) = stageDataE E 𝔪 𝔟 ρ m g ℰ k ω (k 0) :=
    stageRunDataE_eq_data E 𝔪 𝔟 ρ m g ℰ k hk ω 0 (k 0) le_rfl (hk (Nat.lt_succ_self 0))
  have hV1 : 1 ≤ (4 / cg + 1) * (l : ℝ) ^ 2 := by
    have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne l)
    exact (one_le_pow₀ hl1).trans hEnv.hlV
  have hρ1 : ρ ≤ 3 / 4000 := by
    have h1 := hEnv.hρV
    have h2 : ((4 / cg + 1) * (l : ℝ) ^ 2) ^ (-18 : ℝ) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hV1 (by norm_num)
    have h3 : 0 ≤ ((4 / cg + 1) * (l : ℝ) ^ 2) ^ (-18 : ℝ) := Real.rpow_nonneg (by linarith) _
    nlinarith only [h1, h2, h3]
  have hρ0 : 0 < ρ := hEnv.hρ
  have hρY : ρ / 2 / m.im ≤ 3 / 8000 := by
    rw [div_le_iff₀ hY0]
    nlinarith only [hρ1, hY1, hρ0]
  -- the state at the end of the window
  have hσI : σ (r + K) = sI := by simp only [hσ, lt_irrefl, ite_false]
  have hyI : ∀ a, 9 / 16 ≤ (W (r + K)).y a := by
    obtain ⟨p, hp⟩ : ∃ p, r + K = p + 1 := ⟨r + K - 1, by omega⟩
    by_cases hp0 : p < k 0
    · have hI0 : r + K = k 0 := by omega
      have hsI0 : sI = 0 := by
        by_contra h
        have := hk (show 0 < sI by omega)
        omega
      rw [hWs _ hk0I, hσI, hsI0, hI0, hD0]
      intro a
      have hj0 := hjoinF 0 (Nat.zero_le _) hroot0
      have h2 := (smoothWindow_y hY0 hstartν a).trans hΔc40
      have h3 : |(stagePreE E 𝔪 𝔟 ρ m g ℰ k ω 0).y a - 1| ≤ 1 / 20 + 3 / 8000 := by
        linarith only [h2]
      exact smooth_yjump h3 (hj0.1 a) hT
    · have hp0' : k 0 ≤ p := not_lt.1 hp0
      have hpI : p < r + K := by omega
      have hrp : r ≤ p := by omega
      obtain ⟨h1, h2⟩ := smooth_lastJoin_mem hk hp0'
      set q := lastJoin k p with hq
      have hσp : σ p = q := (hσrange p hp0' hpI.le).2.2.2 hpI
      have hnp := hnode p hrp hpI
      rw [hWs p hp0', hσp] at hnp
      obtain ⟨-, -, -, -, -, -, hy1p, -⟩ := hnp
      have hbs := (smoothWindow_bundle hEnv g ℰ k ω hs hk q p h1 h2 (htime p hpI.le)
        (hordS p hp0' hpI)).1
      have hsp : (stageRunE E 𝔪 𝔟 ρ m g ℰ k ω q p).isSome := by
        have := hsome p hp0' hpI.le
        rwa [hσp] at this
      obtain ⟨hsp1, hyst⟩ := smoothWindow_stepY hY0 h1 hsp hbs
        (hsteps p (by omega) (hdrawS p hp0' hpI))
      have hnext := smooth_sigNext hk hlo hhi hp0' hpI
      rw [← hp] at hnext
      simp only [lt_irrefl, ite_false] at hnext
      rw [hWs _ hk0I, hσI]
      rcases hnext with h | ⟨h, hk1⟩
      · rw [h, hp]
        exact fun a => smooth_ylow (smooth_ystep (hy1p a) (hyst a) hρY)
      · rw [h, hk1, stageRunDataE_eq_data E 𝔪 𝔟 ρ m g ℰ k hk ω (q + 1) (k (q + 1)) le_rfl
          (hk (Nat.lt_succ_self _))]
        have hqj : q + 1 ≤ j + 1 := by have := hσj p hp0' hpI; omega
        rw [← hp, hk1] at hsp1 hyst
        rw [stageRunDataE_eq_pre] at hyst
        have hj1 := hjoinF (q + 1) hqj hsp1
        exact fun a => smooth_yjump (smooth_ystep (hy1p a) (hyst a) hρY) (hj1.1 a) hT
  -- the increments
  obtain ⟨inc, hIc, hIs⟩ : ∃ inc : (RespData l → Matrix (Site l) (Site l) ℂ) → ℕ →
      Matrix (Site l) (Site l) ℂ,
      (∀ O i, i < k 0 → inc O i = smooth_inc E 𝔪 ρ m g' O ω' i) ∧
      (∀ O i, k 0 ≤ i → inc O i = smStepN E 𝔪 𝔟 ρ m g ℰ k ω (lastJoin k i) O i) :=
    ⟨fun O i => if i < k 0 then smooth_inc E 𝔪 ρ m g' O ω' i
      else smStepN E 𝔪 𝔟 ρ m g ℰ k ω (lastJoin k i) O i,
      fun O i h => by simp only [h, ite_true], fun O i h => by simp only [not_lt.2 h, ite_false]⟩
  -- `J/m` at the clean nodes of the window
  have hcJ : ∀ i, i < k 0 → r ≤ i →
      (smooth_cl E 𝔪 ρ m g' ω' i).J 0 / (smooth_cl E 𝔪 ρ m g' ω' i).m ≤
        (Ca + 5) * Real.exp (-(dExp * Real.log 𝔟 / 2) / 4) := by
    intro i hi hri
    have hsi : dExp * Real.log 𝔟 / 2 ≤ gridTime g' i := by
      rw [htt i hi.le]; exact hsr.trans (stb_time_mono g hri)
    obtain ⟨-, -, -, -, -, -, hJ1, hJ2⟩ := hLG.1 i (by rw [hmin]; exact hi.le)
    exact smooth_cleanJm hY1 hsi hs0r hCa h𝔪0 rfl hBcY (fun h => (hJ1 h).1) (fun h => (hJ2 h).1)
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
    by_cases hc : i + 1 < k 0
    · rw [hWc i (by omega), hWc (i + 1) hc, hIc O i (by omega)]
      have hb := hClW i O (by rw [hmin]; omega) (hcN i (by omega)).1
        (hdrawC i (by rw [hmin]; omega)) (hcJ i (by omega) hri) hO
      rw [htt (i + 1) hc.le, htt i (by omega)] at hb
      exact hb.trans (by linarith only [hκc', hite])
    by_cases hc' : i + 1 = k 0
    · have hσ0 : σ (k 0) = 0 := by
        have h := (hσrange (k 0) le_rfl hk0I).2.1
        exact Nat.le_zero.1 (hk.le_iff_le.1 (h.trans (hk.monotone (Nat.zero_le 0))))
      have hb := hClW i O (by rw [hmin]; omega) (hcN i (by omega)).1
        (hdrawC i (by rw [hmin]; omega)) (hcJ i (by omega) hri) hO
      rw [hWc i (by omega), hIc O i (by omega)]
      rw [hc'] at hb hκc' ⊢
      rw [hWs (k 0) le_rfl, hσ0, hD0]
      rw [← hpre0, htt (k 0) le_rfl, htt i (by omega)] at hb
      have hj := (hjoinF 0 (Nat.zero_le _) hroot0).2 O hO
      have h3 := smooth_jumpStep _ _ _ _ _ hb hj
      have hmem : k 0 ∈ (Finset.range (N + 1)).image k :=
        Finset.mem_image.2 ⟨0, Finset.mem_range.2 (Nat.succ_pos N), rfl⟩
      simp only [hmem, ite_true]
      exact h3.trans (by linarith only [hκc'])
    have hi0 : k 0 ≤ i := by omega
    obtain ⟨h1, h2⟩ := smooth_lastJoin_mem hk hi0
    have hσi : σ i = lastJoin k i := (hσrange i hi0 hiI.le).2.2.2 hiI
    have hqsI : lastJoin k i ≤ sI := by have := (hσrange i hi0 hiI.le).1; rwa [hσi] at this
    have hqj := hσj i hi0 hiI
    rw [hWs i hi0, hWs (i + 1) (by omega), hσi, hIs O i hi0]
    have hb := hStW (lastJoin k i) i O h1 h2 (by omega) (htime i hiI.le) (hdrawS i hi0 hiI)
      (hordS i hi0 hiI) hO
    have hnext := smooth_sigNext hk hlo hhi hi0 hiI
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
      have h3 := smooth_jumpStep _ _ _ _ _ hb hj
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
      have hmem : O ∈ cleanObs (l := l) jmax := by
        rcases hO with rfl | rfl <;> simp [cleanObs]
      exact smoothWindow_cleanSigma hY0 (by rw [hmin]; exact hb0)
        (fun i _ hib => (hcN i (by omega)).1) (hLP a b hab (by rw [hmin]; exact hb0) hsa) hO
        (fun a' b' => hchiC O hmem a b hab (by rw [hmin]; exact hb0) hsa a' b') hτ4
    by_cases ha0 : k 0 ≤ a
    · rcases hab.lt_or_eq with hab' | hab'
      · obtain ⟨h1, h2⟩ := smooth_lastJoin_mem hk ha0
        have haI : a < r + K := by omega
        have hσa : σ a = lastJoin k a := (hσrange a ha0 haI.le).2.2.2 haI
        have hqsI : lastJoin k a ≤ sI := by have := (hσrange a ha0 haI.le).1; rwa [hσa] at this
        have hqj := hσj a ha0 haI
        have hbq : b ≤ k (lastJoin k a + 1) := by
          by_contra hc
          exact hnj (lastJoin k a + 1) (by omega) ⟨h2, by omega⟩
        rw [Finset.sum_congr rfl fun i hi => by
          have := Finset.mem_Ico.1 hi
          rw [hIs O i (by omega), smooth_lastJoin hk (by omega : k (lastJoin k a) ≤ i)
            (by omega : i < k (lastJoin k a + 1))]]
        have hst := (hrun _ hqsI).2.2
        have hmn : b ≤ min (k (lastJoin k a + 1)) (r + K) := le_min hbq hbI
        have hb' : b ≤ k (lastJoin k a) +
            stageStop (stageOrdE E 𝔪 𝔟 ρ CP Bs C ϑ m g ℰ k ω) k (lastJoin k a) := by omega
        exact smoothWindow_stageSigma (htests _ hqj) h1 hab hb' hO hτ4
      · subst hab'
        simp only [Finset.Ico_self, Finset.sum_empty, norm_zero]
        have := Real.rpow_nonneg h𝔟0.le (-(dExp / 100))
        positivity
    · exact absurd ⟨by omega, by omega⟩ (hnj 0 (Nat.zero_le N))
  -- the facts at the first node `r` and the heat bound there
  obtain ⟨hmr, hβr, hyr, hPr, hrevr, hrowr, hy1r, hmassr, hQr, hLr⟩ := hnode r le_rfl hrI
  have hc0 := smoothWindow_c0 (l := l) (E := E) h𝔪0 hY0
  obtain ⟨hℓ0, hℓ31, hℓl⟩ := smooth_ell (𝔪 := 𝔪) (Y := m.im) (s := gridTime g r)
    (by linarith) hY1 hc0 (htime r hrI.le) hl32
  have h𝔪1 : (1 : ℝ) ≤ 𝔪 := by linarith
  have hlpos : (0 : ℝ) < l := lt_of_lt_of_le (by positivity) hl32
  have hc₀0 : 0 ≤ (clData E (1 / 𝔪) m.im ((0 : Site l → ℝ), 0) fun _ => m).β /
      (clData E (1 / 𝔪) m.im ((0 : Site l → ℝ), 0) fun _ => m).m := by
    rw [hc0]; positivity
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
    exact smooth_massBounds hA (hy1r x)
  have hYr : m.im ≤ Real.exp (gridTime g r) := hYe.trans (Real.exp_le_exp.2 hsr)
  have hheatr := hheat (gridTime g r) (W r) hmassB hrevr hPr hrowr hLr hYr
    (by
      refine le_trans ?_ hℓl
      exact le_mul_of_one_le_right hℓ0 h𝔪1)
    hℓ31
  -- the state at the end of the window
  have hRSI := hRS (r + K) hk0I le_rfl
  rw [← hWs (r + K) hk0I] at hRSI
  obtain ⟨-, -, hrevI, -, -, -, -⟩ := field_markov _ hRSI
  have hmassI : ∀ a, (W (r + K)).mass a =
      (clData E (1 / 𝔪) m.im ((0 : Site l → ℝ), 0) fun _ => m).β /
        (clData E (1 / 𝔪) m.im ((0 : Site l → ℝ), 0) fun _ => m).m *
        Real.exp (-gridTime g (r + K)) * (W (r + K)).y a ^ 2 := by
    rw [hWs (r + K) hk0I]
    exact smooth_massRun E 𝔪 𝔟 ρ m g ℰ k ω _ _ h𝔪0 hY0
  -- the error of the window
  have hL0t : Ch * ((clData E (1 / 𝔪) m.im ((0 : Site l → ℝ), 0) fun _ => m).β /
        (clData E (1 / 𝔪) m.im ((0 : Site l → ℝ), 0) fun _ => m).m *
          Real.exp (-gridTime g r)) ^ (-(1 / 2 : ℝ)) / l ≤
      Real.sqrt (Real.exp (-(gridTime g (r + K) - gridTime g r))) := by
    refine le_trans ?_ (hChm.trans (Real.sqrt_le_sqrt (Real.exp_le_exp.2 (by linarith))))
    rw [div_le_div_iff₀ hlpos h𝔪0]
    calc Ch * ((clData E (1 / 𝔪) m.im ((0 : Site l → ℝ), 0) fun _ => m).β /
          (clData E (1 / 𝔪) m.im ((0 : Site l → ℝ), 0) fun _ => m).m *
            Real.exp (-gridTime g r)) ^ (-(1 / 2 : ℝ)) * 𝔪 =
        Ch * (((clData E (1 / 𝔪) m.im ((0 : Site l → ℝ), 0) fun _ => m).β /
          (clData E (1 / 𝔪) m.im ((0 : Site l → ℝ), 0) fun _ => m).m *
            Real.exp (-gridTime g r)) ^ (-(1 / 2 : ℝ)) * 𝔪) := by ring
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

/-- `K·Y^{−0.15} ≤ c` for `Y` large. -/
private theorem smooth_Ysmall (K c : ℝ) (hK : 0 ≤ K) (hc : 0 < c) :
    ∃ Y₀ : ℝ, 1 ≤ Y₀ ∧ ∀ Y : ℝ, Y₀ ≤ Y → K * Y ^ (-(0.15 : ℝ)) ≤ c := by
  refine ⟨max 1 ((K / c + 1) ^ (1 / (0.15 : ℝ))), le_max_left _ _, fun Y hY => ?_⟩
  have hY1 : 1 ≤ Y := (le_max_left _ _).trans hY
  have hY0 : 0 < Y := by linarith
  have hKc : 0 < K / c + 1 := by positivity
  have h1 : K / c + 1 ≤ Y ^ (0.15 : ℝ) := by
    calc K / c + 1 = ((K / c + 1) ^ (1 / (0.15 : ℝ))) ^ (0.15 : ℝ) := by
          rw [← Real.rpow_mul hKc.le]; norm_num
      _ ≤ Y ^ (0.15 : ℝ) := Real.rpow_le_rpow (Real.rpow_nonneg hKc.le _)
          ((le_max_right _ _).trans hY) (by norm_num)
  have hp : 0 < Y ^ (0.15 : ℝ) := Real.rpow_pos_of_pos hY0 _
  rw [Real.rpow_neg hY0.le, ← div_eq_mul_inv, div_le_iff₀ hp]
  have : K ≤ c * (K / c + 1) := by rw [mul_add, mul_div_cancel₀ _ hc.ne']; linarith
  nlinarith

/-- `𝔟^{−d/8} = e^{−(d log 𝔟/2)/4}`, `𝔟^{−d/2} = e^{−d log 𝔟/2}` and `𝔟^{d/2} = e^{d log 𝔟/2}`. -/
private theorem smooth_expRpow {𝔟 : ℝ} (h𝔟 : 0 < 𝔟) :
    Real.exp (-(dExp * Real.log 𝔟 / 2) / 4) = 𝔟 ^ (-(dExp / 8)) ∧
      Real.exp (-(dExp * Real.log 𝔟 / 2)) = 𝔟 ^ (-(dExp / 2)) ∧
      Real.exp (dExp * Real.log 𝔟 / 2) = 𝔟 ^ (dExp / 2) := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [Real.rpow_def_of_pos h𝔟] <;> congr 1 <;> ring

/-- The drift rate of the window: `κ_s + κ_c ≤ K_κ(1 + log 𝔟)²𝔟^{−d/100}` with the stage rate
`κ_s = L^{−2} + C₂(1 + log l)√(𝔟^{−d/12})` and the clean rate
`κ_c = L^{−2} + C₃(1 + log 𝔪)√((C_a + 5)𝔟^{−d/8})`, `L = l²`. -/
private theorem smooth_kappa {𝔟 L ll lm C₂ C₃ Ca B₀ Ab : ℝ} (h𝔟 : 1 ≤ 𝔟) (hL : 𝔟 ≤ L)
    (hll0 : 0 ≤ ll) (hll : ll ≤ (B₀ + 1) * Ab * Real.log 𝔟) (hlm0 : 0 ≤ lm)
    (hlm : lm ≤ Ab * Real.log 𝔟) (hC₂ : 0 ≤ C₂) (hC₃ : 0 ≤ C₃) (hCa : 0 ≤ Ca) (hB₀ : 0 ≤ B₀)
    (hAb : 1 ≤ Ab) :
    L ^ (-(2 : ℝ)) + C₂ * (1 + ll) * Real.sqrt (𝔟 ^ (-(dExp / 12))) +
        (L ^ (-(2 : ℝ)) + C₃ * (1 + lm) * Real.sqrt ((Ca + 5) * 𝔟 ^ (-(dExp / 8)))) ≤
      (2 + C₂ * (1 + (B₀ + 1) * Ab) + C₃ * (1 + Ab) * (Ca + 5)) * (1 + Real.log 𝔟) ^ 2 *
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
  have hs2 : Real.sqrt ((Ca + 5) * 𝔟 ^ (-(dExp / 8))) ≤ (Ca + 5) * x := by
    rw [Real.sqrt_mul (by linarith)]
    have h1 : Real.sqrt (Ca + 5) ≤ Ca + 5 := by
      rw [Real.sqrt_le_left (by linarith)]
      nlinarith
    have h2 : Real.sqrt (𝔟 ^ (-(dExp / 8))) ≤ x := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul h𝔟0.le]
      exact Real.rpow_le_rpow_of_exponent_le h𝔟 (by norm_num [dExp])
    exact mul_le_mul h1 h2 (Real.sqrt_nonneg _) (by linarith)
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
  have hB : C₃ * (1 + lm) * Real.sqrt ((Ca + 5) * 𝔟 ^ (-(dExp / 8))) ≤
      C₃ * (1 + Ab) * (Ca + 5) * P ^ 2 * x := by
    have h1 : (1 + lm) * Real.sqrt ((Ca + 5) * 𝔟 ^ (-(dExp / 8))) ≤
        ((1 + Ab) * P ^ 2) * ((Ca + 5) * x) := by
      refine mul_le_mul ?_ hs2 (Real.sqrt_nonneg _) (by positivity)
      nlinarith
    calc C₃ * (1 + lm) * Real.sqrt ((Ca + 5) * 𝔟 ^ (-(dExp / 8)))
        = C₃ * ((1 + lm) * Real.sqrt ((Ca + 5) * 𝔟 ^ (-(dExp / 8)))) := by ring
      _ ≤ C₃ * (((1 + Ab) * P ^ 2) * ((Ca + 5) * x)) := mul_le_mul_of_nonneg_left h1 hC₃
      _ = _ := by ring
  have hC : 2 * x ≤ 2 * P ^ 2 * x := by nlinarith
  nlinarith

/-- `⌈C'' log 𝔪⌉ ≤ max(C'', 0)A_b log 𝔟 + 1` for `log 𝔪 ≤ A_b log 𝔟`. -/
private theorem smooth_ceil {C'' lm lb Ab : ℝ} (hlm0 : 0 ≤ lm) (hlm : lm ≤ Ab * lb) :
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
private theorem smooth_levels {𝔟 L μ A : ℝ} (h𝔟 : 6 ≤ 𝔟) (hL : 𝔟 ≤ L) (hA : 4 ≤ A)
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
private theorem smooth_big (K e : ℝ) (hK : 0 ≤ K) (he : 0 < e) :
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
private theorem smooth_negpow {x e c : ℝ} (hx : 0 < x) (hc : 0 < c) (h : c⁻¹ ≤ x ^ e) :
    x ^ (-e) ≤ c := by
  rw [Real.rpow_neg hx.le]
  have h0 : 0 < c⁻¹ := inv_pos.2 hc
  calc (x ^ e)⁻¹ ≤ (c⁻¹)⁻¹ := inv_anti₀ h0 h
    _ = c := inv_inv c

/-- The numerical facts of the window in `𝔪` and `𝔟` alone, for `𝔪` large and
`𝔪^{1/A_b} ≤ 𝔟 ≤ 2𝔪`, `d = 10⁻¹⁰`. -/
private theorem smooth_numbers (Ab ϑ Ch Bc Ca cg M : ℝ) (hAb : 1 ≤ Ab) (hϑ : 0 < ϑ)
    (hCh : 0 < Ch) (hBc : 0 < Bc) (hCa : 0 < Ca) (hcg : 0 < cg) :
    ∃ 𝔪₁ : ℝ, 2 ≤ 𝔪₁ ∧ ∀ 𝔪 𝔟 : ℝ, 𝔪₁ ≤ 𝔪 → 𝔪 ^ (1 / Ab) ≤ 𝔟 → 𝔟 ≤ 2 * 𝔪 →
    M ≤ 𝔟 ∧ 6 ≤ 𝔟 ∧ 𝔟 ^ (-ϑ) ≤ 1 / 40 ∧ tStar 𝔟 ≤ 1 / 100 ∧
      7 * 𝔟 ^ (-bjExp) ≤ 𝔟 ^ (-(dExp / 100)) ∧
      dExp / 5000 * Real.log 𝔟 + 1 ≤ dExp * Real.log 𝔟 / 2 ∧
      Ab * Real.log 𝔟 ≤ 𝔟 ^ (dExp / 2) ∧
      Bc * Real.log 𝔪 / 𝔪 ≤ 𝔟 ^ (-(dExp / 8)) ∧ (Ca + 5) * 𝔟 ^ (-(dExp / 8)) ≤ 1 ∧
      2 * Ch / 𝔪 ≤ 𝔟 ^ (-(dExp / 10000)) ∧ 𝔟 ^ (-(dExp / 2)) ≤ min 1 cg / 4 ∧
      dExp * Real.log 𝔟 ≤ Real.log 𝔪 := by
  have hd : (0 : ℝ) < dExp := by norm_num [dExp]
  have hc0 : 0 < min 1 cg := lt_min one_pos hcg
  obtain ⟨M₁, hM₁, h₁⟩ := smooth_big 40 ϑ (by norm_num) hϑ
  obtain ⟨M₂, hM₂, h₂⟩ := smooth_big 100 (bcExp - 50 * kwExp) (by norm_num)
    (by norm_num [bcExp, kwExp])
  obtain ⟨M₃, hM₃, h₃⟩ := smooth_big 7 (bjExp - dExp / 100) (by norm_num)
    (by norm_num [bjExp, dExp])
  obtain ⟨M₄, hM₄, h₄⟩ := smooth_big Ab (dExp / 2) (by linarith) (by positivity)
  obtain ⟨M₅, hM₅, h₅⟩ := smooth_big (Ca + 5) (dExp / 8) (by linarith) (by positivity)
  obtain ⟨M₆, hM₆, h₆⟩ := smooth_big (4 / min 1 cg) (dExp / 2) (by positivity) (by positivity)
  obtain ⟨M₇, hM₇, h₇⟩ := smooth_big Bc (1 / 2) hBc.le (by norm_num)
  set Mb : ℝ := max (max (max M (max M₁ M₂)) (max M₃ M₄)) (max (max M₅ M₆)
    (max 6 (Real.exp (1 / (dExp / 2 - dExp / 5000))))) with hMb
  have hMb1 : 1 ≤ Mb := le_trans (by norm_num) ((le_max_left _ _).trans (le_max_right _ _) |>.trans
    (le_max_right _ _))
  refine ⟨max (max (Mb ^ Ab) M₇) (max (4 * Ch ^ 2) 2), (le_max_right _ _).trans (le_max_right _ _),
    ?_⟩
  intro 𝔪 𝔟 h𝔪 h𝔟l h𝔟u
  have h𝔪2 : 2 ≤ 𝔪 := ((le_max_right _ _).trans (le_max_right _ _)).trans h𝔪
  have h𝔪0 : 0 < 𝔪 := by linarith
  have hAb0 : 0 < Ab := by linarith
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
  -- `𝔟 ≤ 𝔪²`
  have h𝔟sq : 𝔟 ≤ 𝔪 ^ 2 := by nlinarith
  have hlog𝔟 : Real.log 𝔟 ≤ 2 * Real.log 𝔪 := by
    have := Real.log_le_log h𝔟0 h𝔟sq
    rwa [Real.log_pow, Nat.cast_ofNat] at this
  have hpow𝔪 : ∀ e : ℝ, 0 ≤ e → e ≤ 1 / 4 → 𝔟 ^ e ≤ 𝔪 ^ (1 / 2 : ℝ) := by
    intro e he0 he
    calc 𝔟 ^ e ≤ (𝔪 ^ 2) ^ e := Real.rpow_le_rpow h𝔟0.le h𝔟sq he0
      _ = 𝔪 ^ (2 * e) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul h𝔪0.le]
          norm_num
      _ ≤ 𝔪 ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have hsq𝔪 : 𝔪 ^ (1 / 2 : ℝ) * 𝔪 ^ (1 / 2 : ℝ) = 𝔪 := by
    rw [← Real.rpow_add h𝔪0]
    norm_num
  refine ⟨hM𝔟, h6𝔟, ?_, ?_, ?_, ?_, (h₄ 𝔟 hM₄𝔟).2, ?_, ?_, ?_, ?_, ?_⟩
  · exact smooth_negpow h𝔟0 (by norm_num) (by norm_num; exact (h₁ 𝔟 hM₁𝔟).1)
  · unfold tStar
    exact smooth_negpow h𝔟0 (by norm_num) (by norm_num; exact (h₂ 𝔟 hM₂𝔟).1)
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
  · -- `B_c log 𝔪/𝔪 ≤ 𝔟^{−d/8}`
    have h1 := (h₇ 𝔪 (((le_max_right _ _).trans (le_max_left _ _)).trans h𝔪)).2
    have h2 := hpow𝔪 (dExp / 8) (by positivity) (by norm_num [dExp])
    have h3 : Bc * Real.log 𝔪 * 𝔟 ^ (dExp / 8) ≤ 𝔪 := by
      calc Bc * Real.log 𝔪 * 𝔟 ^ (dExp / 8) ≤ 𝔪 ^ (1 / 2 : ℝ) * 𝔪 ^ (1 / 2 : ℝ) :=
            mul_le_mul h1 h2 (Real.rpow_nonneg h𝔟0.le _) (Real.rpow_nonneg h𝔪0.le _)
        _ = 𝔪 := hsq𝔪
    have hp : 0 < 𝔟 ^ (dExp / 8) := Real.rpow_pos_of_pos h𝔟0 _
    rw [Real.rpow_neg h𝔟0.le, div_le_iff₀ h𝔪0, ← div_eq_inv_mul, le_div_iff₀ hp]
    exact h3
  · have h1 := (h₅ 𝔟 hM₅𝔟).1
    have hp : 0 < 𝔟 ^ (dExp / 8) := Real.rpow_pos_of_pos h𝔟0 _
    rw [Real.rpow_neg h𝔟0.le, ← div_eq_mul_inv, div_le_one hp]
    exact h1
  · -- `2C_h/𝔪 ≤ 𝔟^{−d/10⁴}`
    have h1 : 2 * Ch ≤ 𝔪 ^ (1 / 2 : ℝ) := by
      have h4 : 4 * Ch ^ 2 ≤ 𝔪 := ((le_max_left _ _).trans (le_max_right _ _)).trans h𝔪
      have h5 : (2 * Ch) ^ 2 ≤ (𝔪 ^ (1 / 2 : ℝ)) ^ 2 := by
        rw [← Real.sqrt_eq_rpow, Real.sq_sqrt h𝔪0.le]
        nlinarith
      exact (pow_le_pow_iff_left₀ (by positivity) (Real.rpow_nonneg h𝔪0.le _) (by norm_num)).1 h5
    have h2 := hpow𝔪 (dExp / 10000) (by positivity) (by norm_num [dExp])
    have hp : 0 < 𝔟 ^ (dExp / 10000) := Real.rpow_pos_of_pos h𝔟0 _
    rw [Real.rpow_neg h𝔟0.le, div_le_iff₀ h𝔪0, ← div_eq_inv_mul, le_div_iff₀ hp]
    calc 2 * Ch * 𝔟 ^ (dExp / 10000) ≤ 𝔪 ^ (1 / 2 : ℝ) * 𝔪 ^ (1 / 2 : ℝ) :=
          mul_le_mul h1 h2 hp.le (Real.rpow_nonneg h𝔪0.le _)
      _ = 𝔪 := hsq𝔪
  · exact smooth_negpow h𝔟0 (by positivity) (by rw [inv_div]; exact (h₆ 𝔟 hM₆𝔟).1)
  · have : dExp * 2 ≤ 1 := by norm_num [dExp]
    nlinarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ 𝔪)]


/-! ### The pathwise piece and the smoothing step -/

/-- The pathwise piece of the smooth step on the start event with the clean tests holds for
every symmetric adapted correction sequence. -/
theorem smPathE'_holds (aE cg Cg : ℝ) : SmPathStmtE' aE cg Cg := by
  intro haE hcg hCg
  obtain ⟨Ch, C'', 𝔪h, hCh, hclh⟩ := cl_heat cg Cg aE 31 hcg haE (by norm_num)
  refine ⟨16 * Ch, by positivity, ?_⟩
  intro CP Bs hCP hBs B₀ DS Ab aρ hB₀ hDS hAb haρ Ca Cs Bc hCa hCs hBc jmax
  refine ⟨1, 1, one_pos, one_pos, ?_⟩
  intro C ϑ hC hϑ hϑ1 L₀ hL₀
  obtain ⟨C₁, A₁, hC₁, hA₁, hstw⟩ := smoothWindow_stageStep
  obtain ⟨C₂, hC₂, hstw2⟩ := hstw Ab B₀ hAb (by linarith)
  obtain ⟨C₁', A₁', C₃, 𝔪c, hC₁', hA₁', hC₃, hclw⟩ :=
    smooth_cleanW aE cg Cg (B₀ + 1) aρ haE hcg (by linarith) haρ
  obtain ⟨𝔪e, h𝔪e, henv⟩ :=
    smoothWindow_env aE cg Cg haE hcg B₀ Ab aρ C ϑ (by linarith) hAb haρ (by linarith) hϑ
  obtain ⟨Mf, hMf1, hfin⟩ := smoothWindow_final
    (2 + C₂ * (1 + (B₀ + 1) * Ab) + C₃ * (1 + Ab) * (Ca + 5)) (max C'' 0 * Ab)
    (by have : 0 ≤ (B₀ + 1) * Ab := by positivity
        positivity)
    (mul_nonneg (le_max_right _ _) (by linarith))
  obtain ⟨𝔪n, h𝔪n, hnum⟩ := smooth_numbers Ab ϑ Ch Bc Ca cg Mf hAb hϑ hCh hBc hCa hcg
  have hc8 : 0 < min (1 / 40 : ℝ) (min 1 cg / 8) :=
    lt_min (by norm_num) (by have := lt_min one_pos hcg; positivity)
  obtain ⟨Y₀, hY₀1, hY₀⟩ := smooth_Ysmall (max C Cs) _ (by positivity) hc8
  obtain ⟨𝔪y, h𝔪y, hlargeY⟩ := typicalImproveSteps_largeY aE haE Y₀
  refine ⟨4 * (max A₁ A₁' + aρ + 40), max (max (max 𝔪h 𝔪c) (max 𝔪e 𝔪n))
    (max 𝔪y (8000 / 3 * (4 / cg + 1) ^ 18 + 2 * C₁ * (4 / cg + 1) ^ A₁ + 2 * C₁' + 3)), ?_⟩
  intro 𝔪 𝔟 h𝔪 h𝔟0 h𝔟2 h𝔪𝔟 l _ hev hl32 hlB E hE m hm hgapR n Ωs _ P _ g hg N k hdiv ℰ hs hme
  dsimp only
  intro ω j hj hω htests hjoin
  have hmx : ∀ a b c d e f : ℝ, max (max (max a b) (max c d)) (max e f) ≤ 𝔪 →
      a ≤ 𝔪 ∧ b ≤ 𝔪 ∧ c ≤ 𝔪 ∧ d ≤ 𝔪 ∧ e ≤ 𝔪 ∧ f ≤ 𝔪 := by
    intro a b c d e f h
    simp only [max_le_iff] at h
    exact ⟨h.1.1.1, h.1.1.2, h.1.2.1, h.1.2.2, h.2.1, h.2.2⟩
  obtain ⟨h𝔪h, h𝔪c, h𝔪e', h𝔪n', h𝔪y', hKbig⟩ := hmx _ _ _ _ _ _ h𝔪
  obtain ⟨hEnv, hL𝔪, hL𝔟, h𝔪b, -⟩ := henv 𝔪 𝔟 h𝔪e' h𝔟0 h𝔟2 h𝔪𝔟 l hl32 hlB E hE m hm hgapR
  have h𝔪0 : 0 < 𝔪 := by linarith [hEnv.h𝔪]
  have h𝔪1 : 1 ≤ 𝔪 := by linarith [hEnv.h𝔪]
  have hl4 : 𝔪 ^ 4 ≤ (l : ℝ) := (pow_le_pow_right₀ h𝔪1 (by norm_num)).trans hl32
  obtain ⟨hYY₀, hY1, hYlog, -, -⟩ := hlargeY 𝔪 h𝔪y' l hl4 E hE m hm
  obtain ⟨hM𝔟, h6𝔟, hϑ40, hT, h7ξ, hw, hAbl, hBcl, hCa5, hChm', hQd, hs₀m⟩ :=
    hnum 𝔪 𝔟 h𝔪n' h𝔪b h𝔟2
  have h𝔟1 : 1 ≤ 𝔟 := by linarith
  have hY0 : 0 < m.im := by linarith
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
  -- the smallness in `Y`
  have hYs := hY₀ m.im hYY₀
  have hYp : 0 ≤ m.im ^ (-(0.15 : ℝ)) := Real.rpow_nonneg hY0.le _
  have hCsY : Cs * m.im ^ (-(0.15 : ℝ)) ≤ min (1 / 40) (min 1 cg / 8) :=
    (mul_le_mul_of_nonneg_right (le_max_right _ _) hYp).trans hYs
  have hΔ : C * m.im ^ (-(0.15 : ℝ)) + 𝔟 ^ (-ϑ) ≤ 1 / 20 := by
    have := (mul_le_mul_of_nonneg_right (le_max_left C Cs) hYp).trans (hYs.trans (min_le_left _ _))
    linarith
  -- the side
  have hL1 : 1 ≤ (l : ℝ) ^ 2 := one_le_pow₀ hl1
  have hK0 : 0 < 4 / cg + 1 := by positivity
  have hKA : 0 ≤ 2 * C₁ * (4 / cg + 1) ^ A₁ := by
    have := Real.rpow_nonneg hK0.le A₁
    have : (0 : ℝ) ≤ 2 * C₁ := by linarith only [hC₁]
    positivity
  have hK18 : 8000 / 3 ≤ 8000 / 3 * (4 / cg + 1) ^ 18 :=
    le_mul_of_one_le_right (by norm_num) (one_le_pow₀ (by
      have : 0 ≤ 4 / cg := by positivity
      linarith only [this]))
  have hK1 : 8000 / 3 * (4 / cg + 1) ^ 18 < (l : ℝ) ^ 2 := by
    linarith only [hKbig, hL𝔪, hKA, hC₁']
  have hK2 : 2 * C₁ * (4 / cg + 1) ^ A₁ < (l : ℝ) ^ 2 := by
    linarith only [hKbig, hL𝔪, hK18, hC₁']
  have hK1' : 8000 / 3 * (1 : ℝ) ^ 18 < (l : ℝ) ^ 2 := by
    rw [one_pow, mul_one]; linarith only [hK18, hK1]
  have hK2' : 2 * C₁' * (1 : ℝ) ^ A₁' < (l : ℝ) ^ 2 := by
    rw [Real.one_rpow, mul_one]; linarith only [hKbig, hL𝔪, hK18, hKA]
  -- the mesh
  have hAg : 4 * (A₁ + aρ + 40) ≤ 4 * (max A₁ A₁' + aρ + 40) := by
    have := le_max_left A₁ A₁'; linarith
  have hAg' : 4 * (A₁' + aρ + 40) ≤ 4 * (max A₁ A₁' + aρ + 40) := by
    have := le_max_right A₁ A₁'; linarith
  have hmeshS : g.mesh ≤ ((l : ℝ) ^ 2) ^ (-(4 * (A₁ + aρ + 40))) :=
    hg.trans (Real.rpow_le_rpow_of_exponent_le hL1 (by linarith))
  have hmeshC : (truncNodes g (k 0)).mesh ≤ ((l : ℝ) ^ 2) ^ (-(4 * (A₁' + aρ + 40))) :=
    (smooth_truncMesh g (k 0)).trans (hg.trans (Real.rpow_le_rpow_of_exponent_le hL1
      (by linarith)))
  have hAg0 : 4 ≤ 4 * (max A₁ A₁' + aρ + 40) := by
    have := le_max_left A₁ A₁'; linarith
  have hmesh1 : g.mesh ≤ 1 :=
    hg.trans (Real.rpow_le_one_of_one_le_of_nonpos hL1 (by linarith))
  have hmesh0 : 0 ≤ g.mesh :=
    Real.iSup_nonneg fun k => sub_nonneg.2 (g.strictMono (Fin.castSucc_lt_succ (i := k))).le
  -- the division and the clean grid
  have hk0n : k 0 ≤ n := (hdiv.1.monotone (Nat.zero_le N)).trans hdiv.2.1
  have hlastC : (truncNodes g (k 0)).time (Fin.last (min (k 0) n)) ≤ 1 * Real.log 𝔪 := by
    rw [smooth_truncLast g hk0n, hdiv.2.2.1, one_mul]; exact hs₀m
  obtain ⟨he8, he2, he2'⟩ := smooth_expRpow h𝔟0
  have hε1 : (Ca + 5) * Real.exp (-(dExp * Real.log 𝔟 / 2) / 4) ≤ 1 := by rw [he8]; exact hCa5
  -- the heat bound
  have hChm : Ch / 𝔪 ≤ Real.sqrt (Real.exp (-(dExp / 5000 * Real.log 𝔟 + 1))) := by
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
    rw [he, Real.le_sqrt (by positivity) (by positivity)]
    have h1 : Ch / 𝔪 ≤ 𝔟 ^ (-(dExp / 10000)) / 2 := by
      have : 2 * Ch / 𝔪 = 2 * (Ch / 𝔪) := by ring
      linarith only [this, hChm']
    have h2 : 0 ≤ Ch / 𝔪 := by positivity
    have h3 : (Ch / 𝔪) ^ 2 ≤ (𝔟 ^ (-(dExp / 10000)) / 2) ^ 2 := pow_le_pow_left₀ h2 h1 2
    have h4 : 0 ≤ (𝔟 ^ (-(dExp / 10000))) ^ 2 := sq_nonneg _
    have h5 : (𝔟 ^ (-(dExp / 10000)) / 2) ^ 2 = 1 / 4 * (𝔟 ^ (-(dExp / 10000))) ^ 2 := by ring
    have h6 := mul_le_mul_of_nonneg_right he1 h4
    linarith only [h3, h5, h6]
  have hcard : (Fintype.card (Site l) : ℝ) = (l : ℝ) ^ 2 := typicalImproveSteps_card
  obtain ⟨hlv1, hlv2, hlv3⟩ := smooth_levels h6𝔟 hL𝔟 hAg0 hg h7ξ
  have hkey := fun (sI I : ℕ) (h1 : sI ≤ j + 1) (h2 : k sI ≤ I) (h3 : I ≤ k (sI + 1))
      (h4 : sI = j + 1 → I = k sI) (h5 : ∀ i', k 0 ≤ i' → i' < I →
        scalarField_Ord E 𝔪 𝔟 CP Bs C ϑ m
          (stageDataE E 𝔪 𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) m g ℰ k ω i') (gridTime g i')) =>
    smooth_target (κs := ((l : ℝ) ^ 2) ^ (-(2 : ℝ)) + C₂ * (1 + Real.log l) *
        Real.sqrt (𝔟 ^ (-(dExp / 12))))
      (κc := ((l : ℝ) ^ 2) ^ (-(2 : ℝ)) + C₃ * (1 + Real.log 𝔪) *
        Real.sqrt ((Ca + 5) * Real.exp (-(dExp * Real.log 𝔟 / 2) / 4)))
      hEnv hs hdiv hL₀ hmesh1 hl32 hY1 hΔ hCsY hCs hT hw
      (by rw [he2']; exact hYlog.trans (hlog𝔪.trans hAbl))
      (by
        rw [he2, div_le_iff₀ (lt_min one_pos hcg)]
        linarith)
      (by
        rw [he8]
        exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hYlog hBc.le)
          h𝔪0.le).trans hBcl)
      hCa hEnv.hfree (by linarith)
      (fun q i O h1 h2 h3 h4 h5 h6 hO => hstw2 l E 𝔪 𝔟 CP Bs C ϑ cg Cg aρ m g ℰ k ω q i O hEnv
        haρ hK1 hK2 hmeshS h𝔪𝔟 hs hdiv.1 h1 h2 h3 h4 h5 h6 hO)
      (fun i X hi hgood hd hJ hX => hclw 𝔪 h𝔪c l hl4 hlB E hE m hm hEnv.hfree 1 le_rfl hK1'
        hK2' (min (k 0) n) (truncΩ Ωs (k 0)) (truncNodes g (k 0)) hlastC hmeshC
        (truncSpace (k 0) ω) i _ hi hgood hd hJ hε1 X hX)
      (fun i hi hd => (smoothWindow_steps g ω h𝔪1 hL1 hK0 (by linarith) hA₁ haρ hK1 hK2 hmeshS i
        hi hd).1)
      (fun r d h1 h2 h3 h4 h5 h6 h7 h8 =>
        (hclh 𝔪 h𝔪h l hl4 E hE m hm hEnv.hfree r d h1 h2 h3 h4 h5 h6 h7 h8).2)
      hCh hChm hCP (by positivity) (by positivity)
      (fun t ht1 ht2 => by
        have hτ : 𝔟 ^ (-(dExp / 100)) + (Fintype.card (Site l) : ℝ) *
            ((l : ℝ) ^ 2) ^ (-(4 : ℝ)) ≤ 2 * 𝔟 ^ (-(dExp / 100)) := by
          rw [hcard]; linarith
        have hκ := smooth_kappa (C₂ := C₂) (C₃ := C₃) (Ca := Ca) h𝔟1 hL𝔟 hlogl0 hlogl hlogm0
          hlog𝔪 hC₂.le hC₃.le hCa.le (by linarith) hAb
        rw [← he8] at hκ
        have hμ : 6 * (Fintype.card (Site l) : ℝ) ^ 2 * g.mesh ≤ 𝔟 ^ (-(dExp / 100)) := by
          rw [hcard]; exact hlv3
        exact hfin 𝔟 hM𝔟 t _ _ _ _ _ ht1 ht2 (by positivity) hτ (by positivity) hκ
          (by have := Real.rpow_nonneg h𝔟0.le (-bjExp)
              have := Real.rpow_nonneg h𝔟0.le (-(bcExp - 50 * kwExp))
              unfold tStar; positivity) hlv2
          (by positivity) hμ (by positivity) (smooth_ceil hlogm0 hlog𝔪))
      hω htests (fun j' h => ⟨(hjoin j' h).1, (hjoin j' h).2.1⟩) hj h1 h2 h3 h4 h5
  refine ⟨fun i hi0 hij hOrd' _ => ?_, fun j' hj'1 hj'j hOrd' _ => ?_⟩
  · obtain ⟨h1, h2⟩ := smooth_lastJoin_mem hdiv.1 hi0
    have h := hkey (lastJoin k i) i (smooth_lastJoin_le hdiv.1 hi0 hij) h1 h2.le
      (fun hq => by rw [hq] at h1 ⊢; omega) hOrd'
    rwa [stageRunDataE_eq_data E 𝔪 𝔟 _ m g ℰ k hdiv.1 ω _ i h1 h2] at h
  · obtain ⟨j'', rfl⟩ : ∃ j'', j' = j'' + 1 := ⟨j' - 1, by omega⟩
    have h := hkey j'' (k (j'' + 1)) (by omega) (hdiv.1.monotone (Nat.le_succ _)) le_rfl
      (fun h => by omega) hOrd'
    rwa [stageRunDataE_eq_pre] at h


end Anderson2D.Stage
