module

public import AndersonEdge.Discard.High

/-!
# The pairings of positive order

§37.3 [sub:discard-3]: the squared Hilbert–Schmidt norm of `A_l(Y, X)` relative to `H'²`,
`H' = κ₀(uβ_s)^{1/200} + h`, for `l ≥ 1`.
-/

@[expose] public section

open Matrix MeasureTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Probe Anderson2D.Resp

noncomputable section

namespace AndersonEdge

/-! ### One state -/

section State

variable {l : ℕ} [NeZero l]

private theorem pairDecay_hsSq_nonneg {ι κ : Type*} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℂ) :
    0 ≤ hsSq A :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- `‖A_j(Y, X)‖²_HS` is smooth at a state of the root domain. -/
private theorem pairDecay_smooth {H0 : Matrix (Site l) (Site l) ℂ} {E γ s : ℝ} {Z : Site l → ℝ}
    (hH : RealSym H0) (hγ : 0 < γ) (hp : (Z, s) ∈ rootDomain' H0 E γ) (φ : Site l → ℝ) (j : ℕ)
    {κ ι : Type} [Fintype κ] [Fintype ι] (Y : Matrix (Site l) κ ℝ) (X : Matrix (Site l) ι ℝ) :
    SmoothAt H0 E γ (fun d => hsSq (pairMat d φ j Y X)) Z s := by
  have h : ∀ (im : Bool) (k : κ) (i : ι), ContDiffAt ℝ 3
      (fun p => partC im (srcPair (stateData' H0 E γ p) φ j false (colC Y k) (colC X i)))
        (Z, s) := fun im k i =>
    (out_smooth hH hγ hp φ j false im (colC Y k) (colC X i) 1 1).2.2.1
  have e : (fun p => hsSq (pairMat (stateData' H0 E γ p) φ j Y X)) = fun p => ∑ k, ∑ i,
      (partC false (srcPair (stateData' H0 E γ p) φ j false (colC Y k) (colC X i)) ^ 2 +
        partC true (srcPair (stateData' H0 E γ p) φ j false (colC Y k) (colC X i)) ^ 2) := by
    funext p
    unfold hsSq
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
    simp only [pairMat, Matrix.of_apply, partC, Bool.false_eq_true, ite_false, ite_true]
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  unfold SmoothAt
  rw [e]
  exact ContDiffAt.sum fun k _ => ContDiffAt.sum fun i _ =>
    ((h false k i).pow 2).add ((h true k i).pow 2)

/-- `h ≤ H` at a state. -/
private theorem pairDecay_compH_ge {H0 : Matrix (Site l) (Site l) ℂ} {E γ : ℝ} (hγ : 0 < γ)
    (p : (Site l → ℝ) × ℝ) {κ₀ lam h : ℝ} (hκ : 0 < κ₀) :
    h ≤ compH κ₀ lam h (stateData' H0 E γ p) := by
  have h1 : 0 < (stateData' H0 E γ p).m := by
    simp only [stateData']; exact one_div_pos.2 hγ
  have h2 : 0 < (stateData' H0 E γ p).β := by
    simp only [stateData']; exact mul_pos hγ (Real.exp_pos _)
  unfold compH regOf
  have : 0 ≤ κ₀ * ((stateData' H0 E γ p).m * (stateData' H0 E γ p).β) ^ lam := by positivity
  linarith

/-- At a state the comparison function with the amplitude `e^K` is `e^{K − λs} + h`, since
`uβ_s = e^{−s}`. -/
private theorem pairDecay_compH_exp {H0 : Matrix (Site l) (Site l) ℂ} {E γ : ℝ} (hγ : 0 < γ)
    (Z : Site l → ℝ) (s K lam h : ℝ) :
    compH (Real.exp K) lam h (stateData' H0 E γ (Z, s)) = Real.exp (K - lam * s) + h := by
  have h1 : (stateData' H0 E γ (Z, s)).m * (stateData' H0 E γ (Z, s)).β = Real.exp (-s) := by
    simp only [stateData', remVar]
    field_simp
  unfold compH regOf
  rw [h1, ← Real.exp_mul, ← Real.exp_add, show K + -s * lam = K - lam * s by ring]

end State

/-- The drift of `‖A_j(Y, X)‖²/H'²`, §37.3 [sub:discard-3], for `j ≥ 1`: the damping is at least
`.99`, and the bracket is at most `C/u` under a fixed bound, when the products of the outputs of
`Y` and `X` are at most `(MH')²`. The numbers of columns do not enter. -/
theorem pair_drift (KV KJ : ℝ) (m ν : ℕ) (gp : GuardPar) (sc : Schedule) (δ Amin : ℝ)
    (hsc : sc.Valid δ Amin) (hq : 0 ≤ gp.q ∧ gp.q < 1) (hk : m + 3 ≤ sc.k) (M : ℝ) (hM : 1 ≤ M) :
    ∃ C : ℝ, 0 < C ∧ ∀ (l : ℕ) [NeZero l]
    (H0 : Matrix (Site l) (Site l) ℂ) (E γ s : ℝ) (Z : Site l → ℝ) (G : Spatial.CellGrid l),
    SrcNode gp sc KV KJ ν H0 E γ s Z G → ∀ d, d = stateData' H0 E γ (Z, s) →
    ∀ φ : Site l → ℝ, IsLip φ → ∀ (κ ι : Type) [Fintype κ] [Fintype ι]
      (Y : Matrix (Site l) κ ℝ) (X : Matrix (Site l) ι ℝ) (κ₀ h : ℝ), 0 < κ₀ → 0 < h →
      (∑ a ∈ Finset.range (m + 1), (sumN d φ a Y + sumS d φ a Y)) *
          (∑ a ∈ Finset.range (m + 1), (sumN d φ a X + sumS d φ a X)) ≤
        (M * compH κ₀ (1 / 200) h d) ^ 2 → ∀ j, 1 ≤ j → j ≤ m →
      hsSq (pairMat d φ j Y X) ≤ 4 * compH κ₀ (1 / 200) h d ^ 2 →
      genAt H0 E γ (fun d' => hsSq (pairMat d' φ j Y X) / compH κ₀ (1 / 200) h d' ^ 2) Z s ≤
          -(99 / 100) * (hsSq (pairMat d φ j Y X) / compH κ₀ (1 / 200) h d ^ 2) + C * √γ ∧
        bracketAt H0 E γ (fun d' => hsSq (pairMat d' φ j Y X) / compH κ₀ (1 / 200) h d' ^ 2) Z s ≤
          C * γ := by
  choose! Cf hCf HR using fun (j : ℕ) (hj : j ≤ m) =>
    hsSq_rate KV KJ j ν gp sc δ Amin hsc hq (by omega)
  obtain ⟨CS, hCS⟩ : ∃ CS, CS = ∑ a ∈ Finset.range (m + 1), Cf a := ⟨_, rfl⟩
  have hle : ∀ j ≤ m, Cf j ≤ CS := fun j hj => hCS ▸
    Finset.single_le_sum (f := Cf)
      (fun a ha => (hCf a (Nat.lt_succ_iff.1 (Finset.mem_range.1 ha))).le)
      (Finset.mem_range.2 (Nat.lt_succ_iff.2 hj))
  have hCS0 : 0 < CS := (hCf 0 (Nat.zero_le _)).trans_le (hle 0 (Nat.zero_le _))
  have hM0 : 0 < M := by linarith
  refine ⟨CS * (4 * M ^ 2 + 2 * M), by positivity, ?_⟩
  intro l _ H0 E γ s Z G hN d hd φ hφ κ ι _ _ Y X κ₀ h hκ hh hP j hj1 hj2 hA
  have hγ := hN.width
  have h1 := pairDecay_smooth (E := E) hN.sym hγ.1 hN.dom φ j Y X
  obtain ⟨h2, h3⟩ := HR j hj2 l H0 E γ s Z G hN d hd φ hφ κ ι Y X
  have hC := hle j hj2
  have hC0 := hCf j hj2
  obtain ⟨-, -, q3, q4⟩ := quot_rate (κ₀ := κ₀) (lam := 1 / 200) (h := h) hγ.1 h1
    (fun d' => pairDecay_hsSq_nonneg _) hκ (by norm_num) hh d hd
  have hH0 : 0 < compH κ₀ (1 / 200) h d := by
    rw [hd]; exact hh.trans_le (pairDecay_compH_ge hγ.1 _ hκ)
  obtain ⟨Hc, hHc⟩ : ∃ x, x = compH κ₀ (1 / 200) h d := ⟨_, rfl⟩
  rw [← hHc] at hP hA q3 q4 hH0 ⊢
  obtain ⟨D, hD⟩ : ∃ x, x = hsSq (pairMat d φ j Y X) := ⟨_, rfl⟩
  have hD0 : 0 ≤ D := hD ▸ pairDecay_hsSq_nonneg _
  rw [← hD] at h2 h3 hA q3 ⊢
  have mono : ∀ (f g : ℕ → ℝ), (∀ a, 0 ≤ f a) → (∀ a, 0 ≤ g a) →
      ∑ a ∈ Finset.range (j + 1), f a ≤ ∑ a ∈ Finset.range (m + 1), (f a + g a) := by
    intro f g hf hg
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
      fun a _ _ => hf a).trans (Finset.sum_le_sum fun a _ => by linarith [hg a])
  have nN : ∀ {ι' : Type} [Fintype ι'] (W : Matrix (Site l) ι' ℝ) a, 0 ≤ sumN d φ a W :=
    fun W a => (sumSe_bounds d φ a le_rfl W).1
  have nS : ∀ {ι' : Type} [Fintype ι'] (W : Matrix (Site l) ι' ℝ) a, 0 ≤ sumS d φ a W :=
    fun W a => (sumSe_bounds d φ a le_rfl W).2.1
  have e1 : (∑ a ∈ Finset.range (j + 1), sumN d φ a Y) *
      (∑ a ∈ Finset.range (j + 1), sumN d φ a X) ≤ (M * Hc) ^ 2 :=
    le_trans (mul_le_mul (mono _ _ (nN Y) (nS Y)) (mono _ _ (nN X) (nS X))
      (Finset.sum_nonneg fun a _ => nN X a)
      (Finset.sum_nonneg fun a _ => add_nonneg (nN Y a) (nS Y a))) hP
  have e2 : (∑ a ∈ Finset.range (j + 1), sumS d φ a Y) *
      (∑ a ∈ Finset.range (j + 1), sumS d φ a X) ≤ (M * Hc) ^ 2 := by
    refine le_trans (mul_le_mul (mono _ _ (nS Y) (nN Y)) (mono _ _ (nS X) (nN X))
      (Finset.sum_nonneg fun a _ => nS X a)
      (Finset.sum_nonneg fun a _ => add_nonneg (nS Y a) (nN Y a))) (le_of_eq_of_le ?_ hP)
    simp only [add_comm (sumS d φ _ _)]
  have e3 : √D ≤ 2 * Hc := (Real.sqrt_le_left (by positivity)).2 (hA.trans_eq (by ring))
  have e4 : √((∑ a ∈ Finset.range (j + 1), sumN d φ a Y) *
      ∑ a ∈ Finset.range (j + 1), sumN d φ a X) ≤ M * Hc :=
    (Real.sqrt_le_left (by positivity)).2 e1
  have hsγ : γ ≤ √γ := by
    refine Real.le_sqrt_of_sq_le ?_
    nlinarith [hγ.1, hγ.2]
  have hγ0 := hγ.1
  have hS0 : 0 ≤ (∑ a ∈ Finset.range (j + 1), sumS d φ a Y) *
      ∑ a ∈ Finset.range (j + 1), sumS d φ a X :=
    mul_nonneg (Finset.sum_nonneg fun a _ => nS Y a) (Finset.sum_nonneg fun a _ => nS X a)
  constructor
  · refine q3.trans ?_
    have e5 : genAt H0 E γ (fun d' => hsSq (pairMat d' φ j Y X)) Z s ≤
        -(j : ℝ) * D + CS * √γ * (2 * M + M ^ 2) * Hc ^ 2 := by
      refine h2.trans ?_
      have a1 : Cf j * √γ * (√D * √((∑ a ∈ Finset.range (j + 1), sumN d φ a Y) *
          ∑ a ∈ Finset.range (j + 1), sumN d φ a X)) ≤ CS * √γ * (2 * Hc * (M * Hc)) := by
        gcongr
      have a2 : Cf j * γ * ((∑ a ∈ Finset.range (j + 1), sumS d φ a Y) *
          ∑ a ∈ Finset.range (j + 1), sumS d φ a X) ≤ CS * √γ * (M * Hc) ^ 2 := by
        gcongr
      linarith
    have hj1' : (1 : ℝ) ≤ j := by exact_mod_cast hj1
    have e6 : genAt H0 E γ (fun d' => hsSq (pairMat d' φ j Y X)) Z s / Hc ^ 2 ≤
        -(j : ℝ) * (D / Hc ^ 2) + CS * √γ * (2 * M + M ^ 2) := by
      rw [div_le_iff₀ (by positivity)]
      refine e5.trans (le_of_eq ?_)
      field_simp
    have e7 : 0 ≤ D / Hc ^ 2 := by positivity
    have e8 : 0 ≤ CS * √γ * M ^ 2 := by positivity
    have e9 : (1 : ℝ) * (D / Hc ^ 2) ≤ j * (D / Hc ^ 2) := by gcongr
    linarith
  · rw [q4, div_le_iff₀ (by positivity)]
    refine h3.trans ?_
    calc _ ≤ CS * γ * (4 * Hc ^ 2 * (M * Hc) ^ 2) := by gcongr
      _ = CS * (4 * M ^ 2) * γ * Hc ^ 4 := by ring
      _ ≤ _ := by
          gcongr
          linarith

/-! ### Exits and nodes along a leg -/

section Tools

variable {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

/-- The first exit from a test, together with a given stop. -/
private theorem pairDecay_exit (L : Leg l n Ωs) {τ : GridSpace (Site l) n Ωs → ℕ}
    (hτ : L.IsStop τ) (hle : ∀ ω, τ ω ≤ L.nT) (js : ℕ)
    (bad : ℕ → GridSpace (Site l) n Ωs → Prop)
    (hb : ∀ j, js ≤ j → MeasurableSet[gridPast (L.k₀ + j)] {ω | bad j ω}) :
    ∃ σ : GridSpace (Site l) n Ωs → ℕ, L.IsStop σ ∧ (∀ ω, σ ω ≤ τ ω) ∧
      (∀ ω j, js ≤ j → j < σ ω → ¬ bad j ω) ∧
      ∀ ω j, j ≤ τ ω → (∀ i, js ≤ i → i < j → ¬ bad i ω) → j ≤ σ ω := by
  have hm := firstBad_measurable (gridPast (ι := Site l) (Ωs := Ωs)) gridPast_mono
    (fun j ω => js ≤ j ∧ bad j ω) L.nT L.k₀ (fun j => by
      by_cases h : js ≤ j
      · simpa [h] using hb j h
      · simp [h])
  refine ⟨fun ω => min (τ ω) (firstBad (fun j ω => js ≤ j ∧ bad j ω) L.nT ω),
    ⟨fun j => ?_, fun ω => (Nat.add_le_add_left (min_le_left _ _) _).trans (hτ.2 ω)⟩,
    fun ω => min_le_left _ _, fun ω j h1 h2 h3 => ?_, fun ω j h1 h2 => ?_⟩
  · have h : {ω | min (τ ω) (firstBad (fun j ω => js ≤ j ∧ bad j ω) L.nT ω) ≤ j} =
        {ω | τ ω ≤ j} ∪ {ω | firstBad (fun j ω => js ≤ j ∧ bad j ω) L.nT ω ≤ j} := by
      ext ω; simp [min_le_iff]
    rw [h]
    exact MeasurableSet.union (hτ.1 j) (hm j)
  · have h4 := (firstBad_le_iff (fun j ω => js ≤ j ∧ bad j ω) L.nT ω j).2
      (Or.inr ⟨j, le_rfl, (h2.le.trans (min_le_left _ _)).trans (hle ω), h1, h3⟩)
    have h5 := lt_of_lt_of_le h2 (min_le_right _ _)
    omega
  · refine le_min h1 ?_
    by_contra h3
    rcases (firstBad_le_iff (fun j ω => js ≤ j ∧ bad j ω) L.nT ω _).1 le_rfl with
      h4 | ⟨i, h4, -, h5⟩
    · have := hle ω
      omega
    · exact h2 i h5.1 (by omega) h5.2

/-- The first node of a test. -/
private theorem pairDecay_first {p : ℕ → Prop} {js j : ℕ} (h1 : js ≤ j) (h2 : p j) :
    ∃ i, js ≤ i ∧ i ≤ j ∧ p i ∧ ∀ i', js ≤ i' → i' < i → ¬ p i' := by
  classical
  have h : ∃ i, js ≤ i ∧ p i := ⟨j, h1, h2⟩
  exact ⟨Nat.find h, (Nat.find_spec h).1, Nat.find_min' h ⟨h1, h2⟩, (Nat.find_spec h).2,
    fun i' h3 h4 h5 => Nat.find_min h h4 ⟨h3, h5⟩⟩

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The alive flag at an earlier node, from the stop. -/
private theorem pairDecay_alive_le {L : Leg l n Ωs} {τ : GridSpace (Site l) n Ωs → ℕ}
    (h : L.AliveBefore τ) {ω : GridSpace (Site l) n Ωs} {i j : ℕ} (h1 : i ≤ j) (h2 : j ≤ τ ω)
    (h3 : (L.st ω j).1 = true) : (L.st ω i).1 = true := by
  rcases h1.lt_or_eq with h4 | h4
  · exact (h ω i (h4.trans_le h2)).1
  · rw [h4]; exact h3

omit [∀ k, MeasurableSpace (Ωs k)] in
private theorem pairDecay_time_mono (L : Leg l n Ωs) {i j : ℕ} (h : i ≤ j) : L.t i ≤ L.t j :=
  L.g.strictMono.monotone (Fin.mk_le_mk.2 (min_le_min_right n (Nat.add_le_add_left h _)))

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The state data at a node are the data of the matrix, the potential and the time there. -/
private theorem pairDecay_dat (L : Leg l n Ωs) (ω : GridSpace (Site l) n Ωs) (j : ℕ) :
    L.dat ω j = stateData' (L.H0 ω) L.E L.γ ((L.st ω j).2, L.t j) := by
  rw [Run.dat]

/-- The hypotheses of the rates, the capped state and the time at a node before the stop. -/
private theorem pairDecay_node {c : LegLow} {S : LegStop} {low : Finset ℕ} (hS : S.Ok low)
    {KV KJ ε N0 AF Dt : ℝ} {ν : ℕ} {L : Leg l n Ωs} (hL : L.Adm c ε N0 AF Dt)
    {τ : GridSpace (Site l) n Ωs → ℕ} (hτ : SrcStop S KV KJ ν L τ) {ω : GridSpace (Site l) n Ωs}
    {j : ℕ} (hj : j < τ ω) :
    SrcNode S.gp S.sc KV KJ ν (L.H0 ω) L.E L.γ (L.t j) (L.st ω j).2 (L.Gs j) ∧
      CappedPt (L.H0 ω) L.E L.γ S.gp.q ((l : ℝ) ^ 2) (L.st ω j).2 (L.t j) ∧
      0 ≤ L.t j ∧ L.t j ≤ 1 + Real.log ((l : ℝ) ^ 2) := by
  have h1 := hτ.node hL hj
  have h2 := (leg_capped hS).2 l n Ωs L ω j (hτ.alive ω j hj).2
  rw [hτ.gp_eq] at h2
  refine ⟨h1, h2, h1.time, le_trans ?_ hL.time⟩
  exact L.g.strictMono.monotone (Fin.mk_le_mk.2 (by rw [min_self]; exact min_le_right _ _))

/-- The sizes of the leg in the form of the caps. -/
private theorem pairDecay_sizes {c : LegLow} {ε N0 AF Dt : ℝ} (hε : 0 < ε) {L : Leg l n Ωs}
    (hL : L.Adm c ε N0 AF Dt) (hp : L.p = pVol l) : 0 < L.γ ∧ L.γ ≤ 1 ∧ L.γ * L.uSize = 1 ∧
      1 ≤ L.uSize ∧ 1 / L.γ ≤ (l : ℝ) ^ 2 ∧ 1 ≤ (l : ℝ) ^ 2 ∧ L.uSize ≤ (l : ℝ) ^ 2 ∧
      Real.exp (L.p - 1) = (l : ℝ) ^ 2 ∧ L.uSize ≤ Real.exp L.p ∧ N0 ≤ L.Ng ∧
      (l : ℝ) ^ 2 ≤ L.Ng := by
  obtain ⟨g1, g2, g3, g4, g5⟩ := hL.grid
  have hu : 1 ≤ L.uSize := by
    unfold Leg.uSize
    rw [le_div_iff₀ g1]
    linarith
  obtain ⟨-, h2, -⟩ := Leg.sizes hε L hL
  have h3 : L.uSize ≤ (l : ℝ) ^ 2 := le_trans (by nlinarith) h2
  have h4 : 1 ≤ (l : ℝ) ^ 2 := hu.trans h3
  have h5 : Real.exp (L.p - 1) = (l : ℝ) ^ 2 := by
    rw [hp]
    unfold pVol
    rw [add_sub_cancel_left, Real.exp_log (by linarith)]
  refine ⟨g1, g2, mul_one_div_cancel g1.ne', hu, h3, h4, h3, h5, ?_, g4, ?_⟩
  · exact h3.trans (h5 ▸ Real.exp_le_exp.2 (by linarith))
  · exact g5.1

private theorem pairDecay_adm {c : LegLow} {ε N0 N0' AF Dt : ℝ} {L : Leg l n Ωs}
    (h : L.Adm c ε N0 AF Dt) (hN : N0' ≤ N0) : L.Adm c ε N0' AF Dt := by
  obtain ⟨g1, g2, g3, g4, g5⟩ := h.grid
  exact { h with grid := ⟨g1, g2, g3, hN.trans g4, g5⟩ }

/-! ### Numbers -/

/-- `e^p = eV` for `e^{p−1} = V`. -/
private theorem pairDecay_exp_p {p V : ℝ} (hp : Real.exp (p - 1) = V) :
    Real.exp p = Real.exp 1 * V := by
  rw [← hp, ← Real.exp_add, add_sub_cancel]

/-- `e^{−x} ≥ 1/(3V)` for `x ≤ p` and `e^{p−1} = V`. -/
private theorem pairDecay_floor_ge {p V x : ℝ} (hV : 0 < V) (hp : Real.exp (p - 1) = V)
    (hx : x ≤ p) : 1 / (3 * V) ≤ Real.exp (-x) := by
  have h1 : Real.exp (-p) ≤ Real.exp (-x) := Real.exp_le_exp.2 (by linarith)
  refine le_trans ?_ h1
  rw [Real.exp_neg, pairDecay_exp_p hp, ← one_div]
  have h4 : Real.exp 1 ≤ 3 := Real.exp_one_lt_three.le
  gcongr

/-- The amplitude `κ₀ ≤ e^{C_rp}` is at most `(3V)^{C_r}`. -/
private theorem pairDecay_amp_le {p V Cr κ₀ : ℝ} (hV : 0 < V) (hp : Real.exp (p - 1) = V)
    (hCr : 0 ≤ Cr) (h : κ₀ ≤ Real.exp (Cr * p)) : κ₀ ≤ (3 * V) ^ Cr := by
  have h2 : Real.exp p ≤ 3 * V := by
    rw [pairDecay_exp_p hp]
    exact mul_le_mul_of_nonneg_right Real.exp_one_lt_three.le hV.le
  refine h.trans ?_
  rw [mul_comm, Real.exp_mul]
  exact Real.rpow_le_rpow (Real.exp_pos _).le h2 hCr

/-- The failure of one damped test with oscillation `1/2` and bracket `C/u`. -/
private theorem pairDecay_fail {C g u Ng v : ℝ} (hC : 0 < C) (hg : 0 < g) (hgu : g * u = 1)
    (hN : u ≤ Ng) (hv : 0 ≤ v) (hu : 0 < u) :
    (2 + 2 * v) * (2 * Real.exp (-((1 / 2) ^ 2 / (64 * (C * g)))) + 2 * Real.exp (-Ng)) ≤
      8 * (1 + v) * Real.exp (-(min (1 / (256 * C)) 1 * u)) := by
  have h1 : Real.exp (-((1 / 2) ^ 2 / (64 * (C * g)))) ≤
      Real.exp (-(min (1 / (256 * C)) 1 * u)) := by
    refine Real.exp_le_exp.2 (neg_le_neg ?_)
    refine (mul_le_mul_of_nonneg_right (min_le_left _ _) hu.le).trans ?_
    rw [le_div_iff₀ (by positivity)]
    calc 1 / (256 * C) * u * (64 * (C * g)) = 1 / 4 * (g * u) := by field_simp; norm_num
      _ ≤ _ := by rw [hgu]; norm_num
  have h2 : Real.exp (-Ng) ≤ Real.exp (-(min (1 / (256 * C)) 1 * u)) := by
    refine Real.exp_le_exp.2 (neg_le_neg ?_)
    exact (mul_le_of_le_one_left hu.le (min_le_right _ _)).trans hN
  calc _ ≤ (2 + 2 * v) * (2 * Real.exp (-(min (1 / (256 * C)) 1 * u)) +
        2 * Real.exp (-(min (1 / (256 * C)) 1 * u))) := by gcongr
    _ = _ := by ring

/-- `C√γ ≤ 1/k` for `γu = 1` and `u ≥ (Ck)²`. -/
private theorem pairDecay_sqrt_small {C g u : ℝ} (hC : 0 < C) (hg : 0 < g) (hgu : g * u = 1)
    {k : ℝ} (hk : 0 < k) (h : (C * k) ^ 2 ≤ u) : C * √g ≤ 1 / k := by
  have h1 : g * (C * k) ^ 2 ≤ 1 := (mul_le_mul_of_nonneg_left h hg.le).trans_eq hgu
  have h2 : √g * (C * k) ≤ 1 := by
    have h3 : (√g * (C * k)) ^ 2 ≤ 1 := by rw [mul_pow, Real.sq_sqrt hg.le]; exact h1
    exact (sq_le_one_iff₀ (by positivity)).1 h3
  rw [le_div_iff₀ hk]
  linarith

/-- The union of finitely many failures relative to one event. -/
private theorem pairDecay_union {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (A bad : Set Ω)
    {Q : Type} [Fintype Q] (T : Q → Set Ω) (f : Q → ℝ) (hf : ∀ q, 0 ≤ f q) (hT : bad ⊆ ⋃ q, T q)
    (h : ∀ q, μ (T q) ≤ ENNReal.ofReal (f q) * μ A) :
    μ bad ≤ ENNReal.ofReal (∑ q, f q) * μ A := by
  refine (measure_mono hT).trans ((measure_iUnion_le _).trans ((tsum_le_tsum h).trans ?_))
  rw [tsum_fintype, ← Finset.sum_mul, ENNReal.ofReal_sum_of_nonneg fun q _ => hf q]

/-! ### Measurability -/

/-- The tested variable `‖A_j(Y, X)‖²/H²` is measurable in the maps, the matrix at the start and
the state. -/
private theorem pairDecay_meas_aux (L : Leg l n Ωs) (hγ : 0 < L.γ) (hB : L.BaseOK)
    (hz : Measurable[gridPast L.k₀] L.z₀) (φ : Site l → ℝ) (j : ℕ) {κ ι : Type} [Fintype κ]
    [Fintype ι] (κ₀ lam h : ℝ) :
    Measurable fun q : ((Matrix (Site l) ι ℝ × Matrix (Site l) κ ℝ) ×
        {H : Matrix (Site l) (Site l) ℂ // RealSym H}) × ((Site l → ℝ) × ℝ) =>
      hsSq (pairMat (stateData' q.1.2.val L.E L.γ q.2) φ j q.1.1.2 q.1.1.1) /
        compH κ₀ lam h (stateData' q.1.2.val L.E L.γ q.2) ^ 2 := by
  obtain ⟨m1, m2, m3⟩ := (leg_measurable L hγ hB hz).1
  have hq : Measurable fun q : ((Matrix (Site l) ι ℝ × Matrix (Site l) κ ℝ) ×
      {H : Matrix (Site l) (Site l) ℂ // RealSym H}) × ((Site l → ℝ) × ℝ) => (q.1.2, q.2) :=
    (measurable_snd.comp measurable_fst).prodMk measurable_snd
  have h1 := m1.comp hq
  have h2 := m2.comp hq
  have h3 := m3.comp hq
  have h4 : Measurable fun q : ((Matrix (Site l) ι ℝ × Matrix (Site l) κ ℝ) ×
      {H : Matrix (Site l) (Site l) ℂ // RealSym H}) × ((Site l → ℝ) × ℝ) =>
      (stateData' q.1.2.val L.E L.γ q.2).m := by
    simp only [stateData']; exact measurable_const
  have hX : Measurable fun q : ((Matrix (Site l) ι ℝ × Matrix (Site l) κ ℝ) ×
      {H : Matrix (Site l) (Site l) ℂ // RealSym H}) × ((Site l → ℝ) × ℝ) => q.1.1.1 :=
    measurable_fst.comp (measurable_fst.comp measurable_fst)
  have hY : Measurable fun q : ((Matrix (Site l) ι ℝ × Matrix (Site l) κ ℝ) ×
      {H : Matrix (Site l) (Site l) ℂ // RealSym H}) × ((Site l → ℝ) × ℝ) => q.1.1.2 :=
    measurable_snd.comp (measurable_fst.comp measurable_fst)
  obtain ⟨-, -, -, -, -, k5, -, -, k8⟩ := disc_measurable h4 h1 h2 h3 φ j hY hX
    (A := fun _ => (0 : Matrix ι ι ℂ)) measurable_const 1 1 κ₀ lam h
  exact k5.div (k8.pow_const 2)

/-- Along the leg the first norms, the sums, the pairings and the comparison function at a node are
known there. -/
private theorem pairDecay_meas_node (L : Leg l n Ωs) (hγ : 0 < L.γ) (hB : L.BaseOK)
    (hz : Measurable[gridPast L.k₀] L.z₀) (φ : Site l → ℝ) (o : ℕ) {κ ι : Type} [Fintype κ]
    [Fintype ι] {js j : ℕ} (hj : js ≤ j) {X : GridSpace (Site l) n Ωs → Matrix (Site l) ι ℝ}
    {Y : GridSpace (Site l) n Ωs → Matrix (Site l) κ ℝ} (hX : Measurable[gridPast (L.k₀ + js)] X)
    (hY : Measurable[gridPast (L.k₀ + js)] Y) (κ₀ lam h : ℝ) :
    Measurable[gridPast (L.k₀ + j)] (fun ω => firstSq (X ω)) ∧
      Measurable[gridPast (L.k₀ + j)]
        (fun ω => sumN (L.dat ω j) φ o (X ω) + sumS (L.dat ω j) φ o (X ω)) ∧
      Measurable[gridPast (L.k₀ + j)]
        (fun ω => √(hsSq (pairMat (L.dat ω j) φ o (Y ω) (X ω)))) ∧
      Measurable[gridPast (L.k₀ + j)] fun ω => compH κ₀ lam h (L.dat ω j) := by
  obtain ⟨m1, m2, -⟩ := (leg_measurable L hγ hB hz).2 j
  have hX' : Measurable[gridPast (L.k₀ + j)] X := hX.mono (gridPast_mono (by omega)) le_rfl
  have hY' : Measurable[gridPast (L.k₀ + j)] Y := hY.mono (gridPast_mono (by omega)) le_rfl
  let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast (L.k₀ + j)
  have hβ : Measurable fun ω => (L.dat ω j).β := by
    simp only [Run.dat, stateData']; exact measurable_const
  have hu : Measurable fun ω => (L.dat ω j).m := by
    simp only [Run.dat, stateData']; exact measurable_const
  obtain ⟨k0, k1, k2, -, -, k5, -, -, k8⟩ := disc_measurable (d := fun ω => L.dat ω j)
    hu hβ m1 m2 φ o hY' hX' (A := fun _ => (0 : Matrix ι ι ℂ)) measurable_const 1 1 κ₀ lam h
  exact ⟨k0, k1.add k2, Real.continuous_sqrt.measurable.comp k5, k8⟩

end Tools

/-- The pairings along a leg, §37.3 [sub:discard-3]: for maps `Y`, `X` known at the start node,
`‖A_j(Y, X)‖_HS ≤ 2H'` for `1 ≤ j ≤ m` at every node before which the products of the outputs are at
most `(MH')²`, except with probability `C(1 + v)e^{−cu}` relative to `A`, if it holds with constant
one at the start. -/
theorem pair_run (KV KJ : ℝ) (m ν : ℕ) (S : LegStop) (low : Finset ℕ) (hS : S.Ok low)
    (hk : m + 3 ≤ S.k) (M : ℝ) (hM : 1 ≤ M) :
    ∃ C cs ε : ℝ, 0 < C ∧ 0 < cs ∧ 0 < ε ∧ ∀ (c : LegLow) (Dt : ℝ) (e : ℕ) (Cr : ℝ), 0 ≤ Cr →
    ∃ AF0 : ℝ, ∀ AF : ℝ, AF0 ≤ AF → ∃ N0 : ℝ,
      ∀ (l : ℕ) [NeZero l] (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
        (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (L : Leg l n Ωs)
        (τ : GridSpace (Site l) n Ωs → ℕ) (js : ℕ) (A : Set (GridSpace (Site l) n Ωs))
        (v κ₀ h : ℝ) (φ : Site l → ℝ) (κ ι : Type) [Fintype κ] [Fintype ι]
        (Y : GridSpace (Site l) n Ωs → Matrix (Site l) κ ℝ)
        (X : GridSpace (Site l) n Ωs → Matrix (Site l) ι ℝ),
        DiscRun c S KV KJ ν ε N0 AF Dt L τ js A X → Measurable[gridPast (L.k₀ + js)] Y →
        L.t L.nT - L.t js ≤ v → IsLip φ → 0 < κ₀ → κ₀ ≤ Real.exp (Cr * L.p) →
        Real.exp (-L.p) ≤ h →
      gridMeasure P (A ∩ {ω | firstSq (X ω) ≤ L.uSize ^ e ∧ firstSq (Y ω) ≤ L.uSize ^ e ∧
          (∀ j, 1 ≤ j → j ≤ m → √(hsSq (pairMat (L.dat ω js) φ j (Y ω) (X ω))) ≤
            compH κ₀ (1 / 200) h (L.dat ω js)) ∧
          ∃ j, js ≤ j ∧ j ≤ τ ω ∧ (L.st ω j).1 = true ∧
            (∀ i, js ≤ i → i < j →
              (∑ a ∈ Finset.range (m + 1),
                  (sumN (L.dat ω i) φ a (Y ω) + sumS (L.dat ω i) φ a (Y ω))) *
                (∑ a ∈ Finset.range (m + 1),
                  (sumN (L.dat ω i) φ a (X ω) + sumS (L.dat ω i) φ a (X ω))) ≤
                (M * compH κ₀ (1 / 200) h (L.dat ω i)) ^ 2) ∧
            ∃ o, 1 ≤ o ∧ o ≤ m ∧ 2 * compH κ₀ (1 / 200) h (L.dat ω j) <
              √(hsSq (pairMat (L.dat ω j) φ o (Y ω) (X ω)))}) ≤
        ENNReal.ofReal (C * (1 + v) * Real.exp (-(cs * L.uSize))) * gridMeasure P A := by
  obtain ⟨⟨hV, hVk⟩, -⟩ := leg_capped hS
  have hq := hS.guard
  obtain ⟨C, hC, HD⟩ := pair_drift KV KJ m ν S.gp S.sc S.δ S.Amp hV ⟨hq.1.le, hq.2.1⟩
    (by rw [hVk]; exact hk) M hM
  refine ⟨8 * (m + 1), min (1 / (256 * C)) 1, 1 / ((C * 4) ^ 2), by positivity,
    lt_min (by positivity) one_pos, by positivity, fun c Dt e Cr hCr => ?_⟩
  obtain ⟨cr, hcr, a₀, a₂, Cr', HC⟩ := high_caps S.gp.q ⟨hq.1.le, hq.2.1⟩ c.aH Cr hCr m e
  obtain ⟨AF0, HM⟩ := damped_max cr a₀ a₂ Cr' hcr
  refine ⟨AF0, fun AF hAF => ?_⟩
  obtain ⟨N1, HM⟩ := HM AF hAF
  refine ⟨max N1 8, ?_⟩
  intro l _ n Ωs _ P _ L τ js A v κ₀ h φ κ ι _ _ Y X hR hY hv hφ hκ hκ' hh
  have hε : 0 < 1 / ((C * 4) ^ 2) := by positivity
  obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11⟩ := pairDecay_sizes hε hR.adm hR.volume
  have hu1 := (Leg.sizes hε L hR.adm).1
  rw [one_div_one_div] at hu1
  have hNg8 : 8 ≤ L.Ng := (le_max_right _ _).trans s10
  have hu0 : 0 < L.uSize := by linarith
  have hB' := hR.adm.base
  have hz := hR.adm.meas_z
  have hv0 : 0 ≤ v := le_trans (sub_nonneg.2 (pairDecay_time_mono L hR.start)) hv
  have hh0 : 0 < h := (Real.exp_pos _).trans_le hh
  have hh1 : 1 / (3 * (l : ℝ) ^ 2) ≤ h :=
    (pairDecay_floor_ge (by linarith) s8 le_rfl).trans hh
  have hsq : C * √L.γ ≤ 1 / 4 := pairDecay_sqrt_small hC s1 s3 (by norm_num) hu1
  obtain ⟨fl, hfl⟩ : ∃ fl, fl = floorE e L.p := ⟨_, rfl⟩
  obtain ⟨f1, -, f2⟩ := floor_numeric e L.uSize L.p 0 hu0 s9 (by positivity)
  rw [← hfl] at f1 f2
  rw [s8] at f2
  have hfl1 : fl ≤ 1 := by
    have hp0 : 0 ≤ L.p := zero_le_one.trans hR.adm.one_le_p
    rw [hfl]
    exact Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))
  have hH0 : ∀ ω j, 0 < compH κ₀ (1 / 200) h (L.dat ω j) := fun ω j => by
    rw [pairDecay_dat]
    exact hh0.trans_le (pairDecay_compH_ge s1 _ hκ)
  have hhs0 : ∀ (d : RespData l) o (Z : Matrix (Site l) κ ℝ) (Z' : Matrix (Site l) ι ℝ),
      0 ≤ hsSq (pairMat d φ o Z Z') := fun d o Z Z' => pairDecay_hsSq_nonneg _
  -- measurability at the nodes
  have hmeas : ∀ (o j : ℕ), js ≤ j →
      Measurable[gridPast (L.k₀ + j)]
        (fun ω => √(hsSq (pairMat (L.dat ω j) φ o (Y ω) (X ω)))) ∧
      Measurable[gridPast (L.k₀ + j)] (fun ω => compH κ₀ (1 / 200) h (L.dat ω j)) ∧
      Measurable[gridPast (L.k₀ + j)]
        (fun ω => sumN (L.dat ω j) φ o (X ω) + sumS (L.dat ω j) φ o (X ω)) ∧
      Measurable[gridPast (L.k₀ + j)]
        (fun ω => sumN (L.dat ω j) φ o (Y ω) + sumS (L.dat ω j) φ o (Y ω)) ∧
      Measurable[gridPast (L.k₀ + j)] (fun ω => firstSq (X ω)) ∧
      Measurable[gridPast (L.k₀ + j)] (fun ω => firstSq (Y ω)) := by
    intro o j hj
    obtain ⟨k0, k1, k2, k3⟩ :=
      pairDecay_meas_node L s1 hB' hz φ o hj hR.map hY κ₀ (1 / 200) h
    obtain ⟨r0, r1, -, -⟩ := pairDecay_meas_node L s1 hB' hz φ o hj hY hY κ₀ (1 / 200) h
    exact ⟨k2, k3, k1, r1, k0, r0⟩
  have hPm : ∀ j, js ≤ j → Measurable[gridPast (L.k₀ + j)] (fun ω =>
      (∑ a ∈ Finset.range (m + 1),
          (sumN (L.dat ω j) φ a (Y ω) + sumS (L.dat ω j) φ a (Y ω))) *
        (∑ a ∈ Finset.range (m + 1),
          (sumN (L.dat ω j) φ a (X ω) + sumS (L.dat ω j) φ a (X ω)))) := by
    intro j hj
    let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast (L.k₀ + j)
    exact (Finset.measurable_sum _ fun a _ => (hmeas a j hj).2.2.2.1).mul
      (Finset.measurable_sum _ fun a _ => (hmeas a j hj).2.2.1)
  -- the common exit
  obtain ⟨σ, hσ, hστ, hσ1, hσ2⟩ := pairDecay_exit L hR.stop.stop hR.stop.le_nT js
    (fun j ω => ((M * compH κ₀ (1 / 200) h (L.dat ω j)) ^ 2 <
        (∑ a ∈ Finset.range (m + 1),
          (sumN (L.dat ω j) φ a (Y ω) + sumS (L.dat ω j) φ a (Y ω))) *
        (∑ a ∈ Finset.range (m + 1),
          (sumN (L.dat ω j) φ a (X ω) + sumS (L.dat ω j) φ a (X ω)))) ∨
      ∃ o : Fin m, 2 * compH κ₀ (1 / 200) h (L.dat ω j) <
        √(hsSq (pairMat (L.dat ω j) φ (o + 1) (Y ω) (X ω))))
    (fun j hj => by
      have k2 := (hmeas 0 j hj).2.1
      have k3 := hPm j hj
      have k4 := fun o : Fin m => (hmeas (o + 1) j hj).1
      let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast (L.k₀ + j)
      rw [Set.ofPred_or]
      refine MeasurableSet.union (measurableSet_lt ((k2.const_mul M).pow_const 2) k3) ?_
      rw [Set.ofPred_exists]
      exact MeasurableSet.iUnion fun o => measurableSet_lt (k2.const_mul 2) (k4 o))
  -- the event at the start, with the start bounds
  obtain ⟨A', hA'⟩ : ∃ A', A' = A ∩ (({ω | firstSq (X ω) ≤ L.uSize ^ e} ∩
      {ω | firstSq (Y ω) ≤ L.uSize ^ e}) ∩ ⋂ o : Fin m,
      {ω | √(hsSq (pairMat (L.dat ω js) φ (o + 1) (Y ω) (X ω))) ≤
        compH κ₀ (1 / 200) h (L.dat ω js)}) := ⟨_, rfl⟩
  have hAm : MeasurableSet[gridPast (L.k₀ + js)] A' := by
    have k1 := (hmeas 0 js le_rfl).2.2.2.2.1
    have k2 := (hmeas 0 js le_rfl).2.2.2.2.2
    have k3 := (hmeas 0 js le_rfl).2.1
    have k4 := fun o : Fin m => (hmeas (o + 1) js le_rfl).1
    have k5 := hR.event
    let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast (L.k₀ + js)
    rw [hA']
    exact k5.inter (((measurableSet_le k1 measurable_const).inter
      (measurableSet_le k2 measurable_const)).inter
        (MeasurableSet.iInter fun o => measurableSet_le (k4 o) k3))
  have hstart : ∀ ω ∈ A', ∀ o : Fin m,
      hsSq (pairMat (L.dat ω js) φ (o + 1) (Y ω) (X ω)) /
        compH κ₀ (1 / 200) h (L.dat ω js) ^ 2 ≤ 1 := by
    intro ω hω o
    rw [hA'] at hω
    have g4 := Set.mem_iInter.1 hω.2.2 o
    rw [div_le_iff₀ (pow_pos (hH0 ω js) 2), one_mul]
    exact (Real.sqrt_le_left (hH0 ω js).le).1 g4
  have hparm : Measurable[gridPast (L.k₀ + js)] (fun ω => (X ω, Y ω)) := by
    have k1 := hR.map
    let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast (L.k₀ + js)
    exact k1.prodMk hY
  -- one damped test for each order
  have test : ∀ o : Fin m, gridMeasure P (A' ∩ {ω | ∃ j, js ≤ j ∧ j ≤ σ ω ∧
      (L.st ω j).1 = true ∧ Real.exp (-(99 / 100 * (L.t j - L.t js))) *
        (hsSq (pairMat (L.dat ω js) φ (o + 1) (Y ω) (X ω)) /
          compH κ₀ (1 / 200) h (L.dat ω js) ^ 2) + (1 / 4) / (99 / 100) + 4 * (1 / 2) <
        hsSq (pairMat (L.dat ω j) φ (o + 1) (Y ω) (X ω)) /
          compH κ₀ (1 / 200) h (L.dat ω j) ^ 2}) ≤
      ENNReal.ofReal (8 * (1 + v) * Real.exp (-(min (1 / (256 * C)) 1 * L.uSize))) *
        gridMeasure P A' := by
    intro o
    have ho : (o : ℕ) + 1 ≤ m := o.isLt
    have hdr : ∀ ω ∈ A', ∀ j, js ≤ j → j < σ ω →
        genAt (L.H0 ω) L.E L.γ (fun d => hsSq (pairMat d φ (o + 1) (Y ω) (X ω)) /
            compH κ₀ (1 / 200) h d ^ 2) (L.st ω j).2 (L.t j) ≤
          -(99 / 100) * (hsSq (pairMat (L.dat ω j) φ (o + 1) (Y ω) (X ω)) /
            compH κ₀ (1 / 200) h (L.dat ω j) ^ 2) + 1 / 4 ∧
        bracketAt (L.H0 ω) L.E L.γ (fun d => hsSq (pairMat d φ (o + 1) (Y ω) (X ω)) /
            compH κ₀ (1 / 200) h d ^ 2) (L.st ω j).2 (L.t j) ≤ C * L.γ := by
      intro ω _ j h1 h2
      have hf := pairDecay_node hS hR.adm hR.stop (h2.trans_le (hστ ω))
      have hb := hσ1 ω j h1 h2
      rw [not_or, not_lt, not_exists] at hb
      have hb2 := (Real.sqrt_le_left (by linarith [hH0 ω j])).1 (not_lt.1 (hb.2 o))
      have g := HD l (L.H0 ω) L.E L.γ (L.t j) (L.st ω j).2 (L.Gs j) hf.1 (L.dat ω j)
        (pairDecay_dat L ω j) φ hφ κ ι (Y ω) (X ω) κ₀ h hκ hh0 hb.1 (o + 1) (by omega) ho
        (hb2.trans_eq (by ring))
      exact ⟨g.1.trans (by linarith), g.2⟩
    have hrun : CapRun cr a₀ a₂ Cr' (C * L.γ) L js σ A' (fun ω => (X ω, Y ω))
        (fun θ d => hsSq (pairMat d φ (o + 1) θ.2 θ.1) / compH κ₀ (1 / 200) h d ^ 2) := by
      refine ⟨hσ, fun ω => (hστ ω).trans (hR.stop.le_nT ω), hAm, hparm,
        pairDecay_meas_aux L s1 hB' hz φ (o + 1) κ₀ (1 / 200) h,
        fun ω hω j h1 h2 => ?_, fun ω hω j h1 h2 => (hdr ω hω j h1 h2).2⟩
      have hf := pairDecay_node hS hR.adm hR.stop (h2.trans_le (hστ ω))
      rw [hA'] at hω
      have hpu := pow_le_pow_left₀ hu0.le s7 e
      have g := HC l (L.H0 ω) L.E L.γ _ (L.t j) (L.st ω j).2 (hR.adm.norm ω) hR.adm.energy s1 s2
        s6 s5 le_rfl hf.2.2.1 hf.2.2.2 hf.2.1 κ ι (Y ω) (X ω) φ (o + 1) fl h κ₀ (1 / 200)
        hφ ho (hω.2.1.1.trans hpu) (hω.2.1.2.trans hpu) f2 hfl1 hh1 hκ
        (pairDecay_amp_le (by linarith) s8 hCr hκ') (by norm_num) (by norm_num)
      exact g.2.2
    have key := HM c _ Dt l n Ωs P L js σ A' _ (fun ω => (X ω, Y ω))
      (fun θ d => hsSq (pairMat d φ (o + 1) θ.2 θ.1) / compH κ₀ (1 / 200) h d ^ 2)
      (C * L.γ) v (1 / 2) (99 / 100) (1 / 4) (pairDecay_adm hR.adm (le_max_left _ _)) hrun
      hR.start (mul_pos hC s1) hv (by
        have : L.Ng⁻¹ ≤ 8⁻¹ := inv_anti₀ (by norm_num) hNg8
        linarith) (by norm_num) (by linarith) (by norm_num)
      (fun ω _ => div_nonneg (hhs0 _ _ _ _) (sq_nonneg _))
      (fun ω hω j h1 h2 => (hdr ω hω j h1 h2).1)
    refine key.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl)
    exact pairDecay_fail hC s1 s3 (s7.trans s11) hv0 hu0
  have hU := pairDecay_union (gridMeasure P) A' _ _ _ (fun q => by positivity) subset_rfl test
  refine (measure_mono ?_).trans (hU.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_)
    (measure_mono (by rw [hA']; exact Set.inter_subset_left))))
  · rintro ω ⟨hA, h2, h2', h3, j, h4, h5, h6, h7, o, ho1, ho, h8⟩
    have hω : ω ∈ A' := by
      rw [hA']
      exact ⟨hA, ⟨h2, h2'⟩, Set.mem_iInter.2 fun a => h3 (a + 1) (by omega) a.isLt⟩
    obtain ⟨o', ho'⟩ : ∃ o' : Fin m, o = o' + 1 := ⟨⟨o - 1, by omega⟩, by simp only; omega⟩
    obtain ⟨i, i1, i2, ⟨a, i3⟩, i4⟩ := pairDecay_first
      (p := fun j => ∃ o : Fin m, 2 * compH κ₀ (1 / 200) h (L.dat ω j) <
        √(hsSq (pairMat (L.dat ω j) φ (o + 1) (Y ω) (X ω)))) h4 ⟨o', by rw [← ho']; exact h8⟩
    have i5 := hσ2 ω i (i2.trans h5) fun i' j1 j2 => by
      rw [not_or, not_lt]
      exact ⟨h7 i' j1 (j2.trans_le i2), i4 i' j1 j2⟩
    refine Set.mem_iUnion.2
      ⟨a, hω, i, i1, i5, pairDecay_alive_le hR.stop.alive i2 h5 h6, ?_⟩
    have j1 := hstart ω hω a
    have j0 : 0 ≤ hsSq (pairMat (L.dat ω js) φ (a + 1) (Y ω) (X ω)) /
        compH κ₀ (1 / 200) h (L.dat ω js) ^ 2 := div_nonneg (hhs0 _ _ _ _) (sq_nonneg _)
    have j2 : Real.exp (-(99 / 100 * (L.t i - L.t js))) ≤ 1 :=
      Real.exp_le_one_iff.2 (by linarith [pairDecay_time_mono L i1])
    have j3 := mul_le_of_le_one_left j0 j2
    have j4 : 4 < hsSq (pairMat (L.dat ω i) φ (a + 1) (Y ω) (X ω)) /
        compH κ₀ (1 / 200) h (L.dat ω i) ^ 2 := by
      rw [lt_div_iff₀ (pow_pos (hH0 ω i) 2)]
      have j5 := (Real.lt_sqrt (by linarith [hH0 ω i])).1 i3
      exact lt_of_eq_of_lt (by ring) j5
    refine lt_trans ?_ j4
    linarith
  · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have e1 : 0 ≤ (1 + v) * Real.exp (-(min (1 / (256 * C)) 1 * L.uSize)) := by positivity
    linarith

/-- The comparison functions of §37.3 [sub:discard-3] along a leg are functions of the state: in the
clock `t_j = w + X` they are `κ₀(uβ)^λ + h` with `κ₀ = e^{C'(1+s) + (s+X)/100}`, `h = e^{−g/2}`, and
with `κ₀ = e^{2C'(1+s) + (s+X)/200}`, `h = e^{−g/8}`; both amplitudes are at most `e^{C_rp}`. -/
theorem compH_clock {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type}
    [∀ k, MeasurableSpace (Ωs k)] (L : Leg l n Ωs) (hγ : 0 < L.γ) (C g s X : ℝ) :
    (∀ (ω : GridSpace (Site l) n Ωs) (j : ℕ) (w : ℝ), L.t j = w + X →
      compH (Real.exp (C * (1 + s) + (s + X) / 100)) (1 / 100) (Real.exp (-(g / 2)))
          (L.dat ω j) = lateH C g s w ∧
        compH (Real.exp (2 * C * (1 + s) + (s + X) / 200)) (1 / 200) (Real.exp (-(g / 8)))
          (L.dat ω j) = lateH' C g s w) ∧
      (0 ≤ C → 0 ≤ s → 0 ≤ X → s + X ≤ L.p → 1 ≤ L.p →
        Real.exp (C * (1 + s) + (s + X) / 100) ≤ Real.exp ((4 * C + 1) * L.p) ∧
        Real.exp (2 * C * (1 + s) + (s + X) / 200) ≤ Real.exp ((4 * C + 1) * L.p)) := by
  refine ⟨fun ω j w hw => ?_, fun hC hs hX hsX hp => ?_⟩
  · rw [pairDecay_dat, pairDecay_compH_exp hγ, pairDecay_compH_exp hγ, hw]
    unfold lateH lateH'
    constructor
    · rw [show C * (1 + s) + (s + X) / 100 - 1 / 100 * (w + X) =
        C * (1 + s) - (w - s) / 100 by ring]
    · rw [show 2 * C * (1 + s) + (s + X) / 200 - 1 / 200 * (w + X) =
        2 * C * (1 + s) - (w - s) / 200 by ring]
  · have a1 : C * (1 + s) ≤ C * (2 * L.p) := mul_le_mul_of_nonneg_left (by linarith) hC
    have a2 : 0 ≤ C * L.p := mul_nonneg hC (by linarith)
    exact ⟨Real.exp_le_exp.2 (by linarith), Real.exp_le_exp.2 (by linarith)⟩

end AndersonEdge
