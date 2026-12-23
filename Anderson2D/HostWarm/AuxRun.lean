module

public import Anderson2D.Regrade.CentralCausal
public import Anderson2D.WarmEnd.Inputs
public import Anderson2D.Source.Prop12
public import Anderson2D.Source.Run
public import Anderson2D.PathWarm.TpPath

/-!
# The auxiliary run

The auxiliary run of a list or a path from the propagation of sources and the terminal interval,
§§27.3 and 28.5.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Warm Anderson2D.CommonJump Anderson2D.Return
open Anderson2D.Stage Anderson2D.PathWarm Anderson2D.Lists Anderson2D.Regrade Anderson2D.RLists
open scoped ENNReal ComplexOrder

noncomputable section

namespace Anderson2D.Assign

section AuxRun

variable {n l : ℕ} [NeZero l] {κ : Type}

/-- The states of stage `j` with the incoming state of the next join, as `stageDs`. -/
def Hist.ds (h : Hist l n κ) (F : Fr n) (j i : ℕ) : RespData l :=
  if i < F.k (j + 1) - F.k j then h.dat F (F.k j + i) else h.pre F (j + 1)

/-- At `s_w` the state is the one of its matrix, and its root is within `δ` of `m/Y`. -/
def StateEnd (F : Fr n) (δ : ℝ) (h : Hist l n κ) : Prop := ∃ ν : Site l → ℂ,
  h.dat F (F.k F.N) = Host.resp F.K (F.bet F.N) (refMat F.m.im F h.c () h.G) ν ∧
    RealSym (refMat F.m.im F h.c () h.G) ∧
    IsPositiveRoot (refMat F.m.im F h.c () h.G) 0 (F.bet F.N) ν ∧
    ∀ x, ‖ν x - F.m / (F.m.im : ℂ)‖ ≤ δ

/-- What the propagation of a source (§16.4, §24.5) and the terminal interval (§26) read of the
ordinary run: the join conditions `SrcJoinOK`, the state conditions `SrcState` for at most
`𝔪𝔟^{−a_μ}` sites, `EndState` on the stages that start after `51 log 𝔪`, and the state at `s_w`.
-/
def AuxLines (F : Fr n) (aμ ab C₁ Cst δ : ℝ) : HistProp l n := fun κ h j =>
  (∀ j' ≤ j, SrcJoinOK (h.pre F j') (h.dat F (F.k j')) F.𝔟 C₁) ∧
  (∀ j' < j, ∀ i ≤ F.k (j' + 1) - F.k j',
    (∀ kk : ℕ, (kk : ℝ) ≤ F.𝔪 * F.𝔟 ^ (-aμ) → SrcState (h.ds F j' i) C₁ (F.𝔟 ^ (-ab)) kk) ∧
    (51 * Real.log F.𝔪 ≤ gridTime F.g (F.k j') → EndState (h.ds F j' i) Cst F.𝔪 F.𝔟)) ∧
  (j = F.N → StateEnd F δ h)

/-- **The input of an auxiliary run**: the frame of the source run; an ordinary run with causal
pass events and the lines `AuxLines` on reached histories; and for every member `p` of the class
`Adm` a source before the first join on the ordinary start event. The rates `r₁` and the size `f`
of the first source are free. -/
def AuxOrd (win : ℝ → ℝ → Prop) (Mt : MtTy) (Cc : ℝ)
    (Adm : ℝ → ℝ → ∀ (l : ℕ) [NeZero l] (kk : ℕ), (Fin kk → Site l) → Prop)
    (CS d₀ Cst aμ : ℝ) : Prop :=
  ∀ aρ B₀ δ : ℝ, 19 ≤ aρ → 4000 < B₀ → 0 < δ → ∃ L₀s : ℝ, ∀ L₀ : ℝ, L₀s ≤ L₀ →
  ∃ (C₁ CY ab : ℝ) (θ₀ : ℝ × ℝ), 1 ≤ C₁ ∧ 1 ≤ CY ∧ 0 < ab ∧ 0 < θ₀.1 ∧ 0 < θ₀.2 ∧
  ∀ f r₁ : ℝ, 0 < f → 0 < r₁ → ∃ Ag₀ M₀ : ℝ, ∀ θ : ℝ × ℝ, θ₀.1 ≤ θ.1 → 0 < θ.2 → θ.2 ≤ θ₀.2 →
  ∀ Ag : ℝ, Ag₀ ≤ Ag → ∀ M : ℝ, M₀ ≤ M → ∀ (n : ℕ) (F : Fr n) (l : ℕ) [NeZero l],
    F.At win aρ B₀ L₀ Ag M l →
  RunFrame CY 10000 (B₀ + 1) L₀ Ag F.𝔪 F.𝔟 l F.E F.m F.g F.N F.k ∧
  ∀ (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)] (P : ∀ k, Measure (Ωs k))
    [∀ k, IsProbabilityMeasure (P k)] (κ : Type),
  ∃ (StartO : Set (GridSpace (Site l) n Ωs))
    (T : StageCorr' l (GridSpace (Site l) n Ωs) κ → ℕ → Set (GridSpace (Site l) n Ωs)),
  TestCausal' T ∧
  (∀ c : StageCorr' l (GridSpace (Site l) n Ωs) κ, InClass F Cc c →
    MeasurableSet[gridPast (F.k 0)] StartO ∧ 1 - r₁ ≤ (gridMeasure P).real StartO ∧
    (∀ j < F.N, MeasurableSet[gridPast (F.k (j + 1))] (T c j)) ∧
    (∀ j < F.N, JointFailureBound (gridMeasure P) (gridPast (F.k j))
      (stageRej StartO (T c) j) r₁) ∧
    ∀ j ≤ F.N, ∀ ω ∈ stageReached StartO (T c) j, Mt Cc θ F l κ (histOf c ω) j ∧
      AuxLines F aμ ab C₁ Cst δ κ (histOf c ω) j) ∧
  ∀ (kk : ℕ) (p : Fin kk → Site l), Adm F.𝔪 F.𝔟 l kk p → 1 ≤ kk ∧ (kk : ℝ) ≤ F.𝔪 * F.𝔟 ^ (-aμ) ∧
    ∃ (StartS : Set (GridSpace (Site l) n Ωs)) (q : GridSpace (Site l) n Ωs → Src l kk),
      MeasurableSet[gridPast (F.k 0)] StartS ∧ Measurable[gridPast (F.k 0)] q ∧
      JointFailureBound (gridMeasure P) (gridPast 0) (StartO ∩ StartSᶜ) r₁ ∧
      ∀ ω ∈ StartO ∩ StartS, SrcGood (startData F.E F.𝔪 (((l : ℝ) ^ 2) ^ (-F.aρ)) F.m F.g (F.k 0) ω)
        p (CS * F.m.im) f (d₀ * kk) (q ω)

/-! ### Elementary facts -/

/-- A coarser mesh condition holds when a finer one does. -/
private theorem auxRun_meshMono {g : GridNodes n} {A A' : ℝ} (h : A ≤ A')
    (hg : g.MeshCond ((l : ℝ) ^ 2) A') : g.MeshCond ((l : ℝ) ^ 2) A := by
  have h1 : (1 : ℝ) ≤ l := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne l)
  exact hg.trans (Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ h1) (neg_le_neg h))

/-- The histories that reach stage `j` are the start histories that pass the earlier tests. -/
private theorem auxRun_mem_reached {Ω : Type*} (S : Set Ω) (T : ℕ → Set Ω) (j : ℕ) (ω : Ω) :
    ω ∈ stageReached S T j ↔ ω ∈ S ∧ ∀ j' < j, ω ∈ T j' := by
  induction j with
  | zero => simp [stageReached]
  | succ j ih =>
    change ω ∈ stageReached S T j ∧ ω ∈ T j ↔ _
    rw [ih]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨h1, fun j' hj' => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj' with h | rfl
      · exact h2 j' h
      · exact h3
    · rintro ⟨h1, h2⟩
      exact ⟨⟨h1, fun j' hj' => h2 j' (Nat.lt_succ_of_lt hj')⟩, h2 j (Nat.lt_succ_self j)⟩

/-- The reached sets are past-measurable at the joins `j ≤ N`. -/
private theorem auxRun_reached_meas {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]
    {k : ℕ → ℕ} (hk : StrictMono k) {A : Set (GridSpace (Site l) n Ωs)}
    {T : ℕ → Set (GridSpace (Site l) n Ωs)} {N : ℕ} (hA : MeasurableSet[gridPast (k 0)] A)
    (hT : ∀ j < N, MeasurableSet[gridPast (k (j + 1))] (T j)) :
    ∀ j ≤ N, MeasurableSet[gridPast (k j)] (stageReached A T j) :=
  stageReached_meas_le (ℱ := fun j => gridPast (k j))
    (fun _ _ h => gridPast_mono (hk.monotone h)) hA hT

/-- The stage division has a join whose time lies in `[51Λ, 57Λ]`. -/
private theorem auxRun_firstJoin {g : GridNodes n} {L₀ s₀ Λ : ℝ} {N : ℕ} {k : ℕ → ℕ}
    (h : IsStageDiv g L₀ s₀ (60 * Λ) N k) (hs : s₀ < 51 * Λ) (hΛ : L₀ ≤ 3 * Λ) :
    ∃ j₀ ≤ N, 51 * Λ ≤ gridTime g (k j₀) ∧ gridTime g (k j₀) ≤ 57 * Λ := by
  classical
  obtain ⟨-, -, h0, hN, hs'⟩ := h
  have hΛ0 : 0 ≤ Λ := by
    have := (gridTime_mono g (Nat.zero_le (k N)))
    by_contra hc
    have h1 : (0 : ℝ) ≤ gridTime g (k N) := by
      have h2 : gridTime g 0 = 0 := by simpa [gridTime] using g.time_zero
      rw [← h2]
      exact this
    rw [hN] at h1
    linarith
  have hex : ∃ j, j ≤ N ∧ 51 * Λ ≤ gridTime g (k j) := ⟨N, le_rfl, by rw [hN]; linarith⟩
  refine ⟨Nat.find hex, (Nat.find_spec hex).1, (Nat.find_spec hex).2, ?_⟩
  rcases Nat.eq_zero_or_pos (Nat.find hex) with h1 | h1
  · rw [h1, h0]
    linarith
  · obtain ⟨i, hi⟩ : ∃ i, Nat.find hex = i + 1 := ⟨Nat.find hex - 1, by omega⟩
    have h2 := (Nat.find_spec hex).1
    have h3 := Nat.find_min hex (m := i) (by omega)
    have h4 : gridTime g (k i) < 51 * Λ := by
      by_contra hc
      exact h3 ⟨by omega, not_lt.1 hc⟩
    have h5 := (hs' i (by omega)).2
    rw [hi]
    linarith

/-! ### The frame, the distances and the state at `s_w` -/

/-- A frame in the central window is a frame of Proposition 8 [wa:prop] at the energy exponent
`2.9·10⁻⁷` and the size exponent `B₀ + 1`. -/
private theorem auxRun_frame : ∃ cg Cg : ℝ, 0 < cg ∧ 0 < Cg ∧ ∀ B₀ : ℝ, 0 < B₀ → ∃ M₀ : ℝ,
    ∀ M : ℝ, M₀ ≤ M → ∀ (aρ L₀ Ag : ℝ) {n : ℕ} (F : Fr n) (l : ℕ) [NeZero l],
    F.At winC aρ B₀ L₀ Ag M l →
    StageFrame 2.9e-7 cg Cg 10000 (B₀ + 1) L₀ Ag F.𝔪 F.𝔟 l F.E F.m F.g F.N F.k := by
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = 2.9e-7 := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ℝ, b = 1e-8 := ⟨_, rfl⟩
  have ha0 : 0 < a := by
    rw [ha]
    norm_num
  have hb0 : 0 < b := by
    rw [hb]
    norm_num
  obtain ⟨cg, Cg, 𝔪₀, hcg, hCg, hgap⟩ := freeGapRange_of a ha0
  refine ⟨cg, Cg, hcg, hCg, fun B₀ hB₀ => ?_⟩
  have ev : ∀ᶠ M : ℝ in Filter.atTop, 2 * 𝔪₀ ≤ M ∧ 4 ≤ M ∧ 3 ≤ (M / 2) ^ b ∧
      2 ^ (B₀ + 1) ≤ M / 2 := by
    have h1 : Filter.Tendsto (fun M : ℝ => M / 2) Filter.atTop Filter.atTop :=
      Filter.tendsto_id.atTop_div_const two_pos
    exact (Filter.eventually_ge_atTop _).and <| (Filter.eventually_ge_atTop _).and <|
      (((tendsto_rpow_atTop hb0).comp h1).eventually_ge_atTop _).and <|
      h1.eventually_ge_atTop _
  obtain ⟨B, hB⟩ := Filter.eventually_atTop.1 ev
  refine ⟨B, fun M hM aρ L₀ Ag n F l _ hAt => ?_⟩
  obtain ⟨e1, e2, e3, e4⟩ := hB M hM
  obtain ⟨h𝔪M, hM2, h𝔟0, h𝔟2, h𝔪𝔟, -, hev, hl1, hl2, hwin, hfree, hmesh, hdiv⟩ := hAt
  have h𝔪2 : M / 2 ≤ F.𝔪 := by linarith
  have h𝔪1 : 1 ≤ F.𝔪 := by linarith
  have h𝔪0 : (0 : ℝ) < F.𝔪 := by linarith
  have hlb : Real.log F.𝔪 ≤ 10000 * Real.log F.𝔟 := by
    rw [← Real.log_rpow h𝔟0]
    exact Real.log_le_log h𝔪0 h𝔪𝔟
  have h3 : 3 ≤ F.𝔪 ^ b := e3.trans (Real.rpow_le_rpow (by linarith) h𝔪2 hb0.le)
  have hEa : |F.E| ≤ F.𝔪 ^ (-a) := by
    have h1 : F.𝔟 ^ (-(0.003 : ℝ)) ≤ F.𝔪 ^ (-a) * F.𝔪 ^ (-b) := by
      rw [← Real.rpow_add h𝔪0, Real.rpow_def_of_pos h𝔟0, Real.rpow_def_of_pos h𝔪0, ha, hb]
      refine Real.exp_le_exp.2 ?_
      norm_num
      linarith
    have h2 : F.𝔪 ^ (-b) * 3 ≤ 1 := by
      rw [Real.rpow_neg h𝔪0.le, inv_mul_le_iff₀ (Real.rpow_pos_of_pos h𝔪0 _), mul_one]
      exact h3
    have h4 : 0 ≤ F.𝔪 ^ (-a) := (Real.rpow_pos_of_pos h𝔪0 _).le
    have h5 := mul_le_mul_of_nonneg_left h2 h4
    have h6 : |F.E| ≤ 3 * F.𝔟 ^ (-(0.003 : ℝ)) := hwin
    nlinarith
  have hl32 : F.𝔪 ^ 32 ≤ (l : ℝ) := (pow_le_pow_left₀ h𝔪0.le h𝔪M 32).trans hl1
  have hl4 : F.𝔪 ^ 4 ≤ (l : ℝ) := (pow_le_pow_right₀ h𝔪1 (by norm_num : 4 ≤ 32)).trans hl32
  refine ⟨h𝔟0, h𝔟2, h𝔪𝔟, hev, hl32, hl2.trans ?_, ha ▸ hEa, hfree,
    hgap F.𝔪 (by linarith) l hev hl4 F.E hEa, hmesh, hdiv⟩
  calc M ^ (B₀ + 1) ≤ (2 * F.𝔪) ^ (B₀ + 1) :=
        Real.rpow_le_rpow (by linarith) hM2 (by linarith)
    _ = 2 ^ (B₀ + 1) * F.𝔪 ^ (B₀ + 1) := Real.mul_rpow two_pos.le h𝔪0.le
    _ ≤ F.𝔪 * F.𝔪 ^ (B₀ + 1) :=
        mul_le_mul_of_nonneg_right (e4.trans h𝔪2) (Real.rpow_nonneg h𝔪0.le _)
    _ = F.𝔪 ^ (B₀ + 1 + 1) := by
        rw [Real.rpow_add_one h𝔪0.ne' (B₀ + 1), mul_comm]

/-- The distances to the sites are an admissible family with `C_F = 2`. -/
private theorem auxRun_fam (l : ℕ) [NeZero l] :
    FamOK (Finset.univ.image fun x z : Site l => (torusDist x z : ℝ)) 2 := by
  refine ⟨fun F hF => ?_, by simp [distFam, Set.image_univ], ?_⟩
  · obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hF
    refine ⟨fun z => Nat.cast_nonneg _, fun a b => ?_⟩
    have h1 : (torusDist x b : ℝ) ≤ torusDist x a + torusDist a b := by
      exact_mod_cast transferSquares_torusDist_triangle x a b
    have h2 : (torusDist x a : ℝ) ≤ torusDist x b + torusDist a b := by
      rw [transferSquares_torusDist_comm a b]
      exact_mod_cast transferSquares_torusDist_triangle x b a
    exact abs_le.2 ⟨by dsimp only; linarith, by dsimp only; linarith⟩
  · rw [Real.rpow_two, sq]
    exact_mod_cast Finset.card_image_le.trans_eq (by simp [ZMod.card])

omit [NeZero l] in
/-- The pencil of the matrix in the units of `Y` is `Y` times the pencil. -/
private theorem auxRun_pencil (H : Matrix (Site l) (Site l) ℂ) (E Y v : ℝ) (hY : Y ≠ 0)
    (ν : Site l → ℂ) :
    fieldPencil ((Y : ℂ) • (H - (E : ℂ) • (1 : Matrix (Site l) (Site l) ℂ))) 0 (Y ^ 2 * v)
      (fun x => ν x / (Y : ℂ)) = (Y : ℂ) • fieldPencil H E v ν := by
  have hYc : (Y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hY
  ext a b
  simp only [fieldPencil, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_zero,
    zero_mul, sub_zero, diagonal_apply, Complex.ofReal_mul, Complex.ofReal_pow]
  split_ifs
  · field_simp
  · ring

/-- A state of the run at base mass `𝔪` is the response of the matrix in the units of `Y`. -/
private theorem auxRun_state (H0 : Matrix (Site l) (Site l) ℂ) (E 𝔪 Y s : ℝ) (h𝔪 : 𝔪 ≠ 0)
    (hY : Y ≠ 0) (X : Site l → ℝ) (ν : Site l → ℂ) :
    baseData H0 E (1 / 𝔪) Y (X, s) ν = Host.resp (𝔪 / Y) (Y ^ 2 * remVar (1 / 𝔪) s)
      ((Y : ℂ) • (respHam' H0 X - (E : ℂ) • (1 : Matrix (Site l) (Site l) ℂ)))
      (fun x => ν x / (Y : ℂ)) := by
  have hYc : (Y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hY
  have e1 : 1 / (1 / 𝔪 * Y) = 𝔪 / Y := by field_simp
  have e2 : ((Y⁻¹ : ℝ) : ℂ) • (fieldPencil (respHam' H0 X) E (remVar (1 / 𝔪) s) ν)⁻¹ =
      ((Y : ℂ) • fieldPencil (respHam' H0 X) E (remVar (1 / 𝔪) s) ν)⁻¹ := by
    set P := fieldPencil (respHam' H0 X) E (remVar (1 / 𝔪) s) ν with hP
    by_cases h : IsUnit P.det
    · have h1 := Matrix.inv_smul' P (Units.mk0 (Y : ℂ) hYc) h
      rw [show (Units.mk0 (Y : ℂ) hYc) • P = (Y : ℂ) • P from rfl] at h1
      rw [h1]
      ext a b
      simp [Units.smul_def]
    · have h' : ¬ IsUnit ((Y : ℂ) • P).det := by
        rw [Matrix.det_smul]
        intro h1
        exact h (isUnit_of_mul_isUnit_right h1)
      rw [nonsing_inv_apply_not_isUnit _ h, nonsing_inv_apply_not_isUnit _ h', smul_zero]
  unfold baseData Host.resp Host.green
  rw [auxRun_pencil (respHam' H0 X) E Y (remVar (1 / 𝔪) s) hY ν, e1]
  simp only [e2]

/-- The field of a root state of a response is a positive root of its matrix. -/
private theorem auxRun_posRoot {K β : ℝ} {H : Matrix (Site l) (Site l) ℂ} {ν : Site l → ℂ}
    (h : RootState (Host.resp K β H ν)) : IsPositiveRoot H 0 β ν := by
  obtain ⟨-, -, H', E', -, hν, hG⟩ := h
  have hG' : (fieldPencil H 0 β ν)⁻¹ = (fieldPencil H' E' β ν)⁻¹ := hG
  refine ⟨?_, fun x => ?_, hν.2.2⟩
  · rw [← isUnit_nonsing_inv_det_iff, hG']
    exact isUnit_nonsing_inv_det _ hν.1
  · rw [hG']
    exact hν.2.1 x

/-- The state at `s_w` from the field bound of the last node and the symmetry of its matrix. -/
private theorem auxRun_stateEnd (F : Fr n) (h : Hist l n κ) (hk : StrictMono F.k)
    (h𝔪 : 0 < F.𝔪) (hY : 0 < F.m.im) (h𝔟 : 1 < F.𝔟)
    (hsN : gridTime F.g (F.k F.N) = 60 * Real.log F.𝔪) {δ Δ : ℝ} (hΔ : Δ ≤ 1 / 4)
    (hΔδ : Δ ≤ δ) (hfield : ∀ x, ‖(h.dat F (F.k F.N)).ν x - F.m / (F.m.im : ℂ)‖ ≤ Δ)
    (hreal : RealSym (refMat F.m.im F h.c () h.G)) : StateEnd F δ h := by
  have hk0N : F.k 0 ≤ F.k F.N := hk.monotone (Nat.zero_le _)
  have hroot : RootState (h.dat F (F.k F.N)) := by
    rcases prop_asm_data_state F.E F.𝔪 F.𝔟 (((l : ℝ) ^ 2) ^ (-F.aρ)) F.m F.g
      (fun j ω => stageCorrE'_isSymm h.lift j ω) hk h𝔪 hY h𝔟 (ptOf h.G) hk0N with h1 | h1
    · exact h1.2
    · exfalso
      have h2 := (hfield 0).trans hΔ
      have h3 : (h.dat F (F.k F.N)).ν 0 = 0 := by
        rw [show (h.dat F (F.k F.N)).ν = 0 from h1.2]
        rfl
      have hw1 : (F.m / (F.m.im : ℂ)).im = 1 := by rw [Complex.div_ofReal_im, div_self hY.ne']
      have h4 := (Complex.abs_im_le_norm _).trans h2
      rw [h3, Complex.sub_im, hw1] at h4
      norm_num at h4
  have hdeq : ∃ ν : Site l → ℂ, h.dat F (F.k F.N) =
      Host.resp F.K (F.bet F.N) (refMat F.m.im F h.c () h.G) ν := by
    refine ⟨fun x => (stageRootE F.E F.𝔪 F.𝔟 (((l : ℝ) ^ 2) ^ (-F.aρ)) F.m F.g
      (stageCorrE' h.lift) F.k (ptOf h.G) (F.k F.N)).getD 0 x / (F.m.im : ℂ), ?_⟩
    have h1 : h.dat F (F.k F.N) =
        baseData (stageBaseE F.m.im (stageCorrE' h.lift) (ptOf h.G) (F.N + 1)) F.E (1 / F.𝔪)
          F.m.im (gridX F.g (1 / F.𝔪) (F.k F.N) (ptOf h.G), 60 * Real.log F.𝔪)
          ((stageRootE F.E F.𝔪 F.𝔟 (((l : ℝ) ^ 2) ^ (-F.aρ)) F.m F.g (stageCorrE' h.lift) F.k
            (ptOf h.G) (F.k F.N)).getD 0) := by
      change stageDataE F.E F.𝔪 F.𝔟 (((l : ℝ) ^ 2) ^ (-F.aρ)) F.m F.g (stageCorrE' h.lift) F.k
        (ptOf h.G) (F.k F.N) = _
      rw [stageDataE, ite_eq_right (not_lt.2 hk0N), lastJoin_self hk F.N, hsN]
    rw [h1, auxRun_state _ F.E F.𝔪 F.m.im _ h𝔪.ne' hY.ne']
    unfold Fr.K Fr.bet
    rw [hsN]
    rfl
  obtain ⟨ν, hdeq⟩ := hdeq
  have hν : (h.dat F (F.k F.N)).ν = ν := by
    rw [hdeq]
    rfl
  rw [hdeq] at hroot
  refine ⟨ν, hdeq, hreal, auxRun_posRoot hroot, fun x => ?_⟩
  rw [← hν]
  exact (hfield x).trans hΔδ

/-- The lines `AuxLines` from the bounds at the nodes and at the incoming states of a history. -/
private theorem auxRun_lines (F : Fr n) (h : Hist l n κ) {aμ ab C₁ Cst δ Bs CP C ϑ Cx : ℝ}
    (hk : StrictMono F.k) {j : ℕ} (hj : j ≤ F.N)
    (hnode : ∀ i, F.k 0 ≤ i → i ≤ F.k j →
      OrdAt Bs CP C ϑ F.𝔪 F.𝔟 l F.E F.m (h.dat F i) (gridTime F.g i) ∧
      LateLines (h.dat F i) F.𝔪 F.𝔟 (gridTime F.g i) Cx)
    (hin : ∀ j' ≤ j,
      OrdAt Bs CP C ϑ F.𝔪 F.𝔟 l F.E F.m (h.pre F j') (gridTime F.g (F.k j')) ∧
      LateLines (h.pre F j') F.𝔪 F.𝔟 (gridTime F.g (F.k j')) Cx)
    (hjoin : ∀ j' ≤ j, SrcJoinOK (h.pre F j') (h.dat F (F.k j')) F.𝔟 C₁)
    (hs : ∀ kk : ℕ, (kk : ℝ) ≤ F.𝔪 * F.𝔟 ^ (-aμ) →
      (∀ i, F.k 0 ≤ i → i ≤ F.k F.N →
        OrdAt Bs CP C ϑ F.𝔪 F.𝔟 l F.E F.m (h.dat F i) (gridTime F.g i) →
        SrcState (h.dat F i) C₁ (F.𝔟 ^ (-ab)) kk) ∧
      ∀ j' ≤ F.N, OrdAt Bs CP C ϑ F.𝔪 F.𝔟 l F.E F.m (h.pre F j') (gridTime F.g (F.k j')) →
        SrcState (h.pre F j') C₁ (F.𝔟 ^ (-ab)) kk)
    (hedat : ∀ i, F.k 0 ≤ i → i ≤ F.k F.N → 51 * Real.log F.𝔪 ≤ gridTime F.g i →
      OrdAt Bs CP C ϑ F.𝔪 F.𝔟 l F.E F.m (h.dat F i) (gridTime F.g i) →
      LateLines (h.dat F i) F.𝔪 F.𝔟 (gridTime F.g i) Cx → EndState (h.dat F i) Cst F.𝔪 F.𝔟)
    (hepre : ∀ j' ≤ F.N, 51 * Real.log F.𝔪 ≤ gridTime F.g (F.k j') →
      OrdAt Bs CP C ϑ F.𝔪 F.𝔟 l F.E F.m (h.pre F j') (gridTime F.g (F.k j')) →
      LateLines (h.pre F j') F.𝔪 F.𝔟 (gridTime F.g (F.k j')) Cx →
      EndState (h.pre F j') Cst F.𝔪 F.𝔟)
    (hfin : j = F.N → StateEnd F δ h) : AuxLines F aμ ab C₁ Cst δ κ h j := by
  refine ⟨hjoin, fun j' hj' i hi => ?_, hfin⟩
  have h0 : F.k 0 ≤ F.k j' := hk.monotone (Nat.zero_le _)
  have h1 : F.k (j' + 1) ≤ F.k j := hk.monotone hj'
  have hN : F.k j ≤ F.k F.N := hk.monotone hj
  unfold Hist.ds
  split_ifs with hlt
  · have hi0 : F.k 0 ≤ F.k j' + i := h0.trans (Nat.le_add_right _ _)
    have hij : F.k j' + i ≤ F.k j := le_trans (by omega) h1
    obtain ⟨g1, g2⟩ := hnode _ hi0 hij
    exact ⟨fun kk hkk => (hs kk hkk).1 _ hi0 (hij.trans hN) g1, fun h51 =>
      hedat _ hi0 (hij.trans hN) (h51.trans (gridTime_mono F.g (Nat.le_add_right _ _))) g1 g2⟩
  · obtain ⟨g1, g2⟩ := hin (j' + 1) hj'
    exact ⟨fun kk hkk => (hs kk hkk).2 _ (le_trans hj' hj) g1, fun h51 =>
      hepre _ (le_trans hj' hj)
        (h51.trans (gridTime_mono F.g (hk.monotone (Nat.le_succ _)))) g1 g2⟩

/-! ### The propagation and the terminal interval -/

/-- One history has the bounds of a larger scale of dimension. -/
theorem warmEnd_mono {l kk : ℕ} [NeZero l] {d : RespData l} {p : Fin kk → Site l}
    {Cw Y dim dim' : ℝ} {q : Src l kk} (h : WarmEnd d p Cw Y dim q) (hd : dim' ≤ dim) :
    WarmEnd d p Cw Y dim' q := by
  obtain ⟨⟨a1, a2, a3, a4, a5, a6⟩, a7⟩ := h
  exact ⟨⟨a1, a2, a3, a4, a5, hd.trans a6⟩, a7⟩

/-- The frame of a run holds for a coarser mesh. -/
theorem runFrame_mono {CY Ab B₀ L₀ Ag Ag' 𝔪 𝔟 E : ℝ} {m : ℂ} {g : GridNodes n} {N : ℕ}
    {k : ℕ → ℕ} (h : Ag' ≤ Ag) (H : RunFrame CY Ab B₀ L₀ Ag 𝔪 𝔟 l E m g N k) :
    RunFrame CY Ab B₀ L₀ Ag' 𝔪 𝔟 l E m g N k := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12⟩ := H
  exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, auxRun_meshMono h a11, a12⟩

/-- A joint failure bound passes to smaller events and larger rates. -/
theorem jfb_mono {Ω : Type*} {𝒢 : MeasurableSpace Ω} [MeasurableSpace Ω] {P : Measure Ω}
    {A B : Set Ω} {r r' : ℝ} (h : JointFailureBound P 𝒢 B r) (hAB : A ⊆ B) (hr : r ≤ r') :
    JointFailureBound P 𝒢 A r' := fun E hE =>
  (measure_mono (Set.inter_subset_inter_right E hAB)).trans ((h E hE).trans (by gcongr))

/-- The reached sets increase with the start and the tests. -/
theorem reached_mono {Ω : Type*} {S S' : Set Ω} {T T' : ℕ → Set Ω} (hS : S ⊆ S')
    (hT : ∀ j, T j ⊆ T' j) (j : ℕ) : stageReached S T j ⊆ stageReached S' T' j := by
  induction j with
  | zero => exact hS
  | succ j ih => exact Set.inter_subset_inter ih (hT j)

/-- The state before the first join is the start state. -/
theorem pre_start (E 𝔪 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n) {Ωs : Fin (n + 1) → Type}
    [∀ k, MeasurableSpace (Ωs k)] (c : StageCorr' l (GridSpace (Site l) n Ωs) κ) (k : ℕ → ℕ)
    (ω : GridSpace (Site l) n Ωs) :
    stagePre' E 𝔪 𝔟 ρ m g c k ω 0 = startData E 𝔪 ρ m g (k 0) ω :=
  stagePreE_zero E 𝔪 𝔟 ρ m g (stageCorrE' c) k ω

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
/-- **The auxiliary run from the propagation of sources and the terminal interval**: the
`SourceRunStmt` from the first join on, and `TermRunStmt` from the first join after `51 log 𝔪` on,
both for the sites `p` and on the ordinary run of `AuxOrd`. The constant `C_w` precedes `B₀`. -/
theorem aux_run (win : ℝ → ℝ → Prop) (Mt : MtTy) (Cc : ℝ)
    (Adm : ℝ → ℝ → ∀ (l : ℕ) [NeZero l] (kk : ℕ), (Fin kk → Site l) → Prop)
    (CS d₀ Cst aμ : ℝ) (hCS : 1 ≤ CS) (hCst : 1 ≤ Cst) (haμ : 9e-6 ≤ aμ) (hS : SourceRunStmt)
    (hT : TermRunStmt) (hO : AuxOrd win Mt Cc Adm CS d₀ Cst aμ) :
    ∃ Cw : ℝ, 1 ≤ Cw ∧ ∀ d₁ : ℝ, d₁ < d₀ → AuxAt win Mt Cc Adm Cw d₁ := by
  obtain ⟨L₁, hL₁, hS⟩ := hS (1 / 10) (by norm_num)
  obtain ⟨Cw, hCw, hT⟩ := hT Cst (4 * CS) hCst (by linarith)
  refine ⟨Cw, hCw, fun d₁ hd aρ B₀ δ haρ hB₀ hδ => ?_⟩
  obtain ⟨L₂, hO⟩ := hO aρ B₀ δ haρ hB₀ hδ
  refine ⟨max L₁ L₂, fun L₀ hL₀ => ?_⟩
  simp only [max_le_iff] at hL₀
  obtain ⟨hl1, hl2⟩ := hL₀
  obtain ⟨C₁, CY, ab, θ₀, hC₁, hCY, hab, hθ1, hθ2, hO⟩ := hO L₀ hl2
  have hη : 0 < (d₀ - d₁) / 2 := by linarith
  obtain ⟨fs, A1, m1, hfs, -, hS⟩ := hS C₁ CY 10000 (B₀ + 1) aρ ab CS L₀ ((d₀ - d₁) / 2) hC₁ hCY
    (by norm_num) (by linarith) haρ hab hCS hl1 hη
  obtain ⟨A2, m2, hT⟩ := hT CY 10000 C₁ (B₀ + 1) aρ L₀ (1 / 10) ((d₀ - d₁) / 2) hCY (by norm_num)
    hC₁ (by linarith) haρ (hL₁.trans hl1) (by norm_num) hη
  obtain ⟨A3, M3, hO⟩ := hO fs (1 / 10) hfs (by norm_num)
  refine ⟨θ₀, max A3 (max A1 A2), max M3 (max (2 * max m1 m2) (2 * Real.exp L₀)), hθ1, hθ2,
    fun θ h1 h2 h3 Ag hAg M hM n F l _ hAt kk p hp Ωs _ P _ κ => ?_⟩
  simp only [max_le_iff] at hAg hM
  obtain ⟨hA3, hA1, hA2⟩ := hAg
  obtain ⟨hM3, hM1, hM2⟩ := hM
  obtain ⟨hRF, hO⟩ := hO θ h1 h2 h3 Ag hA3 M hM3 n F l hAt
  obtain ⟨StartO, T, hTc, hrun, hfirst⟩ := hO Ωs P κ
  have : IsProbabilityMeasure (stdGauss (Site l)) := by
    unfold stdGauss
    infer_instance
  have : IsProbabilityMeasure (gridMeasure (ι := Site l) P) := by
    unfold gridMeasure
    infer_instance
  by_cases hne : ∃ c : StageCorr' l (GridSpace (Site l) n Ωs) κ, InClass F Cc c
  swap
  · refine ⟨Set.univ, fun _ _ => Set.univ, fun _ _ _ _ _ => Iff.rfl, MeasurableSet.univ, ?_,
      fun c hc => absurd ⟨c, hc⟩ hne⟩
    simp only [measureReal_def, measure_univ, ENNReal.toReal_one]
    norm_num
  obtain ⟨hSm, hSp⟩ : MeasurableSet[gridPast (F.k 0)] StartO ∧
      1 - 1 / 10 ≤ (gridMeasure P).real StartO := by
    obtain ⟨c, hc⟩ := hne
    exact ⟨(hrun c hc).1, (hrun c hc).2.1⟩
  obtain ⟨hk1, hk2, StartS, q₀, hs1, hs2, hs3, hs4⟩ := hfirst kk p hp
  have hM𝔪 : M ≤ 2 * F.𝔪 := hAt.2.1
  have e1 : m1 ≤ F.𝔪 := by linarith [le_max_left m1 m2]
  have e2 : m2 ≤ F.𝔪 := by linarith [le_max_right m1 m2]
  have hexp : Real.exp L₀ ≤ F.𝔪 := by linarith
  have hL1 : 1 ≤ L₀ := hL₁.trans hl1
  have hlog : L₀ ≤ Real.log F.𝔪 := by
    have := Real.log_le_log (Real.exp_pos _) hexp
    rwa [Real.log_exp] at this
  have hb0 : 0 < F.𝔟 := hAt.2.2.1
  have hb2 : F.𝔟 ≤ 2 * F.𝔪 := hAt.2.2.2.1
  have hm2 : (2 : ℝ) ≤ F.𝔪 := by
    have := Real.add_one_le_exp L₀
    linarith
  have hb1 : 1 ≤ F.𝔟 := by
    by_contra hc
    have h5 : F.𝔟 ^ (10000 : ℝ) ≤ 1 := Real.rpow_le_one hb0.le (not_le.1 hc).le (by norm_num)
    linarith [hAt.2.2.2.2.1]
  have hD𝔪 : Real.log F.𝔟 ≤ 2 * Real.log F.𝔪 := by
    calc Real.log F.𝔟 ≤ Real.log (F.𝔪 ^ 2) := Real.log_le_log hb0 (by nlinarith)
      _ = 2 * Real.log F.𝔪 := by
        rw [Real.log_pow]
        norm_num
  have hdE : dExp * Real.log F.𝔟 < 51 * Real.log F.𝔪 := by
    have e3 : (dExp : ℝ) = 1e-10 := by norm_num [dExp]
    have := Real.log_nonneg hb1
    rw [e3]
    nlinarith
  have hdiv := hRF.2.2.2.2.2.2.2.2.2.2.2
  have hk : StrictMono F.k := hdiv.1
  obtain ⟨j₀, hj₀N, hj₀, hj₀'⟩ := auxRun_firstJoin hdiv hdE (by linarith)
  have haρF : F.aρ = aρ := hAt.2.2.2.2.2.1
  obtain ⟨TS, Q, hTSc, hQc, hS⟩ := hS F.𝔪 F.𝔟 e1 l F.E F.m n Ωs P F.g F.N F.k
    (runFrame_mono hA1 hRF) κ kk p q₀ hk1 hs2
  have hQin : SrcCausal (fun c j ω => if j₀ ≤ j then Q c j₀ ω else 0) := by
    intro c c' j ω hcc
    by_cases h : j₀ ≤ j
    · simp only [h, ite_true]
      exact hQc c c' j₀ ω fun j' hj' => hcc j' (hj'.trans h)
    · simp only [h, ite_false]
  have hk3 : (kk : ℝ) ≤ F.𝔪 * F.𝔟 ^ (-(9e-6 : ℝ)) := hk2.trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hb1 (by linarith)) (by linarith))
  obtain ⟨TS₃, Q₃, hTS₃, hQ₃, hT⟩ := hT F.𝔪 F.𝔟 e2 l F.E F.m n Ωs P F.g F.N F.k
    (runFrame_mono hA2 hRF) j₀ hj₀N hj₀ hj₀' κ kk p (fun c => Q c j₀) hk1 hk3 hQin
  refine ⟨StartO ∩ StartS, fun c j => T c j ∩ TS c j ∩ TS₃ c j, ?_, hSm.inter hs1, ?_, ?_⟩
  · intro c c' j ω hcc
    simp only [Set.mem_inter_iff, hTc c c' j ω hcc, hTSc c c' j ω hcc, hTS₃ c c' j ω hcc]
  · -- the start
    have hb := hs3 Set.univ MeasurableSet.univ
    rw [Set.univ_inter, measure_univ, mul_one] at hb
    have hb' : (gridMeasure P).real (StartO ∩ StartSᶜ) ≤ 1 / 10 :=
      ENNReal.toReal_le_of_le_ofReal (by norm_num) hb
    have hd := measureReal_inter_add_sdiff (μ := gridMeasure (ι := Site l) P) (s := StartO)
      (gridPast_le _ _ hs1)
    rw [Set.sdiff_eq_compl_inter, Set.inter_comm StartSᶜ] at hd
    linarith
  intro c hc
  obtain ⟨-, -, hTm, hTr, hW⟩ := hrun c hc
  have hev := hist_eval F c
  have hds : ∀ ω j i, stageDs F.E F.𝔪 F.𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) F.m F.g c F.k ω j i =
      (histOf c ω).ds F j i := by
    intro ω j i
    unfold stageDs Hist.ds
    rw [(hev ω).1, (hev ω).2, haρF]
  have hmeas := auxRun_reached_meas hk (hSm.inter hs1) hTm
  have hsub : ∀ {U : ℕ → Set (GridSpace (Site l) n Ωs)}, (∀ j, U j ⊆ T c j) → ∀ j,
      stageReached (StartO ∩ StartS) U j ⊆ stageReached StartO (T c) j := fun h j =>
    reached_mono Set.inter_subset_left h j
  -- the propagation
  obtain ⟨b1, b2, b3, b4⟩ := hS c hc.1 hc.2.1 (StartO ∩ StartS) (T c) (1 / 10) (d₀ * kk)
    (by norm_num) hmeas (fun ω hω => by
      have := hs4 ω hω
      rw [haρF] at this
      rw [pre_start]
      exact this)
    (fun j hj ω hω => by
      have := (hW j hj ω (hsub (fun _ => subset_rfl) j hω)).2.1 j le_rfl
      rw [(hev ω).1, (hev ω).2, haρF] at this
      exact this)
    (fun j hj ω hω i hi => by
      rw [hds]
      exact ((hW (j + 1) hj ω (hsub (fun _ => subset_rfl) _ hω)).2.2.1 j (Nat.lt_succ_self j) i
        hi).1 kk hk2)
    (fun j hj => jfb_mono (hTr j hj) (Set.sdiff_subset_sdiff_left (hsub (fun _ => subset_rfl) j))
      le_rfl)
  have hmeas' := auxRun_reached_meas hk (hSm.inter hs1) fun j hj => (hTm j hj).inter (b1 j hj)
  have hs' : ∀ j, stageReached (StartO ∩ StartS) (fun j => T c j ∩ TS c j) j ⊆
      stageReached StartO (T c) j := hsub fun _ => Set.inter_subset_left
  -- the terminal interval
  obtain ⟨g1, g2, g3, g4⟩ := hT c hc.1 hc.2.1 (StartO ∩ StartS) (fun j => T c j ∩ TS c j)
    (1 / 10 + 1 / 10) (d₀ * kk - (d₀ - d₁) / 2 * kk) (by norm_num) hmeas' (b2 j₀ hj₀N)
    (fun ω hω => by
      obtain ⟨f1, f2, f3, f4, f5, -, f7⟩ := b4 j₀ hj₀N ω hω
      exact ⟨f1, f2, f3, f4, f5, f7⟩)
    (fun j hj hjN ω hω i hi => by
      rw [hds]
      exact ((hW (j + 1) hjN ω (hs' _ hω)).2.2.1 j (Nat.lt_succ_self j) i hi).2
        (hj₀.trans (gridTime_mono F.g (hk.monotone hj))))
    (fun j hj hjN ω hω => by
      have := (hW j hjN ω (hs' j hω)).2.1 j le_rfl
      rw [(hev ω).1, (hev ω).2, haρF] at this
      exact this)
    b3
  refine ⟨fun j hj => ((hTm j hj).inter (b1 j hj)).inter (g1 j hj),
    fun j hj => jfb_mono (g3 j hj) subset_rfl (by norm_num), fun j hj ω hω => ?_⟩
  have hω' := hW j hj ω (hsub (U := fun j => T c j ∩ TS c j ∩ TS₃ c j)
    (fun _ => Set.inter_subset_left.trans Set.inter_subset_left) j hω)
  refine ⟨hω'.1, fun hjN => ?_⟩
  obtain ⟨ν, u1, u2, u3, u4⟩ := hω'.2.2.2 hjN
  refine ⟨ν, u1, u2, u3, u4, Q₃ c ω, ?_⟩
  have h5 := g4 ω (hjN ▸ hω)
  have h6 := (hev ω).2 (F.k F.N)
  rw [haρF] at h6
  rw [h6]
  exact warmEnd_mono h5 (le_of_eq (by ring))

end AuxRun

/-- The lists of §27 (Definition 11 [pa:lists]). -/
def AdmList (𝔪 𝔟 : ℝ) (l : ℕ) [NeZero l] (kk : ℕ) (p : Fin kk → Site l) : Prop :=
  ∃ (root : ℤ × ℤ) (nn h H : ℕ) (D : List (ℤ × ℤ)), IsListFrom root nn h H D ∧
    ListWin 0.0013 9e-6 𝔪 𝔟 nn h H kk ∧
    ∃ e : D.length = kk, ∀ s, p (Fin.cast e s) = listSite l D s

/-- **The auxiliary runs in the central range**: the auxiliary run of one list of Definition 11
[pa:lists] with causal pass events. -/
def ListRun : Prop := ∀ Cc : ℝ, 0 < Cc → ∃ Cw : ℝ, 1 ≤ Cw ∧
  AuxAt winC MtC Cc AdmList Cw (1 - 1 / 300)

/-- The input of the auxiliary run of a list: the same run with causal pass events, the lines
`AuxLines` (the bounds of `end_inputs`), and the first proposal of §16.3. -/
theorem list_ord (h : Asm.Units)
    (hF : ∀ cg Cg : ℝ, 0 < cg → 0 < Cg → FirstStmt 2.9e-7 cg Cg) (Cc : ℝ) (hCc : 0 < Cc) :
    ∃ CS Cst : ℝ, 1 ≤ CS ∧ 1 ≤ Cst ∧ AuxOrd winC MtC Cc AdmList CS (1 - 1 / 600) Cst 9e-6 := by
  have haE : (0 : ℝ) < 2.9e-7 := by norm_num
  obtain ⟨cg, Cg, hcg, hCg, hframe⟩ := auxRun_frame
  obtain ⟨CS, hCS, hfirst⟩ := hF cg Cg hcg hCg
  obtain ⟨Ca, Bc, Bs, CP, hCa, hBc, hBs, hCP, H⟩ :=
    centralCausal_run 2.9e-7 cg Cg haE hcg hCg h
  obtain ⟨Cm, Cv', Cx, H⟩ := H 10000 (by norm_num)
  obtain ⟨Cst, hCst, hend⟩ := end_inputs cg Cg Bs CP Cx hcg hCg hBs hCP
  obtain ⟨CPr, am, ap, Cb, Cv, -, -, -, hcen⟩ := cenRun_of_units h
  refine ⟨CS, Cst, hCS, hCst, fun aρ B₀ δ haρ hB₀ hδ => ?_⟩
  obtain ⟨L₁, hcen⟩ := hcen 0 Cc hCc aρ B₀ 1 δ haρ hB₀ one_pos hδ
  obtain ⟨aS, aEnd, bS, L₂, haS, haEnd, hbS, hbS1, -, H⟩ := H 0 (B₀ + 1) 1 aρ 2 Cc
    ⟨by linarith, one_pos, haρ, two_pos, hCc⟩
  have haEnd0 : 0 < aEnd := haS.trans haEnd
  refine ⟨max (max L₁ L₂) 1, fun L₀ hL₀ => ?_⟩
  simp only [max_le_iff] at hL₀
  obtain ⟨⟨hl1, hl2⟩, hl3⟩ := hL₀
  obtain ⟨θ₀, Ag1, M1, hθ1, hθ2, hcen⟩ := hcen L₀ hl1
  obtain ⟨Cs, jmax, C, ϑ, Ag2, 𝔪2, hCs, hC, hϑ, H⟩ := H L₀ hl2
  obtain ⟨C₁, CY', 𝔪3, hC₁, -, hcin⟩ := central_inputs 2.9e-7 cg Cg 10000 Bs CP (B₀ + 1) aρ 2 Cc
    aEnd bS L₀ C ϑ 9e-6 haE hcg hCg (by norm_num) hBs hCP (by linarith) haρ hCc haEnd0 hbS hbS1
    hl3 hC hϑ (by norm_num)
  obtain ⟨C₁', CY, 𝔪4, -, hCY, hein⟩ := hend (B₀ + 1) aρ Cc aEnd bS L₀ C ϑ (by linarith) haρ hCc
    haEnd0 hbS hbS1 hl3 hC hϑ
  have hab : (0 : ℝ) < abExp 9e-6 := by
    unfold abExp dExp
    exact lt_min (by norm_num) (by norm_num)
  refine ⟨C₁, CY, abExp 9e-6, θ₀, hC₁, hCY, hab, hθ1, hθ2, fun f r₁ hf hr₁ => ?_⟩
  obtain ⟨Ag3, 𝔪5, hfst⟩ := hfirst 0.0013 9e-6 10000 (B₀ + 1) aρ Ca Cs Bc L₀ jmax (by norm_num)
    (by norm_num) (by norm_num) (by linarith) haρ hCa hCs hBc hl3 (1 / 600) f r₁ (by norm_num)
    hf hr₁
  obtain ⟨𝔪6, hincr⟩ := centralExport_incr_tests (B₀ + 1) 1
  obtain ⟨M2, hframe⟩ := hframe B₀ (by linarith)
  obtain ⟨𝔪R, hR⟩ := centralFrame_root 2.9e-7 cg Cg haE 10000
  obtain ⟨𝔪D, hD⟩ := centralFrame_delta 2.9e-7 cg Cg haE ⟨1, 0, C, ϑ⟩ hϑ hC (min δ (1 / 4))
    (lt_min hδ (by norm_num)) 10000
  obtain ⟨Mb, hMb⟩ : ∃ Mb : ℝ,
      Mb = max (max 𝔪2 (max 𝔪3 𝔪4)) (max (max 𝔪5 𝔪6) (max 𝔪R 𝔪D)) := ⟨_, rfl⟩
  refine ⟨max Ag1 (max Ag2 Ag3), max (max M1 M2) (max (max (2 * Mb) 4) (5 / r₁)), ?_⟩
  intro θ h1 h2 h3 Ag hAg M hM n F l _ hAt
  simp only [max_le_iff] at hAg hM
  obtain ⟨hAg1, hAg2, hAg3⟩ := hAg
  obtain ⟨⟨hM1, hM2⟩, ⟨hMMb, hM4⟩, hMr⟩ := hM
  have h𝔪M : F.𝔪 ≤ M := hAt.1
  have hM𝔪 : M ≤ 2 * F.𝔪 := hAt.2.1
  have h𝔪b : Mb ≤ F.𝔪 := by linarith
  rw [hMb] at h𝔪b
  simp only [max_le_iff] at h𝔪b
  obtain ⟨⟨h𝔪2, h𝔪3, h𝔪4⟩, ⟨h𝔪5, h𝔪6⟩, h𝔪R, h𝔪D⟩ := h𝔪b
  have hfr := hframe M hM2 aρ L₀ Ag F l hAt
  have hρ : F.aρ = aρ := hAt.2.2.2.2.2.1
  have hfr2 : StageFrame 2.9e-7 cg Cg 10000 (B₀ + 1) L₀ Ag2 F.𝔪 F.𝔟 l F.E F.m F.g F.N F.k :=
    centralFrame_meshMono 2.9e-7 cg Cg _ _ _ _ _ _ _ l _ _ n _ _ _ hAg2 hfr
  have hfr3 : StageFrame 2.9e-7 cg Cg 10000 (B₀ + 1) L₀ Ag3 F.𝔪 F.𝔟 l F.E F.m F.g F.N F.k :=
    centralFrame_meshMono 2.9e-7 cg Cg _ _ _ _ _ _ _ l _ _ n _ _ _ hAg3 hfr
  have e4 : (1e4 : ℝ) = 10000 := by norm_num
  have hfr4 : StageFrame 2.9e-7 cg Cg 1e4 (B₀ + 1) L₀ Ag F.𝔪 F.𝔟 l F.E F.m F.g F.N F.k := by
    rw [e4]
    exact hfr
  have hRF := (hein F.𝔪 F.𝔟 Ag h𝔪4 l F.E F.m n (fun _ => Unit) F.g F.N F.k hfr4).1
  rw [e4] at hRF
  refine ⟨hRF, fun Ωs _ P _ κ => ?_⟩
  have h𝔪2' : (2 : ℝ) ≤ F.𝔪 := by linarith
  have h𝔪0 : 0 < F.𝔪 := by linarith
  have h𝔟0 : 0 < F.𝔟 := hAt.2.2.1
  have h𝔟1 : 1 < F.𝔟 := by
    by_contra hc
    have h5 : F.𝔟 ^ (10000 : ℝ) ≤ 1 := Real.rpow_le_one h𝔟0.le (not_lt.1 hc) (by norm_num)
    linarith [hAt.2.2.2.2.1]
  have hY : 0 < F.m.im := by
    have := (hR _ L₀ Ag F.𝔪 F.𝔟 l F.E F.m n F.g F.N F.k h𝔪R hfr).1
    linarith
  have hΔ := (hD _ L₀ Ag F.𝔪 F.𝔟 l F.E F.m n F.g F.N F.k h𝔪D hfr).2
  change C * F.m.im ^ (-(0.15 : ℝ)) + F.𝔟 ^ (-ϑ) ≤ min δ (1 / 4) at hΔ
  have hdiv : IsStageDiv F.g L₀ (dExp * Real.log F.𝔟) (60 * Real.log F.𝔪) F.N F.k :=
    hfr.2.2.2.2.2.2.2.2.2.2
  have hk : StrictMono F.k := hdiv.1
  have hsN : gridTime F.g (F.k F.N) = 60 * Real.log F.𝔪 := hdiv.2.2.2.1
  have hlB : (l : ℝ) ≤ F.𝔪 ^ (B₀ + 1 + 1) := hfr.2.2.2.2.2.1
  have hM0 : 0 < M := by linarith
  -- the three runs
  have hNear : F.Near F.m.im (F.m / (F.m.im : ℂ)) := by
    have h0 : 0 ≤ F.𝔪 ^ (-(10 : ℝ)) := Real.rpow_nonneg h𝔪0.le _
    refine ⟨by rw [Complex.div_ofReal_im, div_self hY.ne'], ?_, ?_⟩
    · rw [sub_self, abs_zero]
      exact h0
    · rw [sub_self, norm_zero]
      exact h0
  obtain ⟨S1, T1, hT1, hS1m, hS1p, hrun1⟩ :=
    hcen θ h1 h2 h3 Ag hAg1 M hM1 n F l hAt _ _ hNear Ωs P κ
  obtain ⟨S2, hS2⟩ : ∃ S2 : Set (GridSpace (Site l) n Ωs),
      S2 = startEvent' F.E F.𝔪 F.𝔟 cg (((l : ℝ) ^ 2) ^ (-aρ)) Ca Cs Bc jmax F.m F.g (F.k 0) ∩
        startPot F.𝔪 F.g (F.k 0) := ⟨_, rfl⟩
  classical
  obtain ⟨hS2m, hS2p, Hκ⟩ := H F.𝔪 F.𝔟 h𝔪2 l F.E F.m n Ωs P F.g F.N F.k hfr2 _ (auxRun_fam l)
  rw [← hS2] at hS2m hS2p Hκ
  obtain ⟨T2, hT2, Hc⟩ := Hκ κ
  have hinc := (hincr F.𝔪 h𝔪6 l n Ωs P F.g F.k F.N hk hdiv.2.1 hlB fun _ => True).2
    (fun _ _ => 0) trivial
  have : IsProbabilityMeasure (stdGauss (Site l)) := by
    unfold stdGauss
    infer_instance
  have : IsProbabilityMeasure (gridMeasure (ι := Site l) P) := by
    unfold gridMeasure
    infer_instance
  have hMi : M⁻¹ * 5 ≤ r₁ := by
    rw [inv_mul_le_iff₀ hM0]
    have := (div_le_iff₀ hr₁).1 hMr
    linarith
  have h𝔪i : F.𝔪⁻¹ ≤ 2 * M⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ hM0, inv_mul_le_iff₀ h𝔪0]
    linarith
  have hM0i : 0 ≤ M⁻¹ := inv_nonneg.2 hM0.le
  have hstart : 1 - r₁ ≤ (gridMeasure P).real (S1 ∩ S2) := by
    have hd := measureReal_inter_add_sdiff (μ := gridMeasure (ι := Site l) P) (s := S1)
      (gridPast_le _ _ hS2m)
    have h6 : (gridMeasure P).real (S1 \ S2) ≤ (gridMeasure P).real S2ᶜ :=
      measureReal_mono fun ω hω => hω.2
    rw [probReal_compl_eq_one_sub (gridPast_le _ _ hS2m)] at h6
    rw [Real.rpow_neg_one] at hS1p hS2p
    linarith
  refine ⟨S1 ∩ S2, fun c j => T1 c j ∩ T2 c j ∩ centralExport_incr F.𝔪 F.g F.k j,
    fun c c' j ω hcc => by simp only [Set.mem_inter_iff, hT1 c c' j ω hcc, hT2 c c' j ω hcc],
    fun c hc => ?_, fun kk p hp => ?_⟩
  · obtain ⟨a1, a2, a3⟩ := hrun1 c hc
    have hpre : ∀ (ω : GridSpace (Site l) n Ωs) (j : ℕ),
        stagePre' F.E F.𝔪 F.𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) F.m F.g c F.k ω j =
          (histOf c ω).pre F j :=
      fun ω j => by rw [(hist_eval F c ω).1 j, hρ]
    have hdat : ∀ (ω : GridSpace (Site l) n Ωs) (i : ℕ),
        stageData' F.E F.𝔪 F.𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) F.m F.g c F.k ω i =
          (histOf c ω).dat F i :=
      fun ω i => by rw [(hist_eval F c ω).2 i, hρ]
    obtain ⟨c1, c2, c3, c4⟩ := hc
    have hall : ∀ j ω, j ≤ F.N → c.AllowedAt' (F.𝔟 ^ (-bcExp)) j ω
        (stagePre' F.E F.𝔪 F.𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) F.m F.g c F.k ω j) :=
      fun j ω hj => by
        rw [hpre]
        exact c3 j ω hj
    have hgeo : ∀ j ω, j ≤ F.N → CellGeom
        (stagePre' F.E F.𝔪 F.𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) F.m F.g c F.k ω j) (c.cell j) Cc :=
      fun j ω hj => by
        rw [hpre]
        exact c4 j ω hj
    obtain ⟨-, hTm, hrej, hnode, -⟩ := Hc c c1 c2 hall hgeo
    have hsub1 : ∀ j, stageReached (S1 ∩ S2)
        (fun j => T1 c j ∩ T2 c j ∩ centralExport_incr F.𝔪 F.g F.k j) j ⊆
        stageReached S1 (T1 c) j := fun j =>
      reached_mono Set.inter_subset_left
        (fun _ => Set.inter_subset_left.trans Set.inter_subset_left) j
    have hsub2 : ∀ j, stageReached (S1 ∩ S2)
        (fun j => T1 c j ∩ T2 c j ∩ centralExport_incr F.𝔪 F.g F.k j) j ⊆
        stageReached S2 (T2 c) j := fun j =>
      reached_mono Set.inter_subset_right
        (fun _ => Set.inter_subset_left.trans Set.inter_subset_right) j
    refine ⟨hS1m.inter hS2m, hstart,
      fun j hj => ((a1 j hj).inter (hTm j hj)).inter (hinc.1 j hj), fun j hj => ?_,
      fun j hj ω hω => ?_⟩
    · have u := stb_jfb_union (Real.rpow_nonneg hM0.le _) (Real.rpow_nonneg h𝔪0.le _) (a2 j hj)
        (hrej j hj)
      have v := stb_jfb_union
        (add_nonneg (Real.rpow_nonneg hM0.le _) (Real.rpow_nonneg h𝔪0.le _))
        (div_nonneg (Real.rpow_nonneg h𝔪0.le _) (by norm_num : (0 : ℝ) ≤ 128)) u (hinc.2 j hj)
      refine stb_jfb_le ?_ (stb_jfb_mono ?_ v)
      · rw [Real.rpow_neg_one, Real.rpow_neg_one]
        linarith
      · rintro ω ⟨hr, hnT⟩
        by_cases e1 : ω ∈ T1 c j
        · by_cases e2 : ω ∈ T2 c j
          · exact Or.inr fun e3 => hnT ⟨⟨e1, e2⟩, e3⟩
          · exact Or.inl (Or.inr ⟨hsub2 j hr, e2⟩)
        · exact Or.inl (Or.inl ⟨hsub1 j hr, e1⟩)
    · obtain ⟨hStart, hTs⟩ := (auxRun_mem_reached _ _ _ _).1 hω
      have hpot : ω ∈ startPot F.𝔪 F.g (F.k 0) := by
        have := hStart.2
        rw [hS2] at this
        exact this.2
      have hpt : ∀ j' < j, ω ∈ potTest F.𝔪 F.g F.k j' := fun j' hj' x =>
        (hTs j' hj').2 (F.k (j' + 1)) (hk.monotone (Nat.le_succ _)) le_rfl x
      have hW := a3 j hj ω (hsub1 j hω)
      obtain ⟨hnodes, hpres, -⟩ := hnode j hj ω (hsub2 j hω)
      have hnode' : ∀ i, F.k 0 ≤ i → i ≤ F.k j →
          OrdAt Bs CP C ϑ F.𝔪 F.𝔟 l F.E F.m ((histOf c ω).dat F i) (gridTime F.g i) ∧
          LateLines ((histOf c ω).dat F i) F.𝔪 F.𝔟 (gridTime F.g i) Cx := fun i hi hi' => by
        obtain ⟨g1, g2⟩ := hnodes i hi hi'
        rw [hdat] at g1 g2
        exact ⟨g1.1, g2⟩
      have hpre' : ∀ j' ≤ j,
          OrdAt Bs CP C ϑ F.𝔪 F.𝔟 l F.E F.m ((histOf c ω).pre F j') (gridTime F.g (F.k j')) ∧
          SpatialFirst ((histOf c ω).pre F j')
            ↑(Finset.univ.image fun x z : Site l => (torusDist x z : ℝ)) aEnd bS
            (capLen F.𝔟 (dExp * Real.log F.𝔟) (gridTime F.g (F.k j'))) C ∧
          LateLines ((histOf c ω).pre F j') F.𝔪 F.𝔟 (gridTime F.g (F.k j')) Cx :=
        fun j' hj' => by
          obtain ⟨g1, g2, -⟩ := hpres j' hj'
          rw [hpre] at g1 g2
          exact ⟨g1.1.1, g1.2, g2⟩
      have hci := (hcin F.𝔪 F.𝔟 Ag h𝔪3 l F.E F.m n Ωs F.g F.N F.k hfr).2 _ (auxRun_fam l) κ c ω
        (fun j hj => hall j ω hj) (fun j hj => hgeo j ω hj) hpot
      have hei := (hein F.𝔪 F.𝔟 Ag h𝔪4 l F.E F.m n Ωs F.g F.N F.k hfr4).2 κ c ω
      have hjoin : ∀ j' ≤ j,
          SrcJoinOK ((histOf c ω).pre F j') ((histOf c ω).dat F (F.k j')) F.𝔟 C₁ :=
        fun j' hj' => by
          have := hci.2 j' (hj'.trans hj) (fun i hi => hpt i (hi.trans_le hj')) (fun i hi => by
            rw [hpre]
            exact ⟨(hpre' i (hi.trans hj')).1, (hpre' i (hi.trans hj')).2.1⟩)
          rwa [hpre, hdat] at this
      refine ⟨hW.1, auxRun_lines F (histOf c ω) (Cx := Cx) (Bs := Bs) (CP := CP) (C := C)
        (ϑ := ϑ) hk hj hnode' (fun j' hj' => ⟨(hpre' j' hj').1, (hpre' j' hj').2.2⟩) hjoin
        (fun kk hkk => ?_) (fun i hi hi' h51 g1 g2 => ?_) (fun j' hj' h51 g1 g2 => ?_)
        fun hjN => ?_⟩
      · refine ⟨fun i hi hi' g1 => ?_, fun j' hj' g1 => ?_⟩
        · have := (hci.1 kk hkk).1 i hi hi'
          rw [hdat] at this
          exact this g1
        · have := (hci.1 kk hkk).2 j' hj'
          rw [hpre] at this
          exact this g1
      · have := hei.1 i hi hi' h51
        rw [hdat] at this
        exact this g1 g2
      · have := hei.2 j' hj' h51
        rw [hpre] at this
        exact (this g1 g2).1
      · have hreal := (hW.2 hjN).1
        subst hjN
        exact auxRun_stateEnd F (histOf c ω) hk h𝔪0 hY h𝔟1 hsN (hΔ.trans (min_le_right _ _))
          (hΔ.trans (min_le_left _ _))
          (hnode' (F.k F.N) (hk.monotone (Nat.zero_le _)) le_rfl).1.1 hreal
  · obtain ⟨root, nn, hh, H', D, hD', hwin, e, hps⟩ := hp
    subst e
    have hpD : p = listSite l D := funext fun s => by simpa using hps s
    subst hpD
    have h1kk : 1 ≤ D.length := by
      have h4 := hD'.length_ge
      have hH : 0 < H' := by
        have := lt_of_lt_of_le (Real.rpow_pos_of_pos h𝔟0 0.0013) hwin.2.1
        exact_mod_cast this
      have h5 : 0 < nn * H' := Nat.mul_pos hwin.1 hH
      omega
    refine ⟨h1kk, hwin.2.2.2, ?_⟩
    obtain ⟨StartS, q, hSm, hqm, hSj, hSg⟩ := hfst F.𝔪 F.𝔟 h𝔪5 l F.E F.m n Ωs P F.g F.N F.k hfr3
      hAt.2.2.2.2.2.2.2.2.2.1 root nn hh H' D hD' hwin
    rw [← hS2] at hSj hSg
    refine ⟨StartS, q, hSm, hqm,
      stb_jfb_mono (Set.inter_subset_inter_left _ Set.inter_subset_right) hSj, fun ω hω => ?_⟩
    rw [hρ]
    exact hSg ω ⟨hω.1.2, hω.2⟩

/-- The auxiliary runs in the central range from `TermRunStmt`. -/
theorem list_run (hF : ∀ cg Cg : ℝ, 0 < cg → 0 < Cg → FirstStmt 2.9e-7 cg Cg)
    (hS : SourceRunStmt) (hT : TermRunStmt) : ListRun := by
  intro Cc hCc
  obtain ⟨CS, Cst, h1, h2, hO⟩ := list_ord Stage.prop_units hF Cc hCc
  obtain ⟨Cw, hCw, h⟩ := aux_run winC MtC Cc AdmList CS _ Cst 9e-6 h1 h2 le_rfl hS hT hO
  exact ⟨Cw, hCw, h _ (by norm_num)⟩

end Anderson2D.Assign
