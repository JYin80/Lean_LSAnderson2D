module

public import AndersonEdge.Stage.WarmTail

/-!
# The induction along the joins of the warm stage (§§17.3–18.3)
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Warm Anderson2D.CommonJump Anderson2D.Stage Anderson2D.PathWarm

noncomputable section

namespace AndersonEdge

variable {l : ℕ} [NeZero l]

/-- The pencil of the join equation of §18.2 [inw:12.2] with zero correction. -/
private theorem warmRunAux_pencil_zero (d : RespData l) (v : Site l → ℂ) :
    CommonJump.pencil (realL d) 1 (jumpPhi d 0) v =
      (realL d).map Complex.ofReal - Complex.I • (1 : Matrix (Site l) (Site l) ℂ) - diagonal v := by
  simp [CommonJump.pencil, jumpPhi]

/-- The fixed point with zero correction is unique in every ball of radius `t < 1` at a positive
solution. -/
private theorem warmRunAux_jumpOk_root {d : RespData l} (hd : RootState d) (hL : (realL d).IsSymm)
    (hroot : d.C⁻¹ = (realL d).map Complex.ofReal - Complex.I • (1 : Matrix (Site l) (Site l) ℂ))
    {t : ℝ} (ht0 : 0 ≤ t) (ht : t < 1) : JumpOk d 0 t := by
  obtain ⟨hβ, -, H, E, hH, hν, hG⟩ := hd
  have hy : ∀ x, 0 < d.y x := hν.2.2
  set S : Matrix (Site l) (Site l) ℂ := (realL d).map Complex.ofReal with hS
  have hSH : S.IsHermitian := by
    refine Matrix.IsHermitian.ext fun x z => ?_
    simp only [hS, Matrix.map_apply, Complex.star_def, Complex.conj_ofReal]
    rw [hL.apply]
  have hI : Complex.I • (1 : Matrix (Site l) (Site l) ℂ) = diagonal fun _ => Complex.I :=
    Matrix.smul_one_eq_diagonal _
  have hdet : IsUnit d.C.det := by
    by_contra hn
    rw [Matrix.nonsing_inv_apply_not_isUnit _ hn] at hroot
    have h := congrArg Complex.im (congrFun (congrFun hroot 0) 0)
    simp [hS] at h
  have hCinv : (S - diagonal fun _ => Complex.I) * d.C = 1 := by
    rw [← hI, ← hroot]
    exact nonsing_inv_mul _ hdet
  have hres : CommonJump.resolvent (realL d) = d.C := by
    rw [CommonJump.resolvent, ← hroot]
    exact Matrix.nonsing_inv_nonsing_inv _ hdet
  have hCx : ∀ x, d.C x x = ((d.β * d.y x : ℝ) : ℂ) * d.ν x := fun x => by
    have h1 : (Real.sqrt (d.y x) : ℂ) * (Real.sqrt (d.y x) : ℂ) = (d.y x : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hy x).le]
    have h2 : d.G x x = d.ν x := by rw [hG]; exact (hν.2.1 x).symm
    simp only [RespData.C, of_apply, h2]
    push_cast
    linear_combination (d.β : ℂ) * d.ν x * h1
  have hw0 : ∀ x, 0 < jumpW d x := fun x => mul_pos hβ (pow_pos (hy x) 2)
  have him : ∀ x, (d.C x x).im = jumpW d x * Complex.I.im := fun x => by
    rw [hCx, Complex.im_ofReal_mul, Complex.I_im, mul_one, jumpW]
    change d.β * d.y x * d.y x = _
    ring
  have hpen0 : CommonJump.pencil (realL d) 1 (jumpPhi d 0) 0 = d.C⁻¹ := by
    rw [warmRunAux_pencil_zero, hroot]
    simp [hS]
  refine ⟨0, ⟨fun x => by simpa using ht0, funext fun x => ?_⟩, fun v ⟨hv, hfix⟩ => ?_⟩
  · rw [fieldMap, hpen0, hres, Matrix.nonsing_inv_nonsing_inv _ hdet]
    simp
  have hvim : ∀ x, 0 < (Complex.I + v x).im := fun x => by
    have h1 := (Complex.abs_im_le_norm (v x)).trans (hv x)
    have h2 := neg_abs_le (v x).im
    rw [Complex.add_im, Complex.I_im]
    linarith
  have hpen : CommonJump.pencil (realL d) 1 (jumpPhi d 0) v =
      S - diagonal fun x => Complex.I + v x := by
    rw [warmRunAux_pencil_zero, hI, sub_sub, diagonal_add]
  have hunit : IsUnit (S - diagonal fun x => Complex.I + v x).det := by
    have h := root_det_ne_zero hSH (E := 0) one_pos hvim
    rw [root_pencil_eq] at h
    simpa using isUnit_iff_ne_zero.2 h
  have hu := prop_asm_halfplane_unique hSH hw0 (fun _ => by simp) hvim hCinv
    (mul_nonsing_inv _ hunit)
    him fun x => by
      have h := congrFun hfix x
      rw [fieldMap, hpen, hres, div_eq_iff (Complex.ofReal_ne_zero.2 (hw0 x).ne'),
        Matrix.sub_apply] at h
      rw [h]
      ring
  funext x
  have h := congrFun hu x
  simpa using h

section Congr

variable {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The matrix `L = Re C⁻¹` before a join is symmetric for symmetric corrections. -/
private theorem warmRunAux_pre_symm (E 𝔪 γ 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n)
    {ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ} (k : ℕ → ℕ)
    (hs : ∀ j ω, (ℰ j ω).IsSymm) (ω : GridSpace (Site l) n Ωs) (j : ℕ) :
    (realL (stagePreE E 𝔪 γ 𝔟 ρ m g ℰ k ω j)).IsSymm := by
  have hsum : (∑ j' ∈ Finset.range j, ℰ j' ω)ᵀ = ∑ j' ∈ Finset.range j, ℰ j' ω := by
    rw [transpose_sum]
    exact Finset.sum_congr rfl fun j' _ => (hs j' ω).eq
  have hH : (stageBaseE m.im ℰ ω j)ᵀ = stageBaseE m.im ℰ ω j := by
    simp only [stageBaseE, transpose_add, hopping_transpose_eq, transpose_smul, ← transpose_map,
      hsum]
  obtain ⟨d, hd⟩ : ∃ d, d = stagePreE E 𝔪 γ 𝔟 ρ m g ℰ k ω j := ⟨_, rfl⟩
  have hG : d.Gᵀ = d.G := by
    rw [hd]
    simp only [stagePreE, stagePreOfE, baseData, transpose_smul, transpose_nonsing_inv,
      fieldPencil, respHam', transpose_sub, transpose_add, hH, diagonal_transpose, transpose_one]
  have hC : d.Cᵀ = d.C := by
    ext a b
    have h := congrFun (congrFun hG a) b
    simp only [transpose_apply] at h
    simp only [transpose_apply, RespData.C, of_apply, h]
    ring
  have hCi : (d.C⁻¹)ᵀ = d.C⁻¹ := by
    rw [transpose_nonsing_inv, hC]
  rw [← hd]
  ext x z
  have h := congrFun (congrFun hCi x) z
  simp only [transpose_apply] at h
  simp only [transpose_apply, realL, of_apply, h]

/-- The last join at or before a node before `k_{J+1}` is at most `J`. -/
private theorem warmRunAux_lastJoin_le {k : ℕ → ℕ} (hk : StrictMono k) {J i : ℕ}
    (hi : i < k (J + 1)) : lastJoin k i ≤ J := by
  unfold lastJoin
  by_contra h
  have h1 : 0 < Nat.findGreatest (fun j => k j ≤ i) i := by omega
  have h2 := Nat.findGreatest_of_ne_zero (P := fun j => k j ≤ i) rfl h1.ne'
  have h3 := hk.monotone (show J + 1 ≤ Nat.findGreatest (fun j => k j ≤ i) i by omega)
  omega

/-- The last join of a node of stage `j` is `j`. -/
private theorem warmRunAux_lastJoin {k : ℕ → ℕ} (hk : StrictMono k) {j i : ℕ} (hi : k j ≤ i)
    (hi' : i < k (j + 1)) : lastJoin k i = j := by
  refine le_antisymm (warmRunAux_lastJoin_le hk hi') ?_
  exact Nat.le_findGreatest ((hk.le_apply).trans hi) hi

variable (E 𝔪 γ 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n)

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The base before join `j` reads the corrections at the joins `< j`. -/
private theorem warmRunAux_base_congr
    {ℰ ℰ' : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ}
    {ω : GridSpace (Site l) n Ωs} {j : ℕ} (h : ∀ j' < j, ℰ j' ω = ℰ' j' ω) :
    stageBaseE m.im ℰ ω j = stageBaseE m.im ℰ' ω j := by
  unfold stageBaseE
  rw [Finset.sum_congr rfl fun j' hj' => h j' (Finset.mem_range.1 hj')]

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The root after join `j` reads the corrections at the joins `≤ j`. -/
private theorem warmRunAux_post_congr
    {ℰ ℰ' : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ}
    (k : ℕ → ℕ) {ω : GridSpace (Site l) n Ωs} {j : ℕ} (h : ∀ j' ≤ j, ℰ j' ω = ℰ' j' ω)
    (ν : Option (Site l → ℂ)) :
    stagePostE E 𝔪 γ 𝔟 m g ℰ k ω j ν = stagePostE E 𝔪 γ 𝔟 m g ℰ' k ω j ν := by
  have hP : stagePreOfE E 𝔪 γ m g ℰ k ω j ν = stagePreOfE E 𝔪 γ m g ℰ' k ω j ν := by
    simp only [stagePreOfE, warmRunAux_base_congr m fun j' hj' => h j' hj'.le]
  unfold stagePostE
  rw [hP, h j le_rfl]

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The root before join `j` reads the corrections at the joins `< j`. -/
private theorem warmRunAux_preRoot_congr
    {ℰ ℰ' : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ}
    (k : ℕ → ℕ) {ω : GridSpace (Site l) n Ωs} : ∀ j, (∀ j' < j, ℰ j' ω = ℰ' j' ω) →
      stagePreRootE E 𝔪 γ 𝔟 ρ m g ℰ k ω j = stagePreRootE E 𝔪 γ 𝔟 ρ m g ℰ' k ω j
  | 0, _ => rfl
  | j + 1, h => by
    simp only [stagePreRootE]
    rw [warmRunAux_base_congr m h, warmRunAux_preRoot_congr k j fun j' hj' => h j' (by omega),
      warmRunAux_post_congr E 𝔪 γ 𝔟 m g k fun j' hj' => h j' (by omega)]

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The state before join `j` reads the corrections at the joins `< j` (§§17.3–18.3). -/
private theorem warmRunAux_preE_congr
    {ℰ ℰ' : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ}
    (k : ℕ → ℕ) {ω : GridSpace (Site l) n Ωs} {j : ℕ} (h : ∀ j' < j, ℰ j' ω = ℰ' j' ω) :
    stagePreE E 𝔪 γ 𝔟 ρ m g ℰ k ω j = stagePreE E 𝔪 γ 𝔟 ρ m g ℰ' k ω j := by
  simp only [stagePreE, stagePreOfE, warmRunAux_base_congr m h,
    warmRunAux_preRoot_congr E 𝔪 γ 𝔟 ρ m g k j h]

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The state at a node before `k_{J+1}` reads the corrections at the joins `≤ J` (§§17.3–18.3). -/
private theorem warmRunAux_dataE_congr
    {ℰ ℰ' : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ}
    {k : ℕ → ℕ} (hk : StrictMono k) {ω : GridSpace (Site l) n Ωs} {J i : ℕ}
    (hi : i < k (J + 1)) (h : ∀ j' ≤ J, ℰ j' ω = ℰ' j' ω) :
    stageDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω i = stageDataE E 𝔪 γ 𝔟 ρ m g ℰ' k ω i := by
  by_cases h0 : i < k 0
  · simp only [stageDataE, h0, ↓reduceIte]
  · have hle := warmRunAux_lastJoin_le hk hi
    have hR : stageRootE E 𝔪 γ 𝔟 ρ m g ℰ k ω i = stageRootE E 𝔪 γ 𝔟 ρ m g ℰ' k ω i := by
      simp only [stageRootE, h0, ↓reduceIte]
      rw [warmRunAux_base_congr m fun j' hj' => h j' (by omega),
        warmRunAux_preRoot_congr E 𝔪 γ 𝔟 ρ m g k _ fun j' hj' => h j' (by omega),
        warmRunAux_post_congr E 𝔪 γ 𝔟 m g k fun j' hj' => h j' (by omega)]
    simp only [stageDataE, h0, ↓reduceIte, hR]
    rw [warmRunAux_base_congr m fun j' hj' => h j' (by omega)]

end Congr

section Process

variable {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

/-- The corrections stopped at join `J`: `ℰ_j` for `j < J` and `0` from `J` on. -/
def warmTrunc {Ω : Type*} (J : ℕ) (ℰ : ℕ → Ω → Matrix (Site l) (Site l) ℝ) :
    ℕ → Ω → Matrix (Site l) (Site l) ℝ := fun j ω => if j < J then ℰ j ω else 0

/-- An adapted family of corrections that is allowed at every incoming state, on cells of the join
geometry, has the hypotheses `CorrHyp` of the step units at `C_J = 2`. -/
theorem warmCorr_hyp {E u γ 𝔟 ρ Cc : ℝ} {m : ℂ} {g : GridNodes n} {k : ℕ → ℕ} {N : ℕ}
    (hγ : 0 < γ) (hu : 0 < u) (h𝔟 : 1 < 𝔟) (hY : 0 < m.im) (hYm : m.im ^ 2 * γ ≤ 1) {κc : Type}
    (a : StageCorr' l (GridSpace (Site l) n Ωs) κc)
    (hΦ : ∀ j i, Measurable[gridPast (k j)] (fun ω => a.Φ j ω i))
    (hV : ∀ j i, Measurable[gridPast (k j)] (fun ω => a.V j ω i))
    (hall : ∀ j ω, j ≤ N → a.AllowedAt' (𝔟 ^ (-bcExp)) j ω
      (stagePreE E u γ 𝔟 ρ m g (stageCorrE' a) k ω j))
    (hgeom : ∀ j ω, j ≤ N →
      CellGeom (stagePreE E u γ 𝔟 ρ m g (stageCorrE' a) k ω j) (a.cell j) Cc) :
    CorrHyp E u γ 𝔟 ρ m g k N 2 Cc (stageCorrE' a) := by
  have hs : ∀ j ω, (stageCorrE' a j ω).IsSymm := stageCorrE'_isSymm a
  refine ⟨⟨hs, stageCorrE'_measurable k a hΦ hV⟩,
    stageCorrE'_normLe a _ 𝔟 2 N h𝔟.le one_le_two (fun j ω _ => ?_)
      (fun j ω _ => warmRunAux_pre_symm E u γ 𝔟 ρ m g k hs ω j) hall,
    stageCorrE'_range a _ Cc N hgeom⟩
  have ht : 0 ≤ gridTime g (k j) := by
    have h1 : g.time 0 ≤ g.time ⟨min (k j) n, by omega⟩ := g.strictMono.monotone (Fin.zero_le _)
    rwa [g.time_zero] at h1
  have e : (stagePreE E u γ 𝔟 ρ m g (stageCorrE' a) k ω j).β =
      m.im ^ 2 * (γ * Real.exp (-gridTime g (k j))) := by
    simp only [stagePreE, stagePreOfE, baseData, remVar]
  have h1 : Real.exp (-gridTime g (k j)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  rw [e]
  refine ⟨by positivity, ?_⟩
  rw [← mul_assoc]
  exact (mul_le_of_le_one_right (by positivity) h1).trans hYm

variable (E 𝔪 γ 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n)

/-- The state before a join is a positive solution, or its field is zero because the root search
failed. -/
theorem warmRun_pre_state {ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ}
    (hs : ∀ j ω, (ℰ j ω).IsSymm) {k : ℕ → ℕ} (hk : StrictMono k) (hγ : 0 < γ) (h𝔪 : 0 < 𝔪)
    (hY : 0 < m.im)
    (h𝔟 : 1 < 𝔟) (ω : GridSpace (Site l) n Ωs) (j : ℕ) :
    ((stagePreRootE E 𝔪 γ 𝔟 ρ m g ℰ k ω j).isSome ∧
      RootState (stagePreE E 𝔪 γ 𝔟 ρ m g ℰ k ω j) ∧
      (stagePreE E 𝔪 γ 𝔟 ρ m g ℰ k ω j).C⁻¹ =
        (realL (stagePreE E 𝔪 γ 𝔟 ρ m g ℰ k ω j)).map Complex.ofReal -
          Complex.I • (1 : Matrix (Site l) (Site l) ℂ)) ∨
      stagePreRootE E 𝔪 γ 𝔟 ρ m g ℰ k ω j = none ∧ (stagePreE E 𝔪 γ 𝔟 ρ m g ℰ k ω j).ν = 0 := by
  cases h : stagePreRootE E 𝔪 γ 𝔟 ρ m g ℰ k ω j with
  | none =>
    refine Or.inr ⟨rfl, ?_⟩
    rw [stagePreE, h]
    funext x
    simp [stagePreOfE, baseData]
  | some ν =>
    have hsome : (stagePreRootE E 𝔪 γ 𝔟 ρ m g ℰ k ω j).isSome := by rw [h]; rfl
    refine Or.inl ⟨rfl, rowBarrier_preRS hs hk hγ h𝔪 hY h𝔟 j hsome, ?_⟩
    have hE : stageCorrE (oneCell ℰ) = ℰ :=
      funext fun j => funext fun ω => stageCorrE_oneCell ℰ hs j ω
    have h1 := (stagePre_root E 𝔪 γ 𝔟 ρ m g (oneCell ℰ) k hk hγ hY ω j
      (by rw [stagePreRoot_eq_E, hE]; exact hsome)).2
    rwa [← stagePreE_oneCell E 𝔪 γ 𝔟 ρ m g ℰ k hs ω j] at h1

/-- The state at a node from `k₀` on is a positive solution, or its field is zero because the root
search failed. -/
theorem warmRun_data_state {ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ}
    (hs : ∀ j ω, (ℰ j ω).IsSymm) {k : ℕ → ℕ} (hk : StrictMono k) (hγ : 0 < γ) (h𝔪 : 0 < 𝔪)
    (hY : 0 < m.im)
    (h𝔟 : 1 < 𝔟) (ω : GridSpace (Site l) n Ωs) {i : ℕ} (hi : k 0 ≤ i) :
    ((stageRootE E 𝔪 γ 𝔟 ρ m g ℰ k ω i).isSome ∧
      RootState (stageDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω i)) ∨
      stageRootE E 𝔪 γ 𝔟 ρ m g ℰ k ω i = none ∧ (stageDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω i).ν = 0 := by
  cases h : stageRootE E 𝔪 γ 𝔟 ρ m g ℰ k ω i with
  | none =>
    refine Or.inr ⟨rfl, ?_⟩
    rw [stageDataE, h, ite_eq_right (not_lt.2 hi)]
    funext x
    simp [baseData]
  | some ν =>
    have hE : stageCorrE (oneCell ℰ) = ℰ :=
      funext fun j => funext fun ω => stageCorrE_oneCell ℰ hs j ω
    have h1 := (stage_rootState E 𝔪 γ 𝔟 ρ m g (oneCell ℰ) k hk hγ h𝔪 hY h𝔟 ω).2 i hi
      (by rw [stageRoot_eq_E, hE, h]; rfl)
    refine Or.inl ⟨rfl, ?_⟩
    rwa [← stageDataE_oneCell E 𝔪 γ 𝔟 ρ m g ℰ k hs ω i] at h1

/-- The hypotheses on the corrections pass to the corrections stopped at a join: the zero matrix is
symmetric, measurable, of norm `0` and of range `0`. -/
private theorem warmRunAux_corrHyp_trunc {k : ℕ → ℕ} {N : ℕ} {CJ Cc : ℝ}
    {ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ}
    (h : CorrHyp E 𝔪 γ 𝔟 ρ m g k N CJ Cc ℰ) (J : ℕ) :
    CorrHyp E 𝔪 γ 𝔟 ρ m g k N CJ Cc (warmTrunc J ℰ) := by
  obtain ⟨⟨hs, hm⟩, hn, hr⟩ := h
  have hpre : ∀ ω j, j ≤ J → stagePreE E 𝔪 γ 𝔟 ρ m g (warmTrunc J ℰ) k ω j =
      stagePreE E 𝔪 γ 𝔟 ρ m g ℰ k ω j := fun ω j hj =>
    warmRunAux_preE_congr E 𝔪 γ 𝔟 ρ m g k fun j' hj' => by simp [warmTrunc, hj'.trans_le hj]
  refine ⟨⟨fun j ω => ?_, fun j => ?_⟩, fun j ω hj hy hG => ?_, fun j ω hj x z hxz => ?_⟩
  · by_cases hj : j < J
    · simpa [warmTrunc, hj] using hs j ω
    · simp [warmTrunc, hj]
  · by_cases hj : j < J
    · rw [show warmTrunc J ℰ j = ℰ j from funext fun ω => by simp [warmTrunc, hj]]
      exact hm j
    · rw [show warmTrunc J ℰ j = fun _ => 0 from funext fun ω => by simp [warmTrunc, hj]]
      exact measurable_const
  · by_cases hj' : j < J
    · rw [hpre ω j hj'.le] at hy hG ⊢
      simpa [warmTrunc, hj'] using hn j ω hj hy hG
    · intro x
      simp only [warmTrunc, hj', ↓reduceIte, Matrix.map_zero _ Complex.ofReal_zero, zero_mulVec,
        Pi.zero_apply, norm_zero]
      norm_num
      positivity
  · by_cases hj' : j < J
    · rw [hpre ω j hj'.le]
      exact hr j ω hj x z (by simpa [warmTrunc, hj'] using hxz)
    · simp [warmTrunc, hj'] at hxz

/-- At a join with zero correction the corrected state is the incoming state, whether or not the
root search succeeded. -/
private theorem warmRunAux_data_zero
    {ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ}
    (hs : ∀ j ω, (ℰ j ω).IsSymm) {k : ℕ → ℕ} (hk : StrictMono k) (hγ : 0 < γ) (h𝔪 : 0 < 𝔪)
    (hY : 0 < m.im)
    (h𝔟 : 1 < 𝔟) {ω : GridSpace (Site l) n Ωs} {j : ℕ} (h0 : ℰ j ω = 0) :
    stageDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω (k j) = stagePreE E 𝔪 γ 𝔟 ρ m g ℰ k ω j := by
  have hk0 : ¬ k j < k 0 := not_lt.2 (hk.monotone (Nat.zero_le j))
  have hB : stageBaseE m.im ℰ ω (j + 1) = stageBaseE m.im ℰ ω j := by
    simp [stageBaseE, Finset.sum_range_succ, h0]
  have hYc : (m.im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hY.ne'
  have hD : stageDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω (k j) = baseData (stageBaseE m.im ℰ ω j) E 𝔪 γ m.im
      (gridX g γ (k j) ω, gridTime g (k j))
      ((stagePostE E 𝔪 γ 𝔟 m g ℰ k ω j (stagePreRootE E 𝔪 γ 𝔟 ρ m g ℰ k ω j)).getD 0) := by
    simp only [stageDataE, stageRootE, hk0, ↓reduceIte,
      warmRunAux_lastJoin hk le_rfl (hk (Nat.lt_add_one j)), Nat.sub_self, baseRun, hB]
  rw [hD]
  cases h : stagePreRootE E 𝔪 γ 𝔟 ρ m g ℰ k ω j with
  | none => simp [stagePreE, stagePreOfE, stagePostE, h]
  | some ν =>
    rcases warmRun_pre_state E 𝔪 γ 𝔟 ρ m g hs hk hγ h𝔪 hY h𝔟 ω j with ⟨-, hr, hC⟩ | ⟨hn, -⟩
    · have ht0 : 0 ≤ tStar 𝔟 := (Real.rpow_pos_of_pos (by linarith) _).le
      have ht : tStar 𝔟 < 1 :=
        Real.rpow_lt_one_of_one_lt_of_neg h𝔟 (by norm_num [bcExp, kwExp])
      have hok := warmRunAux_jumpOk_root hr (warmRunAux_pre_symm E 𝔪 γ 𝔟 ρ m g k hs ω j) hC ht0 ht
      have hz := jumpState_zero _ _ hr.1 hC ht0 hok
      have e : stagePreE E 𝔪 γ 𝔟 ρ m g ℰ k ω j = stagePreOfE E 𝔪 γ m g ℰ k ω j (some ν) := by
        rw [stagePreE, h]
      rw [e] at hok hz ⊢
      have hν : (fun x => (m.im : ℂ) * (stagePreOfE E 𝔪 γ m g ℰ k ω j (some ν)).ν x) = ν := by
        funext x
        simp only [stagePreOfE, baseData, Option.getD_some]
        field_simp
      rw [stagePostE, h0, Option.bind_some, ite_eq_left hok, hz, Option.getD_some, hν]
      simp only [stagePreOfE, Option.getD_some]
    · rw [h] at hn
      exact absurd hn (by simp)

/-- The outputs `JoinOK` at a join of the process with zero correction (§18.2 [inw:12.2]): the root
before the join is not assumed to exist. -/
theorem warmRun_joinOK_data_zero {ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ}
    (hs : ∀ j ω, (ℰ j ω).IsSymm) {k : ℕ → ℕ} (hk : StrictMono k) (hγ : 0 < γ) (h𝔪 : 0 < 𝔪)
    (hY : 0 < m.im)
    (h𝔟 : 1 < 𝔟) {ω : GridSpace (Site l) n Ωs} {j : ℕ} (h0 : ℰ j ω = 0) {Ab aEnd bS s₀ s : ℝ}
    {A : ℝ → ℝ} (hA : 0 ≤ A s) :
    JoinOK 𝔟 Ab aEnd bS A s₀ (stagePreE E 𝔪 γ 𝔟 ρ m g ℰ k ω j) (stageDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω
    (k j)) 0
      s := by
  rw [warmRunAux_data_zero E 𝔪 γ 𝔟 ρ m g hs hk hγ h𝔪 hY h𝔟 h0]
  refine prop_asm_joinOK_zero ?_ ?_ ?_ h𝔟 hA
  · exact mul_nonneg (sq_nonneg _) (mul_nonneg hγ.le (Real.exp_pos _).le)
  · exact (div_pos h𝔪 hY).le
  · exact (warmRun_pre_state E 𝔪 γ 𝔟 ρ m g hs hk hγ h𝔪 hY h𝔟 ω j).imp
      (fun h' => ⟨h'.2.1, warmRunAux_pre_symm E 𝔪 γ 𝔟 ρ m g k hs ω j, h'.2.2⟩) fun h' => h'.2

end Process

/-- The provisional bundle of Proposition 19 [pr:warm] against the reference state `warmRef`. -/
abbrev WarmProv (t2 : Tier2) (t4 : Tier4) (t6 : Tier6) (t8 : Tier8) (c : Ctx) (Δ : ℝ)
    (Fam : Set (Site l → ℝ)) (Mo : ℕ) : RespData l → ℝ → RespData l → ℝ → Prop :=
  ProvBundleF t2 t4 t6 t8 c Δ Fam Mo (warmRef l c) ((warmRef l c).β / (warmRef l c).m) c.mf

/-- The facts of the process at one place: the state is a positive solution or its field is zero
(the root search failed), and the place is after `s₀` and after its frozen stage start. -/
def WarmStateLine (c : Ctx) (_dF : RespData l) (sF : ℝ) (d : RespData l) (s : ℝ) : Prop :=
  (RootState d ∨ d.ν = 0) ∧ c.s₀ ≤ s ∧ sF ≤ s

/-- The lines of the scalar, smoothing and row steps of the ordinary bounds of §17.3 [sub:warm-3] at
one place; the row step reads the scalar lines at the same place. -/
def WarmPieceLine (t2 : Tier2) (t8 : Tier8) (c : Ctx) (Δ : ℝ) (_dF : RespData l) (_sF : ℝ)
    (d : RespData l) (s : ℝ) : Prop :=
  ScalarLines d (warmRef l c) ((warmRef l c).β /
      (warmRef l c).m) s c.mf c.𝔟 Δ ∧ SmoothLine d c.𝔟 t2.CP ∧
    (ScalarLines d (warmRef l c) ((warmRef l c).β / (warmRef l c).m) s c.mf c.𝔟 Δ →
      RowLines d c.𝔟 c.Λ (c.B s) t8.C Δ)

/-- The lines of the step units of §18 [sec:warm-widths] at one place, at the ratios of the bundle;
at the final time also the terminal lines (17.1) [eq:W1]. -/
structure WarmUnitLine (t2 : Tier2) (t4 : Tier4) (t6 : Tier6) (t8 : Tier8) (c : Ctx)
    (Fam : Set (Site l → ℝ)) (Mo : ℕ) (dF : RespData l) (sF : ℝ) (d : RespData l) (s : ℝ) :
    Prop where
  /-- The passive diagonals of §18.1 [sub:closure-1]. -/
  pass : PassiveDiagLine d t2.Cpass
  /-- The two mixed bounds of the ordinary bounds of §17.3 [sub:warm-3]. -/
  mixed : MixedLines d c.𝔟 (c.A s) t2.CP
  /-- The fixed shifts of §18.3 [sec:mixture]. -/
  fixed : FixedRatioLine dF d c.𝔟 (c.A sF ^ 2) 1 c.vlo c.vhi
  /-- The displacement of §18.2 [inw:12.2]. -/
  displ : DisplLine d (capLen c.𝔟 c.s₀ s) t4.K₀ t4.n₀ 1
  /-- The exponential row tests (18.1) [eq:W19]. -/
  row : RowLine d c.𝔪 c.side c.DS (capLen c.𝔟 c.s₀ s) t6.δR (zetaRamp t6.ζm sF s) t6.bS t6.τ
    c.j30 s 1
  /-- The active conjugation of §18.2 [inw:12.2]. -/
  active : ActiveConjLine d Fam c.𝔟 t6.aac (zetaRamp t6.ζm sF s) t6.bS (capLen c.𝔟 c.s₀ s) t8.C
    t6.L₁
  /-- The passive conjugation (18.2) [eq:W22]. -/
  passive : PassConjLine d Fam c.𝔪 c.𝔟 t6.ap (zetaRamp t6.ζm sF s) t6.bS (capLen c.𝔟 c.s₀ s) t8.C
    t6.L₂
  /-- The fourth moments of §17.4 [sub:warm-4]. -/
  fourth : c.j30 ≤ s → FourthLine d t4.δl (fourthMax t4 Mo) (rowB4 c.𝔪 c.j30 s) 1
  /-- The pair tests (18.3) [eq:W12]. -/
  pair : c.j31 ≤ s →
    PairLine d (pairWeightE t6.δE (zetaRamp t6.ζm sF s) t6.bS t6.kE)
      (pairCap t6.BE c.K sF c.j31 s) ∧
    ∀ v : ℕ, v ≤ Mo →
      PairLine d (pairWeightP (t4.δ₁ v) (t4.kP v)) (pairCap (t4.B0' v) c.K sF c.j31 s)
  /-- The terminal lines at the final time. -/
  term : 60 * c.Λ ≤ s → SpatialEnd d t6.aS t6.bS 1 t8.C ∧
    ∀ v' : ℕ, v' ≤ Mo → TerminalEnd d v' (t4.Cv v')

/-- The relations of the constants and of the realization that turn the lines at one place into the
bundle: the rate `a_*` and the constant `C` of the bridge (§18.2 [inw:12.2]), `C_{m'} = B_* + 1 +
2δ_l^{−4l}` (§17.4 [sub:warm-4]), `Δ < 1`, the allowances, and `j₀ + .01Λ ≤ 31Λ`. -/
structure WarmScale (t2 : Tier2) (t4 : Tier4) (t6 : Tier6) (t8 : Tier8) (c : Ctx) (Δ θ : ℝ) :
    Prop where
  /-- The constants of tier 2. -/
  ok2 : t2.OK
  /-- The constants of tier 4. -/
  ok4 : t4.OK
  /-- The constants of tier 6. -/
  ok6 : t6.OK
  /-- The common rate is at most the rate of the bridge. -/
  rate : t6.aS ≤ bridgeRate t6.τ t6.bS t6.δR t6.ap t6.ζm
  /-- The constant `C` is at least the constant of the bridge. -/
  const : bridgeConst t2.Bs t6.τ t6.L₂ ≤ t8.C
  /-- The constants `C_{m'}` of §17.4 [sub:warm-4]. -/
  cm : ∀ m' : ℕ, t4.Cm m' = t2.Bs + 1 +
    2 * t4.δl (max 100 ((m' + 1) / 2)) ^ (-(4 * max 100 ((m' + 1) / 2) : ℤ))
  /-- The scale `𝔪` is at least one. -/
  m1 : 1 ≤ c.𝔪
  /-- The variance is positive. -/
  var : 0 < c.γ
  /-- The free root is in the upper half plane. -/
  im : 0 < c.mf.im
  /-- The error of the ordinary bounds of §17.3 [sub:warm-3] is below one. -/
  delta : Δ < 1
  /-- The allowances. -/
  caps : CapHyp c.A c.B c.K c.𝔟 c.s₀ c.Λ θ (t2.Bs + 1) 2
  /-- The first stage start after `30Λ`. -/
  start : c.j30 + 0.01 * c.Λ ≤ 31 * c.Λ

/-- The scalar line excludes a zero field: `‖ν − m/Y‖ ≤ Δ < 1 = Im(m/Y)`. -/
private theorem warmRunAux_field_ne_zero {d d₀ : RespData l} {c₀ s 𝔟 Δ : ℝ} {m : ℂ}
    (hY : 0 < m.im) (hΔ : Δ < 1) (h : ScalarLines d d₀ c₀ s m 𝔟 Δ) : d.ν ≠ 0 := by
  intro h0
  have h1 := h.1 0
  rw [h0, Pi.zero_apply, zero_sub, norm_neg] at h1
  have h2 := Complex.abs_im_le_norm (m / (m.im : ℂ))
  rw [Complex.div_ofReal_im, div_self hY.ne', abs_one] at h2
  linarith

/-- The order of the lines at one place (§§17.3–18.3 of Proposition 19 [pr:warm]): the scalar line
gives the root, then the row lines, then the lines of the units give the first two lines of the
spatial bounds of §18.2 [inw:12.2] at the common rate, and the fourth moments give `J_{m'} ≤ C_{m'}`
from `31Λ` on. Together they are the bundle. -/
theorem warmRun_bundle {t2 : Tier2} {t4 : Tier4} {t6 : Tier6} {t8 : Tier8} {c : Ctx} {Δ θ : ℝ}
    (hS : WarmScale t2 t4 t6 t8 c Δ θ) {Fam : Set (Site l → ℝ)} {Mo : ℕ} {dF : RespData l} {sF : ℝ}
    {d : RespData l} {s : ℝ} (h1 : WarmStateLine c dF sF d s)
    (h2 : WarmPieceLine t2 t8 c Δ dF sF d s)
    (h3 : WarmUnitLine t2 t4 t6 t8 c Fam Mo dF sF d s) :
    RootState d ∧ WarmProv t2 t4 t6 t8 c Δ Fam Mo dF sF d s := by
  obtain ⟨hst, hs0, hsF⟩ := h1
  obtain ⟨hsc, hsm, hrw⟩ := h2
  have hrow := hrw hsc
  have hd : RootState d := hst.resolve_right (warmRunAux_field_ne_zero hS.im hS.delta hsc)
  obtain ⟨-, -, hBs, -, hCP⟩ := hS.ok2
  obtain ⟨haS, -, hb, hb1, -, hτ, hδ, hζ0, hζ1, -, hap, -, hL2, -⟩ := hS.ok6
  have hR : 0 < capLen c.𝔟 c.s₀ s := lt_max_of_lt_left one_pos
  have hζ : t6.ζm ≤ zetaRamp t6.ζm sF s :=
    le_min hζ1 (le_mul_of_one_le_right hζ0.le (Real.one_le_exp (by linarith)))
  have hζ' : zetaRamp t6.ζm sF s ≤ 1 := min_le_left _ _
  obtain ⟨hsp, hlate⟩ := asm_spatial_bridge hd hτ hb hb1 hδ hap hζ0 hBs haS hS.rate hS.const hL2.le
    hR hζ hζ' h3.row h3.passive
  have hΛ : 0 ≤ c.Λ := Real.log_nonneg hS.m1
  have hmass : ∀ x, 0 ≤ d.mass x := fun x => ((field_markov d hd).2.2.2.2.1 x).le
  refine ⟨hd, (ordinary_split _ _ _ _ _ _ _ _ _ _ _ _).2 ⟨(ordScalar_split _ _ _ _ _ _ _ _ _ _ _).2
    ⟨hsc, hsm, hrow⟩, h3.mixed.1, fun w hw x => (h3.pass w hw x).trans hCP, h3.mixed.2⟩, hsp,
    fun h31 => ?_, h3.pass, h3.fixed, h3.displ, h3.row, h3.active, h3.passive, h3.fourth, h3.pair⟩
  have hj : c.j30 ≤ s := by linarith [hS.start]
  have hB4 : rowB4 c.𝔪 c.j30 s ≤ 2 := by
    refine fourth_rowB4_le_two (by linarith [hS.m1]) ?_
    change 0.01 * c.Λ ≤ _
    linarith [hS.start]
  have hJ0 : d.J 0 ≤ t2.Bs + 1 := hrow.2.1.trans (hS.caps.2.2 s (by linarith)).1
  refine ⟨hlate hj hB4 hJ0, fun m' hm' => ?_⟩
  obtain ⟨q, hq⟩ : ∃ q : ℕ, q = max 100 ((m' + 1) / 2) := ⟨_, rfl⟩
  have h100 : 100 ≤ q := hq ▸ le_max_left _ _
  have hmax : q ≤ fourthMax t4 Mo := by
    unfold fourthMax
    omega
  have h := fourth_J_le d (l' := q) (m' := m') (δ := t4.δl q) (B := 2) (J := t2.Bs + 1) hmass
    (by omega) (hS.ok4.2.2.1 q).1
    (fun a => (h3.fourth hj q h100 hmax a).trans (by rw [one_mul]; exact hB4)) hJ0
  refine h.trans (le_of_eq ?_)
  rw [hS.cm m', ← hq]
  ring

/-- The extra lines at an incoming state: the first line of the spatial bounds of §18.2 [inw:12.2]
at the rate `a_end` of §18.2 [inw:12.2], and the hypotheses of the join estimate of §18.2
[inw:12.2]. -/
def WarmInLine (t6 : Tier6) (t8 : Tier8) (c : Ctx) (Cgp : ℝ) (Fam : Set (Site l → ℝ))
    (d : RespData l) (s : ℝ) : Prop :=
  SpatialFirst d Fam t6.aEnd t6.bS (capLen c.𝔟 c.s₀ s) t8.C ∧
    JumpHyp d (warmRef l c) ((warmRef l c).β / (warmRef l c).m) s c.𝔪 c.𝔟 (c.A s)
    (c.B s) t8.C t6.aEnd t6.bS
      (capLen c.𝔟 c.s₀ s) ∧ LocalPoinc d Cgp

section Run

variable {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

/-- The history `ω` up to join `J` in Proposition 19 [pr:warm]: at every join up to `J` the outputs
`JoinOK` and, at its incoming state, the root and the bundle; at the incoming states of the joins
`1, …, J` the lines `WarmInLine`; for `J ≥ 1`, at every node of `[k_0, k_J]` the root and the
bundle, and at the final time the terminal lines (17.1) [eq:W1]. -/
structure WarmHistory (Ab : ℝ) (t2 : Tier2) (t4 : Tier4) (t6 : Tier6) (t8 : Tier8) (c : Ctx)
    (Δ Cgp : ℝ) (Fam : Set (Site l → ℝ)) (Mo : ℕ) (ρ : ℝ) (g : GridNodes n) (k : ℕ → ℕ)
    (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (ω : GridSpace (Site l) n Ωs)
    (J : ℕ) : Prop where
  /-- The outputs of the joins. -/
  join : ∀ j ≤ J, JoinOK c.𝔟 Ab t6.aEnd t6.bS c.A c.s₀ (stagePreE c.E c.𝔪 c.γ c.𝔟 ρ c.mf g ℰ k ω j)
    (stageDataE c.E c.𝔪 c.γ c.𝔟 ρ c.mf g ℰ k ω (k j)) (ℰ j ω) (gridTime g (k j))
  /-- The root and the bundle at the incoming states. -/
  pre : ∀ j ≤ J, (stagePreRootE c.E c.𝔪 c.γ c.𝔟 ρ c.mf g ℰ k ω j).isSome ∧
    WarmProv t2 t4 t6 t8 c Δ Fam Mo (stageDataE c.E c.𝔪 c.γ c.𝔟 ρ c.mf g ℰ k ω (k (j - 1)))
      (gridTime g (k (j - 1))) (stagePreE c.E c.𝔪 c.γ c.𝔟 ρ c.mf g ℰ k ω j) (gridTime g (k j))
  /-- The lines at the rate `a_end` and the hypotheses of the join. -/
  incoming : ∀ j, 1 ≤ j → j ≤ J →
    WarmInLine t6 t8 c Cgp Fam (stagePreE c.E c.𝔪 c.γ c.𝔟 ρ c.mf g ℰ k ω j) (gridTime g (k j))
  /-- The root and the bundle at the nodes. -/
  node : 1 ≤ J → ∀ i, k 0 ≤ i → i ≤ k J → (stageRootE c.E c.𝔪 c.γ c.𝔟 ρ c.mf g ℰ k ω i).isSome ∧
    WarmProv t2 t4 t6 t8 c Δ Fam Mo (stageDataE c.E c.𝔪 c.γ c.𝔟 ρ c.mf g ℰ k ω (k (lastJoin k i)))
      (gridTime g (k (lastJoin k i))) (stageDataE c.E c.𝔪 c.γ c.𝔟 ρ c.mf g ℰ k ω i) (gridTime g i)
  /-- The terminal lines at the final time. -/
  term : 1 ≤ J → 60 * c.Λ ≤ gridTime g (k J) →
    SpatialEnd (stageDataE c.E c.𝔪 c.γ c.𝔟 ρ c.mf g ℰ k ω (k J)) t6.aS t6.bS 1 t8.C ∧
      ∀ v' : ℕ, v' ≤ Mo →
        TerminalEnd (stageDataE c.E c.𝔪 c.γ c.𝔟 ρ c.mf g ℰ k ω (k J)) v' (t4.Cv v')

variable {E 𝔪 γ 𝔟 ρ : ℝ} {m : ℂ} {g : GridNodes n} {k : ℕ → ℕ} {N : ℕ}
  {Start : Set (GridSpace (Site l) n Ωs)}
  {Jn : RespData l → RespData l → Matrix (Site l) (Site l) ℝ → ℝ → Prop}
  {Prov LineN LineJ : RespData l → ℝ → RespData l → ℝ → Prop}

/-- The frozen stage start at the node before join `j + 1` is the state at `k_j`. -/
private theorem warmRunAux_frozen_succ (hk : StrictMono k) (j : ℕ) :
    lastJoin k (k (j + 1) - 1) = j := by
  have h := hk (Nat.lt_add_one j)
  exact warmRunAux_lastJoin hk (by omega) (by omega)

/-- The frozen stage start at the node before the first join is the state at `k_0`. -/
private theorem warmRunAux_frozen_zero (hk : StrictMono k) : lastJoin k (k 0 - 1) = 0 := by
  have h := hk (Nat.lt_add_one 0)
  exact Nat.le_zero.1 (warmRunAux_lastJoin_le hk (by omega))

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The induction of Proposition 19 [pr:warm] over the joins, for an abstract bundle `Prov`, join
output `Jn` and lines. The pathwise piece holds for all corrections with `Hyp`; `Hyp` passes to
corrections stopped at a join, and a join with zero correction has the output `Jn`. For a history of
the start event with the bundle before the first join and the output of join `0`, and whose joins `J
+ 1 ≤ N` have the output as soon as the line at their incoming state holds, the tests of the stages
`< J` give: the output of every join `≤ J`, the line at every incoming state up to join `J`, and,
for `J ≥ 1`, the line at every node of `[k_0, k_J]`. -/
theorem warmRun_path_run (hk : StrictMono k)
    {Hyp : (ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) → Prop}
    {T : (ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) → ℕ →
      Set (GridSpace (Site l) n Ωs)} (hT : TestCausalE T)
    (hHyp : ∀ ℰ J, Hyp ℰ → Hyp (warmTrunc J ℰ))
    (hzero : ∀ ℰ, Hyp ℰ → ∀ ω j, j ≤ N → ℰ j ω = 0 → Jn (stagePreE E 𝔪 γ 𝔟 ρ m g ℰ k ω j)
      (stageDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω (k j)) 0 (gridTime g (k j)))
    (hpath : ∀ ℰ, Hyp ℰ → StepPathE E 𝔪 γ 𝔟 ρ m g ℰ k N Start (T ℰ) Jn Prov LineN LineJ)
    (hN : ∀ dF sF d s, LineN dF sF d s → Prov dF sF d s)
    (hJ : ∀ dF sF d s, LineJ dF sF d s → Prov dF sF d s)
    {ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ} (hℰ : Hyp ℰ)
    {ω : GridSpace (Site l) n Ωs} (hω : ω ∈ Start)
    (hbP : Prov (stageDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω (k 0)) (gridTime g (k 0))
      (stagePreE E 𝔪 γ 𝔟 ρ m g ℰ k ω 0) (gridTime g (k 0)))
    (hbJ : Jn (stagePreE E 𝔪 γ 𝔟 ρ m g ℰ k ω 0) (stageDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω (k 0)) (ℰ 0 ω)
      (gridTime g (k 0)))
    (hjoin : ∀ J < N, LineJ (stageDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω (k J)) (gridTime g (k J))
        (stagePreE E 𝔪 γ 𝔟 ρ m g ℰ k ω (J + 1)) (gridTime g (k (J + 1))) →
      Jn (stagePreE E 𝔪 γ 𝔟 ρ m g ℰ k ω (J + 1)) (stageDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω (k (J + 1)))
        (ℰ (J + 1) ω) (gridTime g (k (J + 1)))) :
    ∀ J ≤ N, (∀ j < J, ω ∈ T ℰ j) →
      (∀ j ≤ J, Jn (stagePreE E 𝔪 γ 𝔟 ρ m g ℰ k ω j) (stageDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω (k j)) (ℰ j ω)
        (gridTime g (k j))) ∧
      (∀ j < J, LineJ (stageDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω (k j)) (gridTime g (k j))
        (stagePreE E 𝔪 γ 𝔟 ρ m g ℰ k ω (j + 1)) (gridTime g (k (j + 1)))) ∧
      (1 ≤ J → ∀ i, k 0 ≤ i → i ≤ k J →
        LineN (stageDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω (k (lastJoin k i))) (gridTime g (k (lastJoin k i)))
          (stageDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω i) (gridTime g i)) := by
  intro J
  induction J with
  | zero =>
    intro _ _
    exact ⟨fun j hj => by rw [Nat.le_zero.1 hj]; exact hbJ,
      fun j hj => absurd hj (Nat.not_lt_zero j), fun h => absurd h (by norm_num)⟩
  | succ J ih =>
    intro hJN htest
    obtain ⟨ihJ, ihL, -⟩ := ih (Nat.le_of_succ_le hJN) fun j hj => htest j (by omega)
    -- the bundle at the incoming states up to join `J`
    have hPre : ∀ j ≤ J, Prov (stageDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω (k (lastJoin k (k j - 1))))
        (gridTime g (k (lastJoin k (k j - 1)))) (stagePreE E 𝔪 γ 𝔟 ρ m g ℰ k ω j)
        (gridTime g (k j)) := by
      intro j hj
      rcases j with - | j
      · rw [warmRunAux_frozen_zero hk]
        exact hbP
      · rw [warmRunAux_frozen_succ hk]
        exact hJ _ _ _ _ (ihL j (by omega))
    -- the corrections stopped at join `J + 1`
    set ℰ' := warmTrunc (J + 1) ℰ with hℰ'
    have hag : ∀ j ≤ J, ℰ' j ω = ℰ j ω := fun j hj => by
      simp [hℰ', warmTrunc, show j < J + 1 by omega]
    have hD : ∀ i < k (J + 1),
        stageDataE E 𝔪 γ 𝔟 ρ m g ℰ' k ω i = stageDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω i :=
      fun i hi => warmRunAux_dataE_congr E 𝔪 γ 𝔟 ρ m g hk hi hag
    have hP : ∀ j ≤ J + 1,
        stagePreE E 𝔪 γ 𝔟 ρ m g ℰ' k ω j = stagePreE E 𝔪 γ 𝔟 ρ m g ℰ k ω j :=
      fun j hj => warmRunAux_preE_congr E 𝔪 γ 𝔟 ρ m g k fun j' hj' => hag j' (by omega)
    have hkl : ∀ i < k (J + 1), k (lastJoin k i) < k (J + 1) := fun i hi =>
      hk (Nat.lt_succ_of_le (warmRunAux_lastJoin_le hk hi))
    have hkp : ∀ j ≤ J + 1, k j - 1 < k (J + 1) := fun j hj => by
      have h1 := hk.monotone hj
      have h2 : 0 < k (J + 1) := (Nat.zero_le _).trans_lt (hk (Nat.lt_add_one J))
      omega
    have hjn' : ∀ j ≤ J + 1, Jn (stagePreE E 𝔪 γ 𝔟 ρ m g ℰ' k ω j)
        (stageDataE E 𝔪 γ 𝔟 ρ m g ℰ' k ω (k j)) (ℰ' j ω) (gridTime g (k j)) := by
      intro j hj
      rcases Nat.lt_or_ge j (J + 1) with h | h
      · rw [hP j hj, hD _ (hk h), hag j (by omega)]
        exact ihJ j (by omega)
      · have e : ℰ' j ω = 0 := by simp [hℰ', warmTrunc, not_lt.2 h]
        rw [e]
        exact hzero ℰ' (hHyp ℰ _ hℰ) ω j (hj.trans hJN) e
    obtain ⟨n1, n2⟩ := hpath ℰ' (hHyp ℰ _ hℰ) ω J (by omega) hω
      (fun j' hj' => (hT ℰ ℰ' j' ω fun j'' hj'' => (hag j'' (by omega)).symm).1
        (htest j' (by omega))) hjn'
    have hnode : ∀ i, k 0 ≤ i → i < k (J + 1) →
        Prov (stageDataE E 𝔪 γ 𝔟 ρ m g ℰ' k ω (k (lastJoin k i)))
        (gridTime g (k (lastJoin k i))) (stageDataE E 𝔪 γ 𝔟 ρ m g ℰ' k ω i) (gridTime g i) := by
      intro i
      induction i using Nat.strong_induction_on with
      | _ i IH =>
        intro hi hi'
        refine hN _ _ _ _ (n1 i hi hi'.le (fun i' h1 h2 => IH i' h2 h1 (h2.trans hi'))
          fun j' hj' => ?_)
        have hj1 : j' ≤ J := by
          by_contra h
          have := hk.monotone (show J + 1 ≤ j' by omega)
          omega
        beta_reduce
        rw [hP j' (by omega), hD _ (hkl _ (hkp j' (by omega)))]
        exact hPre j' hj1
    have hlast : LineJ (stageDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω (k J)) (gridTime g (k J))
        (stagePreE E 𝔪 γ 𝔟 ρ m g ℰ k ω (J + 1)) (gridTime g (k (J + 1))) := by
      have h := n2 (J + 1) (by omega) le_rfl hnode fun j'' hj'' => by
        beta_reduce
        rw [hP j'' hj''.le, hD _ (hkl _ (hkp j'' hj''.le))]
        exact hPre j'' (by omega)
      beta_reduce at h
      rwa [hP _ le_rfl, warmRunAux_frozen_succ hk, hD _ (hk (Nat.lt_add_one J))] at h
    -- the corrections themselves
    have hjn : ∀ j ≤ J + 1, Jn (stagePreE E 𝔪 γ 𝔟 ρ m g ℰ k ω j)
        (stageDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω (k j)) (ℰ j ω) (gridTime g (k j)) := by
      intro j hj
      rcases Nat.lt_or_ge j (J + 1) with h | h
      · exact ihJ j (by omega)
      · obtain rfl : j = J + 1 := by omega
        exact hjoin J (by omega) hlast
    have hline : ∀ j < J + 1, LineJ (stageDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω (k j)) (gridTime g (k j))
        (stagePreE E 𝔪 γ 𝔟 ρ m g ℰ k ω (j + 1)) (gridTime g (k (j + 1))) := by
      intro j hj
      rcases Nat.lt_or_ge j J with h | h
      · exact ihL j h
      · obtain rfl : j = J := by omega
        exact hlast
    refine ⟨hjn, hline, fun _ => ?_⟩
    obtain ⟨n3, -⟩ := hpath ℰ hℰ ω J (by omega) hω (fun j' hj' => htest j' (by omega)) hjn
    intro i
    induction i using Nat.strong_induction_on with
    | _ i IH =>
      intro hi hi'
      refine n3 i hi hi' (fun i' h1 h2 => hN _ _ _ _ (IH i' h2 h1 (h2.le.trans hi')))
        fun j' hj' => ?_
      have hj1 : j' ≤ J + 1 := hk.le_iff_le.1 (hj'.trans hi')
      rcases Nat.lt_or_ge j' (J + 1) with h | h
      · exact hPre j' (by omega)
      · obtain rfl : j' = J + 1 := by omega
        beta_reduce
        rw [warmRunAux_frozen_succ hk]
        exact hJ _ _ _ _ hlast

/-- The grid times increase. -/
private theorem warmRunAux_time_mono {n : ℕ} (g : GridNodes n) : Monotone (gridTime g) :=
  fun _ _ h =>
  g.strictMono.monotone (Fin.mk_le_mk.2 (min_le_min_right n h))

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- Two pathwise pieces with the same premises give the conjunction of their lines. -/
private theorem warmRunAux_stepPath_and
    {ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ}
    {T : ℕ → Set (GridSpace (Site l) n Ωs)}
    {LineN' LineJ' : RespData l → ℝ → RespData l → ℝ → Prop}
    (h : StepPathE E 𝔪 γ 𝔟 ρ m g ℰ k N Start T Jn Prov LineN LineJ)
    (h' : StepPathE E 𝔪 γ 𝔟 ρ m g ℰ k N Start T Jn Prov LineN' LineJ') :
    StepPathE E 𝔪 γ 𝔟 ρ m g ℰ k N Start T Jn Prov
      (fun dF sF d s => LineN dF sF d s ∧ LineN' dF sF d s)
      (fun dF sF d s => LineJ dF sF d s ∧ LineJ' dF sF d s) := by
  intro ω j hj hω ht hjn
  obtain ⟨h1, h2⟩ := h ω j hj hω ht hjn
  obtain ⟨h1', h2'⟩ := h' ω j hj hω ht hjn
  exact ⟨fun i hi hi' hp hq => ⟨h1 i hi hi' hp hq, h1' i hi hi' hp hq⟩,
    fun j' hj' hj'' hp hq => ⟨h2 j' hj' hj'' hp hq, h2' j' hj' hj'' hp hq⟩⟩

/-- The process facts at every place as a pathwise piece, for symmetric corrections and arbitrary
premises. -/
private theorem warmRunAux_stepPath_state {ρ : ℝ} {c : Ctx} {g : GridNodes n} {k : ℕ → ℕ} {N : ℕ}
    {ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ}
    (hs : ∀ j ω, (ℰ j ω).IsSymm) (hk : StrictMono k) (hγ : 0 < c.γ) (h𝔪 : 0 < c.𝔪)
    (hY : 0 < c.mf.im)
    (h𝔟 : 1 < c.𝔟) (ht : gridTime g (k 0) = c.s₀) {Start : Set (GridSpace (Site l) n Ωs)}
    {T : ℕ → Set (GridSpace (Site l) n Ωs)}
    {Jn : RespData l → RespData l → Matrix (Site l) (Site l) ℝ → ℝ → Prop}
    {Prov : RespData l → ℝ → RespData l → ℝ → Prop} :
    StepPathE c.E c.𝔪 c.γ c.𝔟 ρ c.mf g ℰ k N Start T Jn Prov (WarmStateLine c)
      (WarmStateLine c) := by
  have hmono := warmRunAux_time_mono g
  intro ω j _ _ _ _
  refine ⟨fun i hi _ _ _ => ⟨?_, ?_, ?_⟩, fun j' hj' _ _ _ => ⟨?_, ?_, ?_⟩⟩
  · exact (warmRun_data_state c.E c.𝔪 c.γ c.𝔟 ρ c.mf g hs hk hγ h𝔪 hY h𝔟 ω hi).imp
      (fun h => h.2) fun h => h.2
  · rw [← ht]
    exact hmono hi
  · refine hmono ?_
    exact Nat.findGreatest_spec (P := fun j => k j ≤ i) (Nat.zero_le i) hi
  · exact (warmRun_pre_state c.E c.𝔪 c.γ c.𝔟 ρ c.mf g hs hk hγ h𝔪 hY h𝔟 ω j').imp (fun h => h.2.1)
      fun h => h.2
  · rw [← ht]
    exact hmono (hk.monotone (Nat.zero_le _))
  · obtain ⟨j, rfl⟩ : ∃ j, j' = j + 1 := ⟨j' - 1, by omega⟩
    beta_reduce
    rw [warmRunAux_frozen_succ hk]
    exact hmono (hk (Nat.lt_add_one j)).le

/-- The path of Proposition 19 [pr:warm] for one realization, over abstract allowances: from the
pathwise pieces of the step units and of the scalar, smoothing and row steps for all corrections
with `CorrHyp`, the bundle before the first join, the output of join `0`, and the join estimate of
§18.2 [inw:12.2] at the later joins, every history of the start event that passes the tests of the
stages `< J` has `WarmHistory` up to join `J`. -/
theorem warmRun_path_realization {Ab : ℝ} {t2 : Tier2} {t4 : Tier4} {t6 : Tier6} {t8 : Tier8}
    {c : Ctx} {Δ θ Cgp : ℝ} (hS : WarmScale t2 t4 t6 t8 c Δ θ) (h𝔟 : 1 < c.𝔟)
    {Fam : Set (Site l → ℝ)} {Mo : ℕ}
    {ρ : ℝ} {g : GridNodes n} {k : ℕ → ℕ} (hk : StrictMono k) (ht : gridTime g (k 0) = c.s₀) {N : ℕ}
    {CJ Cc : ℝ} {Start : Set (GridSpace (Site l) n Ωs)}
    {T : (ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) → ℕ →
      Set (GridSpace (Site l) n Ωs)} (hT : TestCausalE T)
    (hunits : ∀ ℰ, CorrHyp c.E c.𝔪 c.γ c.𝔟 ρ c.mf g k N CJ Cc ℰ →
      StepPathE c.E c.𝔪 c.γ c.𝔟 ρ c.mf g ℰ k N Start (T ℰ) (JoinOK c.𝔟 Ab t6.aEnd t6.bS c.A c.s₀)
        (WarmProv t2 t4 t6 t8 c Δ Fam Mo) (WarmUnitLine t2 t4 t6 t8 c Fam Mo)
        (fun dF sF d s => WarmUnitLine t2 t4 t6 t8 c Fam Mo dF sF d s ∧
          WarmInLine t6 t8 c Cgp Fam d s))
    (hpieces : ∀ ℰ, CorrHyp c.E c.𝔪 c.γ c.𝔟 ρ c.mf g k N CJ Cc ℰ →
      StepPathE c.E c.𝔪 c.γ c.𝔟 ρ c.mf g ℰ k N Start (T ℰ) (JoinOK c.𝔟 Ab t6.aEnd t6.bS c.A c.s₀)
        (WarmProv t2 t4 t6 t8 c Δ Fam Mo) (WarmPieceLine t2 t8 c Δ) (WarmPieceLine t2 t8 c Δ))
    {ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ}
    (hℰ : CorrHyp c.E c.𝔪 c.γ c.𝔟 ρ c.mf g k N CJ Cc ℰ) {ω : GridSpace (Site l) n Ωs}
    (hω : ω ∈ Start)
    (hbP : WarmProv t2 t4 t6 t8 c Δ Fam Mo (stageDataE c.E c.𝔪 c.γ c.𝔟 ρ c.mf g ℰ k ω (k 0))
      (gridTime g (k 0)) (stagePreE c.E c.𝔪 c.γ c.𝔟 ρ c.mf g ℰ k ω 0) (gridTime g (k 0)))
    (hbJ : JoinOK c.𝔟 Ab t6.aEnd t6.bS c.A c.s₀ (stagePreE c.E c.𝔪 c.γ c.𝔟 ρ c.mf g ℰ k ω 0)
      (stageDataE c.E c.𝔪 c.γ c.𝔟 ρ c.mf g ℰ k ω (k 0)) (ℰ 0 ω) (gridTime g (k 0)))
    (hjoin : ∀ j, 1 ≤ j → j ≤ N → (stagePreRootE c.E c.𝔪 c.γ c.𝔟 ρ c.mf g ℰ k ω j).isSome →
      WarmInLine t6 t8 c Cgp Fam (stagePreE c.E c.𝔪 c.γ c.𝔟 ρ c.mf g ℰ k ω j) (gridTime g (k j)) →
      JoinOK c.𝔟 Ab t6.aEnd t6.bS c.A c.s₀ (stagePreE c.E c.𝔪 c.γ c.𝔟 ρ c.mf g ℰ k ω j)
        (stageDataE c.E c.𝔪 c.γ c.𝔟 ρ c.mf g ℰ k ω (k j)) (ℰ j ω) (gridTime g (k j)))
    {J : ℕ} (hJ : J ≤ N) (htest : ∀ j < J, ω ∈ T ℰ j) :
    WarmHistory Ab t2 t4 t6 t8 c Δ Cgp Fam Mo ρ g k ℰ ω J := by
  have h𝔪 : 0 < c.𝔪 := by linarith [hS.m1]
  have hmono := warmRunAux_time_mono g
  have hs0 : ∀ j, c.s₀ ≤ gridTime g (k j) := fun j => by
    rw [← ht]
    exact hmono (hk.monotone (Nat.zero_le _))
  -- the root from the field line of the bundle
  have hne : ∀ {dF : RespData l} {sF : ℝ} {d : RespData l} {s : ℝ},
      WarmProv t2 t4 t6 t8 c Δ Fam Mo dF sF d s → d.ν ≠ 0 := fun h =>
    warmRunAux_field_ne_zero hS.im hS.delta ((ordScalar_split _ _ _ _ _ _ _ _ _ _ _).1
      ((ordinary_split _ _ _ _ _ _ _ _ _ _ _ _).1 h.1).1).1
  have hpr : ∀ j, (stagePreE c.E c.𝔪 c.γ c.𝔟 ρ c.mf g ℰ k ω j).ν ≠ 0 →
      (stagePreRootE c.E c.𝔪 c.γ c.𝔟 ρ c.mf g ℰ k ω j).isSome := fun j h =>
    ((warmRun_pre_state c.E c.𝔪 c.γ c.𝔟 ρ c.mf g hℰ.1.1 hk hS.var h𝔪 hS.im h𝔟 ω j).resolve_right
      fun h' => h h'.2).1
  have hnr : ∀ i, k 0 ≤ i → (stageDataE c.E c.𝔪 c.γ c.𝔟 ρ c.mf g ℰ k ω i).ν ≠ 0 →
      (stageRootE c.E c.𝔪 c.γ c.𝔟 ρ c.mf g ℰ k ω i).isSome := fun i hi h =>
    ((warmRun_data_state c.E c.𝔪 c.γ c.𝔟 ρ c.mf g hℰ.1.1 hk hS.var h𝔪 hS.im h𝔟 ω hi).resolve_right
      fun h' => h h'.2).1
  obtain ⟨r1, r2, r3⟩ := warmRun_path_run (E := c.E) (𝔪 := c.𝔪) (𝔟 := c.𝔟) (ρ := ρ) (m := c.mf)
    (g := g) (N := N) (Start := Start) (Jn := JoinOK c.𝔟 Ab t6.aEnd t6.bS c.A c.s₀)
    (Prov := WarmProv t2 t4 t6 t8 c Δ Fam Mo)
    (LineN := fun dF sF d s => WarmStateLine c dF sF d s ∧ WarmPieceLine t2 t8 c Δ dF sF d s ∧
      WarmUnitLine t2 t4 t6 t8 c Fam Mo dF sF d s)
    (LineJ := fun dF sF d s => WarmStateLine c dF sF d s ∧ WarmPieceLine t2 t8 c Δ dF sF d s ∧
      WarmUnitLine t2 t4 t6 t8 c Fam Mo dF sF d s ∧ WarmInLine t6 t8 c Cgp Fam d s)
    hk (Hyp := CorrHyp c.E c.𝔪 c.γ c.𝔟 ρ c.mf g k N CJ Cc) hT
    (fun ℰ J h => warmRunAux_corrHyp_trunc c.E c.𝔪 c.γ c.𝔟 ρ c.mf g h J)
    (fun ℰ h ω j _ h0 => warmRun_joinOK_data_zero c.E c.𝔪 c.γ c.𝔟 ρ c.mf g h.1.1 hk hS.var h𝔪
      hS.im h𝔟 h0
      ((Real.rpow_nonneg (by linarith) _).trans (hS.caps.2.1 _ (hs0 j)).1))
    (fun ℰ h => warmRunAux_stepPath_and (warmRunAux_stepPath_state h.1.1 hk hS.var h𝔪 hS.im h𝔟 ht)
      (warmRunAux_stepPath_and (hpieces ℰ h) (hunits ℰ h)))
    (fun _ _ _ _ h => (warmRun_bundle hS h.1 h.2.1 h.2.2).2)
    (fun _ _ _ _ h => (warmRun_bundle hS h.1 h.2.1 h.2.2.1).2) hℰ hω hbP hbJ
    (fun J hJ h => hjoin (J + 1) (by omega) (by omega)
      (hpr _ (hne (warmRun_bundle hS h.1 h.2.1 h.2.2.1).2)) h.2.2.2) J hJ htest
  have hpre : ∀ j ≤ J, WarmProv t2 t4 t6 t8 c Δ Fam Mo
      (stageDataE c.E c.𝔪 c.γ c.𝔟 ρ c.mf g ℰ k ω (k (j - 1))) (gridTime g (k (j - 1)))
      (stagePreE c.E c.𝔪 c.γ c.𝔟 ρ c.mf g ℰ k ω j) (gridTime g (k j)) := by
    intro j hj
    rcases j with - | j
    · exact hbP
    · have h := r2 j (by omega)
      exact (warmRun_bundle hS h.1 h.2.1 h.2.2.1).2
  refine ⟨r1, fun j hj => ⟨hpr j (hne (hpre j hj)), hpre j hj⟩, fun j hj hj' => ?_,
    fun h1 i hi hi' => ?_, fun h1 h60 => ?_⟩
  · obtain ⟨j, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    exact (r2 j (by omega)).2.2.2
  · have h := r3 h1 i hi hi'
    have h' := (warmRun_bundle hS h.1 h.2.1 h.2.2).2
    exact ⟨hnr i hi (hne h'), h'⟩
  · exact (r3 h1 (k J) (hk.monotone (Nat.zero_le _)) le_rfl).2.2.term h60

end Run

end AndersonEdge
