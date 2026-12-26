module

public import AndersonEdge.Select.Metric

/-!
# The marked residual

§32.3 [sub:admission-4], the three rules on the event of the budget: on a marked tile the residual
is the real diagonal `[v − g]`, `g = v·1(|v| ≤ u^{−.02}β_j)`, and every mask is one rule with
unmarked signed residuals and a marked real diagonal.
-/

@[expose] public section

open Matrix MeasureTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Stage Anderson2D.Assign

noncomputable section

namespace AndersonEdge

/-- The marked residual `v − g` of §32.3 [sub:admission-4] of the stage `j` in physical units, on a
tile of cost above `Hact`, with the clip level `θ`; it is `0` on a tile of smaller cost. -/
def markRes {L k np n : ℕ} [NeZero L] [NeZero np] [NeZero k] {Ω κ : Type}
    (F : Fr n) (Hact : ℝ) (θ : ℕ → ℝ) (nat : Ω → Fin n → Site L → ℝ) (R : Reg L k np n Ω κ)
    (ω : Ω) (j : ℕ) (x : Site L) : ℝ :=
  open Classical in if ∃ a, InTile L k a x ∧ Hact < tcost L k (R.dv F nat ω j) a then
    F.m.im⁻¹ * (F.sig j * R.dv F nat ω j x -
      clip (θ j) (fun z => F.sig j * R.dv F nat ω j z) x) else 0

/-! ### The read-out of a mask and the two blocks -/

section Read

variable {L k np n : ℕ} [NeZero L] [NeZero np] [NeZero k] {Ω κ : Type}

/-- The cells and metrics of a read-out are those of the register. -/
private theorem clip_read_fields (R : Reg L k np n Ω κ) (M : Finset (Tl k)) :
    (R.read M).c.cell = R.cell ∧ (R.read M).c.V = R.V := by
  simp only [Reg.read, and_self]

/-- On a cell that meets a tile of the mask the read-out takes the marked block. -/
private theorem clip_read_true (R : Reg L k np n Ω κ) (M : Finset (Tl k)) (j : ℕ) (ω : Ω) (q : κ)
    (h : ∃ a ∈ M, ∃ x, InTile L k a x ∧ R.cell j x = q) :
    (R.read M).c.Φ j ω q = R.Φ true j ω q := by
  classical
  simp only [Reg.read]
  exact congrArg (fun b => R.Φ b j ω q) (decide_eq_true_iff.2 h)

/-- On a cell that meets no tile of the mask the read-out takes the unmarked block. -/
private theorem clip_read_false (R : Reg L k np n Ω κ) (M : Finset (Tl k)) (j : ℕ) (ω : Ω) (q : κ)
    (h : ¬ ∃ a ∈ M, ∃ x, InTile L k a x ∧ R.cell j x = q) :
    (R.read M).c.Φ j ω q = R.Φ false j ω q := by
  classical
  simp only [Reg.read]
  exact congrArg (fun b => R.Φ b j ω q) (decide_eq_false_iff_not.2 h)

/-- The residual of one cell of a read-out in terms of the register. -/
private theorem clip_read_res (R : Reg L k np n Ω κ) (F : Fr n)
    (nat : Ω → Fin n → Site L → ℝ) (M : Finset (Tl k)) (ω : Ω) (j : ℕ) (q : κ) :
    (R.read M).res F nat ω j q =
      diagonal (cut (R.cell j) q fun z => F.sig j * R.dv F nat ω j z) -
        Anderson2D.CommonJump.install (cellBlock (R.cell j) q (R.V j ω q))
          ((R.read M).c.Φ j ω q) := by
  obtain ⟨h1, h2⟩ := clip_read_fields R M
  unfold Asg.res
  rw [h1, h2, (reg_read R F nat M).1 ω j]

variable {F : Fr n} {Hact : ℝ} {θ : ℕ → ℝ} {nat : Ω → Fin n → Site L → ℝ}
  {R : Reg L k np n Ω κ}

/-- The cell of a site of an unmarked tile meets no tile of the mask. -/
private theorem clip_unmarked (hk : 4 ≤ k) (h : RegRule F Hact θ nat R) {a : Tl k} {x : Site L}
    (hx : InTile L k a x) {M : Finset (Tl k)} (ha : a ∉ M) (j : ℕ) :
    ¬ ∃ a' ∈ M, ∃ z, InTile L k a' z ∧ R.cell j z = R.cell j x := by
  rintro ⟨a', ha', z, hz, hzx⟩
  have h1 := (h.cells j fun _ => ∅).1 z x hzx a' hz
  have e : a' = a := (run_tile_eq hk h1).symm.trans (run_tile_eq hk hx)
  exact ha (e ▸ ha')

/-- The unmarked block is the spectral cut at `t_c`. -/
private theorem clip_free (h : RegRule F Hact θ nat R) (ω : Ω) (j : ℕ) (x : Site L) :
    R.Φ false j ω (R.cell j x) =
      Anderson2D.CommonJump.phi (cellBlock (R.cell j) (R.cell j x) (R.V j ω (R.cell j x))) F.dl
        (cut (R.cell j) (R.cell j x) fun z => F.sig j * R.dv F nat ω j z) := by
  rw [h.phi]
  unfold primPhi
  exact ite_eq_right fun h' => Bool.false_ne_true h'.1

/-- For a tile of cost at most `Hact` the two blocks of a cell agree, §32.3 [sub:admission-4],
first rule. -/
private theorem clip_low (h : RegRule F Hact θ nat R) (ω : Ω) (j : ℕ) (x : Site L)
    (hc : ¬ ∃ a, InTile L k a x ∧ Hact < tcost L k (R.dv F nat ω j) a) :
    R.Φ true j ω (R.cell j x) = R.Φ false j ω (R.cell j x) := by
  rw [clip_free h, h.phi]
  unfold primPhi
  exact ite_eq_right fun h' => hc h'.2

end Read

/-- The squared norm of a vector on a cell that lies in the tile `a` is at most the cost of `a`. -/
private theorem clip_cell_cost {L k : ℕ} [NeZero L] {κ : Type} {cell : Site L → κ} {a : Tl k}
    {x : Site L} (h : ∀ z, cell z = cell x → InTile L k a z) (v : Site L → ℝ) :
    ∑ z, cut cell (cell x) v z ^ 2 ≤ tcost L k v a := by
  classical
  unfold tcost cut
  rw [Finset.sum_filter]
  refine Finset.sum_le_sum fun z _ => ?_
  by_cases h1 : cell z = cell x
  · rw [ite_eq_left h1, ite_eq_left (h z h1)]
  · rw [ite_eq_right h1, zero_pow two_ne_zero]
    split_ifs
    · positivity
    · exact le_rfl

/-- Every mask is one rule when the residuals on its tiles are diagonal, §32.3
[sub:admission-4]. -/
private theorem clip_rule {L k np n : ℕ} [NeZero L] [NeZero np] [NeZero k] (hk : 4 ≤ k)
    (hkL : k ≤ L) (hnp : np = 6 * Host.tileLen L k) {Ωs : Fin (n + 1) → Type}
    [∀ i, MeasurableSpace (Ωs i)] {κ : Type} {F : Fr n} {Hact : ℝ} {θ : ℕ → ℝ}
    {R : Reg L k np n (GridSpace (Site L) n Ωs) κ} (h : RegRule F Hact θ natD R) (hb : 1 ≤ F.𝔟)
    (M : Finset (Tl k)) (ω : GridSpace (Site L) n Ωs)
    (hmk : ∀ j ≤ F.N, ∀ a ∈ M, ∀ x, InTile L k a x →
      ((R.read M).res F natD ω j (R.cell j x)).IsDiag) :
    MaskRule F (R.read M) M (R.hs ω) ω := by
  classical
  obtain ⟨hcell, hV⟩ := clip_read_fields R M
  refine ⟨reg_sum hk hkL hnp h M ω, fun j x => ?_, fun j _ a ha x hx => ?_,
    fun j hj a ha x hx => ?_⟩
  · rw [hcell]
    by_cases hm : ∃ a ∈ M, ∃ z, InTile L k a z ∧ R.cell j z = R.cell j x
    · rw [clip_read_true R M j ω _ hm]
      exact (reg_block hk hb h true ω j x).1
    · rw [clip_read_false R M j ω _ hm]
      exact (reg_block hk hb h false ω j x).1
  · rw [hcell, hV, (reg_read R F natD M).1 ω j,
      clip_read_false R M j ω _ (clip_unmarked hk h hx ha j)]
    exact clip_free h ω j x
  · rw [hcell]
    exact hmk j hj a ha x hx

/-- The residual of a marked cell, §32.3 [sub:admission-4], first and third rule: with the threshold
`u^{.00014}` and the clip `u^{−.02}β_j` it is the real diagonal `Y[markRes]`, without any bound on
the cost of the tile. -/
theorem reg_marked (CP C₁ L₀ : ℝ) (hCP : 0 < CP) (hC₁ : 0 < C₁) (hL : 1 ≤ L₀) : ∃ u₀ : ℝ,
    1 ≤ u₀ ∧ ∀ (u γ : ℝ), u₀ ≤ u →
    ∀ (n L k np : ℕ) [NeZero L] [NeZero np] [NeZero k] (Ωs : Fin (n + 1) → Type)
      [∀ i, MeasurableSpace (Ωs i)] (κ : Type) (F : Fr n)
      (R : Reg L k np n (GridSpace (Site L) n Ωs) κ) (ω : GridSpace (Site L) n Ωs),
    RegPt u γ CP C₁ L₀ F R ω →
    ∀ (M : Finset (Tl k)), ∀ j ≤ F.N, ∀ a ∈ M, ∀ x, InTile L k a x →
      (R.read M).res F natD ω j (R.cell j x) = diagonal (cut (R.cell j) (R.cell j x) fun z =>
        F.m.im * markRes F (selAct u) (selClip u F) natD R ω j z) := by
  obtain ⟨u₁, h₁, H1⟩ := cell_residual CP C₁ L₀ (2 ^ 9) hCP hC₁ hL
  obtain ⟨u₂, -, H2⟩ := clip_size
  refine ⟨max u₁ u₂, h₁.trans (le_max_left _ _), ?_⟩
  intro u γ hu n L k np _ _ _ Ωs _ κ F R ω hP M j hj a ha x hx
  classical
  have hu1 : u₁ ≤ u := (le_max_left _ _).trans hu
  have hu2 : u₂ ≤ u := (le_max_right _ _).trans hu
  have hu0 : 0 < u := lt_of_lt_of_le one_pos (h₁.trans hu1)
  obtain ⟨hk, hkL, hnp⟩ := hP.tiles
  have hkL' : k ≤ L := by omega
  have hr := hP.rule
  have hb : 1 ≤ F.𝔟 := by
    rw [hP.frame.base]
    exact Real.one_le_rpow (h₁.trans hu1) (by norm_num)
  have hY : 0 < F.m.im := by linarith [hP.frame.root.1]
  have hβ : 0 < F.bet j := by
    have hγ := hP.frame.var.1
    unfold Fr.bet remVar
    rw [hP.frame.var.2.2, one_div, inv_inv]
    positivity
  have hcard : Fintype.card Bits ≤ 2 ^ 9 := (window_tiles hk hkL' a).1.le
  -- the cell of `x` lies in the tile `a`
  have htile : ∀ z, R.cell j z = R.cell j x → InTile L k a z := fun z hz =>
    (hr.cells j fun _ => ∅).1 x z hz.symm a hx
  have hbig : ∀ z, R.cell j z = R.cell j x →
      ((∃ a', InTile L k a' z ∧ selAct u < tcost L k (R.dv F natD ω j) a') ↔
        selAct u < tcost L k (R.dv F natD ω j) a) := fun z hz => by
    refine ⟨?_, fun h => ⟨a, htile z hz, h⟩⟩
    rintro ⟨a', ha', h⟩
    have e : a' = a := (run_tile_eq hk ha').symm.trans (run_tile_eq hk (htile z hz))
    exact e ▸ h
  have hbit := clip_read_true R M j ω (R.cell j x) ⟨a, ha, x, hx, rfl⟩
  have hcut : ∀ (v : Site L → ℝ) z, R.cell j z = R.cell j x →
      cut (R.cell j) (R.cell j x) v z = v z := fun v z hz => by
    unfold cut
    exact ite_eq_left hz
  have hcut0 : ∀ (v : Site L → ℝ) z, R.cell j z ≠ R.cell j x →
      cut (R.cell j) (R.cell j x) v z = 0 := fun v z hz => by
    unfold cut
    exact ite_eq_right hz
  by_cases hH : selAct u < tcost L k (R.dv F natD ω j) a
  · -- the clipped displacement is installed exactly
    have hmet := metric_norm (A := R.read M) (m₀ := 2 ^ 9) hk hkL hnp hu0
      ⟨hP.frame.var.1, hP.frame.var.2.2⟩ hY hcard (reg_sum hk hkL' hnp hr M ω) hP.states.1 hj hβ x
    simp only [(clip_read_fields R M).1, (clip_read_fields R M).2] at hmet
    obtain ⟨hV, hΛ, hker⟩ := hmet
    have hθ : 0 ≤ selClip u F j := by
      unfold selClip
      exact mul_nonneg (Real.rpow_nonneg hu0.le _) hβ.le
    have hclip := clip_install (t := selClip u F j) (δ := F.dl / 2)
      (g := clip (selClip u F j)
        (cut (R.cell j) (R.cell j x) fun z => F.sig j * R.dv F natD ω j z)) hV hΛ
      (by positivity)
      (by
        have h := H2 u hu2 _ hβ
        unfold selClip Fr.dl
        rw [hP.frame.base]
        exact h)
      (fun z => by
        unfold clip
        split_ifs with h
        · exact h
        · rw [abs_zero]
          exact hθ)
      (fun w hw z hz => hker w hw z (by
        by_contra h
        refine hz ?_
        have h0 := hcut0 (fun z => F.sig j * R.dv F natD ω j z) z h
        unfold clip
        rw [h0, ite_self]))
    have hphi : R.Φ true j ω (R.cell j x) = Anderson2D.CommonJump.phi
        (cellBlock (R.cell j) (R.cell j x) (R.V j ω (R.cell j x))) (F.dl / 2)
        (clip (selClip u F j)
          (cut (R.cell j) (R.cell j x) fun z => F.sig j * R.dv F natD ω j z)) := by
      rw [hr.phi]
      unfold primPhi
      exact ite_eq_left ⟨rfl, a, hx, hH⟩
    rw [clip_read_res, hbit, hphi, hclip.2, diagonal_sub]
    refine congrArg diagonal (funext fun z => ?_)
    by_cases hz : R.cell j z = R.cell j x
    · have hm : F.m.im * markRes F (selAct u) (selClip u F) natD R ω j z =
          F.sig j * R.dv F natD ω j z -
            clip (selClip u F j) (fun z => F.sig j * R.dv F natD ω j z) z := by
        unfold markRes
        rw [ite_eq_left ((hbig z hz).2 hH), mul_inv_cancel_left₀ hY.ne']
      rw [hcut _ z hz, hcut _ z hz, hm]
      unfold clip
      rw [hcut _ z hz]
    · rw [hcut0 _ z hz, hcut0 _ z hz]
      unfold clip
      rw [hcut0 _ z hz, ite_self, sub_zero]
  · -- the marked block is the unmarked block, and the unmarked residual vanishes
    have hlow : R.Φ true j ω (R.cell j x) = R.Φ false j ω (R.cell j x) :=
      clip_low hr ω j x fun h => hH ((hbig x rfl).1 h)
    have hfree : (R.read ∅).c.Φ j ω (R.cell j x) = R.Φ false j ω (R.cell j x) :=
      clip_read_false R ∅ j ω _ fun ⟨a', ha', _⟩ => Finset.notMem_empty a' ha'
    have e : (R.read M).res F natD ω j (R.cell j x) =
        (R.read ∅).res F natD ω j (R.cell j x) := by
      rw [clip_read_res, clip_read_res, hbit, hfree, hlow]
    have hrule : MaskRule F (R.read ∅) ∅ (R.hs ω) ω :=
      clip_rule hk hkL' hnp hr hb ∅ ω fun _ _ a' ha' => absurd ha' (Finset.notMem_empty a')
    have h0 := H1 u γ hu1 n L k np Ωs κ Bits F Fintype.card_pos hcard hk hkL hnp hP.frame
      (R.read ∅) ∅ (R.hs ω) ω hrule hP.states.1 j hj a (Finset.notMem_empty a) x hx
    simp only [(clip_read_fields R ∅).1, (reg_read R F natD ∅).1] at h0
    rw [e, h0.2.2.1 ((clip_cell_cost htile _).trans (not_lt.1 hH)), ← diagonal_zero]
    refine congrArg diagonal (funext fun z => ?_)
    by_cases hz : R.cell j z = R.cell j x
    · have hm : markRes F (selAct u) (selClip u F) natD R ω j z = 0 := by
        unfold markRes
        exact ite_eq_right fun h => hH ((hbig z hz).1 h)
      rw [hcut _ z hz, hm, mul_zero]
    · rw [hcut0 _ z hz]

/-- Every mask of the register is one rule of §32.3 [sub:admission-4]: spectral cut on the unmarked
tiles, real diagonal on the marked tiles. The states of the squares are the same for all masks. -/
theorem reg_mask (CP C₁ L₀ : ℝ) (hCP : 0 < CP) (hC₁ : 0 < C₁) (hL : 1 ≤ L₀) : ∃ u₀ : ℝ,
    1 ≤ u₀ ∧ ∀ (u γ : ℝ), u₀ ≤ u →
    ∀ (n L k np : ℕ) [NeZero L] [NeZero np] [NeZero k] (Ωs : Fin (n + 1) → Type)
      [∀ i, MeasurableSpace (Ωs i)] (κ : Type) (F : Fr n)
      (R : Reg L k np n (GridSpace (Site L) n Ωs) κ) (ω : GridSpace (Site L) n Ωs),
    RegPt u γ CP C₁ L₀ F R ω →
    ∀ (M : Finset (Tl k)), MaskRule F (R.read M) M (R.hs ω) ω ∧
      ∀ x, glueDiag F (R.read M) M ω x = open Classical in if ∃ a ∈ M, InTile L k a x then
        ∑ j ∈ Finset.range (F.N + 1), markRes F (selAct u) (selClip u F) natD R ω j x else 0 := by
  obtain ⟨u₁, h₁, H1⟩ := reg_marked CP C₁ L₀ hCP hC₁ hL
  refine ⟨u₁, h₁, ?_⟩
  intro u γ hu n L k np _ _ _ Ωs _ κ F R ω hP M
  classical
  obtain ⟨hk, hkL, hnp⟩ := hP.tiles
  have hkL' : k ≤ L := by omega
  have hb : 1 ≤ F.𝔟 := by
    rw [hP.frame.base]
    exact Real.one_le_rpow (h₁.trans hu) (by norm_num)
  have hY : 0 < F.m.im := by linarith [hP.frame.root.1]
  have hm := H1 u γ hu n L k np Ωs κ F R ω hP M
  refine ⟨clip_rule hk hkL' hnp hP.rule hb M ω fun j hj a ha x hx => ?_, fun x => ?_⟩
  · rw [hm j hj a ha x hx]
    exact isDiag_diagonal _
  · unfold glueDiag
    by_cases h : ∃ a ∈ M, InTile L k a x
    · rw [ite_eq_left h, ite_eq_left h, Finset.mul_sum]
      obtain ⟨a, ha, hx⟩ := h
      refine Finset.sum_congr rfl fun j hj => ?_
      have hc : cut (R.cell j) (R.cell j x)
          (fun z => F.m.im * markRes F (selAct u) (selClip u F) natD R ω j z) x =
          F.m.im * markRes F (selAct u) (selClip u F) natD R ω j x := by
        unfold cut
        exact ite_eq_left rfl
      rw [(clip_read_fields R M).1, hm j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)) a ha x hx,
        diagonal_apply_eq, hc, inv_mul_cancel_left₀ hY.ne']
    · rw [ite_eq_right h, ite_eq_right h]

/-- The signed residual of the stage `j` on the tile `a` in physical units, the block of the bit
`false`: one matrix for all masks that do not mark `a`, §32.3 [sub:admission-4]. -/
def signRes {L k np n : ℕ} [NeZero L] [NeZero np] [NeZero k] {Ωs : Fin (n + 1) → Type}
    [∀ i, MeasurableSpace (Ωs i)] {κ : Type} (F : Fr n)
    (R : Reg L k np n (GridSpace (Site L) n Ωs) κ) (ω : GridSpace (Site L) n Ωs) (j : ℕ)
    (a : Tl k) : Matrix (Site L) (Site L) ℂ :=
  tilePart k (glueLayer F (R.read ∅) ω j) a

/-! ### The support of one residual -/

/-- A function of a symmetric matrix that vanishes at `0` has the matrix as a left and as a right
factor. -/
private theorem clip_cfc_factor {ι : Type*} [Fintype ι] [DecidableEq ι] (f : ℝ → ℝ) (hf : f 0 = 0)
    {M : Matrix ι ι ℝ} (hM : IsSelfAdjoint M) :
    cfc f M = M * cfc (fun t => f t / t) M ∧ cfc f M = cfc (fun t => f t / t) M * M := by
  have hc : ∀ g : ℝ → ℝ, ContinuousOn g (spectrum ℝ M) := fun g =>
    (Matrix.finite_real_spectrum (A := M)).continuousOn g
  have e : ∀ t : ℝ, t * (f t / t) = f t := fun t => by
    by_cases ht : t = 0
    · rw [ht, hf, zero_mul]
    · exact mul_div_cancel₀ _ ht
  constructor
  · conv_rhs => arg 1; rw [← cfc_id' ℝ M hM]
    rw [← cfc_mul _ _ M (hc _) (hc _)]
    exact cfc_congr fun t _ => (e t).symm
  · conv_rhs => arg 2; rw [← cfc_id' ℝ M hM]
    rw [← cfc_mul _ _ M (hc _) (hc _)]
    exact cfc_congr fun t _ => by rw [mul_comm, e]

/-- The installation in the metric of one cell is supported on that cell. -/
private theorem clip_install_supp {l : ℕ} [NeZero l] {κ : Type} (cell : Site l → κ) (q : κ)
    (V Φ : Matrix (Site l) (Site l) ℝ) {x z : Site l}
    (h : Anderson2D.CommonJump.install (cellBlock cell q V) Φ x z ≠ 0) :
    cell x = q ∧ cell z = q := by
  classical
  have hf : (Real.sqrt (0 : ℝ))⁻¹ = 0 := by rw [Real.sqrt_zero, _root_.inv_zero]
  by_cases hM : IsSelfAdjoint (cellBlock cell q V)
  · obtain ⟨hl, hr⟩ := clip_cfc_factor (fun t : ℝ => (Real.sqrt t)⁻¹) hf hM
    unfold Anderson2D.CommonJump.install at h
    constructor
    · by_contra hx
      refine h ?_
      have h0 : ∀ y, cfc (fun t : ℝ => (Real.sqrt t)⁻¹) (cellBlock cell q V) x y = 0 := fun y => by
        rw [hl, Matrix.mul_apply]
        refine Finset.sum_eq_zero fun w _ => ?_
        have h1 : cellBlock cell q V x w = 0 := by
          simp only [cellBlock, of_apply]
          exact ite_eq_right fun hc => hx hc.1
        rw [h1, zero_mul]
      rw [Matrix.mul_apply]
      refine Finset.sum_eq_zero fun y _ => ?_
      rw [Matrix.mul_apply, Finset.sum_eq_zero fun w _ => by rw [h0 w, zero_mul], zero_mul]
    · by_contra hz
      refine h ?_
      have h0 : ∀ y, cfc (fun t : ℝ => (Real.sqrt t)⁻¹) (cellBlock cell q V) y z = 0 := fun y => by
        rw [hr, Matrix.mul_apply]
        refine Finset.sum_eq_zero fun w _ => ?_
        have h1 : cellBlock cell q V w z = 0 := by
          simp only [cellBlock, of_apply]
          exact ite_eq_right fun hc => hz hc.2
        rw [h1, mul_zero]
      rw [Matrix.mul_apply]
      exact Finset.sum_eq_zero fun y _ => by rw [h0 y, mul_zero]
  · refine absurd ?_ h
    unfold Anderson2D.CommonJump.install
    rw [cfc_apply_of_not_predicate _ hM, Matrix.zero_mul, Matrix.zero_mul, Matrix.zero_apply]

/-- A layer of a read-out by entries: the residual of the cell of the row, which vanishes outside
that cell. -/
private theorem clip_layer_apply {L k np n : ℕ} [NeZero L] [NeZero np] [NeZero k]
    {Ωs : Fin (n + 1) → Type} [∀ i, MeasurableSpace (Ωs i)] {κ : Type} (F : Fr n)
    (R : Reg L k np n (GridSpace (Site L) n Ωs) κ) (M : Finset (Tl k))
    (ω : GridSpace (Site L) n Ωs) (j : ℕ) (x z : Site L) :
    glueLayer F (R.read M) ω j x z =
        ((F.m.im⁻¹ : ℝ) : ℂ) * (((R.read M).res F natD ω j (R.cell j x) x z : ℝ) : ℂ) ∧
      (R.cell j x ≠ R.cell j z → (R.read M).res F natD ω j (R.cell j x) x z = 0) := by
  classical
  have hs : ∀ q, (R.read M).res F natD ω j q x z ≠ 0 → R.cell j x = q ∧ R.cell j z = q := by
    intro q h
    rw [clip_read_res, Matrix.sub_apply] at h
    by_cases hi : Anderson2D.CommonJump.install (cellBlock (R.cell j) q (R.V j ω q))
        ((R.read M).c.Φ j ω q) x z = 0
    · rw [hi, sub_zero, diagonal_apply] at h
      split_ifs at h with hxz
      · subst hxz
        unfold cut at h
        split_ifs at h with hc
        · exact ⟨hc, hc⟩
        · exact absurd rfl h
      · exact absurd rfl h
    · exact clip_install_supp _ _ _ _ hi
  refine ⟨?_, fun hne => ?_⟩
  · unfold glueLayer
    rw [Matrix.smul_apply, Matrix.map_apply, Matrix.sum_apply, smul_eq_mul,
      (clip_read_fields R M).1]
    refine congrArg (fun r : ℝ => ((F.m.im⁻¹ : ℝ) : ℂ) * (r : ℂ)) ?_
    refine Finset.sum_eq_single_of_mem (R.cell j x)
      (Finset.mem_image_of_mem _ (Finset.mem_univ x)) fun q _ hq => ?_
    by_contra h
    exact hq (hs q h).1.symm
  · by_contra h
    exact hne (hs _ h).2.symm

/-- The signed layer of a mask is the sum of the signed residuals of the unmarked tiles, §32.3
[sub:admission-4]. -/
theorem reg_layer {L k np n : ℕ} [NeZero L] [NeZero np] [NeZero k] (hk : 4 ≤ k) (hkL : k ≤ L)
    (hnp : np = 6 * Host.tileLen L k) {Ωs : Fin (n + 1) → Type} [∀ i, MeasurableSpace (Ωs i)]
    {κ : Type} {F : Fr n} {Hact : ℝ} {θ : ℕ → ℝ} {R : Reg L k np n (GridSpace (Site L) n Ωs) κ}
    (h : RegRule F Hact θ natD R) (M : Finset (Tl k)) (ω : GridSpace (Site L) n Ωs) (j : ℕ) :
    maskLayer F (R.read M) M ω j = ∑ a ∈ Finset.univ \ M, signRes F R ω j a := by
  have _ := hkL
  have _ := hnp
  classical
  ext x z
  obtain ⟨a₀, hx⟩ : ∃ a₀, InTile L k a₀ x := ⟨_, run_tile_mem hk x⟩
  have hsign : ∀ a, signRes F R ω j a x z =
      if InTile L k a x ∧ InTile L k a z then glueLayer F (R.read ∅) ω j x z else 0 := fun a => by
    unfold signRes tilePart
    rw [of_apply]
  have hoff : ∀ a, a ≠ a₀ → signRes F R ω j a x z = 0 := fun a ha => by
    rw [hsign]
    exact ite_eq_right fun h' => ha ((run_tile_eq hk h'.1).symm.trans (run_tile_eq hk hx))
  rw [Matrix.sum_apply]
  unfold maskLayer
  rw [of_apply]
  by_cases hm : a₀ ∈ M
  · rw [ite_eq_left (⟨a₀, hm, hx⟩ : ∃ a ∈ M, InTile L k a x)]
    refine (Finset.sum_eq_zero fun a ha => hoff a fun e => ?_).symm
    exact (Finset.mem_sdiff.1 ha).2 (e ▸ hm)
  have hn : ¬ ∃ a ∈ M, InTile L k a x := fun ⟨a, ha, hax⟩ =>
    hm (((run_tile_eq hk hax).symm.trans (run_tile_eq hk hx)) ▸ ha)
  rw [ite_eq_right hn, Finset.sum_eq_single_of_mem a₀
    (Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hm⟩) fun a _ ha => hoff a ha, hsign]
  have e : (R.read M).res F natD ω j (R.cell j x) = (R.read ∅).res F natD ω j (R.cell j x) := by
    rw [clip_read_res, clip_read_res,
      clip_read_false R M j ω _ (clip_unmarked hk h hx hm j),
      clip_read_false R ∅ j ω _ (clip_unmarked hk h hx (Finset.notMem_empty a₀) j)]
  have hM := clip_layer_apply F R M ω j x z
  have h0 := clip_layer_apply F R ∅ ω j x z
  by_cases hz : InTile L k a₀ z
  · rw [ite_eq_left ⟨hx, hz⟩, hM.1, h0.1, e]
  · have hne : R.cell j x ≠ R.cell j z := fun hc =>
      hz ((h.cells j fun _ => ∅).1 x z hc a₀ hx)
    rw [ite_eq_right fun h' => hz h'.2, hM.1, hM.2 hne, Complex.ofReal_zero, mul_zero]

end AndersonEdge
