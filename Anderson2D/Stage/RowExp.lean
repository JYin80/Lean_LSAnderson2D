module

public import Anderson2D.Stage.RowExpPath
public import Anderson2D.Stage.RowExpStart
public import Anderson2D.Stage.UnitFrame

/-!
# Exponential row tests along a stage

The step unit of §14.5 of Proposition 8 [wa:prop], (14.11) [wa:high], (14.12) [wa:decline] and
(14.13) [wa:shells].
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Warm Anderson2D.CommonJump

noncomputable section

namespace Anderson2D.Stage

/-- L3-b, the exponential row tests of §14.5, (14.11) [wa:high], (14.12) [wa:decline], (14.13)
[wa:shells], over a frame: `∃ τ`, then `b`, then `δ` after `B₀, D_*, A_b`; `Z_h`, the row and the
fourth row tests at ratio one. The ramp start `ζ₋` is small against `τ` and against the join rate
`a_endκ_w/(1600A_b)`, §14.7. -/
def L3bStmtF' (U : UnitFrame) : Prop :=
  ∀ t2 : Tier2, t2.OK → ∀ Ab : ℝ, 1 ≤ Ab → ∀ t4 : Tier4, t4.OK →
  ∀ (Mo : ℕ) (B₀ DS aρ CF Cc : ℝ), Step5 B₀ DS aρ CF Cc →
  ∃ τ b δ : ℝ, 0 < τ ∧ 0 < b ∧ b < 1 ∧ 0 < δ ∧ 3 ^ b - 1 < min 0.01 (τ / 10) ∧
    Ab * (3 * (B₀ + 1) * b + 2 * ((DS + 4) / 2 + B₀ + 1) * (3 ^ b - 1)) < dExp / 10000 ∧
  ∀ t6 : Tier6, t6.OK → t6.τ = τ → t6.bS = b → t6.δR = δ →
  t6.ζm ^ t6.bS < t6.τ / 2 →
    t6.ζm ^ t6.bS * max (t6.δR ^ t6.bS) (max t6.aac t6.ap) < t6.aEnd * kwExp / (6400 * Ab) →
  UnitTailF U Ab B₀ DS aρ CF Cc Mo t2 t4 t6
    (fun _ _ _ _ _ t6 _ c _ _ _ sF d s => RowLine d c.𝔪 c.side c.DS (capLen c.𝔟 c.s₀ s) t6.δR
      (zetaRamp t6.ζm sF s) t6.bS t6.τ c.j30 s 1)
    (fun _ _ _ _ _ t6 _ c _ _ _ sF d s => RowLine d c.𝔪 c.side c.DS (capLen c.𝔟 c.s₀ s) t6.δR
      (zetaRamp t6.ζm sF s) t6.bS t6.τ c.j30 s 1)

open Filter

/-! ### The constants -/

/-- The order of the constants of §14.5: at the size exponent `a` first `τ`, then `b` against `τ`,
then `δ` against `K₀` and the bound `C_J` of `J₀` from `30Λ`. -/
theorem rowExp_constants {Ab B₀ DS a K₀ CJ : ℝ} (hAb : 1 ≤ Ab) (hB₀ : 0 ≤ B₀) (hDS : 0 ≤ DS)
    (ha : 0 ≤ a) (hK₀ : 0 < K₀) (hCJ : 0 ≤ CJ) :
    ∃ τ b δ : ℝ, 0 < τ ∧ 0 < b ∧ b < 1 ∧ 0 < δ ∧ (3 : ℝ) ^ b - 1 < min 0.01 (τ / 10) ∧
      Ab * (3 * (B₀ + 1) * b + 2 * ((DS + 4) / 2 + B₀ + 1) * (3 ^ b - 1)) < dExp / 10000 ∧
      ∀ (ζ : ℝ) (n₀ : ℕ), 0 < ζ → ζ ≤ 1 → 1 ≤ n₀ →
        RowExpTests_Par.OK ⟨δ, ζ, b, τ, K₀, n₀, DS, CJ⟩ Ab B₀ a := by
  have hdE : 0 < dExp := by norm_num [dExp]
  have hX : 0 < rowExpColumn_exp a DS + 1 := by unfold rowExpColumn_exp; positivity
  have hX2 : 0 < 4 * a + DS + 4 := by positivity
  have hAb0 : 0 < Ab := by linarith
  obtain ⟨τ, hτ⟩ : ∃ τ : ℝ, τ = min (1 / 8)
      (min (dExp / (200000 * Ab * (rowExpColumn_exp a DS + 1))) (1 / (800 * (4 * a + DS + 4)))) :=
    ⟨_, rfl⟩
  have hτ0 : 0 < τ := by rw [hτ]; positivity
  have hτ1 : τ ≤ 1 / 8 := by rw [hτ]; exact min_le_left _ _
  have hτ2 : τ * (200000 * Ab * (rowExpColumn_exp a DS + 1)) ≤ dExp := by
    rw [← le_div_iff₀ (by positivity), hτ]
    exact (min_le_right _ _).trans (min_le_left _ _)
  have hτ3 : τ * (800 * (4 * a + DS + 4)) ≤ 1 := by
    rw [← le_div_iff₀ (by positivity), hτ]
    exact (min_le_right _ _).trans (min_le_right _ _)
  set Q := Ab * (3 * (B₀ + 1) + 4 * ((DS + 4) / 2 + B₀ + 1)) with hQ
  have hQ0 : 0 < Q := by positivity
  obtain ⟨b, hb⟩ : ∃ b : ℝ, b = min (τ / 40) (dExp / (20000 * Q)) := ⟨_, rfl⟩
  have hb0 : 0 < b := by rw [hb]; positivity
  have hb1 : b ≤ τ / 40 := by rw [hb]; exact min_le_left _ _
  have hb2 : b * (20000 * Q) ≤ dExp := by
    rw [← le_div_iff₀ (by positivity), hb]
    exact min_le_right _ _
  have h3b : (3 : ℝ) ^ b - 1 ≤ 2 * b := by
    have h := rpow_one_add_le_one_add_mul_self (s := 2) (by norm_num) hb0.le
      (by linarith : b ≤ 1)
    rw [show (1 : ℝ) + 2 = 3 by norm_num] at h
    linarith
  have hC := rowExpWeight_C_pos
  have hD : 0 < 2 * (rowExpWeight_C * (K₀ + 2) * (2 + CJ)) := by positivity
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = min 1 (1 / (2 * (rowExpWeight_C * (K₀ + 2) * (2 + CJ)))) :=
    ⟨_, rfl⟩
  have hδ0 : 0 < δ := by rw [hδ]; positivity
  have hδ1 : δ ≤ 1 := by rw [hδ]; exact min_le_left _ _
  have hδ2 : δ * (2 * (rowExpWeight_C * (K₀ + 2) * (2 + CJ))) ≤ 1 := by
    rw [← le_div_iff₀ hD, hδ]
    exact min_le_right _ _
  have hhigh : Ab * (3 * (B₀ + 1) * b + 2 * ((DS + 4) / 2 + B₀ + 1) * (3 ^ b - 1)) <
      dExp / 10000 := by
    have h1 : Ab * (3 * (B₀ + 1) * b + 2 * ((DS + 4) / 2 + B₀ + 1) * (3 ^ b - 1)) ≤ Q * b := by
      have h2 : 2 * ((DS + 4) / 2 + B₀ + 1) * (3 ^ b - 1) ≤
          2 * ((DS + 4) / 2 + B₀ + 1) * (2 * b) := mul_le_mul_of_nonneg_left h3b (by positivity)
      calc _ ≤ Ab * (3 * (B₀ + 1) * b + 2 * ((DS + 4) / 2 + B₀ + 1) * (2 * b)) :=
            mul_le_mul_of_nonneg_left (by linarith) hAb0.le
        _ = Q * b := by rw [hQ]; ring
    linarith
  refine ⟨τ, b, δ, hτ0, hb0, by linarith, hδ0, lt_min (by norm_num; linarith) (by linarith), hhigh,
    fun ζ n₀ hζ0 hζ1 hn₀ => ⟨hδ0, hδ1, hζ0, hζ1, hb0, by linarith, by dsimp only; linarith,
      by dsimp only; linarith, hτ0, hτ1, hn₀, hK₀, hDS, hCJ, ?_, ?_, ?_, hhigh, ?_⟩⟩ <;> dsimp only
  · have h1 : rowExpWeight_C * δ * (K₀ + 2) * 1 ≤ rowExpWeight_C * δ * (K₀ + 2) * (2 + CJ) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  · linarith
  · linarith
  · linarith

variable {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type}

/-! ### The stop -/

/-- The stopped bundle at a node `i ≥ k₀` gives the stop of §14.2: a failed root search has
`ν = 0`, against `‖ν − m/Y‖ ≤ Δ < 1` of (14.2) [wa:ordinary]. -/
private theorem rx_stop (E 𝔪 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n)
    (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
    (ω : GridSpace (Site l) n Ωs) {i : ℕ} (hi : k 0 ≤ i) (hY : 0 < m.im)
    (t2 : Tier2) (t4 : Tier4) (t6 : Tier6) (t8 : Tier8) (DS j30 j31 : ℝ) (A B : ℝ → ℝ)
    (Δ Cp : ℝ) (hΔ : Δ ≤ 1 / 4) (hCp : t2.Cpass ≤ Cp) (Fam : Set (Site l → ℝ)) (Mo : ℕ)
    (dF : RespData l) (sF : ℝ)
    (h : ProvBundleF t2 t4 t6 t8 ⟨𝔪, 𝔟, m.im, l, DS, j30, j31, A, B, E, m⟩ Δ Fam Mo
      (clData E (1 / 𝔪) m.im (0, 0) (fun _ => m))
      ((clData (l := l) E (1 / 𝔪) m.im (0, 0) (fun _ => m)).β /
        (clData (l := l) E (1 / 𝔪) m.im (0, 0) (fun _ => m)).m)
      m dF sF (stageDataE E 𝔪 𝔟 ρ m g ℰ k ω i) (gridTime g i)) :
    passDiagTests_stop E 𝔪 𝔟 ρ t2.CP t8.C Δ Cp m g ℰ k ω i := by
  obtain ⟨hord, -, -, hP, -⟩ := h
  have hm : (stageDataE E 𝔪 𝔟 ρ m g ℰ k ω i).m = 1 / (1 / 𝔪 * m.im) := by
    unfold stageDataE
    split_ifs <;> rfl
  rw [ordinary_split] at hord
  obtain ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩, -⟩ := hord
  refine ⟨?_, ⟨h1, h2, h3, h4, h5, h6.trans (h7.trans_eq (by rw [hm])), le_of_eq (by rw [hm]),
    h8, h9⟩, fun w hw x => (hP w (by exact_mod_cast hw) x).trans hCp⟩
  cases hr : stageRootE E 𝔪 𝔟 ρ m g ℰ k ω i with
  | some ν => rfl
  | none =>
    exfalso
    obtain ⟨x⟩ : Nonempty (Site l) := inferInstance
    have hν : (stageDataE E 𝔪 𝔟 ρ m g ℰ k ω i).ν x = 0 := by
      unfold stageDataE
      rw [ite_eq_right (not_lt.2 hi), hr]
      simp [baseData]
    have h := (h1 x).trans hΔ
    rw [hν, zero_sub, norm_neg] at h
    have him : (m / (m.im : ℂ)).im = 1 := by rw [Complex.div_ofReal_im, div_self hY.ne']
    have h' := (Complex.abs_im_le_norm _).trans h
    rw [him, abs_one] at h'
    norm_num at h'

/-- The bundle gives the node condition of the row tests: the displacement (14.10)
[wa:displacement] and the row line are lines of the bundle, and `J₀ ≤ B(s)` with the caps from
`30Λ` bounds `J₀` at the last node before `j₀`. -/
private theorem rx_cond {E 𝔪 𝔟 ρ : ℝ} {m : ℂ} {g : GridNodes n}
    {ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ} {k : ℕ → ℕ}
    {ω : GridSpace (Site l) n Ωs} {i : ℕ} (hi : k 0 ≤ i) (hY : 0 < m.im)
    (hk0 : gridTime g (k 0) = dExp * Real.log 𝔟) (hmesh : g.mesh ≤ 1)
    {t2 : Tier2} {t4 : Tier4} {t6 : Tier6} {t8 : Tier8} (h2 : t2.OK) {DS j30 j31 : ℝ} {A B : ℝ → ℝ}
    {Δ θc : ℝ} (hΔ : Δ ≤ 1 / 4) {Fam : Set (Site l → ℝ)} {Mo : ℕ}
    (hj30 : 30 * Real.log 𝔪 ≤ j30)
    (hcap : CapHyp A B (𝔪 / m.im) 𝔟 (dExp * Real.log 𝔟) (Real.log 𝔪) θc (t2.Bs + 1) 2)
    {dF : RespData l}
    (h : ProvBundleF t2 t4 t6 t8 ⟨𝔪, 𝔟, m.im, l, DS, j30, j31, A, B, E, m⟩ Δ Fam Mo
      (clData E (1 / 𝔪) m.im (0, 0) (fun _ => m))
      ((clData (l := l) E (1 / 𝔪) m.im (0, 0) (fun _ => m)).β /
        (clData (l := l) E (1 / 𝔪) m.im (0, 0) (fun _ => m)).m)
      m dF (gridTime g (k (lastJoin k i))) (stageDataE E 𝔪 𝔟 ρ m g ℰ k ω i) (gridTime g i)) :
    rowExpTests_stop ⟨t6.δR, t6.ζm, t6.bS, t6.τ, t4.K₀, t4.n₀, DS, 2 * (t2.Bs + 1)⟩ j30 E 𝔪 𝔟 ρ
      t2.CP t8.C Δ (max 1 t2.Cpass) m g ℰ k ω i := by
  refine ⟨rx_stop E 𝔪 𝔟 ρ m g ℰ k ω hi hY t2 t4 t6 t8 DS j30 j31 A B Δ _ hΔ (le_max_right _ _)
    Fam Mo dF _ h, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, fun hj => ?_⟩
  have h1 := h.1
  rw [ordinary_split] at h1
  have hJ : (stageDataE E 𝔪 𝔟 ρ m g ℰ k ω i).J 0 ≤ B (gridTime g i) := h1.1.2.2.2.2.2.1
  obtain ⟨hh0, hhm⟩ := passDiagPath_time_step g i
  have hs : dExp * Real.log 𝔟 ≤ gridTime g i := by
    rw [← hk0]
    exact stb_time_mono g hi
  have h3 := (hcap.1 _ _ hs (sub_nonneg.1 hh0)).2.2
  have h4 := (hcap.2.2 _ (hj30.trans hj)).1
  have hBs : 0 < t2.Bs := h2.2.2.1
  have h5 : Real.exp ((gridTime g (i + 1) - gridTime g i) / 4) ≤ 2 := by
    refine (Real.exp_le_exp.2 (show _ ≤ Real.log 2 from ?_)).trans_eq (Real.exp_log (by norm_num))
    linarith [Real.log_two_gt_d9]
  dsimp only
  calc (stageDataE E 𝔪 𝔟 ρ m g ℰ k ω i).J 0 ≤ B (gridTime g i) := hJ
    _ ≤ _ := h3
    _ ≤ Real.exp ((gridTime g (i + 1) - gridTime g i) / 4) * (t2.Bs + 1) :=
        mul_le_mul_of_nonneg_left h4 (Real.exp_pos _).le
    _ ≤ 2 * (t2.Bs + 1) := mul_le_mul_of_nonneg_right h5 (by linarith)

/-- The first stage start `j₀` after `30Λ` is at most the start of the stage `J` or at least the
time of every node `q < k_{J+1}`. -/
private theorem rx_first {g : GridNodes n} {k : ℕ → ℕ} (hk : StrictMono k) {N : ℕ} {x : ℝ}
    (hx : x ≤ gridTime g (k N)) {J q : ℕ} (hq : q < k (J + 1)) :
    firstStart g k N x ≤ gridTime g (k J) ∨ gridTime g q ≤ firstStart g k N x := by
  have hfin : ((fun j => gridTime g (k j)) '' {j | j ≤ N ∧ x ≤ gridTime g (k j)}).Finite :=
    ((Set.finite_Iic N).subset (Set.sep_subset (Set.Iic N) _)).image _
  have hne : ((fun j => gridTime g (k j)) '' {j | j ≤ N ∧ x ≤ gridTime g (k j)}).Nonempty :=
    ⟨_, N, ⟨le_rfl, hx⟩, rfl⟩
  obtain ⟨J', -, hJ'⟩ := hne.csInf_mem hfin
  have e : firstStart g k N x = gridTime g (k J') := hJ'.symm
  rw [e]
  rcases Nat.lt_or_ge J J' with h | h
  · exact Or.inr (stb_time_mono g (hq.le.trans (hk.monotone h)))
  · exact Or.inl (stb_time_mono g (hk.monotone h))

/-! ### The unit -/

/-- Proposition 8 [wa:prop], §14.5: over every frame with the record `UnitFrame.OK`, the
exponential row tests hold along a stage. -/
theorem rowExp_holds : FrameGen L3bStmtF' := by
  intro U c₀ C₀ cf Cf cg hc₀ hC₀ _ _ _ hU
  obtain ⟨hBase, hRoot, -, -, hDelta, -⟩ := hU
  intro t2 ht2 Ab hAb t4 ht4 Mo B₀ DS aρ CF Cc h5
  obtain ⟨hB₀, hDS, haρ, -, -⟩ := h5
  have hBs : 0 < t2.Bs := ht2.2.2.1
  obtain ⟨τ, b, δ, hτ0, hb0, hb1, hδ0, h3b, hhigh, hcon⟩ := rowExp_constants (DS := DS)
    (a := 2 * (Ab * (2 * B₀ + 64))) (K₀ := t4.K₀) (CJ := 2 * (t2.Bs + 1)) hAb
    (by linarith : 0 ≤ B₀) hDS.le (by positivity) ht4.2.1 (by linarith)
  refine ⟨τ, b, δ, hτ0, hb0, hb1, hδ0, h3b, hhigh, fun t6 ht6 hτ hb hδ hζ1 hζ2 => ?_⟩
  subst hτ hb hδ
  set q : RowExpTests_Par := ⟨t6.δR, t6.ζm, t6.bS, t6.τ, t4.K₀, t4.n₀, DS, 2 * (t2.Bs + 1)⟩ with hq
  have hqOK : q.OK Ab B₀ (2 * (Ab * (2 * B₀ + 64))) :=
    hcon t6.ζm t4.n₀ ht6.2.2.2.2.2.2.2.1 ht6.2.2.2.2.2.2.2.2.1 ht4.1
  have hτ1 : t6.τ ≤ 1 := hqOK.τ_le.trans (by norm_num)
  obtain ⟨hr1, hr2, hr3, hr4⟩ := rowExpStart_rates ht6 hAb hτ1 hζ1 hζ2
  refine ⟨0, fun L₀ hL₀ Cs jmax _ _ => ⟨1, 1, one_pos, one_pos, fun C ϑ h8 => ?_⟩⟩
  intro t8
  have hL₀pos : 0 < L₀ := ht6.2.2.2.2.1.trans_le hL₀
  have hC : 0 < t8.C := lt_of_lt_of_le one_pos h8.2.2.1
  have hϑ : 0 < t8.ϑ := h8.2.2.2.1
  have hCp : 1 ≤ max 1 t2.Cpass := le_max_left _ _
  obtain ⟨𝔪B, hB⟩ := hBase Ab
  obtain ⟨𝔪R, hR⟩ := hRoot Ab
  obtain ⟨𝔪D, hD⟩ := hDelta t8 hϑ hC (1 / 4) (by norm_num) Ab
  obtain ⟨𝔪S, hS⟩ := rowExpStart_node U hc₀ hBase hRoot hDelta t2 t4 t6 t8 Ab B₀ DS hAb hDS.le ht6
    hC hϑ hr1 hr2 hr3 hr4
  obtain ⟨Ag₀, hprob⟩ := rowExpTests_prob c₀ C₀ Ab B₀ (max 1 t2.Cpass) L₀ hc₀ hC₀ hAb
    (by linarith) hCp hL₀pos q hqOK
  obtain ⟨Ag₁, hpath⟩ := rowExpPath_stage c₀ C₀ Ab B₀ (max 1 t2.Cpass) L₀ aρ hc₀ hC₀ hAb
    (by linarith) hCp haρ q hqOK
  obtain ⟨𝔪₀, h𝔪₀⟩ := eventually_atTop.1 (hprob.and (hpath.and
    ((eventually_ge_atTop 𝔪B).and ((eventually_ge_atTop 𝔪R).and ((eventually_ge_atTop 𝔪D).and
      ((eventually_ge_atTop 𝔪S).and (eventually_ge_atTop (3 : ℝ))))))))
  refine ⟨max (max Ag₀ Ag₁) 0, 𝔪₀, fun 𝔪 𝔟 h𝔪 l _ E m n Ωs _ P _ g N k hfr Fam _ => ?_⟩
  intro ρ s₀ Λ Start
  obtain ⟨hprob𝔪, hpath𝔪, h1, h2, h3, h4, h𝔪3⟩ := h𝔪₀ 𝔪 h𝔪
  set Ag := max (max Ag₀ Ag₁) 0 with hAg
  have hAg0 : Ag₀ ≤ Ag := (le_max_left _ _).trans (le_max_left _ _)
  have hAg1 : Ag₁ ≤ Ag := (le_max_right _ _).trans (le_max_left _ _)
  obtain ⟨h𝔟0, h𝔟2, h𝔪𝔟, -, hl32, hlB, -, hmesh, hdiv⟩ := hB B₀ L₀ Ag 𝔪 𝔟 l E m n g N k h1 hfr
  obtain ⟨hYlo, hYhi, hre⟩ := hR B₀ L₀ Ag 𝔪 𝔟 l E m n g N k h2 hfr
  obtain ⟨-, hΔ⟩ := hD B₀ L₀ Ag 𝔪 𝔟 l E m n g N k h3 hfr
  have hY : 0 < m.im := hc₀.trans_le hYlo
  have hk : StrictMono k := hdiv.1
  have h𝔪0 : 0 < 𝔪 := by linarith
  have hΛ0 : 0 ≤ Real.log 𝔪 := Real.log_nonneg (by linarith)
  have hV1 : (1 : ℝ) ≤ (l : ℝ) ^ 2 :=
    one_le_pow₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne l))
  have hmesh1 : g.mesh ≤ 1 :=
    hmesh.trans (Real.rpow_le_one_of_one_le_of_nonpos hV1 (neg_nonpos.2 (le_max_right _ _)))
  have htN : 30 * Real.log 𝔪 ≤ gridTime g (k N) := by
    rw [hdiv.2.2.2.1]
    linarith
  set j₀ := firstStart g k N (30 * Real.log 𝔪) with hj₀
  refine ⟨rowExpTests_set q j₀ E 𝔪 𝔟 ρ t2.CP t8.C (U.delta t8 𝔟 m.im) (max 1 t2.Cpass) m g k
    (((l : ℝ) ^ 2) ^ (-(4 : ℝ))), ?_, ?_⟩
  · exact hprob𝔪 𝔟 h𝔟0 h𝔟2 h𝔪𝔟 l hl32 hlB m hYlo hYhi hre n Ωs P g j₀ E aρ t2.CP t8.C
      (U.delta t8 𝔟 m.im) Cc Ag N k hAg0 hmesh hdiv haρ hΔ
  intro ℰ hℰ A B hcap c d₀ c₀' ω j hj hω hT hJn
  have hs : ∀ j ω, (ℰ j ω).IsSymm := hℰ.1.1
  -- the start of every stage
  have hstart : ∀ J ≤ j + 1,
      ProvBundleF t2 t4 t6 t8 c (U.delta t8 𝔟 m.im) (↑Fam) Mo d₀ c₀' m
        (stageDataE E 𝔪 𝔟 ρ m g ℰ k ω (k (lastJoin k (k J - 1))))
        (gridTime g (k (lastJoin k (k J - 1)))) (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω J)
        (gridTime g (k J)) → _ := fun J hJ hprov =>
    hS 𝔪 𝔟 h4 l E m n Ωs g N k L₀ Ag hL₀ hfr (↑Fam) Mo ρ Cc ℰ hℰ A B _ _ hcap d₀ c₀' ω J
      (by omega) (hJn J hJ) hprov
  -- the state after the step from a node `q` of the stage `J` under the stop
  have key : ∀ J ≤ j, ∀ q', k J ≤ q' → q' < k (J + 1) →
      (∀ i', k 0 ≤ i' → i' ≤ q' →
        ProvBundleF t2 t4 t6 t8 c (U.delta t8 𝔟 m.im) (↑Fam) Mo d₀ c₀' m
          (stageDataE E 𝔪 𝔟 ρ m g ℰ k ω (k (lastJoin k i'))) (gridTime g (k (lastJoin k i')))
          (stageDataE E 𝔪 𝔟 ρ m g ℰ k ω i') (gridTime g i')) →
      ProvBundleF t2 t4 t6 t8 c (U.delta t8 𝔟 m.im) (↑Fam) Mo d₀ c₀' m
        (stageDataE E 𝔪 𝔟 ρ m g ℰ k ω (k (lastJoin k (k J - 1))))
        (gridTime g (k (lastJoin k (k J - 1)))) (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω J)
        (gridTime g (k J)) →
      ∃ S' : RespData l,
        RowLine S' 𝔪 l DS (capLen 𝔟 (dExp * Real.log 𝔟) (gridTime g (q' + 1))) t6.δR
          (zetaRamp t6.ζm (gridTime g (k J)) (gridTime g (q' + 1))) t6.bS t6.τ j₀
          (gridTime g (q' + 1)) 1 ∧
        (q' + 1 < k (J + 1) → stageDataE E 𝔪 𝔟 ρ m g ℰ k ω (q' + 1) = S') ∧
        (q' + 1 = k (J + 1) → stagePreE E 𝔪 𝔟 ρ m g ℰ k ω (J + 1) = S') := by
    intro J hJ q' hJq hqJ hprov hpre
    obtain ⟨g1, g2⟩ := hstart J (by omega) hpre
    have hk0J : k 0 ≤ k J := hk.monotone (Nat.zero_le J)
    obtain ⟨ν, ν', hν, hstep, hline⟩ := hpath𝔪 𝔟 h𝔟0 h𝔟2 h𝔪𝔟 l hl32 hlB m hYlo hYhi hre n Ωs g j₀
      E t2.CP t8.C (U.delta t8 𝔟 m.im) Ag ℰ k N hdiv hs hΔ hAg1 hmesh ω J q' (by omega) hJq hqJ
      (fun i' h1' h2' => rx_cond (hk0J.trans h1') hY hdiv.2.2.1 hmesh1 ht2 hΔ
        (rowExpStart_firstStart g k N htN) hcap (hprov i' (hk0J.trans h1') h2'))
      (hT J hJ) (rx_first hk htN hqJ) g1 (by
        have e : zetaRamp q.ζm (gridTime g (k J)) (gridTime g (k J)) = t6.ζm :=
          rowExpStart_ramp_self ht6.2.2.2.2.2.2.2.2.1 _
        unfold rowExpPath_high
        rw [e]
        exact g2)
    have hnext := passDiagPath_next E 𝔪 𝔟 ρ m g ℰ k hk ω hJq hqJ hν hstep
    exact ⟨_, hline, hnext.1, hnext.2⟩
  refine ⟨fun i hi0 hij hprov hpre => ?_, fun j' hj'1 hj'j hprov hpre => ?_⟩
  · obtain ⟨J, hJi, hiJ⟩ := passDiagCompare_stageIdx k hk hi0
    have hlj : lastJoin k i = J := rowExpStart_lastJoin hk hJi hiJ
    have hJj : J ≤ j + 1 := hk.le_iff_le.1 (hJi.trans hij)
    change RowLine (stageDataE E 𝔪 𝔟 ρ m g ℰ k ω i) 𝔪 l DS
      (capLen 𝔟 (dExp * Real.log 𝔟) (gridTime g i)) t6.δR
      (zetaRamp t6.ζm (gridTime g (k (lastJoin k i))) (gridTime g i)) t6.bS t6.τ j₀
      (gridTime g i) 1
    rw [hlj]
    rcases eq_or_lt_of_le hJi with h0 | h0
    · rw [← h0]
      exact rowExpStart_mono h𝔪0.le (by norm_num) (hstart J hJj (hpre J hJi)).1
    obtain ⟨q', rfl⟩ : ∃ q', i = q' + 1 := ⟨i - 1, by omega⟩
    have hJ' : J ≤ j := by
      have := hk.lt_iff_lt.1 (h0.trans_le hij)
      omega
    obtain ⟨S', hline, hin, -⟩ := key J hJ' q' (by omega) (by omega)
      (fun i' h1' h2' => hprov i' h1' (by omega)) (hpre J hJi)
    rw [hin hiJ]
    exact hline
  · obtain ⟨J, rfl⟩ : ∃ J, j' = J + 1 := ⟨j' - 1, by omega⟩
    have hkJ : k J < k (J + 1) := hk (Nat.lt_succ_self J)
    have hlj : lastJoin k (k (J + 1) - 1) = J := rowExpStart_lastJoin hk (by omega) (by omega)
    have e : k (J + 1) - 1 + 1 = k (J + 1) := by omega
    obtain ⟨S', hline, -, hjoin⟩ := key J (by omega) (k (J + 1) - 1) (by omega) (by omega)
      (fun i' h1' h2' => hprov i' h1' (by omega)) (hpre J (Nat.lt_succ_self J))
    change RowLine (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω (J + 1)) 𝔪 l DS
      (capLen 𝔟 (dExp * Real.log 𝔟) (gridTime g (k (J + 1)))) t6.δR
      (zetaRamp t6.ζm (gridTime g (k (lastJoin k (k (J + 1) - 1)))) (gridTime g (k (J + 1))))
      t6.bS t6.τ j₀ (gridTime g (k (J + 1))) 1
    rw [hlj, hjoin e]
    rw [e] at hline
    exact hline

end Anderson2D.Stage
