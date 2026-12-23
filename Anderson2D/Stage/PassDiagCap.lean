module

public import Anderson2D.Stage.CentralFrame
public import Anderson2D.Stage.PassDiagCompare

/-!
# The passive diagonals with the start constant below the bound

The step unit of §14.2 of Proposition 8 [wa:prop] with the relation `C_a ≤ C_pass`, which the state
before the first join needs.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Warm Anderson2D.CommonJump

noncomputable section

namespace Anderson2D.Stage

open Filter

/-- `𝔟^{−s} ≤ ε` for large `𝔪` when `𝔪 ≤ 𝔟^{A_b}`. -/
private theorem passDiagCap_small (Ab s ε : ℝ) (hAb : 0 < Ab) (hs : 0 < s) (hε : 0 < ε) :
    ∀ᶠ 𝔪 : ℝ in atTop, ∀ 𝔟 : ℝ, 0 < 𝔟 → 𝔪 ≤ 𝔟 ^ Ab → 𝔟 ^ (-s) ≤ ε := by
  filter_upwards [eventually_ge_atTop ((ε⁻¹ ^ (1 / s)) ^ Ab)] with 𝔪 h𝔪 𝔟 h𝔟 h𝔪𝔟
  have h0 : 0 ≤ ε⁻¹ ^ (1 / s) := Real.rpow_nonneg (inv_nonneg.2 hε.le) _
  have h1 : ε⁻¹ ^ (1 / s) ≤ 𝔟 := (Real.rpow_le_rpow_iff h0 h𝔟.le hAb).1 (h𝔪.trans h𝔪𝔟)
  have h2 := Real.rpow_le_rpow h0 h1 hs.le
  rw [← Real.rpow_mul (inv_nonneg.2 hε.le), one_div_mul_cancel hs.ne', Real.rpow_one] at h2
  rw [Real.rpow_neg h𝔟.le]
  exact (inv_anti₀ (inv_pos.2 hε) h2).trans_eq (inv_inv ε)

variable {l : ℕ} [NeZero l]

/-- The passive diagonals through a join: `p ≤ B` before and `JumpPassive` with rate `ξ` give
`p ≤ C` after, once `(1 + ξ)B + ξ ≤ C` ((15.4) [co:passive]). -/
private theorem passDiagCap_join {d d' : RespData l} {ξ A B C : ℝ} (h : JumpPassive d d' ξ A)
    (hξ : 0 ≤ ξ) (hB : PassiveDiagLine d B) (hC : (1 + ξ) * B + ξ ≤ C) :
    PassiveDiagLine d' C := by
  intro w hw x
  have h1 := (le_abs_self _).trans ((h w hw).1 x)
  have h2 := hB w hw x
  have h3 : w ^ (-(0.015 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hw (by norm_num)
  have h4 := mul_le_mul_of_nonneg_left (add_le_add h2 h3) hξ
  linarith

variable {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The stopped bundle at a node `i ≥ k₀` gives the node condition of the tests: a failed root
search has `ν = 0`, against `‖ν − m/Y‖ ≤ Δ < 1` of (14.2) [wa:ordinary]. -/
private theorem passDiagCap_stop (E 𝔪 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n)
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

/-- L2-a, the passive diagonals of §14.2 over a frame: for every start constant `C_a` there is
`C_pass ≥ C_a` such that on the stopped bundle `p_{ω,x} ≤ C_pass` at every width, node and incoming
join state. -/
def L2aStmtF' (U : UnitFrame) : Prop :=
  ∀ Ca : ℝ, 0 < Ca → ∃ Cpass : ℝ, Ca ≤ Cpass ∧ ∀ t2 : Tier2, t2.OK → t2.Ca = Ca →
    t2.Cpass = Cpass →
  ∀ Ab : ℝ, 1 ≤ Ab → ∀ t4 : Tier4, t4.OK →
  ∀ (Mo : ℕ) (B₀ DS aρ CF Cc : ℝ), Step5 B₀ DS aρ CF Cc → ∀ t6 : Tier6, t6.OK →
  UnitTailF U Ab B₀ DS aρ CF Cc Mo t2 t4 t6
    (fun _ _ _ t2 _ _ _ _ _ _ _ _ d _ => PassiveDiagLine d t2.Cpass)
    (fun _ _ _ t2 _ _ _ _ _ _ _ _ d _ => PassiveDiagLine d t2.Cpass)

/-- Proposition 8 [wa:prop], §14.2: over every frame with the record `UnitFrame.OK`, the passive
diagonals are bounded along a stage by a constant `C_pass ≥ C_a`. -/
theorem passDiag_holds' : FrameGen L2aStmtF' := by
  intro U c₀ C₀ cf Cf cg hc₀ hC₀ _ _ _ hU
  obtain ⟨hBase, hRoot, -, -, hDelta, hPass⟩ := hU
  intro Ca hCa
  have hcap : Ca ≤ 440 * (Ca + 3) := by linarith
  refine ⟨440 * (Ca + 3), hcap,
    fun t2 ht2 htCa htCp Ab hAb t4 _ Mo B₀ DS aρ CF Cc h5 t6 ht6 => ?_⟩
  obtain ⟨hB₀, hDS, haρ, -, -⟩ := h5
  refine ⟨0, fun L₀ hL₀ Cs jmax _ _ => ⟨1, 1, one_pos, one_pos, fun C ϑ h8 => ?_⟩⟩
  intro t8
  have hL₀pos : 0 < L₀ := ht6.2.2.2.2.1.trans_le hL₀
  have hC : 0 < t8.C := lt_of_lt_of_le one_pos h8.2.2.1
  have hϑ : 0 < t8.ϑ := h8.2.2.2.1
  obtain ⟨𝔪B, hB⟩ := hBase Ab
  obtain ⟨𝔪R, hR⟩ := hRoot Ab
  obtain ⟨𝔪D, hD⟩ := hDelta t8 hϑ hC (1 / 4) (by norm_num) Ab
  obtain ⟨𝔪P, hPs⟩ := hPass Ab
  obtain ⟨Ag₀, hprob⟩ := passDiagProb_prob c₀ C₀ Ab B₀ DS (440 * (Ca + 3)) L₀ hc₀ hC₀ hAb
    (by linarith) hDS.le (by linarith) hL₀pos
  obtain ⟨Ag₁, hinc⟩ := passDiagCompare_inc c₀ C₀ Ab B₀ Ca L₀ aρ hc₀ hC₀ hAb (by linarith) hCa
    hL₀pos haρ
  have hsmall := passDiagCap_small Ab bjExp (1 / (2 * (Ca + 3))) (by linarith) (by norm_num [bjExp])
    (by positivity)
  obtain ⟨𝔪₀, h𝔪₀⟩ := eventually_atTop.1 (hprob.and (hinc.and (hsmall.and
    ((eventually_ge_atTop 𝔪B).and ((eventually_ge_atTop 𝔪R).and ((eventually_ge_atTop 𝔪D).and
      (eventually_ge_atTop 𝔪P)))))))
  refine ⟨max Ag₀ Ag₁, 𝔪₀, fun 𝔪 𝔟 h𝔪 l _ E m n Ωs _ P _ g N k hfr Fam _ => ?_⟩
  intro ρ s₀ Λ Start
  obtain ⟨hprob𝔪, hinc𝔪, hsmall𝔪, h1, h2, h3, h4⟩ := h𝔪₀ 𝔪 h𝔪
  obtain ⟨h𝔟0, h𝔟2, h𝔪𝔟, -, hl32, hlB, -, hmesh, hdiv⟩ :=
    hB B₀ L₀ (max Ag₀ Ag₁) 𝔪 𝔟 l E m n g N k h1 hfr
  obtain ⟨hYlo, hYhi, hre⟩ := hR B₀ L₀ (max Ag₀ Ag₁) 𝔪 𝔟 l E m n g N k h2 hfr
  obtain ⟨-, hΔ⟩ := hD B₀ L₀ (max Ag₀ Ag₁) 𝔪 𝔟 l E m n g N k h3 hfr
  have hY : 0 < m.im := hc₀.trans_le hYlo
  have hk : StrictMono k := hdiv.1
  refine ⟨fun ℰ j => {ω | StageTestOKE E 𝔪 𝔟 ρ m g ℰ k
      (passDiagTests_stop E 𝔪 𝔟 ρ t2.CP t8.C (U.delta t8 𝔟 m.im) (440 * (Ca + 3)) m g ℰ k)
      (passDiagTests_list l (passDiagTests_low 𝔪)) (passDiagTests_list l (passDiagTests_low 𝔪))
      (𝔟 ^ (-(dExp / 1000))) (((l : ℝ) ^ 2) ^ (-(4 : ℝ))) ω j}, ?_, ?_⟩
  · exact hprob𝔪 𝔟 h𝔟0 h𝔟2 h𝔪𝔟 l hl32 hlB m hYlo hYhi hre n Ωs P g E aρ t2.CP t8.C
      (U.delta t8 𝔟 m.im) Cc (max Ag₀ Ag₁) N k (le_max_left _ _) hmesh hdiv haρ hΔ
  intro ℰ hℰ A B _ c d₀ c₀' ω j hj hω hT hJn
  have hs : ∀ j ω, (ℰ j ω).IsSymm := hℰ.1.1
  set ξ : ℝ := 𝔟 ^ (-bjExp) with hξdef
  have hξ0 : 0 ≤ ξ := Real.rpow_nonneg h𝔟0.le _
  have hξ1 : ξ * (440 * (Ca + 3)) ≤ 220 := by
    have := mul_le_mul_of_nonneg_right (hsmall𝔪 𝔟 h𝔟0 h𝔪𝔟)
      (show 0 ≤ 440 * (Ca + 3) by linarith)
    refine this.trans (le_of_eq ?_)
    have : Ca + 3 ≠ 0 := by linarith
    field_simp
    ring
  have hstart : PassiveDiagLine (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω 0) Ca := by
    rw [← htCa]
    exact hPs B₀ DS aρ CF t2 t6 t8 L₀ (max Ag₀ Ag₁) 𝔪 𝔟 l E m n Ωs g N k _ ht2 h4 hfr ω hω ℰ
  have hjumps : ∀ J ≤ j + 1, JumpPassive (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω J)
      (stageDataE E 𝔪 𝔟 ρ m g ℰ k ω (k J)) ξ (A (gridTime g (k J))) :=
    fun J hJ => (hJn J hJ).2.2.1
  have hstop : ∀ i, k 0 ≤ i → ∀ dF sF,
      ProvBundleF t2 t4 t6 t8 c (U.delta t8 𝔟 m.im) (↑Fam) Mo d₀ c₀' m dF sF
        (stageDataE E 𝔪 𝔟 ρ m g ℰ k ω i) (gridTime g i) →
      passDiagTests_stop E 𝔪 𝔟 ρ t2.CP t8.C (U.delta t8 𝔟 m.im) (440 * (Ca + 3)) m g ℰ k ω i :=
    fun i hi dF sF h => passDiagCap_stop E 𝔪 𝔟 ρ m g ℰ k ω hi hY t2 t4 t6 t8 DS _ _ A B _ _ hΔ
      htCp.le _ Mo dF sF h
  -- the state after the step from a node `q` under the stop
  have key : ∀ q, k 0 ≤ q → q < k (j + 1) →
      (∀ i', k 0 ≤ i' → i' ≤ q → passDiagTests_stop E 𝔪 𝔟 ρ t2.CP t8.C (U.delta t8 𝔟 m.im)
        (440 * (Ca + 3)) m g ℰ k ω i') →
      ∃ J, J ≤ j ∧ k J ≤ q ∧ q < k (J + 1) ∧ ∃ S' : RespData l,
        PassiveDiagLine S' (440 * (Ca + 2.11)) ∧
        (q + 1 < k (J + 1) → stageDataE E 𝔪 𝔟 ρ m g ℰ k ω (q + 1) = S') ∧
        (q + 1 = k (J + 1) → stagePreE E 𝔪 𝔟 ρ m g ℰ k ω (J + 1) = S') := by
    intro q hq0 hqj hq
    obtain ⟨J, hJq, hqJ⟩ := passDiagCompare_stageIdx k hk hq0
    have hJj : J ≤ j := by
      have := hk.lt_iff_lt.1 (hJq.trans_lt hqj)
      omega
    obtain ⟨ν, ν', hν, hstep, -, hline⟩ := hinc𝔪 𝔟 h𝔟0 h𝔟2 h𝔪𝔟 l hl32 hlB m hYlo hYhi hre n
      Ωs g E t2.CP t8.C (U.delta t8 𝔟 m.im) (max Ag₀ Ag₁) ℰ k N hdiv hs hΔ (le_max_right _ _)
      hmesh ω j hj (fun J' hJ' => hT J' hJ') (fun J' hJ' => ⟨_, hjumps J' (by omega)⟩) hstart
      q J hJq hqJ hqj hq
    have hnext := passDiagPath_next E 𝔪 𝔟 ρ m g ℰ k hk ω hJq hqJ hν hstep
    exact ⟨J, hJj, hJq, hqJ, _, hline, hnext.1, hnext.2⟩
  have hfin : 440 * (Ca + 2.11) ≤ t2.Cpass := by
    rw [htCp]
    linarith
  have hafter : (1 + ξ) * (440 * (Ca + 2.11)) + ξ ≤ t2.Cpass := by
    rw [htCp]
    have h := mul_le_mul_of_nonneg_left
      (show 440 * (Ca + 2.11) + 1 ≤ 440 * (Ca + 3) by linarith) hξ0
    linarith
  have hfirst : (1 + ξ) * Ca + ξ ≤ t2.Cpass := by
    rw [htCp]
    have h := mul_le_mul_of_nonneg_left (show Ca + 1 ≤ 440 * (Ca + 3) by linarith) hξ0
    linarith
  refine ⟨fun i hi0 hij hprov _ => ?_, fun j' hj'1 hj'j hprov _ => ?_⟩
  · change PassiveDiagLine (stageDataE E 𝔪 𝔟 ρ m g ℰ k ω i) t2.Cpass
    rcases eq_or_lt_of_le hi0 with h0 | h0
    · rw [← h0]
      exact passDiagCap_join (hjumps 0 (Nat.zero_le _)) hξ0 hstart hfirst
    obtain ⟨q, rfl⟩ : ∃ q, i = q + 1 := ⟨i - 1, by omega⟩
    obtain ⟨J, hJj, -, hqJ, S', hline, hin, hjoin⟩ := key q (by omega) (by omega)
      fun i' hi' hi'q => hstop i' hi' _ _ (hprov i' hi' (by omega))
    rcases Nat.lt_or_ge (q + 1) (k (J + 1)) with h | h
    · rw [hin h]
      exact fun w hw x => (hline w hw x).trans hfin
    · have e : q + 1 = k (J + 1) := by omega
      have h' := hjumps (J + 1) (by omega)
      rw [hjoin e, ← e] at h'
      exact passDiagCap_join h' hξ0 hline hafter
  · change PassiveDiagLine (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω j') t2.Cpass
    have hkj' : k 0 < k j' := hk (by omega)
    have hkle : k j' ≤ k (j + 1) := hk.monotone hj'j
    obtain ⟨J, -, hJq, hqJ, S', hline, -, hjoin⟩ := key (k j' - 1) (by omega) (by omega)
      fun i' hi' hi'q => hstop i' hi' _ _ (hprov i' hi' (by omega))
    have e : J + 1 = j' := by
      have h1 := hk.lt_iff_lt.1 (show k J < k j' by omega)
      have h2 := hk.le_iff_le.1 (show k j' ≤ k (J + 1) by omega)
      omega
    have h := hjoin (by rw [e]; omega)
    rw [e] at h
    rw [h]
    exact fun w hw x => (hline w hw x).trans hfin

end Anderson2D.Stage
