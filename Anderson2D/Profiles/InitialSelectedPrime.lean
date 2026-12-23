module

public import Anderson2D.Profiles.InitialSelected

/-!
# η-level initial bound for selected centres, (42.20), with `n₀` before the law

The statement of `initial_selected` with the copy-count threshold fixed before the cell choice.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Complex ComplexConjugate Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace Anderson2D.Variation

open Anderson2D.Transmission Anderson2D.Sampling Anderson2D.Boundary Anderson2D.Clock
open Anderson2D.Grid Anderson2D.Transmission.Resonant

/-- `initial_selected` with the copy-count threshold `n₀` fixed before the cell choice `cc'`; the
premises that read the law are taken at `e.withCell cc'`. -/
theorem initial_selected' {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) (C₀ : ℝ) (hC₀ : 0 < C₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ (e : Experiment), e.χ = χ → 0 < e.M →
    ∀ T κc q ε : ℝ, 2 < T → 0 < q → 0 < e.τ →
      e.τ ≤ Real.exp (-(2 * T)) →
    ∀ (m : ℕ) (L : ℝ), (2 : ℝ) ^ m ≤ L → L ≤ e.N → ∀ g : ℝ × ℝ → ℝ, TorusDensity e.N C₀ L g →
    ∀ (l₀ : ℕ), 0 < l₀ → (l₀ : ℝ) ≤ 2 ^ m → ∀ Cbox K : ℝ, 0 < Cbox → 0 < K →
    ∀ η : ℝ, 0 < η → ∃ n₀ : ℕ, ∀ cc' : CellChoice (cellSide e.M),
      (e.withCell cc').law Set.univ ≤ 1 →
      (∀ ncp, 0 < ncp → IncidentHyp ((e.withCell cc').withNcp ncp) κc q ε T) →
      ∀ ncp, n₀ ≤ ncp →
      let e' := (e.withCell cc').withNcp ncp
      ∃ hν : IsProbabilityMeasure e'.shift, ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ (ng : ℕ) (gr : GridNodes ng),
      GridFits gr h₀ T → ∀ (𝒜 : ℝ × ℝ → Set (e'.GridΩ ng)),
      MeasurableSet {p : (ℝ × ℝ) × e'.GridΩ ng | p.2 ∈ 𝒜 p.1} → ∀ (jt : ℕ), jt ≤ ng →
      let gQ := fun (y : ℝ × ℝ) (ω : e'.GridΩ ng) => ∫ x in torusBox e'.N, g (y - x) *
        testQ (scatW (e'.nodeS ω jt)) m x
      let gZ := fun (k : ℕ) (y : ℝ × ℝ) (ω : e'.GridΩ ng) => ∫ x in torusBox e'.N, g (y - x) *
        testZ (scatW (e'.nodeS ω k)) Finset.univ m x
      let pA := e'.cAvg hν gr 𝒜 fun _ _ => 1
      let δbox := ((e'.N : ℝ) ^ 2)⁻¹ * ∑ z : Site e'.N, ∫ w,
        max (boxAvg e'.N l₀ (siteEnergy (e'.initial w)) z - Cbox * K) 0 ∂e'.law
      let 𝔣 := e'.fsup T
      e'.cAvg hν gr 𝒜 gQ + 2 * e'.cInt hν gr 𝒜 gZ jt ≤
        C * Cbox * K * pA + C * δbox + C * (ε + Real.exp (-T)) * T * 𝔣 +
          C * (2 ^ m / L) * Real.sqrt ((1 + Real.log (L / 2 ^ m)) * T * 𝔣) + η := by
  obtain ⟨c₀, Cd, hc₀, hCd, hdr⟩ := is_drift hχ
  obtain ⟨Ca, hCa, hang⟩ := sphere_angular_cost' hχ
  obtain ⟨Cm, hCm, htm⟩ := test_martingale' hχ C₀ hC₀
  refine ⟨289 * 289 + Cd * Ca + Cm, by positivity, ?_⟩
  intro e heχ hM T κc q ε hT hq hτ0 hτT m L hmL hLN g hg l₀ hl₀ hl₀m Cbox K hCbox hK
    η hη
  have hτ1 : e.τ < 1 := by
    have : Real.exp (-(2 * T)) < 1 := Real.exp_lt_one_iff.2 (by linarith)
    linarith
  have hm : (2 : ℝ) ^ m ≤ e.N := hmL.trans hLN
  have hT0 : 0 < T := by linarith
  have hηd : 0 < η / (6 * Cd) := by positivity
  obtain ⟨nA, hnA⟩ := hang e heχ T κc q ε hT hτ0 hτT m hm (η / (6 * Cd)) hηd
  obtain ⟨nM, hnM⟩ := htm e heχ T hT0 hτ0 hτ1 m L hmL hLN g hg (η / 3) (by positivity)
  refine ⟨max (max nA nM) (⌈32 / e.τ⌉₊ + ⌈1 / (c₀ * (shiftCut e.M / markProb e.M))⌉₊ + 1),
    fun cc' hmass hinc ncp hncp => ?_⟩
  intro e'
  have hnA' : nA ≤ ncp := ((le_max_left _ _).trans (le_max_left _ _)).trans hncp
  have hnM' : nM ≤ ncp := ((le_max_right _ _).trans (le_max_left _ _)).trans hncp
  have hnP : ⌈32 / e.τ⌉₊ + ⌈1 / (c₀ * (shiftCut e.M / markProb e.M))⌉₊ + 1 ≤ ncp :=
    (le_max_right _ _).trans hncp
  have hncp0 : 0 < ncp := by omega
  have hp : 1 ≤ (ncp : ℝ) * e.τ := by
    have h1 : 32 / e.τ ≤ ncp :=
      (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈32 / e.τ⌉₊ ≤ ncp))
    rw [div_le_iff₀ hτ0] at h1
    linarith
  have hang' := hnA cc' hmass hinc ncp hnA'
  obtain ⟨hν, h₀M, hh₀M, hMart⟩ := hnM cc' hmass ncp hnM'
  haveI hνI : IsProbabilityMeasure e'.shift := hν
  haveI : IsFiniteMeasure e'.law := ⟨lt_of_le_of_lt hmass ENNReal.one_lt_top⟩
  have hfc := is_f_cont e' hτ0 hτ1 hncp0 hp hm
  obtain ⟨h₀R, hh₀R, hRiem⟩ := is_riemann hfc hT0
    (fun s hs => is_f_nonneg e' hτ0 hτ1 hncp0 hp hm hs.1) hηd
  refine ⟨hν, min h₀M h₀R, lt_min hh₀M hh₀R, ?_⟩
  intro ng gr hfit 𝒜 hS jt hjt
  intro gQ gZ pA δbox 𝔣
  have hfitM : GridFits gr h₀M T := ⟨fun k hk => (hfit.1 k hk).trans (min_le_left _ _), hfit.2⟩
  have hfitR : GridFits gr h₀R T := ⟨fun k hk => (hfit.1 k hk).trans (min_le_right _ _), hfit.2⟩
  have hl1 : 1 ≤ l₀ := hl₀
  have hlN : l₀ ≤ e'.N := by
    have : (l₀ : ℝ) ≤ e.N := hl₀m.trans hm
    exact_mod_cast this
  have hc : 0 ≤ Cbox * K := by positivity
  have hcore : e'.cAvg hν gr 𝒜 gQ + 2 * e'.cInt hν gr 𝒜 gZ jt ≤
      289 * 289 * (Cbox * K) * pA + 289 * δbox + Cd * (∑ k ∈ Finset.range jt, clockStep gr k *
        e'.mean (fun w A y => cNorm1 e'.N (testE (scatW (e'.state w A y)) (initial_eta e' w A y) m))
          (clockTime gr k)) +
      e'.cAvg hν gr (fun _ => Set.univ) (fun y ω => |e'.gridMart gr (fun _ ω A y' =>
        testAt e'.N m g y fun X => ∑ a, cRowE
          (copyMatrix e'.τ (e'.closed A) (e'.state ω.1 A y'))
          (fun c' : CopyIdx (Site e'.N) e'.ncp => X c'.1) a) jt ω|) :=
    is_core e' gr hg hτ0 hτ1 hncp0 hp hm hl1 hlN hl₀m hc hCd.le
      (fun hmk A y x => hdr e' heχ hM hτ0 hτ1 hnP hmk m hm A y x) hS jt
  have hriem := hRiem gr hfitR jt hjt
  have hfs := is_angular_fsup e' hT0 hτ0 hτ1 (hinc ncp hncp0) hCa.le
  obtain ⟨hm1, -, -⟩ := hMart ng gr hfitM 0 le_rfl (fun _ => 0) jt hjt
  have hη6 : Cd * (η / (6 * Cd)) = η / 6 := by field_simp
  have hpA : 0 ≤ pA :=
    mul_nonneg (by positivity) (setIntegral_nonneg (is_tm_box_meas _) fun y _ =>
      integral_nonneg fun ω => Set.indicator_nonneg (fun _ _ => zero_le_one) ω)
  have hδ : 0 ≤ δbox :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun z _ =>
      integral_nonneg fun w => le_max_right _ _)
  have hLpos : 0 < L := lt_of_lt_of_le (by positivity) hmL
  have hX4 : 0 ≤ (2 ^ m / L) * Real.sqrt ((1 + Real.log (L / 2 ^ m)) * T * 𝔣) := by positivity
  have hang2 : (∫ s in (0 : ℝ)..T, e'.mean (fun w A y =>
      cNorm1 e'.N (testE (scatW (e'.state w A y)) (initial_eta e' w A y) m)) s) ≤
      Ca * (ε + Real.exp (-T)) * ((e'.N : ℝ) ^ 2)⁻¹ * (∫ s in (0 : ℝ)..T,
        e'.mean (fun w A y => transEnergy (e'.state w A y)) s) + η / (6 * Cd) := hang'
  have hriem' : ∑ k ∈ Finset.range jt, clockStep gr k * e'.mean (fun w A y =>
      cNorm1 e'.N (testE (scatW (e'.state w A y)) (initial_eta e' w A y) m)) (clockTime gr k) ≤
      (∫ s in (0 : ℝ)..T, e'.mean (fun w A y =>
        cNorm1 e'.N (testE (scatW (e'.state w A y)) (initial_eta e' w A y) m)) s) + η / (6 * Cd) :=
    hriem
  have hCd0 := hCd.le
  have hF : Cd * ∑ k ∈ Finset.range jt, clockStep gr k * e'.mean (fun w A y =>
      cNorm1 e'.N (testE (scatW (e'.state w A y)) (initial_eta e' w A y) m)) (clockTime gr k) ≤
      Cd * (Ca * (ε + Real.exp (-T)) * T * 𝔣) + η / 6 + η / 6 := by
    have h1 : ∑ k ∈ Finset.range jt, clockStep gr k * e'.mean (fun w A y =>
        cNorm1 e'.N (testE (scatW (e'.state w A y)) (initial_eta e' w A y) m)) (clockTime gr k) ≤
        Ca * (ε + Real.exp (-T)) * T * 𝔣 + η / (6 * Cd) + η / (6 * Cd) := by
      linarith [hfs.2]
    calc _ ≤ Cd * (Ca * (ε + Real.exp (-T)) * T * 𝔣 + η / (6 * Cd) + η / (6 * Cd)) :=
          mul_le_mul_of_nonneg_left h1 hCd0
      _ = Cd * (Ca * (ε + Real.exp (-T)) * T * 𝔣) + η / 6 + η / 6 := by
          rw [mul_add, mul_add, hη6]
  have hat : 0 ≤ (ε + Real.exp (-T)) * T * 𝔣 := hfs.1
  have h1 : 0 ≤ (Cd * Ca + Cm) * (Cbox * K * pA) := by positivity
  have h2 : 0 ≤ (289 * 289 - 289 + Cd * Ca + Cm) * δbox :=
    mul_nonneg (by nlinarith [mul_pos hCd hCa]) hδ
  have h3 : 0 ≤ (289 * 289 + Cm) * ((ε + Real.exp (-T)) * T * 𝔣) := by positivity
  have h4 : 0 ≤ (289 * 289 + Cd * Ca) * ((2 ^ m / L) * Real.sqrt ((1 + Real.log (L / 2 ^ m)) * T * 𝔣)) := by positivity
  have hmm : e'.cAvg hν gr (fun _ => Set.univ) (fun y ω => |e'.gridMart gr (fun _ ω A y' =>
        testAt e'.N m g y fun X => ∑ a, cRowE
          (copyMatrix e'.τ (e'.closed A) (e'.state ω.1 A y'))
          (fun c' : CopyIdx (Site e'.N) e'.ncp => X c'.1) a) jt ω|) ≤
      Cm * (2 ^ m / L) * Real.sqrt ((1 + Real.log (L / 2 ^ m)) * T * 𝔣) + η / 3 := hm1
  nlinarith [hcore, hF, hmm, h1, h2, h3, h4, hη]

end Anderson2D.Variation
