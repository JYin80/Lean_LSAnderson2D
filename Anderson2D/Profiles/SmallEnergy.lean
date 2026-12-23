module

public import Anderson2D.Profiles.Halving
public import Anderson2D.Profiles.PadBound
public import Anderson2D.Profiles.ReverseBound
public import Anderson2D.Profiles.StageAssembly
public import Anderson2D.Profiles.Retained
public import Anderson2D.Native.TerminalHG
public import Anderson2D.Comparison.MaskLaw
public import Anderson2D.Comparison.Pass
public import Anderson2D.Comparison.SplitCell

/-!
# The small energy at the physical family

The halving, pad and reverse bounds give the small terminal energy for any family with the inputs
of §45; at the physical family of Proposition 27 [ph:small] these inputs hold, which gives
(41.1) [ph:terminal].
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Complex Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace Anderson2D.Variation

open Anderson2D.Transmission Anderson2D.Sampling Anderson2D.Boundary Anderson2D.Clock
open Anderson2D.Grid Anderson2D.Transmission.Resonant

/-- The small terminal energy of a family with the inputs of §45: `small_of_halving` with
`pad_bound'`, `reverse_bound'` and `halving_step'` at one `G₀` and one `C_pad`. -/
theorem small_of_inputs' {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) :
    ∃ G₀ : ℝ, 500 ≤ G₀ ∧ ∀ Cin Cbox CHG : ℝ, 0 < Cin → 0 < Cbox →
    ∀ {In : ℝ → ℝ → Type}
      (Xof : (M CT CN : ℝ) → In M CN → Experiment) (Kof : (M CN : ℝ) → In M CN → ℝ)
      (eps : (M CT CN : ℝ) → In M CN → ℝ) (Adm : (M CN : ℝ) → In M CN → Prop)
      (κc : (M CN : ℝ) → In M CN → ℝ) (cK CK : ℝ),
      ExpInputs' χ Xof Kof eps Adm CHG κc → ScaleBand Kof Adm cK CK → 0 < cK → 0 < CK →
      (∀ CT CN : ℝ, ∃ M₀ : ℝ, ∀ M : ℝ, M₀ ≤ M → ∀ x : In M CN, Adm M CN x →
        (Xof M CT CN x).law Set.univ ≤ 1) →
      ∀ ε₀ : ℝ, 0 < ε₀ →
        SmallTerminal (realStage Xof Kof G₀) Kof Adm (realBudget Xof Kof Cin Cbox) ε₀ := by
  obtain ⟨G₀, hG₀, hH⟩ := halving_step' hχ
  refine ⟨G₀, hG₀, fun Cin Cbox CHG hCin hCbox In Xof Kof eps Adm κc cK CK hin hband hcK hCK
    hmass ε₀ hε₀ => ?_⟩
  obtain ⟨Cp₁, hCp₁, hpad⟩ := pad_bound' hχ Cin Cbox CHG G₀ hCin hCbox hG₀
  obtain ⟨Cp₂, hCp₂, hhalf⟩ := hH G₀ le_rfl Cin Cbox CHG hCin hCbox
  have hrev := reverse_bound' hχ Cin Cbox CHG G₀ hCin hCbox hG₀ Xof Kof eps Adm κc cK CK hin
    hband hcK
  refine small_of_halving (realStage Xof Kof G₀) Kof Adm (realBudget Xof Kof Cin Cbox) hcK hCK
    (lt_of_lt_of_le hCp₁ (le_max_left Cp₁ Cp₂)) hband ?_
    (hpad Xof Kof eps Adm κc cK CK hin hband hcK _ (le_max_left _ _)) hrev
    (fun Hfin hHfin => hhalf Xof Kof eps Adm κc cK CK hin hband hcK _ (le_max_right _ _) Hfin
      hHfin) ε₀ hε₀
  intro CT CN
  obtain ⟨M₀, hM₀⟩ := hmass CT CN
  exact ⟨M₀, fun M hM x hx ncp ng gr k s H hH =>
    meanA_le ((Xof M CT CN x).withNcp ncp) (hM₀ M hM x hx) gr (Kof M CN x) G₀ k s H hH⟩

/-! ### The physical family -/
/-- An input of the experiment of Proposition 27: cell choice, `Y`, translate on the torus of
side `refSide M C_N (𝔪/Y)`. -/
structure PhysIn (M CN : ℝ) where
  /-- The cell choice. -/
  cc : CellChoice (cellSide M)
  /-- The parameter `Y`, `K = 𝔪/Y`. -/
  Y : ℝ
  /-- The candidate translate. -/
  c₀ : Site (refSide M CN (trialMass M / Y))

/-- `K = 𝔪/Y`. -/
def physK (M CN : ℝ) (x : PhysIn M CN) : ℝ := trialMass M / x.Y

/-- The experiment at the input, `τ = e^{−passTime}`, one copy (any copy count is read through
`withNcp`); side `refSide` when it is positive. -/
def physX (χ : ℝ → ℝ) (D₁ D₂ Db : ℝ) (M CT CN : ℝ) (x : PhysIn M CN) : Experiment :=
  if h : refSide M CN (trialMass M / x.Y) = 0 then
    Experiment.mk χ M D₁ D₂ Db x.cc 1 0 1 (Real.exp (-passTime M CT CN (trialMass M / x.Y)))
  else
    @Experiment.mk χ M D₁ D₂ Db x.cc (refSide M CN (trialMass M / x.Y)) ⟨h⟩ x.c₀ 1
      (Real.exp (-passTime M CT CN (trialMass M / x.Y)))

/-- Admissible inputs: admissible cell choice and `c_Y ≤ Y ≤ B_Y log M`. -/
def physAdm (κ C₀ C c cY BY : ℝ) (M CN : ℝ) (x : PhysIn M CN) : Prop :=
  CellAdmissible κ C₀ C c M x.cc ∧ cY ≤ x.Y ∧ x.Y ≤ BY * Real.log M

/-- `ε = e^{−c′ L_c^{1/10}}`. -/
def physEps (c' : ℝ) (M _CT CN : ℝ) (_x : PhysIn M CN) : ℝ :=
  Real.exp (-(c' * (cellSide M : ℝ) ^ (1 / 10 : ℝ)))

/-- `κ_c = ε_c = shellResp` at the cell of the input. -/
def physKc (M CN : ℝ) (x : PhysIn M CN) : ℝ := shellResp (cellSide M) x.cc.v₀ x.cc.E

private theorem sme_refSide_ne_zero {M CN K : ℝ} (hM : 0 < M) : refSide M CN K ≠ 0 := by
  have hcs : 0 < cellSide M := Nat.ceil_pos.2 (Real.rpow_pos_of_pos hM _)
  have hP : 0 < candPeriod M := by unfold candPeriod; omega
  unfold refSide
  refine Nat.mul_ne_zero hP.ne' (Nat.ceil_pos.2 (div_pos (Real.exp_pos _) ?_)).ne'
  exact_mod_cast hP

private theorem sme_physX_eq {χ : ℝ → ℝ} {D₁ D₂ Db M CT CN : ℝ} (x : PhysIn M CN) (hM : 0 < M) :
    physX χ D₁ D₂ Db M CT CN x =
      @Experiment.mk χ M D₁ D₂ Db x.cc (refSide M CN (trialMass M / x.Y))
        ⟨sme_refSide_ne_zero hM⟩ x.c₀ 1 (Real.exp (-passTime M CT CN (trialMass M / x.Y))) := by
  simp [physX, sme_refSide_ne_zero hM]

/-! ### Parameter facts at the physical family -/

private theorem sme_K_pos {M Y cY : ℝ} (hM : 0 < M) (hcY : 0 < cY) (hY : cY ≤ Y) :
    0 < trialMass M / Y := by
  have : 0 < M⁻¹ + etaF M := add_pos (inv_pos.2 hM) (Real.exp_pos _)
  exact div_pos (inv_pos.2 this) (lt_of_lt_of_le hcY hY)

private theorem sme_one_le_refSide {M CN K : ℝ} (hM : 0 < M) : (1 : ℝ) ≤ refSide M CN K := by
  exact_mod_cast Nat.one_le_iff_ne_zero.2 (sme_refSide_ne_zero hM)

private theorem sme_pass {M CT CN K : ℝ} (hT : 0 ≤ CT * K) (hN : 1 ≤ (refSide M CN K : ℝ)) :
    0 < passTime M CT CN K ∧ Real.exp (-passTime M CT CN K) ≤ Real.exp (-(2 * (CT * K))) := by
  unfold passTime
  have h : 0 < Real.log (10 * (refSide M CN K : ℝ) ^ 2) := Real.log_pos (by nlinarith)
  exact ⟨by positivity, Real.exp_le_exp.2 (by linarith)⟩

private theorem sme_cellSide_le_two {M : ℝ} (hM : 1 ≤ M) :
    (cellSide M : ℝ) ≤ 2 * M ^ (1 / 5 : ℝ) := by
  have h1 : 1 ≤ M ^ (1 / 5 : ℝ) := Real.one_le_rpow hM (by norm_num)
  have h2 := Nat.ceil_lt_add_one (by linarith : 0 ≤ M ^ (1 / 5 : ℝ))
  unfold cellSide
  linarith

private theorem sme_refSide_bounds {M CN K : ℝ} (hM : 1 ≤ M)
    (h : 200 * M ^ (1 / 5 : ℝ) ≤ CN * K) :
    Real.exp (CN * K) ≤ (refSide M CN K : ℝ) ∧ (refSide M CN K : ℝ) ≤ 2 * Real.exp (CN * K) := by
  have hM0 : 0 < M := by linarith
  have hc1 : (1 : ℝ) ≤ cellSide M := by
    exact_mod_cast Nat.ceil_pos.2 (Real.rpow_pos_of_pos hM0 _)
  have hPc : (candPeriod M : ℝ) = 100 * cellSide M := by
    unfold candPeriod; push_cast; ring
  have hPpos : 0 < (candPeriod M : ℝ) := by rw [hPc]; linarith
  have hxpos : 0 < Real.exp (CN * K) := Real.exp_pos _
  have hle := Nat.le_ceil (Real.exp (CN * K) / candPeriod M)
  have hlt := Nat.ceil_lt_add_one (div_pos hxpos hPpos).le
  have hPx : (candPeriod M : ℝ) ≤ Real.exp (CN * K) := by
    have h1 := sme_cellSide_le_two hM
    have h2 := Real.add_one_le_exp (CN * K)
    rw [hPc]; linarith
  have hcast : (refSide M CN K : ℝ) =
      candPeriod M * (⌈Real.exp (CN * K) / candPeriod M⌉₊ : ℝ) := by
    unfold refSide; push_cast; rfl
  rw [hcast]
  constructor
  · calc Real.exp (CN * K) = candPeriod M * (Real.exp (CN * K) / candPeriod M) := by
          field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hle hPpos.le
  · calc (candPeriod M : ℝ) * (⌈Real.exp (CN * K) / candPeriod M⌉₊ : ℝ)
        ≤ candPeriod M * (Real.exp (CN * K) / candPeriod M + 1) :=
          mul_le_mul_of_nonneg_left hlt.le hPpos.le
      _ = Real.exp (CN * K) + candPeriod M := by field_simp
      _ ≤ 2 * Real.exp (CN * K) := by linarith

private theorem sme_gate {cY BY : ℝ} (hcY : 0 < cY) (hBY : 0 < BY) :
    ∃ M₀ : ℝ, 2 ≤ M₀ ∧ ∀ M : ℝ, M₀ ≤ M → ∀ Y : ℝ, cY ≤ Y → Y ≤ BY * Real.log M →
      M / 2 ≤ trialMass M ∧ trialMass M ≤ M ∧ Real.log M ≤ transP M ∧
        9 * transP M ≤ trialMass M / Y ∧ 1 ≤ trialMass M / Y ∧
        100 * Real.log (trialMass M / Y) ^ 4 ≤ 201 * Real.log M ^ 4 := by
  obtain ⟨M₀, h⟩ := Filter.eventually_atTop.1 (gate_parameters_eventually hcY hBY)
  exact ⟨max M₀ 2, le_max_right _ _, fun M hM => h M (le_trans (le_max_left _ _) hM)⟩

private theorem sme_rpow_le_transP {M : ℝ} (hM : 1 ≤ M) : M ^ (1 / 5 : ℝ) ≤ transP M := by
  rw [transP_eq_rpow (by linarith)]
  exact Real.rpow_le_rpow_of_exponent_le hM (by norm_num)

private theorem sme_side_row {M CT CN K : ℝ} (hM : 1 ≤ M) (hCT : 1 ≤ CT)
    (hCN : 100 * (4 + CT) ≤ CN) (hK : 9 * transP M ≤ K) :
    2000 * M ^ (1 / 5 : ℝ) ≤ CN * K := by
  have h1 := sme_rpow_le_transP hM
  have h0 : 0 ≤ M ^ (1 / 5 : ℝ) := Real.rpow_nonneg (by linarith) _
  have hK0 : 0 ≤ K := by linarith
  nlinarith

private theorem sme_log_four {ε : ℝ} (hε : 0 < ε) :
    ∃ M₀ : ℝ, ∀ M : ℝ, M₀ ≤ M → Real.log M ^ 4 ≤ ε * M ^ (1 / 50 : ℝ) := by
  have h := (isLittleO_log_rpow_rpow_atTop (4 : ℝ) (by norm_num : (0 : ℝ) < 1 / 50)).def hε
  obtain ⟨M₀, hM₀⟩ := Filter.eventually_atTop.1 (h.and ((eventually_gt_atTop (0 : ℝ)).and
    (Real.tendsto_log_atTop.eventually_ge_atTop 0)))
  refine ⟨M₀, fun M hM => ?_⟩
  obtain ⟨h, hM, hl⟩ := hM₀ M hM
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hl _),
    abs_of_pos (Real.rpow_pos_of_pos hM _)] at h
  have h4 : Real.log M ^ (4 : ℝ) = Real.log M ^ 4 := by
    exact_mod_cast Real.rpow_natCast (Real.log M) 4
  rwa [h4] at h

private theorem sme_cellSide_rpow {M : ℝ} (hM : 0 < M) :
    M ^ (1 / 50 : ℝ) ≤ (cellSide M : ℝ) ^ (1 / 10 : ℝ) := by
  have h : M ^ (1 / 5 : ℝ) ≤ (cellSide M : ℝ) := Nat.le_ceil _
  calc M ^ (1 / 50 : ℝ) = (M ^ (1 / 5 : ℝ)) ^ (1 / 10 : ℝ) := by
        rw [← Real.rpow_mul hM.le]; norm_num
    _ ≤ _ := Real.rpow_le_rpow (Real.rpow_nonneg hM.le _) h (by norm_num)

private theorem sme_fourth_eq {N : ℕ} [NeZero N] (S : Matrix (Site N) (Site N) ℂ) :
    fourthEnergy S = ∑ i, ∑ j, chordSq N i j ^ 2 * ‖S i j‖ ^ 2 := by
  unfold fourthEnergy scatW
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases h : i = j
  · subst h
    have h0 : chordSq N i i = 0 := by rw [chordSq_eq_sum]; simp
    rw [h0]
    simp
  · rw [Matrix.sub_apply, Matrix.one_apply_ne h, sub_zero, mul_comm]

/-- The field `terminal` of `ExpInputs'` at the physical family with `C_HG = 12`, from
`ct_hg1`. -/
theorem phys_terminal {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) (κ C₀ C c D₁ D₂ Db cY BY : ℝ)
    (hκ : 0 < κ) (hC₀ : 0 ≤ C₀) (hC : 0 < C) (hc : 0 < c) (hD₁ : C₀ + 5 < D₁)
    (hD₂ : 2 * C₀ + 5 ≤ D₂) (hDb : 4 ≤ Db) (hcY : 0 < cY) :
    ∀ CT CN : ℝ, 1 ≤ CT → 100 * (4 + CT) ≤ CN → ∃ M₀ : ℝ, ∀ M : ℝ, M₀ ≤ M →
    ∀ x : PhysIn M CN, physAdm κ C₀ C c cY BY M CN x →
    ∀ ncp : ℕ, 0 < ncp →
      ((((physX χ D₁ D₂ Db M CT CN x).withNcp ncp).N : ℝ) ^ 2)⁻¹ *
          ((physX χ D₁ D₂ Db M CT CN x).withNcp ncp).mean
          (fun w A y => ∑ i, scatAlpha (((physX χ D₁ D₂ Db M CT CN x).withNcp ncp).state w A y) i)
          (CT * physK M CN x) ≤
        12 * (Real.exp (-(CT * physK M CN x)) + (physX χ D₁ D₂ Db M CT CN x).τ) := by
  intro CT CN hCT _
  obtain ⟨M₀, h⟩ := Anderson2D.Native.ct_hg1 hχ κ C₀ C c D₁ D₂ Db hκ hC₀ hC hc hD₁ hD₂ hDb
  refine ⟨max M₀ 1, fun M hM x hx ncp hncp => ?_⟩
  have hM0 : 0 < M := lt_of_lt_of_le one_pos (le_trans (le_max_right _ _) hM)
  have hK : 0 ≤ trialMass M / x.Y := by
    have : 0 < M⁻¹ + etaF M := add_pos (inv_pos.2 hM0) (Real.exp_pos _)
    exact div_nonneg (inv_pos.2 this).le (le_trans hcY.le hx.2.1)
  have hN := sme_refSide_ne_zero (CN := CN) (K := trialMass M / x.Y) hM0
  have : NeZero (refSide M CN (trialMass M / x.Y)) := ⟨hN⟩
  have hpass : 0 ≤ passTime M CT CN (trialMass M / x.Y) := by
    unfold passTime
    have h1 : (1 : ℝ) ≤ (refSide M CN (trialMass M / x.Y) : ℝ) := by
      exact_mod_cast Nat.one_le_iff_ne_zero.2 hN
    have h2 : 0 ≤ Real.log (10 * (refSide M CN (trialMass M / x.Y) : ℝ) ^ 2) :=
      Real.log_nonneg (by nlinarith)
    have h3 : 0 ≤ CT * (trialMass M / x.Y) := mul_nonneg (by linarith) hK
    positivity
  have hτ1 : Real.exp (-passTime M CT CN (trialMass M / x.Y)) ≤ 1 :=
    Real.exp_le_one_iff.2 (by linarith)
  have := h M (le_trans (le_max_left _ _) hM) x.cc hx.1 (refSide M CN (trialMass M / x.Y))
    (dvd_mul_right _ _) x.c₀ ncp hncp _ (Real.exp_pos _) hτ1 (CT * (trialMass M / x.Y))
    (mul_nonneg (by linarith) hK)
  rw [sme_physX_eq x hM0]
  exact this

/-- The inputs `ExpInputs'`, the band `ScaleBand` and mass at most one for every `(C_T, C_N)`
at the physical family. -/
theorem phys_inputs {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) (κ C₀ C c D₁ Db C₀' C₁ : ℝ)
    (L₁ : ℕ) (hκ : 0 < κ) (hC₀ : 0 ≤ C₀) (hC : 0 < C) (hc : 0 < c) (hD₁ : C₀ + 5 < D₁)
    (hDb : 4 ≤ Db) (h₁ : 5 * Db + 3 ≤ C₀') (h₂ : 2 * C₀ + D₁ + 4 ≤ C₀')
    (hpath : ShellPathHyp (1 / 100) C₀' (κ / 4) 6 C₁ L₁) :
    ∃ D₂₀ : ℝ, 2 * C₀ + 5 ≤ D₂₀ ∧ ∀ D₂ : ℝ, D₂₀ ≤ D₂ → ∃ c' : ℝ, 0 < c' ∧
    ∀ cY BY : ℝ, 0 < cY → 0 < BY →
      ExpInputs' χ (physX χ D₁ D₂ Db) physK (physEps c') (physAdm κ C₀ C c cY BY) 12 physKc ∧
      ScaleBand physK (physAdm κ C₀ C c cY BY) (1 / (2 * BY)) (1 / cY) ∧
      ∀ CT CN : ℝ, ∃ M₀ : ℝ, ∀ M : ℝ, M₀ ≤ M → ∀ x : PhysIn M CN,
        physAdm κ C₀ C c cY BY M CN x → (physX χ D₁ D₂ Db M CT CN x).law Set.univ ≤ 1 := by
  obtain ⟨D₂₀, hD₂₀, hinc⟩ := incident_power_unit hχ κ C₀ C c D₁ Db C₀' C₁ L₁ hκ hC₀ hC hc hD₁
    hDb h₁ h₂ hpath
  refine ⟨D₂₀, hD₂₀, fun D₂ hD₂ => ?_⟩
  have hD₂' : 2 * C₀ + 5 ≤ D₂ := le_trans hD₂₀ hD₂
  obtain ⟨c', hc', M₁, hM₁⟩ := hinc D₂ hD₂
  obtain ⟨Mm, hMm⟩ := law_mass_le_one hχ κ C₀ C c D₁ D₂ Db hκ hC₀ hC hc hD₁ hD₂' hDb
  refine ⟨c', hc', fun cY BY hcY hBY => ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩⟩
  · -- chi
    intro CT CN _ _
    refine ⟨1, fun M hM x _ => ?_⟩
    rw [sme_physX_eq x (by linarith)]
    exact ⟨rfl, by simp only; linarith⟩
  · -- mass
    intro CT CN _ _
    refine ⟨max Mm 1, fun M hM x hx => ?_⟩
    have hM0 : 0 < M := lt_of_lt_of_le one_pos (le_trans (le_max_right _ _) hM)
    have : NeZero (refSide M CN (trialMass M / x.Y)) := ⟨sme_refSide_ne_zero hM0⟩
    rw [sme_physX_eq x hM0]
    exact hMm M (le_trans (le_max_left _ _) hM) x.cc hx.1 _ x.c₀ 1 _
  · -- clock
    intro CT CN hCT _
    refine ⟨1, fun M hM x hx => ?_⟩
    have hM0 : 0 < M := by linarith
    rw [sme_physX_eq x hM0]
    have hK := sme_K_pos hM0 hcY hx.2.1
    exact ⟨Real.exp_pos _,
      (sme_pass (mul_nonneg (by linarith) hK.le) (sme_one_le_refSide hM0)).2⟩
  · -- side
    intro CT CN hCT hCN
    obtain ⟨Mg, hMg, hg⟩ := sme_gate hcY hBY
    refine ⟨Mg, fun M hM x hx => ?_⟩
    have hM1 : 1 ≤ M := by linarith
    obtain ⟨-, -, -, hK9, -, -⟩ := hg M hM x.Y hx.2.1 hx.2.2
    rw [sme_physX_eq x (by linarith)]
    exact sme_refSide_bounds hM1 (by
      have := sme_side_row hM1 hCT hCN hK9
      have h0 : 0 ≤ M ^ (1 / 5 : ℝ) := Real.rpow_nonneg (by linarith) _
      simp only [physK]
      linarith)
  · -- incident
    intro CT CN hCT _
    refine ⟨max M₁ 1, fun M hM x hx ncp hncp => ?_⟩
    have hM0 : 0 < M := lt_of_lt_of_le one_pos (le_trans (le_max_right _ _) hM)
    have hK := sme_K_pos hM0 hcY hx.2.1
    have hp := sme_pass (CT := CT) (CN := CN) (mul_nonneg (by linarith) hK.le)
      (sme_one_le_refSide hM0)
    have : NeZero (refSide M CN (trialMass M / x.Y)) := ⟨sme_refSide_ne_zero hM0⟩
    rw [sme_physX_eq x hM0]
    exact hM₁ M (le_trans (le_max_left _ _) hM) x.cc hx.1 (refSide M CN (trialMass M / x.Y))
      (dvd_mul_right _ _) x.c₀ ncp _ (CT * (trialMass M / x.Y)) hncp (Real.exp_pos _)
      (Real.exp_lt_one_iff.2 (by linarith [hp.1])) (mul_nonneg (by linarith) hK.le)
  · -- accuracy
    intro P CT CN _ _
    obtain ⟨Mg, hMg, hg⟩ := sme_gate hcY hBY
    obtain ⟨Ml, hl⟩ := sme_log_four (ε := c' / (3 * (|P| + 1))) (by positivity)
    refine ⟨max Mg Ml, fun M hM x hx => ?_⟩
    have hM2 : 2 ≤ M := le_trans hMg (le_trans (le_max_left _ _) hM)
    have hM0 : 0 < M := by linarith
    obtain ⟨-, -, -, -, -, hh⟩ := hg M (le_trans (le_max_left _ _) hM) x.Y hx.2.1 hx.2.2
    have hlm := hl M (le_trans (le_max_right _ _) hM)
    have hL := sme_cellSide_rpow hM0
    refine ⟨(Real.exp_pos _).le, ?_⟩
    simp only [physEps, physK, boxScale]
    rw [← Real.exp_mul]
    apply Real.exp_le_exp.2
    have ha : 0 ≤ Real.log (trialMass M / x.Y) ^ 4 := by positivity
    have hb : 0 ≤ Real.log M ^ 4 := by positivity
    have hP1 : 0 < |P| + 1 := by positivity
    have h1 : P * Real.log (trialMass M / x.Y) ^ 4 ≤ (|P| + 1) * (3 * Real.log M ^ 4) := by
      have := le_abs_self P
      nlinarith [abs_nonneg P]
    have h2 : (|P| + 1) * (3 * Real.log M ^ 4) ≤ c' * M ^ (1 / 50 : ℝ) := by
      have := mul_le_mul_of_nonneg_left hlm (by positivity : (0 : ℝ) ≤ 3 * (|P| + 1))
      rw [← mul_assoc, mul_div_cancel₀ _ (by positivity)] at this
      linarith
    have h3 : c' * M ^ (1 / 50 : ℝ) ≤ c' * (cellSide M : ℝ) ^ (1 / 10 : ℝ) :=
      mul_le_mul_of_nonneg_left hL hc'.le
    linarith
  · -- fourth
    intro CT CN hCT hCN
    obtain ⟨M₄, h4⟩ := fourth_moment hχ κ C₀ C c D₁ D₂ Db hκ hC₀ hC hc hD₁ hD₂' hDb 1 one_pos
    obtain ⟨Mg, hMg, hg⟩ := sme_gate hcY hBY
    refine ⟨max (max M₄ Mg) (1 + CN / cY), fun M hM x hx => ?_⟩
    have hMg' : Mg ≤ M := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hM)
    have hM1 : 1 ≤ M := by linarith
    have hM0 : 0 < M := by linarith
    have hMC : 1 + CN / cY ≤ M := le_trans (le_max_right _ _) hM
    obtain ⟨-, hm2, -, hK9, -, -⟩ := hg M hMg' x.Y hx.2.1 hx.2.2
    have hK := sme_K_pos hM0 hcY hx.2.1
    have hCN0 : 0 ≤ CN := by linarith
    have hrow := sme_side_row hM1 hCT hCN hK9
    have h15 : 0 ≤ M ^ (1 / 5 : ℝ) := Real.rpow_nonneg hM0.le _
    obtain ⟨hN1, hN2⟩ := sme_refSide_bounds (CN := CN) (K := trialMass M / x.Y) hM1
      (by linarith)
    have : NeZero (refSide M CN (trialMass M / x.Y)) := ⟨sme_refSide_ne_zero hM0⟩
    have hLc : 1000 * cellSide M ≤ refSide M CN (trialMass M / x.Y) := by
      have h1 := sme_cellSide_le_two hM1
      have h2 := Real.add_one_le_exp (CN * (trialMass M / x.Y))
      have h3 : (1000 * cellSide M : ℝ) ≤ refSide M CN (trialMass M / x.Y) := by
        linarith
      exact_mod_cast h3
    have hKM : trialMass M / x.Y ≤ M / cY := div_le_div₀ hM0.le hm2 hcY hx.2.1
    have hlogN : Real.log (refSide M CN (trialMass M / x.Y)) ≤ M ^ (2 : ℝ) := by
      have hl2 : Real.log (refSide M CN (trialMass M / x.Y)) ≤
          Real.log 2 + CN * (trialMass M / x.Y) := by
        calc Real.log (refSide M CN (trialMass M / x.Y))
            ≤ Real.log (2 * Real.exp (CN * (trialMass M / x.Y))) :=
              Real.log_le_log (by linarith [Real.exp_pos (CN * (trialMass M / x.Y))]) hN2
          _ = _ := by rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]
      have hl1 : Real.log 2 ≤ 1 := by
        linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
      have hCK : CN * (trialMass M / x.Y) ≤ CN * (M / cY) := mul_le_mul_of_nonneg_left hKM hCN0
      have hsq : 1 + CN * (M / cY) ≤ M ^ 2 := by
        have e1 : CN * (M / cY) = M * (CN / cY) := by ring
        rw [e1]
        nlinarith
      rw [Real.rpow_two]
      linarith
    have hfm := h4 M (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hM)) x.cc hx.1
      (refSide M CN (trialMass M / x.Y)) (dvd_mul_right _ _) hLc hlogN x.c₀
    rw [sme_physX_eq x hM0]
    refine le_trans (le_of_eq ?_) (hfm.trans (Real.exp_le_exp.2 ?_))
    · congr 1
      exact integral_congr_ae (ae_of_all _ fun w => sme_fourth_eq _)
    · simp only [physK]
      linarith
  · -- terminal
    exact phys_terminal hχ κ C₀ C c D₁ D₂ Db cY BY hκ hC₀ hC hc hD₁ hD₂' hDb hcY
  · -- band
    obtain ⟨Mg, hMg, hg⟩ := sme_gate hcY hBY
    refine ⟨Mg, fun M hM CN x hx => ?_⟩
    have hM0 : 0 < M := by linarith
    obtain ⟨hm1, hm2, -, -, -, -⟩ := hg M hM x.Y hx.2.1 hx.2.2
    have hY : 0 < x.Y := lt_of_lt_of_le hcY hx.2.1
    have hlog : 0 < Real.log M := Real.log_pos (by linarith)
    simp only [physK]
    constructor
    · calc 1 / (2 * BY) * M / Real.log M = (M / 2) / (BY * Real.log M) := by
            field_simp
        _ ≤ trialMass M / x.Y := div_le_div₀ (by linarith) hm1 hY hx.2.2
    · calc trialMass M / x.Y ≤ M / cY := div_le_div₀ hM0.le hm2 hcY hx.2.1
        _ = 1 / cY * M := by ring
  · -- mass for every `(C_T, C_N)`
    intro CT CN
    refine ⟨max Mm 1, fun M hM x hx => ?_⟩
    have hM0 : 0 < M := lt_of_lt_of_le one_pos (le_trans (le_max_right _ _) hM)
    have : NeZero (refSide M CN (trialMass M / x.Y)) := ⟨sme_refSide_ne_zero hM0⟩
    rw [sme_physX_eq x hM0]
    exact hMm M (le_trans (le_max_left _ _) hM) x.cc hx.1 _ x.c₀ 1 _

/-- Proposition 27 [ph:small] with (41.1) [ph:terminal] (`SmallEnergyTarget`), from
`phys_inputs`, `halving_step'`, `pad_bound'`, `reverse_bound'` and `small_of_halving`. -/
theorem small_energy : SmallEnergyTarget := by
  intro χ hχ κ C₀ C c D₁ Db C₀' C₁ L₁ hκ _ hC₀ hC hc hD₁ hDb h₁ h₂ hpath
  obtain ⟨D₂₀, hD₂₀, hphys⟩ :=
    phys_inputs hχ κ C₀ C c D₁ Db C₀' C₁ L₁ hκ hC₀ hC hc hD₁ hDb h₁ h₂ hpath
  refine ⟨D₂₀, hD₂₀, fun D₂ hD₂ cY BY hcY hBY Cin Cbox hCin hCbox ε₀ hε₀ => ?_⟩
  obtain ⟨c', hc', hX⟩ := hphys D₂ hD₂
  obtain ⟨hin, hband, hmass⟩ := hX cY BY hcY hBY
  obtain ⟨G₀, hG₀, hS⟩ := small_of_inputs' hχ
  obtain ⟨CT, hCT, CN₀, hCN₀, hCN₂, hT⟩ := hS Cin Cbox 12 hCin hCbox (physX χ D₁ D₂ Db) physK
    (physEps c') (physAdm κ C₀ C c cY BY) physKc _ _ hin hband (by positivity) (by positivity)
    hmass ε₀ hε₀
  refine ⟨CT, hCT, CN₀, hCN₀, hCN₂, fun CN hCN => ?_⟩
  obtain ⟨M₀, hM₀⟩ := hT CN hCN
  refine ⟨max M₀ 1, fun M hM cc hcc Y hY1 hY2 N _ hN c₀ hbud => ?_⟩
  have hM0 : 0 < M := lt_of_lt_of_le one_pos (le_trans (le_max_right _ _) hM)
  subst hN
  let x : PhysIn M CN := ⟨cc, Y, c₀⟩
  have hXe := sme_physX_eq (χ := χ) (D₁ := D₁) (D₂ := D₂) (Db := Db) (CT := CT) x hM0
  obtain ⟨n₀, hn₀⟩ := hM₀ M (le_trans (le_max_left _ _) hM) x ⟨hcc, hY1, hY2⟩
    (by
      have key : ∀ e : Experiment, e = physX χ D₁ D₂ Db M CT CN x →
          BudgetHyp e.law e.initial Cin Cbox (trialMass M / Y) 201 (Real.log M)
            ⌈Real.exp (trialMass M / Y)⌉₊ := by
        intro e he
        rw [hXe] at he
        subst he
        exact hbud
      exact key _ rfl)
  refine ⟨n₀, fun ncp hncp => ?_⟩
  obtain ⟨h₀, hh₀, hgr⟩ := hn₀ ncp hncp
  have hK : 0 < trialMass M / Y := by
    have : 0 < M⁻¹ + etaF M := add_pos (inv_pos.2 hM0) (Real.exp_pos _)
    exact div_pos (inv_pos.2 this) (lt_of_lt_of_le hcY hY1)
  obtain ⟨ng, gr, hsg⟩ := exists_stageGrid (T := CT * (trialMass M / Y))
    (mul_pos (lt_of_lt_of_le one_pos hCT) hK) hh₀
  have := hgr ng gr hsg
  simp only [realStage, toStageObs, physK, hXe] at this
  exact this

/-- The cutoff `min (max (2 − 2|y|, 0), 1)` is a shift cutoff of (37.3) [ph:shift]. -/
theorem exChi_cutoff : IsShiftCutoff angular_exChi := by
  have hlip : LipschitzWith 2 angular_exChi := by
    have h : LipschitzWith 2 (fun y : ℝ => 2 - 2 * |y|) := by
      refine LipschitzWith.of_dist_le_mul fun x y => ?_
      simp only [Real.dist_eq]
      have := abs_abs_sub_abs_le_abs_sub x y
      rw [show 2 - 2 * |x| - (2 - 2 * |y|) = -(2 * (|x| - |y|)) by ring, abs_neg, abs_mul]
      norm_num
      linarith
    exact (h.max_const 0).min_const 1
  refine ⟨fun y => by simp [angular_exChi, abs_neg], ⟨2, hlip⟩, ?_, ?_, ?_⟩
  · intro x hx y hy hxy
    simp only [Set.mem_Ici] at hx hy
    simp only [angular_exChi, abs_of_nonneg hx, abs_of_nonneg hy]
    exact min_le_min_right _ (max_le_max_right _ (by linarith))
  · intro y hy
    simp only [angular_exChi]
    exact min_eq_right (le_max_of_le_left (by linarith))
  · intro y hy
    simp only [angular_exChi]
    rw [max_eq_right (by linarith)]
    norm_num

/-! ### Finite cell laws -/

/-- Conditioning on a set gives a finite measure. -/
private theorem sme_cond_finite {α : Type*} [MeasurableSpace α] (μ : Measure α) (s : Set α) :
    IsFiniteMeasure (ProbabilityTheory.cond μ s) := by
  refine ⟨?_⟩
  unfold ProbabilityTheory.cond
  rw [smul_apply, smul_eq_mul, Measure.restrict_apply_univ]
  rcases eq_or_ne (μ s) 0 with h0 | h0
  · simp [h0]
  rcases eq_or_ne (μ s) ⊤ with ht | ht
  · simp [ht]
  · rw [ENNReal.inv_mul_cancel h0 ht]
    exact ENNReal.one_lt_top

/-- A normalized measure `(μ univ)⁻¹ • μ` is finite. -/
private theorem sme_inv_smul_finite {α : Type*} [MeasurableSpace α] (μ : Measure α) :
    IsFiniteMeasure ((μ Set.univ)⁻¹ • μ) := by
  refine ⟨?_⟩
  rw [smul_apply, smul_eq_mul]
  rcases eq_or_ne (μ Set.univ) 0 with h0 | h0
  · simp [h0]
  rcases eq_or_ne (μ Set.univ) ⊤ with ht | ht
  · simp [ht]
  · rw [ENNReal.inv_mul_cancel h0 ht]
    exact ENNReal.one_lt_top

/-- The bump law of any half-width is a finite measure. -/
private theorem sme_bumpLaw_finite (w : ℝ) : IsFiniteMeasure (bumpLaw w) := by
  obtain ⟨h1, h2, -, -⟩ := bumpF_spec
  have hint : Integrable bumpF := Integrable.of_integral_ne_zero (by rw [h1]; exact one_ne_zero)
  have : Integrable (fun y : ℝ => bumpF (y / w) / w) := by
    rcases eq_or_ne w 0 with rfl | hw
    · simp
    · exact (hint.comp_div hw).div_const w
  unfold bumpLaw
  exact isFiniteMeasure_withDensity_ofReal this.hasFiniteIntegral


/-- `φ_M` is integrable. -/
private theorem sme_gaussDens_integrable {ι : Type*} [Fintype ι] (M : ℝ) :
    Integrable (gaussDens (ι := ι) M) := by
  have := Integrable.fintype_prod (ι := ι) (μ := fun _ => (volume : Measure ℝ))
    (f := fun _ => gaussianPDFReal 0 (Real.toNNReal M⁻¹))
    (fun _ => integrable_gaussianPDFReal 0 _)
  exact this

/-- The density of a finite measure with respect to Lebesgue measure is integrable. -/
private theorem sme_rnDeriv_integrable {α : Type*} [MeasurableSpace α] (μ ν : Measure α)
    [IsFiniteMeasure μ] : Integrable (fun x => (μ.rnDeriv ν x).toReal) ν :=
  integrable_toReal_of_lintegral_ne_top (Measure.measurable_rnDeriv _ _).aemeasurable
    (Measure.lintegral_rnDeriv_lt_top _ _).ne

/-- The cell law of Lemma 24 is a finite measure for every choice of the data. -/
private theorem sme_stdCellLaw_finite (χ : ℝ → ℝ) (M D₁ D₂ Db : ℝ)
    (cc : CellChoice (cellSide M)) : IsFiniteMeasure (stdCellLaw χ M D₁ D₂ Db cc) := by
  have : ∀ r, IsFiniteMeasure (unifLaw r) := fun r => sme_cond_finite _ _
  have : ∀ w, IsFiniteMeasure (bumpLaw w) := sme_bumpLaw_finite
  have hm : IsFiniteMeasure (cellMarked (cellSide M) D₁ D₂ Db cc) := by
    unfold cellMarked markedLaw markedPrior boundaryLaw
    infer_instance
  have hc : IsFiniteMeasure (cellCompleted (cellSide M) χ M D₁ D₂ Db cc) := by
    unfold cellCompleted totalShiftLaw
    have := sme_cond_finite ((Measure.pi fun k => shiftLaw χ (shiftCut M) (cc.b k)).map
      fun y => ∑ k, y k) {d | |d| ≤ totalCut M}
    infer_instance
  have h1 : Integrable (fun y => markProb M * markedDens (cellSide M) D₁ D₂ Db cc y) :=
    (sme_rnDeriv_integrable (cellMarked (cellSide M) D₁ D₂ Db cc) volume).const_mul _
  have h2 : Integrable (fun y => gaussDens M y - markProb M *
      completedDens (cellSide M) χ M D₁ D₂ Db cc y) :=
    (sme_gaussDens_integrable M).sub
      ((sme_rnDeriv_integrable (cellCompleted (cellSide M) χ M D₁ D₂ Db cc) volume).const_mul _)
  have := isFiniteMeasure_withDensity_ofReal h1.hasFiniteIntegral
  have := isFiniteMeasure_withDensity_ofReal h2.hasFiniteIntegral
  unfold stdCellLaw cellLaw
  infer_instance

/-! ### Measurability of the scattering matrix -/

section Meas

variable {α : Type*} [MeasurableSpace α]

/-- The determinant of a matrix with measurable entries is measurable. -/
private theorem sme_meas_det {ι : Type*} [Fintype ι] [DecidableEq ι] (M : α → Matrix ι ι ℂ)
    (hM : ∀ i j, Measurable fun t => M t i j) : Measurable fun t => (M t).det := by
  simp only [Matrix.det_apply']
  refine Finset.measurable_sum _ fun σ _ => ?_
  refine Measurable.mul measurable_const ?_
  exact Finset.measurable_prod _ fun i _ => hM _ _

/-- The inverse of a matrix with measurable entries has measurable entries. -/
private theorem sme_meas_inv {ι : Type*} [Fintype ι] [DecidableEq ι] (M : α → Matrix ι ι ℂ)
    (hM : ∀ i j, Measurable fun t => M t i j) (i j : ι) : Measurable fun t => (M t)⁻¹ i j := by
  simp only [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
  refine Measurable.mul (sme_meas_det M hM).inv ?_
  simp only [Matrix.adjugate_apply]
  refine sme_meas_det _ fun a b => ?_
  by_cases h : a = j
  · simp [Matrix.updateRow_apply, h]
  · simp only [Matrix.updateRow_apply, h, ite_false]
    exact hM a b

variable {N : ℕ} [NeZero N]

/-- Entrywise measurability of the scattering matrix at `ξ = 0`. -/
private theorem sme_meas_scatMatrix (H : α → Matrix (Site N) (Site N) ℝ) (a : α → Site N → ℝ)
    (E : ℝ) (hH : ∀ i j, Measurable fun t => H t i j) (ha : ∀ x, Measurable fun t => a t x)
    (i j : Site N) : Measurable fun t => scatMatrix (H t) (a t) E 0 i j := by
  have hA : ∀ i j, Measurable fun t => scatArg (H t) (a t) E 0 i j := by
    intro i j
    by_cases h : i = j
    · subst h
      simp only [scatArg, Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply,
        Matrix.one_apply_eq, Matrix.diagonal_apply_eq, smul_eq_mul]
      have := hH i i
      have := ha i
      fun_prop
    · simp only [scatArg, Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply,
        Matrix.one_apply_ne h, Matrix.diagonal_apply_ne _ h, smul_eq_mul]
      have := hH i j
      fun_prop
  have hG := sme_meas_inv _ hA
  simp only [scatMatrix, scatResolvent_eq, Matrix.add_apply, Matrix.smul_apply,
    Matrix.mul_diagonal, Matrix.diagonal_mul, smul_eq_mul, Matrix.one_apply]
  have hs : ∀ x, Measurable fun t => (((Real.sqrt (a t x) : ℝ)) : ℂ) := fun x =>
    Complex.measurable_ofReal.comp (Real.continuous_sqrt.measurable.comp (ha x))
  by_cases h : i = j
  · subst h
    simp only [ite_true]
    exact measurable_const.add (measurable_const.mul (((hs i).mul (hG i i)).mul (hs i)))
  · simp only [h, ite_false]
    exact measurable_const.add (measurable_const.mul (((hs i).mul (hG i j)).mul (hs j)))


/-- The transmission energy of a matrix with measurable entries is measurable. -/
private theorem sme_meas_trans {β : Type*} [MeasurableSpace β]
    {S : β → Matrix (Site N) (Site N) ℂ} (hS : ∀ i j, Measurable fun t => S t i j) :
    Measurable fun t => transEnergy (S t) := by
  unfold transEnergy
  refine Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ => ?_
  simp only [Matrix.sub_apply]
  exact (((hS i j).sub measurable_const).norm.pow_const 2).mul measurable_const

end Meas

/-- `S = 1` when the argument is singular, otherwise the scattering matrix is unitary for
nonnegative strengths. -/
private theorem sme_scat_unitary {N : ℕ} [NeZero N] {H : Matrix (Site N) (Site N) ℝ} (hH : Hᵀ = H)
    {a : Site N → ℝ} (ha : ∀ x, 0 ≤ a x) (E : ℝ) :
    scatMatrix H a E 0 ∈ Matrix.unitaryGroup (Site N) ℂ := by
  by_cases hinv : IsUnit (scatArg H a E 0).det
  · exact scatMatrix_mem_unitaryGroup hH ha E hinv
  · have h0 : scatResolvent H a E 0 = 0 := by
      rw [scatResolvent_eq]
      exact Matrix.nonsing_inv_apply_not_isUnit _ hinv
    have : scatMatrix H a E 0 = 1 := by simp [scatMatrix, h0]
    rw [this]
    exact one_mem _


/-! ### The placement map at the roots -/

/-- The plane points of the cell slots have both coordinates in `[-(10 L + 1), 10 L + 1]`. -/
private theorem sme_slotPlane_bound {Lc : ℕ} (hLc : 1 ≤ Lc) (s : CellSlot Lc) :
    (-(10 * (Lc : ℤ) + 1) ≤ (slotPlane Lc s).1 ∧ (slotPlane Lc s).1 ≤ 10 * Lc + 1) ∧
      (-(10 * (Lc : ℤ) + 1) ≤ (slotPlane Lc s).2 ∧ (slotPlane Lc s).2 ≤ 10 * Lc + 1) := by
  have hcell : ∀ x : Plane, x ∈ cellSet Lc →
      (-(10 * (Lc : ℤ) + 1) ≤ x.1 ∧ x.1 ≤ 10 * Lc + 1) ∧
        (-(10 * (Lc : ℤ) + 1) ≤ x.2 ∧ x.2 ≤ 10 * Lc + 1) := by
    intro x hx
    simp only [cellSet, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hx
    omega
  rcases s with _ | s | q
  · simp only [slotPlane, Prod.fst_zero, Prod.snd_zero]
    constructor <;> constructor <;> omega
  · exact hcell _ (Finset.mem_of_mem_erase s.property)
  · have hq : layerSite Lc q ∈ Set.range (layerSite Lc) := ⟨q, rfl⟩
    rw [(layerSite_spec Lc hLc).2] at hq
    obtain ⟨-, x, hx, hadj⟩ := hq
    simp only [cellSet, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hx
    simp only [planeAdj] at hadj
    change (-(10 * (Lc : ℤ) + 1) ≤ (layerSite Lc q).1 ∧ (layerSite Lc q).1 ≤ 10 * Lc + 1) ∧
      (-(10 * (Lc : ℤ) + 1) ≤ (layerSite Lc q).2 ∧ (layerSite Lc q).2 ≤ 10 * Lc + 1)
    omega

/-- The plane points of distinct cell slots are distinct. -/
private theorem sme_slotPlane_injective {Lc : ℕ} (hLc : 1 ≤ Lc) :
    Function.Injective (slotPlane Lc) := by
  have h0 : (0 : Plane) ∈ cellSet Lc := by
    simp only [cellSet, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Prod.fst_zero,
      Prod.snd_zero]
    omega
  have hlay : ∀ q, slotPlane Lc (some (Sum.inr q)) ∉ cellSet Lc := fun q => by
    have hq : slotPlane Lc (some (Sum.inr q)) ∈ Set.range (layerSite Lc) := ⟨q, rfl⟩
    rw [(layerSite_spec Lc hLc).2] at hq
    exact hq.1
  intro s s' h
  rcases s with _ | s | q <;> rcases s' with _ | s' | q'
  · rfl
  · exact absurd h.symm (Finset.ne_of_mem_erase s'.property)
  · exact absurd (h ▸ h0) (hlay q')
  · exact absurd h (Finset.ne_of_mem_erase s.property)
  · have : s = s' := Subtype.ext h
    rw [this]
  · exact absurd (h ▸ Finset.mem_of_mem_erase s.property) (hlay q')
  · exact absurd (h.symm ▸ h0) (hlay q)
  · exact absurd (h.symm ▸ Finset.mem_of_mem_erase s'.property) (hlay q)
  · have : q = q' := (layerSite_spec Lc hLc).1 h
    rw [this]

/-- The reduction of a torus site modulo a divisor `P` of the side. -/
private theorem sme_castHom_val {L P : ℕ} [NeZero L] (hPL : P ∣ L) (a : ZMod L) :
    ZMod.castHom hPL (ZMod P) a = (a.val : ZMod P) := by
  rw [ZMod.castHom_apply, ZMod.cast_eq_val]

/-- A candidate has the same residue modulo `P` as the base candidate in each coordinate. -/
private theorem sme_candSet_residue {L P : ℕ} [NeZero L] (hPL : P ∣ L) {c₀ z : Site L}
    (hz : z ∈ candSet L P c₀) :
    ZMod.castHom hPL (ZMod P) z.1 = ZMod.castHom hPL (ZMod P) c₀.1 ∧
      ZMod.castHom hPL (ZMod P) z.2 = ZMod.castHom hPL (ZMod P) c₀.2 := by
  simp only [candSet, Finset.mem_filter, Finset.mem_univ, true_and] at hz
  obtain ⟨h1, h2⟩ := hz
  refine ⟨?_, ?_⟩
  · rw [← sub_eq_zero, ← map_sub, sme_castHom_val, ZMod.natCast_eq_zero_iff]
    exact h1
  · rw [← sub_eq_zero, ← map_sub, sme_castHom_val, ZMod.natCast_eq_zero_iff]
    exact h2

/-- The placement of the cells of the candidates `c₀ + (P ℤ)²` on the torus of side `L` is
injective when `P = 100 L_c` divides `L`. -/
private theorem sme_placement_injective {L Lc P : ℕ} [NeZero L] (hLc : 1 ≤ Lc)
    (hP : P = 100 * Lc) (hPL : P ∣ L) (c₀ : Site L) :
    Function.Injective fun p : candSet L P c₀ × CellSlot Lc =>
      cellEmb L (p.1 : Site L) (slotPlane Lc p.2) := by
  rintro ⟨⟨c, hc⟩, s⟩ ⟨⟨c', hc'⟩, s'⟩ h
  simp only [cellEmb] at h
  obtain ⟨hc1, hc2⟩ := sme_candSet_residue hPL hc
  obtain ⟨hc1', hc2'⟩ := sme_candSet_residue hPL hc'
  have hb := sme_slotPlane_bound hLc s
  have hb' := sme_slotPlane_bound hLc s'
  have key : ∀ (a b : ℤ) (u u' : ZMod L), ZMod.castHom hPL (ZMod P) u =
      ZMod.castHom hPL (ZMod P) u' → u + (a : ZMod L) = u' + (b : ZMod L) →
      -(10 * (Lc : ℤ) + 1) ≤ a → a ≤ 10 * Lc + 1 → -(10 * (Lc : ℤ) + 1) ≤ b →
      b ≤ 10 * Lc + 1 → a = b := by
    intro a b u u' hu hab ha1 ha2 hb1 hb2
    have h1 := congrArg (ZMod.castHom hPL (ZMod P)) hab
    simp only [map_add, map_intCast, hu, add_right_inj] at h1
    have h2 : ((P : ℕ) : ℤ) ∣ b - a := (ZMod.intCast_eq_intCast_iff_dvd_sub a b P).1 h1
    have h3 : b - a = 0 := Int.eq_zero_of_abs_lt_dvd h2 (by
      rw [abs_lt, hP]; push_cast; constructor <;> omega)
    omega
  have hx1 : (slotPlane Lc s).1 = (slotPlane Lc s').1 := by
    refine key _ _ c.1 c'.1 (hc1.trans hc1'.symm) ?_ hb.1.1 hb.1.2 hb'.1.1 hb'.1.2
    exact congrArg Prod.fst h
  have hx2 : (slotPlane Lc s).2 = (slotPlane Lc s').2 := by
    refine key _ _ c.2 c'.2 (hc2.trans hc2'.symm) ?_ hb.2.1 hb.2.2 hb'.2.1 hb'.2.2
    exact congrArg Prod.snd h
  have hs : slotPlane Lc s = slotPlane Lc s' := Prod.ext hx1 hx2
  rw [hs] at h
  have hcc : c = c' := add_right_cancel h
  subst hcc
  rw [sme_slotPlane_injective hLc hs]

section Placement

variable {N : ℕ} [NeZero N]

/-- The strength of the exposed sample at a candidate: `σ t` on the marked branch. -/
private theorem sme_exposed_str_cand {Lc P : ℕ} (c₀ : Site N) (σ : ℝ)
    (x : (candSet N P c₀ → (Bool × CellCoord Lc) × (ℝ × ℝ)) × (Site N → ℝ))
    (c : candSet N P c₀) :
    (exposedMap N Lc P c₀ σ x).2 c = if (x.1 c).1.1 = true then σ * (x.1 c).2.1 else 0 := by
  simp only [exposedMap, dite_eq_left c.property]

/-- The strength of the exposed sample off the candidates is `0`. -/
private theorem sme_exposed_str_off {Lc P : ℕ} (c₀ : Site N) (σ : ℝ)
    (x : (candSet N P c₀ → (Bool × CellCoord Lc) × (ℝ × ℝ)) × (Site N → ℝ)) {z : Site N}
    (hz : z ∉ candSet N P c₀) : (exposedMap N Lc P c₀ σ x).2 z = 0 := by
  simp only [exposedMap, dite_eq_right hz]

/-- With an injective placement, changing only the statuses of the cells changes the potential
by the change of the used shifts at the marked roots. -/
private theorem sme_exposed_pot {Lc P : ℕ} (c₀ : Site N) (σ : ℝ)
    (hinj : Function.Injective fun p : candSet N P c₀ × CellSlot Lc =>
      cellEmb N (p.1 : Site N) (slotPlane Lc p.2))
    (v v₀ : candSet N P c₀ → (Bool × CellCoord Lc) × (ℝ × ℝ)) (g : Site N → ℝ)
    (hv : ∀ c, (v c).1 = (v₀ c).1) (z : Site N) :
    (exposedMap N Lc P c₀ σ (v, g)).1 z = (exposedMap N Lc P c₀ σ (v₀, g)).1 z +
      (if h : z ∈ candSet N P c₀ then (if (v₀ ⟨z, h⟩).1.1 = true then
        (v ⟨z, h⟩).2.2 - (v₀ ⟨z, h⟩).2.2 else 0) else 0) := by
  have hroot : ∀ c : candSet N P c₀, cellEmb N (c : Site N) (slotPlane Lc none) = c := by
    intro c
    simp [cellEmb, slotPlane]
  by_cases h : ∃ p : candSet N P c₀ × CellSlot Lc, cellEmb N (p.1 : Site N) (slotPlane Lc p.2) = z
  · simp only [exposedMap, dite_eq_left h]
    rw [hv h.choose.1]
    by_cases hz : z ∈ candSet N P c₀
    · have hc : h.choose = (⟨z, hz⟩, none) := hinj (by
        change cellEmb N (h.choose.1 : Site N) (slotPlane Lc h.choose.2) = _
        rw [h.choose_spec]; exact (hroot ⟨z, hz⟩).symm)
      rw [dite_eq_left hz]
      simp only [hc, true_and]
      split_ifs <;> ring
    · have hn : h.choose.2 ≠ none := by
        intro hn
        apply hz
        have := h.choose_spec
        rw [hn, hroot] at this
        rw [← this]
        exact h.choose.1.property
      rw [dite_eq_right hz]
      simp [hn]
  · have hz : z ∉ candSet N P c₀ := fun hz => h ⟨(⟨z, hz⟩, none), hroot _⟩
    simp only [exposedMap, dite_eq_right h, dite_eq_right hz, add_zero]

end Placement

/-! ### Scaling of the shift law -/

section Scaling

variable {χ : ℝ → ℝ}

/-- `ρ_{σβ}(σu) = σ⁻¹ ρ_β(u)` for the Cauchy density. -/
private theorem sme_cauchyPDF_scale {σ β : ℝ} (hσ : 0 < σ) (hβ : 0 < β) (u : ℝ) :
    cauchyPDFReal 0 (σ * β).toNNReal (σ * u) = σ⁻¹ * cauchyPDFReal 0 β.toNNReal u := by
  rw [cauchyPDFReal, cauchyPDFReal, Real.coe_toNNReal _ (mul_pos hσ hβ).le,
    Real.coe_toNNReal _ hβ.le]
  have h1 : 0 < u ^ 2 + β ^ 2 := by positivity
  field_simp
  ring

/-- The unnormalized shift law at scale `σβ` and cutoff `A` integrates `g` as the one at scale `β`
and cutoff `A/σ` integrates `g(σ ·)`. -/
private theorem sme_lintegral_scale (hχ : IsShiftCutoff χ) {σ β : ℝ} (hσ : 0 < σ)
    (hβ : 0 < β) (A : ℝ) {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ y, g y ∂((cauchyMeasure 0 (σ * β).toNNReal).withDensity
        fun y => ENNReal.ofReal (χ (y / A))) =
      ∫⁻ u, g (σ * u) ∂((cauchyMeasure 0 β.toNNReal).withDensity
        fun y => ENNReal.ofReal (χ (y / (A / σ)))) := by
  have hb1 : (σ * β).toNNReal ≠ 0 := by
    rw [Ne, Real.toNNReal_eq_zero, not_le]; exact mul_pos hσ hβ
  have hb2 : β.toNNReal ≠ 0 := by rw [Ne, Real.toNNReal_eq_zero, not_le]; exact hβ
  obtain ⟨K, hK⟩ := hχ.2.1
  have hχm : ∀ A' : ℝ, Measurable fun y : ℝ => ENNReal.ofReal (χ (y / A')) := fun A' =>
    ENNReal.measurable_ofReal.comp (hK.continuous.measurable.comp (measurable_id.div_const A'))
  have hσm : Measurable fun u : ℝ => σ * u := measurable_id.const_mul σ
  have hgσ : Measurable fun u => g (σ * u) := hg.comp hσm
  rw [lintegral_withDensity_eq_lintegral_mul _ (hχm A) hg,
    lintegral_withDensity_eq_lintegral_mul _ (hχm (A / σ)) hgσ,
    cauchyMeasure_of_scale_ne_zero 0 hb1, cauchyMeasure_of_scale_ne_zero 0 hb2,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_cauchyPDF 0 _) ((hχm A).mul hg),
    lintegral_withDensity_eq_lintegral_mul _ (measurable_cauchyPDF 0 _) ((hχm (A / σ)).mul hgσ)]
  set F : ℝ → ℝ≥0∞ := cauchyPDF 0 (σ * β).toNNReal *
    ((fun y => ENNReal.ofReal (χ (y / A))) * g) with hF
  have hFm : Measurable F := (measurable_cauchyPDF 0 _).mul ((hχm A).mul hg)
  have hsub : ∫⁻ u, F (σ * u) = ENNReal.ofReal σ⁻¹ * ∫⁻ y, F y := by
    rw [← lintegral_map hFm hσm, Real.map_volume_mul_left hσ.ne', lintegral_smul_measure,
      abs_of_pos (inv_pos.2 hσ), smul_eq_mul]
  have hpt : ∀ u, F (σ * u) = ENNReal.ofReal σ⁻¹ * (cauchyPDF 0 β.toNNReal u *
      (ENNReal.ofReal (χ (u / (A / σ))) * g (σ * u))) := by
    intro u
    simp only [hF, Pi.mul_apply, cauchyPDF_def, sme_cauchyPDF_scale hσ hβ,
      ENNReal.ofReal_mul (inv_nonneg.2 hσ.le)]
    rw [show σ * u / A = u / (A / σ) by field_simp]
    ring
  have hFσ : ∫⁻ y, F y = ENNReal.ofReal σ * ∫⁻ u, F (σ * u) := by
    rw [hsub, ← mul_assoc, ← ENNReal.ofReal_mul hσ.le, mul_inv_cancel₀ hσ.ne',
      ENNReal.ofReal_one, one_mul]
  change ∫⁻ y, F y = _
  rw [hFσ]
  simp_rw [hpt]
  have hm2 : Measurable fun u => cauchyPDF 0 β.toNNReal u *
      (ENNReal.ofReal (χ (u / (A / σ))) * g (σ * u)) :=
    (measurable_cauchyPDF 0 _).mul ((hχm _).mul hgσ)
  rw [lintegral_const_mul _ hm2,
    ← mul_assoc, ← ENNReal.ofReal_mul hσ.le, mul_inv_cancel₀ hσ.ne', ENNReal.ofReal_one,
    one_mul]
  rfl

/-- The law `ν_{σβ}` with cutoff `A` is the image of `ν_β` with cutoff `A/σ` under `u ↦ σu`. -/
private theorem sme_shiftLaw_scale (hχ : IsShiftCutoff χ) {σ β : ℝ} (hσ : 0 < σ)
    (hβ : 0 < β) (A : ℝ) :
    shiftLaw χ A (σ * β).toNNReal = (shiftLaw χ (A / σ) β.toNNReal).map (fun u => σ * u) := by
  have hσm : Measurable fun u : ℝ => σ * u := measurable_id.const_mul σ
  have hμ : ∀ s : Set ℝ, MeasurableSet s →
      ((cauchyMeasure 0 (σ * β).toNNReal).withDensity fun y => ENNReal.ofReal (χ (y / A))) s =
      ((cauchyMeasure 0 β.toNNReal).withDensity fun y => ENNReal.ofReal (χ (y / (A / σ))))
        ((fun u => σ * u) ⁻¹' s) := by
    intro s hs
    have h := sme_lintegral_scale hχ hσ hβ A (g := s.indicator 1)
      (measurable_one.indicator hs)
    have h2 : (fun u => s.indicator (1 : ℝ → ℝ≥0∞) (σ * u)) =
        ((fun u => σ * u) ⁻¹' s).indicator 1 := by
      funext u
      rfl
    rw [h2, lintegral_indicator_one hs, lintegral_indicator_one (hσm hs)] at h
    exact h
  unfold shiftLaw
  ext s hs
  rw [Measure.map_apply hσm hs, FunLike.coe_smul, Pi.smul_apply, FunLike.coe_smul, Pi.smul_apply,
    hμ s hs,
    hμ Set.univ MeasurableSet.univ, Set.preimage_univ]


end Scaling

/-! ### The energy as a bounded function of the sample -/

section Energy

variable {N : ℕ} [NeZero N]

/-- The transmission energy is nonnegative. -/
private theorem sme_trans_nonneg (S : Matrix (Site N) (Site N) ℂ) : 0 ≤ transEnergy S := by
  unfold transEnergy
  refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mul_nonneg (sq_nonneg _) ?_
  rw [chordSq_eq_sum]
  exact Finset.sum_nonneg fun ν _ => sq_nonneg _

/-- The torus Hamiltonian is symmetric. -/
private theorem sme_torusHam_symm (v : Site N → ℝ) : (torusHam N v)ᵀ = torusHam N v := by
  have h := physHam_symm (ncp := 0) v 0 ∅ 0
  simpa [physHam] using h

/-- For nonnegative strengths, `d ≤ V diam(X)²`. -/
private theorem sme_trans_le {H : Matrix (Site N) (Site N) ℝ} (hH : Hᵀ = H) {a : Site N → ℝ}
    (ha : ∀ x, 0 ≤ a x) (E : ℝ) :
    transEnergy (scatMatrix H a E 0) ≤ (N : ℝ) ^ 2 * (8 * (N : ℝ) ^ 2 / Real.pi ^ 2) :=
  transEnergy_le (sme_scat_unitary hH ha E)

/-- The energy of a sample is measurable. -/
private theorem sme_energy_meas (E : ℝ) :
    Measurable fun w : (Site N → ℝ) × (Site N → ℝ) =>
      transEnergy (scatMatrix (torusHam N w.1) w.2 E 0) :=
  sme_meas_trans fun i j => sme_meas_scatMatrix
    (fun w : (Site N → ℝ) × (Site N → ℝ) => torusHam N w.1) (fun w => w.2) E
    (fun i j => by
      simp only [torusHam, Matrix.add_apply, Matrix.map_apply, Matrix.diagonal_apply]
      by_cases h : i = j
      · subst h
        simp only [ite_true]
        exact measurable_const.add ((measurable_pi_apply i).comp measurable_fst)
      · simp only [h, ite_false]
        exact measurable_const)
    (fun x => (measurable_pi_apply x).comp measurable_snd) i j

end Energy

/-- The aggregate state is entrywise measurable in the sample and the clock shifts. -/
private theorem sme_state_meas (e : Experiment) (A : Finset (Fin e.m)) (i j : Site e.N) :
    Measurable fun p : e.Sample × (Fin e.m → ℝ) => e.state p.1 A p.2 i j := by
  unfold Experiment.state physCopyState
  refine sme_meas_scatMatrix (fun p : e.Sample × (Fin e.m → ℝ) =>
    physHam (torusHam e.N p.1.1) p.1.2 (e.closed A) (p.2 ∘ e.lab))
    (fun p => physAbsorb p.1.2 e.τ (e.closed A)) e.cc.E ?_ ?_ i j
  · intro i j
    simp only [physHam, torusHam, Matrix.add_apply, Matrix.map_apply, Matrix.diagonal_apply]
    by_cases h : i = j
    · subst h
      simp only [ite_true]
      refine (measurable_const.add ((measurable_pi_apply i).comp
        (measurable_fst.comp measurable_fst))).add (Finset.measurable_sum _ fun k _ => ?_)
      simp only [Function.comp_apply]
      by_cases hc : (i, k) ∈ e.closed A
      · simp only [hc, ite_true]
        exact ((measurable_pi_apply i).comp (measurable_snd.comp measurable_fst)).mul
          ((measurable_pi_apply (e.lab (i, k))).comp measurable_snd)
      · simp only [hc, ite_false]
        exact measurable_const
    · simp only [h, ite_false]
      exact measurable_const
  · intro x
    simp only [physAbsorb]
    exact ((measurable_pi_apply x).comp (measurable_snd.comp measurable_fst)).mul
      measurable_const

/-- With statuses of nonnegative relative strength, every strength of the exposed law is
nonnegative almost surely. -/
private theorem sme_exposed_nonneg (χ : ℝ → ℝ) (M D₁ D₂ Db : ℝ) (cc : CellChoice (cellSide M))
    {N : ℕ} [NeZero N] (c₀ : Site N) (st : Site N → Measure (ℝ × ℝ))
    [∀ c, IsFiniteMeasure (st c)] (hst : ∀ c, ∀ᵐ p ∂st c, 0 ≤ p.1) :
    ∀ᵐ w ∂stdExposed χ M D₁ D₂ Db cc N c₀ st, ∀ x, 0 ≤ w.2 x := by
  have := sme_stdCellLaw_finite χ M D₁ D₂ Db cc
  have hms : MeasurableSet {z : (Site N → ℝ) × (Site N → ℝ) | ∀ x, 0 ≤ z.2 x} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun x =>
      measurableSet_le measurable_const ((measurable_pi_apply x).comp measurable_snd)
  unfold stdExposed exposedLaw
  rw [ae_map_iff (exposedMap_measurable _ _ _ _ _).aemeasurable hms]
  set μ := stdCellLaw χ M D₁ D₂ Db cc with hμ
  have hcell : ∀ (ν : Measure (ℝ × ℝ)) (s : Set (Bool × CellCoord (cellSide M))),
      (∀ᵐ y ∂ν, 0 ≤ y.1) → ∀ᵐ q ∂(μ.restrict s).prod ν, 0 ≤ q.2.1 := fun ν s hν =>
    Measure.quasiMeasurePreserving_snd.ae (p := fun y : ℝ × ℝ => 0 ≤ y.1) hν
  have hcell2 : ∀ c, ∀ᵐ q ∂cellStateLaw μ (st c), 0 ≤ q.2.1 := by
    intro c
    unfold cellStateLaw
    rw [ae_add_measure_iff]
    refine ⟨hcell _ _ (hst c), hcell _ _ ?_⟩
    exact (ae_dirac_iff (measurableSet_le measurable_const measurable_fst)).2 le_rfl
  have hfin : ∀ c, IsFiniteMeasure (cellStateLaw μ (st c)) := fun c => by
    unfold cellStateLaw
    infer_instance
  have hpi : ∀ᵐ w ∂(Measure.pi fun c : candSet N (candPeriod M) c₀ =>
      cellStateLaw μ (st c)), ∀ c, 0 ≤ (w c).2.1 := by
    rw [ae_all_iff]
    intro c
    exact (Measure.tendsto_eval_ae_ae (μ := fun c : candSet N (candPeriod M) c₀ =>
      cellStateLaw μ (st c)) (i := c)).eventually (hcell2 c)
  refine (Measure.quasiMeasurePreserving_fst.ae
    (p := fun w : (candSet N (candPeriod M) c₀ → (Bool × CellCoord (cellSide M)) × ℝ × ℝ) =>
      ∀ c, 0 ≤ (w c).2.1) hpi).mono fun p hp x => ?_
  unfold exposedMap
  simp only []
  split_ifs with h1 h2
  · exact mul_nonneg (Real.exp_pos _).le (hp _)
  · exact le_rfl
  · exact le_rfl

/-- Rescaling the status of one cell, `(u, v) ↦ (u a, v + u b)`, sends the status `(1, 0)` to
`(a, b)` and keeps `(0, 0)`. -/
private theorem sme_cell_map {L : ℕ} (μ : Measure (Bool × CellCoord L)) [SFinite μ] (a b : ℝ) :
    (cellStateLaw μ (Measure.dirac ((1 : ℝ), (0 : ℝ)))).map
      (fun r : (Bool × CellCoord L) × (ℝ × ℝ) => (r.1, (r.2.1 * a, r.2.2 + r.2.1 * b))) =
    cellStateLaw μ (Measure.dirac (a, b)) := by
  have hf : Measurable fun p : ℝ × ℝ => (p.1 * a, p.2 + p.1 * b) := by fun_prop
  have key : ∀ (ρ : Measure (Bool × CellCoord L)) [SFinite ρ] (p : ℝ × ℝ),
      (ρ.prod (Measure.dirac p)).map
        (fun r : (Bool × CellCoord L) × (ℝ × ℝ) => (r.1, (r.2.1 * a, r.2.2 + r.2.1 * b))) =
      ρ.prod (Measure.dirac (p.1 * a, p.2 + p.1 * b)) := by
    intro ρ _ p
    calc (ρ.prod (Measure.dirac p)).map
          (fun r : (Bool × CellCoord L) × (ℝ × ℝ) => (r.1, (r.2.1 * a, r.2.2 + r.2.1 * b)))
        = (ρ.prod (Measure.dirac p)).map
            (Prod.map id fun p : ℝ × ℝ => (p.1 * a, p.2 + p.1 * b)) := rfl
      _ = (ρ.map id).prod ((Measure.dirac p).map fun p : ℝ × ℝ => (p.1 * a, p.2 + p.1 * b)) :=
          (Measure.map_prod_map ρ _ measurable_id hf).symm
      _ = _ := by rw [Measure.map_id, Measure.map_dirac' hf]
  unfold cellStateLaw
  rw [Measure.map_add _ _ (by fun_prop), key, key]
  simp

/-- The state of the experiment at closed copies `A` and shifts `y` on an exposed sample is the
scattering matrix of the exposed sample whose cell statuses `(u, v)` are rescaled to
`(u t_c, v + u d_c)`, with `t_c` the relative strength and `d_c` the used shift at `c`. -/
private theorem sme_state_eq {N : ℕ} [NeZero N] {Lc P ncp : ℕ} (c₀ : Site N) (σ τ E : ℝ)
    (hinj : Function.Injective fun p : candSet N P c₀ × CellSlot Lc =>
      cellEmb N (p.1 : Site N) (slotPlane Lc p.2))
    (x : candSet N P c₀ → (Bool × CellCoord Lc) × (ℝ × ℝ)) (g : Site N → ℝ)
    (p : Site N → ℝ × ℝ) (A : Finset (Site N × Fin ncp)) (y : Site N × Fin ncp → ℝ)
    (hp1 : ∀ c, (p c).1 = copyT τ A c)
    (hp2 : ∀ c, (p c).2 = ∑ k, if (c, k) ∈ A then σ * y (c, k) else 0) :
    physCopyState (torusHam N (exposedMap N Lc P c₀ σ (x, g)).1)
        (exposedMap N Lc P c₀ σ (x, g)).2 τ A y E =
      scatMatrix (torusHam N (exposedMap N Lc P c₀ σ
        (fun c => ((x c).1, ((x c).2.1 * (p c).1, (x c).2.2 + (x c).2.1 * (p c).2)), g)).1)
        (exposedMap N Lc P c₀ σ
          (fun c => ((x c).1, ((x c).2.1 * (p c).1, (x c).2.2 + (x c).2.1 * (p c).2)), g)).2
        E 0 := by
  set x' : candSet N P c₀ → (Bool × CellCoord Lc) × (ℝ × ℝ) :=
    fun c => ((x c).1, ((x c).2.1 * (p c).1, (x c).2.2 + (x c).2.1 * (p c).2)) with hx'
  have hpot := sme_exposed_pot c₀ σ hinj x' x g (fun c => rfl)
  unfold physCopyState
  congr 1
  · ext i j
    simp only [physHam, torusHam, Matrix.add_apply, Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij
      simp only [ite_true]
      rw [hpot i, add_assoc]
      congr 1
      by_cases hi : i ∈ candSet N P c₀
      · rw [sme_exposed_str_cand c₀ σ (x, g) ⟨i, hi⟩, dite_eq_left hi]
        simp only [hx', hp2]
        split_ifs with hm
        · rw [add_sub_cancel_left, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun k _ => ?_
          split_ifs <;> ring
        · simp
      · rw [sme_exposed_str_off c₀ σ (x, g) hi, dite_eq_right hi]
        simp
    · simp [hij]
  · funext z
    simp only [physAbsorb]
    by_cases hz : z ∈ candSet N P c₀
    · rw [sme_exposed_str_cand c₀ σ (x, g) ⟨z, hz⟩, sme_exposed_str_cand c₀ σ (x', g) ⟨z, hz⟩]
      simp only [hx', hp1]
      split_ifs <;> ring
    · rw [sme_exposed_str_off c₀ σ (x, g) hz, sme_exposed_str_off c₀ σ (x', g) hz, zero_mul]

/-- The state at closed copies `A` and shifts `y` is entrywise measurable in the sample. -/
private theorem sme_copyState_meas {N : ℕ} [NeZero N] {ncp : ℕ} (τ E : ℝ)
    (A : Finset (Site N × Fin ncp)) (y : Site N × Fin ncp → ℝ) (i j : Site N) :
    Measurable fun w : (Site N → ℝ) × (Site N → ℝ) =>
      physCopyState (torusHam N w.1) w.2 τ A y E i j := by
  unfold physCopyState
  refine sme_meas_scatMatrix (fun w : (Site N → ℝ) × (Site N → ℝ) =>
    physHam (torusHam N w.1) w.2 A y) (fun w => physAbsorb w.2 τ A) E ?_ ?_ i j
  · intro i j
    simp only [physHam, torusHam, Matrix.add_apply, Matrix.map_apply, Matrix.diagonal_apply]
    by_cases h : i = j
    · subst h
      simp only [ite_true]
      refine (measurable_const.add ((measurable_pi_apply i).comp measurable_fst)).add
        (Finset.measurable_sum _ fun k _ => ?_)
      by_cases hc : (i, k) ∈ A
      · simp only [hc, ite_true]
        exact ((measurable_pi_apply i).comp measurable_snd).mul measurable_const
      · simp only [hc, ite_false]
        exact measurable_const
    · simp only [h, ite_false]
      exact measurable_const
  · intro x
    simp only [physAbsorb]
    exact ((measurable_pi_apply x).comp measurable_snd).mul measurable_const

/-- One closed set and one shift vector: the exposed law at the statuses `(1, 0)` integrates a
bounded function of the state as the exposed law at the frozen statuses `p` integrates the same
function of the scattering matrix. -/
private theorem sme_exposed_frozen (χ : ℝ → ℝ) {M : ℝ} (hM : 0 < M) (D₁ D₂ Db : ℝ)
    (cc : CellChoice (cellSide M)) {N : ℕ} [NeZero N] (hN : candPeriod M ∣ N) (c₀ : Site N)
    {ncp : ℕ} (τ Bd : ℝ) (A : Finset (Site N × Fin ncp)) (y : Site N × Fin ncp → ℝ)
    (p : Site N → ℝ × ℝ) (hp1 : ∀ c, (p c).1 = copyT τ A c)
    (hp2 : ∀ c, (p c).2 = ∑ k, if (c, k) ∈ A then markProb M * y (c, k) else 0) :
    ∫ w, min (transEnergy (physCopyState (torusHam N w.1) w.2 τ A y cc.E)) Bd
        ∂stdExposed χ M D₁ D₂ Db cc N c₀ (fun _ => Measure.dirac (1, 0)) =
      ∫ w, min (transEnergy (scatMatrix (torusHam N w.1) w.2 cc.E 0)) Bd
        ∂stdExposed χ M D₁ D₂ Db cc N c₀ (fun c => Measure.dirac (p c)) := by
  have hμ := sme_stdCellLaw_finite χ M D₁ D₂ Db cc
  set μ := stdCellLaw χ M D₁ D₂ Db cc with hμdef
  have hLc : 1 ≤ cellSide M := Nat.ceil_pos.2 (Real.rpow_pos_of_pos hM _)
  have hinj := sme_placement_injective (L := N) (P := candPeriod M) hLc rfl hN c₀
  have hEm := exposedMap_measurable N (cellSide M) (candPeriod M) c₀ (markProb M)
  have hF : Measurable fun w : (Site N → ℝ) × (Site N → ℝ) =>
      min (transEnergy (scatMatrix (torusHam N w.1) w.2 cc.E 0)) Bd :=
    (sme_energy_meas cc.E).min measurable_const
  have hFs : Measurable fun w : (Site N → ℝ) × (Site N → ℝ) =>
      min (transEnergy (physCopyState (torusHam N w.1) w.2 τ A y cc.E)) Bd :=
    (sme_meas_trans fun i j => sme_copyState_meas τ cc.E A y i j).min measurable_const
  let ψ : candSet N (candPeriod M) c₀ → (Bool × CellCoord (cellSide M)) × (ℝ × ℝ) →
      (Bool × CellCoord (cellSide M)) × (ℝ × ℝ) :=
    fun c r => (r.1, (r.2.1 * (p c).1, r.2.2 + r.2.1 * (p c).2))
  have hψ : ∀ c, Measurable (ψ c) := fun c => by fun_prop
  let Ψ : (candSet N (candPeriod M) c₀ → (Bool × CellCoord (cellSide M)) × (ℝ × ℝ)) →
      (candSet N (candPeriod M) c₀ → (Bool × CellCoord (cellSide M)) × (ℝ × ℝ)) :=
    fun x c => ψ c (x c)
  have hΨ : Measurable Ψ := Measurable.of_eval fun c => (hψ c).comp (measurable_pi_apply c)
  have h10 : IsFiniteMeasure (cellStateLaw μ (Measure.dirac ((1 : ℝ), (0 : ℝ)))) := by
    unfold cellStateLaw
    infer_instance
  have hpi : Measure.pi (fun c : candSet N (candPeriod M) c₀ =>
      cellStateLaw μ (Measure.dirac (p c))) =
      (Measure.pi fun _ : candSet N (candPeriod M) c₀ =>
        cellStateLaw μ (Measure.dirac ((1 : ℝ), (0 : ℝ)))).map Ψ := by
    have hsf : ∀ c, SigmaFinite ((cellStateLaw μ (Measure.dirac ((1 : ℝ), (0 : ℝ)))).map (ψ c)) :=
      fun c => @IsFiniteMeasure.toSigmaFinite _ _ _
        (Measure.isFiniteMeasure_map (cellStateLaw μ (Measure.dirac ((1 : ℝ), (0 : ℝ)))) (ψ c))
    rw [Measure.pi_map_pi (μ := fun _ => cellStateLaw μ (Measure.dirac ((1 : ℝ), (0 : ℝ))))
      (f := ψ) (hμ := hsf) (fun c => (hψ c).aemeasurable)]
    congr 1
    funext c
    exact (sme_cell_map μ _ _).symm
  have hprod : ((Measure.pi fun _ : candSet N (candPeriod M) c₀ =>
        cellStateLaw μ (Measure.dirac ((1 : ℝ), (0 : ℝ)))).map Ψ).prod
        (Measure.pi fun _ : Site N => gaussianReal 0 (Real.toNNReal M⁻¹)) =
      ((Measure.pi fun _ : candSet N (candPeriod M) c₀ =>
        cellStateLaw μ (Measure.dirac ((1 : ℝ), (0 : ℝ)))).prod
        (Measure.pi fun _ : Site N => gaussianReal 0 (Real.toNNReal M⁻¹))).map
        (Prod.map Ψ id) := by
    rw [← Measure.map_prod_map _ _ hΨ measurable_id, Measure.map_id]
  have hFE : Measurable fun q : (candSet N (candPeriod M) c₀ →
      (Bool × CellCoord (cellSide M)) × (ℝ × ℝ)) × (Site N → ℝ) =>
      min (transEnergy (scatMatrix (torusHam N (exposedMap N (cellSide M) (candPeriod M) c₀
        (markProb M) q).1) (exposedMap N (cellSide M) (candPeriod M) c₀ (markProb M) q).2
        cc.E 0)) Bd := hF.comp hEm
  unfold stdExposed exposedLaw
  rw [integral_map hEm.aemeasurable hFs.aestronglyMeasurable,
    integral_map hEm.aemeasurable hF.aestronglyMeasurable, hpi, hprod,
    integral_map (hΨ.prodMap measurable_id).aemeasurable hFE.aestronglyMeasurable]
  refine integral_congr_ae (ae_of_all _ fun q => ?_)
  change min (transEnergy (physCopyState (torusHam N (exposedMap N (cellSide M) (candPeriod M) c₀
      (markProb M) (q.1, q.2)).1) (exposedMap N (cellSide M) (candPeriod M) c₀ (markProb M)
      (q.1, q.2)).2 τ A y cc.E)) Bd = _
  rw [sme_state_eq c₀ (markProb M) τ cc.E hinj q.1 q.2 p A y hp1 hp2]
  rfl

open Anderson2D.Comparison in
/-- The shift laws in absolute units are the images under `u ↦ σu` of the shift laws in units of
`σ`, coordinatewise on the closed copies. -/
private theorem sme_stateLaw_scale {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) (M : ℝ) {τ : ℝ}
    (hτ1 : τ < 1) {ncp : ℕ} (hncp : 0 < ncp) {m : ℕ} (A : Finset (Fin m)) :
    stateLaw (fun _ : Fin m => copyLaw χ (shiftCut M) (markProb M) τ ncp 0) A =
      (stateLaw (fun _ : Fin m =>
        shiftLaw χ (shiftCut M / markProb M) (copyBeta τ ncp).toNNReal) A).map
        (fun y a => markProb M * y a) := by
  have hσ : 0 < markProb M := Real.exp_pos _
  have hβ : 0 < copyBeta τ ncp := div_pos (by linarith) (by exact_mod_cast hncp)
  have hfin : ∀ a : Fin m, IsFiniteMeasure (if a ∈ A then
      shiftLaw χ (shiftCut M / markProb M) (copyBeta τ ncp).toNNReal
      else Measure.dirac (0 : ℝ)) := fun a => by
    split_ifs
    · unfold shiftLaw
      exact sme_inv_smul_finite _
    · infer_instance
  unfold stateLaw
  rw [Measure.pi_map_pi (f := fun (_ : Fin m) (u : ℝ) => markProb M * u)
    (fun a => (measurable_id.const_mul _).aemeasurable)]
  congr 1
  funext a
  split_ifs
  · simp only [copyLaw, copyStrengths, ite_eq_left hncp, mul_div_assoc]
    exact sme_shiftLaw_scale hχ hσ hβ (shiftCut M)
  · rw [Measure.map_dirac' (f := fun u : ℝ => markProb M * u) (by fun_prop), mul_zero]

open Anderson2D.Comparison in
/-- `ofReal f̄(T) = terminalMean`: the experiment's mean energy at time `T` is the terminal mean
of §46.1 at the same cell choice, side, translate, `τ`, `T`, copy count. -/
theorem energy_eq_terminalMean {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) (M D₁ D₂ Db : ℝ)
    (cc : CellChoice (cellSide M)) (N : ℕ) [NeZero N] (c₀ : Site N) (ncp : ℕ) (τ T : ℝ)
    (hM : 0 < M) (hN : candPeriod M ∣ N)
    (hmass : (Experiment.mk χ M D₁ D₂ Db cc N c₀ ncp τ).law Set.univ ≤ 1) (hncp : 0 < ncp)
    (hτ0 : 0 < τ) (hτ1 : τ < 1) (hT : 0 ≤ T) :
    ENNReal.ofReal ((Experiment.mk χ M D₁ D₂ Db cc N c₀ ncp τ).energy T) =
      terminalMean χ M D₁ D₂ Db cc N c₀ τ T ncp := by
  classical
  set e := Experiment.mk χ M D₁ D₂ Db cc N c₀ ncp τ with he
  have hn1 : 1 ≤ ncp := hncp
  have hNpos : (0 : ℝ) < (N : ℝ) ^ 2 := by
    have : (0 : ℝ) < N := Nat.cast_pos.2 (NeZero.pos N)
    positivity
  set Bd : ℝ := (N : ℝ) ^ 2 * (8 * (N : ℝ) ^ 2 / Real.pi ^ 2) with hBd
  have hBd0 : 0 ≤ Bd := by positivity
  set Gb : (Site N → ℝ) × (Site N → ℝ) → ℝ :=
    fun w => min (transEnergy (scatMatrix (torusHam N w.1) w.2 cc.E 0)) Bd with hGb
  have hGbm : Measurable Gb := (sme_energy_meas cc.E).min measurable_const
  have hGbb : ∀ w, |Gb w| ≤ Bd := fun w => by
    rw [abs_of_nonneg (le_min (sme_trans_nonneg _) hBd0)]
    exact min_le_right _ _
  let eL : (↥(Finset.univ : Finset (Site N))) × Fin ncp ≃ Fin e.m :=
    (Equiv.prodCongr (Equiv.subtypeUnivEquiv fun _ => Finset.mem_univ _) (Equiv.refl _)).trans
      e.lab
  obtain ⟨hFm, -, hval⟩ := stage_clockMix hχ hM D₁ D₂ Db cc c₀ (T := 0) hτ0 hτ1 hn1 ∅
    Finset.univ (Finset.disjoint_empty_left _) eL hGbm hGbb
  have hR := hval T (by linarith)
  rw [zero_add] at hR
  -- the right side
  have hmask : maskLaw χ M D₁ D₂ Db cc N c₀ τ T ncp (candSet N (candPeriod M) c₀) =
      stageLaw χ M D₁ D₂ Db cc N c₀ τ 0 ncp ∅ Finset.univ T := by
    unfold maskLaw stageLaw stdExposed exposedLaw
    congr 3
    funext c
    simp [maskStatus, stageStatus, c.property]
  have hst := fun c : Site N =>
    stageStatus_prob hχ hM hτ0.le hτ1 hn1 le_rfl (∅ : Finset (Site N)) Finset.univ hT c
  have hstf : ∀ c, IsFiniteMeasure (stageStatus χ M τ 0 ncp ∅ Finset.univ T c) := fun c => by
    have := (hst c).1
    infer_instance
  have hμf := sme_stdCellLaw_finite χ M D₁ D₂ Db cc
  have hfinR : IsFiniteMeasure (stageLaw χ M D₁ D₂ Db cc N c₀ τ 0 ncp ∅ Finset.univ T) := by
    unfold stageLaw stdExposed exposedLaw cellStateLaw
    infer_instance
  have haeR : ∀ᵐ w ∂stageLaw χ M D₁ D₂ Db cc N c₀ τ 0 ncp ∅ Finset.univ T, ∀ x, 0 ≤ w.2 x :=
    sme_exposed_nonneg χ M D₁ D₂ Db cc c₀ _ fun c => (hst c).2
  have hRHS : terminalMean χ M D₁ D₂ Db cc N c₀ τ T ncp = ENNReal.ofReal (((N : ℝ) ^ 2)⁻¹ *
      ∫ w, Gb w ∂stageLaw χ M D₁ D₂ Db cc N c₀ τ 0 ncp ∅ Finset.univ T) := by
    unfold terminalMean
    rw [hmask]
    have h1 : ∫⁻ w, ENNReal.ofReal (transEnergy (scatMatrix (torusHam N w.1) w.2 cc.E 0))
        ∂stageLaw χ M D₁ D₂ Db cc N c₀ τ 0 ncp ∅ Finset.univ T =
        ∫⁻ w, ENNReal.ofReal (Gb w) ∂stageLaw χ M D₁ D₂ Db cc N c₀ τ 0 ncp ∅ Finset.univ T :=
      lintegral_congr_ae (haeR.mono fun w hw => by
        have h := (sme_trans_le (sme_torusHam_symm w.1) hw cc.E).trans_eq hBd.symm
        change ENNReal.ofReal _ = ENNReal.ofReal (min _ Bd)
        rw [min_eq_left h])
    rw [h1, ← ofReal_integral_eq_lintegral_ofReal
      (Integrable.of_bound hGbm.aestronglyMeasurable Bd (ae_of_all _ fun w => by
        rw [Real.norm_eq_abs]; exact hGbb w))
      (ae_of_all _ fun w => le_min (sme_trans_nonneg _) hBd0),
      ENNReal.ofReal_mul (inv_nonneg.2 hNpos.le), ENNReal.ofReal_inv_of_pos hNpos]
  -- the left side
  have hlaw : ∀ᵐ w ∂e.law, ∀ x, 0 ≤ w.2 x :=
    sme_exposed_nonneg χ M D₁ D₂ Db cc c₀ (fun _ => Measure.dirac ((1 : ℝ), (0 : ℝ))) fun _ =>
      (ae_dirac_iff (measurableSet_le measurable_const measurable_fst)).2 zero_le_one
  have hlawf : IsFiniteMeasure e.law := ⟨lt_of_le_of_lt hmass ENNReal.one_lt_top⟩
  have hshf : IsFiniteMeasure e.shift := by
    unfold Experiment.shift shiftLaw
    exact sme_inv_smul_finite _
  have hslf : ∀ A : Finset (Fin e.m), IsFiniteMeasure (stateLaw (fun _ => e.shift) A) :=
    fun A => by
      have : ∀ a : Fin e.m, IsFiniteMeasure (if a ∈ A then e.shift else Measure.dirac (0 : ℝ)) :=
        fun a => by split_ifs <;> infer_instance
      unfold stateLaw
      infer_instance
  have hcT : ∀ (A' : Finset (Site N × Fin ncp)) x, 0 ≤ copyT τ A' x := fun A' x => by
    unfold copyT copyBeta
    have : 0 ≤ (1 - τ) / (ncp : ℝ) := div_nonneg (by linarith) (Nat.cast_nonneg _)
    positivity
  have hmem : ∀ (A : Finset (Fin e.m)) (c : Site N) (k : Fin ncp),
      (c, k) ∈ e.closed A ↔ e.lab (c, k) ∈ A := fun A c k => by
    simp [Experiment.closed, Finset.mem_map_equiv]
  have hcore : ∫ w, clockMix (fun _ => e.shift) (fun A y => transEnergy (e.state w A y)) T
      ∂e.law = clockMix (fun _ : Fin e.m => Anderson2D.Comparison.copyLaw χ (shiftCut M)
        (markProb M) τ ncp 0) (frozenMean χ M D₁ D₂ Db cc c₀ τ 0 ncp e.m ∅ Finset.univ eL Gb)
        T := by
    have hstep : ∫ w, clockMix (fun _ => e.shift) (fun A y => transEnergy (e.state w A y)) T
        ∂e.law = ∫ w, clockMix (fun _ => e.shift)
          (fun A y => min (transEnergy (e.state w A y)) Bd) T ∂e.law := by
      refine integral_congr_ae (hlaw.mono fun w hw => ?_)
      have : (fun A y => transEnergy (e.state w A y)) =
          (fun A y => min (transEnergy (e.state w A y)) Bd) := by
        funext A y
        exact (min_eq_left (sme_trans_le (physHam_symm _ _ _ _)
          (fun x => mul_nonneg (hw x) (hcT _ x)) _)).symm
      dsimp only
      rw [this]
    rw [hstep]
    unfold clockMix
    have hjm : ∀ A : Finset (Fin e.m), Measurable fun q : e.Sample × (Fin e.m → ℝ) =>
        min (transEnergy (e.state q.1 A q.2)) Bd :=
      fun A => (sme_meas_trans fun i j => sme_state_meas e A i j).min measurable_const
    have hji : ∀ A, Integrable (fun q : e.Sample × (Fin e.m → ℝ) =>
        min (transEnergy (e.state q.1 A q.2)) Bd) (e.law.prod (stateLaw (fun _ => e.shift) A)) :=
      fun A => Integrable.of_bound (hjm A).aestronglyMeasurable Bd (ae_of_all _ fun q => by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_min (sme_trans_nonneg _) hBd0)]
        exact min_le_right _ _)
    rw [integral_finsetSum _ fun A _ => ((hji A).integral_prod_left).const_mul _]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [integral_const_mul, integral_integral_swap (hji A)]
    congr 1
    rw [sme_stateLaw_scale hχ M hτ1 hncp A,
      integral_map (Measurable.of_eval fun a =>
        (measurable_pi_apply a).const_mul (markProb M)).aemeasurable (hFm A).aestronglyMeasurable]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    let p : Site N → ℝ × ℝ := fun c =>
      (τ + (1 - τ) / ncp * ((ncp : ℝ) -
        ((Finset.univ.filter fun k : Fin ncp => e.lab (c, k) ∈ A).card : ℝ)),
      ∑ k : Fin ncp, if e.lab (c, k) ∈ A then markProb M * y (e.lab (c, k)) else 0)
    have hp1 : ∀ c, (p c).1 = copyT τ (e.closed A) c := fun c => by
      have h := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin ncp))) (fun k => e.lab (c, k) ∈ A)
      simp only [Finset.card_univ, Fintype.card_fin] at h
      have h2 : ((Finset.univ.filter fun k : Fin ncp => (c, k) ∉ e.closed A).card : ℝ) =
          (ncp : ℝ) - ((Finset.univ.filter fun k : Fin ncp => e.lab (c, k) ∈ A).card : ℝ) := by
        simp_rw [hmem]
        rw [eq_sub_iff_add_eq]
        exact_mod_cast (by omega : (Finset.univ.filter fun k : Fin ncp =>
          ¬e.lab (c, k) ∈ A).card + (Finset.univ.filter fun k : Fin ncp =>
          e.lab (c, k) ∈ A).card = ncp)
      simp only [p, copyT, copyBeta, openCount]
      rw [h2]
    have hp2 : ∀ c, (p c).2 = ∑ k, if (c, k) ∈ e.closed A then
        markProb M * (y ∘ e.lab) (c, k) else 0 := fun c => by
      simp only [p, hmem, Function.comp_apply]
      exact Finset.sum_congr rfl fun k _ => by split_ifs <;> simp_all
    have hfr := sme_exposed_frozen χ hM D₁ D₂ Db cc hN c₀ τ Bd (e.closed A) (y ∘ e.lab) p
      hp1 hp2
    have hsf : (fun c => Measure.dirac (p c)) =
        Anderson2D.Comparison.stageFrozen χ M τ 0 ncp e.m ∅ Finset.univ eL A
          (fun a => markProb M * y a) := by
      funext c
      simp only [Anderson2D.Comparison.stageFrozen, Finset.mem_univ, dite_true]
      rfl
    rw [hsf] at hfr
    exact hfr
  have hLHS : e.energy T = ((N : ℝ) ^ 2)⁻¹ *
      ∫ w, Gb w ∂stageLaw χ M D₁ D₂ Db cc N c₀ τ 0 ncp ∅ Finset.univ T := by
    rw [hR, ← hcore]
    rfl
  rw [hRHS, hLHS]

/-! ### Checks at the instance constants -/

section MatchedPair

open ComplexConjugate Anderson2D.Comparison

/-- The small terminal energy of the matched pair (`small_of_halving` on the masked family). -/
theorem small_of_inputs'' {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) :
    ∃ G₀ : ℝ, 500 ≤ G₀ ∧ ∀ Cin Cbox CHG : ℝ, 0 < Cin → 0 < Cbox →
    ∀ {In : ℝ → ℝ → Type}
      (Xb : (M CT CN : ℝ) → In M CN → Experiment)
      (Cof : (M CT CN : ℝ) → (x : In M CN) → ℕ → CellChoice (cellSide (Xb M CT CN x).M))
      (Kof : (M CN : ℝ) → In M CN → ℝ)
      (eps : (M CT CN : ℝ) → In M CN → ℝ) (Adm : (M CN : ℝ) → In M CN → Prop)
      (κc : (M CN : ℝ) → In M CN → ℝ) (cK CK : ℝ),
      SplitInputs χ Xb Cof Kof eps Adm CHG κc → ScaleBand Kof Adm cK CK → 0 < cK → 0 < CK →
      (∀ CT CN : ℝ, ∃ M₀ : ℝ, ∀ M : ℝ, M₀ ≤ M → ∀ x : In M CN, Adm M CN x →
        ∀ ℓ : ℕ, 1 ≤ ℓ → (splitX Xb Cof M CT CN (x, ℓ)).law Set.univ ≤ 1) →
      ∀ ε₀ : ℝ, 0 < ε₀ →
        SmallTerminal (maskStage (splitStage Xb Cof Kof G₀) (splitBudget Xb Cof Kof Cin Cbox))
          Kof Adm (fun _ _ _ _ => True) ε₀ := by
  obtain ⟨G₀, hG₀, hH⟩ := halving_step'' hχ
  refine ⟨G₀, hG₀, fun Cin Cbox CHG hCin hCbox In Xb Cof Kof eps Adm κc cK CK hin hband hcK
    hCK hmass ε₀ hε₀ => ?_⟩
  obtain ⟨Cp₁, hCp₁, hpad⟩ := pad_bound'' hχ Cin Cbox CHG G₀ hCin hCbox hG₀
  obtain ⟨Cp₂, hCp₂, hhalf⟩ := hH G₀ le_rfl Cin Cbox CHG hCin hCbox
  have hrev := reverse_bound'' hχ Cin Cbox CHG G₀ hCin hCbox hG₀ Xb Cof Kof eps Adm κc cK CK
    hin hband hcK
  refine small_of_halving _ Kof Adm _ hcK hCK (lt_of_lt_of_le hCp₁ (le_max_left Cp₁ Cp₂))
    hband ?_ (hpad Xb Cof Kof eps Adm κc cK CK hin hband hcK _ (le_max_left _ _)) hrev
    (fun Hfin hHfin => hhalf Xb Cof Kof eps Adm κc cK CK hin hband hcK _ (le_max_right _ _)
      Hfin hHfin) ε₀ hε₀
  intro CT CN
  obtain ⟨M₀, hM₀⟩ := hmass CT CN
  refine ⟨M₀, fun M hM x hx ncp ng gr k s H hH => ?_⟩
  unfold maskStage
  split_ifs with hb
  · exact meanA_le ((splitX Xb Cof M CT CN (x, ncp)).withNcp ncp) (hM₀ M hM x hx ncp hb.1) gr
      (Kof M CN x) G₀ k s H hH
  · simpa using hH

/-! ### The physical family with a law index -/

/-- An input of Proposition 27 with the side instance: cell choice, `Y`, translate. -/
structure PhysInS (M CN : ℝ) where
  /-- The cell choice. -/
  cc : CellChoice (cellSide M)
  /-- The parameter `Y`, `K = 𝔪/Y`. -/
  Y : ℝ
  /-- The side is positive. -/
  [nz : NeZero (refSide M CN (trialMass M / Y))]
  /-- The candidate translate. -/
  c₀ : Site (refSide M CN (trialMass M / Y))

/-- The experiment at the input, one copy, `τ = e^{−passTime}`. -/
def physXS (χ : ℝ → ℝ) (D₁ D₂ Db : ℝ) (M CT CN : ℝ) (x : PhysInS M CN) : Experiment :=
  @Experiment.mk χ M D₁ D₂ Db x.cc (refSide M CN (trialMass M / x.Y)) x.nz x.c₀ 1
    (Real.exp (-passTime M CT CN (trialMass M / x.Y)))

/-- The split cell choice with `ℓ` ordinary copies at the input, `σ = markProb M`, terminal
fraction `min 1 e^{−passTime}` (this is `τ = e^{−passTime}` whenever `passTime ≥ 0`, in
particular for `C_T ≥ 1`; the clamp keeps the strengths admissible for every real `C_T`). -/
def physCof (χ : ℝ → ℝ) (D₁ D₂ Db : ℝ) (M CT CN : ℝ) (x : PhysInS M CN) (ℓ : ℕ) :
    CellChoice (cellSide (physXS χ D₁ D₂ Db M CT CN x).M) := splitCell x.cc (markProb M)
      (min 1 (Real.exp (-passTime M CT CN (trialMass M / x.Y)))) ℓ

/-- `K = 𝔪/Y`. -/
def physKS (M CN : ℝ) (x : PhysInS M CN) : ℝ := trialMass M / x.Y

/-- Admissible inputs: admissible cell choice and `c_Y ≤ Y ≤ B_Y log M`. -/
def physAdmS (κ C₀ C c cY BY : ℝ) (M CN : ℝ) (x : PhysInS M CN) : Prop :=
  CellAdmissible κ C₀ C c M x.cc ∧ cY ≤ x.Y ∧ x.Y ≤ BY * Real.log M

/-- `ε = e^{−c′ L_c^{1/10}}`. -/
def physEpsS (c' : ℝ) (M _CT CN : ℝ) (_x : PhysInS M CN) : ℝ :=
  Real.exp (-(c' * (cellSide M : ℝ) ^ (1 / 10 : ℝ)))

/-- `κ_c = shellResp` at the cell of the input (the profile is the same for every `ℓ`). -/
def physKcS (M CN : ℝ) (x : PhysInS M CN) : ℝ := shellResp (cellSide M) x.cc.v₀ x.cc.E

/-- The inputs of §45.1.1 at the physical family with a law index. -/
theorem phys_inputs_split {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) (κ C₀ C c D₁ Db C₀' C₁ : ℝ)
    (L₁ : ℕ) (hκ : 0 < κ) (hC₀ : 0 ≤ C₀) (hC : 0 < C) (hc : 0 < c) (hD₁ : C₀ + 5 < D₁)
    (hDb : 4 ≤ Db) (h₁ : 5 * Db + 3 ≤ C₀') (h₂ : 2 * C₀ + D₁ + 4 ≤ C₀')
    (hpath : ShellPathHyp (1 / 100) C₀' (κ / 4) 6 C₁ L₁) :
    ∃ D₂₀ : ℝ, 2 * C₀ + 5 ≤ D₂₀ ∧ ∀ D₂ : ℝ, D₂₀ ≤ D₂ → ∃ c' : ℝ, 0 < c' ∧
    ∀ cY BY : ℝ, 0 < cY → 0 < BY →
      SplitInputs χ (physXS χ D₁ D₂ Db) (physCof χ D₁ D₂ Db) physKS (physEpsS c')
        (physAdmS κ C₀ C c cY BY) 12 physKcS ∧
      ScaleBand physKS (physAdmS κ C₀ C c cY BY) (1 / (2 * BY)) (1 / cY) ∧
      ∀ CT CN : ℝ, ∃ M₀ : ℝ, ∀ M : ℝ, M₀ ≤ M → ∀ x : PhysInS M CN,
        physAdmS κ C₀ C c cY BY M CN x → ∀ ℓ : ℕ, 1 ≤ ℓ →
        (splitX (physXS χ D₁ D₂ Db) (physCof χ D₁ D₂ Db) M CT CN (x, ℓ)).law Set.univ ≤ 1 := by
  obtain ⟨D₂₀, hD₂₀, hinc⟩ := incident_power_unit hχ κ C₀ C c D₁ Db C₀' C₁ L₁ hκ hC₀ hC hc hD₁
    hDb h₁ h₂ hpath
  refine ⟨D₂₀, hD₂₀, fun D₂ hD₂ => ?_⟩
  have hD₂' : 2 * C₀ + 5 ≤ D₂ := le_trans hD₂₀ hD₂
  obtain ⟨c', hc', M₁, hM₁⟩ := hinc D₂ hD₂
  obtain ⟨Mm, hMm⟩ := law_mass_le_one hχ κ C₀ C c D₁ D₂ Db hκ hC₀ hC hc hD₁ hD₂' hDb
  -- the splitting is admissible at every `C_T`: its terminal fraction `min 1 e^{−passTime}` lies
  -- in `[0, 1]`
  have hadmS : ∀ (M CT CN : ℝ) (x : PhysInS M CN), CellAdmissible κ C₀ C c M x.cc →
      ∀ ℓ : ℕ, 1 ≤ ℓ → CellAdmissible κ C₀ C c M (physCof χ D₁ D₂ Db M CT CN x ℓ) :=
    fun M CT CN x hx ℓ hℓ => splitCell_admissible hx (le_min zero_le_one (Real.exp_pos _).le)
      (min_le_left _ _) hℓ
  refine ⟨c', hc', fun cY BY hcY hBY => ⟨?_, ?_, ?_⟩⟩
  · refine
      { chi := ?_, mass := ?_, clock := ?_, side := ?_, incident := ?_, accuracy := ?_,
        fourth := ?_, terminal := ?_ }
    · -- chi
      intro CT CN _ _
      refine ⟨1, fun M hM p _ => ?_⟩
      exact ⟨rfl, show 0 < M by linarith⟩
    · -- mass
      intro CT CN _ _
      refine ⟨Mm, fun M hM p hp => ?_⟩
      have : NeZero (refSide M CN (trialMass M / p.1.Y)) := p.1.nz
      exact hMm M hM _ (hadmS M CT CN p.1 hp.1.1 p.2 hp.2) (refSide M CN (trialMass M / p.1.Y))
        p.1.c₀ 1 (Real.exp (-passTime M CT CN (trialMass M / p.1.Y)))
    · -- clock
      intro CT CN hCT _
      refine ⟨1, fun M hM p hp => ?_⟩
      have hM0 : 0 < M := by linarith
      have hK := sme_K_pos hM0 hcY hp.1.2.1
      exact ⟨Real.exp_pos _,
        (sme_pass (mul_nonneg (by linarith) hK.le) (sme_one_le_refSide hM0)).2⟩
    · -- side
      intro CT CN hCT hCN
      obtain ⟨Mg, hMg, hg⟩ := sme_gate hcY hBY
      refine ⟨Mg, fun M hM p hp => ?_⟩
      have hM1 : 1 ≤ M := by linarith
      obtain ⟨-, -, -, hK9, -, -⟩ := hg M hM p.1.Y hp.1.2.1 hp.1.2.2
      exact sme_refSide_bounds hM1 (by
        have := sme_side_row hM1 hCT hCN hK9
        have h0 : 0 ≤ M ^ (1 / 5 : ℝ) := Real.rpow_nonneg (by linarith) _
        simp only [physKS]
        linarith)
    · -- incident
      intro CT CN hCT _
      refine ⟨max M₁ 1, fun M hM p hp ncp hncp => ?_⟩
      have hM0 : 0 < M := lt_of_lt_of_le one_pos (le_trans (le_max_right _ _) hM)
      have hK := sme_K_pos hM0 hcY hp.1.2.1
      have hpass := sme_pass (CT := CT) (CN := CN) (mul_nonneg (by linarith) hK.le)
        (sme_one_le_refSide hM0)
      have : NeZero (refSide M CN (trialMass M / p.1.Y)) := p.1.nz
      exact hM₁ M (le_trans (le_max_left _ _) hM) _ (hadmS M CT CN p.1 hp.1.1 p.2 hp.2)
        (refSide M CN (trialMass M / p.1.Y)) (dvd_mul_right _ _) p.1.c₀ ncp
        (Real.exp (-passTime M CT CN (trialMass M / p.1.Y))) (CT * (trialMass M / p.1.Y)) hncp
        (Real.exp_pos _) (Real.exp_lt_one_iff.2 (by linarith [hpass.1]))
        (mul_nonneg (by linarith) hK.le)
    · -- accuracy
      intro P CT CN _ _
      obtain ⟨Mg, hMg, hg⟩ := sme_gate hcY hBY
      obtain ⟨Ml, hl⟩ := sme_log_four (ε := c' / (3 * (|P| + 1))) (by positivity)
      refine ⟨max Mg Ml, fun M hM p hp => ?_⟩
      have hM2 : 2 ≤ M := le_trans hMg (le_trans (le_max_left _ _) hM)
      have hM0 : 0 < M := by linarith
      obtain ⟨-, -, -, -, -, hh⟩ := hg M (le_trans (le_max_left _ _) hM) p.1.Y hp.1.2.1 hp.1.2.2
      have hlm := hl M (le_trans (le_max_right _ _) hM)
      have hL := sme_cellSide_rpow hM0
      refine ⟨(Real.exp_pos _).le, ?_⟩
      simp only [physEpsS, physKS, boxScale]
      rw [← Real.exp_mul]
      apply Real.exp_le_exp.2
      have ha : 0 ≤ Real.log (trialMass M / p.1.Y) ^ 4 := by positivity
      have hb : 0 ≤ Real.log M ^ 4 := by positivity
      have hP1 : 0 < |P| + 1 := by positivity
      have h1 : P * Real.log (trialMass M / p.1.Y) ^ 4 ≤ (|P| + 1) * (3 * Real.log M ^ 4) := by
        have := le_abs_self P
        nlinarith [abs_nonneg P]
      have h2 : (|P| + 1) * (3 * Real.log M ^ 4) ≤ c' * M ^ (1 / 50 : ℝ) := by
        have := mul_le_mul_of_nonneg_left hlm (by positivity : (0 : ℝ) ≤ 3 * (|P| + 1))
        rw [← mul_assoc, mul_div_cancel₀ _ (by positivity)] at this
        linarith
      have h3 : c' * M ^ (1 / 50 : ℝ) ≤ c' * (cellSide M : ℝ) ^ (1 / 10 : ℝ) :=
        mul_le_mul_of_nonneg_left hL hc'.le
      linarith
    · -- fourth
      intro CT CN hCT hCN
      obtain ⟨M₄, h4⟩ := fourth_moment hχ κ C₀ C c D₁ D₂ Db hκ hC₀ hC hc hD₁ hD₂' hDb 1 one_pos
      obtain ⟨Mg, hMg, hg⟩ := sme_gate hcY hBY
      refine ⟨max (max M₄ Mg) (1 + CN / cY), fun M hM p hp => ?_⟩
      have hMg' : Mg ≤ M := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hM)
      have hM1 : 1 ≤ M := by linarith
      have hM0 : 0 < M := by linarith
      have hMC : 1 + CN / cY ≤ M := le_trans (le_max_right _ _) hM
      obtain ⟨-, hm2, -, hK9, -, -⟩ := hg M hMg' p.1.Y hp.1.2.1 hp.1.2.2
      have hK := sme_K_pos hM0 hcY hp.1.2.1
      have hCN0 : 0 ≤ CN := by linarith
      have hrow := sme_side_row hM1 hCT hCN hK9
      have h15 : 0 ≤ M ^ (1 / 5 : ℝ) := Real.rpow_nonneg hM0.le _
      obtain ⟨hN1, hN2⟩ := sme_refSide_bounds (CN := CN) (K := trialMass M / p.1.Y) hM1
        (by linarith)
      have : NeZero (refSide M CN (trialMass M / p.1.Y)) := p.1.nz
      have hLc : 1000 * cellSide M ≤ refSide M CN (trialMass M / p.1.Y) := by
        have h1 := sme_cellSide_le_two hM1
        have h2 := Real.add_one_le_exp (CN * (trialMass M / p.1.Y))
        have h3 : (1000 * cellSide M : ℝ) ≤ refSide M CN (trialMass M / p.1.Y) := by
          linarith
        exact_mod_cast h3
      have hKM : trialMass M / p.1.Y ≤ M / cY := div_le_div₀ hM0.le hm2 hcY hp.1.2.1
      have hlogN : Real.log (refSide M CN (trialMass M / p.1.Y)) ≤ M ^ (2 : ℝ) := by
        have hl2 : Real.log (refSide M CN (trialMass M / p.1.Y)) ≤
            Real.log 2 + CN * (trialMass M / p.1.Y) := by
          calc Real.log (refSide M CN (trialMass M / p.1.Y))
              ≤ Real.log (2 * Real.exp (CN * (trialMass M / p.1.Y))) :=
                Real.log_le_log (by linarith [Real.exp_pos (CN * (trialMass M / p.1.Y))]) hN2
            _ = _ := by rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]
        have hl1 : Real.log 2 ≤ 1 := by
          linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
        have hCK : CN * (trialMass M / p.1.Y) ≤ CN * (M / cY) :=
          mul_le_mul_of_nonneg_left hKM hCN0
        have hsq : 1 + CN * (M / cY) ≤ M ^ 2 := by
          have e1 : CN * (M / cY) = M * (CN / cY) := by ring
          rw [e1]
          nlinarith
        rw [Real.rpow_two]
        linarith
      have hfm := h4 M (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hM)) _
        (hadmS M CT CN p.1 hp.1.1 p.2 hp.2) (refSide M CN (trialMass M / p.1.Y))
        (dvd_mul_right _ _) hLc hlogN p.1.c₀
      refine le_trans (le_of_eq ?_) (hfm.trans (Real.exp_le_exp.2 ?_))
      · congr 1
        exact integral_congr_ae (ae_of_all _ fun w => sme_fourth_eq _)
      · simp only [physKS]
        linarith
    · -- terminal
      intro CT CN hCT _
      obtain ⟨M₀, h⟩ := Anderson2D.Native.ct_hg1 hχ κ C₀ C c D₁ D₂ Db hκ hC₀ hC hc hD₁ hD₂' hDb
      refine ⟨max M₀ 1, fun M hM p hp ncp hncp => ?_⟩
      have hM0 : 0 < M := lt_of_lt_of_le one_pos (le_trans (le_max_right _ _) hM)
      have hK : 0 ≤ trialMass M / p.1.Y := (sme_K_pos hM0 hcY hp.1.2.1).le
      have hN := sme_refSide_ne_zero (CN := CN) (K := trialMass M / p.1.Y) hM0
      have : NeZero (refSide M CN (trialMass M / p.1.Y)) := p.1.nz
      have hpass : 0 ≤ passTime M CT CN (trialMass M / p.1.Y) := by
        unfold passTime
        have h1 : (1 : ℝ) ≤ (refSide M CN (trialMass M / p.1.Y) : ℝ) :=
          sme_one_le_refSide hM0
        have h2 : 0 ≤ Real.log (10 * (refSide M CN (trialMass M / p.1.Y) : ℝ) ^ 2) :=
          Real.log_nonneg (by nlinarith)
        have h3 : 0 ≤ CT * (trialMass M / p.1.Y) := mul_nonneg (by linarith) hK
        positivity
      have hτ1 : Real.exp (-passTime M CT CN (trialMass M / p.1.Y)) ≤ 1 :=
        Real.exp_le_one_iff.2 (by linarith)
      exact h M (le_trans (le_max_left _ _) hM) _ (hadmS M CT CN p.1 hp.1.1 p.2 hp.2)
        (refSide M CN (trialMass M / p.1.Y)) (dvd_mul_right _ _) p.1.c₀ ncp hncp
        (Real.exp (-passTime M CT CN (trialMass M / p.1.Y))) (Real.exp_pos _) hτ1
        (CT * (trialMass M / p.1.Y)) (mul_nonneg (by linarith) hK)
  · -- band
    obtain ⟨Mg, hMg, hg⟩ := sme_gate hcY hBY
    refine ⟨Mg, fun M hM CN x hx => ?_⟩
    have hM0 : 0 < M := by linarith
    obtain ⟨hm1, hm2, -, -, -, -⟩ := hg M hM x.Y hx.2.1 hx.2.2
    have hY : 0 < x.Y := lt_of_lt_of_le hcY hx.2.1
    have hlog : 0 < Real.log M := Real.log_pos (by linarith)
    simp only [physKS]
    constructor
    · calc 1 / (2 * BY) * M / Real.log M = (M / 2) / (BY * Real.log M) := by
            field_simp
        _ ≤ trialMass M / x.Y := div_le_div₀ (by linarith) hm1 hY hx.2.2
    · calc trialMass M / x.Y ≤ M / cY := div_le_div₀ hM0.le hm2 hcY hx.2.1
        _ = 1 / cY * M := by ring
  · -- mass for every `(C_T, C_N)` and every law index
    intro CT CN
    refine ⟨Mm, fun M hM x hx ℓ hℓ => ?_⟩
    have : NeZero (refSide M CN (trialMass M / x.Y)) := x.nz
    exact hMm M hM _ (hadmS M CT CN x hx.1 ℓ hℓ) (refSide M CN (trialMass M / x.Y)) x.c₀ 1
      (Real.exp (-passTime M CT CN (trialMass M / x.Y)))

/-- Proposition 27 [ph:small] with (41.1) [ph:terminal] for the matched splitting. -/
theorem small_energy_split : SmallEnergySplit := by
  intro χ hχ κ C₀ C c D₁ Db C₀' C₁ L₁ hκ _ hC₀ hC hc hD₁ hDb h₁ h₂ hpath
  obtain ⟨D₂₀, hD₂₀, hphys⟩ :=
    phys_inputs_split hχ κ C₀ C c D₁ Db C₀' C₁ L₁ hκ hC₀ hC hc hD₁ hDb h₁ h₂ hpath
  refine ⟨D₂₀, hD₂₀, fun D₂ hD₂ cY BY hcY hBY Cin Cbox hCin hCbox ε₀ hε₀ => ?_⟩
  obtain ⟨c', hc', hX⟩ := hphys D₂ hD₂
  obtain ⟨hin, hband, hmass⟩ := hX cY BY hcY hBY
  obtain ⟨G₀, hG₀, hS⟩ := small_of_inputs'' hχ
  obtain ⟨CT, hCT, CN₀, hCN₀, hCN₂, hT⟩ := hS Cin Cbox 12 hCin hCbox (physXS χ D₁ D₂ Db)
    (physCof χ D₁ D₂ Db) physKS (physEpsS c') (physAdmS κ C₀ C c cY BY) physKcS _ _ hin hband
    (by positivity) (by positivity) hmass ε₀ hε₀
  refine ⟨CT, hCT, CN₀, hCN₀, hCN₂, fun CN hCN => ?_⟩
  obtain ⟨M₀, hM₀⟩ := hT CN hCN
  refine ⟨max M₀ 1, fun M hM cc hcc Y hY1 hY2 N _ hN c₀ => ?_⟩
  have hM0 : 0 < M := lt_of_lt_of_le one_pos (le_trans (le_max_right _ _) hM)
  subst hN
  let x : PhysInS M CN := ⟨cc, Y, c₀⟩
  obtain ⟨n₀, hn₀⟩ := hM₀ M (le_trans (le_max_left _ _) hM) x ⟨hcc, hY1, hY2⟩ trivial
  refine ⟨n₀, fun n hn hn1 hbud => ?_⟩
  obtain ⟨h₀, hh₀, hgr⟩ := hn₀ n hn
  have hK : 0 < trialMass M / Y := by
    have : 0 < M⁻¹ + etaF M := add_pos (inv_pos.2 hM0) (Real.exp_pos _)
    exact div_pos (inv_pos.2 this) (lt_of_lt_of_le hcY hY1)
  obtain ⟨ng, gr, hsg⟩ := exists_stageGrid (T := CT * (trialMass M / Y))
    (mul_pos (lt_of_lt_of_le one_pos hCT) hK) hh₀
  have h := hgr ng gr hsg
  -- at `C_T ≥ 1` the terminal fraction `min 1 e^{−passTime}` is `e^{−passTime}`
  have hpass : 0 ≤ passTime M CT CN (trialMass M / Y) := by
    unfold passTime
    have h1 : (1 : ℝ) ≤ (refSide M CN (trialMass M / Y) : ℝ) := sme_one_le_refSide hM0
    have h2 : 0 ≤ Real.log (10 * (refSide M CN (trialMass M / Y) : ℝ) ^ 2) :=
      Real.log_nonneg (by nlinarith)
    have h3 : 0 ≤ CT * (trialMass M / Y) := mul_nonneg (by linarith) hK.le
    positivity
  have hmin : min 1 (Real.exp (-passTime M CT CN (trialMass M / Y))) =
      Real.exp (-passTime M CT CN (trialMass M / Y)) :=
    min_eq_right (Real.exp_le_one_iff.2 (by linarith))
  have hbud' : BudgetHyp (stdExposed χ M D₁ D₂ Db
      (splitCell cc (markProb M) (min 1 (Real.exp (-passTime M CT CN (trialMass M / Y)))) n)
      (refSide M CN (trialMass M / Y)) c₀ fun _ => Measure.dirac (1, 0))
      (fun w => scatMatrix (torusHam (refSide M CN (trialMass M / Y)) w.1) w.2 cc.E 0) Cin Cbox
      (trialMass M / Y) 201 (Real.log M) ⌈Real.exp (trialMass M / Y)⌉₊ := by
    rw [hmin]
    exact hbud
  have hb : 1 ≤ n ∧ splitBudget (physXS χ D₁ D₂ Db) (physCof χ D₁ D₂ Db) physKS Cin Cbox
      M CT CN x n := ⟨hn1, hbud'⟩
  simp only [maskStage, hb, and_self, ite_true, splitStage, toStageObs, physKS] at h
  have h2 : TerminalHyp (Experiment.mk χ M D₁ D₂ Db
      (splitCell cc (markProb M) (min 1 (Real.exp (-passTime M CT CN (trialMass M / Y)))) n)
      (refSide M CN (trialMass M / Y)) c₀ n (Real.exp (-passTime M CT CN (trialMass M / Y))))
      (CT * (trialMass M / Y)) ε₀ := h
  rw [hmin] at h2
  exact h2

end MatchedPair

end Anderson2D.Variation
