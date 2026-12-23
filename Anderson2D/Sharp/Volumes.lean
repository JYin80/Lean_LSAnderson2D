module

public import Anderson2D.MainDefs
public import Anderson2D.Transmission.Params
public import Anderson2D.Scales

/-!
# Volumes, excess variance and the observation table

The observations and host volumes of (23.1) [sharp:volumes] and (23.2) [sharp:reserve], and the
observation table of Section 2.4 [sec:map] at the observation and marking times.
-/

@[expose] public section

noncomputable section

namespace Anderson2D.Sharp

/-- `D^x` with `D = M^{10^{-4}}` (Section 24 [sec:regrade]). -/
def dPow (M x : ℝ) : ℝ := Transmission.transD M ^ x

/-- The two observations of (23.1) [sharp:volumes]. -/
inductive Obs where
  /-- The spectral estimate with coefficient `b` and window center `E`: `P = b K_E`. -/
  | spectral (b E : ℝ)
  /-- Transmission: `P = M D^{-.00005}`. -/
  | transmission

/-- The spectral coefficient is at least `b`; the transmission observation always qualifies. -/
def Obs.CoeffGe (b : ℝ) : Obs → Prop
  | .spectral b' _ => b ≤ b'
  | .transmission => True

/-- The volume parameter `P` of (23.1) [sharp:volumes]. -/
def volP : Obs → ℝ → ℝ
  | .spectral b E, M => b * scale M E
  | .transmission, M => Transmission.transP M

/-- The host side `L_* = P_*⌈M^4 e^{64P}/P_*⌉`, `P_* = 100⌈M^{1/5}⌉`, of Proposition 19
[prop:sharp] and Section 11.1 before (11.1) [intro:units]. -/
def hostSide (o : Obs) (M : ℝ) : ℕ :=
  Transmission.candPeriod M *
    ⌈M ^ 4 * Real.exp (64 * volP o M) / (Transmission.candPeriod M : ℝ)⌉₊

/-- The host volume `V_* = L_*^2` of Proposition 19 [prop:sharp]. -/
def hostVol (o : Obs) (M : ℝ) : ℕ := hostSide o M ^ 2

/-- `p = 1 + log V_*` of Proposition 19 [prop:sharp]. -/
def logVol (o : Obs) (M : ℝ) : ℝ := 1 + Real.log (hostVol o M)

/-- The excess variance `η_f` of (23.2) [sharp:reserve]: `V_*^{-3/4}` for the spectral
estimate and `e^{-128P}` for transmission. -/
def excessVar : Obs → ℝ → ℝ
  | .spectral b E, M => ((hostVol (.spectral b E) M : ℕ) : ℝ) ^ (-(3 / 4) : ℝ)
  | .transmission, M => Transmission.etaF M

/-- The trial mass `𝔪 = (M^{-1} + η_f)^{-1}` of (23.2) [sharp:reserve]. -/
def trialMassOf (o : Obs) (M : ℝ) : ℝ := (M⁻¹ + excessVar o M)⁻¹

/-- The marking variance `r = e^{-P/Λ}` of transmission (Section 2.4 [sec:map]). -/
def markVar (M : ℝ) : ℝ := Real.exp (-(Transmission.transP M / Real.log M))

/-- The unused variance at observation of the table of Section 2.4 [sec:map]: `η_f`, resp.
`η_f + r`. -/
def unusedVar : Obs → ℝ → ℝ
  | .spectral b E, M => excessVar (.spectral b E) M
  | .transmission, M => excessVar .transmission M + markVar M

/-- The translated time `log(1/(𝔪 Y η_f))` at which the remaining physical variance
`e^{-t}/(Y𝔪)` equals `η_f` (Section 23, matching the physical variance). -/
def obsTime (o : Obs) (M Y : ℝ) : ℝ :=
  Real.log (1 / (trialMassOf o M * Y * excessVar o M))

/-- The translated time at which the remaining physical variance equals `η_f + r`
(transmission, Section 2.4 [sec:map]; `i` of (40.2) [ct:times]). -/
def markTime (M Y : ℝ) : ℝ :=
  Real.log (1 / (trialMassOf .transmission M * Y * unusedVar .transmission M))

/-- The general trial mass is the transmission trial mass on the transmission row. -/
theorem trialMassOf_transmission (M : ℝ) :
    trialMassOf .transmission M = Transmission.trialMass M := by
  rfl

/-- `L_* ≥ 1`, `P_* ∣ L_*` and `L_*` is even, for `M > 0`. -/
theorem hostSide_props (o : Obs) {M : ℝ} (hM : 0 < M) :
    1 ≤ hostSide o M ∧ Transmission.candPeriod M ∣ hostSide o M ∧ Even (hostSide o M) := by
  have hc : 1 ≤ Transmission.cellSide M :=
    Nat.one_le_ceil_iff.mpr (Real.rpow_pos_of_pos hM _)
  have hP : 100 ≤ Transmission.candPeriod M := by
    unfold Transmission.candPeriod
    omega
  have hPpos : (0 : ℝ) < (Transmission.candPeriod M : ℝ) := by
    exact_mod_cast (by omega : 0 < Transmission.candPeriod M)
  have hx : 0 < M ^ 4 * Real.exp (64 * volP o M) / (Transmission.candPeriod M : ℝ) := by
    positivity
  have hk : 1 ≤ ⌈M ^ 4 * Real.exp (64 * volP o M) / (Transmission.candPeriod M : ℝ)⌉₊ :=
    Nat.one_le_ceil_iff.mpr hx
  have hPeven : Even (Transmission.candPeriod M) :=
    ⟨50 * Transmission.cellSide M, by unfold Transmission.candPeriod; ring⟩
  refine ⟨?_, Dvd.intro _ rfl, ?_⟩
  · unfold hostSide
    exact le_trans (by omega) (Nat.le_mul_of_pos_right _ hk)
  · unfold hostSide
    exact hPeven.mul_right _

private theorem excessVar_pos (o : Obs) {M : ℝ} (hM : 0 < M) : 0 < excessVar o M := by
  cases o with
  | spectral b E =>
    have h1 : 1 ≤ hostSide (.spectral b E) M := (hostSide_props (.spectral b E) hM).1
    have hx : (0 : ℝ) < ((hostVol (.spectral b E) M : ℕ) : ℝ) := by
      unfold hostVol
      push_cast
      have : (0 : ℝ) < (hostSide (.spectral b E) M : ℝ) := by
        exact_mod_cast (by omega : 0 < hostSide (.spectral b E) M)
      positivity
    exact Real.rpow_pos_of_pos hx _
  | transmission => exact Real.exp_pos _

private theorem trialMassOf_pos (o : Obs) {M : ℝ} (hM : 0 < M) : 0 < trialMassOf o M := by
  have := excessVar_pos o hM
  unfold trialMassOf
  positivity

/-- Row V1: `-log η_f = (3/2) log L_*` for the spectral estimate. -/
theorem neg_log_excessVar_spectral (b E : ℝ) {M : ℝ} (hM : 0 < M) :
    -Real.log (excessVar (.spectral b E) M) =
      3 / 2 * Real.log (hostSide (.spectral b E) M) := by
  have h1 : 1 ≤ hostSide (.spectral b E) M := (hostSide_props (.spectral b E) hM).1
  have hpos : (0 : ℝ) < (hostSide (.spectral b E) M : ℝ) := by
    exact_mod_cast (by omega : 0 < hostSide (.spectral b E) M)
  have hx : (0 : ℝ) < ((hostVol (.spectral b E) M : ℕ) : ℝ) := by
    unfold hostVol
    push_cast
    positivity
  simp only [excessVar]
  rw [Real.log_rpow hx]
  unfold hostVol
  push_cast
  rw [Real.log_pow]
  push_cast
  ring

/-- The table of Section 2.4 [sec:map] at the observation time: exposed variance
`γ - γ e^{-t}/Y = M^{-1}` with `γ = 𝔪^{-1}`. -/
theorem exposed_at_obsTime (o : Obs) {M Y : ℝ} (hM : 0 < M) (hY : 0 < Y) :
    (trialMassOf o M)⁻¹ - (trialMassOf o M)⁻¹ * Real.exp (-obsTime o M Y) / Y = M⁻¹ := by
  have hg : 0 < trialMassOf o M := trialMassOf_pos o hM
  have he : 0 < excessVar o M := excessVar_pos o hM
  have harg : 0 < 1 / (trialMassOf o M * Y * excessVar o M) := by positivity
  have hexp : Real.exp (-obsTime o M Y) = trialMassOf o M * Y * excessVar o M := by
    unfold obsTime
    rw [Real.exp_neg, Real.exp_log harg]
    field_simp
  have hinv : (trialMassOf o M)⁻¹ = M⁻¹ + excessVar o M := by
    unfold trialMassOf
    rw [inv_inv]
  rw [hexp]
  have : (trialMassOf o M)⁻¹ * (trialMassOf o M * Y * excessVar o M) / Y = excessVar o M := by
    field_simp
  rw [this, hinv]
  ring

/-- The table of Section 2.4 [sec:map] at the marking time of transmission: exposed variance
`M^{-1} - r`. -/
theorem exposed_at_markTime {M Y : ℝ} (hM : 1 < M) (hY : 0 < Y) :
    (trialMassOf .transmission M)⁻¹ -
        (trialMassOf .transmission M)⁻¹ * Real.exp (-markTime M Y) / Y =
      M⁻¹ - markVar M := by
  have hM0 : 0 < M := by linarith
  have hg : 0 < trialMassOf .transmission M := trialMassOf_pos .transmission hM0
  have he : 0 < excessVar .transmission M := excessVar_pos .transmission hM0
  have hr : 0 < markVar M := Real.exp_pos _
  have hu : 0 < unusedVar .transmission M := by
    simp only [unusedVar]
    positivity
  have harg : 0 < 1 / (trialMassOf .transmission M * Y * unusedVar .transmission M) := by
    positivity
  have hexp : Real.exp (-markTime M Y) =
      trialMassOf .transmission M * Y * unusedVar .transmission M := by
    unfold markTime
    rw [Real.exp_neg, Real.exp_log harg]
    field_simp
  have hinv : (trialMassOf .transmission M)⁻¹ = M⁻¹ + excessVar .transmission M := by
    unfold trialMassOf
    rw [inv_inv]
  rw [hexp]
  have : (trialMassOf .transmission M)⁻¹ *
      (trialMassOf .transmission M * Y * unusedVar .transmission M) / Y =
      unusedVar .transmission M := by
    field_simp
  rw [this, hinv]
  simp only [unusedVar]
  ring

end Anderson2D.Sharp
