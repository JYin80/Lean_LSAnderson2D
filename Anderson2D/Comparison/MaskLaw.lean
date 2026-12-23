module

public import Anderson2D.Comparison.Geometry
public import Anderson2D.Sampling.SpecAvg
public import Anderson2D.Transmission.TwoCut
public import Anderson2D.Transmission.DiskIntegral
public import Anderson2D.Transmission.Redheffer
public import Anderson2D.Scatter.Trace
public import Anderson2D.Boundary.Completion
public import Anderson2D.Boundary.Transmission
public import Anderson2D.Boundary.Angular

/-!
# Statuses, masks and the terminal mean of the comparison, §46.1

The strengths and shift laws of the copies of a marked cell, the statuses at a clock time and
the completed status, the statuses of the stages and of a mask with their exposed laws, the
probes and the masked transmission, the mean terminal energy of (41.1), the block energy, the
fixed constants and the setting of §46, with the translation invariance of the terminal mean,
the mean relative strength of a status and the sum of the strengths.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Complex Filter
open scoped ENNReal NNReal

noncomputable section

namespace Anderson2D.Comparison

open Anderson2D.Transmission Anderson2D.Transmission.Resonant Anderson2D.Boundary
  Anderson2D.Sampling

section Status

/-- The physical strength of piece `k` of a marked cell: `σ(1 - τ)/n` for each of the `n`
ordinary copies (`k < n`) and `στ` for the residual piece (§37.2.1). -/
def copyStrengths (σ τ : ℝ) (n k : ℕ) : ℝ := if k < n then σ * (1 - τ) / n else σ * τ

/-- The root strengths of a cell choice are the `n` ordinary copies and the residual piece. -/
def CopySplit {L : ℕ} (σ τ : ℝ) (n : ℕ) (cc : CellChoice L) : Prop :=
  cc.n = n + 1 ∧ ∀ k : Fin cc.n, (cc.b k : ℝ) = copyStrengths σ τ n k

/-- The truncated Cauchy shift law (37.3) of piece `k`. -/
def copyLaw (χ : ℝ → ℝ) (Astar σ τ : ℝ) (n k : ℕ) : Measure ℝ :=
  shiftLaw χ Astar (copyStrengths σ τ n k).toNNReal

/-- The status `(t, d)` of a marked cell at clock time `s`: over the closed set `A` of ordinary
copies, relative strength `t = τ + (1 - τ)(n - |A|)/n` and used shift `d = Σ_{k ∈ A} y_k`. -/
def clockStatus (χ : ℝ → ℝ) (Astar σ τ : ℝ) (n : ℕ) (s : ℝ) : Measure (ℝ × ℝ) :=
  ∑ A : Finset (Fin n), ENNReal.ofReal (clockWeight n s A) •
    (stateLaw (fun k : Fin n => copyLaw χ Astar σ τ n k) A).map
      fun y => (τ + (1 - τ) / n * ((n : ℝ) - A.card), ∑ k, y k)

/-- The completed status: relative strength `0` and the sum of the shifts of all `n + 1`
pieces. -/
def completeStatus (χ : ℝ → ℝ) (Astar σ τ : ℝ) (n : ℕ) : Measure (ℝ × ℝ) :=
  (Measure.pi fun k : Fin (n + 1) => copyLaw χ Astar σ τ n k).map
    fun y => ((0 : ℝ), ∑ k, y k)

variable {N : ℕ}

/-- The statuses of a stage of the two passes: time `T` on `A`, time `T + s` on `B`, completed
elsewhere (§46.1). -/
def stageStatus (χ : ℝ → ℝ) (M τ T : ℝ) (n : ℕ) (A B : Finset (Site N)) (s : ℝ) :
    Site N → Measure (ℝ × ℝ) := fun c =>
  if c ∈ A then clockStatus χ (shiftCut M) (markProb M) τ n T
  else if c ∈ B then clockStatus χ (shiftCut M) (markProb M) τ n (T + s)
  else completeStatus χ (shiftCut M) (markProb M) τ n

/-- The statuses of `S(P')`: time-`T` status on the mask `P'`, completed elsewhere. -/
def maskStatus (χ : ℝ → ℝ) (M τ T : ℝ) (n : ℕ) (P' : Finset (Site N)) :
    Site N → Measure (ℝ × ℝ) :=
  stageStatus χ M τ T n P' ∅ 0

/-- The exposed law of Lemma 24 at the statuses of a stage. -/
def stageLaw (χ : ℝ → ℝ) (M D₁ D₂ Db : ℝ) (cc : CellChoice (cellSide M)) (N : ℕ) [NeZero N]
    (c₀ : Site N) (τ T : ℝ) (n : ℕ) (A B : Finset (Site N)) (s : ℝ) : Measure (Sample N) :=
  stdExposed χ M D₁ D₂ Db cc N c₀ (stageStatus χ M τ T n A B s)

/-- The law of `S(P')` (§46.1). -/
def maskLaw (χ : ℝ → ℝ) (M D₁ D₂ Db : ℝ) (cc : CellChoice (cellSide M)) (N : ℕ) [NeZero N]
    (c₀ : Site N) (τ T : ℝ) (n : ℕ) (P' : Finset (Site N)) : Measure (Sample N) :=
  stdExposed χ M D₁ D₂ Db cc N c₀ (maskStatus χ M τ T n P')

end Status

section Matrices

variable {N : ℕ} [NeZero N]

/-- The probes of strength `γ` at `i` and `j`. -/
def probeVec (i j : Site N) (γ : ℝ) : Site N → ℝ := fun x => if x = i ∨ x = j then γ else 0

/-- The scattering matrix of a sample with the probes `γ` at `i, j` at energy `E`. -/
def probedScat (N : ℕ) [NeZero N] (E γ : ℝ) (i j : Site N) (w : Sample N) :
    Matrix (Site N) (Site N) ℂ :=
  scatMatrix (torusHam N w.1) (w.2 + probeVec i j γ) E 0

/-- `𝒯(P') = E ‖S(P')_{{i} ∪ P', j}‖_HS^{1/2}` with probes `γ = N^{-2}` (§46.1). -/
def transMask (χ : ℝ → ℝ) (M D₁ D₂ Db : ℝ) (cc : CellChoice (cellSide M)) (N : ℕ) [NeZero N]
    (c₀ : Site N) (τ T : ℝ) (n : ℕ) (i j : Site N) (P' : Finset (Site N)) : ℝ≥0∞ :=
  ∫⁻ w, ENNReal.ofReal ((∑ x ∈ insert i P',
      ‖probedScat N cc.E ((N : ℝ) ^ (-(2 : ℝ))) i j w x j‖ ^ 2) ^ (1 / 4 : ℝ))
    ∂maskLaw χ M D₁ D₂ Db cc N c₀ τ T n P'

/-- The mean energy `f̄(T) = V⁻¹ E d(T)` of §41 at the time-`T` product law, no probes. -/
def terminalMean (χ : ℝ → ℝ) (M D₁ D₂ Db : ℝ) (cc : CellChoice (cellSide M)) (N : ℕ)
    [NeZero N] (c₀ : Site N) (τ T : ℝ) (n : ℕ) : ℝ≥0∞ :=
  (ENNReal.ofReal ((N : ℝ) ^ 2))⁻¹ * ∫⁻ w, ENNReal.ofReal
    (transEnergy (scatMatrix (torusHam N w.1) w.2 cc.E 0))
    ∂maskLaw χ M D₁ D₂ Db cc N c₀ τ T n (candSet N (candPeriod M) c₀)

/-- The conclusion `f̄(T) ≤ ε₀` of (41.1). -/
def TerminalSmall (χ : ℝ → ℝ) (M D₁ D₂ Db : ℝ) (cc : CellChoice (cellSide M)) (N : ℕ)
    [NeZero N] (c₀ : Site N) (τ T : ℝ) (n : ℕ) (ε₀ : ℝ) : Prop :=
  terminalMean χ M D₁ D₂ Db cc N c₀ τ T n ≤ ENNReal.ofReal ε₀

end Matrices

/-- `A_R = ‖S_{R, Rᶜ}‖²_HS` for a symmetric matrix, as half the energy of the indicator of `R`
(§46.1.4). -/
def blockEnergy {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Matrix ι ι ℂ) (R : Finset ι) : ℝ :=
  dataEnergy S (fun x => if x ∈ R then 1 else 0) / 2

/-- The fixed constants of §46: a shift cutoff `χ` of (37.3), the constants of
Lemma 25 and of the cell law, and the constants of the incident estimate
(38.27) with its path hypothesis. -/
def CompConsts (χ : ℝ → ℝ) (κ C₀ C c D₁ Db C₀' C₁ : ℝ) (L₁ : ℕ) : Prop :=
  IsShiftCutoff χ ∧ 0 < κ ∧ 0 ≤ C₀ ∧ 0 < C ∧ 0 < c ∧ C₀ + 5 < D₁ ∧ 4 ≤ Db ∧
    5 * Db + 3 ≤ C₀' ∧ 2 * C₀ + D₁ + 4 ≤ C₀' ∧ ShellPathHyp (1 / 100) C₀' (κ / 4) 6 C₁ L₁

/-- The setting of §46 at `M`, `Y`, `C_T`, `C_N`: an admissible cell choice whose root
strengths are `n` ordinary copies and a residual piece, the reference side
`N = P_* ⌈e^{C_N K}/P_*⌉`, the time `T = C_T K` and `τ = e^{-s_*}`, `K = 𝔪/Y`. -/
def CompSetting (κ C₀ C c M Y CT CN τ T : ℝ) (cc : CellChoice (cellSide M)) (n N : ℕ) : Prop :=
  CellAdmissible κ C₀ C c M cc ∧ 1 ≤ n ∧ CopySplit (markProb M) τ n cc ∧
    N = refSide M CN (trialMass M / Y) ∧ T = CT * (trialMass M / Y) ∧
    τ = Real.exp (-passTime M CT CN (trialMass M / Y))

section ClockHelpers

/-- A shift cutoff of (37.3) [ph:shift] takes values in `[0, 1]`. -/
private theorem mask_chi_mem {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) (y : ℝ) :
    0 ≤ χ y ∧ χ y ≤ 1 := by
  have hz : ∀ y, 1 < |y| → χ y = 0 := hχ.2.2.2.2
  have habs : χ |y| = χ y := by
    rcases le_or_gt 0 y with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_neg h, hχ.1]
  rw [← habs]
  have h0 : (0 : ℝ) ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.2 le_rfl
  have ha : |y| ∈ Set.Ici (0 : ℝ) := abs_nonneg y
  have h2 : |y| + 2 ∈ Set.Ici (0 : ℝ) := by simp only [Set.mem_Ici]; positivity
  constructor
  · have := hχ.2.2.1 ha h2 (by linarith)
    rw [hz _ (by rw [abs_of_nonneg (by simp only [Set.mem_Ici] at h2; exact h2)]; linarith
      [abs_nonneg y])] at this
    exact this
  · have := hχ.2.2.1 h0 ha (abs_nonneg y)
    rwa [hχ.2.2.2.1 0 (by norm_num)] at this

/-- The Cauchy law centred at `0` charges every interval `[-t, t]` with `t > 0`. -/
private theorem mask_cauchy_Icc_ne {t : ℝ} (ht : 0 < t) (b : ℝ≥0) :
    cauchyMeasure 0 b (Set.Icc (-t) t) ≠ 0 := by
  rcases eq_or_ne b 0 with hb | hb
  · subst hb
    rw [cauchyMeasure_zero_scale, Measure.dirac_apply' _ measurableSet_Icc,
      Set.indicator_of_mem (show (0 : ℝ) ∈ Set.Icc (-t) t from ⟨by linarith, ht.le⟩)]
    simp
  · rw [cauchyMeasure_of_scale_ne_zero 0 hb, Ne, withDensity_apply_eq_zero'
      (measurable_cauchyPDF 0 b).aemeasurable]
    have : {x : ℝ | cauchyPDF 0 b x ≠ 0} ∩ Set.Icc (-t) t = Set.Icc (-t) t := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, and_iff_right_iff_imp]
      intro _
      rw [cauchyPDF_def, Ne, ENNReal.ofReal_eq_zero, not_le]
      exact cauchyPDF_pos 0 hb x
    rw [this, Real.volume_Icc]
    simp [ht]

/-- The law `ν_b` of (37.3) [ph:shift] with cutoff `A > 0` is a probability measure. -/
private theorem mask_shiftLaw_prob {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) {A : ℝ} (hA : 0 < A)
    (b : ℝ≥0) : IsProbabilityMeasure (shiftLaw χ A b) := by
  have hne : ((cauchyMeasure 0 b).withDensity fun y => ENNReal.ofReal (χ (y / A))) Set.univ ≠
      0 := by
    intro h0
    have h1 := measure_mono_null (Set.subset_univ (Set.Icc (-(A / 2)) (A / 2))) h0
    rw [withDensity_apply _ measurableSet_Icc,
      setLIntegral_congr_fun measurableSet_Icc (g := fun _ => 1) (fun y hy => by
        simp only
        rw [hχ.2.2.2.1 (y / A) (by
          rw [abs_div, abs_of_pos hA, div_le_iff₀ hA]
          have := abs_le.2 ⟨hy.1, hy.2⟩
          linarith), ENNReal.ofReal_one])] at h1
    simp only [lintegral_const, one_mul, Measure.restrict_apply MeasurableSet.univ,
      Set.univ_inter] at h1
    exact mask_cauchy_Icc_ne (by linarith) b h1
  have hnt : ((cauchyMeasure 0 b).withDensity fun y => ENNReal.ofReal (χ (y / A))) Set.univ ≠
      ⊤ := by
    rw [withDensity_apply _ MeasurableSet.univ]
    refine ne_top_of_le_ne_top (b := ∫⁻ _ in Set.univ, 1 ∂(cauchyMeasure 0 b)) (by simp) ?_
    refine lintegral_mono fun y => ?_
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (mask_chi_mem hχ _).2
  refine ⟨?_⟩
  unfold shiftLaw
  simp only [smul_apply, smul_eq_mul]
  exact ENNReal.inv_mul_cancel hne hnt

/-- The law `ν_b` of (37.3) [ph:shift] has finite total mass for every cutoff. -/
private theorem mask_shiftLaw_finite (χ : ℝ → ℝ) (A : ℝ) (b : ℝ≥0) :
    IsFiniteMeasure (shiftLaw χ A b) := by
  unfold shiftLaw
  simp only
  set μ := (cauchyMeasure 0 b).withDensity fun y => ENNReal.ofReal (χ (y / A)) with hμ
  by_cases h0 : μ Set.univ = 0
  · have : μ = 0 := Measure.measure_univ_eq_zero.1 h0
    rw [this, smul_zero]
    infer_instance
  · by_cases ht : μ Set.univ = ⊤
    · rw [ht, ENNReal.inv_top, zero_smul]
      infer_instance
    · refine ⟨?_⟩
      simp only [smul_apply, smul_eq_mul]
      exact ENNReal.mul_lt_top (ENNReal.inv_lt_top.2 (pos_iff_ne_zero.2 h0))
        (lt_top_iff_ne_top.2 ht)

/-- The status laws of a marked cell have finite total mass for every cutoff. -/
private theorem mask_clockStatus_finite (χ : ℝ → ℝ) (Astar σ τ : ℝ) (n : ℕ) (s : ℝ) :
    IsFiniteMeasure (clockStatus χ Astar σ τ n s) := by
  have hν : ∀ k : Fin n, IsFiniteMeasure (copyLaw χ Astar σ τ n k) := fun k =>
    mask_shiftLaw_finite _ _ _
  have hst : ∀ A : Finset (Fin n),
      IsFiniteMeasure (stateLaw (fun k : Fin n => copyLaw χ Astar σ τ n k) A) := fun A => by
    unfold stateLaw
    have : ∀ a : Fin n, IsFiniteMeasure (if a ∈ A then copyLaw χ Astar σ τ n a
        else Measure.dirac (0 : ℝ)) := by
      intro a
      split_ifs <;> infer_instance
    infer_instance
  unfold clockStatus
  have : ∀ A : Finset (Fin n), IsFiniteMeasure (ENNReal.ofReal (clockWeight n s A) •
      (stateLaw (fun k : Fin n => copyLaw χ Astar σ τ n k) A).map
        fun y => (τ + (1 - τ) / n * ((n : ℝ) - A.card), ∑ k, y k)) := fun A => by
    have := hst A
    exact ⟨by
      simp only [smul_apply, smul_eq_mul]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩
  infer_instance

end ClockHelpers

section Placement

/-- The plane points of the cell slots have both coordinates in `[-(10 L + 1), 10 L + 1]`. -/
private theorem mask_slotPlane_bound {Lc : ℕ} (hLc : 1 ≤ Lc) (s : CellSlot Lc) :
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
private theorem mask_slotPlane_injective {Lc : ℕ} (hLc : 1 ≤ Lc) :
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
private theorem mask_castHom_val {L P : ℕ} [NeZero L] (hPL : P ∣ L) (a : ZMod L) :
    ZMod.castHom hPL (ZMod P) a = (a.val : ZMod P) := by
  rw [ZMod.castHom_apply, ZMod.cast_eq_val]

/-- A candidate has the same residue modulo `P` as the base candidate in each coordinate. -/
private theorem mask_candSet_residue {L P : ℕ} [NeZero L] (hPL : P ∣ L) {c₀ z : Site L}
    (hz : z ∈ candSet L P c₀) :
    ZMod.castHom hPL (ZMod P) z.1 = ZMod.castHom hPL (ZMod P) c₀.1 ∧
      ZMod.castHom hPL (ZMod P) z.2 = ZMod.castHom hPL (ZMod P) c₀.2 := by
  simp only [candSet, Finset.mem_filter, Finset.mem_univ, true_and] at hz
  obtain ⟨h1, h2⟩ := hz
  refine ⟨?_, ?_⟩
  · rw [← sub_eq_zero, ← map_sub, mask_castHom_val, ZMod.natCast_eq_zero_iff]
    exact h1
  · rw [← sub_eq_zero, ← map_sub, mask_castHom_val, ZMod.natCast_eq_zero_iff]
    exact h2

/-- The placement of the cells of the candidates `c₀ + (P ℤ)²` on the torus of side `L` is
injective when `P = 100 L_c` divides `L`. -/
private theorem mask_placement_injective {L Lc P : ℕ} [NeZero L] (hLc : 1 ≤ Lc)
    (hP : P = 100 * Lc) (hPL : P ∣ L) (c₀ : Site L) :
    Function.Injective fun p : candSet L P c₀ × CellSlot Lc =>
      cellEmb L (p.1 : Site L) (slotPlane Lc p.2) := by
  rintro ⟨⟨c, hc⟩, s⟩ ⟨⟨c', hc'⟩, s'⟩ h
  simp only [cellEmb] at h
  obtain ⟨hc1, hc2⟩ := mask_candSet_residue hPL hc
  obtain ⟨hc1', hc2'⟩ := mask_candSet_residue hPL hc'
  have hb := mask_slotPlane_bound hLc s
  have hb' := mask_slotPlane_bound hLc s'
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
  rw [mask_slotPlane_injective hLc hs]

end Placement

section Translate

variable {L : ℕ} [NeZero L]

/-- The translation `z ↦ z + v` of the torus of side `L`. -/
def mask_shift (v : Site L) : Site L ≃ Site L := (Equiv.subRight v).symm

/-- The candidates `c₀ + (P ℤ)²` and `c₁ + (P ℤ)²` correspond under the translation by
`c₁ - c₀`. -/
theorem mask_candSet_shift (P : ℕ) (c₀ c₁ z : Site L) :
    z ∈ candSet L P c₀ ↔ mask_shift (c₁ - c₀) z ∈ candSet L P c₁ := by
  simp only [candSet, Finset.mem_filter, Finset.mem_univ, true_and, mask_shift,
    Equiv.subRight_symm_apply, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub]
  have h1 : z.1 + (c₁.1 - c₀.1) - c₁.1 = z.1 - c₀.1 := by ring
  have h2 : z.2 + (c₁.2 - c₀.2) - c₁.2 = z.2 - c₀.2 := by ring
  rw [h1, h2]

/-- The translation by `c₁ - c₀` as a bijection from the candidates at `c₀` to those at `c₁`. -/
def mask_candEquiv (P : ℕ) (c₀ c₁ : Site L) : candSet L P c₀ ≃ candSet L P c₁ :=
  Equiv.subtypeEquiv (mask_shift (c₁ - c₀)) (mask_candSet_shift P c₀ c₁)

/-- The relabelling of the independent cell and street variables by the translation from the
candidates at `c₀` to those at `c₁`. -/
def mask_stateEquiv (Lc P : ℕ) (c₀ c₁ : Site L) :
    ((candSet L P c₀ → (Bool × CellCoord Lc) × (ℝ × ℝ)) × (Site L → ℝ)) ≃ᵐ
      ((candSet L P c₁ → (Bool × CellCoord Lc) × (ℝ × ℝ)) × (Site L → ℝ)) :=
  MeasurableEquiv.prodCongr
    (MeasurableEquiv.arrowCongr' (mask_candEquiv P c₀ c₁) (MeasurableEquiv.refl _))
    (MeasurableEquiv.arrowCongr' (mask_shift (c₁ - c₀)) (MeasurableEquiv.refl _))

/-- The translation by `v` of a sample (potential, strength). -/
def mask_sampleEquiv (v : Site L) :
    ((Site L → ℝ) × (Site L → ℝ)) ≃ᵐ ((Site L → ℝ) × (Site L → ℝ)) :=
  MeasurableEquiv.prodCongr (MeasurableEquiv.arrowCongr' (mask_shift v) (MeasurableEquiv.refl ℝ))
    (MeasurableEquiv.arrowCongr' (mask_shift v) (MeasurableEquiv.refl ℝ))

private theorem mask_cellEmb_add {l : ℕ} [NeZero l] (c v : Site l) (x : Plane) :
    cellEmb l (c + v) x = cellEmb l c x + v := by
  unfold cellEmb
  abel

private theorem mask_cellEmb_sub {l : ℕ} [NeZero l] (c v : Site l) (x : Plane) :
    cellEmb l (c - v) x = cellEmb l c x - v := by
  unfold cellEmb
  abel

/-- The placement of the cells commutes with the translation of the candidates, once the
placement at the target candidates is injective. -/
private theorem mask_exposedMap_shift {Lc P : ℕ} (c₀ c₁ : Site L) (σ : ℝ)
    (hinj : Function.Injective fun p : candSet L P c₁ × CellSlot Lc =>
      cellEmb L (p.1 : Site L) (slotPlane Lc p.2))
    (w : (candSet L P c₀ → (Bool × CellCoord Lc) × (ℝ × ℝ)) × (Site L → ℝ)) :
    exposedMap L Lc P c₁ σ (mask_stateEquiv Lc P c₀ c₁ w) =
      mask_sampleEquiv (c₁ - c₀) (exposedMap L Lc P c₀ σ w) := by
  classical
  set v := c₁ - c₀ with hv
  have hΨ1 : ∀ c, (mask_stateEquiv Lc P c₀ c₁ w).1 c = w.1 ((mask_candEquiv P c₀ c₁).symm c) :=
    fun c => rfl
  have hΨ2 : ∀ z, (mask_stateEquiv Lc P c₀ c₁ w).2 z = w.2 (z - v) := fun z => rfl
  have hR1 : ∀ (x : (Site L → ℝ) × (Site L → ℝ)) z, (mask_sampleEquiv v x).1 z = x.1 (z - v) :=
    fun _ _ => rfl
  have hR2 : ∀ (x : (Site L → ℝ) × (Site L → ℝ)) z, (mask_sampleEquiv v x).2 z = x.2 (z - v) :=
    fun _ _ => rfl
  have hCe : ∀ c : candSet L P c₀, ((mask_candEquiv P c₀ c₁ c : candSet L P c₁) : Site L) = c + v :=
    fun c => rfl
  have hCs : ∀ c : candSet L P c₁, (((mask_candEquiv P c₀ c₁).symm c : candSet L P c₀) : Site L) =
      c - v := fun c => rfl
  refine Prod.ext (funext fun z => ?_) (funext fun z => ?_)
  · unfold exposedMap
    dsimp only
    simp only [hΨ1, hΨ2, hR1]
    by_cases h : ∃ p : candSet L P c₀ × CellSlot Lc,
        cellEmb L (p.1 : Site L) (slotPlane Lc p.2) = z - v
    · have h' : ∃ p : candSet L P c₁ × CellSlot Lc,
          cellEmb L (p.1 : Site L) (slotPlane Lc p.2) = z := by
        refine ⟨(mask_candEquiv P c₀ c₁ h.choose.1, h.choose.2), ?_⟩
        simp only [hCe, mask_cellEmb_add, h.choose_spec]
        abel
      have hc : h'.choose = (mask_candEquiv P c₀ c₁ h.choose.1, h.choose.2) := by
        refine hinj ?_
        simp only [hCe, mask_cellEmb_add, h'.choose_spec, h.choose_spec]
        abel
      rw [dite_eq_left h, dite_eq_left h']
      simp only [hc, Equiv.symm_apply_apply]
    · have h' : ¬ ∃ p : candSet L P c₁ × CellSlot Lc,
          cellEmb L (p.1 : Site L) (slotPlane Lc p.2) = z := by
        rintro ⟨p, hp⟩
        refine h ⟨((mask_candEquiv P c₀ c₁).symm p.1, p.2), ?_⟩
        simp only [hCs, mask_cellEmb_sub, hp]
      rw [dite_eq_right h, dite_eq_right h']
  · unfold exposedMap
    dsimp only
    simp only [hΨ1, hR2]
    have hz : z ∈ candSet L P c₁ ↔ z - v ∈ candSet L P c₀ := by
      rw [mask_candSet_shift P c₀ c₁ (z - v)]
      simp [mask_shift, hv]
    by_cases hz1 : z ∈ candSet L P c₁
    · have hz0 : z - v ∈ candSet L P c₀ := hz.1 hz1
      rw [dite_eq_left hz1, dite_eq_left hz0]
      have : (mask_candEquiv P c₀ c₁).symm ⟨z, hz1⟩ = ⟨z - v, hz0⟩ := rfl
      simp only [this]
    · have hz0 : z - v ∉ candSet L P c₀ := fun h => hz1 (hz.2 h)
      rw [dite_eq_right hz1, dite_eq_right hz0]

/-- The exposed law at the candidates `c₁ + (P ℤ)²` is the translate by `c₁ - c₀` of the exposed
law at `c₀ + (P ℤ)²` when the statuses at the candidates agree, once the placement at the
target candidates is injective. -/
private theorem mask_exposedLaw_shift {Lc P : ℕ} (c₀ c₁ : Site L) (M σ : ℝ)
    (hinj : Function.Injective fun p : candSet L P c₁ × CellSlot Lc =>
      cellEmb L (p.1 : Site L) (slotPlane Lc p.2))
    (μ : Measure (Bool × CellCoord Lc)) [SigmaFinite μ] (ν : Measure (ℝ × ℝ))
    [IsFiniteMeasure ν] (st₀ st₁ : Site L → Measure (ℝ × ℝ))
    (h₀ : ∀ c ∈ candSet L P c₀, st₀ c = ν) (h₁ : ∀ c ∈ candSet L P c₁, st₁ c = ν) :
    exposedLaw L Lc P c₁ M σ μ st₁ =
      (exposedLaw L Lc P c₀ M σ μ st₀).map (mask_sampleEquiv (c₁ - c₀)) := by
  have hκ : SigmaFinite (cellStateLaw μ ν) := by
    unfold cellStateLaw
    infer_instance
  have e0 : (Measure.pi fun c : candSet L P c₀ => cellStateLaw μ (st₀ c)) =
      Measure.pi fun _ : candSet L P c₀ => cellStateLaw μ ν := by
    congr 1
    funext c
    rw [h₀ c c.property]
  have e1 : (Measure.pi fun c : candSet L P c₁ => cellStateLaw μ (st₁ c)) =
      Measure.pi fun _ : candSet L P c₁ => cellStateLaw μ ν := by
    congr 1
    funext c
    rw [h₁ c c.property]
  have hΨ : MeasurePreserving (mask_stateEquiv Lc P c₀ c₁)
      ((Measure.pi fun _ : candSet L P c₀ => cellStateLaw μ ν).prod
        (Measure.pi fun _ : Site L => gaussianReal 0 (Real.toNNReal M⁻¹)))
      ((Measure.pi fun _ : candSet L P c₁ => cellStateLaw μ ν).prod
        (Measure.pi fun _ : Site L => gaussianReal 0 (Real.toNNReal M⁻¹))) := by
    refine MeasurePreserving.prod ?_ ?_
    · exact measurePreserving_arrowCongr' (fun _ => cellStateLaw μ ν)
        (fun _ => cellStateLaw μ ν) (mask_candEquiv P c₀ c₁) (MeasurableEquiv.refl _)
        (fun _ => MeasurePreserving.id _)
    · exact measurePreserving_arrowCongr' (fun _ => gaussianReal 0 (Real.toNNReal M⁻¹))
        (fun _ => gaussianReal 0 (Real.toNNReal M⁻¹)) (mask_shift (c₁ - c₀))
        (MeasurableEquiv.refl _) (fun _ => MeasurePreserving.id _)
  unfold exposedLaw
  rw [e0, e1, ← hΨ.map_eq, Measure.map_map (exposedMap_measurable L Lc P c₁ σ)
    (mask_stateEquiv Lc P c₀ c₁).measurable, Measure.map_map (mask_sampleEquiv (c₁ - c₀)).measurable
    (exposedMap_measurable L Lc P c₀ σ)]
  congr 1
  funext w
  exact mask_exposedMap_shift c₀ c₁ σ hinj w

end Translate

section MatrixShift

variable {N : ℕ} [NeZero N]

/-- The torus hopping is invariant under translation of both indices. -/
private theorem mask_hopping_shift (v x y : Site N) :
    hopping N (x - v) (y - v) = hopping N x y := by
  have k1 : ∀ a : Site N, (y - v = x - v + a ↔ y = x + a) := fun a => by
    rw [sub_add_eq_add_sub, sub_left_inj]
  have k2 : ∀ a : Site N, (y - v = x - v - a ↔ y = x - a) := fun a => by
    rw [sub_right_comm, sub_left_inj]
  simp only [hopping, Matrix.of_apply, k1, k2]

/-- The torus Hamiltonian of a translated potential is the translated Hamiltonian. -/
private theorem mask_torusHam_shift (V : Site N → ℝ) (v : Site N) :
    torusHam N (fun z => V (z - v)) =
      (torusHam N V).submatrix (Equiv.subRight v) (Equiv.subRight v) := by
  ext x y
  simp only [torusHam, Matrix.add_apply, Matrix.map_apply, Matrix.submatrix_apply,
    Matrix.diagonal_apply, Equiv.subRight_apply, mask_hopping_shift, sub_left_inj]

/-- The scattering matrix of a translated potential and strength vector is the translated
scattering matrix. -/
private theorem mask_scat_shift (V a : Site N → ℝ) (E : ℝ) (v : Site N) :
    scatMatrix (torusHam N (fun z => V (z - v))) (fun z => a (z - v)) E 0 =
      (scatMatrix (torusHam N V) a E 0).submatrix (Equiv.subRight v) (Equiv.subRight v) := by
  have hH := mask_torusHam_shift V v
  set e := Equiv.subRight v with he
  have hadd : ∀ A B : Matrix (Site N) (Site N) ℂ,
      (A + B).submatrix e e = A.submatrix e e + B.submatrix e e := fun A B => rfl
  have hsub : ∀ A B : Matrix (Site N) (Site N) ℂ,
      (A - B).submatrix e e = A.submatrix e e - B.submatrix e e := fun A B => rfl
  have hsmul : ∀ (c : ℂ) (A : Matrix (Site N) (Site N) ℂ),
      (c • A).submatrix e e = c • A.submatrix e e := fun c A => rfl
  have hone : (1 : Matrix (Site N) (Site N) ℂ).submatrix e e = 1 := Matrix.submatrix_one_equiv e
  have hdiag : ∀ d : Site N → ℂ, (Matrix.diagonal d).submatrix e e =
      Matrix.diagonal (fun x => d (e x)) := fun d => Matrix.submatrix_diagonal_equiv d e
  have hmap : ∀ A : Matrix (Site N) (Site N) ℝ, (A.map fun t => (t : ℂ)).submatrix e e =
      (A.submatrix e e).map fun t => (t : ℂ) := fun A => rfl
  have harg : scatArg (torusHam N (fun z => V (z - v))) (fun z => a (z - v)) E 0 =
      (scatArg (torusHam N V) a E 0).submatrix e e := by
    unfold scatArg
    rw [hH]
    simp only [hsub, hsmul, hone, hmap, hdiag]
    rfl
  have hD : Matrix.diagonal (fun x => ((Real.sqrt ((fun z => a (z - v)) x) : ℝ) : ℂ)) =
      (Matrix.diagonal (fun x => ((Real.sqrt (a x) : ℝ) : ℂ))).submatrix e e := by
    rw [hdiag]
    rfl
  unfold scatMatrix
  rw [scatResolvent_eq, scatResolvent_eq, harg, Matrix.inv_submatrix_equiv, hD, hadd, hsmul, hone,
    Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]

/-- `cos` and `sin` of the angle of a sum of residues are those of the sum of the angles. -/
private theorem mask_angle_add (u w : ZMod N) :
    Real.cos (2 * Real.pi * ((u + w).val : ℝ) / N) =
        Real.cos (2 * Real.pi * (u.val : ℝ) / N + 2 * Real.pi * (w.val : ℝ) / N) ∧
      Real.sin (2 * Real.pi * ((u + w).val : ℝ) / N) =
        Real.sin (2 * Real.pi * (u.val : ℝ) / N + 2 * Real.pi * (w.val : ℝ) / N) := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  have h := Nat.mod_add_div (u.val + w.val) N
  have hv : ((u + w).val : ℝ) =
      (u.val : ℝ) + (w.val : ℝ) - N * (((u.val + w.val) / N : ℕ) : ℝ) := by
    rw [ZMod.val_add]
    have := congrArg (Nat.cast (R := ℝ)) h
    push_cast at this ⊢
    linarith
  have : 2 * Real.pi * ((u + w).val : ℝ) / N =
      (2 * Real.pi * (u.val : ℝ) / N + 2 * Real.pi * (w.val : ℝ) / N) -
        (((u.val + w.val) / N : ℕ) : ℝ) * (2 * Real.pi) := by
    rw [hv]
    field_simp
  rw [this]
  exact ⟨Real.cos_sub_nat_mul_two_pi _ _, Real.sin_sub_nat_mul_two_pi _ _⟩

/-- Rotating both angles by `c` preserves the squared chord between the two unit vectors. -/
private theorem mask_chord_rotate (a b c : ℝ) :
    (Real.cos (a + c) - Real.cos (b + c)) ^ 2 + (Real.sin (a + c) - Real.sin (b + c)) ^ 2 =
      (Real.cos a - Real.cos b) ^ 2 + (Real.sin a - Real.sin b) ^ 2 := by
  simp only [Real.cos_add, Real.sin_add]
  linear_combination ((Real.cos a - Real.cos b) ^ 2 + (Real.sin a - Real.sin b) ^ 2) *
    Real.sin_sq_add_cos_sq c

/-- The squared doubled chord distance is invariant under translation of the torus. -/
private theorem mask_chordSq_sub (x y v : Site N) : chordSq N (x - v) (y - v) = chordSq N x y := by
  have key : chordSq N ((x - v) + v) ((y - v) + v) = chordSq N (x - v) (y - v) := by
    unfold chordSq
    simp only [Prod.fst_add, Prod.snd_add]
    rw [(mask_angle_add (x - v).1 v.1).1, (mask_angle_add (x - v).1 v.1).2,
      (mask_angle_add (y - v).1 v.1).1, (mask_angle_add (y - v).1 v.1).2,
      (mask_angle_add (x - v).2 v.2).1, (mask_angle_add (x - v).2 v.2).2,
      (mask_angle_add (y - v).2 v.2).1, (mask_angle_add (y - v).2 v.2).2]
    have h1 := mask_chord_rotate (2 * Real.pi * ((x - v).1.val : ℝ) / N)
      (2 * Real.pi * ((y - v).1.val : ℝ) / N) (2 * Real.pi * (v.1.val : ℝ) / N)
    have h2 := mask_chord_rotate (2 * Real.pi * ((x - v).2.val : ℝ) / N)
      (2 * Real.pi * ((y - v).2.val : ℝ) / N) (2 * Real.pi * (v.2.val : ℝ) / N)
    congr 1
    linarith
  rw [sub_add_cancel, sub_add_cancel] at key
  exact key.symm

/-- The transmission energy of a translated matrix equals that of the matrix. -/
private theorem mask_transEnergy_shift (S : Matrix (Site N) (Site N) ℂ) (v : Site N) :
    transEnergy (S.submatrix (Equiv.subRight v) (Equiv.subRight v)) = transEnergy S := by
  unfold transEnergy
  have h1 : ∀ i j : Site N,
      ‖(S.submatrix (Equiv.subRight v) (Equiv.subRight v) - 1) i j‖ ^ 2 * chordSq N i j =
        ‖(S - 1) (i - v) (j - v)‖ ^ 2 * chordSq N (i - v) (j - v) := by
    intro i j
    rw [mask_chordSq_sub]
    congr 3
    have : (1 : Matrix (Site N) (Site N) ℂ) =
        (1 : Matrix (Site N) (Site N) ℂ).submatrix (Equiv.subRight v) (Equiv.subRight v) :=
      (Matrix.submatrix_one_equiv _).symm
    conv_lhs => rw [this]
    rfl
  simp only [h1]
  rw [← Equiv.sum_comp (Equiv.subRight v)
    (fun i => ∑ j : Site N, ‖(S - 1) i j‖ ^ 2 * chordSq N i j)]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact Equiv.sum_comp (Equiv.subRight v)
    (fun j => ‖(S - 1) (i - v) j‖ ^ 2 * chordSq N (i - v) j)

end MatrixShift

/-- Translation of the candidate grid preserves the mean energy of (41.1), for `0 < M` and
`P_* ∣ N`. -/
theorem terminalMean_translate (χ : ℝ → ℝ) (M D₁ D₂ Db : ℝ) (cc : CellChoice (cellSide M))
    (N : ℕ) [NeZero N] (hM : 0 < M) (hP : candPeriod M ∣ N) (c₀ c₁ : Site N) (τ T : ℝ)
    (n : ℕ) :
    terminalMean χ M D₁ D₂ Db cc N c₀ τ T n = terminalMean χ M D₁ D₂ Db cc N c₁ τ T n := by
  have hLc : 1 ≤ cellSide M := Nat.one_le_iff_ne_zero.2
    (Nat.ceil_pos.2 (Real.rpow_pos_of_pos hM _)).ne'
  have hinj : Function.Injective fun p : candSet N (candPeriod M) c₁ × CellSlot (cellSide M) =>
      cellEmb N (p.1 : Site N) (slotPlane (cellSide M) p.2) :=
    mask_placement_injective hLc rfl hP c₁
  have : IsFiniteMeasure (clockStatus χ (shiftCut M) (markProb M) τ n T) :=
    mask_clockStatus_finite _ _ _ _ _ _
  have : SigmaFinite (stdCellLaw χ M D₁ D₂ Db cc) := by
    unfold stdCellLaw cellLaw
    infer_instance
  have hlaw : maskLaw χ M D₁ D₂ Db cc N c₁ τ T n (candSet N (candPeriod M) c₁) =
      (maskLaw χ M D₁ D₂ Db cc N c₀ τ T n (candSet N (candPeriod M) c₀)).map
        (mask_sampleEquiv (c₁ - c₀)) := by
    unfold maskLaw stdExposed
    refine mask_exposedLaw_shift c₀ c₁ M (markProb M) hinj _
      (clockStatus χ (shiftCut M) (markProb M) τ n T) _ _ ?_ ?_
    · intro c hc
      simp [maskStatus, stageStatus, hc]
    · intro c hc
      simp [maskStatus, stageStatus, hc]
  unfold terminalMean
  rw [hlaw, lintegral_map_equiv]
  congr 1
  refine lintegral_congr fun w => ?_
  symm
  change ENNReal.ofReal (transEnergy (scatMatrix (torusHam N fun z => w.1 (z - (c₁ - c₀)))
      (fun z => w.2 (z - (c₁ - c₀))) cc.E 0)) =
    ENNReal.ofReal (transEnergy (scatMatrix (torusHam N w.1) w.2 cc.E 0))
  rw [mask_scat_shift, mask_transEnergy_shift]

/-- The status law at time `s ≥ 0` is a probability measure with mean relative strength
`τ + (1 - τ) e^{-s}` (§46.1.2). -/
theorem clockStatus_mean {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) {Astar σ τ : ℝ} (hA : 0 < Astar)
    (hσ : 0 < σ) (hτ0 : 0 ≤ τ) (hτ1 : τ < 1) {n : ℕ} (hn : 1 ≤ n) {s : ℝ} (hs : 0 ≤ s) :
    IsProbabilityMeasure (clockStatus χ Astar σ τ n s) ∧
      ∫ p, p.1 ∂clockStatus χ Astar σ τ n s = τ + (1 - τ) * Real.exp (-s) := by
  have hν : ∀ k : Fin n, IsProbabilityMeasure (copyLaw χ Astar σ τ n k) := fun k =>
    mask_shiftLaw_prob hχ hA _
  have hw : ∀ A : Finset (Fin n), 0 ≤ clockWeight n s A := fun A => by
    have h1 : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    unfold clockWeight
    exact mul_nonneg (pow_nonneg (by linarith) _) (pow_nonneg (Real.exp_pos _).le _)
  have hsum : ∑ A : Finset (Fin n), clockWeight n s A = 1 := by
    have := Fin.sum_pow_mul_eq_add_pow (n := n) (1 - Real.exp (-s)) (Real.exp (-s))
    simpa [clockWeight] using this
  set f : Finset (Fin n) → (Fin n → ℝ) → ℝ × ℝ := fun A y =>
    (τ + (1 - τ) / n * ((n : ℝ) - A.card), ∑ k, y k) with hf
  have hfm : ∀ A, Measurable (f A) := fun A =>
    measurable_const.prodMk (Finset.measurable_sum _ fun k _ => measurable_pi_apply k)
  have hpr : ∀ A, IsProbabilityMeasure (stateLaw (fun k : Fin n => copyLaw χ Astar σ τ n k) A) :=
    fun A => mixture_stateLaw_isProb _ A
  have hmap : ∀ A, IsProbabilityMeasure
      ((stateLaw (fun k : Fin n => copyLaw χ Astar σ τ n k) A).map (f A)) := fun A =>
    inferInstance
  constructor
  · refine ⟨?_⟩
    unfold clockStatus
    rw [_root_.sum_apply]
    simp only [smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun A _ => hw A), hsum, ENNReal.ofReal_one]
  · have hint : ∀ A ∈ (Finset.univ : Finset (Finset (Fin n))), Integrable (fun p : ℝ × ℝ => p.1)
        (ENNReal.ofReal (clockWeight n s A) •
          (stateLaw (fun k : Fin n => copyLaw χ Astar σ τ n k) A).map (f A)) := by
      intro A _
      refine Integrable.smul_measure ?_ ENNReal.ofReal_ne_top
      refine (integrable_map_measure measurable_fst.aestronglyMeasurable
        (hfm A).aemeasurable).2 ?_
      exact integrable_const _
    unfold clockStatus
    rw [integral_finsetSum_measure hint]
    have key : ∀ A : Finset (Fin n), ∫ p, p.1 ∂(ENNReal.ofReal (clockWeight n s A) •
        (stateLaw (fun k : Fin n => copyLaw χ Astar σ τ n k) A).map (f A)) =
        clockWeight n s A * (τ + (1 - τ) / n * ((n : ℝ) - A.card)) := by
      intro A
      rw [integral_smul_measure,
        integral_map (hfm A).aemeasurable measurable_fst.aestronglyMeasurable,
        ENNReal.toReal_ofReal (hw A)]
      simp [hf]
    rw [Finset.sum_congr rfl fun A _ => key A]
    exact mean_strength n hn τ s

end Anderson2D.Comparison
