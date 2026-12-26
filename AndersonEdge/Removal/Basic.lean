module

public import Anderson2D.Profiles.GridBridge
public import Anderson2D.Variation.VectorData

/-!
# The removal experiment for an arbitrary initial law

The removal process of §44.3 on the torus of contacts of side `N`, for an arbitrary law of a real
symmetric matrix and of strengths in `{0, σ}`: the state after a set of closures, the mean at a
deterministic time, the energy `f̄(s)`, the closing mean `μ_i`, and the clock grid with its centre
averages and scores (§54). The bulk experiment is a special case. The second part has the facts on
mass, time and measurability that every estimate of §§54–56 uses.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Complex Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace AndersonEdge

open Anderson2D Anderson2D.Variation
open Anderson2D.Transmission Anderson2D.Sampling Anderson2D.Boundary Anderson2D.Clock
open Anderson2D.Grid Anderson2D.Transmission.Resonant

/-! ### The experiment -/

/-- A removal experiment on the contact torus of side `N` (§44.3): a random real matrix and random
strengths, `ncp` ordinary pieces per contact and the residual fraction `τ`. -/
structure Removal where
  /-- The cutoff of one independent shift. -/
  χ : ℝ → ℝ
  /-- The aperture scale `A_*`. -/
  Astar : ℝ
  /-- The strength `σ` of a mark. -/
  sig : ℝ
  /-- The energy. -/
  E : ℝ
  /-- The side of the torus of contacts. -/
  N : ℕ
  /-- The side is positive. -/
  [nz : NeZero N]
  /-- The sample space of the matrix and of the strengths. -/
  Ω : Type
  /-- The measurable sets of the sample space. -/
  [mΩ : MeasurableSpace Ω]
  /-- The law of the sample. -/
  law : Measure Ω
  /-- The real matrix on the contacts. -/
  ham : Ω → Matrix (Site N) (Site N) ℝ
  /-- The strengths of the contacts. -/
  str : Ω → Site N → ℝ
  /-- The number of ordinary pieces per contact. -/
  ncp : ℕ
  /-- The residual fraction `τ`. -/
  τ : ℝ

namespace Removal

attribute [instance] Removal.nz Removal.mΩ

variable (e : Removal)

/-- The labels `(x, k)` of the pieces. -/
abbrev Lab : Type := Site e.N × Fin e.ncp

/-- The number of labels. -/
abbrev m : ℕ := Fintype.card e.Lab

/-- The labels as clock indices. -/
def lab : e.Lab ≃ Fin e.m := Fintype.equivFin e.Lab

/-- The closed labels of a clock set. -/
def closed (A : Finset (Fin e.m)) : Finset e.Lab := A.map e.lab.symm.toEmbedding

/-- The law of one shift in units of `σ`: Cauchy scale `β = (1 − τ)/n_cp`, cutoff `A_*/σ`. -/
def shift : Measure ℝ := shiftLaw e.χ (e.Astar / e.sig) (copyBeta e.τ e.ncp).toNNReal

/-- The scattering matrix `S(A, y)` of the sample `w` after the closures `A` with shifts `y`. -/
def state (w : e.Ω) (A : Finset (Fin e.m)) (y : Fin e.m → ℝ) :
    Matrix (Site e.N) (Site e.N) ℂ :=
  physCopyState (e.ham w) (e.str w) e.τ (e.closed A) (y ∘ e.lab) e.E

/-- The remaining strengths `a_x = σ_x t_x`. -/
def absorb (w : e.Ω) (A : Finset (Fin e.m)) : Site e.N → ℝ :=
  physAbsorb (e.str w) e.τ (e.closed A)

/-- The current inverse `G`. -/
def resolvent (w : e.Ω) (A : Finset (Fin e.m)) (y : Fin e.m → ℝ) :
    Matrix (Site e.N) (Site e.N) ℂ :=
  scatResolvent (physHam (e.ham w) (e.str w) (e.closed A) (y ∘ e.lab)) (e.absorb w A) e.E 0

/-- The mean of a state function at the deterministic time `s`. -/
def mean (G : e.Ω → Finset (Fin e.m) → (Fin e.m → ℝ) → ℝ) (s : ℝ) : ℝ :=
  ∫ w, clockMix (fun _ => e.shift) (G w) s ∂e.law

/-- The mean energy `f̄(s) = V⁻¹ E d(s)`. -/
def energy (s : ℝ) : ℝ :=
  ((e.N : ℝ) ^ 2)⁻¹ * e.mean (fun w A y => transEnergy (e.state w A y)) s

/-- `𝔣 = sup_{s ≤ T} f̄(s)`. -/
def fsup (T : ℝ) : ℝ := sSup (e.energy '' Set.Icc 0 T)

/-- The mean `μ_i` of the update coefficient of one closing piece at `i`, zero when none is
open. -/
def copyMean (w : e.Ω) (A : Finset (Fin e.m)) (y : Fin e.m → ℝ) (i : Site e.N) : ℂ :=
  if 0 < openCount (e.closed A) i then
    closeMean e.shift (copyBeta e.τ e.ncp)
      (1 + (copyP e.τ (e.closed A) i : ℂ) * (e.state w A y - 1) i i)
  else 0

/-- The matrix `S(0)` before every closure. -/
def initial (w : e.Ω) : Matrix (Site e.N) (Site e.N) ℂ := scatMatrix (e.ham w) (e.str w) e.E 0

/-- The hypotheses on the law that §§54–56 use, as a class: mass at most one, measurability,
symmetry of the matrix, strengths in `{0, σ}`, and positive scales. -/
class IsRegular : Prop where
  /-- The law has mass at most one. -/
  mass : e.law Set.univ ≤ 1
  /-- The entries of the matrix are measurable. -/
  meas_ham : ∀ x y, Measurable fun w => e.ham w x y
  /-- The strengths are measurable. -/
  meas_str : ∀ x, Measurable fun w => e.str w x
  /-- The matrix is symmetric. -/
  symm : ∀ w, (e.ham w)ᵀ = e.ham w
  /-- Almost surely every strength is `0` or `σ`. -/
  marks : ∀ᵐ w ∂e.law, ∀ x, e.str w x = 0 ∨ e.str w x = e.sig
  /-- The mark strength is positive. -/
  sig_pos : 0 < e.sig
  /-- The aperture scale is positive. -/
  astar_pos : 0 < e.Astar

/-- The angular input (54.2) [eq:C1] at accuracy `ε` on `[0, T]`, with response `κ_c` and
threshold `q`: `κ_c/(q A_*) ≤ ε` and `E Σ_i (|μ_i| + 1{κ_c |G_ii| ≤ q}) d_i ≤ ε E d(s)`. -/
def Incident (κc q ε T : ℝ) : Prop :=
  κc / (q * e.Astar) ≤ ε ∧ ∀ s ∈ Set.Icc 0 T,
    e.mean (fun w A y => ∑ i, (‖e.copyMean w A y i‖ +
        if κc * ‖e.resolvent w A y i i‖ ≤ q then 1 else 0) * siteEnergy (e.state w A y) i) s ≤
      ε * e.mean (fun w A y => transEnergy (e.state w A y)) s

/-! ### The clock grid -/

/-- The grid sample space: sample and clock seeds on `n + 1` nodes. -/
abbrev GridΩ (n : ℕ) : Type := e.Ω × ClockSpace (Fin 1) n e.m

/-- The joint law of the sample and the grid clocks. -/
def gridLaw (hν : IsProbabilityMeasure e.shift) {n : ℕ} (g : GridNodes n) :
    Measure (e.GridΩ n) :=
  haveI : ∀ _ : Fin e.m, IsProbabilityMeasure e.shift := fun _ => hν
  e.law.prod (clockMeasure (ι := Fin 1) g fun _ => e.shift)

/-- The scattering matrix at node `j`. -/
def nodeS {n : ℕ} (ω : e.GridΩ n) (j : ℕ) : Matrix (Site e.N) (Site e.N) ℂ :=
  e.state ω.1 (clockRung ω.2 j) (clockY ω.2 j)

/-- The closed labels at node `j`. -/
def nodeA {n : ℕ} (ω : e.GridΩ n) (j : ℕ) : Finset e.Lab := e.closed (clockRung ω.2 j)

/-- The centre average `⟨H⟩ = V⁻¹ ∫_y E[1_{𝒜_y} H_y]` of §54.4. -/
def cAvg (hν : IsProbabilityMeasure e.shift) {n : ℕ} (g : GridNodes n)
    (𝒜 : ℝ × ℝ → Set (e.GridΩ n)) (H : ℝ × ℝ → e.GridΩ n → ℝ) : ℝ :=
  ((e.N : ℝ) ^ 2)⁻¹ * ∫ y in torusBox e.N, ∫ ω, (𝒜 y).indicator (H y) ω ∂e.gridLaw hν g

/-- `∫_0^{s_j} ⟨H(s)⟩ ds` on the grid. -/
def cInt (hν : IsProbabilityMeasure e.shift) {n : ℕ} (g : GridNodes n)
    (𝒜 : ℝ × ℝ → Set (e.GridΩ n)) (H : ℕ → ℝ × ℝ → e.GridΩ n → ℝ) (j : ℕ) : ℝ :=
  ∑ k ∈ Finset.range j, clockStep g k * e.cAvg hν g 𝒜 (H k)

/-- The mean squared step `e_i = d_i/α_i` for the chord data. -/
def physE (S : Matrix (Site e.N) (Site e.N) ℂ) (i : Site e.N) : ℝ :=
  rowEn (scatW S) (siteVec e.N) i / scatAlpha S i

open scoped Classical in
/-- The score of §54.5 at node `j` for the threshold curve `r`: one when `e_i ≥ r²`, otherwise
decaying at rate `C₅` from the last visit, zero without a visit. -/
def gridScore {n : ℕ} (g : GridNodes n) (C₅ : ℝ) (r : ℝ → ℝ) (ω : e.GridΩ n) (j : ℕ)
    (i : Site e.N) : ℝ :=
  if ∃ k ≤ j, r (clockTime g k) ^ 2 ≤ e.physE (e.nodeS ω k) i then
    Real.exp (-(C₅ * (clockTime g j - clockTime g (Nat.findGreatest
      (fun k => r (clockTime g k) ^ 2 ≤ e.physE (e.nodeS ω k) i) j))))
  else 0

/-- The compensated process of a state functional that is frozen on every step. -/
def gridMart {n : ℕ} (g : GridNodes n)
    (Φ : ℕ → e.GridΩ n → Finset (Fin e.m) → (Fin e.m → ℝ) → ℝ) (j : ℕ) (ω : e.GridΩ n) : ℝ :=
  ∑ k ∈ Finset.range j, (Φ k ω (clockRung ω.2 (k + 1)) (clockY ω.2 (k + 1)) -
    Φ k ω (clockRung ω.2 k) (clockY ω.2 k) - clockStep g k *
      clockGen (fun _ => e.shift) (fun A y _ => Φ k ω A y) (clockRung ω.2 k) (clockY ω.2 k) 0)

end Removal

/-! ### Auxiliary facts -/

section ShiftLawFacts

variable {χ : ℝ → ℝ}

/-- A shift cutoff takes values in `[0, 1]`. -/
private theorem rm_chi_mem (hχ : IsShiftCutoff χ) (y : ℝ) : 0 ≤ χ y ∧ χ y ≤ 1 := by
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
private theorem rm_cauchy_Icc_ne {t : ℝ} (ht : 0 < t) (b : ℝ≥0) :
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

/-- The truncated Cauchy law of one shift (§44.3 [inw:38.3]) is a probability law for every
cutoff. -/
private theorem rm_shiftLaw_prob (hχ : IsShiftCutoff χ) (A : ℝ) (b : ℝ≥0) :
    IsProbabilityMeasure (shiftLaw χ A b) := by
  have hne : ((cauchyMeasure 0 b).withDensity fun y => ENNReal.ofReal (χ (y / A))) Set.univ ≠
      0 := by
    intro h0
    rcases eq_or_ne A 0 with hA | hA
    · rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h0
      simp only [hA, div_zero, hχ.2.2.2.1 0 (by norm_num), ENNReal.ofReal_one,
        lintegral_const, one_mul, measure_univ] at h0
      exact one_ne_zero h0
    have hA' : 0 < |A| := abs_pos.2 hA
    have h1 := measure_mono_null (Set.subset_univ (Set.Icc (-(|A| / 2)) (|A| / 2))) h0
    rw [withDensity_apply _ measurableSet_Icc,
      setLIntegral_congr_fun measurableSet_Icc (g := fun _ => 1) (fun y hy => by
        simp only
        rw [hχ.2.2.2.1 (y / A) (by
          rw [abs_div, div_le_iff₀ hA']
          have := abs_le.2 ⟨hy.1, hy.2⟩
          linarith), ENNReal.ofReal_one])] at h1
    simp only [lintegral_const, one_mul, Measure.restrict_apply MeasurableSet.univ,
      Set.univ_inter] at h1
    exact rm_cauchy_Icc_ne (by linarith) b h1
  have hnt : ((cauchyMeasure 0 b).withDensity fun y => ENNReal.ofReal (χ (y / A))) Set.univ ≠
      ⊤ := by
    rw [withDensity_apply _ MeasurableSet.univ]
    refine ne_top_of_le_ne_top (b := ∫⁻ _ in Set.univ, 1 ∂(cauchyMeasure 0 b)) (by simp) ?_
    refine lintegral_mono fun y => ?_
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (rm_chi_mem hχ _).2
  refine ⟨?_⟩
  unfold shiftLaw
  simp only [smul_apply, smul_eq_mul]
  exact ENNReal.inv_mul_cancel hne hnt

end ShiftLawFacts

section StateMeas

variable {α : Type*} [MeasurableSpace α]

/-- The determinant of a measurably parametrised complex matrix is measurable. -/
private theorem rm_meas_det {ι : Type*} [Fintype ι] [DecidableEq ι] (M : α → Matrix ι ι ℂ)
    (hM : ∀ i j, Measurable fun t => M t i j) : Measurable fun t => (M t).det := by
  simp only [Matrix.det_apply']
  refine Finset.measurable_sum _ fun σ _ => ?_
  refine Measurable.mul measurable_const ?_
  exact Finset.measurable_prod _ fun i _ => hM _ _

/-- The entries of the inverse of a measurably parametrised complex matrix are measurable. -/
private theorem rm_meas_inv {ι : Type*} [Fintype ι] [DecidableEq ι] (M : α → Matrix ι ι ℂ)
    (hM : ∀ i j, Measurable fun t => M t i j) (i j : ι) : Measurable fun t => (M t)⁻¹ i j := by
  simp only [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
  refine Measurable.mul (rm_meas_det M hM).inv ?_
  simp only [Matrix.adjugate_apply]
  refine rm_meas_det _ fun a b => ?_
  by_cases h : a = j
  · simp [Matrix.updateRow_apply, h]
  · simp only [Matrix.updateRow_apply, h, ite_false]
    exact hM a b

variable {N : ℕ} [NeZero N]

/-- The entries of the scattering matrix are measurable in the parameters
of the Hamiltonian and of the strengths. -/
private theorem rm_meas_scat (H : α → Matrix (Site N) (Site N) ℝ) (a : α → Site N → ℝ)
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
  have hG := rm_meas_inv _ hA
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

end StateMeas

section ClockMeas

variable {m n : ℕ}

/-- The seed of node `k` is measurable for the past of every node `j ≥ k`. -/
private theorem rm_seed_meas {j k : ℕ} (h : k ≤ j) :
    Measurable[clockPast (Fin 1) n m j] fun ω : ClockSpace (Fin 1) n m => clockSeedAt ω k := by
  unfold clockSeedAt
  by_cases hk : k < n + 1
  · simp only [dite_eq_left hk]
    exact measurable_iff_comap_le.2
      (le_sup_of_le_left (le_iSup₂_of_le (⟨k, hk⟩ : Fin (n + 1)) h le_rfl))
  · simp only [dite_eq_right hk]
    exact measurable_const

/-- The coin of copy `a` on step `i` is measurable for the past of every node `j > i`. -/
private theorem rm_coin_meas {i j : ℕ} (h : i < j) (a : Fin m) :
    Measurable[clockPast (Fin 1) n m j] fun ω : ClockSpace (Fin 1) n m => clockCoin ω i a :=
  (measurable_pi_apply a).comp
    (measurable_fst.comp (rm_seed_meas (Nat.succ_le_of_lt h)))

/-- Membership of copy `a` in the rung set at node `i` is an event of the past of every node
`j ≥ i`. -/
private theorem rm_mem_rung_meas {i j : ℕ} (h : i ≤ j) (a : Fin m) :
    MeasurableSet[clockPast (Fin 1) n m j]
      {ω : ClockSpace (Fin 1) n m | a ∈ clockRung ω i} := by
  have hunion : {ω : ClockSpace (Fin 1) n m | a ∈ clockRung ω i} =
      ⋃ k, ⋃ (_ : k < i), (fun ω : ClockSpace (Fin 1) n m => clockCoin ω k a) ⁻¹' {true} := by
    ext ω
    simp [clockRung]
  rw [hunion]
  exact MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun hk =>
    rm_coin_meas (hk.trans_le h) a (measurableSet_singleton true)

/-- The shift of copy `a` at node `j` is the sum over the earlier steps of the shift drawn at its
closure. -/
private theorem rm_shift_eq_sum (ω : ClockSpace (Fin 1) n m) (j : ℕ) (a : Fin m) :
    clockY ω j a = ∑ i ∈ Finset.range j,
      if clockCoin ω i a = true ∧ a ∉ clockRung ω i then (clockSeedAt ω (i + 1)).2 a else 0 := by
  induction j with
  | zero => simp [clockY, clockRung]
  | succ j ih =>
    rw [Finset.sum_range_succ, ← ih]
    have hsucc : a ∈ clockRung ω (j + 1) ↔ a ∈ clockRung ω j ∨ clockCoin ω j a = true := by
      simp only [clockRung, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, hi, hc⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hlt | rfl
        · exact Or.inl ⟨i, hlt, hc⟩
        · exact Or.inr hc
      · rintro (⟨i, hi, hc⟩ | hc)
        · exact ⟨i, Nat.lt_succ_of_lt hi, hc⟩
        · exact ⟨j, Nat.lt_succ_self j, hc⟩
    by_cases h : a ∈ clockRung ω j
    · rw [ite_eq_right fun hc => hc.2 h, add_zero]
      unfold clockY
      rw [ite_eq_left h, ite_eq_left (hsucc.2 (Or.inl h))]
    · have hzero : clockY ω j a = 0 := ite_eq_right h
      rw [hzero, zero_add]
      unfold clockY
      by_cases hc : clockCoin ω j a = true
      · rw [ite_eq_left (show _ ∧ _ from ⟨hc, h⟩), ite_eq_left (hsucc.2 (Or.inr hc))]
        have hex : ∃ i, clockCoin ω i a = true := ⟨j, hc⟩
        have hfind : Nat.find hex = j := by
          refine (Nat.find_eq_iff hex).2 ⟨hc, fun i hi hci => h ?_⟩
          exact Finset.mem_filter.2 ⟨Finset.mem_univ _, i, hi, hci⟩
        unfold clockShift
        rw [dite_eq_left hex, hfind]
      · have hterm : ¬(clockCoin ω j a = true ∧ a ∉ clockRung ω j) := fun h' => hc h'.1
        have hmem : a ∉ clockRung ω (j + 1) := fun h' => (hsucc.1 h').elim h hc
        rw [ite_eq_right hterm, ite_eq_right hmem]

/-- The shifts of the rung copies at node `j` are measurable for the past of node `j`. -/
private theorem rm_y_meas (j : ℕ) :
    Measurable[clockPast (Fin 1) n m j] fun ω : ClockSpace (Fin 1) n m => clockY ω j := by
  let := clockPast (Fin 1) n m j
  refine Measurable.of_eval fun a => ?_
  rw [funext fun ω : ClockSpace (Fin 1) n m => rm_shift_eq_sum ω j a]
  refine Finset.measurable_sum _ fun i hi => ?_
  have hij : i < j := Finset.mem_range.1 hi
  refine Measurable.ite ?_ ((measurable_pi_apply a).comp
    (measurable_snd.comp (rm_seed_meas (Nat.succ_le_of_lt hij)))) measurable_const
  exact (rm_coin_meas hij a (measurableSet_singleton true)).inter
    (rm_mem_rung_meas hij.le a).compl

/-- The node times are nondecreasing in the node index. -/
private theorem rm_time_mono (g : GridNodes n) : Monotone (clockTime g) := by
  intro j j' h
  unfold clockTime
  by_cases hj' : j' ≤ n
  · rw [dite_eq_left (h.trans hj'), dite_eq_left hj']
    exact g.strictMono.monotone (Fin.mk_le_mk.2 h)
  · rw [dite_eq_right hj']
    by_cases hj : j ≤ n
    · rw [dite_eq_left hj]; exact g.strictMono.monotone (Fin.le_last _)
    · rw [dite_eq_right hj]

/-- The steps of a grid are nonnegative. -/
private theorem rm_step_nonneg (g : GridNodes n) (k : ℕ) : 0 ≤ clockStep g k :=
  sub_nonneg.2 (rm_time_mono g (Nat.le_succ k))

end ClockMeas

section GridMeas

/-- A state function that is jointly measurable in the sample and the shifts for every closed
set is measurable on the grid sample at every node. -/
private theorem rm_grid_meas (e : Removal) {n : ℕ} {β : Type*} [AddCommMonoid β]
    [MeasurableSpace β] [MeasurableAdd₂ β]
    {G : e.Ω → Finset (Fin e.m) → (Fin e.m → ℝ) → β}
    (hG : ∀ A, Measurable fun p : e.Ω × (Fin e.m → ℝ) => G p.1 A p.2) (k : ℕ) :
    Measurable fun ω : e.GridΩ n => G ω.1 (clockRung ω.2 k) (clockY ω.2 k) := by
  have hsum : (fun ω : e.GridΩ n => G ω.1 (clockRung ω.2 k) (clockY ω.2 k)) =
      fun ω => ∑ A : Finset (Fin e.m),
        if clockRung ω.2 k = A then G ω.1 A (clockY ω.2 k) else 0 := by
    funext ω
    rw [Finset.sum_ite_eq Finset.univ (clockRung ω.2 k) fun A => G ω.1 A (clockY ω.2 k),
      ite_eq_left (Finset.mem_univ _)]
  rw [hsum]
  have hY : Measurable fun ω : ClockSpace (Fin 1) n e.m => clockY ω k :=
    (rm_y_meas k).mono (gridPast_le k) le_rfl
  refine Finset.measurable_sum _ fun A _ => ?_
  refine Measurable.ite ?_ ((hG A).comp (measurable_fst.prodMk (hY.comp measurable_snd)))
    measurable_const
  have hinter : {ω : e.GridΩ n | clockRung ω.2 k = A} =
      Prod.snd ⁻¹' ⋂ a, {ω : ClockSpace (Fin 1) n e.m | a ∈ clockRung ω k ↔ a ∈ A} := by
    ext ω
    simp [Finset.ext_iff]
  rw [hinter]
  refine measurable_snd (MeasurableSet.iInter fun a => ?_)
  have hm := gridPast_le k _ (rm_mem_rung_meas (n := n) (m := e.m) le_rfl a)
  by_cases ha : a ∈ A
  · simpa only [ha, iff_true] using hm
  · simpa only [ha, iff_false, Set.compl_ofPred] using hm.compl

end GridMeas

section StateFacts

variable {N : ℕ} [NeZero N]

/-- A singular argument gives the scattering matrix `S = 1`. -/
private theorem rm_scat_singular (H : Matrix (Site N) (Site N) ℝ) (a : Site N → ℝ)
    (E : ℝ) (h : ¬ IsUnit (scatArg H a E 0).det) : scatMatrix H a E 0 = 1 := by
  have hG : scatResolvent H a E 0 = 0 := by
    rw [scatResolvent_eq]
    exact Matrix.nonsing_inv_apply_not_isUnit _ h
  simp [scatMatrix, hG]

end StateFacts


section NodeLaw

variable (e : Removal)

/-- The state laws of a probability shift law are probability measures. -/
private theorem rm_stateLaw_prob [IsProbabilityMeasure e.shift] (A : Finset (Fin e.m)) :
    IsProbabilityMeasure (stateLaw (fun _ : Fin e.m => e.shift) A) := by
  unfold stateLaw
  have : ∀ a : Fin e.m, IsProbabilityMeasure
      (if a ∈ A then e.shift else Measure.dirac (0 : ℝ)) :=
    fun a => by split_ifs <;> infer_instance
  infer_instance

/-- The inner integral of a jointly measurable function over the state law is measurable in the
sample. -/
private theorem rm_meas_w [IsProbabilityMeasure e.shift] {G : e.Ω → (Fin e.m → ℝ) → ℝ}
    (hm : Measurable fun p : e.Ω × (Fin e.m → ℝ) => G p.1 p.2) (A : Finset (Fin e.m)) :
    Measurable fun w => ∫ y, G w y ∂(stateLaw (fun _ : Fin e.m => e.shift) A) := by
  have := rm_stateLaw_prob e A
  exact (StronglyMeasurable.integral_prod_right (f := fun w y => G w y)
    hm.stronglyMeasurable).measurable

/-- The mean of a bounded state function at real time `s` is the mixture of the closed-set
weights with the law averages. -/
private theorem rm_mean_sum [IsProbabilityMeasure e.shift] [IsFiniteMeasure e.law] (s : ℝ)
    {G : e.Ω → Finset (Fin e.m) → (Fin e.m → ℝ) → ℝ}
    (hm : ∀ A, Measurable fun p : e.Ω × (Fin e.m → ℝ) => G p.1 A p.2) {B : ℝ}
    (hb : ∀ᵐ w ∂e.law, ∀ A y, |G w A y| ≤ B) :
    e.mean G s = ∑ A, clockWeight e.m s A *
      ∫ w, ∫ y, G w A y ∂(stateLaw (fun _ : Fin e.m => e.shift) A) ∂e.law := by
  unfold Removal.mean clockMix
  have hi : ∀ A, Integrable (fun w => ∫ y, G w A y ∂(stateLaw (fun _ : Fin e.m => e.shift) A))
      e.law := fun A => by
    refine Integrable.of_bound (rm_meas_w e (hm A) A).aestronglyMeasurable B ?_
    filter_upwards [hb] with w hw
    have := rm_stateLaw_prob e A
    have h := norm_integral_le_of_norm_le_const (μ := stateLaw (fun _ : Fin e.m => e.shift) A)
      (C := B) (ae_of_all _ fun y => by rw [Real.norm_eq_abs]; exact hw A y)
    rwa [probReal_univ, mul_one] at h
  rw [integral_finsetSum _ fun A _ => (hi A).const_mul _]
  exact Finset.sum_congr rfl fun A _ => integral_const_mul _ _

/-- The mean of a bounded state function is continuous in the real time. -/
private theorem rm_mean_cont [IsProbabilityMeasure e.shift] [IsFiniteMeasure e.law]
    {G : e.Ω → Finset (Fin e.m) → (Fin e.m → ℝ) → ℝ}
    (hm : ∀ A, Measurable fun p : e.Ω × (Fin e.m → ℝ) => G p.1 A p.2) {B : ℝ}
    (hb : ∀ᵐ w ∂e.law, ∀ A y, |G w A y| ≤ B) : Continuous fun s => e.mean G s := by
  simp only [rm_mean_sum e _ hm hb]
  refine continuous_finsetSum _ fun A _ => Continuous.mul ?_ continuous_const
  unfold clockWeight
  fun_prop

/-- The law of the state at node `k`: its mean is the mixture of the experiment at `s_k`. -/
private theorem rm_node_mean [hν : IsProbabilityMeasure e.shift] [IsFiniteMeasure e.law] {n : ℕ}
    (gr : GridNodes n) {G : e.Ω → Finset (Fin e.m) → (Fin e.m → ℝ) → ℝ}
    (hGm : ∀ A, Measurable fun p : e.Ω × (Fin e.m → ℝ) => G p.1 A p.2) {B : ℝ}
    (hb : ∀ᵐ w ∂e.law, ∀ A y, |G w A y| ≤ B) (k : ℕ) :
    Integrable (fun ω : e.GridΩ n => G ω.1 (clockRung ω.2 k) (clockY ω.2 k))
      (e.gridLaw hν gr) ∧
    ∫ ω, G ω.1 (clockRung ω.2 k) (clockY ω.2 k) ∂(e.gridLaw hν gr) =
      e.mean G (clockTime gr k) := by
  have hmeas : Measurable fun ω : e.GridΩ n => G ω.1 (clockRung ω.2 k) (clockY ω.2 k) :=
    rm_grid_meas e hGm k
  have hb' : ∀ᵐ w ∂e.law, ∀ ω' : ClockSpace (Fin 1) n e.m,
      ‖G w (clockRung ω' k) (clockY ω' k)‖ ≤ B := by
    filter_upwards [hb] with w hw ω'
    rw [Real.norm_eq_abs]; exact hw _ _
  have hae : ∀ᵐ ω ∂(e.law.prod (clockMeasure (ι := Fin 1) gr fun _ : Fin e.m => e.shift)),
      ‖G ω.1 (clockRung ω.2 k) (clockY ω.2 k)‖ ≤ B := by
    filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := e.law)
      (ν := clockMeasure (ι := Fin 1) gr fun _ : Fin e.m => e.shift)).ae hb'] with ω hω
    exact hω ω.2
  have hint : Integrable (fun ω : e.GridΩ n => G ω.1 (clockRung ω.2 k) (clockY ω.2 k))
      (e.law.prod (clockMeasure (ι := Fin 1) gr fun _ : Fin e.m => e.shift)) :=
    ⟨hmeas.aestronglyMeasurable, HasFiniteIntegral.of_bounded hae⟩
  refine ⟨hint, ?_⟩
  change ∫ ω, G ω.1 (clockRung ω.2 k) (clockY ω.2 k)
      ∂(e.law.prod (clockMeasure (ι := Fin 1) gr fun _ : Fin e.m => e.shift)) = _
  rw [integral_prod _ hint]
  have hw : ∀ᵐ w ∂e.law, ∫ ω, G w (clockRung ω k) (clockY ω k)
      ∂(clockMeasure (ι := Fin 1) gr fun _ : Fin e.m => e.shift) =
      clockMix (fun _ => e.shift) (G w) (clockTime gr k) := by
    filter_upwards [hb] with w hw
    exact clockMix_node (ι := Fin 1) gr (fun _ => e.shift) (G := G w) (Gb := B)
      (fun A => (hGm A).comp (measurable_const.prodMk measurable_id)) hw k
  rw [integral_congr_ae hw]
  rfl

end NodeLaw

section Lipschitz

/-- `|e^{-s} - e^{-t}| ≤ |s - t|` for `s, t ≥ 0`. -/
private theorem rm_exp_neg_lip {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    |Real.exp (-s) - Real.exp (-t)| ≤ |s - t| := by
  wlog hst : s ≤ t generalizing s t
  · rw [abs_sub_comm, abs_sub_comm s t]
    exact this ht hs (not_le.1 hst).le
  have h1 : Real.exp (-t) ≤ Real.exp (-s) := Real.exp_le_exp.2 (by linarith)
  rw [abs_of_nonneg (sub_nonneg.2 h1), abs_of_nonpos (by linarith)]
  have h2 : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have h3 : 1 - (t - s) ≤ Real.exp (-(t - s)) := by
    linarith [Real.add_one_le_exp (-(t - s))]
  have h4 : Real.exp (-t) = Real.exp (-s) * Real.exp (-(t - s)) := by
    rw [← Real.exp_add]; ring_nf
  have h5 : 0 ≤ 1 - Real.exp (-(t - s)) :=
    sub_nonneg.2 (Real.exp_le_one_iff.2 (by linarith))
  have h6 := mul_le_mul_of_nonneg_right h2 h5
  rw [h4]
  nlinarith

/-- One more independent coin changes the total variation of the closed-set weights by at most
`2 |p - q|`. -/
private theorem rm_abs_step {p q P Q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hQ : 0 ≤ Q) :
    |(1 - p) * P - (1 - q) * Q| + |p * P - q * Q| ≤ |P - Q| + 2 * |p - q| * Q := by
  have e1 : (1 - p) * P - (1 - q) * Q = (1 - p) * (P - Q) + (q - p) * Q := by ring
  have e2 : p * P - q * Q = p * (P - Q) + (p - q) * Q := by ring
  have h1 : |(1 - p) * P - (1 - q) * Q| ≤ (1 - p) * |P - Q| + |p - q| * Q := by
    rw [e1]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.2 hp1), abs_of_nonneg hQ, abs_sub_comm q p]
  have h2 : |p * P - q * Q| ≤ p * |P - Q| + |p - q| * Q := by
    rw [e2]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg hp0, abs_of_nonneg hQ]
  linarith

/-- The total variation of the closed-set weights of two closure probabilities `p, q` on a set
`s` of copies is at most `2 |s| |p - q|`. -/
private theorem rm_weight_diff {α : Type*} {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (s : Finset α) :
    ∑ A ∈ s.powerset, |p ^ A.card * (1 - p) ^ (s.card - A.card) -
        q ^ A.card * (1 - q) ^ (s.card - A.card)| ≤ 2 * s.card * |p - q| := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_powerset_insert ha]
    have hcard : (insert a s).card = s.card + 1 := Finset.card_insert_of_notMem ha
    have hq1' : 0 ≤ 1 - q := sub_nonneg.2 hq1
    have hP : ∀ A ∈ s.powerset, |p ^ A.card * (1 - p) ^ ((insert a s).card - A.card) -
          q ^ A.card * (1 - q) ^ ((insert a s).card - A.card)| +
        |p ^ (insert a A).card * (1 - p) ^ ((insert a s).card - (insert a A).card) -
          q ^ (insert a A).card * (1 - q) ^ ((insert a s).card - (insert a A).card)| ≤
        |p ^ A.card * (1 - p) ^ (s.card - A.card) - q ^ A.card * (1 - q) ^ (s.card - A.card)| +
          2 * |p - q| * (q ^ A.card * (1 - q) ^ (s.card - A.card)) := by
      intro A hA
      have hAs : A ⊆ s := Finset.mem_powerset.1 hA
      have haA : a ∉ A := fun h => ha (hAs h)
      have hle : A.card ≤ s.card := Finset.card_le_card hAs
      have c1 : (insert a s).card - A.card = (s.card - A.card) + 1 := by omega
      have c2 : (insert a A).card = A.card + 1 := Finset.card_insert_of_notMem haA
      have c3 : (insert a s).card - (insert a A).card = s.card - A.card := by omega
      rw [c1, c3, c2]
      have := rm_abs_step (p := p) (q := q) (P := p ^ A.card * (1 - p) ^ (s.card - A.card))
        (Q := q ^ A.card * (1 - q) ^ (s.card - A.card)) hp0 hp1 (by positivity)
      calc _ = |(1 - p) * (p ^ A.card * (1 - p) ^ (s.card - A.card)) -
            (1 - q) * (q ^ A.card * (1 - q) ^ (s.card - A.card))| +
          |p * (p ^ A.card * (1 - p) ^ (s.card - A.card)) -
            q * (q ^ A.card * (1 - q) ^ (s.card - A.card))| := by
            congr 2 <;> ring
        _ ≤ _ := this
    have hsumQ : ∑ A ∈ s.powerset, q ^ A.card * (1 - q) ^ (s.card - A.card) = 1 := by
      rw [Finset.sum_pow_mul_eq_add_pow]
      simp
    rw [← Finset.sum_add_distrib]
    calc _ ≤ ∑ A ∈ s.powerset, (|p ^ A.card * (1 - p) ^ (s.card - A.card) -
          q ^ A.card * (1 - q) ^ (s.card - A.card)| +
          2 * |p - q| * (q ^ A.card * (1 - q) ^ (s.card - A.card))) :=
          Finset.sum_le_sum hP
      _ = (∑ A ∈ s.powerset, |p ^ A.card * (1 - p) ^ (s.card - A.card) -
          q ^ A.card * (1 - q) ^ (s.card - A.card)|) + 2 * |p - q| := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsumQ, mul_one]
      _ ≤ 2 * s.card * |p - q| + 2 * |p - q| := by linarith
      _ = 2 * ((insert a s).card : ℝ) * |p - q| := by rw [hcard]; push_cast; ring

/-- The closed-set weights at times `s, t ≥ 0` differ in total by at most `2 m |s - t|`. -/
private theorem rm_clockWeight_lip (m : ℕ) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    ∑ A : Finset (Fin m), |clockWeight m s A - clockWeight m t A| ≤ 2 * m * |s - t| := by
  have hp0 : 0 ≤ 1 - Real.exp (-s) := sub_nonneg.2 (Real.exp_le_one_iff.2 (by linarith))
  have hp1 : 1 - Real.exp (-s) ≤ 1 := by linarith [Real.exp_pos (-s)]
  have hq0 : 0 ≤ 1 - Real.exp (-t) := sub_nonneg.2 (Real.exp_le_one_iff.2 (by linarith))
  have hq1 : 1 - Real.exp (-t) ≤ 1 := by linarith [Real.exp_pos (-t)]
  have h := rm_weight_diff hp0 hp1 hq0 hq1 (Finset.univ : Finset (Fin m))
  rw [Finset.powerset_univ, Finset.card_univ, Fintype.card_fin] at h
  simp only [sub_sub_cancel] at h
  have hlip := rm_exp_neg_lip hs ht
  have hpq : |(1 - Real.exp (-s)) - (1 - Real.exp (-t))| ≤ |s - t| := by
    rw [show (1 - Real.exp (-s)) - (1 - Real.exp (-t)) = -(Real.exp (-s) - Real.exp (-t)) by ring,
      abs_neg]
    exact hlip
  unfold clockWeight
  refine h.trans ?_
  have : (0 : ℝ) ≤ 2 * m := by positivity
  nlinarith

end Lipschitz

section MeanLip

variable (e : Removal)

/-- The real-time mean of a bounded state function under a law of mass at most one is Lipschitz
in `s ≥ 0` with constant `2 m G_b`. -/
private theorem rm_mean_lip [IsProbabilityMeasure e.shift] (hmass : e.law Set.univ ≤ 1)
    {G : e.Ω → Finset (Fin e.m) → (Fin e.m → ℝ) → ℝ} {Gb : ℝ}
    (hGm : ∀ A, Measurable fun p : e.Ω × (Fin e.m → ℝ) => G p.1 A p.2)
    (hGb : ∀ᵐ w ∂e.law, ∀ A y, |G w A y| ≤ Gb) (hGb0 : 0 ≤ Gb) {s t : ℝ} (hs : 0 ≤ s)
    (ht : 0 ≤ t) : |e.mean G s - e.mean G t| ≤ 2 * e.m * Gb * |s - t| := by
  have hfin : IsFiniteMeasure e.law := ⟨lt_of_le_of_lt hmass ENNReal.one_lt_top⟩
  have hreal : e.law.real Set.univ ≤ 1 := by
    have := ENNReal.toReal_mono ENNReal.one_ne_top hmass
    simpa [Measure.real] using this
  have hΨ : ∀ A : Finset (Fin e.m),
      |∫ w, ∫ y, G w A y ∂(stateLaw (fun _ : Fin e.m => e.shift) A) ∂e.law| ≤ Gb := by
    intro A
    have hin : ∀ᵐ w ∂e.law,
        ‖∫ y, G w A y ∂(stateLaw (fun _ : Fin e.m => e.shift) A)‖ ≤ Gb := by
      filter_upwards [hGb] with w hw
      have := rm_stateLaw_prob e A
      have h := norm_integral_le_of_norm_le_const (μ := stateLaw (fun _ : Fin e.m => e.shift) A)
        (C := Gb) (ae_of_all _ fun y => by rw [Real.norm_eq_abs]; exact hw A y)
      rwa [probReal_univ, mul_one] at h
    have h := norm_integral_le_of_norm_le_const (μ := e.law) hin
    rw [Real.norm_eq_abs] at h
    exact h.trans (by nlinarith)
  rw [rm_mean_sum e s hGm hGb, rm_mean_sum e t hGm hGb, ← Finset.sum_sub_distrib]
  calc _ ≤ ∑ A : Finset (Fin e.m), |clockWeight e.m s A *
          (∫ w, ∫ y, G w A y ∂(stateLaw (fun _ : Fin e.m => e.shift) A) ∂e.law) -
        clockWeight e.m t A *
          (∫ w, ∫ y, G w A y ∂(stateLaw (fun _ : Fin e.m => e.shift) A) ∂e.law)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ A : Finset (Fin e.m), |clockWeight e.m s A - clockWeight e.m t A| * Gb :=
        Finset.sum_le_sum fun A _ => by
          rw [← sub_mul, abs_mul]
          exact mul_le_mul_of_nonneg_left (hΨ A) (abs_nonneg _)
    _ = (∑ A : Finset (Fin e.m), |clockWeight e.m s A - clockWeight e.m t A|) * Gb :=
        (Finset.sum_mul _ _ _).symm
    _ ≤ (2 * e.m * |s - t|) * Gb :=
        mul_le_mul_of_nonneg_right (rm_clockWeight_lip e.m hs ht) hGb0
    _ = _ := by ring

end MeanLip

/-! ### The facts used by the estimates -/

namespace Removal

variable (e : Removal)

/-- The law of one shift is a probability law. -/
theorem shift_isProb (hχ : IsShiftCutoff e.χ) : IsProbabilityMeasure e.shift :=
  rm_shiftLaw_prob hχ _ _

/-- The law of the sample is finite. -/
instance [h : e.IsRegular] : IsFiniteMeasure e.law := ⟨h.mass.trans_lt ENNReal.one_lt_top⟩

/-- The law of the sample has mass at most one. -/
theorem law_real_le_one [h : e.IsRegular] : e.law.real Set.univ ≤ 1 := by
  rw [measureReal_def]
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using h.mass)

/-- Almost surely every strength is nonnegative. -/
theorem str_nonneg [h : e.IsRegular] : ∀ᵐ w ∂e.law, ∀ x, 0 ≤ e.str w x :=
  h.marks.mono fun w hw x => by rcases hw x with h0 | h0 <;> rw [h0]; exact h.sig_pos.le

/-- The matrix after the closures is symmetric. -/
theorem physHam_symm [h : e.IsRegular] (w : e.Ω) (σ' : Site e.N → ℝ) (A : Finset e.Lab)
    (y : e.Lab → ℝ) : (physHam (e.ham w) σ' A y)ᵀ = physHam (e.ham w) σ' A y := by
  simp only [physHam, Matrix.transpose_add, Matrix.diagonal_transpose, h.symm w]

/-- At nonnegative strengths the state is a symmetric unitary matrix. -/
theorem state_unitary [e.IsRegular] (hτ0 : 0 ≤ e.τ) (hτ1 : e.τ ≤ 1)
    {w : e.Ω} (hw : ∀ x, 0 ≤ e.str w x) (A : Finset (Fin e.m)) (y : Fin e.m → ℝ) :
    e.state w A y ∈ unitaryGroup (Site e.N) ℂ ∧ (e.state w A y)ᵀ = e.state w A y := by
  have hH := e.physHam_symm w (e.str w) (e.closed A) (y ∘ e.lab)
  have hT : ∀ x, 0 ≤ copyT e.τ (e.closed A) x := fun x => by
    unfold copyT copyBeta
    have : 0 ≤ (1 - e.τ) / (e.ncp : ℝ) * openCount (e.closed A) x :=
      mul_nonneg (div_nonneg (by linarith) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
    linarith
  have hnn : ∀ x, 0 ≤ physAbsorb (e.str w) e.τ (e.closed A) x := fun x => mul_nonneg (hw x) (hT x)
  unfold state physCopyState
  by_cases hinv : IsUnit (scatArg (physHam (e.ham w) (e.str w) (e.closed A) (y ∘ e.lab))
      (physAbsorb (e.str w) e.τ (e.closed A)) e.E 0).det
  · exact ⟨scatMatrix_mem_unitaryGroup hH hnn _ hinv, scatMatrix_transpose hH _ _ _⟩
  · rw [rm_scat_singular _ _ _ hinv]
    exact ⟨one_mem _, Matrix.transpose_one⟩

/-- The entries of the matrix after the closures are measurable in the sample and the shifts. -/
theorem ham_measurable [h : e.IsRegular] (A : Finset (Fin e.m)) (i j : Site e.N) :
    Measurable fun p : e.Ω × (Fin e.m → ℝ) =>
      physHam (e.ham p.1) (e.str p.1) (e.closed A) (p.2 ∘ e.lab) i j := by
  simp only [physHam, Matrix.add_apply, Matrix.diagonal_apply]
  refine ((h.meas_ham i j).comp measurable_fst).add ?_
  by_cases hij : i = j
  · simp only [hij, ite_true]
    refine Finset.measurable_sum _ fun k _ => ?_
    by_cases hc : (j, k) ∈ e.closed A
    · simp only [hc, ite_true, Function.comp_apply]
      exact ((h.meas_str j).comp measurable_fst).mul
        ((measurable_pi_apply (e.lab (j, k))).comp measurable_snd)
    · simp only [hc, ite_false]
      exact measurable_const
  · simp only [hij, ite_false]
    exact measurable_const

/-- The remaining strengths are measurable in the sample. -/
theorem absorb_measurable [h : e.IsRegular] (A : Finset (Fin e.m)) (x : Site e.N) :
    Measurable fun p : e.Ω × (Fin e.m → ℝ) => physAbsorb (e.str p.1) e.τ (e.closed A) x := by
  simp only [physAbsorb]
  exact ((h.meas_str x).comp measurable_fst).mul measurable_const

/-- The entries of the state are measurable in the sample and the shifts. -/
theorem state_measurable [e.IsRegular] (A : Finset (Fin e.m)) (i k : Site e.N) :
    Measurable fun p : e.Ω × (Fin e.m → ℝ) => e.state p.1 A p.2 i k :=
  rm_meas_scat _ _ e.E (e.ham_measurable A) (e.absorb_measurable A) i k

/-- A state function that is jointly measurable in the sample and the shifts for every closed set
is measurable on the grid at every node. -/
theorem grid_measurable {n : ℕ} {β : Type*} [AddCommMonoid β] [MeasurableSpace β]
    [MeasurableAdd₂ β] {G : e.Ω → Finset (Fin e.m) → (Fin e.m → ℝ) → β}
    (hG : ∀ A, Measurable fun p : e.Ω × (Fin e.m → ℝ) => G p.1 A p.2) (k : ℕ) :
    Measurable fun ω : e.GridΩ n => G ω.1 (clockRung ω.2 k) (clockY ω.2 k) :=
  rm_grid_meas e hG k

/-- The entries of the state at a node are measurable on the grid. -/
theorem nodeS_measurable [e.IsRegular] {n : ℕ} (k : ℕ) (i j : Site e.N) :
    Measurable fun ω : e.GridΩ n => e.nodeS ω k i j :=
  e.grid_measurable (G := fun w A y => e.state w A y i j) (fun A => e.state_measurable A i j) k

/-- The grid law is finite. -/
instance [e.IsRegular] (hν : IsProbabilityMeasure e.shift) {n : ℕ} (g : GridNodes n) :
    IsFiniteMeasure (e.gridLaw hν g) := by
  unfold gridLaw
  infer_instance

/-- Almost surely on the grid every strength is nonnegative. -/
theorem grid_str_nonneg [e.IsRegular] (hν : IsProbabilityMeasure e.shift) {n : ℕ}
    (g : GridNodes n) : ∀ᵐ ω ∂e.gridLaw hν g, ∀ x, 0 ≤ e.str ω.1 x := by
  unfold gridLaw
  exact Measure.quasiMeasurePreserving_fst.ae e.str_nonneg

/-- At node `0` no piece is closed and the state is `S(0)`. -/
theorem nodeS_zero (hncp : 0 < e.ncp) {n : ℕ} (ω : e.GridΩ n) : e.nodeS ω 0 = e.initial ω.1 := by
  have hrung : clockRung ω.2 0 = ∅ := by simp [clockRung]
  have hc : e.closed ∅ = ∅ := by simp [closed]
  have hn : (e.ncp : ℝ) ≠ 0 := by exact_mod_cast hncp.ne'
  unfold nodeS state initial physCopyState
  rw [hrung, hc]
  have h1 : physHam (e.ham ω.1) (e.str ω.1) (∅ : Finset e.Lab) (clockY ω.2 0 ∘ e.lab) =
      e.ham ω.1 := by
    simp [physHam]
  have h2 : physAbsorb (e.str ω.1) e.τ (∅ : Finset e.Lab) = e.str ω.1 := by
    funext x
    simp only [physAbsorb, copyT, copyBeta, openCount]
    simp
    field_simp
    ring
  rw [h1, h2]

end Removal

/-- The mean of a bounded measurable state function is continuous in time. -/
theorem Removal.mean_continuous (e : Removal) (hmass : e.law Set.univ ≤ 1)
    (hν : IsProbabilityMeasure e.shift) {G : e.Ω → Finset (Fin e.m) → (Fin e.m → ℝ) → ℝ}
    (hm : ∀ A, Measurable fun p : e.Ω × (Fin e.m → ℝ) => G p.1 A p.2) {B : ℝ}
    (hb : ∀ᵐ w ∂e.law, ∀ A y, |G w A y| ≤ B) : Continuous fun s => e.mean G s := by
  have : IsFiniteMeasure e.law := ⟨hmass.trans_lt ENNReal.one_lt_top⟩
  exact rm_mean_cont e hm hb

/-- The grid expectation of a bounded state function at node `j` is its mean at `s_j`. -/
theorem Removal.node_mean (e : Removal) (hmass : e.law Set.univ ≤ 1)
    (hν : IsProbabilityMeasure e.shift) {n : ℕ} (gr : GridNodes n)
    {G : e.Ω → Finset (Fin e.m) → (Fin e.m → ℝ) → ℝ} {Gb : ℝ}
    (hGm : ∀ A, Measurable fun p : e.Ω × (Fin e.m → ℝ) => G p.1 A p.2)
    (hGb : ∀ᵐ w ∂e.law, ∀ A y, |G w A y| ≤ Gb) (j : ℕ) :
    ∫ ω, G ω.1 (clockRung ω.2 j) (clockY ω.2 j) ∂e.gridLaw hν gr = e.mean G (clockTime gr j) := by
  have : IsFiniteMeasure e.law := ⟨lt_of_le_of_lt hmass ENNReal.one_lt_top⟩
  have := hν
  exact (rm_node_mean e gr hGm hGb j).2

/-- The grid-to-real-time bridge at fixed `n_cp`: the left Riemann sum of the real-time mean on
the nodes up to `s_j` is within `2 m G_b s_j h₀` of its integral. -/
theorem Removal.riemann_mean (e : Removal) (hmass : e.law Set.univ ≤ 1)
    [IsProbabilityMeasure e.shift] {n : ℕ} (gr : GridNodes n)
    {G : e.Ω → Finset (Fin e.m) → (Fin e.m → ℝ) → ℝ} {Gb : ℝ}
    (hGm : ∀ A, Measurable fun p : e.Ω × (Fin e.m → ℝ) => G p.1 A p.2)
    (hGb : ∀ᵐ w ∂e.law, ∀ A y, |G w A y| ≤ Gb) (hGb0 : 0 ≤ Gb) {h₀ : ℝ} (j : ℕ)
    (hj : j ≤ n)
    (hh : ∀ k < j, clockStep gr k ≤ h₀) :
    |(∑ k ∈ Finset.range j, clockStep gr k * e.mean G (clockTime gr k)) -
        ∫ s in (0 : ℝ)..clockTime gr j, e.mean G s| ≤
      2 * e.m * Gb * clockTime gr j * h₀ := by
  have _ := hj
  have hfin : IsFiniteMeasure e.law := ⟨lt_of_le_of_lt hmass ENNReal.one_lt_top⟩
  have hcont : Continuous fun s => e.mean G s := rm_mean_cont e hGm hGb
  have ht0 : clockTime gr 0 = 0 := by
    simpa [clockTime] using gr.time_zero
  have hnn : ∀ k, 0 ≤ clockTime gr k := fun k => ht0 ▸ rm_time_mono gr (Nat.zero_le k)
  have hL0 : 0 ≤ 2 * (e.m : ℝ) * Gb := by positivity
  have hsplit : ∫ s in (0 : ℝ)..clockTime gr j, e.mean G s =
      ∑ k ∈ Finset.range j, ∫ s in clockTime gr k..clockTime gr (k + 1), e.mean G s := by
    rw [intervalIntegral.sum_integral_adjacent_intervals (a := fun k => clockTime gr k)
      (fun k _ => hcont.intervalIntegrable _ _), ht0]
  have hterm : ∀ k ∈ Finset.range j, |clockStep gr k * e.mean G (clockTime gr k) -
      ∫ s in clockTime gr k..clockTime gr (k + 1), e.mean G s| ≤
      2 * (e.m : ℝ) * Gb * clockStep gr k * clockStep gr k := by
    intro k _
    have hk0 := rm_step_nonneg gr k
    have hconst : clockStep gr k * e.mean G (clockTime gr k) =
        ∫ s in clockTime gr k..clockTime gr (k + 1), e.mean G (clockTime gr k) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
      rfl
    rw [hconst, ← intervalIntegral.integral_sub intervalIntegrable_const
      (hcont.intervalIntegrable _ _)]
    have hab : clockTime gr k ≤ clockTime gr (k + 1) := rm_time_mono gr (Nat.le_succ k)
    have := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := clockTime gr k) (b := clockTime gr (k + 1))
      (f := fun s => e.mean G (clockTime gr k) - e.mean G s)
      (C := 2 * (e.m : ℝ) * Gb * clockStep gr k) (by
        intro s hs
        rw [Set.uIoc_of_le hab] at hs
        rw [Real.norm_eq_abs]
        refine (rm_mean_lip e hmass hGm hGb hGb0 (hnn k) ((hnn k).trans hs.1.le)).trans ?_
        have hd : |clockTime gr k - s| ≤ clockStep gr k := by
          rw [abs_sub_comm, abs_of_nonneg (by linarith [hs.1])]
          unfold clockStep
          linarith [hs.2]
        exact mul_le_mul_of_nonneg_left hd hL0)
    rw [Real.norm_eq_abs] at this
    have hstep : |clockTime gr (k + 1) - clockTime gr k| = clockStep gr k :=
      abs_of_nonneg hk0
    rw [hstep] at this
    exact this
  have hsumstep : ∑ k ∈ Finset.range j, clockStep gr k = clockTime gr j := by
    have := Finset.sum_range_sub (clockTime gr) j
    rw [ht0, sub_zero] at this
    exact this
  rw [hsplit, ← Finset.sum_sub_distrib]
  calc _ ≤ ∑ k ∈ Finset.range j, |clockStep gr k * e.mean G (clockTime gr k) -
        ∫ s in clockTime gr k..clockTime gr (k + 1), e.mean G s| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Finset.range j, 2 * (e.m : ℝ) * Gb * clockStep gr k * clockStep gr k :=
        Finset.sum_le_sum hterm
    _ ≤ ∑ k ∈ Finset.range j, 2 * (e.m : ℝ) * Gb * clockStep gr k * h₀ :=
        Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_left
          (hh k (Finset.mem_range.1 hk)) (mul_nonneg hL0 (rm_step_nonneg gr k))
    _ = 2 * (e.m : ℝ) * Gb * (∑ k ∈ Finset.range j, clockStep gr k) * h₀ := by
        rw [Finset.mul_sum, Finset.sum_mul]
    _ = 2 * e.m * Gb * clockTime gr j * h₀ := by rw [hsumstep]

end AndersonEdge
