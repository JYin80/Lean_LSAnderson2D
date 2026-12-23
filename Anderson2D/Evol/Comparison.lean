module

public import Anderson2D.Evol.Physical
public import Anderson2D.Evol.Local
public import Anderson2D.Evol.Inverse
public import Anderson2D.Evol.RootBranch
public import Anderson2D.Evol.RootShift
public import Anderson2D.Grid.Tools
public import Anderson2D.Grid.Dilation
public import Anderson2D.Grid.Azuma
public import Anderson2D.Free.GapLower
public import Anderson2D.Free.Root
public import Anderson2D.Free.Moments
public import Anderson2D.Fourier.Multiplier
public import Mathlib.Probability.Martingale.OptionalStopping

/-!
# The comparison with the reference evolution on a stopped prefix

The two integrals of (13.7) along the continued positive solution, their canonical stopped prefix,
the stopped prefix on which the claim after (13.7) is stated.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Warm Anderson2D.Free
open Anderson2D.Fourier

noncomputable section

namespace Anderson2D.Evol

variable {l : ℕ} [NeZero l]

/-! ### Borel measurability of the integrands of (13.7) -/

/-- Matrix inversion is Borel. -/
private theorem cmp_meas_inv {α : Type*} [MeasurableSpace α]
    {M : α → Matrix (Site l) (Site l) ℂ} (h : Measurable M) : Measurable fun a => (M a)⁻¹ := by
  have e : (fun A : Matrix (Site l) (Site l) ℂ => A⁻¹) =
      fun A => Ring.inverse A.det • A.adjugate := by
    funext A
    rw [Matrix.inv_def]
  have hi : Measurable (fun A : Matrix (Site l) (Site l) ℂ => A⁻¹) := by
    rw [e]
    simp only [Ring.inverse_eq_inv']
    exact ((continuous_id.matrix_det).measurable.inv).smul
      (continuous_id.matrix_adjugate).measurable
  exact hi.comp h

omit [NeZero l] in
/-- An entry of a Borel matrix function is Borel. -/
private theorem cmp_meas_entry {α : Type*} [MeasurableSpace α]
    {M : α → Matrix (Site l) (Site l) ℂ} (h : Measurable M) (a b : Site l) :
    Measurable fun q => M q a b :=
  (measurable_pi_apply b).comp ((measurable_pi_apply a).comp h)

omit [NeZero l] in
/-- A matrix function with Borel entries is Borel. -/
private theorem cmp_meas_of {α : Type*} [MeasurableSpace α] {f : α → Site l → Site l → ℂ}
    (h : ∀ a b, Measurable fun q => f q a b) : Measurable fun q => (of (f q) : Matrix _ _ ℂ) :=
  measurable_pi_iff.mpr fun a => measurable_pi_iff.mpr fun b => h a b

/-- The product of Borel matrix functions is Borel. -/
private theorem cmp_meas_mul {α : Type*} [MeasurableSpace α]
    {A B : α → Matrix (Site l) (Site l) ℂ} (hA : Measurable A) (hB : Measurable B) :
    Measurable fun q => A q * B q := by
  have : SecondCountableTopology (Matrix (Site l) (Site l) ℂ) :=
    inferInstanceAs (SecondCountableTopology (Site l → Site l → ℂ))
  exact continuous_mul.measurable2 hA hB

/-- The difference of Borel matrix functions is Borel. -/
private theorem cmp_meas_sub {α : Type*} [MeasurableSpace α]
    {A B : α → Matrix (Site l) (Site l) ℂ} (hA : Measurable A) (hB : Measurable B) :
    Measurable fun q => A q - B q := by
  have : SecondCountableTopology (Matrix (Site l) (Site l) ℂ) :=
    inferInstanceAs (SecondCountableTopology (Site l → Site l → ℂ))
  exact continuous_sub.measurable2 hA hB

/-- The two integrands of (13.7) [cl:integrals], `√ε + ‖v‖_∞` and `ε^{2/3} + ε` with
`ε = J₀/K`, are Borel functions of the state and the field. -/
private theorem cmp_integrand_measurable (E γ Y : ℝ) :
    Measurable (fun q : ((Site l → ℝ) × ℝ) × (Site l → ℂ) =>
      let d := clData E γ Y q.1 q.2
      Real.sqrt (d.J 0 / d.m) + supNorm d.v) ∧
    Measurable (fun q : ((Site l → ℝ) × ℝ) × (Site l → ℂ) =>
      let d := clData E γ Y q.1 q.2
      (d.J 0 / d.m) ^ (2 / 3 : ℝ) + d.J 0 / d.m) := by
  have : SecondCountableTopology (Matrix (Site l) (Site l) ℂ) :=
    inferInstanceAs (SecondCountableTopology (Site l → Site l → ℂ))
  set d := fun q : ((Site l → ℝ) × ℝ) × (Site l → ℂ) => clData E γ Y q.1 q.2 with hd
  change Measurable (fun q => Real.sqrt ((d q).J 0 / (d q).m) + supNorm (d q).v) ∧
    Measurable (fun q => ((d q).J 0 / (d q).m) ^ (2 / 3 : ℝ) + (d q).J 0 / (d q).m)
  have hP : Continuous fun q : ((Site l → ℝ) × ℝ) × (Site l → ℂ) =>
      fieldPencil (respHam q.1.1) E (remVar γ q.1.2) q.2 := by
    simp only [fieldPencil, respHam, remVar]
    fun_prop
  have hG : Measurable fun q => (d q).G := by
    simp only [hd, clData]
    exact (continuous_const_smul ((Y⁻¹ : ℝ) : ℂ)).measurable.comp (cmp_meas_inv hP.measurable)
  have hβ : Measurable fun q => (d q).β := by
    simp only [hd, clData, remVar]
    fun_prop
  have hm : ∀ q, (d q).m = 1 / (γ * Y) := fun q => rfl
  have hν : ∀ a, Measurable fun q => (d q).ν a := fun a => by
    simp only [hd, clData]
    fun_prop
  have hy : ∀ a, Measurable fun q => (d q).y a := fun a => by
    simp only [RespData.y]
    exact Complex.measurable_im.comp (hν a)
  have hmass : ∀ a, Measurable fun q => (d q).mass a := fun a => by
    simp only [RespData.mass, RespData.h, hm]
    exact ((hβ.div_const _)).mul ((hy a).pow_const 2)
  have hC : ∀ a b, Measurable fun q => (d q).C a b := fun a b => by
    simp only [RespData.C, of_apply]
    have := cmp_meas_entry hG a b
    have h1 := (Real.continuous_sqrt.measurable.comp (hy a))
    have h2 := (Real.continuous_sqrt.measurable.comp (hy b))
    fun_prop
  have hCm : Measurable fun q => (d q).C := cmp_meas_of hC
  have hD : ∀ a b, Measurable fun q => (d q).D a b := fun a b => by
    simp only [RespData.D, hm]
    have := hC a b
    have := hmass a
    have := hmass b
    fun_prop
  have hrho : ∀ a b, Measurable fun q => (d q).rho a b := fun a b => by
    simp only [RespData.rho, RespData.h, hm]
    exact measurable_const.mul (Real.continuous_sqrt.measurable.comp (hβ.div_const _))
  have hJ : Measurable fun q => (d q).J 0 := by
    simp only [RespData.J]
    refine Measurable.iSup fun a => Finset.measurable_sum _ fun b _ => ?_
    exact ((hmass b).mul ((hrho a b).pow_const _)).mul ((hD a b).pow_const 2)
  have hQd : Measurable fun q => (d q).Qd := by
    refine cmp_meas_of fun a b => ?_
    have := cmp_meas_entry hG a b
    have := hy a
    have := hy b
    have := hβ
    fun_prop
  have hS : Measurable fun q => (d q).S := cmp_meas_inv (cmp_meas_sub measurable_const hQd)
  have hZ : ∀ j, Measurable fun q => (d q).Zdir j := fun j => by
    refine measurable_pi_iff.mpr fun a => ?_
    simp only [RespData.Zdir, hm]
    split_ifs
    · have := hmass j
      fun_prop
    · exact measurable_const
  have hu : ∀ j, Measurable fun q => (d q).u j := fun j => by
    simp only [RespData.u]
    exact ((Continuous.matrix_mulVec continuous_fst continuous_snd).measurable.comp
      ((cmp_meas_mul hS hQd).prodMk (hZ j))).neg
  have hdiag : ∀ {w : ((Site l → ℝ) × ℝ) × (Site l → ℂ) → Site l → ℂ}, Measurable w →
      Measurable fun q => diagonal (w q) :=
    fun hw => (continuous_id.matrix_diagonal).measurable.comp hw
  have hB : Measurable fun q => (d q).B := by
    simp only [RespData.B]
    refine Finset.measurable_sum _ fun j _ => ?_
    exact cmp_meas_sub (cmp_meas_sub
      (cmp_meas_mul (cmp_meas_mul (hdiag (hu j)) hCm) (hdiag (hu j)))
      (cmp_meas_mul (cmp_meas_mul (hdiag (hZ j)) hCm) (hdiag (hu j))))
      (cmp_meas_mul (cmp_meas_mul (hdiag (hu j)) hCm) (hdiag (hZ j)))
  have hgd : Measurable fun q => (d q).gd := by
    refine measurable_pi_iff.mpr fun a => ?_
    simp only [RespData.gd, hm]
    have := cmp_meas_entry (cmp_meas_mul (cmp_meas_mul hCm hB) hCm) a a
    have := hmass a
    fun_prop
  have hv : Measurable fun q => (d q).v := by
    simp only [RespData.v]
    exact (Continuous.matrix_mulVec continuous_fst continuous_snd).measurable.comp (hS.prodMk hgd)
  have hsup : Measurable fun q => supNorm (d q).v := by
    simp only [supNorm]
    exact Measurable.iSup fun x => ((measurable_pi_apply x).comp hv).norm
  have hε : Measurable fun q => (d q).J 0 / (d q).m := by
    simp only [hm]
    exact hJ.div_const _
  clear_value d
  exact ⟨(Real.continuous_sqrt.measurable.comp hε).add hsup, (hε.pow_const _).add hε⟩

/-- Binding an option: success and value through `isSome` and `getD`. -/
private theorem cmp_bind {α β : Type*} (o : Option α) (f : α → Option β) (a : α) (b : β) :
    (o.bind f).isSome = (o.isSome && (f (o.getD a)).isSome) ∧
      (o.bind f).getD b = if o.isSome = true then (f (o.getD a)).getD b else b := by
  cases o <;> simp


section Prefix

variable {n : ℕ} {Ωs : Fin (n + 1) → Type*} [∀ k, MeasurableSpace (Ωs k)]

/-- The two left Riemann sums of (13.7) [cl:integrals] over the nodes `j < k` along the
continued positive solution: `∑ Δs_j(√ε_j + ‖v_j‖_∞)` and `∑ Δs_j(ε_j^{2/3} + ε_j)`,
with `ε = J₀/K` of the data of §13 at node `j`. -/
def comparisonInts (E γ ρ : ℝ) (m : ℂ) (g : GridNodes n) (ω : GridSpace (Site l) n Ωs)
    (k : ℕ) : ℝ × ℝ :=
  let d : ℕ → RespData l := fun j =>
    clData E γ m.im (gridX g γ j ω, gridTime g j) ((rootPath E γ ρ m g ω j).getD 0)
  let ε : ℕ → ℝ := fun j => (d j).J 0 / (d j).m
  (∑ j ∈ Finset.range k, (gridTime g (j + 1) - gridTime g j) *
      (Real.sqrt (ε j) + supNorm (d j).v),
    ∑ j ∈ Finset.range k, (gridTime g (j + 1) - gridTime g j) * (ε j ^ (2 / 3 : ℝ) + ε j))

/-- The canonical stopped prefix of (13.7) [cl:integrals]: the last node `k ≤ n` such that
both sums stay within `d_M` and `b_M` at every node up to `k`. -/
def comparisonStop (E γ ρ : ℝ) (m : ℂ) (g : GridNodes n) (dM bM : ℝ)
    (ω : GridSpace (Site l) n Ωs) : ℕ := by
  classical
  exact ((Finset.range (n + 1)).filter fun k => ∀ i ≤ k,
    (comparisonInts E γ ρ m g ω i).1 ≤ dM ∧ (comparisonInts E γ ρ m g ω i).2 ≤ bM).sup id

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- Up to the canonical stopped prefix both sums of (13.7) [cl:integrals] stay within the
tolerances. -/
theorem comparisonStop_prefix (E γ ρ : ℝ) (m : ℂ) (g : GridNodes n) {dM bM : ℝ}
    (hdM : 0 ≤ dM) (hbM : 0 ≤ bM) (ω : GridSpace (Site l) n Ωs) :
    ∀ k ≤ min (comparisonStop E γ ρ m g dM bM ω) n,
      (comparisonInts E γ ρ m g ω k).1 ≤ dM ∧ (comparisonInts E γ ρ m g ω k).2 ≤ bM := by
  classical
  intro k hk
  set S := (Finset.range (n + 1)).filter fun k => ∀ i ≤ k,
    (comparisonInts E γ ρ m g ω i).1 ≤ dM ∧ (comparisonInts E γ ρ m g ω i).2 ≤ bM with hS
  have h0 : 0 ∈ S := by
    rw [hS, Finset.mem_filter]
    refine ⟨by simp, fun i hi => ?_⟩
    obtain rfl : i = 0 := Nat.le_zero.mp hi
    simp [comparisonInts, hdM, hbM]
  obtain ⟨k₁, hk₁, he⟩ := Finset.exists_mem_eq_sup S ⟨0, h0⟩ id
  have hstop : comparisonStop E γ ρ m g dM bM ω = k₁ := by
    unfold comparisonStop
    exact he
  have hkk : k ≤ k₁ := (le_trans hk (min_le_left _ _)).trans hstop.le
  rw [hS, Finset.mem_filter] at hk₁
  exact hk₁.2 k hkk

omit [NeZero l] in
/-- The native diagonal at a node `j ≤ k` is measurable for the past at `k`. -/
private theorem cmp_gridX_measurable (g : GridNodes n) (γ : ℝ) {j k : ℕ} (hjk : j ≤ k) :
    Measurable[gridPast k]
      (fun (ω : GridSpace (Site l) n Ωs) (x : Site l) => gridX g γ j ω x) := by
  let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast k
  refine Measurable.of_eval fun x => ?_
  unfold gridX
  refine Finset.measurable_sum _ fun i _ => ?_
  split_ifs with h
  · have hi : Measurable (fun ω : GridSpace (Site l) n Ωs => ω.2.1 i) :=
      Measurable.of_comap_le
        (le_sup_of_le_right (le_iSup₂_of_le i (lt_of_lt_of_le h hjk) le_rfl))
    exact ((measurable_pi_apply x).comp hi).const_mul _
  · exact measurable_const

/-- The continued positive solution at node `k`, its success and its value (`0` on failure),
is measurable for the past at `k`. -/
private theorem cmp_rootPath_measurable (E γ ρ : ℝ) (m : ℂ) (g : GridNodes n) (k : ℕ) :
    Measurable[gridPast k] (fun ω : GridSpace (Site l) n Ωs => (rootPath E γ ρ m g ω k).isSome) ∧
      Measurable[gridPast k] (fun ω : GridSpace (Site l) n Ωs =>
        (rootPath E γ ρ m g ω k).getD 0) := by
  obtain ⟨hS, hV⟩ := contStep_measurable (l := l) E γ ρ
  have hq : ∀ k, ∀ {ν : GridSpace (Site l) n Ωs → Site l → ℂ}, Measurable[gridPast k] ν →
      Measurable[gridPast k] (fun ω : GridSpace (Site l) n Ωs =>
        (((gridX g γ k ω, gridTime g k), ν ω) : ((Site l → ℝ) × ℝ) × (Site l → ℂ))) :=
    fun k ν hν => ((cmp_gridX_measurable g γ le_rfl).prodMk measurable_const).prodMk hν
  induction k with
  | zero =>
    have e1 : (fun ω : GridSpace (Site l) n Ωs => (rootPath E γ ρ m g ω 0).isSome) =
        fun ω => (contStep E γ ρ (gridX g γ 0 ω, gridTime g 0) (fun _ => m)).isSome :=
      funext fun ω => by rw [rootPath]
    have e2 : (fun ω : GridSpace (Site l) n Ωs => (rootPath E γ ρ m g ω 0).getD 0) =
        fun ω => (contStep E γ ρ (gridX g γ 0 ω, gridTime g 0) (fun _ => m)).getD 0 :=
      funext fun ω => by rw [rootPath]
    rw [e1, e2]
    have h0 := hq 0 (ν := fun _ _ => m) measurable_const
    have h1 := hS.comp h0
    have h2 := hV.comp h0
    exact ⟨h1, h2⟩
  | succ k ih =>
    obtain ⟨ihS, ihV⟩ := ih
    have hmono : gridPast (ι := Site l) (n := n) (Ωs := Ωs) k ≤ gridPast (k + 1) :=
      gridPast_mono (Nat.le_succ k)
    have ihS' := ihS.mono hmono le_rfl
    have ihV' := ihV.mono hmono le_rfl
    have e1 : (fun ω : GridSpace (Site l) n Ωs => (rootPath E γ ρ m g ω (k + 1)).isSome) =
        fun ω => ((rootPath E γ ρ m g ω k).isSome && (contStep E γ ρ
          (gridX g γ (k + 1) ω, gridTime g (k + 1)) ((rootPath E γ ρ m g ω k).getD 0)).isSome) :=
      funext fun ω => by rw [rootPath]; exact (cmp_bind _ _ 0 0).1
    have e2 : (fun ω : GridSpace (Site l) n Ωs => (rootPath E γ ρ m g ω (k + 1)).getD 0) =
        fun ω => if (rootPath E γ ρ m g ω k).isSome = true then (contStep E γ ρ
          (gridX g γ (k + 1) ω, gridTime g (k + 1)) ((rootPath E γ ρ m g ω k).getD 0)).getD 0
        else 0 :=
      funext fun ω => by rw [rootPath]; exact (cmp_bind _ _ 0 0).2
    rw [e1, e2]
    refine ⟨?_, ?_⟩
    · have h2 := hS.comp (hq (k + 1) ihV')
      have h3 := (measurable_of_countable fun p : Bool × Bool => p.1 && p.2).comp (ihS'.prodMk h2)
      exact h3
    · have hset : MeasurableSet[gridPast (k + 1)]
          {ω : GridSpace (Site l) n Ωs | (rootPath E γ ρ m g ω k).isSome = true} :=
        ihS' (measurableSet_singleton true)
      have h2 := hV.comp (hq (k + 1) ihV')
      exact @Measurable.ite _ _ _ _ _ _ _ (fun ω => inferInstance) hset h2 measurable_const

/-- Both sums of (13.7) [cl:integrals] at a node `i ≤ k + 1` are measurable for the past at
`k`. -/
private theorem cmp_ints_measurable (E γ ρ : ℝ) (m : ℂ) (g : GridNodes n) {i k : ℕ}
    (hik : i ≤ k + 1) :
    Measurable[gridPast k] (fun ω : GridSpace (Site l) n Ωs =>
        (comparisonInts E γ ρ m g ω i).1) ∧
      Measurable[gridPast k] (fun ω : GridSpace (Site l) n Ωs =>
        (comparisonInts E γ ρ m g ω i).2) := by
  obtain ⟨h1, h2⟩ := cmp_integrand_measurable (l := l) E γ m.im
  have hq : ∀ j ≤ k, Measurable[gridPast k] (fun ω : GridSpace (Site l) n Ωs =>
      (((gridX g γ j ω, gridTime g j), (rootPath E γ ρ m g ω j).getD 0) :
        ((Site l → ℝ) × ℝ) × (Site l → ℂ))) := fun j hj =>
    ((cmp_gridX_measurable g γ hj).prodMk measurable_const).prodMk
      ((cmp_rootPath_measurable E γ ρ m g j).2.mono (gridPast_mono hj) le_rfl)
  have hj : ∀ j ∈ Finset.range i, j ≤ k := fun j hj => by
    have := Finset.mem_range.1 hj
    omega
  simp only [comparisonInts]
  refine ⟨Finset.measurable_sum _ fun j hjr => ?_, Finset.measurable_sum _ fun j hjr => ?_⟩
  · exact (h1.comp (hq j (hj j hjr))).const_mul _
  · exact (h2.comp (hq j (hj j hjr))).const_mul _

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The canonical stopped prefix is at most `j` exactly when `j ≥ n` or one of the two sums
exceeds its tolerance at some node `i ≤ j + 1`. -/
private theorem cmp_stop_le_iff (E γ ρ : ℝ) (m : ℂ) (g : GridNodes n) (dM bM : ℝ)
    (ω : GridSpace (Site l) n Ωs) (j : ℕ) :
    comparisonStop E γ ρ m g dM bM ω ≤ j ↔ (n ≤ j ∨ ¬ ∀ i ≤ j + 1,
      (comparisonInts E γ ρ m g ω i).1 ≤ dM ∧ (comparisonInts E γ ρ m g ω i).2 ≤ bM) := by
  classical
  unfold comparisonStop
  rw [Finset.sup_le_iff]
  constructor
  · intro h
    by_cases hn : n ≤ j
    · exact Or.inl hn
    · refine Or.inr fun hall => ?_
      have hmem := h (j + 1) (Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hall⟩)
      simp only [id] at hmem
      omega
  · intro h k hk
    obtain ⟨hkr, hkall⟩ := Finset.mem_filter.1 hk
    have hkn := Finset.mem_range.1 hkr
    simp only [id]
    rcases h with hn | hbad
    · omega
    · by_contra hkj
      exact hbad fun i hi => hkall i (by omega)

/-- The canonical stopped prefix is a stopping index from node `0`. -/
theorem comparisonStop_isStopIdx (E γ ρ : ℝ) (m : ℂ) (g : GridNodes n) (dM bM : ℝ) :
    IsStopIdx (ι := Site l) 0 (comparisonStop (Ωs := Ωs) E γ ρ m g dM bM) := by
  intro j
  rw [Nat.zero_add]
  have e : {ω : GridSpace (Site l) n Ωs | comparisonStop E γ ρ m g dM bM ω ≤ j} =
      {ω | n ≤ j} ∪ (⋂ i : ℕ, {ω | i ≤ j + 1 →
        (comparisonInts E γ ρ m g ω i).1 ≤ dM ∧ (comparisonInts E γ ρ m g ω i).2 ≤ bM})ᶜ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_compl_iff, Set.mem_iInter,
      cmp_stop_le_iff]
  rw [e]
  refine MeasurableSet.union (MeasurableSet.const _) (MeasurableSet.compl ?_)
  refine MeasurableSet.iInter fun i => ?_
  by_cases hi : i ≤ j + 1
  · simp only [hi, true_implies, Set.ofPred_and]
    obtain ⟨h1, h2⟩ := cmp_ints_measurable (Ωs := Ωs) (l := l) E γ ρ m g hi
    exact (measurableSet_le h1 measurable_const).inter (measurableSet_le h2 measurable_const)
  · simp only [hi, false_implies, Set.ofPred_true, MeasurableSet.univ]

end Prefix

end Anderson2D.Evol
