module

public import AndersonEdge.Removal.Basic
public import AndersonEdge.Removal.StageDefs
public import AndersonEdge.Removal.InitialSelected
public import AndersonEdge.Removal.ApertureTail
public import Anderson2D.Profiles.PadBound

/-!
# The start of the iteration

Small excess above a large multiple of `K`, §56.1.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Complex Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace AndersonEdge

open Anderson2D Anderson2D.Variation
open Anderson2D.Transmission Anderson2D.Sampling Anderson2D.Boundary Anderson2D.Clock
open Anderson2D.Grid Anderson2D.Transmission.Resonant

/-! ### The sphere variation over a row set (§55.1 [sub:entropy-1]) -/

section Rows

variable {N : ℕ} [NeZero N]

/-- The sum of the row quantities of the sphere test over a row set is continuous in the centre. -/
private theorem pb_rows_cont (S : Matrix (Site N) (Site N) ℂ) (R : ℝ) (sel : Finset (Site N)) :
    Continuous fun y => ∑ i ∈ sel, rowZ (scatW S) (sphereTest N R y) i := by
  refine continuous_finsetSum _ fun i _ => ?_
  unfold rowZ
  exact (is_sd_rowCent_cont (scatW S) R i).div_const _

/-- The sphere variation over a row set is at most the one over all rows. -/
private theorem pb_testZ_le (S : Matrix (Site N) (Site N) ℂ) (sel : Finset (Site N)) (n : ℕ)
    (x : ℝ × ℝ) : testZ (scatW S) sel n x ≤ testZ (scatW S) Finset.univ n x :=
  is_se_convPrev_mono N (pb_rows_cont S _ sel) (pb_rows_cont S _ _)
    (fun y => Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun i _ _ => (is_rowZ_nonneg_le _ y i).1) n x

/-- The sphere variation over a row set is nonnegative. -/
private theorem pb_testZ_nonneg (S : Matrix (Site N) (Site N) ℂ) (sel : Finset (Site N)) (n : ℕ)
    (x : ℝ × ℝ) : 0 ≤ testZ (scatW S) sel n x :=
  is_se_convPrev_nonneg N (fun y => Finset.sum_nonneg fun i _ => (is_rowZ_nonneg_le _ y i).1) n x

/-- The sphere variation over all rows is measurable in the point. -/
private theorem pb_testZ_meas (S : Matrix (Site N) (Site N) ℂ) (n : ℕ) :
    Measurable fun x => testZ (scatW S) Finset.univ n x := by
  have h := is_Z_meas (X := Unit) (S := fun _ => S) (fun _ _ => measurable_const) n
  have hc : Measurable fun x : ℝ × ℝ => ((), x) := measurable_const.prodMk measurable_id
  have h2 := h.comp hc
  exact h2

end Rows

/-! ### The retained field on the grid (§56.1 [sub:decay-1]) -/

section Grid

variable (e : Removal) [e.IsRegular] {ng : ℕ} (gr : GridNodes ng)

/-- The smoothed sphere variation at a node is integrable and lies in `[0, 256 V]`. -/
private theorem pb_gZ (hτ0 : 0 ≤ e.τ) (hτ1 : e.τ ≤ 1) {k : ℕ} (hk : (2 : ℝ) ^ k ≤ e.N)
    {ω : e.GridΩ ng} (hω : ∀ x, 0 ≤ e.str ω.1 x) (i : ℕ) {C L : ℝ} {g : ℝ × ℝ → ℝ}
    (hg : TorusDensity e.N C L g) (y : ℝ × ℝ) :
    Integrable (fun x => g (y - x) * testZ (scatW (e.nodeS ω i)) Finset.univ k x)
        (volume.restrict (torusBox e.N)) ∧
      0 ≤ ∫ x in torusBox e.N, g (y - x) * testZ (scatW (e.nodeS ω i)) Finset.univ k x ∧
      ∫ x in torusBox e.N, g (y - x) * testZ (scatW (e.nodeS ω i)) Finset.univ k x ≤
        256 * (e.N : ℝ) ^ 2 := by
  have hgi : Integrable (fun x => g (y - x)) (volume.restrict (torusBox e.N)) :=
    Integrable.of_integral_ne_zero (by rw [is_tm_dens_flip hg y]; exact one_ne_zero)
  have hZ : ∀ x, 0 ≤ testZ (scatW (e.nodeS ω i)) Finset.univ k x ∧
      testZ (scatW (e.nodeS ω i)) Finset.univ k x ≤ 256 * (e.N : ℝ) ^ 2 := fun x =>
    is_Z_bound (e.state_unitary hτ0 hτ1 hω (clockRung ω.2 i) (clockY ω.2 i)).1 hk x
  have hint : Integrable (fun x => g (y - x) * testZ (scatW (e.nodeS ω i)) Finset.univ k x)
      (volume.restrict (torusBox e.N)) := by
    refine Integrable.mono' (hgi.mul_const (256 * (e.N : ℝ) ^ 2))
      ((hg.meas.comp (measurable_const.sub measurable_id)).mul
        (pb_testZ_meas (e.nodeS ω i) k)).aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hg.nonneg _) (hZ x).1)]
    exact mul_le_mul_of_nonneg_left (hZ x).2 (hg.nonneg _)
  refine ⟨hint, setIntegral_nonneg (is_tm_box_meas e.N) fun x _ =>
    mul_nonneg (hg.nonneg _) (hZ x).1, ?_⟩
  calc _ ≤ ∫ x in torusBox e.N, g (y - x) * (256 * (e.N : ℝ) ^ 2) :=
        integral_mono hint (hgi.mul_const _) fun x =>
          mul_le_mul_of_nonneg_left (hZ x).2 (hg.nonneg _)
    _ = 256 * (e.N : ℝ) ^ 2 := by rw [integral_mul_const, is_tm_dens_flip hg y, one_mul]

/-- `A_k(s_j, y) ≤ Σ_{i<j} h_i (g ∗ Z_k(s_i))(y)`: the retained rows are among all rows. -/
private theorem pb_A_le (hτ0 : 0 ≤ e.τ) (hτ1 : e.τ ≤ 1) {Bs G₀ : ℝ} {k : ℕ}
    (hk : (2 : ℝ) ^ k ≤ e.N) {ω : e.GridΩ ng} (hω : ∀ x, 0 ≤ e.str ω.1 x) {C L : ℝ}
    (hg : TorusDensity e.N C L (stageG e.N (Bs ^ G₀ * 2 ^ k))) (j : ℕ) (y : ℝ × ℝ) :
    e.retainA gr Bs G₀ k ω j y ≤ ∑ i ∈ Finset.range j, clockStep gr i *
      ∫ x in torusBox e.N, stageG e.N (Bs ^ G₀ * 2 ^ k) (y - x) *
        testZ (scatW (e.nodeS ω i)) Finset.univ k x := by
  have hint := fun i => (pb_gZ e hτ0 hτ1 hk hω i hg y).1
  have hsum : Integrable (fun x => ∑ i ∈ Finset.range j, clockStep gr i *
      (stageG e.N (Bs ^ G₀ * 2 ^ k) (y - x) * testZ (scatW (e.nodeS ω i)) Finset.univ k x))
      (volume.restrict (torusBox e.N)) :=
    integrable_finsetSum _ fun i _ => (hint i).const_mul _
  unfold Removal.retainA Removal.retainJ Removal.retainF
  calc _ ≤ ∫ x in torusBox e.N, ∑ i ∈ Finset.range j, clockStep gr i *
        (stageG e.N (Bs ^ G₀ * 2 ^ k) (y - x) *
          testZ (scatW (e.nodeS ω i)) Finset.univ k x) := by
        refine integral_mono_of_nonneg (ae_of_all _ fun x => mul_nonneg (hg.nonneg _)
          (Finset.sum_nonneg fun i _ => mul_nonneg (is_tm_step_nonneg gr i)
            (pb_testZ_nonneg _ _ _ _))) hsum (ae_of_all _ fun x => ?_)
        dsimp only
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ => ?_
        rw [mul_left_comm]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (pb_testZ_le _ _ _ _) (hg.nonneg _))
          (is_tm_step_nonneg gr i)
    _ = _ := by
        rw [integral_finsetSum _ fun i _ => (hint i).const_mul _]
        exact Finset.sum_congr rfl fun i _ => integral_const_mul _ _

/-- A bounded measurable function on a measurable selected set is integrable on the product of the
box and the grid sample. -/
private theorem pb_ind_integrable (hν : IsProbabilityMeasure e.shift)
    {𝒜 : ℝ × ℝ → Set (e.GridΩ ng)}
    (h𝒜 : MeasurableSet {p : (ℝ × ℝ) × e.GridΩ ng | p.2 ∈ 𝒜 p.1})
    {H : ℝ × ℝ → e.GridΩ ng → ℝ} (hH : Measurable fun z : (ℝ × ℝ) × e.GridΩ ng => H z.1 z.2)
    {B : ℝ} (hB : ∀ᵐ z ∂((volume.restrict (torusBox e.N)).prod (e.gridLaw hν gr)),
      |H z.1 z.2| ≤ B) :
    Integrable (fun z : (ℝ × ℝ) × e.GridΩ ng => (𝒜 z.1).indicator (H z.1) z.2)
      ((volume.restrict (torusBox e.N)).prod (e.gridLaw hν gr)) := by
  have := is_tm_box_finite e.N
  have hind : (fun z : (ℝ × ℝ) × e.GridΩ ng => (𝒜 z.1).indicator (H z.1) z.2) =
      {p : (ℝ × ℝ) × e.GridΩ ng | p.2 ∈ 𝒜 p.1}.indicator fun z => H z.1 z.2 := by
    funext z
    by_cases h : z.2 ∈ 𝒜 z.1
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem
        (show z ∈ {p : (ℝ × ℝ) × e.GridΩ ng | p.2 ∈ 𝒜 p.1} from h)]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem
        (show z ∉ {p : (ℝ × ℝ) × e.GridΩ ng | p.2 ∈ 𝒜 p.1} from h)]
  rw [hind]
  refine (Integrable.of_bound hH.aestronglyMeasurable B ?_).indicator h𝒜
  filter_upwards [hB] with z hz
  rwa [Real.norm_eq_abs]

/-- The centre average is the integral over the product of the box and the grid sample. -/
private theorem pb_cAvg_prod (hν : IsProbabilityMeasure e.shift) (𝒜 : ℝ × ℝ → Set (e.GridΩ ng))
    (H : ℝ × ℝ → e.GridΩ ng → ℝ)
    (hint : Integrable (fun z : (ℝ × ℝ) × e.GridΩ ng => (𝒜 z.1).indicator (H z.1) z.2)
      ((volume.restrict (torusBox e.N)).prod (e.gridLaw hν gr))) :
    e.cAvg hν gr 𝒜 H = ((e.N : ℝ) ^ 2)⁻¹ * ∫ z, (𝒜 z.1).indicator (H z.1) z.2
      ∂((volume.restrict (torusBox e.N)).prod (e.gridLaw hν gr)) := by
  unfold Removal.cAvg
  rw [integral_prod _ hint]

omit [e.IsRegular] in
/-- A centre average of a nonnegative function is nonnegative. -/
private theorem pb_cAvg_nonneg (hν : IsProbabilityMeasure e.shift)
    (𝒜 : ℝ × ℝ → Set (e.GridΩ ng)) {H : ℝ × ℝ → e.GridΩ ng → ℝ} (hH : ∀ y ω, 0 ≤ H y ω) :
    0 ≤ e.cAvg hν gr 𝒜 H :=
  mul_nonneg (by positivity) (setIntegral_nonneg (is_tm_box_meas e.N) fun y _ =>
    integral_nonneg fun ω => Set.indicator_nonneg (fun ω _ => hH y ω) ω)

/-- The selected centre average of `A_k(s_j)` is at most the selected time integral of the
smoothed sphere variation over all rows. -/
private theorem pb_cAvg_le_cInt (hν : IsProbabilityMeasure e.shift) (hτ0 : 0 ≤ e.τ)
    (hτ1 : e.τ ≤ 1) {Bs G₀ : ℝ} (hBs : 0 < Bs) {k : ℕ} (hk : (2 : ℝ) ^ k ≤ e.N) {C L : ℝ}
    (hg : TorusDensity e.N C L (stageG e.N (Bs ^ G₀ * 2 ^ k)))
    (𝒜 : ℝ × ℝ → Set (e.GridΩ ng))
    (h𝒜 : MeasurableSet {p : (ℝ × ℝ) × e.GridΩ ng | p.2 ∈ 𝒜 p.1}) (j : ℕ) :
    e.cAvg hν gr 𝒜 (fun y ω => e.retainA gr Bs G₀ k ω j y) ≤
      e.cInt hν gr 𝒜 (fun i y ω => ∫ x in torusBox e.N,
        stageG e.N (Bs ^ G₀ * 2 ^ k) (y - x) *
          testZ (scatW (e.nodeS ω i)) Finset.univ k x) j := by
  have hgood : ∀ᵐ z ∂((volume.restrict (torusBox e.N)).prod (e.gridLaw hν gr)),
      ∀ x, 0 ≤ e.str z.2.1 x :=
    Measure.quasiMeasurePreserving_snd.ae (e.grid_str_nonneg hν gr)
  have hA : Integrable (fun z : (ℝ × ℝ) × e.GridΩ ng => (𝒜 z.1).indicator
      (fun ω => e.retainA gr Bs G₀ k ω j z.1) z.2)
      ((volume.restrict (torusBox e.N)).prod (e.gridLaw hν gr)) := by
    refine pb_ind_integrable e gr hν h𝒜 (H := fun y ω => e.retainA gr Bs G₀ k ω j y)
      (apertureTail_retainA_measurable e gr Bs G₀ k j)
      (B := 256 * (e.N : ℝ) ^ 2 * clockTime gr j) ?_
    filter_upwards [hgood] with z hz
    obtain ⟨h1, h2, -⟩ := apertureTail_retainA_bounds e hτ0 hτ1 gr hBs G₀ hk hz j z.1
    rw [abs_of_nonneg h1]
    exact h2
  have hZ : ∀ i : ℕ, Integrable (fun z : (ℝ × ℝ) × e.GridΩ ng => (𝒜 z.1).indicator
      (fun ω => ∫ x in torusBox e.N, stageG e.N (Bs ^ G₀ * 2 ^ k) (z.1 - x) *
        testZ (scatW (e.nodeS ω i)) Finset.univ k x) z.2)
      ((volume.restrict (torusBox e.N)).prod (e.gridLaw hν gr)) := by
    intro i
    refine pb_ind_integrable e gr hν h𝒜
      (H := fun y ω => ∫ x in torusBox e.N, stageG e.N (Bs ^ G₀ * 2 ^ k) (y - x) *
        testZ (scatW (e.nodeS ω i)) Finset.univ k x) ?_ (B := 256 * (e.N : ℝ) ^ 2) ?_
    · exact is_gint_meas hg.meas (F := fun ω x => testZ (scatW (e.nodeS ω i)) Finset.univ k x)
        (is_Z_meas (fun a b => e.nodeS_measurable i a b) k)
    · filter_upwards [hgood] with z hz
      have := pb_gZ e hτ0 hτ1 hk hz i hg z.1
      rw [abs_of_nonneg this.2.1]
      exact this.2.2
  rw [pb_cAvg_prod e gr hν 𝒜 _ hA]
  unfold Removal.cInt
  have hcongr : ∀ i ∈ Finset.range j, clockStep gr i * e.cAvg hν gr 𝒜
      (fun y ω => ∫ x in torusBox e.N, stageG e.N (Bs ^ G₀ * 2 ^ k) (y - x) *
        testZ (scatW (e.nodeS ω i)) Finset.univ k x) =
      ((e.N : ℝ) ^ 2)⁻¹ * ∫ z, clockStep gr i * (𝒜 z.1).indicator
        (fun ω => ∫ x in torusBox e.N, stageG e.N (Bs ^ G₀ * 2 ^ k) (z.1 - x) *
          testZ (scatW (e.nodeS ω i)) Finset.univ k x) z.2
        ∂((volume.restrict (torusBox e.N)).prod (e.gridLaw hν gr)) := by
    intro i _
    rw [pb_cAvg_prod e gr hν 𝒜 _ (hZ i), integral_const_mul]
    ring
  rw [Finset.sum_congr rfl hcongr, ← Finset.mul_sum,
    ← integral_finsetSum _ fun i _ => (hZ i).const_mul (clockStep gr i)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine integral_mono_of_nonneg ?_ (integrable_finsetSum _ fun i _ => (hZ i).const_mul _) ?_
  · filter_upwards [hgood] with z hz
    by_cases hm : z.2 ∈ 𝒜 z.1
    · rw [Pi.zero_apply, Set.indicator_of_mem hm]
      exact (apertureTail_retainA_bounds e hτ0 hτ1 gr hBs G₀ hk hz j z.1).1
    · rw [Pi.zero_apply, Set.indicator_of_notMem hm]
  · filter_upwards [hgood] with z hz
    by_cases hm : z.2 ∈ 𝒜 z.1
    · simp only [Set.indicator_of_mem hm]
      exact pb_A_le e gr hτ0 hτ1 hk hz hg j z.1
    · simp only [Set.indicator_of_notMem hm, mul_zero, Finset.sum_const_zero, le_refl]

/-- `⟨(A_k(s_j) − H)_+⟩ = ⟨1_𝒜 A_k(s_j)⟩ − H ⟨1_𝒜⟩` for the events `𝒜_y = {A_k(s_j, y) > H}`. -/
private theorem pb_excess_eq (hν : IsProbabilityMeasure e.shift) (hτ0 : 0 ≤ e.τ) (hτ1 : e.τ ≤ 1)
    {Bs G₀ : ℝ} (hBs : 0 < Bs) {k : ℕ} (hk : (2 : ℝ) ^ k ≤ e.N) (j : ℕ) (H : ℝ) :
    e.retainExcess hν gr Bs G₀ k j H =
      e.cAvg hν gr (fun y => {ω | H < e.retainA gr Bs G₀ k ω j y})
          (fun y ω => e.retainA gr Bs G₀ k ω j y) -
        H * e.cAvg hν gr (fun y => {ω | H < e.retainA gr Bs G₀ k ω j y}) (fun _ _ => 1) := by
  set 𝒜 : ℝ × ℝ → Set (e.GridΩ ng) := fun y => {ω | H < e.retainA gr Bs G₀ k ω j y} with h𝒜def
  have h𝒜 : MeasurableSet {p : (ℝ × ℝ) × e.GridΩ ng | p.2 ∈ 𝒜 p.1} :=
    measurableSet_lt measurable_const (apertureTail_retainA_measurable e gr Bs G₀ k j)
  have hgood : ∀ᵐ z ∂((volume.restrict (torusBox e.N)).prod (e.gridLaw hν gr)),
      ∀ x, 0 ≤ e.str z.2.1 x :=
    Measure.quasiMeasurePreserving_snd.ae (e.grid_str_nonneg hν gr)
  have hA : Integrable (fun z : (ℝ × ℝ) × e.GridΩ ng => (𝒜 z.1).indicator
      (fun ω => e.retainA gr Bs G₀ k ω j z.1) z.2)
      ((volume.restrict (torusBox e.N)).prod (e.gridLaw hν gr)) := by
    refine pb_ind_integrable e gr hν h𝒜 (H := fun y ω => e.retainA gr Bs G₀ k ω j y)
      (apertureTail_retainA_measurable e gr Bs G₀ k j)
      (B := 256 * (e.N : ℝ) ^ 2 * clockTime gr j) ?_
    filter_upwards [hgood] with z hz
    obtain ⟨h1, h2, -⟩ := apertureTail_retainA_bounds e hτ0 hτ1 gr hBs G₀ hk hz j z.1
    rw [abs_of_nonneg h1]
    exact h2
  have h1 : Integrable (fun z : (ℝ × ℝ) × e.GridΩ ng =>
      (𝒜 z.1).indicator (fun _ => (1 : ℝ)) z.2)
      ((volume.restrict (torusBox e.N)).prod (e.gridLaw hν gr)) :=
    pb_ind_integrable e gr hν h𝒜 (H := fun _ _ => (1 : ℝ)) measurable_const (B := 1)
      (ae_of_all _ fun z => by simp)
  have key : ∀ y, (Set.univ : Set (e.GridΩ ng)).indicator
      (fun ω => max 0 (e.retainA gr Bs G₀ k ω j y - H)) =
      (𝒜 y).indicator (fun ω => e.retainA gr Bs G₀ k ω j y - H) := by
    intro y
    funext ω
    by_cases h : H < e.retainA gr Bs G₀ k ω j y
    · rw [Set.indicator_of_mem (Set.mem_univ _), Set.indicator_of_mem (show ω ∈ 𝒜 y from h),
        max_eq_right (by linarith)]
    · rw [Set.indicator_of_mem (Set.mem_univ _), Set.indicator_of_notMem (show ω ∉ 𝒜 y from h),
        max_eq_left (by linarith [not_lt.1 h])]
  have e1 : e.retainExcess hν gr Bs G₀ k j H =
      e.cAvg hν gr 𝒜 (fun y ω => e.retainA gr Bs G₀ k ω j y - H) := by
    unfold Removal.retainExcess Removal.cAvg
    simp only [key]
  have hpt : (fun z : (ℝ × ℝ) × e.GridΩ ng =>
      (𝒜 z.1).indicator (fun ω => e.retainA gr Bs G₀ k ω j z.1 - H) z.2) =
      fun z => (𝒜 z.1).indicator (fun ω => e.retainA gr Bs G₀ k ω j z.1) z.2 -
        H * (𝒜 z.1).indicator (fun _ => (1 : ℝ)) z.2 := by
    funext z
    by_cases hm : z.2 ∈ 𝒜 z.1
    · simp only [Set.indicator_of_mem hm]
      ring
    · simp only [Set.indicator_of_notMem hm]
      ring
  have hAH : Integrable (fun z : (ℝ × ℝ) × e.GridΩ ng =>
      (𝒜 z.1).indicator (fun ω => e.retainA gr Bs G₀ k ω j z.1 - H) z.2)
      ((volume.restrict (torusBox e.N)).prod (e.gridLaw hν gr)) := by
    rw [hpt]
    exact hA.sub (h1.const_mul H)
  rw [e1, pb_cAvg_prod e gr hν 𝒜 _ hAH, pb_cAvg_prod e gr hν 𝒜 _ hA,
    pb_cAvg_prod e gr hν 𝒜 _ h1, hpt, integral_sub hA (h1.const_mul H), integral_const_mul]
  ring

end Grid

/-! ### The scale rows for large `K` (§56 [sec:decay]) -/

/-- At `K⁴ ≤ ℬ`, `log ℬ ≤ (log K)⁴`, `K ≤ T ≤ K²`, `ε ≤ ℬ^{-100}`, `𝔣 ≤ K²` and box excess at
most `ℬ^{-15}`, the error terms of (54.5) [eq:C10] are at most `2 ℬ^{-10}` for large `K`. -/
private theorem pb_scale_rows {C G₀ : ℝ} (hC : 0 < C) (hG₀ : 500 ≤ G₀) :
    ∃ K₀ : ℝ, 3 ≤ K₀ ∧ ∀ K ℬ T ε f δ : ℝ, K₀ ≤ K → K ^ 4 ≤ ℬ →
      Real.log ℬ ≤ Real.log K ^ 4 → K ≤ T → T ≤ K ^ 2 → 0 ≤ ε → ε ≤ ℬ ^ (-100 : ℝ) →
      f ≤ K ^ 2 → δ ≤ ℬ ^ (-15 : ℝ) →
      C * δ + C * (ε + Real.exp (-T)) * T * f +
        C * (ℬ ^ G₀)⁻¹ * Real.sqrt ((1 + Real.log (ℬ ^ G₀)) * T * f) ≤
        2 * ℬ ^ (-10 : ℝ) := by
  obtain ⟨K₁, hK₁⟩ := eventually_atTop.1
    ((Real.isLittleO_pow_log_id_atTop (n := 4)).bound (c := 1 / 22) (by norm_num))
  refine ⟨max (max 3 K₁) (max (2 * C * (1 + G₀)) (2 * Real.log (2 * C))),
    (le_max_left _ _).trans (le_max_left _ _), ?_⟩
  intro K ℬ T ε f δ hK hbox hlog hKT hTK hε0 hε hf hδ
  have hK3 : 3 ≤ K := ((le_max_left _ _).trans (le_max_left _ _)).trans hK
  have hK0 : 0 < K := by linarith
  have hKC : 2 * C * (1 + G₀) ≤ K := ((le_max_left _ _).trans (le_max_right _ _)).trans hK
  have hKl : 2 * Real.log (2 * C) ≤ K := ((le_max_right _ _).trans (le_max_right _ _)).trans hK
  have hlog4 : Real.log K ^ 4 ≤ K / 22 := by
    have := hK₁ K (((le_max_right _ _).trans (le_max_left _ _)).trans hK)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, id, abs_of_nonneg (by positivity),
      abs_of_nonneg hK0.le] at this
    linarith
  have hKℬ : K ≤ ℬ := (le_self_pow₀ (by linarith) (by norm_num)).trans hbox
  have hℬ1 : 1 ≤ ℬ := by linarith
  have hℬ0 : 0 < ℬ := by linarith
  have hG : 0 ≤ G₀ := by linarith
  have h2CG : 2 * C * (1 + G₀) ≤ ℬ := hKC.trans hKℬ
  have h2C : 2 * C ≤ ℬ := (le_mul_of_one_le_right (by positivity) (by linarith)).trans h2CG
  have e10 : ℬ ^ (-10 : ℝ) = (ℬ ^ 10)⁻¹ := by
    rw [Real.rpow_neg hℬ0.le, ← Real.rpow_natCast]; norm_num
  have e15 : ℬ ^ (-15 : ℝ) = (ℬ ^ 15)⁻¹ := by
    rw [Real.rpow_neg hℬ0.le, ← Real.rpow_natCast]; norm_num
  have e100 : ℬ ^ (-100 : ℝ) = (ℬ ^ 100)⁻¹ := by
    rw [Real.rpow_neg hℬ0.le, ← Real.rpow_natCast]; norm_num
  have hX : 0 < (ℬ ^ 10)⁻¹ := by positivity
  have hT0 : 0 ≤ T := by linarith
  have hTK2 : T * K ^ 2 ≤ ℬ := by
    refine le_trans ?_ hbox
    calc T * K ^ 2 ≤ K ^ 2 * K ^ 2 := mul_le_mul_of_nonneg_right hTK (sq_nonneg _)
      _ = K ^ 4 := by ring
  have r1 : C * δ ≤ (ℬ ^ 10)⁻¹ / 2 := by
    have h5 : 2 * C ≤ ℬ ^ 5 := h2C.trans (le_self_pow₀ hℬ1 (by norm_num))
    have h6 : C * (ℬ ^ 5)⁻¹ ≤ 1 / 2 := by
      rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
      linarith
    calc C * δ ≤ C * (ℬ ^ 15)⁻¹ := mul_le_mul_of_nonneg_left (e15 ▸ hδ) hC.le
      _ = (ℬ ^ 10)⁻¹ * (C * (ℬ ^ 5)⁻¹) := by
          rw [show ℬ ^ 15 = ℬ ^ 10 * ℬ ^ 5 by ring, mul_inv]; ring
      _ ≤ (ℬ ^ 10)⁻¹ * (1 / 2) := mul_le_mul_of_nonneg_left h6 hX.le
      _ = (ℬ ^ 10)⁻¹ / 2 := by ring
  have r2 : C * ε * T * f ≤ (ℬ ^ 10)⁻¹ / 2 := by
    have h5 : 2 * C ≤ ℬ ^ 89 := h2C.trans (le_self_pow₀ hℬ1 (by norm_num))
    have h6 : C * (ℬ ^ 89)⁻¹ ≤ 1 / 2 := by
      rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
      linarith
    calc C * ε * T * f ≤ C * ε * T * K ^ 2 :=
          mul_le_mul_of_nonneg_left hf (mul_nonneg (mul_nonneg hC.le hε0) hT0)
      _ = C * ε * (T * K ^ 2) := by ring
      _ ≤ C * (ℬ ^ 100)⁻¹ * ℬ :=
          mul_le_mul (mul_le_mul_of_nonneg_left (e100 ▸ hε) hC.le) hTK2
            (mul_nonneg hT0 (sq_nonneg _)) (mul_nonneg hC.le (by positivity))
      _ = (ℬ ^ 10)⁻¹ * (C * (ℬ ^ 89)⁻¹) := by
          rw [show ℬ ^ 100 = ℬ ^ 10 * ℬ ^ 89 * ℬ by ring, mul_inv, mul_inv]
          field_simp
      _ ≤ (ℬ ^ 10)⁻¹ * (1 / 2) := mul_le_mul_of_nonneg_left h6 hX.le
      _ = (ℬ ^ 10)⁻¹ / 2 := by ring
  have r3 : C * Real.exp (-T) * T * f ≤ (ℬ ^ 10)⁻¹ / 2 := by
    have h5 : ℬ ^ 11 ≤ Real.exp (K / 2) := by
      calc ℬ ^ 11 = Real.exp (Real.log ℬ) ^ 11 := by rw [Real.exp_log hℬ0]
        _ = Real.exp ((11 : ℕ) * Real.log ℬ) := (Real.exp_natCast_mul _ _).symm
        _ ≤ Real.exp (K / 2) := Real.exp_le_exp.2 (by push_cast; linarith)
    have h6 : 2 * C ≤ Real.exp (K / 2) := by
      calc 2 * C = Real.exp (Real.log (2 * C)) := (Real.exp_log (by positivity)).symm
        _ ≤ Real.exp (K / 2) := Real.exp_le_exp.2 (by linarith)
    have h7 : 2 * C * ℬ ^ 11 ≤ Real.exp K := by
      calc 2 * C * ℬ ^ 11 ≤ Real.exp (K / 2) * Real.exp (K / 2) :=
            mul_le_mul h6 h5 (by positivity) (Real.exp_pos _).le
        _ = Real.exp K := by rw [← Real.exp_add, add_halves]
    have h8 : C * Real.exp (-K) * ℬ ≤ (ℬ ^ 10)⁻¹ / 2 := by
      rw [Real.exp_neg, inv_eq_one_div (ℬ ^ 10), div_div, le_div_iff₀ (by positivity)]
      calc C * (Real.exp K)⁻¹ * ℬ * (ℬ ^ 10 * 2) = (2 * C * ℬ ^ 11) * (Real.exp K)⁻¹ := by ring
        _ ≤ Real.exp K * (Real.exp K)⁻¹ :=
            mul_le_mul_of_nonneg_right h7 (inv_nonneg.2 (Real.exp_pos _).le)
        _ = 1 := mul_inv_cancel₀ (Real.exp_pos _).ne'
    refine le_trans ?_ h8
    calc C * Real.exp (-T) * T * f ≤ C * Real.exp (-T) * T * K ^ 2 :=
          mul_le_mul_of_nonneg_left hf (mul_nonneg (mul_nonneg hC.le (Real.exp_pos _).le) hT0)
      _ = C * Real.exp (-T) * (T * K ^ 2) := by ring
      _ ≤ C * Real.exp (-K) * ℬ :=
          mul_le_mul (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) hC.le) hTK2
            (mul_nonneg hT0 (sq_nonneg _)) (mul_nonneg hC.le (Real.exp_pos _).le)
  have r4 : C * (ℬ ^ G₀)⁻¹ * Real.sqrt ((1 + Real.log (ℬ ^ G₀)) * T * f) ≤
      (ℬ ^ 10)⁻¹ / 2 := by
    have hl0 : 0 ≤ Real.log ℬ := Real.log_nonneg hℬ1
    have hl1 : Real.log ℬ ≤ ℬ - 1 := Real.log_le_sub_one_of_pos hℬ0
    have h5 : 1 + G₀ * Real.log ℬ ≤ (1 + G₀) * ℬ := by
      nlinarith [mul_le_mul_of_nonneg_left hl1 hG]
    have h6 : Real.sqrt ((1 + Real.log (ℬ ^ G₀)) * T * f) ≤ (1 + G₀) * ℬ := by
      rw [Real.log_rpow hℬ0]
      refine Real.sqrt_le_iff.2 ⟨mul_nonneg (by linarith) hℬ0.le, ?_⟩
      have h7 : 0 ≤ 1 + G₀ * Real.log ℬ := add_nonneg zero_le_one (mul_nonneg hG hl0)
      calc (1 + G₀ * Real.log ℬ) * T * f ≤ (1 + G₀ * Real.log ℬ) * T * K ^ 2 :=
            mul_le_mul_of_nonneg_left hf (mul_nonneg h7 hT0)
        _ = (1 + G₀ * Real.log ℬ) * (T * K ^ 2) := by ring
        _ ≤ ((1 + G₀) * ℬ) * ℬ :=
            mul_le_mul h5 hTK2 (mul_nonneg hT0 (sq_nonneg _))
              (mul_nonneg (by linarith) hℬ0.le)
        _ ≤ ((1 + G₀) * ℬ) ^ 2 := by
            rw [sq]
            exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hℬ0.le (by linarith))
              (mul_nonneg (by linarith) hℬ0.le)
    have h8 : 2 * C * (1 + G₀) * ℬ ^ 11 ≤ ℬ ^ G₀ := by
      calc 2 * C * (1 + G₀) * ℬ ^ 11 ≤ ℬ * ℬ ^ 11 :=
            mul_le_mul_of_nonneg_right h2CG (by positivity)
        _ = ℬ ^ ((12 : ℕ) : ℝ) := by rw [Real.rpow_natCast]; ring
        _ ≤ ℬ ^ G₀ := Real.rpow_le_rpow_of_exponent_le hℬ1 (by push_cast; linarith)
    have hP : 0 < ℬ ^ G₀ := Real.rpow_pos_of_pos hℬ0 _
    calc C * (ℬ ^ G₀)⁻¹ * Real.sqrt ((1 + Real.log (ℬ ^ G₀)) * T * f)
        ≤ C * (ℬ ^ G₀)⁻¹ * ((1 + G₀) * ℬ) :=
          mul_le_mul_of_nonneg_left h6 (mul_nonneg hC.le (inv_nonneg.2 hP.le))
      _ ≤ (ℬ ^ 10)⁻¹ / 2 := by
          rw [inv_eq_one_div (ℬ ^ 10), div_div, le_div_iff₀ (by positivity)]
          calc C * (ℬ ^ G₀)⁻¹ * ((1 + G₀) * ℬ) * (ℬ ^ 10 * 2)
              = (2 * C * (1 + G₀) * ℬ ^ 11) * (ℬ ^ G₀)⁻¹ := by ring
            _ ≤ ℬ ^ G₀ * (ℬ ^ G₀)⁻¹ := mul_le_mul_of_nonneg_right h8 (inv_nonneg.2 hP.le)
            _ = 1 := mul_inv_cancel₀ hP.ne'
  have hsplit : C * (ε + Real.exp (-T)) * T * f =
      C * ε * T * f + C * Real.exp (-T) * T * f := by ring
  rw [hsplit, e10]
  linarith

/-! ### The pad bound (§56.1 [sub:decay-1]) -/

/-- The start of the iteration: small excess above `2 C_pad K` at every index and node. -/
theorem pad_bound {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) (Cbox G₀ af Cs : ℝ) (hCbox : 0 < Cbox)
    (hG₀ : 500 ≤ G₀) : ∃ Cpad₀ : ℝ, 0 < Cpad₀ ∧ ∀ Cpad : ℝ, Cpad₀ ≤ Cpad → ∃ K₀ : ℝ,
    ∀ K ℬ : ℝ, K₀ ≤ K → ∀ (T τ : ℝ) (N : ℕ) [NeZero N] (sig Astar : ℝ), 0 < sig → 0 < Astar →
    Scales K ℬ af Cs T τ N → ℬ ^ G₀ * 2 ^ topIndex T ≤ N → ∀ η : ℝ, 0 < η →
    ∀ κc q ε : ℝ, ∃ n₀ : ℕ, ∀ e : Removal, e.IsRegular →
      e.χ = χ → e.N = N → e.sig = sig → e.Astar = Astar → e.τ = τ → n₀ ≤ e.ncp →
      StageHyp e K ℬ af T κc q ε →
      (∃ l₀ : ℕ, 1 ≤ l₀ ∧ (l₀ : ℝ) ≤ Real.exp (af * K) ∧ ((e.N : ℝ) ^ 2)⁻¹ * ∑ z : Site e.N,
        ∫ w, max (boxAvg e.N l₀ (siteEnergy (e.initial w)) z - Cbox * K) 0 ∂e.law ≤
          ℬ ^ (-15 : ℝ)) →
      ∃ hν : IsProbabilityMeasure e.shift, ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ (ng : ℕ) (gr : GridNodes ng),
      StageGrid gr h₀ T → ∀ k : ℕ, Cs * K ≤ k → k ≤ topIndex T → ∀ j ≤ ng,
        e.retainExcess hν gr ℬ G₀ k j (2 * Cpad * K) ≤ ℬ ^ (-10 : ℝ) + η := by
  obtain ⟨C, hC, hIS⟩ := initial_selected hχ 64 (by norm_num)
  refine ⟨C * Cbox / 2, by positivity, fun Cpad hCpad => ?_⟩
  obtain ⟨K₀, hK₀3, hrows⟩ := pb_scale_rows hC hG₀
  refine ⟨K₀, fun K ℬ hK T τ N _ sig Astar hsig hAstar hsc hLN η hη κc q ε => ?_⟩
  by_cases hq : 0 < q
  swap
  · exact ⟨0, fun e _ _ _ _ _ _ _ hst _ => absurd hst.q_pos hq⟩
  have hK3 : 3 ≤ K := hK₀3.trans hK
  have hK1 : 1 ≤ K := by linarith
  have hK0 : 0 < K := by linarith
  have hℬ1 : 1 ≤ ℬ := (one_le_pow₀ hK1).trans hsc.box_ge
  have hℬ0 : 0 < ℬ := by linarith
  have hBG1 : 1 ≤ ℬ ^ G₀ := Real.one_le_rpow hℬ1 (by linarith)
  have hT2 : 2 < T := by linarith [hsc.time_ge]
  have hτ1 : τ < 1 := hsc.tau_le.trans_lt (Real.exp_lt_one_iff.2 (by linarith))
  have hLk : ∀ k ≤ topIndex T, ℬ ^ G₀ * 2 ^ k ≤ (N : ℝ) := fun k hk =>
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ one_le_two hk) (by positivity)).trans hLN
  -- one index and one box side
  have hone : ∀ k l : ℕ, ∃ n : ℕ, k ≤ topIndex T → 0 < l → (l : ℝ) ≤ 2 ^ k →
      ∀ e : Removal, e.IsRegular → e.χ = χ → e.N = N → e.sig = sig → e.Astar = Astar →
      e.τ = τ → n ≤ e.ncp → StageHyp e K ℬ af T κc q ε →
      ((e.N : ℝ) ^ 2)⁻¹ * ∑ z : Site e.N, ∫ w,
        max (boxAvg e.N l (siteEnergy (e.initial w)) z - Cbox * K) 0 ∂e.law ≤
          ℬ ^ (-15 : ℝ) →
      ∃ hν : IsProbabilityMeasure e.shift, ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ (ng : ℕ) (gr : GridNodes ng),
      GridFits gr h₀ T → ∀ j ≤ ng,
        e.retainExcess hν gr ℬ G₀ k j (2 * Cpad * K) ≤ ℬ ^ (-10 : ℝ) + η := by
    intro k l
    by_cases h : k ≤ topIndex T ∧ 0 < l ∧ (l : ℝ) ≤ 2 ^ k
    swap
    · exact ⟨0, fun h1 h2 h3 => absurd ⟨h1, h2, h3⟩ h⟩
    obtain ⟨hk, hl, hlk⟩ := h
    have hL : (2 : ℝ) ^ k ≤ ℬ ^ G₀ * 2 ^ k := le_mul_of_one_le_left (by positivity) hBG1
    have hR : 0 < ℬ ^ G₀ * 2 ^ k := mul_pos (by linarith) (by positivity)
    have hdens := stageG_density N hR (hLk k hk)
    obtain ⟨n, hn⟩ := hIS N sig Astar τ hsig hAstar T κc q ε hT2 hq hsc.tau_pos hsc.tau_le k
      (ℬ ^ G₀ * 2 ^ k) hL (hLk k hk) _ hdens l hl hlk Cbox K hCbox hK0 (2 * η) (by positivity)
    refine ⟨n, fun _ _ _ e hreg hχe hN hsig' hAs hτe hncp hst hbox => ?_⟩
    subst hN
    have hτ0' : 0 ≤ e.τ := by rw [hτe]; exact hsc.tau_pos.le
    have hτ1' : e.τ ≤ 1 := by rw [hτe]; exact hτ1.le
    have hk2 : (2 : ℝ) ^ k ≤ e.N := hL.trans (hLk k hk)
    obtain ⟨hν, h₀, hh₀, hmain⟩ := hn e hreg hχe rfl hsig' hAs hτe hncp hst.incident
    refine ⟨hν, h₀, hh₀, fun ng gr hfit j hj => ?_⟩
    have h𝒜 : MeasurableSet {p : (ℝ × ℝ) × e.GridΩ ng |
        p.2 ∈ {ω | 2 * Cpad * K < e.retainA gr ℬ G₀ k ω j p.1}} :=
      measurableSet_lt measurable_const (apertureTail_retainA_measurable e gr ℬ G₀ k j)
    have hfin := hmain ng gr hfit
      (fun y => {ω | 2 * Cpad * K < e.retainA gr ℬ G₀ k ω j y}) h𝒜 j hj
    dsimp only at hfin
    have hr : (2 : ℝ) ^ k / (ℬ ^ G₀ * 2 ^ k) = (ℬ ^ G₀)⁻¹ := by field_simp
    have hr' : (ℬ ^ G₀ * 2 ^ k) / 2 ^ k = ℬ ^ G₀ := by field_simp
    rw [hr, hr'] at hfin
    have hI := pb_cAvg_le_cInt e gr hν hτ0' hτ1' hℬ0 hk2 hdens
      (fun y => {ω | 2 * Cpad * K < e.retainA gr ℬ G₀ k ω j y}) h𝒜 j
    have hQ : 0 ≤ e.cAvg hν gr (fun y => {ω | 2 * Cpad * K < e.retainA gr ℬ G₀ k ω j y})
        (fun y ω => ∫ x in torusBox e.N, stageG e.N (ℬ ^ G₀ * 2 ^ k) (y - x) *
          testQ (scatW (e.nodeS ω j)) k x) :=
      pb_cAvg_nonneg e gr hν _ fun y ω => setIntegral_nonneg (is_tm_box_meas _) fun x _ =>
        mul_nonneg (hdens.nonneg _) (is_se_convPrev_nonneg e.N (fun z => Finset.sum_nonneg
          fun i _ => is_sd_rowEn_nonneg (fun _ _ => sq_nonneg _) _ i) k x)
    have hpA := pb_cAvg_nonneg e gr hν
      (fun y => {ω | 2 * Cpad * K < e.retainA gr ℬ G₀ k ω j y}) (H := fun _ _ => (1 : ℝ))
      (fun _ _ => zero_le_one)
    have hrow := hrows K ℬ T ε (e.fsup T) _ hK hsc.box_ge hsc.box_le hsc.time_ge hsc.time_le
      hst.eps_nonneg hst.eps_le hst.fsup_le hbox
    have hH : C * Cbox * K ≤ 2 * Cpad * K :=
      mul_le_mul_of_nonneg_right (by linarith) hK0.le
    have hp := mul_le_mul_of_nonneg_right hH hpA
    have hp' := mul_nonneg (mul_nonneg (mul_nonneg hC.le hCbox.le) hK0.le) hpA
    rw [pb_excess_eq e gr hν hτ0' hτ1' hℬ0 hk2 j]
    linarith only [hI, hQ, hfin, hrow, hp, hp']
  choose n hn using hone
  refine ⟨(Finset.range (topIndex T + 1) ×ˢ Finset.range (⌈Real.exp (af * K)⌉₊ + 1)).sup
    fun p => n p.1 p.2, fun e hreg hχe hN hsig' hAs hτe hncp hst ⟨l₀, hl₀1, hl₀, hbox⟩ => ?_⟩
  have hν : IsProbabilityMeasure e.shift := e.shift_isProb (by rw [hχe]; exact hχ)
  have hl₀r : l₀ ≤ ⌈Real.exp (af * K)⌉₊ := by exact_mod_cast hl₀.trans (Nat.le_ceil _)
  have hmesh : ∀ k : ℕ, ∃ h₀ : ℝ, 0 < h₀ ∧ (Cs * K ≤ k → k ≤ topIndex T →
      ∀ (ng : ℕ) (gr : GridNodes ng), GridFits gr h₀ T → ∀ j ≤ ng,
        e.retainExcess hν gr ℬ G₀ k j (2 * Cpad * K) ≤ ℬ ^ (-10 : ℝ) + η) := by
    intro k
    by_cases hk : Cs * K ≤ k ∧ k ≤ topIndex T
    swap
    · exact ⟨1, one_pos, fun h1 h2 => absurd ⟨h1, h2⟩ hk⟩
    obtain ⟨hk1, hk2⟩ := hk
    have hlk : (l₀ : ℝ) ≤ 2 ^ k := by
      have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
      have h1 : af * K ≤ (k : ℝ) * Real.log 2 := by
        have h2 : (af + 1) * K ≤ Cs * Real.log 2 * K :=
          mul_le_mul_of_nonneg_right hsc.first.le hK0.le
        have h3 : Cs * K * Real.log 2 ≤ k * Real.log 2 :=
          mul_le_mul_of_nonneg_right hk1 hlog2.le
        linarith
      calc (l₀ : ℝ) ≤ Real.exp (af * K) := hl₀
        _ ≤ Real.exp ((k : ℝ) * Real.log 2) := Real.exp_le_exp.2 h1
        _ = 2 ^ k := by rw [Real.exp_natCast_mul, Real.exp_log two_pos]
    have hnk : n k l₀ ≤ e.ncp :=
      (Finset.le_sup (f := fun p : ℕ × ℕ => n p.1 p.2) (b := (k, l₀)) (Finset.mem_product.2
        ⟨Finset.mem_range.2 (Nat.lt_succ_of_le hk2),
          Finset.mem_range.2 (Nat.lt_succ_of_le hl₀r)⟩)).trans hncp
    obtain ⟨_, h₀, hh₀, h⟩ := hn k l₀ hk2 hl₀1 hlk e hreg hχe hN hsig' hAs hτe hnk hst hbox
    exact ⟨h₀, hh₀, fun _ _ => h⟩
  choose h₀ hpos hh using hmesh
  obtain ⟨k₀, -, hmin⟩ := Finset.exists_min_image (Finset.range (topIndex T + 1)) h₀
    ⟨0, Finset.mem_range.2 (Nat.succ_pos _)⟩
  refine ⟨hν, h₀ k₀, hpos k₀, fun ng gr hfit k hk1 hk2 j hj => ?_⟩
  exact hh k hk1 hk2 ng gr (gridFits_mono hfit.1
    (hmin k (Finset.mem_range.2 (Nat.lt_succ_of_le hk2)))) j hj

end AndersonEdge
