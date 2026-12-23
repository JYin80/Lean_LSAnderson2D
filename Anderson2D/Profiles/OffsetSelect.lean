module

public import Anderson2D.Profiles.MovingEnergyStep
public import Anderson2D.Profiles.SpatialInputs
public import Anderson2D.Profiles.InitialSelectedPrime

/-!
# The choice of the offset

The quantity `C(u)` of §45.2.6 and the choice of an offset `u₀` in the window whose step data
satisfy the hypotheses of §44.1.1, (44.2) [eq:FS2], (45.25) [eq:FL16] and (45.27) [eq:FL18].
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Complex Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace Anderson2D.Variation

open Anderson2D.Transmission Anderson2D.Sampling Anderson2D.Boundary Anderson2D.Clock
open Anderson2D.Grid Anderson2D.Transmission.Resonant

/-- `C(u) = ⟨𝒟_{b(u,t)}(t)⟩ + [𝒵_{b(u,s)}]` of §45.2.6 on the grid, `ν = 1/16`. -/
def moveC (e : Experiment) (hν : IsProbabilityMeasure e.shift) {ng : ℕ} (gr : GridNodes ng)
    (𝒜 : ℝ × ℝ → Set (e.GridΩ ng)) (jt m a : ℕ) (Bs : ℝ) (g : ℝ × ℝ → ℝ) (u : ℝ) : ℝ :=
  e.cAvg hν gr 𝒜 (fun y ω => moveD e.N (1 / Real.log Bs) g (scatW (e.nodeS ω jt)) m
      (moveCurve a (Real.log Bs) (1 / 16) u (clockTime gr jt) (clockTime gr jt)) y) +
    e.cInt hν gr 𝒜 (fun k y ω => moveCen e.N Bs g (e.nodeS ω k) m
      (moveCurve a (Real.log Bs) (1 / 16) u (clockTime gr jt) (clockTime gr k)) y) jt

/-! ### Integrability and comparison on the grid -/

section OsGrid

variable (e : Experiment) (hν : IsProbabilityMeasure e.shift) {ng : ℕ} (gr : GridNodes ng)

/-- A jointly measurable function bounded almost surely in the sample is integrable for the
grid law times the box. -/
private theorem os_int (hmass : e.law Set.univ ≤ 1) {F : ℝ × ℝ → e.GridΩ ng → ℝ}
    (hm : Measurable fun p : (ℝ × ℝ) × e.GridΩ ng => F p.1 p.2) {B : ℝ}
    (hB : ∀ᵐ ω ∂e.gridLaw hν gr, ∀ y, |F y ω| ≤ B) :
    Integrable (fun p : e.GridΩ ng × (ℝ × ℝ) => F p.2 p.1)
      ((e.gridLaw hν gr).prod (volume.restrict (torusBox e.N))) := by
  have := si_grid_fin e hν gr hmass
  have := si_box_fin e.N
  refine Integrable.of_bound (hm.comp measurable_swap).aestronglyMeasurable B ?_
  have h := (Measure.quasiMeasurePreserving_fst (μ := e.gridLaw hν gr)
    (ν := volume.restrict (torusBox e.N))).ae hB
  filter_upwards [h] with p hp
  rw [Real.norm_eq_abs]
  exact hp p.2

/-- Centre averages are monotone for integrands integrable on the product and ordered almost
surely on the events. -/
private theorem os_cAvg_le (hmass : e.law Set.univ ≤ 1) (𝒜 : ℝ × ℝ → Set (e.GridΩ ng))
    (h𝒜 : MeasurableSet {p : (ℝ × ℝ) × e.GridΩ ng | p.2 ∈ 𝒜 p.1})
    {F F' : ℝ × ℝ → e.GridΩ ng → ℝ}
    (hF : Integrable (fun p : e.GridΩ ng × (ℝ × ℝ) => F p.2 p.1)
      ((e.gridLaw hν gr).prod (volume.restrict (torusBox e.N))))
    (hF' : Integrable (fun p : e.GridΩ ng × (ℝ × ℝ) => F' p.2 p.1)
      ((e.gridLaw hν gr).prod (volume.restrict (torusBox e.N))))
    (hle : ∀ y, ∀ᵐ ω ∂e.gridLaw hν gr, ω ∈ 𝒜 y → F y ω ≤ F' y ω) :
    e.cAvg hν gr 𝒜 F ≤ e.cAvg hν gr 𝒜 F' := by
  have := si_grid_fin e hν gr hmass
  have := si_box_fin e.N
  have : SFinite (e.gridLaw hν gr) := instSFiniteOfSigmaFinite
  have hE : MeasurableSet {p : e.GridΩ ng × (ℝ × ℝ) | p.1 ∈ 𝒜 p.2} := measurable_swap h𝒜
  have i1 := hF.indicator hE
  have i2 := hF'.indicator hE
  have j1 : Integrable (fun y => ∫ ω, (𝒜 y).indicator (F y) ω ∂e.gridLaw hν gr)
      (volume.restrict (torusBox e.N)) := i1.integral_prod_right
  have j2 : Integrable (fun y => ∫ ω, (𝒜 y).indicator (F' y) ω ∂e.gridLaw hν gr)
      (volume.restrict (torusBox e.N)) := i2.integral_prod_right
  have k1 : ∀ᵐ y ∂volume.restrict (torusBox e.N),
      Integrable (fun ω => (𝒜 y).indicator (F y) ω) (e.gridLaw hν gr) := i1.prod_left_ae
  have k2 : ∀ᵐ y ∂volume.restrict (torusBox e.N),
      Integrable (fun ω => (𝒜 y).indicator (F' y) ω) (e.gridLaw hν gr) := i2.prod_left_ae
  unfold Experiment.cAvg
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine integral_mono_ae j1 j2 ?_
  filter_upwards [k1, k2] with y h1 h2
  refine integral_mono_ae h1 h2 ?_
  filter_upwards [hle y] with ω hω
  simp only [Set.indicator]
  split_ifs with h
  · exact hω h
  · exact le_rfl

/-- The node states are almost surely symmetric unitaries. -/
private theorem os_guard (hτ0 : 0 ≤ e.τ) (hτ1 : e.τ ≤ 1) :
    ∀ᵐ ω ∂e.gridLaw hν gr, ∀ k, e.nodeS ω k ∈ unitaryGroup (Site e.N) ℂ ∧
      (e.nodeS ω k)ᵀ = e.nodeS ω k := by
  filter_upwards [si_guard_ae e hν gr] with ω hω k
  have := si_gS_unitary e hτ0 hτ1 ω k
  simpa only [hω, implies_true, ite_true] using this

/-- A function of the node state, jointly measurable and bounded at symmetric unitaries, is
integrable for the grid law times the box. -/
private theorem os_node_int (hmass : e.law Set.univ ≤ 1) (hτ0 : 0 ≤ e.τ) (hτ1 : e.τ ≤ 1)
    (k : ℕ) (F : Matrix (Site e.N) (Site e.N) ℂ → ℝ × ℝ → ℝ)
    (hm : Measurable fun p : (ℝ × ℝ) × e.GridΩ ng => F (e.nodeS p.2 k) p.1) {B : ℝ}
    (hB : ∀ S : Matrix (Site e.N) (Site e.N) ℂ, S ∈ unitaryGroup (Site e.N) ℂ → Sᵀ = S →
      ∀ y, |F S y| ≤ B) :
    Integrable (fun p : e.GridΩ ng × (ℝ × ℝ) => F (e.nodeS p.1 k) p.2)
      ((e.gridLaw hν gr).prod (volume.restrict (torusBox e.N))) :=
  os_int e hν gr hmass (F := fun y ω => F (e.nodeS ω k) y) hm (B := B)
    (by filter_upwards [os_guard e hν gr hτ0 hτ1] with ω hω y
        exact hB _ (hω k).1 (hω k).2 y)

/-- Centre averages of two functions of the node state ordered at symmetric unitaries. -/
private theorem os_node_le (hmass : e.law Set.univ ≤ 1) (hτ0 : 0 ≤ e.τ) (hτ1 : e.τ ≤ 1)
    (𝒜 : ℝ × ℝ → Set (e.GridΩ ng))
    (h𝒜 : MeasurableSet {p : (ℝ × ℝ) × e.GridΩ ng | p.2 ∈ 𝒜 p.1}) (k : ℕ)
    (F F' : Matrix (Site e.N) (Site e.N) ℂ → ℝ × ℝ → ℝ)
    (hm : Measurable fun p : (ℝ × ℝ) × e.GridΩ ng => F (e.nodeS p.2 k) p.1)
    (hm' : Measurable fun p : (ℝ × ℝ) × e.GridΩ ng => F' (e.nodeS p.2 k) p.1) {B B' : ℝ}
    (hB : ∀ S : Matrix (Site e.N) (Site e.N) ℂ, S ∈ unitaryGroup (Site e.N) ℂ → Sᵀ = S →
      ∀ y, |F S y| ≤ B)
    (hB' : ∀ S : Matrix (Site e.N) (Site e.N) ℂ, S ∈ unitaryGroup (Site e.N) ℂ → Sᵀ = S →
      ∀ y, |F' S y| ≤ B')
    (hle : ∀ S : Matrix (Site e.N) (Site e.N) ℂ, S ∈ unitaryGroup (Site e.N) ℂ → Sᵀ = S →
      ∀ y, F S y ≤ F' S y) :
    e.cAvg hν gr 𝒜 (fun y ω => F (e.nodeS ω k) y) ≤
      e.cAvg hν gr 𝒜 (fun y ω => F' (e.nodeS ω k) y) :=
  os_cAvg_le e hν gr hmass 𝒜 h𝒜 (os_node_int e hν gr hmass hτ0 hτ1 k F hm hB)
    (os_node_int e hν gr hmass hτ0 hτ1 k F' hm' hB') fun y => by
      filter_upwards [os_guard e hν gr hτ0 hτ1] with ω hω _
      exact hle _ (hω k).1 (hω k).2 y

/-- Grid integrals are monotone in node-wise ordered centre averages. -/
private theorem os_cInt_le (𝒜 : ℝ × ℝ → Set (e.GridΩ ng)) (j : ℕ)
    (H H' : ℕ → ℝ × ℝ → e.GridΩ ng → ℝ)
    (h : ∀ k < j, e.cAvg hν gr 𝒜 (H k) ≤ e.cAvg hν gr 𝒜 (H' k)) :
    e.cInt hν gr 𝒜 H j ≤ e.cInt hν gr 𝒜 H' j := by
  unfold Experiment.cInt
  exact Finset.sum_le_sum fun k hk =>
    mul_le_mul_of_nonneg_left (h k (Finset.mem_range.1 hk)) (si_step_nonneg gr k)

/-- Centre averages of integrands that agree almost surely at the node states. -/
private theorem os_cInt_congr (𝒜 : ℝ × ℝ → Set (e.GridΩ ng)) (j : ℕ)
    (H H' : ℕ → ℝ × ℝ → e.GridΩ ng → ℝ)
    (h : ∀ k < j, ∀ y, ∀ᵐ ω ∂e.gridLaw hν gr, H k y ω = H' k y ω) :
    e.cInt hν gr 𝒜 H j = e.cInt hν gr 𝒜 H' j := by
  unfold Experiment.cInt
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [si_cAvg_congr e hν gr 𝒜 (H k) (H' k) (h k (Finset.mem_range.1 hk))]

end OsGrid

/-! ### Measurability and bounds of the tests -/

section OsTests

variable {N : ℕ} [NeZero N]

/-- A function selected by a finite set with measurable membership events is measurable. -/
private theorem os_select {Q : Type*} [MeasurableSpace Q] {α : Type*} [Finite α]
    {h : Q → Finset α} (hh : ∀ a, MeasurableSet {p | a ∈ h p})
    {F : Finset α → Q → ℝ} (hF : ∀ s, Measurable (F s)) : Measurable fun p => F (h p) p := by
  classical
  have := Fintype.ofFinite α
  have hsum : (fun p => F (h p) p) = fun p => ∑ s : Finset α, if h p = s then F s p else 0 := by
    funext p
    rw [Finset.sum_ite_eq Finset.univ (h p) fun s => F s p]
    simp
  rw [hsum]
  refine Finset.measurable_sum _ fun s _ => Measurable.ite ?_ (hF s) measurable_const
  have : {p | h p = s} = ⋂ a, {p | a ∈ h p ↔ a ∈ s} := by
    ext p
    simp [Finset.ext_iff]
  rw [this]
  refine MeasurableSet.iInter fun a => ?_
  by_cases ha : a ∈ s
  · simpa only [ha, iff_true] using hh a
  · simp only [ha, iff_false]
    exact (hh a).compl

omit [NeZero N] in
/-- The kernels `K_{m+d,m}` are jointly measurable. -/
private theorem os_kerK_meas (m : ℕ) :
    ∀ d, Measurable fun p : (ℝ × ℝ) × (ℝ × ℝ) => kerK N m d p.1 p.2
  | 0 => measurable_const
  | 1 => (si_lam_cont N (by positivity)).measurable
  | d + 2 => by
    have hF : Measurable fun r : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ) =>
        sphereLam N (2 ^ (m + d + 2)) r.1.1 r.2 * kerK N m (d + 1) r.2 r.1.2 :=
      ((si_lam_cont N (by positivity)).measurable.comp
        (measurable_fst.fst.prodMk measurable_snd)).mul
        ((os_kerK_meas m (d + 1)).comp (measurable_snd.prodMk measurable_fst.snd))
    exact (hF.stronglyMeasurable.integral_prod_right'
      (ν := volume.restrict (torusBox N))).measurable

omit [NeZero N] in
/-- An average against a nonnegative kernel of unit mass of a function in `[0, B]` lies in
`[0, B]`. -/
private theorem os_avg_bd {K f : ℝ × ℝ → ℝ} (hK0 : ∀ z, 0 ≤ K z)
    (hK1 : ∫ z in torusBox N, K z = 1) {B : ℝ} (hf0 : ∀ z, 0 ≤ f z) (hfB : ∀ z, f z ≤ B) :
    0 ≤ ∫ z in torusBox N, K z * f z ∧ ∫ z in torusBox N, K z * f z ≤ B := by
  have hKi : IntegrableOn K (torusBox N) :=
    Integrable.of_integral_ne_zero (by rw [hK1]; exact one_ne_zero)
  refine ⟨integral_nonneg fun z => mul_nonneg (hK0 z) (hf0 z), ?_⟩
  calc ∫ z in torusBox N, K z * f z ≤ ∫ z in torusBox N, K z * B :=
        integral_mono_of_nonneg (ae_of_all _ fun z => mul_nonneg (hK0 z) (hf0 z))
          (hKi.mul_const B) (ae_of_all _ fun z => mul_le_mul_of_nonneg_left (hfB z) (hK0 z))
    _ = B := by rw [integral_mul_const, hK1, one_mul]

omit [NeZero N] in
/-- Averages against a nonnegative kernel of unit mass are monotone, for a measurable bounded
larger function. -/
private theorem os_avg_mono {K f f' : ℝ × ℝ → ℝ} (hK0 : ∀ z, 0 ≤ K z)
    (hK1 : ∫ z in torusBox N, K z = 1) (hf' : Measurable f') {B : ℝ} (hf0 : ∀ z, 0 ≤ f z)
    (hff : ∀ z, f z ≤ f' z) (hfB : ∀ z, f' z ≤ B) :
    ∫ z in torusBox N, K z * f z ≤ ∫ z in torusBox N, K z * f' z := by
  have hKi : IntegrableOn K (torusBox N) :=
    Integrable.of_integral_ne_zero (by rw [hK1]; exact one_ne_zero)
  have hi : IntegrableOn (fun z => K z * f' z) (torusBox N) :=
    (hKi.mul_const B).mono' (hKi.aestronglyMeasurable.mul hf'.aestronglyMeasurable)
      (ae_of_all _ fun z => by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hK0 z) ((hf0 z).trans (hff z)))]
        exact mul_le_mul_of_nonneg_left (hfB z) (hK0 z))
  exact integral_mono_of_nonneg (ae_of_all _ fun z => mul_nonneg (hK0 z) (hf0 z)) hi
    (ae_of_all _ fun z => mul_le_mul_of_nonneg_left (hff z) (hK0 z))

variable {X : Type*} [MeasurableSpace X]

/-- `Z_n` over a selection with measurable membership events is jointly measurable. -/
private theorem os_Z_meas {S : X → Matrix (Site N) (Site N) ℂ}
    (hS : ∀ i k, Measurable fun a => S a i k) {sel : X → Finset (Site N)}
    (hsel : ∀ i, MeasurableSet {a | i ∈ sel a}) (n : ℕ) :
    Measurable fun p : X × (ℝ × ℝ) => testZ (scatW (S p.1)) (sel p.1) n p.2 := by
  have hF : ∀ s : Finset (Site N),
      Measurable fun p : X × (ℝ × ℝ) => testZ (scatW (S p.1)) s n p.2 := fun s =>
    is_conv_meas n (u := fun a y => ∑ i ∈ s, rowZ (scatW (S a)) (sphereTest N (2 ^ n) y) i)
      (Finset.measurable_sum _ fun i _ => is_rowZ_meas hS _ i)
  have hh : ∀ i, MeasurableSet {p : X × (ℝ × ℝ) | i ∈ sel p.1} := fun i =>
    measurable_fst (hsel i)
  exact os_select (h := fun p : X × (ℝ × ℝ) => sel p.1) hh
    (F := fun s p => testZ (scatW (S p.1)) s n p.2) hF

/-- `Z_n` is monotone in the selection. -/
private theorem os_Z_mono (S : Matrix (Site N) (Site N) ℂ) {s t : Finset (Site N)}
    (hst : s ⊆ t) (n : ℕ) (x : ℝ × ℝ) :
    testZ (scatW S) s n x ≤ testZ (scatW S) t n x := by
  have hc : ∀ u : Finset (Site N),
      Continuous fun y => ∑ i ∈ u, rowZ (scatW S) (sphereTest N (2 ^ n) y) i := fun u =>
    continuous_finsetSum _ fun i _ => si_rowZ_cont S _ i
  exact is_se_convPrev_mono N (hc s) (hc t) (fun y => Finset.sum_le_sum_of_subset_of_nonneg hst
    fun i _ _ => (is_rowZ_nonneg_le _ y i).1) n x

/-- `0 ≤ Z_n ≤ 256 N²` over every selection, at a unitary state with `R_n ≤ N`. -/
private theorem os_Z_bd {S : Matrix (Site N) (Site N) ℂ} (hS : S ∈ unitaryGroup (Site N) ℂ)
    {n : ℕ} (hn : (2 : ℝ) ^ n ≤ N) (s : Finset (Site N)) (x : ℝ × ℝ) :
    0 ≤ testZ (scatW S) s n x ∧ testZ (scatW S) s n x ≤ 256 * (N : ℝ) ^ 2 :=
  ⟨is_se_convPrev_nonneg N (fun y => Finset.sum_nonneg fun i _ => (is_rowZ_nonneg_le _ y i).1)
    n x, (os_Z_mono S (Finset.subset_univ s) n x).trans (is_Z_bound hS hn x).2⟩

/-- The inner smoothing `K_{m,k} ∗ Q_k` (`Q_m` at `k = m`) is jointly measurable. -/
private theorem os_inner_meas {S : X → Matrix (Site N) (Site N) ℂ}
    (hS : ∀ i k, Measurable fun a => S a i k) (m k : ℕ) :
    Measurable fun p : X × (ℝ × ℝ) => if k < m then
      ∫ z in torusBox N, kerK N k (m - k) p.2 z * testQ (scatW (S p.1)) k z
      else testQ (scatW (S p.1)) k p.2 := by
  by_cases h : k < m
  · simp only [h, ite_true]
    have h1 : Measurable fun r : (X × (ℝ × ℝ)) × (ℝ × ℝ) => kerK N k (m - k) r.1.2 r.2 :=
      (os_kerK_meas k (m - k)).comp (measurable_fst.snd.prodMk measurable_snd)
    have hQ : Measurable fun p : X × (ℝ × ℝ) => testQ (scatW (S p.1)) k p.2 := is_Q_meas hS k
    have h2 : Measurable fun r : (X × (ℝ × ℝ)) × (ℝ × ℝ) => testQ (scatW (S r.1.1)) k r.2 :=
      hQ.comp (f := fun r : (X × (ℝ × ℝ)) × (ℝ × ℝ) => (r.1.1, r.2)) (by fun_prop)
    have hF : Measurable fun r : (X × (ℝ × ℝ)) × (ℝ × ℝ) =>
        kerK N k (m - k) r.1.2 r.2 * testQ (scatW (S r.1.1)) k r.2 := h1.mul h2
    exact (hF.stronglyMeasurable.integral_prod_right'
      (ν := volume.restrict (torusBox N))).measurable
  · simp only [h, ite_false]
    exact is_Q_meas hS k

/-- The inner smoothing lies in `[0, 256 N²]` at a unitary state, `k ≤ m`, `R_m ≤ N`. -/
private theorem os_inner_bd {S : Matrix (Site N) (Site N) ℂ} (hS : S ∈ unitaryGroup (Site N) ℂ)
    {m k : ℕ} (hk : k ≤ m) (hm : (2 : ℝ) ^ m ≤ N) (x : ℝ × ℝ) :
    0 ≤ (if k < m then ∫ z in torusBox N, kerK N k (m - k) x z * testQ (scatW S) k z
      else testQ (scatW S) k x) ∧
    (if k < m then ∫ z in torusBox N, kerK N k (m - k) x z * testQ (scatW S) k z
      else testQ (scatW S) k x) ≤ 256 * (N : ℝ) ^ 2 := by
  have hkN : (2 : ℝ) ^ k ≤ N := (pow_le_pow_right₀ (by norm_num) hk).trans hm
  by_cases h : k < m
  · simp only [h, ite_true]
    have hK := (kerK_mass N).1 k (m - k) (by omega) x
    exact os_avg_bd (fun z => (hK z).1) (hK x).2.2 (fun z => (is_Q_bound hS hkN z).1)
      fun z => (is_Q_bound hS hkN z).2
  · simp only [h, ite_false]
    exact is_Q_bound hS hkN x

end OsTests

/-! ### The smoothed tests `Q_k^y`, `𝒟_b`, `𝒵_b` of (45.14) [eq:FL5] -/

section OsMove

variable {N : ℕ} [NeZero N]

omit [NeZero N] in
/-- The product of a kernel of unit mass and a measurable bounded function is integrable on the
box. -/
private theorem os_kint {K f : ℝ × ℝ → ℝ} (hK0 : ∀ z, 0 ≤ K z)
    (hK1 : ∫ z in torusBox N, K z = 1) (hf : Measurable f) {B : ℝ} (hfB : ∀ z, |f z| ≤ B) :
    IntegrableOn (fun z => K z * f z) (torusBox N) := by
  have hKi : IntegrableOn K (torusBox N) :=
    Integrable.of_integral_ne_zero (by rw [hK1]; exact one_ne_zero)
  exact (hKi.mul_const B).mono' (hKi.aestronglyMeasurable.mul hf.aestronglyMeasurable)
    (ae_of_all _ fun z => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hK0 z)]
      exact mul_le_mul_of_nonneg_left (hfB z) (hK0 z))

omit [NeZero N] in
/-- `Z_n` over a fixed selection is measurable in the point. -/
private theorem os_Z_meas1 (S : Matrix (Site N) (Site N) ℂ) [NeZero N] (s : Finset (Site N))
    (n : ℕ) : Measurable fun x => testZ (scatW S) s n x := by
  have h := os_Z_meas (X := Unit) (S := fun _ => S) (fun _ _ => measurable_const)
    (sel := fun _ => s) (fun _ => MeasurableSet.const _) n
  exact h.comp (f := fun x : ℝ × ℝ => ((), x)) (by fun_prop)

/-- `Q_k^y` is jointly measurable in the centre and a parameter of the state. -/
private theorem os_Q_meas {X : Type*} [MeasurableSpace X] {C₀ L : ℝ} {g : ℝ × ℝ → ℝ}
    (hg : TorusDensity N C₀ L g) {S : X → Matrix (Site N) (Site N) ℂ}
    (hS : ∀ i k, Measurable fun a => S a i k) (m k : ℕ) :
    Measurable fun q : (ℝ × ℝ) × X => moveQ N g (scatW (S q.2)) m k q.1 :=
  is_gint_meas hg.meas (F := fun a x => if k < m then
      ∫ z in torusBox N, kerK N k (m - k) x z * testQ (scatW (S a)) k z
      else testQ (scatW (S a)) k x) (os_inner_meas hS m k)

/-- `0 ≤ Q_k^y ≤ 256 N²` at a unitary state, `k ≤ m`, `R_m ≤ N`. -/
private theorem os_Q_bd {C₀ L : ℝ} {g : ℝ × ℝ → ℝ} (hg : TorusDensity N C₀ L g)
    {S : Matrix (Site N) (Site N) ℂ} (hS : S ∈ unitaryGroup (Site N) ℂ) {m k : ℕ} (hk : k ≤ m)
    (hm : (2 : ℝ) ^ m ≤ N) (y : ℝ × ℝ) :
    0 ≤ moveQ N g (scatW S) m k y ∧ moveQ N g (scatW S) m k y ≤ 256 * (N : ℝ) ^ 2 :=
  os_avg_bd (K := fun x => g (y - x)) (fun _ => hg.nonneg _) (is_tm_dens_flip hg y)
    (fun x => (os_inner_bd hS hk hm x).1) fun x => (os_inner_bd hS hk hm x).2

/-- `Q_m^y = (g ∗ Q_m)(y)`. -/
private theorem os_Q_top (g : ℝ × ℝ → ℝ) (W : Site N → Site N → ℝ) (m : ℕ) (y : ℝ × ℝ) :
    moveQ N g W m m y = ∫ x in torusBox N, g (y - x) * testQ W m x := by
  simp [moveQ, moveSmooth]

/-- `Q_{k−1}^y ≤ Q_k^y` for `1 ≤ k ≤ m`, from the sign of the `b`-derivative of
§45.2.2 for every `β > 0`. -/
private theorem os_Q_succ {C₀ L : ℝ} {g : ℝ × ℝ → ℝ} (hg : TorusDensity N C₀ L g) {m : ℕ}
    (hm : (2 : ℝ) ^ m ≤ N) {S : Matrix (Site N) (Site N) ℂ} (hS : S ∈ unitaryGroup (Site N) ℂ)
    (hSs : Sᵀ = S) (y : ℝ × ℝ) {k : ℕ} (hk1 : 1 ≤ k) (hkm : k ≤ m) :
    moveQ N g (scatW S) m (k - 1) y ≤ moveQ N g (scatW S) m k y := by
  set Δ : ℕ → ℝ := fun l => moveQ N g (scatW S) m l y - moveQ N g (scatW S) m (l - 1) y
    with hΔ
  by_contra hneg
  have hd : Δ k < 0 := by simp only [hΔ]; linarith
  set A : ℝ := ∑ l ∈ Finset.Icc 1 m, |Δ l| with hA
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun l _ => abs_nonneg _
  set β : ℝ := (A + 1) / (-Δ k) with hβ
  have hβ0 : 0 < β := div_pos (by linarith) (by linarith)
  have hder := (move_nonneg N hβ0 g hg m hm S hS hSs (k : ℝ) y).1
  have hkmem : k ∈ Finset.Icc 1 m := Finset.mem_Icc.2 ⟨hk1, hkm⟩
  have hexp : Real.exp (-β) * A < -Δ k := by
    have h1 : 1 + β ≤ Real.exp β := by linarith [Real.add_one_le_exp β]
    have h2 : Real.exp (-β) ≤ 1 / (1 + β) := by
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ (by linarith) h1
    have h3 : 1 / (1 + β) * A < -Δ k := by
      rw [div_mul_eq_mul_div, one_mul, div_lt_iff₀ (by linarith)]
      have : β * (-Δ k) = A + 1 := by
        rw [hβ]; exact div_mul_cancel₀ (A + 1) (neg_ne_zero.2 hd.ne)
      nlinarith
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right h2 hA0) h3
  have hterm : ∀ l ∈ (Finset.Icc 1 m).erase k,
      movePsi β ((l : ℝ) - k) * Δ l ≤ β / 2 * Real.exp (-β) * |Δ l| := by
    intro l hl
    have hlk : l ≠ k := (Finset.mem_erase.1 hl).1
    have habs : (1 : ℝ) ≤ |(l : ℝ) - k| := by
      rcases Nat.lt_or_gt_of_ne hlk with h | h
      · have : (l : ℝ) + 1 ≤ k := by exact_mod_cast h
        rw [abs_of_neg (by linarith)]
        linarith
      · have : (k : ℝ) + 1 ≤ l := by exact_mod_cast h
        rw [abs_of_pos (by linarith)]
        linarith
    have hψ : movePsi β ((l : ℝ) - k) ≤ β / 2 * Real.exp (-β) := by
      unfold movePsi
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith)) (by positivity)
    have hψ0 : 0 ≤ movePsi β ((l : ℝ) - k) := by unfold movePsi; positivity
    calc movePsi β ((l : ℝ) - k) * Δ l ≤ movePsi β ((l : ℝ) - k) * |Δ l| :=
          mul_le_mul_of_nonneg_left (le_abs_self _) hψ0
      _ ≤ β / 2 * Real.exp (-β) * |Δ l| := mul_le_mul_of_nonneg_right hψ (abs_nonneg _)
  have hsum : moveDer N β g (scatW S) m (k : ℝ) y ≤ β / 2 * (Δ k + Real.exp (-β) * A) := by
    unfold moveDer
    rw [← Finset.add_sum_erase _ _ hkmem]
    have hk0 : movePsi β ((k : ℝ) - k) = β / 2 := by simp [movePsi]
    have hrest : ∑ l ∈ (Finset.Icc 1 m).erase k, movePsi β ((l : ℝ) - k) *
        (moveQ N g (scatW S) m l y - moveQ N g (scatW S) m (l - 1) y) ≤
        β / 2 * Real.exp (-β) * A := by
      calc _ ≤ ∑ l ∈ (Finset.Icc 1 m).erase k, β / 2 * Real.exp (-β) * |Δ l| :=
            Finset.sum_le_sum hterm
        _ = β / 2 * Real.exp (-β) * ∑ l ∈ (Finset.Icc 1 m).erase k, |Δ l| := by
            rw [Finset.mul_sum]
        _ ≤ β / 2 * Real.exp (-β) * A := mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
              fun l _ _ => abs_nonneg _) (by positivity)
    rw [hk0]
    have : β / 2 * (moveQ N g (scatW S) m k y - moveQ N g (scatW S) m (k - 1) y) =
        β / 2 * Δ k := rfl
    linarith
  have : β / 2 * (Δ k + Real.exp (-β) * A) < 0 :=
    mul_neg_of_pos_of_neg (by positivity) (by linarith)
  linarith

/-- `Q_k^y ≤ Q_l^y` for `k ≤ l ≤ m`. -/
private theorem os_Q_le {C₀ L : ℝ} {g : ℝ × ℝ → ℝ} (hg : TorusDensity N C₀ L g) {m : ℕ}
    (hm : (2 : ℝ) ^ m ≤ N) {S : Matrix (Site N) (Site N) ℂ} (hS : S ∈ unitaryGroup (Site N) ℂ)
    (hSs : Sᵀ = S) (y : ℝ × ℝ) {k l : ℕ} (hkl : k ≤ l) (hl : l ≤ m) :
    moveQ N g (scatW S) m k y ≤ moveQ N g (scatW S) m l y := by
  induction l, hkl using Nat.le_induction with
  | base => exact le_rfl
  | succ l hkl ih =>
    have := os_Q_succ hg hm hS hSs y (k := l + 1) (by omega) hl
    simp only [Nat.add_sub_cancel] at this
    exact (ih (by omega)).trans this

/-- `𝒟_b^y = Q_m^y − Σ_k ω_b(k) Q_k^y`. -/
private theorem os_D_eq {β : ℝ} (hβ : 0 < β) (g : ℝ × ℝ → ℝ) (W : Site N → Site N → ℝ) (m : ℕ)
    (b : ℝ) (y : ℝ × ℝ) :
    moveD N β g W m b y = moveQ N g W m m y -
      ∑ k ∈ Finset.range (m + 1), moveW β m b k * moveQ N g W m k y := by
  unfold moveD
  simp_rw [mul_sub]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, (moveW_prob hβ m b).2, one_mul]

/-- `𝒟_b^y` is nonincreasing in `b` (§45.2.2). -/
private theorem os_D_anti {β C₀ L : ℝ} (hβ : 0 < β) {g : ℝ × ℝ → ℝ}
    (hg : TorusDensity N C₀ L g) {m : ℕ} (hm : (2 : ℝ) ^ m ≤ N)
    {S : Matrix (Site N) (Site N) ℂ} (hS : S ∈ unitaryGroup (Site N) ℂ) (hSs : Sᵀ = S)
    (y : ℝ × ℝ) {b b' : ℝ} (hbb : b ≤ b') :
    moveD N β g (scatW S) m b' y ≤ moveD N β g (scatW S) m b y := by
  have hmono : Monotone fun b => ∑ k ∈ Finset.range (m + 1),
      moveW β m b k * moveQ N g (scatW S) m k y := by
    refine monotone_of_deriv_nonneg (fun b => (move_deriv N β g (scatW S) m y b).differentiableAt)
      fun b => ?_
    rw [(move_deriv N β g (scatW S) m y b).deriv]
    exact (move_nonneg N hβ g hg m hm S hS hSs b y).1
  rw [os_D_eq hβ, os_D_eq hβ]
  linarith [hmono hbb]

/-- `0 ≤ 𝒟_b^y ≤ 256 N²` at a symmetric unitary state. -/
private theorem os_D_bd {β C₀ L : ℝ} (hβ : 0 < β) {g : ℝ × ℝ → ℝ}
    (hg : TorusDensity N C₀ L g) {m : ℕ} (hm : (2 : ℝ) ^ m ≤ N)
    {S : Matrix (Site N) (Site N) ℂ} (hS : S ∈ unitaryGroup (Site N) ℂ) (hSs : Sᵀ = S)
    (b : ℝ) (y : ℝ × ℝ) :
    0 ≤ moveD N β g (scatW S) m b y ∧ moveD N β g (scatW S) m b y ≤ 256 * (N : ℝ) ^ 2 := by
  refine ⟨(move_nonneg N hβ g hg m hm S hS hSs b y).2, ?_⟩
  rw [os_D_eq hβ]
  have h0 : 0 ≤ ∑ k ∈ Finset.range (m + 1), moveW β m b k * moveQ N g (scatW S) m k y :=
    Finset.sum_nonneg fun k hk => mul_nonneg ((moveW_prob hβ m b).1 k)
      (os_Q_bd hg hS (by have := Finset.mem_range.1 hk; omega) hm y).1
  linarith [(os_Q_bd hg hS le_rfl hm y).2]

/-- `𝒟_b^y ≤ (g ∗ Q_m)(y)`. -/
private theorem os_D_le_Q {β C₀ L : ℝ} (hβ : 0 < β) {g : ℝ × ℝ → ℝ}
    (hg : TorusDensity N C₀ L g) {m : ℕ} (hm : (2 : ℝ) ^ m ≤ N)
    {S : Matrix (Site N) (Site N) ℂ} (hS : S ∈ unitaryGroup (Site N) ℂ) (b : ℝ) (y : ℝ × ℝ) :
    moveD N β g (scatW S) m b y ≤ ∫ x in torusBox N, g (y - x) * testQ (scatW S) m x := by
  rw [os_D_eq hβ, ← os_Q_top]
  have h0 : 0 ≤ ∑ k ∈ Finset.range (m + 1), moveW β m b k * moveQ N g (scatW S) m k y :=
    Finset.sum_nonneg fun k hk => mul_nonneg ((moveW_prob hβ m b).1 k)
      (os_Q_bd hg hS (by have := Finset.mem_range.1 hk; omega) hm y).1
  linarith

/-- `𝒟_b^y` is jointly measurable in the centre and a parameter of the state. -/
private theorem os_D_meas {X : Type*} [MeasurableSpace X] {C₀ L : ℝ} {g : ℝ × ℝ → ℝ}
    (hg : TorusDensity N C₀ L g) {S : X → Matrix (Site N) (Site N) ℂ}
    (hS : ∀ i k, Measurable fun a => S a i k) (β : ℝ) (m : ℕ) (b : ℝ) :
    Measurable fun q : (ℝ × ℝ) × X => moveD N β g (scatW (S q.2)) m b q.1 :=
  Finset.measurable_sum _ fun k _ => measurable_const.mul
    ((os_Q_meas hg hS m m).sub (os_Q_meas hg hS m k))

/-- The terminal test: `(g ∗ B_{m,j})(y) ≤ 2𝒟_b^y` for `j ≤ b < j + 1`, since at least half the
mass of `ω_b` lies at or below `j` (§45.2.6). -/
private theorem os_terminal {β C₀ L : ℝ} (hβ : 0 < β) {g : ℝ × ℝ → ℝ}
    (hg : TorusDensity N C₀ L g) {m : ℕ} (hm : (2 : ℝ) ^ m ≤ N)
    {S : Matrix (Site N) (Site N) ℂ} (hS : S ∈ unitaryGroup (Site N) ℂ) (hSs : Sᵀ = S)
    {j : ℕ} {b : ℝ} (hbj : b < j + 1) (y : ℝ × ℝ) :
    ∫ x in torusBox N, g (y - x) * testB (scatW S) m j x ≤ 2 * moveD N β g (scatW S) m b y := by
  have hD0 := (os_D_bd hβ hg hm hS hSs b y).1
  by_cases hmj : m ≤ j
  · simp only [testB, hmj, ite_true, mul_zero, integral_zero]
    linarith
  rw [not_le] at hmj
  have hjN : (2 : ℝ) ^ j ≤ N := (pow_le_pow_right₀ (by norm_num) hmj.le).trans hm
  have hK := (kerK_mass N).1 j (m - j) (by omega)
  have hQm : Measurable (testQ (scatW S) m) := by
    have := is_Q_meas (X := Unit) (S := fun _ => S) (fun _ _ => measurable_const) m
    exact this.comp (f := fun x : ℝ × ℝ => ((), x)) (by fun_prop)
  have hQj : Measurable (testQ (scatW S) j) := by
    have := is_Q_meas (X := Unit) (S := fun _ => S) (fun _ _ => measurable_const) j
    exact this.comp (f := fun x : ℝ × ℝ => ((), x)) (by fun_prop)
  have hIm : Measurable fun x => ∫ z in torusBox N, kerK N j (m - j) x z * testQ (scatW S) j z := by
    have h1 : Measurable fun r : (ℝ × ℝ) × (ℝ × ℝ) => kerK N j (m - j) r.1 r.2 *
        testQ (scatW S) j r.2 := (os_kerK_meas j (m - j)).mul (hQj.comp measurable_snd)
    exact (h1.stronglyMeasurable.integral_prod_right'
      (ν := volume.restrict (torusBox N))).measurable
  have hIb := fun x => os_inner_bd (m := m) (k := j) hS hmj.le hm x
  simp only [hmj, ite_true] at hIb
  have hgf := is_tm_dens_flip hg y
  have i1 : IntegrableOn (fun x => g (y - x) * testQ (scatW S) m x) (torusBox N) :=
    os_kint (K := fun x => g (y - x)) (fun _ => hg.nonneg _) hgf hQm (B := 256 * (N : ℝ) ^ 2)
      fun x => by rw [abs_of_nonneg (is_Q_bound hS hm x).1]; exact (is_Q_bound hS hm x).2
  have i2 : IntegrableOn (fun x => g (y - x) *
      ∫ z in torusBox N, kerK N j (m - j) x z * testQ (scatW S) j z) (torusBox N) :=
    os_kint (K := fun x => g (y - x)) (fun _ => hg.nonneg _) hgf hIm (B := 256 * (N : ℝ) ^ 2)
      fun x => by rw [abs_of_nonneg (hIb x).1]; exact (hIb x).2
  have hB : ∫ x in torusBox N, g (y - x) * testB (scatW S) m j x =
      moveQ N g (scatW S) m m y - moveQ N g (scatW S) m j y := by
    rw [os_Q_top]
    have : moveQ N g (scatW S) m j y = ∫ x in torusBox N, g (y - x) *
        ∫ z in torusBox N, kerK N j (m - j) x z * testQ (scatW S) j z := by
      simp [moveQ, moveSmooth, hmj]
    rw [this, ← integral_sub i1 i2]
    refine setIntegral_congr_fun (si_box_meas N) fun x _ => ?_
    simp only [testB, not_le.2 hmj, ite_false]
    ring
  rw [hB]
  -- half the mass of `ω_b` lies at or below `j`
  have hW := moveW_prob hβ m b
  have hhalf : 1 / 2 ≤ ∑ k ∈ Finset.range (j + 1), moveW β m b k := by
    unfold moveW
    rw [Finset.sum_range_sub (fun k => moveCdfAt β m b k) (j + 1)]
    have h0 : moveCdfAt β m b 0 = 0 := by simp [moveCdfAt]
    rw [h0, sub_zero]
    unfold moveCdfAt
    simp only [Nat.add_one_ne_zero, ite_false]
    split_ifs with h
    · unfold moveCdf
      have hv : 0 < ((j + 1 : ℕ) : ℝ) - b := by push_cast; linarith
      simp only [not_le.2 hv, ite_false]
      have : Real.exp (-(β * (((j + 1 : ℕ) : ℝ) - b))) ≤ 1 :=
        Real.exp_le_one_iff.2 (by nlinarith)
      linarith
    · norm_num
  have hQm0 : moveQ N g (scatW S) m j y ≤ moveQ N g (scatW S) m m y :=
    os_Q_le hg hm hS hSs y hmj.le le_rfl
  have hlow : (moveQ N g (scatW S) m m y - moveQ N g (scatW S) m j y) *
      ∑ k ∈ Finset.range (j + 1), moveW β m b k ≤ moveD N β g (scatW S) m b y := by
    unfold moveD
    rw [Finset.mul_sum]
    calc ∑ k ∈ Finset.range (j + 1), (moveQ N g (scatW S) m m y -
          moveQ N g (scatW S) m j y) * moveW β m b k
        ≤ ∑ k ∈ Finset.range (j + 1), moveW β m b k *
          (moveQ N g (scatW S) m m y - moveQ N g (scatW S) m k y) := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hkj := Finset.mem_range.1 hk
          have := os_Q_le hg hm hS hSs y (k := k) (l := j) (by omega) hmj.le
          nlinarith [hW.1 k]
      _ ≤ ∑ k ∈ Finset.range (m + 1), moveW β m b k *
          (moveQ N g (scatW S) m m y - moveQ N g (scatW S) m k y) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.range_subset_range.2 (by omega)) fun k hk _ => ?_
          exact mul_nonneg (hW.1 k) (sub_nonneg.2 (os_Q_le hg hm hS hSs y
            (by have := Finset.mem_range.1 hk; omega) le_rfl))
  nlinarith

/-- `𝒵_b^y` (the moving centroid test) is jointly measurable in the centre and a parameter. -/
private theorem os_Cen_meas {X : Type*} [MeasurableSpace X] {C₀ L : ℝ} {g : ℝ × ℝ → ℝ}
    (hg : TorusDensity N C₀ L g) {S : X → Matrix (Site N) (Site N) ℂ}
    (hS : ∀ i k, Measurable fun a => S a i k) (Bs : ℝ) (m : ℕ) (b : ℝ) :
    Measurable fun q : (ℝ × ℝ) × X => moveCen N Bs g (S q.2) m b q.1 := by
  have hE : ∀ j, Measurable fun a => moveRowE N (S a) j := fun j =>
    (Finset.measurable_sum _ fun k _ => (si_W_meas hS j k).mul measurable_const).div
      (si_alpha_meas hS j)
  have hsel : ∀ j, MeasurableSet {a | j ∈ Finset.univ.filter fun i =>
      Bs ^ (100 : ℝ) * (2 : ℝ) ^ (2 * b) ≤ moveRowE N (S a) i} := fun j => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact measurableSet_le measurable_const (hE j)
  exact is_gint_meas hg.meas (F := fun a x => testZ (scatW (S a)) (Finset.univ.filter fun i =>
    Bs ^ (100 : ℝ) * (2 : ℝ) ^ (2 * b) ≤ moveRowE N (S a) i) m x) (os_Z_meas hS hsel m)

/-- `0 ≤ 𝒵_b^y ≤ 256 N²` at a unitary state. -/
private theorem os_Cen_bd {C₀ L : ℝ} {g : ℝ × ℝ → ℝ} (hg : TorusDensity N C₀ L g)
    {S : Matrix (Site N) (Site N) ℂ} (hS : S ∈ unitaryGroup (Site N) ℂ) {m : ℕ}
    (hm : (2 : ℝ) ^ m ≤ N) (Bs b : ℝ) (y : ℝ × ℝ) :
    0 ≤ moveCen N Bs g S m b y ∧ moveCen N Bs g S m b y ≤ 256 * (N : ℝ) ^ 2 :=
  os_avg_bd (K := fun x => g (y - x)) (fun _ => hg.nonneg _) (is_tm_dens_flip hg y)
    (fun x => (os_Z_bd hS hm _ x).1) fun x => (os_Z_bd hS hm _ x).2

/-- A smoothed `Z_m` over a smaller selection is smaller. -/
private theorem os_gZ_mono {C₀ L : ℝ} {g : ℝ × ℝ → ℝ} (hg : TorusDensity N C₀ L g)
    {S : Matrix (Site N) (Site N) ℂ} (hS : S ∈ unitaryGroup (Site N) ℂ) {m : ℕ}
    (hm : (2 : ℝ) ^ m ≤ N) {s t : Finset (Site N)} (hst : s ⊆ t) (y : ℝ × ℝ) :
    ∫ x in torusBox N, g (y - x) * testZ (scatW S) s m x ≤
      ∫ x in torusBox N, g (y - x) * testZ (scatW S) t m x :=
  os_avg_mono (K := fun x => g (y - x)) (fun _ => hg.nonneg _) (is_tm_dens_flip hg y)
    (os_Z_meas1 S t m) (fun x => (os_Z_bd hS hm s x).1) (fun x => os_Z_mono S hst m x)
    fun x => (os_Z_bd hS hm t x).2

/-- `𝒵_b^y` is nonincreasing in `b`. -/
private theorem os_Cen_anti {C₀ L : ℝ} {g : ℝ × ℝ → ℝ} (hg : TorusDensity N C₀ L g)
    {S : Matrix (Site N) (Site N) ℂ} (hS : S ∈ unitaryGroup (Site N) ℂ) {m : ℕ}
    (hm : (2 : ℝ) ^ m ≤ N) {Bs : ℝ} (hBs : 0 ≤ Bs) {b b' : ℝ} (hbb : b ≤ b') (y : ℝ × ℝ) :
    moveCen N Bs g S m b' y ≤ moveCen N Bs g S m b y := by
  refine os_gZ_mono hg hS hm (fun j hj => ?_) y
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hBs _)) hj
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)

/-- `𝒵_b^y ≤ (g ∗ Z_m)(y)` over all rows. -/
private theorem os_Cen_le {C₀ L : ℝ} {g : ℝ × ℝ → ℝ} (hg : TorusDensity N C₀ L g)
    {S : Matrix (Site N) (Site N) ℂ} (hS : S ∈ unitaryGroup (Site N) ℂ) {m : ℕ}
    (hm : (2 : ℝ) ^ m ≤ N) (Bs b : ℝ) (y : ℝ × ℝ) :
    moveCen N Bs g S m b y ≤ ∫ x in torusBox N, g (y - x) * testZ (scatW S) Finset.univ m x :=
  os_gZ_mono hg hS hm (Finset.subset_univ _) y

end OsMove

/-! ### `C(u)` of §45.2.6 against the retained excess and the initial bound -/

section OsC

variable (e : Experiment) (hν : IsProbabilityMeasure e.shift) {ng : ℕ} (gr : GridNodes ng)

/-- Linearity of the centre average over a finite sum of integrable integrands. -/
private theorem os_cAvg_sum (hmass : e.law Set.univ ≤ 1) (𝒜 : ℝ × ℝ → Set (e.GridΩ ng))
    (h𝒜 : MeasurableSet {p : (ℝ × ℝ) × e.GridΩ ng | p.2 ∈ 𝒜 p.1})
    (H : ℕ → ℝ × ℝ → e.GridΩ ng → ℝ) (c : ℕ → ℝ)
    (hH : ∀ k, Integrable (fun p : e.GridΩ ng × (ℝ × ℝ) => H k p.2 p.1)
      ((e.gridLaw hν gr).prod (volume.restrict (torusBox e.N)))) (j : ℕ) :
    e.cAvg hν gr 𝒜 (fun y ω => ∑ k ∈ Finset.range j, c k * H k y ω) =
      ∑ k ∈ Finset.range j, c k * e.cAvg hν gr 𝒜 (H k) := by
  induction j with
  | zero => simp [Experiment.cAvg]
  | succ j ih =>
    simp only [Finset.sum_range_succ]
    rw [(si_cAvg_lin e hν gr hmass 𝒜 h𝒜 (fun y ω => ∑ k ∈ Finset.range j, c k * H k y ω)
      (fun y ω => c j * H j y ω)
      (integrable_finsetSum _ fun k _ => (hH k).const_mul (c k))
      ((hH j).const_mul (c j))).1, ih, si_cAvg_smul]

variable {L : ℝ} {g : ℝ × ℝ → ℝ}

/-- The centroid tests at the nodes are integrable. -/
private theorem os_Cen_int (hmass : e.law Set.univ ≤ 1) (hτ0 : 0 ≤ e.τ) (hτ1 : e.τ ≤ 1)
    (hg : TorusDensity e.N 64 L g) {m : ℕ} (hm : (2 : ℝ) ^ m ≤ e.N) (Bs : ℝ) (b : ℕ → ℝ)
    (k : ℕ) :
    Integrable (fun p : e.GridΩ ng × (ℝ × ℝ) => moveCen e.N Bs g (e.nodeS p.1 k) m (b k) p.2)
      ((e.gridLaw hν gr).prod (volume.restrict (torusBox e.N))) :=
  os_node_int e hν gr hmass hτ0 hτ1 k (fun S y => moveCen e.N Bs g S m (b k) y)
    (os_Cen_meas hg (S := fun ω : e.GridΩ ng => e.nodeS ω k) (fun i j => si_nodeS_meas e k i j)
      Bs m (b k)) (B := 256 * (e.N : ℝ) ^ 2) fun S hS _ y => by
    rw [abs_of_nonneg (os_Cen_bd hg hS hm Bs _ y).1]; exact (os_Cen_bd hg hS hm Bs _ y).2

/-- `ρ ≤ I(𝒵_b)` (node integral) when the rows of `J_m^*` are among those of `𝒵_b` at every node
(§45.2.6). -/
private theorem os_rho_le (hmass : e.law Set.univ ≤ 1) (hτ0 : 0 ≤ e.τ) (hτ1 : e.τ ≤ 1)
    (𝒜 : ℝ × ℝ → Set (e.GridΩ ng))
    (h𝒜 : MeasurableSet {p : (ℝ × ℝ) × e.GridΩ ng | p.2 ∈ 𝒜 p.1}) {Bs G₀ : ℝ} (hBs : 0 < Bs)
    {m : ℕ} (hL : L = Bs ^ G₀ * 2 ^ m) (hgL : g = stageG e.N L) (hg : TorusDensity e.N 64 L g)
    (hm : (2 : ℝ) ^ m ≤ e.N) (jt : ℕ) (b : ℕ → ℝ)
    (hb : ∀ k, Bs ^ (100 : ℝ) * (2 : ℝ) ^ (2 * b k) ≤ Bs ^ (-100 : ℝ) * ((2 : ℝ) ^ m) ^ 2) :
    e.cAvg hν gr 𝒜 (fun y ω => e.retainA gr Bs G₀ m ω jt y) ≤
      e.cInt hν gr 𝒜 (fun k y ω => moveCen e.N Bs g (e.nodeS ω k) m (b k) y) jt := by
  subst hgL hL
  have hCi := fun k => os_Cen_int e hν gr hmass hτ0 hτ1 hg hm Bs b k
  have hsum := os_cAvg_sum e hν gr hmass 𝒜 h𝒜
    (fun k y ω => moveCen e.N Bs (stageG e.N (Bs ^ G₀ * 2 ^ m)) (e.nodeS ω k) m (b k) y)
    (clockStep gr) hCi jt
  unfold Experiment.cInt
  rw [← hsum]
  have hRi : Integrable (fun p : e.GridΩ ng × (ℝ × ℝ) => e.retainA gr Bs G₀ m p.1 jt p.2)
      ((e.gridLaw hν gr).prod (volume.restrict (torusBox e.N))) := by
    refine os_int e hν gr hmass (F := fun y ω => e.retainA gr Bs G₀ m ω jt y)
      (e.retainA_measurable gr Bs G₀ m jt) (B := 256 * (e.N : ℝ) ^ 2 * clockTime gr jt) ?_
    filter_upwards [si_guard_ae e hν gr] with ω hω y
    have := e.retainA_bounds hτ0 hτ1 gr hBs G₀ hm hω jt y
    rw [abs_of_nonneg this.1]; exact this.2.1
  refine os_cAvg_le e hν gr hmass 𝒜 h𝒜 hRi
    (integrable_finsetSum _ fun k _ => (hCi k).const_mul _) fun y => ?_
  filter_upwards [os_guard e hν gr hτ0 hτ1] with ω hω _
  set g := stageG e.N (Bs ^ G₀ * 2 ^ m)
  have hFm : ∀ k, Measurable fun x => e.retainF Bs m (e.nodeS ω k) x := fun k =>
    os_Z_meas1 _ _ m
  have hFb : ∀ k x, |e.retainF Bs m (e.nodeS ω k) x| ≤ 256 * (e.N : ℝ) ^ 2 := fun k x => by
    unfold Experiment.retainF
    rw [abs_of_nonneg (os_Z_bd (hω k).1 hm _ x).1]; exact (os_Z_bd (hω k).1 hm _ x).2
  have hgf := is_tm_dens_flip hg y
  have hint : ∀ k ∈ Finset.range jt, IntegrableOn (fun x => g (y - x) *
      (clockStep gr k * e.retainF Bs m (e.nodeS ω k) x)) (torusBox e.N) := fun k _ => by
    have := (os_kint (K := fun x => g (y - x)) (fun _ => hg.nonneg _) hgf (hFm k)
      (hFb k)).const_mul (clockStep gr k)
    refine this.congr (ae_of_all _ fun x => ?_)
    simp only
    ring
  change ∫ x in torusBox e.N, g (y - x) *
      ∑ k ∈ Finset.range jt, clockStep gr k * e.retainF Bs m (e.nodeS ω k) x ≤ _
  simp_rw [Finset.mul_sum]
  rw [integral_finsetSum _ hint]
  refine Finset.sum_le_sum fun k _ => ?_
  have e1 : ∫ x in torusBox e.N, g (y - x) * (clockStep gr k * e.retainF Bs m (e.nodeS ω k) x) =
      clockStep gr k * ∫ x in torusBox e.N, g (y - x) * e.retainF Bs m (e.nodeS ω k) x := by
    rw [← integral_const_mul]
    congr 1
    funext x
    ring
  rw [e1]
  refine mul_le_mul_of_nonneg_left ?_ (si_step_nonneg gr k)
  refine os_gZ_mono hg (hω k).1 hm (fun i hi => ?_) y
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  exact (hb k).trans hi

/-- `p_𝒜 ≤ 2ρ/H` on the events `{A > H/2}`. -/
private theorem os_pA_le (hmass : e.law Set.univ ≤ 1) (hτ0 : 0 ≤ e.τ) (hτ1 : e.τ ≤ 1)
    {Bs G₀ : ℝ} (hBs : 0 < Bs) {m : ℕ} (hm : (2 : ℝ) ^ m ≤ e.N) (jt : ℕ) {H : ℝ}
    (hH : 0 < H) :
    let 𝒜 := fun y : ℝ × ℝ => {ω : e.GridΩ ng | H / 2 < e.retainA gr Bs G₀ m ω jt y}
    e.cAvg hν gr 𝒜 (fun _ _ => 1) ≤
      2 / H * e.cAvg hν gr 𝒜 (fun y ω => e.retainA gr Bs G₀ m ω jt y) := by
  intro 𝒜
  have h𝒜 : MeasurableSet {p : (ℝ × ℝ) × e.GridΩ ng | p.2 ∈ 𝒜 p.1} :=
    measurableSet_lt measurable_const (e.retainA_measurable gr Bs G₀ m jt)
  have := si_grid_fin e hν gr hmass
  have := si_box_fin e.N
  have hRi : Integrable (fun p : e.GridΩ ng × (ℝ × ℝ) => e.retainA gr Bs G₀ m p.1 jt p.2)
      ((e.gridLaw hν gr).prod (volume.restrict (torusBox e.N))) := by
    refine os_int e hν gr hmass (F := fun y ω => e.retainA gr Bs G₀ m ω jt y)
      (e.retainA_measurable gr Bs G₀ m jt) (B := 256 * (e.N : ℝ) ^ 2 * clockTime gr jt) ?_
    filter_upwards [si_guard_ae e hν gr] with ω hω y
    have := e.retainA_bounds hτ0 hτ1 gr hBs G₀ hm hω jt y
    rw [abs_of_nonneg this.1]; exact this.2.1
  rw [← si_cAvg_smul]
  refine os_cAvg_le e hν gr hmass 𝒜 h𝒜 (integrable_const 1) (hRi.const_mul (2 / H))
    fun y => ae_of_all _ fun ω hω => ?_
  have h1 : H / 2 < e.retainA gr Bs G₀ m ω jt y := hω
  rw [div_mul_eq_mul_div, le_div_iff₀ hH]
  linarith

variable (𝒜 : ℝ × ℝ → Set (e.GridΩ ng))

/-- `C(u)` is nonincreasing in the offset (§45.2.6). -/
private theorem os_C_anti (hmass : e.law Set.univ ≤ 1) (hτ0 : 0 ≤ e.τ) (hτ1 : e.τ ≤ 1)
    (h𝒜 : MeasurableSet {p : (ℝ × ℝ) × e.GridΩ ng | p.2 ∈ 𝒜 p.1}) {Bs : ℝ} (hBs : 1 < Bs)
    (hg : TorusDensity e.N 64 L g) {m : ℕ} (hm : (2 : ℝ) ^ m ≤ e.N) (jt a : ℕ) {u v : ℝ}
    (huv : u ≤ v) :
    moveC e hν gr 𝒜 jt m a Bs g v ≤ moveC e hν gr 𝒜 jt m a Bs g u := by
  have hh : 0 < Real.log Bs := Real.log_pos hBs
  have hβ : 0 < 1 / Real.log Bs := by positivity
  have hcurve : ∀ s, moveCurve a (Real.log Bs) (1 / 16) u (clockTime gr jt) s ≤
      moveCurve a (Real.log Bs) (1 / 16) v (clockTime gr jt) s := fun s => by
    unfold moveCurve; linarith
  unfold moveC
  refine add_le_add ?_ (os_cInt_le e hν gr 𝒜 jt _ _ fun k _ => ?_)
  · exact os_node_le e hν gr hmass hτ0 hτ1 𝒜 h𝒜 jt
      (fun S y => moveD e.N (1 / Real.log Bs) g (scatW S) m
        (moveCurve a (Real.log Bs) (1 / 16) v (clockTime gr jt) (clockTime gr jt)) y)
      (fun S y => moveD e.N (1 / Real.log Bs) g (scatW S) m
        (moveCurve a (Real.log Bs) (1 / 16) u (clockTime gr jt) (clockTime gr jt)) y)
      (os_D_meas hg (S := fun ω : e.GridΩ ng => e.nodeS ω jt) (fun i j => si_nodeS_meas e jt i j)
        _ m _)
      (os_D_meas hg (S := fun ω : e.GridΩ ng => e.nodeS ω jt) (fun i j => si_nodeS_meas e jt i j)
        _ m _)
      (B := 256 * (e.N : ℝ) ^ 2) (B' := 256 * (e.N : ℝ) ^ 2)
      (fun S hS hSs y => by
        rw [abs_of_nonneg (os_D_bd hβ hg hm hS hSs _ y).1]; exact (os_D_bd hβ hg hm hS hSs _ y).2)
      (fun S hS hSs y => by
        rw [abs_of_nonneg (os_D_bd hβ hg hm hS hSs _ y).1]; exact (os_D_bd hβ hg hm hS hSs _ y).2)
      fun S hS hSs y => os_D_anti hβ hg hm hS hSs y (hcurve _)
  · exact os_node_le e hν gr hmass hτ0 hτ1 𝒜 h𝒜 k
      (fun S y => moveCen e.N Bs g S m
        (moveCurve a (Real.log Bs) (1 / 16) v (clockTime gr jt) (clockTime gr k)) y)
      (fun S y => moveCen e.N Bs g S m
        (moveCurve a (Real.log Bs) (1 / 16) u (clockTime gr jt) (clockTime gr k)) y)
      (os_Cen_meas hg (S := fun ω : e.GridΩ ng => e.nodeS ω k) (fun i j => si_nodeS_meas e k i j)
        Bs m _)
      (os_Cen_meas hg (S := fun ω : e.GridΩ ng => e.nodeS ω k) (fun i j => si_nodeS_meas e k i j)
        Bs m _)
      (B := 256 * (e.N : ℝ) ^ 2) (B' := 256 * (e.N : ℝ) ^ 2)
      (fun S hS _ y => by
        rw [abs_of_nonneg (os_Cen_bd hg hS hm Bs _ y).1]; exact (os_Cen_bd hg hS hm Bs _ y).2)
      (fun S hS _ y => by
        rw [abs_of_nonneg (os_Cen_bd hg hS hm Bs _ y).1]; exact (os_Cen_bd hg hS hm Bs _ y).2)
      fun S hS _ y => os_Cen_anti hg hS hm (by linarith) (hcurve _) y

/-- The first term of `C(u)` is nonnegative. -/
private theorem os_D_avg_nonneg (hmass : e.law Set.univ ≤ 1) (hτ0 : 0 ≤ e.τ) (hτ1 : e.τ ≤ 1)
    (h𝒜 : MeasurableSet {p : (ℝ × ℝ) × e.GridΩ ng | p.2 ∈ 𝒜 p.1}) {β : ℝ} (hβ : 0 < β)
    (hg : TorusDensity e.N 64 L g) {m : ℕ} (hm : (2 : ℝ) ^ m ≤ e.N) (jt : ℕ) (b : ℝ) :
    0 ≤ e.cAvg hν gr 𝒜 (fun y ω => moveD e.N β g (scatW (e.nodeS ω jt)) m b y) := by
  have h := os_node_le e hν gr hmass hτ0 hτ1 𝒜 h𝒜 jt (fun _ _ => 0)
    (fun S y => moveD e.N β g (scatW S) m b y) measurable_const
    (os_D_meas hg (S := fun ω : e.GridΩ ng => e.nodeS ω jt) (fun i j => si_nodeS_meas e jt i j)
      _ m _) (B := 0) (B' := 256 * (e.N : ℝ) ^ 2) (fun _ _ _ _ => by simp)
    (fun S hS hSs y => by
      rw [abs_of_nonneg (os_D_bd hβ hg hm hS hSs _ y).1]; exact (os_D_bd hβ hg hm hS hSs _ y).2)
    fun S hS hSs y => (os_D_bd hβ hg hm hS hSs _ y).1
  refine le_trans (le_of_eq ?_) h
  simp [Experiment.cAvg]

/-- `C(u) ≤ ⟨g ∗ Q_m⟩ + 2[g ∗ Z_m]`, the left side of (42.20). -/
private theorem os_C_upper (hmass : e.law Set.univ ≤ 1) (hτ0 : 0 ≤ e.τ) (hτ1 : e.τ ≤ 1)
    (h𝒜 : MeasurableSet {p : (ℝ × ℝ) × e.GridΩ ng | p.2 ∈ 𝒜 p.1}) {Bs : ℝ} (hBs : 1 < Bs)
    (hg : TorusDensity e.N 64 L g) {m : ℕ} (hm : (2 : ℝ) ^ m ≤ e.N) (jt a : ℕ) (u : ℝ) :
    moveC e hν gr 𝒜 jt m a Bs g u ≤
      e.cAvg hν gr 𝒜 (fun y ω => ∫ x in torusBox e.N, g (y - x) *
        testQ (scatW (e.nodeS ω jt)) m x) +
      2 * e.cInt hν gr 𝒜 (fun k y ω => ∫ x in torusBox e.N, g (y - x) *
        testZ (scatW (e.nodeS ω k)) Finset.univ m x) jt := by
  have hh : 0 < Real.log Bs := Real.log_pos hBs
  have hβ : 0 < 1 / Real.log Bs := by positivity
  have hgZ0 : 0 ≤ e.cInt hν gr 𝒜 (fun k y ω => ∫ x in torusBox e.N, g (y - x) *
      testZ (scatW (e.nodeS ω k)) Finset.univ m x) jt := by
    unfold Experiment.cInt Experiment.cAvg
    refine Finset.sum_nonneg fun k _ => mul_nonneg (si_step_nonneg gr k)
      (mul_nonneg (by positivity) (integral_nonneg fun y => integral_nonneg fun ω =>
        Set.indicator_nonneg (fun ω _ => integral_nonneg fun x => mul_nonneg (hg.nonneg _)
          (is_se_convPrev_nonneg e.N (fun z => Finset.sum_nonneg fun i _ =>
            (is_rowZ_nonneg_le _ z i).1) m x)) ω))
  have hQm : ∀ k, Measurable fun q : (ℝ × ℝ) × e.GridΩ ng =>
      ∫ x in torusBox e.N, g (q.1 - x) * testQ (scatW (e.nodeS q.2 k)) m x := fun k =>
    is_gint_meas hg.meas (F := fun ω x => testQ (scatW (e.nodeS ω k)) m x)
      (is_Q_meas (S := fun ω : e.GridΩ ng => e.nodeS ω k) (fun i j => si_nodeS_meas e k i j) m)
  have hZm : ∀ k, Measurable fun q : (ℝ × ℝ) × e.GridΩ ng =>
      ∫ x in torusBox e.N, g (q.1 - x) * testZ (scatW (e.nodeS q.2 k)) Finset.univ m x :=
    fun k => is_gint_meas hg.meas (F := fun ω x => testZ (scatW (e.nodeS ω k)) Finset.univ m x)
      (is_Z_meas (S := fun ω : e.GridΩ ng => e.nodeS ω k) (fun i j => si_nodeS_meas e k i j) m)
  have hQb : ∀ S : Matrix (Site e.N) (Site e.N) ℂ, S ∈ unitaryGroup (Site e.N) ℂ → ∀ y,
      0 ≤ ∫ x in torusBox e.N, g (y - x) * testQ (scatW S) m x ∧
      ∫ x in torusBox e.N, g (y - x) * testQ (scatW S) m x ≤ 256 * (e.N : ℝ) ^ 2 := fun S hS y =>
    os_avg_bd (K := fun x => g (y - x)) (fun _ => hg.nonneg _) (is_tm_dens_flip hg y)
      (fun x => (is_Q_bound hS hm x).1) fun x => (is_Q_bound hS hm x).2
  have hZb : ∀ S : Matrix (Site e.N) (Site e.N) ℂ, S ∈ unitaryGroup (Site e.N) ℂ → ∀ y,
      0 ≤ ∫ x in torusBox e.N, g (y - x) * testZ (scatW S) Finset.univ m x ∧
      ∫ x in torusBox e.N, g (y - x) * testZ (scatW S) Finset.univ m x ≤
        256 * (e.N : ℝ) ^ 2 := fun S hS y =>
    os_avg_bd (K := fun x => g (y - x)) (fun _ => hg.nonneg _) (is_tm_dens_flip hg y)
      (fun x => (is_Z_bound hS hm x).1) fun x => (is_Z_bound hS hm x).2
  have h1 := os_node_le e hν gr hmass hτ0 hτ1 𝒜 h𝒜 jt
    (fun S y => moveD e.N (1 / Real.log Bs) g (scatW S) m
      (moveCurve a (Real.log Bs) (1 / 16) u (clockTime gr jt) (clockTime gr jt)) y)
    (fun S y => ∫ x in torusBox e.N, g (y - x) * testQ (scatW S) m x)
    (os_D_meas hg (S := fun ω : e.GridΩ ng => e.nodeS ω jt) (fun i j => si_nodeS_meas e jt i j)
      _ m _) (hQm jt) (B := 256 * (e.N : ℝ) ^ 2) (B' := 256 * (e.N : ℝ) ^ 2)
    (fun S hS hSs y => by
      rw [abs_of_nonneg (os_D_bd hβ hg hm hS hSs _ y).1]; exact (os_D_bd hβ hg hm hS hSs _ y).2)
    (fun S hS _ y => by rw [abs_of_nonneg (hQb S hS y).1]; exact (hQb S hS y).2)
    fun S hS _ y => os_D_le_Q hβ hg hm hS _ y
  have h2 := os_cInt_le e hν gr 𝒜 jt _ _ fun k _ => os_node_le e hν gr hmass hτ0 hτ1 𝒜 h𝒜 k
    (fun S y => moveCen e.N Bs g S m
      (moveCurve a (Real.log Bs) (1 / 16) u (clockTime gr jt) (clockTime gr k)) y)
    (fun S y => ∫ x in torusBox e.N, g (y - x) * testZ (scatW S) Finset.univ m x)
    (os_Cen_meas hg (S := fun ω : e.GridΩ ng => e.nodeS ω k) (fun i j => si_nodeS_meas e k i j)
      Bs m _) (hZm k) (B := 256 * (e.N : ℝ) ^ 2) (B' := 256 * (e.N : ℝ) ^ 2)
    (fun S hS _ y => by
      rw [abs_of_nonneg (os_Cen_bd hg hS hm Bs _ y).1]; exact (os_Cen_bd hg hS hm Bs _ y).2)
    (fun S hS _ y => by rw [abs_of_nonneg (hZb S hS y).1]; exact (hZb S hS y).2)
    fun S hS _ y => os_Cen_le hg hS hm Bs _ y
  unfold moveC
  linarith

end OsC

/-! ### The threshold side of (45.27) [eq:FL18] -/

section OsThr

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The second component of the diagonal entry `Y_ii` vanishes. -/
private theorem os_vecY2_diag (S : Matrix ι ι ℂ) (X : ι → EuclideanSpace ℝ (Fin 5)) (i : ι) :
    (vecY S X i i).2 = 0 := by
  unfold vecY
  refine Finset.sum_eq_zero fun l _ => ?_
  rw [Complex.mul_conj, Complex.ofReal_im, zero_smul]

/-- `h_ij h_jk ≤ u_ij u_jk/(1 + u_ij + u_jk)`. -/
private theorem os_wH_triple (S : Matrix ι ι ℂ) (i j k : ι) :
    wH (scatW S) i j * wH (scatW S) j k ≤ tripleW (scatW S) i j k := by
  have h1 := si_wQ_nonneg S i j
  have h2 := si_wQ_nonneg S j k
  unfold wH tripleW
  rw [div_mul_div_comm]
  exact div_le_div_of_nonneg_left (mul_nonneg h1 h2) (by positivity) (by nlinarith)

/-- A `{0,1}`-weighted sum of nonnegative terms is at most the sum over a set containing the
support of the weight. -/
private theorem os_ind_sum {α : Type*} [Fintype α] (P : α → Prop)
    [DecidablePred P] (s : Finset α) (hs : ∀ a, P a → a ∈ s) (f : α → ℝ)
    (hf : ∀ a, 0 ≤ f a) : ∑ a, (if P a then (1 : ℝ) else 0) * f a ≤ ∑ a ∈ s, f a := by
  classical
  calc ∑ a, (if P a then (1 : ℝ) else 0) * f a ≤ ∑ a, if a ∈ s then f a else 0 :=
        Finset.sum_le_sum fun a _ => by
          by_cases h : P a
          · simp [h, hs a h]
          · simp only [h, ite_false, zero_mul]
            split_ifs
            · exact hf a
            · exact le_rfl
    _ = ∑ a ∈ s, f a := by rw [Finset.sum_ite_mem, Finset.univ_inter]

/-- The tag inclusion of §45.2.6: the variation `𝒵` with the tag `χ = 1_P` is at most the selected
aggregate variations, when the rows of `P` are selected for `Z₀`, the pairs meeting `P` for `Z₁`
and the triples with middle in `P` for `Z₊`. -/
private theorem os_tag (S : Matrix ι ι ℂ) (X : ι → EuclideanSpace ℝ (Fin 5)) (P : ι → Prop)
    [DecidablePred P] (s0 : Finset ι) (s1 : Finset (ι × ι)) (s2 : Finset (ι × ι × ι))
    (h0 : ∀ i, P i → i ∈ s0) (h1 : ∀ i j, P i ∨ P j → (i, j) ∈ s1)
    (h2 : ∀ i j k, P j → (i, j, k) ∈ s2) :
    fsVar S (fun i => if P i then 1 else 0) (vecYsq S X) ≤
      varZ0 s0 S X + varZ1 s1 S X + varZplus s2 S X := by
  have hY : ∀ i k, 0 ≤ vecYsq S X i k := fun i k => by unfold vecYsq; positivity
  have hα := si_alpha_nonneg S
  have hwH : ∀ i k, 0 ≤ wH (scatW S) i k := fun i k =>
    div_nonneg (si_wQ_nonneg S i k) (by linarith [si_wQ_nonneg S i k])
  have hT : ∀ i j k, 0 ≤ tripleW (scatW S) i j k := fun i j k =>
    div_nonneg (mul_nonneg (si_wQ_nonneg S i j) (si_wQ_nonneg S j k))
      (by linarith [si_wQ_nonneg S i j, si_wQ_nonneg S j k])
  unfold fsVar
  refine add_le_add (add_le_add ?_ ?_) ?_
  · unfold varZ0
    have e : ∀ i, (if P i then (1 : ℝ) else 0) * vecYsq S X i i / scatAlpha S i =
        (if P i then (1 : ℝ) else 0) * (‖vecD S X i‖ ^ 2 / scatAlpha S i) := fun i => by
      unfold vecYsq vecD
      rw [os_vecY2_diag, norm_zero]
      ring
    simp_rw [e]
    exact os_ind_sum P s0 h0 _ fun i => div_nonneg (sq_nonneg _) (hα i)
  · unfold varZ1
    rw [← Fintype.sum_prod_type' (f := fun i j => max (if P i then (1 : ℝ) else 0)
      (if P j then 1 else 0) * wH (scatW S) i j * vecYsq S X i j)]
    have e : ∀ p : ι × ι, max (if P p.1 then (1 : ℝ) else 0) (if P p.2 then 1 else 0) *
        wH (scatW S) p.1 p.2 * vecYsq S X p.1 p.2 = (if P p.1 ∨ P p.2 then (1 : ℝ) else 0) *
        (wH (scatW S) p.1 p.2 * vecYsq S X p.1 p.2) := fun p => by
      by_cases ha : P p.1 <;> by_cases hb : P p.2 <;> simp [ha, hb]
    simp_rw [e]
    exact os_ind_sum (fun p : ι × ι => P p.1 ∨ P p.2) s1 (fun p hp => h1 p.1 p.2 hp) _
      fun p => mul_nonneg (hwH _ _) (hY _ _)
  · unfold varZplus
    have e3 : ∑ i, ∑ j, ∑ k, (if P j then (1 : ℝ) else 0) * scatAlpha S j * wH (scatW S) i j *
        wH (scatW S) j k * vecYsq S X i k = ∑ t : ι × ι × ι, (if P t.2.1 then (1 : ℝ) else 0) *
        (scatAlpha S t.2.1 * (wH (scatW S) t.1 t.2.1 * wH (scatW S) t.2.1 t.2.2) *
          vecYsq S X t.1 t.2.2) := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
      ring
    rw [e3]
    refine (Finset.sum_le_sum fun t _ => ?_).trans (os_ind_sum (fun t : ι × ι × ι => P t.2.1) s2
      (fun t ht => h2 t.1 t.2.1 t.2.2 ht) (fun t => scatAlpha S t.2.1 *
        tripleW (scatW S) t.1 t.2.1 t.2.2 * vecYsq S X t.1 t.2.2)
      fun t => mul_nonneg (mul_nonneg (hα _) (hT _ _ _)) (hY _ _))
    refine mul_le_mul_of_nonneg_left ?_ (by split_ifs <;> norm_num)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (os_wH_triple S _ _ _) (hα _))
      (hY _ _)

/-- The selected aggregate variations lie in `[0, 3|ι|²·4B]` for unitary `S` and data within
squared distance `B`. -/
private theorem os_Zsel_bd {S : Matrix ι ι ℂ} (hS : S ∈ unitaryGroup ι ℂ)
    {X : ι → EuclideanSpace ℝ (Fin 5)} {B : ℝ}
    (hB : ∀ l a, ‖X l - X a‖ ^ 2 ≤ B) (s0 : Finset ι) (s1 : Finset (ι × ι))
    (s2 : Finset (ι × ι × ι)) :
    0 ≤ varZ0 s0 S X + varZ1 s1 S X + varZplus s2 S X ∧
      varZ0 s0 S X + varZ1 s1 S X + varZplus s2 S X ≤
        3 * (Fintype.card ι * (Fintype.card ι * (4 * B))) := by
  have hY : ∀ i k, 0 ≤ vecYsq S X i k := fun i k => by unfold vecYsq; positivity
  have t0 : ∀ i, 0 ≤ ‖vecD S X i‖ ^ 2 / scatAlpha S i := fun i =>
    div_nonneg (sq_nonneg _) (si_alpha_nonneg S i)
  have t1 : ∀ p : ι × ι, 0 ≤ wH (scatW S) p.1 p.2 * vecYsq S X p.1 p.2 := fun p =>
    mul_nonneg (div_nonneg (si_wQ_nonneg S _ _) (by linarith [si_wQ_nonneg S p.1 p.2]))
      (hY _ _)
  have t2 : ∀ t : ι × ι × ι, 0 ≤ scatAlpha S t.2.1 * tripleW (scatW S) t.1 t.2.1 t.2.2 *
      vecYsq S X t.1 t.2.2 := fun t => by
    have q1 := si_wQ_nonneg S t.1 t.2.1
    have q2 := si_wQ_nonneg S t.2.1 t.2.2
    have hT : 0 ≤ tripleW (scatW S) t.1 t.2.1 t.2.2 :=
      div_nonneg (mul_nonneg q1 q2) (by linarith)
    exact mul_nonneg (mul_nonneg (si_alpha_nonneg S _) hT) (hY _ _)
  have hv := variations_le hS X
  have hsum : ∑ i, rowEn (scatW S) X i ≤ Fintype.card ι * (Fintype.card ι * (4 * B)) := by
    have : ∀ i, rowEn (scatW S) X i ≤ Fintype.card ι * (4 * B) := fun i => by
      unfold rowEn
      calc ∑ k, scatW S i k * ‖X i - X k‖ ^ 2 ≤ ∑ _k : ι, 4 * B :=
            Finset.sum_le_sum fun k _ => mul_le_mul (si_W_le hS i k) (hB i k) (sq_nonneg _)
              (by norm_num)
        _ = Fintype.card ι * (4 * B) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    calc ∑ i, rowEn (scatW S) X i ≤ ∑ _i : ι, (Fintype.card ι * (4 * B) : ℝ) :=
          Finset.sum_le_sum fun i _ => this i
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have e0 : varZ0 s0 S X ≤ varZ0 Finset.univ S X :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ => t0 i
  have e1 : varZ1 s1 S X ≤ varZ1 Finset.univ S X :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun p _ _ => t1 p
  have e2 : varZplus s2 S X ≤ varZplus Finset.univ S X :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun t _ _ => t2 t
  have n0 : 0 ≤ varZ0 s0 S X := Finset.sum_nonneg fun i _ => t0 i
  have n1 : 0 ≤ varZ1 s1 S X := Finset.sum_nonneg fun p _ => t1 p
  have n2 : 0 ≤ varZplus s2 S X := Finset.sum_nonneg fun t _ => t2 t
  refine ⟨by linarith, ?_⟩
  linarith [hv.2.1, hv.2.2.1, hv.2.2.2]

variable {Q : Type*} [MeasurableSpace Q]

omit [Fintype ι] in
private theorem os_vecY1_meas {S : Q → Matrix ι ι ℂ} (hS : ∀ i k, Measurable fun p => S p i k)
    {X : Q → ι → EuclideanSpace ℝ (Fin 5)} (hX : ∀ l, Measurable fun p => X p l) [Fintype ι]
    (i k : ι) : Measurable fun p => (vecY (S p) (X p) i k).1 := by
  have h1 : ∀ l, Measurable fun p => (S p i l * (starRingEnd ℂ) (S p k l)).re :=
    fun l => Complex.measurable_re.comp
      ((hS i l).mul (Complex.continuous_conj.measurable.comp (hS k l)))
  unfold vecY
  simp only
  refine Measurable.sub (Finset.measurable_sum _ fun l _ => (h1 l).smul (hX l)) ?_
  split_ifs
  · exact hX i
  · exact measurable_const

omit [Fintype ι] in
private theorem os_vecY2_meas {S : Q → Matrix ι ι ℂ} (hS : ∀ i k, Measurable fun p => S p i k)
    {X : Q → ι → EuclideanSpace ℝ (Fin 5)} (hX : ∀ l, Measurable fun p => X p l) [Fintype ι]
    (i k : ι) : Measurable fun p => (vecY (S p) (X p) i k).2 := by
  have h2 : ∀ l, Measurable fun p => (S p i l * (starRingEnd ℂ) (S p k l)).im :=
    fun l => Complex.measurable_im.comp
      ((hS i l).mul (Complex.continuous_conj.measurable.comp (hS k l)))
  unfold vecY
  simp only
  exact Finset.measurable_sum _ fun l _ => (h2 l).smul (hX l)

/-- The selected aggregate variations are measurable in a parameter on which the entries, the
data and the membership events depend measurably. -/
private theorem os_Zsel_meas {S : Q → Matrix ι ι ℂ} (hS : ∀ i k, Measurable fun p => S p i k)
    {X : Q → ι → EuclideanSpace ℝ (Fin 5)} (hX : ∀ l, Measurable fun p => X p l)
    {s0 : Q → Finset ι} {s1 : Q → Finset (ι × ι)} {s2 : Q → Finset (ι × ι × ι)}
    (h0 : ∀ a, MeasurableSet {p | a ∈ s0 p}) (h1 : ∀ a, MeasurableSet {p | a ∈ s1 p})
    (h2 : ∀ a, MeasurableSet {p | a ∈ s2 p}) :
    Measurable fun p => varZ0 (s0 p) (S p) (X p) + varZ1 (s1 p) (S p) (X p) +
      varZplus (s2 p) (S p) (X p) := by
  have hW : ∀ i k, Measurable fun p => scatW (S p) i k := fun i k => by
    unfold scatW
    simp only [Matrix.sub_apply]
    exact ((hS i k).sub measurable_const).norm.pow_const 2
  have hA : ∀ i, Measurable fun p => scatAlpha (S p) i := fun i =>
    Finset.measurable_sum _ fun k _ => hW i k
  have hQ : ∀ i k, Measurable fun p => wQ (scatW (S p)) i k := fun i k =>
    (hW i k).div ((hA i).mul (hA k))
  have hYs : ∀ i k, Measurable fun p => vecYsq (S p) (X p) i k := fun i k =>
    ((os_vecY1_meas hS hX i k).norm.pow_const 2).add ((os_vecY2_meas hS hX i k).norm.pow_const 2)
  refine ((os_select h0 (F := fun s p => varZ0 s (S p) (X p)) fun s => ?_).add
    (os_select h1 (F := fun s p => varZ1 s (S p) (X p)) fun s => ?_)).add
    (os_select h2 (F := fun s p => varZplus s (S p) (X p)) fun s => ?_)
  · exact Finset.measurable_sum _ fun i _ =>
      ((os_vecY1_meas hS hX i i).norm.pow_const 2).div (hA i)
  · refine Finset.measurable_sum _ fun q _ => Measurable.mul ?_ (hYs _ _)
    unfold wH
    exact (hQ _ _).div (measurable_const.add (hQ _ _))
  · refine Finset.measurable_sum _ fun t _ => Measurable.mul ?_ (hYs _ _)
    unfold tripleW
    exact (hA _).mul (((hQ _ _).mul (hQ _ _)).div
      ((measurable_const.add (hQ _ _)).add (hQ _ _)))

end OsThr

section OsThr2

variable {N : ℕ} [NeZero N]

omit [NeZero N] in
/-- `|∫ K f| ≤ B` for a nonnegative kernel of unit mass and `|f| ≤ B`. -/
private theorem os_avg_abs {K f : ℝ × ℝ → ℝ} (hK0 : ∀ z, 0 ≤ K z)
    (hK1 : ∫ z in torusBox N, K z = 1) {B : ℝ} (hfB : ∀ z, |f z| ≤ B) :
    |∫ z in torusBox N, K z * f z| ≤ B := by
  refine (abs_integral_le_integral_abs).trans ?_
  have e : ∀ z, |K z * f z| = K z * |f z| := fun z => by rw [abs_mul, abs_of_nonneg (hK0 z)]
  simp_rw [e]
  exact (os_avg_bd hK0 hK1 (fun z => abs_nonneg _) hfB).2

/-- The terminal test `B_{m,j}` is jointly measurable. -/
private theorem os_B_meas {X : Type*} [MeasurableSpace X] {S : X → Matrix (Site N) (Site N) ℂ}
    (hS : ∀ i k, Measurable fun a => S a i k) (m j : ℕ) :
    Measurable fun p : X × (ℝ × ℝ) => testB (scatW (S p.1)) m j p.2 := by
  by_cases h : m ≤ j
  · simp only [testB, h, ite_true]
    exact measurable_const
  · have hi := os_inner_meas hS m j
    simp only [not_le.1 h, ite_true] at hi
    simp only [testB, h, ite_false]
    exact (is_Q_meas hS m).sub hi

/-- `|B_{m,j}| ≤ 256 N²` at a unitary state with `R_m ≤ N`. -/
private theorem os_B_bd {S : Matrix (Site N) (Site N) ℂ} (hS : S ∈ unitaryGroup (Site N) ℂ)
    {m : ℕ} (hm : (2 : ℝ) ^ m ≤ N) (j : ℕ) (x : ℝ × ℝ) :
    |testB (scatW S) m j x| ≤ 256 * (N : ℝ) ^ 2 := by
  by_cases h : m ≤ j
  · simp only [testB, h, ite_true, abs_zero]
    positivity
  · have hi := os_inner_bd hS (k := j) (not_le.1 h).le hm x
    simp only [not_le.1 h, ite_true] at hi
    simp only [testB, h, ite_false]
    have hq := is_Q_bound hS hm x
    rw [abs_le]
    constructor <;> linarith [hq.1, hq.2, hi.1, hi.2]

/-- `𝓑^{100} 2^{2b} ≤ 𝓑^{102} 2^{2⌊b⌋}` for `𝓑 ≥ 2`. -/
private theorem os_pow_floor {Bs : ℝ} (hBs : 2 ≤ Bs) (b : ℝ) :
    Bs ^ (100 : ℝ) * (2 : ℝ) ^ (2 * b) ≤ Bs ^ (102 : ℝ) * (2 : ℝ) ^ (2 * ⌊b⌋₊) := by
  have h1 : (2 : ℝ) ^ (2 * b) ≤ (2 : ℝ) ^ (2 * ((⌊b⌋₊ : ℝ) + 1)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [Nat.lt_floor_add_one b])
  have h2 : (2 : ℝ) ^ (2 * ((⌊b⌋₊ : ℝ) + 1)) = 4 * (2 : ℝ) ^ (2 * ⌊b⌋₊) := by
    rw [show 2 * ((⌊b⌋₊ : ℝ) + 1) = ((2 * ⌊b⌋₊ + 2 : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_natCast, pow_add]
    ring
  have h3 : Bs ^ (102 : ℝ) = Bs ^ (100 : ℝ) * Bs ^ 2 := by
    rw [show (102 : ℝ) = 100 + (2 : ℕ) by norm_num, Real.rpow_add (by linarith),
      Real.rpow_natCast]
  have h4 : (4 : ℝ) ≤ Bs ^ 2 := by nlinarith
  rw [h3]
  have h0 : 0 ≤ Bs ^ (100 : ℝ) := Real.rpow_nonneg (by linarith) _
  have h5 : 0 ≤ (2 : ℝ) ^ (2 * ⌊b⌋₊) := by positivity
  calc Bs ^ (100 : ℝ) * (2 : ℝ) ^ (2 * b) ≤ Bs ^ (100 : ℝ) * (4 * (2 : ℝ) ^ (2 * ⌊b⌋₊)) :=
        mul_le_mul_of_nonneg_left (h1.trans h2.le) h0
    _ ≤ Bs ^ (100 : ℝ) * (Bs ^ 2 * (2 : ℝ) ^ (2 * ⌊b⌋₊)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h4 h5) h0
    _ = _ := by ring

/-- Test averages are monotone for a measurable bounded larger integrand. -/
private theorem os_tA_mono {C₀ L : ℝ} {g : ℝ × ℝ → ℝ} (hg : TorusDensity N C₀ L g) (n : ℕ)
    (y : ℝ × ℝ) {Φ Ψ : (Site N → EuclideanSpace ℝ (Fin 5)) → ℝ}
    (hΨ : Measurable fun x => Ψ (sphereTest N (2 ^ n) x)) {B : ℝ}
    (hΨB : ∀ x, Ψ (sphereTest N (2 ^ n) x) ≤ B) (hΦ0 : ∀ f, 0 ≤ Φ f)
    (h : ∀ x, Φ (sphereTest N (2 ^ n) x) ≤ Ψ (sphereTest N (2 ^ n) x)) :
    testAt N n g y Φ ≤ testAt N n g y Ψ := by
  have := si_box_fin N
  have hG := si_G_bound hg n y
  have hGm : Measurable fun x => gKer N n g y x :=
    (si_G_meas hg n).comp (measurable_const.prodMk measurable_id)
  have hB0 : 0 ≤ B := (hΦ0 _).trans ((h 0).trans (hΨB 0))
  have hi : IntegrableOn (fun x => gKer N n g y x * Ψ (sphereTest N (2 ^ n) x)) (torusBox N) :=
    Integrable.of_bound (hGm.mul hΨ).aestronglyMeasurable (C₀ / L ^ 2 * B) (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hG x).1,
        abs_of_nonneg ((hΦ0 _).trans (h x))]
      exact mul_le_mul (hG x).2 (hΨB x) ((hΦ0 _).trans (h x)) ((hG x).1.trans (hG x).2))
  unfold testAt
  exact integral_mono_of_nonneg (ae_of_all _ fun x => mul_nonneg (hG x).1 (hΦ0 _)) hi
    (ae_of_all _ fun x => mul_le_mul_of_nonneg_left (h x) (hG x).1)

end OsThr2

/-! ### The step data of §44.1.1 at the offset curves -/

section OsStep

variable {N : ℕ} [NeZero N]

omit [NeZero N] in
/-- `ψ` is continuous. -/
private theorem os_psi_cont (β : ℝ) : Continuous (movePsi β) := by
  unfold movePsi
  fun_prop

/-- `r² ψ(log₂ r − b)` is measurable in `b`. -/
private theorem os_profU_meas {α : Type*} [MeasurableSpace α] {b : α → ℝ} (hb : Measurable b)
    (β r : ℝ) : Measurable fun p => profU (movePsi β) (b p) r := by
  unfold profU
  by_cases h : 0 < r
  · simp only [h, ite_true]
    exact measurable_const.mul ((os_psi_cont β).measurable.comp (measurable_const.sub hb))
  · simp only [h, ite_false]
    exact measurable_const

/-- `d_b^ψ(y)` of (45.14) [eq:FL5] is measurable in a parameter of the state, the centre and the
level. -/
private theorem os_E_meas {α : Type*} [MeasurableSpace α] {C₀ L : ℝ} {g : ℝ × ℝ → ℝ}
    (hg : TorusDensity N C₀ L g) {S : α → Matrix (Site N) (Site N) ℂ}
    (hS : ∀ i k, Measurable fun p => S p i k) {y : α → ℝ × ℝ} (hy : Measurable y)
    {b : α → ℝ} (hb : Measurable b) (β : ℝ) (m : ℕ) :
    Measurable fun p => moveEnergy N β g (S p) m (b p) (y p) := by
  unfold moveEnergy wEnergy
  refine Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun k _ =>
    (si_W_meas hS i k).mul (Measurable.mul ?_ (os_profU_meas hb β _))
  exact (si_G_meas hg (m + 1)).comp (hy.prodMk measurable_const)

/-- The broad mass of (45.23) [eq:FL14] is measurable in a parameter of the state, the centre
and the level. -/
private theorem os_Br_meas {α : Type*} [MeasurableSpace α] {C₀ L : ℝ} {g : ℝ × ℝ → ℝ}
    (hg : TorusDensity N C₀ L g) {S : α → Matrix (Site N) (Site N) ℂ}
    (hS : ∀ i k, Measurable fun p => S p i k) {y : α → ℝ × ℝ} (hy : Measurable y)
    {b : α → ℝ} (hb : Measurable b) {β : ℝ} (hβ : 0 < β) (hβ2 : β ≤ 2 * Real.log 2) (m : ℕ)
    (c : ℝ) : Measurable fun p => moveBroad N β g (S p) m (b p) c (y p) := by
  unfold moveBroad fsBroadMass
  refine Finset.measurable_sum _ fun i _ => Measurable.ite ?_ ?_ measurable_const
  · have hr := si_row_meas hS hb (measurable_const (a := (0 : ℝ))) hβ hβ2 i
    exact (measurableSet_lt measurable_const hr.1).inter
      (measurableSet_le (measurable_const.mul (Real.continuous_sqrt.measurable.comp hr.1)) hr.2.1)
  · have hr := si_row_meas hS hb (measurable_const (a := (0 : ℝ))) hβ hβ2 i
    exact (((si_G_meas hg (m + 1)).comp (hy.prodMk measurable_const)).mul
      (si_alpha_meas hS i)).mul hr.1

/-- `0 ≤ d_b^ψ(y) ≤ |ι|² · 4 (C₀/L²) R₂ β/2` at a unitary state. -/
private theorem os_E_bd {C₀ L : ℝ} {g : ℝ × ℝ → ℝ} (hg : TorusDensity N C₀ L g)
    {S : Matrix (Site N) (Site N) ℂ} (hS : S ∈ unitaryGroup (Site N) ℂ) {β : ℝ} (hβ : 0 ≤ β)
    (m : ℕ) (b : ℝ) (y : ℝ × ℝ) :
    0 ≤ moveEnergy N β g S m b y ∧ moveEnergy N β g S m b y ≤
      (Fintype.card (Site N) : ℝ) * ((Fintype.card (Site N) : ℝ) * (4 * (C₀ / L ^ 2 *
        ((∑ a : Site N, ∑ c : Site N, ‖siteVec N a - siteVec N c‖ ^ 2) * (β / 2))))) := by
  set R₂ := ∑ a : Site N, ∑ c : Site N, ‖siteVec N a - siteVec N c‖ ^ 2
  have hR₂ : 0 ≤ R₂ := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hGb := fun i : Site N => si_G_bound hg (m + 1) y (siteEmb i)
  have hterm : ∀ i k, 0 ≤ scatW S i k * (moveG N g m y i * profU (movePsi β) b
      ‖siteVec N i - siteVec N k‖) ∧ scatW S i k * (moveG N g m y i * profU (movePsi β) b
      ‖siteVec N i - siteVec N k‖) ≤ 4 * (C₀ / L ^ 2 * (R₂ * (β / 2))) := by
    intro i k
    have hQ := si_Q_bd hβ b ‖siteVec N i - siteVec N k‖
    have hpU : profU (movePsi β) b ‖siteVec N i - siteVec N k‖ =
        fsQ β b ‖siteVec N i - siteVec N k‖ := si_profU β b _
    rw [hpU]
    have hr := si_r_le (N := N) i k
    have hQ2 : fsQ β b ‖siteVec N i - siteVec N k‖ ≤ R₂ * (β / 2) :=
      hQ.2.trans (mul_le_mul_of_nonneg_right hr (by positivity))
    exact si_mul_bd ⟨si_W_nonneg S i k, si_W_le hS i k⟩
      (si_mul_bd (hGb i) ⟨hQ.1, hQ2⟩)
  have hC : 0 ≤ C₀ / L ^ 2 := (si_G_bound hg (m + 1) y 0).1.trans (si_G_bound hg (m + 1) y 0).2
  have h4 : 0 ≤ 4 * (C₀ / L ^ 2 * (R₂ * (β / 2))) := by positivity
  unfold moveEnergy wEnergy
  exact si_sum_bd Finset.univ (mul_nonneg (Nat.cast_nonneg _) h4) fun i _ =>
    si_sum_bd Finset.univ h4 fun k _ => hterm i k

/-- `0 ≤` the broad mass `≤ d_b^ψ(y)`. -/
private theorem os_Br_le {g : ℝ × ℝ → ℝ} (hg : ∀ z, 0 ≤ g z) (S : Matrix (Site N) (Site N) ℂ)
    {β : ℝ} (hβ : 0 ≤ β) (m : ℕ) (b c : ℝ) (y : ℝ × ℝ) :
    0 ≤ moveBroad N β g S m b c y ∧ moveBroad N β g S m b c y ≤ moveEnergy N β g S m b y := by
  have hA : ∀ j, 0 ≤ moveG N g m y j * scatAlpha S j * fsE S β b j := fun j =>
    mul_nonneg (mul_nonneg (setIntegral_nonneg (si_box_meas N) fun z _ =>
      mul_nonneg (hg _) (si_kerP_nonneg N m z _)) (si_alpha_nonneg S j))
      (Finset.sum_nonneg fun k _ => mul_nonneg (si_P_nonneg S j k) (si_Q_bd hβ b _).1)
  rw [movingEnergy_energy_eq]
  unfold moveBroad fsBroadMass
  refine ⟨Finset.sum_nonneg fun j _ => ?_, Finset.sum_le_sum fun j _ => ?_⟩
  · split_ifs
    · exact hA j
    · exact le_rfl
  · split_ifs
    · exact le_rfl
    · exact hA j

/-- The broad mass is nonincreasing in the threshold. -/
private theorem os_Br_anti {g : ℝ × ℝ → ℝ} (hg : ∀ z, 0 ≤ g z) (S : Matrix (Site N) (Site N) ℂ)
    {β : ℝ} (hβ : 0 ≤ β) (m : ℕ) (b : ℝ) {c c' : ℝ} (hcc : c ≤ c') (y : ℝ × ℝ) :
    moveBroad N β g S m b c' y ≤ moveBroad N β g S m b c y := by
  have hA : ∀ j, 0 ≤ moveG N g m y j * scatAlpha S j * fsE S β b j := fun j =>
    mul_nonneg (mul_nonneg (setIntegral_nonneg (si_box_meas N) fun z _ =>
      mul_nonneg (hg _) (si_kerP_nonneg N m z _)) (si_alpha_nonneg S j))
      (Finset.sum_nonneg fun k _ => mul_nonneg (si_P_nonneg S j k) (si_Q_bd hβ b _).1)
  unfold moveBroad fsBroadMass
  refine Finset.sum_le_sum fun j _ => ?_
  by_cases h' : IsBroad S β b c' j
  · have h : IsBroad S β b c j :=
      ⟨h'.1, (mul_le_mul_of_nonneg_right hcc (Real.sqrt_nonneg _)).trans h'.2⟩
    simp only [h, h', ite_true, le_refl]
  · simp only [h', ite_false]
    split_ifs
    · exact hA j
    · exact le_rfl

variable (e : Experiment) (hν : IsProbabilityMeasure e.shift) {ng : ℕ} (gr : GridNodes ng)

/-- The node index of a time is monotone, hence measurable. -/
private theorem os_gridIdx_meas : Measurable (gridIdx gr) := by
  refine Monotone.measurable fun s t hst => ?_
  unfold gridIdx
  exact Nat.findGreatest_mono_left (fun j hj => le_trans hj hst) ng

/-- The matrices of the step data are entrywise measurable in (sample, time). -/
private theorem os_S_meas (𝒜 : ℝ × ℝ → Set (e.GridΩ ng)) (jt m : ℕ) (Bs D Z : ℝ)
    (b₀ : ℝ → ℝ) (g : ℝ × ℝ → ℝ) (i k : Site e.N) :
    Measurable fun p => (moveStep e hν gr 𝒜 jt m Bs D Z b₀ g).S p i k := by
  have h : Measurable fun q : e.GridΩ ng × ℕ =>
      (if ∀ x, 0 ≤ q.1.1.2 x then e.nodeS q.1 q.2 else 1 : Matrix (Site e.N) (Site e.N) ℂ) i k :=
    measurable_from_prod_countable_left fun j => si_gS_meas e j i k
  exact h.comp (measurable_fst.prodMk ((os_gridIdx_meas gr).comp measurable_snd))

/-- The bracket of an integrand `F(S, y, b₀(s) + z)` of the step data as the offset integral of
the grid integrals at the node states. -/
private theorem os_node_brk (hmass : e.law Set.univ ≤ 1) (hτ0 : 0 ≤ e.τ) (hτ1 : e.τ ≤ 1)
    (𝒜 : ℝ × ℝ → Set (e.GridΩ ng))
    (h𝒜 : MeasurableSet {p : (ℝ × ℝ) × e.GridΩ ng | p.2 ∈ 𝒜 p.1}) {jt : ℕ} (hjt : jt ≤ ng)
    (m : ℕ) (Bs D : ℝ) {Z : ℝ} (hZ : 0 ≤ Z) (b₀ : ℝ → ℝ) (g : ℝ × ℝ → ℝ)
    (F : Matrix (Site e.N) (Site e.N) ℂ → ℝ × ℝ → ℝ → ℝ)
    (hF : ∀ s, Measurable fun p : (e.GridΩ ng × (ℝ × ℝ)) × ℝ =>
      F ((moveStep e hν gr 𝒜 jt m Bs D Z b₀ g).S (p.1.1, s)) p.1.2 (b₀ s + p.2))
    {B : ℝ} (hB : ∀ S : Matrix (Site e.N) (Site e.N) ℂ, S ∈ unitaryGroup (Site e.N) ℂ →
      Sᵀ = S → ∀ y b, 0 ≤ F S y b ∧ F S y b ≤ B) :
    (moveStep e hν gr 𝒜 jt m Bs D Z b₀ g).brk (fun q z =>
        F ((moveStep e hν gr 𝒜 jt m Bs D Z b₀ g).S q.1) q.2
          ((moveStep e hν gr 𝒜 jt m Bs D Z b₀ g).b₀ q.1.2 + z)) =
      ∫ z in (0 : ℝ)..Z, e.cInt hν gr 𝒜 (fun k y ω =>
        F (e.nodeS ω k) y (b₀ (clockTime gr k) + z)) jt ∧
    IntervalIntegrable (fun z => e.cInt hν gr 𝒜 (fun k y ω =>
        F (e.nodeS ω k) y (b₀ (clockTime gr k) + z)) jt) volume 0 Z := by
  set X := moveStep e hν gr 𝒜 jt m Bs D Z b₀ g with hX
  have hU : ∀ p, X.S p ∈ unitaryGroup (Site e.N) ℂ ∧ (X.S p)ᵀ = X.S p := fun p =>
    si_gS_unitary e hτ0 hτ1 p.1 (gridIdx gr p.2)
  obtain ⟨h1, h2, -⟩ := si_brk e hν gr hmass 𝒜 h𝒜 jt m Bs D hZ b₀ g
    (fun q z => F (X.S q.1) q.2 (X.b₀ q.1.2 + z)) (fun s => hF s) B fun q z _ => by
      rw [abs_of_nonneg (hB _ (hU q.1).1 (hU q.1).2 _ _).1]
      exact (hB _ (hU q.1).1 (hU q.1).2 _ _).2
  have hc : ∀ z, e.cInt hν gr 𝒜 (fun k y ω => F (X.S (ω, clockTime gr k)) y
      (X.b₀ (clockTime gr k) + z)) jt =
      e.cInt hν gr 𝒜 (fun k y ω => F (e.nodeS ω k) y (b₀ (clockTime gr k) + z)) jt := by
    intro z
    refine os_cInt_congr e hν gr 𝒜 jt _ _ fun k hk y => ?_
    filter_upwards [si_guard_ae e hν gr] with ω hω
    change F (if ∀ x, 0 ≤ ω.1.2 x then e.nodeS ω (gridIdx gr (clockTime gr k)) else 1) y
      (b₀ (clockTime gr k) + z) = _
    rw [si_gridIdx_time gr (hk.le.trans hjt)]
    simp only [hω, implies_true, ite_true]
  exact ⟨h1.trans (intervalIntegral.integral_congr fun z _ => hc z), h2.congr fun z _ => hc z⟩

/-- The step data of §45.2.6 are admissible in the sense of §44.1.1. -/
private theorem os_admissible (hmass : e.law Set.univ ≤ 1) (hτ0 : 0 ≤ e.τ) (hτ1 : e.τ ≤ 1)
    (𝒜 : ℝ × ℝ → Set (e.GridΩ ng))
    (h𝒜 : MeasurableSet {p : (ℝ × ℝ) × e.GridΩ ng | p.2 ∈ 𝒜 p.1}) (jt m : ℕ) {Bs : ℝ}
    (hBs : 0 < Bs) (D Z : ℝ) {b₀ : ℝ → ℝ} (hb₀ : Measurable b₀) {L : ℝ} (hL : 0 < L)
    {g : ℝ × ℝ → ℝ} (hg : TorusDensity e.N 64 L g) :
    (moveStep e hν gr 𝒜 jt m Bs D Z b₀ g).Admissible := by
  have hfin := si_grid_fin e hν gr hmass
  refine ⟨?_, Real.rpow_pos_of_pos hBs _, hb₀, ?_, ⟨64, L, by norm_num, hL, hg⟩,
    fun p => (si_gS_unitary e hτ0 hτ1 p.1 (gridIdx gr p.2)).1,
    fun p => (si_gS_unitary e hτ0 hτ1 p.1 (gridIdx gr p.2)).2,
    os_S_meas e hν gr 𝒜 jt m Bs D Z b₀ g⟩
  · exact si_sum_fin (Finset.range jt) (fun i => ENNReal.ofReal (clockStep gr i) •
      (e.gridLaw hν gr).prod (Measure.dirac (clockTime gr i)))
      fun i => Measure.smul_finite _ ENNReal.ofReal_ne_top
  · have : {q : (e.GridΩ ng × ℝ) × (ℝ × ℝ) | q.1.1 ∈ 𝒜 q.2} =
        (fun q : (e.GridΩ ng × ℝ) × (ℝ × ℝ) => (q.2, q.1.1)) ⁻¹'
          {p : (ℝ × ℝ) × e.GridΩ ng | p.2 ∈ 𝒜 p.1} := rfl
    change MeasurableSet {q : (e.GridΩ ng × ℝ) × (ℝ × ℝ) | q.1.1 ∈ 𝒜 q.2}
    rw [this]
    exact (measurable_snd.prodMk (measurable_fst.comp measurable_fst)) h𝒜

/-- The ambient energy of the step data: `V⁻¹ ∫ E dκ ≤ s_{j_t} 𝔣` for `𝔣 ≥ f̄` on `[0, T]`,
`s_{j_t} ≤ T`. -/
private theorem os_energy (hmass : e.law Set.univ ≤ 1) (hτ0 : 0 < e.τ) (hτ1 : e.τ < 1)
    (𝒜 : ℝ × ℝ → Set (e.GridΩ ng)) {jt : ℕ} (hjt : jt ≤ ng) (m : ℕ) (Bs D Z : ℝ)
    (b₀ : ℝ → ℝ) (g : ℝ × ℝ → ℝ) {T F : ℝ} (hT : clockTime gr ng = T)
    (hF : ∀ s ∈ Set.Icc 0 T, e.energy s ≤ F) (hF0 : 0 ≤ F) :
    ((e.N : ℝ) ^ 2)⁻¹ * ∫ p, ∑ i, rowEn (scatW ((moveStep e hν gr 𝒜 jt m Bs D Z b₀ g).S p))
      (siteVec e.N) i ∂(moveStep e hν gr 𝒜 jt m Bs D Z b₀ g).κ ≤ T * F := by
  have hfin := si_grid_fin e hν gr hmass
  have hlaw : IsFiniteMeasure e.law := ⟨lt_of_le_of_lt hmass ENNReal.one_lt_top⟩
  have hSF : SFinite (e.gridLaw hν gr) := instSFiniteOfSigmaFinite
  have hE : ∀ S : Matrix (Site e.N) (Site e.N) ℂ,
      ∑ i, rowEn (scatW S) (siteVec e.N) i = transEnergy S := fun S => by
    rw [transEnergy_eq_sum_siteEnergy]
    exact Finset.sum_congr rfl fun i _ => (siteEnergy_eq_rowEn S i).symm
  have hEn : ∀ S : Matrix (Site e.N) (Site e.N) ℂ, 0 ≤ transEnergy S := fun S => by
    rw [← hE S]
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun k _ =>
      mul_nonneg (si_W_nonneg S i k) (sq_nonneg _)
  set CB : ℝ := (e.N : ℝ) ^ 2 * (8 * (e.N : ℝ) ^ 2 / Real.pi ^ 2)
  let gS : e.GridΩ ng × ℝ → Matrix (Site e.N) (Site e.N) ℂ := fun p =>
    if ∀ x, 0 ≤ p.1.1.2 x then e.nodeS p.1 (gridIdx gr p.2) else 1
  have hgSm : ∀ i k, Measurable fun p => gS p i k := os_S_meas e hν gr 𝒜 jt m Bs D Z b₀ g
  have hU : ∀ p, gS p ∈ unitaryGroup (Site e.N) ℂ := fun p =>
    (si_gS_unitary e hτ0.le hτ1.le p.1 (gridIdx gr p.2)).1
  change ((e.N : ℝ) ^ 2)⁻¹ * ∫ p, ∑ i, rowEn (scatW (gS p)) (siteVec e.N) i
    ∂(∑ i ∈ Finset.range jt, ENNReal.ofReal (clockStep gr i) •
      (e.gridLaw hν gr).prod (Measure.dirac (clockTime gr i))) ≤ T * F
  have hfm : Measurable fun p => ∑ i, rowEn (scatW (gS p)) (siteVec e.N) i :=
    Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun k _ =>
      (si_W_meas hgSm i k).mul measurable_const
  have hfb : ∀ p, |∑ i, rowEn (scatW (gS p)) (siteVec e.N) i| ≤ CB := fun p => by
    rw [hE, abs_of_nonneg (hEn _)]
    exact transEnergy_le (hU p)
  have hint : ∀ i ∈ Finset.range jt, Integrable (fun p => ∑ i, rowEn (scatW (gS p))
      (siteVec e.N) i) (ENNReal.ofReal (clockStep gr i) •
        (e.gridLaw hν gr).prod (Measure.dirac (clockTime gr i))) := fun i _ => by
    have := Measure.smul_finite ((e.gridLaw hν gr).prod (Measure.dirac (clockTime gr i)))
      (ENNReal.ofReal_ne_top (r := clockStep gr i))
    exact Integrable.of_bound hfm.aestronglyMeasurable CB (ae_of_all _ fun p => by
      rw [Real.norm_eq_abs]; exact hfb p)
  have hN : (0 : ℝ) < (e.N : ℝ) ^ 2 := by
    have : (0 : ℝ) < e.N := by exact_mod_cast NeZero.pos e.N
    positivity
  have hslice : ∀ i ∈ Finset.range jt,
      ∫ p, ∑ l, rowEn (scatW (gS p)) (siteVec e.N) l
        ∂((e.gridLaw hν gr).prod (Measure.dirac (clockTime gr i)))
        = (e.N : ℝ) ^ 2 * e.energy (clockTime gr i) := by
    intro i hi
    have hi' : i ≤ ng := (Finset.mem_range.1 hi).le.trans hjt
    rw [Measure.prod_dirac, (measurableEmbedding_prod_mk_right (clockTime gr i)).integral_map]
    have hcong : ∀ᵐ ω ∂(e.gridLaw hν gr), ∑ l, rowEn (scatW (gS (ω, clockTime gr i)))
        (siteVec e.N) l = transEnergy (e.state ω.1 (clockRung ω.2 i) (clockY ω.2 i)) := by
      filter_upwards [si_guard_ae e hν gr] with ω hω
      rw [hE]
      change transEnergy (if ∀ x, 0 ≤ ω.1.2 x then e.nodeS ω (gridIdx gr (clockTime gr i))
        else 1) = _
      rw [si_gridIdx_time gr hi']
      simp only [hω, implies_true, ite_true]
      rfl
    rw [integral_congr_ae hcong]
    rw [(is_node_mean e gr (G := fun w A y => transEnergy (e.state w A y))
      (fun A => is_sd_trans_meas e A) (is_D_bound e hτ0 hτ1) i).2]
    unfold Experiment.energy
    rw [← mul_assoc, mul_inv_cancel₀ hN.ne', one_mul]
  have hκ : ∫ p, ∑ l, rowEn (scatW (gS p)) (siteVec e.N) l
      ∂(∑ i ∈ Finset.range jt, ENNReal.ofReal (clockStep gr i) •
        (e.gridLaw hν gr).prod (Measure.dirac (clockTime gr i))) =
      ∑ i ∈ Finset.range jt, clockStep gr i * ((e.N : ℝ) ^ 2 * e.energy (clockTime gr i)) := by
    rw [integral_finsetSum_measure hint]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [integral_smul_measure, hslice i hi, ENNReal.toReal_ofReal (si_step_nonneg gr i),
      smul_eq_mul]
  have hsum : ∑ i ∈ Finset.range jt, clockStep gr i = clockTime gr jt := by
    have h0 : clockTime gr 0 = 0 := by
      unfold clockTime
      rw [dite_eq_left (Nat.zero_le ng)]
      exact gr.time_zero
    unfold clockStep
    rw [Finset.sum_range_sub (fun j => clockTime gr j) jt, h0, sub_zero]
  have hjT : clockTime gr jt ≤ T := hT ▸ si_time_mono gr hjt
  rw [hκ]
  calc ((e.N : ℝ) ^ 2)⁻¹ * ∑ i ∈ Finset.range jt, clockStep gr i * ((e.N : ℝ) ^ 2 *
        e.energy (clockTime gr i))
      = ∑ i ∈ Finset.range jt, clockStep gr i * e.energy (clockTime gr i) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [mul_left_comm, ← mul_assoc ((e.N : ℝ) ^ 2)⁻¹, inv_mul_cancel₀ hN.ne', one_mul]
    _ ≤ ∑ i ∈ Finset.range jt, clockStep gr i * F := by
        refine Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hF _ ⟨si_time_nonneg gr i,
          (si_time_mono gr ((Finset.mem_range.1 hi).le.trans hjt)).trans hT.le⟩)
          (si_step_nonneg gr i)
    _ = clockTime gr jt * F := by rw [← Finset.sum_mul, hsum]
    _ ≤ T * F := mul_le_mul_of_nonneg_right hjT hF0

end OsStep

/-! ### Scalar facts of §45.2.6 -/

section OsScalar

/-- The halving selection of §45.2.6: if `C(0) ≤ A < 2ⁿ ρ` and `ρ ≤ C(dn)`, some `i < n` has
`C(di) ≤ 2 C(di + d)`. -/
private theorem os_sel {C : ℝ → ℝ} {d ρ A : ℝ} (n : ℕ) (hlow : ρ ≤ C (d * n)) (hC0 : C 0 ≤ A)
    (hA : A < 2 ^ n * ρ) : ∃ i < n, C (d * i) ≤ 2 * C (d * i + d) := by
  by_contra hne
  push Not at hne
  have key : ∀ i ≤ n, 2 ^ i * C (d * i) ≤ C 0 := by
    intro i hi
    induction i with
    | zero => simp
    | succ i ih =>
      have h1 := ih (by omega)
      have h2 := hne i (by omega)
      have h3 : (2 : ℝ) ^ i * (2 * C (d * i + d)) ≤ 2 ^ i * C (d * i) :=
        mul_le_mul_of_nonneg_left h2.le (by positivity)
      have e1 : d * ((i + 1 : ℕ) : ℝ) = d * i + d := by push_cast; ring
      rw [e1, pow_succ]
      linarith
  have h1 := key n le_rfl
  have h2 : (2 : ℝ) ^ n * ρ ≤ 2 ^ n * C (d * n) := mul_le_mul_of_nonneg_left hlow (by positivity)
  linarith

/-- `C'(1 + r) < 2^{⌊C_w(1 + x)/2⌋}` for `C_w ≥ 8(C' + 1)` and `r ≤ eˣ`. -/
private theorem os_two_pow {C' Cw x r : ℝ} (hC' : 0 ≤ C') (hCw : 8 * (C' + 1) ≤ Cw)
    (hx : 0 ≤ x) (hrx : r ≤ Real.exp x) : C' * (1 + r) < 2 ^ ⌊Cw * (1 + x) / 2⌋₊ := by
  set y := Cw * (1 + x) / 2
  set n := ⌊y⌋₊
  have hy : 4 * C' + 4 + 4 * x ≤ y := by
    have : 8 * (C' + 1) * (1 + x) ≤ Cw * (1 + x) := mul_le_mul_of_nonneg_right hCw (by linarith)
    have h2 : 8 * (C' + 1) * x ≥ 8 * x := by nlinarith
    simp only [y]
    linarith
  have hn : y - 1 < n := Nat.sub_one_lt_floor y
  have h2n : (2 : ℝ) ^ n = Real.exp (n * Real.log 2) := by
    rw [Real.exp_natCast_mul, Real.exp_log (by norm_num)]
  have hl2 := Real.log_two_gt_d9
  have hex : 2 * C' + 2 + x ≤ n * Real.log 2 := by nlinarith
  have hx1 : 1 ≤ Real.exp x := Real.one_le_exp hx
  have h1 : Real.exp (2 * C' + 2 + x) ≥ (2 * C' + 3) * Real.exp x := by
    rw [Real.exp_add]
    exact mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (2 * C' + 2)])
      (Real.exp_pos _).le
  have h3 : C' * (1 + r) ≤ 2 * C' * Real.exp x := by nlinarith
  rw [h2n]
  calc C' * (1 + r) ≤ 2 * C' * Real.exp x := h3
    _ < (2 * C' + 3) * Real.exp x := by nlinarith [Real.exp_pos x]
    _ ≤ Real.exp (2 * C' + 2 + x) := h1
    _ ≤ Real.exp (n * Real.log 2) := Real.exp_le_exp.2 hex

/-- `𝓑^x = e^{hx}` for `𝓑 = eʰ`. -/
private theorem os_rpow (h x : ℝ) : Real.exp h ^ x = Real.exp (h * x) := by
  rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]

/-- The size conditions on `K` used in §45.2.6, `h = (log K)⁴`, `𝓑 = eʰ`. -/
private theorem os_asym (A c : ℝ) (hA : 1 ≤ A) (hc : 0 < c) : ∃ K₁ : ℝ, ∀ K : ℝ, K₁ ≤ K →
    3 ≤ K ∧ A ≤ Real.log (boxScale K) ∧ A ≤ K ∧ Real.log (boxScale K) ≤ K ∧
    A * K ^ 5 ≤ boxScale K ∧ A * K ^ 5 * boxScale K ^ 2 ≤ Real.exp K ∧
    A * Real.log (boxScale K) ^ 2 + A ≤ c * Real.sqrt K := by
  set M : ℝ := 2 * A * (512 * 362880) / c with hM
  have hM0 : 0 ≤ M := by positivity
  set ℓ₀ : ℝ := 120 * (A + 16) + M + 10 with hℓ₀
  have hℓ₀1 : 1930 ≤ ℓ₀ := by linarith
  refine ⟨Real.exp ℓ₀, fun K hK => ?_⟩
  have hKpos : 0 < K := lt_of_lt_of_le (Real.exp_pos _) hK
  set ℓ := Real.log K with hℓ
  have hℓ0 : ℓ₀ ≤ ℓ := by
    rw [hℓ, ← Real.log_exp ℓ₀]
    exact Real.log_le_log (Real.exp_pos _) hK
  have hKe : K = Real.exp ℓ := (Real.exp_log hKpos).symm
  have hB : boxScale K = Real.exp (ℓ ^ 4) := rfl
  have hlogB : Real.log (boxScale K) = ℓ ^ 4 := by rw [hB, Real.log_exp]
  have hℓ1 : 1 ≤ ℓ := by linarith
  have hℓA : A ≤ ℓ := by linarith
  have hℓ22 : ℓ ≤ ℓ ^ 2 := by nlinarith
  have hℓ4 : ℓ ^ 2 ≤ ℓ ^ 4 := by nlinarith
  have hK5 : K ^ 5 = Real.exp (5 * ℓ) := by
    rw [hKe, ← Real.exp_natCast_mul]
    norm_num
  have hAe : A ≤ Real.exp A := by linarith [Real.add_one_le_exp A]
  have h5 := Real.pow_div_factorial_le_exp ℓ (by linarith) 5
  rw [← hKe] at h5
  norm_num [Nat.factorial] at h5
  have h6 : ℓ ^ 4 * 360 ≤ ℓ ^ 5 := by
    have : ℓ ^ 5 = ℓ ^ 4 * ℓ := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  refine ⟨by linarith [Real.add_one_le_exp ℓ₀], by rw [hlogB]; linarith,
    by linarith [Real.add_one_le_exp ℓ], by rw [hlogB]; nlinarith, ?_, ?_, ?_⟩
  · have h1 : A * K ^ 5 ≤ Real.exp (A + 5 * ℓ) := by
      rw [hK5, Real.exp_add]
      exact mul_le_mul_of_nonneg_right hAe (Real.exp_pos _).le
    refine h1.trans ?_
    rw [hB]
    exact Real.exp_le_exp.2 (by nlinarith)
  · have h1 : A * K ^ 5 * boxScale K ^ 2 ≤ Real.exp (A + 5 * ℓ + 2 * ℓ ^ 4) := by
      rw [hK5, hB, ← Real.exp_natCast_mul, Real.exp_add, Real.exp_add]
      push_cast
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hAe (Real.exp_pos _).le)
        (Real.exp_pos _).le
    refine h1.trans (Real.exp_le_exp.2 ?_)
    nlinarith
  · rw [hlogB]
    have hs : Real.sqrt K = Real.exp (ℓ / 2) := by
      have : Real.exp ℓ = Real.exp (ℓ / 2) * Real.exp (ℓ / 2) := by
        rw [← Real.exp_add]; ring_nf
      rw [hKe, this, Real.sqrt_mul_self (Real.exp_pos _).le]
    rw [hs]
    have h9 := Real.pow_div_factorial_le_exp (ℓ / 2) (by linarith) 9
    norm_num [Nat.factorial] at h9
    have hℓM : M ≤ ℓ := by linarith
    have hA8 : A * (ℓ ^ 4) ^ 2 + A ≤ 2 * A * ℓ ^ 8 := by
      have : 1 ≤ ℓ ^ 8 := one_le_pow₀ hℓ1
      nlinarith
    have hcM : 2 * A * (512 * 362880) = c * M := by
      rw [hM]; field_simp
    have hl9 : 2 * A * ℓ ^ 8 * (512 * 362880) ≤ c * ℓ ^ 9 := by
      have : c * ℓ ^ 9 = c * ℓ * ℓ ^ 8 := by ring
      rw [this]
      have h1 : 2 * A * ℓ ^ 8 * (512 * 362880) = c * M * ℓ ^ 8 := by rw [← hcM]; ring
      rw [h1]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hℓM hc.le) (by positivity)
    have h9' : ℓ ^ 9 / (512 * 362880) ≤ Real.exp (ℓ / 2) := by
      have : (ℓ / 2) ^ 9 / 362880 = ℓ ^ 9 / (512 * 362880) := by ring
      linarith
    calc A * (ℓ ^ 4) ^ 2 + A ≤ 2 * A * ℓ ^ 8 := hA8
      _ ≤ c * (ℓ ^ 9 / (512 * 362880)) := by
        rw [mul_div_assoc', le_div_iff₀ (by norm_num)]; exact hl9
      _ ≤ c * Real.exp (ℓ / 2) := mul_le_mul_of_nonneg_left h9' hc.le

/-- The two consequences of the moving-energy inequality on `[u₁, u₁ + Z]` used in §45.2.6:
`∫ E ≥ Z C_min/(2C_ν)` and `c₀ ∫ E ≤ ∫ Br_{c₀}`. -/
private theorem os_FF_bounds {Cf Ef Bs₀ Bc : ℝ → ℝ} {u₁ Z Cν δ Cmin c₀ : ℝ} (hZ : 0 ≤ Z)
    (hCν : 0 < Cν) (hc₀ : c₀ ≤ 1 / Cν)
    (hEi : IntervalIntegrable (fun z => Ef (u₁ + z)) volume 0 Z)
    (hBi : IntervalIntegrable (fun z => Bc (u₁ + z)) volume 0 Z)
    (hME : ∀ z ∈ Set.Icc 0 Z, Cf (u₁ + z) + Ef (u₁ + z) ≤ Cν * Bs₀ (u₁ + z) + δ)
    (hBE : ∀ z ∈ Set.Icc 0 Z, Bs₀ (u₁ + z) ≤ Ef (u₁ + z))
    (hBB : ∀ z ∈ Set.Icc 0 Z, Bs₀ (u₁ + z) ≤ Bc (u₁ + z))
    (hE0 : ∀ z ∈ Set.Icc 0 Z, 0 ≤ Ef (u₁ + z))
    (hCm : ∀ z ∈ Set.Icc 0 Z, Cmin ≤ Cf (u₁ + z)) (hδ0 : 0 ≤ δ) (hδ : 2 * δ ≤ Cmin) :
    Z * Cmin / (2 * Cν) ≤ ∫ z in (0 : ℝ)..Z, Ef (u₁ + z) ∧
      c₀ * ∫ z in (0 : ℝ)..Z, Ef (u₁ + z) ≤ ∫ z in (0 : ℝ)..Z, Bc (u₁ + z) := by
  constructor
  · have hlow : ∀ z ∈ Set.Icc 0 Z, Cmin / (2 * Cν) ≤ Ef (u₁ + z) := fun z hz => by
      have h1 := hME z hz
      have h2 := hBE z hz
      have h3 := hCm z hz
      have h4 := hE0 z hz
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    have := intervalIntegral.integral_mono_on hZ intervalIntegrable_const hEi hlow
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at this
    calc Z * Cmin / (2 * Cν) = Z * (Cmin / (2 * Cν)) := by ring
      _ ≤ _ := this
  · rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hZ (hEi.const_mul c₀) hBi fun z hz => ?_
    have h1 := hME z hz
    have h2 := hBE z hz
    have h3 := hCm z hz
    have h4 := hE0 z hz
    have h5 := hBB z hz
    have hc1 : c₀ * Cν ≤ 1 := by
      rw [le_div_iff₀ hCν] at hc₀; exact hc₀
    have h6 : Ef (u₁ + z) ≤ Cν * Bs₀ (u₁ + z) := by linarith
    by_cases hc0 : 0 ≤ c₀
    · calc c₀ * Ef (u₁ + z) ≤ c₀ * (Cν * Bs₀ (u₁ + z)) := mul_le_mul_of_nonneg_left h6 hc0
        _ = (c₀ * Cν) * Bs₀ (u₁ + z) := by ring
        _ ≤ 1 * Bs₀ (u₁ + z) := mul_le_mul_of_nonneg_right hc1 (by nlinarith)
        _ ≤ Bc (u₁ + z) := by linarith
    · push Not at hc0
      have : c₀ * Ef (u₁ + z) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hc0.le h4
      have hB0 : 0 ≤ Bs₀ (u₁ + z) := by nlinarith
      linarith

end OsScalar

section OsBrk

/-- `e d(s) ≤ 𝔣` on `[0, T]`. -/
private theorem os_fsup (e : Experiment) (hν : IsProbabilityMeasure e.shift)
    (hmass : e.law Set.univ ≤ 1) (hτ0 : 0 < e.τ) (hτ1 : e.τ < 1) {T : ℝ} :
    ∀ s ∈ Set.Icc 0 T, e.energy s ≤ e.fsup T := by
  have := hν
  have : IsFiniteMeasure e.law := ⟨lt_of_le_of_lt hmass ENNReal.one_lt_top⟩
  intro s hs
  exact le_csSup ((isCompact_Icc.image (is_energy_cont e hτ0 hτ1)).bddAbove) ⟨s, hs, rfl⟩

variable (e : Experiment) (hν : IsProbabilityMeasure e.shift) {ng : ℕ} (gr : GridNodes ng)

/-- `𝓕` and the bracket of the broad mass of the step data at `b₀ = b(u₁, ·)` as offset
integrals of the moving energy and broad mass along `b(u₁ + z, ·)` (§45.2.6). -/
private theorem os_brk_eq (hmass : e.law Set.univ ≤ 1) (hτ0 : 0 ≤ e.τ) (hτ1 : e.τ ≤ 1)
    (𝒜 : ℝ × ℝ → Set (e.GridΩ ng))
    (h𝒜 : MeasurableSet {p : (ℝ × ℝ) × e.GridΩ ng | p.2 ∈ 𝒜 p.1}) {jt : ℕ} (hjt : jt ≤ ng)
    (m : ℕ) {Bs : ℝ} (hBs : 2 ≤ Real.log Bs) (D : ℝ) {Z : ℝ}
    (hZ : 0 ≤ Z) (a : ℕ) (u₁ : ℝ) {L : ℝ} {g : ℝ × ℝ → ℝ} (hg : TorusDensity e.N 64 L g)
    (c₀ : ℝ) :
    let X := moveStep e hν gr 𝒜 jt m Bs D Z
      (moveCurve a (Real.log Bs) (1 / 16) u₁ (clockTime gr jt)) g
    let Eu := fun u => e.cInt hν gr 𝒜 (fun k y ω => moveEnergy e.N (1 / Real.log Bs) g
      (e.nodeS ω k) m (moveCurve a (Real.log Bs) (1 / 16) u (clockTime gr jt) (clockTime gr k))
        y) jt
    let Bu := fun u => e.cInt hν gr 𝒜 (fun k y ω => moveBroad e.N (1 / Real.log Bs) g
      (e.nodeS ω k) m (moveCurve a (Real.log Bs) (1 / 16) u (clockTime gr jt) (clockTime gr k))
        c₀ y) jt
    (X.FF = ∫ z in (0 : ℝ)..Z, Eu (u₁ + z) ∧
      IntervalIntegrable (fun z => Eu (u₁ + z)) volume 0 Z) ∧
    (X.brk (fun q z => fsBroadMass (X.S q.1) (X.G q.2) X.beta (X.b₀ q.1.2 + z) c₀) =
        ∫ z in (0 : ℝ)..Z, Bu (u₁ + z) ∧
      IntervalIntegrable (fun z => Bu (u₁ + z)) volume 0 Z) := by
  intro X Eu Bu
  have hh : 0 < Real.log Bs := by linarith
  have hβ : 0 < 1 / Real.log Bs := by positivity
  have hβ2 : 1 / Real.log Bs ≤ 2 * Real.log 2 := by
    rw [div_le_iff₀ hh]
    have := Real.log_two_gt_d9
    nlinarith
  set b₀ := moveCurve a (Real.log Bs) (1 / 16) u₁ (clockTime gr jt)
  have hcurve : ∀ s z, b₀ s + z = moveCurve a (Real.log Bs) (1 / 16) (u₁ + z)
      (clockTime gr jt) s := fun s z => by
    simp only [b₀, moveCurve]; ring
  have hSm : ∀ s, ∀ i k, Measurable fun p : (e.GridΩ ng × (ℝ × ℝ)) × ℝ =>
      X.S (p.1.1, s) i k := fun s i k =>
    (os_S_meas e hν gr 𝒜 jt m Bs D Z b₀ g i k).comp
      (measurable_fst.fst.prodMk measurable_const)
  have hbm : ∀ s, Measurable fun p : (e.GridΩ ng × (ℝ × ℝ)) × ℝ => b₀ s + p.2 := fun s =>
    measurable_const.add measurable_snd
  set BE := (Fintype.card (Site e.N) : ℝ) * ((Fintype.card (Site e.N) : ℝ) * (4 * (64 / L ^ 2 *
    ((∑ a : Site e.N, ∑ c : Site e.N, ‖siteVec e.N a - siteVec e.N c‖ ^ 2) *
      (1 / Real.log Bs / 2)))))
  have hEm : ∀ s, Measurable fun p : (e.GridΩ ng × (ℝ × ℝ)) × ℝ =>
      moveEnergy e.N (1 / Real.log Bs) g (X.S (p.1.1, s)) m (b₀ s + p.2) p.1.2 := fun s =>
    os_E_meas hg (hSm s) measurable_fst.snd (hbm s) _ m
  have hEb : ∀ S : Matrix (Site e.N) (Site e.N) ℂ, S ∈ unitaryGroup (Site e.N) ℂ → Sᵀ = S →
      ∀ y b, 0 ≤ moveEnergy e.N (1 / Real.log Bs) g S m b y ∧
        moveEnergy e.N (1 / Real.log Bs) g S m b y ≤ BE := fun S hS _ y b =>
    os_E_bd hg hS hβ.le m b y
  have hE := os_node_brk e hν gr hmass hτ0 hτ1 𝒜 h𝒜 hjt m Bs D hZ b₀ g
    (fun S y b => moveEnergy e.N (1 / Real.log Bs) g S m b y) hEm hEb
  have hBm : ∀ s, Measurable fun p : (e.GridΩ ng × (ℝ × ℝ)) × ℝ =>
      moveBroad e.N (1 / Real.log Bs) g (X.S (p.1.1, s)) m (b₀ s + p.2) c₀ p.1.2 := fun s =>
    os_Br_meas hg (hSm s) measurable_fst.snd (hbm s) hβ hβ2 m c₀
  have hBb : ∀ S : Matrix (Site e.N) (Site e.N) ℂ, S ∈ unitaryGroup (Site e.N) ℂ → Sᵀ = S →
      ∀ y b, 0 ≤ moveBroad e.N (1 / Real.log Bs) g S m b c₀ y ∧
        moveBroad e.N (1 / Real.log Bs) g S m b c₀ y ≤ BE := fun S hS _ y b =>
    ⟨(os_Br_le hg.nonneg S hβ.le m b c₀ y).1,
      (os_Br_le hg.nonneg S hβ.le m b c₀ y).2.trans (os_E_bd hg hS hβ.le m b y).2⟩
  have hB := os_node_brk e hν gr hmass hτ0 hτ1 𝒜 h𝒜 hjt m Bs D hZ b₀ g
    (fun S y b => moveBroad e.N (1 / Real.log Bs) g S m b c₀ y) hBm hBb
  have eF : X.FF = X.brk (fun q z => moveEnergy e.N (1 / Real.log Bs) g (X.S q.1) m
      (X.b₀ q.1.2 + z) q.2) := rfl
  have eB : X.brk (fun q z => fsBroadMass (X.S q.1) (X.G q.2) X.beta (X.b₀ q.1.2 + z) c₀) =
      X.brk (fun q z => moveBroad e.N (1 / Real.log Bs) g (X.S q.1) m
      (X.b₀ q.1.2 + z) c₀ q.2) := rfl
  have hfE : (fun z => e.cInt hν gr 𝒜 (fun k y ω => moveEnergy e.N (1 / Real.log Bs) g
      (e.nodeS ω k) m (b₀ (clockTime gr k) + z) y) jt) = fun z => Eu (u₁ + z) := by
    funext z
    simp only [Eu, hcurve]
  have hfB : (fun z => e.cInt hν gr 𝒜 (fun k y ω => moveBroad e.N (1 / Real.log Bs) g
      (e.nodeS ω k) m (b₀ (clockTime gr k) + z) c₀ y) jt) = fun z => Bu (u₁ + z) := by
    funext z
    simp only [Bu, hcurve]
  rw [eF, eB, hE.1, hB.1, ← hfE, ← hfB]
  exact ⟨⟨rfl, hE.2⟩, ⟨rfl, hB.2⟩⟩

end OsBrk

/-! ### `⟨𝒵⟩` of the step data against the selected variations of (45.27) [eq:FL18] -/

section OsZ

/-- `𝒵 ≥ 0` for a nonnegative tag. -/
private theorem os_fsVar_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Matrix ι ι ℂ)
    {χ : ι → ℝ} (hχ : ∀ i, 0 ≤ χ i) (X : ι → EuclideanSpace ℝ (Fin 5)) :
    0 ≤ fsVar S χ (vecYsq S X) := by
  have hY : ∀ i k, 0 ≤ vecYsq S X i k := fun i k => by unfold vecYsq; positivity
  have hwH : ∀ i k, 0 ≤ wH (scatW S) i k := fun i k =>
    div_nonneg (si_wQ_nonneg S i k) (by linarith [si_wQ_nonneg S i k])
  unfold fsVar
  refine add_nonneg (add_nonneg ?_ ?_) ?_
  · exact Finset.sum_nonneg fun i _ =>
      div_nonneg (mul_nonneg (hχ i) (hY i i)) (si_alpha_nonneg S i)
  · exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      mul_nonneg (mul_nonneg (le_max_of_le_left (hχ i)) (hwH i j)) (hY i j)
  · exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ =>
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (hχ j) (si_alpha_nonneg S j)) (hwH i j))
        (hwH j k)) (hY i k)

/-- The squared distances of the sphere test are at most `(2c_R)²`. -/
private theorem os_test_dist (N : ℕ) [NeZero N] (R : ℝ) (x : ℝ × ℝ) (l a : Site N) :
    ‖sphereTest N R x l - sphereTest N R x a‖ ^ 2 ≤ (2 * |sphereC N R|) ^ 2 := by
  have h1 : ‖sphereTest N R x l‖ = |sphereC N R| := sphere_norm_stereo _ _ _ _
  have h2 : ‖sphereTest N R x a‖ = |sphereC N R| := sphere_norm_stereo _ _ _ _
  have h3 := norm_sub_le (sphereTest N R x l) (sphereTest N R x a)
  exact pow_le_pow_left₀ (norm_nonneg _) (by linarith) 2

variable (e : Experiment) (hν : IsProbabilityMeasure e.shift) {ng : ℕ} (gr : GridNodes ng)

/-- `e_i = d_i/α_i` is measurable in a parameter of the state. -/
private theorem os_physE_meas {α : Type*} [MeasurableSpace α]
    {S : α → Matrix (Site e.N) (Site e.N) ℂ} (hS : ∀ i k, Measurable fun p => S p i k)
    (i : Site e.N) : Measurable fun p => e.physE (S p) i := by
  unfold Experiment.physE rowEn
  exact (Finset.measurable_sum _ fun k _ => (si_W_meas hS i k).mul measurable_const).div
    (si_alpha_meas hS i)

/-- `⟨𝒵⟩ ≤ I(Z_sel)` (node integral): the tag `χ_i = 1{e_i ≥ 2^{2(b₀(s) − 40h²)}}` of §44.1.1
is dominated by the selection `e_i ≥ r(s)²` of (45.27) [eq:FL18] when
`𝓑^{2D_v} r(s)² ≤ 2^{2(b₀(s) − 40h²)}`. -/
private theorem os_Zavg_le (hmass : e.law Set.univ ≤ 1) (hτ0 : 0 ≤ e.τ) (hτ1 : e.τ ≤ 1)
    (𝒜 : ℝ × ℝ → Set (e.GridΩ ng))
    (h𝒜 : MeasurableSet {p : (ℝ × ℝ) × e.GridΩ ng | p.2 ∈ 𝒜 p.1}) {jt : ℕ} (hjt : jt ≤ ng)
    {m : ℕ} (Bs D Z : ℝ) (b₀ : ℝ → ℝ) {L : ℝ} {g : ℝ × ℝ → ℝ}
    (hg : TorusDensity e.N 64 L g) (bn : ℝ → ℕ) (θ : ℕ) (Dv : ℝ) (hone : 1 ≤ Bs ^ (2 * Dv))
    (hstr : ∀ k, Bs ^ (2 * Dv) * ((2 : ℝ) ^ θ * 2 ^ bn (clockTime gr k)) ^ 2 ≤
      (2 : ℝ) ^ (2 * (b₀ (clockTime gr k) - 40 * Real.log Bs ^ 2))) :
    let rst := fun s => (2 : ℝ) ^ θ * 2 ^ bn s
    let hi := fun (ω : e.GridΩ ng) (k : ℕ) (i : Site e.N) =>
      rst (clockTime gr k) ^ 2 ≤ e.physE (e.nodeS ω k) i
    let Zsel := fun (k : ℕ) (y : ℝ × ℝ) (ω : e.GridΩ ng) => testAt e.N m g y fun X =>
      varZ0 (Finset.univ.filter (hi ω k)) (e.nodeS ω k) X +
      varZ1 (Finset.univ.filter fun p => hi ω k p.1 ∨ hi ω k p.2) (e.nodeS ω k) X +
      varZplus (Finset.univ.filter fun t => (hi ω k t.1 ∧ hi ω k t.2.2) ∨
        Bs ^ (2 * Dv) * rst (clockTime gr k) ^ 2 ≤ e.physE (e.nodeS ω k) t.2.1)
        (e.nodeS ω k) X
    (moveStep e hν gr 𝒜 jt m Bs D Z b₀ g).Zavg ≤ e.cInt hν gr 𝒜 Zsel jt := by
  intro rst hi Zsel
  set X := moveStep e hν gr 𝒜 jt m Bs D Z b₀ g with hXdef
  set c := |sphereC e.N (2 ^ m)|
  set n := (Fintype.card (Site e.N) : ℝ)
  set BZ := 3 * (n * (n * (4 * (2 * c) ^ 2)))
  have hdist : ∀ x l a, ‖sphereTest e.N (2 ^ m) x l - sphereTest e.N (2 ^ m) x a‖ ^ 2 ≤
      (2 * c) ^ 2 := fun x l a => os_test_dist e.N _ x l a
  have hXm : ∀ l, Measurable fun x : ℝ × ℝ => sphereTest e.N (2 ^ m) x l := fun l =>
    (si_test_cont _ l).measurable
  -- the step integrand on a time slice
  set U : (e.GridΩ ng × ℝ) × (ℝ × ℝ) → ℝ := fun q => testAt X.N X.m X.g q.2 fun f =>
    fsVar (X.S q.1) (X.chi q.1) (vecYsq (X.S q.1) f)
  have hUs : ∀ s, Measurable (fun p : e.GridΩ ng × (ℝ × ℝ) => U ((p.1, s), p.2)) ∧
      ∃ B, ∀ p : e.GridΩ ng × (ℝ × ℝ), 0 ≤ U ((p.1, s), p.2) ∧ U ((p.1, s), p.2) ≤ B := by
    intro s
    have hSs : ∀ a b, Measurable fun p : e.GridΩ ng × (ℝ × ℝ) => X.S (p.1, s) a b := fun a b =>
      (os_S_meas e hν gr 𝒜 jt m Bs D Z b₀ g a b).comp (measurable_fst.prodMk measurable_const)
    have hχm : ∀ i, Measurable fun p : e.GridΩ ng × (ℝ × ℝ) => X.chi (p.1, s) i := fun i => by
      unfold FSData.chi
      exact Measurable.ite (measurableSet_le (measurable_const : Measurable fun _ :
          e.GridΩ ng × (ℝ × ℝ) => (2 : ℝ) ^ (2 * (X.b₀ s - 40 * X.h ^ 2)))
        (os_physE_meas e (S := fun p : e.GridΩ ng × (ℝ × ℝ) => X.S (p.1, s)) hSs i))
        measurable_const measurable_const
    have hχ1 : ∀ (p : e.GridΩ ng × (ℝ × ℝ)) i, 0 ≤ X.chi (p.1, s) i ∧ X.chi (p.1, s) i ≤ 1 :=
      fun p i => by
        unfold FSData.chi
        split_ifs <;> norm_num
    exact si_Zint hg m (S := fun p : e.GridΩ ng × (ℝ × ℝ) => X.S (p.1, s)) hSs
      (fun p => (si_gS_unitary e hτ0 hτ1 p.1 (gridIdx gr s)).1) hχm hχ1 measurable_snd
  have hfin := si_grid_fin e hν gr hmass
  have hbox := si_box_fin e.N
  have hUi : ∀ i, Integrable (fun p : e.GridΩ ng × (ℝ × ℝ) => U ((p.1, clockTime gr i), p.2))
      ((e.gridLaw hν gr).prod (volume.restrict (torusBox e.N))) := fun i => by
    obtain ⟨hm1, B, hB⟩ := hUs (clockTime gr i)
    refine Integrable.of_bound hm1.aestronglyMeasurable B (ae_of_all _ fun p => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hB p).1]
    exact (hB p).2
  have hZavg : X.Zavg = e.cInt hν gr 𝒜 (fun k y ω => U ((ω, clockTime gr k), y)) jt :=
    si_avg_eq e hν gr hmass 𝒜 h𝒜 jt m Bs D Z b₀ g U hUi
  rw [hZavg]
  refine os_cInt_le e hν gr 𝒜 jt _ _ fun k hk => ?_
  -- integrability of the selected variations
  have hsel0 : ∀ a, MeasurableSet {v : ((ℝ × ℝ) × e.GridΩ ng) × (ℝ × ℝ) |
      a ∈ Finset.univ.filter (hi v.1.2 k)} := fun a => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact measurableSet_le measurable_const (os_physE_meas e
      (S := fun v : ((ℝ × ℝ) × e.GridΩ ng) × (ℝ × ℝ) => e.nodeS v.1.2 k)
      (fun i j => (si_nodeS_meas e k i j).comp measurable_fst.snd) a)
  have hsel1 : ∀ a : Site e.N × Site e.N, MeasurableSet {v : ((ℝ × ℝ) × e.GridΩ ng) × (ℝ × ℝ) |
      a ∈ Finset.univ.filter fun p => hi v.1.2 k p.1 ∨ hi v.1.2 k p.2} := fun a => by
    have h1 := hsel0 a.1
    have h2 := hsel0 a.2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2 ⊢
    rw [Set.ofPred_or]
    exact h1.union h2
  have hsel2 : ∀ a : Site e.N × Site e.N × Site e.N,
      MeasurableSet {v : ((ℝ × ℝ) × e.GridΩ ng) × (ℝ × ℝ) |
      a ∈ Finset.univ.filter fun t => (hi v.1.2 k t.1 ∧ hi v.1.2 k t.2.2) ∨
        Bs ^ (2 * Dv) * rst (clockTime gr k) ^ 2 ≤ e.physE (e.nodeS v.1.2 k) t.2.1} := fun a => by
    have h1 := hsel0 a.1
    have h2 := hsel0 a.2.2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2 ⊢
    rw [Set.ofPred_or, Set.ofPred_and]
    exact (h1.inter h2).union (measurableSet_le measurable_const (os_physE_meas e
      (S := fun v : ((ℝ × ℝ) × e.GridΩ ng) × (ℝ × ℝ) => e.nodeS v.1.2 k)
      (fun i j => (si_nodeS_meas e k i j).comp measurable_fst.snd) a.2.1))
  have hZm : Measurable fun p : (ℝ × ℝ) × e.GridΩ ng => Zsel k p.1 p.2 :=
    si_tA_meas hg m (α := (ℝ × ℝ) × e.GridΩ ng) measurable_fst
      (F := fun p X => varZ0 (Finset.univ.filter (hi p.2 k)) (e.nodeS p.2 k) X +
        varZ1 (Finset.univ.filter fun q => hi p.2 k q.1 ∨ hi p.2 k q.2) (e.nodeS p.2 k) X +
        varZplus (Finset.univ.filter fun t => (hi p.2 k t.1 ∧ hi p.2 k t.2.2) ∨
          Bs ^ (2 * Dv) * rst (clockTime gr k) ^ 2 ≤ e.physE (e.nodeS p.2 k) t.2.1)
          (e.nodeS p.2 k) X)
      (os_Zsel_meas (S := fun v : ((ℝ × ℝ) × e.GridΩ ng) × (ℝ × ℝ) => e.nodeS v.1.2 k)
        (fun i j => (si_nodeS_meas e k i j).comp measurable_fst.snd)
        (X := fun v => sphereTest e.N (2 ^ m) v.2) (fun l => (hXm l).comp measurable_snd)
        hsel0 hsel1 hsel2)
  have hZi : Integrable (fun p : e.GridΩ ng × (ℝ × ℝ) => Zsel k p.2 p.1)
      ((e.gridLaw hν gr).prod (volume.restrict (torusBox e.N))) := by
    refine os_int e hν gr hmass (F := Zsel k) hZm (B := 64 / L ^ 2 *
      (volume.real (torusBox e.N) * BZ)) ?_
    filter_upwards [os_guard e hν gr hτ0 hτ1] with ω hω y
    refine si_tA_bd hg m y fun x => ?_
    have := os_Zsel_bd (hω k).1 (hdist x) (Finset.univ.filter (hi ω k))
      (Finset.univ.filter fun p => hi ω k p.1 ∨ hi ω k p.2)
      (Finset.univ.filter fun t => (hi ω k t.1 ∧ hi ω k t.2.2) ∨
        Bs ^ (2 * Dv) * rst (clockTime gr k) ^ 2 ≤ e.physE (e.nodeS ω k) t.2.1)
    rw [abs_of_nonneg this.1]
    exact this.2
  refine os_cAvg_le e hν gr hmass 𝒜 h𝒜 (hUi k) hZi fun y => ?_
  filter_upwards [os_guard e hν gr hτ0 hτ1, si_guard_ae e hν gr] with ω hω hg0 _
  have hS : X.S (ω, clockTime gr k) = e.nodeS ω k := by
    change (if ∀ x, 0 ≤ ω.1.2 x then e.nodeS ω (gridIdx gr (clockTime gr k)) else 1) = _
    rw [si_gridIdx_time gr (hk.le.trans hjt)]
    simp only [hg0, implies_true, ite_true]
  set P : Site e.N → Prop := fun i => (2 : ℝ) ^ (2 * (b₀ (clockTime gr k) -
    40 * Real.log Bs ^ 2)) ≤ e.physE (e.nodeS ω k) i
  have hchi : X.chi (ω, clockTime gr k) = fun i => if P i then (1 : ℝ) else 0 := by
    funext i
    change (if (2 : ℝ) ^ (2 * (b₀ (clockTime gr k) - 40 * Real.log Bs ^ 2)) ≤
      rowEn (scatW (if ∀ x, 0 ≤ ω.1.2 x then e.nodeS ω (gridIdx gr (clockTime gr k)) else 1 :
        Matrix (Site e.N) (Site e.N) ℂ)) (siteVec e.N) i /
        scatAlpha (if ∀ x, 0 ≤ ω.1.2 x then e.nodeS ω (gridIdx gr (clockTime gr k)) else 1 :
        Matrix (Site e.N) (Site e.N) ℂ) i then (1 : ℝ) else 0) = _
    rw [si_gridIdx_time gr (hk.le.trans hjt), ite_eq_left (show ∀ x, 0 ≤ ω.1.2 x from hg0)]
    by_cases h : P i
    · have h' : (2 : ℝ) ^ (2 * (b₀ (clockTime gr k) - 40 * Real.log Bs ^ 2)) ≤
          rowEn (scatW (e.nodeS ω k)) (siteVec e.N) i / scatAlpha (e.nodeS ω k) i := h
      rw [ite_eq_left h', ite_eq_left h]
    · have h' : ¬ (2 : ℝ) ^ (2 * (b₀ (clockTime gr k) - 40 * Real.log Bs ^ 2)) ≤
          rowEn (scatW (e.nodeS ω k)) (siteVec e.N) i / scatAlpha (e.nodeS ω k) i := h
      rw [ite_eq_right h', ite_eq_right h]
  change testAt e.N m g y (fun f => fsVar (X.S (ω, clockTime gr k)) (X.chi (ω, clockTime gr k))
    (vecYsq (X.S (ω, clockTime gr k)) f)) ≤ Zsel k y ω
  rw [hchi, hS]
  have hrst0 : 0 ≤ rst (clockTime gr k) ^ 2 := sq_nonneg _
  have hPhi : ∀ i, P i → hi ω k i := fun i hP => by
    have h1 := hstr k
    have h2 : rst (clockTime gr k) ^ 2 ≤ Bs ^ (2 * Dv) * rst (clockTime gr k) ^ 2 :=
      le_mul_of_one_le_left hrst0 hone
    exact h2.trans (h1.trans hP)
  have hPs : ∀ i, P i → Bs ^ (2 * Dv) * rst (clockTime gr k) ^ 2 ≤ e.physE (e.nodeS ω k) i :=
    fun i hP => (hstr k).trans hP
  refine os_tA_mono hg m y (Φ := fun f => fsVar (e.nodeS ω k) (fun i => if P i then 1 else 0)
    (vecYsq (e.nodeS ω k) f)) ?_ (B := BZ) ?_ ?_ ?_
  · exact os_Zsel_meas (S := fun _ : ℝ × ℝ => e.nodeS ω k) (fun _ _ => measurable_const) hXm
      (fun _ => MeasurableSet.const _) (fun _ => MeasurableSet.const _)
      (fun _ => MeasurableSet.const _)
  · intro x
    exact (os_Zsel_bd (hω k).1 (hdist x) _ _ _).2
  · intro f
    exact os_fsVar_nonneg _ (fun i => by split_ifs <;> norm_num) f
  · intro x
    refine os_tag (e.nodeS ω k) (sphereTest e.N (2 ^ m) x) P _ _ _ (fun i hP => ?_)
      (fun i j hP => ?_) (fun i j l hP => ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hPhi i hP
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hP with hP | hP
      · exact Or.inl (hPhi i hP)
      · exact Or.inr (hPhi j hP)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact Or.inr (hPs j hP)

end OsZ

/-! ### The threshold right side of (45.27) [eq:FL18] against `C(u₀)` -/

section OsThrC

variable (e : Experiment) (hν : IsProbabilityMeasure e.shift) {ng : ℕ} (gr : GridNodes ng)

/-- With `b̂(s) = ⌊b(u₂, s)⌋`, `u₂ ≥ u₀`: `⟨g ∗ B_{m,b̂(t)}⟩ ≤ 2⟨𝒟_{b(u₀,t)}⟩` and
`[g ∗ Z_m(e ≥ 𝓑^{102} R_{b̂}²)] ≤ [𝒵_{b(u₀,s)}]` (§45.2.6). -/
private theorem os_thr_C (hmass : e.law Set.univ ≤ 1) (hτ0 : 0 ≤ e.τ) (hτ1 : e.τ ≤ 1)
    (𝒜 : ℝ × ℝ → Set (e.GridΩ ng))
    (h𝒜 : MeasurableSet {p : (ℝ × ℝ) × e.GridΩ ng | p.2 ∈ 𝒜 p.1}) {Bs : ℝ} (hBs : 2 ≤ Bs)
    {L : ℝ} {g : ℝ × ℝ → ℝ} (hg : TorusDensity e.N 64 L g) {m : ℕ} (hm : (2 : ℝ) ^ m ≤ e.N)
    (jt a : ℕ) {u₀ u₂ : ℝ} (hu : u₀ ≤ u₂) :
    let bn := fun s => ⌊moveCurve a (Real.log Bs) (1 / 16) u₂ (clockTime gr jt) s⌋₊
    let gB := fun (y : ℝ × ℝ) (ω : e.GridΩ ng) => ∫ x in torusBox e.N, g (y - x) *
      testB (scatW (e.nodeS ω jt)) m (bn (clockTime gr jt)) x
    let gZ := fun (k : ℕ) (y : ℝ × ℝ) (ω : e.GridΩ ng) => ∫ x in torusBox e.N, g (y - x) *
      testZ (scatW (e.nodeS ω k)) (Finset.univ.filter fun i =>
        Bs ^ (102 : ℝ) * (2 : ℝ) ^ (2 * bn (clockTime gr k)) ≤ e.physE (e.nodeS ω k) i) m x
    e.cAvg hν gr 𝒜 gB ≤ 2 * e.cAvg hν gr 𝒜 (fun y ω => moveD e.N (1 / Real.log Bs) g
      (scatW (e.nodeS ω jt)) m
        (moveCurve a (Real.log Bs) (1 / 16) u₀ (clockTime gr jt) (clockTime gr jt)) y) ∧
    e.cInt hν gr 𝒜 gZ jt ≤ e.cInt hν gr 𝒜 (fun k y ω => moveCen e.N Bs g (e.nodeS ω k) m
      (moveCurve a (Real.log Bs) (1 / 16) u₀ (clockTime gr jt) (clockTime gr k)) y) jt := by
  intro bn gB gZ
  have hh : 0 < Real.log Bs := Real.log_pos (by linarith)
  have hβ : 0 < 1 / Real.log Bs := by positivity
  have hcurve : ∀ s, moveCurve a (Real.log Bs) (1 / 16) u₀ (clockTime gr jt) s ≤
      moveCurve a (Real.log Bs) (1 / 16) u₂ (clockTime gr jt) s := fun s => by
    unfold moveCurve; linarith
  constructor
  · rw [← si_cAvg_smul]
    refine os_node_le e hν gr hmass hτ0 hτ1 𝒜 h𝒜 jt
      (fun S y => ∫ x in torusBox e.N, g (y - x) * testB (scatW S) m (bn (clockTime gr jt)) x)
      (fun S y => 2 * moveD e.N (1 / Real.log Bs) g (scatW S) m
        (moveCurve a (Real.log Bs) (1 / 16) u₀ (clockTime gr jt) (clockTime gr jt)) y)
      (is_gint_meas hg.meas (F := fun ω x => testB (scatW (e.nodeS ω jt)) m
        (bn (clockTime gr jt)) x) (os_B_meas (S := fun ω : e.GridΩ ng => e.nodeS ω jt)
          (fun i j => si_nodeS_meas e jt i j) m _))
      (measurable_const.mul (os_D_meas hg (S := fun ω : e.GridΩ ng => e.nodeS ω jt)
        (fun i j => si_nodeS_meas e jt i j) _ m _))
      (B := 256 * (e.N : ℝ) ^ 2) (B' := 2 * (256 * (e.N : ℝ) ^ 2))
      (fun S hS _ y => os_avg_abs (K := fun x => g (y - x)) (fun _ => hg.nonneg _)
        (is_tm_dens_flip hg y) fun x => os_B_bd hS hm _ x)
      (fun S hS hSs y => by
        have hD := os_D_bd hβ hg hm hS hSs
          (moveCurve a (Real.log Bs) (1 / 16) u₀ (clockTime gr jt) (clockTime gr jt)) y
        rw [abs_of_nonneg (by linarith [hD.1])]
        linarith [hD.2]) fun S hS hSs y => ?_
    have hbj : moveCurve a (Real.log Bs) (1 / 16) u₂ (clockTime gr jt) (clockTime gr jt) <
        (bn (clockTime gr jt) : ℝ) + 1 := Nat.lt_floor_add_one _
    exact (os_terminal hβ hg hm hS hSs hbj y).trans (by
      linarith [os_D_anti hβ hg hm hS hSs y (hcurve (clockTime gr jt))])
  · refine os_cInt_le e hν gr 𝒜 jt _ _ fun k _ => ?_
    have hsel : ∀ i, MeasurableSet {ω : e.GridΩ ng | i ∈ Finset.univ.filter fun i =>
        Bs ^ (102 : ℝ) * (2 : ℝ) ^ (2 * bn (clockTime gr k)) ≤ e.physE (e.nodeS ω k) i} :=
      fun i => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact measurableSet_le measurable_const
          (os_physE_meas e (fun i j => si_nodeS_meas e k i j) i)
    refine os_node_le e hν gr hmass hτ0 hτ1 𝒜 h𝒜 k
      (fun S y => ∫ x in torusBox e.N, g (y - x) * testZ (scatW S) (Finset.univ.filter fun i =>
        Bs ^ (102 : ℝ) * (2 : ℝ) ^ (2 * bn (clockTime gr k)) ≤ e.physE S i) m x)
      (fun S y => moveCen e.N Bs g S m
        (moveCurve a (Real.log Bs) (1 / 16) u₀ (clockTime gr jt) (clockTime gr k)) y)
      (is_gint_meas hg.meas (F := fun ω x => testZ (scatW (e.nodeS ω k))
        (Finset.univ.filter fun i => Bs ^ (102 : ℝ) * (2 : ℝ) ^ (2 * bn (clockTime gr k)) ≤
          e.physE (e.nodeS ω k) i) m x)
        (os_Z_meas (S := fun ω : e.GridΩ ng => e.nodeS ω k) (fun i j => si_nodeS_meas e k i j)
          hsel m))
      (os_Cen_meas hg (S := fun ω : e.GridΩ ng => e.nodeS ω k) (fun i j => si_nodeS_meas e k i j)
        Bs m _) (B := 256 * (e.N : ℝ) ^ 2) (B' := 256 * (e.N : ℝ) ^ 2)
      (fun S hS _ y => by
        have := os_avg_bd (K := fun x => g (y - x)) (fun _ => hg.nonneg _) (is_tm_dens_flip hg y)
          (fun x => (os_Z_bd hS hm (Finset.univ.filter fun i =>
            Bs ^ (102 : ℝ) * (2 : ℝ) ^ (2 * bn (clockTime gr k)) ≤ e.physE S i) x).1)
          fun x => (os_Z_bd hS hm _ x).2
        rw [abs_of_nonneg this.1]; exact this.2)
      (fun S hS _ y => by
        rw [abs_of_nonneg (os_Cen_bd hg hS hm Bs _ y).1]; exact (os_Cen_bd hg hS hm Bs _ y).2)
      fun S hS _ y => os_gZ_mono hg hS hm (fun i hi => ?_) y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    set x := moveCurve a (Real.log Bs) (1 / 16) u₀ (clockTime gr jt) (clockTime gr k)
    have hfl : ⌊x⌋₊ ≤ bn (clockTime gr k) := Nat.floor_le_floor (hcurve _)
    have h2 : (2 : ℝ) ^ (2 * ⌊x⌋₊) ≤ (2 : ℝ) ^ (2 * bn (clockTime gr k)) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    refine (os_pow_floor hBs x).trans (le_trans ?_ hi)
    exact mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg (by linarith) _)

end OsThrC

/-! ### Exponent bookkeeping of §45.2.6 -/

section OsExp

/-- `(2:ℝ)^x = e^{x log 2}` for real `x`. -/
private theorem os_two_rpow (x : ℝ) : (2 : ℝ) ^ x = Real.exp (Real.log 2 * x) :=
  Real.rpow_def_of_pos (by norm_num) x

/-- The rows of `J_m^*` are among those of `𝒵_b` for `b ≤ m − 3h³`, `h ≥ 7`:
`𝓑^{100} 2^{2b} ≤ 𝓑^{−100} R_m²`. -/
private theorem os_P1 {Bs h b : ℝ} {m : ℕ} (hB : Bs = Real.exp h) (hh : 7 ≤ h)
    (hb : b ≤ m - 3 * h ^ 3) :
    Bs ^ (100 : ℝ) * (2 : ℝ) ^ (2 * b) ≤ Bs ^ (-100 : ℝ) * ((2 : ℝ) ^ m) ^ 2 := by
  have h2m : ((2 : ℝ) ^ m) ^ 2 = Real.exp (Real.log 2 * (2 * m)) := by
    have a1 : (2 : ℝ) ^ m = Real.exp (m * Real.log 2) := by
      rw [Real.exp_natCast_mul, Real.exp_log (by norm_num)]
    rw [a1, sq, ← Real.exp_add]
    congr 1; ring
  rw [hB, os_rpow, os_rpow, os_two_rpow, h2m, ← Real.exp_add, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have hl2 := Real.log_two_gt_d9
  have hh2 : (49 : ℝ) ≤ h ^ 2 := by nlinarith
  have hq : 200 ≤ 6 * h ^ 2 * Real.log 2 := by nlinarith
  have h3 : 200 * h ≤ (6 * h ^ 2 * Real.log 2) * h :=
    mul_le_mul_of_nonneg_right hq (by linarith)
  have h4 : (6 * h ^ 2 * Real.log 2) * h = 2 * (3 * h ^ 3) * Real.log 2 := by ring
  have h5 : 2 * (3 * h ^ 3) * Real.log 2 ≤ 2 * (m - b) * Real.log 2 :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  nlinarith

/-- `𝓑^{2D_v} (2^θ 2^{b̂})² ≤ 2^{2(b₀ − 40h²)}` for `D_v = 24`,
`b̂ ≤ b₀ − 40h² − θ − 35h`. -/
private theorem os_hstr {Bs h b₀ Dv : ℝ} {θ bn : ℕ} (hB : Bs = Real.exp h) (hh : 0 ≤ h)
    (hDv : Dv = 24) (hbn : (bn : ℝ) ≤ b₀ - (40 * h ^ 2 + θ + 35 * h)) :
    Bs ^ (2 * Dv) * ((2 : ℝ) ^ θ * 2 ^ bn) ^ 2 ≤ (2 : ℝ) ^ (2 * (b₀ - 40 * h ^ 2)) := by
  have e1 : ((2 : ℝ) ^ θ * 2 ^ bn) ^ 2 = Real.exp (Real.log 2 * (2 * θ + 2 * bn)) := by
    have a1 : (2 : ℝ) ^ θ = Real.exp (θ * Real.log 2) := by
      rw [Real.exp_natCast_mul, Real.exp_log (by norm_num)]
    have a2 : (2 : ℝ) ^ bn = Real.exp (bn * Real.log 2) := by
      rw [Real.exp_natCast_mul, Real.exp_log (by norm_num)]
    rw [a1, a2, ← Real.exp_add, sq, ← Real.exp_add]
    congr 1; ring
  rw [hB, os_rpow, e1, os_two_rpow, ← Real.exp_add, hDv]
  refine Real.exp_le_exp.2 ?_
  have hl2 := Real.log_two_gt_d9
  have hl2' : 0 < Real.log 2 := by linarith
  have h1 : Real.log 2 * (2 * θ + 2 * bn) ≤
      Real.log 2 * (2 * (b₀ - 40 * h ^ 2) - 70 * h) := by
    refine mul_le_mul_of_nonneg_left ?_ hl2'.le
    linarith
  have h2 : h * (2 * 24) ≤ Real.log 2 * (70 * h) := by nlinarith
  nlinarith

/-- `b̂(s) − b̂(v) ≤ 2(1 + s − v)` for `b̂ = ⌊b(u, ·)⌋`, `b(u, ·) ≥ 0`, `ν = 1/16`. -/
private theorem os_lip (a : ℕ) {h u t : ℝ} (hh : 0 ≤ h) (hu : 0 ≤ u) (ht : 0 ≤ t) {v s : ℝ}
    (hvs : v ≤ s) :
    ((⌊moveCurve a h (1 / 16) u t s⌋₊ : ℕ) : ℝ) - ⌊moveCurve a h (1 / 16) u t v⌋₊ ≤
      2 * (1 + s - v) := by
  have hf : min (max s 0) t - min (max v 0) t ≤ s - v := by
    have h1 := abs_min_sub_min_le_max (max s 0) t (max v 0) t
    have h2 := abs_max_sub_max_le_abs s v 0
    rw [sub_self, abs_zero] at h1
    have h3 : |min (max s 0) t - min (max v 0) t| ≤ |s - v| :=
      h1.trans (max_le h2 (abs_nonneg _))
    rw [abs_of_nonneg (by linarith : 0 ≤ s - v)] at h3
    exact (le_abs_self _).trans h3
  have hs0 : 0 ≤ moveCurve a h (1 / 16) u t s := by
    unfold moveCurve
    have h1 : 0 ≤ min (max s 0) t := le_min (le_max_right s 0) ht
    have h2 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
    have h3 : 0 ≤ h ^ 3 := pow_nonneg hh 3
    linarith
  have h1 := Nat.floor_le hs0
  have h2 := Nat.sub_one_lt_floor (moveCurve a h (1 / 16) u t v)
  unfold moveCurve at h1 h2 ⊢
  linarith

/-- The small terms of (42.20) on the window of §45.2.6 sum to at most `𝓑^{−2}`. -/
private theorem os_is_small {h K CI G₀ A ε T F δb : ℝ} (hh : 2 ≤ h) (hK1 : 1 ≤ K) (hhK : h ≤ K)
    (hG : 3 ≤ G₀) (hCI : 0 < CI) (hA1 : 1 ≤ A) (hA : 8 * CI * (1 + G₀) ≤ A)
    (hA5 : A * K ^ 5 ≤ Real.exp h) (hA6 : A * K ^ 5 * Real.exp h ^ 2 ≤ Real.exp K)
    (hε0 : 0 ≤ ε) (hε : ε ≤ Real.exp (h * -100)) (hKT : K ≤ T) (hTK : T ≤ K ^ 2)
    (hF : F ≤ K ^ 2) (hδ : δb ≤ Real.exp (h * -10)) :
    CI * δb + CI * (ε + Real.exp (-T)) * T * F +
      CI * Real.exp (h * -G₀) * Real.sqrt ((1 + G₀ * h) * T * F) + Real.exp (h * -12) ≤
      Real.exp (h * -2) := by
  have hK0 : 0 ≤ K := by linarith
  have hT0 : 0 ≤ T := by linarith
  have hK4 : 1 ≤ K ^ 4 := one_le_pow₀ hK1
  have hK45 : K ^ 4 ≤ K ^ 5 := pow_le_pow_right₀ hK1 (by norm_num)
  have hK5 : 1 ≤ K ^ 5 := one_le_pow₀ hK1
  have hAK : A ≤ A * K ^ 5 := le_mul_of_one_le_right (by linarith) hK5
  have hG0 : 0 ≤ G₀ := by linarith
  have h8A : 8 * CI * K ^ 4 ≤ A * K ^ 5 := by
    have h1 : 8 * CI ≤ A := by nlinarith
    calc 8 * CI * K ^ 4 ≤ A * K ^ 4 := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ ≤ A * K ^ 5 := mul_le_mul_of_nonneg_left hK45 (by linarith)
  have h8CI : 8 * CI * K ^ 4 ≤ Real.exp h := by linarith
  -- first term
  have t1 : CI * δb ≤ Real.exp (h * -2) / 4 := by
    have h1 : 4 * CI ≤ Real.exp (h * 8) := by
      have : Real.exp h ≤ Real.exp (h * 8) := Real.exp_le_exp.2 (by nlinarith)
      nlinarith
    have h2 : Real.exp (h * -10) * Real.exp (h * 8) = Real.exp (h * -2) := by
      rw [← Real.exp_add]; ring_nf
    have h3 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (h * -10)).le
    calc CI * δb ≤ CI * Real.exp (h * -10) := mul_le_mul_of_nonneg_left hδ hCI.le
      _ ≤ _ := by nlinarith
  -- second term
  have t2 : CI * (ε + Real.exp (-T)) * T * F ≤ Real.exp (h * -2) / 4 := by
    have hc : 0 ≤ CI * (ε + Real.exp (-T)) * T := by positivity
    have h1 : CI * (ε + Real.exp (-T)) * T * F ≤ CI * (ε + Real.exp (-T)) * K ^ 4 := by
      calc CI * (ε + Real.exp (-T)) * T * F ≤ CI * (ε + Real.exp (-T)) * T * K ^ 2 :=
            mul_le_mul_of_nonneg_left hF hc
        _ ≤ CI * (ε + Real.exp (-T)) * K ^ 2 * K ^ 2 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hTK (by positivity))
              (by positivity)
        _ = _ := by ring
    have hT' : Real.exp (-T) ≤ Real.exp (-K) := Real.exp_le_exp.2 (by linarith)
    have e2 : Real.exp h ^ 2 = Real.exp (h * 2) := by
      rw [← Real.exp_natCast_mul]; ring_nf
    have hm2 : Real.exp (h * -2) * Real.exp (h * 2) = 1 := by
      rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
    have hb1 : 8 * CI * K ^ 4 * Real.exp (h * 2) ≤ Real.exp (h * 100) := by
      have e1 : Real.exp h * Real.exp (h * 2) = Real.exp (h * 3) := by
        rw [← Real.exp_add]; ring_nf
      have e3 : Real.exp (h * 3) ≤ Real.exp (h * 100) := Real.exp_le_exp.2 (by nlinarith)
      have := mul_le_mul_of_nonneg_right h8CI (Real.exp_pos (h * 2)).le
      linarith
    have hb2 : 8 * CI * K ^ 4 * Real.exp (h * 2) ≤ Real.exp K := by
      rw [e2] at hA6
      have := mul_le_mul_of_nonneg_right h8A (Real.exp_pos (h * 2)).le
      linarith
    have key : ∀ x y : ℝ, 0 < x → x * y = 1 → 8 * CI * K ^ 4 * Real.exp (h * 2) ≤ y →
        CI * x * K ^ 4 ≤ Real.exp (h * -2) / 8 := by
      intro x y hx hxy hb
      have h3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb hx.le)
        (Real.exp_pos (h * -2)).le
      rw [hxy, one_mul] at h3
      have e4 : x * (8 * CI * K ^ 4 * Real.exp (h * 2)) * Real.exp (h * -2) =
          8 * (CI * x * K ^ 4) * (Real.exp (h * -2) * Real.exp (h * 2)) := by ring
      rw [e4, hm2, mul_one] at h3
      linarith
    have hs1 : CI * ε * K ^ 4 ≤ Real.exp (h * -2) / 8 := by
      have hm : Real.exp (h * -100) * Real.exp (h * 100) = 1 := by
        rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
      have hεK : CI * ε * K ^ 4 ≤ CI * Real.exp (h * -100) * K ^ 4 := by gcongr
      exact hεK.trans (key _ _ (Real.exp_pos _) hm hb1)
    have hs2 : CI * Real.exp (-K) * K ^ 4 ≤ Real.exp (h * -2) / 8 :=
      key _ _ (Real.exp_pos _) (by rw [← Real.exp_add]; ring_nf; exact Real.exp_zero) hb2
    have hs3 : CI * (ε + Real.exp (-T)) * K ^ 4 ≤
        CI * ε * K ^ 4 + CI * Real.exp (-K) * K ^ 4 := by
      have : CI * (ε + Real.exp (-T)) * K ^ 4 =
          CI * ε * K ^ 4 + CI * Real.exp (-T) * K ^ 4 := by ring
      rw [this]
      gcongr
    linarith
  -- third term
  have t3 : CI * Real.exp (h * -G₀) * Real.sqrt ((1 + G₀ * h) * T * F) ≤
      Real.exp (h * -2) / 4 := by
    have hx : 1 ≤ 1 + G₀ * h := by nlinarith
    have hsq : Real.sqrt ((1 + G₀ * h) * T * F) ≤ (1 + G₀ * h) * K ^ 2 := by
      rw [Real.sqrt_le_left (by positivity)]
      have h1 : (1 + G₀ * h) * T * F ≤ (1 + G₀ * h) * T * K ^ 2 :=
        mul_le_mul_of_nonneg_left hF (by positivity)
      have h2 : (1 + G₀ * h) * T * K ^ 2 ≤ (1 + G₀ * h) * K ^ 2 * K ^ 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hTK (by positivity))
          (by positivity)
      have h3 : (1 + G₀ * h) * K ^ 2 * K ^ 2 ≤ ((1 + G₀ * h) * K ^ 2) ^ 2 := by
        have : (1 + G₀ * h) * K ^ 2 * K ^ 2 * 1 ≤ (1 + G₀ * h) * K ^ 2 * K ^ 2 * (1 + G₀ * h) :=
          mul_le_mul_of_nonneg_left hx (by positivity)
        nlinarith
      linarith
    have h1 : 4 * CI * ((1 + G₀ * h) * K ^ 2) ≤ Real.exp h := by
      have hGK : (1 + G₀ * h) ≤ (1 + G₀) * K := by nlinarith
      have h2 : K ^ 3 ≤ K ^ 5 := pow_le_pow_right₀ hK1 (by norm_num)
      have h3 : 4 * CI * ((1 + G₀ * h) * K ^ 2) ≤ 4 * CI * ((1 + G₀) * K * K ^ 2) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hGK (by positivity))
          (by positivity)
      have h4 : 4 * CI * ((1 + G₀) * K * K ^ 2) = 4 * CI * (1 + G₀) * K ^ 3 := by ring
      have h5 : 4 * CI * (1 + G₀) * K ^ 3 ≤ A * K ^ 5 := by
        have h6 : 4 * CI * (1 + G₀) ≤ A := by nlinarith
        calc 4 * CI * (1 + G₀) * K ^ 3 ≤ A * K ^ 3 :=
              mul_le_mul_of_nonneg_right h6 (by positivity)
          _ ≤ A * K ^ 5 := mul_le_mul_of_nonneg_left h2 (by linarith)
      linarith
    have h2 : Real.exp h * Real.exp (h * -G₀) ≤ Real.exp (h * -2) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by nlinarith)
    have h3 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (h * -G₀)).le
    calc CI * Real.exp (h * -G₀) * Real.sqrt ((1 + G₀ * h) * T * F)
        ≤ CI * Real.exp (h * -G₀) * ((1 + G₀ * h) * K ^ 2) :=
          mul_le_mul_of_nonneg_left hsq (by positivity)
      _ ≤ _ := by nlinarith
  -- fourth term
  have t4 : Real.exp (h * -12) ≤ Real.exp (h * -2) / 4 := by
    have h1 : Real.exp (h * -12) * Real.exp (h * 10) = Real.exp (h * -2) := by
      rw [← Real.exp_add]; ring_nf
    have h2 : 4 ≤ Real.exp (h * 10) := by
      have := Real.add_one_le_exp (h * 10)
      nlinarith
    have h3 := mul_le_mul_of_nonneg_left h2 (Real.exp_pos (h * -12)).le
    linarith
  linarith

end OsExp

/-! ### The node integrals of (45.23) [eq:FL14] and the step bounds of §45.2.6 -/

section OsEB

variable (e : Experiment) (hν : IsProbabilityMeasure e.shift) {ng : ℕ} (gr : GridNodes ng)

/-- Node integrals of pointwise nonnegative integrands are nonnegative. -/
private theorem os_cInt_nonneg (𝒜 : ℝ × ℝ → Set (e.GridΩ ng)) (j : ℕ)
    {H : ℕ → ℝ × ℝ → e.GridΩ ng → ℝ} (hH : ∀ k y ω, 0 ≤ H k y ω) :
    0 ≤ e.cInt hν gr 𝒜 H j := by
  unfold Experiment.cInt Experiment.cAvg
  exact Finset.sum_nonneg fun k _ => mul_nonneg (si_step_nonneg gr k)
    (mul_nonneg (by positivity) (integral_nonneg fun y =>
      integral_nonneg fun ω => Set.indicator_nonneg (fun ω _ => hH k y ω) ω))

/-- Node integrals: `I(d^ψ) ≥ 0`, `I(Br_{c'}) ≤ I(d^ψ)` and `I(Br_{c'}) ≤ I(Br_c)` for `c ≤ c'`. -/
private theorem os_EB (hmass : e.law Set.univ ≤ 1) (hτ0 : 0 ≤ e.τ) (hτ1 : e.τ ≤ 1)
    (𝒜 : ℝ × ℝ → Set (e.GridΩ ng))
    (h𝒜 : MeasurableSet {p : (ℝ × ℝ) × e.GridΩ ng | p.2 ∈ 𝒜 p.1}) {Bs : ℝ}
    (hBs : 2 ≤ Real.log Bs) {L : ℝ} {g : ℝ × ℝ → ℝ} (hg : TorusDensity e.N 64 L g)
    (m jt : ℕ) (b : ℕ → ℝ) {c c' : ℝ} (hcc : c ≤ c') :
    0 ≤ e.cInt hν gr 𝒜 (fun k y ω => moveEnergy e.N (1 / Real.log Bs) g (e.nodeS ω k) m
      (b k) y) jt ∧
    e.cInt hν gr 𝒜 (fun k y ω => moveBroad e.N (1 / Real.log Bs) g (e.nodeS ω k) m
      (b k) c' y) jt ≤
      e.cInt hν gr 𝒜 (fun k y ω => moveEnergy e.N (1 / Real.log Bs) g (e.nodeS ω k) m
        (b k) y) jt ∧
    e.cInt hν gr 𝒜 (fun k y ω => moveBroad e.N (1 / Real.log Bs) g (e.nodeS ω k) m
      (b k) c' y) jt ≤
      e.cInt hν gr 𝒜 (fun k y ω => moveBroad e.N (1 / Real.log Bs) g (e.nodeS ω k) m
        (b k) c y) jt := by
  have hh : 0 < Real.log Bs := by linarith
  have hβ : 0 < 1 / Real.log Bs := by positivity
  have hβ2 : 1 / Real.log Bs ≤ 2 * Real.log 2 := by
    rw [div_le_iff₀ hh]
    have := Real.log_two_gt_d9
    nlinarith
  set BE := (Fintype.card (Site e.N) : ℝ) * ((Fintype.card (Site e.N) : ℝ) * (4 * (64 / L ^ 2 *
    ((∑ a : Site e.N, ∑ c : Site e.N, ‖siteVec e.N a - siteVec e.N c‖ ^ 2) *
      (1 / Real.log Bs / 2)))))
  have hSk : ∀ k, ∀ i j, Measurable fun p : (ℝ × ℝ) × e.GridΩ ng => e.nodeS p.2 k i j :=
    fun k i j => (si_nodeS_meas e k i j).comp measurable_snd
  have hEm : ∀ k, Measurable fun p : (ℝ × ℝ) × e.GridΩ ng =>
      moveEnergy e.N (1 / Real.log Bs) g (e.nodeS p.2 k) m (b k) p.1 := fun k =>
    os_E_meas hg (hSk k) measurable_fst measurable_const _ m
  have hBm : ∀ k c₁, Measurable fun p : (ℝ × ℝ) × e.GridΩ ng =>
      moveBroad e.N (1 / Real.log Bs) g (e.nodeS p.2 k) m (b k) c₁ p.1 := fun k c₁ =>
    os_Br_meas hg (hSk k) measurable_fst measurable_const hβ hβ2 m c₁
  have hEb : ∀ k, ∀ S : Matrix (Site e.N) (Site e.N) ℂ, S ∈ unitaryGroup (Site e.N) ℂ →
      Sᵀ = S → ∀ y, |moveEnergy e.N (1 / Real.log Bs) g S m (b k) y| ≤ BE :=
    fun k S hS _ y => by
      rw [abs_of_nonneg (os_E_bd hg hS hβ.le m (b k) y).1]
      exact (os_E_bd hg hS hβ.le m (b k) y).2
  have hBb : ∀ k c₁, ∀ S : Matrix (Site e.N) (Site e.N) ℂ, S ∈ unitaryGroup (Site e.N) ℂ →
      Sᵀ = S → ∀ y, |moveBroad e.N (1 / Real.log Bs) g S m (b k) c₁ y| ≤ BE :=
    fun k c₁ S hS _ y => by
      rw [abs_of_nonneg (os_Br_le hg.nonneg S hβ.le m (b k) c₁ y).1]
      exact (os_Br_le hg.nonneg S hβ.le m (b k) c₁ y).2.trans (os_E_bd hg hS hβ.le m (b k) y).2
  refine ⟨os_cInt_nonneg e hν gr 𝒜 jt fun k y ω =>
      (os_Br_le hg.nonneg (e.nodeS ω k) hβ.le m (b k) 0 y).1.trans
        (os_Br_le hg.nonneg (e.nodeS ω k) hβ.le m (b k) 0 y).2,
    os_cInt_le e hν gr 𝒜 jt _ _ fun k _ => ?_, os_cInt_le e hν gr 𝒜 jt _ _ fun k _ => ?_⟩
  · exact os_node_le e hν gr hmass hτ0 hτ1 𝒜 h𝒜 k
      (fun S y => moveBroad e.N (1 / Real.log Bs) g S m (b k) c' y)
      (fun S y => moveEnergy e.N (1 / Real.log Bs) g S m (b k) y) (hBm k c') (hEm k)
      (hBb k c') (hEb k) fun S _ _ y => (os_Br_le hg.nonneg S hβ.le m (b k) c' y).2
  · exact os_node_le e hν gr hmass hτ0 hτ1 𝒜 h𝒜 k
      (fun S y => moveBroad e.N (1 / Real.log Bs) g S m (b k) c' y)
      (fun S y => moveBroad e.N (1 / Real.log Bs) g S m (b k) c y) (hBm k c') (hBm k c)
      (hBb k c') (hBb k c) fun S _ _ y => os_Br_anti hg.nonneg S hβ.le m (b k) hcc y

/-- The node integral `I(d^ψ_{b(u,s)})` of (45.23) [eq:FL14] on the grid. -/
def offsetSelect_en (𝒜 : ℝ × ℝ → Set (e.GridΩ ng)) (jt m a : ℕ) (Bs : ℝ) (g : ℝ × ℝ → ℝ)
    (u : ℝ) : ℝ :=
  e.cInt hν gr 𝒜 (fun k y ω => moveEnergy e.N (1 / Real.log Bs) g (e.nodeS ω k) m
    (moveCurve a (Real.log Bs) (1 / 16) u (clockTime gr jt) (clockTime gr k)) y) jt

/-- The node integral `I(Br_c(b(u,s)))` of (45.23) [eq:FL14] on the grid. -/
def offsetSelect_br (𝒜 : ℝ × ℝ → Set (e.GridΩ ng)) (jt m a : ℕ) (Bs : ℝ) (g : ℝ × ℝ → ℝ)
    (c u : ℝ) : ℝ :=
  e.cInt hν gr 𝒜 (fun k y ω => moveBroad e.N (1 / Real.log Bs) g (e.nodeS ω k) m
    (moveCurve a (Real.log Bs) (1 / 16) u (clockTime gr jt) (clockTime gr k)) c y) jt

/-- From (45.23) [eq:FL14] on `[u₀ + Z, u₀ + 2Z]`: `𝓕 ≥ Z C(u₀ + 2Z)/(2C_ν)` and
`c₀ 𝓕 ≤ I(Br_{c₀})` for the step data at `b₀ = b(u₀ + Z, ·)` (§45.2.6). -/
private theorem os_FFpart (hmass : e.law Set.univ ≤ 1) (hτ0 : 0 ≤ e.τ) (hτ1 : e.τ ≤ 1)
    (𝒜 : ℝ × ℝ → Set (e.GridΩ ng))
    (h𝒜 : MeasurableSet {p : (ℝ × ℝ) × e.GridΩ ng | p.2 ∈ 𝒜 p.1}) {jt : ℕ} (hjt : jt ≤ ng)
    {m : ℕ} (hm : (2 : ℝ) ^ m ≤ e.N) (a : ℕ) {Bs D Z u₀ cs Cν c₀ δ : ℝ} {L : ℝ}
    {g : ℝ × ℝ → ℝ} (hg : TorusDensity e.N 64 L g) (hBs1 : 1 < Bs) (hlogB : 2 ≤ Real.log Bs)
    (hZ : 0 ≤ Z) (hCν : 0 < Cν) (hc₀ : c₀ ≤ cs) (hc₀' : c₀ ≤ 1 / Cν) (hδ0 : 0 ≤ δ)
    (hδ : 2 * δ ≤ moveC e hν gr 𝒜 jt m a Bs g (u₀ + 2 * Z))
    (hME : ∀ z ∈ Set.Icc 0 Z, moveC e hν gr 𝒜 jt m a Bs g (u₀ + Z + z) +
      offsetSelect_en e hν gr 𝒜 jt m a Bs g (u₀ + Z + z) ≤
        Cν * offsetSelect_br e hν gr 𝒜 jt m a Bs g cs (u₀ + Z + z) + δ) :
    let X := moveStep e hν gr 𝒜 jt m Bs D Z
      (moveCurve a (Real.log Bs) (1 / 16) (u₀ + Z) (clockTime gr jt)) g
    Z * moveC e hν gr 𝒜 jt m a Bs g (u₀ + 2 * Z) / (2 * Cν) ≤ X.FF ∧
      c₀ * X.FF ≤ X.brk fun q z => fsBroadMass (X.S q.1) (X.G q.2) X.beta (X.b₀ q.1.2 + z) c₀ := by
  intro X
  obtain ⟨⟨hFF, hEi⟩, ⟨hBr, hBi⟩⟩ := os_brk_eq e hν gr hmass hτ0 hτ1 𝒜 h𝒜 hjt m hlogB D hZ a
    (u₀ + Z) hg c₀
  have hEB := fun u => os_EB e hν gr hmass hτ0 hτ1 𝒜 h𝒜 hlogB hg m jt
      (fun k => moveCurve a (Real.log Bs) (1 / 16) u (clockTime gr jt) (clockTime gr k)) hc₀
  obtain ⟨h1, h2⟩ := os_FF_bounds (Cf := moveC e hν gr 𝒜 jt m a Bs g)
    (Ef := offsetSelect_en e hν gr 𝒜 jt m a Bs g)
    (Bs₀ := offsetSelect_br e hν gr 𝒜 jt m a Bs g cs)
    (Bc := offsetSelect_br e hν gr 𝒜 jt m a Bs g c₀) (u₁ := u₀ + Z)
    (Cmin := moveC e hν gr 𝒜 jt m a Bs g (u₀ + 2 * Z)) hZ hCν hc₀' hEi hBi hME
    (fun z _ => (hEB _).2.1) (fun z _ => (hEB _).2.2) (fun z _ => (hEB _).1)
    (fun z hz => os_C_anti e hν gr 𝒜 hmass hτ0 hτ1 h𝒜 hBs1 hg hm jt a (by linarith [hz.2]))
    hδ0 hδ
  refine ⟨?_, ?_⟩
  · rw [hFF]; exact h1
  · rw [hFF, hBr]; exact h2

/-- `ρ ≤ C(u)` on the window `[0, W]` (§45.2.6). -/
private theorem os_low (hmass : e.law Set.univ ≤ 1) (hτ0 : 0 ≤ e.τ) (hτ1 : e.τ ≤ 1)
    (𝒜 : ℝ × ℝ → Set (e.GridΩ ng))
    (h𝒜 : MeasurableSet {p : (ℝ × ℝ) × e.GridΩ ng | p.2 ∈ 𝒜 p.1}) {Bs G₀ W : ℝ}
    {m a jt : ℕ} (hBs1 : 1 < Bs) (hh7 : 7 ≤ Real.log Bs) (hm : (2 : ℝ) ^ m ≤ e.N)
    (hg : TorusDensity e.N 64 (Bs ^ G₀ * 2 ^ m) (stageG e.N (Bs ^ G₀ * 2 ^ m)))
    (hwin : (a : ℝ) + 5 * Real.log Bs ^ 3 + W + clockTime gr jt / 16 ≤ m) {u : ℝ}
    (huW : u ≤ W) :
    e.cAvg hν gr 𝒜 (fun y ω => e.retainA gr Bs G₀ m ω jt y) ≤
      moveC e hν gr 𝒜 jt m a Bs (stageG e.N (Bs ^ G₀ * 2 ^ m)) u := by
  have hBe : Bs = Real.exp (Real.log Bs) := (Real.exp_log (by linarith)).symm
  have hh : 0 < Real.log Bs := by linarith
  have ht := si_time_nonneg gr jt
  have hcurve : ∀ k, moveCurve a (Real.log Bs) (1 / 16) u (clockTime gr jt) (clockTime gr k) ≤
      m - 3 * Real.log Bs ^ 3 := fun k => by
    unfold moveCurve
    have : min (max (clockTime gr k) 0) (clockTime gr jt) ≤ clockTime gr jt := min_le_right _ _
    linarith
  have h1 := os_rho_le e hν gr hmass hτ0 hτ1 𝒜 h𝒜 (by linarith : 0 < Bs) rfl rfl hg hm jt
    (fun k => moveCurve a (Real.log Bs) (1 / 16) u (clockTime gr jt) (clockTime gr k))
    fun k => os_P1 hBe hh7 (hcurve k)
  have h2 := os_D_avg_nonneg e hν gr 𝒜 hmass hτ0 hτ1 h𝒜 (β := 1 / Real.log Bs) (by positivity)
    hg hm jt (moveCurve a (Real.log Bs) (1 / 16) u (clockTime gr jt) (clockTime gr jt))
  unfold moveC
  linarith

/-- The ambient bounds of §44.1.1 for the step data at `b₀ = b(u₁, ·)`. -/
private theorem os_amb (hmass : e.law Set.univ ≤ 1) (hτ0 : 0 < e.τ) (hτ1 : e.τ < 1)
    (𝒜 : ℝ × ℝ → Set (e.GridΩ ng)) {jt : ℕ} (hjt : jt ≤ ng) {m a : ℕ} {Bs D Z u₁ K T : ℝ}
    (g : ℝ × ℝ → ℝ) (hD1 : 1 ≤ D) (hDB : D ≤ Bs) (hZ0 : 0 < Z) (hZB : Z ≤ Bs)
    (hlogN : 1 + Real.log e.N ≤ Bs) (hm : (2 : ℝ) ^ m ≤ e.N) (hT : clockTime gr ng = T)
    (hF : ∀ s ∈ Set.Icc 0 T, e.energy s ≤ K ^ 2) (hTK : T * K ^ 2 ≤ Bs) (hu₁ : 0 ≤ u₁)
    (hh0 : 0 ≤ Real.log Bs)
    (hwin : (a : ℝ) + 2 * Real.log Bs ^ 3 + clockTime gr jt / 16 + u₁ + Z ≤
      m - Real.log Bs ^ 3) :
    (moveStep e hν gr 𝒜 jt m Bs D Z
      (moveCurve a (Real.log Bs) (1 / 16) u₁ (clockTime gr jt)) g).Ambient := by
  have ht := si_time_nonneg gr jt
  refine ⟨hD1, hDB, hZ0, hZB, hlogN, hm, ?_, ?_⟩
  · exact (os_energy e hν gr hmass hτ0 hτ1 𝒜 hjt m Bs D Z _ g hT hF (sq_nonneg K)).trans hTK
  · intro s z hz0 hzZ
    have hzZ' : z ≤ Z := hzZ
    change Real.log Bs ^ 3 ≤ moveCurve a (Real.log Bs) (1 / 16) u₁ (clockTime gr jt) s + z ∧
      moveCurve a (Real.log Bs) (1 / 16) u₁ (clockTime gr jt) s + z ≤ (m : ℝ) - Real.log Bs ^ 3
    unfold moveCurve
    have h1 : 0 ≤ min (max s 0) (clockTime gr jt) := le_min (le_max_right s 0) ht
    have h2 : min (max s 0) (clockTime gr jt) ≤ clockTime gr jt := min_le_right _ _
    have h3 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
    have h4 : 0 ≤ Real.log Bs ^ 3 := pow_nonneg hh0 3
    constructor <;> linarith

/-- The crowding algebra of §45.2.6: `D⟨𝒵⟩ ≤ (C_V/(cU) + 𝓑^{−4}) 𝓕` with `C_V = 2C_th`,
`c = 1/(4C_ν)`. -/
private theorem os_Zalg {Zv Zs gBv gZv Dt Ce Cmin FF Cth Cν U D Z ρ Bs : ℝ} (hZ1 : Zv ≤ Zs)
    (hZ2 : Zs ≤ Cth * gBv + Cth * gZv + Bs ^ (-10 : ℝ) + Bs ^ (-12 : ℝ)) (hB : gBv ≤ 2 * Dt)
    (hZ : gZv ≤ Ce) (hCe : 0 ≤ Ce) (hsel : Dt + Ce ≤ 2 * Cmin)
    (hFF1 : Z * Cmin / (2 * Cν) ≤ FF) (hFF2 : 1 / (4 * Cν) * Z * ρ ≤ FF) (hZD : Z = U * D)
    (hD : 0 < D) (hU : 0 < U) (hCν : 0 < Cν) (hCth : 0 < Cth) (hρ : Bs ^ (-2 : ℝ) ≤ ρ)
    (hBs : 1 < Bs) (hBU : 8 * Cν / U ≤ Bs) :
    D * Zv ≤ (2 * Cth / (1 / (4 * Cν) * U) + Bs ^ (-4 : ℝ)) * FF := by
  set l := Real.log Bs
  have hl : 0 < l := Real.log_pos hBs
  have hBe : Bs = Real.exp l := (Real.exp_log (by linarith)).symm
  have hr : ∀ r : ℝ, Bs ^ r = Real.exp (l * r) := fun r => by rw [hBe, os_rpow]
  rw [hr, hr] at hZ2
  rw [hr] at hρ ⊢
  have hZ0 : 0 < Z := by rw [hZD]; positivity
  -- the main term
  have hZv : Zv ≤ 4 * Cth * Cmin + Real.exp (l * -10) + Real.exp (l * -12) := by
    have h1 : Cth * gBv ≤ Cth * (2 * Dt) := mul_le_mul_of_nonneg_left hB hCth.le
    have h2 : Cth * gZv ≤ Cth * Ce := mul_le_mul_of_nonneg_left hZ hCth.le
    have h3 : Cth * (2 * Dt) + Cth * Ce ≤ 2 * Cth * (Dt + Ce) := by nlinarith
    have h4 : 2 * Cth * (Dt + Ce) ≤ 2 * Cth * (2 * Cmin) :=
      mul_le_mul_of_nonneg_left hsel (by positivity)
    linarith
  have hCmin : Cmin ≤ 2 * Cν * FF / Z := by
    rw [le_div_iff₀ hZ0]
    rw [div_le_iff₀ (by positivity)] at hFF1
    linarith
  have hmain : D * (4 * Cth * Cmin) ≤ 2 * Cth / (1 / (4 * Cν) * U) * FF := by
    have e1 : 2 * Cth / (1 / (4 * Cν) * U) * FF = D * (4 * Cth * (2 * Cν * FF / Z)) := by
      rw [hZD]; field_simp
    rw [e1]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hCmin (by positivity)) hD.le
  -- the error term
  have herr : D * (Real.exp (l * -10) + Real.exp (l * -12)) ≤ Real.exp (l * -4) * FF := by
    have e12 : Real.exp (l * -12) ≤ Real.exp (l * -10) := Real.exp_le_exp.2 (by nlinarith)
    have hFF3 : 1 / (4 * Cν) * Z * Real.exp (l * -2) ≤ FF :=
      le_trans (mul_le_mul_of_nonneg_left hρ (by positivity)) hFF2
    have hB4 : 8 * Cν / U ≤ Real.exp (l * 4) := by
      have : Bs ≤ Real.exp (l * 4) := by rw [hBe]; exact Real.exp_le_exp.2 (by nlinarith)
      linarith
    have hk : 2 * Real.exp (l * -10) ≤ 1 / (4 * Cν) * U * Real.exp (l * -6) := by
      have e1 : Real.exp (l * -10) * Real.exp (l * 4) = Real.exp (l * -6) := by
        rw [← Real.exp_add]; ring_nf
      have h8 : 8 * Cν ≤ U * Real.exp (l * 4) := by
        rw [div_le_iff₀ hU] at hB4; linarith
      have h9 := mul_le_mul_of_nonneg_left h8 (Real.exp_pos (l * -10)).le
      have e2 : 1 / (4 * Cν) * U * Real.exp (l * -6) =
          (U * (Real.exp (l * -10) * Real.exp (l * 4))) / (4 * Cν) := by
        rw [e1]; field_simp
      rw [e2, le_div_iff₀ (by positivity)]
      nlinarith [Real.exp_pos (l * -10)]
    have e3 : Real.exp (l * -4) * (1 / (4 * Cν) * Z * Real.exp (l * -2)) =
        D * (1 / (4 * Cν) * U * Real.exp (l * -6)) := by
      rw [hZD]
      have : Real.exp (l * -4) * Real.exp (l * -2) = Real.exp (l * -6) := by
        rw [← Real.exp_add]; ring_nf
      rw [← this]; ring
    have h10 := mul_le_mul_of_nonneg_left hFF3 (Real.exp_pos (l * -4)).le
    rw [e3] at h10
    have h11 : D * (Real.exp (l * -10) + Real.exp (l * -12)) ≤
        D * (1 / (4 * Cν) * U * Real.exp (l * -6)) :=
      mul_le_mul_of_nonneg_left (by linarith) hD.le
    linarith
  have h12 := mul_le_mul_of_nonneg_left hZv hD.le
  have e4 : D * (4 * Cth * Cmin + Real.exp (l * -10) + Real.exp (l * -12)) =
      D * (4 * Cth * Cmin) + D * (Real.exp (l * -10) + Real.exp (l * -12)) := by ring
  rw [e4] at h12
  rw [add_mul]
  linarith

/-- `testZ ≥ 0`. -/
private theorem os_Z_nonneg {N : ℕ} [NeZero N] (S : Matrix (Site N) (Site N) ℂ)
    (s : Finset (Site N)) (n : ℕ) (x : ℝ × ℝ) : 0 ≤ testZ (scatW S) s n x :=
  is_se_convPrev_nonneg N (fun y => Finset.sum_nonneg fun i _ => (is_rowZ_nonneg_le _ y i).1) n x

/-- From (42.20) with `p_𝒜 ≤ 2ρ/H` and the small terms at most `𝓑^{−2} ≤ ρ`:
`C(0) ≤ (2C Cbox + 1)(1 + K/H) ρ` (§45.2.6). -/
private theorem os_C0 {C0 X CI Cbox K H pA ρ δb ε T F Bs G₀ A : ℝ} {m : ℕ}
    (hBe : Bs = Real.exp (Real.log Bs)) (hh2 : 2 ≤ Real.log Bs) (hK1 : 1 ≤ K)
    (hhK : Real.log Bs ≤ K) (hG : 3 ≤ G₀) (hCI : 0 < CI) (hCbox : 0 < Cbox) (hH : 0 < H)
    (hA1 : 1 ≤ A) (hA : 8 * CI * (1 + G₀) ≤ A) (hA5 : A * K ^ 5 ≤ Bs)
    (hA6 : A * K ^ 5 * Bs ^ 2 ≤ Real.exp K) (hε0 : 0 ≤ ε) (hε : ε ≤ Bs ^ (-100 : ℝ))
    (hKT : K ≤ T) (hTK : T ≤ K ^ 2) (hF : F ≤ K ^ 2) (hδ : δb ≤ Bs ^ (-10 : ℝ))
    (hρ : Bs ^ (-2 : ℝ) ≤ ρ) (hpA : pA ≤ 2 / H * ρ) (hC0 : C0 ≤ X)
    (hIS : X ≤ CI * Cbox * K * pA + CI * δb + CI * (ε + Real.exp (-T)) * T * F +
      CI * (2 ^ m / (Bs ^ G₀ * 2 ^ m)) *
        Real.sqrt ((1 + Real.log (Bs ^ G₀ * 2 ^ m / 2 ^ m)) * T * F) + Bs ^ (-12 : ℝ)) :
    C0 ≤ (2 * CI * Cbox + 1) * (1 + K / H) * ρ := by
  set h := Real.log Bs
  have hBs0 : 0 < Bs := by rw [hBe]; exact Real.exp_pos _
  have hr : ∀ r : ℝ, Bs ^ r = Real.exp (h * r) := fun r => by rw [hBe, os_rpow]
  have h2m : (0 : ℝ) < 2 ^ m := by positivity
  have e1 : (2 : ℝ) ^ m / (Bs ^ G₀ * 2 ^ m) = Real.exp (h * -G₀) := by
    rw [← hr, Real.rpow_neg hBs0.le]
    field_simp
  have e2 : Real.log (Bs ^ G₀ * 2 ^ m / 2 ^ m) = G₀ * h := by
    rw [mul_div_assoc, div_self h2m.ne', mul_one, Real.log_rpow hBs0]
  rw [e1, e2, hr] at hIS
  have hsmall := os_is_small (A := A) (δb := δb) hh2 hK1 hhK hG hCI hA1 hA
    (by rw [← hBe]; exact hA5)
    (by rw [← hBe]; exact hA6) hε0 (by rw [← hr]; exact hε) hKT hTK hF (by rw [← hr]; exact hδ)
  have hρ' : Real.exp (h * -2) ≤ ρ := by rw [← hr]; exact hρ
  have hρ0 : 0 ≤ ρ := le_trans (Real.exp_pos _).le hρ'
  have h1 : CI * Cbox * K * pA ≤ CI * Cbox * K * (2 / H * ρ) :=
    mul_le_mul_of_nonneg_left hpA (by positivity)
  have h2 : CI * Cbox * K * (2 / H * ρ) + ρ ≤ (2 * CI * Cbox + 1) * (1 + K / H) * ρ := by
    have e3 : (2 * CI * Cbox + 1) * (1 + K / H) * ρ =
        CI * Cbox * K * (2 / H * ρ) + ρ + (2 * CI * Cbox * ρ + K / H * ρ) := by
      field_simp; ring
    rw [e3]
    have : 0 ≤ 2 * CI * Cbox * ρ + K / H * ρ := by
      have : 0 ≤ K / H := div_nonneg (by linarith) hH.le
      positivity
    linarith
  linarith

/-- `2(𝓑^{−8} + 𝓑^{−12}) ≤ 𝓑^{−2}` for `log 𝓑 ≥ 7`. -/
private theorem os_small2 {Bs h : ℝ} (hBe : Bs = Real.exp h) (hh : 7 ≤ h) :
    2 * (Bs ^ (-8 : ℝ) + Bs ^ (-12 : ℝ)) ≤ Bs ^ (-2 : ℝ) := by
  rw [hBe, os_rpow, os_rpow, os_rpow]
  have h1 : Real.exp (h * -12) ≤ Real.exp (h * -8) := Real.exp_le_exp.2 (by linarith)
  have h2 : Real.exp (h * -2) = Real.exp (6 * h) * Real.exp (h * -8) := by
    rw [← Real.exp_add]; ring_nf
  have h3 : 4 ≤ Real.exp (6 * h) := by linarith [Real.add_one_le_exp (6 * h)]
  have h4 := mul_le_mul_of_nonneg_right h3 (Real.exp_pos (h * -8)).le
  linarith

end OsEB

set_option maxHeartbeats 1000000 in
-- the proof elaborates the node integrals of §45.2.6 in one context
/-- The statement of `offset_select`. -/
private theorem os_main {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) :
    ∃ G₀₀ : ℝ, 500 ≤ G₀₀ ∧ ∃ c₀ c CV : ℝ, 0 < c₀ ∧ 0 < c ∧ 0 < CV ∧
    ∀ G₀ : ℝ, G₀₀ ≤ G₀ → ∀ Cbox : ℝ, 0 < Cbox → ∃ Cw₀ : ℝ, 0 < Cw₀ ∧ ∀ Cw : ℝ, Cw₀ ≤ Cw →
    ∀ Cpad U Hfin : ℝ, 0 < Cpad → 0 < U → 0 < Hfin → ∃ K₀ : ℝ, ∀ K : ℝ, K₀ ≤ K →
    ∀ (e : Experiment), e.χ = χ → 0 < e.M → e.law Set.univ ≤ 1 →
    ∀ T κc q ε : ℝ, K ≤ T → T ≤ K ^ 2 → 0 < q → 0 < e.τ → e.τ ≤ Real.exp (-(2 * T)) →
      1 + Real.log e.N ≤ K ^ 2 → 0 ≤ ε → ε ≤ boxScale K ^ (-100 : ℝ) →
      (∀ ncp, 0 < ncp → IncidentHyp (e.withNcp ncp) κc q ε T ∧
        (e.withNcp ncp).fsup T ≤ K ^ 2) →
      ((e.N : ℝ) ^ 2)⁻¹ * ∫ w, fourthEnergy (e.initial w) ∂e.law ≤ Real.exp K →
      ((e.N : ℝ) ^ 2)⁻¹ * ∑ z : Site e.N, ∫ w, max (boxAvg e.N ⌈Real.exp K⌉₊
        (siteEnergy (e.initial w)) z - Cbox * K) 0 ∂e.law ≤ boxScale K ^ (-10 : ℝ) →
    ∀ a : ℕ, startIndex K ≤ a → ∀ H : ℝ, Hfin ≤ H → H ≤ 2 * Cpad * K →
    ∀ m : ℕ, boxScale K ^ G₀ * 2 ^ m ≤ e.N →
    ∃ n₀ : ℕ, ∀ ncp, n₀ ≤ ncp →
      let e' := e.withNcp ncp
      let Bs := boxScale K
      let h := Real.log Bs
      let D := Real.sqrt (K * H)
      let Z := U * D
      let W := Cw * U * D * (1 + max 0 (Real.log (K / H)))
      let g := stageG e.N (Bs ^ G₀ * 2 ^ m)
      ∃ hν : IsProbabilityMeasure e'.shift, ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ (ng : ℕ) (gr : GridNodes ng),
      GridFits gr h₀ T → ∀ jt : ℕ, jt ≤ ng →
      ((a + stageWidth Cw U K H : ℕ) : ℝ) + clockTime gr jt / 16 ≤ m →
      let 𝒜 := fun y : ℝ × ℝ => {ω : e'.GridΩ ng | H / 2 < e'.retainA gr Bs G₀ m ω jt y}
      let ρ := e'.cAvg hν gr 𝒜 fun y ω => e'.retainA gr Bs G₀ m ω jt y
      Bs ^ (-2 : ℝ) ≤ ρ →
      ∃ u₀ : ℝ, 0 ≤ u₀ ∧ u₀ ≤ W - 2 * Z ∧
        let X := moveStep e' hν gr 𝒜 jt m Bs D Z
          (moveCurve a h (1 / 16) (u₀ + Z) (clockTime gr jt)) g
        X.Admissible ∧ X.Ambient ∧
        (Bs ^ (-4 : ℝ) ≤ X.FF ∧ c₀ * X.FF ≤ X.brk fun q z =>
          fsBroadMass (X.S q.1) (X.G q.2) X.beta (X.b₀ q.1.2 + z) c₀) ∧
        c * Z * ρ ≤ X.FF ∧ X.D * X.Zavg ≤ (CV / (c * U) + Bs ^ (-4 : ℝ)) * X.FF := by
  obtain ⟨cs, Cν, hcs, hCν, hME⟩ := moving_energy hχ
  obtain ⟨CI, hCI, hIS⟩ := initial_selected hχ 64 (by norm_num)
  obtain ⟨Cth, hCth, hMT⟩ := moving_threshold hχ 2 (by norm_num)
  obtain ⟨C₂₀, C₄₀, hMT2⟩ := hMT 1 102 10 64 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  refine ⟨max 500 C₂₀, le_max_left _ _, min cs (1 / Cν), 1 / (4 * Cν), 2 * Cth,
    lt_min hcs (by positivity), by positivity, by positivity, ?_⟩
  intro G₀ hG₀ Cbox hCbox
  refine ⟨8 * (2 * CI * Cbox + 1 + 1), by positivity, ?_⟩
  intro Cw hCw Cpad U Hfin hCpad hU hHfin
  have hG500 : 500 ≤ G₀ := (le_max_left _ _).trans hG₀
  obtain ⟨K₁, hK₁⟩ := hME G₀ hG500
  obtain ⟨K₂, hK₂⟩ := hMT2 G₀ C₄₀ ((le_max_right _ _).trans hG₀) le_rfl
  set A : ℝ := 83 + |C₄₀| + 8 * CI * (1 + G₀) + 2 * Cpad + 2 * Cpad * U ^ 2 + 1 / Hfin +
    8 * Cν / U with hA
  have hAa : 0 ≤ |C₄₀| := abs_nonneg _
  have hAb : 0 ≤ 8 * CI * (1 + G₀) := by positivity
  have hAc : 0 ≤ 2 * Cpad * U ^ 2 := by positivity
  have hAd : 0 ≤ 1 / Hfin := by positivity
  have hAe : 0 ≤ 8 * Cν / U := by positivity
  have hAf : 0 ≤ 2 * Cpad := by positivity
  set cA : ℝ := min (U * Real.sqrt Hfin) (U * Real.sqrt Hfin / (4 * Cν)) with hcA
  have hcA0 : 0 < cA := lt_min (by positivity) (by positivity)
  obtain ⟨K₃, hK₃⟩ := os_asym A cA (by linarith) hcA0
  refine ⟨max (max K₁ K₂) K₃, ?_⟩
  intro K hK e heχ hM hmass T κc q ε hKT hTK hq hτ0 hτT hNK hε0 hεB hinc hfour hbox a ha H hH1
    hH2 m hmN
  obtain ⟨hK3, hAh, hAK, hhK, hA5, hA6, hA7⟩ := hK₃ K ((le_max_right _ _).trans hK)
  have hK1' : K₁ ≤ K := ((le_max_left _ _).trans (le_max_left _ _)).trans hK
  have hK2' : K₂ ≤ K := ((le_max_right _ _).trans (le_max_left _ _)).trans hK
  set Bs := boxScale K with hBsdef
  set h := Real.log Bs with hhdef
  have hBe : Bs = Real.exp h := (Real.exp_log (Real.exp_pos _)).symm
  have hBs0 : 0 < Bs := Real.exp_pos _
  have hh7 : 7 ≤ h := by linarith
  have hh0 : 0 ≤ h := by linarith
  have hBs1 : 1 < Bs := by rw [hBe]; exact Real.one_lt_exp_iff.2 (by linarith)
  have hBs2 : 2 ≤ Bs := by
    rw [hBe]; linarith [Real.add_one_le_exp h]
  have hK0 : 0 < K := by linarith
  have hT2 : 2 < T := by linarith
  have hτ1 : e.τ < 1 := by
    have : Real.exp (-(2 * T)) < 1 := Real.exp_lt_one_iff.2 (by linarith)
    linarith
  have hK5 : 1 ≤ K ^ 5 := one_le_pow₀ (by linarith)
  have hA1 : 1 ≤ A := by linarith
  have hAK5' : A ≤ A * K ^ 5 := le_mul_of_one_le_right (by linarith) hK5
  have hAK5 : A ≤ Bs := hAK5'.trans hA5
  have hK2B : K ^ 2 ≤ Bs := by
    have h1 : K ^ 2 ≤ K ^ 5 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have h2 : K ^ 5 ≤ A * K ^ 5 := le_mul_of_one_le_left (by positivity) hA1
    linarith
  have hrp : ∀ r : ℝ, Bs ^ r = Real.exp (h * r) := fun r => by rw [hBe, os_rpow]
  by_cases ham : a ≤ m
  swap
  · refine ⟨0, fun ncp _ => ?_⟩
    intro e' Bs' h' D Z W g'
    have hν : IsProbabilityMeasure e'.shift := Experiment.shift_isProb e' (heχ ▸ hχ)
    refine ⟨hν, 1, one_pos, fun ng gr _ jt _ hwin => ?_⟩
    exfalso
    have ht := si_time_nonneg gr jt
    push_cast at hwin
    have : (a : ℝ) ≤ m := by
      have h1 : (0 : ℝ) ≤ stageWidth Cw U K H := Nat.cast_nonneg _
      linarith
    exact ham (by exact_mod_cast this)
  have hBG : 1 ≤ Bs ^ G₀ := Real.one_le_rpow hBs1.le (by linarith)
  have h2m0 : (0 : ℝ) < 2 ^ m := by positivity
  set L : ℝ := Bs ^ G₀ * 2 ^ m with hLdef
  have hL0 : 0 < L := by positivity
  have hmL : (2 : ℝ) ^ m ≤ L := le_mul_of_one_le_left h2m0.le hBG
  have hm2N : (2 : ℝ) ^ m ≤ e.N := hmL.trans hmN
  have hgd : TorusDensity e.N 64 L (stageG e.N L) := stageG_density e.N hL0 hmN
  have hl2 := Real.log_two_gt_d9
  have h3K : 3 * K ≤ (a : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast ha)
  have ham' : (a : ℝ) ≤ m := by exact_mod_cast ham
  have hexpK : Real.exp K ≤ (2 : ℝ) ^ m := by
    have e1 : (2 : ℝ) ^ m = Real.exp (m * Real.log 2) := by
      rw [Real.exp_natCast_mul, Real.exp_log (by norm_num)]
    rw [e1]
    exact Real.exp_le_exp.2 (by nlinarith)
  have hl₀0 : 0 < ⌈Real.exp K⌉₊ := Nat.ceil_pos.2 (Real.exp_pos K)
  have hl₀m : ((⌈Real.exp K⌉₊ : ℕ) : ℝ) ≤ 2 ^ m := by
    have : ⌈Real.exp K⌉₊ ≤ 2 ^ m := Nat.ceil_le.2 (by push_cast; exact hexpK)
    exact_mod_cast this
  have hη : (0 : ℝ) < Bs ^ (-12 : ℝ) := Real.rpow_pos_of_pos hBs0 _
  have hlog8 : Real.log 8 ≤ T := by
    have : Real.log 8 = 3 * Real.log 2 := by
      rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num
    have := Real.log_two_lt_d9
    linarith
  have hTB : T ≤ Bs ^ (1 : ℝ) := by rw [Real.rpow_one]; linarith
  have hlogNB : Real.log e.N ≤ Bs ^ (1 : ℝ) := by rw [Real.rpow_one]; linarith
  have hεh : ε ≤ Real.exp (h * -100) := by rw [← hrp]; exact hεB
  have hincMT : ∀ ncp, 0 < ncp → IncidentHyp (e.withNcp ncp) κc q ε T ∧
      (e.withNcp ncp).fsup T ≤ Bs ^ (1 : ℝ) ∧
      ε * (1 + T) * (e.withNcp ncp).fsup T ≤ Bs ^ (-(10 + 3) : ℝ) := by
    intro ncp hncp
    obtain ⟨hI, hF⟩ := hinc ncp hncp
    refine ⟨hI, by rw [Real.rpow_one]; linarith, ?_⟩
    rw [hrp]
    have h1 : ε * (1 + T) * (e.withNcp ncp).fsup T ≤ ε * (1 + T) * K ^ 2 :=
      mul_le_mul_of_nonneg_left hF (by positivity)
    have h2 : ε * (1 + T) * K ^ 2 ≤ Real.exp (h * -100) * (2 * K ^ 4) := by
      have hK2 : 1 ≤ K ^ 2 := one_le_pow₀ (by linarith)
      have h3 : (1 + T) * K ^ 2 ≤ 2 * K ^ 4 := by
        have h9 : 1 + T ≤ 2 * K ^ 2 := by linarith
        calc (1 + T) * K ^ 2 ≤ 2 * K ^ 2 * K ^ 2 := mul_le_mul_of_nonneg_right h9 (sq_nonneg K)
          _ = 2 * K ^ 4 := by ring
      calc ε * (1 + T) * K ^ 2 = ε * ((1 + T) * K ^ 2) := by ring
        _ ≤ Real.exp (h * -100) * (2 * K ^ 4) :=
          mul_le_mul hεh h3 (by positivity) (Real.exp_pos _).le
    have h4 : 2 * K ^ 4 ≤ Real.exp h := by
      have h5 : K ^ 4 ≤ K ^ 5 := pow_le_pow_right₀ (by linarith) (by norm_num)
      have h6 : 2 * K ^ 5 ≤ A * K ^ 5 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      have : A * K ^ 5 ≤ Real.exp h := by rw [← hBe]; exact hA5
      linarith
    have h7 : Real.exp (h * -100) * Real.exp h ≤ Real.exp (h * -(10 + 3)) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
    have h8 := mul_le_mul_of_nonneg_left h4 (Real.exp_pos (h * -100)).le
    linarith
  obtain ⟨n₁, hn₁⟩ := hK₁ K hK1' e heχ hM hmass T κc q ε hKT hTK hq hτ0 hτT hNK hε0 hεB hinc
    hfour a m ha ham hmN (Bs ^ (-12 : ℝ)) hη
  obtain ⟨n₂, hn₂⟩ := hIS e heχ hM hmass T κc q ε hT2 hq hτ0 hτT (fun ncp hn => (hinc ncp hn).1)
    m L hmL hmN (stageG e.N L) hgd ⌈Real.exp K⌉₊ hl₀0 hl₀m Cbox K hCbox hK0 (Bs ^ (-12 : ℝ)) hη
  obtain ⟨n₃, hn₃⟩ := hK₂ K hK2' e heχ hM hmass T κc q ε hT2 hlog8 hq hτ0 hτT hTB hlogNB hincMT
    m hm2N L le_rfl hmN (stageG e.N L) hgd (Bs ^ (-12 : ℝ)) hη
  refine ⟨max (max (max n₁ n₂) n₃) 1, fun ncp hncp => ?_⟩
  have hncp1 : n₁ ≤ ncp :=
    ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))).trans hncp
  have hncp2 : n₂ ≤ ncp :=
    ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _))).trans hncp
  have hncp3 : n₃ ≤ ncp := ((le_max_right _ _).trans (le_max_left _ _)).trans hncp
  have hncp0 : 0 < ncp := lt_of_lt_of_le one_pos ((le_max_right _ _).trans hncp)
  intro e' Bs' h' D Z W g'
  obtain ⟨hν, h₁, hh₁, H1⟩ := hn₁ ncp hncp1
  obtain ⟨hν₂, h₂, hh₂, H2⟩ := hn₂ ncp hncp2
  obtain ⟨hν₃, h₃, hh₃, H3⟩ := hn₃ ncp hncp3
  refine ⟨hν, min (min h₁ h₂) h₃, lt_min (lt_min hh₁ hh₂) hh₃, ?_⟩
  intro ng gr hfit jt hjt hwin 𝒜 ρ hρ
  have hH0 : 0 < H := lt_of_lt_of_le hHfin hH1
  have hfit1 : GridFits gr h₁ T := gridFits_mono hfit ((min_le_left _ _).trans (min_le_left _ _))
  have hfit2 : GridFits gr h₂ T := gridFits_mono hfit ((min_le_left _ _).trans (min_le_right _ _))
  have hfit3 : GridFits gr h₃ T := gridFits_mono hfit (min_le_right _ _)
  have ht := si_time_nonneg gr jt
  have hτ0' : 0 ≤ e'.τ := hτ0.le
  have hτ1' : e'.τ ≤ 1 := hτ1.le
  have hm' : (2 : ℝ) ^ m ≤ e'.N := hm2N
  have h𝒜 : MeasurableSet {p : (ℝ × ℝ) × e'.GridΩ ng | p.2 ∈ 𝒜 p.1} :=
    measurableSet_lt measurable_const (Experiment.retainA_measurable e' gr Bs G₀ m jt)
  have hh3 : 0 ≤ h ^ 3 := pow_nonneg hh0 3
  -- the window
  have hhK4 : h = Real.log K ^ 4 := by rw [hhdef, hBsdef, boxScale, Real.log_exp]
  have hSW : 5 * h ^ 3 + W ≤ (stageWidth Cw U K H : ℝ) := by
    rw [hhK4]
    exact Nat.le_ceil (5 * (Real.log K ^ 4) ^ 3 +
      Cw * U * Real.sqrt (K * H) * (1 + max 0 (Real.log (K / H))))
  have hwin5 : (a : ℝ) + 5 * h ^ 3 + W + clockTime gr jt / 16 ≤ m := by
    have := hwin
    push_cast at this
    linarith
  -- `D`, `Z`
  have hKH1 : 1 ≤ K * H := by
    have h1 : 1 / Hfin ≤ K := by linarith
    have h2 := mul_le_mul h1 hH1 hHfin.le hK0.le
    rwa [one_div, inv_mul_cancel₀ hHfin.ne'] at h2
  have hD1 : 1 ≤ D := by
    change 1 ≤ Real.sqrt (K * H); rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hKH1
  have hD0 : 0 < D := by linarith
  have hZ0 : 0 < Z := mul_pos hU hD0
  have hK25 : K ^ 2 ≤ K ^ 5 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hBsq : Bs ≤ Bs ^ 2 := le_self_pow₀ hBs1.le two_ne_zero
  have hKH : K * H ≤ 2 * Cpad * K ^ 2 := by
    have h1 : K * H ≤ K * (2 * Cpad * K) := mul_le_mul_of_nonneg_left hH2 hK0.le
    have e1 : K * (2 * Cpad * K) = 2 * Cpad * K ^ 2 := by ring
    linarith
  have hA5' : A * K ^ 2 ≤ Bs := by
    have := mul_le_mul_of_nonneg_left hK25 (by linarith : (0 : ℝ) ≤ A)
    linarith
  have hKHB : K * H ≤ Bs := by
    have h1 : 2 * Cpad * K ^ 2 ≤ A * K ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg K)
    linarith
  have hDB : D ≤ Bs := Real.sqrt_le_iff.2 ⟨hBs0.le, by linarith⟩
  have hZB : Z ≤ Bs := by
    have hZ2 : Z ^ 2 = U ^ 2 * (K * H) := by
      change (U * Real.sqrt (K * H)) ^ 2 = _
      rw [mul_pow, Real.sq_sqrt (by linarith)]
    have h1 : U ^ 2 * (K * H) ≤ U ^ 2 * (2 * Cpad * K ^ 2) :=
      mul_le_mul_of_nonneg_left hKH (sq_nonneg U)
    have h2 : 2 * Cpad * U ^ 2 * K ^ 2 ≤ A * K ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg K)
    have e1 : U ^ 2 * (2 * Cpad * K ^ 2) = 2 * Cpad * U ^ 2 * K ^ 2 := by ring
    exact (pow_le_pow_iff_left₀ hZ0.le hBs0.le two_ne_zero).1 (by linarith)
  have hsK : Real.sqrt K * Real.sqrt Hfin ≤ D := by
    rw [← Real.sqrt_mul hK0.le]
    exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hH1 hK0.le)
  have hsK0 : 0 ≤ Real.sqrt K := Real.sqrt_nonneg _
  have hZc : cA * Real.sqrt K ≤ Z := by
    have h1 : cA ≤ U * Real.sqrt Hfin := min_le_left _ _
    calc cA * Real.sqrt K ≤ U * Real.sqrt Hfin * Real.sqrt K :=
          mul_le_mul_of_nonneg_right h1 hsK0
      _ = U * (Real.sqrt K * Real.sqrt Hfin) := by ring
      _ ≤ U * D := mul_le_mul_of_nonneg_left hsK hU.le
  have hZc' : cA * Real.sqrt K ≤ Z / (4 * Cν) := by
    have h1 : cA ≤ U * Real.sqrt Hfin / (4 * Cν) := min_le_right _ _
    calc cA * Real.sqrt K ≤ U * Real.sqrt Hfin / (4 * Cν) * Real.sqrt K :=
          mul_le_mul_of_nonneg_right h1 hsK0
      _ = U * (Real.sqrt K * Real.sqrt Hfin) / (4 * Cν) := by ring
      _ ≤ U * D / (4 * Cν) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsK hU.le) (by positivity)
  have hAh0 : 0 ≤ A * h ^ 2 := by positivity
  have hZA : A * h ^ 2 + A ≤ Z := hA7.trans hZc
  have hZA' : A * h ^ 2 + A ≤ Z / (4 * Cν) := hA7.trans hZc'
  have hρ' : Bs ^ (-2 : ℝ) ≤ ρ := hρ
  have hρ0 : 0 < ρ := lt_of_lt_of_le (Real.rpow_pos_of_pos hBs0 _) hρ'
  -- `ρ ≤ C(u)` on `[0, W]`
  have hlowall : ∀ u, u ≤ W → ρ ≤ moveC e' hν gr 𝒜 jt m a Bs (stageG e.N L) u :=
    fun u huW => os_low e' hν gr hmass hτ0' hτ1' 𝒜 h𝒜 hBs1 hh7 hm' hgd hwin5 huW
  -- `C(0) ≤ C'(1 + K/H) ρ`
  have hC0 : moveC e' hν gr 𝒜 jt m a Bs (stageG e.N L) 0 ≤
      (2 * CI * Cbox + 1) * (1 + K / H) * ρ := by
    have hU' := os_C_upper e' hν gr 𝒜 hmass hτ0' hτ1' h𝒜 hBs1 hgd hm' jt a 0
    have hI := H2 ng gr hfit2 𝒜 h𝒜 jt hjt
    have hpA := os_pA_le e' hν gr hmass hτ0' hτ1' (G₀ := G₀) hBs0 hm' jt hH0
    exact os_C0 hBe (by linarith) (by linarith) hhK (by linarith) hCI hCbox hH0 hA1
      (by linarith) hA5 hA6 hε0 hεB hKT hTK (hinc ncp hncp0).2 hbox hρ' hpA hU' hI
  -- the doubling selection
  have hCw0 : 0 ≤ Cw := le_trans (by positivity) hCw
  have hx0 : 0 ≤ max 0 (Real.log (K / H)) := le_max_left _ _
  have hrx : K / H ≤ Real.exp (max 0 (Real.log (K / H))) := by
    calc K / H = Real.exp (Real.log (K / H)) := (Real.exp_log (by positivity)).symm
      _ ≤ Real.exp (max 0 (Real.log (K / H))) := Real.exp_le_exp.2 (le_max_right _ _)
  have hn := os_two_pow (C' := 2 * CI * Cbox + 1) (by positivity) hCw hx0 hrx
  have hAn := mul_lt_mul_of_pos_right hn hρ0
  have hnW : 2 * Z * (⌊Cw * (1 + max 0 (Real.log (K / H))) / 2⌋₊ : ℕ) ≤ W := by
    have h1 : ((⌊Cw * (1 + max 0 (Real.log (K / H))) / 2⌋₊ : ℕ) : ℝ) ≤
        Cw * (1 + max 0 (Real.log (K / H))) / 2 :=
      Nat.floor_le (div_nonneg (mul_nonneg hCw0 (by linarith)) (by norm_num))
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * Z)
    have e1 : 2 * Z * (Cw * (1 + max 0 (Real.log (K / H))) / 2) = W := by
      change 2 * (U * D) * (Cw * (1 + max 0 (Real.log (K / H))) / 2) =
        Cw * U * D * (1 + max 0 (Real.log (K / H)))
      ring
    linarith
  have hlow0 := hlowall _ hnW
  obtain ⟨i, hin, hsel⟩ := os_sel (C := moveC e' hν gr 𝒜 jt m a Bs (stageG e.N L)) (d := 2 * Z)
    _ hlow0 hC0 hAn
  set u₀ : ℝ := 2 * Z * i with hu₀def
  have hu0 : 0 ≤ u₀ := by positivity
  have hu02 : u₀ + 2 * Z ≤ W := by
    have h1 : (i : ℝ) + 1 ≤ (⌊Cw * (1 + max 0 (Real.log (K / H))) / 2⌋₊ : ℕ) := by
      exact_mod_cast hin
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * Z)
    have e1 : 2 * Z * ((i : ℝ) + 1) = u₀ + 2 * Z := by rw [hu₀def]; ring
    linarith
  -- `(45.23)` on `[u₀ + Z, u₀ + 2Z]`
  have hδ : 2 * (Bs ^ (-8 : ℝ) + Bs ^ (-12 : ℝ)) ≤
      moveC e' hν gr 𝒜 jt m a Bs (stageG e.N L) (u₀ + 2 * Z) :=
    le_trans (os_small2 hBe hh7) (hρ'.trans (hlowall _ hu02))
  have hME' : ∀ z ∈ Set.Icc 0 Z, moveC e' hν gr 𝒜 jt m a Bs (stageG e.N L) (u₀ + Z + z) +
      offsetSelect_en e' hν gr 𝒜 jt m a Bs (stageG e.N L) (u₀ + Z + z) ≤
        Cν * offsetSelect_br e' hν gr 𝒜 jt m a Bs (stageG e.N L) cs (u₀ + Z + z) +
          (Bs ^ (-8 : ℝ) + Bs ^ (-12 : ℝ)) := by
    intro z hz
    have hw : (a : ℝ) + 2 * h ^ 3 + (u₀ + Z + z) + clockTime gr jt / 16 ≤ m - 2 * h ^ 3 := by
      linarith [hz.2]
    have h1 : moveC e' hν gr 𝒜 jt m a Bs (stageG e.N L) (u₀ + Z + z) +
        offsetSelect_en e' hν gr 𝒜 jt m a Bs (stageG e.N L) (u₀ + Z + z) ≤
          Cν * offsetSelect_br e' hν gr 𝒜 jt m a Bs (stageG e.N L) cs (u₀ + Z + z) +
            Bs ^ (-8 : ℝ) + Bs ^ (-12 : ℝ) :=
      H1 ng gr hfit1 jt hjt 𝒜 h𝒜 (u₀ + Z + z) (by linarith [hz.1]) hw
    linarith
  obtain ⟨hFF1, hbrk⟩ := os_FFpart e' hν gr hmass hτ0' hτ1' 𝒜 h𝒜 hjt hm' a (D := D)
    (c₀ := min cs (1 / Cν)) hgd hBs1 (by linarith) hZ0.le hCν (min_le_left _ _)
    (min_le_right _ _) (by positivity) hδ hME'
  have hCminρ := hlowall (u₀ + 2 * Z) hu02
  have hFF2 : 1 / (4 * Cν) * Z * ρ ≤ Z * moveC e' hν gr 𝒜 jt m a Bs (stageG e.N L)
      (u₀ + 2 * Z) / (2 * Cν) := by
    have e1 : 1 / (4 * Cν) * Z * ρ = Z * ρ / (2 * Cν) / 2 := by field_simp; ring
    have h1 : Z * ρ / (2 * Cν) ≤ Z * moveC e' hν gr 𝒜 jt m a Bs (stageG e.N L)
        (u₀ + 2 * Z) / (2 * Cν) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hCminρ hZ0.le) (by positivity)
    have h2 : 0 ≤ Z * ρ / (2 * Cν) := by positivity
    linarith
  -- the moving threshold
  have hθ : (threshIdx C₄₀ K : ℝ) ≤ |C₄₀| * h ^ 2 + 1 := by
    have h1 : threshIdx C₄₀ K ≤ ⌈|C₄₀| * h ^ 2⌉₊ :=
      Nat.ceil_mono (mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _))
    have h2 := Nat.ceil_lt_add_one (by positivity : 0 ≤ |C₄₀| * h ^ 2)
    have h3 : (threshIdx C₄₀ K : ℝ) ≤ (⌈|C₄₀| * h ^ 2⌉₊ : ℕ) := by exact_mod_cast h1
    linarith
  have hsh : 40 * h ^ 2 + (threshIdx C₄₀ K : ℝ) + 35 * h ≤ Z := by
    have h1 : 35 * h ≤ 5 * h ^ 2 := by
      have h3 := mul_le_mul_of_nonneg_left hh7 (by linarith : (0 : ℝ) ≤ 5 * h)
      have e1 : 5 * h * h = 5 * h ^ 2 := by ring
      linarith
    have h2 : (45 + |C₄₀|) * h ^ 2 ≤ A * h ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg h)
    linarith
  set u₂ : ℝ := u₀ + Z - (40 * h ^ 2 + (threshIdx C₄₀ K : ℝ) + 35 * h) with hu₂def
  have hu₂ : u₀ ≤ u₂ := by linarith
  have hu₂le : u₂ ≤ u₀ + Z := by
    have h1 : (0 : ℝ) ≤ threshIdx C₄₀ K := Nat.cast_nonneg _
    have h2 := sq_nonneg h
    rw [hu₂def]; linarith
  have hcm : ∀ s, moveCurve a h (1 / 16) u₂ (clockTime gr jt) s ≤ m := fun s => by
    unfold moveCurve
    have : min (max s 0) (clockTime gr jt) ≤ clockTime gr jt := min_le_right _ _
    linarith
  have hc0 : ∀ s, 0 ≤ moveCurve a h (1 / 16) u₂ (clockTime gr jt) s := fun s => by
    unfold moveCurve
    have : 0 ≤ min (max s 0) (clockTime gr jt) := le_min (le_max_right s 0) ht
    have : (0 : ℝ) ≤ a := Nat.cast_nonneg a
    linarith
  have hmono : Monotone fun s => ⌊moveCurve a h (1 / 16) u₂ (clockTime gr jt) s⌋₊ :=
    fun v s hvs => Nat.floor_mono (by
      unfold moveCurve
      have := min_le_min (max_le_max hvs (le_refl (0 : ℝ))) (le_refl (clockTime gr jt))
      linarith)
  have hle : ∀ s, ⌊moveCurve a h (1 / 16) u₂ (clockTime gr jt) s⌋₊ ≤ m :=
    fun s => Nat.floor_le_of_le (hcm s)
  have hlip : ∀ v s : ℝ, 0 ≤ v → v ≤ s →
      ((⌊moveCurve a h (1 / 16) u₂ (clockTime gr jt) s⌋₊ : ℕ) : ℝ) -
        ⌊moveCurve a h (1 / 16) u₂ (clockTime gr jt) v⌋₊ ≤ 2 * (1 + s - v) :=
    fun v s _ hvs => os_lip a hh0 (by linarith) ht hvs
  have hbn : ∀ k, ((⌊moveCurve a h (1 / 16) u₂ (clockTime gr jt) (clockTime gr k)⌋₊ : ℕ) : ℝ) ≤
      moveCurve a h (1 / 16) (u₀ + Z) (clockTime gr jt) (clockTime gr k) -
        (40 * h ^ 2 + (threshIdx C₄₀ K : ℝ) + 35 * h) := fun k => by
    have h1 := Nat.floor_le (hc0 (clockTime gr k))
    have e1 : moveCurve a h (1 / 16) u₂ (clockTime gr jt) (clockTime gr k) =
        moveCurve a h (1 / 16) (u₀ + Z) (clockTime gr jt) (clockTime gr k) -
          (40 * h ^ 2 + (threshIdx C₄₀ K : ℝ) + 35 * h) := by
      unfold moveCurve; rw [hu₂def]; ring
    linarith
  have hZv := os_Zavg_le e' hν gr hmass hτ0' hτ1' 𝒜 h𝒜 hjt (m := m) Bs D Z
    (moveCurve a h (1 / 16) (u₀ + Z) (clockTime gr jt)) hgd
    (fun s => ⌊moveCurve a h (1 / 16) u₂ (clockTime gr jt) s⌋₊) (threshIdx C₄₀ K)
    (10 + 3 * 1 + 11) (Real.one_le_rpow hBs1.le (by norm_num))
    (fun k => os_hstr hBe hh0 (by norm_num) (hbn k))
  have hZs := H3 ng gr hfit3 jt hjt (fun s => ⌊moveCurve a h (1 / 16) u₂ (clockTime gr jt) s⌋₊)
    hmono hle hlip 𝒜 h𝒜
  obtain ⟨hgB, hgZ⟩ := os_thr_C e' hν gr hmass hτ0' hτ1' 𝒜 h𝒜 hBs2 hgd hm' jt a hu₂
  have hgZ0 := os_cInt_nonneg e' hν gr 𝒜 jt (H := fun k y ω => ∫ x in torusBox e'.N,
      stageG e.N L (y - x) * testZ (scatW (e'.nodeS ω k)) (Finset.univ.filter fun i =>
        Bs ^ (102 : ℝ) * (2 : ℝ) ^ (2 * ⌊moveCurve a h (1 / 16) u₂ (clockTime gr jt)
          (clockTime gr k)⌋₊) ≤ e'.physE (e'.nodeS ω k) i) m x)
    (fun k y ω => integral_nonneg fun x => mul_nonneg (hgd.nonneg _) (os_Z_nonneg _ _ _ x))
  have hZalg := os_Zalg hZv hZs hgB hgZ (hgZ0.trans hgZ) hsel hFF1 (hFF2.trans hFF1) rfl hD0 hU
    hCν hCth hρ' hBs1 (by linarith)
  -- conclusion
  refine ⟨u₀, hu0, by linarith, ?_⟩
  intro X
  have hb₀ : Measurable (moveCurve a h (1 / 16) (u₀ + Z) (clockTime gr jt)) := by
    unfold moveCurve; fun_prop
  refine ⟨os_admissible e' hν gr hmass hτ0' hτ1' 𝒜 h𝒜 jt m hBs0 D Z hb₀ hL0 hgd, ?_, ⟨?_, hbrk⟩,
    hFF2.trans hFF1, hZalg⟩
  · have hF : ∀ s ∈ Set.Icc 0 T, e'.energy s ≤ K ^ 2 := fun s hs =>
      (os_fsup e' hν hmass hτ0 hτ1 s hs).trans (hinc ncp hncp0).2
    have hTK' : T * K ^ 2 ≤ Bs := by
      have h1 : T * K ^ 2 ≤ K ^ 2 * K ^ 2 := mul_le_mul_of_nonneg_right hTK (sq_nonneg K)
      have h2 : K ^ 2 * K ^ 2 ≤ K ^ 5 := by
        rw [← pow_add]; exact pow_le_pow_right₀ (by linarith) (by norm_num)
      have h3 : K ^ 5 ≤ A * K ^ 5 := le_mul_of_one_le_left (by positivity) hA1
      linarith
    exact os_amb e' hν gr hmass hτ0 hτ1 𝒜 hjt (stageG e.N L) hD1 hDB hZ0 hZB (by
      have : 1 + Real.log e.N ≤ Bs := by linarith
      exact this) hm'
      hfit.2 hF hTK' (by linarith) hh0 (by
        have : (a : ℝ) + 2 * h ^ 3 + clockTime gr jt / 16 + (u₀ + Z) + Z ≤ m - h ^ 3 := by
          linarith
        exact this)
  · have h1 : 1 ≤ 1 / (4 * Cν) * Z := by
      rw [show 1 / (4 * Cν) * Z = Z / (4 * Cν) by ring]
      linarith
    have h2 : ρ ≤ 1 / (4 * Cν) * Z * ρ := le_mul_of_one_le_left hρ0.le h1
    have h3 : Bs ^ (-4 : ℝ) ≤ Bs ^ (-2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hBs1.le (by norm_num)
    have h4 := hFF2.trans hFF1
    change Bs ^ (-4 : ℝ) ≤ X.FF
    linarith

/-- §45.2.6: under (45.24) [eq:FL15] at the event `{g ∗ J_m^*(t) > H/2}`, an offset `u₀` in the
window whose step data satisfy §44.1.1, (44.2) [eq:FS2], (45.25) [eq:FL16] and (45.27)
[eq:FL18]; the copy error is fixed at `𝓑^{−12}` inside. -/
theorem offset_select {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) :
    ∃ G₀₀ : ℝ, 500 ≤ G₀₀ ∧ ∃ c₀ c CV : ℝ, 0 < c₀ ∧ 0 < c ∧ 0 < CV ∧
    ∀ G₀ : ℝ, G₀₀ ≤ G₀ → ∀ Cbox : ℝ, 0 < Cbox → ∃ Cw₀ : ℝ, 0 < Cw₀ ∧ ∀ Cw : ℝ, Cw₀ ≤ Cw →
    ∀ Cpad U Hfin : ℝ, 0 < Cpad → 0 < U → 0 < Hfin → ∃ K₀ : ℝ, ∀ K : ℝ, K₀ ≤ K →
    ∀ (e : Experiment), e.χ = χ → 0 < e.M → e.law Set.univ ≤ 1 →
    ∀ T κc q ε : ℝ, K ≤ T → T ≤ K ^ 2 → 0 < q → 0 < e.τ → e.τ ≤ Real.exp (-(2 * T)) →
      1 + Real.log e.N ≤ K ^ 2 → 0 ≤ ε → ε ≤ boxScale K ^ (-100 : ℝ) →
      (∀ ncp, 0 < ncp → IncidentHyp (e.withNcp ncp) κc q ε T ∧
        (e.withNcp ncp).fsup T ≤ K ^ 2) →
      ((e.N : ℝ) ^ 2)⁻¹ * ∫ w, fourthEnergy (e.initial w) ∂e.law ≤ Real.exp K →
      ((e.N : ℝ) ^ 2)⁻¹ * ∑ z : Site e.N, ∫ w, max (boxAvg e.N ⌈Real.exp K⌉₊
        (siteEnergy (e.initial w)) z - Cbox * K) 0 ∂e.law ≤ boxScale K ^ (-10 : ℝ) →
    ∀ a : ℕ, startIndex K ≤ a → ∀ H : ℝ, Hfin ≤ H → H ≤ 2 * Cpad * K →
    ∀ m : ℕ, boxScale K ^ G₀ * 2 ^ m ≤ e.N →
    ∃ n₀ : ℕ, ∀ ncp, n₀ ≤ ncp →
      let e' := e.withNcp ncp
      let Bs := boxScale K
      let h := Real.log Bs
      let D := Real.sqrt (K * H)
      let Z := U * D
      let W := Cw * U * D * (1 + max 0 (Real.log (K / H)))
      let g := stageG e.N (Bs ^ G₀ * 2 ^ m)
      ∃ hν : IsProbabilityMeasure e'.shift, ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ (ng : ℕ) (gr : GridNodes ng),
      GridFits gr h₀ T → ∀ jt : ℕ, jt ≤ ng →
      ((a + stageWidth Cw U K H : ℕ) : ℝ) + clockTime gr jt / 16 ≤ m →
      let 𝒜 := fun y : ℝ × ℝ => {ω : e'.GridΩ ng | H / 2 < e'.retainA gr Bs G₀ m ω jt y}
      let ρ := e'.cAvg hν gr 𝒜 fun y ω => e'.retainA gr Bs G₀ m ω jt y
      Bs ^ (-2 : ℝ) ≤ ρ →
      ∃ u₀ : ℝ, 0 ≤ u₀ ∧ u₀ ≤ W - 2 * Z ∧
        let X := moveStep e' hν gr 𝒜 jt m Bs D Z
          (moveCurve a h (1 / 16) (u₀ + Z) (clockTime gr jt)) g
        X.Admissible ∧ X.Ambient ∧
        (Bs ^ (-4 : ℝ) ≤ X.FF ∧ c₀ * X.FF ≤ X.brk fun q z =>
          fsBroadMass (X.S q.1) (X.G q.2) X.beta (X.b₀ q.1.2 + z) c₀) ∧
        c * Z * ρ ≤ X.FF ∧ X.D * X.Zavg ≤ (CV / (c * U) + Bs ^ (-4 : ℝ)) * X.FF :=
  os_main hχ

section OffsetSelectPrime

open ComplexConjugate

set_option maxHeartbeats 1000000 in
-- the proof elaborates the node integrals of §45.2.6 in one context
/-- `offset_select` with the copy-count threshold `n₀` fixed before the cell choice `cc'`; the
premises that read the law are taken at `e.withCell cc'`. -/
theorem offset_select' {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) :
    ∃ G₀₀ : ℝ, 500 ≤ G₀₀ ∧ ∃ c₀ c CV : ℝ, 0 < c₀ ∧ 0 < c ∧ 0 < CV ∧
    ∀ G₀ : ℝ, G₀₀ ≤ G₀ → ∀ Cbox : ℝ, 0 < Cbox → ∃ Cw₀ : ℝ, 0 < Cw₀ ∧ ∀ Cw : ℝ, Cw₀ ≤ Cw →
    ∀ Cpad U Hfin : ℝ, 0 < Cpad → 0 < U → 0 < Hfin → ∃ K₀ : ℝ, ∀ K : ℝ, K₀ ≤ K →
    ∀ (e : Experiment), e.χ = χ → 0 < e.M →
    ∀ T κc q ε : ℝ, K ≤ T → T ≤ K ^ 2 → 0 < q → 0 < e.τ → e.τ ≤ Real.exp (-(2 * T)) →
      1 + Real.log e.N ≤ K ^ 2 → 0 ≤ ε → ε ≤ boxScale K ^ (-100 : ℝ) →
    ∀ a : ℕ, startIndex K ≤ a → ∀ H : ℝ, Hfin ≤ H → H ≤ 2 * Cpad * K →
    ∀ m : ℕ, boxScale K ^ G₀ * 2 ^ m ≤ e.N →
    ∃ n₀ : ℕ, ∀ cc' : CellChoice (cellSide e.M),
      (e.withCell cc').law Set.univ ≤ 1 →
      (∀ ncp, 0 < ncp → IncidentHyp ((e.withCell cc').withNcp ncp) κc q ε T ∧ ((e.withCell
        cc').withNcp ncp).fsup T ≤ K ^ 2) →
      ((e.N : ℝ) ^ 2)⁻¹ * ∫ w, fourthEnergy ((e.withCell cc').initial w) ∂(e.withCell cc').law ≤
        Real.exp K →
      ((e.N : ℝ) ^ 2)⁻¹ * ∑ z : Site e.N, ∫ w, max (boxAvg e.N ⌈Real.exp K⌉₊ (siteEnergy
        ((e.withCell cc').initial w)) z - Cbox * K) 0 ∂(e.withCell cc').law ≤ boxScale K ^ (-10 :
        ℝ) →
      ∀ ncp, n₀ ≤ ncp →
      let e' := (e.withCell cc').withNcp ncp
      let Bs := boxScale K
      let h := Real.log Bs
      let D := Real.sqrt (K * H)
      let Z := U * D
      let W := Cw * U * D * (1 + max 0 (Real.log (K / H)))
      let g := stageG e.N (Bs ^ G₀ * 2 ^ m)
      ∃ hν : IsProbabilityMeasure e'.shift, ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ (ng : ℕ) (gr : GridNodes ng),
      GridFits gr h₀ T → ∀ jt : ℕ, jt ≤ ng →
      ((a + stageWidth Cw U K H : ℕ) : ℝ) + clockTime gr jt / 16 ≤ m →
      let 𝒜 := fun y : ℝ × ℝ => {ω : e'.GridΩ ng | H / 2 < e'.retainA gr Bs G₀ m ω jt y}
      let ρ := e'.cAvg hν gr 𝒜 fun y ω => e'.retainA gr Bs G₀ m ω jt y
      Bs ^ (-2 : ℝ) ≤ ρ →
      ∃ u₀ : ℝ, 0 ≤ u₀ ∧ u₀ ≤ W - 2 * Z ∧
        let X := moveStep e' hν gr 𝒜 jt m Bs D Z
          (moveCurve a h (1 / 16) (u₀ + Z) (clockTime gr jt)) g
        X.Admissible ∧ X.Ambient ∧
        (Bs ^ (-4 : ℝ) ≤ X.FF ∧ c₀ * X.FF ≤ X.brk fun q z =>
          fsBroadMass (X.S q.1) (X.G q.2) X.beta (X.b₀ q.1.2 + z) c₀) ∧
        c * Z * ρ ≤ X.FF ∧ X.D * X.Zavg ≤ (CV / (c * U) + Bs ^ (-4 : ℝ)) * X.FF := by
  obtain ⟨cs, Cν, hcs, hCν, hME⟩ := moving_energy' hχ
  obtain ⟨CI, hCI, hIS⟩ := initial_selected' hχ 64 (by norm_num)
  obtain ⟨Cth, hCth, hMT⟩ := moving_threshold' hχ 2 (by norm_num)
  obtain ⟨C₂₀, C₄₀, hMT2⟩ := hMT 1 102 10 64 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  refine ⟨max 500 C₂₀, le_max_left _ _, min cs (1 / Cν), 1 / (4 * Cν), 2 * Cth,
    lt_min hcs (by positivity), by positivity, by positivity, ?_⟩
  intro G₀ hG₀ Cbox hCbox
  refine ⟨8 * (2 * CI * Cbox + 1 + 1), by positivity, ?_⟩
  intro Cw hCw Cpad U Hfin hCpad hU hHfin
  have hG500 : 500 ≤ G₀ := (le_max_left _ _).trans hG₀
  obtain ⟨K₁, hK₁⟩ := hME G₀ hG500
  obtain ⟨K₂, hK₂⟩ := hMT2 G₀ C₄₀ ((le_max_right _ _).trans hG₀) le_rfl
  set A : ℝ := 83 + |C₄₀| + 8 * CI * (1 + G₀) + 2 * Cpad + 2 * Cpad * U ^ 2 + 1 / Hfin +
    8 * Cν / U with hA
  have hAa : 0 ≤ |C₄₀| := abs_nonneg _
  have hAb : 0 ≤ 8 * CI * (1 + G₀) := by positivity
  have hAc : 0 ≤ 2 * Cpad * U ^ 2 := by positivity
  have hAd : 0 ≤ 1 / Hfin := by positivity
  have hAe : 0 ≤ 8 * Cν / U := by positivity
  have hAf : 0 ≤ 2 * Cpad := by positivity
  set cA : ℝ := min (U * Real.sqrt Hfin) (U * Real.sqrt Hfin / (4 * Cν)) with hcA
  have hcA0 : 0 < cA := lt_min (by positivity) (by positivity)
  obtain ⟨K₃, hK₃⟩ := os_asym A cA (by linarith) hcA0
  refine ⟨max (max K₁ K₂) K₃, ?_⟩
  intro K hK e heχ hM T κc q ε hKT hTK hq hτ0 hτT hNK hε0 hεB a ha H hH1 hH2 m hmN
  obtain ⟨hK3, hAh, hAK, hhK, hA5, hA6, hA7⟩ := hK₃ K ((le_max_right _ _).trans hK)
  have hK1' : K₁ ≤ K := ((le_max_left _ _).trans (le_max_left _ _)).trans hK
  have hK2' : K₂ ≤ K := ((le_max_right _ _).trans (le_max_left _ _)).trans hK
  set Bs := boxScale K with hBsdef
  set h := Real.log Bs with hhdef
  have hBe : Bs = Real.exp h := (Real.exp_log (Real.exp_pos _)).symm
  have hBs0 : 0 < Bs := Real.exp_pos _
  have hh7 : 7 ≤ h := by linarith
  have hh0 : 0 ≤ h := by linarith
  have hBs1 : 1 < Bs := by rw [hBe]; exact Real.one_lt_exp_iff.2 (by linarith)
  have hBs2 : 2 ≤ Bs := by
    rw [hBe]; linarith [Real.add_one_le_exp h]
  have hK0 : 0 < K := by linarith
  have hT2 : 2 < T := by linarith
  have hτ1 : e.τ < 1 := by
    have : Real.exp (-(2 * T)) < 1 := Real.exp_lt_one_iff.2 (by linarith)
    linarith
  have hK5 : 1 ≤ K ^ 5 := one_le_pow₀ (by linarith)
  have hA1 : 1 ≤ A := by linarith
  have hAK5' : A ≤ A * K ^ 5 := le_mul_of_one_le_right (by linarith) hK5
  have hAK5 : A ≤ Bs := hAK5'.trans hA5
  have hK2B : K ^ 2 ≤ Bs := by
    have h1 : K ^ 2 ≤ K ^ 5 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have h2 : K ^ 5 ≤ A * K ^ 5 := le_mul_of_one_le_left (by positivity) hA1
    linarith
  have hrp : ∀ r : ℝ, Bs ^ r = Real.exp (h * r) := fun r => by rw [hBe, os_rpow]
  by_cases ham : a ≤ m
  swap
  · refine ⟨0, fun cc' _ _ _ _ ncp _ => ?_⟩
    intro e' Bs' h' D Z W g'
    have hν : IsProbabilityMeasure e'.shift := Experiment.shift_isProb e' (heχ ▸ hχ)
    refine ⟨hν, 1, one_pos, fun ng gr _ jt _ hwin => ?_⟩
    exfalso
    have ht := si_time_nonneg gr jt
    push_cast at hwin
    have : (a : ℝ) ≤ m := by
      have h1 : (0 : ℝ) ≤ stageWidth Cw U K H := Nat.cast_nonneg _
      linarith
    exact ham (by exact_mod_cast this)
  have hBG : 1 ≤ Bs ^ G₀ := Real.one_le_rpow hBs1.le (by linarith)
  have h2m0 : (0 : ℝ) < 2 ^ m := by positivity
  set L : ℝ := Bs ^ G₀ * 2 ^ m with hLdef
  have hL0 : 0 < L := by positivity
  have hmL : (2 : ℝ) ^ m ≤ L := le_mul_of_one_le_left h2m0.le hBG
  have hm2N : (2 : ℝ) ^ m ≤ e.N := hmL.trans hmN
  have hgd : TorusDensity e.N 64 L (stageG e.N L) := stageG_density e.N hL0 hmN
  have hl2 := Real.log_two_gt_d9
  have h3K : 3 * K ≤ (a : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast ha)
  have ham' : (a : ℝ) ≤ m := by exact_mod_cast ham
  have hexpK : Real.exp K ≤ (2 : ℝ) ^ m := by
    have e1 : (2 : ℝ) ^ m = Real.exp (m * Real.log 2) := by
      rw [Real.exp_natCast_mul, Real.exp_log (by norm_num)]
    rw [e1]
    exact Real.exp_le_exp.2 (by nlinarith)
  have hl₀0 : 0 < ⌈Real.exp K⌉₊ := Nat.ceil_pos.2 (Real.exp_pos K)
  have hl₀m : ((⌈Real.exp K⌉₊ : ℕ) : ℝ) ≤ 2 ^ m := by
    have : ⌈Real.exp K⌉₊ ≤ 2 ^ m := Nat.ceil_le.2 (by push_cast; exact hexpK)
    exact_mod_cast this
  have hη : (0 : ℝ) < Bs ^ (-12 : ℝ) := Real.rpow_pos_of_pos hBs0 _
  have hlog8 : Real.log 8 ≤ T := by
    have : Real.log 8 = 3 * Real.log 2 := by
      rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num
    have := Real.log_two_lt_d9
    linarith
  have hTB : T ≤ Bs ^ (1 : ℝ) := by rw [Real.rpow_one]; linarith
  have hlogNB : Real.log e.N ≤ Bs ^ (1 : ℝ) := by rw [Real.rpow_one]; linarith
  have hεh : ε ≤ Real.exp (h * -100) := by rw [← hrp]; exact hεB
  obtain ⟨n₁, hn₁⟩ := hK₁ K hK1' e heχ hM T κc q ε hKT hTK hq hτ0 hτT hNK hε0 hεB a m ha ham hmN
    (Bs ^ (-12 : ℝ)) hη
  obtain ⟨n₂, hn₂⟩ := hIS e heχ hM T κc q ε hT2 hq hτ0 hτT
    m L hmL hmN (stageG e.N L) hgd ⌈Real.exp K⌉₊ hl₀0 hl₀m Cbox K hCbox hK0 (Bs ^ (-12 : ℝ)) hη
  obtain ⟨n₃, hn₃⟩ := hK₂ K hK2' e heχ hM T κc q ε hT2 hlog8 hq hτ0 hτT hTB hlogNB
    m hm2N L le_rfl hmN (stageG e.N L) hgd (Bs ^ (-12 : ℝ)) hη
  refine ⟨max (max (max n₁ n₂) n₃) 1, fun cc' hmass hinc hfour hbox ncp hncp => ?_⟩
  have hincMT : ∀ ncp, 0 < ncp → IncidentHyp ((e.withCell cc').withNcp ncp) κc q ε T ∧
      ((e.withCell cc').withNcp ncp).fsup T ≤ Bs ^ (1 : ℝ) ∧
      ε * (1 + T) * ((e.withCell cc').withNcp ncp).fsup T ≤ Bs ^ (-(10 + 3) : ℝ) := by
    intro ncp hncp
    obtain ⟨hI, hF⟩ := hinc ncp hncp
    refine ⟨hI, by rw [Real.rpow_one]; linarith, ?_⟩
    rw [hrp]
    have h1 : ε * (1 + T) * ((e.withCell cc').withNcp ncp).fsup T ≤ ε * (1 + T) * K ^ 2 :=
      mul_le_mul_of_nonneg_left hF (by positivity)
    have h2 : ε * (1 + T) * K ^ 2 ≤ Real.exp (h * -100) * (2 * K ^ 4) := by
      have hK2 : 1 ≤ K ^ 2 := one_le_pow₀ (by linarith)
      have h3 : (1 + T) * K ^ 2 ≤ 2 * K ^ 4 := by
        have h9 : 1 + T ≤ 2 * K ^ 2 := by linarith
        calc (1 + T) * K ^ 2 ≤ 2 * K ^ 2 * K ^ 2 := mul_le_mul_of_nonneg_right h9 (sq_nonneg K)
          _ = 2 * K ^ 4 := by ring
      calc ε * (1 + T) * K ^ 2 = ε * ((1 + T) * K ^ 2) := by ring
        _ ≤ Real.exp (h * -100) * (2 * K ^ 4) :=
          mul_le_mul hεh h3 (by positivity) (Real.exp_pos _).le
    have h4 : 2 * K ^ 4 ≤ Real.exp h := by
      have h5 : K ^ 4 ≤ K ^ 5 := pow_le_pow_right₀ (by linarith) (by norm_num)
      have h6 : 2 * K ^ 5 ≤ A * K ^ 5 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      have : A * K ^ 5 ≤ Real.exp h := by rw [← hBe]; exact hA5
      linarith
    have h7 : Real.exp (h * -100) * Real.exp h ≤ Real.exp (h * -(10 + 3)) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
    have h8 := mul_le_mul_of_nonneg_left h4 (Real.exp_pos (h * -100)).le
    linarith
  have hncp1 : n₁ ≤ ncp :=
    ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))).trans hncp
  have hncp2 : n₂ ≤ ncp :=
    ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _))).trans hncp
  have hncp3 : n₃ ≤ ncp := ((le_max_right _ _).trans (le_max_left _ _)).trans hncp
  have hncp0 : 0 < ncp := lt_of_lt_of_le one_pos ((le_max_right _ _).trans hncp)
  intro e' Bs' h' D Z W g'
  obtain ⟨hν, h₁, hh₁, H1⟩ := hn₁ cc' hmass hinc hfour ncp hncp1
  obtain ⟨hν₂, h₂, hh₂, H2⟩ := hn₂ cc' hmass (fun n hn => (hinc n hn).1) ncp hncp2
  obtain ⟨hν₃, h₃, hh₃, H3⟩ := hn₃ cc' hmass hincMT ncp hncp3
  refine ⟨hν, min (min h₁ h₂) h₃, lt_min (lt_min hh₁ hh₂) hh₃, ?_⟩
  intro ng gr hfit jt hjt hwin 𝒜 ρ hρ
  have hH0 : 0 < H := lt_of_lt_of_le hHfin hH1
  have hfit1 : GridFits gr h₁ T := gridFits_mono hfit ((min_le_left _ _).trans (min_le_left _ _))
  have hfit2 : GridFits gr h₂ T := gridFits_mono hfit ((min_le_left _ _).trans (min_le_right _ _))
  have hfit3 : GridFits gr h₃ T := gridFits_mono hfit (min_le_right _ _)
  have ht := si_time_nonneg gr jt
  have hτ0' : 0 ≤ e'.τ := hτ0.le
  have hτ1' : e'.τ ≤ 1 := hτ1.le
  have hm' : (2 : ℝ) ^ m ≤ e'.N := hm2N
  have h𝒜 : MeasurableSet {p : (ℝ × ℝ) × e'.GridΩ ng | p.2 ∈ 𝒜 p.1} :=
    measurableSet_lt measurable_const (Experiment.retainA_measurable e' gr Bs G₀ m jt)
  have hh3 : 0 ≤ h ^ 3 := pow_nonneg hh0 3
  -- the window
  have hhK4 : h = Real.log K ^ 4 := by rw [hhdef, hBsdef, boxScale, Real.log_exp]
  have hSW : 5 * h ^ 3 + W ≤ (stageWidth Cw U K H : ℝ) := by
    rw [hhK4]
    exact Nat.le_ceil (5 * (Real.log K ^ 4) ^ 3 +
      Cw * U * Real.sqrt (K * H) * (1 + max 0 (Real.log (K / H))))
  have hwin5 : (a : ℝ) + 5 * h ^ 3 + W + clockTime gr jt / 16 ≤ m := by
    have := hwin
    push_cast at this
    linarith
  -- `D`, `Z`
  have hKH1 : 1 ≤ K * H := by
    have h1 : 1 / Hfin ≤ K := by linarith
    have h2 := mul_le_mul h1 hH1 hHfin.le hK0.le
    rwa [one_div, inv_mul_cancel₀ hHfin.ne'] at h2
  have hD1 : 1 ≤ D := by
    change 1 ≤ Real.sqrt (K * H); rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hKH1
  have hD0 : 0 < D := by linarith
  have hZ0 : 0 < Z := mul_pos hU hD0
  have hK25 : K ^ 2 ≤ K ^ 5 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hBsq : Bs ≤ Bs ^ 2 := le_self_pow₀ hBs1.le two_ne_zero
  have hKH : K * H ≤ 2 * Cpad * K ^ 2 := by
    have h1 : K * H ≤ K * (2 * Cpad * K) := mul_le_mul_of_nonneg_left hH2 hK0.le
    have e1 : K * (2 * Cpad * K) = 2 * Cpad * K ^ 2 := by ring
    linarith
  have hA5' : A * K ^ 2 ≤ Bs := by
    have := mul_le_mul_of_nonneg_left hK25 (by linarith : (0 : ℝ) ≤ A)
    linarith
  have hKHB : K * H ≤ Bs := by
    have h1 : 2 * Cpad * K ^ 2 ≤ A * K ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg K)
    linarith
  have hDB : D ≤ Bs := Real.sqrt_le_iff.2 ⟨hBs0.le, by linarith⟩
  have hZB : Z ≤ Bs := by
    have hZ2 : Z ^ 2 = U ^ 2 * (K * H) := by
      change (U * Real.sqrt (K * H)) ^ 2 = _
      rw [mul_pow, Real.sq_sqrt (by linarith)]
    have h1 : U ^ 2 * (K * H) ≤ U ^ 2 * (2 * Cpad * K ^ 2) :=
      mul_le_mul_of_nonneg_left hKH (sq_nonneg U)
    have h2 : 2 * Cpad * U ^ 2 * K ^ 2 ≤ A * K ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg K)
    have e1 : U ^ 2 * (2 * Cpad * K ^ 2) = 2 * Cpad * U ^ 2 * K ^ 2 := by ring
    exact (pow_le_pow_iff_left₀ hZ0.le hBs0.le two_ne_zero).1 (by linarith)
  have hsK : Real.sqrt K * Real.sqrt Hfin ≤ D := by
    rw [← Real.sqrt_mul hK0.le]
    exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hH1 hK0.le)
  have hsK0 : 0 ≤ Real.sqrt K := Real.sqrt_nonneg _
  have hZc : cA * Real.sqrt K ≤ Z := by
    have h1 : cA ≤ U * Real.sqrt Hfin := min_le_left _ _
    calc cA * Real.sqrt K ≤ U * Real.sqrt Hfin * Real.sqrt K :=
          mul_le_mul_of_nonneg_right h1 hsK0
      _ = U * (Real.sqrt K * Real.sqrt Hfin) := by ring
      _ ≤ U * D := mul_le_mul_of_nonneg_left hsK hU.le
  have hZc' : cA * Real.sqrt K ≤ Z / (4 * Cν) := by
    have h1 : cA ≤ U * Real.sqrt Hfin / (4 * Cν) := min_le_right _ _
    calc cA * Real.sqrt K ≤ U * Real.sqrt Hfin / (4 * Cν) * Real.sqrt K :=
          mul_le_mul_of_nonneg_right h1 hsK0
      _ = U * (Real.sqrt K * Real.sqrt Hfin) / (4 * Cν) := by ring
      _ ≤ U * D / (4 * Cν) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsK hU.le) (by positivity)
  have hAh0 : 0 ≤ A * h ^ 2 := by positivity
  have hZA : A * h ^ 2 + A ≤ Z := hA7.trans hZc
  have hZA' : A * h ^ 2 + A ≤ Z / (4 * Cν) := hA7.trans hZc'
  have hρ' : Bs ^ (-2 : ℝ) ≤ ρ := hρ
  have hρ0 : 0 < ρ := lt_of_lt_of_le (Real.rpow_pos_of_pos hBs0 _) hρ'
  -- `ρ ≤ C(u)` on `[0, W]`
  have hlowall : ∀ u, u ≤ W → ρ ≤ moveC e' hν gr 𝒜 jt m a Bs (stageG e.N L) u :=
    fun u huW => os_low e' hν gr hmass hτ0' hτ1' 𝒜 h𝒜 hBs1 hh7 hm' hgd hwin5 huW
  -- `C(0) ≤ C'(1 + K/H) ρ`
  have hC0 : moveC e' hν gr 𝒜 jt m a Bs (stageG e.N L) 0 ≤
      (2 * CI * Cbox + 1) * (1 + K / H) * ρ := by
    have hU' := os_C_upper e' hν gr 𝒜 hmass hτ0' hτ1' h𝒜 hBs1 hgd hm' jt a 0
    have hI := H2 ng gr hfit2 𝒜 h𝒜 jt hjt
    have hpA := os_pA_le e' hν gr hmass hτ0' hτ1' (G₀ := G₀) hBs0 hm' jt hH0
    exact os_C0 hBe (by linarith) (by linarith) hhK (by linarith) hCI hCbox hH0 hA1
      (by linarith) hA5 hA6 hε0 hεB hKT hTK (hinc ncp hncp0).2 hbox hρ' hpA hU' hI
  -- the doubling selection
  have hCw0 : 0 ≤ Cw := le_trans (by positivity) hCw
  have hx0 : 0 ≤ max 0 (Real.log (K / H)) := le_max_left _ _
  have hrx : K / H ≤ Real.exp (max 0 (Real.log (K / H))) := by
    calc K / H = Real.exp (Real.log (K / H)) := (Real.exp_log (by positivity)).symm
      _ ≤ Real.exp (max 0 (Real.log (K / H))) := Real.exp_le_exp.2 (le_max_right _ _)
  have hn := os_two_pow (C' := 2 * CI * Cbox + 1) (by positivity) hCw hx0 hrx
  have hAn := mul_lt_mul_of_pos_right hn hρ0
  have hnW : 2 * Z * (⌊Cw * (1 + max 0 (Real.log (K / H))) / 2⌋₊ : ℕ) ≤ W := by
    have h1 : ((⌊Cw * (1 + max 0 (Real.log (K / H))) / 2⌋₊ : ℕ) : ℝ) ≤
        Cw * (1 + max 0 (Real.log (K / H))) / 2 :=
      Nat.floor_le (div_nonneg (mul_nonneg hCw0 (by linarith)) (by norm_num))
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * Z)
    have e1 : 2 * Z * (Cw * (1 + max 0 (Real.log (K / H))) / 2) = W := by
      change 2 * (U * D) * (Cw * (1 + max 0 (Real.log (K / H))) / 2) =
        Cw * U * D * (1 + max 0 (Real.log (K / H)))
      ring
    linarith
  have hlow0 := hlowall _ hnW
  obtain ⟨i, hin, hsel⟩ := os_sel (C := moveC e' hν gr 𝒜 jt m a Bs (stageG e.N L)) (d := 2 * Z)
    _ hlow0 hC0 hAn
  set u₀ : ℝ := 2 * Z * i with hu₀def
  have hu0 : 0 ≤ u₀ := by positivity
  have hu02 : u₀ + 2 * Z ≤ W := by
    have h1 : (i : ℝ) + 1 ≤ (⌊Cw * (1 + max 0 (Real.log (K / H))) / 2⌋₊ : ℕ) := by
      exact_mod_cast hin
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * Z)
    have e1 : 2 * Z * ((i : ℝ) + 1) = u₀ + 2 * Z := by rw [hu₀def]; ring
    linarith
  -- `(45.23)` on `[u₀ + Z, u₀ + 2Z]`
  have hδ : 2 * (Bs ^ (-8 : ℝ) + Bs ^ (-12 : ℝ)) ≤
      moveC e' hν gr 𝒜 jt m a Bs (stageG e.N L) (u₀ + 2 * Z) :=
    le_trans (os_small2 hBe hh7) (hρ'.trans (hlowall _ hu02))
  have hME' : ∀ z ∈ Set.Icc 0 Z, moveC e' hν gr 𝒜 jt m a Bs (stageG e.N L) (u₀ + Z + z) +
      offsetSelect_en e' hν gr 𝒜 jt m a Bs (stageG e.N L) (u₀ + Z + z) ≤
        Cν * offsetSelect_br e' hν gr 𝒜 jt m a Bs (stageG e.N L) cs (u₀ + Z + z) +
          (Bs ^ (-8 : ℝ) + Bs ^ (-12 : ℝ)) := by
    intro z hz
    have hw : (a : ℝ) + 2 * h ^ 3 + (u₀ + Z + z) + clockTime gr jt / 16 ≤ m - 2 * h ^ 3 := by
      linarith [hz.2]
    have h1 : moveC e' hν gr 𝒜 jt m a Bs (stageG e.N L) (u₀ + Z + z) +
        offsetSelect_en e' hν gr 𝒜 jt m a Bs (stageG e.N L) (u₀ + Z + z) ≤
          Cν * offsetSelect_br e' hν gr 𝒜 jt m a Bs (stageG e.N L) cs (u₀ + Z + z) +
            Bs ^ (-8 : ℝ) + Bs ^ (-12 : ℝ) :=
      H1 ng gr hfit1 jt hjt 𝒜 h𝒜 (u₀ + Z + z) (by linarith [hz.1]) hw
    linarith
  obtain ⟨hFF1, hbrk⟩ := os_FFpart e' hν gr hmass hτ0' hτ1' 𝒜 h𝒜 hjt hm' a (D := D)
    (c₀ := min cs (1 / Cν)) hgd hBs1 (by linarith) hZ0.le hCν (min_le_left _ _)
    (min_le_right _ _) (by positivity) hδ hME'
  have hCminρ := hlowall (u₀ + 2 * Z) hu02
  have hFF2 : 1 / (4 * Cν) * Z * ρ ≤ Z * moveC e' hν gr 𝒜 jt m a Bs (stageG e.N L)
      (u₀ + 2 * Z) / (2 * Cν) := by
    have e1 : 1 / (4 * Cν) * Z * ρ = Z * ρ / (2 * Cν) / 2 := by field_simp; ring
    have h1 : Z * ρ / (2 * Cν) ≤ Z * moveC e' hν gr 𝒜 jt m a Bs (stageG e.N L)
        (u₀ + 2 * Z) / (2 * Cν) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hCminρ hZ0.le) (by positivity)
    have h2 : 0 ≤ Z * ρ / (2 * Cν) := by positivity
    linarith
  -- the moving threshold
  have hθ : (threshIdx C₄₀ K : ℝ) ≤ |C₄₀| * h ^ 2 + 1 := by
    have h1 : threshIdx C₄₀ K ≤ ⌈|C₄₀| * h ^ 2⌉₊ :=
      Nat.ceil_mono (mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _))
    have h2 := Nat.ceil_lt_add_one (by positivity : 0 ≤ |C₄₀| * h ^ 2)
    have h3 : (threshIdx C₄₀ K : ℝ) ≤ (⌈|C₄₀| * h ^ 2⌉₊ : ℕ) := by exact_mod_cast h1
    linarith
  have hsh : 40 * h ^ 2 + (threshIdx C₄₀ K : ℝ) + 35 * h ≤ Z := by
    have h1 : 35 * h ≤ 5 * h ^ 2 := by
      have h3 := mul_le_mul_of_nonneg_left hh7 (by linarith : (0 : ℝ) ≤ 5 * h)
      have e1 : 5 * h * h = 5 * h ^ 2 := by ring
      linarith
    have h2 : (45 + |C₄₀|) * h ^ 2 ≤ A * h ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg h)
    linarith
  set u₂ : ℝ := u₀ + Z - (40 * h ^ 2 + (threshIdx C₄₀ K : ℝ) + 35 * h) with hu₂def
  have hu₂ : u₀ ≤ u₂ := by linarith
  have hu₂le : u₂ ≤ u₀ + Z := by
    have h1 : (0 : ℝ) ≤ threshIdx C₄₀ K := Nat.cast_nonneg _
    have h2 := sq_nonneg h
    rw [hu₂def]; linarith
  have hcm : ∀ s, moveCurve a h (1 / 16) u₂ (clockTime gr jt) s ≤ m := fun s => by
    unfold moveCurve
    have : min (max s 0) (clockTime gr jt) ≤ clockTime gr jt := min_le_right _ _
    linarith
  have hc0 : ∀ s, 0 ≤ moveCurve a h (1 / 16) u₂ (clockTime gr jt) s := fun s => by
    unfold moveCurve
    have : 0 ≤ min (max s 0) (clockTime gr jt) := le_min (le_max_right s 0) ht
    have : (0 : ℝ) ≤ a := Nat.cast_nonneg a
    linarith
  have hmono : Monotone fun s => ⌊moveCurve a h (1 / 16) u₂ (clockTime gr jt) s⌋₊ :=
    fun v s hvs => Nat.floor_mono (by
      unfold moveCurve
      have := min_le_min (max_le_max hvs (le_refl (0 : ℝ))) (le_refl (clockTime gr jt))
      linarith)
  have hle : ∀ s, ⌊moveCurve a h (1 / 16) u₂ (clockTime gr jt) s⌋₊ ≤ m :=
    fun s => Nat.floor_le_of_le (hcm s)
  have hlip : ∀ v s : ℝ, 0 ≤ v → v ≤ s →
      ((⌊moveCurve a h (1 / 16) u₂ (clockTime gr jt) s⌋₊ : ℕ) : ℝ) -
        ⌊moveCurve a h (1 / 16) u₂ (clockTime gr jt) v⌋₊ ≤ 2 * (1 + s - v) :=
    fun v s _ hvs => os_lip a hh0 (by linarith) ht hvs
  have hbn : ∀ k, ((⌊moveCurve a h (1 / 16) u₂ (clockTime gr jt) (clockTime gr k)⌋₊ : ℕ) : ℝ) ≤
      moveCurve a h (1 / 16) (u₀ + Z) (clockTime gr jt) (clockTime gr k) -
        (40 * h ^ 2 + (threshIdx C₄₀ K : ℝ) + 35 * h) := fun k => by
    have h1 := Nat.floor_le (hc0 (clockTime gr k))
    have e1 : moveCurve a h (1 / 16) u₂ (clockTime gr jt) (clockTime gr k) =
        moveCurve a h (1 / 16) (u₀ + Z) (clockTime gr jt) (clockTime gr k) -
          (40 * h ^ 2 + (threshIdx C₄₀ K : ℝ) + 35 * h) := by
      unfold moveCurve; rw [hu₂def]; ring
    linarith
  have hZv := os_Zavg_le e' hν gr hmass hτ0' hτ1' 𝒜 h𝒜 hjt (m := m) Bs D Z
    (moveCurve a h (1 / 16) (u₀ + Z) (clockTime gr jt)) hgd
    (fun s => ⌊moveCurve a h (1 / 16) u₂ (clockTime gr jt) s⌋₊) (threshIdx C₄₀ K)
    (10 + 3 * 1 + 11) (Real.one_le_rpow hBs1.le (by norm_num))
    (fun k => os_hstr hBe hh0 (by norm_num) (hbn k))
  have hZs := H3 ng gr hfit3 jt hjt (fun s => ⌊moveCurve a h (1 / 16) u₂ (clockTime gr jt) s⌋₊)
    hmono hle hlip 𝒜 h𝒜
  obtain ⟨hgB, hgZ⟩ := os_thr_C e' hν gr hmass hτ0' hτ1' 𝒜 h𝒜 hBs2 hgd hm' jt a hu₂
  have hgZ0 := os_cInt_nonneg e' hν gr 𝒜 jt (H := fun k y ω => ∫ x in torusBox e'.N,
      stageG e.N L (y - x) * testZ (scatW (e'.nodeS ω k)) (Finset.univ.filter fun i =>
        Bs ^ (102 : ℝ) * (2 : ℝ) ^ (2 * ⌊moveCurve a h (1 / 16) u₂ (clockTime gr jt)
          (clockTime gr k)⌋₊) ≤ e'.physE (e'.nodeS ω k) i) m x)
    (fun k y ω => integral_nonneg fun x => mul_nonneg (hgd.nonneg _) (os_Z_nonneg _ _ _ x))
  have hZalg := os_Zalg hZv hZs hgB hgZ (hgZ0.trans hgZ) hsel hFF1 (hFF2.trans hFF1) rfl hD0 hU
    hCν hCth hρ' hBs1 (by linarith)
  -- conclusion
  refine ⟨u₀, hu0, by linarith, ?_⟩
  intro X
  have hb₀ : Measurable (moveCurve a h (1 / 16) (u₀ + Z) (clockTime gr jt)) := by
    unfold moveCurve; fun_prop
  refine ⟨os_admissible e' hν gr hmass hτ0' hτ1' 𝒜 h𝒜 jt m hBs0 D Z hb₀ hL0 hgd, ?_, ⟨?_, hbrk⟩,
    hFF2.trans hFF1, hZalg⟩
  · have hF : ∀ s ∈ Set.Icc 0 T, e'.energy s ≤ K ^ 2 := fun s hs =>
      (os_fsup e' hν hmass hτ0 hτ1 s hs).trans (hinc ncp hncp0).2
    have hTK' : T * K ^ 2 ≤ Bs := by
      have h1 : T * K ^ 2 ≤ K ^ 2 * K ^ 2 := mul_le_mul_of_nonneg_right hTK (sq_nonneg K)
      have h2 : K ^ 2 * K ^ 2 ≤ K ^ 5 := by
        rw [← pow_add]; exact pow_le_pow_right₀ (by linarith) (by norm_num)
      have h3 : K ^ 5 ≤ A * K ^ 5 := le_mul_of_one_le_left (by positivity) hA1
      linarith
    exact os_amb e' hν gr hmass hτ0 hτ1 𝒜 hjt (stageG e.N L) hD1 hDB hZ0 hZB (by
      have : 1 + Real.log e.N ≤ Bs := by linarith
      exact this) hm'
      hfit.2 hF hTK' (by linarith) hh0 (by
        have : (a : ℝ) + 2 * h ^ 3 + clockTime gr jt / 16 + (u₀ + Z) + Z ≤ m - h ^ 3 := by
          linarith
        exact this)
  · have h1 : 1 ≤ 1 / (4 * Cν) * Z := by
      rw [show 1 / (4 * Cν) * Z = Z / (4 * Cν) by ring]
      linarith
    have h2 : ρ ≤ 1 / (4 * Cν) * Z * ρ := le_mul_of_one_le_left hρ0.le h1
    have h3 : Bs ^ (-4 : ℝ) ≤ Bs ^ (-2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hBs1.le (by norm_num)
    have h4 := hFF2.trans hFF1
    change Bs ^ (-4 : ℝ) ≤ X.FF
    linarith

end OffsetSelectPrime

end Anderson2D.Variation
