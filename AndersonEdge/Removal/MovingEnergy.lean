module

public import AndersonEdge.Removal.Basic
public import AndersonEdge.Removal.StageDefs
public import AndersonEdge.Removal.InitialSelected
public import Anderson2D.Profiles.MovingEnergy

/-!
# The moving energy along the removal process: the grid inequality

The inequality behind (56.3) [eq:C18] of §56.2 [sub:decay-2] at a fixed number of copies: its
pathwise form along a grid path and the integrated form, with the initial value, the angular terms
and the compensated processes kept on the right side.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Complex Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace AndersonEdge

open Anderson2D Anderson2D.Variation
open Anderson2D.Transmission Anderson2D.Sampling Anderson2D.Boundary Anderson2D.Clock
open Anderson2D.Grid Anderson2D.Transmission.Resonant

/-! ### Signs, measurability and bounds of the moving functionals -/

section Funcs

variable {N : ℕ} [NeZero N] {X : Type*} [MeasurableSpace X]

private theorem mvE_alpha_nonneg (S : Matrix (Site N) (Site N) ℂ) (i : Site N) :
    0 ≤ scatAlpha S i :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private theorem mvE_fsQ_nonneg {β : ℝ} (hβ : 0 ≤ β) (b r : ℝ) : 0 ≤ fsQ β b r := by
  unfold fsQ fsPsi
  split_ifs <;> positivity

private theorem mvE_P_nonneg (S : Matrix (Site N) (Site N) ℂ) (i k : Site N) :
    0 ≤ scatP S i k :=
  div_nonneg (sq_nonneg _) (mvE_alpha_nonneg S i)

private theorem mvE_fsE_nonneg {β : ℝ} (hβ : 0 ≤ β) (S : Matrix (Site N) (Site N) ℂ) (b : ℝ)
    (i : Site N) : 0 ≤ fsE S β b i :=
  Finset.sum_nonneg fun k _ => mul_nonneg (mvE_P_nonneg S i k) (mvE_fsQ_nonneg hβ b _)

private theorem mvE_moveG_nonneg {g : ℝ × ℝ → ℝ} (hg : ∀ z, 0 ≤ g z) (m : ℕ) (y : ℝ × ℝ)
    (i : Site N) : 0 ≤ moveG N g m y i :=
  setIntegral_nonneg (is_tm_box_meas N) fun z _ =>
    mul_nonneg (hg _) ((kerK_mass N).2 m z (siteEmb i)).1

private theorem mvE_moveG_meas {g : ℝ × ℝ → ℝ} (hg : Measurable g) (m : ℕ) (i : Site N) :
    Measurable fun y => moveG N g m y i := by
  have hF : Measurable fun q : (ℝ × ℝ) × (ℝ × ℝ) => g (q.1 - q.2) * kerP N m q.2 (siteEmb i) :=
    (hg.comp (measurable_fst.sub measurable_snd)).mul
      ((is_tm_kerP (N := N) m).1.comp (measurable_snd.prodMk measurable_const))
  exact (hF.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (torusBox N))).measurable

private theorem mvE_moveG_bd {C₀ L : ℝ} {g : ℝ × ℝ → ℝ} (hg : TorusDensity N C₀ L g) (m : ℕ)
    (y : ℝ × ℝ) (i : Site N) : 0 ≤ moveG N g m y i ∧ moveG N g m y i ≤ C₀ / L ^ 2 := by
  have hfin := is_tm_box_finite N
  have hk := fun z => (kerK_mass N).2 m z (siteEmb i)
  have hBg : 0 ≤ C₀ / L ^ 2 := (hg.nonneg 0).trans (hg.le 0)
  have hkm : Measurable fun z => kerP N m z (siteEmb i) :=
    (is_tm_kerP (N := N) m).1.comp (measurable_id.prodMk measurable_const)
  have hkb := (is_tm_kerP (N := N) m).2.1
  have hint : IntegrableOn (fun z => kerP N m z (siteEmb i)) (torusBox N) :=
    is_tm_integrableOn_box hkm (B := sphereC N 1 ^ 2 * 4) fun z => by
      rw [abs_of_nonneg (hkb z _).1]; exact (hkb z _).2
  have hint2 : IntegrableOn (fun z => g (y - z) * kerP N m z (siteEmb i)) (torusBox N) :=
    is_tm_integrableOn_box ((hg.meas.comp (measurable_const.sub measurable_id)).mul hkm)
      (B := C₀ / L ^ 2 * (sphereC N 1 ^ 2 * 4)) fun z => by
      rw [abs_mul, abs_of_nonneg (hg.nonneg _), abs_of_nonneg (hkb z _).1]
      exact mul_le_mul (hg.le _) (hkb z _).2 (hkb z _).1 hBg
  change 0 ≤ ∫ z in torusBox N, g (y - z) * kerP N m z (siteEmb i) ∧
    ∫ z in torusBox N, g (y - z) * kerP N m z (siteEmb i) ≤ C₀ / L ^ 2
  refine ⟨setIntegral_nonneg (is_tm_box_meas N) fun z _ => mul_nonneg (hg.nonneg _) (hk z).1, ?_⟩
  calc ∫ z in torusBox N, g (y - z) * kerP N m z (siteEmb i)
      ≤ ∫ z in torusBox N, C₀ / L ^ 2 * kerP N m z (siteEmb i) :=
        setIntegral_mono_on hint2 (hint.const_mul _) (is_tm_box_meas N) fun z _ =>
          mul_le_mul_of_nonneg_right (hg.le _) (hk z).1
    _ = C₀ / L ^ 2 := by rw [integral_const_mul, (hk 0).2.1, mul_one]

private theorem mvE_moveG_int {C₀ L : ℝ} {g : ℝ × ℝ → ℝ} (hg : TorusDensity N C₀ L g) (m : ℕ)
    (i : Site N) : IntegrableOn (fun y => moveG N g m y i) (torusBox N) :=
  is_tm_integrableOn_box (mvE_moveG_meas hg.meas m i) (B := C₀ / L ^ 2) fun y => by
    rw [abs_of_nonneg (mvE_moveG_bd hg m y i).1]; exact (mvE_moveG_bd hg m y i).2

private theorem mvE_En_int {C₀ L : ℝ} {g : ℝ × ℝ → ℝ} (hg : TorusDensity N C₀ L g) (β : ℝ)
    (S : Matrix (Site N) (Site N) ℂ) (m : ℕ) (b : ℝ) :
    IntegrableOn (fun y => moveEnergy N β g S m b y) (torusBox N) := by
  have e : (fun y => moveEnergy N β g S m b y) =
      fun y => ∑ j, moveG N g m y j * scatAlpha S j * fsE S β b j :=
    funext fun y => movingEnergy_energy_eq β g S m b y
  rw [e]
  exact integrable_finsetSum _ fun j _ => ((mvE_moveG_int hg m j).mul_const _).mul_const _

private theorem mvE_Xi_int {C₀ L : ℝ} {g : ℝ × ℝ → ℝ} (hg : TorusDensity N C₀ L g) (β : ℝ)
    (S : Matrix (Site N) (Site N) ℂ) (m : ℕ) (b : ℝ) :
    IntegrableOn (fun y => moveXiMass N β g S m b y) (torusBox N) :=
  integrable_finsetSum _ fun j _ =>
    (((mvE_moveG_int hg m j).mul_const _).mul_const _).mul_const _

private theorem mvE_Br_int {C₀ L : ℝ} {g : ℝ × ℝ → ℝ} (hg : TorusDensity N C₀ L g) (β : ℝ)
    (S : Matrix (Site N) (Site N) ℂ) (m : ℕ) (b cs : ℝ) :
    IntegrableOn (fun y => moveBroad N β g S m b cs y) (torusBox N) := by
  classical
  refine integrable_finsetSum _ fun j _ => ?_
  by_cases hb : IsBroad S β b cs j
  · simp only [hb, ↓reduceIte]
    exact ((mvE_moveG_int hg m j).mul_const _).mul_const _
  · simp only [hb, ↓reduceIte]
    exact integrable_zero _ _ _

private theorem mvE_alpha_meas {S : X → Matrix (Site N) (Site N) ℂ}
    (hS : ∀ i k, Measurable fun a => S a i k) (i : Site N) :
    Measurable fun a => scatAlpha (S a) i :=
  Finset.measurable_sum _ fun k _ => is_W_meas hS i k

private theorem mvE_fsE_meas {S : X → Matrix (Site N) (Site N) ℂ}
    (hS : ∀ i k, Measurable fun a => S a i k) (β b : ℝ) (i : Site N) :
    Measurable fun a => fsE (S a) β b i :=
  Finset.measurable_sum _ fun k _ => ((is_W_meas hS i k).div (mvE_alpha_meas hS i)).mul_const _

private theorem mvE_fsL_meas {S : X → Matrix (Site N) (Site N) ℂ}
    (hS : ∀ i k, Measurable fun a => S a i k) (β b : ℝ) (i : Site N) :
    Measurable fun a => fsL (S a) β b i :=
  Finset.measurable_sum _ fun k _ => ((is_W_meas hS i k).div (mvE_alpha_meas hS i)).mul_const _

private theorem mvE_En_meas {g : ℝ × ℝ → ℝ} (hg : Measurable g)
    {S : X → Matrix (Site N) (Site N) ℂ} (hS : ∀ i k, Measurable fun a => S a i k) (β : ℝ)
    (m : ℕ) (b : ℝ) :
    Measurable fun p : (ℝ × ℝ) × X => moveEnergy N β g (S p.2) m b p.1 := by
  have e : (fun p : (ℝ × ℝ) × X => moveEnergy N β g (S p.2) m b p.1) =
      fun p => ∑ j, moveG N g m p.1 j * scatAlpha (S p.2) j * fsE (S p.2) β b j :=
    funext fun p => movingEnergy_energy_eq β g (S p.2) m b p.1
  rw [e]
  exact Finset.measurable_sum _ fun j _ => (((mvE_moveG_meas hg m j).comp measurable_fst).mul
    ((mvE_alpha_meas hS j).comp measurable_snd)).mul ((mvE_fsE_meas hS β b j).comp measurable_snd)

private theorem mvE_Br_meas {g : ℝ × ℝ → ℝ} (hg : Measurable g)
    {S : X → Matrix (Site N) (Site N) ℂ} (hS : ∀ i k, Measurable fun a => S a i k) (β : ℝ)
    (m : ℕ) (b cs : ℝ) :
    Measurable fun p : (ℝ × ℝ) × X => moveBroad N β g (S p.2) m b cs p.1 := by
  classical
  refine Finset.measurable_sum _ fun i _ => Measurable.ite ?_ ?_ measurable_const
  · have h1 : Measurable fun p : (ℝ × ℝ) × X => fsE (S p.2) β b i :=
      (mvE_fsE_meas hS β b i).comp measurable_snd
    have h2 : Measurable fun p : (ℝ × ℝ) × X => fsL (S p.2) β b i :=
      (mvE_fsL_meas hS β b i).comp measurable_snd
    exact (measurableSet_lt measurable_const h1).inter
      (measurableSet_le (measurable_const.mul h1.sqrt) h2)
  · exact (((mvE_moveG_meas hg m i).comp measurable_fst).mul
      ((mvE_alpha_meas hS i).comp measurable_snd)).mul ((mvE_fsE_meas hS β b i).comp measurable_snd)

private theorem mvE_Zsel_meas {S : X → Matrix (Site N) (Site N) ℂ}
    (hS : ∀ i k, Measurable fun a => S a i k) (Bs : ℝ) (m : ℕ) (b : ℝ) :
    Measurable fun p : X × (ℝ × ℝ) => testZ (scatW (S p.1))
      (Finset.univ.filter fun j => Bs ^ (100 : ℝ) * (2 : ℝ) ^ (2 * b) ≤ moveRowE N (S p.1) j)
      m p.2 := by
  classical
  have hrow : ∀ j, Measurable fun a => moveRowE N (S a) j := fun j =>
    (Finset.measurable_sum _ fun k _ => (is_W_meas hS j k).mul_const _).div (mvE_alpha_meas hS j)
  have hu : Measurable fun p : X × (ℝ × ℝ) => ∑ i ∈ Finset.univ.filter
      (fun j => Bs ^ (100 : ℝ) * (2 : ℝ) ^ (2 * b) ≤ moveRowE N (S p.1) j),
      rowZ (scatW (S p.1)) (sphereTest N (2 ^ m) p.2) i := by
    simp_rw [Finset.sum_filter]
    exact Finset.measurable_sum _ fun i _ => Measurable.ite
      (measurableSet_le measurable_const ((hrow i).comp measurable_fst)) (is_rowZ_meas hS _ i)
      measurable_const
  exact is_conv_meas (N := N) m (u := fun a y => ∑ i ∈ Finset.univ.filter
    (fun j => Bs ^ (100 : ℝ) * (2 : ℝ) ^ (2 * b) ≤ moveRowE N (S a) j),
    rowZ (scatW (S a)) (sphereTest N (2 ^ m) y) i) hu

private theorem mvE_Cen_meas {g : ℝ × ℝ → ℝ} (hg : Measurable g)
    {S : X → Matrix (Site N) (Site N) ℂ} (hS : ∀ i k, Measurable fun a => S a i k) (Bs : ℝ)
    (m : ℕ) (b : ℝ) :
    Measurable fun p : (ℝ × ℝ) × X => moveCen N Bs g (S p.2) m b p.1 :=
  is_gint_meas (N := N) hg (F := fun a x => testZ (scatW (S a))
    (Finset.univ.filter fun j => Bs ^ (100 : ℝ) * (2 : ℝ) ^ (2 * b) ≤ moveRowE N (S a) j) m x)
    (mvE_Zsel_meas hS Bs m b)

/-- `0 ≤ d_b^ψ ≤ C(N, β, b, g)` at a unitary state. -/
private theorem mvE_En_bd {C₀ L : ℝ} {g : ℝ × ℝ → ℝ} (hg : TorusDensity N C₀ L g) {β : ℝ}
    (hβ : 0 ≤ β) {S : Matrix (Site N) (Site N) ℂ} (hS : S ∈ unitaryGroup (Site N) ℂ) (m : ℕ)
    (b : ℝ) (y : ℝ × ℝ) :
    0 ≤ moveEnergy N β g S m b y ∧ moveEnergy N β g S m b y ≤
      ∑ j : Site N, C₀ / L ^ 2 * 4 * ∑ k : Site N, fsQ β b ‖siteVec N j - siteVec N k‖ := by
  rw [movingEnergy_energy_eq]
  have hBg : 0 ≤ C₀ / L ^ 2 := (hg.nonneg 0).trans (hg.le 0)
  refine ⟨Finset.sum_nonneg fun j _ => mul_nonneg (mul_nonneg (mvE_moveG_bd hg m y j).1
    (mvE_alpha_nonneg S j)) (mvE_fsE_nonneg hβ S b j), Finset.sum_le_sum fun j _ => ?_⟩
  have hE : fsE S β b j ≤ ∑ k : Site N, fsQ β b ‖siteVec N j - siteVec N k‖ :=
    Finset.sum_le_sum fun k _ => by
      have hP : scatP S j k ≤ 1 := div_le_one_of_le₀
        (Finset.single_le_sum (fun k _ => sq_nonneg ‖(S - 1) j k‖) (Finset.mem_univ k))
        (mvE_alpha_nonneg S j)
      exact mul_le_of_le_one_left (mvE_fsQ_nonneg hβ b _) hP
  exact mul_le_mul (mul_le_mul (mvE_moveG_bd hg m y j).2 (is_se_alpha_le hS j)
    (mvE_alpha_nonneg S j) hBg) hE (mvE_fsE_nonneg hβ S b j) (by positivity)

private theorem mvE_Br_bd {β : ℝ} (hβ : 0 ≤ β) {g : ℝ × ℝ → ℝ} (hg : ∀ z, 0 ≤ g z)
    (S : Matrix (Site N) (Site N) ℂ) (m : ℕ) (b cs : ℝ) (y : ℝ × ℝ) :
    0 ≤ moveBroad N β g S m b cs y ∧ moveBroad N β g S m b cs y ≤ moveEnergy N β g S m b y := by
  classical
  rw [movingEnergy_energy_eq]
  have h0 : ∀ j, 0 ≤ moveG N g m y j * scatAlpha S j * fsE S β b j := fun j =>
    mul_nonneg (mul_nonneg (mvE_moveG_nonneg hg m y j) (mvE_alpha_nonneg S j))
      (mvE_fsE_nonneg hβ S b j)
  refine ⟨Finset.sum_nonneg fun j _ => ?_, Finset.sum_le_sum fun j _ => ?_⟩
  · split_ifs
    · exact h0 j
    · exact le_rfl
  · split_ifs
    · exact le_rfl
    · exact h0 j

end Funcs

/-! ### The copy reflections and the angular weights -/

section Weights

variable {ι : Type*} [DecidableEq ι] {ncp : ℕ}

private theorem mvE_openCount_le (A : Finset (ι × Fin ncp)) (i : ι) : openCount A i ≤ ncp := by
  unfold openCount
  exact (Finset.card_filter_le _ _).trans (by simp)

private theorem mvE_beta_nonneg {τ : ℝ} (hτ1 : τ ≤ 1) : 0 ≤ copyBeta τ ncp :=
  div_nonneg (by linarith) (Nat.cast_nonneg _)

private theorem mvE_copyT_nonneg {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1)
    (A : Finset (ι × Fin ncp)) (i : ι) : 0 ≤ copyT τ A i :=
  add_nonneg hτ0 (mul_nonneg (mvE_beta_nonneg hτ1) (Nat.cast_nonneg _))

private theorem mvE_copyP_nonneg {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1)
    (A : Finset (ι × Fin ncp)) (i : ι) : 0 ≤ copyP τ A i :=
  div_nonneg (mvE_beta_nonneg hτ1) (mvE_copyT_nonneg hτ0 hτ1 A i)

private theorem mvE_copyOmega_mem {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ ≤ 1)
    (A : Finset (ι × Fin ncp)) (i : ι) : 0 ≤ copyOmega τ A i ∧ copyOmega τ A i ≤ 1 := by
  have hβ : 0 ≤ copyBeta τ ncp := mvE_beta_nonneg hτ1
  have hn := Nat.cast_nonneg (α := ℝ) (openCount A i)
  have ht : 0 < copyT τ A i := by
    have := mul_nonneg hβ hn
    unfold copyT; linarith
  refine ⟨mul_nonneg hn (div_nonneg hβ ht.le), ?_⟩
  unfold copyOmega copyP
  rw [mul_div_assoc', div_le_one ht]
  unfold copyT
  linarith

private theorem mvE_copyP_bounds (hncp : 0 < ncp) {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1)
    (A : Finset (ι × Fin ncp)) (i : ι) (hn : 0 < openCount A i) :
    0 < copyP τ A i ∧ copyP τ A i < 1 := by
  have hn0 : (0 : ℝ) < ncp := by exact_mod_cast hncp
  have hβ : 0 < copyBeta τ ncp := div_pos (by linarith) hn0
  have hk1 : (1 : ℝ) ≤ openCount A i := by exact_mod_cast hn
  have htβ : τ + copyBeta τ ncp ≤ copyT τ A i := by
    unfold copyT
    nlinarith
  have ht0 : 0 < copyT τ A i := by linarith
  refine ⟨div_pos hβ ht0, ?_⟩
  rw [copyP, div_lt_one ht0]; linarith

private theorem mvE_pp_ge (hncp : 0 < ncp) {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1)
    (A : Finset (ι × Fin ncp)) (i : ι) (hn : 0 < openCount A i) :
    copyBeta τ ncp * τ ≤ copyP τ A i * (1 - copyP τ A i) := by
  have hn0 : (0 : ℝ) < ncp := by exact_mod_cast hncp
  have hβ : 0 < copyBeta τ ncp := div_pos (by linarith) hn0
  have hβn : copyBeta τ ncp * ncp = 1 - τ := by unfold copyBeta; field_simp
  have hk1 : (1 : ℝ) ≤ openCount A i := by exact_mod_cast hn
  have hkn : (openCount A i : ℝ) ≤ ncp := by exact_mod_cast mvE_openCount_le A i
  set t := copyT τ A i with htdef
  have hte : t = τ + copyBeta τ ncp * openCount A i := by rw [htdef]; unfold copyT; ring
  have ht1 : t ≤ 1 := by
    rw [hte]; nlinarith
  have htβ : τ ≤ t - copyBeta τ ncp := by rw [hte]; nlinarith
  have ht0 : 0 < t := by linarith
  have hpe : copyP τ A i * (1 - copyP τ A i) = copyBeta τ ncp * (t - copyBeta τ ncp) / t ^ 2 := by
    unfold copyP
    rw [← htdef]
    field_simp
  rw [hpe, le_div_iff₀ (by positivity)]
  have h1 : t ^ 2 ≤ 1 := by nlinarith
  have h2 : copyBeta τ ncp * τ ≤ copyBeta τ ncp * (t - copyBeta τ ncp) :=
    mul_le_mul_of_nonneg_left htβ hβ.le
  nlinarith [mul_pos hβ hτ0]

private theorem mvE_row_sum {κ : Type*} [Fintype κ] [DecidableEq κ] {S : Matrix κ κ ℂ}
    (hS : S ∈ unitaryGroup κ ℂ) (i : κ) : ∑ j, ‖S i j‖ ^ 2 = 1 := by
  have h := congrFun (congrFun (Matrix.mem_unitaryGroup_iff.mp hS) i) i
  simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply_eq] at h
  have h1 : ∀ j, S i j * star (S i j) = ((‖S i j‖ ^ 2 : ℝ) : ℂ) := fun j => by
    rw [Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
  simp only [h1] at h
  exact_mod_cast h

private theorem mvE_alpha_eq {κ : Type*} [Fintype κ] [DecidableEq κ] {S : Matrix κ κ ℂ}
    (hS : S ∈ unitaryGroup κ ℂ) (i : κ) : scatAlpha S i = 2 * (1 - (S i i).re) := by
  unfold scatAlpha scatW
  have hrow := mvE_row_sum hS i
  have hterm : ∀ j, ‖(S - 1) i j‖ ^ 2 =
      ‖S i j‖ ^ 2 - 2 * (if i = j then (S i j).re else 0) + (if i = j then 1 else 0) := by
    intro j
    rw [Matrix.sub_apply, Matrix.one_apply, Complex.sq_norm, Complex.sq_norm]
    by_cases h : i = j
    · simp only [h, ite_true, Complex.normSq_apply, Complex.sub_re, Complex.one_re,
        Complex.sub_im, Complex.one_im]
      ring
    · simp [h]
  simp only [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, hrow]
  ring

private theorem mvE_diag_le {κ : Type*} [Fintype κ] [DecidableEq κ] {S : Matrix κ κ ℂ}
    (hS : S ∈ unitaryGroup κ ℂ) (i : κ) : ‖S i i‖ ≤ 1 := by
  have hrow := mvE_row_sum hS i
  have h : ‖S i i‖ ^ 2 ≤ 1 := by
    rw [← hrow]
    exact Finset.single_le_sum (f := fun j => ‖S i j‖ ^ 2) (fun j _ => sq_nonneg _)
      (Finset.mem_univ i)
  nlinarith [norm_nonneg (S i i)]

private theorem mvE_closeMean_le {ν : Measure ℝ} [IsProbabilityMeasure ν] {β : ℝ}
    (hβ : 0 < β) {b : ℂ} (hb : ‖b‖ < 1) : ‖closeMean ν β b‖ ≤ 1 / (1 - ‖b‖) := by
  have hb' : ¬ ‖b‖ = 1 := hb.ne
  simp only [closeMean, hb', ↓reduceIte]
  have hpt : ∀ y, ‖closeGamma b (closePhase β y)‖ ≤ 1 / (1 - ‖b‖) := by
    intro y
    have hz := norm_closePhase hβ y
    have hden : 1 - ‖b‖ ≤ ‖1 - b * closePhase β y‖ := by
      have := norm_sub_norm_le (1 : ℂ) (b * closePhase β y)
      rw [norm_one, norm_mul, hz, mul_one] at this
      linarith
    have hpos : 0 < 1 - ‖b‖ := by linarith
    rw [closeGamma, norm_div, hz]
    exact one_div_le_one_div_of_le hpos hden
  have := norm_integral_le_of_norm_le_const (μ := ν) (ae_of_all _ hpt)
  rwa [probReal_univ, mul_one] at this

/-- `‖μ‖ α_i ≤ 2/(p(1 − p))` for the copy reflection `1 + p(S_ii − 1)` of a unitary `S`. -/
private theorem mvE_mean_alpha_le {κ : Type*} [Fintype κ] [DecidableEq κ] {S : Matrix κ κ ℂ}
    (hS : S ∈ unitaryGroup κ ℂ) (i : κ) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] {β : ℝ} (hβ : 0 < β) :
    ‖closeMean ν β (1 + (p : ℂ) * (S - 1) i i)‖ * scatAlpha S i ≤ 2 / (p * (1 - p)) := by
  have hd := mvE_alpha_eq hS i
  have hs := mvE_diag_le hS i
  have hpp : 0 < p * (1 - p) := mul_pos hp0 (by linarith)
  have hR : 0 < 2 / (p * (1 - p)) := by positivity
  have hα0 : 0 ≤ scatAlpha S i := Finset.sum_nonneg fun j _ => sq_nonneg _
  set s := S i i with hsdef
  have hre : s.re ≤ 1 := (Complex.re_le_norm s).trans hs
  rcases eq_or_lt_of_le hre with heq | hlt
  · have : scatAlpha S i = 0 := by rw [hd, heq]; ring
    rw [this, mul_zero]
    exact hR.le
  set b : ℂ := 1 + (p : ℂ) * (S - 1) i i with hbdef
  have hb : b = (1 - p : ℝ) + (p : ℂ) * s := by
    rw [hbdef, Matrix.sub_apply, Matrix.one_apply_eq, ← hsdef]
    push_cast; ring
  have hbsq : 2 * p * (1 - p) * (1 - s.re) ≤ 1 - ‖b‖ ^ 2 := by
    have hsn : s.re ^ 2 + s.im ^ 2 ≤ 1 := by
      have := sq_le_one_iff₀ (norm_nonneg s) |>.2 hs
      rwa [Complex.sq_norm, Complex.normSq_apply, ← sq, ← sq] at this
    rw [hb, Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
      Complex.add_im, Complex.mul_im, zero_mul, sub_zero, add_zero, zero_add]
    nlinarith [mul_nonneg hp0.le hp0.le]
  have h1s : 0 < 1 - s.re := by linarith
  have h1p : 0 < 1 - p := by linarith
  have hpos : 0 < 1 - ‖b‖ ^ 2 := lt_of_lt_of_le (by positivity) hbsq
  have hb1 : ‖b‖ < 1 := by
    have := norm_nonneg b
    nlinarith
  have hμ := mvE_closeMean_le (ν := ν) hβ hb1
  have h2 : 1 / (1 - ‖b‖) ≤ 2 / (1 - ‖b‖ ^ 2) := by
    rw [div_le_div_iff₀ (by linarith) hpos]
    nlinarith [norm_nonneg b]
  have h3 : 2 / (1 - ‖b‖ ^ 2) ≤ 2 / (2 * p * (1 - p) * (1 - s.re)) :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) hbsq
  calc ‖closeMean ν β b‖ * scatAlpha S i
      ≤ (2 / (2 * p * (1 - p) * (1 - s.re))) * (2 * (1 - s.re)) := by
        rw [hd]
        exact mul_le_mul (hμ.trans (h2.trans h3)) le_rfl (by linarith) (by positivity)
    _ = 2 / (p * (1 - p)) := by
        field_simp

private theorem mvE_E_le {N : ℕ} [NeZero N] {S : Matrix (Site N) (Site N) ℂ} {η : Site N → ℝ}
    (hη : ∀ i, 0 ≤ η i) {n : ℕ} (hn : (2 : ℝ) ^ n ≤ N) (x : ℝ × ℝ) :
    0 ≤ testE (scatW S) η n x ∧
      testE (scatW S) η n x ≤ 64 * ∑ i, η i * scatAlpha S i := by
  have hR : (0 : ℝ) < 2 ^ n := by positivity
  refine ⟨is_E_nonneg hη n x, ?_⟩
  have hb : ∀ y, ∑ i, η i * rowEn (scatW S) (sphereTest N (2 ^ n) y) i ≤
      64 * ∑ i, η i * scatAlpha S i := fun y => by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have := mul_le_mul_of_nonneg_left (is_rowEn_le (S := S) hR hn y i) (hη i)
    linarith
  have huc : Continuous fun y => ∑ i, η i * rowEn (scatW S) (sphereTest N (2 ^ n) y) i :=
    continuous_finsetSum _ fun i _ => continuous_const.mul (is_sd_rowEn_cont _ _ i)
  have := is_se_convPrev_mono N huc continuous_const hb n x
  unfold testE
  rwa [is_convPrev_const] at this

end Weights

/-! ### The angular weights of the experiment -/

section Eta

variable (e : Removal) [e.IsRegular]

omit [e.IsRegular] in
private theorem mvE_eta_nonneg (hτ0 : 0 < e.τ) (hτ1 : e.τ < 1) (w : e.Ω) (A : Finset (Fin e.m))
    (y : Fin e.m → ℝ) (i : Site e.N) : 0 ≤ initialSelected_eta e w A y i := by
  have h1 := (mvE_copyOmega_mem hτ0 hτ1.le (e.closed A) i).2
  have h2 := mvE_copyP_nonneg hτ0.le hτ1.le (e.closed A) i
  unfold initialSelected_eta
  have := norm_nonneg (e.copyMean w A y i)
  linarith

private theorem mvE_eta_meas [SFinite e.shift] (A : Finset (Fin e.m)) (i : Site e.N) :
    Measurable fun p : e.Ω × (Fin e.m → ℝ) => initialSelected_eta e p.1 A p.2 i := by
  have hμ : Measurable fun p : e.Ω × (Fin e.m → ℝ) => e.copyMean p.1 A p.2 i := by
    unfold Removal.copyMean
    split_ifs
    · refine (Anderson2D.Comparison.angularTorus_closeMean_meas e.shift _).comp ?_
      exact measurable_const.add (measurable_const.mul
        ((initialSelected_state_meas e A i i).sub measurable_const))
    · exact measurable_const
  exact ((hμ.norm.add measurable_const).sub measurable_const).add measurable_const

/-- `η_i α_i` is bounded at a sample with nonnegative strengths when `n_cp τ ≥ 1`. -/
private theorem mvE_eta_alpha_le [IsProbabilityMeasure e.shift] (hτ0 : 0 < e.τ)
    (hτ1 : e.τ < 1) (hncp : 0 < e.ncp) (hp : 1 ≤ (e.ncp : ℝ) * e.τ) {w : e.Ω}
    (hw : ∀ x, 0 ≤ e.str w x) (A : Finset (Fin e.m)) (y : Fin e.m → ℝ) (i : Site e.N) :
    initialSelected_eta e w A y i * scatAlpha (e.state w A y) i ≤
      2 / (copyBeta e.τ e.ncp * e.τ) + 8 := by
  have hS := initialSelected_state_unit' e hw hτ0 hτ1.le A y
  have hβ : 0 < copyBeta e.τ e.ncp := div_pos (by linarith) (by exact_mod_cast hncp)
  have hω := mvE_copyOmega_mem (ncp := e.ncp) hτ0 hτ1.le (e.closed A) i
  have hp0 := mvE_copyP_nonneg (ncp := e.ncp) hτ0.le hτ1.le (e.closed A) i
  have hp1 : copyP e.τ (e.closed A) i ≤ 1 := by
    refine (copyP_le hτ0 hτ1.le hncp (e.closed A) i).trans ?_
    rw [div_le_one (by positivity)]
    exact hp
  have hα0 : 0 ≤ scatAlpha (e.state w A y) i := Finset.sum_nonneg fun j _ => sq_nonneg _
  have hα4 := is_se_alpha_le hS i
  have hB0 : 0 ≤ 2 / (copyBeta e.τ e.ncp * e.τ) := by
    have := mul_pos hβ hτ0
    positivity
  have hmu : ‖e.copyMean w A y i‖ * scatAlpha (e.state w A y) i ≤
      2 / (copyBeta e.τ e.ncp * e.τ) := by
    unfold Removal.copyMean
    split_ifs with hn
    · obtain ⟨hq0, hq1⟩ := mvE_copyP_bounds hncp hτ0 hτ1 (e.closed A) i hn
      have hpp := mvE_pp_ge hncp hτ0 hτ1 (e.closed A) i hn
      refine (mvE_mean_alpha_le hS i hq0 hq1 e.shift hβ).trans ?_
      have := mul_pos hβ hτ0
      exact div_le_div_of_nonneg_left (by norm_num) this hpp
    · simp only [norm_zero, zero_mul]; exact hB0
  have h2 : 1 - copyOmega e.τ (e.closed A) i + copyP e.τ (e.closed A) i ≤ 2 := by
    linarith [hω.1]
  have h2' : (1 - copyOmega e.τ (e.closed A) i + copyP e.τ (e.closed A) i) *
      scatAlpha (e.state w A y) i ≤ 2 * 4 :=
    mul_le_mul h2 hα4 hα0 (by norm_num)
  unfold initialSelected_eta
  nlinarith

/-- A pointwise bound for the angular test `E_m` at a sample with nonnegative strengths. -/
private theorem mvE_E_pt [IsProbabilityMeasure e.shift] (hτ0 : 0 < e.τ) (hτ1 : e.τ < 1)
    (hncp : 0 < e.ncp) (hp : 1 ≤ (e.ncp : ℝ) * e.τ) {w : e.Ω} (hw : ∀ x, 0 ≤ e.str w x) {m : ℕ}
    (hm : (2 : ℝ) ^ m ≤ e.N) (A : Finset (Fin e.m)) (y : Fin e.m → ℝ) (x : ℝ × ℝ) :
    0 ≤ testE (scatW (e.state w A y)) (initialSelected_eta e w A y) m x ∧
      testE (scatW (e.state w A y)) (initialSelected_eta e w A y) m x ≤
        64 * ((e.N : ℝ) ^ 2 * (2 / (copyBeta e.τ e.ncp * e.τ) + 8)) := by
  have h := mvE_E_le (S := e.state w A y) (η := initialSelected_eta e w A y)
    (fun i => mvE_eta_nonneg e hτ0 hτ1 w A y i) hm x
  refine ⟨h.1, h.2.trans ?_⟩
  have hsum : ∑ i, initialSelected_eta e w A y i * scatAlpha (e.state w A y) i ≤
      ∑ _i : Site e.N, (2 / (copyBeta e.τ e.ncp * e.τ) + 8) :=
    Finset.sum_le_sum fun i _ => mvE_eta_alpha_le e hτ0 hτ1 hncp hp hw A y i
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, ZMod.card, nsmul_eq_mul] at hsum
  push_cast at hsum
  nlinarith

end Eta

/-! ### The averaged tests of the experiment: measurability and bounds -/

section Tests

variable (e : Removal) [e.IsRegular]

omit [e.IsRegular] in
private theorem mvE_grid_meas2 {n : ℕ} {Z : Type*} [MeasurableSpace Z]
    {G : Z → e.Ω → Finset (Fin e.m) → (Fin e.m → ℝ) → ℝ}
    (hG : ∀ A, Measurable fun p : Z × (e.Ω × (Fin e.m → ℝ)) => G p.1 p.2.1 A p.2.2)
    (k : ℕ) :
    Measurable fun p : Z × e.GridΩ n => G p.1 p.2.1 (clockRung p.2.2 k) (clockY p.2.2 k) := by
  have hY : Measurable fun ω : e.GridΩ n => clockY ω.2 k := by
    refine Measurable.of_eval fun a => ?_
    exact e.grid_measurable (G := fun _ _ y => y a)
      (fun _ => (measurable_pi_apply a).comp measurable_snd) k
  have hR : ∀ A : Finset (Fin e.m), MeasurableSet {ω : e.GridΩ n | clockRung ω.2 k = A} := by
    intro A
    have h : Measurable fun ω : e.GridΩ n => if clockRung ω.2 k = A then (1 : ℝ) else 0 :=
      e.grid_measurable (G := fun _ B _ => if B = A then (1 : ℝ) else 0)
        (fun _ => measurable_const) k
    have he : {ω : e.GridΩ n | clockRung ω.2 k = A} =
        (fun ω : e.GridΩ n => if clockRung ω.2 k = A then (1 : ℝ) else 0) ⁻¹' {1} := by
      ext ω
      by_cases hω : clockRung ω.2 k = A <;> simp [hω]
    rw [he]
    exact h (measurableSet_singleton (1 : ℝ))
  have hsum : (fun p : Z × e.GridΩ n => G p.1 p.2.1 (clockRung p.2.2 k) (clockY p.2.2 k)) =
      fun p => ∑ A : Finset (Fin e.m),
        if clockRung p.2.2 k = A then G p.1 p.2.1 A (clockY p.2.2 k) else 0 := by
    funext p
    simp
  rw [hsum]
  refine Finset.measurable_sum _ fun A _ => ?_
  exact Measurable.ite (measurable_snd (hR A))
    ((hG A).comp (measurable_fst.prodMk
      ((measurable_fst.comp measurable_snd).prodMk (hY.comp measurable_snd))))
    measurable_const

private theorem mvE_Phi_meas {g : ℝ × ℝ → ℝ} (hg : Measurable g) (m : ℕ)
    (A : Finset (Fin e.m)) :
    Measurable fun q : (ℝ × ℝ) × (e.Ω × (Fin e.m → ℝ)) =>
      initialSelected_phi e g m q.1 q.2.1 A q.2.2 :=
  is_gint_meas (N := e.N) (X := e.Ω × (Fin e.m → ℝ)) hg
    (F := fun a x => testQ (scatW (e.state a.1 A a.2)) m x)
    (is_Q_meas (N := e.N) (X := e.Ω × (Fin e.m → ℝ))
      (S := fun a => e.state a.1 A a.2) (fun i k => initialSelected_state_meas e A i k) m)

private theorem mvE_Zbar_meas {g : ℝ × ℝ → ℝ} (hg : Measurable g) (m : ℕ)
    (A : Finset (Fin e.m)) :
    Measurable fun q : (ℝ × ℝ) × (e.Ω × (Fin e.m → ℝ)) =>
      initialSelected_zbar e g m q.1 q.2.1 A q.2.2 :=
  is_gint_meas (N := e.N) (X := e.Ω × (Fin e.m → ℝ)) hg
    (F := fun a x => testZ (scatW (e.state a.1 A a.2)) Finset.univ m x)
    (is_Z_meas (N := e.N) (X := e.Ω × (Fin e.m → ℝ))
      (S := fun a => e.state a.1 A a.2) (fun i k => initialSelected_state_meas e A i k) m)

private theorem mvE_Ebar_meas [SFinite e.shift] {g : ℝ × ℝ → ℝ} (hg : Measurable g) (m : ℕ)
    (A : Finset (Fin e.m)) :
    Measurable fun q : (ℝ × ℝ) × (e.Ω × (Fin e.m → ℝ)) =>
      initialSelected_ebar e g m q.1 q.2.1 A q.2.2 :=
  is_gint_meas (N := e.N) (X := e.Ω × (Fin e.m → ℝ)) hg
    (F := fun a x => testE (scatW (e.state a.1 A a.2)) (initialSelected_eta e a.1 A a.2) m x)
    (is_E_meas (N := e.N) (X := e.Ω × (Fin e.m → ℝ))
      (S := fun a => e.state a.1 A a.2) (fun i k => initialSelected_state_meas e A i k)
      (η := fun a => initialSelected_eta e a.1 A a.2) (fun i => mvE_eta_meas e A i) m)

private theorem mvE_gen_meas [IsProbabilityMeasure e.shift] {g : ℝ × ℝ → ℝ} (hg : Measurable g)
    (m : ℕ) (A : Finset (Fin e.m)) :
    Measurable fun q : (ℝ × ℝ) × (e.Ω × (Fin e.m → ℝ)) =>
      clockGen (fun _ => e.shift) (fun A' y'' _ => initialSelected_phi e g m q.1 q.2.1 A' y'') A
          q.2.2 0 := by
  unfold clockGen
  refine Finset.measurable_sum _ fun a _ => ?_
  have hup : Measurable fun r : ((ℝ × ℝ) × (e.Ω × (Fin e.m → ℝ))) × ℝ =>
      (r.1.1, (r.1.2.1, Function.update r.1.2.2 a r.2)) := by
    have h1 : Measurable fun r : ((ℝ × ℝ) × (e.Ω × (Fin e.m → ℝ))) × ℝ =>
        Function.update r.1.2.2 a r.2 :=
      (measurable_update' (a := a)).comp (measurable_fst.snd.snd.prodMk measurable_snd)
    exact measurable_fst.fst.prodMk ((measurable_fst.snd.fst).prodMk h1)
  have hF : Measurable fun r : ((ℝ × ℝ) × (e.Ω × (Fin e.m → ℝ))) × ℝ =>
      initialSelected_phi e g m r.1.1 r.1.2.1 (insert a A) (Function.update r.1.2.2 a r.2) -
        initialSelected_phi e g m r.1.1 r.1.2.1 A r.1.2.2 := by
    have h1 := (mvE_Phi_meas e hg m (insert a A)).comp hup
    have hfst : Measurable fun r : ((ℝ × ℝ) × (e.Ω × (Fin e.m → ℝ))) × ℝ => r.1 :=
      measurable_fst
    have h2 := (mvE_Phi_meas e hg m A).comp hfst
    exact h1.sub h2
  exact (hF.stronglyMeasurable.integral_prod_right' (ν := e.shift)).measurable

private theorem mvE_nodePhi_meas {ng : ℕ} {g : ℝ × ℝ → ℝ} (hg : Measurable g) (m k : ℕ) :
    Measurable (initialSelected_nodePhi (ng := ng) e g m k) :=
  mvE_grid_meas2 e (G := fun y0 w A y' => initialSelected_phi e g m y0 w A y')
    (mvE_Phi_meas e hg m) k

private theorem mvE_nodeZ_meas {ng : ℕ} {g : ℝ × ℝ → ℝ} (hg : Measurable g) (m k : ℕ) :
    Measurable (initialSelected_nodeZ (ng := ng) e g m k) :=
  mvE_grid_meas2 e (G := fun y0 w A y' => initialSelected_zbar e g m y0 w A y')
    (mvE_Zbar_meas e hg m) k

private theorem mvE_nodeE_meas [SFinite e.shift] {ng : ℕ} {g : ℝ × ℝ → ℝ} (hg : Measurable g)
    (m k : ℕ) : Measurable (initialSelected_nodeE (ng := ng) e g m k) :=
  mvE_grid_meas2 e (G := fun y0 w A y' => initialSelected_ebar e g m y0 w A y')
    (mvE_Ebar_meas e hg m) k

private theorem mvE_mart_meas [IsProbabilityMeasure e.shift] {ng : ℕ} (gr : GridNodes ng)
    {g : ℝ × ℝ → ℝ} (hg : Measurable g) (m jt : ℕ) :
    Measurable fun p : (ℝ × ℝ) × e.GridΩ ng =>
      e.gridMart gr (fun _ ω A y' => initialSelected_phi e g m p.1 ω.1 A y') jt p.2 := by
  unfold Removal.gridMart
  refine Finset.measurable_sum _ fun k _ => ?_
  have hgen : Measurable fun p : (ℝ × ℝ) × e.GridΩ ng =>
      clockGen (fun _ => e.shift) (fun A' y'' _ => initialSelected_phi e g m p.1 p.2.1 A' y'')
        (clockRung p.2.2 k) (clockY p.2.2 k) 0 :=
    mvE_grid_meas2 e (G := fun y0 w A y' =>
      clockGen (fun _ => e.shift) (fun A' y'' _ => initialSelected_phi e g m y0 w A' y'') A y' 0)
      (mvE_gen_meas e hg m) k
  exact (((mvE_nodePhi_meas e hg m (k + 1)).sub (mvE_nodePhi_meas e hg m k)).sub
    (measurable_const.mul hgen))

omit [e.IsRegular] in
/-- The generator of a bounded functional is bounded. -/
private theorem mvE_clockGen_bound [IsProbabilityMeasure e.shift]
    {F : Finset (Fin e.m) → (Fin e.m → ℝ) → ℝ} {B : ℝ}
    (hF : ∀ A y, |F A y| ≤ B) (A : Finset (Fin e.m)) (y : Fin e.m → ℝ) :
    |clockGen (fun _ => e.shift) (fun A y _ => F A y) A y 0| ≤ e.m * (2 * B) := by
  unfold clockGen
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hB : 0 ≤ B := (abs_nonneg _).trans (hF A y)
  have h1 : ∀ a ∈ Aᶜ, |∫ z, (F (insert a A) (Function.update y a z) - F A y) ∂e.shift| ≤ 2 * B :=
    fun a _ => by
      have := norm_integral_le_of_norm_le_const (μ := e.shift)
        (f := fun z => F (insert a A) (Function.update y a z) - F A y) (C := 2 * B)
        (ae_of_all _ fun z => by
          rw [Real.norm_eq_abs]
          calc |F (insert a A) (Function.update y a z) - F A y|
              ≤ |F (insert a A) (Function.update y a z)| + |F A y| := abs_sub _ _
            _ ≤ B + B := add_le_add (hF _ _) (hF _ _)
            _ = 2 * B := by ring)
      rw [probReal_univ, mul_one, Real.norm_eq_abs] at this
      exact this
  refine (Finset.sum_le_sum h1).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (by linarith)
  have : (Aᶜ).card ≤ e.m := by
    calc (Aᶜ).card ≤ (Finset.univ : Finset (Fin e.m)).card := Finset.card_le_univ _
      _ = e.m := by simp
  exact_mod_cast this

omit [e.IsRegular] in
private theorem mvE_gaverage_le {C₀ L : ℝ} {g : ℝ × ℝ → ℝ} (hg : TorusDensity e.N C₀ L g)
    {f : ℝ × ℝ → ℝ} (hf : Measurable f) {B : ℝ} (hf0 : ∀ x, 0 ≤ f x) (hfB : ∀ x, f x ≤ B)
    (y0 : ℝ × ℝ) :
    0 ≤ ∫ x in torusBox e.N, g (y0 - x) * f x ∧
      ∫ x in torusBox e.N, g (y0 - x) * f x ≤ B := by
  have hfin := is_tm_box_finite e.N
  have hB : 0 ≤ B := (hf0 0).trans (hfB 0)
  have hgm : Measurable fun x : ℝ × ℝ => g (y0 - x) :=
    hg.meas.comp (measurable_const.sub measurable_id)
  have hBg : 0 ≤ C₀ / L ^ 2 := le_trans (hg.nonneg 0) (hg.le 0)
  refine ⟨setIntegral_nonneg (is_tm_box_meas e.N) fun x _ => mul_nonneg (hg.nonneg _) (hf0 x), ?_⟩
  have hi : IntegrableOn (fun x => g (y0 - x) * f x) (torusBox e.N) :=
    is_tm_integrableOn_box (hgm.mul hf) (B := C₀ / L ^ 2 * B) fun x => by
      rw [abs_of_nonneg (mul_nonneg (hg.nonneg _) (hf0 x))]
      exact mul_le_mul (hg.le _) (hfB x) (hf0 x) hBg
  have hi2 : IntegrableOn (fun x => g (y0 - x) * B) (torusBox e.N) :=
    is_tm_integrableOn_box (hgm.mul measurable_const) (B := C₀ / L ^ 2 * B) fun x => by
      rw [abs_of_nonneg (mul_nonneg (hg.nonneg _) hB)]
      exact mul_le_mul_of_nonneg_right (hg.le _) hB
  calc ∫ x in torusBox e.N, g (y0 - x) * f x ≤ ∫ x in torusBox e.N, g (y0 - x) * B :=
        setIntegral_mono_on hi hi2 (is_tm_box_meas e.N) fun x _ =>
          mul_le_mul_of_nonneg_left (hfB x) (hg.nonneg _)
    _ = B := by rw [integral_mul_const, is_tm_dens_flip hg y0, one_mul]

private theorem mvE_Phi_bound {C₀ L : ℝ} {g : ℝ × ℝ → ℝ} (hg : TorusDensity e.N C₀ L g)
    (hτ0 : 0 < e.τ) (hτ1 : e.τ < 1) {w : e.Ω} (hw : ∀ x, 0 ≤ e.str w x) {m : ℕ}
    (hm : (2 : ℝ) ^ m ≤ e.N) (A : Finset (Fin e.m)) (y : Fin e.m → ℝ) (y0 : ℝ × ℝ) :
    0 ≤ initialSelected_phi e g m y0 w A y ∧
      initialSelected_phi e g m y0 w A y ≤ 256 * (e.N : ℝ) ^ 2 := by
  have hU := initialSelected_state_unit' e hw hτ0 hτ1.le A y
  have hQm : Measurable fun x => testQ (scatW (e.state w A y)) m x :=
    (is_Q_meas (X := Unit) (N := e.N) (S := fun _ => e.state w A y)
      (fun i k => measurable_const) m).comp (f := fun x : ℝ × ℝ => ((), x))
      (measurable_const.prodMk measurable_id)
  exact mvE_gaverage_le e hg hQm (fun x => (is_Q_bound hU hm x).1)
    (fun x => (is_Q_bound hU hm x).2) y0

private theorem mvE_Zbar_bound {C₀ L : ℝ} {g : ℝ × ℝ → ℝ} (hg : TorusDensity e.N C₀ L g)
    (hτ0 : 0 < e.τ) (hτ1 : e.τ < 1) {w : e.Ω} (hw : ∀ x, 0 ≤ e.str w x) {m : ℕ}
    (hm : (2 : ℝ) ^ m ≤ e.N) (A : Finset (Fin e.m)) (y : Fin e.m → ℝ) (y0 : ℝ × ℝ) :
    0 ≤ initialSelected_zbar e g m y0 w A y ∧
      initialSelected_zbar e g m y0 w A y ≤ 256 * (e.N : ℝ) ^ 2 := by
  have hU := initialSelected_state_unit' e hw hτ0 hτ1.le A y
  have hZm : Measurable fun x => testZ (scatW (e.state w A y)) Finset.univ m x :=
    (is_Z_meas (X := Unit) (N := e.N) (S := fun _ => e.state w A y)
      (fun i k => measurable_const) m).comp (f := fun x : ℝ × ℝ => ((), x))
      (measurable_const.prodMk measurable_id)
  exact mvE_gaverage_le e hg hZm (fun x => (is_Z_bound hU hm x).1)
    (fun x => (is_Z_bound hU hm x).2) y0

private theorem mvE_Ebar_bound [IsProbabilityMeasure e.shift] {C₀ L : ℝ} {g : ℝ × ℝ → ℝ}
    (hg : TorusDensity e.N C₀ L g) (hτ0 : 0 < e.τ) (hτ1 : e.τ < 1) (hncp : 0 < e.ncp)
    (hp : 1 ≤ (e.ncp : ℝ) * e.τ) {w : e.Ω} (hw : ∀ x, 0 ≤ e.str w x) {m : ℕ}
    (hm : (2 : ℝ) ^ m ≤ e.N) (A : Finset (Fin e.m)) (y : Fin e.m → ℝ) (y0 : ℝ × ℝ) :
    0 ≤ initialSelected_ebar e g m y0 w A y ∧
      initialSelected_ebar e g m y0 w A y ≤
        64 * ((e.N : ℝ) ^ 2 * (2 / (copyBeta e.τ e.ncp * e.τ) + 8)) := by
  have hEm : Measurable fun x =>
      testE (scatW (e.state w A y)) (initialSelected_eta e w A y) m x :=
    (is_E_meas (X := Unit) (N := e.N) (S := fun _ => e.state w A y)
      (fun i k => measurable_const) (η := fun _ => initialSelected_eta e w A y)
      (fun i => measurable_const) m).comp (f := fun x : ℝ × ℝ => ((), x))
      (measurable_const.prodMk measurable_id)
  exact mvE_gaverage_le e hg hEm (fun x => (mvE_E_pt e hτ0 hτ1 hncp hp hw hm A y x).1)
    (fun x => (mvE_E_pt e hτ0 hτ1 hncp hp hw hm A y x).2) y0

/-- The compensator of the `g`-averaged sphere test is bounded at a good sample. -/
private theorem mvE_mart_bound [IsProbabilityMeasure e.shift] {C₀ L : ℝ} {g : ℝ × ℝ → ℝ}
    (hg : TorusDensity e.N C₀ L g) (hτ0 : 0 < e.τ) (hτ1 : e.τ < 1) {w : e.Ω}
    (hw : ∀ x, 0 ≤ e.str w x) {m : ℕ} (hm : (2 : ℝ) ^ m ≤ e.N) {ng : ℕ} (gr : GridNodes ng)
    (jt : ℕ) (c : ClockSpace (Fin 1) ng e.m) (y0 : ℝ × ℝ) :
    |e.gridMart gr (fun _ ω A y' => initialSelected_phi e g m y0 ω.1 A y') jt (w, c)| ≤
      ∑ k ∈ Finset.range jt, (2 * (256 * (e.N : ℝ) ^ 2) +
        clockStep gr k * (e.m * (2 * (256 * (e.N : ℝ) ^ 2)))) := by
  unfold Removal.gridMart
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  have hb : ∀ A y, |initialSelected_phi e g m y0 w A y| ≤ 256 * (e.N : ℝ) ^ 2 := fun A y => by
    have := mvE_Phi_bound e hg hτ0 hτ1 hw hm A y y0
    rw [abs_of_nonneg this.1]; exact this.2
  have hgen := mvE_clockGen_bound e (F := fun A y => initialSelected_phi e g m y0 w A y) hb
    (clockRung c k) (clockY c k)
  have hh := is_tm_step_nonneg gr k
  have h1 := hb (clockRung c (k + 1)) (clockY c (k + 1))
  have h2 := hb (clockRung c k) (clockY c k)
  calc |initialSelected_phi e g m y0 (w, c).1 (clockRung (w, c).2 (k + 1))
            (clockY (w, c).2 (k + 1)) -
        initialSelected_phi e g m y0 (w, c).1 (clockRung (w, c).2 k) (clockY (w, c).2 k) -
        clockStep gr k * clockGen (fun _ => e.shift)
          (fun A y _ => initialSelected_phi e g m y0 (w, c).1 A y)
          (clockRung (w, c).2 k) (clockY (w, c).2 k) 0|
      ≤ |initialSelected_phi e g m y0 w (clockRung c (k + 1)) (clockY c (k + 1))| +
        |initialSelected_phi e g m y0 w (clockRung c k) (clockY c k)| +
        clockStep gr k * |clockGen (fun _ => e.shift)
          (fun A y _ => initialSelected_phi e g m y0 w A y) (clockRung c k) (clockY c k) 0| := by
        refine (abs_sub _ _).trans ?_
        refine add_le_add ((abs_sub _ _).trans le_rfl) ?_
        rw [abs_mul, abs_of_nonneg hh]
    _ ≤ 256 * (e.N : ℝ) ^ 2 + 256 * (e.N : ℝ) ^ 2 + clockStep gr k *
        (e.m * (2 * (256 * (e.N : ℝ) ^ 2))) :=
        add_le_add (add_le_add h1 h2) (mul_le_mul_of_nonneg_left hgen hh)
    _ = _ := by ring

end Tests

/-! ### Integrability against the box and the grid law -/

section Lambda

variable (e : Removal) [e.IsRegular] [hν : IsProbabilityMeasure e.shift] {ng : ℕ}
  (gr : GridNodes ng)

/-- A jointly measurable function that is almost surely bounded is integrable against the
product of the box and the grid law. -/
private theorem mvE_integrable_prod {G : (ℝ × ℝ) × e.GridΩ ng → ℝ} (hG : Measurable G) {B : ℝ}
    (hb : ∀ᵐ ω ∂(e.gridLaw hν gr), ∀ y, |G (y, ω)| ≤ B) :
    Integrable G ((volume.restrict (torusBox e.N)).prod (e.gridLaw hν gr)) := by
  have := is_tm_box_finite e.N
  refine Integrable.of_bound hG.aestronglyMeasurable B ?_
  filter_upwards [(Measure.quasiMeasurePreserving_snd
    (μ := volume.restrict (torusBox e.N)) (ν := e.gridLaw hν gr)).ae hb] with p hp
  rw [Real.norm_eq_abs]
  exact hp p.1

private theorem mvE_ind_integrable {S : Set ((ℝ × ℝ) × e.GridΩ ng)} (hS : MeasurableSet S)
    {G : (ℝ × ℝ) × e.GridΩ ng → ℝ} (hG : Measurable G) {B : ℝ}
    (hb : ∀ᵐ ω ∂(e.gridLaw hν gr), ∀ y : ℝ × ℝ, |G (y, ω)| ≤ B) :
    Integrable (S.indicator G) ((volume.restrict (torusBox e.N)).prod (e.gridLaw hν gr)) := by
  refine mvE_integrable_prod e gr (hG.indicator hS) (B := B) ?_
  filter_upwards [hb] with ω hω y
  by_cases h : (y, ω) ∈ S
  · rw [Set.indicator_of_mem h]; exact hω y
  · rw [Set.indicator_of_notMem h, abs_zero]
    exact (abs_nonneg _).trans (hω y)

/-- The centre average is `V⁻¹` times the integral over the box and the grid law. -/
private theorem mvE_cAvg_eq {𝒜 : ℝ × ℝ → Set (e.GridΩ ng)}
    (hS : MeasurableSet {p : (ℝ × ℝ) × e.GridΩ ng | p.2 ∈ 𝒜 p.1})
    {F : ℝ × ℝ → e.GridΩ ng → ℝ} (hF : Measurable fun p : (ℝ × ℝ) × e.GridΩ ng => F p.1 p.2)
    {B : ℝ} (hb : ∀ᵐ ω ∂(e.gridLaw hν gr), ∀ y, |F y ω| ≤ B) :
    e.cAvg hν gr 𝒜 F = ((e.N : ℝ) ^ 2)⁻¹ *
      ∫ p, {p : (ℝ × ℝ) × e.GridΩ ng | p.2 ∈ 𝒜 p.1}.indicator (fun p => F p.1 p.2) p
        ∂((volume.restrict (torusBox e.N)).prod (e.gridLaw hν gr)) := by
  have hint := mvE_ind_integrable e gr hS (G := fun p => F p.1 p.2) hF hb
  unfold Removal.cAvg
  congr 1
  rw [integral_prod _ hint]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  simp only [Set.indicator, Set.mem_ofPred_eq]

end Lambda

/-! ### The generator of a smoothed sphere test -/

section Gen

variable (e : Removal) [e.IsRegular] [hν : IsProbabilityMeasure e.shift]

/-- The generator of `∫ g(y₀ − x) Q_l(x) dx` is the `g`-average of the generator of `Q_l(x)`. -/
private theorem mvE_gen_eq {C₀ L : ℝ} {g : ℝ × ℝ → ℝ} (hg : TorusDensity e.N C₀ L g)
    (hτ0 : 0 < e.τ) (hτ1 : e.τ < 1) {w : e.Ω} (hw : ∀ x, 0 ≤ e.str w x) {l : ℕ}
    (hl : (2 : ℝ) ^ l ≤ e.N) (A : Finset (Fin e.m)) (y : Fin e.m → ℝ) (y0 : ℝ × ℝ) :
    IntegrableOn (fun x => g (y0 - x) * clockGen (fun _ => e.shift)
      (fun A' y' _ => testQ (scatW (e.state w A' y')) l x) A y 0) (torusBox e.N) ∧
    clockGen (fun _ => e.shift) (fun A' y' _ => initialSelected_phi e g l y0 w A' y') A y 0 =
      ∫ x in torusBox e.N, g (y0 - x) * clockGen (fun _ => e.shift)
        (fun A' y' _ => testQ (scatW (e.state w A' y')) l x) A y 0 := by
  classical
  have hfin : IsFiniteMeasure (volume.restrict (torusBox e.N)) := is_tm_box_finite e.N
  set μ : Measure (ℝ × ℝ) := volume.restrict (torusBox e.N) with hμ
  set Bq : ℝ := 256 * (e.N : ℝ) ^ 2 with hBq
  set Bg : ℝ := C₀ / L ^ 2 with hBg
  have hU : ∀ A' y', e.state w A' y' ∈ unitaryGroup (Site e.N) ℂ := fun A' y' =>
    initialSelected_state_unit' e hw hτ0 hτ1.le A' y'
  have hQ : ∀ A' y' x, 0 ≤ testQ (scatW (e.state w A' y')) l x ∧
      testQ (scatW (e.state w A' y')) l x ≤ Bq := fun A' y' x => is_Q_bound (hU A' y') hl x
  have hgnn : ∀ x, 0 ≤ g (y0 - x) := fun x => hg.nonneg _
  have hgle : ∀ x, g (y0 - x) ≤ Bg := fun x => hg.le _
  have hBg0 : 0 ≤ Bg := le_trans (hg.nonneg 0) (hg.le 0)
  have hgm : Measurable fun x : ℝ × ℝ => g (y0 - x) :=
    hg.meas.comp (measurable_const.sub measurable_id)
  have hQm : ∀ A' y', Measurable fun x => testQ (scatW (e.state w A' y')) l x := fun A' y' =>
    (is_Q_meas (X := Unit) (N := e.N) (S := fun _ => e.state w A' y')
      (fun i k => measurable_const) l).comp (f := fun x : ℝ × ℝ => ((), x))
      (measurable_const.prodMk measurable_id)
  have hint1 : ∀ A' y', IntegrableOn (fun x => g (y0 - x) * testQ (scatW (e.state w A' y')) l x)
      (torusBox e.N) := fun A' y' =>
    is_tm_integrableOn_box (hgm.mul (hQm A' y')) (B := Bg * Bq) fun x => by
      rw [abs_of_nonneg (mul_nonneg (hgnn x) (hQ A' y' x).1)]
      exact mul_le_mul (hgle x) (hQ A' y' x).2 (hQ A' y' x).1 hBg0
  have hF : ∀ a : Fin e.m, Measurable fun q : ℝ × (ℝ × ℝ) =>
      g (y0 - q.2) * (testQ (scatW (e.state w (insert a A) (Function.update y a q.1))) l q.2 -
        testQ (scatW (e.state w A y)) l q.2) := fun a => by
    have hupd0 : Measurable fun z : ℝ => Function.update y a z := measurable_update y
    have hupd : Measurable fun z : ℝ => (w, Function.update y a z) :=
      measurable_const.prodMk hupd0
    have hS : ∀ i k, Measurable fun z : ℝ =>
        e.state w (insert a A) (Function.update y a z) i k := fun i k => by
      have h := (initialSelected_state_meas e (insert a A) i k).comp hupd
      exact h
    have h1 := is_Q_meas (X := ℝ) (N := e.N)
      (S := fun z => e.state w (insert a A) (Function.update y a z)) hS l
    exact (hgm.comp measurable_snd).mul (h1.sub ((hQm A y).comp measurable_snd))
  have hFi : ∀ a : Fin e.m, Integrable (fun q : ℝ × (ℝ × ℝ) =>
      g (y0 - q.2) * (testQ (scatW (e.state w (insert a A) (Function.update y a q.1))) l q.2 -
        testQ (scatW (e.state w A y)) l q.2)) (e.shift.prod μ) := fun a =>
    Integrable.of_bound (hF a).aestronglyMeasurable (Bg * Bq) (ae_of_all _ fun q => by
      have h1 := hQ (insert a A) (Function.update y a q.1) q.2
      have h2 := hQ A y q.2
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hgnn q.2)]
      exact mul_le_mul (hgle q.2) (abs_le.2 ⟨by linarith, by linarith⟩) (abs_nonneg _) hBg0)
  have hstep : ∀ a : Fin e.m,
      ∫ z, (initialSelected_phi e g l y0 w (insert a A) (Function.update y a z) -
        initialSelected_phi e g l y0 w A y) ∂e.shift =
      ∫ x in torusBox e.N, g (y0 - x) * ∫ z, (testQ (scatW (e.state w (insert a A)
        (Function.update y a z))) l x - testQ (scatW (e.state w A y)) l x) ∂e.shift :=
    fun a => by
    have h1 : ∀ z, initialSelected_phi e g l y0 w (insert a A) (Function.update y a z) -
        initialSelected_phi e g l y0 w A y = ∫ x, g (y0 - x) * (testQ (scatW (e.state w (insert a A)
          (Function.update y a z))) l x - testQ (scatW (e.state w A y)) l x) ∂μ := fun z => by
      unfold initialSelected_phi
      rw [← integral_sub (hint1 _ _) (hint1 _ _)]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      simp only [mul_sub]
    simp_rw [h1]
    rw [integral_integral_swap (hFi a)]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    change ∫ z, g (y0 - x) * _ ∂e.shift = _
    rw [integral_const_mul]
  have hstepI : ∀ a : Fin e.m, Integrable (fun x => g (y0 - x) * ∫ z, (testQ (scatW (e.state w
      (insert a A) (Function.update y a z))) l x - testQ (scatW (e.state w A y)) l x)
        ∂e.shift) μ := fun a => by
    refine (hFi a).integral_prod_right.congr (ae_of_all _ fun x => ?_)
    change ∫ z, g (y0 - x) * _ ∂e.shift = _
    rw [integral_const_mul]
  refine ⟨?_, ?_⟩
  · unfold clockGen
    simp_rw [Finset.mul_sum]
    exact integrable_finsetSum _ fun a _ => hstepI a
  · unfold clockGen
    simp_rw [hstep, Finset.mul_sum]
    rw [integral_finsetSum _ fun a _ => hstepI a]

/-- The two-sided drift for the `g`-averaged sphere test: `|𝓛Q̄ + 2Z̄| ≤ C Ē`. -/
private theorem mvE_gen_abs {C₀ L : ℝ} {g : ℝ × ℝ → ℝ} (hg : TorusDensity e.N C₀ L g)
    (hτ0 : 0 < e.τ) (hτ1 : e.τ < 1) (hncp : 0 < e.ncp) (hp : 1 ≤ (e.ncp : ℝ) * e.τ)
    {w : e.Ω} (hw : ∀ x, 0 ≤ e.str w x) {l : ℕ}
    (hl : (2 : ℝ) ^ l ≤ e.N) {Cd : ℝ} (A : Finset (Fin e.m)) (y : Fin e.m → ℝ) (y0 : ℝ × ℝ)
    (hdr : ∀ x : ℝ × ℝ, |clockGen (fun _ => e.shift)
        (fun A' y' _ => testQ (scatW (e.state w A' y')) l x) A y 0 +
          2 * testZ (scatW (e.state w A y)) Finset.univ l x| ≤
        Cd * testE (scatW (e.state w A y)) (initialSelected_eta e w A y) l x) :
    |clockGen (fun _ => e.shift) (fun A' y' _ => initialSelected_phi e g l y0 w A' y') A y 0 +
        2 * initialSelected_zbar e g l y0 w A y| ≤ Cd * initialSelected_ebar e g l y0 w A y := by
  obtain ⟨hGi, hGe⟩ := mvE_gen_eq e hg hτ0 hτ1 hw hl A y y0
  have hU := initialSelected_state_unit' e hw hτ0 hτ1.le A y
  have hgm : Measurable fun x : ℝ × ℝ => g (y0 - x) :=
    hg.meas.comp (measurable_const.sub measurable_id)
  have hBg0 : 0 ≤ C₀ / L ^ 2 := le_trans (hg.nonneg 0) (hg.le 0)
  have hZm : Measurable fun x => testZ (scatW (e.state w A y)) Finset.univ l x :=
    (is_Z_meas (X := Unit) (N := e.N) (S := fun _ => e.state w A y)
      (fun i k => measurable_const) l).comp (f := fun x : ℝ × ℝ => ((), x))
      (measurable_const.prodMk measurable_id)
  have hZi : IntegrableOn (fun x => g (y0 - x) * testZ (scatW (e.state w A y)) Finset.univ l x)
      (torusBox e.N) :=
    is_tm_integrableOn_box (hgm.mul hZm) (B := C₀ / L ^ 2 * (256 * (e.N : ℝ) ^ 2)) fun x => by
      have := is_Z_bound hU hl x
      rw [abs_of_nonneg (mul_nonneg (hg.nonneg _) this.1)]
      exact mul_le_mul (hg.le _) this.2 this.1 hBg0
  have hEm : Measurable fun x =>
      testE (scatW (e.state w A y)) (initialSelected_eta e w A y) l x :=
    (is_E_meas (X := Unit) (N := e.N) (S := fun _ => e.state w A y)
      (fun i k => measurable_const) (η := fun _ => initialSelected_eta e w A y)
      (fun i => measurable_const) l).comp (f := fun x : ℝ × ℝ => ((), x))
      (measurable_const.prodMk measurable_id)
  have hEi : IntegrableOn (fun x => g (y0 - x) *
      testE (scatW (e.state w A y)) (initialSelected_eta e w A y) l x) (torusBox e.N) :=
    is_tm_integrableOn_box (hgm.mul hEm)
      (B := C₀ / L ^ 2 * (64 * ((e.N : ℝ) ^ 2 * (2 / (copyBeta e.τ e.ncp * e.τ) + 8))))
      fun x => by
        have := mvE_E_pt e hτ0 hτ1 hncp hp hw hl A y x
        rw [abs_of_nonneg (mul_nonneg (hg.nonneg _) this.1)]
        exact mul_le_mul (hg.le _) this.2 this.1 hBg0
  unfold initialSelected_zbar initialSelected_ebar
  have e1 : 2 * ∫ x in torusBox e.N, g (y0 - x) * testZ (scatW (e.state w A y)) Finset.univ l x =
      ∫ x in torusBox e.N, 2 * (g (y0 - x) * testZ (scatW (e.state w A y)) Finset.univ l x) :=
    (integral_const_mul _ _).symm
  have e2 : Cd * ∫ x in torusBox e.N, g (y0 - x) *
      testE (scatW (e.state w A y)) (initialSelected_eta e w A y) l x =
      ∫ x in torusBox e.N, Cd * (g (y0 - x) *
        testE (scatW (e.state w A y)) (initialSelected_eta e w A y) l x) :=
    (integral_const_mul _ _).symm
  rw [hGe, e1, e2, ← integral_add hGi (hZi.const_mul 2)]
  refine (abs_integral_le_integral_abs).trans
    (integral_mono (hGi.add (hZi.const_mul 2)).abs (hEi.const_mul Cd) fun x => ?_)
  have key : ∀ a G Z E : ℝ, 0 ≤ a → |G + 2 * Z| ≤ Cd * E →
      |a * G + 2 * (a * Z)| ≤ Cd * (a * E) := fun a G Z E ha h => by
    rw [show a * G + 2 * (a * Z) = a * (G + 2 * Z) by ring, abs_mul, abs_of_nonneg ha]
    nlinarith [abs_nonneg (G + 2 * Z)]
  exact key _ _ _ _ (hg.nonneg _) (hdr x)

end Gen

/-! ### The moving functionals at the grid nodes -/

section Nodes

variable (e : Removal) [e.IsRegular] {ng : ℕ}

/-- `Q_l^y` at node `k` is the `g̃_l`-average of `Q_l` at the node state. -/
private theorem mvE_Q_eq {C₀ L : ℝ} {g : ℝ × ℝ → ℝ} (hg : TorusDensity e.N C₀ L g)
    (hτ0 : 0 < e.τ) (hτ1 : e.τ < 1) (m : ℕ) {l : ℕ} (hl : (2 : ℝ) ^ l ≤ e.N) (ω : e.GridΩ ng)
    (hω : ∀ x, 0 ≤ e.str ω.1 x) (k : ℕ) (y : ℝ × ℝ) :
    moveQ e.N g (scatW (e.nodeS ω k)) m l y =
      initialSelected_nodePhi e (movingEnergy_dens e.N g m l) l k (y, ω) := by
  have hU : e.nodeS ω k ∈ unitaryGroup (Site e.N) ℂ :=
    initialSelected_state_unit' e hω hτ0 hτ1.le (clockRung ω.2 k) (clockY ω.2 k)
  have hQm : Measurable fun x => testQ (scatW (e.nodeS ω k)) l x :=
    (is_Q_meas (X := Unit) (N := e.N) (S := fun _ => e.nodeS ω k)
      (fun i k => measurable_const) l).comp (f := fun x : ℝ × ℝ => ((), x))
      (measurable_const.prodMk measurable_id)
  unfold moveQ
  rw [movingEnergy_smooth_eq hg m l hQm (B := 256 * (e.N : ℝ) ^ 2) (fun x => by
    have hb := is_Q_bound (S := e.nodeS ω k) hU hl x
    rw [abs_of_nonneg hb.1]; exact hb.2) y]
  unfold initialSelected_nodePhi initialSelected_phi Removal.nodeS
  rfl

/-- `Z_l^y` at node `k` is the `g̃_l`-average of `Z_l` at the node state. -/
private theorem mvE_Z_eq {C₀ L : ℝ} {g : ℝ × ℝ → ℝ} (hg : TorusDensity e.N C₀ L g)
    (hτ0 : 0 < e.τ) (hτ1 : e.τ < 1) (m : ℕ) {l : ℕ} (hl : (2 : ℝ) ^ l ≤ e.N) (ω : e.GridΩ ng)
    (hω : ∀ x, 0 ≤ e.str ω.1 x) (k : ℕ) (y : ℝ × ℝ) :
    moveZ e.N g (scatW (e.nodeS ω k)) m l y =
      initialSelected_nodeZ e (movingEnergy_dens e.N g m l) l k (y, ω) := by
  have hU : e.nodeS ω k ∈ unitaryGroup (Site e.N) ℂ :=
    initialSelected_state_unit' e hω hτ0 hτ1.le (clockRung ω.2 k) (clockY ω.2 k)
  have hZm : Measurable fun x => testZ (scatW (e.nodeS ω k)) Finset.univ l x :=
    (is_Z_meas (X := Unit) (N := e.N) (S := fun _ => e.nodeS ω k)
      (fun i k => measurable_const) l).comp (f := fun x : ℝ × ℝ => ((), x))
      (measurable_const.prodMk measurable_id)
  unfold moveZ
  rw [movingEnergy_smooth_eq hg m l hZm (B := 256 * (e.N : ℝ) ^ 2) (fun x => by
    have hb := is_Z_bound (S := e.nodeS ω k) hU hl x
    rw [abs_of_nonneg hb.1]; exact hb.2) y]
  unfold initialSelected_nodeZ initialSelected_zbar Removal.nodeS
  rfl

private theorem mvE_phi_int {C₀ L : ℝ} {g : ℝ × ℝ → ℝ} (hg : TorusDensity e.N C₀ L g)
    (hτ0 : 0 < e.τ) (hτ1 : e.τ < 1) {l : ℕ} (hl : (2 : ℝ) ^ l ≤ e.N) (ω : e.GridΩ ng)
    (hω : ∀ x, 0 ≤ e.str ω.1 x) (k : ℕ) :
    IntegrableOn (fun y => initialSelected_nodePhi e g l k (y, ω)) (torusBox e.N) :=
  is_tm_integrableOn_box ((mvE_nodePhi_meas e hg.meas l k).comp
    (measurable_id.prodMk measurable_const)) (B := 256 * (e.N : ℝ) ^ 2) fun y => by
    have := mvE_Phi_bound e hg hτ0 hτ1 hω hl (clockRung ω.2 k) (clockY ω.2 k) y
    change |initialSelected_phi e g l y ω.1 (clockRung ω.2 k) (clockY ω.2 k)| ≤ _
    rw [abs_of_nonneg this.1]; exact this.2

private theorem mvE_zbar_int {C₀ L : ℝ} {g : ℝ × ℝ → ℝ} (hg : TorusDensity e.N C₀ L g)
    (hτ0 : 0 < e.τ) (hτ1 : e.τ < 1) {l : ℕ} (hl : (2 : ℝ) ^ l ≤ e.N) (ω : e.GridΩ ng)
    (hω : ∀ x, 0 ≤ e.str ω.1 x) (k : ℕ) :
    IntegrableOn (fun y => initialSelected_nodeZ e g l k (y, ω)) (torusBox e.N) :=
  is_tm_integrableOn_box ((mvE_nodeZ_meas e hg.meas l k).comp
    (measurable_id.prodMk measurable_const)) (B := 256 * (e.N : ℝ) ^ 2) fun y => by
    have := mvE_Zbar_bound e hg hτ0 hτ1 hω hl (clockRung ω.2 k) (clockY ω.2 k) y
    change |initialSelected_zbar e g l y ω.1 (clockRung ω.2 k) (clockY ω.2 k)| ≤ _
    rw [abs_of_nonneg this.1]; exact this.2

end Nodes

/-! ### The pathwise inequality along a grid path -/

section Omega

variable (e : Removal) [e.IsRegular] [hν : IsProbabilityMeasure e.shift] {ng : ℕ}
  (gr : GridNodes ng)

/-- The compensated process of `Q_l^y` along the grid nodes (§56.2 [sub:decay-2]). -/
def movingEnergy_mart (g : ℝ × ℝ → ℝ) (m l j : ℕ) (p : (ℝ × ℝ) × e.GridΩ ng) : ℝ :=
  e.gridMart gr
    (fun _ ω A y' => initialSelected_phi e (movingEnergy_dens e.N g m l) l p.1 ω.1 A y') j p.2

/-- The right side of the pathwise form of (56.3) [eq:C18]: the initial value, the angular
terms, the discretization error and the compensated processes summed by parts. -/
def movingEnergy_rhs (g : ℝ × ℝ → ℝ) (m J : ℕ) (β ν Cd Gb Λb : ℝ) (b : ℕ → ℝ)
    (p : (ℝ × ℝ) × e.GridΩ ng) : ℝ :=
  (∑ l ∈ Finset.range (m + 1), moveW β m (b 0) l *
      (initialSelected_nodePhi e (movingEnergy_dens e.N g m m) m 0 p -
        initialSelected_nodePhi e (movingEnergy_dens e.N g m l) l 0 p)) +
    Cd * (∑ k ∈ Finset.range J, clockStep gr k *
      (initialSelected_nodeE e (movingEnergy_dens e.N g m m) m k p +
        ∑ l ∈ Finset.range (m + 1),
          initialSelected_nodeE e (movingEnergy_dens e.N g m l) l k p)) +
    (∑ k ∈ Finset.range J, (clockStep gr k * ((m + 1) * (β * ν * clockStep gr k) * Gb) +
      β ^ 2 / 2 * Λb * (ν * clockStep gr k) ^ 2)) +
    (|movingEnergy_mart e gr g m m J p| + ∑ l ∈ Finset.range (m + 1),
      (|movingEnergy_mart e gr g m l J p| +
        ∑ k ∈ Finset.range J, β * ν * clockStep gr k * |movingEnergy_mart e gr g m l k p|))

omit [e.IsRegular] hν in
private theorem mvE_ebar_nonneg {C₀ L : ℝ} {g : ℝ × ℝ → ℝ} (hg : TorusDensity e.N C₀ L g)
    (hτ0 : 0 < e.τ) (hτ1 : e.τ < 1) (l k : ℕ) (p : (ℝ × ℝ) × e.GridΩ ng) :
    0 ≤ initialSelected_nodeE e g l k p :=
  setIntegral_nonneg (is_tm_box_meas _) fun x _ => mul_nonneg (hg.nonneg _)
    (is_E_nonneg (fun i => mvE_eta_nonneg e hτ0 hτ1 _ _ _ i) l x)

/-- The pathwise inequality behind (56.3) [eq:C18] at a sample with nonnegative strengths and
the two-sided drift at the nodes, for a weight `0 ≤ φ ≤ 1`. -/
private theorem mvE_pt {C₀ L : ℝ} {g : ℝ × ℝ → ℝ} (hg : TorusDensity e.N C₀ L g)
    (hτ0 : 0 < e.τ) (hτ1 : e.τ < 1) (hncp : 0 < e.ncp) (hp : 1 ≤ (e.ncp : ℝ) * e.τ) {m : ℕ}
    (hm : (2 : ℝ) ^ m ≤ e.N) {β ν Cd : ℝ} (hβ : 0 < β)
    (hν0 : 0 ≤ ν) (hCd : 0 ≤ Cd) {J : ℕ} {b : ℕ → ℝ}
    (hb : ∀ k < J, b (k + 1) - b k = ν * clockStep gr k)
    (ω : e.GridΩ ng) (hω : ∀ x, 0 ≤ e.str ω.1 x)
    (hdr : ∀ l ≤ m, ∀ k < J, ∀ x : ℝ × ℝ,
      |clockGen (fun _ => e.shift) (fun A y _ => testQ (scatW (e.state ω.1 A y)) l x)
          (clockRung ω.2 k) (clockY ω.2 k) 0 + 2 * testZ (scatW (e.nodeS ω k)) Finset.univ l x| ≤
        Cd * testE (scatW (e.nodeS ω k))
          (initialSelected_eta e ω.1 (clockRung ω.2 k) (clockY ω.2 k)) l x)
    (y : ℝ × ℝ) {φ : ℝ} (hφ0 : 0 ≤ φ) (hφ1 : φ ≤ 1) :
    φ * moveD e.N β g (scatW (e.nodeS ω J)) m (b J) y +
        ν * ∑ k ∈ Finset.range J, clockStep gr k *
          (φ * moveDer e.N β g (scatW (e.nodeS ω k)) m (b k) y) ≤
      movingEnergy_rhs e gr g m J β ν Cd (e.m * (2 * (256 * (e.N : ℝ) ^ 2)))
        (m * (256 * (e.N : ℝ) ^ 2)) b
          (y, ω) +
        2 * ∑ k ∈ Finset.range J, clockStep gr k * (φ * ∑ l ∈ Finset.range (m + 1),
          moveW β m (b k) l * (moveZ e.N g (scatW (e.nodeS ω k)) m l y -
            moveZ e.N g (scatW (e.nodeS ω k)) m m y)) := by
  classical
  set Gd : ℕ → ℝ × ℝ → ℝ := movingEnergy_dens e.N g m with hGd
  have hGdd : ∀ l, TorusDensity e.N C₀ L (Gd l) := fun l => movingEnergy_dens_density hg m l
  have hlN : ∀ l ≤ m, (2 : ℝ) ^ l ≤ e.N := fun l hl =>
    (pow_le_pow_right₀ (by norm_num) hl).trans hm
  set P : ℕ → ℕ → ℝ := fun l k => initialSelected_nodePhi e (Gd l) l k (y, ω) with hP
  set Z : ℕ → ℕ → ℝ := fun l k => initialSelected_nodeZ e (Gd l) l k (y, ω) with hZ
  set E : ℕ → ℕ → ℝ := fun l k => initialSelected_nodeE e (Gd l) l k (y, ω) with hE
  set G : ℕ → ℕ → ℝ := fun l k => clockGen (fun _ => e.shift)
    (fun A' y' _ => initialSelected_phi e (Gd l) l y ω.1 A' y') (clockRung ω.2 k)
    (clockY ω.2 k) 0 with hG
  set M : ℕ → ℕ → ℝ := fun l j => movingEnergy_mart e gr g m l j (y, ω) with hM
  set c : ℕ → ℕ → ℝ := fun k l => moveW β m (b k) l with hc
  have hQ : ∀ l ≤ m, ∀ k, moveQ e.N g (scatW (e.nodeS ω k)) m l y = P l k := fun l hl k =>
    mvE_Q_eq e hg hτ0 hτ1 m (hlN l hl) ω hω k y
  have hZe : ∀ l ≤ m, ∀ k, moveZ e.N g (scatW (e.nodeS ω k)) m l y = Z l k := fun l hl k =>
    mvE_Z_eq e hg hτ0 hτ1 m (hlN l hl) ω hω k y
  have hPb : ∀ l ≤ m, ∀ k, 0 ≤ P l k ∧ P l k ≤ 256 * (e.N : ℝ) ^ 2 := fun l hl k =>
    mvE_Phi_bound e (hGdd l) hτ0 hτ1 hω (hlN l hl) _ _ y
  have hc0 : ∀ k l, 0 ≤ c k l := fun k l => (moveW_prob hβ m (b k)).1 l
  have hc1 : ∀ k, ∑ l ∈ Finset.range (m + 1), c k l = 1 := fun k => (moveW_prob hβ m (b k)).2
  have hh : ∀ k, 0 ≤ clockStep gr k := is_tm_step_nonneg gr
  have hcl : ∀ k < J, ∀ l, |c (k + 1) l - c k l| ≤ β * ν * clockStep gr k := fun k hk l => by
    have := movingEnergy_moveW_lip hβ.le m (b (k + 1)) (b k) l
    rw [hb k hk, abs_of_nonneg (mul_nonneg hν0 (hh k))] at this
    simp only [hc]; linarith
  have hM0 : ∀ l, M l 0 = 0 := fun l => by simp [hM, movingEnergy_mart, Removal.gridMart]
  have hMs : ∀ l j, M l (j + 1) = M l j + (P l (j + 1) - P l j - clockStep gr j * G l j) :=
    fun l j => by
      simp only [hM, movingEnergy_mart, Removal.gridMart, Finset.sum_range_succ, hP, hG, hGd,
        initialSelected_nodePhi]
  have hGa : ∀ l ≤ m, ∀ k < J, |G l k + 2 * Z l k| ≤ Cd * E l k := fun l hl k hk =>
    mvE_gen_abs e (hGdd l) hτ0 hτ1 hncp hp hω (hlN l hl) (clockRung ω.2 k) (clockY ω.2 k) y
      (hdr l hl k hk)
  have hGb : ∀ l ≤ m, ∀ k < J, |G l k| ≤ e.m * (2 * (256 * (e.N : ℝ) ^ 2)) := fun l hl k _ =>
    mvE_clockGen_bound e (F := fun A y' => initialSelected_phi e (Gd l) l y ω.1 A y')
      (fun A y' => by
        have := mvE_Phi_bound e (hGdd l) hτ0 hτ1 hω (hlN l hl) A y' y
        rw [abs_of_nonneg this.1]; exact this.2) _ _
  set Λ : ℕ → ℝ := fun k => ∑ l ∈ Finset.Icc 1 m, |moveQ e.N g (scatW (e.nodeS ω k)) m l y -
    moveQ e.N g (scatW (e.nodeS ω k)) m (l - 1) y| with hΛ
  have hΛb : ∀ k, Λ k ≤ m * (256 * (e.N : ℝ) ^ 2) := fun k => by
    have : ∀ l ∈ Finset.Icc 1 m, |moveQ e.N g (scatW (e.nodeS ω k)) m l y -
        moveQ e.N g (scatW (e.nodeS ω k)) m (l - 1) y| ≤ 256 * (e.N : ℝ) ^ 2 := fun l hl => by
      have hl' := (Finset.mem_Icc.1 hl).2
      rw [hQ l hl' k, hQ (l - 1) (by omega) k]
      have h1 := hPb l hl' k
      have h2 := hPb (l - 1) (by omega) k
      rw [abs_le]; constructor <;> linarith
    refine (Finset.sum_le_sum this).trans (le_of_eq ?_)
    rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
    simp
  have hTI : ∀ k < J, moveDer e.N β g (scatW (e.nodeS ω k)) m (b k) y * (b (k + 1) - b k) -
      β ^ 2 / 2 * Λ k * (b (k + 1) - b k) ^ 2 ≤
      (∑ l ∈ Finset.range (m + 1), c (k + 1) l * P l k) -
        ∑ l ∈ Finset.range (m + 1), c k l * P l k := fun k hk => by
    have hbb : b k ≤ b (k + 1) := by
      have := hb k hk; have := mul_nonneg hν0 (hh k); linarith
    have := movingEnergy_taylor e.N hβ.le g (scatW (e.nodeS ω k)) m y hbb
    have e1 : ∀ b', ∑ l ∈ Finset.range (m + 1),
        moveW β m b' l * moveQ e.N g (scatW (e.nodeS ω k)) m l y =
        ∑ l ∈ Finset.range (m + 1), moveW β m b' l * P l k := fun b' =>
      Finset.sum_congr rfl fun l hl => by
        rw [hQ l (Nat.lt_succ_iff.1 (Finset.mem_range.1 hl)) k]
    rw [e1, e1] at this
    exact this
  have key := movingEnergy_path m J (clockStep gr) c P Z E G M
    (fun k => moveDer e.N β g (scatW (e.nodeS ω k)) m (b k) y * (b (k + 1) - b k))
    (fun k => β ^ 2 / 2 * Λ k * (b (k + 1) - b k) ^ 2) Cd (β * ν)
    (e.m * (2 * (256 * (e.N : ℝ) ^ 2))) hc0 hc1 hcl hh hM0 hMs hGa hGb hTI
  have hDJ : ∑ l ∈ Finset.range (m + 1), c J l * (P m J - P l J) =
      moveD e.N β g (scatW (e.nodeS ω J)) m (b J) y := by
    unfold moveD
    refine Finset.sum_congr rfl fun l hl => ?_
    rw [hQ m le_rfl J, hQ l (Nat.lt_succ_iff.1 (Finset.mem_range.1 hl)) J]
  have hD0 : ∑ l ∈ Finset.range (m + 1), c 0 l * (P m 0 - P l 0) =
      moveD e.N β g (scatW (e.nodeS ω 0)) m (b 0) y := by
    unfold moveD
    refine Finset.sum_congr rfl fun l hl => ?_
    rw [hQ m le_rfl 0, hQ l (Nat.lt_succ_iff.1 (Finset.mem_range.1 hl)) 0]
  have hDer : ∑ k ∈ Finset.range J,
      moveDer e.N β g (scatW (e.nodeS ω k)) m (b k) y * (b (k + 1) - b k) =
      ν * ∑ k ∈ Finset.range J, clockStep gr k *
        moveDer e.N β g (scatW (e.nodeS ω k)) m (b k) y := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [hb k (Finset.mem_range.1 hk)]; ring
  have hZc : ∑ k ∈ Finset.range J, clockStep gr k *
      (2 * ∑ l ∈ Finset.range (m + 1), c k l * (Z l k - Z m k)) =
      2 * ∑ k ∈ Finset.range J, clockStep gr k * ∑ l ∈ Finset.range (m + 1),
        moveW β m (b k) l * (moveZ e.N g (scatW (e.nodeS ω k)) m l y -
          moveZ e.N g (scatW (e.nodeS ω k)) m m y) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have : ∑ l ∈ Finset.range (m + 1), c k l * (Z l k - Z m k) =
        ∑ l ∈ Finset.range (m + 1), moveW β m (b k) l *
          (moveZ e.N g (scatW (e.nodeS ω k)) m l y - moveZ e.N g (scatW (e.nodeS ω k)) m m y) :=
      Finset.sum_congr rfl fun l hl => by
        rw [hZe m le_rfl k, hZe l (Nat.lt_succ_iff.1 (Finset.mem_range.1 hl)) k]
    rw [this]; ring
  have hErr : ∑ k ∈ Finset.range J, (clockStep gr k * ((m + 1) * (β * ν * clockStep gr k) *
      (e.m * (2 * (256 * (e.N : ℝ) ^ 2)))) + β ^ 2 / 2 * Λ k * (b (k + 1) - b k) ^ 2) ≤
      ∑ k ∈ Finset.range J, (clockStep gr k * ((m + 1) * (β * ν * clockStep gr k) *
        (e.m * (2 * (256 * (e.N : ℝ) ^ 2)))) +
        β ^ 2 / 2 * (m * (256 * (e.N : ℝ) ^ 2)) * (ν * clockStep gr k) ^ 2) := by
    refine Finset.sum_le_sum fun k hk => ?_
    rw [hb k (Finset.mem_range.1 hk)]
    have := hΛb k
    have : 0 ≤ β ^ 2 / 2 * (ν * clockStep gr k) ^ 2 := by positivity
    nlinarith
  have hmain : moveD e.N β g (scatW (e.nodeS ω J)) m (b J) y +
      ν * ∑ k ∈ Finset.range J, clockStep gr k *
        moveDer e.N β g (scatW (e.nodeS ω k)) m (b k) y ≤
      movingEnergy_rhs e gr g m J β ν Cd (e.m * (2 * (256 * (e.N : ℝ) ^ 2)))
        (m * (256 * (e.N : ℝ) ^ 2)) b
          (y, ω) +
        2 * ∑ k ∈ Finset.range J, clockStep gr k * ∑ l ∈ Finset.range (m + 1),
          moveW β m (b k) l * (moveZ e.N g (scatW (e.nodeS ω k)) m l y -
            moveZ e.N g (scatW (e.nodeS ω k)) m m y) := by
    rw [hDJ, hDer, hZc] at key
    unfold movingEnergy_rhs
    simp only [hM] at key
    linarith
  have hU0 := e.state_unitary hτ0.le hτ1.le hω (clockRung ω.2 0) (clockY ω.2 0)
  have hD0n : 0 ≤ moveD e.N β g (scatW (e.nodeS ω 0)) m (b 0) y :=
    (move_nonneg e.N hβ g hg m hm (e.nodeS ω 0) hU0.1 hU0.2 (b 0) y).2
  have hR0 : 0 ≤ movingEnergy_rhs e gr g m J β ν Cd (e.m * (2 * (256 * (e.N : ℝ) ^ 2)))
      (m * (256 * (e.N : ℝ) ^ 2)) b (y, ω) := by
    unfold movingEnergy_rhs
    have h1 : 0 ≤ ∑ l ∈ Finset.range (m + 1), moveW β m (b 0) l *
        (initialSelected_nodePhi e (movingEnergy_dens e.N g m m) m 0 (y, ω) -
          initialSelected_nodePhi e (movingEnergy_dens e.N g m l) l 0 (y, ω)) := by
      have h := hD0; simp only [hc, hP, hGd] at h; rw [h]; exact hD0n
    have h2 : 0 ≤ Cd * ∑ k ∈ Finset.range J, clockStep gr k *
        (initialSelected_nodeE e (movingEnergy_dens e.N g m m) m k (y, ω) +
          ∑ l ∈ Finset.range (m + 1),
            initialSelected_nodeE e (movingEnergy_dens e.N g m l) l k (y, ω)) :=
      mul_nonneg hCd (Finset.sum_nonneg fun k _ => mul_nonneg (hh k)
        (add_nonneg (mvE_ebar_nonneg e (hGdd m) hτ0 hτ1 m k _)
          (Finset.sum_nonneg fun l _ => mvE_ebar_nonneg e (hGdd l) hτ0 hτ1 l k _)))
    have h3 : 0 ≤ ∑ k ∈ Finset.range J, (clockStep gr k * ((m + 1) * (β * ν * clockStep gr k) *
        (e.m * (2 * (256 * (e.N : ℝ) ^ 2)))) +
        β ^ 2 / 2 * (m * (256 * (e.N : ℝ) ^ 2)) * (ν * clockStep gr k) ^ 2) :=
      Finset.sum_nonneg fun k _ => by have := hh k; positivity
    have h4 : 0 ≤ |movingEnergy_mart e gr g m m J (y, ω)| + ∑ l ∈ Finset.range (m + 1),
        (|movingEnergy_mart e gr g m l J (y, ω)| + ∑ k ∈ Finset.range J,
          β * ν * clockStep gr k * |movingEnergy_mart e gr g m l k (y, ω)|) :=
      add_nonneg (abs_nonneg _) (Finset.sum_nonneg fun l _ => add_nonneg (abs_nonneg _)
        (Finset.sum_nonneg fun k _ => by have := hh k; positivity))
    linarith
  have e1 : φ * moveD e.N β g (scatW (e.nodeS ω J)) m (b J) y +
      ν * ∑ k ∈ Finset.range J, clockStep gr k *
        (φ * moveDer e.N β g (scatW (e.nodeS ω k)) m (b k) y) =
      φ * (moveD e.N β g (scatW (e.nodeS ω J)) m (b J) y + ν * ∑ k ∈ Finset.range J,
        clockStep gr k * moveDer e.N β g (scatW (e.nodeS ω k)) m (b k) y) := by
    have hs : ∑ k ∈ Finset.range J, clockStep gr k *
        (φ * moveDer e.N β g (scatW (e.nodeS ω k)) m (b k) y) =
        φ * ∑ k ∈ Finset.range J, clockStep gr k *
          moveDer e.N β g (scatW (e.nodeS ω k)) m (b k) y := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [hs]; ring
  have e2 : 2 * ∑ k ∈ Finset.range J, clockStep gr k * (φ * ∑ l ∈ Finset.range (m + 1),
      moveW β m (b k) l * (moveZ e.N g (scatW (e.nodeS ω k)) m l y -
        moveZ e.N g (scatW (e.nodeS ω k)) m m y)) =
      φ * (2 * ∑ k ∈ Finset.range J, clockStep gr k * ∑ l ∈ Finset.range (m + 1),
        moveW β m (b k) l * (moveZ e.N g (scatW (e.nodeS ω k)) m l y -
          moveZ e.N g (scatW (e.nodeS ω k)) m m y)) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [e1, e2]
  nlinarith [mul_le_mul_of_nonneg_left hmain hφ0, mul_le_mul_of_nonneg_right hφ1 hR0]

end Omega

/-! ### The per-sample inequality integrated over the box -/

section PerSample

variable (e : Removal) [e.IsRegular] [hν : IsProbabilityMeasure e.shift] {ng : ℕ}
  (gr : GridNodes ng)

omit [e.IsRegular] hν in
private theorem mvE_wint {φ X : ℝ × ℝ → ℝ} (hφ : Measurable φ) (hφb : ∀ y, 0 ≤ φ y ∧ φ y ≤ 1)
    (hX : IntegrableOn X (torusBox e.N)) :
    IntegrableOn (fun y => φ y * X y) (torusBox e.N) :=
  Integrable.bdd_mul (c := 1) hX hφ.aestronglyMeasurable (ae_of_all _ fun y => by
    rw [Real.norm_eq_abs, abs_of_nonneg (hφb y).1]; exact (hφb y).2)

private theorem mvE_ebar_int {C₀ L : ℝ} {g : ℝ × ℝ → ℝ} (hg : TorusDensity e.N C₀ L g)
    (hτ0 : 0 < e.τ) (hτ1 : e.τ < 1) (hncp : 0 < e.ncp) (hp : 1 ≤ (e.ncp : ℝ) * e.τ) {l : ℕ}
    (hl : (2 : ℝ) ^ l ≤ e.N) (ω : e.GridΩ ng) (hω : ∀ x, 0 ≤ e.str ω.1 x) (k : ℕ) :
    IntegrableOn (fun y => initialSelected_nodeE e g l k (y, ω)) (torusBox e.N) :=
  is_tm_integrableOn_box ((mvE_nodeE_meas e hg.meas l k).comp
    (measurable_id.prodMk measurable_const))
    (B := 64 * ((e.N : ℝ) ^ 2 * (2 / (copyBeta e.τ e.ncp * e.τ) + 8))) fun y => by
    have := mvE_Ebar_bound e hg hτ0 hτ1 hncp hp hω hl (clockRung ω.2 k) (clockY ω.2 k) y
    change |initialSelected_ebar e g l y ω.1 (clockRung ω.2 k) (clockY ω.2 k)| ≤ _
    rw [abs_of_nonneg this.1]; exact this.2

private theorem mvE_mart_int {C₀ L : ℝ} {g : ℝ × ℝ → ℝ} (hg : TorusDensity e.N C₀ L g)
    (hτ0 : 0 < e.τ) (hτ1 : e.τ < 1) {m l : ℕ} (hl : (2 : ℝ) ^ l ≤ e.N) (ω : e.GridΩ ng)
    (hω : ∀ x, 0 ≤ e.str ω.1 x) (j : ℕ) :
    IntegrableOn (fun y => |movingEnergy_mart e gr g m l j (y, ω)|) (torusBox e.N) :=
  is_tm_integrableOn_box (continuous_abs.measurable.comp
    ((mvE_mart_meas e gr (movingEnergy_dens_density hg m l).meas l j).comp
      (measurable_id.prodMk measurable_const)))
    (B := ∑ k ∈ Finset.range j, (2 * (256 * (e.N : ℝ) ^ 2) +
      clockStep gr k * (e.m * (2 * (256 * (e.N : ℝ) ^ 2))))) fun y => by
    rw [abs_abs]
    exact mvE_mart_bound e (movingEnergy_dens_density hg m l) hτ0 hτ1 hω hl gr j ω.2 y

private theorem mvE_R_int {C₀ L : ℝ} {g : ℝ × ℝ → ℝ} (hg : TorusDensity e.N C₀ L g)
    (hτ0 : 0 < e.τ) (hτ1 : e.τ < 1) (hncp : 0 < e.ncp) (hp : 1 ≤ (e.ncp : ℝ) * e.τ) {m : ℕ}
    (hm : (2 : ℝ) ^ m ≤ e.N) (J : ℕ) (β ν Cd Gb Λb : ℝ) (b : ℕ → ℝ) (ω : e.GridΩ ng)
    (hω : ∀ x, 0 ≤ e.str ω.1 x) :
    IntegrableOn (fun y => movingEnergy_rhs e gr g m J β ν Cd Gb Λb b (y, ω)) (torusBox e.N) := by
  have hfin := is_tm_box_finite e.N
  have hGd := fun l => movingEnergy_dens_density (l := l) hg m
  have hlN : ∀ l ∈ Finset.range (m + 1), (2 : ℝ) ^ l ≤ e.N := fun l hl =>
    (pow_le_pow_right₀ (by norm_num) (Nat.lt_succ_iff.1 (Finset.mem_range.1 hl))).trans hm
  unfold movingEnergy_rhs
  refine (((integrable_finsetSum _ fun l hl => ?_).add ?_).add (integrable_const _)).add
    ((mvE_mart_int e gr hg hτ0 hτ1 hm ω hω J).add (integrable_finsetSum _ fun l hl =>
      (mvE_mart_int e gr hg hτ0 hτ1 (hlN l hl) ω hω J).add
        (integrable_finsetSum _ fun k _ =>
        (mvE_mart_int e gr hg hτ0 hτ1 (hlN l hl) ω hω k).const_mul _)))
  · exact ((mvE_phi_int e (hGd m) hτ0 hτ1 hm ω hω 0).sub
      (mvE_phi_int e (hGd l) hτ0 hτ1 (hlN l hl) ω hω 0)).const_mul _
  · exact (integrable_finsetSum _ fun k _ => ((mvE_ebar_int e (hGd m) hτ0 hτ1 hncp hp hm ω hω k).add
      (integrable_finsetSum _ fun l hl =>
        mvE_ebar_int e (hGd l) hτ0 hτ1 hncp hp (hlN l hl) ω hω k)).const_mul _).const_mul _

omit hν in
private theorem mvE_Qy_int {C₀ L : ℝ} {g : ℝ × ℝ → ℝ} (hg : TorusDensity e.N C₀ L g)
    (hτ0 : 0 < e.τ) (hτ1 : e.τ < 1) {m l : ℕ} (hm : (2 : ℝ) ^ m ≤ e.N) (hl : l ≤ m)
    (ω : e.GridΩ ng) (hω : ∀ x, 0 ≤ e.str ω.1 x) (k : ℕ) :
    IntegrableOn (fun y => moveQ e.N g (scatW (e.nodeS ω k)) m l y) (torusBox e.N) := by
  have hlN : (2 : ℝ) ^ l ≤ e.N := (pow_le_pow_right₀ (by norm_num) hl).trans hm
  have e1 : (fun y => moveQ e.N g (scatW (e.nodeS ω k)) m l y) =
      fun y => initialSelected_nodePhi e (movingEnergy_dens e.N g m l) l k (y, ω) :=
    funext fun y => mvE_Q_eq e hg hτ0 hτ1 m hlN ω hω k y
  rw [e1]
  exact mvE_phi_int e (movingEnergy_dens_density hg m l) hτ0 hτ1 hlN ω hω k

omit hν in
private theorem mvE_Zy_int {C₀ L : ℝ} {g : ℝ × ℝ → ℝ} (hg : TorusDensity e.N C₀ L g)
    (hτ0 : 0 < e.τ) (hτ1 : e.τ < 1) {m l : ℕ} (hm : (2 : ℝ) ^ m ≤ e.N) (hl : l ≤ m)
    (ω : e.GridΩ ng) (hω : ∀ x, 0 ≤ e.str ω.1 x) (k : ℕ) :
    IntegrableOn (fun y => moveZ e.N g (scatW (e.nodeS ω k)) m l y) (torusBox e.N) := by
  have hlN : (2 : ℝ) ^ l ≤ e.N := (pow_le_pow_right₀ (by norm_num) hl).trans hm
  have e1 : (fun y => moveZ e.N g (scatW (e.nodeS ω k)) m l y) =
      fun y => initialSelected_nodeZ e (movingEnergy_dens e.N g m l) l k (y, ω) :=
    funext fun y => mvE_Z_eq e hg hτ0 hτ1 m hlN ω hω k y
  rw [e1]
  exact mvE_zbar_int e (movingEnergy_dens_density hg m l) hτ0 hτ1 hlN ω hω k

omit [e.IsRegular] hν in
private theorem mvE_Cen_bd {C₀ L : ℝ} {g : ℝ × ℝ → ℝ} (hg : TorusDensity e.N C₀ L g)
    {S : Matrix (Site e.N) (Site e.N) ℂ} (hS : S ∈ unitaryGroup (Site e.N) ℂ) {m : ℕ}
    (hm : (2 : ℝ) ^ m ≤ e.N) (Bs b : ℝ) (y : ℝ × ℝ) :
    0 ≤ moveCen e.N Bs g S m b y ∧ moveCen e.N Bs g S m b y ≤ 256 * (e.N : ℝ) ^ 2 := by
  classical
  set sel := Finset.univ.filter fun j => Bs ^ (100 : ℝ) * (2 : ℝ) ^ (2 * b) ≤ moveRowE e.N S j
  have hm' : Measurable fun x => testZ (scatW S) sel m x := by
    have := (mvE_Zsel_meas (N := e.N) (X := Unit) (S := fun _ => S) (fun i k => measurable_const)
      Bs m b)
    exact this.comp (f := fun x : ℝ × ℝ => ((), x)) (measurable_const.prodMk measurable_id)
  have hc : ∀ s : Finset (Site e.N), Continuous fun x : ℝ × ℝ => ∑ i ∈ s,
      rowZ (scatW S) (sphereTest e.N (2 ^ m) x) i := fun s =>
    continuous_finsetSum _ fun i _ => (is_sd_rowCent_cont (scatW S) _ i).div_const _
  have hle : ∀ x, testZ (scatW S) sel m x ≤ testZ (scatW S) Finset.univ m x := fun x =>
    is_se_convPrev_mono e.N (hc sel) (hc Finset.univ)
      (fun z => Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ _) fun i _ _ => (is_rowZ_nonneg_le (S := S) _ z i).1) m x
  have h0 : ∀ x, 0 ≤ testZ (scatW S) sel m x := fun x =>
    is_se_convPrev_nonneg e.N (fun z => Finset.sum_nonneg fun i _ =>
      (is_rowZ_nonneg_le (S := S) _ z i).1) m x
  exact mvE_gaverage_le e hg hm' h0 (fun x => (hle x).trans (is_Z_bound hS hm x).2) y

/-- The per-sample form of (56.3) [eq:C18]: the pathwise inequality integrated over the box
against a weight `0 ≤ φ ≤ 1`, with the lower bound of the profile derivative and the centroid
comparison at each node and the absorption of `Ξ` into the broad rows. -/
private theorem mvE_om {C₀ L : ℝ} {g : ℝ × ℝ → ℝ} (hg : TorusDensity e.N C₀ L g)
    (hτ0 : 0 < e.τ) (hτ1 : e.τ < 1) (hncp : 0 < e.ncp) (hp : 1 ≤ (e.ncp : ℝ) * e.τ) {m : ℕ}
    (hm : (2 : ℝ) ^ m ≤ e.N) {β ν Cd ca c₁ C₁ cs Bs : ℝ} (hβ : 0 < β) (hν0 : 0 ≤ ν)
    (hCd : 0 ≤ Cd) (hC₁ : 0 ≤ C₁) (hcs : 2 * C₁ * Real.sqrt cs ≤ ν * ca / 2) {J : ℕ}
    {b : ℕ → ℝ} (hb : ∀ k < J, b (k + 1) - b k = ν * clockStep gr k)
    (ω : e.GridΩ ng) (hω : ∀ x, 0 ≤ e.str ω.1 x)
    (hdr : ∀ l ≤ m, ∀ k < J, ∀ x : ℝ × ℝ,
      |clockGen (fun _ => e.shift) (fun A y _ => testQ (scatW (e.state ω.1 A y)) l x)
          (clockRung ω.2 k) (clockY ω.2 k) 0 + 2 * testZ (scatW (e.nodeS ω k)) Finset.univ l x| ≤
        Cd * testE (scatW (e.nodeS ω k))
          (initialSelected_eta e ω.1 (clockRung ω.2 k) (clockY ω.2 k)) l x)
    {φ : ℝ × ℝ → ℝ} (hφm : Measurable φ) (hφ : ∀ y, 0 ≤ φ y ∧ φ y ≤ 1)
    (hlow : ∀ k < J, ca * ∫ y in torusBox e.N, φ y * moveEnergy e.N β g (e.nodeS ω k) m (b k) y ≤
      (∫ y in torusBox e.N, φ y * moveDer e.N β g (scatW (e.nodeS ω k)) m (b k) y) +
        Bs ^ (-20 : ℝ) * ∑ j, rowEn (scatW (e.nodeS ω k)) (siteVec e.N) j)
    (hcen : ∀ k < J, ∫ y in torusBox e.N, φ y * ∑ l ∈ Finset.range (m + 1),
        moveW β m (b k) l * (moveZ e.N g (scatW (e.nodeS ω k)) m l y -
          moveZ e.N g (scatW (e.nodeS ω k)) m m y) ≤
      -(c₁ * ∫ y in torusBox e.N, φ y * moveCen e.N Bs g (e.nodeS ω k) m (b k) y) +
        C₁ * (∫ y in torusBox e.N, φ y * moveXiMass e.N β g (e.nodeS ω k) m (b k) y) +
        Bs ^ (-20 : ℝ) * ∑ j, rowEn (scatW (e.nodeS ω k)) (siteVec e.N) j) :
    (∫ y in torusBox e.N, φ y * moveD e.N β g (scatW (e.nodeS ω J)) m (b J) y) +
        ∑ k ∈ Finset.range J, clockStep gr k *
          (ν * ca / 2 * (∫ y in torusBox e.N, φ y * moveEnergy e.N β g (e.nodeS ω k) m (b k) y) +
            2 * c₁ * ∫ y in torusBox e.N, φ y * moveCen e.N Bs g (e.nodeS ω k) m (b k) y) ≤
      (∫ y in torusBox e.N, movingEnergy_rhs e gr g m J β ν Cd (e.m * (2 * (256 * (e.N : ℝ) ^ 2)))
          (m * (256 * (e.N : ℝ) ^ 2)) b (y, ω)) +
        ∑ k ∈ Finset.range J, clockStep gr k *
          (2 * C₁ * (∫ y in torusBox e.N, φ y * moveBroad e.N β g (e.nodeS ω k) m (b k) cs y) +
            (ν + 2) * (Bs ^ (-20 : ℝ) * ∑ j, rowEn (scatW (e.nodeS ω k)) (siteVec e.N) j)) := by
  classical
  have hfin := is_tm_box_finite e.N
  have hh : ∀ k, 0 ≤ clockStep gr k := is_tm_step_nonneg gr
  have hU : ∀ k, e.nodeS ω k ∈ unitaryGroup (Site e.N) ℂ := fun k =>
    initialSelected_state_unit' e hω hτ0 hτ1.le _ _
  have hgn : ∀ z, 0 ≤ g z := hg.nonneg
  set W : ℕ → Site e.N → Site e.N → ℝ := fun k => scatW (e.nodeS ω k) with hW
  have iQ : ∀ l ≤ m, ∀ k, IntegrableOn (fun y => moveQ e.N g (W k) m l y) (torusBox e.N) :=
    fun l hl k => mvE_Qy_int e hg hτ0 hτ1 hm hl ω hω k
  have iZ : ∀ l ≤ m, ∀ k, IntegrableOn (fun y => moveZ e.N g (W k) m l y) (torusBox e.N) :=
    fun l hl k => mvE_Zy_int e hg hτ0 hτ1 hm hl ω hω k
  have iD : IntegrableOn (fun y => moveD e.N β g (W J) m (b J) y) (torusBox e.N) :=
    integrable_finsetSum _ fun l hl => ((iQ m le_rfl J).sub
      (iQ l (Nat.lt_succ_iff.1 (Finset.mem_range.1 hl)) J)).const_mul _
  have iDer : ∀ k, IntegrableOn (fun y => moveDer e.N β g (W k) m (b k) y) (torusBox e.N) :=
    fun k => integrable_finsetSum _ fun l hl => ((iQ l (Finset.mem_Icc.1 hl).2 k).sub
      (iQ (l - 1) (by have := (Finset.mem_Icc.1 hl).2; omega) k)).const_mul _
  have iZc : ∀ k, IntegrableOn (fun y => ∑ l ∈ Finset.range (m + 1), moveW β m (b k) l *
      (moveZ e.N g (W k) m l y - moveZ e.N g (W k) m m y)) (torusBox e.N) :=
    fun k => integrable_finsetSum _ fun l hl => ((iZ l (Nat.lt_succ_iff.1
      (Finset.mem_range.1 hl)) k).sub (iZ m le_rfl k)).const_mul _
  have iR := mvE_R_int e gr hg hτ0 hτ1 hncp hp hm J β ν Cd (e.m * (2 * (256 * (e.N : ℝ) ^ 2)))
    (m * (256 * (e.N : ℝ) ^ 2)) b ω hω
  have iEn : ∀ k, IntegrableOn (fun y => φ y * moveEnergy e.N β g (e.nodeS ω k) m (b k) y)
      (torusBox e.N) := fun k => mvE_wint e hφm hφ (mvE_En_int hg β _ m _)
  have iBr : ∀ k, IntegrableOn (fun y => φ y * moveBroad e.N β g (e.nodeS ω k) m (b k) cs y)
      (torusBox e.N) := fun k => mvE_wint e hφm hφ (mvE_Br_int hg β _ m _ cs)
  have iXi : ∀ k, IntegrableOn (fun y => φ y * moveXiMass e.N β g (e.nodeS ω k) m (b k) y)
      (torusBox e.N) := fun k => mvE_wint e hφm hφ (mvE_Xi_int hg β _ m _)
  -- the box integral of the pathwise inequality
  have hP : ∫ y in torusBox e.N, (φ y * moveD e.N β g (W J) m (b J) y +
        ν * ∑ k ∈ Finset.range J, clockStep gr k * (φ y * moveDer e.N β g (W k) m (b k) y)) ≤
      ∫ y in torusBox e.N, (movingEnergy_rhs e gr g m J β ν Cd (e.m * (2 * (256 * (e.N : ℝ) ^ 2)))
          (m * (256 * (e.N : ℝ) ^ 2)) b (y, ω) +
        2 * ∑ k ∈ Finset.range J, clockStep gr k * (φ y * ∑ l ∈ Finset.range (m + 1),
          moveW β m (b k) l * (moveZ e.N g (W k) m l y - moveZ e.N g (W k) m m y))) :=
    setIntegral_mono ((mvE_wint e hφm hφ iD).add ((integrable_finsetSum _ fun k _ =>
        (mvE_wint e hφm hφ (iDer k)).const_mul _).const_mul _))
      (iR.add ((integrable_finsetSum _ fun k _ =>
        (mvE_wint e hφm hφ (iZc k)).const_mul _).const_mul _))
      fun y => mvE_pt e gr hg hτ0 hτ1 hncp hp hm hβ hν0 hCd hb ω hω hdr y (hφ y).1 (hφ y).2
  rw [integral_add (mvE_wint e hφm hφ iD) ((integrable_finsetSum _ fun k _ =>
        (mvE_wint e hφm hφ (iDer k)).const_mul _).const_mul _),
      integral_add iR ((integrable_finsetSum _ fun k _ =>
        (mvE_wint e hφm hφ (iZc k)).const_mul _).const_mul _),
      integral_const_mul, integral_const_mul,
      integral_finsetSum _ fun k _ => (mvE_wint e hφm hφ (iDer k)).const_mul _,
      integral_finsetSum _ fun k _ => (mvE_wint e hφm hφ (iZc k)).const_mul _] at hP
  simp only [integral_const_mul] at hP
  -- per node
  have hk : ∀ k ∈ Finset.range J, clockStep gr k *
        (ν * ca / 2 * (∫ y in torusBox e.N, φ y * moveEnergy e.N β g (e.nodeS ω k) m (b k) y) +
          2 * c₁ * ∫ y in torusBox e.N, φ y * moveCen e.N Bs g (e.nodeS ω k) m (b k) y) ≤
      ν * (clockStep gr k * ∫ y in torusBox e.N, φ y * moveDer e.N β g (W k) m (b k) y) -
        2 * (clockStep gr k * ∫ y in torusBox e.N, φ y * ∑ l ∈ Finset.range (m + 1),
          moveW β m (b k) l * (moveZ e.N g (W k) m l y - moveZ e.N g (W k) m m y)) +
        clockStep gr k *
          (2 * C₁ * (∫ y in torusBox e.N, φ y * moveBroad e.N β g (e.nodeS ω k) m (b k) cs y) +
            (ν + 2) * (Bs ^ (-20 : ℝ) * ∑ j, rowEn (scatW (e.nodeS ω k)) (siteVec e.N) j)) := by
    intro k hk
    have hkJ := Finset.mem_range.1 hk
    have h1 := hlow k hkJ
    have h2 := hcen k hkJ
    have h3 : ∫ y in torusBox e.N, φ y * moveXiMass e.N β g (e.nodeS ω k) m (b k) y ≤
        (∫ y in torusBox e.N, φ y * moveBroad e.N β g (e.nodeS ω k) m (b k) cs y) +
          Real.sqrt cs * ∫ y in torusBox e.N, φ y * moveEnergy e.N β g (e.nodeS ω k) m (b k) y := by
      rw [← integral_const_mul, ← integral_add (iBr k) ((iEn k).const_mul _)]
      refine setIntegral_mono (iXi k) ((iBr k).add ((iEn k).const_mul _)) fun y => ?_
      have := movingEnergy_broad hβ.le hgn (e.nodeS ω k) m (b k) cs y
      have h0 := (hφ y).1
      nlinarith [mul_le_mul_of_nonneg_left this h0]
    have hE0 : 0 ≤ ∫ y in torusBox e.N, φ y * moveEnergy e.N β g (e.nodeS ω k) m (b k) y :=
      setIntegral_nonneg (is_tm_box_meas _) fun y _ =>
        mul_nonneg (hφ y).1 ((mvE_Br_bd hβ.le hgn (e.nodeS ω k) m (b k) cs y).1.trans
          (mvE_Br_bd hβ.le hgn (e.nodeS ω k) m (b k) cs y).2)
    have hhk := hh k
    have hsq := Real.sqrt_nonneg cs
    have a1 := mul_le_mul_of_nonneg_left h1 (mul_nonneg hν0 hhk)
    have a2 := mul_le_mul_of_nonneg_left h2 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hhk)
    have a3 := mul_le_mul_of_nonneg_left h3 (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2)
      hC₁) hhk)
    have a4 := mul_nonneg (mul_nonneg hhk hE0) (sub_nonneg.2 hcs)
    simp only [hW]
    nlinarith
  have hsum := Finset.sum_le_sum hk
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
  simp only [hW] at hP hsum ⊢
  linarith

end PerSample

/-! ### The grid inequality -/

section Grid

variable (e : Removal) [e.IsRegular] [hν : IsProbabilityMeasure e.shift] {ng : ℕ}
  (gr : GridNodes ng)

private theorem mvE_fub {F : (ℝ × ℝ) × e.GridΩ ng → ℝ}
    (hF : Integrable F ((volume.restrict (torusBox e.N)).prod (e.gridLaw hν gr))) :
    Integrable (fun ω => ∫ y in torusBox e.N, F (y, ω)) (e.gridLaw hν gr) ∧
      ∫ ω, (∫ y in torusBox e.N, F (y, ω)) ∂(e.gridLaw hν gr) =
        ∫ p, F p ∂((volume.restrict (torusBox e.N)).prod (e.gridLaw hν gr)) :=
  haveI := is_tm_box_finite e.N
  ⟨hF.integral_prod_right, (integral_prod_symm F hF).symm⟩

omit [e.IsRegular] in
private theorem mvE_cAvg_congr {𝒜 : ℝ × ℝ → Set (e.GridΩ ng)} {F F' : ℝ × ℝ → e.GridΩ ng → ℝ}
    (h : ∀ᵐ ω ∂(e.gridLaw hν gr), ∀ y, F y ω = F' y ω) :
    e.cAvg hν gr 𝒜 F = e.cAvg hν gr 𝒜 F' := by
  unfold Removal.cAvg
  congr 1
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  refine integral_congr_ae (h.mono fun ω hω => ?_)
  by_cases hA : ω ∈ 𝒜 y
  · rw [Set.indicator_of_mem hA, Set.indicator_of_mem hA, hω y]
  · rw [Set.indicator_of_notMem hA, Set.indicator_of_notMem hA]

omit [e.IsRegular] hν in
private theorem mvE_rowEn_trans (S : Matrix (Site e.N) (Site e.N) ℂ) :
    ∑ j, rowEn (scatW S) (siteVec e.N) j = transEnergy S := by
  unfold rowEn transEnergy scatW
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [is_tm_siteVec_sq]

/-- The grid inequality: (56.3) [eq:C18] in integrated form at a fixed number of copies, with the
initial value, the angular terms and the compensated processes kept in `movingEnergy_rhs`. The
hypotheses `hdr`, `hlow`, `hcen` are the drift of the smoothed sphere test, the lower bound of the
profile derivative and the centroid comparison at the nodes (§56.2 [sub:decay-2]). -/
theorem movingEnergy_grid {C₀ L : ℝ} {g : ℝ × ℝ → ℝ} (hg : TorusDensity e.N C₀ L g)
    (hτ0 : 0 < e.τ) (hτ1 : e.τ < 1) (hncp : 0 < e.ncp) (hp : 1 ≤ (e.ncp : ℝ) * e.τ) {m : ℕ}
    (hm : (2 : ℝ) ^ m ≤ e.N) {β ν Cd ca c₁ C₁ cs Bs : ℝ} (hβ : 0 < β) (hν0 : 0 ≤ ν)
    (hCd : 0 ≤ Cd) (hC₁ : 0 ≤ C₁) (hcs : 2 * C₁ * Real.sqrt cs ≤ ν * ca / 2) {J : ℕ}
    {b : ℕ → ℝ} (hb : ∀ k < J, b (k + 1) - b k = ν * clockStep gr k)
    (hdr : ∀ᵐ ω ∂(e.gridLaw hν gr), ∀ l ≤ m, ∀ k < J, ∀ x : ℝ × ℝ,
      |clockGen (fun _ => e.shift) (fun A y _ => testQ (scatW (e.state ω.1 A y)) l x)
          (clockRung ω.2 k) (clockY ω.2 k) 0 + 2 * testZ (scatW (e.nodeS ω k)) Finset.univ l x| ≤
        Cd * testE (scatW (e.nodeS ω k))
          (initialSelected_eta e ω.1 (clockRung ω.2 k) (clockY ω.2 k)) l x)
    (hlow : ∀ k < J, ∀ S : Matrix (Site e.N) (Site e.N) ℂ, S ∈ unitaryGroup (Site e.N) ℂ →
      Sᵀ = S → ∀ φ : ℝ × ℝ → ℝ, Measurable φ → (∀ y, 0 ≤ φ y ∧ φ y ≤ 1) →
      ca * ∫ y in torusBox e.N, φ y * moveEnergy e.N β g S m (b k) y ≤
        (∫ y in torusBox e.N, φ y * moveDer e.N β g (scatW S) m (b k) y) +
          Bs ^ (-20 : ℝ) * ∑ j, rowEn (scatW S) (siteVec e.N) j)
    (hcen : ∀ k < J, ∀ S : Matrix (Site e.N) (Site e.N) ℂ, S ∈ unitaryGroup (Site e.N) ℂ →
      Sᵀ = S → ∀ φ : ℝ × ℝ → ℝ, Measurable φ → (∀ y, 0 ≤ φ y ∧ φ y ≤ 1) →
      ∫ y in torusBox e.N, φ y * ∑ l ∈ Finset.range (m + 1),
          moveW β m (b k) l * (moveZ e.N g (scatW S) m l y - moveZ e.N g (scatW S) m m y) ≤
        -(c₁ * ∫ y in torusBox e.N, φ y * moveCen e.N Bs g S m (b k) y) +
          C₁ * (∫ y in torusBox e.N, φ y * moveXiMass e.N β g S m (b k) y) +
          Bs ^ (-20 : ℝ) * ∑ j, rowEn (scatW S) (siteVec e.N) j)
    {𝒜 : ℝ × ℝ → Set (e.GridΩ ng)}
    (hS : MeasurableSet {p : (ℝ × ℝ) × e.GridΩ ng | p.2 ∈ 𝒜 p.1}) :
    e.cAvg hν gr 𝒜 (fun y ω => moveD e.N β g (scatW (e.nodeS ω J)) m (b J) y) +
        ∑ k ∈ Finset.range J, clockStep gr k *
          (ν * ca / 2 * e.cAvg hν gr 𝒜 (fun y ω => moveEnergy e.N β g (e.nodeS ω k) m (b k) y) +
            2 * c₁ * e.cAvg hν gr 𝒜 (fun y ω => moveCen e.N Bs g (e.nodeS ω k) m (b k) y)) ≤
      ((e.N : ℝ) ^ 2)⁻¹ * (∫ p, movingEnergy_rhs e gr g m J β ν Cd
          (e.m * (2 * (256 * (e.N : ℝ) ^ 2))) (m * (256 * (e.N : ℝ) ^ 2)) b p
          ∂((volume.restrict (torusBox e.N)).prod (e.gridLaw hν gr))) +
        ∑ k ∈ Finset.range J, clockStep gr k *
          (2 * C₁ * e.cAvg hν gr 𝒜 (fun y ω => moveBroad e.N β g (e.nodeS ω k) m (b k) cs y) +
            (ν + 2) * (Bs ^ (-20 : ℝ) * (((e.N : ℝ) ^ 2)⁻¹ *
              e.mean (fun w A y => transEnergy (e.state w A y)) (clockTime gr k)))) := by
  classical
  have hfin := is_tm_box_finite e.N
  have hVpos : (0 : ℝ) < (e.N : ℝ) ^ 2 := by
    have : (0 : ℝ) < e.N := by exact_mod_cast NeZero.pos e.N
    positivity
  set Λ : Measure ((ℝ × ℝ) × e.GridΩ ng) :=
    (volume.restrict (torusBox e.N)).prod (e.gridLaw hν gr) with hΛ
  set S : Set ((ℝ × ℝ) × e.GridΩ ng) := {p | p.2 ∈ 𝒜 p.1} with hSdef
  set Gd : ℕ → ℝ × ℝ → ℝ := movingEnergy_dens e.N g m with hGd
  have hGdd : ∀ l, TorusDensity e.N C₀ L (Gd l) := fun l => movingEnergy_dens_density hg m l
  have hlN : ∀ l ≤ m, (2 : ℝ) ^ l ≤ e.N := fun l hl =>
    (pow_le_pow_right₀ (by norm_num) hl).trans hm
  have hh : ∀ k, 0 ≤ clockStep gr k := is_tm_step_nonneg gr
  have hgood' : ∀ᵐ ω ∂(e.gridLaw hν gr), ∀ x, 0 ≤ e.str ω.1 x := e.grid_str_nonneg hν gr
  have hind : ∀ (X : (ℝ × ℝ) × e.GridΩ ng → ℝ) p, S.indicator 1 p * X p = S.indicator X p :=
    fun X p => by by_cases hp : p ∈ S <;> simp [Set.indicator_of_mem, Set.indicator_of_notMem, hp]
  -- the integrands on the box × grid law
  set FD : (ℝ × ℝ) × e.GridΩ ng → ℝ := fun p => ∑ l ∈ Finset.range (m + 1),
    moveW β m (b J) l *
      (initialSelected_nodePhi e (Gd m) m J p - initialSelected_nodePhi e (Gd l) l J p)
    with hFD
  set FE : ℕ → (ℝ × ℝ) × e.GridΩ ng → ℝ := fun k p =>
    moveEnergy e.N β g (e.nodeS p.2 k) m (b k) p.1 with hFE
  set FC : ℕ → (ℝ × ℝ) × e.GridΩ ng → ℝ := fun k p =>
    moveCen e.N Bs g (e.nodeS p.2 k) m (b k) p.1 with hFC
  set FB : ℕ → (ℝ × ℝ) × e.GridΩ ng → ℝ := fun k p =>
    moveBroad e.N β g (e.nodeS p.2 k) m (b k) cs p.1 with hFB
  set FR : (ℝ × ℝ) × e.GridΩ ng → ℝ := movingEnergy_rhs e gr g m J β ν Cd
    (e.m * (2 * (256 * (e.N : ℝ) ^ 2))) (m * (256 * (e.N : ℝ) ^ 2)) b with hFR
  set dk : ℕ → e.GridΩ ng → ℝ := fun k ω => ∑ j, rowEn (scatW (e.nodeS ω k)) (siteVec e.N) j
    with hdk
  have hnS : ∀ k i j, Measurable fun ω : e.GridΩ ng => e.nodeS ω k i j :=
    fun k i j => e.nodeS_measurable k i j
  have mFD : Measurable FD := Finset.measurable_sum _ fun l _ => measurable_const.mul
    ((mvE_nodePhi_meas e (hGdd m).meas m J).sub (mvE_nodePhi_meas e (hGdd l).meas l J))
  have mFE : ∀ k, Measurable (FE k) := fun k =>
    mvE_En_meas hg.meas (S := fun ω : e.GridΩ ng => e.nodeS ω k) (hnS k) β m (b k)
  have mFC : ∀ k, Measurable (FC k) := fun k =>
    mvE_Cen_meas hg.meas (S := fun ω : e.GridΩ ng => e.nodeS ω k) (hnS k) Bs m (b k)
  have mFB : ∀ k, Measurable (FB k) := fun k =>
    mvE_Br_meas hg.meas (S := fun ω : e.GridΩ ng => e.nodeS ω k) (hnS k) β m (b k) cs
  have hUω : ∀ ω : e.GridΩ ng, (∀ x, 0 ≤ e.str ω.1 x) → ∀ k,
      e.nodeS ω k ∈ unitaryGroup (Site e.N) ℂ ∧ (e.nodeS ω k)ᵀ = e.nodeS ω k := fun ω hω k =>
    e.state_unitary hτ0.le hτ1.le hω _ _
  have bFD : ∀ᵐ ω ∂(e.gridLaw hν gr), ∀ y, |FD (y, ω)| ≤ 256 * (e.N : ℝ) ^ 2 := by
    filter_upwards [hgood'] with ω hω y
    have hP : ∀ l ≤ m, 0 ≤ initialSelected_nodePhi e (Gd l) l J (y, ω) ∧
        initialSelected_nodePhi e (Gd l) l J (y, ω) ≤ 256 * (e.N : ℝ) ^ 2 := fun l hl =>
      mvE_Phi_bound e (hGdd l) hτ0 hτ1 hω (hlN l hl) _ _ y
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ l ∈ Finset.range (m + 1), |moveW β m (b J) l *
          (initialSelected_nodePhi e (Gd m) m J (y, ω) -
            initialSelected_nodePhi e (Gd l) l J (y, ω))|
        ≤ ∑ l ∈ Finset.range (m + 1), moveW β m (b J) l * (256 * (e.N : ℝ) ^ 2) :=
          Finset.sum_le_sum fun l hl => by
            have h1 := hP m le_rfl
            have h2 := hP l (Nat.lt_succ_iff.1 (Finset.mem_range.1 hl))
            rw [abs_mul, abs_of_nonneg ((moveW_prob hβ m (b J)).1 l)]
            exact mul_le_mul_of_nonneg_left (abs_le.2 ⟨by linarith, by linarith⟩)
              ((moveW_prob hβ m (b J)).1 l)
      _ = 256 * (e.N : ℝ) ^ 2 := by rw [← Finset.sum_mul, (moveW_prob hβ m (b J)).2, one_mul]
  set BE : ℕ → ℝ := fun k => ∑ j : Site e.N, C₀ / L ^ 2 * 4 *
    ∑ i : Site e.N, fsQ β (b k) ‖siteVec e.N j - siteVec e.N i‖ with hBE
  have bFE : ∀ k, ∀ᵐ ω ∂(e.gridLaw hν gr), ∀ y, |FE k (y, ω)| ≤ BE k := fun k => by
    filter_upwards [hgood'] with ω hω y
    have := mvE_En_bd hg hβ.le (hUω ω hω k).1 m (b k) y
    rw [abs_of_nonneg this.1]; exact this.2
  have bFB : ∀ k, ∀ᵐ ω ∂(e.gridLaw hν gr), ∀ y, |FB k (y, ω)| ≤ BE k := fun k => by
    filter_upwards [hgood'] with ω hω y
    have h1 := mvE_En_bd hg hβ.le (hUω ω hω k).1 m (b k) y
    have h2 := mvE_Br_bd hβ.le hg.nonneg (e.nodeS ω k) m (b k) cs y
    rw [abs_of_nonneg h2.1]; exact h2.2.trans h1.2
  have bFC : ∀ k, ∀ᵐ ω ∂(e.gridLaw hν gr), ∀ y, |FC k (y, ω)| ≤ 256 * (e.N : ℝ) ^ 2 :=
    fun k => by
      filter_upwards [hgood'] with ω hω y
      have := mvE_Cen_bd e hg (hUω ω hω k).1 hm Bs (b k) y
      rw [abs_of_nonneg this.1]; exact this.2
  have iD : Integrable (S.indicator FD) Λ := mvE_ind_integrable e gr hS mFD bFD
  have iE : ∀ k, Integrable (S.indicator (FE k)) Λ := fun k =>
    mvE_ind_integrable e gr hS (mFE k) (bFE k)
  have iC : ∀ k, Integrable (S.indicator (FC k)) Λ := fun k =>
    mvE_ind_integrable e gr hS (mFC k) (bFC k)
  have iB : ∀ k, Integrable (S.indicator (FB k)) Λ := fun k =>
    mvE_ind_integrable e gr hS (mFB k) (bFB k)
  -- the right side on the box × grid law
  have iM : ∀ l ≤ m, ∀ j, Integrable (fun p => |movingEnergy_mart e gr g m l j p|) Λ :=
    fun l hl j => mvE_integrable_prod e gr
      (continuous_abs.measurable.comp (mvE_mart_meas e gr (hGdd l).meas l j))
      (B := ∑ k ∈ Finset.range j, (2 * (256 * (e.N : ℝ) ^ 2) +
        clockStep gr k * (e.m * (2 * (256 * (e.N : ℝ) ^ 2))))) (hgood'.mono fun ω hω y => by
        rw [abs_abs]
        exact mvE_mart_bound e (hGdd l) hτ0 hτ1 hω (hlN l hl) gr j ω.2 y)
  have iP : ∀ l ≤ m, ∀ k, Integrable (initialSelected_nodePhi e (Gd l) l k) Λ := fun l hl k =>
    mvE_integrable_prod e gr (mvE_nodePhi_meas e (hGdd l).meas l k)
      (B := 256 * (e.N : ℝ) ^ 2) (hgood'.mono fun ω hω y => by
        have := mvE_Phi_bound e (hGdd l) hτ0 hτ1 hω (hlN l hl) (clockRung ω.2 k) (clockY ω.2 k) y
        change |initialSelected_phi e (Gd l) l y ω.1 (clockRung ω.2 k) (clockY ω.2 k)| ≤ _
        rw [abs_of_nonneg this.1]; exact this.2)
  have iEb : ∀ l ≤ m, ∀ k, Integrable (initialSelected_nodeE e (Gd l) l k) Λ := fun l hl k =>
    mvE_integrable_prod e gr (mvE_nodeE_meas e (hGdd l).meas l k)
      (B := 64 * ((e.N : ℝ) ^ 2 * (2 / (copyBeta e.τ e.ncp * e.τ) + 8)))
      (hgood'.mono fun ω hω y => by
        have := mvE_Ebar_bound e (hGdd l) hτ0 hτ1 hncp hp hω (hlN l hl) (clockRung ω.2 k)
          (clockY ω.2 k) y
        change |initialSelected_ebar e (Gd l) l y ω.1 (clockRung ω.2 k) (clockY ω.2 k)| ≤ _
        rw [abs_of_nonneg this.1]; exact this.2)
  have iR : Integrable FR Λ := by
    have hr : ∀ l ∈ Finset.range (m + 1), l ≤ m := fun l hl =>
      Nat.lt_succ_iff.1 (Finset.mem_range.1 hl)
    refine (((integrable_finsetSum _ fun l hl => ((iP m le_rfl 0).sub
      (iP l (hr l hl) 0)).const_mul _).add ((integrable_finsetSum _ fun k _ =>
        ((iEb m le_rfl k).add (integrable_finsetSum _ fun l hl =>
          iEb l (hr l hl) k)).const_mul _).const_mul _)).add (integrable_const _)).add
      ((iM m le_rfl J).add (integrable_finsetSum _ fun l hl => (iM l (hr l hl) J).add
        (integrable_finsetSum _ fun k _ => (iM l (hr l hl) k).const_mul _)))
  have idk : ∀ k, Integrable (dk k) (e.gridLaw hν gr) ∧ ∫ ω, dk k ω ∂(e.gridLaw hν gr) =
      e.mean (fun w A y => transEnergy (e.state w A y)) (clockTime gr k) := fun k => by
    have e1 : dk k = fun ω => transEnergy (e.state ω.1 (clockRung ω.2 k) (clockY ω.2 k)) :=
      funext fun ω => mvE_rowEn_trans e _
    rw [e1]
    exact initialSelected_node_mean e gr (G := fun w A y => transEnergy (e.state w A y))
      (fun A => initialSelected_trans_meas e A) (initialSelected_D_bound e hτ0 hτ1) k
  -- the per-sample inequality
  set LΩ : e.GridΩ ng → ℝ := fun ω => (∫ y in torusBox e.N, S.indicator FD (y, ω)) +
    ∑ k ∈ Finset.range J, clockStep gr k * (ν * ca / 2 * (∫ y in torusBox e.N,
      S.indicator (FE k) (y, ω)) + 2 * c₁ * ∫ y in torusBox e.N, S.indicator (FC k) (y, ω))
    with hLΩ
  set RΩ : e.GridΩ ng → ℝ := fun ω => (∫ y in torusBox e.N, FR (y, ω)) +
    ∑ k ∈ Finset.range J, clockStep gr k * (2 * C₁ * (∫ y in torusBox e.N,
      S.indicator (FB k) (y, ω)) + (ν + 2) * (Bs ^ (-20 : ℝ) * dk k ω)) with hRΩ
  have hpt : ∀ᵐ ω ∂(e.gridLaw hν gr), LΩ ω ≤ RΩ ω := by
    filter_upwards [hgood', hdr] with ω hω hdrω
    set φ : ℝ × ℝ → ℝ := fun y => S.indicator 1 (y, ω) with hφdef
    have hφm : Measurable φ :=
      (measurable_one.indicator hS).comp (measurable_id.prodMk measurable_const)
    have hφ : ∀ y, 0 ≤ φ y ∧ φ y ≤ 1 := fun y => by
      simp only [hφdef, Set.indicator_apply]
      split_ifs <;> norm_num
    have key := mvE_om e gr hg hτ0 hτ1 hncp hp hm hβ hν0 hCd hC₁ hcs hb ω hω hdrω hφm hφ
      (fun k hk => hlow k hk _ (hUω ω hω k).1 (hUω ω hω k).2 φ hφm hφ)
      (fun k hk => hcen k hk _ (hUω ω hω k).1 (hUω ω hω k).2 φ hφm hφ)
    have eD : ∫ y in torusBox e.N, φ y * moveD e.N β g (scatW (e.nodeS ω J)) m (b J) y =
        ∫ y in torusBox e.N, S.indicator FD (y, ω) := by
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      have h1 : moveD e.N β g (scatW (e.nodeS ω J)) m (b J) y = FD (y, ω) := by
        simp only [hFD]
        unfold moveD
        refine Finset.sum_congr rfl fun l hl => ?_
        rw [mvE_Q_eq e hg hτ0 hτ1 m hm ω hω J y,
          mvE_Q_eq e hg hτ0 hτ1 m (hlN l (Nat.lt_succ_iff.1 (Finset.mem_range.1 hl))) ω hω J y]
      dsimp only
      rw [h1]
      exact hind FD (y, ω)
    have eX : ∀ X : (ℝ × ℝ) × e.GridΩ ng → ℝ, ∫ y in torusBox e.N, φ y * X (y, ω) =
        ∫ y in torusBox e.N, S.indicator X (y, ω) := fun X =>
      integral_congr_ae (ae_of_all _ fun y => hind X (y, ω))
    have hL : LΩ ω = (∫ y in torusBox e.N, φ y * moveD e.N β g (scatW (e.nodeS ω J)) m (b J) y) +
        ∑ k ∈ Finset.range J, clockStep gr k *
          (ν * ca / 2 * (∫ y in torusBox e.N, φ y * moveEnergy e.N β g (e.nodeS ω k) m (b k) y) +
            2 * c₁ * ∫ y in torusBox e.N, φ y * moveCen e.N Bs g (e.nodeS ω k) m (b k) y) := by
      rw [eD]
      exact congrArg _ (Finset.sum_congr rfl fun k _ => by rw [eX (FE k), eX (FC k)])
    have hR : RΩ ω = (∫ y in torusBox e.N, movingEnergy_rhs e gr g m J β ν Cd
          (e.m * (2 * (256 * (e.N : ℝ) ^ 2))) (m * (256 * (e.N : ℝ) ^ 2)) b (y, ω)) +
        ∑ k ∈ Finset.range J, clockStep gr k *
          (2 * C₁ * (∫ y in torusBox e.N, φ y * moveBroad e.N β g (e.nodeS ω k) m (b k) cs y) +
            (ν + 2) * (Bs ^ (-20 : ℝ) * ∑ j, rowEn (scatW (e.nodeS ω k)) (siteVec e.N) j)) :=
      congrArg _ (Finset.sum_congr rfl fun k _ => by rw [eX (FB k)])
    rw [hL, hR]
    exact key
  -- integration over the grid law
  have fD := mvE_fub e gr iD
  have fE := fun k => mvE_fub e gr (iE k)
  have fC := fun k => mvE_fub e gr (iC k)
  have fB := fun k => mvE_fub e gr (iB k)
  have fR := mvE_fub e gr iR
  have iLk : ∀ k, Integrable (fun ω => clockStep gr k * (ν * ca / 2 * (∫ y in torusBox e.N,
      S.indicator (FE k) (y, ω)) + 2 * c₁ * ∫ y in torusBox e.N, S.indicator (FC k) (y, ω)))
      (e.gridLaw hν gr) := fun k =>
    (((fE k).1.const_mul _).add ((fC k).1.const_mul _)).const_mul _
  have iRk : ∀ k, Integrable (fun ω => clockStep gr k * (2 * C₁ * (∫ y in torusBox e.N,
      S.indicator (FB k) (y, ω)) + (ν + 2) * (Bs ^ (-20 : ℝ) * dk k ω))) (e.gridLaw hν gr) :=
    fun k => (((fB k).1.const_mul _).add (((idk k).1.const_mul _).const_mul _)).const_mul _
  have hmono := integral_mono_ae (fD.1.add (integrable_finsetSum _ fun k _ => iLk k))
    (fR.1.add (integrable_finsetSum _ fun k _ => iRk k)) hpt
  simp only [Pi.add_apply] at hmono
  rw [integral_add fD.1 (integrable_finsetSum _ fun k _ => iLk k),
    integral_add fR.1 (integrable_finsetSum _ fun k _ => iRk k),
    integral_finsetSum _ fun k _ => iLk k, integral_finsetSum _ fun k _ => iRk k, fD.2, fR.2]
    at hmono
  have eL : ∀ k, ∫ ω, clockStep gr k * (ν * ca / 2 * (∫ y in torusBox e.N,
      S.indicator (FE k) (y, ω)) + 2 * c₁ * ∫ y in torusBox e.N, S.indicator (FC k) (y, ω))
        ∂(e.gridLaw hν gr) =
      clockStep gr k * (ν * ca / 2 * ∫ p, S.indicator (FE k) p ∂Λ +
        2 * c₁ * ∫ p, S.indicator (FC k) p ∂Λ) := fun k => by
    rw [integral_const_mul, integral_add ((fE k).1.const_mul _) ((fC k).1.const_mul _),
      integral_const_mul, integral_const_mul, (fE k).2, (fC k).2]
  have eR : ∀ k, ∫ ω, clockStep gr k * (2 * C₁ * (∫ y in torusBox e.N,
      S.indicator (FB k) (y, ω)) + (ν + 2) * (Bs ^ (-20 : ℝ) * dk k ω)) ∂(e.gridLaw hν gr) =
      clockStep gr k * (2 * C₁ * ∫ p, S.indicator (FB k) p ∂Λ + (ν + 2) * (Bs ^ (-20 : ℝ) *
        e.mean (fun w A y => transEnergy (e.state w A y)) (clockTime gr k))) := fun k => by
    rw [integral_const_mul, integral_add ((fB k).1.const_mul _)
      (((idk k).1.const_mul _).const_mul _), integral_const_mul, integral_const_mul,
      integral_const_mul, (fB k).2, (idk k).2]
  simp only [eL, eR] at hmono
  -- the averages
  have aD : e.cAvg hν gr 𝒜 (fun y ω => moveD e.N β g (scatW (e.nodeS ω J)) m (b J) y) =
      ((e.N : ℝ) ^ 2)⁻¹ * ∫ p, S.indicator FD p ∂Λ := by
    rw [mvE_cAvg_congr e gr (F' := fun y ω => FD (y, ω)) (hgood'.mono fun ω hω y => by
      simp only [hFD]
      unfold moveD
      refine Finset.sum_congr rfl fun l hl => ?_
      rw [mvE_Q_eq e hg hτ0 hτ1 m hm ω hω J y,
        mvE_Q_eq e hg hτ0 hτ1 m (hlN l (Nat.lt_succ_iff.1 (Finset.mem_range.1 hl))) ω hω J y])]
    exact mvE_cAvg_eq e gr hS (F := fun y ω => FD (y, ω)) mFD bFD
  have aE : ∀ k, e.cAvg hν gr 𝒜 (fun y ω => moveEnergy e.N β g (e.nodeS ω k) m (b k) y) =
      ((e.N : ℝ) ^ 2)⁻¹ * ∫ p, S.indicator (FE k) p ∂Λ := fun k =>
    mvE_cAvg_eq e gr hS (F := fun y ω => FE k (y, ω)) (mFE k) (bFE k)
  have aC : ∀ k, e.cAvg hν gr 𝒜 (fun y ω => moveCen e.N Bs g (e.nodeS ω k) m (b k) y) =
      ((e.N : ℝ) ^ 2)⁻¹ * ∫ p, S.indicator (FC k) p ∂Λ := fun k =>
    mvE_cAvg_eq e gr hS (F := fun y ω => FC k (y, ω)) (mFC k) (bFC k)
  have aB : ∀ k, e.cAvg hν gr 𝒜 (fun y ω => moveBroad e.N β g (e.nodeS ω k) m (b k) cs y) =
      ((e.N : ℝ) ^ 2)⁻¹ * ∫ p, S.indicator (FB k) p ∂Λ := fun k =>
    mvE_cAvg_eq e gr hS (F := fun y ω => FB k (y, ω)) (mFB k) (bFB k)
  rw [aD]
  simp only [aE, aC, aB]
  have hVi : 0 ≤ ((e.N : ℝ) ^ 2)⁻¹ := by positivity
  have h2 := mul_le_mul_of_nonneg_left hmono hVi
  have eL' : ((e.N : ℝ) ^ 2)⁻¹ * (∫ p, S.indicator FD p ∂Λ + ∑ k ∈ Finset.range J,
      clockStep gr k * (ν * ca / 2 * ∫ p, S.indicator (FE k) p ∂Λ +
        2 * c₁ * ∫ p, S.indicator (FC k) p ∂Λ)) =
      ((e.N : ℝ) ^ 2)⁻¹ * ∫ p, S.indicator FD p ∂Λ + ∑ k ∈ Finset.range J, clockStep gr k *
        (ν * ca / 2 * (((e.N : ℝ) ^ 2)⁻¹ * ∫ p, S.indicator (FE k) p ∂Λ) +
          2 * c₁ * (((e.N : ℝ) ^ 2)⁻¹ * ∫ p, S.indicator (FC k) p ∂Λ)) := by
    rw [mul_add, Finset.mul_sum]
    exact congrArg _ (Finset.sum_congr rfl fun k _ => by ring)
  have eR' : ((e.N : ℝ) ^ 2)⁻¹ * (∫ p, FR p ∂Λ + ∑ k ∈ Finset.range J,
      clockStep gr k * (2 * C₁ * ∫ p, S.indicator (FB k) p ∂Λ + (ν + 2) * (Bs ^ (-20 : ℝ) *
        e.mean (fun w A y => transEnergy (e.state w A y)) (clockTime gr k)))) =
      ((e.N : ℝ) ^ 2)⁻¹ * ∫ p, FR p ∂Λ + ∑ k ∈ Finset.range J, clockStep gr k *
        (2 * C₁ * (((e.N : ℝ) ^ 2)⁻¹ * ∫ p, S.indicator (FB k) p ∂Λ) +
          (ν + 2) * (Bs ^ (-20 : ℝ) * (((e.N : ℝ) ^ 2)⁻¹ *
            e.mean (fun w A y => transEnergy (e.state w A y)) (clockTime gr k)))) := by
    rw [mul_add, Finset.mul_sum]
    exact congrArg _ (Finset.sum_congr rfl fun k _ => by ring)
  rw [eL', eR'] at h2
  exact h2

end Grid

end AndersonEdge
