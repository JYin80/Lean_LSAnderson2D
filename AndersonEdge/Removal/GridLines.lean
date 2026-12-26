module

public import AndersonEdge.Removal.Basic
public import AndersonEdge.Removal.FrozenGen
public import AndersonEdge.Removal.StageDefs
public import AndersonEdge.Removal.GridDoob
public import Anderson2D.Profiles.GridLines

/-!
# The two integrated lines of the score recursion

The score recursion of §54.5 on the clock grid.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Complex Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace AndersonEdge

open Anderson2D Anderson2D.Variation
open Anderson2D.Transmission Anderson2D.Sampling Anderson2D.Boundary Anderson2D.Clock
open Anderson2D.Grid Anderson2D.Transmission.Resonant

section Unitary

open ComplexConjugate

variable {κ : Type*} [Fintype κ] [DecidableEq κ]
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The rows of a unitary matrix are orthonormal. -/
private theorem gl_row {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) (a c : κ) :
    ∑ l, S a l * conj (S c l) = if a = c then 1 else 0 := by
  have h := congrFun (congrFun (Matrix.mem_unitaryGroup_iff.mp hS) a) c
  simpa [Matrix.mul_apply, Matrix.one_apply] using h

/-- The columns of a unitary matrix are orthonormal. -/
private theorem gl_col {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) (l m : κ) :
    ∑ k, conj (S k l) * S k m = if l = m then 1 else 0 := by
  have h := congrFun (congrFun (Matrix.mem_unitaryGroup_iff'.mp hS) l) m
  simpa [Matrix.mul_apply, Matrix.one_apply] using h

/-- `Σ_c |S_ac|² = 1`. -/
private theorem gl_row_norm {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) (a : κ) :
    ∑ c, ‖S a c‖ ^ 2 = 1 := by
  have h := congrArg Complex.re (gl_row hS a a)
  rw [Complex.re_sum] at h
  simp only [ite_true, Complex.one_re] at h
  rw [← h]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]

/-- `Σ_a |S_ac|² = 1`. -/
private theorem gl_col_norm {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) (c : κ) :
    ∑ a, ‖S a c‖ ^ 2 = 1 := by
  have h := congrArg Complex.re (gl_col hS c c)
  rw [Complex.re_sum] at h
  simp only [ite_true, Complex.one_re] at h
  rw [← h]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]

/-- `ϖ_a = Σ_{c ≠ a} |S_ac|²`. -/
private theorem gl_cAp_row {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) (a : κ) :
    cAp S a = ∑ c ∈ Finset.univ.erase a, ‖S a c‖ ^ 2 := by
  have h := gl_row_norm hS a
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)] at h
  rw [cAp]
  linarith

/-- `ϖ_c = Σ_{a ≠ c} |S_ac|²`. -/
private theorem gl_cAp_col {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) (c : κ) :
    cAp S c = ∑ a ∈ Finset.univ.erase c, ‖S a c‖ ^ 2 := by
  have h := gl_col_norm hS c
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c)] at h
  rw [cAp]
  linarith

/-- `0 ≤ ϖ_a`. -/
private theorem gl_cAp_nonneg {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) (a : κ) :
    0 ≤ cAp S a := by
  rw [gl_cAp_row hS]
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

omit [Fintype κ] [DecidableEq κ] in
/-- `ϖ_a ≤ 1`. -/
private theorem gl_cAp_le_one (S : Matrix κ κ ℂ) (a : κ) : cAp S a ≤ 1 := by
  rw [cAp]
  nlinarith [sq_nonneg ‖S a a‖]

/-- `|S_ac|² ≤ ϖ_a` for `c ≠ a`. -/
private theorem gl_sq_le_cAp {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) {a c : κ}
    (h : c ≠ a) : ‖S a c‖ ^ 2 ≤ cAp S a := by
  rw [gl_cAp_row hS]
  exact Finset.single_le_sum (f := fun c => ‖S a c‖ ^ 2) (fun _ _ => sq_nonneg _)
    (Finset.mem_erase.mpr ⟨h, Finset.mem_univ c⟩)

/-- `|S_ca|² ≤ ϖ_a` for `c ≠ a`. -/
private theorem gl_sq_le_cAp' {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) {a c : κ}
    (h : c ≠ a) : ‖S c a‖ ^ 2 ≤ cAp S a := by
  rw [gl_cAp_col hS]
  exact Finset.single_le_sum (f := fun c => ‖S c a‖ ^ 2) (fun _ _ => sq_nonneg _)
    (Finset.mem_erase.mpr ⟨h, Finset.mem_univ c⟩)

end Unitary

section PhysState

variable {N : ℕ} [NeZero N] {ncp : ℕ}

omit [NeZero N] in
/-- `t_x ≥ τ`. -/
private theorem gl_copyT_ge {τ : ℝ} (hτ1 : τ ≤ 1) (A : Finset (Site N × Fin ncp))
    (x : Site N) : τ ≤ copyT τ A x := by
  unfold copyT copyBeta
  have : 0 ≤ (1 - τ) / (ncp : ℝ) * openCount A x :=
    mul_nonneg (div_nonneg (by linarith) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  linarith

/-- The state is unitary and symmetric when the argument is invertible and `σ ≥ 0`. -/
private theorem gl_state_unitary {H : Matrix (Site N) (Site N) ℝ} (hH : Hᵀ = H)
    {σ : Site N → ℝ} (hσ : ∀ x, 0 ≤ σ x) {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ ≤ 1)
    {A : Finset (Site N × Fin ncp)} {y : Site N × Fin ncp → ℝ} {E : ℝ}
    (hinv : IsUnit (scatArg (physHam H σ A y) (physAbsorb σ τ A) E 0).det) :
    physCopyState H σ τ A y E ∈ unitaryGroup (Site N) ℂ ∧
      (physCopyState H σ τ A y E)ᵀ = physCopyState H σ τ A y E := by
  have hH' : (physHam H σ A y)ᵀ = physHam H σ A y := by
    simp only [physHam, Matrix.transpose_add, Matrix.diagonal_transpose, hH]
  have ha : ∀ x, 0 ≤ physAbsorb σ τ A x := fun x =>
    mul_nonneg (hσ x) (hτ0.le.trans (gl_copyT_ge hτ1 A x))
  exact ⟨scatMatrix_mem_unitaryGroup hH' ha E hinv, scatMatrix_transpose hH' _ E 0⟩

end PhysState

section Shifts

/-- `y ↦ z(y) = (y + iβ)/(y − iβ)` is injective for `β ≠ 0`. -/
private theorem gl_closePhase_inj {β : ℝ} (hβ : β ≠ 0) : Function.Injective (closePhase β) := by
  have hne : ∀ y : ℝ, ((y : ℂ) - β * Complex.I) ≠ 0 := fun y h => by
    have := congrArg Complex.im h
    simp only [Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_im, Complex.I_re, Complex.zero_im] at this
    apply hβ
    linarith
  intro y y' h
  simp only [closePhase] at h
  rw [div_eq_div_iff (hne y) (hne y')] at h
  have him := congrArg Complex.im h
  simp only [Complex.mul_im, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.I_re, Complex.I_im] at him
  have : β * (y' - y) = 0 := by linarith
  rcases mul_eq_zero.mp this with h1 | h1
  · exact absurd h1 hβ
  · linarith

/-- The phases with `1 − z(y) s = 0` form a null set of an absolutely continuous law. -/
private theorem gl_bad_null {ν : Measure ℝ} (hac : ν ≪ volume) {β : ℝ} (hβ : β ≠ 0) (s : ℂ) :
    ∀ᵐ y ∂ν, 1 - closePhase β y * s ≠ 0 := by
  rw [ae_iff]
  refine hac ?_
  have hsub : {y : ℝ | ¬(1 - closePhase β y * s ≠ 0)}.Subsingleton := by
    intro y hy y' hy'
    simp only [ne_eq, not_not, Set.mem_ofPred_eq] at hy hy'
    have hs : s ≠ 0 := by rintro rfl; simp at hy
    apply gl_closePhase_inj hβ
    have : closePhase β y * s = closePhase β y' * s := by linear_combination hy' - hy
    exact mul_right_cancel₀ hs this
  exact hsub.countable.measure_zero volume

/-- For a positive scale the shift law is absolutely continuous. -/
private theorem gl_shift_ac (χ : ℝ → ℝ) (Λ : ℝ) {β : ℝ≥0} (hβ : β ≠ 0) :
    shiftLaw χ Λ β ≪ volume := by
  rw [shiftLaw]
  refine Measure.AbsolutelyContinuous.smul_left ?_ _
  refine (withDensity_absolutelyContinuous _ _).trans ?_
  rw [ProbabilityTheory.cauchyMeasure_of_scale_ne_zero 0 hβ]
  exact withDensity_absolutelyContinuous _ _

end Shifts

section Func

open ComplexConjugate

variable {κ : Type*} [Fintype κ] [DecidableEq κ]
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- `d_a = Σ_l |S_al|² ‖X_l − X_a‖²` for unitary `S`. -/
private theorem gl_cRowE_eq {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) (X : κ → F)
    (a : κ) : cRowE S X a = ∑ l, ‖S a l‖ ^ 2 * ‖X l - X a‖ ^ 2 := by
  rw [cRowE, ← (variations_le hS X).1 a, rowEn]
  refine Finset.sum_congr rfl fun l _ => ?_
  by_cases h : a = l
  · subst h; simp
  · simp [scatW, Matrix.sub_apply, Matrix.one_apply_ne h, norm_sub_rev (X a) (X l)]

/-- `d_a = Σ_{l ≠ a} |S_al|² ‖X_l − X_a‖²`. -/
private theorem gl_cRowE_erase {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) (X : κ → F)
    (a : κ) : cRowE S X a = ∑ l ∈ Finset.univ.erase a, ‖S a l‖ ^ 2 * ‖X l - X a‖ ^ 2 := by
  rw [gl_cRowE_eq hS, ← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
  simp

/-- `0 ≤ d_a`. -/
private theorem gl_cRowE_nonneg (S : Matrix κ κ ℂ) (X : κ → F) (a : κ) : 0 ≤ cRowE S X a :=
  Finset.sum_nonneg fun _ _ => by unfold vecYsq; positivity

/-- `D_a = Σ_l |S_al|² (X_l − X_a)` for unitary `S`. -/
private theorem gl_vecD_eq {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) (X : κ → F) (a : κ) :
    vecD S X a = ∑ l, ‖S a l‖ ^ 2 • (X l - X a) := by
  have hre : ∀ l, (S a l * conj (S a l)).re = ‖S a l‖ ^ 2 := fun l => by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  simp only [vecD, vecY, ite_true, hre, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul,
    gl_row_norm hS a, one_smul]

/-- `D_a = Σ_{l ≠ a} |S_al|² (X_l − X_a)`. -/
private theorem gl_vecD_erase {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) (X : κ → F)
    (a : κ) : vecD S X a = ∑ l ∈ Finset.univ.erase a, ‖S a l‖ ^ 2 • (X l - X a) := by
  rw [gl_vecD_eq hS, ← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
  simp

omit [Fintype κ] [DecidableEq κ] [InnerProductSpace ℝ F] in
/-- `‖X_l − X_a‖ ≤ √B` from `‖X_l − X_a‖² ≤ B`. -/
private theorem gl_norm_le_sqrt {X : κ → F} {B : ℝ} (hB : ∀ l a, ‖X l - X a‖ ^ 2 ≤ B)
    (l a : κ) : ‖X l - X a‖ ≤ Real.sqrt B := by
  have := Real.abs_le_sqrt (hB l a)
  rwa [abs_of_nonneg (norm_nonneg _)] at this

/-- `|D_a| ≤ √B ϖ_a` when all pairwise squared distances are at most `B`. -/
private theorem gl_vecD_le {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) {X : κ → F} {B : ℝ}
    (hB : ∀ l a, ‖X l - X a‖ ^ 2 ≤ B) (a : κ) : ‖vecD S X a‖ ≤ Real.sqrt B * cAp S a := by
  rw [gl_vecD_erase hS, gl_cAp_row hS, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => ?_)
  rw [norm_smul, Real.norm_of_nonneg (sq_nonneg _), mul_comm]
  exact mul_le_mul_of_nonneg_right (gl_norm_le_sqrt hB l a) (sq_nonneg _)

/-- `d_a ≤ B ϖ_a` when all pairwise squared distances are at most `B`. -/
private theorem gl_cRowE_le {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) {X : κ → F} {B : ℝ}
    (hB : ∀ l a, ‖X l - X a‖ ^ 2 ≤ B) (a : κ) : cRowE S X a ≤ B * cAp S a := by
  rw [gl_cRowE_erase hS, gl_cAp_row hS, Finset.mul_sum]
  refine Finset.sum_le_sum fun l _ => ?_
  rw [mul_comm B]
  exact mul_le_mul_of_nonneg_left (hB l a) (sq_nonneg _)

/-- `Σ_a d̂_a ≤ |κ| B` for unitary `S` when all pairwise squared distances are at most `B`. -/
private theorem gl_bound_dg {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) {X : κ → F} {B : ℝ}
    (hB : ∀ l a, ‖X l - X a‖ ^ 2 ≤ B) : 0 ≤ ∑ a, cRowE S X a ∧
      ∑ a, cRowE S X a ≤ Fintype.card κ * B := by
  refine ⟨Finset.sum_nonneg fun a _ => gl_cRowE_nonneg S X a, ?_⟩
  calc ∑ a, cRowE S X a ≤ ∑ _a : κ, B := Finset.sum_le_sum fun a _ => by
        have h0 : 0 ≤ B := by have := hB a a; simpa using this
        have := gl_cRowE_le hS hB a
        have h1 := gl_cAp_le_one S a
        nlinarith [gl_cAp_nonneg hS a]
    _ = _ := by simp

/-- `0 ≤ V₀(θ) ≤ |κ| B` for unitary `S`, `θ ∈ [0, 1]`. -/
private theorem gl_bound_V0 {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) {X : κ → F} {B : ℝ}
    (hB : ∀ l a, ‖X l - X a‖ ^ 2 ≤ B) {θ : κ → ℝ} (hθ : ∀ a, 0 ≤ θ a ∧ θ a ≤ 1) (𝒜 : Finset κ) :
    0 ≤ scoreV0 𝒜 S X θ ∧ scoreV0 𝒜 S X θ ≤ Fintype.card κ * B := by
  have hterm : ∀ a, 0 ≤ θ a * ‖vecD S X a‖ ^ 2 / cAp S a ∧
      θ a * ‖vecD S X a‖ ^ 2 / cAp S a ≤ B := by
    intro a
    have hB0 : 0 ≤ B := by have := hB a a; simpa using this
    have hap := gl_cAp_nonneg hS a
    refine ⟨div_nonneg (mul_nonneg (hθ a).1 (sq_nonneg _)) hap, ?_⟩
    rcases hap.eq_or_lt with h | h
    · rw [← h, div_zero]; exact hB0
    · rw [div_le_iff₀ h]
      have hD := gl_vecD_le hS hB a
      have h2 : ‖vecD S X a‖ ^ 2 ≤ B * cAp S a ^ 2 := by
        calc ‖vecD S X a‖ ^ 2 ≤ (Real.sqrt B * cAp S a) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) hD 2
          _ = B * cAp S a ^ 2 := by rw [mul_pow, Real.sq_sqrt hB0]
      have h1 := gl_cAp_le_one S a
      calc θ a * ‖vecD S X a‖ ^ 2 ≤ 1 * ‖vecD S X a‖ ^ 2 :=
            mul_le_mul_of_nonneg_right (hθ a).2 (sq_nonneg _)
        _ ≤ B * cAp S a ^ 2 := by linarith
        _ ≤ B * cAp S a := by nlinarith [mul_nonneg hB0 h.le]
  refine ⟨Finset.sum_nonneg fun a _ => (hterm a).1, ?_⟩
  calc scoreV0 𝒜 S X θ ≤ ∑ _a ∈ 𝒜, B := Finset.sum_le_sum fun a _ => (hterm a).2
    _ ≤ ∑ _a : κ, B := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        fun a _ _ => by have := hB a a; simpa using this
    _ = _ := by simp

/-- `0 ≤ ĥ_ac ≤ 1` for unitary `S`. -/
private theorem gl_cH_mem {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) (a c : κ) :
    0 ≤ cH S a c ∧ cH S a c ≤ 1 := by
  have hu : 0 ≤ cU S a c :=
    div_nonneg (sq_nonneg _) (mul_nonneg (gl_cAp_nonneg hS a) (gl_cAp_nonneg hS c))
  unfold cH
  refine ⟨div_nonneg hu (by linarith), ?_⟩
  rw [div_le_one (by linarith)]
  linarith

/-- `0 ≤ V₁^∧(θ) ≤ |κ| B` for unitary `S`, `θ ∈ [0, 1]`. -/
private theorem gl_bound_V1 {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) {X : κ → F} {B : ℝ}
    (hB : ∀ l a, ‖X l - X a‖ ^ 2 ≤ B) {θ : κ → ℝ} (hθ : ∀ a, 0 ≤ θ a ∧ θ a ≤ 1) (𝒜 : Finset κ) :
    0 ≤ scoreV1and 𝒜 S X θ ∧ scoreV1and 𝒜 S X θ ≤ Fintype.card κ * B := by
  have hY : ∀ a c, 0 ≤ vecYsq S X a c := fun a c => by unfold vecYsq; positivity
  have hterm : ∀ a c, 0 ≤ θ a * θ c * cH S a c * vecYsq S X a c ∧
      θ a * θ c * cH S a c * vecYsq S X a c ≤ vecYsq S X a c := fun a c => by
    have h1 := gl_cH_mem hS a c
    have ha := hθ a
    have hc := hθ c
    have hp : 0 ≤ θ a * θ c * cH S a c := mul_nonneg (mul_nonneg ha.1 hc.1) h1.1
    refine ⟨mul_nonneg hp (hY a c), ?_⟩
    have : θ a * θ c * cH S a c ≤ 1 := by
      have e1 : θ a * θ c ≤ 1 := by nlinarith [ha.1, hc.1, ha.2, hc.2]
      nlinarith [mul_nonneg ha.1 hc.1, h1.1, h1.2]
    nlinarith [hY a c]
  refine ⟨Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun c _ => (hterm a c).1, ?_⟩
  calc scoreV1and 𝒜 S X θ ≤ ∑ a ∈ 𝒜, ∑ c ∈ 𝒜.erase a, vecYsq S X a c :=
        Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun c _ => (hterm a c).2
    _ ≤ ∑ a ∈ 𝒜, ∑ c, vecYsq S X a c := Finset.sum_le_sum fun a _ =>
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun c _ _ => hY a c
    _ ≤ ∑ a, ∑ c, vecYsq S X a c := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        fun a _ _ => Finset.sum_nonneg fun c _ => hY a c
    _ = ∑ a, cRowE S X a := rfl
    _ ≤ _ := (gl_bound_dg hS hB).2

end Func

section Meas

variable {κ : Type*} [Fintype κ] [DecidableEq κ]
variable {Q : Type*} [MeasurableSpace Q]

private theorem gl_vecY1_meas {S : Q → Matrix κ κ ℂ} (hS : ∀ i k, Measurable fun p => S p i k)
    {X : Q → κ → EuclideanSpace ℝ (Fin 5)} (hX : ∀ l, Measurable fun p => X p l) (i k : κ) :
    Measurable fun p => (vecY (S p) (X p) i k).1 := by
  have h1 : ∀ l, Measurable fun p => (S p i l * (starRingEnd ℂ) (S p k l)).re :=
    fun l => Complex.measurable_re.comp
      ((hS i l).mul (Complex.continuous_conj.measurable.comp (hS k l)))
  unfold vecY
  simp only
  refine Measurable.sub (Finset.measurable_sum _ fun l _ => (h1 l).smul (hX l)) ?_
  split_ifs
  · exact hX i
  · exact measurable_const

private theorem gl_vecY2_meas {S : Q → Matrix κ κ ℂ} (hS : ∀ i k, Measurable fun p => S p i k)
    {X : Q → κ → EuclideanSpace ℝ (Fin 5)} (hX : ∀ l, Measurable fun p => X p l) (i k : κ) :
    Measurable fun p => (vecY (S p) (X p) i k).2 := by
  have h2 : ∀ l, Measurable fun p => (S p i l * (starRingEnd ℂ) (S p k l)).im :=
    fun l => Complex.measurable_im.comp
      ((hS i l).mul (Complex.continuous_conj.measurable.comp (hS k l)))
  unfold vecY
  simp only
  exact Finset.measurable_sum _ fun l _ => (h2 l).smul (hX l)

private theorem gl_vecYsq_meas {S : Q → Matrix κ κ ℂ} (hS : ∀ i k, Measurable fun p => S p i k)
    {X : Q → κ → EuclideanSpace ℝ (Fin 5)} (hX : ∀ l, Measurable fun p => X p l) (i k : κ) :
    Measurable fun p => vecYsq (S p) (X p) i k :=
  ((gl_vecY1_meas hS hX i k).norm.pow_const 2).add ((gl_vecY2_meas hS hX i k).norm.pow_const 2)

private theorem gl_cAp_meas {S : Q → Matrix κ κ ℂ} (hS : ∀ i k, Measurable fun p => S p i k)
    (a : κ) : Measurable fun p => cAp (S p) a :=
  measurable_const.sub ((hS a a).norm.pow_const 2)

private theorem gl_cH_meas {S : Q → Matrix κ κ ℂ} (hS : ∀ i k, Measurable fun p => S p i k)
    (a c : κ) : Measurable fun p => cH (S p) a c := by
  have hU : Measurable fun p => cU (S p) a c :=
    ((hS a c).norm.pow_const 2).div ((gl_cAp_meas hS a).mul (gl_cAp_meas hS c))
  unfold cH
  exact hU.div (measurable_const.add hU)

private theorem gl_dg_meas {S : Q → Matrix κ κ ℂ} (hS : ∀ i k, Measurable fun p => S p i k)
    {X : Q → κ → EuclideanSpace ℝ (Fin 5)} (hX : ∀ l, Measurable fun p => X p l) :
    Measurable fun p => ∑ a, cRowE (S p) (X p) a :=
  Finset.measurable_sum _ fun a _ => Finset.measurable_sum _ fun c _ => gl_vecYsq_meas hS hX a c

private theorem gl_V0_meas {S : Q → Matrix κ κ ℂ} (hS : ∀ i k, Measurable fun p => S p i k)
    {X : Q → κ → EuclideanSpace ℝ (Fin 5)} (hX : ∀ l, Measurable fun p => X p l)
    {θ : Q → κ → ℝ} (hθ : ∀ a, Measurable fun p => θ p a)
    (𝒜 : Finset κ) : Measurable fun p => scoreV0 𝒜 (S p) (X p) (θ p) := by
  unfold scoreV0
  refine Finset.measurable_sum _ fun a _ => ?_
  have hD : Measurable fun p => ‖vecD (S p) (X p) a‖ := (gl_vecY1_meas hS hX a a).norm
  exact ((hθ a).mul (hD.pow_const 2)).div (gl_cAp_meas hS a)

private theorem gl_V1_meas {S : Q → Matrix κ κ ℂ} (hS : ∀ i k, Measurable fun p => S p i k)
    {X : Q → κ → EuclideanSpace ℝ (Fin 5)} (hX : ∀ l, Measurable fun p => X p l)
    {θ : Q → κ → ℝ} (hθ : ∀ a, Measurable fun p => θ p a)
    (𝒜 : Finset κ) : Measurable fun p => scoreV1and 𝒜 (S p) (X p) (θ p) := by
  unfold scoreV1and
  exact Finset.measurable_sum _ fun a _ => Finset.measurable_sum _ fun c _ =>
    (((hθ a).mul (hθ c)).mul (gl_cH_meas hS a c)).mul (gl_vecYsq_meas hS hX a c)

end Meas

section Dich

variable {N : ℕ} [NeZero N] {ncp : ℕ}

/-- The argument of the resolvent applied to a vector. -/
private theorem gl_arg_mulVec (H : Matrix (Site N) (Site N) ℝ) (σ : Site N → ℝ) (τ : ℝ)
    (A : Finset (Site N × Fin ncp)) (y : Site N × Fin ncp → ℝ) (E : ℝ) (v : Site N → ℂ)
    (x : Site N) :
    (scatArg (physHam H σ A y) (physAbsorb σ τ A) E 0 *ᵥ v) x =
      (H.map (fun t => (t : ℂ)) *ᵥ v) x +
        (((∑ k, if (x, k) ∈ A then σ x * y (x, k) else 0 : ℝ) : ℂ) - E -
          Complex.I * (physAbsorb σ τ A x : ℂ)) * v x := by
  have e1 : (physHam H σ A y).map (fun t => (t : ℂ)) = H.map (fun t => (t : ℂ)) +
      Matrix.diagonal fun x => (((∑ k, if (x, k) ∈ A then σ x * y (x, k) else 0 : ℝ)) : ℂ) := by
    ext i k
    simp only [physHam, Matrix.map_apply, Matrix.add_apply, Matrix.diagonal_apply,
      Complex.ofReal_add]
    split_ifs <;> simp
  simp only [scatArg]
  rw [e1]
  simp only [Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec_diagonal,
    Complex.ofReal_zero, mul_zero, zero_mul, sub_zero]
  ring

/-- Singularity of the argument does not depend on the closed copies and their shifts: a
kernel vector vanishes on the sites of positive strength. -/
private theorem gl_dichotomy {H : Matrix (Site N) (Site N) ℝ} (hH : Hᵀ = H)
    {σ : Site N → ℝ} (hσ : ∀ x, 0 ≤ σ x) {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) {E : ℝ}
    {A₁ A₂ : Finset (Site N × Fin ncp)} {y₁ y₂ : Site N × Fin ncp → ℝ}
    (h : ¬ IsUnit (scatArg (physHam H σ A₁ y₁) (physAbsorb σ τ A₁) E 0).det) :
    ¬ IsUnit (scatArg (physHam H σ A₂ y₂) (physAbsorb σ τ A₂) E 0).det := by
  rw [isUnit_iff_ne_zero, not_not] at h ⊢
  obtain ⟨v, hv, hMv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
  have ht : ∀ (A : Finset (Site N × Fin ncp)) x, 0 < copyT τ A x := fun A x => by
    unfold copyT copyBeta
    have : 0 ≤ (1 - τ) / ncp := div_nonneg (by linarith) (Nat.cast_nonneg _)
    have := Nat.cast_nonneg (α := ℝ) (openCount A x)
    positivity
  have ha : ∀ x, 0 ≤ physAbsorb σ τ A₁ x := fun x =>
    mul_nonneg (hσ x) (ht A₁ x).le
  have hH₁ : (physHam H σ A₁ y₁)ᵀ = physHam H σ A₁ y₁ := by
    simp only [physHam, Matrix.transpose_add, Matrix.diagonal_transpose, hH]
  -- `Σ a_x |v_x|² = 0`
  have hHerm : ((physHam H σ A₁ y₁).map (fun t => (t : ℂ))).IsHermitian := by
    unfold Matrix.IsHermitian
    ext i k
    have := congrFun (congrFun hH₁ i) k
    simp only [Matrix.transpose_apply] at this
    simp [Matrix.conjTranspose_apply, this]
  have him' : (star v ⬝ᵥ ((physHam H σ A₁ y₁).map (fun t => (t : ℂ))) *ᵥ v).im = 0 :=
    Complex.conj_eq_iff_im.mp (Matrix.IsHermitian.star_dotProduct_mulVec_comm hHerm v v)
  have h0 : star v ⬝ᵥ (scatArg (physHam H σ A₁ y₁) (physAbsorb σ τ A₁) E 0 *ᵥ v) = 0 := by
    rw [hMv]; simp
  have hs : star v ⬝ᵥ v = ((∑ x, ‖v x‖ ^ 2 : ℝ) : ℂ) := by
    simp [dotProduct, Complex.conj_mul']
  have hT : star v ⬝ᵥ (Matrix.diagonal (fun x => ((physAbsorb σ τ A₁ x : ℝ) : ℂ)) *ᵥ v) =
      ((∑ x, physAbsorb σ τ A₁ x * ‖v x‖ ^ 2 : ℝ) : ℂ) := by
    simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply, Complex.star_def]
    push_cast
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [mul_left_comm, Complex.conj_mul']
  simp only [scatArg, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
    dotProduct_smul] at h0
  rw [hs, hT] at h0
  generalize hTdef : (∑ x, physAbsorb σ τ A₁ x * ‖v x‖ ^ 2 : ℝ) = T at h0
  generalize (∑ x, ‖v x‖ ^ 2 : ℝ) = S at h0
  have h1 := congrArg Complex.im h0
  simp [him'] at h1
  have hsum : ∑ x, physAbsorb σ τ A₁ x * ‖v x‖ ^ 2 = 0 := by rw [hTdef]; linarith
  rw [Finset.sum_eq_zero_iff_of_nonneg fun x _ => mul_nonneg (ha x) (sq_nonneg _)] at hsum
  have hz : ∀ x, σ x = 0 ∨ v x = 0 := by
    intro x
    have := hsum x (Finset.mem_univ x)
    rcases mul_eq_zero.1 this with h | h
    · exact Or.inl ((mul_eq_zero.1 h).resolve_right (ht A₁ x).ne')
    · exact Or.inr (by simpa using h)
  -- the same vector is in the kernel at `(A₂, y₂)`
  have hloc : ∀ (A : Finset (Site N × Fin ncp)) (y : Site N × Fin ncp → ℝ) x,
      (((∑ k, if (x, k) ∈ A then σ x * y (x, k) else 0 : ℝ) : ℂ) - E -
        Complex.I * (physAbsorb σ τ A x : ℂ)) * v x = -(E : ℂ) * v x := by
    intro A y x
    rcases hz x with h | h
    · simp [h, physAbsorb]
    · simp [h]
  refine Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hv, ?_⟩
  funext x
  have h1x := congrFun hMv x
  rw [gl_arg_mulVec, hloc] at h1x
  rw [gl_arg_mulVec, hloc]
  exact h1x

/-- The state is unitary and symmetric with an invertible argument, or is `1`. -/
private theorem gl_state_cases {H : Matrix (Site N) (Site N) ℝ} (hH : Hᵀ = H)
    {σ : Site N → ℝ} (hσ : ∀ x, 0 ≤ σ x) {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) {E : ℝ}
    (A : Finset (Site N × Fin ncp)) (y : Site N × Fin ncp → ℝ) :
    (IsUnit (scatArg (physHam H σ A y) (physAbsorb σ τ A) E 0).det ∧
      physCopyState H σ τ A y E ∈ unitaryGroup (Site N) ℂ) ∨
      physCopyState H σ τ A y E = 1 := by
  by_cases hinv : IsUnit (scatArg (physHam H σ A y) (physAbsorb σ τ A) E 0).det
  · exact Or.inl ⟨hinv, (gl_state_unitary hH hσ hτ0 hτ1 hinv).1⟩
  · refine Or.inr ?_
    rw [physCopyState, scatMatrix, scatResolvent_eq, Matrix.nonsing_inv_apply_not_isUnit _ hinv]
    simp

end Dich

section Fun

variable {κ : Type*} [Fintype κ] [DecidableEq κ]
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- `Y = 0` for the identity matrix. -/
private theorem gl_vecY_one (X : κ → F) (a c : κ) : vecY (1 : Matrix κ κ ℂ) X a c = 0 := by
  have h1 : ∀ l, (((1 : Matrix κ κ ℂ) a l) * (starRingEnd ℂ) ((1 : Matrix κ κ ℂ) c l)) =
      if a = l ∧ c = l then 1 else 0 := by
    intro l
    by_cases hc : c = l <;> by_cases ha : a = l <;> simp [Matrix.one_apply, hc, ha]
  have hre : ∀ l, ((((1 : Matrix κ κ ℂ) a l) * (starRingEnd ℂ) ((1 : Matrix κ κ ℂ) c l)).re) =
      if a = l ∧ c = l then 1 else 0 := fun l => by rw [h1]; split_ifs <;> simp
  have him : ∀ l, ((((1 : Matrix κ κ ℂ) a l) * (starRingEnd ℂ) ((1 : Matrix κ κ ℂ) c l)).im) =
      0 := fun l => by rw [h1]; split_ifs <;> simp
  unfold vecY
  refine Prod.ext ?_ ?_
  · simp only [hre, ite_smul, one_smul, zero_smul]
    by_cases h : a = c
    · subst h
      simp
    · simp only [h, if_false, sub_zero]
      exact Finset.sum_eq_zero fun l _ => by
        rw [if_neg]; rintro ⟨h1, h2⟩; exact h (h1.trans h2.symm)
  · simp [him]

/-- All three functionals vanish at the identity. -/
private theorem gl_fun_one (i : Fin 3) (θ : κ → ℝ) (𝒜 : Finset κ) (X : κ → F) :
    testMartingale_fun i θ 𝒜 (1 : Matrix κ κ ℂ) X = 0 := by
  have hY : ∀ a c, vecYsq (1 : Matrix κ κ ℂ) X a c = 0 := fun a c => by
    simp [vecYsq, gl_vecY_one]
  have hD : ∀ a, vecD (1 : Matrix κ κ ℂ) X a = 0 := fun a => by
    simp [vecD, gl_vecY_one]
  fin_cases i
  · simp [testMartingale_fun, cRowE, hY]
  · simp [testMartingale_fun, scoreV0, hD]
  · simp [testMartingale_fun, scoreV1and, hY]

/-- The functionals are bounded on unitary matrices when the data lie within squared distance `B`
of each other. -/
private theorem gl_fun_bd (i : Fin 3) {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ)
    {X : κ → F} {B : ℝ} (hB : ∀ l a, ‖X l - X a‖ ^ 2 ≤ B) {θ : κ → ℝ}
    (hθ : ∀ a, 0 ≤ θ a ∧ θ a ≤ 1) (𝒜 : Finset κ) :
    0 ≤ testMartingale_fun i θ 𝒜 S X ∧ testMartingale_fun i θ 𝒜 S X ≤ Fintype.card κ * B := by
  fin_cases i
  · exact gl_bound_dg hS hB
  · exact gl_bound_V0 hS hB hθ 𝒜
  · exact gl_bound_V1 hS hB hθ 𝒜

end Fun

section Avg

variable {N : ℕ} [NeZero N] {ncp : ℕ}

/-- Two points of the sphere data are at squared distance at most `64`. -/
private theorem gl_sphere_dist {R : ℝ} (hR : 0 < R) (hRN : R ≤ N) (x : ℝ × ℝ) (i j : Site N) :
    ‖sphereTest N R x i - sphereTest N R x j‖ ^ 2 ≤ 64 := by
  have hc := sphere_c_sq_le N hR hRN
  have h4 : |sphereC N R| ≤ 4 := by
    have := sq_abs (sphereC N R)
    nlinarith [abs_nonneg (sphereC N R)]
  have hi : ‖sphereTest N R x i‖ = |sphereC N R| := sphere_norm_stereo _ _ _ _
  have hj : ‖sphereTest N R x j‖ = |sphereC N R| := sphere_norm_stereo _ _ _ _
  have h8 : ‖sphereTest N R x i - sphereTest N R x j‖ ≤ 8 := by
    refine (norm_sub_le _ _).trans ?_
    rw [hi, hj]; linarith
  nlinarith [norm_nonneg (sphereTest N R x i - sphereTest N R x j)]

end Avg

section Entry

/-- The functions of the entries used for the scores are measurable. -/
private theorem gl_entry_meas {X : Type*} [MeasurableSpace X] {N : ℕ} [NeZero N]
    {S : X → Matrix (Site N) (Site N) ℂ} (hS : ∀ i k, Measurable fun p => S p i k) :
    (∀ i, Measurable fun p => scatAlpha (S p) i) ∧
    (∀ i, Measurable fun p => rowEn (scatW (S p)) (siteVec N) i) ∧
    Measurable fun p => transEnergy (S p) := by
  have hW : ∀ i k, Measurable fun p => scatW (S p) i k := fun i k => by
    simp only [scatW, Matrix.sub_apply]
    exact ((hS i k).sub measurable_const).norm.pow_const 2
  refine ⟨fun i => Finset.measurable_sum _ fun k _ => hW i k,
    fun i => Finset.measurable_sum _ fun k _ => (hW i k).mul_const _, ?_⟩
  unfold transEnergy
  exact Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun k _ => by
    simp only [Matrix.sub_apply]
    exact (((hS i k).sub measurable_const).norm.pow_const 2).mul_const _

end Entry

section CopyMeas

/-- The entries of the copy matrix are measurable when those of `S` are. -/
private theorem gl_copyMatrix_meas {Q : Type*} [MeasurableSpace Q] {ι : Type*} [Fintype ι]
    [DecidableEq ι] {ncp : ℕ} (τ : ℝ) (A : Finset (ι × Fin ncp)) {S : Q → Matrix ι ι ℂ}
    (hS : ∀ i k, Measurable fun p => S p i k) (a b : CopyIdx ι ncp) :
    Measurable fun p => copyMatrix τ A (S p) a b := by
  simp only [copyMatrix, Matrix.add_apply, Matrix.mul_apply, Matrix.sub_apply,
    Matrix.transpose_apply, Matrix.map_apply]
  have h : Measurable fun p => ∑ j, (∑ j₁, ((copyIso τ A a j₁ : ℝ) : ℂ) *
      (S p j₁ j - (1 : Matrix ι ι ℂ) j₁ j)) * ((copyIso τ A b j : ℝ) : ℂ) := by
    refine Finset.measurable_sum _ fun j _ => ?_
    refine Measurable.mul ?_ measurable_const
    exact Finset.measurable_sum _ fun j₁ _ => measurable_const.mul ((hS j₁ j).sub measurable_const)
  exact h.const_add _

end CopyMeas

section FrLimit

variable {N : ℕ} [NeZero N] {ncp : ℕ}

/-- `y ↦ (y + iβ)/(y − iβ)` is continuous for `β ≠ 0`. -/
private theorem gl_closePhase_cont {β : ℝ} (hβ : β ≠ 0) : Continuous (closePhase β) := by
  have hne : ∀ y : ℝ, ((y : ℂ) - β * Complex.I) ≠ 0 := fun y h => by
    have := congrArg Complex.im h
    simp only [Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_im, Complex.I_re, Complex.zero_im] at this
    apply hβ
    linarith
  exact Continuous.div (by fun_prop) (by fun_prop) hne

/-- The entries of `(q, z) ↦ S_q(z)` along the closing phase are jointly measurable when the
entries of `S_q` are. -/
private theorem gl_redheffer_meas {Q : Type*} [MeasurableSpace Q] {κ : Type*} [Fintype κ]
    [DecidableEq κ] {S : Q → Matrix κ κ ℂ} (hS : ∀ a c, Measurable fun q => S q a c) (b : κ)
    {β : ℝ} (hβ : β ≠ 0) (a c : κ) :
    Measurable fun p : Q × ℝ => redheffer (S p.1) b (closePhase β p.2) a c := by
  have hzm : Measurable fun p : Q × ℝ => closePhase β p.2 :=
    (gl_closePhase_cont hβ).measurable.comp measurable_snd
  have hpt : Measurable fun p : Q × ℝ => portTrans (closePhase β p.2) := by
    unfold portTrans
    exact Complex.measurable_ofReal.comp
      ((measurable_const.sub (Complex.continuous_normSq.measurable.comp hzm)).sqrt)
  have hcj : Measurable fun p : Q × ℝ => (starRingEnd ℂ) (closePhase β p.2) :=
    Complex.continuous_conj.measurable.comp hzm
  have hS' : ∀ a c, Measurable fun p : Q × ℝ => S p.1 a c := fun a c => (hS a c).comp measurable_fst
  have hden : Measurable fun p : Q × ℝ => 1 - closePhase β p.2 * S p.1 b b :=
    measurable_const.sub (hzm.mul (hS' b b))
  unfold redheffer
  by_cases ha : a = b <;> by_cases hc : c = b <;> simp only [ha, hc, ite_true, ite_false]
  · exact ((hS' b b).sub hcj).div hden
  · exact (hpt.mul (hS' b c)).div hden
  · exact (hpt.mul (hS' a b)).div hden
  · exact (hS' a c).add (((hzm.mul (hS' a b)).mul (hS' b c)).div hden)

end FrLimit

section FunMeas

variable {κ : Type*} [Fintype κ] [DecidableEq κ]
variable {Q : Type*} [MeasurableSpace Q]

/-- The three functionals of the Hilbert test are measurable in parameters on which the matrix,
the data and the scores depend measurably. -/
private theorem gl_fun_meas (i : Fin 3) {S : Q → Matrix κ κ ℂ}
    (hS : ∀ a c, Measurable fun p => S p a c) {X : Q → κ → EuclideanSpace ℝ (Fin 5)}
    (hX : ∀ l, Measurable fun p => X p l) {θ : Q → κ → ℝ} (hθ : ∀ a, Measurable fun p => θ p a)
    (𝒜 : Finset κ) : Measurable fun p => testMartingale_fun i (θ p) 𝒜 (S p) (X p) := by
  fin_cases i
  · exact gl_dg_meas hS hX
  · exact gl_V0_meas hS hX hθ 𝒜
  · exact gl_V1_meas hS hX hθ 𝒜

end FunMeas

section Rows

variable {κ : Type*} [Fintype κ] [DecidableEq κ]
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- `V₀(θ)` and `V₁^∧(θ)` on `𝒜` only read the rows of `S` indexed by `𝒜`. -/
private theorem gl_fun_rows (i : Fin 3) (hi : i = 1 ∨ i = 2) {P₁ P₂ : Matrix κ κ ℂ}
    (θ : κ → ℝ) (𝒜 : Finset κ) (h : ∀ a ∈ 𝒜, P₁ a = P₂ a) (X : κ → F) :
    testMartingale_fun i θ 𝒜 P₁ X = testMartingale_fun i θ 𝒜 P₂ X := by
  rcases hi with rfl | rfl
  · show scoreV0 𝒜 P₁ X θ = scoreV0 𝒜 P₂ X θ
    unfold scoreV0
    refine Finset.sum_congr rfl fun a ha => ?_
    simp only [vecD, vecY, cAp, h a ha]
  · show scoreV1and 𝒜 P₁ X θ = scoreV1and 𝒜 P₂ X θ
    unfold scoreV1and
    refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun c hc => ?_
    have hc' : c ∈ 𝒜 := Finset.mem_of_mem_erase hc
    simp only [cH, cU, cAp, vecYsq, vecY, h a ha, h c hc']

/-- Off the label `b` the rows of the Redheffer step of the identity are those of the
identity. -/
private theorem gl_redheffer_one_row (b : κ) (z : ℂ) {a : κ} (ha : a ≠ b) :
    redheffer (1 : Matrix κ κ ℂ) b z a = (1 : Matrix κ κ ℂ) a := by
  funext l
  unfold redheffer
  by_cases hl : l = b
  · subst hl; simp [ha, Matrix.one_apply_ne ha]
  · simp [ha, hl, Matrix.one_apply_ne ha]

/-- `V₀(θ)` and `V₁^∧(θ)` vanish on `𝒜 \ {b}` at a Redheffer step of the identity. -/
private theorem gl_fun_redheffer_one (i : Fin 3) (hi : i = 1 ∨ i = 2) (θ : κ → ℝ) (𝒜 : Finset κ)
    (b : κ) (z : ℂ) (X : κ → F) :
    testMartingale_fun i θ (𝒜.erase b) (redheffer (1 : Matrix κ κ ℂ) b z) X = 0 := by
  rw [gl_fun_rows i hi θ (𝒜.erase b) (P₂ := 1)
    (fun a ha => gl_redheffer_one_row b z (Finset.ne_of_mem_erase ha)) X]
  exact gl_fun_one i θ _ X

end Rows

section Scores

open scoped Classical in
/-- The grid scores lie in `[0, 1]` for `C₅ ≥ 0`. -/
private theorem gl_score_mem (e : Removal) {ng : ℕ} (gr : GridNodes ng) {C₅ : ℝ}
    (hC₅ : 0 ≤ C₅) (r : ℝ → ℝ) (ω : e.GridΩ ng) (k : ℕ) (i : Site e.N) :
    0 ≤ e.gridScore gr C₅ r ω k i ∧ e.gridScore gr C₅ r ω k i ≤ 1 := by
  unfold Removal.gridScore
  split_ifs with h
  · refine ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.2 ?_⟩
    have hle : Nat.findGreatest (fun k' => r (clockTime gr k') ^ 2 ≤
        e.physE (e.nodeS ω k') i) k ≤ k := Nat.findGreatest_le k
    have := mul_nonneg hC₅ (sub_nonneg.2 (is_tm_time_mono gr hle))
    linarith
  · exact ⟨le_rfl, zero_le_one⟩

/-- The physical mean squared step `e_i` at node `k` is measurable on the grid space. -/
private theorem gl_physE_meas (e : Removal) [e.IsRegular] {ng : ℕ} (k : ℕ) (i : Site e.N) :
    Measurable fun ω : e.GridΩ ng => e.physE (e.nodeS ω k) i := by
  have hS : ∀ a c, Measurable fun ω : e.GridΩ ng => e.nodeS ω k a c := fun a c =>
    e.nodeS_measurable k a c
  have := gl_entry_meas hS
  unfold Removal.physE
  exact (this.2.1 i).div (this.1 i)

open scoped Classical in
/-- The grid scores at node `k` are measurable on the grid space. -/
private theorem gl_score_meas (e : Removal) [e.IsRegular] {ng : ℕ} (gr : GridNodes ng) (C₅ : ℝ)
    (r : ℝ → ℝ) (k : ℕ) (i : Site e.N) :
    Measurable fun ω : e.GridΩ ng => e.gridScore gr C₅ r ω k i := by
  have hB : ∀ k' ≤ k, MeasurableSet {ω : e.GridΩ ng | r (clockTime gr k') ^ 2 ≤
      e.physE (e.nodeS ω k') i} := fun k' _ =>
    measurableSet_le measurable_const (gl_physE_meas e k' i)
  have hex : MeasurableSet {ω : e.GridΩ ng | ∃ k' ≤ k, r (clockTime gr k') ^ 2 ≤
      e.physE (e.nodeS ω k') i} := by
    have : {ω : e.GridΩ ng | ∃ k' ≤ k, r (clockTime gr k') ^ 2 ≤ e.physE (e.nodeS ω k') i} =
        ⋃ k', ⋃ (_ : k' ≤ k), {ω | r (clockTime gr k') ^ 2 ≤ e.physE (e.nodeS ω k') i} := by
      ext; simp
    rw [this]
    exact MeasurableSet.iUnion fun k' => MeasurableSet.iUnion fun hk' => hB k' hk'
  have hfg : Measurable fun ω : e.GridΩ ng => Nat.findGreatest (fun k' =>
      r (clockTime gr k') ^ 2 ≤ e.physE (e.nodeS ω k') i) k := measurable_findGreatest hB
  unfold Removal.gridScore
  refine Measurable.ite hex ?_ measurable_const
  exact Real.measurable_exp.comp ((measurable_const.mul (measurable_const.sub
    ((measurable_from_nat (f := fun j => clockTime gr j)).comp hfg))).neg)

end Scores

section GridMeas

/-- A function selected by a finite set with measurable membership events is measurable. -/
private theorem gl_select {Q : Type*} [MeasurableSpace Q] {α : Type*} [Finite α]
    {h : Q → Finset α} (hh : ∀ a, MeasurableSet {p | a ∈ h p})
    {F : Finset α → Q → ℝ} (hF : ∀ s, Measurable (F s)) : Measurable fun p => F (h p) p := by
  classical
  have := Fintype.ofFinite α
  have hsum : (fun p => F (h p) p) = fun p => ∑ s : Finset α, if h p = s then F s p else 0 := by
    funext p
    rw [Finset.sum_ite_eq Finset.univ (h p) fun s => F s p, if_pos (Finset.mem_univ _)]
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

/-- The membership events of the active copies at node `k` are measurable on the grid space. -/
private theorem gl_active_meas (e : Removal) [h : e.IsRegular] {ng : ℕ} (k : ℕ)
    (a : CopyIdx (Site e.N) e.ncp) :
    MeasurableSet {ω : e.GridΩ ng |
      a ∈ activeCopies (Finset.univ.filter fun x : Site e.N => e.str ω.1 x ≠ 0) (e.nodeA ω k)} := by
  obtain ⟨x, _ | k₀⟩ := a
  · have : {ω : e.GridΩ ng | (x, none) ∈
        activeCopies (Finset.univ.filter fun x : Site e.N => e.str ω.1 x ≠ 0) (e.nodeA ω k)} =
        ∅ := by
      ext ω
      simp [activeCopies]
    rw [this]
    exact MeasurableSet.empty
  · have h1 : MeasurableSet {ω : e.GridΩ ng | e.str ω.1 x ≠ 0} :=
      (measurableSet_eq_fun ((h.meas_str x).comp measurable_fst) measurable_const).compl
    have h2 : MeasurableSet {ω : e.GridΩ ng | e.lab (x, k₀) ∈ clockRung ω.2 k} :=
      measurable_snd (gridPast_le k _ (si_mem_rung_meas (n := ng) (m := e.m) le_rfl
        (e.lab (x, k₀))))
    have : {ω : e.GridΩ ng | (x, some k₀) ∈ activeCopies
        (Finset.univ.filter fun x : Site e.N => e.str ω.1 x ≠ 0) (e.nodeA ω k)} =
        {ω | e.str ω.1 x ≠ 0} ∩ {ω | e.lab (x, k₀) ∈ clockRung ω.2 k}ᶜ := by
      ext ω
      simp [activeCopies, Removal.nodeA, Removal.closed]
    rw [this]
    exact h1.inter h2.compl

/-- The entries of the copy matrix at node `k` are measurable on the grid space. -/
private theorem gl_Sh_meas (e : Removal) [e.IsRegular] {ng : ℕ} (k : ℕ)
    (a c : CopyIdx (Site e.N) e.ncp) :
    Measurable fun ω : e.GridΩ ng => copyMatrix e.τ (e.nodeA ω k) (e.nodeS ω k) a c :=
  e.grid_measurable (G := fun w A y' => copyMatrix e.τ (e.closed A) (e.state w A y') a c)
    (fun A => gl_copyMatrix_meas e.τ (e.closed A) (fun i k => e.state_measurable A i k) a c) k

end GridMeas

section Integrate

/-- A measurable function on the box times the grid space that is bounded at the samples with
nonnegative strengths is integrable. -/
private theorem gl_P_int (e : Removal) [e.IsRegular] [hν : IsProbabilityMeasure e.shift] {ng : ℕ}
    (gr : GridNodes ng) {f : (ℝ × ℝ) × e.GridΩ ng → ℝ} (hf : Measurable f) {C : ℝ}
    (hb : ∀ ω : e.GridΩ ng, (∀ x, 0 ≤ e.str ω.1 x) → ∀ y, |f (y, ω)| ≤ C) :
    Integrable f ((volume.restrict (torusBox e.N)).prod (e.gridLaw hν gr)) := by
  haveI := si_box_fin e.N
  refine Integrable.of_bound hf.aestronglyMeasurable C ?_
  filter_upwards [(Measure.quasiMeasurePreserving_snd (μ := volume.restrict (torusBox e.N))
    (ν := e.gridLaw hν gr)).ae (e.grid_str_nonneg hν gr)] with p hp
  rw [Real.norm_eq_abs]
  exact hb p.2 hp p.1

/-- The restriction to a measurable family of events is measurable. -/
private theorem gl_ind_meas {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {𝒜 : X → Set Y} (h𝒜 : MeasurableSet {p : X × Y | p.2 ∈ 𝒜 p.1}) {H : X → Y → ℝ}
    (hH : Measurable fun p : X × Y => H p.1 p.2) :
    Measurable fun p : X × Y => (𝒜 p.1).indicator (H p.1) p.2 := by
  have : (fun p : X × Y => (𝒜 p.1).indicator (H p.1) p.2) =
      {p : X × Y | p.2 ∈ 𝒜 p.1}.indicator (fun p => H p.1 p.2) := by
    funext p
    by_cases hp : p.2 ∈ 𝒜 p.1
    · rw [Set.indicator_of_mem hp, Set.indicator_of_mem (show p ∈ {p : X × Y | p.2 ∈ 𝒜 p.1}
        from hp)]
    · rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem (show p ∉ {p : X × Y | p.2 ∈ 𝒜 p.1}
        from hp)]
  rw [this]
  exact hH.indicator h𝒜

/-- The restriction to an event is bounded by the function. -/
private theorem gl_ind_abs {Y : Type*} (s : Set Y) (H : Y → ℝ) (ω : Y) :
    |s.indicator H ω| ≤ |H ω| := by
  by_cases hω : ω ∈ s
  · rw [Set.indicator_of_mem hω]
  · rw [Set.indicator_of_notMem hω, abs_zero]; exact abs_nonneg _

/-- The centre average as an integral over the box times the grid space. -/
private theorem gl_cAvg_eq (e : Removal) [e.IsRegular] [hν : IsProbabilityMeasure e.shift]
    {ng : ℕ} (gr : GridNodes ng) {𝒜 : ℝ × ℝ → Set (e.GridΩ ng)}
    {H : ℝ × ℝ → e.GridΩ ng → ℝ}
    (hI : Integrable (fun p : (ℝ × ℝ) × e.GridΩ ng => (𝒜 p.1).indicator (H p.1) p.2)
      ((volume.restrict (torusBox e.N)).prod (e.gridLaw hν gr))) :
    e.cAvg hν gr 𝒜 H = ((e.N : ℝ) ^ 2)⁻¹ *
      ∫ p, (𝒜 p.1).indicator (H p.1) p.2
        ∂(volume.restrict (torusBox e.N)).prod (e.gridLaw hν gr) := by
  unfold Removal.cAvg
  rw [integral_prod _ hI]

end Integrate

section ScoreMeas

variable {κ : Type*} [Fintype κ] [DecidableEq κ]
variable {Q : Type*} [MeasurableSpace Q]

/-- `P̂_ba` is measurable in a parameter on which the entries depend measurably. -/
private theorem gl_cP_meas {S : Q → Matrix κ κ ℂ} (hS : ∀ i k, Measurable fun p => S p i k)
    (b a : κ) : Measurable fun p => cP (S p) b a :=
  ((hS b a).norm.pow_const 2).div (gl_cAp_meas hS b)

/-- `û_ab` is measurable in a parameter on which the entries depend measurably. -/
private theorem gl_cU_meas {S : Q → Matrix κ κ ℂ} (hS : ∀ i k, Measurable fun p => S p i k)
    (a b : κ) : Measurable fun p => cU (S p) a b :=
  ((hS a b).norm.pow_const 2).div ((gl_cAp_meas hS a).mul (gl_cAp_meas hS b))

/-- `d̂_a` is measurable in a parameter on which the entries and the data depend measurably. -/
private theorem gl_cRowE_meas {S : Q → Matrix κ κ ℂ} (hS : ∀ i k, Measurable fun p => S p i k)
    {X : Q → κ → EuclideanSpace ℝ (Fin 5)} (hX : ∀ l, Measurable fun p => X p l) (a : κ) :
    Measurable fun p => cRowE (S p) (X p) a :=
  Finset.measurable_sum _ fun c _ => gl_vecYsq_meas hS hX a c

/-- `V_*(θ)` is measurable in the parameter. -/
private theorem gl_Vst_meas {S : Q → Matrix κ κ ℂ} (hS : ∀ i k, Measurable fun p => S p i k)
    {X : Q → κ → EuclideanSpace ℝ (Fin 5)} (hX : ∀ l, Measurable fun p => X p l)
    {θ : Q → κ → ℝ} (hθ : ∀ a, Measurable fun p => θ p a) (𝒜 : Finset κ) :
    Measurable fun p => scoreVstar 𝒜 (S p) (X p) (θ p) := by
  unfold scoreVstar
  refine (gl_V0_meas hS hX hθ 𝒜).add
    (Finset.measurable_sum _ fun a _ => Finset.measurable_sum _ fun b _ => ?_)
  have hD : Measurable fun p => ‖vecD (S p) (X p) b‖ := (gl_vecY1_meas hS hX b b).norm
  exact (((hθ a).mul (gl_cP_meas hS b a)).mul (hD.pow_const 2)).div (gl_cAp_meas hS b)

/-- `V₁^∨(θ)` is measurable in the parameter. -/
private theorem gl_V1o_meas {S : Q → Matrix κ κ ℂ} (hS : ∀ i k, Measurable fun p => S p i k)
    {X : Q → κ → EuclideanSpace ℝ (Fin 5)} (hX : ∀ l, Measurable fun p => X p l)
    {θ : Q → κ → ℝ} (hθ : ∀ a, Measurable fun p => θ p a) (𝒜 : Finset κ) :
    Measurable fun p => scoreV1or 𝒜 (S p) (X p) (θ p) := by
  unfold scoreV1or
  exact Finset.measurable_sum _ fun a _ => Finset.measurable_sum _ fun c _ =>
    ((hθ a).mul (gl_cH_meas hS a c)).mul (gl_vecYsq_meas hS hX a c)

/-- `V₊(θ)` is measurable in the parameter. -/
private theorem gl_Vp_meas {S : Q → Matrix κ κ ℂ} (hS : ∀ i k, Measurable fun p => S p i k)
    {X : Q → κ → EuclideanSpace ℝ (Fin 5)} (hX : ∀ l, Measurable fun p => X p l)
    {θ : Q → κ → ℝ} (hθ : ∀ a, Measurable fun p => θ p a) (𝒜 : Finset κ) :
    Measurable fun p => scoreVplus 𝒜 (S p) (X p) (θ p) := by
  unfold scoreVplus
  refine Finset.measurable_sum _ fun a _ => Finset.measurable_sum _ fun b _ =>
    Finset.measurable_sum _ fun c _ => ?_
  have hu := gl_cU_meas hS a b
  have hv := gl_cU_meas hS b c
  exact ((((hθ a).mul (hθ c)).mul (gl_cAp_meas hS b)).mul
    ((hu.mul hv).div ((measurable_const.add hu).add hv))).mul (gl_vecYsq_meas hS hX a c)

/-- `L_*(θ, θ⁺)` is measurable in the parameter. -/
private theorem gl_Ls_meas {S : Q → Matrix κ κ ℂ} (hS : ∀ i k, Measurable fun p => S p i k)
    {X : Q → κ → EuclideanSpace ℝ (Fin 5)} (hX : ∀ l, Measurable fun p => X p l)
    {θ θp : Q → κ → ℝ} (hθ : ∀ a, Measurable fun p => θ p a)
    (hθp : ∀ a, Measurable fun p => θp p a) (𝒜 : Finset κ) :
    Measurable fun p => scoreLstar 𝒜 (S p) (X p) (θ p) (θp p) := by
  unfold scoreLstar
  refine Finset.measurable_sum _ fun a _ => ?_
  simp_rw [Finset.sum_filter]
  exact Finset.measurable_sum _ fun b _ =>
    Measurable.ite (measurableSet_lt (hθp b) measurable_const)
      (((hθ a).mul (gl_cP_meas hS b a)).mul (gl_cRowE_meas hS hX b)) measurable_const

/-- The frozen-score generator of `V₀` or `V₁^∧` is measurable in the parameter. -/
private theorem gl_frGen_meas (i : Fin 3) {ν : Measure ℝ} [SFinite ν] {β : ℝ} (hβ : β ≠ 0)
    {S : Q → Matrix κ κ ℂ} (hS : ∀ a c, Measurable fun p => S p a c)
    {X : Q → κ → EuclideanSpace ℝ (Fin 5)} (hX : ∀ l, Measurable fun p => X p l)
    {θ : Q → κ → ℝ} (hθ : ∀ a, Measurable fun p => θ p a) (𝒜 : Finset κ) :
    Measurable fun p =>
      frGen 𝒜 ν β (fun 𝒜' S' => testMartingale_fun i (θ p) 𝒜' S' (X p)) (S p) := by
  unfold frGen
  refine Finset.measurable_sum _ fun b _ => ?_
  have hR := gl_redheffer_meas hS b hβ
  have hX' : ∀ l, Measurable fun q : Q × ℝ => X q.1 l := fun l => (hX l).comp measurable_fst
  have hθ' : ∀ a, Measurable fun q : Q × ℝ => θ q.1 a := fun a => (hθ a).comp measurable_fst
  have h1 := gl_fun_meas i hR hX' hθ' (𝒜.erase b)
  have h2 := gl_fun_meas i (S := fun q : Q × ℝ => S q.1)
    (fun a c => (hS a c).comp measurable_fst) hX' hθ' 𝒜
  exact ((h1.sub h2).stronglyMeasurable.integral_prod_right' (ν := ν)).measurable

end ScoreMeas

section MarkMeas

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {Q : Type*} [MeasurableSpace Q]

/-- `W_ij` is measurable in the parameter. -/
private theorem gl_W_meas {S : Q → Matrix ι ι ℂ} (hS : ∀ i k, Measurable fun p => S p i k)
    (i j : ι) : Measurable fun p => scatW (S p) i j := by
  unfold scatW
  simp only [Matrix.sub_apply]
  exact ((hS i j).sub measurable_const).norm.pow_const 2

/-- `G_jj` is measurable in the parameter. -/
private theorem gl_markG_meas {S : Q → Matrix ι ι ℂ} (hS : ∀ i k, Measurable fun p => S p i k)
    {a : Q → ι → ℝ} (ha : ∀ j, Measurable fun p => a p j) (j : ι) :
    Measurable fun p => markG (S p) (a p) j := by
  unfold markG
  simp only [Matrix.sub_apply]
  exact ((hS j j).sub measurable_const).div
    (measurable_const.mul (Complex.measurable_ofReal.comp (ha j)))

/-- `F_j` is measurable in the parameter. -/
private theorem gl_markF_meas {S : Q → Matrix ι ι ℂ} (hS : ∀ i k, Measurable fun p => S p i k)
    {a : Q → ι → ℝ} (ha : ∀ j, Measurable fun p => a p j) (ℓ : ℝ) (j : ι) :
    Measurable fun p => markF (S p) (a p) ℓ j := by
  unfold markF
  exact (measurable_const.add (measurable_const.mul (gl_markG_meas hS ha j))).inv

/-- `𝓗 + 𝓡` is measurable in the parameter. -/
private theorem gl_HR_meas {S : Q → Matrix ι ι ℂ} (hS : ∀ i k, Measurable fun p => S p i k)
    {a : Q → ι → ℝ} (ha : ∀ j, Measurable fun p => a p j) (ℓ : ℝ)
    {w : Q → ι → ℝ} (hw : ∀ j, Measurable fun p => w p j)
    {X : Q → ι → EuclideanSpace ℝ (Fin 5)} (hX : ∀ l, Measurable fun p => X p l) :
    Measurable fun p => markHH (S p) (a p) ℓ (X p) + markRR (S p) (a p) ℓ (w p) (X p) := by
  have hW := gl_W_meas hS
  have hF := gl_markF_meas hS ha ℓ
  have hE : ∀ i, Measurable fun p => rowEn (scatW (S p)) (X p) i := fun i =>
    Finset.measurable_sum _ fun k _ => (hW i k).mul (((hX i).sub (hX k)).norm.pow_const 2)
  have hα : ∀ i, Measurable fun p => scatAlpha (S p) i := fun i =>
    Finset.measurable_sum _ fun k _ => hW i k
  refine Measurable.add ?_ ?_
  · unfold markHH markM
    exact Finset.measurable_sum _ fun j _ => ((hF j).norm.pow_const 2).mul (hE j)
  · unfold markRR
    refine Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ => ?_
    have hV : Measurable fun p => markV (S p) i j := by
      unfold markV wQ wAlpha
      exact measurable_const.mul ((hW i j).div ((hα i).mul (hα j)))
    have hPhi : Measurable fun p => markPhi (S p) (a p) ℓ j := by
      unfold markPhi
      exact (measurable_const.mul (Complex.measurable_im.comp (gl_markG_meas hS ha j))).mul
        (hF j).norm
    refine Measurable.ite (measurableSet_le (hV.mul hPhi) measurable_const) ?_ measurable_const
    unfold markM
    exact (((hw i).mul ((hF j).norm.pow_const 2)).mul (hW i j)).mul ((hE i).div (hα i))

end MarkMeas

section ScoreBounds

variable {κ : Type*} [Fintype κ] [DecidableEq κ]
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

omit [DecidableEq κ] in
/-- A sum of terms in `[0, B]` over a set of labels lies in `[0, |κ| B]`. -/
private theorem gl_sum_bd {s : Finset κ} {t : κ → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (ht : ∀ x ∈ s, 0 ≤ t x ∧ t x ≤ B) :
    0 ≤ ∑ x ∈ s, t x ∧ ∑ x ∈ s, t x ≤ Fintype.card κ * B := by
  refine ⟨Finset.sum_nonneg fun x hx => (ht x hx).1, ?_⟩
  calc ∑ x ∈ s, t x ≤ ∑ _x ∈ s, B := Finset.sum_le_sum fun x hx => (ht x hx).2
    _ = s.card * B := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ Fintype.card κ * B :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_univ s) hB

/-- `0 ≤ P̂_ba ≤ 1` for `a ≠ b` at unitary `S`. -/
private theorem gl_cP_mem {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) {a b : κ} (h : a ≠ b) :
    0 ≤ cP S b a ∧ cP S b a ≤ 1 := by
  have hap := gl_cAp_nonneg hS b
  refine ⟨div_nonneg (sq_nonneg _) hap, ?_⟩
  rcases hap.eq_or_lt with h0 | h0
  · rw [cP, ← h0, div_zero]; exact zero_le_one
  · rw [cP, div_le_one h0]; exact gl_sq_le_cAp hS h

/-- `0 ≤ |D̂_b|²/ϖ_b ≤ B` at unitary `S` when all pairwise squared distances are at most `B`. -/
private theorem gl_D_ratio {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) {X : κ → F} {B : ℝ}
    (hB : ∀ l a, ‖X l - X a‖ ^ 2 ≤ B) (b : κ) :
    0 ≤ ‖vecD S X b‖ ^ 2 / cAp S b ∧ ‖vecD S X b‖ ^ 2 / cAp S b ≤ B := by
  have hB0 : 0 ≤ B := by have := hB b b; simpa using this
  have hap := gl_cAp_nonneg hS b
  refine ⟨div_nonneg (sq_nonneg _) hap, ?_⟩
  rcases hap.eq_or_lt with h | h
  · rw [← h, div_zero]; exact hB0
  · rw [div_le_iff₀ h]
    have hD := gl_vecD_le hS hB b
    have h2 : ‖vecD S X b‖ ^ 2 ≤ B * cAp S b ^ 2 := by
      calc ‖vecD S X b‖ ^ 2 ≤ (Real.sqrt B * cAp S b) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hD 2
        _ = B * cAp S b ^ 2 := by rw [mul_pow, Real.sq_sqrt hB0]
    have h1 := gl_cAp_le_one S b
    nlinarith [mul_nonneg hB0 h.le]

/-- `0 ≤ |Ŷ_ac|² ≤ B` at unitary `S`. -/
private theorem gl_Ysq_le {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) {X : κ → F} {B : ℝ}
    (hB : ∀ l a, ‖X l - X a‖ ^ 2 ≤ B) (a c : κ) :
    0 ≤ vecYsq S X a c ∧ vecYsq S X a c ≤ B := by
  have hY : ∀ c, 0 ≤ vecYsq S X a c := fun c => by unfold vecYsq; positivity
  refine ⟨hY c, ?_⟩
  have h1 : vecYsq S X a c ≤ cRowE S X a :=
    Finset.single_le_sum (f := fun c => vecYsq S X a c) (fun c _ => hY c) (Finset.mem_univ c)
  have h2 := gl_cRowE_le hS hB a
  have hB0 : 0 ≤ B := by have := hB a a; simpa using this
  nlinarith [gl_cAp_le_one S a]

/-- `0 ≤ d̂_b ≤ B` at unitary `S`. -/
private theorem gl_cRowE_mem {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) {X : κ → F} {B : ℝ}
    (hB : ∀ l a, ‖X l - X a‖ ^ 2 ≤ B) (b : κ) : 0 ≤ cRowE S X b ∧ cRowE S X b ≤ B := by
  have hB0 : 0 ≤ B := by have := hB b b; simpa using this
  refine ⟨gl_cRowE_nonneg S X b, ?_⟩
  have := gl_cRowE_le hS hB b
  nlinarith [gl_cAp_le_one S b]

/-- `0 ≤ V_*(θ) ≤ |κ| B + |κ|² B` at unitary `S`, `θ ∈ [0, 1]`. -/
private theorem gl_bound_Vst {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) {X : κ → F} {B : ℝ}
    (hB0 : 0 ≤ B) (hB : ∀ l a, ‖X l - X a‖ ^ 2 ≤ B) {θ : κ → ℝ} (hθ : ∀ a, 0 ≤ θ a ∧ θ a ≤ 1)
    (𝒜 : Finset κ) :
    0 ≤ scoreVstar 𝒜 S X θ ∧
      scoreVstar 𝒜 S X θ ≤ Fintype.card κ * B + Fintype.card κ * (Fintype.card κ * B) := by
  have h0 := gl_bound_V0 hS hB hθ 𝒜
  have hin : ∀ a ∈ 𝒜, 0 ≤ ∑ b ∈ 𝒜.erase a, θ a * cP S b a * ‖vecD S X b‖ ^ 2 / cAp S b ∧
      ∑ b ∈ 𝒜.erase a, θ a * cP S b a * ‖vecD S X b‖ ^ 2 / cAp S b ≤
        Fintype.card κ * B := fun a _ => by
    refine gl_sum_bd hB0 fun b hb => ?_
    have hab : a ≠ b := (Finset.ne_of_mem_erase hb).symm
    have hP := gl_cP_mem hS hab
    have hD := gl_D_ratio hS hB b
    have ha := hθ a
    rw [mul_div_assoc]
    have hp : 0 ≤ θ a * cP S b a := mul_nonneg ha.1 hP.1
    have hp1 : θ a * cP S b a ≤ 1 := by nlinarith
    exact ⟨mul_nonneg hp hD.1, by nlinarith⟩
  have h2 := gl_sum_bd (mul_nonneg (Nat.cast_nonneg _) hB0) hin
  unfold scoreVstar
  exact ⟨add_nonneg h0.1 h2.1, add_le_add h0.2 h2.2⟩

/-- `0 ≤ V₁^∨(θ) ≤ |κ|² B` at unitary `S`, `θ ∈ [0, 1]`. -/
private theorem gl_bound_V1o {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) {X : κ → F} {B : ℝ}
    (hB0 : 0 ≤ B) (hB : ∀ l a, ‖X l - X a‖ ^ 2 ≤ B) {θ : κ → ℝ} (hθ : ∀ a, 0 ≤ θ a ∧ θ a ≤ 1)
    (𝒜 : Finset κ) :
    0 ≤ scoreV1or 𝒜 S X θ ∧ scoreV1or 𝒜 S X θ ≤ Fintype.card κ * (Fintype.card κ * B) := by
  unfold scoreV1or
  refine gl_sum_bd (mul_nonneg (Nat.cast_nonneg _) hB0) fun a _ =>
    gl_sum_bd hB0 fun c _ => ?_
  have hH := gl_cH_mem hS a c
  have hY := gl_Ysq_le hS hB a c
  have ha := hθ a
  have hp : 0 ≤ θ a * cH S a c := mul_nonneg ha.1 hH.1
  have hp1 : θ a * cH S a c ≤ 1 := by nlinarith
  exact ⟨mul_nonneg hp hY.1, by nlinarith⟩

/-- `0 ≤ ϖ_b û_ab û_bc/(1 + û_ab + û_bc) ≤ 1` for `b ≠ c` at unitary `S`. -/
private theorem gl_tri_mem {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) {a b c : κ}
    (hbc : b ≠ c) :
    0 ≤ cAp S b * (cU S a b * cU S b c / (1 + cU S a b + cU S b c)) ∧
      cAp S b * (cU S a b * cU S b c / (1 + cU S a b + cU S b c)) ≤ 1 := by
  have hu : 0 ≤ cU S a b :=
    div_nonneg (sq_nonneg _) (mul_nonneg (gl_cAp_nonneg hS a) (gl_cAp_nonneg hS b))
  have hv : 0 ≤ cU S b c :=
    div_nonneg (sq_nonneg _) (mul_nonneg (gl_cAp_nonneg hS b) (gl_cAp_nonneg hS c))
  have hb := gl_cAp_nonneg hS b
  have hden : 0 < 1 + cU S a b + cU S b c := by linarith
  have hq : 0 ≤ cU S a b * cU S b c / (1 + cU S a b + cU S b c) :=
    div_nonneg (mul_nonneg hu hv) hden.le
  have hqv : cU S a b * cU S b c / (1 + cU S a b + cU S b c) ≤ cU S b c := by
    rw [div_le_iff₀ hden]; nlinarith
  have hbv : cAp S b * cU S b c ≤ 1 := by
    have hc := gl_cAp_nonneg hS c
    unfold cU
    rcases (mul_nonneg hb hc).eq_or_lt with h0 | h0
    · rw [← h0, div_zero, mul_zero]; exact zero_le_one
    · have hb' : 0 < cAp S b := by
        rcases hb.eq_or_lt with h | h
        · rw [← h, zero_mul] at h0; exact absurd h0 (lt_irrefl 0)
        · exact h
      have hc' : 0 < cAp S c := by
        rcases hc.eq_or_lt with h | h
        · rw [← h, mul_zero] at h0; exact absurd h0 (lt_irrefl 0)
        · exact h
      have hsq := gl_sq_le_cAp' hS hbc
      rw [mul_div_assoc', div_le_one h0]
      nlinarith
  exact ⟨mul_nonneg hb hq, (mul_le_mul_of_nonneg_left hqv hb).trans hbv⟩

/-- `0 ≤ V₊(θ) ≤ |κ|³ B` at unitary `S`, `θ ∈ [0, 1]`. -/
private theorem gl_bound_Vp {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) {X : κ → F} {B : ℝ}
    (hB0 : 0 ≤ B) (hB : ∀ l a, ‖X l - X a‖ ^ 2 ≤ B) {θ : κ → ℝ} (hθ : ∀ a, 0 ≤ θ a ∧ θ a ≤ 1)
    (𝒜 : Finset κ) :
    0 ≤ scoreVplus 𝒜 S X θ ∧
      scoreVplus 𝒜 S X θ ≤ Fintype.card κ * (Fintype.card κ * (Fintype.card κ * B)) := by
  have hcB : 0 ≤ (Fintype.card κ : ℝ) * B := mul_nonneg (Nat.cast_nonneg _) hB0
  unfold scoreVplus
  refine gl_sum_bd (mul_nonneg (Nat.cast_nonneg _) hcB) fun a _ =>
    gl_sum_bd hcB fun b _ => gl_sum_bd hB0 fun c hc => ?_
  have hbc : b ≠ c := (Finset.ne_of_mem_erase hc).symm
  have hT := gl_tri_mem hS (a := a) hbc
  have hY := gl_Ysq_le hS hB a c
  have ha := hθ a
  have hc' := hθ c
  have e1 : θ a * θ c * cAp S b * (cU S a b * cU S b c / (1 + cU S a b + cU S b c)) *
      vecYsq S X a c = (θ a * θ c) * (cAp S b * (cU S a b * cU S b c /
        (1 + cU S a b + cU S b c))) * vecYsq S X a c := by ring
  rw [e1]
  have hp : 0 ≤ θ a * θ c := mul_nonneg ha.1 hc'.1
  have hp1 : θ a * θ c ≤ 1 := by nlinarith
  have hq : 0 ≤ θ a * θ c * (cAp S b * (cU S a b * cU S b c / (1 + cU S a b + cU S b c))) :=
    mul_nonneg hp hT.1
  have hq1 : θ a * θ c * (cAp S b * (cU S a b * cU S b c / (1 + cU S a b + cU S b c))) ≤ 1 := by
    nlinarith [hT.1, hT.2]
  exact ⟨mul_nonneg hq hY.1, by nlinarith⟩

/-- `0 ≤ L_*(θ, θ⁺) ≤ |κ|² B` at unitary `S`, `θ ∈ [0, 1]`. -/
private theorem gl_bound_Ls {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) {X : κ → F} {B : ℝ}
    (hB0 : 0 ≤ B) (hB : ∀ l a, ‖X l - X a‖ ^ 2 ≤ B) {θ : κ → ℝ} (hθ : ∀ a, 0 ≤ θ a ∧ θ a ≤ 1)
    (θp : κ → ℝ) (𝒜 : Finset κ) :
    0 ≤ scoreLstar 𝒜 S X θ θp ∧ scoreLstar 𝒜 S X θ θp ≤ Fintype.card κ * (Fintype.card κ * B) := by
  unfold scoreLstar
  refine gl_sum_bd (mul_nonneg (Nat.cast_nonneg _) hB0) fun a _ =>
    gl_sum_bd hB0 fun b hb => ?_
  have hab : a ≠ b := (Finset.ne_of_mem_erase (Finset.mem_filter.1 hb).1).symm
  have hP := gl_cP_mem hS hab
  have hE := gl_cRowE_mem hS hB b
  have ha := hθ a
  have hp : 0 ≤ θ a * cP S b a := mul_nonneg ha.1 hP.1
  have hp1 : θ a * cP S b a ≤ 1 := by nlinarith
  exact ⟨mul_nonneg hp hE.1, by nlinarith⟩

/-- `V₀(θ) ≤ V_*(θ)` at unitary `S`, `θ ≥ 0`. -/
private theorem gl_V0_le_Vst {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) (X : κ → F)
    {θ : κ → ℝ} (hθ : ∀ a, 0 ≤ θ a) (𝒜 : Finset κ) : scoreV0 𝒜 S X θ ≤ scoreVstar 𝒜 S X θ := by
  unfold scoreVstar
  refine le_add_of_nonneg_right (Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b hb => ?_)
  have hab : a ≠ b := (Finset.ne_of_mem_erase hb).symm
  exact div_nonneg (mul_nonneg (mul_nonneg (hθ a) (gl_cP_mem hS hab).1) (sq_nonneg _))
    (gl_cAp_nonneg hS b)

/-- `V₁^∧(θ) ≤ V₁^∨(θ)` at unitary `S`, `θ ∈ [0, 1]`. -/
private theorem gl_V1a_le_V1o {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) (X : κ → F)
    {θ : κ → ℝ} (hθ : ∀ a, 0 ≤ θ a ∧ θ a ≤ 1) (𝒜 : Finset κ) :
    scoreV1and 𝒜 S X θ ≤ scoreV1or 𝒜 S X θ := by
  unfold scoreV1and scoreV1or
  refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun c _ => ?_
  have hq : 0 ≤ θ a * (cH S a c * vecYsq S X a c) :=
    mul_nonneg (hθ a).1 (mul_nonneg (gl_cH_mem hS a c).1 (by unfold vecYsq; positivity))
  have hc := hθ c
  calc θ a * θ c * cH S a c * vecYsq S X a c = θ c * (θ a * (cH S a c * vecYsq S X a c)) := by
        ring
    _ ≤ 1 * (θ a * (cH S a c * vecYsq S X a c)) := mul_le_mul_of_nonneg_right hc.2 hq
    _ = θ a * cH S a c * vecYsq S X a c := by ring

/-- `|𝓛_fr Ψ_i| ≤ |κ| · 2 |κ| B` at unitary `S` for an absolutely continuous probability law of
the shifts and `β > 0`. -/
private theorem gl_frGen_bd (i : Fin 3) {ν : Measure ℝ} [IsProbabilityMeasure ν] (hac : ν ≪ volume)
    {β : ℝ} (hβ : 0 < β) {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) {X : κ → F} {B : ℝ}
    (hB0 : 0 ≤ B) (hB : ∀ l a, ‖X l - X a‖ ^ 2 ≤ B) {θ : κ → ℝ} (hθ : ∀ a, 0 ≤ θ a ∧ θ a ≤ 1)
    (𝒜 : Finset κ) :
    |frGen 𝒜 ν β (fun 𝒜' S' => testMartingale_fun i θ 𝒜' S' X) S| ≤
      Fintype.card κ * (2 * (Fintype.card κ * B)) := by
  unfold frGen
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hK : 0 ≤ 2 * ((Fintype.card κ : ℝ) * B) := by positivity
  refine (gl_sum_bd hK fun b _ => ⟨abs_nonneg _, ?_⟩).2
  have h := norm_integral_le_of_norm_le_const (μ := ν) (C := 2 * (Fintype.card κ * B))
    (f := fun y => testMartingale_fun i θ (𝒜.erase b) (redheffer S b (closePhase β y)) X -
      testMartingale_fun i θ 𝒜 S X) ?_
  · rw [probReal_univ, mul_one, Real.norm_eq_abs] at h
    exact h
  · filter_upwards [gl_bad_null hac hβ.ne' (S b b)] with y hy
    have hRy := redheffer_mem_unitaryGroup' hS b (norm_closePhase hβ y).le hy
    have h1 := gl_fun_bd i hRy hB hθ (𝒜.erase b)
    have h2 := gl_fun_bd i hS hB hθ 𝒜
    rw [Real.norm_eq_abs]
    exact abs_le.2 ⟨by linarith, by linarith⟩

/-- `V₁^∨`, `V_*`, `V₊`, `L_*` vanish at the identity. -/
private theorem gl_score_one (𝒜 : Finset κ) (X : κ → F) (θ θp : κ → ℝ) :
    scoreV1or 𝒜 1 X θ = 0 ∧ scoreVstar 𝒜 1 X θ = 0 ∧ scoreVplus 𝒜 1 X θ = 0 ∧
      scoreLstar 𝒜 1 X θ θp = 0 := by
  have hY : ∀ a c, vecYsq (1 : Matrix κ κ ℂ) X a c = 0 := fun a c => by
    simp [vecYsq, gl_vecY_one]
  have hD : ∀ a, vecD (1 : Matrix κ κ ℂ) X a = 0 := fun a => by
    simp [vecD, gl_vecY_one]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [scoreV1or, hY]
  · simp [scoreVstar, scoreV0, hD]
  · simp [scoreVplus, hY]
  · simp [scoreLstar, cRowE, hY]

/-- The frozen-score generator of `V₀` or `V₁^∧` vanishes at the identity. -/
private theorem gl_frGen_one (i : Fin 3) (hi : i = 1 ∨ i = 2) (ν : Measure ℝ) (β : ℝ)
    (θ : κ → ℝ) (𝒜 : Finset κ) (X : κ → F) :
    frGen 𝒜 ν β (fun 𝒜' S' => testMartingale_fun i θ 𝒜' S' X) 1 = 0 := by
  unfold frGen
  refine Finset.sum_eq_zero fun b _ => ?_
  simp [gl_fun_redheffer_one i hi, gl_fun_one]

end ScoreBounds

section MarkBounds

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- `Im G_jj ≥ 0` at unitary `S` and strengths `a ≥ 0`. -/
private theorem gl_markG_im {S : Matrix ι ι ℂ} (hS : S ∈ unitaryGroup ι ℂ) {a : ι → ℝ}
    (ha : ∀ x, 0 ≤ a x) (j : ι) : 0 ≤ (markG S a j).im := by
  rcases (ha j).eq_or_lt with h0 | h0
  · rw [markG, ← h0]; simp
  have ha' : (a j : ℂ) ≠ 0 := by exact_mod_cast h0.ne'
  have hS1 : S j j = 1 + 2 * Complex.I * (a j : ℂ) * markG S a j := by
    unfold markG
    rw [Matrix.sub_apply, Matrix.one_apply_eq]
    field_simp
    ring
  have hle : ‖S j j‖ ^ 2 ≤ 1 :=
    (Finset.single_le_sum (f := fun l => ‖S j l‖ ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ j)).trans (gl_row_norm hS j).le
  rw [hS1, Complex.sq_norm, Complex.normSq_apply] at hle
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.one_re,
    Complex.one_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.re_ofNat, Complex.im_ofNat] at hle
  set x := (markG S a j).re
  set z := (markG S a j).im
  have h4 : a j * (a j * (x * x + z * z) - z) ≤ 0 := by nlinarith
  have h5 : a j * (x * x + z * z) - z ≤ 0 := by
    by_contra hc
    have := mul_pos h0 (lt_of_not_ge hc)
    linarith
  nlinarith [mul_nonneg h0.le (add_nonneg (mul_self_nonneg x) (mul_self_nonneg z))]

/-- `m_j ≤ 1` at unitary `S`, `a ≥ 0`, `ℓ ≥ 0`. -/
private theorem gl_markM_le {S : Matrix ι ι ℂ} (hS : S ∈ unitaryGroup ι ℂ) {a : ι → ℝ}
    (ha : ∀ x, 0 ≤ a x) {ℓ : ℝ} (hℓ : 0 ≤ ℓ) (j : ι) : markM S a ℓ j ≤ 1 := by
  have him := gl_markG_im hS ha j
  have hge : 1 ≤ ‖Complex.I + (ℓ : ℂ) * markG S a j‖ := by
    have h := Complex.abs_im_le_norm (Complex.I + (ℓ : ℂ) * markG S a j)
    have him' : (Complex.I + (ℓ : ℂ) * markG S a j).im = 1 + ℓ * (markG S a j).im := by simp
    rw [him'] at h
    nlinarith [le_abs_self (1 + ℓ * (markG S a j).im), mul_nonneg hℓ him]
  unfold markM markF
  rw [norm_inv]
  have h1 : ‖Complex.I + (ℓ : ℂ) * markG S a j‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hge
  have h0 : 0 ≤ ‖Complex.I + (ℓ : ℂ) * markG S a j‖⁻¹ := inv_nonneg.2 (norm_nonneg _)
  nlinarith

/-- `0 ≤ W_ij ≤ 4` at unitary `S`. -/
private theorem gl_W_mem {S : Matrix ι ι ℂ} (hS : S ∈ unitaryGroup ι ℂ) (i j : ι) :
    0 ≤ scatW S i j ∧ scatW S i j ≤ 4 := by
  have hS1 : ‖S i j‖ ≤ 1 := by
    have h : ‖S i j‖ ^ 2 ≤ 1 :=
      (Finset.single_le_sum (f := fun l => ‖S i l‖ ^ 2) (fun _ _ => sq_nonneg _)
        (Finset.mem_univ j)).trans (gl_row_norm hS i).le
    nlinarith [norm_nonneg (S i j)]
  have h1 : ‖(1 : Matrix ι ι ℂ) i j‖ ≤ 1 := by
    by_cases h : i = j
    · subst h; simp
    · simp [Matrix.one_apply_ne h]
  have h2 : ‖(S - 1) i j‖ ≤ 2 := by
    rw [Matrix.sub_apply]
    exact (norm_sub_le _ _).trans (by linarith)
  unfold scatW
  exact ⟨sq_nonneg _, by nlinarith [norm_nonneg ((S - 1) i j)]⟩

/-- `0 ≤ 𝓗 + 𝓡 ≤ 8 |ι|² B` at unitary `S`, `a ≥ 0`, `ℓ ≥ 0`, `ω ∈ [0, 1]`. -/
private theorem gl_bound_HR {S : Matrix ι ι ℂ} (hS : S ∈ unitaryGroup ι ℂ) {a : ι → ℝ}
    (ha : ∀ x, 0 ≤ a x) {ℓ : ℝ} (hℓ : 0 ≤ ℓ) {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 1)
    {X : ι → F} {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ l a, ‖X l - X a‖ ^ 2 ≤ B) :
    0 ≤ markHH S a ℓ X + markRR S a ℓ w X ∧ markHH S a ℓ X + markRR S a ℓ w X ≤
      Fintype.card ι * (Fintype.card ι * (4 * B)) +
        Fintype.card ι * (Fintype.card ι * (4 * B)) := by
  have hW := gl_W_mem hS
  have h4B : 0 ≤ 4 * B := by positivity
  have hE : ∀ i, 0 ≤ rowEn (scatW S) X i ∧ rowEn (scatW S) X i ≤ Fintype.card ι * (4 * B) :=
    fun i => gl_sum_bd h4B fun k _ => ⟨mul_nonneg (hW i k).1 (sq_nonneg _),
      mul_le_mul (hW i k).2 (hB i k) (sq_nonneg _) (by norm_num)⟩
  have hα : ∀ i, 0 ≤ scatAlpha S i := fun i => Finset.sum_nonneg fun k _ => (hW i k).1
  have hEα : ∀ i, rowEn (scatW S) X i ≤ B * scatAlpha S i := fun i => by
    unfold rowEn scatAlpha
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun k _ => by
      rw [mul_comm B]; exact mul_le_mul_of_nonneg_left (hB i k) (hW i k).1
  have hq : ∀ i, 0 ≤ rowEn (scatW S) X i / scatAlpha S i ∧
      rowEn (scatW S) X i / scatAlpha S i ≤ B := fun i => by
    refine ⟨div_nonneg (hE i).1 (hα i), ?_⟩
    rcases (hα i).eq_or_lt with h | h
    · rw [← h, div_zero]; exact hB0
    · rw [div_le_iff₀ h]; exact hEα i
  have hM : ∀ j, 0 ≤ markM S a ℓ j ∧ markM S a ℓ j ≤ 1 := fun j =>
    ⟨sq_nonneg _, gl_markM_le hS ha hℓ j⟩
  have hH : 0 ≤ markHH S a ℓ X ∧ markHH S a ℓ X ≤ Fintype.card ι * (Fintype.card ι * (4 * B)) := by
    unfold markHH
    refine gl_sum_bd (mul_nonneg (Nat.cast_nonneg _) h4B) fun j _ => ?_
    exact ⟨mul_nonneg (hM j).1 (hE j).1, by nlinarith [(hM j).1, (hM j).2, (hE j).1, (hE j).2]⟩
  have hR : 0 ≤ markRR S a ℓ w X ∧
      markRR S a ℓ w X ≤ Fintype.card ι * (Fintype.card ι * (4 * B)) := by
    unfold markRR
    refine gl_sum_bd (mul_nonneg (Nat.cast_nonneg _) h4B) fun i _ =>
      gl_sum_bd h4B fun j _ => ?_
    split_ifs
    · have hwm : 0 ≤ w i * markM S a ℓ j := mul_nonneg (hw i).1 (hM j).1
      have hwm1 : w i * markM S a ℓ j ≤ 1 := by nlinarith [(hw i).1, (hw i).2, (hM j).1, (hM j).2]
      have hWq : 0 ≤ scatW S i j * (rowEn (scatW S) X i / scatAlpha S i) :=
        mul_nonneg (hW i j).1 (hq i).1
      have hWq1 : scatW S i j * (rowEn (scatW S) X i / scatAlpha S i) ≤ 4 * B :=
        mul_le_mul (hW i j).2 (hq i).2 (hq i).1 (by norm_num)
      have e1 : w i * markM S a ℓ j * scatW S i j * (rowEn (scatW S) X i / scatAlpha S i) =
          (w i * markM S a ℓ j) * (scatW S i j * (rowEn (scatW S) X i / scatAlpha S i)) := by ring
      rw [e1]
      exact ⟨mul_nonneg hwm hWq, by nlinarith⟩
    · exact ⟨le_rfl, h4B⟩
  exact ⟨add_nonneg hH.1 hR.1, add_le_add hH.2 hR.2⟩

/-- `𝓗 + 𝓡` vanishes at the identity. -/
private theorem gl_HR_one (a : ι → ℝ) (ℓ : ℝ) (w : ι → ℝ) (X : ι → F) :
    markHH (1 : Matrix ι ι ℂ) a ℓ X + markRR 1 a ℓ w X = 0 := by
  simp [markHH, markRR, rowEn, scatW]

/-- `𝓡 ≥ 0` for weights `ω ≥ 0`. -/
private theorem gl_RR_nonneg (S : Matrix ι ι ℂ) (a : ι → ℝ) (ℓ : ℝ) {w : ι → ℝ}
    (hw : ∀ i, 0 ≤ w i) (X : ι → F) : 0 ≤ markRR S a ℓ w X := by
  unfold markRR
  refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
  have hW : ∀ i j, 0 ≤ scatW S i j := fun i j => sq_nonneg _
  have hα : 0 ≤ scatAlpha S i := Finset.sum_nonneg fun k _ => hW i k
  have hr : 0 ≤ rowEn (scatW S) X i :=
    Finset.sum_nonneg fun k _ => mul_nonneg (hW i k) (sq_nonneg _)
  split_ifs
  · exact mul_nonneg (mul_nonneg (mul_nonneg (hw i) (sq_nonneg _)) (hW i j)) (div_nonneg hr hα)
  · exact le_rfl

end MarkBounds

section TestAt

variable {N : ℕ} [NeZero N]

/-- A bounded measurable function times a bounded measurable weight is integrable over the box. -/
private theorem gl_tI_int {G : ℝ × ℝ → ℝ} (hGm : Measurable G) {B : ℝ}
    (hG : ∀ x, 0 ≤ G x ∧ G x ≤ B) {f : ℝ × ℝ → ℝ} (hf : Measurable f) {K : ℝ}
    (hK : ∀ x, |f x| ≤ K) :
    Integrable (fun x => G x * f x) (volume.restrict (torusBox N)) := by
  haveI := si_box_fin N
  refine Integrable.of_bound (hGm.mul hf).aestronglyMeasurable (B * K) (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hG x).1]
  exact mul_le_mul (hG x).2 (hK x) (abs_nonneg _) ((hG x).1.trans (hG x).2)

/-- A nonnegative combination of bounded measurable functions has a nonnegative average against
a bounded nonnegative weight on the box. -/
private theorem gl_tA_comb {G : ℝ × ℝ → ℝ} (hGm : Measurable G) {B : ℝ}
    (hG : ∀ x, 0 ≤ G x ∧ G x ≤ B) {m : ℕ}
    (f : Fin m → ℝ × ℝ → ℝ) (hf : ∀ i, Measurable (f i)) (K : Fin m → ℝ)
    (hK : ∀ i x, |f i x| ≤ K i) (a : Fin m → ℝ) (hle : ∀ x, 0 ≤ ∑ i, a i * f i x) :
    0 ≤ ∑ i, a i * ∫ x in torusBox N, G x * f i x := by
  have hI : ∀ i ∈ (Finset.univ : Finset (Fin m)),
      Integrable (fun x => a i * (G x * f i x)) (volume.restrict (torusBox N)) :=
    fun i _ => (gl_tI_int hGm hG (hf i) (hK i)).const_mul (a i)
  simp_rw [← integral_const_mul]
  rw [← integral_finsetSum _ hI]
  refine setIntegral_nonneg (is_tm_box_meas N) fun x _ => ?_
  have e1 : ∑ i, a i * (G x * f i x) = G x * ∑ i, a i * f i x := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  rw [e1]
  exact mul_nonneg (hG x).1 (hle x)

end TestAt

section Node

/-- `0 ≤ ω_i ≤ 1` for `0 < τ < 1`. -/
private theorem gl_omega_mem {ι : Type*} [DecidableEq ι] {ncp : ℕ} {τ : ℝ} (hτ0 : 0 < τ)
    (hτ1 : τ < 1) (A : Finset (ι × Fin ncp)) (i : ι) :
    0 ≤ copyOmega τ A i ∧ copyOmega τ A i ≤ 1 := by
  have hβ : 0 ≤ copyBeta τ ncp := div_nonneg (by linarith) (Nat.cast_nonneg _)
  have hn := Nat.cast_nonneg (α := ℝ) (openCount A i)
  have ht : 0 < copyT τ A i := by
    have := mul_nonneg hβ hn
    unfold copyT
    linarith
  unfold copyOmega copyP
  refine ⟨mul_nonneg hn (div_nonneg hβ ht.le), ?_⟩
  rw [mul_div_assoc', div_le_one ht]
  unfold copyT
  nlinarith

/-- Almost every grid sample has strengths in `{0, σ}`. -/
private theorem gl_ae_marks (e : Removal) [h : e.IsRegular] [hν : IsProbabilityMeasure e.shift]
    {ng : ℕ} (gr : GridNodes ng) :
    ∀ᵐ ω ∂e.gridLaw hν gr, ∀ x, e.str ω.1 x = 0 ∨ e.str ω.1 x = e.sig := by
  unfold Removal.gridLaw
  exact Measure.quasiMeasurePreserving_fst.ae h.marks

open scoped Classical in
/-- For curves `0 < r' ≤ r` the grid scores are ordered: `θ_k(r) ≤ θ_k(r')`. -/
private theorem gl_score_order (e : Removal) {ng : ℕ} (gr : GridNodes ng) {C₅ : ℝ}
    (hC₅ : 0 ≤ C₅) {r r' : ℝ → ℝ} (hr : ∀ s, 0 < r' s ∧ r' s ≤ r s) (ω : e.GridΩ ng) (k : ℕ)
    (i : Site e.N) : e.gridScore gr C₅ r ω k i ≤ e.gridScore gr C₅ r' ω k i := by
  have hPQ : ∀ k', r (clockTime gr k') ^ 2 ≤ e.physE (e.nodeS ω k') i →
      r' (clockTime gr k') ^ 2 ≤ e.physE (e.nodeS ω k') i := fun k' h => by
    have h1 := hr (clockTime gr k')
    nlinarith [h1.1, h1.2]
  have h2 := gl_score_mem e gr hC₅ r' ω k i
  unfold Removal.gridScore at h2 ⊢
  by_cases hk : ∃ k' ≤ k, r (clockTime gr k') ^ 2 ≤ e.physE (e.nodeS ω k') i
  · have hk' : ∃ k' ≤ k, r' (clockTime gr k') ^ 2 ≤ e.physE (e.nodeS ω k') i := by
      obtain ⟨k', hk', h⟩ := hk
      exact ⟨k', hk', hPQ k' h⟩
    rw [if_pos hk, if_pos hk']
    refine Real.exp_le_exp.2 ?_
    have hmono := Nat.findGreatest_mono_left (P := fun k' => r (clockTime gr k') ^ 2 ≤
      e.physE (e.nodeS ω k') i) (Q := fun k' => r' (clockTime gr k') ^ 2 ≤
      e.physE (e.nodeS ω k') i) hPQ k
    have := mul_le_mul_of_nonneg_left (is_tm_time_mono gr hmono) hC₅
    linarith
  · rw [if_neg hk]
    exact h2.1

variable (e : Removal) [e.IsRegular] {ng : ℕ} (gr : GridNodes ng)

/-- The functionals of the active copies, the copy matrix, the sphere data and the scores at
node `k` are measurable in the grid sample and the centre `x`, when they are measurable in
parameters for each fixed set of active copies. -/
private theorem gl_node_meas (C₅ : ℝ) (r r' : ℝ → ℝ) (n k : ℕ)
    {Ψ : Finset (CopyIdx (Site e.N) e.ncp) →
      Matrix (CopyIdx (Site e.N) e.ncp) (CopyIdx (Site e.N) e.ncp) ℂ →
      (CopyIdx (Site e.N) e.ncp → EuclideanSpace ℝ (Fin 5)) →
      (CopyIdx (Site e.N) e.ncp → ℝ) → (CopyIdx (Site e.N) e.ncp → ℝ) → ℝ}
    (hΨ : ∀ (𝒜 : Finset (CopyIdx (Site e.N) e.ncp))
      (S : e.GridΩ ng × (ℝ × ℝ) → Matrix (CopyIdx (Site e.N) e.ncp) (CopyIdx (Site e.N) e.ncp) ℂ),
      (∀ a c, Measurable fun q => S q a c) →
      ∀ (X : e.GridΩ ng × (ℝ × ℝ) → CopyIdx (Site e.N) e.ncp → EuclideanSpace ℝ (Fin 5)),
      (∀ l, Measurable fun q => X q l) →
      ∀ (θ θp : e.GridΩ ng × (ℝ × ℝ) → CopyIdx (Site e.N) e.ncp → ℝ),
      (∀ a, Measurable fun q => θ q a) → (∀ a, Measurable fun q => θp q a) →
      Measurable fun q => Ψ 𝒜 (S q) (X q) (θ q) (θp q)) :
    Measurable fun q : e.GridΩ ng × (ℝ × ℝ) =>
      Ψ (activeCopies (Finset.univ.filter fun x : Site e.N => e.str q.1.1 x ≠ 0) (e.nodeA q.1 k))
        (copyMatrix e.τ (e.nodeA q.1 k) (e.nodeS q.1 k))
        (fun a => sphereTest e.N (2 ^ n) q.2 a.1) (fun a => e.gridScore gr C₅ r q.1 k a.1)
        (fun a => e.gridScore gr C₅ r' q.1 k a.1) := by
  refine gl_select (h := fun q : e.GridΩ ng × (ℝ × ℝ) =>
    activeCopies (Finset.univ.filter fun x : Site e.N => e.str q.1.1 x ≠ 0) (e.nodeA q.1 k))
    (fun a => measurable_fst (gl_active_meas e k a))
    (F := fun 𝒜 q => Ψ 𝒜 (copyMatrix e.τ (e.nodeA q.1 k) (e.nodeS q.1 k))
      (fun a => sphereTest e.N (2 ^ n) q.2 a.1) (fun a => e.gridScore gr C₅ r q.1 k a.1)
      (fun a => e.gridScore gr C₅ r' q.1 k a.1)) fun 𝒜 => ?_
  exact hΨ 𝒜 (fun q => copyMatrix e.τ (e.nodeA q.1 k) (e.nodeS q.1 k))
    (fun a c => (gl_Sh_meas e k a c).comp measurable_fst)
    (fun q a => sphereTest e.N (2 ^ n) q.2 a.1)
    (fun l => (si_test_cont _ l.1).measurable.comp measurable_snd)
    (fun q a => e.gridScore gr C₅ r q.1 k a.1) (fun q a => e.gridScore gr C₅ r' q.1 k a.1)
    (fun a => (gl_score_meas e gr C₅ r k a.1).comp measurable_fst)
    (fun a => (gl_score_meas e gr C₅ r' k a.1).comp measurable_fst)

/-- The functionals of node `k` are bounded at the samples with nonnegative strengths, when they
are bounded at unitary matrices for data within squared distance `64` and scores in
`[0, 1]`. -/
private theorem gl_node_bd (hτ0 : 0 < e.τ) (hτ1 : e.τ < 1) (hncp : 0 < e.ncp) {C₅ : ℝ}
    (hC₅ : 0 ≤ C₅) (r r' : ℝ → ℝ) {n : ℕ} (hn : (2 : ℝ) ^ n ≤ e.N) (k : ℕ)
    {Ψ : Finset (CopyIdx (Site e.N) e.ncp) →
      Matrix (CopyIdx (Site e.N) e.ncp) (CopyIdx (Site e.N) e.ncp) ℂ →
      (CopyIdx (Site e.N) e.ncp → EuclideanSpace ℝ (Fin 5)) →
      (CopyIdx (Site e.N) e.ncp → ℝ) → (CopyIdx (Site e.N) e.ncp → ℝ) → ℝ} {K : ℝ}
    (hΨ : ∀ 𝒜 S X θ θp, S ∈ unitaryGroup (CopyIdx (Site e.N) e.ncp) ℂ →
      (∀ l a, ‖X l - X a‖ ^ 2 ≤ 64) → (∀ a, 0 ≤ θ a ∧ θ a ≤ 1) → (∀ a, 0 ≤ θp a ∧ θp a ≤ 1) →
      |Ψ 𝒜 S X θ θp| ≤ K)
    (ω : e.GridΩ ng) (hω : ∀ x, 0 ≤ e.str ω.1 x) (x : ℝ × ℝ) :
    |Ψ (activeCopies (Finset.univ.filter fun x : Site e.N => e.str ω.1 x ≠ 0) (e.nodeA ω k))
        (copyMatrix e.τ (e.nodeA ω k) (e.nodeS ω k))
        (fun a => sphereTest e.N (2 ^ n) x a.1) (fun a => e.gridScore gr C₅ r ω k a.1)
        (fun a => e.gridScore gr C₅ r' ω k a.1)| ≤ K :=
  hΨ _ _ _ _ _ (copyMatrix_mem_unitaryGroup hτ0 hτ1.le hncp _
      (e.state_unitary hτ0.le hτ1.le hω (clockRung ω.2 k) (clockY ω.2 k)).1)
    (fun l a => gl_sphere_dist (by positivity) hn x l.1 a.1)
    (fun a => gl_score_mem e gr hC₅ r ω k a.1) (fun a => gl_score_mem e gr hC₅ r' ω k a.1)

/-- The marks `𝓗 + 𝓡` of node `k` are measurable in the grid sample and the centre `x`. -/
private theorem gl_node_HR_meas (n k : ℕ) (ℓ : ℝ) :
    Measurable fun q : e.GridΩ ng × (ℝ × ℝ) =>
      markHH (e.nodeS q.1 k) (e.absorb q.1.1 (clockRung q.1.2 k)) ℓ
        (sphereTest e.N (2 ^ n) q.2) +
      markRR (e.nodeS q.1 k) (e.absorb q.1.1 (clockRung q.1.2 k)) ℓ
        (copyOmega e.τ (e.nodeA q.1 k)) (sphereTest e.N (2 ^ n) q.2) := by
  have hS : ∀ i j, Measurable fun q : e.GridΩ ng × (ℝ × ℝ) => e.nodeS q.1 k i j := fun i j =>
    (e.nodeS_measurable k i j).comp measurable_fst
  have ha : ∀ j, Measurable fun q : e.GridΩ ng × (ℝ × ℝ) =>
      e.absorb q.1.1 (clockRung q.1.2 k) j := fun j =>
    (e.grid_measurable (G := fun w A _ => e.absorb w A j)
      (fun A => e.absorb_measurable A j) k).comp measurable_fst
  have hw : ∀ j, Measurable fun q : e.GridΩ ng × (ℝ × ℝ) =>
      copyOmega e.τ (e.nodeA q.1 k) j := fun j =>
    (e.grid_measurable (G := fun _ A _ => copyOmega e.τ (e.closed A) j)
      (fun _ => measurable_const) k).comp measurable_fst
  exact gl_HR_meas hS ha ℓ hw
    (fun l => (si_test_cont _ l).measurable.comp measurable_snd)

/-- The marks `𝓗 + 𝓡` of node `k` lie in `[0, 512 N⁴]` at the samples with nonnegative
strengths, for `ℓ ≥ 0`. -/
private theorem gl_node_HR_bd (hτ0 : 0 < e.τ) (hτ1 : e.τ < 1) {n : ℕ} (hn : (2 : ℝ) ^ n ≤ e.N)
    (k : ℕ) {ℓ : ℝ} (hℓ : 0 ≤ ℓ) (ω : e.GridΩ ng) (hω : ∀ x, 0 ≤ e.str ω.1 x) (x : ℝ × ℝ) :
    0 ≤ markHH (e.nodeS ω k) (e.absorb ω.1 (clockRung ω.2 k)) ℓ (sphereTest e.N (2 ^ n) x) +
      markRR (e.nodeS ω k) (e.absorb ω.1 (clockRung ω.2 k)) ℓ
        (copyOmega e.τ (e.nodeA ω k)) (sphereTest e.N (2 ^ n) x) ∧
    markHH (e.nodeS ω k) (e.absorb ω.1 (clockRung ω.2 k)) ℓ (sphereTest e.N (2 ^ n) x) +
      markRR (e.nodeS ω k) (e.absorb ω.1 (clockRung ω.2 k)) ℓ
        (copyOmega e.τ (e.nodeA ω k)) (sphereTest e.N (2 ^ n) x) ≤
      Fintype.card (Site e.N) * (Fintype.card (Site e.N) * (4 * 64)) +
        Fintype.card (Site e.N) * (Fintype.card (Site e.N) * (4 * 64)) := by
  have ha : ∀ j, 0 ≤ e.absorb ω.1 (clockRung ω.2 k) j := fun j =>
    mul_nonneg (hω j) (hτ0.le.trans (gl_copyT_ge hτ1.le _ j))
  exact gl_bound_HR (e.state_unitary hτ0.le hτ1.le hω (clockRung ω.2 k) (clockY ω.2 k)).1 ha hℓ
    (fun i => gl_omega_mem hτ0 hτ1 _ i) (by norm_num)
    (fun l a => gl_sphere_dist (by positivity) hn x l a)

end Node

section Comb

variable (e : Removal) [e.IsRegular] [hν : IsProbabilityMeasure e.shift] {ng : ℕ}
  (gr : GridNodes ng)

/-- The restriction to the events of the test average of a functional that is jointly
measurable and bounded at the samples with nonnegative strengths is integrable over the box
times the grid space. -/
private theorem gl_good {C₀ L : ℝ} {g : ℝ × ℝ → ℝ}
    (hg : TorusDensity e.N C₀ L g) (n : ℕ) {𝒜 : ℝ × ℝ → Set (e.GridΩ ng)}
    (h𝒜 : MeasurableSet {p : (ℝ × ℝ) × e.GridΩ ng | p.2 ∈ 𝒜 p.1})
    {Φ : e.GridΩ ng → (Site e.N → EuclideanSpace ℝ (Fin 5)) → ℝ}
    (hm : Measurable fun q : e.GridΩ ng × (ℝ × ℝ) => Φ q.1 (sphereTest e.N (2 ^ n) q.2))
    {K : ℝ} (hb : ∀ ω : e.GridΩ ng, (∀ x, 0 ≤ e.str ω.1 x) → ∀ x,
      |Φ ω (sphereTest e.N (2 ^ n) x)| ≤ K) :
    Integrable (fun p : (ℝ × ℝ) × e.GridΩ ng =>
      (𝒜 p.1).indicator (fun ω => testAt e.N n g p.1 (Φ ω)) p.2)
      ((volume.restrict (torusBox e.N)).prod (e.gridLaw hν gr)) := by
  haveI := si_box_fin e.N
  have hK : Measurable fun q : ((ℝ × ℝ) × e.GridΩ ng) × (ℝ × ℝ) => gKer e.N n g q.1.1 q.2 :=
    (si_G_meas hg n).comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  have hF : Measurable fun q : ((ℝ × ℝ) × e.GridΩ ng) × (ℝ × ℝ) =>
      Φ q.1.2 (sphereTest e.N (2 ^ n) q.2) :=
    hm.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
  have hT : Measurable fun p : (ℝ × ℝ) × e.GridΩ ng => testAt e.N n g p.1 (Φ p.2) := by
    unfold testAt
    exact ((hK.mul hF).stronglyMeasurable.integral_prod_right'
      (ν := volume.restrict (torusBox e.N))).measurable
  exact gl_P_int e gr (gl_ind_meas (H := fun y ω => testAt e.N n g y (Φ ω)) h𝒜 hT)
    (C := C₀ / L ^ 2 * (volume.real (torusBox e.N) * K))
    fun ω hω y => (gl_ind_abs _ _ _).trans (si_tA_bd hg n y (hb ω hω))

/-- A combination of the time integrals `⟨⟨X'_{n,y}Φ_i⟩⟩` with coefficients `a_i` is
nonnegative when the combination of the functionals is nonnegative at almost every grid sample,
at every node and every centre. -/
private theorem gl_comb {C₀ L : ℝ} {g : ℝ × ℝ → ℝ}
    (hg : TorusDensity e.N C₀ L g) (n : ℕ) {𝒜 : ℝ × ℝ → Set (e.GridΩ ng)}
    (h𝒜 : MeasurableSet {p : (ℝ × ℝ) × e.GridΩ ng | p.2 ∈ 𝒜 p.1}) (jt : ℕ) {m : ℕ}
    (Φ : Fin m → ℕ → e.GridΩ ng → (Site e.N → EuclideanSpace ℝ (Fin 5)) → ℝ)
    (hm : ∀ i k, Measurable fun q : e.GridΩ ng × (ℝ × ℝ) =>
      Φ i k q.1 (sphereTest e.N (2 ^ n) q.2))
    (K : Fin m → ℝ) (hb : ∀ i k (ω : e.GridΩ ng), (∀ x, 0 ≤ e.str ω.1 x) → ∀ x,
      |Φ i k ω (sphereTest e.N (2 ^ n) x)| ≤ K i)
    (a : Fin m → ℝ) (hle : ∀ᵐ ω ∂e.gridLaw hν gr, ∀ k x,
      0 ≤ ∑ i, a i * Φ i k ω (sphereTest e.N (2 ^ n) x)) :
    0 ≤ ∑ i, a i * e.cInt hν gr 𝒜 (fun k y ω => testAt e.N n g y (Φ i k ω)) jt := by
  haveI := si_box_fin e.N
  set P := (volume.restrict (torusBox e.N)).prod (e.gridLaw hν gr) with hP
  have hgood : ∀ i k, Integrable (fun p : (ℝ × ℝ) × e.GridΩ ng =>
      (𝒜 p.1).indicator (fun ω => testAt e.N n g p.1 (Φ i k ω)) p.2) P := fun i k =>
    gl_good e gr hg n h𝒜 (hm i k) (hb i k)
  have hpt : ∀ k, ∀ᵐ p ∂P, 0 ≤ ∑ i, a i *
      (𝒜 p.1).indicator (fun ω => testAt e.N n g p.1 (Φ i k ω)) p.2 := by
    intro k
    filter_upwards [(Measure.quasiMeasurePreserving_snd (μ := volume.restrict (torusBox e.N))
      (ν := e.gridLaw hν gr)).ae (hle.and (e.grid_str_nonneg hν gr))] with p hp
    by_cases hin : p.2 ∈ 𝒜 p.1
    · simp only [Set.indicator_of_mem hin]
      exact gl_tA_comb ((si_G_meas hg n).comp (measurable_const.prodMk measurable_id))
        (si_G_bound hg n p.1) (fun i x => Φ i k p.2 (sphereTest e.N (2 ^ n) x))
        (fun i => (hm i k).comp (measurable_const.prodMk measurable_id)) K
        (fun i x => hb i k p.2 hp.2 x) a (fun x => hp.1 k x)
    · simp only [Set.indicator_of_notMem hin, mul_zero, Finset.sum_const_zero, le_refl]
  unfold Removal.cInt
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_nonneg fun k _ => ?_
  have hI : ∀ i ∈ (Finset.univ : Finset (Fin m)), Integrable (fun p : (ℝ × ℝ) × e.GridΩ ng =>
      a i * (𝒜 p.1).indicator (fun ω => testAt e.N n g p.1 (Φ i k ω)) p.2) P :=
    fun i _ => (hgood i k).const_mul (a i)
  have e1 : ∑ i, a i * (clockStep gr k * e.cAvg hν gr 𝒜 (fun y ω => testAt e.N n g y (Φ i k ω))) =
      clockStep gr k * ((e.N : ℝ) ^ 2)⁻¹ * ∫ p, ∑ i, a i *
        (𝒜 p.1).indicator (fun ω => testAt e.N n g p.1 (Φ i k ω)) p.2 ∂P := by
    rw [integral_finsetSum _ hI, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [gl_cAvg_eq e gr (hgood i k), integral_const_mul]
    ring
  rw [e1]
  exact mul_nonneg (mul_nonneg (is_tm_step_nonneg gr k) (by positivity))
    (integral_nonneg_of_ae (hpt k))

end Comb

section Comb7

variable (e : Removal) [e.IsRegular] [hν : IsProbabilityMeasure e.shift] {ng : ℕ}
  (gr : GridNodes ng)

/-- `gl_comb` for seven functionals. -/
private theorem gl_comb7 {C₀ L : ℝ} {g : ℝ × ℝ → ℝ}
    (hg : TorusDensity e.N C₀ L g) (n : ℕ) {𝒜 : ℝ × ℝ → Set (e.GridΩ ng)}
    (h𝒜 : MeasurableSet {p : (ℝ × ℝ) × e.GridΩ ng | p.2 ∈ 𝒜 p.1}) (jt : ℕ)
    (Φ₀ Φ₁ Φ₂ Φ₃ Φ₄ Φ₅ Φ₆ : ℕ → e.GridΩ ng → (Site e.N → EuclideanSpace ℝ (Fin 5)) → ℝ)
    (hm : ∀ k, (Measurable fun q : e.GridΩ ng × (ℝ × ℝ) =>
        Φ₀ k q.1 (sphereTest e.N (2 ^ n) q.2)) ∧
      (Measurable fun q : e.GridΩ ng × (ℝ × ℝ) => Φ₁ k q.1 (sphereTest e.N (2 ^ n) q.2)) ∧
      (Measurable fun q : e.GridΩ ng × (ℝ × ℝ) => Φ₂ k q.1 (sphereTest e.N (2 ^ n) q.2)) ∧
      (Measurable fun q : e.GridΩ ng × (ℝ × ℝ) => Φ₃ k q.1 (sphereTest e.N (2 ^ n) q.2)) ∧
      (Measurable fun q : e.GridΩ ng × (ℝ × ℝ) => Φ₄ k q.1 (sphereTest e.N (2 ^ n) q.2)) ∧
      (Measurable fun q : e.GridΩ ng × (ℝ × ℝ) => Φ₅ k q.1 (sphereTest e.N (2 ^ n) q.2)) ∧
      (Measurable fun q : e.GridΩ ng × (ℝ × ℝ) => Φ₆ k q.1 (sphereTest e.N (2 ^ n) q.2)))
    (K₀ K₁ K₂ K₃ K₄ K₅ K₆ : ℝ)
    (hb : ∀ k (ω : e.GridΩ ng), (∀ x, 0 ≤ e.str ω.1 x) → ∀ x,
      |Φ₀ k ω (sphereTest e.N (2 ^ n) x)| ≤ K₀ ∧ |Φ₁ k ω (sphereTest e.N (2 ^ n) x)| ≤ K₁ ∧
      |Φ₂ k ω (sphereTest e.N (2 ^ n) x)| ≤ K₂ ∧ |Φ₃ k ω (sphereTest e.N (2 ^ n) x)| ≤ K₃ ∧
      |Φ₄ k ω (sphereTest e.N (2 ^ n) x)| ≤ K₄ ∧ |Φ₅ k ω (sphereTest e.N (2 ^ n) x)| ≤ K₅ ∧
      |Φ₆ k ω (sphereTest e.N (2 ^ n) x)| ≤ K₆)
    (a₀ a₁ a₂ a₃ a₄ a₅ a₆ : ℝ) (hle : ∀ᵐ ω ∂e.gridLaw hν gr, ∀ k x,
      0 ≤ a₀ * Φ₀ k ω (sphereTest e.N (2 ^ n) x) + a₁ * Φ₁ k ω (sphereTest e.N (2 ^ n) x) +
        a₂ * Φ₂ k ω (sphereTest e.N (2 ^ n) x) + a₃ * Φ₃ k ω (sphereTest e.N (2 ^ n) x) +
        a₄ * Φ₄ k ω (sphereTest e.N (2 ^ n) x) + a₅ * Φ₅ k ω (sphereTest e.N (2 ^ n) x) +
        a₆ * Φ₆ k ω (sphereTest e.N (2 ^ n) x)) :
    0 ≤ a₀ * e.cInt hν gr 𝒜 (fun k y ω => testAt e.N n g y (Φ₀ k ω)) jt +
      a₁ * e.cInt hν gr 𝒜 (fun k y ω => testAt e.N n g y (Φ₁ k ω)) jt +
      a₂ * e.cInt hν gr 𝒜 (fun k y ω => testAt e.N n g y (Φ₂ k ω)) jt +
      a₃ * e.cInt hν gr 𝒜 (fun k y ω => testAt e.N n g y (Φ₃ k ω)) jt +
      a₄ * e.cInt hν gr 𝒜 (fun k y ω => testAt e.N n g y (Φ₄ k ω)) jt +
      a₅ * e.cInt hν gr 𝒜 (fun k y ω => testAt e.N n g y (Φ₅ k ω)) jt +
      a₆ * e.cInt hν gr 𝒜 (fun k y ω => testAt e.N n g y (Φ₆ k ω)) jt := by
  have h := gl_comb e gr hg n h𝒜 jt ![Φ₀, Φ₁, Φ₂, Φ₃, Φ₄, Φ₅, Φ₆]
    (fun i k => by
      obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := hm k
      fin_cases i
      exacts [h0, h1, h2, h3, h4, h5, h6])
    ![K₀, K₁, K₂, K₃, K₄, K₅, K₆]
    (fun i k ω hω x => by
      obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := hb k ω hω x
      fin_cases i
      exacts [h0, h1, h2, h3, h4, h5, h6])
    ![a₀, a₁, a₂, a₃, a₄, a₅, a₆]
    (hle.mono fun ω h k x => by simpa [Fin.sum_univ_seven] using h k x)
  simpa [Fin.sum_univ_seven] using h

end Comb7

private theorem gl_abs_le {x K : ℝ} (h : 0 ≤ x ∧ x ≤ K) : |x| ≤ K := by
  rw [abs_of_nonneg h.1]; exact h.2

/-- The input `GridLines` of the threshold estimate. -/
theorem grid_lines {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) : GridLines χ := by
  obtain ⟨c₀, ξ₀, hc₀, hξ₀, hFG⟩ :=
    AndersonEdge.frozen_generator (F := EuclideanSpace ℝ (Fin 5)) hχ
  refine ⟨ξ₀, hξ₀, fun ξ hξ hξξ => ?_⟩
  obtain ⟨c, C, hc, hC, hFGξ⟩ := hFG ξ hξ hξξ
  refine ⟨c, C, hc, hC, fun ηg hηg hηg1 => ?_⟩
  obtain ⟨Cη, hCη, hFGη⟩ := hFGξ ηg hηg hηg1
  refine ⟨Cη, hCη, fun Cd hCd => ?_⟩
  obtain ⟨Cm, hCm, hGD⟩ := AndersonEdge.grid_doob hχ Cd hCd
  refine ⟨Cm, hCm, ?_⟩
  intro N _ sig Astar τ hsig hAstar T hT hτ0 hτ1 n L hnL hLN g hg C₅ hC₅ η hη
  obtain ⟨n₀, hn₀⟩ := hGD N sig Astar τ hsig hAstar T hT hτ0 hτ1 n L hnL hLN g hg C₅ hC₅ η hη
  have hΛ : 0 < Astar / sig := div_pos hAstar hsig
  refine ⟨max n₀ (max (⌈32 / τ⌉₊ + 1) (⌈1 / (c₀ * (Astar / sig))⌉₊ + 1)),
    fun e' hreg hχe hN hsig' hAs hτe hn => ?_⟩
  haveI : e'.IsRegular := hreg
  have hn1 : n₀ ≤ e'.ncp := le_trans (le_max_left _ _) hn
  have hn2 : ⌈32 / τ⌉₊ + 1 ≤ e'.ncp :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hn3 : ⌈1 / (c₀ * (Astar / sig))⌉₊ + 1 ≤ e'.ncp :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  obtain ⟨hν, h₀, hh₀, hGDn⟩ := hn₀ e' hreg hχe hN hsig' hAs hτe hn1
  subst hχe hN hsig' hAs hτe
  have hncp : 0 < e'.ncp := by omega
  have hncpR : (0 : ℝ) < e'.ncp := by exact_mod_cast hncp
  have hτ0' : 0 < e'.τ := hτ0
  have hτ1' : e'.τ < 1 := hτ1
  have hp : ∀ (A : Finset (Site e'.N × Fin e'.ncp)) i, copyP e'.τ A i ≤ 1 / 32 := by
    intro A i
    refine (copyP_le hτ0' hτ1'.le hncp A i).trans ?_
    have h1 : 32 / e'.τ ≤ e'.ncp := by
      have := Nat.le_ceil (32 / e'.τ)
      have h2 : (⌈32 / e'.τ⌉₊ : ℝ) ≤ e'.ncp := by exact_mod_cast (by omega : _ ≤ e'.ncp)
      linarith
    rw [div_le_iff₀ hτ0'] at h1
    exact one_div_le_one_div_of_le (by norm_num) h1
  have hratio : copyBeta e'.τ e'.ncp / (e'.Astar / e'.sig) ≤ c₀ := by
    rw [div_le_iff₀ hΛ]
    have h1 : 1 / (c₀ * (e'.Astar / e'.sig)) ≤ e'.ncp := by
      have := Nat.le_ceil (1 / (c₀ * (e'.Astar / e'.sig)))
      have h2 : (⌈1 / (c₀ * (e'.Astar / e'.sig))⌉₊ : ℝ) ≤ e'.ncp := by
        exact_mod_cast (by omega : _ ≤ e'.ncp)
      linarith
    have hcΛ : 0 < c₀ * (e'.Astar / e'.sig) := mul_pos hc₀ hΛ
    rw [div_le_iff₀ hcΛ] at h1
    unfold copyBeta
    rw [div_le_iff₀ hncpR]
    nlinarith
  refine ⟨hν, h₀, hh₀, ?_⟩
  intro ng gr hfit r r' hr 𝒜 h𝒜 jt hjt ℓ 𝒜c Sh th thp mart Vst V1o HR
  haveI : IsProbabilityMeasure e'.shift := hν
  obtain ⟨g1, g2⟩ := hGDn ng gr hfit r 𝒜 h𝒜 jt hjt
  have hn' : (2 : ℝ) ^ n ≤ e'.N := hnL.trans hLN
  have hβ : 0 < copyBeta e'.τ e'.ncp := div_pos (by linarith) hncpR
  have hac : e'.shift ≪ volume := gl_shift_ac e'.χ (e'.Astar / e'.sig)
    (by rw [Ne, Real.toNNReal_eq_zero, not_le]; exact hβ)
  have hℓ : 0 ≤ ℓ := (mul_pos hξ hAstar).le
  -- the integrands
  let G0 : ℕ → ℝ × ℝ → e'.GridΩ ng → ℝ := fun k y ω => testAt e'.N n g y fun X =>
    frGen (𝒜c ω k) e'.shift (copyBeta e'.τ e'.ncp)
      (fun 𝒜' S' => scoreV0 𝒜' S' (fun a => X a.1) (th ω k)) (Sh ω k)
  let G1 : ℕ → ℝ × ℝ → e'.GridΩ ng → ℝ := fun k y ω => testAt e'.N n g y fun X =>
    frGen (𝒜c ω k) e'.shift (copyBeta e'.τ e'.ncp)
      (fun 𝒜' S' => scoreV1and 𝒜' S' (fun a => X a.1) (th ω k)) (Sh ω k)
  let V0 : ℕ → ℝ × ℝ → e'.GridΩ ng → ℝ := fun k y ω => testAt e'.N n g y fun X =>
    scoreV0 (𝒜c ω k) (Sh ω k) (fun a => X a.1) (th ω k)
  let V1a : ℕ → ℝ × ℝ → e'.GridΩ ng → ℝ := fun k y ω => testAt e'.N n g y fun X =>
    scoreV1and (𝒜c ω k) (Sh ω k) (fun a => X a.1) (th ω k)
  let Vp : ℕ → ℝ × ℝ → e'.GridΩ ng → ℝ := fun k y ω => testAt e'.N n g y fun X =>
    scoreVplus (𝒜c ω k) (Sh ω k) (fun a => X a.1) (th ω k)
  let Vpp : ℕ → ℝ × ℝ → e'.GridΩ ng → ℝ := fun k y ω => testAt e'.N n g y fun X =>
    scoreVplus (𝒜c ω k) (Sh ω k) (fun a => X a.1) (thp ω k)
  let Ls : ℕ → ℝ × ℝ → e'.GridΩ ng → ℝ := fun k y ω => testAt e'.N n g y fun X =>
    scoreLstar (𝒜c ω k) (Sh ω k) (fun a => X a.1) (th ω k) (thp ω k)
  let Z : ℕ → ℝ × ℝ → e'.GridΩ ng → ℝ := fun _ y _ => testAt e'.N n g y fun _ => 0
  let A0 : ℝ × ℝ → e'.GridΩ ng → ℝ := fun y ω => testAt e'.N n g y fun X =>
    scoreV0 (𝒜c ω jt) (Sh ω jt) (fun a => X a.1) (th ω jt)
  let A1 : ℝ × ℝ → e'.GridΩ ng → ℝ := fun y ω => testAt e'.N n g y fun X =>
    scoreV1and (𝒜c ω jt) (Sh ω jt) (fun a => X a.1) (th ω jt)
  have g1' : e'.cInt hν gr 𝒜 G0 jt ≤ e'.cAvg hν gr 𝒜 A0 + C₅ * e'.cInt hν gr 𝒜 V0 jt +
      (1 + 3 * C₅ * T) * mart + η := g1
  have g2' : e'.cInt hν gr 𝒜 G1 jt ≤ e'.cAvg hν gr 𝒜 A1 + 2 * C₅ * e'.cInt hν gr 𝒜 V1a jt +
      (1 + 6 * C₅ * T) * mart + η := g2
  -- measurability and bounds of the integrands
  have mG : ∀ (i : Fin 3) k, Measurable fun q : e'.GridΩ ng × (ℝ × ℝ) =>
      frGen (𝒜c q.1 k) e'.shift (copyBeta e'.τ e'.ncp)
        (fun 𝒜' S' => testMartingale_fun i (th q.1 k) 𝒜' S'
          (fun a => sphereTest e'.N (2 ^ n) q.2 a.1)) (Sh q.1 k) := fun i k =>
    gl_node_meas e' gr C₅ r r' n k (Ψ := fun 𝒜 S X θ _ => frGen 𝒜 e'.shift
      (copyBeta e'.τ e'.ncp) (fun 𝒜' S' => testMartingale_fun i θ 𝒜' S' X) S)
      (fun 𝒜 _ hS _ hX _ _ hθ _ => gl_frGen_meas i hβ.ne' hS hX hθ 𝒜)
  have bG : ∀ (i : Fin 3) k (ω : e'.GridΩ ng), (∀ x, 0 ≤ e'.str ω.1 x) → ∀ x,
      |frGen (𝒜c ω k) e'.shift (copyBeta e'.τ e'.ncp)
        (fun 𝒜' S' => testMartingale_fun i (th ω k) 𝒜' S'
          (fun a => sphereTest e'.N (2 ^ n) x a.1)) (Sh ω k)| ≤
        Fintype.card (CopyIdx (Site e'.N) e'.ncp) *
          (2 * (Fintype.card (CopyIdx (Site e'.N) e'.ncp) * 64)) := fun i k =>
    gl_node_bd e' gr hτ0' hτ1' hncp hC₅ r r' hn' k (Ψ := fun 𝒜 S X θ _ => frGen 𝒜 e'.shift
      (copyBeta e'.τ e'.ncp) (fun 𝒜' S' => testMartingale_fun i θ 𝒜' S' X) S)
      (fun 𝒜 _ _ _ _ hS hX hθ _ => gl_frGen_bd i hac hβ hS (by norm_num) hX hθ 𝒜)
  have mV : ∀ k, (Measurable fun q : e'.GridΩ ng × (ℝ × ℝ) =>
        scoreV0 (𝒜c q.1 k) (Sh q.1 k) (fun a => sphereTest e'.N (2 ^ n) q.2 a.1) (th q.1 k)) ∧
      (Measurable fun q : e'.GridΩ ng × (ℝ × ℝ) =>
        scoreV1and (𝒜c q.1 k) (Sh q.1 k) (fun a => sphereTest e'.N (2 ^ n) q.2 a.1) (th q.1 k)) ∧
      (Measurable fun q : e'.GridΩ ng × (ℝ × ℝ) =>
        scoreV1or (𝒜c q.1 k) (Sh q.1 k) (fun a => sphereTest e'.N (2 ^ n) q.2 a.1) (th q.1 k)) ∧
      (Measurable fun q : e'.GridΩ ng × (ℝ × ℝ) =>
        scoreVstar (𝒜c q.1 k) (Sh q.1 k) (fun a => sphereTest e'.N (2 ^ n) q.2 a.1) (th q.1 k)) ∧
      (Measurable fun q : e'.GridΩ ng × (ℝ × ℝ) =>
        scoreVplus (𝒜c q.1 k) (Sh q.1 k) (fun a => sphereTest e'.N (2 ^ n) q.2 a.1) (th q.1 k)) ∧
      (Measurable fun q : e'.GridΩ ng × (ℝ × ℝ) =>
        scoreVplus (𝒜c q.1 k) (Sh q.1 k) (fun a => sphereTest e'.N (2 ^ n) q.2 a.1)
          (thp q.1 k)) ∧
      (Measurable fun q : e'.GridΩ ng × (ℝ × ℝ) =>
        scoreLstar (𝒜c q.1 k) (Sh q.1 k) (fun a => sphereTest e'.N (2 ^ n) q.2 a.1) (th q.1 k)
          (thp q.1 k)) ∧
      (Measurable fun q : e'.GridΩ ng × (ℝ × ℝ) =>
        markHH (e'.nodeS q.1 k) (e'.absorb q.1.1 (clockRung q.1.2 k)) ℓ
          (sphereTest e'.N (2 ^ n) q.2) +
        markRR (e'.nodeS q.1 k) (e'.absorb q.1.1 (clockRung q.1.2 k)) ℓ
          (copyOmega e'.τ (e'.nodeA q.1 k)) (sphereTest e'.N (2 ^ n) q.2)) := fun k =>
    ⟨gl_node_meas e' gr C₅ r r' n k (Ψ := fun 𝒜 S X θ _ => scoreV0 𝒜 S X θ)
        (fun 𝒜 _ hS _ hX _ _ hθ _ => gl_V0_meas hS hX hθ 𝒜),
      gl_node_meas e' gr C₅ r r' n k (Ψ := fun 𝒜 S X θ _ => scoreV1and 𝒜 S X θ)
        (fun 𝒜 _ hS _ hX _ _ hθ _ => gl_V1_meas hS hX hθ 𝒜),
      gl_node_meas e' gr C₅ r r' n k (Ψ := fun 𝒜 S X θ _ => scoreV1or 𝒜 S X θ)
        (fun 𝒜 _ hS _ hX _ _ hθ _ => gl_V1o_meas hS hX hθ 𝒜),
      gl_node_meas e' gr C₅ r r' n k (Ψ := fun 𝒜 S X θ _ => scoreVstar 𝒜 S X θ)
        (fun 𝒜 _ hS _ hX _ _ hθ _ => gl_Vst_meas hS hX hθ 𝒜),
      gl_node_meas e' gr C₅ r r' n k (Ψ := fun 𝒜 S X θ _ => scoreVplus 𝒜 S X θ)
        (fun 𝒜 _ hS _ hX _ _ hθ _ => gl_Vp_meas hS hX hθ 𝒜),
      gl_node_meas e' gr C₅ r r' n k (Ψ := fun 𝒜 S X _ θp => scoreVplus 𝒜 S X θp)
        (fun 𝒜 _ hS _ hX _ _ _ hθp => gl_Vp_meas hS hX hθp 𝒜),
      gl_node_meas e' gr C₅ r r' n k (Ψ := fun 𝒜 S X θ θp => scoreLstar 𝒜 S X θ θp)
        (fun 𝒜 _ hS _ hX _ _ hθ hθp => gl_Ls_meas hS hX hθ hθp 𝒜),
      gl_node_HR_meas e' (ng := ng) n k ℓ⟩
  have bV : ∀ k (ω : e'.GridΩ ng), (∀ x, 0 ≤ e'.str ω.1 x) → ∀ x,
      |scoreV0 (𝒜c ω k) (Sh ω k) (fun a => sphereTest e'.N (2 ^ n) x a.1) (th ω k)| ≤
        Fintype.card (CopyIdx (Site e'.N) e'.ncp) * 64 ∧
      |scoreV1and (𝒜c ω k) (Sh ω k) (fun a => sphereTest e'.N (2 ^ n) x a.1) (th ω k)| ≤
        Fintype.card (CopyIdx (Site e'.N) e'.ncp) * 64 ∧
      |scoreV1or (𝒜c ω k) (Sh ω k) (fun a => sphereTest e'.N (2 ^ n) x a.1) (th ω k)| ≤
        Fintype.card (CopyIdx (Site e'.N) e'.ncp) *
          (Fintype.card (CopyIdx (Site e'.N) e'.ncp) * 64) ∧
      |scoreVstar (𝒜c ω k) (Sh ω k) (fun a => sphereTest e'.N (2 ^ n) x a.1) (th ω k)| ≤
        Fintype.card (CopyIdx (Site e'.N) e'.ncp) * 64 +
          Fintype.card (CopyIdx (Site e'.N) e'.ncp) *
            (Fintype.card (CopyIdx (Site e'.N) e'.ncp) * 64) ∧
      |scoreVplus (𝒜c ω k) (Sh ω k) (fun a => sphereTest e'.N (2 ^ n) x a.1) (th ω k)| ≤
        Fintype.card (CopyIdx (Site e'.N) e'.ncp) * (Fintype.card (CopyIdx (Site e'.N) e'.ncp) *
          (Fintype.card (CopyIdx (Site e'.N) e'.ncp) * 64)) ∧
      |scoreVplus (𝒜c ω k) (Sh ω k) (fun a => sphereTest e'.N (2 ^ n) x a.1) (thp ω k)| ≤
        Fintype.card (CopyIdx (Site e'.N) e'.ncp) * (Fintype.card (CopyIdx (Site e'.N) e'.ncp) *
          (Fintype.card (CopyIdx (Site e'.N) e'.ncp) * 64)) ∧
      |scoreLstar (𝒜c ω k) (Sh ω k) (fun a => sphereTest e'.N (2 ^ n) x a.1) (th ω k)
          (thp ω k)| ≤
        Fintype.card (CopyIdx (Site e'.N) e'.ncp) *
          (Fintype.card (CopyIdx (Site e'.N) e'.ncp) * 64) ∧
      |markHH (e'.nodeS ω k) (e'.absorb ω.1 (clockRung ω.2 k)) ℓ (sphereTest e'.N (2 ^ n) x) +
        markRR (e'.nodeS ω k) (e'.absorb ω.1 (clockRung ω.2 k)) ℓ
          (copyOmega e'.τ (e'.nodeA ω k)) (sphereTest e'.N (2 ^ n) x)| ≤
        Fintype.card (Site e'.N) * (Fintype.card (Site e'.N) * (4 * 64)) +
          Fintype.card (Site e'.N) * (Fintype.card (Site e'.N) * (4 * 64)) := fun k ω hω x =>
    ⟨gl_node_bd e' gr hτ0' hτ1' hncp hC₅ r r' hn' k (Ψ := fun 𝒜 S X θ _ => scoreV0 𝒜 S X θ)
        (fun 𝒜 _ _ _ _ hS hX hθ _ => gl_abs_le (gl_bound_V0 hS hX hθ 𝒜)) ω hω x,
      gl_node_bd e' gr hτ0' hτ1' hncp hC₅ r r' hn' k (Ψ := fun 𝒜 S X θ _ => scoreV1and 𝒜 S X θ)
        (fun 𝒜 _ _ _ _ hS hX hθ _ => gl_abs_le (gl_bound_V1 hS hX hθ 𝒜)) ω hω x,
      gl_node_bd e' gr hτ0' hτ1' hncp hC₅ r r' hn' k (Ψ := fun 𝒜 S X θ _ => scoreV1or 𝒜 S X θ)
        (fun 𝒜 _ _ _ _ hS hX hθ _ => gl_abs_le (gl_bound_V1o hS (by norm_num) hX hθ 𝒜)) ω hω x,
      gl_node_bd e' gr hτ0' hτ1' hncp hC₅ r r' hn' k (Ψ := fun 𝒜 S X θ _ => scoreVstar 𝒜 S X θ)
        (fun 𝒜 _ _ _ _ hS hX hθ _ => gl_abs_le (gl_bound_Vst hS (by norm_num) hX hθ 𝒜)) ω hω x,
      gl_node_bd e' gr hτ0' hτ1' hncp hC₅ r r' hn' k (Ψ := fun 𝒜 S X θ _ => scoreVplus 𝒜 S X θ)
        (fun 𝒜 _ _ _ _ hS hX hθ _ => gl_abs_le (gl_bound_Vp hS (by norm_num) hX hθ 𝒜)) ω hω x,
      gl_node_bd e' gr hτ0' hτ1' hncp hC₅ r r' hn' k
        (Ψ := fun 𝒜 S X _ θp => scoreVplus 𝒜 S X θp)
        (fun 𝒜 _ _ _ _ hS hX _ hθp => gl_abs_le (gl_bound_Vp hS (by norm_num) hX hθp 𝒜)) ω hω x,
      gl_node_bd e' gr hτ0' hτ1' hncp hC₅ r r' hn' k
        (Ψ := fun 𝒜 S X θ θp => scoreLstar 𝒜 S X θ θp)
        (fun 𝒜 _ _ _ θp hS hX hθ _ => gl_abs_le (gl_bound_Ls hS (by norm_num) hX hθ θp 𝒜)) ω hω x,
      gl_abs_le (gl_node_HR_bd e' hτ0' hτ1' hn' k hℓ ω hω x)⟩
  -- the pointwise lines of §54.5 at a sample with strengths in `{0, σ}`
  have hX : ∀ ω : e'.GridΩ ng, (∀ x, e'.str ω.1 x = 0 ∨ e'.str ω.1 x = e'.sig) → ∀ (k : ℕ)
      (X : Site e'.N → EuclideanSpace ℝ (Fin 5)),
      c * scoreV1or (𝒜c ω k) (Sh ω k) (fun a => X a.1) (th ω k) ≤
        frGen (𝒜c ω k) e'.shift (copyBeta e'.τ e'.ncp)
          (fun 𝒜' S' => scoreV0 𝒜' S' (fun a => X a.1) (th ω k)) (Sh ω k) +
        C * (scoreVstar (𝒜c ω k) (Sh ω k) (fun a => X a.1) (th ω k) +
          (markHH (e'.nodeS ω k) (e'.absorb ω.1 (clockRung ω.2 k)) ℓ X +
            markRR (e'.nodeS ω k) (e'.absorb ω.1 (clockRung ω.2 k)) ℓ
              (copyOmega e'.τ (e'.nodeA ω k)) X)) ∧
      c * scoreVplus (𝒜c ω k) (Sh ω k) (fun a => X a.1) (th ω k) ≤
        frGen (𝒜c ω k) e'.shift (copyBeta e'.τ e'.ncp)
          (fun 𝒜' S' => scoreV1and 𝒜' S' (fun a => X a.1) (th ω k)) (Sh ω k) +
        ηg * scoreVplus (𝒜c ω k) (Sh ω k) (fun a => X a.1) (thp ω k) +
        Cη * (scoreVstar (𝒜c ω k) (Sh ω k) (fun a => X a.1) (th ω k) +
          scoreV1or (𝒜c ω k) (Sh ω k) (fun a => X a.1) (th ω k) +
          (markHH (e'.nodeS ω k) (e'.absorb ω.1 (clockRung ω.2 k)) ℓ X +
            markRR (e'.nodeS ω k) (e'.absorb ω.1 (clockRung ω.2 k)) ℓ
              (copyOmega e'.τ (e'.nodeA ω k)) X) +
          scoreLstar (𝒜c ω k) (Sh ω k) (fun a => X a.1) (th ω k) (thp ω k)) := by
    intro ω hω k X
    have hσ : ∀ x, 0 ≤ e'.str ω.1 x := fun x => by
      rcases hω x with h | h
      · rw [h]
      · rw [h]; exact hreg.sig_pos.le
    by_cases hinv : ∀ (A' : Finset (Site e'.N × Fin e'.ncp)) (y' : Site e'.N × Fin e'.ncp → ℝ),
        IsUnit (scatArg (physHam (e'.ham ω.1) (e'.str ω.1) A' y')
          (physAbsorb (e'.str ω.1) e'.τ A') e'.E 0).det
    · have hPA : AndersonEdge.PhysAdm c₀ (e'.ham ω.1) (e'.str ω.1) e'.sig e'.τ e'.E e'.Astar
          (e'.nodeA ω k) :=
        ⟨hreg.symm ω.1, hncp, hτ0', hτ1', hreg.sig_pos, hreg.astar_pos, hω, hratio,
          fun i => hp _ i, hinv⟩
      have hθ : ∀ i : Site e'.N, 0 ≤ e'.gridScore gr C₅ r ω k i ∧
          e'.gridScore gr C₅ r ω k i ≤ e'.gridScore gr C₅ r' ω k i ∧
          e'.gridScore gr C₅ r' ω k i ≤ 1 := fun i =>
        ⟨(gl_score_mem e' gr hC₅ r ω k i).1, gl_score_order e' gr hC₅ hr ω k i,
          (gl_score_mem e' gr hC₅ r' ω k i).2⟩
      obtain ⟨h1, h2⟩ := hFGη e'.N e'.ncp (e'.ham ω.1) (e'.str ω.1) e'.sig e'.τ e'.E
        e'.Astar (e'.nodeA ω k) (clockY ω.2 k ∘ e'.lab) X _ _ hPA hθ
      have h1' : frGen (𝒜c ω k) e'.shift (copyBeta e'.τ e'.ncp)
          (fun 𝒜' S' => scoreV0 𝒜' S' (fun a => X a.1) (th ω k)) (Sh ω k) ≥
          c * scoreV1or (𝒜c ω k) (Sh ω k) (fun a => X a.1) (th ω k) -
            C * (scoreVstar (𝒜c ω k) (Sh ω k) (fun a => X a.1) (th ω k) +
              markHH (e'.nodeS ω k) (e'.absorb ω.1 (clockRung ω.2 k)) ℓ X) := h1
      have h2' : frGen (𝒜c ω k) e'.shift (copyBeta e'.τ e'.ncp)
          (fun 𝒜' S' => scoreV1and 𝒜' S' (fun a => X a.1) (th ω k)) (Sh ω k) ≥
          c * scoreVplus (𝒜c ω k) (Sh ω k) (fun a => X a.1) (th ω k) -
            ηg * scoreVplus (𝒜c ω k) (Sh ω k) (fun a => X a.1) (thp ω k) -
            Cη * (scoreVstar (𝒜c ω k) (Sh ω k) (fun a => X a.1) (th ω k) +
              scoreV1or (𝒜c ω k) (Sh ω k) (fun a => X a.1) (th ω k) +
              markHH (e'.nodeS ω k) (e'.absorb ω.1 (clockRung ω.2 k)) ℓ X +
              markRR (e'.nodeS ω k) (e'.absorb ω.1 (clockRung ω.2 k)) ℓ
                (copyOmega e'.τ (e'.nodeA ω k)) X +
              scoreLstar (𝒜c ω k) (Sh ω k) (fun a => X a.1) (th ω k) (thp ω k)) := h2
      have hRR : 0 ≤ markRR (e'.nodeS ω k) (e'.absorb ω.1 (clockRung ω.2 k)) ℓ
          (copyOmega e'.τ (e'.nodeA ω k)) X :=
        gl_RR_nonneg _ _ _ (fun i => (gl_omega_mem hτ0' hτ1' (e'.nodeA ω k) i).1) X
      have hCR := mul_nonneg hC.le hRR
      constructor
      · linarith
      · linarith
    · push_neg at hinv
      obtain ⟨A₁, y₁, h₁⟩ := hinv
      have hone : e'.nodeS ω k = 1 :=
        (gl_state_cases (hreg.symm ω.1) hσ hτ0' hτ1'.le (E := e'.E)
          (e'.nodeA ω k) (clockY ω.2 k ∘ e'.lab)).resolve_left fun h =>
            gl_dichotomy (hreg.symm ω.1) hσ hτ0' hτ1'.le h₁ h.1
      have hSh : Sh ω k = 1 := by
        show copyMatrix e'.τ (e'.nodeA ω k) (e'.nodeS ω k) = 1
        rw [hone]
        simp [copyMatrix]
      obtain ⟨o1, o2, o3, o4⟩ := gl_score_one (𝒜c ω k) (fun a => X a.1) (th ω k) (thp ω k)
      have o5 := (gl_score_one (𝒜c ω k) (fun a => X a.1) (thp ω k) (thp ω k)).2.2.1
      have f0 : frGen (𝒜c ω k) e'.shift (copyBeta e'.τ e'.ncp)
          (fun 𝒜' S' => scoreV0 𝒜' S' (fun a => X a.1) (th ω k)) 1 = 0 :=
        gl_frGen_one 1 (Or.inl rfl) e'.shift (copyBeta e'.τ e'.ncp) (th ω k) (𝒜c ω k)
          (fun a => X a.1)
      have f1 : frGen (𝒜c ω k) e'.shift (copyBeta e'.τ e'.ncp)
          (fun 𝒜' S' => scoreV1and 𝒜' S' (fun a => X a.1) (th ω k)) 1 = 0 :=
        gl_frGen_one 2 (Or.inr rfl) e'.shift (copyBeta e'.τ e'.ncp) (th ω k) (𝒜c ω k)
          (fun a => X a.1)
      rw [hSh, hone, o1, o2, o3, o4, o5, f0, f1, gl_HR_one]
      constructor <;> simp
  -- the order of the scored variations at a sample with nonnegative strengths
  have hO : ∀ ω : e'.GridΩ ng, (∀ x, 0 ≤ e'.str ω.1 x) → ∀ (k : ℕ)
      (X : Site e'.N → EuclideanSpace ℝ (Fin 5)),
      scoreV0 (𝒜c ω k) (Sh ω k) (fun a => X a.1) (th ω k) ≤
        scoreVstar (𝒜c ω k) (Sh ω k) (fun a => X a.1) (th ω k) ∧
      scoreV1and (𝒜c ω k) (Sh ω k) (fun a => X a.1) (th ω k) ≤
        scoreV1or (𝒜c ω k) (Sh ω k) (fun a => X a.1) (th ω k) := by
    intro ω hω k X
    have hU : Sh ω k ∈ unitaryGroup (CopyIdx (Site e'.N) e'.ncp) ℂ :=
      copyMatrix_mem_unitaryGroup hτ0' hτ1'.le hncp _ (e'.state_unitary hτ0'.le hτ1'.le hω _ _).1
    exact ⟨gl_V0_le_Vst hU _ (fun a => (gl_score_mem e' gr hC₅ r ω k a.1).1) _,
      gl_V1a_le_V1o hU _ (fun a => gl_score_mem e' gr hC₅ r ω k a.1) _⟩
  -- the four integrated combinations
  have Z0 : ∀ k (ω : e'.GridΩ ng) (x : ℝ × ℝ), |(fun (_ : ℕ) (_ : e'.GridΩ ng)
      (_ : Site e'.N → EuclideanSpace ℝ (Fin 5)) => (0 : ℝ)) k ω (sphereTest e'.N (2 ^ n) x)| ≤ 0 :=
    fun _ _ _ => by simp
  have I1 : 0 ≤ 1 * e'.cInt hν gr 𝒜 G0 jt + -c * e'.cInt hν gr 𝒜 V1o jt +
      C * e'.cInt hν gr 𝒜 Vst jt + C * e'.cInt hν gr 𝒜 HR jt + 0 * e'.cInt hν gr 𝒜 Z jt +
      0 * e'.cInt hν gr 𝒜 Z jt + 0 * e'.cInt hν gr 𝒜 Z jt :=
    gl_comb7 e' (hν := hν) gr hg n h𝒜 jt
      (fun k ω X => frGen (𝒜c ω k) e'.shift (copyBeta e'.τ e'.ncp)
        (fun 𝒜' S' => scoreV0 𝒜' S' (fun a => X a.1) (th ω k)) (Sh ω k))
      (fun k ω X => scoreV1or (𝒜c ω k) (Sh ω k) (fun a => X a.1) (th ω k))
      (fun k ω X => scoreVstar (𝒜c ω k) (Sh ω k) (fun a => X a.1) (th ω k))
      (fun k ω X => markHH (e'.nodeS ω k) (e'.absorb ω.1 (clockRung ω.2 k)) ℓ X +
        markRR (e'.nodeS ω k) (e'.absorb ω.1 (clockRung ω.2 k)) ℓ
          (copyOmega e'.τ (e'.nodeA ω k)) X)
      (fun _ _ _ => 0) (fun _ _ _ => 0) (fun _ _ _ => 0)
      (fun k => ⟨mG 1 k, (mV k).2.2.1, (mV k).2.2.2.1, (mV k).2.2.2.2.2.2.2, measurable_const,
        measurable_const, measurable_const⟩) _ _ _ _ 0 0 0
      (fun k ω hω x => ⟨bG 1 k ω hω x, (bV k ω hω x).2.2.1, (bV k ω hω x).2.2.2.1,
        (bV k ω hω x).2.2.2.2.2.2.2, Z0 k ω x, Z0 k ω x, Z0 k ω x⟩)
      1 (-c) C C 0 0 0
      (by
        filter_upwards [gl_ae_marks e' gr] with ω hω k x
        have := (hX ω hω k (sphereTest e'.N (2 ^ n) x)).1
        beta_reduce
        linarith)
  have I2 : 0 ≤ 1 * e'.cInt hν gr 𝒜 Vst jt + -1 * e'.cInt hν gr 𝒜 V0 jt +
      0 * e'.cInt hν gr 𝒜 Z jt + 0 * e'.cInt hν gr 𝒜 Z jt + 0 * e'.cInt hν gr 𝒜 Z jt +
      0 * e'.cInt hν gr 𝒜 Z jt + 0 * e'.cInt hν gr 𝒜 Z jt :=
    gl_comb7 e' (hν := hν) gr hg n h𝒜 jt
      (fun k ω X => scoreVstar (𝒜c ω k) (Sh ω k) (fun a => X a.1) (th ω k))
      (fun k ω X => scoreV0 (𝒜c ω k) (Sh ω k) (fun a => X a.1) (th ω k))
      (fun _ _ _ => 0) (fun _ _ _ => 0) (fun _ _ _ => 0) (fun _ _ _ => 0) (fun _ _ _ => 0)
      (fun k => ⟨(mV k).2.2.2.1, (mV k).1, measurable_const, measurable_const, measurable_const,
        measurable_const, measurable_const⟩) _ _ 0 0 0 0 0
      (fun k ω hω x => ⟨(bV k ω hω x).2.2.2.1, (bV k ω hω x).1, Z0 k ω x, Z0 k ω x, Z0 k ω x,
        Z0 k ω x, Z0 k ω x⟩)
      1 (-1) 0 0 0 0 0
      (by
        filter_upwards [e'.grid_str_nonneg hν gr] with ω hω k x
        have := (hO ω hω k (sphereTest e'.N (2 ^ n) x)).1
        beta_reduce
        linarith)
  have I3 : 0 ≤ 1 * e'.cInt hν gr 𝒜 G1 jt + -c * e'.cInt hν gr 𝒜 Vp jt +
      ηg * e'.cInt hν gr 𝒜 Vpp jt + Cη * e'.cInt hν gr 𝒜 Vst jt + Cη * e'.cInt hν gr 𝒜 V1o jt +
      Cη * e'.cInt hν gr 𝒜 HR jt + Cη * e'.cInt hν gr 𝒜 Ls jt :=
    gl_comb7 e' (hν := hν) gr hg n h𝒜 jt
      (fun k ω X => frGen (𝒜c ω k) e'.shift (copyBeta e'.τ e'.ncp)
        (fun 𝒜' S' => scoreV1and 𝒜' S' (fun a => X a.1) (th ω k)) (Sh ω k))
      (fun k ω X => scoreVplus (𝒜c ω k) (Sh ω k) (fun a => X a.1) (th ω k))
      (fun k ω X => scoreVplus (𝒜c ω k) (Sh ω k) (fun a => X a.1) (thp ω k))
      (fun k ω X => scoreVstar (𝒜c ω k) (Sh ω k) (fun a => X a.1) (th ω k))
      (fun k ω X => scoreV1or (𝒜c ω k) (Sh ω k) (fun a => X a.1) (th ω k))
      (fun k ω X => markHH (e'.nodeS ω k) (e'.absorb ω.1 (clockRung ω.2 k)) ℓ X +
        markRR (e'.nodeS ω k) (e'.absorb ω.1 (clockRung ω.2 k)) ℓ
          (copyOmega e'.τ (e'.nodeA ω k)) X)
      (fun k ω X => scoreLstar (𝒜c ω k) (Sh ω k) (fun a => X a.1) (th ω k) (thp ω k))
      (fun k => ⟨mG 2 k, (mV k).2.2.2.2.1, (mV k).2.2.2.2.2.1, (mV k).2.2.2.1, (mV k).2.2.1,
        (mV k).2.2.2.2.2.2.2, (mV k).2.2.2.2.2.2.1⟩) _ _ _ _ _ _ _
      (fun k ω hω x => ⟨bG 2 k ω hω x, (bV k ω hω x).2.2.2.2.1, (bV k ω hω x).2.2.2.2.2.1,
        (bV k ω hω x).2.2.2.1, (bV k ω hω x).2.2.1, (bV k ω hω x).2.2.2.2.2.2.2,
        (bV k ω hω x).2.2.2.2.2.2.1⟩)
      1 (-c) ηg Cη Cη Cη Cη
      (by
        filter_upwards [gl_ae_marks e' gr] with ω hω k x
        have := (hX ω hω k (sphereTest e'.N (2 ^ n) x)).2
        beta_reduce
        linarith)
  have I4 : 0 ≤ 1 * e'.cInt hν gr 𝒜 V1o jt + -1 * e'.cInt hν gr 𝒜 V1a jt +
      0 * e'.cInt hν gr 𝒜 Z jt + 0 * e'.cInt hν gr 𝒜 Z jt + 0 * e'.cInt hν gr 𝒜 Z jt +
      0 * e'.cInt hν gr 𝒜 Z jt + 0 * e'.cInt hν gr 𝒜 Z jt :=
    gl_comb7 e' (hν := hν) gr hg n h𝒜 jt
      (fun k ω X => scoreV1or (𝒜c ω k) (Sh ω k) (fun a => X a.1) (th ω k))
      (fun k ω X => scoreV1and (𝒜c ω k) (Sh ω k) (fun a => X a.1) (th ω k))
      (fun _ _ _ => 0) (fun _ _ _ => 0) (fun _ _ _ => 0) (fun _ _ _ => 0) (fun _ _ _ => 0)
      (fun k => ⟨(mV k).2.2.1, (mV k).2.1, measurable_const, measurable_const, measurable_const,
        measurable_const, measurable_const⟩) _ _ 0 0 0 0 0
      (fun k ω hω x => ⟨(bV k ω hω x).2.2.1, (bV k ω hω x).2.1, Z0 k ω x, Z0 k ω x, Z0 k ω x,
        Z0 k ω x, Z0 k ω x⟩)
      1 (-1) 0 0 0 0 0
      (by
        filter_upwards [e'.grid_str_nonneg hν gr] with ω hω k x
        have := (hO ω hω k (sphereTest e'.N (2 ^ n) x)).2
        beta_reduce
        linarith)
  have J2 := mul_nonneg hC₅ I2
  have J4 := mul_nonneg hC₅ I4
  refine ⟨?_, ?_⟩
  · have key : c * e'.cInt hν gr 𝒜 V1o jt ≤ e'.cAvg hν gr 𝒜 A0 +
        (C + C₅) * e'.cInt hν gr 𝒜 Vst jt + C * e'.cInt hν gr 𝒜 HR jt +
        (1 + 3 * C₅ * T) * mart + η := by
      linarith
    exact key
  · have key : c * e'.cInt hν gr 𝒜 Vp jt ≤ e'.cAvg hν gr 𝒜 A1 +
        ηg * e'.cInt hν gr 𝒜 Vpp jt + (Cη + 2 * C₅) * e'.cInt hν gr 𝒜 V1o jt +
        Cη * (e'.cInt hν gr 𝒜 Vst jt + e'.cInt hν gr 𝒜 HR jt + e'.cInt hν gr 𝒜 Ls jt) +
        (1 + 6 * C₅ * T) * mart + η := by
      linarith
    exact key

end AndersonEdge
