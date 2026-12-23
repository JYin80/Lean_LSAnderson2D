module

public import Anderson2D.PathWarm.PathInputs
public import Anderson2D.Source.Step
public import Anderson2D.Source.Scalar
public import Anderson2D.Source.Drift
public import Anderson2D.Source.PairOps
public import Anderson2D.Source.FirstRun
public import Anderson2D.PathWarm.TwWarm

/-!
# The first proposal on the transition range

The source estimate from time zero to the first join on the transition range, in the proof of
Proposition 18 [tp:path].
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Fourier Anderson2D.CommonJump Anderson2D.Stage

noncomputable section

namespace Anderson2D.PathWarm

variable {l : ℕ} [NeZero l]

/-- One grid step of the Gram deviation `ℋ`, second line of (16.7) [pa:ito], without the smoothing
line: at a positive solution with `1/2 ≤ y ≤ 2`, `‖(1 − Q)⁻¹‖ ≤ C₁` and `J₀/K + ‖𝒱‖² + kk/K ≤ 1`,
the expected change of `ℋ` with the source fixed and the draw truncated at `v^{−1/12}` is the step
length times the drift rate up to `V^{−1}` times the step length. -/
def StepHStmt : Prop :=
  ∀ C₁ Ab B₀ aρ : ℝ, 1 ≤ C₁ → 1 ≤ Ab → 31 ≤ B₀ → 19 ≤ aρ → ∃ Ag 𝔪₀ : ℝ, ∀ 𝔪 : ℝ, 𝔪₀ ≤ 𝔪 →
    ∀ (l : ℕ) [NeZero l], 𝔪 ^ 32 ≤ (l : ℝ) → (l : ℝ) ≤ 𝔪 ^ (B₀ + 1) →
    ∀ (H0 : Matrix (Site l) (Site l) ℂ) (E Y : ℝ), RealSym H0 → |E| ≤ 4 → 1 / C₁ ≤ Y →
    Y ≤ C₁ * Real.log 𝔪 → ∀ (Z : Site l → ℝ) (s s' : ℝ) (ν : Site l → ℂ), 0 ≤ s → s < s' →
    s' ≤ 60 * Real.log 𝔪 → s' - s ≤ ((l : ℝ) ^ 2) ^ (-Ag) →
    IsPositiveRoot (respHam' H0 Z) E (remVar (1 / 𝔪) s) ν →
    ∀ (kk : ℕ) (q : Src l kk) (B : ℝ), 1 ≤ kk → (kk : ℝ) ≤ 𝔪 → 0 ≤ B → B ≤ 𝔪 →
    IsOrthProj q.2 → q.1 * q.2 = q.1 →
    (∀ v : Fin kk → ℝ, ∑ x, (q.1 *ᵥ v) x ^ 2 ≤ B * ∑ j, v j ^ 2) →
    let d := baseData H0 E (1 / 𝔪) Y (Z, s) ν
    let v := remVar (1 / 𝔪) s - remVar (1 / 𝔪) s'
    let ρ := ((l : ℝ) ^ 2) ^ (-aρ)
    let ν' : (Site l → ℝ) → Option (Site l → ℂ) := fun w =>
      baseStep H0 E (1 / 𝔪) ρ (Z + Real.sqrt v • w, s') ν
    let X : (Site l → ℝ) → RespData l := fun w =>
      baseData H0 E (1 / 𝔪) Y (Z + Real.sqrt v • w, s') ((ν' w).getD 0)
    SrcRoot d → (∀ x, 1 / 2 ≤ d.y x ∧ d.y x ≤ 2) → IsUnit (1 - analyticQ d.G d.β).det →
    OpNormLe (1 - analyticQ d.G d.β)⁻¹ C₁ → d.J 0 / d.m + opNorm d.Vc ^ 2 + kk / d.m ≤ 1 →
    (∀ w ∈ gaussFreezeSet (v ^ (-(1 / 12) : ℝ)), (ν' w).isSome) ∧
    |∫ w, (gaussFreezeSet (v ^ (-(1 / 12) : ℝ))).indicator
        (fun w => srcH (X w) q - srcH d q) w ∂stdGauss (Site l) -
      (s' - s) * driftH d q| ≤ (s' - s) * ((l : ℝ) ^ 2) ^ (-(1 : ℝ))

/-- One grid step of `ℋ` without the smoothing line. -/
theorem src_stepH : StepHStmt := by
  intro C₁ Ab B₀ aρ hC₁ _ _ haρ
  obtain ⟨Ag, 𝔪₀, h⟩ := step_core C₁ aρ hC₁ haρ
  refine ⟨Ag, 𝔪₀, ?_⟩
  intro 𝔪 h𝔪 l _ hl _ H0 E Y hH _ hY _ Z s s' ν hs0 hs hs' hδ hroot kk q B hk hk𝔪 _ hB hP _ hS d v
    ρ ν' X _ hy hu hC _
  obtain ⟨h1, -, h3⟩ := h 𝔪 h𝔪 l hl H0 E Y hH hY Z s s' ν hs0 hs hs' hδ hroot kk q B hk hk𝔪 hB hP
    hS (fun x => (hy x).1) hu hC
  exact ⟨h1, h3⟩

/-! ### The algebra of a source at a state -/

section State

variable {kk : ℕ}

/-- The resolvent of a positive solution is symmetric. -/
private theorem pathFirst_G_symm {d : RespData l} (hd : RootState d) (a b : Site l) :
    d.G a b = d.G b a := by
  obtain ⟨-, -, H, E, hH, hν, hG⟩ := hd
  rw [hG]
  exact root_resolvent_symm hH.1 hH.2 hν.1 b a

/-- The Gram of a source is symmetric. -/
private theorem pathFirst_gram_symm {d : RespData l} (hd : RootState d)
    (S : Matrix (Site l) (Fin kk) ℝ) : (srcGram d S).IsSymm := by
  have h : (d.G.map Complex.im)ᵀ = d.G.map Complex.im := by
    ext a b
    simp only [transpose_apply, map_apply, pathFirst_G_symm hd b a]
  rw [IsSymm, srcGram, transpose_mul, transpose_mul, transpose_transpose, h, Matrix.mul_assoc]

/-- The Gram of `SM` is `Mᵀ𝒜M`. -/
private theorem pathFirst_gram_mul (d : RespData l) (S : Matrix (Site l) (Fin kk) ℝ)
    (M : Matrix (Fin kk) (Fin kk) ℝ) : srcGram d (S * M) = Mᵀ * srcGram d S * M := by
  simp only [srcGram, transpose_mul, Matrix.mul_assoc]

/-- `ℋ ≥ 0`. -/
private theorem pathFirst_H_nonneg (d : RespData l) (q : Src l kk) : 0 ≤ srcH d q :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- An orthogonal projection does not increase the norm. -/
private theorem pathFirst_proj_le {P : Matrix (Fin kk) (Fin kk) ℝ} (hP : IsOrthProj P)
    (v : Fin kk → ℝ) : ∑ j, (P *ᵥ v) j ^ 2 ≤ ∑ j, v j ^ 2 := by
  have h1 : (P *ᵥ v) ⬝ᵥ (P *ᵥ v) = v ⬝ᵥ (P *ᵥ v) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hP.1.eq, mulVec_mulVec, hP.2, dotProduct_comm]
  have h2 : 0 ≤ (v - P *ᵥ v) ⬝ᵥ (v - P *ᵥ v) := by
    simp only [dotProduct, ← sq]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, h1, dotProduct_comm (P *ᵥ v) v] at h2
  simp only [sq]
  change (P *ᵥ v) ⬝ᵥ (P *ᵥ v) ≤ v ⬝ᵥ v
  linarith

/-- The entries of an orthogonal projection are at most `1`. -/
private theorem pathFirst_proj_entry {P : Matrix (Fin kk) (Fin kk) ℝ} (hP : IsOrthProj P)
    (i j : Fin kk) : |P i j| ≤ 1 := by
  have h1 := pathFirst_proj_le hP (Pi.single j 1)
  have h2 : ∑ i, (Pi.single j (1 : ℝ) : Fin kk → ℝ) i ^ 2 = 1 := by
    rw [Finset.sum_eq_single j] <;> simp +contextual
  rw [h2] at h1
  simp only [mulVec_single_one, col_apply] at h1
  have h3 := (Finset.single_le_sum (f := fun i => P i j ^ 2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ i)).trans h1
  exact (sq_le_one_iff_abs_le_one _).1 h3

/-- One deletion at the barriers `1/2, 2`: the Gram returns between the barriers, and each deleted
direction lowers `ℋ` by at least `1/4`. -/
private theorem pathFirst_del {d : RespData l} (hd : RootState d) {S : Matrix (Site l) (Fin kk) ℝ}
    {P₀ P : Matrix (Fin kk) (Fin kk) ℝ} (hP : IsOrthProj P) (hP₀ : P₀ * P = P) :
    let P' := srcDel (1 / 2) 2 (srcGram d (S * P)) P
    first_Inv d S P₀ P' ∧
      srcH d (S * P', P') + 1 / 4 * (P.trace - P'.trace) ≤ srcH d (S * P, P) := by
  intro P'
  have hA := pathFirst_gram_symm hd (S * P)
  have hPA : P * srcGram d (S * P) = srcGram d (S * P) := by
    rw [pathFirst_gram_mul, hP.1.eq, Matrix.mul_assoc P, ← Matrix.mul_assoc P P, hP.2]
  obtain ⟨h1, h2, h3, h4, h5⟩ := srcDel_spec hA hP hPA (lo := 1 / 2) (hi := 2) (by norm_num)
    (by norm_num)
  change IsOrthProj P' at h1
  change P * P' = P' at h2
  have hS : S * P' = S * P * P' := by rw [Matrix.mul_assoc, h2]
  have hG : srcGram d (S * P') = P' * srcGram d (S * P) * P' := by
    rw [hS, pathFirst_gram_mul, h1.1.eq]
  refine ⟨⟨h1, ?_, fun v => ?_⟩, ?_⟩
  · calc P₀ * P' = P₀ * (P * P') := by rw [h2]
      _ = P' := by rw [← Matrix.mul_assoc, hP₀, h2]
  · rw [hG]
    exact h4 v
  · have h6 := h5 (1 / 2) (by norm_num) (by norm_num) (by norm_num)
    rw [first_rank hP.2, first_rank h1.2] at h6
    unfold srcH
    simp only
    rw [hG]
    have e : ((1 : ℝ) / 2) ^ 2 = 1 / 4 := by norm_num
    rw [e] at h6
    linarith

/-- A crude bound of `ℋ` at a state with `1/4 ≤ y ≤ 2`, for sources with bounded entries. -/
private theorem pathFirst_bdd (l : ℕ) [NeZero l] (kk : ℕ) (β₀ T : ℝ) (hβ₀ : 0 < β₀) (hT : 0 ≤ T) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (d : RespData l) (q : Src l kk), RootState d → d.β = β₀ →
      (∀ x, 1 / 4 ≤ d.y x ∧ d.y x ≤ 2) → (∀ x j, |q.1 x j| ≤ T) → (∀ i j, |q.2 i j| ≤ 1) →
      srcH d q ≤ M := by
  obtain ⟨g, hg⟩ : ∃ g : ℝ, g = ∑ _b : Site l, (∑ _a : Site l, T * (8 / β₀ + 1)) * T := ⟨_, rfl⟩
  have hg0 : 0 ≤ g := by rw [hg]; positivity
  refine ⟨∑ _i : Fin kk, ∑ _j : Fin kk, (g + 1) ^ 2, by positivity, ?_⟩
  intro d q hd hβ hy hS hP
  obtain ⟨-, -, -, -, hward⟩ := pair_ward d hd
  have hG : ∀ a b, |(d.G a b).im| ≤ 8 / β₀ + 1 := fun a b => by
    have hya := hy a
    have hyb := hy b
    have h1 : ‖d.C a b‖ ^ 2 ≤ d.β * d.y a ^ 2 := by
      refine (Finset.single_le_sum (f := fun b => ‖d.C a b‖ ^ 2) (fun _ _ => sq_nonneg _)
        (Finset.mem_univ b)).trans (le_of_eq ?_)
      rw [hward a, RespData.mass, RespData.h]
      have := hd.2.1.ne'
      field_simp
    have h2 : ‖d.C a b‖ ^ 2 = d.β ^ 2 * d.y a * d.y b * ‖d.G a b‖ ^ 2 := by
      simp only [RespData.C, of_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow,
        sq_abs]
      rw [Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith)]
      ring
    rw [h2, hβ] at h1
    have h3 : β₀ * (1 / 4) * ‖d.G a b‖ ^ 2 ≤ 2 := by
      have h4 : (β₀ * d.y a) * (β₀ * d.y b * ‖d.G a b‖ ^ 2) ≤ (β₀ * d.y a) * d.y a := by
        linarith
      have h5 := le_of_mul_le_mul_left h4 (by nlinarith)
      have h6 : β₀ * (1 / 4) * ‖d.G a b‖ ^ 2 ≤ β₀ * d.y b * ‖d.G a b‖ ^ 2 := by
        have := hyb.1
        gcongr
      linarith
    have h4 : ‖d.G a b‖ ^ 2 ≤ 8 / β₀ := by
      rw [le_div_iff₀ hβ₀]
      linarith
    have h5 : ‖d.G a b‖ ≤ ‖d.G a b‖ ^ 2 + 1 := by nlinarith [sq_nonneg (‖d.G a b‖ - 1 / 2)]
    linarith [Complex.abs_im_le_norm (d.G a b)]
  have hgram : ∀ i j, |srcGram d q.1 i j| ≤ g := fun i j => by
    rw [srcGram, Matrix.mul_apply, hg]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => ?_)
    rw [abs_mul, Matrix.mul_apply]
    refine mul_le_mul ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_))
      (hS b j) (abs_nonneg _) (by positivity)
    rw [abs_mul, transpose_apply, map_apply]
    exact mul_le_mul (hS a i) (hG a b) (abs_nonneg _) hT
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  rw [← sq_abs]
  refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
  rw [Matrix.sub_apply]
  exact (abs_sub _ _).trans (add_le_add (hgram i j) (hP i j))

/-- The source at the first join with its bounds, from a good history. -/
private theorem pathFirst_final {l : ℕ} [NeZero l] {kk : ℕ} {d d0 : RespData l} (hd : RootState d)
    {p : Fin kk → Site l} {B B' fs f dim loss : ℝ} {q₀ : Src l kk}
    {P : Matrix (Fin kk) (Fin kk) ℝ} (hB : 0 ≤ B) (hB' : 2 * B ≤ B')
    (hq₀ : SrcGood d0 p B fs dim q₀) (hinv : first_Inv d q₀.1 q₀.2 P)
    (hF : srcF d (q₀.1 * P) ≤ f / 4) (hloss : q₀.2.trace - P.trace ≤ loss) :
    SrcGood d p B' f (dim - loss) (q₀.1 * P * srcNorm (srcGram d (q₀.1 * P)) P, P) := by
  obtain ⟨h1, h2, -, -, h5, -, h7⟩ := hq₀
  obtain ⟨n1, n2, n3, n4⟩ := first_norm hd hinv hB h5
  refine ⟨fun x hx j => ?_, hinv.1, n1, n2, fun v => (n3 v).trans ?_, by linarith, ?_⟩
  · have hz : ∀ i, q₀.1 x i = 0 := h1 x hx
    simp only [Matrix.mul_assoc]
    rw [Matrix.mul_apply]
    exact Finset.sum_eq_zero fun i _ => by rw [hz, zero_mul]
  · exact mul_le_mul_of_nonneg_right hB' (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  · rw [first_rank h2.2] at h7
    rw [first_rank hinv.1.2]
    linarith

end State

/-! ### One grid step -/

section Step

/-- `ℋ` is measurable in the state and the source. -/
private theorem pathFirst_H_meas {kk : ℕ} {Ω : Type*} [MeasurableSpace Ω] {d : Ω → RespData l}
    {m₀ β₀ : ℝ} {S : Ω → Matrix (Site l) (Fin kk) ℝ} (h : TsEvent_DatOK d m₀ β₀) (hS : Measurable S)
    {P : Ω → Matrix (Fin kk) (Fin kk) ℝ} (hP : Measurable P) :
    Measurable fun ω => srcH (d ω) (S ω, P ω) := by
  simp only [srcH, Matrix.sub_apply]
  refine Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ => ?_
  exact (((first_gram_meas h hS).eval_matrix (i := i) (j := j)).sub
    (hP.eval_matrix (i := i) (j := j))).pow_const 2

private theorem pathFirst_next_ok {l : ℕ} [NeZero l] (E γ Y ρ s' v : ℝ) {Ω : Type*}
    [MeasurableSpace Ω] {Z : Ω → Site l → ℝ} {ν : Ω → Site l → ℂ} {w : Ω → Site l → ℝ}
    (hZ : Measurable Z) (hν : Measurable ν) (hw : Measurable w) :
    TsEvent_DatOK (fun ω => first_next E γ Y ρ s' v (Z ω) (ν ω) (w ω)) (1 / (γ * Y))
      (Y ^ 2 * remVar γ s') := by
  have h1 : Measurable fun ω => Z ω + Real.sqrt v • w ω := hZ.add
    (show Measurable fun ω => Real.sqrt v • w ω from
      (measurable_const_smul (Real.sqrt v)).comp hw)
  have h2 : Measurable fun ω => (((Z ω + Real.sqrt v • w ω, s'), ν ω) :
      ((Site l → ℝ) × ℝ) × (Site l → ℂ)) := (h1.prodMk (measurable_const (a := s'))).prodMk hν
  have h3 := (contStep_measurable (l := l) E γ ρ).2.comp h2
  have h4 := tsEvent_clDat_ok E γ Y s' h1 h3
  exact h4

/-- The norm bound of a source bounds its entries. -/
private theorem pathFirst_entry {l kk : ℕ} [NeZero l] {S : Matrix (Site l) (Fin kk) ℝ} {B : ℝ}
    (hB : 0 ≤ B) (hS : ∀ v : Fin kk → ℝ, ∑ x, (S *ᵥ v) x ^ 2 ≤ B * ∑ j, v j ^ 2) (x : Site l)
    (j : Fin kk) : |S x j| ≤ B + 1 := by
  have h1 := hS (Pi.single j 1)
  have h2 : ∑ i, (Pi.single j (1 : ℝ) : Fin kk → ℝ) i ^ 2 = 1 := by
    rw [Finset.sum_eq_single j] <;> simp +contextual
  rw [h2, mul_one] at h1
  simp only [mulVec_single_one, col_apply] at h1
  have h3 := (Finset.single_le_sum (f := fun i => S i j ^ 2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ x)).trans h1
  rw [← sq_abs] at h3
  nlinarith [abs_nonneg (S x j), sq_nonneg (|S x j| - 1)]

/-- One step of the grid at a state with `1/2 ≤ y ≤ 3/2` and a stable `1 − Q`: on the set of small
draws the continuation gives a positive solution with `1/4 ≤ y ≤ 2`, and the mean of `ℋ` over this
set grows at most by the rate of (16.7) [pa:ito], up to `V^{−1}`. -/
private theorem pathFirst_step (hstep : StepHStmt) (C₁ B₀ aρ : ℝ) (hC₁ : 1 ≤ C₁)
    (hB₀ : 31 ≤ B₀) (haρ : 19 ≤ aρ) :
    ∃ Ag 𝔪₀ : ℝ, ∀ 𝔪 : ℝ, 𝔪₀ ≤ 𝔪 → ∀ (l : ℕ) [NeZero l], 𝔪 ^ 32 ≤ (l : ℝ) →
    (l : ℝ) ≤ 𝔪 ^ (B₀ + 1) → ∀ (E Y : ℝ), |E| ≤ 4 → 1 / C₁ ≤ Y → Y ≤ C₁ * Real.log 𝔪 →
    ∀ (Z : Site l → ℝ) (s s' : ℝ) (ν : Site l → ℂ), 0 ≤ s → s < s' →
    s' ≤ 60 * Real.log 𝔪 → s' - s ≤ ((l : ℝ) ^ 2) ^ (-Ag) →
    IsPositiveRoot (respHam Z) E (remVar (1 / 𝔪) s) ν →
    let d := clData E (1 / 𝔪) Y (Z, s) ν
    let v := remVar (1 / 𝔪) s - remVar (1 / 𝔪) s'
    let ρ := ((l : ℝ) ^ 2) ^ (-aρ)
    let Fr : Set (Site l → ℝ) := gaussFreezeSet (v ^ (-(1 / 12) : ℝ))
    let X := first_next E (1 / 𝔪) Y ρ s' v Z ν
    (∀ x, 1 / 2 ≤ d.y x ∧ d.y x ≤ 3 / 2) → IsUnit (1 - analyticQ d.G d.β).det →
    OpNormLe (1 - analyticQ d.G d.β)⁻¹ C₁ →
    ∀ (kk : ℕ) (q : Src l kk) (B : ℝ), 1 ≤ kk → (kk : ℝ) ≤ 𝔪 → 0 ≤ B → B ≤ 𝔪 → IsOrthProj q.2 →
    q.1 * q.2 = q.1 → (∀ v : Fin kk → ℝ, ∑ x, (q.1 *ᵥ v) x ^ 2 ≤ B * ∑ j, v j ^ 2) →
    d.J 0 / d.m + opNorm d.Vc ^ 2 + kk / d.m ≤ 1 →
    (∀ w ∈ Fr, RootState (X w) ∧ ∀ x, 1 / 4 ≤ (X w).y x ∧ (X w).y x ≤ 2) ∧
      ∫ w, Fr.indicator (fun w => srcH (X w) q) w ∂stdGauss (Site l) ≤
        srcH d q + (s' - s) * (driftH d q + ((l : ℝ) ^ 2) ^ (-(1 : ℝ))) := by
  obtain ⟨Ag, 𝔪₁, hcore⟩ := hstep C₁ 1 B₀ aρ hC₁ le_rfl hB₀ haρ
  refine ⟨Ag, max 𝔪₁ (4 * C₁), ?_⟩
  intro 𝔪 h𝔪 l _ hl hlB E Y hE hY hYu Z s s' ν hs0 hs hs' hδ hroot d v ρ Fr X hy hu hC kk q B hk hk𝔪
    hB0 hB hP hSP hS hsum
  have hRSym : RealSym (hopping l) := Probe.realSym_hopping
  have hc := hcore 𝔪 ((le_max_left _ _).trans h𝔪) l hl hlB (hopping l) E Y hRSym hE hY hYu Z s
    s' ν hs0 hs hs' hδ hroot kk q B hk hk𝔪 hB0 hB hP hSP hS
  have h𝔪C : 4 * C₁ ≤ 𝔪 := (le_max_right _ _).trans h𝔪
  have h𝔪1 : 1 ≤ 𝔪 := by linarith
  have h𝔪0 : 0 < 𝔪 := by linarith
  have hγ : 0 < 1 / 𝔪 := by positivity
  have hYi : 0 < 1 / C₁ := by positivity
  have hY0 : 0 < Y := by linarith
  have hRd := (first_root hγ hY0 hroot).1
  obtain ⟨hsome, hH⟩ := hc (first_root hγ hY0 hroot).2
    (fun x => ⟨(hy x).1, (hy x).2.trans (by norm_num)⟩) hu hC hsum
  -- the radius is small against `Y`
  have hV1 : 𝔪 ≤ (l : ℝ) ^ 2 := by
    have h1 : 𝔪 ≤ (l : ℝ) := (le_self_pow₀ h𝔪1 (by norm_num)).trans hl
    nlinarith
  have hρ : ρ ≤ 1 / (4 * C₁) := by
    have hV0 : 1 ≤ (l : ℝ) ^ 2 := h𝔪1.trans hV1
    calc ρ ≤ ((l : ℝ) ^ 2) ^ (-(1 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hV0 (by linarith)
      _ = 1 / (l : ℝ) ^ 2 := by rw [Real.rpow_neg_one, one_div]
      _ ≤ _ := one_div_le_one_div_of_le (by positivity) (h𝔪C.trans hV1)
  have hρY : ρ / Y ≤ 1 / 4 := by
    rw [div_le_iff₀ hY0]
    refine hρ.trans ?_
    have : 1 / (4 * C₁) = 1 / 4 * (1 / C₁) := by field_simp
    rw [this]
    linarith
  replace hsome : ∀ w ∈ Fr, (contStep E (1 / 𝔪) ρ (Z + Real.sqrt v • w, s') ν).isSome := hsome
  have hgood : ∀ w ∈ Fr, RootState (X w) ∧ ∀ x, 1 / 4 ≤ (X w).y x ∧ (X w).y x ≤ 2 := by
    intro w hw
    obtain ⟨ν', hν'⟩ := Option.isSome_iff_exists.1 (hsome w hw)
    obtain ⟨h1, h2⟩ := contStep_spec hν'
    have hX : X w = clData E (1 / 𝔪) Y (Z + Real.sqrt v • w, s') ν' := by
      simp only [X, first_next, hν', Option.getD_some]
    rw [hX]
    refine ⟨(first_root hγ hY0 h1).1, fun x => ?_⟩
    have e1 : (clData E (1 / 𝔪) Y (Z + Real.sqrt v • w, s') ν').y x = (ν' x).im / Y := by
      change (ν' x / (Y : ℂ)).im = _
      rw [Complex.div_ofReal_im]
    have e2 : d.y x = (ν x).im / Y := by
      change (ν x / (Y : ℂ)).im = _
      rw [Complex.div_ofReal_im]
    have h3 : |(ν' x).im - (ν x).im| ≤ ρ := by
      rw [← Complex.sub_im]
      exact (Complex.abs_im_le_norm _).trans (h2 x)
    have h4 : |(ν' x).im / Y - (ν x).im / Y| ≤ 1 / 4 := by
      rw [← sub_div, abs_div, abs_of_pos hY0]
      exact (div_le_div_of_nonneg_right h3 hY0.le).trans hρY
    have h5 := hy x
    rw [e2] at h5
    rw [e1]
    rw [abs_le] at h4
    constructor <;> linarith [h4.1, h4.2, h5.1, h5.2]
  refine ⟨hgood, ?_⟩
  have : IsProbabilityMeasure (stdGauss (Site l)) := by unfold stdGauss; infer_instance
  have hβ : 0 < Y ^ 2 * remVar (1 / 𝔪) s' :=
    mul_pos (pow_pos hY0 2) (mul_pos hγ (Real.exp_pos _))
  obtain ⟨M, hM0, hM⟩ := pathFirst_bdd l kk (Y ^ 2 * remVar (1 / 𝔪) s') (B + 1) hβ (by linarith)
  have hFrm : MeasurableSet Fr := by
    have : Fr = ⋂ y, {w : Site l → ℝ | |w y| ≤ v ^ (-(1 / 12) : ℝ)} := by
      ext w
      simp [Fr, gaussFreezeSet]
    rw [this]
    exact MeasurableSet.iInter fun y =>
      measurableSet_le (continuous_abs.measurable.comp (measurable_pi_apply y)) measurable_const
  have hdat := pathFirst_next_ok (l := l) E (1 / 𝔪) Y ρ s' v (Ω := Site l → ℝ) (Z := fun _ => Z)
    (ν := fun _ => ν) (w := id) measurable_const measurable_const measurable_id
  -- a nonnegative quantity that is bounded on the set of small draws
  have key : ∀ (Φ : RespData l → ℝ) (D : ℝ), (∀ w ∈ Fr, 0 ≤ Φ (X w) ∧ Φ (X w) ≤ M) → 0 ≤ Φ d →
      Measurable (fun w => Φ (X w)) →
      |∫ w, Fr.indicator (fun w => Φ (X w) - Φ d) w ∂stdGauss (Site l) - (s' - s) * D| ≤
        (s' - s) * ((l : ℝ) ^ 2) ^ (-(1 : ℝ)) →
      ∫ w, Fr.indicator (fun w => Φ (X w)) w ∂stdGauss (Site l) ≤
        Φ d + (s' - s) * (D + ((l : ℝ) ^ 2) ^ (-(1 : ℝ))) := by
    intro Φ D hb h0 hmeas hint
    have hi1 : Integrable (Fr.indicator fun w => Φ (X w)) (stdGauss (Site l)) := by
      refine Integrable.of_bound (hmeas.indicator hFrm).aestronglyMeasurable M
        (ae_of_all _ fun w => ?_)
      by_cases hw : w ∈ Fr
      · rw [Set.indicator_of_mem hw, Real.norm_eq_abs, abs_of_nonneg (hb w hw).1]
        exact (hb w hw).2
      · rw [Set.indicator_of_notMem hw, norm_zero]
        exact hM0
    have hi2 : Integrable (Fr.indicator fun _ => Φ d) (stdGauss (Site l)) :=
      (integrable_const _).indicator hFrm
    have e : ∫ w, Fr.indicator (fun w => Φ (X w) - Φ d) w ∂stdGauss (Site l) =
        ∫ w, Fr.indicator (fun w => Φ (X w)) w ∂stdGauss (Site l) -
          ∫ w, Fr.indicator (fun _ => Φ d) w ∂stdGauss (Site l) := by
      rw [← integral_sub hi1 hi2]
      congr 1
      funext w
      by_cases hw : w ∈ Fr <;> simp [hw]
    have h3 : ∫ w, Fr.indicator (fun _ => Φ d) w ∂stdGauss (Site l) ≤ Φ d := by
      calc _ ≤ ∫ _w, Φ d ∂stdGauss (Site l) := by
            refine integral_mono hi2 (integrable_const _) fun w => ?_
            exact Set.indicator_le_self' (fun _ _ => h0) w
        _ = Φ d := by simp
    rw [e] at hint
    have := (abs_le.1 hint).2
    linarith
  have hSe := pathFirst_entry hB0 hS
  have hPe := pathFirst_proj_entry hP
  refine key (fun D => srcH D q) _ (fun w hw => ?_) (pathFirst_H_nonneg _ _)
    (pathFirst_H_meas hdat measurable_const measurable_const) hH
  obtain ⟨h1, h2⟩ := hgood w hw
  exact ⟨pathFirst_H_nonneg _ _, hM (X w) q h1 rfl h2 hSe hPe⟩

/-- The states of a run follow the one-step map as long as the root continues. -/
private theorem pathFirst_succ {l n : ℕ} [NeZero l] {Ωs : Fin (n + 1) → Type} (E 𝔪 ρ : ℝ) (m : ℂ)
    (g : GridNodes n) {i : ℕ} (hi : i < n) (ω : GridSpace (Site l) n Ωs)
    (h : (rootPath E (1 / 𝔪) ρ m g ω i).isSome = true) :
    tsDk E 𝔪 ρ m g ω (i + 1) = first_next E (1 / 𝔪) m.im ρ (gridTime g (i + 1))
      (remVar (1 / 𝔪) (gridTime g i) - remVar (1 / 𝔪) (gridTime g (i + 1)))
      (gridX g (1 / 𝔪) i ω) ((rootPath E (1 / 𝔪) ρ m g ω i).getD 0) (ω.2.1 ⟨i, hi⟩) := by
  let _ : ∀ k, MeasurableSpace (Ωs k) := fun _ => ⊤
  obtain ⟨ν, hν⟩ := Option.isSome_iff_exists.1 h
  have hv : g.stepVarN (1 / 𝔪) i =
      remVar (1 / 𝔪) (gridTime g i) - remVar (1 / 𝔪) (gridTime g (i + 1)) := by
    have h1 : gridTime g (i + 1) = g.time (⟨i, hi⟩ : Fin n).succ := by
      simp only [gridTime]
      congr 1
      ext
      simp [Nat.succ_le_of_lt hi]
    rw [GridNodes.stepVarN, dite_eq_left hi, GridNodes.stepVar, tsEvent_time_eq g hi, h1]
  have hX : gridX g (1 / 𝔪) (i + 1) ω = gridX g (1 / 𝔪) i ω +
      Real.sqrt (remVar (1 / 𝔪) (gridTime g i) - remVar (1 / 𝔪) (gridTime g (i + 1))) •
        ω.2.1 ⟨i, hi⟩ := by
    have h1 := gridX_succ_sub g (1 / 𝔪) i hi ω
    rw [hv] at h1
    funext y
    have h2 := congrFun h1 y
    simp only [Pi.sub_apply, drawAt, dite_eq_left hi] at h2
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith
  have hr : rootPath E (1 / 𝔪) ρ m g ω (i + 1) =
      contStep E (1 / 𝔪) ρ (gridX g (1 / 𝔪) (i + 1) ω, gridTime g (i + 1)) ν := by
    rw [rootPath, hν, Option.bind_some]
  rw [tsDk, first_next, hr, hν, Option.getD_some, hX]

/-- A state that the first proposal steps from: the root continues, `1/2 ≤ y ≤ 3/2`,
`‖(1 − Q)⁻¹‖ ≤ C₁`, `J₀ ≤ J_s`, `‖𝒱‖ ≤ v_s` and `J₀/K + ‖𝒱‖² + kk/K ≤ 1`. -/
def pathFirst_Node {n : ℕ} {Ωs : Fin (n + 1) → Type} (E 𝔪 ρ C₁ Js vs : ℝ) (kk : ℕ) (m : ℂ)
    (g : GridNodes n) (i : ℕ) (ω : GridSpace (Site l) n Ωs) : Prop :=
  first_Node E 𝔪 ρ C₁ m g i ω ∧ (tsDk E 𝔪 ρ m g ω i).J 0 ≤ Js ∧
    opNorm (tsDk E 𝔪 ρ m g ω i).Vc ≤ vs ∧
    (tsDk E 𝔪 ρ m g ω i).J 0 / (tsDk E 𝔪 ρ m g ω i).m + opNorm (tsDk E 𝔪 ρ m g ω i).Vc ^ 2 +
      kk / (tsDk E 𝔪 ρ m g ω i).m ≤ 1

/-- The node conditions at `i` form an event of the past at `i`. -/
private theorem pathFirst_Node_meas {n : ℕ} {Ωs : Fin (n + 1) → Type}
    [∀ k, MeasurableSpace (Ωs k)] (E 𝔪 ρ C₁ Js vs : ℝ) (kk : ℕ) (m : ℂ) (g : GridNodes n) (i : ℕ) :
    MeasurableSet[gridPast i]
      {ω : GridSpace (Site l) n Ωs | pathFirst_Node E 𝔪 ρ C₁ Js vs kk m g i ω} := by
  let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast i
  have : SecondCountableTopology (Matrix (Site l) (Site l) ℂ) :=
    inferInstanceAs (SecondCountableTopology (Site l → Site l → ℂ))
  have h := tsEvent_dk_ok (l := l) (Ωs := Ωs) E 𝔪 ρ m g (le_refl i)
  have hQ1 : Measurable fun ω => (1 - analyticQ (tsDk E 𝔪 ρ m g ω i).G (tsDk E 𝔪 ρ m g ω i).β :
      Matrix (Site l) (Site l) ℂ) := measurable_const.sub (tsEvent_Q h)
  have hJ := tsEvent_J h 0
  have hV : Measurable fun ω => opNorm (tsDk E 𝔪 ρ m g ω i).Vc :=
    tsEvent_opNorm_meas.comp (tsEvent_Vc h)
  have hm : Measurable fun ω : GridSpace (Site l) n Ωs => (tsDk E 𝔪 ρ m g ω i).m :=
    measurable_const (a := 1 / ((1 / 𝔪) * m.im))
  have e : {ω : GridSpace (Site l) n Ωs | pathFirst_Node E 𝔪 ρ C₁ Js vs kk m g i ω} =
      ({ω | (rootPath E (1 / 𝔪) ρ m g ω i).isSome = true} ∩
        ((⋂ x, ({ω | 1 / 2 ≤ (tsDk E 𝔪 ρ m g ω i).y x} ∩ {ω | (tsDk E 𝔪 ρ m g ω i).y x ≤ 3 / 2})) ∩
        ({ω | IsUnit (1 - analyticQ (tsDk E 𝔪 ρ m g ω i).G (tsDk E 𝔪 ρ m g ω i).β).det} ∩
        {ω | OpNormLe (1 - analyticQ (tsDk E 𝔪 ρ m g ω i).G (tsDk E 𝔪 ρ m g ω i).β)⁻¹ C₁}))) ∩
      ({ω | (tsDk E 𝔪 ρ m g ω i).J 0 ≤ Js} ∩ ({ω | opNorm (tsDk E 𝔪 ρ m g ω i).Vc ≤ vs} ∩
        {ω | (tsDk E 𝔪 ρ m g ω i).J 0 / (tsDk E 𝔪 ρ m g ω i).m +
          opNorm (tsDk E 𝔪 ρ m g ω i).Vc ^ 2 + kk / (tsDk E 𝔪 ρ m g ω i).m ≤ 1})) := by
    ext ω
    simp only [pathFirst_Node, first_Node, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
  rw [e]
  refine ((tsEvent_node_data (l := l) (Ωs := Ωs) E (1 / 𝔪) ρ m g i).2.2.inter
    ((MeasurableSet.iInter fun x => (measurableSet_le measurable_const (tsEvent_y h x)).inter
      (measurableSet_le (tsEvent_y h x) measurable_const)).inter (MeasurableSet.inter ?_ ?_))).inter
    ((measurableSet_le hJ measurable_const).inter ((measurableSet_le hV measurable_const).inter
      (measurableSet_le (((hJ.div hm).add (hV.pow_const 2)).add (hm.const_div _))
        measurable_const)))
  · simp only [isUnit_iff_ne_zero]
    exact (measurableSet_singleton (0 : ℂ)).compl.preimage
      (continuous_id.matrix_det.measurable.comp hQ1)
  · exact (tsEvent_opNormLe_closed C₁).measurableSet.preimage (tsEvent_meas_inv hQ1)

/-- The second line of (16.7) [pa:ito] for one step of the grid, given the past, on an event of the
past where the state is good and with the draw restricted to its typical size. -/
private theorem pathFirst_cond (hstep : StepHStmt) (C₁ B₀ aρ : ℝ) (hC₁ : 1 ≤ C₁)
    (hB₀ : 31 ≤ B₀) (haρ : 19 ≤ aρ) :
    ∃ Ag 𝔪₀ : ℝ, ∀ 𝔪 : ℝ, 𝔪₀ ≤ 𝔪 → ∀ (l : ℕ) [NeZero l], 𝔪 ^ 32 ≤ (l : ℝ) →
    (l : ℝ) ≤ 𝔪 ^ (B₀ + 1) → ∀ (E : ℝ) (m : ℂ), |E| ≤ 4 → 1 / C₁ ≤ m.im →
    m.im ≤ C₁ * Real.log 𝔪 → ∀ (n : ℕ) (Ωs : Fin (n + 1) → Type)
      [∀ k, MeasurableSpace (Ωs k)] (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)]
      (g : GridNodes n), g.MeshCond ((l : ℝ) ^ 2) Ag → ∀ i : ℕ, i < n →
    gridTime g (i + 1) ≤ 60 * Real.log 𝔪 →
    ∀ (kk : ℕ) (G : Set (GridSpace (Site l) n Ωs)) (q : GridSpace (Site l) n Ωs → Src l kk)
      (B Js vs : ℝ), 1 ≤ kk → (kk : ℝ) ≤ 𝔪 → 0 ≤ B → B ≤ 𝔪 → MeasurableSet[gridPast i] G →
      Measurable[gridPast i] q →
    let ρ := ((l : ℝ) ^ 2) ^ (-aρ)
    let V1 := ((l : ℝ) ^ 2) ^ (-(1 : ℝ))
    let h := gridTime g (i + 1) - gridTime g i
    let A : Set (GridSpace (Site l) n Ωs) :=
      G ∩ {ω | ∀ y, |drawAt ω i y| ≤ g.stepVarN (1 / 𝔪) i ^ (-(1 / 12 : ℝ))}
    (∀ ω ∈ G, pathFirst_Node E 𝔪 ρ C₁ Js vs kk m g i ω ∧ IsOrthProj (q ω).2 ∧
      (q ω).1 * (q ω).2 = (q ω).1 ∧
      ∀ v : Fin kk → ℝ, ∑ x, ((q ω).1 *ᵥ v) x ^ 2 ≤ B * ∑ j, v j ^ 2) →
    Integrable (A.indicator fun ω => srcH (tsDk E 𝔪 ρ m g ω (i + 1)) (q ω)) (gridMeasure P) ∧
      (gridMeasure P)[A.indicator fun ω => srcH (tsDk E 𝔪 ρ m g ω (i + 1)) (q ω) | gridPast i]
        ≤ᵐ[gridMeasure P] G.indicator fun ω => srcH (tsDk E 𝔪 ρ m g ω i) (q ω) +
          h * (driftH (tsDk E 𝔪 ρ m g ω i) (q ω) + V1) := by
  obtain ⟨Ag, 𝔪₁, hstep⟩ := pathFirst_step hstep C₁ B₀ aρ hC₁ hB₀ haρ
  refine ⟨Ag, max 𝔪₁ 1, ?_⟩
  intro 𝔪 h𝔪 l _ hl hlB E m hE hY hYu n Ωs _ P _ g hmesh i hi hs' kk G q B Js vs hk hk𝔪 hB0 hB hG hq
    ρ V1 h A hgood
  have h𝔪0 : 0 < 𝔪 := by linarith [(le_max_right _ _).trans h𝔪]
  have hγ : 0 < 1 / 𝔪 := by positivity
  have hYi : 0 < 1 / C₁ := by positivity
  have hY0 : 0 < m.im := by linarith
  obtain ⟨hlt, hle⟩ := first_mesh g hi
  obtain ⟨v, hv⟩ : ∃ v, v = remVar (1 / 𝔪) (gridTime g i) - remVar (1 / 𝔪) (gridTime g (i + 1)) :=
    ⟨_, rfl⟩
  have hvN : g.stepVarN (1 / 𝔪) i = v := by
    have h1 : gridTime g (i + 1) = g.time (⟨i, hi⟩ : Fin n).succ := by
      simp only [gridTime]
      congr 1
      ext
      simp [Nat.succ_le_of_lt hi]
    rw [hv, GridNodes.stepVarN, dite_eq_left hi, GridNodes.stepVar, tsEvent_time_eq g hi, h1]
  obtain ⟨Fr, hFr⟩ : ∃ Fr : Set (Site l → ℝ), Fr = gaussFreezeSet (v ^ (-(1 / 12) : ℝ)) := ⟨_, rfl⟩
  have hFrm : MeasurableSet Fr := by
    have : Fr = ⋂ y, {w : Site l → ℝ | |w y| ≤ v ^ (-(1 / 12) : ℝ)} := by
      ext w
      simp [hFr, gaussFreezeSet]
    rw [this]
    exact MeasurableSet.iInter fun y =>
      measurableSet_le (continuous_abs.measurable.comp (measurable_pi_apply y)) measurable_const
  -- the deterministic step at every history of `G`
  have hdet : ∀ ω ∈ G, _ := fun ω hω => hstep 𝔪 ((le_max_left _ _).trans h𝔪) l hl hlB E m.im hE
    hY hYu
    (gridX g (1 / 𝔪) i ω) (gridTime g i) (gridTime g (i + 1))
    ((rootPath E (1 / 𝔪) ρ m g ω i).getD 0) (tsEvent_time_nonneg g i) hlt hs' (hle.trans hmesh)
    (tsEventMeas_root E (1 / 𝔪) ρ m g ω i (hgood ω hω).1.1.1) (hgood ω hω).1.1.2.1
    (hgood ω hω).1.1.2.2.1 (hgood ω hω).1.1.2.2.2 kk (q ω) B hk hk𝔪 hB0 hB (hgood ω hω).2.1
    (hgood ω hω).2.2.1 (hgood ω hω).2.2.2 (hgood ω hω).1.2.2.2
  rw [← hv, ← hFr] at hdet
  have hβ : 0 < m.im ^ 2 * remVar (1 / 𝔪) (gridTime g (i + 1)) :=
    mul_pos (pow_pos hY0 2) (mul_pos hγ (Real.exp_pos _))
  obtain ⟨M, hM0, hM⟩ := pathFirst_bdd l kk (m.im ^ 2 * remVar (1 / 𝔪) (gridTime g (i + 1))) (B + 1)
    hβ (by linarith)
  have hμ : IsProbabilityMeasure (gridMeasure (ι := Site l) P) := by
    have : IsProbabilityMeasure (stdGauss (Site l)) := by unfold stdGauss; infer_instance
    unfold gridMeasure; infer_instance
  -- the data of the past
  obtain ⟨hZ, hν, -⟩ := tsEvent_node_data (l := l) (Ωs := Ωs) E (1 / 𝔪) ρ m g i
  let β := (Site l → ℝ) × (Site l → ℂ) × Src l kk × ℝ
  let W : GridSpace (Site l) n Ωs → β := fun ω =>
    (gridX g (1 / 𝔪) i ω, (rootPath E (1 / 𝔪) ρ m g ω i).getD 0, q ω, G.indicator (fun _ => 1) ω)
  have hW : Measurable[gridPast i] W :=
    hZ.prodMk (hν.prodMk (hq.prodMk (measurable_const.indicator hG)))
  let X : β → (Site l → ℝ) → RespData l := fun z w =>
    first_next E (1 / 𝔪) m.im ρ (gridTime g (i + 1)) v z.1 z.2.1 w
  have hXd : TsEvent_DatOK (fun p : β × (Site l → ℝ) => X p.1 p.2) (1 / (1 / 𝔪 * m.im))
      (m.im ^ 2 * remVar (1 / 𝔪) (gridTime g (i + 1))) :=
    pathFirst_next_ok (l := l) E (1 / 𝔪) m.im ρ (gridTime g (i + 1)) v
      (Z := fun p : β × (Site l → ℝ) => p.1.1) (ν := fun p => p.1.2.1) (w := fun p => p.2)
      (measurable_fst.comp measurable_fst)
      (measurable_fst.comp (measurable_snd.comp measurable_fst))
      measurable_snd
  have hqm : Measurable fun p : β × (Site l → ℝ) => p.1.2.2.1 :=
    measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_fst))
  have hXA : ∀ ω ∈ G, tsDk E 𝔪 ρ m g ω (i + 1) = X (W ω) (ω.2.1 ⟨i, hi⟩) := fun ω hω => by
    rw [pathFirst_succ E 𝔪 ρ m g hi ω (hgood ω hω).1.1.1, ← hv]
  have hA : ∀ ω, ω ∈ A ↔ ω ∈ G ∧ ω.2.1 ⟨i, hi⟩ ∈ Fr := fun ω => by
    have e : (-(1 / 12) : ℝ) = -(1 / 12 : ℝ) := rfl
    simp only [A, Set.mem_inter_iff, Set.mem_ofPred_eq, hFr, gaussFreezeSet, hvN, drawAt,
      dite_eq_left hi]
  -- one nonnegative quantity
  have key : ∀ (Φ : RespData l → Src l kk → ℝ) (D : RespData l → Src l kk → ℝ),
      Measurable (fun p : β × (Site l → ℝ) => Φ (X p.1 p.2) p.1.2.2.1) →
      (∀ ω ∈ G, ∀ w ∈ Fr, 0 ≤ Φ (X (W ω) w) (q ω) ∧ Φ (X (W ω) w) (q ω) ≤ M) →
      (∀ ω ∈ G, ∫ w, Fr.indicator (fun w => Φ (X (W ω) w) (q ω)) w ∂stdGauss (Site l) ≤
        Φ (tsDk E 𝔪 ρ m g ω i) (q ω) + h * (D (tsDk E 𝔪 ρ m g ω i) (q ω) + V1)) →
      Integrable (A.indicator fun ω => Φ (tsDk E 𝔪 ρ m g ω (i + 1)) (q ω)) (gridMeasure P) ∧
        (gridMeasure P)[A.indicator fun ω => Φ (tsDk E 𝔪 ρ m g ω (i + 1)) (q ω) | gridPast i]
          ≤ᵐ[gridMeasure P] G.indicator fun ω => Φ (tsDk E 𝔪 ρ m g ω i) (q ω) +
            h * (D (tsDk E 𝔪 ρ m g ω i) (q ω) + V1) := by
    intro Φ D hmeas hb hint
    let f : β → (Site l → ℝ) → ℝ := fun z w =>
      z.2.2.2 * Fr.indicator (fun w => Φ (X z w) z.2.2.1) w
    have hf : Measurable (Function.uncurry f) := by
      have h1 : Measurable fun p : β × (Site l → ℝ) => p.1.2.2.2 :=
        measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_fst))
      have h2 := h1.mul (hmeas.indicator (measurable_snd hFrm))
      exact h2
    have e : (A.indicator fun ω => Φ (tsDk E 𝔪 ρ m g ω (i + 1)) (q ω)) =
        fun ω => f (W ω) (ω.2.1 ⟨i, hi⟩) := by
      funext ω
      by_cases h1 : ω ∈ G
      · by_cases h2 : ω.2.1 ⟨i, hi⟩ ∈ Fr
        · rw [Set.indicator_of_mem ((hA ω).2 ⟨h1, h2⟩), hXA ω h1]
          simp [f, W, h1, h2]
        · rw [Set.indicator_of_notMem fun h3 => h2 ((hA ω).1 h3).2]
          simp [f, h2]
      · rw [Set.indicator_of_notMem fun h3 => h1 ((hA ω).1 h3).1]
        simp [f, W, h1]
    have hWm : Measurable W := hW.mono (gridPast_le i) le_rfl
    have hdraw : Measurable fun ω : GridSpace (Site l) n Ωs => ω.2.1 ⟨i, hi⟩ :=
      (measurable_pi_apply (⟨i, hi⟩ : Fin n)).comp (measurable_fst.comp measurable_snd)
    have hbd : Integrable (fun ω => f (W ω) (ω.2.1 ⟨i, hi⟩)) (gridMeasure P) := by
      refine Integrable.of_bound (hf.comp (hWm.prodMk hdraw)).aestronglyMeasurable M
        (ae_of_all _ fun ω => ?_)
      by_cases h1 : ω ∈ G
      · by_cases h2 : ω.2.1 ⟨i, hi⟩ ∈ Fr
        · obtain ⟨h3, h4⟩ := hb ω h1 _ h2
          have h5 : f (W ω) (ω.2.1 ⟨i, hi⟩) = Φ (X (W ω) (ω.2.1 ⟨i, hi⟩)) (q ω) := by
            simp [f, W, h1, h2]
          rw [h5, Real.norm_eq_abs, abs_of_nonneg h3]
          exact h4
        · have h5 : f (W ω) (ω.2.1 ⟨i, hi⟩) = 0 := by simp [f, h2]
          rw [h5, norm_zero]
          exact hM0
      · have h5 : f (W ω) (ω.2.1 ⟨i, hi⟩) = 0 := by simp [f, W, h1]
        rw [h5, norm_zero]
        exact hM0
    rw [e]
    refine ⟨hbd, ?_⟩
    have h1 := grid_freeze (ι := Site l) P ⟨i, hi⟩ W hW f hf hbd
    filter_upwards [h1] with ω hω
    rw [hω]
    by_cases h1 : ω ∈ G
    · rw [Set.indicator_of_mem h1]
      have h2 : (fun w => f (W ω) w) = fun w => Fr.indicator (fun w => Φ (X (W ω) w) (q ω)) w := by
        funext w
        simp [f, W, h1]
      rw [h2]
      exact hint ω h1
    · rw [Set.indicator_of_notMem h1]
      have h2 : (fun w => f (W ω) w) = fun _ => 0 := by
        funext w
        simp [f, W, h1]
      rw [h2, integral_zero]
  have hSe : ∀ ω ∈ G, _ := fun ω hω => pathFirst_entry hB0 (hgood ω hω).2.2.2
  have hPe : ∀ ω ∈ G, _ := fun ω hω => pathFirst_proj_entry (hgood ω hω).2.1
  refine key (fun d q => srcH d q) (fun d q => driftH d q)
    (pathFirst_H_meas hXd (measurable_fst.comp hqm) (measurable_snd.comp hqm))
    (fun ω hω w hw => ?_) (fun ω hω => (hdet ω hω).2)
  obtain ⟨h1, h2⟩ := (hdet ω hω).1 w hw
  exact ⟨pathFirst_H_nonneg _ _, hM _ (q ω) h1 rfl h2 (hSe ω hω) (hPe ω hω)⟩

end Step

/-! ### The run from time zero -/

section Run

/-- The run on the window `[0, s_{k₀}]` with the source `S` fixed and deletions at the barriers
`1/2, 2`: `F ≤ 4μB²J_s` on the good histories by the column comparison, and the mean number of
deletions at the last node, given the past at time zero, from the second line of (16.7)
[pa:ito]. -/
private theorem pathFirst_run (hstep : StepHStmt) (C₁ B₀ aρ : ℝ) (hC₁ : 1 ≤ C₁) (hB₀ : 31 ≤ B₀)
    (haρ : 19 ≤ aρ) : ∃ C Ag 𝔪₀ : ℝ, 0 < C ∧ ∀ 𝔪 : ℝ, 𝔪₀ ≤ 𝔪 → ∀ (l : ℕ) [NeZero l],
    𝔪 ^ 32 ≤ (l : ℝ) → (l : ℝ) ≤ 𝔪 ^ (B₀ + 1) → ∀ (E : ℝ) (m : ℂ), |E| ≤ 4 → 1 / C₁ ≤ m.im →
    m.im ≤ C₁ * Real.log 𝔪 → FreeRoot l E (1 / 𝔪) m →
    ∀ (n : ℕ) (Ωs : Fin (n + 1) → Type)
      [∀ k, MeasurableSpace (Ωs k)] (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)]
      (g : GridNodes n), g.MeshCond ((l : ℝ) ^ 2) Ag → ∀ k₀ : ℕ, k₀ ≤ n →
    gridTime g k₀ ≤ 60 * Real.log 𝔪 →
    ∀ (kk : ℕ) (p : Fin kk → Site l) (q₀ : GridSpace (Site l) n Ωs → Src l kk) (B Js vs : ℝ),
      1 ≤ kk → (kk : ℝ) ≤ 𝔪 → 0 ≤ B → B ≤ 𝔪 → 0 ≤ Js → 0 ≤ vs → Measurable[gridPast 0] q₀ →
    let ρ := ((l : ℝ) ^ 2) ^ (-aρ)
    let V1 := ((l : ℝ) ^ 2) ^ (-(1 : ℝ))
    let dk := fun (i : ℕ) (ω : GridSpace (Site l) n Ωs) => tsDk E 𝔪 ρ m g ω i
    let Fs := 4 * (kk * m.im / 𝔪) * B ^ 2 * Js
    (∀ ω, (∀ x, (∀ i, p i ≠ x) → ∀ j, (q₀ ω).1 x j = 0) ∧ IsOrthProj (q₀ ω).2 ∧
      (q₀ ω).1 * (q₀ ω).2 = (q₀ ω).1 ∧
      srcGram (clData E (1 / 𝔪) m.im (0, 0) (fun _ => m)) (q₀ ω).1 = (q₀ ω).2 ∧
      ∀ v : Fin kk → ℝ, ∑ x, ((q₀ ω).1 *ᵥ v) x ^ 2 ≤ B * ∑ j, v j ^ 2) →
    ∃ (Gd : Set (GridSpace (Site l) n Ωs))
      (Pf : GridSpace (Site l) n Ωs → Matrix (Fin kk) (Fin kk) ℝ), Measurable[gridPast k₀] Pf ∧
      (∀ ω, (∀ j ≤ k₀, pathFirst_Node E 𝔪 ρ C₁ Js vs kk m g j ω) →
        (∀ r < k₀, ∀ y, |drawAt ω r y| ≤ g.stepVarN (1 / 𝔪) r ^ (-(1 / 12 : ℝ))) → ω ∈ Gd) ∧
      (∀ ω ∈ Gd, RootState (dk k₀ ω) ∧ first_Inv (dk k₀ ω) (q₀ ω).1 (q₀ ω).2 (Pf ω) ∧
        srcF (dk k₀ ω) ((q₀ ω).1 * Pf ω) ≤ Fs) ∧
      Integrable (Gd.indicator fun ω => 1 / 4 * ((q₀ ω).2.trace - (Pf ω).trace))
        (gridMeasure P) ∧
      ∀ T : Set (GridSpace (Site l) n Ωs), MeasurableSet[gridPast 0] T →
        ∫ ω in T, Gd.indicator (fun ω => 1 / 4 * ((q₀ ω).2.trace - (Pf ω).trace)) ω
            ∂gridMeasure P ≤
          gridTime g k₀ * (C * kk * (Fs + vs) + V1) * (gridMeasure P).real T := by
  obtain ⟨Ag, 𝔪₁, hcond⟩ := pathFirst_cond hstep C₁ B₀ aρ hC₁ hB₀ haρ
  obtain ⟨C, hC, hrate⟩ := src_drift C₁ hC₁
  refine ⟨C, Ag, max 𝔪₁ 1, hC, ?_⟩
  intro 𝔪 h𝔪 l _ hl hlB E m hE hY hYu hm n Ωs _ P _ g hmesh k₀ hk₀ hs60 kk p q₀ B Js vs hk hk𝔪 hB0
    hB hJs hvs hq₀ ρ V1 dk Fs hsrc
  have h𝔪0 : 0 < 𝔪 := by linarith [(le_max_right _ _).trans h𝔪]
  have hγ : 0 < 1 / 𝔪 := by positivity
  have hYi : 0 < 1 / C₁ := by positivity
  have hY0 : 0 < m.im := by linarith
  have hk0 : (0 : ℝ) < kk := by exact_mod_cast hk
  have hρ0 : 0 ≤ ρ := Real.rpow_nonneg (by positivity) _
  have hV1 : 0 ≤ V1 := Real.rpow_nonneg (by positivity) _
  have hFs : 0 ≤ Fs := by positivity
  have hμ : IsProbabilityMeasure (gridMeasure (ι := Site l) P) := by
    have : IsProbabilityMeasure (stdGauss (Site l)) := by unfold stdGauss; infer_instance
    unfold gridMeasure; infer_instance
  obtain ⟨Dr, hDr⟩ : ∃ Dr : ℕ → Set (GridSpace (Site l) n Ωs), Dr = fun i =>
      {ω | ∀ y, |drawAt ω i y| ≤ g.stepVarN (1 / 𝔪) i ^ (-(1 / 12 : ℝ))} := ⟨_, rfl⟩
  obtain ⟨Nd, hNd⟩ : ∃ Nd : ℕ → Set (GridSpace (Site l) n Ωs), Nd = fun i =>
      {ω | pathFirst_Node E 𝔪 ρ C₁ Js vs kk m g i ω} := ⟨_, rfl⟩
  -- step lengths, cut off at `k₀`
  obtain ⟨h, hh⟩ : ∃ h : ℕ → ℝ, h = fun i => if i < k₀ then gridTime g (i + 1) - gridTime g i
    else 0 := ⟨_, rfl⟩
  have hh1 : ∀ i < k₀, h i = gridTime g (i + 1) - gridTime g i := fun i hi => by
    rw [hh]; simp [hi]
  have hh0 : ∀ i, 0 ≤ h i := fun i => by
    rw [hh]
    simp only
    split_ifs
    · linarith [tsEvent_time_mono g (Nat.le_succ i)]
    · exact le_rfl
  have ht0 : gridTime g 0 = 0 := by
    obtain ⟨ω⟩ : Nonempty (GridSpace (Site l) n Ωs) :=
      nonempty_of_isProbabilityMeasure (gridMeasure (ι := Site l) P)
    exact (lateSteps_node0 g 1 ω).2
  have hsum : ∑ i ∈ Finset.range k₀, h i = gridTime g k₀ := by
    rw [Finset.sum_congr rfl fun i hi => hh1 i (Finset.mem_range.1 hi), Finset.sum_range_sub, ht0,
      sub_zero]
  -- the good histories
  obtain ⟨G, hG⟩ : ∃ G : ℕ → Set (GridSpace (Site l) n Ωs), G = fun i =>
      {ω | i ≤ k₀ ∧ ∀ j ≤ i, ω ∈ Nd j ∧ ∀ r < j, ω ∈ Dr r} := ⟨_, rfl⟩
  have hGN : ∀ i, ∀ ω ∈ G i, pathFirst_Node E 𝔪 ρ C₁ Js vs kk m g i ω := fun i ω hω => by
    rw [hG] at hω
    have := (hω.2 i le_rfl).1
    rwa [hNd] at this
  have hGs : ∀ i, ∀ ω ∈ G (i + 1), ω ∈ G i ∧ ω ∈ Dr i := fun i ω hω => by
    rw [hG] at hω ⊢
    exact ⟨⟨(Nat.le_succ i).trans hω.1, fun j hj => hω.2 j (hj.trans (Nat.le_succ i))⟩,
      (hω.2 (i + 1) le_rfl).2 i (Nat.lt_succ_self i)⟩
  have hok : ∀ i j : ℕ, i ≤ j → @TsEvent_DatOK l _ (GridSpace (Site l) n Ωs) (gridPast j)
      (fun ω => dk i ω) (1 / ((1 / 𝔪) * m.im)) (m.im ^ 2 * remVar (1 / 𝔪) (gridTime g i)) :=
    fun i j hij => tsEvent_dk_ok E 𝔪 ρ m g hij
  have hDrm : ∀ i j : ℕ, i < j → MeasurableSet[gridPast j] (Dr i) := fun i j hij => by
    let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast j
    have : Dr i = ⋂ y, {ω | |drawAt ω i y| ≤ g.stepVarN (1 / 𝔪) i ^ (-(1 / 12 : ℝ))} := by
      ext ω
      simp [hDr]
    rw [this]
    exact MeasurableSet.iInter fun y =>
      measurableSet_le (continuous_abs.measurable.comp (tsEventMeas_draw hij y)) measurable_const
  have hNdm : ∀ i, MeasurableSet[gridPast i] (Nd i) := fun i => by
    rw [hNd]
    exact pathFirst_Node_meas E 𝔪 ρ C₁ Js vs kk m g i
  have hGm : ∀ i, MeasurableSet[gridPast i] (G i) := fun i => by
    let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast i
    have e : G i = {ω | i ≤ k₀} ∩ ⋂ j ∈ Finset.range (i + 1), (Nd j ∩
        ⋂ r ∈ Finset.range j, Dr r) := by
      ext ω
      simp only [hG, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter,
        Finset.mem_range, Nat.lt_succ_iff]
    rw [e]
    refine (MeasurableSet.const _).inter (Finset.measurableSet_biInter _ fun j hj => ?_)
    have hji : j ≤ i := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    exact (gridPast_mono hji _ (hNdm j)).inter (Finset.measurableSet_biInter _ fun r hr =>
      hDrm r i (lt_of_lt_of_le (Finset.mem_range.1 hr) hji))
  -- positive solutions
  have hroot : ∀ i, ∀ ω ∈ G i, RootState (dk i ω) ∧ SrcRoot (dk i ω) := fun i ω hω =>
    first_root hγ hY0 (tsEventMeas_root E (1 / 𝔪) ρ m g ω i (hGN i ω hω).1.1)
  -- the projections
  obtain ⟨Q, hQ⟩ : ∃ Q : ℕ → GridSpace (Site l) n Ωs → Matrix (Fin kk) (Fin kk) ℝ,
      Q = fun i ω => srcRun (1 / 2) 2 (fun j => dk j ω) (q₀ ω) i := ⟨_, rfl⟩
  have hQ0 : ∀ ω, Q 0 ω = (q₀ ω).2 := fun ω => by rw [hQ]; rfl
  have hQs : ∀ i ω, Q (i + 1) ω =
      srcDel (1 / 2) 2 (srcGram (dk (i + 1) ω) ((q₀ ω).1 * Q i ω)) (Q i ω) := fun i ω => by
    rw [hQ]; rfl
  have hq₀m : ∀ i, Measurable[gridPast i] q₀ := fun i =>
    hq₀.mono (gridPast_mono (Nat.zero_le i)) le_rfl
  have hQm : ∀ i, Measurable[gridPast i] (Q i) := by
    intro i
    induction i with
    | zero =>
      have : Q 0 = fun ω => (q₀ ω).2 := funext hQ0
      rw [this]
      exact measurable_snd.comp hq₀
    | succ i ih =>
      let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast (i + 1)
      have : Q (i + 1) = fun ω =>
          srcDel (1 / 2) 2 (srcGram (dk (i + 1) ω) ((q₀ ω).1 * Q i ω)) (Q i ω) := funext (hQs i)
      rw [this]
      have h1 : Measurable (Q i) := ih.mono (gridPast_mono (Nat.le_succ i)) le_rfl
      have h2 := first_gram_meas (hok (i + 1) (i + 1) le_rfl)
        (first_mulR_meas (measurable_fst.comp (hq₀m (i + 1))) h1)
      exact (srcOps_measurable (kk := kk) (1 / 2) 2 0).1.comp (h2.prodMk h1)
  -- the state at node zero
  have hd0 : ∀ ω ∈ G 0, dk 0 ω = clData E (1 / 𝔪) m.im (0, 0) (fun _ => m) := fun ω hω => by
    have h1 := (hGN 0 ω hω).1.1
    obtain ⟨h2, h3⟩ := lateSteps_node0 g (1 / 𝔪) ω
    simp only [dk, tsDk]
    rw [lateSteps_path0 E (1 / 𝔪) ρ hγ hρ0 m hm g ω h1, h2, h3]
  have hinv : ∀ i, ∀ ω ∈ G i, first_Inv (dk i ω) (q₀ ω).1 (q₀ ω).2 (Q i ω) := by
    intro i
    induction i with
    | zero =>
      intro ω hω
      obtain ⟨-, h1, h2, h3, -⟩ := hsrc ω
      rw [hQ0, hd0 ω hω]
      refine ⟨h1, h1.2, fun v => ?_⟩
      rw [h2, h3]
      have h4 : v ⬝ᵥ ((q₀ ω).2 *ᵥ v) = ∑ j, ((q₀ ω).2 *ᵥ v) j ^ 2 := by
        have : ((q₀ ω).2 *ᵥ v) ⬝ᵥ ((q₀ ω).2 *ᵥ v) = v ⬝ᵥ ((q₀ ω).2 *ᵥ v) := by
          rw [dotProduct_mulVec, ← mulVec_transpose, h1.1.eq, mulVec_mulVec, h1.2, dotProduct_comm]
        rw [← this]
        simp only [dotProduct, sq]
      have h5 : 0 ≤ ∑ j, ((q₀ ω).2 *ᵥ v) j ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      rw [h4]
      constructor <;> linarith
    | succ i ih =>
      intro ω hω
      obtain ⟨h1, h2, -⟩ := ih ω (hGs i ω hω).1
      rw [hQs]
      exact (pathFirst_del (hroot (i + 1) ω hω).1 h1 h2).1
  have hSQ : ∀ i, ∀ ω ∈ G i, ∀ v : Fin kk → ℝ,
      ∑ x, (((q₀ ω).1 * Q i ω) *ᵥ v) x ^ 2 ≤ B * ∑ j, v j ^ 2 := fun i ω hω v => by
    rw [← mulVec_mulVec]
    exact ((hsrc ω).2.2.2.2 _).trans
      (mul_le_mul_of_nonneg_left (pathFirst_proj_le (hinv i ω hω).1 v) hB0)
  have hSP : ∀ i, ∀ ω ∈ G i, (q₀ ω).1 * Q i ω * Q i ω = (q₀ ω).1 * Q i ω := fun i ω hω => by
    rw [Matrix.mul_assoc, (hinv i ω hω).1.2]
  have htr : ∀ i, ∀ ω ∈ G i, 0 ≤ (q₀ ω).2.trace - (Q i ω).trace ∧
      (q₀ ω).2.trace - (Q i ω).trace ≤ kk := fun i ω hω => by
    obtain ⟨h1, h2, -⟩ := hinv i ω hω
    rw [← first_rank h1.2, ← first_rank (hsrc ω).2.1.2]
    have h3 : (Q i ω).rank ≤ (q₀ ω).2.rank := by
      conv_lhs => rw [← h2]
      exact rank_mul_le_left _ _
    have h4 : (q₀ ω).2.rank ≤ kk := by simpa using rank_le_width (q₀ ω).2
    have h3' : ((Q i ω).rank : ℝ) ≤ (q₀ ω).2.rank := by exact_mod_cast h3
    have h4' : ((q₀ ω).2.rank : ℝ) ≤ kk := by exact_mod_cast h4
    have h5 : (0 : ℝ) ≤ (Q i ω).rank := Nat.cast_nonneg _
    constructor <;> linarith
  have hdm : ∀ i ω, (kk : ℝ) / (dk i ω).m = kk * m.im / 𝔪 := fun i ω => by
    change (kk : ℝ) / (1 / (1 / 𝔪 * m.im)) = _
    field_simp
  -- the column comparison
  have hF : ∀ i, ∀ ω ∈ G i, srcF (dk i ω) ((q₀ ω).1 * Q i ω) ≤ Fs := fun i ω hω => by
    have h1 := src_column (dk i ω) hk p ((q₀ ω).1 * Q i ω) B hB0 (hroot i ω hω).2
      (fun x => ((hGN i ω hω).1.2.1 x).2.trans (by norm_num))
      (fun x hx j => by
        rw [Matrix.mul_apply]
        exact Finset.sum_eq_zero fun a _ => by rw [(hsrc ω).1 x hx a, zero_mul]) (hSQ i ω hω)
    rw [hdm] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (hGN i ω hω).2.1 (by positivity))
  -- the rate of the Gram deviation
  have hD : ∀ i, ∀ ω ∈ G i, driftH (dk i ω) ((q₀ ω).1 * Q i ω, Q i ω) ≤ C * kk * (Fs + vs) :=
      fun i ω hω => by
    have hN := hGN i ω hω
    have h1 := (hrate l kk (dk i ω) ((q₀ ω).1 * Q i ω, Q i ω) hk (hroot i ω hω).2 hN.1.2.2.1
      hN.1.2.2.2 (hinv i ω hω).1 (hSP i ω hω) fun v => ((hinv i ω hω).2.2 v).2.trans
        (mul_le_mul_of_nonneg_left (pathFirst_proj_le (hinv i ω hω).1 v) (by norm_num))).2
    have hm0 : (dk i ω).m ≠ 0 := (hroot i ω hω).2.1.ne'
    have h2 : C * (dk i ω).m * srcI (dk i ω) ((q₀ ω).1 * Q i ω) =
        C * kk * srcF (dk i ω) ((q₀ ω).1 * Q i ω) := by
      rw [srcI_eq _ _ hm0 hk]
      field_simp
    have h3 := mul_le_mul_of_nonneg_left (hF i ω hω) (by positivity : 0 ≤ C * (kk : ℝ))
    have h4 := mul_le_mul_of_nonneg_left hN.2.2.1 (by positivity : 0 ≤ C * (kk : ℝ))
    have h5 := min_le_left (C * kk * opNorm (dk i ω).Vc)
      (srcH (dk i ω) ((q₀ ω).1 * Q i ω, Q i ω) + C * kk * opNorm (dk i ω).Vc ^ 2)
    simp only at h1
    rw [h2] at h1
    linarith
  -- the processes
  obtain ⟨W, hW⟩ : ∃ W : ℕ → GridSpace (Site l) n Ωs → ℝ,
      W = fun i => (G i).indicator fun ω => 1 / 4 * ((q₀ ω).2.trace - (Q i ω).trace) := ⟨_, rfl⟩
  obtain ⟨Z, hZ⟩ : ∃ Z : ℕ → GridSpace (Site l) n Ωs → ℝ,
      Z = fun i => (G i).indicator fun ω => srcH (dk i ω) ((q₀ ω).1 * Q i ω, Q i ω) +
        1 / 4 * ((q₀ ω).2.trace - (Q i ω).trace) := ⟨_, rfl⟩
  have hWe : ∀ i, W i = (G i).indicator fun ω => 1 / 4 * ((q₀ ω).2.trace - (Q i ω).trace) :=
    fun i => by rw [hW]
  have hZe : ∀ i, Z i = (G i).indicator fun ω => srcH (dk i ω) ((q₀ ω).1 * Q i ω, Q i ω) +
      1 / 4 * ((q₀ ω).2.trace - (Q i ω).trace) := fun i => by rw [hZ]
  have hqm : ∀ i, Measurable[gridPast i] fun ω => ((q₀ ω).1 * Q i ω, Q i ω) := fun i => by
    let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast i
    exact (first_mulR_meas (measurable_fst.comp (hq₀m i)) (hQm i)).prodMk (hQm i)
  have htrm : ∀ i, Measurable[gridPast i] fun ω => 1 / 4 * ((q₀ ω).2.trace - (Q i ω).trace) :=
    fun i => by
    let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast i
    have h1 : ∀ M : GridSpace (Site l) n Ωs → Matrix (Fin kk) (Fin kk) ℝ, Measurable M →
        Measurable fun ω => (M ω).trace := fun M hM => by
      simp only [trace, diag_apply]
      exact Finset.measurable_sum _ fun a _ => hM.eval_matrix
    exact ((h1 _ (measurable_snd.comp (hq₀m i))).sub (h1 _ (hQm i))).const_mul _
  have hWm : ∀ i, Measurable[gridPast i] (W i) := fun i => by
    rw [hWe]
    exact (htrm i).indicator (hGm i)
  have hZm : ∀ i, Measurable[gridPast i] (Z i) := fun i => by
    let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast i
    rw [hZe]
    exact ((pathFirst_H_meas (hok i i le_rfl) (measurable_fst.comp (hqm i)) (hQm i)).add
      (htrm i)).indicator (hGm i)
  have hWb : ∀ i ω, 0 ≤ W i ω ∧ W i ω ≤ kk := fun i ω => by
    rw [hWe]
    by_cases hω : ω ∈ G i
    · simp only [Set.indicator_of_mem hω]
      obtain ⟨h1, h2⟩ := htr i ω hω
      constructor <;> linarith
    · simp only [Set.indicator_of_notMem hω]
      exact ⟨le_rfl, hk0.le⟩
  have hWi : ∀ i, Integrable (W i) (gridMeasure P) := fun i =>
    Integrable.of_bound ((hWm i).mono (gridPast_le i) le_rfl).aestronglyMeasurable kk
      (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hWb i ω).1]
        exact (hWb i ω).2)
  -- one step of the grid
  have hone : ∀ i < k₀, _ := fun i hi => hcond 𝔪 ((le_max_left _ _).trans h𝔪) l hl hlB E m hE hY
    hYu n Ωs P g hmesh i (by omega) ((tsEvent_time_mono g (by omega)).trans hs60) kk (G i)
    (fun ω => ((q₀ ω).1 * Q i ω, Q i ω)) B Js vs hk hk𝔪 hB0 hB (hGm i) (hqm i)
    fun ω hω => ⟨hGN i ω hω, (hinv i ω hω).1, hSP i ω hω, hSQ i ω hω⟩
  have hDe : ∀ i, {ω : GridSpace (Site l) n Ωs |
      ∀ y, |drawAt ω i y| ≤ g.stepVarN (1 / 𝔪) i ^ (-(1 / 12 : ℝ))} = Dr i := fun i => by rw [hDr]
  simp only [hDe] at hone
  have hZle : ∀ i < k₀, ∀ ω, Z (i + 1) ω ≤ (G i ∩ Dr i).indicator
      (fun ω => srcH (dk (i + 1) ω) ((q₀ ω).1 * Q i ω, Q i ω)) ω + W i ω := fun i hi ω => by
    rw [hZe]
    by_cases hω : ω ∈ G (i + 1)
    · obtain ⟨h1, h2⟩ := hGs i ω hω
      obtain ⟨h3, h4, -⟩ := hinv i ω h1
      have h5 := (pathFirst_del (S := (q₀ ω).1) (hroot (i + 1) ω hω).1 h3 h4).2
      rw [← hQs] at h5
      rw [hWe]
      simp only [Set.indicator_of_mem hω, Set.indicator_of_mem h1,
        Set.indicator_of_mem (show ω ∈ G i ∩ Dr i from ⟨h1, h2⟩)]
      linarith
    · rw [Set.indicator_of_notMem hω]
      exact add_nonneg (Set.indicator_nonneg (fun ω _ => pathFirst_H_nonneg _ _) ω) (hWb i ω).1
  have hZ0 : ∀ i ω, 0 ≤ Z i ω := fun i ω => by
    rw [hZe]
    exact Set.indicator_nonneg (fun ω hω => add_nonneg (pathFirst_H_nonneg _ _)
      (mul_nonneg (by norm_num) (htr i ω hω).1)) ω
  have hZ00 : ∀ ω, Z 0 ω = 0 := fun ω => by
    rw [hZe]
    by_cases hω : ω ∈ G 0
    · rw [Set.indicator_of_mem hω, hd0 ω hω, hQ0, (hsrc ω).2.2.1]
      simp only [srcH]
      rw [(hsrc ω).2.2.2.1]
      simp
    · rw [Set.indicator_of_notMem hω]
  have hGe : ∀ i, k₀ < i → ∀ ω, ω ∉ G i := fun i hi ω hω => by
    rw [hG] at hω
    exact absurd hω.1 (by omega)
  have hZi : ∀ i, Integrable (Z i) (gridMeasure P) := by
    intro i
    rcases i with _ | i
    · have : Z 0 = fun _ => 0 := funext hZ00
      rw [this]
      exact integrable_zero _ _ _
    · by_cases hi : i < k₀
      · refine ((hone i hi).1.add (hWi i)).mono'
          ((hZm _).mono (gridPast_le _) le_rfl).aestronglyMeasurable (ae_of_all _ fun ω => ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (hZ0 _ ω)]
        exact hZle i hi ω
      · have : Z (i + 1) = fun _ => 0 := funext fun ω => by
          rw [hZe]
          exact Set.indicator_of_notMem (hGe (i + 1) (by omega) ω) _
        rw [this]
        exact integrable_zero _ _ _
  obtain ⟨e₀, he₀⟩ : ∃ e₀ : ℝ, e₀ = C * kk * (Fs + vs) + V1 := ⟨_, rfl⟩
  have he0 : 0 ≤ e₀ := by rw [he₀]; positivity
  have hstepZ : ∀ i < k₀, (gridMeasure P)[Z (i + 1) | gridFiltration i] ≤ᵐ[gridMeasure P]
      fun ω => (1 + h i * 0 - 0 * h i) * Z i ω + h i * e₀ := by
    intro i hi
    have h1 := condExp_mono (m := gridPast i) (hZi (i + 1)) ((hone i hi).1.add (hWi i))
      (ae_of_all _ (hZle i hi))
    have h2 := condExp_add (m := gridPast i) (hone i hi).1 (hWi i)
    have h3 := condExp_of_stronglyMeasurable (gridPast_le i) (hWm i).stronglyMeasurable (hWi i)
    filter_upwards [h1, h2, (hone i hi).2] with ω h4 h5 h6
    refine h4.trans ?_
    rw [h5, Pi.add_apply, h3]
    refine (add_le_add_left h6 _).trans ?_
    rw [hZe, hWe, hh1 i hi]
    by_cases hω : ω ∈ G i
    · simp only [Set.indicator_of_mem hω]
      have h7 := mul_le_mul_of_nonneg_left (add_le_add_left (hD i ω hω) V1) (hh0 i)
      rw [hh1 i hi, ← he₀] at h7
      linarith
    · simp only [Set.indicator_of_notMem hω]
      have h7 := mul_nonneg (hh0 i) he0
      rw [hh1 i hi] at h7
      linarith
  refine ⟨G k₀, Q k₀, hQm k₀, fun ω h1 h2 => ?_, fun ω hω => ⟨(hroot k₀ ω hω).1, hinv k₀ ω hω,
    hF k₀ ω hω⟩, ?_, fun T hT => ?_⟩
  · rw [hG]
    refine ⟨le_rfl, fun j hj => ⟨?_, fun r hr => ?_⟩⟩
    · rw [hNd]; exact h1 j hj
    · rw [hDr]; exact h2 r (by omega)
  · have := hWi k₀
    rw [hWe] at this
    exact this
  · have h3 := super_growth (gridMeasure P) gridFiltration k₀ Z (fun _ _ => 0) (fun _ _ => e₀) h 0 0
      (gridTime g k₀ * e₀) le_rfl hh0 hZ0 (fun i => (hZm i).stronglyMeasurable) hZi
      (fun _ => stronglyMeasurable_const) (fun _ => stronglyMeasurable_const) (fun _ _ => le_rfl)
      (fun _ _ => he0) (fun _ => by simp)
      (fun _ => by rw [← Finset.sum_mul, hsum]) hstepZ T hT
    have h4 : ∫ ω in T, W k₀ ω ∂gridMeasure P ≤ ∫ ω in T, Z k₀ ω ∂gridMeasure P := by
      refine setIntegral_mono (hWi k₀).integrableOn (hZi k₀).integrableOn fun ω => ?_
      rw [hWe, hZe]
      by_cases hω : ω ∈ G k₀
      · simp only [Set.indicator_of_mem hω]
        linarith [pathFirst_H_nonneg (dk k₀ ω) ((q₀ ω).1 * Q k₀ ω, Q k₀ ω)]
      · simp only [Set.indicator_of_notMem hω, le_refl]
    have h5 : ∫ ω in T, Z 0 ω ∂gridMeasure P = 0 := by simp [hZ00]
    rw [h5, zero_mul, add_zero, Real.exp_zero, one_mul, zero_add] at h3
    have h8 := h4.trans h3
    rw [hWe, he₀] at h8
    exact h8

end Run

/-- The first proposal on the transition range in base `𝔟`, for any `kk` sites with `kk/K ≤ C_μ(1
+ log 𝔪)𝔟^{−.01}` and any source known at time zero with Gram the identity on its range and `‖S‖²
≤ C₀Y` (no bound on `F` at time zero): on the start event of Proposition 16 [tw:warm] the source
event fails with probability at most `r₁` given the seeds at time zero, and on it there is a
source at the state before the first join with `‖S‖² ≤ 2C₀Y`, `F ≤ f` and a loss of at most `δkk`
directions. -/
def PathFirstStmt (κ : ℝ) : Prop :=
  ∀ C₀ Cμ Ab B₀ aρ Ca ϑ₁ cg aS bS Csp L₀ : ℝ, ∀ jmax : ℕ, 1 ≤ C₀ → 0 < Cμ → 1 ≤ Ab → 32 ≤ B₀ →
    19 ≤ aρ → 0 < Ca → 0 < ϑ₁ → 0 < cg → 0 < aS → 0 < bS → bS < 1 → 0 < Csp → 1 ≤ L₀ →
  ∀ δ f r₁ : ℝ, 0 < δ → 0 < f → 0 < r₁ → ∃ Ag 𝔪₀ : ℝ, ∀ 𝔪 𝔟 : ℝ, 𝔪₀ ≤ 𝔪 →
  ∀ (l : ℕ) [NeZero l] (E : ℝ) (m : ℂ) (n : ℕ) (Ωs : Fin (n + 1) → Type)
    [∀ k, MeasurableSpace (Ωs k)] (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)]
    (g : GridNodes n) (N : ℕ) (k : ℕ → ℕ), PathFrame κ Ab B₀ L₀ Ag 𝔪 𝔟 l E m g N k →
  ∀ (kk : ℕ) (p : Fin kk → Site l) (dim : ℝ) (q₀ : GridSpace (Site l) n Ωs → Src l kk), 1 ≤ kk →
    (kk : ℝ) / (𝔪 / m.im) ≤ Cμ * (1 + Real.log 𝔪) * 𝔟 ^ (-(0.01 : ℝ)) →
    Measurable[gridPast 0] q₀ →
    (∀ ω, let d := clData E (1 / 𝔪) m.im (0, 0) (fun _ => m)
      SrcGood d p (C₀ * m.im) (srcF d (q₀ ω).1) dim (q₀ ω)) →
  let ρ := ((l : ℝ) ^ 2) ^ (-aρ)
  let StartO : Set (GridSpace (Site l) n Ωs) :=
    twStart' E 𝔪 𝔟 cg ρ Ca ϑ₁ aS bS Csp jmax m g distFam (k 0) ∩ startPot 𝔪 g (k 0)
  ∃ (StartS : Set (GridSpace (Site l) n Ωs)) (q : GridSpace (Site l) n Ωs → Src l kk),
    MeasurableSet[gridPast (k 0)] StartS ∧ Measurable[gridPast (k 0)] q ∧
    Return.JointFailureBound (gridMeasure P) (gridPast 0) (StartO ∩ StartSᶜ) r₁ ∧
    ∀ ω ∈ StartO ∩ StartS, SrcGood (startData E 𝔪 ρ m g (k 0) ω) p (2 * C₀ * m.im) f
      (dim - δ * kk) (q ω)

/-! ### The start event and the sizes -/

section Start

/-- On the start event of Proposition 16 [tw:warm], at every node up to the first join `k₀`: the
root continues, the first two bounds of (19.4) [ts:flow], `‖𝒱‖` and `|y − 1|` at most `𝔪^{−.45}` and
`‖(1 − Q)⁻¹‖ ≤ C_a`; and the typical size of the draws before `k₀`. -/
private theorem pathFirst_start {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]
    {E 𝔪 𝔟 cg ρ Ca ϑ aS bS Csp : ℝ} {jmax : ℕ} {m : ℂ} {g : GridNodes n}
    {Fam : Set (Site l → ℝ)} {k₀ : ℕ} (hk₀ : k₀ ≤ n) (hY : 0 < m.im) {ω : GridSpace (Site l) n Ωs}
    (hω : ω ∈ twStart' E 𝔪 𝔟 cg ρ Ca ϑ aS bS Csp jmax m g Fam k₀) :
    (∀ j ≤ k₀, let d := tsDk E 𝔪 ρ m g ω j
      (rootPath E (1 / 𝔪) ρ m g ω j).isSome = true ∧
        d.J 0 ≤ 𝔟 ^ (0.0032 : ℝ) * Real.exp (7 * gridTime g j) ∧
        d.J 0 / d.m ≤ 𝔪 ^ (-(0.99 : ℝ)) ∧ opNorm d.Vc ≤ 𝔪 ^ (-(0.45 : ℝ)) ∧
        (∀ x, |d.y x - 1| ≤ 𝔪 ^ (-(0.45 : ℝ))) ∧ IsUnit (1 - analyticQ d.G d.β).det ∧
        OpNormLe (1 - analyticQ d.G d.β)⁻¹ Ca) ∧
      ∀ r < k₀, ∀ y, |drawAt ω r y| ≤ g.stepVarN (1 / 𝔪) r ^ (-(1 / 12 : ℝ)) := by
  have hmin : min k₀ n = k₀ := min_eq_left hk₀
  obtain ⟨⟨-, hnode, -⟩, hdraw, -⟩ := hω
  refine ⟨fun j hj => ?_, fun r hr y => ?_⟩
  · obtain ⟨h1, h2⟩ := hnode j (by omega)
    beta_reduce at h2
    rw [trunc_X g k₀ _ ω j (by omega), trunc_time g k₀ j (by omega),
      trunc_root E _ ρ m g k₀ ω j (by omega)] at h2
    rw [trunc_root E _ ρ m g k₀ ω j (by omega)] at h1
    change TsFlowAt (tsDk E 𝔪 ρ m g ω j) _ m _ 𝔪 𝔟 Ca _ at h2
    obtain ⟨h3, h4, h5, h6, h7, -⟩ := h2
    obtain ⟨S, hS⟩ : ∃ S, S = bSum (truncNodes g k₀) (fun k => clData E (1 / 𝔪) m.im
        (gridX (truncNodes g k₀) (1 / 𝔪) k (truncSpace k₀ ω), gridTime (truncNodes g k₀) k)
        ((rootPath E (1 / 𝔪) ρ m (truncNodes g k₀) (truncSpace k₀ ω) k).getD 0)) j := ⟨_, rfl⟩
    have hS0 : 0 ≤ S := by
      rw [hS]
      exact Finset.sum_nonneg fun i _ => mul_nonneg
        (sub_nonneg.2 (tsEvent_time_mono _ (Nat.le_succ i))) (tsEvent_bQty_nonneg _)
    rw [← hS] at h5
    have h8 := tsEvent_supNorm_nonneg (fun x => (tsDk E 𝔪 ρ m g ω j).ν x - m / (m.im : ℂ))
    have h9 := tsEvent_supNorm_nonneg (tsDk E 𝔪 ρ m g ω j).v
    have h10 := Real.sqrt_nonneg ((tsDk E 𝔪 ρ m g ω j).J 0 / (tsDk E 𝔪 ρ m g ω j).m)
    have h11 := tsEvent_opNorm_nonneg (tsDk E 𝔪 ρ m g ω j).Vc
    unfold bQty at h5
    refine ⟨h1, h3, h4, by linarith, fun x => ?_, h6, h7⟩
    have h12 : ‖(tsDk E 𝔪 ρ m g ω j).ν x - m / (m.im : ℂ)‖ ≤
        supNorm (fun x => (tsDk E 𝔪 ρ m g ω j).ν x - m / (m.im : ℂ)) :=
      le_ciSup (f := fun x => ‖(tsDk E 𝔪 ρ m g ω j).ν x - m / (m.im : ℂ)‖)
        (Set.finite_range _).bddAbove x
    have h13 : ((tsDk E 𝔪 ρ m g ω j).ν x - m / (m.im : ℂ)).im = (tsDk E 𝔪 ρ m g ω j).y x - 1 := by
      rw [Complex.sub_im, Complex.div_ofReal_im, div_self hY.ne']
      rfl
    rw [← h13]
    exact (Complex.abs_im_le_norm _).trans (h12.trans (by linarith))
  · have h1 := hdraw r (by omega) y
    have h2 : drawAt (truncSpace k₀ ω) r = drawAt ω r := by
      simp only [drawAt]
      rw [dite_eq_left (show r < min k₀ n by omega), dite_eq_left (show r < n by omega)]
      rfl
    have h3 : (truncNodes g k₀).stepVarN (1 / 𝔪) r = g.stepVarN (1 / 𝔪) r := by
      simp only [GridNodes.stepVarN]
      rw [dite_eq_left (show r < min k₀ n by omega), dite_eq_left (show r < n by omega)]
      rfl
    rw [h2, h3] at h1
    exact h1

/-- `(1 + log 𝔪)⁴𝔟^{−.0067}` and `(1 + log 𝔪)²𝔪^{−.45}` are small on `𝔟 ≤ 2𝔪`, `𝔪 ≤ 𝔟^{A_b}`. -/
private theorem pathFirst_small (Ab ε : ℝ) (hAb : 1 ≤ Ab) (hε : 0 < ε) :
    ∃ 𝔪₀ : ℝ, ∀ 𝔪 𝔟 : ℝ, 𝔪₀ ≤ 𝔪 → 0 < 𝔟 → 𝔟 ≤ 2 * 𝔪 → 𝔪 ≤ 𝔟 ^ Ab → 3 ≤ 𝔪 ∧ 1 < 𝔟 ∧
      (1 + Real.log 𝔪) ^ 4 * 𝔟 ^ (-(0.0067 : ℝ)) ≤ ε ∧
      (1 + Real.log 𝔪) ^ 2 * 𝔪 ^ (-(0.45 : ℝ)) ≤ ε := by
  obtain ⟨m₁, -, h₁⟩ := path_small Ab 1 0.45 0.001 0.0005 hAb zero_le_one (by norm_num)
    (by norm_num) (by norm_num)
  obtain ⟨m₂, -, h₂⟩ := path_pow Ab 0.0005 ε hAb (by norm_num) hε
  refine ⟨max m₁ (max m₂ 3), fun 𝔪 𝔟 h𝔪 h𝔟 h𝔟2 hmb => ?_⟩
  simp only [max_le_iff] at h𝔪
  obtain ⟨hm1, hm2, hm3⟩ := h𝔪
  obtain ⟨a1, a2⟩ := h₁ 𝔪 𝔟 hm1 h𝔟 h𝔟2 hmb
  obtain ⟨h𝔟1, a3⟩ := h₂ 𝔪 𝔟 hm2 h𝔟 hmb
  rw [one_mul] at a1 a2
  have hΛ : 0 ≤ Real.log 𝔪 := Real.log_nonneg (by linarith)
  refine ⟨hm3, h𝔟1, ?_, a1.trans a3⟩
  have e : 𝔟 ^ (-(0.0067 : ℝ)) = (𝔟 ^ (-(0.001 : ℝ))) ^ 4 * 𝔟 ^ (-(0.0027 : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul h𝔟.le, ← Real.rpow_add h𝔟]
    norm_num
  have h1 : 𝔟 ^ (-(0.0005 : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos h𝔟1.le (by norm_num)
  calc (1 + Real.log 𝔪) ^ 4 * 𝔟 ^ (-(0.0067 : ℝ)) =
        ((1 + Real.log 𝔪) * 𝔟 ^ (-(0.001 : ℝ))) ^ 4 * 𝔟 ^ (-(0.0027 : ℝ)) := by rw [e]; ring
    _ ≤ 1 * 𝔟 ^ (-(0.0005 : ℝ)) := by
        refine mul_le_mul (pow_le_one₀ (by positivity) (a2.trans h1))
          (Real.rpow_le_rpow_of_exponent_le h𝔟1.le (by norm_num)) (by positivity) zero_le_one
    _ ≤ ε := by rw [one_mul]; exact a3

/-- The scalar conditions of the first proposal for large `𝔪`, with `v_s = 𝔪^{−.45}`,
`J_s = 𝔟^{.0033}` and `F_s = 4μ(C₀Y)²J_s`, `μ = kkY/𝔪`: the source fits the grid step, the errors of
a node are at most `1/4`, `4F_s ≤ f`, and the mean number of deletions up to a time
`s ≤ 60 log 𝔪` is at most `r₁δkk`. -/
private theorem pathFirst_sizes (Ab C₀ Cμ C₁ C δ f r₁ : ℝ) (hAb : 1 ≤ Ab) (hC₀ : 1 ≤ C₀)
    (hCμ : 0 < Cμ) (hC₁1 : 1 ≤ C₁) (hC : 0 < C) (hδ : 0 < δ) (hf : 0 < f) (hr₁ : 0 < r₁) :
    ∃ 𝔪₀ : ℝ, ∀ 𝔪 𝔟 : ℝ, 𝔪₀ ≤ 𝔪 → 0 < 𝔟 → 𝔟 ≤ 2 * 𝔪 → 𝔪 ≤ 𝔟 ^ Ab → ∀ (l kk : ℕ) (Y : ℝ),
    𝔪 ^ 32 ≤ (l : ℝ) → 1 / C₁ ≤ Y → Y ≤ C₁ * Real.log 𝔪 → 1 ≤ kk →
    (kk : ℝ) / (𝔪 / Y) ≤ Cμ * (1 + Real.log 𝔪) * 𝔟 ^ (-(0.01 : ℝ)) →
    let vs := 𝔪 ^ (-(0.45 : ℝ))
    let Fs := 4 * (kk * Y / 𝔪) * (C₀ * Y) ^ 2 * 𝔟 ^ (0.0033 : ℝ)
    1 < 𝔪 ∧ 1 < 𝔟 ∧ (kk : ℝ) ≤ 𝔪 ∧ C₀ * Y ≤ 𝔪 ∧ vs ≤ 1 / 4 ∧ 𝔪 ^ (-(0.99 : ℝ)) ≤ 1 / 4 ∧
      kk * Y / 𝔪 ≤ 1 / 4 ∧ Fs ≤ f / 4 ∧ ∀ s : ℝ, s ≤ 60 * Real.log 𝔪 →
        s * (C * kk * (Fs + vs) + ((l : ℝ) ^ 2) ^ (-(1 : ℝ))) ≤ δ * kk / 4 * r₁ := by
  -- the size `ε` that all errors have to meet
  obtain ⟨A, hA⟩ : ∃ A, A = 4 * Cμ * C₀ ^ 2 * C₁ ^ 2 := ⟨_, rfl⟩
  have hA0 : 0 < A := by rw [hA]; positivity
  obtain ⟨M, hM⟩ : ∃ M, M = 4 + 4 * Cμ + C₀ * C₁ + Cμ * C₁ + 4 * A / f +
      240 * (C * (A + 1) + 1) / (δ * r₁) := ⟨_, rfl⟩
  have hC₀C : 0 ≤ C₀ * C₁ := by positivity
  have hM1 : 0 ≤ 4 * A / f := by positivity
  have hM2 : 0 ≤ 240 * (C * (A + 1) + 1) / (δ * r₁) := by positivity
  have hM3 : 0 ≤ Cμ * C₁ := by positivity
  have hM0 : 0 < M := by linarith
  obtain ⟨ε, hε⟩ : ∃ ε, ε = 1 / M := ⟨_, rfl⟩
  have hε0 : 0 < ε := by rw [hε]; positivity
  have hεc : ∀ c : ℝ, c ≤ M → c * ε ≤ 1 := fun c hc => by
    rw [hε, mul_one_div, div_le_one hM0]
    exact hc
  have e1 : 4 * ε ≤ 1 := hεc 4 (by linarith)
  have e2 : 4 * Cμ * ε ≤ 1 := hεc _ (by linarith)
  have e3 : C₀ * C₁ * ε ≤ 1 := hεc _ (by linarith)
  have e4 : Cμ * C₁ * ε ≤ 1 := hεc _ (by linarith)
  have e5 : 4 * A * ε ≤ f := by
    have := hεc (4 * A / f) (by linarith)
    rw [div_mul_eq_mul_div, div_le_one hf] at this
    exact this
  have e6 : 240 * (C * (A + 1) + 1) * ε ≤ δ * r₁ := by
    have := hεc (240 * (C * (A + 1) + 1) / (δ * r₁)) (by linarith)
    rw [div_mul_eq_mul_div, div_le_one (by positivity)] at this
    exact this
  obtain ⟨𝔪₃, hsmall⟩ := pathFirst_small Ab ε hAb hε0
  refine ⟨𝔪₃, fun 𝔪 𝔟 h𝔪3 h𝔟 h𝔟2 hmb l kk Y hl hY1' hY2' hk hkμ => ?_⟩
  obtain ⟨h𝔪t, h𝔟1, s1, s2⟩ := hsmall 𝔪 𝔟 h𝔪3 h𝔟 h𝔟2 hmb
  have h𝔪0 : 0 < 𝔪 := by linarith
  have h𝔪one : 1 ≤ 𝔪 := by linarith
  obtain ⟨Λ, hΛ⟩ : ∃ Λ, Λ = Real.log 𝔪 := ⟨_, rfl⟩
  rw [← hΛ] at s1 s2 hY2' hkμ ⊢
  have hΛ0 : 0 < Λ := by rw [hΛ]; exact Real.log_pos (by linarith)
  have hY0 : 0 < Y := lt_of_lt_of_le (by positivity) hY1'
  have hk0 : (0 : ℝ) < kk := by exact_mod_cast hk
  have hkone : (1 : ℝ) ≤ kk := by exact_mod_cast hk
  -- powers of `𝔪` and `𝔟`
  obtain ⟨vs, hvs⟩ : ∃ vs, vs = 𝔪 ^ (-(0.45 : ℝ)) := ⟨_, rfl⟩
  obtain ⟨V1, hV1⟩ : ∃ V1, V1 = ((l : ℝ) ^ 2) ^ (-(1 : ℝ)) := ⟨_, rfl⟩
  obtain ⟨Js, hJs⟩ : ∃ Js, Js = 𝔟 ^ (0.0033 : ℝ) := ⟨_, rfl⟩
  have hvs0 : 0 < vs := by rw [hvs]; positivity
  have hJs0 : 0 < Js := by rw [hJs]; positivity
  have hsq : 1 ≤ (1 + Λ) ^ 2 := one_le_pow₀ (by linarith)
  have hΛsq : Λ ≤ (1 + Λ) ^ 2 := by nlinarith
  rw [← hvs] at s2
  have t1 : vs ≤ ε := (le_mul_of_one_le_left hvs0.le hsq).trans s2
  have t2 : Λ * vs ≤ ε := (mul_le_mul_of_nonneg_right hΛsq hvs0.le).trans s2
  have t3 : V1 ≤ vs := by
    have h1 : 𝔪 ≤ (l : ℝ) := (le_self_pow₀ h𝔪one (by norm_num)).trans hl
    have h2 : 𝔪 ≤ (l : ℝ) ^ 2 := h1.trans (le_self_pow₀ (h𝔪one.trans h1) (by norm_num))
    rw [hV1, hvs]
    calc ((l : ℝ) ^ 2) ^ (-(1 : ℝ)) ≤ 𝔪 ^ (-(1 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos h𝔪0 h2 (by norm_num)
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le h𝔪one (by norm_num)
  have hV10 : 0 ≤ V1 := by rw [hV1]; positivity
  have t4 : Λ * V1 ≤ ε := (mul_le_mul_of_nonneg_left t3 hΛ0.le).trans t2
  have t5 : (1 + Λ) * 𝔟 ^ (-(0.01 : ℝ)) ≤ ε := by
    refine le_trans (mul_le_mul (le_self_pow₀ (by linarith) (by norm_num : 4 ≠ 0))
      (Real.rpow_le_rpow_of_exponent_le h𝔟1.le (by norm_num)) (by positivity) (by positivity)) s1
  have t6 : 𝔪 ^ (-(0.99 : ℝ)) ≤ vs := by
    rw [hvs]
    exact Real.rpow_le_rpow_of_exponent_le h𝔪one (by norm_num)
  -- the size of `μ = kk/K`
  have hμe : (kk : ℝ) / (𝔪 / Y) = kk * Y / 𝔪 := by field_simp
  rw [hμe] at hkμ
  have hμ1 : (kk : ℝ) * Y / 𝔪 ≤ Cμ * ε := by
    refine hkμ.trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left t5 hCμ.le
  have hk𝔪 : (kk : ℝ) ≤ 𝔪 := by
    rw [div_le_iff₀ h𝔪0] at hμ1
    have h1 : (kk : ℝ) * (1 / C₁) ≤ Cμ * ε * 𝔪 :=
      (mul_le_mul_of_nonneg_left hY1' hk0.le).trans hμ1
    rw [mul_one_div, div_le_iff₀ (by linarith)] at h1
    calc (kk : ℝ) ≤ Cμ * ε * 𝔪 * C₁ := h1
      _ = Cμ * C₁ * ε * 𝔪 := by ring
      _ ≤ 1 * 𝔪 := mul_le_mul_of_nonneg_right e4 h𝔪0.le
      _ = 𝔪 := one_mul _
  have hB𝔪 : C₀ * Y ≤ 𝔪 := by
    have h1 : Λ ≤ ε * 𝔪 := by
      have h2 : 𝔪 * vs = 𝔪 ^ (0.55 : ℝ) := by
        rw [hvs, mul_comm, ← Real.rpow_add_one h𝔪0.ne']
        norm_num
      have h3 : 1 ≤ 𝔪 * vs := by rw [h2]; exact Real.one_le_rpow h𝔪one (by norm_num)
      calc Λ ≤ Λ * (𝔪 * vs) := le_mul_of_one_le_right hΛ0.le h3
        _ = Λ * vs * 𝔪 := by ring
        _ ≤ ε * 𝔪 := mul_le_mul_of_nonneg_right t2 h𝔪0.le
    calc C₀ * Y ≤ C₀ * (C₁ * (ε * 𝔪)) := by gcongr; exact hY2'.trans (by gcongr)
      _ = C₀ * C₁ * ε * 𝔪 := by ring
      _ ≤ 1 * 𝔪 := mul_le_mul_of_nonneg_right e3 h𝔪0.le
      _ = 𝔪 := one_mul _
  -- the bound of `F`
  obtain ⟨Fs, hFs⟩ : ∃ Fs, Fs = 4 * (kk * Y / 𝔪) * (C₀ * Y) ^ 2 * Js := ⟨_, rfl⟩
  have hFs0 : 0 ≤ Fs := by rw [hFs]; positivity
  have hFs1 : (1 + Λ) * Fs ≤ A * ε := by
    have h1 : 𝔟 ^ (-(0.01 : ℝ)) * Js = 𝔟 ^ (-(0.0067 : ℝ)) := by
      rw [hJs, ← Real.rpow_add h𝔟]
      norm_num
    have h2 : Y ≤ C₁ * (1 + Λ) := hY2'.trans (by gcongr; linarith)
    calc (1 + Λ) * Fs ≤ (1 + Λ) * (4 * (Cμ * (1 + Λ) * 𝔟 ^ (-(0.01 : ℝ))) *
          (C₀ * (C₁ * (1 + Λ))) ^ 2 * Js) := by rw [hFs]; gcongr
      _ = A * ((1 + Λ) ^ 4 * (𝔟 ^ (-(0.01 : ℝ)) * Js)) := by rw [hA]; ring
      _ ≤ A * ε := by rw [h1]; gcongr
  have hFs2 : Fs ≤ f / 4 := by
    have h1 : Fs ≤ (1 + Λ) * Fs := le_mul_of_one_le_left hFs0 (by linarith)
    linarith
  -- the bound of the number of deletions
  have hdel : ∀ s : ℝ, s ≤ 60 * Λ → s * (C * kk * (Fs + vs) + V1) ≤ δ * kk / 4 * r₁ := by
    intro s hs60
    have h1 : Λ * Fs ≤ A * ε :=
      (mul_le_mul_of_nonneg_right (by linarith) hFs0).trans hFs1
    have h2 : Λ * (C * kk * (Fs + vs) + V1) ≤ kk * ((C * (A + 1) + 1) * ε) := by
      calc Λ * (C * kk * (Fs + vs) + V1) = C * kk * (Λ * Fs + Λ * vs) + Λ * V1 := by ring
        _ ≤ C * kk * (A * ε + ε) + kk * ε := by
            refine add_le_add (by gcongr) (t4.trans ?_)
            exact le_mul_of_one_le_left hε0.le hkone
        _ = _ := by ring
    have h3 : 0 ≤ C * kk * (Fs + vs) + V1 := by positivity
    calc s * (C * kk * (Fs + vs) + V1) ≤ 60 * Λ * (C * kk * (Fs + vs) + V1) :=
          mul_le_mul_of_nonneg_right hs60 h3
      _ = 60 * (Λ * (C * kk * (Fs + vs) + V1)) := by ring
      _ ≤ 60 * (kk * ((C * (A + 1) + 1) * ε)) := by gcongr
      _ = kk / 4 * (240 * (C * (A + 1) + 1) * ε) := by ring
      _ ≤ kk / 4 * (δ * r₁) := by gcongr
      _ = _ := by ring
  simp only
  rw [← hvs, ← hV1, ← hJs, ← hFs]
  exact ⟨by linarith, h𝔟1, hk𝔪, hB𝔪, by linarith, by linarith, by linarith, hFs2, hdel⟩

end Start

/-! ### The first proposal -/

/-- The first proposal from one grid step of `ℋ` and the column comparison. -/
theorem path_first (κ : ℝ) (hκ : 0 < κ ∧ κ < 4) (hstep : StepHStmt) : PathFirstStmt κ := by
  intro C₀ Cμ Ab B₀ aρ Ca ϑ₁ cg aS bS Csp L₀ jmax hC₀ hCμ hAb hB₀ haρ _ _ _ _ _ _ _ _ δ f r₁ hδ hf
    hr₁
  obtain ⟨CY, hCY, hframe⟩ := path_runFrame κ hκ
  obtain ⟨𝔪₁, hframe⟩ := hframe Ab B₀ hAb hB₀
  obtain ⟨C₁, hC₁⟩ : ∃ C₁, C₁ = max CY Ca := ⟨_, rfl⟩
  have hC₁Y : CY ≤ C₁ := hC₁ ▸ le_max_left _ _
  have hC₁a : Ca ≤ C₁ := hC₁ ▸ le_max_right _ _
  have hC₁1 : 1 ≤ C₁ := hCY.trans hC₁Y
  obtain ⟨C, Ag, 𝔪₂, hC, hrun⟩ := pathFirst_run hstep C₁ B₀ aρ hC₁1 (by linarith) haρ
  obtain ⟨𝔪₃, hsizes⟩ := pathFirst_sizes Ab C₀ Cμ C₁ C δ f r₁ hAb hC₀ hCμ hC₁1 hC hδ hf hr₁
  refine ⟨Ag, max 𝔪₁ (max 𝔪₂ 𝔪₃), ?_⟩
  intro 𝔪 𝔟 h𝔪 l _ E m n Ωs _ P _ g N k hfr kk p dim q₀ hk hkμ hq₀ hsrc ρ StartO
  simp only [max_le_iff] at h𝔪
  obtain ⟨h𝔪1, h𝔪2, h𝔪3⟩ := h𝔪
  obtain ⟨h𝔟, h𝔟2, hmb, -, hl, hlB, hE, hY1, hY2, hm, hmesh, hdiv⟩ :=
    hframe 𝔪 𝔟 L₀ Ag h𝔪1 l E m n g N k hfr
  have h𝔪0 : 0 < 𝔪 := pos_of_mul_pos_right (lt_of_lt_of_le h𝔟 h𝔟2) zero_le_two
  have hγ : 0 < 1 / 𝔪 := by positivity
  have hY0 : 0 < m.im := lt_of_lt_of_le (by positivity) hY1
  have hY1' : 1 / C₁ ≤ m.im := (one_div_le_one_div_of_le (by linarith) hC₁Y).trans hY1
  have hY2' : m.im ≤ C₁ * Real.log 𝔪 := by
    have h1 : 0 ≤ Real.log 𝔪 := nonneg_of_mul_nonneg_right (hY0.le.trans hY2) (by linarith)
    exact hY2.trans (mul_le_mul_of_nonneg_right hC₁Y h1)
  have hk0 : (0 : ℝ) < kk := by exact_mod_cast hk
  -- the first join
  obtain ⟨k₀, hk₀⟩ : ∃ k₀, k₀ = k 0 := ⟨_, rfl⟩
  have hk₀n : k₀ ≤ n := hk₀ ▸ (hdiv.1.monotone (Nat.zero_le N)).trans hdiv.2.1
  have hs₀ : gridTime g k₀ = dExp * Real.log 𝔟 := hk₀ ▸ hdiv.2.2.1
  have hs60 : gridTime g k₀ ≤ 60 * Real.log 𝔪 := by
    rw [hk₀, ← hdiv.2.2.2.1]
    exact tsEvent_time_mono g (hdiv.1.monotone (Nat.zero_le N))
  obtain ⟨h𝔪t, h𝔟1, hk𝔪, hB𝔪, t1, t6, hμ1, hFs2, hdel⟩ := hsizes 𝔪 𝔟 h𝔪3 h𝔟 h𝔟2 hmb l kk m.im hl
    hY1' hY2' hk hkμ
  have hdel := hdel _ hs60
  obtain ⟨vs, hvs⟩ : ∃ vs, vs = 𝔪 ^ (-(0.45 : ℝ)) := ⟨_, rfl⟩
  obtain ⟨Js, hJs⟩ : ∃ Js, Js = 𝔟 ^ (0.0033 : ℝ) := ⟨_, rfl⟩
  have hvs0 : 0 < vs := by rw [hvs]; positivity
  have hJs0 : 0 < Js := by rw [hJs]; positivity
  have hB0 : 0 ≤ C₀ * m.im := by positivity
  rw [← hvs] at t1 hdel
  rw [← hJs] at hFs2 hdel
  have hrun' := hrun 𝔪 h𝔪2 l hl hlB E m hE hY1' hY2' hm n Ωs P g hmesh k₀ hk₀n hs60
    kk p q₀ (C₀ * m.im) Js vs hk hk𝔪 hB0 hB𝔪 hJs0.le hvs0.le hq₀
    (fun ω => ⟨(hsrc ω).1, (hsrc ω).2.1, (hsrc ω).2.2.1, (hsrc ω).2.2.2.1, (hsrc ω).2.2.2.2.1⟩)
  obtain ⟨Gd, Pf, hPfm, hGdin, hGdinv, hint, hbound⟩ := hrun'
  -- the start event lies in the good histories
  have hSG : StartO ⊆ Gd := fun ω hω => by
    have hω' := hω.1
    rw [← hk₀] at hω'
    obtain ⟨h1, h2⟩ := pathFirst_start hk₀n hY0 hω'
    refine hGdin ω (fun j hj => ?_) h2
    obtain ⟨n1, n2, n3, n4, n5, n6, n7⟩ := h1 j hj
    rw [← hvs] at n4 n5
    have h3 := tsEvent_opNorm_nonneg (tsDk E 𝔪 ρ m g ω j).Vc
    refine ⟨⟨n1, fun x => ?_, n6, tsEvent_op_mono ?_ hC₁a n7⟩, ?_, n4, ?_⟩
    · have := abs_le.1 (n5 x)
      constructor <;> linarith [this.1, this.2]
    · linarith
    · refine n2.trans ?_
      have h4 : gridTime g j ≤ dExp * Real.log 𝔟 := (tsEvent_time_mono g hj).trans hs₀.le
      have h5 : 7 * gridTime g j ≤ 0.0001 * Real.log 𝔟 := by
        have h6 : 0 ≤ Real.log 𝔟 := Real.log_nonneg h𝔟1.le
        have h7 : (dExp : ℝ) = 1e-10 := rfl
        rw [h7] at h4
        linarith
      calc 𝔟 ^ (0.0032 : ℝ) * Real.exp (7 * gridTime g j) ≤
            𝔟 ^ (0.0032 : ℝ) * Real.exp (0.0001 * Real.log 𝔟) := by gcongr
        _ = Js := by
            rw [mul_comm (0.0001 : ℝ), ← Real.rpow_def_of_pos h𝔟, ← Real.rpow_add h𝔟, hJs]
            norm_num
    · have h4 : (kk : ℝ) / (tsDk E 𝔪 ρ m g ω j).m = kk * m.im / 𝔪 := by
        change (kk : ℝ) / (1 / (1 / 𝔪 * m.im)) = _
        field_simp
      have h5 : opNorm (tsDk E 𝔪 ρ m g ω j).Vc ^ 2 ≤ 1 / 4 := by nlinarith
      rw [h4]
      linarith
  have hok := tsEvent_dk_ok (l := l) (Ωs := Ωs) E 𝔪 ρ m g (le_refl k₀)
  have hq₀k : Measurable[gridPast k₀] q₀ := hq₀.mono (gridPast_mono (Nat.zero_le k₀)) le_rfl
  have hSPm : Measurable[gridPast k₀] fun ω => (q₀ ω).1 * Pf ω := by
    let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast k₀
    exact first_mulR_meas (measurable_fst.comp hq₀k) hPfm
  rw [← hk₀]
  refine ⟨{ω | (q₀ ω).2.trace - (Pf ω).trace ≤ δ * kk},
    fun ω => ((q₀ ω).1 * Pf ω * srcNorm (srcGram (tsDk E 𝔪 ρ m g ω k₀) ((q₀ ω).1 * Pf ω)) (Pf ω),
      Pf ω), ?_, ?_, ?_, ?_⟩
  · let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast k₀
    have h1 : ∀ M : GridSpace (Site l) n Ωs → Matrix (Fin kk) (Fin kk) ℝ, Measurable M →
        Measurable fun ω => (M ω).trace := fun M hM => by
      simp only [trace, diag_apply]
      exact Finset.measurable_sum _ fun a _ => hM.eval_matrix
    exact measurableSet_le ((h1 _ (measurable_snd.comp hq₀k)).sub (h1 _ hPfm)) measurable_const
  · let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast k₀
    have h1 := (srcOps_measurable (kk := kk) (1 / 2) 2 0).2.1.comp
      ((first_gram_meas hok hSPm).prodMk hPfm)
    exact (first_mulR_meas hSPm h1).prodMk hPfm
  · intro T hT
    have : IsProbabilityMeasure (stdGauss (Site l)) := by unfold stdGauss; infer_instance
    have hμ : IsProbabilityMeasure (gridMeasure (ι := Site l) P) := by
      unfold gridMeasure; infer_instance
    have hμT : 0 ≤ (gridMeasure P).real T := measureReal_nonneg
    refine (measure_mono ?_).trans (first_markov (gridMeasure P)
      (X := Gd.indicator fun ω => 1 / 4 * ((q₀ ω).2.trace - (Pf ω).trace))
      (fun ω => Set.indicator_nonneg (fun ω hω => ?_) ω) hint (a := δ * kk / 4) (η := r₁)
      (by positivity) T {ω | ω ∈ Gd ∧ δ * kk ≤ (q₀ ω).2.trace - (Pf ω).trace}
      (gridPast_le 0 _ hT) (fun ω hω => ?_)
      ((hbound T hT).trans (mul_le_mul_of_nonneg_right hdel hμT)) hr₁.le)
    · rintro ω ⟨h1, h2, h3⟩
      exact ⟨h1, hSG h2, (not_le.1 h3).le⟩
    · obtain ⟨-, ⟨h1, h2, -⟩, -⟩ := hGdinv ω hω
      have h3 : (Pf ω).rank ≤ (q₀ ω).2.rank := by
        conv_lhs => rw [← h2]
        exact rank_mul_le_left _ _
      have h4 : ((Pf ω).rank : ℝ) ≤ (q₀ ω).2.rank := by exact_mod_cast h3
      rw [first_rank h1.2, first_rank (hsrc ω).2.1.2] at h4
      linarith
    · rw [Set.indicator_of_mem hω.1]
      linarith [hω.2]
  · rintro ω ⟨h1, h2⟩
    obtain ⟨g1, g2, g3⟩ := hGdinv ω (hSG h1)
    exact pathFirst_final g1 hB0 (by linarith) (hsrc ω) g2 (g3.trans hFs2) h2

end Anderson2D.PathWarm
