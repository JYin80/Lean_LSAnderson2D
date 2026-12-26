module

public import AndersonEdge.Removal.Decay
public import AndersonEdge.Removal.Strip
public import AndersonEdge.Removal.Initial
public import AndersonEdge.Removal.GaussReturn
public import AndersonEdge.Screen.Caps

/-!
# The inputs of the feedback argument on the law of §44

The aperture of a probe in a Gaussian strip (§57), the energy (54.1) [eq:finish] together with the
incident average and the screen of the same tile, and (59.5) [eq:C37] on the completed law.
-/

@[expose] public section

open MeasureTheory
open scoped NNReal

noncomputable section

namespace AndersonEdge

open Anderson2D.Transmission Anderson2D.Variation

open ProbabilityTheory Matrix Filter Topology Anderson2D.Sampling
open scoped ENNReal ComplexOrder

/-! ### Drawing the field at the site of a probe again (§57) -/

/-- Independent Gaussian coordinates may be drawn again on any set of coordinates. -/
private theorem edgeInputs_redraw {κ ι : Type*} [Fintype κ] [Fintype ι] (f : κ → ι)
    (hf : Function.Injective f) (U : κ → Prop) [DecidablePred U] :
    MeasurePreserving (fun p : (κ → ℝ) × (ι → ℝ) => fun i => if U i then p.2 (f i) else p.1 i)
      ((Measure.pi fun _ : κ => gaussianReal 0 1).prod (Measure.pi fun _ : ι => gaussianReal 0 1))
      (Measure.pi fun _ : κ => gaussianReal 0 1) := by
  have h1 := (MeasurePreserving.id (Measure.pi fun _ : κ => gaussianReal 0 1)).prod
    (masked_pi_comp (fun _ : ι => gaussianReal 0 1) f hf)
  have hm : Measurable fun p : (κ → ℝ) × (κ → ℝ) => fun i => if U i then p.2 i else p.1 i :=
    Measurable.of_eval fun i => by split_ifs <;> fun_prop
  have h2 : MeasurePreserving (fun p : (κ → ℝ) × (κ → ℝ) => fun i => if U i then p.2 i else p.1 i)
      ((Measure.pi fun _ : κ => gaussianReal 0 1).prod (Measure.pi fun _ : κ => gaussianReal 0 1))
      (Measure.pi fun _ : κ => gaussianReal 0 1) := by
    refine ⟨hm, (Measure.pi_eq fun B hB => ?_).symm⟩
    rw [Measure.map_apply hm (.univ_pi hB)]
    have h3 : (fun p : (κ → ℝ) × (κ → ℝ) => fun i => if U i then p.2 i else p.1 i) ⁻¹'
        Set.univ.pi B = (Set.univ.pi fun i => if U i then Set.univ else B i) ×ˢ
          (Set.univ.pi fun i => if U i then B i else Set.univ) := by
      ext p
      simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod]
      constructor
      · intro h
        constructor <;> intro i <;> have := h i <;> split_ifs <;> simp_all
      · rintro ⟨h4, h5⟩ i
        have h6 := h4 i
        have h7 := h5 i
        split_ifs at h6 h7 ⊢ <;> assumption
    rw [h3, Measure.prod_prod, Measure.pi_pi, Measure.pi_pi, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    split_ifs <;> simp
  exact h2.comp h1

section

variable {b q m : ℕ} [NeZero b] [NeZero q] [NeZero m]

/-- Off the core the field of a tile may be drawn again. -/
private theorem edgeInputs_tile_redraw {s : TileScale} {t : Tile b q} {ν : Measure ℝ}
    (h : t.IsTileLaw s) (hν : IsProbabilityMeasure ν) (hR : ∀ᵐ y ∂ν, |y| ≤ s.R)
    (U : Fin (b * q) × Fin (b * q) → Prop) [DecidablePred U]
    (hU : ∀ i, U i → i ∉ tileSquare b q s.rc) :
    MeasurePreserving (fun p : t.Sample × TileField (b * q) =>
        ((p.1.1, p.1.2.1, fun i => if U i then p.2 i else p.1.2.2 i) : t.Sample))
      ((t.law s ν).prod (tileGauss (b * q))) (t.law s ν) := by
  classical
  have hl := Tile.law_isProbability h hν hR
  have hγ : IsProbabilityMeasure (tileGauss (b * q)) := by unfold tileGauss; infer_instance
  set S := tileSquare b q s.rc with hS
  set π₁ : t.Sample → Fin 3 × t.Lab × (S → ℝ) := fun w => (w.1, w.2.1, fun i : S => w.2.2 i)
    with hπ
  set π₂ : t.Sample → (↥Sᶜ → ℝ) := fun w i => w.2.2 i with hπ2
  have mπ₁ : Measurable π₁ := measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk
    (Measurable.of_eval fun i : S => (measurable_pi_apply i.val).comp
      (measurable_snd.comp measurable_snd)))
  have mπ₂ : Measurable π₂ := Measurable.of_eval fun i : ↥Sᶜ =>
    (measurable_pi_apply i.val).comp (measurable_snd.comp measurable_snd)
  set κ := (t.law s ν).map π₁ with hκ
  have hκp : IsProbabilityMeasure κ :=
    (Measure.isProbabilityMeasure_map_iff mπ₁.aemeasurable).2 hl
  have hΨ : MeasurePreserving (fun w => (π₁ w, π₂ w)) (t.law s ν)
      (κ.prod (Measure.pi fun _ : ↥Sᶜ => gaussianReal 0 1)) :=
    ⟨mπ₁.prodMk mπ₂, Tile.law_strip h hν hR⟩
  set Θ : (Fin 3 × t.Lab × (S → ℝ)) × (↥Sᶜ → ℝ) → t.Sample := fun z =>
    (z.1.1, z.1.2.1, fun i => if hi : i ∈ S then z.1.2.2 ⟨i, hi⟩ else z.2 ⟨i, hi⟩) with hΘ
  have mΘ : Measurable Θ := by
    refine (measurable_fst.comp measurable_fst).prodMk ((measurable_fst.comp
      (measurable_snd.comp measurable_fst)).prodMk (Measurable.of_eval fun i => ?_))
    by_cases hi : i ∈ S
    · simp only [hi, dite_true]
      exact (measurable_pi_apply _).comp (measurable_snd.comp (measurable_snd.comp measurable_fst))
    · simp only [hi, dite_false]
      exact (measurable_pi_apply _).comp measurable_snd
  have hΘΨ : ∀ w, Θ (π₁ w, π₂ w) = w := fun w => by
    simp only [hΘ, hπ, hπ2]
    refine Prod.ext rfl (Prod.ext rfl (funext fun i => ?_))
    dsimp only
    split_ifs <;> rfl
  have hΘp : MeasurePreserving Θ (κ.prod (Measure.pi fun _ : ↥Sᶜ => gaussianReal 0 1))
      (t.law s ν) := by
    refine ⟨mΘ, ?_⟩
    rw [← hΨ.map_eq, Measure.map_map mΘ hΨ.measurable]
    have : (Θ ∘ fun w => (π₁ w, π₂ w)) = id := funext hΘΨ
    rw [this, Measure.map_id]
  have hred := edgeInputs_redraw (Subtype.val : ↥Sᶜ → Fin (b * q) × Fin (b * q))
    Subtype.val_injective fun i => U i
  have h1 := (hΘp.comp ((MeasurePreserving.id κ).prod hred)).comp
    ((measurePreserving_prodAssoc κ (Measure.pi fun _ : ↥Sᶜ => gaussianReal 0 1)
      (tileGauss (b * q))).comp (hΨ.prod (MeasurePreserving.id (tileGauss (b * q)))))
  refine Eq.mp (congrArg (fun f => MeasurePreserving f _ _) (funext fun p => ?_)) h1
  simp only [Function.comp_apply, hΘ, hπ, hπ2, Prod.map, MeasurableEquiv.prodAssoc,
    MeasurableEquiv.coe_mk, Equiv.prodAssoc_apply, id_eq]
  refine Prod.ext rfl (Prod.ext rfl (funext fun i => ?_))
  dsimp only
  by_cases hi : i ∈ S
  · rw [dite_eq_left hi, ite_eq_right fun hu => hU i hu hi]
  · rw [dite_eq_right hi]

/-- The fields of all tiles near a site may be drawn again under the full law. -/
private theorem edgeInputs_full_redraw {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) {s : TileScale}
    {t : Tile b q} {ν : Measure ℝ} (h : t.IsTileLaw s) (hν : IsProbabilityMeasure ν)
    (hR : ∀ᵐ y ∂ν, |y| ≤ s.R) (Astar τ : ℝ) (n : ℕ)
    (U : Site m → Fin (b * q) × Fin (b * q) → Prop) [∀ c, DecidablePred (U c)]
    (hU : ∀ c i, U c i → i ∉ tileSquare b q s.rc) :
    MeasurePreserving (fun (p : (Site m → FullSample t n) × (Site m → TileField (b * q))) c =>
        ((((p.1 c).1.1, (p.1 c).1.2.1, fun i => if U c i then p.2 c i else (p.1 c).1.2.2 i),
          (p.1 c).2) : FullSample t n))
      ((fullLaw χ s Astar τ t ν m n).prod (Measure.pi fun _ => tileGauss (b * q)))
      (fullLaw χ s Astar τ t ν m n) := by
  have hl := Tile.law_isProbability h hν hR
  have hγ : IsProbabilityMeasure (tileGauss (b * q)) := by unfold tileGauss; infer_instance
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have := fun b => masked_shift_prob hχ Astar b
  set W : Measure ((Fin n → ℝ) × (Option (Fin n) → ℝ)) :=
    (Measure.pi fun _ => expMeasure 1).prod (Measure.pi fun k =>
      shiftLaw χ Astar (k.elim (s.p * τ) fun _ => s.p * copyBeta τ n).toNNReal) with hW
  have hft : IsProbabilityMeasure (fullTile χ s Astar τ t ν n) := by
    unfold fullTile; infer_instance
  have htile : ∀ c, MeasurePreserving (fun p : FullSample t n × TileField (b * q) =>
      (((p.1.1.1, p.1.1.2.1, fun i => if U c i then p.2 i else p.1.1.2.2 i), p.1.2) :
        FullSample t n)) ((fullTile χ s Astar τ t ν n).prod (tileGauss (b * q)))
      (fullTile χ s Astar τ t ν n) := fun c => by
    have h1 := (edgeInputs_tile_redraw h hν hR (U c) (hU c)).prod (MeasurePreserving.id W)
    have h2 : MeasurePreserving (fun p : (t.Sample × ((Fin n → ℝ) × (Option (Fin n) → ℝ))) ×
        TileField (b * q) => ((p.1.1, p.2), p.1.2))
        (((t.law s ν).prod W).prod (tileGauss (b * q)))
        (((t.law s ν).prod (tileGauss (b * q))).prod W) := by
      have e1 := measurePreserving_prodAssoc (t.law s ν) W (tileGauss (b * q))
      have e2 := (MeasurePreserving.id (t.law s ν)).prod
        (Measure.measurePreserving_swap (μ := W) (ν := tileGauss (b * q)))
      have e3 := (measurePreserving_prodAssoc (t.law s ν) (tileGauss (b * q)) W).symm
      exact e3.comp (e2.comp e1)
    exact h1.comp h2
  have h3 := measurePreserving_pi (fun _ : Site m => (fullTile χ s Astar τ t ν n).prod
    (tileGauss (b * q))) (fun _ => fullTile χ s Astar τ t ν n) htile
  have h4 := (measurePreserving_arrowProdEquivProdArrow (FullSample t n) (TileField (b * q))
    (Site m) (fun _ => fullTile χ s Astar τ t ν n) (fun _ => tileGauss (b * q))).symm
  exact h3.comp h4

/-- The strengths of the completed law are nonnegative. -/
private theorem edgeInputs_fullStr {s : TileScale} {t : Tile b q} (h : t.IsTileLaw s) {τ : ℝ}
    (hτ : 0 ≤ τ) (hτ1 : τ ≤ 1) {n : ℕ} (kp : Bool) (θ : ℝ) (ω : FullSample t n) :
    0 ≤ fullStr s τ kp θ ω := by
  have h1 : 0 ≤ copyBeta τ n := div_nonneg (by linarith) (Nat.cast_nonneg n)
  have h2 := h.p_pos.le
  have h3 := h.late_nonneg.2
  unfold fullStr
  split_ifs <;> positivity

omit [NeZero b] [NeZero q] in
/-- The strength and the shift at a centre do not depend on the field of its tile. -/
private theorem edgeInputs_field_free (s : TileScale) (τ : ℝ) {t : Tile b q} {n : ℕ} (kp : Bool)
    (θ : ℝ) (ω : FullSample t n) (X : TileField (b * q)) :
    fullStr s τ kp θ (((ω.1.1, ω.1.2.1, X), ω.2) : FullSample t n) = fullStr s τ kp θ ω ∧
      fullShift kp θ (((ω.1.1, ω.1.2.1, X), ω.2) : FullSample t n) = fullShift kp θ ω := by
  constructor
  · simp only [fullStr]
  · simp only [fullShift]

end

/-! ### The aperture of one site over its Gaussian coordinate (§57) -/

/-- The Hamiltonian of a torus is symmetric. -/
private theorem edgeInputs_symm {L : ℕ} [NeZero L] (V : Site L → ℝ) :
    (torusHam L V)ᵀ = torusHam L V := by
  simpa [physHam] using physHam_symm (ncp := 0) (N := L) V (fun _ => 0) ∅ (fun _ => 0)

/-- The aperture of a contact is four times its strength times the imaginary part of the
inverse. -/
private theorem edgeInputs_alpha {L : ℕ} [NeZero L] {H : Matrix (Site L) (Site L) ℝ} (hH : Hᵀ = H)
    {D : Site L → ℝ} (hD : ∀ z, 0 ≤ D z) (E : ℝ) (x : Site L) :
    scatAlpha (scatMatrix H D E 0) x = 4 * (D x * (scatResolvent H D E 0 x x).im) := by
  have h1 : scatMatrix H D E 0 ∈ unitaryGroup (Site L) ℂ := by
    by_cases hu : IsUnit (scatArg H D E 0).det
    · exact scatMatrix_mem_unitaryGroup hH hD E hu
    · have h2 : scatMatrix H D E 0 = 1 := by
        unfold scatMatrix
        rw [scatResolvent_eq, Matrix.nonsing_inv_apply_not_isUnit _ hu]
        simp
      rw [h2]; exact one_mem _
  rw [scatAlpha_eq h1]
  have h3 : (scatMatrix H D E 0 - 1) x x =
      2 * Complex.I * (D x * scatResolvent H D E 0 x x) := by
    unfold scatMatrix
    rw [add_sub_cancel_left]
    simp only [Matrix.smul_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, smul_eq_mul]
    have h4 : ((Real.sqrt (D x) : ℝ) : ℂ) * (Real.sqrt (D x) : ℝ) = D x := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hD x)]
    linear_combination (2 * Complex.I * scatResolvent H D E 0 x x) * h4
  rw [h3]
  simp only [Complex.mul_re, Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat, Complex.I_re,
    Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

/-- The entries of the inverse of a measurable family of matrices are measurable. -/
private theorem edgeInputs_meas_inv {ι α : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace α]
    {F : α → Matrix ι ι ℂ} (hF : ∀ x y, Measurable fun r => F r x y) (i j : ι) :
    Measurable fun r => (F r)⁻¹ i j := by
  have hdet : ∀ G : α → Matrix ι ι ℂ, (∀ x y, Measurable fun r => G r x y) →
      Measurable fun r => (G r).det := fun G hG => by
    simp only [det_apply']
    exact Finset.measurable_sum _ fun σ _ =>
      measurable_const.mul (Finset.measurable_prod _ fun k _ => hG _ _)
  have e : (fun r => (F r)⁻¹ i j) =
      fun r => ((F r).det)⁻¹ * ((F r).updateRow j (Pi.single i 1)).det := by
    funext r
    rw [inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul, adjugate_apply]
  rw [e]
  refine (hdet F hF).inv.mul (hdet _ fun x y => ?_)
  rcases eq_or_ne x j with rfl | h
  · simp only [updateRow_self]
    exact measurable_const
  · simp only [updateRow_ne h]
    exact hF x y

/-- The mean of one diagonal entry of the inverse of a dissipative matrix over the Gaussian
coordinate at the same site, without a height: Fatou from the positive heights. Where the matrix is
singular the entry of the total inverse is zero. -/
private theorem edgeInputs_site {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℂ}
    (hA : Screen.Dissipative A) {M : ℝ} (hM : 0 < M) (j : ι) :
    Measurable (fun y : ℝ => ENNReal.ofReal
        (((A + diagonal (Pi.single j ((y / √M : ℝ) : ℂ)))⁻¹ j j).im)) ∧
      ∫⁻ y, ENNReal.ofReal (((A + diagonal (Pi.single j ((y / √M : ℝ) : ℂ)))⁻¹ j j).im)
        ∂gaussianReal 0 1 ≤ ENNReal.ofReal (√(Real.pi / 2) * √M) := by
  set B : ℝ → Matrix ι ι ℂ := fun y => A + diagonal (Pi.single j ((y / √M : ℝ) : ℂ)) with hB
  have hBm : ∀ v : ℝ, ∀ x z, Measurable fun y => (B y - (Complex.I * v) • 1) x z := fun v x z => by
    simp only [hB, Matrix.sub_apply, Matrix.add_apply]
    refine (measurable_const.add ?_).sub measurable_const
    by_cases h : x = z
    · subst h
      simp only [diagonal_apply_eq]
      by_cases hj : x = j
      · subst hj
        simp only [Pi.single_eq_same]
        exact Complex.measurable_ofReal.comp (measurable_id.div_const _)
      · simp only [Pi.single_eq_of_ne hj]
        exact measurable_const
    · simp only [diagonal_apply_ne _ h]
      exact measurable_const
  have hm : ∀ v : ℝ, Measurable fun y =>
      ENNReal.ofReal (((B y - (Complex.I * v) • 1)⁻¹ j j).im) := fun v =>
    (Complex.measurable_im.comp (edgeInputs_meas_inv (hBm v) j j)).ennreal_ofReal
  have h0 : ∀ y, B y - (Complex.I * ((0 : ℝ) : ℂ)) • 1 = B y := fun y => by simp
  have hm0 := hm 0
  simp only [h0] at hm0
  refine ⟨hm0, ?_⟩
  set v : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1) with hv
  have hv0 : ∀ n, 0 < v n := fun n => by positivity
  have hvt : Tendsto v atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hle : ∀ y, ENNReal.ofReal (((B y)⁻¹ j j).im) ≤
      liminf (fun n => ENNReal.ofReal (((B y - (Complex.I * v n) • 1)⁻¹ j j).im)) atTop := by
    intro y
    by_cases hu : IsUnit (B y).det
    · refine (Tendsto.liminf_eq ?_).ge
      have h1 : Tendsto (fun n => B y - (Complex.I * v n) • (1 : Matrix ι ι ℂ)) atTop
          (𝓝 (B y)) := by
        have h2 : Continuous fun r : ℝ => B y - (Complex.I * (r : ℂ)) • (1 : Matrix ι ι ℂ) := by
          fun_prop
        have h3 := (h2.tendsto 0).comp hvt
        rw [h0] at h3
        exact h3
      have h2 : ContinuousAt Ring.inverse (B y).det := by
        rw [Ring.inverse_eq_inv']
        exact continuousAt_inv₀ hu.ne_zero
      have h3 := (continuousAt_matrix_inv _ h2).tendsto.comp h1
      have h4 : Continuous fun G : Matrix ι ι ℂ => ENNReal.ofReal ((G j j).im) :=
        ENNReal.continuous_ofReal.comp (Complex.continuous_im.comp (continuous_id.matrix_elem j j))
      exact (h4.tendsto _).comp h3
    · rw [Matrix.nonsing_inv_apply_not_isUnit _ hu]
      simp
  calc ∫⁻ y, ENNReal.ofReal (((B y)⁻¹ j j).im) ∂gaussianReal 0 1
      ≤ ∫⁻ y, liminf (fun n => ENNReal.ofReal (((B y - (Complex.I * v n) • 1)⁻¹ j j).im)) atTop
          ∂gaussianReal 0 1 := lintegral_mono hle
    _ ≤ liminf (fun n => ∫⁻ y, ENNReal.ofReal (((B y - (Complex.I * v n) • 1)⁻¹ j j).im)
          ∂gaussianReal 0 1) atTop := lintegral_liminf_le fun n => hm (v n)
    _ ≤ liminf (fun _ : ℕ => ENNReal.ofReal (√(Real.pi / 2) * √M)) atTop :=
        liminf_le_liminf (Eventually.of_forall fun n => Screen.site_mean hA hM (hv0 n) j)
    _ = _ := liminf_const _

/-- A real symmetric matrix with nonnegative strengths is dissipative. -/
private theorem edgeInputs_diss {L : ℕ} [NeZero L] {H : Matrix (Site L) (Site L) ℝ} (hH : Hᵀ = H)
    {D : Site L → ℝ} (hD : ∀ z, 0 ≤ D z) (E : ℝ) : Screen.Dissipative (scatArg H D E 0) := by
  have h1 : (2 * Complex.I)⁻¹ • ((scatArg H D E 0)ᴴ - scatArg H D E 0) =
      diagonal fun z => ((D z : ℝ) : ℂ) := by
    have hsym : ∀ x y, H y x = H x y := fun x y => by
      rw [← Matrix.transpose_apply H, hH]
    ext x y
    simp only [scatArg, Matrix.smul_apply, Matrix.sub_apply, conjTranspose_apply, Matrix.map_apply,
      hsym x y, smul_eq_mul, star_sub, star_mul', Complex.star_def, Complex.conj_ofReal,
      Complex.conj_I, Complex.ofReal_zero, mul_zero, zero_mul, sub_zero]
    by_cases hxy : x = y
    · subst hxy
      simp only [diagonal_apply_eq, one_apply_eq, Complex.conj_ofReal, map_one]
      have hI : Complex.I ≠ 0 := Complex.I_ne_zero
      field_simp
      ring
    · simp [diagonal_apply_ne _ hxy, diagonal_apply_ne _ (Ne.symm hxy), one_apply_ne hxy,
        one_apply_ne (Ne.symm hxy)]
  unfold Screen.Dissipative
  rw [h1]
  exact PosSemidef.diagonal fun z => by simpa using hD z

/-- The aperture of a probe of strength `γ` at a site off the core, by integration over the Gaussian
coordinate of this site (§57), for every mask and all times. -/
theorem aperture_site {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) {b q m n : ℕ} [NeZero b] [NeZero q]
    [NeZero m] {s : TileScale} {A τ γ : ℝ} {t : Tile b q} {ν : Measure ℝ} (h : t.IsTileLaw s)
    (hν : IsProbabilityMeasure ν) (hR : ∀ᵐ y ∂ν, |y| ≤ s.R) (hA : 0 < A) (hτ : 0 ≤ τ) (hτ1 : τ ≤ 1)
    (hγ : 0 ≤ γ) (F : Finset (Site (b * m * q))) (x : Site (b * m * q)) (hx : x ∈ F)
    (hc : tilePos b q m x ∉ tileSquare b q s.rc) (Q : Finset (Site m)) (θ : Site m → ℝ) :
    ∫ ω, scatAlpha (maskState s τ t (probeStr γ F) Q θ ω) x ∂fullLaw χ s A τ t ν m n ≤
      6 * γ * Real.sqrt s.M := by
  classical
  have hγt : IsProbabilityMeasure (tileGauss (b * q)) := by unfold tileGauss; infer_instance
  have hl := Tile.law_isProbability h hν hR
  have hfl : IsProbabilityMeasure (fullLaw χ s A τ t ν m n) := by
    have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
    have := fun b => masked_shift_prob hχ A b
    unfold fullLaw fullTile; infer_instance
  have hM := h.M_pos
  have hs0 : 0 < √s.M := Real.sqrt_pos.2 hM
  set V : (Site m → FullSample t n) → Site (b * m * q) → ℝ := fun ω =>
    gluePot b q m s.M (fun c => (ω c).1.2.2) +
      atCentres b q m fun c => fullShift (decide (c ∈ Q)) (θ c) (ω c) with hV
  set D : (Site m → FullSample t n) → Site (b * m * q) → ℝ := fun ω =>
    atCentres b q m (fun c => fullStr s τ (decide (c ∈ Q)) (θ c) (ω c)) + probeStr γ F with hD
  have hxc : tilePos b q m x ≠ tileCtr b q := fun h' => hc (by
    rw [h']; simp [tileSquare])
  have hD0 : ∀ ω z, 0 ≤ D ω z := fun ω z => by
    simp only [hD, Pi.add_apply]
    refine add_nonneg ?_ ?_
    · unfold atCentres
      split_ifs
      · exact edgeInputs_fullStr h hτ hτ1 _ _ _
      · exact le_rfl
    · unfold probeStr
      split_ifs
      · exact hγ
      · exact le_rfl
  have hDx : ∀ ω, D ω x = γ := fun ω => by
    simp only [hD, Pi.add_apply, atCentres, hxc, ite_false, zero_add, probeStr, hx, ite_true]
  set f : (Site m → FullSample t n) → ℝ := fun ω =>
    (scatResolvent (torusHam (b * m * q) (V ω)) (D ω) s.E 0 x x).im with hf
  have hαf : ∀ ω, scatAlpha (maskState s τ t (probeStr γ F) Q θ ω) x = 4 * (γ * f ω) := fun ω => by
    have h1 := edgeInputs_alpha (edgeInputs_symm (V ω)) (hD0 ω) s.E x
    rw [hDx] at h1
    exact h1
  simp only [hαf]
  rw [integral_const_mul, integral_const_mul]
  set c₁ : ℝ := √(Real.pi / 2) * √s.M with hc₁
  have hc₁0 : 0 ≤ c₁ := by positivity
  have hmain : ∫ ω, f ω ∂fullLaw χ s A τ t ν m n ≤ c₁ := by
    by_cases hfi : Integrable f (fullLaw χ s A τ t ν m n)
    swap
    · rw [integral_undef hfi]; exact hc₁0
    rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hfi]
    refine (sub_le_self _ ENNReal.toReal_nonneg).trans (ENNReal.toReal_le_of_le_ofReal hc₁0 ?_)
    -- the field at the site of the probe is drawn again
    set U : Site m → Fin (b * q) × Fin (b * q) → Prop := fun c p =>
      c = tileOf b q m x ∧ p = tilePos b q m x with hU
    have hred := edgeInputs_full_redraw (m := m) hχ h hν hR A τ n U fun c p hp => by
      rw [hp.2]; exact hc
    set R : (Site m → FullSample t n) × (Site m → TileField (b * q)) → Site m → FullSample t n :=
      fun p c => ((((p.1 c).1.1, (p.1 c).1.2.1, fun i => if U c i then p.2 c i else
        (p.1 c).1.2.2 i), (p.1 c).2) : FullSample t n) with hRd
    have hfm : AEMeasurable (fun ω => ENNReal.ofReal (f ω)) (fullLaw χ s A τ t ν m n) :=
      hfi.aestronglyMeasurable.aemeasurable.ennreal_ofReal
    have hfm' := hfm
    rw [← hred.map_eq] at hfm'
    have hstep : ∫⁻ ω, ENNReal.ofReal (f ω) ∂fullLaw χ s A τ t ν m n =
        ∫⁻ ω, ∫⁻ G, ENNReal.ofReal (f (R (ω, G)))
          ∂(Measure.pi fun _ : Site m => tileGauss (b * q)) ∂fullLaw χ s A τ t ν m n := by
      have e1 := lintegral_map' hfm' hred.measurable.aemeasurable
      rw [hred.map_eq] at e1
      exact e1.trans (lintegral_prod (fun p => ENNReal.ofReal (f (R p)))
        (hfm'.comp_aemeasurable hred.measurable.aemeasurable))
    rw [hstep]
    have hin : ∀ ω, ∫⁻ G, ENNReal.ofReal (f (R (ω, G)))
        ∂(Measure.pi fun _ : Site m => tileGauss (b * q)) ≤ ENNReal.ofReal c₁ := fun ω => by
      set W : Site (b * m * q) → ℝ := fun z => if z = x then 0 else V ω z with hW
      have hsite := edgeInputs_site (edgeInputs_diss (edgeInputs_symm W) (hD0 ω) s.E) hM x
      have hfR : ∀ G, f (R (ω, G)) = ((scatArg (torusHam (b * m * q) W) (D ω) s.E 0 +
          diagonal (Pi.single x ((G (tileOf b q m x) (tilePos b q m x) / √s.M : ℝ) : ℂ)))⁻¹
            x x).im := fun G => by
        have e1 : D (R (ω, G)) = D ω := by
          simp only [hD, hRd, (edgeInputs_field_free _ _ _ _ _ _).1]
        have e2 : V (R (ω, G)) = fun z => if z = x then
            G (tileOf b q m x) (tilePos b q m x) / √s.M else V ω z := by
          funext z
          by_cases hz : z = x
          · subst hz
            rw [ite_eq_left rfl]
            simp only [hV, Pi.add_apply, atCentres, hxc, ite_false, add_zero, gluePot, hRd]
            rw [ite_eq_left (show U (tileOf b q m z) (tilePos b q m z) from ⟨rfl, rfl⟩)]
          · rw [ite_eq_right hz]
            simp only [hV, Pi.add_apply, gluePot, hRd, (edgeInputs_field_free s τ _ _ _ _).2]
            rw [ite_eq_right fun h' : U _ _ => hz (by
              rw [← masked_site_tile z, ← masked_site_tile x, h'.1, h'.2])]
        have e3 : scatArg (torusHam (b * m * q) (V (R (ω, G)))) (D ω) s.E 0 =
            scatArg (torusHam (b * m * q) W) (D ω) s.E 0 +
              diagonal (Pi.single x ((G (tileOf b q m x) (tilePos b q m x) / √s.M : ℝ) : ℂ)) := by
          rw [e2]
          ext y z
          simp only [scatArg, torusHam, Matrix.sub_apply, Matrix.add_apply, Matrix.map_apply]
          by_cases hyz : y = z
          · subst hyz
            simp only [diagonal_apply_eq, hW]
            by_cases hy : y = x
            · subst hy
              simp only [ite_true, Pi.single_eq_same]
              push_cast; ring
            · simp only [hy, ite_false, Pi.single_eq_of_ne hy]
              push_cast; ring
          · simp only [diagonal_apply_ne _ hyz]
            push_cast; ring
        simp only [hf, e1]
        rw [scatResolvent_eq, e3]
      simp only [hfR]
      have p1 := measurePreserving_eval (fun _ : Site m => tileGauss (b * q)) (tileOf b q m x)
      have p2 : MeasurePreserving (Function.eval (tilePos b q m x)) (tileGauss (b * q))
          (gaussianReal 0 1) :=
        measurePreserving_eval (fun _ : Fin (b * q) × Fin (b * q) => gaussianReal 0 1) _
      have p3 := (p2.comp p1).lintegral_comp hsite.1
      exact p3.trans_le hsite.2
    refine (lintegral_mono hin).trans ?_
    rw [lintegral_const, measure_univ, mul_one]
  have h4 : 4 * √(Real.pi / 2) ≤ 6 := by
    have h5 : √(Real.pi / 2) ≤ 3 / 2 := by
      rw [Real.sqrt_le_left (by norm_num)]
      linarith [Real.pi_lt_d2]
    linarith
  calc 4 * (γ * ∫ ω, f ω ∂fullLaw χ s A τ t ν m n) ≤ 4 * (γ * c₁) := by gcongr
    _ = 4 * √(Real.pi / 2) * (γ * √s.M) := by rw [hc₁]; ring
    _ ≤ 6 * (γ * √s.M) := by gcongr
    _ = 6 * γ * √s.M := by ring

/-! ### Elementary inequalities for the scales of §38 -/

/-- The least multiple of `P` above `X ≥ P` lies in `[X, 2X]`. -/
private theorem edgeInputs_ceil_range {X : ℝ} {P : ℕ} (hP : 0 < P) (hX : (P : ℝ) ≤ X) :
    X ≤ (P * ⌈X / P⌉₊ : ℕ) ∧ ((P * ⌈X / P⌉₊ : ℕ) : ℝ) ≤ 2 * X := by
  have hP' : (0 : ℝ) < P := by exact_mod_cast hP
  have h0 : 0 ≤ X / P := div_nonneg (hP'.le.trans hX) hP'.le
  have h1 := Nat.le_ceil (X / P)
  have h2 := Nat.ceil_lt_add_one h0
  have h3 : (P : ℝ) * (X / P) = X := by field_simp
  push_cast
  constructor
  · nlinarith
  · nlinarith

/-- The angular exponents: `w^{-600} ≤ K^{-401}` and `K^{401} ≤ w^{604}`. -/
private theorem edgeInputs_exponent_rows {K w : ℝ} (hK : (4 * Real.pi) ^ (4 : ℕ) ≤ K)
    (h2 : K ≤ 4 * Real.pi * w) :
    w ^ (-600 : ℝ) ≤ K ^ (-401 : ℝ) ∧ K ^ (401 : ℝ) ≤ w ^ (604 : ℝ) := by
  have hc : (12 : ℝ) ≤ 4 * Real.pi := by linarith [Real.pi_gt_three]
  set c := 4 * Real.pi with hcdef
  have hc0 : 0 < c := by linarith
  have hK0 : 0 < K := (by positivity : 0 < c ^ 4).trans_le hK
  have hw : K / c ≤ w := by rw [div_le_iff₀ hc0]; linarith
  have hKc : 0 < K / c := by positivity
  have hw0 : 0 < w := hKc.trans_le hw
  have hlc : 0 < Real.log c := Real.log_pos (by linarith)
  have hlK : 4 * Real.log c ≤ Real.log K := by
    have := Real.log_le_log (by positivity) hK
    rwa [Real.log_pow] at this
  have hlw : Real.log K - Real.log c ≤ Real.log w := by
    rw [← Real.log_div hK0.ne' hc0.ne']; exact Real.log_le_log hKc hw
  constructor
  · rw [Real.rpow_def_of_pos hw0, Real.rpow_def_of_pos hK0]
    exact Real.exp_le_exp.2 (by nlinarith)
  · rw [Real.rpow_def_of_pos hw0, Real.rpow_def_of_pos hK0]
    exact Real.exp_le_exp.2 (by nlinarith)

/-- The strength `e^{-u^{0.9}}` is eventually below every power. -/
private theorem edgeInputs_strength_small (C₀ : ℝ) : ∃ u₀ : ℝ, ∀ u : ℝ, u₀ ≤ u →
    4 * Real.exp (-u ^ (9 / 10 : ℝ)) ≤ u ^ (-C₀) := by
  have h1 := (isLittleO_exp_neg_mul_rpow_atTop (a := 1) one_pos (-C₀ / (9 / 10))).def
    (show (0 : ℝ) < 1 / 4 by norm_num)
  have h2 : Tendsto (fun u : ℝ => u ^ (9 / 10 : ℝ)) atTop atTop := tendsto_rpow_atTop (by norm_num)
  obtain ⟨u₀, h⟩ := eventually_atTop.1 ((h2.eventually h1).and (eventually_gt_atTop 0))
  refine ⟨u₀, fun u hu => ?_⟩
  obtain ⟨h3, h4⟩ := h u hu
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg (by positivity),
    ← Real.rpow_mul h4.le] at h3
  have h5 : (9 / 10 : ℝ) * (-C₀ / (9 / 10)) = -C₀ := by ring
  rw [h5, neg_one_mul] at h3
  linarith

/-- `1000 B₀ (T + log (10 N²)) ≤ C_* κ`. -/
private theorem edgeInputs_pass_length {B₀ CT CN κ N : ℝ} (hB : 0 ≤ B₀) (hκ : 4 ≤ κ) (h1 : 1 ≤ N)
    (h2 : N ≤ 2 * Real.exp (CN * κ)) :
    1000 * B₀ * (CT * κ + Real.log (10 * N ^ 2)) ≤ 1000 * B₀ * (CT + 2 * CN + 1) * κ := by
  have h3 : Real.log (10 * N ^ 2) ≤ (2 * CN + 1) * κ := by
    have h4 := Real.log_le_log (by linarith) h2
    rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp] at h4
    have h5 : Real.log 10 ≤ 3 * Real.log 2 + 1 / 4 := by
      have h6 : Real.log 10 = Real.log 8 + Real.log (5 / 4) := by
        rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
      have h7 : Real.log 8 = 3 * Real.log 2 := by
        rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num
      have h8 : Real.log (5 / 4) ≤ 5 / 4 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
      linarith
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    push_cast
    nlinarith [Real.log_two_lt_d9]
  calc _ ≤ 1000 * B₀ * (CT * κ + (2 * CN + 1) * κ) := by gcongr
    _ = _ := by ring

/-! ### The clock of §44 -/

/-- Proposition 29 [pr:decay], (54.1) [eq:finish], on the law of §44 for a tile that also has the
incident average (44.2) [eq:A3] and the screen of Lemma 28 [lem:screen], as §§57–59 need them for
the same law. -/
theorem edge_decay_tile {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) (B₀ ε₀ : ℝ) (hB₀ : 1 ≤ B₀)
    (hε : 0 < ε₀) :
    ∃ d₀ CT CN : ℝ, 0 < d₀ ∧ 1 ≤ CT ∧ 100 * (4 + CT) ≤ CN ∧
    ∀ D ξ L₀ η a₀ : ℝ, 200 * B₀ + 20 < D → 0 < ξ → 0 < η → η ≤ 1 / 2 → 1 < a₀ →
    ∃ Bch CΘ C₀ K₀ : ℝ, 0 < Bch ∧ 0 < C₀ ∧
    ∀ M E : ℝ, 1 < M → 4 - d₀ ≤ E → E ≤ 4 → K₀ ≤ edgeScale M E →
    ∀ (P m : ℕ) [NeZero P] [NeZero m], IsPitch M P → m = ⌈Real.exp (CN * edgeScale M E) / P⌉₊ →
    let T := CT * edgeScale M E
    let u := edgeU M E
    let s := edgeTile M E η a₀ Bch CΘ C₀
    let Astar := u ^ (-C₀)
    let τ := edgeTau B₀ T (P * m)
    ∃ t : Tile P 1, t.IsTileLaw s ∧
      (∀ n : ℕ, 1 ≤ n → LocalIncident χ s Astar τ ξ (u ^ (-600 : ℝ)) (u ^ (604 : ℝ))
        (((P * m : ℕ) : ℝ) ^ (-D)) t n) ∧
      (∀ (ν : Measure ℝ) (n : ℕ), IsCentralShift 3 Astar s.p s.R ν → 1 ≤ n →
        ScreenBounds (tileSites χ s Astar τ t ν m n) (Set.range (centreSite P 1 m)) P
          (edgeMesh M E) (edgeP M E) η L₀ (((P * m : ℕ) : ℝ) ^ (-L₀))) ∧
      ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
        (tileRemoval χ s Astar τ t (cutShift χ Astar s.p τ n s.R) m n).energy T ≤ ε₀ := by
  obtain ⟨d₀, Cin, Cbox, Cst, hd₀, hd₁, hCin, hCbox, hCst, H1⟩ := tile_initial hχ
  obtain ⟨CT, CN, hCT, hCN, H3⟩ := removal_decay hχ Cin Cbox Cst ε₀ hCin hCbox hCst hε
  refine ⟨d₀, CT, CN, hd₀, hCT, hCN, fun D ξ L₀ η a₀ hD hξ hη hη2 ha₀ => ?_⟩
  obtain ⟨K₃, H3⟩ := H3 CN le_rfl
  obtain ⟨K₂, H2⟩ := edge_inputs hχ CT CN B₀ hCT hCN hB₀
  obtain ⟨Bch, CΘ, C₀, K₁, hBch, hC₀, H1⟩ := H1 CT CN (1000 * B₀ * (CT + 2 * CN + 1)) D ξ L₀ η a₀
    hCT hCN (by nlinarith) hξ hη hη2 ha₀
  obtain ⟨u₀, hu₀⟩ := edgeInputs_strength_small C₀
  refine ⟨Bch, CΘ, C₀, max (max K₁ K₂) (max K₃ (4 * Real.pi * max u₀ 2)), hBch, hC₀,
    fun M E hM hE hE4 hK P m _ _ hP hm => ?_⟩
  intro T u s Astar τ
  have hπ := Real.pi_gt_three
  have hK1 := ((le_max_left _ _).trans (le_max_left _ _)).trans hK
  have hK2 := ((le_max_right _ _).trans (le_max_left _ _)).trans hK
  have hK3 := ((le_max_left _ _).trans (le_max_right _ _)).trans hK
  have hK4 := ((le_max_right _ _).trans (le_max_right _ _)).trans hK
  obtain ⟨t, ht, H1⟩ := H1 M E hM hE hE4 hK1 P m hP hm
  set K := edgeScale M E with hKdef
  have hKu : K ≤ 4 * Real.pi * edgeU M E := by
    have hE' : |E| = E := abs_of_nonneg (by linarith)
    have h0 : 0 ≤ M * (4 - E) := mul_nonneg (by linarith) (by linarith)
    have : 4 * Real.pi * edgeU M E = 4 * Real.pi * (M * (4 - E)) + Real.log M := by
      unfold edgeU; rw [hE']; field_simp
    rw [this, hKdef]; unfold edgeScale; rw [hE']; nlinarith
  have hu : max u₀ 2 ≤ edgeU M E := le_of_mul_le_mul_left (hK4.trans hKu) (by positivity)
  have hu1 : u₀ ≤ edgeU M E := (le_max_left _ _).trans hu
  have hu2 : 2 ≤ edgeU M E := (le_max_right _ _).trans hu
  have hK8 : 8 ≤ K := by
    have : (2 : ℝ) ≤ max u₀ 2 := le_max_right _ _
    nlinarith
  have hA : 0 < Astar := Real.rpow_pos_of_pos (by linarith) _
  have hsm : 4 * s.p ≤ Astar := hu₀ _ hu1
  have hsR : s.R = edgeU M E ^ 3 * Astar := by simp only [s, Astar, u, edgeTile]
  have hR : 4 * Astar ≤ s.R := by
    have : (4 : ℝ) ≤ edgeU M E ^ 3 := by
      calc (4 : ℝ) ≤ 2 ^ 3 := by norm_num
        _ ≤ _ := by gcongr
    rw [hsR]
    gcongr
  have hP0 : (0 : ℝ) < P := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne P)
  have hm0 : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  have hN1 : (1 : ℝ) ≤ ((P * m : ℕ) : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (P * m))
  obtain ⟨n₀, H3⟩ := H3 K hK3 (P * m) s.p Astar τ
  have hτdef : τ = Real.exp (-(1000 * B₀ * (CT * K + Real.log (10 * ((P * m : ℕ) : ℝ) ^ 2)))) := by
    simp only [τ, T, K, edgeTau]
  have hτ2 : τ ≤ Real.exp (-(2 * (CT * K))) := by
    rw [hτdef]
    refine Real.exp_le_exp.2 (neg_le_neg ?_)
    have h1 : 0 ≤ Real.log (10 * ((P * m : ℕ) : ℝ) ^ 2) := Real.log_nonneg (by nlinarith)
    have h2 : 0 ≤ CT * K := by nlinarith
    nlinarith
  have hτ1 : τ ≤ 1 := hτ2.trans (Real.exp_le_one_iff.2 (by nlinarith))
  have hτ0 : Real.exp (-(1000 * B₀ * (CT + 2 * CN + 1) * K)) ≤ τ := by
    rw [hτdef]
    refine Real.exp_le_exp.2 (neg_le_neg ?_)
    -- the size of the torus is at most `2 e^{C_N K}`
    have hN : ((P * m : ℕ) : ℝ) ≤ 2 * Real.exp (CN * K) := by
      refine (hm ▸ edgeInputs_ceil_range (Nat.pos_of_ne_zero (NeZero.ne P)) ?_).2
      have h1 := (abs_le.1 hP.2).2
      have hsq : Real.sqrt M ≤ Real.exp (K / 2) := by
        rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (by linarith)]
        refine Real.exp_le_exp.2 ?_
        have hE' : |E| = E := abs_of_nonneg (by linarith)
        have h0 : 0 ≤ M * (4 - E) := mul_nonneg (by linarith) (by linarith)
        rw [hKdef]; unfold edgeScale; rw [hE']; linarith
      have h2 : (1 : ℝ) ≤ Real.exp (K / 2) := Real.one_le_exp (by linarith)
      have h3 : (102 : ℝ) ≤ Real.exp (13 * K) := by linarith [Real.add_one_le_exp (13 * K)]
      calc (P : ℝ) ≤ 102 * Real.exp (K / 2) := by linarith
        _ ≤ Real.exp (13 * K) * Real.exp (K / 2) := by gcongr
        _ = Real.exp (13 * K + K / 2) := (Real.exp_add _ _).symm
        _ ≤ _ := Real.exp_le_exp.2 (by nlinarith)
    have h1 : Real.log (10 * ((P * m : ℕ) : ℝ) ^ 2) ≤ (2 * CN + 1) * K := by
      have h2 := Real.log_le_log (by linarith) hN
      rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp] at h2
      have h3 : Real.log 10 ≤ 4 * Real.log 2 := by
        rw [← Real.log_rpow (by norm_num)]
        exact Real.log_le_log (by norm_num) (by norm_num)
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
      push_cast at h2 ⊢
      nlinarith [Real.log_two_lt_d9]
    calc 1000 * B₀ * (CT * K + Real.log (10 * ((P * m : ℕ) : ℝ) ^ 2))
        ≤ 1000 * B₀ * (CT * K + (2 * CN + 1) * K) := by gcongr
      _ = _ := by ring
  refine ⟨t, ht, fun n hn => (H1 τ hτ0 hτ2 n hn).1,
    fun ν n hν hn => ((H1 τ hτ0 hτ2 n hn).2 ν hν).2, ?_⟩
  refine ⟨max n₀ 1, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := (le_max_right _ _).trans hn
  have hν := cutShift_isCentralShift hχ (A := Astar) (σ := s.p) (τ := τ) (R := s.R) (n := n)
    (Real.exp_pos _) hsm (Real.exp_pos _) hτ1 hn1 hR
  obtain ⟨hinc, H1⟩ := H1 τ hτ0 hτ2 n hn1
  obtain ⟨htb, -⟩ := H1 _ hν
  exact H3 _ rfl rfl rfl rfl ((le_max_left _ _).trans hn)
    (H2 M E hM (by linarith) hE4 hK2 Cin Cbox Cst D ξ η a₀ Bch CΘ C₀ P m n hP hm hD hξ hn1 t _ ht hν
      hinc htb)

/-! ### The completed law (59.5) [eq:C37] -/

/-- The fields of `FeedbackInputs` from the energy, the probes, the incident average and the strip
bounds. -/
private theorem edgeInputs_feedback {b q m n : ℕ} [NeZero b] [NeZero q]
    [NeZero m] {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) {s : TileScale} {A τ : ℝ} {t : Tile b q}
    {ν : Measure ℝ} (h : t.IsTileLaw s) (hp : s.p' = 0) (hν : IsProbabilityMeasure ν)
    (hR : ∀ᵐ y ∂ν, |y| ≤ s.R) (hA : 0 < A) (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hn : 1 ≤ n)
    {B₀ ε₀ ξ D K T S γ : ℝ} {i j : Site (b * m * q)} (hT : 0 ≤ T)
    (henergy : (tileRemoval χ s A τ t ν m n).energy T ≤ ε₀)
    (hprobes : ∀ F : Finset (Site (b * m * q)), F ⊆ {i, j} → ∀ x ∈ F,
      ∫ ω, scatAlpha (maskState s τ t (probeStr γ F) Finset.univ (fun _ => T) ω) x
        ∂fullLaw χ s A τ t ν m n ≤ ((b * m : ℕ) : ℝ) ^ (-1 : ℝ))
    (hinc : LocalIncident χ s A τ ξ (K ^ (-401 : ℝ)) (K ^ (401 : ℝ))
      (((b * m : ℕ) : ℝ) ^ (-D)) t n)
    (hs : StripBounds χ s A τ t ν m n B₀ T S γ i j) :
    FeedbackInputs χ s A τ t ν m n B₀ ε₀ ξ D K T S γ i j where
  energy c := by
    rw [contact_energy hχ h hp hν hR hA hτ hτ1 hn hT c]
    exact mul_le_mul_of_nonneg_left henergy (by positivity)
  probes := hprobes
  incident := hinc
  outer := hs.outer
  copies := hs.copies

/-- For one site per unit the distance in units is the distance `d_∞` on the torus of the screen
of Lemma 28 [lem:screen]. -/
private theorem edgeInputs_unitDist_one {b m : ℕ} [NeZero b] [NeZero m] (x y : Site (b * m * 1)) :
    unitDist x y = Anderson2D.torusDist x y := by
  have e : torusDist x y = Anderson2D.torusDist x y := by
    simp only [torusDist, cyclicDist, Anderson2D.torusDist, Anderson2D.cyclicDist]
  simp only [unitDist, Nat.cast_one, div_one, e]

/-- (59.5) [eq:C37] on the completed law of §44, for two probes of strength `N⁻²` off the cores. -/
theorem edge_complete {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) (B₀ : ℝ) (hB₀ : 1 ≤ B₀) :
    ∃ d₀ CT CN Cout : ℝ, 0 < d₀ ∧ 1 ≤ CT ∧ 100 * (4 + CT) ≤ CN ∧ 0 < Cout ∧
    ∀ ξ η a₀ : ℝ, 0 < ξ → 0 < η → η ≤ 1 / 2 → 1 < a₀ →
    ∃ Bch CΘ C₀ K₀ : ℝ, 0 < Bch ∧ 0 < C₀ ∧
    ∀ M E : ℝ, 1 < M → 4 - d₀ ≤ E → E ≤ 4 → K₀ ≤ edgeScale M E →
    ∀ (P m : ℕ) [NeZero P] [NeZero m], IsPitch M P → m = ⌈Real.exp (CN * edgeScale M E) / P⌉₊ →
    let s := edgeTile M E η a₀ Bch CΘ C₀
    let Astar := edgeU M E ^ (-C₀)
    let τ := edgeTau B₀ (CT * edgeScale M E) (P * m)
    let N : ℝ := (P * m : ℕ)
    ∃ t : Tile P 1, t.IsTileLaw s ∧ ∃ n₀ : ℕ, ∀ (n : ℕ) (i j : Site (P * m * 1)), n₀ ≤ n →
      tilePos P 1 m i ∉ tileSquare P 1 s.rc → tilePos P 1 m j ∉ tileSquare P 1 s.rc →
      N / 20 ≤ unitDist i j →
      ∫ ω, ‖maskState s τ t (probeStr (N ^ (-2 : ℝ)) {i, j}) ∅ (fun _ => 0) ω i j‖ ^ (1 / 2 : ℝ)
          ∂fullLaw χ s Astar τ t (cutShift χ Astar s.p τ n s.R) m n ≤ Cout * N ^ (-(B₀ + 1)) := by
  obtain ⟨ε₀, Cout, hε, hCout, HF⟩ := feedback hχ B₀ hB₀
  obtain ⟨d₀, CT, CN, hd₀, hCT, hCN, HD⟩ := edge_decay_tile hχ B₀ ε₀ hB₀ hε
  refine ⟨min d₀ 1, CT, CN, Cout, lt_min hd₀ one_pos, hCT, hCN, hCout,
    fun ξ η a₀ hξ hη hη' ha₀ => ?_⟩
  have hπ := Real.pi_gt_three
  have hCN5 : 500 ≤ CN := by linarith
  set Df : ℝ := 200 * B₀ + 21 with hDf
  obtain ⟨K₁, HF⟩ := HF CT CN (1000 * B₀ * (CT + 2 * CN + 1)) ξ Df hCT hCN hξ (by linarith)
  obtain ⟨L, K₂, hL, HS⟩ := strip_bounds hχ B₀ CT CN (1 / 2) hB₀ hCT hCN (by norm_num)
  obtain ⟨Bch, CΘ, C₀, K₃, hBch, hC₀, HD⟩ := HD Df ξ L η a₀ (by linarith) hξ hη hη' ha₀
  obtain ⟨u₀, hsm⟩ := edgeInputs_strength_small C₀
  set X : ℝ := 2 * 10 ^ 4 * (B₀ + 1) * ((CN + 1) * (4 * Real.pi)) with hX
  refine ⟨Bch, CΘ, C₀, max (max K₁ (max K₂ K₃)) (4 * Real.pi * max u₀ (max X ((4 * Real.pi) ^ 4))),
    hBch, hC₀, fun M E hM hE hE4 hK P m _ _ hP hm => ?_⟩
  intro s Astar τ N
  set K := edgeScale M E with hKdef
  set u := edgeU M E with hudef
  have hX0 : 0 ≤ X := by positivity
  have hK1 : K₁ ≤ K := ((le_max_left _ _).trans (le_max_left _ _)).trans hK
  have hK2 : K₂ ≤ K :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _))).trans hK
  have hK3 : K₃ ≤ K :=
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _))).trans hK
  have hK4 := (le_max_right _ _).trans hK
  have hdE : 4 - d₀ ≤ E := by linarith [min_le_left d₀ 1]
  have hE3 : 3 ≤ E := by linarith [min_le_right d₀ 1]
  have hE0 : |E| = E := abs_of_nonneg (by linarith)
  have hM0 : 0 < M := by linarith
  have h0 : 0 ≤ M * (4 - E) := mul_nonneg hM0.le (by linarith)
  have hlM : 0 < Real.log M := Real.log_pos hM
  have hKe : K = M * (4 - E) + Real.log M := by rw [hKdef]; unfold edgeScale; rw [hE0]
  have hue : u = M * (4 - E) + Real.log M / (4 * Real.pi) := by rw [hudef]; unfold edgeU; rw [hE0]
  have huK : u ≤ K := by
    have : Real.log M / (4 * Real.pi) ≤ Real.log M := div_le_self hlM.le (by linarith)
    rw [hKe, hue]; linarith
  have hKu : K ≤ 4 * Real.pi * u := by
    have : 4 * Real.pi * u = 4 * Real.pi * (M * (4 - E)) + Real.log M := by
      rw [hue]; field_simp
    rw [this, hKe]; nlinarith
  have hu : max u₀ (max X ((4 * Real.pi) ^ 4)) ≤ u :=
    le_of_mul_le_mul_left (hK4.trans hKu) (by positivity)
  simp only [max_le_iff] at hu
  obtain ⟨hu0, huX, huπ⟩ := hu
  have h12 : (12 : ℝ) ^ 4 ≤ (4 * Real.pi) ^ 4 := by gcongr; linarith
  have hu100 : 100 ≤ u := by linarith [show (100 : ℝ) ≤ 12 ^ 4 by norm_num]
  have hKone : 100 ≤ K := by linarith
  have hu00 : 0 < u := by linarith
  -- the side of the torus
  have hP0 : 0 < P := Nat.pos_of_ne_zero (NeZero.ne P)
  have hMK : Real.sqrt M ≤ Real.exp (K / 2) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hM0]
    refine Real.exp_le_exp.2 ?_
    linarith
  have hPK : (P : ℝ) ≤ Real.exp (14 * K) := by
    have h1 := (abs_le.1 hP.2).2
    have h2 : (1 : ℝ) ≤ Real.exp (K / 2) := Real.one_le_exp (by linarith)
    have h3 : (102 : ℝ) ≤ Real.exp (13 * K) := by linarith [Real.add_one_le_exp (13 * K)]
    calc (P : ℝ) ≤ 102 * Real.exp (K / 2) := by linarith
      _ ≤ Real.exp (13 * K) * Real.exp (K / 2) := by gcongr
      _ = Real.exp (13 * K + K / 2) := (Real.exp_add _ _).symm
      _ ≤ _ := Real.exp_le_exp.2 (by linarith)
  have hCK : 500 * K ≤ CN * K := mul_le_mul_of_nonneg_right hCN5 (by linarith)
  have hNN := edgeInputs_ceil_range hP0 (hPK.trans (Real.exp_le_exp.2 (by linarith)) :
    (P : ℝ) ≤ Real.exp (CN * K))
  rw [← hm] at hNN
  have hN1 : Real.exp (CN * K) ≤ N := hNN.1
  have hN2 : N ≤ 2 * Real.exp (CN * K) := hNN.2
  have hN500 : Real.exp (500 * K) ≤ N := (Real.exp_le_exp.2 hCK).trans hN1
  have hNone : 1 ≤ N := (Real.one_le_exp (by linarith)).trans hN500
  have hN0 : 0 < N := by linarith
  have hlogN : Real.log N ≤ (CN + 1) * K := by
    have h1 := Real.log_le_log hN0 hN2
    rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp] at h1
    linarith [Real.log_two_lt_d9]
  have hMN : M ≤ N := by
    calc M = Real.exp (Real.log M) := (Real.exp_log hM0).symm
      _ ≤ Real.exp (500 * K) := Real.exp_le_exp.2 (by linarith)
      _ ≤ N := hN500
  have hb : (P : ℝ) ≤ N ^ (1 / 4 : ℝ) := by
    calc (P : ℝ) ≤ Real.exp (14 * K) := hPK
      _ ≤ Real.exp (500 * K) ^ (1 / 4 : ℝ) := by
          rw [← Real.exp_mul]; exact Real.exp_le_exp.2 (by linarith)
      _ ≤ _ := Real.rpow_le_rpow (Real.exp_pos _).le hN500 (by norm_num)
  -- the class of the central shifts
  have hA : 0 < Astar := Real.rpow_pos_of_pos hu00 _
  have hsm' : 4 * s.p ≤ Astar := hsm u hu0
  have hsR : s.R = u ^ 3 * Astar := by simp only [s, Astar, hudef, edgeTile]
  have hsp' : s.p' = 0 := by simp only [s, edgeTile]
  have hA1 : Astar ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
  have hR4 : 4 * Astar ≤ s.R := by
    have : (4 : ℝ) ≤ u ^ 3 := by
      calc (4 : ℝ) ≤ 100 ^ 3 := by norm_num
        _ ≤ _ := by gcongr
    rw [hsR]; gcongr
  have hRK : s.R ≤ K ^ 3 := by
    calc s.R ≤ u ^ 3 * 1 := by rw [hsR]; gcongr
      _ ≤ K ^ 3 := by rw [mul_one]; gcongr
  have hRA : 2 * 10 ^ 4 * (B₀ + 1) * Real.log N ≤ s.R / Astar := by
    rw [hsR, mul_div_assoc, div_self hA.ne', mul_one]
    calc 2 * 10 ^ 4 * (B₀ + 1) * Real.log N
        ≤ 2 * 10 ^ 4 * (B₀ + 1) * ((CN + 1) * (4 * Real.pi * u)) := by
          gcongr; exact hlogN.trans (by gcongr)
      _ = X * u := by rw [hX]; ring
      _ ≤ u * u := by gcongr
      _ ≤ u * u * u := le_mul_of_one_le_right (by positivity) (by linarith)
      _ = u ^ 3 := by ring
  have hpK : Real.exp (-K) ≤ s.p := by
    have hsp : s.p = Real.exp (-u ^ (9 / 10 : ℝ)) := by simp only [s, hudef, edgeTile, edgeP]
    rw [hsp]
    refine Real.exp_le_exp.2 (neg_le_neg ?_)
    calc u ^ (9 / 10 : ℝ) ≤ u ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      _ = u := Real.rpow_one u
      _ ≤ K := huK
  set S : ℝ := 1000 * B₀ * (CT * K + Real.log (10 * N ^ 2)) with hS
  have hτS : τ = Real.exp (-S) := by simp only [τ, S, N, hKdef, edgeTau]
  have hS0 : 0 ≤ S := by
    have h1 : 0 ≤ Real.log (10 * N ^ 2) := Real.log_nonneg (by nlinarith)
    positivity
  have hSK : S ≤ 1000 * B₀ * (CT + 2 * CN + 1) * K :=
    edgeInputs_pass_length (by linarith) (by linarith) hNone hN2
  have hτ1 : τ ≤ 1 := by rw [hτS]; exact Real.exp_le_one_iff.2 (neg_nonpos.2 hS0)
  have hτ0 : 0 < τ := by rw [hτS]; exact Real.exp_pos _
  obtain ⟨n₁, HF⟩ := HF K hK1 P m 1 s Astar S hN1 hN2 hb hsm' hsp' le_rfl hSK
  obtain ⟨n₂, HS⟩ := HS K hK2 P m 1 s Astar S hN1 hN2 hb
    (by rw [Nat.cast_one]; exact Real.one_le_rpow hNone (by norm_num))
    (by rw [show (2 : ℝ) * (1 / 2) = 1 by norm_num, Real.rpow_one]; exact hMN)
    hpK hsm' hsp' hRK hRA hS0
  rw [← hτS] at HF HS
  obtain ⟨t, ht, hinc, hscr, n₃, hdec⟩ := HD M E hM hdE hE4 hK3 P m hP hm
  refine ⟨t, ht, max (max n₁ n₂) (max n₃ 1), fun n i j hn hi hj hij => ?_⟩
  simp only [max_le_iff] at hn
  obtain ⟨⟨hn1, hn2⟩, hn3, hn4⟩ := hn
  have hν := cutShift_isCentralShift hχ (A := Astar) (σ := s.p) (τ := τ) (R := s.R) (n := n)
    (Real.exp_pos _) hsm' hτ0 hτ1 hn4 hR4
  have hunit : ∀ x y : Site (P * m * 1), N ^ (1 / 20 : ℝ) ≤ unitDist x y →
      ∫ w, ‖startProbe s t m x y w x y‖ ^ 2 ∂startLaw s t (cutShift χ Astar s.p τ n s.R) m ≤
        N ^ (-L) := by
    intro x y hxy
    have h3 : ((P * m * 1 : ℕ) : ℝ) = N := by rw [mul_one]
    have h1 := ((hscr _ n hν hn4).probes x y ((congrArg (fun r : ℝ => r ^ (1 / 20 : ℝ)) h3).le.trans
      (hxy.trans_eq (edgeInputs_unitDist_one x y)))).trans_eq
      (congrArg (fun r : ℝ => r ^ (-L)) h3)
    refine le_trans (le_of_eq ?_) h1
    refine integral_congr_ae ((startProbe_ae ht hsp' x y).mono fun w hw => ?_)
    exact congrArg (fun G : Matrix (Site (P * m * 1)) (Site (P * m * 1)) ℂ => ‖G x y‖ ^ 2) hw
  have hstrip := HS t _ n i j hn2 ht hν.prob hν.support hij hunit
  have hprobes : ∀ F : Finset (Site (P * m * 1)), F ⊆ {i, j} → ∀ x ∈ F,
      ∫ ω, scatAlpha (maskState s τ t (probeStr (N ^ (-2 : ℝ)) F) Finset.univ
        (fun _ => CT * K) ω) x ∂fullLaw χ s Astar τ t (cutShift χ Astar s.p τ n s.R) m n ≤
          N ^ (-1 : ℝ) := by
    intro F hF x hx
    have hxc : tilePos P 1 m x ∉ tileSquare P 1 s.rc := by
      rcases Finset.mem_insert.1 (hF hx) with h | h
      · rw [h]; exact hi
      · rw [Finset.mem_singleton.1 h]; exact hj
    refine (aperture_site hχ (n := n) ht hν.prob hν.support hA hτ0.le hτ1 (γ := N ^ (-2 : ℝ))
      (by positivity) F x hx hxc _ _).trans ?_
    have h6 : 6 * Real.sqrt M ≤ N := by
      have h2 : (6 : ℝ) ≤ Real.exp (K / 2) := by linarith [Real.add_one_le_exp (K / 2)]
      calc 6 * Real.sqrt M ≤ Real.exp (K / 2) * Real.exp (K / 2) := by gcongr
        _ = Real.exp K := by rw [← Real.exp_add]; ring_nf
        _ ≤ Real.exp (500 * K) := Real.exp_le_exp.2 (by linarith)
        _ ≤ N := hN500
    have hsM : s.M = M := by simp only [s, edgeTile]
    rw [hsM]
    calc 6 * N ^ (-2 : ℝ) * Real.sqrt M = N ^ (-2 : ℝ) * (6 * Real.sqrt M) := by ring
      _ ≤ N ^ (-2 : ℝ) * N := by gcongr
      _ = N ^ (-1 : ℝ) := by
          nth_rewrite 2 [← Real.rpow_one N]
          rw [← Real.rpow_add hN0]; norm_num
  obtain ⟨hr1, hr2⟩ := edgeInputs_exponent_rows (huπ.trans huK) hKu
  have hinc' : LocalIncident χ s Astar τ ξ (K ^ (-401 : ℝ)) (K ^ (401 : ℝ)) (N ^ (-Df)) t n :=
    LocalIncident.mono hχ ht hA hτ0 hτ1 hξ hr1 hr2 le_rfl (hinc n hn4)
  exact HF t _ n i j hn1 ht hν.prob hν.support hi hj hij
    (edgeInputs_feedback hχ ht hsp' hν.prob hν.support hA hτ0 hτ1 hn4 (by positivity)
      (hdec n hn3) hprobes hinc' hstrip)

end AndersonEdge
