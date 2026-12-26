module

public import AndersonEdge.Shift.TwoProbe

/-!
# The good event of the pure law

The two inputs of §63.1 [ss:localize:1] and the entries (63.4) [disp:localize:4] as one event: the
pencil and its inverse are bounded, and the far entries of the inverse without probes are small. For
the mixed law only the inverse is bounded.
-/

@[expose] public section

open MeasureTheory
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace AndersonEdge

open Anderson2D.Transmission Anderson2D.Sampling

section

variable {b q : ℕ} [NeZero b] [NeZero q]

/-- The bound `Γ` of the inverse at time zero, the second input of §63.1 [ss:localize:1]; the sites
off the lattice of units can be eliminated. -/
structure CapGood (s : TileScale) (t : Tile b q) (m : ℕ) [NeZero m] (Γ : ℝ)
    (w : Site m → t.Sample) : Prop where
  /-- The block off the lattice of units is invertible. -/
  off : IsUnit (offBlock (contactSite (b * m) q) s.E (startHam s t m w)).det
  /-- The pencil is invertible. -/
  unit : IsUnit (scatArg (startHam s t m w) (atCentres b q m (startStr s w)) s.E 0).det
  /-- The inverse is at most `Γ`. -/
  inv : ‖scatResolvent (startHam s t m w) (atCentres b q m (startStr s w)) s.E 0‖ ≤ Γ

/-- The event on which §63.3 [ss:localize:3] works for the pure law: the bounds `Γ` of the pencil
and of its inverse, and the bound `ε` of the entries of the inverse from the distance `r` on,
(63.4) [disp:localize:4]. -/
structure BareGood (s : TileScale) (t : Tile b q) (m : ℕ) [NeZero m] (Γ ε r : ℝ)
    (w : Site m → t.Sample) : Prop extends CapGood s t m Γ w where
  /-- The pencil is at most `Γ`. -/
  arg : ‖scatArg (startHam s t m w) (atCentres b q m (startStr s w)) s.E 0‖ ≤ Γ
  /-- The far entries of the inverse are at most `ε`. -/
  far : ∀ x y : Site (b * m * q), r ≤ unitDist x y →
    ‖scatResolvent (startHam s t m w) (atCentres b q m (startStr s w)) s.E 0 x y‖ ≤ ε

end

/-! ### The pencil -/

section Pencil

variable {N : ℕ} [NeZero N]

/-- The hopping on the torus has norm at most four. -/
private lemma bareEvent_hop_norm : ‖Anderson2D.hopping N‖ ≤ 4 := by
  have h1le : ‖(1 : Matrix (Site N) (Site N) ℂ)‖ ≤ 1 := by
    rw [← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).2 fun _ => by simp
  have key : ∀ e : Site N,
      ‖(Matrix.of fun x y : Site N => if y = x + e then (1 : ℂ) else 0)‖ ≤ 1 := by
    intro e
    set M : Matrix (Site N) (Site N) ℂ := Matrix.of fun x y => if y = x + e then (1 : ℂ) else 0
    have h1 : M * star M = 1 := by
      ext x z
      rw [Matrix.mul_apply, Finset.sum_eq_single (x + e)]
      · by_cases h : x = z
        · subst h
          simp [M]
        · simp [M, h]
      · intro y _ hy
        simp [M, hy]
      · simp
    have h2 : ‖M‖ * ‖M‖ ≤ 1 := by
      rw [← CStarRing.norm_self_mul_star, h1]
      exact h1le
    nlinarith [norm_nonneg M]
  have e : Anderson2D.hopping N =
      (Matrix.of fun x y : Site N => if y = x + (1, 0) then (1 : ℂ) else 0)
      + (Matrix.of fun x y : Site N => if y = x + -(1, 0) then (1 : ℂ) else 0)
      + (Matrix.of fun x y : Site N => if y = x + (0, 1) then (1 : ℂ) else 0)
      + (Matrix.of fun x y : Site N => if y = x + -(0, 1) then (1 : ℂ) else 0) := by
    ext x y
    simp only [Anderson2D.hopping, Matrix.of_apply, Matrix.add_apply, sub_eq_add_neg]
  rw [e]
  refine norm_add₄_le.trans ?_
  linarith [key (1, 0), key (-(1, 0)), key (0, 1), key (-(0, 1))]

/-- The complex Hamiltonian on the torus is the hopping plus the potential. -/
private lemma bareEvent_ham (v : Site N → ℝ) :
    (torusHam N v).map (fun t => (t : ℂ)) =
      Anderson2D.hopping N + Matrix.diagonal fun x => (v x : ℂ) := by
  ext y z
  simp only [torusHam, Matrix.map_apply, Matrix.add_apply, Matrix.diagonal_apply]
  have h1 : (((Anderson2D.hopping N y z).re : ℝ) : ℂ) = Anderson2D.hopping N y z := by
    simp only [Anderson2D.hopping, Matrix.of_apply]
    split_ifs <;> simp
  split_ifs <;> simp [h1]

/-- The pencil is the hopping plus a diagonal matrix. -/
private lemma bareEvent_arg (v a : Site N → ℝ) (E : ℝ) :
    scatArg (torusHam N v) a E 0 = Anderson2D.hopping N +
      Matrix.diagonal fun x => ((v x - E : ℝ) : ℂ) - Complex.I * (a x : ℂ) := by
  unfold scatArg
  rw [bareEvent_ham]
  ext i j
  by_cases h : i = j
  · subst h
    simp
    ring
  · simp [h]

/-- The norm of the pencil for strengths in `[0, 1]`, energy at most eight and potential at most
`x`. -/
private lemma bareEvent_arg_norm (v a : Site N → ℝ) {E x : ℝ} (hx : 0 ≤ x) (hE : |E| ≤ 8)
    (ha : ∀ z, 0 ≤ a z) (ha1 : ∀ z, a z ≤ 1) (hv : ∀ z, |v z| ≤ x) :
    ‖scatArg (torusHam N v) a E 0‖ ≤ 13 + x := by
  rw [bareEvent_arg]
  refine (norm_add_le _ _).trans ?_
  have h : ‖(Matrix.diagonal fun z => ((v z - E : ℝ) : ℂ) - Complex.I * (a z : ℂ))‖ ≤ x + 9 := by
    rw [Matrix.l2_opNorm_diagonal]
    refine (pi_norm_le_iff_of_nonneg (by linarith)).2 fun z => (norm_sub_le _ _).trans ?_
    rw [Complex.norm_real, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (ha z)]
    linarith [abs_sub (v z) E, hv z, ha1 z]
  linarith [bareEvent_hop_norm (N := N)]

open scoped Matrix in
/-- If `H - E` is invertible then so is the pencil, for all nonnegative strengths: the imaginary
part of the quadratic form is minus the sum of the strengths times the squared moduli. -/
private lemma bareEvent_unit (v a : Site N → ℝ) (E : ℝ) (ha : ∀ x, 0 ≤ a x)
    (h : (Anderson2D.hopping N - (E : ℂ) • 1 + Matrix.diagonal fun x => (v x : ℂ)).det ≠ 0) :
    IsUnit (scatArg (torusHam N v) a E 0).det := by
  rw [isUnit_iff_ne_zero]
  intro hdet
  obtain ⟨w, hw, hAw⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
  refine h (Matrix.exists_mulVec_eq_zero_iff.1 ⟨w, hw, ?_⟩)
  set H : Matrix (Site N) (Site N) ℂ := (torusHam N v).map (fun t => (t : ℂ)) with hH
  set D : Matrix (Site N) (Site N) ℂ := Matrix.diagonal fun x => (a x : ℂ) with hD
  have hsymm : (torusHam N v)ᵀ = torusHam N v := by
    simpa [physHam] using
      Anderson2D.Variation.physHam_symm (ncp := 0) v (fun _ => 0) ∅ (fun _ => 0)
  have hHerm : H.IsHermitian := by
    ext i j
    have h := congrFun (congrFun hsymm i) j
    simp only [Matrix.transpose_apply] at h
    simp [hH, Matrix.conjTranspose_apply, h]
  have h1 : (star w ⬝ᵥ H *ᵥ w).im = 0 := hHerm.im_star_dotProduct_mulVec_self w
  have hA : scatArg (torusHam N v) a E 0 = H - (E : ℂ) • 1 - Complex.I • D := by
    simp [scatArg, hH, hD]
  have hs : star w ⬝ᵥ w = ((∑ x, ‖w x‖ ^ 2 : ℝ) : ℂ) := by
    simp only [dotProduct, Pi.star_apply, RCLike.star_def, Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun x _ => by rw [Complex.conj_mul', Complex.ofReal_pow]
  have hsa : star w ⬝ᵥ D *ᵥ w = ((∑ x, a x * ‖w x‖ ^ 2 : ℝ) : ℂ) := by
    simp only [dotProduct, hD, Matrix.mulVec_diagonal, Pi.star_apply, RCLike.star_def,
      Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [mul_left_comm, Complex.conj_mul', Complex.ofReal_mul, Complex.ofReal_pow]
  have h2 : star w ⬝ᵥ (scatArg (torusHam N v) a E 0 *ᵥ w) = 0 := by
    rw [hAw, dotProduct_zero]
  rw [hA, Matrix.sub_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec, dotProduct_sub, dotProduct_sub, dotProduct_smul,
    dotProduct_smul, hs, hsa] at h2
  have h3 := congrArg Complex.im h2
  simp only [Complex.sub_im, smul_eq_mul, Complex.im_ofReal_mul, Complex.ofReal_im, mul_zero,
    Complex.I_mul_im, Complex.ofReal_re, h1, Complex.zero_im, sub_zero, zero_sub,
    neg_eq_zero] at h3
  have h4 := (Finset.sum_eq_zero_iff_of_nonneg fun x _ =>
    mul_nonneg (ha x) (sq_nonneg ‖w x‖)).1 h3
  have h5 : D *ᵥ w = 0 := by
    funext x
    rw [hD, Matrix.mulVec_diagonal, Pi.zero_apply]
    rcases mul_eq_zero.1 (h4 x (Finset.mem_univ x)) with h | h
    · rw [h, Complex.ofReal_zero, zero_mul]
    · rw [norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h), mul_zero]
  have h6 : Anderson2D.hopping N - (E : ℂ) • 1 + (Matrix.diagonal fun x => (v x : ℂ)) =
      H - (E : ℂ) • 1 := by
    rw [hH, bareEvent_ham]
    abel
  rw [h6]
  rw [hA, Matrix.sub_mulVec _ (Complex.I • D), Matrix.smul_mulVec, h5, smul_zero,
    sub_zero] at hAw
  exact hAw

end Pencil

/-! ### The law of the tiles -/

section Law

variable {b q : ℕ} [NeZero b] [NeZero q] {s : TileScale} {t : Tile b q} {ν : Measure ℝ}

/-- The strength of a mark of a tile law is at most one half. -/
private lemma bareEvent_mark (h : t.IsTileLaw s) : s.p ≤ 1 / 2 := by
  have := h.prior
  have : IsProbabilityMeasure (tileGauss (b * q)) := by
    unfold tileGauss
    infer_instance
  have hΛ : 1 ≤ s.Λ := by
    have h3 : t.present Set.univ ≤ ENNReal.ofReal s.Λ := by
      refine ((withDensity_mono (ae_of_all _ h.sup_dens)).trans_eq (withDensity_const _)
        Set.univ).trans_eq ?_
      rw [smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [h.mass] at h3
    exact ENNReal.one_le_ofReal.1 h3
  have h1 := le_mul_of_one_le_right h.p_pos.le hΛ
  have h2 := mul_nonneg h.late_nonneg.1 h.dens_nonneg.2
  linarith [h.small]

/-- A standard Gaussian exceeds `u` in modulus with probability at most `2 e^{-u²/2}`. -/
private lemma bareEvent_gauss {u : ℝ} (hu : 0 ≤ u) :
    (ProbabilityTheory.gaussianReal 0 1).real {x | u < |x|} ≤ 2 * Real.exp (-(u ^ 2 / 2)) := by
  have hm : ∀ a : ℝ, ProbabilityTheory.mgf id (ProbabilityTheory.gaussianReal 0 1) a =
      Real.exp (a ^ 2 / 2) := by
    intro a
    rw [ProbabilityTheory.mgf_id_gaussianReal]
    simp
  have h1 := ProbabilityTheory.measure_ge_le_exp_mul_mgf
    (μ := ProbabilityTheory.gaussianReal 0 1) (X := id) u hu
    (ProbabilityTheory.integrable_exp_mul_gaussianReal u)
  have h2 := ProbabilityTheory.measure_le_le_exp_mul_mgf
    (μ := ProbabilityTheory.gaussianReal 0 1) (X := id) (t := -u) (-u) (neg_nonpos.2 hu)
    (ProbabilityTheory.integrable_exp_mul_gaussianReal (-u))
  rw [hm, ← Real.exp_add] at h1 h2
  have e1 : -u * u + u ^ 2 / 2 = -(u ^ 2 / 2) := by ring
  have e2 : - -u * -u + (-u) ^ 2 / 2 = -(u ^ 2 / 2) := by ring
  rw [e1] at h1
  rw [e2] at h2
  have hsub : {x : ℝ | u < |x|} ⊆ {x | u ≤ id x} ∪ {x | id x ≤ -u} := by
    intro x (hx : u < |x|)
    rcases lt_abs.1 hx with h | h
    · exact Or.inl (le_of_lt h)
    · exact Or.inr (show x ≤ -u by linarith)
  refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans ?_)
  linarith

/-- All fields are at most `u` outside probability `3 (b m q)² e^{-u²/2}`. -/
private lemma bareEvent_field (h : t.IsTileLaw s) (hν : IsProbabilityMeasure ν)
    (hR : ∀ᵐ y ∂ν, |y| ≤ s.R) (m : ℕ) [NeZero m] {u : ℝ} (hu : 0 ≤ u) :
    (startLaw s t ν m).real {w | ∃ c i, u < |(w c).2.2 i|} ≤
      3 * ((b * m * q : ℕ) : ℝ) ^ 2 * Real.exp (-(u ^ 2 / 2)) := by
  have hl := Tile.law_isProbability h hν hR
  have : ∀ _ : Site m, IsProbabilityMeasure (t.law s ν) := fun _ => hl
  have : IsProbabilityMeasure (startLaw s t ν m) := by
    unfold startLaw
    infer_instance
  set A : Fin (b * q) × Fin (b * q) → Set (TileField (b * q)) := fun i => {x | u < |x i|} with hAdef
  have hA (i) : MeasurableSet (A i) :=
    measurableSet_lt measurable_const (measurable_norm.comp (measurable_pi_apply i))
  have hf : Measurable fun w : t.Sample => w.2.2 := measurable_snd.comp measurable_snd
  have h1 (i) : (t.law s ν).real {w | u < |w.2.2 i|} ≤ 3 * Real.exp (-(u ^ 2 / 2)) := by
    have h2 := Tile.law_field_le h hν hR (A i)
    rw [Measure.map_apply hf (hA i)] at h2
    have h3 : tileGauss (b * q) (A i) = ProbabilityTheory.gaussianReal 0 1 {z | u < |z|} :=
      (measurePreserving_eval (fun _ : Fin (b * q) × Fin (b * q) =>
        ProbabilityTheory.gaussianReal 0 1) i).measure_preimage
        (measurableSet_lt measurable_const measurable_norm).nullMeasurableSet
    rw [smul_apply, h3, smul_eq_mul] at h2
    have h5 : ENNReal.ofReal (3 / 2) * ProbabilityTheory.gaussianReal 0 1 {z | u < |z|} ≤
        ENNReal.ofReal (3 * Real.exp (-(u ^ 2 / 2))) := by
      rw [← ofReal_measureReal, ← ENNReal.ofReal_mul (by norm_num)]
      exact ENNReal.ofReal_le_ofReal (by linarith [bareEvent_gauss hu])
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) (h2.trans h5)
  have hset : {w : Site m → t.Sample | ∃ c i, u < |(w c).2.2 i|} =
      ⋃ p : Site m × (Fin (b * q) × Fin (b * q)),
        (fun w : Site m → t.Sample => w p.1) ⁻¹' {w | u < |w.2.2 p.2|} := by
    ext w
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_preimage, Prod.exists]
  have hms (i) : MeasurableSet {w : t.Sample | u < |w.2.2 i|} := hf (hA i)
  rw [hset]
  refine (measureReal_iUnion_fintype_le _).trans ?_
  calc ∑ p : Site m × (Fin (b * q) × Fin (b * q)), (startLaw s t ν m).real
        ((fun w : Site m → t.Sample => w p.1) ⁻¹' {w | u < |w.2.2 p.2|})
      ≤ ∑ _p : Site m × (Fin (b * q) × Fin (b * q)), 3 * Real.exp (-(u ^ 2 / 2)) := by
        refine Finset.sum_le_sum fun p _ => ?_
        have h2 := (measurePreserving_eval (fun _ : Site m => t.law s ν) p.1).measureReal_preimage
          (hms p.2).nullMeasurableSet
        exact le_of_eq_of_le h2 (h1 p.2)
    _ = _ := by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_prod,
          Fintype.card_prod, Fintype.card_prod, ZMod.card, Fintype.card_fin]
        push_cast
        ring

/-- Absolute continuity passes to a finite power. -/
private lemma bareEvent_pi_ac {ι β : Type*} [Fintype ι] [MeasurableSpace β] {μ₁ μ₂ : Measure β}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] (h : μ₁ ≪ μ₂) :
    (Measure.pi fun _ : ι => μ₁) ≪ Measure.pi fun _ : ι => μ₂ := by
  have hfin : ∀ n : ℕ, (Measure.pi fun _ : Fin n => μ₁) ≪ Measure.pi fun _ : Fin n => μ₂ := by
    intro n
    induction n with
    | zero =>
      rw [Measure.pi_of_empty (fun _ : Fin 0 => μ₁), Measure.pi_of_empty (fun _ : Fin 0 => μ₂)]
    | succ n ih =>
      rw [← ((measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ₁) 0).symm _).map_eq,
        ← ((measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ₂) 0).symm _).map_eq]
      exact (h.prod ih).map (MeasurableEquiv.measurable _)
  rw [← (measurePreserving_piCongrLeft (fun _ : ι => μ₁) (Fintype.equivFin ι).symm).map_eq,
    ← (measurePreserving_piCongrLeft (fun _ : ι => μ₂) (Fintype.equivFin ι).symm).map_eq]
  exact (hfin _).map (MeasurableEquiv.measurable _)

/-- The Gaussian fields of the tiles, read site by site, are independent standard Gaussians. -/
private lemma bareEvent_flat (m : ℕ) [NeZero m] :
    MeasurePreserving (fun (z : Site m → TileField (b * q)) (x : Site (b * m * q)) =>
        z (tileOf b q m x) (tilePos b q m x))
      (Measure.pi fun _ : Site m => tileGauss (b * q))
      (Measure.pi fun _ : Site (b * m * q) => ProbabilityTheory.gaussianReal 0 1) := by
  let e : Site (b * m * q) ≃ Site m × (Fin (b * q) × Fin (b * q)) :=
    { toFun := fun x => (tileOf b q m x, tilePos b q m x)
      invFun := fun p => masked_Site b q m p.1 p.2
      left_inv := fun x => masked_site_tile x
      right_inv := fun p => Prod.ext (masked_tileOf_site p.1 p.2) (masked_tilePos_site p.1 p.2) }
  have h1 : MeasurePreserving
      (MeasurableEquiv.curry (Site m) (Fin (b * q) × Fin (b * q)) ℝ).symm
      (Measure.pi fun _ : Site m => tileGauss (b * q))
      (Measure.pi fun _ : Site m × (Fin (b * q) × Fin (b * q)) =>
        ProbabilityTheory.gaussianReal 0 1) := by
    refine ⟨MeasurableEquiv.measurable _, ?_⟩
    have h := Measure.infinitePi_map_curry_symm fun (_ : Site m) (_ : Fin (b * q) × Fin (b * q)) =>
      ProbabilityTheory.gaussianReal 0 1
    simp only [Measure.infinitePi_eq_pi] at h
    exact h
  have h2 := measurePreserving_piCongrLeft (α := fun _ : Site (b * m * q) => ℝ)
    (fun _ => ProbabilityTheory.gaussianReal 0 1) e.symm
  have h3 : (fun (z : Site m → TileField (b * q)) (x : Site (b * m * q)) =>
        z (tileOf b q m x) (tilePos b q m x)) =
      (MeasurableEquiv.piCongrLeft (fun _ : Site (b * m * q) => ℝ) e.symm) ∘
        (MeasurableEquiv.curry (Site m) (Fin (b * q) × Fin (b * q)) ℝ).symm := by
    funext z x
    have h := MeasurableEquiv.piCongrLeft_apply_apply e.symm
      (β := fun _ : Site (b * m * q) => ℝ)
      ((MeasurableEquiv.curry (Site m) (Fin (b * q) × Fin (b * q)) ℝ).symm z) (e x)
    rw [Equiv.symm_apply_apply] at h
    exact h.symm
  rw [h3]
  exact h2.comp h1

/-- At the energy of the tile law, `H - E` is almost surely invertible. -/
private lemma bareEvent_ae_det (h : t.IsTileLaw s) (hν : IsProbabilityMeasure ν)
    (hR : ∀ᵐ y ∂ν, |y| ≤ s.R) (m : ℕ) [NeZero m] :
    ∀ᵐ w ∂startLaw s t ν m, (Anderson2D.hopping (b * m * q) - (s.E : ℂ) • 1 +
      Matrix.diagonal fun x =>
        (gluePot b q m s.M (fun c => (w c).2.2) x : ℂ)).det ≠ 0 := by
  have hlaw := t.law_isProbability h hν hR
  have : IsProbabilityMeasure (tileGauss (b * q)) := by
    unfold tileGauss
    infer_instance
  have hf : Measurable fun x : t.Sample => x.2.2 := measurable_snd.comp measurable_snd
  have : IsProbabilityMeasure ((t.law s ν).map fun x => x.2.2) :=
    (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).2 inferInstance
  have hac : (t.law s ν).map (fun x => x.2.2) ≪ tileGauss (b * q) :=
    (Measure.absolutelyContinuous_of_le (t.law_field_le h hν hR)).trans
      Measure.smul_absolutelyContinuous
  have hF : Measurable fun (w : Site m → t.Sample) (c : Site m) => (w c).2.2 :=
    Measurable.of_eval fun c => hf.comp (measurable_pi_apply c)
  have hqm : QuasiMeasurePreserving (fun (w : Site m → t.Sample) c => (w c).2.2)
      (startLaw s t ν m) (Measure.pi fun _ : Site m => tileGauss (b * q)) := by
    refine ⟨hF.aemeasurable, ?_⟩
    unfold startLaw
    rw [Measure.pi_map_pi fun _ => hf.aemeasurable]
    exact bareEvent_pi_ac hac
  have hc : (Real.sqrt s.M)⁻¹ ≠ 0 := inv_ne_zero (Real.sqrt_pos.2 h.M_pos).ne'
  have hg := Anderson2D.finite_ae_isUnit_det
    (Anderson2D.hopping (b * m * q) - (s.E : ℂ) • 1) hc
  refine (((bareEvent_flat (b := b) (q := q) m).quasiMeasurePreserving.comp hqm).ae hg).mono
    fun w hw => ?_
  have e : (fun x => (gluePot b q m s.M (fun c => (w c).2.2) x : ℂ)) =
      fun x => ((((Real.sqrt s.M)⁻¹ * (w (tileOf b q m x)).2.2 (tilePos b q m x) : ℝ)) : ℂ) := by
    funext x
    rw [gluePot, div_eq_inv_mul]
  rw [e]
  exact isUnit_iff_ne_zero.1 hw

/-- Almost surely the block off the lattice of units and `H - E` are invertible. -/
private lemma bareEvent_ae (h : t.IsTileLaw s) (hν : IsProbabilityMeasure ν)
    (hR : ∀ᵐ y ∂ν, |y| ≤ s.R) (m : ℕ) [NeZero m] :
    ∀ᵐ w ∂startLaw s t ν m,
      IsUnit (offBlock (contactSite (b * m) q) s.E (startHam s t m w)).det ∧
        IsUnit (scatArg (startHam s t m w) (atCentres b q m (startStr s w)) s.E 0).det := by
  have hoff := offBlock_isUnit (m := m) (n := 1) (χ := fun _ => 0) (A := 1) (τ := 1 / 2)
    h hν hR
  simp only [tileSites] at hoff
  have hoff' : ∀ᵐ w ∂startLaw s t ν m,
      IsUnit (offBlock (contactSite (b * m) q) s.E (startHam s t m w)).det := by
    unfold startLaw startHam
    exact hoff
  refine hoff'.and ((bareEvent_ae_det h hν hR m).mono fun w hw => ?_)
  refine bareEvent_unit _ _ _ (fun x => ?_) hw
  unfold atCentres startStr
  split_ifs
  exacts [h.p_pos.le, h.late_nonneg.2, le_rfl, le_rfl]

end Law

/-- The pencil is bounded by the largest Gaussian, the remark on `‖A_R‖` in the second input of
§63.1 [ss:localize:1]. -/
theorem arg_norm_prob (b q m : ℕ) [NeZero b] [NeZero q] [NeZero m] (s : TileScale) (t : Tile b q)
    (ν : Measure ℝ) (x : ℝ) (h : t.IsTileLaw s) (hν : IsProbabilityMeasure ν)
    (hR : ∀ᵐ y ∂ν, |y| ≤ s.R) (hM : 1 ≤ s.M) (hE : |s.E| ≤ 8) (hσ : s.σ' ≤ 1) (hx : 0 ≤ x) :
    (startLaw s t ν m).real {w | 13 + x <
      ‖scatArg (startHam s t m w) (atCentres b q m (startStr s w)) s.E 0‖} ≤
      3 * ((b * m * q : ℕ) : ℝ) ^ 2 * Real.exp (-(x ^ 2 / 2)) := by
  have hl := Tile.law_isProbability h hν hR
  have : ∀ _ : Site m, IsProbabilityMeasure (t.law s ν) := fun _ => hl
  have : IsProbabilityMeasure (startLaw s t ν m) := by
    unfold startLaw
    infer_instance
  refine (measureReal_mono fun w hw => ?_).trans (bareEvent_field h hν hR m hx)
  by_contra hc
  simp only [Set.mem_ofPred_eq, not_exists, not_lt] at hc
  have hstr : ∀ c : Site m, 0 ≤ startStr s w c ∧ startStr s w c ≤ 1 := fun c => by
    have hp := bareEvent_mark h
    unfold startStr
    split_ifs
    exacts [⟨h.p_pos.le, by linarith⟩, ⟨h.late_nonneg.2, hσ⟩, ⟨le_rfl, zero_le_one⟩]
  have ha : ∀ z : Site (b * m * q), 0 ≤ atCentres b q m (startStr s w) z ∧
      atCentres b q m (startStr s w) z ≤ 1 := fun z => by
    unfold atCentres
    split_ifs
    exacts [hstr _, ⟨le_rfl, zero_le_one⟩]
  have hv : ∀ z : Site (b * m * q), |gluePot b q m s.M (fun c => (w c).2.2) z| ≤ x := fun z => by
    have hs : 1 ≤ Real.sqrt s.M := Real.one_le_sqrt.2 hM
    unfold gluePot
    rw [abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact (div_le_self (abs_nonneg _) hs).trans (hc _ _)
  exact (not_lt.2 (bareEvent_arg_norm _ _ hx hE (fun z => (ha z).1) (fun z => (ha z).2) hv)) hw

/-- The second input of §63.1 [ss:localize:1] for a pure or a mixed law: for every exponent `D₀` a
bound `e^{Bκ}` of the inverse outside probability `e^{-D₀ κ}`. -/
theorem capGood_prob (L D₀ : ℝ) (hL : 0 < L) (hD : 0 < D₀) : ∃ B κ₀ : ℝ, 0 < B ∧ ∀ κ : ℝ, κ₀ ≤ κ →
    ∀ (b q m : ℕ) [NeZero b] [NeZero q] [NeZero m] (s : TileScale) (t : Tile b q) (ν : Measure ℝ),
      t.IsTileLaw s → IsProbabilityMeasure ν → (∀ᵐ y ∂ν, |y| ≤ s.R) →
      ((b * m * q : ℕ) : ℝ) ≤ Real.exp (L * κ) → s.M ≤ Real.exp (L * κ) →
      (startLaw s t ν m).real {w | ¬ CapGood s t m (Real.exp (B * κ)) w} ≤
        Real.exp (-(D₀ * κ)) := by
  obtain ⟨C, hC, hcap⟩ := start_cap
  refine ⟨D₀ + 3 * L, max 0 (2 * Real.log C / L), by linarith, fun κ hκ b q m _ _ _ s t ν h hν
    hR hN hM => ?_⟩
  have hκ0 : 0 ≤ κ := (le_max_left _ _).trans hκ
  have hlogC : Real.log C ≤ L * κ / 2 := by
    have h1 := (le_max_right _ _).trans hκ
    rw [div_le_iff₀ hL] at h1
    linarith
  have hl := Tile.law_isProbability h hν hR
  have : ∀ _ : Site m, IsProbabilityMeasure (t.law s ν) := fun _ => hl
  have : IsProbabilityMeasure (startLaw s t ν m) := by
    unfold startLaw
    infer_instance
  set Γ := Real.exp ((D₀ + 3 * L) * κ) with hΓ
  have hsub : {w : Site m → t.Sample | ¬ CapGood s t m Γ w} ⊆
      {w | Γ < ‖scatResolvent (startHam s t m w) (atCentres b q m (startStr s w) + 0) s.E 0‖} ∪
        {w | ¬ (IsUnit (offBlock (contactSite (b * m) q) s.E (startHam s t m w)).det ∧
          IsUnit (scatArg (startHam s t m w) (atCentres b q m (startStr s w)) s.E 0).det)} := by
    intro w hw
    by_contra hc
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not, not_lt, add_zero] at hc
    exact hw ⟨hc.2.1, hc.2.2, hc.1⟩
  have h0 : (startLaw s t ν m).real
      {w | ¬ (IsUnit (offBlock (contactSite (b * m) q) s.E (startHam s t m w)).det ∧
        IsUnit (scatArg (startHam s t m w) (atCentres b q m (startStr s w)) s.E 0).det)} = 0 := by
    rw [measureReal_def, ae_iff.1 (bareEvent_ae h hν hR m), ENNReal.toReal_zero]
  have hbig := hcap b q m s Γ t ν 0 h hν hR (fun _ => le_rfl) (Real.exp_pos _)
  refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans ?_)
  rw [h0, add_zero]
  refine hbig.trans ?_
  have h1 : C ≤ Real.exp (L * κ / 2) := by
    rw [← Real.exp_log hC]
    exact Real.exp_le_exp.2 hlogC
  have h2 := pow_le_pow_left₀ (Nat.cast_nonneg (b * m * q)) hN 2
  have h3 : Real.sqrt s.M ≤ Real.exp (L * κ / 2) := by
    rw [Real.exp_half]
    exact Real.sqrt_le_sqrt hM
  have h4 : C * ((b * m * q : ℕ) : ℝ) ^ 2 * Real.sqrt s.M ≤
      Real.exp (L * κ / 2) * Real.exp (L * κ) ^ 2 * Real.exp (L * κ / 2) :=
    mul_le_mul (mul_le_mul h1 h2 (by positivity) (Real.exp_pos _).le) h3 (Real.sqrt_nonneg _)
      (by positivity)
  rw [div_le_iff₀ (Real.exp_pos _)]
  refine h4.trans_eq ?_
  rw [← Real.exp_natCast_mul, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  exact congrArg Real.exp (by push_cast; ring)

/-- The good event of the pure law, §63.2 [ss:localize:2]: the exponent `B` of the bounds depends on
`L` and `D₀`; the exponent `H` of the entries is free after `B`; the exponent `D₁` of the screen
(63.1) [disp:localize:1] comes last. -/
theorem bareGood_prob (L D₀ : ℝ) (hL : 0 < L) (hD : 0 < D₀) : ∃ B : ℝ, 0 < B ∧ ∀ H : ℝ, 0 < H →
    ∃ D₁ κ₀ : ℝ, 0 < D₁ ∧ ∀ κ : ℝ, κ₀ ≤ κ →
    ∀ (b q m : ℕ) [NeZero b] [NeZero q] [NeZero m] (s : TileScale) (t : Tile b q) (ν : Measure ℝ)
      (r : ℝ), t.IsTileLaw s → s.p' = 0 → s.σ' ≤ 1 → IsProbabilityMeasure ν →
      (∀ᵐ y ∂ν, |y| ≤ s.R) → 0 < r → ((b * m * q : ℕ) : ℝ) ≤ Real.exp (L * κ) → 1 ≤ s.M →
      s.M ≤ Real.exp (L * κ) → |s.E| ≤ 8 →
      (∀ x y : Site (b * m * q), r ≤ unitDist x y →
        ∫ w, ‖startProbe s t m x y w x y‖ ^ 2 ∂startLaw s t ν m ≤ Real.exp (-(D₁ * κ))) →
      (startLaw s t ν m).real
        {w | ¬ BareGood s t m (Real.exp (B * κ)) (Real.exp (-(H * κ))) r w} ≤
        Real.exp (-(D₀ * κ)) := by
  obtain ⟨B, κc, hB, hcap⟩ := capGood_prob L (D₀ + 1) hL (by linarith)
  refine ⟨B, hB, fun H hH => ?_⟩
  obtain ⟨D₁, κb, hD₁, hbare⟩ := bare_exp L (max H (D₀ + 1)) hL (lt_max_of_lt_left hH)
  refine ⟨D₁, max (max κc κb) (max (max (Real.log 3) (Real.log 26 / B))
    (4 * (2 * L + D₀ + 2) / B ^ 2)), hD₁, ?_⟩
  intro κ hκ b q m _ _ _ s t ν r h _ hσ hν hR hr hN hM1 hM hE hscr
  have hκc : κc ≤ κ := ((le_max_left _ _).trans (le_max_left _ _)).trans hκ
  have hκb : κb ≤ κ := ((le_max_right _ _).trans (le_max_left _ _)).trans hκ
  have h3 : Real.log 3 ≤ κ :=
    (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hκ
  have h26 : Real.log 26 / B ≤ κ :=
    (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hκ
  have hsq : 4 * (2 * L + D₀ + 2) / B ^ 2 ≤ κ :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans hκ
  have hκ0 : 0 ≤ κ := (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 3)).trans h3
  have hl := Tile.law_isProbability h hν hR
  have : ∀ _ : Site m, IsProbabilityMeasure (t.law s ν) := fun _ => hl
  have : IsProbabilityMeasure (startLaw s t ν m) := by
    unfold startLaw
    infer_instance
  have hexp3 : 3 ≤ Real.exp κ := (Real.log_le_iff_le_exp (by norm_num)).1 h3
  have hexp26 : 26 ≤ Real.exp (B * κ) := by
    refine (Real.log_le_iff_le_exp (by norm_num)).1 ?_
    rw [div_le_iff₀ hB] at h26
    linarith
  set u : ℝ := Real.exp (B * κ) - 13 with hu
  have hu0 : 0 ≤ u := by linarith
  have hu2 : (2 * L + D₀ + 2) * κ ≤ u ^ 2 / 2 := by
    have h1 : Real.exp (B * κ) / 2 ≤ u := by linarith
    have h2 := pow_le_pow_left₀ (by positivity) h1 2
    have h4 : (2 * (B * κ)) ^ 2 / 2 ≤ Real.exp (B * κ) ^ 2 := by
      have h5 := Real.quadratic_le_exp_of_nonneg (x := 2 * (B * κ)) (by positivity)
      have h6 : Real.exp (2 * (B * κ)) = Real.exp (B * κ) ^ 2 := by
        rw [← Real.exp_natCast_mul]
        norm_num
      have h7 : (0 : ℝ) ≤ B * κ := by positivity
      linarith
    rw [div_le_iff₀ (by positivity)] at hsq
    have h8 := mul_le_mul_of_nonneg_right hsq hκ0
    nlinarith
  have hpen : (startLaw s t ν m).real {w | Real.exp (B * κ) <
      ‖scatArg (startHam s t m w) (atCentres b q m (startStr s w)) s.E 0‖} ≤
      Real.exp (-((D₀ + 1) * κ)) := by
    have h1 := arg_norm_prob b q m s t ν u h hν hR hM1 hE hσ hu0
    rw [show 13 + u = Real.exp (B * κ) by rw [hu]; ring] at h1
    refine h1.trans ?_
    have h2 := pow_le_pow_left₀ (Nat.cast_nonneg (b * m * q)) hN 2
    have h4 : Real.exp (-(u ^ 2 / 2)) ≤ Real.exp (-((2 * L + D₀ + 2) * κ)) :=
      Real.exp_le_exp.2 (neg_le_neg hu2)
    refine (mul_le_mul (mul_le_mul hexp3 h2 (by positivity) (Real.exp_pos _).le) h4
      (Real.exp_pos _).le (by positivity)).trans_eq ?_
    rw [← Real.exp_natCast_mul, ← Real.exp_add, ← Real.exp_add]
    exact congrArg Real.exp (by push_cast; ring)
  have hfar : (startLaw s t ν m).real {w | ∃ x y : Site (b * m * q), r ≤ unitDist x y ∧
      Real.exp (-(max H (D₀ + 1) * κ)) <
        ‖scatResolvent (startHam s t m w) (atCentres b q m (startStr s w)) s.E 0 x y‖} ≤
      Real.exp (-((D₀ + 1) * κ)) :=
    (hbare κ hκb b q m s t ν r h hν hR hr hN hM hscr).trans (Real.exp_le_exp.2 (neg_le_neg
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hκ0)))
  have hsub : {w : Site m → t.Sample |
        ¬ BareGood s t m (Real.exp (B * κ)) (Real.exp (-(H * κ))) r w} ⊆
      {w | ¬ CapGood s t m (Real.exp (B * κ)) w} ∪
        {w | Real.exp (B * κ) <
          ‖scatArg (startHam s t m w) (atCentres b q m (startStr s w)) s.E 0‖} ∪
        {w | ∃ x y : Site (b * m * q), r ≤ unitDist x y ∧
          Real.exp (-(max H (D₀ + 1) * κ)) <
            ‖scatResolvent (startHam s t m w) (atCentres b q m (startStr s w)) s.E 0 x y‖} := by
    intro w hw
    by_contra hc
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not, not_lt, not_exists,
      not_and] at hc
    refine hw ⟨hc.1.1, hc.1.2, fun x y hxy => (hc.2 x y hxy).trans ?_⟩
    exact Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right (le_max_left _ _) hκ0))
  refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans ?_)
  refine (add_le_add ((measureReal_union_le _ _).trans
    (add_le_add (hcap κ hκc b q m s t ν h hν hR hN hM) hpen)) hfar).trans ?_
  have h1 : Real.exp (-((D₀ + 1) * κ)) * Real.exp κ = Real.exp (-(D₀ * κ)) := by
    rw [← Real.exp_add]
    exact congrArg Real.exp (by ring)
  have h2 := mul_le_mul_of_nonneg_left hexp3 (Real.exp_pos (-((D₀ + 1) * κ))).le
  linarith

end AndersonEdge
