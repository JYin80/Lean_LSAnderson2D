module

public import AndersonEdge.Restart.LocalForm
public import AndersonEdge.Dense.Gauss

/-!
# Interpolation in covariance between the grouped and the original field

§22.2 [sub:restart-2]: the grouped potential, the path of pairs from `(X̃, X̃)` to `(X, X̃)`, its
marginal laws, the generator (22.6) [eq:G31], and the first two derivatives of an entry.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Spatial
open scoped ContDiff

noncomputable section

namespace AndersonEdge

variable {l : ℕ} [NeZero l]

/-- The grouped potential of §22.1 [sub:restart-1]: `X̃_{o_Q} = (n/√N_Q)∑_{j ∈ Q}X_j` and `0` at the
other sites. -/
def groupField (cg : CellGrid l) (o : Site l → Site l) (n : ℝ) (X : Site l → ℝ) (x : Site l) : ℝ :=
  if o x = x then n / Real.sqrt (cellCard cg x) * ∑ j with cg.cell j = cg.cell x, X j else 0

/-- The pair at the parameter `τ` of §22.2 [sub:restart-2], from two independent copies `X, X′`:
`(√τX + √(1−τ)X̃′, √τX̃ + √(1−τ)X̃′)`. The covariance is linear in `τ`, the pair is `(X̃′, X̃′)` at
`τ = 0` and `(X, X̃)` at `τ = 1`. -/
def pairPath (cg : CellGrid l) (o : Site l → Site l) (n τ : ℝ)
    (p : (Site l → ℝ) × (Site l → ℝ)) : (Site l → ℝ) × (Site l → ℝ) :=
  (fun x => Real.sqrt τ * p.1 x + Real.sqrt (1 - τ) * groupField cg o n p.2 x,
    fun x => Real.sqrt τ * groupField cg o n p.1 x + Real.sqrt (1 - τ) * groupField cg o n p.2 x)

/-- The second directional derivative `∂_b∂_aF`. -/
def secDeriv (F : (Site l → ℝ) × (Site l → ℝ) → ℂ) (p a b : (Site l → ℝ) × (Site l → ℝ)) : ℂ :=
  fderiv ℝ (fun q => fderiv ℝ F q a) p b

/-- The direction of the coordinate `j` of the first field. -/
def dirFst (j : Site l) : (Site l → ℝ) × (Site l → ℝ) := (Pi.single j 1, 0)

/-- The direction of the coordinate `j` of the second field. -/
def dirSnd (j : Site l) : (Site l → ℝ) × (Site l → ℝ) := (0, Pi.single j 1)

/-- The generator (22.6) [eq:G31] of the interpolation, with the representatives `o_Q` in place of
the cells `Q`. -/
def genPair (cg : CellGrid l) (o : Site l → Site l) (n v : ℝ)
    (F : (Site l → ℝ) × (Site l → ℝ) → ℂ) (p : (Site l → ℝ) × (Site l → ℝ)) : ℂ :=
  ((v / 2 : ℝ) : ℂ) * (∑ w ∈ Finset.univ.image o,
      ((∑ j with cg.cell j = cg.cell w, secDeriv F p (dirFst j) (dirFst j)) -
        (n : ℂ) ^ 2 * secDeriv F p (dirFst w) (dirFst w))) +
    (v : ℂ) * ∑ w ∈ Finset.univ.image o,
      (((n / Real.sqrt (cellCard cg w) : ℝ) : ℂ) *
          (∑ j with cg.cell j = cg.cell w, secDeriv F p (dirFst j) (dirSnd w)) -
        (n : ℂ) ^ 2 * secDeriv F p (dirFst w) (dirSnd w))

/-! ### Sums over the cells and their representatives -/

omit [NeZero l] in
/-- A representative is its own representative, §22.1 [sub:restart-1]. -/
private lemma interp_rep_rep {cg : CellGrid l} {o : Site l → Site l} {n : ℝ}
    (hs : CellSampling cg o n) (x : Site l) : o (o x) = o x :=
  hs.rep_const _ _ (hs.rep_mem x)

/-- A sum over the representatives, the sum over the cells `Q` of (22.6) [eq:G31]. -/
private lemma interp_sum_image {cg : CellGrid l} {o : Site l → Site l} {n : ℝ}
    (hs : CellSampling cg o n) (f : Site l → ℝ) :
    ∑ w ∈ Finset.univ.image o, f w = ∑ x, if o x = x then f x else 0 := by
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext x
  rw [Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨y, -, rfl⟩
    exact ⟨Finset.mem_univ _, interp_rep_rep hs y⟩
  · exact fun h => ⟨x, Finset.mem_univ _, h.2⟩

/-- In the cell of a representative `w` every site has the representative `w` and the site count
of `w`, §22.1 [sub:restart-1]. -/
private lemma interp_in_cell {cg : CellGrid l} {o : Site l → Site l} {n : ℝ}
    (hs : CellSampling cg o n) {w j : Site l} (hw : w ∈ Finset.univ.image o)
    (hj : cg.cell j = cg.cell w) : o j = w ∧ cellCard cg j = cellCard cg w := by
  obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 hw
  refine ⟨by rw [hs.rep_const _ _ hj, interp_rep_rep hs], ?_⟩
  unfold cellCard
  rw [hj]

/-- A sum over the sites, grouped by the cells of (22.6) [eq:G31]. -/
private lemma interp_sum_cells {cg : CellGrid l} {o : Site l → Site l} {n : ℝ}
    (hs : CellSampling cg o n) {M : Type*} [AddCommMonoid M] (f : Site l → M) :
    ∑ j, f j = ∑ w ∈ Finset.univ.image o, ∑ j with cg.cell j = cg.cell w, f j := by
  rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.univ.image o) (g := o)
    (fun j _ => Finset.mem_image_of_mem o (Finset.mem_univ j))]
  refine Finset.sum_congr rfl fun w hw => Finset.sum_congr (Finset.filter_congr fun j _ => ?_)
    fun _ _ => rfl
  constructor
  · rintro rfl
    exact (hs.rep_mem j).symm
  · exact fun h => (interp_in_cell hs hw h).1

/-- `N_Q(n/√N_Q)² = n²`, the weight of a cell in (22.6) [eq:G31]. -/
private lemma interp_cell_weight (cg : CellGrid l) (n : ℝ) (w : Site l) :
    ((Finset.univ.filter fun j => cg.cell j = cg.cell w).card : ℝ) *
      (n / Real.sqrt (cellCard cg w)) ^ 2 = n ^ 2 := by
  have h0 : 0 < cellCard cg w :=
    Finset.card_pos.2 ⟨w, Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩⟩
  have h1 : (0 : ℝ) < cellCard cg w := by exact_mod_cast h0
  rw [div_pow, Real.sq_sqrt h1.le]
  exact mul_div_cancel₀ _ h1.ne'

/-- The squared weights of the sites add to `n²` per cell, the variance `n²v` of the grouped field
of §22.1 [sub:restart-1]. -/
private lemma interp_sum_weight {cg : CellGrid l} {o : Site l → Site l} {n : ℝ}
    (hs : CellSampling cg o n) (f : Site l → ℝ) :
    ∑ j, (n / Real.sqrt (cellCard cg j)) ^ 2 * f (o j) =
      n ^ 2 * ∑ w ∈ Finset.univ.image o, f w := by
  rw [interp_sum_cells hs, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w hw => ?_
  have e : ∀ j ∈ Finset.univ.filter (fun j => cg.cell j = cg.cell w),
      (n / Real.sqrt (cellCard cg j)) ^ 2 * f (o j) =
        (n / Real.sqrt (cellCard cg w)) ^ 2 * f w := fun j hj => by
    have h := interp_in_cell hs hw (Finset.mem_filter.1 hj).2
    rw [h.1, h.2]
  rw [Finset.sum_congr rfl e, Finset.sum_const, nsmul_eq_mul, ← mul_assoc, interp_cell_weight]

/-! ### The path in standard Gaussian coordinates -/

/-- The grouped potential of §22.1 [sub:restart-1] is linear in the potential. -/
private lemma interp_groupField_clm (cg : CellGrid l) (o : Site l → Site l) (n : ℝ) :
    ∃ G : (Site l → ℝ) →L[ℝ] (Site l → ℝ), ∀ X, G X = groupField cg o n X :=
  ⟨LinearMap.toContinuousLinearMap
    { toFun := groupField cg o n
      map_add' := fun X Y => by
        funext x
        simp only [groupField, Pi.add_apply]
        split_ifs
        · rw [Finset.sum_add_distrib, mul_add]
        · rw [add_zero]
      map_smul' := fun c X => by
        funext x
        simp only [groupField, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        split_ifs
        · rw [← Finset.mul_sum]
          ring
        · rw [mul_zero] }, fun _ => rfl⟩

/-- The grouped potential of a potential at one site sits at the representative of its cell,
§22.1 [sub:restart-1]. -/
private lemma interp_groupField_single {cg : CellGrid l} {o : Site l → Site l} {n : ℝ}
    (hs : CellSampling cg o n) (j : Site l) (c : ℝ) :
    groupField cg o n (Pi.single j c) = Pi.single (o j) (n / Real.sqrt (cellCard cg j) * c) := by
  funext x
  unfold groupField
  rw [Finset.sum_pi_single']
  by_cases hx : x = o j
  · subst hx
    have e : cellCard cg (o j) = cellCard cg j := by
      unfold cellCard
      rw [hs.rep_mem]
    have hm : j ∈ Finset.univ.filter (fun k => cg.cell k = cg.cell (o j)) :=
      Finset.mem_filter.2 ⟨Finset.mem_univ _, (hs.rep_mem j).symm⟩
    simp only [interp_rep_rep hs j, hm, ite_true, Pi.single_eq_same, e]
  · rw [Pi.single_eq_of_ne hx]
    split_ifs with h1 h2
    · exact absurd (h1.symm.trans (hs.rep_const _ _ (Finset.mem_filter.1 h2).2).symm) hx
    · exact mul_zero _
    · rfl

/-- The path of §22.2 [sub:restart-2] is continuous in the two copies. -/
private lemma interp_path_continuous (cg : CellGrid l) (o : Site l → Site l) (n τ : ℝ) :
    Continuous fun p : (Site l → ℝ) × (Site l → ℝ) => pairPath cg o n τ p := by
  obtain ⟨G, hG⟩ := interp_groupField_clm cg o n
  have e : (fun p : (Site l → ℝ) × (Site l → ℝ) => pairPath cg o n τ p) = fun p =>
      (Real.sqrt τ • p.1 + Real.sqrt (1 - τ) • G p.2,
        Real.sqrt τ • G p.1 + Real.sqrt (1 - τ) • G p.2) := by
    funext p
    rw [hG, hG]
    rfl
  rw [e]
  fun_prop

/-- Independent centered Gaussians of variances `w_x` are rescaled standard ones,
§22.1 [sub:restart-1]. -/
private lemma interp_map_std {w : Site l → ℝ} (hw : ∀ x, 0 ≤ w x) :
    (stdGauss (Site l)).map (fun g x => Real.sqrt (w x) * g x) = fieldLaw w := by
  have hm : ∀ x, (gaussianReal 0 1).map (fun t => Real.sqrt (w x) * t) =
      gaussianReal 0 (w x).toNNReal := fun x => by
    have e : NNReal.mk (Real.sqrt (w x) ^ 2) (sq_nonneg _) * 1 = (w x).toNNReal := by
      rw [mul_one]
      refine NNReal.eq ?_
      rw [NNReal.coe_mk, Real.coe_toNNReal _ (hw x), Real.sq_sqrt (hw x)]
    rw [gaussianReal_map_const_mul, mul_zero, e]
  have : ∀ x, SigmaFinite ((gaussianReal 0 1).map (fun t => Real.sqrt (w x) * t)) := fun x => by
    rw [hm]
    infer_instance
  unfold stdGauss fieldLaw
  rw [Measure.pi_map_pi (fun x => (measurable_const_mul (Real.sqrt (w x))).aemeasurable)]
  simp only [hm]

/-- The two independent copies `X, X′` of §22.2 [sub:restart-2] in standard coordinates. -/
private lemma interp_prod_law {v : ℝ} (hv : 0 ≤ v) :
    (stdGauss (Site l ⊕ Site l)).map (fun g =>
        ((fun x => Real.sqrt v * g (.inl x)), fun x => Real.sqrt v * g (.inr x))) =
      (fieldLaw fun _ : Site l => v).prod (fieldLaw fun _ : Site l => v) := by
  have hm : Measurable fun (g : Site l → ℝ) x => Real.sqrt v * g x := by fun_prop
  have h1 := (measurePreserving_sumPiEquivProdPi (X := fun _ : Site l ⊕ Site l => ℝ)
    (fun _ => gaussianReal 0 1)).map_eq
  have hp : IsProbabilityMeasure (stdGauss (Site l)) := by unfold stdGauss; infer_instance
  rw [← interp_map_std (w := fun _ : Site l => v) (fun _ => hv), Measure.map_prod_map _ _ hm hm]
  unfold stdGauss
  rw [← h1, Measure.map_map (hm.prodMap hm) (MeasurableEquiv.measurable _)]
  rfl

/-- The path of §22.2 [sub:restart-2] in standard coordinates is `√τ Φ + √(1−τ) Ψ`, with the
values of `Φ` and `Ψ` on the basis. -/
private lemma interp_path {cg : CellGrid l} {o : Site l → Site l} {n : ℝ}
    (hs : CellSampling cg o n) (v : ℝ) :
    ∃ Φ Ψ : (Site l ⊕ Site l → ℝ) →L[ℝ] (Site l → ℝ) × (Site l → ℝ),
      (∀ (τ : ℝ) g, pairPath cg o n τ
          ((fun x => Real.sqrt v * g (.inl x)), fun x => Real.sqrt v * g (.inr x)) =
        Real.sqrt τ • Φ g + Real.sqrt (1 - τ) • Ψ g) ∧
      (∀ j, Φ (Pi.single (.inl j) 1) =
        Real.sqrt v • (dirFst j + (n / Real.sqrt (cellCard cg j)) • dirSnd (o j))) ∧
      (∀ j, Φ (Pi.single (.inr j) 1) = 0) ∧
      (∀ j, Ψ (Pi.single (.inl j) 1) = 0) ∧
      ∀ j, Ψ (Pi.single (.inr j) 1) =
        (Real.sqrt v * (n / Real.sqrt (cellCard cg j))) • (dirFst (o j) + dirSnd (o j)) := by
  obtain ⟨G, hG⟩ := interp_groupField_clm cg o n
  obtain ⟨P, hP⟩ : ∃ P : (Site l ⊕ Site l → ℝ) →L[ℝ] (Site l → ℝ),
      ∀ g x, P g x = Real.sqrt v * g (.inl x) :=
    ⟨ContinuousLinearMap.pi fun x => Real.sqrt v • ContinuousLinearMap.proj (.inl x),
      fun _ _ => rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : (Site l ⊕ Site l → ℝ) →L[ℝ] (Site l → ℝ),
      ∀ g x, Q g x = Real.sqrt v * g (.inr x) :=
    ⟨ContinuousLinearMap.pi fun x => Real.sqrt v • ContinuousLinearMap.proj (.inr x),
      fun _ _ => rfl⟩
  have hPl : ∀ j, P (Pi.single (.inl j) 1) = Real.sqrt v • Pi.single j 1 := fun j => by
    funext x
    simp [hP, Pi.single_apply]
  have hPr : ∀ j, P (Pi.single (.inr j) 1) = 0 := fun j => by
    funext x
    simp [hP]
  have hQl : ∀ j, Q (Pi.single (.inl j) 1) = 0 := fun j => by
    funext x
    simp [hQ]
  have hQr : ∀ j, Q (Pi.single (.inr j) 1) = Real.sqrt v • Pi.single j 1 := fun j => by
    funext x
    simp [hQ, Pi.single_apply]
  have hGs : ∀ j, G (Pi.single j 1) =
      (n / Real.sqrt (cellCard cg j)) • Pi.single (o j) 1 := fun j => by
    rw [hG, interp_groupField_single hs, mul_one, ← Pi.single_smul, smul_eq_mul, mul_one]
  refine ⟨P.prod (G.comp P), (G.comp Q).prod (G.comp Q), fun τ g => ?_, fun j => ?_,
    fun j => ?_, fun j => ?_, fun j => ?_⟩
  · have e1 : (fun x => Real.sqrt v * g (.inl x)) = P g := funext fun x => (hP g x).symm
    have e2 : (fun x => Real.sqrt v * g (.inr x)) = Q g := funext fun x => (hQ g x).symm
    simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply, Prod.smul_mk,
      Prod.mk_add_mk, e1, e2]
    unfold pairPath
    rw [← hG (P g), ← hG (Q g)]
    rfl
  · rw [ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply, hPl, map_smul, hGs]
    simp [dirFst, dirSnd, Prod.smul_mk, Prod.mk_add_mk]
  · rw [ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply, hPr, map_zero,
      Prod.mk_zero_zero]
  · rw [ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply, hQl, map_zero,
      Prod.mk_zero_zero]
  · rw [ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply, hQr, map_smul, hGs,
      smul_smul]
    simp [dirFst, dirSnd, Prod.smul_mk, Prod.mk_add_mk]

/-! ### The marginal laws -/

/-- The characteristic function of the standard Gaussian vector, for the laws of §22.2
[sub:restart-2]. -/
private lemma interp_charFunDual_std {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L : StrongDual ℝ (ι → ℝ)) :
    charFunDual (stdGauss ι) L =
      Complex.exp (-((∑ i, L (Pi.single i 1) ^ 2 : ℝ) : ℂ) / 2) := by
  have e : ∀ i, charFunDual (gaussianReal 0 1)
      (L.comp (ContinuousLinearMap.single ℝ (fun _ : ι => ℝ) i)) =
        Complex.exp (-((L (Pi.single i 1) ^ 2 : ℝ) : ℂ) / 2) := fun i => by
    have h1 : charFunDual (gaussianReal 0 1)
        (L.comp (ContinuousLinearMap.single ℝ (fun _ : ι => ℝ) i)) =
          charFun (gaussianReal 0 1) (L (Pi.single i 1)) := by
      rw [charFunDual_apply, charFun_apply_real]
      refine integral_congr_ae (ae_of_all _ fun t => ?_)
      have h2 : L.comp (ContinuousLinearMap.single ℝ (fun _ : ι => ℝ) i) t =
          L (Pi.single i 1) * t := by
        have h3 : (Pi.single i t : ι → ℝ) = t • Pi.single i 1 := by
          rw [← Pi.single_smul, smul_eq_mul, mul_one]
        change L (Pi.single i t) = _
        rw [h3, map_smul, smul_eq_mul, mul_comm]
      simp only [h2, Complex.ofReal_mul]
    rw [h1, charFun_gaussianReal]
    congr 1
    push_cast
    ring
  unfold stdGauss
  rw [charFunDual_pi]
  simp only [e]
  rw [← Complex.exp_sum]
  congr 1
  push_cast
  rw [← Finset.sum_div, Finset.sum_neg_distrib]

/-- A linear image of standard Gaussians with the quadratic form of the variances `w` has the law
of independent coordinates, as for the marginals of §22.2 [sub:restart-2]. -/
private lemma interp_linear_law {ι : Type*} [Fintype ι] [DecidableEq ι]
    (T : (ι → ℝ) →L[ℝ] (Site l → ℝ)) {w : Site l → ℝ} (hw : ∀ x, 0 ≤ w x)
    (h : ∀ L : StrongDual ℝ (Site l → ℝ),
      ∑ i, L (T (Pi.single i 1)) ^ 2 = ∑ x, w x * L (Pi.single x 1) ^ 2) :
    (stdGauss ι).map T = fieldLaw w := by
  have hp : IsProbabilityMeasure (stdGauss ι) := by unfold stdGauss; infer_instance
  have hp' : IsProbabilityMeasure (stdGauss (Site l)) := by unfold stdGauss; infer_instance
  obtain ⟨M, hM⟩ : ∃ M : (Site l → ℝ) →L[ℝ] (Site l → ℝ),
      ∀ g x, M g x = Real.sqrt (w x) * g x :=
    ⟨ContinuousLinearMap.pi fun x => Real.sqrt (w x) • ContinuousLinearMap.proj x, fun _ _ => rfl⟩
  have e : (fun g x => Real.sqrt (w x) * g x) = M := funext fun g => funext fun x => (hM g x).symm
  rw [← interp_map_std hw, e]
  refine Measure.ext_of_charFunDual (funext fun L => ?_)
  rw [charFunDual_map, charFunDual_map, interp_charFunDual_std, interp_charFunDual_std]
  have hs : ∀ x, L (M (Pi.single x 1)) = Real.sqrt (w x) * L (Pi.single x 1) := fun x => by
    have h1 : M (Pi.single x 1) = Real.sqrt (w x) • Pi.single x 1 := by
      funext y
      rw [hM, Pi.smul_apply, smul_eq_mul]
      rcases eq_or_ne y x with rfl | hy
      · rfl
      · rw [Pi.single_eq_of_ne hy, mul_zero, mul_zero]
    rw [h1, map_smul, smul_eq_mul]
  have key : ∑ i, (L.comp T) (Pi.single i 1) ^ 2 = ∑ x, (L.comp M) (Pi.single x 1) ^ 2 := by
    simp only [ContinuousLinearMap.comp_apply]
    rw [h L]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [hs, mul_pow, Real.sq_sqrt (hw x)]
  rw [key]

/-- The marginal laws of the path of §22.2 [sub:restart-2]: independent coordinates with the
variances of `mixVar` for the first field, and of `groupVar` for the second. -/
theorem pairPath_law {l : ℕ} [NeZero l] {cg : CellGrid l} {o : Site l → Site l} {n v τ : ℝ}
    (hs : CellSampling cg o n) (hv : 0 ≤ v) (h0 : 0 ≤ τ) (h1 : τ ≤ 1) :
    ((fieldLaw fun _ : Site l => v).prod (fieldLaw fun _ : Site l => v)).map
        (fun p => (pairPath cg o n τ p).1) = fieldLaw (mixVar o n v τ) ∧
      ((fieldLaw fun _ : Site l => v).prod (fieldLaw fun _ : Site l => v)).map
        (fun p => (pairPath cg o n τ p).2) = fieldLaw (groupVar o n v) := by
  obtain ⟨Φ, Ψ, hpath, hΦl, hΦr, hΨl, hΨr⟩ := interp_path hs v
  have h1' : 0 ≤ 1 - τ := by linarith
  have hgr : ∀ x, 0 ≤ groupVar o n v x := fun x => by
    unfold groupVar
    split_ifs
    · exact mul_nonneg (sq_nonneg _) hv
    · exact le_rfl
  have hmix : ∀ x, 0 ≤ mixVar o n v τ x := fun x =>
    add_nonneg (mul_nonneg h1' (hgr x)) (mul_nonneg h0 hv)
  have hlaw : ∀ f : (Site l → ℝ) × (Site l → ℝ) →L[ℝ] (Site l → ℝ),
      ((fieldLaw fun _ : Site l => v).prod (fieldLaw fun _ : Site l => v)).map
          (fun p => f (pairPath cg o n τ p)) =
        (stdGauss (Site l ⊕ Site l)).map
          (f.comp (Real.sqrt τ • Φ + Real.sqrt (1 - τ) • Ψ)) := fun f => by
    have hc : Continuous fun p => f (pairPath cg o n τ p) :=
      f.continuous.comp (interp_path_continuous cg o n τ)
    rw [← interp_prod_law hv, Measure.map_map hc.measurable (by fun_prop)]
    refine congrArg (fun k => Measure.map k (stdGauss (Site l ⊕ Site l))) (funext fun g => ?_)
    exact congrArg f (hpath τ g)
  have hsum : ∀ c : Site l → ℝ, ∑ j, (n / Real.sqrt (cellCard cg j)) ^ 2 * c (o j) ^ 2 =
      n ^ 2 * ∑ x, if o x = x then c x ^ 2 else 0 := fun c => by
    rw [interp_sum_weight hs (fun x => c x ^ 2), interp_sum_image hs (fun x => c x ^ 2)]
  have hgrsum : ∀ c : Site l → ℝ, ∑ x, groupVar o n v x * c x ^ 2 =
      n ^ 2 * v * ∑ x, if o x = x then c x ^ 2 else 0 := fun c => by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    unfold groupVar
    split_ifs
    · rfl
    · rw [zero_mul, mul_zero]
  have hsq : ∀ (a b : ℝ), 0 ≤ a → ∀ c : ℝ,
      (Real.sqrt a * (Real.sqrt v * b) * c) ^ 2 = a * v * (b ^ 2 * c ^ 2) := fun a b ha c => by
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt ha, Real.sq_sqrt hv]
    ring
  constructor
  · refine (hlaw (ContinuousLinearMap.fst ℝ _ _)).trans
      (interp_linear_law _ hmix fun L => ?_)
    obtain ⟨c, hc⟩ : ∃ c : Site l → ℝ, ∀ x, c x = L (Pi.single x 1) := ⟨_, fun _ => rfl⟩
    have hl : ∀ j, L (((ContinuousLinearMap.fst ℝ _ _).comp
        (Real.sqrt τ • Φ + Real.sqrt (1 - τ) • Ψ)) (Pi.single (.inl j) 1)) =
          Real.sqrt τ * (Real.sqrt v * 1) * c j := fun j => by
      simp [hΦl, hΨl, hc, dirFst, dirSnd]
      ring
    have hr : ∀ j, L (((ContinuousLinearMap.fst ℝ _ _).comp
        (Real.sqrt τ • Φ + Real.sqrt (1 - τ) • Ψ)) (Pi.single (.inr j) 1)) =
          Real.sqrt (1 - τ) * (Real.sqrt v * (n / Real.sqrt (cellCard cg j))) * c (o j) :=
      fun j => by
        simp [hΦr, hΨr, hc, dirFst, dirSnd]
        ring
    have e1 : ∑ j, (Real.sqrt τ * (Real.sqrt v * 1) * c j) ^ 2 = τ * v * ∑ x, c x ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hsq _ _ h0, one_pow, one_mul]
    have e2 : ∑ j, (Real.sqrt (1 - τ) * (Real.sqrt v * (n / Real.sqrt (cellCard cg j))) *
        c (o j)) ^ 2 = (1 - τ) * v * (n ^ 2 * ∑ x, if o x = x then c x ^ 2 else 0) := by
      rw [← hsum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => hsq _ _ h1' _
    rw [Fintype.sum_sum_type]
    simp only [hl, hr, ← hc]
    rw [e1, e2]
    have e : ∑ x, mixVar o n v τ x * c x ^ 2 =
        (1 - τ) * (∑ x, groupVar o n v x * c x ^ 2) + τ * v * ∑ x, c x ^ 2 := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      unfold mixVar
      ring
    rw [e, hgrsum]
    ring
  · refine (hlaw (ContinuousLinearMap.snd ℝ _ _)).trans
      (interp_linear_law _ hgr fun L => ?_)
    obtain ⟨c, hc⟩ : ∃ c : Site l → ℝ, ∀ x, c x = L (Pi.single x 1) := ⟨_, fun _ => rfl⟩
    have hl : ∀ j, L (((ContinuousLinearMap.snd ℝ _ _).comp
        (Real.sqrt τ • Φ + Real.sqrt (1 - τ) • Ψ)) (Pi.single (.inl j) 1)) =
          Real.sqrt τ * (Real.sqrt v * (n / Real.sqrt (cellCard cg j))) * c (o j) := fun j => by
      simp [hΦl, hΨl, hc, dirFst, dirSnd]
      ring
    have hr : ∀ j, L (((ContinuousLinearMap.snd ℝ _ _).comp
        (Real.sqrt τ • Φ + Real.sqrt (1 - τ) • Ψ)) (Pi.single (.inr j) 1)) =
          Real.sqrt (1 - τ) * (Real.sqrt v * (n / Real.sqrt (cellCard cg j))) * c (o j) :=
      fun j => by
        simp [hΦr, hΨr, hc, dirFst, dirSnd]
        ring
    have e : ∀ a : ℝ, 0 ≤ a →
        ∑ j, (Real.sqrt a * (Real.sqrt v * (n / Real.sqrt (cellCard cg j))) * c (o j)) ^ 2 =
          a * v * (n ^ 2 * ∑ x, if o x = x then c x ^ 2 else 0) := fun a ha => by
      rw [← hsum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => hsq _ _ ha _
    rw [Fintype.sum_sum_type]
    simp only [hl, hr, ← hc]
    rw [e _ h0, e _ h1', hgrsum]
    ring

/-! ### The generator -/

/-- `∂_b∂_aF` of a `C²` test is the second derivative at `(b, a)`, for (22.6) [eq:G31]. -/
private lemma interp_secDeriv {F : (Site l → ℝ) × (Site l → ℝ) → ℂ} (hF : ContDiff ℝ 2 F)
    (p a b : (Site l → ℝ) × (Site l → ℝ)) :
    secDeriv F p a b = fderiv ℝ (fderiv ℝ F) p b a := by
  have hd : ContDiff ℝ 1 (fderiv ℝ F) := hF.fderiv_right (by norm_num)
  have h := (ContinuousLinearMap.apply ℝ ℂ a).hasFDerivAt.comp p
    (hd.differentiable one_ne_zero p).hasFDerivAt
  exact DFunLike.congr_fun h.fderiv b

/-- The generator (22.6) [eq:G31] as half the difference of the two sums over the coordinates:
the second field cancels in every cell. -/
private lemma interp_gen {cg : CellGrid l} {o : Site l → Site l} {n : ℝ}
    (hs : CellSampling cg o n) (v : ℝ) {F : (Site l → ℝ) × (Site l → ℝ) → ℂ}
    (hF : ContDiff ℝ 2 F) (p : (Site l → ℝ) × (Site l → ℝ)) :
    ((v / 2 : ℝ) : ℂ) * ∑ j,
      (fderiv ℝ (fderiv ℝ F) p
          (dirFst j + (n / Real.sqrt (cellCard cg j)) • dirSnd (o j))
          (dirFst j + (n / Real.sqrt (cellCard cg j)) • dirSnd (o j)) -
        ((n / Real.sqrt (cellCard cg j) : ℝ) : ℂ) ^ 2 *
          fderiv ℝ (fderiv ℝ F) p (dirFst (o j) + dirSnd (o j)) (dirFst (o j) + dirSnd (o j))) =
      genPair cg o n v F p := by
  unfold genPair
  simp only [interp_secDeriv hF]
  obtain ⟨S, hS⟩ : ∃ S, fderiv ℝ (fderiv ℝ F) p = S := ⟨_, rfl⟩
  have hsym : ∀ a b, S a b = S b a := fun a b => by
    rw [← hS]
    exact (hF.contDiffAt.isSymmSndFDerivAt (n := 2)
      (by rw [minSmoothness_of_isRCLikeNormedField])).eq a b
  simp only [hS]
  have hterm : ∀ j, S (dirFst j + (n / Real.sqrt (cellCard cg j)) • dirSnd (o j))
        (dirFst j + (n / Real.sqrt (cellCard cg j)) • dirSnd (o j)) -
      ((n / Real.sqrt (cellCard cg j) : ℝ) : ℂ) ^ 2 *
        S (dirFst (o j) + dirSnd (o j)) (dirFst (o j) + dirSnd (o j)) =
      (S (dirFst j) (dirFst j) - ((n / Real.sqrt (cellCard cg j) : ℝ) : ℂ) ^ 2 *
          S (dirFst (o j)) (dirFst (o j))) +
        2 * (((n / Real.sqrt (cellCard cg j) : ℝ) : ℂ) * S (dirSnd (o j)) (dirFst j) -
          ((n / Real.sqrt (cellCard cg j) : ℝ) : ℂ) ^ 2 *
            S (dirSnd (o j)) (dirFst (o j))) := fun j => by
    simp only [map_add, map_smul, _root_.add_apply,
      _root_.smul_apply, Complex.real_smul]
    rw [hsym (dirFst j) (dirSnd (o j)), hsym (dirFst (o j)) (dirSnd (o j))]
    ring
  have hcell : ∀ w ∈ Finset.univ.image o,
      (∑ j with cg.cell j = cg.cell w,
        ((S (dirFst j) (dirFst j) - ((n / Real.sqrt (cellCard cg j) : ℝ) : ℂ) ^ 2 *
            S (dirFst (o j)) (dirFst (o j))) +
          2 * (((n / Real.sqrt (cellCard cg j) : ℝ) : ℂ) * S (dirSnd (o j)) (dirFst j) -
            ((n / Real.sqrt (cellCard cg j) : ℝ) : ℂ) ^ 2 *
              S (dirSnd (o j)) (dirFst (o j))))) =
      ((∑ j with cg.cell j = cg.cell w, S (dirFst j) (dirFst j)) -
          (n : ℂ) ^ 2 * S (dirFst w) (dirFst w)) +
        2 * (((n / Real.sqrt (cellCard cg w) : ℝ) : ℂ) *
            (∑ j with cg.cell j = cg.cell w, S (dirSnd w) (dirFst j)) -
          (n : ℂ) ^ 2 * S (dirSnd w) (dirFst w)) := by
    intro w hw
    have e : ∀ j ∈ Finset.univ.filter (fun j => cg.cell j = cg.cell w),
        ((S (dirFst j) (dirFst j) - ((n / Real.sqrt (cellCard cg j) : ℝ) : ℂ) ^ 2 *
            S (dirFst (o j)) (dirFst (o j))) +
          2 * (((n / Real.sqrt (cellCard cg j) : ℝ) : ℂ) * S (dirSnd (o j)) (dirFst j) -
            ((n / Real.sqrt (cellCard cg j) : ℝ) : ℂ) ^ 2 *
              S (dirSnd (o j)) (dirFst (o j)))) =
        ((S (dirFst j) (dirFst j) - ((n / Real.sqrt (cellCard cg w) : ℝ) : ℂ) ^ 2 *
            S (dirFst w) (dirFst w)) +
          2 * (((n / Real.sqrt (cellCard cg w) : ℝ) : ℂ) * S (dirSnd w) (dirFst j) -
            ((n / Real.sqrt (cellCard cg w) : ℝ) : ℂ) ^ 2 * S (dirSnd w) (dirFst w))) :=
      fun j hj => by
        have h := interp_in_cell hs hw (Finset.mem_filter.1 hj).2
        rw [h.1, h.2]
    have hN : ((Finset.univ.filter fun j => cg.cell j = cg.cell w).card : ℂ) *
        ((n / Real.sqrt (cellCard cg w) : ℝ) : ℂ) ^ 2 = (n : ℂ) ^ 2 := by
      exact_mod_cast congrArg (fun t : ℝ => (t : ℂ)) (interp_cell_weight cg n w)
    rw [Finset.sum_congr rfl e, ← hN]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
      ← Finset.mul_sum]
    ring
  rw [Finset.sum_congr rfl fun j _ => hterm j, interp_sum_cells hs,
    Finset.sum_congr rfl hcell, Finset.sum_add_distrib, ← Finset.mul_sum]
  push_cast
  ring

/-- Each coordinate of a standard Gaussian vector is integrable, for the differentiation in
(22.6) [eq:G31]. -/
private lemma interp_integrable_coord {ι : Type*} [Fintype ι] (i : ι) :
    Integrable (fun g : ι → ℝ => g i) (stdGauss ι) := by
  have h : Integrable (fun t : ℝ => t) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable le_rfl
  exact (measurePreserving_eval (fun _ : ι => gaussianReal 0 1) i).integrable_comp_of_integrable h

/-- The norm of a standard Gaussian vector is integrable, for (22.6) [eq:G31]. -/
private lemma interp_integrable_norm {ι : Type*} [Fintype ι] :
    Integrable (fun g : ι → ℝ => ‖g‖) (stdGauss ι) := by
  have h : Integrable (fun g : ι → ℝ => ∑ i, ‖g i‖) (stdGauss ι) :=
    integrable_finsetSum _ fun i _ => (interp_integrable_coord i).norm
  refine h.mono' (by fun_prop : Continuous fun g : ι → ℝ => ‖g‖).aestronglyMeasurable
    (ae_of_all _ fun g => ?_)
  rw [norm_norm, pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun i _ => norm_nonneg _)]
  exact fun i => Finset.single_le_sum (f := fun i => ‖g i‖) (fun i _ => norm_nonneg _)
    (Finset.mem_univ i)

/-- Gaussian integration by parts summed over the coordinates, for (22.6) [eq:G31]: if `Z = cΦ`
on the coordinates that `Φ` sees, then `E DF(Z)(Φ) = c Σ_i E D²F(Z)(Φe_i)(Φe_i)`. -/
private lemma interp_stein {ι V : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup V]
    [NormedSpace ℝ V] {F : V → ℂ} (hF : ContDiff ℝ 2 F) {B : ℝ}
    (h1 : ∀ p, ‖fderiv ℝ F p‖ ≤ B) (h2 : ∀ p, ‖fderiv ℝ (fderiv ℝ F) p‖ ≤ B)
    (Z Φ : (ι → ℝ) →L[ℝ] V) {c : ℝ}
    (hZ : ∀ i, Φ (Pi.single i 1) = 0 ∨ Z (Pi.single i 1) = c • Φ (Pi.single i 1)) :
    ∫ g, fderiv ℝ F (Z g) (Φ g) ∂stdGauss ι =
      (c : ℂ) * ∫ g, ∑ i, fderiv ℝ (fderiv ℝ F) (Z g) (Φ (Pi.single i 1)) (Φ (Pi.single i 1))
        ∂stdGauss ι := by
  have hp : IsProbabilityMeasure (stdGauss ι) := by unfold stdGauss; infer_instance
  have hB : 0 ≤ B := (norm_nonneg _).trans (h1 0)
  have hd : ContDiff ℝ 1 (fderiv ℝ F) := hF.fderiv_right (by norm_num)
  have hD2 : Continuous (fderiv ℝ (fderiv ℝ F)) := hd.continuous_fderiv one_ne_zero
  have hexp : ∀ g, Φ g = ∑ i, g i • Φ (Pi.single i 1) := fun g => by
    conv_lhs => rw [← Finset.univ_sum_single g]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← map_smul, ← Pi.single_smul, smul_eq_mul, mul_one]
  have hb1 : ∀ e p, ‖fderiv ℝ F p e‖ ≤ B * ‖e‖ := fun e p =>
    (fderiv ℝ F p).le_of_opNorm_le (h1 p) e
  have hb2 : ∀ u e p, ‖fderiv ℝ (fderiv ℝ F) p u e‖ ≤ B * ‖u‖ * ‖e‖ := fun u e p =>
    (fderiv ℝ (fderiv ℝ F) p u).le_of_opNorm_le
      ((fderiv ℝ (fderiv ℝ F) p).le_of_opNorm_le (h2 p) u) e
  have hf : ∀ e : V, ContDiff ℝ 1 fun g => fderiv ℝ F (Z g) e := fun e =>
    (hd.comp Z.contDiff).clm_apply contDiff_const
  have hI : ∀ i, Integrable (fun g : ι → ℝ => (g i : ℂ) * fderiv ℝ F (Z g) (Φ (Pi.single i 1)))
      (stdGauss ι) := fun i => by
    refine ((interp_integrable_coord i).norm.mul_const (B * ‖Φ (Pi.single i 1)‖)).mono'
      ((Complex.continuous_ofReal.comp (continuous_apply i)).mul
        (hf _).continuous).aestronglyMeasurable (ae_of_all _ fun g => ?_)
    rw [norm_mul, Complex.norm_real]
    exact mul_le_mul_of_nonneg_left (hb1 _ _) (norm_nonneg _)
  have hJ : ∀ i, Integrable (fun g : ι → ℝ => fderiv ℝ (fderiv ℝ F) (Z g) (Φ (Pi.single i 1))
      (Φ (Pi.single i 1))) (stdGauss ι) := fun i =>
    Integrable.of_bound (((hD2.comp Z.continuous).clm_apply continuous_const).clm_apply
      continuous_const).aestronglyMeasurable _ (ae_of_all _ fun g => hb2 _ _ _)
  have hstep : ∀ i, ∫ g, (g i : ℂ) * fderiv ℝ F (Z g) (Φ (Pi.single i 1)) ∂stdGauss ι =
      (c : ℂ) * ∫ g, fderiv ℝ (fderiv ℝ F) (Z g) (Φ (Pi.single i 1)) (Φ (Pi.single i 1))
        ∂stdGauss ι := fun i => by
    obtain ⟨e, he⟩ : ∃ e, Φ (Pi.single i 1) = e := ⟨_, rfl⟩
    have hZi := hZ i
    rw [he] at hZi ⊢
    have hfd : ∀ g, HasFDerivAt (fun g => fderiv ℝ F (Z g) e)
        ((ContinuousLinearMap.apply ℝ ℂ e).comp
          ((fderiv ℝ (fderiv ℝ F) (Z g)).comp Z)) g := fun g =>
      (ContinuousLinearMap.apply ℝ ℂ e).hasFDerivAt.comp g
        ((hd.differentiable one_ne_zero (Z g)).hasFDerivAt.comp g Z.hasFDerivAt)
    have hfd' : ∀ g, fderiv ℝ (fun g => fderiv ℝ F (Z g) e) g (Pi.single i 1) =
        fderiv ℝ (fderiv ℝ F) (Z g) (Z (Pi.single i 1)) e := fun g =>
      DFunLike.congr_fun (hfd g).fderiv (Pi.single i 1)
    have hK : ∀ g, ‖fderiv ℝ F (Z g) e‖ ≤ B * ‖e‖ + B * ‖Z‖ * ‖e‖ := fun g =>
      (hb1 _ _).trans (le_add_of_nonneg_right (by positivity))
    have hK' : ∀ g, ‖fderiv ℝ (fun g => fderiv ℝ F (Z g) e) g‖ ≤
        B * ‖e‖ + B * ‖Z‖ * ‖e‖ := fun g => by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => ?_
      have eu : fderiv ℝ (fun g => fderiv ℝ F (Z g) e) g u =
          fderiv ℝ (fderiv ℝ F) (Z g) (Z u) e := DFunLike.congr_fun (hfd g).fderiv u
      rw [eu]
      calc ‖fderiv ℝ (fderiv ℝ F) (Z g) (Z u) e‖ ≤ B * ‖Z u‖ * ‖e‖ := hb2 _ _ _
        _ ≤ B * (‖Z‖ * ‖u‖) * ‖e‖ := by
          gcongr
          exact Z.le_opNorm u
        _ = B * ‖Z‖ * ‖e‖ * ‖u‖ := by ring
        _ ≤ (B * ‖e‖ + B * ‖Z‖ * ‖e‖) * ‖u‖ :=
          mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (norm_nonneg _)
    rw [gauss_ibp (hf e) hK hK' i]
    simp only [hfd']
    rcases hZi with h0 | h0
    · simp [h0]
    · rw [h0, ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun g => ?_)
      simp only [map_smul, _root_.smul_apply, Complex.real_smul]
  have hsplit : ∀ g, fderiv ℝ F (Z g) (Φ g) =
      ∑ i, (g i : ℂ) * fderiv ℝ F (Z g) (Φ (Pi.single i 1)) := fun g => by
    conv_lhs => rw [hexp g]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, Complex.real_smul]
  simp only [hsplit]
  rw [integral_finsetSum _ fun i _ => hI i, integral_finsetSum _ fun i _ => hJ i,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => hstep i

/-- (22.6) [eq:G31]: along the path the expectation of a `C²` test with bounded derivatives is
continuous on `[0, 1]`, and its derivative is the expectation of the generator. -/
theorem pairPath_deriv {l : ℕ} [NeZero l] {cg : CellGrid l} {o : Site l → Site l} {n v : ℝ}
    (hs : CellSampling cg o n) (hv : 0 ≤ v) {F : (Site l → ℝ) × (Site l → ℝ) → ℂ}
    (hF : ContDiff ℝ 2 F) {B : ℝ} (h0 : ∀ p, ‖F p‖ ≤ B) (h1 : ∀ p, ‖fderiv ℝ F p‖ ≤ B)
    (h2 : ∀ p, ‖fderiv ℝ (fderiv ℝ F) p‖ ≤ B) :
    ContinuousOn (fun τ => ∫ p, F (pairPath cg o n τ p)
        ∂((fieldLaw fun _ : Site l => v).prod (fieldLaw fun _ : Site l => v))) (Set.Icc 0 1) ∧
      ∀ τ ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt (fun τ => ∫ p, F (pairPath cg o n τ p)
          ∂((fieldLaw fun _ : Site l => v).prod (fieldLaw fun _ : Site l => v)))
        (∫ p, genPair cg o n v F (pairPath cg o n τ p)
          ∂((fieldLaw fun _ : Site l => v).prod (fieldLaw fun _ : Site l => v))) τ := by
  obtain ⟨Φ, Ψ, hpath, hΦl, hΦr, hΨl, hΨr⟩ := interp_path hs v
  have hp : IsProbabilityMeasure (stdGauss (Site l ⊕ Site l)) := by
    unfold stdGauss; infer_instance
  have hB : 0 ≤ B := (norm_nonneg _).trans (h0 0)
  have hd : ContDiff ℝ 1 (fderiv ℝ F) := hF.fderiv_right (by norm_num)
  have htr : ∀ H : (Site l → ℝ) × (Site l → ℝ) → ℂ, Continuous H → ∀ τ : ℝ,
      ∫ p, H (pairPath cg o n τ p)
          ∂((fieldLaw fun _ : Site l => v).prod (fieldLaw fun _ : Site l => v)) =
        ∫ g, H (Real.sqrt τ • Φ g + Real.sqrt (1 - τ) • Ψ g)
          ∂stdGauss (Site l ⊕ Site l) := fun H hH τ => by
    have hc : Continuous fun p => H (pairPath cg o n τ p) :=
      hH.comp (interp_path_continuous cg o n τ)
    rw [← interp_prod_law hv, integral_map (by fun_prop) hc.aestronglyMeasurable]
    simp only [hpath]
  have hgen : genPair cg o n v F = fun p => ((v / 2 : ℝ) : ℂ) * ∑ j,
      (fderiv ℝ (fderiv ℝ F) p
          (dirFst j + (n / Real.sqrt (cellCard cg j)) • dirSnd (o j))
          (dirFst j + (n / Real.sqrt (cellCard cg j)) • dirSnd (o j)) -
        ((n / Real.sqrt (cellCard cg j) : ℝ) : ℂ) ^ 2 *
          fderiv ℝ (fderiv ℝ F) p (dirFst (o j) + dirSnd (o j)) (dirFst (o j) + dirSnd (o j))) :=
    funext fun p => (interp_gen hs v hF p).symm
  have hD2 : Continuous (fderiv ℝ (fderiv ℝ F)) := hd.continuous_fderiv one_ne_zero
  have hgenc : Continuous (genPair cg o n v F) := by
    rw [hgen]
    refine continuous_const.mul (continuous_finsetSum _ fun j _ => ?_)
    exact ((hD2.clm_apply continuous_const).clm_apply continuous_const).sub
      (continuous_const.mul ((hD2.clm_apply continuous_const).clm_apply continuous_const))
  simp only [htr F hF.continuous]
  have hzc : ∀ x : ℝ, Continuous fun g => Real.sqrt x • Φ g + Real.sqrt (1 - x) • Ψ g :=
    fun x => by fun_prop
  refine ⟨?_, fun τ hτ => ?_⟩
  · refine (continuous_of_dominated (bound := fun _ => B)
      (fun x => (hF.continuous.comp (hzc x)).aestronglyMeasurable)
      (fun x => ae_of_all _ fun g => h0 _) (integrable_const B)
      (ae_of_all _ fun g => ?_)).continuousOn
    exact hF.continuous.comp (by fun_prop)
  obtain ⟨hτ0, hτ1⟩ := hτ
  rw [htr _ hgenc]
  obtain ⟨D, hD⟩ : ∃ D : ℝ → (Site l ⊕ Site l → ℝ) → ℂ, ∀ x g, D x g =
      fderiv ℝ F (Real.sqrt x • Φ g + Real.sqrt (1 - x) • Ψ g)
        ((1 / (2 * Real.sqrt x)) • Φ g + (-(1 / (2 * Real.sqrt (1 - x)))) • Ψ g) :=
    ⟨_, fun _ _ => rfl⟩
  have ha : 0 < τ / 2 := by linarith
  have hb : 0 < (1 - τ) / 2 := by linarith
  have hC : ∀ x ∈ Set.Ioo (τ / 2) ((1 + τ) / 2), ∀ g, ‖D x g‖ ≤
      B * (1 / (2 * Real.sqrt (τ / 2)) * ‖Φ‖ + 1 / (2 * Real.sqrt ((1 - τ) / 2)) * ‖Ψ‖) *
        ‖g‖ := fun x hx g => by
    have hx1 : τ / 2 ≤ x := hx.1.le
    have hx2 : (1 - τ) / 2 ≤ 1 - x := by linarith [hx.2]
    have c1 : 1 / (2 * Real.sqrt x) ≤ 1 / (2 * Real.sqrt (τ / 2)) := by
      have := Real.sqrt_pos.2 ha
      exact one_div_le_one_div_of_le (by positivity) (by gcongr)
    have c2 : 1 / (2 * Real.sqrt (1 - x)) ≤ 1 / (2 * Real.sqrt ((1 - τ) / 2)) := by
      have := Real.sqrt_pos.2 hb
      exact one_div_le_one_div_of_le (by positivity) (by gcongr)
    have n1 : 0 ≤ 1 / (2 * Real.sqrt x) := by positivity
    have n2 : 0 ≤ 1 / (2 * Real.sqrt (1 - x)) := by positivity
    have hv1 : ‖(1 / (2 * Real.sqrt x)) • Φ g + (-(1 / (2 * Real.sqrt (1 - x)))) • Ψ g‖ ≤
        1 / (2 * Real.sqrt (τ / 2)) * (‖Φ‖ * ‖g‖) +
          1 / (2 * Real.sqrt ((1 - τ) / 2)) * (‖Ψ‖ * ‖g‖) := by
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_smul, Real.norm_of_nonneg n1]
        exact mul_le_mul c1 (Φ.le_opNorm g) (norm_nonneg _) (by positivity)
      · rw [norm_smul, norm_neg, Real.norm_of_nonneg n2]
        exact mul_le_mul c2 (Ψ.le_opNorm g) (norm_nonneg _) (by positivity)
    rw [hD]
    refine ((fderiv ℝ F _).le_of_opNorm_le (h1 _) _).trans
      ((mul_le_mul_of_nonneg_left hv1 hB).trans_eq ?_)
    ring
  have hDc : Continuous (D τ) := by
    have e : D τ = fun g => fderiv ℝ F (Real.sqrt τ • Φ g + Real.sqrt (1 - τ) • Ψ g)
        ((1 / (2 * Real.sqrt τ)) • Φ g + (-(1 / (2 * Real.sqrt (1 - τ)))) • Ψ g) :=
      funext fun g => hD τ g
    rw [e]
    exact (hd.continuous.comp (hzc τ)).clm_apply (by fun_prop)
  have hder := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := stdGauss (Site l ⊕ Site l))
    (F := fun x g => F (Real.sqrt x • Φ g + Real.sqrt (1 - x) • Ψ g)) (F' := D) (x₀ := τ)
    (s := Set.Ioo (τ / 2) ((1 + τ) / 2))
    (bound := fun g => B * (1 / (2 * Real.sqrt (τ / 2)) * ‖Φ‖ +
      1 / (2 * Real.sqrt ((1 - τ) / 2)) * ‖Ψ‖) * ‖g‖)
    (Ioo_mem_nhds (by linarith) (by linarith))
    (Filter.Eventually.of_forall fun x => (hF.continuous.comp (hzc x)).aestronglyMeasurable)
    (Integrable.of_bound (hF.continuous.comp (hzc τ)).aestronglyMeasurable B
      (ae_of_all _ fun g => h0 _))
    hDc.aestronglyMeasurable (ae_of_all _ fun g x hx => hC x hx g)
    (interp_integrable_norm.const_mul _)
    (ae_of_all _ fun g x hx => by
      have hx0 : 0 < x := ha.trans hx.1
      have hx1 : 0 < 1 - x := by linarith [hx.2]
      have d1 := (Real.hasDerivAt_sqrt hx0.ne').smul_const (Φ g)
      have d2 := ((Real.hasDerivAt_sqrt hx1.ne').comp x
        ((hasDerivAt_id x).const_sub 1)).smul_const (Ψ g)
      rw [mul_neg_one] at d2
      rw [hD]
      exact (hF.differentiable two_ne_zero _).hasFDerivAt.comp_hasDerivAt x (d1.add d2))
  refine hder.2.congr_deriv ?_
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = Real.sqrt τ • Φ + Real.sqrt (1 - τ) • Ψ := ⟨_, rfl⟩
  have hZg : ∀ g, Real.sqrt τ • Φ g + Real.sqrt (1 - τ) • Ψ g = Z g := fun g => by
    rw [hZ]
    rfl
  have hZΦ : ∀ i, Φ (Pi.single i 1) = 0 ∨ Z (Pi.single i 1) = Real.sqrt τ • Φ (Pi.single i 1) := by
    rintro (j | j)
    · exact Or.inr (by rw [← hZg, hΨl, smul_zero, add_zero])
    · exact Or.inl (hΦr j)
  have hZΨ : ∀ i, Ψ (Pi.single i 1) = 0 ∨
      Z (Pi.single i 1) = Real.sqrt (1 - τ) • Ψ (Pi.single i 1) := by
    rintro (j | j)
    · exact Or.inl (hΨl j)
    · exact Or.inr (by rw [← hZg, hΦr, smul_zero, zero_add])
  have hA := interp_stein hF h1 h2 Z Φ hZΦ
  have hA' := interp_stein hF h1 h2 Z Ψ hZΨ
  have hbd : ∀ W : (Site l ⊕ Site l → ℝ) →L[ℝ] (Site l → ℝ) × (Site l → ℝ),
      Integrable (fun g => fderiv ℝ F (Z g) (W g)) (stdGauss (Site l ⊕ Site l)) := fun W => by
    refine (interp_integrable_norm.const_mul (B * ‖W‖)).mono'
      ((hd.continuous.comp Z.continuous).clm_apply W.continuous).aestronglyMeasurable
      (ae_of_all _ fun g => ?_)
    refine ((fderiv ℝ F _).le_of_opNorm_le (h1 _) _).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (W.le_opNorm g) hB
  have hsi : ∀ W : (Site l ⊕ Site l → ℝ) →L[ℝ] (Site l → ℝ) × (Site l → ℝ),
      Integrable (fun g => ∑ i, fderiv ℝ (fderiv ℝ F) (Z g) (W (Pi.single i 1))
        (W (Pi.single i 1))) (stdGauss (Site l ⊕ Site l)) := fun W =>
    integrable_finsetSum _ fun i _ =>
      Integrable.of_bound (((hD2.comp Z.continuous).clm_apply continuous_const).clm_apply
        continuous_const).aestronglyMeasurable (B * ‖W (Pi.single i 1)‖ * ‖W (Pi.single i 1)‖)
        (ae_of_all _ fun g => (fderiv ℝ (fderiv ℝ F) (Z g) (W (Pi.single i 1))).le_of_opNorm_le
          ((fderiv ℝ (fderiv ℝ F) (Z g)).le_of_opNorm_le (h2 _) _) _)
  have hDs : ∀ g, D τ g = ((1 / (2 * Real.sqrt τ) : ℝ) : ℂ) * fderiv ℝ F (Z g) (Φ g) -
      ((1 / (2 * Real.sqrt (1 - τ)) : ℝ) : ℂ) * fderiv ℝ F (Z g) (Ψ g) := fun g => by
    rw [hD, hZg, map_add, map_smul, map_smul, Complex.real_smul, Complex.real_smul,
      Complex.ofReal_neg, neg_mul, ← sub_eq_add_neg]
  have hhalf : ∀ x : ℝ, 0 < x →
      ((1 / (2 * Real.sqrt x) : ℝ) : ℂ) * (Real.sqrt x : ℂ) = 1 / 2 := fun x hx => by
    have h3 : (Real.sqrt x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 hx).ne'
    push_cast
    field_simp
  have hpt : ∀ g, genPair cg o n v F (Z g) =
      (1 / 2 : ℂ) * (∑ i, fderiv ℝ (fderiv ℝ F) (Z g) (Φ (Pi.single i 1)) (Φ (Pi.single i 1))) -
      (1 / 2 : ℂ) * (∑ i, fderiv ℝ (fderiv ℝ F) (Z g) (Ψ (Pi.single i 1))
        (Ψ (Pi.single i 1))) := fun g => by
    have hvv : (Real.sqrt v : ℂ) * (Real.sqrt v : ℂ) = (v : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hv]
    have e1 : ∑ i, fderiv ℝ (fderiv ℝ F) (Z g) (Φ (Pi.single i 1)) (Φ (Pi.single i 1)) =
        (v : ℂ) * ∑ j, fderiv ℝ (fderiv ℝ F) (Z g)
          (dirFst j + (n / Real.sqrt (cellCard cg j)) • dirSnd (o j))
          (dirFst j + (n / Real.sqrt (cellCard cg j)) • dirSnd (o j)) := by
      rw [Fintype.sum_sum_type]
      simp only [hΦl, hΦr, map_zero, Finset.sum_const_zero, add_zero]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [map_smul, _root_.smul_apply, Complex.real_smul]
      rw [← mul_assoc, hvv]
    have e2 : ∑ i, fderiv ℝ (fderiv ℝ F) (Z g) (Ψ (Pi.single i 1)) (Ψ (Pi.single i 1)) =
        (v : ℂ) * ∑ j, ((n / Real.sqrt (cellCard cg j) : ℝ) : ℂ) ^ 2 *
          fderiv ℝ (fderiv ℝ F) (Z g) (dirFst (o j) + dirSnd (o j))
            (dirFst (o j) + dirSnd (o j)) := by
      rw [Fintype.sum_sum_type]
      simp only [hΨl, hΨr, map_zero, Finset.sum_const_zero, zero_add]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [map_smul, _root_.smul_apply, Complex.real_smul]
      rw [← hvv, Complex.ofReal_mul]
      ring
    rw [← interp_gen hs v hF, e1, e2, Finset.sum_sub_distrib]
    push_cast
    ring
  simp only [hZg, hDs, hpt]
  rw [integral_sub ((hbd Φ).const_mul _) ((hbd Ψ).const_mul _),
    integral_sub ((hsi Φ).const_mul _) ((hsi Ψ).const_mul _), integral_const_mul,
    integral_const_mul, integral_const_mul, integral_const_mul, hA, hA', ← mul_assoc,
    ← mul_assoc, hhalf τ hτ0, hhalf (1 - τ) (by linarith)]

/-! ### The derivatives of an entry -/

/-- The pencil with a spectral term of height `η > 0` is invertible, as after (22.6) [eq:G31]. -/
private lemma interp_det {E η : ℝ} (hη : 0 < η) {ζ : Site l → ℂ} (hζ : ∀ x, η ≤ (ζ x).im)
    (Z : Site l → ℝ) : IsUnit (fieldPencil (respHam Z) E 1 ζ).det := by
  refine isUnit_iff_ne_zero.2 (root_det_ne_zero ?_ one_pos fun x => hη.trans_le (hζ x))
  exact (hopping_isHermitian (l := l)).add
    (isHermitian_diagonal_of_self_adjoint _ (funext fun x => Complex.conj_ofReal (Z x)))

/-- An entry of the pencil at height `η` is at most `1/η`, as after (22.6) [eq:G31]. -/
private lemma interp_bound {E η : ℝ} (hη : 0 < η) {ζ : Site l → ℂ} (hζ : ∀ x, η ≤ (ζ x).im)
    (x y : Site l) (Z : Site l → ℝ) : ‖unitG E ζ Z x y‖ ≤ 1 / η := by
  obtain ⟨M, hM⟩ : ∃ M, M = fieldPencil (respHam Z) E 1 ζ := ⟨_, rfl⟩
  have hdet : IsUnit M.det := hM ▸ interp_det hη hζ Z
  obtain ⟨f, hf⟩ : ∃ f : Site l → ℂ, f = fun z => unitG E ζ Z z y := ⟨_, rfl⟩
  have hMf : M *ᵥ f = Pi.single y 1 := by
    have h1 : f = M⁻¹ *ᵥ Pi.single y 1 := by
      rw [hf, mulVec_single_one, hM]
      rfl
    rw [h1, mulVec_mulVec, mul_nonsing_inv M hdet, one_mulVec]
  have hH : (respHam Z - (E : ℂ) • (1 : Matrix (Site l) (Site l) ℂ)).IsHermitian := by
    refine Matrix.IsHermitian.sub ((hopping_isHermitian (l := l)).add
      (isHermitian_diagonal_of_self_adjoint _ (funext fun x => Complex.conj_ofReal (Z x)))) ?_
    ext a b
    by_cases h : a = b
    · subst h
      simp
    · simp [one_apply_ne h, one_apply_ne (Ne.symm h)]
  have hdec : M = (respHam Z - (E : ℂ) • 1) - diagonal ζ := by
    rw [hM]
    unfold fieldPencil
    rw [Complex.ofReal_one, one_smul]
  have hIm : (star f ⬝ᵥ (M *ᵥ f)).im = -∑ z, (ζ z).im * ‖f z‖ ^ 2 := by
    have h0 : (star f ⬝ᵥ ((respHam Z - (E : ℂ) • 1) *ᵥ f)).im = 0 :=
      hH.im_star_dotProduct_mulVec_self f
    rw [hdec, sub_mulVec, dotProduct_sub, Complex.sub_im, h0, zero_sub]
    congr 1
    unfold dotProduct
    rw [Complex.im_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    have e : star f z * (diagonal ζ *ᵥ f) z = ((‖f z‖ ^ 2 : ℝ) : ℂ) * ζ z := by
      rw [mulVec_diagonal, Pi.star_apply, RCLike.star_def, Complex.ofReal_pow,
        ← Complex.conj_mul' (f z)]
      ring
    rw [e, Complex.im_ofReal_mul, mul_comm]
  have hsum : η * ∑ z, ‖f z‖ ^ 2 ≤ ‖f y‖ := by
    have h1 : η * ∑ z, ‖f z‖ ^ 2 ≤ ∑ z, (ζ z).im * ‖f z‖ ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_right (hζ z) (sq_nonneg _)
    have h2 : ‖(star f ⬝ᵥ (M *ᵥ f)).im‖ ≤ ‖f y‖ := by
      rw [hMf, dotProduct_single, mul_one, Pi.star_apply]
      exact (Complex.abs_im_le_norm _).trans (norm_star _).le
    rw [hIm, norm_neg] at h2
    exact h1.trans ((le_abs_self _).trans h2)
  have hfy : ‖f y‖ ≤ 1 / η ∧ ‖f x‖ ≤ 1 / η := by
    have hz : ∀ z, ‖f z‖ ^ 2 ≤ ∑ z, ‖f z‖ ^ 2 := fun z =>
      Finset.single_le_sum (f := fun z => ‖f z‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ z)
    have hy : ‖f y‖ ≤ 1 / η := by
      rw [le_div_iff₀ hη]
      have h3 : η * ‖f y‖ ^ 2 ≤ ‖f y‖ := (mul_le_mul_of_nonneg_left (hz y) hη.le).trans hsum
      rcases (norm_nonneg (f y)).eq_or_lt with h | h
      · rw [← h, zero_mul]
        exact zero_le_one
      · nlinarith
    refine ⟨hy, ?_⟩
    have h4 : ‖f x‖ ^ 2 ≤ (1 / η) ^ 2 := by
      have h5 : η * ‖f x‖ ^ 2 ≤ 1 / η :=
        (mul_le_mul_of_nonneg_left (hz x) hη.le).trans (hsum.trans hy)
      rw [le_div_iff₀ hη] at h5
      rw [div_pow, one_pow, le_div_iff₀ (by positivity)]
      linarith [show ‖f x‖ ^ 2 * η ^ 2 = η * ‖f x‖ ^ 2 * η by ring]
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 h4
  have := hfy.2
  rw [hf] at this
  exact this

open scoped Matrix.Norms.Operator in
/-- An entry is smooth in the potential and `∂_jG(x, y) = −G(x, j)G(j, y)`, after
(22.6) [eq:G31]. -/
private lemma interp_unitG {E η : ℝ} (hη : 0 < η) {ζ : Site l → ℂ} (hζ : ∀ x, η ≤ (ζ x).im)
    (x y : Site l) :
    ContDiff ℝ ∞ (fun Z : Site l → ℝ => unitG E ζ Z x y) ∧
      ∀ (Z : Site l → ℝ) (j : Site l), fderiv ℝ (fun Z => unitG E ζ Z x y) Z (Pi.single j 1) =
        -(unitG E ζ Z x j * unitG E ζ Z j y) := by
  obtain ⟨L, hL⟩ : ∃ L : (Site l → ℝ) →L[ℝ] Matrix (Site l) (Site l) ℂ,
      ∀ h, L h = diagonal fun s => ((h s : ℝ) : ℂ) :=
    ⟨LinearMap.toContinuousLinearMap
      { toFun := fun h => diagonal fun s => ((h s : ℝ) : ℂ)
        map_add' := fun f g => by
          rw [diagonal_add]
          congr 1
          funext s
          simp
        map_smul' := fun c f => by
          rw [RingHom.id_apply, ← diagonal_smul]
          congr 1
          funext s
          simp }, fun _ => rfl⟩
  obtain ⟨A, hA⟩ : ∃ A : Matrix (Site l) (Site l) ℂ,
      A = Anderson2D.hopping l - (E : ℂ) • 1 - diagonal ζ := ⟨_, rfl⟩
  let P : Matrix (Site l) (Site l) ℂ →L[ℝ] ℂ :=
    LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℂ x y)
  have hP : ∀ X, P X = X x y := fun _ => rfl
  have hM : ∀ Z : Site l → ℝ, fieldPencil (respHam Z) E 1 ζ = A + L Z := fun Z => by
    rw [hA, hL]
    unfold fieldPencil respHam
    rw [Complex.ofReal_one, one_smul]
    abel
  have hu : ∀ Z : Site l → ℝ, IsUnit (A + L Z) := fun Z => by
    rw [isUnit_iff_isUnit_det, ← hM]
    exact interp_det hη hζ Z
  have hG : ∀ Z : Site l → ℝ, unitG E ζ Z = Ring.inverse (A + L Z) := fun Z => by
    rw [← hM, ← nonsing_inv_eq_ringInverse]
    rfl
  have hfun : (fun Z : Site l → ℝ => unitG E ζ Z x y) =
      fun Z => P (Ring.inverse (A + L Z)) := by
    funext Z
    rw [hG, hP]
  rw [hfun]
  refine ⟨P.contDiff.comp (contDiff_iff_contDiffAt.2 fun Z => ?_), fun Z j => ?_⟩
  · have h1 : ContDiffAt ℝ ∞ Ring.inverse (A + L Z) := by
      have := contDiffAt_ringInverse ℝ (n := ∞) (hu Z).unit
      rwa [IsUnit.unit_spec] at this
    exact h1.comp Z (contDiff_const.add L.contDiff).contDiffAt
  · have h1 := hasFDerivAt_ringInverse (𝕜 := ℝ) (hu Z).unit
    rw [IsUnit.unit_spec] at h1
    have h2 : HasFDerivAt (fun Z => A + L Z) L Z := L.hasFDerivAt.const_add A
    have h3 := P.hasFDerivAt.comp Z (h1.comp Z h2)
    have h4 : (((hu Z).unit⁻¹ : (Matrix (Site l) (Site l) ℂ)ˣ) : Matrix (Site l) (Site l) ℂ) =
        unitG E ζ Z := by
      rw [hG, ← Ring.inverse_unit, IsUnit.unit_spec]
    have h5 : L (Pi.single j 1) = diagonal (Pi.single j 1) := by
      rw [hL]
      congr 1
      funext s
      rcases eq_or_ne s j with rfl | hs
      · simp
      · simp [hs]
    refine (DFunLike.congr_fun h3.fderiv (Pi.single j 1)).trans ?_
    rw [h4]
    change (-(unitG E ζ Z * L (Pi.single j 1) * unitG E ζ Z)) x y = _
    rw [h5, Matrix.neg_apply, Matrix.mul_apply, Finset.sum_eq_single j]
    · rw [mul_diagonal, Pi.single_eq_same, mul_one]
    · intro s _ hs
      rw [mul_diagonal, Pi.single_eq_of_ne hs, mul_zero, zero_mul]
    · exact fun h => absurd (Finset.mem_univ j) h

/-- After (22.6) [eq:G31]: an entry of the pencil at a positive height `η` is a smooth function of
the potential, at most `1/η` in absolute value, with first derivative `−G(x, j)G(j, y)` and second
derivatives `G(x, k)G(k, j)G(j, y) + G(x, j)G(j, k)G(k, y)`. -/
theorem unitG_deriv {l : ℕ} [NeZero l] {E η : ℝ} (hη : 0 < η) {ζ : Site l → ℂ}
    (hζ : ∀ x, η ≤ (ζ x).im) (x y : Site l) :
    ContDiff ℝ ∞ (fun Z : Site l → ℝ => unitG E ζ Z x y) ∧
      (∀ Z, ‖unitG E ζ Z x y‖ ≤ 1 / η) ∧
      (∀ (Z : Site l → ℝ) (j : Site l), fderiv ℝ (fun Z => unitG E ζ Z x y) Z (Pi.single j 1) =
        -(unitG E ζ Z x j * unitG E ζ Z j y)) ∧
      ∀ (Z : Site l → ℝ) (j k : Site l),
        fderiv ℝ (fun Z' => fderiv ℝ (fun Z => unitG E ζ Z x y) Z' (Pi.single j 1)) Z
            (Pi.single k 1) =
          unitG E ζ Z x k * unitG E ζ Z k j * unitG E ζ Z j y +
            unitG E ζ Z x j * unitG E ζ Z j k * unitG E ζ Z k y := by
  refine ⟨(interp_unitG hη hζ x y).1, interp_bound hη hζ x y, (interp_unitG hη hζ x y).2,
    fun Z j k => ?_⟩
  have hfun : (fun Z' => fderiv ℝ (fun Z => unitG E ζ Z x y) Z' (Pi.single j 1)) =
      fun Z' => -(unitG E ζ Z' x j * unitG E ζ Z' j y) :=
    funext fun Z' => (interp_unitG hη hζ x y).2 Z' j
  have hd : ∀ a b : Site l, DifferentiableAt ℝ (fun Z : Site l → ℝ => unitG E ζ Z a b) Z :=
    fun a b => ((interp_unitG hη hζ a b).1.differentiable (by simp)) Z
  have h := ((hd x j).hasFDerivAt.fun_mul (hd j y).hasFDerivAt).fun_neg
  rw [hfun, h.fderiv]
  simp only [_root_.neg_apply, _root_.add_apply, _root_.smul_apply, smul_eq_mul]
  rw [(interp_unitG hη hζ x j).2, (interp_unitG hη hζ j y).2]
  ring

end AndersonEdge
