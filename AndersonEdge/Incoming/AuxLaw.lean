module

public import AndersonEdge.Incoming.EnergyGrid
public import AndersonEdge.Incoming.MarkMap
public import AndersonEdge.Removal.Start
public import AndersonEdge.Incoming.TileGuard

/-!
# The law at the time `T` on the auxiliary square

§53.1, first item: the joint law of the potential and of the strengths at the end
of the evolution is within `e^{−20T}` of the reference law of independent tiles.
-/

@[expose] public section

open MeasureTheory AndersonEdge.Exposure
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Native

noncomputable section

namespace AndersonEdge.Incoming

/-! ### Linear functionals of independent standard normals -/

/-- The mean of the character `e^{ixs}` of a standard normal variable is `e^{−s²/2}`. -/
private theorem auxLaw_normal (s : ℝ) :
    ∫ x, Complex.exp (((x * s : ℝ) : ℂ) * Complex.I) ∂ProbabilityTheory.gaussianReal 0 1 =
      Complex.exp (-((s ^ 2 : ℝ) : ℂ) / 2) := by
  have h := ProbabilityTheory.charFun_gaussianReal (μ := 0) (v := 1) s
  rw [charFun_apply_real] at h
  have e : (fun x : ℝ => Complex.exp (((x * s : ℝ) : ℂ) * Complex.I)) =
      fun x : ℝ => Complex.exp ((s : ℂ) * (x : ℂ) * Complex.I) := by
    funext x
    push_cast
    ring_nf
  rw [e, h]
  push_cast
  ring_nf

/-- The mean of the character of a linear functional of independent standard normals. -/
private theorem auxLaw_char {κ : Type*} [Fintype κ] (c : κ → ℝ) :
    ∫ η, Complex.exp (((∑ m, c m * η m : ℝ) : ℂ) * Complex.I)
        ∂(Measure.pi fun _ : κ => ProbabilityTheory.gaussianReal 0 1) =
      Complex.exp (-((∑ m, c m ^ 2 : ℝ) : ℂ) / 2) := by
  have h : ∀ η : κ → ℝ, Complex.exp (((∑ m, c m * η m : ℝ) : ℂ) * Complex.I) =
      ∏ m, Complex.exp (((η m * c m : ℝ) : ℂ) * Complex.I) := by
    intro η
    rw [← Complex.exp_sum]
    push_cast
    rw [Finset.sum_mul]
    exact congrArg Complex.exp (Finset.sum_congr rfl fun m _ => by ring)
  simp_rw [h]
  rw [integral_fintype_prod_eq_prod
    (fun m (x : ℝ) => Complex.exp (((x * c m : ℝ) : ℂ) * Complex.I))]
  simp_rw [auxLaw_normal]
  rw [← Complex.exp_sum]
  push_cast
  rw [← Finset.sum_neg_distrib, Finset.sum_div]

/-- Two linear functionals of unit norm with disjoint coefficients of independent standard
normals are independent standard normals. -/
private theorem auxLaw_pair {κ : Type*} [Fintype κ] {α β : κ → ℝ} (h : ∀ m, α m * β m = 0)
    (hα : ∑ m, α m ^ 2 = 1) (hβ : ∑ m, β m ^ 2 = 1) :
    MeasurePreserving (fun η : κ → ℝ => (∑ m, α m * η m, ∑ m, β m * η m))
      (Measure.pi fun _ : κ => ProbabilityTheory.gaussianReal 0 1)
      ((ProbabilityTheory.gaussianReal 0 1).prod (ProbabilityTheory.gaussianReal 0 1)) := by
  have hm : Measurable fun η : κ → ℝ => (∑ m, α m * η m, ∑ m, β m * η m) := by fun_prop
  refine ⟨hm, Measure.ext_of_charFunDual (funext fun L => ?_)⟩
  have hL : ∀ a b : ℝ, L (a, b) = a * L (1, 0) + b * L (0, 1) := by
    intro a b
    have e : ((a, b) : ℝ × ℝ) = a • (1, 0) + b • (0, 1) := by simp
    rw [e, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have e : ∀ η : κ → ℝ, L (∑ m, α m * η m, ∑ m, β m * η m) =
      ∑ m, (L (1, 0) * α m + L (0, 1) * β m) * η m := by
    intro η
    rw [hL, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun m _ => by ring
  have hl : ∀ x : ℝ, (L.comp (ContinuousLinearMap.inl ℝ ℝ ℝ)) x = x * L (1, 0) := by
    intro x
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply, hL, zero_mul, add_zero]
  have hr : ∀ x : ℝ, (L.comp (ContinuousLinearMap.inr ℝ ℝ ℝ)) x = x * L (0, 1) := by
    intro x
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply, hL, zero_mul, zero_add]
  have hsum : ∑ m, (L (1, 0) * α m + L (0, 1) * β m) ^ 2 = L (1, 0) ^ 2 + L (0, 1) ^ 2 := by
    have e1 : ∀ m, (L (1, 0) * α m + L (0, 1) * β m) ^ 2 =
        L (1, 0) ^ 2 * α m ^ 2 + L (0, 1) ^ 2 * β m ^ 2 := by
      intro m
      linear_combination (2 * L (1, 0) * L (0, 1)) * h m
    simp_rw [e1]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hα, hβ, mul_one, mul_one]
  rw [charFunDual_prod, charFunDual_apply, charFunDual_apply, charFunDual_apply,
    integral_map hm.aemeasurable (by fun_prop)]
  simp_rw [e, hl, hr]
  rw [auxLaw_char, auxLaw_normal, auxLaw_normal, ← Complex.exp_add, hsum]
  push_cast
  ring_nf

/-- The two orders of the coordinates of a doubly indexed product of copies of one law. -/
private theorem auxLaw_swap {κ ι : Type*} [Fintype κ] [Fintype ι] (μ : Measure ℝ)
    [IsProbabilityMeasure μ] :
    MeasurePreserving (fun (d : κ → ι → ℝ) (x : ι) (m : κ) => d m x)
      (Measure.pi fun _ : κ => Measure.pi fun _ : ι => μ)
      (Measure.pi fun _ : ι => Measure.pi fun _ : κ => μ) := by
  have hm : Measurable fun (d : κ → ι → ℝ) (x : ι) (m : κ) => d m x :=
    Measurable.of_eval fun x => Measurable.of_eval fun m =>
      (measurable_pi_apply x).comp (measurable_pi_apply m)
  refine ⟨hm, (Measure.pi_eq_generateFrom
    (C := fun _ : ι =>
      Set.pi Set.univ '' Set.pi Set.univ fun _ : κ => {s : Set ℝ | MeasurableSet s})
    (fun _ => generateFrom_pi) (fun _ => isPiSystem_pi)
    (fun _ => ⟨fun _ => Set.univ,
      fun _ => ⟨fun _ => Set.univ,
        fun _ _ => show MeasurableSet (Set.univ : Set ℝ) from MeasurableSet.univ, Set.pi_univ _⟩,
      fun _ => measure_lt_top _ _, Set.iUnion_const _⟩) fun S hS => ?_).symm⟩
  choose T hT hTS using hS
  have hT' : ∀ x m, MeasurableSet (T x m) := fun x m => hT x m (Set.mem_univ m)
  have hS' : S = fun x => Set.univ.pi (T x) := funext fun x => (hTS x).symm
  subst hS'
  have hpre : (fun (d : κ → ι → ℝ) (x : ι) (m : κ) => d m x) ⁻¹'
      Set.univ.pi (fun x => Set.univ.pi (T x)) =
        Set.univ.pi fun m => Set.univ.pi fun x => T x m := by
    ext d
    simp only [Set.mem_preimage, Set.mem_univ_pi]
    exact ⟨fun h m x => h x m, fun h x m => h m x⟩
  rw [Measure.map_apply hm (.univ_pi fun x => .univ_pi (hT' x)), hpre, Measure.pi_pi]
  simp only [Measure.pi_pi]
  exact Finset.prod_comm

/-- Two disjoint Gaussian sums over the steps of unit variance at every site are two independent
standard Gaussian fields. -/
private theorem auxLaw_blocks {κ ι : Type*} [Fintype κ] [Fintype ι] {α β : κ → ℝ}
    (h : ∀ m, α m * β m = 0) (hα : ∑ m, α m ^ 2 = 1) (hβ : ∑ m, β m ^ 2 = 1) :
    MeasurePreserving
      (fun d : κ → ι → ℝ => ((fun x => ∑ m, α m * d m x), fun x => ∑ m, β m * d m x))
      (Measure.pi fun _ : κ => Measure.pi fun _ : ι => ProbabilityTheory.gaussianReal 0 1)
      ((Measure.pi fun _ : ι => ProbabilityTheory.gaussianReal 0 1).prod
        (Measure.pi fun _ : ι => ProbabilityTheory.gaussianReal 0 1)) :=
  (measurePreserving_arrowProdEquivProdArrow ℝ ℝ ι
      (fun _ => ProbabilityTheory.gaussianReal 0 1)
      (fun _ => ProbabilityTheory.gaussianReal 0 1)).comp
    ((measurePreserving_pi _ _ fun _ : ι => auxLaw_pair h hα hβ).comp
      (auxLaw_swap (ProbabilityTheory.gaussianReal 0 1)))

/-! ### Tiles and coins -/

/-- A standard Gaussian field on the auxiliary square, read tile by tile, is a family of
independent standard Gaussian tile fields. -/
private theorem auxLaw_tiles (P a : ℕ) [NeZero P] [NeZero a] :
    MeasurePreserving
      (fun (z : Site (P * a * 1) → ℝ) (c : Site a) (i : Fin (P * 1) × Fin (P * 1)) =>
        z (markTileSite P a c i))
      (Measure.pi fun _ => ProbabilityTheory.gaussianReal 0 1)
      (Measure.pi fun _ : Site a => tileGauss (P * 1)) := by
  have hm : Measurable fun (z : Site (P * a * 1) → ℝ) (c : Site a)
      (i : Fin (P * 1) × Fin (P * 1)) => z (markTileSite P a c i) :=
    Measurable.of_eval fun c => Measurable.of_eval fun i => measurable_pi_apply _
  refine ⟨hm, ?_⟩
  rw [← (gauss_tiles P a).map_eq, Measure.map_map hm (gauss_tiles P a).measurable]
  have hid : ((fun (z : Site (P * a * 1) → ℝ) (c : Site a) (i : Fin (P * 1) × Fin (P * 1)) =>
        z (markTileSite P a c i)) ∘ fun (g : Site a → TileField (P * 1)) x =>
          g (tileOf P 1 a x) (tilePos P 1 a x)) = id := by
    funext g c i
    have e : markTileSite P a c i = masked_Site P 1 a c i := rfl
    simp only [Function.comp_apply, id_eq, e, masked_tileOf_site, masked_tilePos_site]
  rw [hid, Measure.map_id]

/-- The uniform law on `[−1/2, 1/2]` is the restriction of the Lebesgue measure. -/
private theorem auxLaw_unif : Anderson2D.Boundary.unifLaw (1 / 2) =
    volume.restrict (Set.Icc (-(1 / 2) : ℝ) (1 / 2)) := by
  unfold Anderson2D.Boundary.unifLaw ProbabilityTheory.cond
  rw [Real.volume_Icc]
  norm_num

/-- The uniform law on `[−1/2, 1/2]` has mass one. -/
private theorem auxLaw_unif_prob : IsProbabilityMeasure (Anderson2D.Boundary.unifLaw (1 / 2)) :=
  ⟨by rw [auxLaw_unif, Measure.restrict_apply_univ, Real.volume_Icc]; norm_num⟩

/-- The coins of the tiles, read at their centres and moved to `[0, 1]`, are independent and
uniform. -/
private theorem auxLaw_coins (P a : ℕ) [NeZero P] [NeZero a] :
    MeasurePreserving (fun (U : Site (P * a * 1) → ℝ) (c : Site a) => tileCoin P a U c)
      (Measure.pi fun _ => Anderson2D.Boundary.unifLaw (1 / 2))
      (Measure.pi fun _ : Site a => volume.restrict (Set.Icc (0 : ℝ) 1)) := by
  have h1 : MeasurePreserving (fun x : ℝ => x + 1 / 2) (Anderson2D.Boundary.unifLaw (1 / 2))
      (volume.restrict (Set.Icc (0 : ℝ) 1)) := by
    have h := (measurePreserving_add_right volume (1 / 2 : ℝ)).restrict_preimage
      (s := Set.Icc (0 : ℝ) 1) measurableSet_Icc
    have e : (fun x : ℝ => x + 1 / 2) ⁻¹' Set.Icc (0 : ℝ) 1 =
        Set.Icc (-(1 / 2) : ℝ) (1 / 2) := by
      rw [Set.preimage_add_const_Icc]
      norm_num
    rwa [e, ← auxLaw_unif] at h
  have : IsProbabilityMeasure (Anderson2D.Boundary.unifLaw (1 / 2)) := auxLaw_unif_prob
  have h2 := (ProbabilityTheory.iIndepFun_pi
    (μ := fun _ : Site (P * a * 1) => Anderson2D.Boundary.unifLaw (1 / 2))
    (X := fun _ (x : ℝ) => x + 1 / 2) fun _ => (measurable_id.add_const _).aemeasurable).precomp
      (masked_centre_injective (b := P) (q := 1) (m := a))
  have h3 := (ProbabilityTheory.iIndepFun_iff_map_fun_eq_pi_map
    (μ := Measure.pi fun _ : Site (P * a * 1) => Anderson2D.Boundary.unifLaw (1 / 2))
    (f := fun (c : Site a) (U : Site (P * a * 1) → ℝ) => U (centreSite P 1 a c) + 1 / 2)
    fun c => Measurable.aemeasurable (by fun_prop)).1 h2
  refine ⟨Measurable.of_eval fun c => (measurable_pi_apply _).add_const _, h3.trans ?_⟩
  refine congrArg Measure.pi (funext fun c => ?_)
  exact (h1.comp (measurePreserving_eval
    (fun _ : Site (P * a * 1) => Anderson2D.Boundary.unifLaw (1 / 2)) (centreSite P 1 a c))).map_eq

/-! ### The sums over the steps -/

/-- A sum over the steps `j ≤ m < k` as a sum over all steps. -/
private theorem auxLaw_range {n j k : ℕ} (hk : k ≤ n) (F : ℕ → ℝ) :
    ∑ m : Fin n, (if j ≤ (m : ℕ) ∧ (m : ℕ) < k then F m else 0) = ∑ m ∈ Finset.Ico j k, F m := by
  rw [Fin.sum_univ_eq_sum_range (fun m => if j ≤ m ∧ m < k then F m else 0) n, ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext m
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
  omega

/-- `c (Z_k − Z_j)` is the linear combination of the draws with the coefficients `c √v_m` at the
steps `j ≤ m < k` and zero at the other steps. -/
private theorem auxLaw_incr {L n : ℕ} [NeZero L] (g : GridNodes n) (γ c : ℝ)
    (ω : GridSpace (Site L) n fun _ => Site L → ℝ) {j k : ℕ} (hjk : j ≤ k) (hk : k ≤ n)
    (x : Site L) :
    c * (ctGridZ g γ ω k x - ctGridZ g γ ω j x) =
      ∑ m : Fin n, (if j ≤ (m : ℕ) ∧ (m : ℕ) < k then c * Real.sqrt (g.stepVarN γ m) else 0) *
        ω.2.1 m x := by
  have e : ∀ m : Fin n,
      (if j ≤ (m : ℕ) ∧ (m : ℕ) < k then c * Real.sqrt (g.stepVarN γ m) else 0) * ω.2.1 m x =
      if j ≤ (m : ℕ) ∧ (m : ℕ) < k then
        c * (Real.sqrt (g.stepVarN γ m) * drawAt ω m x) else 0 := by
    intro m
    have hd : drawAt ω (m : ℕ) = ω.2.1 m := by
      simp only [drawAt, dite_eq_left m.isLt, Fin.eta]
    split_ifs
    · rw [hd, mul_assoc]
    · rw [zero_mul]
  simp_rw [e]
  rw [auxLaw_range hk fun m => c * (Real.sqrt (g.stepVarN γ m) * drawAt ω m x), ← Finset.mul_sum,
    Finset.sum_Ico_eq_sub _ hjk]
  simp only [ctGridZ]

/-- The squared norm of the coefficients is `c²` times the difference of the remaining variances. -/
private theorem auxLaw_var {n : ℕ} (g : GridNodes n) {γ : ℝ} (hγ : 0 ≤ γ) (c : ℝ) {j k : ℕ}
    (hjk : j ≤ k) (hk : k ≤ n) :
    ∑ m : Fin n, (if j ≤ (m : ℕ) ∧ (m : ℕ) < k then c * Real.sqrt (g.stepVarN γ m) else 0) ^ 2 =
      c ^ 2 * (remVar γ (gridTime g j) - remVar γ (gridTime g k)) := by
  have hstep : ∀ m, m < n → g.stepVarN γ m =
      remVar γ (gridTime g m) - remVar γ (gridTime g (m + 1)) := by
    intro m hm
    have h1 : gridTime g m = g.time (Fin.castSucc ⟨m, hm⟩) := by
      unfold gridTime
      exact congrArg g.time (Fin.ext (min_eq_left hm.le))
    have h2 : gridTime g (m + 1) = g.time (Fin.succ ⟨m, hm⟩) := by
      unfold gridTime
      exact congrArg g.time (Fin.ext (min_eq_left (Nat.succ_le_of_lt hm)))
    rw [GridNodes.stepVarN, dite_eq_left hm, GridNodes.stepVar, h1, h2]
  have hnn : ∀ m, m < n → 0 ≤ g.stepVarN γ m := by
    intro m hm
    rw [GridNodes.stepVarN, dite_eq_left hm, GridNodes.stepVar, sub_nonneg]
    unfold remVar
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg ?_)) hγ
    exact (g.strictMono (Fin.castSucc_lt_succ (i := ⟨m, hm⟩))).le
  have e : ∀ m : Fin n,
      (if j ≤ (m : ℕ) ∧ (m : ℕ) < k then c * Real.sqrt (g.stepVarN γ m) else 0) ^ 2 =
      if j ≤ (m : ℕ) ∧ (m : ℕ) < k then c ^ 2 * g.stepVarN γ m else 0 := by
    intro m
    split_ifs
    · rw [mul_pow, Real.sq_sqrt (hnn m m.isLt)]
    · exact zero_pow two_ne_zero
  simp_rw [e]
  rw [auxLaw_range hk fun m => c ^ 2 * g.stepVarN γ m, ← Finset.mul_sum]
  have h := Finset.sum_Ico_sub (fun m => -remVar γ (gridTime g m)) hjk
  have h' : ∑ m ∈ Finset.Ico j k, g.stepVarN γ m =
      ∑ m ∈ Finset.Ico j k,
        (-remVar γ (gridTime g (m + 1)) - -remVar γ (gridTime g m)) := by
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [hstep m ((Finset.mem_Ico.1 hm).2.trans_le hk)]
    ring
  rw [h', h]
  ring

/-! ### The clock -/

/-- The two variances of §53.1: `√M e^{s}` times the potential at `i`, and `√M / √(1 − e^{−2s})`
times the increment from `i` to `T`, have unit variance, where `e^{−2s} = (1 − e^{−i})/(1 − e^{−T})`
and `h² = u/(M(1 − e^{−T}))`. -/
private theorem auxLaw_clock {M E : ℝ} (hM : 1 < M) (hu : 100 ≤ edgeU M E) :
    0 < 1 - Real.exp (-(2 * expS (edgeU M E))) ∧
      (Real.sqrt M * Real.exp (expS (edgeU M E))) ^ 2 *
        (1 / edgeU M E * Real.exp (-(-(2 * Real.log (gridMesh M E)))) -
          1 / edgeU M E *
            Real.exp (-(markT (edgeU M E) - 2 * Real.log (gridMesh M E)))) = 1 ∧
      (Real.sqrt M / Real.sqrt (1 - Real.exp (-(2 * expS (edgeU M E))))) ^ 2 *
        (1 / edgeU M E * Real.exp (-(markT (edgeU M E) - 2 * Real.log (gridMesh M E))) -
          1 / edgeU M E *
            Real.exp (-(upT (edgeU M E) - 2 * Real.log (gridMesh M E)))) = 1 := by
  have hM0 : 0 < M := by linarith
  have hu0 : 0 < edgeU M E := by linarith
  have hlog : 1 < Real.log (edgeU M E) := by
    rw [Real.lt_log_iff_exp_lt hu0]
    linarith [Real.exp_one_lt_d9]
  have hT : 0 < upT (edgeU M E) := by
    unfold upT
    positivity
  have hi0 : 0 < markT (edgeU M E) := div_pos hT (by linarith)
  have hiT : markT (edgeU M E) < upT (edgeU M E) := div_lt_self hT hlog
  have hei1 : Real.exp (-markT (edgeU M E)) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have heT : Real.exp (-upT (edgeU M E)) < Real.exp (-markT (edgeU M E)) :=
    Real.exp_lt_exp.2 (by linarith)
  have h1T : 0 < 1 - Real.exp (-upT (edgeU M E)) := by linarith
  have h1i : 0 < 1 - Real.exp (-markT (edgeU M E)) := by linarith
  have hr : Real.exp (-(2 * expS (edgeU M E))) =
      (1 - Real.exp (-markT (edgeU M E))) / (1 - Real.exp (-upT (edgeU M E))) := by
    have e1 : expI (edgeU M E) = markT (edgeU M E) := by
      unfold expI markT upT expP
      rfl
    have e2 : 32 * expP (edgeU M E) = upT (edgeU M E) := by
      unfold upT expP
      rfl
    have e3 : -(2 * expS (edgeU M E)) = Real.log
        ((1 - Real.exp (-markT (edgeU M E))) / (1 - Real.exp (-upT (edgeU M E)))) := by
      unfold expS
      rw [e1, e2]
      ring
    rw [e3, Real.exp_log (div_pos h1i h1T)]
  have hes : Real.exp (expS (edgeU M E)) ^ 2 =
      (1 - Real.exp (-upT (edgeU M E))) / (1 - Real.exp (-markT (edgeU M E))) := by
    have e : Real.exp (expS (edgeU M E)) ^ 2 = (Real.exp (-(2 * expS (edgeU M E))))⁻¹ := by
      rw [← Real.exp_neg, neg_neg, ← Real.exp_natCast_mul]
      norm_num
    rw [e, hr, inv_div]
  have hγ : 0 < edgeU M E * edgeVar M (upT (edgeU M E)) := by
    unfold edgeVar
    exact mul_pos hu0 (div_pos one_pos (mul_pos hM0 h1T))
  have hh : Real.exp (2 * Real.log (gridMesh M E)) =
      edgeU M E * (1 / (M * (1 - Real.exp (-upT (edgeU M E))))) := by
    have e : Real.log (gridMesh M E) =
        Real.log (edgeU M E * edgeVar M (upT (edgeU M E))) / 2 := by
      unfold gridMesh edgeLog
      rw [Real.log_exp]
      ring
    have e' : 2 * (Real.log (edgeU M E * edgeVar M (upT (edgeU M E))) / 2) =
        Real.log (edgeU M E * edgeVar M (upT (edgeU M E))) := by ring
    rw [e, e', Real.exp_log hγ]
    rfl
  have hsh : ∀ t : ℝ, Real.exp (-(t - 2 * Real.log (gridMesh M E))) =
      Real.exp (-t) * Real.exp (2 * Real.log (gridMesh M E)) := by
    intro t
    rw [← Real.exp_add]
    ring_nf
  have hq : 1 - Real.exp (-(2 * expS (edgeU M E))) =
      (Real.exp (-markT (edgeU M E)) - Real.exp (-upT (edgeU M E))) /
        (1 - Real.exp (-upT (edgeU M E))) := by
    rw [hr, eq_div_iff h1T.ne', sub_mul, div_mul_cancel₀ _ h1T.ne']
    ring
  have hq0 : 0 < 1 - Real.exp (-(2 * expS (edgeU M E))) := by
    rw [hq]
    exact div_pos (by linarith) h1T
  refine ⟨hq0, ?_, ?_⟩
  · rw [neg_neg, hsh, hh, mul_pow, Real.sq_sqrt hM0.le, hes]
    have := h1i.ne'
    have := h1T.ne'
    field_simp
  · rw [hsh, hsh, hh, div_pow, Real.sq_sqrt hM0.le, Real.sq_sqrt hq0.le, hq]
    have : Real.exp (-markT (edgeU M E)) - Real.exp (-upT (edgeU M E)) ≠ 0 := by
      exact (sub_pos.2 heT).ne'
    have := h1T.ne'
    field_simp

/-! ### Measurability -/

/-- The values at the centres depend measurably on a parameter. -/
private theorem auxLaw_centres_meas {b q m : ℕ} [NeZero b] [NeZero q] {Ω : Type*}
    [MeasurableSpace Ω] {f : Ω → Site m → ℝ} (hf : ∀ c, Measurable fun w => f w c) :
    Measurable fun w => atCentres b q m (f w) := by
  refine Measurable.of_eval fun x => ?_
  unfold atCentres
  by_cases h : tilePos b q m x = tileCtr b q
  · simp only [h, ite_true]
    exact hf _
  · simp only [h, ite_false]
    exact measurable_const

/-- The potential glued from the tile fields depends measurably on a parameter. -/
private theorem auxLaw_glue_meas {b q m : ℕ} [NeZero b] [NeZero q] {Ω : Type*}
    [MeasurableSpace Ω] (M : ℝ) {f : Ω → Site m → TileField (b * q)}
    (hf : ∀ c, Measurable fun w => f w c) : Measurable fun w => gluePot b q m M (f w) := by
  refine Measurable.of_eval fun x => ?_
  unfold gluePot
  exact ((measurable_pi_apply _).comp (hf _)).div_const _

/-- The exposed law has mass one. -/
private theorem auxLaw_exposed_prob {P : ℕ} (step : ℝ) {mark : TileField P × ℝ → Bool}
    {move : TileField P → TileField P} (h1 : Measurable mark) (h2 : Measurable move) :
    Measurable (fun w : (TileField P × ℝ) × TileField P =>
        (mark w.1, AndersonEdge.Packet.rotField step (move w.1.1) w.2)) ∧
      IsProbabilityMeasure (((tileGauss P).prod (volume.restrict (Set.Icc (0 : ℝ) 1))).prod
        (tileGauss P)) ∧
      IsProbabilityMeasure (exposedLaw step mark move) := by
  have hφ : Measurable fun w : (TileField P × ℝ) × TileField P =>
      (mark w.1, AndersonEdge.Packet.rotField step (move w.1.1) w.2) := by
    refine (h1.comp measurable_fst).prodMk ?_
    have h3 : Measurable fun w : (TileField P × ℝ) × TileField P => move w.1.1 :=
      h2.comp (measurable_fst.comp measurable_fst)
    unfold AndersonEdge.Packet.rotField
    fun_prop
  have : IsProbabilityMeasure (tileGauss P) := by unfold tileGauss; infer_instance
  have : IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) := ⟨by simp⟩
  refine ⟨hφ, inferInstance, ?_⟩
  unfold exposedLaw
  exact (Measure.isProbabilityMeasure_map_iff hφ.aemeasurable).2 inferInstance

/-- The final potential and the marks of the history on the auxiliary square: tile by tile they are
independent with the exposed law of §46.1 [sub:exposure-1], in the units `M^{−1/2}`. The step `s` is
the one of the clock, `e^{−2s} = (1 − e^{−i})/(1 − e^{−T})`. -/
theorem aux_exposed {P a n : ℕ} [NeZero P] [NeZero a] {M E p : ℝ} (hM : 1 < M)
    (hu : 100 ≤ edgeU M E) {mark : TileField (P * 1) × ℝ → Bool}
    {move : TileField (P * 1) → TileField (P * 1)} (hmark : Measurable mark)
    (hmove : Measurable move) {g : GridNodes n}
    {Pr : ∀ _ : Fin (n + 1), Measure (Site (P * a * 1) → ℝ)} [∀ k, IsProbabilityMeasure (Pr k)]
    {k₀ k₁ : Fin (n + 1)} (hg : EnergyGrid (edgeU M E) (gridMesh M E) g Pr k₀ k₁) :
    (gridMeasure Pr).map (fun ω =>
        (ctHistPot 1 (1 / edgeU M E) g k₀ k₁ (markMap P a M (edgeU M E) p mark move) ω n,
          ctHistStr 1 (1 / edgeU M E) g k₀ k₁ (markMap P a M (edgeU M E) p mark move) ω)) =
      (Measure.pi fun _ : Site a => exposedLaw (expS (edgeU M E)) mark move).map fun w =>
        (gluePot P 1 a M fun c => (w c).2, atCentres P 1 a fun c => if (w c).1 then p else 0) := by
  have hM0 : 0 < M := by linarith
  obtain ⟨hq, hc1, hc2⟩ := auxLaw_clock hM hu
  have hk01 : (k₀ : ℕ) ≤ k₁ := (Fin.lt_def.1 hg.lt).le
  have hk1n : (k₁ : ℕ) ≤ n := Nat.lt_succ_iff.1 k₁.isLt
  have hγ : 0 ≤ 1 / edgeU M E := div_nonneg zero_le_one (by linarith)
  -- the clock at the three nodes
  have t0 : gridTime g k₀ = -(2 * Real.log (gridMesh M E)) := by
    have h := hg.start
    unfold physTime at h
    linarith
  have t1 : gridTime g k₁ = markT (edgeU M E) - 2 * Real.log (gridMesh M E) := by
    have h := hg.mark
    unfold physTime at h
    linarith
  have tn : gridTime g n = upT (edgeU M E) - 2 * Real.log (gridMesh M E) := by
    have h := hg.last
    unfold physTime at h
    linarith
  set c₁ := Real.sqrt M * Real.exp (expS (edgeU M E)) with hc₁
  set c₂ := Real.sqrt M / Real.sqrt (1 - Real.exp (-(2 * expS (edgeU M E)))) with hc₂
  set α : Fin n → ℝ := fun m => if (k₀ : ℕ) ≤ (m : ℕ) ∧ (m : ℕ) < (k₁ : ℕ) then
    c₁ * Real.sqrt (g.stepVarN (1 / edgeU M E) m) else 0 with hαdef
  set β : Fin n → ℝ := fun m => if (k₁ : ℕ) ≤ (m : ℕ) ∧ (m : ℕ) < n then
    c₂ * Real.sqrt (g.stepVarN (1 / edgeU M E) m) else 0 with hβdef
  have hαβ : ∀ m, α m * β m = 0 := by
    intro m
    simp only [hαdef, hβdef]
    split_ifs with h1 h2
    · exact absurd h2.1 (not_le.2 h1.2)
    · rw [mul_zero]
    · rw [zero_mul]
    · rw [zero_mul]
  have hα : ∑ m, α m ^ 2 = 1 := by
    rw [hαdef, auxLaw_var g hγ c₁ hk01 hk1n, t0, t1]
    exact hc1
  have hβ : ∑ m, β m ^ 2 = 1 := by
    rw [hβdef, auxLaw_var g hγ c₂ hk1n le_rfl, t1, tn]
    exact hc2
  -- the tile fields and the coins have the law of independent tiles
  have : IsProbabilityMeasure (tileGauss (P * 1)) := by unfold tileGauss; infer_instance
  have : IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) := ⟨by simp⟩
  have : IsProbabilityMeasure (Anderson2D.Boundary.unifLaw (1 / 2)) := auxLaw_unif_prob
  have : IsProbabilityMeasure (Measure.pi fun _ : Site a => tileGauss (P * 1)) := inferInstance
  have : SFinite (Measure.pi fun _ : Site a => tileGauss (P * 1)) := inferInstance
  have : IsProbabilityMeasure
      (Measure.pi fun _ : Site a => volume.restrict (Set.Icc (0 : ℝ) 1)) := inferInstance
  have : SFinite (Measure.pi fun _ : Site a => volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    inferInstance
  have h0 : MeasurePreserving
      (fun ω : GridSpace (Site (P * a * 1)) n fun _ => Site (P * a * 1) → ℝ => (ω.1 k₁, ω.2.1))
      (gridMeasure Pr)
      ((Measure.pi fun _ => Anderson2D.Boundary.unifLaw (1 / 2)).prod
        (Measure.pi fun _ : Fin n => Measure.pi fun _ : Site (P * a * 1) =>
          ProbabilityTheory.gaussianReal 0 1)) := by
    have : IsProbabilityMeasure (stdGauss (Site (P * a * 1))) := by
      unfold stdGauss; infer_instance
    have h := (measurePreserving_eval Pr k₁).prod
      (measurePreserving_fst (μ := Measure.pi fun _ : Fin n => stdGauss (Site (P * a * 1)))
        (ν := stdGauss (Site (P * a * 1))))
    rwa [hg.coin] at h
  have h1 := (auxLaw_coins P a).prod (auxLaw_blocks (ι := Site (P * a * 1)) hαβ hα hβ)
  have h2 := (MeasurePreserving.id
      (Measure.pi fun _ : Site a => volume.restrict (Set.Icc (0 : ℝ) 1))).prod
    ((auxLaw_tiles P a).prod (auxLaw_tiles P a))
  have h3 := (Measure.measurePreserving_swap.prod
      (MeasurePreserving.id (Measure.pi fun _ : Site a => tileGauss (P * 1)))).comp
    ((measurePreserving_prodAssoc
      (Measure.pi fun _ : Site a => volume.restrict (Set.Icc (0 : ℝ) 1))
      (Measure.pi fun _ : Site a => tileGauss (P * 1))
      (Measure.pi fun _ : Site a => tileGauss (P * 1))).symm _)
  have h4 := ((measurePreserving_arrowProdEquivProdArrow (TileField (P * 1)) ℝ (Site a)
      (fun _ => tileGauss (P * 1)) (fun _ => volume.restrict (Set.Icc (0 : ℝ) 1))).symm _).prod
    (MeasurePreserving.id (Measure.pi fun _ : Site a => tileGauss (P * 1)))
  have h5 := (measurePreserving_arrowProdEquivProdArrow (TileField (P * 1) × ℝ)
    (TileField (P * 1)) (Site a)
    (fun _ => (tileGauss (P * 1)).prod (volume.restrict (Set.Icc (0 : ℝ) 1)))
    (fun _ => tileGauss (P * 1))).symm _
  have hΘ : MeasurePreserving
      (fun (ω : GridSpace (Site (P * a * 1)) n fun _ => Site (P * a * 1) → ℝ) (c : Site a) =>
        ((fun i => ∑ m, α m * ω.2.1 m (markTileSite P a c i), tileCoin P a (ω.1 k₁) c),
          fun i => ∑ m, β m * ω.2.1 m (markTileSite P a c i)))
      (gridMeasure Pr)
      (Measure.pi fun _ : Site a =>
        ((tileGauss (P * 1)).prod (volume.restrict (Set.Icc (0 : ℝ) 1))).prod
          (tileGauss (P * 1))) :=
    h5.comp (h4.comp (h3.comp (h2.comp (h1.comp h0))))
  obtain ⟨hφ, hρ, hel⟩ := auxLaw_exposed_prob (expS (edgeU M E)) hmark hmove
  have hF : Measurable fun w : Site a → Bool × TileField (P * 1) =>
      (gluePot P 1 a M fun c => (w c).2,
        atCentres P 1 a fun c => if (w c).1 then p else 0) := by
    refine Measurable.prodMk ?_ ?_
    · exact auxLaw_glue_meas (b := P) (q := 1) M
        (f := fun (w : Site a → Bool × TileField (P * 1)) c => (w c).2)
        fun c => measurable_snd.comp (measurable_pi_apply c)
    · exact auxLaw_centres_meas
        (f := fun (w : Site a → Bool × TileField (P * 1)) c => if (w c).1 then p else 0)
        fun c => (Measurable.of_discrete (f := fun i : Bool => if i then p else 0)).comp
          (measurable_fst.comp (measurable_pi_apply c))
  have hpi : Measurable fun (w : Site a → (TileField (P * 1) × ℝ) × TileField (P * 1))
      (c : Site a) => (mark (w c).1,
        AndersonEdge.Packet.rotField (expS (edgeU M E)) (move (w c).1.1) (w c).2) :=
    Measurable.of_eval fun c => hφ.comp (measurable_pi_apply c)
  have : IsProbabilityMeasure ((((tileGauss (P * 1)).prod
      (volume.restrict (Set.Icc (0 : ℝ) 1))).prod (tileGauss (P * 1))).map
      fun w => (mark w.1,
        AndersonEdge.Packet.rotField (expS (edgeU M E)) (move w.1.1) w.2)) :=
    (Measure.isProbabilityMeasure_map_iff hφ.aemeasurable).2 hρ
  have hexp : exposedLaw (expS (edgeU M E)) mark move =
      (((tileGauss (P * 1)).prod (volume.restrict (Set.Icc (0 : ℝ) 1))).prod
        (tileGauss (P * 1))).map fun w =>
          (mark w.1, AndersonEdge.Packet.rotField (expS (edgeU M E)) (move w.1.1) w.2) := by
    unfold exposedLaw
    rfl
  rw [hexp, ← Measure.pi_map_pi (fun _ => hφ.aemeasurable), ← hΘ.map_eq,
    Measure.map_map hpi hΘ.measurable, Measure.map_map hF (hpi.comp hΘ.measurable)]
  refine Measure.map_congr ?_
  -- the seed at the time zero vanishes
  have hseed : ∀ᵐ ω : GridSpace (Site (P * a * 1)) n (fun _ => Site (P * a * 1) → ℝ)
      ∂gridMeasure Pr, ω.1 k₀ = 0 := by
    have : IsProbabilityMeasure (stdGauss (Site (P * a * 1))) := by
      unfold stdGauss; infer_instance
    have h := (measurePreserving_eval Pr k₀).comp
      (measurePreserving_fst (μ := Measure.pi Pr)
        (ν := (Measure.pi fun _ : Fin n => stdGauss (Site (P * a * 1))).prod
          (stdGauss (Site (P * a * 1)))))
    refine h.quasiMeasurePreserving.ae (p := fun y => y = 0) ?_
    rw [hg.seed, ae_dirac_eq]
    exact Filter.eventually_pure.2 rfl
  filter_upwards [hseed] with ω hω
  set V := ctHistVi 1 (1 / edgeU M E) g k₀ k₁ ω with hVdef
  have hV : ∀ x, c₁ * V x = ∑ m, α m * ω.2.1 m x := by
    intro x
    have e : V x = ctGridZ g (1 / edgeU M E) ω k₁ x - ctGridZ g (1 / edgeU M E) ω k₀ x := by
      simp only [hVdef, ctHistVi, hω, inv_one, one_smul, zero_add, Pi.sub_apply]
    rw [e, hαdef]
    exact auxLaw_incr g _ c₁ ω hk01 hk1n x
  have hW : ∀ x, c₂ * (ctGridZ g (1 / edgeU M E) ω n x - ctGridZ g (1 / edgeU M E) ω k₁ x) =
      ∑ m, β m * ω.2.1 m x := by
    intro x
    rw [hβdef]
    exact auxLaw_incr g _ c₂ ω hk1n le_rfl x
  have hobs : ∀ c, (fun i => ∑ m, α m * ω.2.1 m (markTileSite P a c i)) =
      tileObs P a M (edgeU M E) V c := by
    intro c
    funext i
    rw [← hV]
    rfl
  refine Prod.ext (funext fun x => ?_) ?_
  · have hsite : markTileSite P a (tileOf P 1 a x) (tilePos P 1 a x) = x := masked_site_tile x
    have hx : tileObs P a M (edgeU M E) V (tileOf P 1 a x) (tilePos P 1 a x) = c₁ * V x := by
      simp only [tileObs, hsite, hc₁]
    have hLHS : ctHistPot 1 (1 / edgeU M E) g k₀ k₁ (markMap P a M (edgeU M E) p mark move) ω n x =
        V x + c₁⁻¹ * (move (tileObs P a M (edgeU M E) V (tileOf P 1 a x)) (tilePos P 1 a x) -
            c₁ * V x) +
          (ctGridZ g (1 / edgeU M E) ω n x - ctGridZ g (1 / edgeU M E) ω k₁ x) := by
      simp only [ctHistPot, ← hVdef, markMap, inv_one, one_smul, Pi.add_apply, Pi.sub_apply,
        ← hc₁, hx]
    simp only [Function.comp_apply, gluePot, AndersonEdge.Packet.rotField]
    rw [hLHS, hobs, hsite, ← hW]
    have hsM : Real.sqrt M ≠ 0 := (Real.sqrt_pos.2 hM0).ne'
    have hsq : Real.sqrt (1 - Real.exp (-(2 * expS (edgeU M E)))) ≠ 0 := (Real.sqrt_pos.2 hq).ne'
    have hes : Real.exp (expS (edgeU M E)) ≠ 0 := (Real.exp_pos _).ne'
    rw [hc₁, hc₂, Real.exp_neg]
    field_simp
    ring
  · simp only [ctHistStr, ← hVdef, markMap, Function.comp_apply, hobs]

/-! ### Products of laws -/

/-- The product of probability laws with `σ` as the factor at `j` is the image of `σ` and of the
product of the factors `ν` under the map which puts the value of `σ` at the coordinate `j`. -/
private theorem auxLaw_update {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω]
    (ν : ι → Measure Ω) [∀ i, IsProbabilityMeasure (ν i)] (σ : Measure Ω)
    [IsProbabilityMeasure σ] (j : ι) :
    MeasurePreserving (fun q : Ω × (ι → Ω) => Function.update q.2 j q.1)
      (σ.prod (Measure.pi ν)) (Measure.pi (Function.update ν j σ)) := by
  have hprob : ∀ i, IsProbabilityMeasure (Function.update ν j σ i) := by
    intro i
    rcases eq_or_ne i j with rfl | h
    · rw [Function.update_self]; infer_instance
    · rw [Function.update_of_ne h]; infer_instance
  have hm : Measurable fun q : Ω × (ι → Ω) => Function.update q.2 j q.1 :=
    (measurable_update' (a := j)).comp (measurable_snd.prodMk measurable_fst)
  refine ⟨hm, (Measure.pi_eq fun S hS => ?_).symm⟩
  have hpre : (fun q : Ω × (ι → Ω) => Function.update q.2 j q.1) ⁻¹' Set.univ.pi S =
      S j ×ˢ Set.univ.pi (Function.update S j Set.univ) := by
    ext ⟨x, y⟩
    simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod]
    constructor
    · intro h
      refine ⟨by simpa using h j, fun i => ?_⟩
      rcases eq_or_ne i j with rfl | hi
      · simp
      · simpa [Function.update_of_ne hi] using h i
    · intro h i
      rcases eq_or_ne i j with rfl | hi
      · simpa using h.1
      · simpa [Function.update_of_ne hi] using h.2 i
  rw [Measure.map_apply hm (.univ_pi hS), hpre, Measure.prod_prod, Measure.pi_pi,
    ← Finset.mul_prod_erase Finset.univ (fun i => ν i (Function.update S j Set.univ i))
      (Finset.mem_univ j),
    ← Finset.mul_prod_erase Finset.univ (fun i => Function.update ν j σ i (S i))
      (Finset.mem_univ j)]
  simp only [Function.update_self, measure_univ, one_mul]
  refine congrArg (σ (S j) * ·) (Finset.prod_congr rfl fun i hi => ?_)
  have h := Finset.ne_of_mem_erase hi
  rw [Function.update_of_ne h, Function.update_of_ne h]

/-- The distance of two product laws: if two probability laws differ by at most `ε` on every
measurable set, the integrals of a function with values in `[0, B]` over the products of `k` copies
differ by at most `kBε`. -/
theorem tiles_tv {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] (μ μ' : Measure Ω)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure μ'] {ε B : ℝ} (hε : 0 ≤ ε) (hB : 0 ≤ B)
    (h : ∀ A, MeasurableSet A → |μ.real A - μ'.real A| ≤ ε) {f : (ι → Ω) → ℝ} (hf : Measurable f)
    (hf0 : ∀ w, 0 ≤ f w ∧ f w ≤ B) :
    |∫ w, f w ∂(Measure.pi fun _ => μ) - ∫ w, f w ∂(Measure.pi fun _ => μ')| ≤
      Fintype.card ι * (B * ε) := by
  classical
  have key : ∀ S : Finset ι, |∫ w, f w ∂(Measure.pi fun _ => μ) -
      ∫ w, f w ∂(Measure.pi fun i => if i ∈ S then μ' else μ)| ≤ S.card * (B * ε) := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | insert j S hj ih =>
      set ν : ι → Measure Ω := fun i => if i ∈ S then μ' else μ with hν
      have : ∀ i, IsProbabilityMeasure (ν i) := by
        intro i
        rw [hν]
        dsimp only
        split_ifs <;> infer_instance
      have h1 : Function.update ν j μ = ν := by
        have e : ν j = μ := by simp [hν, hj]
        rw [← e, Function.update_eq_self]
      have h2 : Function.update ν j μ' = fun i => if i ∈ insert j S then μ' else μ := by
        funext i
        rcases eq_or_ne i j with rfl | hi
        · simp
        · rw [Function.update_of_ne hi]
          simp [hν, hi]
      have hint : ∀ (σ : Measure Ω) [IsProbabilityMeasure σ],
          Integrable (fun q : Ω × (ι → Ω) => f (Function.update q.2 j q.1))
            (σ.prod (Measure.pi ν)) := by
        intro σ _
        refine Integrable.of_bound (hf.comp (auxLaw_update ν σ j).measurable).aestronglyMeasurable B
          (ae_of_all _ fun q => ?_)
        rw [Real.norm_of_nonneg (hf0 _).1]
        exact (hf0 _).2
      have hF : ∀ (σ : Measure Ω) [IsProbabilityMeasure σ],
          ∫ w, f w ∂Measure.pi (Function.update ν j σ) =
            ∫ y, ∫ x, f (Function.update y j x) ∂σ ∂Measure.pi ν := by
        intro σ _
        have hU := auxLaw_update ν σ j
        rw [← hU.map_eq, integral_map hU.measurable.aemeasurable hf.aestronglyMeasurable]
        exact integral_prod_symm _ (hint σ)
      have hstep : |∫ w, f w ∂Measure.pi ν -
          ∫ w, f w ∂(Measure.pi fun i => if i ∈ insert j S then μ' else μ)| ≤ B * ε := by
        have e1 := hF μ
        have e2 := hF μ'
        rw [h1] at e1
        rw [h2] at e2
        rw [e1, e2, ← integral_sub (hint μ).integral_prod_right (hint μ').integral_prod_right,
          ← Real.norm_eq_abs]
        refine (norm_integral_le_of_norm_le_const (C := B * ε) (ae_of_all _ fun y => ?_)).trans
          (by rw [probReal_univ, mul_one])
        rw [Real.norm_eq_abs]
        have hsec : Measurable fun x => f (Function.update y j x) :=
          hf.comp (measurable_update y)
        exact ct_tv_integral μ μ' ε B h _ hsec (fun x => (hf0 _).1) fun x => (hf0 _).2
      rw [Finset.card_insert_of_notMem hj]
      push_cast
      rw [add_mul, one_mul]
      refine (abs_sub_le _ (∫ w, f w ∂Measure.pi ν) _).trans (add_le_add ih hstep)
  have h := key Finset.univ
  simp only [Finset.mem_univ, ite_true, Finset.card_univ] at h
  exact h

/-! ### The reference law of one tile -/

/-- The flag and the field of one tile without a second alternative have the law (46.1)
[eq:P35]. -/
private theorem auxLaw_markLaw {b q : ℕ} [NeZero b] [NeZero q] {t : Tile b q} {s : TileScale}
    (ht : t.IsTileLaw s) (hp : s.p' = 0) (ν : Measure ℝ) :
    (t.law s ν).map (fun w => (decide (w.1 = 1), w.2.2)) = markLaw t s ν := by
  have := ht.prior
  have : IsProbabilityMeasure (tileGauss (b * q)) := by unfold tileGauss; infer_instance
  have hsp : SFinite t.present := by unfold Tile.present; infer_instance
  have hsq : SFinite (ENNReal.ofReal s.p • t.present) := inferInstance
  have hφ : Measurable fun w : t.Sample => (decide (w.1 = 1), w.2.2) :=
    ((Measurable.of_discrete (f := fun i : Fin 3 => decide (i = 1))).comp measurable_fst).prodMk
      (measurable_snd.comp measurable_snd)
  have hF : Measurable t.F₁ := ht.meas_dens.lintegral_prod_left'
  have hsnd : t.present.map Prod.snd = (tileGauss (b * q)).withDensity t.F₁ := by
    refine Measure.ext fun A hA => ?_
    have hA' : MeasurableSet (Prod.snd ⁻¹' A : Set (t.Lab × TileField (b * q))) :=
      measurable_snd hA
    unfold Tile.present
    rw [Measure.map_apply measurable_snd hA, withDensity_apply _ hA', withDensity_apply _ hA,
      ← lintegral_indicator hA', ← lintegral_indicator hA,
      lintegral_prod_symm _ (ht.meas_dens.indicator hA').aemeasurable]
    refine lintegral_congr fun x => ?_
    by_cases hx : x ∈ A
    · rw [Set.indicator_of_mem hx]
      exact lintegral_congr fun ℓ => Set.indicator_of_mem (show (ℓ, x) ∈ Prod.snd ⁻¹' A from hx) _
    · rw [Set.indicator_of_notMem hx]
      refine lintegral_eq_zero_of_ae_eq_zero (ae_of_all _ fun ℓ => ?_)
      exact Set.indicator_of_notMem (show (ℓ, x) ∉ Prod.snd ⁻¹' A from hx) _
  have h1 : ((Measure.dirac (1 : Fin 3)).prod (ENNReal.ofReal s.p • t.present)).map
        (fun w : t.Sample => (decide (w.1 = 1), w.2.2)) =
      (Measure.dirac true).prod
        ((tileGauss (b * q)).withDensity fun x => ENNReal.ofReal s.p * t.F₁ x) := by
    have e : (fun w : t.Sample => (decide (w.1 = 1), w.2.2)) ∘ Prod.mk (1 : Fin 3) =
        Prod.mk true ∘ Prod.snd := by
      funext w
      simp
    have e' : (ENNReal.ofReal s.p • t.present).map Prod.snd =
        (tileGauss (b * q)).withDensity fun x => ENNReal.ofReal s.p * t.F₁ x := by
      rw [Measure.map_smul _ measurable_snd.aemeasurable, hsnd]
      exact (withDensity_smul _ hF).symm
    rw [Measure.dirac_prod, Measure.map_map hφ measurable_prodMk_left, Measure.dirac_prod, e,
      ← Measure.map_map measurable_prodMk_left measurable_snd, e']
  have h0 : ((Measure.dirac (0 : Fin 3)).prod
        (t.prior.prod ((tileGauss (b * q)).withDensity (t.absent s ν)))).map
        (fun w : t.Sample => (decide (w.1 = 1), w.2.2)) =
      (Measure.dirac false).prod ((tileGauss (b * q)).withDensity (t.absent s ν)) := by
    have e : (fun w : t.Sample => (decide (w.1 = 1), w.2.2)) ∘ Prod.mk (0 : Fin 3) =
        Prod.mk false ∘ Prod.snd := by
      funext w
      simp
    rw [Measure.dirac_prod, Measure.map_map hφ measurable_prodMk_left, Measure.dirac_prod, e,
      ← Measure.map_map measurable_prodMk_left measurable_snd, Measure.map_snd_prod,
      measure_univ, one_smul]
  unfold Tile.law markLaw
  rw [hp, ENNReal.ofReal_zero, zero_smul, Measure.prod_zero, add_zero, Measure.map_add _ _ hφ,
    h1, h0]

/-- The map of the marks on the auxiliary square is measurable. -/
private theorem auxLaw_marks_meas {P a : ℕ} [NeZero P] [NeZero a] (M u p : ℝ)
    {mark : TileField (P * 1) × ℝ → Bool} {move : TileField (P * 1) → TileField (P * 1)}
    (h1 : Measurable mark) (h2 : Measurable move) : Measurable (markMap P a M u p mark move) := by
  have h3 : ∀ c, Measurable fun w : (Site (P * a * 1) → ℝ) × (Site (P * a * 1) → ℝ) =>
      tileObs P a M u w.1 c := fun c => Measurable.of_eval fun i =>
    measurable_const.mul ((measurable_pi_apply _).comp measurable_fst)
  have h4 : ∀ c, Measurable fun w : (Site (P * a * 1) → ℝ) × (Site (P * a * 1) → ℝ) =>
      tileCoin P a w.2 c := fun c =>
    ((measurable_pi_apply _).comp measurable_snd).add_const _
  refine Measurable.prodMk (Measurable.of_eval fun x => ?_) ?_
  · exact measurable_const.mul
      (((measurable_pi_apply _).comp (h2.comp (h3 _))).sub ((measurable_pi_apply _).comp (h3 _)))
  · exact auxLaw_centres_meas
      (f := fun (w : (Site (P * a * 1) → ℝ) × (Site (P * a * 1) → ℝ)) c =>
        if mark (tileObs P a M u w.1 c, tileCoin P a w.2 c) then p else 0)
      fun c => (Measurable.of_discrete (f := fun i : Bool => if i then p else 0)).comp
        (h1.comp ((h3 c).prodMk (h4 c)))

/-- The potential and the strengths at the end of the history depend measurably on the sample. -/
private theorem auxLaw_hist_meas {L n : ℕ} [NeZero L] (γ : ℝ) (g : GridNodes n)
    (k₀ k₁ : Fin (n + 1)) {Φ : (Site L → ℝ) × (Site L → ℝ) → (Site L → ℝ) × (Site L → ℝ)}
    (hΦ : Measurable Φ) :
    Measurable fun ω : GridSpace (Site L) n fun _ => Site L → ℝ =>
      (ctHistPot 1 γ g k₀ k₁ Φ ω n, ctHistStr 1 γ g k₀ k₁ Φ ω) := by
  have hdraw : ∀ m : ℕ,
      Measurable fun ω : GridSpace (Site L) n (fun _ => Site L → ℝ) => drawAt ω m := by
    intro m
    by_cases hm : m < n
    · simp only [drawAt, dite_eq_left hm]
      exact (measurable_pi_apply _).comp (measurable_fst.comp measurable_snd)
    · simp only [drawAt, dite_eq_right hm]
      exact measurable_const
  have hZ : ∀ k : ℕ,
      Measurable fun ω : GridSpace (Site L) n (fun _ => Site L → ℝ) => ctGridZ g γ ω k :=
    fun k => Measurable.of_eval fun x => Finset.measurable_sum _ fun m _ =>
      measurable_const.mul ((measurable_pi_apply x).comp (hdraw m))
  have hseed : ∀ k : Fin (n + 1),
      Measurable fun ω : GridSpace (Site L) n (fun _ => Site L → ℝ) => ω.1 k :=
    fun k => (measurable_pi_apply k).comp measurable_fst
  have hV : Measurable fun ω : GridSpace (Site L) n (fun _ => Site L → ℝ) =>
      ctHistVi 1 γ g k₀ k₁ ω :=
    (hseed k₀).add (((hZ k₁).sub (hZ k₀)).const_smul (1 : ℝ)⁻¹)
  have hQ := hΦ.comp (hV.prodMk (hseed k₁))
  exact ((hV.add (measurable_fst.comp hQ)).add
    (((hZ n).sub (hZ k₁)).const_smul (1 : ℝ)⁻¹)).prodMk (measurable_snd.comp hQ)

/-- §53.1, first item, for a function of the potential and of the strengths: the
total variation error of all tiles of the auxiliary square is `e^{12T − 1024P} = e^{−20T}`. -/
theorem aux_law {P a n : ℕ} [NeZero P] [NeZero a] {M E η a₀ Bch CΘ C₀ δ : ℝ} {t : Tile P 1}
    {ν : Measure ℝ} (hM : 1 < M) (hu : 100 ≤ edgeU M E)
    (ht : t.IsTileLaw (edgeTile M E η a₀ Bch CΘ C₀)) (hν : IsProbabilityMeasure ν)
    (hR : ∀ᵐ y ∂ν, |y| ≤ (edgeTile M E η a₀ Bch CΘ C₀).R)
    (ha : (a : ℝ) ^ 2 ≤ Real.exp (12 * upT (edgeU M E)))
    {mark : TileField (P * 1) × ℝ → Bool} {move : TileField (P * 1) → TileField (P * 1)}
    (hr : IsRealization t (edgeTile M E η a₀ Bch CΘ C₀) ν (expS (edgeU M E)) δ
      (Real.exp (-(1024 * expP (edgeU M E)))) mark move) {g : GridNodes n}
    {Pr : ∀ _ : Fin (n + 1), Measure (Site (P * a * 1) → ℝ)} [∀ k, IsProbabilityMeasure (Pr k)]
    {k₀ k₁ : Fin (n + 1)} (hg : EnergyGrid (edgeU M E) (gridMesh M E) g Pr k₀ k₁) {B : ℝ}
    {f : (Site (P * a * 1) → ℝ) × (Site (P * a * 1) → ℝ) → ℝ} (hf : Measurable f)
    (hf0 : ∀ w, 0 ≤ f w ∧ f w ≤ B) :
    let s := edgeTile M E η a₀ Bch CΘ C₀
    let Φ := markMap P a M (edgeU M E) (Real.exp (-edgeP M E)) mark move
    |∫ ω, f (ctHistPot 1 (1 / edgeU M E) g k₀ k₁ Φ ω n, ctHistStr 1 (1 / edgeU M E) g k₀ k₁ Φ ω)
          ∂gridMeasure Pr -
        ∫ w, f (gluePot P 1 a M fun c => (w c).2.2, atCentres P 1 a (startStr s w))
          ∂startLaw s t ν a| ≤ B * Real.exp (-(20 * upT (edgeU M E))) := by
  intro s Φ
  obtain ⟨-, -, hexp⟩ := auxLaw_exposed_prob (expS (edgeU M E)) hr.meas_mark hr.meas_move
  have hl : IsProbabilityMeasure (t.law s ν) := t.law_isProbability ht hν hR
  have hφ : Measurable fun w : t.Sample => (decide (w.1 = 1), w.2.2) :=
    ((Measurable.of_discrete (f := fun i : Fin 3 => decide (i = 1))).comp measurable_fst).prodMk
      (measurable_snd.comp measurable_snd)
  have hmk : (t.law s ν).map (fun w => (decide (w.1 = 1), w.2.2)) = markLaw t s ν :=
    auxLaw_markLaw ht (show s.p' = 0 by simp only [s, edgeTile]) ν
  have hq : IsProbabilityMeasure (markLaw t s ν) := by
    rw [← hmk]
    exact (Measure.isProbabilityMeasure_map_iff hφ.aemeasurable).2 hl
  set p := Real.exp (-edgeP M E) with hp
  set Ψ : (Site a → Bool × TileField (P * 1)) →
      (Site (P * a * 1) → ℝ) × (Site (P * a * 1) → ℝ) := fun w =>
    (gluePot P 1 a M fun c => (w c).2, atCentres P 1 a fun c => if (w c).1 then p else 0) with hΨdef
  have hΨ : Measurable Ψ := by
    refine Measurable.prodMk ?_ ?_
    · exact auxLaw_glue_meas (b := P) (q := 1) M
        (f := fun (w : Site a → Bool × TileField (P * 1)) c => (w c).2)
        fun c => measurable_snd.comp (measurable_pi_apply c)
    · exact auxLaw_centres_meas
        (f := fun (w : Site a → Bool × TileField (P * 1)) c => if (w c).1 then p else 0)
        fun c => (Measurable.of_discrete (f := fun i : Bool => if i then p else 0)).comp
          (measurable_fst.comp (measurable_pi_apply c))
  have hB : 0 ≤ B := (hf0 (0, 0)).1.trans (hf0 (0, 0)).2
  have hhist : Measurable fun ω : GridSpace (Site (P * a * 1)) n
        (fun _ => Site (P * a * 1) → ℝ) =>
      (ctHistPot 1 (1 / edgeU M E) g k₀ k₁ Φ ω n, ctHistStr 1 (1 / edgeU M E) g k₀ k₁ Φ ω) :=
    auxLaw_hist_meas _ g k₀ k₁ (auxLaw_marks_meas _ _ _ hr.meas_mark hr.meas_move)
  have e1 : ∫ ω, f (ctHistPot 1 (1 / edgeU M E) g k₀ k₁ Φ ω n,
        ctHistStr 1 (1 / edgeU M E) g k₀ k₁ Φ ω) ∂gridMeasure Pr =
      ∫ w, f (Ψ w) ∂(Measure.pi fun _ : Site a => exposedLaw (expS (edgeU M E)) mark move) := by
    have h1 := aux_exposed (p := p) hM hu hr.meas_mark hr.meas_move hg
    rw [← integral_map hhist.aemeasurable hf.aestronglyMeasurable,
      ← integral_map hΨ.aemeasurable hf.aestronglyMeasurable]
    exact congrArg (fun m => ∫ w, f w ∂m) h1
  have e2 : ∫ w, f (gluePot P 1 a M fun c => (w c).2.2, atCentres P 1 a (startStr s w))
        ∂startLaw s t ν a =
      ∫ w, f (Ψ w) ∂(Measure.pi fun _ : Site a => markLaw t s ν) := by
    have h2 : Measurable fun (w : Site a → t.Sample) (c : Site a) =>
        (decide ((w c).1 = 1), (w c).2.2) :=
      Measurable.of_eval fun c => hφ.comp (measurable_pi_apply c)
    have : IsProbabilityMeasure ((t.law s ν).map fun w => (decide (w.1 = 1), w.2.2)) :=
      (Measure.isProbabilityMeasure_map_iff hφ.aemeasurable).2 hl
    have hpi : (Measure.pi fun _ : Site a => markLaw t s ν) =
        (Measure.pi fun _ : Site a => t.law s ν).map
          fun w c => (decide ((w c).1 = 1), (w c).2.2) := by
      rw [← hmk, ← Measure.pi_map_pi fun _ => hφ.aemeasurable]
    have hcomp : Measurable fun w : Site a → Bool × TileField (P * 1) => f (Ψ w) := hf.comp hΨ
    rw [hpi, integral_map h2.aemeasurable hcomp.aestronglyMeasurable]
    unfold startLaw
    refine integral_congr_ae (ae_of_all _ fun w => ?_)
    have hstr : startStr s w = fun c => if decide ((w c).1 = 1) then p else 0 := by
      funext c
      unfold startStr
      by_cases h : (w c).1 = 1 <;> simp [h, s, edgeTile, hp]
    simp only [hΨdef, hstr]
  rw [e1, e2]
  refine (tiles_tv _ _ (Real.exp_pos _).le hB hr.law (hf.comp hΨ) fun w => hf0 _).trans ?_
  have hc : (Fintype.card (Site a) : ℝ) = (a : ℝ) ^ 2 := by
    rw [Fintype.card_prod, ZMod.card, sq, Nat.cast_mul]
  have hT : 1024 * expP (edgeU M E) = 32 * upT (edgeU M E) := by
    unfold expP upT
    ring
  have hexp2 : Real.exp (12 * upT (edgeU M E)) * Real.exp (-(1024 * expP (edgeU M E))) =
      Real.exp (-(20 * upT (edgeU M E))) := by
    rw [← Real.exp_add, hT]
    ring_nf
  rw [hc, ← hexp2]
  calc (a : ℝ) ^ 2 * (B * Real.exp (-(1024 * expP (edgeU M E)))) ≤
        Real.exp (12 * upT (edgeU M E)) * (B * Real.exp (-(1024 * expP (edgeU M E)))) := by gcongr
    _ = B * (Real.exp (12 * upT (edgeU M E)) * Real.exp (-(1024 * expP (edgeU M E)))) := by ring

end AndersonEdge.Incoming
