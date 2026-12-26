module

public import AndersonEdge.Response.Ordinary
public import AndersonEdge.Response.Maps
public import AndersonEdge.Response.Least
public import AndersonEdge.Response.FrameStart
public import AndersonEdge.Response.Quarter

/-!
# The effective dimension at one observation

Lemma 25 [lem:rank]: (34.6) [eq:L19] for a real matrix fixed at the start of a leg, and the
projection on at most `d₁ − 1` directions. The Gaussian frame is used only through Fubini's theorem.
-/

@[expose] public section

open Matrix MeasureTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Return Anderson2D.Probe Anderson2D.Resp

noncomputable section

namespace AndersonEdge

/-- The detection argument of §34.2 [sub:response-2]: if every path `ω ∈ V` is detected by all test
points `z` outside a set of probability at most `32/1000`, and each fixed `z` detects with
probability at most `δ`, then `P(V) ≤ (1000/968)δ`. The failure `32/1000` divides and is not added.
-/
theorem detect {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (ν : Measure Ω') [IsProbabilityMeasure ν] (V : Set Ω)
    (B : Set (Ω × Ω')) (hB : MeasurableSet B) (δ : ENNReal)
    (hV : ∀ ω ∈ V, ν {z | (ω, z) ∉ B} ≤ ENNReal.ofReal (32 / 1000))
    (hδ : ∀ z, μ {ω | (ω, z) ∈ B} ≤ δ) : μ V ≤ ENNReal.ofReal (1000 / 968) * δ := by
  have hg := measurable_measure_prodMk_left (ν := ν) hB
  -- on `V` the section of `B` has probability at least `968/1000`
  have hVg : V ⊆ {ω | ENNReal.ofReal (968 / 1000) ≤ ν (Prod.mk ω ⁻¹' B)} := by
    intro ω hω
    have h1 : ν (Prod.mk ω ⁻¹' B)ᶜ = 1 - ν (Prod.mk ω ⁻¹' B) :=
      prob_compl_eq_one_sub (measurable_prodMk_left hB)
    have h2 : 1 - ν (Prod.mk ω ⁻¹' B) ≤ ENNReal.ofReal (32 / 1000) := h1 ▸ hV ω hω
    have h3 : (1 : ENNReal) ≤ ENNReal.ofReal (32 / 1000) + ν (Prod.mk ω ⁻¹' B) :=
      tsub_le_iff_right.1 h2
    have h4 : (1 : ENNReal) = ENNReal.ofReal (32 / 1000) + ENNReal.ofReal (968 / 1000) := by
      rw [← ENNReal.ofReal_add (by norm_num) (by norm_num), ← ENNReal.ofReal_one]
      norm_num
    rw [h4] at h3
    exact (ENNReal.add_le_add_iff_left ENNReal.ofReal_ne_top).1 h3
  -- Markov's inequality and Tonelli's theorem
  have h5 : ENNReal.ofReal (968 / 1000) * μ V ≤ δ := by
    calc ENNReal.ofReal (968 / 1000) * μ V
        ≤ ENNReal.ofReal (968 / 1000) *
            μ {ω | ENNReal.ofReal (968 / 1000) ≤ ν (Prod.mk ω ⁻¹' B)} := by gcongr
      _ ≤ ∫⁻ ω, ν (Prod.mk ω ⁻¹' B) ∂μ := mul_meas_ge_le_lintegral hg _
      _ = ∫⁻ z, μ ((fun ω => (ω, z)) ⁻¹' B) ∂ν := by
          rw [← Measure.prod_apply hB, Measure.prod_apply_symm hB]
      _ ≤ ∫⁻ _, δ ∂ν := lintegral_mono hδ
      _ = δ := by simp
  calc μ V = ENNReal.ofReal (1000 / 968) * (ENNReal.ofReal (968 / 1000) * μ V) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by norm_num)]
        norm_num
    _ ≤ _ := by gcongr

/-- The hypotheses of Lemma 25 [lem:rank] on the matrix and on the state at the start:
`∑_j‖x_j‖₁² ≤ u^e`, a support of scaled diameter at most `u^e e^{12r}` in the units `h ≍ e^{−X/2}`,
and (34.4) [eq:L17]. The number of columns is not restricted. -/
structure RankStart (CG : ℝ) (e : ℕ) (r X : ℝ) {l : ℕ} [NeZero l] {n : ℕ}
    {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)] (L : Leg l n Ωs) {N : ℕ}
    (W : Matrix (Site l) (Fin N) ℝ) (ω : GridSpace (Site l) n Ωs) : Prop where
  /-- (34.4) [eq:L17] at the start. -/
  kernel : KernelStart (L.dat ω 0) CG r X
  /-- `∑_j‖x_j‖₁² ≤ u^e`. -/
  cols : ∑ i, (∑ y, |W y i|) ^ 2 ≤ L.uSize ^ e
  /-- The scaled diameter of the support. -/
  part : ∀ y y' i i', W y i ≠ 0 → W y' i' ≠ 0 →
    Real.exp (-X / 2) * Anderson2D.torusDist y y' ≤ L.uSize ^ e * Real.exp (12 * r)

/-! ### Measurability in the path and the frame -/

section Meas

variable {α : Type*} [MeasurableSpace α] {l : ℕ} [NeZero l] {d : α → RespData l}

/-- A family of states whose size, width, resolvent and field are measurable. -/
def rank_measDat {α : Type*} [MeasurableSpace α] {l : ℕ} [NeZero l]
    (d : α → RespData l) : Prop :=
  Measurable (fun a => (d a).m) ∧ Measurable (fun a => (d a).β) ∧
    Measurable (fun a => (d a).G) ∧ Measurable fun a => (d a).ν

/-- A predicate closed in a separable variable and measurable at each value of it stays
measurable under the universal quantifier. -/
private theorem rank_forall {X : Type*} [TopologicalSpace X]
    [TopologicalSpace.SeparableSpace X] {P : α → X → Prop} (hc : ∀ a, IsClosed {x | P a x})
    (hm : ∀ x, MeasurableSet {a | P a x}) : MeasurableSet {a | ∀ x, P a x} := by
  obtain ⟨s, hs, hd⟩ := TopologicalSpace.exists_countable_dense X
  have hset : {a | ∀ x, P a x} = ⋂ x ∈ s, {a | P a x} := by
    ext a
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    refine ⟨fun h x _ => h x, fun h x => ?_⟩
    have hcl : closure s ⊆ {x | P a x} := (hc a).closure_subset_iff.2 fun y hy => h y hy
    exact hcl (hd.closure_eq ▸ Set.mem_univ x)
  rw [hset]
  exact MeasurableSet.biInter hs fun x _ => hm x

/-- The masses of a measurable state are measurable. -/
private theorem rank_mass (hd : rank_measDat d) (x : Site l) :
    Measurable fun a => (d a).mass x := by
  obtain ⟨hm, hβ, hG, hν⟩ := hd
  simp only [RespData.mass, RespData.h, RespData.y]
  fun_prop

/-- The entries of `∂^jG` and `∂^j(G*)` are measurable in a measurable state. -/
private theorem rank_der (φ : Site l → ℝ) (j : ℕ) (rev : Bool) (hd : rank_measDat d)
    (x z : Site l) : Measurable fun a => srcDer (d a) φ j rev x z := by
  obtain ⟨hm, hβ, hG, -⟩ := hd
  have hw : ∀ x, Measurable fun a => lipW (d a) φ x := fun x => by
    simp only [lipW, RespData.h]
    fun_prop
  have key : ∀ (j : ℕ) (M : α → Matrix (Site l) (Site l) ℂ),
      (∀ x z, Measurable fun a => M a x z) →
      ∀ x z, Measurable fun a => derIter (lipW (d a) φ) j (M a) x z := by
    intro j
    induction j with
    | zero => exact fun M hM => hM
    | succ j ih =>
      intro M hM
      simp only [derIter, Function.iterate_succ_apply]
      refine ih (fun a => der (lipW (d a) φ) (M a)) fun x z => ?_
      simp only [der, diagR, Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]
      exact ((Complex.measurable_ofReal.comp (hw x)).mul (hM x z)).sub
        ((hM x z).mul (Complex.measurable_ofReal.comp (hw z)))
  refine key j _ (fun x z => ?_) x z
  cases rev
  · exact hG.eval_matrix
  · simp only [↓reduceIte, Matrix.conjTranspose_apply]
    exact continuous_star.measurable.comp hG.eval_matrix

/-- `M(a)ξ(a)` is measurable for a matrix and a vector with measurable entries. -/
private theorem rank_mulVec {ι κ : Type*} [Fintype κ] {M : α → Matrix ι κ ℂ}
    (hM : ∀ x z, Measurable fun a => M a x z) {ξ : α → κ → ℂ}
    (hξ : ∀ z, Measurable fun a => ξ a z) (x : ι) : Measurable fun a => (M a *ᵥ ξ a) x := by
  simp only [Matrix.mulVec, dotProduct]
  exact Finset.measurable_sum _ fun z _ => (hM x z).mul (hξ z)

/-- `‖Z_j‖₂²`, `‖Z_j‖_{4,c}`, the pairing and the form `B_s` are measurable in a measurable state
and a measurable coefficient map, at fixed coefficients. -/
private theorem rank_vars (φ : Site l → ℝ) (κ : ℝ) {dim : ℕ}
    {D : α → Matrix (Site l) (Fin dim) ℂ} (hD : ∀ x i, Measurable fun a => D a x i)
    (hd : rank_measDat d) (j : ℕ) (rev : Bool) (g f : Fin dim → ℂ) :
    Measurable (fun a => l2sq (srcOut (d a) φ j rev (D a *ᵥ f))) ∧
      Measurable (fun a => wNorm 4 (d a).mass (srcOut (d a) φ j rev (D a *ᵥ f))) ∧
      Measurable (fun a => srcPair (d a) φ j rev (D a *ᵥ g) (D a *ᵥ f)) ∧
      Measurable fun a => mapForm (d a) κ (D a) f := by
  have hv : ∀ (f : Fin dim → ℂ) (z : Site l), Measurable fun a => (D a *ᵥ f) z := fun f =>
    rank_mulVec hD fun _ => measurable_const
  have ho : ∀ x, Measurable fun a => srcOut (d a) φ j rev (D a *ᵥ f) x := by
    have h := rank_der φ j rev hd
    obtain ⟨-, hβ, -, hν⟩ := hd
    refine rank_mulVec (fun x z => ?_) (hv f)
    simp only [Rmat, Matrix.diagonal_mul, RespData.y]
    have := h x z
    fun_prop
  have hc := rank_mass hd
  have hp : ∀ {M : α → Matrix (Site l) (Site l) ℂ}, (∀ x z, Measurable fun a => M a x z) →
      ∀ g f : Fin dim → ℂ,
        Measurable fun a => star (D a *ᵥ g) ⬝ᵥ (M a *ᵥ (D a *ᵥ f)) := fun hM g f => by
    simp only [dotProduct, Pi.star_apply]
    exact Finset.measurable_sum _ fun x _ =>
      (continuous_star.measurable.comp (hv g x)).mul (rank_mulVec hM (hv f) x)
  refine ⟨?_, ?_, hp (rank_der φ j rev hd) g f, ?_⟩
  · unfold l2sq
    fun_prop
  · unfold wNorm
    fun_prop
  · unfold mapForm
    exact (Complex.measurable_im.comp (hp (fun _ _ => hd.2.2.1.eval_matrix) f f)).add
      measurable_const

omit [MeasurableSpace α] in
/-- `‖Z_j‖₂²`, `‖Z_j‖_{4,c}`, the pairing and the form `B_s` are continuous in the coefficients. -/
private theorem rank_cont (d : RespData l) (φ : Site l → ℝ) (κ : ℝ) {dim : ℕ}
    (D : Matrix (Site l) (Fin dim) ℂ) (j : ℕ) (rev : Bool) :
    Continuous (fun f => l2sq (srcOut d φ j rev (D *ᵥ f))) ∧
      Continuous (fun f => wNorm 4 d.mass (srcOut d φ j rev (D *ᵥ f))) ∧
      (∀ g, Continuous fun f => srcPair d φ j rev (D *ᵥ g) (D *ᵥ f)) ∧
      (∀ f, Continuous fun g => srcPair d φ j rev (D *ᵥ g) (D *ᵥ f)) ∧
      Continuous fun f => mapForm d κ D f := by
  have hv : Continuous fun f : Fin dim → ℂ => D *ᵥ f :=
    continuous_const.matrix_mulVec continuous_id
  have hm : ∀ M : Matrix (Site l) (Site l) ℂ, Continuous fun f : Fin dim → ℂ => M *ᵥ (D *ᵥ f) :=
    fun M => continuous_const.matrix_mulVec hv
  have ho : Continuous fun f : Fin dim → ℂ => srcOut d φ j rev (D *ᵥ f) := hm _
  refine ⟨?_, ?_, fun g => ?_, fun f => ?_, ?_⟩
  · unfold l2sq
    fun_prop
  · unfold wNorm
    exact (Real.continuous_rpow_const (by norm_num)).comp
      (continuous_finsetSum _ fun a _ => continuous_const.mul
        ((Real.continuous_rpow_const (by norm_num)).comp (continuous_norm.comp
          ((continuous_apply a).comp ho))))
  · exact continuous_const.dotProduct (hm _)
  · exact hv.star.dotProduct continuous_const
  · unfold mapForm
    exact (Complex.continuous_im.comp (hv.star.dotProduct (hm _))).add (by fun_prop)

/-- The start condition of one chord is measurable in a measurable state and a measurable map. -/
private theorem rank_startMeas (φ : Site l → ℝ) (K : ℝ) (m : ℕ) {dim : ℕ}
    {D : α → Matrix (Site l) (Fin dim) ℂ} (hD : ∀ x i, Measurable fun a => D a x i)
    (hd : rank_measDat d) : MeasurableSet {a | StartBounds (d a) K φ m (D a)} := by
  unfold StartBounds outN outF
  rw [Set.ofPred_forall]
  refine MeasurableSet.iInter fun rev => rank_forall (fun a => ?_) fun f => ?_
  · simp only [Set.ofPred_forall, Set.ofPred_and]
    refine isClosed_iInter fun j => isClosed_iInter fun _ => ?_
    obtain ⟨h1, h2, h3, -, h5⟩ := rank_cont (d a) φ K (D a) j rev
    exact (isClosed_le h1 (h5.div_const _)).inter ((isClosed_le (h2.pow 4)
      ((h5.pow 2).div_const _)).inter (isClosed_iInter fun _ => isClosed_iInter fun g =>
        isClosed_le (h3 g).norm
          ((continuous_const.mul (Real.continuous_sqrt.comp h5)).div_const _)))
  · simp only [Set.ofPred_forall, Set.ofPred_and]
    refine MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => ?_
    obtain ⟨h1, h2, -, h4⟩ := rank_vars φ K hD hd j rev f f
    refine (measurableSet_le h1 (h4.div_const _)).inter ((measurableSet_le (h2.pow_const 4)
      ((h4.pow_const 2).div_const _)).inter (MeasurableSet.iInter fun _ => ?_))
    rw [← Set.ofPred_forall]
    refine rank_forall (fun a => ?_) fun g => ?_
    · obtain ⟨-, -, -, c4, c5⟩ := rank_cont (d a) φ K (D a) j rev
      exact isClosed_le (c4 f).norm
        (((Real.continuous_sqrt.comp c5).mul continuous_const).div_const _)
    · obtain ⟨-, -, g3, g4⟩ := rank_vars φ K hD hd j rev g f
      exact measurableSet_le g3.norm
        ((((rank_vars φ K hD hd j rev g g).2.2.2.sqrt).mul h4.sqrt).div_const _)

/-- The bounds (34.2) [eq:restr] are measurable in a measurable state and a measurable map. -/
private theorem rank_restrMeas (κ : ℝ) (m : ℕ) (C : ℕ → ℝ) {dim : ℕ}
    {U : α → Matrix (Site l) (Fin dim) ℝ} (hU : ∀ x i, Measurable fun a => U a x i)
    (hd : rank_measDat d) : MeasurableSet {a | RestrAt (d a) κ m C (U a)} := by
  have hD : ∀ x i, Measurable fun a => toC (U a) x i := fun x i => by
    simp only [toC, Matrix.map_apply]
    exact Complex.measurable_ofReal.comp (hU x i)
  unfold RestrAt OutBounds
  rw [Set.ofPred_forall]
  refine MeasurableSet.iInter fun i => ?_
  rw [Set.ofPred_forall]
  refine MeasurableSet.iInter fun rev => rank_forall (fun a => ?_) fun f => ?_
  · simp only [Set.ofPred_forall, Set.ofPred_and]
    refine (isClosed_iInter fun j => isClosed_iInter fun _ => ?_).inter
      (isClosed_iInter fun j => isClosed_iInter fun _ => isClosed_iInter fun _ =>
        isClosed_iInter fun g => ?_)
    · obtain ⟨h1, h2, h3, -, h5⟩ := rank_cont (d a) (Return.chord 1 i) κ (toC (U a)) j rev
      exact isClosed_le ((Real.continuous_sqrt.comp h1).add h2)
        (continuous_const.mul (Real.continuous_sqrt.comp h5))
    · obtain ⟨h1, h2, h3, -, h5⟩ := rank_cont (d a) (Return.chord 1 i) κ (toC (U a)) j rev
      exact isClosed_le (h3 g).norm (continuous_const.mul (Real.continuous_sqrt.comp h5))
  · simp only [Set.ofPred_forall, Set.ofPred_and]
    refine (MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => ?_).inter
      (MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ => ?_)
    · obtain ⟨h1, h2, -, h4⟩ := rank_vars (Return.chord 1 i) κ hD hd j rev f f
      exact measurableSet_le (h1.sqrt.add h2) (h4.sqrt.const_mul _)
    · obtain ⟨-, -, -, h4⟩ := rank_vars (Return.chord 1 i) κ hD hd j rev f f
      rw [← Set.ofPred_forall]
      refine rank_forall (fun a => ?_) fun g => ?_
      · obtain ⟨-, -, -, c4, c5⟩ := rank_cont (d a) (Return.chord 1 i) κ (toC (U a)) j rev
        exact isClosed_le (c4 f).norm
          ((continuous_const.mul (Real.continuous_sqrt.comp c5)).mul continuous_const)
      · obtain ⟨-, -, g3, g4⟩ := rank_vars (Return.chord 1 i) κ hD hd j rev g f
        exact measurableSet_le g3.norm
          ((((rank_vars (Return.chord 1 i) κ hD hd j rev g g).2.2.2.sqrt).const_mul _).mul h4.sqrt)

/-- The determinant of a matrix with measurable entries is measurable. -/
private theorem rank_det {ι : Type*} [Fintype ι] [DecidableEq ι] {M : α → Matrix ι ι ℝ}
    (hM : ∀ i j, Measurable fun a => M a i j) : Measurable fun a => (M a).det := by
  simp_rw [Matrix.det_apply']
  exact Finset.measurable_sum _ fun σ _ =>
    measurable_const.mul (Finset.measurable_prod _ fun i _ => hM _ _)

/-- A product of matrices with measurable entries has measurable entries. -/
private theorem rank_mul {ι κ μ : Type*} [Fintype κ] {M : α → Matrix ι κ ℂ} {M' : α → Matrix κ μ ℂ}
    (h : ∀ i j, Measurable fun a => M a i j) (h' : ∀ i j, Measurable fun a => M' a i j) (i : ι)
    (j : μ) : Measurable fun a => (M a * M' a) i j := by
  simp only [Matrix.mul_apply]
  exact Finset.measurable_sum _ fun k _ => (h i k).mul (h' k j)

/-- `log det B`, the observable `g + 2af` and the centered chord errors are measurable in a
measurable state and a measurable frame. -/
private theorem rank_obsMeas (κ₀ lam : ℝ) {m : ℕ} {U : α → Matrix (Site l) (Fin m) ℝ}
    (hU : ∀ x i, Measurable fun a => U a x i) (hd : rank_measDat d) :
    (Measurable fun a => frameLog κ₀ lam (U a) (d a)) ∧
      (Measurable fun a => respObs κ₀ lam 2 (U a) (d a)) ∧
      ∀ x₁ i, Measurable fun a => centErr κ₀ lam (d a) (U a) x₁ i := by
  have hmass := rank_mass hd
  obtain ⟨hm, hβ, hG, hν⟩ := hd
  have hGe : ∀ x z, Measurable fun a => (d a).G x z := fun x z => hG.eval_matrix
  have hUc : ∀ x i, Measurable fun a => toC (U a) x i := fun x i => by
    simp only [toC, Matrix.map_apply]
    exact Complex.measurable_ofReal.comp (hU x i)
  have hreg : Measurable fun a => regOf κ₀ lam (d a) :=
    ((hm.mul hβ).pow_const lam).const_mul κ₀
  have hM : ∀ i j, Measurable fun a => frameB κ₀ lam (U a) (d a) i j := by
    intro i j
    have e : (fun a => frameB κ₀ lam (U a) (d a) i j) = fun a =>
        (∑ b, (∑ c, U a c i * ((d a).G c b).im) * U a b j) +
          regOf κ₀ lam (d a) * (1 : Matrix (Fin m) (Fin m) ℝ) i j := by
      funext a
      simp only [frameB, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
        Matrix.transpose_apply, Matrix.map_apply]
    rw [e]
    refine Measurable.add (Finset.measurable_sum _ fun b _ => ?_) (hreg.mul_const _)
    exact (Finset.measurable_sum _ fun c _ =>
      (hU c i).mul (Complex.measurable_im.comp (hGe c b))).mul (hU b j)
  have hdet := rank_det hM
  have hBi : ∀ i j, Measurable fun a => frameBi κ₀ lam (U a) (d a) i j := by
    intro i j
    simp_rw [frameBi, Matrix.map_apply, Matrix.inv_def, Matrix.smul_apply, Matrix.adjugate_apply,
      Ring.inverse_eq_inv', smul_eq_mul]
    refine Complex.measurable_ofReal.comp (hdet.inv.mul (rank_det fun a b => ?_))
    simp only [Matrix.updateRow_apply]
    split_ifs
    · exact measurable_const
    · exact hM a b
  have hRG : ∀ x z, Measurable fun a => (Rmat (d a) * (d a).G) x z := by
    intro x z
    simp only [Rmat, Matrix.diagonal_mul, RespData.y]
    have := hGe x z
    fun_prop
  have hlog : Measurable fun a => frameLog κ₀ lam (U a) (d a) := Real.measurable_log.comp hdet
  refine ⟨hlog, ?_, fun x₁ i => ?_⟩
  · have hX : ∀ x i, Measurable fun a => frameX (U a) (d a) x i := rank_mul hRG hUc
    have hu : ∀ x, Measurable fun a => frameu κ₀ lam (U a) (d a) x := fun x =>
      rank_mul (rank_mul hX hBi) (fun i j => hX j i) x x
    have hF : Measurable fun a => frameFn κ₀ lam (U a) (d a) :=
      (Finset.measurable_sum _ fun x _ => ((hu x).norm.pow_const 2).div (hmass x)).div_const _
    exact (hlog.div_const _).add (((hm.const_div _).const_mul 2).mul hF)
  · have hw : ∀ x : Site l, Measurable fun a =>
        Return.chord (ellOf (d a)) i x - Return.chord (ellOf (d a)) i x₁ := fun x => by
      simp only [Return.chord, ellOf, RespData.h]
      fun_prop
    have hY : ∀ x j, Measurable fun a => centMat (d a) (U a) x₁ i x j := by
      refine rank_mul (fun x z => ?_) hUc
      simp only [Matrix.mul_diagonal]
      exact (hRG x z).mul (Complex.measurable_ofReal.comp (hw z))
    have hYH : ∀ j x, Measurable fun a => (centMat (d a) (U a) x₁ i)ᴴ j x := fun j x => by
      simp only [Matrix.conjTranspose_apply]
      exact continuous_star.measurable.comp (hY x j)
    simp only [centErr, Matrix.trace, Matrix.diag_apply]
    exact Complex.measurable_re.comp
      (Finset.measurable_sum _ fun x _ => rank_mul (rank_mul hY hBi) hYH x x)

/-- The state at a node of an interval is a measurable function of the path, and the event that the
run is alive and inside the guard is measurable. -/
private theorem rank_state {c : LegLow} {ε N0 AF Dt : ℝ} {n : ℕ} {Ωs : Fin (n + 1) → Type}
    [∀ k, MeasurableSpace (Ωs k)] (L : Leg l n Ωs) (hL : L.Adm c ε N0 AF Dt) (j : ℕ) :
    rank_measDat (fun ω => L.dat ω j) ∧
      MeasurableSet {ω | (L.st ω j).1 = true ∧ (L.st ω j).2 ∈ L.guard ω (L.k₀ + j)} := by
  have hRH : Unif.RunHyps L.toRun L.gp c.aH L.Ng N0 AF Dt :=
    ⟨rfl, hL.base, hL.meas_z, hL.norm, hL.grid, hL.energy, hL.time⟩
  obtain ⟨hZ, hA, -, -⟩ :=
    Unif.run_adapted L.gp c.aH Dt l n Ωs L.toRun L.Ng N0 AF (fun _ => 0) j hRH measurable_const
  obtain ⟨-, hroot, hG⟩ := rootField_smooth' (l := l) L.E L.γ hL.grid.1
  have hH : Measurable fun ω =>
      (⟨L.H0 ω, hL.base.2 ω⟩ : {H : Matrix (Site l) (Site l) ℂ // RealSym H}) :=
    (hL.base.1.mono (gridPast_le _) le_rfl).subtype_mk
  have hq : Measurable fun ω => ((⟨L.H0 ω, hL.base.2 ω⟩ :
      {H : Matrix (Site l) (Site l) ℂ // RealSym H}), ((L.st ω j).2, L.t j)) :=
    hH.prodMk ((hZ.mono (gridPast_le _) le_rfl).prodMk measurable_const)
  have h1 := hG.comp hq
  have h2 := hroot.comp hq
  simp only [Function.comp_def] at h1 h2
  refine ⟨?_, gridPast_le _ _ hA⟩
  simp only [rank_measDat, Run.dat, stateData']
  exact ⟨measurable_const, measurable_const, h1, h2⟩

end Meas

/-! ### The tests of the frame for one path -/

section Frame

variable {l : ℕ} [NeZero l]

/-- The standard Gaussian law is a probability measure. -/
private theorem rank_prob (ι : Type*) [Fintype ι] : IsProbabilityMeasure (stdGauss ι) := by
  unfold stdGauss
  infer_instance

/-- The squared Hilbert–Schmidt norm is nonnegative. -/
private theorem rank_hsNonneg {m : ℕ} (A : Matrix (Site l) (Fin m) ℂ) : 0 ≤ hsSq A :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

omit [NeZero l] in
/-- `toC` is multiplicative for a map into the sites. -/
private theorem rank_toCs {N d₁ : ℕ} (W : Matrix (Site l) (Fin N) ℝ)
    (Z : Matrix (Fin N) (Fin d₁) ℝ) : toC (W * Z) = toC W * toC Z :=
  Matrix.map_mul (f := Complex.ofRealHom)

/-- The outputs of `XZ` are the outputs of `X` applied to `Z`. -/
private theorem rank_out {N d₁ : ℕ} (d : RespData l) (W : Matrix (Site l) (Fin N) ℝ)
    (Z : Matrix (Fin N) (Fin d₁) ℝ) (x₁ : Site l) (i : Fin 4) :
    outMat d (W * Z) = outMat d W * toC Z ∧ centMat d (W * Z) x₁ i = centMat d W x₁ i * toC Z := by
  constructor
  · rw [outMat, outMat, rank_toCs, Matrix.mul_assoc _ (toC W)]
  · rw [centMat, centMat, rank_toCs, Matrix.mul_assoc _ (toC W)]

/-- Markov's inequality for `‖AZ‖²`, whose mean is `d₁‖A‖²`. -/
private theorem rank_markov {N d₁ : ℕ} (A : Matrix (Site l) (Fin N) ℂ) {t : ℝ} (ht : 0 < t) :
    stdGauss (Fin N × Fin d₁) {Z | t * (d₁ * hsSq A) < hsSq (A * toC (gaussMat Z))} ≤
      ENNReal.ofReal (1 / t) := by
  have := rank_prob (Fin N × Fin d₁)
  obtain ⟨hint, hval⟩ := (gauss_second A).2 d₁
  have h0 : ∀ Z : Fin N × Fin d₁ → ℝ, 0 ≤ hsSq (A * toC (gaussMat Z)) := fun Z => rank_hsNonneg _
  have hm : 0 ≤ (d₁ : ℝ) * hsSq A := mul_nonneg (Nat.cast_nonneg _) (rank_hsNonneg _)
  rcases hm.lt_or_eq with h | h
  · have hM := mul_meas_ge_le_integral_of_nonneg (Filter.Eventually.of_forall h0) hint
      (t * (d₁ * hsSq A))
    rw [hval] at hM
    rw [← ofReal_measureReal]
    have hsub : {Z : Fin N × Fin d₁ → ℝ | t * (d₁ * hsSq A) < hsSq (A * toC (gaussMat Z))} ⊆
        {Z | t * (d₁ * hsSq A) ≤ hsSq (A * toC (gaussMat Z))} := fun Z hZ => by
      rw [Set.mem_ofPred_eq] at hZ ⊢
      exact hZ.le
    refine ENNReal.ofReal_le_ofReal ((measureReal_mono hsub (measure_ne_top _ _)).trans ?_)
    rw [le_div_iff₀ ht]
    have h1 : (d₁ * hsSq A) * ((stdGauss (Fin N × Fin d₁)).real {Z | t * (d₁ * hsSq A) ≤
        hsSq (A * toC (gaussMat Z))} * t) ≤ (d₁ * hsSq A) * 1 := by linarith
    exact le_of_mul_le_mul_left h1 h
  · have hz : ∫ Z, hsSq (A * toC (gaussMat Z)) ∂stdGauss (Fin N × Fin d₁) = 0 := by
      rw [hval, ← h]
    have hae := (integral_eq_zero_iff_of_nonneg h0 hint).1 hz
    refine le_of_eq_of_le (measure_mono_null (fun Z hZ => ?_) (ae_iff.1 hae)) zero_le
    have h1 : t * (d₁ * hsSq A) < hsSq (A * toC (gaussMat Z)) := hZ
    rw [← h, mul_zero] at h1
    exact h1.ne'

/-- The bad times of the frame for one path: if the mean of each centered error is at most
`e^{−3v/8}/400` on `[jb, jv)`, whose length is at most `v/4`, the bad length exceeds `v/100` with
probability at most `.01`, for `v ≥ 9`. -/
private theorem rank_bad {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]
    (L : Leg l n Ωs) (ω : GridSpace (Site l) n Ωs) {κ₀ lam v : ℝ} (hκ : 0 < κ₀) (hv : 9 ≤ v)
    {jb jv N : ℕ} (hjj : jb ≤ jv) (d₁ : ℕ) (W : Matrix (Site l) (Fin N) ℝ) (x₁ : Site l)
    (hd : ∀ j ≤ jv, ∃ H E, StatePt H E (L.dat ω j))
    (hmean : ∀ j, jb ≤ j → j ≤ jv → ∀ i, (regOf κ₀ lam (L.dat ω j))⁻¹ *
      (d₁ * hsSq (centMat (L.dat ω j) W x₁ i)) ≤ Real.exp (-(3 / 8 * v)) / 400)
    (hT : L.t jv - L.t jb ≤ v / 4) :
    stdGauss (Fin N × Fin d₁)
      {Z | v / 100 < badLength L κ₀ lam jb jv (W * gaussMat Z) x₁ ω} ≤
        ENNReal.ofReal (1 / 100) := by
  classical
  have := rank_prob (Fin N × Fin d₁)
  have hmem : ∀ j ∈ Finset.Ico jb jv, jb ≤ j ∧ j ≤ jv := fun j hj =>
    ⟨(Finset.mem_Ico.1 hj).1, (Finset.mem_Ico.1 hj).2.le⟩
  have hreg : ∀ j ∈ Finset.Ico jb jv, 0 < regOf κ₀ lam (L.dat ω j) := fun j hj => by
    obtain ⟨H, E, h⟩ := hd j (hmem j hj).2
    exact mul_pos hκ (Real.rpow_pos_of_pos (mul_pos h.2.1 h.2.2.1) _)
  have hw : ∀ j ∈ Finset.Ico jb jv, 0 ≤ L.t (j + 1) - L.t j := fun j _ =>
    sub_nonneg.2 (L.g.strictMono.monotone (Fin.mk_le_mk.2 (min_le_min_right n (Nat.le_succ _))))
  obtain ⟨f, hf⟩ : ∃ f : ℕ → (Fin N × Fin d₁ → ℝ) → ℝ, f = fun j Z =>
      ∑ i : Fin 4, (regOf κ₀ lam (L.dat ω j))⁻¹ *
        hsSq (centMat (L.dat ω j) W x₁ i * toC (gaussMat Z)) := ⟨_, rfl⟩
  have hint : ∀ j i, Integrable (fun Z : Fin N × Fin d₁ → ℝ => (regOf κ₀ lam (L.dat ω j))⁻¹ *
      hsSq (centMat (L.dat ω j) W x₁ i * toC (gaussMat Z))) (stdGauss (Fin N × Fin d₁)) :=
    fun j i => ((gauss_second (centMat (L.dat ω j) W x₁ i)).2 d₁).1.const_mul _
  have h := bad_time (stdGauss (Fin N × Fin d₁)) (Finset.Ico jb jv)
    (fun j => L.t (j + 1) - L.t j) (fun _ => Real.exp (-(3 / 8 * v)) / 100) f
    (t := v / 100) (by linarith) hw (fun j hj => ⟨?_, fun Z => ?_, ?_⟩)
  · refine (measure_mono fun Z hZ => ?_).trans (h.trans (ENNReal.ofReal_le_ofReal ?_))
    · refine lt_of_lt_of_le (show v / 100 < badLength L κ₀ lam jb jv (W * gaussMat Z) x₁ ω from hZ)
        ?_
      unfold badLength
      rw [Finset.sum_filter, Finset.sum_filter]
      refine Finset.sum_le_sum fun j hj => ?_
      by_cases h1 : ∃ i, 1 < centErr κ₀ lam (L.dat ω j) (W * gaussMat Z) x₁ i
      · obtain ⟨i, hi⟩ := h1
        obtain ⟨H, E, hs⟩ := hd j (hmem j hj).2
        have h2 := (centErr_le (lam := lam) hs hκ (W * gaussMat Z) x₁ i).2
        rw [(rank_out (L.dat ω j) W (gaussMat Z) x₁ i).2] at h2
        have h3 : 1 < f j Z := by
          rw [hf]
          exact hi.trans_le (h2.trans (Finset.single_le_sum (f := fun i =>
            (regOf κ₀ lam (L.dat ω j))⁻¹ *
              hsSq (centMat (L.dat ω j) W x₁ i * toC (gaussMat Z)))
            (fun i _ => mul_nonneg (inv_nonneg.2 (hreg j hj).le) (rank_hsNonneg _))
            (Finset.mem_univ i)))
        rw [ite_eq_left ⟨i, hi⟩, ite_eq_left h3]
      · rw [ite_eq_right h1]
        split_ifs
        exacts [hw j hj, le_rfl]
    · rw [← Finset.sum_mul, Finset.sum_Ico_sub L.t hjj, div_le_iff₀ (by linarith)]
      have h4 : Real.exp (-(3 / 8 * v)) ≤ 1 / 25 := by
        have h5 : (25 : ℝ) ≤ Real.exp (3 / 8 * v) := by
          have h6 : (25 : ℝ) ≤ Real.exp (13 / 4) := by
            have h7 : Real.exp (13 / 4) ^ 4 = Real.exp 1 ^ 13 := by
              rw [← Real.exp_natCast_mul, ← Real.exp_natCast_mul]
              norm_num
            have h8 : (2.71 : ℝ) ^ 13 ≤ Real.exp 1 ^ 13 :=
              pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 13
            refine le_of_pow_le_pow_left₀ four_ne_zero (Real.exp_pos _).le ?_
            rw [h7]
            exact le_trans (by norm_num) h8
          exact h6.trans (Real.exp_le_exp.2 (by linarith))
        rw [Real.exp_neg, ← one_div]
        exact one_div_le_one_div_of_le (by norm_num) h5
      have h5 := Real.exp_pos (-(3 / 8 * v))
      calc (L.t jv - L.t jb) * (Real.exp (-(3 / 8 * v)) / 100)
          ≤ v / 4 * (1 / 25 / 100) := by gcongr
        _ = _ := by ring
  · rw [hf]
    exact integrable_finsetSum _ fun i _ => hint j i
  · rw [hf]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (inv_nonneg.2 (hreg j hj).le) (rank_hsNonneg _)
  · rw [hf, integral_finsetSum _ fun i _ => hint j i]
    refine (Finset.sum_le_card_nsmul _ _ (Real.exp (-(3 / 8 * v)) / 400) fun i _ => ?_).trans
      (le_of_eq (by simp; ring))
    rw [integral_const_mul, ((gauss_second (centMat (L.dat ω j) W x₁ i)).2 d₁).2]
    exact hmean j (hmem j hj).1 (hmem j hj).2 i

end Frame

/-! ### The source bounds of one frame -/

/-- (34.2) [eq:restr] with the failure of (34.3) [eq:L16] for one real map `D` with `StartBounds`
at the start, through order one: `S₀`, `a₀` and `c_s` come before `C_κ`, hence before `C_G` and
`e`. -/
private theorem rank_sources (KV KJ : ℝ) (ν : ℕ) (hν : 4 ≤ ν) : ∃ S₀ : ℝ, 1 ≤ S₀ ∧
    ∀ (S : LegStop) (low : Finset ℕ), S.Ok low →
    ∃ (a₀ cs ε : ℝ) (C : ℕ → ℝ), 0 < a₀ ∧ 0 < cs ∧ 0 < ε ∧ 1 ≤ C 0 ∧ C 0 ≤ S₀ ∧ C 1 ≤ S₀ ∧
    ∀ (c : LegLow) (Dt : ℝ), 0 < Dt → ∃ AF0 : ℝ, ∀ AF : ℝ, AF0 ≤ AF → ∃ N0 : ℝ,
      ∀ (l : ℕ) [NeZero l] (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
        (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (L : Leg l n Ωs)
        (τ : GridSpace (Site l) n Ωs → ℕ) (d₁ : ℕ)
        (D : GridSpace (Site l) n Ωs → Matrix (Site l) (Fin d₁) ℝ) (r X Cκ lam : ℝ),
        L.Adm c ε N0 AF Dt → SrcStop S KV KJ ν L τ → L.t 0 = r + X → lam ≤ 1 / 100 →
        (d₁ : ℝ) ≤ a₀ * L.uSize → Measurable[gridPast L.k₀] D →
        (∀ ω (f : Fin d₁ → ℂ), Real.exp (L.p / 100) * l2sq (toC (D ω) *ᵥ f) ≤
          Real.exp (Cκ * (1 + r)) * (l : ℝ) ^ 2 * ∑ i, ‖f i‖ ^ 2) →
      gridMeasure P (L.A ∩ {ω | (∀ i : Fin 4, StartBounds (L.dat ω 0) (Real.exp (Cκ * (1 + r)))
          (Return.chord 1 i) 1 (toC (D ω))) ∧ ∃ j ≤ τ ω, (L.st ω j).1 = true ∧
            ¬ RestrAt (L.dat ω j) (respKap Cκ lam r (L.el j)) 1 C (D ω)}) ≤
        4 * (ENNReal.ofReal (Real.exp (-(cs * L.uSize))) * gridMeasure P L.A) := by
  obtain ⟨Clow, h1, H⟩ := leg_sources_small KV KJ 1 ν hν
  refine ⟨max (Clow 0) (Clow 1), (h1 0).trans (le_max_left _ _), fun S low hS => ?_⟩
  obtain ⟨C, hC, hCl, H⟩ := H 1 S.k le_rfl (by have := hS.order.1; omega) S.δ hS.weight.1
  obtain ⟨a₀, cs, ε, ha, hcs, hε, H⟩ := H S low hS rfl rfl
  refine ⟨a₀, cs, ε, C, ha, hcs, hε, hC 0, (hCl 0 zero_le_one).le.trans (le_max_left _ _),
    (hCl 1 le_rfl).le.trans (le_max_right _ _), fun c Dt hDt => ?_⟩
  obtain ⟨AF0, H⟩ := H c Dt hDt
  refine ⟨AF0, fun AF hAF => ?_⟩
  obtain ⟨N0, H⟩ := H AF hAF
  refine ⟨N0, ?_⟩
  intro l _ n Ωs _ P _ L τ d₁ D r X Cκ lam hL hτ ht hlam hd hD hsize
  have hT : Measurable (fun M : Matrix (Site l) (Fin d₁) ℝ => toC M) :=
    measurable_pi_iff.2 fun x => measurable_pi_iff.2 fun i =>
      Complex.measurable_ofReal.comp ((measurable_pi_apply i).comp (measurable_pi_apply x))
  let F : SrcFam l n Ωs := ⟨1, fun _ => d₁, fun _ => 0, fun _ ω => toC (D ω),
    fun _ => Real.exp (Cκ * (1 + r))⟩
  have hF : F.Ok L := ⟨fun _ => Nat.zero_le _,
    fun _ => hT.comp hD,
    fun _ => Real.exp_pos _, fun _ ω f => hsize ω f⟩
  have hu : 0 ≤ a₀ * L.uSize := (Nat.cast_nonneg _).trans hd
  have key := fun i : Fin 4 => H l n Ωs P L τ F hL hτ hF
    (by simpa [F] using hu) (fun _ => hd) (Return.chord 1 i)
  have : IsProbabilityMeasure (gridMeasure (ι := Site l) P) := by
    have : IsProbabilityMeasure (stdGauss (Site l)) := by unfold stdGauss; infer_instance
    unfold gridMeasure; infer_instance
  obtain ⟨ω₀⟩ : Nonempty (GridSpace (Site l) n Ωs) :=
    nonempty_of_isProbabilityMeasure (gridMeasure P)
  have key := fun i : Fin 4 => key i (srcChord (L.dat ω₀ 0) i).2
  refine (measure_mono ?_).trans ((measure_iUnion_le _).trans
    ((tsum_fintype _).le.trans ((Finset.sum_le_sum fun i _ => key i).trans (by simp))))
  rintro ω ⟨hA, hst, j, hj, hal, hn⟩
  unfold RestrAt at hn
  push Not at hn
  obtain ⟨i, hi⟩ := hn
  refine Set.mem_iUnion.2 ⟨i, hA, 0, hst i, j, hj, Nat.zero_le _, hal, fun h => hi ?_⟩
  refine h.mono le_rfl (fun j => ⟨zero_le_one.trans (hC j), le_rfl⟩) fun f => ?_
  have h0 : 0 ≤ L.el j := sub_nonneg.2
    (L.g.strictMono.monotone (Fin.mk_le_mk.2 (min_le_min_right n (Nat.le_add_right _ j))))
  have hk : srcKap (Real.exp (Cκ * (1 + r))) (L.t 0) (L.t j) ≤ respKap Cκ lam r (L.el j) := by
    have h := (respKap_eq (Cκ := Cκ) (r := r) (X := X) hlam h0).1
    have e : r + L.el j + X = L.t j := by unfold Leg.el; rw [ht]; ring
    rwa [e, ← ht] at h
  unfold mapForm
  exact add_le_add le_rfl
    (mul_le_mul_of_nonneg_right hk (Finset.sum_nonneg fun _ _ => sq_nonneg _))

/-! ### Deterministic bounds on the path -/

section Path

variable {l : ℕ} [NeZero l]

/-- `‖A‖²` is the trace of the Gram matrix. -/
private theorem rank_trace {H : Matrix (Site l) (Site l) ℂ} {E : ℝ} {d : RespData l}
    (hd : StatePt H E d) (κ₀ lam : ℝ) {m : ℕ} (U : Matrix (Site l) (Fin m) ℝ) :
    (frameB κ₀ lam U d).trace = hsSq (outMat d U) + m * regOf κ₀ lam d := by
  have h1 := congrArg Matrix.trace (outMat_gram hd U).1
  have h2 : ((outMat d U)ᴴ * outMat d U).trace = ((hsSq (outMat d U) : ℝ) : ℂ) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, hsSq,
      Complex.star_def, Complex.conj_mul']
    rw [Finset.sum_comm]
    push_cast
    rfl
  have h3 : (toC (Uᵀ * d.G.map Complex.im * U)).trace =
      (((Uᵀ * d.G.map Complex.im * U).trace : ℝ) : ℂ) := by
    simp [Matrix.trace, toC]
  rw [h2, h3] at h1
  have h4 := Complex.ofReal_injective h1
  rw [frameB, Matrix.trace_add, ← h4, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
    smul_eq_mul, mul_comm]

/-- The start value of the last quarter for one frame: from the test of the trace, (34.2)
[eq:restr] at the order `0`, and the numerical bound of the logarithm. -/
private theorem rank_startValue {H : Matrix (Site l) (Site l) ℂ} {E : ℝ} {d : RespData l}
    (hd : StatePt H E d) {κ₀ lam S₀ Ce Y T κ a : ℝ} (hκ₀ : 0 < κ₀) {C : ℕ → ℝ} {N d₁ : ℕ}
    (hd₁ : 1 ≤ d₁) (W : Matrix (Site l) (Fin N) ℝ) (U : Matrix (Site l) (Fin d₁) ℝ)
    (hU : RestrAt d (regOf κ₀ lam d) 1 C U) (hC0 : 0 ≤ C 0) (hC1 : C 0 ≤ S₀)
    (hCe : 6 * S₀ ^ 4 ≤ Ce) (hdu : (d₁ : ℝ) ≤ a * d.m) (hY : ∀ x, d.y x ≤ Y)
    (hW : ∑ i, (∑ y, |W y i|) ^ 2 ≤ T) (htr : hsSq (outMat d U) ≤ 100 * (d₁ * hsSq (outMat d W)))
    (hκ : regOf κ₀ lam d ≤ κ) {R : ℝ} (hR : Real.log (100 * Y * T + κ) + Ce * a ≤ R) :
    respObs κ₀ lam 2 U d ≤ R := by
  have hd0 : (0 : ℝ) < d₁ := by exact_mod_cast hd₁
  have hreg : 0 < regOf κ₀ lam d :=
    mul_pos hκ₀ (Real.rpow_pos_of_pos (mul_pos hd.2.1 hd.2.2.1) _)
  have hY0 : 0 ≤ Y := (hd.2.2.2.1.2.2 (0, 0)).le.trans (hY (0, 0))
  have h1 := (frameB_bounds (lam := lam) hd hκ₀ hY hd₁ U).2.1
  have hO : hsSq (outMat d W) ≤ Y * T := (cent_mass hd hY (ω₀ := ∑ x : Site l, ∑ i : Fin 4,
    |Return.chord (ellOf d) i x - Return.chord (ellOf d) i (0, 0)|) W (0, 0) 0
      fun x _ _ => (Finset.single_le_sum (f := fun i : Fin 4 =>
        |Return.chord (ellOf d) i x - Return.chord (ellOf d) i (0, 0)|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ 0)).trans
        (Finset.single_le_sum (f := fun x : Site l => ∑ i : Fin 4,
          |Return.chord (ellOf d) i x - Return.chord (ellOf d) i (0, 0)|)
          (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ x))).2.trans
    (mul_le_mul_of_nonneg_left hW hY0)
  have hU0 := rank_hsNonneg (outMat d U)
  -- the logarithm
  have h2 : frameLog κ₀ lam U d / d₁ ≤ Real.log (100 * Y * T + κ) := by
    refine h1.trans (Real.log_le_log ?_ ?_)
    · rw [rank_trace hd]
      positivity
    · rw [rank_trace hd, div_le_iff₀ hd0]
      have h3 := mul_le_mul_of_nonneg_left hO hd0.le
      have h4 := mul_le_mul_of_nonneg_left hκ hd0.le
      linarith
  -- the phase observable
  have h5 : frameFn κ₀ lam U d ≤ 3 * S₀ ^ 4 := by
    have h6 : RestrAt d (regOf κ₀ lam d) 0 C U := fun i rev f =>
      ⟨fun j hj => (hU i rev f).1 j (hj.trans zero_le_one),
        fun j hj hj' => absurd (hj.trans hj') (by norm_num)⟩
    refine (frameD_le hd hκ₀ hd₁ U h6).2.2.trans ?_
    gcongr
  have h7 : (d₁ : ℝ) / d.m ≤ a := (div_le_iff₀ hd.2.1).2 hdu
  have h8 : 0 ≤ (d₁ : ℝ) / d.m := div_nonneg hd0.le hd.2.1.le
  have h9 : 2 * ((d₁ : ℝ) / d.m) * frameFn κ₀ lam U d ≤ Ce * a := by
    calc 2 * ((d₁ : ℝ) / d.m) * frameFn κ₀ lam U d
        ≤ 2 * ((d₁ : ℝ) / d.m) * (3 * S₀ ^ 4) := by gcongr
      _ = 6 * S₀ ^ 4 * (d₁ / d.m) := by ring
      _ ≤ 6 * S₀ ^ 4 * a := by gcongr
      _ ≤ _ := mul_le_mul_of_nonneg_right hCe (h8.trans h7)
  rw [respObs]
  linarith

variable {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The times of an interval increase. -/
private theorem rank_t_mono (L : Leg l n Ωs) {i j : ℕ} (h : i ≤ j) : L.t i ≤ L.t j :=
  L.g.strictMono.monotone (Fin.mk_le_mk.2 (min_le_min_right n (Nat.add_le_add_left h _)))

/-- A potential in the guard gives a frozen state. -/
private theorem rank_statePt {L : Leg l n Ωs} (hB : L.BaseOK) (hγ : 0 < L.γ)
    {ω : GridSpace (Site l) n Ωs} {j : ℕ} (h : (L.st ω j).2 ∈ L.guard ω (L.k₀ + j)) :
    StatePt (respHam' (L.H0 ω) (L.st ω j).2) L.E (L.dat ω j) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := commOps_root (hB.2 ω) hγ h.1
  exact ⟨⟨h1, h2⟩, h3, h4, h5, h6⟩

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The size, the width and the length `ℓ` of the state at a node. -/
private theorem rank_dat (L : Leg l n Ωs) (hγ : 0 < L.γ) (ω : GridSpace (Site l) n Ωs) (j : ℕ) :
    (L.dat ω j).m = L.uSize ∧ (L.dat ω j).m * (L.dat ω j).β = Real.exp (-L.t j) ∧
      ellOf (L.dat ω j) = L.uSize * Real.exp (L.t j / 2) := by
  have h1 : (L.dat ω j).m = 1 / L.γ ∧ (L.dat ω j).β = L.γ * Real.exp (-L.t j) := by
    simp only [Run.dat, stateData', remVar, and_self]
  refine ⟨h1.1, ?_, Spatial.empiricalLineRun_ellOf (L.H0 ω) L.E hγ _⟩
  rw [h1.1, h1.2, ← mul_assoc, one_div_mul_cancel hγ.ne', one_mul]

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The regularizer of the last quarter at a node is `κ_s = e^{C_κ(1+r) − λ(s−r)}`. -/
private theorem rank_reg (L : Leg l n Ωs) (hγ : 0 < L.γ) {Cκ lam r X : ℝ} (hlam : lam ≤ 1 / 100)
    (h0 : L.t 0 = r + X) (ω : GridSpace (Site l) n Ωs) (j : ℕ) :
    regOf (rankK0 Cκ lam r X) lam (L.dat ω j) = respKap Cκ lam r (L.el j) := by
  refine (respKap_eq (X := X) hlam (sub_nonneg.2 (rank_t_mono L (Nat.zero_le j)))).2 l _ ?_
  rw [(rank_dat L hγ ω j).2.1]
  refine congrArg (fun x => Real.exp (-x)) ?_
  rw [h0]
  ring

/-- The first node after a time inside the interval is at distance at most `1` from it. -/
private theorem rank_node {c : LegLow} {ε N0 AF D : ℝ} {L : Leg l n Ωs} (h : L.Adm c ε N0 AF D)
    (hAF : 0 ≤ AF) {s : ℝ} {jv : ℕ} (hjv : jv ≤ L.nT) (h0 : L.t 0 < s) (hT : s ≤ L.t jv) :
    ∃ jb ≤ jv, s ≤ L.t jb ∧ L.t jb ≤ s + 1 := by
  classical
  obtain ⟨-, -, -, -, hNg, hmesh, -⟩ := h.grid
  have hl : (1 : ℝ) ≤ l := by exact_mod_cast NeZero.one_le
  have hNg1 : 1 ≤ L.Ng := le_trans (one_le_pow₀ hl) hNg
  have hstep : ∀ k : Fin n, L.g.time k.succ - L.g.time k.castSucc ≤ 1 := fun k => by
    have h1 : L.g.time k.succ - L.g.time k.castSucc ≤ L.g.mesh := by
      unfold GridNodes.mesh
      exact le_ciSup (f := fun k : Fin n => L.g.time k.succ - L.g.time k.castSucc)
        (Set.finite_range _).bddAbove k
    exact h1.trans (hmesh.trans (Real.rpow_le_one_of_one_le_of_nonpos hNg1 (by linarith)))
  have hex : ∃ j, s ≤ L.t j := ⟨jv, hT⟩
  refine ⟨Nat.find hex, Nat.find_min' hex hT, Nat.find_spec hex, ?_⟩
  obtain ⟨m, hm⟩ : ∃ m, Nat.find hex = m + 1 := by
    refine Nat.exists_eq_succ_of_ne_zero fun h1 => ?_
    have h2 := Nat.find_spec hex
    rw [h1] at h2
    linarith
  have hlt : L.t m < s := not_le.1 (Nat.find_min hex (by omega))
  have hmT : m + 1 ≤ jv := hm ▸ Nat.find_min' hex hT
  have hn := h.nodes
  have h3 := hstep ⟨L.k₀ + m, by omega⟩
  have h4 : L.t (m + 1) = L.g.time (Fin.succ ⟨L.k₀ + m, by omega⟩) :=
    congrArg L.g.time (Fin.ext (Nat.min_eq_left (by omega)))
  have h5 : L.t m = L.g.time (Fin.castSucc ⟨L.k₀ + m, by omega⟩) :=
    congrArg L.g.time (Fin.ext (Nat.min_eq_left (by omega)))
  rw [hm, h4]
  rw [h5] at hlt
  linarith

/-- (34.1) [eq:L15] at the nodes up to `v` bounds the field: `y ≤ e^{C(1 + b + √v + v/√u)}`. -/
private theorem rank_field {c : LegLow} {S : LegStop} {KV KJ Ce Ce' v : ℝ} {ν : ℕ}
    {L : Leg l n Ωs} {ω : GridSpace (Site l) n Ωs} {j : ℕ} (hB : L.BaseOK) (hγ : 0 < L.γ)
    (hG : RankGuard c S KV KJ Ce ν L ω j) (hCe : 0 ≤ Ce) (hCe' : 3 * Ce ≤ Ce') (hb : 0 ≤ L.bi)
    (hu : 1 ≤ L.uSize) (hel : L.el j ≤ v) (hv : 0 ≤ v) (x : Site l) :
    (L.dat ω j).y x ≤ Real.exp (Ce' * (1 + L.bi + √v + v / √L.uSize)) := by
  have hd := rank_statePt hB hγ hG.node.guard
  have hy := hd.2.2.2.1.2.2 x
  have h1 : (L.dat ω j).y x ≤ ‖(L.dat ω j).G x x‖ := by
    have h2 : (L.dat ω j).ν x = (L.dat ω j).G x x := by
      rw [hd.2.2.2.2]
      exact hd.2.2.2.1.2.1 x
    rw [RespData.y, h2]
    exact (le_abs_self _).trans (Complex.abs_im_le_norm _)
  have h3 : 0 ≤ 1 / (L.dat ω j).y x := (one_div_pos.2 hy).le
  have h4 := hG.entry x x
  rw [Real.log_le_iff_le_exp (by positivity)] at h4
  refine h1.trans (le_trans (by linarith) (h4.trans (Real.exp_le_exp.2 ?_)))
  have hs1 : 1 ≤ √L.uSize := Real.one_le_sqrt.2 hu
  have hs0 : 0 < √L.uSize := by linarith
  have h5 : √(1 + L.el j) ≤ 1 + √v := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith [Real.sq_sqrt hv, Real.sqrt_nonneg v]
  have h6 : (1 + L.el j) / √L.uSize ≤ 1 + v / √L.uSize := by
    rw [div_le_iff₀ hs0, add_mul, div_mul_cancel₀ _ hs0.ne']
    linarith
  have hq : 0 ≤ v / √L.uSize := by positivity
  have h7 : 0 ≤ √v := Real.sqrt_nonneg v
  calc Ce * (1 + L.bi + √(1 + L.el j) + (1 + L.el j) / √L.uSize)
      ≤ Ce * (3 * (1 + L.bi + √v + v / √L.uSize)) :=
        mul_le_mul_of_nonneg_left (by linarith) hCe
    _ = 3 * Ce * (1 + L.bi + √v + v / √L.uSize) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hCe' (by positivity)

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The mean of a centered chord error over the frame at a node of the last quarter is at most
`e^{−3v/8}/400`. -/
private theorem rank_mean {L : Leg l n Ωs} (hγ : 0 < L.γ) {ω : GridSpace (Site l) n Ωs} {j e : ℕ}
    {H : Matrix (Site l) (Site l) ℂ} {E : ℝ} (hd : StatePt H E (L.dat ω j))
    {Cκ lam r X v a Y : ℝ} (hlam : lam ≤ 1 / 100) (h0 : L.t 0 = r + X) (hu : 1 ≤ L.uSize)
    (hY : ∀ x, (L.dat ω j).y x ≤ Y) {N d₁ : ℕ} (hd₁ : (d₁ : ℝ) ≤ a * L.uSize)
    (W : Matrix (Site l) (Fin N) ℝ) (hW : ∑ i, (∑ y, |W y i|) ^ 2 ≤ L.uSize ^ e)
    (hpart : ∀ y y' i i', W y i ≠ 0 → W y' i' ≠ 0 →
      Real.exp (-X / 2) * Anderson2D.torusDist y y' ≤ L.uSize ^ e * Real.exp (12 * r))
    {x₁ : Site l} {i₁ : Fin N} (hx₁ : W x₁ i₁ ≠ 0) (hj1 : 3 / 4 * v + X ≤ L.t j)
    (hcent : Real.exp (-(Cκ * (1 + r) - lam * (L.t j - X - r))) * (a * L.uSize) * Y *
      (L.uSize ^ e * Real.exp (12 * r) * Real.exp (-(L.t j - X) / 2)) ^ 2 * L.uSize ^ e ≤
        Real.exp (-(L.t j - X) / 2) / 400) (i : Fin 4) :
    (regOf (rankK0 Cκ lam r X) lam (L.dat ω j))⁻¹ * (d₁ * hsSq (centMat (L.dat ω j) W x₁ i)) ≤
      Real.exp (-(3 / 8 * v)) / 400 := by
  have hu0 : 0 < L.uSize := by linarith
  have hY0 : 0 ≤ Y := (hd.2.2.2.1.2.2 (0, 0)).le.trans (hY (0, 0))
  obtain ⟨s, hs⟩ : ∃ s, s = L.t j - X := ⟨_, rfl⟩
  have hreg : (regOf (rankK0 Cκ lam r X) lam (L.dat ω j))⁻¹ =
      Real.exp (-(Cκ * (1 + r) - lam * (s - r))) := by
    rw [rank_reg L hγ hlam h0, respKap, ← Real.exp_neg]
    refine congrArg (fun x => Real.exp (-(Cκ * (1 + r) - lam * x))) ?_
    unfold Leg.el
    rw [h0, hs]
    ring
  have hell := (rank_dat L hγ ω j).2.2
  obtain ⟨w, hw⟩ : ∃ w, w = L.uSize ^ e * Real.exp (12 * r) * Real.exp (-s / 2) := ⟨_, rfl⟩
  have hw0 : 0 ≤ w := by rw [hw]; positivity
  -- the centered chord on the support
  have hchord : ∀ x i', W x i' ≠ 0 →
      |Return.chord (ellOf (L.dat ω j)) i x - Return.chord (ellOf (L.dat ω j)) i x₁| ≤ w := by
    intro x i' hx
    have hell0 : 0 < ellOf (L.dat ω j) := by rw [hell]; positivity
    have h1 : (torusDist x x₁ : ℝ) ≤ L.uSize ^ e * Real.exp (12 * r) * Real.exp (X / 2) := by
      have h2 := mul_le_mul_of_nonneg_right (hpart x x₁ i' i₁ hx hx₁) (Real.exp_pos (X / 2)).le
      have h3 : Real.exp (-X / 2) * Real.exp (X / 2) = 1 := by
        rw [← Real.exp_add, ← Real.exp_zero]
        exact congrArg _ (by ring)
      calc (torusDist x x₁ : ℝ) = Real.exp (-X / 2) * Real.exp (X / 2) * torusDist x x₁ := by
            rw [h3, one_mul]
        _ = Real.exp (-X / 2) * torusDist x x₁ * Real.exp (X / 2) := by ring
        _ ≤ _ := h2
    refine (chord_diam _ _ hell0 i x x₁ h1).trans ?_
    rw [div_le_iff₀ hell0, hell, hw]
    have h4 : Real.exp (-s / 2) * Real.exp (L.t j / 2) = Real.exp (X / 2) := by
      rw [← Real.exp_add]
      exact congrArg _ (by rw [hs]; ring)
    calc L.uSize ^ e * Real.exp (12 * r) * Real.exp (X / 2)
        ≤ L.uSize ^ e * Real.exp (12 * r) * Real.exp (X / 2) * L.uSize :=
          le_mul_of_one_le_right (by positivity) hu
      _ = L.uSize ^ e * Real.exp (12 * r) * Real.exp (-s / 2) *
            (L.uSize * Real.exp (L.t j / 2)) := by rw [← h4]; ring
  have h1 := (cent_mass hd hY W x₁ i hchord).1
  have h2 : hsSq (centMat (L.dat ω j) W x₁ i) ≤ Y * w ^ 2 * L.uSize ^ e :=
    h1.trans (mul_le_mul_of_nonneg_left hW (by positivity))
  rw [← hs, ← hw] at hcent
  rw [hreg]
  calc Real.exp (-(Cκ * (1 + r) - lam * (s - r))) * (d₁ * hsSq (centMat (L.dat ω j) W x₁ i))
      ≤ Real.exp (-(Cκ * (1 + r) - lam * (s - r))) *
          (a * L.uSize * (Y * w ^ 2 * L.uSize ^ e)) := by
        have h3 : 0 ≤ a * L.uSize := (Nat.cast_nonneg _).trans hd₁
        have h4 := rank_hsNonneg (centMat (L.dat ω j) W x₁ i)
        gcongr
    _ = Real.exp (-(Cκ * (1 + r) - lam * (s - r))) * (a * L.uSize) * Y * w ^ 2 * L.uSize ^ e := by
        ring
    _ ≤ Real.exp (-s / 2) / 400 := hcent
    _ ≤ _ := by
        refine div_le_div_of_nonneg_right (Real.exp_le_exp.2 ?_) (by norm_num)
        rw [hs]
        linarith

end Path

/-! ### One path and the frames -/

section Detected

variable {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

/-- `Im⟨ξ, Gξ⟩ ≥ 0` at a state of the root domain, by Ward's identity. -/
private theorem rank_form {H0 : Matrix (Site l) (Site l) ℂ} {E γ s : ℝ} {Z : Site l → ℝ}
    (hH : RealSym H0) (hγ : 0 < γ) (hp : (Z, s) ∈ rootDomain' H0 E γ) (ξ : Site l → ℂ) :
    0 ≤ (star ξ ⬝ᵥ ((stateData' H0 E γ (Z, s)).G *ᵥ ξ)).im := by
  have hm : 0 < (stateData' H0 E γ (Z, s)).m := one_div_pos.2 hγ
  have h1 := (srcR_ward hH hγ hp 0 0 false
    (((Real.sqrt (stateData' H0 E γ (Z, s)).m)⁻¹ : ℂ) • ξ) 1 zero_le_one).2.1
  rwa [(srcOut_dictionary (stateData' H0 E γ (Z, s)) hm 0 0 false ξ ξ).2.2] at h1

/-- The squared Hilbert–Schmidt norm is at most `∑_j‖x_j‖₁²`. -/
private theorem rank_hsCols {N : ℕ} (W : Matrix (Site l) (Fin N) ℝ) :
    hsSq (toC W) ≤ ∑ i, (∑ y, |W y i|) ^ 2 := by
  rw [hsSq, Finset.sum_comm]
  refine Finset.sum_le_sum fun i _ => ?_
  have h : ∀ y, ‖toC W y i‖ ^ 2 = |W y i| ^ 2 := fun y => by simp [toC]
  simp only [h]
  exact Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => abs_nonneg _

/-- The union of the five exceptional sets of the frame. -/
private theorem rank_union {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {E₁ E₂ E₃ E₄ E₅ V : Set Ω} (h₁ : μ E₁ ≤ ENNReal.ofReal (1 / 1000))
    (h₂ : μ E₂ ≤ ENNReal.ofReal (1 / 1000)) (h₃ : μ E₃ ≤ ENNReal.ofReal (1 / 100))
    (h₄ : μ E₄ ≤ ENNReal.ofReal (1 / 100)) (h₅ : μ E₅ ≤ ENNReal.ofReal (1 / 100))
    (hV : V ⊆ E₁ ∪ E₂ ∪ E₃ ∪ E₄ ∪ E₅) : μ V ≤ ENNReal.ofReal (32 / 1000) := by
  calc μ V ≤ μ E₁ + μ E₂ + μ E₃ + μ E₄ + μ E₅ :=
        (measure_mono hV).trans <| (measure_union_le _ _).trans <| add_le_add_left
          ((measure_union_le _ _).trans <| add_le_add_left ((measure_union_le _ _).trans <|
            add_le_add_left (measure_union_le _ _) _) _) _
    _ ≤ ENNReal.ofReal (1 / 1000) + ENNReal.ofReal (1 / 1000) + ENNReal.ofReal (1 / 100) +
          ENNReal.ofReal (1 / 100) + ENNReal.ofReal (1 / 100) := by gcongr
    _ = ENNReal.ofReal (32 / 1000) := by
        rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
          ← ENNReal.ofReal_add (by norm_num) (by norm_num),
          ← ENNReal.ofReal_add (by norm_num) (by norm_num),
          ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
        norm_num

/-- The tests of the frame for one path that satisfies the hypotheses of Lemma 25 [lem:rank] and
violates (34.6) [eq:L19]: outside a set of frames of probability at most `32/1000`, the frame
starts, its size is at most `1000u^{e+1}`, and if (34.2) [eq:restr] holds on the last quarter, then
the pair is in the event of the last quarter. -/
private theorem rank_detected {c : LegLow} {S : LegStop} {ε N0 AF Dt ε₁ a₀ r X v a KV KJ CG Ce Ce'
    Cκ lam c₅ S₀ u₀ : ℝ} {ν e jb jv N : ℕ} {L : Leg l n Ωs}
    {W : GridSpace (Site l) n Ωs → Matrix (Site l) (Fin N) ℝ} {ω : GridSpace (Site l) n Ωs}
    {C : ℕ → ℝ} (hRun : RankRun c S ε N0 AF Dt ε₁ a₀ r X v a L jv W)
    (hε₁ : 0 < ε₁) (hε9 : ε₁ ≤ 1 / 9) (ha₀ : a₀ ≤ 1) (hu1 : 1 ≤ L.uSize) (hu₀ : u₀ ≤ L.uSize)
    (hd₁ : 1 ≤ ⌊a * L.uSize⌋₊) (hCe : 0 ≤ Ce) (hCe' : 3 * Ce ≤ Ce') (hS₀ : 6 * S₀ ^ 4 ≤ Ce')
    (hlam : lam ≤ 1 / 100) (hlam0 : 0 < lam) (hC0 : 0 ≤ C 0) (hC1 : C 0 ≤ S₀) (hjj : jb ≤ jv)
    (hjb : 3 / 4 * v + X ≤ L.t jb)
    (hstart : ∀ d : RespData l, u₀ ≤ d.m → ∀ (d₁ : ℕ) (W : Matrix (Site l) (Fin N) ℝ),
      FrameInit CG e d r X W → (d₁ : ℝ) ≤ d.m →
      stdGauss (Fin N × Fin d₁) {Z | ¬ ∀ i : Fin 4, StartBounds d (Real.exp (Cκ * (1 + r)))
        (Return.chord 1 i) 1 (toC (W * gaussMat Z))} ≤ ENNReal.ofReal (1 / 1000))
    (hcent : ∀ s, 3 / 4 * v ≤ s → s ≤ v →
      Real.exp (-(Cκ * (1 + r) - lam * (s - r))) * (a * L.uSize) *
          Real.exp (Ce' * (1 + L.bi + √v + v / √L.uSize)) *
          (L.uSize ^ e * Real.exp (12 * r) * Real.exp (-s / 2)) ^ 2 * L.uSize ^ e ≤
        Real.exp (-s / 2) / 400)
    (hquart : Real.log (100 * Real.exp (Ce' * (1 + L.bi + √v + v / √L.uSize)) * L.uSize ^ e +
          Real.exp (Cκ * (1 + r) - lam * (3 / 4 * v - r))) + Ce' * a ≤ 5 / 12 * (c₅ * (a * v)))
    (hnum : (⌊a * L.uSize⌋₊ : ℝ) ^ 3 * 10 ^ 5 * Real.exp (-(c₅ * (a * v) / 3)) ≤
          Real.exp (-(c₅ / 4 * (a * v))))
    (hW : RankStart CG e r X L (W ω) ω) (hG : ∀ j ≤ jv, RankGuard c S KV KJ Ce ν L ω j)
    (htail : Real.exp (-(c₅ / 4 * (a * v))) <
      svTail (outMat (L.dat ω jv) (W ω)) (⌊a * L.uSize⌋₊ - 1)) :
    stdGauss (Fin N × Fin ⌊a * L.uSize⌋₊) {Z | ¬ ((∀ i : Fin 4, StartBounds (L.dat ω 0)
          (Real.exp (Cκ * (1 + r))) (Return.chord 1 i) 1 (toC (W ω * gaussMat Z))) ∧
        hsSq (toC (W ω * gaussMat Z)) ≤ 1000 * L.uSize ^ (e + 1) ∧
        ((∀ j, jb ≤ j → j ≤ jv → RestrAt (L.dat ω j)
            (regOf (rankK0 Cκ lam r X) lam (L.dat ω j)) 1 C (W ω * gaussMat Z)) →
          respObs (rankK0 Cκ lam r X) lam 2 (W ω * gaussMat Z) (L.dat ω jb) ≤
              5 / 12 * (c₅ * (a * v)) ∧
            (∃ x₁, badLength L (rankK0 Cκ lam r X) lam jb jv (W ω * gaussMat Z) x₁ ω ≤ v / 100) ∧
            -(c₅ * (a * v) / 3) * ⌊a * L.uSize⌋₊ <
              frameLog (rankK0 Cκ lam r X) lam (W ω * gaussMat Z) (L.dat ω jv)))} ≤
      ENNReal.ofReal (32 / 1000) := by
  have hadm := hRun.adm
  have hγ := hadm.grid.1
  have hu0 : 0 < L.uSize := by linarith
  obtain ⟨hX, ht0⟩ := hRun.start
  obtain ⟨hjT, htv⟩ := hRun.finish
  have hrat := hRun.ratios
  obtain ⟨hv0, hav, -, -⟩ := ratios_large hrat hε₁ ha₀ hu1
  have ha0 : 0 < a := hrat.slope.1
  have ha1 : a ≤ 1 := hrat.slope.2.trans ha₀
  have hr : 0 ≤ r := (mul_nonneg (by norm_num) (Real.log_nonneg hu1)).trans hrat.late
  have hv9 : 9 ≤ v := by
    have h1 : (9 : ℝ) ≤ 1 / ε₁ := (le_one_div (by norm_num) hε₁).2 hε9
    exact h1.trans (hav.trans (mul_le_of_le_one_left hv0.le ha1))
  have hb := hadm.bi_small.1
  have hfl : (⌊a * L.uSize⌋₊ : ℝ) ≤ a * L.uSize := Nat.floor_le (by positivity)
  have hflu : (⌊a * L.uSize⌋₊ : ℝ) ≤ L.uSize := hfl.trans (mul_le_of_le_one_left hu0.le ha1)
  have hκ₀ : 0 < rankK0 Cκ lam r X := Real.exp_pos _
  have hst : ∀ j ≤ jv, StatePt (respHam' (L.H0 ω) (L.st ω j).2) L.E (L.dat ω j) := fun j hj =>
    rank_statePt hadm.base hγ (hG j hj).node.guard
  have hel : ∀ j ≤ jv, L.el j ≤ v := fun j hj => by
    have h1 := rank_t_mono L hj
    unfold Leg.el
    linarith
  have hY : ∀ j ≤ jv, ∀ x, (L.dat ω j).y x ≤
      Real.exp (Ce' * (1 + L.bi + √v + v / √L.uSize)) := fun j hj =>
    rank_field hadm.base hγ (hG j hj) hCe hCe' hb hu1 (hel j hj) hv0.le
  -- a site of the support
  have htail0 : 0 < svTail (outMat (L.dat ω jv) (W ω)) (⌊a * L.uSize⌋₊ - 1) :=
    (Real.exp_pos _).trans htail
  obtain ⟨x₁, i₁, hx₁⟩ : ∃ x₁ i₁, W ω x₁ i₁ ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have h1 : W ω = 0 := by
      ext x i
      exact hcon x i
    have h2 : outMat (L.dat ω jv) (W ω) = 0 := by
      rw [outMat, h1]
      have h3 : toC (0 : Matrix (Site l) (Fin N) ℝ) = 0 := by
        ext x i
        simp [toC]
      rw [h3, Matrix.mul_zero]
    have h4 := (outMat_gram (hst jv le_rfl) (W ω)).2
    have h5 : svTail (outMat (L.dat ω jv) (W ω)) (⌊a * L.uSize⌋₊ - 1) ≤
        svTail (outMat (L.dat ω jv) (W ω)) 0 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_left (Nat.zero_le _))
        fun _ _ _ => sq_nonneg _
    have h6 : hsSq (0 : Matrix (Site l) (Fin N) ℂ) = 0 := by simp [hsSq]
    exact absurd htail0 (not_lt.2 (h5.trans_eq (h4.trans (by rw [h2, h6]))))
  -- the start of the frame
  have hinit : FrameInit CG e (L.dat ω 0) r X (W ω) := by
    have hdat := rank_dat L hγ ω 0
    refine ⟨hX, by rw [hdat.1]; exact hrat.late, ?_, fun ξ => ?_, hW.kernel, ?_⟩
    · rw [eq_div_iff (by rw [hdat.1]; exact hu0.ne'), mul_comm, hdat.2.1, ht0]
    · exact rank_form (hadm.base.2 ω) hγ (hG 0 (Nat.zero_le _)).node.guard.1 ξ
    · rw [hdat.1]
      exact hW.cols
  have hdm : (L.dat ω 0).m = L.uSize := (rank_dat L hγ ω 0).1
  have E₁ := hstart (L.dat ω 0) (by rw [hdm]; exact hu₀) ⌊a * L.uSize⌋₊ (W ω) hinit
    (by rw [hdm]; exact hflu)
  -- the size, the bad times, the trace, and the least singular value
  have E₂ := frame_size (d₁ := ⌊a * L.uSize⌋₊) (W ω)
  have E₃ := rank_bad L ω (lam := lam) hκ₀ hv9 hjj ⌊a * L.uSize⌋₊ (W ω) x₁
    (fun j hj => ⟨_, _, hst j hj⟩)
    (fun j hj hjv i => rank_mean hγ (hst j hjv) hlam ht0 hu1 (hY j hjv) hfl (W ω) hW.cols hW.part
      hx₁ (hjb.trans (rank_t_mono L hj))
      (hcent (L.t j - X) (by linarith [rank_t_mono L hj]) (by linarith [rank_t_mono L hjv])) i)
    (by linarith)
  have E₄ := rank_markov (d₁ := ⌊a * L.uSize⌋₊) (outMat (L.dat ω jb) (W ω))
    (show (0 : ℝ) < 100 by norm_num)
  have hreal : ∀ i j, (((outMat (L.dat ω jv) (W ω))ᴴ * outMat (L.dat ω jv) (W ω)) i j).im = 0 :=
    fun i j => by
      rw [(outMat_gram (hst jv le_rfl) (W ω)).1]
      simp [toC]
  have E₅ := (least_tail hd₁ (outMat (L.dat ω jv) (W ω)) hreal htail0
    (show (0 : ℝ) < 1 / 100000 by norm_num)).trans (ENNReal.ofReal_le_ofReal
      (show Real.exp 1 * √(1 / 100000 / 2) ≤ 1 / 100 by
        have h1 : √(1 / 100000 / 2 : ℝ) ≤ 1 / 400 := by
          rw [Real.sqrt_le_left (by norm_num)]
          norm_num
        have h2 := Real.exp_one_lt_d9
        have h3 := Real.sqrt_nonneg (1 / 100000 / 2 : ℝ)
        nlinarith))
  refine rank_union _ E₁ E₂ E₃ E₄ E₅ fun Z hZ => ?_
  by_contra hcon
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt, not_not] at hcon
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hcon
  rw [Set.mem_ofPred_eq] at hZ
  refine hZ ⟨h1, ?_, fun hU => ⟨?_, ⟨x₁, h3⟩, ?_⟩⟩
  · refine h2.trans ?_
    have h6 := (rank_hsCols (W ω)).trans hW.cols
    have h7 := rank_hsNonneg (toC (W ω))
    calc 1000 * (⌊a * L.uSize⌋₊ : ℝ) * hsSq (toC (W ω)) ≤ 1000 * L.uSize * L.uSize ^ e := by gcongr
      _ = _ := by ring
  · refine rank_startValue (hst jb hjj) hκ₀ hd₁ (W ω) (W ω * gaussMat Z) (hU jb le_rfl hjj) hC0 hC1
      hS₀ (by rw [(rank_dat L hγ ω jb).1]; exact hfl) (hY jb hjj) hW.cols ?_ ?_ hquart
    · rw [(rank_out (L.dat ω jb) (W ω) (gaussMat Z) x₁ 0).1]
      exact h4
    · rw [rank_reg L hγ hlam ht0, respKap]
      refine Real.exp_le_exp.2 (sub_le_sub_left (mul_le_mul_of_nonneg_left ?_ hlam0.le) _)
      unfold Leg.el
      linarith
  · by_contra hlog
    obtain ⟨w, hw, hsmall⟩ := least_frame (lam := lam) (g := c₅ * (a * v) / 3) (hst jv le_rfl) hκ₀
      hd₁ (W ω * gaussMat Z) (by linarith)
    rw [(rank_out (L.dat ω jv) (W ω) (gaussMat Z) x₁ 0).1] at hsmall
    have h6 : ¬ l2sq ((outMat (L.dat ω jv) (W ω) * toC (gaussMat Z)) *ᵥ reVec w) ≤
        1 / 100000 * svTail (outMat (L.dat ω jv) (W ω)) (⌊a * L.uSize⌋₊ - 1) /
          (⌊a * L.uSize⌋₊ : ℝ) ^ 3 := fun h => h5 ⟨w, hw, h⟩
    have h7 := (not_le.1 h6).trans_le hsmall
    have hd0 : (0 : ℝ) < (⌊a * L.uSize⌋₊ : ℝ) ^ 3 := by
      have : (0 : ℝ) < ⌊a * L.uSize⌋₊ := by exact_mod_cast hd₁
      positivity
    rw [div_lt_iff₀ hd0] at h7
    linarith

end Detected

/-! ### The integration over the frames -/

section Fubini

variable {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

/-- The truncated product `XZ`: it is `XZ` where `‖XZ‖² ≤ T` and `0` elsewhere. It is measurable in
the pair, and its size is at most `T`. -/
private theorem rank_cut {N : ℕ} (d₁ : ℕ) {T : ℝ} (hT : 0 ≤ T) :
    ∃ cut : Matrix (Site l) (Fin N) ℝ × (Fin N × Fin d₁ → ℝ) → Matrix (Site l) (Fin d₁) ℝ,
      Measurable cut ∧ (∀ q, hsSq (toC (cut q)) ≤ T) ∧
      ∀ M Z, hsSq (toC (M * gaussMat Z)) ≤ T → cut (M, Z) = M * gaussMat Z := by
  classical
  have h1 : Measurable fun q : Matrix (Site l) (Fin N) ℝ × (Fin N × Fin d₁ → ℝ) =>
      q.1 * gaussMat q.2 := by
    refine measurable_pi_iff.2 fun x => measurable_pi_iff.2 fun i => ?_
    simp only [Matrix.mul_apply, gaussMat, Matrix.of_apply]
    exact Finset.measurable_sum _ fun j _ =>
      (measurable_fst.eval_matrix).mul ((measurable_pi_apply _).comp measurable_snd)
  have h2 : Measurable fun q : Matrix (Site l) (Fin N) ℝ × (Fin N × Fin d₁ → ℝ) =>
      hsSq (toC (q.1 * gaussMat q.2)) := by
    simp only [hsSq, toC, Matrix.map_apply]
    exact Finset.measurable_sum _ fun x _ => Finset.measurable_sum _ fun i _ =>
      ((Complex.measurable_ofReal.comp h1.eval_matrix).norm).pow_const 2
  refine ⟨fun q => if hsSq (toC (q.1 * gaussMat q.2)) ≤ T then q.1 * gaussMat q.2 else 0,
    Measurable.ite (measurableSet_le h2 measurable_const) h1 measurable_const, fun q => ?_,
    fun M Z h => ite_eq_left h⟩
  by_cases h : hsSq (toC (q.1 * gaussMat q.2)) ≤ T
  · simp only [h, ↓reduceIte]
  · simp only [h, ↓reduceIte]
    refine le_of_eq_of_le ?_ hT
    simp [hsSq, toC]

/-- The argument at the end of the proof of Lemma 25 [lem:rank] on one leg: if every violating path
is detected by all frames outside probability `32/1000`, and for each fixed frame the failure of
(34.2) [eq:restr] has probability at most `δ₁` and the event of the last quarter at most `δ₂`, then
the violating paths have probability at most `(1000/968)(δ₁ + δ₂)`. The guards do not depend on the
frame, so they enter through a measurable hull. -/
private theorem rank_fubini {c : LegLow} {ε N0 AF Dt : ℝ} (P : ∀ k, Measure (Ωs k))
    [∀ k, IsProbabilityMeasure (P k)] {L : Leg l n Ωs} (hL : L.Adm c ε N0 AF Dt) {N d₁ jb jv : ℕ}
    {W : GridSpace (Site l) n Ωs → Matrix (Site l) (Fin N) ℝ} (hW : Measurable[gridPast L.k₀] W)
    {τ : GridSpace (Site l) n Ωs → ℕ} (hτ : L.IsStop τ) {T K κ₀ lam R₁ R₂ R₃ : ℝ} (hT : 0 ≤ T)
    {κ : ℕ → ℝ} {C : ℕ → ℝ} (hκ : ∀ ω j, regOf κ₀ lam (L.dat ω j) = κ j)
    (Q V : Set (GridSpace (Site l) n Ωs)) {δ₁ δ₂ : ENNReal}
    (hQ : ∀ ω ∈ Q, jv ≤ τ ω ∧ ∀ j ≤ jv, (L.st ω j).1 = true ∧
      (L.st ω j).2 ∈ L.guard ω (L.k₀ + j))
    (h₁ : ∀ U : GridSpace (Site l) n Ωs → Matrix (Site l) (Fin d₁) ℝ, Measurable[gridPast L.k₀] U →
      (∀ ω, hsSq (toC (U ω)) ≤ T) →
      gridMeasure P (L.A ∩ {ω | (∀ i : Fin 4, StartBounds (L.dat ω 0) K (Return.chord 1 i) 1
          (toC (U ω))) ∧ ∃ j ≤ τ ω, (L.st ω j).1 = true ∧
            ¬ RestrAt (L.dat ω j) (κ j) 1 C (U ω)}) ≤ δ₁)
    (h₂ : ∀ U : GridSpace (Site l) n Ωs → Matrix (Site l) (Fin d₁) ℝ, Measurable[gridPast L.k₀] U →
      (∀ ω, hsSq (toC (U ω)) ≤ T) →
      gridMeasure P (L.A ∩ {ω | ω ∈ Q ∧
          (∀ j, jb ≤ j → j ≤ jv → RestrAt (L.dat ω j) (regOf κ₀ lam (L.dat ω j)) 1 C (U ω)) ∧
          respObs κ₀ lam 2 (U ω) (L.dat ω jb) ≤ R₁ ∧
          (∃ x₁, badLength L κ₀ lam jb jv (U ω) x₁ ω ≤ R₂) ∧
          R₃ < frameLog κ₀ lam (U ω) (L.dat ω jv)}) ≤ δ₂)
    (hV : ∀ ω ∈ V, ω ∈ L.A ∧ ω ∈ Q ∧ stdGauss (Fin N × Fin d₁) {Z |
      ¬ ((∀ i : Fin 4, StartBounds (L.dat ω 0) K (Return.chord 1 i) 1
          (toC (W ω * gaussMat Z))) ∧
        hsSq (toC (W ω * gaussMat Z)) ≤ T ∧
        ((∀ j, jb ≤ j → j ≤ jv → RestrAt (L.dat ω j)
            (regOf κ₀ lam (L.dat ω j)) 1 C (W ω * gaussMat Z)) →
          respObs κ₀ lam 2 (W ω * gaussMat Z) (L.dat ω jb) ≤ R₁ ∧
            (∃ x₁, badLength L κ₀ lam jb jv (W ω * gaussMat Z) x₁ ω ≤ R₂) ∧
            R₃ < frameLog κ₀ lam (W ω * gaussMat Z) (L.dat ω jv)))} ≤
      ENNReal.ofReal (32 / 1000)) :
    gridMeasure P V ≤ ENNReal.ofReal (1000 / 968) * (δ₁ + δ₂) := by
  classical
  have hp1 : IsProbabilityMeasure (stdGauss (Site l)) := rank_prob _
  have hp2 : IsProbabilityMeasure (gridMeasure (ι := Site l) P) := by
    unfold gridMeasure
    infer_instance
  have hp3 : IsProbabilityMeasure (stdGauss (Fin N × Fin d₁)) := rank_prob _
  obtain ⟨cut, hcut, hcutT, hcutE⟩ := rank_cut (l := l) (N := N) d₁ hT
  -- the frame as a function of the pair
  have hW' : Measurable W := hW.mono (gridPast_le _) le_rfl
  have hU : Measurable fun p : GridSpace (Site l) n Ωs × (Fin N × Fin d₁ → ℝ) =>
      cut (W p.1, p.2) := hcut.comp ((hW'.comp measurable_fst).prodMk measurable_snd)
  have hUe : ∀ x i, Measurable fun p : GridSpace (Site l) n Ωs × (Fin N × Fin d₁ → ℝ) =>
      cut (W p.1, p.2) x i := fun x i => hU.eval_matrix
  have hUc : ∀ x i, Measurable fun p : GridSpace (Site l) n Ωs × (Fin N × Fin d₁ → ℝ) =>
      toC (cut (W p.1, p.2)) x i := fun x i => by
    simp only [toC, Matrix.map_apply]
    exact Complex.measurable_ofReal.comp (hUe x i)
  have hUz : ∀ Z, Measurable[gridPast L.k₀] fun ω => cut (W ω, Z) := fun Z => by
    have h : Measurable fun M : Matrix (Site l) (Fin N) ℝ => cut (M, Z) :=
      hcut.comp (measurable_id.prodMk measurable_const)
    exact h.comp hW
  -- the state as a function of the pair
  have hd : ∀ j, rank_measDat fun p : GridSpace (Site l) n Ωs × (Fin N × Fin d₁ → ℝ) =>
      L.dat p.1 j := fun j => by
    obtain ⟨⟨a1, a2, a3, a4⟩, -⟩ := rank_state L hL j
    exact ⟨a1.comp measurable_fst, a2.comp measurable_fst, a3.comp measurable_fst,
      a4.comp measurable_fst⟩
  have hA : MeasurableSet L.A := gridPast_le _ _ hL.meas_A
  -- the two sets of pairs
  obtain ⟨Qm, hQm⟩ : ∃ Qm, Qm = toMeasurable (gridMeasure P) Q := ⟨_, rfl⟩
  obtain ⟨B₁, hB₁⟩ : ∃ B₁ : Set (GridSpace (Site l) n Ωs × (Fin N × Fin d₁ → ℝ)), B₁ =
      Prod.fst ⁻¹' L.A ∩ ((⋂ i : Fin 4, {p | StartBounds (L.dat p.1 0) K (Return.chord 1 i) 1
          (toC (cut (W p.1, p.2)))}) ∩
        ⋃ j : ℕ, Prod.fst ⁻¹' ({ω | j ≤ τ ω} ∩ {ω | (L.st ω j).1 = true ∧
            (L.st ω j).2 ∈ L.guard ω (L.k₀ + j)}) ∩
          {p | RestrAt (L.dat p.1 j) (κ j) 1 C (cut (W p.1, p.2))}ᶜ) := ⟨_, rfl⟩
  obtain ⟨B₂, hB₂⟩ : ∃ B₂ : Set (GridSpace (Site l) n Ωs × (Fin N × Fin d₁ → ℝ)), B₂ =
      Prod.fst ⁻¹' L.A ∩ ((⋂ j ∈ Finset.Icc jb jv,
          {p | RestrAt (L.dat p.1 j) (κ j) 1 C (cut (W p.1, p.2))}) ∩
        ({p | respObs κ₀ lam 2 (cut (W p.1, p.2)) (L.dat p.1 jb) ≤ R₁} ∩
          ((⋃ x₁, {p | badLength L κ₀ lam jb jv (cut (W p.1, p.2)) x₁ p.1 ≤ R₂}) ∩
            {p | R₃ < frameLog κ₀ lam (cut (W p.1, p.2)) (L.dat p.1 jv)}))) := ⟨_, rfl⟩
  have hR : ∀ j, MeasurableSet {p : GridSpace (Site l) n Ωs × (Fin N × Fin d₁ → ℝ) |
      RestrAt (L.dat p.1 j) (κ j) 1 C (cut (W p.1, p.2))} := fun j =>
    rank_restrMeas (κ j) 1 C hUe (hd j)
  have hτm : ∀ j, MeasurableSet {ω | j ≤ τ ω} := fun j => by
    cases j with
    | zero => simp
    | succ j =>
      have h : {ω | j + 1 ≤ τ ω} = {ω | τ ω ≤ j}ᶜ := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_compl_iff]
        omega
      rw [h]
      exact (gridPast_le _ _ (hτ.1 j)).compl
  have hm₁ : MeasurableSet B₁ := by
    rw [hB₁]
    exact (measurable_fst hA).inter ((MeasurableSet.iInter fun i =>
      rank_startMeas (Return.chord 1 i) K 1 hUc (hd 0)).inter (MeasurableSet.iUnion fun j =>
        (measurable_fst ((hτm j).inter (rank_state L hL j).2)).inter (hR j).compl))
  have hbad : ∀ x₁, Measurable fun p : GridSpace (Site l) n Ωs × (Fin N × Fin d₁ → ℝ) =>
      badLength L κ₀ lam jb jv (cut (W p.1, p.2)) x₁ p.1 := fun x₁ => by
    unfold badLength
    simp only [Finset.sum_filter]
    refine Finset.measurable_sum _ fun j _ => Measurable.ite ?_ measurable_const measurable_const
    rw [Set.ofPred_exists]
    exact MeasurableSet.iUnion fun i =>
      measurableSet_lt measurable_const ((rank_obsMeas κ₀ lam hUe (hd j)).2.2 x₁ i)
  have hm₂ : MeasurableSet B₂ := by
    rw [hB₂]
    exact (measurable_fst hA).inter ((Finset.measurableSet_biInter _ fun j _ => hR j).inter
      ((measurableSet_le (rank_obsMeas κ₀ lam hUe (hd jb)).2.1 measurable_const).inter
        ((MeasurableSet.iUnion fun x₁ => measurableSet_le (hbad x₁) measurable_const).inter
          (measurableSet_lt measurable_const (rank_obsMeas κ₀ lam hUe (hd jv)).1))))
  have hmQ : MeasurableSet (Prod.fst ⁻¹' Qm :
      Set (GridSpace (Site l) n Ωs × (Fin N × Fin d₁ → ℝ))) :=
    measurable_fst (by rw [hQm]; exact measurableSet_toMeasurable _ _)
  refine detect (gridMeasure P) (stdGauss (Fin N × Fin d₁)) V (B₁ ∪ Prod.fst ⁻¹' Qm ∩ B₂)
    (hm₁.union (hmQ.inter hm₂)) _ (fun ω hω => ?_) fun Z => ?_
  · -- a violating path
    obtain ⟨hωA, hωQ, hω⟩ := hV ω hω
    refine (measure_mono fun Z hZ => ?_).trans hω
    rw [Set.mem_ofPred_eq] at hZ ⊢
    intro hgood
    obtain ⟨g1, g2, g3⟩ := hgood
    have hc := hcutE (W ω) Z g2
    refine hZ ?_
    by_cases hall : ∀ j, j ≤ jv → RestrAt (L.dat ω j) (κ j) 1 C (W ω * gaussMat Z)
    · obtain ⟨g4, ⟨x₁, g5⟩, g6⟩ := g3 fun j _ hj => by
        rw [hκ]
        exact hall j hj
      refine Or.inr ⟨by rw [hQm]; exact subset_toMeasurable _ _ hωQ, ?_⟩
      rw [hB₂]
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_iInter, Set.mem_iUnion,
        Set.mem_ofPred_eq, Finset.mem_Icc, hc]
      exact ⟨hωA, fun j hj => hall j hj.2, g4, ⟨x₁, g5⟩, g6⟩
    · push Not at hall
      obtain ⟨j, hj, hn⟩ := hall
      refine Or.inl ?_
      rw [hB₁]
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_iInter, Set.mem_iUnion,
        Set.mem_ofPred_eq, Set.mem_compl_iff, hc]
      exact ⟨hωA, g1, j, ⟨hj.trans (hQ ω hωQ).1, (hQ ω hωQ).2 j hj⟩, hn⟩
  · -- a fixed frame
    have hs : {ω | (ω, Z) ∈ B₁ ∪ Prod.fst ⁻¹' Qm ∩ B₂} =
        {ω | (ω, Z) ∈ B₁} ∪ Qm ∩ {ω | (ω, Z) ∈ B₂} := rfl
    rw [hs]
    refine (measure_union_le _ _).trans (add_le_add ?_ ?_)
    · refine (measure_mono fun ω hω => ?_).trans (h₁ (fun ω => cut (W ω, Z)) (hUz Z)
        fun ω => hcutT _)
      rw [hB₁] at hω
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_iInter, Set.mem_iUnion,
        Set.mem_ofPred_eq, Set.mem_compl_iff] at hω
      obtain ⟨w1, w2, j, ⟨w3, w4⟩, w5⟩ := hω
      exact ⟨w1, w2, j, w3, w4.1, w5⟩
    · have hmz : MeasurableSet {ω | (ω, Z) ∈ B₂} := (measurable_prodMk_right hm₂)
      rw [hQm, Measure.measure_toMeasurable_inter hmz (measure_ne_top _ _)]
      refine (measure_mono fun ω hω => ?_).trans (h₂ (fun ω => cut (W ω, Z)) (hUz Z)
        fun ω => hcutT _)
      obtain ⟨w0, hω⟩ := hω
      rw [Set.mem_ofPred_eq, hB₂] at hω
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_iInter, Set.mem_iUnion,
        Set.mem_ofPred_eq, Finset.mem_Icc] at hω
      obtain ⟨w1, w2, w3, w4, w5⟩ := hω
      exact ⟨w1, w0, fun j hj hj' => by rw [hκ]; exact w2 j ⟨hj, hj'⟩, w3, w4, w5⟩

end Fubini

/-! ### Lemma 25 -/

/-- The exponents at the end of the proof of Lemma 25 [lem:rank]: the loss `d₁³` of the least
singular square, and the loss `d₁` of the projection, against `av`. -/
theorem rank_numeric (c₅ : ℝ) (hc : 0 < c₅) : ∃ ε₂ : ℝ, 0 < ε₂ ∧ ∀ ε₁ a₀ a r v u b : ℝ, 0 < ε₁ →
    ε₁ ≤ ε₂ → a₀ ≤ 1 → 0 ≤ b → 1 ≤ u → RankRatios ε₁ a₀ a r v u b →
      (⌊a * u⌋₊ : ℝ) ^ 3 * 10 ^ 5 * Real.exp (-(c₅ * (a * v) / 3)) ≤
          Real.exp (-(c₅ / 4 * (a * v))) ∧
        (⌊a * u⌋₊ : ℝ) * Real.exp (-(c₅ / 4 * (a * v))) ≤ Real.exp (-(c₅ / 4 * (a * v) / 2)) := by
  refine ⟨c₅ / 170, by positivity, ?_⟩
  intro ε₁ a₀ a r v u b hε hε2 ha₀ hb hu h
  obtain ⟨hv, -, -, -⟩ := ratios_large h hε ha₀ hu
  obtain ⟨⟨ha0, haa⟩, hsmall, -, -, -⟩ := h
  have hu0 : 0 < u := by linarith
  have hav : 0 < a * v := mul_pos ha0 hv
  have hl : 0 ≤ Real.log u := Real.log_nonneg hu
  have hq1 : 0 ≤ √v := Real.sqrt_nonneg _
  have hq2 : 0 ≤ v / √u := div_nonneg hv.le (Real.sqrt_nonneg _)
  have hM : 1 + Real.log u ≤ c₅ / 170 * (a * v) :=
    le_trans (by linarith) (hsmall.trans (mul_le_mul_of_nonneg_right hε2 hav.le))
  have hd : (⌊a * u⌋₊ : ℝ) ≤ Real.exp (Real.log u) := by
    rw [Real.exp_log hu0]
    exact (Nat.floor_le (by positivity)).trans
      (mul_le_of_le_one_left hu0.le (haa.trans ha₀))
  have h5 : (10 : ℝ) ^ 5 ≤ Real.exp 12 := by
    have h6 : Real.exp 12 = Real.exp 1 ^ 12 := by rw [← Real.exp_natCast_mul]; norm_num
    rw [h6]
    have h7 : (27 / 10 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) h7 12)
  constructor
  · calc (⌊a * u⌋₊ : ℝ) ^ 3 * 10 ^ 5 * Real.exp (-(c₅ * (a * v) / 3))
        ≤ Real.exp (Real.log u) ^ 3 * Real.exp 12 * Real.exp (-(c₅ * (a * v) / 3)) := by gcongr
      _ = Real.exp (3 * Real.log u + 12 + -(c₅ * (a * v) / 3)) := by
          rw [Real.exp_add, Real.exp_add, ← Real.exp_natCast_mul]
          norm_num
      _ ≤ _ := Real.exp_le_exp.2 (by linarith)
  · calc (⌊a * u⌋₊ : ℝ) * Real.exp (-(c₅ / 4 * (a * v)))
        ≤ Real.exp (Real.log u) * Real.exp (-(c₅ / 4 * (a * v))) := by gcongr
      _ = Real.exp (Real.log u + -(c₅ / 4 * (a * v))) := (Real.exp_add _ _).symm
      _ ≤ _ := Real.exp_le_exp.2 (by linarith)

/-- The sizes of an interval are monotone in the smallness `ε` and in the threshold `N₀`. -/
private theorem rank_adm {c : LegLow} {ε ε' N0 N0' AF Dt : ℝ} {l : ℕ} [NeZero l] {n : ℕ}
    {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)] {L : Leg l n Ωs}
    (hL : L.Adm c ε N0 AF Dt) (h : ε ≤ ε') (hN : N0' ≤ N0) : L.Adm c ε' N0' AF Dt := by
  have hp : 0 ≤ L.p := zero_le_one.trans hL.one_le_p
  have hu : 0 ≤ L.uSize := (one_div_pos.2 hL.grid.1).le
  have h1 : ε * L.p ≤ ε' * L.p := mul_le_mul_of_nonneg_right h hp
  obtain ⟨g1, g2, g3, g4, g5⟩ := hL.grid
  exact { hL with
    grid := ⟨g1, g2, g3, hN.trans g4, g5⟩
    p_small := hL.p_small.trans (mul_le_mul_of_nonneg_right h hu)
    log_small := hL.log_small.trans h1
    bi_small := ⟨hL.bi_small.1, hL.bi_small.2.trans h1⟩
    bs_small := ⟨hL.bs_small.1, hL.bs_small.2.trans h1⟩
    ei_small := ⟨hL.ei_small.1, hL.ei_small.2.trans h⟩ }

/-- The ratios (34.5) [eq:L18] are monotone in `ε₁` and in the bound of the slope. -/
private theorem rank_ratios {ε₁ ε₁' a₀ a₀' a r v u b : ℝ} (h : RankRatios ε₁ a₀ a r v u b)
    (hε : 0 < ε₁) (he : ε₁ ≤ ε₁') (ha : a₀ ≤ a₀') : RankRatios ε₁' a₀' a r v u b := by
  obtain ⟨⟨h1, h2⟩, h3, h4, h5, h6⟩ := h
  have hv : 0 < v := pos_of_mul_pos_right ((one_div_pos.2 hε).trans_le h6) (sq_nonneg a)
  exact ⟨⟨h1, h2.trans ha⟩, h3.trans (mul_le_mul_of_nonneg_right he (mul_pos h1 hv).le),
    h4.trans (mul_le_mul_of_nonneg_right he hv.le), h5,
    (one_div_le_one_div_of_le hε he).trans h6⟩

/-- The sum of the failures at one frame is at most `e^{−c₀u}` after the division by `.968`. -/
private theorem rank_final {cs cq c₀ u : ℝ} (hs : 2 * c₀ ≤ cs) (hq : 2 * c₀ ≤ cq) (hu : 0 ≤ u)
    (hc : 2 ≤ c₀ * u) (m : ENNReal) :
    ENNReal.ofReal (1000 / 968) * (4 * (ENNReal.ofReal (Real.exp (-(cs * u))) * m) +
      ENNReal.ofReal (Real.exp (-(cq * u))) * m) ≤ ENNReal.ofReal (Real.exp (-(c₀ * u))) * m := by
  have h4 : (4 : ENNReal) = ENNReal.ofReal 4 := by simp
  have h1 : ∀ c, 2 * c₀ ≤ c → Real.exp (-(c * u)) ≤ Real.exp (-(c₀ * u)) * (1 / 7) := by
    intro c hc'
    have h2 : Real.exp (-(c * u)) ≤ Real.exp (-(c₀ * u)) * Real.exp (-2) := by
      rw [← Real.exp_add, Real.exp_le_exp]
      have := mul_le_mul_of_nonneg_right hc' hu
      linarith
    refine h2.trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
    rw [Real.exp_neg, ← one_div]
    refine one_div_le_one_div_of_le (by norm_num) ?_
    have h3 : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_natCast_mul]; norm_num
    rw [h3]
    nlinarith [Real.exp_one_gt_d9]
  have h5 : 1000 / 968 * (4 * Real.exp (-(cs * u)) + Real.exp (-(cq * u))) ≤
      Real.exp (-(c₀ * u)) := by
    linarith [h1 cs hs, h1 cq hq, Real.exp_pos (-(c₀ * u))]
  calc _ = ENNReal.ofReal (1000 / 968 * (4 * Real.exp (-(cs * u)) + Real.exp (-(cq * u)))) * m := by
        rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_mul (by norm_num), ← h4]
        ring
    _ ≤ _ := by gcongr

/-- Lemma 25 [lem:rank] with the loss `d₁` of the projection paid by the same rate. -/
private theorem rank_core (KV KJ : ℝ) (ν : ℕ) (hKV : 1 ≤ KV) (hν : 4 ≤ ν) : ∃ c₁ : ℝ, 0 < c₁ ∧
    ∀ (S : LegStop) (low : Finset ℕ), S.Ok low → ∃ a₀ : ℝ, 0 < a₀ ∧ a₀ ≤ 1 ∧
    ∀ (CG Ce : ℝ) (e : ℕ), 0 ≤ CG → 0 ≤ Ce →
    ∃ ε₁ c₀ ε : ℝ, 0 < ε₁ ∧ 0 < c₀ ∧ 0 < ε ∧
    (∀ a r v u b : ℝ, 0 ≤ b → 1 ≤ u → RankRatios ε₁ a₀ a r v u b →
      (⌊a * u⌋₊ : ℝ) * Real.exp (-(c₁ * (a * v))) ≤ Real.exp (-(c₁ * (a * v) / 2))) ∧
    ∀ (c : LegLow) (Dt : ℝ), 0 < Dt →
    ∃ AF0 : ℝ, ∀ AF : ℝ, AF0 ≤ AF → ∃ N0 : ℝ,
      ∀ (l : ℕ) [NeZero l] (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
        (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (L : Leg l n Ωs) (jv N : ℕ)
        (r X v a : ℝ) (W : GridSpace (Site l) n Ωs → Matrix (Site l) (Fin N) ℝ),
        RankRun c S ε N0 AF Dt ε₁ a₀ r X v a L jv W →
      1 ≤ L.uSize ∧ 1 ≤ ⌊a * L.uSize⌋₊ ∧
      gridMeasure P (L.A ∩ {ω | RankStart CG e r X L (W ω) ω ∧
          (∀ j ≤ jv, RankGuard c S KV KJ Ce ν L ω j) ∧
          Real.exp (-(c₁ * (a * v))) < svTail (outMat (L.dat ω jv) (W ω)) (⌊a * L.uSize⌋₊ - 1)}) ≤
        ENNReal.ofReal (Real.exp (-(c₀ * L.uSize))) * gridMeasure P L.A := by
  obtain ⟨S₀, hS₀, Hsrc⟩ := rank_sources KV KJ ν hν
  obtain ⟨c₅, hc₅, Hq⟩ := quarter_drop KV S₀ hKV hS₀
  refine ⟨c₅ / 4, by positivity, fun S low hS => ?_⟩
  obtain ⟨as, cs, εs, C, has, hcs, hεs, hC1, hC0S, hC1S, Hsrc⟩ := Hsrc S low hS
  obtain ⟨lam, hlam, hlam1, Hq⟩ := Hq S low hS
  obtain ⟨aq, haq, haq1, Hq⟩ := Hq lam hlam le_rfl
  refine ⟨min as aq, lt_min has haq, (min_le_right _ _).trans haq1, fun CG Ce e hCG hCe => ?_⟩
  obtain ⟨Cκ₁, u₁, hCκ₁, hu₁, Hstart⟩ := frame_start CG hCG e
  obtain ⟨Cκ₂, u₂, hCκ₂, Hadm⟩ := frame_admissible e
  obtain ⟨Cκ, hCκ⟩ : ∃ Cκ, Cκ = max Cκ₁ Cκ₂ := ⟨_, rfl⟩
  have hCκ1 : Cκ₁ ≤ Cκ := by rw [hCκ]; exact le_max_left _ _
  have hCκ2 : Cκ₂ ≤ Cκ := by rw [hCκ]; exact le_max_right _ _
  have hCκ0 : 0 ≤ Cκ := hCκ₁.le.trans hCκ1
  obtain ⟨Ce', hCe'⟩ : ∃ Ce', Ce' = max (3 * Ce) (6 * S₀ ^ 4) := ⟨_, rfl⟩
  have hCe1 : 3 * Ce ≤ Ce' := by rw [hCe']; exact le_max_left _ _
  have hCe2 : 6 * S₀ ^ 4 ≤ Ce' := by rw [hCe']; exact le_max_right _ _
  have hCe0 : 0 ≤ Ce' := (by positivity : (0 : ℝ) ≤ 3 * Ce).trans hCe1
  obtain ⟨εa, cq, εq, hεa, hcq, hεq, Hq⟩ := Hq Cκ (e + 8) hCκ0
  obtain ⟨εb, hεb, Hnum⟩ := quarter_numeric c₅ lam Cκ Ce' e hc₅ hlam hCκ0 hCe0
  obtain ⟨εc, hεc, Hcent⟩ := cent_small Cκ Ce' e hCκ0 hCe0
  obtain ⟨εd, hεd, Hrank⟩ := rank_numeric c₅ hc₅
  obtain ⟨ε₁, hε₁, h1a, h1b, h1c, h1d, h19⟩ : ∃ ε₁ : ℝ, 0 < ε₁ ∧ ε₁ ≤ εa ∧ ε₁ ≤ εb ∧ ε₁ ≤ εc ∧
      ε₁ ≤ εd ∧ ε₁ ≤ 1 / 9 :=
    ⟨min εa (min εb (min εc (min εd (1 / 9)))), by positivity, min_le_left _ _,
      (min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)),
      (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        (min_le_left _ _))),
      (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        (min_le_right _ _)))⟩
  obtain ⟨c₀, hc₀, hc₀s, hc₀q⟩ : ∃ c₀ : ℝ, 0 < c₀ ∧ 2 * c₀ ≤ cs ∧ 2 * c₀ ≤ cq :=
    ⟨min cs cq / 2, by positivity, by linarith [min_le_left cs cq],
      by linarith [min_le_right cs cq]⟩
  obtain ⟨u₀, hu₀⟩ : ∃ u₀, u₀ = max 2 (max u₁ u₂) := ⟨_, rfl⟩
  have hu₀2 : 2 ≤ u₀ := by rw [hu₀]; exact le_max_left _ _
  have hu₀1 : u₁ ≤ u₀ := by rw [hu₀]; exact (le_max_left _ _).trans (le_max_right _ _)
  have hu₀3 : u₂ ≤ u₀ := by rw [hu₀]; exact (le_max_right _ _).trans (le_max_right _ _)
  have hu₀0 : 0 < u₀ := by linarith
  obtain ⟨ε, hε, hes, heq, hec, heu⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ εs ∧ ε ≤ εq ∧ ε ≤ c₀ / 2 ∧
      ε ≤ 1 / u₀ :=
    ⟨min εs (min εq (min (c₀ / 2) (1 / u₀))), by positivity, min_le_left _ _,
      (min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)),
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))⟩
  have ha₀1 : min as aq ≤ 1 := (min_le_right _ _).trans haq1
  refine ⟨ε₁, c₀, ε, hε₁, hc₀, hε, fun a r v u b hb hu hR =>
    (Hrank ε₁ _ a r v u b hε₁ h1d ha₀1 hb hu hR).2, fun c Dt hDt => ?_⟩
  -- the list of low orders is not read by the sources
  obtain ⟨c', hc'⟩ : ∃ c' : LegLow, c' = { c with low := ∅ } := ⟨_, rfl⟩
  have hS' : S.Ok c'.low := by
    rw [hc']
    exact { hS with
      order := ⟨hS.order.1, fun j hj => absurd hj (Finset.notMem_empty j)⟩
      ceil := fun j hj => absurd hj (Finset.notMem_empty j) }
  obtain ⟨AF1, Hsrc⟩ := Hsrc c' Dt hDt
  obtain ⟨AF2, Hq⟩ := Hq c Dt hDt
  refine ⟨max 0 (max AF1 AF2), fun AF hAF => ?_⟩
  have hAF0 : 0 ≤ AF := (le_max_left _ _).trans hAF
  obtain ⟨N1, Hsrc⟩ := Hsrc AF ((le_max_left _ _).trans ((le_max_right _ _).trans hAF))
  obtain ⟨N2, Hq⟩ := Hq AF ((le_max_right _ _).trans ((le_max_right _ _).trans hAF))
  refine ⟨max N1 N2, ?_⟩
  intro l _ n Ωs _ P _ L jv N r X v a W hRun
  have hadm := hRun.adm
  have hγ := hadm.grid.1
  obtain ⟨hue, -, hsz⟩ := L.sizes hε hadm
  have huu : u₀ ≤ L.uSize := ((le_one_div hu₀0 hε).2 heu).trans hue
  have hu1 : 1 ≤ L.uSize := by linarith
  have hu0 : 0 < L.uSize := by linarith
  obtain ⟨hX, ht0⟩ := hRun.start
  obtain ⟨hjT, htv⟩ := hRun.finish
  have hrat := hRun.ratios
  obtain ⟨hv0, hav, -, hau⟩ := ratios_large hrat hε₁ ha₀1 hu1
  have ha0 : 0 < a := hrat.slope.1
  have ha1 : a ≤ 1 := hrat.slope.2.trans ha₀1
  have hr : 0 ≤ r := (mul_nonneg (by norm_num) (Real.log_nonneg hu1)).trans hrat.late
  have hb := hadm.bi_small.1
  have h9 : (9 : ℝ) ≤ 1 / ε₁ := (le_one_div (by norm_num) hε₁).2 h19
  have hp : L.p ≤ L.uSize / 2 := by
    refine hadm.p_small.trans ?_
    have h1 : ε ≤ 1 / 2 := heu.trans (one_div_le_one_div_of_le (by norm_num) hu₀2)
    linarith [mul_le_mul_of_nonneg_right h1 hu0.le]
  have hrv : r ≤ 1 / 9 * v := hrat.start.trans (mul_le_mul_of_nonneg_right h19 hv0.le)
  have hvu : v ≤ L.uSize := by
    have h1 : v - r ≤ L.p := by
      have h2 := (hsz jv jv le_rfl hjT).2.2.1
      unfold Leg.el at h2
      linarith
    linarith
  have hd₁ : 1 ≤ ⌊a * L.uSize⌋₊ := by
    refine Nat.le_floor ?_
    rw [Nat.cast_one]
    have h1 : a ^ 2 * L.uSize ≤ a * L.uSize :=
      mul_le_mul_of_nonneg_right (by rw [sq]; exact mul_le_of_le_one_left ha0.le ha1) hu0.le
    linarith [hau hvu]
  refine ⟨hu1, hd₁, ?_⟩
  have hfl : (⌊a * L.uSize⌋₊ : ℝ) ≤ a * L.uSize := Nat.floor_le (by positivity)
  -- the start of the last quarter
  obtain ⟨jb, hjj, hjb1, hjb2⟩ := rank_node hadm hAF0 (s := 3 / 4 * v + X) hjT
    (by rw [ht0]; linarith) (by rw [htv]; linarith)
  -- the two statements at this leg
  have hadm' : L.Adm c' εs N1 AF Dt := by
    rw [hc']
    exact { rank_adm hadm hes (le_max_left _ _) with }
  have hRunU : ∀ U : GridSpace (Site l) n Ωs → Matrix (Site l) (Fin ⌊a * L.uSize⌋₊) ℝ,
      Measurable[gridPast L.k₀] U → RankRun c S εq N2 AF Dt εa aq r X v a L jv U := fun U hU =>
    ⟨rank_adm hadm heq (le_max_right _ _), hRun.gp_eq, hRun.volume, hRun.start, hRun.finish,
      rank_ratios hrat hε₁ h1a (min_le_right _ _), hU⟩
  have hstop := L.srcTau_stop hS' hadm' hRun.gp_eq KV KJ ν
  have hT : 1000 * L.uSize ^ (e + 1) ≤ Real.exp ((e + 8) * L.p) := by
    have h1 : (1000 : ℝ) ≤ Real.exp 7 := by
      have h5 : (27 / 10 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have h6 : Real.exp 7 = Real.exp 1 ^ 7 := by rw [← Real.exp_natCast_mul]; norm_num
      rw [h6]
      exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) h5 7)
    have h2 : L.uSize ≤ Real.exp L.p := by
      rw [← Real.log_le_iff_le_exp hu0]
      refine hadm.log_small.trans (mul_le_of_le_one_left (zero_le_one.trans hadm.one_le_p) ?_)
      exact heu.trans ((div_le_one hu₀0).2 (by linarith))
    calc 1000 * L.uSize ^ (e + 1) ≤ Real.exp 7 * Real.exp L.p ^ (e + 1) := by gcongr
      _ = Real.exp (7 + ((e + 1 : ℕ) : ℝ) * L.p) := by rw [← Real.exp_natCast_mul, Real.exp_add]
      _ ≤ _ := by
          refine Real.exp_le_exp.2 ?_
          push_cast
          linarith [hadm.one_le_p]
  have hvol : L.p ≤ pVol l := hadm.p_le
  refine (rank_fubini P hadm (N := N) (d₁ := ⌊a * L.uSize⌋₊) (jb := jb) (jv := jv) hRun.meas
    hstop.stop (T := 1000 * L.uSize ^ (e + 1)) (K := Real.exp (Cκ * (1 + r)))
    (κ₀ := rankK0 Cκ lam r X) (lam := lam) (R₁ := 5 / 12 * (c₅ * (a * v))) (R₂ := v / 100)
    (R₃ := -(c₅ * (a * v) / 3) * ⌊a * L.uSize⌋₊) (by positivity)
    (κ := fun j => respKap Cκ lam r (L.el j)) (C := C)
    (rank_reg L hγ hlam1 ht0) {ω | ∀ j ≤ jv, RankGuard c S KV KJ Ce ν L ω j} _
    (δ₁ := 4 * (ENNReal.ofReal (Real.exp (-(cs * L.uSize))) * gridMeasure P L.A))
    (δ₂ := ENNReal.ofReal (Real.exp (-(cq * L.uSize))) * gridMeasure P L.A)
    (fun ω hω => ?_) (fun U hU hUT => ?_) (fun U hU hUT => ?_) fun ω hω => ?_).trans
      (rank_final hc₀s hc₀q hu0.le ?_ _)
  · -- the stop of the sources is after `v` on the guards
    rw [Set.mem_ofPred_eq] at hω
    refine ⟨?_, fun j hj => ⟨(hω j hj).node.alive, (hω j hj).node.guard⟩⟩
    by_contra hcon
    have hlt : L.srcTau c' S KV KJ ν ω < jv := not_le.1 hcon
    rcases (firstBad_le_iff _ _ ω _).1 (le_refl (L.srcTau c' S KV KJ ν ω)) with h | ⟨i, hi, -, hb⟩
    · exact absurd (h.trans_lt hlt) (not_lt.2 hjT)
    · have hg := hω i (hi.trans hlt.le)
      have hn := hg.node
      refine hb ⟨?_, hg.mass, hg.moments⟩
      rw [hc']
      exact ⟨hn.alive, hn.guard, fun j hj => absurd hj (Finset.notMem_empty j), hn.matrix, hn.rect,
        hn.cap, hn.cells, hn.pair, hn.window, fun j hj => absurd hj (Finset.notMem_empty j),
        hn.compact⟩
  · -- the sources at one frame
    refine Hsrc l n Ωs P L (L.srcTau c' S KV KJ ν) _ U r X Cκ lam hadm' hstop ht0 hlam1
      (hfl.trans (mul_le_mul_of_nonneg_right (hrat.slope.2.trans (min_le_left _ _)) hu0.le)) hU
      fun ω f => ?_
    refine (Hadm l L.uSize L.p r (hu₀3.trans huu) hvol hrat.late _ (U ω) (hUT ω) f).trans ?_
    have h1 : Real.exp (Cκ₂ * (1 + r)) ≤ Real.exp (Cκ * (1 + r)) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hCκ2 (by linarith))
    have h2 : 0 ≤ ∑ i, ‖f i‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    gcongr
  · -- the last quarter at one frame
    exact Hq l n Ωs P L jb jv r X v a KJ Ce ν C U (hRunU U hU) hjj hjb1 hjb2 hC0S hC1S
      fun ω => (hUT ω).trans hT
  · -- a violating path
    obtain ⟨hωA, hω1, hω2, hω3⟩ := hω
    refine ⟨hωA, hω2, ?_⟩
    refine rank_detected (u₀ := u₁) hRun hε₁ h19 ha₀1 hu1 (hu₀1.trans huu) hd₁ hCe hCe1 hCe2 hlam1
      hlam (zero_le_one.trans hC1) hC0S hjj hjb1 (fun d hd d₁ M hM hdM => ?_) (fun s hs hs' => ?_)
      ?_ ?_ hω1 hω2 hω3
    · exact Hstart l d hd N d₁ M r X hM hdM Cκ hCκ1
    · exact Hcent ε₁ _ a r v L.uSize L.bi lam s hε₁ h1c ha₀1 hb hu1 hrat hlam hlam1 hs hs'
    · exact Hnum ε₁ _ a r v L.uSize L.bi hε₁ h1b ha₀1 hb hu1 hrat
    · exact (Hrank ε₁ _ a r v L.uSize L.bi hε₁ h1d ha₀1 hb hu1 hrat).1
  · have h1 : 1 / (c₀ / 2) ≤ L.uSize := (one_div_le_one_div_of_le hε hec).trans hue
    rw [div_le_iff₀ (by positivity)] at h1
    linarith

/-- The projection form of Lemma 25 [lem:rank]: a projection that is a measurable function of the
real Gram matrix `X^t(Im G_v)X` has rank at most `d₁ − 1` and leaves at most `e^{−c₁av/2}` in the
square of the Hilbert–Schmidt norm of `R_vG_vX`, on the same event and with the same constants. The
projection does not use the frame. -/
theorem rank_proj (KV KJ : ℝ) (ν : ℕ) (hKV : 1 ≤ KV) (hν : 4 ≤ ν) : ∃ c₁ : ℝ, 0 < c₁ ∧
    ∃ Pr : ∀ N : ℕ, ℝ → Matrix (Fin N) (Fin N) ℝ → Matrix (Fin N) (Fin N) ℝ,
    (∀ N θ, Measurable (Pr N θ) ∧ ∀ Γ, (Pr N θ Γ)ᵀ = Pr N θ Γ ∧ Pr N θ Γ * Pr N θ Γ = Pr N θ Γ) ∧
    ∀ (S : LegStop) (low : Finset ℕ), S.Ok low → ∃ a₀ : ℝ, 0 < a₀ ∧ a₀ ≤ 1 ∧
    ∀ (CG Ce : ℝ) (e : ℕ), 0 ≤ CG → 0 ≤ Ce →
    ∃ ε₁ c₀ ε : ℝ, 0 < ε₁ ∧ 0 < c₀ ∧ 0 < ε ∧ ∀ (c : LegLow) (Dt : ℝ), 0 < Dt →
    ∃ AF0 : ℝ, ∀ AF : ℝ, AF0 ≤ AF → ∃ N0 : ℝ,
      ∀ (l : ℕ) [NeZero l] (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
        (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (L : Leg l n Ωs) (jv N : ℕ)
        (r X v a : ℝ) (W : GridSpace (Site l) n Ωs → Matrix (Site l) (Fin N) ℝ),
        RankRun c S ε N0 AF Dt ε₁ a₀ r X v a L jv W →
      gridMeasure P (L.A ∩ {ω | RankStart CG e r X L (W ω) ω ∧
          (∀ j ≤ jv, RankGuard c S KV KJ Ce ν L ω j) ∧
          ¬ ((Pr N (Real.exp (-(c₁ * (a * v))))
                ((W ω)ᵀ * (L.dat ω jv).G.map Complex.im * W ω)).rank ≤ ⌊a * L.uSize⌋₊ - 1 ∧
            hsSq (outMat (L.dat ω jv) (W ω * (1 - Pr N (Real.exp (-(c₁ * (a * v))))
                ((W ω)ᵀ * (L.dat ω jv).G.map Complex.im * W ω)))) ≤
              Real.exp (-(c₁ * (a * v) / 2)))}) ≤
        ENNReal.ofReal (Real.exp (-(c₀ * L.uSize))) * gridMeasure P L.A := by
  obtain ⟨c₁, hc₁, H⟩ := rank_core KV KJ ν hKV hν
  choose Pr hPm hPp hPr using fun (N : ℕ) (θ : ℝ) (hθ : 0 < θ) => gram_proj N θ hθ
  refine ⟨c₁, hc₁, fun N θ => if h : 0 < θ then Pr N θ h else 0, fun N θ => ?_,
    fun S low hS => ?_⟩
  · by_cases h : 0 < θ
    · simp only [h, ↓reduceDIte]
      exact ⟨hPm N θ h, hPp N θ h⟩
    · simp only [h, ↓reduceDIte]
      exact ⟨measurable_const, fun Γ => by simp⟩
  obtain ⟨a₀, ha₀, ha₁, H⟩ := H S low hS
  refine ⟨a₀, ha₀, ha₁, fun CG Ce e hCG hCe => ?_⟩
  obtain ⟨ε₁, c₀, ε, hε₁, hc₀, hε, hloss, H⟩ := H CG Ce e hCG hCe
  refine ⟨ε₁, c₀, ε, hε₁, hc₀, hε, fun c Dt hDt => ?_⟩
  obtain ⟨AF0, H⟩ := H c Dt hDt
  refine ⟨AF0, fun AF hAF => ?_⟩
  obtain ⟨N0, H⟩ := H AF hAF
  refine ⟨N0, ?_⟩
  intro l _ n Ωs _ P _ L jv N r X v a W hRun
  obtain ⟨hu, hd₁, H⟩ := H l n Ωs P L jv N r X v a W hRun
  refine (measure_mono ?_).trans H
  rintro ω ⟨hωA, hω1, hω2, hω3⟩
  refine ⟨hωA, hω1, hω2, ?_⟩
  -- below the threshold the projection has the two properties
  by_contra htail
  have htail := not_lt.1 htail
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = Real.exp (-(c₁ * (a * v))) := ⟨_, rfl⟩
  have hθ0 : 0 < θ := by rw [hθ]; exact Real.exp_pos _
  rw [← hθ] at hω3 htail
  simp only [hθ0, ↓reduceDIte] at hω3
  have hd := rank_statePt hRun.adm.base hRun.adm.grid.1 (hω2 jv le_rfl).node.guard
  obtain ⟨h1, h2⟩ := hPr N θ hθ0 l (outMat (L.dat ω jv) (W ω))
    ((W ω)ᵀ * (L.dat ω jv).G.map Complex.im * W ω) (⌊a * L.uSize⌋₊ - 1)
    (outMat_gram hd (W ω)).1 htail
  refine hω3 ⟨h1, ?_⟩
  rw [(rank_out (L.dat ω jv) (W ω) _ (0, 0) 0).1]
  refine h2.trans (le_trans ?_ (hloss a r v L.uSize L.bi hRun.adm.bi_small.1 hu hRun.ratios))
  rw [← hθ, Nat.cast_sub hd₁, Nat.cast_one]
  linarith

/-- The guards of Lemma 25 [lem:rank] follow from the conclusions of an ordinary leg that starts at
the gap `1/16` with the kept gap `1/8`. -/
theorem rankGuard_of_good : ∃ CV : ℝ, 0 < CV ∧ ∀ (l : ℕ) [NeZero l] (n : ℕ)
    (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)] (c : LegLow) (O : LegOut)
    (S : LegStop) (Ch CD eM ε N0 AF D : ℝ) (L : Leg l n Ωs) (ω : GridSpace (Site l) n Ωs) (j ν : ℕ),
    L.Adm c ε N0 AF D → j ≤ L.nT → O.Holds → c.qin ≤ 1 / 16 → 0 ∈ c.low → ν ∈ c.low → 0 ≤ CD →
    CD * √(L.p / L.uSize) ≤ 1 / 40 → RespGood c O S (1 / 8) Ch CD eM L ω j →
      RankGuard c S (CV * O.mhi) (max (O.K 0) (O.K ν)) (O.C + CD + 1) ν L ω j := by
  obtain ⟨CV, hCV, H⟩ := respGood_source
  refine ⟨CV, hCV, ?_⟩
  intro l _ n Ωs _ c O S Ch CD eM ε N0 AF D L ω j ν hadm hj hO hq h0 hν hCD hsmall hG
  obtain ⟨h1, h2⟩ := H l n Ωs c O S (1 / 8) Ch CD eM ε N0 AF D L ω j hadm hj hG ν hν h0
  refine ⟨hG.node, h1, h2, (hG.gap hq rfl).1, fun x z => (hG.entry x z).trans ?_⟩
  have hu : 0 < L.uSize := one_div_pos.2 hadm.grid.1
  have hel : 0 ≤ L.el j := sub_nonneg.2
    (L.g.strictMono.monotone (Fin.mk_le_mk.2 (min_le_min_right n (Nat.le_add_right _ j))))
  have hb := hadm.bi_small.1
  have hC : 0 < O.C := hO.entry
  have h3 : CD * √((1 + L.el j) * L.p / L.uSize) ≤ √(1 + L.el j) := by
    rw [mul_div_assoc, Real.sqrt_mul (by linarith)]
    have h4 := mul_le_mul_of_nonneg_left hsmall (Real.sqrt_nonneg (1 + L.el j))
    have h5 := Real.sqrt_nonneg (1 + L.el j)
    calc _ = √(1 + L.el j) * (CD * √(L.p / L.uSize)) := by ring
      _ ≤ _ := h4.trans (by linarith)
  obtain ⟨E, hE⟩ : ∃ E, E = √(1 + L.el j) := ⟨_, rfl⟩
  obtain ⟨F, hF⟩ : ∃ F, F = (1 + L.el j) / √L.uSize := ⟨_, rfl⟩
  have hE0 : 0 ≤ E := hE ▸ Real.sqrt_nonneg _
  have hF0 : 0 ≤ F := hF ▸ div_nonneg (by linarith) (Real.sqrt_nonneg _)
  rw [← hE] at h3 ⊢
  rw [← hF, mul_add]
  have h6 : 0 ≤ (CD + 1) * (1 + L.bi) := by positivity
  have h7 : 0 ≤ (O.C + CD) * E := by positivity
  have h8 : 0 ≤ (O.C + 1) * F := by positivity
  linarith

end AndersonEdge
