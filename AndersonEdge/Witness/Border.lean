module

public import AndersonEdge.Assembly.Late
public import AndersonEdge.Assembly.PathNet
public import AndersonEdge.Density.PathData
public import AndersonEdge.Witness.Native
public import AndersonEdge.Witness.OpTest

/-!
# The border with the sections of §39

§41.2 [inw:35.2] with §39.2 [inw:33.2]: what two points of one section have in common, for the
labels that the section varies, and the operator test of §41.2 on the squares of the labels.
-/

@[expose] public section

open Matrix MeasureTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Spatial Anderson2D.Forest
open AndersonEdge.Lower AndersonEdge.Chart

noncomputable section

namespace AndersonEdge

variable {l kt n : ℕ} [NeZero l] [NeZero kt] {Ωs : Fin (n + 1) → Type}
  [∀ k, MeasurableSpace (Ωs k)]

/-- **The boundary data of a square at two points of a section**, (39.2) [eq:D9]: the native pencil
of the field `X` against that of the anchor `X₀` with the point change `x` of `H` at the center. The
boundary matrices agree up to `δ` in operator norm, the rows at the center up to `δ` and a
multiplier `m` with `|m − 1| ≤ η`. -/
structure SquarePair (M d : ℝ) (N : ℕ) (X X₀ : Sq (32 * N + 1) → ℝ) (x δ η : ℝ) : Prop where
  /-- The pencil of the point is invertible. -/
  unit : IsUnit (chartPencil M d (32 * N + 1) X).det
  /-- The pencil of the anchor with the point change is invertible. -/
  unit' : IsUnit (chartPencil M d (32 * N + 1) X₀ - x • pointProj ℝ (sqCtr N)).det
  /-- The boundary matrices. -/
  flux : OpLe (schurS (bdry ℝ (32 * N + 1)) (chartPencil M d (32 * N + 1) X) -
    schurS (bdry ℝ (32 * N + 1))
      (chartPencil M d (32 * N + 1) X₀ - x • pointProj ℝ (sqCtr N))) δ
  /-- The rows at the center. -/
  row : ∃ m : ℝ, |m - 1| ≤ η ∧
    vlen (schurV (bdry ℝ (32 * N + 1)) (chartPencil M d (32 * N + 1) X) (sqCtr N) -
      m • schurV (bdry ℝ (32 * N + 1))
        (chartPencil M d (32 * N + 1) X₀ - x • pointProj ℝ (sqCtr N)) (sqCtr N)) ≤ δ

/-- The standardized native field at the late node of the level `r` on the square of a site. -/
def sqField (Q : AsmPath l kt n Ωs) (B : ℝ) (H : HostPar) (r : ℕ) (ω : GridSpace (Site l) n Ωs)
    (c : Site l) : Sq (32 * sqNum B H.u H.h (Q.τ r) + 1) → ℝ :=
  stdNative Q.g H.u H.h Q.n₀ (Q.nd (r + 1)) ω ∘ sqPt c (32 * sqNum B H.u H.h (Q.τ r) + 1)

/-- **Two points of a section**, §41.2 [inw:35.2] with §39.2 [inw:33.2]: the point `ω` of the
section of the anchor `ω₀` for the varied labels `f` and the effective shifts `x`. The labels, the
weights and the residuals of `S` are the same, `|x_j| ≤ 3σ`, and the native fields agree off the
squares of the varied labels. In the fine case the boundary data on each square are those of the
anchor with the point change `x_j`, up to `e^{−U}` and a multiplier `1 + O(σe^{2H₀})` of the row; in
the literal case the field at a varied label changes by `x_j`. The outstanding parts, the decisions
after `i` and the field `ν` of the two points may differ. -/
structure SecPair (Q : AsmPath l kt n Ωs) (B : ℝ) (H : HostPar) (r : ℕ)
    (S : Finset (TileIndex kt kt)) (ω₀ ω : GridSpace (Site l) n Ωs) {n' : ℕ}
    (f : Fin n' ↪ Fin (Q.Y.num S)) (x : Fin n' → ℝ) : Prop where
  /-- The labels agree. -/
  site : Q.Y.site S ω = Q.Y.site S ω₀
  /-- The weights agree. -/
  wt : Q.Y.wt S ω = Q.Y.wt S ω₀
  /-- The residuals of the part agree. -/
  resid : ∀ a ∈ S, Q.R 1 ω a = Q.R 1 ω₀ a
  /-- The effective shifts are at most `3σ`. -/
  shift : ∀ j, |x j| ≤ 3 * varDev H.u
  /-- The native fields agree off the squares of the varied labels. -/
  off : ∀ z, (∀ j v, sqPt (Q.Y.site S ω₀ (f j)) (32 * sqNum B H.u H.h (Q.τ r) + 1) v ≠ z) →
    nativeX Q.g (1 / H.u) Q.n₀ (Q.nd (r + 1)) ω z = nativeX Q.g (1 / H.u) Q.n₀ (Q.nd (r + 1)) ω₀ z
  /-- The fine case, (39.2) [eq:D9]. -/
  fine : H.h < Real.exp (-sizeCut H.u) → ∀ j,
    SquarePair (lateM H.u H.h (Q.τ r)) H.d (sqNum B H.u H.h (Q.τ r))
      (sqField Q B H r ω (Q.Y.site S ω₀ (f j))) (sqField Q B H r ω₀ (Q.Y.site S ω₀ (f j))) (x j)
      (Real.exp (-precU H.u)) (3 * varDev H.u * Real.exp (2 * sizeCut H.u))
  /-- The literal case. -/
  literal : Real.exp (-sizeCut H.u) ≤ H.h → ∀ j,
    nativeX Q.g (1 / H.u) Q.n₀ (Q.nd (r + 1)) ω (Q.Y.site S ω₀ (f j)) =
      nativeX Q.g (1 / H.u) Q.n₀ (Q.nd (r + 1)) ω₀ (Q.Y.site S ω₀ (f j)) + x j

/-- **The border with §39 [sec:determinant]** for the forcing at `y`, §41.2 [inw:35.2]: at every
anchor
of `E` the varied labels are exactly the labels of `S` whose square with its collar does not contain
`y`; at most one label is omitted; the squares of the varied labels are embedded and disjoint; and
there are real centers `ξ` with `|ξ| ≤ σ` such that every point of the section in `E` is a pair with
the anchor for the effective shifts `x = ξ + X^{(1)} + X^{(2)}` of (39.3) [eq:D10]. -/
def SecBorder (Q : AsmPath l kt n Ωs) (B : ℝ) (H : HostPar) (r : ℕ)
    (S : Finset (TileIndex kt kt)) (y : Site l) (E : Set (GridSpace (Site l) n Ωs))
    (Z : Sections (GridSpace (Site l) n Ωs)) : Prop :=
  ∀ ω₀ ∈ E, ∃ (f : Fin (Z.num ω₀) ↪ Fin (Q.Y.num S)) (ξ : Fin (Z.num ω₀) → ℝ),
    (∀ j, j ∈ Set.range f ↔ sqRad B H.u H.h (Q.τ r) < torusDist (Q.Y.site S ω₀ j) y) ∧
    Q.Y.num S ≤ Z.num ω₀ + 1 ∧
    (∀ i j v v', sqPt (Q.Y.site S ω₀ (f i)) (32 * sqNum B H.u H.h (Q.τ r) + 1) v =
      sqPt (Q.Y.site S ω₀ (f j)) (32 * sqNum B H.u H.h (Q.τ r) + 1) v' → i = j ∧ v = v') ∧
    (∀ j, |ξ j| ≤ varDev H.u) ∧ ∀ ω ∈ E ∩ Z.sec ω₀,
      SecPair Q B H r S ω₀ ω f fun j => ξ j + (Z.shift ω₀ ω).1 j + (Z.shift ω₀ ω).2 j

/-- **The operator test on the path**, §41.2 [inw:35.2]: in the fine case the native field at the
late node passes `ExtTest` with the shifts `|x| ≤ 3σ` on the squares of all sites. It is a static
event of the unconditional law. -/
def extTests (Q : AsmPath l kt n Ωs) (B : ℝ) (H : HostPar) (r : ℕ) :
    Set (GridSpace (Site l) n Ωs) :=
  {ω | H.h < Real.exp (-sizeCut H.u) → ∀ c : Site l,
    ExtTest (lateM H.u H.h (Q.τ r)) H.d (3 * varDev H.u) (32 * sqNum B H.u H.h (Q.τ r) + 1)
      (sqCtr (sqNum B H.u H.h (Q.τ r))) (sqField Q B H r ω c)}

/-! ### The set of the fields that pass the test -/

/-- The inverse of the pencil at the field `X` with a point shift, times the boundary coupling, has
absolute row sums that are lower semicontinuous in the field: the fields with a sum at most `2` are
a closed set, §41.2 [inw:35.2]. -/
private lemma border_row_closed (M d y : ℝ) (n : ℕ) (o x : Sq n) :
    IsClosed {X : Sq n → ℝ |
      ∑ e, |((chartPencil M d n X + y • pointProj ℝ o)⁻¹ * bdry ℝ n) x e| ≤ 2} := by
  have hA : Continuous fun X : Sq n → ℝ => chartPencil M d n X + y • pointProj ℝ o := by
    unfold chartPencil
    refine Continuous.add (Continuous.sub continuous_const (Continuous.matrix_diagonal ?_))
      continuous_const
    exact continuous_pi fun v => continuous_const.add ((continuous_apply v).div_const _)
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro X hX
  rw [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hX
  have hdet : (chartPencil M d n X + y • pointProj ℝ o).det ≠ 0 := by
    intro h0
    rw [Matrix.nonsing_inv_apply_not_isUnit _ (by rw [h0]; exact not_isUnit_zero),
      Matrix.zero_mul] at hX
    simp only [Matrix.zero_apply, abs_zero, Finset.sum_const_zero] at hX
    linarith
  have hinv : ContinuousAt (fun X : Sq n → ℝ => (chartPencil M d n X + y • pointProj ℝ o)⁻¹) X := by
    have e : (fun X : Sq n → ℝ => (chartPencil M d n X + y • pointProj ℝ o)⁻¹) = fun X =>
        ((chartPencil M d n X + y • pointProj ℝ o).det)⁻¹ •
          (chartPencil M d n X + y • pointProj ℝ o).adjugate := by
      funext X
      rw [Matrix.inv_def, Ring.inverse_eq_inv']
    rw [e]
    exact (hA.matrix_det.continuousAt.inv₀ hdet).smul hA.matrix_adjugate.continuousAt
  have hsum : ContinuousAt (fun X : Sq n → ℝ =>
      ∑ e, |((chartPencil M d n X + y • pointProj ℝ o)⁻¹ * bdry ℝ n) x e|) X := by
    refine tendsto_finsetSum _ fun e _ => ?_
    have h1 : Continuous fun G : Matrix (Sq n) (Sq n) ℝ => |(G * bdry ℝ n) x e| := by
      have h2 : Continuous fun G : Matrix (Sq n) (Sq n) ℝ => G * bdry ℝ n :=
        continuous_id.matrix_mul continuous_const
      exact (h2.matrix_elem x e).abs
    exact h1.continuousAt.comp hinv
  filter_upwards [hsum.eventually (lt_mem_nhds hX)] with Y hY
  exact not_le.2 hY

/-- The fields that pass the operator test are a closed set, §41.2 [inw:35.2]. -/
private lemma border_closed (M d y₀ : ℝ) (n : ℕ) (o : Sq n) :
    IsClosed {X : Sq n → ℝ | ExtTest M d y₀ n o X} := by
  have h1 : IsClosed {X : Sq n → ℝ | FormLe M d n (cvec X) (1 / 4)} := by
    simp only [FormLe, Set.ofPred_forall]
    refine isClosed_iInter fun f => isClosed_iInter fun f' => isClosed_le ?_ continuous_const
    unfold cvec
    refine (continuous_finsetSum _ fun v _ => ?_).norm
    exact (continuous_const.mul (continuous_const.add
      ((Complex.continuous_ofReal.comp (continuous_apply v)).div_const _))).mul continuous_const
  have h2 : IsClosed {X : Sq n → ℝ | ∀ y : ℝ, |y| ≤ y₀ → ∀ x,
      ∑ e, |((chartPencil M d n X + y • pointProj ℝ o)⁻¹ * bdry ℝ n) x e| ≤ 2} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun y => isClosed_iInter fun _ => isClosed_iInter fun x =>
      border_row_closed M d y n o x
  exact h1.inter h2

/-- The native field on the square of a site is a function of the past, §41.2 [inw:35.2]. -/
private lemma border_field (Q : AsmPath l kt n Ωs) (B : ℝ) (H : HostPar) {r : ℕ}
    (hn : Q.n₀ ≤ Q.nd (r + 1)) (c : Site l) :
    Measurable[gridPast (Q.nd (r + 1))] fun ω => sqField Q B H r ω c := by
  let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast (Q.nd (r + 1))
  exact Measurable.of_eval fun v =>
    (PathPoint.nativeX_meas Q.g (1 / H.u) hn _).const_mul _

/-! ### The probability of a failure -/

/-- The coordinates of a standard Gaussian vector at different sites are a standard Gaussian vector,
for the squares of §41.2 [inw:35.2]. -/
private lemma border_gauss {σ ρ : Type} [Fintype σ] [Fintype ρ] {f : ρ → σ}
    (hf : Function.Injective f) :
    (stdGauss σ).map (fun (X : σ → ℝ) (y : ρ) => X (f y)) = stdGauss ρ := by
  have hi := (ProbabilityTheory.iIndepFun_pi
    (μ := fun _ : σ => ProbabilityTheory.gaussianReal 0 1)
    (X := fun _ x => x) fun _ => aemeasurable_id).precomp hf
  have h := (ProbabilityTheory.iIndepFun_iff_map_fun_eq_pi_map
    (fun i => (measurable_pi_apply (f i)).aemeasurable)).1 hi
  refine h.trans (congrArg Measure.pi (funext fun i => ?_))
  exact (measurePreserving_eval (fun _ : σ => ProbabilityTheory.gaussianReal 0 1) _).map_eq

/-- The exponent rows of the operator test, §41.2 [inw:35.2]: `3σ ≤ U^{−2}` and `au ≤ 4U²` for large
`u`, with `U = e^{10L}` and `σ = e^{−J₀}`. -/
private lemma border_rows (a : ℝ) : ∃ u₀ : ℝ, 1 ≤ u₀ ∧ ∀ u : ℝ, u₀ ≤ u →
    3 * varDev u ≤ precU u ^ (-2 : ℝ) ∧ a * u ≤ 4 * precU u ^ 2 := by
  have hL : Filter.Tendsto listCost Filter.atTop Filter.atTop :=
    tendsto_rpow_atTop (by unfold fineExp; norm_num)
  have hlim := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1 / (2 * fineExp)) 20
    (by norm_num)).comp hL
  have ha : 0 < 1 / (|a| + 1) := by positivity
  obtain ⟨u₁, hu₁⟩ := Filter.eventually_atTop.1 (hlim.eventually (gt_mem_nhds ha))
  obtain ⟨u₂, hu₂⟩ := Filter.eventually_atTop.1 (hL.eventually_ge_atTop 5)
  refine ⟨max (max u₁ u₂) 1, le_max_right _ _, fun u hu => ?_⟩
  simp only [max_le_iff] at hu
  obtain ⟨⟨v1, v2⟩, v3⟩ := hu
  have hu0 : 0 < u := by linarith
  have h5 := hu₂ u v2
  constructor
  · have e1 : varCost u = listCost u ^ 3 := by
      unfold varCost listCost
      rw [← Real.rpow_natCast, ← Real.rpow_mul hu0.le]
      congr 1
      push_cast
      ring
    have e2 : precU u ^ (-2 : ℝ) = Real.exp (-(20 * listCost u)) := by
      unfold precU
      rw [← Real.exp_mul]
      congr 1
      ring
    have e3 : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
    unfold varDev
    rw [e1, e2]
    calc 3 * Real.exp (-listCost u ^ 3) ≤ Real.exp 2 * Real.exp (-listCost u ^ 3) :=
          mul_le_mul_of_nonneg_right e3 (Real.exp_pos _).le
      _ = Real.exp (2 + -listCost u ^ 3) := (Real.exp_add _ _).symm
      _ ≤ _ := Real.exp_le_exp.2 (by
          nlinarith [mul_nonneg (show 0 ≤ listCost u - 5 by linarith)
            (show 0 ≤ listCost u by linarith), sq_nonneg (listCost u)])
  · have e1 : listCost u ^ (1 / (2 * fineExp)) = u := by
      unfold listCost
      rw [← Real.rpow_mul hu0.le, mul_one_div_cancel (by unfold fineExp; norm_num), Real.rpow_one]
    have e2 : precU u ^ 2 = Real.exp (20 * listCost u) := by
      unfold precU
      rw [← Real.exp_natCast_mul]
      congr 1
      push_cast
      ring
    have h1 := hu₁ u v1
    rw [Function.comp_apply, e1, neg_mul, Real.exp_neg, ← div_eq_mul_inv,
      div_lt_div_iff₀ (Real.exp_pos _) (by positivity), one_mul, ← e2] at h1
    have h2 : a * u ≤ |a| * u := mul_le_mul_of_nonneg_right (le_abs_self a) hu0.le
    nlinarith [sq_nonneg (precU u)]

/-- One test: the operator test at a late node fails on the square of a site with probability at
most `2e^{−4U²}`, §41.2 [inw:35.2]. -/
private lemma border_one (Q : AsmPath l kt n Ωs) (B : ℝ) (H : HostPar) {r : ℕ} (hu : 0 < H.u)
    (hh : 0 < H.h) (hn : Q.n₀ < Q.nd (r + 1)) (hn' : Q.nd (r + 1) ≤ n)
    (h0 : gridTime Q.g Q.n₀ = -(2 * Real.log H.h)) {y₀ : ℝ} {p : ENNReal}
    (hl : 32 * sqNum B H.u H.h (Q.τ r) + 1 ≤ l)
    (hp : stdGauss (Sq (32 * sqNum B H.u H.h (Q.τ r) + 1))
      {X | ¬ ExtTest (lateM H.u H.h (Q.τ r)) H.d y₀ (32 * sqNum B H.u H.h (Q.τ r) + 1)
        (sqCtr (sqNum B H.u H.h (Q.τ r))) X} ≤ p) (c : Site l) :
    gridMeasure Q.P {ω | ¬ ExtTest (lateM H.u H.h (Q.τ r)) H.d y₀
      (32 * sqNum B H.u H.h (Q.τ r) + 1) (sqCtr (sqNum B H.u H.h (Q.τ r)))
        (sqField Q B H r ω c)} ≤ p := by
  obtain ⟨h1, h2⟩ := stdNative_law (l := l) (Ωs := Ωs) Q.P Q.g hu hh hn hn' h0
  have h3 := h2.mono (gridPast_le _) le_rfl
  have hc : Measurable fun (X : Site l → ℝ) (v : Sq (32 * sqNum B H.u H.h (Q.τ r) + 1)) =>
      X (sqPt c (32 * sqNum B H.u H.h (Q.τ r) + 1) v) := by fun_prop
  have h4 : (gridMeasure Q.P).map (fun ω => sqField Q B H r ω c) =
      stdGauss (Sq (32 * sqNum B H.u H.h (Q.τ r) + 1)) := by
    rw [← border_gauss (sqPt_inj hl c).1, ← h1, Measure.map_map hc h3]
    exact congrArg (fun f => (gridMeasure Q.P).map f) (funext fun ω => rfl)
  have hS : MeasurableSet {X | ¬ ExtTest (lateM H.u H.h (Q.τ r)) H.d y₀
      (32 * sqNum B H.u H.h (Q.τ r) + 1) (sqCtr (sqNum B H.u H.h (Q.τ r))) X} :=
    (border_closed _ _ _ _ _).measurableSet.compl
  rw [← h4, Measure.map_apply ((border_field Q B H hn.le c).mono (gridPast_le _) le_rfl) hS] at hp
  exact hp


/-- The operator test is known at the late node, §41.2 [inw:35.2]. -/
theorem extTests_meas (Q : AsmPath l kt n Ωs) (B : ℝ) (H : HostPar) {r : ℕ}
    (hn : Q.n₀ ≤ Q.nd (r + 1)) : MeasurableSet[gridPast (Q.nd (r + 1))] (extTests Q B H r) := by
  by_cases hf : H.h < Real.exp (-sizeCut H.u)
  · have e : extTests Q B H r = ⋂ c : Site l, (fun ω => sqField Q B H r ω c) ⁻¹'
        {X | ExtTest (lateM H.u H.h (Q.τ r)) H.d (3 * varDev H.u)
          (32 * sqNum B H.u H.h (Q.τ r) + 1) (sqCtr (sqNum B H.u H.h (Q.τ r))) X} := by
      ext ω
      simp only [extTests, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage, hf, true_imp_iff]
    rw [e]
    exact MeasurableSet.iInter fun c =>
      border_field Q B H hn c (border_closed _ _ _ _ _).measurableSet
  · have e : extTests Q B H r = Set.univ :=
      Set.eq_univ_of_forall fun ω h => absurd h hf
    rw [e]
    exact MeasurableSet.univ

/-- **The operator tests of all late levels and all sites fail rarely**, §41.2 [inw:35.2]: with
probability at most `e^{−AT}` for every `A`, by the union over the sites. The lattice power `B` of
the squares is at least the constant `B₁` of the form bound. -/
theorem extTests_fail : ∃ B₁ : ℝ, ∀ B : ℝ, B₁ ≤ B → ∀ (κ A : ℝ) {J cs : ℝ}, 1 ≤ J → 0 < cs →
    (11 + 2 * J) * cs ≤ 1 / 2 → ∃ u₀ : ℝ, 2 ≤ u₀ ∧
    ∀ (K : StageConst) (H : HostPar) (l kt n : ℕ) [NeZero l] [NeZero kt] (Ωs : Fin (n + 1) → Type)
    [∀ k, MeasurableSpace (Ωs k)] (Q : AsmPath l kt n Ωs) (𝒞 : SiteFam) (A₀ a ε N0 AF D : ℝ),
    u₀ ≤ H.u → HostParams cs J (1 / 2) H.u H.T H.M H.d l → Q.Ok K H A₀ κ 𝒞 a ε N0 AF D →
      gridMeasure Q.P {ω | ∀ r, numOrd < r → r ≤ lastLevel → ω ∈ extTests Q B H r}ᶜ ≤
        ENNReal.ofReal (Real.exp (-(A * H.T))) := by
  obtain ⟨B₁, HB⟩ := extTest_prob
  refine ⟨max B₁ 1, fun B hB κ A J cs hJ hcs hJc => ?_⟩
  have hB1 : B₁ ≤ B := (le_max_left _ _).trans hB
  have hB0 : 0 < B := one_pos.trans_le ((le_max_right _ _).trans hB)
  obtain ⟨U₀, HU⟩ := HB B hB1 1
  obtain ⟨u₁, h1, H₁⟩ := chart_par B 1 U₀ hB0.le
  obtain ⟨u₂, -, H₂⟩ := square_size hB0
  obtain ⟨u₃, -, H₃⟩ := late_after
  obtain ⟨u₄, -, H₄⟩ := border_rows (|A| + 2)
  have hJcs : J * cs ≤ 1 / 4 := by nlinarith
  have hcs1 : cs ≤ 1 := by nlinarith
  obtain ⟨u₅, H₅⟩ := volumeRows_eventually (c := cs) (J := J) (η := 1 / 2) hcs hJ
    (by linarith [Real.pi_gt_three]) (by norm_num) le_rfl
  refine ⟨max (max (max u₁ u₂) (max u₃ u₄)) (max u₅ 7),
    h1.trans ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))), ?_⟩
  intro K H l kt n _ _ Ωs _ Q 𝒞 A₀ a ε N0 AF D hu hH hQ
  simp only [max_le_iff] at hu
  obtain ⟨⟨⟨v1, v2⟩, v3, v4⟩, v5, v7⟩ := hu
  have hu0 : 0 < H.u := by linarith
  by_cases hf : H.h < Real.exp (-sizeCut H.u)
  swap
  · have e : {ω | ∀ r, numOrd < r → r ≤ lastLevel → ω ∈ extTests Q B H r}ᶜ = ∅ := by
      rw [Set.compl_empty_iff]
      exact Set.eq_univ_of_forall fun ω r _ _ h => absurd h hf
    rw [e, measure_empty]
    exact zero_le
  obtain ⟨m1, m2, m3, m4⟩ := AsmPath.mesh_of_ok hQ
  have hh1 : H.h ≤ 1 := hf.le.trans (Real.exp_le_one_iff.2 (neg_nonpos.2
    (Real.rpow_nonneg hu0.le _)))
  obtain ⟨w1, w2⟩ := H₄ H.u v4
  have hτ : ∀ r, numOrd < r → 1 ≤ Q.τ r := fun r hr => by
    have h2 := H₃ H.u v3 Q.τ hQ.times.2.2.1 r hr
    have h3 : 0 ≤ insertTime H.u := Real.rpow_nonneg hu0.le _
    linarith
  obtain ⟨Ng, x, hg⟩ := hQ.grid
  have h0 : gridTime Q.g Q.n₀ = -(2 * Real.log H.h) := by
    have h2 := hg.start.2
    unfold physTime at h2
    linarith
  have hnd : ∀ m ≤ lastLevel + 1, Q.n₀ < Q.nd m := by
    intro m
    induction m with
    | zero => exact fun _ => hQ.nodes.1
    | succ j ih => exact fun hj => (ih (by omega)).trans (hQ.nodes.2.1 j (by omega))
  have hnd' : ∀ j ≤ lastLevel + 1, Q.nd (lastLevel + 1 - j) ≤ n := by
    intro j
    induction j with
    | zero => exact fun _ => hQ.nodes.2.2.1.le
    | succ j ih =>
      intro hj
      have h2 := hQ.nodes.2.1 (lastLevel + 1 - (j + 1)) (by omega)
      rw [show lastLevel + 1 - (j + 1) + 1 = lastLevel + 1 - j by omega] at h2
      exact h2.le.trans (ih (by omega))
  -- one test
  have hone : ∀ r, numOrd < r → r ≤ lastLevel → ∀ c : Site l,
      gridMeasure Q.P {ω | ¬ ExtTest (lateM H.u H.h (Q.τ r)) H.d (3 * varDev H.u)
        (32 * sqNum B H.u H.h (Q.τ r) + 1) (sqCtr (sqNum B H.u H.h (Q.τ r)))
          (sqField Q B H r ω c)} ≤
        ENNReal.ofReal (2 * Real.exp (-(4 * precU H.u ^ 2))) := by
    intro r hr hr' c
    have hN : sqNum B H.u H.h (Q.τ r) = locN B H.u H.h (Q.τ r) := by
      unfold sqNum; exact ite_eq_left hf
    have hR : sqRad B H.u H.h (Q.τ r) = 16 * locN B H.u H.h (Q.τ r) + 2 := by
      unfold sqRad; exact ite_eq_left hf
    have hside : 32 * sqNum B H.u H.h (Q.τ r) + 1 ≤ l := by
      have h2 := (H₂ H.u H.h (Q.τ r) v2 m1 hh1 (hτ r hr)).1
      rw [hR] at h2
      rw [hN]
      have h3 : H.h * ((2 * (16 * locN B H.u H.h (Q.τ r) + 2) : ℕ) : ℝ) ≤ H.h * l := by
        push_cast at h2 ⊢
        linarith
      have h4 : 2 * (16 * locN B H.u H.h (Q.τ r) + 2) ≤ l := by
        exact_mod_cast le_of_mul_le_mul_left h3 m1
      omega
    have hnr := hnd' (lastLevel + 1 - (r + 1)) (by omega)
    rw [show lastLevel + 1 - (lastLevel + 1 - (r + 1)) = r + 1 by omega] at hnr
    refine border_one Q B H hu0 m1 (hnd (r + 1) (by omega)) hnr h0 hside ?_ c
    refine HU (precU H.u) (lateM H.u H.h (Q.τ r)) H.d (3 * varDev H.u)
      (sqNum B H.u H.h (Q.τ r)) _ (sketchRank 1 (precU H.u) (locN B H.u H.h (Q.τ r))) _ ?_ w1
    rw [hN]
    exact H₁ H.u H.h H.d (Q.τ r) v1 m1 hf.le m2 m3 (hτ r hr)
  -- the union
  have hsub : {ω | ∀ r, numOrd < r → r ≤ lastLevel → ω ∈ extTests Q B H r}ᶜ ⊆
      ⋃ r ∈ Finset.Ioc numOrd lastLevel, ⋃ c ∈ (Finset.univ : Finset (Site l)),
        {ω | ¬ ExtTest (lateM H.u H.h (Q.τ r)) H.d (3 * varDev H.u)
          (32 * sqNum B H.u H.h (Q.τ r) + 1) (sqCtr (sqNum B H.u H.h (Q.τ r)))
            (sqField Q B H r ω c)} := by
    intro ω hω
    simp only [extTests, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall] at hω
    obtain ⟨r, hr, hr', -, c, hc⟩ := hω
    exact Set.mem_iUnion₂.2 ⟨r, Finset.mem_Ioc.2 ⟨hr, hr'⟩,
      Set.mem_iUnion₂.2 ⟨c, Finset.mem_univ _, hc⟩⟩
  have hcard : (Finset.Ioc numOrd lastLevel).card = 500 := by
    rw [Nat.card_Ioc, lastLevel, Nat.add_sub_cancel_left, numLate]
  have hsite : (Finset.univ : Finset (Site l)).card = l ^ 2 := by
    rw [Finset.card_univ, Fintype.card_prod, ZMod.card, sq]
  have hl0 : (0 : ℝ) < l := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne l)
  have hvol : (l : ℝ) ^ 2 ≤ Real.exp (H.u / 2) := by
    have h2 := (H₅ H.u H.T H.M H.d l v5 hH).volume_le
    have h3 := mul_le_mul_of_nonneg_right hJc hu0.le
    rw [hH.time, ← mul_assoc] at h2
    rw [← Real.log_le_iff_le_exp (pow_pos hl0 2)]
    linarith only [h2, h3]
  refine (measure_mono hsub).trans ?_
  calc gridMeasure Q.P _
      ≤ ∑ r ∈ Finset.Ioc numOrd lastLevel, ∑ c ∈ (Finset.univ : Finset (Site l)),
          ENNReal.ofReal (2 * Real.exp (-(4 * precU H.u ^ 2))) :=
        (measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun r hr =>
          (measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun c _ =>
            hone r (Finset.mem_Ioc.1 hr).1 (Finset.mem_Ioc.1 hr).2 c))
    _ = ENNReal.ofReal (500 * (l : ℝ) ^ 2 * (2 * Real.exp (-(4 * precU H.u ^ 2)))) := by
        rw [Finset.sum_const, Finset.sum_const, hcard, hsite, smul_smul, nsmul_eq_mul,
          show 500 * (l : ℝ) ^ 2 = ((500 * l ^ 2 : ℕ) : ℝ) by push_cast; ring,
          ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    _ ≤ _ := ENNReal.ofReal_le_ofReal ?_
  have h7 : (1000 : ℝ) ≤ Real.exp H.u := by
    have h2 : (1000 : ℝ) ≤ Real.exp 1 ^ 7 :=
      le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le 7)
    refine h2.trans ?_
    rw [← Real.exp_natCast_mul]
    exact Real.exp_le_exp.2 (by push_cast; linarith)
  have hAT : A * H.T ≤ |A| * H.u := by
    have hT : 0 ≤ H.T := by rw [hH.time]; positivity
    have hTu : H.T ≤ H.u := by rw [hH.time]; exact mul_le_of_le_one_left hu0.le hcs1
    exact mul_le_mul (le_abs_self A) hTu hT (abs_nonneg A)
  calc 500 * (l : ℝ) ^ 2 * (2 * Real.exp (-(4 * precU H.u ^ 2)))
      = 1000 * ((l : ℝ) ^ 2 * Real.exp (-(4 * precU H.u ^ 2))) := by ring
    _ ≤ Real.exp H.u * (Real.exp (H.u / 2) * Real.exp (-(4 * precU H.u ^ 2))) :=
        mul_le_mul h7 (mul_le_mul_of_nonneg_right hvol (Real.exp_pos _).le) (by positivity)
          (Real.exp_pos _).le
    _ = Real.exp (H.u + (H.u / 2 + -(4 * precU H.u ^ 2))) := by
        rw [Real.exp_add, Real.exp_add]
    _ ≤ _ := Real.exp_le_exp.2 (by linarith)

/-- **The extension bounds at two points of a section**, §41.2 [inw:35.2]: if the anchor and the
point pass the operator test, then on the square of every varied label the rows of the extension sum
to at most `2`, for the pencil of the point and for the pencil of the anchor with the point change
`x_j`. -/
theorem pair_rows {Q : AsmPath l kt n Ωs} {B : ℝ} {H : HostPar} {r : ℕ}
    {S : Finset (TileIndex kt kt)} {ω₀ ω : GridSpace (Site l) n Ωs} {n' : ℕ}
    {f : Fin n' ↪ Fin (Q.Y.num S)} {x : Fin n' → ℝ} (h : SecPair Q B H r S ω₀ ω f x)
    (h₀ : ω₀ ∈ extTests Q B H r) (h₁ : ω ∈ extTests Q B H r) (hf : H.h < Real.exp (-sizeCut H.u))
    (j : Fin n') : let N := sqNum B H.u H.h (Q.τ r); let c := Q.Y.site S ω₀ (f j)
    (∀ v, ∑ e, |((chartPencil (lateM H.u H.h (Q.τ r)) H.d (32 * N + 1) (sqField Q B H r ω c))⁻¹ *
        bdry ℝ (32 * N + 1)) v e| ≤ 2) ∧
      ∀ v, ∑ e, |((chartPencil (lateM H.u H.h (Q.τ r)) H.d (32 * N + 1) (sqField Q B H r ω₀ c) -
        x j • pointProj ℝ (sqCtr N))⁻¹ * bdry ℝ (32 * N + 1)) v e| ≤ 2 := by
  intro N c
  constructor
  · have h1 := (h₁ hf c).2 0 (by
      rw [abs_zero]; exact mul_nonneg (by norm_num) (Real.exp_pos _).le)
    simpa only [zero_smul, add_zero] using h1
  · have h1 := (h₀ hf c).2 (-x j) (by rw [abs_neg]; exact h.shift j)
    simpa only [neg_smul, ← sub_eq_add_neg] using h1

end AndersonEdge
