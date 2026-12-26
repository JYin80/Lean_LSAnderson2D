module

public import AndersonEdge.Common.DirPrefix
public import AndersonEdge.Common.DirUnit
public import AndersonEdge.Common.Clock
public import AndersonEdge.Common.SpanMeas

/-!
# The lists on one interval

§25.4 [sub:common-path-4]: the retained span of all required lists from the start of an interval to
its end, and (25.4) [eq:G98].
-/

@[expose] public section

open Matrix MeasureTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Return Anderson2D.Stage

noncomputable section

namespace AndersonEdge

/-! ### Frames of coefficients -/

/-- `D_a` is nonnegative. -/
private theorem listLeg_nonneg {l : ℕ} [NeZero l] (d : RespData l) (x : Site l → ℂ) :
    0 ≤ Rq d x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- The bounds `SpanAt` weaken as `lo` decreases and `H` increases. -/
private theorem listLeg_mono {l q r : ℕ} [NeZero l] {d : RespData l}
    {S₀ : Matrix (Site l) (Fin q) ℝ} {D : Matrix (Fin q) (Fin r) ℝ} {lo lo' H H' : ℝ}
    (h : SpanAt d S₀ D lo H) (hlo : lo' ≤ lo) (hH : H ≤ H') : SpanAt d S₀ D lo' H' := fun v =>
  ⟨(mul_le_mul_of_nonneg_right hlo (Finset.sum_nonneg fun _ _ => sq_nonneg _)).trans (h v).1,
    (h v).2.trans (mul_le_mul_of_nonneg_right hH (listLeg_nonneg _ _))⟩

/-- `D_a` and `B_a` of `a = Mv` are homogeneous of degree two in `v`. -/
private theorem listLeg_smul {l r : ℕ} [NeZero l] (d : RespData l) (M : Matrix (Site l) (Fin r) ℝ)
    (c : ℝ) (v : Fin r → ℝ) : Rq d (colVec M (c • v)) = c ^ 2 * Rq d (colVec M v) ∧
      Real.sqrt (Fq d (colVec M (c • v))) = c ^ 2 * Real.sqrt (Fq d (colVec M v)) := by
  have h : colVec M (c • v) = (c : ℂ) • colVec M v := funext fun a => by
    simp [colVec, mulVec_smul]
  constructor
  · unfold Rq l2sq
    rw [h, mulVec_smul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Pi.smul_apply, norm_smul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  · have h1 : Fq d (colVec M (c • v)) = (c ^ 2) ^ 2 * Fq d (colVec M v) := by
      unfold Fq fourthC
      rw [h, mulVec_smul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Pi.smul_apply, norm_smul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
        (show Even 4 by decide).pow_abs, mul_div_assoc, ← pow_mul]
    rw [h1, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (sq_nonneg _)]

/-- `D_a` and `B_a` of `a = S₀Dv` are continuous in the pair `(D, v)`. -/
private theorem listLeg_cont {l q r : ℕ} [NeZero l] (d : RespData l)
    (S₀ : Matrix (Site l) (Fin q) ℝ) :
    (Continuous fun z : (Fin q → Fin r → ℝ) × (Fin r → ℝ) =>
      Rq d (colVec (S₀ * Matrix.of z.1) z.2)) ∧
      Continuous fun z : (Fin q → Fin r → ℝ) × (Fin r → ℝ) =>
        Real.sqrt (Fq d (colVec (S₀ * Matrix.of z.1) z.2)) := by
  have hof : Continuous fun z : (Fin q → Fin r → ℝ) × (Fin r → ℝ) => Matrix.of z.1 :=
    continuous_fst
  have hw : Continuous fun z : (Fin q → Fin r → ℝ) × (Fin r → ℝ) =>
      colVec (S₀ * Matrix.of z.1) z.2 :=
    continuous_pi fun x => Complex.continuous_ofReal.comp ((continuous_apply x).comp
      ((continuous_const.matrix_mul hof).matrix_mulVec continuous_snd))
  have h : ∀ a, Continuous fun z : (Fin q → Fin r → ℝ) × (Fin r → ℝ) =>
      ‖((Rmat d * d.G) *ᵥ colVec (S₀ * Matrix.of z.1) z.2) a‖ := fun a =>
    ((continuous_apply a).comp (continuous_const.matrix_mulVec hw)).norm
  constructor
  · unfold Rq l2sq
    exact continuous_finsetSum _ fun a _ => (h a).pow 2
  · unfold Fq fourthC
    exact (continuous_finsetSum _ fun a _ => ((h a).pow 4).div_const _).sqrt

/-- The unit sphere of the coefficients is compact. -/
private theorem listLeg_sphere (r : ℕ) : IsCompact {v : Fin r → ℝ | ∑ j, v j ^ 2 = 1} := by
  have hbox : IsCompact (Set.univ.pi fun _ : Fin r => Set.Icc (-1 : ℝ) 1) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  refine hbox.of_isClosed_subset (isClosed_eq (continuous_finsetSum _ fun j _ =>
    (continuous_apply j).pow 2) continuous_const) fun v hv j _ => ?_
  have h2 : v j ^ 2 ≤ 1 := by
    rw [← show ∑ j, v j ^ 2 = 1 from hv]
    exact Finset.single_le_sum (f := fun k => v k ^ 2) (fun k _ => sq_nonneg _) (Finset.mem_univ j)
  exact abs_le.1 ((sq_le_one_iff_abs_le_one _).1 h2)

/-- Two strict inequalities between continuous functions hold near a point. -/
private theorem listLeg_open {X : Type*} [TopologicalSpace X] {R F : X → ℝ} (hR : Continuous R)
    (hF : Continuous F) {c K : ℝ} {x : X} (h1 : c < R x) (h2 : F x < K * R x) :
    ∀ᶠ z in nhds x, c < R z ∧ F z < K * R z :=
  Filter.Eventually.and ((isOpen_lt continuous_const hR).mem_nhds h1)
    ((isOpen_lt hF (continuous_const.mul hR)).mem_nhds h2)

/-- The bounds `SpanAt` with strict losses hold for all matrices near `D`. -/
private theorem listLeg_near {l q r : ℕ} [NeZero l] {d : RespData l}
    {S₀ : Matrix (Site l) (Fin q) ℝ} {D : Fin q → Fin r → ℝ} {ε lo H : ℝ} (hε : 0 < ε)
    (hlo : 0 < lo) (hH : 0 < H) (h : SpanAt d S₀ (Matrix.of D) lo H) :
    ∀ᶠ D' in nhds D, SpanAt d S₀ (Matrix.of D') ((1 - ε) * lo) ((1 + ε) * H) := by
  obtain ⟨hcR, hcF⟩ := listLeg_cont (r := r) d S₀
  have h0 : ∀ v ∈ {v : Fin r → ℝ | ∑ j, v j ^ 2 = 1},
      ∀ᶠ z : (Fin q → Fin r → ℝ) × (Fin r → ℝ) in nhds (D, v),
        (1 - ε) * lo < Rq d (colVec (S₀ * Matrix.of z.1) z.2) ∧
          Real.sqrt (Fq d (colVec (S₀ * Matrix.of z.1) z.2)) <
            (1 + ε) * H * Rq d (colVec (S₀ * Matrix.of z.1) z.2) := by
    intro v hv
    obtain ⟨h2, h3⟩ := h v
    rw [show ∑ j, v j ^ 2 = 1 from hv, mul_one] at h2
    have h4 := hlo.trans_le h2
    have h5 := mul_pos (mul_pos hε hH) h4
    have h6 := mul_pos hε hlo
    have h7 : (1 - ε) * lo < Rq d (colVec (S₀ * Matrix.of D) v) := by linarith
    have h8 : Real.sqrt (Fq d (colVec (S₀ * Matrix.of D) v)) <
        (1 + ε) * H * Rq d (colVec (S₀ * Matrix.of D) v) := by linarith
    exact listLeg_open (x := (D, v)) hcR hcF h7 h8
  have h1 : ∀ᶠ D' in nhds D, ∀ v ∈ {v : Fin r → ℝ | ∑ j, v j ^ 2 = 1},
      (1 - ε) * lo < Rq d (colVec (S₀ * Matrix.of D') v) ∧
        Real.sqrt (Fq d (colVec (S₀ * Matrix.of D') v)) <
          (1 + ε) * H * Rq d (colVec (S₀ * Matrix.of D') v) :=
    (listLeg_sphere r).eventually_forall_of_forall_eventually h0
  filter_upwards [h1] with D' hD' v
  obtain ⟨c, w, hw, hv, hc⟩ : ∃ (c : ℝ) (w : Fin r → ℝ), (c = 0 ∨ ∑ j, w j ^ 2 = 1) ∧ v = c • w ∧
      ∑ j, v j ^ 2 = c ^ 2 := by
    by_cases hz : ∑ j, v j ^ 2 = 0
    · refine ⟨0, 0, Or.inl rfl, ?_, by rw [hz]; norm_num⟩
      rw [zero_smul]
      funext i
      have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg (v i)).1 hz i
        (Finset.mem_univ i)
      exact pow_eq_zero_iff two_ne_zero |>.1 h2
    · have h0 : 0 < ∑ j, v j ^ 2 :=
        lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Ne.symm hz)
      have h2 := Real.sqrt_pos.2 h0
      refine ⟨Real.sqrt (∑ j, v j ^ 2), (Real.sqrt (∑ j, v j ^ 2))⁻¹ • v, Or.inr ?_, ?_,
        (Real.sq_sqrt h0.le).symm⟩
      · simp only [Pi.smul_apply, smul_eq_mul, mul_pow]
        rw [← Finset.mul_sum, inv_pow, Real.sq_sqrt h0.le, inv_mul_cancel₀ hz]
      · rw [smul_smul, mul_inv_cancel₀ h2.ne', one_smul]
  obtain ⟨e1, e2⟩ := listLeg_smul d (S₀ * Matrix.of D') c w
  rw [hc, hv, e1, e2]
  rcases hw with hw | hw
  · rw [hw]
    norm_num
  · obtain ⟨h2, h3⟩ := hD' w hw
    constructor
    · rw [mul_comm]
      exact mul_le_mul_of_nonneg_left h2.le (sq_nonneg c)
    · refine (mul_le_mul_of_nonneg_left h3.le (sq_nonneg c)).trans_eq ?_
      ring

/-- Countably many orthonormal frames suffice for the retained span of any data. -/
private theorem listLeg_dense (q : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ Ds : ℕ → Σ r : ℕ, Matrix (Fin q) (Fin r) ℝ, (∀ i, (Ds i).2ᵀ * (Ds i).2 = 1) ∧
      ∀ (l : ℕ) [NeZero l] (d : RespData l) (S₀ : Matrix (Site l) (Fin q) ℝ) (c₂ lo H : ℝ),
        0 < lo → 0 < H → SpanOK d S₀ c₂ lo H →
        ∃ i, c₂ * (q / Real.log (2 + q)) ≤ (Ds i).1 ∧
          SpanAt d S₀ (Ds i).2 ((1 - ε) * lo) ((1 + ε) * H) := by
  have : Nonempty (Σ r : ℕ, {D : Fin q → Fin r → ℝ // (Matrix.of D)ᵀ * Matrix.of D = 1}) :=
    ⟨⟨0, 0, by ext i; exact i.elim0⟩⟩
  obtain ⟨f, hf⟩ : ∃ f : ℕ → Σ r : ℕ, {D : Fin q → Fin r → ℝ // (Matrix.of D)ᵀ * Matrix.of D = 1},
      DenseRange f := ⟨_, TopologicalSpace.denseRange_denseSeq _⟩
  refine ⟨fun i => ⟨(f i).1, Matrix.of (f i).2.val⟩, fun i => (f i).2.property, ?_⟩
  rintro l _ d S₀ c₂ lo H hlo hH ⟨r, D, hr, hD, hsp⟩
  have h1 := listLeg_near (D := Matrix.of.symm D) hε hlo hH hsp
  obtain ⟨U, hU, hUo, hUD⟩ := eventually_nhds_iff.1 h1
  have h2 : IsOpen ((Sigma.mk r) '' ((Subtype.val : {D : Fin q → Fin r → ℝ //
      (Matrix.of D)ᵀ * Matrix.of D = 1} → Fin q → Fin r → ℝ) ⁻¹' U)) :=
    isOpenMap_sigmaMk (σ := fun r => {D : Fin q → Fin r → ℝ // (Matrix.of D)ᵀ * Matrix.of D = 1})
      _ (hUo.preimage continuous_subtypeVal)
  obtain ⟨i, D', hD', hi⟩ := hf.exists_mem_open h2 ⟨_, ⟨Matrix.of.symm D, hD⟩, hUD, rfl⟩
  have h3 : ∀ s : Σ r : ℕ, {D : Fin q → Fin r → ℝ // (Matrix.of D)ᵀ * Matrix.of D = 1},
      Sigma.mk r D' = s → c₂ * (q / Real.log (2 + q)) ≤ s.1 ∧
        SpanAt d S₀ (Matrix.of s.2.val) ((1 - ε) * lo) ((1 + ε) * H) := by
    rintro _ rfl
    exact ⟨hr, hU _ hD'⟩
  exact ⟨i, h3 _ hi⟩

/-- An orthonormal frame in dimension `q` has at most `q` vectors. -/
private theorem listLeg_le {q r : ℕ} {D : Matrix (Fin q) (Fin r) ℝ} (hD : Dᵀ * D = 1) : r ≤ q := by
  have h1 : (Dᵀ * D).rank = r := by rw [hD, Matrix.rank_one, Fintype.card_fin]
  exact h1 ▸ (Matrix.rank_mul_le_right _ _).trans (Matrix.rank_le_height _)

/-- The bounds `SpanAt` for one orthonormal frame `D` as the retained span of the full dimension for
the columns `S₀D`. -/
private theorem listLeg_full {l q r : ℕ} [NeZero l] {d : RespData l}
    {S₀ : Matrix (Site l) (Fin q) ℝ} {D : Matrix (Fin q) (Fin r) ℝ} {lo H : ℝ} :
    SpanAt d S₀ D lo H ↔ SpanOK d (S₀ * D) (Real.log (2 + r)) lo H := by
  have hlog : 0 < Real.log (2 + r) := Real.log_pos (by linarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)])
  have e : Real.log (2 + r) * (r / Real.log (2 + r)) = r := mul_div_cancel₀ _ hlog.ne'
  constructor
  · intro h
    refine ⟨r, 1, e.le, by simp, ?_⟩
    unfold SpanAt
    rw [Matrix.mul_one]
    exact h
  · rintro ⟨r', D', hr, hD, h⟩
    rw [e, Nat.cast_le] at hr
    obtain rfl : r = r' := le_antisymm hr (listLeg_le hD)
    intro v
    have h1 := h (D'ᵀ *ᵥ v)
    have hD' : D' * D'ᵀ = 1 := mul_eq_one_comm.1 hD
    have h2 : colVec (S₀ * D * D') (D'ᵀ *ᵥ v) = colVec (S₀ * D) v := by
      funext x
      simp only [colVec]
      rw [mulVec_mulVec, Matrix.mul_assoc (S₀ * D), hD', Matrix.mul_one]
    have h3 : ∑ j, (D'ᵀ *ᵥ v) j ^ 2 = ∑ j, v j ^ 2 := by
      have h4 : (D'ᵀ *ᵥ v) ⬝ᵥ (D'ᵀ *ᵥ v) = v ⬝ᵥ v := by
        rw [dotProduct_mulVec, vecMul_transpose, mulVec_mulVec, hD', one_mulVec]
      simpa only [dotProduct, ← sq] using h4
    rwa [h2, h3] at h1

/-! ### Conditional probabilities -/

/-- A chain of `N` steps for each of countably many choices `m` that are known at the start: if each
step fails with conditional probability at most `r`, then with conditional probability at most `Nr`
some choice that holds at the start fails for every admissible choice at the end. -/
private theorem listLeg_chain {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {F : ℕ → MeasurableSpace Ω} {N : ℕ} {Good Bad : Set Ω} {A : ℕ → Set Ω} {St : ℕ → ℕ → Set Ω}
    {r : ℝ} (hF : ∀ j, j ≤ N → F 0 ≤ F j) (hF0 : F 0 ≤ mΩ)
    (hA : ∀ m, MeasurableSet[F 0] (A m)) (h0 : ∀ m, Good ∩ A m ⊆ St m 0)
    (hs : ∀ m, ∀ j < N, JointFailureBound μ (F j) (St m j ∩ Good ∩ (St m (j + 1))ᶜ) r)
    (hB : Bad ⊆ Good) (hBA : Bad ⊆ ⋃ m, A m) (hend : ∀ m, Bad ∩ A m ⊆ (St m N)ᶜ) :
    JointFailureBound μ (F 0) Bad (N * r) := by
  intro E hE
  have hdis : ∀ m, MeasurableSet[F 0] (disjointed A m) := fun m => MeasurableSet.disjointed hA m
  have hsub : E ∩ Bad ⊆ ⋃ m, ⋃ j ∈ Finset.range N,
      (E ∩ disjointed A m) ∩ (St m j ∩ Good ∩ (St m (j + 1))ᶜ) := by
    rintro ω ⟨hωE, hωB⟩
    have h1 := hBA hωB
    rw [← iUnion_disjointed] at h1
    obtain ⟨m, hm⟩ := Set.mem_iUnion.1 h1
    have hmA := disjointed_subset A m hm
    have hj : ∃ j < N, ω ∈ St m j ∧ ω ∉ St m (j + 1) := by
      by_contra hcon
      push Not at hcon
      have h2 : ∀ j, j ≤ N → ω ∈ St m j := by
        intro j
        induction j with
        | zero => exact fun _ => h0 m ⟨hB hωB, hmA⟩
        | succ j ih => exact fun h => hcon j h (ih (Nat.le_of_succ_le h))
      exact hend m ⟨hωB, hmA⟩ (h2 N le_rfl)
    obtain ⟨j, hjN, h2, h3⟩ := hj
    exact Set.mem_iUnion.2 ⟨m, Set.mem_iUnion₂.2
      ⟨j, Finset.mem_range.2 hjN, ⟨hωE, hm⟩, ⟨h2, hB hωB⟩, h3⟩⟩
  have h1 : ∀ m, μ (⋃ j ∈ Finset.range N,
      (E ∩ disjointed A m) ∩ (St m j ∩ Good ∩ (St m (j + 1))ᶜ)) ≤
        ENNReal.ofReal (N * r) * μ (E ∩ disjointed A m) := by
    intro m
    refine (measure_biUnion_finset_le _ _).trans ((Finset.sum_le_sum fun j hj =>
      hs m j (Finset.mem_range.1 hj) _ (hF j (Finset.mem_range.1 hj).le _
        (MeasurableSet.inter hE (hdis m)))).trans_eq ?_)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc,
      ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  refine (measure_mono hsub).trans ((measure_iUnion_le _).trans ((tsum_le_tsum h1).trans ?_))
  rw [ENNReal.tsum_mul_left, ← measure_iUnion]
  · exact mul_le_mul_right (measure_mono (Set.iUnion_subset fun m => Set.inter_subset_left)) _
  · exact fun i j hij => (disjoint_disjointed A hij).mono Set.inter_subset_right
      Set.inter_subset_right
  · exact fun m => hF0 _ (MeasurableSet.inter hE (hdis m))

/-- The union of finitely many conditional failure events. -/
private theorem listLeg_union {Ω : Type*} {F mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {ι : Type} [Fintype ι] {B : ι → Set Ω} {r : ℝ}
    (h : ∀ i, JointFailureBound μ F (B i) r) :
    JointFailureBound μ F (⋃ i, B i) (Fintype.card ι * r) := by
  intro E hE
  rw [Set.inter_iUnion]
  refine (measure_iUnion_fintype_le _ _).trans ((Finset.sum_le_sum fun i _ => h i E hE).trans_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
    ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]

/-- A conditional failure bound passes to a smaller event and to a larger bound. -/
private theorem listLeg_weak {Ω : Type*} {F mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {B B' : Set Ω} {r r' : ℝ} (h : JointFailureBound μ F B r)
    (hB : B' ⊆ B) (hr : r ≤ r') : JointFailureBound μ F B' r' := fun E hE =>
  (measure_mono (Set.inter_subset_inter_right E hB)).trans ((h E hE).trans
    (mul_le_mul_left (ENNReal.ofReal_le_ofReal hr) _))

/-! ### Sizes -/

/-- The thresholds on `u`: a bound of `log u`, and `T(1 + log u)` times any constant is at most
`u/(1 + log u)^C`, since `T = 32u^{9/10}`. -/
private theorem listLeg_thresh (A K C : ℝ) (hC : 0 < C) : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧
    ∀ u : ℝ, 1 / ε ≤ u → 1 ≤ u ∧ 1 ≤ Real.log u ∧ A ≤ Real.log u ∧
      K * (1 + Real.log u) * upT u ≤ u / (1 + Real.log u) ^ C := by
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = 0.05 / (C + 1) := ⟨_, rfl⟩
  have hr0 : 0 < r := hr ▸ div_pos (by norm_num) (by linarith)
  have h1 : Filter.Tendsto (fun x : ℝ => Real.log x / x ^ r) Filter.atTop (nhds 0) :=
    (isLittleO_log_rpow_atTop hr0).tendsto_div_nhds_zero
  have h2 := tendsto_rpow_atTop hr0
  have h3 := tendsto_rpow_atTop (show (0 : ℝ) < 0.05 by norm_num)
  obtain ⟨u₁, hu₁⟩ := Filter.eventually_atTop.1
    ((h1.eventually_lt_const (show (0 : ℝ) < 1 / 2 by norm_num)).and
    ((h2.eventually_ge_atTop 2).and ((h3.eventually_ge_atTop (32 * |K|)).and
      ((Real.tendsto_log_atTop.eventually_ge_atTop A).and (Filter.eventually_ge_atTop (3 : ℝ))))))
  have hm : 0 < max u₁ 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  refine ⟨(max u₁ 1)⁻¹, inv_pos.2 hm, inv_le_one_of_one_le₀ (le_max_right _ _), fun u hu => ?_⟩
  rw [one_div, inv_inv] at hu
  obtain ⟨e1, e2, e3, e4, e5⟩ := hu₁ u ((le_max_left _ _).trans hu)
  have hu0 : 0 < u := by linarith
  have hlog : 1 ≤ Real.log u := by
    rw [Real.le_log_iff_exp_le hu0]
    linarith [Real.exp_one_lt_d9]
  refine ⟨by linarith, hlog, e4, ?_⟩
  have hL0 : 0 < 1 + Real.log u := by linarith
  have hL : 1 + Real.log u ≤ u ^ r := by
    rw [div_lt_iff₀ (Real.rpow_pos_of_pos hu0 _)] at e1
    linarith
  have h4 : (1 + Real.log u) * (1 + Real.log u) ^ C ≤ u ^ (0.05 : ℝ) := by
    have e : (1 + Real.log u) * (1 + Real.log u) ^ C = (1 + Real.log u) ^ (C + 1) := by
      rw [Real.rpow_add_one hL0.ne', mul_comm]
    rw [e]
    refine (Real.rpow_le_rpow hL0.le hL (by linarith)).trans_eq ?_
    rw [← Real.rpow_mul hu0.le, hr, div_mul_cancel₀ _ (by linarith : C + 1 ≠ 0)]
  rw [le_div_iff₀ (Real.rpow_pos_of_pos hL0 _)]
  have h5 : u ^ (0.05 : ℝ) * u ^ (0.05 : ℝ) * u ^ (0.9 : ℝ) = u := by
    rw [← Real.rpow_add hu0, ← Real.rpow_add hu0]
    norm_num
  have h6 : 0 ≤ u ^ (0.9 : ℝ) := Real.rpow_nonneg hu0.le _
  have h7 : 0 ≤ (1 + Real.log u) * (1 + Real.log u) ^ C :=
    mul_nonneg hL0.le (Real.rpow_nonneg hL0.le _)
  calc K * (1 + Real.log u) * upT u * (1 + Real.log u) ^ C
      = 32 * K * ((1 + Real.log u) * (1 + Real.log u) ^ C) * u ^ (0.9 : ℝ) := by
        rw [upT]
        ring
    _ ≤ 32 * |K| * ((1 + Real.log u) * (1 + Real.log u) ^ C) * u ^ (0.9 : ℝ) := by
        gcongr
        exact le_abs_self K
    _ ≤ u ^ (0.05 : ℝ) * u ^ (0.05 : ℝ) * u ^ (0.9 : ℝ) := by
        gcongr
    _ = u := h5

/-- The node times do not decrease. -/
private theorem listLeg_time {n : ℕ} (g : GridNodes n) (h : ℝ) : Monotone (physTime g h) :=
  fun _ _ hab => add_le_add_left
    (g.strictMono.monotone (Fin.mk_le_mk.2 (min_le_min_right n hab))) _

/-- The union bound: at most `e^{C_U T log u}` lists, each with a failure `e^{−u/(1 + log u)^C}`
in each of at most `T` units, cost `e^{−aT}`. -/
private theorem listLeg_rate {CU a C u c N : ℝ} (hN0 : 0 ≤ N)
    (hc : c ≤ Real.exp (CU * upT u * Real.log u)) (hN : N ≤ upT u) (hlog : 1 ≤ Real.log u)
    (h : (|CU| + 1 + |a|) * (1 + Real.log u) * upT u ≤ u / (1 + Real.log u) ^ C) :
    c * (N * Real.exp (-(u / (1 + Real.log u) ^ C))) ≤ Real.exp (-(a * upT u)) := by
  have hT : 0 ≤ upT u := hN0.trans hN
  have h1 : N ≤ Real.exp (upT u) := hN.trans (by linarith [Real.add_one_le_exp (upT u)])
  calc c * (N * Real.exp (-(u / (1 + Real.log u) ^ C)))
      ≤ Real.exp (CU * upT u * Real.log u) *
          (Real.exp (upT u) * Real.exp (-(u / (1 + Real.log u) ^ C))) := by gcongr
    _ = Real.exp (CU * upT u * Real.log u + (upT u + -(u / (1 + Real.log u) ^ C))) := by
        rw [Real.exp_add, Real.exp_add]
    _ ≤ Real.exp (-(a * upT u)) := by
        refine Real.exp_le_exp.2 ?_
        have hTL : 0 ≤ upT u * Real.log u := mul_nonneg hT (by linarith)
        have h2 := mul_le_mul_of_nonneg_right (le_abs_self CU) hTL
        have h3 := mul_le_mul_of_nonneg_right (le_abs_self a) hT
        have h4 := mul_nonneg (abs_nonneg CU) hT
        have h5 := mul_nonneg (abs_nonneg a) hTL
        linarith

/-! ### The lists on an interval -/

/-- The units for one list, §25.4 [sub:common-path-4]: the failure of the retained span at the end
of `N` units, from the statement on one unit. -/
private theorem listLeg_one (p : GoodPar) (hp : 0 ∈ p.low) (hq : 0 ≤ p.q ∧ p.q < 1) (hk : 5 ≤ p.k)
    (κ C₁ α : ℝ) (hC₁ : 0 < C₁) (hα : 0 < α ∧ α ≤ 1 / 100) :
    ∃ C Ag ε H₀ : ℝ, 0 < C ∧ 0 < ε ∧ 1 ≤ H₀ ∧
    ∀ (l n q : ℕ) [NeZero l] (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (u h E T e b lo c₂ H : ℝ)
      (m₀ : ℂ) (g : GridNodes n) (n₀ k₀ k₁ N : ℕ)
      (H0 : GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℂ)
      (S₀ : Matrix (Site l) (Fin q) ℝ) (kt : ℕ → ℕ),
      NatScale ε l u h E T → g.MeshCond ((l : ℝ) ^ 2) Ag → n₀ ≤ k₀ → k₁ ≤ n →
      physTime g h k₁ ≤ T → 0 ≤ physTime g h k₀ → 1 ≤ N → kt 0 = k₀ → kt N = k₁ →
      (∀ i ≤ N, physTime g h (kt i) = physTime g h k₀ + i) → StartOp κ k₀ H0 →
      ProbList u S₀ → b ≤ T → 0 < lo → Real.exp (-(T / 2)) ≤ lo → 1 ≤ Real.log u →
      H₀ ≤ H → H ≤ (1 + Real.log u) ^ C₁ →
      JointFailureBound (gridMeasure P) (gridPast k₀)
        {ω | GoodOn p m₀ e b g u E n₀ (H0 ω) k₀ k₁ ω ∧
          SpanOK (nodeSt g u E n₀ (H0 ω) k₀ ω) S₀ c₂ lo (H / 2) ∧
          ¬ SpanOK (nodeSt g u E n₀ (H0 ω) k₁ ω) S₀ c₂ ((1 - α) ^ (2 * N) * lo) (0.41 * H)}
        (N * Real.exp (-(u / (1 + Real.log u) ^ C))) := by
  obtain ⟨C, Ag, ε, H₀, hC, hε, hH₀, hunit⟩ :=
    span_unit p hp hq hk κ (C₁ + 1) α (by linarith) hα
  refine ⟨C, Ag, ε, H₀, hC, hε, hH₀, ?_⟩
  intro l n q _ Ωs _ P _ u h E T e b lo c₂ H m₀ g n₀ k₀ k₁ N H0 S₀ kt hN hmesh hn hk1n hT hk0 hN1
    hkt0 hktN htime hstart hlist hbT hlo hloT hlog hHH hHL
  obtain ⟨Ds, hDs, hdense⟩ := listLeg_dense q hα.1
  have hu0 : 0 < u := by linarith [hN.base.size]
  have hH0 : 0 < H := by linarith
  have hα1 : 0 < 1 - α := by linarith [hα.2]
  have hα1' : 1 - α ≤ 1 := by linarith [hα.1]
  -- the nodes of the units
  have hstep : ∀ i < N, kt i < kt (i + 1) := by
    intro i hi
    by_contra hcon
    have h1 := listLeg_time g h (not_lt.1 hcon)
    rw [htime i hi.le, htime (i + 1) hi] at h1
    push_cast at h1
    linarith
  have hmono : ∀ j ≤ N, ∀ i ≤ j, kt i ≤ kt j := by
    intro j
    induction j with
    | zero => exact fun _ i hi => by rw [Nat.le_zero.1 hi]
    | succ j ih =>
      intro hj i hi
      rcases Nat.lt_or_ge i (j + 1) with h1 | h1
      · exact (ih (Nat.le_of_succ_le hj) i (Nat.le_of_lt_succ h1)).trans (hstep j hj).le
      · rw [le_antisymm hi h1]
  have hk0i : ∀ i ≤ N, k₀ ≤ kt i := fun i hi => hkt0 ▸ hmono i hi 0 (Nat.zero_le _)
  have hik1 : ∀ i ≤ N, kt i ≤ k₁ := fun i hi => hktN ▸ hmono N le_rfl i hi
  have hNT : (N : ℝ) ≤ T := by
    have h1 := htime N le_rfl
    rw [hktN] at h1
    linarith
  -- the constants at the nodes
  obtain ⟨H', hH'⟩ : ∃ H' : ℝ, H' = (1 + α) * H := ⟨_, rfl⟩
  have hHH' : H ≤ H' := by
    rw [hH']
    exact le_mul_of_one_le_left hH0.le (by linarith [hα.1])
  have hH'1 : H' ≤ 1.01 * H := by
    rw [hH']
    exact mul_le_mul_of_nonneg_right (by linarith [hα.2]) hH0.le
  have hH'L : H' ≤ (1 + Real.log u) ^ (C₁ + 1) := by
    rw [Real.rpow_add_one (by linarith)]
    have h1 := mul_le_mul_of_nonneg_left (show (1.01 : ℝ) ≤ 1 + Real.log u by linarith)
      (Real.rpow_nonneg (by linarith : 0 ≤ 1 + Real.log u) C₁)
    linarith
  obtain ⟨lj, hlj⟩ : ∃ lj : ℕ → ℝ, ∀ j, lj j = (1 - α) ^ (j + 1) * lo := ⟨_, fun _ => rfl⟩
  have hlj0 : ∀ j, 0 < lj j := fun j => by
    rw [hlj]
    exact mul_pos (pow_pos hα1 _) hlo
  have hljT : ∀ j < N, Real.exp (-T) ≤ lj j := by
    intro j hj
    have h1 : Real.exp (-(1 / 10 * (N / 2))) ≤ (1 - α) ^ N :=
      span_loss hα (by linarith [hα.2]) (by linarith)
    have h2 : (1 - α) ^ N ≤ (1 - α) ^ (j + 1) := pow_le_pow_of_le_one hα1.le hα1' hj
    have h3 : Real.exp (-(T / 2)) ≤ (1 - α) ^ (j + 1) :=
      (Real.exp_le_exp.2 (by linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)])).trans (h1.trans h2)
    rw [hlj]
    calc Real.exp (-T) = Real.exp (-(T / 2)) * Real.exp (-(T / 2)) := by
          rw [← Real.exp_add]
          congr 1
          ring
      _ ≤ _ := mul_le_mul h3 hloT (Real.exp_pos _).le (pow_nonneg hα1.le _)
  have hljs : ∀ j, lj (j + 1) = (1 - α) * lj j := fun j => by
    rw [hlj, hlj]
    ring
  -- the events
  obtain ⟨st, hst⟩ : ∃ st : ℕ → GridSpace (Site l) n Ωs → RespData l,
      ∀ j ω, st j ω = nodeSt g u E n₀ (H0 ω) (kt j) ω := ⟨_, fun _ _ => rfl⟩
  obtain ⟨Good, hGood⟩ : ∃ Good : Set (GridSpace (Site l) n Ωs),
      Good = {ω | GoodOn p m₀ e b g u E n₀ (H0 ω) k₀ k₁ ω} := ⟨_, rfl⟩
  obtain ⟨Hj, hHj0, hHj⟩ : ∃ Hj : ℕ → ℝ, Hj 0 = H' / 2 ∧ ∀ j, Hj (j + 1) = 0.4 * H' :=
    ⟨fun j => if j = 0 then H' / 2 else 0.4 * H', by simp, fun j => by simp⟩
  have hHj2 : ∀ j, Hj j ≤ H' / 2 := by
    intro j
    cases j with
    | zero => exact hHj0.le
    | succ j => rw [hHj]; linarith
  obtain ⟨St, hSt⟩ : ∃ St : ℕ → ℕ → Set (GridSpace (Site l) n Ωs),
      ∀ m j, St m j = {ω | SpanAt (st j ω) S₀ (Ds m).2 (lj j) (Hj j)} := ⟨_, fun _ _ => rfl⟩
  obtain ⟨A, hA⟩ : ∃ A : ℕ → Set (GridSpace (Site l) n Ωs), ∀ m, A m =
      {_ω | c₂ * (q / Real.log (2 + q)) ≤ (Ds m).1} ∩
        {ω | nodePt g u n₀ k₀ ω ∈ rootDomain' (H0 ω) E (1 / u) ∧
          SpanOK (nodeSt g u E n₀ (H0 ω) k₀ ω) (S₀ * (Ds m).2) (Real.log (2 + (Ds m).1))
            (lj 0) (Hj 0)} := ⟨_, fun _ => rfl⟩
  have hA0 : ∀ m, MeasurableSet[gridPast k₀] (A m) := by
    intro m
    rw [hA]
    exact (MeasurableSet.const _).inter (spanMeas_ok g hu0 E _ _ _ hn le_rfl hstart.1
      (fun ω => (hstart.2 ω).1) _)
  have hchain := listLeg_chain (μ := gridMeasure P) (F := fun j => gridPast (kt j)) (N := N)
    (Good := Good) (A := A) (St := St) (r := Real.exp (-(u / (1 + Real.log u) ^ C)))
    (Bad := {ω | GoodOn p m₀ e b g u E n₀ (H0 ω) k₀ k₁ ω ∧
      SpanOK (nodeSt g u E n₀ (H0 ω) k₀ ω) S₀ c₂ lo (H / 2) ∧
      ¬ SpanOK (nodeSt g u E n₀ (H0 ω) k₁ ω) S₀ c₂ ((1 - α) ^ (2 * N) * lo) (0.41 * H)})
    (fun j hj => gridPast_mono (hkt0 ▸ hk0i j hj)) (gridPast_le _)
    (fun m => by rw [hkt0]; exact hA0 m) (fun m => ?_) (fun m j hj => ?_) (fun ω hω => ?_)
    (fun ω hω => ?_) fun m => ?_
  · rw [hkt0] at hchain
    exact hchain
  · rintro ω ⟨-, hω⟩
    rw [hA] at hω
    rw [hSt, Set.mem_ofPred_eq, hst, hkt0]
    exact listLeg_full.2 hω.2.2
  · have h1 := hunit l q (Ds m).1 n Ωs P u h E T e b (lj j) H' m₀ g n₀ (kt j) (kt (j + 1)) H0 S₀
      (Ds m).2 hN hmesh (hn.trans (hk0i j hj.le)) (hstep j hj).le ((hik1 _ hj).trans hk1n)
      ((listLeg_time g h (hik1 _ hj)).trans hT) (hk0.trans (listLeg_time g h (hk0i j hj.le)))
      (by rw [htime j hj.le, htime (j + 1) hj]; push_cast; ring)
      ⟨hstart.1.mono (gridPast_mono (hk0i j hj.le)) le_rfl, hstart.2⟩ hlist (listLeg_le (hDs m))
      (hDs m) hbT (hlj0 j) (hljT j hj) (hHH.trans hHH') hH'L
    refine listLeg_weak h1 ?_ le_rfl
    rintro ω ⟨⟨h2, h3⟩, h4⟩
    rw [hSt, Set.mem_ofPred_eq, hst] at h2
    rw [Set.mem_compl_iff, hSt, Set.mem_ofPred_eq, hst, hHj, hljs] at h4
    rw [hGood] at h3
    exact ⟨listLeg_mono h2 le_rfl (hHj2 j),
      fun i hi1 hi2 => h3 i ((hk0i j hj.le).trans hi1) (hi2.trans (hik1 _ hj)), h4⟩
  · rw [hGood]
    exact hω.1
  · obtain ⟨h1, h2, -⟩ := hω
    obtain ⟨m, h3, h4⟩ := hdense l _ S₀ c₂ lo (H / 2) hlo (by linarith) h2
    refine Set.mem_iUnion.2 ⟨m, ?_⟩
    rw [hA]
    refine ⟨h3, (h1 k₀ le_rfl (hkt0 ▸ hik1 0 (Nat.zero_le _))).1, listLeg_full.1 ?_⟩
    exact listLeg_mono h4 (by rw [hlj, zero_add, pow_one]) (by rw [hHj0, hH']; linarith)
  · rintro ω ⟨⟨-, -, h1⟩, h2⟩ h3
    rw [hA] at h2
    rw [hSt, Set.mem_ofPred_eq, hst, hktN] at h3
    refine h1 ⟨(Ds m).1, (Ds m).2, h2.1, hDs m, listLeg_mono h3 ?_ ?_⟩
    · rw [hlj]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hα1.le hα1' (by omega)) hlo.le
    · obtain ⟨j, rfl⟩ : ∃ j, N = j + 1 := ⟨N - 1, by omega⟩
      rw [hHj]
      linarith

/-- The lists of a family on an interval of `N` units without a return, §25.4 [sub:common-path-4]:
every list with the bound `H/2` at the start has the bound `.41H` at the end and the lower bound
`(1 − α)^{2N}lo`, except for a joint failure `e^{−aT}`. The number of lists is at most
`e^{C_U T log u}`. -/
theorem lists_leg (p : GoodPar) (hp : 0 ∈ p.low) (hq : 0 ≤ p.q ∧ p.q < 1) (hk : 5 ≤ p.k)
    (κ C₁ α CU a : ℝ) (hC₁ : 0 < C₁)
    (hα : 0 < α ∧ α ≤ 1 / 100) : ∃ Ag ε H₀ : ℝ, 0 < ε ∧ 1 ≤ H₀ ∧
    ∀ (l n : ℕ) [NeZero l] (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (u h E e b lo c₂ H : ℝ)
      (m₀ : ℂ) (g : GridNodes n) (n₀ k₀ k₁ N : ℕ)
      (H0 : GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℂ) (ι : Type) [Fintype ι]
      (kk : ι → ℕ) (S : ∀ i, Matrix (Site l) (Fin (kk i)) ℝ) (kt : ℕ → ℕ),
      NatScale ε l u h E (upT u) → g.MeshCond ((l : ℝ) ^ 2) Ag → n₀ ≤ k₀ → k₁ ≤ n →
      physTime g h k₁ ≤ upT u → 0 ≤ physTime g h k₀ → 1 ≤ N → kt 0 = k₀ → kt N = k₁ →
      (∀ i ≤ N, physTime g h (kt i) = physTime g h k₀ + i) → StartOp κ k₀ H0 →
      (∀ i, ProbList u (S i)) → (Fintype.card ι : ℝ) ≤ Real.exp (CU * upT u * Real.log u) →
      b ≤ upT u → 0 < lo → Real.exp (-(upT u / 2)) ≤ lo →
      H₀ ≤ H → H ≤ (1 + Real.log u) ^ C₁ →
      JointFailureBound (gridMeasure P) (gridPast k₀)
        {ω | GoodOn p m₀ e b g u E n₀ (H0 ω) k₀ k₁ ω ∧ ∃ i,
          SpanOK (nodeSt g u E n₀ (H0 ω) k₀ ω) (S i) c₂ lo (H / 2) ∧
          ¬ SpanOK (nodeSt g u E n₀ (H0 ω) k₁ ω) (S i) c₂ ((1 - α) ^ (2 * N) * lo) (0.41 * H)}
        (Real.exp (-(a * upT u))) := by
  obtain ⟨C, Ag, ε₁, H₀, hC, hε₁, hH₀, hone⟩ := listLeg_one p hp hq hk κ C₁ α hC₁ hα
  obtain ⟨ε₂, hε₂, -, hU⟩ := listLeg_thresh 0 (|CU| + 1 + |a|) C hC
  have hε : 0 < min ε₁ ε₂ := lt_min hε₁ hε₂
  refine ⟨Ag, min ε₁ ε₂, H₀, hε, hH₀, ?_⟩
  intro l n _ Ωs _ P _ u h E e b lo c₂ H m₀ g n₀ k₀ k₁ N H0 ι _ kk S kt hN hmesh hn hk1n hT hk0 hN1
    hkt0 hktN htime hstart hlist hcard hbT hlo hloT hHH hHL
  obtain ⟨hu1, hlog, -, hrate⟩ :=
    hU u ((one_div_le_one_div_of_le hε (min_le_right _ _)).trans hN.large)
  have hT0 : 0 ≤ upT u := mul_nonneg (by norm_num) (Real.rpow_nonneg (by linarith) _)
  have hNT : (N : ℝ) ≤ upT u := by
    have h1 := htime N le_rfl
    rw [hktN] at h1
    linarith
  have h1 := listLeg_union fun i => hone l n (kk i) Ωs P u h E (upT u) e b lo c₂ H m₀ g n₀ k₀ k₁ N
    H0 (S i) kt (hN.mono hε (min_le_left _ _) hT0) hmesh hn hk1n hT hk0 hN1 hkt0 hktN htime hstart
    (hlist i) hbT hlo hloT hlog hHH hHL
  refine listLeg_weak h1 ?_
    (listLeg_rate (Nat.cast_nonneg _) hcard hNT hlog hrate)
  rintro ω ⟨h2, i, h3, h4⟩
  exact Set.mem_iUnion.2 ⟨i, h2, h3, h4⟩

/-- The lists of a family on the first interval, §25.4 [sub:common-path-4]: from the Gram count at
`s_w` to the first return, through `s₁ = 80 log u` and `N` units. -/
theorem lists_first (p : GoodPar) (hp : 0 ∈ p.low) (hq : 0 ≤ p.q ∧ p.q < 1) (hk : 5 ≤ p.k)
    (κ Y c' α CU a : ℝ) (hY : 1 ≤ Y) (hc : 0 < c')
    (hα : 0 < α ∧ α ≤ 1 / 100) : ∃ C₁ c₂ lo Ag ε : ℝ, 0 < C₁ ∧ 0 < c₂ ∧ 0 < lo ∧ 0 < ε ∧
    ∀ (l n : ℕ) [NeZero l] (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (u h E e b : ℝ) (m₀ : ℂ)
      (g : GridNodes n) (n₀ k₀ k₁ N : ℕ)
      (H0 : GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℂ) (ι : Type) [Fintype ι]
      (kk : ι → ℕ) (S : ∀ i, Matrix (Site l) (Fin (kk i)) ℝ) (kt : ℕ → ℕ),
      NatScale ε l u h E (upT u) → g.MeshCond ((l : ℝ) ^ 2) Ag → n₀ ≤ k₀ → k₁ ≤ n →
      physTime g h k₁ ≤ upT u → physTime g h k₀ = 60 * Real.log u → 1 ≤ N → kt N = k₁ →
      (∀ i ≤ N, physTime g h (kt i) = 80 * Real.log u + i) → StartOp κ k₀ H0 →
      (∀ i, ProbList u (S i)) → (Fintype.card ι : ℝ) ≤ Real.exp (CU * upT u * Real.log u) →
      b ≤ upT u →
      JointFailureBound (gridMeasure P) (gridPast k₀)
        {ω | (∀ i, GramCount (nodeSt g u E n₀ (H0 ω) k₀ ω) (S i) c') ∧
          GoodOn p m₀ e b g u E n₀ (H0 ω) k₀ k₁ ω ∧
          (∀ j, k₀ ≤ j → j ≤ kt 0 → ∀ x, Y⁻¹ ≤ (nodeSt g u E n₀ (H0 ω) j ω).y x ∧
            (nodeSt g u E n₀ (H0 ω) j ω).y x ≤ Y) ∧
          ∃ i, ¬ SpanOK (nodeSt g u E n₀ (H0 ω) k₁ ω) (S i) c₂ ((1 - α) ^ (2 * N) * lo)
            (0.41 * (1 + Real.log u) ^ C₁)}
        (Real.exp (-(a * upT u))) := by
  obtain ⟨C, Ag₁, ε₁, c₂, lo, hC, hε₁, hc₂, hlo, hpre⟩ := span_prefix p hp hq hk κ Y c' hY hc
  obtain ⟨Ag₂, ε₂, H₀, hε₂, -, hleg⟩ :=
    lists_leg p hp hq hk κ (C + 1) α CU (|a| + 1) (by linarith) hα
  obtain ⟨ε₃, hε₃, hε₃1, hU⟩ :=
    listLeg_thresh (|H₀| + |2 * Real.log lo|) (|CU| + 1 + |(|a| + 1)|) C hC
  obtain ⟨ε, hεd⟩ : ∃ ε : ℝ, ε = min (min ε₁ ε₂) ε₃ := ⟨_, rfl⟩
  have hε : 0 < ε := hεd ▸ lt_min (lt_min hε₁ hε₂) hε₃
  have hεε₁ : ε ≤ ε₁ := hεd ▸ (min_le_left _ _).trans (min_le_left _ _)
  have hεε₂ : ε ≤ ε₂ := hεd ▸ (min_le_left _ _).trans (min_le_right _ _)
  have hεε₃ : ε ≤ ε₃ := hεd ▸ min_le_right _ _
  refine ⟨C + 1, c₂, lo, max Ag₁ Ag₂, ε, by linarith, hc₂, hlo, hε, ?_⟩
  intro l n _ Ωs _ P _ u h E e b m₀ g n₀ k₀ k₁ N H0 ι _ kk S kt hN hmesh hn hk1n hT hk0 hN1 hktN
    htime hstart hlist hcard hbT
  obtain ⟨hu1, hlog, hA, hrate⟩ := hU u ((one_div_le_one_div_of_le hε hεε₃).trans hN.large)
  have hT0 : 0 ≤ upT u := mul_nonneg (by norm_num) (Real.rpow_nonneg (by linarith) _)
  have hTlog : Real.log u ≤ upT u :=
    hN.log_small.trans (mul_le_of_le_one_left hT0 (hεε₃.trans hε₃1))
  have hl1 : (1 : ℝ) ≤ (l : ℝ) ^ 2 :=
    one_le_pow₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne l))
  have hm₁ : g.MeshCond ((l : ℝ) ^ 2) Ag₁ :=
    le_trans hmesh (Real.rpow_le_rpow_of_exponent_le hl1 (neg_le_neg (le_max_left _ _)))
  have hm₂ : g.MeshCond ((l : ℝ) ^ 2) Ag₂ :=
    le_trans hmesh (Real.rpow_le_rpow_of_exponent_le hl1 (neg_le_neg (le_max_right _ _)))
  -- the node of `s₁`
  have ht0 : physTime g h (kt 0) = 80 * Real.log u := by
    have h1 := htime 0 (Nat.zero_le _)
    rwa [Nat.cast_zero, add_zero] at h1
  have ht1 : physTime g h k₁ = 80 * Real.log u + N := hktN ▸ htime N le_rfl
  have hN0 : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have h01 : k₀ ≤ kt 0 := by
    by_contra hcon
    have h1 := listLeg_time g h (not_le.1 hcon).le
    linarith
  have h02 : kt 0 ≤ k₁ := by
    by_contra hcon
    have h1 := listLeg_time g h (not_le.1 hcon).le
    linarith
  -- the lists at `s₁`
  have hB₁ := listLeg_union fun i => hpre l (kk i) n Ωs P u h E (upT u) e b m₀ g n₀ k₀ (kt 0) H0
    (S i) (hN.mono hε hεε₁ hT0) hm₁ hn h01 (h02.trans hk1n) ((listLeg_time g h h02).trans hT)
    (by linarith) (by linarith) hstart (hlist i) hbT
  -- the units after `s₁`
  have hL2 : 2 ≤ 1 + Real.log u := by linarith
  have hH₀ : H₀ ≤ (1 + Real.log u) ^ (C + 1) := by
    have h1 : (1 + Real.log u) ^ (1 : ℝ) ≤ (1 + Real.log u) ^ (C + 1) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    rw [Real.rpow_one] at h1
    linarith [le_abs_self H₀, abs_nonneg (2 * Real.log lo)]
  have hloT : Real.exp (-(upT u / 2)) ≤ lo := by
    rw [← Real.le_log_iff_exp_le hlo]
    linarith [neg_abs_le (2 * Real.log lo), abs_nonneg H₀]
  have hB₂ := hleg l n Ωs P u h E e b lo c₂ ((1 + Real.log u) ^ (C + 1)) m₀ g n₀ (kt 0) k₁ N H0 ι
    kk S kt (hN.mono hε hεε₂ hT0) hm₂ (hn.trans h01) hk1n hT (by linarith) hN1 rfl hktN
    (fun i hi => by rw [htime i hi, ht0]) ⟨hstart.1.mono (gridPast_mono h01) le_rfl, hstart.2⟩ hlist
    hcard hbT hlo hloT hH₀ le_rfl
  have hr₁ : (Fintype.card ι : ℝ) * Real.exp (-(u / (1 + Real.log u) ^ C)) ≤
      Real.exp (-((|a| + 1) * upT u)) := by
    have h1 := listLeg_rate (N := 1) (a := |a| + 1) zero_le_one hcard
      (by linarith) hlog hrate
    rwa [one_mul] at h1
  have hhalf : (1 + Real.log u) ^ C ≤ (1 + Real.log u) ^ (C + 1) / 2 := by
    rw [Real.rpow_add_one (by linarith)]
    have h1 := mul_le_mul_of_nonneg_left hL2
      (Real.rpow_nonneg (by linarith : 0 ≤ 1 + Real.log u) C)
    linarith
  intro E' hE'
  have h1 := hB₁ E' hE'
  have h2 := hB₂ E' (gridPast_mono h01 _ hE')
  refine (measure_mono ?_).trans ((measure_union_le _ _).trans ((add_le_add h1 h2).trans ?_))
  · rintro ω ⟨hE, hgram, hgood, hy, i, hi⟩
    have hg1 : GoodOn p m₀ e b g u E n₀ (H0 ω) k₀ (kt 0) ω := fun j h3 h4 =>
      hgood j h3 (h4.trans h02)
    have hg2 : GoodOn p m₀ e b g u E n₀ (H0 ω) (kt 0) k₁ ω := fun j h3 h4 =>
      hgood j (h01.trans h3) h4
    by_cases hs : SpanOK (nodeSt g u E n₀ (H0 ω) (kt 0) ω) (S i) c₂ lo ((1 + Real.log u) ^ C)
    · obtain ⟨r, D, h3, h4, h5⟩ := hs
      exact Or.inr ⟨hE, hg2, i, ⟨r, D, h3, h4, listLeg_mono h5 le_rfl hhalf⟩, hi⟩
    · exact Or.inl ⟨hE, Set.mem_iUnion.2 ⟨i, hgram i, hg1, hy, hs⟩⟩
  · rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (Real.exp_pos _).le]
    refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ((add_le_add_left hr₁ _).trans ?_)) _
    have h3 : 2 ≤ Real.exp (upT u) := by linarith [Real.add_one_le_exp (upT u)]
    calc Real.exp (-((|a| + 1) * upT u)) + Real.exp (-((|a| + 1) * upT u))
        = 2 * Real.exp (-((|a| + 1) * upT u)) := (two_mul _).symm
      _ ≤ Real.exp (upT u) * Real.exp (-((|a| + 1) * upT u)) :=
          mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le
      _ = Real.exp (-(|a| * upT u)) := by
          rw [← Real.exp_add]
          congr 1
          ring
      _ ≤ Real.exp (-(a * upT u)) :=
          Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right (le_abs_self a) hT0))

end AndersonEdge
