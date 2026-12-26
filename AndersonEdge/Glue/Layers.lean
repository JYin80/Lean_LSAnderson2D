module

public import AndersonEdge.Glue.Cells
public import AndersonEdge.Glue.Copies
public import AndersonEdge.Lift.Residual

/-!
# The signed sum of the residuals on the host

§25.2 [sub:common-path-2], last paragraph: at `s_w` the host contains the unmodified target minus
one signed sum `T_*`, with one term for every shared cell and stage.
-/

@[expose] public section

open Matrix MeasureTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Stage Anderson2D.Spatial
open Anderson2D.Assign
open AndersonEdge.Packet

noncomputable section

namespace AndersonEdge

variable {L k np n : ℕ} [NeZero L] [NeZero np] {Ωs : Fin (n + 1) → Type}
  [∀ i, MeasurableSpace (Ωs i)] {κ : Type}

/-- The layer `j` of the signed residual `T_*` of §25.2 [sub:common-path-2] in physical units: the
sum over the cells of the join `j` of `Y⁻¹𝒯_I`. -/
def glueLayer (F : Fr n) (A : Asg L k np n (GridSpace (Site L) n Ωs) κ Empty)
    (ω : GridSpace (Site L) n Ωs) (j : ℕ) : Matrix (Site L) (Site L) ℂ := by
  classical exact ((F.m.im⁻¹ : ℝ) : ℂ) • (∑ q ∈ Finset.univ.image (A.c.cell j),
    A.res F natD ω j q).map Complex.ofReal

/-- The part of a matrix on one tile. -/
def tilePart (k : ℕ) (T : Matrix (Site L) (Site L) ℂ) (a : Tl k) : Matrix (Site L) (Site L) ℂ := by
  classical exact of fun x z => if InTile L k a x ∧ InTile L k a z then T x z else 0

/-- The part of the layer `j` of the signed residual on the unmarked tiles, §32.3
[sub:admission-4]. For the empty mask it is the whole layer. -/
def maskLayer (F : Fr n) (A : Asg L k np n (GridSpace (Site L) n Ωs) κ Empty) (mk : Finset (Tl k))
    (ω : GridSpace (Site L) n Ωs) (j : ℕ) : Matrix (Site L) (Site L) ℂ := by
  classical exact of fun x z => if ∃ a ∈ mk, InTile L k a x then 0 else glueLayer F A ω j x z

/-- The real diagonal of the marked tiles in physical units, §32.3 [sub:admission-4]: the sum over
the stages of the diagonal entries of the residual. For the empty mask it is `0`. -/
def glueDiag (F : Fr n) (A : Asg L k np n (GridSpace (Site L) n Ωs) κ Empty) (mk : Finset (Tl k))
    (ω : GridSpace (Site L) n Ωs) (x : Site L) : ℝ := by
  classical exact if ∃ a ∈ mk, InTile L k a x then
    F.m.im⁻¹ * ∑ j ∈ Finset.range (F.N + 1), A.res F natD ω j (A.c.cell j x) x x else 0

/-! ### The support of one residual -/

/-- A function vanishing at `0` of a matrix whose row `x` vanishes has a vanishing row `x`. -/
private theorem layers_cfc_row {ι : Type*} [Fintype ι] [DecidableEq ι] (f : ℝ → ℝ) (hf : f 0 = 0)
    (M : Matrix ι ι ℝ) (x z : ι) (hx : ∀ y, M x y = 0) : cfc f M x z = 0 := by
  by_cases hM : IsSelfAdjoint M
  · have hfin : (insert 0 (spectrum ℝ M)).Finite :=
      (Matrix.finite_real_spectrum (A := M)).insert 0
    obtain ⟨p, hp⟩ : ∃ p : Polynomial ℝ, ∀ t ∈ insert 0 (spectrum ℝ M), p.eval t = f t :=
      ⟨Lagrange.interpolate hfin.toFinset id f, fun t ht =>
        Lagrange.eval_interpolate_at_node (s := hfin.toFinset) (v := id) f
          (Set.injOn_id _) (hfin.mem_toFinset.2 ht)⟩
    obtain ⟨q, hq⟩ : Polynomial.X ∣ p := by
      rw [Polynomial.X_dvd_iff, Polynomial.coeff_zero_eq_eval_zero, hp 0 (Set.mem_insert _ _), hf]
    have e : cfc f M = M * Polynomial.aeval M q := by
      have e1 : cfc f M = Polynomial.aeval M p := by
        rw [← cfc_polynomial p M hM]
        exact cfc_congr fun t ht => (hp t (Set.mem_insert_of_mem _ ht)).symm
      rw [e1, hq, map_mul, Polynomial.aeval_X]
    rw [e, Matrix.mul_apply]
    exact Finset.sum_eq_zero fun y _ => by rw [hx y, zero_mul]
  · rw [cfc_apply_of_not_predicate M hM, Matrix.zero_apply]

/-- A function vanishing at `0` of a matrix whose column `x` vanishes has a vanishing column `x`. -/
private theorem layers_cfc_col {ι : Type*} [Fintype ι] [DecidableEq ι] (f : ℝ → ℝ) (hf : f 0 = 0)
    (M : Matrix ι ι ℝ) (x z : ι) (hx : ∀ y, M y x = 0) : cfc f M z x = 0 := by
  by_cases hM : IsSelfAdjoint M
  · have h : IsSelfAdjoint (cfc f M) := cfc_predicate f M
    have e : cfc f M z x = cfc f M x z := by
      have := congrFun (congrFun h.star_eq x) z
      rwa [star_eq_conjTranspose, conjTranspose_apply, star_trivial] at this
    rw [e]
    refine layers_cfc_row f hf M x z fun y => ?_
    have := congrFun (congrFun hM.star_eq y) x
    rw [star_eq_conjTranspose, conjTranspose_apply, star_trivial] at this
    rw [this]
    exact hx y
  · rw [cfc_apply_of_not_predicate M hM, Matrix.zero_apply]

/-- The installation in the metric of one cell is supported on that cell. -/
private theorem layers_install_supp {l : ℕ} [NeZero l] (cell : Site l → κ) (q : κ)
    (V Φ : Matrix (Site l) (Site l) ℝ) {x z : Site l}
    (h : Anderson2D.CommonJump.install (cellBlock cell q V) Φ x z ≠ 0) :
    cell x = q ∧ cell z = q := by
  have hf : (Real.sqrt (0 : ℝ))⁻¹ = 0 := by rw [Real.sqrt_zero, _root_.inv_zero]
  constructor
  · by_contra hx
    refine h ?_
    have h0 : ∀ y, cfc (fun t : ℝ => (Real.sqrt t)⁻¹) (cellBlock cell q V) x y = 0 := fun y =>
      layers_cfc_row (fun t : ℝ => (Real.sqrt t)⁻¹) hf _ x y fun w => by
        simp only [cellBlock, of_apply]
        exact ite_eq_right fun hc => hx hc.1
    unfold Anderson2D.CommonJump.install
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun y _ => ?_
    rw [Matrix.mul_apply, Finset.sum_eq_zero fun w _ => by rw [h0 w, zero_mul], zero_mul]
  · by_contra hz
    refine h ?_
    have h0 : ∀ y, cfc (fun t : ℝ => (Real.sqrt t)⁻¹) (cellBlock cell q V) y z = 0 := fun y =>
      layers_cfc_col (fun t : ℝ => (Real.sqrt t)⁻¹) hf _ z y fun w => by
        simp only [cellBlock, of_apply]
        exact ite_eq_right fun hc => hz hc.2
    unfold Anderson2D.CommonJump.install
    rw [Matrix.mul_apply]
    exact Finset.sum_eq_zero fun y _ => by rw [h0 y, mul_zero]

omit [∀ i, MeasurableSpace (Ωs i)] in
/-- The residual of the cell `q` is supported on `q`. -/
private theorem layers_res_supp (F : Fr n) (A : Asg L k np n (GridSpace (Site L) n Ωs) κ Empty)
    (ω : GridSpace (Site L) n Ωs) (j : ℕ) (q : κ) {x z : Site L}
    (h : A.res F natD ω j q x z ≠ 0) : A.c.cell j x = q ∧ A.c.cell j z = q := by
  classical
  unfold Asg.res at h
  rw [Matrix.sub_apply] at h
  by_cases hi : Anderson2D.CommonJump.install (cellBlock (A.c.cell j) q (A.c.V j ω q))
      (A.c.Φ j ω q) x z = 0
  · rw [hi, sub_zero, diagonal_apply] at h
    split_ifs at h with hxz
    · subst hxz
      unfold cut at h
      split_ifs at h with hc
      · exact ⟨hc, hc⟩
      · exact absurd rfl h
    · exact absurd rfl h
  · exact layers_install_supp _ _ _ _ hi

omit [∀ i, MeasurableSpace (Ωs i)] in
/-- A layer by entries: the residual of the cell of the row. -/
private theorem layers_apply (F : Fr n) (A : Asg L k np n (GridSpace (Site L) n Ωs) κ Empty)
    (ω : GridSpace (Site L) n Ωs) (j : ℕ) (x z : Site L) :
    glueLayer F A ω j x z =
      ((F.m.im⁻¹ : ℝ) : ℂ) * ((A.res F natD ω j (A.c.cell j x) x z : ℝ) : ℂ) := by
  classical
  unfold glueLayer
  rw [Matrix.smul_apply, Matrix.map_apply, Matrix.sum_apply, smul_eq_mul]
  refine congrArg (fun r : ℝ => ((F.m.im⁻¹ : ℝ) : ℂ) * (r : ℂ)) ?_
  refine Finset.sum_eq_single_of_mem (A.c.cell j x)
    (Finset.mem_image_of_mem _ (Finset.mem_univ x)) fun q _ hq => ?_
  by_contra h
  exact hq (layers_res_supp F A ω j q h).1.symm

omit [∀ i, MeasurableSpace (Ωs i)] in
/-- A layer has no entry between two cells. -/
private theorem layers_zero (F : Fr n) (A : Asg L k np n (GridSpace (Site L) n Ωs) κ Empty)
    (ω : GridSpace (Site L) n Ωs) (j : ℕ) {x z : Site L} (h : A.c.cell j x ≠ A.c.cell j z) :
    glueLayer F A ω j x z = 0 := by
  have h0 : A.res F natD ω j (A.c.cell j x) x z = 0 := by
    by_contra h'
    exact h (layers_res_supp F A ω j _ h').2.symm
  rw [layers_apply, h0, Complex.ofReal_zero, mul_zero]

/-! ### The native matrix -/

/-- The sums over the stages `0, …, m` add up to the sum over the steps before the join `m`. -/
private theorem layers_tele (F : Fr n) (hk : StrictMono F.k) (f : Fin n → ℝ) (m : ℕ) :
    ∑ j ∈ Finset.range (m + 1),
        (∑ i : Fin n, if F.lo j ≤ (i : ℕ) ∧ (i : ℕ) < F.k j then f i else 0) =
      ∑ i : Fin n, if (i : ℕ) < F.k m then f i else 0 := by
  induction m with
  | zero => simp [Fr.lo]
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hm : F.k m < F.k (m + 1) := hk (Nat.lt_succ_self m)
    have e : F.lo (m + 1) = F.k m := by simp [Fr.lo]
    split_ifs <;> first
      | exact add_zero _
      | exact zero_add _
      | (exfalso; omega)

omit [∀ i, MeasurableSpace (Ωs i)] in
/-- The displacements of all stages add up to the native minus the assigned field at `s_w`. -/
private theorem layers_field (F : Fr n) (hk : StrictMono F.k) {γ : ℝ} (hγ : 0 < γ ∧ F.𝔪 = γ⁻¹)
    (hY : 0 < F.m.im) (A : Asg L k np n (GridSpace (Site L) n Ωs) κ Empty)
    (ω : GridSpace (Site L) n Ωs) (x : Site L) :
    F.m.im⁻¹ * ∑ j ∈ Finset.range (F.N + 1), F.sig j * A.dv F natD ω j x =
      gridX F.g γ (F.k F.N) ω x - gridX F.g (1 / F.𝔪) (F.k F.N) (ptOf (A.G ω)) x := by
  have eg : (1 : ℝ) / F.𝔪 = γ := by rw [hγ.2, one_div, inv_inv]
  have hv : ∀ i : Fin n, 0 ≤ F.g.stepVar (1 / F.𝔪) i := fun i => by
    rw [eg]
    unfold GridNodes.stepVar remVar
    have h1 : F.g.time i.castSucc ≤ F.g.time i.succ :=
      (F.g.strictMono Fin.castSucc_lt_succ).le
    exact sub_nonneg.2 (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg h1)) hγ.1.le)
  have hstage : ∀ j, F.m.im⁻¹ * (F.sig j * A.dv F natD ω j x) =
      ∑ i : Fin n, if F.lo j ≤ (i : ℕ) ∧ (i : ℕ) < F.k j then
        Real.sqrt (F.g.stepVar (1 / F.𝔪) i) * (ω.2.1 i x - A.G ω i x) else 0 := by
    intro j
    have hsum : (∑ i : Fin n, if F.lo j ≤ (i : ℕ) ∧ (i : ℕ) < F.k j then
          Real.sqrt (F.g.stepVar (1 / F.𝔪) i) * (ω.2.1 i x - A.G ω i x) else 0) =
        (∑ i : Fin n, if F.lo j ≤ (i : ℕ) ∧ (i : ℕ) < F.k j then
            Real.sqrt (F.g.stepVar (1 / F.𝔪) i) * ω.2.1 i x else 0) -
          ∑ i : Fin n, if F.lo j ≤ (i : ℕ) ∧ (i : ℕ) < F.k j then
            Real.sqrt (F.g.stepVar (1 / F.𝔪) i) * A.G ω i x else 0 := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs
      · exact mul_sub _ _ _
      · exact (sub_zero 0).symm
    have e : F.m.im⁻¹ * (F.sig j * A.dv F natD ω j x) =
        Real.sqrt (F.var j) * A.dv F natD ω j x := by
      unfold Fr.sig
      rw [mul_assoc, inv_mul_cancel_left₀ hY.ne']
    rw [e]
    unfold Asg.dv Fr.stEnd
    rw [hsum, ← sub_div]
    by_cases h0 : Real.sqrt (F.var j) = 0
    · have hvar : F.var j = 0 := by
        refine le_antisymm (Real.sqrt_eq_zero'.1 h0) ?_
        unfold Fr.var
        refine Finset.sum_nonneg fun i _ => ?_
        split_ifs
        · exact hv i
        · exact le_rfl
      have hz : ∀ i : Fin n, F.lo j ≤ (i : ℕ) ∧ (i : ℕ) < F.k j →
          Real.sqrt (F.g.stepVar (1 / F.𝔪) i) = 0 := by
        intro i hi
        unfold Fr.var at hvar
        have h := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => by
          split_ifs
          · exact hv i
          · exact le_rfl).1 hvar i (Finset.mem_univ i)
        rw [ite_eq_left hi] at h
        rw [h, Real.sqrt_zero]
      have hz' : ∀ G : Fin n → ℝ, (∑ i : Fin n, if F.lo j ≤ (i : ℕ) ∧ (i : ℕ) < F.k j then
          Real.sqrt (F.g.stepVar (1 / F.𝔪) i) * G i else 0) = 0 := fun G =>
        Finset.sum_eq_zero fun i _ => by
          split_ifs with hi
          · rw [hz i hi, zero_mul]
          · rfl
      rw [h0, zero_mul, hz' fun i => ω.2.1 i x, hz' fun i => A.G ω i x, sub_zero]
    · exact mul_div_cancel₀ _ h0
  rw [Finset.mul_sum, Finset.sum_congr rfl fun j _ => hstage j, layers_tele F hk]
  unfold gridX ptOf
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [eg]
  split_ifs
  · exact mul_sub _ _ _
  · exact (sub_zero 0).symm

omit [∀ i, MeasurableSpace (Ωs i)] in
/-- The sum of the residuals of the cells of one join is the diagonal of the displacements minus
the installed correction, for symmetric blocks. -/
private theorem layers_sum (F : Fr n) (A : Asg L k np n (GridSpace (Site L) n Ωs) κ Empty)
    (ω : GridSpace (Site L) n Ωs) (j : ℕ) (hs : ∀ x, (A.c.Φ j ω (A.c.cell j x)).IsSymm)
    (x z : Site L) :
    A.res F natD ω j (A.c.cell j x) x z =
      (if x = z then F.sig j * A.dv F natD ω j x else 0) - stageCorrE' A.c j ω x z := by
  classical
  have h1 : A.res F natD ω j (A.c.cell j x) x z =
      ∑ q ∈ Finset.univ.image (A.c.cell j), A.res F natD ω j q x z := by
    symm
    refine Finset.sum_eq_single_of_mem (A.c.cell j x)
      (Finset.mem_image_of_mem _ (Finset.mem_univ x)) fun q _ hq => ?_
    by_contra h
    exact hq (layers_res_supp F A ω j q h).1.symm
  have h2 : ∑ q ∈ Finset.univ.image (A.c.cell j),
      diagonal (cut (A.c.cell j) q fun x => F.sig j * A.dv F natD ω j x) x z =
        if x = z then F.sig j * A.dv F natD ω j x else 0 := by
    simp only [diagonal_apply]
    split_ifs with h
    · refine (Finset.sum_eq_single_of_mem (A.c.cell j x)
        (Finset.mem_image_of_mem _ (Finset.mem_univ x)) fun q _ hq => ?_).trans ?_
      · unfold cut
        exact ite_eq_right (Ne.symm hq)
      · unfold cut
        exact ite_eq_left rfl
    · exact Finset.sum_const_zero
  have h3 : ∑ q ∈ Finset.univ.image (A.c.cell j), Anderson2D.CommonJump.install
      (cellBlock (A.c.cell j) q (A.c.V j ω q)) (A.c.Φ j ω q) x z = stageCorrE' A.c j ω x z := by
    unfold stageCorrE'
    rw [Matrix.sum_apply]
    refine Finset.sum_congr rfl fun q hq => ?_
    obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 hq
    have e : (1 / 2 : ℝ) • (A.c.Φ j ω (A.c.cell j y) + (A.c.Φ j ω (A.c.cell j y))ᵀ) =
        A.c.Φ j ω (A.c.cell j y) := by
      rw [(hs y).eq, ← two_smul ℝ, smul_smul]
      norm_num
    rw [e]
  rw [h1, ← h2, ← h3, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun q _ => ?_
  unfold Asg.res
  rw [Matrix.sub_apply]

/-- At `s_w` the host is the native matrix minus the signed sum of all layers, with the unmodified
native potential, §25.2 [sub:common-path-2] and §32.3 [sub:admission-4], for every rule with
symmetric blocks. -/
theorem glue_native {F : Fr n} (hF : F.OK (1 / 8)) {γ : ℝ} (hγ : 0 < γ ∧ F.𝔪 = γ⁻¹)
    {A : Asg L k np n (GridSpace (Site L) n Ωs) κ Empty} {ω : GridSpace (Site L) n Ωs}
    (hs : ∀ j x, (A.c.Φ j ω (A.c.cell j x)).IsSymm) (Yo : ℝ) :
    A.host Yo F ω = (Yo : ℂ) • (respHam'
      (Anderson2D.hopping L - residSum (fun j : Fin (F.N + 1) => glueLayer F A ω j) 0)
      (gridX F.g γ (F.k F.N) ω) - (F.E : ℂ) • (1 : Matrix (Site L) (Site L) ℂ)) := by
  obtain ⟨-, -, -, hY, hk, -⟩ := hF
  have hY0 : 0 < F.m.im := lt_of_lt_of_le (by norm_num) hY
  ext x z
  -- the signed sum by entries
  have hsum : (∑ j : Fin (F.N + 1), glueLayer F A ω j x z) =
      ((F.m.im⁻¹ : ℝ) : ℂ) *
        (((if x = z then ∑ j ∈ Finset.range (F.N + 1), F.sig j * A.dv F natD ω j x else 0) -
          ∑ j ∈ Finset.range (F.N + 1), stageCorrE' A.c j ω x z : ℝ) : ℂ) := by
    rw [Fin.sum_univ_eq_sum_range (fun j => glueLayer F A ω j x z),
      Finset.sum_congr rfl fun j _ => layers_apply F A ω j x z, ← Finset.mul_sum,
      ← Complex.ofReal_sum,
      Finset.sum_congr rfl fun j _ => layers_sum F A ω j (hs j) x z, Finset.sum_sub_distrib]
    have e : (∑ j ∈ Finset.range (F.N + 1),
        if x = z then F.sig j * A.dv F natD ω j x else 0) =
        if x = z then ∑ j ∈ Finset.range (F.N + 1), F.sig j * A.dv F natD ω j x else 0 := by
      split_ifs
      · rfl
      · exact Finset.sum_const_zero
    rw [e]
  have hfield := layers_field F hk hγ hY0 A ω x
  have hres : residSum (fun j : Fin (F.N + 1) => glueLayer F A ω j) 0 x z =
      ∑ j : Fin (F.N + 1), glueLayer F A ω j x z := by
    unfold residSum
    rw [Matrix.add_apply, Matrix.sum_apply, diagonal_apply]
    split_ifs
    · rw [Pi.zero_apply, Complex.ofReal_zero, add_zero]
    · rw [add_zero]
  rw [Asg.host, host_ref_apply, Matrix.smul_apply, Matrix.sub_apply, respHam', Matrix.add_apply,
    Matrix.sub_apply, hres, hsum, diagonal_apply, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul, smul_eq_mul]
  by_cases h : x = z
  · subst h
    simp only [ite_true]
    have hc := congrArg Complex.ofReal hfield
    push_cast at hc ⊢
    linear_combination (Yo : ℂ) * hc
  · simp only [h, ite_false]
    push_cast
    ring

/-- The signed sum of all layers is the signed sum on the unmarked tiles plus the real diagonal of
the marked tiles, §32.3 [sub:admission-4]. -/
theorem glue_split (hk : 4 ≤ k) {F : Fr n} {A : Asg L k np n (GridSpace (Site L) n Ωs) κ Empty}
    {mk : Finset (Tl k)} {σ : Type} [Fintype σ] {hs : Tl k → σ → Hist np n κ}
    {ω : GridSpace (Site L) n Ωs} (hA : MaskRule F A mk hs ω) :
    residSum (fun j : Fin (F.N + 1) => glueLayer F A ω j) 0 =
      residSum (fun j : Fin (F.N + 1) => maskLayer F A mk ω j) (glueDiag F A mk ω) := by
  have _ := hk
  classical
  ext x z
  unfold residSum
  rw [Matrix.add_apply, Matrix.add_apply, Matrix.sum_apply, Matrix.sum_apply, diagonal_apply,
    diagonal_apply]
  have h0 : (if x = z then (((0 : Site L → ℝ) x : ℝ) : ℂ) else 0) = 0 := by
    rw [Pi.zero_apply, Complex.ofReal_zero, ite_self]
  rw [h0, add_zero]
  by_cases hx : ∃ a ∈ mk, InTile L k a x
  · have hm : ∀ j : Fin (F.N + 1), maskLayer F A mk ω j x z = 0 := fun j => by
      unfold maskLayer
      rw [of_apply]
      exact ite_eq_left hx
    rw [Finset.sum_eq_zero fun j _ => hm j, zero_add]
    obtain ⟨a, ha, hax⟩ := hx
    by_cases hxz : x = z
    · subst hxz
      rw [ite_eq_left rfl]
      unfold glueDiag
      rw [ite_eq_left (⟨a, ha, hax⟩ : ∃ a ∈ mk, InTile L k a x),
        Fin.sum_univ_eq_sum_range (fun j => glueLayer F A ω j x x),
        Finset.sum_congr rfl fun j _ => layers_apply F A ω j x x, ← Finset.mul_sum,
        Complex.ofReal_mul, Complex.ofReal_sum]
    · rw [ite_eq_right hxz]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [layers_apply, hA.marked j (Nat.lt_succ_iff.1 j.isLt) a ha x hax hxz,
        Complex.ofReal_zero, mul_zero]
  · have hm : ∀ j : Fin (F.N + 1), maskLayer F A mk ω j x z = glueLayer F A ω j x z := fun j => by
      unfold maskLayer
      rw [of_apply]
      exact ite_eq_right hx
    have hd : glueDiag F A mk ω x = 0 := by
      unfold glueDiag
      exact ite_eq_right hx
    rw [hd, Complex.ofReal_zero, ite_self, add_zero]
    exact Finset.sum_congr rfl fun j _ => (hm j).symm

/-! ### The form of the layers -/

/-- The rank of a multiple of a real matrix read over `ℂ` is at most its rank. -/
private theorem layers_rank_map {ι : Type*} [Finite ι] (c : ℂ)
    (M : Matrix ι ι ℝ) : (c • M.map Complex.ofReal).rank ≤ M.rank := by
  have := Fintype.ofFinite ι
  classical
  obtain ⟨W, hW⟩ : ∃ W : Submodule ℝ (ι → ℝ), W = LinearMap.range M.mulVecLin := ⟨_, rfl⟩
  have hr : M.rank = Module.finrank ℝ W := by rw [hW, Matrix.finrank_range_mulVecLin]
  have b := Module.finBasis ℝ W
  have hmem : ∀ j, M.col j ∈ W := fun j => by
    rw [hW]
    exact ⟨Pi.single j 1, by rw [Matrix.mulVecLin_apply, Matrix.mulVec_single_one]⟩
  obtain ⟨B, hB⟩ : ∃ B : Matrix ι (Fin (Module.finrank ℝ W)) ℝ,
      B = of fun i t => (b t : ι → ℝ) i := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C : Matrix (Fin (Module.finrank ℝ W)) ι ℝ,
      C = of fun t j => b.repr ⟨M.col j, hmem j⟩ t := ⟨_, rfl⟩
  have hBC : M = B * C := by
    ext i j
    have h := congrArg (fun w : W => (w : ι → ℝ) i) (b.sum_repr ⟨M.col j, hmem j⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, Matrix.col_apply] at h
    rw [Matrix.mul_apply, ← h]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [hB, hC, of_apply, of_apply, mul_comm]
  have e : c • M.map Complex.ofReal =
      (c • B.map Complex.ofReal) * C.map Complex.ofReal := by
    have hmap : M.map Complex.ofReal = B.map Complex.ofReal * C.map Complex.ofReal := by
      conv_lhs => rw [hBC]
      exact Matrix.map_mul (f := Complex.ofRealHom)
    rw [hmap, Matrix.smul_mul]
  rw [e, hr]
  refine (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_le_card_width _).trans ?_)
  rw [Fintype.card_fin]

/-- The rank of a sum is at most the sum of the ranks. -/
private theorem layers_rank_sum {ι τ : Type*} [Finite ι] (s : Finset τ)
    (M : τ → Matrix ι ι ℂ) : (∑ t ∈ s, M t).rank ≤ ∑ t ∈ s, (M t).rank := by
  have := Fintype.ofFinite ι
  classical
  have hadd : ∀ A B : Matrix ι ι ℂ, (A + B).rank ≤ A.rank + B.rank := fun A B => by
    rw [← Matrix.finrank_range_mulVecLin, ← Matrix.finrank_range_mulVecLin,
      ← Matrix.finrank_range_mulVecLin]
    refine (Submodule.finrank_mono ?_).trans (Submodule.finrank_add_le_finrank_add_finrank _ _)
    rintro _ ⟨v, rfl⟩
    rw [Matrix.mulVecLin_add]
    exact Submodule.add_mem_sup ⟨v, rfl⟩ ⟨v, rfl⟩
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Matrix.rank_zero]; exact Nat.zero_le _
  | insert t s ht ih =>
    rw [Finset.sum_insert ht, Finset.sum_insert ht]
    exact (hadd _ _).trans (Nat.add_le_add_left ih _)

/-- A real symmetric matrix of operator norm at most `δ` read over `ℂ`, times a real factor. -/
private theorem layers_norm_map {ι : Type*} [Fintype ι] {R : Matrix ι ι ℝ} {δ c : ℝ}
    (hR : SymOpLe R δ) (v : ι → ℂ) :
    ∑ x, ‖(c : ℂ) * (R.map Complex.ofReal *ᵥ v) x‖ ^ 2 ≤ (c * δ) ^ 2 * ∑ x, ‖v x‖ ^ 2 := by
  have hn : ∀ w : ℂ, ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := fun w => by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  have hre : ∀ x, ((R.map Complex.ofReal *ᵥ v) x).re = (R *ᵥ fun y => (v y).re) x := fun x => by
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Complex.re_sum, Complex.re_ofReal_mul]
  have him : ∀ x, ((R.map Complex.ofReal *ᵥ v) x).im = (R *ᵥ fun y => (v y).im) x := fun x => by
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Complex.im_sum, Complex.im_ofReal_mul]
  have h1 := hR.2 fun y => (v y).re
  have h2 := hR.2 fun y => (v y).im
  have e1 : ∑ x, ‖(c : ℂ) * (R.map Complex.ofReal *ᵥ v) x‖ ^ 2 =
      c ^ 2 * ((∑ x, (R *ᵥ fun y => (v y).re) x ^ 2) +
        (∑ x, (R *ᵥ fun y => (v y).im) x ^ 2)) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, hn, hre, him]
  have e2 : ∑ x, ‖v x‖ ^ 2 = (∑ x, (v x).re ^ 2) + (∑ x, (v x).im ^ 2) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => hn _
  rw [e1, e2, mul_pow, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg c)
  rw [mul_add]
  exact add_le_add h1 h2

/-- The layers of the unmarked tiles have the form of the residual of Lemma 21 [lem:warm-lift]: at
most `61 log u + 2` layers, blocks of rank at most `u²` and norm at most `h²u^{15}`, cells of scaled
diameter at most `32u^{31}`, and at most `16` cells in a unit square. All powers are at most `64`,
for every mesh. -/
theorem glue_layers (CP C₁ L₀ : ℝ) (m₀ : ℕ) (hCP : 0 < CP) (hC₁ : 0 < C₁) (hL : 1 ≤ L₀) :
    ∃ u₀ : ℝ, 1 ≤ u₀ ∧ ∀ (u γ h : ℝ), u₀ ≤ u → 0 < h → h ^ 2 = u * γ →
    ∀ (n L k np : ℕ) [NeZero L] [NeZero np] (Ωs : Fin (n + 1) → Type) [∀ i, MeasurableSpace (Ωs i)]
      (σ : Type) [Fintype σ] (F : Fr n), 1 ≤ Fintype.card σ → Fintype.card σ ≤ m₀ → 4 ≤ k →
    2 * k ≤ L → np = 6 * Host.tileLen L k → GlueFrame u γ L₀ F →
    ∀ (Cc : ℝ) (cg : ℕ → CellGrid L) (cH : ℕ → Site L → Site L ⊕ Site np)
      (cP : ℕ → Tl k → Site np → Site L ⊕ Site np),
    GlueCells L k np Cc F.N (fun j => Real.sqrt (u / (F.bet j * F.m.im))) cg cH cP →
    ∀ (A : Asg L k np n (GridSpace (Site L) n Ωs) (Site L ⊕ Site np) Empty) (mk : Finset (Tl k))
      (hs : Tl k → σ → Hist np n (Site L ⊕ Site np)) (ω : GridSpace (Site L) n Ωs),
    MaskRule F A mk hs ω → (∀ j, A.c.cell j = cH j) → StatesOk u γ u CP C₁ F hs →
    (∀ j ≤ F.N, ∀ a ∉ mk, tcost L k (A.dv F natD ω j) a ≤ u ^ (1.9 : ℝ)) →
      SignedLayers h (u ^ (64 : ℝ)) (fun j : Fin (F.N + 1) => cg j)
        fun j : Fin (F.N + 1) => maskLayer F A mk ω j := by
  obtain ⟨u₁, -, H1⟩ := cell_residual CP C₁ L₀ m₀ hCP hC₁ hL
  obtain ⟨u₂, -, H2⟩ := frame_ok L₀ hL
  refine ⟨max 64 (max u₁ u₂), le_trans (by norm_num) (le_max_left _ _), ?_⟩
  intro u γ h hu hh hsq n L k np _ _ Ωs _ σ _ F hσ1 hσm hk hkL hnp hF Cc cg cH cP hcells A mk hs ω
    hMR hcell hSO hcost
  classical
  have hu64 : 64 ≤ u := (le_max_left _ _).trans hu
  have gu1 : u₁ ≤ u := (le_max_left _ _).trans ((le_max_right _ _).trans hu)
  have gu2 : u₂ ≤ u := (le_max_right _ _).trans ((le_max_right _ _).trans hu)
  have hu1 : 1 ≤ u := by linarith
  have hu0 : 0 < u := by linarith
  obtain ⟨-, hNle, hstage⟩ := H2 u γ n F gu2 hF
  obtain ⟨hγ, -, -⟩ := hF.var
  obtain ⟨hY1, hY2⟩ := hF.root
  have hY0 : 0 < F.m.im := by linarith
  have eK : u ^ (64 : ℝ) = u ^ 64 := by
    rw [← Real.rpow_natCast]
    norm_num
  rw [eK]
  have hK1 : (1 : ℝ) ≤ u ^ 64 := one_le_pow₀ hu1
  have huK : u ≤ u ^ 64 := le_self_pow₀ hu1 (by norm_num)
  have hcm : ∀ j, CellMatch L k np (A.c.cell j) fun a => (A.cp a).cell j := hMR.sum.win.cells
  -- the marked sites are a union of cells
  have hmk : ∀ j x z, A.c.cell j x = A.c.cell j z →
      ((∃ a ∈ mk, InTile L k a x) ↔ ∃ a ∈ mk, InTile L k a z) := by
    intro j x z hxz
    exact ⟨fun ⟨a, ha, hax⟩ => ⟨a, ha, (hcm j).1 x z hxz a hax⟩,
      fun ⟨a, ha, haz⟩ => ⟨a, ha, (hcm j).1 z x hxz.symm a haz⟩⟩
  have htile : ∀ x : Site L, ∃ a : Tl k, InTile L k a x := fun x =>
    ⟨(⟨Host.tileOf L k x.1, (Host.tileOf_spec (by omega : 1 ≤ k) x.1).1⟩,
      ⟨Host.tileOf L k x.2, (Host.tileOf_spec (by omega : 1 ≤ k) x.2).1⟩), rfl, rfl⟩
  -- the residual of an unmarked cell
  have hR : ∀ j ≤ F.N, ∀ x : Site L, (¬ ∃ a ∈ mk, InTile L k a x) →
      (A.res F natD ω j (A.c.cell j x)).IsSymm ∧
        ((A.res F natD ω j (A.c.cell j x)).rank : ℝ) ≤ u ^ 2 ∧
        SymOpLe (A.res F natD ω j (A.c.cell j x)) (F.bet j * u ^ 15) := by
    intro j hj x hx
    obtain ⟨a, hax⟩ := htile x
    have ha : a ∉ mk := fun ha => hx ⟨a, ha, hax⟩
    have R := H1 u γ gu1 n L k np Ωs (Site L ⊕ Site np) σ F hσ1 hσm hk hkL hnp hF A mk hs ω hMR
      hSO j hj a ha x hax
    obtain ⟨r1, -, -, -, r5, -⟩ := R
    have hb : ∑ z, cut (A.c.cell j) (A.c.cell j x) (A.dv F natD ω j) z ^ 2 ≤
        tcost L k (A.dv F natD ω j) a := by
      unfold tcost
      rw [Finset.sum_filter]
      refine Finset.sum_le_sum fun z _ => ?_
      unfold cut
      by_cases h1 : A.c.cell j z = A.c.cell j x
      · rw [ite_eq_left h1, ite_eq_left ((hcm j).1 x z h1.symm a hax)]
      · rw [ite_eq_right h1]
        split_ifs
        · rw [zero_pow two_ne_zero]
          exact sq_nonneg _
        · rw [zero_pow two_ne_zero]
    exact ⟨r1, r5 (hb.trans (hcost j hj a ha))⟩
  -- a layer by entries
  have hD : ∀ (j : ℕ) (x z : Site L), maskLayer F A mk ω j x z =
      if ∃ a ∈ mk, InTile L k a x then 0 else
        ((F.m.im⁻¹ : ℝ) : ℂ) * ((A.res F natD ω j (A.c.cell j x) x z : ℝ) : ℂ) := by
    intro j x z
    unfold maskLayer
    rw [of_apply, layers_apply]
  have hD0 : ∀ (j : ℕ) (x z : Site L), A.c.cell j x ≠ A.c.cell j z →
      maskLayer F A mk ω j x z = 0 := by
    intro j x z hxz
    unfold maskLayer
    rw [of_apply, layers_zero F A ω j hxz, ite_self]
  have hcg : ∀ (j : ℕ) (x z : Site L), A.c.cell j x = A.c.cell j z ↔
      (cg j).cell x = (cg j).cell z := by
    intro j x z
    rw [hcell j]
    exact hcells.grid j x z
  -- the length of a join
  have hlen : ∀ j ≤ F.N, (h * Real.sqrt (u / (F.bet j * F.m.im)) ≤ u ^ 64) ∧
      1 ≤ h * Real.sqrt (u / (F.bet j * F.m.im)) := by
    intro j hj
    obtain ⟨-, -, hb0, hb2, hb1⟩ := hstage j hj
    have hbY : 0 < F.bet j * F.m.im := mul_pos hb0 hY0
    have esq : (h * Real.sqrt (u / (F.bet j * F.m.im))) ^ 2 =
        u ^ 2 * γ / (F.bet j * F.m.im) := by
      rw [mul_pow, hsq, Real.sq_sqrt (div_nonneg hu0.le hbY.le)]
      ring
    have h0 : 0 ≤ h * Real.sqrt (u / (F.bet j * F.m.im)) := mul_nonneg hh.le (Real.sqrt_nonneg _)
    constructor
    · refine (sq_le_sq₀ h0 (by positivity)).1 ?_
      rw [esq, div_le_iff₀ hbY]
      have e60 : u ^ (-(60 : ℝ)) * u ^ 60 = 1 := by
        rw [← Real.rpow_natCast u 60, ← Real.rpow_add hu0]
        norm_num
      have h1 : γ ≤ F.bet j * F.m.im * (512 * u ^ 60) := by
        have h2 : F.m.im ^ 2 * γ * u ^ (-(60 : ℝ)) * F.m.im * (512 * u ^ 60) =
            512 * F.m.im ^ 3 * γ := by
          linear_combination (512 * F.m.im ^ 3 * γ) * e60
        have h3 : (1 : ℝ) ≤ 512 * F.m.im ^ 3 := by
          have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 8) hY1 3
          norm_num at this
          linarith
        calc γ ≤ 512 * F.m.im ^ 3 * γ := le_mul_of_one_le_left hγ.le h3
          _ = F.m.im ^ 2 * γ * u ^ (-(60 : ℝ)) * F.m.im * (512 * u ^ 60) := h2.symm
          _ ≤ F.bet j * F.m.im * (512 * u ^ 60) := by gcongr
      have h4 : (512 : ℝ) ≤ u ^ 66 :=
        le_trans (by norm_num : (512 : ℝ) ≤ 64 ^ 66) (pow_le_pow_left₀ (by norm_num) hu64 66)
      calc u ^ 2 * γ ≤ u ^ 2 * (F.bet j * F.m.im * (512 * u ^ 60)) := by gcongr
        _ = 512 * u ^ 62 * (F.bet j * F.m.im) := by ring
        _ ≤ u ^ 66 * u ^ 62 * (F.bet j * F.m.im) := by gcongr
        _ = (u ^ 64) ^ 2 * (F.bet j * F.m.im) := by ring
    · refine (one_le_sq_iff₀ h0).1 ?_
      rw [esq, one_le_div hbY]
      have h1 : F.bet j * F.m.im ≤ γ := by
        have h2 : F.m.im ^ 3 ≤ 1 := pow_le_one₀ hY0.le (by linarith)
        calc F.bet j * F.m.im ≤ F.m.im ^ 2 * γ * F.m.im :=
              mul_le_mul_of_nonneg_right hb2 hY0.le
          _ = F.m.im ^ 3 * γ := by ring
          _ ≤ γ := mul_le_of_le_one_left hγ.le h2
      exact h1.trans (le_mul_of_one_le_left hγ.le (one_le_pow₀ hu1))
  refine ⟨hK1, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h1 := Real.log_le_self hu0.le
    have h2 : 63 * u ≤ u ^ 2 := by nlinarith
    have h3 : u ^ 2 ≤ u ^ 64 := pow_le_pow_right₀ hu1 (by norm_num)
    push_cast
    linarith
  · intro j
    have hj : (j : ℕ) ≤ F.N := Nat.lt_succ_iff.1 j.isLt
    have hsym : ∀ x z, maskLayer F A mk ω j z x = maskLayer F A mk ω j x z := by
      intro x z
      by_cases hxz : A.c.cell j x = A.c.cell j z
      · rw [hD, hD, ← hxz]
        by_cases hx : ∃ a ∈ mk, InTile L k a x
        · rw [ite_eq_left hx, ite_eq_left ((hmk j x z hxz).1 hx)]
        · rw [ite_eq_right hx, ite_eq_right (mt (hmk j x z hxz).2 hx),
            (hR j hj x hx).1.apply x z]
      · rw [hD0 _ _ _ hxz, hD0 _ _ _ (Ne.symm hxz)]
    have him : ∀ x z, (maskLayer F A mk ω j x z).im = 0 := by
      intro x z
      rw [hD]
      split_ifs
      · exact Complex.zero_im
      · rw [← Complex.ofReal_mul, Complex.ofReal_im]
    refine ⟨Matrix.IsHermitian.ext fun x z => ?_, him⟩
    rw [hsym, Complex.star_def, Complex.conj_eq_iff_im]
    exact him x z
  · intro j x z hxz
    exact hD0 _ _ _ fun h' => hxz ((hcg j x z).1 h')
  · intro j v
    have hj : (j : ℕ) ≤ F.N := Nat.lt_succ_iff.1 j.isLt
    obtain ⟨-, -, hb0, hb2, -⟩ := hstage j hj
    have hsqv : ∀ q : Site L ⊕ Site np, 0 ≤ ∑ x, ‖if A.c.cell j x = q then v x else 0‖ ^ 2 :=
      fun q => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hblock : ∀ q ∈ Finset.univ.image (A.c.cell j),
        ∑ x ∈ Finset.univ.filter (fun x => A.c.cell j x = q),
            ‖(maskLayer F A mk ω j *ᵥ v) x‖ ^ 2 ≤
          (F.m.im⁻¹ * (F.bet j * u ^ 15)) ^ 2 *
            ∑ x, ‖if A.c.cell j x = q then v x else 0‖ ^ 2 := by
      intro q hq
      obtain ⟨x₀, -, rfl⟩ := Finset.mem_image.1 hq
      have hv : ∀ x, A.c.cell j x = A.c.cell j x₀ → (maskLayer F A mk ω j *ᵥ v) x =
          if ∃ a ∈ mk, InTile L k a x₀ then 0 else
            ((F.m.im⁻¹ : ℝ) : ℂ) * ((A.res F natD ω j (A.c.cell j x₀)).map Complex.ofReal *ᵥ
              fun z => if A.c.cell j z = A.c.cell j x₀ then v z else 0) x := by
        intro x hx
        simp only [Matrix.mulVec, dotProduct, hD, hx]
        by_cases hm : ∃ a ∈ mk, InTile L k a x₀
        · rw [ite_eq_left hm]
          refine Finset.sum_eq_zero fun z _ => ?_
          rw [ite_eq_left ((hmk j x x₀ hx).2 hm), zero_mul]
        · rw [ite_eq_right hm, Finset.mul_sum]
          refine Finset.sum_congr rfl fun z _ => ?_
          rw [ite_eq_right (mt (hmk j x x₀ hx).1 hm), Matrix.map_apply, mul_assoc]
          by_cases hz : A.c.cell j z = A.c.cell j x₀
          · rw [ite_eq_left hz]
          · have h0 : A.res F natD ω j (A.c.cell j x₀) x z = 0 := by
              by_contra h'
              exact hz (layers_res_supp F A ω j _ h').2
            rw [h0, Complex.ofReal_zero, zero_mul, zero_mul]
      by_cases hm : ∃ a ∈ mk, InTile L k a x₀
      · rw [Finset.sum_eq_zero fun x hx => by
          rw [hv x (Finset.mem_filter.1 hx).2, ite_eq_left hm, norm_zero, zero_pow two_ne_zero]]
        exact mul_nonneg (sq_nonneg _) (hsqv _)
      · rw [Finset.sum_congr rfl fun x hx => by
          rw [hv x (Finset.mem_filter.1 hx).2, ite_eq_right hm]]
        exact (Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _).trans
          (layers_norm_map (hR j hj x₀ hm).2.2 _)
    have hsplit : ∑ q ∈ Finset.univ.image (A.c.cell j),
        ∑ x, ‖if A.c.cell j x = q then v x else 0‖ ^ 2 = ∑ x, ‖v x‖ ^ 2 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      refine (Finset.sum_eq_single_of_mem (A.c.cell j x)
        (Finset.mem_image_of_mem _ (Finset.mem_univ x)) fun q _ hq => ?_).trans ?_
      · rw [ite_eq_right (Ne.symm hq), norm_zero, zero_pow two_ne_zero]
      · rw [ite_eq_left rfl]
    have hbound : F.m.im⁻¹ * (F.bet j * u ^ 15) ≤ u ^ 64 * h ^ 2 := by
      have h1 : F.m.im⁻¹ * F.bet j ≤ γ := by
        rw [inv_mul_le_iff₀ hY0]
        refine hb2.trans ?_
        rw [sq, mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ hY0.le
        exact mul_le_of_le_one_left hγ.le (by linarith)
      calc F.m.im⁻¹ * (F.bet j * u ^ 15) = F.m.im⁻¹ * F.bet j * u ^ 15 := by ring
        _ ≤ γ * u ^ 15 := by gcongr
        _ ≤ γ * u ^ 65 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hu1 (by norm_num)) hγ.le
        _ = u ^ 64 * h ^ 2 := by rw [hsq]; ring
    have h0 : 0 ≤ F.m.im⁻¹ * (F.bet j * u ^ 15) :=
      mul_nonneg (inv_nonneg.2 hY0.le) (mul_nonneg hb0.le (pow_nonneg hu0.le _))
    rw [← Finset.sum_fiberwise_of_maps_to (g := A.c.cell j)
      (t := Finset.univ.image (A.c.cell j))
      fun x _ => Finset.mem_image_of_mem _ (Finset.mem_univ x)]
    refine (Finset.sum_le_sum hblock).trans ?_
    rw [← Finset.mul_sum, hsplit]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h0 hbound 2)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  · intro j I
    have hj : (j : ℕ) ≤ F.N := Nat.lt_succ_iff.1 j.isLt
    have hzero : ∀ M : Matrix (Site L) (Site L) ℂ, M = 0 → (M.rank : ℝ) ≤ u ^ 64 := by
      intro M hM
      rw [hM, Matrix.rank_zero, Nat.cast_zero]
      exact pow_nonneg hu0.le _
    by_cases hI : ∃ x₀, (cg j).cell x₀ = I ∧ ¬ ∃ a ∈ mk, InTile L k a x₀
    · obtain ⟨x₀, hx₀, hm⟩ := hI
      have e : (Matrix.of fun x y => if (cg j).cell x = I then maskLayer F A mk ω j x y else 0) =
          ((F.m.im⁻¹ : ℝ) : ℂ) • (A.res F natD ω j (A.c.cell j x₀)).map Complex.ofReal := by
        ext x y
        rw [of_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
        by_cases hx : (cg j).cell x = I
        · have hq : A.c.cell j x = A.c.cell j x₀ := (hcg j x x₀).2 (hx.trans hx₀.symm)
          rw [ite_eq_left hx, hD, ite_eq_right (mt (hmk j x x₀ hq).1 hm), hq]
        · have h0 : A.res F natD ω j (A.c.cell j x₀) x y = 0 := by
            by_contra h'
            exact hx (((hcg j x x₀).1 (layers_res_supp F A ω j _ h').1).trans hx₀)
          rw [ite_eq_right hx, h0, Complex.ofReal_zero, mul_zero]
      rw [e]
      refine (Nat.cast_le.2 (layers_rank_map _ _)).trans ((hR j hj x₀ hm).2.1.trans ?_)
      exact pow_le_pow_right₀ hu1 (by norm_num)
    · refine hzero _ (Matrix.ext fun x y => ?_)
      rw [of_apply, Matrix.zero_apply]
      split_ifs with hx
      · have hm : ∃ a ∈ mk, InTile L k a x := by
          by_contra h'
          exact hI ⟨x, hx, h'⟩
        rw [hD, ite_eq_left hm]
      · rfl
  · intro j x y hxy
    have hj : (j : ℕ) ≤ F.N := Nat.lt_succ_iff.1 j.isLt
    exact (mul_le_mul_of_nonneg_left (cells_diam (hcells.size j hj) hxy) hh.le).trans (hlen j hj).1
  · intro j x m hm hml hhm
    have hj : (j : ℕ) ≤ F.N := Nat.lt_succ_iff.1 j.isLt
    have hmle : (m : ℝ) ≤ Real.sqrt (u / (F.bet j * F.m.im)) :=
      le_of_mul_le_mul_left (hhm.trans (hlen j hj).2) hh
    refine (Nat.cast_le.2 (cells_meet (hcells.size j hj) x m hm hml hmle)).trans ?_
    push_cast
    linarith

/-- The link of the blocks and the costs, (25.3) [eq:G97] and (32.2) [eq:L7], for the cost `b` of
the stage `j` on the tile `a`: a layer has no entry between two tiles and none on a marked tile. Its
part on a tile vanishes for `b ≤ u^{.00014}`, and its rank is at most `u^{−.00018}b` for
`b ≤ u^{.99}`, at most `𝔟^{.000016}b` for every `b`, and at most `𝔟^{−.00018}b` for
`b ≤ u𝔟^{−.0105}`. -/
theorem glue_tiles_rank (CP C₁ L₀ : ℝ) (m₀ : ℕ) (hCP : 0 < CP) (hC₁ : 0 < C₁) (hL : 1 ≤ L₀) :
    ∃ u₀ : ℝ, 1 ≤ u₀ ∧ ∀ (u γ : ℝ), u₀ ≤ u →
    ∀ (n L k np : ℕ) [NeZero L] [NeZero np] (Ωs : Fin (n + 1) → Type) [∀ i, MeasurableSpace (Ωs i)]
      (κ σ : Type) [Fintype σ] (F : Fr n), 1 ≤ Fintype.card σ → Fintype.card σ ≤ m₀ → 4 ≤ k →
    2 * k ≤ L → np = 6 * Host.tileLen L k → GlueFrame u γ L₀ F →
    ∀ (A : Asg L k np n (GridSpace (Site L) n Ωs) κ Empty) (mk : Finset (Tl k))
      (hs : Tl k → σ → Hist np n κ) (ω : GridSpace (Site L) n Ωs), MaskRule F A mk hs ω →
    StatesOk u γ u CP C₁ F hs → ∀ j ≤ F.N,
      (∀ x z, maskLayer F A mk ω j x z ≠ 0 → ∃ a ∉ mk, InTile L k a x ∧ InTile L k a z) ∧
      ∀ a : Tl k, let b := tcost L k (A.dv F natD ω j) a
        let r := ((tilePart k (maskLayer F A mk ω j) a).rank : ℝ)
        (b ≤ u ^ (0.00014 : ℝ) → tilePart k (maskLayer F A mk ω j) a = 0) ∧
        (b ≤ u ^ (0.99 : ℝ) → r ≤ u ^ (-(0.00018 : ℝ)) * b) ∧
        (StatesOk u γ F.𝔟 CP C₁ F hs → r ≤ F.𝔟 ^ (0.000016 : ℝ) * b ∧
          (b ≤ u * F.𝔟 ^ (-(0.0105 : ℝ)) → r ≤ F.𝔟 ^ (-(0.00018 : ℝ)) * b)) := by
  obtain ⟨u₁, h1, H1⟩ := cell_residual CP C₁ L₀ m₀ hCP hC₁ hL
  refine ⟨u₁, h1, ?_⟩
  intro u γ hu n L k np _ _ Ωs _ κ σ _ F hσ1 hσm hk hkL hnp hF A mk hs ω hMR hSO j hj
  classical
  have hu0 : 0 < u := by linarith
  have h𝔟0 : 0 ≤ F.𝔟 := by
    rw [hF.base, glueBase]
    exact Real.rpow_nonneg hu0.le _
  have hcm := hMR.sum.win.cells j
  have htile : ∀ x : Site L, ∃ a : Tl k, InTile L k a x := fun x =>
    ⟨(⟨Host.tileOf L k x.1, (Host.tileOf_spec (by omega : 1 ≤ k) x.1).1⟩,
      ⟨Host.tileOf L k x.2, (Host.tileOf_spec (by omega : 1 ≤ k) x.2).1⟩), rfl, rfl⟩
  have huniq : ∀ (a a' : Tl k) (x : Site L), InTile L k a x → InTile L k a' x → a = a' :=
    fun a a' x h h' => Prod.ext (Fin.ext (h.1.symm.trans h'.1)) (Fin.ext (h.2.symm.trans h'.2))
  refine ⟨fun x z h => ?_, fun a => ?_⟩
  · unfold maskLayer at h
    rw [of_apply] at h
    split_ifs at h with hx
    · exact absurd rfl h
    · obtain ⟨a, hax⟩ := htile x
      have hxz : A.c.cell j x = A.c.cell j z := by
        by_contra h'
        exact h (layers_zero F A ω j h')
      exact ⟨a, fun ha => hx ⟨a, ha, hax⟩, hax, hcm.1 x z hxz a hax⟩
  intro b r
  have hb0 : 0 ≤ b := by
    unfold b tcost
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  by_cases ha : a ∈ mk
  · have h0 : tilePart k (maskLayer F A mk ω j) a = 0 := by
      ext x z
      unfold tilePart maskLayer
      rw [of_apply, of_apply, Matrix.zero_apply]
      split_ifs with h h'
      · rfl
      · exact absurd ⟨a, ha, h.1⟩ h'
      · rfl
    have hr : r = 0 := by
      unfold r
      rw [h0, Matrix.rank_zero, Nat.cast_zero]
    rw [hr]
    exact ⟨fun _ => h0, fun _ => mul_nonneg (Real.rpow_nonneg hu0.le _) hb0,
      fun _ => ⟨mul_nonneg (Real.rpow_nonneg h𝔟0 _) hb0,
        fun _ => mul_nonneg (Real.rpow_nonneg h𝔟0 _) hb0⟩⟩
  -- the cells of an unmarked tile
  obtain ⟨T, hT⟩ : ∃ T : Finset (Site L), T = Finset.univ.filter (InTile L k a) := ⟨_, rfl⟩
  have hmemT : ∀ x, x ∈ T ↔ InTile L k a x := fun x => by
    rw [hT, Finset.mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : Finset κ, Q = T.image (A.c.cell j) := ⟨_, rfl⟩
  obtain ⟨bq, hbq⟩ : ∃ bq : κ → ℝ,
      bq = fun q => ∑ z, cut (A.c.cell j) q (A.dv F natD ω j) z ^ 2 := ⟨_, rfl⟩
  have hbq0 : ∀ q, 0 ≤ bq q := fun q => by
    rw [hbq]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hQT : ∀ q ∈ Q, ∀ y, A.c.cell j y = q → InTile L k a y := by
    intro q hq y hy
    rw [hQ, Finset.mem_image] at hq
    obtain ⟨x, hx, rfl⟩ := hq
    exact hcm.1 x y hy.symm a ((hmemT x).1 hx)
  -- the costs of the cells add up to the cost of the tile
  have hsum : ∑ q ∈ Q, bq q = b := by
    have e : ∀ q ∈ Q, bq q =
        ∑ z ∈ T.filter (fun z => A.c.cell j z = q), A.dv F natD ω j z ^ 2 := by
      intro q hq
      have eS : T.filter (fun z => A.c.cell j z = q) =
          Finset.univ.filter (fun z => A.c.cell j z = q) := by
        ext z
        rw [Finset.mem_filter, Finset.mem_filter]
        exact ⟨fun h => ⟨Finset.mem_univ _, h.2⟩,
          fun h => ⟨(hmemT z).2 (hQT q hq z h.2), h.2⟩⟩
      rw [eS, Finset.sum_filter, hbq]
      refine Finset.sum_congr rfl fun z _ => ?_
      unfold cut
      split_ifs
      · rfl
      · exact zero_pow two_ne_zero
    rw [Finset.sum_congr rfl e, Finset.sum_fiberwise_of_maps_to (g := A.c.cell j) (t := Q)
      (fun z hz => by rw [hQ]; exact Finset.mem_image_of_mem _ hz)]
    unfold b tcost
    exact Finset.sum_congr (by rw [hT]) fun _ _ => rfl
  have hle : ∀ q ∈ Q, bq q ≤ b := fun q hq =>
    hsum ▸ Finset.single_le_sum (fun q _ => hbq0 q) hq
  -- the rows of each cell
  have hrow : ∀ q ∈ Q, (bq q ≤ u ^ (0.00014 : ℝ) → A.res F natD ω j q = 0) ∧
      (bq q ≤ u ^ (0.99 : ℝ) → ((A.res F natD ω j q).rank : ℝ) ≤
        u ^ (-(0.00018 : ℝ)) * bq q) ∧
      (StatesOk u γ F.𝔟 CP C₁ F hs →
        ((A.res F natD ω j q).rank : ℝ) ≤ F.𝔟 ^ (0.000016 : ℝ) * bq q ∧
          (bq q ≤ u * F.𝔟 ^ (-(0.0105 : ℝ)) →
            ((A.res F natD ω j q).rank : ℝ) ≤ F.𝔟 ^ (-(0.00018 : ℝ)) * bq q)) := by
    intro q hq
    have hq' := hq
    rw [hQ, Finset.mem_image] at hq'
    obtain ⟨x, hx, rfl⟩ := hq'
    have R := H1 u γ hu n L k np Ωs κ σ F hσ1 hσm hk hkL hnp hF A mk hs ω hMR hSO j hj a ha x
      ((hmemT x).1 hx)
    obtain ⟨-, -, r3, r4, -, r6⟩ := R
    rw [hbq]
    exact ⟨r3, r4, r6⟩
  have hsupp : ∀ (q : κ) (x z : Site L), A.res F natD ω j q x z ≠ 0 →
      A.c.cell j x = q ∧ A.c.cell j z = q := fun q x z h => layers_res_supp F A ω j q h
  have htp : tilePart k (maskLayer F A mk ω j) a =
      ∑ q ∈ Q, ((F.m.im⁻¹ : ℝ) : ℂ) • (A.res F natD ω j q).map Complex.ofReal := by
    ext x z
    rw [Matrix.sum_apply]
    simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
    unfold tilePart maskLayer
    rw [of_apply]
    by_cases h : InTile L k a x ∧ InTile L k a z
    · have hm : ¬ ∃ a' ∈ mk, InTile L k a' x := fun ⟨a', ha', h'⟩ =>
        ha (huniq a a' x h.1 h' ▸ ha')
      rw [ite_eq_left h, of_apply, ite_eq_right hm, layers_apply]
      symm
      refine Finset.sum_eq_single_of_mem (A.c.cell j x)
        (by rw [hQ]; exact Finset.mem_image_of_mem _ ((hmemT x).2 h.1)) fun q _ hq => ?_
      have h0 : A.res F natD ω j q x z = 0 := by
        by_contra h'
        exact hq (hsupp q x z h').1.symm
      rw [h0, Complex.ofReal_zero, mul_zero]
    · rw [ite_eq_right h]
      symm
      refine Finset.sum_eq_zero fun q hq => ?_
      have h0 : A.res F natD ω j q x z = 0 := by
        by_contra h'
        exact h ⟨hQT q hq x (hsupp q x z h').1, hQT q hq z (hsupp q x z h').2⟩
      rw [h0, Complex.ofReal_zero, mul_zero]
  have hrank : r ≤ ∑ q ∈ Q, ((A.res F natD ω j q).rank : ℝ) := by
    unfold r
    rw [htp, ← Nat.cast_sum]
    exact Nat.cast_le.2 ((layers_rank_sum _ _).trans
      (Finset.sum_le_sum fun q _ => layers_rank_map _ _))
  have hlin : ∀ c : ℝ, (∀ q ∈ Q, ((A.res F natD ω j q).rank : ℝ) ≤ c * bq q) → r ≤ c * b := by
    intro c hc
    rw [← hsum, Finset.mul_sum]
    exact hrank.trans (Finset.sum_le_sum hc)
  refine ⟨fun hb => ?_, fun hb => ?_, fun hSB => ⟨?_, fun hb => ?_⟩⟩
  · rw [htp]
    refine Finset.sum_eq_zero fun q hq => ?_
    rw [(hrow q hq).1 ((hle q hq).trans hb)]
    ext x z
    rw [Matrix.smul_apply, Matrix.map_apply, Matrix.zero_apply, Matrix.zero_apply,
      Complex.ofReal_zero, smul_zero]
  · exact hlin _ fun q hq => (hrow q hq).2.1 ((hle q hq).trans hb)
  · exact hlin _ fun q hq => ((hrow q hq).2.2 hSB).1
  · exact hlin _ fun q hq => ((hrow q hq).2.2 hSB).2 ((hle q hq).trans hb)

/-! ### The past -/

/-- A continuous function of a real matrix is Borel in the matrix. -/
private theorem layers_cfc_cont {ι : Type*} [Fintype ι] [DecidableEq ι] {g : ℝ → ℝ}
    (hg : Continuous g) : Measurable fun V : Matrix ι ι ℝ => cfc g V := by
  have happ : ∀ m : ℕ, ∃ p : Polynomial ℝ, ∀ t ∈ Set.Icc (-(m : ℝ)) m,
      |p.eval t - g t| < 1 / ((m : ℝ) + 1) := fun m =>
    exists_polynomial_near_of_continuousOn (-(m : ℝ)) m g hg.continuousOn _ (by positivity)
  choose p hp using happ
  have hlim : ∀ t : ℝ, Filter.Tendsto (fun m => (p m).eval t) Filter.atTop (nhds (g t)) := by
    intro t
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero' (Filter.Eventually.of_forall fun m => dist_nonneg) ?_
      tendsto_one_div_add_atTop_nhds_zero_nat
    filter_upwards [Filter.eventually_ge_atTop ⌈|t|⌉₊] with m hm
    have h1 : |t| ≤ (m : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hm)
    rw [Real.dist_eq]
    exact (hp m t (abs_le.1 h1)).le
  have hH : MeasurableSet {V : Matrix ι ι ℝ | V.IsHermitian} :=
    (isClosed_eq (continuous_id.matrix_conjTranspose) continuous_id).measurableSet
  refine Measurable.of_eval_matrix _ fun x z => ?_
  refine measurable_of_tendsto_metrizable
    (f := fun (m : ℕ) (V : Matrix ι ι ℝ) => cfc (fun t => (p m).eval t) V x z)
    (fun m => ?_) (tendsto_pi_nhds.2 fun V => ?_)
  · refine Measurable.eval_matrix (M := fun V : Matrix ι ι ℝ => cfc (fun t => (p m).eval t) V) ?_
    have e : (fun V : Matrix ι ι ℝ => cfc (fun t => (p m).eval t) V) =
        fun V => if V.IsHermitian then Polynomial.aeval V (p m) else 0 := by
      funext V
      split_ifs with hV
      · exact cfc_polynomial (p m) V hV
      · exact cfc_apply_of_not_predicate V hV
    rw [e]
    exact Measurable.ite hH (Polynomial.continuous_aeval _).measurable measurable_const
  · by_cases hV : V.IsHermitian
    · have e : ∀ f : ℝ → ℝ, cfc f V = (hV.eigenvectorUnitary : Matrix ι ι ℝ) *
          diagonal (fun i => f (hV.eigenvalues i)) *
          star (hV.eigenvectorUnitary : Matrix ι ι ℝ) := fun f => by
        rw [hV.cfc_eq, IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
        rfl
      simp only [e]
      have hc : Continuous fun D : ι → ℝ => (hV.eigenvectorUnitary : Matrix ι ι ℝ) * diagonal D *
          star (hV.eigenvectorUnitary : Matrix ι ι ℝ) :=
        (continuous_const.matrix_mul (continuous_id.matrix_diagonal)).matrix_mul continuous_const
      exact tendsto_pi_nhds.1 (tendsto_pi_nhds.1
        ((hc.tendsto _).comp (tendsto_pi_nhds.2 fun i => hlim _)) x) z
    · have h0 : ∀ f : ℝ → ℝ, cfc f V = 0 := fun f => cfc_apply_of_not_predicate V hV
      simp only [h0]
      exact tendsto_const_nhds

/-- The function `V ↦ V^{−1/2}` of the installation is Borel. -/
private theorem layers_cfc_inv {ι : Type*} [Fintype ι] [DecidableEq ι] :
    Measurable fun V : Matrix ι ι ℝ => cfc (fun t : ℝ => (Real.sqrt t)⁻¹) V := by
  have hcont : ∀ m : ℕ, Continuous fun t : ℝ =>
      Real.sqrt t * ((m : ℝ) + 1) / (((m : ℝ) + 1) * max t 0 + 1) := fun m => by
    refine (Real.continuous_sqrt.mul continuous_const).div
      ((continuous_const.mul (continuous_id.max continuous_const)).add continuous_const)
      fun t => ?_
    have h1 : 0 ≤ ((m : ℝ) + 1) * max t 0 := mul_nonneg (by positivity) (le_max_right _ _)
    positivity
  have hlim : ∀ t : ℝ, Filter.Tendsto (fun m : ℕ =>
      Real.sqrt t * ((m : ℝ) + 1) / (((m : ℝ) + 1) * max t 0 + 1)) Filter.atTop
      (nhds (Real.sqrt t)⁻¹) := by
    intro t
    by_cases ht : 0 < t
    · have e : ∀ m : ℕ, Real.sqrt t * ((m : ℝ) + 1) / (((m : ℝ) + 1) * max t 0 + 1) =
          Real.sqrt t / (t + 1 / ((m : ℝ) + 1)) := fun m => by
        have h1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
        have h2 : (0 : ℝ) < ((m : ℝ) + 1) * t + 1 := by positivity
        rw [max_eq_left ht.le]
        field_simp
      have e2 : (Real.sqrt t)⁻¹ = Real.sqrt t / (t + 0) := by
        rw [add_zero, Real.sqrt_div_self]
      simp only [e]
      rw [e2]
      exact Filter.Tendsto.div tendsto_const_nhds
        (tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat)
        (by rw [add_zero]; exact ht.ne')
    · have h0 : Real.sqrt t = 0 := Real.sqrt_eq_zero'.2 (not_lt.1 ht)
      simp only [h0, zero_mul, zero_div, _root_.inv_zero]
      exact tendsto_const_nhds
  refine Measurable.of_eval_matrix _ fun x z => ?_
  refine measurable_of_tendsto_metrizable (f := fun (m : ℕ) (V : Matrix ι ι ℝ) =>
      cfc (fun t : ℝ => Real.sqrt t * ((m : ℝ) + 1) / (((m : ℝ) + 1) * max t 0 + 1)) V x z)
    (fun m => (layers_cfc_cont (hcont m)).eval_matrix) (tendsto_pi_nhds.2 fun V => ?_)
  by_cases hV : V.IsHermitian
  · have e : ∀ f : ℝ → ℝ, cfc f V = (hV.eigenvectorUnitary : Matrix ι ι ℝ) *
        diagonal (fun i => f (hV.eigenvalues i)) *
        star (hV.eigenvectorUnitary : Matrix ι ι ℝ) := fun f => by
      rw [hV.cfc_eq, IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
      rfl
    simp only [e]
    have hc : Continuous fun D : ι → ℝ => (hV.eigenvectorUnitary : Matrix ι ι ℝ) * diagonal D *
        star (hV.eigenvectorUnitary : Matrix ι ι ℝ) :=
      (continuous_const.matrix_mul (continuous_id.matrix_diagonal)).matrix_mul continuous_const
    exact tendsto_pi_nhds.1 (tendsto_pi_nhds.1
      ((hc.tendsto _).comp (tendsto_pi_nhds.2 fun i => hlim _)) x) z
  · have h0 : ∀ f : ℝ → ℝ, cfc f V = 0 := fun f => cfc_apply_of_not_predicate V hV
    simp only [h0]
    exact tendsto_const_nhds

/-- Every layer is a function of the past of `s_w`, §25.3 [sub:common-path-3], and so is the real
diagonal, for every rule whose blocks and draws are functions of the past. -/
theorem glue_layer_measurable [Fintype κ] {F : Fr n} (hk : StrictMono F.k)
    {A : Asg L k np n (GridSpace (Site L) n Ωs) κ Empty}
    (h : ∀ j ≤ F.N, (∀ i, Measurable[gridPast (F.k j)] fun ω => A.c.Φ j ω i) ∧
      ∀ i, Measurable[gridPast (F.k j)] fun ω => A.c.V j ω i)
    (hG : ∀ i : Fin n, (i : ℕ) < F.k F.N → Measurable[gridPast (F.k F.N)] fun ω => A.G ω i)
    (mk : Finset (Tl k)) :
    (∀ j ≤ F.N, Measurable[gridPast (F.k F.N)] fun ω => glueLayer F A ω j) ∧
    (∀ j ≤ F.N, Measurable[gridPast (F.k F.N)] fun ω => maskLayer F A mk ω j) ∧
    Measurable[gridPast (F.k F.N)] (glueDiag F A mk) := by
  have _ := Fintype.card κ
  classical
  have hres : ∀ j ≤ F.N, ∀ (q : κ) (x z : Site L),
      Measurable[gridPast (F.k F.N)] fun ω : GridSpace (Site L) n Ωs =>
        A.res F natD ω j q x z := by
    intro j hj q x z
    have hjN : F.k j ≤ F.k F.N := hk.monotone hj
    have hΦ := ((h j hj).1 q).mono (gridPast_mono hjN) le_rfl
    have hV := ((h j hj).2 q).mono (gridPast_mono hjN) le_rfl
    have hnat : ∀ i : Fin n, (i : ℕ) < F.k F.N →
        Measurable[gridPast (F.k F.N)] fun ω : GridSpace (Site L) n Ωs => ω.2.1 i := fun i hi =>
      Measurable.of_comap_le (le_sup_of_le_right (le_iSup₂_of_le i hi le_rfl))
    let _ : MeasurableSpace (GridSpace (Site L) n Ωs) := gridPast (F.k F.N)
    have hend : ∀ (G : GridSpace (Site L) n Ωs → Fin n → Site L → ℝ),
        (∀ i : Fin n, (i : ℕ) < F.k F.N → Measurable fun ω => G ω i) →
          ∀ y, Measurable fun ω => F.stEnd j (G ω) y := by
      intro G hG' y
      unfold Fr.stEnd
      refine (Finset.measurable_sum _ fun i _ => ?_).div_const _
      by_cases hi : F.lo j ≤ (i : ℕ) ∧ (i : ℕ) < F.k j
      · simp only [hi, and_self, ite_true]
        exact ((measurable_pi_apply y).comp (hG' i (hi.2.trans_le hjN))).const_mul _
      · simp only [hi, ite_false]
        exact measurable_const
    have hdv : ∀ y, Measurable fun ω => A.dv F natD ω j y := by
      intro y
      unfold Asg.dv
      exact (hend (fun ω => ω.2.1) hnat y).sub (hend A.G hG y)
    have hblock : Measurable fun ω => cellBlock (A.c.cell j) q (A.c.V j ω q) :=
      Measurable.of_eval_matrix _ fun y y' => by
        simp only [cellBlock, of_apply]
        split_ifs
        · exact hV.eval_matrix
        · exact measurable_const
    have hinv := layers_cfc_inv.comp hblock
    have hinst : Measurable fun ω => Anderson2D.CommonJump.install
        (cellBlock (A.c.cell j) q (A.c.V j ω q)) (A.c.Φ j ω q) x z := by
      unfold Anderson2D.CommonJump.install
      simp only [Matrix.mul_apply]
      refine Finset.measurable_sum _ fun y _ => Measurable.mul ?_ hinv.eval_matrix
      exact Finset.measurable_sum _ fun w _ => hinv.eval_matrix.mul hΦ.eval_matrix
    have hdiag : Measurable fun ω => diagonal
        (cut (A.c.cell j) q fun x => F.sig j * A.dv F natD ω j x) x z := by
      simp only [diagonal_apply]
      split_ifs
      · unfold cut
        split_ifs
        · exact (hdv x).const_mul _
        · exact measurable_const
      · exact measurable_const
    unfold Asg.res
    simp only [Matrix.sub_apply]
    exact hdiag.sub hinst
  have hlayer : ∀ j ≤ F.N, ∀ x z : Site L,
      Measurable[gridPast (F.k F.N)] fun ω : GridSpace (Site L) n Ωs =>
        glueLayer F A ω j x z := by
    intro j hj x z
    simp only [layers_apply]
    let _ : MeasurableSpace (GridSpace (Site L) n Ωs) := gridPast (F.k F.N)
    exact (Complex.measurable_ofReal.comp (hres j hj _ x z)).const_mul _
  refine ⟨fun j hj => ?_, fun j hj => ?_, ?_⟩
  · let _ : MeasurableSpace (GridSpace (Site L) n Ωs) := gridPast (F.k F.N)
    exact Measurable.of_eval_matrix _ fun x z => hlayer j hj x z
  · have hentry : ∀ x z, Measurable[gridPast (F.k F.N)] fun ω : GridSpace (Site L) n Ωs =>
        maskLayer F A mk ω j x z := by
      intro x z
      unfold maskLayer
      simp only [of_apply]
      split_ifs
      · exact @measurable_const _ _ _ (gridPast (F.k F.N)) _
      · exact hlayer j hj x z
    let _ : MeasurableSpace (GridSpace (Site L) n Ωs) := gridPast (F.k F.N)
    exact Measurable.of_eval_matrix _ fun x z => hentry x z
  · have hentry : ∀ x, Measurable[gridPast (F.k F.N)] fun ω : GridSpace (Site L) n Ωs =>
        glueDiag F A mk ω x := by
      intro x
      unfold glueDiag
      split_ifs
      · let _ : MeasurableSpace (GridSpace (Site L) n Ωs) := gridPast (F.k F.N)
        exact (Finset.measurable_sum _ fun j hj =>
          hres j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)) _ x x).const_mul _
      · exact @measurable_const _ _ _ (gridPast (F.k F.N)) _
    let _ : MeasurableSpace (GridSpace (Site L) n Ωs) := gridPast (F.k F.N)
    exact Measurable.of_eval hentry

end AndersonEdge
