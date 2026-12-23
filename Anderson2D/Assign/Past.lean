module

public import Anderson2D.Assign.Defs
public import Anderson2D.HostWarm.HostPoint

/-!
# Nonzero residuals, and the costs in the past of the warm node

Three outputs of the assignment of §27: a nonzero diagonal residual of a marked tile is an unclipped
discrepancy, and the costs and the hosts are read in the past of `s_w`.

The residuals are those of §27.2 [low:C:s2], the cost `B_A` is (27.8) [low:C:8], and the host is the
matrix of Proposition 20 [low:M:warm].
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Warm Anderson2D.CommonJump Anderson2D.Return
open Anderson2D.Stage Anderson2D.PathWarm Anderson2D.Lists Anderson2D.Regrade Anderson2D.RLists
open scoped ENNReal ComplexOrder

noncomputable section

namespace Anderson2D.Assign

section Site

variable {n L k np : ℕ} [NeZero L] [NeZero np] {Ω κ I : Type}

/-- On a marked tile the installed diagonal is the clipped one: a nonzero diagonal residual is
an unclipped discrepancy. -/
theorem resid_site (F : Fr n) {Hact pr bmax ex : ℝ} (hex : Hact ≤ ex) {mk : Finset (Tl k)}
    {la : I → Tl k} {nat : Ω → Fin n → Site L → ℝ} {A : Asg L k np n Ω κ I}
    (hA : IsAsg F Hact mk la nat A) (ω : Ω) (hP : Price F pr bmax ex A ω) {j : ℕ} (hj : j ≤ F.N)
    (hs : 0 < F.sig j) (hc : 0 ≤ F.clp j) {a : Tl k} (ha : a ∈ mk) {x : Site L}
    (hx : InTile L k a x) (hr : A.res F nat ω j (A.c.cell j x) x x ≠ 0) :
    F.clp j < |F.sig j * A.dv F nat ω j x| := by
  classical
  by_contra hle
  rw [not_lt] at hle
  refine hr ?_
  obtain ⟨h1, h2⟩ := (hP j hj).1 (A.c.cell j x)
  have hsupp : ∀ z, ¬ A.c.cell j z = A.c.cell j x →
      cut (A.c.cell j) (A.c.cell j x) (fun z => F.sig j * A.dv F nat ω j z) z = 0 := by
    intro z hz
    simp only [cut, hz, ite_false]
  have hvx : cut (A.c.cell j) (A.c.cell j x) (fun z => F.sig j * A.dv F nat ω j z) x =
      F.sig j * A.dv F nat ω j x := by simp only [cut, ite_true]
  unfold Asg.res
  rw [hA.phi ω j x]
  generalize hv : cut (A.c.cell j) (A.c.cell j x) (fun z => F.sig j * A.dv F nat ω j z) = v at *
  by_cases hb : A.big F nat Hact mk ω j x
  · have e : primPhi (cellBlock (A.c.cell j) (A.c.cell j x) (A.c.V j ω (A.c.cell j x))) F.dl
        (F.clp j) (A.big F nat Hact mk ω j x) v =
        phi (cellBlock (A.c.cell j) (A.c.cell j x) (A.c.V j ω (A.c.cell j x))) (F.dl / 2)
          (clip (F.clp j) v) := by simp only [primPhi, hb, ite_true]
    rw [e]
    have h3 := h2 (clip (F.clp j) v) (fun z hz => by
      simp only [clip, hsupp z hz, ite_self]) (fun z => by
      unfold clip
      split_ifs with h
      · exact h
      · simpa using hc)
    unfold rest at h3
    have h4 := congrFun (congrFun h3 x) x
    simp only [Matrix.sub_apply, diagonal_apply_eq, Matrix.zero_apply] at h4 ⊢
    have h5 : clip (F.clp j) v x = v x := by
      unfold clip
      rw [hvx, ite_eq_left hle]
    rw [h5] at h4
    exact h4
  · have e : primPhi (cellBlock (A.c.cell j) (A.c.cell j x) (A.c.V j ω (A.c.cell j x))) F.dl
        (F.clp j) (A.big F nat Hact mk ω j x) v =
        phi (cellBlock (A.c.cell j) (A.c.cell j x) (A.c.V j ω (A.c.cell j x))) F.dl v := by
      simp only [primPhi, hb, ite_false]
    rw [e]
    have hcost : (∑ z, v z ^ 2) / F.sig j ^ 2 ≤ ex := by
      have h6 : tcost L k (A.dv F nat ω j) a ≤ Hact := by
        by_contra h
        exact hb ⟨a, ha, hx, not_le.1 h⟩
      refine le_trans ?_ (h6.trans hex)
      rw [div_le_iff₀ (by positivity), tcost, Finset.sum_mul, Finset.sum_filter]
      refine Finset.sum_le_sum fun z _ => ?_
      by_cases hz : A.c.cell j z = A.c.cell j x
      · have h7 : InTile L k a z := (hA.cells j).1 x z hz.symm a hx
        rw [ite_eq_left h7, ← hv]
        simp only [cut, hz, ite_true]
        exact le_of_eq (by ring)
      · rw [hsupp z hz]
        have h8 := sq_nonneg (A.dv F nat ω j z)
        have h9 := sq_nonneg (F.sig j)
        split_ifs <;> nlinarith [mul_nonneg h8 h9]
    have h3 := (h1 F.dl v (Or.inl rfl) hsupp).2 hcost
    unfold rest at h3
    exact congrFun (congrFun h3 x) x

end Site

section Past

variable {n L k np : ℕ} [NeZero L] [NeZero np] [NeZero k] {κ I : Type} [Fintype I]
  {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

/-- A draw before the node `m` is measurable in the past of `m`. -/
private lemma past_draw {ι : Type*} {m : ℕ} (i : Fin n) (hi : (i : ℕ) < m) :
    Measurable[gridPast (ι := ι) (n := n) (Ωs := Ωs) m]
      fun ω : GridSpace ι n Ωs => ω.2.1 i :=
  Measurable.of_comap_le (le_sup_of_le_right (le_iSup₂_of_le i hi le_rfl))

/-- The standardized endpoint of a stage is measurable when the draws before its join are. -/
private lemma past_stEnd {α ι : Type} [MeasurableSpace α] (F : Fr n) (j : ℕ)
    (H : α → Fin n → ι → ℝ) (h : ∀ i : Fin n, (i : ℕ) < F.k j → Measurable fun ω => H ω i)
    (x : ι) : Measurable fun ω => F.stEnd j (H ω) x := by
  unfold Fr.stEnd
  refine (Finset.measurable_sum _ fun i _ => ?_).div_const _
  split_ifs with hi
  · exact ((measurable_pi_apply x).comp (h i hi.2)).const_mul _
  · exact measurable_const

/-- The cost `B_A` is measurable in the past of `s_w`. -/
theorem cost_past (F : Fr n) (hk : StrictMono F.k) (hN : F.k F.N ≤ n) {Hact Hrej : ℝ}
    {la : I → Tl k} {lev : I → ℕ} {W : HistProp np n} {Wx : I → HistProp np n}
    (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)]
    {As : Finset (Tl k) → Asg L k np n (GridSpace (Site L) n Ωs) κ I}
    {Aw : Set (GridSpace (Site L) n Ωs)} (h : AsgOut F Hact Hrej la lev W Wx P As Aw)
    (q : ℕ) (A : Tl q) :
    Measurable[gridPast (F.k F.N)] fun ω => BA F natD Hact q As ω A := by
  classical
  have hdv : ∀ (mk : Finset (Tl k)), ∀ j ≤ F.N, ∀ x,
      Measurable[gridPast (F.k F.N)] fun ω => (As mk).dv F natD ω j x := by
    intro mk j hj x
    have hkj : F.k j ≤ F.k F.N := hk.monotone hj
    have h1 : Measurable[gridPast (F.k F.N)]
        fun ω : GridSpace (Site L) n Ωs => F.stEnd j (natD ω) x :=
      @past_stEnd n _ _ (gridPast (F.k F.N)) F j natD
        (fun i hi => past_draw i (lt_of_lt_of_le hi hkj)) x
    have h2 : Measurable[gridPast (F.k F.N)]
        fun ω : GridSpace (Site L) n Ωs => F.stEnd j ((As mk).G ω) x :=
      @past_stEnd n _ _ (gridPast (F.k F.N)) F j (As mk).G
        (fun i hi => (((h.meas mk j hj).2.2.2.2.2.2 i hi).1).mono (gridPast_mono hkj) le_rfl) x
    exact h1.sub h2
  let _ : MeasurableSpace (GridSpace (Site L) n Ωs) := gridPast (F.k F.N)
  unfold BA
  refine Finset.measurable_sum _ fun a _ => ?_
  split_ifs
  · refine Finset.measurable_sum _ fun j hj => ?_
    have hj' : j ≤ F.N := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    have hb : Measurable fun ω => (Finset.univ : Finset (Finset (Tl q))).sup' Finset.univ_nonempty
        fun S => tcost L k ((As (smask k q S)).dv F natD ω j) a := by
      have h1 := Finset.measurable_sup' (δ := GridSpace (Site L) n Ωs)
        (s := (Finset.univ : Finset (Finset (Tl q)))) Finset.univ_nonempty
        (f := fun S ω => tcost L k ((As (smask k q S)).dv F natD ω j) a) fun S _ => by
          unfold tcost
          exact Finset.measurable_sum _ fun x _ => (hdv _ j hj' x).pow_const 2
      convert h1 using 1
      funext ω
      rw [Finset.sup'_apply]
    exact Measurable.ite (measurableSet_lt measurable_const hb) hb measurable_const
  · exact measurable_const

/-- The host of every mask is measurable in the past of `s_w`. -/
theorem host_past (F : Fr n) (hk : StrictMono F.k) (hN : F.k F.N ≤ n) {Hact Hrej : ℝ}
    {la : I → Tl k} {lev : I → ℕ} {W : HistProp np n} {Wx : I → HistProp np n}
    (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)]
    {As : Finset (Tl k) → Asg L k np n (GridSpace (Site L) n Ωs) κ I}
    {Aw : Set (GridSpace (Site L) n Ωs)} (h : AsgOut F Hact Hrej la lev W Wx P As Aw)
    (Yo : ℝ) (mk : Finset (Tl k)) : Measurable[gridPast (F.k F.N)] ((As mk).host Yo F) := by
  classical
  have hE : ∀ j ≤ F.N, Measurable[gridPast (F.k F.N)] fun ω => stageCorrE' (As mk).c j ω := by
    intro j hj
    -- the blocks are cut off after the last join, so that they are adapted at every join
    obtain ⟨c, hc⟩ : ∃ c : StageCorr' L (GridSpace (Site L) n Ωs) κ, c =
        ⟨(As mk).c.cell, fun i ω q => if i ≤ F.N then (As mk).c.V i ω q else 0,
          fun i ω q => if i ≤ F.N then (As mk).c.Φ i ω q else 0⟩ := ⟨_, rfl⟩
    have h1 : Measurable[gridPast (F.k j)] (stageCorrE' c j) := by
      refine stageCorrE'_measurable F.k c (fun i q => ?_) (fun i q => ?_) j
      · by_cases hi : i ≤ F.N
        · simp only [hc, hi, ite_true]
          exact (h.meas mk i hi).1 q
        · simp only [hc, hi, ite_false]
          exact @measurable_const _ _ _ (gridPast (F.k i)) _
      · by_cases hi : i ≤ F.N
        · simp only [hc, hi, ite_true]
          exact (h.meas mk i hi).2.1 q
        · simp only [hc, hi, ite_false]
          exact @measurable_const _ _ _ (gridPast (F.k i)) _
    have h2 : stageCorrE' c j = stageCorrE' (As mk).c j := by
      funext ω
      simp only [stageCorrE', hc, hj, ite_true]
    rw [h2] at h1
    exact h1.mono (gridPast_mono (hk.monotone hj)) le_rfl
  have hX : ∀ x, Measurable[gridPast (F.k F.N)]
      fun ω => gridX F.g (1 / F.𝔪) (F.k F.N) (ptOf ((As mk).G ω)) x := by
    intro x
    let _ : MeasurableSpace (GridSpace (Site L) n Ωs) := gridPast (F.k F.N)
    unfold gridX
    refine Finset.measurable_sum _ fun i _ => ?_
    by_cases hi : (i : ℕ) < F.k F.N
    · simp only [hi, ite_true]
      exact ((measurable_pi_apply x).comp
        (((h.meas mk F.N le_rfl).2.2.2.2.2.2 i hi).1)).const_mul _
    · simp only [hi, ite_false]
      exact measurable_const
  let _ : MeasurableSpace (GridSpace (Site L) n Ωs) := gridPast (F.k F.N)
  refine Measurable.of_eval_matrix _ fun x z => ?_
  simp only [Asg.host, refMat, stageBase', stageBaseE, respHam', Matrix.smul_apply,
    Matrix.sub_apply, Matrix.add_apply, Matrix.map_apply, Matrix.sum_apply, Matrix.diagonal_apply,
    Matrix.one_apply, smul_eq_mul]
  refine ((((Complex.measurable_ofReal.comp (Finset.measurable_sum _ fun j hj => ?_)).const_mul
    _).const_add _).add ?_ |>.sub_const _).const_mul _
  · exact (hE j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))).eval_matrix
  · split_ifs
    · exact Complex.measurable_ofReal.comp (hX x)
    · exact measurable_const

end Past

end Anderson2D.Assign
