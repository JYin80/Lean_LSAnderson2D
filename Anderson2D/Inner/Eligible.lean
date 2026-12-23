module

public import Anderson2D.Inner.Host
public import Anderson2D.Inner.LowOrder
public import Anderson2D.Legs.Keep
public import Anderson2D.Legs.PathEst
public import Anderson2D.ListTests.Geometry
public import Anderson2D.Native.FubiniMax

/-!
# Eligible components and their lists

The rank, the size and the relative loss of a tested component, and the protected lists of the
tested components, §33.4.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory Filter Topology
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Return Anderson2D.Unif
open Anderson2D.Lists Anderson2D.Sharp Anderson2D.TwoGauss Anderson2D.Forest
open Anderson2D.Probe Anderson2D.Resp Anderson2D.Growth Anderson2D.RLists Anderson2D.Free
open Anderson2D.Native
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace Anderson2D.Inner

/-! ### Powers of `D` and of `log M` -/

private theorem eligible_dPow_eq {M : ℝ} (hM : 0 < M) (x : ℝ) : dPow M x = M ^ (x / 10000) := by
  unfold dPow Transmission.transD
  rw [← Real.rpow_mul hM.le]
  congr 1
  ring

private theorem eligible_dPow_pos {M : ℝ} (hM : 0 < M) (x : ℝ) : 0 < dPow M x := by
  rw [eligible_dPow_eq hM]
  exact Real.rpow_pos_of_pos hM _

private theorem eligible_dPow_mono {M : ℝ} (hM : 1 ≤ M) {x y : ℝ} (h : x ≤ y) :
    dPow M x ≤ dPow M y := by
  have hM0 : 0 < M := by linarith
  rw [eligible_dPow_eq hM0, eligible_dPow_eq hM0]
  exact Real.rpow_le_rpow_of_exponent_le hM (by linarith)

private theorem eligible_dPow_add {M : ℝ} (hM : 0 < M) (x y : ℝ) :
    dPow M x * dPow M y = dPow M (x + y) := by
  rw [eligible_dPow_eq hM, eligible_dPow_eq hM, eligible_dPow_eq hM, ← Real.rpow_add hM]
  congr 1
  ring

private theorem eligible_log_le (A : ℝ) (n : ℕ) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ M : ℝ in atTop, A * Real.log M ^ n ≤ M ^ a := by
  have h := (isLittleO_log_rpow_rpow_atTop (n : ℝ) ha).def
    (c := 1 / (|A| + 1)) (by positivity)
  filter_upwards [h, eventually_ge_atTop (1 : ℝ)] with M hM h1
  have hl : 0 ≤ Real.log M := Real.log_nonneg h1
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hl _),
    Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _), Real.rpow_natCast] at hM
  have h2 : A * Real.log M ^ n ≤ (|A| + 1) * Real.log M ^ n :=
    mul_le_mul_of_nonneg_right (by linarith [le_abs_self A]) (pow_nonneg hl _)
  refine h2.trans ?_
  have h3 := mul_le_mul_of_nonneg_left hM (by positivity : (0 : ℝ) ≤ |A| + 1)
  rwa [← mul_assoc, mul_one_div_cancel (by positivity), one_mul] at h3

private theorem eligible_const_le (B : ℝ) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ M : ℝ in atTop, B ≤ M ^ a :=
  (tendsto_rpow_atTop ha).eventually_ge_atTop B

private theorem eligible_log_dPow (A : ℝ) (n : ℕ) {x : ℝ} (hx : 0 < x) :
    ∀ᶠ M : ℝ in atTop, A * Real.log M ^ n ≤ dPow M x := by
  filter_upwards [eligible_log_le A n (a := x / 10000) (by positivity),
    eventually_gt_atTop (0 : ℝ)] with M h hM
  rwa [eligible_dPow_eq hM]

private theorem eligible_dPow_ge (B : ℝ) {x : ℝ} (hx : 0 < x) :
    ∀ᶠ M : ℝ in atTop, B ≤ dPow M x := by
  filter_upwards [eligible_const_le B (a := x / 10000) (by positivity),
    eventually_gt_atTop (0 : ℝ)] with M h hM
  rwa [eligible_dPow_eq hM]

private theorem eligible_dPow_le {c : ℝ} (hc : 0 < c) {x : ℝ} (hx : 0 < x) :
    ∀ᶠ M : ℝ in atTop, dPow M (-x) ≤ c := by
  filter_upwards [(tendsto_rpow_neg_atTop (y := x / 10000) (by positivity)).eventually_le_const hc,
    eventually_gt_atTop (0 : ℝ)] with M h hM
  rw [eligible_dPow_eq hM, neg_div]
  exact h

/-! ### Sums of residuals -/

private theorem eligible_rank_sum {ι m : Type*} [Finite m] (s : Finset ι)
    (M : ι → Matrix m m ℂ) : (∑ i ∈ s, M i).rank ≤ ∑ i ∈ s, (M i).rank := by
  classical
  have := Fintype.ofFinite m
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    refine le_trans ?_ (Nat.add_le_add_left ih _)
    rw [← Matrix.finrank_range_mulVecLin (M a + ∑ i ∈ s, M i),
      ← Matrix.finrank_range_mulVecLin (M a), ← Matrix.finrank_range_mulVecLin (∑ i ∈ s, M i),
      Matrix.mulVecLin_add]
    refine (Submodule.finrank_mono (LinearMap.range_add_le (M a).mulVecLin
      (∑ i ∈ s, M i).mulVecLin)).trans ?_
    exact Submodule.finrank_add_le_finrank_add_finrank _ _

private theorem eligible_realSym_sum {ι : Type*} {L : ℕ} (s : Finset ι)
    (M : ι → Matrix (Site L) (Site L) ℂ) (h : ∀ i ∈ s, RealSym (M i)) :
    RealSym (∑ i ∈ s, M i) := by
  classical
  refine ⟨?_, fun x z => ?_⟩
  · induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact (h a (Finset.mem_insert_self _ _)).1.add
        (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
  · rw [Matrix.sum_apply, Complex.im_sum]
    exact Finset.sum_eq_zero fun i hi => (h i hi).2 x z

private theorem eligible_opNormLe {L : ℕ} [NeZero L] {A : Matrix (Site L) (Site L) ℂ} {t : ℝ}
    (h : ‖A‖ ≤ t) : OpNormLe A t := by
  intro x
  have h1 := Matrix.l2_opNorm_mulVec A (WithLp.toLp 2 x)
  have h2 := pow_le_pow_left₀ (norm_nonneg _)
    (h1.trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))) 2
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at h2
  simpa using h2

private theorem eligible_ordComp {D₂ M K U rk : ℝ} {L : ℕ} [NeZero L] {N₁ N₂ : ℕ}
    {tile : Site L → TileIndex N₁ N₂} {Cs : Finset (TileIndex N₁ N₂)} {r : Resid L N₁ N₂}
    (hr : ResidOK D₂ M K tile Cs r) (hM : 1 ≤ M) {P : Finset (TileIndex N₁ N₂)}
    (hP : ∀ x ∈ P, x ∉ Cs) (hU : ∑ A ∈ P, r.B A ≤ U) (hU2 : 2 * U ≤ M ^ 2)
    (hrk : dPow M (5 / 100000) * U ≤ rk) :
    OrdComp (r.Δ P) (r.supp P) ⌊rk⌋₊ (M ^ (D₂ + 2)) := by
  have hM0 : 0 < M := by linarith
  have hPow : (0 : ℝ) ≤ M ^ D₂ := Real.rpow_nonneg hM0.le _
  have hle : M ^ D₂ ≤ M ^ (D₂ + 2) := Real.rpow_le_rpow_of_exponent_le hM (by linarith)
  have hΔ : r.Δ P = ∑ A ∈ P, r.lr A := by
    refine Finset.sum_congr rfl fun A hA => ?_
    rw [((hr A).2.2.2.2.2.2.1 (hP A hA)).1]
    simp [rdiag]
  have hBsum : 0 ≤ ∑ A ∈ P, r.B A := Finset.sum_nonneg fun A _ => (hr A).1
  have hU0 : 0 ≤ U := hBsum.trans hU
  have hcard : ((r.supp P).card : ℝ) ≤ M ^ D₂ * U := by
    have h1 : (r.supp P).card ≤ ∑ A ∈ P, (r.cells A).card := Finset.card_biUnion_le
    have h2 : ((r.supp P).card : ℝ) ≤ ∑ A ∈ P, ((r.cells A).card : ℝ) := by exact_mod_cast h1
    refine h2.trans ((Finset.sum_le_sum fun A hA =>
      (hr A).2.2.2.2.2.2.2.1 (hP A hA)).trans ?_)
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left hU hPow
  have hnorm : ‖∑ A ∈ P, r.lr A‖ ≤ M ^ D₂ * U := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun A _ =>
      (hr A).2.2.2.2.2.2.2.2.2.2.1).trans ?_)
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left hU hPow
  have hsize : ((r.supp P).card : ℝ) + M ^ D₂ * U ≤ M ^ (D₂ + 2) := by
    rw [Real.rpow_add hM0, Real.rpow_two]
    have := mul_le_mul_of_nonneg_left hU2 hPow
    linarith
  rw [hΔ]
  refine ⟨⟨fun x z h => ?_, eligible_realSym_sum P _ fun A _ => (hr A).2.1,
    M ^ D₂ * U, mul_nonneg hPow hU0, eligible_opNormLe hnorm, hsize⟩, ⟨fun x z h => ?_,
    fun x => ?_⟩, ?_⟩
  · rw [Matrix.sum_apply]
    refine Finset.sum_eq_zero fun A hA => (hr A).2.2.2.1 x z (h.imp (fun h hx => h ?_)
      fun h hz => h ?_)
    · exact Finset.mem_biUnion.2 ⟨A, hA, hx⟩
    · exact Finset.mem_biUnion.2 ⟨A, hA, hz⟩
  · rw [Matrix.sum_apply]
    exact Finset.sum_eq_zero fun A _ =>
      (hr A).2.2.2.2.2.2.2.2.2.2.2.1 x z (lt_of_le_of_lt hle h)
  · have hoff : ∀ A ∈ P, A ≠ tile x → ∀ z, r.lr A x z = 0 := fun A _ hA z =>
      (hr A).2.2.2.1 x z (Or.inl fun hx => hA ((hr A).2.2.1 x hx).symm)
    by_cases ht : tile x ∈ P
    · have key : ∀ z, (∑ A ∈ P, r.lr A) x z = r.lr (tile x) x z := fun z => by
        rw [Matrix.sum_apply]
        exact Finset.sum_eq_single (tile x) (fun A hA h => hoff A hA h z) fun h => absurd ht h
      simp only [key]
      exact ((hr (tile x)).2.2.2.2.2.2.2.2.2.2.2.2 x).trans hle
    · have key : ∀ z, (∑ A ∈ P, r.lr A) x z = 0 := fun z => by
        rw [Matrix.sum_apply]
        exact Finset.sum_eq_zero fun A hA => hoff A hA (fun h => ht (h ▸ hA)) z
      simp only [key, norm_zero, Finset.sum_const_zero]
      exact Real.rpow_nonneg hM0.le _
  · refine Nat.le_floor (le_trans ?_ hrk)
    have h1 : ((∑ A ∈ P, r.lr A).rank : ℝ) ≤ ∑ A ∈ P, ((r.lr A).rank : ℝ) := by
      exact_mod_cast eligible_rank_sum P r.lr
    refine h1.trans ((Finset.sum_le_sum fun A hA =>
      ((hr A).2.2.2.2.2.2.1 (hP A hA)).2).trans ?_)
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left hU (eligible_dPow_pos hM0 _).le

/-! ### The thresholds -/

private theorem eligible_listLen_mono {ε C₁ Rs M : ℝ} (hε : 0 ≤ ε) (hC₁ : 0 ≤ C₁) (hRs : 1 ≤ Rs)
    (hM : 0 ≤ Real.log M) {i j : ℕ} (hij : i ≤ j) :
    listLen ε C₁ Rs M i ≤ listLen ε C₁ Rs M j := by
  unfold listLen listCount levelTime
  refine Nat.mul_le_mul_right _ (Nat.floor_mono ?_)
  have h := pow_le_pow_right₀ hRs (Nat.sub_le_sub_right hij 1)
  have h0 : 0 ≤ C₁ * Real.log M := mul_nonneg hC₁ hM
  have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h h0) hε
  linarith

private theorem eligible_cenU_le {ε C₁ Rs M : ℝ} (hM : 1 ≤ M) (j : ℕ) :
    cenU ε C₁ Rs M j ≤ listLen ε C₁ Rs M j * dPow M (-(6 / 100000)) := by
  unfold cenU
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  split_ifs
  · exact eligible_dPow_mono hM (by norm_num)
  · exact le_rfl

/-! ### Eligible components -/

/-- (33.4)–(33.6) for a light set of supertiles, the rank sum, and the vanishing of (33.5)
[inner:loss] at every level and at the last family. -/
theorem inner_eligible {ε C₁ Rs C δ D₂ : ℝ} (hε : 0 < ε) (hC₁ : 1 < C₁) (hRs : 1 < Rs)
    (hC : 1 ≤ C) (hδ : 0 < δ) (hD : 1 ≤ D₂) : ∀ᶠ M in atTop, ∀ K p : ℝ, CenRange C M K p →
    (∀ (L : ℕ) [NeZero L] (N₁ N₂ : ℕ) (tile : Site L → TileIndex N₁ N₂)
      (Cs : Finset (TileIndex N₁ N₂)) (r : Resid L N₁ N₂), ResidOK D₂ M K tile Cs r →
      (∀ S, r.Δ S = r.D S + rdiag (r.d S)) ∧
      ∀ P : Finset (TileIndex N₁ N₂), (∀ x ∈ P, x ∉ Cs) → ∀ j, 1 ≤ j → j ≤ cenJ C₁ Rs M →
        ∑ A ∈ P, r.B A ≤ cenU ε C₁ Rs M j →
        OrdComp (r.Δ P) (r.supp P) ⌊cenRank ε C₁ Rs M j⌋₊ (M ^ (D₂ + 2))) ∧
    (∀ j, 1 ≤ j → j ≤ cenJ C₁ Rs M →
      cenRank ε C₁ Rs M j ≤ dPow M (-(1 / 100000)) * listLen ε C₁ Rs M j ∧
      C * dPow M (5 / 100000) * (cenU ε C₁ Rs M j + listCount ε C₁ Rs M j * Real.log M) ≤
        δ * listLen ε C₁ Rs M j) ∧
    ∑ j ∈ Finset.Icc 1 (cenJ C₁ Rs M), cenRank ε C₁ Rs M j ≤ δ * K ∧
    C * dPow M (5 / 100000) * (M * dPow M (-(35 / 100000)) + lastCount M * Real.log M) ≤
      δ * lastLen M := by
  have hC0 : 0 < C := by linarith
  have hR0 : 0 < Real.log Rs := Real.log_pos hRs
  set A : ℝ := C * (ε * Rs / 10) * (1 + 1 / Real.log Rs) with hA
  filter_upwards [cen_schedule_eventually hε (by linarith : (0 : ℝ) < C₁) hRs,
    eventually_ge_atTop (1 : ℝ),
    eligible_dPow_le (c := δ / 2 / C) (by positivity) (x := 1 / 100000) (by norm_num),
    eligible_dPow_ge 2 (x := 135 / 100000) (by norm_num),
    eligible_log_dPow (4 * C / δ) 1 (x := 130 / 100000) (by norm_num),
    eligible_log_dPow (A / δ) 2 (x := 2 / 100000) (by norm_num),
    eligible_dPow_ge 2 (x := 10000 - 2 / 10000 - 135 / 100000) (by norm_num),
    eligible_dPow_le (c := δ / 4 / C) (by positivity) (x := 1 / 10000) (by norm_num),
    eventually_ge_atTop (ε * Rs / 5)] with M hs hM1 h1 h2 h3 h4 h5 h6 h7
  intro K p hR
  obtain ⟨hlog, hKlo, -, -, -⟩ := hR
  obtain ⟨-, hJle, -, -, -, -, hlenJ, -, -, -⟩ := hs
  have hM0 : 0 < M := by linarith
  have hpos := fun x => eligible_dPow_pos hM0 x
  have hlen : ∀ j, j ≤ cenJ C₁ Rs M →
      (listLen ε C₁ Rs M j : ℝ) ≤ ε * Rs / 10 * M * dPow M (-(1 / 100000)) := by
    intro j hj
    have h8 := eligible_listLen_mono (ε := ε) (C₁ := C₁) (Rs := Rs) (M := M) hε.le
      (by linarith) hRs.le (by linarith) hj
    exact le_trans (by exact_mod_cast h8) hlenJ
  have hHle : (listBlock M : ℝ) ≤ dPow M (135 / 100000) := Nat.floor_le (hpos _).le
  have hHge : dPow M (135 / 100000) / 2 ≤ listBlock M := by
    have := Nat.lt_floor_add_one (dPow M (135 / 100000))
    unfold listBlock
    linarith
  have hkey : C * dPow M (5 / 100000) * Real.log M ≤ δ / 2 * listBlock M := by
    rw [pow_one] at h3
    have h3' := mul_le_mul_of_nonneg_left h3 (mul_nonneg (by positivity : (0 : ℝ) ≤ δ / 4)
      (hpos (5 / 100000)).le)
    have e1 : δ / 4 * dPow M (5 / 100000) * (4 * C / δ * Real.log M) =
        C * dPow M (5 / 100000) * Real.log M := by field_simp
    have e2 : δ / 4 * dPow M (5 / 100000) * dPow M (130 / 100000) =
        δ / 4 * dPow M (135 / 100000) := by
      rw [mul_assoc, eligible_dPow_add hM0]
      norm_num
    rw [e1, e2] at h3'
    have := mul_le_mul_of_nonneg_left hHge (by positivity : (0 : ℝ) ≤ δ / 2)
    linarith
  have hrank : ∀ j, cenRank ε C₁ Rs M j ≤ dPow M (-(1 / 100000)) * listLen ε C₁ Rs M j := by
    intro j
    unfold cenRank
    refine (mul_le_mul_of_nonneg_left (eligible_cenU_le hM1 j) (hpos _).le).trans (le_of_eq ?_)
    rw [mul_left_comm, eligible_dPow_add hM0, mul_comm]
    norm_num
  have hC1' : C * dPow M (-(1 / 100000)) ≤ δ / 2 := by
    have := mul_le_mul_of_nonneg_left h1 hC0.le
    rwa [mul_div_cancel₀ _ hC0.ne'] at this
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro L _ N₁ N₂ tile Cs r hr
    refine ⟨fun S => ?_, fun P hP j _ hjJ hwt => ?_⟩
    · unfold Resid.Δ Resid.D
      rw [Finset.sum_add_distrib]
      congr 1
      ext x z
      simp only [Matrix.sum_apply, rdiag, Matrix.diagonal_apply, Resid.d]
      split_ifs
      · push_cast
        rfl
      · simp
    · refine eligible_ordComp hr hM1 hP hwt ?_ le_rfl
      have hU : cenU ε C₁ Rs M j ≤ ε * Rs / 10 * M := by
        have h8 : dPow M (-(6 / 100000)) ≤ 1 := by
          have := eligible_dPow_mono hM1 (x := -(6 / 100000)) (y := 0) (by norm_num)
          rwa [eligible_dPow_eq hM0 0, zero_div, Real.rpow_zero] at this
        have h9 : dPow M (-(1 / 100000)) ≤ 1 := by
          have := eligible_dPow_mono hM1 (x := -(1 / 100000)) (y := 0) (by norm_num)
          rwa [eligible_dPow_eq hM0 0, zero_div, Real.rpow_zero] at this
        refine (eligible_cenU_le hM1 j).trans ((mul_le_of_le_one_right (Nat.cast_nonneg _)
          h8).trans ((hlen j hjJ).trans (mul_le_of_le_one_right (by positivity) h9)))
      have := mul_le_mul_of_nonneg_right h7 hM0.le
      nlinarith
  · intro j _ hjJ
    refine ⟨hrank j, ?_⟩
    have hn : (listLen ε C₁ Rs M j : ℝ) = listCount ε C₁ Rs M j * listBlock M := by
      simp [listLen]
    have h8 : C * (dPow M (5 / 100000) * cenU ε C₁ Rs M j) ≤ δ / 2 * listLen ε C₁ Rs M j := by
      refine (mul_le_mul_of_nonneg_left (hrank j) hC0.le).trans ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hC1' (Nat.cast_nonneg _)
    have h9 : C * dPow M (5 / 100000) * (listCount ε C₁ Rs M j * Real.log M) ≤
        δ / 2 * listLen ε C₁ Rs M j := by
      have := mul_le_mul_of_nonneg_left hkey (Nat.cast_nonneg (α := ℝ) (listCount ε C₁ Rs M j))
      rw [hn]
      linarith
    linarith
  · have hsum : ∑ j ∈ Finset.Icc 1 (cenJ C₁ Rs M), cenRank ε C₁ Rs M j ≤
        (cenJ C₁ Rs M : ℝ) * (ε * Rs / 10 * M * dPow M (-(2 / 100000))) := by
      have h8 : ∀ j ∈ Finset.Icc 1 (cenJ C₁ Rs M), cenRank ε C₁ Rs M j ≤
          ε * Rs / 10 * M * dPow M (-(2 / 100000)) := by
        intro j hj
        refine (hrank j).trans ((mul_le_mul_of_nonneg_left (hlen j (Finset.mem_Icc.1 hj).2)
          (hpos _).le).trans (le_of_eq ?_))
        rw [mul_left_comm, eligible_dPow_add hM0]
        norm_num
      refine (Finset.sum_le_sum h8).trans (le_of_eq ?_)
      rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, Nat.add_sub_cancel]
    have hJ : (cenJ C₁ Rs M : ℝ) ≤ (1 + 1 / Real.log Rs) * Real.log M := by
      refine hJle.trans (le_of_le_of_eq (b := Real.log M + Real.log M / Real.log Rs)
        (by linarith) (by ring))
    have hK : M ≤ C * K * Real.log M := (div_le_iff₀ (by linarith)).1 hKlo
    have h8 : A * Real.log M ^ 2 * dPow M (-(2 / 100000)) ≤ δ := by
      have h9 := mul_le_mul_of_nonneg_left h4 hδ.le
      rw [← mul_assoc, mul_div_cancel₀ _ hδ.ne'] at h9
      refine (mul_le_mul_of_nonneg_right h9 (hpos _).le).trans (le_of_eq ?_)
      rw [mul_assoc, eligible_dPow_add hM0, add_neg_cancel, eligible_dPow_eq hM0, zero_div,
        Real.rpow_zero, mul_one]
    refine hsum.trans ((mul_le_mul_of_nonneg_right hJ (mul_nonneg (by positivity)
      (hpos _).le)).trans ?_)
    have e : (1 + 1 / Real.log Rs) * Real.log M *
        (ε * Rs / 10 * M * dPow M (-(2 / 100000))) * (C * Real.log M) =
        A * Real.log M ^ 2 * dPow M (-(2 / 100000)) * M := by rw [hA]; ring
    refine le_of_mul_le_mul_right ?_ (mul_pos hC0 (by linarith : 0 < Real.log M))
    rw [e]
    refine (mul_le_mul_of_nonneg_right h8 hM0.le).trans ?_
    have := mul_le_mul_of_nonneg_left hK hδ.le
    linarith
  · have hH0 : (0 : ℝ) < listBlock M := lt_of_lt_of_le (by linarith) hHge
    have hlast : (lastLen M : ℝ) = lastCount M * listBlock M := by simp [lastLen]
    have hMD : M * dPow M (-(2 / 10000)) = dPow M (10000 - 2 / 10000) := by
      have e : dPow M 10000 = M := by
        rw [eligible_dPow_eq hM0, div_self (by norm_num), Real.rpow_one]
      have e2 := eligible_dPow_add hM0 10000 (-(2 / 10000))
      rw [e] at e2
      rw [e2]
      congr 1
    have h2H : 2 * (listBlock M : ℝ) ≤ M * dPow M (-(2 / 10000)) := by
      have h8 := mul_le_mul_of_nonneg_right h5 (hpos (135 / 100000)).le
      rw [eligible_dPow_add hM0, sub_add_cancel, ← hMD] at h8
      linarith
    have hge : M * dPow M (-(2 / 10000)) / 2 ≤ lastLen M := by
      have h8 := Nat.lt_floor_add_one (M * dPow M (-(2 / 10000)) / (listBlock M : ℝ))
      rw [div_lt_iff₀ hH0] at h8
      rw [hlast]
      unfold lastCount
      linarith
    have h8 : C * dPow M (5 / 100000) * (M * dPow M (-(35 / 100000))) ≤ δ / 2 * lastLen M := by
      have e : dPow M (5 / 100000) * dPow M (-(35 / 100000)) =
          dPow M (-(1 / 10000)) * dPow M (-(2 / 10000)) := by
        rw [eligible_dPow_add hM0, eligible_dPow_add hM0]
        norm_num
      have h9 : C * dPow M (-(1 / 10000)) ≤ δ / 4 := by
        have := mul_le_mul_of_nonneg_left h6 hC0.le
        rwa [mul_div_cancel₀ _ hC0.ne'] at this
      have h10 := mul_le_mul_of_nonneg_right h9 (mul_nonneg hM0.le (hpos (-(2 / 10000))).le)
      have h11 := mul_le_mul_of_nonneg_left hge (by positivity : (0 : ℝ) ≤ δ / 2)
      calc C * dPow M (5 / 100000) * (M * dPow M (-(35 / 100000)))
          = C * M * (dPow M (5 / 100000) * dPow M (-(35 / 100000))) := by ring
        _ = C * dPow M (-(1 / 10000)) * (M * dPow M (-(2 / 10000))) := by rw [e]; ring
        _ ≤ δ / 2 * lastLen M := by linarith
    have h9 : C * dPow M (5 / 100000) * (lastCount M * Real.log M) ≤ δ / 2 * lastLen M := by
      have := mul_le_mul_of_nonneg_left hkey (Nat.cast_nonneg (α := ℝ) (lastCount M))
      rw [hlast]
      linarith
    linarith

/-! ### Supertiles and translated lists -/

private theorem eligible_cyclicDist_triangle {N : ℕ} [NeZero N] (a b c : ZMod N) :
    cyclicDist a c ≤ cyclicDist a b + cyclicDist b c := by
  have h := transferSquares_torusDist_triangle (l := N) (a, 0) (b, 0) (c, 0)
  simpa [torusDist, cyclicDist] using h

private theorem eligible_indexDist_triangle {N₁ N₂ : ℕ} [NeZero N₁] [NeZero N₂]
    (A B C : TileIndex N₁ N₂) : indexDist A C ≤ indexDist A B + indexDist B C := by
  have h1 := eligible_cyclicDist_triangle A.1 B.1 C.1
  have h2 := eligible_cyclicDist_triangle A.2 B.2 C.2
  unfold indexDist
  omega

private theorem eligible_listFrom_shift {root t : ℤ × ℤ} {n h H : ℕ} {D : List (ℤ × ℤ)}
    (hD : IsListFrom root n h H D) : IsListFrom (root - t) n h H (D.map (· - t)) := by
  obtain ⟨σ, step, ray, sel, qs, lo, hi, h1, h2, h3, h4, rfl⟩ := hD
  refine ⟨σ, step, ray, sel, qs, lo, hi, h1, h2, h3, h4, ?_⟩
  unfold listSites
  rw [List.map_flatMap]
  congr 1
  funext j
  rw [List.map_map]
  refine List.map_congr_left fun q _ => ?_
  ext <;> simp <;> ring

private theorem eligible_listSpace_shift {L : ℕ} [NeZero L] {t : ℤ × ℤ} (ht : toSite L t = 0)
    {d : RespData L} {D : List (ℤ × ℤ)} {lam : ℝ}
    (h : ListSpace d (D.map (· - t)) lam) : ListSpace d D lam := by
  have h1 : ∀ z, toSite L (z - t) = toSite L z := fun z => by
    have e : toSite L (z - t) = toSite L z - toSite L t := by
      ext <;> simp [toSite]
    rw [e, ht, sub_zero]
  have h2 : listSet L (D.map (· - t)) = listSet L D := by
    unfold listSet
    rw [show (D.map (· - t)).toFinset = D.toFinset.image (· - t) by ext; simp,
      Finset.image_image]
    exact Finset.image_congr fun z _ => h1 z
  unfold ListSpace at h ⊢
  rwa [h2, List.length_map] at h

/-! ### The components of the run -/

private theorem eligible_K {lo : LowPar} {pr : CenPar} {e M : ℝ} (h : CenHost)
    (hOK : h.OK lo pr e M) (hCq : 1 ≤ lo.Cq) (hM : 1 ≤ M)
    (ha : (lo.Cq + 1) * Real.log M ≤ M ^ (1 / 4 : ℝ)) (hb : lo.Cq + 1 ≤ Real.log M) :
    M ^ (3 / 4 : ℝ) ≤ h.K M ∧ h.K M ≤ M ∧ M ≤ (lo.Cq + 1) * h.K M * Real.log M := by
  obtain ⟨hlog, h1, h2, -, -⟩ := hOK.range.1
  have hM0 : 0 < M := by linarith
  have hl0 : 0 < Real.log M := by linarith
  have h3 : M ≤ (lo.Cq + 1) * h.K M * Real.log M := (div_le_iff₀ hl0).1 h1
  refine ⟨?_, h2.trans ?_, h3⟩
  · have h4 : M ^ (3 / 4 : ℝ) * ((lo.Cq + 1) * Real.log M) ≤
        h.K M * ((lo.Cq + 1) * Real.log M) := by
      have h5 := mul_le_mul_of_nonneg_left ha (Real.rpow_nonneg hM0.le (3 / 4))
      rw [← Real.rpow_add hM0, show (3 / 4 : ℝ) + 1 / 4 = 1 by norm_num, Real.rpow_one] at h5
      linarith
    exact le_of_mul_le_mul_right h4 (mul_pos (by linarith) hl0)
  · rw [← mul_div_assoc, div_le_iff₀ hl0, mul_comm M]
    exact mul_le_mul_of_nonneg_right hb hM0.le

private theorem eligible_level {C₁ Rs M : ℝ} (hC : 0 ≤ C₁) (hR : 1 ≤ Rs) (hM : 0 ≤ Real.log M)
    {i j : ℕ} (hij : i ≤ j) : levelTime C₁ Rs M i ≤ levelTime C₁ Rs M j := by
  unfold levelTime
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR (Nat.sub_le_sub_right hij 1))
    (mul_nonneg hC hM)

private theorem eligible_level_ge {C₁ Rs M : ℝ} (hC : 0 ≤ C₁) (hR : 1 ≤ Rs)
    (hM : 0 ≤ Real.log M) (j : ℕ) : C₁ * Real.log M ≤ levelTime C₁ Rs M j := by
  unfold levelTime
  exact le_mul_of_one_le_right (mul_nonneg hC hM) (one_le_pow₀ hR)

private theorem eligible_exp_log {M : ℝ} (hM : 0 < M) {c T : ℝ} (h : c * Real.log M ≤ T) :
    M ^ c ≤ Real.exp T := by
  rw [Real.rpow_def_of_pos hM, mul_comm]
  exact Real.exp_le_exp.2 h

private theorem eligible_far {lo : LowPar} {pr : CenPar} {e M : ℝ} (h : CenHost)
    (hOK : h.OK lo pr e M) (hlog : 1 ≤ Real.log M) (hM : 1 ≤ M) (hC₁ : 2 ≤ pr.C₁)
    (ω : h.Ω) {m : ℕ} (hm : 1 ≤ m) (hmJ : m ≤ pr.J M) {A B : TileIndex h.N₁ h.N₂} (hAB : A ≠ B)
    (hn : ¬ ((h.gd pr M ω).act m).Adj A B) {x z : Site h.L} (hx : h.tile x = A)
    (hz : h.tile z = B) : Real.exp (10 * tN h.R m) < torusDist x z := by
  have hM0 : 0 < M := by linarith
  have hG : ¬ (h.Ga m).Adj A B := fun hc => hn (Or.inl hc)
  rcases hm.lt_or_eq' with hm2 | rfl
  · refine lt_of_not_ge fun hc => hG ((hOK.edges m hm2 A B).2.2 ⟨hAB, x, z, hx, hz, hc⟩)
  · have h5 : 6 ≤ indexDist A B := by
      by_contra hc
      exact hG ((hOK.first A B).2.2 ⟨hAB, by omega⟩)
    have h6 := (hOK.tiles A B x z hx hz).1
    have hσ : M ^ (30 * pr.C₁) ≤ M ^ (30 * pr.C₁) * Real.log M ^ 2 :=
      le_mul_of_one_le_right (Real.rpow_nonneg hM0.le _) (one_le_pow₀ hlog)
    have hσ0 : 0 < M ^ (30 * pr.C₁) := Real.rpow_pos_of_pos hM0 _
    have h7 : (5 : ℝ) ≤ (indexDist A B : ℝ) - 1 := by
      have : (6 : ℝ) ≤ indexDist A B := by exact_mod_cast h5
      linarith
    have h8 : Real.exp (10 * tN h.R 1) = M ^ (10 * pr.C₁) := by
      rw [hOK.nodes.1 1 le_rfl hmJ, Real.rpow_def_of_pos hM0]
      congr 1
      simp [levelTime]
      ring
    have h9 : M ^ (10 * pr.C₁) ≤ M ^ (30 * pr.C₁) :=
      Real.rpow_le_rpow_of_exponent_le hM (by linarith)
    have h10 := mul_le_mul_of_nonneg_right h7 (hσ0.le.trans hσ)
    rw [h8]
    linarith

private theorem eligible_adj {lo : LowPar} {pr : CenPar} {e M : ℝ} (h : CenHost)
    (hOK : h.OK lo pr e M) (hlog : 1 ≤ Real.log M) (hM : 1 ≤ M) (hC₁ : 2 ≤ pr.C₁)
    (hRs : 10 ≤ pr.Rs) (h12 : 12 * Real.log M ^ 2 ≤ M ^ (2 : ℝ)) (ω : h.Ω) {m : ℕ}
    (hm : 1 ≤ m) (hmJ : m ≤ pr.J M) {A B : TileIndex h.N₁ h.N₂} (hAB : A ≠ B)
    (h5 : indexDist A B ≤ 5) :
    ((h.gd pr M ω).act m).Adj A B := by
  have hM0 : 0 < M := by linarith
  refine Or.inl (show (h.Ga m).Adj A B from ?_)
  rcases hm.lt_or_eq' with hm2 | rfl
  · obtain ⟨x, hx⟩ := hOK.onto A
    obtain ⟨z, hz⟩ := hOK.onto B
    refine (hOK.edges m hm2 A B).2.2 ⟨hAB, x, z, hx, hz, ?_⟩
    have h6 := (hOK.tiles A B x z hx hz).2
    have hσ0 : 0 ≤ M ^ (30 * pr.C₁) * Real.log M ^ 2 :=
      mul_nonneg (Real.rpow_nonneg hM0.le _) (sq_nonneg _)
    have h7 : 2 * ((indexDist A B : ℝ) + 1) ≤ 12 := by
      have : (indexDist A B : ℝ) ≤ 5 := by exact_mod_cast h5
      linarith
    have h8 := mul_le_mul_of_nonneg_right h7 hσ0
    have h9 := mul_le_mul_of_nonneg_left h12 (Real.rpow_nonneg hM0.le (30 * pr.C₁))
    rw [← Real.rpow_add hM0] at h9
    have h10 : M ^ (30 * pr.C₁ + 2) ≤ M ^ (100 * pr.C₁) :=
      Real.rpow_le_rpow_of_exponent_le hM (by linarith)
    have h11 : M ^ (100 * pr.C₁) ≤ Real.exp (10 * tN h.R m) := by
      refine eligible_exp_log hM0 ?_
      have h13 := eligible_level (C₁ := pr.C₁) (Rs := pr.Rs) (M := M) (by linarith)
        (by linarith) (by linarith) (show 2 ≤ m from hm2)
      have h14 : levelTime pr.C₁ pr.Rs M 2 = pr.C₁ * Real.log M * pr.Rs := by simp [levelTime]
      have h15 := mul_le_mul_of_nonneg_left hRs
        (mul_nonneg (by linarith : (0 : ℝ) ≤ pr.C₁) (by linarith : (0 : ℝ) ≤ Real.log M))
      rw [hOK.nodes.1 m hm hmJ]
      linarith
    linarith
  · exact (hOK.first A B).2.2 ⟨hAB, h5⟩

private theorem eligible_mem_out {lo : LowPar} {pr : CenPar} {e M : ℝ} (h : CenHost)
    (hOK : h.OK lo pr e M) (hlog : 1 ≤ Real.log M) (hM : 1 ≤ M) (hC₁ : 2 ≤ pr.C₁)
    (hRs : 10 ≤ pr.Rs) (h12 : 12 * Real.log M ^ 2 ≤ M ^ (2 : ℝ)) (ω : h.Ω)
    (fail : ℕ → Finset (TileIndex h.N₁ h.N₂) → Prop) {x y : TileIndex h.N₁ h.N₂}
    (hy : 0 < (h.rs ω).B y) (h5 : indexDist x y ≤ 5) :
    ∀ j ≤ pr.J M, x ∈ (h.gd pr M ω).out fail j → y ∈ (h.gd pr M ω).out fail j := by
  intro j
  induction j with
  | zero => exact fun _ _ => ((h.gd pr M ω).graphs_mem_out_zero fail).2 hy
  | succ j ih =>
    intro hj hx
    rw [(h.gd pr M ω).graphs_mem_out_succ] at hx ⊢
    have hy' := ih (by omega) hx.1
    by_cases hxy : x = y
    · subst hxy
      exact hx
    have hadj := eligible_adj h hOK hlog hM hC₁ hRs h12 ω (m := j + 1) (by omega) hj hxy h5
    rw [graphs_compOf_adj hx.1 hy' hadj]
    exact ⟨hy', hx.2⟩

private theorem eligible_winCost {lo : LowPar} {pr : CenPar} {e M : ℝ} (h : CenHost)
    (hOK : h.OK lo pr e M) (hlog : 1 ≤ Real.log M) (hM : 1 < M) (hC₁ : 2 ≤ pr.C₁)
    (hRs : 10 ≤ pr.Rs) (h12 : 12 * Real.log M ^ 2 ≤ M ^ (2 : ℝ)) (ω : h.Ω) {j : ℕ}
    (hj1 : 1 ≤ j) (hjJ : j ≤ pr.J M) {P : Finset (TileIndex h.N₁ h.N₂)}
    (hE : (h.gd pr M ω).Elig (failR h.R h.rs pr.τ ω) j P) {x : Site h.L}
    (hx : x ∈ (h.rs ω).supp P) {D : List (ℤ × ℤ)} {n s H : ℕ}
    (hD : IsListFrom ((x.1.val : ℤ), (x.2.val : ℤ)) n s H D)
    (hlen : ((n * (2 * s + 1) : ℕ) : ℝ) ≤ M ^ (4 : ℝ)) :
    h.winCost pr M ω D ≤ cenU (pr.τ / 200) pr.C₁ pr.Rs M j := by
  classical
  have hM0 : 0 < M := by linarith
  have hr := hOK.resid ω
  obtain ⟨A₀, hA₀, hxA⟩ := Finset.mem_biUnion.1 hx
  have htx : h.tile x = A₀ := (hr A₀).2.2.1 x hxA
  have hsite : toSite h.L ((x.1.val : ℤ), (x.2.val : ℤ)) = x := by
    ext <;> simp [toSite]
  unfold CenHost.winCost
  rw [← Finset.sum_filter_ne_zero]
  refine (Finset.sum_le_sum_of_subset_of_nonneg (t := P) (fun A hA => ?_)
    fun A _ _ => (hr A).1).trans hE.2.2
  rw [Finset.mem_filter, Finset.mem_filter] at hA
  obtain ⟨⟨-, -, z, hz, hzA⟩, hBne⟩ := hA
  have hB : 0 < (h.rs ω).B A := lt_of_le_of_ne (hr A).1 (Ne.symm hBne)
  have hxz : torusDist x z ≤ 0 + n * (2 * s + 1) :=
    list_margin hD (x := x) (r := 0) (by rw [hsite, torusDist_self]) z hz
  have h1 : indexDist A₀ (h.tile z) ≤ 1 := by
    by_contra hc
    have h2 := (hOK.tiles A₀ (h.tile z) x z htx rfl).1
    have h3 : (1 : ℝ) ≤ (indexDist A₀ (h.tile z) : ℝ) - 1 := by
      have : (2 : ℝ) ≤ indexDist A₀ (h.tile z) := by exact_mod_cast (show 2 ≤ _ by omega)
      linarith
    have hσ : M ^ (30 * pr.C₁) ≤ M ^ (30 * pr.C₁) * Real.log M ^ 2 :=
      le_mul_of_one_le_right (Real.rpow_nonneg hM0.le _) (one_le_pow₀ hlog)
    have h4 : M ^ (4 : ℝ) < M ^ (30 * pr.C₁) :=
      Real.rpow_lt_rpow_of_exponent_lt hM (by linarith)
    have h6 : (torusDist x z : ℝ) ≤ ((n * (2 * s + 1) : ℕ) : ℝ) := by
      exact_mod_cast (by omega : torusDist x z ≤ n * (2 * s + 1))
    have h7 := mul_le_mul_of_nonneg_right h3
      (mul_nonneg (Real.rpow_nonneg hM0.le (30 * pr.C₁)) (sq_nonneg (Real.log M)))
    linarith
  have h2 : indexDist A₀ A ≤ 5 := by
    have := eligible_indexDist_triangle A₀ (h.tile z) A
    omega
  by_cases hA : A = A₀
  · exact hA ▸ hA₀
  have hA₀out := graphs_subset hE.1 hA₀
  have hAout := eligible_mem_out h hOK hlog hM.le hC₁ hRs h12 ω _ hB h2 (j - 1) (by omega) hA₀out
  have hadj := eligible_adj h hOK hlog hM.le hC₁ hRs h12 ω (m := j) hj1 hjJ (Ne.symm hA) h2
  rw [← graphs_eq_compOf hE.1 hA₀, ← graphs_compOf_adj hA₀out hAout hadj]
  exact graphs_self_mem _ hAout

private theorem eligible_sep {lo : LowPar} {pr : CenPar} {e M : ℝ} (h : CenHost)
    (hOK : h.OK lo pr e M) (hlog : 1 ≤ Real.log M) (hM : 1 ≤ M) (hC₁ : 2 ≤ pr.C₁) (ω : h.Ω)
    {m : ℕ} (hm : 1 ≤ m) (hmJ : m ≤ pr.J M) {P Q : Finset (TileIndex h.N₁ h.N₂)}
    (hP : (h.gd pr M ω).Elig (failR h.R h.rs pr.τ ω) m P)
    (hQ : (h.gd pr M ω).Elig (failR h.R h.rs pr.τ ω) m Q) (hPQ : P ≠ Q) :
    Separated ((h.rs ω).supp P) ((h.rs ω).supp Q) (tN h.R m) := by
  intro x hx z hz
  have hr := hOK.resid ω
  obtain ⟨A, hA, hxA⟩ := Finset.mem_biUnion.1 hx
  obtain ⟨B, hB, hzB⟩ := Finset.mem_biUnion.1 hz
  have hAB : A ≠ B := by
    rintro rfl
    exact hPQ ((graphs_eq_compOf hP.1 hA).symm.trans (graphs_eq_compOf hQ.1 hB))
  refine eligible_far h hOK hlog hM hC₁ ω hm hmJ hAB (fun hadj => hPQ ?_)
    ((hr A).2.2.1 x hxA) ((hr B).2.2.1 z hzB)
  rw [← graphs_eq_compOf hP.1 hA, ← graphs_eq_compOf hQ.1 hB,
    graphs_compOf_adj (graphs_subset hP.1 hA) (graphs_subset hQ.1 hB) hadj]

private theorem eligible_passed {lo : LowPar} {pr : CenPar} {e M : ℝ} (h : CenHost)
    (hOK : h.OK lo pr e M) (hlog : 1 ≤ Real.log M) (hM : 1 ≤ M) (hC₁ : 2 ≤ pr.C₁) (ω : h.Ω)
    {m j : ℕ} (hm : 1 ≤ m) (hmj : m < j) (hjJ : j ≤ pr.J M)
    {P Q : Finset (TileIndex h.N₁ h.N₂)}
    (hP : (h.gd pr M ω).Elig (failR h.R h.rs pr.τ ω) j P)
    (hQ : (h.gd pr M ω).Elig (failR h.R h.rs pr.τ ω) m Q) (hT : Tests h.R h.rs pr.τ ω m Q)
    {x z : Site h.L} (hx : x ∈ (h.rs ω).supp Q) (hz : z ∈ (h.rs ω).supp P) :
    Real.exp (10 * tN h.R m) < torusDist x z := by
  have hr := hOK.resid ω
  obtain ⟨A, hA, hxA⟩ := Finset.mem_biUnion.1 hx
  obtain ⟨B, hB, hzB⟩ := Finset.mem_biUnion.1 hz
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have hQ1 : Q ∈ comps ((h.gd pr M ω).act (k + 1)) ((h.gd pr M ω).out
      (failR h.R h.rs pr.τ ω) k) := hQ.1
  have hgone : ∀ y ∈ Q, y ∉ (h.gd pr M ω).out (failR h.R h.rs pr.τ ω) (k + 1) := by
    intro y hy hc
    rw [(h.gd pr M ω).graphs_mem_out_succ, graphs_eq_compOf hQ1 hy] at hc
    exact hc.2.elim (fun h1 => h1 hQ.2) fun h1 => h1 hT
  have hBout : B ∈ (h.gd pr M ω).out (failR h.R h.rs pr.τ ω) (k + 1) :=
    (h.gd pr M ω).graphs_out_anti _ (by omega : k + 1 ≤ j - 1) (graphs_subset hP.1 hB)
  have hAB : A ≠ B := fun hc => hgone A hA (hc ▸ hBout)
  refine eligible_far h hOK hlog hM hC₁ ω hm (by omega) hAB (fun hadj => ?_)
    ((hr A).2.2.1 x hxA) ((hr B).2.2.1 z hzB)
  have hAout := graphs_subset hQ1 hA
  have hBk := (h.gd pr M ω).graphs_out_anti (failR h.R h.rs pr.τ ω) (Nat.le_succ k) hBout
  have hBQ : B ∈ Q := by
    rw [← graphs_eq_compOf hQ1 hA, ← graphs_compOf_adj hAout hBk hadj]
    exact graphs_self_mem _ hBk
  exact hgone B hBQ hBout

/-! ### The legs before the joint stop -/

private theorem eligible_alive_succ {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type}
    [∀ k, MeasurableSpace (Ωs k)] (r : Run l n Ωs) (ω : GridSpace (Site l) n Ωs) (j : ℕ)
    (h : (r.st ω (j + 1)).1 = true) :
    (r.st ω j).1 = true ∧ (r.st ω j).2 ∈ r.guard ω (r.k₀ + j) := by
  unfold Run.st at h ⊢
  rw [frozenSeq] at h
  dsimp only at h
  split_ifs at h with hc
  exact ⟨hc.1, hc.2.1⟩

private theorem eligible_alive {lo : LowPar} {pr : CenPar} {e M : ℝ} (h : CenHost)
    (hOK : h.OK lo pr e M) (ω : h.Ω) {j₀ : ℕ} (hj₀ : j₀ ≤ pr.J M)
    (hreach : h.Reach ω (j₀ + 1)) {i : ℕ} (hi : i < j₀) {j : ℕ}
    (hj : j ≤ h.R.ret (i + 1) - h.R.ret i) :
    ((h.R.leg i).st ω j).1 = true ∧
      ((h.R.leg i).st ω j).2 ∈ (h.R.leg i).guard ω ((h.R.leg i).k₀ + j) := by
  have hmono : StrictMono h.R.ret := hOK.coh.1
  have h0 : h.R.ret 0 ≤ h.R.ret j₀ := hmono.monotone (Nat.zero_le _)
  have h1 : h.R.ret j₀ < h.R.ret (j₀ + 1) := hmono (Nat.lt_succ_self _)
  have hu : h.R.ret j₀ - h.R.ret 0 < h.R.uStop ω := by
    unfold CenHost.Reach at hreach
    omega
  have ha : h.R.AliveTo ω (h.R.legIdx (h.R.ret 0 + (h.R.ret j₀ - h.R.ret 0)))
      (h.R.ret 0 + (h.R.ret j₀ - h.R.ret 0) + 1) := by
    have hcap : h.R.uStop ω ≤ min (h.R.ret (h.R.J + 1)) h.n - h.R.ret 0 := by
      unfold LegRun.uStop
      exact firstBad_le _ _ _
    have hnot : ¬ h.R.uStop ω ≤ h.R.ret j₀ - h.R.ret 0 := by omega
    unfold LegRun.uStop at hnot
    rw [firstBad_le_iff] at hnot
    push Not at hnot
    exact hnot.2 _ le_rfl (by omega)
  rw [Nat.add_sub_cancel' h0] at ha
  have hidx : h.R.legIdx (h.R.ret j₀) = j₀ := by
    have h2 : returns_idx h.R.ret (h.R.ret j₀) = j₀ :=
      IsLeast.csInf_eq ⟨h1, fun i hi => Nat.lt_succ_iff.1 (hmono.lt_iff_lt.1 hi)⟩
    have hJ : h.R.J = pr.J M + 1 := hOK.comp.1
    unfold LegRun.legIdx
    rw [h2, hJ]
    omega
  rw [hidx] at ha
  have h3 : h.R.ret i < h.R.ret (i + 1) := hmono (Nat.lt_succ_self _)
  have hk : (h.R.leg i).k₀ = h.R.ret i := hOK.coh.2.1 i
  have h4 := ha i hi.le (h.R.ret i + j + 1) (by omega) (by rw [ite_eq_left hi]; omega)
  rw [show h.R.ret i + j + 1 - h.R.ret i = j + 1 by omega] at h4
  exact eligible_alive_succ _ ω j h4

private theorem eligible_stops {lo : LowPar} {pr : CenPar} {e M : ℝ} (h : CenHost)
    (hOK : h.OK lo pr e M) : ∃ τs : ℕ → h.Ω → ℕ,
    (∀ i ≤ pr.J M, (h.R.leg i).IsStop (τs i) ∧ (h.R.leg i).AliveBefore (τs i)) ∧
    ∀ i ≤ pr.J M, ∀ ω : h.Ω, (∀ j ≤ h.R.ret (i + 1) - h.R.ret i,
      ((h.R.leg i).st ω j).1 = true ∧
        ((h.R.leg i).st ω j).2 ∈ (h.R.leg i).guard ω ((h.R.leg i).k₀ + j)) →
      h.R.ret (i + 1) - h.R.ret i < τs i ω := by
  obtain ⟨Ng, hH⟩ := hOK.hyps
  have hmono : StrictMono h.R.ret := hOK.coh.1
  have key : ∀ i, ∃ τ : h.Ω → ℕ, i ≤ pr.J M → (h.R.leg i).IsStop τ ∧
      (h.R.leg i).AliveBefore τ ∧ ∀ ω : h.Ω, (∀ j ≤ h.R.ret (i + 1) - h.R.ret i,
        ((h.R.leg i).st ω j).1 = true ∧
          ((h.R.leg i).st ω j).2 ∈ (h.R.leg i).guard ω ((h.R.leg i).k₀ + j)) →
        h.R.ret (i + 1) - h.R.ret i < τ ω := by
    intro i
    by_cases hi : i ≤ pr.J M
    swap
    · exact ⟨fun _ => 0, fun h => absurd h hi⟩
    have h1 : h.R.ret i < h.R.ret (i + 1) := hmono (Nat.lt_succ_self _)
    have h2 : h.R.ret (i + 1) ≤ h.R.ret (pr.J M + 1) := hmono.monotone (by omega)
    have h3 := hOK.nodes.2.2
    have hk : (h.R.leg i).k₀ = h.R.ret i := hOK.coh.2.1 i
    obtain ⟨τ, t1, t2, -, t4⟩ := unifLegGood_stop (h.R.leg i)
      (fun j ω => ((h.R.leg i).st ω j).1 = true ∧
        ((h.R.leg i).st ω j).2 ∈ (h.R.leg i).guard ω ((h.R.leg i).k₀ + j))
      (h.R.ret (i + 1) - h.R.ret i + 1)
      (unifLegGood_aliveGuard_meas _ _ _ _ _ _ _ (hH i)) (by omega) fun _ _ h => h
    refine ⟨τ, fun _ => ⟨t1, t2, fun ω hω => ?_⟩⟩
    rw [t4 ω fun j hj => hω j (by omega)]
    omega
  choose τs hτs using key
  exact ⟨τs, fun i hi => ⟨(hτs i hi).1, (hτs i hi).2.1⟩, fun i hi => (hτs i hi).2.2⟩

/-! ### Across a return -/

private theorem eligible_ordComp_mono {L : ℕ} [NeZero L] {Δ : Matrix (Site L) (Site L) ℂ}
    {F : Finset (Site L)} {r : ℕ} {K K' : ℝ} (h : OrdComp Δ F r K) (hK : K ≤ K') :
    OrdComp Δ F r K' := by
  obtain ⟨⟨h1, h2, t, h3, h4, h5⟩, ⟨h6, h7⟩, h8⟩ := h
  exact ⟨⟨h1, h2, t, h3, h4, h5.trans hK⟩, ⟨fun x z h => h6 x z (lt_of_le_of_lt hK h),
    fun x => (h7 x).trans hK⟩, h8⟩

private theorem eligible_ordComp_zero {L : ℕ} [NeZero L] (r : ℕ) {K : ℝ} (hK : 0 ≤ K) :
    OrdComp (0 : Matrix (Site L) (Site L) ℂ) ∅ r K := by
  refine ⟨⟨fun _ _ _ => rfl, ⟨isHermitian_zero, fun _ _ => rfl⟩, 0, le_rfl,
    eligible_opNormLe (by simp), by simpa using hK⟩, ⟨fun _ _ _ => rfl, fun x => by simpa using hK⟩,
    by simp⟩

private theorem eligible_fourth {L : ℕ} [NeZero L] (c c' : Site L → ℝ) (hc : ∀ a, 0 ≤ c a)
    (hc' : ∀ a, 0 ≤ c' a) (w w' : Site L → ℂ) {B : ℝ} (hB : 0 ≤ B)
    (h : ∑ a, ‖w' a / ((c' a ^ (1 / 4 : ℝ) : ℝ) : ℂ) -
      w a / ((c a ^ (1 / 4 : ℝ) : ℝ) : ℂ)‖ ^ 4 ≤ B ^ 4) :
    |fourthC c' w' ^ (1 / 4 : ℝ) - fourthC c w ^ (1 / 4 : ℝ)| ≤ B := by
  have : Fact ((1 : ENNReal) ≤ 4) := ⟨by norm_num⟩
  have hn : ∀ u : Site L → ℂ, ‖WithLp.toLp 4 u‖ = (∑ a, ‖u a‖ ^ 4) ^ (1 / 4 : ℝ) := by
    intro u
    rw [PiLp.norm_eq_sum (by norm_num)]
    norm_num [Real.rpow_natCast]
  have hf : ∀ (c : Site L → ℝ), (∀ a, 0 ≤ c a) → ∀ w : Site L → ℂ,
      fourthC c w = ∑ a, ‖w a / ((c a ^ (1 / 4 : ℝ) : ℝ) : ℂ)‖ ^ 4 := by
    intro c hc w
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (hc a) _), div_pow,
      ← Real.rpow_natCast (c a ^ (1 / 4 : ℝ)), ← Real.rpow_mul (hc a)]
    norm_num
  rw [hf c' hc', hf c hc, ← hn, ← hn]
  refine (abs_norm_sub_norm_le _ _).trans ?_
  rw [← WithLp.toLp_sub, hn]
  refine (Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ => by positivity) h
    (by norm_num)).trans (le_of_eq ?_)
  rw [← Real.rpow_natCast B 4, ← Real.rpow_mul hB]
  norm_num

private theorem eligible_jump (lo : LowPar) (hlo : lo.OK) (k : ℕ) (hk : 600 ≤ k)
    {H₁ τ α H₂ : ℝ} (hH₁ : 1 ≤ H₁) (hτ : 0 < τ)
    (hτ' : τ ≤ min (1 / 40000) (1 / (1000 * ((k : ℝ) + 15)))) (hα : 0 < α)
    (hα' : α ≤ τ / 10 ^ 5) (hH₂ : 1 ≤ H₂) :
    ∃ δ s Clog m₀ : ℝ, 0 < δ ∧ 0 < s ∧ ∀ (pr : CenPar) (e M : ℝ) (h : CenHost),
      h.OK lo pr e M → pr.k = k → pr.H₁ = H₁ → pr.τ = τ → pr.α = α → pr.H₂ = H₂ →
      4000 * (lo.D₂ + 1) ≤ pr.C₁ → 2 * Clog ≤ pr.C₁ → 10 ≤ pr.Rs → pr.cv ≤ 1 →
      (lo.Cq + 1) * Real.log M ≤ M ^ (1 / 4 : ℝ) → lo.Cq + 1 ≤ Real.log M →
      m₀ ≤ M ^ (1 / 2 : ℝ) → lo.κp ≤ M → 1 / min lo.ρ₀ lo.κm ≤ M ^ (1 / 2 : ℝ) →
      levelTime pr.C₁ pr.Rs M (pr.J M) ≤ lastTime M → Real.log M ≤ lastTime M → 8 ≤ M →
      (∀ m, 1 ≤ m → m ≤ pr.J M →
        2 * (⌊cenRank (pr.τ / 200) pr.C₁ pr.Rs M m⌋₊ : ℝ) ≤ s * h.K M) →
      (∀ (ω : h.Ω) (P : Finset (TileIndex h.N₁ h.N₂)), (∀ x ∈ P, x ∉ (h.gd pr M ω).marked) →
        ∀ m, 1 ≤ m → m ≤ pr.J M →
        ∑ A ∈ P, (h.rs ω).B A ≤ cenU (pr.τ / 200) pr.C₁ pr.Rs M m →
        OrdComp ((h.rs ω).Δ P) ((h.rs ω).supp P)
          ⌊cenRank (pr.τ / 200) pr.C₁ pr.Rs M m⌋₊ (M ^ (lo.D₂ + 2))) →
      ∀ ω ∈ h.warm, ∀ i, i + 1 ≤ pr.J M →
      RetGood h.R ω h.cg (tN h.R) pr.α lo.gp.q pr.H₂ pr.H₂ pr.k (fun _ => pr.H₁) h.ms
        lo.ρ₀ lo.κm (i + 1) →
      ((h.R.leg (i + 1)).st ω 0).2 ∈ (h.R.leg (i + 1)).guard ω ((h.R.leg (i + 1)).k₀ + 0) →
      ∀ (md : ℕ) (S : Matrix (Site h.L) (Fin md) ℝ) (U : Finset (Site h.L)),
      (∀ x, x ∉ U → ∀ a, S x a = 0) →
      (∀ c < h.R.nc i, h.R.acc i c ω → ∀ x ∈ h.R.supp i c ω, ∀ u ∈ U,
        Real.exp (8 * tN h.R (i + 1)) ≤ torusDist x u) →
      JumpClose h.R S δ i ω := by
  obtain ⟨hq, -, -, hκm, hκm4, hκp, hρ, -, -, -, -, -, -, hcq, -, hCq, -, -, hD₂, -⟩ := hlo
  have hκ : 0 < lo.κm ∧ lo.κm ≤ lo.κp := ⟨hκm, by linarith⟩
  set ρ₁ := min lo.ρ₀ lo.κm with hρ₁def
  have hρ₁ : 0 < ρ₁ ∧ ρ₁ ≤ lo.κm := ⟨lt_min hρ hκm, min_le_right _ _⟩
  set Cm := max lo.Cm 0 with hCmdef
  have hCm : 0 ≤ Cm := le_max_right _ _
  have hchi : 0 < (Cm + 1 / 4) ^ 2 * (lo.κp + 1) ^ 2 :=
    mul_pos (pow_pos (by linarith) 2) (pow_pos (by linarith) 2)
  have hclo : 0 < min ((1 - 1 / 4) ^ 2 * ρ₁ ^ 2) ((Cm + 1 / 4) ^ 2 * (lo.κp + 1) ^ 2) :=
    lt_min (mul_pos (by norm_num) (pow_pos hρ₁.1 2)) hchi
  have hτb : τ ≤ min ((1 / 200 : ℝ) / 200) (1 / (1000 * ((k : ℝ) + 15))) :=
    le_min ((hτ'.trans (min_le_left _ _)).trans_eq (by norm_num)) (hτ'.trans (min_le_right _ _))
  have hατ : α ≤ τ / 100 :=
    hα'.trans (div_le_div_of_nonneg_left hτ.le (by norm_num) (by norm_num))
  obtain ⟨δ, s, Clog, m₀, hδ, hs, htr⟩ := transfer_locality lo.κm lo.κp
    (min ((1 - 1 / 4) ^ 2 * ρ₁ ^ 2) ((Cm + 1 / 4) ^ 2 * (lo.κp + 1) ^ 2))
    ((Cm + 1 / 4) ^ 2 * (lo.κp + 1) ^ 2) hκ ⟨hclo, min_le_right _ _⟩ k (fun _ => H₁)
    (by omega) monotone_const (fun _ => hH₁) lo.gp.q H₂ H₂ (1 / 200) τ α (2 * lo.D₂) 1
    (by rw [hq]; norm_num) (by rw [hq]; norm_num) (by linarith) (by linarith) (by norm_num)
    le_rfl hτ hτb hα hατ (by linarith) one_pos le_rfl
  refine ⟨δ, s, Clog, m₀, hδ, hs, ?_⟩
  intro pr e M h hOK hk' hH₁' hτ'' hα'' hH₂' hC₁ hClog hRs hcv ha hb hm₀ hκpM hρM hTJ hlogT h8
    hrank hcomp' ω hω i hiJ hRet hguard md S U hS hsep
  subst hk' hH₁' hτ'' hα'' hH₂'
  have hM1 : 1 ≤ M := by linarith
  have hM0 : 0 < M := by linarith
  have hlog : 1 ≤ Real.log M := hOK.range.1.1
  have hC₁2 : 2 ≤ pr.C₁ := by linarith
  obtain ⟨hK34, hKM, -⟩ := eligible_K h hOK hCq hM1 ha hb
  have hK1 : 1 ≤ h.K M := (Real.one_le_rpow hM1 (by norm_num)).trans hK34
  have hK0 : 0 < h.K M := by linarith
  have hKhalf : M ^ (1 / 2 : ℝ) ≤ h.K M :=
    (Real.rpow_le_rpow_of_exponent_le hM1 (by norm_num)).trans hK34
  have hm : 1 ≤ i + 1 := by omega
  set T := tN h.R (i + 1) with hTdef
  have hTl : T = levelTime pr.C₁ pr.Rs M (i + 1) := hOK.nodes.1 _ hm hiJ
  have hTge : pr.C₁ * Real.log M ≤ T :=
    hTl ▸ eligible_level_ge (by linarith) (by linarith) (by linarith) _
  have hTle : T ≤ lastTime M :=
    hTl ▸ (eligible_level (by linarith) (by linarith) (by linarith) hiJ).trans hTJ
  have hvol : 100 * lastTime M ≤ pVol h.L := hOK.vol.2
  have hC₁T : 4000 * (lo.D₂ + 1) * Real.log M ≤ T :=
    (mul_le_mul_of_nonneg_right hC₁ (by linarith)).trans hTge
  have h4T : 4 * Real.log M ≤ T :=
    (mul_le_mul_of_nonneg_right (by linarith : (4 : ℝ) ≤ 4000 * (lo.D₂ + 1))
      (by linarith)).trans hC₁T
  have hT1 : 1 ≤ T := by linarith
  set H0 := (h.R.leg i).H0 ω with hH0def
  set Z := ((h.R.leg i).st ω (h.R.ret (i + 1) - h.R.ret i)).2 with hZdef
  set E := (h.R.leg 0).E with hEdef
  have hkk : ∀ j, (h.R.leg j).k₀ = h.R.ret j := hOK.coh.2.1
  have hsame := hOK.coh.2.2.1
  have hγi : ∀ j, (h.R.leg j).γ = 1 / h.K M := fun j => (hsame j).2.1.trans hOK.scale.2
  have hEi : ∀ j, (h.R.leg j).E = E := fun j => (hsame j).1
  have hgi : ∀ j, (h.R.leg j).g = (h.R.leg 0).g := fun j => (hsame j).2.2.2.1
  have hmono : StrictMono h.R.ret := hOK.coh.1
  have hret : h.R.ret i < h.R.ret (i + 1) := hmono (Nat.lt_succ_self _)
  have ht : (h.R.leg i).t (h.R.ret (i + 1) - h.R.ret i) = T := by
    unfold Run.t
    rw [hgi, hkk, Nat.add_sub_cancel' hret.le]
    rfl
  set d := stateData' H0 E (1 / h.K M) (Z, T) with hddef
  have hd : h.R.datAt ω i (h.R.ret (i + 1)) = d := by
    unfold LegRun.datAt Run.dat
    rw [hEi, hγi, ht]
  obtain ⟨Ng, hH⟩ := hOK.hyps
  have hsymi : RealSym H0 := (hH i).2.1.2 ω
  have hsym1 : RealSym ((h.R.leg (i + 1)).H0 ω) := (hH (i + 1)).2.1.2 ω
  have hγ0 : (0 : ℝ) < 1 / h.K M := one_div_pos.2 hK0
  have hγ1 : 1 / h.K M ≤ 1 := by rw [div_le_one hK0]; exact hK1
  have hγinv : 1 / (1 / h.K M) = h.K M := one_div_one_div _
  have hell : Spatial.ellAt (1 / (1 / h.K M)) T = h.K M * Real.exp (T / 2) := by
    rw [hγinv]
    rfl
  have hexp2 : M ^ (2 : ℝ) ≤ Real.exp (T / 2) := eligible_exp_log hM0 (by linarith)
  have hdiam : lo.κp * Spatial.ellAt (1 / (1 / h.K M)) T ≤ Real.exp T := by
    rw [hell]
    have h1 : lo.κp * h.K M ≤ Real.exp (T / 2) := by
      refine (mul_le_mul hκpM hKM hK0.le hM0.le).trans (le_trans (le_of_eq ?_) hexp2)
      rw [Real.rpow_two, sq]
    have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (T / 2)).le
    rw [← Real.exp_add, add_halves] at h2
    linarith
  set P := h.K M ^ (2 * lo.D₂) with hPdef
  have hmax : max (2 * lo.D₂) 1 = 2 * lo.D₂ := max_eq_left (by linarith)
  have hP1 : 1 ≤ P := Real.one_le_rpow hK1 (by linarith)
  have hch : Real.exp (-(1 / 200 * T)) * (P + P ^ 2 * Real.exp (5 * pr.τ * T)) ^ 2 *
      (P * Real.exp (pr.α * T) + Real.exp (-(1 / 200 * T))) ≤ 1 := by
    have hτT : 0 ≤ pr.τ * T := mul_nonneg hτ.le (by linarith)
    have hαT : 0 ≤ pr.α * T := mul_nonneg hα.le (by linarith)
    have e1 : P + P ^ 2 * Real.exp (5 * pr.τ * T) ≤ 2 * (P ^ 2 * Real.exp (5 * pr.τ * T)) := by
      have : P ≤ P ^ 2 * Real.exp (5 * pr.τ * T) :=
        (le_self_pow₀ hP1 two_ne_zero).trans (le_mul_of_one_le_right (by positivity)
          (Real.one_le_exp (by linarith)))
      linarith
    have e2 : P * Real.exp (pr.α * T) + Real.exp (-(1 / 200 * T)) ≤
        2 * (P * Real.exp (pr.α * T)) := by
      have h1 : Real.exp (-(1 / 200 * T)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
      have h2 : 1 ≤ P * Real.exp (pr.α * T) :=
        one_le_mul_of_one_le_of_one_le hP1 (Real.one_le_exp hαT)
      linarith
    have e3 : 8 * P ^ 5 ≤ Real.exp (T / 250) := by
      have h1 : P ^ 5 ≤ M ^ (10 * lo.D₂) := by
        have h0 : P ≤ M ^ (2 * lo.D₂) := Real.rpow_le_rpow hK0.le hKM (by linarith)
        refine (pow_le_pow_left₀ (by linarith) h0 5).trans (le_of_eq ?_)
        rw [← Real.rpow_natCast, ← Real.rpow_mul hM0.le]
        congr 1
        push_cast
        ring
      have h2 : 8 * M ^ (10 * lo.D₂) ≤ M ^ (10 * lo.D₂ + 1) := by
        rw [Real.rpow_add hM0, Real.rpow_one, mul_comm (M ^ (10 * lo.D₂))]
        exact mul_le_mul_of_nonneg_right h8 (Real.rpow_nonneg hM0.le _)
      have h3 : M ^ (10 * lo.D₂ + 1) ≤ Real.exp (T / 250) := by
        refine eligible_exp_log hM0 ?_
        have := mul_le_mul_of_nonneg_right
          (by linarith : 250 * (10 * lo.D₂ + 1) ≤ 4000 * (lo.D₂ + 1))
          (by linarith : (0 : ℝ) ≤ Real.log M)
        linarith
      linarith
    have e4 : -(1 / 200 * T) + 10 * (pr.τ * T) + pr.α * T ≤ -(T / 250) := by
      have h1 : pr.τ ≤ 1 / 40000 := hτ'.trans (min_le_left _ _)
      have h2 : pr.α ≤ 1 / 40000 := by
        refine hα'.trans (le_trans (div_le_self hτ.le (by norm_num)) h1)
      have := mul_le_mul_of_nonneg_right h1 (by linarith : (0 : ℝ) ≤ T)
      have := mul_le_mul_of_nonneg_right h2 (by linarith : (0 : ℝ) ≤ T)
      linarith
    calc Real.exp (-(1 / 200 * T)) * (P + P ^ 2 * Real.exp (5 * pr.τ * T)) ^ 2 *
          (P * Real.exp (pr.α * T) + Real.exp (-(1 / 200 * T)))
        ≤ Real.exp (-(1 / 200 * T)) * (2 * (P ^ 2 * Real.exp (5 * pr.τ * T))) ^ 2 *
          (2 * (P * Real.exp (pr.α * T))) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) e1 2)
            (Real.exp_pos _).le) e2 (by positivity) (by positivity)
      _ = 8 * P ^ 5 * Real.exp (-(1 / 200 * T) + 10 * (pr.τ * T) + pr.α * T) := by
          have h1 : Real.exp (5 * pr.τ * T) ^ 2 = Real.exp (10 * (pr.τ * T)) := by
            rw [← Real.exp_natCast_mul]
            congr 1
            push_cast
            ring
          rw [Real.exp_add, Real.exp_add, ← h1]
          ring
      _ ≤ 8 * P ^ 5 * Real.exp (-(T / 250)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 e4) (by positivity)
      _ ≤ Real.exp (T / 250) * Real.exp (-(T / 250)) :=
          mul_le_mul_of_nonneg_right e3 (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hρℓ : 1 ≤ ρ₁ * Spatial.ellAt (1 / (1 / h.K M)) T := by
    rw [hell, mul_comm]
    refine (div_le_iff₀ hρ₁.1).1 (hρM.trans (hKhalf.trans ?_))
    exact le_mul_of_one_le_right hK0.le (Real.one_le_exp (by linarith))
  have hℓl : Spatial.ellAt (1 / (1 / h.K M)) T ≤ (h.L : ℝ) := by
    rw [hell]
    have hL : (0 : ℝ) < h.L := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne h.L)
    have hp : pVol h.L = 1 + 2 * Real.log h.L := by
      unfold pVol
      rw [Real.log_pow]
      norm_num
    have h1 : Real.log (h.K M) ≤ Real.log M := Real.log_le_log hK0 hKM
    have h2 : Real.log (h.K M) + T / 2 ≤ Real.log h.L := by linarith
    calc h.K M * Real.exp (T / 2) = Real.exp (Real.log (h.K M) + T / 2) := by
          rw [Real.exp_add, Real.exp_log hK0]
      _ ≤ Real.exp (Real.log h.L) := Real.exp_le_exp.2 h2
      _ = h.L := Real.exp_log hL
  have hHR : HopRange H0 ((1 / (1 / h.K M)) ^ (2 * lo.D₂)) := by
    rw [hγinv]
    exact hOK.hop i ω
  have hcomp := hOK.comp.2.2 (i + 1) hm hiJ
  simp only [Nat.add_sub_cancel] at hcomp
  obtain ⟨hnc, hcP⟩ := hcomp
  have hindex : ∀ c < h.R.nc i, ∃ Q : Finset (TileIndex h.N₁ h.N₂),
      (Fintype.equivFin (Finset (TileIndex h.N₁ h.N₂)) Q : ℕ) = c := by
    intro c hc
    rw [hnc] at hc
    exact ⟨(Fintype.equivFin _).symm ⟨c, hc⟩, by rw [Equiv.apply_symm_apply]⟩
  have hKpol : M ^ (lo.D₂ + 2) ≤ P := by
    refine (Real.rpow_le_rpow_of_exponent_le hM1 (by linarith : lo.D₂ + 2 ≤
      3 / 4 * (2 * lo.D₂))).trans ?_
    rw [Real.rpow_mul hM0.le]
    exact Real.rpow_le_rpow (Real.rpow_nonneg hM0.le _) hK34 (by linarith)
  set r := ⌊cenRank (pr.τ / 200) pr.C₁ pr.Rs M (i + 1)⌋₊ with hrdef
  have hOC : ∀ c < h.R.nc i, OrdComp (h.R.comp i c ω) (h.R.supp i c ω) r P := by
    intro c hc
    obtain ⟨Q, hQ⟩ := hindex c hc
    obtain ⟨c1, c2, -⟩ := hcP Q ω
    rw [hQ] at c1 c2
    rw [c1, c2]
    split_ifs with he
    · exact eligible_ordComp_mono (hcomp' ω Q (he.2.1 hiJ) (i + 1) hm hiJ he.2.2) hKpol
    · exact eligible_ordComp_zero r (by linarith)
  have hsepc : ∀ c c', c < h.R.nc i → c' < h.R.nc i → c ≠ c' →
      Separated (h.R.supp i c ω) (h.R.supp i c' ω) T := by
    intro c c' hc hc' hne
    obtain ⟨Q, hQ⟩ := hindex c hc
    obtain ⟨Q', hQ'⟩ := hindex c' hc'
    obtain ⟨-, c2, -⟩ := hcP Q ω
    obtain ⟨-, c2', -⟩ := hcP Q' ω
    rw [hQ] at c2
    rw [hQ'] at c2'
    rw [c2, c2']
    split_ifs with he he'
    · refine eligible_sep h hOK hlog hM1 hC₁2 ω hm hiJ he he' fun hc => hne ?_
      rw [← hQ, ← hQ', hc]
    all_goals first
      | exact fun x hx => absurd hx (Finset.notMem_empty x)
      | exact fun x _ z hz => absurd hz (Finset.notMem_empty z)
  have hacc : ∀ c < h.R.nc i, (h.R.acc i c ω ↔ ∀ x, InverseTests d (h.R.comp i c ω)
      (h.R.supp i c ω) x (Real.exp (5 * pr.τ * T)) (Real.exp (-(2 * pr.τ * T)))) := by
    intro c hc
    obtain ⟨Q, hQ⟩ := hindex c hc
    obtain ⟨-, -, c3⟩ := hcP Q ω
    rw [hQ, hd] at c3
    exact c3
  have hcg : (h.cg (i + 1)).Comparable lo.κm lo.κp (Spatial.ellAt (1 / (1 / h.K M)) T) := by
    rw [hγinv]
    exact (hOK.cells (i + 1)).1
  have hY : 0 < h.Y :=
    lt_of_lt_of_le (mul_pos hcq (by linarith : 0 < Real.log M)) hOK.range.2.1
  have hymm : (1 : ℝ) ≤ h.ms.im := by
    unfold CenHost.ms
    rw [Complex.div_ofReal_im]
    exact le_of_eq (div_self hY.ne').symm
  have hmC : ‖h.ms‖ ≤ Cm := (hOK.entrance ω hω).1.2.2.1.1.trans (le_max_left _ _)
  unfold RetGood at hRet
  simp only [Nat.add_sub_cancel, hd] at hRet
  obtain ⟨hUG, hEmp, hsrc⟩ := hRet
  obtain ⟨-, ⟨Δc, Sc, hTH⟩, hκ2⟩ := uniform_transferHyp lo.κm lo.κp ρ₁ 1 Cm (2 * lo.D₂)
    ⟨hκm, hκm4, hκp⟩ hρ₁ le_rfl hCm pr.k (fun _ => pr.H₁) lo.gp.q pr.H₂ pr.H₂ pr.τ pr.α hτ hα
    hατ h.L H0 E (1 / h.K M) T Z (h.cg (i + 1)) (h.R.nc i) r (fun c => h.R.comp i c ω)
    (fun c => h.R.supp i c ω) (fun c => h.R.acc i c ω) h.ms lo.ρ₀ hsymi hγ0 hγ1 hT1 hdiam
    (by rw [hγinv, hmax]; exact hch) hρℓ hℓl hHR
    (fun c hc => by rw [hγinv]; exact hOC c hc) hsepc hacc hcg hymm hmC hUG hEmp hsrc
  rw [hmax] at hTH
  set Δ := h.R.Δacc i ω with hΔdef
  have hΔsum : ∀ (inst : DecidablePred fun c => h.R.acc i c ω),
      (∑ c ∈ @Finset.filter ℕ (fun c => h.R.acc i c ω) inst (Finset.range (h.R.nc i)),
        h.R.comp i c ω) = Δ := by
    intro inst
    rw [hΔdef]
    unfold LegRun.Δacc
    congr
  rw [hΔsum] at hTH
  rw [hΔsum] at hκ2
  have hnext : (h.R.leg (i + 1)).H0 ω = H0 + Δ := hOK.coh.2.2.2.2.1 i ω
  have hz : (h.R.leg (i + 1)).z₀ ω = Z := hOK.coh.2.2.2.2.2 i ω
  have hZ1 : ((h.R.leg (i + 1)).st ω 0).2 = Z := by
    rw [← hz]
    rfl
  have ht1 : (h.R.leg (i + 1)).t 0 = T := by
    unfold Run.t
    rw [hgi, hkk, Nat.add_zero]
    rfl
  set ds := stateData' (H0 + Δ) E (1 / h.K M) (Z, T) with hdsdef
  have hds : (h.R.leg (i + 1)).dat ω 0 = ds := by
    unfold Run.dat
    rw [hnext, hEi, hγi, hZ1, ht1]
  have hmem : (Z, T) ∈ rootDomain' (H0 + Δ) E (1 / h.K M) := by
    have h1 := hguard.1
    rw [hnext, hEi, hγi, hZ1] at h1
    have h2 : gridTime (h.R.leg (i + 1)).g ((h.R.leg (i + 1)).k₀ + 0) = T := ht1
    rwa [h2] at h1
  obtain ⟨-, -, hroot, hG, -⟩ := dynGenR_state (H0 + Δ) E (1 / h.K M) Z T (hnext ▸ hsym1) hγ0
    hmem
  have hresp : respHam' (H0 + Δ) Z = respHam' H0 Z + Δ := by
    unfold respHam'
    abel
  rw [hresp] at hroot hG
  have hm1 : ds.m = d.m := Eq.trans (b := 1 / (1 / h.K M)) rfl rfl
  have hβ1 : ds.β = d.β := Eq.trans (b := remVar (1 / h.K M) T) rfl rfl
  have hres : ds = restored (respHam' H0 Z) Δ E d ds.ν := by
    change (⟨ds.m, ds.β, ds.G, ds.ν⟩ : RespData h.L) =
      ⟨d.m, d.β, (fieldPencil (respHam' H0 Z + Δ) E d.β ds.ν)⁻¹, ds.ν⟩
    rw [← hm1, ← hβ1]
    congr 1
  have hdm : d.m = h.K M := hγinv
  have hTp : T ≤ pVol h.L / 100 := by linarith
  have hClogT : Clog * Real.log (Real.exp 1 * d.m) ≤ T := by
    rw [hdm, Real.log_mul (Real.exp_pos 1).ne' hK0.ne', Real.log_exp]
    have h1 : Real.log (h.K M) ≤ Real.log M := Real.log_le_log hK0 hKM
    have h2 : 0 ≤ Real.log (h.K M) := Real.log_nonneg hK1
    rcases le_or_gt Clog 0 with hc | hc
    · exact (mul_nonpos_of_nonpos_of_nonneg hc (by linarith)).trans (by linarith)
    · have h3 := mul_le_mul_of_nonneg_left (show 1 + Real.log (h.K M) ≤ 2 * Real.log M by
        linarith) hc.le
      have h4 := mul_le_mul_of_nonneg_right hClog (show 0 ≤ Real.log M by linarith)
      linarith
  have hrest : ∀ x z u, (Δ x z ≠ 0 ∨ Δ z x ≠ 0) → u ∈ U → Real.exp (8 * T) ≤ torusDist x u := by
    intro x z u h1 hu
    have key : ∀ a b, Δ a b ≠ 0 → ∃ c < h.R.nc i, h.R.acc i c ω ∧
        a ∈ h.R.supp i c ω ∧ b ∈ h.R.supp i c ω := by
      intro a b hab
      classical
      rw [hΔdef] at hab
      unfold LegRun.Δacc at hab
      rw [Matrix.sum_apply] at hab
      obtain ⟨c, hc, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hab
      rw [Finset.mem_filter, Finset.mem_range] at hc
      refine ⟨c, hc.1, hc.2, ?_⟩
      by_contra hcon
      exact hne ((hOC c hc.1).1.1 a b (not_and_or.1 hcon))
    obtain ⟨c, hc, hac, hx⟩ : ∃ c < h.R.nc i, h.R.acc i c ω ∧ x ∈ h.R.supp i c ω := by
      rcases h1 with h1 | h1
      · obtain ⟨c, hc, hac, hx, -⟩ := key x z h1
        exact ⟨c, hc, hac, hx⟩
      · obtain ⟨c, hc, hac, -, hx⟩ := key z x h1
        exact ⟨c, hc, hac, hx⟩
    exact hsep c hc hac x hx u hu
  obtain ⟨-, -, hv⟩ := htr h.L (respHam' H0 Z) Δ E d (h.cg (i + 1)) Δc Sc T (2 * r) U ds.ν
    (by rw [hdm]; exact hm₀.trans hKhalf) hClogT hTp
    (by rw [hdm, one_mul]; exact hOK.vol.1.trans (mul_le_of_le_one_left hK0.le hcv))
    hTH (hOK.cells (i + 1)).2.1 (hOK.cells (i + 1)).2.2 hκ2
    (by rw [hdm, div_le_iff₀ hK0]; exact hrank (i + 1) hm hiJ) hrest hroot
  have hlen : legLen h.R i = h.R.ret (i + 1) - h.R.ret i := rfl
  have hd' : (h.R.leg i).dat ω (legLen h.R i) = d := hd
  have hend : legEnd h.R i = T := rfl
  unfold JumpClose
  dsimp only
  intro θ
  rw [hd', hds, hend]
  have hvθ := hv (colVec S θ) fun a ha => by
    have haU : a ∉ U := fun hc => by
      have := ha a hc
      rw [torusDist_self] at this
      have h0 : (0 : ℝ) < Real.exp (8 * T) / 8 := by positivity
      simp only [Nat.cast_zero] at this
      linarith
    unfold colVec
    rw [Complex.ofReal_eq_zero]
    change ∑ j, S a j * θ j = 0
    exact Finset.sum_eq_zero fun j _ => by rw [hS a haU j, zero_mul]
  rw [← hres] at hvθ
  have hmass : ∀ (f : RespData h.L), 0 ≤ f.β → 0 ≤ f.m → ∀ a, 0 ≤ f.mass a := fun f h1 h2 a =>
    mul_nonneg (div_nonneg h1 h2) (sq_nonneg _)
  have hβ0 : 0 ≤ d.β := mul_nonneg hγ0.le (Real.exp_pos _).le
  have hm00 : 0 ≤ d.m := by rw [hdm]; exact hK0.le
  refine ⟨hvθ.1, ?_⟩
  refine eligible_fourth d.mass ds.mass (hmass d hβ0 hm00) (hmass ds hβ0 hm00) _ _
    (B := Real.exp (-(δ * Real.exp T)) * Real.sqrt (l2sq (colVec S θ)))
    (mul_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _)) ?_
  refine hvθ.2.trans (le_of_eq ?_)
  have hl0 : 0 ≤ l2sq (colVec S θ) := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [mul_pow, show Real.sqrt (l2sq (colVec S θ)) ^ 4 =
    (Real.sqrt (l2sq (colVec S θ)) ^ 2) ^ 2 by ring, Real.sq_sqrt hl0]

/-! ### The native displacement -/

private theorem eligible_gridX {l n : ℕ} [NeZero l] {Ωs : Fin (n + 1) → Type}
    [∀ k, MeasurableSpace (Ωs k)] (g : GridNodes n) (γ : ℝ) (k : ℕ)
    (ω : GridSpace (Site l) n Ωs) (x : Site l) :
    gridX g γ k ω x = ∑ m ∈ Finset.range k, Real.sqrt (g.stepVarN γ m) * drawAt ω m x := by
  have h0 : ∀ m, n ≤ m → Real.sqrt (g.stepVarN γ m) * drawAt ω m x = 0 := fun m hm => by
    simp [GridNodes.stepVarN, Nat.not_lt.2 hm]
  have h1 : gridX g γ k ω x = ∑ m ∈ Finset.range n,
      if m < k then Real.sqrt (g.stepVarN γ m) * drawAt ω m x else 0 := by
    unfold gridX
    rw [Finset.sum_range]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [GridNodes.stepVarN, drawAt, j.isLt]
  rw [h1, ← Finset.sum_filter]
  refine Finset.sum_subset (fun m hm => Finset.mem_range.2 (Finset.mem_filter.1 hm).2)
    fun m hm hm' => h0 m (not_lt.1 fun hmn => hm' (Finset.mem_filter.2
      ⟨Finset.mem_range.2 hmn, Finset.mem_range.1 hm⟩))

private theorem eligible_var {n : ℕ} (g : GridNodes n) (γ : ℝ) {k : ℕ} (hk : k ≤ n) :
    ∑ m ∈ Finset.Ico k n, g.stepVarN γ m =
      remVar γ (gridTime g k) - remVar γ (gridTime g n) := by
  have h : ∀ b, k ≤ b → b ≤ n → ∑ m ∈ Finset.Ico k b, g.stepVarN γ m =
      remVar γ (gridTime g k) - remVar γ (gridTime g b) := by
    intro b hb
    induction b, hb using Nat.le_induction with
    | base => simp
    | succ b hb ih =>
      intro hbn
      have hbn' : b < n := by omega
      have e1 : gridTime g b = g.time (⟨b, hbn'⟩ : Fin n).castSucc := by
        unfold gridTime
        congr 1
        exact Fin.ext (min_eq_left hbn'.le)
      have e2 : gridTime g (b + 1) = g.time (⟨b, hbn'⟩ : Fin n).succ := by
        unfold gridTime
        congr 1
        exact Fin.ext (min_eq_left (Nat.succ_le_of_lt hbn'))
      have e : g.stepVarN γ b = remVar γ (gridTime g b) - remVar γ (gridTime g (b + 1)) := by
        rw [e1, e2]
        unfold GridNodes.stepVarN
        rw [dite_eq_left hbn']
        rfl
      rw [Finset.sum_Ico_succ_top hb, ih (by omega), e]
      ring
  exact h n hk le_rfl

private theorem eligible_disp {lo : LowPar} {pr : CenPar} {e M : ℝ} (h : CenHost)
    (hOK : h.OK lo pr e M) (hM : 1 ≤ M) (hK1 : 1 ≤ h.K M)
    (hnum : 4 * ((h.L : ℝ) ^ 2) ^ 62 ≤ Real.exp (M ^ 39 / 2)) :
    h.μ {ω | ∃ k, h.R.ret 0 ≤ k ∧ k ≤ h.n ∧ ∃ x, M ^ (-10 : ℝ) ≤
        |∑ m ∈ Finset.Ico (h.R.ret 0) k,
          Real.sqrt ((h.R.leg 0).g.stepVarN (h.R.leg 0).γ m) * drawAt ω m x|} ≤
      ENNReal.ofReal (((h.L : ℝ) ^ 2) ^ (-61 : ℝ) / 2) := by
  have hM0 : 0 < M := by linarith
  have hk0 : h.R.ret 0 < h.n :=
    lt_of_le_of_lt (hOK.coh.1.monotone (Nat.zero_le _)) hOK.nodes.2.2
  have hγe : (h.R.leg 0).γ = 1 / h.K M := hOK.scale.2
  have hγ : 0 < (h.R.leg 0).γ := by
    rw [hγe]
    exact one_div_pos.2 (by linarith)
  have hγ1 : (h.R.leg 0).γ ≤ 1 := by
    rw [hγe, div_le_one (by linarith)]
    exact hK1
  have : IsProbabilityMeasure (stdGauss (Site h.L)) := by unfold stdGauss; infer_instance
  have : IsProbabilityMeasure h.μ := by unfold CenHost.μ gridMeasure; infer_instance
  have hmax := grid_maximal (l := h.L) h.P (h.R.leg 0).g (h.R.leg 0).γ hγ (h.R.ret 0) Set.univ
    MeasurableSet.univ (M ^ (-10 : ℝ)) (Real.rpow_pos_of_pos hM0 _)
  change h.μ _ ≤ _ * h.μ _ at hmax
  rw [Set.univ_inter, measure_univ, mul_one] at hmax
  refine hmax.trans (ENNReal.ofReal_le_ofReal ?_)
  set V := ∑ m ∈ Finset.Ico (h.R.ret 0) h.n, (h.R.leg 0).g.stepVarN (h.R.leg 0).γ m with hVdef
  have hV : V = remVar (h.R.leg 0).γ (tN h.R 0) -
      remVar (h.R.leg 0).γ (gridTime (h.R.leg 0).g h.n) :=
    eligible_var _ _ hk0.le
  have hlt : tN h.R 0 < gridTime (h.R.leg 0).g h.n := by
    unfold tN gridTime
    refine (h.R.leg 0).g.strictMono ?_
    change min (h.R.ret 0) h.n < min h.n h.n
    omega
  have hV0 : 0 < V := by
    rw [hV, sub_pos]
    exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.2 (neg_lt_neg hlt)) hγ
  have hVle : V ≤ M ^ (-59 : ℝ) := by
    have h1 : V ≤ remVar (h.R.leg 0).γ (tN h.R 0) := by
      rw [hV]
      exact sub_le_self _ (mul_nonneg hγ.le (Real.exp_pos _).le)
    refine h1.trans ((mul_le_of_le_one_left (Real.exp_pos _).le hγ1).trans ?_)
    rw [Real.rpow_def_of_pos hM0]
    refine Real.exp_le_exp.2 ?_
    have := hOK.startLate
    linarith
  have hexp : Real.exp (-(M ^ (-10 : ℝ)) ^ 2 / (2 * V)) ≤ (Real.exp (M ^ 39 / 2))⁻¹ := by
    rw [← Real.exp_neg]
    refine Real.exp_le_exp.2 ?_
    rw [neg_div, neg_le_neg_iff, le_div_iff₀ (by linarith)]
    have h1 := mul_le_mul_of_nonneg_left hVle (pow_nonneg hM0.le 39)
    have h2 : M ^ 39 * M ^ (-59 : ℝ) = (M ^ (-10 : ℝ)) ^ 2 := by
      rw [← Real.rpow_natCast M 39, ← Real.rpow_natCast (M ^ (-10 : ℝ)) 2,
        ← Real.rpow_mul hM0.le, ← Real.rpow_add hM0]
      norm_num
    linarith
  have hL : (0 : ℝ) < (h.L : ℝ) ^ 2 := by
    have : (0 : ℝ) < h.L := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne h.L)
    positivity
  have h61 : ((h.L : ℝ) ^ 2) ^ (-61 : ℝ) = (((h.L : ℝ) ^ 2) ^ 61)⁻¹ := by
    rw [Real.rpow_neg hL.le]
    norm_num [Real.rpow_natCast]
  refine (mul_le_mul_of_nonneg_left (hexp.trans (inv_anti₀ (by positivity) hnum))
    (by positivity)).trans (le_of_eq ?_)
  rw [h61, show ((h.L : ℝ) ^ 2) ^ 62 = ((h.L : ℝ) ^ 2) ^ 61 * (h.L : ℝ) ^ 2 from pow_succ _ 61]
  have : ((h.L : ℝ) ^ 2) ^ 61 ≠ 0 := (pow_pos hL 61).ne'
  field_simp
  ring

/-! ### A list that loses its floor -/

private theorem eligible_list_incl {lo : LowPar} {pr : CenPar} {e M : ℝ} (h : CenHost)
    (hOK : h.OK lo pr e M) (hlog : 1 ≤ Real.log M) (hM : 1 < M) (hC₁ : 4 ≤ pr.C₁)
    (hRs : 10 ≤ pr.Rs) (h12 : 12 * Real.log M ^ 2 ≤ M ^ (2 : ℝ)) {δ Hk : ℝ}
    (hjump : ∀ ω ∈ h.warm, ∀ i, i + 1 ≤ pr.J M →
      RetGood h.R ω h.cg (tN h.R) pr.α lo.gp.q pr.H₂ pr.H₂ pr.k (fun _ => pr.H₁) h.ms
        lo.ρ₀ lo.κm (i + 1) →
      ((h.R.leg (i + 1)).st ω 0).2 ∈ (h.R.leg (i + 1)).guard ω ((h.R.leg (i + 1)).k₀ + 0) →
      ∀ (md : ℕ) (S : Matrix (Site h.L) (Fin md) ℝ) (U : Finset (Site h.L)),
      (∀ x, x ∉ U → ∀ a, S x a = 0) →
      (∀ c < h.R.nc i, h.R.acc i c ω → ∀ x ∈ h.R.supp i c ω, ∀ u ∈ U,
        Real.exp (8 * tN h.R (i + 1)) ≤ torusDist x u) →
      JumpClose h.R S δ i ω)
    {j₀ : ℕ} (hj1 : 1 ≤ j₀) (hjJ : j₀ ≤ pr.J M) (x : Site h.L) {D : List (ℤ × ℤ)} {n s H : ℕ}
    (hD : IsListFrom ((x.1.val : ℤ), (x.2.val : ℤ)) n s H D)
    (hlen : ((n * (2 * s + 1) : ℕ) : ℝ) ≤ M ^ (4 : ℝ))
    (q : h.Ω → Stage.Src h.L D.length)
    (hq : ∀ ω ∈ h.warm ∩ {ω | h.winCost pr M ω D ≤ cenU (pr.τ / 200) pr.C₁ pr.Rs M j₀},
      WarmEnd (h.R.datAt ω 0 (h.R.ret 0)) (Stage.listSite h.L D) pr.H₁ h.Y
        ((1 - 1 / 200) * D.length) (q ω))
    (τs : ℕ → h.Ω → ℕ)
    (hτs : ∀ i ≤ pr.J M, ∀ ω : h.Ω, (∀ j ≤ h.R.ret (i + 1) - h.R.ret i,
      ((h.R.leg i).st ω j).1 = true ∧
        ((h.R.leg i).st ω j).2 ∈ (h.R.leg i).guard ω ((h.R.leg i).k₀ + j)) →
      h.R.ret (i + 1) - h.R.ret i < τs i ω) :
    {ω | ω ∈ h.warm ∧ h.RunGood lo pr M ω ∧
        (∃ P, (h.gd pr M ω).Elig (failR h.R h.rs pr.τ ω) j₀ P ∧ x ∈ (h.rs ω).supp P) ∧
        ¬ ListSpace (h.R.datAt ω (j₀ - 1) (h.R.ret j₀)) D (pr.τ / 200 * tN h.R j₀ / 2)} ⊆
      ⋃ i ∈ Finset.range j₀,
        (h.warm ∩ {ω | h.winCost pr M ω D ≤ cenU (pr.τ / 200) pr.C₁ pr.Rs M j₀}) ∩
        {ω | (∀ i' ≤ i, legLen h.R i' < τs i' ω) ∧
          (∀ i' < i, JumpClose h.R (q ω).1 δ i' ω) ∧
          (∀ i' < i, LegKept h.R (q ω).1 Hk (pr.τ / 200) i' ω) ∧
          ¬ LegKept h.R (q ω).1 Hk (pr.τ / 200) i ω} := by
  rintro ω ⟨hw, hgood, ⟨P, hE, hx⟩, hnot⟩
  have hM0 : 0 < M := by linarith
  have hC₁2 : 2 ≤ pr.C₁ := by linarith
  have hU := eligible_winCost h hOK hlog hM hC₁2 hRs h12 ω hj1 hjJ hE hx hD hlen
  have hreach := (hgood (j₀ + 1) (Finset.mem_Icc.2 ⟨by omega, by omega⟩)).1
  have hstop : ∀ i < j₀, legLen h.R i < τs i ω := fun i hi =>
    hτs i (by omega) ω fun j hj => eligible_alive h hOK ω hjJ hreach hi hj
  have hW := hq ω ⟨hw, hU⟩
  have hsite : toSite h.L ((x.1.val : ℤ), (x.2.val : ℤ)) = x := by
    ext <;> simp [toSite]
  have hjmp : ∀ i, i + 1 < j₀ → JumpClose h.R (q ω).1 δ i ω := by
    intro i hi
    have hm : 1 ≤ i + 1 := by omega
    have hiJ : i + 1 ≤ pr.J M := by omega
    refine hjump ω hw i hiJ (hgood (i + 1) (Finset.mem_Icc.2 ⟨hm, by omega⟩)).2
      (eligible_alive h hOK ω hjJ hreach hi (Nat.zero_le _)).2 D.length (q ω).1
      (listSet h.L D) (fun y hy a => ?_) fun c hc hacc x' hx' u hu => ?_
    · refine hW.1.1 y (fun k hk => hy ?_) a
      refine Finset.mem_image.2 ⟨D.get k, List.mem_toFinset.2 (List.get_mem _ _), ?_⟩
      exact hk
    · have hcomp := hOK.comp.2.2 (i + 1) hm hiJ
      simp only [Nat.add_sub_cancel] at hcomp
      obtain ⟨hnc, hcP⟩ := hcomp
      obtain ⟨Q, hQ⟩ : ∃ Q : Finset (TileIndex h.N₁ h.N₂),
          (Fintype.equivFin (Finset (TileIndex h.N₁ h.N₂)) Q : ℕ) = c := by
        rw [hnc] at hc
        exact ⟨(Fintype.equivFin _).symm ⟨c, hc⟩, by rw [Equiv.apply_symm_apply]⟩
      obtain ⟨c1, c2, c3⟩ := hcP Q ω
      rw [hQ] at c1 c2 c3
      rw [c2] at hx'
      split_ifs at hx' with he
      swap
      · exact absurd hx' (Finset.notMem_empty x')
      have hT : Tests h.R h.rs pr.τ ω (i + 1) Q := by
        have h3 := c3.1 hacc
        rw [c1, c2, ite_eq_left he, ite_eq_left he] at h3
        exact h3
      have hfar := eligible_passed h hOK hlog hM.le hC₁2 ω hm hi hjJ hE he hT hx' hx
      have hxu : torusDist x u ≤ 0 + n * (2 * s + 1) :=
        list_margin hD (x := x) (r := 0) (by rw [hsite, torusDist_self]) u hu
      have htri := transferSquares_torusDist_triangle x' u x
      rw [transferSquares_torusDist_comm u x] at htri
      have h1 : (torusDist x' x : ℝ) ≤ torusDist x' u + M ^ (4 : ℝ) := by
        have h2 : torusDist x' x ≤ torusDist x' u + n * (2 * s + 1) := by omega
        have h3 : (torusDist x' x : ℝ) ≤ torusDist x' u + ((n * (2 * s + 1) : ℕ) : ℝ) := by
          exact_mod_cast h2
        linarith
      set T := tN h.R (i + 1) with hTdef
      have hTge : pr.C₁ * Real.log M ≤ T := by
        rw [hTdef, hOK.nodes.1 _ hm hiJ]
        exact eligible_level_ge (by linarith) (by linarith) (by linarith) _
      have h4T : 4 * Real.log M ≤ T :=
        (mul_le_mul_of_nonneg_right hC₁ (by linarith)).trans hTge
      have hT1 : 1 ≤ T := by linarith
      have h4 : M ^ (4 : ℝ) ≤ Real.exp (8 * T) := eligible_exp_log hM0 (by linarith)
      have h5 : 2 * Real.exp (8 * T) ≤ Real.exp (10 * T) := by
        have h6 : 2 ≤ Real.exp (2 * T) := by
          have := Real.add_one_le_exp (2 * T)
          linarith
        have := mul_le_mul_of_nonneg_left h6 (Real.exp_pos (8 * T)).le
        rw [← Real.exp_add, show 8 * T + 2 * T = 10 * T by ring] at this
        linarith
      linarith
  have hex : ∃ i, i < j₀ ∧ ¬ LegKept h.R (q ω).1 Hk (pr.τ / 200) i ω := by
    by_contra hcon
    push Not at hcon
    obtain ⟨i, hi⟩ : ∃ i, j₀ = i + 1 := ⟨j₀ - 1, by omega⟩
    have hk := (hcon i (by omega)).1 (legLen h.R i) le_rfl
    refine hnot (listSpace_of_kept (d₀ := h.R.datAt ω 0 (h.R.ret 0)) (q := q ω)
      (B := pr.H₁ ^ 2 * h.Y) (b := Real.exp (-(pr.τ / 200 * legEnd h.R i / 2)))
      (H := Hk) ?_ ?_ ?_)
    · obtain ⟨⟨a1, a2, a3, a4, a5, a6⟩, -⟩ := hW
      exact ⟨a1, a2, a3, a4, a5, le_trans (mul_le_mul_of_nonneg_right (by norm_num)
        (Nat.cast_nonneg _)) a6⟩
    · have e1 : h.R.datAt ω (j₀ - 1) (h.R.ret j₀) = (h.R.leg i).dat ω (legLen h.R i) := by
        rw [hi]
        rfl
      rw [e1]
      exact hk
    · have e2 : legEnd h.R i = tN h.R j₀ := by
        rw [hi]
        rfl
      rw [e2]
  classical
  have hfind := Nat.find_spec hex
  refine Set.mem_iUnion₂.2 ⟨Nat.find hex, Finset.mem_range.2 hfind.1, ⟨hw, hU⟩,
    fun i' hi' => hstop i' (lt_of_le_of_lt hi' hfind.1), fun i' hi' => hjmp i' (by omega),
    fun i' hi' => ?_, hfind.2⟩
  by_contra hcon
  exact Nat.find_min hex hi' ⟨hi'.trans hfind.1, hcon⟩

/-! ### One translated list -/

private theorem eligible_one_list {lo : LowPar} {pr : CenPar} {e M : ℝ} (h : CenHost)
    (hOK : h.OK lo pr e M) (hlog : 1 ≤ Real.log M) (hM : 1 < M) (hC₁ : 4 ≤ pr.C₁)
    (hRs : 10 ≤ pr.Rs) (h12 : 12 * Real.log M ^ 2 ≤ M ^ (2 : ℝ)) (hH₁ : 1 ≤ pr.H₁)
    (hY : 0 < h.Y) (hγ : 0 < (h.R.leg 0).γ) {δ Hk : ℝ}
    (hjump : ∀ ω ∈ h.warm, ∀ i, i + 1 ≤ pr.J M →
      RetGood h.R ω h.cg (tN h.R) pr.α lo.gp.q pr.H₂ pr.H₂ pr.k (fun _ => pr.H₁) h.ms
        lo.ρ₀ lo.κm (i + 1) →
      ((h.R.leg (i + 1)).st ω 0).2 ∈ (h.R.leg (i + 1)).guard ω ((h.R.leg (i + 1)).k₀ + 0) →
      ∀ (md : ℕ) (S : Matrix (Site h.L) (Fin md) ℝ) (U : Finset (Site h.L)),
      (∀ x, x ∉ U → ∀ a, S x a = 0) →
      (∀ c < h.R.nc i, h.R.acc i c ω → ∀ x ∈ h.R.supp i c ω, ∀ u ∈ U,
        Real.exp (8 * tN h.R (i + 1)) ≤ torusDist x u) →
      JumpClose h.R S δ i ω)
    (τs : ℕ → h.Ω → ℕ)
    (hτs : ∀ i ≤ pr.J M, ∀ ω : h.Ω, (∀ j ≤ h.R.ret (i + 1) - h.R.ret i,
      ((h.R.leg i).st ω j).1 = true ∧
        ((h.R.leg i).st ω j).2 ∈ (h.R.leg i).guard ω ((h.R.leg i).k₀ + j)) →
      h.R.ret (i + 1) - h.R.ret i < τs i ω)
    {j₀ : ℕ} (hj1 : 1 ≤ j₀) (hjJ : j₀ ≤ pr.J M) (x : Site h.L) {D : List (ℤ × ℤ)}
    (hD : IsListFrom ((x.1.val : ℤ), (x.2.val : ℤ))
      (listCount (pr.τ / 200) pr.C₁ pr.Rs M j₀) (h.step M) (listBlock M) D)
    (hlen : ((listCount (pr.τ / 200) pr.C₁ pr.Rs M j₀ * (2 * h.step M + 1) : ℕ) : ℝ) ≤
      M ^ (4 : ℝ))
    {B : ℝ}
    (hkeep : ∀ (S : h.Ω → Matrix (Site h.L) (Fin D.length) ℝ) (A : Set h.Ω),
      Measurable[gridPast (h.R.ret 0)] S →
      (∀ ω ∈ A, KeptBound (h.R.datAt ω 0 (h.R.ret 0)) (S ω) (1 / (pr.H₁ ^ 2 * h.Y)) pr.H₁) →
      ∀ i < pr.J M, h.μ (A ∩ {ω | (∀ i' ≤ i, legLen h.R i' < τs i' ω) ∧
        (∀ i' < i, JumpClose h.R (S ω) δ i' ω) ∧
        (∀ i' < i, LegKept h.R (S ω) Hk (pr.τ / 200) i' ω) ∧
        ¬ LegKept h.R (S ω) Hk (pr.τ / 200) i ω}) ≤ ENNReal.ofReal B) :
    h.μ {ω | ω ∈ h.warm ∧ h.RunGood lo pr M ω ∧
        (∃ P, (h.gd pr M ω).Elig (failR h.R h.rs pr.τ ω) j₀ P ∧ x ∈ (h.rs ω).supp P) ∧
        ¬ ListSpace (h.R.datAt ω (j₀ - 1) (h.R.ret j₀)) D (pr.τ / 200 * tN h.R j₀ / 2)} ≤
      j₀ * ENNReal.ofReal B := by
  obtain ⟨-, hW⟩ := hOK.lists.1 j₀ hj1 hjJ
  obtain ⟨-, q, hqm, hq⟩ := hW _ D hD
  have hstart : ∀ ω ∈ h.warm ∩ {ω | h.winCost pr M ω D ≤ cenU (pr.τ / 200) pr.C₁ pr.Rs M j₀},
      KeptBound (h.R.datAt ω 0 (h.R.ret 0)) (q ω).1 (1 / (pr.H₁ ^ 2 * h.Y)) pr.H₁ := by
    intro ω hω
    obtain ⟨Ng, hH⟩ := hOK.hyps
    have hRS : RealSym ((h.R.leg 0).H0 ω) := (hH 0).2.1.2 ω
    have hdat : h.R.datAt ω 0 (h.R.ret 0) = (h.R.leg 0).dat ω 0 := by
      unfold LegRun.datAt
      rw [Nat.sub_self]
    have hent := (hOK.entrance ω hω.1).1
    unfold CenHost.LowAt at hent
    rw [hdat] at hent
    unfold Run.dat at hent
    have hmem := uniform_entranceLow_root (h := hent)
    obtain ⟨-, hβ, hroot, hG, -⟩ := dynGenR_state _ _ _ _ _ hRS hγ hmem
    rw [hdat]
    refine warmEnd_kept (H := respHam' ((h.R.leg 0).H0 ω) ((h.R.leg 0).st ω 0).2)
      (E := (h.R.leg 0).E) ?_ _ hβ hroot hG (p := Stage.listSite h.L D)
      (dim := (1 - 1 / 200) * D.length) (lt_of_lt_of_le one_pos hH₁) hY ?_
    · exact hRS.1.add (isHermitian_diagonal_of_self_adjoint _
        (funext fun x => Complex.conj_ofReal _))
    · have := hq ω hω
      dsimp only at this
      rwa [hdat] at this
  have hbad := eligible_list_incl (Hk := Hk) h hOK hlog hM hC₁ hRs h12 hjump hj1 hjJ x hD hlen q hq
    τs hτs
  have hkeep' := hkeep (fun ω => (q ω).1) _ (measurable_fst.comp hqm) hstart
  refine (measure_mono hbad).trans ((measure_biUnion_finset_le _ _).trans ?_)
  refine (Finset.sum_le_card_nsmul _ _ (ENNReal.ofReal B) fun i hi => ?_).trans (le_of_eq ?_)
  · exact hkeep' i (lt_of_lt_of_le (Finset.mem_range.1 hi) hjJ)
  · rw [Finset.card_range, nsmul_eq_mul]

/-! ### The count of the translated lists -/

private theorem eligible_count {M V ce K Ce s J : ℝ} {n : ℕ} (hM : 8 ≤ M) (hV : 0 < V)
    (hVK : V ^ 62 ≤ Real.exp (ce * K / 4)) (hs0 : 0 ≤ s) (hs : s ≤ M ^ 2) (hJ0 : 0 ≤ J)
    (hJ : J ≤ M) (hCe0 : 0 ≤ Ce) (hCe : Ce ≤ M)
    (hn : 10 * (n : ℝ) * Real.log M ≤ ce * K / 8) (h6 : 6 * Real.log M ≤ ce * K / 8) :
    J * (V * (6 * (4 * (s + 1) ^ 4) ^ n * (J * (Ce * (1 + M) * Real.exp (-(ce * K / 2)))))) ≤
      V ^ (-61 : ℝ) / 2 := by
  have hM0 : 0 < M := by linarith
  have hexpM : Real.exp (Real.log M) = M := Real.exp_log hM0
  have h1 : 12 * J ^ 2 * Ce * (1 + M) ≤ Real.exp (ce * K / 8) := by
    have a1 : J ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ hJ0 hJ 2
    have a2 : 12 * J ^ 2 * Ce * (1 + M) ≤ 12 * M ^ 2 * M * (2 * M) := by
      refine mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left a1 (by norm_num)) hCe hCe0
        (by positivity)) (by linarith) (by linarith) (by positivity)
    have a3 : 12 * M ^ 2 * M * (2 * M) ≤ M ^ 6 := by
      have : (24 : ℝ) ≤ M ^ 2 := by nlinarith
      have := mul_le_mul_of_nonneg_left this (pow_nonneg hM0.le 4)
      nlinarith
    have a4 : M ^ 6 = Real.exp (6 * Real.log M) := by
      rw [show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.exp_natCast_mul, hexpM]
    exact (a2.trans a3).trans (a4 ▸ Real.exp_le_exp.2 h6)
  have h2 : (4 * (s + 1) ^ 4) ^ n ≤ Real.exp (ce * K / 8) := by
    have a1 : 4 * (s + 1) ^ 4 ≤ M ^ 10 := by
      have b1 : s + 1 ≤ 2 * M ^ 2 := by nlinarith
      have b2 : (s + 1) ^ 4 ≤ (2 * M ^ 2) ^ 4 := pow_le_pow_left₀ (by linarith) b1 4
      have b3 : (64 : ℝ) ≤ M ^ 2 := by nlinarith
      have b4 := mul_le_mul_of_nonneg_left b3 (pow_nonneg hM0.le 8)
      nlinarith
    have a2 : (M ^ 10) ^ n = Real.exp (10 * (n : ℝ) * Real.log M) := by
      rw [← pow_mul, show 10 * (n : ℝ) * Real.log M = ((10 * n : ℕ) : ℝ) * Real.log M by
        push_cast; ring, Real.exp_natCast_mul, hexpM]
    exact (pow_le_pow_left₀ (by positivity) a1 n).trans (a2 ▸ Real.exp_le_exp.2 hn)
  have hV61 : V ^ (-61 : ℝ) = (V ^ 61)⁻¹ := by
    rw [Real.rpow_neg hV.le]
    norm_num [Real.rpow_natCast]
  have hE : Real.exp (ce * K / 8) * Real.exp (ce * K / 8) * Real.exp (ce * K / 4) *
      Real.exp (-(ce * K / 2)) = 1 := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add,
      show ce * K / 8 + ce * K / 8 + ce * K / 4 + -(ce * K / 2) = 0 by ring, Real.exp_zero]
  have hprod : 12 * J ^ 2 * Ce * (1 + M) * (4 * (s + 1) ^ 4) ^ n * V ^ 62 *
      Real.exp (-(ce * K / 2)) ≤ 1 := by
    refine le_trans ?_ hE.le
    refine mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul h1 h2 (by positivity)
      (Real.exp_pos _).le) hVK (pow_nonneg hV.le _) (by positivity)) (Real.exp_pos _).le
  rw [hV61, show (V ^ 61)⁻¹ / 2 = 2⁻¹ / V ^ 61 by ring, le_div_iff₀ (pow_pos hV 61)]
  refine le_trans (le_of_eq ?_) (show (12 * J ^ 2 * Ce * (1 + M) * (4 * (s + 1) ^ 4) ^ n *
    V ^ 62 * Real.exp (-(ce * K / 2))) * 2⁻¹ ≤ 2⁻¹ by
      exact mul_le_of_le_one_left (by norm_num) hprod)
  rw [pow_succ V 61]
  ring

/-! ### The protected lists in the order of the constants -/

/-- The bound of the exceptional event of the protected lists, for every evolution at the constants
`lo, pr, e, M`. -/
def eligible_concl (lo : LowPar) (pr : CenPar) (e M : ℝ) : Prop :=
  ∀ h : CenHost, h.OK lo pr e M →
    h.μ {ω | ω ∈ h.warm ∧ ω ∈ h.Untr ∧ h.RunGood lo pr M ω ∧
      ¬ ∀ j, 1 ≤ j → j ≤ pr.J M → h.OrdGood pr M j ω} ≤ h.small

set_option maxHeartbeats 1000000 in
-- the proof runs through the whole order of the constants
/-- The protected lists at given `k, H₁, τ, α, H₂`, for the later constants in their order. The
guard of `lo` may depend on `H₂`: the coefficient of the kept bound is chosen here, not at `H₁`. -/
private theorem eligible_lists_tail (lo : LowPar) (hlo : lo.OK) (hK : LegKeepStmt) {k : ℕ}
    (hk : 600 ≤ k) {H₁ τ α H₂ : ℝ} (hH₁ : 1 ≤ H₁)
    (hτ : τ ∈ Set.Ioc (0 : ℝ) (min (1 / 40000) (1 / (1000 * ((k : ℝ) + 15)))))
    (hα : α ∈ Set.Ioc (0 : ℝ) (τ / 10 ^ 5)) (hH₂ : 1 ≤ H₂) :
    ∀ᶠ Hs : ℝ in atTop, ∀ᶠ C₁ : ℝ in atTop, ∀ᶠ D₁ : ℝ in atTop, ∀ᶠ Rs : ℝ in atTop,
    ∀ᶠ c₂ : ℝ in 𝓝[>] 0, ∀ᶠ c₃ : ℝ in 𝓝[>] 0, ∀ᶠ H₃ : ℝ in atTop, ∀ e : ℝ, 0 < e →
    ∀ᶠ cv : ℝ in 𝓝[>] 0, ∀ᶠ AF : ℝ in atTop, ∀ᶠ N0 : ℝ in atTop, ∀ᶠ M : ℝ in atTop,
    eligible_concl lo
      ⟨k, H₁, τ, α, H₂, Hs, C₁, D₁, Rs, c₂, c₃, H₃, cv, AF, N0⟩ e M := by
  have hlo' := hlo
  obtain ⟨hq, hgpJ, hgpA, -, -, -, -, -, -, -, -, -, -, hcq, -, hCq, hcC, -, hD₂, hCF, -⟩ := hlo'
  have hpow : 0 < lo.pow := by unfold LowPar.pow; linarith
  obtain ⟨H₀, -, hkeep0⟩ := hK lo.gp
    ⟨by rw [hq]; norm_num, by rw [hq]; norm_num, hgpJ, hgpA⟩ lo.aH lo.pow hpow
  obtain ⟨Hk, hHk⟩ : ∃ Hk : ℝ, Hk = 2 * max H₁ H₀ := ⟨_, rfl⟩
  have hHk1 : H₁ ≤ Hk / 2 := by rw [hHk]; linarith [le_max_left H₁ H₀]
  have hHk0 : H₀ ≤ Hk := by rw [hHk]; linarith [le_max_right H₁ H₀, le_max_left H₁ H₀]
  have hτ1 : 0 < τ := hτ.1
  obtain ⟨δ, s, Clog, m₀, hδ, hs, hjump⟩ :=
    eligible_jump lo hlo k hk hH₁ hτ.1 hτ.2 hα.1 hα.2 hH₂
  refine Eventually.of_forall fun Hs => ?_
  filter_upwards [eventually_ge_atTop (max (max (4000 * (lo.D₂ + 1)) (2 * Clog)) 62)]
    with C₁ hC₁m
  refine Eventually.of_forall fun D₁ => ?_
  filter_upwards [eventually_ge_atTop (10 : ℝ)] with Rs hRs
  refine Eventually.of_forall fun c₂ => Eventually.of_forall fun c₃ =>
    Eventually.of_forall fun H₃ e _ => ?_
  have hτ40 : τ ≤ 1 / 40000 := hτ.2.trans (min_le_left _ _)
  have hε : 0 < τ / 200 := by positivity
  obtain ⟨Ce, ce, γ₀, T₀, hCe, hce, hγ₀, -, AF0, hkeep1⟩ := hkeep0 (τ / 200) δ Hk hε
    (by linarith) hδ hHk0
  have hcv0 : (0 : ℝ) < min (ce / 248) 1 := lt_min (by positivity) one_pos
  filter_upwards [Ioc_mem_nhdsGT hcv0] with cv hcv
  filter_upwards [eventually_ge_atTop AF0] with AF hAF
  obtain ⟨N0k, hkeep2⟩ := hkeep1 AF hAF
  filter_upwards [eventually_ge_atTop N0k] with N0 hN0
  have hC₁62 : 62 ≤ C₁ := (le_max_right _ _).trans hC₁m
  have hC₁D : 4000 * (lo.D₂ + 1) ≤ C₁ :=
    ((le_max_left _ _).trans (le_max_left _ _)).trans hC₁m
  have hC₁l : 2 * Clog ≤ C₁ := ((le_max_right _ _).trans (le_max_left _ _)).trans hC₁m
  have hC₁0 : 0 < C₁ := by linarith
  have hRs0 : 0 < Rs := by linarith
  filter_upwards [eventually_ge_atTop (8 : ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop (lo.Cq + 1),
    eligible_log_le (lo.Cq + 1) 1 (by norm_num : (0 : ℝ) < 1 / 4),
    eligible_const_le m₀ (by norm_num : (0 : ℝ) < 1 / 2),
    eventually_ge_atTop lo.κp,
    eligible_const_le (1 / min lo.ρ₀ lo.κm) (by norm_num : (0 : ℝ) < 1 / 2),
    cen_schedule_eventually hε hC₁0 (by linarith : (1 : ℝ) < Rs),
    inner_eligible (ε := τ / 200) (C₁ := C₁) (Rs := Rs) (C := lo.Cq + 1) (δ := s / 2)
      (D₂ := lo.D₂) hε (by linarith) (by linarith) (by linarith) (by positivity) (by linarith),
    eligible_dPow_le (c := 1 / Rs) (by positivity) (x := 126 / 100000) (by norm_num),
    eligible_log_le 1 1 (by norm_num : (0 : ℝ) < 1 / 2),
    eligible_log_dPow ((lo.Cq + 1) * Rs * (τ / 200) * (8 + Ce) / ce) 2 (x := 1 / 100000)
      (by norm_num),
    eligible_log_le (48 * (lo.Cq + 1) / ce) 2 one_pos,
    eligible_log_le (H₁ ^ 2 * lo.Cq) 1 (show (0 : ℝ) < τ * C₁ / 800 by positivity),
    eligible_const_le (1 / γ₀) (by norm_num : (0 : ℝ) < 1 / 2),
    Real.tendsto_log_atTop.eventually_ge_atTop T₀,
    eventually_ge_atTop Ce,
    eligible_log_le 12 2 two_pos,
    eventually_ge_atTop (3 * (τ / 200 * Rs / 10)),
    eligible_const_le ((lo.Cq + 1) * lo.Cq) (by norm_num : (0 : ℝ) < 1 / 2)]
    with M h8 hlogC h14 hm₀ hκpM hρM hsch helig hdR hlogh hA2 h48 hHY hγ₀M hTM hCeM h12 hεM hCC
  intro h hOK
  have hM1 : (1 : ℝ) < M := by linarith
  have hM0 : 0 < M := by linarith
  have hlog : 1 ≤ Real.log M := hOK.range.1.1
  have hlog0 : 0 < Real.log M := by linarith
  rw [pow_one] at h14 hlogh hHY
  rw [one_mul] at hlogh
  rw [Real.rpow_one] at h48
  obtain ⟨hK34, hKM, hMK⟩ := eligible_K h hOK hCq hM1.le h14 hlogC
  have hK1 : 1 ≤ h.K M := (Real.one_le_rpow hM1.le (by norm_num)).trans hK34
  have hK0 : 0 < h.K M := by linarith
  have hKhalf : M ^ (1 / 2 : ℝ) ≤ h.K M :=
    (Real.rpow_le_rpow_of_exponent_le hM1.le (by norm_num)).trans hK34
  have hY1 : 1 ≤ h.Y := le_trans (hcC.trans (mul_le_mul_of_nonneg_left
    (show lo.Cq ≤ Real.log M by linarith) hcq.le)) hOK.range.2.1
  have hY0 : 0 < h.Y := by linarith
  obtain ⟨hJ2, hJle, -, -, hTJ, -, hlenJ, -⟩ := hsch
  set J := cenJ C₁ Rs M with hJdef
  have hJ1 : 1 ≤ J := by omega
  have hJM : (J : ℝ) ≤ M := by
    have h1 : 1 ≤ Real.log Rs := by
      rw [Real.le_log_iff_exp_le hRs0]
      exact le_trans Real.exp_one_lt_three.le (by linarith)
    have h2 : Real.log M / Real.log Rs ≤ Real.log M := div_le_self hlog0.le h1
    have h3 := Real.log_le_sub_one_of_pos hM0
    linarith
  have hd5 : dPow M (-(1 / 100000)) ≤ 1 := by
    rw [eligible_dPow_eq hM0]
    exact Real.rpow_le_one_of_one_le_of_nonpos hM1.le (by norm_num)
  have hlast : lastTime M ≤ M ∧ M ^ (1 / 2 : ℝ) ≤ lastTime M := by
    have e1 : lastTime M = M ^ (1 - 1 / 10000 / 10000 : ℝ) := by
      unfold lastTime
      rw [eligible_dPow_eq hM0, sub_eq_add_neg, Real.rpow_add hM0, Real.rpow_one, neg_div]
    rw [e1]
    refine ⟨?_, Real.rpow_le_rpow_of_exponent_le hM1.le (by norm_num)⟩
    conv_rhs => rw [← Real.rpow_one M]
    exact Real.rpow_le_rpow_of_exponent_le hM1.le (by norm_num)
  have hlast0 : 0 < lastTime M := (Real.rpow_pos_of_pos hM0 _).trans_le hlast.2
  have hTJ' : levelTime C₁ Rs M J ≤ lastTime M := by
    have h1 : Rs * dPow M (-(126 / 100000)) ≤ 1 := by
      have := mul_le_mul_of_nonneg_left hdR hRs0.le
      rwa [mul_one_div_cancel hRs0.ne'] at this
    have h2 := (hTJ.trans_le h1).le
    rwa [div_le_one hlast0] at h2
  obtain ⟨hres, -, hsum, -⟩ := helig (h.K M) (pVol h.L) hOK.range.1
  have hrank : ∀ m, 1 ≤ m → m ≤ J →
      2 * (⌊cenRank (τ / 200) C₁ Rs M m⌋₊ : ℝ) ≤ s * h.K M := by
    intro m hm hmJ
    have h0 : ∀ j, 0 ≤ cenRank (τ / 200) C₁ Rs M j := by
      intro j
      unfold cenRank cenU
      refine mul_nonneg (eligible_dPow_pos hM0 _).le (mul_nonneg (Nat.cast_nonneg _) ?_)
      split_ifs <;> exact (eligible_dPow_pos hM0 _).le
    have h1 := (Finset.single_le_sum (fun j _ => h0 j)
      (Finset.mem_Icc.2 ⟨hm, hmJ⟩)).trans hsum
    have h2 := Nat.floor_le (h0 m)
    linarith
  have hjump' := hjump ⟨k, H₁, τ, α, H₂, Hs, C₁, D₁, Rs, c₂, c₃, H₃, cv, AF, N0⟩ e M h hOK
    rfl rfl rfl rfl rfl hC₁D hC₁l hRs (hcv.2.trans (min_le_right _ _)) h14 hlogC hm₀ hκpM hρM
    hTJ' (hlogh.trans hlast.2) h8 hrank
    (fun ω P hP m hm hmJ hU => (hres h.L h.N₁ h.N₂ h.tile _ (h.rs ω) (hOK.resid ω)).2 P hP m
      hm hmJ hU)
  obtain ⟨τs, hstop, hτs⟩ := eligible_stops h hOK
  obtain ⟨Ng, hH⟩ := hOK.hyps
  have hRH : ∀ i, RunHyps (h.R.leg i) lo.gp lo.aH Ng N0k AF lo.pow := fun i => by
    obtain ⟨a, b, c, d, ⟨e1, e2, e3, e4, e5⟩, f⟩ := hH i
    exact ⟨a, b, c, d, ⟨e1, e2, e3, hN0.trans e4, e5⟩, f⟩
  have hγpos : 0 < (h.R.leg 0).γ := by
    rw [hOK.scale.2]
    exact one_div_pos.2 hK0
  have hγ : (h.R.leg 0).γ ≤ γ₀ := by
    rw [hOK.scale.2, one_div_le hK0 hγ₀]
    exact hγ₀M.trans hKhalf
  have hend : ∀ i, i + 1 ≤ J → legEnd h.R i = levelTime C₁ Rs M (i + 1) := fun i hi =>
    hOK.nodes.1 (i + 1) (by omega) hi
  have hend0 : legEnd h.R 0 = C₁ * Real.log M := by
    rw [hend 0 hJ1]
    simp [levelTime]
  have hT₀ : T₀ ≤ legEnd h.R 0 := by
    rw [hend0]
    exact hTM.trans (le_mul_of_one_le_left hlog0.le (by linarith))
  have hgrid : gridTime (h.R.leg 0).g (h.R.ret 0) + 1 ≤ legEnd h.R 0 := by
    have h1 : gridTime (h.R.leg 0).g (h.R.ret 0) ≤ 61 * Real.log M := hOK.start.2
    have h2 := mul_le_mul_of_nonneg_right hC₁62 hlog0.le
    rw [hend0]
    linarith
  have hratio : ∀ i < J - 1, 10 * legEnd h.R i ≤ legEnd h.R (i + 1) := by
    intro i hi
    rw [hend i (by omega), hend (i + 1) (by omega)]
    unfold levelTime
    simp only [Nat.add_sub_cancel]
    rw [pow_succ]
    have h0 : 0 ≤ C₁ * Real.log M * Rs ^ i :=
      mul_nonneg (mul_nonneg hC₁0.le hlog0.le) (pow_nonneg hRs0.le _)
    have := mul_le_mul_of_nonneg_left hRs h0
    linarith
  have hkeep3 := hkeep2 h.L h.n h.Ωs h.P h.R Ng τs hOK.coh hRH hγ hT₀ hgrid (J - 1)
    (fun i hi => hstop i (by change i ≤ J; omega)) hratio
  set d := dPow M (-(1 / 100000)) with hddef
  have hd0 : 0 ≤ d := (eligible_dPow_pos hM0 _).le
  have hZ : (8 + Ce) * Real.log M ^ 2 * ((lo.Cq + 1) * Rs * (τ / 200) * d) ≤ ce := by
    have h1 := mul_le_mul_of_nonneg_right hA2 (mul_nonneg hce.le hd0)
    have e1 : dPow M (1 / 100000) * d = 1 := by
      rw [hddef, eligible_dPow_add hM0, add_neg_cancel, eligible_dPow_eq hM0, zero_div,
        Real.rpow_zero]
    have e2 : (lo.Cq + 1) * Rs * (τ / 200) * (8 + Ce) / ce * Real.log M ^ 2 * (ce * d) =
        (8 + Ce) * Real.log M ^ 2 * ((lo.Cq + 1) * Rs * (τ / 200) * d) := by
      field_simp
    have e3 : dPow M (1 / 100000) * (ce * d) = ce * (dPow M (1 / 100000) * d) := by ring
    rw [e2, e3, e1, mul_one] at h1
    exact h1
  have hCqlog : 0 < (lo.Cq + 1) * Real.log M := mul_pos (by linarith) hlog0
  have hcK : ce * M ≤ ce * h.K M * ((lo.Cq + 1) * Real.log M) :=
    (mul_le_mul_of_nonneg_left hMK hce.le).trans (le_of_eq (by ring))
  have hA0 : 0 ≤ (lo.Cq + 1) * Rs * (τ / 200) * d :=
    mul_nonneg (mul_nonneg (mul_nonneg (by linarith) hRs0.le) hε.le) hd0
  set N := τ / 200 * Rs / 10 * M * d with hNdef
  have hN0' : 0 ≤ N := by positivity
  have hlog2 : Real.log M ≤ Real.log M ^ 2 := le_self_pow₀ hlog two_ne_zero
  have hCeN : Ce * N ≤ ce * h.K M / 2 := by
    have h1 : Ce * Real.log M * ((lo.Cq + 1) * Rs * (τ / 200) * d) ≤ ce :=
      (mul_le_mul_of_nonneg_right (mul_le_mul (by linarith : Ce ≤ 8 + Ce) hlog2 hlog0.le
        (by linarith)) hA0).trans hZ
    have h2 : Ce * N * ((lo.Cq + 1) * Real.log M) ≤
        ce * h.K M / 2 * ((lo.Cq + 1) * Real.log M) := by
      have h3 := mul_le_mul_of_nonneg_right h1 hM0.le
      have e : Ce * N * ((lo.Cq + 1) * Real.log M) =
          Ce * Real.log M * ((lo.Cq + 1) * Rs * (τ / 200) * d) * M / 10 := by
        rw [hNdef]
        ring
      have h4 : 0 ≤ ce * M := mul_nonneg hce.le hM0.le
      linarith
    exact le_of_mul_le_mul_right h2 hCqlog
  have hnN : 10 * N * Real.log M ≤ ce * h.K M / 8 := by
    have h1 : 8 * Real.log M ^ 2 * ((lo.Cq + 1) * Rs * (τ / 200) * d) ≤ ce :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith : (8 : ℝ) ≤ 8 + Ce)
        (sq_nonneg _)) hA0).trans hZ
    have h2 : 10 * N * Real.log M * ((lo.Cq + 1) * Real.log M) ≤
        ce * h.K M / 8 * ((lo.Cq + 1) * Real.log M) := by
      have h3 := mul_le_mul_of_nonneg_right h1 hM0.le
      have e : 10 * N * Real.log M * ((lo.Cq + 1) * Real.log M) =
          8 * Real.log M ^ 2 * ((lo.Cq + 1) * Rs * (τ / 200) * d) * M / 8 := by
        rw [hNdef]
        ring
      linarith
    exact le_of_mul_le_mul_right h2 hCqlog
  have h6 : 6 * Real.log M ≤ ce * h.K M / 8 := by
    have h1 := mul_le_mul_of_nonneg_left h48 hce.le
    have e : ce * (48 * (lo.Cq + 1) / ce * Real.log M ^ 2) =
        48 * Real.log M * ((lo.Cq + 1) * Real.log M) := by
      field_simp
    have h2 : 48 * Real.log M * ((lo.Cq + 1) * Real.log M) ≤
        ce * h.K M * ((lo.Cq + 1) * Real.log M) := by linarith
    have := le_of_mul_le_mul_right h2 hCqlog
    linarith
  set B := Ce * (1 + M) * Real.exp (-(ce * h.K M / 2)) with hBdef
  have hkeepL : ∀ (md : ℕ) (S : h.Ω → Matrix (Site h.L) (Fin md) ℝ) (A : Set h.Ω),
      Measurable[gridPast (h.R.ret 0)] S →
      (∀ ω ∈ A, KeptBound (h.R.datAt ω 0 (h.R.ret 0)) (S ω) (1 / (H₁ ^ 2 * h.Y)) H₁) →
      (md : ℝ) ≤ N → ∀ i < J, h.μ (A ∩ {ω | (∀ i' ≤ i, legLen h.R i' < τs i' ω) ∧
        (∀ i' < i, JumpClose h.R (S ω) δ i' ω) ∧
        (∀ i' < i, LegKept h.R (S ω) Hk (τ / 200) i' ω) ∧
        ¬ LegKept h.R (S ω) Hk (τ / 200) i ω}) ≤ ENNReal.ofReal B := by
    intro md S A hS hA hmd i hi
    have hb : Real.exp (-(τ / 200 * legEnd h.R 0 / 4)) ≤ 1 / (H₁ ^ 2 * h.Y) := by
      rw [hend0, Real.exp_neg, inv_eq_one_div]
      refine one_div_le_one_div_of_le (mul_pos (pow_pos (by linarith) 2) hY0) ?_
      have h1 : H₁ ^ 2 * h.Y ≤ H₁ ^ 2 * lo.Cq * Real.log M := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hOK.range.2.2.1 (sq_nonneg _)
      have h3 : M ^ (τ * C₁ / 800) = Real.exp (τ / 200 * (C₁ * Real.log M) / 4) := by
        rw [Real.rpow_def_of_pos hM0]
        congr 1
        ring
      exact h1.trans (hHY.trans_eq h3)
    have hmu : IsProbabilityMeasure h.μ := by
      have : IsProbabilityMeasure (stdGauss (Site h.L)) := by unfold stdGauss; infer_instance
      unfold CenHost.μ gridMeasure
      infer_instance
    have key := hkeep3 md S _ A hS hb (fun ω hω => by
      have h1 := hA ω hω
      have h2 : h.R.datAt ω 0 (h.R.ret 0) = (h.R.leg 0).dat ω 0 := by
        unfold LegRun.datAt
        rw [Nat.sub_self]
      rw [h2] at h1
      exact keptBound_mono le_rfl hHk1 h1) i (by omega) Set.univ MeasurableSet.univ
    change h.μ (Set.univ ∩ _) ≤ _ * h.μ Set.univ at key
    rw [Set.univ_inter, measure_univ, mul_one] at key
    refine key.trans (ENNReal.ofReal_le_ofReal ?_)
    have hle : legEnd h.R i ≤ M := by
      rw [hend i (by omega)]
      exact ((eligible_level hC₁0.le (by linarith) hlog0.le (by omega : i + 1 ≤ J)).trans
        hTJ').trans hlast.1
    have h0 : 0 ≤ legEnd h.R i := by
      rw [hend i (by omega)]
      exact (mul_nonneg hC₁0.le hlog0.le).trans
        (eligible_level_ge hC₁0.le (by linarith) hlog0.le _)
    have hexp : Ce * (md : ℝ) - ce / (h.R.leg 0).γ ≤ -(ce * h.K M / 2) := by
      rw [hOK.scale.2, div_div_eq_mul_div, div_one]
      have := mul_le_mul_of_nonneg_left hmd (by linarith : (0 : ℝ) ≤ Ce)
      linarith
    rw [hBdef]
    refine mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) (by linarith))
      (Real.exp_le_exp.2 hexp) (Real.exp_pos _).le (mul_nonneg (by linarith) (by linarith))
  have hstep : (h.step M : ℝ) ≤ M ^ 2 := by
    have hmass : h.mass M = h.K M * h.Y := (div_mul_cancel₀ _ hY0.ne').symm
    have hm0 : 0 ≤ h.mass M := by
      rw [hmass]
      positivity
    have hmu : h.mass M ≤ (lo.Cq + 1) * lo.Cq * M := by
      rw [hmass]
      refine (mul_le_mul hOK.range.1.2.2.1 hOK.range.2.2.1 hY0.le
        (mul_nonneg (by linarith) (div_nonneg hM0.le hlog0.le))).trans (le_of_eq ?_)
      field_simp
    have hlm : Real.log (h.mass M) ≤ (lo.Cq + 1) * lo.Cq * M :=
      (Real.log_le_self hm0).trans hmu
    have hHb : (listBlock M : ℝ) ≤ M ^ (1 / 4 : ℝ) := by
      refine (Nat.floor_le (eligible_dPow_pos hM0 _).le).trans ?_
      rw [eligible_dPow_eq hM0]
      exact Real.rpow_le_rpow_of_exponent_le hM1.le (by norm_num)
    have hb0 : 0 ≤ (lo.Cq + 1) * lo.Cq * M :=
      mul_nonneg (mul_nonneg (by linarith) (by linarith)) hM0.le
    change ((⌊(listBlock M : ℝ) * Real.log (h.mass M)⌋₊ : ℕ) : ℝ) ≤ M ^ 2
    refine (Nat.cast_le.2 (Nat.floor_mono
      (mul_le_mul_of_nonneg_left hlm (Nat.cast_nonneg _)))).trans
      ((Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) hb0)).trans ?_)
    refine (mul_le_mul hHb (mul_le_mul_of_nonneg_right hCC hM0.le) hb0
      (Real.rpow_nonneg hM0.le _)).trans ?_
    rw [← Real.rpow_add_one hM0.ne', ← Real.rpow_add hM0, ← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_le hM1.le (by norm_num)
  have hH : 1 ≤ listBlock M := by
    refine Nat.le_floor ?_
    rw [Nat.cast_one, eligible_dPow_eq hM0]
    exact Real.one_le_rpow hM1.le (by norm_num)
  have hlenmono : ∀ j, j ≤ J → listLen (τ / 200) C₁ Rs M j ≤ listLen (τ / 200) C₁ Rs M J :=
    fun j hj => eligible_listLen_mono hε.le hC₁0.le (by linarith) hlog0.le hj
  have hcount : ∀ j, j ≤ J → listCount (τ / 200) C₁ Rs M j ≤ listCount (τ / 200) C₁ Rs M J :=
    fun j hj => Nat.le_of_mul_le_mul_right (hlenmono j hj) hH
  have hnJ : (listCount (τ / 200) C₁ Rs M J : ℝ) ≤ N :=
    le_trans (Nat.cast_le.2 (Nat.le_mul_of_pos_right _ hH)) hlenJ
  have hfin : ∀ (j : ℕ) (x : Site h.L), {D | IsListFrom ((x.1.val : ℤ), (x.2.val : ℤ))
      (listCount (τ / 200) C₁ Rs M j) (h.step M) (listBlock M) D}.Finite := fun j x =>
    Set.finite_of_encard_le_coe (card_listFrom_le _ _ _ _)
  have hcard : ∀ j ≤ J, ∀ x, (hfin j x).toFinset.card ≤
      6 * (4 * (h.step M + 1) ^ 4) ^ listCount (τ / 200) C₁ Rs M J := by
    intro j hj x
    have h1 := card_listFrom_le ((x.1.val : ℤ), (x.2.val : ℤ))
      (listCount (τ / 200) C₁ Rs M j) (h.step M) (listBlock M)
    rw [(hfin j x).encard_eq_coe_toFinset_card] at h1
    refine le_trans (by exact_mod_cast h1) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right
      (Nat.mul_pos (by norm_num) (pow_pos (Nat.succ_pos _) _)) (hcount j hj)))
  set Ev : ℕ → Site h.L → List (ℤ × ℤ) → Set h.Ω := fun j x D =>
    {ω | ω ∈ h.warm ∧ h.RunGood lo ⟨k, H₁, τ, α, H₂, Hs, C₁, D₁, Rs, c₂, c₃, H₃, cv, AF, N0⟩ M ω ∧
      (∃ P, (h.gd ⟨k, H₁, τ, α, H₂, Hs, C₁, D₁, Rs, c₂, c₃, H₃, cv, AF, N0⟩ M ω).Elig
        (failR h.R h.rs τ ω) j P ∧ x ∈ (h.rs ω).supp P) ∧
      ¬ ListSpace (h.R.datAt ω (j - 1) (h.R.ret j)) D (τ / 200 * tN h.R j / 2)} with hEv
  have hone : ∀ j, 1 ≤ j → j ≤ J → ∀ x, ∀ D ∈ (hfin j x).toFinset,
      h.μ (Ev j x D) ≤ J * ENNReal.ofReal B := by
    intro j hj1 hjJ x D hD
    rw [Set.Finite.mem_toFinset] at hD
    have hDlen : (D.length : ℝ) ≤ N :=
      le_trans (Nat.cast_le.2 (hD.length_le.trans (hlenmono j hjJ))) hlenJ
    have hlen : ((listCount (τ / 200) C₁ Rs M j * (2 * h.step M + 1) : ℕ) : ℝ) ≤
        M ^ (4 : ℝ) := by
      have h1 : (listCount (τ / 200) C₁ Rs M j : ℝ) ≤ N :=
        le_trans (Nat.cast_le.2 (hcount j hjJ)) hnJ
      have h2 : N ≤ τ / 200 * Rs / 10 * M := by
        rw [hNdef]
        exact mul_le_of_le_one_right (by positivity) hd5
      have h3 : (2 * (h.step M : ℝ) + 1) ≤ 3 * M ^ 2 := by
        have : 1 ≤ M ^ 2 := one_le_pow₀ hM1.le
        linarith only [this, hstep]
      have h4 : M ^ (4 : ℝ) = M ^ 4 := by
        rw [← Real.rpow_natCast]
        norm_num
      push_cast
      refine (mul_le_mul (h1.trans h2) h3 (by positivity) (by positivity)).trans ?_
      have h5 := mul_le_mul_of_nonneg_right hεM (pow_nonneg hM0.le 3)
      rw [h4]
      linarith
    refine (eligible_one_list h hOK hlog hM1 (show 4 ≤ C₁ by linarith) hRs h12 hH₁ hY0 hγpos
      hjump' τs hτs hj1 hjJ x hD hlen
      (fun S A hS hA i hi => hkeepL D.length S A hS hA hDlen i hi)).trans ?_
    exact mul_le_mul_left (Nat.cast_le.2 hjJ) _
  have hL2 : (0 : ℝ) < (h.L : ℝ) ^ 2 := by
    have : (0 : ℝ) < h.L := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne h.L)
    positivity
  have hV : ((h.L : ℝ) ^ 2) ^ 62 ≤ Real.exp (62 * (cv * h.K M)) := by
    calc ((h.L : ℝ) ^ 2) ^ 62 = Real.exp (62 * Real.log ((h.L : ℝ) ^ 2)) := by
          rw [show (62 : ℝ) = ((62 : ℕ) : ℝ) by norm_num, Real.exp_natCast_mul, Real.exp_log hL2]
      _ ≤ _ := Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left
          (le_trans (le_add_of_nonneg_left zero_le_one) hOK.vol.1) (by norm_num))
  have hVK : ((h.L : ℝ) ^ 2) ^ 62 ≤ Real.exp (ce * h.K M / 4) := by
    refine hV.trans (Real.exp_le_exp.2 ?_)
    have h1 : cv ≤ ce / 248 := hcv.2.trans (min_le_left _ _)
    have := mul_le_mul_of_nonneg_right h1 hK0.le
    linarith
  have hnum : 4 * ((h.L : ℝ) ^ 2) ^ 62 ≤ Real.exp (M ^ 39 / 2) := by
    have h1 : (4 : ℝ) ≤ Real.exp 2 := by
      have h2 : (2 : ℝ) ≤ Real.exp 1 := by
        have := Real.add_one_le_exp (1 : ℝ)
        linarith
      calc (4 : ℝ) = 2 * 2 := by norm_num
        _ ≤ Real.exp 1 * Real.exp 1 := mul_le_mul h2 h2 zero_le_two (Real.exp_pos _).le
        _ = Real.exp 2 := by
          rw [← Real.exp_add]
          norm_num
    have h4 : 62 * (cv * h.K M) ≤ 62 * M := by
      have h5 : cv ≤ 1 := hcv.2.trans (min_le_right _ _)
      have := mul_le_mul h5 hKM hK0.le zero_le_one
      linarith
    have h6 : 2 + 62 * M ≤ M ^ 39 / 2 := by
      have h7 : M ^ 4 ≤ M ^ 39 := pow_le_pow_right₀ hM1.le (by norm_num)
      have h8' : (512 : ℝ) ≤ M ^ 3 := by
        have := pow_le_pow_left₀ (by norm_num) h8 3
        linarith
      have h9 := mul_le_mul_of_nonneg_right h8' hM0.le
      have e : M ^ 3 * M = M ^ 4 := by ring
      linarith
    refine (mul_le_mul h1 (hV.trans (Real.exp_le_exp.2 h4)) (pow_nonneg hL2.le _)
      (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 h6
  have hdisp := eligible_disp h hOK hM1.le hK1 hnum
  set Bdisp := {ω : h.Ω | ∃ k, h.R.ret 0 ≤ k ∧ k ≤ h.n ∧ ∃ x, M ^ (-10 : ℝ) ≤
    |∑ m ∈ Finset.Ico (h.R.ret 0) k,
      Real.sqrt ((h.R.leg 0).g.stepVarN (h.R.leg 0).γ m) * drawAt ω m x|} with hBdisp
  set Blist := ⋃ j ∈ Finset.Icc 1 J, ⋃ x ∈ (Finset.univ : Finset (Site h.L)),
    ⋃ D ∈ (hfin j x).toFinset, Ev j x D with hBlist
  have hlist : h.μ Blist ≤ ENNReal.ofReal ((((h.L : ℝ) ^ 2) ^ (-61 : ℝ)) / 2) := by
    set Nc := 6 * (4 * (h.step M + 1) ^ 4) ^ listCount (τ / 200) C₁ Rs M J with hNc
    have hsum' : h.μ Blist ≤ (J : ENNReal) * (((h.L * h.L : ℕ) : ENNReal) *
        ((Nc : ENNReal) * (J * ENNReal.ofReal B))) := by
      refine (measure_biUnion_finset_le _ _).trans ?_
      refine (Finset.sum_le_card_nsmul _ _ (((h.L * h.L : ℕ) : ENNReal) *
        ((Nc : ENNReal) * (J * ENNReal.ofReal B))) fun j hj => ?_).trans (le_of_eq ?_)
      · rw [Finset.mem_Icc] at hj
        refine (measure_biUnion_finset_le _ _).trans ?_
        refine (Finset.sum_le_card_nsmul _ _ ((Nc : ENNReal) * (J * ENNReal.ofReal B))
          fun x _ => ?_).trans (le_of_eq ?_)
        · refine (measure_biUnion_finset_le _ _).trans ?_
          refine (Finset.sum_le_card_nsmul _ _ (J * ENNReal.ofReal B)
            fun D hD => hone j hj.1 hj.2 x D hD).trans ?_
          rw [nsmul_eq_mul]
          exact mul_le_mul_left (Nat.cast_le.2 (hcard j hj.2 x)) _
        · rw [nsmul_eq_mul, Finset.card_univ, Fintype.card_prod, ZMod.card]
      · rw [nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]
    refine hsum'.trans ?_
    have hB0 : 0 ≤ B := by
      rw [hBdef]
      exact mul_nonneg (mul_nonneg (by linarith) (by linarith)) (Real.exp_pos _).le
    have hreal : (J : ℝ) * ((h.L * h.L : ℕ) * ((Nc : ℝ) * (J * B))) ≤
        ((h.L : ℝ) ^ 2) ^ (-61 : ℝ) / 2 := by
      have e : ((h.L * h.L : ℕ) : ℝ) = (h.L : ℝ) ^ 2 := by
        push_cast
        ring
      have e' : (Nc : ℝ) =
          6 * (4 * ((h.step M : ℝ) + 1) ^ 4) ^ listCount (τ / 200) C₁ Rs M J := by
        rw [hNc]
        push_cast
        ring
      rw [e, e', hBdef]
      refine eligible_count h8 hL2 hVK (Nat.cast_nonneg _) hstep (Nat.cast_nonneg _) hJM
        (by linarith) hCeM (le_trans ?_ hnN) h6
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hnJ (by norm_num)) hlog0.le
    refine le_trans (le_of_eq ?_) (ENNReal.ofReal_le_ofReal hreal)
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ENNReal.ofReal_natCast, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
  have hsub : {ω | ω ∈ h.warm ∧ ω ∈ h.Untr ∧
      h.RunGood lo ⟨k, H₁, τ, α, H₂, Hs, C₁, D₁, Rs, c₂, c₃, H₃, cv, AF, N0⟩ M ω ∧
      ¬ ∀ j, 1 ≤ j → j ≤ J →
        h.OrdGood ⟨k, H₁, τ, α, H₂, Hs, C₁, D₁, Rs, c₂, c₃, H₃, cv, AF, N0⟩ M j ω} ⊆
      Bdisp ∪ Blist := by
    rintro ω ⟨hw, -, hgood, hnot⟩
    push Not at hnot
    obtain ⟨j, hj1, hjJ, hbad⟩ := hnot
    by_cases hL : ∀ P, (h.gd ⟨k, H₁, τ, α, H₂, Hs, C₁, D₁, Rs, c₂, c₃, H₃, cv, AF, N0⟩
          M ω).Elig (failR h.R h.rs τ ω) j P → ∀ (root : ℤ × ℤ) (D : List (ℤ × ℤ)),
        toSite h.L root ∈ (h.rs ω).supp P →
        IsListFrom root (listCount (τ / 200) C₁ Rs M j) (h.step M) (listBlock M) D →
        ListSpace (h.R.datAt ω (j - 1) (h.R.ret j)) D (τ / 200 * tN h.R j / 2)
    · left
      have hd : ¬ ∀ k, h.R.ret 0 ≤ k → k ≤ h.R.ret j → ∀ x,
          |h.v ω k x - h.v₀ ω x| ≤ M ^ (-10 : ℝ) := fun hd => hbad ⟨hL, hd⟩
      push Not at hd
      obtain ⟨m, hm0, hmj, x, hx⟩ := hd
      refine ⟨m, hm0, hmj.trans ((hOK.coh.1.monotone (show j ≤ J + 1 by omega)).trans
        hOK.nodes.2.2.le), x, ?_⟩
      have e : h.v ω m x - h.v₀ ω x = (∑ i ∈ Finset.Ico (h.R.ret 0) m,
          Real.sqrt ((h.R.leg 0).g.stepVarN (h.R.leg 0).γ i) * drawAt ω i x) / h.Y := by
        unfold CenHost.v
        rw [add_sub_cancel_left, eligible_gridX, eligible_gridX, Finset.sum_Ico_eq_sub _ hm0]
      rw [e, abs_div, abs_of_pos hY0] at hx
      exact hx.le.trans (div_le_self (abs_nonneg _) hY1)
    · right
      push Not at hL
      obtain ⟨P, hE, root, D, hroot, hD, hnl⟩ := hL
      set x := toSite h.L root with hx
      set t := root - ((x.1.val : ℤ), (x.2.val : ℤ)) with ht
      have htz : toSite h.L t = 0 := by
        have h1 : toSite h.L ((x.1.val : ℤ), (x.2.val : ℤ)) = x := by
          ext <;> simp [toSite]
        have h2 : toSite h.L t =
            toSite h.L root - toSite h.L ((x.1.val : ℤ), (x.2.val : ℤ)) := by
          rw [ht]
          ext <;> simp [toSite]
        rw [h2, h1, ← hx, sub_self]
      have hD' := eligible_listFrom_shift (t := t) hD
      rw [show root - t = ((x.1.val : ℤ), (x.2.val : ℤ)) from sub_sub_cancel _ _] at hD'
      refine Set.mem_iUnion₂.2 ⟨j, Finset.mem_Icc.2 ⟨hj1, hjJ⟩, Set.mem_iUnion₂.2
        ⟨x, Finset.mem_univ _, Set.mem_iUnion₂.2 ⟨D.map (· - t),
          (Set.Finite.mem_toFinset _).2 hD', hw, hgood, ⟨P, hE, hroot⟩,
          fun hc => hnl (eligible_listSpace_shift htz hc)⟩⟩⟩
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  refine (add_le_add hdisp hlist).trans (le_of_eq ?_)
  have h0 : 0 ≤ ((h.L : ℝ) ^ 2) ^ (-61 : ℝ) / 2 :=
    div_nonneg (Real.rpow_nonneg hL2.le _) zero_le_two
  rw [← ENNReal.ofReal_add h0 h0, add_halves]
  rfl

/-- The protected lists in the order of the constants, for low data `lo H₂`. -/
private theorem eligible_lists_in (lo : ℝ → LowPar) (hlo : ∀ H, 1 ≤ H → (lo H).OK)
    (hK : LegKeepStmt) : InOrder fun pr e M => eligible_concl (lo pr.H₂) pr e M := by
  unfold InOrder
  filter_upwards [eventually_ge_atTop 600] with k hk
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with H₁ hH₁
  have hτ0 : (0 : ℝ) < min (1 / 40000) (1 / (1000 * ((k : ℝ) + 15))) :=
    lt_min (by norm_num) (by positivity)
  filter_upwards [Ioc_mem_nhdsGT hτ0] with τ hτ
  filter_upwards [Ioc_mem_nhdsGT (div_pos hτ.1 (by positivity : (0 : ℝ) < 10 ^ 5))] with α hα
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with H₂ hH₂
  exact eligible_lists_tail (lo H₂) (hlo H₂ hH₂) hK hk hH₁ hτ hα hH₂

/-- the lists of the tested components keep their floors through all remote jumps, and the native
displacement stays below `M^{−10}`. -/
theorem inner_lists' (lo : LowPar) (hlo : lo.OK) (hK : LegKeepStmt) : ForHosts' lo fun lo pr _ M h
    =>
    h.μ {ω | ω ∈ h.warm ∧ ω ∈ h.Untr ∧ h.RunGood lo pr M ω ∧
      ¬ ∀ j, 1 ≤ j → j ≤ pr.J M → h.OrdGood pr M j ω} ≤ h.small := by
  refine InLow.of_mid (Q := fun lo pr _ M h => h.μ {ω | ω ∈ h.warm ∧ ω ∈ h.Untr ∧
      h.RunGood lo pr M ω ∧ ¬ ∀ j, 1 ≤ j → j ≤ pr.J M → h.OrdGood pr M j ω} ≤ h.small) hlo ?_
  unfold InLow
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with kt hkt
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with sl hsl
  filter_upwards [eventually_ge_atTop (2 * kt)] with c hc
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with cx hcx
  exact eligible_lists_in (lo.mid kt sl c cx) (fun _ hH => hlo.mid hkt hsl hc hcx hH) hK

end Anderson2D.Inner
