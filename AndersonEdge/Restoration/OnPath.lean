module

public import AndersonEdge.Growth.Jumps
public import AndersonEdge.Restoration.Near

/-!
# The returns away from a tested component

§38.3 [sub:growth-3] with §§42 [sec:restoration], 43.4 [sub:joint-4]: the returns before the round
of a tested component, seen from its selected sites.
-/

@[expose] public section

open Matrix MeasureTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Return Anderson2D.Spatial
open Anderson2D.Forest AndersonEdge.Lower

noncomputable section

namespace AndersonEdge

/-- The nominal and the selected sites of a component, the enlargement of §38.1 [sub:growth-1]. -/
def AsmPath.labSites {l kt n : ℕ} [NeZero l] [NeZero kt] {Ωs : Fin (n + 1) → Type}
    [∀ k, MeasurableSpace (Ωs k)] (Q : AsmPath l kt n Ωs) (S : Finset (TileIndex kt kt))
    (ω : GridSpace (Site l) n Ωs) : Set (Site l) := {y | ∃ j, y = Q.Y.nom S j ∨ y = Q.Y.site S ω j}

/-- **The return at the level `m` seen from the component `S`**, §38.3 [sub:growth-3]: the change of
`Z` and of the fourth norms on the selected sites, and the change of `log y` and of the entries at
the sites of the enlargement. -/
def AsmPath.ReturnAt {l kt n : ℕ} [NeZero l] [NeZero kt] {Ωs : Fin (n + 1) → Type}
    [∀ k, MeasurableSpace (Ωs k)] (Q : AsmPath l kt n Ωs) (K : StageConst) (H : HostPar) (m : ℕ)
    (S : Finset (TileIndex kt kt)) (ω : GridSpace (Site l) n Ωs) : Prop :=
  let d := nodeSt Q.g H.u (4 - H.d) Q.n₀ (Q.op K H m ω) (Q.nd (m + 1)) ω
  let d' := nodeSt Q.g H.u (4 - H.d) Q.n₀ (Q.op K H (m + 1) ω) (Q.nd (m + 1)) ω
  RetStep d d' (Q.Y.wt S ω) (Q.Y.site S ω) (Real.exp (-(Real.exp (Q.t H (m + 1)) / 24))) ∧
    ∀ y ∈ Q.labSites S ω, ∀ z ∈ Q.labSites S ω, |Real.log (d'.y y) - Real.log (d.y y)| ≤ 1 ∧
      ‖d'.G y z - d.G y z‖ ≤ 1

/-! ### Distances, states and entries -/

/-- The distance of this library is the distance of the torus of the dependency. -/
private lemma onPath_dist {l : ℕ} [NeZero l] (x z : Site l) :
    AndersonEdge.torusDist x z = Anderson2D.torusDist x z := by
  simp only [AndersonEdge.torusDist, Anderson2D.torusDist, AndersonEdge.cyclicDist,
    Anderson2D.cyclicDist]

/-- The distance of the torus is symmetric. -/
private lemma onPath_dist_comm {l : ℕ} [NeZero l] (x z : Site l) :
    AndersonEdge.torusDist x z = AndersonEdge.torusDist z x := by
  simp only [AndersonEdge.torusDist, AndersonEdge.cyclicDist, min_comm]

/-- The triangle inequality for the distance of the torus. -/
private lemma onPath_dist_triangle {l : ℕ} [NeZero l] (x y z : Site l) :
    (AndersonEdge.torusDist x z : ℝ) ≤
      AndersonEdge.torusDist x y + AndersonEdge.torusDist y z := by
  simp only [onPath_dist]
  exact_mod_cast Anderson2D.Return.transferSquares_torusDist_triangle x y z

/-- The field on the domain of the root has a positive imaginary part. -/
private lemma onPath_root_y {l : ℕ} [NeZero l] {H₀ : Matrix (Site l) (Site l) ℂ} {E γ : ℝ}
    {p : (Site l → ℝ) × ℝ} (h : p ∈ rootDomain' H₀ E γ) (a : Site l) :
    0 < (stateData' H₀ E γ p).y a := by
  simp only [RespData.y, stateData']
  have hc : ∃ ν q, IsGappedRoot (respHam' H₀ p.1) E (remVar γ p.2) q ν := h
  unfold rootField'
  rw [dite_eq_left h]
  obtain ⟨q, hq⟩ := hc.choose_spec
  exact hq.1.2.2 a

/-- `y > 0` at a node of the path on the domain of the root. -/
private lemma onPath_node_y {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type}
    {g : GridNodes n} {u E : ℝ} {n₀ k : ℕ} {A : Matrix (Site l) (Site l) ℂ}
    {ω : GridSpace (Site l) n Ωs} (h : nodePt g u n₀ k ω ∈ rootDomain' A E (1 / u)) (a : Site l) :
    0 < (nodeSt g u E n₀ A k ω).y a := by
  unfold nodeSt
  exact onPath_root_y h a

/-- The size parameter and the width of a state at a node of the path are positive. -/
private lemma onPath_node_pos {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type}
    (g : GridNodes n) {u : ℝ} (hu : 0 < u) (E : ℝ) (n₀ : ℕ) (A : Matrix (Site l) (Site l) ℂ)
    (k : ℕ) (ω : GridSpace (Site l) n Ωs) :
    0 < (nodeSt g u E n₀ A k ω).m ∧ 0 < (nodeSt g u E n₀ A k ω).β := by
  simp only [nodeSt, stateData', nodePt, remVar]
  constructor <;> positivity

/-- An entry in a column of `U` against the operator norm on the columns of `U`. -/
private lemma onPath_entry {l : ℕ} [NeZero l] {M : Matrix (Site l) (Site l) ℂ}
    {U : Finset (Site l)} {ε : ℝ} (hε : 0 ≤ ε) (h : OpNormLe (M * projOn U) ε) (y : Site l)
    {z : Site l} (hz : z ∈ U) : ‖M y z‖ ≤ ε := by
  have h1 := h (Pi.single z 1)
  have h2 : ∀ a, ((M * projOn U) *ᵥ (Pi.single z 1 : Site l → ℂ)) a = M a z := fun a => by
    rw [Matrix.mulVec_single_one, col_apply, projOn, mul_diagonal, ite_eq_left hz, mul_one]
  have h3 : ∑ a, ‖(Pi.single z 1 : Site l → ℂ) a‖ ^ 2 = 1 := by
    rw [Finset.sum_eq_single z (fun b _ hb => by rw [Pi.single_eq_of_ne hb]; simp) (by simp)]
    simp
  rw [h3, mul_one] at h1
  simp only [h2] at h1
  have h4 : ‖M y z‖ ^ 2 ≤ ε ^ 2 :=
    (Finset.single_le_sum (f := fun a => ‖M a z‖ ^ 2) (fun a _ => sq_nonneg _)
      (Finset.mem_univ y)).trans h1
  exact (sq_le_sq₀ (norm_nonneg _) hε).1 h4

/-- The changes at a return with a larger error. -/
private lemma onPath_retStep_mono {l : ℕ} [NeZero l] {N : ℕ} {d d' : RespData l}
    {w : Fin N → ℝ} {x : Fin N → Site l} {η η' : ℝ} (h : RetStep d d' w x η) (hη : η ≤ η') :
    RetStep d d' w x η' :=
  ⟨h.change.trans hη, fun v hv => (h.fourth v hv).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right hη (Finset.sum_nonneg fun _ _ => sq_nonneg _)))⟩

/-! ### Times -/

/-- Every scale of (31.3) [eq:R3] is at least `D^{1.3}`. -/
private lemma onPath_scale_ge {u : ℝ} (hu : 1 ≤ u) {n : ℕ} (hn : 1 ≤ n) :
    u ^ (13 / 100000 : ℝ) ≤ levelScale u n := by
  have hD : 1 ≤ scaleD u := by
    unfold scaleD
    exact Real.one_le_rpow hu (by norm_num)
  have e : u ^ (13 / 100000 : ℝ) = scaleD u ^ (13 / 10 : ℝ) := by
    unfold scaleD
    rw [← Real.rpow_mul (zero_le_one.trans hu)]
    norm_num
  have hord : ∀ k : ℕ, 1 ≤ k → scaleD u ^ (13 / 10 : ℝ) ≤ ordScale u k := by
    intro k hk
    have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hr : 0 ≤ ordRate := by
      unfold ordRate
      norm_num
    unfold ordScale
    exact Real.rpow_le_rpow_of_exponent_le hD
      (le_add_of_nonneg_right (mul_nonneg hr (by linarith)))
  rw [e]
  unfold levelScale
  split_ifs with h
  · exact hord n hn
  · unfold lateScale
    have h1 : 1 ≤ numOrd := by
      unfold numOrd
      omega
    refine (hord numOrd h1).trans (le_mul_of_one_le_right ?_ (Real.one_le_rpow hD (by positivity)))
    exact Real.rpow_nonneg (zero_le_one.trans hD) _

/-- The time of the level `m ≥ 1` is at least `D^{1.3}`, (31.3) [eq:R3]. -/
private lemma onPath_time_scale {l kt n : ℕ} [NeZero l] [NeZero kt] {Ωs : Fin (n + 1) → Type}
    [∀ k, MeasurableSpace (Ωs k)] {Q : AsmPath l kt n Ωs} {K : StageConst} {H : HostPar}
    {A₀ κ a ε N0 AF D : ℝ} {𝒞 : SiteFam} (hQ : Q.Ok K H A₀ κ 𝒞 a ε N0 AF D) (hu : 1 ≤ H.u)
    {m : ℕ} (h1 : 1 ≤ m) (h2 : m ≤ lastLevel) : H.u ^ (13 / 100000 : ℝ) ≤ Q.t H (m + 1) := by
  rw [hQ.times.2.2.2 m h1 h2]
  exact (onPath_scale_ge hu h1).trans (hQ.times.2.2.1 m).1

/-- The time of a level is at least `s_w = 60 log u`. -/
private lemma onPath_time_log {l kt n : ℕ} [NeZero l] [NeZero kt] {Ωs : Fin (n + 1) → Type}
    [∀ k, MeasurableSpace (Ωs k)] {Q : AsmPath l kt n Ωs} {K : StageConst} {H : HostPar}
    {A₀ κ a ε N0 AF D : ℝ} {𝒞 : SiteFam} (hQ : Q.Ok K H A₀ κ 𝒞 a ε N0 AF D) {m : ℕ}
    (h2 : m ≤ lastLevel) : 60 * Real.log H.u ≤ Q.t H (m + 1) := by
  have h : ∀ i ≤ lastLevel + 1, Q.nd 0 ≤ Q.nd i := by
    intro i
    induction i with
    | zero => exact fun _ => le_rfl
    | succ i ih => exact fun hi => (ih (by omega)).trans (hQ.nodes.2.1 i (by omega)).le
  rw [← hQ.times.1]
  exact add_le_add (Anderson2D.RLists.gridTime_mono Q.g (h (m + 1) (by omega))) le_rfl

/-- For `u` large the radius `u² + 2u^κ + 4` of the labels is at most `e^{8t}/8` at every time
`t ≥ D^{1.3}`. -/
private lemma onPath_lab_row (κ : ℝ) : ∃ u₀ : ℝ, 1 ≤ u₀ ∧ ∀ u : ℝ, u₀ ≤ u → ∀ t : ℝ,
    u ^ (13 / 100000 : ℝ) ≤ t → u ^ 2 + 2 * u ^ κ + 4 ≤ Real.exp (8 * t) / 8 := by
  have h : ∀ᶠ u : ℝ in Filter.atTop, 1 ≤ u ∧
      (|κ| + 2) * Real.log u ≤ u ^ (13 / 100000 : ℝ) ∧
      Real.log 56 ≤ u ^ (13 / 100000 : ℝ) := by
    have h1 := (isLittleO_log_rpow_atTop (r := (13 / 100000 : ℝ)) (by norm_num)).bound
      (c := (|κ| + 2)⁻¹) (by positivity)
    have h2 := (tendsto_rpow_atTop (y := (13 / 100000 : ℝ)) (by norm_num)).eventually_ge_atTop
      (Real.log 56)
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ), h1, h2] with u g1 g2 g3
    refine ⟨g1, ?_, g3⟩
    rw [Real.norm_of_nonneg (Real.log_nonneg g1),
      Real.norm_of_nonneg (Real.rpow_nonneg (zero_le_one.trans g1) _)] at g2
    rwa [le_inv_mul_iff₀ (by positivity)] at g2
  obtain ⟨u₀, h₀⟩ := Filter.eventually_atTop.1 h
  refine ⟨max u₀ 1, le_max_right _ _, fun u hu t ht => ?_⟩
  obtain ⟨g1, g2, g3⟩ := h₀ u ((le_max_left _ _).trans hu)
  have hu0 : 0 < u := zero_lt_one.trans_le g1
  have hP : 1 ≤ u ^ (|κ| + 2) := Real.one_le_rpow g1 (by positivity)
  have h3 : u ^ 2 ≤ u ^ (|κ| + 2) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le g1 (by push_cast; linarith [abs_nonneg κ])
  have h4 : u ^ κ ≤ u ^ (|κ| + 2) :=
    Real.rpow_le_rpow_of_exponent_le g1 (by linarith [le_abs_self κ])
  have h5 : 56 * u ^ (|κ| + 2) ≤ Real.exp (8 * t) := by
    have e : 56 * u ^ (|κ| + 2) = Real.exp (Real.log 56 + (|κ| + 2) * Real.log u) := by
      rw [Real.exp_add, Real.exp_log (by norm_num), Real.rpow_def_of_pos hu0,
        mul_comm (Real.log u)]
    rw [e]
    refine Real.exp_le_exp.2 ?_
    have h6 : 0 ≤ u ^ (13 / 100000 : ℝ) := Real.rpow_nonneg hu0.le _
    linarith
  linarith

/-- For large `t` the double exponential absorbs `e^{Mt}` and `e^{2t}`. -/
private lemma onPath_double (M : ℝ) : ∃ t₀ : ℝ, 1 ≤ t₀ ∧ ∀ t : ℝ, t₀ ≤ t →
    Real.exp (M * t) * Real.exp (-(Real.exp t / 10)) ≤ 1 / 2 ∧
    2 * Real.exp (-(Real.exp t / 10)) * Real.exp (2 * t) +
      2 * Real.exp (-(Real.exp t / 20)) ^ 2 ≤ Real.exp (-(Real.exp t / 24)) := by
  refine ⟨max 1 (240 * (|M| + 4)), le_max_left _ _, fun t ht => ?_⟩
  simp only [max_le_iff] at ht
  obtain ⟨h1, h2⟩ := ht
  have hM := abs_nonneg M
  have h3 : 1 + t + t ^ 2 / 2 ≤ Real.exp t := Real.quadratic_le_exp_of_nonneg (by linarith)
  have h4 : 120 * (|M| + 4) * t ≤ Real.exp t := by nlinarith
  have h5 : M * t ≤ |M| * t := mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith)
  have e1 : Real.exp (-1) ≤ 1 / 2 := by linarith [Real.exp_neg_one_lt_d9]
  have e2 : Real.exp (-2) ≤ 1 / 4 := by
    have : Real.exp (-2) = Real.exp (-1) * Real.exp (-1) := by
      rw [← Real.exp_add]
      norm_num
    rw [this]
    nlinarith [Real.exp_pos (-1 : ℝ)]
  constructor
  · rw [← Real.exp_add]
    refine (Real.exp_le_exp.2 ?_).trans e1
    nlinarith
  · have g1 : Real.exp (-(Real.exp t / 10)) * Real.exp (2 * t) ≤
        Real.exp (-2) * Real.exp (-(Real.exp t / 24)) := by
      rw [← Real.exp_add, ← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      nlinarith [mul_nonneg hM (by linarith : 0 ≤ t)]
    have g2 : Real.exp (-(Real.exp t / 20)) ^ 2 ≤
        Real.exp (-2) * Real.exp (-(Real.exp t / 24)) := by
      rw [← Real.exp_natCast_mul, ← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      push_cast
      nlinarith [mul_nonneg hM (by linarith : 0 ≤ t)]
    have g3 := mul_le_mul_of_nonneg_right e2 (Real.exp_pos (-(Real.exp t / 24))).le
    linarith

/-! ### The outstanding set -/

/-- The outstanding set does not grow along the levels, §31.2. -/
private lemma onPath_out_anti {l kt n : ℕ} [NeZero l] [NeZero kt] {Ωs : Fin (n + 1) → Type}
    [∀ k, MeasurableSpace (Ωs k)] (Q : AsmPath l kt n Ωs) (K : StageConst) (H : HostPar)
    (ω : GridSpace (Site l) n Ωs) {r r' : ℕ} (h : r ≤ r') :
    Q.out K H ω r' ⊆ Q.out K H ω r := by
  classical
  induction h with
  | refl => exact Finset.Subset.refl _
  | step _ ih =>
    refine Finset.Subset.trans ?_ ih
    simp only [AsmPath.out]
    exact Finset.filter_subset _ _

/-- A component that is tested at the round `s` is outstanding after every earlier level, §31.2. -/
private lemma onPath_tested_left {l kt n : ℕ} [NeZero l] [NeZero kt] {Ωs : Fin (n + 1) → Type}
    [∀ k, MeasurableSpace (Ωs k)] (Q : AsmPath l kt n Ωs) (K : StageConst) (H : HostPar)
    {s m : ℕ} {S : Finset (TileIndex kt kt)} {ω : GridSpace (Site l) n Ωs} (hs : s ≤ lastLevel)
    (h : m < s) (hT : Q.Tested K H s S ω) : S ⊆ Q.left K H ω (m + 1) := by
  intro x hx
  have h1 : x ∈ Q.out K H ω (s - 1) := ((partsIn_partition _ _).1 x).2 ⟨S, hT.1, hx⟩
  have h2 : m + 1 ≤ lastLevel := by omega
  unfold AsmPath.left
  rw [ite_eq_left h2, Nat.add_sub_cancel]
  exact onPath_out_anti Q K H ω (by omega : m ≤ s - 1) h1

/-- The selected and the nominal sites of a component that is tested at the round `s` lie near the
tiles that are outstanding after every earlier level `m`, §38.1 [sub:growth-1]. -/
theorem labSites_near (κ : ℝ) : ∃ u₀ : ℝ, 1 ≤ u₀ ∧ ∀ (H : HostPar) (K : StageConst) (l kt n : ℕ)
    [NeZero l] [NeZero kt] (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
    (Q : AsmPath l kt n Ωs) (A₀ a ε N0 AF D : ℝ) (𝒞 : SiteFam), u₀ ≤ H.u →
    Q.Ok K H A₀ κ 𝒞 a ε N0 AF D → ∀ (s m : ℕ) (S : Finset (TileIndex kt kt))
      (ω : GridSpace (Site l) n Ωs), numOrd < s → s ≤ lastLevel → 1 ≤ m → m < s →
      Q.Tested K H s S ω → Q.Good H κ 𝒞 S ω → ∀ x ∈ Q.labSites S ω,
        x ∈ nearTiles (tileReg Q.Fa (Q.left K H ω (m + 1))) (1 / 8) (Q.t H (m + 1))
          (-(2 * Real.log H.h)) := by
  classical
  obtain ⟨u₀, hu₀, hrow⟩ := onPath_lab_row κ
  refine ⟨u₀, hu₀, ?_⟩
  intro H K l kt n _ _ Ωs _ Q A₀ a ε N0 AF D 𝒞 hu hQ s m S ω _ hs h1 h2 hT hG x hx
  have hu1 : 1 ≤ H.u := hu₀.trans hu
  have hsub := onPath_tested_left Q K H hs h2 hT
  have htime := hrow H.u hu _ (onPath_time_scale hQ hu1 h1 (by omega))
  have hh : 0 < H.h := Real.exp_pos _
  -- every label is within `u² + 2u^κ + 4` scaled units of a tile of `S`
  obtain ⟨j, hj⟩ := hx
  obtain ⟨b, hb, z, hz, hd⟩ := hG.mem j
  have hxz : H.h * AndersonEdge.torusDist x z ≤ H.u ^ 2 + 2 * H.u ^ κ + 4 := by
    rcases hj with rfl | rfl
    · have hn := hG.near j
      rw [onPath_dist_comm] at hn
      have hL : Real.exp (-listCost H.u) ≤ 1 := by
        refine Real.exp_le_one_iff.2 (neg_nonpos.2 ?_)
        unfold listCost
        exact Real.rpow_nonneg (zero_le_one.trans hu1) _
      have ht := mul_le_mul_of_nonneg_left
        (onPath_dist_triangle (Q.Y.nom S j) (Q.Y.site S ω j) z) hh.le
      rw [mul_add] at ht
      linarith
    · linarith
  have hexp : Real.exp (-(2 * Real.log H.h) / 2) = H.h⁻¹ := by
    rw [show -(2 * Real.log H.h) / 2 = -Real.log H.h by ring, Real.exp_neg, Real.exp_log hh]
  unfold nearTiles
  refine Finset.mem_filter.2 ⟨Finset.mem_univ _, z, Finset.mem_biUnion.2 ⟨b, hsub hb, hz⟩, ?_⟩
  rw [hexp, ← div_eq_mul_inv, le_div_iff₀ hh, mul_comm]
  exact (hxz.trans htime).trans_eq (by ring)

/-- The two conditions of `ReturnAt` in the states before and after the change. -/
private lemma onPath_returnAt_iff {l kt n : ℕ} [NeZero l] [NeZero kt] {Ωs : Fin (n + 1) → Type}
    [∀ k, MeasurableSpace (Ωs k)] (Q : AsmPath l kt n Ωs) (K : StageConst) (H : HostPar) (m : ℕ)
    (S : Finset (TileIndex kt kt)) (ω : GridSpace (Site l) n Ωs) :
    Q.ReturnAt K H m S ω ↔
      RetStep (Q.endSt K H m ω) (Q.newSt K H m ω) (Q.Y.wt S ω) (Q.Y.site S ω)
          (Real.exp (-(Real.exp (Q.t H (m + 1)) / 24))) ∧
        ∀ y ∈ Q.labSites S ω, ∀ z ∈ Q.labSites S ω,
          |Real.log ((Q.newSt K H m ω).y y) - Real.log ((Q.endSt K H m ω).y y)| ≤ 1 ∧
            ‖(Q.newSt K H m ω).G y z - (Q.endSt K H m ω).G y z‖ ≤ 1 := by
  unfold AsmPath.ReturnAt AsmPath.endSt AsmPath.newSt
  exact Iff.rfl

/-- The remote bounds near the surviving tiles give the return seen from a tested component, §38.3
[sub:growth-3]. The weights and the number of the sites enter by powers of `u` and by `e^{H₀}`. -/
theorem return_of_near {A₀ κ a : ℝ} {𝒞 : SiteFam} (M : ℝ) : ∃ u₀ : ℝ, 1 ≤ u₀ ∧ ∀ (H : HostPar)
    (K : StageConst) (l kt n : ℕ) [NeZero l] [NeZero kt] (Ωs : Fin (n + 1) → Type)
    [∀ k, MeasurableSpace (Ωs k)] (Q : AsmPath l kt n Ωs) (ε N0 AF D : ℝ), u₀ ≤ H.u →
    Q.Ok K H A₀ κ 𝒞 a ε N0 AF D → ∀ (s m : ℕ) (S : Finset (TileIndex kt kt))
      (ω : GridSpace (Site l) n Ωs), numOrd < s → s ≤ lastLevel → 1 ≤ m → m < s →
      Q.Tested K H s S ω → Q.Good H κ 𝒞 S ω →
      nodePt Q.g H.u Q.n₀ (Q.nd (m + 1)) ω ∈ rootDomain' (Q.op K H m ω) (4 - H.d) (1 / H.u) →
      nodePt Q.g H.u Q.n₀ (Q.nd (m + 1)) ω ∈
        rootDomain' (Q.op K H (m + 1) ω) (4 - H.d) (1 / H.u) →
      (∀ x, Real.exp (-(M * Q.t H (m + 1))) ≤ (Q.endSt K H m ω).y x) →
      Q.NearAt K H m ω → Q.ReturnAt K H m S ω := by
  obtain ⟨u₀, hu₀, hnear⟩ := labSites_near κ
  obtain ⟨t₀, ht₀, hsc⟩ := onPath_double |M|
  refine ⟨max u₀ (Real.exp t₀), hu₀.trans (le_max_left _ _), ?_⟩
  intro H K l kt n _ _ Ωs _ Q ε N0 AF D hu hQ s m S ω hs hs' h1 h2 hT hG hr hr' hy hN
  obtain ⟨hu1, hu2⟩ := max_le_iff.1 hu
  have hu0 : 0 < H.u := (Real.exp_pos _).trans_le hu2
  have hu' : 1 ≤ H.u := hu₀.trans hu1
  have hlog : t₀ ≤ Real.log H.u := (Real.le_log_iff_exp_le hu0).2 hu2
  have ht60 := onPath_time_log (m := m) hQ (by omega)
  have htt : t₀ ≤ Q.t H (m + 1) := by linarith
  obtain ⟨g1, g2⟩ := hsc _ htt
  have ht0 : 0 ≤ Q.t H (m + 1) := by linarith
  have hlab := hnear H K l kt n Ωs Q A₀ a ε N0 AF D 𝒞 hu1 hQ s m S ω hs hs' h1 h2 hT hG
  have hye : ∀ x, 0 < (Q.endSt K H m ω).y x := onPath_node_y hr
  have hyn : ∀ x, 0 < (Q.newSt K H m ω).y x := onPath_node_y hr'
  have hpos : 0 < (Q.endSt K H m ω).m ∧ 0 < (Q.endSt K H m ω).β :=
    onPath_node_pos Q.g hu0 _ _ _ _ ω
  have hpos' : 0 < (Q.newSt K H m ω).m ∧ 0 < (Q.newSt K H m ω).β :=
    onPath_node_pos Q.g hu0 _ _ _ _ ω
  have hw : ∀ j, 0 ≤ Q.Y.wt S ω j := fun j =>
    (mul_nonneg zero_le_two (abs_nonneg _)).trans (hG.dom j).le
  -- the changes of `Z` and of the fourth norms
  have hstep := retStep_of_remote (d := Q.endSt K H m ω) (d' := Q.newSt K H m ω) hw
    (x := Q.Y.site S ω) (fun j => hlab _ ⟨j, Or.inr rfl⟩) (Real.exp_pos _).le (Real.exp_pos _).le
    ⟨hpos.2, hpos'.2⟩ (fun x => ⟨hye x, hyn x⟩) ⟨hpos.1, hpos'.1⟩ hN.column
    fun v hv => (hN.output v hv).2
  have hle : 2 * Real.exp (-(Real.exp (Q.t H (m + 1)) / 10)) * (∑ j, Q.Y.wt S ω j) +
      2 * Real.exp (-(Real.exp (Q.t H (m + 1)) / 20)) ^ 2 ≤
        Real.exp (-(Real.exp (Q.t H (m + 1)) / 24)) := by
    have h3 : ∑ j, Q.Y.wt S ω j ≤ Real.exp (2 * Q.t H (m + 1)) := by
      refine hG.sum.trans ?_
      rw [Real.rpow_def_of_pos hu0]
      exact Real.exp_le_exp.2 (by linarith)
    have h4 := mul_le_mul_of_nonneg_left h3
      (show 0 ≤ 2 * Real.exp (-(Real.exp (Q.t H (m + 1)) / 10)) by positivity)
    linarith
  refine (onPath_returnAt_iff Q K H m S ω).2
    ⟨onPath_retStep_mono hstep hle, fun x hx z hz => ?_⟩
  -- the changes of `log y` and of the entries at the labels
  refine site_jump (b := |M| * Q.t H (m + 1))
    (ε := Real.exp (-(Real.exp (Q.t H (m + 1)) / 10))) hyn g1
    (mul_nonneg (abs_nonneg _) ht0) (Real.exp_pos _).le ?_ ?_ ?_
  · refine le_trans (Real.exp_le_exp.2 (neg_le_neg ?_)) (hy x)
    exact mul_le_mul_of_nonneg_right (le_abs_self _) ht0
  · refine (hN.field x (hlab x hx)).trans (Real.exp_le_exp.2 ?_)
    linarith [Real.exp_pos (Q.t H (m + 1))]
  · exact onPath_entry (Real.exp_pos _).le hN.column x (hlab z hz)

/-! ### The union over the earlier levels -/

/-- The rule of the lists with no list and no test is admissible. -/
private lemma onPath_no_rule : (⟨1, fun _ _ => ∅, fun _ _ _ _ => ∅⟩ : ListRule).Ok := by
  refine ⟨le_rfl, 1, fun H l _ _ => ⟨fun s hs => absurd hs (Set.notMem_empty _),
    fun s hs => absurd hs (Set.notMem_empty _), fun ρ _ x₀ k => ?_, fun τ _ _ c => ?_⟩⟩
  · have e : {s ∈ (∅ : Set (ListIx l)) | s.1 = k ∧ s.Near H.h (H.u ^ ρ) x₀} = ∅ :=
      Set.eq_empty_of_forall_notMem fun s hs => hs.1
    dsimp only
    rw [e]
    exact ⟨Set.finite_empty, by simp [Real.exp_nonneg]⟩
  · exact ⟨MeasurableSet.empty, by simp, fun _ _ _ => Iff.rfl⟩

/-- The exponent `θa_m` of the tests is at most one for `θ ≤ 1`. -/
private lemma onPath_retT_le {θ u : ℝ} (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1) (hu : 1 ≤ u) (m : ℕ) :
    retT θ u m ≤ 1 := by
  have h1 : levelSlope u m ≤ 1 := by
    unfold levelSlope
    split_ifs
    · exact le_rfl
    · unfold lateSlope
      have h2 : 1 ≤ scaleD u := by
        unfold scaleD
        exact Real.one_le_rpow hu (by norm_num)
      exact Real.rpow_le_one_of_one_le_of_nonpos h2 (neg_nonpos.2 (by positivity))
  unfold retT
  exact (mul_le_mul_of_nonneg_left h1 hθ).trans (by linarith)

/-- The number of the levels times `3e^{−(A₀+8)T}` is at most `e^{−(A₀+6)T}` for `T ≥ 10`. -/
private lemma onPath_union {A₀ T : ℝ} (hT : 10 ≤ T) :
    (lastLevel : ℝ) * (3 * Real.exp (-((A₀ + 8) * T))) ≤ Real.exp (-((A₀ + 6) * T)) := by
  have h1 : (lastLevel : ℝ) * 3 ≤ 31 * 10 ^ 7 := by
    have : lastLevel ≤ 100000600 := by
      unfold lastLevel numOrd numLate
      norm_num
    have : (lastLevel : ℝ) ≤ 100000600 := by exact_mod_cast this
    linarith
  have h2 : (31 * 10 ^ 7 : ℝ) ≤ Real.exp 20 := by
    have h3 : (2.7182818283 : ℝ) ≤ Real.exp 1 := Real.exp_one_gt_d9.le
    have h4 : Real.exp 20 = Real.exp 1 ^ 20 := by
      rw [← Real.exp_natCast_mul]
      norm_num
    rw [h4]
    exact (by norm_num : (31 * 10 ^ 7 : ℝ) ≤ 2.7182818283 ^ 20).trans
      (pow_le_pow_left₀ (by norm_num) h3 20)
  have h5 : Real.exp 20 ≤ Real.exp (2 * T) := Real.exp_le_exp.2 (by linarith)
  have e : Real.exp (-((A₀ + 6) * T)) = Real.exp (2 * T) * Real.exp (-((A₀ + 8) * T)) := by
    rw [← Real.exp_add]
    ring_nf
  have h6 := mul_le_mul_of_nonneg_right ((h1.trans h2).trans h5)
    (Real.exp_pos (-((A₀ + 8) * T))).le
  rw [e]
  linarith

/-- **The returns away from a tested component on the path**, §§38.3 [sub:growth-3], 42
[sec:restoration] and 43.4 [sub:joint-4]: the parts that are returned before the round `s` lie at a
distance above `e^{10τ}` from every component that is tested at `s`, so that they change `Z`, the
fourth norms on its sites, `log y` and the entries by little, except with probability
`e^{−(A₀+6)T}` inside the event of the selected sites. -/
theorem returns_on_path : ∀ A₀ J : ℝ, LegsFrame A₀ J fun a κ 𝒞 w D up R CG y =>
    AfterLegs A₀ J κ 𝒞 w a D up R CG y (@fun _ K H b _ _ _ _ _ _ _ _ Q =>
      ∀ St, Q.Centers K H A₀ κ 𝒞 St → ∀ 𝒩, Q.NatEvents H A₀ 𝒩 → ∀ s, numOrd < s → s ≤ lastLevel →
        gridMeasure Q.P (Q.Reach K H s ∩ St ∩ (⋂ r, 𝒩 r) ∩
          Q.Forest K H 𝒩 a b (forestRate A₀) ∩ {ω | ∃ S, Q.Tested K H s S ω ∧ Q.Good H κ 𝒞 S ω ∧
            ∃ m, 1 ≤ m ∧ m < s ∧ ¬ Q.ReturnAt K H m S ω}) ≤
          ENNReal.ofReal (Real.exp (-((A₀ + 6) * H.T)))) := by
  intro A₀ J hA hJ
  refine (columns_on_path A₀ J).imp (fun _ a κ 𝒞 w D up R CG y _ _ h => ?_) hA hJ
  -- the threshold of `u` that follows `c_*`
  have hT : AfterLegs A₀ J κ 𝒞 w a D up R CG y
      (@fun _ _ H _ _ _ _ _ _ _ _ _ _ => 10 ≤ H.T) := by
    refine afterLegs_of_path hJ _ onPath_no_rule fun θ _ 𝒲 _ _ b _ cs hcs _ =>
      ⟨10 / cs, fun x K H η l kt n _ _ Ωs _ Q ε N0 AF hu hH _ _ _ => ?_⟩
    rw [hH.time]
    rwa [div_le_iff₀ hcs, mul_comm] at hu
  -- the logarithm of the entries at the end of a leg is at most the time
  have hY : AfterLegs A₀ J κ 𝒞 w a D up R CG y (@fun _ K H _ _ l kt n _ _ Ωs _ Q =>
      ∀ m, 1 ≤ m → m ≤ lastLevel → K.bl H.u Q.τ m (Q.t H (m + 1)) ≤ Q.t H (m + 1)) := by
    refine AfterLegs.of_rows ⟨1, one_pos, fun θ hθ hθ1 => ⟨0, fun Cb hCb x hx b _ => ?_⟩⟩
    obtain ⟨Cl, hCl⟩ := ((Finset.range (lastLevel + 1)).image fun m => (x m).O.C).exists_le
    obtain ⟨Cd, hCd⟩ := ((Finset.range (lastLevel + 1)).image fun m => (x m).CD).exists_le
    obtain ⟨u₁, hu₁, h₁⟩ := start_row θ Cb (max 0 Cl) (max 0 Cd) 0 hθ hCb
      (le_max_left _ _) (le_max_left _ _)
    refine ⟨u₁, fun 𝒲 cV CL C4 H η cs l kt n _ _ Ωs _ Q ε N0 AF hu _ _ _ _ hQ m h1 h2 => ?_⟩
    have hmem : m ∈ Finset.range (lastLevel + 1) := Finset.mem_range.2 (by omega)
    have hx1 := hx.1.2.1 m (by omega)
    obtain ⟨k1, -⟩ := h₁ H.u Q.τ (stageOf w x CG θ Cb 𝒲 cV CL C4) m hu hQ.times.2.2.1 rfl rfl h1
      h2 hx1.out.entry.le ((hCl _ (Finset.mem_image_of_mem _ hmem)).trans (le_max_right _ _))
      hx1.pos.1.le ((hCd _ (Finset.mem_image_of_mem _ hmem)).trans (le_max_right _ _))
    rw [← hQ.times.2.2.2 m h1 h2] at k1
    have hu' : 1 ≤ H.u := hu₁.trans hu
    have ht0 : 0 ≤ Q.t H (m + 1) :=
      (Real.rpow_nonneg (zero_le_one.trans hu') _).trans (onPath_time_scale hQ hu' h1 h2)
    have hsl := mul_le_mul_of_nonneg_right (onPath_retT_le hθ.le hθ1 hu' m) ht0
    linarith
  obtain ⟨u₁, _, hret⟩ := return_of_near (A₀ := A₀) (κ := κ) (a := a) (𝒞 := 𝒞) 1
  refine ((h.and hT).and hY).imp fun x _ b _ => ⟨u₁, ?_⟩
  intro θ Cb 𝒲 cV CL C4 H η cs l kt n _ _ Ωs _ Q ε N0 AF hu _ _ _ _ hQ hall
  obtain ⟨⟨hcol, hT10⟩, hbl⟩ := hall
  intro St hSt 𝒩 h𝒩 s hs hs'
  obtain ⟨K, hK⟩ : ∃ K, K = stageOf w x CG θ Cb 𝒲 cV CL C4 := ⟨_, rfl⟩
  rw [← hK] at hcol hbl hSt hQ ⊢
  refine (measure_mono (t := ⋃ m ∈ Finset.Ico 1 s, Q.Reach K H m ∩ {ω | Q.LeftRec K H m ω ∧
    (numOrd < m → Q.LateRec K H m ω) ∧ ¬ Q.NearAt K H m ω} ∩ St ∩ (⋂ r, 𝒩 r) ∩
      Q.Forest K H 𝒩 a b (forestRate A₀)) ?_).trans ((measure_biUnion_finset_le _ _).trans ?_)
  · rintro ω ⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, S, hTS, hGS, m, h1, h2, h3⟩
    simp only [Set.mem_iUnion]
    refine ⟨m, Finset.mem_Ico.2 ⟨h1, h2⟩,
      ⟨⟨⟨fun j hj => a1 j (by omega), ?_⟩, a2⟩, a3⟩, a4⟩
    have hrec := a1 (m + 1) (by omega)
    have hL := hrec.left m rfl
    refine ⟨hL, hrec.late m rfl, fun hN => h3 ?_⟩
    refine hret H K l kt n Ωs Q ε N0 AF D hu hQ s m S ω hs hs' h1 h2 hTS hGS hL.state.root
      hrec.start.state.root (fun z => ?_) hN
    -- `y ≥ e^{−t}` before the change
    have hy : 0 < (Q.endSt K H m ω).y z := onPath_node_y hL.state.root z
    have h4 : Real.log (2 + (‖(Q.endSt K H m ω).G z z‖ + 1 / (Q.endSt K H m ω).y z)) ≤
        Q.t H (m + 1) := (hL.state.cap z z).trans (hbl m h1 (by omega))
    have h5 : (0 : ℝ) < 1 / (Q.endSt K H m ω).y z := one_div_pos.2 hy
    have h6 := norm_nonneg ((Q.endSt K H m ω).G z z)
    have h7 := (Real.log_le_iff_le_exp (by linarith)).1 h4
    rw [one_mul, Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) hy, ← one_div]
    linarith
  · refine (Finset.sum_le_sum fun m hm => hcol St hSt 𝒩 h𝒩 m (Finset.mem_Ico.1 hm).1
      (by have := (Finset.mem_Ico.1 hm).2; omega)).trans ?_
    have hcard : (Finset.Ico 1 s).card ≤ lastLevel := by
      rw [Nat.card_Ico]
      omega
    rw [Finset.sum_const, nsmul_eq_mul]
    refine (mul_le_mul_left (Nat.cast_le.2 hcard) _).trans ?_
    rw [show (3 : ENNReal) = ENNReal.ofReal 3 by simp, ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (onPath_union hT10)

end AndersonEdge
