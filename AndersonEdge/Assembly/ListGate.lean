module

public import AndersonEdge.Assembly.ListInsert
public import AndersonEdge.Assembly.Lower
public import AndersonEdge.Restoration.Near

/-!
# The gate of the lists

§43.2 [sub:joint-2]: (43.1) [eq:L43] through the return at a level, and through one node of the
schedule.
-/

@[expose] public section

open Matrix MeasureTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Spatial Anderson2D.Forest
open Anderson2D.Return Anderson2D.Stage AndersonEdge.Lower

noncomputable section

namespace AndersonEdge

variable {l kt n : ℕ} [NeZero l] [NeZero kt] {Ωs : Fin (n + 1) → Type}
  [∀ k, MeasurableSpace (Ωs k)]

omit [NeZero l] in
/-- The two definitions of the distance on the torus agree. -/
private theorem listGate_bridge (x y : Site l) :
    Anderson2D.torusDist x y = AndersonEdge.torusDist x y := by
  unfold Anderson2D.torusDist AndersonEdge.torusDist Anderson2D.cyclicDist AndersonEdge.cyclicDist
  rfl

omit [NeZero l] in
/-- The distance on the torus is symmetric. -/
private theorem listGate_symm (x y : Site l) :
    AndersonEdge.torusDist x y = AndersonEdge.torusDist y x := by
  unfold AndersonEdge.torusDist AndersonEdge.cyclicDist
  rw [min_comm (x.1 - y.1).val, min_comm (x.2 - y.2).val]

omit [NeZero l] [NeZero kt] [∀ k, MeasurableSpace (Ωs k)] in
/-- The sizes of §43.2 [sub:joint-2] at a time `t ≥ i` for `u` large: the range `u² + κ'u` of a
list is below `e^{8t}/8`, and the logarithms of the length and of the Gram bound are below
`e^t/20`. -/
private theorem listGate_sizes {κ' B : ℝ} (hκ : 0 ≤ κ') (hB : 0 ≤ B) :
    ∀ᶠ u : ℝ in Filter.atTop, 3 ≤ Real.log u ∧ ∀ t : ℝ, insertTime u ≤ t →
      u ^ 2 + κ' * u ≤ Real.exp (8 * t) / 8 ∧
      ∀ k : ℕ, 1 ≤ k → (k : ℝ) ≤ κ' * u * scaleD u ^ (-(4 / 100) : ℝ) → ∀ c : ℝ, 0 ≤ c → c ≤ B →
        4 ≤ 1 + Real.log u + √t + t / √u + t * k / u ∧
        Real.log k + c * (1 + Real.log u + √t + t / √u + t * k / u) + Real.log 24 ≤
          Real.exp t / 20 := by
  obtain ⟨A, hA⟩ : ∃ A, A = 5 + B * (5 + κ') := ⟨_, rfl⟩
  have hA0 : 0 ≤ A := by rw [hA]; positivity
  filter_upwards [listGram_growth hκ one_pos (40 * A + 8 * (1 + κ')),
    Real.tendsto_log_atTop.eventually_ge_atTop 3] with u g1 g2
  obtain ⟨-, g4, -, g5, g6, -, -, hu1⟩ := g1
  refine ⟨g2, fun t ht => ?_⟩
  have hu0 : 0 < u := by linarith
  have hκA : 0 ≤ B * (5 + κ') := by positivity
  have hlt : Real.log u ≤ t := by linarith
  have hAt : 40 * A ≤ t := by linarith
  have hκt : 8 * (1 + κ') ≤ t := by linarith
  have ht1 : 1 ≤ t := by linarith
  have ht0 : 0 ≤ t := by linarith
  have hut : u ≤ Real.exp t := by
    calc u = Real.exp (Real.log u) := (Real.exp_log hu0).symm
      _ ≤ Real.exp t := Real.exp_le_exp.2 hlt
  have hE0 := Real.exp_pos t
  refine ⟨?_, fun k hk1 hk c hc0 hcB => ?_⟩
  · have h1 : 8 * (1 + κ') ≤ Real.exp t := by linarith [Real.add_one_le_exp t]
    have h2 : u ^ 2 ≤ Real.exp t ^ 2 := pow_le_pow_left₀ hu0.le hut 2
    have h3 : 8 * (1 + κ') * u ^ 2 ≤ Real.exp t * Real.exp t ^ 2 :=
      mul_le_mul h1 h2 (sq_nonneg _) hE0.le
    have h4 : Real.exp t * Real.exp t ^ 2 ≤ Real.exp (8 * t) := by
      rw [← Real.exp_natCast_mul, ← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      push_cast
      linarith
    have h5 : κ' * u ≤ κ' * u ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) hκ
    linarith
  · have hku : (k : ℝ) ≤ u := by
      refine le_trans ?_ (g4.trans_eq (one_mul u))
      exact_mod_cast Nat.le_floor hk
    have hD : scaleD u ^ (-(4 / 100) : ℝ) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (Real.one_le_rpow hu1 (by norm_num)) (by norm_num)
    have hk' : (k : ℝ) ≤ κ' * u :=
      hk.trans (mul_le_of_le_one_right (mul_nonneg hκ hu0.le) hD)
    have hsu : 1 ≤ √u := Real.one_le_sqrt.2 hu1
    have e1 : √t ≤ t := by
      rw [Real.sqrt_le_left ht0]
      nlinarith
    have e2 : t / √u ≤ t := div_le_self ht0 hsu
    have e3 : t * k / u ≤ κ' * t := by
      rw [div_le_iff₀ hu0]
      have := mul_le_mul_of_nonneg_left hk' ht0
      linarith
    have p1 : 0 ≤ √t := Real.sqrt_nonneg t
    have p2 : 0 ≤ t / √u := div_nonneg ht0 (Real.sqrt_nonneg _)
    have p3 : 0 ≤ t * k / u := div_nonneg (mul_nonneg ht0 (Nat.cast_nonneg _)) hu0.le
    refine ⟨by linarith, ?_⟩
    have hF : 1 + Real.log u + √t + t / √u + t * k / u ≤ (5 + κ') * t := by linarith
    have h1 : c * (1 + Real.log u + √t + t / √u + t * k / u) ≤ B * ((5 + κ') * t) :=
      mul_le_mul hcB hF (by linarith) hB
    have h2 : Real.log k ≤ t :=
      (Real.log_le_log (by exact_mod_cast hk1) hku).trans hlt
    have h3 : Real.log 24 ≤ 4 := by
      rw [Real.log_le_iff_le_exp (by norm_num)]
      have h4 : Real.exp 4 = Real.exp 1 ^ 4 := by rw [← Real.exp_natCast_mul]; norm_num
      have h5 : (2.7 : ℝ) ^ 4 ≤ Real.exp 1 ^ 4 :=
        pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 4
      rw [h4]
      exact le_trans (by norm_num) h5
    have h6 := Real.quadratic_le_exp_of_nonneg ht0
    have h7 := mul_le_mul_of_nonneg_right hAt ht0
    have h8 : A * t = 5 * t + B * ((5 + κ') * t) := by rw [hA]; ring
    linarith

/-- The fourth moment of a sum of two vectors in the form of `NearAt`: the root of the fourth
moment of `v` is at most `3/2` of that of `w` and three times that of the difference. -/
private theorem listGate_fourth {ι : Type*} [Fintype ι] (v w : ι → ℂ) :
    √(∑ x, ‖v x‖ ^ 4) ≤ 3 / 2 * √(∑ x, ‖w x‖ ^ 4) + 3 * √(∑ x, ‖v x - w x‖ ^ 4) := by
  obtain ⟨P, hP⟩ : ∃ P, P = ∑ x, ‖w x‖ ^ 4 := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E, E = ∑ x, ‖v x - w x‖ ^ 4 := ⟨_, rfl⟩
  have hP0 : 0 ≤ P := hP ▸ Finset.sum_nonneg fun _ _ => by positivity
  have hE0 : 0 ≤ E := hE ▸ Finset.sum_nonneg fun _ _ => by positivity
  have hcs : ∑ x, ‖w x‖ ^ 2 * ‖v x - w x‖ ^ 2 ≤ √P * √E := by
    have h := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun x => ‖w x‖ ^ 2)
      fun x => ‖v x - w x‖ ^ 2
    simp only [← pow_mul] at h
    rwa [← hP, ← hE] at h
  rw [← hP, ← hE]
  refine (Real.sqrt_le_left (by positivity)).2 ?_
  have hpt : ∀ x, ‖v x‖ ^ 4 ≤ 9 / 4 * ‖w x‖ ^ 4 + 9 * (‖w x‖ ^ 2 * ‖v x - w x‖ ^ 2) +
      9 * ‖v x - w x‖ ^ 4 := by
    intro x
    have h1 : ‖v x‖ ≤ ‖w x‖ + ‖v x - w x‖ := by
      have h2 := norm_add_le (w x) (v x - w x)
      rwa [add_sub_cancel] at h2
    have h2 : ‖v x‖ ^ 2 ≤ 3 / 2 * ‖w x‖ ^ 2 + 3 * ‖v x - w x‖ ^ 2 := by
      have h3 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      nlinarith only [h3, sq_nonneg (‖w x‖ - 2 * ‖v x - w x‖)]
    have h4 := pow_le_pow_left₀ (sq_nonneg _) h2 2
    nlinarith only [h4]
  refine (Finset.sum_le_sum fun x _ => hpt x).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.mul_sum, ← hP, ← hE]
  nlinarith only [hcs, Real.sq_sqrt hP0, Real.sq_sqrt hE0]

/-- For positive masses the fourth moment of an output is that of the output divided by the fourth
root of the mass. -/
private theorem listGate_mass (d : RespData l) (hm : ∀ a, 0 < d.mass a) (v : Site l → ℂ) :
    Fq d v = ∑ x, ‖((Rmat d * d.G) *ᵥ v) x / (((d.mass x ^ (1 / 4 : ℝ) : ℝ)) : ℂ)‖ ^ 4 := by
  unfold Fq fourthC
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (hm a).le _), div_pow,
    ← Real.rpow_natCast (d.mass a ^ (1 / 4 : ℝ)), ← Real.rpow_mul (hm a).le,
    show (1 / 4 : ℝ) * ((4 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one]

/-- The two bounds of (43.1) [eq:L43] through a change of the output of one vector `v` by `ε`: if
`ε‖v‖²` is at most `1/24` of the squared output, then the squared output keeps `7/8` of its size,
and the ceiling of the fourth norm goes from `C/2` to `C`. -/
private theorem listGate_move {d₀ d₁ : RespData l} (hm₀ : ∀ a, 0 < d₀.mass a)
    (hm₁ : ∀ a, 0 < d₁.mass a) {v : Site l → ℂ} {ε N C : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hv : l2sq v ≤ N) (hN : ε * N ≤ 1 / 24 * Rq d₀ v) (hC : 1 ≤ C)
    (h2 : |l2sq ((Rmat d₁ * d₁.G) *ᵥ v) - l2sq ((Rmat d₀ * d₀.G) *ᵥ v)| ≤ ε * l2sq v)
    (h4 : (∑ x, ‖((Rmat d₁ * d₁.G) *ᵥ v) x / (((d₁.mass x ^ (1 / 4 : ℝ) : ℝ)) : ℂ) -
      ((Rmat d₀ * d₀.G) *ᵥ v) x / (((d₀.mass x ^ (1 / 4 : ℝ) : ℝ)) : ℂ)‖ ^ 4) ≤
        ε ^ 4 * l2sq v ^ 2)
    (h0 : √(Fq d₀ v) ≤ C / 2 * Rq d₀ v) :
    7 / 8 * Rq d₀ v ≤ Rq d₁ v ∧ √(Fq d₁ v) ≤ C * Rq d₁ v := by
  have hl0 : 0 ≤ l2sq v := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hR0 : 0 ≤ Rq d₀ v := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hεv : ε * l2sq v ≤ 1 / 24 * Rq d₀ v := (mul_le_mul_of_nonneg_left hv hε).trans hN
  have hR : 7 / 8 * Rq d₀ v ≤ Rq d₁ v := by
    have h5 := (abs_le.1 h2).1
    rw [← Rq, ← Rq] at h5
    linarith
  refine ⟨hR, ?_⟩
  have h6 := listGate_fourth
    (fun x => ((Rmat d₁ * d₁.G) *ᵥ v) x / (((d₁.mass x ^ (1 / 4 : ℝ) : ℝ)) : ℂ))
    fun x => ((Rmat d₀ * d₀.G) *ᵥ v) x / (((d₀.mass x ^ (1 / 4 : ℝ) : ℝ)) : ℂ)
  rw [← listGate_mass d₁ hm₁, ← listGate_mass d₀ hm₀] at h6
  have h7 : √(∑ x, ‖((Rmat d₁ * d₁.G) *ᵥ v) x / (((d₁.mass x ^ (1 / 4 : ℝ) : ℝ)) : ℂ) -
      ((Rmat d₀ * d₀.G) *ᵥ v) x / (((d₀.mass x ^ (1 / 4 : ℝ) : ℝ)) : ℂ)‖ ^ 4) ≤
        1 / 24 * Rq d₀ v := by
    refine (Real.sqrt_le_left (by positivity)).2 (h4.trans ?_)
    have h8 : ε ^ 2 * l2sq v ≤ 1 / 24 * Rq d₀ v := by
      refine le_trans ?_ hεv
      refine mul_le_mul_of_nonneg_right ?_ hl0
      nlinarith
    calc ε ^ 4 * l2sq v ^ 2 = (ε ^ 2 * l2sq v) ^ 2 := by ring
      _ ≤ (1 / 24 * Rq d₀ v) ^ 2 := pow_le_pow_left₀ (by positivity) h8 2
  have h9 := mul_le_mul_of_nonneg_left hR (zero_le_one.trans hC)
  have h10 := mul_le_mul_of_nonneg_right hC hR0
  linarith

omit [NeZero kt] [∀ k, MeasurableSpace (Ωs k)] in
/-- The squared norm of a combination of the kept part of a list of length `k` is at most `k|f|²`,
because `‖v‖₂ ≤ ‖v‖₁`. -/
private theorem listGate_l2 {k r : ℕ} {S₀ : Matrix (Site l) (Fin k) ℝ}
    {V₀ : Matrix (Fin k) (Fin r) ℝ} (h : ListFrame S₀ V₀) (f : Fin r → ℝ) :
    l2sq (colVec (S₀ * V₀) f) ≤ k * ∑ j, f j ^ 2 := by
  have h1 := pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => abs_nonneg _) (listFrame_l1 h f) 2
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _),
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at h1
  refine le_trans ?_ h1
  have h2 : l2sq (colVec (S₀ * V₀) f) = ∑ x, |((S₀ * V₀) *ᵥ f) x| ^ 2 := by
    unfold l2sq colVec
    exact Finset.sum_congr rfl fun x _ => by rw [Complex.norm_real, Real.norm_eq_abs]
  rw [h2]
  exact Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => abs_nonneg _

omit [NeZero kt] [∀ k, MeasurableSpace (Ωs k)] in
/-- A list with a site within the scaled distance `ρ` of `z` lies within `ρ + κ'u` of `z`, for
`κ'u ≥ 1`: the disks have the radius `1/8` and the centers the diameter `κ'u` at the mesh
`5h/4`. -/
private theorem listGate_range {h u c C ρ : ℝ} (hh : 0 < h) (hCu : 1 ≤ C * u) (s : ListIx l)
    (hS : PrimaryList (5 / 4 * h) u c C s.2) {z x : Site l} (hs : s.Near h ρ z) {j : Fin s.1}
    (hx : s.2 x j ≠ 0) : h * torusDist x z ≤ ρ + C * u := by
  obtain ⟨-, -, y, h1, h2⟩ := hS
  simp only [listGate_bridge] at h1 h2
  obtain ⟨x', j', hx', h3⟩ := hs
  have a1 := h1 x j hx
  have a2 := h1 x' j' hx'
  have a3 := (h2 j j').2
  have b1 : (torusDist x z : ℝ) ≤ torusDist x (y j) + (torusDist (y j) (y j') +
      (torusDist x' (y j') + torusDist x' z)) := by
    have t1 := torusDist_tri x (y j) z
    have t2 := torusDist_tri (y j) (y j') z
    have t3 := torusDist_tri (y j') x' z
    rw [listGate_symm (y j') x'] at t3
    exact_mod_cast t1.trans (Nat.add_le_add_left (t2.trans (Nat.add_le_add_left t3 _)) _)
  have b2 := mul_le_mul_of_nonneg_left b1 hh.le
  linarith

/-- The outstanding set does not grow at a level. -/
private theorem listGate_left (Q : AsmPath l kt n Ωs) (K : StageConst) (H : HostPar) {m : ℕ}
    (h1 : 1 ≤ m) (h2 : m ≤ lastLevel) (ω : GridSpace (Site l) n Ωs) :
    Q.left K H ω (m + 1) ⊆ Q.left K H ω m := by
  classical
  obtain ⟨r, rfl⟩ : ∃ r, m = r + 1 := ⟨m - 1, by omega⟩
  unfold AsmPath.left
  by_cases h : r + 1 + 1 ≤ lastLevel
  · rw [ite_eq_left h, ite_eq_left h2, Nat.add_sub_cancel, Nat.add_sub_cancel, AsmPath.out]
    exact Finset.filter_subset _ _
  · rw [ite_eq_right h]
    exact Finset.empty_subset _

/-- **The lists after a return**, §43.2 [sub:joint-2]: a list that is protected at the next stage
lies within the scaled distance `u² + κ'u` of a tile that stays, so the bounds of (43.1) [eq:L43]
at the left limit and the bounds of `NearAt` give those of the next stage: `e^{−e^t/20}`
is smaller than the square of the Gram bound, whose logarithm is `O(t + log u)`. -/
theorem lists_of_columns {A₀ J κ a D CG : ℝ} {𝒞 : SiteFam} {w : WarmConst} {up : ℕ → ℕ}
    {R : LegRule} {y : ℕ → LegCore} (hA : 10 ≤ A₀) (hJ : 1 ≤ J) (ha : 0 < a) (hκ : 0 < κ)
    (hy : CoresOk up R J D y) :
    AfterLegs A₀ J κ 𝒞 w a D up R CG y fun _ K H _ _ _ _ _ _ _ _ _ Q => ∀ m, 1 ≤ m →
      m ≤ lastLevel → ∀ ω, Q.LeftRec K H m ω → Q.StartRec K H (m + 1) ω → Q.NearAt K H m ω →
        Q.ListRec K H (m + 1) ω := by
  have hrule : (⟨1, fun _ _ => ∅, fun _ _ _ _ => ∅⟩ : ListRule).Ok :=
    ⟨le_rfl, 0, fun H l _ _ => ⟨fun s hs => hs.elim, fun s hs => hs.elim, fun ρ _ x₀ k => by
      simp [Real.exp_nonneg], fun τ _ _ c => ⟨MeasurableSet.empty, by simp, fun X X' _ => Iff.rfl⟩⟩⟩
  refine ⟨1, one_pos, fun θ _ _ => ⟨0, fun Cb _ => ⟨1, one_pos, fun x _ =>
    ⟨_, hrule, fun 𝒲 h𝒲 _ cV _ => ⟨1, 1, fun _ => 1, fun CL C4 hCL _ hg =>
      ⟨1, one_pos, fun b _ _ => ⟨1, one_pos, fun ε _ _ => ⟨1, one_pos, fun cs _ _ =>
        ⟨0, fun AF _ => ⟨0, fun N0 _ η _ => ?_⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  obtain ⟨uW, hWat⟩ := h𝒲.2
  have hCL0 : 0 ≤ CL := zero_le_one.trans hCL
  obtain ⟨u₁, hu₁⟩ := Filter.eventually_atTop.1 ((listGate_sizes (κ' := 𝒲.κ)
    (B := CL * (lastLevel + 3 / 2)) (zero_le_one.trans h𝒲.1) (by positivity)).and
      (listGram_times one_pos le_rfl))
  refine ⟨1, max 1 (max u₁ uW), one_pos,
    fun H l kt n _ _ Ωs _ Q hu hH hQ m hm1 hm2 ω hleft hstart hnear => ?_⟩
  simp only [max_le_iff] at hu
  obtain ⟨g₀, g₁, g₂⟩ := hu
  obtain ⟨K, hK⟩ : ∃ K, K = stageOf w x CG θ Cb 𝒲 cV CL C4 := ⟨_, rfl⟩
  rw [← hK] at hQ hleft hstart hnear ⊢
  have hKrule : K.rule = 𝒲 := by rw [hK]; rfl
  have hKCL : K.CL = CL := by rw [hK]; rfl
  have hKC4 : K.C4 = C4 := by rw [hK]; rfl
  have h41 : 1 ≤ C4 (m + 1) := hg m
  have hWa : K.rule.At H l := by rw [hKrule]; exact hWat H l g₂
  obtain ⟨⟨hlog3, hsizes⟩, htimes⟩ := hu₁ H.u g₁
  have hu0 : 0 < H.u := by linarith only [g₀]
  have hh0 : 0 < H.h := by unfold HostPar.h; exact Real.exp_pos _
  obtain ⟨q1, ⟨q2, q3⟩, q4, q5⟩ := hQ.times
  obtain ⟨t, ht⟩ : ∃ t, t = Q.t H (m + 1) := ⟨_, rfl⟩
  have ht' : physTime Q.g H.h (Q.nd (m + 1)) = t := by rw [ht]; unfold AsmPath.t; rfl
  have hit : insertTime H.u ≤ t := by
    rw [ht]; exact (htimes (Q.t H) Q.τ q1 q2 q3 q4 q5 m hm2).1
  obtain ⟨hrange, hrow⟩ := hsizes t hit
  unfold AsmPath.ListRec AsmPath.ListAt
  dsimp only
  intro s hs f
  -- a list protected after the change was protected before it
  obtain ⟨hs1, a', ha', z, hz, hsz⟩ := hs
  have hs0 : Q.Prot K H m ω s := ⟨hs1, a', listGate_left Q K H hm1 hm2 ω ha', z, hz, hsz⟩
  have hcols := hWa.cols s hs1
  have hfr : ListFrame s.2 (Q.V s ω) := list_frame hcols (hQ.frames.2.1 ω s hs1)
  have hlen := hWa.len s hs1
  obtain ⟨st0, hst0⟩ : ∃ st0, st0 = Q.endSt K H m ω := ⟨_, rfl⟩
  obtain ⟨st1, hst1⟩ : ∃ st1, st1 = Q.newSt K H m ω := ⟨_, rfl⟩
  have hst0' : nodeSt Q.g H.u (4 - H.d) Q.n₀ (Q.op K H m ω) (Q.nd (m + 1)) ω = st0 := by
    rw [hst0, AsmPath.endSt]
  have hst1' : nodeSt Q.g H.u (4 - H.d) Q.n₀ (Q.op K H (m + 1) ω) (Q.nd (m + 1)) ω = st1 := by
    rw [hst1, AsmPath.newSt]
  obtain ⟨X, hX⟩ : ∃ X, X = s.2 * Q.V s ω := ⟨_, rfl⟩
  obtain ⟨F, hF⟩ : ∃ F, F = 1 + Real.log H.u + √t + t / √H.u + t * s.1 / H.u := ⟨_, rfl⟩
  have hl := hleft.lists s hs0 f
  rw [hst0', ht', ← hX, ← hF, hKCL, hKC4] at hl
  rw [hst1', ht', ← hX, ← hF, hKCL, hKC4]
  obtain ⟨hl1, hl2⟩ := hl
  have hmN : (m : ℝ) ≤ lastLevel := by exact_mod_cast hm2
  obtain ⟨hF4, hbig⟩ := hrow s.1 hlen.1 (hKrule ▸ hlen.2) (CL * (m + 3 / 2)) (by positivity)
    (mul_le_mul_of_nonneg_left (by linarith only [hmN]) hCL0)
  rw [← hF] at hF4 hbig
  -- the Ward identity at both states
  have hγ : 0 < 1 / H.u := one_div_pos.2 hu0
  have hsym0 := (Q.op_real K H hQ m ω).1
  have hsym1 := (Q.op_real K H hQ (m + 1) ω).1
  have e0 : st0 = stateData' (Q.op K H m ω) (4 - H.d) (1 / H.u)
      ((nodePt Q.g H.u Q.n₀ (Q.nd (m + 1)) ω).1, gridTime Q.g (Q.nd (m + 1))) := by
    rw [← hst0', nodeSt, nodePt]
  have e1 : st1 = stateData' (Q.op K H (m + 1) ω) (4 - H.d) (1 / H.u)
      ((nodePt Q.g H.u Q.n₀ (Q.nd (m + 1)) ω).1, gridTime Q.g (Q.nd (m + 1))) := by
    rw [← hst1', nodeSt, nodePt]
  have hroot0 : ((nodePt Q.g H.u Q.n₀ (Q.nd (m + 1)) ω).1, gridTime Q.g (Q.nd (m + 1))) ∈
      rootDomain' (Q.op K H m ω) (4 - H.d) (1 / H.u) := hleft.state.root
  have hroot1 : ((nodePt Q.g H.u Q.n₀ (Q.nd (m + 1)) ω).1, gridTime Q.g (Q.nd (m + 1))) ∈
      rootDomain' (Q.op K H (m + 1) ω) (4 - H.d) (1 / H.u) := hstart.state.root
  have hm0 : ∀ a, 0 < st0.mass a := by rw [e0]; exact sourcesSteps_mass_pos hsym0 hγ hroot0
  have hm1' : ∀ a, 0 < st1.mass a := by rw [e1]; exact sourcesSteps_mass_pos hsym1 hγ hroot1
  have hW0 : f ⬝ᵥ (srcGram st0 X *ᵥ f) = Rq st0 (colVec X f) := by
    rw [e0]; exact listGram_ward hsym0 hγ hroot0 X f
  have hW1 : f ⬝ᵥ (srcGram st1 X *ᵥ f) = Rq st1 (colVec X f) := by
    rw [e1]; exact listGram_ward hsym1 hγ hroot1 X f
  rw [hW0] at hl1
  rw [hW1]
  -- the list lies in the range of `NearAt`
  have hout := hnear.output (colVec X f) fun y hy => by
    by_contra hne
    have h1 : ∃ j, s.2 y j ≠ 0 := by
      by_contra hall
      push Not at hall
      refine hne ?_
      have h2 : (X *ᵥ f) y = 0 := by
        rw [hX, ← mulVec_mulVec, mulVec, dotProduct]
        exact Finset.sum_eq_zero fun j _ => by rw [hall j, zero_mul]
      unfold colVec
      rw [h2, Complex.ofReal_zero]
    obtain ⟨j, hj⟩ := h1
    have hκu : 1 ≤ K.rule.κ * H.u := by
      rw [hKrule]
      exact one_le_mul_of_one_le_of_one_le h𝒲.1 g₀
    have h3 := listGate_range hh0 hκu s hcols hsz hj
    refine hy ?_
    unfold nearTiles
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, z, Finset.mem_biUnion.2 ⟨a', ha', hz⟩, ?_⟩
    have h4 : Real.exp (-(2 * Real.log H.h) / 2) = H.h⁻¹ := by
      rw [show -(2 * Real.log H.h) / 2 = -Real.log H.h by ring, Real.exp_neg, Real.exp_log hh0]
    rw [h4, ← div_eq_mul_inv, le_div_iff₀ hh0, ← ht, mul_comm]
    rw [hKrule, Real.rpow_two] at h3
    exact h3.trans (hrange.trans_eq (by ring))
  rw [← hst0, ← hst1, ← ht] at hout
  obtain ⟨ho1, ho2⟩ := hout
  -- the error against the lower bound of the Gram matrix
  have hk0 : (0 : ℝ) < s.1 := by exact_mod_cast hlen.1
  have hsum : 0 ≤ ∑ j, f j ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hR0 : 0 ≤ Rq st0 (colVec X f) := (mul_nonneg (Real.exp_pos _).le hsum).trans hl1
  have hsmall : Real.exp (-(Real.exp t / 20)) * (s.1 * ∑ j, f j ^ 2) ≤
      1 / 24 * Rq st0 (colVec X f) := by
    have h1 : ∑ j, f j ^ 2 ≤ Real.exp (CL * (m + 3 / 2) * F) * Rq st0 (colVec X f) := by
      have h2 := mul_le_mul_of_nonneg_left hl1 (Real.exp_pos (CL * (m + 3 / 2) * F)).le
      rwa [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at h2
    have h3 : Real.exp (-(Real.exp t / 20)) * s.1 * Real.exp (CL * (m + 3 / 2) * F) ≤ 1 / 24 := by
      have e : Real.exp (-(Real.exp t / 20)) * s.1 * Real.exp (CL * (m + 3 / 2) * F) =
          Real.exp (-(Real.exp t / 20) + Real.log s.1 + CL * (m + 3 / 2) * F) := by
        rw [Real.exp_add, Real.exp_add, Real.exp_log hk0]
      have h24 : (1 / 24 : ℝ) = Real.exp (-Real.log 24) := by
        rw [Real.exp_neg, Real.exp_log (by norm_num), one_div]
      rw [e, h24]
      refine Real.exp_le_exp.2 ?_
      linarith only [hbig]
    calc Real.exp (-(Real.exp t / 20)) * (s.1 * ∑ j, f j ^ 2) =
          Real.exp (-(Real.exp t / 20)) * s.1 * ∑ j, f j ^ 2 := by ring
      _ ≤ Real.exp (-(Real.exp t / 20)) * s.1 *
          (Real.exp (CL * (m + 3 / 2) * F) * Rq st0 (colVec X f)) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = Real.exp (-(Real.exp t / 20)) * s.1 * Real.exp (CL * (m + 3 / 2) * F) *
          Rq st0 (colVec X f) := by ring
      _ ≤ 1 / 24 * Rq st0 (colVec X f) := mul_le_mul_of_nonneg_right h3 hR0
  have hε1 : Real.exp (-(Real.exp t / 20)) ≤ 1 :=
    Real.exp_le_one_iff.2 (by linarith only [Real.exp_pos t])
  obtain ⟨r1, r2⟩ := listGate_move hm0 hm1' (Real.exp_pos _).le hε1
    (by rw [hX]; exact listGate_l2 hfr f) hsmall h41 ho1 ho2 hl2
  refine ⟨le_trans ?_ r1, r2⟩
  have e : Real.exp (-(CL * (((m + 1 : ℕ) : ℝ) + 1) * F)) =
      Real.exp (-(CL * F / 2)) * Real.exp (-(CL * (m + 3 / 2) * F)) := by
    rw [← Real.exp_add]
    refine congrArg Real.exp ?_
    push_cast
    ring
  have h2 : Real.exp (-(CL * F / 2)) ≤ 7 / 8 := by
    have h3 : 2 ≤ CL * F / 2 := by
      have h4 := mul_le_mul hCL hF4 (by norm_num) hCL0
      linarith only [h4]
    have h5 : Real.exp (-(CL * F / 2)) ≤ Real.exp (-2) := Real.exp_le_exp.2 (neg_le_neg h3)
    have h6 : Real.exp (-2) ≤ 7 / 8 := by
      rw [Real.exp_neg]
      have h7 := Real.add_one_le_exp (2 : ℝ)
      exact (inv_anti₀ (by norm_num) h7).trans (by norm_num)
    exact h5.trans h6
  rw [e, mul_assoc]
  exact mul_le_mul h2 hl1 (mul_nonneg (Real.exp_pos _).le hsum) (by norm_num)

/-- **(43.1) [eq:L43] through a change at every node**, for every family of native events, inside
the event of the forest and that of the selected sites: one unit at the power `A₀ + 1`. -/
def ListChangeClaim : PathClaim := @fun A₀ a K H b _ _ _ _ _ _ _ _ Q =>
  ∃ St : Set (GridSpace (Site _) _ _), gridMeasure Q.P Stᶜ ≤ failUnit (A₀ + 1) H ∧
    ∀ 𝒩, Q.NatEvents H A₀ 𝒩 → ∀ m ≤ lastLevel,
      gridMeasure Q.P (Q.Reach K H m ∩ {ω | Q.LeftRec K H m ω ∧ (numOrd < m → Q.LateRec K H m ω) ∧
        Q.StartRec K H (m + 1) ω ∧ ¬ Q.ListRec K H (m + 1) ω} ∩ (⋂ r, 𝒩 r) ∩
          Q.Forest K H 𝒩 a b (forestRate A₀) ∩ St) ≤ failUnit (A₀ + 1) H

/-- Three events at the exponent `A₀ + 8` are one unit at the power `A₀ + 1`, for `T ≥ 1`. -/
theorem three_columns (A₀ : ℝ) {H : HostPar} (hT : 1 ≤ H.T) :
    3 * ENNReal.ofReal (Real.exp (-((A₀ + 8) * H.T))) ≤ failUnit (A₀ + 1) H := by
  have h3 : (3 : ENNReal) = ENNReal.ofReal 3 := by norm_num
  unfold failUnit
  rw [h3, ← ENNReal.ofReal_mul (by norm_num)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : (3 : ℝ) ≤ Real.exp (2 * H.T) := by
    linarith [Real.add_one_le_exp (2 * H.T)]
  have h2 : Real.exp (-((A₀ + 1 + 5) * H.T)) =
      Real.exp (2 * H.T) * Real.exp (-((A₀ + 8) * H.T)) := by
    rw [← Real.exp_add]; ring_nf
  rw [h2]
  exact mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le

/-- The intermediate gate from the change at `i` and the remote columns. -/
theorem list_change : GateStmt ListChangeClaim := by
  intro A₀ J
  refine ((list_insert A₀ J).and (columns_on_path A₀ J)).use 0 ?_
  rintro hA hJ a κ 𝒞 w D up R CG y ha hκ - - - - - hy ⟨h1, h2⟩
  refine ((h1.and h2).and (lists_of_columns hA hJ ha hκ hy)).imp_late 0 fun Cb _ => ⟨1, one_pos,
    fun x _ b _ => ⟨1, one_pos, fun cs _ _ => ⟨0, fun θ 𝒲 cV CL C4 H η l kt n _ _ Ωs _ Q ε N0 AF
      _ _ _ _ hT _ _ hQ hw => ?_⟩⟩⟩
  obtain ⟨⟨g1, g2⟩, g3⟩ := hw
  obtain ⟨St, hSt⟩ := hQ.centers
  refine ⟨St, hSt.fail.trans (le_of_eq (by unfold failUnit; ring_nf)), fun 𝒩 h𝒩 m hm => ?_⟩
  rcases Nat.eq_zero_or_pos m with rfl | hm0
  · refine (measure_mono ?_).trans g1
    rintro ω ⟨⟨⟨⟨h3, h4, -, h5, h6⟩, -⟩, -⟩, -⟩
    exact ⟨h3, h4, h5, h6⟩
  · refine (measure_mono ?_).trans ((g2 St hSt 𝒩 h𝒩 m hm0 hm).trans
      (three_columns A₀ hT))
    rintro ω ⟨⟨⟨⟨h3, h4, h5, h6, h7⟩, h8⟩, h9⟩, h10⟩
    exact ⟨⟨⟨⟨h3, h4, h5, fun h11 => h7 (g3 m hm0 hm ω h4 h6 h11)⟩, h10⟩, h8⟩, h9⟩

/-- **The event of the forest at its full power**, (31.10) [eq:R10] at the power `A₀ + 10`: the
complement has probability at most `e^{−(A₀+13)T}`. -/
theorem forest_compl_full {κ a ε N0 AF D b A₀ η : ℝ} {𝒞 : SiteFam} {K : StageConst} {H : HostPar}
    (Q : AsmPath l kt n Ωs) (hQ : Q.Ok K H A₀ κ 𝒞 a ε N0 AF D) (ha : 0 < a) (hb : 0 < b)
    (hA : 0 ≤ A₀) (hT : 0 ≤ H.T) (hP : ForestPremise A₀ a K H b η Q)
    (hrow : ForestRows (schedLevels H.u Q.τ) lastLevel a b (actFloor H.u))
    (h1 : 2 * walkConst ^ 2 * Real.exp (-(actFloor H.u / 128 / 4)) ≤ 1)
    (h2 : 2 * (lastLevel : ℝ) * Real.exp (-(actFloor H.u / 128 / 4)) ≤ 1) :
    ∃ 𝒩, Q.NatEvents H A₀ 𝒩 ∧ gridMeasure Q.P (Q.Forest K H 𝒩 a b (forestRate A₀))ᶜ ≤
      ENNReal.ofReal (Real.exp (-((A₀ + 13) * H.T))) := by
  obtain ⟨𝒩, h𝒩, ℱ, -, hL⟩ := hP
  have : IsProbabilityMeasure (gridMeasure (ι := Site l) Q.P) := by
    unfold gridMeasure stdGauss; infer_instance
  obtain ⟨-, hds, hidx, hcard, -⟩ := hQ.tiles
  refine ⟨𝒩, h𝒩, (measure_mono ?_).trans ((forestBounds_law hrow hds.symm hidx ha hb hL
    (A := A₀ + 10) (T := H.T) (by linarith) hT hcard h1 h2).trans (le_of_eq (by ring_nf)))⟩
  intro ω hω
  by_contra hc
  refine hω fun r S hr hrl hinc => ?_
  by_contra hB
  exact hc ⟨r, S, hr, hrl, hinc, hB⟩

/-- The sum of the change part, in units: `1 + 2e^{−T} + e^{−8T} ≤ 2` for `T ≥ 1`. -/
theorem list_units (A₀ : ℝ) {H : HostPar} (hT : 1 ≤ H.T) :
    failUnit (A₀ + 1) H + failUnit A₀ H + ENNReal.ofReal (Real.exp (-((A₀ + 13) * H.T))) +
      failUnit (A₀ + 1) H ≤ 2 * failUnit A₀ H := by
  have h2 : (2 : ENNReal) = ENNReal.ofReal 2 := by norm_num
  unfold failUnit
  rw [h2, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  obtain ⟨p, hp⟩ : ∃ p, p = Real.exp (-((A₀ + 5) * H.T)) := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = Real.exp (-H.T) := ⟨_, rfl⟩
  have e1 : Real.exp (-((A₀ + 1 + 5) * H.T)) = p * q := by
    rw [hp, hq, ← Real.exp_add]; ring_nf
  have e2 : Real.exp (-((A₀ + 13) * H.T)) = p * q ^ 8 := by
    rw [hp, hq, ← Real.exp_natCast_mul, ← Real.exp_add]; push_cast; ring_nf
  have hp0 : 0 < p := hp ▸ Real.exp_pos _
  have hq0 : 0 < q := hq ▸ Real.exp_pos _
  have hq1 : q ≤ 2 / 5 := by
    have h3 : (5 / 2 : ℝ) ≤ Real.exp H.T := by
      have := Real.exp_one_gt_d9
      have := Real.exp_le_exp.2 hT
      linarith
    rw [hq, Real.exp_neg]
    calc (Real.exp H.T)⁻¹ ≤ (5 / 2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h3
      _ = 2 / 5 := by norm_num
  have hq8 : q ^ 8 ≤ (2 / 5) ^ 8 := pow_le_pow_left₀ hq0.le hq1 8
  rw [e1, e2, ← hp]
  have h5 : 2 * q + q ^ 8 ≤ 1 := by
    have : ((2 : ℝ) / 5) ^ 8 ≤ 1 / 5 := by norm_num
    linarith
  nlinarith

/-- **The gate of the lists**, §43.2 [sub:joint-2]: `RemovalStmt` gives one family of native
events and the event of the forest, and the change part is charged on them and on the event of the
selected sites. -/
theorem list_gate (hR : RemovalStmt) : GateStmt ListClaim := by
  intro A₀ J
  refine (((list_leg A₀ J).and (list_change A₀ J)).and (hR A₀ J)).use 0 ?_
  rintro hA - a κ 𝒞 w D up R CG y ha - - - - - - - ⟨⟨h1, h2⟩, h3⟩
  refine ((h1.and h2).and h3).imp_late 0 fun Cb _ => ⟨1, one_pos,
    fun x _ b hb => ⟨1, one_pos, fun cs _ _ => ?_⟩⟩
  obtain ⟨u₃, hu₃⟩ := schedule_forest ha hb
  obtain ⟨u₄, hu₄⟩ := forest_rate_large
  refine ⟨max u₃ u₄, fun θ 𝒲 cV CL C4 H η l kt n _ _ Ωs _ Q ε N0 AF
      _ _ _ hu hT _ _ hQ hw m hm => ?_⟩
  obtain ⟨⟨g1, St, hSt, g2⟩, g3⟩ := hw
  refine ⟨g1 m hm, ?_⟩
  obtain ⟨-, -, htimes, -⟩ := hQ.times
  obtain ⟨𝒩, h𝒩, hF⟩ := forest_compl_full Q hQ ha hb (by linarith) (by linarith) g3
    (hu₃ H.u ((le_max_left _ _).trans hu) Q.τ htimes) (hu₄ H.u ((le_max_right _ _).trans hu)).1
    (hu₄ H.u ((le_max_right _ _).trans hu)).2
  refine le_trans ?_ (list_units A₀ hT)
  refine le_trans (measure_mono (t := ((_ ∪ (⋂ r, 𝒩 r)ᶜ) ∪
    (Q.Forest (stageOf w x CG θ Cb 𝒲 cV CL C4) H 𝒩 a b (forestRate A₀))ᶜ) ∪ Stᶜ) ?_)
    ((measure_union_le _ _).trans (add_le_add ((measure_union_le _ _).trans (add_le_add
      ((measure_union_le _ _).trans (add_le_add (g2 𝒩 h𝒩 m hm) h𝒩.fail)) hF)) hSt))
  intro ω hω
  by_contra h4
  simp only [Set.mem_union, not_or, Set.mem_compl_iff, not_not] at h4
  exact h4.1.1.1 ⟨⟨⟨hω, h4.1.1.2⟩, h4.1.2⟩, h4.2⟩

end AndersonEdge
