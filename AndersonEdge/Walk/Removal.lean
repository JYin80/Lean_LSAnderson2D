module

public import AndersonEdge.Heat.MeshTrace
public import AndersonEdge.Walk.Exit
public import AndersonEdge.Walk.Plane

/-!
# The removal of the torus

The exiting paths cost `O(1/R)` at small times, uniformly in `h`, so the heat trace of the plane
converges as `h ↓ 0`, §9.2 [ss:density:2].
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace AndersonEdge

/-- The squared weight is the path side at the mesh `√2 h` and the time `2t`, with the factor
`2 e^{2t(c_{√2h} - c_h)} = 2 e^{-2at log 2}`, §9.2 [ss:density:2]. -/
theorem bridgeTrace_double (X : Space) {h t : ℝ} (hh : 0 < h) (ht : 0 < t) :
    ENNReal.ofReal ((h ^ 2)⁻¹ * Real.exp (-(2 * t * edgeShift h))) *
        ∫⁻ w in walkReturn X (t / h ^ 2),
          ENNReal.ofReal (Real.exp (2 * h ^ 2 * walkMeet X (t / h ^ 2) w))
          ∂walkLaw (t / h ^ 2).toNNReal =
      ENNReal.ofReal (2 * Real.exp (-(2 * t * (1 / (4 * Real.pi) * Real.log 2)))) *
        bridgeTrace X (Real.sqrt 2 * h) (2 * t) := by
  have h2 : (Real.sqrt 2 * h) ^ 2 = 2 * h ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
  have h3 : 2 * t / (2 * h ^ 2) = t / h ^ 2 := mul_div_mul_left _ _ two_ne_zero
  have h4 : edgeShift (Real.sqrt 2 * h) = edgeShift h - 1 / (4 * Real.pi) * Real.log 2 := by
    rw [edgeShift, edgeShift, invDisorder, invDisorder, h2, mul_inv,
      Real.log_mul (by norm_num) (by positivity), Real.log_inv 2]
    ring
  rw [bridgeTrace, h2, h3, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), h4]
  congr 2
  rw [show 2 * Real.exp (-(2 * t * (1 / (4 * Real.pi) * Real.log 2))) * ((2 * h ^ 2)⁻¹ *
    Real.exp (-(2 * t * (edgeShift h - 1 / (4 * Real.pi) * Real.log 2)))) = 2 * (2 * h ^ 2)⁻¹ *
      (Real.exp (-(2 * t * (1 / (4 * Real.pi) * Real.log 2))) *
        Real.exp (-(2 * t * (edgeShift h - 1 / (4 * Real.pi) * Real.log 2)))) by ring,
    ← Real.exp_add]
  congr 2
  · rw [mul_inv]; field_simp
  · ring

/-- Splitting a path integral at the paths on which the two spaces agree; the other paths are
bounded by Cauchy–Schwarz, §9.2 [ss:density:2]. -/
private lemma removal_split {μ : Measure WalkSample} {A B E : Set WalkSample} {f g : WalkSample → ℝ}
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hf : Measurable f) (hg : Measurable g)
    (h : ∀ w ∈ A, w ∉ E → w ∈ B ∧ f w = g w) :
    ∫⁻ w in A, ENNReal.ofReal (Real.exp (f w)) ∂μ ≤
      ∫⁻ w in B, ENNReal.ofReal (Real.exp (g w)) ∂μ +
        μ (A ∩ E) ^ (1 / 2 : ℝ) *
          (∫⁻ w in A, ENNReal.ofReal (Real.exp (2 * f w)) ∂μ) ^ (1 / 2 : ℝ) := by
  set G : Set WalkSample := A ∩ (B ∩ {w | f w = g w}) with hG
  have hGm : MeasurableSet G := hA.inter (hB.inter (measurableSet_eq_fun hf hg))
  have hsub : A \ G ⊆ A ∩ E := fun w hw => ⟨hw.1, by
    by_contra hE
    obtain ⟨h1, h2⟩ := h w hw.1 hE
    exact hw.2 ⟨hw.1, h1, h2⟩⟩
  have e1 : ∫⁻ w in A, ENNReal.ofReal (Real.exp (f w)) ∂μ =
      ∫⁻ w in G, ENNReal.ofReal (Real.exp (f w)) ∂μ +
        ∫⁻ w in A \ G, ENNReal.ofReal (Real.exp (f w)) ∂μ := by
    have hGA : G ⊆ A := Set.inter_subset_left
    rw [← lintegral_inter_add_sdiff _ A hGm, Set.inter_eq_right.2 hGA]
  have e2 : ∫⁻ w in G, ENNReal.ofReal (Real.exp (f w)) ∂μ ≤
      ∫⁻ w in B, ENNReal.ofReal (Real.exp (g w)) ∂μ := by
    rw [setLIntegral_congr_fun hGm (fun w hw => by
      rw [show f w = g w from hw.2.2])]
    exact lintegral_mono_set fun w hw => hw.2.1
  have e3 : ∫⁻ w in A \ G, ENNReal.ofReal (Real.exp (f w)) ∂μ ≤ μ (A ∩ E) ^ (1 / 2 : ℝ) *
      (∫⁻ w in A, ENNReal.ofReal (Real.exp (2 * f w)) ∂μ) ^ (1 / 2 : ℝ) := by
    have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq (μ.restrict (A \ G))
      (Real.HolderConjugate.two_two) (f := fun _ => 1)
      (g := fun w => ENNReal.ofReal (Real.exp (f w))) aemeasurable_const
      (hf.exp.ennreal_ofReal.aemeasurable)
    simp only [Pi.mul_apply, one_mul, ENNReal.one_rpow, lintegral_one,
      Measure.restrict_apply_univ] at hH
    refine hH.trans (mul_le_mul' (ENNReal.rpow_le_rpow (measure_mono hsub) (by norm_num))
      (ENNReal.rpow_le_rpow ?_ (by norm_num)))
    refine (lintegral_mono_set Set.sdiff_subset).trans (lintegral_mono fun w => le_of_eq ?_)
    rw [ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul, mul_comm (f w)]
  rw [e1]
  exact add_le_add e2 e3

/-- The square root of a product in `[0, ∞]`. -/
private lemma removal_half_mul (a b : ℝ≥0∞) :
    (a * b) ^ (1 / 2 : ℝ) = a ^ (1 / 2 : ℝ) * b ^ (1 / 2 : ℝ) :=
  ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)

/-- The square root of a nonnegative real number in `[0, ∞]`. -/
private lemma removal_half_ofReal {a : ℝ} (ha : 0 ≤ a) :
    ENNReal.ofReal a ^ (1 / 2 : ℝ) = ENNReal.ofReal (Real.sqrt a) := by
  rw [ENNReal.ofReal_rpow_of_nonneg ha (by norm_num), Real.sqrt_eq_rpow]

/-- One direction of the comparison of the path sides, for an event `E` off which the two spaces
agree, §9.2 [ss:density:2]. -/
private lemma removal_one {X X' : Space} {h t P : ℝ} (hh : 0 < h) (ht : 0 < t) (hP : 0 ≤ P)
    {E : Set WalkSample}
    (hex : walkLaw (t / h ^ 2).toNNReal (walkReturn X (t / h ^ 2) ∩ E) ≤ ENNReal.ofReal P)
    (hag : ∀ w ∈ walkReturn X (t / h ^ 2), w ∉ E → w ∈ walkReturn X' (t / h ^ 2) ∧
      walkMeet X (t / h ^ 2) w = walkMeet X' (t / h ^ 2) w) :
    bridgeTrace X h t ≤ bridgeTrace X' h t + ENNReal.ofReal (Real.sqrt (2 * (P / h ^ 2))) *
      bridgeTrace X (Real.sqrt 2 * h) (2 * t) ^ (1 / 2 : ℝ) := by
  set T := t / h ^ 2
  obtain ⟨-, mX, rX⟩ := walk_measurable X T
  obtain ⟨-, mX', rX'⟩ := walk_measurable X' T
  have h1 := removal_split (μ := walkLaw T.toNNReal) (E := E) rX rX' (mX.const_mul (h ^ 2))
    (mX'.const_mul (h ^ 2)) (fun w hw hE => ⟨(hag w hw hE).1, by rw [(hag w hw hE).2]⟩)
  have h2 := bridgeTrace_double X hh ht
  set c := (h ^ 2)⁻¹ * Real.exp (-(t * edgeShift h)) with hc
  have hc0 : 0 ≤ c := by positivity
  set J := ∫⁻ w in walkReturn X T, ENNReal.ofReal (Real.exp (2 * (h ^ 2 * walkMeet X T w)))
    ∂walkLaw T.toNNReal with hJ
  have hJ' : ENNReal.ofReal ((h ^ 2)⁻¹ * Real.exp (-(2 * t * edgeShift h))) * J ≤
      ENNReal.ofReal 2 * bridgeTrace X (Real.sqrt 2 * h) (2 * t) := by
    have e : J = ∫⁻ w in walkReturn X T, ENNReal.ofReal (Real.exp (2 * h ^ 2 * walkMeet X T w))
        ∂walkLaw T.toNNReal := by simp only [hJ, mul_assoc]
    rw [e, h2]
    refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
    have : 0 ≤ 2 * t * (1 / (4 * Real.pi) * Real.log 2) := by
      have := Real.log_nonneg (one_le_two (α := ℝ)); positivity
    have := Real.exp_le_one_iff.2 (neg_nonpos.2 this)
    linarith
  have hsq : ENNReal.ofReal c = ENNReal.ofReal (Real.sqrt (h ^ 2)⁻¹) *
      ENNReal.ofReal ((h ^ 2)⁻¹ * Real.exp (-(2 * t * edgeShift h))) ^ (1 / 2 : ℝ) := by
    rw [removal_half_ofReal (by positivity), ← ENNReal.ofReal_mul (Real.sqrt_nonneg _),
      ← Real.sqrt_mul (by positivity)]
    congr 1
    rw [← Real.sqrt_sq hc0, hc]
    congr 1
    rw [mul_pow, ← Real.exp_natCast_mul]
    push_cast
    rw [show (2 : ℝ) * -(t * edgeShift h) = -(2 * t * edgeShift h) by ring]
    ring
  calc bridgeTrace X h t
      ≤ ENNReal.ofReal c * (∫⁻ w in walkReturn X' T, ENNReal.ofReal
          (Real.exp (h ^ 2 * walkMeet X' T w)) ∂walkLaw T.toNNReal +
        walkLaw T.toNNReal (walkReturn X T ∩ E) ^ (1 / 2 : ℝ) * J ^ (1 / 2 : ℝ)) :=
        mul_le_mul_right h1 _
    _ = bridgeTrace X' h t + ENNReal.ofReal (Real.sqrt (h ^ 2)⁻¹) *
          walkLaw T.toNNReal (walkReturn X T ∩ E) ^ (1 / 2 : ℝ) *
          (ENNReal.ofReal ((h ^ 2)⁻¹ * Real.exp (-(2 * t * edgeShift h))) * J) ^ (1 / 2 : ℝ) := by
        rw [mul_add, removal_half_mul (ENNReal.ofReal _) J]
        congr 1
        rw [hsq]; ring
    _ ≤ _ := by
        refine add_le_add_right ?_ _
        refine (mul_le_mul' (mul_le_mul_right (ENNReal.rpow_le_rpow hex (by norm_num)) _)
          (ENNReal.rpow_le_rpow hJ' (by norm_num))).trans (le_of_eq ?_)
        rw [removal_half_mul, removal_half_ofReal hP, removal_half_ofReal zero_le_two, ← mul_assoc,
          ← ENNReal.ofReal_mul (Real.sqrt_nonneg _), ← ENNReal.ofReal_mul (by positivity),
          ← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
        congr 3
        field_simp

/-- The path sides on the torus and on the plane differ by the exiting paths, bounded by
Cauchy–Schwarz, §9.2 [ss:density:2]. -/
theorem bridgeTrace_sub_le : ∃ C : ℝ, 0 < C ∧ ∀ h t : ℝ, 0 < h → 0 < t → ∀ (l : ℕ) (hl : 0 < l),
    bridgeTrace Space.plane h t ≤ bridgeTrace (Space.torus l hl) h t +
        ENNReal.ofReal (C / (l * h)) *
          bridgeTrace Space.plane (Real.sqrt 2 * h) (2 * t) ^ (1 / 2 : ℝ) ∧
      bridgeTrace (Space.torus l hl) h t ≤ bridgeTrace Space.plane h t +
        ENNReal.ofReal (C * Real.sqrt (1 + t / (l * h) ^ 2) / (l * h)) *
          bridgeTrace (Space.torus l hl) (Real.sqrt 2 * h) (2 * t) ^ (1 / 2 : ℝ) := by
  obtain ⟨C, hC, h⟩ := walk_exit_le
  refine ⟨Real.sqrt (2 * C), by positivity, fun x t hx ht l hl => ?_⟩
  have hT : 0 < t / x ^ 2 := by positivity
  have hTc : (((t / x ^ 2).toNNReal : ℝ≥0) : ℝ) = t / x ^ 2 := Real.coe_toNNReal _ hT.le
  have hl0 : (0 : ℝ) < l := by exact_mod_cast hl
  obtain ⟨h1, h2⟩ := h (t / x ^ 2).toNNReal l hl (Real.toNNReal_pos.2 hT)
  rw [hTc] at h1 h2
  have near : ∀ w, w ∉ walkExit (t / x ^ 2) (t / x ^ 2) (l / 4) →
      (w ∈ walkReturn (Space.torus l hl) (t / x ^ 2) ↔ w ∈ walkReturn Space.plane (t / x ^ 2)) ∧
        walkMeet (Space.torus l hl) (t / x ^ 2) w = walkMeet Space.plane (t / x ^ 2) w :=
    fun w hw => walk_near_same hl hT.le fun s hs hs' => by
      by_contra hc
      refine hw ⟨s, hs, hs', ?_⟩
      have : (l : ℝ) ≤ 4 * planeDist (walkPos (t / x ^ 2) w s) 0 := by exact_mod_cast not_lt.1 hc
      linarith
  constructor
  · refine (removal_one (X' := Space.torus l hl) hx ht (by positivity) h2 fun w hw hE =>
      ⟨(near w hE).1.2 hw, (near w hE).2.symm⟩).trans (le_of_eq ?_)
    congr 3
    rw [show 2 * (C / (l : ℝ) ^ 2 / x ^ 2) = 2 * C / (l * x) ^ 2 by field_simp,
      Real.sqrt_div' _ (by positivity), Real.sqrt_sq (by positivity)]
  · refine (removal_one (X' := Space.plane) hx ht (by positivity) h1 fun w hw hE =>
      ⟨(near w hE).1.1 hw, (near w hE).2⟩).trans (le_of_eq ?_)
    congr 3
    rw [show 2 * (C * (1 + t / x ^ 2 / (l : ℝ) ^ 2) / (l : ℝ) ^ 2 / x ^ 2) =
        2 * C * (1 + t / (l * x) ^ 2) / (l * x) ^ 2 by field_simp,
      Real.sqrt_div' _ (by positivity), Real.sqrt_sq (by positivity),
      Real.sqrt_mul (by positivity)]

/-- The heat traces of a torus of scaled side `R` and of the plane differ by at most `C_t / R`,
uniformly in the mesh, §9.2 [ss:density:2]. -/
theorem heatTrace_removal : ∃ t₀ r₀ : ℝ, 0 < t₀ ∧ 0 < r₀ ∧ ∀ t : ℝ, 0 < t → t < t₀ →
    ∃ C : ℝ, 0 < C ∧ ∀ h : ℝ, 0 < h → h ≤ 1 / 2 → ∀ (l : ℕ) (hl : 0 < l), r₀ ≤ l * h →
      heatTrace Space.plane 1 h t ≤
          heatTrace (Space.torus l hl) 1 h t + ENNReal.ofReal (C / (l * h)) ∧
        heatTrace (Space.torus l hl) 1 h t ≤
          heatTrace Space.plane 1 h t + ENNReal.ofReal (C / (l * h)) := by
  obtain ⟨C, hC, h⟩ := bridgeTrace_sub_le
  obtain ⟨t₀, r₀, ht₀, hb⟩ := heatTrace_bounds
  refine ⟨t₀ / 2, max r₀ 1, by linarith, by positivity, fun t ht htt => ?_⟩
  obtain ⟨⟨K, hK⟩, -⟩ := hb (2 * t) (by linarith) (by linarith)
  set K' := max K 0 with hK'
  have hK0 : 0 ≤ K' := le_max_right _ _
  refine ⟨C * Real.sqrt (1 + t) * Real.sqrt K' + 1, by positivity, fun x hx hx1 l hl hlx => ?_⟩
  have hs2 : 0 < Real.sqrt 2 := by positivity
  have hs2' : Real.sqrt 2 ≤ 2 := by
    rw [show (2 : ℝ) = Real.sqrt (2 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hs1 : 1 ≤ Real.sqrt 2 := Real.one_le_sqrt.2 one_le_two
  have hy : 0 < Real.sqrt 2 * x := by positivity
  have hy1 : Real.sqrt 2 * x ≤ 1 := by nlinarith
  have hr : 0 < (l : ℝ) * x := lt_of_lt_of_le (by positivity) hlx
  have hr1 : 1 ≤ (l : ℝ) * x := (le_max_right _ _).trans hlx
  have t2 : 0 < 2 * t := by linarith
  have bX : ∀ X : Space, X.SideGE (r₀ / (Real.sqrt 2 * x)) →
      heatTrace X 1 (Real.sqrt 2 * x) (2 * t) ^ (1 / 2 : ℝ) ≤ ENNReal.ofReal (Real.sqrt K') :=
    fun X hX => by
      rw [← removal_half_ofReal hK0]
      exact ENNReal.rpow_le_rpow ((hK 1 _ X (Or.inl rfl) hy hy1 hX).trans
        (ENNReal.ofReal_le_ofReal (le_max_left _ _))) (by norm_num)
  have bP := bX Space.plane trivial
  have bT := bX (Space.torus l hl) (by
    change r₀ / (Real.sqrt 2 * x) ≤ (l : ℝ)
    rw [div_le_iff₀ hy]
    have : r₀ ≤ l * x := (le_max_left _ _).trans hlx
    nlinarith)
  rw [heatTrace_plane hy t2] at bP
  rw [heatTrace_torus hl hy t2] at bT
  obtain ⟨h1, h2⟩ := h x t hx ht l hl
  rw [heatTrace_plane hx ht, heatTrace_torus hl hx ht]
  have s1 : 1 ≤ Real.sqrt (1 + t) := Real.one_le_sqrt.2 (by linarith)
  have q1 : 0 ≤ C * Real.sqrt K' := by positivity
  constructor
  · refine h1.trans (add_le_add_right ((mul_le_mul_right bP _).trans ?_) _)
    rw [← ENNReal.ofReal_mul (by positivity), div_mul_eq_mul_div]
    refine ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right ?_ hr.le)
    nlinarith
  · refine h2.trans (add_le_add_right ((mul_le_mul_right bT _).trans ?_) _)
    rw [← ENNReal.ofReal_mul (by positivity), div_mul_eq_mul_div]
    refine ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right ?_ hr.le)
    have : Real.sqrt (1 + t / (l * x) ^ 2) ≤ Real.sqrt (1 + t) := by
      refine Real.sqrt_le_sqrt ?_
      have : t / (l * x) ^ 2 ≤ t := div_le_self ht.le (one_le_pow₀ hr1)
      linarith
    nlinarith [mul_le_mul_of_nonneg_left this q1]

/-- The heat trace converges to some `Z_*(t)` as `h ↓ 0` on the plane, and along tori with
`l h → ∞`, for every small `t`, §9.2 [ss:density:2]. -/
theorem heatTrace_limit : ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t < t₀ → ∃ z : ℝ≥0,
    Tendsto (fun h : ℝ => heatTrace Space.plane 1 h t) (𝓝[>] 0) (𝓝 (z : ℝ≥0∞)) ∧
      ∀ ε : ℝ, 0 < ε → ∃ h₁ r₁ : ℝ, 0 < h₁ ∧ ∀ h : ℝ, 0 < h → h ≤ h₁ → ∀ (l : ℕ) (hl : 0 < l),
        r₁ ≤ l * h → heatTrace (Space.torus l hl) 1 h t ≤ z + ENNReal.ofReal ε ∧
          z ≤ heatTrace (Space.torus l hl) 1 h t + ENNReal.ofReal ε := by
  obtain ⟨t₁, R₀, ht₁, hR₀, hside⟩ := heatTrace_limit_side
  obtain ⟨t₂, r₀, ht₂, hr₀, hrem⟩ := heatTrace_removal
  refine ⟨min t₁ t₂, lt_min ht₁ ht₂, fun t ht htt => ?_⟩
  obtain ⟨C, hC, h⟩ := hrem t ht (htt.trans_le (min_le_right _ _))
  set F := fun x : ℝ => heatTrace Space.plane 1 x t with hF
  have half : ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x ∧ x ≤ 1 / 2 := by
    filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with x hx using hx
  have key : ∀ R : ℝ, max R₀ r₀ ≤ R → ∃ z : ℝ≥0,
      limsup F (𝓝[>] 0) ≤ z + ENNReal.ofReal (C / R) ∧
        z ≤ liminf F (𝓝[>] 0) + ENNReal.ofReal (C / R) := fun R hR => by
    have hR0 : 0 < R := hr₀.trans_le ((le_max_right _ _).trans hR)
    obtain ⟨z, hz⟩ := hside t ht (htt.trans_le (min_le_left _ _)) R ((le_max_left _ _).trans hR)
    have hcmp : ∀ᶠ x : ℝ in 𝓝[>] 0, F x ≤ heatTrace (edgeTorus R x) 1 x t + ENNReal.ofReal (C / R) ∧
        heatTrace (edgeTorus R x) 1 x t ≤ F x + ENNReal.ofReal (C / R) := by
      filter_upwards [half] with x hx
      have hs := (edgeTorus_mesh (hR₀.trans ((le_max_left _ _).trans hR)) hx.1 le_rfl
        (hx.2.trans (by norm_num))).1.1
      have hle : ENNReal.ofReal (C / (((⌊R / x⌋₊ + 1 : ℕ) : ℝ) * x)) ≤ ENNReal.ofReal (C / R) :=
        ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_left hC.le hR0 hs.le)
      obtain ⟨a, b⟩ := h x hx.1 hx.2 _ (Nat.succ_pos _)
        (((le_max_right _ _).trans hR).trans hs.le)
      exact ⟨a.trans (add_le_add_right hle _), b.trans (add_le_add_right hle _)⟩
    refine ⟨z, ?_, ?_⟩
    · have := (hz.add_const (ENNReal.ofReal (C / R))).limsup_eq
      rw [← this]
      exact limsup_le_limsup (hcmp.mono fun _ h => h.1)
    · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
      rw [add_assoc, add_comm, ← tsub_le_iff_left]
      refine le_liminf_of_le (h := ?_)
      have hzε : (z : ℝ≥0∞) < z + ε :=
        ENNReal.lt_add_right ENNReal.coe_ne_top (by simpa using hε.ne')
      rcases eq_or_ne z 0 with hz0 | hz0
      · rw [hz0]; exact Eventually.of_forall fun _ => by simp
      · have hlt : (z : ℝ≥0∞) - ε < z :=
          ENNReal.sub_lt_self ENNReal.coe_ne_top (by simpa using hz0) (by simpa using hε.ne')
        filter_upwards [hcmp, hz.eventually (lt_mem_nhds hlt)] with x h1 h2
        rw [tsub_le_iff_left]
        have h3 := (tsub_le_iff_right.1 h2.le).trans (add_le_add_left h1.2 _)
        refine h3.trans (le_of_eq ?_)
        rw [add_assoc, add_comm]
  have hle : limsup F (𝓝[>] 0) ≤ liminf F (𝓝[>] 0) := by
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
    have hε0 : (0 : ℝ) < ε := by exact_mod_cast hε
    obtain ⟨z, h1, h2⟩ := key (max (max R₀ r₀) (2 * C / ε)) (le_max_left _ _)
    set R := max (max R₀ r₀) (2 * C / ε)
    have hR0 : 0 < R := hr₀.trans_le ((le_max_right _ _).trans (le_max_left _ _))
    have h3 : C / R + C / R ≤ ε := by
      have : 2 * C / ε ≤ R := le_max_right _ _
      rw [div_le_iff₀ hε0] at this
      rw [← add_div, div_le_iff₀ hR0]; linarith
    refine h1.trans ((add_le_add_left h2 _).trans ?_)
    rw [add_assoc, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine add_le_add_right ?_ _
    rw [← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal h3
  have hfin : limsup F (𝓝[>] 0) ≠ ∞ := by
    obtain ⟨z, h1, -⟩ := key _ le_rfl
    exact ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨ENNReal.coe_ne_top, ENNReal.ofReal_ne_top⟩) h1
  have hlim : Tendsto F (𝓝[>] 0) (𝓝 (limsup F (𝓝[>] 0))) :=
    tendsto_of_le_liminf_of_limsup_le hle le_rfl
  refine ⟨(limsup F (𝓝[>] 0)).toNNReal, ?_, fun ε hε => ?_⟩
  · rw [ENNReal.coe_toNNReal hfin]; exact hlim
  rw [ENNReal.coe_toNNReal hfin]
  set Z := limsup F (𝓝[>] 0) with hZ
  have hε2 : ENNReal.ofReal (ε / 2) ≠ 0 := (ENNReal.ofReal_pos.2 (by linarith)).ne'
  have hεε : ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) = ENNReal.ofReal ε := by
    rw [← ENNReal.ofReal_add (by linarith) (by linarith), add_halves]
  have hev : ∀ᶠ x : ℝ in 𝓝[>] 0, F x ≤ Z + ENNReal.ofReal (ε / 2) ∧
      Z ≤ F x + ENNReal.ofReal (ε / 2) := by
    have := (ENNReal.tendsto_nhds hfin).1 hlim _ (pos_iff_ne_zero.2 hε2)
    filter_upwards [this] with x hx
    exact ⟨hx.2, tsub_le_iff_right.1 hx.1⟩
  obtain ⟨h₁, hh₁, hm⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 (half.and hev)
  refine ⟨h₁, max r₀ (2 * C / ε), hh₁, fun x hx hx1 l hl hlx => ?_⟩
  obtain ⟨⟨-, hx2⟩, a1, a2⟩ := hm ⟨hx, hx1⟩
  obtain ⟨b1, b2⟩ := h x hx hx2 l hl ((le_max_left _ _).trans hlx)
  have hr : 0 < l * x := hr₀.trans_le ((le_max_left _ _).trans hlx)
  have h4 : ENNReal.ofReal (C / (l * x)) ≤ ENNReal.ofReal (ε / 2) := by
    refine ENNReal.ofReal_le_ofReal ?_
    have : 2 * C / ε ≤ l * x := (le_max_right _ _).trans hlx
    rw [div_le_iff₀ hε] at this
    rw [div_le_iff₀ hr]; linarith
  constructor
  · refine b2.trans ((add_le_add a1 h4).trans (le_of_eq ?_))
    rw [add_assoc, hεε]
  · refine a2.trans ((add_le_add_left (b1.trans (add_le_add_right h4 _)) _).trans (le_of_eq ?_))
    rw [add_assoc, hεε]

end AndersonEdge
