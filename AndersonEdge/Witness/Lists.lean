module

public import AndersonEdge.Common.HostCharts
public import AndersonEdge.Assembly.Path

/-!
# The lists of a late failure

§41.1 [inw:35.1]: the annular event of Lemma 20 [lem:annular] on charts of side `O(k_*)` at the late
times, the list of `k` separated prescribed sites with `|w| ≥ μ` away from two excluded sites, and
the rule of the late lists with its admissibility.
-/

@[expose] public section

open Matrix MeasureTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Spatial Anderson2D.Forest
open AndersonEdge.Annular AndersonEdge.Lower

noncomputable section

namespace AndersonEdge

/-! ### The sizes and the distances -/

/-- The length `k_*` against `u`: `50k_* + 115 ≤ u`. -/
private theorem lists_cut : ∃ u₀ : ℝ, 1 ≤ u₀ ∧ ∀ u : ℝ, u₀ ≤ u → 1 ≤ listCut u ∧
    (listCut u : ℝ) ≤ u * scaleD u ^ (-(5 / 100) : ℝ) ∧ 50 * (listCut u : ℝ) + 115 ≤ u := by
  have h1 := (tendsto_rpow_neg_atTop (show (0 : ℝ) < 5 / 1000000 by norm_num)).eventually
    (gt_mem_nhds (show (0 : ℝ) < 1 / 100 by norm_num))
  obtain ⟨u₀, h₀⟩ := Filter.eventually_atTop.1 h1
  refine ⟨max u₀ 230, by linarith [le_max_right u₀ 230], fun u hu => ?_⟩
  have hu1 : 230 ≤ u := (le_max_right _ _).trans hu
  have hu0 : 0 < u := by linarith
  have e : scaleD u ^ (-(5 / 100) : ℝ) = u ^ (-(5 / 1000000) : ℝ) := by
    unfold scaleD; rw [← Real.rpow_mul hu0.le]; norm_num
  have h2 : (listCut u : ℝ) ≤ u * scaleD u ^ (-(5 / 100) : ℝ) :=
    Nat.floor_le (mul_nonneg hu0.le (by rw [e]; exact Real.rpow_nonneg hu0.le _))
  refine ⟨Nat.le_floor ?_, h2, ?_⟩
  · rw [e, Nat.cast_one]
    calc (1 : ℝ) ≤ u ^ (1 + -(5 / 1000000) : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
      _ = u * u ^ (-(5 / 1000000) : ℝ) := by rw [Real.rpow_add hu0, Real.rpow_one]
  · have h3 := h₀ u ((le_max_left _ _).trans hu)
    rw [e] at h2
    nlinarith

/-- A side at most `320(k_* + 3)` lies in the range of Lemma 20 [lem:annular], §41.1 [inw:35.1]. -/
private theorem lists_side {κ : ℝ} (hκ : 0 < κ) : ∃ u₀ : ℝ, 1 ≤ u₀ ∧ ∀ u : ℝ, u₀ ≤ u →
    320 * ((listCut u : ℝ) + 3) * (1 + Real.log u) ≤ κ * u := by
  obtain ⟨u₁, h1, H₁⟩ := lists_cut
  have e1 := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 5 / 1000000 by norm_num)).bound
    (show (0 : ℝ) < κ / 2560 by positivity)
  have e2 := (tendsto_rpow_atTop (show (0 : ℝ) < 5 / 1000000 by norm_num)).eventually_ge_atTop
    (2560 / κ)
  obtain ⟨u₂, H₂⟩ := Filter.eventually_atTop.1 (e1.and e2)
  refine ⟨max u₁ u₂, h1.trans (le_max_left _ _), fun u hu => ?_⟩
  have hu1 : 1 ≤ u := h1.trans ((le_max_left _ _).trans hu)
  have hu0 : 0 < u := by linarith
  obtain ⟨k1, k2, -⟩ := H₁ u ((le_max_left _ _).trans hu)
  obtain ⟨a1, a2⟩ := H₂ u ((le_max_right _ _).trans hu)
  obtain ⟨p, hp⟩ : ∃ p, p = u ^ (5 / 1000000 : ℝ) := ⟨_, rfl⟩
  have hp0 : 0 < p := hp ▸ Real.rpow_pos_of_pos hu0 _
  rw [← hp, div_le_iff₀ hκ] at a2
  rw [Real.norm_of_nonneg (Real.log_nonneg hu1), ← hp, Real.norm_of_nonneg hp0.le] at a1
  have e : scaleD u ^ (-(5 / 100) : ℝ) = p⁻¹ := by
    unfold scaleD
    rw [← Real.rpow_mul hu0.le, hp, ← Real.rpow_neg hu0.le]
    norm_num
  rw [e] at k2
  have k3 : (1 : ℝ) ≤ listCut u := by exact_mod_cast k1
  have h2 : 320 * ((listCut u : ℝ) + 3) ≤ 1280 * (u * p⁻¹) := by linarith
  have h3 : 1 + Real.log u ≤ κ / 1280 * p := by linarith
  calc 320 * ((listCut u : ℝ) + 3) * (1 + Real.log u)
      ≤ 1280 * (u * p⁻¹) * (κ / 1280 * p) :=
        mul_le_mul h2 h3 (by linarith [Real.log_nonneg hu1]) (by positivity)
    _ = κ * u := by field_simp

/-- The distance on the torus is symmetric. -/
private theorem lists_comm {l : ℕ} (x y : Site l) : torusDist x y = torusDist y x := by
  simp only [torusDist, cyclicDist, min_comm]

/-- The triangle inequality of the distance on the torus. -/
private theorem lists_tri {l : ℕ} [NeZero l] (x y z : Site l) :
    torusDist x z ≤ torusDist x y + torusDist y z :=
  Anderson2D.Return.transferSquares_torusDist_triangle x y z

/-! ### The annular event -/

/-- The native field at the node `k` in one chart is a measurable function of the history. -/
private theorem lists_meas {l n N : ℕ} [NeZero l] [NeZero N] {Ωs : Fin (n + 1) → Type}
    [∀ k, MeasurableSpace (Ωs k)] (g : GridNodes n) (γ w : ℝ) (n₀ k : ℕ) (c : Site l) :
    Measurable fun (ω : GridSpace (Site l) n Ωs) (x : Site N) =>
      nativeX g γ n₀ k ω (chartMap c x) / w := by
  have h1 : ∀ (m : ℕ) (y : Site l), Measurable fun ω : GridSpace (Site l) n Ωs =>
      gridX g γ m ω y := fun m y => by
    unfold gridX
    refine Finset.measurable_sum _ fun j _ => ?_
    split_ifs
    · fun_prop
    · exact measurable_const
  exact Measurable.of_eval fun x => ((h1 k _).sub (h1 n₀ _)).div_const _

/-- **The annular event at the late times**, §41.1 [inw:35.1] with Lemma 20 [lem:annular]: on
charts of scaled side between `160(k_* + 3)` and `320(k_* + 3)` the conclusions fail with
probability at most `e^{−cu}` per center, for every time `1 ≤ t ≤ T ≤ u`. -/
theorem late_charts_good : ∃ d₀ Ca c : ℝ, 0 < d₀ ∧ 0 < Ca ∧ 0 < c ∧ ∃ ε u₀ : ℝ, 0 < ε ∧
    ∀ (l n N : ℕ) [NeZero l] [NeZero N] (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (u T M dd h t : ℝ)
      (g : GridNodes n) (n₀ k : ℕ) (net : Finset (Site l)), u₀ ≤ u →
      NatScale ε l u h (4 - dd) T → EdgeGrid u T M dd h → dd ≤ d₀ → 1 ≤ T → T ≤ u → n₀ ≤ k →
      k ≤ n → physTime g h n₀ = 0 → physTime g h k = t → 1 ≤ t → t ≤ T →
      160 * ((listCut u : ℝ) + 3) ≤ annH u M * N → annH u M * N ≤ 320 * ((listCut u : ℝ) + 3) →
      N ≤ l →
      gridMeasure P {ω | ¬ ChartsGood N Ca u M dd net (nativeX g (1 / u) n₀ k ω)} ≤
        net.card * ENNReal.ofReal (Real.exp (-(c * u))) := by
  obtain ⟨d₀, C, κ, δ, c, u₁, hd₀, hC, hκ, hδ, hc, H⟩ := annular_event
  obtain ⟨u₂, h2, H₂⟩ := lists_side hκ
  refine ⟨min d₀ 1, C, c, lt_min hd₀ one_pos, hC, hc, 1, max u₁ u₂, one_pos, ?_⟩
  intro l n N _ _ Ωs _ P _ u T M dd h t g n₀ k net hu _ hg hdd hT _ hn hk h0 ht ht1 ht2 hN1 hN2 hNl
  have hu1 : 1 ≤ u := h2.trans ((le_max_right _ _).trans hu)
  have hu0 : 0 < u := by linarith
  have hdd1 : dd ≤ 1 := hdd.trans (min_le_right _ _)
  have hue : u = edgeU M (4 - dd) := by
    rw [edgeU, abs_of_nonneg (by linarith), sub_sub_cancel]
    exact hg.size
  have hkc : (0 : ℝ) ≤ listCut u := Nat.cast_nonneg _
  have hside : annH u M * N * (1 + Real.log u) ≤ κ * u :=
    (mul_le_mul_of_nonneg_right hN2 (by linarith [Real.log_nonneg hu1])).trans
      (H₂ u ((le_max_right _ _).trans hu))
  have hlaw := fun c => native_chart_law (N := N) hNl P hu0 hT hg g hn hk h0 ht ⟨ht1, ht2⟩ c
  obtain ⟨⟨hγ1, hγ2⟩, -⟩ := hlaw (0 : Site l)
  obtain ⟨G, hGc, hGp, hG⟩ := H N M dd (annH u M) u (annGam t T) hg.one_le hg.nonneg
    (hdd.trans (min_le_left _ _)) hue (by rw [annH]) ((le_max_left _ _).trans hu)
    (by linarith) hγ1 hγ2 hside
  have hw0 : 0 < annH u M := Real.sqrt_pos.2 (div_pos hu0 (by linarith [hg.one_le]))
  -- the noise is a positive multiple of the standard field, so the image of `G` is closed
  obtain ⟨s, hs⟩ : ∃ s, s = √(annGam t T) / (annH u M * √u) := ⟨_, rfl⟩
  have hs0 : s ≠ 0 := by
    rw [hs]
    exact (div_pos (Real.sqrt_pos.2 (by linarith)) (mul_pos hw0 (Real.sqrt_pos.2 hu0))).ne'
  have hnz : ∀ (X : Site N → ℝ) x, noiseZ (annH u M) u (annGam t T) X x = s * X x := fun X x => by
    rw [noiseZ, hs]; ring
  obtain ⟨A, hA⟩ : ∃ A : Set (Site N → ℝ), A = (fun Z x => s⁻¹ * Z x) ⁻¹' G := ⟨_, rfl⟩
  have hAc : MeasurableSet Aᶜ :=
    (hA ▸ hGc.preimage (by fun_prop) : IsClosed A).measurableSet.compl
  have hgood : ∀ Z ∈ A, ∃ Y : Site N → ℝ, AnnGood C (annH u M) u (dd / annH u M ^ 2) Y Z := by
    intro Z hZ
    rw [hA] at hZ
    obtain ⟨Y, -, hY⟩ := hG _ hZ
    have h1 := hY (fun _ => 0) (by
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero,
        mul_zero]
      positivity)
    have e : (fun x => noiseZ (annH u M) u (annGam t T) (fun x => s⁻¹ * Z x) x + 0) = Z :=
      funext fun x => by rw [hnz, mul_inv_cancel_left₀ hs0, add_zero]
    rw [e] at h1
    exact ⟨Y, h1⟩
  have hnoise : Measurable (noiseZ (N := N) (annH u M) u (annGam t T)) := by
    refine Measurable.of_eval fun x => ?_
    simp only [hnz]
    fun_prop
  -- one chart
  have hone : ∀ c' : Site l, gridMeasure P {ω | (fun x : Site N =>
      nativeX g (1 / u) n₀ k ω (chartMap c' x) / annH u M ^ 2) ∉ A} ≤
      ENNReal.ofReal (Real.exp (-(c * u))) := fun c' => by
    have h1 := congrArg (fun μ => μ Aᶜ) (hlaw c').2
    rw [Measure.map_apply (lists_meas g (1 / u) (annH u M ^ 2) n₀ k c') hAc,
      Measure.map_apply hnoise hAc] at h1
    have h2 : noiseZ (annH u M) u (annGam t T) ⁻¹' Aᶜ ⊆ Gᶜ := fun X hX hXG => by
      have e : (fun x => s⁻¹ * noiseZ (annH u M) u (annGam t T) X x) = X :=
        funext fun x => by rw [hnz, inv_mul_cancel_left₀ hs0]
      refine hX ?_
      rw [hA, Set.mem_preimage, e]
      exact hXG
    exact (le_of_eq h1).trans ((measure_mono h2).trans hGp)
  -- the union over the centers
  have hsub : {ω : GridSpace (Site l) n Ωs |
      ¬ ChartsGood N C u M dd net (nativeX g (1 / u) n₀ k ω)} ⊆
      ⋃ c' ∈ net, {ω | (fun x : Site N =>
        nativeX g (1 / u) n₀ k ω (chartMap c' x) / annH u M ^ 2) ∉ A} := fun ω hω => by
    by_contra hn
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_not] at hn
    exact hω fun c' hc' => hgood _ (hn c' hc')
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ?_)
  refine (Finset.sum_le_sum fun c' _ => hone c').trans (le_of_eq ?_)
  rw [Finset.sum_const, nsmul_eq_mul]

/-- **The late list**, §41.1 [inw:35.1]: the conclusion of `annulus_list` with a set `Λ` of
prescribed sites that is `ρ`-dense in scaled distance. The list `y` lies in `Λ`, has `|v| ≥ μ`,
avoids the two excluded sites `z, z'`, lies within `20(k + 2) + 5` of the center, and has the radial
separation `5|i − j| + 1 − 2ρ`. -/
theorem late_list {C : ℝ} (hC : 0 < C) : ∃ C₁ c : ℝ, 0 < C₁ ∧ 0 < c ∧ c ≤ 1 / 400 ∧
    ∀ (N : ℕ) [NeZero N] (h u m₀ A μ ρ : ℝ) (k n : ℕ) (Y Z : Site N → ℝ) (a z z' : Site N) (b : ℂ)
    (v f : Site N → ℂ) (Λ : Set (Site N)), AnnGood C h u m₀ Y Z → 0 < h → h ≤ 1 / 200 → 1 ≤ u →
    160 * ((k : ℝ) + 2) ≤ h * N →
    (∀ x, h * torusDist a x ≤ 20 * ((k : ℝ) + 2) + 4 →
      annPen h 1 m₀ Z v x = b * pointMass h z x + f x) →
    (∀ x, h * torusDist a x ≤ 20 * ((k : ℝ) + 2) + 4 → ‖v x‖ ≤ A) →
    √(ballSq h a (20 * ((k : ℝ) + 2) + 4) f) ≤ μ → 1 ≤ ‖v a‖ → 0 < μ →
    C₁ * u * (h * N) * Real.exp (60 * ((k : ℝ) + 2)) * μ ≤ 1 → 1 ≤ n → A ≤ 2 ^ n * μ → 0 < ρ →
    ρ * n ≤ c → (∀ x, ∃ y ∈ Λ, h * torusDist x y ≤ ρ) → ∃ y : Fin k → Site N,
      (∀ i, y i ∈ Λ ∧ μ ≤ ‖v (y i)‖ ∧ 2 ≤ h * torusDist z (y i) ∧ 2 ≤ h * torusDist z' (y i) ∧
        h * torusDist a (y i) ≤ 20 * ((k : ℝ) + 2) + 5) ∧
      ∀ i j : Fin k, i ≠ j →
        5 * |((i : ℕ) : ℝ) - (j : ℕ)| + 1 - 2 * ρ ≤ h * torusDist (y i) (y j) := by
  obtain ⟨C₁, c, hC₁, hc, hc4, H⟩ := annulus_list hC
  refine ⟨C₁, c, hC₁, hc, hc4, fun N _ h u m₀ A μ ρ k n Y Z a z z' b v f Λ hY hh hh2 hu hN heq hA hf
    hva hμ hsm hn hAn hρ hρn hΛ => ?_⟩
  obtain ⟨p, hp1, hp2, hp3⟩ := H N h u m₀ A μ ρ k n Y Z a z z' b v f hY hh hh2 hu hN heq hA hf hva
    hμ hsm hn hAn hρ hρn
  have hρ1 : ρ ≤ 1 := by
    have h1 := le_mul_of_one_le_right hρ.le (show (1 : ℝ) ≤ n by exact_mod_cast hn)
    linarith
  have tri : ∀ x y w : Site N, h * torusDist x w ≤ h * torusDist x y + h * torusDist y w :=
    fun x y w => by
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast lists_tri x y w) hh.le
  choose q hq1 hq2 using hΛ
  refine ⟨fun i => q (p i), fun i => ?_, fun i j hij => ?_⟩
  · obtain ⟨h1, h2, h3⟩ := hp2 i i.isLt (q (p i)) (hq2 _)
    exact ⟨hq1 _, h1, h2, h3, by linarith [tri a (p i) (q (p i)), hp1 i i.isLt, hq2 (p i)]⟩
  · have h1 := hp3 i i.isLt j j.isLt fun e => hij (Fin.ext e)
    have h2 := tri (p i) (q (p i)) (p j)
    have h3 := tri (q (p i)) (q (p j)) (p j)
    rw [lists_comm (q (p j)) (p j)] at h3
    linarith [hq2 (p i), hq2 (p j)]

/-- The point columns of a list of sites. -/
def siteCols {l k : ℕ} (y : Fin k → Site l) : Matrix (Site l) (Fin k) ℝ :=
  Matrix.of fun x i => if x = y i then 1 else 0

/-- **The rule of the late lists**, §41.1 [inw:35.1]: on every host the lists of `k_*` point columns
at distinct sites of the family `𝒞`, within the scaled distance `20(k_* + 2) + 6` of one site,
with the radial separation `(5|i − j| + 1)/2`; no test fails. The distances are at the mesh `h` of
the path, which is larger than the mesh `√(u/M)` of the charts. -/
def lateRule (κ : ℝ) (𝒞 : SiteFam) : ListRule where
  κ := κ
  fam := fun H l => {s | ∃ (y : Fin (listCut H.u) → Site l), s = ⟨listCut H.u, siteCols y⟩ ∧
    Function.Injective y ∧ (∃ c : Site l, ∀ i, y i ∈ 𝒞 H l ∧
      H.h * torusDist c (y i) ≤ 20 * ((listCut H.u : ℝ) + 2) + 6) ∧
    ∀ i j : Fin (listCut H.u), i ≠ j →
      (5 * |((i : ℕ) : ℝ) - (j : ℕ)| + 1) / 2 ≤ H.h * torusDist (y i) (y j)}
  bad := fun _ _ _ _ => ∅

/-- **The late rule is admissible**, §41.1 [inw:35.1] with §36.1 [inw:30.1]: for a family `𝒞`
with the density bound at `κ_𝒞` and `2κ_𝒞 + 1 ≤ κ`. -/
theorem lateRule_ok {κ κ𝒞 : ℝ} {𝒞 : SiteFam} (h𝒞 : 𝒞.Ok κ𝒞) (hκ𝒞 : 0 < κ𝒞)
    (hκ : 2 * κ𝒞 + 1 ≤ κ) : (lateRule κ 𝒞).Ok := by
  classical
  obtain ⟨u₁, h𝒞⟩ := h𝒞
  obtain ⟨u₂, h2, Hk⟩ := lists_cut
  have hκ1 : 1 ≤ κ := by linarith
  have hκe : (lateRule κ 𝒞).κ = κ := by simp only [lateRule]
  refine ⟨hκ1, max u₁ u₂, fun H l _ hu => ?_⟩
  have hu1 : 1 ≤ H.u := h2.trans ((le_max_right _ _).trans hu)
  have hu0 : 0 < H.u := by linarith
  obtain ⟨k1, k2, k3⟩ := Hk H.u ((le_max_right _ _).trans hu)
  have hh : 0 < H.h := Real.exp_pos _
  have hD1 : 1 ≤ scaleD H.u := Real.one_le_rpow hu1 (by norm_num)
  have hdd : ∀ (y : Fin (listCut H.u) → Site l) (c : Site l),
      (∀ i, H.h * torusDist c (y i) ≤ 20 * ((listCut H.u : ℝ) + 2) + 6) → ∀ i j,
        H.h * torusDist (y i) (y j) ≤ 40 * (listCut H.u : ℝ) + 92 := fun y c hc i j => by
    have h3 : (torusDist (y i) (y j) : ℝ) ≤ torusDist c (y i) + torusDist c (y j) := by
      have := lists_tri (y i) c (y j)
      rw [lists_comm (y i) c] at this
      exact_mod_cast this
    have h4 := mul_le_mul_of_nonneg_left h3 hh.le
    rw [mul_add] at h4
    linarith [hc i, hc j]
  refine ⟨?_, ?_, ?_, fun τ _ _ c => ⟨MeasurableSet.empty, ?_, fun X X' _ => Iff.rfl⟩⟩
  · rintro s ⟨y, rfl, -⟩
    refine ⟨k1, k2.trans ?_⟩
    rw [hκe]
    have h3 : scaleD H.u ^ (-(5 / 100) : ℝ) ≤ scaleD H.u ^ (-(4 / 100) : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hD1 (by norm_num)
    have h4 : H.u ≤ κ * H.u := le_mul_of_one_le_left hu0.le hκ1
    exact mul_le_mul h4 h3 (Real.rpow_nonneg (by linarith) _) (by linarith)
  · rintro s ⟨y, rfl, hinj, ⟨c, hc⟩, hsep⟩
    have e : ∀ x z : Site l, Anderson2D.torusDist x z = torusDist x z := fun x z => by
      simp only [torusDist, cyclicDist, Anderson2D.torusDist, Anderson2D.cyclicDist]
    refine ⟨fun x j => ?_, fun j => ?_, y, fun x j hx => ?_, fun i j => ⟨?_, ?_⟩⟩
    · change 0 ≤ if x = y j then (1 : ℝ) else 0
      split_ifs <;> norm_num
    · change ∑ x, (if x = y j then (1 : ℝ) else 0) = 1
      simp
    · have h3 : x = y j := by
        by_contra h; exact hx (ite_eq_right h)
      have h4 : torusDist (y j) (y j) = 0 := by simp [torusDist, cyclicDist]
      rw [h3, e, h4]; norm_num
    · rw [e, hκe]
      have h3 : κ⁻¹ * |((i : ℕ) : ℝ) - (j : ℕ)| ≤ |((i : ℕ) : ℝ) - (j : ℕ)| :=
        mul_le_of_le_one_left (abs_nonneg _) (inv_le_one_of_one_le₀ hκ1)
      have h5 : 0 ≤ H.h * (torusDist (y i) (y j) : ℝ) := by positivity
      by_cases hij : i = j
      · subst hij
        rw [sub_self, abs_zero, mul_zero]
        nlinarith
      · have h4 := hsep i j hij
        have h6 := abs_nonneg (((i : ℕ) : ℝ) - (j : ℕ))
        linarith
    · rw [e, hκe]
      have h3 := hdd y c (fun i => (hc i).2) i j
      have h4 : H.u ≤ κ * H.u := le_mul_of_one_le_left hu0.le hκ1
      linarith
  · intro ρ hρ x₀ k
    obtain ⟨X, hX⟩ : ∃ X : Set (Site l),
        X = {x ∈ 𝒞 H l | H.h * torusDist x x₀ ≤ H.u ^ (1 + ρ)} := ⟨_, rfl⟩
    have hXc : (X.toFinset.card : ℝ) ≤ H.u ^ (κ𝒞 * (1 + (1 + ρ))) := by
      rw [← Set.ncard_eq_toFinset_card', hX]
      exact h𝒞 H l ((le_max_left _ _).trans hu) (1 + ρ) (by linarith) x₀
    have hsub : {s ∈ (lateRule κ 𝒞).fam H l | s.1 = k ∧ s.Near H.h (H.u ^ ρ) x₀} ⊆
        (((Fintype.piFinset fun _ : Fin (listCut H.u) => X.toFinset).image
          fun y => (⟨listCut H.u, siteCols y⟩ : ListIx l) : Finset (ListIx l)) :
            Set (ListIx l)) := by
      rintro s ⟨⟨y, rfl, -, ⟨c, hc⟩, -⟩, -, x, j, hx, hxρ⟩
      refine Finset.mem_coe.2 (Finset.mem_image.2 ⟨y, Fintype.mem_piFinset.2 fun i => ?_, rfl⟩)
      have h3 : x = y j := by
        by_contra h; exact hx (ite_eq_right h)
      rw [Set.mem_toFinset, hX]
      refine ⟨(hc i).1, ?_⟩
      have h4 : (torusDist (y i) x₀ : ℝ) ≤ torusDist (y i) (y j) + torusDist (y j) x₀ := by
        exact_mod_cast lists_tri (y i) (y j) x₀
      have h5 := mul_le_mul_of_nonneg_left h4 hh.le
      rw [mul_add] at h5
      have h6 := hdd y c (fun i => (hc i).2) i j
      rw [h3] at hxρ
      have h7 : 1 ≤ H.u ^ ρ := Real.one_le_rpow hu1 hρ
      have h8 : H.u ^ (1 + ρ) = H.u * H.u ^ ρ := by rw [Real.rpow_add hu0, Real.rpow_one]
      have h9 : (0 : ℝ) ≤ listCut H.u := Nat.cast_nonneg _
      rw [h8]
      nlinarith
    refine ⟨(Finset.finite_toSet _).subset hsub, ?_⟩
    by_cases hk : listCut H.u = k
    swap
    · have h3 : {s ∈ (lateRule κ 𝒞).fam H l | s.1 = k ∧ s.Near H.h (H.u ^ ρ) x₀} = ∅ := by
        refine Set.eq_empty_of_forall_notMem ?_
        rintro s ⟨⟨y, rfl, -⟩, h, -⟩
        exact hk h
      rw [h3, Set.ncard_empty, Nat.cast_zero]
      exact (Real.exp_pos _).le
    have h3 := Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    rw [Set.ncard_coe_finset] at h3
    have h4 := h3.trans Finset.card_image_le
    rw [Fintype.card_piFinset_const] at h4
    have h5 : (({s ∈ (lateRule κ 𝒞).fam H l | s.1 = k ∧ s.Near H.h (H.u ^ ρ) x₀}.ncard : ℕ) : ℝ) ≤
        (X.toFinset.card : ℝ) ^ listCut H.u := by exact_mod_cast h4
    refine h5.trans ((pow_le_pow_left₀ (Nat.cast_nonneg _) hXc _).trans ?_)
    rw [Real.rpow_def_of_pos hu0, ← Real.exp_natCast_mul, hk]
    refine Real.exp_le_exp.2 ?_
    have hL : 0 ≤ Real.log H.u := Real.log_nonneg hu1
    have h6 : κ𝒞 * (1 + (1 + ρ)) ≤ κ * (1 + ρ) := by nlinarith
    have h7 : 0 ≤ (k : ℝ) * Real.log H.u := by positivity
    calc (k : ℝ) * (Real.log H.u * (κ𝒞 * (1 + (1 + ρ))))
        = κ𝒞 * (1 + (1 + ρ)) * (k * Real.log H.u) := by ring
      _ ≤ κ * (1 + ρ) * (k * Real.log H.u) := mul_le_mul_of_nonneg_right h6 h7
      _ = κ * (1 + ρ) * k * Real.log H.u := by ring
  · change stdGauss (Site l) ∅ ≤ _
    rw [measure_empty]; exact zero_le

end AndersonEdge
