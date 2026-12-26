module

public import AndersonEdge.Annular.HostChart
public import AndersonEdge.Annular.Lemma20
public import AndersonEdge.Annular.Lists
public import AndersonEdge.Common.FailColumn
public import AndersonEdge.Common.GramRun
public import AndersonEdge.Glue.Lists

/-!
# Charts at a component and the permitted lists

§25.5 [sub:common-path-5]: Lemma 20 [lem:annular] on deterministic charts of the physical lattice at
the time `t`, the fixed families of candidate sets, and the list of sets on which the column of a
failure is at least `e^{−ηt}`.
-/

@[expose] public section

open Matrix MeasureTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Spatial Anderson2D.Forest
open Anderson2D.Return
open AndersonEdge.Annular

noncomputable section

namespace AndersonEdge

/-- The mesh `√(u/M)` of the annular theorem; the mesh `h` of the physical path has
`h² = (u/M)/(1 − e^{−T})`, (15.4) [eq:dictionary]. -/
def annH (u M : ℝ) : ℝ := Real.sqrt (u / M)

/-- The variance factor `(1 − e^{−t})/(1 − e^{−T})` of the native field at the time `t`,
§25.5 [sub:common-path-5]. -/
def annGam (t T : ℝ) : ℝ := (1 - Real.exp (-t)) / (1 - Real.exp (-T))

/-- The conclusions of Lemma 20 [lem:annular] on the charts of side `N` with centers in `net`, for
the native potential `Z`, §25.5 [sub:common-path-5]. -/
def ChartsGood {l : ℕ} [NeZero l] (N : ℕ) [NeZero N] (Ca u M dd : ℝ) (net : Finset (Site l))
    (Z : Site l → ℝ) : Prop :=
  ∀ c ∈ net, ∃ Y : Site N → ℝ, AnnGood Ca (annH u M) u (dd / annH u M ^ 2) Y
    fun x => Z (chartMap c x) / annH u M ^ 2

/-! ### The chart event -/

section Closed

variable {N : ℕ} [NeZero N]

/-- The second norm on a ball depends continuously on the function. -/
private theorem hostCharts_ballSq (h r : ℝ) (a : Site N) :
    Continuous fun f : Site N → ℂ => ballSq h a r f := by
  unfold ballSq
  fun_prop

/-- The gradient on a ball depends continuously on the function. -/
private theorem hostCharts_ballGrad (h r : ℝ) (a : Site N) :
    Continuous fun f : Site N → ℂ => ballGrad h a r f := by
  unfold ballGrad
  fun_prop

/-- The conclusions of Lemma 20 [lem:annular] for a gauge and a potential are a closed condition on
the pair. -/
private theorem hostCharts_annGood_closed (C h u m₀ : ℝ) :
    IsClosed {p : (Site N → ℝ) × (Site N → ℝ) | AnnGood C h u m₀ p.1 p.2} := by
  refine IsSeqClosed.isClosed fun p q hp hq => ?_
  obtain ⟨Y, Z⟩ := q
  have hY : Filter.Tendsto (fun n => (p n).1) Filter.atTop (nhds Y) := hq.fst_nhds
  have hZ : Filter.Tendsto (fun n => (p n).2) Filter.atTop (nhds Z) := hq.snd_nhds
  have hYx : ∀ x, Filter.Tendsto (fun n => (p n).1 x) Filter.atTop (nhds (Y x)) :=
    fun x => (tendsto_pi_nhds.1 hY) x
  have hZx : ∀ x, Filter.Tendsto (fun n => (p n).2 x) Filter.atTop (nhds (Z x)) :=
    fun x => (tendsto_pi_nhds.1 hZ) x
  -- the source that corrects the change of the potential
  obtain ⟨F, hF⟩ : ∃ F : ℕ → (Site N → ℂ) → (Site N → ℂ) → Site N → ℂ, ∀ n v f x,
      F n v f x = f x - (((p n).2 x - Z x : ℝ) : ℂ) * v x := ⟨fun n v f x => _, fun _ _ _ _ => rfl⟩
  have hFt : ∀ v f, Filter.Tendsto (fun n => F n v f) Filter.atTop (nhds f) := fun v f => by
    refine tendsto_pi_nhds.2 fun x => ?_
    simp only [hF]
    have h1 : Filter.Tendsto (fun n => (((p n).2 x - Z x : ℝ) : ℂ)) Filter.atTop
        (nhds ((0 : ℝ) : ℂ)) :=
      (Complex.continuous_ofReal.tendsto _).comp (by simpa using (hZx x).sub_const (Z x))
    have h2 := (h1.mul_const (v x)).const_sub (f x)
    simpa using h2
  have hpen : ∀ n v f x b, annPen h 1 m₀ Z v x = b + f x →
      annPen h 1 m₀ (p n).2 v x = b + F n v f x := fun n v f x b e => by
    rw [hF, add_sub_assoc', ← e]
    simp only [annPen]
    push_cast
    ring
  have hdata : ∀ s x v f, Filter.Tendsto (fun n => C * dataNorm h s x v (F n v f)) Filter.atTop
      (nhds (C * dataNorm h s x v f)) := fun s x v f => by
    unfold dataNorm
    exact ((((((hostCharts_ballSq h (2 * s) x).tendsto f).comp (hFt v f)).sqrt).const_mul
      s).const_add _).const_mul C
  have hring : ∀ a r v f, Filter.Tendsto (fun n => ringNorm h a r v (F n v f)) Filter.atTop
      (nhds (ringNorm h a r v f)) := fun a r v f => by
    unfold ringNorm
    exact (((hostCharts_ballSq h (r + 4) a).tendsto f).comp (hFt v f)).sqrt.const_add _
  constructor
  · exact fun x => le_of_tendsto' (hYx x).abs fun n => (hp n).sup x
  · exact fun x y => le_of_tendsto' ((hYx x).sub (hYx y)).abs fun n => (hp n).holder x y
  · intro a
    have hc : Continuous fun Y : Site N → ℝ => h ^ 2 * ∑ x with h * torusDist a x ≤ 1,
        (((Y (x + (1, 0)) - Y x) / h) ^ 4 + ((Y (x + (0, 1)) - Y x) / h) ^ 4) := by fun_prop
    exact le_of_tendsto' ((hc.tendsto Y).comp hY) fun n => (hp n).grad a
  · intro x s v f h1 h2 hv
    have hn : ∀ n, InteriorOK C h s x (p n).1 v (F n v f) := fun n =>
      (hp n).interior x s v _ h1 h2 fun y hy => by
        have := hpen n v f y 0 (by rw [zero_add]; exact hv y hy)
        rwa [zero_add] at this
    refine ⟨fun y hy => ?_, fun y y' hy hy' => ?_, ?_, ?_⟩
    · exact ge_of_tendsto' (hdata s x v f) fun n => (hn n).sup y hy
    · exact ge_of_tendsto' ((hdata s x v f).mul_const _) fun n => (hn n).holder y y' hy hy'
    · have hU : Filter.Tendsto (fun n => unGauge (p n).1 v) Filter.atTop (nhds (unGauge Y v)) := by
        refine tendsto_pi_nhds.2 fun y => ?_
        have hc : Continuous fun r : ℝ => (Real.exp (-r) : ℂ) * v y := by fun_prop
        exact (hc.tendsto _).comp (hYx y)
      exact le_of_tendsto_of_tendsto' (((hostCharts_ballGrad h s x).tendsto _).comp hU)
        ((hdata s x v f).pow 2) fun n => (hn n).grad
    · exact ge_of_tendsto' ((hdata s x v f).pow 2) fun n => (hn n).grad'
  · intro a z r b v f h1 h2 h3 hv
    exact ge_of_tendsto' ((hring a r v f).const_mul _) fun n =>
      (hp n).source a z r b v _ h1 h2 h3 fun x hx => hpen n v f x _ (hv x hx)
  · intro a z r b v f h1 h2 h3 hv
    exact ge_of_tendsto' ((hring a r v f).const_mul _) fun n =>
      (hp n).value a z r b v _ h1 h2 h3 fun x hx => hpen n v f x _ (hv x hx)

/-- The potentials with a gauge as in Lemma 20 [lem:annular] form a closed set, because the gauge
ranges over a compact set. -/
private theorem hostCharts_exists_closed (C h u m₀ : ℝ) :
    IsClosed {Z : Site N → ℝ | ∃ Y, AnnGood C h u m₀ Y Z} := by
  obtain ⟨K, hK⟩ : ∃ K : Set (Site N → ℝ), K = Set.univ.pi fun _ => Set.Icc (-1 : ℝ) 1 := ⟨_, rfl⟩
  have hKc : IsCompact K := hK ▸ isCompact_univ_pi fun _ => isCompact_Icc
  have : CompactSpace K := isCompact_iff_compactSpace.1 hKc
  have h1 : IsClosed {p : K × (Site N → ℝ) | AnnGood C h u m₀ p.1.val p.2} :=
    (hostCharts_annGood_closed C h u m₀).preimage
      ((continuous_subtypeVal.comp continuous_fst).prodMk continuous_snd)
  have h2 := isClosedMap_snd_of_compactSpace _ h1
  convert h2 using 1
  ext Z
  constructor
  · rintro ⟨Y, hY⟩
    exact ⟨(⟨Y, by rw [hK]; exact fun x _ => abs_le.1 (hY.sup x)⟩, Z), hY, rfl⟩
  · rintro ⟨⟨Y, Z'⟩, hY, rfl⟩
    exact ⟨Y.val, hY⟩

end Closed

/-- The chart event is closed: the gauge ranges over a compact set, §25.5 [sub:common-path-5]. -/
theorem chartsGood_closed {l N : ℕ} [NeZero l] [NeZero N] {Ca u M dd : ℝ} (hCa : 0 < Ca)
    (hu : 0 < u) (hM : 0 < M) (net : Finset (Site l)) :
    IsClosed {Z : Site l → ℝ | ChartsGood N Ca u M dd net Z} := by
  have _ := hCa
  have _ := hu
  have _ := hM
  have e : {Z : Site l → ℝ | ChartsGood N Ca u M dd net Z} = ⋂ c ∈ net,
      (fun (Z : Site l → ℝ) (x : Site N) => Z (chartMap c x) / annH u M ^ 2) ⁻¹'
        {Z | ∃ Y, AnnGood Ca (annH u M) u (dd / annH u M ^ 2) Y Z} := by
    ext Z
    simp [ChartsGood]
  rw [e]
  exact isClosed_biInter fun c _ => (hostCharts_exists_closed _ _ _ _).preimage (by fun_prop)

/-- The mesh `√(u/M)` and the mesh `h` of the physical path, (15.4) [eq:dictionary]:
`√(u/M) ≤ h`, and `h ≤ (5/4)√(u/M)` for `T ≥ 2`. -/
private theorem hostCharts_mesh {u T M dd h : ℝ} (hu : 0 < u) (hT : 1 ≤ T)
    (hg : EdgeGrid u T M dd h) : 0 < annH u M ∧ annH u M ^ 2 = u / M ∧ 0 < h ∧
      h ^ 2 * (1 - Real.exp (-T)) = annH u M ^ 2 ∧ annH u M ≤ h ∧
      (2 ≤ T → h ≤ 5 / 4 * annH u M) := by
  have hM0 : 0 < M := by linarith [hg.one_le]
  have hq : 0 < 1 - Real.exp (-T) := by
    have := Real.exp_lt_one_iff.2 (by linarith : -T < 0)
    linarith
  have huγ : 0 < u * edgeVar M T := mul_pos hu (one_div_pos.2 (mul_pos hM0 hq))
  have hh0 : 0 < h := hg.mesh ▸ Real.exp_pos _
  have hsq : h ^ 2 = u / (M * (1 - Real.exp (-T))) := by
    rw [hg.mesh, ← Real.exp_natCast_mul, edgeLog,
      show ((2 : ℕ) : ℝ) * -(-Real.log (u * edgeVar M T) / 2) = Real.log (u * edgeVar M T) by
        push_cast; ring, Real.exp_log huγ, edgeVar, mul_one_div]
  have hw : annH u M ^ 2 = u / M := Real.sq_sqrt (by positivity)
  have hw0 : 0 < annH u M := Real.sqrt_pos.2 (by positivity)
  have e : h ^ 2 * (1 - Real.exp (-T)) = annH u M ^ 2 := by
    rw [hsq, hw]
    field_simp
  refine ⟨hw0, hw, hh0, e, ?_, fun hT2 => ?_⟩
  · refine (pow_le_pow_iff_left₀ hw0.le hh0.le two_ne_zero).1 ?_
    rw [← e]
    have := Real.exp_pos (-T)
    nlinarith [sq_nonneg h]
  · refine (pow_le_pow_iff_left₀ hh0.le (by positivity) two_ne_zero).1 ?_
    rw [mul_pow, ← e]
    have h1 : Real.exp (-T) ≤ 9 / 25 := by
      have h2 : Real.exp (-T) ≤ Real.exp (-1) * Real.exp (-1) := by
        rw [← Real.exp_add]
        exact Real.exp_le_exp.2 (by linarith)
      have h3 := Real.exp_neg_one_lt_d9
      have h4 := Real.exp_pos (-1)
      nlinarith
    nlinarith [sq_nonneg h]

/-- The native field at the node `k` in one chart is a measurable function of the history. -/
private theorem hostCharts_meas {l n N : ℕ} [NeZero l] [NeZero N] {Ωs : Fin (n + 1) → Type}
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

/-- The native field at the time `t` on a chart has the law of Lemma 20 [lem:annular] with the
variance factor `(1 − e^{−t})/(1 − e^{−T}) ∈ [1/2, 2]`, §25.5 [sub:common-path-5]. -/
theorem native_chart_law {l n N : ℕ} [NeZero l] [NeZero N] (hNl : N ≤ l)
    {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)] (P : ∀ k, Measure (Ωs k))
    [∀ k, IsProbabilityMeasure (P k)] {u M T dd h t : ℝ} (hu : 0 < u) (hT : 1 ≤ T)
    (hg : EdgeGrid u T M dd h) (g : GridNodes n) {n₀ k : ℕ} (hn : n₀ ≤ k) (hk : k ≤ n)
    (h0 : physTime g h n₀ = 0) (ht : physTime g h k = t) (h1 : 1 ≤ t ∧ t ≤ T) (c : Site l) :
    (1 / 2 ≤ annGam t T ∧ annGam t T ≤ 2) ∧
    (gridMeasure P).map (fun ω (x : Site N) =>
        nativeX g (1 / u) n₀ k ω (chartMap c x) / annH u M ^ 2) =
      (noiseLaw N).map (noiseZ (annH u M) u (annGam t T)) := by
  have hM0 : 0 < M := by linarith [hg.one_le]
  obtain ⟨hw0, hw, hh0, he, -, -⟩ := hostCharts_mesh hu hT hg
  have hq : 0 < 1 - Real.exp (-T) := by
    have := Real.exp_lt_one_iff.2 (by linarith : -T < 0)
    linarith
  have hqt : 1 / 2 ≤ 1 - Real.exp (-t) := by
    have h2 : Real.exp (-t) ≤ Real.exp (-1) := Real.exp_le_exp.2 (by linarith)
    have := Real.exp_neg_one_lt_d9
    linarith
  have hle : 1 - Real.exp (-t) ≤ 1 - Real.exp (-T) := by
    have : Real.exp (-T) ≤ Real.exp (-t) := Real.exp_le_exp.2 (by linarith)
    linarith
  have hq1 : 1 - Real.exp (-T) ≤ 1 := by linarith [Real.exp_pos (-T)]
  have hγ0 : 1 / 2 ≤ annGam t T := by
    unfold annGam
    rw [le_div_iff₀ hq]
    linarith
  refine ⟨⟨hγ0, ?_⟩, ?_⟩
  · unfold annGam
    rw [div_le_iff₀ hq]
    linarith
  -- the variance of the increment
  have hk' : k < n + 1 := by omega
  have hn' : n₀ < n + 1 := by omega
  have t1 : g.time ⟨n₀, hn'⟩ = -(2 * Real.log h) := by
    have : gridTime g n₀ = g.time ⟨n₀, hn'⟩ := by
      unfold gridTime
      simp only [min_eq_left (hn.trans hk)]
    rw [← this]
    unfold physTime at h0
    linarith
  have t2 : g.time ⟨k, hk'⟩ = t - 2 * Real.log h := by
    have : gridTime g k = g.time ⟨k, hk'⟩ := by
      unfold gridTime
      simp only [min_eq_left hk]
    rw [← this]
    unfold physTime at ht
    linarith
  have hlog : Real.exp (2 * Real.log h) = h ^ 2 := by
    rw [two_mul, Real.exp_add, Real.exp_log hh0, sq]
  have hvar : remVar (1 / u) (g.time ⟨n₀, hn'⟩) - remVar (1 / u) (g.time ⟨k, hk'⟩) =
      annGam t T / M := by
    unfold remVar annGam
    rw [t1, t2, neg_neg, neg_sub, sub_eq_add_neg (2 * Real.log h) t, Real.exp_add, hlog]
    rw [hw] at he
    field_simp at he ⊢
    linear_combination he
  have hv0 : 0 ≤ annGam t T / M := div_nonneg (by linarith) hM0.le
  have hinc := (gridX_increment (ι := Site l) P g (γ := 1 / u) (by positivity) ⟨n₀, hn'⟩ ⟨k, hk'⟩
    hn).2
  rw [hvar] at hinc
  have hstd : (noiseLaw l).map (fun X x => Real.sqrt (annGam t T / M) * X x) =
      Measure.pi fun _ : Site l => ProbabilityTheory.gaussianReal 0 (annGam t T / M).toNNReal := by
    unfold noiseLaw
    refine (Measure.pi_map_pi (μ := fun _ : Site l => ProbabilityTheory.gaussianReal 0 1)
      (f := fun _ y => Real.sqrt (annGam t T / M) * y) fun _ => by fun_prop).trans ?_
    refine congrArg Measure.pi (funext fun _ => ?_)
    rw [ProbabilityTheory.gaussianReal_map_const_mul, mul_zero, mul_one]
    refine congrArg _ (NNReal.eq ?_)
    rw [Real.coe_toNNReal _ hv0]
    exact Real.sq_sqrt hv0
  have hinc' : Measurable fun (ω : GridSpace (Site l) n Ωs) (x : Site l) =>
      gridX g (1 / u) k ω x - gridX g (1 / u) n₀ ω x := by
    have h1 : ∀ (m : ℕ) (y : Site l), Measurable fun ω : GridSpace (Site l) n Ωs =>
        gridX g (1 / u) m ω y := fun m y => by
      unfold gridX
      refine Finset.measurable_sum _ fun j _ => ?_
      split_ifs
      · fun_prop
      · exact measurable_const
    exact Measurable.of_eval fun x => (h1 k _).sub (h1 n₀ _)
  have hF : Measurable fun (Z : Site l → ℝ) (x : Site N) => Z (chartMap c x) / annH u M ^ 2 := by
    fun_prop
  have hG : Measurable fun (X : Site N → ℝ) (x : Site N) =>
      Real.sqrt (annGam t T / M) * X x / annH u M ^ 2 := by fun_prop
  calc (gridMeasure P).map (fun ω (x : Site N) =>
        nativeX g (1 / u) n₀ k ω (chartMap c x) / annH u M ^ 2)
      = ((gridMeasure P).map fun ω (x : Site l) =>
          gridX g (1 / u) k ω x - gridX g (1 / u) n₀ ω x).map
          fun (Z : Site l → ℝ) (x : Site N) => Z (chartMap c x) / annH u M ^ 2 := by
        rw [Measure.map_map hF hinc']
        rfl
    _ = ((noiseLaw l).map (fun X x => Real.sqrt (annGam t T / M) * X x)).map
          fun (Z : Site l → ℝ) (x : Site N) => Z (chartMap c x) / annH u M ^ 2 := by
        rw [hstd]
        exact congrArg (Measure.map _) hinc
    _ = ((noiseLaw l).map fun (X : Site l → ℝ) (x : Site N) => X (chartMap c x)).map
          fun (X : Site N → ℝ) (x : Site N) =>
            Real.sqrt (annGam t T / M) * X x / annH u M ^ 2 := by
        rw [Measure.map_map hF (by fun_prop), Measure.map_map hG (by fun_prop)]
        rfl
    _ = (noiseLaw N).map fun (X : Site N → ℝ) (x : Site N) =>
            Real.sqrt (annGam t T / M) * X x / annH u M ^ 2 := by
        rw [(chartMap_law hNl c).map_eq]
    _ = _ := by
        refine congrArg (fun F => Measure.map F (noiseLaw N)) (funext fun X => funext fun x => ?_)
        have hs : Real.sqrt u = annH u M * Real.sqrt M := by
          unfold annH
          rw [← Real.sqrt_mul (by positivity), div_mul_cancel₀ _ hM0.ne']
        have hsM : Real.sqrt M ≠ 0 := (Real.sqrt_pos.2 hM0).ne'
        rw [noiseZ, hs, Real.sqrt_div (by linarith)]
        field_simp

/-- The chart event of §25.5 [sub:common-path-5], paid unconditionally: `e^{O(T)}` charts at the
cost `e^{−cu}` each. -/
theorem charts_good : ∃ d₀ Ca : ℝ, 0 < d₀ ∧ 0 < Ca ∧ ∀ a : ℝ, ∃ ε : ℝ, 0 < ε ∧
    ∀ (l n N : ℕ) [NeZero l] [NeZero N] (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (u M dd h t : ℝ)
      (g : GridNodes n) (n₀ k : ℕ) (net : Finset (Site l)),
      NatScale ε l u h (4 - dd) (upT u) → EdgeGrid u (upT u) M dd h → dd ≤ d₀ → n₀ ≤ k → k ≤ n →
      physTime g h n₀ = 0 → physTime g h k = t → u ^ (0.00016 : ℝ) ≤ t → t ≤ upT u →
      5 * t ≤ annH u M * N → annH u M * N ≤ 8 * t → (net.card : ℝ) ≤ Real.exp (14 * upT u) →
      gridMeasure P {ω | ¬ ChartsGood N Ca u M dd net (nativeX g (1 / u) n₀ k ω)} ≤
        ENNReal.ofReal (Real.exp (-(a * upT u))) := by
  obtain ⟨d₀, C, δ, c, hd₀, hC, hδ, hc, H⟩ := annular_range
  refine ⟨min d₀ 1, C, lt_min hd₀ one_pos, hC, fun a => ?_⟩
  obtain ⟨u₀, H⟩ := H 256
  obtain ⟨U, hU⟩ := Filter.eventually_atTop.1
    ((tendsto_rpow_atTop (show (0 : ℝ) < 0.00016 by norm_num)).eventually_ge_atTop (2 : ℝ))
  obtain ⟨V, hV⟩ : ∃ V, V = max (max u₀ U) 1 := ⟨_, rfl⟩
  have hV1 : 1 ≤ V := hV ▸ le_max_right _ _
  have ha0 : 0 ≤ |a| := abs_nonneg a
  refine ⟨min (c / (14 + |a|)) (1 / V), lt_min (by positivity) (by positivity), ?_⟩
  intro l n N _ _ Ωs _ P _ u M dd h t g n₀ k net hs hg hdd hn hk h0 ht ht1 ht2 hN1 hN2 hcard
  have hε : 0 < min (c / (14 + |a|)) (1 / V) := lt_min (by positivity) (by positivity)
  have hVu : V ≤ u := by
    refine le_trans ?_ hs.large
    rw [le_div_iff₀ hε]
    calc V * min (c / (14 + |a|)) (1 / V) ≤ V * (1 / V) := by gcongr; exact min_le_right _ _
      _ = 1 := by field_simp
  have hu1 : 1 ≤ u := hV1.trans hVu
  have hu0 : 0 < u := by linarith
  have hT32 : 32 ≤ upT u := by
    unfold upT
    linarith [Real.one_le_rpow hu1 (show (0 : ℝ) ≤ 0.9 by norm_num)]
  have hUu : U ≤ u := ((le_max_right u₀ U).trans (hV ▸ le_max_left _ _)).trans hVu
  have ht' : 2 ≤ t := (hU u hUu).trans ht1
  obtain ⟨hw0, hw, hh0, -, hwh, hhw⟩ := hostCharts_mesh hu0 (by linarith) hg
  have hhw := hhw (by linarith)
  have hNl : N ≤ l := by
    have h1 := Real.add_one_le_exp (4 * upT u)
    have h2 : (8 : ℝ) * upT u * (5 / 4) ≤ Real.exp (4 * upT u) := by
      have h3 : 1 + 4 * upT u + (4 * upT u) ^ 2 / 2 ≤ Real.exp (4 * upT u) :=
        Real.quadratic_le_exp_of_nonneg (by linarith)
      nlinarith
    have h3 : annH u M * N ≤ annH u M * l := by
      have h4 : h * l ≤ 5 / 4 * annH u M * l := by gcongr
      linarith [hs.side.1]
    exact_mod_cast le_of_mul_le_mul_left h3 hw0
  have hdd1 : dd ≤ 1 := hdd.trans (min_le_right _ _)
  have hue : u = edgeU M (4 - dd) := by
    rw [edgeU, abs_of_nonneg (by linarith), sub_sub_cancel]
    exact hg.size
  have hlaw := fun c => native_chart_law (N := N) hNl P hu0 (by linarith) hg g hn hk h0 ht
    ⟨by linarith, ht2⟩ c
  obtain ⟨⟨hγ1, hγ2⟩, -⟩ := hlaw 0
  obtain ⟨G, hGc, hGp, hG⟩ := H N M dd (annH u M) u (annGam t (upT u)) hg.one_le hg.nonneg
    (hdd.trans (min_le_left _ _)) hue rfl
    (((le_max_left u₀ U).trans (hV ▸ le_max_left _ _)).trans hVu) (by linarith) hγ1 hγ2 (by
      unfold upT at ht2
      linarith)
  obtain ⟨A, hA⟩ : ∃ A : Set (Site N → ℝ),
      A = {Z | ∃ Y, AnnGood C (annH u M) u (dd / annH u M ^ 2) Y Z} := ⟨_, rfl⟩
  have hAc : IsClosed A := hA ▸ hostCharts_exists_closed _ _ _ _
  have hnoise : Measurable (noiseZ (N := N) (annH u M) u (annGam t (upT u))) := by
    refine Measurable.of_eval fun x => ?_
    unfold noiseZ
    fun_prop
  -- one chart
  have hone : ∀ c' : Site l, gridMeasure P {ω | (fun x : Site N =>
      nativeX g (1 / u) n₀ k ω (chartMap c' x) / annH u M ^ 2) ∉ A} ≤
      ENNReal.ofReal (Real.exp (-(c * u))) := fun c' => by
    have h1 := congrArg (fun μ => μ Aᶜ) (hlaw c').2
    rw [Measure.map_apply (hostCharts_meas g (1 / u) (annH u M ^ 2) n₀ k c')
      hAc.measurableSet.compl, Measure.map_apply hnoise hAc.measurableSet.compl] at h1
    refine (le_of_eq h1).trans ((measure_mono fun X hX => ?_).trans hGp)
    intro hXG
    refine hX ?_
    obtain ⟨Y, -, hY⟩ := hG X hXG
    have h2 := hY 0 (by
      simp only [Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        Finset.sum_const_zero, mul_zero]
      positivity)
    simp only [Pi.zero_apply, add_zero] at h2
    rw [hA]
    exact ⟨Y, h2⟩
  have hsub : {ω : GridSpace (Site l) n Ωs |
      ¬ ChartsGood N C u M dd net (nativeX g (1 / u) n₀ k ω)} ⊆
      ⋃ c' ∈ net, {ω | (fun x : Site N =>
        nativeX g (1 / u) n₀ k ω (chartMap c' x) / annH u M ^ 2) ∉ A} := by
    intro ω hω
    have h1 : ∃ c' ∈ net, ¬ ∃ Y : Site N → ℝ, AnnGood C (annH u M) u (dd / annH u M ^ 2) Y
        fun x => nativeX g (1 / u) n₀ k ω (chartMap c' x) / annH u M ^ 2 := by
      by_contra h
      push Not at h
      exact hω h
    obtain ⟨c', hc', h2⟩ := h1
    refine Set.mem_iUnion₂.2 ⟨c', hc', ?_⟩
    rw [hA]
    exact h2
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ?_)
  refine (Finset.sum_le_sum fun c' _ => hone c').trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  calc (net.card : ℝ) * Real.exp (-(c * u)) ≤ Real.exp (14 * upT u) * Real.exp (-(c * u)) := by
        gcongr
    _ = Real.exp (14 * upT u - c * u) := by rw [← Real.exp_add]; ring_nf
    _ ≤ Real.exp (-(a * upT u)) := by
        refine Real.exp_le_exp.2 ?_
        have h1 : upT u ≤ c / (14 + |a|) * u :=
          hs.clock.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hu0.le)
        have h2 : (14 + |a|) * upT u ≤ c * u := by
          refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans (le_of_eq ?_)
          field_simp
        have h3 : a * upT u ≤ |a| * upT u := by gcongr; exact le_abs_self a
        linarith

/-- The deterministic families of §25.5 [sub:common-path-5] at the time `t`: centers `net` at scaled
distance at most `1/2` from every site, and for each center `c` a family `𝒬 c` of at most `Ct⁴`
unions of cells of scaled area at least `1/(Ct²)` that covers the ball of radius `3t` at the scale
`c_ρ/t` and lies in the ball of radius `3t + 1`. -/
structure ChartFam {l : ℕ} [NeZero l] (C cρ h t : ℝ) (cell : Site l → ℕ) (net : Finset (Site l))
    (𝒬 : Site l → Finset (Finset (Site l))) : Prop where
  /-- The number of centers in a ball. -/
  count : ∀ (x : Site l) (r : ℝ), 1 ≤ r →
    (Nat.card {c // c ∈ net ∧ h * torusDist x c ≤ r} : ℝ) ≤ C * r ^ 2
  /-- The centers are dense. -/
  dense : ∀ x, ∃ c ∈ net, h * torusDist c x ≤ 1 / 2
  /-- The number of sets of one center. -/
  card : ∀ c, ((𝒬 c).card : ℝ) ≤ C * t ^ 4
  /-- The sets are unions of cells of scaled area at least `1/(Ct²)`. -/
  mass : ∀ c, ∀ Q ∈ 𝒬 c, 1 / (C * t ^ 2) ≤ h ^ 2 * Q.card ∧ ∀ x ∈ Q, ∀ y, cell x = cell y → y ∈ Q
  /-- The covering. -/
  cover : ∀ c y, h * torusDist c y ≤ 3 * t → ∃ Q ∈ 𝒬 c, y ∈ Q ∧
    ∀ x ∈ Q, h * torusDist y x ≤ cρ / t
  /-- The sets lie near the center. -/
  near : ∀ c, ∀ Q ∈ 𝒬 c, ∀ x ∈ Q, h * torusDist c x ≤ 3 * t + 1

/-! ### Distances and balls on the torus -/

section Torus

variable {N : ℕ} [NeZero N]

/-- The cyclic distance is the size of the centred difference. -/
private theorem hostCharts_cyc_eq (x y : ZMod N) : cyclicDist x y = (x - y).valMinAbs.natAbs := by
  rw [cyclicDist, ZMod.valMinAbs_natAbs_eq_min, ← neg_sub x y, ZMod.neg_val]
  split_ifs with h
  · simp [h]
  · rfl

/-- The triangle inequality of the cyclic distance. -/
private theorem hostCharts_cyc_tri (a b c : ZMod N) :
    cyclicDist a c ≤ cyclicDist a b + cyclicDist b c := by
  simp only [hostCharts_cyc_eq]
  have h := ZMod.natAbs_valMinAbs_add_le (a - b) (b - c)
  rw [sub_add_sub_cancel] at h
  exact h.trans (Int.natAbs_add_le _ _)

/-- The triangle inequality at mesh `h`. -/
private theorem hostCharts_tri {h : ℝ} (hh : 0 ≤ h) (x y z : Site N) :
    h * torusDist x z ≤ h * torusDist x y + h * torusDist y z := by
  have h1 : torusDist x z ≤ torusDist x y + torusDist y z :=
    max_le ((hostCharts_cyc_tri x.1 y.1 z.1).trans (add_le_add (le_max_left _ _) (le_max_left _ _)))
      ((hostCharts_cyc_tri x.2 y.2 z.2).trans (add_le_add (le_max_right _ _) (le_max_right _ _)))
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast h1) hh

omit [NeZero N] in
/-- The max distance is symmetric. -/
private theorem hostCharts_dist_comm (x y : Site N) : torusDist x y = torusDist y x := by
  simp only [torusDist, cyclicDist, min_comm]

omit [NeZero N] in
/-- A site is at distance zero from itself. -/
private theorem hostCharts_dist_self (x : Site N) : torusDist x x = 0 := by
  simp [torusDist, cyclicDist]

omit [NeZero N] in
/-- A step of `m` to either side has cyclic length at most `m`. -/
private theorem hostCharts_cyc_step (s : ZMod N) (m : ℕ) :
    cyclicDist s (s + (m : ZMod N)) ≤ m ∧ cyclicDist s (s - (m : ZMod N)) ≤ m := by
  have h : (m : ZMod N).val ≤ m := by
    rw [ZMod.val_natCast]
    exact Nat.mod_le _ _
  constructor
  · refine (min_le_right _ _).trans ?_
    rwa [add_sub_cancel_left]
  · refine (min_le_left _ _).trans ?_
    rwa [sub_sub_cancel]

/-- A cyclic ball of `J` bonds has at most `2J + 1` residues. -/
private theorem hostCharts_arc_le (s : ZMod N) (J : ℕ) :
    (Finset.univ.filter fun t : ZMod N => cyclicDist s t ≤ J).card ≤ 2 * J + 1 := by
  have hsub : (Finset.univ.filter fun t : ZMod N => cyclicDist s t ≤ J) ⊆
      (Finset.range (2 * J + 1)).image fun k : ℕ => s - (J : ZMod N) + (k : ZMod N) := by
    intro t ht
    have hd := (Finset.mem_filter.1 ht).2
    rw [hostCharts_cyc_eq] at hd
    obtain ⟨m, hm⟩ : ∃ m : ℤ, (s - t).valMinAbs = m := ⟨_, rfl⟩
    rw [hm] at hd
    have e : (m : ZMod N) = s - t := by rw [← hm, ZMod.coe_valMinAbs]
    obtain ⟨k, hk⟩ : ∃ k : ℕ, (k : ℤ) = J - m := ⟨(J - m).toNat, by omega⟩
    rw [Finset.mem_image]
    refine ⟨k, Finset.mem_range.2 (by omega), ?_⟩
    have e' : (k : ZMod N) = (J : ZMod N) - (m : ZMod N) := by
      have := congrArg (fun z : ℤ => (z : ZMod N)) hk
      simpa using this
    rw [e', e]
    ring
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (Finset.card_range _).le)

/-- A cyclic ball of `J` bonds has at least `min (2J + 1) N` residues. -/
private theorem hostCharts_arc_ge (s : ZMod N) (J : ℕ) :
    min (2 * J + 1) N ≤ (Finset.univ.filter fun t : ZMod N => cyclicDist s t ≤ J).card := by
  have h := Finset.card_le_card_of_injOn (s := Finset.range (min (2 * J + 1) N))
    (t := Finset.univ.filter fun t : ZMod N => cyclicDist s t ≤ J)
    (fun k : ℕ => s - (J : ZMod N) + (k : ZMod N)) (fun k hk => ?_) (fun k hk k' hk' e => ?_)
  · simpa using h
  · have hk' : k < 2 * J + 1 := lt_of_lt_of_le (Finset.mem_range.1 hk) (min_le_left _ _)
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    rcases le_total k J with h | h
    · have e : s - (J : ZMod N) + (k : ZMod N) = s - ((J - k : ℕ) : ZMod N) := by
        rw [Nat.cast_sub h]
        ring
      beta_reduce
      rw [e]
      exact (hostCharts_cyc_step s _).2.trans (Nat.sub_le _ _)
    · have e : s - (J : ZMod N) + (k : ZMod N) = s + ((k - J : ℕ) : ZMod N) := by
        rw [Nat.cast_sub h]
        ring
      beta_reduce
      rw [e]
      exact (hostCharts_cyc_step s _).1.trans (by omega)
  · have h1 : k < N := lt_of_lt_of_le (Finset.mem_range.1 hk) (min_le_right _ _)
    have h2 : k' < N := lt_of_lt_of_le (Finset.mem_range.1 hk') (min_le_right _ _)
    have := congrArg ZMod.val (add_left_cancel e)
    rwa [ZMod.val_natCast_of_lt h1, ZMod.val_natCast_of_lt h2] at this

/-- The mass of a ball from above, with mass `h²` per site. -/
private theorem hostCharts_ball_le (x : Site N) {h r : ℝ} (hh : 0 < h) (hr : 0 ≤ r) :
    h ^ 2 * ((Finset.univ.filter fun y : Site N => h * torusDist x y ≤ r).card : ℝ) ≤
      (2 * r + h) ^ 2 := by
  set J : ℕ := ⌊r / h⌋₊ with hJ
  have hsub : (Finset.univ.filter fun y : Site N => h * torusDist x y ≤ r) ⊆
      (Finset.univ.filter fun t : ZMod N => cyclicDist x.1 t ≤ J) ×ˢ
        (Finset.univ.filter fun t : ZMod N => cyclicDist x.2 t ≤ J) := by
    intro y hy
    have hy' := (Finset.mem_filter.1 hy).2
    have h1 : torusDist x y ≤ J := Nat.le_floor (by rwa [le_div_iff₀ hh, mul_comm])
    exact Finset.mem_product.2
      ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, (le_max_left _ _).trans h1⟩,
        Finset.mem_filter.2 ⟨Finset.mem_univ _, (le_max_right _ _).trans h1⟩⟩
  have h2 := ((Finset.card_le_card hsub).trans (Finset.card_product _ _).le).trans
    (Nat.mul_le_mul (hostCharts_arc_le x.1 J) (hostCharts_arc_le x.2 J))
  have h3 : h * J ≤ r := by
    rw [mul_comm, ← le_div_iff₀ hh]
    exact Nat.floor_le (by positivity)
  have h4 : ((Finset.univ.filter fun y : Site N => h * torusDist x y ≤ r).card : ℝ) ≤
      (2 * J + 1) * (2 * J + 1) := by exact_mod_cast h2
  calc _ ≤ h ^ 2 * ((2 * (J : ℝ) + 1) * (2 * J + 1)) := by gcongr
    _ = (2 * (h * J) + h) ^ 2 := by ring
    _ ≤ (2 * r + h) ^ 2 := by gcongr

/-- The mass of a ball of radius at most one from below, on a square of side at least one. -/
private theorem hostCharts_ball_ge (x : Site N) {h σ : ℝ} (hh : 0 < h) (hR : 1 ≤ h * N) (hσ : 0 ≤ σ)
    (hσ1 : σ ≤ 1) :
    σ ^ 2 ≤ h ^ 2 * ((Finset.univ.filter fun y : Site N => h * torusDist x y ≤ σ).card : ℝ) := by
  set J : ℕ := ⌊σ / h⌋₊ with hJ
  have h3 : h * J ≤ σ := by
    rw [mul_comm, ← le_div_iff₀ hh]
    exact Nat.floor_le (by positivity)
  have h4 : σ < h * (J + 1) := by
    have := Nat.lt_floor_add_one (σ / h)
    rwa [← hJ, div_lt_iff₀ hh, mul_comm] at this
  have hsub : (Finset.univ.filter fun t : ZMod N => cyclicDist x.1 t ≤ J) ×ˢ
      (Finset.univ.filter fun t : ZMod N => cyclicDist x.2 t ≤ J) ⊆
      Finset.univ.filter fun y : Site N => h * torusDist x y ≤ σ := by
    intro y hy
    obtain ⟨h1, h2⟩ := Finset.mem_product.1 hy
    have h5 : torusDist x y ≤ J := max_le (Finset.mem_filter.1 h1).2 (Finset.mem_filter.1 h2).2
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _,
      (mul_le_mul_of_nonneg_left (by exact_mod_cast h5) hh.le).trans h3⟩
  have h6 : min (2 * J + 1) N * min (2 * J + 1) N ≤
      (Finset.univ.filter fun y : Site N => h * torusDist x y ≤ σ).card :=
    (Nat.mul_le_mul (hostCharts_arc_ge x.1 J) (hostCharts_arc_ge x.2 J)).trans
      ((Finset.card_product _ _).ge.trans (Finset.card_le_card hsub))
  have h7 : σ ≤ h * (min (2 * J + 1) N : ℕ) := by
    rcases le_total (2 * J + 1) N with hm | hm
    · rw [min_eq_left hm]
      push_cast
      have : 0 ≤ h * J := by positivity
      linarith
    · rw [min_eq_right hm]
      exact hσ1.trans hR
  have h8 : ((min (2 * J + 1) N : ℕ) : ℝ) * (min (2 * J + 1) N : ℕ) ≤
      ((Finset.univ.filter fun y : Site N => h * torusDist x y ≤ σ).card : ℝ) := by
    exact_mod_cast h6
  calc σ ^ 2 ≤ (h * (min (2 * J + 1) N : ℕ)) ^ 2 := pow_le_pow_left₀ hσ h7 2
    _ = h ^ 2 * (((min (2 * J + 1) N : ℕ) : ℝ) * (min (2 * J + 1) N : ℕ)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h8 (sq_nonneg h)

/-- A maximal set of sites of `B` with mutual distances above `s` is within `s` of all of `B`. -/
private theorem hostCharts_net {h s : ℝ} (hs : 0 ≤ s) (B : Finset (Site N)) :
    ∃ Z ⊆ B, (∀ z ∈ Z, ∀ z' ∈ Z, z ≠ z' → s < h * torusDist z z') ∧
      ∀ y ∈ B, ∃ z ∈ Z, h * torusDist z y ≤ s := by
  classical
  obtain ⟨Z, hZ, hmax⟩ := Finset.exists_max_image
    (B.powerset.filter fun Z => ∀ z ∈ Z, ∀ z' ∈ Z, z ≠ z' → s < h * torusDist z z')
    Finset.card ⟨∅, by simp⟩
  obtain ⟨hZB, hsep⟩ := Finset.mem_filter.1 hZ
  rw [Finset.mem_powerset] at hZB
  refine ⟨Z, hZB, hsep, fun y hy => ?_⟩
  by_contra hcon
  push Not at hcon
  have hyZ : y ∉ Z := fun hyZ => by
    have := hcon y hyZ
    rw [hostCharts_dist_self, Nat.cast_zero, mul_zero] at this
    linarith
  have hins : insert y Z ∈ B.powerset.filter fun Z =>
      ∀ z ∈ Z, ∀ z' ∈ Z, z ≠ z' → s < h * torusDist z z' := by
    refine Finset.mem_filter.2
      ⟨Finset.mem_powerset.2 (Finset.insert_subset hy hZB), fun z hz z' hz' hne => ?_⟩
    rcases Finset.mem_insert.1 hz with e | hz <;> rcases Finset.mem_insert.1 hz' with e' | hz'
    · exact absurd (e.trans e'.symm) hne
    · rw [e, hostCharts_dist_comm]
      exact hcon z' hz'
    · rw [e']
      exact hcon z hz
    · exact hsep z hz z' hz' hne
  have := hmax _ hins
  rw [Finset.card_insert_of_notMem hyZ] at this
  omega

end Torus

/-- The families exist for cells of scaled diameter at most `c_ρ/(8t)`. -/
theorem chartFam_exists (cρ : ℝ) (hc : 0 < cρ ∧ cρ ≤ 1 / 400) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ (l : ℕ) [NeZero l] (h t : ℝ) (cell : Site l → ℕ), 0 < h → h ≤ 1 / 4 → 1 ≤ t →
      8 * t ≤ h * l → (∀ x y, cell x = cell y → h * torusDist x y ≤ cρ / (8 * t)) →
      ∃ net 𝒬, ChartFam C cρ h t cell net 𝒬 := by
  obtain ⟨hc0, hc1⟩ := hc
  obtain ⟨C₀, c₀, hC₀, hc₀, H⟩ := candidates
  refine ⟨121 + 9 * C₀ / cρ ^ 2 + 1 / (c₀ * cρ ^ 2), ?_, ?_⟩
  · have : 0 ≤ 9 * C₀ / cρ ^ 2 + 1 / (c₀ * cρ ^ 2) := by positivity
    linarith
  intro l _ h t cell hh hh4 ht hl hcell
  classical
  obtain ⟨C, hC⟩ : ∃ C, C = 121 + 9 * C₀ / cρ ^ 2 + 1 / (c₀ * cρ ^ 2) := ⟨_, rfl⟩
  rw [← hC]
  have p1 : 0 < 9 * C₀ / cρ ^ 2 := by positivity
  have p2 : 0 < 1 / (c₀ * cρ ^ 2) := by positivity
  have hC0 : 0 < C := by linarith
  have ht0 : 0 < t := by linarith
  have hρ0 : 0 < cρ / t := by positivity
  have hρ1 : cρ / t ≤ 1 := (div_le_self hc0.le ht).trans (by linarith)
  have hl1 : 1 ≤ h * l := by linarith
  obtain ⟨net, -, hsep, hnet⟩ := hostCharts_net (h := h) (s := 1 / 2) (by norm_num)
    (Finset.univ : Finset (Site l))
  have H' := fun c : Site l => H l h (cρ / t) (3 * t) c cell hh hl1 hρ0 hρ1 (by linarith)
    fun x y hxy => (hcell x y hxy).trans (le_of_eq (by field_simp))
  choose 𝒮 h𝒮1 h𝒮2 h𝒮3 using H'
  refine ⟨net, fun c => (𝒮 c).filter fun Q => ∃ y, h * torusDist c y ≤ 3 * t ∧
    ∀ x ∈ Q, h * torusDist y x ≤ cρ / t, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro x r hr
    obtain ⟨Z, hZ⟩ : ∃ Z, Z = net.filter fun c => h * torusDist x c ≤ r := ⟨_, rfl⟩
    have e : (Nat.card {c // c ∈ net ∧ h * torusDist x c ≤ r} : ℝ) = Z.card := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype, hZ]
      congr 2
      ext c
      simp
    rw [e]
    have hdisj : (Z : Set (Site l)).PairwiseDisjoint fun z =>
        Finset.univ.filter fun w : Site l => h * torusDist z w ≤ 1 / 4 := by
      intro z hz z' hz' hne
      refine Finset.disjoint_left.2 fun w hw hw' => ?_
      have h1 := (Finset.mem_filter.1 hw).2
      have h2 := (Finset.mem_filter.1 hw').2
      have h3 := hostCharts_tri hh.le z w z'
      rw [hostCharts_dist_comm w z'] at h3
      rw [hZ] at hz hz'
      have h4 := hsep z (Finset.mem_filter.1 hz).1 z' (Finset.mem_filter.1 hz').1 hne
      linarith
    have hsub : (Z.biUnion fun z =>
        Finset.univ.filter fun w : Site l => h * torusDist z w ≤ 1 / 4) ⊆
        Finset.univ.filter fun w : Site l => h * torusDist x w ≤ r + 1 / 4 := by
      intro w hw
      obtain ⟨z, hz, hw⟩ := Finset.mem_biUnion.1 hw
      have h1 := (Finset.mem_filter.1 hw).2
      rw [hZ] at hz
      have h2 := (Finset.mem_filter.1 hz).2
      have h3 := hostCharts_tri hh.le x z w
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, by linarith⟩
    have hsum := (Finset.card_biUnion hdisj).symm.trans_le (Finset.card_le_card hsub)
    have h1 : (Z.card : ℝ) * (1 / 4) ^ 2 ≤ h ^ 2 *
        ((Finset.univ.filter fun w : Site l => h * torusDist x w ≤ r + 1 / 4).card : ℝ) := by
      have h2 := Finset.card_nsmul_le_sum Z (fun z => h ^ 2 *
        ((Finset.univ.filter fun w : Site l => h * torusDist z w ≤ 1 / 4).card : ℝ))
        ((1 / 4) ^ 2) fun z _ => hostCharts_ball_ge z hh hl1 (by norm_num) (by norm_num)
      rw [nsmul_eq_mul, ← Finset.mul_sum] at h2
      exact h2.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hsum) (sq_nonneg h))
    have h3 := hostCharts_ball_le x hh (r := r + 1 / 4) (by linarith)
    have h4 : (2 * (r + 1 / 4) + h) ^ 2 ≤ (11 / 4 * r) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 2
    have h5 : (Z.card : ℝ) ≤ 121 * r ^ 2 := by linarith
    refine h5.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg r))
    linarith
  · exact fun x => hnet x (Finset.mem_univ x)
  · intro c
    refine (Nat.cast_le.2 (Finset.card_filter_le _ _)).trans ((h𝒮1 c).trans ?_)
    have e : C₀ * (3 * t / (cρ / t)) ^ 2 = 9 * C₀ / cρ ^ 2 * t ^ 4 := by
      field_simp
      ring
    rw [e]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  · intro c Q hQ
    obtain ⟨h1, h2⟩ := h𝒮2 c Q (Finset.mem_filter.1 hQ).1
    refine ⟨le_trans ?_ h1, h2⟩
    have h3 : 1 / (c₀ * cρ ^ 2) ≤ C := by linarith
    have h4 : 1 ≤ C * (c₀ * cρ ^ 2) := by rwa [div_le_iff₀ (by positivity)] at h3
    rw [div_le_iff₀ (by positivity)]
    calc (1 : ℝ) ≤ C * (c₀ * cρ ^ 2) := h4
      _ = c₀ * (cρ / t) ^ 2 * (C * t ^ 2) := by field_simp
  · intro c y hy
    obtain ⟨S, hS, hyS, h1⟩ := h𝒮3 c y hy
    exact ⟨S, Finset.mem_filter.2 ⟨hS, y, hy, h1⟩, hyS, h1⟩
  · intro c Q hQ x hx
    obtain ⟨y, h1, h2⟩ := (Finset.mem_filter.1 hQ).2
    have h3 := hostCharts_tri hh.le c y x
    have h4 := h2 x hx
    linarith

/-- The probability columns `1_Q/|Q|` of a list of sets, §25.4 [sub:common-path-4]. -/
def listMat {l k : ℕ} (L : Fin k → Finset (Site l)) : Matrix (Site l) (Fin k) ℝ :=
  fun x j => if x ∈ L j then ((L j).card : ℝ)⁻¹ else 0

/-- A list of the family at the center `c`, §25.5 [sub:common-path-5]: its sets belong to `𝒬 c` and
are disjoint, and its columns are a primary list. -/
def IsList {l k : ℕ} [NeZero l] (h u cs Cs : ℝ) (𝒬 : Site l → Finset (Finset (Site l)))
    (c : Site l) (L : Fin k → Finset (Site l)) : Prop :=
  (∀ j, L j ∈ 𝒬 c) ∧ (∀ i j, i ≠ j → Disjoint (L i) (L j)) ∧
    PrimaryList (5 / 4 * h) u cs Cs (listMat L)

/-- The sizes of the lists for large `u`, §25.4 [sub:common-path-4]. -/
private theorem hostCharts_sizes (cl C : ℝ) (hl : 0 < cl) : ∃ u₀ : ℝ, ∀ u : ℝ,
    u₀ ≤ u → 4 ≤ u ∧ 1 ≤ cl * u ^ (0.00016 : ℝ) ∧ lastT u + 1 ≤ 33 * u ^ (0.9 : ℝ) ∧
      33 * u ^ (0.9 : ℝ) ≤ u ^ (0.98 : ℝ) ∧ C * (33 * u ^ (0.9 : ℝ)) ^ 4 ≤ u ^ (4 : ℕ) ∧
      200000 * C ≤ u := by
  have e1 := (tendsto_rpow_atTop (show (0 : ℝ) < 0.00016 by norm_num)).eventually_ge_atTop (1 / cl)
  have e2 := (tendsto_rpow_atTop (show (0 : ℝ) < 0.08 by norm_num)).eventually_ge_atTop (33 : ℝ)
  have e3 := (tendsto_rpow_atTop (show (0 : ℝ) < 0.4 by norm_num)).eventually_ge_atTop
    (C * 33 ^ 4)
  have e4 := Filter.eventually_ge_atTop (max 4 (200000 * C))
  obtain ⟨u₀, H⟩ := Filter.eventually_atTop.1 (((e1.and e2).and e3).and e4)
  refine ⟨u₀, fun u hu => ?_⟩
  obtain ⟨⟨⟨a1, a2⟩, a3⟩, a4⟩ := H u hu
  have hu4 : 4 ≤ u := (le_max_left _ _).trans a4
  have hu0 : 0 < u := by linarith
  have hu1 : 1 ≤ u := by linarith
  have h9 : 1 ≤ u ^ (0.9 : ℝ) := Real.one_le_rpow hu1 (by norm_num)
  refine ⟨hu4, ?_, ?_, ?_, ?_, (le_max_right _ _).trans a4⟩
  · rw [div_le_iff₀ hl] at a1
    linarith
  · have h1 : u ^ (-(0.00004 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hu1 (by norm_num)
    have h2 : lastT u ≤ 32 * u ^ (0.9 : ℝ) * 1 := by
      unfold lastT upT
      gcongr
    linarith
  · calc 33 * u ^ (0.9 : ℝ) ≤ u ^ (0.08 : ℝ) * u ^ (0.9 : ℝ) := by gcongr
      _ = u ^ (0.98 : ℝ) := by rw [← Real.rpow_add hu0]; norm_num
  · have h1 : (u ^ (0.9 : ℝ)) ^ 4 = u ^ (3.6 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hu0.le]; norm_num
    calc C * (33 * u ^ (0.9 : ℝ)) ^ 4 = C * 33 ^ 4 * u ^ (3.6 : ℝ) := by rw [mul_pow, h1]; ring
      _ ≤ u ^ (0.4 : ℝ) * u ^ (3.6 : ℝ) := by gcongr
      _ = u ^ (4 : ℕ) := by rw [← Real.rpow_add hu0, ← Real.rpow_natCast]; norm_num

/-- The times of a schedule lie between the first and the last one, §25.1 [sub:common-path-1]. -/
private theorem hostCharts_times {u : ℝ} (hu : 1 ≤ u) {Nr : ℕ} {t : ℕ → ℝ} (ht : IsSched u Nr t) :
    ∀ m ≤ Nr, t 0 ≤ t m ∧ t m ≤ t Nr := by
  have h0 : ∀ m ≤ Nr, 0 ≤ t m := fun m hm => by
    obtain ⟨a, ha⟩ := ht.unit m hm
    rw [ha]
    have := Real.log_nonneg hu
    positivity
  have hstep : ∀ m < Nr, t m ≤ t (m + 1) := fun m hm =>
    (le_mul_of_one_le_left (h0 m hm.le) (Real.one_le_rpow hu (by norm_num))).trans (ht.ratio m hm).1
  have key : ∀ a b : ℕ, a ≤ b → b ≤ Nr → t a ≤ t b := fun a b hab => by
    induction b, hab using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ b _ ih => exact fun h => (ih (by omega)).trans (hstep b (by omega))
  exact fun m hm => ⟨key 0 m (Nat.zero_le m) hm, key m Nr hm le_rfl⟩

open Classical in
/-- The number of lists of `q` sets at one center, §25.4 [sub:common-path-4]. -/
private theorem hostCharts_card {l q : ℕ} [NeZero l] (h u cs Cs : ℝ)
    (𝒬 : Site l → Finset (Finset (Site l))) (c : Site l) :
    Fintype.card {L : Fin q → Finset (Site l) // IsList h u cs Cs 𝒬 c L} ≤ (𝒬 c).card ^ q := by
  rw [Fintype.card_subtype]
  refine (Finset.card_le_card (t := Fintype.piFinset fun _ : Fin q => 𝒬 c) fun L hL => ?_).trans
    (le_of_eq ?_)
  · exact Fintype.mem_piFinset.2 (Finset.mem_filter.1 hL).2.1
  · rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- The max distance is at most the side. -/
private theorem hostCharts_dist_le {l : ℕ} [NeZero l] (x y : Site l) : torusDist x y ≤ l :=
  max_le ((min_le_left _ _).trans (ZMod.val_lt _).le) ((min_le_left _ _).trans (ZMod.val_lt _).le)

/-- All lists of all families on the schedule form one family of lists of §16 [sec:sources], known
before the evolution, §25.4 [sub:common-path-4]: at most `e^{C_U T log u}` lists. -/
theorem lists_family (B cs Cs cl C : ℝ) (hB : 1 ≤ B) (hc : 0 < cs ∧ 0 < Cs) (hl : 0 < cl ∧ cl ≤ 1)
    (hC : 1 ≤ C) : ∃ CL Cl CU u₀ : ℝ, 0 < CL ∧ 0 ≤ Cl ∧
    ∀ (l Nr : ℕ) [NeZero l] (u h cρ : ℝ) (t : ℕ → ℝ) (cell : ℕ → Site l → ℕ)
      (net : ℕ → Finset (Site l)) (𝒬 : ℕ → Site l → Finset (Finset (Site l))), u₀ ≤ u →
      IsSched u Nr t → 0 < h → h ≤ 1 → h * l ≤ Real.exp (6 * upT u) →
      (∀ m ≤ Nr, ChartFam C cρ h (t m) (cell m) (net m) (𝒬 m)) →
      ∃ (ι : Type) (_ : Fintype ι) (kk : ι → ℕ) (S : ∀ i, Matrix (Site l) (Fin (kk i)) ℝ),
        ListFam h u B cs Cs CL Cl kk S ∧ (∀ i, ProbList u (S i)) ∧
        (Fintype.card ι : ℝ) ≤ Real.exp (CU * upT u * Real.log u) ∧
        ∀ m ≤ Nr, ∀ c ∈ net m, ∀ L : Fin ⌊cl * t m⌋₊ → Finset (Site l),
          IsList h u cs Cs (𝒬 m) c L →
          ∃ i, (⟨kk i, S i⟩ : Σ q, Matrix (Site l) (Fin q) ℝ) = ⟨_, listMat L⟩ := by
  classical
  have _ := hc
  obtain ⟨u₀, H⟩ := hostCharts_sizes cl C hl.1
  have hb : 10007 ≤ gluePow B + 1 := by unfold gluePow; linarith
  refine ⟨1, 2 * (gluePow B + 1) + 5, 21, u₀, one_pos, by linarith, ?_⟩
  intro l Nr _ u h cρ t cell net 𝒬 hu ht hh hh1 hhl hF
  obtain ⟨hu4, s1, s2, s3, s4, s5⟩ := H u hu
  have hu0 : 0 < u := by linarith
  have hu1 : 1 ≤ u := by linarith
  have hC0 : 0 < C := by linarith
  have hΛ : 1 ≤ Real.log u := by
    rw [Real.le_log_iff_exp_le hu0]
    linarith [Real.exp_one_lt_d9]
  have htm : ∀ m ≤ Nr, u ^ (0.00016 : ℝ) ≤ t m ∧ t m ≤ 33 * u ^ (0.9 : ℝ) := fun m hm => by
    obtain ⟨h1, h2⟩ := hostCharts_times hu1 ht m hm
    exact ⟨ht.first.1.trans h1, h2.trans (ht.last.2.trans s2)⟩
  have ht0 : ∀ m ≤ Nr, 0 < t m := fun m hm =>
    lt_of_lt_of_le (Real.rpow_pos_of_pos hu0 _) (htm m hm).1
  have hk1 : ∀ m ≤ Nr, 1 ≤ ⌊cl * t m⌋₊ := fun m hm => by
    refine Nat.le_floor ?_
    rw [Nat.cast_one]
    exact s1.trans (mul_le_mul_of_nonneg_left (htm m hm).1 hl.1.le)
  have hk2 : ∀ m ≤ Nr, (⌊cl * t m⌋₊ : ℝ) ≤ 33 * u ^ (0.9 : ℝ) := fun m hm => by
    refine (Nat.floor_le (mul_pos hl.1 (ht0 m hm)).le).trans (le_trans ?_ (htm m hm).2)
    exact mul_le_of_le_one_left (ht0 m hm).le hl.2
  -- the number of lists of one center
  have hu4e : u ^ 4 = Real.exp (4 * Real.log u) := by
    have := Real.exp_natCast_mul 4 (Real.log u)
    rw [Real.exp_log hu0] at this
    rw [← this]
    norm_num
  have hcard : ∀ m ≤ Nr, ∀ c, (Fintype.card
      {L : Fin ⌊cl * t m⌋₊ → Finset (Site l) // IsList h u cs Cs (𝒬 m) c L} : ℝ) ≤
      (u ^ 4) ^ ⌊cl * t m⌋₊ := fun m hm c => by
    have h1 : ((𝒬 m c).card : ℝ) ≤ u ^ 4 := by
      refine ((hF m hm).card c).trans (le_trans ?_ s4)
      gcongr
      exacts [(ht0 m hm).le, (htm m hm).2]
    calc _ ≤ (((𝒬 m c).card ^ ⌊cl * t m⌋₊ : ℕ) : ℝ) := Nat.cast_le.2 (hostCharts_card _ _ _ _ _ _)
      _ = ((𝒬 m c).card : ℝ) ^ ⌊cl * t m⌋₊ := Nat.cast_pow _ _
      _ ≤ _ := pow_le_pow_left₀ (Nat.cast_nonneg _) h1 _
  have hle : ∀ m : Fin (Nr + 1), (m : ℕ) ≤ Nr := fun m => by omega
  refine ⟨Σ m : Fin (Nr + 1), Σ c : net m,
    {L : Fin ⌊cl * t m⌋₊ → Finset (Site l) // IsList h u cs Cs (𝒬 m) c L}, inferInstance,
    fun i => ⌊cl * t i.1⌋₊, fun i => listMat i.2.2.val, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro i
    refine ⟨hk1 _ (hle i.1), (hk2 _ (hle i.1)).trans (s3.trans ?_)⟩
    unfold glueBase
    rw [one_mul, ← Real.rpow_mul hu0.le]
    nth_rewrite 2 [← Real.rpow_one u]
    rw [← Real.rpow_add hu0]
    exact Real.rpow_le_rpow_of_exponent_le hu1 (by norm_num)
  · exact fun i => i.2.2.property.2.2
  · intro x₀ k
    obtain ⟨r, hr⟩ : ∃ r, r = u ^ (gluePow B + 1) := ⟨_, rfl⟩
    have hr2 : u ^ 2 ≤ r := by
      rw [hr, ← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hu1 (by push_cast; linarith)
    have hr1 : 4 * u ≤ r := by nlinarith
    rw [← hr, Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter, Nat.cast_sum,
      Fintype.sum_sigma]
    simp only [Fintype.sum_sigma]
    rcases Nat.eq_zero_or_pos k with hk0 | hk0
    · refine le_trans (le_of_eq ?_) (Real.exp_pos _).le
      refine Finset.sum_eq_zero fun m _ => Finset.sum_eq_zero fun c _ =>
        Finset.sum_eq_zero fun L _ => ?_
      rw [ite_eq_right, Nat.cast_zero]
      rintro ⟨h1, -⟩
      have := hk1 _ (hle m)
      omega
    have hm : ∀ m : Fin (Nr + 1), ∑ c : net m, ∑ L : {L : Fin ⌊cl * t m⌋₊ → Finset (Site l) //
        IsList h u cs Cs (𝒬 m) c L}, (((if ⌊cl * t m⌋₊ = k ∧ ∃ x j, listMat L.val x j ≠ 0 ∧
          h * torusDist x x₀ ≤ r then 1 else 0 : ℕ)) : ℝ) ≤ C * (2 * r) ^ 2 * (u ^ 4) ^ k := by
      intro m
      by_cases hmk : ⌊cl * t m⌋₊ = k
      · have h1 : ∀ c : net m, ∑ L : {L : Fin ⌊cl * t m⌋₊ → Finset (Site l) //
            IsList h u cs Cs (𝒬 m) c L}, (((if ⌊cl * t m⌋₊ = k ∧ ∃ x j, listMat L.val x j ≠ 0 ∧
              h * torusDist x x₀ ≤ r then 1 else 0 : ℕ)) : ℝ) ≤
            (if h * torusDist x₀ c ≤ 2 * r then 1 else 0) * (u ^ 4) ^ k := by
          intro c
          split_ifs with hnear
          · rw [one_mul]
            refine le_trans ?_ ((hcard m (hle m) c).trans (le_of_eq (by rw [hmk])))
            refine (Finset.sum_le_sum (g := fun _ => (1 : ℝ)) fun L _ => ?_).trans
              (le_of_eq (by simp))
            split_ifs <;> simp
          · rw [zero_mul]
            refine le_of_eq (Finset.sum_eq_zero fun L _ => ?_)
            rw [ite_eq_right, Nat.cast_zero]
            rintro ⟨-, x, j, hx, hxd⟩
            refine hnear ?_
            have hxL : x ∈ L.val j := by
              by_contra hn
              exact hx (ite_eq_right hn)
            have h2 := (hF m (hle m)).near c _ (L.property.1 j) x hxL
            have h3 := hostCharts_tri hh.le x₀ x c
            rw [hostCharts_dist_comm x₀ x, hostCharts_dist_comm x (c : Site l)] at h3
            have h4 : u ^ (0.98 : ℝ) ≤ u := by
              nth_rewrite 2 [← Real.rpow_one u]
              exact Real.rpow_le_rpow_of_exponent_le hu1 (by norm_num)
            have h5 := (htm m (hle m)).2
            linarith
        refine (Finset.sum_le_sum fun c _ => h1 c).trans ?_
        rw [← Finset.sum_mul]
        refine mul_le_mul_of_nonneg_right (le_trans (le_of_eq ?_)
          ((hF m (hle m)).count x₀ (2 * r) (by linarith))) (by positivity)
        rw [Finset.sum_coe_sort (net m)
          (fun c => if h * torusDist x₀ c ≤ 2 * r then (1 : ℝ) else 0),
          Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.sum_boole]
        congr 2
        ext c
        simp
      · refine le_trans (le_of_eq ?_) (by positivity : 0 ≤ C * (2 * r) ^ 2 * (u ^ 4) ^ k)
        refine Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun L _ => ?_
        rw [ite_eq_right fun h1 => hmk h1.1, Nat.cast_zero]
    refine (Finset.sum_le_sum fun m _ => hm m).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hN : ((Nr + 1 : ℕ) : ℝ) ≤ 50000 := by exact_mod_cast ht.count.2
    have hk1' : (1 : ℝ) ≤ k := by exact_mod_cast hk0
    calc ((Nr + 1 : ℕ) : ℝ) * (C * (2 * r) ^ 2 * (u ^ 4) ^ k)
        ≤ 50000 * (C * (2 * r) ^ 2 * (u ^ 4) ^ k) := by gcongr
      _ = 200000 * C * r ^ 2 * (u ^ 4) ^ k := by ring
      _ ≤ u * r ^ 2 * (u ^ 4) ^ k := by gcongr
      _ = Real.exp ((1 + 2 * (gluePow B + 1) + 4 * k) * Real.log u) := by
          have e1 : r = Real.exp ((gluePow B + 1) * Real.log u) := by
            rw [hr, Real.rpow_def_of_pos hu0, mul_comm]
          have e2 : u * r ^ 2 * (u ^ 4) ^ k =
              Real.exp (Real.log u) * r ^ 2 * (u ^ 4) ^ k := by rw [Real.exp_log hu0]
          rw [e2, e1, hu4e, ← Real.exp_natCast_mul, ← Real.exp_natCast_mul, ← Real.exp_add,
            ← Real.exp_add]
          push_cast
          ring_nf
      _ ≤ _ := by
          refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right ?_ (by linarith))
          nlinarith
  · intro i
    exact ⟨hk1 _ (hle i.1), (hk2 _ (hle i.1)).trans s3, i.2.2.property.2.2.1,
      i.2.2.property.2.2.2.1⟩
  · have hT : upT u = 32 * u ^ (0.9 : ℝ) := rfl
    have h9 : 1 ≤ u ^ (0.9 : ℝ) := Real.one_le_rpow hu1 (by norm_num)
    have hT1 : 1 ≤ upT u := by rw [hT]; linarith
    rw [Fintype.card_sigma, Nat.cast_sum]
    have hm : ∀ m : Fin (Nr + 1), ((Fintype.card (Σ c : net m,
        {L : Fin ⌊cl * t m⌋₊ → Finset (Site l) // IsList h u cs Cs (𝒬 m) c L}) : ℕ) : ℝ) ≤
        C * Real.exp (6 * upT u) ^ 2 * Real.exp (8 * upT u * Real.log u) := by
      intro m
      rw [Fintype.card_sigma, Nat.cast_sum]
      have h1 : ((net m).card : ℝ) ≤ C * Real.exp (6 * upT u) ^ 2 := by
        refine le_trans (le_of_eq ?_) ((hF m (hle m)).count 0 (Real.exp (6 * upT u))
          (Real.one_le_exp (by linarith)))
        rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
        congr 2
        ext c
        have h2 : h * torusDist 0 c ≤ Real.exp (6 * upT u) :=
          (mul_le_mul_of_nonneg_left (Nat.cast_le.2 (hostCharts_dist_le 0 c)) hh.le).trans hhl
        simp [h2]
      have h2 : ∀ c : net m, ((Fintype.card
          {L : Fin ⌊cl * t m⌋₊ → Finset (Site l) // IsList h u cs Cs (𝒬 m) c L} : ℕ) : ℝ) ≤
          Real.exp (8 * upT u * Real.log u) := fun c => by
        refine (hcard m (hle m) c).trans ?_
        rw [hu4e, ← Real.exp_natCast_mul]
        refine Real.exp_le_exp.2 ?_
        have h3 : (⌊cl * t m⌋₊ : ℝ) ≤ 2 * upT u := (hk2 m (hle m)).trans (by rw [hT]; linarith)
        have h4 : 0 ≤ 4 * Real.log u := by linarith
        linarith [mul_le_mul_of_nonneg_right h3 h4]
      refine (Finset.sum_le_sum fun c _ => h2 c).trans ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
      gcongr
    refine (Finset.sum_le_sum fun m _ => hm m).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hN : ((Nr + 1 : ℕ) : ℝ) ≤ 50000 := by exact_mod_cast ht.count.2
    calc ((Nr + 1 : ℕ) : ℝ) * (C * Real.exp (6 * upT u) ^ 2 * Real.exp (8 * upT u * Real.log u))
        ≤ 50000 * (C * Real.exp (6 * upT u) ^ 2 * Real.exp (8 * upT u * Real.log u)) := by gcongr
      _ = 50000 * C * (Real.exp (6 * upT u) ^ 2 * Real.exp (8 * upT u * Real.log u)) := by ring
      _ ≤ Real.exp (Real.log u) *
          (Real.exp (6 * upT u) ^ 2 * Real.exp (8 * upT u * Real.log u)) := by
          rw [Real.exp_log hu0]
          gcongr
          linarith
      _ = Real.exp (Real.log u + 12 * upT u + 8 * upT u * Real.log u) := by
          rw [← Real.exp_natCast_mul, ← Real.exp_add, ← Real.exp_add]
          push_cast
          ring_nf
      _ ≤ _ := by
          refine Real.exp_le_exp.2 ?_
          have h1 : Real.log u ≤ upT u * Real.log u := le_mul_of_one_le_left (by linarith) hT1
          have h2 : upT u ≤ upT u * Real.log u := le_mul_of_one_le_right (by linarith) hΛ
          linarith
  · intro m hm c hc' L hL
    exact ⟨⟨⟨m, by omega⟩, ⟨c, hc'⟩, ⟨L, hL⟩⟩, rfl⟩

/-! ### Charts of the host -/

section Chart

variable {N L : ℕ} [NeZero N] [NeZero L]

/-- The distance of a residue from zero is the size of its centred representative. -/
private theorem hostCharts_cyc_zero (x : ZMod N) : cyclicDist 0 x = x.valMinAbs.natAbs := by
  rw [hostCharts_cyc_eq, zero_sub, ZMod.natAbs_valMinAbs_neg]

/-- The centred coordinates of a site are at most its distance from zero. -/
private theorem hostCharts_cen (x : Site N) :
    |(Packet.cen x).1| ≤ (torusDist 0 x : ℤ) ∧ |(Packet.cen x).2| ≤ (torusDist 0 x : ℤ) := by
  have h1 : cyclicDist 0 x.1 ≤ torusDist 0 x := le_max_left _ _
  have h2 : cyclicDist 0 x.2 ≤ torusDist 0 x := le_max_right _ _
  rw [hostCharts_cyc_zero] at h1 h2
  simp only [Packet.cen, Int.abs_eq_natAbs]
  exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩

/-- A residue of the host near `p` has a centred preimage in the chart. -/
private theorem hostCharts_pre_coord (p q : ZMod L) (h : 2 * cyclicDist p q < N) :
    ∃ a : ZMod N, p + (a.valMinAbs : ZMod L) = q ∧ cyclicDist 0 a = cyclicDist p q := by
  obtain ⟨m, hm⟩ : ∃ m : ℤ, m = (q - p).valMinAbs := ⟨_, rfl⟩
  have h1 : cyclicDist p q = m.natAbs := by
    rw [hostCharts_cyc_eq, ← neg_sub q p, ZMod.natAbs_valMinAbs_neg, hm]
  have h2 : ((m : ℤ) : ZMod N).valMinAbs = m :=
    (ZMod.valMinAbs_spec _ _).2 ⟨rfl, by omega, by omega⟩
  refine ⟨(m : ZMod N), ?_, ?_⟩
  · rw [h2, hm, ZMod.coe_valMinAbs, add_sub_cancel]
  · rw [hostCharts_cyc_zero, h2, h1]

/-- A site of the host within half a side of the centre lies in the chart. -/
private theorem hostCharts_pre (p q : Site L) (h : 2 * torusDist p q < N) :
    ∃ a : Site N, chartMap p a = q ∧ torusDist 0 a = torusDist p q := by
  have h1 : cyclicDist p.1 q.1 ≤ torusDist p q := le_max_left _ _
  have h2 : cyclicDist p.2 q.2 ≤ torusDist p q := le_max_right _ _
  obtain ⟨a, ha, ha'⟩ := hostCharts_pre_coord (N := N) p.1 q.1 (by omega)
  obtain ⟨b, hb, hb'⟩ := hostCharts_pre_coord (N := N) p.2 q.2 (by omega)
  exact ⟨(a, b), Prod.ext ha hb, congrArg₂ max ha' hb'⟩

omit [NeZero N] in
/-- The pencil at a site depends on the function at distance at most one only. -/
private theorem hostCharts_pen_congr {w m₀ : ℝ} {Z : Site N → ℝ} {v v' : Site N → ℂ} {x : Site N}
    (h : ∀ y, torusDist x y ≤ 1 → v y = v' y) : annPen w 1 m₀ Z v x = annPen w 1 m₀ Z v' x := by
  have s1 := fun s : ZMod N => hostCharts_cyc_step s 1
  simp only [Nat.cast_one] at s1
  have s0 : ∀ s : ZMod N, cyclicDist s s ≤ 1 := fun s => by simp [cyclicDist]
  have e0 : v x = v' x := h x (by rw [hostCharts_dist_self]; norm_num)
  have e1 : v (x + (1, 0)) = v' (x + (1, 0)) :=
    h _ (max_le (s1 x.1).1 (by simpa using s0 x.2))
  have e2 : v (x - (1, 0)) = v' (x - (1, 0)) :=
    h _ (max_le (s1 x.1).2 (by simpa using s0 x.2))
  have e3 : v (x + (0, 1)) = v' (x + (0, 1)) :=
    h _ (max_le (by simpa using s0 x.1) (s1 x.2).1)
  have e4 : v (x - (0, 1)) = v' (x - (0, 1)) :=
    h _ (max_le (by simpa using s0 x.1) (s1 x.2).2)
  simp only [annPen, annLap, e0, e1, e2, e3, e4]

/-- The second norm on a ball of a bounded function. -/
private theorem hostCharts_ball_sup {w r F : ℝ} (hw : 0 < w) (hr : 0 ≤ r) (hF : 0 ≤ F) (a : Site N)
    {f : Site N → ℂ} (hf : ∀ x, ‖f x‖ ≤ F) : Real.sqrt (ballSq w a r f) ≤ (2 * r + w) * F := by
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  have h2 : ballSq w a r f ≤ w ^ 2 * (((Finset.univ.filter fun y : Site N =>
      w * torusDist a y ≤ r).card : ℝ) * F ^ 2) := by
    unfold ballSq
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [← nsmul_eq_mul]
    exact Finset.sum_le_card_nsmul _ _ _ fun y _ => pow_le_pow_left₀ (norm_nonneg _) (hf y) 2
  calc _ ≤ _ := h2
    _ = w ^ 2 * ((Finset.univ.filter fun y : Site N => w * torusDist a y ≤ r).card : ℝ) *
        F ^ 2 := by ring
    _ ≤ (2 * r + w) ^ 2 * F ^ 2 := by gcongr; exact hostCharts_ball_le a hw hr
    _ = _ := by ring

/-- The pencil of the annular theorem for the native operator, §25.5 [sub:common-path-5]:
`𝒫 = −w⁻²(H − E)` at the mesh `w = √(u/M)`, `E = 4 − d`. -/
private theorem hostCharts_pencil {u M dd : ℝ} (hu : 0 < u) (hM : 0 < M) (Z : Site L → ℝ)
    (W : Site L → ℂ) (y : Site L) :
    annPen (annH u M) 1 (dd / annH u M ^ 2) (fun y => Z y / annH u M ^ 2) W y =
      -((annH u M : ℂ) ^ 2)⁻¹ * ((respHam Z *ᵥ W) y - ((4 - dd : ℝ) : ℂ) * W y) := by
  have hw0 : 0 < annH u M := Real.sqrt_pos.2 (by positivity)
  have hs : Real.sqrt u = annH u M * Real.sqrt M := by
    unfold annH
    rw [← Real.sqrt_mul (by positivity), div_mul_cancel₀ _ hM.ne']
  have hsM : Real.sqrt M ≠ 0 := (Real.sqrt_pos.2 hM).ne'
  have h := annPen_pencil (d := dd) (γ := 1) hM hu (rfl : annH u M = Real.sqrt (u / M))
    (fun y => Real.sqrt M * Z y) W y
  have e1 : noiseZ (annH u M) u 1 (fun y => Real.sqrt M * Z y) = fun y => Z y / annH u M ^ 2 := by
    funext y
    rw [noiseZ, hs, Real.sqrt_one]
    field_simp
  have e2 : hamiltonian M (fun y => Real.sqrt 1 * (Real.sqrt M * Z y)) = respHam Z := by
    have e3 : ∀ x, Real.sqrt 1 * (Real.sqrt M * Z x) / Real.sqrt M = Z x := fun x => by
      rw [Real.sqrt_one]
      field_simp
    unfold hamiltonian respHam
    simp only [e3]
    rfl
  rw [e1, e2] at h
  exact h

/-- The equation of a column on a chart, §25.5 [sub:common-path-5], after (25.7) [eq:G101]: a point
source at the preimage of `j`, if there is one, and the force `f`. -/
private theorem hostCharts_eq (hNL : N ≤ L) {u M dd μ : ℝ} (hu : 0 < u) (hM : 0 < M)
    {Z : Site L → ℝ} {W q : Site L → ℂ} {j c : Site L} {D : Site N → Prop}
    (hD : ∀ x, D x → 2 * |(Packet.cen x).1| + 2 < N ∧ 2 * |(Packet.cen x).2| + 2 < N)
    (hrow : ∀ x, D x → (respHam Z *ᵥ W) (chartMap c x) - ((4 - dd : ℝ) : ℂ) * W (chartMap c x) =
      (Pi.single j (μ : ℂ) : Site L → ℂ) (chartMap c x) + q (chartMap c x)) :
    ∃ (z : Site N) (b : ℂ), (∀ z₀ : Site N, chartMap c z₀ = j → z = z₀) ∧ ∀ x, D x →
      annPen (annH u M) 1 (dd / annH u M ^ 2) (fun x : Site N => Z (chartMap c x) / annH u M ^ 2)
        (fun x => W (chartMap c x)) x = b * pointMass (annH u M) z x +
          -((annH u M : ℂ) ^ 2)⁻¹ * q (chartMap c x) := by
  have hinj := (chartMap_dist hNL c).1
  have key : ∀ x, D x → annPen (annH u M) 1 (dd / annH u M ^ 2)
      (fun x : Site N => Z (chartMap c x) / annH u M ^ 2) (fun x => W (chartMap c x)) x =
      -((annH u M : ℂ) ^ 2)⁻¹ * (Pi.single j (μ : ℂ) : Site L → ℂ) (chartMap c x) +
        -((annH u M : ℂ) ^ 2)⁻¹ * q (chartMap c x) := fun x hx => by
    rw [annPen_chart (annH u M) (dd / annH u M ^ 2) (fun y => Z y / annH u M ^ 2) W c (hD x hx).1
      (hD x hx).2, hostCharts_pencil hu hM, hrow x hx, mul_add]
  by_cases hj : ∃ z : Site N, chartMap c z = j
  · obtain ⟨z, hz⟩ := hj
    refine ⟨z, -(μ : ℂ), fun z₀ h₀ => hinj (hz.trans h₀.symm), fun x hx => ?_⟩
    rw [key x hx]
    refine congrArg (· + _) ?_
    by_cases hxz : x = z
    · rw [hxz, hz, Pi.single_eq_same, pointMass, ite_eq_left rfl]
      ring
    · have h1 : chartMap c x ≠ j := fun h => hxz (hinj (h.trans hz.symm))
      rw [Pi.single_eq_of_ne h1, pointMass, ite_eq_right hxz, mul_zero, mul_zero]
  · refine ⟨0, 0, fun z₀ h₀ => absurd ⟨z₀, h₀⟩ hj, fun x hx => ?_⟩
    have h1 : chartMap c x ≠ j := fun h => hj ⟨x, h⟩
    rw [key x hx, Pi.single_eq_of_ne h1, mul_zero, zero_mul]

end Chart

/-- The thresholds for the time in the list of a failure, §25.5 [sub:common-path-5]. -/
private theorem hostCharts_large {Ca θ η δ₁ : ℝ} (hCa : 0 < Ca) (hη : 0 < η) (hηθ : η ≤ θ / 100000)
    (hθ : θ ≤ 1 / 1000) (hδ : 0 < δ₁) (hδη : δ₁ ≤ η / 100) : ∃ t₀ : ℝ, 14 ≤ t₀ ∧ ∀ t : ℝ, t₀ ≤ t →
      (2 * t + 1) * (8 / 5 * Real.exp (-t + 2 * (δ₁ * t))) ≤ Real.exp (-(η * t)) ∧
      Real.exp (-(θ * t / 32)) ≤ 1 / 4 ∧
      8 * Ca * (Real.exp (δ₁ * t) + 1) * Real.sqrt (Real.exp (-(θ * t / 32))) ≤
        Real.exp (-(θ * t / 100)) := by
  have hθ0 : 0 < θ := by linarith
  refine ⟨max 14 (max (64 / θ) (200 * (16 * Ca) / θ)), le_max_left _ _, fun t ht => ?_⟩
  have h14 : 14 ≤ t := (le_max_left _ _).trans ht
  have h1 : 64 / θ ≤ t := ((le_max_left _ _).trans (le_max_right _ _)).trans ht
  have h2 : 200 * (16 * Ca) / θ ≤ t := ((le_max_right _ _).trans (le_max_right _ _)).trans ht
  rw [div_le_iff₀ hθ0] at h1 h2
  have ht0 : 0 < t := by linarith
  refine ⟨?_, ?_, ?_⟩
  · have h3 : (2 * t + 1) * (8 / 5) ≤ Real.exp (t / 2) := by
      have h4 : 1 + t / 2 + (t / 2) ^ 2 / 2 ≤ Real.exp (t / 2) :=
        Real.quadratic_le_exp_of_nonneg (by linarith)
      have h5 : Real.exp (t / 2) = Real.exp (t / 4) * Real.exp (t / 4) := by
        rw [← Real.exp_add]; ring_nf
      have h6 : 1 + t / 4 + (t / 4) ^ 2 / 2 ≤ Real.exp (t / 4) :=
        Real.quadratic_le_exp_of_nonneg (by linarith)
      have h7 : 9 ≤ Real.exp (t / 4) := by nlinarith
      rw [h5]
      nlinarith
    calc (2 * t + 1) * (8 / 5 * Real.exp (-t + 2 * (δ₁ * t)))
        = (2 * t + 1) * (8 / 5) * Real.exp (-t + 2 * (δ₁ * t)) := by ring
      _ ≤ Real.exp (t / 2) * Real.exp (-t + 2 * (δ₁ * t)) := by gcongr
      _ = Real.exp (t / 2 + (-t + 2 * (δ₁ * t))) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (-(η * t)) := by
          refine Real.exp_le_exp.2 ?_
          have : (2 * δ₁ + η) * t ≤ 1 / 2 * t := by gcongr; linarith
          linarith
  · have h3 : 4 ≤ Real.exp (θ * t / 32) := by
      have h4 : 1 + θ * t / 32 + (θ * t / 32) ^ 2 / 2 ≤ Real.exp (θ * t / 32) :=
        Real.quadratic_le_exp_of_nonneg (by positivity)
      have h5 : 2 ≤ θ * t / 32 := by linarith
      nlinarith
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) h3
  · have h3 : Real.sqrt (Real.exp (-(θ * t / 32))) = Real.exp (-(θ * t / 64)) := by
      rw [Real.sqrt_eq_iff_mul_self_eq (Real.exp_pos _).le (Real.exp_pos _).le, ← Real.exp_add]
      ring_nf
    have h4 : 16 * Ca ≤ Real.exp (θ * t / 200) := by
      have := Real.add_one_le_exp (θ * t / 200)
      linarith
    have h5 : 1 ≤ Real.exp (δ₁ * t) := Real.one_le_exp (by positivity)
    rw [h3]
    calc 8 * Ca * (Real.exp (δ₁ * t) + 1) * Real.exp (-(θ * t / 64))
        ≤ 8 * Ca * (Real.exp (δ₁ * t) + Real.exp (δ₁ * t)) * Real.exp (-(θ * t / 64)) := by gcongr
      _ = 16 * Ca * (Real.exp (δ₁ * t) * Real.exp (-(θ * t / 64))) := by ring
      _ ≤ Real.exp (θ * t / 200) * (Real.exp (δ₁ * t) * Real.exp (-(θ * t / 64))) := by gcongr
      _ = Real.exp (θ * t / 200 + (δ₁ * t + -(θ * t / 64))) := by
          rw [Real.exp_add, Real.exp_add]
      _ ≤ _ := by
          refine Real.exp_le_exp.2 ?_
          have h6 : δ₁ * t ≤ θ / 10000000 * t := by gcongr; linarith
          have h7 : 0 < θ * t := by positivity
          linarith

/-- Disjoint small sets about separated points form a primary list, §25.5 [sub:common-path-5]. -/
private theorem hostCharts_primary {l k : ℕ} [NeZero l] {h u : ℝ} (hh : 0 < h)
    {L : Fin k → Finset (Site l)} {y : Fin k → Site l} (hy : ∀ i, y i ∈ L i)
    (hr : ∀ i, ∀ x ∈ L i, h * torusDist (y i) x ≤ 1 / 10)
    (hsep : ∀ i i' : Fin k, (i : ℕ) ≠ i' →
      5 * |((i : ℕ) : ℝ) - ((i' : ℕ) : ℝ)| ≤ h * torusDist (y i) (y i'))
    (hdiam : ∀ i i', 5 / 4 * (h * torusDist (y i) (y i')) ≤ u) :
    PrimaryList (5 / 4 * h) u 1 1 (listMat L) := by
  have e : ∀ x z : Site l, Anderson2D.torusDist x z = torusDist x z := fun x z => by
    simp only [torusDist, cyclicDist, Anderson2D.torusDist, Anderson2D.cyclicDist]
  refine ⟨fun x i => ?_, fun i => ?_, y, fun x i hx => ?_, fun i i' => ⟨?_, ?_⟩⟩
  · unfold listMat
    split_ifs
    · positivity
    · exact le_rfl
  · unfold listMat
    have h1 : ((L i).card : ℝ) ≠ 0 := by
      have := Finset.card_pos.2 ⟨_, hy i⟩
      exact_mod_cast this.ne'
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ h1]
  · have hxL : x ∈ L i := by
      by_contra hn
      exact hx (ite_eq_right hn)
    have h1 := hr i x hxL
    rw [e, hostCharts_dist_comm]
    linarith
  · rw [e]
    have h0 : 0 ≤ h * (torusDist (y i) (y i') : ℝ) := by positivity
    by_cases hii : (i : ℕ) = i'
    · rw [hii, sub_self, abs_zero]
      linarith
    · have h1 := hsep i i' hii
      have h2 := abs_nonneg (((i : ℕ) : ℝ) - ((i' : ℕ) : ℝ))
      linarith
  · rw [e]
    have h1 := hdiam i i'
    linarith

set_option maxHeartbeats 400000 in
-- the equation on the chart, the covering and the selected sets are one construction
/-- The list of a failure, §25.5 [sub:common-path-5] after (25.7) [eq:G101]: the column of a
component is at least `e^{−ηt}` on `⌊c_l t⌋` sets of the family at a center near its maximum, all at
scaled distance at least one from the source `j` and within `3t` of the center; on these sets the
oscillation on the cells is at most `e^{−θt/100}`. -/
theorem fail_list (Ca : ℝ) (hCa : 0 < Ca) : ∃ cs Cs : ℝ, 0 < cs ∧ 0 < Cs ∧ ∀ θ η : ℝ,
    0 < η → η ≤ θ / 100000 → θ ≤ 1 / 1000 → ∃ cl cρ : ℝ, 0 < cl ∧ cl ≤ 1 ∧ 0 < cρ ∧ cρ ≤ 1 / 400 ∧
    ∀ δ₁ : ℝ, 0 < δ₁ → δ₁ ≤ η / 100 → ∀ C : ℝ, 1 ≤ C → ∃ ε : ℝ, 0 < ε ∧
    ∀ (l kt N : ℕ) [NeZero l] [NeZero kt] [NeZero N] (u M dd h t μ : ℝ) (j : Site l)
      (Fa : TileIndex kt kt → Finset (Site l)) (R : TileIndex kt kt → Matrix (Site l) (Site l) ℂ)
      (X S : Finset (TileIndex kt kt)) (Z : Site l → ℝ) (d : RespData l) (W ξ : Site l → ℂ)
      (cell : Site l → ℕ) (net : Finset (Site l)) (𝒬 : Site l → Finset (Finset (Site l))),
      NatScale ε l u h (4 - dd) (upT u) → EdgeGrid u (upT u) M dd h → annH u M ≤ 1 / 200 →
      u ^ (0.00016 : ℝ) ≤ t → t ≤ upT u → 5 * t ≤ annH u M * N → annH u M * N ≤ 8 * t → N ≤ l →
      (∀ a x z, R a x z ≠ 0 → x ∈ Fa a ∧ z ∈ Fa a) → S ⊆ X →
      (∀ x ∈ tileReg Fa S, ∀ z ∈ tileReg Fa (X \ S), Real.exp (10 * t) < h * torusDist x z) →
      Anderson2D.Stage.SrcRoot d → d.β = h ^ 2 * Real.exp (-t) / u →
      d.G = (fieldPencil (respHam' (tileOp R X) Z) (4 - dd) d.β d.ν)⁻¹ →
      (∀ x, ‖d.ν x‖ ≤ Real.exp (δ₁ * t)) → ChartsGood N Ca u M dd net Z →
      (∀ x y, cell x = cell y → h * torusDist x y ≤ Real.exp (-(θ * t / 32))) →
      ChartFam C cρ h t cell net 𝒬 →
      FailCol d (tilePt R S) (tileReg Fa S) θ (δ₁ * t) h t j μ W ξ →
      ∃ c ∈ net, (∃ s ∈ tileReg Fa S, h * torusDist c s ≤ 1 / 2) ∧
        ∃ L : Fin ⌊cl * t⌋₊ → Finset (Site l), IsList h u cs Cs 𝒬 c L ∧
          ∀ i, ∀ x ∈ L i, Real.exp (-(η * t)) ≤ ‖W x‖ ∧ 1 ≤ h * torusDist x j ∧
            h * torusDist c x ≤ 3 * t ∧
            ∀ y, cell x = cell y → ‖W x - W y‖ ≤ Real.exp (-(θ * t / 100)) := by
  classical
  refine ⟨1, 1, one_pos, one_pos, fun θ η hη hηθ hθ => ?_⟩
  obtain ⟨cl, cρ, C₁, hcl, hcρ, hcρ', hC₁, H⟩ := physical_list hCa (B := 1) zero_le_one
    (η := η / 4) (by positivity)
  refine ⟨min 1 (4 * cl), cρ / 4, by positivity, min_le_left _ _, by positivity, by linarith,
    fun δ₁ hδ hδη C hC => ?_⟩
  obtain ⟨t₀, ht₀, Ht⟩ := hostCharts_large hCa hη hηθ hθ hδ hδη
  have hU1 := (tendsto_rpow_atTop
    (show (0 : ℝ) < 0.00016 by norm_num)).eventually_ge_atTop (max t₀ (C₁ / 2))
  have hU2 : ∀ᶠ u : ℝ in Filter.atTop, C₁ * Real.log u ≤ 2 * u ^ (0.00016 : ℝ) := by
    have := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 0.00016 by norm_num)).bound
      (show (0 : ℝ) < 2 / C₁ by positivity)
    filter_upwards [this, Filter.eventually_ge_atTop (1 : ℝ)] with u hu h0
    rw [Real.norm_of_nonneg (Real.log_nonneg h0),
      Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _), div_mul_eq_mul_div,
      le_div_iff₀ hC₁] at hu
    linarith
  obtain ⟨U, hU⟩ := Filter.eventually_atTop.1 (hU1.and hU2)
  obtain ⟨V, hV⟩ : ∃ V, V = max U 8 := ⟨_, rfl⟩
  have hV0 : 0 < V := by rw [hV]; positivity
  refine ⟨min (1 / 8) (1 / V), lt_min (by norm_num) (by positivity), ?_⟩
  intro l kt N _ _ _ u M dd h t μ j Fa R X S Z d W ξ cell net 𝒬 hs hg hw2 ht1 ht2 hN1 hN2 hNl hRF
    hSX hsep hroot hβ hres hν hgood hcell hfam hW
  -- sizes
  have hε : 0 < min (1 / 8) (1 / V) := lt_min (by norm_num) (by positivity)
  have hVu : V ≤ u := by
    refine le_trans ?_ hs.large
    rw [le_div_iff₀ hε]
    calc V * min (1 / 8) (1 / V) ≤ V * (1 / V) := by gcongr; exact min_le_right _ _
      _ = 1 := by field_simp
  have hu8 : 8 ≤ u := ((le_max_right _ _).trans hV.ge).trans hVu
  have hu1 : 1 ≤ u := by linarith
  have hu0 : 0 < u := by linarith
  obtain ⟨hU1, hU2⟩ := hU u (((le_max_left _ _).trans hV.ge).trans hVu)
  have ht3 : t₀ ≤ t := ((le_max_left _ _).trans hU1).trans ht1
  have ht4 : C₁ / 2 ≤ t := ((le_max_right _ _).trans hU1).trans ht1
  have ht14 : 14 ≤ t := ht₀.trans ht3
  have ht0 : 0 < t := by linarith
  have htu : t + 1 ≤ u / 4 := by
    have h1 : upT u ≤ 1 / 8 * u :=
      hs.clock.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hu0.le)
    linarith
  obtain ⟨Ht1, Ht2, Ht3⟩ := Ht t ht3
  have hM0 : 0 < M := by linarith [hg.one_le]
  obtain ⟨hw0, -, hh0, -, hwh, hhw⟩ := hostCharts_mesh hu0 (by linarith) hg
  have hhw := hhw (by linarith)
  obtain ⟨w, hwdef⟩ : ∃ w, w = annH u M := ⟨_, rfl⟩
  have hgood' : ∀ c ∈ net, ∃ Y : Site N → ℝ, AnnGood Ca w u (dd / w ^ 2) Y
      fun x => Z (chartMap c x) / w ^ 2 := by rw [hwdef]; exact hgood
  have hpen := fun (c : Site l) (D : Site N → Prop) hD hrow =>
    hostCharts_eq (N := N) (dd := dd) (μ := μ) (Z := Z) (W := W)
      (q := fun y => (d.β : ℂ) * d.ν y * W y) (j := j) (c := c) (D := D) hNl hu0 hM0 hD hrow
  rw [← hwdef] at hw0 hw2 hwh hhw hN1 hN2 hpen
  -- distances at the two meshes
  have hle : ∀ x y : Site l, w * torusDist x y ≤ h * torusDist x y := fun x y =>
    mul_le_mul_of_nonneg_right hwh (Nat.cast_nonneg _)
  have hge : ∀ x y : Site l, h * torusDist x y ≤ 5 / 4 * (w * torusDist x y) := fun x y => by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hhw (Nat.cast_nonneg _)
  -- the chart at the maximum
  obtain ⟨⟨s, hsF, hs1⟩, -⟩ := hW.max
  obtain ⟨c, hcn, hcs⟩ := hfam.dense s
  obtain ⟨hinj, hiso⟩ := chartMap_dist (N := N) hNl c
  have hiso' : ∀ x y : Site N, 4 * torusDist 0 x ≤ N → 4 * torusDist 0 y ≤ N →
      torusDist (chartMap c x) (chartMap c y) = torusDist x y := fun x y hx hy => by
    have h1 := hostCharts_cen x
    have h2 := hostCharts_cen y
    exact hiso x y (by omega) (by omega) (by omega) (by omega)
  have hpre : ∀ q : Site l, w * torusDist c q ≤ t + 7 / 2 → ∃ x : Site N, chartMap c x = q ∧
      4 * torusDist 0 x ≤ N ∧ torusDist 0 x = torusDist c q := fun q hq => by
    have h1 : 4 * torusDist c q ≤ N := by
      have h2 : w * ((4 * torusDist c q : ℕ) : ℝ) ≤ w * N := by push_cast; linarith
      exact_mod_cast le_of_mul_le_mul_left h2 hw0
    have h3 : 0 < N := NeZero.pos N
    obtain ⟨x, hx, hx'⟩ := hostCharts_pre (N := N) c q (by omega)
    exact ⟨x, hx, by omega, hx'⟩
  have hcs' : w * torusDist c s ≤ 1 / 2 := (hle c s).trans hcs
  obtain ⟨a, haψ, ha4, ha0⟩ := hpre s (by linarith)
  have hin : ∀ x : Site N, w * torusDist a x ≤ t + 3 → 4 * torusDist 0 x ≤ N := fun x hx => by
    have h1 := hostCharts_tri hw0.le 0 a x
    rw [ha0] at h1
    have h2 : w * ((4 * torusDist 0 x : ℕ) : ℝ) ≤ w * N := by push_cast; linarith
    exact_mod_cast le_of_mul_le_mul_left h2 hw0
  have hN5 : 5 ≤ N := by
    have h1 : w * ((5 : ℕ) : ℝ) ≤ w * N := by push_cast; linarith
    exact_mod_cast le_of_mul_le_mul_left h1 hw0
  -- the equation on the chart
  obtain ⟨z, b, hz, heq⟩ := hpen c (fun x => w * torusDist a x ≤ t + 2)
    (fun x hx => by
      have h1 := hostCharts_cen x
      have h2 := hin x (by linarith)
      constructor <;> omega)
    (fun x hx => by
      have h1 := failCol_rows hRF hSX hroot hres hW (x := chartMap c x) fun hmem => by
        have h2 := hsep s hsF _ hmem
        rw [← haψ] at h2
        have h3 := hge (chartMap c a) (chartMap c x)
        rw [hiso' a x ha4 (hin x (by linarith))] at h2 h3
        linarith [Real.add_one_le_exp (10 * t)]
      exact h1)
  obtain ⟨f, hf⟩ : ∃ f : Site N → ℂ, f = fun x => -((w : ℂ) ^ 2)⁻¹ *
      ((d.β : ℂ) * d.ν (chartMap c x) * W (chartMap c x)) := ⟨_, rfl⟩
  have heq' : ∀ x, w * torusDist a x ≤ t + 2 → annPen w 1 (dd / w ^ 2)
      (fun x : Site N => Z (chartMap c x) / w ^ 2) (fun x => W (chartMap c x)) x =
      b * pointMass w z x + f x := fun x hx => by rw [hf]; exact heq x hx
  obtain ⟨F, hF⟩ : ∃ F, F = 8 / 5 * Real.exp (-t + 2 * (δ₁ * t)) := ⟨_, rfl⟩
  have hF0 : 0 ≤ F := by rw [hF]; positivity
  have hfF : ∀ x, ‖f x‖ ≤ F := fun x => by
    have h1 := failCol_force hW hh0 hu1 hβ hν (chartMap c x)
    rw [div_le_iff₀ (by positivity)] at h1
    rw [hf, hF]
    simp only
    rw [norm_mul, norm_neg, norm_inv, norm_pow, Complex.norm_real, Real.norm_of_nonneg hw0.le,
      inv_mul_le_iff₀ (by positivity)]
    refine h1.trans ?_
    have h2 : h ^ 2 ≤ 8 / 5 * w ^ 2 := by nlinarith
    calc Real.exp (-t + 2 * (δ₁ * t)) * h ^ 2
        ≤ Real.exp (-t + 2 * (δ₁ * t)) * (8 / 5 * w ^ 2) := by gcongr
      _ = _ := by ring
  have hFt : (2 * t + w) * F ≤ Real.exp (-(η * t)) := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ hF0) (hF ▸ Ht1)
    linarith
  -- the column with a cutoff
  obtain ⟨v, hv⟩ : ∃ v : Site N → ℂ, v = fun x =>
      if w * torusDist a x ≤ t + 1 then W (chartMap c x) else 0 := ⟨_, rfl⟩
  have hv1 : ∀ x, w * torusDist a x ≤ t + 1 → v x = W (chartMap c x) := fun x hx => by
    rw [hv]; exact ite_eq_left hx
  have hv2 : ∀ x, ¬ w * torusDist a x ≤ t + 1 → v x = 0 := fun x hx => by
    rw [hv]; exact ite_eq_right hx
  have hself : w * torusDist a a ≤ t + 1 := by
    rw [hostCharts_dist_self, Nat.cast_zero, mul_zero]
    linarith
  -- the sets on the chart
  have hQ : ∀ y : Site N, w * torusDist a y ≤ t + 1 → ∃ Q ∈ 𝒬 c, chartMap c y ∈ Q ∧
      ∀ x ∈ Q, h * torusDist (chartMap c y) x ≤ cρ / 4 / t := fun y hy => by
    refine hfam.cover c (chartMap c y) ?_
    have h1 := hostCharts_tri hh0.le c s (chartMap c y)
    have h2 := hge s (chartMap c y)
    nth_rewrite 2 [← haψ] at h2
    rw [hiso' a y ha4 (hin y (by linarith))] at h2
    linarith
  choose! Q hQ1 hQ2 hQ3 using hQ
  have hρ1 : cρ / 4 / t ≤ 1 / 1600 :=
    (div_le_self (by positivity) (by linarith)).trans (by linarith)
  have hback : ∀ y : Site N, w * torusDist a y ≤ t + 1 → ∀ x ∈ Q y, ∃ x' : Site N,
      chartMap c x' = x ∧ 4 * torusDist 0 x' ≤ N ∧ w * torusDist y x' ≤ cρ / 4 / t := by
    intro y hy x hx
    have h1 := hQ3 y hy x hx
    have h2 := (hle (chartMap c y) x).trans h1
    have h3 := hostCharts_tri hw0.le c s x
    have h4 := hostCharts_tri hw0.le s (chartMap c y) x
    have h5 : torusDist s (chartMap c y) = torusDist a y := by
      rw [← haψ]
      exact hiso' a y ha4 (hin y (by linarith))
    rw [h5] at h4
    obtain ⟨x', hx', hx4, -⟩ := hpre x (by linarith)
    refine ⟨x', hx', hx4, ?_⟩
    rwa [← hx', hiso' y x' (hin y (by linarith)) hx4] at h2
  obtain ⟨P, hP⟩ : ∃ P : Site N → Finset (Site N), P = fun y =>
      if w * torusDist a y ≤ t + 1 then Finset.univ.filter fun x => chartMap c x ∈ Q y
      else {y} := ⟨_, rfl⟩
  have hP1 : ∀ y, w * torusDist a y ≤ t + 1 → ∀ x, x ∈ P y ↔ chartMap c x ∈ Q y := fun y hy x => by
    rw [hP]
    simp only [ite_eq_left hy, Finset.mem_filter, Finset.mem_univ, true_and]
  have hP2 : ∀ y, ¬ w * torusDist a y ≤ t + 1 → P y = {y} := fun y hy => by
    rw [hP]
    simp only [ite_eq_right hy]
  have hPy : ∀ y, y ∈ P y := fun y => by
    by_cases hy : w * torusDist a y ≤ t + 1
    · exact (hP1 y hy y).2 (hQ2 y hy)
    · rw [hP2 y hy]; exact Finset.mem_singleton_self y
  obtain ⟨Y, hY⟩ := hgood' c hcn
  have h1u : Real.exp (δ₁ * t) ≤ Real.exp (1 * (4 * t)) := Real.exp_le_exp.2 (by nlinarith)
  obtain ⟨S', -, hS1, hS2⟩ := H N w u (dd / w ^ 2) (4 * t) Y
    (fun x => Z (chartMap c x) / w ^ 2) a z z b v f (Finset.univ.image P) hY hw0 hw2 hu1
    (by linarith) (by linarith) (by linarith)
    (fun x hx => by
      rw [← heq' x (by linarith)]
      refine hostCharts_pen_congr fun y hy => hv1 y ?_
      have h1 := hostCharts_tri hw0.le a x y
      have h2 : w * (torusDist x y : ℝ) ≤ w * 1 := by gcongr; exact_mod_cast hy
      linarith)
    (fun x hx => by
      rw [hv1 x (by linarith)]
      exact (hW.size.1 _).trans h1u)
    (by
      refine (hostCharts_ball_sup hw0 (by linarith) hF0 a hfF).trans (le_trans (le_of_eq ?_)
        (hFt.trans (le_of_eq ?_)))
      · ring
      · ring_nf)
    (by rw [hv1 a hself, haψ, hs1])
    (fun y _ => by
      refine ⟨P y, Finset.mem_image_of_mem _ (Finset.mem_univ y), hPy y, fun x hx => ?_⟩
      by_cases hy : w * torusDist a y ≤ t + 1
      · obtain ⟨x', h1, -, h2⟩ := hback y hy _ ((hP1 y hy x).1 hx)
        rw [← hinj h1]
        exact h2.trans (le_of_eq (by field_simp))
      · rw [hP2 y hy] at hx
        rw [Finset.mem_singleton.1 hx, hostCharts_dist_self, Nat.cast_zero, mul_zero]
        positivity)
  have hexp : Real.exp (-(η / 4 * (4 * t))) = Real.exp (-(η * t)) := by ring_nf
  rw [hexp] at hS2
  -- the number of sets
  obtain ⟨k, hk⟩ : ∃ k, k = ⌊min 1 (4 * cl) * t⌋₊ := ⟨_, rfl⟩
  have hkk : k ≤ ⌊cl * (4 * t)⌋₊ := by
    rw [hk]
    refine Nat.floor_le_floor ?_
    have := mul_le_mul_of_nonneg_right (min_le_right 1 (4 * cl)) ht0.le
    linarith
  have hS3 : ∀ i < k, ∃ y, P y = S' i := fun i hi => by
    obtain ⟨y, -, hy⟩ := Finset.mem_image.1 (hS1 i (hi.trans_le hkk))
    exact ⟨y, hy⟩
  choose! y hy using hS3
  have hlow : ∀ i < k, ∀ x ∈ P (y i), w * torusDist a x ≤ t + 1 ∧
      Real.exp (-(η * t)) ≤ ‖W (chartMap c x)‖ := fun i hi x hx => by
    have h1 := hS2.low i (hi.trans_le hkk) x (hy i hi ▸ hx)
    by_cases h2 : w * torusDist a x ≤ t + 1
    · rw [hv1 x h2] at h1
      exact ⟨h2, h1⟩
    · rw [hv2 x h2, norm_zero] at h1
      exact absurd h1 (not_le.2 (Real.exp_pos _))
  have hyg : ∀ i < k, w * torusDist a (y i) ≤ t + 1 := fun i hi => (hlow i hi _ (hPy _)).1
  -- the points of the selected sets
  have hpt : ∀ i < k, ∀ x ∈ Q (y i), ∃ x' : Site N, chartMap c x' = x ∧ x' ∈ S' i ∧
      w * torusDist a x' ≤ t + 1 ∧ Real.exp (-(η * t)) ≤ ‖W x‖ := fun i hi x hx => by
    obtain ⟨x', h1, -, -⟩ := hback (y i) (hyg i hi) x hx
    have h2 : x' ∈ P (y i) := (hP1 _ (hyg i hi) x').2 (h1.symm ▸ hx)
    obtain ⟨h3, h4⟩ := hlow i hi x' h2
    exact ⟨x', h1, hy i hi ▸ h2, h3, h1 ▸ h4⟩
  refine ⟨c, hcn, ⟨s, hsF, hcs⟩, ?_⟩
  rw [← hk]
  refine ⟨fun i => Q (y i), ⟨fun i => hQ1 _ (hyg i i.isLt), fun i i' hii => ?_,
    hostCharts_primary hh0 (y := fun i => chartMap c (y i)) (fun i => hQ2 _ (hyg i i.isLt))
      (fun i x hx => (hQ3 _ (hyg i i.isLt) x hx).trans (by linarith)) (fun i i' hii => ?_)
      fun i i' => ?_⟩, fun i x hx => ?_⟩
  · refine Finset.disjoint_left.2 fun x hx hx' => ?_
    obtain ⟨x₁, h1, h2, -, -⟩ := hpt i i.isLt x hx
    obtain ⟨x₂, h3, h4, -, -⟩ := hpt i' i'.isLt x hx'
    rw [← hinj (h1.trans h3.symm)] at h4
    have hne : (i : ℕ) ≠ i' := fun h => hii (Fin.ext h)
    have h5 := hS2.separate i (i.isLt.trans_le hkk) i' (i'.isLt.trans_le hkk) hne x₁ h2 x₁ h4
    rw [hostCharts_dist_self, Nat.cast_zero, mul_zero] at h5
    have h6 : 0 < |((i : ℕ) : ℝ) - ((i' : ℕ) : ℝ)| :=
      abs_pos.2 (sub_ne_zero.2 (by exact_mod_cast hne))
    linarith
  · refine le_trans ?_ (hle (chartMap c (y i)) (chartMap c (y i')))
    rw [hiso' _ _ (hin _ (by linarith [hyg i i.isLt])) (hin _ (by linarith [hyg i' i'.isLt]))]
    exact hS2.separate i (i.isLt.trans_le hkk) i' (i'.isLt.trans_le hkk) hii (y i)
      (hy i i.isLt ▸ hPy _) (y i') (hy i' i'.isLt ▸ hPy _)
  · have h1 := hge (chartMap c (y i)) (chartMap c (y i'))
    rw [hiso' _ _ (hin _ (by linarith [hyg i i.isLt]))
      (hin _ (by linarith [hyg i' i'.isLt]))] at h1 ⊢
    have h2 := hostCharts_tri hw0.le (y i) a (y i')
    rw [hostCharts_dist_comm (y i) a] at h2
    linarith [hyg i i.isLt, hyg i' i'.isLt]
  · obtain ⟨x', hxx, hxS, hxa, hxW⟩ := hpt i i.isLt x hx
    have hx4 := hin x' (by linarith)
    have hzx := (hS2.source i (i.isLt.trans_le hkk) x' hxS).1
    have hsx : torusDist s x = torusDist a x' := by
      rw [← haψ, ← hxx]
      exact hiso' a x' ha4 hx4
    have hcx := hostCharts_tri hw0.le c s x
    rw [hsx] at hcx
    refine ⟨hxW, ?_, ?_, fun x₁ hx₁ => ?_⟩
    · by_contra hcon
      push Not at hcon
      have h1 := hostCharts_tri hw0.le c x j
      have h2 := hle x j
      obtain ⟨z₀, hz₀, hz4, -⟩ := hpre j (by linarith)
      rw [← hxx, ← hz₀, hiso' x' z₀ hx4 hz4, ← hz z₀ hz₀, hostCharts_dist_comm] at h2 hcon
      linarith
    · have h1 := hostCharts_tri hh0.le c s x
      have h2 := hge s x
      rw [hsx] at h1 h2
      linarith
    · have h1 := hcell x x₁ hx₁
      have h2 := (hle x x₁).trans h1
      have h3 := hostCharts_tri hw0.le c x x₁
      obtain ⟨y', hy', hy4, -⟩ := hpre x₁ (by linarith)
      rw [← hxx, ← hy', hiso' x' y' hx4 hy4] at h2
      have h4 := AnnGood.oscillation hY hCa.le hw0 hw2 (x := x') (y := y')
        (v := fun x => W (chartMap c x)) (f := f) (A := Real.exp (δ₁ * t)) (B := 1)
        (fun x₂ hx₂ => by
          have h5 := hostCharts_tri hw0.le a x' x₂
          rw [heq' x₂ (by linarith), pointMass, ite_eq_right, mul_zero, zero_add]
          intro h6
          rw [h6, hostCharts_dist_comm] at hx₂
          linarith)
        (fun x₂ _ => hW.size.1 _)
        (by
          refine (hostCharts_ball_sup hw0 zero_le_one hF0 x' hfF).trans (le_trans ?_
            (hFt.trans (Real.exp_le_one_iff.2 (by linarith [mul_pos hη ht0]))))
          exact mul_le_mul_of_nonneg_right (by linarith) hF0)
        (by linarith)
      rw [← hxx, ← hy']
      refine h4.trans (le_trans ?_ Ht3)
      gcongr

end AndersonEdge
