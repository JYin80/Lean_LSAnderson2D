module

public import AndersonEdge.Leg.Clock
public import AndersonEdge.Leg.Record
public import AndersonEdge.Native.Scale
public import AndersonEdge.Restart.FormMax
public import Mathlib.Probability.Independence.Basic

/-!
# The event of the native potential

§24.1 [sub:native-legs-1]: the native potential in the clock (15.4) [eq:dictionary], the event `𝓗`
of (22.2) [eq:G28] and (22.3) [eq:G29] at every node, its unconditional failure `e^{−D₀u}`, and the
potential of a run on it.
-/

@[expose] public section

open Matrix MeasureTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Spatial

noncomputable section

namespace AndersonEdge

variable {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type}

/-- The native potential at the node `k`: the increments from the node `n₀` of the time
`X = −2 log h` on, which is the physical time zero, (15.4) [eq:dictionary]. -/
def nativeX (g : GridNodes n) (γ : ℝ) (n₀ k : ℕ) (ω : GridSpace (Site l) n Ωs) (x : Site l) : ℝ :=
  gridX g γ k ω x - gridX g γ n₀ ω x

/-- The event `𝓗` of §24.1 [sub:native-legs-1]: (22.2) [eq:G28] and (22.3) [eq:G29] with constants
`u^κ` for the native potential at every node from `n₀` to the end. It contains no mark. -/
def natEvent (g : GridNodes n) (γ h κ u : ℝ) (n₀ : ℕ) : Set (GridSpace (Site l) n Ωs) :=
  {ω | ∀ k, n₀ ≤ k → k ≤ n → LocalGood h (u ^ κ) 0 (u ^ κ) (nativeX g γ n₀ k ω)}

variable [∀ k, MeasurableSpace (Ωs k)]

/-- The bounds (22.2) [eq:G28] and (22.3) [eq:G29] are monotone in their two constants. -/
private theorem natEvent_good_mono {h a a' K K' : ℝ} (hh : 0 ≤ h) (ha : a ≤ a') (hK : K ≤ K')
    {Z : Site l → ℝ} (H : LocalGood h a 0 K Z) : LocalGood h a' 0 K' Z := by
  refine ⟨fun x m₁ m₂ h1 h2 h3 h4 f g => (H.box x m₁ m₂ h1 h2 h3 h4 f g).trans ?_,
    fun f => (H.full f).trans ?_⟩
  · have : 0 ≤ h * max (m₁ : ℝ) m₂ + 0 := by
      rw [add_zero]; exact mul_nonneg hh (le_max_of_le_left (Nat.cast_nonneg _))
    gcongr
  · gcongr

omit [NeZero l] in
/-- (15.4) [eq:dictionary]: the native potential after the node `n₀` is the native diagonal of the
shifted grid `g₁` at the total variance `γ`, `e^{−X} = uγ`, on the draws from `n₀` on. -/
private theorem natEvent_tail_value {n₀ n₁ : ℕ} {Ωt : Fin (n₀ + n₁ + 1) → Type}
    (g : GridNodes (n₀ + n₁)) (g₁ : GridNodes n₁) {u γ : ℝ} (hu : 0 < u) (hγ : 0 < γ)
    (hg : ∀ j ≤ n₁, gridTime g (n₀ + j) = edgeLog u γ + gridTime g₁ j) (j : ℕ)
    (ω : GridSpace (Site l) (n₀ + n₁) Ωt) :
    nativeX g (1 / u) n₀ (n₀ + j) ω =
      gridX g₁ γ j ((fun _ => (), fun i => ω.2.1 (Fin.natAdd n₀ i), ω.2.2) :
        GridSpace (Site l) n₁ fun _ => Unit) := by
  funext x
  unfold nativeX gridX
  rw [Fin.sum_univ_add, Fin.sum_univ_add]
  have h1 : ∀ i : Fin n₀, ((Fin.castAdd n₁ i : Fin (n₀ + n₁)) : ℕ) < n₀ + j ∧
      ((Fin.castAdd n₁ i : Fin (n₀ + n₁)) : ℕ) < n₀ := fun i => by
    rw [Fin.val_castAdd]; omega
  have h2 : ∀ i : Fin n₁, ¬ ((Fin.natAdd n₀ i : Fin (n₀ + n₁)) : ℕ) < n₀ := fun i => by
    rw [Fin.val_natAdd]; omega
  simp only [(h1 _).1, (h1 _).2, h2, ite_true, ite_false, Finset.sum_const_zero, add_zero,
    add_sub_cancel_left]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h3 : (((Fin.natAdd n₀ i : Fin (n₀ + n₁)) : ℕ) < n₀ + j) ↔ (i : ℕ) < j := by
    rw [Fin.val_natAdd]; omega
  have h4 : g.stepVar (1 / u) (Fin.natAdd n₀ i) = g₁.stepVar γ i := by
    have := clock_stepVar g₁ g hu hγ hg i
    unfold GridNodes.stepVarN at this
    rw [dite_eq_left (show n₀ + (i : ℕ) < n₀ + n₁ by omega), dite_eq_left i.isLt] at this
    exact this
  simp only [h3, h4]

/-- The draws from the node `n₀` on have the law of the draws of a grid with `n₁` steps: an event
of the latter has at most the same probability when read on the former. -/
private theorem natEvent_tail_le {n₀ n₁ : ℕ} {Ωt : Fin (n₀ + n₁ + 1) → Type}
    [∀ k, MeasurableSpace (Ωt k)] (P : ∀ k, Measure (Ωt k)) [∀ k, IsProbabilityMeasure (P k)]
    (S : Set (GridSpace (Site l) n₁ fun _ => Unit)) :
    gridMeasure P ((fun ω : GridSpace (Site l) (n₀ + n₁) Ωt =>
        ((fun _ => (), fun i => ω.2.1 (Fin.natAdd n₀ i), ω.2.2) :
          GridSpace (Site l) n₁ fun _ => Unit)) ⁻¹' S) ≤
      gridMeasure (fun _ => Measure.dirac ()) S := by
  have : IsProbabilityMeasure (stdGauss (Site l)) := by unfold stdGauss; infer_instance
  have hd : MeasurePreserving (fun (d : Fin (n₀ + n₁) → Site l → ℝ) (i : Fin n₁) =>
      d (Fin.natAdd n₀ i)) (Measure.pi fun _ => stdGauss (Site l))
      (Measure.pi fun _ => stdGauss (Site l)) := by
    refine ⟨by fun_prop, ?_⟩
    have hi := (ProbabilityTheory.iIndepFun_pi (μ := fun _ : Fin (n₀ + n₁) => stdGauss (Site l))
      (X := fun _ x => x) fun _ => aemeasurable_id).precomp (Fin.natAdd_injective n₁ n₀)
    have := (ProbabilityTheory.iIndepFun_iff_map_fun_eq_pi_map
      (fun i => (measurable_pi_apply (Fin.natAdd n₀ i)).aemeasurable)).1 hi
    refine this.trans (congrArg Measure.pi (funext fun i => ?_))
    exact (measurePreserving_eval (fun _ : Fin (n₀ + n₁) => stdGauss (Site l)) _).map_eq
  have hs : MeasurePreserving (fun (_ : ∀ k, Ωt k) (_ : Fin (n₁ + 1)) => ()) (Measure.pi P)
      (Measure.pi fun _ => Measure.dirac ()) := by
    refine ⟨measurable_const, ?_⟩
    rw [Measure.map_const, measure_univ, one_smul]
    refine Measure.ext fun s _ => ?_
    rcases s.eq_empty_or_nonempty with rfl | hs
    · simp
    · rw [hs.eq_univ, measure_univ, measure_univ]
  have hp : MeasurePreserving (fun ω : GridSpace (Site l) (n₀ + n₁) Ωt =>
      ((fun _ => (), fun i => ω.2.1 (Fin.natAdd n₀ i), ω.2.2) :
        GridSpace (Site l) n₁ fun _ => Unit)) (gridMeasure P)
      (gridMeasure fun _ => Measure.dirac ()) :=
    hs.prod (hd.prod (MeasurePreserving.id _))
  exact (Measure.le_map_apply hp.measurable.aemeasurable S).trans_eq (by rw [hp.map_eq])

/-- The unconditional failure `P(𝓗ᶜ) ≤ e^{−D₀u}` of §24.1 [sub:native-legs-1], for every `D₀`. -/
theorem natEvent_prob (κ D₀ : ℝ) (hκ : 3 ≤ κ) (hD : 0 < D₀) : ∃ u₀ : ℝ,
    ∀ (l : ℕ) [NeZero l] (u h E : ℝ), u₀ ≤ u → RestartScale l u h E → Real.log l ≤ 14 * u →
    ∀ (n : ℕ) (g : GridNodes n) (n₀ : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)], n₀ ≤ n →
      gridTime g n₀ = -(2 * Real.log h) →
      gridMeasure P (natEvent g (1 / u) h κ u n₀ : Set (GridSpace (Site l) n Ωs))ᶜ ≤
        ENNReal.ofReal (Real.exp (-(D₀ * u))) := by
  obtain ⟨C, hC, H⟩ := localGood_grid 1 14 one_pos (by norm_num)
  refine ⟨max 1 (C * max D₀ 1), fun l _ u h E hu hs hlog n g n₀ Ωt _ P _ hn hX => ?_⟩
  obtain ⟨n₁, rfl⟩ := Nat.exists_eq_add_of_le hn
  obtain ⟨M, hM⟩ : ∃ M, M = max D₀ 1 := ⟨_, rfl⟩
  have hM1 : 1 ≤ M := hM ▸ le_max_right _ _
  have hu1 : 1 ≤ u := (le_max_left _ _).trans hu
  have hu0 : 0 < u := by linarith
  have hCM : C * M ≤ u := hM ▸ (le_max_right _ _).trans hu
  have hh : 0 < h := hs.mesh.1
  have hγ : 0 < h ^ 2 / u := by positivity
  obtain ⟨g₁, hg₁⟩ : ∃ g₁ : GridNodes n₁,
      ∀ j ≤ n₁, gridTime g₁ j = gridTime g (n₀ + j) - gridTime g n₀ := by
    refine ⟨⟨fun j => g.time ⟨n₀ + j, by omega⟩ - g.time ⟨n₀, by omega⟩, by simp,
      fun a b hab => ?_⟩, fun j hj => ?_⟩
    · exact sub_lt_sub_right (g.strictMono (Fin.mk_lt_mk.2 (Nat.add_lt_add_left hab n₀))) _
    · unfold gridTime
      simp only [min_eq_left hj, min_eq_left (Nat.add_le_add_left hj n₀),
        min_eq_left (Nat.le_add_right n₀ n₁)]
  have hedge : edgeLog u (h ^ 2 / u) = -(2 * Real.log h) := by
    rw [edgeLog, mul_div_cancel₀ _ hu0.ne', Real.log_pow]; norm_num
  have hg : ∀ j ≤ n₁, gridTime g (n₀ + j) = edgeLog u (h ^ 2 / u) + gridTime g₁ j :=
    fun j hj => by rw [hedge, hg₁ j hj, hX]; ring
  have hqu : u ≤ M * u := le_mul_of_one_le_left hu0.le hM1
  have hbad := H l u h E (M * u) hs hlog hqu n₁ g₁ (h ^ 2 / u) (fun _ => Unit)
    (fun _ => Measure.dirac ()) hγ (by rw [one_mul])
  have h3 : u ^ 3 ≤ u ^ κ := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hu1 (by exact_mod_cast hκ)
  have hC0 : 0 ≤ C := by linarith
  have hbox : C * Real.sqrt (M * u * u) ≤ u ^ κ := by
    have h1 : Real.sqrt (M * u * u) ≤ M * u := by
      rw [Real.sqrt_le_left (by positivity)]
      calc M * u * u = M * u ^ 2 := by ring
        _ ≤ M ^ 2 * u ^ 2 := by gcongr; exact le_self_pow₀ hM1 two_ne_zero
        _ = (M * u) ^ 2 := by ring
    calc C * Real.sqrt (M * u * u) ≤ C * (M * u) := by gcongr
      _ = C * M * u := by ring
      _ ≤ u * u := by gcongr
      _ = u ^ 2 := by ring
      _ ≤ u ^ 3 := pow_le_pow_right₀ hu1 (by norm_num)
      _ ≤ _ := h3
  have hfull : C * (M * u * u) ≤ u ^ κ := by
    calc C * (M * u * u) = C * M * u ^ 2 := by ring
      _ ≤ u * u ^ 2 := by gcongr
      _ = u ^ 3 := by ring
      _ ≤ _ := h3
  refine le_trans (measure_mono ?_) ((natEvent_tail_le P _).trans (hbad.trans
    (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (neg_le_neg ?_)))))
  · intro ω hω
    by_contra hc
    refine hω fun k hk hkn => ?_
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [natEvent_tail_value g g₁ hu0 hγ hg j ω]
    refine natEvent_good_mono hh.le hbox hfull ?_
    by_contra hb
    exact hc ⟨j, by omega, hb⟩
  · exact mul_le_mul_of_nonneg_right (hM ▸ le_max_left _ _) hu0.le

/-- (22.2) [eq:G28] and (22.3) [eq:G29] at one node `k` are an event of the past of `k`. -/
theorem natEvent_node (g : GridNodes n) (γ h a δ K : ℝ) {n₀ k : ℕ} (hk : n₀ ≤ k) :
    MeasurableSet[gridPast k]
      {ω : GridSpace (Site l) n Ωs | LocalGood h a δ K (nativeX g γ n₀ k ω)} := by
  let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast k
  have hm : Measurable (nativeX g γ n₀ k : GridSpace (Site l) n Ωs → Site l → ℝ) := by
    refine Measurable.of_eval fun x => ?_
    have h1 := (measurable_pi_apply x).comp
      (Stage.stp_gridX_measurable (Ωs := Ωs) (l := l) g γ (le_refl k))
    have h2 := (measurable_pi_apply x).comp
      (Stage.stp_gridX_measurable (Ωs := Ωs) (l := l) g γ hk)
    exact h1.sub h2
  exact hm (localGood_closed h a δ K).measurableSet

/-- The event `𝓗` of §24.1 [sub:native-legs-1] is measurable. -/
theorem natEvent_measurable (g : GridNodes n) (γ h κ u : ℝ) (n₀ : ℕ) :
    MeasurableSet (natEvent g γ h κ u n₀ : Set (GridSpace (Site l) n Ωs)) := by
  have e : (natEvent g γ h κ u n₀ : Set (GridSpace (Site l) n Ωs)) =
      ⋂ (k : ℕ) (_ : n₀ ≤ k) (_ : k ≤ n),
        {ω | LocalGood h (u ^ κ) 0 (u ^ κ) (nativeX g γ n₀ k ω)} := by
    ext ω; simp only [natEvent, Set.mem_ofPred_eq, Set.mem_iInter]
  rw [e]
  refine MeasurableSet.iInter fun k => MeasurableSet.iInter fun hk =>
    MeasurableSet.iInter fun _ => ?_
  exact gridPast_le k _ (natEvent_node g γ h (u ^ κ) 0 (u ^ κ) hk)

/-- A run that starts at the native potential has the native potential at every alive node,
§24.1 [sub:native-legs-1]. -/
theorem nativeX_state (L : Leg l n Ωs) {n₀ j : ℕ} (hj : L.k₀ + j ≤ n)
    {ω : GridSpace (Site l) n Ωs} (h0 : L.z₀ ω = nativeX L.g L.γ n₀ L.k₀ ω)
    (hω : (L.st ω j).1 = true) : (L.st ω j).2 = nativeX L.g L.γ n₀ (L.k₀ + j) ω := by
  induction j with
  | zero => exact h0
  | succ j ih =>
    have hk : L.k₀ + j < n := by omega
    unfold Run.st at hω ih ⊢
    rw [frozenSeq] at hω ⊢
    dsimp only at hω ⊢
    split_ifs at hω ⊢ with hc
    dsimp only
    rw [ih (by omega) hc.1]
    funext x
    have := congrFun (gridX_succ_sub L.g L.γ (L.k₀ + j) hk ω) x
    simp only [Pi.sub_apply] at this
    simp only [nativeX, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ← Nat.add_assoc]
    linarith

end AndersonEdge
