module

public import AndersonEdge.Assembly.Path

/-!
# The terminal potential

§43.5 [sub:joint-5]: at the time `T` the native potential has the law of the model.
-/

@[expose] public section

open MeasureTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Spatial

noncomputable section

namespace AndersonEdge

open ProbabilityTheory

/-- The terminal law on a grid whose physical times are `0` at the node `n₀` and `T` at the last
node, with `h² = uγ`, (15.4) [eq:dictionary]: the potential at the last node, multiplied by `√M`,
has the law of the model, §43.5 [sub:joint-5]. -/
private theorem terminal_grid {H : HostPar} (hu : 0 < H.u) (hT : 0 < H.T) (hM : 0 < H.M)
    {l n : ℕ} [NeZero l] {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]
    (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (g : GridNodes n) {n₀ : ℕ}
    (hn : n₀ ≤ n) (h0 : physTime g H.h n₀ = 0) (h1 : physTime g H.h n = H.T) :
    Measurable (fun ω : GridSpace (Site l) n Ωs => fun x =>
        √H.M * (nodePt g H.u n₀ n ω).1 x) ∧
      (gridMeasure P).map (fun ω => fun x => √H.M * (nodePt g H.u n₀ n ω).1 x) =
        noiseLaw l := by
  have hX : Measurable (fun ω : GridSpace (Site l) n Ωs => (nodePt g H.u n₀ n ω).1) := by
    refine Measurable.of_eval fun x => ?_
    simp only [nodePt, nativeX, gridX]
    refine Measurable.sub ?_ ?_ <;>
    · refine Finset.measurable_sum _ fun j _ => ?_
      split_ifs <;> fun_prop
  have hS : Measurable (fun w : Site l → ℝ => fun x => √H.M * w x) := by fun_prop
  refine ⟨hS.comp hX, ?_⟩
  have hexp : 0 < 1 - Real.exp (-H.T) := by
    have : Real.exp (-H.T) < 1 := Real.exp_lt_one_iff.2 (by linarith)
    linarith
  have hγ : 0 < edgeVar H.M H.T := by
    unfold edgeVar
    positivity
  have hlog : 2 * Real.log H.h = Real.log (H.u * edgeVar H.M H.T) := by
    unfold HostPar.h edgeLog
    rw [Real.log_exp]
    ring
  have hv : remVar (1 / H.u) (gridTime g n₀) - remVar (1 / H.u) (gridTime g n) = 1 / H.M := by
    have ht0 : gridTime g n₀ = -Real.log (H.u * edgeVar H.M H.T) := by
      unfold physTime at h0
      linarith
    have ht1 : gridTime g n = H.T - Real.log (H.u * edgeVar H.M H.T) := by
      unfold physTime at h1
      linarith
    have huγ : 0 < H.u * edgeVar H.M H.T := mul_pos hu hγ
    rw [ht0, ht1, remVar, remVar, neg_neg, neg_sub, Real.exp_sub, Real.exp_log huγ]
    unfold edgeVar
    rw [Real.exp_neg] at hexp ⊢
    have hT' : Real.exp H.T - 1 ≠ 0 := by
      have := Real.one_lt_exp_iff.2 hT
      linarith
    field_simp
  have hlaw : (gridMeasure P).map (fun ω : GridSpace (Site l) n Ωs => (nodePt g H.u n₀ n ω).1) =
      Measure.pi fun _ : Site l => gaussianReal 0 (1 / H.M).toNNReal := by
    have h := (gridX_increment (ι := Site l) P g (one_div_pos.2 hu)
      ⟨n₀, Nat.lt_succ_of_le hn⟩ (Fin.last n) (Fin.le_last _)).2
    have e0 : g.time ⟨n₀, Nat.lt_succ_of_le hn⟩ = gridTime g n₀ := by
      simp only [gridTime, min_eq_left hn]
    have e1 : g.time (Fin.last n) = gridTime g n := by
      simp only [gridTime, min_self, Fin.last]
    rw [e0, e1, hv] at h
    exact h
  refine (Measure.map_map (μ := gridMeasure P) hS hX).symm.trans ?_
  rw [hlaw, noiseLaw,
    Measure.pi_map_pi (μ := fun _ : Site l => gaussianReal 0 (1 / H.M).toNNReal)
      (f := fun _ y => √H.M * y) fun _ => by fun_prop]
  refine congrArg Measure.pi (funext fun _ => ?_)
  rw [gaussianReal_map_const_mul, mul_zero]
  refine congrArg (gaussianReal 0) (NNReal.eq ?_)
  rw [NNReal.coe_mul, NNReal.coe_mk, NNReal.coe_one,
    Real.coe_toNNReal _ (one_div_pos.2 hM).le, Real.sq_sqrt hM.le, mul_one_div_cancel hM.ne']

/-- The law of the terminal native potential in the unit of the model: independent standard Gaussian
variables, since the variance `γ − β_T` is `1/M`, §43.5 [sub:joint-5]. -/
theorem last_node_law {A₀ κ a ε N0 AF D : ℝ} {𝒞 : SiteFam} {K : StageConst} {H : HostPar}
    {l kt n : ℕ} [NeZero l] [NeZero kt]
    {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)] (Q : AsmPath l kt n Ωs)
    (hu : 0 < H.u) (hT : 0 < H.T) (hM : 0 < H.M) (h : Q.Ok K H A₀ κ 𝒞 a ε N0 AF D) :
    Measurable (fun ω : GridSpace (Site l) n Ωs => fun x =>
        √H.M * (nodePt Q.g H.u Q.n₀ n ω).1 x) ∧
      (gridMeasure Q.P).map (fun ω => fun x => √H.M * (nodePt Q.g H.u Q.n₀ n ω).1 x) =
        noiseLaw l := by
  obtain ⟨Ng, x, hg⟩ := h.grid
  have := Q.prob
  exact terminal_grid hu hT hM Q.P Q.g hg.start.1 hg.start.2 hg.last

end AndersonEdge
