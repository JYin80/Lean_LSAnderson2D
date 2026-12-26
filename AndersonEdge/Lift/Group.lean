module

public import AndersonEdge.Lift.Moment
public import AndersonEdge.Restart.FormSum

/-!
# Grouping one endpoint with arbitrary polynomial precision

§23.2 [sub:warm-lift-2]: the form bounds of the original and of the grouped potential at the order
`Cu⁴` of the moment, (23.6) [eq:G45] for the moments of order `u`, and the comparison of all entries
with failure `e^{−a₁u}`.
-/

@[expose] public section

open Matrix MeasureTheory
open Anderson2D Anderson2D.Flow Anderson2D.Spatial

noncomputable section

namespace AndersonEdge

/-! ### The two potentials -/

/-- The form bound (22.3) [eq:G29] is monotone in its lower order coefficient. -/
private lemma group_pot_mono {l : ℕ} [NeZero l] {κ κ' : ℝ} {Z : Site l → ℝ} (hZ : PotForm κ Z)
    (h : κ ≤ κ') : PotForm κ' Z := fun f => (hZ f).trans (by gcongr)

/-- The grouped potential of §23.2 [sub:warm-lift-2] depends continuously on the potential. -/
private lemma group_continuous {l : ℕ} [NeZero l] (cg : CellGrid l) (o : Site l → Site l)
    (n : ℝ) : Continuous (groupField cg o n) := by
  refine continuous_pi fun x => ?_
  unfold groupField
  split_ifs <;> fun_prop

/-- The law of the potential with independent coordinates is a probability measure. -/
private lemma group_prob {l : ℕ} [NeZero l] (v : Site l → ℝ) :
    IsProbabilityMeasure (fieldLaw v) := by
  unfold fieldLaw
  infer_instance

/-- The law of the grouped potential of §23.2 [sub:warm-lift-2]: independent coordinates with the
variances `n²v` at the representatives. -/
private lemma group_law {l : ℕ} [NeZero l] {cg : CellGrid l} {o : Site l → Site l} {n v : ℝ}
    (hs : CellSampling cg o n) (hv : 0 ≤ v) :
    (fieldLaw fun _ : Site l => v).map (groupField cg o n) = fieldLaw (groupVar o n v) := by
  have := group_prob (fun _ : Site l => v)
  have h := (pairPath_law (τ := 0) hs hv le_rfl zero_le_one).2
  have e : (fun p : (Site l → ℝ) × (Site l → ℝ) => (pairPath cg o n 0 p).2) =
      groupField cg o n ∘ Prod.snd := by
    funext p x
    simp [pairPath]
  rwa [e, ← Measure.map_map (group_continuous cg o n).measurable measurable_snd,
    Measure.map_snd_prod, measure_univ, one_smul] at h

/-- The two events of failure `e^{−(a+1)u}` have total probability at most `e^{−au}` for `u ≥ 1`,
§23.2 [sub:warm-lift-2]. -/
private lemma group_two_exp {a u : ℝ} (hu : 1 ≤ u) :
    Real.exp (-((a + 1) * u)) + Real.exp (-((a + 1) * u)) ≤ Real.exp (-(a * u)) := by
  have e : Real.exp (-((a + 1) * u)) = Real.exp (-(a * u)) * Real.exp (-u) := by
    rw [← Real.exp_add]
    ring_nf
  have h2 : Real.exp (-u) ≤ 1 / 2 := by
    rw [Real.exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le two_pos (by linarith [Real.add_one_le_exp u])
  have h3 := mul_le_mul_of_nonneg_left h2 (Real.exp_pos (-(a * u))).le
  rw [e]
  linarith

/-- The bounds (22.2) [eq:G28] and (22.3) [eq:G29] at the order `C₁u⁴` of the moment, §23.2
[sub:warm-lift-2]: outside probability `e^{−a₁u}` the original and the grouped potential are small
against `4 − A` at the scale `u⁶h²`. The mesh power enters only through `δ ≤ u^{−3}`. -/
theorem group_form (Cl a₁ : ℝ) (hCl : 0 < Cl) (ha₁ : 0 < a₁) : ∃ u₀ : ℝ, ∀ (l : ℕ) [NeZero l]
    (u h E n v : ℝ) (cg : CellGrid l) (o : Site l → Site l), u₀ ≤ u → RestartScale l u h E →
    Real.log l ≤ Cl * u → CellSampling cg o n → h * n ≤ u ^ (-(3 : ℝ)) → h ≤ (h * n) ^ 2 →
    0 ≤ v → v ≤ 2 * h ^ 2 / u →
      (fieldLaw fun _ : Site l => v) {X | ¬ (PotForm (u ^ 6 * h ^ 2) X ∧
        PotForm (u ^ 6 * h ^ 2) (groupField cg o n X))} ≤
          ENNReal.ofReal (Real.exp (-(a₁ * u))) := by
  obtain ⟨Cm, hCm, Hm⟩ := packVar_mix
  obtain ⟨C₁, hC₁, H₁⟩ := localGood_tail 2 Cl two_pos hCl
  obtain ⟨C₂, hC₂, H₂⟩ := localGood_tail (Cm * 2) Cl (mul_pos hCm two_pos) hCl
  refine ⟨max C₁ C₂ * (a₁ + 1), fun l _ u h E n v cg o hu hrs hlog hs hδ hhδ hv0 hv => ?_⟩
  have hu1 := hrs.size
  have hu0 : 0 < u := by linarith
  obtain ⟨hh, hh1⟩ := hrs.mesh
  have hn : 0 ≤ h * n := mul_nonneg hh.le (by linarith [hs.side.1])
  have h1u : C₁ * (a₁ + 1) ≤ u :=
    (mul_le_mul_of_nonneg_right (le_max_left C₁ C₂) (by linarith)).trans hu
  have h2u : C₂ * (a₁ + 1) ≤ u :=
    (mul_le_mul_of_nonneg_right (le_max_right C₁ C₂) (by linarith)).trans hu
  obtain ⟨q, hq⟩ : ∃ q, q = (a₁ + 1) * u := ⟨_, rfl⟩
  have huq : u ≤ q := hq ▸ le_mul_of_one_le_left hu0.le (by linarith)
  -- the lower order coefficient at the order `q`
  have hK : ∀ C : ℝ, C * (a₁ + 1) ≤ u → C * (q * u) * h ^ 2 ≤ u ^ 6 * h ^ 2 := fun C hC => by
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg h)
    calc C * (q * u) = C * (a₁ + 1) * u ^ 2 := by rw [hq]; ring
      _ ≤ u * u ^ 2 := mul_le_mul_of_nonneg_right hC (sq_nonneg u)
      _ = u ^ 3 := by ring
      _ ≤ u ^ 6 := pow_le_pow_right₀ hu1 (by norm_num)
  -- the condition on the side of the cells
  have hδ3 : h * n ≤ (u ^ 3)⁻¹ := by
    have e : u ^ (-(3 : ℝ)) = (u ^ 3)⁻¹ := by
      rw [Real.rpow_neg hu0.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact e ▸ hδ
  have hcond : C₂ * Real.sqrt (q * u) * (h * n) ≤ 1 := by
    have h1 : Real.sqrt (q * u) ≤ (a₁ + 1) * u := by
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      have : 0 ≤ a₁ * ((a₁ + 1) * u ^ 2) := by positivity
      rw [hq]
      linarith
    have h2 : C₂ * Real.sqrt (q * u) ≤ u ^ 2 :=
      calc C₂ * Real.sqrt (q * u) ≤ C₂ * ((a₁ + 1) * u) := by gcongr
        _ = C₂ * (a₁ + 1) * u := by ring
        _ ≤ u * u := mul_le_mul_of_nonneg_right h2u hu0.le
        _ = u ^ 2 := (sq u).symm
    calc C₂ * Real.sqrt (q * u) * (h * n) ≤ u ^ 2 * (u ^ 3)⁻¹ :=
          mul_le_mul h2 hδ3 hn (sq_nonneg u)
      _ = u⁻¹ := by field_simp
      _ ≤ 1 := inv_le_one_of_one_le₀ hu1
  have hX := H₁ l u h E 0 q (fun _ => v) hrs hlog le_rfl (Or.inl rfl) (fun _ => hv0)
    (packVar_native hh hu0 hv0 hv) huq
  obtain ⟨hnn, hpack⟩ := Hm l h u 2 v n 0 cg o hh hu0 hv0 hv hs le_rfl zero_le_one
  have e0 : mixVar o n v 0 = groupVar o n v := funext fun x => by simp [mixVar]
  have hY := H₂ l u h E (h * n) q (mixVar o n v 0) hrs hlog hn (Or.inr ⟨hhδ, hcond⟩) hnn hpack
    huq
  rw [e0, ← group_law hs hv0] at hY
  have hY' := (Measure.le_map_apply (group_continuous cg o n).measurable.aemeasurable _).trans hY
  refine (measure_mono (t := {X | ¬ LocalGood h (C₁ * Real.sqrt (q * u)) 0 (C₁ * (q * u)) X} ∪
      groupField cg o n ⁻¹'
        {Z | ¬ LocalGood h (C₂ * Real.sqrt (q * u)) (h * n) (C₂ * (q * u)) Z})
    fun X hbad => ?_).trans ((measure_union_le _ _).trans ((add_le_add hX hY').trans ?_))
  · by_contra hc
    simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_preimage, not_or, not_not] at hc
    exact hbad ⟨group_pot_mono hc.1.full (hK C₁ h1u), group_pot_mono hc.2.full (hK C₂ h2u)⟩
  · rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le, hq]
    exact ENNReal.ofReal_le_ofReal (group_two_exp hu1)

/-! ### The moment of the change of one entry -/

/-- `E g^θ ≤ (E g)^θ` on a probability space, `0 ≤ θ ≤ 1`, before (23.6) [eq:G45]. -/
private lemma group_jensen {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {g : α → ℝ} (hg : ∀ x, 0 ≤ g x) (hgi : Integrable g μ) {θ : ℝ}
    (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (hgθ : Integrable (fun x => g x ^ θ) μ) :
    ∫ x, g x ^ θ ∂μ ≤ (∫ x, g x ∂μ) ^ θ := by
  obtain ⟨s, hs⟩ : ∃ s, s = ∫ x, g x ∂μ := ⟨_, rfl⟩
  rw [← hs]
  have hs0 : 0 ≤ s := hs ▸ integral_nonneg hg
  rcases hs0.eq_or_lt with hz | hz
  · have hae : g =ᵐ[μ] 0 := (integral_eq_zero_iff_of_nonneg hg hgi).1 (hs ▸ hz.symm)
    rw [integral_congr_ae (g := fun _ => (0 : ℝ) ^ θ)
      (hae.mono fun x hx => by simp only [hx, Pi.zero_apply]), ← hz]
    simp
  · have key : ∀ x, g x ^ θ ≤ s ^ θ * (θ * (g x / s) + (1 - θ)) := fun x => by
      have h := Real.geom_mean_le_arith_mean2_weighted h0 (sub_nonneg.2 h1)
        (div_nonneg (hg x) hz.le) zero_le_one (by ring)
      rw [Real.one_rpow, mul_one, mul_one, Real.div_rpow (hg x) hz.le,
        div_le_iff₀ (Real.rpow_pos_of_pos hz θ), mul_comm] at h
      exact h
    have hi : Integrable (fun x => θ * (g x / s)) μ := (hgi.div_const s).const_mul θ
    have hj : Integrable (fun x => θ * (g x / s) + (1 - θ)) μ := hi.add (integrable_const _)
    refine (integral_mono hgθ (hj.const_mul _) key).trans_eq ?_
    rw [integral_const_mul, integral_add hi (integrable_const _), integral_const_mul,
      integral_div, ← hs, div_self hz.ne', integral_const, probReal_univ, one_smul]
    ring

/-- The bound of the generator (22.6) [eq:G31] off the regular event, before (23.6) [eq:G45], from
a bound `B` of the second derivative of the test. -/
private lemma group_gen_norm {l : ℕ} [NeZero l] {cg : CellGrid l} {o : Site l → Site l}
    {n v B : ℝ} (hs : CellSampling cg o n) (hv0 : 0 ≤ v) (hv1 : v ≤ 1)
    {F : (Site l → ℝ) × (Site l → ℝ) → ℂ} (hF : ContDiff ℝ 2 F)
    (h2 : ∀ p, ‖fderiv ℝ (fderiv ℝ F) p‖ ≤ B) (p : (Site l → ℝ) × (Site l → ℝ)) :
    ‖genPair cg o n v F p‖ ≤ 3 * (l : ℝ) ^ 5 * B := by
  have hB : 0 ≤ B := (norm_nonneg _).trans (h2 p)
  have hd : ContDiff ℝ 1 (fderiv ℝ F) := hF.fderiv_right (by norm_num)
  have hdir : ∀ j : Site l, ‖dirFst j‖ ≤ 1 ∧ ‖dirSnd j‖ ≤ 1 := fun j => by
    simp [dirFst, dirSnd, Prod.norm_def, Pi.norm_single]
  have hS : ∀ a b : (Site l → ℝ) × (Site l → ℝ), ‖a‖ ≤ 1 → ‖b‖ ≤ 1 →
      ‖secDeriv F p a b‖ ≤ B := fun a b ha hb => by
    have e : secDeriv F p a b = fderiv ℝ (fderiv ℝ F) p b a :=
      DFunLike.congr_fun ((ContinuousLinearMap.apply ℝ ℂ a).hasFDerivAt.comp p
        (hd.differentiable one_ne_zero p).hasFDerivAt).fderiv b
    rw [e]
    refine ((fderiv ℝ (fderiv ℝ F) p b).le_opNorm a).trans ?_
    refine (mul_le_mul_of_nonneg_right ((fderiv ℝ (fderiv ℝ F) p).le_opNorm b)
      (norm_nonneg a)).trans ?_
    calc _ ≤ B * 1 * 1 := by gcongr; exact h2 p
      _ = B := by ring
  have hl : (1 : ℝ) ≤ l := by exact_mod_cast NeZero.one_le
  have hcard : ∀ s : Finset (Site l), (s.card : ℝ) ≤ (l : ℝ) ^ 2 := fun s => by
    have h1 := s.card_le_univ
    rw [Fintype.card_prod, ZMod.card, ← sq] at h1
    exact_mod_cast h1
  have hsum : ∀ (s : Finset (Site l)) (f : Site l → ℂ) (c : ℝ), 0 ≤ c → (∀ j, ‖f j‖ ≤ c) →
      ‖∑ j ∈ s, f j‖ ≤ (l : ℝ) ^ 2 * c := fun s f c hc hf => by
    refine (norm_sum_le_of_le s fun j _ => hf j).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (hcard s) hc
  have hn1 := hs.side.1
  have hnl := hs.side.2
  have hn0 : 0 ≤ n := by linarith
  have A1 : ‖∑ w ∈ Finset.univ.image o,
      ((∑ j with cg.cell j = cg.cell w, secDeriv F p (dirFst j) (dirFst j)) -
        (n : ℂ) ^ 2 * secDeriv F p (dirFst w) (dirFst w))‖ ≤
      (l : ℝ) ^ 2 * (2 * (l : ℝ) ^ 2 * B) := by
    refine hsum _ _ _ (by positivity) fun w => (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hn0]
    have a1 := hsum (Finset.univ.filter fun j => cg.cell j = cg.cell w)
      (fun j => secDeriv F p (dirFst j) (dirFst j)) B hB
      (fun j => hS _ _ (hdir j).1 (hdir j).1)
    have a2 : n ^ 2 * ‖secDeriv F p (dirFst w) (dirFst w)‖ ≤ (l : ℝ) ^ 2 * B :=
      mul_le_mul (pow_le_pow_left₀ hn0 hnl 2) (hS _ _ (hdir w).1 (hdir w).1) (norm_nonneg _)
        (by positivity)
    linarith
  have A2 : ‖∑ w ∈ Finset.univ.image o,
      (((n / Real.sqrt (cellCard cg w) : ℝ) : ℂ) *
          (∑ j with cg.cell j = cg.cell w, secDeriv F p (dirFst j) (dirSnd w)) -
        (n : ℂ) ^ 2 * secDeriv F p (dirFst w) (dirSnd w))‖ ≤
      (l : ℝ) ^ 2 * (2 * (l : ℝ) ^ 3 * B) := by
    refine hsum _ _ _ (by positivity) fun w => (norm_sub_le _ _).trans ?_
    have hN : (1 : ℝ) ≤ Real.sqrt (cellCard cg w) := by
      refine Real.one_le_sqrt.2 ?_
      have : 0 < cellCard cg w := Finset.card_pos.2 ⟨w, by simp⟩
      exact_mod_cast this
    have hr0 : 0 ≤ n / Real.sqrt (cellCard cg w) := div_nonneg hn0 (Real.sqrt_nonneg _)
    have hrl : n / Real.sqrt (cellCard cg w) ≤ l := (div_le_self hn0 hN).trans hnl
    rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg hr0, Real.norm_of_nonneg hn0]
    have a1 := hsum (Finset.univ.filter fun j => cg.cell j = cg.cell w)
      (fun j => secDeriv F p (dirFst j) (dirSnd w)) B hB
      (fun j => hS _ _ (hdir j).1 (hdir w).2)
    have a2 : n ^ 2 * ‖secDeriv F p (dirFst w) (dirSnd w)‖ ≤ (l : ℝ) ^ 2 * B :=
      mul_le_mul (pow_le_pow_left₀ hn0 hnl 2) (hS _ _ (hdir w).1 (hdir w).2) (norm_nonneg _)
        (by positivity)
    have a3 := mul_le_mul hrl a1 (norm_nonneg _) (by positivity)
    have a4 : (l : ℝ) ^ 2 * B ≤ (l : ℝ) ^ 3 * B :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hl (by norm_num)) hB
    have a5 : (l : ℝ) * ((l : ℝ) ^ 2 * B) = (l : ℝ) ^ 3 * B := by ring
    linarith
  unfold genPair
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (by positivity : 0 ≤ v / 2), Real.norm_of_nonneg hv0]
  calc _ ≤ 1 / 2 * ((l : ℝ) ^ 2 * (2 * (l : ℝ) ^ 2 * B)) +
        1 * ((l : ℝ) ^ 2 * (2 * (l : ℝ) ^ 3 * B)) := by gcongr
    _ = (l : ℝ) ^ 4 * B + 2 * ((l : ℝ) ^ 5 * B) := by ring
    _ ≤ 3 * (l : ℝ) ^ 5 * B := by
      have : (l : ℝ) ^ 4 * B ≤ (l : ℝ) ^ 5 * B :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hl (by norm_num)) hB
      linarith

/-- The size of the test off the regular event, with the volume, is below the probability of that
event: the remainder `e^{−u³}` of (23.6) [eq:G45]. -/
private lemma group_rough {Cl u h L : ℝ} (hCl : 0 < Cl) (hu : 920 + 9 * Cl ≤ u) (hh : 0 < h)
    (hh1 : h ≤ 1) (hlog : 1 + Real.log (1 / h) ≤ 8 * u) (hL0 : 0 ≤ L)
    (hL : L ≤ Real.exp (Cl * u)) (m : ℕ) (hm : (m : ℝ) ≤ u + 1) :
    4 * (3 * L ^ 5 * (64 * (m : ℝ) ^ 2 * L ^ 4 * (2 / h ^ 2 + 1) ^ (2 * m + 4))) *
      Real.exp (-u ^ 4) ≤ Real.exp (-u ^ 3) := by
  have hu1 : 1 ≤ u := by linarith
  have hu0 : 0 < u := by linarith
  have hih : 1 / h ≤ Real.exp (8 * u) :=
    (Real.log_le_iff_le_exp (one_div_pos.2 hh)).1 (by linarith)
  have hQ : 2 / h ^ 2 + 1 ≤ Real.exp (18 * u) := by
    have h1 : (1 / h) ^ 2 ≤ Real.exp (16 * u) := by
      refine (pow_le_pow_left₀ (one_div_pos.2 hh).le hih 2).trans_eq ?_
      rw [← Real.exp_natCast_mul]
      ring_nf
    have h2 : 1 ≤ (1 / h) ^ 2 := one_le_pow₀ ((one_le_div hh).2 hh1)
    have h3 : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
    calc 2 / h ^ 2 + 1 = 2 * (1 / h) ^ 2 + 1 := by rw [div_pow, one_pow, mul_one_div]
      _ ≤ 3 * (1 / h) ^ 2 := by linarith
      _ ≤ Real.exp 2 * Real.exp (16 * u) := mul_le_mul h3 h1 (sq_nonneg _) (Real.exp_pos _).le
      _ = Real.exp (2 + 16 * u) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (18 * u) := Real.exp_le_exp.2 (by linarith)
  have hm2 : (m : ℝ) ≤ Real.exp (2 * u) := by linarith [Real.add_one_le_exp (2 * u)]
  have h768 : (768 : ℝ) ≤ Real.exp 768 := by linarith [Real.add_one_le_exp (768 : ℝ)]
  have hQ0 : 0 ≤ 2 / h ^ 2 + 1 := by positivity
  calc 4 * (3 * L ^ 5 * (64 * (m : ℝ) ^ 2 * L ^ 4 * (2 / h ^ 2 + 1) ^ (2 * m + 4))) *
        Real.exp (-u ^ 4)
      = 768 * L ^ 9 * (m : ℝ) ^ 2 * (2 / h ^ 2 + 1) ^ (2 * m + 4) * Real.exp (-u ^ 4) := by
        ring
    _ ≤ Real.exp 768 * Real.exp (Cl * u) ^ 9 * Real.exp (2 * u) ^ 2 *
          Real.exp (18 * u) ^ (2 * m + 4) * Real.exp (-u ^ 4) := by gcongr
    _ = Real.exp (768 + 9 * (Cl * u) + 2 * (2 * u) + ((2 * m + 4 : ℕ) : ℝ) * (18 * u)
          + -u ^ 4) := by
        rw [Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_add,
          ← Real.exp_natCast_mul 9 (Cl * u), ← Real.exp_natCast_mul 2 (2 * u),
          ← Real.exp_natCast_mul (2 * m + 4) (18 * u)]
        norm_num
    _ ≤ Real.exp (-u ^ 3) := by
        refine Real.exp_le_exp.2 ?_
        have h1 : ((2 * m + 4 : ℕ) : ℝ) * (18 * u) ≤ 8 * u * (18 * u) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          push_cast
          linarith
        have h2 : u ≤ u ^ 2 := le_self_pow₀ hu1 two_ne_zero
        have h3 : (916 + 9 * Cl) * u ^ 2 ≤ u ^ 3 := by
          rw [pow_succ' u 2]
          exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg u)
        have h4 : 2 * u ^ 3 ≤ u ^ 4 := by
          rw [pow_succ' u 3]
          exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        have h5 : 9 * (Cl * u) ≤ 9 * Cl * u ^ 2 := by
          have := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 9 * Cl)
          linarith
        have h6 : 768 ≤ 768 * u ^ 2 := le_mul_of_one_le_right (by norm_num) (one_le_pow₀ hu1)
        linarith [show 8 * u * (18 * u) = 144 * u ^ 2 by ring]

/-- (23.6) [eq:G45] integrated: the moment of order `m = ⌈u⌉` of the change of one entry is at most
`(u^{C₀}δ^{1/4})^m + e^{−u³}`; the premise `H ≤ u^{D₀}` allows the large height of §23.4
[sub:warm-lift-4]. The integrand is bounded by `(2/(Hh²))^{2m}`. -/
theorem group_moment (Cl D₀ : ℝ) (hCl : 0 < Cl) (hD₀ : 0 ≤ D₀) : ∃ C₀ u₀ : ℝ, 0 < C₀ ∧
    ∀ (l : ℕ) [NeZero l] (u h E n v H a : ℝ) (cg : CellGrid l) (o : Site l → Site l), u₀ ≤ u →
    RestartScale l u h E → Real.log l ≤ Cl * u → CellSampling cg o n →
    h * n ≤ u ^ (-(3 : ℝ)) → h ≤ (h * n) ^ 2 → 0 ≤ v → v ≤ 2 * h ^ 2 / u → 1 ≤ H → H ≤ u ^ D₀ →
    0 ≤ a → a ≤ 1 → ∀ x y : Site l,
      ∫ X, ‖unitG E (stdHt h H a) X x y - unitG E (stdHt h H a) (groupField cg o n X) x y‖ ^
          (2 * ⌈u⌉₊) ∂(fieldLaw fun _ : Site l => v) ≤
        (u ^ C₀ * (h * n) ^ (1 / 4 : ℝ)) ^ ⌈u⌉₊ + Real.exp (-u ^ 3) := by
  obtain ⟨Cm, hCm, Hm⟩ := packVar_mix
  obtain ⟨C, hC, T⟩ := localGood_tail (Cm * 2) Cl (mul_pos hCm two_pos) hCl
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = max 6 (D₀ + 1) := ⟨_, rfl⟩
  have hκ6 : 6 ≤ κ := hκ ▸ le_max_left _ _
  have hκD : D₀ + 1 ≤ κ := hκ ▸ le_max_right _ _
  obtain ⟨C₁, hC₁, G⟩ := momTest_gen κ (by linarith)
  refine ⟨C₁ + 1, max (C ^ 2) (920 + 9 * Cl), by linarith,
    fun l _ u h E n v H a cg o hu hrs hlog hs hδ hhδ hv0 hv hH1 hHD ha0 ha1 x y => ?_⟩
  -- ranges
  have huC : C ^ 2 ≤ u := (le_max_left _ _).trans hu
  have huCl : 920 + 9 * Cl ≤ u := (le_max_right _ _).trans hu
  have hu920 : 920 ≤ u := by linarith
  have hu1 : 1 ≤ u := by linarith
  have hu0 : 0 < u := by linarith
  have hCu : C ≤ u := (le_self_pow₀ hC two_ne_zero).trans huC
  obtain ⟨hh, hh1⟩ := hrs.mesh
  have hn1 := hs.side.1
  have hδ0 : 0 ≤ h * n := mul_nonneg hh.le (by linarith)
  have hδ3 : h * n ≤ (u ^ 3)⁻¹ := by
    have e : u ^ (-(3 : ℝ)) = (u ^ 3)⁻¹ := by
      rw [Real.rpow_neg hu0.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact e ▸ hδ
  have hδ64 : h * n ≤ 1 / 64 := by
    refine hδ3.trans ?_
    rw [one_div]
    refine inv_anti₀ (by norm_num) ?_
    calc (64 : ℝ) = 4 ^ 3 := by norm_num
      _ ≤ u ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith) 3
  have hv1 : v ≤ 1 := by
    refine hv.trans ?_
    rw [div_le_one hu0]
    have : h ^ 2 ≤ 1 := pow_le_one₀ hh.le hh1
    linarith
  -- the spectral term
  obtain ⟨ζ, hζ⟩ : ∃ ζ : Site l → ℂ, ζ = stdHt h H a := ⟨_, rfl⟩
  have hζim : ∀ z, h ^ 2 ≤ (ζ z).im := fun z => by
    have e : (ζ z).im = h ^ 2 * H := by
      rw [hζ, stdHt, Complex.im_ofReal_mul]
      simp
    exact e ▸ le_mul_of_one_le_right (sq_nonneg h) hH1
  have hζn : ∀ z, ‖ζ z‖ ≤ (H + 1) * h ^ 2 := fun z => by
    rw [hζ, stdHt, norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg h), mul_comm]
    refine mul_le_mul_of_nonneg_right ((norm_sub_le _ _).trans ?_) (sq_nonneg h)
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (by linarith : 0 ≤ H), Real.norm_of_nonneg ha0]
    linarith
  rw [← hζ]
  -- the order of the moment
  obtain ⟨m, hm⟩ : ∃ m, m = ⌈u⌉₊ := ⟨_, rfl⟩
  rw [← hm]
  have hm1 : 1 ≤ m := hm ▸ Nat.one_le_ceil_iff.2 hu0
  have hmu : (m : ℝ) ≤ u + 1 := hm ▸ (Nat.ceil_lt_add_one hu0.le).le
  have hm2 : (m : ℝ) ≤ 2 * u := by linarith
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm1
  have hμ := group_prob (fun _ : Site l => v)
  obtain ⟨P, hP⟩ : ∃ P, P = (fieldLaw fun _ : Site l => v).prod (fieldLaw fun _ : Site l => v) :=
    ⟨_, rfl⟩
  have hPp : IsProbabilityMeasure P := by rw [hP]; infer_instance
  -- the difference of the two entries along the path
  have hη : 0 < h ^ 2 := pow_pos hh 2
  have hG : ∀ W a b, ‖unitG E ζ W a b‖ ≤ 1 / h ^ 2 := fun W a b =>
    (unitG_deriv hη hζim a b).2.1 W
  have hGc : Continuous fun W => unitG E ζ W x y := (unitG_deriv hη hζim x y).1.continuous
  have hpath : ∀ τ, Continuous (pairPath cg o n τ) := fun τ => by
    have := group_continuous cg o n
    unfold pairPath
    fun_prop
  obtain ⟨Z, hZ⟩ : ∃ Z : ℝ → (Site l → ℝ) × (Site l → ℝ) → ℂ, Z = fun τ p =>
      unitG E ζ (pairPath cg o n τ p).1 x y - unitG E ζ (pairPath cg o n τ p).2 x y := ⟨_, rfl⟩
  have hZc : ∀ τ, Continuous (Z τ) := fun τ => by
    rw [hZ]
    exact (hGc.comp (continuous_fst.comp (hpath τ))).sub
      (hGc.comp (continuous_snd.comp (hpath τ)))
  have hZb : ∀ τ p, ‖Z τ p‖ ≤ 2 / h ^ 2 := fun τ p => by
    rw [hZ]
    refine (norm_sub_le _ _).trans ?_
    refine (add_le_add (hG _ _ _) (hG _ _ _)).trans_eq ?_
    ring
  have hint : ∀ τ (k : ℕ), Integrable (fun p => ‖Z τ p‖ ^ k) P := fun τ k =>
    Integrable.of_bound ((hZc τ).norm.pow k).aestronglyMeasurable ((2 / h ^ 2) ^ k)
      (ae_of_all _ fun p => by
        rw [Real.norm_of_nonneg (by positivity)]
        exact pow_le_pow_left₀ (norm_nonneg _) (hZb τ p) k)
  obtain ⟨f, hf⟩ : ∃ f : ℝ → ℝ, f = fun τ => ∫ p, ‖Z τ p‖ ^ (2 * m) ∂P := ⟨_, rfl⟩
  have hF : (fun τ => ∫ p, momTest E ζ x y m (pairPath cg o n τ p) ∂P) =
      fun τ => ((f τ : ℝ) : ℂ) := by
    funext τ
    rw [hf, hZ]
    exact integral_complex_ofReal
  obtain ⟨hsm, hbd⟩ := momTest_smooth (E := E) hη hζim x y hm1
  obtain ⟨B, hB⟩ : ∃ B, B = 64 * (m : ℝ) ^ 2 * (l : ℝ) ^ 4 * (2 / h ^ 2 + 1) ^ (2 * m + 4) :=
    ⟨_, rfl⟩
  rw [← hB] at hbd
  have hder := pairPath_deriv hs hv0 hsm (B := B) (fun p => (hbd p).1) (fun p => (hbd p).2.1)
    (fun p => (hbd p).2.2)
  rw [← hP, hF] at hder
  have hfc : ContinuousOn f (Set.Icc 0 1) :=
    (Complex.continuous_re.comp_continuousOn hder.1).congr fun τ _ => (Complex.ofReal_re _).symm
  have hfd : ∀ τ ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt f
      (∫ p, genPair cg o n v (momTest E ζ x y m) (pairPath cg o n τ p) ∂P).re τ := fun τ hτ => by
    have := Complex.reCLM.hasFDerivAt.comp_hasDerivAt τ (hder.2 τ hτ)
    simpa [Function.comp_def] using this
  have hf0 : f 0 = 0 := by
    have e : ∀ p, Z 0 p = 0 := fun p => by
      have e1 : (pairPath cg o n 0 p).1 = (pairPath cg o n 0 p).2 := by
        funext z
        simp [pairPath]
      simp only [hZ, e1, sub_self]
    simp [hf, e, zero_pow (by omega : 2 * m ≠ 0)]
  -- the constants of the regular event at the order `u⁴`
  obtain ⟨s, hsq⟩ : ∃ s, s = Real.sqrt (u ^ 4 * u) := ⟨_, rfl⟩
  have hs1 : 1 ≤ s :=
    hsq ▸ Real.one_le_sqrt.2 (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hu1) hu1)
  have hsu : s ≤ u ^ 3 := by
    rw [hsq, Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    calc u ^ 4 * u = u ^ 5 := by ring
      _ ≤ u ^ 6 := pow_le_pow_right₀ hu1 (by norm_num)
      _ = (u ^ 3) ^ 2 := by ring
  have hsmall : C * s * (h * n) ≤ 1 := by
    have h1 : (C * s * (h * n)) ^ 2 ≤ 1 := by
      have e : (C * s * (h * n)) ^ 2 = C ^ 2 * (u ^ 4 * u) * (h * n) ^ 2 := by
        rw [mul_pow, mul_pow, hsq, Real.sq_sqrt (by positivity)]
      have h2 : (h * n) ^ 2 ≤ ((u ^ 3)⁻¹) ^ 2 := pow_le_pow_left₀ hδ0 hδ3 2
      rw [e]
      calc C ^ 2 * (u ^ 4 * u) * (h * n) ^ 2 ≤ u * (u ^ 4 * u) * ((u ^ 3)⁻¹) ^ 2 := by gcongr
        _ = 1 := by field_simp
    exact (pow_le_one_iff_of_nonneg (by positivity) two_ne_zero).1 h1
  obtain ⟨bad, hbad⟩ : ∃ bad : Set (Site l → ℝ),
      bad = {W | ¬ LocalGood h (C * s) (h * n) (C * (u ^ 4 * u)) W} := ⟨_, rfl⟩
  have htail : ∀ τ, 0 ≤ τ → τ ≤ 1 →
      fieldLaw (mixVar o n v τ) bad ≤ ENNReal.ofReal (Real.exp (-u ^ 4)) := fun τ h0 h1 => by
    obtain ⟨hnn, hpack⟩ := Hm l h u 2 v n τ cg o hh hu0 hv0 hv hs h0 h1
    rw [hbad, hsq]
    exact T l u h E (h * n) (u ^ 4) _ hrs hlog hδ0 (Or.inr ⟨hhδ, hsq ▸ hsmall⟩) hnn hpack
      (le_self_pow₀ hu1 (by norm_num))
  have hpow : ∀ k : ℕ, (k : ℝ) ≤ κ → u ^ k ≤ u ^ κ := fun k hk => by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hu1 hk
  have ha' : C * s ≤ u ^ κ :=
    calc C * s ≤ u * u ^ 3 := mul_le_mul hCu hsu (by positivity) hu0.le
      _ = u ^ 4 := by ring
      _ ≤ u ^ κ := hpow 4 (by push_cast; linarith)
  have hK' : C * (u ^ 4 * u) ≤ u ^ κ :=
    calc C * (u ^ 4 * u) ≤ u * (u ^ 4 * u) := mul_le_mul_of_nonneg_right hCu (by positivity)
      _ = u ^ 6 := by ring
      _ ≤ u ^ κ := hpow 6 (by push_cast; linarith)
  have hL' : H + 1 ≤ u ^ κ := by
    have h1 : 1 ≤ u ^ D₀ := Real.one_le_rpow hu1 hD₀
    calc H + 1 ≤ 2 * u ^ D₀ := by linarith
      _ ≤ u * u ^ D₀ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = u ^ (D₀ + 1) := by rw [Real.rpow_add hu0, Real.rpow_one, mul_comm]
      _ ≤ u ^ κ := Real.rpow_le_rpow_of_exponent_le hu1 hκD
  have hUH : ∀ W : Site l → ℝ, W ∉ bad →
      UnitHeight h (C * s) (h * n) (C * (u ^ 4 * u)) (H + 1) W ζ := fun W hW => by
    rw [hbad, Set.mem_ofPred_eq, not_not] at hW
    refine ⟨⟨one_le_mul_of_one_le_of_one_le hC hs1, ?_, by linarith, hδ0, by linarith⟩, hW, hζn,
      hζim⟩
    exact one_le_mul_of_one_le_of_one_le hC
      (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hu1) hu1)
  -- the differential inequality
  obtain ⟨A, hA⟩ : ∃ A, A = u ^ C₁ * (h * n) ^ (1 / 4 : ℝ) := ⟨_, rfl⟩
  have hA0 : 0 ≤ A := by
    rw [hA]
    exact mul_nonneg (by positivity) (Real.rpow_nonneg hδ0 _)
  have hbound : ∀ τ ∈ Set.Ioo (0 : ℝ) 1,
      (∫ p, genPair cg o n v (momTest E ζ x y m) (pairPath cg o n τ p) ∂P).re ≤
        A * f τ ^ (1 - 1 / (m : ℝ)) + Real.exp (-u ^ 3) / 2 := by
    intro τ hτ
    obtain ⟨Bg, hBg⟩ : ∃ Bg, Bg = 3 * (l : ℝ) ^ 5 * B := ⟨_, rfl⟩
    have hBg0 : 0 ≤ Bg := by
      rw [hBg, hB]
      positivity
    obtain ⟨U, hU⟩ : ∃ U, U = (fun p => (pairPath cg o n τ p).1) ⁻¹' bad ∪
        (fun p => (pairPath cg o n τ p).2) ⁻¹' bad := ⟨_, rfl⟩
    have hUP : P U ≤ ENNReal.ofReal (2 * Real.exp (-u ^ 4)) := by
      have hlaw := pairPath_law (τ := τ) hs hv0 hτ.1.le hτ.2.le
      rw [← hP] at hlaw
      have e0 : mixVar o n v 0 = groupVar o n v := funext fun z => by simp [mixVar]
      have h1 : P ((fun p => (pairPath cg o n τ p).1) ⁻¹' bad) ≤
          ENNReal.ofReal (Real.exp (-u ^ 4)) := by
        refine (Measure.le_map_apply
          (continuous_fst.comp (hpath τ)).measurable.aemeasurable bad).trans ?_
        exact (congrArg (fun μ : Measure (Site l → ℝ) => μ bad) hlaw.1).trans_le
          (htail τ hτ.1.le hτ.2.le)
      have h2 : P ((fun p => (pairPath cg o n τ p).2) ⁻¹' bad) ≤
          ENNReal.ofReal (Real.exp (-u ^ 4)) := by
        refine (Measure.le_map_apply
          (continuous_snd.comp (hpath τ)).measurable.aemeasurable bad).trans ?_
        exact (congrArg (fun μ : Measure (Site l → ℝ) => μ bad)
          (hlaw.2.trans (congrArg fieldLaw e0.symm))).trans_le (htail 0 le_rfl zero_le_one)
      rw [hU, two_mul, ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]
      exact (measure_union_le _ _).trans (add_le_add h1 h2)
    obtain ⟨S, hS⟩ : ∃ S, S = toMeasurable P U := ⟨_, rfl⟩
    have hSm : MeasurableSet S := hS ▸ measurableSet_toMeasurable _ _
    have hSP : P.real S ≤ 2 * Real.exp (-u ^ 4) := by
      refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
      rw [hS, measure_toMeasurable]
      exact hUP
    have hpt : ∀ p, ‖genPair cg o n v (momTest E ζ x y m) (pairPath cg o n τ p)‖ ≤
        A * ‖Z τ p‖ ^ (2 * m - 2) + S.indicator (fun _ => Bg) p := by
      intro p
      by_cases hp : p ∈ S
      · rw [Set.indicator_of_mem hp]
        have h1 := group_gen_norm hs hv0 hv1 hsm (fun q => (hbd q).2.2) (pairPath cg o n τ p)
        have h2 : 0 ≤ A * ‖Z τ p‖ ^ (2 * m - 2) := mul_nonneg hA0 (by positivity)
        linarith
      · rw [Set.indicator_of_notMem hp, add_zero]
        have hp' : p ∉ U := fun h => hp (hS ▸ subset_toMeasurable _ _ h)
        rw [hU, Set.mem_union, not_or] at hp'
        have := G l u h E n v (C * s) (C * (u ^ 4 * u)) (H + 1) cg o ζ (pairPath cg o n τ p) m
          (by linarith) hrs hs hδ64 hhδ hv0 hv (hUH _ hp'.1) (hUH _ hp'.2) ha' hK' hL' hm1 hm2
          x y
        rw [hA, hZ]
        exact this
    have hg1 : Integrable (fun p => A * ‖Z τ p‖ ^ (2 * m - 2)) P := (hint τ _).const_mul A
    have hg2 : Integrable (S.indicator fun _ => Bg) P := (integrable_const Bg).indicator hSm
    have hI : ‖∫ p, genPair cg o n v (momTest E ζ x y m) (pairPath cg o n τ p) ∂P‖ ≤
        A * ∫ p, ‖Z τ p‖ ^ (2 * m - 2) ∂P + P.real S * Bg := by
      refine (norm_integral_le_integral_norm _).trans ?_
      refine (integral_mono_of_nonneg (ae_of_all _ fun p => norm_nonneg _) (hg1.add hg2)
        (ae_of_all _ hpt)).trans_eq ?_
      rw [integral_add' hg1 hg2, integral_const_mul, integral_indicator_const _ hSm,
        smul_eq_mul]
    have hJ : ∫ p, ‖Z τ p‖ ^ (2 * m - 2) ∂P ≤ f τ ^ (1 - 1 / (m : ℝ)) := by
      have hθ : ∀ p, (‖Z τ p‖ ^ (2 * m)) ^ (1 - 1 / (m : ℝ)) = ‖Z τ p‖ ^ (2 * m - 2) := by
        intro p
        have e : ((2 * m : ℕ) : ℝ) * (1 - 1 / (m : ℝ)) = ((2 * m - 2 : ℕ) : ℝ) := by
          rw [Nat.cast_sub (by omega)]
          push_cast
          field_simp
        rw [← Real.rpow_natCast _ (2 * m), ← Real.rpow_mul (norm_nonneg _), e,
          Real.rpow_natCast]
      have h1 : 1 / (m : ℝ) ≤ 1 := (div_le_one hm0).2 (by exact_mod_cast hm1)
      have h2 : 0 ≤ 1 / (m : ℝ) := by positivity
      have := group_jensen (μ := P) (g := fun p => ‖Z τ p‖ ^ (2 * m))
        (fun p => by positivity) (hint τ (2 * m)) (θ := 1 - 1 / (m : ℝ)) (by linarith)
        (by linarith) (by simpa only [hθ] using hint τ (2 * m - 2))
      simp only [hθ] at this
      rw [hf]
      exact this
    have hR : P.real S * Bg ≤ Real.exp (-u ^ 3) / 2 := by
      have h1 : 4 * Bg * Real.exp (-u ^ 4) ≤ Real.exp (-u ^ 3) := by
        rw [hBg, hB]
        exact group_rough hCl huCl hh hh1 hrs.log_le (Nat.cast_nonneg l)
          ((Real.log_le_iff_le_exp (Nat.cast_pos.2 (NeZero.pos l))).1 hlog) m hmu
      have h2 := mul_le_mul_of_nonneg_right hSP hBg0
      linarith
    calc _ ≤ ‖∫ p, genPair cg o n v (momTest E ζ x y m) (pairPath cg o n τ p) ∂P‖ :=
          Complex.re_le_norm _
      _ ≤ A * ∫ p, ‖Z τ p‖ ^ (2 * m - 2) ∂P + P.real S * Bg := hI
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hJ hA0) hR
  have hode := moment_ode (f := f) (A := A) (e := Real.exp (-u ^ 3) / 2) hm1 hA0
    (by positivity) hfc hf0
    (fun τ _ => by rw [hf]; exact integral_nonneg fun p => by positivity) hfd hbound 1
    (by simp)
  -- the endpoint `τ = 1`
  have hf1 : f 1 = ∫ X, ‖unitG E ζ X x y - unitG E ζ (groupField cg o n X) x y‖ ^ (2 * m)
      ∂(fieldLaw fun _ : Site l => v) := by
    have e1 : ∀ p, Z 1 p = unitG E ζ p.1 x y - unitG E ζ (groupField cg o n p.1) x y := by
      intro p
      have b1 : (pairPath cg o n 1 p).1 = p.1 := by
        funext z
        simp [pairPath]
      have b2 : (pairPath cg o n 1 p).2 = groupField cg o n p.1 := by
        funext z
        simp [pairPath]
      simp only [hZ, b1, b2]
    rw [hf]
    simp only [e1]
    rw [hP, integral_fun_fst
      (fun X => ‖unitG E ζ X x y - unitG E ζ (groupField cg o n X) x y‖ ^ (2 * m)),
      probReal_univ, one_smul]
  have h2A : 2 * A ≤ u ^ (C₁ + 1) * (h * n) ^ (1 / 4 : ℝ) := by
    rw [hA, Real.rpow_add hu0, Real.rpow_one, ← mul_assoc, mul_comm (u ^ C₁) u]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) (Real.rpow_nonneg hδ0 _)
  rw [← hf1]
  refine hode.trans ?_
  rw [mul_div_cancel₀ _ (two_ne_zero' ℝ)]
  gcongr

/-! ### The comparison of all entries -/

/-- The grouping claim before (23.5) [eq:G44]: for `b` large after `D₁, a₁`, every entry changes by
at most `u^{−D₁}` when the potential is grouped on squares of side `δ ≍ u^{−b}`, outside probability
`e^{−a₁u}`. -/
theorem group_compare (Cl D₀ D₁ a₁ : ℝ) (hCl : 0 < Cl) (hD₀ : 0 ≤ D₀) (hD₁ : 0 < D₁)
    (ha₁ : 0 < a₁) : ∃ b₀ : ℝ, ∀ b : ℝ, b₀ ≤ b → ∃ u₀ : ℝ,
    ∀ (l : ℕ) [NeZero l] (u h E n v H a : ℝ) (cg : CellGrid l) (o : Site l → Site l), u₀ ≤ u →
    RestartScale l u h E → Real.log l ≤ Cl * u → CellSampling cg o n →
    h * n ≤ 2 * u ^ (-b) → h ≤ (h * n) ^ 2 → 0 ≤ v → v ≤ 2 * h ^ 2 / u → 1 ≤ H → H ≤ u ^ D₀ →
    0 ≤ a → a ≤ 1 →
      (fieldLaw fun _ : Site l => v) {X | ∃ x y, u ^ (-D₁) <
        ‖unitG E (stdHt h H a) X x y - unitG E (stdHt h H a) (groupField cg o n X) x y‖} ≤
          ENNReal.ofReal (Real.exp (-(a₁ * u))) := by
  obtain ⟨C₀, u₁, hC₀, H₀⟩ := group_moment Cl D₀ hCl hD₀
  refine ⟨max 4 (4 * (2 * D₁ + C₀ + 1)), fun b hb =>
    ⟨max u₁ (max (Real.exp (4 * Cl + a₁ + 2)) (4 * D₁ + 2)),
      fun l _ u h E n v H a cg o hu hrs hlog hs hδ hhδ hv0 hv hH1 hHD ha0 ha1 => ?_⟩⟩
  have hb4 : 4 ≤ b := (le_max_left _ _).trans hb
  have hbD : 4 * (2 * D₁ + C₀ + 1) ≤ b := (le_max_right _ _).trans hb
  have huu : u₁ ≤ u := (le_max_left _ _).trans hu
  have huexp : Real.exp (4 * Cl + a₁ + 2) ≤ u :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans hu
  have huD : 4 * D₁ + 2 ≤ u := ((le_max_right _ _).trans (le_max_right _ _)).trans hu
  have hubig : 4 * Cl + a₁ + 3 ≤ u := by linarith [Real.add_one_le_exp (4 * Cl + a₁ + 2)]
  have hu3 : 3 ≤ u := by linarith
  have hu1 : 1 ≤ u := by linarith
  have hu0 : 0 < u := by linarith
  have hlogu : 4 * Cl + a₁ + 2 ≤ Real.log u := (Real.le_log_iff_exp_le hu0).2 huexp
  obtain ⟨hh, hh1⟩ := hrs.mesh
  have hδ0 : 0 ≤ h * n := mul_nonneg hh.le (by linarith [hs.side.1])
  have hδ3 : h * n ≤ u ^ (-(3 : ℝ)) := by
    have e : u ^ (-(3 : ℝ)) = u ^ (b - 3) * u ^ (-b) := by
      rw [← Real.rpow_add hu0]
      ring_nf
    have h1 : u ≤ u ^ (b - 3) := by
      conv_lhs => rw [← Real.rpow_one u]
      exact Real.rpow_le_rpow_of_exponent_le hu1 (by linarith)
    rw [e]
    exact hδ.trans (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_pos_of_pos hu0 _).le)
  have hζim : ∀ z : Site l, h ^ 2 ≤ (stdHt h H a z).im := fun z => by
    have e : (stdHt h H a z).im = h ^ 2 * H := by
      rw [stdHt, Complex.im_ofReal_mul]
      simp
    exact e ▸ le_mul_of_one_le_right (sq_nonneg h) hH1
  have hμ := group_prob (fun _ : Site l => v)
  -- one entry
  have hent : ∀ x y : Site l, (fieldLaw fun _ : Site l => v) {X | u ^ (-D₁) <
        ‖unitG E (stdHt h H a) X x y - unitG E (stdHt h H a) (groupField cg o n X) x y‖} ≤
      ENNReal.ofReal (Real.exp (-((4 * Cl + a₁ + 1) * u)) + Real.exp (-u ^ 2)) := by
    intro x y
    have hmom := H₀ l u h E n v H a cg o huu hrs hlog hs hδ3 hhδ hv0 hv hH1 hHD ha0 ha1 x y
    obtain ⟨Z, hZ⟩ : ∃ Z : (Site l → ℝ) → ℂ, Z = fun X =>
        unitG E (stdHt h H a) X x y - unitG E (stdHt h H a) (groupField cg o n X) x y := ⟨_, rfl⟩
    have hZ' : ∀ X, unitG E (stdHt h H a) X x y -
        unitG E (stdHt h H a) (groupField cg o n X) x y = Z X := fun X => by rw [hZ]
    simp only [hZ'] at hmom ⊢
    obtain ⟨m, hm⟩ : ∃ m, m = ⌈u⌉₊ := ⟨_, rfl⟩
    rw [← hm] at hmom
    have hum : u ≤ m := hm ▸ Nat.le_ceil u
    have hmu : (m : ℝ) ≤ u + 1 := hm ▸ (Nat.ceil_lt_add_one hu0.le).le
    have hη : 0 < h ^ 2 := pow_pos hh 2
    have hGc : Continuous fun W => unitG E (stdHt h H a) W x y :=
      (unitG_deriv hη hζim x y).1.continuous
    have hZc : Continuous Z := by
      rw [hZ]
      exact hGc.sub (hGc.comp (group_continuous cg o n))
    have hZb : ∀ X, ‖Z X‖ ≤ 2 / h ^ 2 := fun X => by
      rw [hZ]
      refine (norm_sub_le _ _).trans ?_
      refine (add_le_add ((unitG_deriv hη hζim x y).2.1 _)
        ((unitG_deriv hη hζim x y).2.1 _)).trans_eq ?_
      ring
    have hint : Integrable (fun X => ‖Z X‖ ^ (2 * m)) (fieldLaw fun _ : Site l => v) :=
      Integrable.of_bound (hZc.norm.pow _).aestronglyMeasurable ((2 / h ^ 2) ^ (2 * m))
        (ae_of_all _ fun X => by
          rw [Real.norm_of_nonneg (by positivity)]
          exact pow_le_pow_left₀ (norm_nonneg _) (hZb X) _)
    -- Markov at the order `m`
    obtain ⟨w, hw⟩ : ∃ w, w = u ^ (2 * D₁) := ⟨_, rfl⟩
    have hw0 : 0 < w := hw ▸ Real.rpow_pos_of_pos hu0 _
    have hε : (u ^ (-D₁)) ^ (2 * m) = (w ^ m)⁻¹ := by
      have e : (u ^ (-D₁)) ^ 2 = w⁻¹ := by
        rw [hw, ← Real.rpow_natCast, ← Real.rpow_mul hu0.le, ← Real.rpow_neg hu0.le]
        congr 1
        push_cast
        ring
      rw [pow_mul, e, inv_pow]
    have hmarkov := mul_meas_ge_le_integral_of_nonneg
      (ae_of_all _ fun X => pow_nonneg (norm_nonneg (Z X)) (2 * m)) hint
      ((u ^ (-D₁)) ^ (2 * m))
    have hsub : (fieldLaw fun _ : Site l => v).real {X | u ^ (-D₁) < ‖Z X‖} ≤
        (fieldLaw fun _ : Site l => v).real
          {X | (u ^ (-D₁)) ^ (2 * m) ≤ ‖Z X‖ ^ (2 * m)} :=
      measureReal_mono fun X hX =>
        pow_le_pow_left₀ (Real.rpow_pos_of_pos hu0 _).le (le_of_lt hX) _
    have hreal : (fieldLaw fun _ : Site l => v).real {X | u ^ (-D₁) < ‖Z X‖} ≤
        ((u ^ C₀ * (h * n) ^ (1 / 4 : ℝ)) ^ m + Real.exp (-u ^ 3)) * w ^ m := by
      have h1 := (mul_le_mul_of_nonneg_left hsub
        (pow_nonneg (Real.rpow_pos_of_pos hu0 (-D₁)).le (2 * m))).trans (hmarkov.trans hmom)
      rw [hε, inv_mul_le_iff₀ (pow_pos hw0 m), mul_comm] at h1
      exact h1
    -- the two terms
    have hδ4 : (h * n) ^ (1 / 4 : ℝ) ≤ 2 * u ^ (-b / 4) := by
      refine (Real.rpow_le_rpow hδ0 hδ (by norm_num)).trans ?_
      rw [Real.mul_rpow two_pos.le (Real.rpow_pos_of_pos hu0 _).le, ← Real.rpow_mul hu0.le,
        mul_one_div]
      refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_pos_of_pos hu0 _).le
      exact (Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num : (1 : ℝ) / 4 ≤ 1)).trans_eq
        (Real.rpow_one 2)
    have hbase : w * (u ^ C₀ * (h * n) ^ (1 / 4 : ℝ)) ≤ 2 / u := by
      have h1 : u ^ (2 * D₁) * u ^ C₀ * u ^ (-b / 4) ≤ u ^ (-1 : ℝ) := by
        rw [← Real.rpow_add hu0, ← Real.rpow_add hu0]
        exact Real.rpow_le_rpow_of_exponent_le hu1 (by linarith)
      rw [Real.rpow_neg_one] at h1
      calc w * (u ^ C₀ * (h * n) ^ (1 / 4 : ℝ)) ≤ w * (u ^ C₀ * (2 * u ^ (-b / 4))) := by
            gcongr
        _ = 2 * (u ^ (2 * D₁) * u ^ C₀ * u ^ (-b / 4)) := by rw [hw]; ring
        _ ≤ 2 * u⁻¹ := by gcongr
        _ = 2 / u := (div_eq_mul_inv 2 u).symm
    have h2u : 2 / u ≤ Real.exp (-(4 * Cl + a₁ + 1)) := by
      have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have h2 : Real.exp (4 * Cl + a₁ + 2) =
          Real.exp 1 * Real.exp (4 * Cl + a₁ + 1) := by
        rw [← Real.exp_add]
        ring_nf
      rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ hu0 (Real.exp_pos _), one_mul]
      refine le_trans ?_ (h2 ▸ huexp)
      exact mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    have hfirst : (w * (u ^ C₀ * (h * n) ^ (1 / 4 : ℝ))) ^ m ≤
        Real.exp (-((4 * Cl + a₁ + 1) * u)) := by
      have h0 : 0 ≤ w * (u ^ C₀ * (h * n) ^ (1 / 4 : ℝ)) :=
        mul_nonneg hw0.le (mul_nonneg (by positivity) (Real.rpow_nonneg hδ0 _))
      refine (pow_le_pow_left₀ h0 (hbase.trans h2u) m).trans ?_
      rw [← Real.exp_natCast_mul]
      refine Real.exp_le_exp.2 ?_
      have h1 := mul_le_mul_of_nonneg_left hum (by linarith : 0 ≤ 4 * Cl + a₁ + 1)
      linarith
    have hsecond : w ^ m * Real.exp (-u ^ 3) ≤ Real.exp (-u ^ 2) := by
      have h1 : w ^ m = Real.exp (Real.log u * (2 * D₁) * m) := by
        rw [hw, Real.rpow_def_of_pos hu0, ← Real.exp_natCast_mul]
        ring_nf
      rw [h1, ← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have hlog0 : 0 ≤ Real.log u := Real.log_nonneg hu1
      have h2 : Real.log u * (2 * D₁) * m ≤ u * (2 * D₁) * (2 * u) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_right (Real.log_le_self hu0.le) (by linarith))
          (by linarith) (Nat.cast_nonneg _) (by positivity)
      have h3 : (4 * D₁ + 1) * u ^ 2 ≤ u ^ 3 := by
        rw [pow_succ' u 2]
        exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg u)
      linarith [show u * (2 * D₁) * (2 * u) = 4 * D₁ * u ^ 2 by ring]
    have htot : (fieldLaw fun _ : Site l => v).real {X | u ^ (-D₁) < ‖Z X‖} ≤
        Real.exp (-((4 * Cl + a₁ + 1) * u)) + Real.exp (-u ^ 2) := by
      refine hreal.trans ?_
      rw [add_mul, ← mul_pow, mul_comm (u ^ C₀ * _) w, mul_comm (Real.exp (-u ^ 3))]
      exact add_le_add hfirst hsecond
    rw [← ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal htot
  -- all pairs of sites
  have hset : {X : Site l → ℝ | ∃ x y, u ^ (-D₁) <
        ‖unitG E (stdHt h H a) X x y - unitG E (stdHt h H a) (groupField cg o n X) x y‖} =
      ⋃ p : Site l × Site l, {X | u ^ (-D₁) < ‖unitG E (stdHt h H a) X p.1 p.2 -
        unitG E (stdHt h H a) (groupField cg o n X) p.1 p.2‖} := by
    ext X
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Prod.exists]
  rw [hset]
  refine (measure_iUnion_fintype_le _ _).trans ?_
  refine (Finset.sum_le_sum fun p _ => hent p.1 p.2).trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hcard : ((Fintype.card (Site l × Site l) : ℕ) : ℝ) = (l : ℝ) ^ 4 := by
    simp only [Fintype.card_prod, ZMod.card]
    push_cast
    ring
  have hl4 : (l : ℝ) ^ 4 ≤ Real.exp (4 * (Cl * u)) := by
    have h1 : (l : ℝ) ≤ Real.exp (Cl * u) :=
      (Real.log_le_iff_le_exp (Nat.cast_pos.2 (NeZero.pos l))).1 hlog
    refine (pow_le_pow_left₀ (Nat.cast_nonneg _) h1 4).trans_eq ?_
    rw [← Real.exp_natCast_mul]
    norm_num
  have h1 : Real.exp (4 * (Cl * u)) * Real.exp (-((4 * Cl + a₁ + 1) * u)) =
      Real.exp (-((a₁ + 1) * u)) := by
    rw [← Real.exp_add]
    ring_nf
  have h2 : Real.exp (4 * (Cl * u)) * Real.exp (-u ^ 2) ≤ Real.exp (-((a₁ + 1) * u)) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h3 := mul_le_mul_of_nonneg_right (show 4 * Cl + a₁ + 1 ≤ u by linarith) hu0.le
    linarith [sq u]
  rw [hcard]
  refine (mul_le_mul_of_nonneg_right hl4 (by positivity)).trans ?_
  rw [mul_add, h1]
  exact (add_le_add le_rfl h2).trans (group_two_exp hu1)

end AndersonEdge
