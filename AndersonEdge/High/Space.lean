module

public import AndersonEdge.Count.Tail
public import AndersonEdge.High.Pairs
public import AndersonEdge.Plane.States

/-!
# Far energies on tori and on the plane

(7.1) [high:den] and (7.2) [high:rad] for every space, and the last two clauses of
Theorem 7 [main:lattice].
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace AndersonEdge

/-! ### Elementary facts -/

/-- `M = λ⁻²` is positive. -/
private theorem highSpace_inv_pos {lam : ℝ} (h : 0 < lam) : 0 < invDisorder lam := by
  unfold invDisorder; positivity

/-- At either edge `(±E)² = E²`. -/
private theorem highSpace_sign_sq {sg : ℝ} (hsg : IsEdgeSign sg) (E : ℝ) :
    (sg * E) ^ 2 = E ^ 2 := by
  rcases hsg with rfl | rfl <;> ring

/-- The shifted edge (2.1) [eq:shift] is at most five. -/
private theorem highSpace_edge {lam : ℝ} (hlam : 0 < lam) : shiftedEdge lam ≤ 5 := by
  have h1 : Real.log (invDisorder lam) ≤ (lam ^ 2)⁻¹ :=
    Real.log_le_self (inv_nonneg.2 (sq_nonneg _))
  have h2 : 1 / (4 * Real.pi) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith [Real.pi_gt_three]
  have h3 : lam ^ 2 * Real.log (invDisorder lam) ≤ 1 := by
    have h4 := mul_le_mul_of_nonneg_left h1 (sq_nonneg lam)
    rwa [mul_inv_cancel₀ (pow_pos hlam 2).ne'] at h4
  have h5 : 0 ≤ 1 / (4 * Real.pi) := by positivity
  rw [shiftedEdge, edgeShift]
  nlinarith [mul_le_mul_of_nonneg_left h3 h5]

/-! ### (7.1) on every space -/

/-- (7.1) [high:den] on the plane and on tori of side at least five, integrated over a Borel set of
energies. -/
theorem space_high_density : ∃ C : ℝ, 0 < C ∧ ∀ sg lam : ℝ, IsEdgeSign sg → 0 < lam → lam ≤ 1 →
    ∀ J : Set ℝ, MeasurableSet J → (∀ E ∈ J, 32 < sg * E) → ∀ X : Space, X.SideGE 5 →
      ∫⁻ E in J, ENNReal.ofReal
          ((C * lam)⁻¹ * Real.exp (-((E ^ 2 / 2 + C * (sg * E + 1)) / lam ^ 2))) ≤
        X.total (invDisorder lam) J (fun _ => 1) ∧
      X.total (invDisorder lam) J (fun _ => 1) ≤
        ∫⁻ E in J, ENNReal.ofReal (2 * highGauss lam (sg * E)) := by
  obtain ⟨C, hC, h⟩ := high_lower
  refine ⟨C, hC, fun sg lam hsg hl hl1 J hJ hE X hX => ?_⟩
  cases X with
  | torus l hl0 =>
    exact ⟨h sg lam hsg hl hl1 J hJ (fun E hEJ => by linarith [hE E hEJ]) l hl0
      (Nat.cast_le.1 (show ((5 : ℕ) : ℝ) ≤ l from hX)), high_upper hsg hl hJ
        (fun E hEJ => (hE E hEJ).le) l hl0⟩
  | plane =>
    have hG : IsOpen {E : ℝ | 32 < sg * E} := isOpen_lt continuous_const (by fun_prop)
    constructor
    · exact total_ge_of_tori (highSpace_inv_pos hl) hG (by fun_prop) 5 (fun l hl0 hl5 J' h1 h2 =>
        h sg lam hsg hl hl1 J' h2 (fun E hEJ => by
          have := h1 hEJ; simp only [Set.mem_ofPred_eq] at this; linarith) l hl0 hl5) hE hJ
    · refine total_le_of_tori (highSpace_inv_pos hl) hG (by unfold highGauss; fun_prop)
        (fun K hK _ => ?_) 0 (fun l hl0 _ J' h1 h2 => high_upper hsg hl h2 (fun E hEJ => by
          have := h1 hEJ; simp only [Set.mem_ofPred_eq] at this; exact this.le) l hl0) hE hJ
      refine ((lintegral_mono fun E => ENNReal.ofReal_le_ofReal (?_ : 2 * highGauss lam (sg * E) ≤
        2 * ((Real.sqrt (2 * Real.pi) * lam)⁻¹ * 1))).trans_lt ?_).ne
      · unfold highGauss
        gcongr
        exact Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))
      · rw [setLIntegral_const]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hK.measure_lt_top

/-! ### (7.2) on every space -/

/-- On the plane the states of positive radius beyond an energy `w` have at most the part
`e^{-c w²/λ²}` of the intensity, from (7.2) [high:rad] on tori with constant `c`, threshold `v₁`
and tightness above the shifted edge (2.1) [eq:shift]. -/
private theorem highSpace_window {v₁ lam₁ c : ℝ} (hv₁ : 0 < v₁)
    (h : ∀ sg lam : ℝ, IsEdgeSign sg → 0 < lam → lam ≤ lam₁ → ∀ J : Set ℝ, MeasurableSet J →
      (∀ E ∈ J, v₁ ≤ sg * E) → ∀ (l : ℕ) (hl : 0 < l), 500 ≤ l →
        (Space.torus l hl).intensity (invDisorder lam) J (Space.ind fun _ r => 0 < r) ≤
          (Space.torus l hl).total (invDisorder lam) J fun E =>
            ENNReal.ofReal (Real.exp (-(c * (E ^ 2 / lam ^ 2)))))
    (hc : 0 < c) {sg lam w : ℝ} (hsg : IsEdgeSign sg) (hl : 0 < lam) (hl₁ : lam ≤ lam₁)
    (ht : ToriTight (invDisorder lam)
      {E | 1 * (lam ^ 2 * (lam ^ 2)⁻¹) < sg * E - shiftedEdge lam})
    (hw : v₁ ≤ w) (hw9 : 9 ≤ w) {J : Set ℝ} (hJ : MeasurableSet J) (hE : ∀ E ∈ J, w < sg * E) :
    Space.plane.intensity (invDisorder lam) J (Space.ind fun _ r => 0 < r) ≤
      ENNReal.ofReal (Real.exp (-(c * (w ^ 2 / lam ^ 2)))) *
        Space.plane.total (invDisorder lam) J fun _ => 1 := by
  have hM := highSpace_inv_pos hl
  have hG : IsOpen {E : ℝ | w < sg * E} := isOpen_lt continuous_const (by fun_prop)
  have htG : ToriTight (invDisorder lam) {E : ℝ | w < sg * E} := by
    intro K hK
    refine ht K (hK.trans fun E hEG => ?_)
    have h1 : w < sg * E := hEG
    have h2 := highSpace_edge hl
    have h3 : lam ^ 2 * (lam ^ 2)⁻¹ = 1 := mul_inv_cancel₀ (pow_pos hl 2).ne'
    simp only [Set.mem_ofPred_eq]
    rw [h3]; linarith
  have e : (Space.ind fun (_ : ℝ) (r : ℕ) => (0 : ℝ) < r) = Space.ind fun _ r => 0 < r :=
    congrArg Space.ind (funext fun _ => funext fun _ => propext Nat.cast_pos)
  have key := plane_radius_le hM hG htG (R := 0)
    (q := ENNReal.ofReal (Real.exp (-(c * (w ^ 2 / lam ^ 2))))) ENNReal.ofReal_ne_top 500
    (fun l hl0 hl500 J' hJ' hm => by
      rw [e]
      have h1 : ∀ E ∈ J', w < sg * E := fun E hEJ => hJ' hEJ
      refine (h sg lam hsg hl hl₁ J' hm (fun E hEJ => hw.trans (h1 E hEJ).le) l hl0 hl500).trans ?_
      obtain ⟨ρ, hρ, -, hρ'⟩ := (Space.torus l hl0).exists_density hM
      rw [hρ' J' _ hm (by fun_prop), hρ' J' _ hm measurable_const,
        ← lintegral_const_mul _ (show Measurable fun E => 1 * ρ E by fun_prop)]
      refine setLIntegral_mono (by fun_prop) fun E hEJ => ?_
      rw [one_mul]
      have h2 : w ^ 2 ≤ E ^ 2 := by
        rw [← highSpace_sign_sq hsg E]
        exact pow_le_pow_left₀ (hv₁.le.trans hw) (h1 E hEJ).le 2
      have h3 : c * (w ^ 2 / lam ^ 2) ≤ c * (E ^ 2 / lam ^ 2) := by gcongr
      gcongr ENNReal.ofReal (Real.exp ?_) * _
      linarith)
    (J := J) (fun E hEJ => hE E hEJ) hJ
  rwa [e] at key

/-- (7.2) [high:rad] on the plane and on tori of side at least 500, as an inequality of measures. -/
theorem space_high_radius : ∃ v₀ lam₀ c : ℝ, 0 < v₀ ∧ 0 < lam₀ ∧ 0 < c ∧ ∀ sg lam : ℝ,
    IsEdgeSign sg → 0 < lam → lam ≤ lam₀ → ∀ J : Set ℝ, MeasurableSet J →
    (∀ E ∈ J, v₀ ≤ sg * E) → ∀ X : Space, X.SideGE 500 →
      X.intensity (invDisorder lam) J (Space.ind fun _ r => 0 < r) ≤
        X.total (invDisorder lam) J fun E =>
          ENNReal.ofReal (Real.exp (-(c * (E ^ 2 / lam ^ 2)))) := by
  obtain ⟨v₁, lam₁, c, hv₁, hlam₁, hc, h⟩ := high_radius
  obtain ⟨s₀, hs₀, htight⟩ := tori_tight (τ₀ := 1) one_pos
  have hs : 0 < Real.sqrt s₀ := Real.sqrt_pos.2 (by linarith)
  have hv6 : 6 ≤ max v₁ 6 := le_max_right _ _
  have hv1 : v₁ ≤ max v₁ 6 := le_max_left _ _
  refine ⟨2 * max v₁ 6, min lam₁ (Real.sqrt s₀)⁻¹, c / 4, by linarith,
    lt_min hlam₁ (inv_pos.2 hs), by linarith, fun sg lam hsg hl hl' J hJ hE X hX => ?_⟩
  have hl₁ : lam ≤ lam₁ := hl'.trans (min_le_left _ _)
  have hls : lam * Real.sqrt s₀ ≤ 1 := by
    have := hl'.trans (min_le_right _ _)
    rwa [← one_div, le_div_iff₀ hs] at this
  have hM := highSpace_inv_pos hl
  have hl2 : 0 < lam ^ 2 := by positivity
  cases X with
  | torus l hl0 =>
    have hl500 : 500 ≤ l := Nat.cast_le.1 (show ((500 : ℕ) : ℝ) ≤ l from hX)
    refine (h sg lam hsg hl hl₁ J hJ (fun E hEJ => le_trans (by linarith) (hE E hEJ)) l hl0
      hl500).trans ?_
    obtain ⟨ρ, hρ, -, hρ'⟩ := (Space.torus l hl0).exists_density hM
    rw [hρ' J _ hJ (by fun_prop), hρ' J _ hJ (by fun_prop)]
    refine setLIntegral_mono (by fun_prop) fun E _ => ?_
    gcongr
    linarith
  | plane =>
    have hsl : s₀ ≤ (lam ^ 2)⁻¹ := by
      have h1 : (lam * Real.sqrt s₀) ^ 2 ≤ 1 := pow_le_one₀ (by positivity) hls
      rw [mul_pow, Real.sq_sqrt (by linarith)] at h1
      rw [← one_div, le_div_iff₀ hl2]
      linarith
    have hsq : lam * Real.sqrt (lam ^ 2)⁻¹ ≤ 1 := by
      rw [Real.sqrt_inv, Real.sqrt_sq hl.le, mul_inv_cancel₀ hl.ne']
    have ht := htight lam (lam ^ 2)⁻¹ hl hsl hsq sg hsg
    -- the windows `v₀ 2^{k/2} ≤ ±E < v₀ 2^{(k+1)/2}`
    set a : ℕ → ℝ := fun k => 2 * max v₁ 6 * Real.sqrt 2 ^ k with ha
    set S : ℕ → Set ℝ := fun k => J ∩ (fun E => sg * E) ⁻¹' Set.Ico (a k) (a (k + 1)) with hS
    have h2 : 1 < Real.sqrt 2 := Real.lt_sqrt_of_sq_lt (by norm_num)
    have hmono : Monotone a := fun i j hij => by
      simp only [ha]
      gcongr
      · exact h2.le
    have ha0 : ∀ k, 2 * max v₁ 6 ≤ a k := fun k =>
      le_mul_of_one_le_right (by linarith) (one_le_pow₀ h2.le)
    have hU : J = ⋃ k, S k := by
      refine Set.Subset.antisymm (fun E hEJ => Set.mem_iUnion.2 ?_)
        (Set.iUnion_subset fun k => Set.inter_subset_left)
      have hbig : ∃ n, sg * E < a n :=
        (((tendsto_pow_atTop_atTop_of_one_lt h2).const_mul_atTop
          (show 0 < 2 * max v₁ 6 by linarith)).eventually_gt_atTop (sg * E)).exists
      have h0 : Nat.find hbig ≠ 0 := by
        intro h0
        have h3 := Nat.find_spec hbig
        rw [h0] at h3
        simp only [ha, pow_zero, mul_one] at h3
        exact (hE E hEJ).not_gt h3
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero h0
      have h4 := Nat.find_spec hbig
      rw [hk] at h4
      exact ⟨k, hEJ, not_lt.1 (Nat.find_min hbig (by omega)), h4⟩
    have hdis : Pairwise (Function.onFun Disjoint S) := by
      refine (pairwise_disjoint_on S).2 fun i j hij => Set.disjoint_left.2 fun E hi hj => ?_
      exact (hi.2.2.trans_le ((hmono (Nat.succ_le_of_lt hij)).trans hj.2.1)).false
    have hSm : ∀ k, MeasurableSet (S k) := fun k =>
      hJ.inter (measurableSet_Ico.preimage (measurable_const_mul sg))
    -- the states of positive radius carry a measure in the energy
    obtain ⟨Λ, hΛ⟩ := exists_planeMark_measure hM
      (m := fun e _ ψ => ‖ψ 0‖ₑ ^ 2 * Space.ind (fun _ r => 0 < r) e (planeRadius ψ))
      (by
        refine (((measurable_pi_apply 0).comp (measurable_snd.comp measurable_snd)).eNorm.pow_const
          2).mul (Measurable.ite ?_ measurable_const measurable_const)
        exact measurableSet_lt measurable_const
          (measurable_planeRadius.comp (measurable_snd.comp measurable_snd)))
      (fun e _ ψ z hz => by
        rw [planeRadius_smul ψ hz, Pi.smul_apply, eNorm_smul,
          show ‖z‖ₑ = 1 by rw [← ofReal_norm, hz, ENNReal.ofReal_one], one_mul])
    have hΛ' : ∀ K, MeasurableSet K →
        Λ K = Space.plane.intensity (invDisorder lam) K (Space.ind fun _ r => 0 < r) := hΛ
    obtain ⟨ρ, hρ, -, hρ'⟩ := Space.plane.exists_density hM
    have hstep : ∀ k, Λ (S k) ≤
        ∫⁻ E in S k, ENNReal.ofReal (Real.exp (-(c / 4 * (E ^ 2 / lam ^ 2)))) * ρ E := by
      intro k
      have hak := ha0 k
      have hak0 : 0 < a k := by linarith
      rw [hΛ' _ (hSm k)]
      refine (highSpace_window (w := 3 / 4 * a k) hv₁ h hc hsg hl hl₁ ht (by linarith)
        (by linarith) (hSm k) (fun E hES => lt_of_lt_of_le (by linarith) hES.2.1)).trans ?_
      rw [hρ' (S k) _ (hSm k) measurable_const,
        ← lintegral_const_mul _ (show Measurable fun E => 1 * ρ E by fun_prop)]
      refine setLIntegral_mono (by fun_prop) fun E hES => ?_
      rw [one_mul]
      gcongr ENNReal.ofReal (Real.exp ?_) * _
      have hsucc : a (k + 1) = a k * Real.sqrt 2 := by
        simp only [ha, pow_succ, mul_assoc]
      have h3 : E ^ 2 ≤ 2 * a k ^ 2 := by
        have h4 : sg * E ≤ a k * Real.sqrt 2 := hsucc ▸ hES.2.2.le
        have h5 := pow_le_pow_left₀ (hak0.le.trans hES.2.1) h4 2
        rw [highSpace_sign_sq hsg, mul_pow, Real.sq_sqrt zero_le_two] at h5
        linarith
      have h6 : c / 4 * E ^ 2 ≤ c * (3 / 4 * a k) ^ 2 := by
        have h7 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ c / 4 by linarith)
        have h8 := mul_nonneg hc.le (sq_nonneg (a k))
        nlinarith
      have h9 := div_le_div_of_nonneg_right h6 hl2.le
      rw [mul_div_assoc, mul_div_assoc] at h9
      linarith
    rw [← hΛ' J hJ, hρ' J _ hJ (by fun_prop), hU, measure_iUnion hdis hSm,
      lintegral_iUnion hSm hdis]
    exact tsum_le_tsum hstep

/-! ### The last two clauses of Theorem 7 -/

/-- The second clause of Theorem 7 [main:lattice]: the radius is zero at large energies, up to the
ratio of (7.2) [high:rad]. -/
theorem high_zero_radius : ∃ v₀ lam₀ c : ℝ, 0 < v₀ ∧ 0 < lam₀ ∧ 0 < c ∧ ∀ lam : ℝ, 0 < lam →
    lam ≤ lam₀ → ∀ V : ℝ, v₀ ≤ V → ∀ sg, IsEdgeSign sg → ∀ J : Set ℝ, MeasurableSet J →
    0 < volume J → (∀ E ∈ J, V ≤ sg * E) → ∀ X : Space, X.SideGE 500 →
      X.IntensityTail (invDisorder lam) J (fun _ r => 0 < r)
        (Real.exp (-c * V ^ 2 / lam ^ 2)) := by
  obtain ⟨v₀, m, c, hv, hm, hc, h⟩ := space_high_radius
  refine ⟨v₀, m, c, hv, hm, hc, fun lam hl hl' V hV sg hsg J hJ hvol hE X hX => ?_⟩
  refine (X.intensityTail_iff (highSpace_inv_pos hl) hJ hvol (F := fun _ r => 0 < r)
    fun r => MeasurableSet.const _).2 ((h sg lam hsg hl hl' J hJ
      (fun E hEJ => hV.trans (hE E hEJ)) X hX).trans ?_)
  obtain ⟨ρ, hρ, -, hρ'⟩ := X.exists_density (highSpace_inv_pos hl)
  rw [hρ' J _ hJ (by fun_prop), hρ' J _ hJ measurable_const,
    ← lintegral_const_mul _ (show Measurable fun e => 1 * ρ e by fun_prop)]
  refine setLIntegral_mono (by fun_prop) fun E hEJ => ?_
  rw [one_mul]
  gcongr
  have h1 : V ^ 2 ≤ E ^ 2 := by
    rw [← highSpace_sign_sq hsg E]
    exact pow_le_pow_left₀ (hv.le.trans hV) (hE E hEJ) 2
  have h2 : c * (V ^ 2 / lam ^ 2) ≤ c * (E ^ 2 / lam ^ 2) := by gcongr
  have h3 : -c * V ^ 2 / lam ^ 2 = -(c * (V ^ 2 / lam ^ 2)) := by ring
  rw [h3]; linarith

/-- The lower exponent of the third clause of Theorem 7 [main:lattice] against that of
(7.1) [high:den]. -/
private theorem highSpace_low {C ε lam v : ℝ} (hC : 0 < C) (hε : 0 < ε) (hl : 0 < lam)
    (hl1 : lam ≤ 1) (h2 : 2 ≤ v) (hv : 4 * C / ε ≤ v) :
    Real.exp (-(1 + ε) * v ^ 2 / (2 * lam ^ 2)) ≤
      (C * lam)⁻¹ * Real.exp (-((v ^ 2 / 2 + C * (v + 1)) / lam ^ 2)) := by
  have hl2 : 0 < lam ^ 2 := by positivity
  have hl3 : lam ^ 2 ≤ 1 := pow_le_one₀ hl.le hl1
  have h1 : Real.exp (-(C / lam ^ 2)) ≤ (C * lam)⁻¹ := by
    rw [Real.exp_neg]
    refine inv_anti₀ (by positivity) ?_
    have h3 : C ≤ C / lam ^ 2 := le_div_self hC.le hl2 hl3
    calc C * lam ≤ C := mul_le_of_le_one_right hC.le hl1
      _ ≤ C / lam ^ 2 + 1 := by linarith
      _ ≤ _ := Real.add_one_le_exp _
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le)
  rw [← Real.exp_add, Real.exp_le_exp]
  have h4 : 4 * C ≤ v * ε := (div_le_iff₀ hε).1 hv
  have h5 : C + (v ^ 2 / 2 + C * (v + 1)) ≤ (1 + ε) * v ^ 2 / 2 := by nlinarith
  have h6 := div_le_div_of_nonneg_right h5 hl2.le
  have e1 : -(C / lam ^ 2) + -((v ^ 2 / 2 + C * (v + 1)) / lam ^ 2) =
      -((C + (v ^ 2 / 2 + C * (v + 1))) / lam ^ 2) := by ring
  have e2 : -(1 + ε) * v ^ 2 / (2 * lam ^ 2) = -((1 + ε) * v ^ 2 / 2 / lam ^ 2) := by
    field_simp
  rw [e1, e2]; linarith

/-- The upper exponent of (7.1) [high:den] against that of the third clause of
Theorem 7 [main:lattice]. -/
private theorem highSpace_up {ε lam v : ℝ} (hε : 0 < ε) (hl : 0 < lam) (hl1 : lam ≤ 1)
    (h2 : 2 ≤ v) (hv : 4 / ε ^ 2 ≤ v) :
    2 * highGauss lam v ≤ Real.exp (-(1 - ε) * v ^ 2 / (2 * lam ^ 2)) := by
  have hl2 : 0 < lam ^ 2 := by positivity
  have hl3 : lam ^ 2 ≤ lam := by nlinarith
  have hpi : 2 ≤ Real.sqrt (2 * Real.pi) :=
    Real.le_sqrt_of_sq_le (by nlinarith [Real.pi_gt_three])
  have h1 : 2 * (Real.sqrt (2 * Real.pi) * lam)⁻¹ ≤ Real.exp (1 / lam ^ 2) := by
    have h3 : (Real.sqrt (2 * Real.pi) * lam)⁻¹ ≤ (2 * lam ^ 2)⁻¹ :=
      inv_anti₀ (by positivity) (mul_le_mul hpi hl3 hl2.le (by positivity))
    calc _ ≤ 2 * (2 * lam ^ 2)⁻¹ := by linarith
      _ = 1 / lam ^ 2 := by field_simp
      _ ≤ 1 / lam ^ 2 + 1 := by linarith
      _ ≤ _ := Real.add_one_le_exp _
  have h0 : 0 ≤ v := by linarith
  set r := Real.sqrt v with hr
  have hr2 : r ^ 2 = v := Real.sq_sqrt h0
  have hr0 : 0 ≤ r := Real.sqrt_nonneg v
  have h4 : 2 ≤ ε * r := by
    have : (2 / ε) ^ 2 ≤ v := by rw [div_pow]; linarith [show (2 : ℝ) ^ 2 = 4 by norm_num]
    have := Real.le_sqrt_of_sq_le this
    rw [div_le_iff₀ hε] at this; linarith [mul_comm ε r]
  have h5 : 2 + (1 - ε) * v ^ 2 ≤ (v - r) ^ 2 := by
    have h6 : 2 * v * r ≤ ε * v ^ 2 := by
      have := mul_le_mul_of_nonneg_left h4 (mul_nonneg h0 hr0)
      calc 2 * v * r = v * r * 2 := by ring
        _ ≤ v * r * (ε * r) := this
        _ = ε * (v * r ^ 2) := by ring
        _ = ε * v ^ 2 := by rw [hr2]; ring
    nlinarith
  rw [highGauss, ← mul_assoc]
  refine (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add, Real.exp_le_exp]
  have h7 := div_le_div_of_nonneg_right h5 (show 0 ≤ 2 * lam ^ 2 by positivity)
  have e1 : (2 + (1 - ε) * v ^ 2) / (2 * lam ^ 2) =
      1 / lam ^ 2 - -(1 - ε) * v ^ 2 / (2 * lam ^ 2) := by field_simp; ring
  rw [e1] at h7
  linarith

/-- The third clause of Theorem 7 [main:lattice]: the density at large energies. The bound of the
disorder is chosen before `ε`. -/
theorem high_density : ∃ lam₀ > (0 : ℝ), ∀ ε > (0 : ℝ), ∃ v₀ : ℝ, ∀ lam : ℝ, 0 < lam →
    lam ≤ lam₀ → ∀ sg, IsEdgeSign sg → ∀ J : Set ℝ, MeasurableSet J → (∀ E ∈ J, v₀ ≤ sg * E) →
    ∀ X : Space, X.SideGE 500 →
      ∫⁻ E in J, ENNReal.ofReal (Real.exp (-(1 + ε) * E ^ 2 / (2 * lam ^ 2))) ≤
        X.total (invDisorder lam) J (fun _ => 1) ∧
      X.total (invDisorder lam) J (fun _ => 1) ≤
        ∫⁻ E in J, ENNReal.ofReal (Real.exp (-(1 - ε) * E ^ 2 / (2 * lam ^ 2))) := by
  obtain ⟨C, hC, h⟩ := space_high_density
  refine ⟨1, one_pos, fun ε hε => ⟨max 33 (max (4 * C / ε) (4 / ε ^ 2)),
    fun lam hl hl1 sg hsg J hJ hE X hX => ?_⟩⟩
  have hX' : X.SideGE 5 := by
    cases X with
    | plane => trivial
    | torus l hl0 => exact le_trans (by norm_num) hX
  obtain ⟨h1, h2⟩ := h sg lam hsg hl hl1 J hJ
    (fun E hEJ => by linarith [(le_max_left _ _).trans (hE E hEJ)]) X hX'
  refine ⟨(setLIntegral_mono (by fun_prop) fun E hEJ => ENNReal.ofReal_le_ofReal ?_).trans h1,
    h2.trans (setLIntegral_mono (by fun_prop) fun E hEJ => ENNReal.ofReal_le_ofReal ?_)⟩
  · rw [← highSpace_sign_sq hsg E]
    exact highSpace_low hC hε hl hl1 (by linarith [(le_max_left _ _).trans (hE E hEJ)])
      (((le_max_left _ _).trans (le_max_right _ _)).trans (hE E hEJ))
  · rw [← highSpace_sign_sq hsg E]
    exact highSpace_up hε hl hl1 (by linarith [(le_max_left _ _).trans (hE E hEJ)])
      (((le_max_right _ _).trans (le_max_right _ _)).trans (hE E hEJ))

end AndersonEdge
