module

public import AndersonEdge.Support.Chaos
public import AndersonEdge.Support.Grid

/-!
# The local event modulo a scalar

(71.3) [disp:support:3]: on every square of fixed scaled size the form of `K_h` minus a bounded
deterministic number is close to the free form, with probability bounded from below for small `h`.
-/

@[expose] public section

open Anderson2D.Fourier MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

noncomputable section

namespace AndersonEdge

/-- The event of (71.3) [disp:support:3] on the grid is monotone in the accuracy. -/
private theorem local_gridForm_mono {N : ℕ} [NeZero N] {h ε ε' b : ℝ} {V : Site N → ℝ}
    (hε : ε ≤ ε') (H : GridForm h ε b V) : GridForm h ε' b V := by
  obtain ⟨Y, h1, h2⟩ := H
  refine ⟨Y, fun x => (h1 x).trans hε, fun w => (h2 w).trans ?_⟩
  have : 0 ≤ ((N * h) ^ 2)⁻¹ * gridEnergy w + gridMass w := by
    unfold gridEnergy gridMass
    positivity
  exact mul_le_mul_of_nonneg_right hε this

/-- The real field with the coefficients `a k * X k`, as in §71.2 [ss:support:2]. -/
def local_hatField {N : ℕ} [NeZero N] (a X : Site N → ℂ) (x : Site N) : ℝ :=
  (∑ k, a k * X k * phase N k x).re

/-- The field depends measurably on its coefficients. -/
private theorem local_hatField_meas {N : ℕ} [NeZero N] (a : Site N → ℂ) :
    Measurable (local_hatField a) := by
  unfold local_hatField
  refine measurable_pi_iff.2 fun x => Complex.measurable_re.comp ?_
  exact Finset.measurable_sum _ fun k _ => ((measurable_pi_apply k).const_mul _).mul_const _

/-- The squared Sobolev norm is a measurable function of a real field. -/
private theorem local_sobSq_meas {N : ℕ} [NeZero N] (α : ℝ) :
    Measurable fun f : Site N → ℝ => sobSq α fun x => ((f x : ℝ) : ℂ) := by
  unfold sobSq gridHat
  fun_prop

/-- Markov's inequality with an explicit bound of the failure probability. -/
private theorem local_markov {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f : Ω → ℝ}
    (hf : Measurable f) {t c q : ℝ} (ht : 0 < t)
    (H : ∫⁻ ω, ENNReal.ofReal (f ω) ∂μ ≤ ENNReal.ofReal c)
    (hc : c ≤ q * t) : μ {ω | t < f ω} ≤ ENNReal.ofReal q := by
  have h1 := mul_meas_ge_le_lintegral₀ (μ := μ) hf.ennreal_ofReal.aemeasurable (ENNReal.ofReal t)
  have h2 : ENNReal.ofReal t * μ {ω | t < f ω} ≤ ENNReal.ofReal t * ENNReal.ofReal q := by
    refine ((mul_le_mul_right (measure_mono fun ω hω => ?_) _).trans h1).trans (H.trans ?_)
    · exact ENNReal.ofReal_le_ofReal (le_of_lt hω)
    · rw [← ENNReal.ofReal_mul ht.le, mul_comm t]; exact ENNReal.ofReal_le_ofReal hc
  exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.2 ht).ne' ENNReal.ofReal_ne_top).1 h2

/-- A negative power tends to zero. -/
private theorem local_pow_small {C t : ℝ} (ht : 0 < t) {s : ℝ} (hs : 0 < s) :
    ∀ᶠ m : ℕ in atTop, C * (m : ℝ) ^ (-s) ≤ t := by
  have := ((tendsto_rpow_neg_atTop hs).comp tendsto_natCast_atTop_atTop).const_mul C
  rw [mul_zero] at this
  exact this.eventually (eventually_le_nhds ht)

/-- (71.3) [disp:support:3] on the periodic grids of bounded scaled side. -/
theorem grid_event (r₁ : ℝ) (hr₁ : 1 ≤ r₁) {ε : ℝ} (hε : 0 < ε) :
    ∃ β p : ℝ, 0 < β ∧ 0 < p ∧ ∃ N₀ : ℕ, ∀ (N : ℕ) [NeZero N] (h : ℝ), N₀ ≤ N → 0 < h →
      1 ≤ N * h → N * h ≤ r₁ → ∃ b : ℝ, |b| ≤ β ∧ ∃ S : Set (Site N → ℝ), MeasurableSet S ∧
        (∀ V ∈ S, GridForm h ε b V) ∧ ENNReal.ofReal p ≤ noiseLaw N S := by
  obtain ⟨Cf, hCf, F⟩ := gridForm_of_small
  obtain ⟨Cl, hCl, low⟩ := band_holder
  obtain ⟨Ch, hCh, high⟩ := high_holder
  obtain ⟨Cq, hCq, chaos⟩ := highQuad_sob
  obtain ⟨Cg, hCg, grad⟩ := highGrad_sob
  obtain ⟨Co, hCo, off⟩ := highOffset_abs_le
  set η := min 1 (ε / (Cf * r₁ ^ 2)) with hη
  have hη0 : 0 < η := by positivity
  have hη1 : η ≤ 1 := min_le_left _ _
  set κ := Real.sqrt (16 * Cg) with hκ
  have hκ0 : 0 ≤ κ := Real.sqrt_nonneg _
  have hκ2 : κ ^ 2 = 16 * Cg := Real.sq_sqrt (by positivity)
  obtain ⟨m, hm1, hm2, hm3⟩ : ∃ m : ℕ, 1 ≤ m ∧
      Ch * r₁ * (m : ℝ) ^ (-(1 / 8) : ℝ) ≤ 1 / 8 * (η / 2) ∧
      Cq * (m : ℝ) ^ (-(1 / 4) : ℝ) ≤ 1 / 8 * (η / 4) ^ 2 :=
    ((eventually_ge_atTop 1).and ((local_pow_small (by positivity) (by norm_num)).and
      (local_pow_small (by positivity) (by norm_num)))).exists
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm1
  set w := min (η / 4) (η / (16 * (κ + 1))) with hw
  have hw0 : 0 < w := by positivity
  set δ := w / (Cl * m ^ 3) with hδ
  have hδ0 : 0 < δ := by positivity
  have hδw : Cl * m ^ 3 * δ = w := by rw [hδ]; field_simp
  obtain ⟨p, hp, ball⟩ := band_ball m hδ0
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1
    (local_pow_small (C := 1) hη0 (show (0 : ℝ) < 1 / 4 by norm_num))
  refine ⟨Co * (1 + r₁ ^ 2) + (2 * m + 1) ^ 2, p / 2, by positivity, by positivity, N₀, ?_⟩
  intro N _ h hN hh hr hr'
  set r : ℝ := N * h with hrdef
  have hr0 : 0 < r := by linarith
  have : IsProbabilityMeasure (noiseLaw N) := by unfold noiseLaw; infer_instance
  set E := highCounter N m r with hE
  refine ⟨edgeShift h - E, (off N m h hh hr).trans (by gcongr), ?_⟩
  set aY : Site N → ℂ := fun k => ((r / (r ^ 2 + gridSymbol k) : ℝ) : ℂ) with haY
  set aG : Fin 4 → Site N → ℂ := fun i => gradSymbol r (gridDir i) with haG
  have hdir : ∀ i : Fin 4, (gridDir i : Site N) = (1, 0) ∨ (gridDir i : Site N) = -(1, 0) ∨
      (gridDir i : Site N) = (0, 1) ∨ (gridDir i : Site N) = -(0, 1) := by
    intro i; fin_cases i <;> simp [gridDir]
  have nY : ∀ k, ‖aY k‖ ≤ 1 := by
    intro k
    have hs : 0 ≤ gridSymbol k := by unfold gridSymbol; positivity
    simp only [haY]
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), div_le_one (by positivity)]
    nlinarith
  have nG : ∀ i k, ‖aG i k‖ ≤ 1 := fun i k => ((massField_gradient hr0 (hdir i)).1 k).trans
    (Real.rpow_le_one_of_one_le_of_nonpos (by
      have : 0 ≤ freqSq k := by unfold freqSq; positivity
      linarith) (by norm_num))
  -- The conditions on the high coefficients.
  set hY : (Site N → ℂ) → ℝ := fun X => holderNorm (3 / 4) (local_hatField aY X) with hhY
  set hQ : (Site N → ℂ) → ℝ := fun X => sobSq (-(1 / 4)) fun x =>
    ((2⁻¹ * (∑ i, local_hatField (aG i) X x ^ 2) - E : ℝ) : ℂ) with hhQ
  set hG : Fin 4 → (Site N → ℂ) → ℝ := fun i X => sobSq (-(1 / 4)) fun x =>
    ((local_hatField (aG i) X x : ℝ) : ℂ) with hhG
  have mY : Measurable hY := (holderNorm_add_le (N := N) 0 0).1.comp (local_hatField_meas aY)
  have mf : ∀ i x, Measurable fun X => local_hatField (aG i) X x := fun i x =>
    (measurable_pi_apply x).comp (local_hatField_meas (aG i))
  have mQ : Measurable hQ := (local_sobSq_meas (N := N) (-(1 / 4))).comp (g := fun f : Site N → ℝ =>
    sobSq (-(1 / 4)) fun x => ((f x : ℝ) : ℂ))
    (f := fun X x => 2⁻¹ * (∑ i, local_hatField (aG i) X x ^ 2) - E)
    (measurable_pi_iff.2 fun x => ((Finset.measurable_sum _ fun i _ =>
      (mf i x).pow_const 2).const_mul _).sub_const _)
  have mG : ∀ i, Measurable (hG i) := fun i => (local_sobSq_meas (N := N) (-(1 / 4))).comp
    (local_hatField_meas (aG i))
  set B := bandHat m false (N := N) with hB
  have mB : Measurable B := (band_hat m false aY 0 0).1
  have fY : ∀ V, local_hatField aY (B V) = massBand m false r V := fun V => funext fun x =>
    (band_hat m false aY V x).2.symm
  have fG : ∀ i V, local_hatField (aG i) (B V) = gradBand m false r i V := fun i V =>
    funext fun x => (band_hat m false (aG i) V x).2.symm
  have pY : noiseLaw N {V | η / 2 < hY (B V)} ≤ ENNReal.ofReal (1 / 8) := by
    refine local_markov (mY.comp mB) (by positivity)
      (c := Ch * r * (m : ℝ) ^ (-(1 / 8) : ℝ)) ?_ (le_trans (by gcongr) hm2)
    simp only [Function.comp_apply, hhY, fY]
    exact high N m r hm1 hr
  have pQ : noiseLaw N {V | (η / 4) ^ 2 < hQ (B V)} ≤ ENNReal.ofReal (1 / 8) := by
    refine local_markov (mQ.comp mB) (by positivity)
      (c := Cq * (m : ℝ) ^ (-(1 / 4) : ℝ)) ?_ hm3
    simp only [Function.comp_apply, hhQ, fG]
    exact chaos N m r hm1 hr
  have pG : ∀ i, noiseLaw N {V | κ ^ 2 < hG i (B V)} ≤ ENNReal.ofReal (1 / 16) := by
    intro i
    refine local_markov ((mG i).comp mB) (by rw [hκ2]; positivity) (c := Cg) ?_
      (by rw [hκ2]; linarith)
    simp only [Function.comp_apply, hhG, fG]
    exact grad N m r hr i
  set H : Set (Site N → ℂ) :=
    {X | hY X ≤ η / 2 ∧ hQ X ≤ (η / 4) ^ 2 ∧ ∀ i, hG i X ≤ κ ^ 2} with hH
  have mH : MeasurableSet H := by
    have e : H = {X | hY X ≤ η / 2} ∩
        ({X | hQ X ≤ (η / 4) ^ 2} ∩ ⋂ i, {X | hG i X ≤ κ ^ 2}) := by
      ext X; simp [hH]
    rw [e]
    exact (measurableSet_le mY measurable_const).inter ((measurableSet_le mQ measurable_const).inter
      (MeasurableSet.iInter fun i => measurableSet_le (mG i) measurable_const))
  set Lo : Set (Site N → ℂ) := {X | ∀ k, ‖X k‖ ≤ δ} with hLo
  have mLo : MeasurableSet Lo := by
    simp only [hLo, Set.ofPred_forall]
    exact MeasurableSet.iInter fun k => measurableSet_le (measurable_pi_apply k).norm
      measurable_const
  have pH : ENNReal.ofReal (1 / 2) ≤ noiseLaw N (B ⁻¹' H) := by
    have hc : (B ⁻¹' H)ᶜ ⊆ ({V | η / 2 < hY (B V)} ∪ {V | (η / 4) ^ 2 < hQ (B V)}) ∪
        ⋃ i, {V | κ ^ 2 < hG i (B V)} := by
      intro V hV
      by_contra hcon
      simp only [Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq, not_or, not_exists,
        not_lt] at hcon
      exact hV ⟨hcon.1.1, hcon.1.2, hcon.2⟩
    have h1 : noiseLaw N (B ⁻¹' H)ᶜ ≤ ENNReal.ofReal (1 / 2) := by
      refine (measure_mono hc).trans ((measure_union_le _ _).trans ?_)
      refine (add_le_add ((measure_union_le _ _).trans (add_le_add pY pQ))
        ((measure_iUnion_fintype_le _ _).trans (Finset.sum_le_sum fun i _ => pG i))).trans ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← ENNReal.ofReal_add (by norm_num) (by norm_num),
        show ((4 : ℕ) : ℝ≥0∞) = ENNReal.ofReal 4 by simp, ← ENNReal.ofReal_mul (by norm_num),
        ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      exact ENNReal.ofReal_le_ofReal (by norm_num)
    have h2 := prob_add_prob_compl (μ := noiseLaw N) (mB mH)
    have h3 : ENNReal.ofReal (1 / 2) + ENNReal.ofReal (1 / 2) = 1 := by
      rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
    refine (ENNReal.add_le_add_iff_right (ENNReal.ofReal_ne_top (r := 1 / 2))).1 ?_
    rw [h3, ← h2]; gcongr
  have mT : Measurable (bandHat m true : (Site N → ℝ) → Site N → ℂ) :=
    (band_hat m true aY 0 0).1
  refine ⟨bandHat m true ⁻¹' Lo ∩ B ⁻¹' H, (mT mLo).inter (mB mH), ?_, ?_⟩
  · rintro V ⟨v1, v2, v3, v4⟩
    simp only [hhY, fY] at v2
    simp only [hhQ, fG] at v3
    simp only [hhG, fG] at v4
    have lY : holderNorm (3 / 4) (massBand m true r V) ≤ w :=
      hδw ▸ low N m aY V δ hm1 nY v1
    have lG : ∀ i, holderNorm (3 / 4) (gradBand m true r i V) ≤ w := fun i =>
      hδw ▸ low N m (aG i) V δ hm1 (nG i) v1
    have hsum : holderNorm (3 / 4) (massField r V) ≤ η := by
      have e : massField r V = fun x => massBand m true r V x + massBand m false r V x :=
        funext fun x => band_split m aY V x
      rw [e]
      refine (holderNorm_add_le _ _).2.trans ?_
      have : w ≤ η / 4 := min_le_left _ _
      linarith
    refine local_gridForm_mono ?_ (F N h E η V hh hr hη0.le hη1 (by simpa using hN₀ N hN) hsum
      (Option (Option (Fin 4)))
      (fun j => j.elim (fun _ => 1) fun j => j.elim (quadBand m true r V) fun i =>
        gradBand m true r i V)
      (fun j => j.elim (fun x => quadBand m false r V x - E) fun j => j.elim (fun _ => 1) fun i =>
        gradBand m false r i V) (fun x => ?_) ?_)
    · have h1 : η ≤ ε / (Cf * r₁ ^ 2) := min_le_right _ _
      rw [le_div_iff₀ (by positivity)] at h1
      calc Cf * r ^ 2 * η ≤ Cf * r₁ ^ 2 * η := by gcongr
        _ ≤ ε := by linarith
    · rw [Fintype.sum_option, Fintype.sum_option]
      simp only [Option.elim]
      rw [quad_split m hr0 V x]; ring
    · rw [Fintype.sum_option, Fintype.sum_option]
      simp only [Option.elim]
      obtain ⟨o1, o2⟩ := one_norms (N := N)
      have q1 : Real.sqrt (sobSq (-(1 / 4)) fun x => ((quadBand m false r V x - E : ℝ) : ℂ)) ≤
          η / 4 :=
        (Real.sqrt_le_sqrt v3).trans (le_of_eq (Real.sqrt_sq (by positivity)))
      have q2 : Real.sqrt (sobSq (-(1 / 4)) fun _ : Site N => ((1 : ℝ) : ℂ)) ≤ 1 :=
        (Real.sqrt_le_sqrt o2).trans_eq Real.sqrt_one
      have q3 : ∀ i, Real.sqrt (sobSq (-(1 / 4)) fun x => ((gradBand m false r i V x : ℝ) : ℂ)) ≤
          κ :=
        fun i => (Real.sqrt_le_sqrt (v4 i)).trans (le_of_eq (Real.sqrt_sq hκ0))
      have q4 := lowQuad_holder m r V lG
      have w1 : w ≤ η / 4 := min_le_left _ _
      have w2 : w ≤ η / (16 * (κ + 1)) := min_le_right _ _
      rw [le_div_iff₀ (by positivity)] at w2
      have s1 : holderNorm (3 / 4) (fun _ : Site N => (1 : ℝ)) *
          Real.sqrt (sobSq (-(1 / 4)) fun x => ((quadBand m false r V x - E : ℝ) : ℂ)) ≤
            1 * (η / 4) :=
        mul_le_mul o1 q1 (Real.sqrt_nonneg _) zero_le_one
      have s2 : holderNorm (3 / 4) (quadBand m true r V) *
          Real.sqrt (sobSq (-(1 / 4)) fun _ : Site N => ((1 : ℝ) : ℂ)) ≤ 2 * w ^ 2 * 1 :=
        mul_le_mul q4 q2 (Real.sqrt_nonneg _) (by positivity)
      have s3 : ∑ i, holderNorm (3 / 4) (gradBand m true r i V) *
          Real.sqrt (sobSq (-(1 / 4)) fun x => ((gradBand m false r i V x : ℝ) : ℂ)) ≤
            4 * (w * κ) := by
        refine (Finset.sum_le_sum fun i _ => mul_le_mul (lG i) (q3 i) (Real.sqrt_nonneg _)
          hw0.le).trans (le_of_eq ?_)
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num
      refine (add_le_add s1 (add_le_add s2 s3)).trans ?_
      nlinarith
  · rw [(band_indep m).measure_inter_preimage_eq_mul _ _ mLo mH]
    calc _ = ENNReal.ofReal p * ENNReal.ofReal (1 / 2) := by
          rw [← ENNReal.ofReal_mul hp.le]; congr 1; ring
      _ ≤ _ := mul_le_mul' (ball N) pH

/-- (71.3) [disp:support:3] on the plane: the numbers `β` and `p` depend on the scaled size `a₀` and
on `ε`, the offset `b` on `h` as well, and one offset serves all squares of this size. -/
theorem local_event {a₀ ε : ℝ} (ha₀ : 1 ≤ a₀) (hε : 0 < ε) :
    ∃ β p h₀ : ℝ, 0 < β ∧ 0 < p ∧ 0 < h₀ ∧ ∀ h : ℝ, 0 < h → h ≤ h₀ → ∃ b : ℝ, |b| ≤ β ∧
      ∀ (a : Plane) (m : ℕ), (m : ℝ) ≤ a₀ * formLen h → ENNReal.ofReal p ≤
        planeLaw {ω | FormClose h h ε (square a m) fun x => ω x + h * b} := by
  obtain ⟨β, p, hβ, hp, N₀, H1⟩ := grid_event (2 * a₀ + 4) (by linarith) hε
  refine ⟨β, p, 1 / (N₀ + 1), hβ, hp, by positivity, fun h hh hhh => ?_⟩
  have hh1 : h ≤ 1 := hhh.trans (by
    rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg N₀ : (0 : ℝ) ≤ N₀)])
  set N := ⌈(2 * a₀ + 3) / h⌉₊ with hN
  have k1 : (2 * a₀ + 3) / h ≤ N := Nat.le_ceil _
  have k2 : (N : ℝ) < (2 * a₀ + 3) / h + 1 := Nat.ceil_lt_add_one (by positivity)
  have k3 : 2 * a₀ + 3 ≤ N * h := (div_le_iff₀ hh).1 k1
  have : NeZero N := ⟨(Nat.ceil_pos.2 (by positivity)).ne'⟩
  have k4 : N * h ≤ 2 * a₀ + 4 := by
    have : (N : ℝ) * h ≤ ((2 * a₀ + 3) / h + 1) * h := by gcongr
    rw [add_mul, div_mul_cancel₀ _ hh.ne'] at this; linarith
  have k5 : N₀ ≤ N := by
    have : (N₀ : ℝ) ≤ N := by
      rw [le_div_iff₀ (by positivity)] at hhh
      have : (N₀ + 1 : ℝ) * h ≤ N * h := by linarith
      linarith [le_of_mul_le_mul_right this hh]
    exact_mod_cast this
  obtain ⟨b, hb, S, hS, hSf, hSp⟩ := H1 N h k5 hh (by linarith) k4
  refine ⟨b, hb, fun a m hm => ?_⟩
  have hmN : m + 2 ≤ N := by
    have f1 : (formLen h : ℝ) < 1 / h + 1 := Nat.ceil_lt_add_one (by positivity)
    have f2 : 1 ≤ 1 / h := by rw [le_div_iff₀ hh]; linarith
    have f3 : (2 * a₀ + 3) / h = 2 * a₀ * (1 / h) + 3 * (1 / h) := by ring
    have : (m : ℝ) + 2 ≤ N := by nlinarith
    exact_mod_cast this
  rw [← (auxNoise_measurePreserving (N := N) a).measure_preimage hS.nullMeasurableSet] at hSp
  exact hSp.trans (measure_mono fun ω hω =>
    formClose_of_grid hh (by linarith) hmN (hSf _ hω))

/-- (71.3) [disp:support:3] on a torus that contains the square. -/
theorem local_event_torus {a₀ ε : ℝ} (ha₀ : 1 ≤ a₀) (hε : 0 < ε) :
    ∃ β p h₀ : ℝ, 0 < β ∧ 0 < p ∧ 0 < h₀ ∧ ∀ h : ℝ, 0 < h → h ≤ h₀ → ∃ b : ℝ, |b| ≤ β ∧
      ∀ (l : ℕ) [NeZero l] (z : Site l) (a : Plane) (m : ℕ), m ≤ l → (m : ℝ) ≤ a₀ * formLen h →
        MeasurableSet {U : Site l → ℝ |
          FormClose h h ε (square a m) fun x => torusPull z U x + h * b} ∧
        ENNReal.ofReal p ≤ noiseLaw l {U |
          FormClose h h ε (square a m) fun x => torusPull z U x + h * b} := by
  obtain ⟨β, p, h₀, hβ, hp, hh₀, H1⟩ := local_event ha₀ hε
  refine ⟨β, p, h₀, hβ, hp, hh₀, fun h hh hhh => ?_⟩
  obtain ⟨b, hb, H1⟩ := H1 h hh hhh
  refine ⟨b, hb, fun l _ z a m hml hma => ?_⟩
  set T : Set (Plane → ℝ) := {ω | FormClose h h ε (square a m) fun x => ω x + h * b} with hT
  have mT : MeasurableSet T := (formClose_isClosed (square a m)).measurableSet.preimage
    (by fun_prop)
  have mP : Measurable (torusPull z : (Site l → ℝ) → Plane → ℝ) := by
    unfold torusPull
    fun_prop
  have mS : MeasurableSet (torusPull z ⁻¹' T) := mP mT
  refine ⟨mS, (H1 a m hma).trans (le_of_eq ?_)⟩
  have e := lintegral_torusPull z hml (F := T.indicator 1)
    (measurable_one.indicator mT) (fun ω ω' hω => by
    have : ω ∈ T ↔ ω' ∈ T := (form_congr fun x hx => by rw [hω x hx]).1
    by_cases h1 : ω ∈ T
    · rw [Set.indicator_of_mem h1, Set.indicator_of_mem (this.1 h1), Pi.one_apply, Pi.one_apply]
    · rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem fun h2 => h1 (this.2 h2)])
  rw [lintegral_indicator_one mT] at e
  have e2 : ∫⁻ V, T.indicator 1 (torusPull z V) ∂noiseLaw l = noiseLaw l (torusPull z ⁻¹' T) := by
    rw [← lintegral_indicator_one mS]
    refine lintegral_congr fun V => ?_
    by_cases h1 : torusPull z V ∈ T
    · rw [Set.indicator_of_mem h1, Set.indicator_of_mem (Set.mem_preimage.2 h1), Pi.one_apply,
        Pi.one_apply]
    · rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem fun h2 => h1 (Set.mem_preimage.1 h2)]
  exact e.symm.trans e2

end AndersonEdge
