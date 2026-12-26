module

public import AndersonEdge.Across.MarkSet
public import AndersonEdge.Across.Translate
public import AndersonEdge.Count.Branch
public import AndersonEdge.Window.Marked

/-!
# The mean of the marked mass

§68.4 [ss:lower:4]: the mean mass on the unit square on the event `b = 1`, from
(5.12) [pt:marked-density], on tori and on the plane.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal

noncomputable section

namespace AndersonEdge

/-! ### Representatives about the centre of a host -/

/-- The periodic distance to the origin is the modulus of the least representative,
§68.4 [ss:lower:4]. -/
private theorem mark_cyclic_zero {l : ℕ} [NeZero l] (a : ZMod l) :
    cyclicDist a 0 = a.valMinAbs.natAbs := by
  rw [ZMod.valMinAbs_natAbs_eq_min, cyclicDist, sub_zero, zero_sub, ZMod.neg_val]
  split_ifs with h
  · simp [h]
  · rfl

/-- An integer of modulus less than half of the side is its own least representative,
§68.4 [ss:lower:4]. -/
private theorem mark_val_int {l : ℕ} [NeZero l] {k : ℤ} (h : 2 * k.natAbs < l) :
    (k : ZMod l).valMinAbs = k :=
  (ZMod.valMinAbs_spec _ _).2 ⟨rfl, by constructor <;> omega⟩

/-- The least representative does not change on a larger torus, §68.4 [ss:lower:4]. -/
private theorem mark_val_emb {n l : ℕ} [NeZero n] [NeZero l] (h : n ≤ l) (a : ZMod n) :
    ((a.valMinAbs : ℤ) : ZMod l).valMinAbs = a.valMinAbs := by
  have h1 := Set.mem_Ioc.1 a.valMinAbs_mem_Ioc
  exact (ZMod.valMinAbs_spec _ _).2 ⟨rfl, by constructor <;> omega⟩

/-- The sites of the host keep their distance to the centre on a larger torus,
§68.4 [ss:lower:4]. -/
private theorem mark_dist_emb {n l : ℕ} [NeZero n] [NeZero l] (h : n ≤ l) (y : Site n) :
    torusDist ((((states_rep y).1 : ZMod l), ((states_rep y).2 : ZMod l)) : Site l) 0 =
      torusDist y 0 := by
  simp only [torusDist, states_rep, Prod.fst_zero, Prod.snd_zero, mark_cyclic_zero,
    mark_val_emb h]

/-- A ball about the centre of radius less than half of the host has the same number of sites on a
larger torus, §68.4 [ss:lower:4]. -/
private theorem mark_card_ball {n l : ℕ} [NeZero n] [NeZero l] (h : n ≤ l) {R : ℕ}
    (hR : 2 * R < n) : (tball (0 : Site n) R).card = (tball (0 : Site l) R).card := by
  have hball : ∀ {m : ℕ} [NeZero m] (x : Site m), x ∈ tball (0 : Site m) R ↔
      x.1.valMinAbs.natAbs ≤ R ∧ x.2.valMinAbs.natAbs ≤ R := by
    intro m _ x
    simp only [tball, Finset.mem_filter, Finset.mem_univ, true_and, torusDist, Prod.fst_zero,
      Prod.snd_zero, mark_cyclic_zero, max_le_iff]
  have hback : ∀ x : Site l, x ∈ tball (0 : Site l) R →
      (x.1.valMinAbs : ZMod n).valMinAbs = x.1.valMinAbs ∧
        (x.2.valMinAbs : ZMod n).valMinAbs = x.2.valMinAbs := by
    intro x hx
    have h1 := (hball x).1 hx
    exact ⟨mark_val_int (by omega), mark_val_int (by omega)⟩
  refine Finset.card_nbij'
    (fun y => (((states_rep y).1 : ZMod l), ((states_rep y).2 : ZMod l)))
    (fun x => ((x.1.valMinAbs : ZMod n), (x.2.valMinAbs : ZMod n)))
    (fun y hy => ?_) (fun x hx => ?_) (fun y _ => ?_) fun x hx => ?_
  · have h1 := (hball y).1 hy
    refine (hball _).2 ?_
    simp only [states_rep, mark_val_emb h]
    exact h1
  · have h1 := (hball x).1 hx
    refine (hball _).2 ?_
    simp only [(hback x hx).1, (hback x hx).2]
    exact h1
  · simp only [states_rep, mark_val_emb h, ZMod.coe_valMinAbs]
  · simp only [states_rep, (hback x hx).1, (hback x hx).2, ZMod.coe_valMinAbs]

/-- Moving the common variable of `D` on the torus by `s` moves that of the host field by `s`,
§68.4 [ss:lower:4]. -/
private theorem mark_host_shift {n l : ℕ} [NeZero n] [NeZero l] (hnl : n ≤ l) {lam : ℝ}
    (hR : 2 * ⌊14 / lam⌋₊ < n) (V : Site l → ℝ) (z s : ℝ) :
    hostField n (torusPull 0 (withMean (midBall lam l) (z + s) V)) =
      shiftMid (midBall lam n) s (hostField n (torusPull 0 (withMean (midBall lam l) z V))) := by
  funext y
  have hmem : ((((states_rep y).1 : ZMod l), ((states_rep y).2 : ZMod l)) : Site l) ∈
      midBall lam l ↔ y ∈ midBall lam n := by
    simp only [midBall, tball, Finset.mem_filter, Finset.mem_univ, true_and, mark_dist_emb hnl]
  have hcard : (midBall lam n).card = (midBall lam l).card := mark_card_ball hnl hR
  simp only [hostField, torusPull, Prod.fst_zero, Prod.snd_zero, zero_add, shiftMid, withMean,
    hmem, hcard]
  split_ifs
  · ring
  · rw [add_zero]

/-! ### The law of the host field and the mass on the unit square -/

/-- The field on the host of side `n`, read periodically from a torus of side at least `n`, has the
law of the noise on side `n`, §68.4 [ss:lower:4]. -/
private theorem mark_law_host {n l : ℕ} [NeZero n] [NeZero l] (hnl : n ≤ l) {S : Set (Site n → ℝ)}
    (hS : MeasurableSet S) :
    noiseLaw l {V | hostField n (torusPull 0 V) ∈ S} = noiseLaw n S := by
  have hhost : Measurable fun ω : Plane → ℝ => hostField n ω := by
    refine Measurable.of_eval fun z => ?_
    unfold hostField
    fun_prop
  set F : (Plane → ℝ) → ℝ≥0∞ := fun ω => S.indicator 1 (hostField n ω) with hF
  have hFm : Measurable F := (measurable_one.indicator hS).comp hhost
  set a : Plane := (-(((n - 1) / 2 : ℕ) : ℤ), -(((n - 1) / 2 : ℕ) : ℤ)) with ha
  have hmem : ∀ z : Site n, states_rep z ∈ square a n := by
    intro z
    have h1 := z.1.valMinAbs_mem_Ioc
    have h2 := z.2.valMinAbs_mem_Ioc
    simp only [square, states_rep, ha, Finset.mem_product, Finset.mem_Ico]
    have := Set.mem_Ioc.1 h1
    have := Set.mem_Ioc.1 h2
    omega
  have hFD : ∀ ω ω' : Plane → ℝ, (∀ x ∈ square a n, ω x = ω' x) → F ω = F ω' := by
    intro ω ω' h
    have : hostField n ω = hostField n ω' := funext fun z => h _ (hmem z)
    simp only [hF, this]
  have h1 := lintegral_torusPull (l := l) 0 hnl hFm hFD
  have h2 := lintegral_torusPull (l := n) 0 le_rfl hFm hFD
  have hid : ∀ U : Site n → ℝ, hostField n (torusPull 0 U) = U := by
    intro U
    funext y
    simp only [hostField, torusPull, states_rep, Prod.fst_zero, Prod.snd_zero, zero_add,
      ZMod.coe_valMinAbs]
  have hpre : Measurable fun V : Site l → ℝ => hostField n (torusPull 0 V) := by
    refine Measurable.of_eval fun z => ?_
    unfold hostField torusPull
    fun_prop
  have h3 := h1.trans h2.symm
  simp only [hF, hid] at h3
  rw [lintegral_indicator_one hS] at h3
  rw [← h3, ← lintegral_indicator_one
    (show MeasurableSet {V : Site l → ℝ | hostField n (torusPull 0 V) ∈ S} from hpre hS)]
  rfl

/-- The mass of the periodic reading on the unit square is at most the mass on a ball of the torus
that contains it, §68.4 [ss:lower:4]. -/
private theorem mark_mass_le {l : ℕ} [NeZero l] {r ρ : ℕ} (hr : r ≤ ρ) (hl : 2 * r < l)
    (ψ : Site l → ℂ) :
    ∑ x ∈ cbox r, ‖pullOn ψ x‖ₑ ^ 2 ≤ ENNReal.ofReal (vecOn ψ (tball (0 : Site l) ρ) ^ 2) := by
  have hcoord : ∀ x ∈ cbox r, (x.1 : ZMod l).valMinAbs = x.1 ∧ (x.2 : ZMod l).valMinAbs = x.2 ∧
      x.1.natAbs ≤ r ∧ x.2.natAbs ≤ r := by
    intro x hx
    simp only [cbox, square, Finset.mem_product, Finset.mem_Ico] at hx
    exact ⟨mark_val_int (by omega), mark_val_int (by omega), by omega, by omega⟩
  have hinj : Set.InjOn (fun x : Plane => (((x.1 : ZMod l), (x.2 : ZMod l)) : Site l))
      (cbox r : Set Plane) := by
    intro x hx y hy h
    have h1 := congrArg (fun z : Site l => z.1.valMinAbs) h
    have h2 := congrArg (fun z : Site l => z.2.valMinAbs) h
    simp only [(hcoord x hx).1, (hcoord y hy).1] at h1
    simp only [(hcoord x hx).2.1, (hcoord y hy).2.1] at h2
    exact Prod.ext h1 h2
  have hsub : (cbox r).image (fun x : Plane => (((x.1 : ZMod l), (x.2 : ZMod l)) : Site l)) ⊆
      tball (0 : Site l) ρ := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
    obtain ⟨h1, h2, h3, h4⟩ := hcoord x hx
    simp only [tball, Finset.mem_filter, Finset.mem_univ, true_and, torusDist, Prod.fst_zero,
      Prod.snd_zero, mark_cyclic_zero, h1, h2]
    exact (max_le h3 h4).trans hr
  have hsum : ENNReal.ofReal (vecOn ψ (tball (0 : Site l) ρ) ^ 2) =
      ∑ y ∈ tball (0 : Site l) ρ, ‖ψ y‖ₑ ^ 2 := by
    rw [vecOn, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => by positivity),
      ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity]
    exact Finset.sum_congr rfl fun y _ => by
      rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  rw [hsum]
  refine le_trans (le_of_eq ?_) (Finset.sum_le_sum_of_subset hsub)
  rw [Finset.sum_image hinj]
  exact Finset.sum_congr rfl fun x _ => by rw [pullOn]

/-- The noise is symmetric: the mean over `V` is the mean over `sg V`, §68.4 [ss:lower:4]. -/
private theorem mark_sign {l : ℕ} [NeZero l] {sg : ℝ} (hsg : IsEdgeSign sg)
    (f : (Site l → ℝ) → ℝ≥0∞) :
    ∫⁻ V, f V ∂noiseLaw l = ∫⁻ V, f (fun y => sg * V y) ∂noiseLaw l := by
  rcases hsg with rfl | rfl
  · simp only [one_mul]
  have h : MeasurePreserving (MeasurableEquiv.neg (Site l → ℝ)) (noiseLaw l) (noiseLaw l) := by
    unfold noiseLaw
    exact measurePreserving_pi _ _ fun _ =>
      ⟨measurable_neg, ProbabilityTheory.gaussianReal_map_neg.trans (by rw [neg_zero])⟩
  rw [← h.lintegral_comp_emb (MeasurableEquiv.neg _).measurableEmbedding f]
  refine lintegral_congr fun V => congrArg f (funext fun y => ?_)
  rw [neg_one_mul, MeasurableEquiv.neg_apply, Pi.neg_apply]

/-! ### The marked mass -/

/-- The marked mass on tori, §68.4 [ss:lower:4]: (5.12) [pt:marked-density] with `ε = 1/2`, the
events `b = 1` and the complement of `𝒢`, and `a_* = e^{-2T}`. The bound is linear in the length of
the window, and no power of `λ` occurs, since the length is taken in the variable `u`. -/
theorem mark_torus : ∃ C : ℝ, 0 < C ∧ ∀ sg lam v T : ℝ, IsEdgeSign sg → 0 < lam →
    lam ≤ 1 / 20 → 0 ≤ T → ∀ (n : ℕ) [NeZero n], 40 ≤ lam * n → ∀ (l : ℕ) [NeZero l], n ≤ l →
    ∀ I ⊆ Set.Icc (v - 1) (v + 1), MeasurableSet I →
      ∫⁻ V, torusSum (l := l) (invDisorder lam) (branchSet sg lam I) (fun _ ψ =>
          markMass lam v T n (fun x => sg * torusPull 0 V x) (pullOn ψ)) V ∂noiseLaw l ≤
        ENNReal.ofReal (C * (1 + |v|) * Real.exp (2 * T)) *
          noiseLaw n {U | ¬FineGood lam v T U} ^ (1 / 2 : ℝ) * volume I := by
  obtain ⟨C, hC, h⟩ := marked_density_le (ε := 1 / 2) (by norm_num) (by norm_num)
  refine ⟨2000 * C, by positivity, ?_⟩
  intro sg lam v T hsg hlam hlam' hT n _ hn l _ hnl I hI hIm
  -- the sizes of the two radii
  have hL : scaleLen lam 1 = ⌈1 / lam⌉₊ := by
    rw [scaleLen, Real.sqrt_one, mul_one, formLen]
  have hL1 : 1 / lam ≤ (scaleLen lam 1 : ℝ) := by
    rw [hL]
    exact Nat.le_ceil _
  have hL2 : (scaleLen lam 1 : ℝ) < 1 / lam + 1 := by
    rw [hL]
    exact Nat.ceil_lt_add_one (by positivity)
  have hR1 : (⌊14 / lam⌋₊ : ℝ) ≤ 14 * (1 / lam) := by
    rw [mul_one_div]
    exact Nat.floor_le (by positivity)
  have hR2 : 14 * (1 / lam) < ⌊14 / lam⌋₊ + 1 := by
    rw [mul_one_div]
    exact Nat.lt_floor_add_one _
  have hil : 20 ≤ 1 / lam := by
    rw [le_div_iff₀ hlam]
    linarith
  have hnR : 40 * (1 / lam) ≤ n := by
    rw [mul_one_div, div_le_iff₀ hlam, mul_comm]
    exact hn
  have h5L : 5 * scaleLen lam 1 ≤ ⌊14 / lam⌋₊ := by
    have : (5 * scaleLen lam 1 : ℝ) ≤ ⌊14 / lam⌋₊ := by linarith
    exact_mod_cast this
  have h2R : 2 * ⌊14 / lam⌋₊ + 2 ≤ n := by
    have : (2 * ⌊14 / lam⌋₊ + 2 : ℝ) ≤ n := by linarith
    exact_mod_cast this
  set ρ := ⌊14 / lam⌋₊ - 4 * scaleLen lam 1 with hρ
  have hρR : ρ + 4 * scaleLen lam 1 = ⌊14 / lam⌋₊ := by omega
  have hLρ : scaleLen lam 1 ≤ ρ := by omega
  have hρr : (ρ : ℝ) = ⌊14 / lam⌋₊ - 4 * scaleLen lam 1 := by
    have : (ρ : ℝ) + 4 * scaleLen lam 1 = ⌊14 / lam⌋₊ := by exact_mod_cast hρR
    linarith
  have hr1 : (unitRadius lam : ℝ) ≤ 1 / lam / 2 := by
    rw [unitRadius, div_div, mul_comm lam]
    exact Nat.floor_le (by positivity)
  have hr : unitRadius lam ≤ ρ := by
    have : (unitRadius lam : ℝ) ≤ ρ := by linarith
    exact_mod_cast this
  have hr2 : 2 * unitRadius lam < l := by
    have : (2 * unitRadius lam : ℝ) < n := by linarith
    have h3 : 2 * unitRadius lam < n := by exact_mod_cast this
    omega
  have hρL : (ρ : ℝ) / scaleLen lam 1 ≤ 10 := by
    have h0 : (0 : ℝ) < scaleLen lam 1 := lt_of_lt_of_le (by positivity) hL1
    rw [div_le_iff₀ h0]
    linarith
  -- the two events
  have hmeas : Measurable fun p : ℝ × (Site l → ℝ) => hostField n (torusPull 0 p.2) := by
    refine Measurable.of_eval fun z => ?_
    unfold hostField torusPull
    fun_prop
  set A : Set (ℝ × (Site l → ℝ)) :=
    (fun p => hostField n (torusPull 0 p.2)) ⁻¹' {U | MarkBad lam v T U} with hA
  set A' : Set (ℝ × (Site l → ℝ)) :=
    (fun p => hostField n (torusPull 0 p.2)) ⁻¹' {U | ¬FineGood lam v T U} with hA'
  have hAm : MeasurableSet A := (markBad_measurableSet lam v T n).preimage hmeas
  have hA'm : MeasurableSet A' := (fineGood_isClosed lam v T).measurableSet.compl.preimage hmeas
  have hJm : MeasurableSet (branchSet sg lam I) := (measurableSet_branchSet_iff hsg hlam I).2 hIm
  have key := h sg lam 1 hsg hlam (by linarith) le_rfl (by rw [Real.sqrt_one, mul_one]; linarith)
    (branchSet sg lam I) hJm l 0 ρ hLρ (by omega) (Real.exp (-(2 * T))) (Real.exp_pos _)
    (Real.exp_le_one_iff.2 (by linarith)) A A' hAm hA'm (by
      intro E _ V z hz
      have hD : tball (0 : Site l) (ρ + 4 * scaleLen lam 1) = midBall lam l := by
        rw [hρR, midBall]
      rw [hD] at hz ⊢
      have hz' : ENNReal.ofReal (Real.exp (-(2 * T))) ≤ volume {s : ℝ | |s| ≤ 1 ∧
          ¬FineGood lam v T (shiftMid (midBall lam n) s
            (hostField n (torusPull 0 (withMean (midBall lam l) z V))))} := hz
      refine hz'.trans (le_of_eq ?_)
      rw [← measure_preimage_add volume z
        {z' | |z' - z| ≤ 1 ∧ (E, withMean (midBall lam l) z' V) ∈ A'}]
      refine congrArg volume (Set.ext fun s => ?_)
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, hA', add_sub_cancel_left,
        mark_host_shift hnl (show 2 * ⌊14 / lam⌋₊ < n by omega)])
  -- the left side
  refine le_trans ?_ (key.trans ?_)
  · rw [mark_sign hsg]
    refine lintegral_mono fun V => ?_
    have hfield : (fun x => sg * torusPull 0 (fun y => sg * V y) x) = torusPull 0 V := by
      funext x
      have hs : sg * sg = 1 := by rcases hsg with rfl | rfl <;> norm_num
      simp only [torusPull]
      rw [← mul_assoc, hs, one_mul]
    rw [hfield]
    refine tsum_le_tsum fun e => iSup₂_mono fun ψ _ => ?_
    dsimp only
    unfold markMass
    split_ifs with hb
    · rw [Set.indicator_of_mem (show (e, V) ∈ A from hb)]
      exact mark_mass_le hr hr2 ψ
    · exact zero_le
  -- the right side
  have hp : ∀ E : ℝ, noiseLaw l {V | (E, V) ∈ A'} = noiseLaw n {U | ¬FineGood lam v T U} :=
    fun _ => mark_law_host hnl (fineGood_isClosed lam v T).measurableSet.compl
  have hE : ∀ E ∈ branchSet sg lam I,
      ENNReal.ofReal (1 + |(sg * E - shiftedEdge lam) / lam ^ 2|) ≤
        ENNReal.ofReal (2 * (1 + |v|)) := by
    rintro E ⟨u, hu, rfl⟩
    have hs : sg * sg = 1 := by rcases hsg with rfl | rfl <;> norm_num
    have h1 : (sg * branchEnergy sg lam u - shiftedEdge lam) / lam ^ 2 = -u := by
      rw [branchEnergy, ← mul_assoc, hs, one_mul]
      field_simp
      ring
    have h2 : |u| ≤ |v| + 1 := by
      have h3 := hI hu
      rw [abs_le]
      constructor <;> linarith [h3.1, h3.2, le_abs_self v, neg_abs_le v]
    rw [h1, abs_neg]
    exact ENNReal.ofReal_le_ofReal (by linarith [abs_nonneg v])
  rw [Real.sqrt_one, mul_one, mul_one]
  have h12 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  simp only [hp, h12]
  have hint : ∫⁻ E in branchSet sg lam I,
      ENNReal.ofReal (1 + |(sg * E - shiftedEdge lam) / lam ^ 2|) *
        noiseLaw n {U | ¬FineGood lam v T U} ^ (1 / 2 : ℝ) ≤
      ENNReal.ofReal (2 * (1 + |v|)) * noiseLaw n {U | ¬FineGood lam v T U} ^ (1 / 2 : ℝ) *
        (ENNReal.ofReal (lam ^ 2) * volume I) := by
    rw [← volume_branchSet hsg hlam, ← setLIntegral_const]
    exact setLIntegral_mono' hJm fun E hEJ => mul_le_mul_left (hE E hEJ) _
  refine (mul_le_mul_right hint _).trans ?_
  have hX : C * (lam ^ 2)⁻¹ * ((ρ : ℝ) / scaleLen lam 1) ^ 3 * (Real.exp (-(2 * T)))⁻¹ *
      (2 * (1 + |v|)) * lam ^ 2 ≤ 2000 * C * (1 + |v|) * Real.exp (2 * T) := by
    have e1 : (Real.exp (-(2 * T)))⁻¹ = Real.exp (2 * T) := by rw [Real.exp_neg, inv_inv]
    have e2 : C * (lam ^ 2)⁻¹ * ((ρ : ℝ) / scaleLen lam 1) ^ 3 * (Real.exp (-(2 * T)))⁻¹ *
        (2 * (1 + |v|)) * lam ^ 2 =
          2 * ((ρ : ℝ) / scaleLen lam 1) ^ 3 * (C * (1 + |v|) * Real.exp (2 * T)) := by
      rw [e1]
      field_simp
    have e3 : ((ρ : ℝ) / scaleLen lam 1) ^ 3 ≤ 1000 :=
      (pow_le_pow_left₀ (by positivity) hρL 3).trans_eq (by norm_num)
    have e4 : 0 ≤ C * (1 + |v|) * Real.exp (2 * T) := by positivity
    rw [e2]
    nlinarith [mul_le_mul_of_nonneg_right e3 e4]
  have hre : ∀ (a b c : ℝ) (P W : ℝ≥0∞), 0 ≤ a → 0 ≤ b →
      ENNReal.ofReal a * (ENNReal.ofReal b * P * (ENNReal.ofReal c * W)) =
        ENNReal.ofReal (a * b * c) * P * W := by
    intro a b c P W ha hb
    rw [ENNReal.ofReal_mul (mul_nonneg ha hb), ENNReal.ofReal_mul ha]
    ring
  rw [hre _ _ _ _ _ (by positivity) (by positivity)]
  exact mul_le_mul_left (mul_le_mul_left (ENNReal.ofReal_le_ofReal hX) _) _

/-- The marked mass on every space, §68.4 [ss:lower:4]. The bound passes to the plane for every
Borel subset of the open strip. -/
theorem mark_space : ∃ C : ℝ, 0 < C ∧ ∀ sg lam v T : ℝ, IsEdgeSign sg → 0 < lam →
    lam ≤ 1 / 20 → 0 ≤ T → ∀ (n : ℕ) [NeZero n], 40 ≤ lam * n → ∀ X : Space, X.SideGE n →
    ∀ I ⊆ Set.Ioo (v - 1) (v + 1), MeasurableSet I →
      X.markMean (invDisorder lam) (branchSet sg lam I)
          (fun ω ψ => markMass lam v T n (fun x => sg * ω x) ψ) ≤
        ENNReal.ofReal (C * (1 + |v|) * Real.exp (2 * T)) *
          noiseLaw n {U | ¬FineGood lam v T U} ^ (1 / 2 : ℝ) * volume I := by
  obtain ⟨C, hC, h⟩ := mark_torus
  refine ⟨C, hC, fun sg lam v T hsg hlam hlam' hT n _ hn X hX I hI hIm => ?_⟩
  cases X with
  | torus l hl =>
    have : NeZero l := ⟨hl.ne'⟩
    exact h sg lam v T hsg hlam hlam' hT n hn l (Nat.cast_le.1 (show (n : ℝ) ≤ l from hX)) I
      (hI.trans Set.Ioo_subset_Icc_self) hIm
  | plane =>
    have hn0 : 2 * unitRadius lam + 1 ≤ n := by
      have h6 : lam * unitRadius lam ≤ 1 / 2 := by
        calc lam * unitRadius lam ≤ lam * (1 / (2 * lam)) := by
              gcongr; exact Nat.floor_le (by positivity)
          _ = 1 / 2 := by field_simp
      have h7 : lam * (2 * unitRadius lam + 1) ≤ lam * n := by nlinarith
      exact_mod_cast le_of_mul_le_mul_left h7 hlam
    set A : ℝ≥0∞ := ENNReal.ofReal (C * (1 + |v|) * Real.exp (2 * T)) *
      noiseLaw n {U | ¬FineGood lam v T U} ^ (1 / 2 : ℝ) with hA
    have hA' : A ≠ ∞ := by
      have : IsProbabilityMeasure (noiseLaw n) := by unfold noiseLaw; infer_instance
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_ne_top _ _))
    have hG : IsOpen (branchSet sg lam (Set.Ioo (v - 1) (v + 1))) := by
      have : branchSet sg lam (Set.Ioo (v - 1) (v + 1)) =
          (fun E => invDisorder lam * (shiftedEdge lam - sg * E)) ⁻¹'
            Set.Ioo (v - 1) (v + 1) := by
        ext E; rw [mem_branchSet_iff hsg hlam]; rfl
      rw [this]
      exact isOpen_Ioo.preimage (by fun_prop)
    have hc : ∀ K : Set ℝ, ∫⁻ _ in branchSet sg lam K, A * ENNReal.ofReal (invDisorder lam) =
        A * volume K := by
      intro K
      rw [setLIntegral_const, volume_branchSet hsg hlam, mul_assoc, ← mul_assoc (ENNReal.ofReal _),
        ← ENNReal.ofReal_mul (by unfold invDisorder; positivity), invDisorder,
        inv_mul_cancel₀ (by positivity), ENNReal.ofReal_one, one_mul]
    have key := local_mark_le (M := invDisorder lam) (by unfold invDisorder; positivity) hG
      (markMass_local lam v T sg n hn0) (w := fun _ => A * ENNReal.ofReal (invDisorder lam))
      measurable_const (fun K hK _ => by
        rw [setLIntegral_const]
        exact ENNReal.mul_ne_top (ENNReal.mul_ne_top hA' ENNReal.ofReal_ne_top)
          hK.measure_lt_top.ne) n (fun l _ hl J hJ hJm => ?_)
      (J := branchSet sg lam I) (Set.image_mono hI)
      ((measurableSet_branchSet_iff hsg hlam _).2 hIm)
    · rw [hc] at key
      exact key
    · have e : branchSet sg lam (branchEnergy sg lam ⁻¹' J) = J := branchSet_preimage hsg hlam J
      have hsub : branchEnergy sg lam ⁻¹' J ⊆ Set.Icc (v - 1) (v + 1) := by
        intro x hx
        obtain ⟨y, hy, hxy⟩ := hJ hx
        have h2 : sg ≠ 0 := by rcases hsg with rfl | rfl <;> norm_num
        have h3 : y = x := by
          have h4 := mul_left_cancel₀ h2 hxy
          have h5 : lam ^ 2 * y = lam ^ 2 * x := by linarith
          exact mul_left_cancel₀ (by positivity) h5
        exact h3 ▸ Set.Ioo_subset_Icc_self hy
      have h1 := h sg lam v T hsg hlam hlam' hT n hn l hl _ hsub
        ((measurableSet_branchSet_iff hsg hlam _).1 (by rw [e]; exact hJm))
      rw [e] at h1
      refine h1.trans (le_of_eq ?_)
      rw [← hc, e]

end AndersonEdge
