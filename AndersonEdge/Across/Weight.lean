module

public import AndersonEdge.Across.Form
public import AndersonEdge.Cuts.Inputs
public import AndersonEdge.Cuts.Partition

/-!
# The event of the local weights

§68.2 [ss:lower:2]: with a large probability the form of `K` is at least `-e^{.01T}` on every patch
of scaled radius `20` of the host square. The union is over a net of centres.
-/

@[expose] public section

open MeasureTheory

noncomputable section

namespace AndersonEdge

/-- The triangle inequality for the cyclic distance. -/
private theorem weight_cyclic_triangle {l : ℕ} [NeZero l] (a b c : ZMod l) :
    cyclicDist a c ≤ cyclicDist a b + cyclicDist b c := by
  have h : ∀ x y : ZMod l, cyclicDist x y = (x - y).valMinAbs.natAbs := by
    intro x y
    rw [cyclicDist, ZMod.valMinAbs_natAbs_eq_min, ← neg_sub x y, ZMod.neg_val]
    split_ifs with h0
    · simp [h0]
    · rfl
  rw [h, h, h]
  have h1 := ZMod.natAbs_valMinAbs_add_le (a - b) (b - c)
  rw [sub_add_sub_cancel] at h1
  exact h1.trans (Int.natAbs_add_le _ _)

/-- The triangle inequality for the max distance of the torus. -/
private theorem weight_torus_triangle {l : ℕ} [NeZero l] (x y z : Site l) :
    torusDist x z ≤ torusDist x y + torusDist y z :=
  max_le ((weight_cyclic_triangle x.1 y.1 z.1).trans
      (add_le_add (le_max_left _ _) (le_max_left _ _)))
    ((weight_cyclic_triangle x.2 y.2 z.2).trans
      (add_le_add (le_max_right _ _) (le_max_right _ _)))

/-- A coordinate is within `L` of the multiple of `L` below its representative. -/
private theorem weight_cyclic_node {l : ℕ} [NeZero l] {L : ℕ} (hL : 1 ≤ L) (a : ZMod l) :
    cyclicDist a ((a.val / L * L : ℕ) : ZMod l) ≤ L := by
  have e : a - ((a.val / L * L : ℕ) : ZMod l) = ((a.val % L : ℕ) : ZMod l) := by
    rw [sub_eq_iff_eq_add, ← Nat.cast_add, Nat.mod_add_div', ZMod.natCast_zmod_val]
  refine (min_le_left _ _).trans ?_
  rw [e, ZMod.val_natCast]
  exact (Nat.mod_le _ _).trans (Nat.mod_lt _ hL).le

/-- A net of centres with spacing `L` in the torus: every ball of radius `ρ` lies in the ball of
radius `ρ + L` about a centre of the net, and there are at most `(2l/L + 2)²` centres. -/
theorem exists_net {l : ℕ} [NeZero l] {L : ℕ} (hL : 1 ≤ L) : ∃ S : Finset (Site l),
    (S.card : ℝ) ≤ (2 * l / L + 2) ^ 2 ∧
      ∀ (z : Site l) (ρ : ℕ), ∃ c ∈ S, tball z ρ ⊆ tball c (ρ + L) := by
  set n := l / L + 1 with hn
  set node : ℕ × ℕ → Site l := fun p => (((p.1 * L : ℕ) : ZMod l), ((p.2 * L : ℕ) : ZMod l))
    with hnode
  refine ⟨(Finset.range n ×ˢ Finset.range n).image node, ?_, fun z ρ => ?_⟩
  · have h1 : ((Finset.range n ×ˢ Finset.range n).image node).card ≤ n * n :=
      Finset.card_image_le.trans (by rw [Finset.card_product, Finset.card_range])
    have h2 : (n : ℝ) ≤ l / L + 1 := by
      rw [hn, Nat.cast_add, Nat.cast_one]
      exact add_le_add Nat.cast_div_le le_rfl
    have h3 : (0 : ℝ) ≤ l / L := by positivity
    have h4 : (2 * l / L + 2 : ℝ) = 2 * (l / L) + 2 := by ring
    calc (((Finset.range n ×ˢ Finset.range n).image node).card : ℝ) ≤ (n : ℝ) * n := by
          exact_mod_cast h1
      _ ≤ (2 * l / L + 2) ^ 2 := by
          rw [h4, sq]
          exact mul_le_mul (by linarith) (by linarith) (Nat.cast_nonneg _) (by linarith)
  · have hq : ∀ a : ZMod l, a.val / L < n := fun a =>
      Nat.lt_succ_of_le (Nat.div_le_div_right (ZMod.val_lt a).le)
    refine ⟨node (z.1.val / L, z.2.val / L), Finset.mem_image_of_mem _
      (Finset.mem_product.2 ⟨Finset.mem_range.2 (hq _), Finset.mem_range.2 (hq _)⟩), fun y hy => ?_⟩
    have hz : torusDist z (node (z.1.val / L, z.2.val / L)) ≤ L :=
      max_le (weight_cyclic_node hL z.1) (weight_cyclic_node hL z.2)
    have hyz : torusDist y z ≤ ρ := (Finset.mem_filter.1 hy).2
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _,
      (weight_torus_triangle y z _).trans (add_le_add hyz hz)⟩

/-- The probability that the form of `K` is below `-W` on one ball, from the fixed moments of the
weight of §10 [two-cuts], §68.2 [ss:lower:2]. -/
theorem form_ball_prob (k : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ lam v W : ℝ, 0 < lam → lam ≤ 1 / 4 → 0 < W →
    ∀ (l : ℕ) [NeZero l], 2 * scaleLen lam 1 ≤ l → ∀ (c : Site l) (ρ : ℕ), scaleLen lam 1 ≤ ρ →
      lam * ρ ≤ 25 → noiseLaw l {V | ¬FormGE (scaledK 1 lam v V) W (tball c ρ)} ≤
        ENNReal.ofReal (C * ((1 + |v|) / W) ^ k) := by
  obtain ⟨M, hM⟩ := dirWeight_moment
  have hM1 : 0 < max 1 (M k) := lt_of_lt_of_le one_pos (le_max_left _ _)
  refine ⟨max 1 (M k) * 625 ^ k, mul_pos hM1 (by positivity), ?_⟩
  intro lam v W hlam hlam4 hW l _ hl c ρ hρ h25
  have hs : lam * √1 = lam := by rw [Real.sqrt_one, mul_one]
  have hL : 1 / lam ≤ (scaleLen lam 1 : ℝ) := by
    unfold scaleLen formLen
    rw [hs]
    exact Nat.le_ceil _
  have hL0 : (0 : ℝ) < scaleLen lam 1 := lt_of_lt_of_le (by positivity) hL
  have hS : IsScale lam 1 (invDisorder lam) := by
    refine ⟨hlam, by linarith, le_rfl, by rw [hs]; linarith, ?_, ?_⟩
    · rw [hs, invDisorder, inv_mul_cancel₀ (by positivity)]
    · have e : invDisorder lam = (1 / lam) ^ 2 := by rw [invDisorder, one_div, inv_pow]
      rw [e]
      exact pow_le_pow_left₀ (by positivity) hL 2
  have hE : shiftedEdge lam ≤
      (shiftedEdge lam - lam ^ 2 * v) + ((1 + |v|) - 1) * (lam * √1) ^ 2 := by
    rw [hs]
    have h1 := mul_le_mul_of_nonneg_left (le_abs_self v) (sq_nonneg lam)
    linarith
  have hmom := hM 1 lam 1 (invDisorder lam) (shiftedEdge lam - lam ^ 2 * v) (1 + |v|) (Or.inl rfl)
    hS (by linarith [abs_nonneg v]) hE l hl c ρ hρ (tball c ρ) (Finset.Subset.refl _) k
  set F := {V : Site l → ℝ | ¬FormGE (scaledK 1 lam v V) W (tball c ρ)} with hF
  have hFm : MeasurableSet F :=
    (formGE_isClosed 1 lam (invDisorder lam) (shiftedEdge lam - lam ^ 2 * v) W
      (tball c ρ)).measurableSet.compl
  have hbig : ∀ V ∈ F, W ^ k ≤ boxWeight 1 lam (invDisorder lam)
      (shiftedEdge lam - lam ^ 2 * v) (tball c ρ) V ^ k := by
    intro V hV
    refine pow_le_pow_left₀ hW.le ?_ k
    by_contra h
    exact hV ((formGE_boxWeight _ _ _ _ _ _).mono (not_le.1 h).le (Finset.Subset.refl _))
  have hmarkov : ENNReal.ofReal (W ^ k) * noiseLaw l F ≤
      ∫⁻ V, ENNReal.ofReal (boxWeight 1 lam (invDisorder lam)
        (shiftedEdge lam - lam ^ 2 * v) (tball c ρ) V ^ k) ∂noiseLaw l := by
    rw [← lintegral_indicator_const hFm]
    refine lintegral_mono fun V => ?_
    by_cases hV : V ∈ F
    · rw [Set.indicator_of_mem hV]
      exact ENNReal.ofReal_le_ofReal (hbig V hV)
    · rw [Set.indicator_of_notMem hV]
      exact zero_le
  have hratio : (ρ : ℝ) / scaleLen lam 1 ≤ 25 := by
    rw [div_le_iff₀ hL0]
    have h1 : 1 ≤ lam * scaleLen lam 1 := by
      rw [div_le_iff₀ hlam] at hL
      linarith
    calc (ρ : ℝ) ≤ ρ * (lam * scaleLen lam 1) := le_mul_of_one_le_right (Nat.cast_nonneg _) h1
      _ = lam * ρ * scaleLen lam 1 := by ring
      _ ≤ 25 * scaleLen lam 1 := mul_le_mul_of_nonneg_right h25 hL0.le
  have hbound : M k * (((ρ : ℝ) / scaleLen lam 1) ^ 2 * (1 + |v|)) ^ k ≤
      max 1 (M k) * 625 ^ k * (1 + |v|) ^ k := by
    have hr0 : (0 : ℝ) ≤ ρ / scaleLen lam 1 := by positivity
    have h1 : ((ρ : ℝ) / scaleLen lam 1) ^ 2 ≤ 625 :=
      (pow_le_pow_left₀ hr0 hratio 2).trans_eq (by norm_num)
    rw [mul_assoc, ← mul_pow (625 : ℝ)]
    exact mul_le_mul (le_max_right _ _) (pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_right h1 (by positivity)) k) (by positivity) hM1.le
  have hW0 : ENNReal.ofReal (W ^ k) ≠ 0 := (ENNReal.ofReal_pos.2 (pow_pos hW k)).ne'
  refine (ENNReal.mul_le_mul_iff_right hW0 ENNReal.ofReal_ne_top).1 ?_
  refine hmarkov.trans (hmom.trans ?_)
  rw [← ENNReal.ofReal_mul (pow_pos hW k).le]
  refine ENNReal.ofReal_le_ofReal (hbound.trans_eq ?_)
  rw [div_pow]
  field_simp

/-- **The event of the weights, §68.2 [ss:lower:2]**: in a host of scaled side at most `e^{6T}`,
`T = c v`, the form is at least `-e^{.01T}` on every ball of scaled radius `20`, with failure at
most `e^{-AT}`. The threshold in `v` does not depend on the disorder. -/
theorem local_form_event {c A : ℝ} (hc : 0 < c) (hA : 0 < A) : ∃ v₀ : ℝ, ∀ lam v : ℝ, 0 < lam →
    lam ≤ 1 / 20 → v₀ ≤ v → ∀ (l : ℕ) [NeZero l], Real.exp (4 * (c * v)) ≤ lam * l →
      lam * l ≤ Real.exp (6 * (c * v)) →
        noiseLaw l {V | ¬∀ z, FormGE (scaledK 1 lam v V) (Real.exp (0.01 * (c * v)))
          (tball z ⌊20 / lam⌋₊)} ≤ ENNReal.ofReal (Real.exp (-(A * (c * v)))) := by
  obtain ⟨k, hk⟩ := exists_nat_ge (100 * (A + 13))
  obtain ⟨C, hC, hball⟩ := form_ball_prob k
  have hlim : Filter.Tendsto (fun v : ℝ =>
      16 * C * Real.exp c * ((1 + v) ^ (k : ℝ) * Real.exp (-c * (1 + v))))
      Filter.atTop (nhds 0) := by
    have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero k c hc).comp
      (Filter.tendsto_atTop_add_const_left Filter.atTop (1 : ℝ) Filter.tendsto_id)
    have h' := h.const_mul (16 * C * Real.exp c)
    rw [mul_zero] at h'
    exact h'
  obtain ⟨v₁, hv₁⟩ := Filter.eventually_atTop.1 (hlim.eventually (eventually_le_nhds one_pos))
  refine ⟨max v₁ (max 1 (1 / c)), fun lam v hlam hlam20 hv l _ hlo hhi => ?_⟩
  have hv2 : 1 ≤ v := ((le_max_left _ _).trans (le_max_right _ _)).trans hv
  have hv3 : 1 / c ≤ v := ((le_max_right _ _).trans (le_max_right _ _)).trans hv
  have habs : |v| = v := abs_of_nonneg (by linarith)
  have hsmall : 16 * C * (1 + v) ^ k ≤ Real.exp (c * v) := by
    have h := hv₁ v ((le_max_left _ _).trans hv)
    have e : Real.exp c * Real.exp (-c * (1 + v)) = (Real.exp (c * v))⁻¹ := by
      rw [← Real.exp_add, ← Real.exp_neg]
      ring_nf
    have e' : 16 * C * Real.exp c * ((1 + v) ^ (k : ℝ) * Real.exp (-c * (1 + v))) =
        16 * C * (1 + v) ^ k * (Real.exp (c * v))⁻¹ := by
      rw [Real.rpow_natCast, ← e]
      ring
    rw [e', mul_inv_le_iff₀ (Real.exp_pos _), one_mul] at h
    exact h
  set T := c * v with hT
  have hT1 : 1 ≤ T := by
    rw [div_le_iff₀ hc] at hv3
    linarith
  set L := scaleLen lam 1 with hLdef
  have hLc : L = ⌈1 / lam⌉₊ := by
    rw [hLdef]
    unfold scaleLen formLen
    rw [Real.sqrt_one, mul_one]
  have hL : 1 / lam ≤ (L : ℝ) := by rw [hLc]; exact Nat.le_ceil _
  have hL' : (L : ℝ) < 1 / lam + 1 := by
    rw [hLc]
    exact Nat.ceil_lt_add_one (by positivity)
  have hL0 : (0 : ℝ) < L := lt_of_lt_of_le (by positivity) hL
  have hL1 : 1 ≤ L := by exact_mod_cast hL0
  have hlamL : 1 ≤ lam * L := by
    rw [div_le_iff₀ hlam] at hL
    linarith
  have hlamL' : lam * L ≤ 1 + lam := by
    have h := mul_le_mul_of_nonneg_left hL'.le hlam.le
    rwa [mul_add, mul_one_div_cancel hlam.ne', mul_one] at h
  set R := ⌊20 / lam⌋₊ with hRdef
  have hR : lam * R ≤ 20 := by
    have h := mul_le_mul_of_nonneg_left
      (Nat.floor_le (show (0 : ℝ) ≤ 20 / lam by positivity)) hlam.le
    rwa [mul_div_cancel₀ _ hlam.ne'] at h
  have h25 : lam * ((R + L : ℕ) : ℝ) ≤ 25 := by
    rw [Nat.cast_add, mul_add]
    linarith
  have h2L : 2 * L ≤ l := by
    have h1 := Real.add_one_le_exp (4 * T)
    have h2 : lam * (2 * L) ≤ lam * l := by linarith
    exact_mod_cast le_of_mul_le_mul_left h2 hlam
  obtain ⟨S, hScard, hSnet⟩ := exists_net (l := l) hL1
  set W := Real.exp (0.01 * T) with hWdef
  have hsub : {V : Site l → ℝ | ¬∀ z, FormGE (scaledK 1 lam v V) W (tball z R)} ⊆
      ⋃ z ∈ S, {V : Site l → ℝ | ¬FormGE (scaledK 1 lam v V) W (tball z (R + L))} := by
    intro V hV
    by_contra h
    refine hV fun z => ?_
    obtain ⟨z', hz', hzz⟩ := hSnet z R
    have h1 : FormGE (scaledK 1 lam v V) W (tball z' (R + L)) := by
      by_contra h2
      exact h (Set.mem_biUnion hz' h2)
    exact h1.mono le_rfl hzz
  have hone : ∀ z ∈ S, noiseLaw l {V | ¬FormGE (scaledK 1 lam v V) W (tball z (R + L))} ≤
      ENNReal.ofReal (C * ((1 + |v|) / W) ^ k) := fun z _ =>
    hball lam v W hlam (by linarith) (Real.exp_pos _) l h2L z (R + L) (Nat.le_add_left _ _) h25
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans
    ((Finset.sum_le_card_nsmul _ _ _ hone).trans ?_))
  rw [nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hcount : (S.card : ℝ) ≤ 16 * Real.exp (12 * T) := by
    have h1 : (l : ℝ) / L ≤ Real.exp (6 * T) := by
      refine le_trans ?_ hhi
      rw [div_le_iff₀ hL0]
      calc (l : ℝ) ≤ l * (lam * L) := le_mul_of_one_le_right (Nat.cast_nonneg _) hlamL
        _ = lam * l * L := by ring
    have h2 : 1 ≤ Real.exp (6 * T) := Real.one_le_exp (by linarith)
    have h3 : (2 * l / L + 2 : ℝ) ≤ 4 * Real.exp (6 * T) := by
      rw [mul_div_assoc]
      linarith
    have h4 : (4 * Real.exp (6 * T)) ^ 2 = 16 * Real.exp (12 * T) := by
      rw [mul_pow, ← Real.exp_natCast_mul]
      ring_nf
    exact hScard.trans ((pow_le_pow_left₀ (by positivity) h3 2).trans_eq h4)
  have hpow : Real.exp ((A + 13) * T) ≤ W ^ k := by
    rw [hWdef, ← Real.exp_natCast_mul]
    refine Real.exp_le_exp.2 ?_
    have h1 := mul_le_mul_of_nonneg_right hk (show 0 ≤ 0.01 * T by linarith)
    calc (A + 13) * T = 100 * (A + 13) * (0.01 * T) := by ring
      _ ≤ k * (0.01 * T) := h1
  have hfrac : ((1 + |v|) / W) ^ k ≤ (1 + v) ^ k / Real.exp ((A + 13) * T) := by
    rw [habs, div_pow]
    exact div_le_div_of_nonneg_left (pow_nonneg (by linarith) _) (Real.exp_pos _) hpow
  have h0 : 0 ≤ ((1 + |v|) / W) ^ k := by
    have : 0 < W := Real.exp_pos _
    positivity
  calc (S.card : ℝ) * (C * ((1 + |v|) / W) ^ k)
      ≤ 16 * Real.exp (12 * T) * (C * ((1 + v) ^ k / Real.exp ((A + 13) * T))) :=
        mul_le_mul hcount (mul_le_mul_of_nonneg_left hfrac hC.le) (mul_nonneg hC.le h0)
          (by positivity)
    _ = 16 * C * (1 + v) ^ k * (Real.exp (12 * T) / Real.exp ((A + 13) * T)) := by ring
    _ ≤ Real.exp T * (Real.exp (12 * T) / Real.exp ((A + 13) * T)) :=
        mul_le_mul_of_nonneg_right hsmall (by positivity)
    _ = Real.exp (-(A * T)) := by
        rw [← Real.exp_sub, ← Real.exp_add]
        ring_nf

end AndersonEdge
