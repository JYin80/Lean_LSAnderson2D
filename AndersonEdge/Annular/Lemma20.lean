module

public import AndersonEdge.Annular.Propagate

/-!
# A local estimate and a bound from an annulus

Lemma 20 [lem:annular] on one closed event, for all data at once; and the two consequences at the
end of §21.6 [sub:propagate-6] for oscillations on cells and for vector-valued functions.
-/

@[expose] public section

open MeasureTheory

noncomputable section

namespace AndersonEdge.Annular

/-- The two statements of Lemma 20 [lem:annular] for one gauge with the properties `NearFree`. The
closeness `ε` and the constant `C` depend on the local bounds `K` only. -/
theorem annGood_of_nearFree {K : ℝ} (hK : 1 ≤ K) : ∃ ε C : ℝ, 0 < ε ∧ ε ≤ 1 / 2 ∧ 0 < C ∧
    ∀ (N : ℕ) [NeZero N] (h u m₀ m : ℝ) (Y Z q : Site N → ℝ), NearFree K ε h m₀ m Y Z q →
    1 ≤ u → Real.log (1 / h) ≤ 7 * u → AnnGood C h u m₀ Y Z := by
  obtain ⟨C₁, hC₁, H₁⟩ := interior_gauge
  obtain ⟨C₂, hC₂, H₂⟩ := gauge_holder
  obtain ⟨ε₃, C₃, hε₃, hε₃', hC₃, H₃⟩ := source_le K
  obtain ⟨ε₄, C₄, hε₄, hε₄', hC₄, H₄⟩ := value_le K
  have hK4 : 0 < K ^ (1 / 4 : ℝ) := by positivity
  have hK3 : 0 < K ^ (3 / 2 : ℝ) := by positivity
  set A₁ := C₁ * K ^ (3 / 2 : ℝ)
  set A₂ := C₂ * K ^ (1 / 4 : ℝ)
  have hA₁ : 0 < A₁ := by positivity
  have hA₂ : 0 < A₂ := by positivity
  refine ⟨min ε₃ ε₄, K + A₁ + A₂ + 2 + C₃ + 8 * C₄, lt_min hε₃ hε₄, (min_le_left _ _).trans hε₃',
    by positivity, fun N _ h u m₀ m Y Z q hF hu hlog => ?_⟩
  set C := K + A₁ + A₂ + 2 + C₃ + 8 * C₄ with hC
  have hC0 : 0 < C := by positivity
  have hh := hF.h_pos
  have hside := hF.side
  have mono : ∀ ε', min ε₃ ε₄ ≤ ε' → NearFree K ε' h m₀ m Y Z q := fun ε' hε' =>
    { hF with
      sup := fun x => (hF.sup x).trans hε'
      close := fun τ hτ f g => (hF.close τ hτ f g).trans
        (mul_le_mul_of_nonneg_right hε' (by positivity)) }
  have hY1 : ∀ x, |Y x| ≤ 1 := fun x => (hF.sup x).trans
    ((min_le_left _ _).trans (hε₃'.trans (by norm_num)))
  have hring : ∀ (a : Site N) (r : ℝ) (v f : Site N → ℂ), 0 ≤ ringNorm h a r v f := fun a r v f =>
    by unfold ringNorm; positivity
  refine ⟨hY1, fun x y => ?_, fun a => (hF.grad a).trans (by rw [hC]; linarith),
    fun x s v f h1 h2 h3 => ?_, fun a z r b v f h1 h2 h3 h4 => ?_,
    fun a z r b v f h1 h2 h3 h4 => ?_⟩
  · have hs : 0 ≤ Real.sqrt (h * torusDist x y) := Real.sqrt_nonneg _
    rcases le_total (h * torusDist x y) 1 with h1 | h1
    · refine (H₂ N h K Y hh (hF.h_le.trans (by norm_num)) (by linarith) (by linarith) hF.grad x y
        h1).trans (mul_le_mul_of_nonneg_right ?_ hs)
      rw [hC]; linarith
    · have h2 : 1 ≤ Real.sqrt (h * torusDist x y) := Real.one_le_sqrt.mpr h1
      have h3 : |Y x - Y y| ≤ 2 := (abs_sub _ _).trans (by linarith [hY1 x, hY1 y])
      have h4 : 2 ≤ C := by rw [hC]; linarith
      nlinarith
  · have hg := H₁ N h s K m₀ Y Z q v f x hh h1 h2 hside hK hY1 hF.grad hF.pot hF.bond h3
    have hs : 0 < s := by linarith
    have hd : 0 ≤ dataNorm h s x v f := by unfold dataNorm; positivity
    have hle : A₁ ≤ C := by rw [hC]; linarith
    have hm := mul_le_mul_of_nonneg_right hle hd
    have hm0 : 0 ≤ A₁ * dataNorm h s x v f := by positivity
    exact ⟨fun y hy => (hg.sup y hy).trans hm,
      fun y y' hy hy' => (hg.holder y y' hy hy').trans
        (mul_le_mul_of_nonneg_right hm (Real.sqrt_nonneg _)),
      hg.grad.trans (pow_le_pow_left₀ hm0 hm 2), hg.grad'.trans (pow_le_pow_left₀ hm0 hm 2)⟩
  · refine (H₃ N h m₀ m Y Z q (mono _ (min_le_left _ _)) a z r b v f h1 h2 h3 h4).trans ?_
    have := hring a r v f
    gcongr
    rw [hC]; linarith
  · refine (H₄ N h m₀ m Y Z q (mono _ (min_le_right _ _)) a z r b v f h1 h2 h3 h4).trans ?_
    have := hring a r v f
    have h5 : C₄ * (1 + Real.log (1 / h)) ≤ C * u := by
      have : C₄ * (1 + Real.log (1 / h)) ≤ C₄ * (8 * u) :=
        mul_le_mul_of_nonneg_left (by linarith) hC₄.le
      have h6 : 8 * C₄ ≤ C := by rw [hC]; linarith
      nlinarith
    gcongr

/-- Lemma 20 [lem:annular] in the range `R (1 + log u) ≤ κ u`, with failure probability `e^{-cu}`.
One gauge serves every added potential `z` of second norm at most `δ`. -/
theorem annular_event : ∃ d₀ C κ δ c u₀ : ℝ, 0 < d₀ ∧ 0 < C ∧ 0 < κ ∧ 0 < δ ∧ 0 < c ∧
    ∀ (N : ℕ) [NeZero N] (M d h u γ : ℝ), 1 ≤ M → 0 ≤ d → d ≤ d₀ → u = edgeU M (4 - d) →
    h = Real.sqrt (u / M) → u₀ ≤ u → 8 ≤ h * N → 1 / 2 ≤ γ → γ ≤ 2 →
    h * N * (1 + Real.log u) ≤ κ * u → ∃ G : Set (Site N → ℝ), IsClosed G ∧
      noiseLaw N Gᶜ ≤ ENNReal.ofReal (Real.exp (-(c * u))) ∧ ∀ X ∈ G, ∃ Y : Site N → ℝ,
        (∀ x, |Y x| ≤ C * Real.sqrt (1 + Real.log u) / u) ∧
        ∀ z : Site N → ℝ, h ^ 2 * ∑ x, z x ^ 2 ≤ δ ^ 2 →
          AnnGood C h u (d / h ^ 2) Y (fun x => noiseZ h u γ X x + z x) := by
  obtain ⟨d₁, C₁, hd₁, hC₁, H₀⟩ := tilt_event
  obtain ⟨ε, C₂, hε, hε', hC₂, H₂⟩ := annGood_of_nearFree (K := C₁ + 1) (by linarith)
  obtain ⟨κ, δ, c, u₁, hκ, hδ, hc, H₁⟩ := H₀ ε hε
  obtain ⟨d₂, u₂, hd₂, hu₂, H₃⟩ := mean_range
  obtain ⟨C₄, hC₄, H₄⟩ := mean_main
  obtain ⟨d₅, u₅, hd₅, H₅⟩ := mesh_small (h₀ := 1 / 200) (by norm_num)
  have hlim : Filter.Tendsto (fun u : ℝ => C₁ * Real.sqrt (1 + Real.log u) / u)
      Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun u : ℝ => C₁ * ((1 + Real.log u) / u)) Filter.atTop (nhds 0) := by
      have h2 : Filter.Tendsto (fun u : ℝ => Real.log u / u) Filter.atTop (nhds 0) := by
        simpa using Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
      have h3 := ((tendsto_inv_atTop_zero (𝕜 := ℝ)).add h2).const_mul C₁
      rw [add_zero, mul_zero] at h3
      exact h3.congr fun u => by ring
    refine squeeze_zero' ?_ ?_ h1
    · filter_upwards [Filter.eventually_ge_atTop 1] with u hu; positivity
    · filter_upwards [Filter.eventually_ge_atTop 1] with u hu
      have h4 : Real.sqrt (1 + Real.log u) ≤ 1 + Real.log u := by
        have h5 : 1 ≤ 1 + Real.log u := by linarith [Real.log_nonneg hu]
        rw [Real.sqrt_le_left (by linarith)]
        nlinarith
      rw [mul_div_assoc]
      gcongr
  obtain ⟨u₆, hu₆⟩ := Filter.eventually_atTop.mp (hlim.eventually (ge_mem_nhds hε))
  refine ⟨min d₁ (min d₂ (min d₅ 1)), max C₁ C₂, κ, δ, c, max u₁ (max u₂ (max u₅ (max u₆ 1))),
    by positivity, by positivity, hκ, hδ, hc,
    fun N _ M d h u γ hM hd hd' hu hh huu hN hγ hγ' hR => ?_⟩
  simp only [le_min_iff] at hd'
  simp only [max_le_iff] at huu
  have hu1 : 1 ≤ u := huu.2.2.2.2
  obtain ⟨hA, hm, hm'⟩ := H₃ N M d h u γ hM hd hd'.2.1 hu hh huu.2.1 (by linarith) hγ hγ'
  have hmesh : h ≤ 1 / 200 := by
    have := H₅ M d hM hd hd'.2.2.1 (hu ▸ huu.2.2.1)
    rwa [← hu, ← hh] at this
  have hlog : Real.log (1 / h) ≤ 7 * u := by
    have := (H₄ N M d h u γ hM hd (by linarith [hd'.2.2.2]) hu hh hA).2.1
    rw [div_le_one (by positivity)] at this
    nlinarith [Real.pi_lt_d2]
  obtain ⟨G, hG, hP, hX⟩ := H₁ N M d h u γ hM hd hd'.1 hu hh huu.1 hA hR
  refine ⟨G, hG, hP, fun X hXG => ?_⟩
  obtain ⟨Y, hY, hloc, hz⟩ := hX X hXG
  refine ⟨Y, fun x => (hY x).trans ?_, fun z hzδ => ?_⟩
  · gcongr
    exact le_max_left _ _
  obtain ⟨hT, q, hq, hB⟩ := hz z hzδ
  have hF : NearFree (C₁ + 1) ε h (d / h ^ 2) (d / h ^ 2 + corrMean N h u γ) Y
      (fun x => noiseZ h u γ X x + z x) q :=
    { h_pos := hA.h_pos
      h_le := hmesh
      side := hN
      m_ge := hm
      m_le := hm'
      sup := fun x => (hY x).trans (hu₆ u huu.2.2.2.1)
      grad := fun a => (gradLoc_of_corrLoc hloc a).trans (by linarith)
      pot := fun a => (hq a).trans (by linarith)
      close := hT
      bond := hB }
  have hgood := H₂ N h u _ _ Y _ q hF hu1 hlog
  have hle : C₂ ≤ max C₁ C₂ := le_max_right _ _
  have hh0 := hA.h_pos
  exact
    { sup := hgood.sup
      holder := fun x y => (hgood.holder x y).trans (by gcongr)
      grad := fun a => (hgood.grad a).trans hle
      interior := fun x s v f h1 h2 h3 => by
        have hg := hgood.interior x s v f h1 h2 h3
        have hs : 0 < s := by linarith
        have hd : 0 ≤ dataNorm h s x v f := by unfold dataNorm; positivity
        exact ⟨fun y hy => (hg.sup y hy).trans (by gcongr),
          fun y y' hy hy' => (hg.holder y y' hy hy').trans (by gcongr),
          hg.grad.trans (by gcongr), hg.grad'.trans (by gcongr)⟩
      source := fun a z r b v f h1 h2 h3 h4 =>
        (hgood.source a z r b v f h1 h2 h3 h4).trans (by
          have : 0 ≤ ringNorm h a r v f := by unfold ringNorm; positivity
          gcongr)
      value := fun a z r b v f h1 h2 h3 h4 =>
        (hgood.value a z r b v f h1 h2 h3 h4).trans (by
          have : 0 ≤ ringNorm h a r v f := by unfold ringNorm; positivity
          gcongr) }

/-- Lemma 20 [lem:annular] in the range `R ≤ C_* u^{0.9}` of the paper: only the threshold `u₀`
depends on `C_*`. -/
theorem annular_range : ∃ d₀ C δ c : ℝ, 0 < d₀ ∧ 0 < C ∧ 0 < δ ∧ 0 < c ∧ ∀ Cs : ℝ, ∃ u₀ : ℝ,
    ∀ (N : ℕ) [NeZero N] (M d h u γ : ℝ), 1 ≤ M → 0 ≤ d → d ≤ d₀ → u = edgeU M (4 - d) →
    h = Real.sqrt (u / M) → u₀ ≤ u → 8 ≤ h * N → 1 / 2 ≤ γ → γ ≤ 2 →
    h * N ≤ Cs * u ^ (0.9 : ℝ) → ∃ G : Set (Site N → ℝ), IsClosed G ∧
      noiseLaw N Gᶜ ≤ ENNReal.ofReal (Real.exp (-(c * u))) ∧ ∀ X ∈ G, ∃ Y : Site N → ℝ,
        (∀ x, |Y x| ≤ C * Real.sqrt (1 + Real.log u) / u) ∧
        ∀ z : Site N → ℝ, h ^ 2 * ∑ x, z x ^ 2 ≤ δ ^ 2 →
          AnnGood C h u (d / h ^ 2) Y (fun x => noiseZ h u γ X x + z x) := by
  obtain ⟨d₀, C, κ, δ, c, u₀, hd₀, hC, hκ, hδ, hc, H⟩ := annular_event
  refine ⟨d₀, C, δ, c, hd₀, hC, hδ, hc, fun Cs => ?_⟩
  have h1 : (fun u : ℝ => 1 + Real.log u) =o[Filter.atTop] fun u => u ^ (0.1 : ℝ) := by
    refine Asymptotics.IsLittleO.add ?_ (isLittleO_log_rpow_atTop (by norm_num))
    exact Asymptotics.isLittleO_const_left.mpr (Or.inr
      (tendsto_norm_atTop_atTop.comp (tendsto_rpow_atTop (by norm_num))))
  have h2 := h1.tendsto_div_nhds_zero.const_mul Cs
  rw [mul_zero] at h2
  obtain ⟨U, hU⟩ := Filter.eventually_atTop.mp ((h2.eventually (gt_mem_nhds hκ)).and
    (Filter.eventually_ge_atTop 1))
  refine ⟨max u₀ U, fun N _ M d h u γ hM hd hd' hu hh huu hN hγ hγ' hR => ?_⟩
  obtain ⟨h3, h4⟩ := hU u ((le_max_right _ _).trans huu)
  refine H N M d h u γ hM hd hd' hu hh ((le_max_left _ _).trans huu) hN hγ hγ' ?_
  have hu0 : 0 < u := by linarith
  have hl : 0 ≤ 1 + Real.log u := by linarith [Real.log_nonneg h4]
  refine (mul_le_mul_of_nonneg_right hR hl).trans ?_
  have e : u = u ^ (0.9 : ℝ) * u ^ (0.1 : ℝ) := by
    rw [← Real.rpow_add hu0]; norm_num
  rw [← mul_div_assoc, div_lt_iff₀ (by positivity)] at h3
  have h5 : 0 < u ^ (0.9 : ℝ) := by positivity
  calc Cs * u ^ (0.9 : ℝ) * (1 + Real.log u) = u ^ (0.9 : ℝ) * (Cs * (1 + Real.log u)) := by ring
    _ ≤ u ^ (0.9 : ℝ) * (κ * u ^ (0.1 : ℝ)) := mul_le_mul_of_nonneg_left h3.le h5.le
    _ = κ * (u ^ (0.9 : ℝ) * u ^ (0.1 : ℝ)) := by ring
    _ = κ * u := by rw [← e]

/-- The cyclic distance through the centred representative of the difference. -/
private lemma lemma20_cyc {N : ℕ} [NeZero N] (s t : ZMod N) :
    cyclicDist s t = (t - s).valMinAbs.natAbs := by
  rw [← neg_sub s t, ZMod.natAbs_valMinAbs_neg, cyclicDist, ZMod.valMinAbs_natAbs_eq_min,
    ← neg_sub s t, ZMod.neg_val]
  split_ifs with h
  · simp [h]
  · rfl

/-- A site has distance zero from itself. -/
private lemma lemma20_dist_self {N : ℕ} [NeZero N] (x : Site N) : torusDist x x = 0 := by
  simp [torusDist, cyclicDist]

/-- The mass of a ball of radius `r` is at most `(2 r + h)²`, with mass `h²` per site as in §21.1
[sub:propagate-1]. -/
private lemma lemma20_ball {N : ℕ} [NeZero N] (z : Site N) {h r : ℝ} (hh : 0 < h) (hr : 0 ≤ r) :
    h ^ 2 * ((Finset.univ.filter fun y : Site N => h * torusDist z y ≤ r).card : ℝ) ≤
      (2 * r + h) ^ 2 := by
  obtain ⟨n, hn⟩ : ∃ n, n = ⌊r / h⌋₊ := ⟨_, rfl⟩
  have hnr : h * n ≤ r := by
    have h1 : (n : ℝ) ≤ r / h := hn ▸ Nat.floor_le (by positivity)
    rwa [le_div_iff₀' hh] at h1
  have hsub : (Finset.univ.filter fun y : Site N => h * torusDist z y ≤ r) ⊆
      (Finset.Icc (-(n : ℤ)) n ×ˢ Finset.Icc (-(n : ℤ)) n).image
        fun p => (z.1 + (p.1 : ZMod N), z.2 + (p.2 : ZMod N)) := by
    intro y hy
    have h1 : torusDist z y ≤ n := by
      rw [hn]
      exact Nat.le_floor ((le_div_iff₀' hh).mpr (Finset.mem_filter.mp hy).2)
    rw [torusDist, lemma20_cyc, lemma20_cyc] at h1
    refine Finset.mem_image.mpr ⟨((y.1 - z.1).valMinAbs, (y.2 - z.2).valMinAbs),
      Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr (by omega), Finset.mem_Icc.mpr (by omega)⟩, ?_⟩
    simp only [ZMod.coe_valMinAbs, add_sub_cancel]
  have h2 : (Finset.univ.filter fun y : Site N => h * torusDist z y ≤ r).card ≤
      (2 * n + 1) * (2 * n + 1) := by
    refine (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (le_of_eq ?_))
    have h3 : ((n : ℤ) + 1 - -(n : ℤ)).toNat = 2 * n + 1 := by omega
    rw [Finset.card_product, Int.card_Icc, h3]
  have h3 : ((Finset.univ.filter fun y : Site N => h * torusDist z y ≤ r).card : ℝ) ≤
      (2 * n + 1) * (2 * n + 1) := by exact_mod_cast h2
  calc _ ≤ h ^ 2 * ((2 * n + 1) * (2 * n + 1)) := mul_le_mul_of_nonneg_left h3 (sq_nonneg _)
    _ = (2 * (h * n) + h) ^ 2 := by ring
    _ ≤ _ := pow_le_pow_left₀ (by positivity) (by linarith) 2

/-- The oscillation on a cell off the source, end of §21.6 [sub:propagate-6]: exponent `1/2`. -/
theorem AnnGood.oscillation {N : ℕ} [NeZero N] {C h u m₀ A B : ℝ} {Y Z : Site N → ℝ}
    (hG : AnnGood C h u m₀ Y Z) (hC : 0 ≤ C) (hh : 0 < h) (hh' : h ≤ 1 / 200) {x y : Site N}
    {v f : Site N → ℂ} (hv : ∀ x', h * torusDist x x' ≤ 1 → annPen h 1 m₀ Z v x' = f x')
    (hA : ∀ x', h * torusDist x x' ≤ 1 → ‖v x'‖ ≤ A) (hB : Real.sqrt (ballSq h x 1 f) ≤ B)
    (hxy : h * torusDist x y ≤ 1 / 2) :
    ‖v x - v y‖ ≤ 8 * C * (A + B) * Real.sqrt (h * torusDist x y) := by
  have hg := (hG.interior x (1 / 2) v f (by linarith) (by norm_num)
    (fun y hy => hv y (by linarith))).holder x y (by rw [lemma20_dist_self]; norm_num) hxy
  have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA x (by rw [lemma20_dist_self]; norm_num))
  have hB0 : 0 ≤ B := (Real.sqrt_nonneg _).trans hB
  have h1 : Real.sqrt (ballSq h x 1 v) ≤ 9 / 4 * A := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    have h2 : ballSq h x 1 v ≤ h ^ 2 * (((Finset.univ.filter fun y : Site N =>
        h * torusDist x y ≤ 1).card : ℝ) * A ^ 2) := by
      unfold ballSq
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [← nsmul_eq_mul]
      exact Finset.sum_le_card_nsmul _ _ _ fun y hy =>
        pow_le_pow_left₀ (norm_nonneg _) (hA y (Finset.mem_filter.mp hy).2) 2
    have h3 := lemma20_ball x hh (zero_le_one)
    have h4 : (2 * 1 + h) ^ 2 ≤ (9 / 4) ^ 2 := by gcongr; linarith
    calc _ ≤ _ := h2
      _ = h ^ 2 * ((Finset.univ.filter fun y : Site N => h * torusDist x y ≤ 1).card : ℝ) *
          A ^ 2 := by ring
      _ ≤ (9 / 4) ^ 2 * A ^ 2 := by gcongr; exact h3.trans h4
      _ = _ := by ring
  have h5 : dataNorm h (1 / 2) x v f ≤ 9 / 2 * A + B / 2 := by
    unfold dataNorm
    rw [show (2 : ℝ) * (1 / 2) = 1 by norm_num]
    linarith
  have h6 : Real.sqrt (h * torusDist x y / (1 / 2)) ≤ 3 / 2 * Real.sqrt (h * torusDist x y) := by
    rw [show h * (torusDist x y : ℝ) / (1 / 2) = 2 * (h * torusDist x y) by ring,
      Real.sqrt_mul (by norm_num)]
    refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have h7 : 0 ≤ Real.sqrt (h * torusDist x y) := Real.sqrt_nonneg _
  calc _ ≤ _ := hg
    _ ≤ C * (9 / 2 * A + B / 2) * (3 / 2 * Real.sqrt (h * torusDist x y)) := by gcongr
    _ = C * (27 / 4 * A + 3 / 4 * B) * Real.sqrt (h * torusDist x y) := by ring
    _ ≤ C * (8 * (A + B)) * Real.sqrt (h * torusDist x y) := by gcongr; linarith
    _ = _ := by ring

end AndersonEdge.Annular
