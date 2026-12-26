module

public import AndersonEdge.Gs.Sharp
public import AndersonEdge.Gs.LocalCompact
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.Normed.Module.WeakDual
public import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-!
# Compactness and existence of optimizers

Lemma 14 [pt:compact] at mesh zero, without rearrangement and without a compact embedding beyond
`local_compact`.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal NNReal InnerProductSpace

noncomputable section

namespace AndersonEdge

/-- A bounded sequence in a separable Hilbert space has a weakly convergent subsequence. -/
theorem exists_weak_subseq {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [CompleteSpace E] [TopologicalSpace.SeparableSpace E] {x : ℕ → E} {C : ℝ} (h : ∀ n, ‖x n‖ ≤ C) :
    ∃ (y : E) (k : ℕ → ℕ), StrictMono k ∧ ∀ z,
      Tendsto (fun n => ⟪x (k n), z⟫_𝕜) atTop (𝓝 ⟪y, z⟫_𝕜) := by
  obtain ⟨a, -, k, hk, ha⟩ := WeakDual.isSeqCompact_closedBall 𝕜 E 0 C
    (x := fun n => StrongDual.toWeakDual (InnerProductSpace.toDual 𝕜 E (x n)))
    (fun n => by simpa using h n)
  refine ⟨(InnerProductSpace.toDual 𝕜 E).symm (WeakDual.toStrongDual a), k, hk, fun z => ?_⟩
  have := ((WeakDual.eval_continuous z).tendsto a).comp ha
  simpa [Function.comp_def, InnerProductSpace.toDual_symm_apply] using this

/-- The pointwise error of the splitting of the fourth power. -/
theorem quartic_split (a b : ℂ) :
    |‖a + b‖ ^ 4 - ‖a‖ ^ 4 - ‖b‖ ^ 4| ≤ 7 * (‖a‖ ^ 3 * ‖b‖ + ‖a‖ * ‖b‖ ^ 3) := by
  have h1 := norm_add_le a b
  have h2 := abs_norm_sub_norm_le a (-b)
  rw [norm_neg, sub_neg_eq_add] at h2
  have a0 := norm_nonneg a
  have b0 := norm_nonneg b
  have c0 := norm_nonneg (a + b)
  have ab := mul_nonneg a0 b0
  have k : 2 * (‖a‖ * ‖b‖) * (‖a‖ * ‖b‖) ≤ ‖a‖ ^ 3 * ‖b‖ + ‖a‖ * ‖b‖ ^ 3 := by
    nlinarith [mul_nonneg ab (sq_nonneg (‖a‖ - ‖b‖))]
  rw [abs_le]
  constructor
  · have h3 : (‖a‖ - ‖b‖) ^ 2 ≤ ‖a + b‖ ^ 2 :=
      sq_le_sq' (by linarith [(abs_le.1 h2).1]) (abs_le.1 h2).2
    have h4 : ((‖a‖ - ‖b‖) ^ 2) ^ 2 ≤ (‖a + b‖ ^ 2) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) h3 2
    nlinarith
  · have h4 : ‖a + b‖ ^ 4 ≤ (‖a‖ + ‖b‖) ^ 4 := pow_le_pow_left₀ c0 h1 4
    nlinarith

/-- The sharp inequality excludes a splitting of the mass. -/
theorem no_split {m G κ : ℝ} (hκ : 0 < κ) (hm : 0 < m) (hm1 : m ≤ 1) (hG : 0 ≤ G) (hG1 : G ≤ 1)
    (h : κ ≤ κ * (m * G) + κ * ((1 - m) * (1 - G))) : m = 1 ∧ G = 1 := by
  have a : m * (1 - G) + G * (1 - m) ≤ 0 := by
    have : κ * (m * (1 - G) + G * (1 - m)) ≤ 0 := by linarith
    exact nonpos_of_mul_nonpos_right this hκ
  have b := mul_nonneg hm.le (sub_nonneg.2 hG1)
  have c := mul_nonneg hG (sub_nonneg.2 hm1)
  have d : G = 1 := by
    have : m * (1 - G) = 0 := by linarith
    linarith [(mul_eq_zero.1 this).resolve_left hm.ne']
  subst d
  exact ⟨by linarith, rfl⟩

/-! ### The tiling by unit squares

It serves the bound of the fourth power by unit squares in the proof of Lemma 14 [pt:compact]. -/

/-- Lebesgue measure on the plane is a Haar measure, as used for the translations in Lemma 14
[pt:compact]. -/
private lemma compact_isAddHaarMeasure : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure :=
  Measure.prod.instIsAddHaarMeasure _ _

attribute [local instance] compact_isAddHaarMeasure

/-- The unit square with integer lower left corner `p`, a tile in the proof of Lemma 14
[pt:compact]. -/
def compact_tile (p : ℤ × ℤ) : Set (ℝ × ℝ) := unitSq ((p.1 : ℝ), (p.2 : ℝ))

/-- A point is in a tile exactly when the integer parts of its coordinates are the corner. -/
private lemma compact_mem_tile {p : ℤ × ℤ} {x : ℝ × ℝ} :
    x ∈ compact_tile p ↔ ⌊x.1⌋ = p.1 ∧ ⌊x.2⌋ = p.2 := by
  simp only [compact_tile, unitSq, Set.mem_prod, Set.mem_Ico, Int.floor_eq_iff]

/-- The tiles are measurable. -/
private lemma compact_tile_meas (p : ℤ × ℤ) : MeasurableSet (compact_tile p) :=
  measurableSet_Ico.prod measurableSet_Ico

/-- The tiles are pairwise disjoint. -/
private lemma compact_tile_disj : Pairwise (Function.onFun Disjoint compact_tile) := by
  intro p q hpq
  refine Set.disjoint_left.2 fun x hx hy => hpq ?_
  rw [compact_mem_tile] at hx hy
  exact Prod.ext (hx.1.symm.trans hy.1) (hx.2.symm.trans hy.2)

/-- The tiles cover the plane. -/
private lemma compact_tile_cover : ⋃ p, compact_tile p = Set.univ :=
  Set.eq_univ_of_forall fun x => Set.mem_iUnion.2 ⟨(⌊x.1⌋, ⌊x.2⌋), compact_mem_tile.2 ⟨rfl, rfl⟩⟩

/-- The integral over the plane is the sum of the integrals over the tiles. -/
private lemma compact_hasSum {g : ℝ × ℝ → ℝ} (hg : Integrable g) :
    HasSum (fun p => ∫ x in compact_tile p, g x) (∫ x, g x) := by
  have h := hasSum_integral_iUnion compact_tile_meas compact_tile_disj
    (f := g) (μ := volume) hg.integrableOn
  rwa [compact_tile_cover, setIntegral_univ] at h

/-- A tile is contained in a ball around the origin. -/
private lemma compact_tile_subset (p : ℤ × ℤ) :
    ∃ R, compact_tile p ⊆ Metric.closedBall 0 R := by
  have hb : Bornology.IsBounded (compact_tile p) :=
    (Metric.isBounded_Ico _ _).prod (Metric.isBounded_Ico _ _)
  exact hb.subset_closedBall 0

/-! ### Integrability -/

/-- The square of an `L²` function is integrable, for the integrals in (5.3) [pt:action]. -/
private lemma compact_int_sq {f : ℝ × ℝ → ℂ} (h : MemLp f 2) :
    Integrable fun x => ‖f x‖ ^ 2 :=
  MemLp.integrable_norm_pow (p := 2) (by exact_mod_cast h) two_ne_zero

/-- The fourth power of an `L⁴` function is integrable, for the integrals in (5.3) [pt:action]. -/
private lemma compact_int_four {f : ℝ × ℝ → ℂ} (h : MemLp f 4) :
    Integrable fun x => ‖f x‖ ^ 4 :=
  MemLp.integrable_norm_pow (p := 4) (by exact_mod_cast h) four_ne_zero

/-- The kinetic energy is the sum of the masses of the two entries of the gradient. -/
private lemma compact_cKin_eq {f₁ f₂ : ℝ × ℝ → ℂ} (h₁ : MemLp f₁ 2) (h₂ : MemLp f₂ 2) :
    cKin f₁ f₂ = cMass f₁ + cMass f₂ :=
  integral_add (compact_int_sq h₁) (compact_int_sq h₂)

/-- The mass is nonnegative. -/
private lemma compact_cMass_nonneg (f : ℝ × ℝ → ℂ) : 0 ≤ cMass f :=
  integral_nonneg fun _ => by positivity

/-- The kinetic energy is nonnegative. -/
private lemma compact_cKin_nonneg (f₁ f₂ : ℝ × ℝ → ℂ) : 0 ≤ cKin f₁ f₂ :=
  integral_nonneg fun _ => by positivity

/-- Mass and energy on a set are at most the total mass and energy. -/
private lemma compact_local_le {f f₁ f₂ : ℝ × ℝ → ℂ} (h : MemH f f₁ f₂) (s : Set (ℝ × ℝ)) :
    (∫ x in s, ‖f x‖ ^ 2) + ∫ x in s, (‖f₁ x‖ ^ 2 + ‖f₂ x‖ ^ 2) ≤ cMass f + cKin f₁ f₂ :=
  add_le_add
    (setIntegral_le_integral (compact_int_sq h.1) (Eventually.of_forall fun _ => by positivity))
    (setIntegral_le_integral ((compact_int_sq h.2.1).add (compact_int_sq h.2.2.1))
      (Eventually.of_forall fun _ => by positivity))

/-! ### No vanishing -/

/-- If every tile carries mass at most `c`, the quartic integral is at most `4c(m + G)`: the bound
by unit squares in the proof of Lemma 14 [pt:compact]. -/
private lemma compact_no_vanish {f f₁ f₂ : ℝ × ℝ → ℂ} (h : MemH f f₁ f₂) {c : ℝ}
    (hc : ∀ p, ∫ x in compact_tile p, ‖f x‖ ^ 2 ≤ c) :
    cQuart f ≤ 4 * c * (cMass f + cKin f₁ f₂) := by
  have h1 := compact_hasSum (compact_int_four (gn_memH h).1)
  have h2 := ((compact_hasSum (compact_int_sq h.1)).add
    (compact_hasSum ((compact_int_sq h.2.1).add (compact_int_sq h.2.2.1)))).mul_left (4 * c)
  refine hasSum_le (fun p => (quartic_local h _).trans ?_) h1 h2
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hc p) (by norm_num)) ?_
  exact add_nonneg (integral_nonneg fun _ => by positivity) (integral_nonneg fun _ => by positivity)

/-! ### Splitting of the fourth power -/

/-- Young's inequality for the error of the fourth power. -/
private lemma compact_young {s t δ : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    s ^ 3 * t + s * t ^ 3 ≤ 2 * δ * t ^ 4 + 2 * (δ ^ 3)⁻¹ * s ^ 4 := by
  rcases le_or_gt s (δ * t) with h | h
  · have h1 : s ≤ t := h.trans (mul_le_of_le_one_left ht hδ1)
    have h2 : s ^ 3 * t ≤ δ * t ^ 4 := by
      have : s ^ 3 ≤ δ * t * t ^ 2 := by
        calc s ^ 3 = s * s ^ 2 := by ring
          _ ≤ δ * t * t ^ 2 := mul_le_mul h (pow_le_pow_left₀ hs h1 2) (by positivity)
            (by positivity)
      calc s ^ 3 * t ≤ δ * t * t ^ 2 * t := mul_le_mul_of_nonneg_right this ht
        _ = δ * t ^ 4 := by ring
    have h3 : s * t ^ 3 ≤ δ * t ^ 4 := by
      calc s * t ^ 3 ≤ δ * t * t ^ 3 := mul_le_mul_of_nonneg_right h (by positivity)
        _ = δ * t ^ 4 := by ring
    have : 0 ≤ 2 * (δ ^ 3)⁻¹ * s ^ 4 := by positivity
    linarith
  · have h1 : t ≤ δ⁻¹ * s := by
      rw [inv_mul_eq_div, le_div_iff₀ hδ]
      linarith
    have hi : 1 ≤ δ⁻¹ := (one_le_inv₀ hδ).2 hδ1
    have h2 : s ^ 3 * t ≤ (δ ^ 3)⁻¹ * s ^ 4 := by
      calc s ^ 3 * t ≤ s ^ 3 * (δ⁻¹ * s) := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = δ⁻¹ * s ^ 4 := by ring
        _ ≤ (δ ^ 3)⁻¹ * s ^ 4 := by
          rw [← inv_pow]
          exact mul_le_mul_of_nonneg_right (le_self_pow₀ hi three_ne_zero) (by positivity)
    have h3 : s * t ^ 3 ≤ (δ ^ 3)⁻¹ * s ^ 4 := by
      calc s * t ^ 3 ≤ s * (δ⁻¹ * s) ^ 3 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht h1 3) hs
        _ = (δ ^ 3)⁻¹ * s ^ 4 := by rw [mul_pow, inv_pow]; ring
    have : 0 ≤ 2 * δ * t ^ 4 := by positivity
    linarith

/-- The error of the fourth power of a sum: small on a set `B` when `r` is small in `L⁴(B)`, and
small off `B` when `f` is small in `L⁴` there. This is the splitting in the proof of Lemma 14
[pt:compact]. -/
private lemma compact_quartic_error {f r : ℝ × ℝ → ℂ} (hf : MemLp f 4) (hr : MemLp r 4)
    {B : Set (ℝ × ℝ)} (hB : MeasurableSet B) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    |cQuart (fun x => f x + r x) - cQuart f - cQuart r| ≤
      14 * δ * (cQuart f + cQuart r) +
        14 * (δ ^ 3)⁻¹ * ((∫ x in Bᶜ, ‖f x‖ ^ 4) + ∫ x in B, ‖r x‖ ^ 4) := by
  have i0 := compact_int_four (hf.add hr)
  have i1 := compact_int_four hf
  have i2 := compact_int_four hr
  have e : cQuart (fun x => f x + r x) - cQuart f - cQuart r =
      ∫ x, (‖f x + r x‖ ^ 4 - ‖f x‖ ^ 4 - ‖r x‖ ^ 4) := by
    have a1 : ∫ x, (‖f x + r x‖ ^ 4 - ‖f x‖ ^ 4) = cQuart (fun x => f x + r x) - cQuart f :=
      integral_sub i0 i1
    rw [← a1]
    exact (integral_sub (i0.sub i1) i2).symm
  have j1 := (i1.add i2).const_mul (14 * δ)
  have j2 := ((i1.indicator hB.compl).add (i2.indicator hB)).const_mul (14 * (δ ^ 3)⁻¹)
  rw [e]
  refine (abs_integral_le_integral_abs).trans
    ((integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _) (j1.add j2)
      (Eventually.of_forall fun x => ?_)).trans_eq ?_)
  · refine (quartic_split (f x) (r x)).trans ?_
    have h1 := compact_young (norm_nonneg (f x)) (norm_nonneg (r x)) hδ hδ1
    have h2 := compact_young (norm_nonneg (r x)) (norm_nonneg (f x)) hδ hδ1
    have p1 : 0 ≤ δ * ‖f x‖ ^ 4 := by positivity
    have p2 : 0 ≤ δ * ‖r x‖ ^ 4 := by positivity
    by_cases hx : x ∈ B
    · simp only [Pi.add_apply, Set.indicator, hx, Set.mem_compl_iff, not_true_eq_false, ite_false,
        ite_true]
      linarith
    · simp only [Pi.add_apply, Set.indicator, hx, Set.mem_compl_iff, not_false_eq_true, ite_false,
        ite_true]
      linarith
  · have a1 : ∫ x, ((fun x => ‖f x‖ ^ 4) + fun x => ‖r x‖ ^ 4) x = cQuart f + cQuart r :=
      integral_add i1 i2
    have a2 : ∫ x, (Set.indicator Bᶜ (fun x => ‖f x‖ ^ 4) + Set.indicator B fun x => ‖r x‖ ^ 4) x =
        (∫ x in Bᶜ, ‖f x‖ ^ 4) + ∫ x in B, ‖r x‖ ^ 4 := by
      rw [← integral_indicator hB.compl, ← integral_indicator hB]
      exact integral_add (i1.indicator hB.compl) (i2.indicator hB)
    rw [← a1, ← a2, ← integral_const_mul, ← integral_const_mul]
    exact integral_add j1 j2

/-- The fourth powers split along a bounded sequence of `H¹` that tends weakly to zero, as in the
proof of Lemma 14 [pt:compact]. -/
private lemma compact_quartic_limit {f : ℝ × ℝ → ℂ} (hf : MemLp f 4) {r r₁ r₂ : ℕ → ℝ × ℝ → ℂ}
    (h : ∀ n, MemH (r n) (r₁ n) (r₂ n)) {C : ℝ} (hC : ∀ n, cMass (r n) + cKin (r₁ n) (r₂ n) ≤ C)
    (hloc : ∀ R, Tendsto (fun n => ∫ x in Metric.closedBall 0 R, ‖r n x‖ ^ 2) atTop (𝓝 0)) :
    Tendsto (fun n => cQuart (fun x => f x + r n x) - cQuart f - cQuart (r n)) atTop (𝓝 0) := by
  have hC0 : 0 ≤ C :=
    (add_nonneg (compact_cMass_nonneg _) (compact_cKin_nonneg _ _)).trans (hC 0)
  -- the quartic integral over a tile tends to zero
  have hS : ∀ p, Tendsto (fun n => ∫ x in compact_tile p, ‖r n x‖ ^ 4) atTop (𝓝 0) := fun p => by
    obtain ⟨R, hR⟩ := compact_tile_subset p
    have hlim : Tendsto (fun n => 4 * (∫ x in Metric.closedBall 0 R, ‖r n x‖ ^ 2) * C) atTop
        (𝓝 0) := by simpa using ((hloc R).const_mul 4).mul_const C
    refine squeeze_zero (fun n => integral_nonneg fun _ => by positivity) (fun n => ?_) hlim
    refine (quartic_local (h n) _).trans (mul_le_mul (mul_le_mul_of_nonneg_left ?_ (by norm_num))
      ((compact_local_le (h n) _).trans (hC n))
      (add_nonneg (integral_nonneg fun _ => by positivity)
        (integral_nonneg fun _ => by positivity))
      (mul_nonneg (by norm_num) (integral_nonneg fun _ => by positivity)))
    exact setIntegral_mono_set (compact_int_sq (h n).1).integrableOn
      (Eventually.of_forall fun _ => by positivity) (Eventually.of_forall hR)
  -- the quartic integrals are bounded
  set K : ℝ := cQuart f + gnConst * (C * C) with hK
  have hQ0 : ∀ g : ℝ × ℝ → ℂ, 0 ≤ cQuart g := fun g => integral_nonneg fun _ => by positivity
  have hK0 : 0 ≤ K := add_nonneg (hQ0 f) (mul_nonneg gnConst_pos.le (mul_nonneg hC0 hC0))
  have hKn : ∀ n, cQuart f + cQuart (r n) ≤ K := fun n => by
    have a := compact_cMass_nonneg (r n)
    have b := compact_cKin_nonneg (r₁ n) (r₂ n)
    have := (gn_memH (h n)).2.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul (b := C) (d := C) (by linarith [hC n]) (by linarith [hC n]) b hC0) gnConst_pos.le)
    linarith
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ, hδ1, hδK⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ 14 * δ * K < ε / 3 := by
    refine ⟨min 1 (ε / (3 * (14 * (K + 1)))), by positivity, min_le_left _ _, ?_⟩
    have h1 : min 1 (ε / (3 * (14 * (K + 1)))) ≤ ε / (3 * (14 * (K + 1))) := min_le_right _ _
    have h2 : 14 * (ε / (3 * (14 * (K + 1)))) * (K + 1) = ε / 3 := by
      field_simp
    have h3 : 0 < min 1 (ε / (3 * (14 * (K + 1)))) := by positivity
    nlinarith
  set D : ℝ := 14 * (δ ^ 3)⁻¹ with hD
  have hD0 : 0 < D := by positivity
  -- a finite union of tiles off which `f` is small in `L⁴`
  have hf4 := compact_int_four hf
  obtain ⟨s, hs⟩ : ∃ s : Finset (ℤ × ℤ),
      cQuart f - ε / (3 * D) < ∑ p ∈ s, ∫ x in compact_tile p, ‖f x‖ ^ 4 :=
    ((compact_hasSum hf4).eventually (lt_mem_nhds (sub_lt_self _ (by positivity)))).exists
  set B : Set (ℝ × ℝ) := ⋃ p ∈ s, compact_tile p with hBdef
  have hB : MeasurableSet B := s.measurableSet_biUnion fun p _ => compact_tile_meas p
  have hBint : ∀ {g : ℝ × ℝ → ℝ}, Integrable g →
      ∫ x in B, g x = ∑ p ∈ s, ∫ x in compact_tile p, g x := fun hg =>
    integral_biUnion_finset s (fun p _ => compact_tile_meas p)
      (fun p _ q _ hpq => compact_tile_disj hpq) fun p _ => hg.integrableOn
  have htail : D * ∫ x in Bᶜ, ‖f x‖ ^ 4 < ε / 3 := by
    have h1 := integral_add_compl hB hf4
    rw [hBint hf4] at h1
    have h2 : ∫ x in Bᶜ, ‖f x‖ ^ 4 < ε / (3 * D) := by
      have h3 : cQuart f = ∫ x, ‖f x‖ ^ 4 := rfl
      linarith
    calc D * ∫ x in Bᶜ, ‖f x‖ ^ 4 < D * (ε / (3 * D)) := mul_lt_mul_of_pos_left h2 hD0
      _ = ε / 3 := by field_simp
  have hin : Tendsto (fun n => D * ∫ x in B, ‖r n x‖ ^ 4) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n => ∑ p ∈ s, ∫ x in compact_tile p, ‖r n x‖ ^ 4) atTop (𝓝 0) := by
      simpa using tendsto_finsetSum s fun p _ => hS p
    have h2 := h1.const_mul D
    rw [mul_zero] at h2
    exact h2.congr fun n => by rw [hBint (compact_int_four (gn_memH (h n)).1)]
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hin.eventually (gt_mem_nhds (by positivity : 0 < ε / 3)))
  refine ⟨N, fun n hn => ?_⟩
  rw [Real.dist_0_eq_abs]
  refine (compact_quartic_error hf (gn_memH (h n)).1 hB hδ hδ1).trans_lt ?_
  have h1 : 14 * δ * (cQuart f + cQuart (r n)) ≤ 14 * δ * K :=
    mul_le_mul_of_nonneg_left (hKn n) (by positivity)
  have h2 := hN n hn
  rw [← hD, mul_add]
  linarith

/-! ### Weak limits -/

/-- In an entry `L²` of the product space, weak convergence is convergence of the integrals against
square integrable functions, as used for the weak limit in the proof of Lemma 14 [pt:compact]. -/
private lemma compact_weak_entry {v : ℕ → PiLp 2 fun _ : Fin 3 => Lp ℂ 2 (volume : Measure (ℝ × ℝ))}
    {y : PiLp 2 fun _ : Fin 3 => Lp ℂ 2 (volume : Measure (ℝ × ℝ))}
    (h : ∀ z, Tendsto (fun n => ⟪v n, z⟫_ℂ) atTop (𝓝 ⟪y, z⟫_ℂ)) (i : Fin 3) {φ : ℝ × ℝ → ℂ}
    (hφ : MemLp φ 2) : Tendsto (fun n => ∫ x, φ x * (v n i : ℝ × ℝ → ℂ) x) atTop
      (𝓝 (∫ x, φ x * (y i : ℝ × ℝ → ℂ) x)) := by
  have hc : MemLp (fun x => (starRingEnd ℂ) (φ x)) 2 := hφ.star
  have e : ∀ u : PiLp 2 fun _ : Fin 3 => Lp ℂ 2 (volume : Measure (ℝ × ℝ)),
      (starRingEnd ℂ) ⟪u, WithLp.toLp 2 (Pi.single i (hc.toLp _))⟫_ℂ =
        ∫ x, φ x * (u i : ℝ × ℝ → ℂ) x := fun u => by
    rw [PiLp.inner_apply, Finset.sum_eq_single i (fun j _ hj => by simp [hj]) (by simp)]
    simp only [Pi.single_eq_same]
    rw [L2.inner_def, ← integral_conj]
    refine integral_congr_ae (hc.coeFn_toLp.mono fun x hx => ?_)
    simp only [hx, RCLike.inner_apply, map_mul, Complex.conj_conj]
  have h1 := (Complex.continuous_conj.tendsto _).comp (h (WithLp.toLp 2 (Pi.single i (hc.toLp _))))
  rw [e] at h1
  exact h1.congr fun n => e _

/-- A bounded sequence of `H¹` has a subsequence that converges weakly, with its gradients, to an
element of `H¹`: the weak limit in the proof of Lemma 14 [pt:compact]. -/
private lemma compact_weak_limit {f f₁ f₂ : ℕ → ℝ × ℝ → ℂ} (h : ∀ n, MemH (f n) (f₁ n) (f₂ n))
    {C : ℝ} (hC : ∀ n, cMass (f n) + cKin (f₁ n) (f₂ n) ≤ C) :
    ∃ (k : ℕ → ℕ) (g g₁ g₂ : ℝ × ℝ → ℂ), StrictMono k ∧ MemH g g₁ g₂ ∧
      ∀ φ : ℝ × ℝ → ℂ, MemLp φ 2 →
        Tendsto (fun n => ∫ x, φ x * f (k n) x) atTop (𝓝 (∫ x, φ x * g x)) ∧
        Tendsto (fun n => ∫ x, φ x * f₁ (k n) x) atTop (𝓝 (∫ x, φ x * g₁ x)) ∧
        Tendsto (fun n => ∫ x, φ x * f₂ (k n) x) atTop (𝓝 (∫ x, φ x * g₂ x)) := by
  have : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩
  let v : ℕ → PiLp 2 fun _ : Fin 3 => Lp ℂ 2 (volume : Measure (ℝ × ℝ)) := fun n =>
    WithLp.toLp 2 ![(h n).1.toLp _, (h n).2.1.toLp _, (h n).2.2.1.toLp _]
  have a0 : ∀ n, (v n 0 : ℝ × ℝ → ℂ) =ᵐ[volume] f n := fun n => (h n).1.coeFn_toLp
  have a1 : ∀ n, (v n 1 : ℝ × ℝ → ℂ) =ᵐ[volume] f₁ n := fun n => (h n).2.1.coeFn_toLp
  have a2 : ∀ n, (v n 2 : ℝ × ℝ → ℂ) =ᵐ[volume] f₂ n := fun n => (h n).2.2.1.coeFn_toLp
  have hsq : ∀ {u : ℝ × ℝ → ℂ} (hu : MemLp u 2), ‖hu.toLp u‖ ^ 2 = cMass u := fun {u} hu => by
    have h1 : ((‖hu.toLp u‖ ^ 2 : ℝ) : ℂ) = ((cMass u : ℝ) : ℂ) := by
      have h2 := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (hu.toLp u)
      rw [L2.inner_def] at h2
      push_cast
      refine h2.symm.trans ?_
      refine Eq.trans ?_ (integral_ofReal (𝕜 := ℂ) (f := fun x => ‖u x‖ ^ 2))
      refine integral_congr_ae (hu.coeFn_toLp.mono fun x hx => ?_)
      simp only [hx]
      rw [inner_self_eq_norm_sq_to_K]
      push_cast
      rfl
    exact_mod_cast h1
  have hn : ∀ n, ‖v n‖ ≤ √C := fun n => by
    refine Real.le_sqrt_of_sq_le ?_
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
    have b := hC n
    rw [compact_cKin_eq (h n).2.1 (h n).2.2.1, ← hsq (h n).1, ← hsq (h n).2.1,
      ← hsq (h n).2.2.1] at b
    rw [add_assoc]
    exact b
  obtain ⟨y, k, hk, hy⟩ := exists_weak_subseq (𝕜 := ℂ) hn
  obtain ⟨K, hKc, hK⟩ := memH_closed (𝕜 := ℂ)
  have hvK : ∀ n, v n ∈ K := fun n =>
    (hK _).2 (memH_congr (h n) (a0 n).symm (a1 n).symm (a2 n).symm)
  have hyK : y ∈ K := by
    have : CompleteSpace K := hKc.completeSpace_coe
    rw [← K.orthogonal_orthogonal, Submodule.mem_orthogonal']
    intro z hz
    have h0 := hy z
    simp only [Submodule.inner_right_of_mem_orthogonal (hvK _) hz] at h0
    exact tendsto_nhds_unique h0 tendsto_const_nhds
  have hc : ∀ {φ u w : ℝ × ℝ → ℂ}, u =ᵐ[volume] w → ∫ x, φ x * u x = ∫ x, φ x * w x :=
    fun huw => integral_congr_ae (huw.mono fun x hx => by simp only [hx])
  exact ⟨k, y 0, y 1, y 2, hk, (hK y).1 hyK, fun φ hφ =>
    ⟨(compact_weak_entry hy 0 hφ).congr fun n => hc (a0 _),
      (compact_weak_entry hy 1 hφ).congr fun n => hc (a1 _),
      (compact_weak_entry hy 2 hφ).congr fun n => hc (a2 _)⟩⟩

/-- Along a weakly convergent sequence of `L²` the mass splits, as in the proof of Lemma 14
[pt:compact]. -/
private lemma compact_mass_split {u : ℕ → ℝ × ℝ → ℂ} {g : ℝ × ℝ → ℂ} (hu : ∀ n, MemLp (u n) 2)
    (hg : MemLp g 2) (h : ∀ φ : ℝ × ℝ → ℂ, MemLp φ 2 →
      Tendsto (fun n => ∫ x, φ x * u n x) atTop (𝓝 (∫ x, φ x * g x))) :
    Tendsto (fun n => cMass (fun x => u n x - g x) - cMass (u n)) atTop (𝓝 (-cMass g)) := by
  have hc : MemLp (fun x => (starRingEnd ℂ) (g x)) 2 := hg.star
  have e : ∀ w : ℝ × ℝ → ℂ, MemLp w 2 → cMass (fun x => w x - g x) - cMass w =
      cMass g - 2 * (∫ x, (starRingEnd ℂ) (g x) * w x).re := fun w hw => by
    have i1 : Integrable fun x => (starRingEnd ℂ) (g x) * w x := hc.integrable_mul hw
    have i2 : Integrable fun x => ((starRingEnd ℂ) (g x) * w x).re := i1.re
    have r : (∫ x, (starRingEnd ℂ) (g x) * w x).re = ∫ x, ((starRingEnd ℂ) (g x) * w x).re :=
      (integral_re i1).symm
    have p : ∀ x, ‖w x - g x‖ ^ 2 =
        ‖w x‖ ^ 2 + (‖g x‖ ^ 2 - 2 * ((starRingEnd ℂ) (g x) * w x).re) := fun x => by
      simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
        Complex.mul_re, Complex.conj_re, Complex.conj_im]
      ring
    have q : cMass (fun x => w x - g x) =
        cMass w + (cMass g - 2 * ∫ x, ((starRingEnd ℂ) (g x) * w x).re) := by
      simp only [cMass, p]
      rw [← integral_const_mul, ← integral_sub (compact_int_sq hg) (i2.const_mul 2)]
      exact integral_add (compact_int_sq hw) ((compact_int_sq hg).sub (i2.const_mul 2))
    rw [q, r]
    ring
  have s : (∫ x, (starRingEnd ℂ) (g x) * g x).re = cMass g := by
    have h0 := e g hg
    simp only [sub_self, cMass, norm_zero] at h0
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, integral_zero] at h0
    simp only [cMass]
    linarith
  have h1 := ((Complex.continuous_re.tendsto _).comp (h _ hc)).const_mul 2 |>.const_sub (cMass g)
  rw [s] at h1
  have h2 : cMass g - 2 * cMass g = -cMass g := by ring
  rw [h2] at h1
  exact h1.congr fun n => (e _ (hu n)).symm

/-! ### Compactness -/

/-- Lemma 14 [pt:compact] at mesh zero for normalized sequences: up to translations a subsequence
converges in `H¹` to an optimizer. -/
theorem compactness {f f₁ f₂ : ℕ → ℝ × ℝ → ℂ} (h : ∀ n, MemH (f n) (f₁ n) (f₂ n))
    (hm : ∀ n, cMass (f n) = 1) (hG : Tendsto (fun n => cKin (f₁ n) (f₂ n)) atTop (𝓝 1))
    (hF : Tendsto (fun n => cQuart (f n)) atTop (𝓝 gnConst)) :
    ∃ (k : ℕ → ℕ) (z : ℕ → ℝ × ℝ) (g g₁ g₂ : ℝ × ℝ → ℂ), StrictMono k ∧ IsOptimizer g g₁ g₂ ∧
      Tendsto (fun n => cMass fun x => f (k n) (x + z n) - g x) atTop (𝓝 0) ∧
      Tendsto (fun n => cKin (fun x => f₁ (k n) (x + z n) - g₁ x)
        fun x => f₂ (k n) (x + z n) - g₂ x) atTop (𝓝 0) := by
  have κ0 := gnConst_pos
  -- a tile with mass at least `κ/9`
  have hvan : ∀ᶠ n in atTop, ∃ p, gnConst / 9 ≤ ∫ x in compact_tile p, ‖f n x‖ ^ 2 := by
    have h1 : Tendsto (fun n => cQuart (f n) - 4 * (gnConst / 9) * (1 + cKin (f₁ n) (f₂ n))) atTop
        (𝓝 (gnConst - 4 * (gnConst / 9) * (1 + 1))) :=
      hF.sub ((hG.const_add 1).const_mul _)
    filter_upwards [h1.eventually (lt_mem_nhds (by linarith : (0 : ℝ) < _))] with n hn
    by_contra hcon
    push Not at hcon
    have h2 := compact_no_vanish (h n) fun p => (hcon p).le
    rw [hm n] at h2
    linarith
  have hch : ∀ n, ∃ w : ℝ × ℝ, (∃ p, gnConst / 9 ≤ ∫ x in compact_tile p, ‖f n x‖ ^ 2) →
      gnConst / 9 ≤ ∫ x in compact_tile 0, ‖f n (x + w)‖ ^ 2 := fun n => by
    by_cases hp : ∃ p, gnConst / 9 ≤ ∫ x in compact_tile p, ‖f n x‖ ^ 2
    · obtain ⟨p, hp⟩ := hp
      refine ⟨((p.1 : ℝ), (p.2 : ℝ)), fun _ => hp.trans_eq ?_⟩
      rw [← integral_indicator (compact_tile_meas _), ← integral_indicator (compact_tile_meas _),
        ← integral_add_right_eq_self _ ((p.1 : ℝ), (p.2 : ℝ))]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      have hx : x + ((p.1 : ℝ), (p.2 : ℝ)) ∈ compact_tile p ↔ x ∈ compact_tile 0 := by
        simp [compact_mem_tile]
      by_cases h0 : x ∈ compact_tile 0
      · simp only [Set.indicator, hx, h0, ite_true]
      · simp only [Set.indicator, hx, h0, ite_false]
    · exact ⟨0, fun h => absurd h hp⟩
  choose w hw using hch
  -- the translated sequence and its weak limit
  have hT := fun n => memH_translate (h n) (w n)
  have hTm : ∀ n, cMass (fun x => f n (x + w n)) = 1 := fun n =>
    (integral_add_right_eq_self (fun x => ‖f n x‖ ^ 2) (w n)).trans (hm n)
  have hTk : ∀ n, cKin (fun x => f₁ n (x + w n)) (fun x => f₂ n (x + w n)) = cKin (f₁ n) (f₂ n) :=
    fun n => integral_add_right_eq_self (fun x => ‖f₁ n x‖ ^ 2 + ‖f₂ n x‖ ^ 2) (w n)
  have hTq : ∀ n, cQuart (fun x => f n (x + w n)) = cQuart (f n) := fun n =>
    integral_add_right_eq_self (fun x => ‖f n x‖ ^ 4) (w n)
  obtain ⟨C, hC⟩ := hG.bddAbove_range
  have hC' : ∀ n, cKin (f₁ n) (f₂ n) ≤ C := fun n => hC ⟨n, rfl⟩
  obtain ⟨k, g, g₁, g₂, hk, hg, hwk⟩ := compact_weak_limit hT (C := 1 + C) fun n => by
    rw [hTm, hTk]
    linarith [hC' n]
  have hkt := hk.tendsto_atTop
  -- the differences
  have hr : ∀ n, MemH (fun x => f (k n) (x + w (k n)) - g x)
      (fun x => f₁ (k n) (x + w (k n)) - g₁ x) (fun x => f₂ (k n) (x + w (k n)) - g₂ x) :=
    fun n => by
      have h1 := memH_add_smul (hT (k n)) hg (-1)
      refine memH_congr h1 ?_ ?_ ?_ <;>
        exact Eventually.of_forall fun x => by simp [sub_eq_add_neg]
  have hrm : Tendsto (fun n => cMass fun x => f (k n) (x + w (k n)) - g x) atTop
      (𝓝 (1 - cMass g)) := by
    have h1 := (compact_mass_split (fun n => (hT (k n)).1) hg.1
      fun φ hφ => (hwk φ hφ).1).const_add 1
    rw [← sub_eq_add_neg] at h1
    refine h1.congr fun n => ?_
    rw [hTm]
    ring
  have hrk : Tendsto (fun n => cKin (fun x => f₁ (k n) (x + w (k n)) - g₁ x)
      fun x => f₂ (k n) (x + w (k n)) - g₂ x) atTop (𝓝 (1 - cKin g₁ g₂)) := by
    have h1 := compact_mass_split (fun n => (hT (k n)).2.1) hg.2.1 fun φ hφ => (hwk φ hφ).2.1
    have h2 := compact_mass_split (fun n => (hT (k n)).2.2.1) hg.2.2.1 fun φ hφ => (hwk φ hφ).2.2
    have h3 := (hG.comp hkt).add (h1.add h2)
    rw [← neg_add, ← compact_cKin_eq hg.2.1 hg.2.2.1, ← sub_eq_add_neg] at h3
    refine h3.congr fun n => ?_
    have h4 := hTk (k n)
    rw [compact_cKin_eq (hT (k n)).2.1 (hT (k n)).2.2.1] at h4
    rw [compact_cKin_eq (hr n).2.1 (hr n).2.2.1]
    simp only [Function.comp_apply]
    rw [← h4]
    ring
  obtain ⟨C₂, hC₂⟩ := (hrm.add hrk).bddAbove_range
  have hloc := local_compact hr (C := C₂) (fun n => hC₂ ⟨n, rfl⟩) fun φ hφ => by
    have h1 := (hwk φ hφ).1.sub_const (∫ x, φ x * g x)
    rw [sub_self] at h1
    refine h1.congr fun n => ?_
    have h2 := integral_sub (hφ.integrable_mul (hT (k n)).1) (hφ.integrable_mul hg.1)
    refine h2.symm.trans (integral_congr_ae (Eventually.of_forall fun x => ?_))
    simp only [Pi.mul_apply]
    ring
  -- the weak limit is not zero
  have hm0 : 0 < cMass g := by
    refine lt_of_le_of_ne (compact_cMass_nonneg g) fun h0 => ?_
    have hg0 : (fun x => ‖g x‖ ^ 2) =ᵐ[volume] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun _ => by positivity) (compact_int_sq hg.1)).1 h0.symm
    obtain ⟨R, hR⟩ := compact_tile_subset 0
    have h1 : ∀ᶠ n in atTop, gnConst / 9 ≤
        ∫ x in Metric.closedBall 0 R, ‖f (k n) (x + w (k n)) - g x‖ ^ 2 := by
      filter_upwards [hkt.eventually hvan] with n hn
      refine (hw _ hn).trans ?_
      have h2 : ∫ x in compact_tile 0, ‖f (k n) (x + w (k n))‖ ^ 2 =
          ∫ x in compact_tile 0, ‖f (k n) (x + w (k n)) - g x‖ ^ 2 := by
        refine integral_congr_ae (ae_restrict_of_ae (hg0.mono fun x hx => ?_))
        have h3 : g x = 0 := by simpa using hx
        simp only [h3, sub_zero]
      rw [h2]
      exact setIntegral_mono_set (compact_int_sq (hr n).1).integrableOn
        (Eventually.of_forall fun _ => by positivity) (Eventually.of_forall hR)
    have := ge_of_tendsto (hloc R) h1
    linarith
  -- the quartic integrals split
  obtain ⟨hg4, hgq⟩ := gn_memH hg
  have hrq : Tendsto (fun n => cQuart fun x => f (k n) (x + w (k n)) - g x) atTop
      (𝓝 (gnConst - cQuart g)) := by
    have h1 := compact_quartic_limit hg4 hr (C := C₂) (fun n => hC₂ ⟨n, rfl⟩) hloc
    have h2 := ((hF.comp hkt).sub_const (cQuart g)).sub h1
    rw [sub_zero] at h2
    refine h2.congr fun n => ?_
    simp only [Function.comp_apply, add_sub_cancel]
    rw [hTq]
    ring
  have hle : gnConst - cQuart g ≤ gnConst * ((1 - cMass g) * (1 - cKin g₁ g₂)) :=
    le_of_tendsto_of_tendsto' hrq ((hrm.mul hrk).const_mul _) fun n => (gn_memH (hr n)).2
  have hm1 : 0 ≤ 1 - cMass g := ge_of_tendsto' hrm fun n => compact_cMass_nonneg _
  have hG1 : 0 ≤ 1 - cKin g₁ g₂ := ge_of_tendsto' hrk fun n => compact_cKin_nonneg _ _
  obtain ⟨e1, e2⟩ := no_split κ0 hm0 (by linarith) (compact_cKin_nonneg g₁ g₂) (by linarith)
    (by linarith)
  rw [e1, e2] at hle hgq
  rw [e1, sub_self] at hrm
  rw [e2, sub_self] at hrk
  exact ⟨k, fun n => w (k n), g, g₁, g₂, hk, ⟨hg, e1, e2, by linarith⟩, hrm, hrk⟩

/-! ### Existence -/

/-- A test function is in `H¹(ℝ²)`, with its classical gradient, as used for the minimizing
sequence of (5.3) [pt:action]. -/
private lemma compact_memH_of_isTest {φ : ℝ × ℝ → ℝ} (h : IsTest φ) :
    MemH φ (pd (1, 0) φ) (pd (0, 1) φ) := by
  have hd : ∀ e : ℝ × ℝ, MemLp (pd e φ) 2 := fun e => by
    have hc : Continuous (pd e φ) :=
      (h.1.continuous_fderiv (by simp)).clm_apply continuous_const
    exact hc.memLp_of_hasCompactSupport (h.2.fderiv_apply (𝕜 := ℝ) e)
  exact ⟨h.1.continuous.memLp_of_hasCompactSupport h.2, hd _, hd _, fun _ => φ, fun _ => h,
    by simp, by simp, by simp⟩

/-- A real element of `H¹(ℝ²)` is an element of the complex space. -/
private lemma compact_memH_ofReal {u u₁ u₂ : ℝ × ℝ → ℝ} (h : MemH u u₁ u₂) :
    MemH (fun x => (u x : ℂ)) (fun x => (u₁ x : ℂ)) (fun x => (u₂ x : ℂ)) := by
  refine memH_complex.2 ⟨by simpa using h, ?_⟩
  have h0 := memH_add_smul h h (-1)
  refine memH_congr h0 ?_ ?_ ?_ <;> exact Eventually.of_forall fun x => by simp

/-- Test functions of mass one for which the quotient in (5.3) [pt:action] at `τ = 1` tends to its
infimum: the gradient mass tends to one and the quartic integral to `κ_GN`. -/
private lemma compact_minimizing : ∃ φ : ℕ → ℝ × ℝ → ℝ, (∀ n, IsTest (φ n)) ∧
    (∀ n, cMass (φ n) = 1) ∧
    Tendsto (fun n => cKin (pd (1, 0) (φ n)) (pd (0, 1) (φ n))) atTop (𝓝 1) ∧
    Tendsto (fun n => cQuart (φ n)) atTop (𝓝 gnConst) := by
  have κ0 := gnConst_pos
  have κ1 := gnConst_le
  choose φ hφ hm ha using fun n : ℕ =>
    action_near (τ := 1) (η := 1 / ((n : ℝ) + 1)) one_pos (by positivity)
  have hη : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have key : ∀ n : ℕ,
      0 ≤ cKin (pd (1, 0) (φ n)) (pd (0, 1) (φ n)) ∧
      cQuart (φ n) ≤ gnConst * cKin (pd (1, 0) (φ n)) (pd (0, 1) (φ n)) ∧
      (1 + cKin (pd (1, 0) (φ n)) (pd (0, 1) (φ n))) ^ 2 ≤
        (2 / gnConst + 1 / ((n : ℝ) + 1)) * (2 * cQuart (φ n)) := fun n => by
    have hH := compact_memH_of_isTest (hφ n)
    have hq := (gn_memH hH).2
    rw [hm n, one_mul] at hq
    have hge := action_ge hH (hm n) one_pos
    have hF0 : 0 ≤ cQuart (φ n) := integral_nonneg fun _ => by positivity
    have hF : 0 < 2 * cQuart (φ n) := by
      rcases hF0.eq_or_lt with h0 | h0
      · rw [cAction, ← h0, mul_zero, div_zero] at hge
        exact absurd hge (not_le.2 (by positivity))
      · linarith
    refine ⟨integral_nonneg fun _ => by positivity, hq, ?_⟩
    have := ha n
    rw [cAction, div_le_iff₀ hF, mul_one] at this
    exact this
  have hGlim : Tendsto (fun n => cKin (pd (1, 0) (φ n)) (pd (0, 1) (φ n))) atTop (𝓝 1) := by
    have hb : Tendsto (fun n : ℕ => √(3 * (1 / ((n : ℝ) + 1)))) atTop (𝓝 0) := by
      simpa using (hη.const_mul 3).sqrt
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) hb
    obtain ⟨g0, hq, h1⟩ := key n
    set G := cKin (pd (1, 0) (φ n)) (pd (0, 1) (φ n))
    set η : ℝ := 1 / ((n : ℝ) + 1) with hηd
    have η0 : 0 < η := by positivity
    have η1 : η ≤ 1 := by
      rw [hηd, div_le_one (by positivity)]
      linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    have h2 : (2 / gnConst + η) * (2 * cQuart (φ n)) ≤ (2 / gnConst + η) * (2 * (gnConst * G)) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h3 : (2 / gnConst + η) * (2 * (gnConst * G)) = 4 * G + 2 * η * (gnConst * G) := by
      field_simp
      ring
    have h4 : 2 * η * (gnConst * G) ≤ η * G := by
      have : gnConst * G ≤ 1 / 2 * G := mul_le_mul_of_nonneg_right κ1 g0
      nlinarith
    have h5 : (1 - G) ^ 2 ≤ η * G := by nlinarith
    have h6 : G ≤ 3 := by nlinarith
    rw [Real.dist_eq, abs_sub_comm]
    exact Real.abs_le_sqrt (by nlinarith)
  refine ⟨φ, hφ, hm, hGlim, ?_⟩
  have hlow : Tendsto (fun n : ℕ => (1 + cKin (pd (1, 0) (φ n)) (pd (0, 1) (φ n))) ^ 2 /
      (2 * (2 / gnConst + 1 / ((n : ℝ) + 1)))) atTop (𝓝 gnConst) := by
    have h1 := ((hGlim.const_add 1).pow 2).div ((hη.const_add (2 / gnConst)).const_mul 2)
      (by positivity)
    have h2 : (1 + 1) ^ 2 / (2 * (2 / gnConst + 0)) = gnConst := by
      field_simp
      norm_num
    rwa [h2] at h1
  have hup := hGlim.const_mul gnConst
  rw [mul_one] at hup
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow hup (fun n => ?_) fun n => (key n).2.1
  have : (0 : ℝ) < 2 * (2 / gnConst + 1 / ((n : ℝ) + 1)) := by positivity
  rw [div_le_iff₀ this]
  linarith [(key n).2.2]

/-- A nonnegative optimizer exists. -/
theorem optimizer_exists : ∃ w w₁ w₂ : ℝ × ℝ → ℝ, IsOptimizer w w₁ w₂ ∧ ∀ᵐ x, 0 ≤ w x := by
  obtain ⟨φ, hφ, hm, hG, hF⟩ := compact_minimizing
  obtain ⟨k, z, g, g₁, g₂, -, ⟨hg, em, ek, eq⟩, hlim, -⟩ :=
    compactness (f := fun n x => (φ n x : ℂ)) (f₁ := fun n x => ((pd (1, 0) (φ n) x : ℝ) : ℂ))
      (f₂ := fun n x => ((pd (0, 1) (φ n) x : ℝ) : ℂ))
      (fun n => compact_memH_ofReal (compact_memH_of_isTest (hφ n)))
      (fun n => by simpa only [cMass, Complex.norm_real] using hm n)
      (by simpa only [cKin, Complex.norm_real] using hG)
      (by simpa only [cQuart, Complex.norm_real] using hF)
  obtain ⟨hre, him⟩ := memH_complex.1 hg
  -- the limit is real
  have hi2 : Integrable fun x => ‖(g x).im‖ ^ 2 :=
    MemLp.integrable_norm_pow (p := 2) (by exact_mod_cast him.1) two_ne_zero
  have him0 : ∀ᵐ x, (g x).im = 0 := by
    have h0 : ∫ x, ‖(g x).im‖ ^ 2 ≤ 0 := by
      refine ge_of_tendsto' hlim fun n => ?_
      have h1 := memH_add_smul (memH_translate
        (compact_memH_ofReal (compact_memH_of_isTest (hφ (k n)))) (z n)) hg (-1)
      have h2 : MemLp (fun x => (φ (k n) (x + z n) : ℂ) - g x) 2 :=
        h1.1.ae_eq (Eventually.of_forall fun x => by simp [sub_eq_add_neg])
      refine integral_mono hi2 (compact_int_sq h2) fun x => ?_
      have h3 := Complex.abs_im_le_norm ((φ (k n) (x + z n) : ℂ) - g x)
      rw [Complex.sub_im, Complex.ofReal_im, zero_sub, abs_neg] at h3
      exact pow_le_pow_left₀ (norm_nonneg _) h3 2
    have h1 := (integral_eq_zero_iff_of_nonneg (fun _ => by positivity) hi2).1
      (le_antisymm h0 (integral_nonneg fun _ => by positivity))
    exact h1.mono fun x hx => by simpa using hx
  have hnorm : ∀ᵐ x, ‖|(g x).re|‖ = ‖g x‖ := him0.mono fun x hx => by
    rw [Real.norm_eq_abs, abs_abs, Complex.abs_re_eq_norm.2 hx]
  -- its absolute value
  have habs := memH_abs hre
  have wm : cMass (fun x => |(g x).re|) = 1 :=
    (integral_congr_ae (hnorm.mono fun x hx => by simp only [hx])).trans em
  have wq : cQuart (fun x => |(g x).re|) = gnConst :=
    (integral_congr_ae (hnorm.mono fun x hx => by simp only [hx])).trans eq
  have hsgn : ∀ (s : ℝ) (a : ℂ), ‖Real.sign s * a.re‖ ^ 2 ≤ ‖a‖ ^ 2 := fun s a => by
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    rw [norm_mul]
    have h1 : ‖Real.sign s‖ ≤ 1 := by
      rcases Real.sign_apply_eq s with h | h | h <;> simp [h]
    exact (mul_le_of_le_one_left (norm_nonneg _) h1).trans (Complex.abs_re_le_norm a)
  have wk1 : cKin (fun x => Real.sign (g x).re * (g₁ x).re)
      (fun x => Real.sign (g x).re * (g₂ x).re) ≤ 1 := by
    rw [← ek]
    exact integral_mono_of_nonneg (Eventually.of_forall fun _ => by positivity)
      ((compact_int_sq hg.2.1).add (compact_int_sq hg.2.2.1))
      (Eventually.of_forall fun x => add_le_add (hsgn _ _) (hsgn _ _))
  have wk2 := (gn_memH habs).2
  rw [wm, wq, one_mul] at wk2
  refine ⟨_, _, _, ⟨habs, wm, le_antisymm wk1 ?_, wq⟩, Eventually.of_forall fun x => abs_nonneg _⟩
  exact le_of_mul_le_mul_left (by simpa using wk2) gnConst_pos

end AndersonEdge
