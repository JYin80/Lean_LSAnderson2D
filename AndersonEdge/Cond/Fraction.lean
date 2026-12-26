module

public import AndersonEdge.Cond.Independent

/-!
# Conditional fractions from mean distances

For a count `N` close in mean to a sum of independent counts, or to its mean `μ`, and a marked count
`S ≤ N`: the mean of `S / N` against `E S / μ`, the probability of `N > 0`, and the two bounds that
give a power of `E S / μ`. §§70.3, 70.5 [ss:conditional:3], [ss:conditional:5], without a model.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

noncomputable section

namespace AndersonEdge

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N S : Ω → ℝ≥0∞} {ι : Type*} [Fintype ι]

/-- Each of two values is at most the other one plus their distance. -/
private theorem fraction_le_add_dist (x y : ℝ≥0∞) :
    x ≤ y + ((x - y) + (y - x)) ∧ y ≤ x + ((x - y) + (y - x)) :=
  ⟨le_add_tsub.trans (add_le_add le_rfl le_self_add),
    le_add_tsub.trans (add_le_add le_rfl le_add_self)⟩

/-- Two different natural values are at distance at least one. -/
private theorem fraction_one_le_dist {x y : ℝ≥0∞} (hx : ∃ k : ℕ, x = k) (hy : ∃ k : ℕ, y = k)
    (h : x ≠ y) : 1 ≤ (x - y) + (y - x) := by
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨b, rfl⟩ := hy
  have hab : a ≠ b := fun e => h (by rw [e])
  have : 1 ≤ (a - b) + (b - a) := by omega
  rw [← ENNReal.natCast_sub, ← ENNReal.natCast_sub]
  exact_mod_cast this

/-- The ratio of a smaller value by a larger one is at most one. -/
private theorem fraction_div_le_one {x y : ℝ≥0∞} (h : x ≤ y) : x / y ≤ 1 :=
  ENNReal.div_le_of_le_mul (by rwa [one_mul])

/-- A finite sum of natural values is a natural value. -/
private theorem fraction_sum_nat {n : ι → ℝ≥0∞} (hn : ∀ c, ∃ k : ℕ, n c = k) :
    ∃ k : ℕ, ∑ c, n c = k := by
  choose k hk using hn
  exact ⟨∑ c, k c, by rw [Nat.cast_sum]; exact Finset.sum_congr rfl fun c _ => hk c⟩

/-- The indicator of a count with one state is measurable in the count. -/
private theorem fraction_one_measurable :
    Measurable fun x : ℝ≥0∞ => if x = 1 then (1 : ℝ≥0∞) else 0 :=
  Measurable.ite (measurableSet_singleton 1) measurable_const measurable_const

/-- The indicator of a count with one state takes the values zero and one. -/
private theorem fraction_one_cases (k : ℝ≥0∞) :
    (if k = 1 then 1 else 0 : ℝ≥0∞) = 0 ∨ (if k = 1 then 1 else 0 : ℝ≥0∞) = 1 := by
  split_ifs <;> simp

/-- The indicator of a count with one state is at most the count. -/
private theorem fraction_one_le (k : ℝ≥0∞) : (if k = 1 then 1 else 0 : ℝ≥0∞) ≤ k := by
  split_ifs with h
  · exact h.ge
  · exact zero_le

/-- A mark at most the count, kept only when the count is one, is at most the indicator. -/
private theorem fraction_mark_le {t k : ℝ≥0∞} (h : t ≤ k) :
    t * (if k = 1 then 1 else 0) ≤ (if k = 1 then 1 else 0 : ℝ≥0∞) := by
  split_ifs with h1
  · rw [mul_one]; exact h.trans h1.le
  · rw [mul_zero]

/-- Removing a box with two or more states costs at most its number of ordered pairs, for the count
and for a mark at most the count. -/
private theorem fraction_one_state {t k : ℝ≥0∞} (hk : ∃ j : ℕ, k = j) (h : t ≤ k) :
    k ≤ (if k = 1 then 1 else 0) + k * (k - 1) ∧
      t ≤ t * (if k = 1 then 1 else 0) + k * (k - 1) := by
  obtain ⟨j, rfl⟩ := hk
  by_cases h1 : (j : ℝ≥0∞) = 1
  · simp [h1]
  · have hj : (j : ℝ≥0∞) ≤ j * ((j : ℝ≥0∞) - 1) := by
      have hj1 : j ≠ 1 := fun e => h1 (by rw [e, Nat.cast_one])
      have : j ≤ j * (j - 1) := by
        rcases j with _ | _ | j
        · simp
        · exact absurd rfl hj1
        · exact Nat.le_mul_of_pos_right _ (by omega)
      rw [← Nat.cast_one, ← ENNReal.natCast_sub, ← Nat.cast_mul]
      exact Nat.cast_le.2 this
    simp only [ite_eq_right h1, mul_zero, zero_add]
    exact ⟨hj, h.trans hj⟩

/-- The comparison for one sample, §70.3 [ss:conditional:3]: the fraction of the mark and the
fraction of the boxes with one state differ by at most the two distances to the sums over the boxes
plus the number of ordered pairs. -/
private theorem fraction_point {n t ξ : ι → ℝ≥0∞} {x s X : ℝ≥0∞} (hx : ∃ k : ℕ, x = k)
    (hn : ∀ c, ∃ k : ℕ, n c = k) (hs : s ≤ x) (ht : ∀ c, t c ≤ n c)
    (hξ : ∀ c, ξ c = if n c = 1 then 1 else 0)
    (hX : ((s - ∑ c, t c) + ((∑ c, t c) - s)) + ((x - ∑ c, n c) + ((∑ c, n c) - x)) +
      ∑ c, n c * (n c - 1) ≤ X) :
    s / x ≤ (∑ c, t c * ξ c) / (∑ c, ξ c) + X ∧
      (∑ c, t c * ξ c) / (∑ c, ξ c) ≤ s / x + X := by
  have hR : (∑ c, t c * ξ c) / (∑ c, ξ c) ≤ 1 :=
    fraction_div_le_one (Finset.sum_le_sum fun c _ => by rw [hξ]; exact fraction_mark_le (ht c))
  have big : 1 ≤ X → s / x ≤ (∑ c, t c * ξ c) / (∑ c, ξ c) + X ∧
      (∑ c, t c * ξ c) / (∑ c, ξ c) ≤ s / x + X := fun h =>
    ⟨(fraction_div_le_one hs).trans (h.trans le_add_self), hR.trans (h.trans le_add_self)⟩
  by_cases h1 : x = ∑ c, n c
  swap
  · refine big ((fraction_one_le_dist hx (fraction_sum_nat hn) h1).trans ?_)
    exact (le_add_self.trans le_self_add).trans hX
  by_cases h2 : ∀ c, n c = 0 ∨ n c = 1
  swap
  · push Not at h2
    obtain ⟨c, h3, h4⟩ := h2
    refine big (le_trans ?_ (le_add_self.trans hX))
    refine le_trans ?_ (Finset.single_le_sum (f := fun c => n c * (n c - 1)) (fun _ _ => zero_le)
      (Finset.mem_univ c))
    have h5 := (fraction_one_state (hn c) (ht c)).1
    rw [ite_eq_right h4, zero_add] at h5
    refine le_trans ?_ h5
    obtain ⟨k, hk⟩ := hn c
    rw [hk] at h3 ⊢
    exact Nat.one_le_cast.2 (Nat.one_le_iff_ne_zero.2 (Nat.cast_ne_zero.1 h3))
  have e1 : ∑ c, ξ c = x := by
    rw [h1]
    refine Finset.sum_congr rfl fun c _ => ?_
    rcases h2 c with h | h <;> simp [hξ, h]
  have e2 : ∑ c, t c * ξ c = ∑ c, t c := by
    refine Finset.sum_congr rfl fun c _ => ?_
    rcases h2 c with h | h
    · have : t c = 0 := by simpa [h] using ht c
      simp [this]
    · simp [hξ, h]
  rw [e1, e2]
  have hd : (s - ∑ c, t c) + ((∑ c, t c) - s) ≤ X := (le_self_add.trans le_self_add).trans hX
  have hsum : ∑ c, t c ≤ x := by rw [h1]; exact Finset.sum_le_sum fun c _ => ht c
  obtain ⟨k, rfl⟩ := hx
  rcases Nat.eq_zero_or_pos k with h0 | h0
  · have hs0 : s = 0 := by simpa [h0] using hs
    have ht0 : ∑ c, t c = 0 := by simpa [h0] using hsum
    rw [hs0, ht0]; simp
  · have hk1 : (1 : ℝ≥0∞) ≤ k := by exact_mod_cast h0
    have div : ∀ a b : ℝ≥0∞, a ≤ b + ((s - ∑ c, t c) + ((∑ c, t c) - s)) →
        a / (k : ℝ≥0∞) ≤ b / k + X := fun a b h => by
      have h' : a / (k : ℝ≥0∞) ≤ (b + ((s - ∑ c, t c) + ((∑ c, t c) - s))) / k := by gcongr
      refine h'.trans ?_
      rw [ENNReal.add_div]
      exact add_le_add le_rfl
        ((ENNReal.div_le_of_le_mul (le_mul_of_one_le_right zero_le hk1)).trans hd)
    exact ⟨div _ _ (fraction_le_add_dist _ _).1, div _ _ (fraction_le_add_dist _ _).2⟩

/-- **The conditional fraction against independent boxes, §70.3 [ss:conditional:3].** The pair
`(N, S)` is within `η μ` in mean of the sums of independent pairs `(n_c, T_c)`, the pair means of
the boxes add up to at most `η μ`, and the mean mark of a box with one state is `θ` in every box.
Then the mean of `S / N` is `E S / μ` times `P(N > 0)` up to `8 η μ`: "changes of the expected
fractions conditional on nonemptiness cost at most" `C (s^{-20 d} μ + D') / min(1, μ)`. -/
theorem frac_compare (hN : IsCount P N) (hS : AEMeasurable S P) (hle : ∀ᵐ ω ∂P, S ω ≤ N ω)
    (hμ0 : ∫⁻ ω, N ω ∂P ≠ 0) (hμ : ∫⁻ ω, N ω ∂P ≠ ∞) {n T : ι → Ω → ℝ≥0∞}
    (hi : iIndepFun (fun c ω => (n c ω, T c ω)) P) (hn : ∀ c, IsCount P (n c))
    (hT : ∀ c, AEMeasurable (T c) P) (hTn : ∀ c, ∀ᵐ ω ∂P, T c ω ≤ n c ω) {θ η : ℝ≥0∞} (hθ1 : θ ≤ 1)
    (hθ : ∀ c, ∫⁻ ω in {ω | n c ω = 1}, T c ω ∂P = θ * P {ω | n c ω = 1})
    (h₁ : meanDist P N (fun ω => ∑ c, n c ω) ≤ η * ∫⁻ ω, N ω ∂P)
    (h₂ : meanDist P S (fun ω => ∑ c, T c ω) ≤ η * ∫⁻ ω, N ω ∂P)
    (h₃ : ∑ c, pairMean P (n c) ≤ η * ∫⁻ ω, N ω ∂P) :
    ∫⁻ ω, S ω / N ω ∂P ≤ (∫⁻ ω, S ω ∂P) / (∫⁻ ω, N ω ∂P) * P {ω | N ω ≠ 0} +
        8 * (η * ∫⁻ ω, N ω ∂P) ∧
      (∫⁻ ω, S ω ∂P) / (∫⁻ ω, N ω ∂P) * P {ω | N ω ≠ 0} ≤ ∫⁻ ω, S ω / N ω ∂P +
        8 * (η * ∫⁻ ω, N ω ∂P) := by
  have hP := hi.isProbabilityMeasure
  set μ := ∫⁻ ω, N ω ∂P with hμdef
  set e := η * μ with he
  -- the occupancies and the marks of the boxes with one state
  set ξ : ι → Ω → ℝ≥0∞ := fun c ω => if n c ω = 1 then 1 else 0 with hξ
  set t : ι → Ω → ℝ≥0∞ := fun c ω => T c ω * (if n c ω = 1 then 1 else 0) with ht
  have mξ : ∀ c, AEMeasurable (ξ c) P := fun c =>
    fraction_one_measurable.comp_aemeasurable (hn c).meas
  have mt : ∀ c, AEMeasurable (t c) P := fun c => (hT c).mul (mξ c)
  have mn : AEMeasurable (fun ω => ∑ c, n c ω) P :=
    Finset.aemeasurable_fun_sum _ fun c _ => (hn c).meas
  have mT : AEMeasurable (fun ω => ∑ c, T c ω) P := Finset.aemeasurable_fun_sum _ fun c _ => hT c
  have msξ : AEMeasurable (fun ω => ∑ c, ξ c ω) P := Finset.aemeasurable_fun_sum _ fun c _ => mξ c
  set dS : Ω → ℝ≥0∞ := fun ω => (S ω - ∑ c, T c ω) + ((∑ c, T c ω) - S ω) with hdS
  set dN : Ω → ℝ≥0∞ := fun ω => (N ω - ∑ c, n c ω) + ((∑ c, n c ω) - N ω) with hdN
  set D : Ω → ℝ≥0∞ := fun ω => ∑ c, n c ω * (n c ω - 1) with hD
  have mdS : AEMeasurable dS P := (hS.sub mT).add (mT.sub hS)
  have mdN : AEMeasurable dN P := (hN.meas.sub mn).add (mn.sub hN.meas)
  have mDc : ∀ c, AEMeasurable (fun ω => n c ω * (n c ω - 1)) P := fun c =>
    (hn c).meas.mul ((hn c).meas.sub_const 1)
  have mD : AEMeasurable D P := Finset.aemeasurable_fun_sum _ fun c _ => mDc c
  have bS : ∫⁻ ω, dS ω ∂P ≤ e := h₂
  have bN : ∫⁻ ω, dN ω ∂P ≤ e := h₁
  have bD : ∫⁻ ω, D ω ∂P ≤ e := by
    rw [hD, lintegral_finsetSum' _ fun c _ => mDc c]; exact h₃
  have hall : ∀ᵐ ω ∂P, (∃ k : ℕ, N ω = k) ∧ S ω ≤ N ω ∧ ∀ c, (∃ k : ℕ, n c ω = k) ∧
      T c ω ≤ n c ω := by
    filter_upwards [hN.nat, hle, ae_all_iff.2 fun c => (hn c).nat, ae_all_iff.2 hTn]
      with ω a b c d using ⟨a, b, fun i => ⟨c i, d i⟩⟩
  -- the exact ratio
  have hone : ∀ c, NullMeasurableSet {ω | n c ω = 1} P := fun c =>
    (hn c).meas.nullMeasurable (measurableSet_singleton 1)
  have mND : AEMeasurable (fun ω => dN ω + D ω) P := mdN.add mD
  have mSD : AEMeasurable (fun ω => dS ω + D ω) P := mdS.add mD
  have hocc : ∀ c, ∫⁻ ω, ξ c ω ∂P = P {ω | n c ω = 1} := fun c => by
    rw [← lintegral_indicator_one₀ (hone c)]
    refine lintegral_congr fun ω => ?_
    by_cases h : n c ω = 1 <;> simp [hξ, h, Set.indicator]
  have hmark : ∀ c, ∫⁻ ω, t c ω ∂P = θ * ∫⁻ ω, ξ c ω ∂P := fun c => by
    rw [hocc, ← hθ c, ← lintegral_indicator₀ (hone c)]
    refine lintegral_congr fun ω => ?_
    by_cases h : n c ω = 1 <;> simp [ht, h, Set.indicator]
  have hind : iIndepFun (fun c ω => (ξ c ω, t c ω)) P := by
    have : ∀ _ : ι, Measurable fun p : ℝ≥0∞ × ℝ≥0∞ =>
        ((if p.1 = 1 then 1 else 0 : ℝ≥0∞), p.2 * (if p.1 = 1 then 1 else 0)) := fun _ =>
      (fraction_one_measurable.comp measurable_fst).prodMk
        (measurable_snd.mul (fraction_one_measurable.comp measurable_fst))
    exact hi.comp _ this
  have hratio := indep_ratio hind mξ mt (fun c => ae_of_all _ fun ω => fraction_one_cases _)
    (fun c => (hTn c).mono fun ω h => fraction_mark_le h) hmark
  set p := P {ω | N ω ≠ 0} with hp
  set p' := P {ω | ∑ c, ξ c ω ≠ 0} with hp'
  have hR3 : ∫⁻ ω, (dS ω + dN ω + D ω) ∂P ≤ 3 * e := by
    rw [lintegral_add_right' _ mD, lintegral_add_right' _ mdN]
    calc _ ≤ e + e + e := add_le_add (add_le_add bS bN) bD
      _ = _ := by ring
  have mX : AEMeasurable (fun ω => dS ω + dN ω + D ω) P := (mdS.add mdN).add mD
  have hpt : ∀ᵐ ω ∂P,
      S ω / N ω ≤ (∑ c, t c ω) / (∑ c, ξ c ω) + (dS ω + dN ω + D ω) ∧
        (∑ c, t c ω) / (∑ c, ξ c ω) ≤ S ω / N ω + (dS ω + dN ω + D ω) := by
    filter_upwards [hall] with ω ⟨h1, h2, h3⟩
    exact fraction_point (t := fun c => T c ω) (ξ := fun c => ξ c ω) h1 (fun c => (h3 c).1) h2
      (fun c => (h3 c).2) (fun _ => rfl) le_rfl
  have a1 : ∫⁻ ω, S ω / N ω ∂P ≤ θ * p' + 3 * e := by
    rw [← hratio]
    calc _ ≤ ∫⁻ ω, (((∑ c, t c ω) / ∑ c, ξ c ω) + (dS ω + dN ω + D ω)) ∂P :=
          lintegral_mono_ae (hpt.mono fun ω h => h.1)
      _ ≤ _ := by rw [lintegral_add_right' _ mX]; gcongr
  have a2 : θ * p' ≤ ∫⁻ ω, S ω / N ω ∂P + 3 * e := by
    rw [← hratio]
    calc _ ≤ ∫⁻ ω, ((S ω / N ω) + (dS ω + dN ω + D ω)) ∂P :=
          lintegral_mono_ae (hpt.mono fun ω h => h.2)
      _ ≤ _ := by rw [lintegral_add_right' _ mX]; gcongr
  -- the two probabilities
  have sn : ∀ ω, (∀ c, ∃ k : ℕ, n c ω = k) → (∑ c, n c ω) ≤ (∑ c, ξ c ω) + D ω := fun ω h => by
    rw [hD, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun c _ => (fraction_one_state (h c) le_rfl).1
  have sξ : ∀ ω, ∑ c, ξ c ω ≤ ∑ c, n c ω := fun ω =>
    Finset.sum_le_sum fun c _ => fraction_one_le _
  have hset : ∀ {f : Ω → ℝ≥0∞}, AEMeasurable f P → NullMeasurableSet {ω | f ω ≠ 0} P := fun h =>
    h.nullMeasurable (measurableSet_singleton 0).compl
  have ind : ∀ {f g : Ω → ℝ≥0∞}, AEMeasurable f P → AEMeasurable g P →
      (∀ᵐ ω ∂P, f ω ≠ 0 → g ω ≠ 0 ∨ 1 ≤ dN ω + D ω) →
        P {ω | f ω ≠ 0} ≤ P {ω | g ω ≠ 0} + 2 * e := by
    intro f g mf mg h
    rw [← lintegral_indicator_one₀ (hset mf), ← lintegral_indicator_one₀ (hset mg)]
    calc _ ≤ ∫⁻ ω, ({ω | g ω ≠ 0}.indicator 1 ω + (dN ω + D ω)) ∂P := by
          refine lintegral_mono_ae ?_
          filter_upwards [h] with ω h
          by_cases h1 : f ω = 0
          · simp [Set.indicator, h1]
          · rw [Set.indicator_of_mem (by exact h1)]
            rcases h h1 with h2 | h2
            · rw [Set.indicator_of_mem (by exact h2)]; exact le_self_add
            · exact h2.trans le_add_self
      _ ≤ _ := by
          rw [lintegral_add_right' _ mND, lintegral_add_right' _ mD]
          gcongr
          calc _ ≤ e + e := add_le_add bN bD
            _ = _ := (two_mul _).symm
  have b1 : p ≤ p' + 2 * e := by
    refine ind hN.meas msξ ?_
    filter_upwards [hall] with ω ⟨h1, h2, h3⟩ h0
    by_cases h4 : ∑ c, ξ c ω = 0
    · right
      by_cases h5 : N ω = ∑ c, n c ω
      · have h6 := sn ω fun c => (h3 c).1
        rw [h4, zero_add, ← h5] at h6
        obtain ⟨k, hk⟩ := h1
        have : 1 ≤ N ω := by
          rw [hk] at h0 ⊢
          exact Nat.one_le_cast.2 (Nat.one_le_iff_ne_zero.2 (Nat.cast_ne_zero.1 h0))
        exact this.trans (h6.trans le_add_self)
      · exact (fraction_one_le_dist h1 (fraction_sum_nat fun c => (h3 c).1) h5).trans le_self_add
    · exact Or.inl h4
  have b2 : p' ≤ p + 2 * e := by
    refine ind msξ hN.meas ?_
    filter_upwards [hall] with ω ⟨h1, h2, h3⟩ h0
    by_cases h5 : N ω = ∑ c, n c ω
    · left
      rw [h5]
      exact fun h => h0 (le_antisymm (h ▸ sξ ω) zero_le)
    · right
      exact (fraction_one_le_dist h1 (fraction_sum_nat fun c => (h3 c).1) h5).trans le_self_add
  -- the two means
  have eM : ∫⁻ ω, ∑ c, t c ω ∂P = θ * ∫⁻ ω, ∑ c, ξ c ω ∂P := by
    rw [lintegral_finsetSum' _ fun c _ => mt c, lintegral_finsetSum' _ fun c _ => mξ c,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun c _ => hmark c
  have c1 : μ ≤ ∫⁻ ω, ∑ c, ξ c ω ∂P + 2 * e := by
    calc μ ≤ ∫⁻ ω, ((∑ c, ξ c ω) + (dN ω + D ω)) ∂P := by
          refine lintegral_mono_ae ?_
          filter_upwards [hall] with ω ⟨h1, h2, h3⟩
          calc N ω ≤ (∑ c, n c ω) + dN ω := (fraction_le_add_dist _ _).1
            _ ≤ (∑ c, ξ c ω) + D ω + dN ω := by gcongr; exact sn ω fun c => (h3 c).1
            _ = _ := by ring
      _ ≤ _ := by
          rw [lintegral_add_right' _ mND, lintegral_add_right' _ mD]
          gcongr
          calc _ ≤ e + e := add_le_add bN bD
            _ = _ := (two_mul _).symm
  have c2 : ∫⁻ ω, ∑ c, ξ c ω ∂P ≤ μ + e := by
    calc _ ≤ ∫⁻ ω, (N ω + dN ω) ∂P :=
          lintegral_mono fun ω => (sξ ω).trans (fraction_le_add_dist _ _).2
      _ ≤ _ := by rw [lintegral_add_right' _ mdN]; gcongr
  set m := ∫⁻ ω, S ω ∂P with hm
  have c3 : m ≤ ∫⁻ ω, ∑ c, t c ω ∂P + 2 * e := by
    calc m ≤ ∫⁻ ω, ((∑ c, t c ω) + (dS ω + D ω)) ∂P := by
          refine lintegral_mono_ae ?_
          filter_upwards [hall] with ω ⟨h1, h2, h3⟩
          calc S ω ≤ (∑ c, T c ω) + dS ω := (fraction_le_add_dist _ _).1
            _ ≤ (∑ c, t c ω) + D ω + dS ω := by
                gcongr
                rw [hD, ← Finset.sum_add_distrib]
                exact Finset.sum_le_sum fun c _ => (fraction_one_state (h3 c).1 (h3 c).2).2
            _ = _ := by ring
      _ ≤ _ := by
          rw [lintegral_add_right' _ mSD, lintegral_add_right' _ mD]
          gcongr
          calc _ ≤ e + e := add_le_add bS bD
            _ = _ := (two_mul _).symm
  have c4 : ∫⁻ ω, ∑ c, t c ω ∂P ≤ m + e := by
    calc _ ≤ ∫⁻ ω, (S ω + dS ω) ∂P := by
          refine lintegral_mono fun ω => ?_
          refine le_trans ?_ (fraction_le_add_dist (S ω) (∑ c, T c ω)).2
          refine Finset.sum_le_sum fun c _ => ?_
          exact mul_le_of_le_one_right zero_le
            ((fraction_one_cases _).elim (fun h => h.le.trans zero_le_one) fun h => h.le)
      _ ≤ _ := by rw [lintegral_add_right' _ mdS]; gcongr
  have d1 : m ≤ θ * μ + 3 * e := by
    calc m ≤ θ * ∫⁻ ω, ∑ c, ξ c ω ∂P + 2 * e := eM ▸ c3
      _ ≤ θ * (μ + e) + 2 * e := by gcongr
      _ = θ * μ + θ * e + 2 * e := by ring
      _ ≤ θ * μ + 1 * e + 2 * e := by gcongr
      _ = _ := by ring
  have d2 : θ * μ ≤ m + 3 * e := by
    calc θ * μ ≤ θ * (∫⁻ ω, ∑ c, ξ c ω ∂P + 2 * e) := by gcongr
      _ = ∫⁻ ω, ∑ c, t c ω ∂P + θ * (2 * e) := by rw [mul_add, eM]
      _ ≤ (m + e) + 1 * (2 * e) := by gcongr
      _ = _ := by ring
  have hpμ : p ≤ μ := (count_prob hN).1
  have q1 : p / μ ≤ 1 := fraction_div_le_one hpμ
  have q2 : θ * μ * (p / μ) = θ * p := by
    rw [mul_assoc, ENNReal.mul_div_cancel hμ0 hμ]
  have q3 : m * (p / μ) = m / μ * p := by simp only [ENNReal.div_eq_inv_mul]; ring
  constructor
  · calc _ ≤ θ * p' + 3 * e := a1
      _ ≤ θ * (p + 2 * e) + 3 * e := by gcongr
      _ = θ * μ * (p / μ) + θ * (2 * e) + 3 * e := by rw [q2]; ring
      _ ≤ (m + 3 * e) * (p / μ) + 1 * (2 * e) + 3 * e := by gcongr
      _ = m / μ * p + 3 * e * (p / μ) + 5 * e := by rw [add_mul, q3]; ring
      _ ≤ m / μ * p + 3 * e * 1 + 5 * e := by gcongr
      _ = _ := by ring
  · calc m / μ * p = m * (p / μ) := q3.symm
      _ ≤ (θ * μ + 3 * e) * (p / μ) := by gcongr
      _ = θ * p + 3 * e * (p / μ) := by rw [add_mul, q2]
      _ ≤ θ * (p' + 2 * e) + 3 * e * 1 := by gcongr
      _ = θ * p' + θ * (2 * e) + 3 * e := by ring
      _ ≤ (∫⁻ ω, S ω / N ω ∂P + 3 * e) + 1 * (2 * e) + 3 * e := by gcongr
      _ = _ := by ring

/-- "Thus for `μ ≥ s^d` (70.1) [disp:conditional:1] holds for all bounded marks, by bounding the
probability of zero and the effect of the random denominator by this absolute deviation",
§70.3 [ss:conditional:3]; the first bound is `P(N = 0) ≤ η`. -/
theorem frac_deviation [IsProbabilityMeasure P] (hN : IsCount P N) (hS : AEMeasurable S P)
    (hle : ∀ᵐ ω ∂P, S ω ≤ N ω) (hμ0 : ∫⁻ ω, N ω ∂P ≠ 0) (hμ : ∫⁻ ω, N ω ∂P ≠ ∞) {η : ℝ≥0∞}
    (h : meanDist P N (fun _ => ∫⁻ ω, N ω ∂P) ≤ η * ∫⁻ ω, N ω ∂P) :
    1 ≤ P {ω | N ω ≠ 0} + η ∧
      ∫⁻ ω, S ω / N ω ∂P ≤ (∫⁻ ω, S ω ∂P) / (∫⁻ ω, N ω ∂P) * P {ω | N ω ≠ 0} + 2 * η ∧
      (∫⁻ ω, S ω ∂P) / (∫⁻ ω, N ω ∂P) * P {ω | N ω ≠ 0} ≤ ∫⁻ ω, S ω / N ω ∂P + 2 * η := by
  set μ := ∫⁻ ω, N ω ∂P with hμdef
  set m := ∫⁻ ω, S ω ∂P with hm
  set p := P {ω | N ω ≠ 0} with hp
  have mD : AEMeasurable (fun ω => (N ω - μ) + (μ - N ω)) P :=
    (hN.meas.sub_const _).add (aemeasurable_const.sub hN.meas)
  have hms : NullMeasurableSet {ω | N ω ≠ 0} P :=
    hN.meas.nullMeasurable (measurableSet_singleton 0).compl
  have h' : ∫⁻ ω, ((N ω - μ) + (μ - N ω)) / μ ∂P ≤ η := by
    simp_rw [ENNReal.div_eq_inv_mul]
    rw [lintegral_const_mul'' _ mD]
    calc _ ≤ μ⁻¹ * (η * μ) := by gcongr; exact h
      _ = η := by rw [mul_comm η, ← mul_assoc, ENNReal.inv_mul_cancel hμ0 hμ, one_mul]
  have mD' : AEMeasurable (fun ω => ((N ω - μ) + (μ - N ω)) / μ) P := mD.div_const _
  have hz : ∀ᵐ ω ∂P, (∃ k : ℕ, N ω = k) ∧ S ω ≤ N ω := hN.nat.and hle
  have k1 : P {ω | N ω = 0} ≤ η := by
    refine le_trans ?_ h'
    have : {ω | N ω = 0} = {ω | N ω ≠ 0}ᶜ := by ext ω; simp
    rw [this, ← lintegral_indicator_one₀ hms.compl]
    refine lintegral_mono fun ω => ?_
    by_cases h1 : N ω = 0
    · rw [Set.indicator_of_mem (by simpa using h1), h1]
      simp [ENNReal.div_self hμ0 hμ]
    · rw [Set.indicator_of_notMem (by simpa using h1)]; exact zero_le
  have k2 : 1 ≤ p + η := by
    have h1 : P {ω | N ω ≠ 0} + P {ω | N ω ≠ 0}ᶜ = 1 := by
      rw [measure_add_measure_compl₀ hms, measure_univ]
    have h2 : {ω | N ω ≠ 0}ᶜ = {ω | N ω = 0} := by ext ω; simp
    rw [← h1, h2]
    gcongr
  have k3 : ∫⁻ ω, S ω / N ω ∂P ≤ m / μ + η := by
    calc _ ≤ ∫⁻ ω, (S ω / μ + ((N ω - μ) + (μ - N ω)) / μ) ∂P := by
          refine lintegral_mono_ae ?_
          filter_upwards [hz] with ω ⟨⟨k, hk⟩, h2⟩
          have hNt : N ω ≠ ∞ := by rw [hk]; exact ENNReal.natCast_ne_top k
          by_cases h0 : N ω = 0
          · have : S ω = 0 := by simpa [h0] using h2
            simp [this]
          calc S ω / N ω = S ω / N ω * μ / μ := (ENNReal.mul_div_cancel_right hμ0 hμ).symm
            _ ≤ S ω / N ω * (N ω + ((N ω - μ) + (μ - N ω))) / μ := by
                gcongr; exact (fraction_le_add_dist _ _).2
            _ = S ω / μ + S ω / N ω * ((N ω - μ) + (μ - N ω)) / μ := by
                rw [mul_add, ENNReal.div_mul_cancel h0 hNt, ENNReal.add_div]
            _ ≤ S ω / μ + 1 * ((N ω - μ) + (μ - N ω)) / μ := by
                gcongr; exact fraction_div_le_one h2
            _ = _ := by rw [one_mul]
      _ ≤ _ := by
          rw [lintegral_add_right' _ mD']
          gcongr
          simp_rw [ENNReal.div_eq_inv_mul]
          rw [lintegral_const_mul'' _ hS]
  have k4 : m / μ ≤ ∫⁻ ω, S ω / N ω ∂P + η := by
    have e : m / μ = ∫⁻ ω, S ω / μ ∂P := by
      simp_rw [ENNReal.div_eq_inv_mul]
      rw [lintegral_const_mul'' _ hS]
    rw [e]
    calc _ ≤ ∫⁻ ω, (S ω / N ω + ((N ω - μ) + (μ - N ω)) / μ) ∂P := by
          refine lintegral_mono_ae ?_
          filter_upwards [hz] with ω ⟨⟨k, hk⟩, h2⟩
          have hNt : N ω ≠ ∞ := by rw [hk]; exact ENNReal.natCast_ne_top k
          by_cases h0 : N ω = 0
          · have : S ω = 0 := by simpa [h0] using h2
            simp [this]
          calc S ω / μ = S ω / N ω * N ω / μ := by rw [ENNReal.div_mul_cancel h0 hNt]
            _ ≤ S ω / N ω * (μ + ((N ω - μ) + (μ - N ω))) / μ := by
                gcongr; exact (fraction_le_add_dist _ _).1
            _ = S ω / N ω + S ω / N ω * ((N ω - μ) + (μ - N ω)) / μ := by
                rw [mul_add, ENNReal.add_div, ENNReal.mul_div_cancel_right hμ0 hμ]
            _ ≤ S ω / N ω + 1 * ((N ω - μ) + (μ - N ω)) / μ := by
                gcongr; exact fraction_div_le_one h2
            _ = _ := by rw [one_mul]
      _ ≤ _ := by rw [lintegral_add_right' _ mD']; gcongr
  have k5 : m / μ ≤ 1 := fraction_div_le_one (lintegral_mono_ae hle)
  refine ⟨k2, ?_, ?_⟩
  · calc _ ≤ m / μ * 1 + η := by rw [mul_one]; exact k3
      _ ≤ m / μ * (p + η) + η := by gcongr
      _ = m / μ * p + m / μ * η + η := by ring
      _ ≤ m / μ * p + 1 * η + η := by gcongr
      _ = _ := by ring
  · calc m / μ * p ≤ m / μ * 1 := by gcongr; exact prob_le_one
      _ ≤ ∫⁻ ω, S ω / N ω ∂P + η := by rw [mul_one]; exact k4
      _ ≤ _ := by gcongr; rw [two_mul]; exact le_self_add

/-- "For all `μ`, the probability of at least one state is `≥ c min(1, μ)`. For bounded `μ` use the
second moment of `N'` and subtract the probability of any mismatch", §70.3 [ss:conditional:3], with
`c = 1/4`. -/
theorem nonempty_ge (hN : IsCount P N) {n : ι → Ω → ℝ≥0∞} (hi : iIndepFun n P)
    (hn : ∀ c, IsCount P (n c)) {m η : ℝ} (hm : 0 < m) (hμ : ∫⁻ ω, N ω ∂P = ENNReal.ofReal m)
    (hη : 0 ≤ η) (hηm : η * max 1 m ≤ 1 / 8)
    (h₁ : meanDist P N (fun ω => ∑ c, n c ω) ≤ ENNReal.ofReal (η * m))
    (h₃ : ∑ c, pairMean P (n c) ≤ ENNReal.ofReal (η * m)) :
    ENNReal.ofReal (min 1 m / 4) ≤ P {ω | N ω ≠ 0} := by
  have hP := hi.isProbabilityMeasure
  have hη1 : η ≤ 1 / 8 := by nlinarith [le_max_left 1 m]
  have mn : AEMeasurable (fun ω => ∑ c, n c ω) P :=
    Finset.aemeasurable_fun_sum _ fun c _ => (hn c).meas
  set dN : Ω → ℝ≥0∞ := fun ω => (N ω - ∑ c, n c ω) + ((∑ c, n c ω) - N ω) with hdN
  have mdN : AEMeasurable dN P := (hN.meas.sub mn).add (mn.sub hN.meas)
  have hs : ∫⁻ ω, ∑ c, n c ω ∂P = ∑ c, ∫⁻ ω, n c ω ∂P :=
    lintegral_finsetSum' _ fun c _ => (hn c).meas
  have a1 : ENNReal.ofReal m ≤ ∑ c, ∫⁻ ω, n c ω ∂P + ENNReal.ofReal (η * m) := by
    rw [← hμ, ← hs]
    calc _ ≤ ∫⁻ ω, ((∑ c, n c ω) + dN ω) ∂P :=
          lintegral_mono fun ω => (fraction_le_add_dist _ _).1
      _ ≤ _ := by rw [lintegral_add_right' _ mdN]; gcongr; exact h₁
  have a2 : ∑ c, ∫⁻ ω, n c ω ∂P ≤ ENNReal.ofReal m + ENNReal.ofReal (η * m) := by
    rw [← hμ, ← hs]
    calc _ ≤ ∫⁻ ω, (N ω + dN ω) ∂P := lintegral_mono fun ω => (fraction_le_add_dist _ _).2
      _ ≤ _ := by rw [lintegral_add_right' _ mdN]; gcongr; exact h₁
  have hf : ∑ c, ∫⁻ ω, n c ω ∂P ≠ ∞ := ne_top_of_le_ne_top (by finiteness) a2
  have hf' : ∀ c, ∫⁻ ω, n c ω ∂P ≠ ∞ := fun c h => hf (ENNReal.sum_eq_top.2 ⟨c, by simp, h⟩)
  have key := indep_nonempty hi hn hf' (x := m / 2) (by
    have h1 : 2 * ENNReal.ofReal (m / 2) = ENNReal.ofReal m := by
      rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num),
        show (2 : ℝ) * (m / 2) = m by ring]
    rw [h1]
    obtain ⟨x, hx0, hx⟩ : ∃ x : ℝ, 0 ≤ x ∧ ∑ c, ∫⁻ ω, n c ω ∂P = ENNReal.ofReal x :=
      ⟨_, ENNReal.toReal_nonneg, (ENNReal.ofReal_toReal hf).symm⟩
    rw [hx, ← ENNReal.ofReal_add hx0 (by positivity),
      ENNReal.ofReal_le_ofReal_iff (by positivity)] at a1
    rw [hx]
    calc _ ≤ ENNReal.ofReal m + ENNReal.ofReal (η * m) := by gcongr
      _ = ENNReal.ofReal (m + η * m) := (ENNReal.ofReal_add hm.le (by positivity)).symm
      _ ≤ ENNReal.ofReal (2 * x) := ENNReal.ofReal_le_ofReal (by nlinarith)
      _ = _ := by rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat])
  have b1 : P {ω | ∑ c, n c ω ≠ 0} ≤ P {ω | N ω ≠ 0} + ENNReal.ofReal (η * m) := by
    have hset : ∀ {f : Ω → ℝ≥0∞}, AEMeasurable f P → NullMeasurableSet {ω | f ω ≠ 0} P := fun h =>
      h.nullMeasurable (measurableSet_singleton 0).compl
    rw [← lintegral_indicator_one₀ (hset hN.meas), ← lintegral_indicator_one₀ (hset mn)]
    calc _ ≤ ∫⁻ ω, ({ω | N ω ≠ 0}.indicator 1 ω + dN ω) ∂P := by
          refine lintegral_mono_ae ?_
          filter_upwards [hN.nat, ae_all_iff.2 fun c => (hn c).nat] with ω h1 h3
          by_cases h2 : ∑ c, n c ω = 0
          · rw [Set.indicator_of_notMem (by simpa using Finset.sum_eq_zero_iff.1 h2)]
            exact zero_le
          rw [Set.indicator_of_mem (by exact h2)]
          by_cases h4 : N ω = 0
          · refine le_trans ?_ le_add_self
            exact fraction_one_le_dist h1 (fraction_sum_nat h3)
              (by rw [h4]; exact fun h => h2 h.symm)
          · rw [Set.indicator_of_mem (by exact h4)]; exact le_self_add
      _ ≤ _ := by rw [lintegral_add_right' _ mdN]; gcongr; exact h₁
  obtain ⟨y, hy0, hy⟩ : ∃ y : ℝ, 0 ≤ y ∧ P {ω | N ω ≠ 0} = ENNReal.ofReal y :=
    ⟨_, ENNReal.toReal_nonneg, (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm⟩
  have c1 := key.trans b1
  rw [hy, ← ENNReal.ofReal_add hy0 (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at c1
  rw [hy]
  refine ENNReal.ofReal_le_ofReal ?_
  have c2 : η * m ≤ min 1 m / 8 := by
    have : max 1 m * min 1 m = m := by rw [max_mul_min, one_mul]
    calc η * m = η * max 1 m * min 1 m := by rw [mul_assoc, this]
      _ ≤ 1 / 8 * min 1 m := by gcongr
      _ = _ := by ring
  have c3 : 3 / 8 * min 1 m ≤ 1 - Real.exp (-(m / 2)) := by
    have e0 : ∀ y : ℝ, 0 ≤ y → y ≤ 1 → 3 / 8 * y ≤ 1 - Real.exp (-(y / 2)) := fun y h0 h1 => by
      have h2 := Real.quadratic_le_exp_of_nonneg (show 0 ≤ y / 2 by positivity)
      have h3 : Real.exp (-(y / 2)) * Real.exp (y / 2) = 1 := by rw [← Real.exp_add]; simp
      have h4 := Real.exp_pos (-(y / 2))
      have h5 : Real.exp (-(y / 2)) * (1 + y / 2 + (y / 2) ^ 2 / 2) ≤ 1 :=
        (mul_le_mul_of_nonneg_left h2 h4.le).trans h3.le
      have h6 : 1 ≤ (1 - 3 / 8 * y) * (1 + y / 2 + (y / 2) ^ 2 / 2) := by nlinarith
      by_contra h7
      push Not at h7
      nlinarith [show 0 < 1 + y / 2 + (y / 2) ^ 2 / 2 by positivity]
    rcases le_total m 1 with h | h
    · rw [min_eq_right h]; exact e0 m hm.le h
    · rw [min_eq_left h]
      refine (e0 1 zero_le_one le_rfl).trans ?_
      have : Real.exp (-(m / 2)) ≤ Real.exp (-(1 / 2)) := Real.exp_le_exp.2 (by linarith)
      linarith
  linarith

/-- **The two bounds of the conditional fraction, (70.2) [disp:conditional:2] and
§70.5 [ss:conditional:5].** With `P(N > 0) ≥ min(1, μ) / 4` and, for `μ ≥ 1`, the deviation
`C (μ^{-1/2} + σ)`, the mean of `S / N` given `N > 0` is at most `4 δ max(1, μ)` and at most
`(5 + 8 C)(δ^{1/3} + σ)`: "by splitting at `μ = δ^{-2/3}`". Here `m` is the number `μ`. -/
theorem frac_two (hN : IsCount P N) (hle : ∀ᵐ ω ∂P, S ω ≤ N ω) {m δ C σ : ℝ} (hm : 0 < m)
    (hδ : 0 ≤ δ) (hC : 0 ≤ C) (hσ : 0 ≤ σ) (hd : ∫⁻ ω, S ω ∂P ≤ ENNReal.ofReal (δ * m))
    (hp : ENNReal.ofReal (min 1 m / 4) ≤ P {ω | N ω ≠ 0})
    (hdev : 1 ≤ m → ∫⁻ ω, S ω / N ω ∂P ≤ ENNReal.ofReal δ * P {ω | N ω ≠ 0} +
      2 * ENNReal.ofReal (C * (m ^ (-(1 / 2) : ℝ) + σ))) :
    ∫⁻ ω, S ω / N ω ∂P ≤ ENNReal.ofReal (4 * δ * max 1 m) * P {ω | N ω ≠ 0} ∧
      ∫⁻ ω, S ω / N ω ∂P ≤ ENNReal.ofReal ((5 + 8 * C) * (δ ^ (1 / 3 : ℝ) + σ)) *
        P {ω | N ω ≠ 0} := by
  set p := P {ω | N ω ≠ 0} with hpdef
  have a0 : ∫⁻ ω, S ω / N ω ∂P ≤ ENNReal.ofReal (δ * m) := by
    refine le_trans (lintegral_mono_ae ?_) hd
    filter_upwards [hN.nat, hle] with ω ⟨k, hk⟩ h2
    rcases Nat.eq_zero_or_pos k with h | h
    · have : S ω = 0 := by simpa [hk, h] using h2
      simp [this]
    · exact ENNReal.div_le_of_le_mul (le_mul_of_one_le_right zero_le (by
        rw [hk]; exact_mod_cast h))
  have a1 : ∫⁻ ω, S ω / N ω ∂P ≤ ENNReal.ofReal (4 * δ * max 1 m) * p := by
    refine a0.trans ?_
    calc ENNReal.ofReal (δ * m) = ENNReal.ofReal (4 * δ * max 1 m) *
          ENNReal.ofReal (min 1 m / 4) := by
          have : max 1 m * min 1 m = m := by rw [max_mul_min, one_mul]
          have e : δ * m = 4 * δ * max 1 m * (min 1 m / 4) := by
            calc δ * m = δ * (max 1 m * min 1 m) := by rw [this]
              _ = _ := by ring
          rw [← ENNReal.ofReal_mul (by positivity), ← e]
      _ ≤ _ := by gcongr
  refine ⟨a1, ?_⟩
  have hδ3 : 0 ≤ δ ^ (1 / 3 : ℝ) := by positivity
  rcases le_or_gt 1 δ with h1 | h1
  · -- the case `δ ≥ 1`
    have b : ∫⁻ ω, S ω / N ω ∂P ≤ p := by
      have hms : NullMeasurableSet {ω | N ω ≠ 0} P :=
        hN.meas.nullMeasurable (measurableSet_singleton 0).compl
      rw [hpdef, ← lintegral_indicator_one₀ hms]
      refine lintegral_mono_ae ?_
      filter_upwards [hle] with ω h2
      by_cases h : N ω = 0
      · have : S ω = 0 := by simpa [h] using h2
        simp [this]
      · rw [Set.indicator_of_mem (by exact h)]; exact fraction_div_le_one h2
    refine b.trans (le_mul_of_one_le_left zero_le (ENNReal.one_le_ofReal.2 ?_))
    have : 1 ≤ δ ^ (1 / 3 : ℝ) := Real.one_le_rpow h1 (by norm_num)
    nlinarith
  have hδd : δ ≤ δ ^ (1 / 3 : ℝ) := by
    rcases hδ.eq_or_lt with h0 | h0
    · rw [← h0]; positivity
    · calc δ = δ ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge h0 h1.le (by norm_num)
  by_cases hs : max 1 m * δ ≤ δ ^ (1 / 3 : ℝ)
  · refine a1.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl)
    calc 4 * δ * max 1 m = 4 * (max 1 m * δ) := by ring
      _ ≤ 4 * δ ^ (1 / 3 : ℝ) := by gcongr
      _ ≤ _ := by nlinarith [mul_nonneg hC hδ3, mul_nonneg hC hσ]
  · push Not at hs
    have hδ0 : 0 < δ := by
      rcases hδ.eq_or_lt with h0 | h0
      · rw [← h0] at hs; simp at hs
      · exact h0
    have hm1 : 1 ≤ m := by
      by_contra h
      rw [max_eq_left (not_le.1 h).le, one_mul] at hs
      linarith
    rw [max_eq_right hm1] at hs
    have c1 : m ^ (-(1 / 2) : ℝ) ≤ δ ^ (1 / 3 : ℝ) := by
      have h2 : δ ^ (-(2 / 3) : ℝ) ≤ m := by
        have : δ ^ (1 / 3 : ℝ) = δ ^ (-(2 / 3) : ℝ) * δ := by
          nth_rw 3 [← Real.rpow_one δ]
          rw [← Real.rpow_add hδ0]; norm_num
        rw [this] at hs
        exact (lt_of_mul_lt_mul_right hs hδ).le
      calc m ^ (-(1 / 2) : ℝ) ≤ (δ ^ (-(2 / 3) : ℝ)) ^ (-(1 / 2) : ℝ) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) h2 (by norm_num)
        _ = _ := by rw [← Real.rpow_mul hδ]; norm_num
    have c2 : (1 : ℝ≥0∞) ≤ 4 * p := by
      rw [min_eq_left hm1] at hp
      calc (1 : ℝ≥0∞) = 4 * ENNReal.ofReal (1 / 4) := by
            rw [← ENNReal.ofReal_ofNat 4, ← ENNReal.ofReal_mul (by norm_num)]; norm_num
        _ ≤ _ := by gcongr
    calc _ ≤ ENNReal.ofReal δ * p + 2 * ENNReal.ofReal (C * (m ^ (-(1 / 2) : ℝ) + σ)) * 1 := by
          rw [mul_one]; exact hdev hm1
      _ ≤ ENNReal.ofReal δ * p + 2 * ENNReal.ofReal (C * (m ^ (-(1 / 2) : ℝ) + σ)) * (4 * p) := by
          gcongr
      _ = (ENNReal.ofReal δ + 8 * ENNReal.ofReal (C * (m ^ (-(1 / 2) : ℝ) + σ))) * p := by ring
      _ = ENNReal.ofReal (δ + 8 * (C * (m ^ (-(1 / 2) : ℝ) + σ))) * p := by
          rw [ENNReal.ofReal_add hδ (by positivity), ENNReal.ofReal_mul (p := 8) (by norm_num),
            ENNReal.ofReal_ofNat]
      _ ≤ _ := by
          gcongr
          have : C * (m ^ (-(1 / 2) : ℝ) + σ) ≤ C * (δ ^ (1 / 3 : ℝ) + σ) := by gcongr
          nlinarith

/-- The power of §70.5 [ss:conditional:5]: if `s ≤ δ^{-1/6}`, "use the first bound to obtain
`C δ^{1/2}`. Otherwise use the second to obtain `C (δ^{1/3} + δ^{d/6})`." So `α = d / 6`. -/
theorem power_row {s d δ m C : ℝ} (hs : 1 ≤ s) (hd : 0 < d) (hd' : d ≤ 1) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1)
    (hm : m ≤ s ^ 3) (hC : 0 ≤ C) :
    min (4 * δ * max 1 m) (C * (δ ^ (1 / 3 : ℝ) + s ^ (-d))) ≤ (4 + 2 * C) * δ ^ (d / 6) := by
  rcases hδ.eq_or_lt with h0 | h0
  · subst h0
    refine (min_le_left _ _).trans ?_
    rw [mul_zero, zero_mul]; positivity
  have hs0 : 0 < s := by linarith
  have pw : ∀ a : ℝ, d / 6 ≤ a → δ ^ a ≤ δ ^ (d / 6) := fun a ha =>
    Real.rpow_le_rpow_of_exponent_ge h0 hδ' ha
  have q : 0 ≤ δ ^ (d / 6) := by positivity
  by_cases h : s ≤ δ ^ (-(1 / 6) : ℝ)
  · refine (min_le_left _ _).trans ?_
    have h1 : max 1 m ≤ δ ^ (-(1 / 2) : ℝ) := by
      have h2 : s ^ 3 ≤ δ ^ (-(1 / 2) : ℝ) := by
        calc s ^ 3 ≤ (δ ^ (-(1 / 6) : ℝ)) ^ 3 := by gcongr
          _ = _ := by rw [← Real.rpow_natCast, ← Real.rpow_mul hδ]; norm_num
      exact max_le ((one_le_pow₀ hs).trans h2) (hm.trans h2)
    calc 4 * δ * max 1 m ≤ 4 * δ * δ ^ (-(1 / 2) : ℝ) := by gcongr
      _ = 4 * δ ^ (1 / 2 : ℝ) := by
          rw [mul_assoc]; nth_rw 1 [← Real.rpow_one δ]; rw [← Real.rpow_add h0]; norm_num
      _ ≤ 4 * δ ^ (d / 6) := mul_le_mul_of_nonneg_left (pw (1 / 2) (by linarith)) (by norm_num)
      _ ≤ _ := by nlinarith
  · push Not at h
    refine (min_le_right _ _).trans ?_
    have h1 : s ^ (-d) ≤ δ ^ (d / 6) := by
      calc s ^ (-d) ≤ (δ ^ (-(1 / 6) : ℝ)) ^ (-d) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) h.le (by linarith)
        _ = _ := by rw [← Real.rpow_mul hδ, show -(1 / 6) * -d = d / 6 by ring]
    have h2 := pw (1 / 3) (by linarith)
    nlinarith

end AndersonEdge
