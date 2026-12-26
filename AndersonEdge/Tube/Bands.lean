module

public import AndersonEdge.Form.Counter
public import AndersonEdge.Tube.Defs
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Counts of the low modes

The dispersion relation on the low modes, the number of frequencies in a band around `μ`, the trace
of `W⁻¹`, and the diagonal correction, §73.1 [tube:fourier] and §73.2 [tube:aux].
-/

@[expose] public section

noncomputable section

namespace AndersonEdge

/-! ### Frequencies -/

/-- `|p|² ≥ 0`, §3.1 [ext:2.1]. -/
private theorem tube_bands_freq_nonneg {n : ℕ} (p : Site n) : 0 ≤ freqSq p := by
  unfold freqSq; positivity

/-- `|p|² ≤ 2 |p|_∞²`, §3.1 [ext:2.1]. -/
private theorem tube_bands_freq_le {n : ℕ} (p : Site n) :
    freqSq p ≤ 2 * (lattice_shell p : ℝ) ^ 2 := by
  unfold lattice_shell freqSq
  have h : ∀ z : ℤ, ((z.natAbs : ℕ) : ℝ) ^ 2 = (z : ℝ) ^ 2 := fun z => by
    rw [Nat.cast_natAbs, Int.cast_abs, sq_abs]
  have h1 : ((p.1.valMinAbs.natAbs : ℕ) : ℝ) ^ 2 ≤
      ((max p.1.valMinAbs.natAbs p.2.valMinAbs.natAbs : ℕ) : ℝ) ^ 2 := by
    gcongr; exact le_max_left _ _
  have h2 : ((p.2.valMinAbs.natAbs : ℕ) : ℝ) ^ 2 ≤
      ((max p.1.valMinAbs.natAbs p.2.valMinAbs.natAbs : ℕ) : ℝ) ^ 2 := by
    gcongr; exact le_max_right _ _
  rw [h] at h1 h2; linarith

/-- `|p|_∞ ≤ n`, §3.1 [ext:2.1]. -/
private theorem tube_bands_shell_le {n : ℕ} [NeZero n] (p : Site n) : lattice_shell p ≤ n :=
  max_le ((ZMod.natAbs_valMinAbs_le p.1).trans (Nat.div_le_self _ _))
    ((ZMod.natAbs_valMinAbs_le p.2).trans (Nat.div_le_self _ _))

/-- `|p|_∞² ≤ |p|²`, §3.1 [ext:2.1]. -/
private theorem tube_bands_shell_sq_le {n : ℕ} (p : Site n) :
    (lattice_shell p : ℝ) ^ 2 ≤ freqSq p := by
  have h : ∀ z : ℤ, ((z.natAbs : ℕ) : ℝ) ^ 2 = (z : ℝ) ^ 2 := fun z => by
    rw [Nat.cast_natAbs, Int.cast_abs, sq_abs]
  unfold lattice_shell freqSq
  rcases max_choice p.1.valMinAbs.natAbs p.2.valMinAbs.natAbs with hm | hm <;> rw [hm, h]
  · linarith [sq_nonneg (p.2.valMinAbs : ℝ)]
  · linarith [sq_nonneg (p.1.valMinAbs : ℝ)]

/-! ### The dispersion relation -/

/-- The expansion of `4 n² sin² (π j / n)` to fourth order in one coordinate,
§73.2 [tube:aux]. -/
private theorem tube_bands_coord {n : ℕ} [NeZero n] (j : ZMod n) :
    0 ≤ 4 * Real.pi ^ 2 * (j.valMinAbs : ℝ) ^ 2 -
        4 * (n : ℝ) ^ 2 * Real.sin (Real.pi * j.val / n) ^ 2 ∧
      4 * Real.pi ^ 2 * (j.valMinAbs : ℝ) ^ 2 -
        4 * (n : ℝ) ^ 2 * Real.sin (Real.pi * j.val / n) ^ 2 ≤
        4 * Real.pi ^ 4 / 3 * ((j.valMinAbs : ℝ) ^ 2) ^ 2 / (n : ℝ) ^ 2 := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have hπ := Real.pi_pos
  have hsin : Real.sin (Real.pi * j.val / n) ^ 2 =
      Real.sin (Real.pi * |(j.valMinAbs : ℝ)| / n) ^ 2 := by
    have h1 : Real.sin (Real.pi * j.val / n) ^ 2 =
        Real.sin (Real.pi * (j.valMinAbs : ℝ) / n) ^ 2 := by
      rw [ZMod.valMinAbs_def_pos]
      split_ifs
      · simp
      · have : Real.pi * (((j.val : ℤ) - (n : ℤ) : ℤ) : ℝ) / n =
            Real.pi * j.val / n - Real.pi := by
          push_cast
          field_simp
        rw [this, Real.sin_sub_pi, neg_sq]
    rw [h1]
    rcases abs_choice (j.valMinAbs : ℝ) with h | h
    · rw [h]
    · rw [h, mul_neg, neg_div, Real.sin_neg, neg_sq]
  have hhalf : |(j.valMinAbs : ℝ)| ≤ n / 2 := by
    have h := ZMod.natAbs_valMinAbs_le j
    have h2 : j.valMinAbs.natAbs * 2 ≤ n := (Nat.le_div_iff_mul_le two_pos).mp h
    have h3 : (j.valMinAbs.natAbs : ℝ) * 2 ≤ n := by exact_mod_cast h2
    rw [Nat.cast_natAbs, Int.cast_abs] at h3
    linarith
  rw [hsin, ← sq_abs (j.valMinAbs : ℝ)]
  set t := |(j.valMinAbs : ℝ)| with ht
  have ht0 : 0 ≤ t := abs_nonneg _
  set x := Real.pi * t / n with hx
  have hx0 : 0 ≤ x := by positivity
  have hxπ : x ≤ Real.pi := by
    rw [hx, div_le_iff₀ hn]
    nlinarith
  have hs0 : 0 ≤ Real.sin x := Real.sin_nonneg_of_nonneg_of_le_pi hx0 hxπ
  have hup : Real.sin x ≤ x := Real.sin_le hx0
  have hlow : x - x ^ 3 / 6 ≤ Real.sin x := Real.sin_ge_sub_cube hx0
  have h1 : 0 ≤ x ^ 2 - Real.sin x ^ 2 := by
    have := pow_le_pow_left₀ hs0 hup 2
    linarith
  have h2 : x ^ 2 - Real.sin x ^ 2 ≤ x ^ 4 / 3 := by
    calc x ^ 2 - Real.sin x ^ 2 = (x - Real.sin x) * (x + Real.sin x) := by ring
      _ ≤ x ^ 3 / 6 * (2 * x) :=
          mul_le_mul (by linarith) (by linarith) (by linarith) (by positivity)
      _ = x ^ 4 / 3 := by ring
  have e1 : 4 * Real.pi ^ 2 * t ^ 2 = 4 * (n : ℝ) ^ 2 * x ^ 2 := by
    rw [hx]; field_simp
  have e2 : 4 * Real.pi ^ 4 / 3 * (t ^ 2) ^ 2 / (n : ℝ) ^ 2 =
      4 * (n : ℝ) ^ 2 * (x ^ 4 / 3) := by
    rw [hx]; field_simp
  rw [e1, e2, ← mul_sub]
  exact ⟨mul_nonneg (by positivity) h1, mul_le_mul_of_nonneg_left h2 (by positivity)⟩

/-- `a(p) = 4π² |p|² + O(|p|⁴ / n²)`, §73.2 [tube:aux]. -/
theorem tube_symbol : ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) [NeZero n] (p : Site n),
    |gridSymbol p - 4 * Real.pi ^ 2 * freqSq p| ≤ C * freqSq p ^ 2 / n ^ 2 := by
  refine ⟨4 * Real.pi ^ 4 / 3, by positivity, fun n _ p => ?_⟩
  have h1 := tube_bands_coord p.1
  have h2 := tube_bands_coord p.2
  have hsum : 4 * Real.pi ^ 2 * freqSq p - gridSymbol p =
      (4 * Real.pi ^ 2 * (p.1.valMinAbs : ℝ) ^ 2 -
          4 * (n : ℝ) ^ 2 * Real.sin (Real.pi * p.1.val / n) ^ 2) +
        (4 * Real.pi ^ 2 * (p.2.valMinAbs : ℝ) ^ 2 -
          4 * (n : ℝ) ^ 2 * Real.sin (Real.pi * p.2.val / n) ^ 2) := by
    unfold freqSq gridSymbol; ring
  have h4 : ((p.1.valMinAbs : ℝ) ^ 2) ^ 2 + ((p.2.valMinAbs : ℝ) ^ 2) ^ 2 ≤ freqSq p ^ 2 := by
    unfold freqSq
    nlinarith [mul_nonneg (sq_nonneg (p.1.valMinAbs : ℝ)) (sq_nonneg (p.2.valMinAbs : ℝ))]
  rw [abs_sub_comm, hsum, abs_of_nonneg (add_nonneg h1.1 h2.1)]
  refine (add_le_add h1.2 h2.2).trans ?_
  rw [← add_div, ← mul_add]
  gcongr

/-- The dispersion error on the low modes is bounded when `N⁴ ≤ n²`, §73.2 [tube:aux]. -/
private theorem tube_bands_symbol_low : ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) [NeZero n] (N : ℕ),
    N ^ 4 ≤ n ^ 2 → ∀ p : Site n, lattice_shell p < N →
      |gridSymbol p - 4 * Real.pi ^ 2 * freqSq p| ≤ C := by
  obtain ⟨C, hC, hs⟩ := tube_symbol
  refine ⟨4 * C, by positivity, fun n _ N hN p hp => (hs n p).trans ?_⟩
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  rw [div_le_iff₀ (by positivity)]
  have h1 : (lattice_shell p : ℝ) ≤ N := by exact_mod_cast hp.le
  have h2 : freqSq p ≤ 2 * (N : ℝ) ^ 2 := (tube_bands_freq_le p).trans (by gcongr)
  have h3 : (N : ℝ) ^ 4 ≤ (n : ℝ) ^ 2 := by exact_mod_cast hN
  have := tube_bands_freq_nonneg p
  calc C * freqSq p ^ 2 ≤ C * (2 * (N : ℝ) ^ 2) ^ 2 := by gcongr
    _ = 4 * C * (N : ℝ) ^ 4 := by ring
    _ ≤ _ := by gcongr

/-! ### The diagonal correction -/

/-- A shell `|p|_∞ = r ≥ 1` has at most `8r` frequencies, §3.1 [ext:2.1]. -/
private theorem tube_bands_shell_card {n : ℕ} [NeZero n] {r : ℕ} (hr : 1 ≤ r) :
    (Finset.univ.filter fun q : Site n => lattice_shell q = r).card ≤ 8 * r := by
  obtain ⟨i, rfl⟩ : ∃ i, r = i + 1 := ⟨r - 1, by omega⟩
  set A := Finset.Icc (-((i : ℤ) + 1)) ((i : ℤ) + 1) with hA
  set B := Finset.Icc (-(i : ℤ)) (i : ℤ) with hB
  have hAc : A.card = 2 * i + 3 := by rw [hA, Int.card_Icc]; omega
  have hBc : B.card = 2 * i + 1 := by rw [hB, Int.card_Icc]; omega
  have hsub : B ×ˢ B ⊆ A ×ˢ A := by
    refine Finset.product_subset_product ?_ ?_ <;>
      exact Finset.Icc_subset_Icc (by omega) (by omega)
  have hmaps : ∀ q ∈ Finset.univ.filter fun q : Site n => lattice_shell q = i + 1,
      (q.1.valMinAbs, q.2.valMinAbs) ∈ (A ×ˢ A) \ (B ×ˢ B) := by
    intro q hq
    have h := (Finset.mem_filter.mp hq).2
    unfold lattice_shell at h
    rw [Finset.mem_sdiff, Finset.mem_product, Finset.mem_product, hA, hB, Finset.mem_Icc,
      Finset.mem_Icc, Finset.mem_Icc, Finset.mem_Icc]
    omega
  have hinj : Set.InjOn (fun q : Site n => (q.1.valMinAbs, q.2.valMinAbs))
      (Finset.univ.filter fun q : Site n => lattice_shell q = i + 1) := by
    intro a _ b _ h
    rw [Prod.mk.injEq] at h
    exact Prod.ext (ZMod.injective_valMinAbs h.1) (ZMod.injective_valMinAbs h.2)
  refine (Finset.card_le_card_of_injOn _ hmaps hinj).trans (le_of_eq ?_)
  rw [Finset.card_sdiff_of_subset hsub, Finset.card_product, Finset.card_product, hAc, hBc]
  have e : (2 * i + 3) * (2 * i + 3) = (2 * i + 1) * (2 * i + 1) + 8 * (i + 1) := by ring
  omega

/-- A sum over frequencies of a function of the shell is at most the sum over shells with the
multiplicity `8r`, §3.1 [ext:2.1]. -/
private theorem tube_bands_shell_sum {n : ℕ} [NeZero n] (S : Finset (Site n)) (M : ℕ)
    (g : ℕ → ℝ) (hg : ∀ r, 0 ≤ g r) (hS : ∀ q ∈ S, lattice_shell q ∈ Finset.Icc 1 M) :
    ∑ q ∈ S, g (lattice_shell q) ≤ ∑ r ∈ Finset.Icc 1 M, 8 * (r : ℝ) * g r := by
  rw [← Finset.sum_fiberwise_of_maps_to' hS g]
  refine Finset.sum_le_sum fun r hr => ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (hg r)
  have h := (Finset.card_le_card (Finset.filter_subset_filter (fun q => lattice_shell q = r)
    (Finset.subset_univ S))).trans (tube_bands_shell_card (n := n) (Finset.mem_Icc.1 hr).1)
  exact_mod_cast h

/-- The sum of `r⁻²` over `1 ≤ r ≤ M` is at most two, §73.1 [tube:fourier]. -/
private theorem tube_bands_inv_sq (M : ℕ) (hM : 1 ≤ M) :
    ∑ r ∈ Finset.Icc 1 M, ((r : ℝ) ^ 2)⁻¹ ≤ 2 := by
  have h := sum_Ioc_inv_sq_le_sub (α := ℝ) (k := 1) (n := M) one_ne_zero hM
  have e : Finset.Icc 1 M = insert 1 (Finset.Ioc 1 M) := by
    ext r
    rw [Finset.mem_insert, Finset.mem_Icc, Finset.mem_Ioc]
    omega
  rw [e, Finset.sum_insert (by simp)]
  have h0 : (0 : ℝ) ≤ (M : ℝ)⁻¹ := by positivity
  simp only [Nat.cast_one, one_pow, inv_one] at h ⊢
  linarith

/-- `0 ≤ d_p ≤ C log(2N)` on the low modes, §73.1 [tube:fourier]. -/
theorem tubeDiag_bounds : ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) [NeZero n] (N : ℕ) (p : Site n),
    lattice_shell p < N → 0 ≤ tubeDiag N p ∧ tubeDiag N p ≤ C * Real.log (2 * N) := by
  refine ⟨3, by norm_num, fun n _ N p hp => ?_⟩
  have hN : 1 ≤ N := by omega
  have hn : 1 ≤ n := Nat.pos_of_ne_zero (NeZero.ne n)
  set t : Site n → ℝ := fun q => (gridSymbol q)⁻¹ -
    if N ≤ lattice_shell q ∧ tubeBand p + 3 ≤ tubeBand q then (1 + gridSymbol q)⁻¹ else 0 with ht
  have hd : tubeDiag N p = ∑ q, t q := by
    rw [tubeDiag, tubeConst, tubeMean, ← Finset.sum_sub_distrib]
  have ha0 : ∀ q : Site n, 0 ≤ gridSymbol q := fun q => by
    linarith [(gridSymbol_bounds q).1, tube_bands_freq_nonneg q]
  have hzero : ∀ q : Site n, lattice_shell q = 0 → t q = 0 := by
    intro q hq
    have h1 := tube_bands_freq_le q
    rw [hq] at h1
    have h2 : freqSq q = 0 :=
      le_antisymm (by simpa using h1) (tube_bands_freq_nonneg q)
    have h3 : gridSymbol q = 0 := by
      have h4 := (gridSymbol_bounds q).2
      rw [h2, mul_zero] at h4
      exact le_antisymm h4 (ha0 q)
    have h5 : ¬(N ≤ lattice_shell q ∧ tubeBand p + 3 ≤ tubeBand q) := fun h => by omega
    simp only [ht, ite_eq_right h5, h3, inv_zero, sub_zero]
  have hlow : ∀ q : Site n, 1 ≤ lattice_shell q →
      16 * (lattice_shell q : ℝ) ^ 2 ≤ gridSymbol q := fun q _ => by
    linarith [(gridSymbol_bounds q).1, tube_bands_shell_sq_le q]
  have hsize : ∀ q : Site n, ¬(N ≤ lattice_shell q ∧ tubeBand p + 3 ≤ tubeBand q) →
      lattice_shell q < 8 * N := by
    intro q hq
    rcases lt_or_ge (lattice_shell q) N with h | h
    · omega
    have h1 : tubeBand q ≤ tubeBand p + 2 := by
      by_contra hcon
      exact hq ⟨h, by omega⟩
    have h2 : lattice_shell q < 2 ^ (tubeBand q + 1) := Nat.lt_pow_succ_log_self one_lt_two _
    have h3 : 2 ^ tubeBand p ≤ N := by
      rcases Nat.eq_zero_or_pos (lattice_shell p) with h0 | h0
      · rw [tubeBand, h0, Nat.log_zero_right, pow_zero]; exact hN
      · exact (Nat.pow_log_le_self 2 h0.ne').trans hp.le
    calc lattice_shell q < 2 ^ (tubeBand q + 1) := h2
      _ ≤ 2 ^ (tubeBand p + 3) := Nat.pow_le_pow_right two_pos (by omega)
      _ = 8 * 2 ^ tubeBand p := by rw [pow_add]; ring
      _ ≤ 8 * N := by omega
  set g₁ : ℕ → ℝ := fun r => (16 * (r : ℝ) ^ 2)⁻¹ with hg₁
  set g₂ : ℕ → ℝ := fun r => ((16 * (r : ℝ) ^ 2) ^ 2)⁻¹ with hg₂
  have hg₁0 : ∀ r, 0 ≤ g₁ r := fun r => by positivity
  have hg₂0 : ∀ r, 0 ≤ g₂ r := fun r => by positivity
  have hpt : ∀ q : Site n, 0 ≤ t q ∧ t q ≤
      (if 1 ≤ lattice_shell q ∧ lattice_shell q < 8 * N then g₁ (lattice_shell q) else 0) +
        (if 1 ≤ lattice_shell q then g₂ (lattice_shell q) else 0) := by
    intro q
    rcases Nat.eq_zero_or_pos (lattice_shell q) with h0 | h0
    · rw [hzero q h0, h0]
      simp
    have hs : (0 : ℝ) < lattice_shell q := by exact_mod_cast h0
    have h16 : 0 < 16 * (lattice_shell q : ℝ) ^ 2 := by positivity
    have ha := hlow q h0
    have hapos : 0 < gridSymbol q := h16.trans_le ha
    rw [ite_eq_left (show 1 ≤ lattice_shell q from h0)]
    by_cases hH : N ≤ lattice_shell q ∧ tubeBand p + 3 ≤ tubeBand q
    · have e : t q = (gridSymbol q * (1 + gridSymbol q))⁻¹ := by
        have h1 : (1 : ℝ) + gridSymbol q ≠ 0 := by positivity
        simp only [ht, ite_eq_left hH]
        field_simp
        ring
      rw [e]
      refine ⟨by positivity, ?_⟩
      have h1 : (gridSymbol q * (1 + gridSymbol q))⁻¹ ≤ g₂ (lattice_shell q) := by
        refine inv_anti₀ (by positivity) ?_
        calc (16 * (lattice_shell q : ℝ) ^ 2) ^ 2 ≤ gridSymbol q ^ 2 :=
              pow_le_pow_left₀ h16.le ha 2
          _ ≤ gridSymbol q * (1 + gridSymbol q) := by nlinarith
      have h2 : 0 ≤ (if 1 ≤ lattice_shell q ∧ lattice_shell q < 8 * N then
          g₁ (lattice_shell q) else 0) := by
        split_ifs
        exacts [hg₁0 _, le_rfl]
      linarith
    · have e : t q = (gridSymbol q)⁻¹ := by simp only [ht, ite_eq_right hH, sub_zero]
      rw [e, ite_eq_left (show 1 ≤ lattice_shell q ∧ lattice_shell q < 8 * N from
        ⟨h0, hsize q hH⟩)]
      refine ⟨by positivity, ?_⟩
      have h1 : (gridSymbol q)⁻¹ ≤ g₁ (lattice_shell q) := inv_anti₀ h16 ha
      linarith [hg₂0 (lattice_shell q)]
  rw [hd]
  refine ⟨Finset.sum_nonneg fun q _ => (hpt q).1, ?_⟩
  refine (Finset.sum_le_sum fun q _ => (hpt q).2).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter]
  have h1 := tube_bands_shell_sum
    (Finset.univ.filter fun q : Site n => 1 ≤ lattice_shell q ∧ lattice_shell q < 8 * N) (8 * N)
    g₁ hg₁0 (fun q hq => by
      have h := (Finset.mem_filter.1 hq).2
      exact Finset.mem_Icc.2 ⟨h.1, h.2.le⟩)
  have h2 := tube_bands_shell_sum (Finset.univ.filter fun q : Site n => 1 ≤ lattice_shell q) n
    g₂ hg₂0 (fun q hq => Finset.mem_Icc.2 ⟨(Finset.mem_filter.1 hq).2, tube_bands_shell_le q⟩)
  have h3 : ∑ r ∈ Finset.Icc 1 (8 * N), 8 * (r : ℝ) * g₁ r ≤
      1 / 2 * (1 + Real.log ((8 * N : ℕ) : ℝ)) := by
    have e : ∑ r ∈ Finset.Icc 1 (8 * N), 8 * (r : ℝ) * g₁ r =
        1 / 2 * ∑ r ∈ Finset.Icc 1 (8 * N), (r : ℝ)⁻¹ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r hr => ?_
      have hr0 : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by have := (Finset.mem_Icc.1 hr).1; omega)
      simp only [hg₁]
      field_simp
      ring
    have e' : ∑ r ∈ Finset.Icc 1 (8 * N), (r : ℝ)⁻¹ = (harmonic (8 * N) : ℝ) := by
      rw [harmonic_eq_sum_Icc]
      push_cast
      rfl
    rw [e, e']
    exact mul_le_mul_of_nonneg_left (harmonic_le_one_add_log _) (by norm_num)
  have h4 : ∑ r ∈ Finset.Icc 1 n, 8 * (r : ℝ) * g₂ r ≤ 1 / 16 := by
    have e : ∀ r ∈ Finset.Icc 1 n, 8 * (r : ℝ) * g₂ r ≤ 1 / 32 * ((r : ℝ) ^ 2)⁻¹ := by
      intro r hr
      have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast (Finset.mem_Icc.1 hr).1
      have hr0 : (0 : ℝ) < r := by linarith
      have e1 : 8 * (r : ℝ) * g₂ r = 1 / 32 * ((r : ℝ) ^ 3)⁻¹ := by
        simp only [hg₂]
        field_simp
        ring
      rw [e1]
      refine mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) ?_) (by norm_num)
      exact pow_le_pow_right₀ hr1 (by norm_num)
    refine (Finset.sum_le_sum e).trans ?_
    rw [← Finset.mul_sum]
    linarith [tube_bands_inv_sq n hn]
  have h5 : Real.log ((8 * N : ℕ) : ℝ) = Real.log 4 + Real.log (2 * N) := by
    have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
    rw [← Real.log_mul (by norm_num) (by positivity)]
    push_cast
    ring_nf
  have h6 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow, Nat.cast_ofNat]
  have h7 : Real.log 2 ≤ Real.log (2 * N) := by
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
    exact Real.log_le_log two_pos (by linarith)
  have h8 := Real.log_two_gt_d9
  have h9 := Real.log_two_lt_d9
  rw [h5, h6] at h3
  linarith

/-! ### The count in a band -/

/-- The integer points of an annulus, counted by the disjoint discs of radius one half around
them, proof of (73.9) [tube:matrix]. -/
private theorem tube_bands_annulus (S : Finset (ℤ × ℤ)) (L U : ℝ) (hL : 0 ≤ L) (hLU : L ≤ U)
    (hS : ∀ m ∈ S, L ≤ (m.1 : ℝ) ^ 2 + (m.2 : ℝ) ^ 2 ∧ (m.1 : ℝ) ^ 2 + (m.2 : ℝ) ^ 2 ≤ U) :
    (S.card : ℝ) ≤ 4 * (U - L) + 8 * Real.sqrt U + 2 := by
  let z : ℤ × ℤ → ℂ := fun m => ⟨m.1, m.2⟩
  have hnorm : ∀ m, ‖z m‖ ^ 2 = (m.1 : ℝ) ^ 2 + (m.2 : ℝ) ^ 2 := fun m => by
    rw [Complex.sq_norm, Complex.normSq_mk]; ring
  have hsep : ∀ a b : ℤ × ℤ, a ≠ b → 1 ≤ dist (z a) (z b) := by
    intro a b hab
    have hz : ∀ x y : ℤ, x ≠ y → (1 : ℝ) ≤ |(x : ℝ) - y| := fun x y h => by
      exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr h)
    rw [dist_eq_norm]
    by_cases h : a.1 = b.1
    · have h2 : a.2 ≠ b.2 := fun h2 => hab (Prod.ext h h2)
      refine le_trans ?_ (Complex.abs_im_le_norm _)
      simpa [z] using hz _ _ h2
    · refine le_trans ?_ (Complex.abs_re_le_norm _)
      simpa [z] using hz _ _ h
  have hdisj : (S : Set (ℤ × ℤ)).PairwiseDisjoint fun m => Metric.ball (z m) (1 / 2) :=
    fun a _ b _ hab => Metric.ball_disjoint_ball (by linarith [hsep a b hab])
  have hvol : ∀ (c : ℂ) (r : ℝ), 0 ≤ r →
      MeasureTheory.volume.real (Metric.ball c r) = r ^ 2 * Real.pi := by
    intro c r hr
    rw [MeasureTheory.measureReal_def, Complex.volume_ball, ENNReal.toReal_mul,
      ENNReal.toReal_pow, ENNReal.toReal_ofReal hr, ENNReal.coe_toReal, NNReal.coe_real_pi]
  have hvol' : ∀ (c : ℂ) (r : ℝ), 0 ≤ r →
      MeasureTheory.volume.real (Metric.closedBall c r) = r ^ 2 * Real.pi := by
    intro c r hr
    rw [MeasureTheory.measureReal_def, Complex.volume_closedBall, ENNReal.toReal_mul,
      ENNReal.toReal_pow, ENNReal.toReal_ofReal hr, ENNReal.coe_toReal, NNReal.coe_real_pi]
  have hcard : MeasureTheory.volume.real (⋃ m ∈ S, Metric.ball (z m) (1 / 2)) =
      S.card * ((1 / 2) ^ 2 * Real.pi) := by
    rw [MeasureTheory.measureReal_biUnion_finset hdisj (fun _ _ => measurableSet_ball)
      (fun _ _ => MeasureTheory.measure_ball_lt_top.ne)]
    simp only [hvol _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2), Finset.sum_const, nsmul_eq_mul]
  have hπ := Real.pi_pos
  have hU : 0 ≤ U := hL.trans hLU
  have hsU := Real.sq_sqrt hU
  have hsU0 := Real.sqrt_nonneg U
  have hsL := Real.sq_sqrt hL
  have hsL0 := Real.sqrt_nonneg L
  have hsLU : Real.sqrt L ≤ Real.sqrt U := Real.sqrt_le_sqrt hLU
  set R := Real.sqrt U + 1 / 2 with hR
  have hR0 : 0 ≤ R := by positivity
  have hout : ∀ m ∈ S, Metric.ball (z m) (1 / 2) ⊆ Metric.ball 0 R := by
    intro m hm w hw
    have h1 : ‖z m‖ ≤ Real.sqrt U :=
      Real.le_sqrt_of_sq_le ((hnorm m).le.trans (hS m hm).2)
    have h2 := dist_triangle w (z m) 0
    rw [dist_zero_right (z m)] at h2
    rw [Metric.mem_ball] at hw ⊢
    linarith
  rcases le_or_gt (1 / 2) (Real.sqrt L) with hc | hc
  · set r := Real.sqrt L - 1 / 2 with hr
    have hr0 : 0 ≤ r := by linarith
    have hrR : r < R := by linarith
    have hsub : (⋃ m ∈ S, Metric.ball (z m) (1 / 2)) ⊆
        Metric.ball 0 R \ Metric.closedBall 0 r := by
      refine Set.iUnion₂_subset fun m hm w hw => ⟨hout m hm hw, fun hcl => ?_⟩
      have h1 : Real.sqrt L ≤ ‖z m‖ :=
        Real.sqrt_le_iff.2 ⟨norm_nonneg _, (hS m hm).1.trans (hnorm m).ge⟩
      have h2 := dist_triangle (z m) w 0
      rw [dist_zero_right (z m), dist_comm (z m) w] at h2
      rw [Metric.mem_ball] at hw
      rw [Metric.mem_closedBall] at hcl
      linarith
    have h1 := MeasureTheory.measureReal_mono (μ := MeasureTheory.volume) hsub
      (MeasureTheory.measure_ne_top_of_subset Set.sdiff_subset
        MeasureTheory.measure_ball_lt_top.ne)
    rw [hcard, MeasureTheory.measureReal_sdiff (Metric.closedBall_subset_ball hrR)
      measurableSet_closedBall MeasureTheory.measure_ball_lt_top.ne, hvol _ _ hR0,
      hvol' _ _ hr0, ← sub_mul, ← mul_assoc] at h1
    have h2 := le_of_mul_le_mul_right h1 hπ
    have h3 : R ^ 2 - r ^ 2 = U - L + Real.sqrt U + Real.sqrt L := by
      rw [hR, hr]
      linear_combination hsU - hsL
    linarith
  · have hsub : (⋃ m ∈ S, Metric.ball (z m) (1 / 2)) ⊆ Metric.ball 0 R :=
      Set.iUnion₂_subset hout
    have h1 := MeasureTheory.measureReal_mono (μ := MeasureTheory.volume) hsub
      MeasureTheory.measure_ball_lt_top.ne
    rw [hcard, hvol _ _ hR0, ← mul_assoc] at h1
    have h2 := le_of_mul_le_mul_right h1 hπ
    have h3 : R ^ 2 = U + Real.sqrt U + 1 / 4 := by
      rw [hR]
      linear_combination hsU
    have h4 : L < 1 / 4 := by nlinarith
    linarith

/-- A band `|a(p) - μ| ≤ a₁` with `a₁ ≥ k` contains at most `C a₁` low modes, proof of
(73.9) [tube:matrix]. -/
theorem tube_band_count (C₁ : ℝ) : ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) [NeZero n] (N : ℕ) (k μ a₁ : ℝ),
    N ^ 4 ≤ n ^ 2 → 1 ≤ k → |μ| ≤ C₁ * k ^ 2 → k ≤ a₁ →
      ((Finset.univ.filter fun p : Site n => lattice_shell p < N ∧ |gridSymbol p - μ| ≤ a₁).card :
        ℝ) ≤ C * a₁ := by
  obtain ⟨E, hE, hs⟩ := tube_bands_symbol_low
  refine ⟨2 * E + 8 * Real.sqrt (|C₁| + 1 + E) + 4, by positivity, ?_⟩
  intro n _ N k μ a₁ hN hk hμ ha
  have ha1 : 1 ≤ a₁ := hk.trans ha
  have ha2 : a₁ ≤ a₁ ^ 2 := le_self_pow₀ ha1 two_ne_zero
  set T := Finset.univ.filter fun p : Site n => lattice_shell p < N ∧ |gridSymbol p - μ| ≤ a₁
    with hT
  have hμa : |μ| ≤ |C₁| * a₁ ^ 2 := by
    refine hμ.trans ?_
    have : k ^ 2 ≤ a₁ ^ 2 := pow_le_pow_left₀ (by linarith) ha 2
    exact mul_le_mul (le_abs_self _) this (sq_nonneg _) (abs_nonneg _)
  have hπ : (0 : ℝ) < 4 * Real.pi ^ 2 := by positivity
  have hπ1 : 4 ≤ 4 * Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
  set U := (μ + a₁ + E) / (4 * Real.pi ^ 2) with hU
  set L := max 0 ((μ - a₁ - E) / (4 * Real.pi ^ 2)) with hL
  have hmem : ∀ p ∈ T, L ≤ freqSq p ∧ freqSq p ≤ U := by
    intro p hp
    obtain ⟨hp1, hp2⟩ := (Finset.mem_filter.1 hp).2
    have h1 := abs_le.1 (hs n N hN p hp1)
    have h2 := abs_le.1 hp2
    refine ⟨max_le (tube_bands_freq_nonneg p) ?_, ?_⟩
    · rw [div_le_iff₀ hπ]; linarith [h1.2, h2.1]
    · rw [hU, le_div_iff₀ hπ]; linarith [h1.1, h2.2]
  rcases T.eq_empty_or_nonempty with h0 | ⟨p₀, hp₀⟩
  · rw [h0, Finset.card_empty, Nat.cast_zero]
    have : 0 ≤ a₁ := by linarith
    positivity
  have hLU : L ≤ U := (hmem _ hp₀).1.trans (hmem _ hp₀).2
  have hinj : Set.InjOn (fun p : Site n => (p.1.valMinAbs, p.2.valMinAbs)) T := by
    intro a _ b _ h
    rw [Prod.mk.injEq] at h
    exact Prod.ext (ZMod.injective_valMinAbs h.1) (ZMod.injective_valMinAbs h.2)
  have hcount := tube_bands_annulus (T.image fun p => (p.1.valMinAbs, p.2.valMinAbs)) L U
    (le_max_left _ _) hLU (fun m hm => by
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hm
      exact hmem p hp)
  rw [Finset.card_image_of_injOn hinj] at hcount
  have h1 : 4 * (U - L) ≤ (2 + 2 * E) * a₁ := by
    have h2 : U - L ≤ (2 * a₁ + 2 * E) / (4 * Real.pi ^ 2) := by
      have h3 : (μ - a₁ - E) / (4 * Real.pi ^ 2) ≤ L := le_max_right _ _
      have e : (2 * a₁ + 2 * E) / (4 * Real.pi ^ 2) =
          U - (μ - a₁ - E) / (4 * Real.pi ^ 2) := by
        rw [hU]; ring
      linarith
    have h4 : (2 * a₁ + 2 * E) / (4 * Real.pi ^ 2) ≤ (2 * a₁ + 2 * E) / 4 :=
      div_le_div_of_nonneg_left (by positivity) (by norm_num) hπ1
    have h5 : E ≤ E * a₁ := le_mul_of_one_le_right hE.le ha1
    linarith
  have h2 : Real.sqrt U ≤ Real.sqrt (|C₁| + 1 + E) * a₁ := by
    have h3 : U ≤ (|C₁| + 1 + E) * a₁ ^ 2 := by
      rw [hU, div_le_iff₀ hπ]
      have h4 : μ + a₁ + E ≤ (|C₁| + 1 + E) * a₁ ^ 2 := by
        have h5 : E ≤ E * a₁ ^ 2 := le_mul_of_one_le_right hE.le (one_le_pow₀ ha1)
        linarith [le_abs_self μ]
      refine h4.trans (le_mul_of_one_le_right (by positivity) (by linarith))
    calc Real.sqrt U ≤ Real.sqrt ((|C₁| + 1 + E) * a₁ ^ 2) := Real.sqrt_le_sqrt h3
      _ = _ := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by linarith)]
  linarith

/-! ### The trace of the weight -/

/-- The dyadic size is at most twice the power of the frequency, §73.2 [tube:aux]. -/
private theorem tube_bands_size_le {A : ℕ} {k : ℝ} (hk : 1 ≤ k) :
    (tubeSize A k : ℝ) ≤ 2 * k ^ A := by
  have hk0 : 0 < k := by linarith
  rw [tubeSize]
  push_cast
  have hc : (⌈A * Real.logb 2 k⌉₊ : ℝ) ≤ A * Real.logb 2 k + 1 :=
    (Nat.ceil_lt_add_one (mul_nonneg (by positivity) (Real.logb_nonneg one_lt_two hk))).le
  calc (2 : ℝ) ^ ⌈A * Real.logb 2 k⌉₊ = (2 : ℝ) ^ ((⌈A * Real.logb 2 k⌉₊ : ℕ) : ℝ) := by
        rw [Real.rpow_natCast]
    _ ≤ (2 : ℝ) ^ (A * Real.logb 2 k + 1) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hc
    _ = _ := by
        rw [Real.rpow_add (by norm_num), Real.rpow_one, mul_comm (A : ℝ),
          Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hk0,
          Real.rpow_natCast]; ring

/-- `Tr W⁻¹ ≤ C log k` on the low modes, proof of (73.9) [tube:matrix]. -/
theorem tube_weight_trace (A : ℕ) (C₁ : ℝ) : ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) [NeZero n] (k μ : ℝ),
    tubeSize A k ^ 4 ≤ n ^ 2 → 2 ≤ k → |μ| ≤ C₁ * k ^ 2 →
      (∑ p : Site n, if lattice_shell p < tubeSize A k then (tubeWt k μ p)⁻¹ else 0) ≤
        C * Real.log k := by
  obtain ⟨C, hC, hb⟩ := tube_band_count C₁
  obtain ⟨E, hE⟩ : ∃ E, E = 400 + |C₁| := ⟨_, rfl⟩
  have hE1 : 1 ≤ E := by rw [hE]; linarith [abs_nonneg C₁]
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlE : 0 ≤ Real.log E := Real.log_nonneg hE1
  refine ⟨2 * C * (Real.log E / Real.log 2 / Real.log 2 + (2 * A + 2) / Real.log 2 +
    2 / Real.log 2), by positivity, ?_⟩
  intro n _ k μ hN hk hμ
  have hk0 : 0 < k := by linarith
  have hk1 : 1 ≤ k := by linarith
  have hlk : Real.log 2 ≤ Real.log k := Real.log_le_log (by norm_num) hk
  set N := tubeSize A k with hNdef
  obtain ⟨X, hX⟩ : ∃ X, X = E * k ^ (2 * A + 2) := ⟨_, rfl⟩
  have hX1 : 1 ≤ X := by
    rw [hX]; exact one_le_mul_of_one_le_of_one_le hE1 (one_le_pow₀ hk1)
  set J := ⌈Real.logb 2 X⌉₊ with hJ
  have hd : ∀ p : Site n, lattice_shell p < N → |gridSymbol p - μ| ≤ k * 2 ^ J := by
    intro p hp
    have h1 := (gridSymbol_bounds p).2
    have h2 := tube_bands_freq_le p
    have h3 : (lattice_shell p : ℝ) ≤ 2 * k ^ A := by
      refine le_trans ?_ (tube_bands_size_le hk1); exact_mod_cast hp.le
    have h4 : (lattice_shell p : ℝ) ^ 2 ≤ (2 * k ^ A) ^ 2 := by gcongr
    have h5 : Real.pi ^ 2 ≤ 10 := by nlinarith [Real.pi_lt_d2, Real.pi_gt_three]
    have h6 : gridSymbol p ≤ 400 * k ^ (2 * A) := by
      have h7 : (2 * k ^ A) ^ 2 = 4 * k ^ (2 * A) := by ring
      have h8 := tube_bands_freq_nonneg p
      calc _ ≤ 4 * 10 * freqSq p := h1.trans (by gcongr)
        _ ≤ 4 * 10 * (2 * (4 * k ^ (2 * A))) := by rw [← h7]; gcongr; linarith
        _ ≤ _ := by nlinarith [pow_pos hk0 (2 * A)]
    have h9 : 0 ≤ gridSymbol p := by
      have := (gridSymbol_bounds p).1
      have := tube_bands_freq_nonneg p
      linarith
    have h10 : |gridSymbol p - μ| ≤ X := by
      refine (abs_sub _ _).trans ?_
      rw [abs_of_nonneg h9, hX, hE]
      have g1 : k ^ (2 * A) ≤ k ^ (2 * A + 2) := pow_le_pow_right₀ hk1 (by omega)
      have g2 : k ^ 2 ≤ k ^ (2 * A + 2) := pow_le_pow_right₀ hk1 (by omega)
      have g3 : C₁ * k ^ 2 ≤ |C₁| * k ^ (2 * A + 2) :=
        mul_le_mul (le_abs_self _) g2 (by positivity) (abs_nonneg _)
      nlinarith
    have h11 : X ≤ 2 ^ J := by
      calc X = (2 : ℝ) ^ Real.logb 2 X :=
            (Real.rpow_logb (by norm_num) (by norm_num) (by linarith)).symm
        _ ≤ (2 : ℝ) ^ ((J : ℕ) : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil _)
        _ = _ := Real.rpow_natCast _ _
    have : (0 : ℝ) < 2 ^ J := by positivity
    nlinarith
  have hpt : ∀ p : Site n, (if lattice_shell p < N then (tubeWt k μ p)⁻¹ else 0) ≤
      ∑ j ∈ Finset.range (J + 1), if lattice_shell p < N ∧ |gridSymbol p - μ| ≤ k * 2 ^ j then
        2 / (k * 2 ^ j) else 0 := by
    intro p
    have hnn : ∀ j ∈ Finset.range (J + 1), 0 ≤ if lattice_shell p < N ∧
        |gridSymbol p - μ| ≤ k * 2 ^ j then 2 / (k * 2 ^ j) else 0 := fun j _ => by
      split_ifs <;> positivity
    split_ifs with hp
    swap
    · exact Finset.sum_nonneg hnn
    classical
    have hex : ∃ j : ℕ, |gridSymbol p - μ| ≤ k * 2 ^ j := ⟨J, hd p hp⟩
    have h1 := Nat.find_spec hex
    have h2 : Nat.find hex ≤ J := Nat.find_min' hex (hd p hp)
    refine le_trans ?_ (Finset.single_le_sum hnn (Finset.mem_range.2 (Nat.lt_succ_of_le h2)))
    rw [ite_eq_left ⟨hp, h1⟩, tubeWt, inv_eq_one_div,
      div_le_div_iff₀ (by positivity) (by positivity)]
    rcases Nat.eq_zero_or_pos (Nat.find hex) with h3 | h3
    · rw [h3, pow_zero]; linarith [abs_nonneg (gridSymbol p - μ)]
    · have h4 := Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
      push Not at h4
      have h5 : (2 : ℝ) ^ Nat.find hex = 2 * 2 ^ (Nat.find hex - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel h3]
      rw [h5]; nlinarith
  refine (Finset.sum_le_sum fun p _ => hpt p).trans ?_
  rw [Finset.sum_comm]
  have hrow : ∀ j ∈ Finset.range (J + 1), ∑ p : Site n, (if lattice_shell p < N ∧
      |gridSymbol p - μ| ≤ k * 2 ^ j then 2 / (k * 2 ^ j) else 0) ≤ 2 * C := by
    intro j _
    have h1 := hb n N k μ (k * 2 ^ j) hN hk1 hμ
      (le_mul_of_one_le_right hk0.le (one_le_pow₀ (by norm_num)))
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    calc _ ≤ C * (k * 2 ^ j) * (2 / (k * 2 ^ j)) := by gcongr
      _ = _ := by field_simp
  refine (Finset.sum_le_card_nsmul _ _ _ hrow).trans ?_
  rw [Finset.card_range, nsmul_eq_mul]
  have hJ1 : ((J + 1 : ℕ) : ℝ) ≤ (Real.log E / Real.log 2 / Real.log 2 +
      (2 * A + 2) / Real.log 2 + 2 / Real.log 2) * Real.log k := by
    have h1 : (J : ℝ) ≤ Real.logb 2 X + 1 :=
      (Nat.ceil_lt_add_one (Real.logb_nonneg one_lt_two hX1)).le
    have h2 : Real.logb 2 X = Real.log E / Real.log 2 +
        (2 * A + 2) / Real.log 2 * Real.log k := by
      rw [Real.logb, hX, Real.log_mul (by linarith) (by positivity), Real.log_pow]
      push_cast; ring
    have h3 : 1 ≤ Real.log k / Real.log 2 := by rwa [one_le_div hl2]
    have h4 : Real.log E / Real.log 2 ≤ Real.log E / Real.log 2 * (Real.log k / Real.log 2) :=
      le_mul_of_one_le_right (by positivity) h3
    push_cast
    calc (J : ℝ) + 1 ≤ Real.log E / Real.log 2 + (2 * A + 2) / Real.log 2 * Real.log k + 2 * 1 := by
          linarith
      _ ≤ Real.log E / Real.log 2 * (Real.log k / Real.log 2) +
          (2 * A + 2) / Real.log 2 * Real.log k + 2 * (Real.log k / Real.log 2) := by gcongr
      _ = _ := by ring
  calc _ ≤ (Real.log E / Real.log 2 / Real.log 2 + (2 * A + 2) / Real.log 2 +
        2 / Real.log 2) * Real.log k * (2 * C) := by gcongr
    _ = _ := by ring

end AndersonEdge
