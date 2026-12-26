module

public import AndersonEdge.Form.Lattice

/-!
# Sobolev norms on the grid

Duality, interpolation, the difference form of the norm and Lemma 12 [gauge:product].
-/

@[expose] public section

open Anderson2D.Fourier

noncomputable section

namespace AndersonEdge

/-- The sum over differences in the equivalent squared `H^α` norm, proof of Lemma 12
[gauge:product]. -/
def diffSq {N : ℕ} [NeZero N] (α : ℝ) (f : Site N → ℂ) : ℝ :=
  ((N : ℝ) ^ 2)⁻¹ * ∑ z ∈ Finset.univ.erase (0 : Site N),
    gridMass (fun x => f (x + z) - f x) / (freqSq z / (N : ℝ) ^ 2) ^ (1 + α)

/-! ### Frequencies and characters -/

/-- `|k|² ≥ 0`. -/
private lemma sobFreq_nonneg {N : ℕ} (k : Site N) : 0 ≤ freqSq k := by
  unfold freqSq
  positivity

/-- The weight `⟨k⟩² = 1 + |k|²` is positive. -/
private lemma sobWeight_pos {N : ℕ} (k : Site N) : 0 < 1 + freqSq k := by
  linarith [sobFreq_nonneg k]

/-- `|-k| = |k|` on the frequency torus. -/
private lemma sobFreq_neg {N : ℕ} (k : Site N) : freqSq (-k) = freqSq k := by
  have h : ∀ z : ZMod N, ((-z).valMinAbs : ℝ) ^ 2 = (z.valMinAbs : ℝ) ^ 2 := by
    intro z
    have h1 : (((-z).valMinAbs.natAbs : ℕ) : ℝ) = (z.valMinAbs.natAbs : ℝ) := by
      rw [ZMod.natAbs_valMinAbs_neg]
    rw [Nat.cast_natAbs, Nat.cast_natAbs, Int.cast_abs, Int.cast_abs] at h1
    rw [← sq_abs, h1, sq_abs]
  simp only [freqSq, Prod.fst_neg, Prod.snd_neg, h]

/-- The character is symmetric in the frequency and the site. -/
private lemma sobPhase_comm {N : ℕ} [NeZero N] (k x : Site N) : phase N k x = phase N x k := by
  simp only [phase, mul_comm]

/-- The character is multiplicative in the site. -/
private lemma sobPhase_add {N : ℕ} [NeZero N] (k x y : Site N) :
    phase N k (x + y) = phase N k x * phase N k y := by
  simp only [phase, Prod.fst_add, Prod.snd_add, mul_add, AddChar.map_add_eq_mul]
  ring

/-- Conjugation of a character reflects the site. -/
private lemma sobPhase_star {N : ℕ} [NeZero N] (k x : Site N) :
    star (phase N k x) = phase N k (-x) := by
  simp only [← starRingEnd_apply, phase, map_mul, Prod.fst_neg, Prod.snd_neg, mul_neg,
    AddChar.map_neg_eq_conj]

/-- The Fourier coefficient of a difference along a step `u`. -/
private lemma sobHat_diff {N : ℕ} [NeZero N] (f : Site N → ℂ) (u k : Site N) :
    gridHat (fun x => f (x + u) - f x) k = (phase N k u - 1) * gridHat f k := by
  have hshift : ∑ x, star (phase N k x) * f (x + u) =
      phase N k u * ∑ x, star (phase N k x) * f x := by
    rw [Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.addRight u) _ _ fun x => ?_
    simp only [Equiv.coe_addRight]
    rw [← mul_assoc, sobPhase_star, sobPhase_star, ← sobPhase_add, neg_add_rev,
      add_neg_cancel_left]
  simp only [gridHat, mul_sub, Finset.sum_sub_distrib, hshift]
  ring

/-- The squared `L²(m_N)` norm of a difference in Fourier variables. -/
private lemma sobMass_diff {N : ℕ} [NeZero N] (f : Site N → ℂ) (u : Site N) :
    gridMass (fun x => f (x + u) - f x) = ∑ k, ‖phase N k u - 1‖ ^ 2 * ‖gridHat f k‖ ^ 2 := by
  rw [← gridHat_parseval]
  exact Finset.sum_congr rfl fun k _ => by rw [sobHat_diff, norm_mul, mul_pow]

/-- The conjugate of a Fourier coefficient. -/
private lemma sobHat_star {N : ℕ} [NeZero N] (f : Site N → ℂ) (k : Site N) :
    star (gridHat f k) = ((N : ℂ) ^ 2)⁻¹ * ∑ x, star (f x) * phase N k x := by
  rw [gridHat, star_mul', star_inv₀, star_pow, star_natCast, star_sum]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [star_mul', star_star, mul_comm]

/-- Parseval's identity for a pairing. -/
private lemma sobHat_pairing {N : ℕ} [NeZero N] (f g : Site N → ℂ) :
    ((N : ℂ) ^ 2)⁻¹ * ∑ x, star (f x) * g x = ∑ k, star (gridHat f k) * gridHat g k := by
  have hg : ∀ x, ∑ k, gridHat g k * phase N k x = g x := gridHat_inversion g
  calc ((N : ℂ) ^ 2)⁻¹ * ∑ x, star (f x) * g x
      = ((N : ℂ) ^ 2)⁻¹ * ∑ x, star (f x) * ∑ k, gridHat g k * phase N k x := by
        simp only [hg]
    _ = ∑ k, (((N : ℂ) ^ 2)⁻¹ * ∑ x, star (f x) * phase N k x) * gridHat g k := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun x _ => by ring
    _ = ∑ k, star (gridHat f k) * gridHat g k := by
        simp only [sobHat_star]

/-! ### Duality, interpolation and the `H¹` norm -/

/-- Duality between `H^{-α}` and `H^α`, proof of Proposition 10 [gauge:form]. -/
theorem sobSq_duality {N : ℕ} [NeZero N] (α : ℝ) (f g : Site N → ℂ) :
    ‖((N : ℂ) ^ 2)⁻¹ * ∑ x, star (f x) * g x‖ ≤
      Real.sqrt (sobSq (-α) f) * Real.sqrt (sobSq α g) := by
  rw [sobHat_pairing]
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ k : Site N, ‖star (gridHat f k) * gridHat g k‖ =
      (Real.sqrt ((1 + freqSq k) ^ (-α)) * ‖gridHat f k‖) *
        (Real.sqrt ((1 + freqSq k) ^ α) * ‖gridHat g k‖) := by
    intro k
    have hw := sobWeight_pos k
    have h1 : Real.sqrt ((1 + freqSq k) ^ (-α)) * Real.sqrt ((1 + freqSq k) ^ α) = 1 := by
      rw [← Real.sqrt_mul (Real.rpow_nonneg hw.le _), ← Real.rpow_add hw, neg_add_cancel,
        Real.rpow_zero, Real.sqrt_one]
    rw [norm_mul, norm_star]
    linear_combination (-(‖gridHat f k‖ * ‖gridHat g k‖)) * h1
  have hsq : ∀ (β : ℝ) (u : Site N → ℂ),
      ∑ k, (Real.sqrt ((1 + freqSq k) ^ β) * ‖gridHat u k‖) ^ 2 = sobSq β u := by
    intro β u
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_pow, Real.sq_sqrt (Real.rpow_nonneg (sobWeight_pos k).le _)]
  rw [Finset.sum_congr rfl fun k _ => hterm k, ← hsq (-α) f, ← hsq α g]
  exact Real.sum_mul_le_sqrt_mul_sqrt _ _ _

/-- Interpolation of `H^{3/4}` between `H¹` and `L²`, proof of Proposition 10 [gauge:form]. -/
theorem sobSq_interpolation {N : ℕ} [NeZero N] (f : Site N → ℂ) :
    sobSq (3 / 4) f ≤ sobSq 1 f ^ (3 / 4 : ℝ) * sobSq 0 f ^ (1 / 4 : ℝ) := by
  have hpq : Real.HolderConjugate (4 / 3) 4 := by
    rw [Real.holderConjugate_iff]
    norm_num
  have hm : ∀ k : Site N, 0 ≤ ‖gridHat f k‖ ^ 2 := fun k => sq_nonneg _
  have hwm : ∀ k : Site N, 0 ≤ (1 + freqSq k) * ‖gridHat f k‖ ^ 2 := fun k =>
    mul_nonneg (sobWeight_pos k).le (hm k)
  have h := Real.inner_le_Lp_mul_Lq_of_nonneg (Finset.univ : Finset (Site N))
    (f := fun k => ((1 + freqSq k) * ‖gridHat f k‖ ^ 2) ^ (3 / 4 : ℝ))
    (g := fun k => (‖gridHat f k‖ ^ 2) ^ (1 / 4 : ℝ)) hpq
    (fun k _ => Real.rpow_nonneg (hwm k) _) (fun k _ => Real.rpow_nonneg (hm k) _)
  have e1 : ∀ k : Site N, ((1 + freqSq k) * ‖gridHat f k‖ ^ 2) ^ (3 / 4 : ℝ) *
      (‖gridHat f k‖ ^ 2) ^ (1 / 4 : ℝ) = (1 + freqSq k) ^ (3 / 4 : ℝ) * ‖gridHat f k‖ ^ 2 := by
    intro k
    rw [Real.mul_rpow (sobWeight_pos k).le (hm k), mul_assoc,
      ← Real.rpow_add_of_nonneg (hm k) (by norm_num) (by norm_num),
      show (3 / 4 : ℝ) + 1 / 4 = 1 by norm_num, Real.rpow_one]
  have e2 : ∀ k : Site N, (((1 + freqSq k) * ‖gridHat f k‖ ^ 2) ^ (3 / 4 : ℝ)) ^ (4 / 3 : ℝ) =
      (1 + freqSq k) ^ (1 : ℝ) * ‖gridHat f k‖ ^ 2 := by
    intro k
    rw [← Real.rpow_mul (hwm k), show (3 / 4 : ℝ) * (4 / 3) = 1 by norm_num, Real.rpow_one,
      Real.rpow_one]
  have e3 : ∀ k : Site N, ((‖gridHat f k‖ ^ 2) ^ (1 / 4 : ℝ)) ^ (4 : ℝ) =
      (1 + freqSq k) ^ (0 : ℝ) * ‖gridHat f k‖ ^ 2 := by
    intro k
    rw [← Real.rpow_mul (hm k), show (1 / 4 : ℝ) * 4 = 1 by norm_num, Real.rpow_one,
      Real.rpow_zero, one_mul]
  simp only [e1, e2, e3, show (1 : ℝ) / (4 / 3) = 3 / 4 by norm_num] at h
  exact h

/-- The squared `H¹` norm against mass and kinetic energy, proof of Proposition 10
[gauge:form]. -/
theorem sobSq_one_le {N : ℕ} [NeZero N] (f : Site N → ℂ) :
    sobSq 1 f ≤ gridMass f + gridEnergy f := by
  rw [← gridHat_parseval, ← gridSymbol_energy, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [Real.rpow_one]
  have h := (gridSymbol_bounds k).1
  have h' : freqSq k ≤ gridSymbol k := by linarith [sobFreq_nonneg k]
  nlinarith [mul_le_mul_of_nonneg_right h' (sq_nonneg ‖gridHat f k‖)]

/-! ### Square shells of sites -/

/-- On the shell `j` one has `j² ≤ |z|² ≤ 2j²`. -/
private lemma sobShell_bounds {N : ℕ} (z : Site N) :
    (lattice_shell z : ℝ) ^ 2 ≤ freqSq z ∧ freqSq z ≤ 2 * (lattice_shell z : ℝ) ^ 2 := by
  have hsq : ∀ a : ℤ, (a.natAbs : ℝ) ^ 2 = (a : ℝ) ^ 2 := fun a => by
    rw [Nat.cast_natAbs, Int.cast_abs, sq_abs]
  have h1 := hsq z.1.valMinAbs
  have h2 := hsq z.2.valMinAbs
  unfold freqSq lattice_shell
  rw [← h1, ← h2, Nat.cast_max]
  rcases le_total (z.1.valMinAbs.natAbs : ℝ) (z.2.valMinAbs.natAbs : ℝ) with h | h
  · rw [max_eq_right h]
    have := pow_le_pow_left₀ (Nat.cast_nonneg _) h 2
    constructor <;> nlinarith [sq_nonneg (z.1.valMinAbs.natAbs : ℝ)]
  · rw [max_eq_left h]
    have := pow_le_pow_left₀ (Nat.cast_nonneg _) h 2
    constructor <;> nlinarith [sq_nonneg (z.2.valMinAbs.natAbs : ℝ)]

/-- A site other than the origin lies on a shell `j ≥ 1`. -/
private lemma sobShell_pos {N : ℕ} {z : Site N} (hz : z ≠ 0) : 1 ≤ lattice_shell z := by
  refine Nat.one_le_iff_ne_zero.mpr fun h => hz ?_
  unfold lattice_shell at h
  rw [Nat.max_eq_zero_iff, Int.natAbs_eq_zero, Int.natAbs_eq_zero, ZMod.valMinAbs_eq_zero,
    ZMod.valMinAbs_eq_zero] at h
  exact Prod.ext h.1 h.2

/-- The shell index is at most half the side of the grid. -/
private lemma sobShell_le {N : ℕ} [NeZero N] (z : Site N) : lattice_shell z ≤ N / 2 :=
  max_le (ZMod.natAbs_valMinAbs_le z.1) (ZMod.natAbs_valMinAbs_le z.2)

/-- `|z|² ≥ 1` away from the origin. -/
private lemma sobFreq_one_le {N : ℕ} {z : Site N} (hz : z ≠ 0) : 1 ≤ freqSq z := by
  have h1 : (1 : ℝ) ≤ lattice_shell z := by exact_mod_cast sobShell_pos hz
  have h2 := (sobShell_bounds z).1
  nlinarith

/-- `|z|² ≤ N² / 2`. -/
private lemma sobFreq_le {N : ℕ} [NeZero N] (z : Site N) : freqSq z ≤ (N : ℝ) ^ 2 / 2 := by
  have h1 : (lattice_shell z : ℝ) * 2 ≤ N := by
    exact_mod_cast (Nat.le_div_iff_mul_le two_pos).mp (sobShell_le z)
  have h2 := (sobShell_bounds z).2
  have h3 : (0 : ℝ) ≤ (lattice_shell z : ℝ) * 2 := by positivity
  have h4 := pow_le_pow_left₀ h3 h1 2
  nlinarith

/-- The shell `j ≥ 1` has at most `8j` sites. -/
private lemma sobShell_card_le {N : ℕ} [NeZero N] {j : ℕ} (hj : 1 ≤ j) :
    (Finset.univ.filter fun z : Site N => lattice_shell z = j).card ≤ 8 * j := by
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  set A := Finset.Icc (-((i + 1 : ℕ) : ℤ)) (i + 1 : ℕ) with hA
  set B := Finset.Icc (-(i : ℤ)) i with hB
  have hAc : A.card = 2 * i + 3 := by
    rw [hA, Int.card_Icc]
    omega
  have hBc : B.card = 2 * i + 1 := by
    rw [hB, Int.card_Icc]
    omega
  have hsub : B ×ˢ B ⊆ A ×ˢ A := by
    refine Finset.product_subset_product ?_ ?_ <;>
      exact Finset.Icc_subset_Icc (by omega) (by omega)
  have hinj : Function.Injective fun z : Site N => (z.1.valMinAbs, z.2.valMinAbs) := by
    intro a b h
    rw [Prod.mk.injEq] at h
    exact Prod.ext (ZMod.injective_valMinAbs h.1) (ZMod.injective_valMinAbs h.2)
  have hmaps : ∀ z ∈ Finset.univ.filter fun z : Site N => lattice_shell z = i + 1,
      (z.1.valMinAbs, z.2.valMinAbs) ∈ (A ×ˢ A) \ (B ×ˢ B) := by
    intro z hz
    have h := (Finset.mem_filter.mp hz).2
    unfold lattice_shell at h
    refine Finset.mem_sdiff.mpr ⟨?_, fun hmem => ?_⟩
    · rw [Finset.mem_product, hA, Finset.mem_Icc, Finset.mem_Icc]
      omega
    · rw [Finset.mem_product, hB, Finset.mem_Icc, Finset.mem_Icc] at hmem
      omega
  refine (Finset.card_le_card_of_injOn _ hmaps hinj.injOn).trans (le_of_eq ?_)
  rw [Finset.card_sdiff_of_subset hsub, Finset.card_product, Finset.card_product, hAc, hBc]
  have e : (2 * i + 3) * (2 * i + 3) = (2 * i + 1) * (2 * i + 1) + 8 * (i + 1) := by ring
  omega

/-- A sum over sites of a function bounded by `g j` on the shell `j`. -/
private lemma sobShell_sum_le {N : ℕ} [NeZero N] (S : Finset (Site N)) (T : Finset ℕ)
    (F : Site N → ℝ) (g : ℕ → ℝ) (hg : ∀ j ∈ T, 0 ≤ g j) (hT : ∀ z ∈ S, lattice_shell z ∈ T)
    (h0 : 0 ∉ T) (hF : ∀ z ∈ S, F z ≤ g (lattice_shell z)) :
    ∑ z ∈ S, F z ≤ ∑ j ∈ T, 8 * (j : ℝ) * g j := by
  refine (Finset.sum_le_sum hF).trans ?_
  rw [← Finset.sum_fiberwise_of_maps_to' hT g]
  refine Finset.sum_le_sum fun j hj => ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (hg j hj)
  have hj1 : 1 ≤ j := Nat.one_le_iff_ne_zero.mpr fun h => h0 (h ▸ hj)
  exact_mod_cast (Finset.card_le_card (Finset.filter_subset_filter _
    (Finset.subset_univ S))).trans (sobShell_card_le (N := N) hj1)

/-! ### One-dimensional series -/

/-- `Σ_{j ≤ J} j^β ≤ (1 + 1/(β+1)) J^{β+1}` for `β > -1`. -/
private lemma sobSeries_low {β : ℝ} (hβ : -1 < β) (J : ℕ) :
    ∑ j ∈ Finset.Ioc 0 J, (j : ℝ) ^ β ≤ (1 + 1 / (β + 1)) * (J : ℝ) ^ (β + 1) := by
  have hs : 0 < β + 1 := by linarith
  have hs' : (0 : ℝ) ≤ 1 / (β + 1) := by positivity
  have hJs : (0 : ℝ) ≤ (J : ℝ) ^ (β + 1) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  rcases le_or_gt 0 β with h0 | h0
  · have h1 : ∑ j ∈ Finset.Ioc 0 J, (j : ℝ) ^ β ≤ ∑ _j ∈ Finset.Ioc 0 J, (J : ℝ) ^ β :=
      Finset.sum_le_sum fun j hj => Real.rpow_le_rpow (Nat.cast_nonneg _)
        (Nat.cast_le.mpr (Finset.mem_Ioc.mp hj).2) h0
    rw [Finset.sum_const, Nat.card_Ioc, Nat.sub_zero, nsmul_eq_mul] at h1
    have h2 : (J : ℝ) * (J : ℝ) ^ β = (J : ℝ) ^ (β + 1) := by
      rw [Real.rpow_add_one' (Nat.cast_nonneg _) hs.ne', mul_comm]
    rw [h2] at h1
    nlinarith [mul_nonneg hs' hJs]
  · have key : ∀ n : ℕ, ∑ j ∈ Finset.Ioc 0 n, (j : ℝ) ^ β ≤ (n : ℝ) ^ (β + 1) / (β + 1) := by
      intro n
      induction n with
      | zero => simp [Real.zero_rpow hs.ne']
      | succ n ih =>
        rw [Finset.sum_Ioc_succ_top (Nat.zero_le _)]
        set m : ℝ := ((n + 1 : ℕ) : ℝ) with hm
        have hm0 : 0 < m := by
          rw [hm]
          positivity
        have hm1 : 1 ≤ m := by
          rw [hm]
          exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
        have hb : (n : ℝ) ^ (β + 1) ≤ m ^ (β + 1) - (β + 1) * m ^ β := by
          have h1 : (-1 : ℝ) ≤ -(1 / m) := by
            have : 1 / m ≤ 1 := (div_le_one hm0).mpr hm1
            linarith
          have h2 := rpow_one_add_le_one_add_mul_self h1 hs.le (by linarith : β + 1 ≤ 1)
          have h3 : 1 + -(1 / m) = (n : ℝ) / m := by
            have : (n : ℝ) = m - 1 := by
              rw [hm]
              push_cast
              ring
            rw [this]
            field_simp
            ring
          rw [h3, Real.div_rpow (Nat.cast_nonneg _) hm0.le,
            div_le_iff₀ (Real.rpow_pos_of_pos hm0 _)] at h2
          have h4 : m ^ (β + 1) = m ^ β * m := Real.rpow_add_one hm0.ne' _
          refine h2.trans (le_of_eq ?_)
          rw [h4]
          field_simp
          ring
        have h5 : m ^ β ≤ m ^ (β + 1) / (β + 1) - (n : ℝ) ^ (β + 1) / (β + 1) := by
          rw [← sub_div, le_div_iff₀ hs]
          linarith
        linarith
    refine (key J).trans ?_
    rw [div_eq_mul_one_div, mul_comm]
    exact mul_le_mul_of_nonneg_right (by linarith) hJs

/-- `Σ_{J < j ≤ M} j^{-1-2α} ≤ J^{-2α} / (2α)` for `J ≥ 1`. -/
private lemma sobSeries_high {α : ℝ} (hα : 0 < α) {J : ℕ} (hJ : 1 ≤ J) (M : ℕ) :
    ∑ j ∈ Finset.Ioc J M, (j : ℝ) ^ (-(1 + 2 * α)) ≤ (J : ℝ) ^ (-(2 * α)) / (2 * α) := by
  have h2α : 0 < 2 * α := by linarith
  have hstep : ∀ n : ℕ, 1 ≤ n → ((n + 1 : ℕ) : ℝ) ^ (-(1 + 2 * α)) ≤
      ((n : ℝ) ^ (-(2 * α)) - ((n + 1 : ℕ) : ℝ) ^ (-(2 * α))) / (2 * α) := by
    intro n hn
    set m : ℝ := ((n + 1 : ℕ) : ℝ) with hm
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have hm0 : 0 < m := by
      rw [hm]
      positivity
    have hlog : Real.log ((n : ℝ) / m) ≤ -(1 / m) := by
      refine (Real.log_le_sub_one_of_pos (div_pos hn0 hm0)).trans (le_of_eq ?_)
      have : (n : ℝ) = m - 1 := by
        rw [hm]
        push_cast
        ring
      rw [this]
      field_simp
      ring
    have h1 : 1 + 2 * α * (1 / m) ≤ ((n : ℝ) / m) ^ (-(2 * α)) := by
      rw [Real.rpow_def_of_pos (div_pos hn0 hm0)]
      have h2 := mul_le_mul_of_nonneg_left hlog h2α.le
      have h3 := Real.add_one_le_exp (Real.log ((n : ℝ) / m) * -(2 * α))
      nlinarith
    have h4 : (n : ℝ) ^ (-(2 * α)) = m ^ (-(2 * α)) * ((n : ℝ) / m) ^ (-(2 * α)) := by
      rw [← Real.mul_rpow hm0.le (div_pos hn0 hm0).le, mul_div_cancel₀ _ hm0.ne']
    have h5 : m ^ (-(1 + 2 * α)) = m ^ (-(2 * α)) * (1 / m) := by
      rw [show -(1 + 2 * α) = -(2 * α) - 1 by ring, Real.rpow_sub_one hm0.ne', mul_one_div]
    rw [le_div_iff₀ h2α, h4, h5]
    have h6 := mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hm0.le (-(2 * α)))
    nlinarith
  have key : ∀ n : ℕ, J ≤ n → ∑ j ∈ Finset.Ioc J n, (j : ℝ) ^ (-(1 + 2 * α)) ≤
      ((J : ℝ) ^ (-(2 * α)) - (n : ℝ) ^ (-(2 * α))) / (2 * α) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => simp
    | succ n hn ih =>
      rw [Finset.sum_Ioc_succ_top hn]
      refine (add_le_add ih (hstep n (hJ.trans hn))).trans (le_of_eq ?_)
      ring
  rcases le_total J M with h | h
  · refine (key M h).trans (div_le_div_of_nonneg_right ?_ h2α.le)
    linarith [Real.rpow_nonneg (Nat.cast_nonneg M : (0 : ℝ) ≤ M) (-(2 * α))]
  · rw [Finset.Ioc_eq_empty_of_le h, Finset.sum_empty]
    positivity

/-! ### The character increment -/

/-- `e_k(z) = exp(2πi m / N)` with `m = k·z` for the representatives of least absolute value. -/
private lemma sobPhase_exp {N : ℕ} [NeZero N] (k z : Site N) :
    phase N k z = Complex.exp (Complex.I * ((2 * Real.pi *
      ((k.1.valMinAbs * z.1.valMinAbs + k.2.valMinAbs * z.2.valMinAbs : ℤ) : ℝ) / N : ℝ) : ℂ)) := by
  have hcast : k.1 * z.1 + k.2 * z.2 =
      ((k.1.valMinAbs * z.1.valMinAbs + k.2.valMinAbs * z.2.valMinAbs : ℤ) : ZMod N) := by
    push_cast [ZMod.coe_valMinAbs]
    ring
  rw [phase, ← AddChar.map_add_eq_mul, hcast, ZMod.stdAddChar_coe]
  congr 1
  push_cast
  ring

/-- `|e_k(z) - 1|² ≤ 4` and `|e_k(z) - 1|² ≤ 4π² |k|² |z|² / N²`. -/
private lemma sobPhase_le {N : ℕ} [NeZero N] (k z : Site N) :
    ‖phase N k z - 1‖ ^ 2 ≤ 4 ∧
      ‖phase N k z - 1‖ ^ 2 ≤ 4 * Real.pi ^ 2 * freqSq k * freqSq z / (N : ℝ) ^ 2 := by
  constructor
  · have h1 : ‖phase N k z‖ = 1 := by simp only [phase, norm_mul, AddChar.norm_apply, mul_one]
    have h2 : ‖phase N k z - 1‖ ≤ 2 := by
      refine (norm_sub_le _ _).trans ?_
      rw [h1, norm_one]
      norm_num
    nlinarith [norm_nonneg (phase N k z - 1)]
  · set m : ℤ := k.1.valMinAbs * z.1.valMinAbs + k.2.valMinAbs * z.2.valMinAbs with hm
    set θ : ℝ := 2 * Real.pi * (m : ℝ) / N with hθ
    have h1 : ‖phase N k z - 1‖ ≤ ‖θ‖ := by
      rw [sobPhase_exp]
      exact Real.norm_exp_I_mul_ofReal_sub_one_le
    have h2 : ‖phase N k z - 1‖ ^ 2 ≤ θ ^ 2 := by
      have := pow_le_pow_left₀ (norm_nonneg _) h1 2
      rwa [Real.norm_eq_abs, sq_abs] at this
    have h3 : (m : ℝ) ^ 2 ≤ freqSq k * freqSq z := by
      rw [hm]
      unfold freqSq
      push_cast
      nlinarith [sq_nonneg ((k.1.valMinAbs : ℝ) * z.2.valMinAbs -
        k.2.valMinAbs * z.1.valMinAbs)]
    have h4 : θ ^ 2 = 4 * Real.pi ^ 2 * (m : ℝ) ^ 2 / (N : ℝ) ^ 2 := by
      rw [hθ]
      ring
    refine h2.trans ?_
    rw [h4]
    refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
    have h5 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ 4 * Real.pi ^ 2 by positivity)
    linarith

/-- The lower bound `|e_k(z) - 1| ≥ 4 |k·z| / N` for `2 |k·z| ≤ N`. -/
private lemma sobPhase_ge {N : ℕ} [NeZero N] (k z : Site N) {m : ℤ}
    (hm : m = k.1.valMinAbs * z.1.valMinAbs + k.2.valMinAbs * z.2.valMinAbs)
    (h : 2 * |(m : ℝ)| ≤ N) : 16 * (m : ℝ) ^ 2 / (N : ℝ) ^ 2 ≤ ‖phase N k z - 1‖ ^ 2 := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  have hπ := Real.pi_pos
  set x : ℝ := Real.pi * |(m : ℝ)| / N with hx
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x ≤ Real.pi / 2 := by
    rw [hx, div_le_iff₀ hN]
    nlinarith
  have hsin := Real.mul_le_sin hx0 hx1
  have h1 : 2 * |(m : ℝ)| / N ≤ Real.sin x := by
    refine le_of_eq_of_le ?_ hsin
    rw [hx]
    field_simp
  have h2 := pow_le_pow_left₀ (show 0 ≤ 2 * |(m : ℝ)| / N by positivity) h1 2
  have h3 : Real.sin x ^ 2 = Real.sin (2 * Real.pi * (m : ℝ) / N / 2) ^ 2 := by
    have e : 2 * Real.pi * (m : ℝ) / N / 2 = Real.pi * (m : ℝ) / N := by ring
    rw [e, hx]
    rcases abs_choice (m : ℝ) with h' | h'
    · rw [h']
    · rw [h', mul_neg, neg_div, Real.sin_neg, neg_sq]
  have h4 : ‖phase N k z - 1‖ ^ 2 = 4 * Real.sin (2 * Real.pi * (m : ℝ) / N / 2) ^ 2 := by
    rw [sobPhase_exp, ← hm, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, sq_abs]
    ring
  rw [h4, ← h3]
  have h5 : 16 * (m : ℝ) ^ 2 / (N : ℝ) ^ 2 = 4 * (2 * |(m : ℝ)| / N) ^ 2 := by
    rw [div_pow, mul_pow, sq_abs]
    ring
  rw [h5]
  linarith

/-! ### The sum over increments -/

/-- The difference sum in Fourier variables: the coefficient of `|f̂(k)|²` is
`N^{2α} Σ_{z ≠ 0} |e_k(z) - 1|² |z|^{-2-2α}`, proof of Lemma 12 [gauge:product]. -/
private lemma sobDiff_eq {N : ℕ} [NeZero N] (α : ℝ) (f : Site N → ℂ) :
    diffSq α f = ∑ k, ((N : ℝ) ^ 2) ^ α * (∑ z ∈ Finset.univ.erase (0 : Site N),
      ‖phase N k z - 1‖ ^ 2 * freqSq z ^ (-(1 + α))) * ‖gridHat f k‖ ^ 2 := by
  have hN : (0 : ℝ) < (N : ℝ) ^ 2 :=
    pow_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))) 2
  have hterm : ∀ z ∈ Finset.univ.erase (0 : Site N),
      gridMass (fun x => f (x + z) - f x) / (freqSq z / (N : ℝ) ^ 2) ^ (1 + α) =
        ∑ k, (N : ℝ) ^ 2 * ((N : ℝ) ^ 2) ^ α *
          (‖phase N k z - 1‖ ^ 2 * freqSq z ^ (-(1 + α))) * ‖gridHat f k‖ ^ 2 := by
    intro z _
    have h1 : (freqSq z / (N : ℝ) ^ 2) ^ (1 + α) =
        freqSq z ^ (1 + α) / ((N : ℝ) ^ 2 * ((N : ℝ) ^ 2) ^ α) := by
      rw [Real.div_rpow (sobFreq_nonneg z) hN.le, Real.rpow_add hN, Real.rpow_one]
    rw [sobMass_diff, h1, div_div_eq_mul_div, Finset.sum_mul, Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Real.rpow_neg (sobFreq_nonneg z)]
    ring
  rw [diffSq, Finset.sum_congr rfl hterm, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun z _ => ?_
  have h2 : ((N : ℝ) ^ 2)⁻¹ * (N : ℝ) ^ 2 = 1 := inv_mul_cancel₀ hN.ne'
  linear_combination (((N : ℝ) ^ 2) ^ α *
    (‖phase N k z - 1‖ ^ 2 * freqSq z ^ (-(1 + α))) * ‖gridHat f k‖ ^ 2) * h2

/-- The upper comparison of the difference sum: split at `|z| = N / |k|`. -/
private lemma sobDsum_upper {N : ℕ} [NeZero N] {α : ℝ} (hα : 0 < α) (hα' : α < 1) {k : Site N}
    (hk : k ≠ 0) :
    ((N : ℝ) ^ 2) ^ α * (∑ z ∈ Finset.univ.erase (0 : Site N),
        ‖phase N k z - 1‖ ^ 2 * freqSq z ^ (-(1 + α))) ≤
      (32 * Real.pi ^ 2 * (1 + 1 / (2 - 2 * α)) + 64 / α) * freqSq k ^ α := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  have hq1 := sobFreq_one_le hk
  have hq2 := sobFreq_le k
  set q := freqSq k with hq
  have hq0 : 0 < q := by linarith
  set K := Real.sqrt q with hK
  have hK0 : 0 < K := Real.sqrt_pos.mpr hq0
  have hK2 : K ^ 2 = q := Real.sq_sqrt hq0.le
  have hK1 : 1 ≤ K := Real.one_le_sqrt.mpr hq1
  set X : ℝ := (N : ℝ) ^ 2 / q with hX
  have hX0 : 0 < X := by positivity
  set R : ℝ := N / K with hR
  have hR2 : R ^ 2 = X := by rw [hR, div_pow, hK2]
  have hR1 : 1 ≤ R := by
    have h1 : 2 ≤ X := by
      rw [hX, le_div_iff₀ hq0]
      linarith
    have h2 : 0 ≤ R := by positivity
    nlinarith
  set J := ⌊R⌋₊ with hJ
  have hJ1 : 1 ≤ J := Nat.le_floor (by exact_mod_cast hR1)
  have hJR : (J : ℝ) ≤ R := Nat.floor_le (by positivity)
  have hJR2 : R / 2 ≤ J := by
    have h1 : R < J + 1 := Nat.lt_floor_add_one R
    have h2 : (1 : ℝ) ≤ J := by exact_mod_cast hJ1
    linarith
  have hJN : J ≤ N := by
    have h1 : R ≤ N := by
      rw [hR]
      exact div_le_self hN.le hK1
    exact_mod_cast hJR.trans h1
  have hJ0 : (0 : ℝ) < J := by exact_mod_cast hJ1
  set A : ℝ := 4 * Real.pi ^ 2 * q / (N : ℝ) ^ 2 with hA
  have hA0 : 0 ≤ A := by positivity
  set g : ℕ → ℝ := fun j => if j ≤ J then A * (j : ℝ) ^ (-(2 * α))
    else 4 * (j : ℝ) ^ (-(2 + 2 * α)) with hg
  have hg0 : ∀ j, 0 ≤ g j := by
    intro j
    simp only [hg]
    split_ifs
    · exact mul_nonneg hA0 (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    · exact mul_nonneg (by norm_num) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hF : ∀ z ∈ Finset.univ.erase (0 : Site N),
      ‖phase N k z - 1‖ ^ 2 * freqSq z ^ (-(1 + α)) ≤ g (lattice_shell z) := by
    intro z hz
    have hz0 := Finset.ne_of_mem_erase hz
    have hr1 := sobFreq_one_le hz0
    have hr0 : 0 < freqSq z := by linarith
    obtain ⟨hb1, -⟩ := sobShell_bounds z
    have hj : (0 : ℝ) < lattice_shell z := by exact_mod_cast sobShell_pos hz0
    obtain ⟨h4, hsm⟩ := sobPhase_le k z
    have hpow : ∀ β : ℝ, 0 ≤ β → freqSq z ^ (-β) ≤ (lattice_shell z : ℝ) ^ (-(2 * β)) := by
      intro β hβ
      refine (Real.rpow_le_rpow_of_nonpos (pow_pos hj 2) hb1 (by linarith)).trans (le_of_eq ?_)
      rw [← Real.rpow_natCast_mul hj.le]
      congr 1
      push_cast
      ring
    simp only [hg]
    split_ifs
    · have h1 : ‖phase N k z - 1‖ ^ 2 * freqSq z ^ (-(1 + α)) ≤
          A * freqSq z * freqSq z ^ (-(1 + α)) := by
        refine mul_le_mul_of_nonneg_right (hsm.trans (le_of_eq ?_))
          (Real.rpow_nonneg hr0.le _)
        rw [hA, ← hq]
        ring
      have h2 : freqSq z * freqSq z ^ (-(1 + α)) = freqSq z ^ (-α) := by
        rw [show -α = -(1 + α) + 1 by ring, Real.rpow_add_one hr0.ne', mul_comm]
      rw [mul_assoc, h2] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left (hpow α hα.le) hA0)
    · have h1 := mul_le_mul h4 (hpow (1 + α) (by linarith)) (Real.rpow_nonneg hr0.le _)
        (by norm_num : (0 : ℝ) ≤ 4)
      refine h1.trans (le_of_eq ?_)
      ring_nf
  have hsum : (∑ z ∈ Finset.univ.erase (0 : Site N),
      ‖phase N k z - 1‖ ^ 2 * freqSq z ^ (-(1 + α))) ≤
      ∑ j ∈ Finset.Ioc 0 N, 8 * (j : ℝ) * g j := by
    refine sobShell_sum_le _ _ _ g (fun j _ => hg0 j) (fun z hz => ?_) (by simp) hF
    rw [Finset.mem_Ioc]
    exact ⟨sobShell_pos (Finset.ne_of_mem_erase hz),
      (sobShell_le z).trans (Nat.div_le_self _ _)⟩
  have hlow : ∑ j ∈ Finset.Ioc 0 J, 8 * (j : ℝ) * g j ≤
      8 * A * ((1 + 1 / (2 - 2 * α)) * (J : ℝ) ^ (2 - 2 * α)) := by
    have e : ∀ j ∈ Finset.Ioc 0 J, 8 * (j : ℝ) * g j = 8 * A * (j : ℝ) ^ (1 - 2 * α) := by
      intro j hj
      obtain ⟨hj1, hj2⟩ := Finset.mem_Ioc.mp hj
      have hj0 : (0 : ℝ) < j := Nat.cast_pos.mpr hj1
      simp only [hg, ite_eq_left hj2]
      rw [show (1 : ℝ) - 2 * α = -(2 * α) + 1 by ring, Real.rpow_add_one hj0.ne']
      ring
    rw [Finset.sum_congr rfl e, ← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h := sobSeries_low (β := 1 - 2 * α) (by linarith) J
    rwa [show (1 : ℝ) - 2 * α + 1 = 2 - 2 * α by ring] at h
  have hhigh : ∑ j ∈ Finset.Ioc J N, 8 * (j : ℝ) * g j ≤
      32 * ((J : ℝ) ^ (-(2 * α)) / (2 * α)) := by
    have e : ∀ j ∈ Finset.Ioc J N, 8 * (j : ℝ) * g j = 32 * (j : ℝ) ^ (-(1 + 2 * α)) := by
      intro j hj
      obtain ⟨hj1, -⟩ := Finset.mem_Ioc.mp hj
      have hj0 : (0 : ℝ) < j := Nat.cast_pos.mpr ((Nat.zero_le _).trans_lt hj1)
      simp only [hg, ite_eq_right (not_le.mpr hj1)]
      rw [show -(1 + 2 * α) = -(2 + 2 * α) + 1 by ring, Real.rpow_add_one hj0.ne']
      ring
    rw [Finset.sum_congr rfl e, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (sobSeries_high hα hJ1 N) (by norm_num)
  have hsplit := Finset.sum_Ioc_consecutive (fun j : ℕ => 8 * (j : ℝ) * g j) (Nat.zero_le J) hJN
  have hsq : ∀ (y : ℝ), 0 ≤ y → ∀ β : ℝ, y ^ (2 * β) = (y ^ 2) ^ β := by
    intro y hy β
    rw [← Real.rpow_natCast_mul hy]
    norm_num
  have h1 : (J : ℝ) ^ (2 - 2 * α) ≤ X * X ^ (-α) := by
    have h2 : (J : ℝ) ^ (2 - 2 * α) ≤ R ^ (2 - 2 * α) :=
      Real.rpow_le_rpow hJ0.le hJR (by linarith)
    refine h2.trans (le_of_eq ?_)
    rw [show 2 - 2 * α = 2 * (1 - α) by ring, hsq R (by positivity), hR2,
      show (1 : ℝ) - α = -α + 1 by ring, Real.rpow_add_one hX0.ne', mul_comm]
  have h3 : (J : ℝ) ^ (-(2 * α)) ≤ 4 * X ^ (-α) := by
    have h2 : (J : ℝ) ^ (-(2 * α)) ≤ (R / 2) ^ (-(2 * α)) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hJR2 (by linarith)
    have h4 : (R / 2) ^ (-(2 * α)) = X ^ (-α) * (4 : ℝ) ^ α := by
      rw [show -(2 * α) = 2 * (-α) by ring, hsq (R / 2) (by positivity), div_pow, hR2,
        Real.div_rpow hX0.le (by norm_num), show (2 : ℝ) ^ 2 = 4 by norm_num,
        Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 4), div_inv_eq_mul]
    have h5 : (4 : ℝ) ^ α ≤ 4 := by
      calc (4 : ℝ) ^ α ≤ (4 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) hα'.le
        _ = 4 := Real.rpow_one 4
    refine h2.trans ?_
    rw [h4, mul_comm 4]
    exact mul_le_mul_of_nonneg_left h5 (Real.rpow_nonneg hX0.le _)
  have hAX : A * X = 4 * Real.pi ^ 2 := by
    rw [hA, hX]
    field_simp
  have hfin : (∑ z ∈ Finset.univ.erase (0 : Site N),
      ‖phase N k z - 1‖ ^ 2 * freqSq z ^ (-(1 + α))) ≤
      (32 * Real.pi ^ 2 * (1 + 1 / (2 - 2 * α)) + 64 / α) * X ^ (-α) := by
    have hc : 0 ≤ 1 + 1 / (2 - 2 * α) := by
      have : 0 ≤ 1 / (2 - 2 * α) := div_nonneg zero_le_one (by linarith)
      linarith
    have h6 : 8 * A * ((1 + 1 / (2 - 2 * α)) * (J : ℝ) ^ (2 - 2 * α)) ≤
        32 * Real.pi ^ 2 * (1 + 1 / (2 - 2 * α)) * X ^ (-α) := by
      have h7 := mul_le_mul_of_nonneg_left h1
        (show 0 ≤ 8 * A * (1 + 1 / (2 - 2 * α)) by positivity)
      have h8 : 8 * A * (1 + 1 / (2 - 2 * α)) * (X * X ^ (-α)) =
          32 * Real.pi ^ 2 * (1 + 1 / (2 - 2 * α)) * X ^ (-α) := by
        linear_combination (8 * (1 + 1 / (2 - 2 * α)) * X ^ (-α)) * hAX
      linarith
    have h9 : 32 * ((J : ℝ) ^ (-(2 * α)) / (2 * α)) ≤ 64 / α * X ^ (-α) := by
      have h10 : 32 * ((J : ℝ) ^ (-(2 * α)) / (2 * α)) = 16 / α * (J : ℝ) ^ (-(2 * α)) := by
        field_simp
        ring
      have h11 : 64 / α * X ^ (-α) = 16 / α * (4 * X ^ (-α)) := by ring
      rw [h10, h11]
      exact mul_le_mul_of_nonneg_left h3 (by positivity)
    linarith
  have hXq : ((N : ℝ) ^ 2) ^ α * X ^ (-α) = q ^ α := by
    have hN2 : (0 : ℝ) < ((N : ℝ) ^ 2) ^ α := Real.rpow_pos_of_pos (by positivity) _
    rw [Real.rpow_neg hX0.le, hX, Real.div_rpow (by positivity) hq0.le, inv_div,
      mul_div_cancel₀ _ hN2.ne']
  have hfin' := mul_le_mul_of_nonneg_left hfin
    (Real.rpow_nonneg (show (0 : ℝ) ≤ (N : ℝ) ^ 2 by positivity) α)
  rwa [mul_left_comm (((N : ℝ) ^ 2) ^ α), hXq] at hfin'

/-- The lower comparison for `|k| ≤ N / 100`: the sum over a square of side `≍ N / |k|`. -/
private lemma sobDsum_lower_small {N : ℕ} [NeZero N] {α : ℝ} (hα : 0 < α) (hα' : α < 1)
    {k : Site N} (hk : k ≠ 0) (hsmall : 10000 * freqSq k ≤ (N : ℝ) ^ 2) :
    8 / 10000 * freqSq k ^ α ≤ ((N : ℝ) ^ 2) ^ α * (∑ z ∈ Finset.univ.erase (0 : Site N),
      ‖phase N k z - 1‖ ^ 2 * freqSq z ^ (-(1 + α))) := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  have hq1 := sobFreq_one_le hk
  set q := freqSq k with hq
  have hq0 : 0 < q := by linarith
  set K := Real.sqrt q with hK
  have hK0 : 0 < K := Real.sqrt_pos.mpr hq0
  have hK2 : K ^ 2 = q := Real.sq_sqrt hq0.le
  set X : ℝ := (N : ℝ) ^ 2 / q with hX
  have hX0 : 0 < X := by positivity
  set R : ℝ := N / (10 * K) with hR
  have hR0 : 0 < R := by positivity
  have hR2 : R ^ 2 = X / 100 := by
    rw [hR, hX, div_pow, mul_pow, hK2]
    ring
  have hR10 : 10 ≤ R := by
    have h1 : 10000 ≤ X := by
      rw [hX, le_div_iff₀ hq0]
      exact hsmall
    nlinarith
  set n := ⌊R⌋₊ with hn
  have hnR : (n : ℝ) ≤ R := Nat.floor_le hR0.le
  have hRn : R - 1 ≤ n := by
    have : R < n + 1 := Nat.lt_floor_add_one R
    linarith
  have hn9 : (9 : ℝ) ≤ n := by linarith
  have hn1 : 1 ≤ n := by exact_mod_cast le_trans (by norm_num : (1 : ℝ) ≤ 9) hn9
  have hnN : (n : ℝ) * 10 ≤ N := by
    have h1 : R ≤ N / 10 := by
      rw [hR]
      exact div_le_div_of_nonneg_left hN.le (by norm_num)
        (le_mul_of_one_le_right (by norm_num) (Real.one_le_sqrt.mpr hq1))
    linarith
  have hnN' : 2 * n < N := by
    have : (2 : ℝ) * n < N := by linarith
    exact_mod_cast this
  set B : Finset (Site N) :=
    Finset.univ.filter fun z : Site N => z ≠ 0 ∧ lattice_shell z ≤ n with hB
  have hmemB : ∀ z : Site N, z ∈ B ↔ z ≠ 0 ∧ lattice_shell z ≤ n := by
    intro z
    simp [hB]
  -- reflection and exchange of the two coordinates preserve the square
  have hneg : ∀ z ∈ B, (-z.1).valMinAbs = -z.1.valMinAbs := by
    intro z hz
    have h1 : z.1.valMinAbs.natAbs ≤ n := (le_max_left _ _).trans ((hmemB z).mp hz).2
    refine (ZMod.valMinAbs_spec _ _).mpr ⟨by rw [Int.cast_neg, ZMod.coe_valMinAbs], ?_⟩
    rw [Set.mem_Ioc]
    omega
  set w : Site N → ℝ := fun z => freqSq z ^ (-(1 + α)) with hw
  set a : Site N → ℝ := fun z => (z.1.valMinAbs : ℝ) with ha
  set b : Site N → ℝ := fun z => (z.2.valMinAbs : ℝ) with hb
  have hfreq : ∀ z : Site N, freqSq z = a z ^ 2 + b z ^ 2 := fun z => rfl
  have hshell_neg : ∀ x : ZMod N, ∀ y : ZMod N,
      lattice_shell (N := N) (-x, y) = lattice_shell (N := N) (x, y) := by
    intro x y
    simp only [lattice_shell, ZMod.natAbs_valMinAbs_neg]
  have hfreq_neg : ∀ x : ZMod N, ∀ y : ZMod N,
      freqSq (N := N) (-x, y) = freqSq (N := N) (x, y) := by
    intro x y
    have h1 := sobFreq_neg (N := N) (x, 0)
    simp only [freqSq, Prod.neg_mk, neg_zero] at h1 ⊢
    linarith
  have hcross : ∑ z ∈ B, a z * b z * w z = 0 := by
    set e : Site N ≃ Site N := (Equiv.neg (ZMod N)).prodCongr (Equiv.refl _) with he
    have hez : ∀ z : Site N, e z = (-z.1, z.2) := fun z => rfl
    have hinv : ∀ z : Site N, z ∈ B ↔ e z ∈ B := by
      intro z
      rw [hmemB, hmemB, hez, hshell_neg]
      have : (-z.1, z.2) = (0 : Site N) ↔ z = 0 := by
        simp [Prod.ext_iff]
      rw [Ne, Ne, this]
    have h1 : ∑ z ∈ B, -(a z * b z * w z) = ∑ z ∈ B, a z * b z * w z := by
      refine Finset.sum_equiv e hinv fun z hz => ?_
      have h2 : a (e z) = -a z := by
        simp only [ha, hez, hneg z hz, Int.cast_neg]
      have h3 : b (e z) = b z := rfl
      have h4 : w (e z) = w z := by
        simp only [hw, hez, hfreq_neg]
      rw [h2, h3, h4]
      ring
    rw [Finset.sum_neg_distrib] at h1
    linarith
  have hswap : ∑ z ∈ B, a z ^ 2 * w z = ∑ z ∈ B, b z ^ 2 * w z := by
    set e : Site N ≃ Site N := Equiv.prodComm (ZMod N) (ZMod N) with he
    have hinv : ∀ z : Site N, z ∈ B ↔ e z ∈ B := by
      intro z
      have h1 : lattice_shell (e z) = lattice_shell z := max_comm _ _
      have h2 : e z = 0 ↔ z = 0 := by
        rw [he]
        simp [Prod.ext_iff, and_comm]
      rw [hmemB, hmemB, h1, Ne, Ne, h2]
    refine Finset.sum_equiv e hinv fun z _ => ?_
    have h3 : b (e z) = a z := rfl
    have h4 : w (e z) = w z := by
      have : freqSq (e z) = freqSq z := add_comm _ _
      simp only [hw, this]
    rw [h3, h4]
  have htwo : 2 * ∑ z ∈ B, a z ^ 2 * w z = ∑ z ∈ B, freqSq z ^ (-α) := by
    rw [two_mul]
    nth_rewrite 2 [hswap]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun z hz => ?_
    have hr0 : 0 < freqSq z := by linarith [sobFreq_one_le ((hmemB z).mp hz).1]
    have h1 : freqSq z * w z = freqSq z ^ (-α) := by
      simp only [hw]
      rw [show -α = -(1 + α) + 1 by ring, Real.rpow_add_one hr0.ne', mul_comm]
    rw [← h1, hfreq z]
    ring
  set m : Site N → ℤ := fun z =>
    k.1.valMinAbs * z.1.valMinAbs + k.2.valMinAbs * z.2.valMinAbs with hm
  have hquad : ∑ z ∈ B, (m z : ℝ) ^ 2 * w z = q * ∑ z ∈ B, a z ^ 2 * w z := by
    have h1 : ∀ z ∈ B, (m z : ℝ) ^ 2 * w z =
        (k.1.valMinAbs : ℝ) ^ 2 * (a z ^ 2 * w z) +
          (k.2.valMinAbs : ℝ) ^ 2 * (b z ^ 2 * w z) +
          2 * (k.1.valMinAbs : ℝ) * (k.2.valMinAbs : ℝ) * (a z * b z * w z) := by
      intro z _
      simp only [hm, ha, hb]
      push_cast
      ring
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, hcross, ← hswap]
    have h2 : q = (k.1.valMinAbs : ℝ) ^ 2 + (k.2.valMinAbs : ℝ) ^ 2 := rfl
    rw [h2]
    ring
  -- the points of the square
  have hcard : 4 * n ^ 2 ≤ B.card := by
    set I := Finset.Icc (-(n : ℤ)) n with hI
    have hIc : I.card = 2 * n + 1 := by
      rw [hI, Int.card_Icc]
      omega
    have hval : ∀ x ∈ I, ((x : ZMod N)).valMinAbs = x := by
      intro x hx
      rw [hI, Finset.mem_Icc] at hx
      refine (ZMod.valMinAbs_spec _ _).mpr ⟨rfl, ?_⟩
      rw [Set.mem_Ioc]
      omega
    have h1 : ((I ×ˢ I).erase 0).card ≤ B.card := by
      refine Finset.card_le_card_of_injOn (fun p : ℤ × ℤ => ((p.1 : ZMod N), (p.2 : ZMod N)))
        (fun p hp => ?_) (fun p hp p' hp' h => ?_)
      · obtain ⟨hp0, hpI⟩ := Finset.mem_erase.mp hp
        obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hpI
        refine (hmemB _).mpr ⟨fun h => hp0 ?_, ?_⟩
        · rw [Prod.ext_iff] at h
          have e1 := hval _ hp1
          have e2 := hval _ hp2
          simp only [Prod.fst_zero, Prod.snd_zero] at h
          rw [h.1, ZMod.valMinAbs_zero] at e1
          rw [h.2, ZMod.valMinAbs_zero] at e2
          exact Prod.ext e1.symm e2.symm
        · simp only [lattice_shell, hval _ hp1, hval _ hp2]
          rw [hI, Finset.mem_Icc] at hp1 hp2
          omega
      · have hpI := Finset.mem_product.mp (Finset.mem_of_mem_erase hp)
        have hpI' := Finset.mem_product.mp (Finset.mem_of_mem_erase hp')
        rw [Prod.ext_iff] at h
        have e1 := congrArg ZMod.valMinAbs h.1
        have e2 := congrArg ZMod.valMinAbs h.2
        simp only at e1 e2
        rw [hval _ hpI.1, hval _ hpI'.1] at e1
        rw [hval _ hpI.2, hval _ hpI'.2] at e2
        exact Prod.ext e1 e2
    have h0 : (0 : ℤ × ℤ) ∈ I ×ˢ I := by
      rw [Finset.mem_product, hI, Finset.mem_Icc]
      simp
    rw [Finset.card_erase_of_mem h0, Finset.card_product, hIc] at h1
    have e : (2 * n + 1) * (2 * n + 1) = 4 * n ^ 2 + 4 * n + 1 := by ring
    omega
  have hn0 : (0 : ℝ) < n := by linarith
  have hsumlow : 2 * ((n : ℝ) ^ 2) ^ (1 - α) ≤ ∑ z ∈ B, freqSq z ^ (-α) := by
    have h1 : ∀ z ∈ B, (1 / 2 : ℝ) * ((n : ℝ) ^ 2) ^ (-α) ≤ freqSq z ^ (-α) := by
      intro z hz
      obtain ⟨hz0, hzn⟩ := (hmemB z).mp hz
      have hr0 : 0 < freqSq z := by linarith [sobFreq_one_le hz0]
      have h2 : freqSq z ≤ 2 * (n : ℝ) ^ 2 := by
        refine (sobShell_bounds z).2.trans ?_
        have h3 : (lattice_shell z : ℝ) ≤ n := by exact_mod_cast hzn
        have h4 := pow_le_pow_left₀ (Nat.cast_nonneg _) h3 2
        linarith
      refine le_trans ?_ (Real.rpow_le_rpow_of_nonpos hr0 h2 (by linarith))
      rw [Real.mul_rpow (by norm_num) (sq_nonneg _)]
      refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (sq_nonneg _) _)
      rw [Real.rpow_neg (by norm_num), one_div]
      refine inv_anti₀ (Real.rpow_pos_of_pos two_pos _) ?_
      calc (2 : ℝ) ^ α ≤ (2 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) hα'.le
        _ = 2 := Real.rpow_one 2
    have h5 := Finset.sum_le_sum h1
    rw [Finset.sum_const, nsmul_eq_mul] at h5
    refine le_trans ?_ h5
    have h6 : (4 : ℝ) * (n : ℝ) ^ 2 ≤ B.card := by exact_mod_cast hcard
    have h7 : ((n : ℝ) ^ 2) ^ (1 - α) = (n : ℝ) ^ 2 * ((n : ℝ) ^ 2) ^ (-α) := by
      rw [show (1 : ℝ) - α = -α + 1 by ring, Real.rpow_add_one (pow_pos hn0 2).ne', mul_comm]
    rw [h7]
    have h8 := mul_le_mul_of_nonneg_right h6
      (show 0 ≤ (1 / 2 : ℝ) * ((n : ℝ) ^ 2) ^ (-α) from
        mul_nonneg (by norm_num) (Real.rpow_nonneg (sq_nonneg _) _))
    linarith
  have hDsum : 16 / (N : ℝ) ^ 2 * (q * ∑ z ∈ B, a z ^ 2 * w z) ≤
      ∑ z ∈ Finset.univ.erase (0 : Site N),
        ‖phase N k z - 1‖ ^ 2 * freqSq z ^ (-(1 + α)) := by
    have hsub : B ⊆ Finset.univ.erase (0 : Site N) := by
      intro z hz
      exact Finset.mem_erase.mpr ⟨((hmemB z).mp hz).1, Finset.mem_univ _⟩
    have h0 : ∀ z : Site N, 0 ≤ w z := fun z => Real.rpow_nonneg (sobFreq_nonneg z) _
    refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hsub
      fun z _ _ => mul_nonneg (sq_nonneg _) (h0 z))
    rw [← hquad, Finset.mul_sum]
    refine Finset.sum_le_sum fun z hz => ?_
    have h1 : 16 * (m z : ℝ) ^ 2 / (N : ℝ) ^ 2 ≤ ‖phase N k z - 1‖ ^ 2 := by
      refine sobPhase_ge k z rfl ?_
      have h2 : (m z : ℝ) ^ 2 ≤ q * freqSq z := by
        rw [hq]
        simp only [hm, freqSq]
        push_cast
        nlinarith [sq_nonneg ((k.1.valMinAbs : ℝ) * z.2.valMinAbs -
          k.2.valMinAbs * z.1.valMinAbs)]
      have h3 : freqSq z ≤ 2 * (R ^ 2) := by
        refine (sobShell_bounds z).2.trans ?_
        have h4 : (lattice_shell z : ℝ) ≤ R := by
          refine le_trans ?_ hnR
          exact_mod_cast ((hmemB z).mp hz).2
        have h5 := pow_le_pow_left₀ (Nat.cast_nonneg _) h4 2
        linarith
      have h6 : q * R ^ 2 = (N : ℝ) ^ 2 / 100 := by
        rw [hR2, hX]
        field_simp
      have h7 : (m z : ℝ) ^ 2 ≤ (N : ℝ) ^ 2 / 50 := by
        have := mul_le_mul_of_nonneg_left h3 hq0.le
        linarith
      have h8 : (2 * |(m z : ℝ)|) ^ 2 ≤ (N : ℝ) ^ 2 := by
        rw [mul_pow, sq_abs]
        nlinarith
      exact (abs_le_of_sq_le_sq' h8 hN.le).2
    have h9 := mul_le_mul_of_nonneg_right h1 (h0 z)
    refine le_trans (le_of_eq ?_) h9
    ring
  have hn2 : X / 200 ≤ (n : ℝ) ^ 2 := by
    have h1 : 9 / 10 * R ≤ n := by linarith
    have h2 := pow_le_pow_left₀ (by positivity) h1 2
    have h3 : (9 / 10 * R) ^ 2 = 81 / 100 * (X / 100) := by
      rw [mul_pow, hR2]
      norm_num
    linarith
  have hpow : X * X ^ (-α) / 200 ≤ ((n : ℝ) ^ 2) ^ (1 - α) := by
    have h1 := Real.rpow_le_rpow (by positivity) hn2 (show 0 ≤ 1 - α by linarith)
    refine le_trans ?_ h1
    have h2 : X * X ^ (-α) = X ^ (1 - α) := by
      rw [show (1 : ℝ) - α = -α + 1 by ring, Real.rpow_add_one hX0.ne', mul_comm]
    rw [h2, Real.div_rpow hX0.le (by norm_num)]
    refine div_le_div_of_nonneg_left (Real.rpow_nonneg hX0.le _)
      (Real.rpow_pos_of_pos (by norm_num) _) ?_
    calc (200 : ℝ) ^ (1 - α) ≤ (200 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = 200 := Real.rpow_one 200
  have hfin : 8 / 100 * X ^ (-α) ≤ ∑ z ∈ Finset.univ.erase (0 : Site N),
      ‖phase N k z - 1‖ ^ 2 * freqSq z ^ (-(1 + α)) := by
    refine le_trans ?_ hDsum
    have h1 : X * X ^ (-α) / 200 ≤ ∑ z ∈ B, a z ^ 2 * w z := by linarith
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 16 / (N : ℝ) ^ 2 * q by positivity)
    have h3 : 16 / (N : ℝ) ^ 2 * q * (X * X ^ (-α) / 200) = 8 / 100 * X ^ (-α) := by
      rw [hX]
      field_simp
      ring
    rw [h3, mul_assoc] at h2
    exact h2
  have hXq : ((N : ℝ) ^ 2) ^ α * X ^ (-α) = q ^ α := by
    have hN2 : (0 : ℝ) < ((N : ℝ) ^ 2) ^ α := Real.rpow_pos_of_pos (by positivity) _
    rw [Real.rpow_neg hX0.le, hX, Real.div_rpow (by positivity) hq0.le, inv_div,
      mul_div_cancel₀ _ hN2.ne']
  have hfin' := mul_le_mul_of_nonneg_left hfin
    (Real.rpow_nonneg (show (0 : ℝ) ≤ (N : ℝ) ^ 2 by positivity) α)
  rw [mul_left_comm, hXq] at hfin'
  refine le_trans ?_ hfin'
  exact mul_le_mul_of_nonneg_right (by norm_num) (Real.rpow_nonneg hq0.le _)

/-- The lower comparison for `|k| > N / 100`: one unit step along a largest coordinate. -/
private lemma sobDsum_lower_large {N : ℕ} [NeZero N] {α : ℝ} (hα : 0 < α) {k : Site N}
    (hk : k ≠ 0) (hlarge : (N : ℝ) ^ 2 < 10000 * freqSq k) :
    8 / 10000 * freqSq k ^ α ≤ ((N : ℝ) ^ 2) ^ α * (∑ z ∈ Finset.univ.erase (0 : Site N),
      ‖phase N k z - 1‖ ^ 2 * freqSq z ^ (-(1 + α))) := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  have hq1 := sobFreq_one_le hk
  have hq2 := sobFreq_le k
  have hN2 : 2 ≤ N := by
    by_contra h
    have h1 : N ≤ 1 := by omega
    have h2 : (N : ℝ) ≤ 1 := by exact_mod_cast h1
    nlinarith
  have hone : ((1 : ZMod N)).valMinAbs = 1 := by
    refine (ZMod.valMinAbs_spec _ _).mpr ⟨by rw [Int.cast_one], ?_⟩
    rw [Set.mem_Ioc]
    omega
  have hone0 : (1 : ZMod N) ≠ 0 := by
    intro h
    rw [h, ZMod.valMinAbs_zero] at hone
    exact zero_ne_one hone
  have hstep : ∃ z : Site N, z ≠ 0 ∧ freqSq z = 1 ∧
      freqSq k / 2 ≤ ((k.1.valMinAbs * z.1.valMinAbs + k.2.valMinAbs * z.2.valMinAbs : ℤ) : ℝ) ^ 2 ∧
      2 * |((k.1.valMinAbs * z.1.valMinAbs + k.2.valMinAbs * z.2.valMinAbs : ℤ) : ℝ)| ≤ N := by
    have hhalf : ∀ x : ZMod N, 2 * |(x.valMinAbs : ℝ)| ≤ N := by
      intro x
      have h1 : x.valMinAbs.natAbs * 2 ≤ N :=
        (Nat.le_div_iff_mul_le two_pos).mp (ZMod.natAbs_valMinAbs_le x)
      have h2 : (x.valMinAbs.natAbs : ℝ) * 2 ≤ N := by exact_mod_cast h1
      rw [Nat.cast_natAbs, Int.cast_abs] at h2
      linarith
    have hsum : freqSq k = (k.1.valMinAbs : ℝ) ^ 2 + (k.2.valMinAbs : ℝ) ^ 2 := rfl
    rcases le_total ((k.2.valMinAbs : ℝ) ^ 2) ((k.1.valMinAbs : ℝ) ^ 2) with h | h
    · refine ⟨(1, 0), fun h0 => hone0 (congrArg Prod.fst h0), ?_, ?_, ?_⟩
      · simp [freqSq, hone]
      · simp only [hone, ZMod.valMinAbs_zero, mul_one, mul_zero, add_zero]
        linarith
      · simp only [hone, ZMod.valMinAbs_zero, mul_one, mul_zero, add_zero]
        exact hhalf _
    · refine ⟨(0, 1), fun h0 => hone0 (congrArg Prod.snd h0), ?_, ?_, ?_⟩
      · simp [freqSq, hone]
      · simp only [hone, ZMod.valMinAbs_zero, mul_one, mul_zero, zero_add]
        linarith
      · simp only [hone, ZMod.valMinAbs_zero, mul_one, mul_zero, zero_add]
        exact hhalf _
  obtain ⟨z, hz0, hz1, hzm, hzN⟩ := hstep
  have h1 := sobPhase_ge k z rfl hzN
  have h2 : 8 / 10000 ≤ ‖phase N k z - 1‖ ^ 2 := by
    refine le_trans ?_ h1
    rw [le_div_iff₀ (pow_pos hN 2)]
    linarith
  have h3 : 8 / 10000 ≤ ∑ y ∈ Finset.univ.erase (0 : Site N),
      ‖phase N k y - 1‖ ^ 2 * freqSq y ^ (-(1 + α)) := by
    have h4 : ‖phase N k z - 1‖ ^ 2 * freqSq z ^ (-(1 + α)) ≤
        ∑ y ∈ Finset.univ.erase (0 : Site N),
          ‖phase N k y - 1‖ ^ 2 * freqSq y ^ (-(1 + α)) :=
      Finset.single_le_sum
        (f := fun y : Site N => ‖phase N k y - 1‖ ^ 2 * freqSq y ^ (-(1 + α)))
        (fun y _ => mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (sobFreq_nonneg y) _))
        (Finset.mem_erase.mpr ⟨hz0, Finset.mem_univ z⟩)
    rw [hz1, Real.one_rpow, mul_one] at h4
    exact h2.trans h4
  have h5 : freqSq k ^ α ≤ ((N : ℝ) ^ 2) ^ α :=
    Real.rpow_le_rpow (sobFreq_nonneg k) (by nlinarith) hα.le
  have h6 := mul_le_mul h5 h3 (by norm_num) (Real.rpow_nonneg (sq_nonneg _) _)
  linarith

/-- The multiplier of the difference form is comparable to `⟨k⟩^{2α}`, uniformly in the mesh. -/
private lemma sobDsum_comparison {α : ℝ} (hα : 0 < α) (hα' : α < 1) : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ (N : ℕ) [NeZero N] (k : Site N),
      c * (1 + freqSq k) ^ α ≤ 1 + ((N : ℝ) ^ 2) ^ α * (∑ z ∈ Finset.univ.erase (0 : Site N),
          ‖phase N k z - 1‖ ^ 2 * freqSq z ^ (-(1 + α))) ∧
        1 + ((N : ℝ) ^ 2) ^ α * (∑ z ∈ Finset.univ.erase (0 : Site N),
          ‖phase N k z - 1‖ ^ 2 * freqSq z ^ (-(1 + α))) ≤ C * (1 + freqSq k) ^ α := by
  set C₁ : ℝ := 32 * Real.pi ^ 2 * (1 + 1 / (2 - 2 * α)) + 64 / α with hC₁
  have hC₁0 : 0 ≤ C₁ := by
    have h1 : 0 ≤ 1 / (2 - 2 * α) := div_nonneg zero_le_one (by linarith)
    have h2 : 0 ≤ 64 / α := div_nonneg (by norm_num) hα.le
    rw [hC₁]
    have h3 : 0 ≤ 32 * Real.pi ^ 2 * (1 + 1 / (2 - 2 * α)) :=
      mul_nonneg (by positivity) (by linarith)
    linarith
  refine ⟨8 / 10000, 1 + C₁, by norm_num, by linarith, fun N _ k => ?_⟩
  by_cases hk : k = 0
  · have h0 : freqSq k = 0 := by
      simp [hk, freqSq]
    have hD : (∑ z ∈ Finset.univ.erase (0 : Site N),
        ‖phase N k z - 1‖ ^ 2 * freqSq z ^ (-(1 + α))) = 0 := by
      refine Finset.sum_eq_zero fun z _ => ?_
      have : phase N k z = 1 := by
        rw [hk]
        simp [phase]
      rw [this, sub_self, norm_zero]
      ring
    rw [h0, hD, add_zero, Real.one_rpow, mul_zero, add_zero]
    exact ⟨by norm_num, by linarith⟩
  have hup := sobDsum_upper hα hα' hk
  have hlow : 8 / 10000 * freqSq k ^ α ≤ ((N : ℝ) ^ 2) ^ α *
      (∑ z ∈ Finset.univ.erase (0 : Site N),
        ‖phase N k z - 1‖ ^ 2 * freqSq z ^ (-(1 + α))) := by
    rcases le_or_gt (10000 * freqSq k) ((N : ℝ) ^ 2) with h | h
    · exact sobDsum_lower_small hα hα' hk h
    · exact sobDsum_lower_large hα hk h
  rw [← hC₁] at hup
  have hq0 := sobFreq_nonneg k
  have h1 : 1 ≤ (1 + freqSq k) ^ α := Real.one_le_rpow (by linarith) hα.le
  have h2 : freqSq k ^ α ≤ (1 + freqSq k) ^ α :=
    Real.rpow_le_rpow hq0 (by linarith) hα.le
  have h3 : (1 + freqSq k) ^ α ≤ 1 + freqSq k ^ α := by
    have := Real.rpow_add_le_add_rpow zero_le_one hq0 hα.le hα'.le
    rwa [Real.one_rpow] at this
  have h4 := mul_le_mul_of_nonneg_left h2 hC₁0
  constructor
  · linarith [Real.rpow_nonneg hq0 α]
  · linarith

/-! ### The difference form and the product estimate -/

/-- The equivalent difference form of the squared `H^α` norm, proof of Lemma 12
[gauge:product]. -/
theorem sobSq_difference {α : ℝ} (hα : 0 < α) (hα' : α < 1) : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ (N : ℕ) [NeZero N] (f : Site N → ℂ),
      c * sobSq α f ≤ gridMass f + diffSq α f ∧ gridMass f + diffSq α f ≤ C * sobSq α f := by
  obtain ⟨c, C, hc, hC, h⟩ := sobDsum_comparison hα hα'
  refine ⟨c, C, hc, hC, fun N _ f => ?_⟩
  have e : gridMass f + diffSq α f =
      ∑ k, (1 + ((N : ℝ) ^ 2) ^ α * (∑ z ∈ Finset.univ.erase (0 : Site N),
        ‖phase N k z - 1‖ ^ 2 * freqSq z ^ (-(1 + α)))) * ‖gridHat f k‖ ^ 2 := by
    rw [sobDiff_eq, ← gridHat_parseval, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [e, sobSq, Finset.mul_sum, Finset.mul_sum]
  constructor
  · refine Finset.sum_le_sum fun k _ => ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (h N k).1 (sq_nonneg _)
  · refine Finset.sum_le_sum fun k _ => ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (h N k).2 (sq_nonneg _)

/-- The Fourier coefficients of `v̄ w` are a convolution. -/
private lemma sobHat_conv {N : ℕ} [NeZero N] (v w : Site N → ℂ) (k : Site N) :
    gridHat (fun x => star (v x) * w x) k = ∑ q, star (gridHat v (q - k)) * gridHat w q := by
  have hphase : ∀ q x : Site N, phase N (q - k) x = phase N q x * star (phase N k x) := by
    intro q x
    rw [sobPhase_comm, sub_eq_add_neg, sobPhase_add, sobPhase_star, sobPhase_comm x q]
    congr 1
    simp only [phase, Prod.fst_neg, Prod.snd_neg, mul_neg, mul_comm x.1 k.1, mul_comm x.2 k.2]
  have hw : ∀ x, ∑ q, gridHat w q * phase N q x = w x := gridHat_inversion w
  calc gridHat (fun x => star (v x) * w x) k
      = ((N : ℂ) ^ 2)⁻¹ * ∑ x, star (phase N k x) *
          (star (v x) * ∑ q, gridHat w q * phase N q x) := by
        simp only [hw]
        rfl
    _ = ∑ q, (((N : ℂ) ^ 2)⁻¹ * ∑ x, star (v x) * phase N (q - k) x) * gridHat w q := by
        simp only [hphase, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun x _ => by ring
    _ = ∑ q, star (gridHat v (q - k)) * gridHat w q := by
        simp only [sobHat_star]

/-- The case `g = 1` of Lemma 12 [gauge:product], with two functions. -/
private lemma sobSq_conj_mul_le : ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) [NeZero N] (v w : Site N → ℂ),
    sobSq (1 / 4) (fun x => star (v x) * w x) ≤ C * sobSq (3 / 4) v * sobSq (3 / 4) w := by
  obtain ⟨C, hC, hconv⟩ := latticeConv_threeHalves
  refine ⟨C, hC, fun N _ v w => ?_⟩
  set A : Site N → ℝ := fun j => (1 + freqSq j) ^ (3 / 4 : ℝ) * ‖gridHat v j‖ ^ 2 with hA
  set B : Site N → ℝ := fun q => (1 + freqSq q) ^ (3 / 4 : ℝ) * ‖gridHat w q‖ ^ 2 with hB
  have hA0 : ∀ j, 0 ≤ A j := fun j =>
    mul_nonneg (Real.rpow_nonneg (sobWeight_pos j).le _) (sq_nonneg _)
  have hB0 : ∀ j, 0 ≤ B j := fun j =>
    mul_nonneg (Real.rpow_nonneg (sobWeight_pos j).le _) (sq_nonneg _)
  have hpt : ∀ k : Site N,
      (1 + freqSq k) ^ (1 / 4 : ℝ) * ‖gridHat (fun x => star (v x) * w x) k‖ ^ 2 ≤
        C * ∑ q, A (q - k) * B q := by
    intro k
    set f : Site N → ℝ := fun q =>
      (1 + freqSq (q - k)) ^ (-(3 / 4) : ℝ) * (1 + freqSq q) ^ (-(3 / 4) : ℝ) with hf
    have hf0 : ∀ q, 0 ≤ f q := fun q =>
      mul_nonneg (Real.rpow_nonneg (sobWeight_pos _).le _)
        (Real.rpow_nonneg (sobWeight_pos _).le _)
    have h1 : ‖gridHat (fun x => star (v x) * w x) k‖ ≤
        ∑ q, ‖gridHat v (q - k)‖ * ‖gridHat w q‖ := by
      rw [sobHat_conv]
      refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun q _ => ?_))
      rw [norm_mul, norm_star]
    have h2 : (∑ q, ‖gridHat v (q - k)‖ * ‖gridHat w q‖) ^ 2 ≤
        (∑ q, f q) * ∑ q, A (q - k) * B q := by
      refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun q _ => hf0 q)
        (fun q _ => mul_nonneg (hA0 _) (hB0 _)) fun q _ => le_of_eq ?_
      have e : ∀ j : Site N,
          (1 + freqSq j) ^ (-(3 / 4) : ℝ) * (1 + freqSq j) ^ (3 / 4 : ℝ) = 1 := by
        intro j
        rw [← Real.rpow_add (sobWeight_pos j), neg_add_cancel, Real.rpow_zero]
      simp only [hf, hA, hB]
      linear_combination
        (-(‖gridHat v (q - k)‖ ^ 2 * ‖gridHat w q‖ ^ 2 *
          ((1 + freqSq q) ^ (-(3 / 4) : ℝ) * (1 + freqSq q) ^ (3 / 4 : ℝ)))) * e (q - k)
        - (‖gridHat v (q - k)‖ ^ 2 * ‖gridHat w q‖ ^ 2) * e q
    have h3 : ∑ q, f q ≤ C * (1 + freqSq k) ^ (-(1 / 2) : ℝ) := by
      refine le_trans (le_of_eq (Finset.sum_congr rfl fun q _ => ?_)) (hconv N k)
      have : freqSq (q - k) = freqSq (k - q) := by
        rw [← sobFreq_neg (k - q), neg_sub]
      simp only [hf, this]
      rw [mul_comm]
    have h4 : ‖gridHat (fun x => star (v x) * w x) k‖ ^ 2 ≤
        C * (1 + freqSq k) ^ (-(1 / 2) : ℝ) * ∑ q, A (q - k) * B q := by
      refine (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans (h2.trans ?_)
      exact mul_le_mul_of_nonneg_right h3
        (Finset.sum_nonneg fun q _ => mul_nonneg (hA0 _) (hB0 _))
    refine (mul_le_mul_of_nonneg_left h4 (Real.rpow_nonneg (sobWeight_pos k).le _)).trans ?_
    have h5 : (1 + freqSq k) ^ (1 / 4 : ℝ) * (1 + freqSq k) ^ (-(1 / 2) : ℝ) ≤ 1 := by
      rw [← Real.rpow_add (sobWeight_pos k)]
      exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [sobFreq_nonneg k]) (by norm_num)
    have h6 : 0 ≤ C * ∑ q, A (q - k) * B q :=
      mul_nonneg hC.le (Finset.sum_nonneg fun q _ => mul_nonneg (hA0 _) (hB0 _))
    have h7 := mul_le_mul_of_nonneg_right h5 h6
    rw [one_mul] at h7
    refine le_trans (le_of_eq ?_) h7
    ring
  have htot : ∑ k : Site N, ∑ q, A (q - k) * B q = sobSq (3 / 4) v * sobSq (3 / 4) w := by
    rw [Finset.sum_comm]
    have h1 : ∀ q : Site N, ∑ k, A (q - k) * B q = sobSq (3 / 4) v * B q := by
      intro q
      rw [← Finset.sum_mul]
      exact congrArg (· * B q) (Equiv.sum_comp (Equiv.subLeft q) A)
    rw [Finset.sum_congr rfl fun q _ => h1 q, ← Finset.mul_sum]
    rfl
  refine (Finset.sum_le_sum fun k _ => hpt k).trans (le_of_eq ?_)
  rw [← Finset.mul_sum, htot, mul_assoc]

/-- The representative of a difference has the size of the periodic distance. -/
private lemma sobDist_valMinAbs {N : ℕ} [NeZero N] (a b : ZMod N) :
    (a - b).valMinAbs.natAbs = cyclicDist a b := by
  rw [ZMod.valMinAbs_natAbs_eq_min, cyclicDist, show b - a = -(a - b) by ring, ZMod.neg_val]
  split_ifs with h
  · simp [h]
  · rfl

/-- The distance between `x + z` and `x` is the shell index of `z` divided by `N`. -/
private lemma sobDist_add {N : ℕ} [NeZero N] (x z : Site N) :
    gridDist (x + z) x = (lattice_shell z : ℝ) / N := by
  unfold gridDist torusDist lattice_shell
  rw [← sobDist_valMinAbs, ← sobDist_valMinAbs]
  simp

/-- `N⁻² Σ_{z ≠ 0} (|z| / N)^{-1} ≤ 4`. -/
private lemma sobShell_inv_sum (N : ℕ) [NeZero N] :
    ((N : ℝ) ^ 2)⁻¹ * ∑ z ∈ Finset.univ.erase (0 : Site N), (N : ℝ) / lattice_shell z ≤ 4 := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  have h1 : ∑ z ∈ Finset.univ.erase (0 : Site N), (N : ℝ) / lattice_shell z ≤
      ∑ j ∈ Finset.Ioc 0 (N / 2), 8 * (j : ℝ) * ((N : ℝ) / j) := by
    refine sobShell_sum_le _ _ _ (fun j : ℕ => (N : ℝ) / j) (fun j _ => by positivity)
      (fun z hz => ?_) (by simp) (fun z _ => le_rfl)
    rw [Finset.mem_Ioc]
    exact ⟨sobShell_pos (Finset.ne_of_mem_erase hz), sobShell_le z⟩
  have h2 : ∑ j ∈ Finset.Ioc 0 (N / 2), 8 * (j : ℝ) * ((N : ℝ) / j) =
      ((N / 2 : ℕ) : ℝ) * (8 * N) := by
    have e : ∀ j ∈ Finset.Ioc 0 (N / 2), 8 * (j : ℝ) * ((N : ℝ) / j) = 8 * N := by
      intro j hj
      have hj0 : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.mem_Ioc.mp hj).1.ne'
      field_simp
    rw [Finset.sum_congr rfl e, Finset.sum_const, Nat.card_Ioc, Nat.sub_zero, nsmul_eq_mul]
  have h3 : ((N / 2 : ℕ) : ℝ) ≤ (N : ℝ) / 2 := Nat.cast_div_le
  rw [inv_mul_le_iff₀ (pow_pos hN 2)]
  refine h1.trans (h2.le.trans ?_)
  have h4 := mul_le_mul_of_nonneg_right h3 (show 0 ≤ 8 * (N : ℝ) by positivity)
  linarith

/-- The difference product rule: a `C^{3/4}` multiplier is bounded on the difference form of
the `H^{1/4}` norm, proof of Lemma 12 [gauge:product]. -/
private lemma sobSq_multiplier {N : ℕ} [NeZero N] (g F : Site N → ℂ) :
    gridMass (fun x => g x * F x) + diffSq (1 / 4) (fun x => g x * F x) ≤
      9 * holderNorm (3 / 4) g ^ 2 * (gridMass F + diffSq (1 / 4) F) := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  have h34 : (0 : ℝ) < 3 / 4 := by norm_num
  set M := holderNorm (3 / 4) g with hM
  have hsup : ∀ x, ‖g x‖ ≤ M := fun x => (holderNorm_bounds h34 g x x).1
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hsup 0)
  have hdist : ∀ x y, 0 ≤ gridDist (N := N) x y := by
    intro x y
    unfold gridDist
    positivity
  have hhol : ∀ x y, ‖g x - g y‖ ≤ M * gridDist x y ^ (3 / 4 : ℝ) := by
    intro x y
    obtain ⟨-, h1, -, h2⟩ := holderNorm_bounds h34 g x y
    exact h1.trans (mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg (hdist _ _) _))
  have hmass0 : ∀ u : Site N → ℂ, 0 ≤ gridMass u := by
    intro u
    unfold gridMass
    positivity
  have hmass : gridMass (fun x => g x * F x) ≤ M ^ 2 * gridMass F := by
    unfold gridMass
    rw [mul_left_comm, Finset.mul_sum (a := M ^ 2)]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => ?_)
      (inv_nonneg.mpr (sq_nonneg _))
    rw [norm_mul, mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hsup x) 2) (sq_nonneg _)
  have hterm : ∀ z ∈ Finset.univ.erase (0 : Site N),
      gridMass (fun x => g (x + z) * F (x + z) - g x * F x) /
          (freqSq z / (N : ℝ) ^ 2) ^ (1 + 1 / 4 : ℝ) ≤
        2 * M ^ 2 * (gridMass (fun x => F (x + z) - F x) /
            (freqSq z / (N : ℝ) ^ 2) ^ (1 + 1 / 4 : ℝ)) +
          2 * M ^ 2 * gridMass F * ((N : ℝ) / lattice_shell z) := by
    intro z hz
    have hz0 := Finset.ne_of_mem_erase hz
    set r : ℝ := freqSq z / (N : ℝ) ^ 2 with hr
    have hr0 : 0 < r := div_pos (by linarith [sobFreq_one_le hz0]) (pow_pos hN 2)
    have hj : (0 : ℝ) < lattice_shell z := by exact_mod_cast sobShell_pos hz0
    have hjr : ((lattice_shell z : ℝ) / N) ^ 2 ≤ r := by
      rw [hr, div_pow]
      exact div_le_div_of_nonneg_right (sobShell_bounds z).1 (sq_nonneg _)
    have hd : ((lattice_shell z : ℝ) / N) ^ (3 / 4 : ℝ) ≤ r ^ (3 / 8 : ℝ) := by
      refine le_trans (le_of_eq ?_) (Real.rpow_le_rpow (sq_nonneg _) hjr
        (show (0 : ℝ) ≤ 3 / 8 by norm_num))
      rw [← Real.rpow_natCast_mul (div_nonneg hj.le hN.le)]
      norm_num
    have hpt : ∀ x, ‖g (x + z) * F (x + z) - g x * F x‖ ^ 2 ≤
        2 * M ^ 2 * ‖F (x + z) - F x‖ ^ 2 + 2 * M ^ 2 * r ^ (3 / 4 : ℝ) * ‖F x‖ ^ 2 := by
      intro x
      have h1 : g (x + z) * F (x + z) - g x * F x =
          g (x + z) * (F (x + z) - F x) + (g (x + z) - g x) * F x := by ring
      have h2 : ‖g (x + z) - g x‖ ≤ M * r ^ (3 / 8 : ℝ) := by
        refine (hhol _ _).trans (mul_le_mul_of_nonneg_left ?_ hM0)
        rwa [sobDist_add]
      have h3 : ‖g (x + z) * F (x + z) - g x * F x‖ ≤
          M * ‖F (x + z) - F x‖ + M * r ^ (3 / 8 : ℝ) * ‖F x‖ := by
        rw [h1]
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, norm_mul]
        exact add_le_add (mul_le_mul_of_nonneg_right (hsup _) (norm_nonneg _))
          (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))
      have h4 : (r ^ (3 / 8 : ℝ)) ^ 2 = r ^ (3 / 4 : ℝ) := by
        rw [← Real.rpow_mul_natCast hr0.le]
        norm_num
      refine (pow_le_pow_left₀ (norm_nonneg _) h3 2).trans ?_
      refine add_sq_le.trans (le_of_eq ?_)
      rw [mul_pow, mul_pow, mul_pow, h4]
      ring
    have hsum : gridMass (fun x => g (x + z) * F (x + z) - g x * F x) ≤
        2 * M ^ 2 * gridMass (fun x => F (x + z) - F x) +
          2 * M ^ 2 * r ^ (3 / 4 : ℝ) * gridMass F := by
      have h5 := mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum (s := Finset.univ) fun x _ => hpt x)
        (show (0 : ℝ) ≤ ((N : ℝ) ^ 2)⁻¹ by positivity)
      refine le_trans h5 (le_of_eq ?_)
      unfold gridMass
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      ring
    have hw : r ^ (3 / 4 : ℝ) / r ^ (1 + 1 / 4 : ℝ) ≤ (N : ℝ) / lattice_shell z := by
      rw [← Real.rpow_sub hr0]
      have h6 := Real.rpow_le_rpow_of_nonpos (pow_pos (div_pos hj hN) 2) hjr
        (show (3 / 4 : ℝ) - (1 + 1 / 4) ≤ 0 by norm_num)
      refine h6.trans (le_of_eq ?_)
      rw [← Real.rpow_natCast_mul (div_nonneg hj.le hN.le),
        show ((2 : ℕ) : ℝ) * (3 / 4 - (1 + 1 / 4)) = -1 by norm_num, Real.rpow_neg_one, inv_div]
    have hD : 0 < r ^ (1 + 1 / 4 : ℝ) := Real.rpow_pos_of_pos hr0 _
    refine (div_le_div_of_nonneg_right hsum hD.le).trans ?_
    have h7 := mul_le_mul_of_nonneg_left hw
      (show 0 ≤ 2 * M ^ 2 * gridMass F from mul_nonneg (by positivity) (hmass0 F))
    refine le_trans (le_of_eq ?_) (add_le_add le_rfl h7)
    ring
  have hdiff0 : 0 ≤ diffSq (1 / 4) F := by
    refine mul_nonneg (inv_nonneg.mpr (sq_nonneg _)) (Finset.sum_nonneg fun z _ => ?_)
    exact div_nonneg (hmass0 _)
      (Real.rpow_nonneg (div_nonneg (sobFreq_nonneg z) (sq_nonneg _)) _)
  have hdiff : diffSq (1 / 4) (fun x => g x * F x) ≤
      2 * M ^ 2 * diffSq (1 / 4) F + 8 * M ^ 2 * gridMass F := by
    have h1 := mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm)
      (show (0 : ℝ) ≤ ((N : ℝ) ^ 2)⁻¹ by positivity)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h1
    have h2 := mul_le_mul_of_nonneg_left (sobShell_inv_sum N)
      (show 0 ≤ 2 * M ^ 2 * gridMass F from mul_nonneg (by positivity) (hmass0 F))
    unfold diffSq
    refine le_trans h1 ?_
    rw [mul_add, mul_left_comm, mul_left_comm (((N : ℝ) ^ 2)⁻¹) (2 * M ^ 2 * gridMass F)]
    linarith
  have h1 := mul_nonneg (sq_nonneg M) (hmass0 F)
  have h2 := mul_nonneg (sq_nonneg M) hdiff0
  linarith

/-- (3.10) [gauge:dual] with two functions and a general Hölder multiplier; the case
`g = e^{2Y}`, `v = w` is Lemma 12 [gauge:product], the general case is (8.10)
[disp:proxy:10]. -/
theorem sobSq_mul_le : ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) [NeZero N] (g v w : Site N → ℂ),
    sobSq (1 / 4) (fun x => g x * star (v x) * w x) ≤
      C * holderNorm (3 / 4) g ^ 2 * sobSq (3 / 4) v * sobSq (3 / 4) w := by
  obtain ⟨c, C, hc, hC, hdiff⟩ := sobSq_difference (α := 1 / 4) (by norm_num) (by norm_num)
  obtain ⟨C₀, hC₀, hconv⟩ := sobSq_conj_mul_le
  refine ⟨9 * C * C₀ / c, by positivity, fun N _ g v w => ?_⟩
  set F : Site N → ℂ := fun x => star (v x) * w x with hF
  have e : (fun x => g x * star (v x) * w x) = fun x => g x * F x := by
    funext x
    rw [hF, mul_assoc]
  rw [e]
  have h1 := (hdiff N (fun x => g x * F x)).1
  have h2 := (hdiff N F).2
  have h3 := sobSq_multiplier g F
  have h4 := hconv N v w
  have h5 := mul_le_mul_of_nonneg_left h2
    (show 0 ≤ 9 * holderNorm (3 / 4) g ^ 2 by positivity)
  have h6 := mul_le_mul_of_nonneg_left h4
    (show 0 ≤ 9 * holderNorm (3 / 4) g ^ 2 * C by positivity)
  have h7 : c * sobSq (1 / 4) (fun x => g x * F x) ≤
      9 * holderNorm (3 / 4) g ^ 2 * C * (C₀ * sobSq (3 / 4) v * sobSq (3 / 4) w) := by
    refine h1.trans (h3.trans (h5.trans (le_trans (le_of_eq ?_) h6)))
    ring
  have h8 : 9 * C * C₀ / c * holderNorm (3 / 4) g ^ 2 * sobSq (3 / 4) v * sobSq (3 / 4) w =
      9 * holderNorm (3 / 4) g ^ 2 * C * (C₀ * sobSq (3 / 4) v * sobSq (3 / 4) w) / c := by
    ring
  rw [h8, le_div_iff₀ hc, mul_comm]
  exact h7

/-- The Hölder norm of `e^{2Y}` is at most `e^{4T}` with `T` the Hölder norm of `Y`, proof of
Lemma 12 [gauge:product]. -/
theorem holderNorm_exp_le {N : ℕ} [NeZero N] (Y : Site N → ℝ) :
    holderNorm (3 / 4) (fun x => ((Real.exp (2 * Y x) : ℝ) : ℂ)) ≤
      Real.exp (4 * holderNorm (3 / 4) Y) := by
  have h34 : (0 : ℝ) < 3 / 4 := by norm_num
  set S := ⨆ x, ‖Y x‖ with hS
  set H := holderSemi (3 / 4) Y with hH
  have hT : holderNorm (3 / 4) Y = S + H := rfl
  have hS0 : 0 ≤ S := Real.iSup_nonneg fun x => norm_nonneg _
  have hH0 : 0 ≤ H := (holderNorm_bounds h34 Y 0 0).2.2.1
  have hYS : ∀ x, Y x ≤ S := fun x =>
    (Real.le_norm_self _).trans (le_ciSup (Finite.bddAbove_range fun z => ‖Y z‖) x)
  have hlip : ∀ a b : ℝ, b ≤ a → a ≤ S →
      |Real.exp (2 * a) - Real.exp (2 * b)| ≤ 2 * Real.exp (2 * S) * |a - b| := by
    intro a b hba haS
    have h1 : Real.exp (2 * b) ≤ Real.exp (2 * a) := Real.exp_le_exp.mpr (by linarith)
    have h2 : Real.exp (2 * a) ≤ Real.exp (2 * S) := Real.exp_le_exp.mpr (by linarith)
    have h3 : Real.exp (2 * b) = Real.exp (2 * a) * Real.exp (2 * b - 2 * a) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have h4 := Real.add_one_le_exp (2 * b - 2 * a)
    have h5 : Real.exp (2 * a) - Real.exp (2 * b) ≤ Real.exp (2 * a) * (2 * (a - b)) := by
      have := mul_le_mul_of_nonneg_left h4 (Real.exp_pos (2 * a)).le
      rw [← h3] at this
      nlinarith
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    have h6 := mul_le_mul_of_nonneg_right h2 (show 0 ≤ 2 * (a - b) by linarith)
    linarith
  have hlip' : ∀ x y, |Real.exp (2 * Y x) - Real.exp (2 * Y y)| ≤
      2 * Real.exp (2 * S) * |Y x - Y y| := by
    intro x y
    rcases le_total (Y y) (Y x) with h | h
    · exact hlip _ _ h (hYS x)
    · rw [abs_sub_comm, abs_sub_comm (Y x)]
      exact hlip _ _ h (hYS y)
  set f : Site N → ℂ := fun x => ((Real.exp (2 * Y x) : ℝ) : ℂ) with hf
  have hsup : (⨆ x, ‖f x‖) ≤ Real.exp (2 * S) := by
    refine ciSup_le fun x => ?_
    rw [hf]
    simp only [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.mpr (by linarith [hYS x])
  have hsemi : holderSemi (3 / 4) f ≤ 2 * Real.exp (2 * S) * H := by
    refine ciSup_le fun p => ?_
    have hd : 0 ≤ gridDist p.1 p.2 ^ (3 / 4 : ℝ) := by
      refine Real.rpow_nonneg ?_ _
      unfold gridDist
      positivity
    refine div_le_of_le_mul₀ hd (mul_nonneg (by positivity) hH0) ?_
    have h1 : ‖f p.1 - f p.2‖ = |Real.exp (2 * Y p.1) - Real.exp (2 * Y p.2)| := by
      simp only [hf, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have h2 : |Y p.1 - Y p.2| ≤ H * gridDist p.1 p.2 ^ (3 / 4 : ℝ) :=
      (holderNorm_bounds h34 Y p.1 p.2).2.1
    rw [h1, mul_assoc]
    exact (hlip' _ _).trans (mul_le_mul_of_nonneg_left h2 (by positivity))
  have h1 : holderNorm (3 / 4) f ≤ Real.exp (2 * S) * (2 * H + 1) := by
    refine (add_le_add hsup hsemi).trans (le_of_eq ?_)
    ring
  refine h1.trans ?_
  refine (mul_le_mul_of_nonneg_left (Real.add_one_le_exp (2 * H)) (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add, hT]
  exact Real.exp_le_exp.mpr (by linarith)

end AndersonEdge
