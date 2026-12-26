module

public import AndersonEdge.Annular.GaussTrace
public import AndersonEdge.Annular.Quadratic

/-!
# The linear term

The variance matrix (21.8) [eq:W31] of the potential `V = uY`, and the trace moments that follow
from (21.9) [eq:lintrace].
-/

@[expose] public section

open MeasureTheory

noncomputable section

namespace AndersonEdge.Annular

section

open Anderson2D.Fourier (phase)

variable {N : ℕ} [NeZero N]

/-! ### Characters, for (21.8) [eq:W31] -/

/-- A character of the grid is multiplicative in the frequency, for (21.8) [eq:W31]. -/
private lemma linear_phase_add (k l x : Site N) :
    phase N (k + l) x = phase N k x * phase N l x := by
  simp only [phase, Prod.fst_add, Prod.snd_add, add_mul, AddChar.map_add_eq_mul]
  ring

/-- Conjugation of a character reflects the frequency, for (21.8) [eq:W31]. -/
private lemma linear_star_phase (k x : Site N) : star (phase N k x) = phase N (-k) x := by
  simp only [← starRingEnd_apply, phase, map_mul, Prod.fst_neg, Prod.snd_neg, neg_mul,
    AddChar.map_neg_eq_conj]

/-- Orthogonality of the characters in the site, for (21.8) [eq:W31]. -/
private lemma linear_orth (n m : Site N) :
    ∑ x, star (phase N n x) * phase N m x = if n = m then (N : ℂ) ^ 2 else 0 := by
  have h : ∀ x : Site N, star (phase N n x) * phase N m x = phase N (m - n) x := by
    intro x
    rw [linear_star_phase, ← linear_phase_add, neg_add_eq_sub]
  rw [Finset.sum_congr rfl fun x _ => h x, Anderson2D.Fourier.phase_sum]
  simp only [sub_eq_zero, eq_comm]

/-- The symbol of `L` is even in the frequency, §21.3 [sub:propagate-3]. -/
private lemma linear_symbol_neg (k : Site N) : gridSymbol (-k) = gridSymbol k := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have h : ∀ j : ZMod N, Real.sin (Real.pi * (-j).val / N) ^ 2 =
      Real.sin (Real.pi * j.val / N) ^ 2 := by
    intro j
    rcases eq_or_ne j 0 with rfl | hj
    · rw [neg_zero]
    · have : NeZero j := ⟨hj⟩
      have e : Real.pi * ((N : ℝ) - j.val) / N = Real.pi - Real.pi * j.val / N := by
        field_simp
      rw [ZMod.val_neg_of_ne_zero, Nat.cast_sub (ZMod.val_le j), e, Real.sin_pi_sub]
  simp only [gridSymbol, Prod.fst_neg, Prod.snd_neg, h]

/-! ### The field of one unit noise -/

/-- The coefficients of a unit noise at one site, for (21.8) [eq:W31]. -/
private lemma linear_hat_single (x k : Site N) :
    gridHat (fun y => ((N * (Pi.single x 1 : Site N → ℝ) y : ℝ) : ℂ)) k =
      (N : ℂ)⁻¹ * star (phase N k x) := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have h : ∀ y : Site N, star (phase N k y) * ((N * (Pi.single x 1 : Site N → ℝ) y : ℝ) : ℂ) =
      if y = x then (N : ℂ) * star (phase N k x) else 0 := by
    intro y
    rcases eq_or_ne y x with rfl | hy
    · rw [Pi.single_eq_same, ite_eq_left rfl]
      push_cast
      ring
    · rw [Pi.single_eq_of_ne hy, ite_eq_right hy]
      simp
  rw [gridHat, Finset.sum_congr rfl fun y _ => h y, Finset.sum_ite_eq' Finset.univ,
    ite_eq_left (Finset.mem_univ _)]
  field_simp

/-- The field of one unit noise with a real even multiplier `a` has the coefficients
`a(n) N⁻¹ conj(e_n(x))`, for (21.8) [eq:W31]. -/
private lemma linear_hat_mult (a : Site N → ℝ) (ha : ∀ k, a (-k) = a k) (x n : Site N) :
    gridHat (fun z => ((gridMult (fun k => (a k : ℂ)) (Pi.single x 1) z : ℝ) : ℂ)) n =
      (a n : ℂ) * ((N : ℂ)⁻¹ * star (phase N n x)) := by
  set c : Site N → ℂ := fun k => (a k : ℂ) * ((N : ℂ)⁻¹ * star (phase N k x)) with hc
  have hS : ∀ z, ((gridMult (fun k => (a k : ℂ)) (Pi.single x 1) z : ℝ) : ℂ) =
      ∑ k, c k * phase N k z := by
    intro z
    have h1 : gridMult (fun k => (a k : ℂ)) (Pi.single x 1) z =
        (∑ k, c k * phase N k z).re := by
      simp only [gridMult, linear_hat_single, hc]
    rw [h1]
    refine Complex.conj_eq_iff_re.mp ?_
    rw [map_sum]
    refine Fintype.sum_equiv (Equiv.neg (Site N)) _ _ fun k => ?_
    simp only [hc, Equiv.neg_apply, ha, map_mul, map_inv₀, map_natCast, starRingEnd_apply,
      star_star]
    rw [linear_star_phase (-k) x, neg_neg, linear_star_phase k z, Complex.star_def,
      Complex.conj_ofReal]
  have hN : (N : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr (NeZero.ne N))
  have horth : ∀ k, ∑ z, star (phase N n z) * (c k * phase N k z) =
      if n = k then c k * (N : ℂ) ^ 2 else 0 := by
    intro k
    have h1 : ∀ z, star (phase N n z) * (c k * phase N k z) =
        c k * (star (phase N n z) * phase N k z) := fun z => by ring
    rw [Finset.sum_congr rfl fun z _ => h1 z, ← Finset.mul_sum, linear_orth, mul_ite, mul_zero]
  calc gridHat (fun z => ((gridMult (fun k => (a k : ℂ)) (Pi.single x 1) z : ℝ) : ℂ)) n
      = ((N : ℂ) ^ 2)⁻¹ * ∑ k, ∑ z, star (phase N n z) * (c k * phase N k z) := by
        rw [gridHat, Finset.sum_comm]
        simp only [hS, Finset.mul_sum]
    _ = c n := by
        rw [Finset.sum_congr rfl fun k _ => horth k, Finset.sum_ite_eq Finset.univ,
          ite_eq_left (Finset.mem_univ _), mul_comm (c n),
          inv_mul_cancel_left₀ hN]

/-- A field with a multiplier is linear in the noise, which gives `B = Σ_j g_j A_j` of (21.9)
[eq:lintrace]. -/
private lemma linear_sum_single (a : Site N → ℂ) (X : Site N → ℝ) (z : Site N) :
    gridMult a X z = ∑ x, X x * gridMult a (Pi.single x 1) z := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have h : ∀ k, gridHat (fun y => ((N * X y : ℝ) : ℂ)) k =
      ∑ x, (X x : ℂ) * ((N : ℂ)⁻¹ * star (phase N k x)) := by
    intro k
    rw [gridHat, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    push_cast
    field_simp
  simp only [gridMult, linear_hat_single, ← Complex.re_ofReal_mul, ← Complex.re_sum]
  refine congrArg Complex.re ?_
  simp only [h, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun k _ => by ring

/-! ### The Gaussian moments of order two -/

/-- The trace of an even power of a Hermitian matrix is nonnegative, for (21.9)
[eq:lintrace]. -/
private lemma linear_trace_nonneg {B : Matrix (Site N) (Site N) ℂ} (hB : B.IsHermitian) (q : ℕ) :
    0 ≤ ((B ^ (2 * q)).trace).re := by
  open scoped ComplexOrder in
  have h := (Matrix.posSemidef_conjTranspose_mul_self (B ^ q)).trace_nonneg
  rw [Matrix.conjTranspose_pow, hB.eq, ← pow_add, ← two_mul] at h
  exact (Complex.le_def.mp h).1

/-! ### The matrices of the single sites -/

/-- (21.8) [eq:W31] through the matrices of the single sites: the matrix of `V = uY` is
`B = Σ_x X_x A_x` with Hermitian `A_x`, and `Σ_x A_x²` is diagonal with entries at most
`C (1 + log u) / (u w(k))`. -/
private lemma linear_data {A : ℝ} (hA : 0 < A) : ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) [NeZero N]
    (h u γ : ℝ) (w : Site N → ℝ), AnnRange N h u γ → CountWeight A (h * N) w →
    ∃ (M : Site N → Matrix (Site N) (Site N) ℂ) (D : Site N → ℝ),
      (∀ X, annMat w (fun x => u * corr h u γ X x) = gaussMat M X) ∧ (∀ x, (M x).IsHermitian) ∧
      (∑ x, M x * M x) = Matrix.diagonal (fun k => (D k : ℂ)) ∧
      ∀ k, 0 ≤ D k ∧ D k ≤ C * (1 + Real.log u) / (u * w k) := by
  obtain ⟨C1, hC1, H1⟩ := sum_inv_le hA
  obtain ⟨A', hA', H2⟩ := countWeight_periodic
  obtain ⟨C2, hC2, H3⟩ := sum_pow_le hA' 2
  refine ⟨2 * (C1 + C2), by positivity, fun N _ h u γ w hR hw => ?_⟩
  have hh := hR.h_pos
  have hu1 := hR.one_le_u
  have hu0 : 0 < u := lt_of_lt_of_le one_pos hu1
  have hγ : 0 ≤ γ := le_trans (by norm_num) hR.half_le
  have hR1 := hR.side
  have hR0 : 0 < h * N := lt_of_lt_of_le one_pos hR1
  have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hw0 : ∀ k, 0 < w k := fun k =>
    lt_of_lt_of_le (inv_pos.mpr (mul_pos hA hR0)) (hw.lower k)
  -- the multiplier of the corrector
  set a : Site N → ℝ := fun k =>
    Real.sqrt γ / (h * Real.sqrt u * N * (u + gridSymbol k / (h * N) ^ 2)) with ha
  have heven : ∀ k, a (-k) = a k := fun k => by simp only [ha, linear_symbol_neg]
  have hY : ∀ X, corr h u γ X = gridMult (fun k => (a k : ℂ)) X := fun X => by
    simp only [corr, ha]
  set M : Site N → Matrix (Site N) (Site N) ℂ := fun x =>
    annMat w (fun z => u * corr h u γ (Pi.single x 1) z) with hM
  set D : Site N → ℝ := fun k => ∑ j, (u * a (k - j)) ^ 2 / (w k * w j) with hD
  have hhat : ∀ x n : Site N,
      gridHat (fun z => ((u * corr h u γ (Pi.single x 1) z : ℝ) : ℂ)) n =
        ((u * a n : ℝ) : ℂ) * ((N : ℂ)⁻¹ * star (phase N n x)) := by
    intro x n
    have h1 : gridHat (fun z => ((u * corr h u γ (Pi.single x 1) z : ℝ) : ℂ)) n =
        (u : ℂ) * gridHat (fun z =>
          ((gridMult (fun k => (a k : ℂ)) (Pi.single x 1) z : ℝ) : ℂ)) n := by
      simp only [gridHat, hY, Complex.ofReal_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun z _ => by ring
    rw [h1, linear_hat_mult a heven, Complex.ofReal_mul]
    ring
  have hMe : ∀ x k j, M x k j = ((u * a (k - j) : ℝ) : ℂ) * ((N : ℂ)⁻¹ * star (phase N (k - j) x)) /
      ((Real.sqrt (w k * w j) : ℝ) : ℂ) := by
    intro x k j
    simp only [hM, annMat, Matrix.of_apply, hhat]
  refine ⟨M, D, fun X => ?_, fun x => (annMat_form hh hw0 _).1, ?_, fun k => ⟨?_, ?_⟩⟩
  -- linearity in the noise
  · have hsum : ∀ n : Site N, gridHat (fun z => ((u * corr h u γ X z : ℝ) : ℂ)) n =
        ∑ x, (X x : ℂ) * gridHat (fun z => ((u * corr h u γ (Pi.single x 1) z : ℝ) : ℂ)) n := by
      intro n
      have h1 : ∀ z, ((u * corr h u γ X z : ℝ) : ℂ) =
          ∑ x, (X x : ℂ) * ((u * corr h u γ (Pi.single x 1) z : ℝ) : ℂ) := by
        intro z
        rw [hY, linear_sum_single]
        simp only [hY, Complex.ofReal_mul, Complex.ofReal_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun x _ => by ring
      simp only [gridHat, h1, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun z _ => by ring
    ext k j
    simp only [gaussMat, hM, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, annMat,
      Matrix.of_apply]
    rw [hsum, Finset.sum_div]
    exact Finset.sum_congr rfl fun x _ => mul_div_assoc _ _ _
  -- the sum of the squares is diagonal
  · ext k j
    have hinner : ∀ l, ∑ x, M x k l * M x l j =
        if k = j then (((u * a (k - l)) ^ 2 / (w k * w l) : ℝ) : ℂ) else 0 := by
      intro l
      set c : ℂ := ((u * a (k - l) : ℝ) : ℂ) * (N : ℂ)⁻¹ / ((Real.sqrt (w k * w l) : ℝ) : ℂ) *
        (((u * a (l - j) : ℝ) : ℂ) * (N : ℂ)⁻¹ / ((Real.sqrt (w l * w j) : ℝ) : ℂ)) with hc
      have h1 : ∀ x, M x k l * M x l j =
          c * (star (phase N (k - l) x) * phase N (j - l) x) := by
        intro x
        have h2 : star (phase N (l - j) x) = phase N (j - l) x := by
          rw [linear_star_phase, neg_sub]
        rw [hMe, hMe, h2, hc]
        ring
      rw [Finset.sum_congr rfl fun x _ => h1 x, ← Finset.mul_sum, linear_orth]
      simp only [sub_left_inj]
      split_ifs with hkj
      · subst hkj
        have e1 : a (l - k) = a (k - l) := by rw [← heven (k - l), neg_sub]
        have e2 : ((Real.sqrt (w k * w l) : ℝ) : ℂ) * ((Real.sqrt (w l * w k) : ℝ) : ℂ) =
            (w k : ℂ) * (w l : ℂ) := by
          rw [mul_comm (w l), ← Complex.ofReal_mul, Real.mul_self_sqrt
            (mul_nonneg (hw0 k).le (hw0 l).le), Complex.ofReal_mul]
        rw [hc, e1, div_mul_div_comm, e2]
        push_cast
        field_simp
      · rw [mul_zero]
    have hL : (∑ x, M x * M x) k j = ∑ l, ∑ x, M x k l * M x l j := by
      rw [Matrix.sum_apply, Finset.sum_comm]
      simp only [Matrix.mul_apply]
    rw [hL, Finset.sum_congr rfl fun l _ => hinner l, Matrix.diagonal_apply]
    split_ifs with hkj
    · simp only [hD, Complex.ofReal_sum]
    · rw [Finset.sum_const_zero]
  · exact Finset.sum_nonneg fun j _ => div_nonneg (sq_nonneg _) (mul_nonneg (hw0 k).le (hw0 j).le)
  -- the bound of the entries
  · set F : Site N → ℝ := fun n => (perW (h * N * Real.sqrt u) n ^ 2)⁻¹ with hF
    have hsymb : ∀ n : Site N, 0 ≤ gridSymbol n := fun n => by
      unfold gridSymbol
      positivity
    have hper : ∀ n : Site N, 1 ≤ perW (h * N * Real.sqrt u) n := fun n =>
      le_add_of_nonneg_right (div_nonneg (hsymb n) (sq_nonneg _))
    have hF0 : ∀ n, 0 ≤ F n := fun n => inv_nonneg.mpr (sq_nonneg _)
    have hF1 : ∀ n, F n ≤ 1 := fun n => inv_le_one_of_one_le₀ (one_le_pow₀ (hper n))
    have hterm : ∀ j : Site N, (u * a (k - j)) ^ 2 / (w k * w j) =
        γ / (u * (h * N) ^ 2 * w k) * ((w j)⁻¹ * F (k - j)) := by
      intro j
      have hs : 0 ≤ gridSymbol (k - j) / (h * N) ^ 2 :=
        div_nonneg (hsymb _) (sq_nonneg _)
      have e : perW (h * N * Real.sqrt u) (k - j) =
          (u + gridSymbol (k - j) / (h * N) ^ 2) / u := by
        unfold perW
        rw [mul_pow (h * N), Real.sq_sqrt hu0.le]
        field_simp
      have hsu : Real.sqrt u ≠ 0 := (Real.sqrt_pos.mpr hu0).ne'
      have hus : u + gridSymbol (k - j) / (h * N) ^ 2 ≠ 0 := by positivity
      have e2 : (u * a (k - j)) ^ 2 =
          u * γ / ((h * N) ^ 2 * (u + gridSymbol (k - j) / (h * N) ^ 2) ^ 2) := by
        simp only [ha]
        generalize gridSymbol (k - j) / (h * N) ^ 2 = s at hus ⊢
        rw [mul_pow, div_pow, Real.sq_sqrt hγ, mul_pow, mul_pow, mul_pow h, Real.sq_sqrt hu0.le]
        field_simp
      have hwk := (hw0 k).ne'
      have hwj := (hw0 j).ne'
      rw [e2, hF]
      simp only [e]
      generalize gridSymbol (k - j) / (h * N) ^ 2 = s at hus ⊢
      field_simp
    have hlog : 0 ≤ Real.log u := Real.log_nonneg hu1
    have hside : 1 ≤ h * N * Real.sqrt u :=
      one_le_mul_of_one_le_of_one_le hR1 (Real.one_le_sqrt.mpr hu1)
    have hmass : ∑ n, F n ≤ C2 * (h * N) ^ 2 * u := by
      have h1 := (H3 N _ _ hside (H2 N _ hside)).2 le_rfl hper
      rwa [mul_pow (h * N), Real.sq_sqrt hu0.le, ← mul_assoc] at h1
    have hsum : ∑ j, (w j)⁻¹ * F (k - j) ≤ (C1 + C2) * (h * N) ^ 2 * (1 + Real.log u) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j => w j ≤ u)]
      have low : ∑ j with w j ≤ u, (w j)⁻¹ * F (k - j) ≤
          C1 * (h * N) ^ 2 * (1 + Real.log u) :=
        (Finset.sum_le_sum fun j _ =>
          mul_le_of_le_one_right (inv_nonneg.mpr (hw0 j).le) (hF1 _)).trans
          (H1 N _ w hR1 hw u hu1)
      have high : ∑ j with ¬ w j ≤ u, (w j)⁻¹ * F (k - j) ≤ C2 * (h * N) ^ 2 := by
        have h1 : ∑ j with ¬ w j ≤ u, (w j)⁻¹ * F (k - j) ≤ ∑ j, u⁻¹ * F (k - j) := by
          refine (Finset.sum_le_sum fun j hj => ?_).trans
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun j _ _ =>
              mul_nonneg (inv_nonneg.mpr hu0.le) (hF0 _))
          exact mul_le_mul_of_nonneg_right
            (inv_anti₀ hu0 (not_le.mp (Finset.mem_filter.mp hj).2).le) (hF0 _)
        have h2 : ∑ j, F (k - j) = ∑ n, F n := Equiv.sum_comp (Equiv.subLeft k) F
        refine h1.trans ?_
        rw [← Finset.mul_sum, h2, inv_mul_le_iff₀ hu0]
        exact hmass.trans_eq (mul_comm _ _)
      have h3 : C2 * (h * N) ^ 2 ≤ C2 * (h * N) ^ 2 * (1 + Real.log u) :=
        le_mul_of_one_le_right (by positivity) (by linarith)
      linarith
    have hDk : D k = γ / (u * (h * N) ^ 2 * w k) * ∑ j, (w j)⁻¹ * F (k - j) := by
      simp only [hD, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => hterm j
    have hwk := (hw0 k).ne'
    have hR' : h * (N : ℝ) ≠ 0 := hR0.ne'
    rw [hDk]
    refine (mul_le_mul_of_nonneg_left hsum (div_nonneg hγ
      (mul_nonneg (mul_nonneg hu0.le (sq_nonneg _)) (hw0 k).le))).trans ?_
    have e : γ / (u * (h * N) ^ 2 * w k) * ((C1 + C2) * (h * N) ^ 2 * (1 + Real.log u)) =
        γ * (C1 + C2) * (1 + Real.log u) / (u * w k) := by
      generalize h * (N : ℝ) = R at hR' ⊢
      field_simp
    rw [e]
    have hC : 0 ≤ C1 + C2 := by positivity
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hR.le_two hC) (by linarith))
      (mul_nonneg hu0.le (hw0 k).le)

end

/-- (21.9) [eq:lintrace] with (21.8) [eq:W31] inserted, for every `q ≥ 1`. -/
theorem corrV_trace_le {A : ℝ} (hA : 0 < A) : ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) [NeZero N] (h u γ : ℝ)
    (w : Site N → ℝ), AnnRange N h u γ → CountWeight A (h * N) w → ∀ q : ℕ, 1 ≤ q →
    ∫ X, ((annMat w (fun x => u * corr h u γ X x) ^ (2 * q)).trace).re ∂noiseLaw N ≤
      (2 * q - 1 : ℝ) ^ q * (C * (1 + Real.log u) / u) ^ q * ∑ k, (w k ^ q)⁻¹ := by
  obtain ⟨C, hC, H⟩ := linear_data hA
  refine ⟨C, hC, fun N _ h u γ w hR hw q hq => ?_⟩
  obtain ⟨M, D, hB, hM, hsq, hD⟩ := H N h u γ w hR hw
  have h1 : ∫ X, ((gaussMat M X ^ (2 * q)).trace).re ∂noiseLaw N ≤
      (2 * q - 1 : ℝ) ^ q * (((∑ x, M x * M x) ^ q).trace).re := gaussMat_trace_le hM hq
  have htr : (((∑ x, M x * M x) ^ q).trace).re = ∑ k, D k ^ q := by
    rw [hsq, Matrix.diagonal_pow, Matrix.trace_diagonal, Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Pi.pow_apply, ← Complex.ofReal_pow, Complex.ofReal_re]
  have h2q : (0 : ℝ) ≤ 2 * q - 1 := by
    have : (1 : ℝ) ≤ q := by exact_mod_cast hq
    linarith
  have hsum : ∑ k, D k ^ q ≤ (C * (1 + Real.log u) / u) ^ q * ∑ k, (w k ^ q)⁻¹ := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    refine (pow_le_pow_left₀ (hD k).1 (hD k).2 q).trans_eq ?_
    rw [← div_div, div_eq_mul_inv (C * (1 + Real.log u) / u), mul_pow, inv_pow]
  simp only [hB]
  rw [htr] at h1
  rw [mul_assoc]
  exact h1.trans (mul_le_mul_of_nonneg_left hsum (pow_nonneg h2q q))

/-- The form of the linear term at a threshold `η`, from (21.9) [eq:lintrace] with any `q ≥ 1`: the
case `q = 3` is used in §21.3 [sub:propagate-3], the case `q = 24` in §45.2 [sub:packet-2]. -/
theorem corrV_form_tail {A : ℝ} (hA : 0 < A) : ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) [NeZero N] (h u γ : ℝ)
    (w : Site N → ℝ), AnnRange N h u γ → CountWeight A (h * N) w → ∀ q : ℕ, 1 ≤ q →
    ∀ η : ℝ, 0 < η → noiseLaw N {X | ¬ FormLe h w (fun x => u * corr h u γ X x) η} ≤
      ENNReal.ofReal ((2 * q - 1 : ℝ) ^ q * (C * (1 + Real.log u) / (u * η ^ 2)) ^ q *
        ∑ k, (w k ^ q)⁻¹) := by
  obtain ⟨C, hC, H⟩ := linear_data hA
  obtain ⟨C', hC', H'⟩ := corrV_trace_le hA
  refine ⟨C', hC', fun N _ h u γ w hR hw q hq η hη => ?_⟩
  obtain ⟨M, D, hB, hM, -, -⟩ := H N h u γ w hR hw
  have hR0 : 0 < h * N := lt_of_lt_of_le one_pos hR.side
  have hw0 : ∀ k, 0 < w k := fun k =>
    lt_of_lt_of_le (inv_pos.mpr (mul_pos hA hR0)) (hw.lower k)
  have : IsProbabilityMeasure (noiseLaw N) := by
    unfold noiseLaw
    infer_instance
  have hint : Integrable (fun X => ((gaussMat M X ^ (2 * q)).trace).re) (noiseLaw N) :=
    (gaussMat_parts M hq).1
  have hmean := H' N h u γ w hR hw q hq
  simp only [hB] at hmean
  have hBh : ∀ X, (gaussMat M X).IsHermitian := fun X => by
    rw [← hB]
    exact (annMat_form hR.h_pos hw0 _).1
  -- a form that is not bounded by `η` has a large trace
  have hsub : {X | ¬ FormLe h w (fun x => u * corr h u γ X x) η} ⊆
      {X | η ^ (2 * q) ≤ ((gaussMat M X ^ (2 * q)).trace).re} := by
    intro X hX
    by_contra hc
    refine hX fun f g => ?_
    have hT : ((gaussMat M X ^ (2 * q)).trace).re ≤ η ^ (2 * q) := (not_le.mp hc).le
    have hnorm : ∀ f : Site N → ℂ,
        ∑ k, ‖((h * N * Real.sqrt (w k) : ℝ) : ℂ) * gridHat f k‖ ^ 2 = wForm (h * N) w f := by
      intro f
      rw [wForm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, mul_pow,
        Real.sq_sqrt (hw0 k).le]
      ring
    have hnn : ∀ f : Site N → ℂ, 0 ≤ wForm (h * N) w f := fun f => by
      rw [← hnorm]
      positivity
    have h1 := form_pow_le_trace (hBh X) hq
      (fun k => ((h * N * Real.sqrt (w k) : ℝ) : ℂ) * gridHat f k)
      (fun k => ((h * N * Real.sqrt (w k) : ℝ) : ℂ) * gridHat g k)
    rw [hnorm, hnorm] at h1
    rw [(annMat_form hR.h_pos hw0 (fun x => u * corr h u γ X x)).2 f g, hB]
    have hsq : ∀ x : ℝ, 0 ≤ x → Real.sqrt x ^ (2 * q) = x ^ q := fun x hx => by
      rw [pow_mul, Real.sq_sqrt hx]
    have h2 : (η * (Real.sqrt (wForm (h * N) w f) * Real.sqrt (wForm (h * N) w g))) ^ (2 * q) =
        η ^ (2 * q) * (wForm (h * N) w f ^ q * wForm (h * N) w g ^ q) := by
      rw [mul_pow, mul_pow, hsq _ (hnn f), hsq _ (hnn g)]
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg hη.le
      (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))) (by omega : 2 * q ≠ 0)).mp ?_
    rw [h2]
    exact h1.trans (mul_le_mul_of_nonneg_right hT
      (mul_nonneg (pow_nonneg (hnn f) q) (pow_nonneg (hnn g) q)))
  have hmarkov := mul_meas_ge_le_integral_of_nonneg (μ := noiseLaw N)
    (f := fun X => ((gaussMat M X ^ (2 * q)).trace).re)
    (Filter.Eventually.of_forall fun X => linear_trace_nonneg (hBh X) q) hint (η ^ (2 * q))
  refine (measure_mono hsub).trans ?_
  rw [← ofReal_measureReal]
  refine ENNReal.ofReal_le_ofReal ?_
  have e : (2 * q - 1 : ℝ) ^ q * (C' * (1 + Real.log u) / (u * η ^ 2)) ^ q * ∑ k, (w k ^ q)⁻¹ =
      ((2 * q - 1 : ℝ) ^ q * (C' * (1 + Real.log u) / u) ^ q * ∑ k, (w k ^ q)⁻¹) /
        η ^ (2 * q) := by
    rw [← div_div, div_pow (C' * (1 + Real.log u) / u), ← pow_mul]
    ring
  rw [e, le_div_iff₀' (pow_pos hη _)]
  exact hmarkov.trans hmean

end AndersonEdge.Annular
