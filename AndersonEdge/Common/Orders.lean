module

public import AndersonEdge.Leg.Record

/-!
# The finite recursion of orders and constants

§25.1 [sub:common-path-1]: the low constants are propagated forwards, then the high orders are
requested backwards, then the high constants and the thresholds are chosen forwards.
-/

@[expose] public section

open Matrix
open Anderson2D Anderson2D.Flow Anderson2D.Spatial

noncomputable section

namespace AndersonEdge

/-- The low orders of an interval with `R` returns left, §25.1 [sub:common-path-1]: zero and the
even orders from `60` to `120 + 4R`. -/
def lowOrd (R : ℕ) : Finset ℕ := insert 0 ((Finset.Icc 60 (120 + 4 * R)).filter Even)

/-- The elements of `lowOrd R`. -/
private theorem mem_lowOrd {R j : ℕ} :
    j ∈ lowOrd R ↔ j = 0 ∨ (60 ≤ j ∧ j ≤ 120 + 4 * R) ∧ Even j := by
  simp only [lowOrd, Finset.mem_insert, Finset.mem_filter, Finset.mem_Icc]

/-- The list `lowOrd R` is a list of low orders of Proposition 17 [pr:continuation], and it grows
with `R`. -/
theorem lowOrd_ok (R : ℕ) : (0 ∈ lowOrd R ∧ 60 ∈ lowOrd R ∧ ∀ j ∈ lowOrd R, j = 0 ∨ 60 ≤ j) ∧
    lowOrd R ⊆ lowOrd (R + 1) := by
  refine ⟨⟨mem_lowOrd.2 (Or.inl rfl), mem_lowOrd.2 (Or.inr ⟨⟨le_rfl, by omega⟩, 30, rfl⟩),
    fun j hj => ?_⟩, fun j hj => ?_⟩
  · rcases mem_lowOrd.1 hj with h | h
    · exact Or.inl h
    · exact Or.inr h.1.1
  · rcases mem_lowOrd.1 hj with h | ⟨⟨h1, h2⟩, h3⟩
    · exact mem_lowOrd.2 (Or.inl h)
    · exact mem_lowOrd.2 (Or.inr ⟨⟨h1, by omega⟩, h3⟩)

/-- The recursion of §25.1 [sub:common-path-1] has no circle. In a step the constants `c'` depend on
`c` only, the high order `k` on `c` and on the order `k'` requested after the step, and `C'` on all
of these and on `C`. Then all choices are made at once for `N` steps: the low constants forwards,
the orders backwards from the last one, the high constants forwards. The exponents and thresholds
of the steps stand after these choices, inside `Step`. -/
theorem chain_constants {Lo : Type*} (N : ℕ) (Pr : ℕ → Lo → Prop)
    (Step : ℕ → Lo → Lo → ℕ → ℕ → ℝ → ℝ → Prop)
    (h : ∀ ν < N, ∀ c, Pr ν c → ∃ c', Pr (ν + 1) c' ∧ ∀ k', ∃ k, ∀ C, ∃ C', Step ν c c' k k' C C')
    (c₀ : Lo) (h₀ : Pr 0 c₀) :
    ∃ c : ℕ → Lo, c 0 = c₀ ∧ (∀ ν ≤ N, Pr ν (c ν)) ∧ ∀ kf : ℕ, ∃ k : ℕ → ℕ, k N = kf ∧
      ∀ C₀ : ℝ, ∃ C : ℕ → ℝ, C 0 = C₀ ∧
        ∀ ν < N, Step ν (c ν) (c (ν + 1)) (k ν) (k (ν + 1)) (C ν) (C (ν + 1)) := by
  have low : ∀ M ≤ N, ∃ c : ℕ → Lo, c 0 = c₀ ∧ (∀ ν ≤ M, Pr ν (c ν)) ∧
      ∀ ν < M, ∀ k', ∃ k, ∀ C, ∃ C', Step ν (c ν) (c (ν + 1)) k k' C C' := by
    intro M
    induction M with
    | zero =>
      refine fun _ => ⟨fun _ => c₀, rfl, fun ν hν => ?_, fun ν hν => absurd hν (Nat.not_lt_zero ν)⟩
      rw [Nat.le_zero.mp hν]
      exact h₀
    | succ M ih =>
      intro hM
      obtain ⟨c, h0, hP, hQ⟩ := ih (Nat.le_of_succ_le hM)
      obtain ⟨c', hP', hQ'⟩ := h M hM (c M) (hP M le_rfl)
      have old : ∀ ν ≤ M, Function.update c (M + 1) c' ν = c ν := fun ν hν =>
        Function.update_of_ne (by omega) _ _
      refine ⟨Function.update c (M + 1) c', (old 0 (Nat.zero_le M)).trans h0, fun ν hν => ?_,
        fun ν hν => ?_⟩
      · rcases Nat.le_succ_iff.mp hν with hν | rfl
        · rw [old ν hν]
          exact hP ν hν
        · rw [Nat.succ_eq_add_one, Function.update_self]
          exact hP'
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hν with hν | rfl
        · rw [old ν hν.le, old (ν + 1) hν]
          exact hQ ν hν
        · rw [old ν le_rfl, Function.update_self]
          exact hQ'
  obtain ⟨c, h0, hP, hQ⟩ := low N le_rfl
  have orders : ∀ M ≤ N, ∀ kf : ℕ, ∃ k : ℕ → ℕ, k M = kf ∧
      ∀ ν < M, ∀ C, ∃ C', Step ν (c ν) (c (ν + 1)) (k ν) (k (ν + 1)) C C' := by
    intro M
    induction M with
    | zero => exact fun _ kf => ⟨fun _ => kf, rfl, fun ν hν => absurd hν (Nat.not_lt_zero ν)⟩
    | succ M ih =>
      intro hM kf
      obtain ⟨km, hkm⟩ := hQ M hM kf
      obtain ⟨k, hk, hS⟩ := ih (Nat.le_of_succ_le hM) km
      have old : ∀ ν ≤ M, Function.update k (M + 1) kf ν = k ν := fun ν hν =>
        Function.update_of_ne (by omega) _ _
      refine ⟨Function.update k (M + 1) kf, Function.update_self _ _ _, fun ν hν => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hν with hν | rfl
      · rw [old ν hν.le, old (ν + 1) hν]
        exact hS ν hν
      · rw [old ν le_rfl, Function.update_self, hk]
        exact hkm
  refine ⟨c, h0, hP, fun kf => ?_⟩
  obtain ⟨k, hk, hS⟩ := orders N le_rfl kf
  refine ⟨k, hk, fun C₀ => ?_⟩
  have high : ∀ M ≤ N, ∃ C : ℕ → ℝ, C 0 = C₀ ∧
      ∀ ν < M, Step ν (c ν) (c (ν + 1)) (k ν) (k (ν + 1)) (C ν) (C (ν + 1)) := by
    intro M
    induction M with
    | zero => exact fun _ => ⟨fun _ => C₀, rfl, fun ν hν => absurd hν (Nat.not_lt_zero ν)⟩
    | succ M ih =>
      intro hM
      obtain ⟨C, hC0, hC⟩ := ih (Nat.le_of_succ_le hM)
      obtain ⟨C', hC'⟩ := hS M hM (C M)
      have old : ∀ ν ≤ M, Function.update C (M + 1) C' ν = C ν := fun ν hν =>
        Function.update_of_ne (by omega) _ _
      refine ⟨Function.update C (M + 1) C', (old 0 (Nat.zero_le M)).trans hC0, fun ν hν => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hν with hν | rfl
      · rw [old ν hν.le, old (ν + 1) hν]
        exact hC ν hν
      · rw [old ν le_rfl, Function.update_self]
        exact hC'
  exact high N le_rfl

variable {l : ℕ} [NeZero l]

/-- The scaled distance of (B) [eq:regular] is nonnegative. -/
private theorem orders_rho_nonneg (d : RespData l) (a b : Site l) : 0 ≤ d.rho a b :=
  mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)

/-- A smaller order costs the sum of the extreme ones, (B) [eq:regular]: `J_i ≤ J_0 + J_j` for
`i ≤ j`. -/
theorem moment_between {d : RespData l} (hc : ∀ x, 0 ≤ d.mass x) {i j : ℕ} (hij : i ≤ j) :
    d.J i ≤ d.J 0 + d.J j := by
  have hpow : ∀ x : ℝ, 0 ≤ x → x ^ (2 * i) ≤ x ^ (2 * 0) + x ^ (2 * j) := fun x hx => by
    rw [Nat.mul_zero, pow_zero]
    rcases le_total x 1 with h1 | h1
    · exact (pow_le_one₀ hx h1).trans (le_add_of_nonneg_right (pow_nonneg hx _))
    · exact (pow_le_pow_right₀ h1 (Nat.mul_le_mul_left 2 hij)).trans
        (le_add_of_nonneg_left zero_le_one)
  have hsup : ∀ (k : ℕ) (a : Site l),
      (∑ b, d.mass b * d.rho a b ^ (2 * k) * d.D a b ^ 2) ≤ d.J k := fun k a =>
    le_ciSup (f := fun a => ∑ b, d.mass b * d.rho a b ^ (2 * k) * d.D a b ^ 2)
      (Finite.bddAbove_range _) a
  refine ciSup_le fun a => ?_
  refine le_trans ?_ (add_le_add (hsup 0 a) (hsup j a))
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun b _ => ?_
  rw [← add_mul, ← mul_add]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hpow _ (orders_rho_nonneg d a b)) (hc b)) (sq_nonneg _)

/-- The weighted norm of (B) [eq:regular] with `p = 4` is monotone in the absolute values. -/
private theorem wNorm_four_mono {c : Site l → ℝ} (hc : ∀ a, 0 ≤ c a) {x z : Site l → ℂ}
    (h : ∀ a, ‖x a‖ ≤ ‖z a‖) : wNorm 4 c x ≤ wNorm 4 c z := by
  have hterm : ∀ (w : Site l → ℂ) (a : Site l), 0 ≤ c a ^ (1 - (4 : ℝ) / 2) * ‖w a‖ ^ (4 : ℝ) :=
    fun w a => mul_nonneg (Real.rpow_nonneg (hc a) _) (Real.rpow_nonneg (norm_nonneg _) _)
  refine Real.rpow_le_rpow (Finset.sum_nonneg fun a _ => hterm x a)
    (Finset.sum_le_sum fun a _ => ?_) (by norm_num)
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) (h a) (by norm_num))
    (Real.rpow_nonneg (hc a) _)

/-- The weighted cell bound of (B) [eq:regular] holds at every smaller order. -/
theorem cellWeighted_anti {d : RespData l} (hc : ∀ x, 0 ≤ d.mass x) {i j : ℕ} (hij : i ≤ j)
    {C : ℝ} (hC : 0 ≤ C) {G : CellGrid l} (h : CellWeighted d j C G) : CellWeighted d i C G := by
  intro S hS I x
  refine le_trans (wNorm_four_mono hc fun y => ?_) (h S hS I x)
  have hρ : 0 ≤ Probe.rhoSet d (Probe.cellSet G I) y := by
    unfold Probe.rhoSet
    split_ifs with hB
    · exact Finset.le_inf' hB _ fun b _ => orders_rho_nonneg d y b
    · exact le_rfl
  have h1 : 1 ≤ 1 + Probe.rhoSet d (Probe.cellSet G I) y := le_add_of_nonneg_right hρ
  have h0 := zero_le_one.trans h1
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (pow_nonneg h0 _), Real.norm_of_nonneg (pow_nonneg h0 _)]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h1 hij) (norm_nonneg _)

end AndersonEdge
