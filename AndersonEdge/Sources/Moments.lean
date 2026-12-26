module

public import AndersonEdge.Sources.Objects
public import Anderson2D.Flow.CommOps

/-!
# Kernel moments and commutators of the sources

§16.1 [sub:sources-1] and §16.2 [sub:sources-2]: `I_{2l}` from `J₀`, `J_{2l+2}` and the masses, and
the operator bounds of `∂^lC` and `∂^bV₁` at one state.
-/

@[expose] public section

open Matrix
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Return Anderson2D.Probe

noncomputable section

namespace AndersonEdge

variable {l : ℕ} [NeZero l]

private theorem moments_mass_nonneg {d : RespData l} (hh : 0 ≤ d.h) (a : Site l) :
    0 ≤ d.mass a := mul_nonneg hh (sq_nonneg _)

private theorem moments_rho_nonneg (d : RespData l) (a b : Site l) : 0 ≤ d.rho a b :=
  mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)

/-- Each row sum of `J_k` is at most `J_k`. -/
private theorem moments_le_J (d : RespData l) (k : ℕ) (a : Site l) :
    ∑ b, d.mass b * d.rho a b ^ (2 * k) * d.D a b ^ 2 ≤ d.J k :=
  le_ciSup (Finite.bddAbove_range
    (fun a => ∑ b, d.mass b * d.rho a b ^ (2 * k) * d.D a b ^ 2)) a

/-- `J_i ≤ J₀ + J_ν` for `i ≤ ν`, §16.1 [sub:sources-1]. -/
theorem moment_below (d : RespData l) (hh : 0 ≤ d.h) {i ν : ℕ} (hi : i ≤ ν) :
    d.J i ≤ d.J 0 + d.J ν := by
  refine ciSup_le fun a => ?_
  refine le_trans ?_ (add_le_add (moments_le_J d 0 a) (moments_le_J d ν a))
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun b _ => ?_
  have hρ := moments_rho_nonneg d a b
  have hpow : d.rho a b ^ (2 * i) ≤ 1 + d.rho a b ^ (2 * ν) := by
    rcases le_total (d.rho a b) 1 with h | h
    · exact (pow_le_one₀ hρ h).trans (le_add_of_nonneg_right (pow_nonneg hρ _))
    · exact (pow_le_pow_right₀ h (by omega)).trans (le_add_of_nonneg_left zero_le_one)
  have hw : 0 ≤ d.mass b * d.D a b ^ 2 := mul_nonneg (moments_mass_nonneg hh b) (sq_nonneg _)
  rw [Nat.mul_zero, pow_zero]
  nlinarith [mul_le_mul_of_nonneg_left hpow hw]

/-- `(1 + t)^{-4}` is at most the sum of `16^{1-n}` over the dyadic balls `t ≤ 2^n`. -/
private theorem moments_dyadic {t : ℝ} (ht : 0 ≤ t) (N : ℕ) (hN : t ≤ 2 ^ N) :
    1 / (1 + t) ^ 4 ≤ ∑ n ∈ Finset.range (N + 1), if t ≤ 2 ^ n then (16 : ℝ) / 16 ^ n else 0 := by
  have hnn : ∀ n : ℕ, (0 : ℝ) ≤ if t ≤ 2 ^ n then (16 : ℝ) / 16 ^ n else 0 := fun n => by
    split_ifs
    · positivity
    · exact le_rfl
  induction N with
  | zero =>
    rw [Finset.sum_range_one, ite_eq_left hN, pow_zero, div_one]
    exact (div_le_self zero_le_one (one_le_pow₀ (by linarith))).trans (by norm_num)
  | succ N ih =>
    rw [Finset.sum_range_succ]
    by_cases h : t ≤ 2 ^ N
    · exact (ih h).trans (le_add_of_nonneg_right (hnn _))
    · refine le_trans ?_ (le_add_of_nonneg_left (Finset.sum_nonneg fun n _ => hnn n))
      rw [ite_eq_left hN]
      have h16 : (16 : ℝ) / 16 ^ (N + 1) = 1 / (2 ^ N) ^ 4 := by
        rw [← pow_mul, mul_comm N 4, pow_mul, pow_succ, show (2 : ℝ) ^ 4 = 16 by norm_num]
        field_simp
      rw [h16]
      exact one_div_le_one_div_of_le (by positivity)
        (pow_le_pow_left₀ (by positivity) (by linarith [not_le.1 h]) 4)

/-- `∑_x c_x (1 + ρ_ax)^{-4} ≤ (64/3) K_V` from the masses of the balls of radii `2^nℓ`. -/
private theorem moments_weight {d : RespData l} (hh : 0 ≤ d.h) {KV : ℝ} (hKV0 : 0 ≤ KV)
    (hKV : ∀ a, ∀ R : ℝ, 1 ≤ R → ∑ b, (if d.rho a b ≤ R then d.mass b else 0) ≤ KV * R ^ 2)
    (a : Site l) : ∑ x, d.mass x / (1 + d.rho a x) ^ 4 ≤ 64 / 3 * KV := by
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (∑ x, d.rho a x) (one_lt_two : (1 : ℝ) < 2)
  have hx : ∀ x, d.rho a x ≤ 2 ^ N := fun x =>
    (Finset.single_le_sum (fun y _ => moments_rho_nonneg d a y) (Finset.mem_univ x)).trans hN.le
  calc ∑ x, d.mass x / (1 + d.rho a x) ^ 4
      ≤ ∑ x, ∑ n ∈ Finset.range (N + 1),
          (if d.rho a x ≤ 2 ^ n then d.mass x else 0) * (16 / 16 ^ n) := by
        refine Finset.sum_le_sum fun x _ => ?_
        rw [div_eq_mul_one_div]
        refine (mul_le_mul_of_nonneg_left (moments_dyadic (moments_rho_nonneg d a x) N (hx x))
          (moments_mass_nonneg hh x)).trans_eq ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun n _ => ?_
        split_ifs <;> ring
    _ = ∑ n ∈ Finset.range (N + 1),
          (∑ x, if d.rho a x ≤ 2 ^ n then d.mass x else 0) * (16 / 16 ^ n) := by
        rw [Finset.sum_comm]
        simp_rw [Finset.sum_mul]
    _ ≤ ∑ n ∈ Finset.range (N + 1), 16 * KV * (1 / 4) ^ n := by
        refine Finset.sum_le_sum fun n _ => ?_
        refine (mul_le_mul_of_nonneg_right (hKV a (2 ^ n) (one_le_pow₀ one_le_two))
          (by positivity)).trans_eq ?_
        have h4 : ((2 : ℝ) ^ n) ^ 2 = 4 ^ n := by
          rw [← pow_mul, mul_comm, pow_mul]
          norm_num
        rw [h4, div_pow, one_pow, show (16 : ℝ) ^ n = 4 ^ n * 4 ^ n by rw [← mul_pow]; norm_num]
        field_simp
    _ ≤ 64 / 3 * KV := by
        rw [← Finset.mul_sum, geom_sum_eq (by norm_num)]
        have h0 : (0 : ℝ) ≤ (1 / 4) ^ (N + 1) := by positivity
        have e : ((1 / 4 : ℝ) ^ (N + 1) - 1) / (1 / 4 - 1) = 4 / 3 * (1 - (1 / 4) ^ (N + 1)) := by
          ring
        rw [e]
        nlinarith [mul_nonneg hKV0 h0]

/-- `I_{2b} ≤ C(J₀ + J_ν)^{1/2}` for `2b + 2 ≤ ν`, by Cauchy–Schwarz on dyadic annuli with the mass
constant `K_V`, §16.1 [sub:sources-1]; `C` depends on `K_V` and `b` only. -/
theorem moment_kernel (KV : ℝ) (b : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ (l : ℕ) [NeZero l] (d : RespData l)
    (ν : ℕ), 0 < d.m → 0 ≤ d.h → 2 * b + 2 ≤ ν →
    (∀ a, ∀ R : ℝ, 1 ≤ R → ∑ b, (if d.rho a b ≤ R then d.mass b else 0) ≤ KV * R ^ 2) →
    d.I (2 * b) ≤ C * Real.sqrt (d.J 0 + d.J ν) := by
  have hK1 : (1 : ℝ) ≤ max KV 1 := le_max_right _ _
  have hK : (0 : ℝ) < 22 * max KV 1 := by linarith
  refine ⟨Real.sqrt (22 * max KV 1) * 2 ^ (2 * b + 2),
    mul_pos (Real.sqrt_pos.2 hK) (by positivity), ?_⟩
  intro l _ d ν hm hh hν hKV
  have hc := moments_mass_nonneg hh (d := d)
  have hD : ∀ a x, 0 ≤ d.D a x := fun a x =>
    div_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg hm.le (hc a)) (hc x))
  refine ciSup_le fun a => ?_
  have hρ : ∀ x, 0 ≤ d.rho a x := moments_rho_nonneg d a
  have hρ1 : ∀ x, 0 < 1 + d.rho a x := fun x => by linarith [hρ x]
  set T := ∑ x, d.mass x * (1 + d.rho a x) ^ (2 * b) * d.D a x with hTdef
  set u : Site l → ℝ := fun x => Real.sqrt (d.mass x) / (1 + d.rho a x) ^ 2 with hu
  set v : Site l → ℝ := fun x => Real.sqrt (d.mass x) * (1 + d.rho a x) ^ (2 * b + 2) * d.D a x
    with hv
  have huv : T = ∑ x, u x * v x := by
    refine Finset.sum_congr rfl fun x _ => ?_
    have h2 : (1 + d.rho a x) ^ 2 ≠ 0 := (pow_pos (hρ1 x) 2).ne'
    have e : u x * v x = Real.sqrt (d.mass x) * Real.sqrt (d.mass x) *
        (1 + d.rho a x) ^ (2 * b) * d.D a x := by
      simp only [hu, hv]
      rw [pow_add, div_mul_eq_mul_div, div_eq_iff h2]
      ring
    rw [e, Real.mul_self_sqrt (hc x)]
  have hu2 : ∑ x, u x ^ 2 ≤ 22 * max KV 1 := by
    have e : ∑ x, u x ^ 2 = ∑ x, d.mass x / (1 + d.rho a x) ^ 4 := by
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [hu]
      rw [div_pow, Real.sq_sqrt (hc x), ← pow_mul]
    rw [e]
    refine (moments_weight hh (zero_le_one.trans hK1) (fun a R hR => (hKV a R hR).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))) a).trans ?_
    linarith
  have hv2 : ∑ x, v x ^ 2 ≤ 2 ^ (4 * b + 4) * (d.J 0 + d.J ν) := by
    calc ∑ x, v x ^ 2 ≤ ∑ x, 2 ^ (4 * b + 4) * (d.mass x * d.rho a x ^ (2 * 0) * d.D a x ^ 2 +
          d.mass x * d.rho a x ^ (2 * ν) * d.D a x ^ 2) := by
          refine Finset.sum_le_sum fun x _ => ?_
          have hpow : (1 + d.rho a x) ^ (4 * b + 4) ≤
              2 ^ (4 * b + 4) * (1 + d.rho a x ^ (2 * ν)) := by
            have h2 : (0 : ℝ) ≤ 2 ^ (4 * b + 4) := by positivity
            have hn : 0 ≤ d.rho a x ^ (2 * ν) := pow_nonneg (hρ x) _
            rcases le_total (d.rho a x) 1 with h | h
            · exact (pow_le_pow_left₀ (hρ1 x).le (by linarith) _).trans
                (le_mul_of_one_le_right h2 (by linarith))
            · calc (1 + d.rho a x) ^ (4 * b + 4) ≤ (2 * d.rho a x) ^ (4 * b + 4) :=
                    pow_le_pow_left₀ (hρ1 x).le (by linarith) _
                _ = 2 ^ (4 * b + 4) * d.rho a x ^ (4 * b + 4) := mul_pow _ _ _
                _ ≤ 2 ^ (4 * b + 4) * (1 + d.rho a x ^ (2 * ν)) :=
                    mul_le_mul_of_nonneg_left ((pow_le_pow_right₀ h (by omega)).trans
                      (le_add_of_nonneg_left zero_le_one)) h2
          have e : v x ^ 2 = d.mass x * d.D a x ^ 2 * (1 + d.rho a x) ^ (4 * b + 4) := by
            simp only [hv]
            rw [mul_pow, mul_pow, Real.sq_sqrt (hc x), ← pow_mul,
              show (2 * b + 2) * 2 = 4 * b + 4 by ring]
            ring
          rw [e, Nat.mul_zero, pow_zero, mul_one]
          refine (mul_le_mul_of_nonneg_left hpow
            (mul_nonneg (hc x) (sq_nonneg _))).trans_eq ?_
          ring
      _ = 2 ^ (4 * b + 4) * ((∑ x, d.mass x * d.rho a x ^ (2 * 0) * d.D a x ^ 2) +
          ∑ x, d.mass x * d.rho a x ^ (2 * ν) * d.D a x ^ 2) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib]
      _ ≤ 2 ^ (4 * b + 4) * (d.J 0 + d.J ν) :=
          mul_le_mul_of_nonneg_left (add_le_add (moments_le_J d 0 a) (moments_le_J d ν a))
            (by positivity)
  have hJ : ∀ k, 0 ≤ d.J k := fun k =>
    (Finset.sum_nonneg fun x _ => mul_nonneg (mul_nonneg (hc x) (pow_nonneg (hρ x) _))
      (sq_nonneg _)).trans (moments_le_J d k a)
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v
  rw [← huv] at hCS
  have hT2 : T ^ 2 ≤ 22 * max KV 1 * (2 ^ (4 * b + 4) * (d.J 0 + d.J ν)) :=
    hCS.trans (mul_le_mul hu2 hv2 (Finset.sum_nonneg fun x _ => sq_nonneg _) hK.le)
  refine le_of_pow_le_pow_left₀ two_ne_zero
    (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (by positivity)) (Real.sqrt_nonneg _))
    (hT2.trans_eq ?_)
  rw [mul_pow, mul_pow, Real.sq_sqrt hK.le, Real.sq_sqrt (add_nonneg (hJ 0) (hJ ν)), ← pow_mul,
    show (2 * b + 2) * 2 = 4 * b + 4 by ring]
  ring

private theorem moments_opNorm_mono {M : Matrix (Site l) (Site l) ℂ} {t t' : ℝ}
    (h : OpNormLe M t) (ht : 0 ≤ t) (htt : t ≤ t') : OpNormLe M t' := fun x =>
  (h x).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht htt 2)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _))

private theorem moments_wNorm_nonneg {p : ℝ} {c : Site l → ℝ} (hc : ∀ a, 0 ≤ c a)
    (x : Site l → ℂ) : 0 ≤ wNorm p c x :=
  Real.rpow_nonneg (Finset.sum_nonneg fun a _ => mul_nonneg (Real.rpow_nonneg (hc a) _)
    (Real.rpow_nonneg (norm_nonneg _) _)) _

/-- The commutators `C_a = ∂^aC` from `2` to `2`, from `4/3,c` to `4,c` and from `2` to `4,c`, and
`‖∂^aV₁‖ ≤ C/√u`, §16.2 [sub:sources-2] before (16.2) [eq:F59], through the order `k − 3`. -/
theorem srcOp_bound (gp : GuardPar) (sc : Schedule) (δ Amin KV KJ : ℝ) (hsc : sc.Valid δ Amin)
    (hq : 0 ≤ gp.q ∧ gp.q < 1) : ∃ C : ℝ, 0 < C ∧ ∀ (l : ℕ) [NeZero l] (ν : ℕ)
    (H0 : Matrix (Site l) (Site l) ℂ) (E γ s : ℝ) (Z : Site l → ℝ) (G : Spatial.CellGrid l),
    SrcNode gp sc KV KJ ν H0 E γ s Z G → ∀ φ : Site l → ℝ, IsLip φ → ∀ (rev : Bool) (a : ℕ),
    a + 3 ≤ sc.k →
      OpNormLe (cOp (stateData' H0 E γ (Z, s)) φ a rev) C ∧
      OpNormLe (vOp (stateData' H0 E γ (Z, s)) φ a rev) (C * Real.sqrt γ) ∧
      ∀ x : Site l → ℂ,
        wNorm 4 (stateData' H0 E γ (Z, s)).mass (cOp (stateData' H0 E γ (Z, s)) φ a rev *ᵥ x) ≤
          C * wNorm (4 / 3) (stateData' H0 E γ (Z, s)).mass x ∧
        wNorm 4 (stateData' H0 E γ (Z, s)).mass (cOp (stateData' H0 E γ (Z, s)) φ a rev *ᵥ x) ≤
          C * Real.sqrt (l2sq x) := by
  obtain ⟨C₁, hC₁, h₁⟩ := comm_opBound (1 / 2) 2 gp sc δ Amin hsc hq.1 hq.2 (by norm_num)
    (by norm_num)
  obtain ⟨C₂, hC₂, h₂⟩ := comm_driftBound (1 / 2) 2 gp sc δ Amin hsc hq.1 hq.2 (by norm_num)
    (by norm_num)
  refine ⟨max C₁ C₂, lt_max_of_lt_left hC₁, ?_⟩
  intro l _ ν H0 E γ s Z G hN φ hφ rev a ha
  obtain ⟨hop, hw⟩ := h₁ l H0 E γ s Z φ rev a G hN.sym hN.energy hN.width.1 hN.width.2 hN.time
    hφ hN.dom hN.guard hN.cells hN.matrix ha
  have hv := h₂ l H0 E γ s Z φ rev a G hN.sym hN.energy hN.width.1 hN.width.2 hN.time
    hφ hN.dom hN.guard hN.cells hN.matrix ha
  obtain ⟨-, -, hm, hβ, -, -⟩ := commOps_root hN.sym hN.width.1 hN.dom
  have hc : ∀ x, 0 ≤ (stateData' H0 E γ (Z, s)).mass x := fun x =>
    moments_mass_nonneg (div_pos hβ hm).le x
  refine ⟨moments_opNorm_mono hop hC₁.le (le_max_left _ _),
    moments_opNorm_mono hv (mul_nonneg hC₂.le (Real.sqrt_nonneg _))
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _)), fun x => ?_⟩
  obtain ⟨h43, h2⟩ := hw x
  have e : sqSum x = l2sq x := by simp only [sqSum, l2sq]
  rw [e] at h2
  exact ⟨h43.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (moments_wNorm_nonneg hc _)),
    h2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _))⟩

end AndersonEdge
