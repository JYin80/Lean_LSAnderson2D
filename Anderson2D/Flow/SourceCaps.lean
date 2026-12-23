module

public import Anderson2D.Flow.SourceDrift
public import Anderson2D.Flow.SourceDiv
public import Anderson2D.Flow.SourceNets
public import Anderson2D.Flow.FieldEnvelope
public import Anderson2D.Flow.DerivCaps

/-!
# Source variables, thresholds and the state estimates of the restricted sources

The tested source variables and pairings of the restricted sources, the thresholds chosen in
increasing order, the low kernel moments, the moment interpolation, the joint caps of the
pairings and the initial ratios at a restart.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Grid Anderson2D.Probe

noncomputable section

namespace Anderson2D.Flow

section Objects

variable {l : ℕ} [NeZero l]

/-- The tested normalized source variables of §9.1.10 at one state: `N_j/B`,
`F_j/B²`, and both signs of both components of `A_j/B_{η,ξ}`. -/
def srcVar (d : RespData l) (κ : ℝ) (φ : Site l → ℝ) (j : ℕ) (rev : Bool) (η ξ : Site l → ℂ)
    (k : Fin 6) : ℝ :=
  ![normN d κ φ j rev ξ, normF d κ φ j rev ξ, (normA d κ φ j rev η ξ).re,
    -(normA d κ φ j rev η ξ).re, (normA d κ φ j rev η ξ).im, -(normA d κ φ j rev η ξ).im] k

/-- The pairing `η*G'ξ` of §9.1.10–§9.1.11: its imaginary part
(`im = true`) or its real part. At `η = ξ` the imaginary part is `R_s(ξ)`. -/
def pairVar (d : RespData l) (im : Bool) (η ξ : Site l → ℂ) : ℝ :=
  cond im (star η ⬝ᵥ (gPr d *ᵥ ξ)).im (star η ⬝ᵥ (gPr d *ᵥ ξ)).re

/-- Partial sums `S_j = ∑_{d<j} H_d` of the thresholds of the drift inequality for `N_j/B`, chosen
in increasing `j` (§9.1.10): `H_0 = 1` and `H_j = (800/49)(C'_j S_j + 1)`. -/
def srcThrS (C1 : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | j + 1 => srcThrS C1 j + (if j = 0 then 1 else 800 / 49 * (C1 j * srcThrS C1 j + 1))

/-- The threshold `H_j` of `N_j/B` (§9.1.10). -/
def srcThrN (C1 : ℕ → ℝ) (j : ℕ) : ℝ := srcThrS C1 (j + 1) - srcThrS C1 j

/-- The threshold `H'_j = (50/3)(C''_j² (∑_{d≤j} H_d)²/2 + 1)` of `F_j/B²` (§9.1.10). -/
def srcThrF (C1 C2 : ℕ → ℝ) (j : ℕ) : ℝ :=
  50 / 3 * (C2 j ^ 2 * srcThrS C1 (j + 1) ^ 2 / 2 + 1)

/-- The thresholds depend on `C'_d` for `d < j` only. -/
theorem srcThrS_congr (C C' : ℕ → ℝ) (j : ℕ) (h : ∀ d < j, C d = C' d) :
    srcThrS C j = srcThrS C' j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [srcThrS]
    rw [ih fun d hd => h d (by omega), h j (by omega)]

/-- The partial sums are the sums of the thresholds. -/
theorem srcThrS_sum (C1 : ℕ → ℝ) (j : ℕ) :
    ∑ d ∈ Finset.range j, srcThrN C1 d = srcThrS C1 j := by
  unfold srcThrN
  rw [Finset.sum_range_sub (srcThrS C1) j]
  simp [srcThrS]

/-- The threshold `H_j` in closed form. -/
theorem srcThrN_def (C1 : ℕ → ℝ) (j : ℕ) :
    srcThrN C1 j = if j = 0 then 1 else 800 / 49 * (C1 j * srcThrS C1 j + 1) := by
  simp only [srcThrN, srcThrS]
  ring

/-- For `C'_d ≥ 0` the partial sums are nonnegative and every threshold is at least `1`. -/
theorem srcThrN_ge (C1 : ℕ → ℝ) (hC : ∀ d, 0 ≤ C1 d) (j : ℕ) :
    0 ≤ srcThrS C1 j ∧ 1 ≤ srcThrN C1 j := by
  have hS : ∀ j, 0 ≤ srcThrS C1 j := by
    intro j
    induction j with
    | zero => simp [srcThrS]
    | succ j ih =>
      simp only [srcThrS]
      have := mul_nonneg (hC j) ih
      split_ifs <;> nlinarith
  refine ⟨hS j, ?_⟩
  rw [srcThrN_def]
  have := mul_nonneg (hC j) (hS j)
  split_ifs <;> nlinarith

/-- The threshold `H_j`, `j ≥ 1`, satisfies the condition of `srcDiv_Ndrift` with equality. -/
theorem srcThrN_eq (C1 : ℕ → ℝ) (j : ℕ) (hj : 1 ≤ j) :
    800 / 49 * (C1 j * (∑ d ∈ Finset.range j, srcThrN C1 d) + 1) ≤ srcThrN C1 j := by
  rw [srcThrS_sum, srcThrN_def]
  simp [show j ≠ 0 by omega]

/-- The threshold `H'_j` satisfies the condition of `srcDiv_Fdrift` with equality. -/
theorem srcThrF_eq (C1 C2 : ℕ → ℝ) (j : ℕ) :
    50 / 3 * (C2 j ^ 2 * (∑ d ∈ Finset.range (j + 1), srcThrN C1 d) ^ 2 / 2 + 1) ≤
      srcThrF C1 C2 j := by
  rw [srcThrS_sum]
  rfl

end Objects


section LowKernelAux

variable {l : ℕ} [NeZero l]

/-- The mass `c_a = h y_a²` is nonnegative for `h ≥ 0`. -/
private theorem srcCaps_mass_nonneg {d : RespData l} (hh : 0 ≤ d.h) (a : Site l) :
    0 ≤ d.mass a :=
  mul_nonneg hh (sq_nonneg _)

/-- `D_ab ≥ 0` for `𝔪 > 0`, `h ≥ 0`. -/
private theorem srcCaps_D_nonneg {d : RespData l} (hm : 0 < d.m) (hh : 0 ≤ d.h) (a b : Site l) :
    0 ≤ d.D a b :=
  div_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg hm.le (srcCaps_mass_nonneg hh a))
    (srcCaps_mass_nonneg hh b))

/-- `ρ_ab ≥ 0`. -/
private theorem srcCaps_rho_nonneg (d : RespData l) (a b : Site l) : 0 ≤ d.rho a b :=
  mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)

/-- `∑_{n<N} (n+1)^{−118} ≤ 2`. -/
private theorem srcCaps_zeta (N : ℕ) : ∑ n ∈ Finset.range N, 1 / ((n : ℝ) + 1) ^ 118 ≤ 2 := by
  have h : ∀ N : ℕ, ∑ n ∈ Finset.range N, 1 / ((n : ℝ) + 1) ^ 118 ≤ 2 - 2 / ((N : ℝ) + 1) := by
    intro N
    induction N with
    | zero => norm_num
    | succ N ih =>
      rw [Finset.sum_range_succ]
      have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
      have h1 : 1 / ((N : ℝ) + 1) ^ 118 ≤ 1 / ((N : ℝ) + 1) ^ 2 :=
        one_div_le_one_div_of_le (by positivity)
          (pow_le_pow_right₀ (by linarith) (by norm_num))
      have h2 : 1 / ((N : ℝ) + 1) ^ 2 ≤ 2 / ((N : ℝ) + 1) - 2 / (((N + 1 : ℕ) : ℝ) + 1) := by
        have e : 2 / ((N : ℝ) + 1) - 2 / (((N + 1 : ℕ) : ℝ) + 1) =
            2 / (((N : ℝ) + 1) * ((N : ℝ) + 2)) := by
          push_cast
          field_simp
          ring
        rw [e, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      linarith
  exact (h N).trans (by linarith [show 0 ≤ 2 / ((N : ℝ) + 1) by positivity])

/-- Layer cake with the mass clause `c(B_{Rℓ}) ≤ K_V R²`: `∫_{ρ>1} ρ^{−120} dc ≤ 8K_V⁺`
(§9.1.7 [sc-A17-7]). -/
private theorem srcCaps_layer {d : RespData l} (hh : 0 ≤ d.h) {KV : ℝ}
    (hKV : ∀ a, ∀ R : ℝ, 1 ≤ R → ∑ b, (if d.rho a b ≤ R then d.mass b else 0) ≤ KV * R ^ 2)
    (a : Site l) :
    ∑ x, (if d.rho a x ≤ 1 then 0 else d.mass x / d.rho a x ^ 120) ≤ 8 * max KV 0 := by
  have hc := srcCaps_mass_nonneg hh (d := d)
  set N : ℕ := ∑ x, ⌊d.rho a x⌋₊ + 1 with hN
  have hpt : ∀ x, (if d.rho a x ≤ 1 then 0 else d.mass x / d.rho a x ^ 120) ≤
      ∑ n ∈ Finset.range N,
        (if d.rho a x ≤ (n : ℝ) + 2 then d.mass x else 0) / ((n : ℝ) + 1) ^ 120 := fun x => by
    have hsum : ∀ n ∈ Finset.range N, 0 ≤
        (if d.rho a x ≤ (n : ℝ) + 2 then d.mass x else 0) / ((n : ℝ) + 1) ^ 120 :=
      fun n _ => div_nonneg (by split_ifs; exacts [hc x, le_rfl]) (by positivity)
    by_cases h1 : d.rho a x ≤ 1
    · rw [ite_eq_left h1]
      exact Finset.sum_nonneg hsum
    · rw [ite_eq_right h1]
      push Not at h1
      have hfl : 1 ≤ ⌊d.rho a x⌋₊ := Nat.floor_pos.2 h1.le
      obtain ⟨n0, hn0⟩ : ∃ n0 : ℕ, n0 + 1 = ⌊d.rho a x⌋₊ := ⟨⌊d.rho a x⌋₊ - 1, by omega⟩
      have hmem : n0 ∈ Finset.range N := by
        refine Finset.mem_range.2 ?_
        have := Finset.single_le_sum (f := fun x => ⌊d.rho a x⌋₊) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ x)
        omega
      have hle : d.rho a x ≤ (n0 : ℝ) + 2 := by
        have := (Nat.lt_floor_add_one (d.rho a x)).le
        rw [← hn0] at this
        push_cast at this
        linarith
      have hge : (n0 : ℝ) + 1 ≤ d.rho a x := by
        have := Nat.floor_le (srcCaps_rho_nonneg d a x)
        rw [← hn0] at this
        push_cast at this
        exact this
      refine le_trans ?_ (Finset.single_le_sum (f := fun n : ℕ =>
        (if d.rho a x ≤ (n : ℝ) + 2 then d.mass x else 0) / ((n : ℝ) + 1) ^ 120) hsum hmem)
      rw [ite_eq_left hle]
      exact div_le_div_of_nonneg_left (hc x) (by positivity)
        (pow_le_pow_left₀ (by positivity) hge 120)
  calc ∑ x, (if d.rho a x ≤ 1 then 0 else d.mass x / d.rho a x ^ 120)
      ≤ ∑ x, ∑ n ∈ Finset.range N,
          (if d.rho a x ≤ (n : ℝ) + 2 then d.mass x else 0) / ((n : ℝ) + 1) ^ 120 :=
        Finset.sum_le_sum fun x _ => hpt x
    _ = ∑ n ∈ Finset.range N,
          (∑ x, if d.rho a x ≤ (n : ℝ) + 2 then d.mass x else 0) / ((n : ℝ) + 1) ^ 120 := by
        rw [Finset.sum_comm]
        simp_rw [Finset.sum_div]
    _ ≤ ∑ n ∈ Finset.range N, 4 * max KV 0 * (1 / ((n : ℝ) + 1) ^ 118) := by
        refine Finset.sum_le_sum fun n _ => ?_
        have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        have h1 : (∑ x, if d.rho a x ≤ (n : ℝ) + 2 then d.mass x else 0) ≤
            max KV 0 * ((n : ℝ) + 2) ^ 2 :=
          (hKV a _ (by linarith)).trans
            (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
        have h2 : ((n : ℝ) + 2) ^ 2 ≤ 4 * ((n : ℝ) + 1) ^ 2 := by nlinarith
        rw [div_le_iff₀ (by positivity)]
        calc (∑ x, if d.rho a x ≤ (n : ℝ) + 2 then d.mass x else 0)
            ≤ max KV 0 * (4 * ((n : ℝ) + 1) ^ 2) :=
              h1.trans (mul_le_mul_of_nonneg_left h2 (le_max_right _ _))
          _ = 4 * max KV 0 * (1 / ((n : ℝ) + 1) ^ 118) * ((n : ℝ) + 1) ^ 120 := by
              have : (0 : ℝ) < (n : ℝ) + 1 := by positivity
              field_simp
    _ = 4 * max KV 0 * ∑ n ∈ Finset.range N, 1 / ((n : ℝ) + 1) ^ 118 := by
        rw [Finset.mul_sum]
    _ ≤ 4 * max KV 0 * 2 :=
        mul_le_mul_of_nonneg_left (srcCaps_zeta N) (by positivity [le_max_right KV 0])
    _ = 8 * max KV 0 := by ring

/-- Cauchy–Schwarz for the sum `∑ c w D` with weights `w`, `e > 0`:
`(∑ c w D)² ≤ (∑ c (w/e)²)(∑ c D² e²)`. -/
private theorem srcCaps_cs {ι : Type*} (s : Finset ι) (c D w e : ι → ℝ) (hc : ∀ i, 0 ≤ c i)
    (he : ∀ i ∈ s, 0 < e i) :
    (∑ i ∈ s, c i * w i * D i) ^ 2 ≤
      (∑ i ∈ s, c i * (w i / e i) ^ 2) * ∑ i ∈ s, c i * D i ^ 2 * e i ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq s (fun i => Real.sqrt (c i) * (w i / e i))
    (fun i => Real.sqrt (c i) * D i * e i)
  have e1 : ∀ i ∈ s, Real.sqrt (c i) * (w i / e i) * (Real.sqrt (c i) * D i * e i) =
      c i * w i * D i := fun i hi => by
    have hs : Real.sqrt (c i) * Real.sqrt (c i) = c i := Real.mul_self_sqrt (hc i)
    have := (he i hi).ne'
    calc _ = (Real.sqrt (c i) * Real.sqrt (c i)) * w i * D i * (e i / e i) := by ring
      _ = c i * w i * D i := by rw [hs, div_self this, mul_one]
  have e2 : ∀ i, (Real.sqrt (c i) * (w i / e i)) ^ 2 = c i * (w i / e i) ^ 2 := fun i => by
    rw [mul_pow, Real.sq_sqrt (hc i)]
  have e3 : ∀ i, (Real.sqrt (c i) * D i * e i) ^ 2 = c i * D i ^ 2 * e i ^ 2 := fun i => by
    rw [mul_pow, mul_pow, Real.sq_sqrt (hc i)]
  rw [Finset.sum_congr rfl e1] at h
  simpa only [e2, e3] using h

end LowKernelAux

section PairCapsAux

variable {l : ℕ} [NeZero l]

/-- A finite combination `∑ᵢ (αᵢFᵢ + βᵢGᵢ)` with constant coefficients of functions with joint caps
`K` has the joint cap `(∑ᵢ (|αᵢ| + |βᵢ|)) K`. -/
private theorem srcCaps_jointCap_lin {ι : Type*} [Fintype ι] (F G : ι → (Site l → ℝ) × ℝ → ℝ)
    (α β : ι → ℝ) {Z : Site l → ℝ} {s r K : ℝ} (hF : ∀ i, JointCap (F i) Z s r K)
    (hG : ∀ i, JointCap (G i) Z s r K) :
    JointCap (fun p => ∑ i, (α i * F i p + β i * G i p)) Z s r
      ((∑ i, (|α i| + |β i|)) * K) := by
  intro Z' s' hZ hs
  have hcd : ∀ i, ContDiffAt ℝ 3 (fun p => α i * F i p + β i * G i p) (Z', s') := fun i =>
    (contDiffAt_const.mul (hF i Z' s' hZ hs).1).add (contDiffAt_const.mul (hG i Z' s' hZ hs).1)
  refine ⟨ContDiffAt.sum fun i _ => hcd i, fun n hn => ?_⟩
  have hn3 : n ≤ 3 := (Finset.mem_Icc.1 hn).2
  have hle : ((n : ℕ) : WithTop ℕ∞) ≤ 3 := by exact_mod_cast hn3
  have hFn : ∀ i, ContDiffAt ℝ n (F i) (Z', s') := fun i => ((hF i Z' s' hZ hs).1).of_le hle
  have hGn : ∀ i, ContDiffAt ℝ n (G i) (Z', s') := fun i => ((hG i Z' s' hZ hs).1).of_le hle
  have e1 : ∀ i, iteratedFDeriv ℝ n (fun p => α i * F i p + β i * G i p) (Z', s') =
      α i • iteratedFDeriv ℝ n (F i) (Z', s') + β i • iteratedFDeriv ℝ n (G i) (Z', s') :=
    fun i => by
      have h1 : iteratedFDeriv ℝ n (fun p => α i * F i p) (Z', s') =
          α i • iteratedFDeriv ℝ n (F i) (Z', s') :=
        iteratedFDeriv_const_smul_apply' (a := α i) (f := F i) (hFn i)
      have h2 : iteratedFDeriv ℝ n (fun p => β i * G i p) (Z', s') =
          β i • iteratedFDeriv ℝ n (G i) (Z', s') :=
        iteratedFDeriv_const_smul_apply' (a := β i) (f := G i) (hGn i)
      calc iteratedFDeriv ℝ n (fun p => α i * F i p + β i * G i p) (Z', s')
          = iteratedFDeriv ℝ n ((fun p => α i * F i p) + (fun p => β i * G i p)) (Z', s') := rfl
        _ = iteratedFDeriv ℝ n (fun p => α i * F i p) (Z', s') +
            iteratedFDeriv ℝ n (fun p => β i * G i p) (Z', s') :=
            iteratedFDeriv_add_apply (contDiffAt_const.mul (hFn i)) (contDiffAt_const.mul (hGn i))
        _ = _ := by rw [h1, h2]
  rw [iteratedFDeriv_fun_sum_apply fun i _ => (contDiffAt_const.mul (hFn i)).add
    (contDiffAt_const.mul (hGn i))]
  simp only [e1]
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  refine (norm_add_le _ _).trans ?_
  have hFb := (hF i Z' s' hZ hs).2 n hn
  have hGb := (hG i Z' s' hZ hs).2 n hn
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left hFb (abs_nonneg _))
    (mul_le_mul_of_nonneg_left hGb (abs_nonneg _))

/-- A joint cap is monotone in the bound. -/
private theorem srcCaps_jointCap_mono {F : (Site l → ℝ) × ℝ → ℝ} {Z : Site l → ℝ} {s r K K' : ℝ}
    (h : JointCap F Z s r K) (hK : K ≤ K') : JointCap F Z s r K' :=
  fun Z' s' hZ hs => ⟨(h Z' s' hZ hs).1, fun i hi => ((h Z' s' hZ hs).2 i hi).trans hK⟩

/-- The pairing `η*G'ξ` as a combination of the real and imaginary parts of the entries of `G'`
with constant coefficients (§9.1.10 [sc-A17-10]). -/
private theorem srcCaps_pair_eq (d : RespData l) (im : Bool) (η ξ : Site l → ℂ) :
    pairVar d im η ξ = ∑ ab : Site l × Site l,
      ((if im then (star (η ab.1) * ξ ab.2).im else (star (η ab.1) * ξ ab.2).re) *
          (gPr d ab.1 ab.2).re +
        (if im then (star (η ab.1) * ξ ab.2).re else -(star (η ab.1) * ξ ab.2).im) *
          (gPr d ab.1 ab.2).im) := by
  have hsum : star η ⬝ᵥ (gPr d *ᵥ ξ) =
      ∑ ab : Site l × Site l, gPr d ab.1 ab.2 * (star (η ab.1) * ξ ab.2) := by
    calc star η ⬝ᵥ (gPr d *ᵥ ξ) = ∑ a, ∑ b, gPr d a b * (star (η a) * ξ b) := by
          simp only [dotProduct, mulVec, Pi.star_apply, Finset.mul_sum]
          exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
      _ = ∑ ab : Site l × Site l, gPr d ab.1 ab.2 * (star (η ab.1) * ξ ab.2) :=
          (Fintype.sum_prod_type (f := fun ab : Site l × Site l =>
            gPr d ab.1 ab.2 * (star (η ab.1) * ξ ab.2))).symm
  unfold pairVar
  rw [hsum]
  cases im
  · simp only [Complex.re_sum, Complex.mul_re, Bool.false_eq_true, ite_false, Bool.cond_false]
    refine Finset.sum_congr rfl fun ab _ => ?_
    ring
  · simp only [Complex.im_sum, Complex.mul_im, ite_true, Bool.cond_true]
    refine Finset.sum_congr rfl fun ab _ => ?_
    ring

/-- `∑ᵢ ‖xᵢ‖ ≤ V` when `∑ᵢ ‖xᵢ‖² ≤ V` and the number of sites is at most `V`. -/
private theorem srcCaps_sum_norm_le (x : Site l → ℂ) {V : ℝ} (hl : (l : ℝ) ^ 2 ≤ V)
    (hx : ∑ a, ‖x a‖ ^ 2 ≤ V) : ∑ a, ‖x a‖ ≤ V := by
  have hcard : (Fintype.card (Site l) : ℝ) = (l : ℝ) ^ 2 := by
    simp [Site, Fintype.card_prod, ZMod.card, sq]
  have h1 : ∀ a, 2 * ‖x a‖ ≤ 1 + ‖x a‖ ^ 2 := fun a => by nlinarith [sq_nonneg (‖x a‖ - 1)]
  have h2 : 2 * ∑ a, ‖x a‖ ≤ ∑ a, (1 + ‖x a‖ ^ 2) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun a _ => h1 a
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    hcard] at h2
  linarith

end PairCapsAux

section InitAux

variable {l : ℕ} [NeZero l]

/-- The iterated commutator multiplies the entries by powers of `w_x − w_y`. -/
private theorem srcCaps_comm_apply (w : Site l → ℝ) (M : Matrix (Site l) (Site l) ℂ) (j : ℕ)
    (x y : Site l) : (commW w)^[j] M x y = ((w x - w y : ℝ) : ℂ) ^ j * M x y := by
  induction j with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', commW, Matrix.sub_apply, diagonal_mul, mul_diagonal, ih]
    push_cast
    ring

/-- `G'_j = (𝔪/β) Y^{−1/2} C_j Y^{−1/2}` entrywise, `Y = diag y`, in either orientation
(§9.1.8 [sc-A17-8]). -/
private theorem srcCaps_gj_entry (d : RespData l) (φ : Site l → ℝ) (j : ℕ) (rev : Bool)
    (hβ : 0 < d.β) (hy : ∀ a, 0 < d.y a) (x z : Site l) :
    gj d (lipW d φ) j rev x z =
      ((d.m / d.β * (Real.sqrt (d.y x))⁻¹ * (Real.sqrt (d.y z))⁻¹ : ℝ) : ℂ) *
        cOp d φ j rev x z := by
  unfold gj cOp
  rw [srcCaps_comm_apply, srcCaps_comm_apply]
  have hx : ((Real.sqrt (d.y x) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (hy x)).ne'
  have hz : ((Real.sqrt (d.y z) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (hy z)).ne'
  have hb : (d.β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hβ.ne'
  cases rev
  · simp only [Bool.false_eq_true, ite_false, gPr, RespData.C, Matrix.smul_apply, of_apply,
      smul_eq_mul]
    push_cast
    field_simp
  · simp only [ite_true, Matrix.conjTranspose_apply, gPr, RespData.C, Matrix.smul_apply, of_apply,
      smul_eq_mul, star_mul', Complex.star_def, Complex.conj_ofReal]
    push_cast
    field_simp

/-- The rescaled vector `Y^{−1/2}ξ`, `Y = diag y`. -/
def sourceCaps_T (d : RespData l) (ξ : Site l → ℂ) : Site l → ℂ :=
  fun z => (((Real.sqrt (d.y z))⁻¹ : ℝ) : ℂ) * ξ z

/-- `z_j(ξ) = h^{−1/2} C_j Y^{−1/2}ξ` (§9.1.8 [sc-A17-8]). -/
private theorem srcCaps_zj_eq (d : RespData l) (φ : Site l → ℝ) (j : ℕ) (rev : Bool)
    (hh : 0 ≤ d.h) (hβ : 0 < d.β) (hy : ∀ a, 0 < d.y a) (ξ : Site l → ℂ) :
    zj d (lipW d φ) j rev ξ = ((Real.sqrt d.h * (d.m / d.β) : ℝ) : ℂ) •
      (cOp d φ j rev *ᵥ sourceCaps_T d ξ) := by
  funext x
  have hc : Real.sqrt (d.h * d.y x) * (d.m / d.β * (Real.sqrt (d.y x))⁻¹) =
      Real.sqrt d.h * (d.m / d.β) := by
    have h1 : Real.sqrt (d.y x) ≠ 0 := (Real.sqrt_pos.2 (hy x)).ne'
    rw [Real.sqrt_mul hh]
    field_simp
  have hc' : ((Real.sqrt (d.h * d.y x) : ℝ) : ℂ) *
      ((d.m / d.β * (Real.sqrt (d.y x))⁻¹ : ℝ) : ℂ) =
      ((Real.sqrt d.h * (d.m / d.β) : ℝ) : ℂ) := by
    exact_mod_cast hc
  simp only [zj, Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, sourceCaps_T]
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [srcCaps_gj_entry d φ j rev hβ hy x z]
  have e : ((d.m / d.β * (Real.sqrt (d.y x))⁻¹ * (Real.sqrt (d.y z))⁻¹ : ℝ) : ℂ) =
      ((d.m / d.β * (Real.sqrt (d.y x))⁻¹ : ℝ) : ℂ) * (((Real.sqrt (d.y z))⁻¹ : ℝ) : ℂ) := by
    push_cast
    ring
  rw [e]
  calc ((Real.sqrt (d.h * d.y x) : ℝ) : ℂ) * (((d.m / d.β * (Real.sqrt (d.y x))⁻¹ : ℝ) : ℂ) *
        (((Real.sqrt (d.y z))⁻¹ : ℝ) : ℂ) * cOp d φ j rev x z * ξ z)
      = (((Real.sqrt (d.h * d.y x) : ℝ) : ℂ) *
        ((d.m / d.β * (Real.sqrt (d.y x))⁻¹ : ℝ) : ℂ)) * (((Real.sqrt (d.y z))⁻¹ : ℝ) : ℂ) *
        cOp d φ j rev x z * ξ z := by ring
    _ = _ := by rw [hc']; ring

/-- `η*G'_jξ = (𝔪/β)(Y^{−1/2}η)*C_j(Y^{−1/2}ξ)` (§9.1.8 [sc-A17-8]). -/
private theorem srcCaps_pair_gj (d : RespData l) (φ : Site l → ℝ) (j : ℕ) (rev : Bool)
    (hβ : 0 < d.β) (hy : ∀ a, 0 < d.y a) (η ξ : Site l → ℂ) :
    star η ⬝ᵥ (gj d (lipW d φ) j rev *ᵥ ξ) =
      ((d.m / d.β : ℝ) : ℂ) * (star (sourceCaps_T d η) ⬝ᵥ (cOp d φ j rev *ᵥ sourceCaps_T d ξ)) := by
  simp only [Matrix.mulVec, dotProduct, Pi.star_apply, sourceCaps_T, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun z _ => ?_
  rw [srcCaps_gj_entry d φ j rev hβ hy x z]
  simp only [star_mul', Complex.star_def, Complex.conj_ofReal]
  push_cast
  ring

/-- `‖Y^{−1/2}ξ‖₂² ≤ Φ‖ξ‖₂²` when `1/y_a ≤ Φ` for every `a`. -/
private theorem srcCaps_T_sq (d : RespData l) {Φ : ℝ} (hy : ∀ a, 0 < d.y a)
    (hΦ : ∀ a, 1 / d.y a ≤ Φ) (ξ : Site l → ℂ) : sqSum (sourceCaps_T d ξ) ≤ Φ * sqSum ξ := by
  unfold sqSum sourceCaps_T
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun z _ => ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, inv_pow,
    Real.sq_sqrt (hy z).le, ← one_div]
  exact mul_le_mul_of_nonneg_right (hΦ z) (sq_nonneg _)

/-- `‖c z‖₂² = c²‖z‖₂²` for a real scalar. -/
private theorem srcCaps_sqSum_smul (c : ℝ) (z : Site l → ℂ) :
    sqSum ((c : ℂ) • z) = c ^ 2 * sqSum z := by
  simp only [sqSum, Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    mul_pow, sq_abs, Finset.mul_sum]

/-- `|u*Av| ≤ M‖u‖₂‖v‖₂` for `‖A‖_{2→2} ≤ M`. -/
private theorem srcCaps_pair_le (A : Matrix (Site l) (Site l) ℂ) {M : ℝ} (hM : 0 ≤ M)
    (hA : OpNormLe A M) (u v : Site l → ℂ) :
    ‖star u ⬝ᵥ (A *ᵥ v)‖ ≤ M * Real.sqrt (sqSum u) * Real.sqrt (sqSum v) := by
  have h1 : ‖star u ⬝ᵥ (A *ᵥ v)‖ ≤ ∑ x, ‖u x‖ * ‖(A *ᵥ v) x‖ := by
    refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun x _ => ?_)
    rw [norm_mul, Pi.star_apply, norm_star]
  refine h1.trans ((Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans ?_)
  have h2 : Real.sqrt (∑ x, ‖(A *ᵥ v) x‖ ^ 2) ≤ M * Real.sqrt (sqSum v) :=
    calc Real.sqrt (∑ x, ‖(A *ᵥ v) x‖ ^ 2) ≤ Real.sqrt (M ^ 2 * sqSum v) :=
          Real.sqrt_le_sqrt (hA v)
      _ = M * Real.sqrt (sqSum v) := by rw [Real.sqrt_mul (sq_nonneg M), Real.sqrt_sq hM]
  calc Real.sqrt (∑ x, ‖u x‖ ^ 2) * Real.sqrt (∑ x, ‖(A *ᵥ v) x‖ ^ 2)
      ≤ Real.sqrt (sqSum u) * (M * Real.sqrt (sqSum v)) :=
        mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _)
    _ = M * Real.sqrt (sqSum u) * Real.sqrt (sqSum v) := by ring

/-- `‖x‖_{4,c}⁴ = ∑ c_a⁻¹ |x_a|⁴` for `c ≥ 0`. -/
private theorem srcCaps_wNorm4 (m : Site l → ℝ) (hm : ∀ a, 0 ≤ m a) (z : Site l → ℂ) :
    wNorm 4 m z ^ 4 = ∑ a, (m a)⁻¹ * ‖z a‖ ^ 4 := by
  have e1 : ∀ a, m a ^ (1 - (4 : ℝ) / 2) * ‖z a‖ ^ (4 : ℝ) = (m a)⁻¹ * ‖z a‖ ^ 4 := by
    intro a
    rw [show (1 : ℝ) - 4 / 2 = -1 by norm_num, Real.rpow_neg_one,
      show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hS : 0 ≤ ∑ a, (m a)⁻¹ * ‖z a‖ ^ 4 :=
    Finset.sum_nonneg fun a _ => mul_nonneg (inv_nonneg.2 (hm a)) (by positivity)
  rw [wNorm, Finset.sum_congr rfl fun a _ => e1 a,
    show (1 : ℝ) / 4 = ((4 : ℕ) : ℝ)⁻¹ by norm_num]
  exact Real.rpow_inv_natCast_pow hS (by norm_num)

/-- `∑ c_a⁻¹ |t x_a|⁴ = t⁴ ∑ c_a⁻¹ |x_a|⁴` for a real scalar `t`. -/
private theorem srcCaps_sum4_smul (m : Site l → ℝ) (t : ℝ) (x : Site l → ℂ) :
    ∑ a, (m a)⁻¹ * ‖(((t : ℝ) : ℂ) • x) a‖ ^ 4 = t ^ 4 * ∑ a, (m a)⁻¹ * ‖x a‖ ^ 4 := by
  simp only [Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    mul_pow, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Even.pow_abs (by decide)]
  ring

/-- The weighted norm `‖x‖_{4,c}` is nonnegative. -/
private theorem srcCaps_wNorm_nonneg {p : ℝ} {c : Site l → ℝ} (hc : ∀ a, 0 ≤ c a)
    (x : Site l → ℂ) : 0 ≤ wNorm p c x :=
  Real.rpow_nonneg (Finset.sum_nonneg fun a _ => mul_nonneg (Real.rpow_nonneg (hc a) _)
    (Real.rpow_nonneg (norm_nonneg _) _)) _

/-- The initial ratios of §9.1.8 [sc-A17-8] on the whole space: with `Λ = 𝔪/β = h⁻¹`, the
operator bounds `‖C_j‖_{2→2}, ‖C_j‖_{2→4,c} ≤ M`, `M ≥ 1`, `1/y ≤ Φ` and
`M²ΛΦ ≤ e⁻²κ` give `N_j/B ≤ e⁻²`, `F_j/B² ≤ e⁻⁴`, `|A_j|/B_{η,ξ} ≤ e⁻²` per component. -/
theorem srcCaps_init_core (d : RespData l) (φ : Site l → ℝ) (m₀ : ℕ) (κ M Φ : ℝ)
    (hm : 0 < d.m) (hβ : 0 < d.β) (hy : ∀ a, 0 < d.y a) (hκ : 0 < κ) (hM : 1 ≤ M)
    (hR : ∀ ξ, 0 ≤ srcR d ξ) (hΦ : ∀ a, 1 / d.y a ≤ Φ)
    (hop2 : ∀ j ≤ m₀, ∀ rev : Bool, OpNormLe (cOp d φ j rev) M)
    (hop4 : ∀ j ≤ m₀, ∀ rev : Bool, ∀ x : Site l → ℂ,
      wNorm 4 d.mass (cOp d φ j rev *ᵥ x) ≤ M * Real.sqrt (sqSum x))
    (hX : M ^ 2 * (d.m / d.β) * Φ ≤ Real.exp (-2) * κ) :
    SphereTests d κ φ m₀ (fun _ => Real.exp (-2)) (fun _ => Real.exp (-4))
      (fun _ => Real.exp (-2)) ⊤ := by
  have hh : 0 < d.h := div_pos hβ hm
  have hΛ : 0 < d.m / d.β := div_pos hm hβ
  have hΦ0 : 0 < Φ := lt_of_lt_of_le (one_div_pos.2 (hy (0, 0))) (hΦ (0, 0))
  have hmass : ∀ a, 0 ≤ d.mass a := fun a => mul_nonneg hh.le (sq_nonneg _)
  have hc2 : (Real.sqrt d.h * (d.m / d.β)) ^ 2 = d.m / d.β := by
    rw [mul_pow, Real.sq_sqrt hh.le]
    change d.β / d.m * (d.m / d.β) ^ 2 = d.m / d.β
    field_simp
  have hB : ∀ ξ : Site l → ℂ, κ * sqSum ξ ≤ srcB d κ ξ := fun ξ => by
    unfold srcB sqSum
    linarith [hR ξ]
  have hpos : ∀ ξ : Site l → ℂ, ξ ≠ 0 → 0 < sqSum ξ := fun ξ hξ => by
    obtain ⟨a, ha⟩ := Function.ne_iff.1 hξ
    exact lt_of_lt_of_le (pow_pos (norm_pos_iff.2 ha) 2) (Finset.single_le_sum
      (f := fun x => ‖ξ x‖ ^ 2) (fun _ _ => by positivity) (Finset.mem_univ a))
  have hB0 : ∀ ξ : Site l → ℂ, ξ ≠ 0 → 0 < srcB d κ ξ := fun ξ hξ =>
    lt_of_lt_of_le (mul_pos hκ (hpos ξ hξ)) (hB ξ)
  have hS0 : ∀ ξ : Site l → ℂ, 0 ≤ sqSum ξ := fun ξ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  -- `‖z_j‖₂² ≤ e⁻²B`
  have hN : ∀ ξ : Site l → ℂ, ∀ rev : Bool, ∀ j ≤ m₀,
      (d.m / d.β) * M ^ 2 * Φ * sqSum ξ ≤ Real.exp (-2) * (κ * sqSum ξ) ∧
      sqSum (zj d (lipW d φ) j rev ξ) ≤ (d.m / d.β) * M ^ 2 * Φ * sqSum ξ := fun ξ rev j hj => by
    refine ⟨?_, ?_⟩
    · have := mul_le_mul_of_nonneg_right hX (hS0 ξ)
      nlinarith
    · rw [srcCaps_zj_eq d φ j rev hh.le hβ hy ξ, srcCaps_sqSum_smul, hc2]
      have h1 := hop2 j hj rev (sourceCaps_T d ξ)
      have h2 := srcCaps_T_sq d hy hΦ ξ
      change ∑ a, ‖(cOp d φ j rev *ᵥ sourceCaps_T d ξ) a‖ ^ 2 ≤
        M ^ 2 * sqSum (sourceCaps_T d ξ) at h1
      calc (d.m / d.β) * sqSum (cOp d φ j rev *ᵥ sourceCaps_T d ξ)
          ≤ (d.m / d.β) * (M ^ 2 * sqSum (sourceCaps_T d ξ)) :=
            mul_le_mul_of_nonneg_left h1 hΛ.le
        _ ≤ (d.m / d.β) * (M ^ 2 * (Φ * sqSum ξ)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (sq_nonneg M)) hΛ.le
        _ = _ := by ring
  intro ξ _ hξ rev j hj
  have hBξ := hB0 ξ hξ
  obtain ⟨hN1, hN2⟩ := hN ξ rev j hj
  have hkB : κ * sqSum ξ ≤ srcB d κ ξ := hB ξ
  refine ⟨fun _ => ?_, ?_, fun η _ hη _ => ?_⟩
  · rw [normN, div_le_iff₀ hBξ]
    calc sqSum (zj d (lipW d φ) j rev ξ) ≤ Real.exp (-2) * (κ * sqSum ξ) := hN2.trans hN1
      _ ≤ Real.exp (-2) * srcB d κ ξ :=
          mul_le_mul_of_nonneg_left hkB (Real.exp_pos _).le
  · rw [normF, div_le_iff₀ (pow_pos hBξ 2), srcCaps_wNorm4 _ hmass,
      srcCaps_zj_eq d φ j rev hh.le hβ hy ξ]
    have e := srcCaps_sum4_smul d.mass (Real.sqrt d.h * (d.m / d.β))
      (cOp d φ j rev *ᵥ sourceCaps_T d ξ)
    rw [e, ← srcCaps_wNorm4 _ hmass]
    have h4 : wNorm 4 d.mass (cOp d φ j rev *ᵥ sourceCaps_T d ξ) ^ 4 ≤
        (M * Real.sqrt (sqSum (sourceCaps_T d ξ))) ^ 4 :=
      pow_le_pow_left₀ (srcCaps_wNorm_nonneg hmass _) (hop4 j hj rev _) 4
    have hT := srcCaps_T_sq d hy hΦ ξ
    have hT0 : 0 ≤ sqSum (sourceCaps_T d ξ) := hS0 _
    have h5 : (M * Real.sqrt (sqSum (sourceCaps_T d ξ))) ^ 4 ≤ M ^ 4 * (Φ * sqSum ξ) ^ 2 := by
      rw [mul_pow, show Real.sqrt (sqSum (sourceCaps_T d ξ)) ^ 4 =
        (Real.sqrt (sqSum (sourceCaps_T d ξ)) ^ 2) ^ 2 by ring, Real.sq_sqrt hT0]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hT0 hT 2) (by positivity)
    have h6 : (Real.sqrt d.h * (d.m / d.β)) ^ 4 = (d.m / d.β) ^ 2 := by
      rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, hc2]
    rw [h6]
    have hlhs : 0 ≤ (d.m / d.β) * M ^ 2 * Φ * sqSum ξ := by positivity [hS0 ξ]
    calc (d.m / d.β) ^ 2 * wNorm 4 d.mass (cOp d φ j rev *ᵥ sourceCaps_T d ξ) ^ 4
        ≤ (d.m / d.β) ^ 2 * (M ^ 4 * (Φ * sqSum ξ) ^ 2) :=
          mul_le_mul_of_nonneg_left (h4.trans h5) (sq_nonneg _)
      _ = ((d.m / d.β) * M ^ 2 * Φ * sqSum ξ) ^ 2 := by ring
      _ ≤ (Real.exp (-2) * srcB d κ ξ) ^ 2 :=
          pow_le_pow_left₀ hlhs ((hN1.trans (mul_le_mul_of_nonneg_left hkB (Real.exp_pos _).le)))
            2
      _ = Real.exp (-4) * srcB d κ ξ ^ 2 := by
          rw [mul_pow, ← Real.exp_natCast_mul]
          norm_num
  · -- the pairing
    have hBη := hB0 η hη
    have hPpos : 0 < Real.sqrt (sqSum η) * Real.sqrt (sqSum ξ) :=
      mul_pos (Real.sqrt_pos.2 (hpos η hη)) (Real.sqrt_pos.2 (hpos ξ hξ))
    have hS : κ * (Real.sqrt (sqSum η) * Real.sqrt (sqSum ξ)) ≤
        Real.sqrt (srcB d κ η * srcB d κ ξ) := by
      have h1 : κ ^ 2 * (sqSum η * sqSum ξ) ≤ srcB d κ η * srcB d κ ξ := by
        have := mul_le_mul (hB η) (hB ξ) (mul_nonneg hκ.le (hS0 ξ)) (hBη.le)
        nlinarith
      calc κ * (Real.sqrt (sqSum η) * Real.sqrt (sqSum ξ))
          = Real.sqrt (κ ^ 2 * (sqSum η * sqSum ξ)) := by
            rw [Real.sqrt_mul (sq_nonneg κ), Real.sqrt_sq hκ.le,
              Real.sqrt_mul (hS0 η)]
        _ ≤ _ := Real.sqrt_le_sqrt h1
    have hSpos : 0 < Real.sqrt (srcB d κ η * srcB d κ ξ) :=
      Real.sqrt_pos.2 (mul_pos hBη hBξ)
    have hnorm : ‖normA d κ φ j rev η ξ‖ ≤ Real.exp (-2) := by
      unfold normA
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hSpos,
        div_le_iff₀ hSpos, srcCaps_pair_gj d φ j rev hβ hy, norm_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hΛ]
      have h1 := srcCaps_pair_le (cOp d φ j rev) (by linarith : 0 ≤ M) (hop2 j hj rev)
        (sourceCaps_T d η) (sourceCaps_T d ξ)
      have hη' : Real.sqrt (sqSum (sourceCaps_T d η)) ≤ Real.sqrt Φ * Real.sqrt (sqSum η) := by
        rw [← Real.sqrt_mul hΦ0.le]
        exact Real.sqrt_le_sqrt (srcCaps_T_sq d hy hΦ η)
      have hξ' : Real.sqrt (sqSum (sourceCaps_T d ξ)) ≤ Real.sqrt Φ * Real.sqrt (sqSum ξ) := by
        rw [← Real.sqrt_mul hΦ0.le]
        exact Real.sqrt_le_sqrt (srcCaps_T_sq d hy hΦ ξ)
      have hsΦ : Real.sqrt Φ * Real.sqrt Φ = Φ := Real.mul_self_sqrt hΦ0.le
      have h2 : Real.sqrt (sqSum (sourceCaps_T d η)) * Real.sqrt (sqSum (sourceCaps_T d ξ)) ≤
          Φ * (Real.sqrt (sqSum η) * Real.sqrt (sqSum ξ)) := by
        calc _ ≤ (Real.sqrt Φ * Real.sqrt (sqSum η)) * (Real.sqrt Φ * Real.sqrt (sqSum ξ)) :=
              mul_le_mul hη' hξ' (Real.sqrt_nonneg _) (by positivity)
          _ = (Real.sqrt Φ * Real.sqrt Φ) * (Real.sqrt (sqSum η) * Real.sqrt (sqSum ξ)) := by ring
          _ = Φ * (Real.sqrt (sqSum η) * Real.sqrt (sqSum ξ)) := by rw [hsΦ]
      have h3 : M * Real.sqrt (sqSum (sourceCaps_T d η)) * Real.sqrt (sqSum (sourceCaps_T d ξ)) ≤
          M * (Φ * (Real.sqrt (sqSum η) * Real.sqrt (sqSum ξ))) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left h2 (by linarith)
      have h4 : (d.m / d.β) * (M * (Φ * (Real.sqrt (sqSum η) * Real.sqrt (sqSum ξ)))) ≤
          Real.exp (-2) * (κ * (Real.sqrt (sqSum η) * Real.sqrt (sqSum ξ))) := by
        have hMM : M ≤ M ^ 2 := by nlinarith
        have h5 : (d.m / d.β) * (M * Φ) ≤ M ^ 2 * (d.m / d.β) * Φ := by
          have : 0 ≤ (d.m / d.β) * Φ := (mul_pos hΛ hΦ0).le
          nlinarith
        calc (d.m / d.β) * (M * (Φ * (Real.sqrt (sqSum η) * Real.sqrt (sqSum ξ))))
            = ((d.m / d.β) * (M * Φ)) * (Real.sqrt (sqSum η) * Real.sqrt (sqSum ξ)) := by ring
          _ ≤ (Real.exp (-2) * κ) * (Real.sqrt (sqSum η) * Real.sqrt (sqSum ξ)) :=
              mul_le_mul_of_nonneg_right (h5.trans hX) hPpos.le
          _ = _ := by ring
      calc (d.m / d.β) * ‖star (sourceCaps_T d η) ⬝ᵥ (cOp d φ j rev *ᵥ sourceCaps_T d ξ)‖
          ≤ (d.m / d.β) * (M * (Φ * (Real.sqrt (sqSum η) * Real.sqrt (sqSum ξ)))) :=
            mul_le_mul_of_nonneg_left (h1.trans h3) hΛ.le
        _ ≤ Real.exp (-2) * (κ * (Real.sqrt (sqSum η) * Real.sqrt (sqSum ξ))) := h4
        _ ≤ Real.exp (-2) * Real.sqrt (srcB d κ η * srcB d κ ξ) :=
            mul_le_mul_of_nonneg_left hS (Real.exp_pos _).le
    exact ⟨(Complex.abs_re_le_norm _).trans hnorm, (Complex.abs_im_le_norm _).trans hnorm⟩

/-- A `2 → 2` operator bound is monotone in the constant. -/
private theorem srcCaps_opNorm_mono {A : Matrix (Site l) (Site l) ℂ} {t t' : ℝ}
    (h : OpNormLe A t) (ht : 0 ≤ t) (htt : t ≤ t') : OpNormLe A t' := fun x =>
  (h x).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht htt 2)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _))

end InitAux

section InitArith

/-- The constants of the initial ratios (§9.1.8 [sc-A17-8]): for
`C_κ ≥ 2C_* + 2` with `C_* = 2/B_w + 1 + C_f⁺(1 + ε_i) + 2C_s⁺ + log M`, `M ≥ 1`, in the window
`B_w log 𝔪 ≤ i ≤ s` with `p/𝔪 ≤ 1`: `M²(𝔪/β)Φ ≤ e⁻²κ_s`, where `β = γe^{−s}`, `𝔪 = 1/γ` and `Φ` is
the envelope (9.4). -/
theorem srcCaps_init_arith (γ s i Bw Cf Cs εi Cκ p Mx : ℝ) (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    (hi0 : 0 ≤ i) (his : i ≤ s) (hBw : 0 < Bw) (hBwi : Bw * Real.log (1 / γ) ≤ i)
    (hεi : 0 ≤ εi) (hpγ : p * γ ≤ 1) (hMx : 1 ≤ Mx)
    (hCκ : 2 * (2 / Bw + 1 + max Cf 0 * (1 + εi) + 2 * max Cs 0 + Real.log Mx) + 2 ≤ Cκ) :
    Mx ^ 2 * ((1 / γ) / (γ * Real.exp (-s))) * fieldEnv Cf εi i Cs p (1 / γ) (s - i) ≤
      Real.exp (-2) * kappaReg Cκ s s := by
  have hs0 : 0 ≤ s := hi0.trans his
  have hm1 : 1 ≤ 1 / γ := by
    rw [le_div_iff₀ hγ]
    linarith
  have hm0 : 0 < 1 / γ := by linarith
  have hMx0 : 0 < Mx := by linarith
  have hL : 0 ≤ Real.log Mx := Real.log_nonneg hMx
  -- `𝔪 ≤ e^{s/B_w}`
  have hlog : Real.log (1 / γ) ≤ s / Bw := by
    rw [le_div_iff₀ hBw]
    linarith
  have hmle : 1 / γ ≤ Real.exp (s / Bw) :=
    calc 1 / γ = Real.exp (Real.log (1 / γ)) := (Real.exp_log hm0).symm
      _ ≤ _ := Real.exp_le_exp.2 hlog
  have hΛ : (1 / γ) / (γ * Real.exp (-s)) = (1 / γ) ^ 2 * Real.exp s := by
    rw [Real.exp_neg]
    field_simp
  have hΛle : (1 / γ) / (γ * Real.exp (-s)) ≤ Real.exp (2 * (s / Bw) + s) := by
    rw [hΛ, Real.exp_add, show 2 * (s / Bw) = s / Bw + s / Bw by ring, Real.exp_add, sq]
    exact mul_le_mul_of_nonneg_right (mul_le_mul hmle hmle hm0.le (Real.exp_pos _).le)
      (Real.exp_pos _).le
  have hMsq : Mx ^ 2 = Real.exp (2 * Real.log Mx) := by
    rw [show 2 * Real.log Mx = Real.log Mx + Real.log Mx by ring, Real.exp_add,
      Real.exp_log hMx0]
    ring
  -- the envelope
  have hΦ : fieldEnv Cf εi i Cs p (1 / γ) (s - i) ≤
      Real.exp ((max Cf 0 * (1 + εi) + 2 * max Cs 0) * (1 + s)) := by
    unfold fieldEnv
    refine Real.exp_le_exp.2 ?_
    have ht0 : 0 ≤ s - i := by linarith
    have hW1 : Real.sqrt ((1 + (s - i)) * p / (1 / γ)) ≤ 1 + (s - i) := by
      rw [Real.sqrt_le_iff]
      refine ⟨by linarith, ?_⟩
      have e : (1 + (s - i)) * p / (1 / γ) = (1 + (s - i)) * (p * γ) := by
        field_simp
      rw [e]
      nlinarith
    have hW2 : (1 + (s - i)) / Real.sqrt (1 / γ) ≤ 1 + (s - i) :=
      div_le_self (by linarith) (Real.one_le_sqrt.2 hm1)
    have hW0 : 0 ≤ Real.sqrt ((1 + (s - i)) * p / (1 / γ)) + (1 + (s - i)) / Real.sqrt (1 / γ) :=
      add_nonneg (Real.sqrt_nonneg _) (div_nonneg (by linarith) (Real.sqrt_nonneg _))
    have h1 : Cs * (Real.sqrt ((1 + (s - i)) * p / (1 / γ)) + (1 + (s - i)) / Real.sqrt (1 / γ)) ≤
        max Cs 0 * (2 * (1 + s)) :=
      calc _ ≤ max Cs 0 * (Real.sqrt ((1 + (s - i)) * p / (1 / γ)) +
            (1 + (s - i)) / Real.sqrt (1 / γ)) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) hW0
        _ ≤ max Cs 0 * (2 * (1 + s)) :=
            mul_le_mul_of_nonneg_left (by linarith) (le_max_right _ _)
    have h2 : Cf * (1 + εi * i) ≤ max Cf 0 * ((1 + εi) * (1 + s)) :=
      calc _ ≤ max Cf 0 * (1 + εi * i) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (by nlinarith)
        _ ≤ max Cf 0 * ((1 + εi) * (1 + s)) :=
            mul_le_mul_of_nonneg_left (by nlinarith) (le_max_right _ _)
    nlinarith
  have hκ : kappaReg Cκ s s = Real.exp (Cκ * (1 + s)) := by
    unfold kappaReg
    rw [sub_self, neg_zero, zero_div, Real.exp_zero, mul_one]
  have hΦ0 : 0 ≤ fieldEnv Cf εi i Cs p (1 / γ) (s - i) := (Real.exp_pos _).le
  calc Mx ^ 2 * ((1 / γ) / (γ * Real.exp (-s))) * fieldEnv Cf εi i Cs p (1 / γ) (s - i)
      ≤ Real.exp (2 * Real.log Mx) * Real.exp (2 * (s / Bw) + s) *
          Real.exp ((max Cf 0 * (1 + εi) + 2 * max Cs 0) * (1 + s)) := by
        rw [hMsq]
        exact mul_le_mul (mul_le_mul_of_nonneg_left hΛle (Real.exp_pos _).le) hΦ hΦ0
          (by positivity)
    _ = Real.exp (2 * Real.log Mx + (2 * (s / Bw) + s) +
          (max Cf 0 * (1 + εi) + 2 * max Cs 0) * (1 + s)) := by
        simp only [Real.exp_add]
    _ ≤ Real.exp (-2 + Cκ * (1 + s)) := by
        refine Real.exp_le_exp.2 ?_
        have ha : 0 < 2 / Bw := div_pos two_pos hBw
        have hf : 0 ≤ max Cf 0 * (1 + εi) + 2 * max Cs 0 :=
          add_nonneg (mul_nonneg (le_max_right _ _) (by linarith))
            (mul_nonneg two_pos.le (le_max_right _ _))
        have key := mul_le_mul_of_nonneg_right hCκ (by linarith : (0 : ℝ) ≤ 1 + s)
        have e : 2 * (s / Bw) = 2 / Bw * s := by ring
        rw [e]
        nlinarith [mul_nonneg ha.le hs0, mul_nonneg hf hs0, mul_nonneg hL hs0]
    _ = Real.exp (-2) * kappaReg Cκ s s := by rw [hκ, ← Real.exp_add]

end InitArith

section Gaps

variable {l : ℕ} [NeZero l]

/-- The low kernel moments of §9.1.7 by Cauchy–Schwarz on dyadic annuli: at a
state with `𝔪 > 0`, `h ≥ 0`, the mass clause `c(B_{Rℓ}) ≤ K_V R²` (`R ≥ 1`), `J₀ ≤ K₀` and
`J₁₂₀ ≤ K₁₂₀`, `I_{2b} ≤ 2⁶⁰√(K_V⁺K₀⁺) + 3⁶¹√(K_V⁺K₁₂₀⁺)` for `b ≤ 30`. -/
theorem flow_lowKernel (KV K0 K120 : ℝ) (d : RespData l) (hm : 0 < d.m) (hh : 0 ≤ d.h)
    (hV : ∀ a, ∀ R : ℝ, 1 ≤ R → ∑ b, (if d.rho a b ≤ R then d.mass b else 0) ≤ KV * R ^ 2)
    (h0 : d.J 0 ≤ K0) (h120 : d.J 120 ≤ K120) (b : ℕ) (hb : b ≤ 30) :
    d.I (2 * b) ≤ 2 ^ 60 * Real.sqrt (max KV 0 * max K0 0) +
      3 ^ 61 * Real.sqrt (max KV 0 * max K120 0) := by
  have hc := srcCaps_mass_nonneg (d := d) hh
  have hD := srcCaps_D_nonneg hm hh (d := d)
  refine ciSup_le fun a => ?_
  -- the row bounds `J₀ ≤ K₀`, `J₁₂₀ ≤ K₁₂₀`
  have hr0 : ∑ x, d.mass x * 1 * d.D a x ^ 2 ≤ max K0 0 := by
    have := le_ciSup (Finite.bddAbove_range
      (fun a => ∑ x, d.mass x * d.rho a x ^ (2 * 0) * d.D a x ^ 2)) a
    change ∑ x, d.mass x * d.rho a x ^ (2 * 0) * d.D a x ^ 2 ≤ d.J 0 at this
    simp only [mul_zero, pow_zero] at this
    exact this.trans (h0.trans (le_max_left _ _))
  have hr120 : ∑ x, d.mass x * d.D a x ^ 2 * d.rho a x ^ 240 ≤ max K120 0 := by
    have := le_ciSup (Finite.bddAbove_range
      (fun a => ∑ x, d.mass x * d.rho a x ^ (2 * 120) * d.D a x ^ 2)) a
    change ∑ x, d.mass x * d.rho a x ^ (2 * 120) * d.D a x ^ 2 ≤ d.J 120 at this
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun x _ => ?_)) (this.trans
      (h120.trans (le_max_left _ _)))
    norm_num
    ring
  have hKV0 : ∑ x, (if d.rho a x ≤ 1 then d.mass x else 0) ≤ max KV 0 := by
    have := hV a 1 le_rfl
    rw [one_pow, mul_one] at this
    exact this.trans (le_max_left _ _)
  have hnn : ∀ x, 0 ≤ d.mass x * (1 + d.rho a x) ^ (2 * b) * d.D a x := fun x =>
    mul_nonneg (mul_nonneg (hc x) (pow_nonneg (by linarith [srcCaps_rho_nonneg d a x]) _)) (hD a x)
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x => d.rho a x ≤ 1)]
  set s₁ := Finset.univ.filter (fun x => d.rho a x ≤ 1) with hs₁
  set s₂ := Finset.univ.filter (fun x => ¬ d.rho a x ≤ 1) with hs₂
  -- the ball `ρ ≤ 1`
  have hT1 : ∑ x ∈ s₁, d.mass x * (1 + d.rho a x) ^ (2 * b) * d.D a x ≤
      2 ^ 60 * Real.sqrt (max KV 0 * max K0 0) := by
    have hcs := srcCaps_cs s₁ d.mass (d.D a) (fun x => (1 + d.rho a x) ^ (2 * b)) (fun _ => 1) hc
      (fun _ _ => one_pos)
    have hw : ∀ x ∈ s₁, ((1 + d.rho a x) ^ (2 * b) / 1) ^ 2 ≤ 2 ^ 120 := fun x hx => by
      have hx1 : d.rho a x ≤ 1 := (Finset.mem_filter.1 hx).2
      have h1 : (1 + d.rho a x) ^ (2 * b) ≤ 2 ^ 60 :=
        calc (1 + d.rho a x) ^ (2 * b) ≤ 2 ^ (2 * b) :=
              pow_le_pow_left₀ (by linarith [srcCaps_rho_nonneg d a x]) (by linarith) _
          _ ≤ 2 ^ 60 := pow_le_pow_right₀ (by norm_num) (by omega)
      rw [div_one]
      calc ((1 + d.rho a x) ^ (2 * b)) ^ 2 ≤ (2 ^ 60) ^ 2 :=
            pow_le_pow_left₀ (pow_nonneg (by linarith [srcCaps_rho_nonneg d a x]) _) h1 2
        _ = 2 ^ 120 := by norm_num
    have hA : ∑ x ∈ s₁, d.mass x * ((1 + d.rho a x) ^ (2 * b) / 1) ^ 2 ≤
        2 ^ 120 * max KV 0 := by
      calc _ ≤ ∑ x ∈ s₁, d.mass x * 2 ^ 120 :=
            Finset.sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (hw x hx) (hc x)
        _ = 2 ^ 120 * ∑ x ∈ s₁, d.mass x := by rw [← Finset.sum_mul, mul_comm]
        _ ≤ 2 ^ 120 * max KV 0 := by
            refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
            rw [hs₁, Finset.sum_filter]
            exact hKV0
    have hB : ∑ x ∈ s₁, d.mass x * d.D a x ^ 2 * 1 ^ 2 ≤ max K0 0 := by
      calc _ = ∑ x ∈ s₁, d.mass x * 1 * d.D a x ^ 2 :=
            Finset.sum_congr rfl fun x _ => by ring
        _ ≤ ∑ x, d.mass x * 1 * d.D a x ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              fun x _ _ => mul_nonneg (mul_nonneg (hc x) zero_le_one) (sq_nonneg _)
        _ ≤ max K0 0 := hr0
    have hT : 0 ≤ ∑ x ∈ s₁, d.mass x * (1 + d.rho a x) ^ (2 * b) * d.D a x :=
      Finset.sum_nonneg fun x _ => hnn x
    have hsq : (∑ x ∈ s₁, d.mass x * (1 + d.rho a x) ^ (2 * b) * d.D a x) ^ 2 ≤
        (2 ^ 60 * Real.sqrt (max KV 0 * max K0 0)) ^ 2 := by
      have hKK : 0 ≤ max KV 0 * max K0 0 := mul_nonneg (le_max_right _ _) (le_max_right _ _)
      rw [mul_pow, Real.sq_sqrt hKK]
      calc _ ≤ _ := hcs
        _ ≤ (2 ^ 120 * max KV 0) * max K0 0 := by
            refine mul_le_mul hA hB (Finset.sum_nonneg fun x _ => ?_) (by positivity)
            exact mul_nonneg (mul_nonneg (hc x) (sq_nonneg _)) (sq_nonneg _)
        _ = (2 ^ 60) ^ 2 * (max KV 0 * max K0 0) := by ring
    exact le_of_sq_le_sq hsq (by positivity)
  -- the exterior `ρ > 1`
  have hT2 : ∑ x ∈ s₂, d.mass x * (1 + d.rho a x) ^ (2 * b) * d.D a x ≤
      3 ^ 61 * Real.sqrt (max KV 0 * max K120 0) := by
    have hcs := srcCaps_cs s₂ d.mass (d.D a) (fun x => (1 + d.rho a x) ^ (2 * b))
      (fun x => d.rho a x ^ 120) hc (fun x hx => by
        have : 1 < d.rho a x := by
          have := (Finset.mem_filter.1 hx).2
          push Not at this
          exact this
        positivity)
    have hw : ∀ x ∈ s₂, ((1 + d.rho a x) ^ (2 * b) / d.rho a x ^ 120) ^ 2 ≤
        2 ^ 120 * (1 / d.rho a x ^ 120) := fun x hx => by
      have hx1 : 1 < d.rho a x := by
        have := (Finset.mem_filter.1 hx).2
        push Not at this
        exact this
      have hr0' : 0 ≤ d.rho a x := srcCaps_rho_nonneg d a x
      have h1 : (1 + d.rho a x) ^ (2 * b) ≤ 2 ^ 60 * d.rho a x ^ 60 :=
        calc (1 + d.rho a x) ^ (2 * b) ≤ (2 * d.rho a x) ^ (2 * b) :=
              pow_le_pow_left₀ (by linarith) (by linarith) _
          _ = 2 ^ (2 * b) * d.rho a x ^ (2 * b) := mul_pow _ _ _
          _ ≤ 2 ^ 60 * d.rho a x ^ 60 :=
              mul_le_mul (pow_le_pow_right₀ (by norm_num) (by omega))
                (pow_le_pow_right₀ hx1.le (by omega)) (pow_nonneg hr0' _) (by positivity)
      have hp60 : 0 < d.rho a x ^ 60 := by positivity
      have h2 : (1 + d.rho a x) ^ (2 * b) / d.rho a x ^ 120 ≤ 2 ^ 60 / d.rho a x ^ 60 := by
        rw [div_le_div_iff₀ (by positivity) hp60]
        calc (1 + d.rho a x) ^ (2 * b) * d.rho a x ^ 60
            ≤ 2 ^ 60 * d.rho a x ^ 60 * d.rho a x ^ 60 :=
              mul_le_mul_of_nonneg_right h1 hp60.le
          _ = 2 ^ 60 * d.rho a x ^ 120 := by ring
      calc ((1 + d.rho a x) ^ (2 * b) / d.rho a x ^ 120) ^ 2 ≤ (2 ^ 60 / d.rho a x ^ 60) ^ 2 :=
            pow_le_pow_left₀ (by positivity) h2 2
        _ = 2 ^ 120 * (1 / d.rho a x ^ 120) := by
            rw [div_pow, ← pow_mul]
            ring
    have hA : ∑ x ∈ s₂, d.mass x * ((1 + d.rho a x) ^ (2 * b) / d.rho a x ^ 120) ^ 2 ≤
        2 ^ 120 * (8 * max KV 0) := by
      calc _ ≤ ∑ x ∈ s₂, 2 ^ 120 * (d.mass x / d.rho a x ^ 120) :=
            Finset.sum_le_sum fun x hx => by
              calc _ ≤ d.mass x * (2 ^ 120 * (1 / d.rho a x ^ 120)) :=
                    mul_le_mul_of_nonneg_left (hw x hx) (hc x)
                _ = _ := by ring
        _ = 2 ^ 120 * ∑ x ∈ s₂, d.mass x / d.rho a x ^ 120 := by rw [← Finset.mul_sum]
        _ ≤ 2 ^ 120 * (8 * max KV 0) := by
            refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
            refine le_trans (le_of_eq ?_) (srcCaps_layer hh hV a)
            rw [hs₂, Finset.sum_filter]
            refine Finset.sum_congr rfl fun x _ => ?_
            by_cases hx : d.rho a x ≤ 1 <;> simp [hx]
    have hB : ∑ x ∈ s₂, d.mass x * d.D a x ^ 2 * (d.rho a x ^ 120) ^ 2 ≤ max K120 0 := by
      calc _ = ∑ x ∈ s₂, d.mass x * d.D a x ^ 2 * d.rho a x ^ 240 :=
            Finset.sum_congr rfl fun x _ => by rw [← pow_mul]
        _ ≤ ∑ x, d.mass x * d.D a x ^ 2 * d.rho a x ^ 240 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun x _ _ => mul_nonneg (mul_nonneg (hc x) (sq_nonneg _)) (by
                have := srcCaps_rho_nonneg d a x
                positivity))
        _ ≤ max K120 0 := hr120
    have hT : 0 ≤ ∑ x ∈ s₂, d.mass x * (1 + d.rho a x) ^ (2 * b) * d.D a x :=
      Finset.sum_nonneg fun x _ => hnn x
    have hsq : (∑ x ∈ s₂, d.mass x * (1 + d.rho a x) ^ (2 * b) * d.D a x) ^ 2 ≤
        (3 ^ 61 * Real.sqrt (max KV 0 * max K120 0)) ^ 2 := by
      have hKK : 0 ≤ max KV 0 * max K120 0 := mul_nonneg (le_max_right _ _) (le_max_right _ _)
      rw [mul_pow, Real.sq_sqrt hKK]
      calc _ ≤ _ := hcs
        _ ≤ (2 ^ 120 * (8 * max KV 0)) * max K120 0 := by
            refine mul_le_mul hA hB (Finset.sum_nonneg fun x _ => ?_) (by positivity)
            exact mul_nonneg (mul_nonneg (hc x) (sq_nonneg _)) (sq_nonneg _)
        _ ≤ (3 ^ 61) ^ 2 * (max KV 0 * max K120 0) := by
            have hm0 : 0 ≤ max KV 0 * max K120 0 := hKK
            have : (2 : ℝ) ^ 120 * 8 ≤ (3 ^ 61) ^ 2 := by norm_num
            nlinarith
    exact le_of_sq_le_sq hsq (by positivity)
  exact add_le_add hT1 hT2

/-- `J_{2b} ≤ J₀ + J_m` for `2b ≤ m` at a state with `h ≥ 0` (§9.1.7). -/
theorem flow_momentInterp (d : RespData l) (hh : 0 ≤ d.h) (b m : ℕ) (hbm : 2 * b ≤ m) :
    d.J (2 * b) ≤ d.J 0 + d.J m := by
  refine ciSup_le fun a => ?_
  have hb0 := le_ciSup (Finite.bddAbove_range
    (fun a => ∑ x, d.mass x * d.rho a x ^ (2 * 0) * d.D a x ^ 2)) a
  have hbm' := le_ciSup (Finite.bddAbove_range
    (fun a => ∑ x, d.mass x * d.rho a x ^ (2 * m) * d.D a x ^ 2)) a
  refine le_trans ?_ (add_le_add hb0 hbm')
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x _ => ?_
  have hρ := srcCaps_rho_nonneg d a x
  have hpow : d.rho a x ^ (2 * (2 * b)) ≤ d.rho a x ^ (2 * 0) + d.rho a x ^ (2 * m) := by
    rcases le_total (d.rho a x) 1 with h | h
    · have := pow_le_one₀ (n := 2 * (2 * b)) hρ h
      have := pow_nonneg hρ (2 * m)
      simp only [mul_zero, pow_zero]
      linarith
    · have := pow_le_pow_right₀ h (by omega : 2 * (2 * b) ≤ 2 * m)
      simp only [mul_zero, pow_zero]
      linarith
  have hw : 0 ≤ d.mass x * d.D a x ^ 2 := mul_nonneg (srcCaps_mass_nonneg hh x) (sq_nonneg _)
  nlinarith

/-- Joint caps of both parts of the pairing `η*G'ξ` for `‖η‖₂², ‖ξ‖₂² ≤ V` at a capped
gapped point of `H₀ + diag Z` (§9.1.10; from the caps of the entries of `G'`). -/
theorem derivCaps_srcR' (q : ℝ) (hq : 0 ≤ q ∧ q < 1) (aH : ℝ) :
    ∃ c : ℝ, 0 < c ∧ ∃ a₀ a₂ C : ℝ, ∀ (l : ℕ) [NeZero l] (H0 : Matrix (Site l) (Site l) ℂ)
      (E γ V s : ℝ) (Z : Site l → ℝ), BaseMat H0 aH V → |E| ≤ 4 → 0 < γ → γ ≤ 1 → 1 ≤ V →
      1 / γ ≤ V → (l : ℝ) ^ 2 ≤ V → 0 ≤ s → s ≤ 1 + Real.log V → CappedPt H0 E γ q V Z s →
      ∀ (im : Bool) (η ξ : Site l → ℂ), ∑ a, ‖η a‖ ^ 2 ≤ V → ∑ a, ‖ξ a‖ ^ 2 ≤ V →
        JointCap (fun p => pairVar (stateData' H0 E γ p) im η ξ) Z s (c * V ^ (-a₀))
          (C * V ^ a₂) := by
  obtain ⟨c, hc, a₀, a₂, C, H⟩ := derivCaps_state' q hq aH
  refine ⟨c, hc, a₀, a₂ + 2, 2 * C, ?_⟩
  intro l _ H0 E γ V s Z hB hE hγ hγ1 hV hγV hl hs hsV hcap im η ξ hη hξ
  have hV0 : 0 < V := by linarith
  have hent := fun a b => H l H0 E γ V s Z hB hE hγ hγ1 hV hγV hl hs hsV hcap a b
  have hlin := srcCaps_jointCap_lin
    (fun ab : Site l × Site l => fun p => (gPr (stateData' H0 E γ p) ab.1 ab.2).re)
    (fun ab : Site l × Site l => fun p => (gPr (stateData' H0 E γ p) ab.1 ab.2).im)
    (fun ab => if im then (star (η ab.1) * ξ ab.2).im else (star (η ab.1) * ξ ab.2).re)
    (fun ab => if im then (star (η ab.1) * ξ ab.2).re else -(star (η ab.1) * ξ ab.2).im)
    (fun ab => (hent ab.1 ab.2).2.2.2.2.2.1) (fun ab => (hent ab.1 ab.2).2.2.2.2.2.2)
  have hK0 : 0 ≤ C * V ^ a₂ := by
    have hr0 : 0 ≤ c * V ^ (-a₀) := mul_nonneg hc.le (Real.rpow_nonneg hV0.le _)
    have := ((hent (0, 0) (0, 0)).2.2.2.2.2.1 Z s (by rw [sub_self, norm_zero]; exact hr0)
      (by rw [sub_self, abs_zero]; exact hr0)).2 1 (by simp)
    exact (norm_nonneg _).trans this
  have hfun : (fun p => pairVar (stateData' H0 E γ p) im η ξ) = fun p => ∑ ab : Site l × Site l,
      ((if im then (star (η ab.1) * ξ ab.2).im else (star (η ab.1) * ξ ab.2).re) *
          (gPr (stateData' H0 E γ p) ab.1 ab.2).re +
        (if im then (star (η ab.1) * ξ ab.2).re else -(star (η ab.1) * ξ ab.2).im) *
          (gPr (stateData' H0 E γ p) ab.1 ab.2).im) :=
    funext fun p => srcCaps_pair_eq _ im η ξ
  rw [hfun]
  refine srcCaps_jointCap_mono hlin ?_
  have hα : ∀ ab : Site l × Site l,
      |(if im then (star (η ab.1) * ξ ab.2).im else (star (η ab.1) * ξ ab.2).re)| +
        |(if im then (star (η ab.1) * ξ ab.2).re else -(star (η ab.1) * ξ ab.2).im)| ≤
      2 * (‖η ab.1‖ * ‖ξ ab.2‖) := fun ab => by
    have h1 := Complex.abs_re_le_norm (star (η ab.1) * ξ ab.2)
    have h2 := Complex.abs_im_le_norm (star (η ab.1) * ξ ab.2)
    rw [norm_mul, norm_star] at h1 h2
    cases im <;> simp only [Bool.false_eq_true, ite_false, ite_true, abs_neg] <;> linarith
  have hsum : ∑ ab : Site l × Site l, (|(if im then (star (η ab.1) * ξ ab.2).im
        else (star (η ab.1) * ξ ab.2).re)| + |(if im then (star (η ab.1) * ξ ab.2).re
        else -(star (η ab.1) * ξ ab.2).im)|) ≤ 2 * V ^ 2 := by
    calc _ ≤ ∑ ab : Site l × Site l, 2 * (‖η ab.1‖ * ‖ξ ab.2‖) :=
          Finset.sum_le_sum fun ab _ => hα ab
      _ = 2 * ((∑ a, ‖η a‖) * ∑ b, ‖ξ b‖) := by
          rw [← Finset.mul_sum, Fintype.sum_prod_type, Finset.sum_mul_sum]
      _ ≤ 2 * (V * V) := by
          have h1 := srcCaps_sum_norm_le η hl hη
          have h2 := srcCaps_sum_norm_le ξ hl hξ
          have h3 : 0 ≤ ∑ a, ‖η a‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
          have h4 : 0 ≤ ∑ a, ‖ξ a‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
          nlinarith
      _ = 2 * V ^ 2 := by ring
  calc (∑ ab : Site l × Site l, (|(if im then (star (η ab.1) * ξ ab.2).im
        else (star (η ab.1) * ξ ab.2).re)| + |(if im then (star (η ab.1) * ξ ab.2).re
        else -(star (η ab.1) * ξ ab.2).im)|)) * (C * V ^ a₂) ≤ 2 * V ^ 2 * (C * V ^ a₂) :=
        mul_le_mul_of_nonneg_right hsum hK0
    _ = 2 * C * V ^ (a₂ + 2) := by
        rw [Real.rpow_add hV0, Real.rpow_two]
        ring

/-- The initial ratios of §9.1.8 at a restart `s_r = s`: at a node with the
guard, comparability, the matrix bounds, the envelope (9.4) from `i ≤ s_r` with
`B_w log 𝔪 ≤ i` and `p ≤ 𝔪`, and `C_κ ≥ 2C_* + 2`, every tested ratio at `κ_{s_r}` has the factor
four margin on the whole space: `N_j/B ≤ e⁻²`, `F_j/B² ≤ e⁻⁴`, `|A_j|/B_{η,ξ} ≤ e⁻²` per component.
-/
theorem flow_srcInit (gp : GuardPar) (sc : Schedule) (δ Amin κm κp : ℝ) (hv : sc.Valid δ Amin)
    (hq0 : 0 ≤ gp.q) (hq1 : gp.q < 1) (hκm : 0 < κm) (hκp : κm ≤ κp) (m₀ : ℕ)
    (hk : m₀ + 3 ≤ sc.k) (Bw Cf Cs εi : ℝ) (hBw : 0 < Bw) (hεi : 0 ≤ εi) :
    ∃ Cst : ℝ, 0 < Cst ∧ ∀ (l : ℕ) [NeZero l] (H0 : Matrix (Site l) (Site l) ℂ) (E γ s i Cκ : ℝ)
      (Z φ : Site l → ℝ) (G : Spatial.CellGrid l),
      RealSym H0 → |E| ≤ 4 → 0 < γ → γ ≤ 1 → IsLip φ → (Z, s) ∈ rootDomain' H0 E γ →
      RespGuard (stateData' H0 E γ (Z, s)) gp.q gp.J gp.Ac gp.KV gp.K40 40 →
      G.Comparable κm κp (ellOf (stateData' H0 E γ (Z, s))) →
      MatrixBounds sc (stateData' H0 E γ (Z, s)) s G → 0 ≤ i → i ≤ s →
      Bw * Real.log (1 / γ) ≤ i → pVol l * γ ≤ 1 →
      (∀ a, ‖(stateData' H0 E γ (Z, s)).ν a‖ + 1 / (stateData' H0 E γ (Z, s)).y a ≤
        fieldEnv Cf εi i Cs (pVol l) (1 / γ) (s - i)) → 2 * Cst + 2 ≤ Cκ →
      SphereTests (stateData' H0 E γ (Z, s)) (kappaReg Cκ s s) φ m₀ (fun _ => Real.exp (-2))
        (fun _ => Real.exp (-4)) (fun _ => Real.exp (-2)) ⊤ := by
  obtain ⟨Cop, hCop, hC⟩ := comm_opBound κm κp gp sc δ Amin hv hq0 hq1 hκm hκp
  have hM1 : 1 ≤ max Cop 1 := le_max_right _ _
  have hL : 0 ≤ Real.log (max Cop 1) := Real.log_nonneg hM1
  refine ⟨2 / Bw + 1 + max Cf 0 * (1 + εi) + 2 * max Cs 0 + Real.log (max Cop 1), ?_, ?_⟩
  · have h1 : 0 < 2 / Bw := div_pos two_pos hBw
    have h2 : 0 ≤ max Cf 0 * (1 + εi) := mul_nonneg (le_max_right _ _) (by linarith)
    have h3 : 0 ≤ 2 * max Cs 0 := mul_nonneg two_pos.le (le_max_right _ _)
    linarith
  intro l _ H0 E γ s i Cκ Z φ G hH hE hγ hγ1 hφ hp hg hcomp hM hi0 his hBwi hpγ henv hCκ
  obtain ⟨-, -, hm, hβ, hν, -⟩ := commOps_root hH hγ hp
  have hs0 : 0 ≤ s := hi0.trans his
  have hop := fun (j : ℕ) (hj : j ≤ m₀) (rev : Bool) =>
    hC l H0 E γ s Z φ rev j G hH hE hγ hγ1 hs0 hφ hp hg hcomp hM (by omega)
  refine srcCaps_init_core (stateData' H0 E γ (Z, s)) φ m₀ (kappaReg Cκ s s) (max Cop 1)
    (fieldEnv Cf εi i Cs (pVol l) (1 / γ) (s - i)) hm hβ (fun a => hν.2.2 a)
    (by unfold kappaReg; positivity) hM1
    (fun ξ => (srcR_ward hH hγ hp 0 φ false ξ 0 le_rfl).2.1)
    (fun a => le_trans (le_add_of_nonneg_left (norm_nonneg _)) (henv a))
    (fun j hj rev => srcCaps_opNorm_mono (hop j hj rev).1 hCop.le (le_max_left _ _))
    (fun j hj rev x => ((hop j hj rev).2 x).2.trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _))) ?_
  exact srcCaps_init_arith γ s i Bw Cf Cs εi Cκ (pVol l) (max Cop 1) hγ hγ1 hi0 his hBw hBwi
    hεi hpγ hM1 hCκ

end Gaps

end Anderson2D.Flow
