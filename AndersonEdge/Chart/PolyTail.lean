module

public import AndersonEdge.Chart.Form
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.Probability.Distributions.Gaussian.Fernique
public import Mathlib.RingTheory.Polynomial.Hermite.Basic
public import Mathlib.Topology.Algebra.MvPolynomial

/-!
# Tails of vector polynomials on Gaussian space, §29.2

The inequality (29.5) [eq:P30], its iteration, the second moment, and the second moment of a
derivative. The constants do not depend on the number of variables.
-/

@[expose] public section

open MeasureTheory Anderson2D.Grid

noncomputable section

namespace AndersonEdge.Chart

/-- `P` is a vector of polynomials of degree at most `m` in complex variables. -/
def PolyMap {ι κ : Type*} (m : ℕ) (P : (ι → ℂ) → κ → ℂ) : Prop :=
  ∃ p : κ → MvPolynomial ι ℂ, (∀ k, (p k).totalDegree ≤ m) ∧
    ∀ X k, P X k = MvPolynomial.eval X (p k)

/-- The tail `p(t) = Pr(‖P(W)‖ > t)` at a standard real Gaussian vector, §29.2 [sub:map-2]. -/
def polyTail {ι κ : Type*} [Fintype ι] [Fintype κ] (P : (ι → ℂ) → κ → ℂ) (t : ℝ) : ENNReal :=
  stdGauss ι {W | t < vlen (P (cvec W))}

/-! ### Interpolation on the circle -/

/-- The norm of a vector polynomial is continuous on real points. -/
private lemma polyTail_continuous {ι κ : Type*} [Fintype κ] {m : ℕ}
    {P : (ι → ℂ) → κ → ℂ} (hP : PolyMap m P) :
    Continuous fun W : ι → ℝ => vlen (P (cvec W)) := by
  obtain ⟨p, -, hp⟩ := hP
  have h : (fun W : ι → ℝ => vlen (P (cvec W))) =
      fun W => Real.sqrt (∑ k, ‖MvPolynomial.eval (cvec W) (p k)‖ ^ 2) := by
    funext W
    simp only [vlen, hp]
  have hc : Continuous fun W : ι → ℝ => cvec W :=
    continuous_pi fun i => Complex.continuous_ofReal.comp (continuous_apply i)
  rw [h]
  exact Real.continuous_sqrt.comp <| continuous_finsetSum _ fun k _ =>
    ((MvPolynomial.continuous_eval (p k)).comp hc).norm.pow 2

/-- A scalar projection of a vector polynomial that attains the norm at one point. -/
private lemma polyTail_projection {ι κ : Type*} [Fintype κ] {j : ℕ}
    {P : (ι → ℂ) → κ → ℂ} (hP : PolyMap j P) (X₀ : ι → ℂ) (h0 : vlen (P X₀) ≠ 0) :
    ∃ q : MvPolynomial ι ℂ, q.totalDegree ≤ j ∧
      MvPolynomial.eval X₀ q = (vlen (P X₀) : ℂ) ∧
      ∀ X, ‖MvPolynomial.eval X q‖ ≤ vlen (P X) := by
  obtain ⟨p, hdeg, hp⟩ := hP
  set a := vlen (P X₀) with ha
  have ha0 : 0 ≤ a := Real.sqrt_nonneg _
  have ha2 : a ^ 2 = ∑ k, ‖P X₀ k‖ ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun k _ => sq_nonneg _)
  have hac : (a : ℂ) ≠ 0 := by exact_mod_cast h0
  have heval : ∀ X, MvPolynomial.eval X
      (∑ k, MvPolynomial.C (starRingEnd ℂ (P X₀ k) / (a : ℂ)) * p k) =
      ∑ k, starRingEnd ℂ (P X₀ k) / (a : ℂ) * P X k := by
    intro X
    rw [map_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [map_mul, MvPolynomial.eval_C, ← hp]
  refine ⟨∑ k, MvPolynomial.C (starRingEnd ℂ (P X₀ k) / (a : ℂ)) * p k, ?_, ?_, ?_⟩
  · refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun k _ => ?_)
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    exact hdeg k
  · rw [heval]
    have h1 : ∀ k, starRingEnd ℂ (P X₀ k) / (a : ℂ) * P X₀ k =
        ((‖P X₀ k‖ ^ 2 : ℝ) : ℂ) / a := by
      intro k
      rw [div_mul_eq_mul_div, Complex.conj_mul', Complex.ofReal_pow]
    simp_rw [h1]
    rw [← Finset.sum_div, ← Complex.ofReal_sum, ← ha2, Complex.ofReal_pow, sq, mul_div_assoc,
      div_self hac, mul_one]
  · intro X
    rw [heval]
    have hb : ∀ k, ‖starRingEnd ℂ (P X₀ k) / (a : ℂ) * P X k‖ = ‖P X₀ k‖ / a * ‖P X k‖ := by
      intro k
      rw [norm_mul, norm_div, RCLike.norm_conj, Complex.norm_real, Real.norm_of_nonneg ha0]
    refine (norm_sum_le _ _).trans ?_
    simp_rw [hb]
    refine (Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans_eq ?_
    have h1 : ∑ k, (‖P X₀ k‖ / a) ^ 2 = 1 := by
      simp_rw [div_pow]
      rw [← Finset.sum_div, ← ha2, div_self (pow_ne_zero 2 h0)]
    rw [h1, Real.sqrt_one, one_mul, vlen]

/-- On a circle of rotations, `e^{ijθ}` times a polynomial of degree `j` is a polynomial of degree
`2 j` in `e^{iθ}`. -/
private lemma polyTail_trig {ι : Type*} {j : ℕ} (q : MvPolynomial ι ℂ)
    (hq : q.totalDegree ≤ j) (W V : ι → ℝ) :
    ∃ Q : Polynomial ℂ, Q.natDegree ≤ 2 * j ∧ ∀ θ : ℝ,
      Q.eval (Complex.exp (θ * Complex.I)) = Complex.exp (θ * Complex.I) ^ j *
        MvPolynomial.eval (cvec fun i => W i * Real.cos θ + V i * Real.sin θ) q := by
  set a : ι → Polynomial ℂ := fun i =>
    Polynomial.C ((W i : ℂ) / 2) * (Polynomial.X ^ 2 + 1) +
      Polynomial.C ((V i : ℂ) / (2 * Complex.I)) * (Polynomial.X ^ 2 - 1) with ha
  have hdeg : ∀ i, (a i).natDegree ≤ 2 := fun i => by
    simp only [ha]
    compute_degree
  have hsize : ∀ d ∈ q.support, ∑ i ∈ d.support, d i ≤ j := fun d hd =>
    (MvPolynomial.le_totalDegree hd).trans hq
  refine ⟨∑ d ∈ q.support, Polynomial.C (q.coeff d) *
    (Polynomial.X ^ (j - ∑ i ∈ d.support, d i) * ∏ i ∈ d.support, a i ^ d i), ?_, fun θ => ?_⟩
  · refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun d hd => ?_
    refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    refine Polynomial.natDegree_mul_le.trans ?_
    have h1 : (∏ i ∈ d.support, a i ^ d i).natDegree ≤ ∑ i ∈ d.support, d i * 2 :=
      (Polynomial.natDegree_prod_le _ _).trans <| Finset.sum_le_sum fun i _ =>
        Polynomial.natDegree_pow_le.trans (Nat.mul_le_mul_left _ (hdeg i))
    rw [← Finset.sum_mul] at h1
    have h2 := hsize d hd
    have h3 := Polynomial.natDegree_X_pow_le (R := ℂ) (j - ∑ i ∈ d.support, d i)
    omega
  · set z := Complex.exp (θ * Complex.I) with hz
    have hz0 : z ≠ 0 := Complex.exp_ne_zero _
    have hax : ∀ i, (a i).eval z = z * ((W i * Real.cos θ + V i * Real.sin θ : ℝ) : ℂ) := by
      intro i
      have hc : Complex.cos θ = (z + z⁻¹) / 2 := by
        rw [Complex.cos, hz, ← Complex.exp_neg, neg_mul]
      have hs : Complex.sin θ = (z⁻¹ - z) * Complex.I / 2 := by
        rw [Complex.sin, hz, ← Complex.exp_neg, neg_mul]
      simp only [ha, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_sub]
      push_cast
      rw [hc, hs]
      field_simp
      ring_nf
      rw [Complex.I_sq]
      ring
    rw [Polynomial.eval_finsetSum, MvPolynomial.eval_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d hd => ?_
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_prod, hax, cvec, mul_pow]
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    have h2 : z ^ j = z ^ (j - ∑ i ∈ d.support, d i) * z ^ (∑ i ∈ d.support, d i) := by
      rw [← pow_add, Nat.sub_add_cancel (hsize d hd)]
    rw [h2]
    ring

/-- Points of a set of large measure with pairwise distance at least `s`. -/
private lemma polyTail_nodes {H : Set ℝ} {s : ℝ} (hs : 0 < s) (n : ℕ)
    (hH : ENNReal.ofReal (2 * s * n) < volume H) :
    ∀ k ≤ n + 1, ∃ T : Finset ℝ, T.card = k ∧ (T : Set ℝ) ⊆ H ∧
      (T : Set ℝ).Pairwise fun x y => s ≤ |x - y| := by
  intro k
  induction k with
  | zero => exact fun _ => ⟨∅, rfl, by simp, by simp⟩
  | succ k ih =>
    intro hk
    obtain ⟨T, hcard, hsub, hsep⟩ := ih (by omega)
    have hU : volume (⋃ x ∈ T, Set.Ioo (x - s) (x + s)) ≤ ENNReal.ofReal (2 * s * n) := by
      refine (measure_biUnion_finset_le T _).trans ?_
      have h1 : ∀ x ∈ T, volume (Set.Ioo (x - s) (x + s)) = ENNReal.ofReal (2 * s) :=
        fun x _ => by
          rw [Real.volume_Ioo]
          congr 1
          ring
      rw [Finset.sum_congr rfl h1, Finset.sum_const, hcard, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have : (k : ℝ) ≤ n := by exact_mod_cast (by omega : k ≤ n)
      nlinarith
    obtain ⟨y, hyH, hyU⟩ : ∃ y ∈ H, y ∉ ⋃ x ∈ T, Set.Ioo (x - s) (x + s) := by
      by_contra hcon
      push Not at hcon
      exact absurd (hH.trans_le ((measure_mono hcon).trans hU)) (lt_irrefl _)
    have hfar : ∀ x ∈ T, s ≤ |y - x| := fun x hx => by
      by_contra hlt
      rw [not_le, abs_lt] at hlt
      exact hyU (Set.mem_biUnion hx ⟨by linarith [hlt.1], by linarith [hlt.2]⟩)
    have hyT : y ∉ T := fun h => by
      have := hfar y h
      rw [sub_self, abs_zero] at this
      linarith
    refine ⟨insert y T, by rw [Finset.card_insert_of_notMem hyT, hcard], ?_, ?_⟩
    · rw [Finset.coe_insert]
      exact Set.insert_subset hyH hsub
    · rw [Finset.coe_insert]
      refine hsep.insert fun x hx _ => ⟨hfar x hx, ?_⟩
      rw [abs_sub_comm]
      exact hfar x hx

/-- Separated points in increasing order. -/
private lemma polyTail_sorted (T : Finset ℝ) {n : ℕ} (hT : T.card = n + 1) {s : ℝ}
    (hsep : (T : Set ℝ).Pairwise fun x y => s ≤ |x - y|) :
    ∃ θ : ℕ → ℝ, (∀ l ≤ n, θ l ∈ T) ∧
      ∀ l ≤ n, ∀ m ≤ n, |(l : ℝ) - m| * s ≤ |θ l - θ m| := by
  set e := T.orderEmbOfFin hT with he
  have hmem : ∀ a, e a ∈ T := fun a => T.orderEmbOfFin_mem hT a
  have key : ∀ l m : ℕ, l ≤ m → ∀ (hl : l < n + 1) (hm : m < n + 1),
      ((m : ℝ) - l) * s ≤ e ⟨m, hm⟩ - e ⟨l, hl⟩ := by
    intro l m hlm
    induction m, hlm using Nat.le_induction with
    | base => intro _ _; simp
    | succ m hlm ih =>
      intro hl hm
      have hm' : m < n + 1 := by omega
      have h1 : e ⟨m, hm'⟩ < e ⟨m + 1, hm⟩ := e.strictMono (Fin.mk_lt_mk.2 (Nat.lt_succ_self m))
      have h2 : s ≤ |e ⟨m + 1, hm⟩ - e ⟨m, hm'⟩| := hsep (hmem _) (hmem _) h1.ne'
      rw [abs_of_pos (sub_pos.2 h1)] at h2
      have := ih hl hm'
      push_cast
      linarith
  refine ⟨fun l => if h : l < n + 1 then e ⟨l, h⟩ else 0, fun l hl => ?_, ?_⟩
  · simp only [dite_eq_left (Nat.lt_succ_of_le hl)]
    exact hmem _
  · have main : ∀ l ≤ n, ∀ m ≤ n, l ≤ m → ∀ (hl' : l < n + 1) (hm' : m < n + 1),
        |(l : ℝ) - m| * s ≤ |e ⟨l, hl'⟩ - e ⟨m, hm'⟩| := by
      intro l _ m _ h hl' hm'
      rw [abs_sub_comm (l : ℝ), abs_of_nonneg (sub_nonneg.2 (Nat.cast_le.2 h)),
        abs_sub_comm (e _)]
      exact (key l m h hl' hm').trans (le_abs_self _)
    intro l hl m hm
    simp only [dite_eq_left (Nat.lt_succ_of_le hl), dite_eq_left (Nat.lt_succ_of_le hm)]
    rcases le_total l m with h | h
    · exact main l hl m hm h _ _
    · rw [abs_sub_comm (l : ℝ), abs_sub_comm (e _)]
      exact main m hm l hl h _ _

/-- The chord between two points of the circle at angular distance at most `π`. -/
private lemma polyTail_chord {x y : ℝ} (h : |x - y| ≤ Real.pi) :
    2 / Real.pi * |x - y| ≤ ‖Complex.exp (x * Complex.I) - Complex.exp (y * Complex.I)‖ := by
  have h1 : Complex.exp (x * Complex.I) - Complex.exp (y * Complex.I) =
      Complex.exp (y * Complex.I) * (Complex.exp (Complex.I * (x - y : ℝ)) - 1) := by
    rw [mul_sub, ← Complex.exp_add, mul_one]
    push_cast
    ring_nf
  rw [h1, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul,
    Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul, abs_two]
  have h2 : |x - y| / 2 ≤ Real.pi / 2 := by linarith
  have h3 := Real.mul_le_sin (by positivity : 0 ≤ |x - y| / 2) h2
  have h4 : Real.sin (|x - y| / 2) ≤ |Real.sin ((x - y) / 2)| := by
    rcases le_total 0 (x - y) with h0 | h0
    · rw [abs_of_nonneg h0]
      exact le_abs_self _
    · rw [abs_of_nonpos h0, neg_div, Real.sin_neg]
      exact neg_le_abs _
  linarith

/-- The product of the distances from `l` to the other integers of `[0, n]`. -/
private lemma polyTail_prod_dist {l n : ℕ} (h : l ≤ n) :
    ∏ m ∈ (Finset.range (n + 1)).erase l, |(l : ℝ) - m| =
      l.factorial * (n - l).factorial := by
  induction n, h using Nat.le_induction with
  | base =>
    rw [Finset.range_add_one, Finset.erase_insert Finset.notMem_range_self, Nat.sub_self,
      Nat.factorial_zero, Nat.cast_one, mul_one, ← Finset.prod_range_add_one_eq_factorial,
      Nat.cast_prod, ← Finset.prod_range_reflect]
    refine Finset.prod_congr rfl fun m hm => ?_
    have h1 : m + 1 ≤ l := Finset.mem_range.1 hm
    have h2 : ((l - 1 - m : ℕ) : ℝ) = l - (m + 1) := by
      rw [show l - 1 - m = l - (m + 1) by omega, Nat.cast_sub h1]
      push_cast
      ring
    rw [h2, sub_sub_cancel, abs_of_nonneg (by positivity)]
    push_cast
    ring
  | succ n hn ih =>
    have h1 : (l : ℝ) ≤ n := Nat.cast_le.2 hn
    rw [Finset.range_add_one, Finset.erase_insert_of_ne (by omega : n + 1 ≠ l),
      Finset.prod_insert (by simp), ih, Nat.succ_sub hn, Nat.factorial_succ, abs_sub_comm,
      abs_of_nonneg (by push_cast; linarith)]
    push_cast [Nat.cast_sub hn]
    ring

/-- The Lagrange bound at `2 j + 1` separated points of a semicircle. -/
private lemma polyTail_interp {j : ℕ} (hj : 1 ≤ j) (Q : Polynomial ℂ) (hQ : Q.natDegree ≤ 2 * j)
    {t : ℝ} (ht : 0 ≤ t) (θ : ℕ → ℝ)
    (hsep : ∀ l ≤ 2 * j, ∀ m ≤ 2 * j, |(l : ℝ) - m| * (Real.pi / (32 * j)) ≤ |θ l - θ m|)
    (hsemi : ∀ l ≤ 2 * j, ∀ m ≤ 2 * j, |θ l - θ m| ≤ Real.pi)
    (hval : ∀ l ≤ 2 * j, ‖Q.eval (Complex.exp (θ l * Complex.I))‖ ≤ t) :
    ‖Q.eval 1‖ ≤ 96 ^ (2 * j) * t := by
  set z : ℕ → ℂ := fun l => Complex.exp (θ l * Complex.I) with hz
  set S := Finset.range (2 * j + 1) with hS
  have hmem : ∀ l ∈ S, l ≤ 2 * j := fun l hl => Nat.le_of_lt_succ (Finset.mem_range.1 hl)
  have hjr : (0 : ℝ) < j := by exact_mod_cast hj
  have hpi := Real.pi_pos
  have hchord : ∀ l ∈ S, ∀ m ∈ S, |(l : ℝ) - m| / (16 * j) ≤ ‖z l - z m‖ := by
    intro l hl m hm
    refine le_trans ?_ (polyTail_chord (hsemi l (hmem l hl) m (hmem m hm)))
    have := mul_le_mul_of_nonneg_left (hsep l (hmem l hl) m (hmem m hm))
      (by positivity : (0 : ℝ) ≤ 2 / Real.pi)
    refine le_trans (le_of_eq ?_) this
    field_simp
    ring
  have hpos : ∀ l m : ℕ, l ≠ m → 0 < |(l : ℝ) - m| / (16 * j) := fun l m h => by
    have : (l : ℝ) - m ≠ 0 := sub_ne_zero.2 (by exact_mod_cast h)
    positivity
  have hinj : Set.InjOn z S := by
    intro l hl m hm h
    by_contra hne
    have h1 := (hpos l m hne).trans_le (hchord l hl m hm)
    rw [h, sub_self, norm_zero] at h1
    exact lt_irrefl _ h1
  have hQdeg : Q.degree < S.card := by
    rw [hS, Finset.card_range]
    exact lt_of_le_of_lt Polynomial.degree_le_natDegree (by exact_mod_cast Nat.lt_succ_of_le hQ)
  have hint := Lagrange.eq_interpolate hinj hQdeg
  have hbasis : ∀ l ∈ S, ‖(Lagrange.basis S z l).eval 1‖ ≤
      (32 * j) ^ (2 * j) / (l.factorial * (2 * j - l).factorial) := by
    intro l hl
    rw [Lagrange.basis, Polynomial.eval_prod, norm_prod]
    have h1 : ∀ m ∈ S.erase l, ‖(Lagrange.basisDivisor (z l) (z m)).eval 1‖ ≤
        32 * j / |(l : ℝ) - m| := by
      intro m hm
      obtain ⟨hne, hm⟩ := Finset.mem_erase.1 hm
      rw [Lagrange.basisDivisor, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_C, norm_mul, norm_inv]
      have h2 : ‖1 - z m‖ ≤ 2 := by
        refine (norm_sub_le _ _).trans_eq ?_
        simp only [hz, norm_one, Complex.norm_exp_ofReal_mul_I]
        norm_num
      have h3 := hchord l hl m hm
      have h4 := hpos l m hne.symm
      calc ‖z l - z m‖⁻¹ * ‖1 - z m‖ ≤ (|(l : ℝ) - m| / (16 * j))⁻¹ * 2 :=
            mul_le_mul (inv_anti₀ h4 h3) h2 (norm_nonneg _) (inv_nonneg.2 h4.le)
        _ = 32 * j / |(l : ℝ) - m| := by
            rw [inv_div]
            ring
    refine (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) h1).trans_eq ?_
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_erase_of_mem hl, hS,
      Finset.card_range, Nat.add_sub_cancel, polyTail_prod_dist (hmem l hl)]
  have hsum : ‖Q.eval 1‖ ≤
      ∑ l ∈ S, t * ((32 * j) ^ (2 * j) / (l.factorial * (2 * j - l).factorial)) := by
    conv_lhs => rw [hint]
    rw [Lagrange.interpolate_apply, Polynomial.eval_finsetSum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l hl => ?_)
    rw [Polynomial.eval_mul, Polynomial.eval_C, norm_mul]
    exact mul_le_mul (hval l (hmem l hl)) (hbasis l hl) (norm_nonneg _) ht
  have hfac : ∑ l ∈ S, (1 : ℝ) / (l.factorial * (2 * j - l).factorial) =
      2 ^ (2 * j) / (2 * j).factorial := by
    rw [eq_div_iff (by positivity), Finset.sum_mul]
    have h1 : ∀ l ∈ S, 1 / ((l.factorial : ℝ) * (2 * j - l).factorial) * (2 * j).factorial =
        ((2 * j).choose l : ℝ) := by
      intro l hl
      rw [Nat.cast_choose ℝ (hmem l hl)]
      ring
    rw [Finset.sum_congr rfl h1, hS]
    exact_mod_cast Nat.sum_range_choose (2 * j)
  have hexp : ((2 * j : ℕ) : ℝ) ^ (2 * j) / (2 * j).factorial ≤ 3 ^ (2 * j) := by
    refine (Real.pow_div_factorial_le_exp _ (by positivity) _).trans ?_
    rw [← Real.exp_one_pow]
    exact pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_three.le _
  have h1 : ∑ l ∈ S, t * ((32 * (j : ℝ)) ^ (2 * j) / (l.factorial * (2 * j - l).factorial)) =
      t * 32 ^ (2 * j) * (((2 * j : ℕ) : ℝ) ^ (2 * j) / (2 * j).factorial) := by
    have h2 : ∑ l ∈ S, t * ((32 * (j : ℝ)) ^ (2 * j) / (l.factorial * (2 * j - l).factorial)) =
        t * (32 * (j : ℝ)) ^ (2 * j) *
          ∑ l ∈ S, (1 : ℝ) / (l.factorial * (2 * j - l).factorial) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ => by ring
    have h3 : (32 * (j : ℝ)) ^ (2 * j) * 2 ^ (2 * j) =
        32 ^ (2 * j) * ((2 * j : ℕ) : ℝ) ^ (2 * j) := by
      rw [← mul_pow, ← mul_pow]
      push_cast
      ring
    rw [h2, hfac, mul_div_assoc', mul_div_assoc', mul_assoc, h3, ← mul_assoc]
  refine hsum.trans ?_
  rw [h1, show (96 : ℝ) = 32 * 3 by norm_num, mul_pow,
    show (32 : ℝ) ^ (2 * j) * 3 ^ (2 * j) * t = t * 32 ^ (2 * j) * 3 ^ (2 * j) by ring]
  exact mul_le_mul_of_nonneg_left hexp (by positivity)

/-- On a circle of rotations: if the norm is at most `t` on a quarter of the angles, its value at
angle zero is at most `C^j t`; proof of (29.5) [eq:P30]. -/
theorem poly_circle : ∃ C : ℝ, 1 ≤ C ∧ ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (j : ℕ), 1 ≤ j →
    ∀ P : (ι → ℂ) → κ → ℂ, PolyMap j P → ∀ (W V : ι → ℝ) (t : ℝ), 0 ≤ t →
    ENNReal.ofReal (Real.pi / 2) ≤ volume {θ : ℝ | θ ∈ Set.Icc 0 (2 * Real.pi) ∧
      vlen (P (cvec fun i => W i * Real.cos θ + V i * Real.sin θ)) ≤ t} →
    vlen (P (cvec W)) ≤ C ^ j * t := by
  refine ⟨9216, by norm_num, fun ι κ _ _ j hj P hP W V t ht hvol => ?_⟩
  rcases eq_or_ne (vlen (P (cvec W))) 0 with h0 | h0
  · rw [h0]
    positivity
  obtain ⟨q, hqdeg, hqW, hqle⟩ := polyTail_projection hP (cvec W) h0
  obtain ⟨Q, hQdeg, hQ⟩ := polyTail_trig q hqdeg W V
  set G : Set ℝ := {θ : ℝ | θ ∈ Set.Icc 0 (2 * Real.pi) ∧
    vlen (P (cvec fun i => W i * Real.cos θ + V i * Real.sin θ)) ≤ t} with hG
  have hpi := Real.pi_pos
  obtain ⟨a, ha⟩ : ∃ a : ℝ,
      ENNReal.ofReal (Real.pi / 4) ≤ volume (G ∩ Set.Icc a (a + Real.pi)) := by
    by_contra hcon
    push Not at hcon
    have h1 : G ⊆ (G ∩ Set.Icc 0 (0 + Real.pi)) ∪
        (G ∩ Set.Icc Real.pi (Real.pi + Real.pi)) := by
      intro θ hθ
      have h2 : θ ∈ Set.Icc 0 (2 * Real.pi) := hθ.1
      rw [zero_add]
      rcases le_total θ Real.pi with h | h
      · exact Or.inl ⟨hθ, h2.1, h⟩
      · exact Or.inr ⟨hθ, h, by linarith [h2.2]⟩
    have h3 := (hvol.trans (measure_mono h1)).trans (measure_union_le _ _)
    have h4 := ENNReal.add_lt_add (hcon 0) (hcon Real.pi)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      show Real.pi / 4 + Real.pi / 4 = Real.pi / 2 by ring] at h4
    exact absurd (h3.trans_lt h4) (lt_irrefl _)
  have hjr : (0 : ℝ) < j := by exact_mod_cast hj
  have hs : (0 : ℝ) < Real.pi / (32 * j) := by positivity
  have hH : ENNReal.ofReal (2 * (Real.pi / (32 * j)) * ((2 * j : ℕ) : ℝ)) <
      volume (G ∩ Set.Icc a (a + Real.pi)) := by
    refine lt_of_lt_of_le ?_ ha
    have h1 : 2 * (Real.pi / (32 * j)) * ((2 * j : ℕ) : ℝ) = Real.pi / 8 := by
      push_cast
      field_simp
      ring
    rw [h1, ENNReal.ofReal_lt_ofReal_iff (by positivity)]
    linarith
  obtain ⟨T, hT, hTsub, hTsep⟩ := polyTail_nodes hs (2 * j) hH (2 * j + 1) le_rfl
  obtain ⟨θ, hθmem, hθsep⟩ := polyTail_sorted T hT hTsep
  have hθH : ∀ l ≤ 2 * j, θ l ∈ G ∩ Set.Icc a (a + Real.pi) := fun l hl => hTsub (hθmem l hl)
  have hb := polyTail_interp hj Q hQdeg ht θ hθsep (fun l hl m hm => by
      have h1 := (hθH l hl).2
      have h2 := (hθH m hm).2
      rw [abs_sub_le_iff]
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]) (fun l hl => by
      rw [hQ, norm_mul, norm_pow, Complex.norm_exp_ofReal_mul_I, one_pow, one_mul]
      exact (hqle _).trans (hθH l hl).1.2)
  have h1 : Q.eval 1 = (vlen (P (cvec W)) : ℂ) := by
    have h2 := hQ 0
    simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_pow, one_mul, Real.cos_zero,
      Real.sin_zero, mul_one, mul_zero, add_zero] at h2
    rw [h2, hqW]
  have h3 : 0 ≤ vlen (P (cvec W)) := Real.sqrt_nonneg _
  rw [h1, Complex.norm_real, Real.norm_of_nonneg h3] at hb
  refine hb.trans (le_of_eq ?_)
  rw [pow_mul]
  norm_num

/-! ### The squaring inequality -/

/-- The pair of standard Gaussian vectors is invariant under rotation. -/
private lemma polyTail_rotation (ι : Type*) [Fintype ι] (θ : ℝ) :
    MeasurePreserving (fun x : (ι → ℝ) × (ι → ℝ) =>
      (fun i => x.1 i * Real.cos θ + x.2 i * Real.sin θ,
        fun i => -x.1 i * Real.sin θ + x.2 i * Real.cos θ))
      ((stdGauss ι).prod (stdGauss ι)) ((stdGauss ι).prod (stdGauss ι)) := by
  unfold stdGauss
  have h1 : MeasurePreserving (ContinuousLinearMap.rotation (E := ℝ) θ)
      ((ProbabilityTheory.gaussianReal 0 1).prod (ProbabilityTheory.gaussianReal 0 1))
      ((ProbabilityTheory.gaussianReal 0 1).prod (ProbabilityTheory.gaussianReal 0 1)) :=
    ⟨(ContinuousLinearMap.rotation (E := ℝ) θ).continuous.measurable,
      ProbabilityTheory.IsGaussian.map_rotation_eq_self
        ProbabilityTheory.integral_id_gaussianReal θ⟩
  have h2 := measurePreserving_arrowProdEquivProdArrow ℝ ℝ ι
    (fun _ => ProbabilityTheory.gaussianReal 0 1) (fun _ => ProbabilityTheory.gaussianReal 0 1)
  have h3 := measurePreserving_pi
    (fun _ : ι => (ProbabilityTheory.gaussianReal 0 1).prod (ProbabilityTheory.gaussianReal 0 1))
    (fun _ : ι => (ProbabilityTheory.gaussianReal 0 1).prod (ProbabilityTheory.gaussianReal 0 1))
    (fun _ => h1)
  have h4 := (h2.comp h3).comp h2.symm
  convert h4 using 1
  funext x
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · change x.1 i * Real.cos θ + x.2 i * Real.sin θ = Real.cos θ * x.1 i + Real.sin θ * x.2 i
    ring
  · change -x.1 i * Real.sin θ + x.2 i * Real.cos θ = -Real.sin θ * x.1 i + Real.cos θ * x.2 i
    ring

/-- A shift of the angle does not increase the measure of a periodic set in one period. -/
private lemma polyTail_shift {S : Set ℝ} (hS : MeasurableSet S)
    (hper : ∀ x, x + 2 * Real.pi ∈ S ↔ x ∈ S) (c : ℝ) :
    volume {θ : ℝ | θ ∈ Set.Icc 0 (2 * Real.pi) ∧ θ + c ∈ S} =
      volume (S ∩ Set.Ioc 0 (0 + 2 * Real.pi)) := by
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hP : Function.Periodic (fun x => x ∈ S) (2 * Real.pi) := fun x => propext (hper x)
  have hfd := (isAddFundamentalDomain_Ioc h2pi c).measure_set_eq
    (isAddFundamentalDomain_Ioc h2pi 0) hS (fun g => by
      obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.1 g.property
      ext x
      change ((g : ℝ) + x ∈ S) ↔ x ∈ S
      rw [← hn, add_comm]
      exact iff_of_eq (hP.zsmul n x))
  have h1 : {θ : ℝ | θ ∈ Set.Icc 0 (2 * Real.pi) ∧ θ + c ∈ S} =
      (fun θ => θ + c) ⁻¹' (S ∩ Set.Icc c (c + 2 * Real.pi)) := by
    ext θ
    constructor
    · rintro ⟨h, h'⟩
      exact ⟨h', by linarith [h.1], by linarith [h.2]⟩
    · rintro ⟨h', h⟩
      exact ⟨⟨by linarith [h.1], by linarith [h.2]⟩, h'⟩
  rw [h1, measure_preimage_add_right, ← hfd]
  exact measure_congr (ae_eq_set_inter Filter.EventuallyEqSet.rfl Ioc_ae_eq_Icc.symm)

/-- (29.5) [eq:P30]: `p(C^j t) ≤ 2 p(t)²`. -/
theorem polyTail_sq : ∃ C : ℝ, 1 ≤ C ∧ ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (j : ℕ), 1 ≤ j →
    ∀ P : (ι → ℂ) → κ → ℂ, PolyMap j P → ∀ t : ℝ, 0 ≤ t →
    polyTail P (C ^ j * t) ≤ 2 * polyTail P t ^ 2 := by
  obtain ⟨C, hC, hcirc⟩ := poly_circle
  refine ⟨C, hC, fun ι κ _ _ j hj P hP t ht => ?_⟩
  have hprob : IsProbabilityMeasure (stdGauss ι) := by
    unfold stdGauss
    infer_instance
  have hf : Continuous fun W : ι → ℝ => vlen (P (cvec W)) := polyTail_continuous hP
  set A : Set (ι → ℝ) := {W | C ^ j * t < vlen (P (cvec W))} with hA
  set B : Set (ι → ℝ) := {W | t < vlen (P (cvec W))} with hB
  change stdGauss ι A ≤ 2 * stdGauss ι B ^ 2
  have hAm : MeasurableSet A := (isOpen_lt continuous_const hf).measurableSet
  have hBm : MeasurableSet B := (isOpen_lt continuous_const hf).measurableSet
  set R : ℝ → (ι → ℝ) × (ι → ℝ) → (ι → ℝ) × (ι → ℝ) := fun θ x =>
    (fun i => x.1 i * Real.cos θ + x.2 i * Real.sin θ,
      fun i => -x.1 i * Real.sin θ + x.2 i * Real.cos θ) with hR
  set E : Set (ℝ × ((ι → ℝ) × (ι → ℝ))) := {y | R y.1 y.2 ∈ B ×ˢ B} with hE
  have hRc : Continuous fun y : ℝ × ((ι → ℝ) × (ι → ℝ)) => R y.1 y.2 := by
    simp only [hR]
    fun_prop
  have hEm : MeasurableSet E := hRc.measurable (hBm.prod hBm)
  set μ := (volume : Measure ℝ).restrict (Set.Icc 0 (2 * Real.pi)) with hμ
  set ν := (stdGauss ι).prod (stdGauss ι) with hν
  have h1 : (μ.prod ν) E = ENNReal.ofReal (2 * Real.pi) * stdGauss ι B ^ 2 := by
    rw [Measure.prod_apply hEm]
    have h : ∀ θ, ν (Prod.mk θ ⁻¹' E) = stdGauss ι B ^ 2 := fun θ => by
      have h2 := (polyTail_rotation ι θ).measure_preimage (hBm.prod hBm).nullMeasurableSet
      rw [sq, ← Measure.prod_prod]
      exact h2
    rw [lintegral_congr h, lintegral_const, hμ, Measure.restrict_apply_univ, Real.volume_Icc,
      sub_zero, mul_comm]
  have h2 : ENNReal.ofReal Real.pi * stdGauss ι A ≤ (μ.prod ν) E := by
    rw [Measure.prod_apply_symm hEm]
    have h : ∀ x ∈ A ×ˢ (Set.univ : Set (ι → ℝ)),
        ENNReal.ofReal Real.pi ≤ μ ((fun θ => (θ, x)) ⁻¹' E) := by
      intro x hx
      have hxA : C ^ j * t < vlen (P (cvec x.1)) := hx.1
      set g : ℝ → ℝ := fun θ =>
        vlen (P (cvec fun i => x.1 i * Real.cos θ + x.2 i * Real.sin θ)) with hg
      set S : Set ℝ := {θ | g θ ≤ t} with hSdef
      have hgc : Continuous g := hf.comp (by fun_prop)
      have hSm : MeasurableSet S := (isClosed_le hgc continuous_const).measurableSet
      have hper : ∀ θ, θ + 2 * Real.pi ∈ S ↔ θ ∈ S := fun θ => by
        simp only [hSdef, hg, Set.mem_ofPred_eq, Real.cos_add_two_pi, Real.sin_add_two_pi]
      have hG : volume {θ | θ ∈ Set.Icc 0 (2 * Real.pi) ∧ θ ∈ S} <
          ENNReal.ofReal (Real.pi / 2) := by
        rw [← not_le]
        intro h
        exact absurd (hcirc ι κ j hj P hP x.1 x.2 t ht h) (not_le.2 hxA)
      have hG' : volume {θ | θ ∈ Set.Icc 0 (2 * Real.pi) ∧ θ + Real.pi / 2 ∈ S} ≤
          volume {θ | θ ∈ Set.Icc 0 (2 * Real.pi) ∧ θ ∈ S} := by
        rw [polyTail_shift hSm hper]
        exact measure_mono fun θ hθ => ⟨⟨hθ.2.1.le, by simpa using hθ.2.2⟩, hθ.1⟩
      have hrot : ∀ θ, vlen (P (cvec (R θ x).2)) = g (θ + Real.pi / 2) := fun θ => by
        simp only [hR, hg, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two, mul_neg, neg_mul]
      have hcover : Set.Icc 0 (2 * Real.pi) ⊆
          (((fun θ => (θ, x)) ⁻¹' E) ∩ Set.Icc 0 (2 * Real.pi)) ∪
            ({θ | θ ∈ Set.Icc 0 (2 * Real.pi) ∧ θ ∈ S} ∪
              {θ | θ ∈ Set.Icc 0 (2 * Real.pi) ∧ θ + Real.pi / 2 ∈ S}) := by
        intro θ hθ
        rcases le_or_gt (g θ) t with h | h
        · exact Or.inr (Or.inl ⟨hθ, h⟩)
        rcases le_or_gt (g (θ + Real.pi / 2)) t with h' | h'
        · exact Or.inr (Or.inr ⟨hθ, h'⟩)
        refine Or.inl ⟨⟨h, ?_⟩, hθ⟩
        change t < vlen (P (cvec (R θ x).2))
        rwa [hrot]
      have hpre : MeasurableSet ((fun θ => (θ, x)) ⁻¹' E) := measurable_prodMk_right hEm
      rw [hμ, Measure.restrict_apply hpre]
      have h4 := (measure_mono (μ := volume) hcover).trans
        ((measure_union_le _ _).trans (add_le_add le_rfl (measure_union_le _ _)))
      rw [Real.volume_Icc, sub_zero] at h4
      have h5 : ENNReal.ofReal (2 * Real.pi) ≤
          volume (((fun θ => (θ, x)) ⁻¹' E) ∩ Set.Icc 0 (2 * Real.pi)) +
            ENNReal.ofReal Real.pi := by
        refine h4.trans (add_le_add le_rfl ?_)
        refine (add_le_add hG.le (hG'.trans hG.le)).trans_eq ?_
        rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]
      have h6 : ENNReal.ofReal (2 * Real.pi) =
          ENNReal.ofReal Real.pi + ENNReal.ofReal Real.pi := by
        rw [two_mul, ENNReal.ofReal_add Real.pi_pos.le Real.pi_pos.le]
      rw [h6] at h5
      exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).1 h5
    refine le_trans ?_ (setLIntegral_le_lintegral (A ×ˢ Set.univ) _)
    refine le_trans ?_ (setLIntegral_mono' (hAm.prod MeasurableSet.univ) h)
    rw [setLIntegral_const, hν, Measure.prod_prod, measure_univ, mul_one]
  have h3 : ENNReal.ofReal Real.pi * stdGauss ι A ≤
      ENNReal.ofReal Real.pi * (2 * stdGauss ι B ^ 2) := by
    refine (h2.trans_eq h1).trans_eq ?_
    rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
    ring
  exact (ENNReal.mul_le_mul_iff_right (by simp [Real.pi_pos]) ENNReal.ofReal_ne_top).1 h3

/-! ### Iteration and second moment -/

/-- The iteration of (29.5) [eq:P30] from `p(t) ≤ 1/8`. -/
theorem polyTail_iterate : ∃ C : ℝ, 1 ≤ C ∧ ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (j : ℕ),
    1 ≤ j → ∀ P : (ι → ℂ) → κ → ℂ, PolyMap j P → ∀ t : ℝ, 0 ≤ t → polyTail P t ≤ 1 / 8 →
    ∀ l : ℕ, polyTail P (C ^ (j * l) * t) ≤ ENNReal.ofReal ((1 / 4) ^ (2 ^ l) / 2) := by
  obtain ⟨C, hC, hsq⟩ := polyTail_sq
  refine ⟨C, hC, fun ι κ _ _ j hj P hP t ht hp l => ?_⟩
  have hC0 : 0 ≤ C := zero_le_one.trans hC
  induction l with
  | zero =>
    rw [mul_zero, pow_zero, one_mul]
    refine hp.trans (le_of_eq ?_)
    rw [show ((1 / 4 : ℝ) ^ (2 ^ 0) / 2) = 1 / 8 by norm_num,
      ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
  | succ l ih =>
    have h1 : C ^ (j * (l + 1)) * t = C ^ j * (C ^ (j * l) * t) := by
      rw [mul_add, mul_one, pow_add]
      ring
    rw [h1]
    refine (hsq ι κ j hj P hP _ (mul_nonneg (pow_nonneg hC0 _) ht)).trans ?_
    refine (mul_le_mul_right (pow_le_pow_left' ih 2) 2).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_pow (by positivity), show (2 : ENNReal) = ENNReal.ofReal 2 by norm_num,
      ← ENNReal.ofReal_mul (by norm_num)]
    congr 1
    rw [pow_succ 2 l, pow_mul]
    ring

/-- The exponent bound for the shells of the second moment. -/
private lemma polyTail_exponent {n m : ℕ} (h : n ≤ 2 ^ m) (l : ℕ) :
    n * (l + 1) ≤ 2 ^ l + n * (m + 1) := by
  rcases le_total l m with hl | hl
  · exact (Nat.mul_le_mul_left _ (by omega)).trans (Nat.le_add_left _ _)
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hl
    have h1 : n * (d + 1) ≤ 2 ^ (m + d) := by
      rw [pow_add]
      exact Nat.mul_le_mul h Nat.lt_two_pow_self
    nlinarith

/-- The second moment from `p(t) ≤ 1/8`, after (29.5) [eq:P30]. -/
theorem poly_second_moment : ∃ C : ℝ, 1 ≤ C ∧ ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (j : ℕ),
    1 ≤ j → ∀ P : (ι → ℂ) → κ → ℂ, PolyMap j P → ∀ t : ℝ, 0 ≤ t → polyTail P t ≤ 1 / 8 →
    ∫⁻ W, ENNReal.ofReal (vlen (P (cvec W)) ^ 2) ∂stdGauss ι ≤
      ENNReal.ofReal (((C * j) ^ (C * j) * t) ^ 2) := by
  obtain ⟨C₀, hC₀, hit⟩ := polyTail_iterate
  obtain ⟨K, hK⟩ := pow_unbounded_of_one_lt (max C₀ 2) (one_lt_two (α := ℝ))
  have hK1 : 1 ≤ K := by
    rcases Nat.eq_zero_or_pos K with h | h
    · rw [h, pow_zero] at hK
      linarith [le_max_right C₀ 2]
    · exact h
  refine ⟨((8 * K : ℕ) : ℝ), by exact_mod_cast (by omega : 1 ≤ 8 * K),
    fun ι κ _ _ j hj P hP t ht hp => ?_⟩
  have hprob : IsProbabilityMeasure (stdGauss ι) := by
    unfold stdGauss
    infer_instance
  set f : (ι → ℝ) → ℝ := fun W => vlen (P (cvec W)) with hfdef
  have hf : Continuous f := polyTail_continuous hP
  have hf0 : ∀ W, 0 ≤ f W := fun W => Real.sqrt_nonneg _
  have htail : ∀ s, polyTail P s = stdGauss ι {W | s < f W} := fun s => rfl
  have hit' := hit ι κ j hj P hP t ht hp
  change ∫⁻ W, ENNReal.ofReal (f W ^ 2) ∂stdGauss ι ≤ _
  rcases ht.eq_or_lt with rfl | ht0
  · have h0 : stdGauss ι {W | 0 < f W} ≤ 0 := by
      have hlim : Filter.Tendsto (fun l : ℕ => ENNReal.ofReal ((1 / 4 : ℝ) ^ l)) Filter.atTop
          (nhds 0) := by
        rw [← ENNReal.ofReal_zero]
        exact ENNReal.tendsto_ofReal
          (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
      refine ge_of_tendsto' hlim fun l => ?_
      have h1 := hit' l
      rw [mul_zero, htail] at h1
      refine h1.trans (ENNReal.ofReal_le_ofReal ?_)
      have h2 : (1 / 4 : ℝ) ^ (2 ^ l) ≤ (1 / 4) ^ l :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) Nat.lt_two_pow_self.le
      have h3 : (0 : ℝ) ≤ (1 / 4) ^ (2 ^ l) := by positivity
      linarith
    have h1 : ∀ᵐ W ∂stdGauss ι, ENNReal.ofReal (f W ^ 2) = 0 := by
      rw [ae_iff]
      refine measure_mono_null (fun W hW => ?_) (nonpos_iff_eq_zero.1 h0)
      rcases (hf0 W).eq_or_lt with h | h
      · exact absurd (by rw [← h]; simp) hW
      · exact h
    rw [lintegral_congr_ae h1, lintegral_zero]
    exact zero_le
  set A := max C₀ 2 with hA
  set a := A ^ j with ha
  set n := 2 * j * K with hn
  set m := Nat.log 2 n + 1 with hm
  set M : ℝ := 2 ^ (n * (m + 1)) with hM
  have hA2 : 2 ≤ A := le_max_right _ _
  have hA0 : 0 ≤ A := zero_le_two.trans hA2
  have ha1 : 1 < a := one_lt_pow₀ (one_lt_two.trans_le hA2) (by omega)
  have ha0 : 0 ≤ a := zero_le_one.trans ha1.le
  have hn0 : n ≠ 0 := Nat.mul_ne_zero (by omega) (by omega)
  have hnm : n ≤ 2 ^ m := (Nat.lt_pow_succ_log_self one_lt_two n).le
  have hM2 : 2 ≤ M := by
    have : 1 ≤ n * (m + 1) := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero hn0 (by omega))
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ M := pow_le_pow_right₀ (by norm_num) this
  have hterm : ∀ l : ℕ, ENNReal.ofReal (a ^ (2 * (l + 1))) * polyTail P (a ^ l * t) ≤
      ENNReal.ofReal (M / 2 * (1 / 2) ^ (l + 1)) := by
    intro l
    have h1 : polyTail P (a ^ l * t) ≤ ENNReal.ofReal ((1 / 4) ^ (2 ^ l) / 2) := by
      refine le_trans (measure_mono fun W (hW : a ^ l * t < f W) => ?_) (hit' l)
      refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right ?_ ht) hW
      rw [ha, ← pow_mul]
      exact pow_le_pow_left₀ (zero_le_one.trans hC₀) (le_max_left _ _) _
    refine (mul_le_mul_right h1 _).trans ?_
    rw [← ENNReal.ofReal_mul (pow_nonneg ha0 _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h2 : a ^ (2 * (l + 1)) ≤ M * 2 ^ (2 ^ l) := by
      calc a ^ (2 * (l + 1)) = A ^ (j * (2 * (l + 1))) := by rw [ha, ← pow_mul]
        _ ≤ (2 ^ K) ^ (j * (2 * (l + 1))) := pow_le_pow_left₀ hA0 hK.le _
        _ = 2 ^ (n * (l + 1)) := by
            rw [← pow_mul, hn]
            congr 1
            ring
        _ ≤ 2 ^ (2 ^ l + n * (m + 1)) :=
            pow_le_pow_right₀ (by norm_num) (polyTail_exponent hnm l)
        _ = M * 2 ^ (2 ^ l) := by rw [pow_add, hM, mul_comm]
    have h3 : (1 / 2 : ℝ) ^ (2 ^ l) ≤ (1 / 2) ^ (l + 1) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) Nat.lt_two_pow_self
    have h4 : (2 : ℝ) ^ (2 ^ l) * (1 / 4) ^ (2 ^ l) = (1 / 2) ^ (2 ^ l) := by
      rw [← mul_pow]
      norm_num
    have hM0 : 0 ≤ M := zero_le_two.trans hM2
    calc a ^ (2 * (l + 1)) * ((1 / 4) ^ (2 ^ l) / 2)
        ≤ M * 2 ^ (2 ^ l) * ((1 / 4) ^ (2 ^ l) / 2) :=
          mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = M / 2 * (2 ^ (2 ^ l) * (1 / 4) ^ (2 ^ l)) := by ring
      _ ≤ M / 2 * (1 / 2) ^ (l + 1) := by
          rw [h4]
          exact mul_le_mul_of_nonneg_left h3 (by positivity)
  have hM0 : 0 ≤ M := zero_le_two.trans hM2
  have hsum : ∑' l : ℕ, ENNReal.ofReal (M / 2 * (1 / 2) ^ (l + 1)) = ENNReal.ofReal (M / 2) := by
    have h1 : HasSum (fun l : ℕ => M / 2 * (1 / 2) ^ (l + 1)) (M / 2) := by
      have e : (fun l : ℕ => M / 2 * (1 / 2) ^ (l + 1)) = fun l => M / 4 * (1 / 2) ^ l := by
        funext l
        rw [pow_succ]
        ring
      have h2 := hasSum_geometric_two.mul_left (M / 4)
      rw [e, show M / 2 = M / 4 * 2 by ring]
      exact h2
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun l => by positivity) h1.summable, h1.tsum_eq]
  have hpt : ∀ W, ENNReal.ofReal (f W ^ 2) ≤ ENNReal.ofReal (t ^ 2) +
      ∑' l : ℕ, Set.indicator {W | a ^ l * t < f W}
        (fun _ => ENNReal.ofReal (t ^ 2) * ENNReal.ofReal (a ^ (2 * (l + 1)))) W := by
    intro W
    rcases le_or_gt (f W) t with h | h
    · exact le_add_right (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (hf0 W) h 2))
    have hex : ∃ k, f W ≤ a ^ k * t := by
      obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (f W / t) ha1
      exact ⟨k, ((div_lt_iff₀ ht0).1 hk).le⟩
    have hk0 : Nat.find hex ≠ 0 := fun h0 => by
      have := Nat.find_spec hex
      rw [h0, pow_zero, one_mul] at this
      exact absurd this (not_le.2 h)
    obtain ⟨L, hL⟩ := Nat.exists_eq_succ_of_ne_zero hk0
    have h1 : a ^ L * t < f W := not_le.1 (Nat.find_min hex (by omega))
    have h2 : f W ≤ a ^ (L + 1) * t := by
      have := Nat.find_spec hex
      rwa [hL] at this
    refine le_add_left (le_trans ?_ (le_tsum _ L))
    rw [Set.indicator_of_mem (show W ∈ {W | a ^ L * t < f W} from h1),
      ← ENNReal.ofReal_mul (sq_nonneg t)]
    refine ENNReal.ofReal_le_ofReal ((pow_le_pow_left₀ (hf0 W) h2 2).trans_eq ?_)
    rw [mul_pow, ← pow_mul, mul_comm (L + 1), mul_comm]
  have hmeas : ∀ l : ℕ, MeasurableSet {W | a ^ l * t < f W} := fun l =>
    (isOpen_lt continuous_const hf).measurableSet
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
    lintegral_tsum fun l => (measurable_const.indicator (hmeas l)).aemeasurable]
  simp_rw [lintegral_indicator_const (hmeas _), mul_assoc, ← htail]
  rw [ENNReal.tsum_mul_left]
  refine (add_le_add le_rfl
    (mul_le_mul_right ((tsum_le_tsum hterm).trans_eq hsum) _)).trans ?_
  have hM2' : (0 : ℝ) ≤ M / 2 := by positivity
  have h1 : ENNReal.ofReal (t ^ 2) + ENNReal.ofReal (t ^ 2) * ENNReal.ofReal (M / 2) =
      ENNReal.ofReal (t ^ 2 * (1 + M / 2)) := by
    rw [ENNReal.ofReal_mul (sq_nonneg t), ENNReal.ofReal_add zero_le_one hM2', ENNReal.ofReal_one,
      mul_add, mul_one]
  rw [h1]
  refine ENNReal.ofReal_le_ofReal ?_
  have h2 : 2 ^ (m + 1) ≤ 8 * j * K := by
    have h3 := Nat.pow_log_le_self 2 hn0
    calc 2 ^ (m + 1) = 4 * 2 ^ Nat.log 2 n := by
          rw [hm, pow_succ, pow_succ]
          ring
      _ ≤ 4 * n := Nat.mul_le_mul_left 4 h3
      _ = 8 * j * K := by
          rw [hn]
          ring
  have hM4 : M ≤ ((8 * j * K : ℕ) : ℝ) ^ n := by
    calc M = ((2 ^ (m + 1) : ℕ) : ℝ) ^ n := by
          rw [hM, Nat.cast_pow, ← pow_mul, mul_comm, Nat.cast_ofNat]
      _ ≤ ((8 * j * K : ℕ) : ℝ) ^ n :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.2 h2) _
  have hX : ((8 * K : ℕ) : ℝ) * (j : ℝ) = ((8 * j * K : ℕ) : ℝ) := by
    push_cast
    ring
  rw [hX, Real.rpow_natCast, mul_pow, mul_comm, ← pow_mul]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg t)
  have h8 : (1 : ℝ) ≤ ((8 * j * K : ℕ) : ℝ) := by
    have : 1 ≤ 8 * j * K := Nat.one_le_iff_ne_zero.2
      (Nat.mul_ne_zero (Nat.mul_ne_zero (by omega) (by omega)) (by omega))
    exact_mod_cast this
  calc 1 + M / 2 ≤ M := by linarith
    _ ≤ ((8 * j * K : ℕ) : ℝ) ^ n := hM4
    _ ≤ ((8 * j * K : ℕ) : ℝ) ^ (8 * j * K * 2) :=
        pow_le_pow_right₀ h8 (by rw [hn]; nlinarith)

/-! ### Hermite polynomials and the derivative -/

/-- `He_{n+1}' = (n + 1) He_n`. -/
private lemma polyTail_derivative_hermite (n : ℕ) :
    Polynomial.derivative (Polynomial.hermite (n + 1)) =
      ((n + 1 : ℕ) : Polynomial ℤ) * Polynomial.hermite n := by
  induction n with
  | zero => simp [Polynomial.hermite_zero]
  | succ n ih =>
    rw [Polynomial.hermite_succ (n + 1), Polynomial.derivative_sub, Polynomial.derivative_mul,
      Polynomial.derivative_X, one_mul, ih, Polynomial.derivative_mul,
      Polynomial.derivative_natCast, zero_mul, zero_add]
    push_cast
    linear_combination (-(n + 1 : Polynomial ℤ)) * Polynomial.hermite_succ n

/-- The three-term recurrence of the Hermite polynomials. -/
private lemma polyTail_X_mul_hermite (n : ℕ) :
    Polynomial.X * Polynomial.hermite n =
      Polynomial.hermite (n + 1) + (n : Polynomial ℤ) * Polynomial.hermite (n - 1) := by
  cases n with
  | zero => simp [Polynomial.hermite_zero]
  | succ n =>
    rw [Polynomial.hermite_succ (n + 1), polyTail_derivative_hermite, Nat.add_sub_cancel]
    ring

/-- Polynomials are integrable for the standard Gaussian law on the line. -/
private lemma polyTail_integrable_gauss (q : Polynomial ℝ) :
    Integrable (fun x => q.eval x) (ProbabilityTheory.gaussianReal 0 1) := by
  have hpow : ∀ n : ℕ, Integrable (fun x : ℝ => x ^ n) (ProbabilityTheory.gaussianReal 0 1) := by
    intro n
    have h := (ProbabilityTheory.memLp_id_gaussianReal' (μ := 0) (v := 1) (n : ENNReal)
      (ENNReal.natCast_ne_top n)).integrable_norm_pow'
    refine (integrable_norm_iff (by fun_prop)).1 ?_
    simpa only [id_eq, norm_pow] using h
  induction q using Polynomial.induction_on' with
  | add p q hp hq => simpa only [Polynomial.eval_add] using hp.fun_add hq
  | monomial n a => simpa only [Polynomial.eval_monomial] using (hpow n).const_mul a

/-- Gaussian integration by parts for polynomials. -/
private lemma polyTail_stein (q : Polynomial ℝ) :
    ∫ x, x * q.eval x ∂ProbabilityTheory.gaussianReal 0 1 =
      ∫ x, q.derivative.eval x ∂ProbabilityTheory.gaussianReal 0 1 := by
  set φ : ℝ → ℝ := ProbabilityTheory.gaussianPDFReal 0 1 with hφ
  have hd : ∀ x, HasDerivAt φ (-x * φ x) x := by
    intro x
    have e : φ = fun y : ℝ => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(y ^ 2) / 2) := by
      funext y
      simp [hφ, ProbabilityTheory.gaussianPDFReal]
    have h1 : HasDerivAt (fun y : ℝ => -(y ^ 2) / 2) (-x) x := by
      refine ((hasDerivAt_pow 2 x).fun_neg.div_const 2).congr_deriv ?_
      push_cast
      ring
    rw [e]
    exact (h1.exp.const_mul _).congr_deriv (by ring)
  have hint : ∀ r : Polynomial ℝ, Integrable (fun x => r.eval x * φ x) := by
    intro r
    have h := polyTail_integrable_gauss r
    rw [ProbabilityTheory.gaussianReal_of_var_ne_zero 0 one_ne_zero,
      integrable_withDensity_iff (ProbabilityTheory.measurable_gaussianPDF 0 1)
        (ae_of_all _ fun _ => ProbabilityTheory.gaussianPDF_lt_top)] at h
    simpa only [ProbabilityTheory.toReal_gaussianPDF] using h
  have hpd : ∀ x, HasDerivAt (fun y => q.eval y * φ y)
      (q.derivative.eval x * φ x - (Polynomial.X * q).eval x * φ x) x := by
    intro x
    refine ((q.hasDerivAt x).mul (hd x)).congr_deriv ?_
    rw [Polynomial.eval_mul, Polynomial.eval_X]
    ring
  have h0 := integral_eq_zero_of_hasDerivAt_of_integrable hpd
    ((hint q.derivative).sub (hint (Polynomial.X * q))) (hint q)
  rw [integral_sub (hint _) (hint _), sub_eq_zero] at h0
  rw [ProbabilityTheory.integral_gaussianReal_eq_integral_smul one_ne_zero,
    ProbabilityTheory.integral_gaussianReal_eq_integral_smul one_ne_zero]
  simp only [smul_eq_mul, ← hφ]
  have e1 : (fun x => φ x * (x * q.eval x)) = fun x => (Polynomial.X * q).eval x * φ x := by
    funext x
    rw [Polynomial.eval_mul, Polynomial.eval_X]
    ring
  have e2 : (fun x => φ x * q.derivative.eval x) = fun x => q.derivative.eval x * φ x := by
    funext x
    ring
  rw [e1, e2]
  exact h0.symm

/-- Lowering one Hermite factor under the Gaussian integral. -/
private lemma polyTail_hermite_step (n : ℕ) (g : Polynomial ℤ) :
    ∫ x, Polynomial.aeval x (Polynomial.hermite (n + 1)) * Polynomial.aeval x g
        ∂ProbabilityTheory.gaussianReal 0 1 =
      ∫ x, Polynomial.aeval x (Polynomial.hermite n) * Polynomial.aeval x g.derivative
        ∂ProbabilityTheory.gaussianReal 0 1 := by
  have e : ∀ (p : Polynomial ℤ) (x : ℝ),
      Polynomial.aeval x p = (p.map (algebraMap ℤ ℝ)).eval x :=
    fun p x => (Polynomial.eval_map_algebraMap p x).symm
  simp only [e]
  set h := (Polynomial.hermite n).map (algebraMap ℤ ℝ) with hh
  set G := g.map (algebraMap ℤ ℝ) with hG
  have h1 : (Polynomial.hermite (n + 1)).map (algebraMap ℤ ℝ) =
      Polynomial.X * h - h.derivative := by
    rw [Polynomial.hermite_succ, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_X,
      ← Polynomial.derivative_map]
  have h2 : g.derivative.map (algebraMap ℤ ℝ) = G.derivative :=
    (Polynomial.derivative_map _ _).symm
  rw [h1, h2]
  have h3 := polyTail_stein (h * G)
  rw [Polynomial.derivative_mul] at h3
  have i1 : Integrable (fun x => x * (h * G).eval x) (ProbabilityTheory.gaussianReal 0 1) := by
    refine (polyTail_integrable_gauss (Polynomial.X * (h * G))).congr (ae_of_all _ fun x => ?_)
    simp only [Polynomial.eval_mul, Polynomial.eval_X]
  have i2 : Integrable (fun x => (h.derivative * G).eval x)
      (ProbabilityTheory.gaussianReal 0 1) := polyTail_integrable_gauss _
  have i3 : Integrable (fun x => (h * G.derivative).eval x)
      (ProbabilityTheory.gaussianReal 0 1) := polyTail_integrable_gauss _
  have h4 : (fun x => (Polynomial.X * h - h.derivative).eval x * G.eval x) =
      fun x => x * (h * G).eval x - (h.derivative * G).eval x := by
    funext x
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X]
    ring
  rw [h4, integral_sub i1 i2, h3]
  simp only [Polynomial.eval_add]
  rw [integral_add i2 i3, add_sub_cancel_left]
  simp only [Polynomial.eval_mul]

/-- The Hermite polynomials are orthogonal with squared norm `n!`. -/
private lemma polyTail_hermite_orth (n m : ℕ) :
    ∫ x, Polynomial.aeval x (Polynomial.hermite n) * Polynomial.aeval x (Polynomial.hermite m)
        ∂ProbabilityTheory.gaussianReal 0 1 = if n = m then (n.factorial : ℝ) else 0 := by
  induction n generalizing m with
  | zero =>
    cases m with
    | zero => simp [Polynomial.hermite_zero]
    | succ m =>
      simp_rw [mul_comm (Polynomial.aeval _ (Polynomial.hermite 0))]
      rw [polyTail_hermite_step]
      simp [Polynomial.hermite_zero]
  | succ n ih =>
    rw [polyTail_hermite_step]
    cases m with
    | zero => simp [Polynomial.hermite_zero]
    | succ m =>
      rw [polyTail_derivative_hermite]
      simp only [map_mul, map_natCast]
      simp_rw [mul_left_comm (Polynomial.aeval _ (Polynomial.hermite n))]
      rw [integral_const_mul, ih]
      simp only [Nat.add_right_cancel_iff]
      split_ifs with h
      · subst h
        rw [Nat.factorial_succ]
        push_cast
        ring
      · simp

open Classical in
/-- Orthogonality of the products of Hermite polynomials for the standard Gaussian vector. -/
private lemma polyTail_herm_orth {ι : Type*} [Fintype ι] (α β : ι → ℕ) :
    Integrable (fun x : ι → ℝ => (∏ i, Polynomial.aeval (x i) (Polynomial.hermite (α i))) *
        ∏ i, Polynomial.aeval (x i) (Polynomial.hermite (β i))) (stdGauss ι) ∧
      ∫ x, (∏ i, Polynomial.aeval (x i) (Polynomial.hermite (α i))) *
          ∏ i, Polynomial.aeval (x i) (Polynomial.hermite (β i)) ∂stdGauss ι =
        if α = β then ∏ i, ((α i).factorial : ℝ) else 0 := by
  have e : (fun x : ι → ℝ => (∏ i, Polynomial.aeval (x i) (Polynomial.hermite (α i))) *
        ∏ i, Polynomial.aeval (x i) (Polynomial.hermite (β i))) =
      fun x => ∏ i, (Polynomial.aeval (x i) (Polynomial.hermite (α i)) *
        Polynomial.aeval (x i) (Polynomial.hermite (β i))) :=
    funext fun x => Finset.prod_mul_distrib.symm
  rw [e]
  unfold stdGauss
  constructor
  · refine Integrable.fintype_prod (f := fun i (y : ℝ) =>
      Polynomial.aeval y (Polynomial.hermite (α i)) *
        Polynomial.aeval y (Polynomial.hermite (β i))) fun i => ?_
    refine (polyTail_integrable_gauss ((Polynomial.hermite (α i)).map (algebraMap ℤ ℝ) *
      (Polynomial.hermite (β i)).map (algebraMap ℤ ℝ))).congr (ae_of_all _ fun x => ?_)
    simp only [Polynomial.eval_mul, Polynomial.eval_map_algebraMap]
  · rw [integral_fintype_prod_eq_prod (fun i (y : ℝ) =>
      Polynomial.aeval y (Polynomial.hermite (α i)) *
        Polynomial.aeval y (Polynomial.hermite (β i)))]
    simp only [polyTail_hermite_orth]
    split_ifs with h
    · subst h
      simp
    · obtain ⟨i, hi⟩ := Function.ne_iff.1 h
      exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

/-- The second moment of a finite combination of orthogonal real functions. -/
private lemma polyTail_norm_sum {β X : Type*} [DecidableEq β] [MeasurableSpace X]
    {μ : Measure X} (T : Finset β) (c : β → ℂ) (g : β → X → ℝ) (w : β → ℝ)
    (hi : ∀ a ∈ T, ∀ b ∈ T, Integrable (fun x => g a x * g b x) μ)
    (ho : ∀ a ∈ T, ∀ b ∈ T, ∫ x, g a x * g b x ∂μ = if a = b then w a else 0) :
    Integrable (fun x => ‖∑ a ∈ T, c a * (g a x : ℂ)‖ ^ 2) μ ∧
      ∫ x, ‖∑ a ∈ T, c a * (g a x : ℂ)‖ ^ 2 ∂μ = ∑ a ∈ T, ‖c a‖ ^ 2 * w a := by
  have e : (fun x => ‖∑ a ∈ T, c a * (g a x : ℂ)‖ ^ 2) = fun x => ∑ a ∈ T, ∑ b ∈ T,
      ((c a).re * (c b).re + (c a).im * (c b).im) * (g a x * g b x) := by
    funext x
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.re_sum, Complex.im_sum, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero, zero_add]
    rw [Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun b _ => by ring
  have h1 : ∀ a ∈ T, Integrable (fun x => ∑ b ∈ T,
      ((c a).re * (c b).re + (c a).im * (c b).im) * (g a x * g b x)) μ :=
    fun a ha => integrable_finsetSum _ fun b hb => (hi a ha b hb).const_mul _
  rw [e]
  refine ⟨integrable_finsetSum _ h1, ?_⟩
  rw [integral_finsetSum _ h1]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [integral_finsetSum _ fun b hb => (hi a ha b hb).const_mul _]
  have h2 : ∀ b ∈ T, ∫ x, ((c a).re * (c b).re + (c a).im * (c b).im) * (g a x * g b x) ∂μ =
      if a = b then ‖c a‖ ^ 2 * w a else 0 := by
    intro b hb
    rw [integral_const_mul, ho a ha b hb]
    split_ifs with h
    · subst h
      rw [Complex.sq_norm, Complex.normSq_apply]
    · rw [mul_zero]
  rw [Finset.sum_congr rfl h2, Finset.sum_ite_eq, ite_eq_left ha]

/-- The value at a real point of a product of Hermite polynomials. -/
private lemma polyTail_eval_herm {ι : Type*} [Fintype ι] (α : ι → ℕ) (x : ι → ℝ) :
    MvPolynomial.eval (cvec x) (∏ k, Polynomial.aeval (MvPolynomial.X k : MvPolynomial ι ℂ)
        (Polynomial.hermite (α k))) =
      ((∏ k, Polynomial.aeval (x k) (Polynomial.hermite (α k)) : ℝ) : ℂ) := by
  rw [map_prod, Complex.ofReal_prod]
  refine Finset.prod_congr rfl fun k _ => ?_
  have h1 := Polynomial.aeval_algHom_apply
    ((MvPolynomial.aeval (cvec x) : MvPolynomial ι ℂ →ₐ[ℂ] ℂ).restrictScalars ℤ)
    (MvPolynomial.X k) (Polynomial.hermite (α k))
  have h2 := Polynomial.aeval_algHom_apply (Complex.ofRealAm.restrictScalars ℤ) (x k)
    (Polynomial.hermite (α k))
  simp only [AlgHom.restrictScalars_apply, MvPolynomial.aeval_X, MvPolynomial.aeval_eq_eval,
    Complex.ofRealAm_coe] at h1 h2
  exact h1.symm.trans h2

/-- Splitting one factor off a product of Hermite polynomials. -/
private lemma polyTail_herm_split {ι : Type*} [Fintype ι] [DecidableEq ι] (α : ι → ℕ) (i : ι)
    (v : ℕ) :
    ∏ k, Polynomial.aeval (MvPolynomial.X k : MvPolynomial ι ℂ)
        (Polynomial.hermite (Function.update α i v k)) =
      Polynomial.aeval (MvPolynomial.X i : MvPolynomial ι ℂ) (Polynomial.hermite v) *
        ∏ k ∈ Finset.univ.erase i,
          Polynomial.aeval (MvPolynomial.X k : MvPolynomial ι ℂ) (Polynomial.hermite (α k)) := by
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), Function.update_self]
  congr 1
  exact Finset.prod_congr rfl fun k hk => by
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]

/-- Multiplication by a variable on a product of Hermite polynomials. -/
private lemma polyTail_mul_herm {ι : Type*} [Fintype ι] [DecidableEq ι] (α : ι → ℕ) (i : ι) :
    (MvPolynomial.X i : MvPolynomial ι ℂ) *
        ∏ k, Polynomial.aeval (MvPolynomial.X k : MvPolynomial ι ℂ) (Polynomial.hermite (α k)) =
      (∏ k, Polynomial.aeval (MvPolynomial.X k : MvPolynomial ι ℂ)
          (Polynomial.hermite (Function.update α i (α i + 1) k))) +
        (α i : MvPolynomial ι ℂ) * ∏ k, Polynomial.aeval (MvPolynomial.X k : MvPolynomial ι ℂ)
          (Polynomial.hermite (Function.update α i (α i - 1) k)) := by
  have h0 := polyTail_herm_split α i (α i)
  rw [Function.update_eq_self] at h0
  rw [h0, polyTail_herm_split, polyTail_herm_split]
  have h1 := congrArg (Polynomial.aeval (MvPolynomial.X i : MvPolynomial ι ℂ))
    (polyTail_X_mul_hermite (α i))
  simp only [map_mul, map_add, Polynomial.aeval_X, map_natCast] at h1
  linear_combination (∏ k ∈ Finset.univ.erase i,
    Polynomial.aeval (MvPolynomial.X k : MvPolynomial ι ℂ) (Polynomial.hermite (α k))) * h1

/-- The derivative of a product of Hermite polynomials. -/
private lemma polyTail_pderiv_herm {ι : Type*} [Fintype ι] [DecidableEq ι] (α : ι → ℕ) (i : ι) :
    MvPolynomial.pderiv i (∏ k, Polynomial.aeval (MvPolynomial.X k : MvPolynomial ι ℂ)
        (Polynomial.hermite (α k))) =
      (α i : MvPolynomial ι ℂ) * ∏ k, Polynomial.aeval (MvPolynomial.X k : MvPolynomial ι ℂ)
        (Polynomial.hermite (Function.update α i (α i - 1) k)) := by
  have hd : ∀ (k : ι) (q : Polynomial ℤ),
      MvPolynomial.pderiv i (Polynomial.aeval (MvPolynomial.X k : MvPolynomial ι ℂ) q) =
        Polynomial.aeval (MvPolynomial.X k : MvPolynomial ι ℂ) q.derivative *
          MvPolynomial.pderiv i (MvPolynomial.X k : MvPolynomial ι ℂ) := by
    intro k q
    exact ((MvPolynomial.pderiv i : Derivation ℂ (MvPolynomial ι ℂ)
      (MvPolynomial ι ℂ)).restrictScalars ℤ).map_aeval q (MvPolynomial.X k)
  have hrest : MvPolynomial.pderiv i (∏ k ∈ Finset.univ.erase i,
      Polynomial.aeval (MvPolynomial.X k : MvPolynomial ι ℂ) (Polynomial.hermite (α k))) = 0 := by
    refine Finset.prod_induction _ (fun q => MvPolynomial.pderiv i q = 0)
      (fun a b ha hb => by rw [MvPolynomial.pderiv_mul, ha, hb, zero_mul, mul_zero, add_zero])
      MvPolynomial.pderiv_one (fun k hk => ?_)
    rw [hd, MvPolynomial.pderiv_X_of_ne (Finset.ne_of_mem_erase hk), mul_zero]
  have h0 := polyTail_herm_split α i (α i)
  rw [Function.update_eq_self] at h0
  rw [h0, polyTail_herm_split, MvPolynomial.pderiv_mul, hrest, mul_zero, add_zero, hd,
    MvPolynomial.pderiv_X_self, mul_one, ← mul_assoc]
  congr 1
  cases α i with
  | zero => simp [Polynomial.hermite_zero]
  | succ n =>
    rw [polyTail_derivative_hermite, map_mul, map_natCast, Nat.add_sub_cancel]

/-- A polynomial of degree at most `j` is a combination of products of Hermite polynomials of
total degree at most `j`. -/
private lemma polyTail_mem_span {ι : Type*} [Fintype ι] {j : ℕ}
    (p : MvPolynomial ι ℂ) (hp : p.totalDegree ≤ j) :
    p ∈ Submodule.span ℂ ((fun α : ι → ℕ => ∏ k,
      Polynomial.aeval (MvPolynomial.X k : MvPolynomial ι ℂ) (Polynomial.hermite (α k))) ''
        {α | ∑ k, α k ≤ j}) := by
  classical
  set H : (ι → ℕ) → MvPolynomial ι ℂ := fun α => ∏ k,
    Polynomial.aeval (MvPolynomial.X k : MvPolynomial ι ℂ) (Polynomial.hermite (α k)) with hH
  set V : ℕ → Submodule ℂ (MvPolynomial ι ℂ) :=
    fun d => Submodule.span ℂ (H '' {α | ∑ k, α k ≤ d}) with hV
  change p ∈ V j
  have hmono : Monotone V := fun a b h =>
    Submodule.span_mono (Set.image_mono fun α (hα : ∑ k, α k ≤ a) => le_trans hα h)
  have hmem : ∀ d α, ∑ k, α k ≤ d → H α ∈ V d := fun d α h => Submodule.subset_span ⟨α, h, rfl⟩
  have hsum : ∀ (α : ι → ℕ) (i : ι) (v : ℕ),
      (∑ k, Function.update α i v k) + α i = (∑ k, α k) + v := by
    intro α i v
    rw [Finset.sum_update_of_mem (Finset.mem_univ i),
      ← Finset.sum_erase_add Finset.univ α (Finset.mem_univ i), Finset.sdiff_singleton_eq_erase]
    ring
  have hmul : ∀ d i, ∀ q ∈ V d, MvPolynomial.X i * q ∈ V (d + 1) := by
    intro d i q hq
    induction hq using Submodule.span_induction with
    | mem q hq =>
      obtain ⟨α, hα, rfl⟩ := hq
      have hα' : ∑ k, α k ≤ d := hα
      have e : MvPolynomial.X i * H α = H (Function.update α i (α i + 1)) +
          (α i : MvPolynomial ι ℂ) * H (Function.update α i (α i - 1)) := polyTail_mul_herm α i
      rw [e]
      refine add_mem (hmem _ _ ?_) ?_
      · have := hsum α i (α i + 1)
        omega
      · rw [← nsmul_eq_mul]
        refine nsmul_mem (hmem _ _ ?_) _
        have := hsum α i (α i - 1)
        omega
    | zero =>
      rw [mul_zero]
      exact zero_mem _
    | add a b _ _ ha hb =>
      rw [mul_add]
      exact add_mem ha hb
    | smul c a _ ha =>
      rw [mul_smul_comm]
      exact Submodule.smul_mem _ _ ha
  have hmon : ∀ d (s : ι →₀ ℕ), ∑ k, s k = d → MvPolynomial.monomial s (1 : ℂ) ∈ V d := by
    intro d
    induction d with
    | zero =>
      intro s hs
      have hs0 : s = 0 :=
        Finsupp.ext fun k => Finset.sum_eq_zero_iff.1 hs k (Finset.mem_univ k)
      have h1 : H 0 = 1 := Finset.prod_eq_one fun k _ => by simp [Polynomial.hermite_zero]
      rw [hs0, MvPolynomial.monomial_zero', MvPolynomial.C_1, ← h1]
      exact hmem _ _ (by simp)
    | succ d ih =>
      intro s hs
      obtain ⟨i, hi⟩ : ∃ i, s i ≠ 0 := by
        by_contra h
        push Not at h
        simp [h] at hs
      set s' := s - Finsupp.single i 1 with hs'
      have h1 : s = s' + Finsupp.single i 1 := (tsub_add_cancel_of_le
        (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hi))).symm
      have h2 : ∑ k, s' k = d := by
        rw [h1] at hs
        simp only [Finsupp.add_apply, Finset.sum_add_distrib, Finsupp.single_apply,
          Finset.sum_ite_eq, Finset.mem_univ, ite_true] at hs
        omega
      rw [h1, MvPolynomial.monomial_add_single, pow_one, mul_comm]
      exact hmul d i _ (ih s' h2)
  rw [p.as_sum]
  refine sum_mem fun s hs => ?_
  have e : MvPolynomial.monomial s (p.coeff s) =
      p.coeff s • MvPolynomial.monomial s (1 : ℂ) := by
    rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  rw [e]
  refine Submodule.smul_mem _ _ (hmono (le_trans ?_ hp) (hmon _ s rfl))
  refine le_trans (le_of_eq ?_) (MvPolynomial.le_totalDegree hs)
  exact (Finsupp.sum_fintype s (fun _ n => n) fun _ => rfl).symm

/-- The derivative bound for one polynomial, with its integrability. -/
private lemma polyTail_deriv_scalar {ι : Type*} [Fintype ι] {j : ℕ}
    (q : MvPolynomial ι ℂ) (hq : q.totalDegree ≤ j) :
    Integrable (fun x : ι → ℝ => ‖MvPolynomial.eval (cvec x) q‖ ^ 2) (stdGauss ι) ∧
      (∀ i, Integrable (fun x : ι → ℝ =>
        ‖MvPolynomial.eval (cvec x) (MvPolynomial.pderiv i q)‖ ^ 2) (stdGauss ι)) ∧
      ∑ i, ∫ x, ‖MvPolynomial.eval (cvec x) (MvPolynomial.pderiv i q)‖ ^ 2 ∂stdGauss ι ≤
        j * ∫ x, ‖MvPolynomial.eval (cvec x) q‖ ^ 2 ∂stdGauss ι := by
  classical
  set H : (ι → ℕ) → MvPolynomial ι ℂ := fun α => ∏ k,
    Polynomial.aeval (MvPolynomial.X k : MvPolynomial ι ℂ) (Polynomial.hermite (α k)) with hH
  set h : (ι → ℕ) → (ι → ℝ) → ℝ := fun α x =>
    ∏ k, Polynomial.aeval (x k) (Polynomial.hermite (α k)) with hh
  set w : (ι → ℕ) → ℝ := fun α => ∏ k, ((α k).factorial : ℝ) with hw
  have hev : ∀ (α : ι → ℕ) (x : ι → ℝ), MvPolynomial.eval (cvec x) (H α) = (h α x : ℂ) :=
    polyTail_eval_herm
  have hint : ∀ α β, Integrable (fun x => h α x * h β x) (stdGauss ι) :=
    fun α β => (polyTail_herm_orth α β).1
  have horth : ∀ α β, ∫ x, h α x * h β x ∂stdGauss ι = if α = β then w α else 0 :=
    fun α β => (polyTail_herm_orth α β).2
  obtain ⟨c, hc, hcq⟩ :=
    (Finsupp.mem_span_image_iff_linearCombination ℂ).1 (polyTail_mem_span q hq)
  set T := c.support with hT
  have hdeg : ∀ α ∈ T, ∑ k, α k ≤ j := fun α hα => (Finsupp.mem_supported ℂ c).1 hc hα
  have hqsum : q = ∑ α ∈ T, c α • H α := by
    rw [← hcq, Finsupp.linearCombination_apply]
    rfl
  have e0 : (fun x : ι → ℝ => ‖MvPolynomial.eval (cvec x) q‖ ^ 2) =
      fun x => ‖∑ α ∈ T, c α * (h α x : ℂ)‖ ^ 2 := by
    funext x
    rw [hqsum, map_sum]
    exact congrArg (fun z : ℂ => ‖z‖ ^ 2)
      (Finset.sum_congr rfl fun α _ => by rw [MvPolynomial.smul_eval, hev])
  have r0 := polyTail_norm_sum (μ := stdGauss ι) T c h w (fun a _ b _ => hint a b)
    (fun a _ b _ => horth a b)
  have hfac : ∀ (α : ι → ℕ) (i : ι), α i ≠ 0 →
      w α = α i * w (Function.update α i (α i - 1)) := by
    intro α i hα
    have h1 : w α = ((α i).factorial : ℝ) *
        ∏ k ∈ Finset.univ.erase i, ((α k).factorial : ℝ) :=
      (Finset.mul_prod_erase Finset.univ (fun k => ((α k).factorial : ℝ))
        (Finset.mem_univ i)).symm
    have h2 : w (Function.update α i (α i - 1)) = ((α i - 1).factorial : ℝ) *
        ∏ k ∈ Finset.univ.erase i, ((α k).factorial : ℝ) := by
      refine (Finset.mul_prod_erase Finset.univ
        (fun k => ((Function.update α i (α i - 1) k).factorial : ℝ))
        (Finset.mem_univ i)).symm.trans ?_
      rw [Function.update_self]
      congr 1
      exact Finset.prod_congr rfl fun k hk => by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
    rw [h1, h2, ← mul_assoc, ← Nat.cast_mul, Nat.mul_factorial_pred hα]
  have r1 : ∀ i, Integrable (fun x : ι → ℝ =>
        ‖MvPolynomial.eval (cvec x) (MvPolynomial.pderiv i q)‖ ^ 2) (stdGauss ι) ∧
      ∫ x, ‖MvPolynomial.eval (cvec x) (MvPolynomial.pderiv i q)‖ ^ 2 ∂stdGauss ι =
        ∑ α ∈ T, ‖c α‖ ^ 2 * (α i : ℝ) * w α := by
    intro i
    set T' := T.filter (fun α => α i ≠ 0) with hT'
    have hinj : ∀ a ∈ T', ∀ b ∈ T',
        Function.update a i (a i - 1) = Function.update b i (b i - 1) → a = b := by
      intro a ha b hb hab
      funext k
      have h1 := congrFun hab k
      rcases eq_or_ne k i with rfl | hk
      · rw [Function.update_self, Function.update_self] at h1
        have h2 := (Finset.mem_filter.1 ha).2
        have h3 := (Finset.mem_filter.1 hb).2
        omega
      · rwa [Function.update_of_ne hk, Function.update_of_ne hk] at h1
    have e1 : (fun x : ι → ℝ =>
          ‖MvPolynomial.eval (cvec x) (MvPolynomial.pderiv i q)‖ ^ 2) =
        fun x => ‖∑ α ∈ T', c α * (α i : ℂ) *
          (h (Function.update α i (α i - 1)) x : ℂ)‖ ^ 2 := by
      funext x
      have h1 : MvPolynomial.eval (cvec x) (MvPolynomial.pderiv i q) =
          ∑ α ∈ T, c α * (α i : ℂ) * (h (Function.update α i (α i - 1)) x : ℂ) := by
        rw [hqsum, map_sum, map_sum]
        refine Finset.sum_congr rfl fun α _ => ?_
        have h2 : MvPolynomial.pderiv i (H α) =
            (α i : MvPolynomial ι ℂ) * H (Function.update α i (α i - 1)) :=
          polyTail_pderiv_herm α i
        rw [Derivation.map_smul, MvPolynomial.smul_eval, h2, map_mul, map_natCast, hev, mul_assoc]
      have h3 : ∑ α ∈ T', c α * (α i : ℂ) * (h (Function.update α i (α i - 1)) x : ℂ) =
          ∑ α ∈ T, c α * (α i : ℂ) * (h (Function.update α i (α i - 1)) x : ℂ) := by
        refine Finset.sum_filter_of_ne fun α _ hne h0 => hne ?_
        rw [h0, Nat.cast_zero, mul_zero, zero_mul]
      rw [h1, h3]
    have r := polyTail_norm_sum (μ := stdGauss ι) T' (fun α => c α * (α i : ℂ))
      (fun α => h (Function.update α i (α i - 1)))
      (fun α => w (Function.update α i (α i - 1))) (fun a _ b _ => hint _ _)
      (fun a ha b hb => by
        rw [horth]
        by_cases hab : a = b
        · subst hab
          rw [ite_eq_left rfl, ite_eq_left rfl]
        · rw [ite_eq_right hab, ite_eq_right fun h' => hab (hinj a ha b hb h')])
    rw [e1]
    refine ⟨r.1, r.2.trans ?_⟩
    have h4 : ∑ α ∈ T', ‖c α * (α i : ℂ)‖ ^ 2 * w (Function.update α i (α i - 1)) =
        ∑ α ∈ T', ‖c α‖ ^ 2 * (α i : ℝ) * w α := by
      refine Finset.sum_congr rfl fun α hα => ?_
      rw [norm_mul, Complex.norm_natCast, hfac α i (Finset.mem_filter.1 hα).2]
      ring
    rw [h4]
    refine Finset.sum_filter_of_ne fun α _ hne h0 => hne ?_
    rw [h0, Nat.cast_zero, mul_zero, zero_mul]
  refine ⟨e0 ▸ r0.1, fun i => (r1 i).1, ?_⟩
  have h5 : ∫ x, ‖MvPolynomial.eval (cvec x) q‖ ^ 2 ∂stdGauss ι = ∑ α ∈ T, ‖c α‖ ^ 2 * w α := by
    rw [e0]
    exact r0.2
  rw [Finset.sum_congr rfl fun i _ => (r1 i).2, h5, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun α hα => ?_
  have h6 : ∑ i, ‖c α‖ ^ 2 * (α i : ℝ) * w α = (∑ i, (α i : ℝ)) * (‖c α‖ ^ 2 * w α) := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  have h7 : ∑ i, (α i : ℝ) ≤ j := by exact_mod_cast hdeg α hα
  have h8 : 0 ≤ w α := Finset.prod_nonneg fun k _ => Nat.cast_nonneg _
  rw [h6]
  exact mul_le_mul_of_nonneg_right h7 (mul_nonneg (sq_nonneg _) h8)

/-- One derivative of a polynomial of degree `j` costs `√j` in second norm; iterated, this is the
bound of the derivative tensors in the proof of (29.6) [eq:P31]. -/
theorem poly_deriv_moment (ι κ : Type) [Fintype ι] [Fintype κ] (j : ℕ)
    (p : κ → MvPolynomial ι ℂ) (hp : ∀ k, (p k).totalDegree ≤ j) :
    ∫⁻ W, ENNReal.ofReal (∑ i, ∑ k, ‖MvPolynomial.eval (cvec W) (MvPolynomial.pderiv i (p k))‖ ^ 2)
        ∂stdGauss ι ≤
      j * ∫⁻ W, ENNReal.ofReal (∑ k, ‖MvPolynomial.eval (cvec W) (p k)‖ ^ 2) ∂stdGauss ι := by
  classical
  have hk := fun k => polyTail_deriv_scalar (p k) (hp k)
  have i1 : ∀ i, Integrable (fun x : ι → ℝ =>
      ∑ k, ‖MvPolynomial.eval (cvec x) (MvPolynomial.pderiv i (p k))‖ ^ 2) (stdGauss ι) :=
    fun i => integrable_finsetSum _ fun k _ => (hk k).2.1 i
  have i2 : Integrable (fun x : ι → ℝ =>
      ∑ k, ‖MvPolynomial.eval (cvec x) (p k)‖ ^ 2) (stdGauss ι) :=
    integrable_finsetSum _ fun k _ => (hk k).1
  have i3 : Integrable (fun x : ι → ℝ =>
      ∑ i, ∑ k, ‖MvPolynomial.eval (cvec x) (MvPolynomial.pderiv i (p k))‖ ^ 2) (stdGauss ι) :=
    integrable_finsetSum _ fun i _ => i1 i
  rw [← ofReal_integral_eq_lintegral_ofReal i3 (ae_of_all _ fun _ => by positivity),
    ← ofReal_integral_eq_lintegral_ofReal i2 (ae_of_all _ fun _ => by positivity),
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [integral_finsetSum _ fun i _ => i1 i, integral_finsetSum _ fun k _ => (hk k).1,
    Finset.mul_sum]
  have h1 : ∀ i, ∫ x, ∑ k, ‖MvPolynomial.eval (cvec x) (MvPolynomial.pderiv i (p k))‖ ^ 2
        ∂stdGauss ι =
      ∑ k, ∫ x, ‖MvPolynomial.eval (cvec x) (MvPolynomial.pderiv i (p k))‖ ^ 2 ∂stdGauss ι :=
    fun i => integral_finsetSum _ fun k _ => (hk k).2.1 i
  rw [Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_comm]
  exact Finset.sum_le_sum fun k _ => (hk k).2.2

end AndersonEdge.Chart
