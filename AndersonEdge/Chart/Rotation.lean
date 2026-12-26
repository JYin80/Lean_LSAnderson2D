module

public import AndersonEdge.Chart.PolyTail
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Complex.AbsMax
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.Complex.Schwarz
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Probability.Moments.Variance
public import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Regular fields under Gaussian rotations, §29.2

Relative stability of a family of vector polynomials under actual Gaussian rotations and small
complex displacements, (29.6) [eq:P31], and the bound of the Gaussian divergence of a rational
field. All constants are independent of the number of variables.
-/

@[expose] public section

open MeasureTheory Anderson2D.Grid

noncomputable section

namespace AndersonEdge.Chart

/-! ### Scalar projections, homogenization, coefficients -/

private lemma rot_vlen_nonneg {κ 𝕜 : Type*} [Fintype κ] [RCLike 𝕜] (v : κ → 𝕜) : 0 ≤ vlen v :=
  Real.sqrt_nonneg _

private lemma rot_vlen_sq {κ 𝕜 : Type*} [Fintype κ] [RCLike 𝕜] (v : κ → 𝕜) :
    vlen v ^ 2 = ∑ k, ‖v k‖ ^ 2 := Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- A linear form of norm at most one that attains the norm at a given vector. -/
private lemma rot_dual {κ : Type*} [Fintype κ] (v : κ → ℂ) : ∃ c : κ → ℂ,
    ∑ k, c k * v k = (vlen v : ℂ) ∧ ∀ w : κ → ℂ, ‖∑ k, c k * w k‖ ≤ vlen w := by
  rcases eq_or_ne (vlen v) 0 with h0 | h0
  · exact ⟨0, by simp [h0], fun w => by simpa using rot_vlen_nonneg w⟩
  have ha0 := rot_vlen_nonneg v
  have ha2 := rot_vlen_sq v
  set a := vlen v
  have hac : (a : ℂ) ≠ 0 := by exact_mod_cast h0
  refine ⟨fun k => starRingEnd ℂ (v k) / (a : ℂ), ?_, fun w => ?_⟩
  · have h1 : ∀ k, starRingEnd ℂ (v k) / (a : ℂ) * v k = ((‖v k‖ ^ 2 : ℝ) : ℂ) / a := by
      intro k
      rw [div_mul_eq_mul_div, Complex.conj_mul', Complex.ofReal_pow]
    simp_rw [h1]
    rw [← Finset.sum_div, ← Complex.ofReal_sum, ← ha2, Complex.ofReal_pow, sq, mul_div_assoc,
      div_self hac, mul_one]
  · have hb : ∀ k, ‖starRingEnd ℂ (v k) / (a : ℂ) * w k‖ = ‖v k‖ / a * ‖w k‖ := by
      intro k
      rw [norm_mul, norm_div, RCLike.norm_conj, Complex.norm_real, Real.norm_of_nonneg ha0]
    refine (norm_sum_le _ _).trans ?_
    simp_rw [hb]
    refine (Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans_eq ?_
    have h1 : ∑ k, (‖v k‖ / a) ^ 2 = 1 := by
      simp_rw [div_pow]
      rw [← Finset.sum_div, ← ha2, div_self (pow_ne_zero 2 h0)]
    rw [h1, Real.sqrt_one, one_mul, vlen]

/-- The norm is at most `t` when all the scalar projections are. -/
private lemma rot_vlen_le {κ : Type*} [Fintype κ] {v : κ → ℂ} {t : ℝ}
    (h : ∀ c : κ → ℂ, (∀ w : κ → ℂ, ‖∑ k, c k * w k‖ ≤ vlen w) → ‖∑ k, c k * v k‖ ≤ t) :
    vlen v ≤ t := by
  obtain ⟨c, h1, h2⟩ := rot_dual v
  have h3 := h c h2
  rwa [h1, Complex.norm_real, Real.norm_of_nonneg (rot_vlen_nonneg v)] at h3

private lemma rot_vlen_add {κ : Type*} [Fintype κ] (v w : κ → ℂ) :
    vlen (v + w) ≤ vlen v + vlen w := rot_vlen_le fun c hc => by
  simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  exact (norm_add_le _ _).trans (add_le_add (hc v) (hc w))

private lemma rot_vlen_smul {κ : Type*} [Fintype κ] (a : ℂ) (v : κ → ℂ) :
    vlen (fun k => a * v k) = ‖a‖ * vlen v := by
  simp only [vlen, norm_mul, mul_pow, ← Finset.mul_sum]
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]

/-- The homogenization `D^j p(N / D)` in an algebra `S`, with a filtration `M`. -/
private lemma rot_homog {ι S : Type*} [CommRing S] [Algebra ℂ S] (M : ℕ → S → Prop)
    (h0 : ∀ n, M n 0) (hC : ∀ n (a : ℂ), M n (algebraMap ℂ S a))
    (hadd : ∀ n a b, M n a → M n b → M n (a + b))
    (hmul : ∀ n n' a b, M n a → M n' b → M (n + n') (a * b)) {j : ℕ}
    (p : MvPolynomial ι ℂ) (hp : p.totalDegree ≤ j) (D : S) (N : ι → S) (hD : M 2 D)
    (hN : ∀ i, M 2 (N i)) :
    ∃ H : S, M (2 * j) H ∧ ∀ φ : S →ₐ[ℂ] ℂ, ∀ y : ι → ℂ, (∀ i, φ (N i) = φ D * y i) →
      φ H = φ D ^ j * MvPolynomial.eval y p := by
  have hsize : ∀ d ∈ p.support, ∑ i ∈ d.support, d i ≤ j := fun d hd =>
    (MvPolynomial.le_totalDegree hd).trans hp
  have h1 : M 0 1 := by simpa using hC 0 1
  have hpow : ∀ a, M 2 a → ∀ n : ℕ, M (2 * n) (a ^ n) := by
    intro a ha n
    induction n with
    | zero => simpa using h1
    | succ n ih =>
      rw [pow_succ]
      exact hmul _ _ _ _ ih ha
  have hprod : ∀ (d : ι → ℕ) (s : Finset ι), M (2 * ∑ i ∈ s, d i) (∏ i ∈ s, N i ^ d i) := by
    classical
    intro d s
    induction s using Finset.induction_on with
    | empty => simpa using h1
    | insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi, mul_add]
      exact hmul _ _ _ _ (hpow _ (hN i) _) ih
  have hsum : ∀ (s : Finset (ι →₀ ℕ)) (f : (ι →₀ ℕ) → S), (∀ d ∈ s, M (2 * j) (f d)) →
      M (2 * j) (∑ d ∈ s, f d) := by
    classical
    intro s f hf
    induction s using Finset.induction_on with
    | empty => simpa using h0 _
    | insert d s hd ih =>
      rw [Finset.sum_insert hd]
      exact hadd _ _ _ (hf d (Finset.mem_insert_self _ _))
        (ih fun e he => hf e (Finset.mem_insert_of_mem he))
  refine ⟨∑ d ∈ p.support, algebraMap ℂ S (p.coeff d) *
    (D ^ (j - ∑ i ∈ d.support, d i) * ∏ i ∈ d.support, N i ^ d i), hsum _ _ fun d hd => ?_,
    fun φ y hy => ?_⟩
  · have h2 := hmul _ _ _ _ (hC 0 (p.coeff d))
      (hmul _ _ _ _ (hpow D hD (j - ∑ i ∈ d.support, d i)) (hprod d d.support))
    have h3 := hsize d hd
    rwa [show 0 + (2 * (j - ∑ i ∈ d.support, d i) + 2 * ∑ i ∈ d.support, d i) = 2 * j by omega]
      at h2
  · rw [map_sum, MvPolynomial.eval_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d hd => ?_
    simp only [map_mul, map_pow, map_prod, hy, mul_pow, AlgHom.commutes, Algebra.algebraMap_self,
      RingHom.id_apply]
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    have h2 : φ D ^ j = φ D ^ (j - ∑ i ∈ d.support, d i) * φ D ^ (∑ i ∈ d.support, d i) := by
      rw [← pow_add, Nat.sub_add_cancel (hsize d hd)]
    rw [h2]
    ring

/-- On a circle of rotations, `ζ^j p` is a polynomial of degree `2 j` in `ζ`; also at complex
angles. -/
private lemma rot_trig {ι : Type*} {j : ℕ} (p : MvPolynomial ι ℂ) (hp : p.totalDegree ≤ j)
    (x y : ι → ℂ) : ∃ Q : Polynomial ℂ, Q.natDegree ≤ 2 * j ∧ ∀ ζ : ℂ, ζ ≠ 0 →
      Q.eval ζ = ζ ^ j * MvPolynomial.eval (fun i => x i * ((ζ + ζ⁻¹) / 2) +
        y i * ((ζ - ζ⁻¹) / (2 * Complex.I))) p := by
  obtain ⟨H, h1, h2⟩ := rot_homog (S := Polynomial ℂ) (fun n Q => Q.natDegree ≤ n)
    (fun n => by simp) (fun n a => by simp)
    (fun n a b ha hb => (Polynomial.natDegree_add_le _ _).trans (max_le ha hb))
    (fun n n' a b ha hb => Polynomial.natDegree_mul_le.trans (add_le_add ha hb)) p hp
    Polynomial.X (fun i => Polynomial.C (x i / 2) * (Polynomial.X ^ 2 + 1) +
      Polynomial.C (y i / (2 * Complex.I)) * (Polynomial.X ^ 2 - 1))
    (Polynomial.natDegree_X_le.trans one_le_two) (fun i => by compute_degree)
  refine ⟨H, h1, fun ζ hζ => ?_⟩
  have h3 := h2 (Polynomial.aeval ζ) (fun i => x i * ((ζ + ζ⁻¹) / 2) +
        y i * ((ζ - ζ⁻¹) / (2 * Complex.I))) (fun i => by
    simp only [map_add, map_mul, map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, map_one,
      Algebra.algebraMap_self, RingHom.id_apply]
    field_simp)
  simpa [Polynomial.aeval_X, Polynomial.coe_aeval_eq_eval] using h3

/-- Coefficients of a vector polynomial are bounded by its values at the roots of unity. -/
private lemma rot_coeff {κ : Type*} [Fintype κ] {n : ℕ} (hn : 1 ≤ n) (Q : κ → Polynomial ℂ)
    (hQ : ∀ k, (Q k).natDegree < n) {t : ℝ}
    (h : ∀ a < n, vlen (fun k => (Q k).eval (Complex.exp ((2 * Real.pi * a / n : ℝ) * Complex.I)))
      ≤ t) (l : ℕ) (hl : l < n) : vlen (fun k => (Q k).coeff l) ≤ t := by
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  set ω := Complex.exp (2 * Real.pi * Complex.I / n) with hω
  have hprim : IsPrimitiveRoot ω n := Complex.isPrimitiveRoot_exp n (by omega)
  have hω0 : ω ≠ 0 := Complex.exp_ne_zero _
  have hωn : ‖ω‖ = 1 := hprim.norm'_eq_one (by omega)
  have hnode : ∀ a : ℕ, Complex.exp ((2 * Real.pi * a / n : ℝ) * Complex.I) = ω ^ a := by
    intro a
    rw [hω, ← Complex.exp_natCast_mul]
    congr 1
    push_cast
    ring
  have horth : ∀ i < n, ∑ a ∈ Finset.range n, (ω ^ a) ^ i * ((ω ^ a) ^ l)⁻¹ =
      if i = l then (n : ℂ) else 0 := by
    intro i hi
    split_ifs with hil
    · subst hil
      rw [Finset.sum_congr rfl fun a _ => mul_inv_cancel₀ (pow_ne_zero _ (pow_ne_zero _ hω0))]
      simp
    · have h1 : ∀ a ∈ Finset.range n, (ω ^ a) ^ i * ((ω ^ a) ^ l)⁻¹ = (ω ^ i * (ω ^ l)⁻¹) ^ a := by
        intro a _
        rw [mul_pow, inv_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, mul_comm a i,
          mul_comm a l]
      rw [Finset.sum_congr rfl h1]
      have h2 : ω ^ i * (ω ^ l)⁻¹ ≠ 1 := by
        intro h
        rw [← div_eq_mul_inv, div_eq_one_iff_eq (pow_ne_zero _ hω0)] at h
        exact hil (hprim.pow_inj hi hl h)
      have h3 := mul_neg_geom_sum (ω ^ i * (ω ^ l)⁻¹) n
      have h4 : (ω ^ i * (ω ^ l)⁻¹) ^ n = 1 := by
        rw [mul_pow, inv_pow, ← pow_mul, ← pow_mul, mul_comm i, mul_comm l, pow_mul, pow_mul,
          hprim.pow_eq_one, one_pow, one_pow, inv_one, mul_one]
      rw [h4, sub_self] at h3
      exact (mul_eq_zero.1 h3).resolve_left (sub_ne_zero.2 h2.symm)
  have hcoeff : ∀ k, (Q k).coeff l =
      (n : ℂ)⁻¹ * ∑ a ∈ Finset.range n, (Q k).eval (ω ^ a) * ((ω ^ a) ^ l)⁻¹ := by
    intro k
    have h1 : ∀ a ∈ Finset.range n, (Q k).eval (ω ^ a) * ((ω ^ a) ^ l)⁻¹ =
        ∑ i ∈ Finset.range n, (Q k).coeff i * ((ω ^ a) ^ i * ((ω ^ a) ^ l)⁻¹) := by
      intro a _
      rw [Polynomial.eval_eq_sum_range' (hQ k), Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    rw [Finset.sum_congr rfl fun i hi => by rw [horth i (Finset.mem_range.1 hi)]]
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_range, hl, ite_true]
    field_simp
  refine rot_vlen_le fun c hc => ?_
  have h1 : ∑ k, c k * (Q k).coeff l = (n : ℂ)⁻¹ * ∑ a ∈ Finset.range n,
      ((ω ^ a) ^ l)⁻¹ * ∑ k, c k * (Q k).eval (ω ^ a) := by
    simp_rw [hcoeff, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun k _ => by ring
  rw [h1, norm_mul, norm_inv, Complex.norm_natCast]
  have h2 : ‖∑ a ∈ Finset.range n, ((ω ^ a) ^ l)⁻¹ * ∑ k, c k * (Q k).eval (ω ^ a)‖ ≤ n * t := by
    refine (norm_sum_le_of_le _ (f := fun a => ((ω ^ a) ^ l)⁻¹ * ∑ k, c k * (Q k).eval (ω ^ a))
      (n := fun _ => t) fun a ha => ?_).trans_eq (by simp)
    rw [norm_mul, norm_inv, norm_pow, norm_pow, hωn, one_pow, one_pow, inv_one, one_mul,
      ← hnode a]
    exact (hc _).trans (h a (Finset.mem_range.1 ha))
  calc (n : ℝ)⁻¹ * _ ≤ (n : ℝ)⁻¹ * (n * t) := by gcongr
    _ = t := by field_simp

/-- The chain rule for a polynomial along a path. -/
private lemma rot_chain {ι 𝕜 𝔸 : Type*} [Fintype ι] [NontriviallyNormedField 𝕜] [NormedField 𝔸]
    [NormedAlgebra 𝕜 𝔸] (p : MvPolynomial ι 𝔸) (x : 𝕜 → ι → 𝔸) (x' : ι → 𝔸) (τ : 𝕜)
    (h : ∀ i, HasDerivAt (fun s => x s i) (x' i) τ) :
    HasDerivAt (fun s => MvPolynomial.eval (x s) p)
      (∑ i, x' i * MvPolynomial.eval (x τ) (MvPolynomial.pderiv i p)) τ := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a => simpa using hasDerivAt_const τ a
  | add p q hp hq =>
    simp only [map_add, mul_add, Finset.sum_add_distrib]
    exact hp.add hq
  | mul_X p k hp =>
    simp only [map_mul, MvPolynomial.eval_X, MvPolynomial.pderiv_mul, map_add]
    convert hp.mul (h k) using 1
    simp only [mul_add, Finset.sum_add_distrib, Finset.sum_mul, MvPolynomial.pderiv_X,
      Pi.single_apply]
    congr 1
    · exact Finset.sum_congr rfl fun i _ => by ring
    · rw [Finset.sum_eq_single k]
      · simp
        ring
      · intro b _ hb
        simp [hb.symm]
      · simp

/-- A derivative lowers the total degree. -/
private lemma rot_pderiv_degree {ι : Type*} (p : MvPolynomial ι ℂ) {l : ℕ}
    (hp : p.totalDegree ≤ l + 1) (i : ι) : (MvPolynomial.pderiv i p).totalDegree ≤ l := by
  classical
  rw [MvPolynomial.as_sum p, map_sum]
  refine MvPolynomial.totalDegree_finsetSum_le fun d hd => ?_
  rw [MvPolynomial.pderiv_monomial]
  by_cases hi : d i = 0
  · simp [hi]
  refine (MvPolynomial.totalDegree_monomial_le _ _).trans ?_
  have h1 : (d.sum fun _ e => e) ≤ l + 1 := (MvPolynomial.le_totalDegree hd).trans hp
  have h2 : d = (d - Finsupp.single i 1) + Finsupp.single i 1 := by
    ext k
    by_cases hk : i = k
    · subst hk
      simp
      omega
    · simp [hk]
  rw [h2, Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
    Finsupp.sum_single_index rfl] at h1
  exact Nat.le_of_succ_le_succ h1

/-- The coefficients `A_j` of the rational parametrization in the proof of (29.6) [eq:P31]: they
have degree at most `j` in the direction. -/
private lemma rot_coeffs {ι : Type*} {m : ℕ} (p : MvPolynomial ι ℂ) (hp : p.totalDegree ≤ m)
    (X : ι → ℂ) : ∃ G : Polynomial (MvPolynomial ι ℂ), (∀ j, (G.coeff j).totalDegree ≤ j) ∧
      G.natDegree ≤ 2 * m ∧ ∀ (Y : ι → ℂ) (t c σ : ℂ), 1 - t ^ 2 = c * (1 + t ^ 2) →
        2 * t = σ * (1 + t ^ 2) → (G.map (MvPolynomial.eval Y)).eval t =
          (1 + t ^ 2) ^ m * MvPolynomial.eval (fun i => X i * c + Y i * σ) p := by
  have hCdeg : ∀ (q : MvPolynomial ι ℂ), q.totalDegree = 0 →
      ∀ j, ((Polynomial.C q).coeff j).totalDegree ≤ j := by
    intro q hq j
    rw [Polynomial.coeff_C]
    split_ifs <;> simp [hq]
  have hmul : ∀ a b : Polynomial (MvPolynomial ι ℂ), (∀ j, (a.coeff j).totalDegree ≤ j) →
      (∀ j, (b.coeff j).totalDegree ≤ j) → ∀ j, ((a * b).coeff j).totalDegree ≤ j := by
    intro a b ha hb j
    rw [Polynomial.coeff_mul]
    refine MvPolynomial.totalDegree_finsetSum_le fun x hx => ?_
    refine (MvPolynomial.totalDegree_mul _ _).trans ((add_le_add (ha _) (hb _)).trans_eq ?_)
    exact Finset.mem_antidiagonal.1 hx
  have hadd : ∀ a b : Polynomial (MvPolynomial ι ℂ), (∀ j, (a.coeff j).totalDegree ≤ j) →
      (∀ j, (b.coeff j).totalDegree ≤ j) → ∀ j, ((a + b).coeff j).totalDegree ≤ j := by
    intro a b ha hb j
    rw [Polynomial.coeff_add]
    exact (MvPolynomial.totalDegree_add _ _).trans (max_le (ha j) (hb j))
  have hX2 : ∀ j, ((Polynomial.X ^ 2 : Polynomial (MvPolynomial ι ℂ)).coeff j).totalDegree ≤ j := by
    intro j
    rw [Polynomial.coeff_X_pow]
    split_ifs <;> simp
  have hone : ∀ j, ((1 : Polynomial (MvPolynomial ι ℂ)).coeff j).totalDegree ≤ j :=
    hCdeg 1 (by simp)
  have hlin : ∀ i j, ((Polynomial.C (2 * MvPolynomial.X i : MvPolynomial ι ℂ) *
      Polynomial.X).coeff j).totalDegree ≤ j := by
    intro i j
    rw [Polynomial.coeff_C_mul_X]
    split_ifs with hj
    · subst hj
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      have e : (2 : MvPolynomial ι ℂ) = MvPolynomial.C 2 := (map_ofNat MvPolynomial.C 2).symm
      rw [e, MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X]
    · simp
  obtain ⟨H, h1, h2⟩ := rot_homog (S := Polynomial (MvPolynomial ι ℂ))
    (fun n Q => (∀ j, (Q.coeff j).totalDegree ≤ j) ∧ Q.natDegree ≤ n)
    (fun n => by simp) (fun n a => by
      have e : algebraMap ℂ (Polynomial (MvPolynomial ι ℂ)) a =
          Polynomial.C (MvPolynomial.C a) := rfl
      rw [e]
      exact ⟨hCdeg _ (MvPolynomial.totalDegree_C a), by simp⟩)
    (fun n a b ha hb => ⟨hadd a b ha.1 hb.1,
      (Polynomial.natDegree_add_le _ _).trans (max_le ha.2 hb.2)⟩)
    (fun n n' a b ha hb => ⟨hmul a b ha.1 hb.1,
      Polynomial.natDegree_mul_le.trans (add_le_add ha.2 hb.2)⟩) p hp
    (1 + Polynomial.X ^ 2)
    (fun i => Polynomial.C (MvPolynomial.C (X i)) * (1 + Polynomial.C (MvPolynomial.C (-1)) *
        Polynomial.X ^ 2) +
      Polynomial.C (2 * MvPolynomial.X i) * Polynomial.X)
    ⟨hadd _ _ hone hX2, by compute_degree⟩ (fun i => ⟨hadd _ _
      (hmul _ _ (hCdeg _ (MvPolynomial.totalDegree_C _)) (hadd _ _ hone
        (hmul _ _ (hCdeg _ (MvPolynomial.totalDegree_C _)) hX2))) (hlin i), by compute_degree⟩)
  refine ⟨H, h1.1, h1.2, fun Y t c σ hc hσ => ?_⟩
  have heq : ∀ Q : Polynomial (MvPolynomial ι ℂ), Polynomial.eval₂AlgHom (MvPolynomial.aeval Y) t
      (fun _ => Commute.all _ _) Q = Q.eval₂ (MvPolynomial.eval Y) t := fun Q => rfl
  have h3 := h2 (Polynomial.eval₂AlgHom (MvPolynomial.aeval Y) t fun _ => Commute.all _ _)
    (fun i => X i * c + Y i * σ) (fun i => by
      simp only [heq, Polynomial.eval₂_add, Polynomial.eval₂_mul,
        Polynomial.eval₂_C, Polynomial.eval₂_X_pow, Polynomial.eval₂_one, Polynomial.eval₂_X]
      simp only [MvPolynomial.eval_X, map_mul, map_ofNat, MvPolynomial.eval_C]
      linear_combination X i * hc + Y i * hσ)
  simp only [heq, Polynomial.eval₂_add, Polynomial.eval₂_X_pow,
        Polynomial.eval₂_one] at h3
  rw [Polynomial.eval_map, ← h3]

/-! ### Growth of polynomials and the extension to complex angles -/

/-- A polynomial bounded by `A` on `[-ρ, ρ]` is at most `A (1 + 2 |w| / ρ)^n` at complex `w`. -/
private lemma rot_growth {n : ℕ} (f : Polynomial ℂ) (hf : f.natDegree ≤ n) {A ρ : ℝ} (hρ : 0 < ρ)
    (h : ∀ x : ℝ, |x| ≤ ρ → ‖f.eval (x : ℂ)‖ ≤ A) (w : ℂ) :
    ‖f.eval w‖ ≤ A * (1 + 2 * ‖w‖ / ρ) ^ n := by
  have hA : 0 ≤ A := (norm_nonneg _).trans (h 0 (by simpa using hρ.le))
  have hρc : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
  set g : ℂ → ℂ := fun ζ => ∑ i ∈ Finset.range (n + 1),
    f.coeff i * ρ ^ i * ζ ^ (n - i) * ((ζ ^ 2 + 1) / 2) ^ i with hg
  have hgv : ∀ ζ : ℂ, ζ ≠ 0 → g ζ = ζ ^ n * f.eval (ρ * ((ζ + ζ⁻¹) / 2)) := by
    intro ζ hζ
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hf), Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have h1 : ζ ^ n = ζ ^ (n - i) * ζ ^ i := by
      rw [← pow_add, Nat.sub_add_cancel (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))]
    have h2 : (ζ ^ 2 + 1) / 2 = ζ * ((ζ + ζ⁻¹) / 2) := by field_simp
    rw [h1, h2, mul_pow, mul_pow]
    ring
  have hgd : Differentiable ℂ g := by
    simp only [hg]
    fun_prop
  have hgb : ∀ ζ ∈ Metric.closedBall (0 : ℂ) 1, ‖g ζ‖ ≤ A := by
    intro ζ hζ
    refine Complex.norm_le_of_forall_mem_frontier_norm_le (U := Metric.ball (0 : ℂ) 1)
      Metric.isBounded_ball hgd.diffContOnCl (fun ξ hξ => ?_)
      (by rwa [closure_ball _ one_ne_zero])
    rw [frontier_ball _ one_ne_zero, mem_sphere_zero_iff_norm] at hξ
    have hξ0 : ξ ≠ 0 := fun h0 => by simp [h0] at hξ
    rw [hgv ξ hξ0, norm_mul, norm_pow, hξ, one_pow, one_mul]
    have h1 : ξ⁻¹ = starRingEnd ℂ ξ := by
      rw [Complex.inv_def, Complex.normSq_eq_norm_sq, hξ]
      simp
    have h2 : (ξ + ξ⁻¹) / 2 = (ξ.re : ℂ) := by
      rw [h1, Complex.add_conj]
      push_cast
      ring
    rw [h2, ← Complex.ofReal_mul]
    refine h _ ?_
    rw [abs_mul, abs_of_pos hρ]
    have h3 := (Complex.abs_re_le_norm ξ).trans hξ.le
    nlinarith
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq ((w / ρ) ^ 2 - 1) (n := 2) two_pos
  have hpair : (w / ρ + r) * (w / ρ - r) = 1 := by linear_combination -hr
  obtain ⟨v, v', hvv, hsum, hv⟩ : ∃ v v' : ℂ, v * v' = 1 ∧ v + v' = 2 * (w / ρ) ∧ ‖v'‖ ≤ 1 := by
    rcases le_total ‖w / ρ - r‖ 1 with h1 | h1
    · exact ⟨_, _, hpair, by ring, h1⟩
    · refine ⟨w / ρ - r, w / ρ + r, by rw [mul_comm]; exact hpair, by ring, ?_⟩
      have h2 : ‖w / ρ + r‖ * ‖w / ρ - r‖ = 1 := by rw [← norm_mul, hpair, norm_one]
      nlinarith [norm_nonneg (w / ρ + r)]
  have hv0 : v' ≠ 0 := right_ne_zero_of_mul (hvv.trans_ne one_ne_zero)
  have hvi : v'⁻¹ = v := inv_eq_of_mul_eq_one_left hvv
  have h1 := hgv v' hv0
  rw [hvi, add_comm v' v, hsum, show (ρ : ℂ) * (2 * (w / ρ) / 2) = w by field_simp] at h1
  have h2 : f.eval w = v ^ n * g v' := by
    rw [h1, ← mul_assoc, ← mul_pow, hvv, one_pow, one_mul]
  have h3 : ‖v‖ ≤ 1 + 2 * ‖w‖ / ρ := by
    have h4 : v = 2 * (w / ρ) - v' := by linear_combination hsum
    calc ‖v‖ ≤ ‖2 * (w / ρ)‖ + ‖v'‖ := by
          rw [h4]
          exact norm_sub_le _ _
      _ = 2 * ‖w‖ / ρ + ‖v'‖ := by
          rw [norm_mul, norm_div, Complex.norm_real, Real.norm_of_nonneg hρ.le]
          norm_num
          ring
      _ ≤ _ := by linarith
  rw [h2, norm_mul, norm_pow, mul_comm]
  exact mul_le_mul (hgb v' (by simpa using hv)) (pow_le_pow_left₀ (norm_nonneg _) h3 _)
    (by positivity) hA

/-- Powers near one. -/
private lemma rot_pow_sub {w : ℂ} {η : ℝ} {m : ℕ} (hw : ‖w - 1‖ ≤ η) (hη : m * η ≤ 1) :
    ‖w ^ m - 1‖ ≤ 2 * (m * η) := by
  have h0 : 0 ≤ η := (norm_nonneg _).trans hw
  have h1 : ∀ k : ℕ, ‖w ^ k - 1‖ ≤ (1 + η) ^ k - 1 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have h2 : w ^ (k + 1) - 1 = w ^ k * (w - 1) + (w ^ k - 1) := by ring
      have h3 : ‖w ^ k‖ ≤ (1 + η) ^ k := by
        rw [norm_pow]
        refine pow_le_pow_left₀ (norm_nonneg _) ?_ _
        calc ‖w‖ = ‖1 + (w - 1)‖ := by ring_nf
          _ ≤ 1 + η := (norm_add_le _ _).trans (by simpa using hw)
      rw [h2]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul]
      have h4 := mul_le_mul h3 hw (norm_nonneg _) (by positivity)
      rw [pow_succ]
      linarith
  have h2 : (1 + η) ^ m ≤ Real.exp (m * η) := by
    rw [Real.exp_natCast_mul]
    exact pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp η]) _
  have h3 := Real.abs_exp_sub_one_le (x := m * η) (by rwa [abs_of_nonneg (by positivity)])
  rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ m * η)] at h3
  linarith [h1 m, le_abs_self (Real.exp (m * η) - 1)]

private lemma rot_cos_sub {z : ℂ} (hz : ‖z‖ ≤ 1) : ‖Complex.cos z - 1‖ ≤ ‖z‖ ^ 2 := by
  have h1 := Complex.cos_bound hz
  have h2 : Complex.cos z - 1 = (Complex.cos z - (1 - z ^ 2 / 2)) - z ^ 2 / 2 := by ring
  rw [h2]
  refine (norm_sub_le _ _).trans ?_
  have h3 : ‖z ^ 2 / 2‖ = ‖z‖ ^ 2 / 2 := by simp
  have h4 : ‖z‖ ^ 4 ≤ ‖z‖ ^ 2 := pow_le_pow_of_le_one (norm_nonneg _) hz (by norm_num)
  have h5 : 0 ≤ ‖z‖ ^ 2 := by positivity
  linarith

private lemma rot_sin_sub {z : ℂ} (hz : ‖z‖ ≤ 1) : ‖Complex.sin z - z‖ ≤ ‖z‖ ^ 2 / 5 := by
  have h1 := Complex.sin_bound hz
  have h2 : Complex.sin z - z = (Complex.sin z - (z - z ^ 3 / 6)) - z ^ 3 / 6 := by ring
  rw [h2]
  refine (norm_sub_le _ _).trans ?_
  have h3 : ‖z ^ 3 / 6‖ = ‖z‖ ^ 3 / 6 := by simp
  have h4 : ‖z‖ ^ 5 ≤ ‖z‖ ^ 2 := pow_le_pow_of_le_one (norm_nonneg _) hz (by norm_num)
  have h6 : ‖z‖ ^ 3 ≤ ‖z‖ ^ 2 := pow_le_pow_of_le_one (norm_nonneg _) hz (by norm_num)
  have h5 : 0 ≤ ‖z‖ ^ 2 := by positivity
  linarith

/-- From real angles up to `ρ` to complex angles up to `ρ / m`: the loss is one power of `m`. -/
private lemma rot_extend {ι κ : Type*} [Fintype κ] {m : ℕ} (hm : 1 ≤ m)
    (p : κ → MvPolynomial ι ℂ) (hp : ∀ k, (p k).totalDegree ≤ m) (a b : ι → ℂ) {ρ : ℝ}
    (hρ : 0 < ρ) (hmρ : m * ρ ≤ 1 / 8)
    (h : ∀ θ : ℝ, |θ| < ρ → vlen (fun k => MvPolynomial.eval
      (fun i => a i * Complex.cos θ + b i * Complex.sin θ) (p k)) ≤
        2 * vlen (fun k => MvPolynomial.eval a (p k)))
    (z : ℂ) (hz : 1024 * m * ‖z‖ ≤ ρ) :
    vlen (fun k => MvPolynomial.eval (fun i => a i * Complex.cos z + b i * Complex.sin z) (p k) -
      MvPolynomial.eval a (p k)) ≤
        1024 * m * ‖z‖ / ρ * vlen (fun k => MvPolynomial.eval a (p k)) := by
  refine rot_vlen_le fun e he => ?_
  set A := vlen (fun k => MvPolynomial.eval a (p k)) with hA
  have hA0 : 0 ≤ A := rot_vlen_nonneg _
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hz0 := norm_nonneg z
  have hρ8 : ρ ≤ 1 / 8 := by nlinarith
  set q := ∑ k, MvPolynomial.C (e k) * p k with hq
  have hqdeg : q.totalDegree ≤ m := MvPolynomial.totalDegree_finsetSum_le fun k _ =>
    (MvPolynomial.totalDegree_mul _ _).trans (by
      rw [MvPolynomial.totalDegree_C, zero_add]
      exact hp k)
  have hqe : ∀ x, MvPolynomial.eval x q = ∑ k, e k * MvPolynomial.eval x (p k) := fun x => by
    simp [hq]
  obtain ⟨G, -, hGdeg, hG⟩ := rot_coeffs q hqdeg a
  set f := G.map (MvPolynomial.eval b) with hf
  have hfdeg : f.natDegree ≤ 2 * m := Polynomial.natDegree_map_le.trans hGdeg
  -- real parameters
  have hreal : ∀ x : ℝ, |x| ≤ ρ / 4 → ‖f.eval (x : ℂ)‖ ≤ 4 * A := by
    intro x hx
    have hx2 : (0 : ℝ) < 1 + x ^ 2 := by positivity
    have hs := Real.sq_sqrt hx2.le
    have hs0 : Real.sqrt (1 + x ^ 2) ≠ 0 := (Real.sqrt_pos.2 hx2).ne'
    have hc1 : Real.cos (2 * Real.arctan x) * (1 + x ^ 2) = 1 - x ^ 2 := by
      rw [Real.cos_two_mul, Real.cos_sq_arctan]
      field_simp
      ring
    have hs1 : Real.sin (2 * Real.arctan x) * (1 + x ^ 2) = 2 * x := by
      rw [Real.sin_two_mul, Real.sin_arctan, Real.cos_arctan]
      field_simp
      rw [hs]
    have h1 := hG b x (Complex.cos (2 * Real.arctan x : ℝ)) (Complex.sin (2 * Real.arctan x : ℝ))
      (by rw [← Complex.ofReal_cos]; exact_mod_cast hc1.symm)
      (by rw [← Complex.ofReal_sin]; exact_mod_cast hs1.symm)
    rw [h1, norm_mul, norm_pow, hqe]
    have h2 : |2 * Real.arctan x| < ρ := by
      rw [abs_mul, abs_two]
      have := Real.abs_arctan_le_abs (x := x)
      linarith
    have h3 := (he _).trans (h _ h2)
    have h4 : ‖(1 + (x : ℂ) ^ 2)‖ ^ m ≤ 2 := by
      have e1 : (1 + (x : ℂ) ^ 2) = ((1 + x ^ 2 : ℝ) : ℂ) := by push_cast; ring
      rw [e1, Complex.norm_real, Real.norm_of_nonneg hx2.le]
      have h5 : ‖((1 + x ^ 2 : ℝ) : ℂ) - 1‖ ≤ ρ ^ 2 := by
        push_cast
        rw [add_sub_cancel_left, norm_pow, Complex.norm_real, Real.norm_eq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (by linarith) _
      have h6 := rot_pow_sub (m := m) h5 (by nlinarith)
      rw [← Complex.ofReal_pow, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs] at h6
      have h7 := (le_abs_self _).trans h6
      nlinarith
    calc _ ≤ 2 * (2 * A) := mul_le_mul h4 h3 (norm_nonneg _) zero_le_two
      _ = 4 * A := by ring
  have hf0 : f.eval 0 = ∑ k, e k * MvPolynomial.eval a (p k) := by
    have h1 := hG b 0 1 0 (by ring) (by ring)
    rw [hf, h1, hqe]
    simp
  have hf0' : ‖f.eval 0‖ ≤ A := by
    rw [hf0]
    exact he _
  set r := ρ / (16 * m) with hr
  have hr0 : 0 < r := by positivity
  have hball : ∀ w ∈ Metric.ball (0 : ℂ) r, ‖f.eval w‖ ≤ 12 * A := by
    intro w hw
    rw [mem_ball_zero_iff] at hw
    refine (rot_growth f hfdeg (by positivity) hreal w).trans ?_
    have h1 : (1 + 2 * ‖w‖ / (ρ / 4)) ^ (2 * m) ≤ 3 := by
      have h2 : 1 + 2 * ‖w‖ / (ρ / 4) ≤ Real.exp (2 * ‖w‖ / (ρ / 4)) := by
        linarith [Real.add_one_le_exp (2 * ‖w‖ / (ρ / 4))]
      refine (pow_le_pow_left₀ (by positivity) h2 _).trans ?_
      rw [← Real.exp_natCast_mul]
      refine (Real.exp_le_exp.2 ?_).trans Real.exp_one_lt_three.le
      have h3 : ‖w‖ * (16 * m) ≤ ρ := ((lt_div_iff₀ (by positivity)).1 hw).le
      push_cast
      rw [mul_div_assoc', div_le_one (by positivity)]
      linarith
    nlinarith
  have hw0 : z ∈ Metric.closedBall (0 : ℂ) 1 := by
    rw [mem_closedBall_zero_iff]
    nlinarith
  have hz1 : ‖z‖ ≤ 1 / 1024 := by nlinarith
  have hc := rot_cos_sub (z := z) (by linarith)
  have hs := rot_sin_sub (z := z) (by linarith)
  have hc2 : ‖(1 + Complex.cos z) / 2 - 1‖ ≤ ‖z‖ ^ 2 := by
    have e1 : (1 + Complex.cos z) / 2 - 1 = (Complex.cos z - 1) / 2 := by ring
    rw [e1, norm_div, Complex.norm_ofNat]
    nlinarith [norm_nonneg (Complex.cos z - 1)]
  have hc3 : 3 / 2 ≤ ‖1 + Complex.cos z‖ := by
    have e1 : (2 : ℂ) = (1 + Complex.cos z) - (Complex.cos z - 1) := by ring
    have h1 := norm_sub_le (1 + Complex.cos z) (Complex.cos z - 1)
    rw [← e1, Complex.norm_ofNat] at h1
    nlinarith
  have hc0 : 1 + Complex.cos z ≠ 0 := fun h0 => by
    rw [h0, norm_zero] at hc3
    linarith
  set t := Complex.sin z / (1 + Complex.cos z) with ht
  have ht2 : 1 + t ^ 2 = 2 / (1 + Complex.cos z) := by
    rw [ht]
    field_simp
    linear_combination Complex.sin_sq_add_cos_sq z
  have ht1 : ‖t‖ ≤ ‖z‖ := by
    rw [ht, norm_div, div_le_iff₀ (by linarith)]
    have h1 : ‖Complex.sin z‖ ≤ ‖z‖ + ‖z‖ ^ 2 / 5 := by
      calc ‖Complex.sin z‖ = ‖z + (Complex.sin z - z)‖ := by ring_nf
        _ ≤ _ := (norm_add_le _ _).trans (by linarith)
    nlinarith
  have hval := hG b t (Complex.cos z) (Complex.sin z)
    (by rw [ht2, ht]; field_simp; linear_combination -Complex.sin_sq_add_cos_sq z)
    (by rw [ht2, ht]; ring)
  rw [← hf, ht2] at hval
  set w := (1 + Complex.cos z) / 2 with hw
  have hw1 : 2 / (1 + Complex.cos z) = w⁻¹ := by rw [hw, inv_div]
  have hwne : w ≠ 0 := div_ne_zero hc0 two_ne_zero
  rw [hw1] at hval
  have hmain : ∑ k, e k * (MvPolynomial.eval
      (fun i => a i * Complex.cos z + b i * Complex.sin z) (p k) - MvPolynomial.eval a (p k)) =
      w ^ m * (f.eval t - f.eval 0) + (w ^ m - 1) * f.eval 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib]
    rw [← hf0, ← hqe, hval, inv_pow, mul_inv_cancel_left₀ (pow_ne_zero _ hwne)]
    ring
  have hr16 : 16 * m * r = ρ := by rw [hr]; field_simp
  have htr : t ∈ Metric.ball (0 : ℂ) r := by
    rw [mem_ball_zero_iff, hr, lt_div_iff₀ (by positivity)]
    rcases hz0.eq_or_lt with h0 | h0
    · rw [← h0] at ht1
      nlinarith [norm_nonneg t]
    · nlinarith
  have hschw := Complex.dist_le_div_mul_dist_of_mapsTo_ball (f := fun w => f.eval w)
    (R₂ := 13 * A) f.differentiable.differentiableOn (fun w hw => by
      rw [mem_closedBall_iff_norm]
      exact (norm_sub_le _ _).trans (by linarith [hball w hw])) htr
  rw [dist_eq_norm, dist_zero_right] at hschw
  have hwp := rot_pow_sub (m := m) hc2 (by nlinarith)
  have hwp2 : ‖w ^ m‖ ≤ 2 := by
    calc ‖w ^ m‖ = ‖1 + (w ^ m - 1)‖ := by ring_nf
      _ ≤ 1 + 2 * (m * ‖z‖ ^ 2) := (norm_add_le _ _).trans (by simpa using hwp)
      _ ≤ 2 := by nlinarith
  rw [hmain]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul]
  have h1 : 13 * A / r * ‖t‖ ≤ 208 * (m * ‖z‖ / ρ * A) := by
    have e1 : 13 * A / r = 208 * m * A / ρ := by rw [hr]; field_simp; ring
    rw [e1]
    calc 208 * m * A / ρ * ‖t‖ ≤ 208 * m * A / ρ * ‖z‖ := by gcongr
      _ = _ := by ring
  have h2 : 2 * (m * ‖z‖ ^ 2) ≤ 2 * (m * ‖z‖ / ρ) := by
    have : ‖z‖ ^ 2 ≤ ‖z‖ / ρ := by
      rw [le_div_iff₀ hρ]
      nlinarith
    calc 2 * (m * ‖z‖ ^ 2) ≤ 2 * (m * (‖z‖ / ρ)) := by gcongr
      _ = _ := by ring
  have h3 := mul_le_mul hwp2 (hschw.trans h1) (norm_nonneg _) zero_le_two
  have h4 := mul_le_mul (hwp.trans h2) hf0' (norm_nonneg _) (by positivity)
  have h5 : 0 ≤ m * ‖z‖ / ρ * A := by positivity
  calc _ ≤ 2 * (208 * (m * ‖z‖ / ρ * A)) + 2 * (m * ‖z‖ / ρ) * A := add_le_add h3 h4
    _ ≤ 1024 * (m * ‖z‖ / ρ * A) := by linarith
    _ = _ := by ring

/-! ### Roots on the circle and rotation invariance -/

/-- The chord between two points of the circle at angular distance at most `π`. -/
private lemma rot_chord {x y : ℝ} (h : |x - y| ≤ Real.pi) :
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

/-- The pair of standard Gaussian vectors is invariant under rotation. -/
private lemma rot_rotation (ι : Type*) [Fintype ι] (θ : ℝ) :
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

private lemma rot_prob (ι : Type*) [Fintype ι] : IsProbabilityMeasure (stdGauss ι) := by
  unfold stdGauss
  infer_instance

/-- The angles of `[0, 2π]` within `δ` of a given point. -/
private lemma rot_arc (ζ : ℂ) {δ : ℝ} (hδ : 0 < δ) :
    volume {φ : ℝ | φ ∈ Set.Icc 0 (2 * Real.pi) ∧ ‖Complex.exp (φ * Complex.I) - ζ‖ < δ} ≤
      ENNReal.ofReal (6 * Real.pi * δ) := by
  have hpi := Real.pi_pos
  rcases Set.eq_empty_or_nonempty
    {φ : ℝ | φ ∈ Set.Icc 0 (2 * Real.pi) ∧ ‖Complex.exp (φ * Complex.I) - ζ‖ < δ} with h0 | h0
  · rw [h0, measure_empty]
    exact zero_le
  obtain ⟨φ₀, h1, h2⟩ := h0
  have hsub : {φ : ℝ | φ ∈ Set.Icc 0 (2 * Real.pi) ∧ ‖Complex.exp (φ * Complex.I) - ζ‖ < δ} ⊆
      Set.Icc (φ₀ - Real.pi * δ) (φ₀ + Real.pi * δ) ∪
        (Set.Icc (φ₀ + 2 * Real.pi - Real.pi * δ) (φ₀ + 2 * Real.pi + Real.pi * δ) ∪
          Set.Icc (φ₀ - 2 * Real.pi - Real.pi * δ) (φ₀ - 2 * Real.pi + Real.pi * δ)) := by
    rintro φ ⟨h3, h4⟩
    have h5 : ‖Complex.exp (φ * Complex.I) - Complex.exp (φ₀ * Complex.I)‖ < 2 * δ := by
      have e : Complex.exp (φ * Complex.I) - Complex.exp (φ₀ * Complex.I) =
          (Complex.exp (φ * Complex.I) - ζ) - (Complex.exp (φ₀ * Complex.I) - ζ) := by ring
      rw [e]
      exact (norm_sub_le _ _).trans_lt (by linarith)
    have key : ∀ y : ℝ, Complex.exp (y * Complex.I) = Complex.exp (φ₀ * Complex.I) →
        |φ - y| ≤ Real.pi → |φ - y| ≤ Real.pi * δ := by
      intro y hy hle
      have h6 := rot_chord hle
      rw [hy, div_mul_eq_mul_div, div_le_iff₀ hpi] at h6
      nlinarith
    have hp : Complex.exp ((φ₀ + 2 * Real.pi : ℝ) * Complex.I) = Complex.exp (φ₀ * Complex.I) := by
      push_cast
      rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    have hm : Complex.exp ((φ₀ - 2 * Real.pi : ℝ) * Complex.I) = Complex.exp (φ₀ * Complex.I) := by
      push_cast
      rw [sub_mul, Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one]
    rcases le_or_gt |φ - φ₀| Real.pi with h | h
    · have h6 := abs_le.1 (key φ₀ rfl h)
      exact Or.inl ⟨by linarith [h6.1], by linarith [h6.2]⟩
    · rcases lt_abs.1 h with h | h
      · have h6 := abs_le.1 (key _ hp (abs_le.2 ⟨by linarith, by linarith [h1.1, h3.2]⟩))
        exact Or.inr (Or.inl ⟨by linarith [h6.1], by linarith [h6.2]⟩)
      · have h6 := abs_le.1 (key _ hm (abs_le.2 ⟨by linarith [h1.2, h3.1], by linarith⟩))
        exact Or.inr (Or.inr ⟨by linarith [h6.1], by linarith [h6.2]⟩)
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans
    (add_le_add le_rfl (measure_union_le _ _)) |>.trans_eq ?_)
  rw [Real.volume_Icc, Real.volume_Icc, Real.volume_Icc, ← ENNReal.ofReal_add (by nlinarith)
    (by nlinarith), ← ENNReal.ofReal_add (by nlinarith) (by nlinarith)]
  congr 1
  ring

/-- A polynomial at two points, when its roots keep the distance `δ` from the first one. -/
private lemma rot_roots {n : ℕ} (Q : Polynomial ℂ) (hQ : Q.natDegree ≤ n) (z z' : ℂ)
    {δ : ℝ} (hδ : 0 < δ) (h : ∀ ζ ∈ Q.roots, δ ≤ ‖z - ζ‖) :
    ‖Q.eval z'‖ ≤ (1 + ‖z' - z‖ / δ) ^ n * ‖Q.eval z‖ := by
  have hs := IsAlgClosed.splits Q
  have h1 : (1 : ℝ) ≤ 1 + ‖z' - z‖ / δ := by
    have : 0 ≤ ‖z' - z‖ / δ := by positivity
    linarith
  have key : ∀ M : Multiset ℂ, (∀ ζ ∈ M, δ ≤ ‖z - ζ‖) → ‖(M.map (z' - ·)).prod‖ ≤
      (1 + ‖z' - z‖ / δ) ^ M.card * ‖(M.map (z - ·)).prod‖ := by
    intro M
    induction M using Multiset.induction_on with
    | empty => simp
    | cons ζ M ih =>
      intro hM
      rw [Multiset.map_cons, Multiset.map_cons, Multiset.prod_cons, Multiset.prod_cons,
        Multiset.card_cons, norm_mul, norm_mul, pow_succ]
      have h2 := ih fun ξ hξ => hM ξ (Multiset.mem_cons_of_mem hξ)
      have h3 := hM ζ (Multiset.mem_cons_self _ _)
      have h4 : ‖z' - ζ‖ ≤ (1 + ‖z' - z‖ / δ) * ‖z - ζ‖ := by
        have e : z' - ζ = (z' - z) + (z - ζ) := by ring
        have h5 : ‖z' - z‖ ≤ ‖z' - z‖ / δ * ‖z - ζ‖ := by
          calc ‖z' - z‖ = ‖z' - z‖ / δ * δ := by field_simp
            _ ≤ _ := by gcongr
        have h6 := norm_add_le (z' - z) (z - ζ)
        rw [← e] at h6
        linarith
      refine (mul_le_mul h4 h2 (norm_nonneg _) (by positivity)).trans_eq (by ring)
  rw [hs.eval_eq_prod_roots, hs.eval_eq_prod_roots, norm_mul, norm_mul]
  have h2 := key Q.roots h
  have h3 := pow_le_pow_right₀ h1 ((Polynomial.card_roots' Q).trans hQ)
  calc _ ≤ ‖Q.leadingCoeff‖ * ((1 + ‖z' - z‖ / δ) ^ n * ‖(Q.roots.map (z - ·)).prod‖) := by
        gcongr
        exact h2.trans (mul_le_mul_of_nonneg_right h3 (norm_nonneg _))
    _ = _ := by ring

/-- Averaging over the angle: the probability of `F` from the measure of its angles on orbits. -/
private lemma rot_average {ι : Type*} [Fintype ι] {F : Set ((ι → ℝ) × (ι → ℝ))}
    (hF : MeasurableSet F) {B : ℝ}
    (h : ∀ x : (ι → ℝ) × (ι → ℝ), volume {φ : ℝ | φ ∈ Set.Icc 0 (2 * Real.pi) ∧
      ((fun i => x.1 i * Real.cos φ + x.2 i * Real.sin φ,
        fun i => -x.1 i * Real.sin φ + x.2 i * Real.cos φ) : (ι → ℝ) × (ι → ℝ)) ∈ F} ≤
      ENNReal.ofReal (2 * Real.pi * B)) :
    ((stdGauss ι).prod (stdGauss ι)) F ≤ ENNReal.ofReal B := by
  have hprob := rot_prob ι
  set R : ℝ × ((ι → ℝ) × (ι → ℝ)) → (ι → ℝ) × (ι → ℝ) := fun y =>
    (fun i => y.2.1 i * Real.cos y.1 + y.2.2 i * Real.sin y.1,
      fun i => -y.2.1 i * Real.sin y.1 + y.2.2 i * Real.cos y.1) with hR
  have hRc : Continuous R := by
    simp only [hR]
    fun_prop
  have hEm : MeasurableSet (R ⁻¹' F) := hRc.measurable hF
  set μ := (volume : Measure ℝ).restrict (Set.Icc 0 (2 * Real.pi)) with hμ
  set ν := (stdGauss ι).prod (stdGauss ι) with hν
  have h1 : (μ.prod ν) (R ⁻¹' F) = ENNReal.ofReal (2 * Real.pi) * ν F := by
    rw [Measure.prod_apply hEm]
    have h2 : ∀ θ, ν (Prod.mk θ ⁻¹' (R ⁻¹' F)) = ν F := fun θ =>
      (rot_rotation ι θ).measure_preimage hF.nullMeasurableSet
    rw [lintegral_congr h2, lintegral_const, hμ, Measure.restrict_apply_univ, Real.volume_Icc,
      sub_zero, mul_comm]
  have h2 : (μ.prod ν) (R ⁻¹' F) ≤ ENNReal.ofReal (2 * Real.pi * B) := by
    rw [Measure.prod_apply_symm hEm]
    calc _ ≤ ∫⁻ _, ENNReal.ofReal (2 * Real.pi * B) ∂ν := by
          refine lintegral_mono fun x => ?_
          rw [hμ, Measure.restrict_apply (measurable_prodMk_right hEm)]
          refine (measure_mono fun φ hφ => ?_).trans (h x)
          exact ⟨hφ.2, hφ.1⟩
      _ = _ := by rw [lintegral_const, hν, measure_univ, mul_one]
  rw [h1, ENNReal.ofReal_mul (p := 2 * Real.pi) (by positivity)] at h2
  exact (ENNReal.mul_le_mul_iff_right (by simp [Real.pi_pos]) ENNReal.ofReal_ne_top).1 h2

private lemma rot_map_degree {ι R S : Type*} [CommSemiring R] [CommSemiring S] (f : R →+* S)
    (p : MvPolynomial ι R) : (MvPolynomial.map f p).totalDegree ≤ p.totalDegree :=
  Finset.sup_mono (MvPolynomial.support_map_subset f p)

/-- On an orbit the norm at most doubles within the angle `s / (8 m)`, outside probability
`12 m s`: the angles within `s` of the at most `4 m` roots are excluded. -/
private lemma rot_event {ι κ : Type*} [Fintype ι] [Fintype κ] {m : ℕ} (hm : 1 ≤ m) {s : ℝ}
    (hs : 0 < s) (p : κ → MvPolynomial (ι ⊕ ι) ℂ) (hp : ∀ k, (p k).totalDegree ≤ m) :
    ((stdGauss ι).prod (stdGauss ι)) {x | ∃ θ : ℝ, |θ| < s / (8 * m) ∧
      2 * vlen (fun k => MvPolynomial.eval (cvec (Sum.elim x.1 x.2)) (p k)) <
        vlen (fun k => MvPolynomial.eval (cvec (Sum.elim
          (fun i => x.1 i * Real.cos θ + x.2 i * Real.sin θ)
          (fun i => -x.1 i * Real.sin θ + x.2 i * Real.cos θ))) (p k))} ≤
      ENNReal.ofReal (12 * m * s) := by
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  set N : (ι → ℝ) × (ι → ℝ) → ℝ := fun x =>
    vlen (fun k => MvPolynomial.eval (cvec (Sum.elim x.1 x.2)) (p k)) with hN
  set R : ℝ → (ι → ℝ) × (ι → ℝ) → (ι → ℝ) × (ι → ℝ) := fun θ x =>
    (fun i => x.1 i * Real.cos θ + x.2 i * Real.sin θ,
      fun i => -x.1 i * Real.sin θ + x.2 i * Real.cos θ) with hR
  change ((stdGauss ι).prod (stdGauss ι)) {x | ∃ θ : ℝ, |θ| < s / (8 * m) ∧
    2 * N x < N (R θ x)} ≤ _
  have hNc : Continuous N := by
    refine Real.continuous_sqrt.comp <| continuous_finsetSum _ fun k _ =>
      ((MvPolynomial.continuous_eval (p k)).comp ?_).norm.pow 2
    refine continuous_pi fun i => Complex.continuous_ofReal.comp ?_
    cases i <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> fun_prop
  have hRc : ∀ θ, Continuous (R θ) := fun θ => by
    simp only [hR]
    fun_prop
  have hopen : IsOpen {x | ∃ θ : ℝ, |θ| < s / (8 * m) ∧ 2 * N x < N (R θ x)} := by
    have e : {x | ∃ θ : ℝ, |θ| < s / (8 * m) ∧ 2 * N x < N (R θ x)} =
        ⋃ θ : ℝ, ⋃ _ : |θ| < s / (8 * m), {x | 2 * N x < N (R θ x)} := by
      ext x
      simp
    rw [e]
    exact isOpen_iUnion fun θ => isOpen_iUnion fun _ =>
      isOpen_lt (hNc.const_mul 2) (hNc.comp (hRc θ))
  refine rot_average hopen.measurableSet fun x => ?_
  -- the squared norm on the orbit is a polynomial in `e^{iφ}`
  set q : MvPolynomial (ι ⊕ ι) ℂ := ∑ k, p k * MvPolynomial.map (starRingEnd ℂ) (p k) with hq
  have hqdeg : q.totalDegree ≤ 2 * m := MvPolynomial.totalDegree_finsetSum_le fun k _ =>
    (MvPolynomial.totalDegree_mul _ _).trans (by
      have h1 := hp k
      have h2 : (MvPolynomial.map (starRingEnd ℂ) (p k)).totalDegree ≤ (p k).totalDegree :=
        rot_map_degree _ _
      omega)
  have hqe : ∀ v : ι ⊕ ι → ℝ, MvPolynomial.eval (cvec v) q =
      ((vlen (fun k => MvPolynomial.eval (cvec v) (p k)) ^ 2 : ℝ) : ℂ) := by
    intro v
    rw [rot_vlen_sq, hq, map_sum]
    push_cast
    refine Finset.sum_congr rfl fun k _ => ?_
    have h1 : MvPolynomial.eval (cvec v) (MvPolynomial.map (starRingEnd ℂ) (p k)) =
        starRingEnd ℂ (MvPolynomial.eval (cvec v) (p k)) := by
      rw [MvPolynomial.eval_map, ← MvPolynomial.eval₂_id, MvPolynomial.hom_eval₂]
      congr 1
      funext i
      simp [cvec]
    rw [map_mul, h1, Complex.mul_conj']
  obtain ⟨Q, hQdeg, hQ⟩ := rot_trig q hqdeg (cvec (Sum.elim x.1 x.2)) (cvec (Sum.elim x.2 (-x.1)))
  have hQN : ∀ φ : ℝ, ‖Q.eval (Complex.exp (φ * Complex.I))‖ = N (R φ x) ^ 2 := by
    intro φ
    have h1 : (Complex.exp (φ * Complex.I) + (Complex.exp (φ * Complex.I))⁻¹) / 2 =
        Complex.cos φ := by
      rw [Complex.cos, ← Complex.exp_neg, neg_mul]
    have h2 : (Complex.exp (φ * Complex.I) - (Complex.exp (φ * Complex.I))⁻¹) / (2 * Complex.I) =
        Complex.sin φ := by
      rw [Complex.sin, ← Complex.exp_neg, neg_mul]
      field_simp
      rw [Complex.I_sq]
      ring
    rw [hQ _ (Complex.exp_ne_zero _), h1, h2, norm_mul, norm_pow, Complex.norm_exp_ofReal_mul_I,
      one_pow, one_mul]
    have h3 : (fun i => cvec (Sum.elim x.1 x.2) i * Complex.cos φ +
        cvec (Sum.elim x.2 (-x.1)) i * Complex.sin φ) = cvec (Sum.elim (R φ x).1 (R φ x).2) := by
      funext i
      cases i <;> simp [cvec, hR]
      ring
    rw [h3, hqe, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
  have hRR : ∀ θ φ, R θ (R φ x) = R (θ + φ) x := by
    intro θ φ
    simp only [hR, Real.cos_add, Real.sin_add]
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;> simp only <;> ring
  have hsub : {φ : ℝ | φ ∈ Set.Icc 0 (2 * Real.pi) ∧
      R φ x ∈ {x | ∃ θ : ℝ, |θ| < s / (8 * m) ∧ 2 * N x < N (R θ x)}} ⊆
      ⋃ ζ ∈ Q.roots.toFinset,
        {φ : ℝ | φ ∈ Set.Icc 0 (2 * Real.pi) ∧ ‖Complex.exp (φ * Complex.I) - ζ‖ < s} := by
    rintro φ ⟨hφ, θ, hθ, hlt⟩
    by_contra hcon
    have hfar : ∀ ζ ∈ Q.roots, s ≤ ‖Complex.exp (φ * Complex.I) - ζ‖ := by
      intro ζ hζ
      by_contra h1
      exact hcon (Set.mem_biUnion (Multiset.mem_toFinset.2 hζ) ⟨hφ, not_le.1 h1⟩)
    have h1 := rot_roots Q hQdeg _ (Complex.exp ((θ + φ : ℝ) * Complex.I)) hs hfar
    rw [hQN, hQN, ← hRR] at h1
    have h2 : ‖Complex.exp ((θ + φ : ℝ) * Complex.I) - Complex.exp (φ * Complex.I)‖ ≤ |θ| := by
      have e : Complex.exp ((θ + φ : ℝ) * Complex.I) - Complex.exp (φ * Complex.I) =
          Complex.exp (φ * Complex.I) * (Complex.exp (Complex.I * θ) - 1) := by
        rw [mul_sub, ← Complex.exp_add, mul_one]
        push_cast
        ring_nf
      rw [e, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
      exact Real.norm_exp_I_mul_ofReal_sub_one_le
    have h3 : (1 + ‖Complex.exp ((θ + φ : ℝ) * Complex.I) - Complex.exp (φ * Complex.I)‖ / s) ^
        (2 * (2 * m)) ≤ 3 := by
      set d := ‖Complex.exp ((θ + φ : ℝ) * Complex.I) - Complex.exp (φ * Complex.I)‖
      have h4 : 1 + d / s ≤ Real.exp (d / s) := by linarith [Real.add_one_le_exp (d / s)]
      refine (pow_le_pow_left₀ (by positivity) h4 _).trans ?_
      rw [← Real.exp_natCast_mul]
      refine (Real.exp_le_exp.2 ?_).trans Real.exp_one_lt_three.le
      have h5 : d * (8 * m) < s := by
        rw [← lt_div_iff₀ (by positivity)]
        exact h2.trans_lt hθ
      push_cast
      rw [mul_div_assoc', div_le_one hs]
      nlinarith [norm_nonneg (Complex.exp ((θ + φ : ℝ) * Complex.I) -
        Complex.exp (φ * Complex.I))]
    have h4 : 0 ≤ N (R φ x) := rot_vlen_nonneg _
    have h5 := mul_le_mul_of_nonneg_right h3 (sq_nonneg (N (R φ x)))
    nlinarith
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ?_)
  refine (Finset.sum_le_sum fun ζ _ => rot_arc ζ hs).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : (Q.roots.toFinset.card : ℝ) ≤ 4 * m := by
    have := (Multiset.toFinset_card_le Q.roots).trans ((Polynomial.card_roots' Q).trans hQdeg)
    exact_mod_cast this.trans_eq (by ring)
  calc (Q.roots.toFinset.card : ℝ) * (6 * Real.pi * s) ≤ 4 * m * (6 * Real.pi * s) := by
        gcongr
    _ = _ := by ring

/-- The first step of the proof of (29.6) [eq:P31] on pairs, with explicit constants. -/
private lemma rot_orbit {ι κ : Type*} [Fintype ι] [Fintype κ] {m : ℕ} (hm : 1 ≤ m) {s : ℝ}
    (hs : 0 < s) (hs1 : s ≤ 1) (p : κ → MvPolynomial (ι ⊕ ι) ℂ)
    (hp : ∀ k, (p k).totalDegree ≤ m) :
    ((stdGauss ι).prod (stdGauss ι)) {x | ∃ z : ℂ, 8192 * m ^ 2 * ‖z‖ ≤ s ∧
      8192 * m ^ 2 * ‖z‖ / s *
          vlen (fun k => MvPolynomial.eval (cvec (Sum.elim x.1 x.2)) (p k)) <
        vlen (fun k => MvPolynomial.eval (fun i => cvec (Sum.elim x.1 x.2) i * Complex.cos z +
            cvec (Sum.elim x.2 (-x.1)) i * Complex.sin z) (p k) -
          MvPolynomial.eval (cvec (Sum.elim x.1 x.2)) (p k))} ≤ ENNReal.ofReal (12 * m * s) := by
  refine (measure_mono ?_).trans (rot_event hm hs p hp)
  rintro x ⟨z, hz, hlt⟩
  by_contra hcon
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  have h1 := rot_extend hm p hp (cvec (Sum.elim x.1 x.2)) (cvec (Sum.elim x.2 (-x.1)))
    (ρ := s / (8 * m)) (by positivity) (by
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith) (fun θ hθ => by
      by_contra h2
      refine hcon ⟨θ, hθ, (not_le.1 h2).trans_eq ?_⟩
      congr 1
      funext k
      congr 2
      funext i
      cases i <;> simp [cvec]
      ring) z (by
      rw [le_div_iff₀ (by positivity)]
      linarith)
  refine absurd hlt (not_lt.2 (h1.trans_eq ?_))
  congr 1
  field_simp
  ring

/-- The first rotation for a polynomial map, with explicit constants. -/
private lemma rot_orbit_map {ι κ : Type*} [Fintype ι] [Fintype κ] {m : ℕ} (hm : 1 ≤ m) {s : ℝ}
    (hs : 0 < s) (hs1 : s ≤ 1) (P : (ι → ℂ) → κ → ℂ) (hP : PolyMap m P) :
    ((stdGauss ι).prod (stdGauss ι)) {q | ∃ z : ℂ, 8192 * m ^ 2 * ‖z‖ ≤ s ∧
      8192 * m ^ 2 * ‖z‖ / s * vlen (P (cvec q.1)) <
        vlen (P (orbitPt q.1 0 q.2 0 z 0) - P (cvec q.1))} ≤ ENNReal.ofReal (12 * m * s) := by
  obtain ⟨p, hdeg, hp⟩ := hP
  have h1 := rot_orbit hm hs hs1 (fun k => MvPolynomial.rename Sum.inl (p k)) fun k =>
    (MvPolynomial.totalDegree_rename_le _ _).trans (hdeg k)
  refine le_trans (measure_mono ?_) h1
  rintro q ⟨z, hz, hlt⟩
  refine ⟨z, hz, ?_⟩
  simp only [MvPolynomial.eval_rename]
  convert hlt using 3
  · funext k
    rw [hp]
    rfl
  · rw [Pi.sub_apply, hp, hp]
    congr 3
    funext i
    simp [orbitPt, cvec]

/-! ### Conditional tails, complex rotations and displacements -/

/-- Markov and Fubini: the retained first coordinates of an exceptional set of pairs. -/
private lemma rot_slice {ι : Type*} [Fintype ι] {F : Set ((ι → ℝ) × (ι → ℝ))} {ε : ℝ}
    (hF : ((stdGauss ι).prod (stdGauss ι)) F ≤ ENNReal.ofReal ε) :
    ∃ Ret : Set (ι → ℝ), MeasurableSet Ret ∧ stdGauss ι Retᶜ ≤ ENNReal.ofReal (32 * ε) ∧
      ∀ X ∈ Ret, stdGauss ι {W | (X, W) ∈ F} ≤ 1 / 32 := by
  have hprob := rot_prob ι
  set μ := stdGauss ι with hμ
  set T := toMeasurable (μ.prod μ) F with hT
  have hTm : MeasurableSet T := measurableSet_toMeasurable _ _
  have hg : Measurable fun X => μ (Prod.mk X ⁻¹' T) := measurable_measure_prodMk_left hTm
  refine ⟨{X | μ (Prod.mk X ⁻¹' T) ≤ 1 / 32}, hg measurableSet_Iic, ?_, fun X hX => ?_⟩
  · have h1 : {X | μ (Prod.mk X ⁻¹' T) ≤ 1 / 32}ᶜ ⊆ {X | 1 / 32 ≤ μ (Prod.mk X ⁻¹' T)} :=
      fun X hX => (not_le.1 (show ¬ μ (Prod.mk X ⁻¹' T) ≤ 1 / 32 from hX)).le
    have h2 := meas_ge_le_lintegral_div (μ := μ) hg.aemeasurable (ε := 1 / 32) (by simp) (by simp)
    rw [← Measure.prod_apply hTm, hT, measure_toMeasurable] at h2
    refine (measure_mono h1).trans (h2.trans ?_)
    rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat, ENNReal.div_eq_inv_mul, one_div,
      inv_inv]
    gcongr
  · refine le_trans (measure_mono fun W hW => ?_) (show μ (Prod.mk X ⁻¹' T) ≤ 1 / 32 from hX)
    exact subset_toMeasurable (μ.prod μ) F hW

/-- Chebyshev's inequality at four times the second norm. -/
private lemma rot_markov {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {f : Ω → ℝ}
    (hf : Measurable f) {M : ℝ} (hM : 0 ≤ M)
    (h : ∫⁻ x, ENNReal.ofReal (f x ^ 2) ∂μ ≤ ENNReal.ofReal (M ^ 2)) :
    μ {x | 4 * M < f x} ≤ 1 / 16 := by
  have hm : Measurable fun x => ENNReal.ofReal (f x ^ 2) := (hf.pow_const 2).ennreal_ofReal
  rcases hM.eq_or_lt with h0 | h0
  · subst h0
    rw [sq, zero_mul, ENNReal.ofReal_zero, nonpos_iff_eq_zero, lintegral_eq_zero_iff hm] at h
    refine (le_of_eq ?_).trans zero_le
    refine measure_mono_null (fun x hx => ?_) (ae_iff.1 h)
    rw [Set.mem_ofPred_eq, mul_zero] at hx
    rw [Set.mem_ofPred_eq, Pi.zero_apply, ENNReal.ofReal_eq_zero, not_le]
    positivity
  · have h1 := meas_ge_le_lintegral_div (μ := μ) hm.aemeasurable (ε := ENNReal.ofReal (16 * M ^ 2))
      (by rw [Ne, ENNReal.ofReal_eq_zero, not_le]; positivity) ENNReal.ofReal_ne_top
    refine (measure_mono fun x hx => ?_).trans (h1.trans ((ENNReal.div_le_div_right h _).trans ?_))
    · refine ENNReal.ofReal_le_ofReal ?_
      have hx' : 4 * M < f x := hx
      nlinarith
    · rw [← ENNReal.ofReal_div_of_pos (by positivity)]
      refine (le_of_eq ?_)
      rw [show M ^ 2 / (16 * M ^ 2) = 1 / 16 by field_simp, ENNReal.ofReal_div_of_pos (by norm_num),
        ENNReal.ofReal_one, ENNReal.ofReal_ofNat]

/-- The rotated first coordinate has the standard law. -/
private lemma rot_marginal {ι : Type*} [Fintype ι] (θ : ℝ) {S : Set (ι → ℝ)}
    (hS : MeasurableSet S) : ((stdGauss ι).prod (stdGauss ι))
      {x | (fun i => x.1 i * Real.cos θ + x.2 i * Real.sin θ) ∈ S} = stdGauss ι S := by
  have hprob := rot_prob ι
  have h1 := (rot_rotation ι θ).measure_preimage (hS.prod MeasurableSet.univ).nullMeasurableSet
  rw [Measure.prod_prod, measure_univ, mul_one] at h1
  rw [← h1]
  congr 1
  ext x
  simp

private lemma rot_exp_cos (θ : ℝ) :
    (Complex.exp (θ * Complex.I) + (Complex.exp (θ * Complex.I))⁻¹) / 2 = Complex.cos θ := by
  rw [Complex.cos, ← Complex.exp_neg, neg_mul]

private lemma rot_exp_sin (θ : ℝ) :
    (Complex.exp (θ * Complex.I) - (Complex.exp (θ * Complex.I))⁻¹) / (2 * Complex.I) =
      Complex.sin θ := by
  rw [Complex.sin, ← Complex.exp_neg, neg_mul]
  field_simp
  rw [Complex.I_sq]
  ring

private lemma rot_meas {ι κ : Type*} [Fintype κ] (p : κ → MvPolynomial ι ℂ) :
    Continuous fun W : ι → ℝ => vlen (fun k => MvPolynomial.eval (cvec W) (p k)) :=
  Real.continuous_sqrt.comp <| continuous_finsetSum _ fun k _ =>
    ((MvPolynomial.continuous_eval (p k)).comp
      (continuous_pi fun i => Complex.continuous_ofReal.comp (continuous_apply i))).norm.pow 2

/-- The bound of a polynomial of degree `j` at complex rotations of a fresh pair: by interpolation
from `2 j + 1` real angles. -/
private lemma rot_nodes {K : ℝ} (hK : ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (j : ℕ),
      1 ≤ j → ∀ P : (ι → ℂ) → κ → ℂ, PolyMap j P → ∀ t : ℝ, 0 ≤ t → polyTail P t ≤ 1 / 8 →
      ∀ l : ℕ, polyTail P (K ^ (j * l) * t) ≤ ENNReal.ofReal ((1 / 4) ^ (2 ^ l) / 2))
    {ι κ : Type} [Fintype ι] [Fintype κ] {j : ℕ} (hj : 1 ≤ j) (l₀ : ℕ)
    (p : κ → MvPolynomial ι ℂ) (hp : ∀ k, (p k).totalDegree ≤ j) {M : ℝ} (hM : 0 ≤ M)
    (h : ∫⁻ W, ENNReal.ofReal (∑ k, ‖MvPolynomial.eval (cvec W) (p k)‖ ^ 2) ∂stdGauss ι ≤
      ENNReal.ofReal (M ^ 2)) :
    ∃ E : Set ((ι → ℝ) × (ι → ℝ)), ((stdGauss ι).prod (stdGauss ι)) E ≤
        ENNReal.ofReal ((2 * j + 1) * ((1 / 4) ^ (2 ^ l₀) / 2)) ∧
      ∀ x ∉ E, ∀ ζ : ℂ, ζ ≠ 0 → ‖ζ‖ ≤ 2 → ‖ζ⁻¹‖ ≤ 2 →
        vlen (fun k => MvPolynomial.eval (fun i => cvec x.1 i * ((ζ + ζ⁻¹) / 2) +
          cvec x.2 i * ((ζ - ζ⁻¹) / (2 * Complex.I))) (p k)) ≤
        (2 * j + 1) * 8 ^ j * (K ^ (j * l₀) * (4 * M)) := by
  set T := K ^ (j * l₀) * (4 * M) with hT
  set S : Set (ι → ℝ) := {W | T < vlen (fun k => MvPolynomial.eval (cvec W) (p k))} with hS
  have hSm : MeasurableSet S := (isOpen_lt continuous_const (rot_meas p)).measurableSet
  have hSν : stdGauss ι S ≤ ENNReal.ofReal ((1 / 4) ^ (2 ^ l₀) / 2) := by
    refine hK ι κ j hj (fun X k => MvPolynomial.eval X (p k)) ⟨p, hp, fun _ _ => rfl⟩ (4 * M)
      (by positivity) ?_ l₀
    refine (rot_markov (stdGauss ι) (rot_meas p).measurable hM
      ?_).trans ?_
    · simpa only [rot_vlen_sq] using h
    · rw [one_div, one_div]
      exact ENNReal.inv_le_inv.2 (by norm_num)
  have hnr : (0 : ℝ) < ((2 * j + 1 : ℕ) : ℝ) := by positivity
  refine ⟨⋃ a ∈ Finset.range (2 * j + 1), {x | (fun i =>
    x.1 i * Real.cos (2 * Real.pi * a / (2 * j + 1 : ℕ)) +
      x.2 i * Real.sin (2 * Real.pi * a / (2 * j + 1 : ℕ))) ∈ S}, ?_, fun x hx ζ hζ hζ1 hζ2 => ?_⟩
  · refine (measure_biUnion_finset_le _ _).trans ?_
    simp_rw [rot_marginal _ hSm]
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_natCast]
    push_cast
    gcongr
  choose Q hQdeg hQ using fun k => rot_trig (p k) (hp k) (cvec x.1) (cvec x.2)
  have hcoeff := fun l hl => rot_coeff (n := 2 * j + 1) (by omega) Q
    (fun k => Nat.lt_succ_of_le (hQdeg k)) (t := T) (fun a ha => by
      have h1 : (fun i => x.1 i * Real.cos (2 * Real.pi * a / (2 * j + 1 : ℕ)) +
          x.2 i * Real.sin (2 * Real.pi * a / (2 * j + 1 : ℕ))) ∉ S := fun h1 =>
        hx (Set.mem_biUnion (Finset.mem_coe.2 (Finset.mem_range.2 ha)) h1)
      refine le_trans (le_of_eq ?_) (not_lt.1 h1)
      set θ : ℝ := 2 * Real.pi * a / (2 * j + 1 : ℕ)
      simp_rw [hQ _ _ (Complex.exp_ne_zero _), rot_exp_cos, rot_exp_sin]
      rw [rot_vlen_smul, norm_pow, Complex.norm_exp_ofReal_mul_I, one_pow, one_mul]
      congr 1
      funext k
      congr 2
      funext i
      simp [cvec]) l hl
  have hT0 : 0 ≤ T := (rot_vlen_nonneg _).trans (hcoeff 0 (by omega))
  refine rot_vlen_le fun c hc => ?_
  have h1 : ∀ k, MvPolynomial.eval (fun i => cvec x.1 i * ((ζ + ζ⁻¹) / 2) +
      cvec x.2 i * ((ζ - ζ⁻¹) / (2 * Complex.I))) (p k) =
      ζ⁻¹ ^ j * ∑ l ∈ Finset.range (2 * j + 1), (Q k).coeff l * ζ ^ l := by
    intro k
    rw [← Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (hQdeg k)), hQ k ζ hζ, inv_pow,
      inv_mul_cancel_left₀ (pow_ne_zero _ hζ)]
  have h2 : ∑ k, c k * MvPolynomial.eval (fun i => cvec x.1 i * ((ζ + ζ⁻¹) / 2) +
      cvec x.2 i * ((ζ - ζ⁻¹) / (2 * Complex.I))) (p k) =
      ζ⁻¹ ^ j * ∑ l ∈ Finset.range (2 * j + 1), ζ ^ l * ∑ k, c k * (Q k).coeff l := by
    simp_rw [h1, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun k _ => by ring
  rw [h2, norm_mul, norm_pow]
  have h3 : ‖∑ l ∈ Finset.range (2 * j + 1), ζ ^ l * ∑ k, c k * (Q k).coeff l‖ ≤
      (2 * j + 1) * (2 ^ (2 * j) * T) := by
    refine (norm_sum_le_of_le _ (f := fun l => ζ ^ l * ∑ k, c k * (Q k).coeff l)
      (n := fun _ => 2 ^ (2 * j) * T) fun l hl => ?_).trans_eq (by simp)
    have hl' := Finset.mem_range.1 hl
    rw [norm_mul, norm_pow]
    refine mul_le_mul ?_ ((hc _).trans (hcoeff l hl')) (norm_nonneg _) (by positivity)
    exact (pow_le_pow_left₀ (norm_nonneg _) hζ1 _).trans
      (pow_le_pow_right₀ one_le_two (by omega))
  calc _ ≤ 2 ^ j * ((2 * j + 1) * (2 ^ (2 * j) * T)) :=
        mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hζ2 _) h3 (norm_nonneg _) (by positivity)
    _ = _ := by
        rw [pow_mul, show (8 : ℝ) = 2 * 2 ^ 2 by norm_num, mul_pow]
        ring

private lemma rot_cs {ι κ : Type*} [Fintype ι] [Fintype κ] (w : ι → ℂ) (D : ι × κ → ℂ) :
    vlen (fun k => ∑ i, w i * D (i, k)) ≤ vlen w * vlen D := by
  refine Real.sqrt_le_iff.2 ⟨mul_nonneg (rot_vlen_nonneg _) (rot_vlen_nonneg _), ?_⟩
  rw [mul_pow, rot_vlen_sq w, rot_vlen_sq D, Fintype.sum_prod_type_right, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  simp_rw [norm_mul]
  exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _

/-- The bound at complex rotations of a fresh pair with a displacement of bounded norm, by
induction on the degree. -/
private lemma rot_shift {K : ℝ} (hK1 : 1 ≤ K) (hK : ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (j : ℕ),
      1 ≤ j → ∀ P : (ι → ℂ) → κ → ℂ, PolyMap j P → ∀ t : ℝ, 0 ≤ t → polyTail P t ≤ 1 / 8 →
      ∀ l : ℕ, polyTail P (K ^ (j * l) * t) ≤ ENNReal.ofReal ((1 / 4) ^ (2 ^ l) / 2))
    {ι : Type} [Fintype ι] {j : ℕ} (hj : 1 ≤ j) (l₀ : ℕ) :
    ∀ l ≤ j, ∀ (κ : Type) [Fintype κ] (p : κ → MvPolynomial ι ℂ),
    (∀ k, (p k).totalDegree ≤ l) → ∀ M : ℝ, 0 ≤ M →
    ∫⁻ W, ENNReal.ofReal (∑ k, ‖MvPolynomial.eval (cvec W) (p k)‖ ^ 2) ∂stdGauss ι ≤
      ENNReal.ofReal (M ^ 2) →
    ∃ E : Set ((ι → ℝ) × (ι → ℝ)), ((stdGauss ι).prod (stdGauss ι)) E ≤
        ENNReal.ofReal ((l + 1) * ((2 * j + 1) * ((1 / 4) ^ (2 ^ l₀) / 2))) ∧
      ∀ x ∉ E, ∀ ζ : ℂ, ζ ≠ 0 → ‖ζ‖ ≤ 2 → ‖ζ⁻¹‖ ≤ 2 → ∀ w : ι → ℂ, vlen w ≤ 20 →
        vlen (fun k => MvPolynomial.eval (fun i => cvec x.1 i * ((ζ + ζ⁻¹) / 2) +
          cvec x.2 i * ((ζ - ζ⁻¹) / (2 * Complex.I)) + w i) (p k)) ≤
        (2 * j + 1) * 8 ^ j * (K ^ (j * l₀) * (4 * M)) * (21 * j) ^ l := by
  have hjr : (1 : ℝ) ≤ j := by exact_mod_cast hj
  intro l
  induction l with
  | zero =>
    intro _ κ _ p hp M hM h
    obtain ⟨E, h1, h2⟩ := rot_nodes hK hj l₀ p (fun k => (hp k).trans (Nat.zero_le _)) hM h
    refine ⟨E, h1.trans_eq (by simp), fun x hx ζ hζ hζ1 hζ2 w _ => ?_⟩
    refine le_trans (le_of_eq ?_) ((h2 x hx ζ hζ hζ1 hζ2).trans_eq (by simp))
    congr 1
    funext k
    rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C.1 (Nat.le_zero.1 (hp k)), MvPolynomial.eval_C,
      MvPolynomial.eval_C]
  | succ l ih =>
    intro hl κ _ p hp M hM h
    have hpj : ∀ k, (p k).totalDegree ≤ j := fun k => (hp k).trans hl
    obtain ⟨E, h1, h2⟩ := rot_nodes hK hj l₀ p hpj hM h
    obtain ⟨E', h3, h4⟩ := ih (by omega) (ι × κ) (fun a => MvPolynomial.pderiv a.1 (p a.2))
      (fun a => rot_pderiv_degree _ (hp a.2) a.1) (j * M) (by positivity) (by
        simp_rw [Fintype.sum_prod_type]
        refine (poly_deriv_moment ι κ j p hpj).trans ((mul_le_mul_right h _).trans ?_)
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _))
    refine ⟨E ∪ E', ?_, fun x hx ζ hζ hζ1 hζ2 w hw => ?_⟩
    · refine (measure_union_le _ _).trans ((add_le_add h1 h3).trans_eq ?_)
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      push_cast
      ring
    have h5 := h2 x (fun h => hx (Or.inl h)) ζ hζ hζ1 hζ2
    have h6 := h4 x (fun h => hx (Or.inr h)) ζ hζ hζ1 hζ2
    set Y : ι → ℂ := fun i => cvec x.1 i * ((ζ + ζ⁻¹) / 2) +
      cvec x.2 i * ((ζ - ζ⁻¹) / (2 * Complex.I)) with hY
    set H : ℝ := (2 * j + 1) * 8 ^ j * (K ^ (j * l₀) * (4 * M)) with hH
    have hK0 : 0 ≤ K := zero_le_one.trans hK1
    have hH0 : 0 ≤ H := by positivity
    have h7 : vlen (fun k => MvPolynomial.eval (fun i => Y i + w i) (p k) -
        MvPolynomial.eval Y (p k)) ≤ 20 * (H * j * (21 * j) ^ l) := by
      refine rot_vlen_le fun c hc => ?_
      set g : ℝ → ℂ := fun τ => ∑ k, c k * MvPolynomial.eval (fun i => Y i + τ * w i) (p k) with hg
      have hd : ∀ τ : ℝ, HasDerivAt g (∑ k, c k * ∑ i, w i *
          MvPolynomial.eval (fun i => Y i + τ * w i) (MvPolynomial.pderiv i (p k))) τ := by
        intro τ
        refine HasDerivAt.fun_sum fun k _ => HasDerivAt.const_mul _ ?_
        refine rot_chain (p k) (fun (τ : ℝ) i => Y i + τ * w i) w τ fun i => ?_
        simpa using ((Complex.ofRealCLM.hasDerivAt (x := τ)).mul_const (w i)).const_add (Y i)
      have hb := norm_image_sub_le_of_norm_deriv_le_segment_01'
        (fun τ _ => (hd τ).hasDerivWithinAt) (C := 20 * (H * j * (21 * j) ^ l)) fun τ hτ => by
          refine (hc _).trans ((rot_cs w fun a => MvPolynomial.eval (fun i => Y i + τ * w i)
            (MvPolynomial.pderiv a.1 (p a.2))).trans ?_)
          have h8 := h6 (fun i => τ * w i) (by
            rw [rot_vlen_smul, Complex.norm_real, Real.norm_of_nonneg hτ.1]
            nlinarith [rot_vlen_nonneg w, hτ.2])
          refine mul_le_mul hw (h8.trans_eq ?_) (rot_vlen_nonneg _) (by norm_num)
          rw [hH]
          ring
      have e : g 1 - g 0 = ∑ k, c k * (MvPolynomial.eval (fun i => Y i + w i) (p k) -
          MvPolynomial.eval Y (p k)) := by
        simp [hg, mul_sub, Finset.sum_sub_distrib]
      rwa [e] at hb
    have h8 := rot_vlen_add (fun k => MvPolynomial.eval Y (p k))
      (fun k => MvPolynomial.eval (fun i => Y i + w i) (p k) - MvPolynomial.eval Y (p k))
    have e : ((fun k => MvPolynomial.eval Y (p k)) + fun k =>
        MvPolynomial.eval (fun i => Y i + w i) (p k) - MvPolynomial.eval Y (p k)) =
        fun k => MvPolynomial.eval (fun i => Y i + w i) (p k) := by
      funext k
      simp
    rw [e] at h8
    refine h8.trans ((add_le_add h5 h7).trans ?_)
    have h9 : (1 : ℝ) ≤ j * (21 * j) ^ l :=
      one_le_mul_of_one_le_of_one_le hjr (one_le_pow₀ (by linarith))
    have h10 := mul_le_mul_of_nonneg_left h9 hH0
    rw [pow_succ]
    linarith

/-! ### The circle `|z| = R` and the maximum principle -/

/-- `t = tan (z / 2)` for small complex `t`. -/
private lemma rot_tan {t : ℂ} (ht : ‖t‖ ≤ 1 / 5) : ∃ z : ℂ, ‖z‖ ≤ 5 * ‖t‖ ∧
    1 - t ^ 2 = Complex.cos z * (1 + t ^ 2) ∧ 2 * t = Complex.sin z * (1 + t ^ 2) := by
  have hI : ‖Complex.I * t‖ = ‖t‖ := by rw [norm_mul, Complex.norm_I, one_mul]
  have h0 := norm_nonneg t
  have hd : 4 / 5 ≤ ‖1 - Complex.I * t‖ := by
    have h1 := norm_sub_norm_le (1 : ℂ) (Complex.I * t)
    rw [norm_one, hI] at h1
    linarith
  have hd' : 4 / 5 ≤ ‖1 + Complex.I * t‖ := by
    have h1 := norm_sub_norm_le (1 : ℂ) (-(Complex.I * t))
    rw [norm_one, norm_neg, hI, sub_neg_eq_add] at h1
    linarith
  have hm0 : 1 - Complex.I * t ≠ 0 := norm_pos_iff.1 (by linarith)
  have hp0 : 1 + Complex.I * t ≠ 0 := norm_pos_iff.1 (by linarith)
  set w := 2 * (Complex.I * t) / (1 - Complex.I * t) with hw
  have hw1 : ‖w‖ ≤ 5 / 2 * ‖t‖ := by
    rw [hw, norm_div, norm_mul, hI, Complex.norm_ofNat, div_le_iff₀ (by linarith)]
    nlinarith
  have h1w : 1 + w = (1 + Complex.I * t) / (1 - Complex.I * t) := by
    rw [hw]
    field_simp
    ring
  have hlog := Complex.norm_log_one_add_half_le_self (z := w) (by linarith)
  have hexp : Complex.exp (Complex.log (1 + w)) = 1 + w := by
    refine Complex.exp_log ?_
    rw [h1w]
    exact div_ne_zero hp0 hm0
  have he1 : Complex.exp (-Complex.I * Complex.log (1 + w) * Complex.I) =
      (1 + Complex.I * t) / (1 - Complex.I * t) := by
    rw [show -Complex.I * Complex.log (1 + w) * Complex.I =
      -(Complex.I * Complex.I) * Complex.log (1 + w) by ring, Complex.I_mul_I, neg_neg, one_mul,
      hexp, h1w]
  have he2 : Complex.exp (-(-Complex.I * Complex.log (1 + w)) * Complex.I) =
      (1 - Complex.I * t) / (1 + Complex.I * t) := by
    rw [neg_mul, Complex.exp_neg, he1, inv_div]
  have h1t : (1 - Complex.I * t) * (1 + Complex.I * t) = 1 + t ^ 2 := by
    linear_combination -t ^ 2 * Complex.I_sq
  have ht0 : 1 + t ^ 2 ≠ 0 := h1t ▸ mul_ne_zero hm0 hp0
  refine ⟨-Complex.I * Complex.log (1 + w), ?_, ?_, ?_⟩
  · rw [norm_mul, norm_neg, Complex.norm_I, one_mul]
    linarith
  · have e : Complex.cos (-Complex.I * Complex.log (1 + w)) = (1 - t ^ 2) / (1 + t ^ 2) := by
      rw [Complex.cos, he1, he2, div_add_div _ _ hm0 hp0, h1t, div_div, div_eq_div_iff
        (mul_ne_zero ht0 two_ne_zero) ht0]
      linear_combination 2 * t ^ 2 * (1 + t ^ 2) * Complex.I_sq
    rw [e, div_mul_cancel₀ _ ht0]
  · have e : Complex.sin (-Complex.I * Complex.log (1 + w)) = 2 * t / (1 + t ^ 2) := by
      rw [Complex.sin, he1, he2, div_sub_div _ _ hp0 hm0,
        mul_comm (1 + Complex.I * t) (1 - Complex.I * t), h1t, div_mul_eq_mul_div,
        div_div, div_eq_div_iff (mul_ne_zero ht0 two_ne_zero) ht0]
      linear_combination -4 * t * (1 + t ^ 2) * Complex.I_sq
    rw [e, div_mul_cancel₀ _ ht0]

/-- The coefficients `A_j` at a good direction, by Cauchy's bound. -/
private lemma rot_cauchy {ι κ : Type*} [Fintype κ] {m : ℕ}
    (p : κ → MvPolynomial ι ℂ) (X W : ι → ℂ) (G : κ → Polynomial (MvPolynomial ι ℂ))
    (hGdeg : ∀ k, (G k).natDegree ≤ 2 * m)
    (hG : ∀ k (Y : ι → ℂ) (t c σ : ℂ), 1 - t ^ 2 = c * (1 + t ^ 2) →
      2 * t = σ * (1 + t ^ 2) → ((G k).map (MvPolynomial.eval Y)).eval t =
        (1 + t ^ 2) ^ m * MvPolynomial.eval (fun i => X i * c + Y i * σ) (p k))
    {r a : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (hmr : m * r ≤ 1)
    (h : ∀ z : ℂ, ‖z‖ ≤ r → vlen (fun k => MvPolynomial.eval
      (fun i => X i * Complex.cos z + W i * Complex.sin z) (p k)) ≤ 2 * a) (j : ℕ)
    (hj : j ≤ 2 * m) :
    vlen (fun k => MvPolynomial.eval W ((G k).coeff j)) ≤ 4 * a * (5 / r) ^ j := by
  have ha : 0 ≤ 2 * a := (rot_vlen_nonneg _).trans (h 0 (by simpa using hr.le))
  set ρ : ℂ := ((r / 5 : ℝ) : ℂ) with hρ
  have hρn : ‖ρ‖ = r / 5 := by rw [hρ, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  set Q : κ → Polynomial ℂ := fun k =>
    ((G k).map (MvPolynomial.eval W)).comp (Polynomial.C ρ * Polynomial.X) with hQ
  have hQdeg : ∀ k, (Q k).natDegree < 2 * m + 1 := fun k => by
    refine Nat.lt_succ_of_le (Polynomial.natDegree_comp_le.trans ?_)
    refine (Nat.mul_le_mul (Polynomial.natDegree_map_le.trans (hGdeg k))
      ((Polynomial.natDegree_C_mul_le ρ _).trans Polynomial.natDegree_X_le)).trans (by simp)
  have h1 := rot_coeff (by omega) Q hQdeg (t := 4 * a) (fun b hb => by
    set ζ := Complex.exp ((2 * Real.pi * b / (2 * m + 1 : ℕ) : ℝ) * Complex.I) with hζ
    have hζn : ‖ρ * ζ‖ = r / 5 := by
      rw [norm_mul, hρn, hζ, Complex.norm_exp_ofReal_mul_I, mul_one]
    obtain ⟨z, hz, hz1, hz2⟩ := rot_tan (t := ρ * ζ) (by rw [hζn]; linarith)
    have e : (fun k => (Q k).eval ζ) = fun k => (1 + (ρ * ζ) ^ 2) ^ m * MvPolynomial.eval
        (fun i => X i * Complex.cos z + W i * Complex.sin z) (p k) := by
      funext k
      rw [← hG k W _ _ _ hz1 hz2]
      simp [hQ]
    rw [e, rot_vlen_smul, norm_pow]
    have h2 : ‖(1 + (ρ * ζ) ^ 2) - 1‖ ≤ (r / 5) ^ 2 := by
      rw [add_sub_cancel_left, norm_pow, hζn]
    have h3 := rot_pow_sub (m := m) h2 (by nlinarith)
    have h4 : ‖1 + (ρ * ζ) ^ 2‖ ^ m ≤ 2 := by
      rw [← norm_pow]
      calc ‖(1 + (ρ * ζ) ^ 2) ^ m‖ = ‖1 + ((1 + (ρ * ζ) ^ 2) ^ m - 1)‖ := by ring_nf
        _ ≤ 1 + 2 * (m * (r / 5) ^ 2) := (norm_add_le _ _).trans (by simpa using h3)
        _ ≤ 2 := by nlinarith
    calc _ ≤ 2 * (2 * a) := mul_le_mul h4 (h z (by rw [hζn] at hz; linarith))
          (rot_vlen_nonneg _) zero_le_two
      _ = 4 * a := by ring) j (by omega)
  have e : (fun k => (Q k).coeff j) =
      fun k => ρ ^ j * MvPolynomial.eval W ((G k).coeff j) := by
    funext k
    rw [hQ, Polynomial.comp_C_mul_X_coeff, Polynomial.coeff_map, mul_comm]
  rw [e, rot_vlen_smul, norm_pow, hρn] at h1
  have h2 : (r / 5) ^ j * (5 / r) ^ j = 1 := by
    rw [← mul_pow]
    field_simp
    simp
  have h3 : 0 ≤ (5 / r) ^ j := by positivity
  have h4 := mul_le_mul_of_nonneg_right h1 h3
  calc _ = (r / 5) ^ j * (5 / r) ^ j * vlen (fun k => MvPolynomial.eval W ((G k).coeff j)) := by
        rw [h2, one_mul]
    _ ≤ _ := by linarith

/-- The parameters of an orbit point with `|z| = R`: `cos θ = cos α cos z` and
`t = sin θ / (1 + cos θ)`. -/
private lemma rot_geom {ι : Type*} [Fintype ι] (X W V : ι → ℝ) {R α : ℝ} {z : ℂ} {v' : ι → ℂ}
    (hR : 0 < R) (hR1 : R ≤ 1 / 100) (hα : |α| ≤ R ^ 2) (hz : ‖z‖ = R) (hv : vlen v' ≤ 10 * R) :
    ∃ (t c σ ζ : ℂ) (w : ι → ℂ), 1 - t ^ 2 = c * (1 + t ^ 2) ∧ 2 * t = σ * (1 + t ^ 2) ∧
      (1 + c) / 2 * (1 + t ^ 2) = 1 ∧ ‖(1 + c) / 2 - 1‖ ≤ R ^ 2 ∧ ‖t‖ ≤ R ∧ ζ ≠ 0 ∧ ‖ζ‖ ≤ 2 ∧
      ‖ζ⁻¹‖ ≤ 2 ∧ vlen w ≤ 20 ∧ ∀ i, orbitPt X W V α z v' i = cvec X i * c +
        (cvec W i * ((ζ + ζ⁻¹) / 2) + cvec V i * ((ζ - ζ⁻¹) / (2 * Complex.I)) + w i) * σ := by
  have hR2 : R ^ 2 ≤ R / 100 := by nlinarith
  have hc := rot_cos_sub (z := z) (by linarith)
  have hs := rot_sin_sub (z := z) (by linarith)
  rw [hz] at hc hs
  set S := Complex.sin z with hS
  set Co := Complex.cos z with hCo
  have hS1 : 99 / 100 * R ≤ ‖S‖ := by
    have h1 := norm_sub_norm_le z (z - S)
    rw [norm_sub_rev z S, hz, sub_sub_cancel] at h1
    linarith
  have hS2 : ‖S‖ ≤ 101 / 100 * R := by
    calc ‖S‖ = ‖z + (S - z)‖ := by ring_nf
      _ ≤ _ := (norm_add_le _ _).trans (by linarith)
  have hCo1 : ‖Co‖ ≤ 101 / 100 := by
    calc ‖Co‖ = ‖1 + (Co - 1)‖ := by ring_nf
      _ ≤ _ := (norm_add_le _ _).trans (by rw [norm_one]; linarith)
  set sa : ℂ := (Real.sin α : ℂ) with hsa
  set ca : ℂ := (Real.cos α : ℂ) with hca
  have hsa1 : ‖sa‖ ≤ R ^ 2 := by
    rw [hsa, Complex.norm_real, Real.norm_eq_abs]
    exact Real.abs_sin_le_abs.trans hα
  have hsc : sa ^ 2 + ca ^ 2 = 1 := by
    rw [hsa, hca]
    exact_mod_cast Real.sin_sq_add_cos_sq α
  have hSC : S ^ 2 + Co ^ 2 = 1 := Complex.sin_sq_add_cos_sq z
  have hca1 : ‖ca - 1‖ ≤ R ^ 2 := by
    have h1 : ca - 1 = ((Real.cos α - 1 : ℝ) : ℂ) := by rw [hca]; push_cast; ring
    rw [h1, Complex.norm_real, Real.norm_eq_abs, abs_le]
    have h2 := Real.one_sub_sq_div_two_le_cos (x := α)
    have h3 := Real.cos_le_one α
    have h4 : α ^ 2 ≤ (R ^ 2) ^ 2 := by
      rw [← sq_abs α]
      exact pow_le_pow_left₀ (abs_nonneg _) hα 2
    constructor <;> nlinarith
  have hca2 : ‖ca‖ ≤ 1 := by
    rw [hca, Complex.norm_real]
    exact Real.abs_cos_le_one α
  set c := ca * Co with hcdef
  obtain ⟨σ, hσ⟩ := IsAlgClosed.exists_pow_nat_eq (1 - c ^ 2) (n := 2) two_pos
  have hσ2 : σ ^ 2 = S ^ 2 + (sa * Co) ^ 2 := by
    rw [hσ, hcdef]
    linear_combination -hSC - Co ^ 2 * hsc
  have hsaC : ‖sa * Co‖ ≤ R / 50 := by
    rw [norm_mul]
    calc _ ≤ R ^ 2 * (101 / 100) := mul_le_mul hsa1 hCo1 (norm_nonneg _) (by positivity)
      _ ≤ _ := by linarith
  have hsaC2 : ‖sa * Co‖ ^ 2 ≤ (R / 50) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hsaC 2
  have hσl : 9 / 10 * R ≤ ‖σ‖ := by
    refine le_of_sq_le_sq ?_ (norm_nonneg σ)
    have h1 : ‖S ^ 2‖ ≤ ‖σ ^ 2‖ + ‖(sa * Co) ^ 2‖ := by
      have e : S ^ 2 = σ ^ 2 - (sa * Co) ^ 2 := by rw [hσ2]; ring
      rw [e]
      exact norm_sub_le _ _
    rw [norm_pow, norm_pow, norm_pow] at h1
    nlinarith [pow_le_pow_left₀ (by positivity) hS1 2]
  have hσu : ‖σ‖ ≤ 11 / 10 * R := by
    refine le_of_sq_le_sq ?_ (by positivity)
    have h1 : ‖σ ^ 2‖ ≤ ‖S ^ 2‖ + ‖(sa * Co) ^ 2‖ := by
      rw [hσ2]
      exact norm_add_le _ _
    rw [norm_pow, norm_pow, norm_pow] at h1
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) hS2 2]
  have hσpos : 0 < ‖σ‖ := by nlinarith
  have hσ0 : σ ≠ 0 := norm_pos_iff.1 hσpos
  have hc1 : ‖c - 1‖ ≤ 2 * R ^ 2 := by
    have e : c - 1 = ca * (Co - 1) + (ca - 1) := by rw [hcdef]; ring
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul]
    nlinarith [mul_le_mul hca2 hc (norm_nonneg _) zero_le_one]
  have hc2 : 19 / 10 ≤ ‖1 + c‖ := by
    have e : (2 : ℂ) = (1 + c) - (c - 1) := by ring
    have h1 := norm_sub_le (1 + c) (c - 1)
    rw [← e, Complex.norm_ofNat] at h1
    linarith
  have hc0 : 1 + c ≠ 0 := norm_pos_iff.1 (by linarith)
  have ht2 : 1 + (σ / (1 + c)) ^ 2 = 2 / (1 + c) := by
    field_simp
    linear_combination hσ
  have hcS : ca * Co = c := rfl
  set a₁ := sa * Co / σ with ha₁
  set a₂ := S / σ with ha₂
  have ha : a₁ ^ 2 + a₂ ^ 2 = 1 := by
    rw [ha₁, ha₂]
    field_simp
    linear_combination -hσ2
  have ha1 : ‖a₁‖ ≤ 1 / 2 := by
    rw [ha₁, norm_div, div_le_iff₀ hσpos]
    linarith
  have ha2 : ‖a₂‖ ≤ 3 / 2 := by
    rw [ha₂, norm_div, div_le_iff₀ hσpos]
    linarith
  have hprod : (a₁ + a₂ * Complex.I) * (a₁ - a₂ * Complex.I) = 1 := by
    linear_combination ha - a₂ ^ 2 * Complex.I_sq
  have hζ0 : a₁ + a₂ * Complex.I ≠ 0 := left_ne_zero_of_mul (hprod.trans_ne one_ne_zero)
  have hζi : (a₁ + a₂ * Complex.I)⁻¹ = a₁ - a₂ * Complex.I := inv_eq_of_mul_eq_one_right hprod
  have haI : ‖a₂ * Complex.I‖ ≤ 3 / 2 := by rwa [norm_mul, Complex.norm_I, mul_one]
  refine ⟨σ / (1 + c), c, σ, a₁ + a₂ * Complex.I, fun i => σ⁻¹ * v' i, ?_, ?_, ?_, ?_, ?_, hζ0,
    ?_, ?_, ?_, fun i => ?_⟩
  · rw [ht2]
    field_simp
    linear_combination -hσ
  · rw [ht2]
    ring
  · rw [ht2]
    field_simp
  · have e : (1 + c) / 2 - 1 = (c - 1) / 2 := by ring
    rw [e, norm_div, Complex.norm_ofNat]
    linarith
  · rw [norm_div, div_le_iff₀ (by linarith)]
    nlinarith
  · exact (norm_add_le _ _).trans (by linarith)
  · rw [hζi]
    exact (norm_sub_le _ _).trans (by linarith)
  · rw [rot_vlen_smul, norm_inv, inv_mul_le_iff₀ hσpos]
    linarith
  · rw [hζi]
    have e1 : (a₁ + a₂ * Complex.I + (a₁ - a₂ * Complex.I)) / 2 = a₁ := by ring
    have e2 : (a₁ + a₂ * Complex.I - (a₁ - a₂ * Complex.I)) / (2 * Complex.I) = a₂ := by
      field_simp
      ring
    have e3 : a₁ * σ = sa * Co := by rw [ha₁]; field_simp
    have e4 : a₂ * σ = S := by rw [ha₂]; field_simp
    have e5 : σ⁻¹ * v' i * σ = v' i := by field_simp
    rw [e1, e2]
    simp only [orbitPt, cvec]
    push_cast
    rw [← hS, ← hCo]
    have hsa' : Complex.sin α = sa := by rw [hsa, Complex.ofReal_sin]
    have hca' : Complex.cos α = ca := by rw [hca, Complex.ofReal_cos]
    rw [hsa', hca']
    linear_combination (-(W i : ℂ)) * e3 - (V i : ℂ) * e4 - e5

/-- (29.6) [eq:P31] from the bounds `B^j ‖P(X)‖` of the coefficients at the rotated and displaced
directions. -/
private lemma rot_disk {ι κ : Type*} [Fintype ι] [Fintype κ] {m : ℕ}
    (p : κ → MvPolynomial ι ℂ) (X W V : ι → ℝ) (G : κ → Polynomial (MvPolynomial ι ℂ))
    (hGdeg : ∀ k, (G k).natDegree ≤ 2 * m)
    (hG : ∀ k (Y : ι → ℂ) (t c σ : ℂ), 1 - t ^ 2 = c * (1 + t ^ 2) →
      2 * t = σ * (1 + t ^ 2) → ((G k).map (MvPolynomial.eval Y)).eval t =
        (1 + t ^ 2) ^ m * MvPolynomial.eval (fun i => cvec X i * c + Y i * σ) (p k))
    {B R : ℝ} (hB : 0 ≤ B) (hR : 0 < R) (hR1 : R ≤ 1 / 100) (hBR : B * R ≤ 1 / 80)
    (hmR : m * R ^ 2 ≤ 1 / 80)
    (hA : ∀ j, 1 ≤ j → j ≤ 2 * m → ∀ ζ : ℂ, ζ ≠ 0 → ‖ζ‖ ≤ 2 → ‖ζ⁻¹‖ ≤ 2 → ∀ w : ι → ℂ,
      vlen w ≤ 20 → vlen (fun k => MvPolynomial.eval (fun i => cvec W i * ((ζ + ζ⁻¹) / 2) +
        cvec V i * ((ζ - ζ⁻¹) / (2 * Complex.I)) + w i) ((G k).coeff j)) ≤
          B ^ j * vlen (fun k => MvPolynomial.eval (cvec X) (p k)))
    {α : ℝ} {z : ℂ} {v' : ι → ℂ} (hα : |α| ≤ R ^ 2) (hz : ‖z‖ ≤ R) (hv : vlen v' ≤ 10 * R) :
    vlen (fun k => MvPolynomial.eval (orbitPt X W V α z v') (p k) -
      MvPolynomial.eval (cvec X) (p k)) ≤
        1 / 10 * vlen (fun k => MvPolynomial.eval (cvec X) (p k)) := by
  set a := vlen (fun k => MvPolynomial.eval (cvec X) (p k)) with ha
  have ha0 : 0 ≤ a := rot_vlen_nonneg _
  refine rot_vlen_le fun e he => ?_
  set f : ℂ → ℂ := fun z => ∑ k, e k * (MvPolynomial.eval (orbitPt X W V α z v') (p k) -
    MvPolynomial.eval (cvec X) (p k)) with hf
  have hfd : Differentiable ℂ f := by
    intro z
    refine DifferentiableAt.fun_sum fun k _ => DifferentiableAt.const_mul ?_ _
    refine DifferentiableAt.sub_const ?_ _
    refine (rot_chain (p k) (fun z => orbitPt X W V α z v') (fun i =>
      ((X i * Real.cos α + W i * Real.sin α : ℝ) : ℂ) * (-Complex.sin z) +
        V i * Complex.cos z) z fun i => ?_).differentiableAt
    exact (((Complex.hasDerivAt_cos z).const_mul _).add
      ((Complex.hasDerivAt_sin z).const_mul _)).add_const _
  have hcirc : ∀ z : ℂ, ‖z‖ = R → ‖f z‖ ≤ 1 / 10 * a := by
    intro z hz
    refine (he _).trans ?_
    obtain ⟨t, c, σ, ζ, w, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ :=
      rot_geom X W V hR hR1 hα hz hv
    set Y : ι → ℂ := fun i => cvec W i * ((ζ + ζ⁻¹) / 2) +
      cvec V i * ((ζ - ζ⁻¹) / (2 * Complex.I)) + w i with hY
    set u := (1 + c) / 2 with hu
    set S : κ → ℂ := fun k => ∑ j ∈ Finset.range (2 * m),
      MvPolynomial.eval Y ((G k).coeff (j + 1)) * t ^ (j + 1) with hS
    have hG0 : ∀ k, MvPolynomial.eval Y ((G k).coeff 0) = MvPolynomial.eval (cvec X) (p k) := by
      intro k
      have h := hG k Y 0 1 0 (by ring) (by ring)
      rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_map] at h
      simpa using h
    have hval : ∀ k, MvPolynomial.eval (orbitPt X W V α z v') (p k) =
        u ^ m * (S k + MvPolynomial.eval (cvec X) (p k)) := by
      intro k
      have h := hG k Y t c σ h1 h2
      have e1 : (fun i => cvec X i * c + Y i * σ) = orbitPt X W V α z v' :=
        funext fun i => (h10 i).symm
      rw [e1, Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le
        (Polynomial.natDegree_map_le.trans (hGdeg k))), Finset.sum_range_succ'] at h
      simp only [Polynomial.coeff_map, pow_zero, mul_one, hG0] at h
      rw [hS]
      simp only
      rw [h, ← mul_assoc, ← mul_pow, h3, one_pow, one_mul]
    have hSb : vlen S ≤ 1 / 40 * a := by
      refine rot_vlen_le fun c' hc' => ?_
      have e1 : ∑ k, c' k * S k = ∑ j ∈ Finset.range (2 * m),
          t ^ (j + 1) * ∑ k, c' k * MvPolynomial.eval Y ((G k).coeff (j + 1)) := by
        simp_rw [hS, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun k _ => by ring
      rw [e1]
      have h11 : ∀ j ∈ Finset.range (2 * m),
          ‖t ^ (j + 1) * ∑ k, c' k * MvPolynomial.eval Y ((G k).coeff (j + 1))‖ ≤
            B * R * a * (1 / 2) ^ j := by
        intro j hj
        rw [norm_mul, norm_pow]
        have h12 := (hc' _).trans (hA (j + 1) (by omega) (by
          have := Finset.mem_range.1 hj
          omega) ζ h6 h7 h8 w h9)
        have hBR0 : 0 ≤ B * R := by positivity
        calc _ ≤ R ^ (j + 1) * (B ^ (j + 1) * a) :=
              mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) h5 _) h12 (norm_nonneg _)
                (by positivity)
          _ = B * R * a * (B * R) ^ j := by rw [pow_succ, pow_succ, mul_pow]; ring
          _ ≤ B * R * a * (1 / 2) ^ j := by
              gcongr
              linarith
      refine (norm_sum_le_of_le _ h11).trans ?_
      rw [← Finset.mul_sum]
      have h13 : ∑ j ∈ Finset.range (2 * m), (1 / 2 : ℝ) ^ j ≤ 2 := by
        have := sum_geometric_two_le (2 * m)
        simpa using this
      calc _ ≤ B * R * a * 2 := by gcongr
        _ ≤ 1 / 80 * a * 2 := by gcongr
        _ = _ := by ring
    have hup := rot_pow_sub (m := m) h4 (by linarith)
    have hup2 : ‖u ^ m‖ ≤ 2 := by
      calc ‖u ^ m‖ = ‖1 + (u ^ m - 1)‖ := by ring_nf
        _ ≤ 1 + 2 * (m * R ^ 2) := (norm_add_le _ _).trans (by simpa using hup)
        _ ≤ 2 := by linarith
    have e2 : (fun k => MvPolynomial.eval (orbitPt X W V α z v') (p k) -
        MvPolynomial.eval (cvec X) (p k)) = (fun k => u ^ m * S k) +
          fun k => (u ^ m - 1) * MvPolynomial.eval (cvec X) (p k) := by
      funext k
      rw [hval, Pi.add_apply]
      ring
    rw [e2]
    refine (rot_vlen_add _ _).trans ?_
    rw [rot_vlen_smul, rot_vlen_smul, ← ha]
    have h14 := mul_le_mul hup2 hSb (rot_vlen_nonneg _) zero_le_two
    have h15 := mul_le_mul_of_nonneg_right (hup.trans (by linarith : 2 * (m * R ^ 2) ≤ 1 / 40)) ha0
    linarith
  refine Complex.norm_le_of_forall_mem_frontier_norm_le (U := Metric.ball (0 : ℂ) R)
    Metric.isBounded_ball hfd.diffContOnCl (fun ξ hξ => hcirc ξ ?_) (z := z) ?_
  · rwa [frontier_ball _ hR.ne', mem_sphere_zero_iff_norm] at hξ
  · rwa [closure_ball _ hR.ne', mem_closedBall_zero_iff]

/-- The constants of the coefficient bounds are collected in one power. -/
private lemma rot_const {K C₂ a r : ℝ} (hK1 : 1 ≤ K) (hC₂ : 1 ≤ C₂) (ha : 0 ≤ a) (hr : 0 < r)
    {m : ℕ} (l₀ : ℕ) {j : ℕ} (hj : 1 ≤ j) (hjm : j ≤ 2 * m) :
    (2 * j + 1) * 8 ^ j * (K ^ (j * l₀) * (4 * ((C₂ * j) ^ (C₂ * j) * (4 * a * (5 / r) ^ j)))) *
      (21 * j) ^ j ≤
    (16128 * (K ^ l₀ * (2 * C₂ * m) ^ C₂ * (5 / r) * m)) ^ j * a := by
  have hjr : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hjm' : (j : ℝ) ≤ 2 * m := by exact_mod_cast hjm
  have hK0 : 0 ≤ K := by linarith
  have hC0 : 0 ≤ C₂ := by linarith
  have h1 : (2 * (j : ℝ) + 1) ≤ 3 ^ j := by
    have := one_add_mul_le_pow (a := (2 : ℝ)) (by norm_num) j
    norm_num at this
    linarith
  have h2 : (16 : ℝ) ≤ 16 ^ j := le_self_pow₀ (by norm_num) (by omega)
  have h3 : (C₂ * j) ^ (C₂ * j) ≤ ((2 * C₂ * m) ^ C₂) ^ j := by
    rw [Real.rpow_mul (by positivity), Real.rpow_natCast]
    refine pow_le_pow_left₀ (by positivity) (Real.rpow_le_rpow (by positivity) ?_ hC0) _
    nlinarith
  have h4 : (21 * (j : ℝ)) ^ j ≤ (42 * m) ^ j :=
    pow_le_pow_left₀ (by positivity) (by linarith) _
  have h5 : (0 : ℝ) ≤ (C₂ * j) ^ (C₂ * j) := by positivity
  calc _ = (2 * (j : ℝ) + 1) * 16 * ((C₂ * j) ^ (C₂ * j)) * (21 * j) ^ j *
        (8 ^ j * (K ^ l₀) ^ j * (5 / r) ^ j * a) := by
        rw [mul_comm j l₀, pow_mul]
        ring
    _ ≤ 3 ^ j * 16 ^ j * ((2 * C₂ * m) ^ C₂) ^ j * (42 * m) ^ j *
        (8 ^ j * (K ^ l₀) ^ j * (5 / r) ^ j * a) := by gcongr
    _ = _ := by
        rw [← mul_assoc, ← mul_assoc, ← mul_assoc]
        simp only [← mul_pow]
        congr 2
        ring

/-- (29.6) [eq:P31] for one polynomial map at a field whose first rotation is good. -/
private lemma rot_single {K C₂ : ℝ} (hK1 : 1 ≤ K)
    (hK : ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (j : ℕ),
      1 ≤ j → ∀ P : (ι → ℂ) → κ → ℂ, PolyMap j P → ∀ t : ℝ, 0 ≤ t → polyTail P t ≤ 1 / 8 →
      ∀ l : ℕ, polyTail P (K ^ (j * l) * t) ≤ ENNReal.ofReal ((1 / 4) ^ (2 ^ l) / 2))
    (hC₂ : 1 ≤ C₂) (hmom : ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (j : ℕ),
      1 ≤ j → ∀ P : (ι → ℂ) → κ → ℂ, PolyMap j P → ∀ t : ℝ, 0 ≤ t → polyTail P t ≤ 1 / 8 →
      ∫⁻ W, ENNReal.ofReal (vlen (P (cvec W)) ^ 2) ∂stdGauss ι ≤
        ENNReal.ofReal (((C₂ * j) ^ (C₂ * j) * t) ^ 2))
    {ι κ : Type} [Fintype ι] [Fintype κ] {m : ℕ}
    (p : κ → MvPolynomial ι ℂ) (hp : ∀ k, (p k).totalDegree ≤ m) (X : ι → ℝ) {r : ℝ}
    (hr : 0 < r) (hr1 : r ≤ 1) (hmr : m * r ≤ 1)
    (hX : stdGauss ι {W | ∃ z : ℂ, ‖z‖ ≤ r ∧
      2 * vlen (fun k => MvPolynomial.eval (cvec X) (p k)) < vlen (fun k => MvPolynomial.eval
        (fun i => cvec X i * Complex.cos z + cvec W i * Complex.sin z) (p k))} ≤ 1 / 32)
    (l₀ : ℕ) {R : ℝ} (hR : 0 < R) (hR1 : R ≤ 1 / 100)
    (hBR : 16128 * (K ^ l₀ * (2 * C₂ * m) ^ C₂ * (5 / r) * m) * R ≤ 1 / 80)
    (hmR : m * R ^ 2 ≤ 1 / 80) :
    ((stdGauss ι).prod (stdGauss ι)) {q | ∃ (α : ℝ) (z : ℂ) (v' : ι → ℂ),
      |α| ≤ R ^ 2 ∧ ‖z‖ ≤ R ∧ vlen v' ≤ 10 * R ∧
        1 / 10 * vlen (fun k => MvPolynomial.eval (cvec X) (p k)) <
          vlen (fun k => MvPolynomial.eval (orbitPt X q.1 q.2 α z v') (p k) -
            MvPolynomial.eval (cvec X) (p k))} ≤
      ENNReal.ofReal (2 * m * ((2 * m + 1) * ((4 * m + 1) * ((1 / 4) ^ (2 ^ l₀) / 2)))) := by
  set a := vlen (fun k => MvPolynomial.eval (cvec X) (p k)) with ha
  have ha0 : 0 ≤ a := rot_vlen_nonneg _
  choose G hGj hGdeg hG using fun k => rot_coeffs (p k) (hp k) (cvec X)
  set M : ℕ → ℝ := fun j => (C₂ * j) ^ (C₂ * j) * (4 * a * (5 / r) ^ j) with hM
  have hM0 : ∀ j, 0 ≤ M j := fun j => by positivity
  have hE : ∀ j, ∃ E : Set ((ι → ℝ) × (ι → ℝ)), 1 ≤ j → j ≤ 2 * m →
      ((stdGauss ι).prod (stdGauss ι)) E ≤
        ENNReal.ofReal ((j + 1) * ((2 * j + 1) * ((1 / 4) ^ (2 ^ l₀) / 2))) ∧
      ∀ x ∉ E, ∀ ζ : ℂ, ζ ≠ 0 → ‖ζ‖ ≤ 2 → ‖ζ⁻¹‖ ≤ 2 → ∀ w : ι → ℂ, vlen w ≤ 20 →
        vlen (fun k => MvPolynomial.eval (fun i => cvec x.1 i * ((ζ + ζ⁻¹) / 2) +
          cvec x.2 i * ((ζ - ζ⁻¹) / (2 * Complex.I)) + w i) ((G k).coeff j)) ≤
        (2 * j + 1) * 8 ^ j * (K ^ (j * l₀) * (4 * M j)) * (21 * j) ^ j := by
    intro j
    by_cases hj : 1 ≤ j ∧ j ≤ 2 * m
    · obtain ⟨E, h1, h2⟩ := rot_shift hK1 hK hj.1 l₀ j le_rfl κ (fun k => (G k).coeff j)
        (fun k => hGj k j) (M j) (hM0 j) (by
          have h3 := hmom ι κ j hj.1 (fun Y k => MvPolynomial.eval Y ((G k).coeff j))
            ⟨fun k => (G k).coeff j, fun k => hGj k j, fun _ _ => rfl⟩ (4 * a * (5 / r) ^ j)
            (by positivity) (by
              refine (le_trans (measure_mono fun W hW => ?_) hX).trans ?_
              · by_contra hcon
                refine absurd (rot_cauchy p (cvec X) (cvec W) G hGdeg hG hr hr1 hmr
                  (fun z hz => ?_) j hj.2) (not_le.2 hW)
                by_contra h4
                exact hcon ⟨z, hz, not_le.1 h4⟩
              · rw [one_div, one_div]
                exact ENNReal.inv_le_inv.2 (by norm_num))
          simpa only [rot_vlen_sq] using h3)
      exact ⟨E, fun _ _ => ⟨h1, h2⟩⟩
    · exact ⟨∅, fun h1 h2 => absurd ⟨h1, h2⟩ hj⟩
  choose E hE using hE
  refine le_trans (measure_mono (t := ⋃ j ∈ Finset.Icc 1 (2 * m), E j) ?_) ?_
  · rintro x ⟨α, z, v', hα, hz, hv, hlt⟩
    by_contra hcon
    refine absurd (rot_disk p X x.1 x.2 G hGdeg hG (by positivity) hR hR1 hBR hmR
      (fun j hj hjm ζ hζ hζ1 hζ2 w hw => ?_) hα hz hv) (not_le.2 hlt)
    refine ((hE j hj hjm).2 x (fun h => hcon ?_) ζ hζ hζ1 hζ2 w hw).trans
      (rot_const hK1 hC₂ ha0 hr l₀ hj hjm)
    exact Set.mem_biUnion (Finset.mem_coe.2 (Finset.mem_Icc.2 ⟨hj, hjm⟩)) h
  · refine (measure_biUnion_finset_le _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _
      (ENNReal.ofReal ((2 * m + 1) * ((4 * m + 1) * ((1 / 4) ^ (2 ^ l₀) / 2))))
      fun j hj => ?_).trans ?_
    · obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hj
      refine (hE j h1 h2).1.trans (ENNReal.ofReal_le_ofReal ?_)
      have h3 : (j : ℝ) ≤ 2 * m := by exact_mod_cast h2
      have h4 : 2 * (j : ℝ) + 1 ≤ 4 * m + 1 := by linarith
      have h5 : (0 : ℝ) ≤ (1 / 4) ^ (2 ^ l₀) / 2 := by positivity
      exact mul_le_mul (by linarith) (mul_le_mul_of_nonneg_right h4 h5) (by positivity)
        (by positivity)
    · rw [Nat.card_Icc, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (by positivity)]
      push_cast
      simp

private lemma rot_iterations {u : ℝ} (hu : 1 ≤ u) :
    ∃ l₀ : ℕ, 6 * u ^ 2 ≤ 2 ^ l₀ ∧ (2 : ℝ) ^ l₀ ≤ 12 * u ^ 2 := by
  obtain ⟨n, h1, h2⟩ := exists_nat_pow_near (x := 6 * u ^ 2) (y := 2) (by nlinarith) one_lt_two
  exact ⟨n + 1, h2.le, by rw [pow_succ]; linarith⟩

private lemma rot_quarter {u : ℝ} {l₀ : ℕ} (h : 6 * u ^ 2 ≤ 2 ^ l₀) :
    (1 / 4 : ℝ) ^ (2 ^ l₀) ≤ Real.exp (-(6 * u ^ 2)) := by
  have h1 : (1 / 4 : ℝ) ≤ Real.exp (-1) := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (Real.exp_pos _) (Real.exp_one_lt_three.le.trans (by norm_num))
  refine (pow_le_pow_left₀ (by norm_num) h1 _).trans ?_
  rw [← Real.exp_natCast_mul]
  refine Real.exp_le_exp.2 ?_
  push_cast
  linarith

/-- The power of `u` that bounds the constant of the coefficients. -/
private lemma rot_radius {K C₂ u b c₀ r : ℝ} {K₃ l₀ : ℕ} {m : ℕ} (hK0 : 0 ≤ K) (hK₃ : K ≤ 2 ^ K₃)
    (hC₂ : 0 ≤ C₂) (hu : 262144 ≤ u) (hm0 : (0 : ℝ) < m) (hmb : (m : ℝ) ≤ u ^ b)
    (hl2 : (2 : ℝ) ^ l₀ ≤ 12 * u ^ 2) (hr : r = u ^ (-c₀) / (8192 * (m : ℝ) ^ 2)) :
    16128 * (K ^ l₀ * (2 * C₂ * m) ^ C₂ * (5 / r) * m) ≤
      16128 * ((2 * C₂) ^ C₂ * (5 * 8192)) * u ^ (3 * (K₃ : ℝ) + b * C₂ + 3 * b + c₀) := by
  have hu0 : 0 < u := by linarith
  have h1 : K ^ l₀ ≤ u ^ (3 * (K₃ : ℝ)) := by
    calc K ^ l₀ ≤ (2 ^ K₃) ^ l₀ := pow_le_pow_left₀ hK0 hK₃ _
      _ = (2 ^ l₀) ^ K₃ := by rw [← pow_mul, ← pow_mul, mul_comm]
      _ ≤ (u ^ 3) ^ K₃ := by
          refine pow_le_pow_left₀ (by positivity) (hl2.trans ?_) _
          nlinarith [sq_nonneg u]
      _ = _ := by
          rw [Real.rpow_mul hu0.le, Real.rpow_natCast]
          norm_num
  have h2 : (2 * C₂ * m) ^ C₂ ≤ (2 * C₂) ^ C₂ * u ^ (b * C₂) := by
    rw [Real.mul_rpow (by positivity) (by positivity), Real.rpow_mul hu0.le]
    gcongr
  have h3 : 5 / r = 5 * 8192 * (m : ℝ) ^ 2 * u ^ c₀ := by
    rw [hr, Real.rpow_neg hu0.le]
    field_simp
  have h4 : u ^ (3 * (K₃ : ℝ) + b * C₂ + 3 * b + c₀) =
      u ^ (3 * (K₃ : ℝ)) * u ^ (b * C₂) * (u ^ b) ^ 3 * u ^ c₀ := by
    rw [Real.rpow_add hu0, Real.rpow_add hu0, Real.rpow_add hu0, mul_comm 3 b,
      Real.rpow_mul hu0.le b 3]
    norm_num
  rw [h3, h4]
  calc _ = 16128 * (K ^ l₀ * (2 * C₂ * m) ^ C₂ * (5 * 8192) * (m : ℝ) ^ 3 * u ^ c₀) := by ring
    _ ≤ 16128 * (u ^ (3 * (K₃ : ℝ)) * ((2 * C₂) ^ C₂ * u ^ (b * C₂)) * (5 * 8192) *
        (u ^ b) ^ 3 * u ^ c₀) := by gcongr
    _ = _ := by ring

/-- The sum of the failure probabilities over the family and the coefficients. -/
private lemma rot_failure {u b c : ℝ} {m l₀ : ℕ} (hu : 1 ≤ u) (hub1 : 1 ≤ u ^ b)
    (hIb : c ≤ u ^ b) (hmb : (m : ℝ) ≤ u ^ b) (hl1 : 6 * u ^ 2 ≤ 2 ^ l₀)
    (h1 : ‖u ^ (4 * b)‖ ≤ 1 / 15 * ‖Real.exp u‖) :
    c * (2 * m * ((2 * m + 1) * ((4 * m + 1) * ((1 / 4) ^ (2 ^ l₀) / 2)))) ≤
      Real.exp (-(3 * u ^ 2)) := by
  have hu0 : 0 < u := by linarith
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hu0.le _), Real.norm_of_nonneg (Real.exp_pos _).le,
    mul_comm 4 b, Real.rpow_mul hu0.le] at h1
  have h2 : (u ^ b) ^ (4 : ℝ) = (u ^ b) ^ 4 := by
    rw [← Real.rpow_natCast]
    norm_num
  rw [h2] at h1
  calc _ ≤ u ^ b * (2 * u ^ b * ((3 * u ^ b) * ((5 * u ^ b) *
        (Real.exp (-(6 * u ^ 2)) / 2)))) := by
        have h3 := rot_quarter hl1
        gcongr <;> linarith
    _ = 15 * (u ^ b) ^ 4 * Real.exp (-(6 * u ^ 2)) := by ring
    _ ≤ Real.exp (3 * u ^ 2) * Real.exp (-(6 * u ^ 2)) := by
        have h3 : Real.exp u ≤ Real.exp (3 * u ^ 2) := Real.exp_le_exp.2 (by nlinarith)
        gcongr
        linarith
    _ = _ := by
        rw [← Real.exp_add]
        congr 1
        ring

/-- (29.6) [eq:P31]: for a family of at most `u^p` polynomial maps of degree at most `u^p`, a set of
fields with inverse polynomial discard on which every member changes by at most a tenth of its
value, for all angles and displacements of the stated size, outside probability `exp (-3 u²)` of
the fresh directions. -/
theorem poly_regular (p D : ℝ) (hD : 0 < D) : ∃ C₁ u₀ : ℝ, 0 < C₁ ∧ ∀ u : ℝ, u₀ ≤ u →
    ∀ (ι I : Type) (κ : I → Type) [Fintype ι] [Fintype I] [∀ i, Fintype (κ i)] (m : ℕ),
    (Fintype.card I : ℝ) ≤ u ^ p → (m : ℝ) ≤ u ^ p →
    ∀ P : ∀ i, (ι → ℂ) → κ i → ℂ, (∀ i, PolyMap m (P i)) →
    let R := u ^ (-C₁)
    ∃ Ret : Set (ι → ℝ), MeasurableSet Ret ∧ stdGauss ι Retᶜ ≤ ENNReal.ofReal (u ^ (-D)) ∧
      ∀ X ∈ Ret, ((stdGauss ι).prod (stdGauss ι)) {q | ∃ (i : I) (α : ℝ) (z : ℂ) (v' : ι → ℂ),
        |α| ≤ R ^ 2 ∧ ‖z‖ ≤ R ∧ vlen v' ≤ 10 * R ∧ 1 / 10 * vlen (P i (cvec X)) <
          vlen (P i (orbitPt X q.1 q.2 α z v') - P i (cvec X))} ≤
        ENNReal.ofReal (Real.exp (-(3 * u ^ 2))) := by
  obtain ⟨K, hK1, hK⟩ := polyTail_iterate
  obtain ⟨C₂, hC₂, hmom⟩ := poly_second_moment
  obtain ⟨K₃, hK₃⟩ := pow_unbounded_of_one_lt K (one_lt_two (α := ℝ))
  set b := max p 1 + 1 with hb
  have hb2 : 2 ≤ b := by linarith [le_max_right p 1]
  set c₀ := D + 2 * b + 1 with hc₀
  have hc₀0 : 0 < c₀ := by positivity
  set A := 16128 * ((2 * C₂) ^ C₂ * (5 * 8192)) with hA
  have hA0 : 0 < A := by positivity
  set e := 3 * K₃ + b * C₂ + 3 * b + c₀ with he
  have he0 : 0 < e := by positivity
  obtain ⟨u₁, hu₁⟩ := Filter.eventually_atTop.1
    (((isLittleO_rpow_exp_atTop (4 * b)).def (by norm_num : (0 : ℝ) < 1 / 15)))
  refine ⟨e + b + 1, max (max u₁ (80 * A)) 262144, by positivity, fun u hu ι I κ _ _ _ n hI hn P hP
    => ?_⟩
  intro R
  have hu1' : u₁ ≤ u := (le_max_left _ _).trans ((le_max_left _ _).trans hu)
  have huA : 80 * A ≤ u := (le_max_right _ _).trans ((le_max_left _ _).trans hu)
  have hu2 : 262144 ≤ u := (le_max_right _ _).trans hu
  have hu0 : 0 < u := by linarith
  have hu1 : 1 ≤ u := by linarith
  -- sizes of the family and of the degree
  have hpq : u ^ p ≤ u ^ (max p 1) := Real.rpow_le_rpow_of_exponent_le hu1 (le_max_left _ _)
  have hq1 : 1 ≤ u ^ (max p 1) := Real.one_le_rpow hu1 (zero_le_one.trans (le_max_right _ _))
  have hub : u ^ b = u ^ (max p 1) * u := by rw [hb, Real.rpow_add hu0, Real.rpow_one]
  have hIb : (Fintype.card I : ℝ) ≤ u ^ b := by rw [hub]; nlinarith
  set m := n + 1 with hm
  have hm1 : (1 : ℝ) ≤ m := by rw [hm]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hm0 : (0 : ℝ) < m := by linarith
  have hmb : (m : ℝ) ≤ u ^ b := by rw [hub, hm]; push_cast; nlinarith
  have hub1 : 1 ≤ u ^ b := hm1.trans hmb
  choose pp hdeg hpp using hP
  have hPe : ∀ i Y, P i Y = fun k => MvPolynomial.eval Y (pp i k) := fun i Y =>
    funext fun k => hpp i Y k
  have hdeg' : ∀ i k, (pp i k).totalDegree ≤ m := fun i k => (hdeg i k).trans (Nat.le_succ n)
  -- the excluded angle
  set s := u ^ (-c₀) with hs
  have hs0 : 0 < s := Real.rpow_pos_of_pos hu0 _
  have hs1 : s ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hu1 (by linarith)
  have hF := fun i => rot_slice (rot_orbit_map (m := m) (by omega) hs0 hs1 (P i)
    ⟨pp i, hdeg' i, hpp i⟩)
  choose Ret hRm hRd hRs using hF
  refine ⟨⋂ i, Ret i, MeasurableSet.iInter hRm, ?_, fun X hX => ?_⟩
  · rw [Set.compl_iInter]
    refine (measure_iUnion_fintype_le _ _).trans ((Finset.sum_le_sum fun i _ => hRd i).trans ?_)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : u ^ b * u ^ b * s = u ^ (-D) * u⁻¹ := by
      rw [hs, ← Real.rpow_neg_one u, ← Real.rpow_add hu0, ← Real.rpow_add hu0,
        ← Real.rpow_add hu0]
      congr 1
      rw [hc₀]
      ring
    have h2 : (384 : ℝ) * u⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one hu0]
      linarith
    have h3 : 0 < u ^ (-D) := Real.rpow_pos_of_pos hu0 _
    calc (Fintype.card I : ℝ) * (32 * (12 * m * s)) ≤ u ^ b * (32 * (12 * u ^ b * s)) := by
          gcongr
      _ = 384 * (u ^ b * u ^ b * s) := by ring
      _ = u ^ (-D) * (384 * u⁻¹) := by rw [h1]; ring
      _ ≤ u ^ (-D) := mul_le_of_le_one_right h3.le h2
  -- the radius
  have hR0 : 0 < R := Real.rpow_pos_of_pos hu0 _
  have hRu : R ≤ u⁻¹ := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hu1 (by linarith)
  have hui : u⁻¹ ≤ 1 / 262144 := by
    rw [one_div]
    exact inv_anti₀ (by norm_num) hu2
  have hR1 : R ≤ 1 / 100 := by linarith
  have hbR : u ^ b * R ≤ u⁻¹ := by
    rw [← Real.rpow_neg_one u, ← Real.rpow_add hu0]
    exact Real.rpow_le_rpow_of_exponent_le hu1 (by linarith)
  set r := s / (8192 * (m : ℝ) ^ 2) with hr
  have hr0 : 0 < r := by positivity
  have hmr : m * r ≤ 1 := by
    rw [hr, mul_div_assoc', div_le_one (by positivity)]
    nlinarith
  have hr1 : r ≤ 1 := by nlinarith
  obtain ⟨l₀, hl1, hl2⟩ := rot_iterations hu1
  have hB : 16128 * (K ^ l₀ * (2 * C₂ * m) ^ C₂ * (5 / r) * m) ≤ A * u ^ e :=
    rot_radius (by linarith) hK₃.le (by linarith) hu2 hm0 hmb hl2 rfl
  have hBR : 16128 * (K ^ l₀ * (2 * C₂ * m) ^ C₂ * (5 / r) * m) * R ≤ 1 / 80 := by
    have h1 : u ^ e * R ≤ u⁻¹ := by
      rw [← Real.rpow_neg_one u, ← Real.rpow_add hu0]
      exact Real.rpow_le_rpow_of_exponent_le hu1 (by linarith)
    calc _ ≤ A * u ^ e * R := by gcongr
      _ = A * (u ^ e * R) := by ring
      _ ≤ A * u⁻¹ := by gcongr
      _ ≤ 1 / 80 := by
          rw [← div_eq_mul_inv, div_le_iff₀ hu0]
          linarith
  have hmR : m * R ^ 2 ≤ 1 / 80 := by
    calc (m : ℝ) * R ^ 2 ≤ u ^ b * R * R := by rw [sq, ← mul_assoc]; gcongr
      _ ≤ u⁻¹ * 1 := mul_le_mul hbR (by linarith) hR0.le (by positivity)
      _ ≤ 1 / 80 := by linarith
  -- the union over the family
  have hone := fun i => rot_single hK1 hK hC₂ hmom (pp i) (hdeg' i) X hr0 hr1 hmr (by
    refine le_trans (measure_mono ?_) (hRs i X (Set.mem_iInter.1 hX i))
    rintro W ⟨z, hz, hlt⟩
    have hz' : 8192 * (m : ℝ) ^ 2 * ‖z‖ ≤ s := by
      rw [hr, le_div_iff₀ (by positivity)] at hz
      linarith
    refine ⟨z, hz', ?_⟩
    by_contra hcon
    rw [not_lt] at hcon
    have h1 : 8192 * (m : ℝ) ^ 2 * ‖z‖ / s ≤ 1 := (div_le_one hs0).2 hz'
    have h2 := hcon.trans (mul_le_mul_of_nonneg_right h1 (rot_vlen_nonneg _))
    have h3 := rot_vlen_add (P i (cvec X)) (P i (orbitPt X 0 W 0 z 0) - P i (cvec X))
    rw [add_sub_cancel] at h3
    have h4 : orbitPt X 0 W 0 z 0 = fun i => cvec X i * Complex.cos z +
        cvec W i * Complex.sin z := by
      funext i
      simp [orbitPt, cvec]
    rw [h4, hPe, hPe] at h3
    rw [h4] at h2
    simp only [hPe] at h2
    linarith) l₀ hR0 hR1 hBR hmR
  refine le_trans (measure_mono (t := ⋃ i, {q | ∃ (α : ℝ) (z : ℂ) (v' : ι → ℂ),
      |α| ≤ R ^ 2 ∧ ‖z‖ ≤ R ∧ vlen v' ≤ 10 * R ∧
        1 / 10 * vlen (fun k => MvPolynomial.eval (cvec X) (pp i k)) <
          vlen (fun k => MvPolynomial.eval (orbitPt X q.1 q.2 α z v') (pp i k) -
            MvPolynomial.eval (cvec X) (pp i k))}) ?_) ?_
  · rintro q ⟨i, α, z, v', h1, h2, h3, h4⟩
    rw [hPe, hPe] at h4
    exact Set.mem_iUnion.2 ⟨i, α, z, v', h1, h2, h3, h4⟩
  refine (measure_iUnion_fintype_le _ _).trans ((Finset.sum_le_sum fun i _ => hone i).trans ?_)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  exact rot_failure (by linarith) hub1 hIb hmb hl1 (hu₁ u hu1')

/-! ### The Gaussian divergence of a rational field -/

/-- Second moments `E g_i g_j = δ_ij` of `stdGauss ι`, with integrability. -/
private lemma rot_pair {ι : Type*} [Fintype ι] [DecidableEq ι] (i j : ι) :
    Integrable (fun g : ι → ℝ => g i * g j) (stdGauss ι) ∧
      ∫ g, g i * g j ∂stdGauss ι = if i = j then 1 else 0 := by
  set f : ι → ℝ → ℝ := fun k y => (if k = i then y else 1) * (if k = j then y else 1) with hf
  have hprod : (fun g : ι → ℝ => g i * g j) = fun g => ∏ k, f k (g k) := by
    funext g
    simp only [hf]
    rw [Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.prod_ite_eq']
    simp
  have hid : Integrable (fun y : ℝ => y) (ProbabilityTheory.gaussianReal 0 1) :=
    (ProbabilityTheory.memLp_id_gaussianReal 1).integrable le_rfl
  have hsq : Integrable (fun y : ℝ => y * y) (ProbabilityTheory.gaussianReal 0 1) := by
    simpa [sq] using (ProbabilityTheory.memLp_id_gaussianReal 2).integrable_sq
  have hint : ∀ k, Integrable (f k) (ProbabilityTheory.gaussianReal 0 1) := by
    intro k
    simp only [hf]
    split_ifs
    · exact hsq
    · simpa using hid
    · simpa using hid
    · simp
  have h2 : ∫ y, y * y ∂(ProbabilityTheory.gaussianReal 0 1) = 1 := by
    have hv := ProbabilityTheory.variance_of_integral_eq_zero (X := id)
      (μ := ProbabilityTheory.gaussianReal 0 1) aemeasurable_id
      ProbabilityTheory.integral_id_gaussianReal
    rw [ProbabilityTheory.variance_id_gaussianReal] at hv
    simpa [sq] using hv.symm
  unfold stdGauss
  refine ⟨hprod ▸ Integrable.fintype_prod hint, ?_⟩
  rw [hprod, integral_fintype_prod_eq_prod]
  by_cases hij : i = j
  · subst hij
    rw [Finset.prod_eq_single i (fun k _ hk => by simp [hf, hk]) (by simp)]
    simpa [hf] using h2
  · rw [Finset.prod_eq_zero (Finset.mem_univ i)
      (by simp [hf, hij, ProbabilityTheory.integral_id_gaussianReal])]
    simp [hij]

/-- The mean of a quadratic form in a standard Gaussian vector. -/
private lemma rot_quad_mean {ι : Type*} [Fintype ι] (J : ι → ι → ℝ) (c : ℝ) :
    Integrable (fun W : ι → ℝ => (∑ i, ∑ l, J i l * (W i * W l)) - c) (stdGauss ι) ∧
      ∫ W, ((∑ i, ∑ l, J i l * (W i * W l)) - c) ∂stdGauss ι = (∑ i, J i i) - c := by
  classical
  have hprob := rot_prob ι
  have hint : ∀ i l, Integrable (fun W : ι → ℝ => J i l * (W i * W l)) (stdGauss ι) :=
    fun i l => (rot_pair i l).1.const_mul _
  have h1 : Integrable (fun W : ι → ℝ => ∑ i, ∑ l, J i l * (W i * W l)) (stdGauss ι) :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun l _ => hint i l
  refine ⟨h1.sub (integrable_const c), ?_⟩
  rw [integral_sub h1 (integrable_const c), integral_const, probReal_univ, one_smul,
    integral_finsetSum _ fun i _ => integrable_finsetSum _ fun l _ => hint i l]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun l _ => hint i l]
  simp_rw [integral_const_mul, (rot_pair i _).2]
  simp

/-- Jensen's inequality for the second norm. -/
private lemma rot_mean {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {f : Ω → ℝ} (hf : Measurable f) {t : ℝ} (ht : 0 ≤ t)
    (h : ∫⁻ x, ENNReal.ofReal (f x ^ 2) ∂μ ≤ ENNReal.ofReal (t ^ 2)) : |∫ x, f x ∂μ| ≤ t := by
  have h1 : Integrable (fun x => f x ^ 2) μ := by
    refine ⟨(hf.pow_const 2).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun x => sq_nonneg _)]
    exact h.trans_lt ENNReal.ofReal_lt_top
  have h2 : MemLp f 2 μ := (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).2 h1
  have h3 := ProbabilityTheory.variance_nonneg f μ
  rw [ProbabilityTheory.variance_eq_sub h2] at h3
  have h4 : ∫ x, f x ^ 2 ∂μ ≤ t ^ 2 := by
    rw [← ofReal_integral_eq_lintegral_ofReal h1 (ae_of_all _ fun x => sq_nonneg _)] at h
    exact (ENNReal.ofReal_le_ofReal_iff (sq_nonneg t)).1 h
  refine abs_le_of_sq_le_sq ?_ ht
  simp only [Pi.pow_apply] at h3
  linarith

private lemma rot_vlen_unit (a : ℂ) : vlen (fun _ : Unit => a) = ‖a‖ := by
  simp [vlen]

/-- The derivative at angle zero of a polynomial on pairs, at a good pair. -/
private lemma rot_real_deriv {ι : Type*} [Fintype ι] {m : ℕ} (hm : 1 ≤ m) {s : ℝ} (hs : 0 < s)
    (hs1 : s ≤ 1) (q : MvPolynomial (ι ⊕ ι) ℝ) (hq : q.totalDegree ≤ m) :
    ∃ F : Set ((ι → ℝ) × (ι → ℝ)), ((stdGauss ι).prod (stdGauss ι)) F ≤
        ENNReal.ofReal (12 * m * s) ∧ ∀ x ∉ F, ∀ d : ℝ,
      HasDerivAt (fun θ : ℝ => MvPolynomial.eval (Sum.elim
        (fun i => x.1 i * Real.cos θ + x.2 i * Real.sin θ)
        (fun i => -x.1 i * Real.sin θ + x.2 i * Real.cos θ)) q) d 0 →
      |d| ≤ 8192 * m ^ 2 / s * |MvPolynomial.eval (Sum.elim x.1 x.2) q| := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hev : ∀ v : ι ⊕ ι → ℝ, MvPolynomial.eval (cvec v) (MvPolynomial.map Complex.ofRealHom q) =
      ((MvPolynomial.eval v q : ℝ) : ℂ) := by
    intro v
    change _ = Complex.ofRealHom (MvPolynomial.eval v q)
    rw [MvPolynomial.eval_map, ← MvPolynomial.eval₂_id, MvPolynomial.hom_eval₂]
    congr 1
  have hdeg : (MvPolynomial.map Complex.ofRealHom q).totalDegree ≤ m :=
    (rot_map_degree _ q).trans hq
  have horb := rot_orbit hm hs hs1 (fun _ : Unit => MvPolynomial.map Complex.ofRealHom q)
    fun _ => hdeg
  simp only [rot_vlen_unit, hev] at horb
  refine ⟨_, horb, fun x hx d hd => ?_⟩
  refine hd.le_of_lip' (by positivity) ?_
  have hball : Metric.ball (0 : ℝ) (s / (8192 * (m : ℝ) ^ 2)) ∈ nhds (0 : ℝ) :=
    Metric.ball_mem_nhds _ (by positivity)
  filter_upwards [hball] with θ hθ
  rw [mem_ball_zero_iff, lt_div_iff₀ (by positivity)] at hθ
  have h2 : (fun i => cvec (Sum.elim x.1 x.2) i * Complex.cos θ +
      cvec (Sum.elim x.2 (-x.1)) i * Complex.sin θ) = cvec (Sum.elim
        (fun i => x.1 i * Real.cos θ + x.2 i * Real.sin θ)
        (fun i => -x.1 i * Real.sin θ + x.2 i * Real.cos θ)) := by
    funext i
    cases i <;> simp [cvec]
    ring
  simp only [Real.cos_zero, Real.sin_zero, mul_one, mul_zero, add_zero, zero_add, sub_zero]
  by_contra hcon
  refine hx ⟨(θ : ℂ), by rw [Complex.norm_real]; linarith, ?_⟩
  rw [h2, hev, ← Complex.ofReal_sub, Complex.norm_real, Complex.norm_real,
    Complex.norm_real, Real.norm_eq_abs (MvPolynomial.eval (Sum.elim x.1 x.2) q)]
  exact lt_of_eq_of_lt (by ring) (not_le.1 hcon)

/-- The derivative of a quotient of polynomials along a path. -/
private lemma rot_quot {ι : Type*} [Fintype ι] (N 𝒟 : MvPolynomial ι ℝ) (x : ℝ → ι → ℝ)
    (x' : ι → ℝ) (τ : ℝ) (h : ∀ i, HasDerivAt (fun s => x s i) (x' i) τ)
    (h0 : MvPolynomial.eval (x τ) 𝒟 ≠ 0) :
    HasDerivAt (fun s => MvPolynomial.eval (x s) N / MvPolynomial.eval (x s) 𝒟)
      (∑ l, x' l * ((MvPolynomial.eval (x τ) (MvPolynomial.pderiv l N) * MvPolynomial.eval (x τ) 𝒟 -
        MvPolynomial.eval (x τ) N * MvPolynomial.eval (x τ) (MvPolynomial.pderiv l 𝒟)) /
          MvPolynomial.eval (x τ) 𝒟 ^ 2)) τ := by
  convert (rot_chain N x x' τ h).div (rot_chain 𝒟 x x' τ h) h0 using 1
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_div]
  exact Finset.sum_congr rfl fun l _ => by ring

private lemma rot_eval_diff {ι : Type*} [Finite ι] (N : MvPolynomial ι ℝ) :
    Differentiable ℝ fun X : ι → ℝ => MvPolynomial.eval X N := by
  cases nonempty_fintype ι
  induction N using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p k hp =>
    simp only [map_mul, MvPolynomial.eval_X]
    exact hp.mul (differentiable_apply k)

/-- The Gaussian divergence of a rational field in terms of the partial derivatives. -/
private lemma rot_gaussDiv {ι : Type*} [Fintype ι] [DecidableEq ι] (N : ι → MvPolynomial ι ℝ)
    (𝒟 : MvPolynomial ι ℝ) (h0 : ∀ X, MvPolynomial.eval X 𝒟 ≠ 0) (X : ι → ℝ) :
    gaussDiv (fun X i => MvPolynomial.eval X (N i) / MvPolynomial.eval X 𝒟) X =
      (∑ i, (MvPolynomial.eval X (MvPolynomial.pderiv i (N i)) * MvPolynomial.eval X 𝒟 -
        MvPolynomial.eval X (N i) * MvPolynomial.eval X (MvPolynomial.pderiv i 𝒟)) /
          MvPolynomial.eval X 𝒟 ^ 2) -
      ∑ i, X i * (MvPolynomial.eval X (N i) / MvPolynomial.eval X 𝒟) := by
  rw [gaussDiv, Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  set b : (ι → ℝ) → ι → ℝ := fun X i => MvPolynomial.eval X (N i) / MvPolynomial.eval X 𝒟 with hb
  have hbd : DifferentiableAt ℝ b X := by
    refine differentiableAt_pi.2 fun k => ?_
    have h1 := rot_eval_diff (N k) X
    have h2 := rot_eval_diff 𝒟 X
    simp only [hb, div_eq_mul_inv]
    exact h1.fun_mul (h2.fun_inv (h0 X))
  have hx : HasDerivAt (fun s : ℝ => X + s • (Pi.single i 1 : ι → ℝ)) (Pi.single i 1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single i 1 : ι → ℝ)).const_add X
  have hx0 : X + (0 : ℝ) • (Pi.single i 1 : ι → ℝ) = X := by simp
  have h1 : HasDerivAt (fun s : ℝ => b (X + s • (Pi.single i 1 : ι → ℝ)))
      (fderiv ℝ b X (Pi.single i 1)) 0 := by
    have h3 : HasFDerivAt b (fderiv ℝ b X) (X + (0 : ℝ) • (Pi.single i 1 : ι → ℝ)) := by
      rw [hx0]
      exact hbd.hasFDerivAt
    exact h3.comp_hasDerivAt (0 : ℝ) hx
  have h2 := rot_quot (N i) 𝒟 (fun s : ℝ => X + s • (Pi.single i 1 : ι → ℝ)) (Pi.single i 1) 0
    (hasDerivAt_pi.1 hx) (h0 _)
  rw [(hasDerivAt_pi.1 h1 i).unique h2]
  simp only [hx0]
  rw [Finset.sum_eq_single i]
  · simp
  · intro l _ hl
    simp [Pi.single_eq_of_ne hl]
  · simp

/-- The derivative at angle zero of `W_θᵀ b(X_θ)`, relative to its value. -/
private lemma rot_quotient_deriv {ι : Type*} [Fintype ι] {m : ℕ} (hm : 1 ≤ m) {s : ℝ} (hs : 0 < s)
    (hs1 : s ≤ 1) (N : ι → MvPolynomial ι ℝ) (𝒟 : MvPolynomial ι ℝ)
    (hN : ∀ i, (N i).totalDegree + 1 ≤ m) (h𝒟 : 𝒟.totalDegree ≤ m)
    (h0 : ∀ X, MvPolynomial.eval X 𝒟 ≠ 0) :
    ∃ F F' : Set ((ι → ℝ) × (ι → ℝ)),
      ((stdGauss ι).prod (stdGauss ι)) F ≤ ENNReal.ofReal (12 * m * s) ∧
      ((stdGauss ι).prod (stdGauss ι)) F' ≤ ENNReal.ofReal (12 * m * s) ∧
      ∀ X W : ι → ℝ, (X, W) ∉ F → (X, W) ∉ F' →
        |(∑ i, ∑ l, (MvPolynomial.eval X (MvPolynomial.pderiv l (N i)) * MvPolynomial.eval X 𝒟 -
          MvPolynomial.eval X (N i) * MvPolynomial.eval X (MvPolynomial.pderiv l 𝒟)) /
            MvPolynomial.eval X 𝒟 ^ 2 * (W i * W l)) -
          ∑ i, X i * (MvPolynomial.eval X (N i) / MvPolynomial.eval X 𝒟)| ≤
        2 * (8192 * m ^ 2 / s) *
          |∑ i, W i * (MvPolynomial.eval X (N i) / MvPolynomial.eval X 𝒟)| := by
  set qS : MvPolynomial (ι ⊕ ι) ℝ :=
    ∑ i, MvPolynomial.X (Sum.inr i) * MvPolynomial.rename Sum.inl (N i) with hqS
  have hqSdeg : qS.totalDegree ≤ m := MvPolynomial.totalDegree_finsetSum_le fun i _ =>
    (MvPolynomial.totalDegree_mul _ _).trans (by
      rw [MvPolynomial.totalDegree_X, add_comm]
      exact (Nat.add_le_add_right (MvPolynomial.totalDegree_rename_le _ _) 1).trans (hN i))
  obtain ⟨F, hF1, hF2⟩ := rot_real_deriv hm hs hs1 qS hqSdeg
  obtain ⟨F', hF'1, hF'2⟩ := rot_real_deriv hm hs hs1 (MvPolynomial.rename Sum.inl 𝒟)
    ((MvPolynomial.totalDegree_rename_le _ _).trans h𝒟)
  refine ⟨F, F', hF1, hF'1, fun X W h1 h2 => ?_⟩
  set L := 8192 * (m : ℝ) ^ 2 / s with hL
  set Xt : ℝ → ι → ℝ := fun θ i => X i * Real.cos θ + W i * Real.sin θ with hXt
  set Wt : ℝ → ι → ℝ := fun θ i => -X i * Real.sin θ + W i * Real.cos θ with hWt
  have hXt0 : Xt 0 = X := by
    funext i
    simp [hXt]
  have hWt0 : Wt 0 = W := by
    funext i
    simp [hWt]
  have hXd : ∀ i, HasDerivAt (fun θ => Xt θ i) (W i) 0 := fun i => by
    have := ((Real.hasDerivAt_cos 0).const_mul (X i)).fun_add
      ((Real.hasDerivAt_sin 0).const_mul (W i))
    simpa using this
  have hWd : ∀ i, HasDerivAt (fun θ => Wt θ i) (-X i) 0 := fun i => by
    have := ((Real.hasDerivAt_sin 0).const_mul (-X i)).fun_add
      ((Real.hasDerivAt_cos 0).const_mul (W i))
    simpa [hWt] using this
  set J : ι → ι → ℝ := fun i l =>
    (MvPolynomial.eval X (MvPolynomial.pderiv l (N i)) * MvPolynomial.eval X 𝒟 -
      MvPolynomial.eval X (N i) * MvPolynomial.eval X (MvPolynomial.pderiv l 𝒟)) /
        MvPolynomial.eval X 𝒟 ^ 2 with hJ
  set Bt : ℝ → ℝ := fun θ =>
    ∑ i, Wt θ i * (MvPolynomial.eval (Xt θ) (N i) / MvPolynomial.eval (Xt θ) 𝒟) with hBt
  have hB : HasDerivAt Bt (∑ i, (-X i * (MvPolynomial.eval X (N i) / MvPolynomial.eval X 𝒟) +
      W i * ∑ l, W l * J i l)) 0 := by
    refine HasDerivAt.fun_sum fun i _ => ?_
    have h3 := (hWd i).mul (rot_quot (N i) 𝒟 Xt W 0 hXd (h0 _))
    simp only [hXt0, hWt0] at h3
    exact h3
  have hD := rot_chain 𝒟 Xt W 0 hXd
  set B' := ∑ i, (-X i * (MvPolynomial.eval X (N i) / MvPolynomial.eval X 𝒟) +
      W i * ∑ l, W l * J i l) with hB'
  set D' := ∑ i, W i * MvPolynomial.eval (Xt 0) (MvPolynomial.pderiv i 𝒟) with hD'
  have hSval : ∀ θ, MvPolynomial.eval (Sum.elim (Xt θ) (Wt θ)) qS =
      Bt θ * MvPolynomial.eval (Xt θ) 𝒟 := by
    intro θ
    rw [hqS, map_sum, hBt, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, MvPolynomial.eval_X, MvPolynomial.eval_rename, Sum.elim_comp_inl, Sum.elim_inr,
      mul_assoc, div_mul_cancel₀ _ (h0 _)]
  have hDval : ∀ θ, MvPolynomial.eval (Sum.elim (Xt θ) (Wt θ)) (MvPolynomial.rename Sum.inl 𝒟) =
      MvPolynomial.eval (Xt θ) 𝒟 := by
    intro θ
    rw [MvPolynomial.eval_rename, Sum.elim_comp_inl]
  have h3 := hF2 (X, W) h1 (B' * MvPolynomial.eval (Xt 0) 𝒟 + Bt 0 * D') (by
    have h4 := hB.mul hD
    exact h4.congr_of_eventuallyEq (Filter.Eventually.of_forall hSval))
  have h4 := hF'2 (X, W) h2 D' (hD.congr_of_eventuallyEq (Filter.Eventually.of_forall hDval))
  have h5 := hSval 0
  have h6 := hDval 0
  rw [hXt0, hWt0] at h5 h6
  simp only at h3 h4
  rw [h5, abs_mul] at h3
  rw [h6] at h4
  rw [hXt0] at h3
  have hBt0 : Bt 0 = ∑ i, W i * (MvPolynomial.eval X (N i) / MvPolynomial.eval X 𝒟) := by
    simp only [hBt, hXt0, hWt0]
  have hB'e : B' = (∑ i, ∑ l, J i l * (W i * W l)) -
      ∑ i, X i * (MvPolynomial.eval X (N i) / MvPolynomial.eval X 𝒟) := by
    rw [hB', ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    have : ∑ l, J i l * (W i * W l) = ∑ l, W i * (W l * J i l) :=
      Finset.sum_congr rfl fun l _ => by ring
    rw [this]
    ring
  rw [← hB'e, ← hBt0]
  have hpos : 0 < |MvPolynomial.eval X 𝒟| := abs_pos.2 (h0 X)
  refine le_of_mul_le_mul_right ?_ hpos
  have h7 : |B'| * |MvPolynomial.eval X 𝒟| ≤
      |B' * MvPolynomial.eval X 𝒟 + Bt 0 * D'| + |Bt 0| * |D'| := by
    rw [← abs_mul, ← abs_mul]
    have e : B' * MvPolynomial.eval X 𝒟 =
        (B' * MvPolynomial.eval X 𝒟 + Bt 0 * D') - Bt 0 * D' := by ring
    calc _ = |(B' * MvPolynomial.eval X 𝒟 + Bt 0 * D') - Bt 0 * D'| := by rw [← e]
      _ ≤ _ := abs_sub _ _
  have h8 := mul_le_mul_of_nonneg_left h4 (abs_nonneg (Bt 0))
  linarith

/-- The Gaussian divergence of a rational field at retained points, end of §29.2 [sub:map-2]. -/
theorem poly_divergence (p D : ℝ) (hD : 0 < D) : ∃ C u₀ : ℝ, 0 < C ∧ ∀ u : ℝ, u₀ ≤ u →
    ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (m : ℕ), (m : ℝ) ≤ u ^ p →
    ∀ (num : ι → MvPolynomial ι ℝ) (den : MvPolynomial ι ℝ), (∀ i, (num i).totalDegree ≤ m) →
    den.totalDegree ≤ m → (∀ X, MvPolynomial.eval X den ≠ 0) →
    let b : (ι → ℝ) → ι → ℝ := fun X i => MvPolynomial.eval X (num i) / MvPolynomial.eval X den
    ∃ Ret : Set (ι → ℝ), MeasurableSet Ret ∧ stdGauss ι Retᶜ ≤ ENNReal.ofReal (u ^ (-D)) ∧
      ∀ X ∈ Ret, |gaussDiv b X| ≤ u ^ C * vlen (b X) := by
  obtain ⟨C₂, hC₂, hmom⟩ := poly_second_moment
  set e := max p 1 + 1 with he
  have he2 : 2 ≤ e := by linarith [le_max_right p 1]
  set c₀ := D + e + 1 with hc₀
  have hc₀0 : 0 < c₀ := by positivity
  set A := (C₂ * (2 : ℕ)) ^ (C₂ * (2 : ℕ)) * (8 * 8192) with hA
  have hA0 : 0 < A := by positivity
  refine ⟨2 * e + c₀ + 1, max A 768, by positivity, fun u hu ι _ _ n hn num den hnum hden h0 => ?_⟩
  intro b
  have huA : A ≤ u := (le_max_left _ _).trans hu
  have hu2 : 768 ≤ u := (le_max_right _ _).trans hu
  have hu0 : 0 < u := by linarith
  have hu1 : 1 ≤ u := by linarith
  have hpq : u ^ p ≤ u ^ (max p 1) := Real.rpow_le_rpow_of_exponent_le hu1 (le_max_left _ _)
  have hq1 : 1 ≤ u ^ (max p 1) := Real.one_le_rpow hu1 (zero_le_one.trans (le_max_right _ _))
  have hue : u ^ e = u ^ (max p 1) * u := by rw [he, Real.rpow_add hu0, Real.rpow_one]
  set m := n + 1 with hm
  have hm0 : (0 : ℝ) < m := by positivity
  have hme : (m : ℝ) ≤ u ^ e := by rw [hue, hm]; push_cast; nlinarith
  have hprob := rot_prob ι
  set s := u ^ (-c₀) with hs
  have hs0 : 0 < s := Real.rpow_pos_of_pos hu0 _
  have hs1 : s ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hu1 (by linarith)
  obtain ⟨F, F', hF, hF', hG⟩ := rot_quotient_deriv (m := m) (by omega) hs0 hs1 num den
    (fun i => Nat.add_le_add_right (hnum i) 1) (hden.trans (Nat.le_succ n)) h0
  obtain ⟨Ret, hR1, hR2, hR3⟩ := rot_slice hF
  obtain ⟨Ret', hR'1, hR'2, hR'3⟩ := rot_slice hF'
  refine ⟨Ret ∩ Ret', hR1.inter hR'1, ?_, fun X hX => ?_⟩
  · rw [Set.compl_inter]
    refine (measure_union_le _ _).trans ((add_le_add hR2 hR'2).trans ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : u ^ e * s = u ^ (-D) * u⁻¹ := by
      rw [hs, ← Real.rpow_neg_one u, ← Real.rpow_add hu0, ← Real.rpow_add hu0]
      congr 1
      rw [hc₀]
      ring
    have h2 : (768 : ℝ) * u⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one hu0]
      linarith
    have h3 : 0 < u ^ (-D) := Real.rpow_pos_of_pos hu0 _
    calc _ = 768 * (m * s) := by ring
      _ ≤ 768 * (u ^ e * s) := by gcongr
      _ = u ^ (-D) * (768 * u⁻¹) := by rw [h1]; ring
      _ ≤ u ^ (-D) := mul_le_of_le_one_right h3.le h2
  set L := 8192 * (m : ℝ) ^ 2 / s with hL
  have hL0 : 0 ≤ L := by positivity
  have hb0 : 0 ≤ vlen (b X) := rot_vlen_nonneg _
  set J : ι → ι → ℝ := fun i l =>
    (MvPolynomial.eval X (MvPolynomial.pderiv l (num i)) * MvPolynomial.eval X den -
      MvPolynomial.eval X (num i) * MvPolynomial.eval X (MvPolynomial.pderiv l den)) /
        MvPolynomial.eval X den ^ 2 with hJ
  set c := ∑ i, X i * b X i with hc
  set g : (ι → ℝ) → ℝ := fun W => (∑ i, ∑ l, J i l * (W i * W l)) - c with hg
  have hgc : Continuous g := by
    simp only [hg]
    fun_prop
  -- the tail of the linear form `Wᵀ b(X)`
  have hlin : stdGauss ι {W | 4 * vlen (b X) < |∑ i, W i * b X i|} ≤ 1 / 16 := by
    refine rot_markov (stdGauss ι) (f := fun W : ι → ℝ => |∑ i, W i * b X i|)
      (by fun_prop) hb0 ?_
    have h1 : ∀ W : ι → ℝ, |∑ i, W i * b X i| ^ 2 =
        (∑ i, ∑ l, b X i * b X l * (W i * W l)) - 0 := by
      intro W
      rw [sq_abs, sq, Finset.sum_mul_sum, sub_zero]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => by ring
    obtain ⟨h2, h3⟩ := rot_quad_mean (fun i l => b X i * b X l) 0
    simp_rw [h1]
    rw [← ofReal_integral_eq_lintegral_ofReal h2 (ae_of_all _ fun W =>
      (sq_nonneg _).trans_eq (h1 W)), h3, rot_vlen_sq]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    rw [sub_zero]
    exact Finset.sum_congr rfl fun i _ => by rw [Real.norm_eq_abs, sq_abs, sq]
  -- the tail of the derivative at angle zero
  set P : (ι → ℂ) → Unit → ℂ := fun Y _ =>
    (∑ i, ∑ l, (J i l : ℂ) * (Y i * Y l)) - (c : ℂ) with hP
  have hPp : PolyMap 2 P := by
    refine ⟨fun _ => (∑ i, ∑ l, MvPolynomial.C (J i l : ℂ) *
      (MvPolynomial.X i * MvPolynomial.X l)) - MvPolynomial.C (c : ℂ), fun _ => ?_, fun Y _ => ?_⟩
    · refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ (by simp))
      refine MvPolynomial.totalDegree_finsetSum_le fun i _ =>
        MvPolynomial.totalDegree_finsetSum_le fun l _ => ?_
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      rw [MvPolynomial.totalDegree_C, zero_add]
      exact (MvPolynomial.totalDegree_mul _ _).trans (by simp [MvPolynomial.totalDegree_X])
    · simp [hP]
  have hPv : ∀ W : ι → ℝ, vlen (P (cvec W)) = |g W| := by
    intro W
    have h1 : P (cvec W) = fun _ => ((g W : ℝ) : ℂ) := by
      funext _
      simp [hP, hg, cvec]
    rw [h1, rot_vlen_unit, Complex.norm_real, Real.norm_eq_abs]
  have htail : polyTail P (2 * L * (4 * vlen (b X))) ≤ 1 / 8 := by
    have hsub : {W | 2 * L * (4 * vlen (b X)) < vlen (P (cvec W))} ⊆
        ({W | (X, W) ∈ F} ∪ {W | (X, W) ∈ F'}) ∪ {W | 4 * vlen (b X) < |∑ i, W i * b X i|} := by
      intro W hW
      by_contra hcon
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt] at hcon
      obtain ⟨⟨h1, h2⟩, h3⟩ := hcon
      have h4 := (hG X W h1 h2).trans (mul_le_mul_of_nonneg_left h3 (by positivity))
      rw [Set.mem_ofPred_eq, hPv] at hW
      exact absurd hW (not_lt.2 h4)
    refine (measure_mono hsub).trans ((measure_union_le _ _).trans
      ((add_le_add (measure_union_le _ _) le_rfl).trans
        ((add_le_add (add_le_add (hR3 X hX.1) (hR'3 X hX.2)) hlin).trans (le_of_eq ?_))))
    have h1 : ∀ k : ℝ, 0 < k → (1 : ENNReal) / ENNReal.ofReal k = ENNReal.ofReal (1 / k) := by
      intro k hk
      rw [ENNReal.ofReal_div_of_pos hk, ENNReal.ofReal_one]
    have h32 := h1 32 (by norm_num)
    have h16 := h1 16 (by norm_num)
    have h8 := h1 8 (by norm_num)
    rw [ENNReal.ofReal_ofNat] at h32 h16 h8
    rw [h32, h16, h8, ← ENNReal.ofReal_add (by norm_num) (by norm_num),
      ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  have hsecond := hmom ι Unit 2 one_le_two P hPp _ (by positivity) htail
  simp_rw [hPv, sq_abs] at hsecond
  have hfin := rot_mean (stdGauss ι) hgc.measurable (by positivity) hsecond
  rw [(rot_quad_mean J c).2, ← rot_gaussDiv num den h0 X] at hfin
  refine hfin.trans ?_
  have h1 : L ≤ 8192 * u ^ (2 * e + c₀) := by
    have h2 : u ^ (2 * e + c₀) = (u ^ e) ^ 2 * u ^ c₀ := by
      rw [Real.rpow_add hu0, mul_comm 2 e, Real.rpow_mul hu0.le]
      norm_num
    have h3 : L = 8192 * (m : ℝ) ^ 2 * u ^ c₀ := by
      rw [hL, hs, Real.rpow_neg hu0.le, div_inv_eq_mul]
    rw [h2, h3, ← mul_assoc]
    gcongr
  calc _ = (C₂ * (2 : ℕ)) ^ (C₂ * (2 : ℕ)) * 8 * L * vlen (b X) := by ring
    _ ≤ (C₂ * (2 : ℕ)) ^ (C₂ * (2 : ℕ)) * 8 * (8192 * u ^ (2 * e + c₀)) * vlen (b X) := by
        gcongr
    _ = A * u ^ (2 * e + c₀) * vlen (b X) := by rw [hA]; ring
    _ ≤ u * u ^ (2 * e + c₀) * vlen (b X) := by gcongr
    _ = _ := by rw [Real.rpow_add_one hu0.ne', mul_comm u]

end AndersonEdge.Chart
