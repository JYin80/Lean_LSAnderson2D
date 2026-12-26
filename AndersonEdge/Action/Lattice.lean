module

public import AndersonEdge.Form.Weight
public import AndersonEdge.Gs.Quartic

/-!
# The action on a mesh

The quotient and the infimum (5.3) [pt:action] on the mesh `h`, the inequality between the fourth
power and the kinetic energy, and the elementary bounds of the infimum. Every mesh `h > 0` is the
unit mesh at another level.
-/

@[expose] public section

open scoped Pointwise

noncomputable section

namespace AndersonEdge

/-- The square of radius `R` centred at the origin, as used in §5.3 [ext:4.3]. -/
def cbox (R : ℕ) : Finset Plane := square (-(R : ℤ), -(R : ℤ)) (2 * R + 1)

/-- The quartic sum `h⁻² Σ |f|⁴` of (5.3) [pt:action]. -/
def meshQuart (h : ℝ) (f : Plane → ℂ) : ℝ := (h ^ 2)⁻¹ * ∑' x, ‖f x‖ ^ 4

/-- The quotient `(τ + d_h(f))² / (2 h⁻² Σ |f|⁴)` of (5.3) [pt:action]. -/
def meshAction (h τ : ℝ) (f : Plane → ℂ) : ℝ := (τ + kinetic h f) ^ 2 / (2 * meshQuart h f)

/-- The infimum `I_h(τ)` of (5.3) [pt:action]; its value at `h = 0` is `2τ/κ_GN`. -/
def meshRate (h τ : ℝ) : ℝ :=
  if h = 0 then 2 * τ / gnConst else sInf (meshAction h τ '' {f | IsUnitVec f})

/-! ### Sums over the lattice -/

/-- A vector in `ℓ²` has summable squared norms. -/
private lemma lattice_summable {f : Plane → ℂ} (hf : Memℓp f 2) :
    Summable fun x => ‖f x‖ ^ 2 := by
  have h := (memℓp_gen_iff (p := 2) (by norm_num)).1 hf
  simpa using h

/-- The squared differences along an injective shift are summable. -/
private lemma lattice_diff_summable {α : Type*} {g : α → ℂ} (hg : Summable fun x => ‖g x‖ ^ 2)
    {σ : α → α} (hσ : Function.Injective σ) : Summable fun x => ‖g (σ x) - g x‖ ^ 2 := by
  refine .of_nonneg_of_le (fun _ => sq_nonneg _) (fun x => ?_)
    (((hg.comp_injective hσ).add hg).mul_left 2)
  have h := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (g (σ x)) (g x)) 2
  exact h.trans add_sq_le

/-- Cauchy–Schwarz for two nonnegative square summable families. -/
private lemma lattice_cauchy {ι : Type*} {u v : ι → ℝ} (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i)
    (su : Summable fun i => u i ^ 2) (sv : Summable fun i => v i ^ 2) :
    Summable (fun i => u i * v i) ∧
      ∑' i, u i * v i ≤ Real.sqrt (∑' i, u i ^ 2) * Real.sqrt (∑' i, v i ^ 2) := by
  have key : ∀ s : Finset ι,
      ∑ i ∈ s, u i * v i ≤ Real.sqrt (∑' i, u i ^ 2) * Real.sqrt (∑' i, v i ^ 2) := fun s =>
    (Real.sum_mul_le_sqrt_mul_sqrt s u v).trans
      (mul_le_mul (Real.sqrt_le_sqrt (su.sum_le_tsum s fun _ _ => sq_nonneg _))
        (Real.sqrt_le_sqrt (sv.sum_le_tsum s fun _ _ => sq_nonneg _))
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have h0 : 0 ≤ fun i => u i * v i := fun i => mul_nonneg (hu i) (hv i)
  exact ⟨summable_of_sum_le h0 key, Real.tsum_le_of_sum_le h0 key⟩

/-- On a line of the lattice `|g(m)|² ≤ (Σ |∂g|²)^{1/2} (Σ |g|²)^{1/2}`. -/
private lemma lattice_line {g : ℤ → ℂ} (hg : Summable fun k => ‖g k‖ ^ 2) (m : ℤ) :
    ‖g m‖ ^ 2 ≤
      Real.sqrt (∑' k, ‖g (k + 1) - g k‖ ^ 2) * Real.sqrt (∑' k, ‖g k‖ ^ 2) := by
  have hg1 : Summable fun k => ‖g (k + 1)‖ ^ 2 := hg.comp_injective (add_left_injective 1)
  have hd : Summable fun k => ‖g (k + 1) - g k‖ ^ 2 :=
    lattice_diff_summable hg (add_left_injective 1)
  have hv : Summable fun k => (‖g (k + 1)‖ + ‖g k‖) ^ 2 :=
    .of_nonneg_of_le (fun _ => sq_nonneg _) (fun _ => add_sq_le) ((hg1.add hg).mul_left 2)
  have hv4 : ∑' k, (‖g (k + 1)‖ + ‖g k‖) ^ 2 ≤ 4 * ∑' k, ‖g k‖ ^ 2 := by
    have e : ∑' k, ‖g (k + 1)‖ ^ 2 = ∑' k, ‖g k‖ ^ 2 :=
      (Equiv.addRight (1 : ℤ)).tsum_eq fun k => ‖g k‖ ^ 2
    refine (hv.tsum_le_tsum (fun _ => add_sq_le) ((hg1.add hg).mul_left 2)).trans_eq ?_
    rw [tsum_mul_left, hg1.tsum_add hg, e]
    ring
  have hw0 : ∀ k, 0 ≤ ‖g (k + 1) - g k‖ * (‖g (k + 1)‖ + ‖g k‖) := fun k => by positivity
  obtain ⟨hw, hwle⟩ := lattice_cauchy (u := fun k => ‖g (k + 1) - g k‖)
    (v := fun k => ‖g (k + 1)‖ + ‖g k‖) (fun _ => norm_nonneg _) (fun _ => by positivity) hd hv
  have hstep : ∀ k, |‖g (k + 1)‖ ^ 2 - ‖g k‖ ^ 2| ≤
      ‖g (k + 1) - g k‖ * (‖g (k + 1)‖ + ‖g k‖) := fun k => by
    have h0 : 0 ≤ ‖g (k + 1)‖ + ‖g k‖ := by positivity
    rw [sq_sub_sq, abs_mul, abs_of_nonneg h0, mul_comm]
    exact mul_le_mul_of_nonneg_right (abs_norm_sub_norm_le _ _) h0
  have hsum : ∀ N : ℕ, 2 * ‖g m‖ ^ 2 ≤ ‖g (m - N)‖ ^ 2 + ‖g (m + N)‖ ^ 2 +
      ∑' k, ‖g (k + 1) - g k‖ * (‖g (k + 1)‖ + ‖g k‖) := by
    intro N
    have t1 : ∑ i ∈ Finset.range N, (‖g (m - N + i + 1)‖ ^ 2 - ‖g (m - N + i)‖ ^ 2) =
        ‖g m‖ ^ 2 - ‖g (m - N)‖ ^ 2 := by
      have h := Finset.sum_range_sub (fun i : ℕ => ‖g (m - N + i)‖ ^ 2) N
      simpa [add_assoc] using h
    have t2 : ∑ i ∈ Finset.range N, (‖g (m + i + 1)‖ ^ 2 - ‖g (m + i)‖ ^ 2) =
        ‖g (m + N)‖ ^ 2 - ‖g m‖ ^ 2 := by
      have h := Finset.sum_range_sub (fun i : ℕ => ‖g (m + i)‖ ^ 2) N
      simpa [add_assoc] using h
    have inj : Function.Injective fun i : ℕ => m - (N : ℤ) + i := fun i j h => by simpa using h
    have t3 := ((hw.comp_injective inj).sum_le_tsum (Finset.range (N + N))
      fun _ _ => hw0 _).trans (tsum_comp_le_tsum_of_inj hw hw0 inj)
    have e : ∀ i : ℕ, m - (N : ℤ) + ((N + i : ℕ) : ℤ) = m + i := fun i => by
      push_cast
      ring
    rw [Finset.sum_range_add] at t3
    simp only [e] at t3
    have s1 := Finset.sum_le_sum (s := Finset.range N) fun i _ =>
      (le_abs_self _).trans (hstep (m - N + i))
    have s2 := Finset.sum_le_sum (s := Finset.range N) fun i _ =>
      (neg_le_abs _).trans (hstep (m + i))
    rw [t1] at s1
    rw [Finset.sum_neg_distrib, t2] at s2
    linarith
  have l1 : Filter.Tendsto (fun N : ℕ => ‖g (m - N)‖ ^ 2) Filter.atTop (nhds 0) :=
    (hg.comp_injective (i := fun N : ℕ => m - (N : ℤ))
      fun i j h => by simpa using h).tendsto_atTop_zero
  have l2 : Filter.Tendsto (fun N : ℕ => ‖g (m + N)‖ ^ 2) Filter.atTop (nhds 0) :=
    (hg.comp_injective (i := fun N : ℕ => m + (N : ℤ))
      fun i j h => by simpa using h).tendsto_atTop_zero
  have l := (l1.add l2).add_const (∑' k, ‖g (k + 1) - g k‖ * (‖g (k + 1)‖ + ‖g k‖))
  rw [add_zero, zero_add] at l
  have h2 := ge_of_tendsto' l hsum
  have h4 : Real.sqrt (4 * ∑' k, ‖g k‖ ^ 2) = 2 * Real.sqrt (∑' k, ‖g k‖ ^ 2) := by
    rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.sqrt_sq zero_le_two]
  have h3 := hwle.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hv4) (Real.sqrt_nonneg _))
  rw [h4] at h3
  linarith

/-- The maxima of `|f|²` over the rows have sum at most `(Σ |∂₁f|²)^{1/2} (Σ |f|²)^{1/2}`. -/
private lemma lattice_rows {f : Plane → ℂ} (hf : Summable fun x => ‖f x‖ ^ 2) :
    ∃ A : ℤ → ℝ, Summable A ∧ (∀ n, 0 ≤ A n) ∧ (∀ x : Plane, ‖f x‖ ^ 2 ≤ A x.2) ∧
      ∑' n, A n ≤
        Real.sqrt (∑' x, ‖f (x + (1, 0)) - f x‖ ^ 2) * Real.sqrt (∑' x, ‖f x‖ ^ 2) := by
  have hd : Summable fun x : Plane => ‖f (x + (1, 0)) - f x‖ ^ 2 :=
    lattice_diff_summable hf (add_left_injective _)
  have hfs := hf.prod_symm
  have hds := hd.prod_symm
  have hD : Summable fun n : ℤ => ∑' m : ℤ, ‖f ((m, n) + (1, 0)) - f (m, n)‖ ^ 2 := hds.prod
  have hM : Summable fun n : ℤ => ∑' m : ℤ, ‖f (m, n)‖ ^ 2 := hfs.prod
  have eD : ∑' n : ℤ, ∑' m : ℤ, ‖f ((m, n) + (1, 0)) - f (m, n)‖ ^ 2 =
      ∑' x, ‖f (x + (1, 0)) - f x‖ ^ 2 :=
    hds.tsum_prod.symm.trans
      ((Equiv.prodComm ℤ ℤ).tsum_eq fun x => ‖f (x + (1, 0)) - f x‖ ^ 2)
  have eM : ∑' n : ℤ, ∑' m : ℤ, ‖f (m, n)‖ ^ 2 = ∑' x, ‖f x‖ ^ 2 :=
    hfs.tsum_prod.symm.trans ((Equiv.prodComm ℤ ℤ).tsum_eq fun x => ‖f x‖ ^ 2)
  have hD0 : ∀ n : ℤ, 0 ≤ ∑' m : ℤ, ‖f ((m, n) + (1, 0)) - f (m, n)‖ ^ 2 := fun _ =>
    tsum_nonneg fun _ => sq_nonneg _
  have hM0 : ∀ n : ℤ, 0 ≤ ∑' m : ℤ, ‖f (m, n)‖ ^ 2 := fun _ => tsum_nonneg fun _ => sq_nonneg _
  obtain ⟨hA, hAle⟩ := lattice_cauchy
    (u := fun n : ℤ => Real.sqrt (∑' m : ℤ, ‖f ((m, n) + (1, 0)) - f (m, n)‖ ^ 2))
    (v := fun n : ℤ => Real.sqrt (∑' m : ℤ, ‖f (m, n)‖ ^ 2))
    (fun _ => Real.sqrt_nonneg _) (fun _ => Real.sqrt_nonneg _)
    (by simpa only [Real.sq_sqrt (hD0 _)] using hD)
    (by simpa only [Real.sq_sqrt (hM0 _)] using hM)
  simp only [Real.sq_sqrt (hD0 _), Real.sq_sqrt (hM0 _), eD, eM] at hAle
  refine ⟨_, hA, fun _ => mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), fun x => ?_, hAle⟩
  obtain ⟨m, n⟩ := x
  have hrow : Summable fun k : ℤ => ‖f (k, n)‖ ^ 2 :=
    hf.comp_injective (i := fun k : ℤ => (k, n)) fun a b h => (Prod.ext_iff.1 h).1
  simpa only [Prod.mk_add_mk, add_zero] using lattice_line hrow m

/-- `Σ |f|⁴ ≤ ½ (Σ |f|²) (Σ |∂f|²)` on the lattice. -/
private lemma lattice_quartic {f : Plane → ℂ} (hf : Summable fun x => ‖f x‖ ^ 2) :
    ∑' x, ‖f x‖ ^ 4 ≤ 1 / 2 * (∑' x, ‖f x‖ ^ 2) * latticeDirichlet f := by
  obtain ⟨A, hA, hA0, hAf, hAs⟩ := lattice_rows hf
  obtain ⟨B, hB, hB0, hBf, hBs⟩ := lattice_rows (f := fun x => f x.swap) hf.prod_symm
  have eD : ∑' x : Plane, ‖f (x + (1, 0)).swap - f x.swap‖ ^ 2 =
      ∑' x, ‖f (x + (0, 1)) - f x‖ ^ 2 := by
    simp only [Prod.swap_add, Prod.swap_prod_mk]
    exact (Equiv.prodComm ℤ ℤ).tsum_eq fun x => ‖f (x + (0, 1)) - f x‖ ^ 2
  have eM : ∑' x : Plane, ‖f x.swap‖ ^ 2 = ∑' x, ‖f x‖ ^ 2 :=
    (Equiv.prodComm ℤ ℤ).tsum_eq fun x => ‖f x‖ ^ 2
  rw [eD, eM] at hBs
  have hBf' : ∀ x : Plane, ‖f x‖ ^ 2 ≤ B x.1 := fun x => by
    simpa only [Prod.swap_swap, Prod.snd_swap] using hBf x.swap
  have hd1 : Summable fun x : Plane => ‖f (x + (1, 0)) - f x‖ ^ 2 :=
    lattice_diff_summable hf (add_left_injective _)
  have hd2 : Summable fun x : Plane => ‖f (x + (0, 1)) - f x‖ ^ 2 :=
    lattice_diff_summable hf (add_left_injective _)
  have eL : latticeDirichlet f =
      (∑' x, ‖f (x + (1, 0)) - f x‖ ^ 2) + ∑' x, ‖f (x + (0, 1)) - f x‖ ^ 2 :=
    hd1.tsum_add hd2
  rw [eL]
  have hD1 : 0 ≤ ∑' x : Plane, ‖f (x + (1, 0)) - f x‖ ^ 2 := tsum_nonneg fun _ => sq_nonneg _
  have hD2 : 0 ≤ ∑' x : Plane, ‖f (x + (0, 1)) - f x‖ ^ 2 := tsum_nonneg fun _ => sq_nonneg _
  have hM : 0 ≤ ∑' x : Plane, ‖f x‖ ^ 2 := tsum_nonneg fun _ => sq_nonneg _
  generalize (∑' x : Plane, ‖f (x + (1, 0)) - f x‖ ^ 2) = D1 at hAs hD1 ⊢
  generalize (∑' x : Plane, ‖f (x + (0, 1)) - f x‖ ^ 2) = D2 at hBs hD2 ⊢
  refine Real.tsum_le_of_sum_le (fun _ => by positivity) fun s => ?_
  have h1 : ∑ x ∈ s, ‖f x‖ ^ 4 ≤
      (∑ m ∈ s.image Prod.fst, B m) * ∑ n ∈ s.image Prod.snd, A n := by
    rw [Finset.sum_mul_sum, ← Finset.sum_product']
    refine le_trans (Finset.sum_le_sum fun x _ => ?_)
      (Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_product
        fun x _ _ => mul_nonneg (hB0 _) (hA0 _))
    rw [show ‖f x‖ ^ 4 = ‖f x‖ ^ 2 * ‖f x‖ ^ 2 by ring]
    exact mul_le_mul (hBf' x) (hAf x) (sq_nonneg _) (hB0 _)
  have h2 := (hB.sum_le_tsum (s.image Prod.fst) fun _ _ => hB0 _).trans hBs
  have h3 := (hA.sum_le_tsum (s.image Prod.snd) fun _ _ => hA0 _).trans hAs
  refine (h1.trans (mul_le_mul h2 h3 (Finset.sum_nonneg fun _ _ => hA0 _) (by positivity))).trans ?_
  have h4 := two_mul_le_add_sq (Real.sqrt D1) (Real.sqrt D2)
  rw [Real.sq_sqrt hD1, Real.sq_sqrt hD2] at h4
  have h5 := Real.sq_sqrt hM
  have h6 := mul_le_mul_of_nonneg_left h4 hM
  linear_combination (1 / 2 : ℝ) * h6 +
    (Real.sqrt D1 * Real.sqrt D2) * h5

/-! ### The quotient -/

/-- The kinetic energy at mesh `h` is `h⁻²` times the form of Theorem 7 [main:lattice]. -/
private lemma lattice_kinetic_eq (h : ℝ) (f : Plane → ℂ) :
    kinetic h f = (h ^ 2)⁻¹ * latticeDirichlet f := by
  rw [kinetic, latticeDirichlet]

/-- The kinetic energy is nonnegative. -/
private lemma lattice_kinetic_nonneg (h : ℝ) (f : Plane → ℂ) : 0 ≤ kinetic h f :=
  mul_nonneg (inv_nonneg.2 (sq_nonneg _))
    (tsum_nonneg fun _ => add_nonneg (sq_nonneg _) (sq_nonneg _))

/-- The quartic sum is nonnegative. -/
private lemma lattice_quart_nonneg (h : ℝ) (f : Plane → ℂ) : 0 ≤ meshQuart h f :=
  mul_nonneg (inv_nonneg.2 (sq_nonneg _)) (tsum_nonneg fun _ => by positivity)

/-- The quotient is nonnegative. -/
private lemma lattice_action_nonneg (h τ : ℝ) (f : Plane → ℂ) : 0 ≤ meshAction h τ f :=
  div_nonneg (sq_nonneg _) (mul_nonneg zero_le_two (lattice_quart_nonneg h f))

/-- The quartic sum of a unit vector is positive. -/
private lemma lattice_quart_pos {h : ℝ} (hh : h ≠ 0) {f : Plane → ℂ} (hf : IsUnitVec f) :
    0 < meshQuart h f := by
  have hs := lattice_summable hf.1
  have h4 : Summable fun x => ‖f x‖ ^ 4 := by
    refine .of_nonneg_of_le (fun _ => by positivity) (fun x => ?_)
      (hs.mul_left (∑' y, ‖f y‖ ^ 2))
    rw [show ‖f x‖ ^ 4 = ‖f x‖ ^ 2 * ‖f x‖ ^ 2 by ring]
    exact mul_le_mul_of_nonneg_right (hs.le_tsum x fun _ _ => sq_nonneg _) (sq_nonneg _)
  obtain ⟨x, hx⟩ : ∃ x, f x ≠ 0 := by
    by_contra h0
    push Not at h0
    have h1 := hf.2
    simp [h0] at h1
  have h0 : 0 < h ^ 2 := by positivity
  exact mul_pos (inv_pos.2 h0)
    (h4.tsum_pos (fun _ => by positivity) x (pow_pos (norm_pos_iff.2 hx) 4))

/-- For a unit vector the quartic sum is at most half of the kinetic energy. -/
private lemma lattice_quart_unit {h : ℝ} (hh : h ≠ 0) {f : Plane → ℂ} (hf : IsUnitVec f) :
    meshQuart h f ≤ 1 / 2 * kinetic h f := by
  have h1 := lattice_quartic (lattice_summable hf.1)
  rw [hf.2, mul_one] at h1
  have h0 : 0 < h ^ 2 := by positivity
  rw [lattice_kinetic_eq, mul_left_comm]
  exact mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 h0.le)

/-- At a mesh `h ≠ 0` the infimum is a lower bound for unit vectors. -/
private lemma lattice_rate_le {h : ℝ} (hh : h ≠ 0) (τ : ℝ) {f : Plane → ℂ} (hf : IsUnitVec f) :
    meshRate h τ ≤ meshAction h τ f := by
  rw [meshRate, ite_eq_right hh]
  exact csInf_le ⟨0, by rintro _ ⟨g, -, rfl⟩; exact lattice_action_nonneg h τ g⟩ ⟨f, hf, rfl⟩

/-- The point mass at the origin is a unit vector. -/
private lemma lattice_single_unit : IsUnitVec (Pi.single (0 : Plane) (1 : ℂ)) := by
  have h : HasSum (fun y => ‖(Pi.single (0 : Plane) (1 : ℂ) : Plane → ℂ) y‖ ^ 2) 1 := by
    refine (hasSum_ite_eq (0 : Plane) (1 : ℝ)).congr_fun fun y => ?_
    by_cases hy : y = 0 <;> simp [hy]
  exact ⟨memℓp_gen (by simpa using h.summable), h.tsum_eq⟩

/-- At a mesh `h ≠ 0` a lower bound of the quotient on unit vectors bounds the infimum. -/
private lemma lattice_le_rate {h τ c : ℝ} (hh : h ≠ 0)
    (hc : ∀ f, IsUnitVec f → c ≤ meshAction h τ f) : c ≤ meshRate h τ := by
  rw [meshRate, ite_eq_right hh]
  exact le_csInf ⟨_, _, lattice_single_unit, rfl⟩ (by rintro _ ⟨f, hf, rfl⟩; exact hc f hf)

/-- The squared differences of the point mass along a nonzero shift have sum `2`. -/
private lemma lattice_single_diff {e : Plane} (he : e ≠ 0) :
    HasSum (fun x => ‖(Pi.single (0 : Plane) (1 : ℂ) : Plane → ℂ) (x + e) -
      (Pi.single (0 : Plane) (1 : ℂ) : Plane → ℂ) x‖ ^ 2) 2 := by
  have h := (hasSum_ite_eq (-e) (1 : ℝ)).add (hasSum_ite_eq (0 : Plane) (1 : ℝ))
  rw [one_add_one_eq_two] at h
  refine h.congr_fun fun x => ?_
  have h0 : (-e : Plane) ≠ 0 := neg_ne_zero.2 he
  by_cases h1 : x = 0
  · subst h1
    simp [he, h0.symm]
  by_cases h2 : x = -e
  · subst h2
    simp [he]
  have h3 : x + e ≠ 0 := fun h => h2 (eq_neg_of_add_eq_zero_left h)
  simp [h1, h2, h3]

/-- The point mass has `Σ |∂f|² = 4`. -/
private lemma lattice_single_dirichlet :
    latticeDirichlet (Pi.single (0 : Plane) (1 : ℂ)) = 4 := by
  have h1 := lattice_single_diff (e := (1, 0)) (by simp [Prod.ext_iff])
  have h2 := lattice_single_diff (e := (0, 1)) (by simp [Prod.ext_iff])
  rw [latticeDirichlet, (h1.add h2).tsum_eq]
  norm_num

/-- The point mass has `Σ |f|⁴ = 1`. -/
private lemma lattice_single_quart :
    ∑' x, ‖(Pi.single (0 : Plane) (1 : ℂ) : Plane → ℂ) x‖ ^ 4 = 1 := by
  refine ((hasSum_ite_eq (0 : Plane) (1 : ℝ)).congr_fun fun y => ?_).tsum_eq
  by_cases hy : y = 0 <;> simp [hy]

/-! ### The statements -/

/-- The inequality between the fourth power and the kinetic energy in the proof of Lemma 14
[pt:compact], with the constant `1/2`. -/
theorem meshQuart_le {h : ℝ} (hh : 0 < h) {f : Plane → ℂ} (hf : Memℓp f 2) :
    meshQuart h f ≤ 1 / 2 * mass f * kinetic h f := by
  have h1 := lattice_quartic (lattice_summable hf)
  have h0 : 0 < h ^ 2 := by positivity
  rw [lattice_kinetic_eq, mul_left_comm]
  exact mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 h0.le)

/-- Scaling in (5.3) [pt:action]: the mesh `h` at the level `τ` is the unit mesh at the level
`h² τ`. -/
theorem meshRate_scale {h : ℝ} (hh : 0 < h) (τ : ℝ) :
    meshRate h τ = (h ^ 2)⁻¹ * latticeRate (h ^ 2 * τ) ∧
      ∀ f, meshAction h τ f = (h ^ 2)⁻¹ * latticeAction (h ^ 2 * τ) f := by
  have hc : h ^ 2 ≠ 0 := pow_ne_zero 2 hh.ne'
  have key : ∀ f, meshAction h τ f = (h ^ 2)⁻¹ * latticeAction (h ^ 2 * τ) f := fun f => by
    have e : h ^ 2 * τ + latticeDirichlet f = h ^ 2 * (τ + kinetic h f) := by
      rw [lattice_kinetic_eq, mul_add, mul_inv_cancel_left₀ hc]
    rw [meshAction, latticeAction, e, meshQuart]
    simp only [div_eq_mul_inv, mul_inv, inv_inv]
    field_simp
  refine ⟨?_, key⟩
  have himg : meshAction h τ '' {f | IsUnitVec f} =
      (h ^ 2)⁻¹ • (latticeAction (h ^ 2 * τ) '' {f | IsUnitVec f}) := by
    rw [← Set.image_smul, Set.image_image]
    exact Set.image_congr fun f _ => key f
  have h0 : 0 ≤ (h ^ 2)⁻¹ := inv_nonneg.2 (sq_nonneg _)
  rw [meshRate, ite_eq_right hh.ne', himg, Real.sInf_smul_of_nonneg h0, smul_eq_mul, latticeRate]

/-- The infimum (5.3) [pt:action] is a lower bound, written without division for vectors of any
mass; `τ` is multiplied by the mass, as after Lemma 14 [pt:compact]. -/
theorem meshRate_le {h τ : ℝ} (hh : 0 < h) (hτ : 0 < τ) {f : Plane → ℂ} (hf : Memℓp f 2) :
    (IsUnitVec f → meshRate h τ ≤ meshAction h τ f) ∧
      2 * meshRate h τ * meshQuart h f ≤ (τ * mass f + kinetic h f) ^ 2 := by
  refine ⟨lattice_rate_le hh.ne' τ, ?_⟩
  rcases (lattice_quart_nonneg h f).eq_or_lt with hQ | hQ
  · rw [← hQ, mul_zero]
    exact sq_nonneg _
  have hs := lattice_summable hf
  have hm : 0 < mass f := by
    have hm0 : 0 ≤ mass f := tsum_nonneg fun _ => sq_nonneg _
    refine hm0.lt_of_ne fun h0 => hQ.ne' ?_
    have h2 : ∀ x, f x = 0 := fun x => by
      have h1 : ‖f x‖ ^ 2 ≤ mass f := hs.le_tsum x fun _ _ => sq_nonneg _
      rw [← h0] at h1
      exact norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 (le_antisymm h1 (sq_nonneg _)))
    simp [meshQuart, h2]
  obtain ⟨c, hc2⟩ : ∃ c : ℂ, ‖c‖ ^ 2 = (mass f)⁻¹ :=
    ⟨((Real.sqrt (mass f))⁻¹ : ℝ), by
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt hm.le]⟩
  have em : mass (c • f) = ‖c‖ ^ 2 * mass f := by
    simp only [mass, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, tsum_mul_left]
  have eQ : meshQuart h (c • f) = (‖c‖ ^ 2) ^ 2 * meshQuart h f := by
    simp only [meshQuart, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, tsum_mul_left]
    ring
  have eK : kinetic h (c • f) = ‖c‖ ^ 2 * kinetic h f := by
    simp only [kinetic, Pi.smul_apply, smul_eq_mul, ← mul_sub, norm_mul, mul_pow, ← mul_add,
      tsum_mul_left]
    ring
  have hu1 : mass (c • f) = 1 := by rw [em, hc2, inv_mul_cancel₀ hm.ne']
  have hu : IsUnitVec (c • f) := ⟨hf.const_smul c, hu1⟩
  have h1 := lattice_rate_le hh.ne' τ hu
  have hden : 0 < 2 * (((mass f)⁻¹) ^ 2 * meshQuart h f) := by
    have := inv_pos.2 hm
    positivity
  rw [meshAction, eQ, eK, hc2, le_div_iff₀ hden] at h1
  have h2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg (mass f))
  have m0 := hm.ne'
  calc 2 * meshRate h τ * meshQuart h f
      = mass f ^ 2 * (meshRate h τ * (2 * (((mass f)⁻¹) ^ 2 * meshQuart h f))) := by field_simp
    _ ≤ mass f ^ 2 * (τ + (mass f)⁻¹ * kinetic h f) ^ 2 := h2
    _ = (τ * mass f + kinetic h f) ^ 2 := by field_simp

/-- Coercivity of the quotient (5.3) [pt:action], proof of Lemma 14 [pt:compact]. -/
theorem meshAction_coercive {h τ B : ℝ} (hh : 0 < h) (hτ : 0 < τ) {f : Plane → ℂ}
    (hf : IsUnitVec f) (hB : meshAction h τ f ≤ B) :
    kinetic h f ≤ B ∧ τ ^ 2 / (2 * B) ≤ meshQuart h f := by
  have hQ := lattice_quart_pos hh.ne' hf
  have hQK := lattice_quart_unit hh.ne' hf
  have hK := lattice_kinetic_nonneg h f
  have h2Q : 0 < 2 * meshQuart h f := by positivity
  rw [meshAction, div_le_iff₀ h2Q] at hB
  have hτK : 0 < τ + kinetic h f := by positivity
  have hB0 : 0 < B := pos_of_mul_pos_left ((pow_pos hτK 2).trans_le hB) h2Q.le
  have h1 : (τ + kinetic h f) ^ 2 ≤ B * kinetic h f :=
    hB.trans (mul_le_mul_of_nonneg_left (by linarith) hB0.le)
  constructor
  · have hK0 : 0 < kinetic h f := by linarith
    exact le_of_mul_le_mul_right (by nlinarith) hK0
  · have h2B : 0 < 2 * B := by positivity
    rw [div_le_iff₀ h2B]
    nlinarith

/-- Elementary bounds of the infimum (5.3) [pt:action]; in particular it is positive. -/
theorem meshRate_bounds {h τ : ℝ} (hh : 0 ≤ h) (hτ : 0 < τ) :
    4 * τ ≤ meshRate h τ ∧ (0 < h → meshRate h τ ≤ (h ^ 2 * τ + 4) ^ 2 / (2 * h ^ 2)) := by
  rcases hh.eq_or_lt with rfl | hh
  · refine ⟨?_, fun h => absurd h (lt_irrefl _)⟩
    rw [meshRate, ite_eq_left rfl, le_div_iff₀ gnConst_pos]
    nlinarith [gnConst_le]
  refine ⟨lattice_le_rate hh.ne' fun f hf => ?_, fun _ => ?_⟩
  · have hQ := lattice_quart_pos hh.ne' hf
    have h8 := mul_le_mul_of_nonneg_left (lattice_quart_unit hh.ne' hf)
      (show 0 ≤ 8 * τ by positivity)
    have h2Q : 0 < 2 * meshQuart h f := by positivity
    rw [meshAction, le_div_iff₀ h2Q]
    nlinarith [sq_nonneg (τ - kinetic h f)]
  · refine (lattice_rate_le hh.ne' τ lattice_single_unit).trans_eq ?_
    rw [meshAction, meshQuart, lattice_kinetic_eq, lattice_single_dirichlet, lattice_single_quart]
    have h0 := hh.ne'
    field_simp

/-- Monotonicity and growth of the infimum (5.3) [pt:action] in the level, uniform in the mesh. -/
theorem meshRate_mono {h τ τ' : ℝ} (hh : 0 ≤ h) (hτ : 0 < τ) (hτ' : τ ≤ τ') :
    meshRate h τ ≤ meshRate h τ' ∧ meshRate h τ' ≤ (τ' / τ) ^ 2 * meshRate h τ := by
  have hr : 1 ≤ τ' / τ := (one_le_div hτ).2 hτ'
  have hr0 : 0 < (τ' / τ) ^ 2 := pow_pos (one_pos.trans_le hr) 2
  rcases hh.eq_or_lt with rfl | hh
  · have h0 : 0 ≤ 2 * τ / gnConst := div_nonneg (by positivity) gnConst_pos.le
    rw [meshRate, meshRate, ite_eq_left rfl, ite_eq_left rfl]
    refine ⟨div_le_div_of_nonneg_right (by linarith) gnConst_pos.le, ?_⟩
    calc 2 * τ' / gnConst = τ' / τ * (2 * τ / gnConst) := by field_simp
      _ ≤ (τ' / τ) ^ 2 * (2 * τ / gnConst) :=
        mul_le_mul_of_nonneg_right (le_self_pow₀ hr two_ne_zero) h0
  have hle : ∀ f, meshAction h τ f ≤ meshAction h τ' f ∧
      meshAction h τ' f ≤ (τ' / τ) ^ 2 * meshAction h τ f := by
    intro f
    have hK := lattice_kinetic_nonneg h f
    have hQ : 0 ≤ 2 * meshQuart h f := mul_nonneg zero_le_two (lattice_quart_nonneg h f)
    have h1 : τ + kinetic h f ≤ τ' + kinetic h f := by linarith
    have h2 : τ' + kinetic h f ≤ τ' / τ * (τ + kinetic h f) := by
      rw [mul_add, div_mul_cancel₀ _ hτ.ne']
      have := le_mul_of_one_le_left hK hr
      linarith
    refine ⟨div_le_div_of_nonneg_right (pow_le_pow_left₀ (by linarith) h1 2) hQ, ?_⟩
    rw [meshAction, meshAction, ← mul_div_assoc, ← mul_pow]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (by linarith) h2 2) hQ
  refine ⟨lattice_le_rate hh.ne' fun f hf => (lattice_rate_le hh.ne' τ hf).trans (hle f).1, ?_⟩
  rw [← div_le_iff₀' hr0]
  exact lattice_le_rate hh.ne' fun f hf =>
    (div_le_iff₀' hr0).2 ((lattice_rate_le hh.ne' τ' hf).trans (hle f).2)

end AndersonEdge
