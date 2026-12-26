module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.Gershgorin

/-!
# Local traces for a Schur complement

The localization identity (4.5) [fmm:ims] and the interior trace bound (4.4) [fmm:trace] of
§4.2 [ext:3.2], for matrices, with an arbitrary self-adjoint boundary term.
-/

@[expose] public section

noncomputable section

namespace AndersonEdge

/-- `4 - A` on the square of `m × m` sites with zero outside. -/
def dirKin (m : ℕ) : Matrix (Fin m × Fin m) (Fin m × Fin m) ℂ := Matrix.of fun x y =>
  if x = y then 4 else
    if (x.1 = y.1 ∧ ((x.2 : ℕ) + 1 = y.2 ∨ (y.2 : ℕ) + 1 = x.2)) ∨
      (x.2 = y.2 ∧ ((x.1 : ℕ) + 1 = y.1 ∨ (y.1 : ℕ) + 1 = x.1)) then -1 else 0

/-- The local Dirichlet operator `κ(4 - A) + U`, §4.2 [ext:3.2]. -/
def dirOp {m : ℕ} (κ : ℝ) (U : Fin m × Fin m → ℝ) : Matrix (Fin m × Fin m) (Fin m × Fin m) ℂ :=
  (κ : ℂ) • dirKin m + Matrix.diagonal fun x => (U x : ℂ)

/-- The sites at distance at least `r` from the inner vertex boundary of the square. -/
def deepSet (m r : ℕ) : Finset (Fin m × Fin m) :=
  Finset.univ.filter fun x => r ≤ (x.1 : ℕ) ∧ (x.1 : ℕ) + r < m ∧ r ≤ (x.2 : ℕ) ∧ (x.2 : ℕ) + r < m

/-- (4.5) [fmm:ims] for a self-adjoint matrix and a real cutoff `w`. When `S` has the same rows
as `K` where `w ≠ 0`, `K f` may be replaced by `S f` on the right. -/
theorem localization_identity {n : Type*} [Fintype n] {K : Matrix n n ℂ}
    (hK : K.IsHermitian) (w : n → ℝ) (f : n → ℂ) :
    (∑ x, star ((w x : ℂ) * f x) * K.mulVec (fun y => (w y : ℂ) * f y) x).re =
      (∑ x, ((w x ^ 2 : ℝ) : ℂ) * star (f x) * K.mulVec f x).re -
        (∑ x, ∑ y, (w x - w y) ^ 2 * (K x y * star (f x) * f y).re) / 2 := by
  set a : n → n → ℝ := fun x y => (K x y * star (f x) * f y).re with ha
  have hsym : ∀ x y, a y x = a x y := by
    intro x y
    have h : K y x * star (f y) * f x = star (K x y * star (f x) * f y) := by
      rw [← hK.apply y x, star_mul', star_mul', star_star]; ring
    change (K y x * star (f y) * f x).re = (K x y * star (f x) * f y).re
    rw [h]
    exact Complex.conj_re _
  have hL : (∑ x, star ((w x : ℂ) * f x) * K.mulVec (fun y => (w y : ℂ) * f y) x).re =
      ∑ x, ∑ y, w x * w y * a x y := by
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Matrix.mulVec, dotProduct, Finset.mul_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [ha, ← Complex.re_ofReal_mul]
    congr 1
    rw [star_mul', show star (w x : ℂ) = (w x : ℂ) from Complex.conj_ofReal _]
    push_cast; ring
  have hR : (∑ x, ((w x ^ 2 : ℝ) : ℂ) * star (f x) * K.mulVec f x).re =
      ∑ x, ∑ y, w x ^ 2 * a x y := by
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Matrix.mulVec, dotProduct, Finset.mul_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [ha, ← Complex.re_ofReal_mul]
    congr 1; ring
  have hswap : ∑ x, ∑ y, w y ^ 2 * a x y = ∑ x, ∑ y, w x ^ 2 * a x y := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by rw [hsym]
  have hE : ∑ x, ∑ y, (w x - w y) ^ 2 * a x y =
      (∑ x, ∑ y, w x ^ 2 * a x y) + (∑ x, ∑ y, w y ^ 2 * a x y) -
        2 * (∑ x, ∑ y, w x * w y * a x y) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
  rw [hL, hR, hE, hswap]; ring

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The number of eigenvalues at most `T`, §4.1 [ext:3.1]. -/
def specCount {K : Matrix n n ℂ} (hK : K.IsHermitian) (T : ℝ) : ℕ :=
  (Finset.univ.filter fun i => hK.eigenvalues i ≤ T).card

/-- Linear growth of the trace on `X`: `‖P_X 1_{[-T,T]}(S)‖₂² ≤ U (1 + T)` for all `T ≥ 0`, the
form of (4.4) [fmm:trace] that enters §4.3 [ext:3.3]. -/
def TraceGrowth {S : Matrix n n ℂ} (hS : S.IsHermitian) (X : Finset n) (U : ℝ) : Prop :=
  ∀ T : ℝ, 0 ≤ T → ∑ i with |hS.eigenvalues i| ≤ T, ∑ x ∈ X, ‖hS.eigenvectorBasis i x‖ ^ 2 ≤
    U * (1 + T)

/-- The entries of `4 - A` form a self-adjoint matrix. -/
private lemma trace_dirKin_star {m : ℕ} (x y : Fin m × Fin m) :
    star (dirKin m x y) = dirKin m y x := by
  have h : ((y.1 = x.1 ∧ ((y.2 : ℕ) + 1 = x.2 ∨ (x.2 : ℕ) + 1 = y.2)) ∨
      (y.2 = x.2 ∧ ((y.1 : ℕ) + 1 = x.1 ∨ (x.1 : ℕ) + 1 = y.1))) ↔
      ((x.1 = y.1 ∧ ((x.2 : ℕ) + 1 = y.2 ∨ (y.2 : ℕ) + 1 = x.2)) ∨
      (x.2 = y.2 ∧ ((x.1 : ℕ) + 1 = y.1 ∨ (y.1 : ℕ) + 1 = x.1))) := by
    constructor <;> rintro (⟨a, b | b⟩ | ⟨a, b | b⟩) <;> simp [a, b]
  simp only [dirKin, Matrix.of_apply, eq_comm (a := y) (b := x), h]
  split_ifs <;> simp

/-- The local Dirichlet operator is self-adjoint. -/
theorem dirOp_isHermitian {m : ℕ} (κ : ℝ) (U : Fin m × Fin m → ℝ) : (dirOp κ U).IsHermitian := by
  have h1 : (dirKin m).IsHermitian := Matrix.IsHermitian.ext fun x y => trace_dirKin_star y x
  refine (h1.smul (Complex.conj_ofReal κ)).add
    (Matrix.isHermitian_diagonal_of_self_adjoint _ ?_)
  exact funext fun x => Complex.conj_ofReal (U x)

/-- A site of the square has at most four neighbours. -/
private lemma trace_dirKin_row {m : ℕ} (x : Fin m × Fin m) :
    ∑ y ∈ Finset.univ.erase x, ‖dirKin m x y‖ ≤ 4 := by
  classical
  let N : Finset (Fin m × Fin m) := Finset.univ.filter fun y => x ≠ y ∧
    ((x.1 = y.1 ∧ ((x.2 : ℕ) + 1 = y.2 ∨ (y.2 : ℕ) + 1 = x.2)) ∨
      (x.2 = y.2 ∧ ((x.1 : ℕ) + 1 = y.1 ∨ (y.1 : ℕ) + 1 = x.1)))
  have h1 : ∀ y ∈ Finset.univ.erase x, ‖dirKin m x y‖ = if y ∈ N then 1 else 0 := by
    intro y hy
    have hxy : x ≠ y := (Finset.ne_of_mem_erase hy).symm
    simp only [dirKin, Matrix.of_apply, N, Finset.mem_filter, Finset.mem_univ, true_and, hxy,
      ite_false, ne_eq, not_false_eq_true]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl h1]
  have h2 : N.card ≤ 4 := by
    have : (N.image fun y => ((y.1 : ℕ), (y.2 : ℕ))) ⊆
        ({((x.1 : ℕ), (x.2 : ℕ) + 1), ((x.1 : ℕ), (x.2 : ℕ) - 1), ((x.1 : ℕ) + 1, (x.2 : ℕ)),
          ((x.1 : ℕ) - 1, (x.2 : ℕ))} : Finset (ℕ × ℕ)) := by
      intro p hp
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hp
      obtain ⟨-, h⟩ := (Finset.mem_filter.1 hy).2
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
      rcases h with ⟨h, h' | h'⟩ | ⟨h, h' | h'⟩ <;> rw [h] <;> omega
    have hinj : Function.Injective fun y : Fin m × Fin m => ((y.1 : ℕ), (y.2 : ℕ)) := by
      intro a b h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext (Fin.ext h.1) (Fin.ext h.2)
    rw [← Finset.card_image_of_injective N hinj]
    exact (Finset.card_le_card this).trans Finset.card_le_four
  calc _ ≤ ∑ y, (if y ∈ N then (1 : ℝ) else 0) :=
        Finset.sum_le_univ_sum_of_nonneg fun y => by split_ifs <;> norm_num
    _ = N.card := by simp
    _ ≤ 4 := by exact_mod_cast h2

/-- The interior sets decrease with the distance. -/
private lemma trace_deepSet_mono {m r s : ℕ} (h : r ≤ s) : deepSet m s ⊆ deepSet m r := by
  intro x hx
  simp only [deepSet, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
  omega

/-- A neighbour of a site at distance more than `r` from the boundary has distance at least `r`. -/
private lemma trace_deepSet_neighbour {m r : ℕ} {x y : Fin m × Fin m} (hxy : x ≠ y)
    (h : dirKin m x y ≠ 0) (hx : x ∈ deepSet m (r + 1)) : y ∈ deepSet m r := by
  have hn : (x.1 = y.1 ∧ ((x.2 : ℕ) + 1 = y.2 ∨ (y.2 : ℕ) + 1 = x.2)) ∨
      (x.2 = y.2 ∧ ((x.1 : ℕ) + 1 = y.1 ∨ (y.1 : ℕ) + 1 = x.1)) := by
    by_contra hc
    exact h (by simp [dirKin, hxy, hc])
  simp only [deepSet, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
  have := y.1.isLt
  have := y.2.isLt
  rcases hn with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> have := congrArg Fin.val h1 <;> omega

/-- A cutoff that vanishes within distance `k` of the boundary, equals `1` from distance `k + L`
on, and changes by at most `1/L` between neighbours, §4.2 [ext:3.2]. -/
private lemma trace_cutoff (m k L : ℕ) (hL : 1 ≤ L) : ∃ w : Fin m × Fin m → ℝ,
    (∀ x, |w x| ≤ 1) ∧ (∀ x y, x ≠ y → dirKin m x y ≠ 0 → |w x - w y| ≤ 1 / L) ∧
    (∀ x, w x ≠ 0 → x ∈ deepSet m (k + 1)) ∧ (∀ x ∈ deepSet m (k + L), w x = 1) := by
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  set d : Fin m × Fin m → ℕ := fun x =>
    min (min (x.1 : ℕ) (m - 1 - x.1)) (min (x.2 : ℕ) (m - 1 - x.2)) with hd_def
  have hd : ∀ r x, x ∈ deepSet m r ↔ r ≤ d x := by
    intro r x
    have := x.1.isLt
    have := x.2.isLt
    simp only [deepSet, Finset.mem_filter, Finset.mem_univ, true_and, hd_def]
    omega
  have hstep : ∀ x y, x ≠ y → dirKin m x y ≠ 0 → d x ≤ d y + 1 := by
    intro x y hxy h
    by_cases h0 : d x = 0
    · omega
    have hx : x ∈ deepSet m (d x - 1 + 1) := (hd _ _).2 (by omega)
    have := (hd _ _).1 (trace_deepSet_neighbour hxy h hx)
    omega
  refine ⟨fun x => max 0 (min 1 (((d x : ℝ) - k) / L)), fun x => ?_, fun x y hxy h => ?_,
    fun x hx => ?_, fun x hx => ?_⟩
  · rw [abs_of_nonneg (le_max_left _ _)]
    exact max_le zero_le_one (min_le_left _ _)
  · have h' : dirKin m y x ≠ 0 := by
      rw [← trace_dirKin_star]; exact star_ne_zero.2 h
    have h1 : (d x : ℝ) ≤ d y + 1 := by exact_mod_cast hstep x y hxy h
    have h2 : (d y : ℝ) ≤ d x + 1 := by exact_mod_cast hstep y x hxy.symm h'
    have hlip : ∀ a b : ℝ, |max 0 (min 1 a) - max 0 (min 1 b)| ≤ |a - b| := by
      intro a b
      refine (abs_max_sub_max_le_max 0 (min 1 a) 0 (min 1 b)).trans ?_
      rw [sub_self, abs_zero]
      exact max_le (abs_nonneg _) ((abs_min_sub_min_le_max 1 a 1 b).trans (by simp))
    refine (hlip _ _).trans ?_
    rw [← sub_div, abs_div, abs_of_pos hL0]
    gcongr
    rw [abs_le]
    constructor <;> linarith
  · rw [hd]
    by_contra hc
    have h1 : (d x : ℝ) ≤ k := by exact_mod_cast (show d x ≤ k by omega)
    have h2 : ((d x : ℝ) - k) / L ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hL0.le
    exact hx (max_eq_left ((min_le_right _ _).trans h2))
  · rw [hd] at hx
    have h1 : (k : ℝ) + L ≤ d x := by exact_mod_cast hx
    have h2 : 1 ≤ ((d x : ℝ) - k) / L := by
      rw [le_div_iff₀ hL0]; linarith
    change max 0 (min 1 (((d x : ℝ) - k) / L)) = 1
    rw [min_eq_left h2, max_eq_right zero_le_one]

/-- A form bound from below on the orthogonal complement of the modes of energy at most `t`. -/
private lemma trace_gap {A : Matrix n n ℂ} (hA : A.IsHermitian) (t : ℝ) (v : EuclideanSpace ℂ n)
    (hv : ∀ j, hA.eigenvalues j ≤ t → inner ℂ (hA.eigenvectorBasis j) v = 0) :
    t * ‖v‖ ^ 2 ≤ (inner ℂ v (Matrix.toEuclideanLin A v)).re := by
  have hsym := Matrix.isSymmetric_toEuclideanLin_iff.mpr hA
  have heig : ∀ j, Matrix.toEuclideanLin A (hA.eigenvectorBasis j) =
      (hA.eigenvalues j : ℂ) • hA.eigenvectorBasis j := by
    intro j
    refine PiLp.ext fun x => ?_
    rw [Matrix.toLpLin_apply, PiLp.toLp_apply, hA.mulVec_eigenvectorBasis, PiLp.smul_apply,
      Pi.smul_apply, Complex.real_smul, smul_eq_mul]
  have h1 : inner ℂ v (Matrix.toEuclideanLin A v) = ∑ j,
      ((hA.eigenvalues j * ‖inner ℂ (hA.eigenvectorBasis j) v‖ ^ 2 : ℝ) : ℂ) := by
    rw [← hA.eigenvectorBasis.sum_inner_mul_inner v]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← hsym (hA.eigenvectorBasis j) v, heig, inner_smul_left, Complex.conj_ofReal,
      ← inner_conj_symm v (hA.eigenvectorBasis j), mul_left_comm, Complex.conj_mul']
    push_cast; ring
  rw [h1, Complex.re_sum, ← hA.eigenvectorBasis.sum_sq_norm_inner_right v, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [Complex.ofReal_re]
  by_cases hj : hA.eigenvalues j ≤ t
  · simp [hv j hj]
  · exact mul_le_mul_of_nonneg_right (le_of_not_ge hj) (by positivity)

/-- The sum of the squared norms over an orthonormal basis, for a contraction that is small on
subspaces of small codimension: the dyadic summation in (4.4) [fmm:trace]. -/
private lemma trace_sum_le_of_decay {E F ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [FiniteDimensional ℂ F] [Fintype ι] (e : OrthonormalBasis ι ℂ E) (R : E →ₗ[ℂ] F) {B : ℝ}
    (hB : 0 ≤ B) (h1 : ∀ f, ‖R f‖ ^ 2 ≤ ‖f‖ ^ 2)
    (h : ∀ k : ℕ, ∃ V : Submodule ℂ E,
      (Module.finrank ℂ E : ℝ) ≤ Module.finrank ℂ V + B * 2 ^ k ∧
      ∀ f ∈ V, ‖R f‖ ^ 2 ≤ (1 / 4) ^ k * ‖f‖ ^ 2) :
    ∑ i, ‖R (e i)‖ ^ 2 ≤ 4 * B := by
  have hG := R.isSymmetric_adjoint_comp_self
  set b := hG.eigenvectorBasis rfl with hb
  set σ := hG.eigenvalues rfl with hσ
  have hGb : ∀ j, (LinearMap.adjoint R ∘ₗ R) (b j) = (σ j : ℂ) • b j :=
    fun j => hG.apply_eigenvectorBasis rfl j
  have hq : ∀ f, ‖R f‖ ^ 2 = ∑ j, σ j * ‖inner ℂ (b j) f‖ ^ 2 := by
    intro f
    have h2 : inner ℂ f ((LinearMap.adjoint R ∘ₗ R) f) =
        ∑ j, ((σ j * ‖inner ℂ (b j) f‖ ^ 2 : ℝ) : ℂ) := by
      rw [← b.sum_inner_mul_inner f]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← hG (b j) f, hGb, inner_smul_left, Complex.conj_ofReal,
        ← inner_conj_symm f (b j), mul_left_comm, Complex.conj_mul']
      push_cast; ring
    rw [LinearMap.comp_apply, LinearMap.adjoint_inner_right] at h2
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), h2, map_sum]
    simp only [RCLike.re_to_complex, Complex.ofReal_re]
  have hb1 : ∀ j, ‖b j‖ = 1 := b.orthonormal.1
  have hsum : ∑ i, ‖R (e i)‖ ^ 2 = ∑ j, σ j := by
    simp_rw [hq]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.mul_sum, e.sum_sq_norm_inner_left, hb1, one_pow, mul_one]
  have hσj : ∀ j, σ j = ‖R (b j)‖ ^ 2 := by
    intro j
    rw [hq, Finset.sum_eq_single j]
    · rw [inner_self_eq_norm_sq_to_K, hb1]; simp
    · intro i _ hij
      rw [b.orthonormal.2 hij]; simp
    · simp
  have hσ1 : ∀ j, σ j ≤ 1 := fun j => by
    rw [hσj]; exact (h1 _).trans (by rw [hb1, one_pow])
  have hcount : ∀ k : ℕ,
      ((Finset.univ.filter fun j => (1 / 4 : ℝ) ^ k < σ j).card : ℝ) ≤ B * 2 ^ k := by
    intro k
    obtain ⟨V, hV, hVf⟩ := h k
    set J := Finset.univ.filter fun j => (1 / 4 : ℝ) ^ k < σ j with hJ
    set H := Submodule.span ℂ (Set.range fun j : J => b j) with hH
    have hHfin : Module.finrank ℂ H = J.card := by
      rw [hH, finrank_span_eq_card, Fintype.card_coe]
      exact (b.orthonormal.comp _ Subtype.val_injective).linearIndependent
    have hdisj : Disjoint H V := by
      rw [Submodule.disjoint_def]
      intro f hfH hfV
      have hsupp : ∀ j ∉ J, inner ℂ (b j) f = 0 := by
        intro j hj
        have hrange : (Set.range fun j : J => b j) = b.toBasis '' (J : Set _) := by
          rw [b.coe_toBasis, Set.image_eq_range]
          rfl
        rw [hH, hrange, b.toBasis.mem_span_image] at hfH
        rw [← b.repr_apply_apply, ← b.coe_toBasis_repr_apply]
        exact Finsupp.notMem_support_iff.1 fun hmem => hj (hfH hmem)
      have hnonneg : ∀ j, 0 ≤ (σ j - (1 / 4) ^ k) * ‖inner ℂ (b j) f‖ ^ 2 := by
        intro j
        by_cases hj : j ∈ J
        · exact mul_nonneg (sub_nonneg.2 (Finset.mem_filter.1 hj).2.le) (by positivity)
        · simp [hsupp j hj]
      have hle : ∑ j, (σ j - (1 / 4) ^ k) * ‖inner ℂ (b j) f‖ ^ 2 ≤ 0 := by
        simp_rw [sub_mul]
        rw [Finset.sum_sub_distrib, ← hq, ← Finset.mul_sum, b.sum_sq_norm_inner_right]
        exact sub_nonpos.2 (hVf f hfV)
      have hzero := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hnonneg j).1
        (le_antisymm hle (Finset.sum_nonneg fun j _ => hnonneg j))
      have hc : ∀ j, inner ℂ (b j) f = 0 := by
        intro j
        by_cases hj : j ∈ J
        · rcases mul_eq_zero.1 (hzero j (Finset.mem_univ j)) with h0 | h0
          · exact absurd h0 (sub_pos.2 (Finset.mem_filter.1 hj).2).ne'
          · exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h0)
        · exact hsupp j hj
      rw [← b.sum_repr' f]
      exact Finset.sum_eq_zero fun j _ => by rw [hc, zero_smul]
    have hle := Submodule.finrank_add_finrank_le_of_disjoint hdisj
    rw [hHfin] at hle
    have : (J.card : ℝ) + Module.finrank ℂ V ≤ Module.finrank ℂ E := by exact_mod_cast hle
    linarith
  have hlayer : ∀ j, ∃ i : ℕ, σ j ≤ (1 / 4) ^ i ∧ (0 < σ j → (1 / 4 : ℝ) ^ (i + 1) < σ j) := by
    intro j
    by_cases hpos : 0 < σ j
    · have hex : ∃ i : ℕ, (1 / 4 : ℝ) ^ (i + 1) < σ j := by
        obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hpos (show (1 / 4 : ℝ) < 1 by norm_num)
        refine ⟨k, lt_of_le_of_lt ?_ hk⟩
        exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ k)
      classical
      refine ⟨Nat.find hex, ?_, fun _ => Nat.find_spec hex⟩
      rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | h0
      · rw [h0, pow_zero]; exact hσ1 j
      · have := Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
        rw [Nat.sub_add_cancel h0] at this
        exact le_of_not_gt this
    · exact ⟨0, by simpa using hσ1 j, fun h => absurd h hpos⟩
  choose i hi1 hi2 using hlayer
  set K := Finset.univ.sup i + 1 with hK
  have hpoint : ∀ j, σ j ≤
      ∑ k ∈ Finset.range K, if (1 / 4 : ℝ) ^ (k + 1) < σ j then (1 / 4 : ℝ) ^ k else 0 := by
    intro j
    have hnn : ∀ k ∈ Finset.range K,
        (0 : ℝ) ≤ if (1 / 4 : ℝ) ^ (k + 1) < σ j then (1 / 4 : ℝ) ^ k else 0 :=
      fun k _ => by split_ifs <;> positivity
    by_cases hpos : 0 < σ j
    · have hmem : i j ∈ Finset.range K := by
        rw [Finset.mem_range]
        exact Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ j))
      refine le_trans ?_ (Finset.single_le_sum hnn hmem)
      rw [ite_eq_left (hi2 j hpos)]
      exact hi1 j
    · exact (le_of_not_gt hpos).trans (Finset.sum_nonneg hnn)
  rw [hsum]
  calc ∑ j, σ j
      ≤ ∑ j, ∑ k ∈ Finset.range K, if (1 / 4 : ℝ) ^ (k + 1) < σ j then (1 / 4 : ℝ) ^ k else 0 :=
        Finset.sum_le_sum fun j _ => hpoint j
    _ = ∑ k ∈ Finset.range K,
          ((Finset.univ.filter fun j => (1 / 4 : ℝ) ^ (k + 1) < σ j).card : ℝ) * (1 / 4) ^ k := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ k ∈ Finset.range K, 2 * B * (1 / 2) ^ k := by
        refine Finset.sum_le_sum fun k _ => ?_
        refine (mul_le_mul_of_nonneg_right (hcount (k + 1)) (by positivity)).trans_eq ?_
        rw [show (1 / 2 : ℝ) = 2 * (1 / 4) by norm_num, mul_pow, pow_succ]; ring
    _ ≤ 4 * B := by
        rw [← Finset.mul_sum]
        have := mul_le_mul_of_nonneg_left (sum_geometric_two_le K) (show 0 ≤ 2 * B by positivity)
        linarith

/-- The localization bound for one cutoff: (4.5) [fmm:ims] with the form bound above the modes of
energy at most `t`. Here `p`, `q` agree with `v`, `u` where the cutoff is nonzero. -/
private lemma trace_energy {m L : ℕ} {κ t : ℝ} (U : Fin m × Fin m → ℝ) (hL : 1 ≤ L) (hκ : 0 < κ)
    (hκL : κ ≤ (L : ℝ) ^ 2) (w : Fin m × Fin m → ℝ) (hw : ∀ x, |w x| ≤ 1)
    (hwL : ∀ x y, x ≠ y → dirKin m x y ≠ 0 → |w x - w y| ≤ 1 / L)
    (v u p q : EuclideanSpace ℂ (Fin m × Fin m))
    (hrow : ∀ x, w x ≠ 0 → (dirOp κ U).mulVec v x = u x)
    (hp : ∀ x, w x ≠ 0 → p x = v x) (hq : ∀ x, w x ≠ 0 → q x = u x)
    (hp' : ∀ x y, dirKin m x y ≠ 0 → w x ≠ w y → p x = v x)
    (hort : ∀ j, (dirOp_isHermitian κ U).eigenvalues j ≤ t →
      inner ℂ ((dirOp_isHermitian κ U).eigenvectorBasis j)
        (WithLp.toLp 2 fun x => (w x : ℂ) * v x) = 0) :
    t * ∑ x, ‖(w x : ℂ) * v x‖ ^ 2 ≤ ‖p‖ * ‖q‖ + 2 * ‖p‖ ^ 2 := by
  have hK := dirOp_isHermitian κ U
  have hgap := trace_gap hK t _ hort
  rw [EuclideanSpace.norm_sq_eq] at hgap
  have hform : (inner ℂ (WithLp.toLp 2 fun x => (w x : ℂ) * v x)
      (Matrix.toEuclideanLin (dirOp κ U) (WithLp.toLp 2 fun x => (w x : ℂ) * v x))).re =
      (∑ x, star ((w x : ℂ) * v x) *
        (dirOp κ U).mulVec (fun y => (w y : ℂ) * v y) x).re := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    rfl
  rw [hform, localization_identity hK w v] at hgap
  have hfirst : (∑ x, ((w x ^ 2 : ℝ) : ℂ) * star (v x) * (dirOp κ U).mulVec v x).re ≤
      ‖p‖ * ‖q‖ := by
    rw [Complex.re_sum, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    refine le_trans (Finset.sum_le_sum fun x _ => ?_)
      (Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun x => ‖p x‖) fun x => ‖q x‖)
    refine (Complex.re_le_norm _).trans ?_
    by_cases hx : w x = 0
    · rw [hx, zero_pow two_ne_zero, Complex.ofReal_zero, zero_mul, zero_mul, norm_zero]
      positivity
    rw [hrow x hx, hp x hx, hq x hx, norm_mul, norm_mul, norm_star, Complex.norm_real,
      Real.norm_of_nonneg (sq_nonneg (w x))]
    have : w x ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one (w x)).2 (hw x)
    calc w x ^ 2 * ‖v x‖ * ‖u x‖ ≤ 1 * ‖v x‖ * ‖u x‖ := by gcongr
      _ = ‖v x‖ * ‖u x‖ := by rw [one_mul]
  set A : Fin m × Fin m → Fin m × Fin m → ℝ := fun x y =>
    if x = y then 0 else ‖dirKin m x y‖ with hA
  have hAsymm : ∀ x y, A y x = A x y := by
    intro x y
    simp only [hA, eq_comm (a := y) (b := x)]
    rw [← trace_dirKin_star x y, norm_star]
  have hArow : ∀ x, ∑ y, A x y ≤ 4 := by
    intro x
    have h0 : A x x = 0 := by simp [hA]
    rw [← Finset.sum_erase Finset.univ h0]
    refine le_of_eq_of_le (Finset.sum_congr rfl fun y hy => ?_) (trace_dirKin_row x)
    have : x ≠ y := (Finset.ne_of_mem_erase hy).symm
    simp [hA, this]
  have hterm : ∀ x y, |(w x - w y) ^ 2 * (dirOp κ U x y * star (v x) * v y).re| ≤
      (A x y * ‖p x‖ ^ 2 + A x y * ‖p y‖ ^ 2) / 2 := by
    intro x y
    have hA0 : 0 ≤ A x y := by simp only [hA]; split_ifs <;> positivity
    have hrhs : 0 ≤ (A x y * ‖p x‖ ^ 2 + A x y * ‖p y‖ ^ 2) / 2 := by positivity
    by_cases hww : w x = w y
    · simpa [hww] using hrhs
    have hxy : x ≠ y := fun h => hww (by rw [h])
    have hKxy : dirOp κ U x y = (κ : ℂ) * dirKin m x y := by
      simp [dirOp, Matrix.diagonal_apply_ne _ hxy]
    by_cases hd : dirKin m x y = 0
    · rw [hKxy, hd]; simpa using hrhs
    have hd' : dirKin m y x ≠ 0 := by
      rw [← trace_dirKin_star]; exact star_ne_zero.2 hd
    rw [hp' x y hd hww, hp' y x hd' (Ne.symm hww), abs_mul, abs_of_nonneg (sq_nonneg _)]
    have hAe : A x y = ‖dirKin m x y‖ := by simp [hA, hxy]
    have h1 : (w x - w y) ^ 2 ≤ (1 / (L : ℝ)) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hwL x y hxy hd) 2
    have h2 : |(dirOp κ U x y * star (v x) * v y).re| ≤ κ * A x y * (‖v x‖ * ‖v y‖) := by
      refine (Complex.abs_re_le_norm _).trans_eq ?_
      rw [hKxy, norm_mul, norm_mul, norm_mul, norm_star, Complex.norm_real,
        Real.norm_of_nonneg hκ.le, hAe]
      ring
    have h3 : (1 / (L : ℝ)) ^ 2 * κ ≤ 1 := by
      have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
      rw [div_pow, one_pow, div_mul_eq_mul_div, one_mul, div_le_one (by positivity)]
      exact hκL
    calc (w x - w y) ^ 2 * |(dirOp κ U x y * star (v x) * v y).re|
        ≤ (1 / (L : ℝ)) ^ 2 * (κ * A x y * (‖v x‖ * ‖v y‖)) :=
          mul_le_mul h1 h2 (abs_nonneg _) (sq_nonneg _)
      _ = ((1 / (L : ℝ)) ^ 2 * κ) * (A x y * (‖v x‖ * ‖v y‖)) := by ring
      _ ≤ 1 * (A x y * (‖v x‖ * ‖v y‖)) :=
          mul_le_mul_of_nonneg_right h3 (by positivity)
      _ ≤ (A x y * ‖v x‖ ^ 2 + A x y * ‖v y‖ ^ 2) / 2 := by
          have := mul_le_mul_of_nonneg_left (two_mul_le_add_sq ‖v x‖ ‖v y‖) hA0
          linarith
  have hE : |∑ x, ∑ y, (w x - w y) ^ 2 * (dirOp κ U x y * star (v x) * v y).re| ≤
      4 * ‖p‖ ^ 2 := by
    have hone : ∑ x, ∑ y, A x y * ‖p x‖ ^ 2 ≤ 4 * ‖p‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Finset.mul_sum]
      refine Finset.sum_le_sum fun x _ => ?_
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (hArow x) (by positivity)
    have htwo : ∑ x, ∑ y, A x y * ‖p y‖ ^ 2 ≤ 4 * ‖p‖ ^ 2 := by
      rw [Finset.sum_comm]
      refine le_of_eq_of_le ?_ hone
      exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => by rw [hAsymm]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun x _ => (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun y _ => hterm x y)).trans ?_
    simp only [← Finset.sum_div, Finset.sum_add_distrib]
    linarith
  have := (abs_le.1 hE).1
  linarith

/-- (4.4) [fmm:trace]. `S` acts on any finite set, `ι` embeds a square of `m × m` sites, and away
from the inner vertex boundary of the square the rows of `S` are those of `κ(4 - A) + U`. Only the
local count enters, and `C` does not depend on the rest of `S`. -/
theorem localTrace_le : ∃ C : ℝ, 0 < C ∧ ∀ {n : Type*} [Fintype n] [DecidableEq n]
    {S : Matrix n n ℂ} (hS : S.IsHermitian) (L m : ℕ) (κ : ℝ) (U : Fin m × Fin m → ℝ)
    (ι : Fin m × Fin m ↪ n) (W : ℝ), 1 ≤ L → 0 < κ → κ ≤ (L : ℝ) ^ 2 → 1 ≤ W →
    (∀ x ∈ deepSet m 1, ∀ y, S (ι x) (ι y) = dirOp κ U x y) →
    (∀ x ∈ deepSet m 1, ∀ z, z ∉ Set.range ι → S (ι x) z = 0) →
    (∀ T : ℝ, 0 ≤ T → (specCount (dirOp_isHermitian κ U) T : ℝ) ≤ W * (1 + T)) →
    TraceGrowth hS ((deepSet m (4 * L)).map ι) (C * W) := by
  refine ⟨36, by norm_num, ?_⟩
  intro n _ _ S hS L m κ U ι W hL hκ hκL hW hrowS hzeroS hcount T hT
  have hK := dirOp_isHermitian κ U
  obtain ⟨w₁, hw₁, hw₁L, hw₁s, hw₁one⟩ := trace_cutoff m (3 * L) L hL
  obtain ⟨w₂, hw₂, hw₂L, hw₂s, hw₂one⟩ := trace_cutoff m L L hL
  have h21 : ∀ x, w₁ x ≠ 0 → w₂ x = 1 := fun x hx =>
    hw₂one x (trace_deepSet_mono (by omega) (hw₁s x hx))
  have h21' : ∀ x y, dirKin m x y ≠ 0 → w₁ x ≠ w₁ y → w₂ x = 1 := by
    intro x y hd hne
    by_cases hx : w₁ x = 0
    · have hy : w₁ y ≠ 0 := fun hy => hne (by rw [hx, hy])
      have hyx : y ≠ x := fun h => hne (by rw [h])
      have hd' : dirKin m y x ≠ 0 := by
        rw [← trace_dirKin_star]; exact star_ne_zero.2 hd
      exact hw₂one x (trace_deepSet_mono (by omega)
        (trace_deepSet_neighbour hyx hd' (hw₁s y hy)))
    · exact h21 x hx
  -- coefficients of the spectral subspace of `S` for `[-T, T]`
  set I := {i : n // |hS.eigenvalues i| ≤ T}
  have hon : Orthonormal ℂ fun i : I => hS.eigenvectorBasis i.val :=
    hS.eigenvectorBasis.orthonormal.comp _ Subtype.val_injective
  set Φ : EuclideanSpace ℂ I →ₗ[ℂ] EuclideanSpace ℂ n :=
    Fintype.linearCombination ℂ (fun i : I => hS.eigenvectorBasis i.val) ∘ₗ
      (WithLp.linearEquiv 2 ℂ (I → ℂ)).toLinearMap with hΦdef
  set M : EuclideanSpace ℂ I →ₗ[ℂ] EuclideanSpace ℂ I :=
    Matrix.toEuclideanLin (Matrix.diagonal fun i : I => (hS.eigenvalues i.val : ℂ)) with hMdef
  have hΦsum : ∀ f, Φ f = ∑ i, f i • hS.eigenvectorBasis i.val := fun f => rfl
  have hMapply : ∀ f i, M f i = (hS.eigenvalues i.val : ℂ) * f i := by
    intro f i
    rw [hMdef, Matrix.toLpLin_apply, PiLp.toLp_apply, Matrix.mulVec_diagonal]
  have hΦ : ∀ f, ‖Φ f‖ = ‖f‖ := by
    intro f
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← inner_self_eq_norm_sq (𝕜 := ℂ),
      hΦsum, hon.inner_sum, EuclideanSpace.norm_sq_eq, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.conj_mul', ← Complex.ofReal_pow]
    exact Complex.ofReal_re _
  have hM : ∀ f, ‖M f‖ ≤ T * ‖f‖ := by
    intro f
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [hMapply, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) i.property 2) (by positivity)
  have hSΦ : ∀ f, S.mulVec (Φ f) = Φ (M f) := by
    intro f
    have heig : ∀ i : n, Matrix.toEuclideanLin S (hS.eigenvectorBasis i) =
        (hS.eigenvalues i : ℂ) • hS.eigenvectorBasis i := by
      intro i
      refine PiLp.ext fun x => ?_
      rw [Matrix.toLpLin_apply, PiLp.toLp_apply, hS.mulVec_eigenvectorBasis, PiLp.smul_apply,
        Pi.smul_apply, Complex.real_smul, smul_eq_mul]
    have : Matrix.toEuclideanLin S (Φ f) = Φ (M f) := by
      rw [hΦsum, hΦsum, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, heig, smul_smul, hMapply, mul_comm]
    exact congrArg WithLp.ofLp this
  -- restriction to the square and to its deep sites
  set D : EuclideanSpace ℂ n →ₗ[ℂ] EuclideanSpace ℂ (Fin m × Fin m) :=
    (WithLp.linearEquiv 2 ℂ (Fin m × Fin m → ℂ)).symm.toLinearMap ∘ₗ LinearMap.funLeft ℂ ℂ ι ∘ₗ
      (WithLp.linearEquiv 2 ℂ (n → ℂ)).toLinearMap with hDdef
  have hDapply : ∀ g x, D g x = g (ι x) := fun g x => rfl
  have hD : ∀ g, ‖D g‖ ≤ ‖g‖ := by
    intro g
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp only [hDapply]
    rw [← Finset.sum_map Finset.univ ι fun z => ‖g z‖ ^ 2]
    exact Finset.sum_le_univ_sum_of_nonneg fun z => by positivity
  have hrows : ∀ f x, x ∈ deepSet m 1 →
      (dirOp κ U).mulVec (D (Φ f)) x = D (Φ (M f)) x := by
    intro f x hx
    rw [hDapply, ← congrFun (hSΦ f) (ι x)]
    refine Fintype.sum_of_injective ι ι.injective (fun y => dirOp κ U x y * D (Φ f) y)
      (fun z => S (ι x) z * Φ f z) (fun z hz => ?_) (fun y => ?_)
    · rw [hzeroS x hx z hz, zero_mul]
    · rw [hrowS x hx y, hDapply]
  set X := deepSet m (4 * L) with hX
  set R : EuclideanSpace ℂ I →ₗ[ℂ] EuclideanSpace ℂ X :=
    (WithLp.linearEquiv 2 ℂ (X → ℂ)).symm.toLinearMap ∘ₗ
      LinearMap.funLeft ℂ ℂ (fun x : X => ι x.val) ∘ₗ
      (WithLp.linearEquiv 2 ℂ (n → ℂ)).toLinearMap ∘ₗ Φ with hRdef
  have hRapply : ∀ f (x : X), R f x = D (Φ f) x.val := fun f x => rfl
  have hRnorm : ∀ f, ‖R f‖ ^ 2 = ∑ x ∈ X, ‖D (Φ f) x‖ ^ 2 := by
    intro f
    rw [EuclideanSpace.norm_sq_eq]
    simp only [hRapply]
    exact Finset.sum_coe_sort X fun x => ‖D (Φ f) x‖ ^ 2
  have hv : ∀ f, ‖D (Φ f)‖ ≤ ‖f‖ := fun f => (hD _).trans_eq (hΦ f)
  have hR1 : ∀ f, ‖R f‖ ^ 2 ≤ ‖f‖ ^ 2 := by
    intro f
    refine le_trans ?_ (pow_le_pow_left₀ (norm_nonneg _) (hv f) 2)
    rw [hRnorm, EuclideanSpace.norm_sq_eq]
    exact Finset.sum_le_univ_sum_of_nonneg fun z => by positivity
  have hW0 : 0 ≤ W := zero_le_one.trans hW
  have hdecay : ∀ k : ℕ, ∃ V : Submodule ℂ (EuclideanSpace ℂ I),
      (Module.finrank ℂ (EuclideanSpace ℂ I) : ℝ) ≤
        Module.finrank ℂ V + 9 * W * (1 + T) * 2 ^ k ∧
      ∀ f ∈ V, ‖R f‖ ^ 2 ≤ (1 / 4) ^ k * ‖f‖ ^ 2 := by
    intro k
    set t : ℝ := 2 ^ (k + 1) * (1 + T) with ht
    have ht0 : 0 ≤ t := by positivity
    let J := {j : Fin m × Fin m // hK.eigenvalues j ≤ t}
    let P : (Fin m × Fin m → ℝ) → EuclideanSpace ℂ (Fin m × Fin m) →ₗ[ℂ] (J → ℂ) := fun w =>
      LinearMap.pi fun j => (innerₛₗ ℂ (hK.eigenvectorBasis j.val)) ∘ₗ
        Matrix.toEuclideanLin (Matrix.diagonal fun x => (w x : ℂ))
    have hP : ∀ w g, P w g = 0 → ∀ j, hK.eigenvalues j ≤ t →
        inner ℂ (hK.eigenvectorBasis j) (WithLp.toLp 2 fun x => (w x : ℂ) * g x) = 0 := by
      intro w g h j hj
      have hcut : Matrix.toEuclideanLin (Matrix.diagonal fun x => (w x : ℂ)) g =
          WithLp.toLp 2 fun x => (w x : ℂ) * g x := by
        refine PiLp.ext fun x => ?_
        rw [Matrix.toLpLin_apply, PiLp.toLp_apply, PiLp.toLp_apply, Matrix.mulVec_diagonal]
      rw [← hcut]
      exact congrFun h ⟨j, hj⟩
    let Ψ := (P w₁ ∘ₗ D ∘ₗ Φ).prod ((P w₂ ∘ₗ D ∘ₗ Φ).prod (P w₂ ∘ₗ D ∘ₗ Φ ∘ₗ M))
    refine ⟨LinearMap.ker Ψ, ?_, fun f hf => ?_⟩
    · have h1 := Ψ.finrank_range_add_finrank_ker
      have h2 : Module.finrank ℂ (LinearMap.range Ψ) ≤ 3 * specCount hK t := by
        refine (Submodule.finrank_le _).trans_eq ?_
        have hJ : Fintype.card J = specCount hK t := Fintype.card_subtype _
        rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_fintype_fun_eq_card, hJ]
        ring
      have h3 : (Module.finrank ℂ (EuclideanSpace ℂ I) : ℝ) ≤
          3 * specCount hK t + Module.finrank ℂ (LinearMap.ker Ψ) := by
        exact_mod_cast (show Module.finrank ℂ (EuclideanSpace ℂ I) ≤
          3 * specCount hK t + Module.finrank ℂ (LinearMap.ker Ψ) by omega)
      have h4 : (specCount hK t : ℝ) ≤ W * (1 + t) := hcount t ht0
      have h5 : 1 + t ≤ 3 * (1 + T) * 2 ^ k := by
        have : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ one_le_two
        have : (1 : ℝ) ≤ 2 ^ k * (1 + T) := by nlinarith
        rw [ht, pow_succ]; linarith
      have h6 := mul_le_mul_of_nonneg_left h5 hW0
      linarith
    · have hΨ : Ψ f = 0 := hf
      have h₁ : P w₁ (D (Φ f)) = 0 := congrArg Prod.fst hΨ
      have h₂ : P w₂ (D (Φ f)) = 0 := congrArg (Prod.fst ∘ Prod.snd) hΨ
      have h₃ : P w₂ (D (Φ (M f))) = 0 := congrArg (Prod.snd ∘ Prod.snd) hΨ
      set v := D (Φ f) with hvdef
      set u := D (Φ (M f)) with hudef
      set u' := D (Φ (M (M f))) with hu'def
      set p : EuclideanSpace ℂ (Fin m × Fin m) := WithLp.toLp 2 fun x => (w₂ x : ℂ) * v x
        with hpdef
      set q : EuclideanSpace ℂ (Fin m × Fin m) := WithLp.toLp 2 fun x => (w₂ x : ℂ) * u x
        with hqdef
      have hA := trace_energy U hL hκ hκL w₂ hw₂ hw₂L v u v u
        (fun x hx => hrows f x (trace_deepSet_mono (by omega) (hw₂s x hx)))
        (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ _ => rfl) (hP w₂ v h₂)
      have hB := trace_energy U hL hκ hκL w₂ hw₂ hw₂L u u' u u'
        (fun x hx => hrows (M f) x (trace_deepSet_mono (by omega) (hw₂s x hx)))
        (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ _ => rfl) (hP w₂ u h₃)
      have hC := trace_energy U hL hκ hκL w₁ hw₁ hw₁L v u p q
        (fun x hx => hrows f x (trace_deepSet_mono (by omega) (hw₁s x hx)))
        (fun x hx => by simp [hpdef, h21 x hx]) (fun x hx => by simp [hqdef, h21 x hx])
        (fun x y hd hne => by simp [hpdef, h21' x y hd hne]) (hP w₁ v h₁)
      have hpn : ‖p‖ ^ 2 = ∑ x, ‖(w₂ x : ℂ) * v x‖ ^ 2 := EuclideanSpace.norm_sq_eq p
      have hqn : ‖q‖ ^ 2 = ∑ x, ‖(w₂ x : ℂ) * u x‖ ^ 2 := EuclideanSpace.norm_sq_eq q
      rw [← hpn] at hA
      rw [← hqn] at hB
      have hvf : ‖v‖ ≤ ‖f‖ := hv f
      have huf : ‖u‖ ≤ T * ‖f‖ := (hv _).trans (hM f)
      have hu'f : ‖u'‖ ≤ T * (T * ‖f‖) :=
        (hv _).trans ((hM _).trans (mul_le_mul_of_nonneg_left (hM f) hT))
      have hA' : t * ‖p‖ ^ 2 ≤ (T + 2) * ‖f‖ ^ 2 := by
        have h1 := mul_le_mul hvf huf (norm_nonneg _) (norm_nonneg _)
        have h2 := pow_le_pow_left₀ (norm_nonneg v) hvf 2
        linarith
      have hB' : t * ‖q‖ ^ 2 ≤ T ^ 2 * ((T + 2) * ‖f‖ ^ 2) := by
        have h1 := mul_le_mul huf hu'f (norm_nonneg _) (by positivity)
        have h2 := pow_le_pow_left₀ (norm_nonneg u) huf 2
        linarith
      have hAB : t * (‖p‖ * ‖q‖) ≤ T * ((T + 2) * ‖f‖ ^ 2) := by
        refine (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 ?_
        have := mul_le_mul hA' hB' (by positivity) (by positivity)
        linear_combination this
      have hfin : t ^ 2 * ∑ x, ‖(w₁ x : ℂ) * v x‖ ^ 2 ≤ (T + 2) ^ 2 * ‖f‖ ^ 2 := by
        have h1 := mul_le_mul_of_nonneg_left hC ht0
        linear_combination h1 + hAB + 2 * hA'
      have h4 : (4 : ℝ) ^ k * ∑ x, ‖(w₁ x : ℂ) * v x‖ ^ 2 ≤ ‖f‖ ^ 2 := by
        have h1 : (T + 2) ^ 2 ≤ 4 * (1 + T) ^ 2 := by nlinarith
        have h2 : t ^ 2 = 4 * (1 + T) ^ 2 * 4 ^ k := by
          rw [ht, show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, mul_comm 2 k, pow_mul]; ring
        refine le_of_mul_le_mul_left ?_ (show (0 : ℝ) < 4 * (1 + T) ^ 2 by positivity)
        rw [← mul_assoc, ← h2]
        exact hfin.trans (mul_le_mul_of_nonneg_right h1 (by positivity))
      have hRw : ‖R f‖ ^ 2 ≤ ∑ x, ‖(w₁ x : ℂ) * v x‖ ^ 2 := by
        rw [hRnorm]
        refine le_trans (le_of_eq (Finset.sum_congr rfl fun x hx => ?_))
          (Finset.sum_le_univ_sum_of_nonneg (s := X) fun x => by positivity)
        rw [hw₁one x (trace_deepSet_mono (by omega) hx), Complex.ofReal_one, one_mul]
      refine hRw.trans ?_
      rw [div_pow, one_pow, div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity), mul_comm]
      exact h4
  have hmain := trace_sum_le_of_decay (EuclideanSpace.basisFun I ℂ) R
    (B := 9 * W * (1 + T)) (by positivity) hR1 hdecay
  have hbasis : ∀ i : I, Φ (EuclideanSpace.basisFun I ℂ i) = hS.eigenvectorBasis i.val := by
    intro i
    rw [EuclideanSpace.basisFun_apply, hΦsum, Finset.sum_eq_single i]
    · simp
    · intro j _ hj; simp [hj]
    · simp
  rw [Finset.sum_subtype (p := fun i => |hS.eigenvalues i| ≤ T) _ (by simp)]
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_)) (hmain.trans_eq (by ring))
  rw [hRnorm, hbasis, Finset.sum_map]
  rfl

/-- For several components the trace bounds add, §4.2 [ext:3.2]. -/
theorem TraceGrowth.union {S : Matrix n n ℂ} {hS : S.IsHermitian} {X X' : Finset n} {U U' : ℝ}
    (h : TraceGrowth hS X U) (h' : TraceGrowth hS X' U') : TraceGrowth hS (X ∪ X') (U + U') := by
  intro T hT
  calc _ ≤ ∑ i with |hS.eigenvalues i| ≤ T, ((∑ x ∈ X, ‖hS.eigenvectorBasis i x‖ ^ 2) +
        (∑ x ∈ X', ‖hS.eigenvectorBasis i x‖ ^ 2)) := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [← Finset.sum_union_inter]
        exact le_add_of_nonneg_right (Finset.sum_nonneg fun x _ => by positivity)
    _ ≤ U * (1 + T) + U' * (1 + T) := by
        rw [Finset.sum_add_distrib]; exact add_le_add (h T hT) (h' T hT)
    _ = (U + U') * (1 + T) := by ring

/-- When the interior is the whole set, the count itself gives the growth, as used in the proof
of (8.11) [disp:proxy:11]. -/
theorem traceGrowth_univ {S : Matrix n n ℂ} (hS : S.IsHermitian) {U : ℝ}
    (h : ∀ T : ℝ, 0 ≤ T → (specCount hS T : ℝ) ≤ U * (1 + T)) :
    TraceGrowth hS Finset.univ U := by
  intro T hT
  have h1 : ∀ i, ∑ x, ‖hS.eigenvectorBasis i x‖ ^ 2 = 1 := by
    intro i
    rw [← EuclideanSpace.norm_sq_eq, hS.eigenvectorBasis.orthonormal.1 i, one_pow]
  simp_rw [h1]
  rw [Finset.sum_const, nsmul_one]
  refine le_trans ?_ (h T hT)
  exact_mod_cast Finset.card_le_card
    (Finset.monotone_filter_right _ fun i _ hi => (le_abs_self _).trans hi)

end AndersonEdge
