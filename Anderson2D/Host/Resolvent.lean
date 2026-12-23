module

public import Anderson2D.Flow.BaseRoot
public import Anderson2D.Flow.Root
public import Mathlib.Data.ZMod.ValMinAbs

/-!
# The resolvent of the corrected scaled Hamiltonian

Range and row-sum bounds, the resolvent `G(u) = (ℋ − β[u])⁻¹` at `E = 0`, its diagonal and the
mixed matrix `Q(u, v)`, the difference identity, the root defect, the local decay (17.4), and
the overlap identity (17.6) for two tori.
-/

@[expose] public section

open Matrix
open Anderson2D Anderson2D.Flow

noncomputable section

namespace Anderson2D.Host

variable {l : ℕ} [NeZero l]

/-- The range of `ℋ` is at most `R`: `ℋ_xz = 0` when `d(x, z) > R`. -/
def RangeLe (H : Matrix (Site l) (Site l) ℂ) (R : ℝ) : Prop :=
  ∀ x z, R < (torusDist x z : ℝ) → H x z = 0

/-- The absolute row sums of `ℋ` are at most `R`. -/
def RowSumLe (H : Matrix (Site l) (Site l) ℂ) (R : ℝ) : Prop := ∀ x, ∑ z, ‖H x z‖ ≤ R

/-- `G(u) = (ℋ − β[u])⁻¹` of Section 17.2, the pencil (4.2) at `E = 0`. -/
def green (H : Matrix (Site l) (Site l) ℂ) (β : ℝ) (u : Site l → ℂ) :
    Matrix (Site l) (Site l) ℂ :=
  (fieldPencil H 0 β u)⁻¹

/-- `F(u) = diag G(u)`. -/
def diagF (H : Matrix (Site l) (Site l) ℂ) (β : ℝ) (u : Site l → ℂ) : Site l → ℂ :=
  fun x => green H β u x x

/-- `Q(u, v)_xz = β G(u)_xz G(v)_xz`. -/
def qMix (H : Matrix (Site l) (Site l) ℂ) (β : ℝ) (u v : Site l → ℂ) :
    Matrix (Site l) (Site l) ℂ :=
  of fun x z => (β : ℂ) * green H β u x z * green H β v x z

/-! ### The resolvent identities -/

omit [NeZero l] in
/-- The pencils at two fields differ by `β diag (u − v)`. -/
private theorem resolvent_pencil_sub (H : Matrix (Site l) (Site l) ℂ) (β : ℝ)
    (u v : Site l → ℂ) :
    fieldPencil H 0 β v - fieldPencil H 0 β u = (β : ℂ) • diagonal (u - v) := by
  ext x y
  by_cases h : x = y
  · subst h
    simp [fieldPencil]
    ring
  · simp [fieldPencil, diagonal_apply_ne _ h]

/-- The first resolvent identity `G(u) − G(v) = β G(u) diag (u − v) G(v)`. -/
private theorem resolvent_sub_eq {H : Matrix (Site l) (Site l) ℂ} (β : ℝ) {u v : Site l → ℂ}
    (hu : IsUnit (fieldPencil H 0 β u).det) (hv : IsUnit (fieldPencil H 0 β v).det) :
    green H β u - green H β v =
      (β : ℂ) • (green H β u * diagonal (u - v) * green H β v) := by
  have h1 : green H β u * fieldPencil H 0 β u = 1 := Matrix.nonsing_inv_mul _ hu
  have h2 : fieldPencil H 0 β v * green H β v = 1 := Matrix.mul_nonsing_inv _ hv
  have h3 := resolvent_pencil_sub H β u v
  calc green H β u - green H β v
      = green H β u * (fieldPencil H 0 β v - fieldPencil H 0 β u) * green H β v := by
        rw [mul_sub, sub_mul, mul_assoc (green H β u) (fieldPencil H 0 β v), h2, mul_one,
          h1, one_mul]
    _ = _ := by rw [h3, mul_smul_comm, smul_mul_assoc]

/-- `F(u) − F(v) = Q(u, v)(u − v)` for real symmetric `ℋ` (Section 17.2). -/
theorem diagF_sub {H : Matrix (Site l) (Site l) ℂ} (hH : RealSym H) (β : ℝ) {u v : Site l → ℂ}
    (hu : IsUnit (fieldPencil H 0 β u).det) (hv : IsUnit (fieldPencil H 0 β v).det) :
    diagF H β u - diagF H β v = qMix H β u v *ᵥ (u - v) := by
  funext x
  have hx := congrFun (congrFun (resolvent_sub_eq β hu hv) x) x
  rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply] at hx
  simp only [Matrix.mul_diagonal, smul_eq_mul, Pi.sub_apply] at hx
  have hs : ∀ z, green H β v z x = green H β v x z := fun z =>
    root_resolvent_symm hH.1 hH.2 hv x z
  simp only [diagF, Pi.sub_apply, mulVec, dotProduct, qMix, of_apply]
  rw [hx, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [hs z]
  ring

/-- For a positive root `ν` of (4.2) at `E = 0` and invertible `ℋ − β[v]`:
`(I − Q(ν, v))(ν − v) = F(v) − v` (Section 17.2). -/
theorem root_defect {H : Matrix (Site l) (Site l) ℂ} (hH : RealSym H) {β : ℝ}
    {ν v : Site l → ℂ} (hν : IsPositiveRoot H 0 β ν) (hv : IsUnit (fieldPencil H 0 β v).det) :
    (1 - qMix H β ν v) *ᵥ (ν - v) = diagF H β v - v := by
  have h := diagF_sub hH β hν.1 hv
  have hF : diagF H β ν = ν := funext fun x => (hν.2.1 x).symm
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, ← h, hF]
  abel

/-! ### The torus distance -/

/-- The cyclic distance is the absolute value of the least-absolute-value representative. -/
private lemma resolvent_cyclicDist_eq (x y : ZMod l) :
    cyclicDist x y = (x - y).valMinAbs.natAbs := by
  rw [cyclicDist, ZMod.valMinAbs_natAbs_eq_min, ← neg_sub x y, ZMod.neg_val]
  split_ifs with h
  · simp [h]
  · rfl

/-- Adding an integer `k` moves the least-absolute-value representative by at most `|k|`. -/
private lemma resolvent_valMinAbs_add_le (a : ZMod l) (k : ℤ) :
    (a + k).valMinAbs.natAbs ≤ a.valMinAbs.natAbs + k.natAbs := by
  have h := ZMod.natAbs_min_of_le_div_two l (a + k).valMinAbs (a.valMinAbs + k)
    (by push_cast [ZMod.coe_valMinAbs]; rfl) (ZMod.natAbs_valMinAbs_le _)
  omega

/-- The cyclic distance is symmetric. -/
private lemma resolvent_cyclicDist_comm (a b : ZMod l) : cyclicDist a b = cyclicDist b a := by
  rw [resolvent_cyclicDist_eq, resolvent_cyclicDist_eq, ← neg_sub, ZMod.natAbs_valMinAbs_neg]

/-- The triangle inequality for the cyclic distance. -/
private lemma resolvent_cyclicDist_triangle (a b c : ZMod l) :
    cyclicDist a c ≤ cyclicDist a b + cyclicDist b c := by
  rw [resolvent_cyclicDist_eq, resolvent_cyclicDist_eq, resolvent_cyclicDist_eq]
  have h := resolvent_valMinAbs_add_le (a - b) (b - c).valMinAbs
  rw [ZMod.coe_valMinAbs, sub_add_sub_cancel] at h
  omega

/-- The cyclic distance of a point to itself vanishes. -/
private lemma resolvent_cyclicDist_self (a : ZMod l) : cyclicDist a a = 0 := by
  rw [resolvent_cyclicDist_eq, sub_self, ZMod.valMinAbs_zero, Int.natAbs_zero]

/-- The torus distance is symmetric. -/
private lemma resolvent_torusDist_comm (x y : Site l) : torusDist x y = torusDist y x := by
  rw [torusDist, torusDist, resolvent_cyclicDist_comm x.1, resolvent_cyclicDist_comm x.2]

/-- The torus distance of a site to itself vanishes. -/
private lemma resolvent_torusDist_self (x : Site l) : torusDist x x = 0 := by
  simp [torusDist, resolvent_cyclicDist_self]

/-- The triangle inequality for the torus distance. -/
private lemma resolvent_torusDist_triangle (x y z : Site l) :
    torusDist x z ≤ torusDist x y + torusDist y z := by
  have h1 := resolvent_cyclicDist_triangle x.1 y.1 z.1
  have h2 := resolvent_cyclicDist_triangle x.2 y.2 z.2
  simp only [torusDist]
  omega

/-- The distance to a fixed site changes by at most the distance between the two sites. -/
private lemma resolvent_dist_lipschitz (x y z : Site l) :
    |(torusDist x z : ℝ) - torusDist y z| ≤ torusDist x y := by
  have h1 := resolvent_torusDist_triangle x y z
  have h2 := resolvent_torusDist_triangle y x z
  rw [resolvent_torusDist_comm y x] at h2
  have h1' : (torusDist x z : ℝ) ≤ torusDist x y + torusDist y z := by exact_mod_cast h1
  have h2' : (torusDist y z : ℝ) ≤ torusDist x y + torusDist x z := by exact_mod_cast h2
  rw [abs_le]
  constructor <;> linarith

/-! ### The Euclidean norm -/

/-- The Euclidean norm `(∑ x, ‖f x‖²)^{1/2}` of a function on the sites. -/
def resolvent_l2 (f : Site l → ℂ) : ℝ := √(∑ x, ‖f x‖ ^ 2)

/-- The Euclidean norm is the norm of `EuclideanSpace`. -/
private lemma resolvent_l2_eq (f : Site l → ℂ) :
    resolvent_l2 f = ‖(WithLp.toLp 2 f : EuclideanSpace ℂ (Site l))‖ := by
  rw [EuclideanSpace.norm_eq]
  rfl

/-- The Euclidean norm is nonnegative. -/
private lemma resolvent_l2_nonneg (f : Site l → ℂ) : 0 ≤ resolvent_l2 f := Real.sqrt_nonneg _

/-- The square of the Euclidean norm is the sum of squares. -/
private lemma resolvent_l2_sq (f : Site l → ℂ) : resolvent_l2 f ^ 2 = ∑ x, ‖f x‖ ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- Each value is bounded by the Euclidean norm. -/
private lemma resolvent_norm_le_l2 (f : Site l → ℂ) (x : Site l) : ‖f x‖ ≤ resolvent_l2 f := by
  refine (Real.le_sqrt (norm_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)).2 ?_
  exact Finset.single_le_sum (f := fun y => ‖f y‖ ^ 2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ x)

/-- The Euclidean norm vanishes only at `0`. -/
private lemma resolvent_eq_zero_of_l2 {f : Site l → ℂ} (h : resolvent_l2 f ≤ 0) : f = 0 :=
  funext fun x => norm_le_zero_iff.1 ((resolvent_norm_le_l2 f x).trans h)

/-- The triangle inequality for the Euclidean norm. -/
private lemma resolvent_l2_add (f g : Site l → ℂ) :
    resolvent_l2 (f + g) ≤ resolvent_l2 f + resolvent_l2 g := by
  simp only [resolvent_l2_eq]
  exact norm_add_le (WithLp.toLp 2 f : EuclideanSpace ℂ (Site l)) (WithLp.toLp 2 g)

/-- The Euclidean norm of the negative. -/
private lemma resolvent_l2_neg (f : Site l → ℂ) : resolvent_l2 (-f) = resolvent_l2 f := by
  simp [resolvent_l2]

/-- The Cauchy–Schwarz inequality `|⟨f, g⟩| ≤ ‖f‖‖g‖`. -/
private lemma resolvent_cs (f g : Site l → ℂ) :
    ‖∑ x, star (f x) * g x‖ ≤ resolvent_l2 f * resolvent_l2 g := by
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_mul, norm_star]
  exact Real.sum_mul_le_sqrt_mul_sqrt _ _ _

/-! ### Coercivity of the pencil -/

/-- For Hermitian `ℋ`, `β > 0` and `Im u ≥ 1/2`, the pencil `ℋ − β[u]` satisfies
`‖(ℋ − β[u]) f‖ ≥ (β/2) ‖f‖`. -/
private lemma resolvent_coercive {H : Matrix (Site l) (Site l) ℂ} (hH : H.IsHermitian) {β : ℝ}
    (hβ : 0 < β) {u : Site l → ℂ} (hu : ∀ x, 1 / 2 ≤ (u x).im) (f : Site l → ℂ) :
    β / 2 * resolvent_l2 f ≤ resolvent_l2 (fieldPencil H 0 β u *ᵥ f) := by
  set g := fieldPencil H 0 β u *ᵥ f with hg
  have hgx : ∀ x, g x = (H *ᵥ f) x - (β : ℂ) * (u x * f x) := by
    intro x
    simp [hg, fieldPencil, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.mulVec_diagonal]
  have hs : (∑ x, star (f x) * g x).im = -(β * ∑ x, (u x).im * ‖f x‖ ^ 2) := by
    have h0 : (∑ x, star (f x) * (H *ᵥ f) x).im = 0 := by
      have := hH.im_star_dotProduct_mulVec_self f
      simpa [dotProduct] using this
    have h1 : ∀ x, star (f x) * g x =
        star (f x) * (H *ᵥ f) x - ((β * ‖f x‖ ^ 2 : ℝ) : ℂ) * u x := by
      intro x
      have h2 : star (f x) * f x = ((‖f x‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.conj_mul']
        push_cast
        rfl
      rw [hgx x]
      push_cast at h2 ⊢
      linear_combination (-(β : ℂ) * u x) * h2
    simp_rw [h1]
    rw [Finset.sum_sub_distrib, Complex.sub_im, h0, zero_sub, Complex.im_sum, Finset.mul_sum]
    simp only [Complex.im_ofReal_mul, neg_inj]
    exact Finset.sum_congr rfl fun x _ => by ring
  have hlow : β / 2 * resolvent_l2 f ^ 2 ≤ ‖∑ x, star (f x) * g x‖ := by
    have h1 : -(∑ x, star (f x) * g x).im ≤ ‖∑ x, star (f x) * g x‖ :=
      (neg_le_abs _).trans (Complex.abs_im_le_norm _)
    rw [hs, neg_neg, Finset.mul_sum] at h1
    refine le_trans ?_ h1
    rw [resolvent_l2_sq, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    have h := mul_nonneg hβ.le (mul_nonneg (sub_nonneg.2 (hu x)) (sq_nonneg ‖f x‖))
    linarith
  have hup := resolvent_cs f g
  by_cases hN : resolvent_l2 f = 0
  · rw [hN, mul_zero]
    exact resolvent_l2_nonneg _
  · have hpos : 0 < resolvent_l2 f := lt_of_le_of_ne (resolvent_l2_nonneg f) (Ne.symm hN)
    refine le_of_mul_le_mul_left ?_ hpos
    calc resolvent_l2 f * (β / 2 * resolvent_l2 f) = β / 2 * resolvent_l2 f ^ 2 := by ring
      _ ≤ _ := hlow.trans hup

/-! ### The Schur test -/

/-- The Schur test: if `‖E_xy‖ ≤ c ‖H_xy‖` and the absolute row and column sums of `H` are at
most `Z`, then `‖E f‖ ≤ c Z ‖f‖`. -/
private lemma resolvent_schur {E H : Matrix (Site l) (Site l) ℂ} {c Z : ℝ} (hc : 0 ≤ c)
    (hZ : 0 ≤ Z) (hE : ∀ x y, ‖E x y‖ ≤ c * ‖H x y‖) (hrow : ∀ x, ∑ y, ‖H x y‖ ≤ Z)
    (hcol : ∀ y, ∑ x, ‖H x y‖ ≤ Z) (f : Site l → ℂ) :
    resolvent_l2 (E *ᵥ f) ≤ c * Z * resolvent_l2 f := by
  have step1 : ∀ x, ‖(E *ᵥ f) x‖ ≤ c * ∑ y, ‖H x y‖ * ‖f y‖ := by
    intro x
    rw [Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun y _ => ?_)
    rw [norm_mul]
    nlinarith [hE x y, norm_nonneg (f y)]
  have step2 : ∀ x, (∑ y, ‖H x y‖ * ‖f y‖) ^ 2 ≤ Z * ∑ y, ‖H x y‖ * ‖f y‖ ^ 2 := by
    intro x
    have h := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (Finset.univ : Finset (Site l))
      (r := fun y => ‖H x y‖ * ‖f y‖) (f := fun y => ‖H x y‖)
      (g := fun y => ‖H x y‖ * ‖f y‖ ^ 2) (fun y _ => norm_nonneg _)
      (fun y _ => mul_nonneg (norm_nonneg _) (sq_nonneg _)) (fun y _ => le_of_eq (by ring))
    exact h.trans (mul_le_mul_of_nonneg_right (hrow x)
      (Finset.sum_nonneg fun y _ => mul_nonneg (norm_nonneg _) (sq_nonneg _)))
  have step3 : ∑ x, ‖(E *ᵥ f) x‖ ^ 2 ≤ (c * Z) ^ 2 * ∑ y, ‖f y‖ ^ 2 := by
    calc ∑ x, ‖(E *ᵥ f) x‖ ^ 2
        ≤ ∑ x, (c ^ 2 * Z) * ∑ y, ‖H x y‖ * ‖f y‖ ^ 2 := by
          refine Finset.sum_le_sum fun x _ => ?_
          have h1 := pow_le_pow_left₀ (norm_nonneg _) (step1 x) 2
          calc ‖(E *ᵥ f) x‖ ^ 2 ≤ (c * ∑ y, ‖H x y‖ * ‖f y‖) ^ 2 := h1
            _ = c ^ 2 * (∑ y, ‖H x y‖ * ‖f y‖) ^ 2 := by ring
            _ ≤ c ^ 2 * (Z * ∑ y, ‖H x y‖ * ‖f y‖ ^ 2) :=
                mul_le_mul_of_nonneg_left (step2 x) (sq_nonneg c)
            _ = _ := by ring
      _ = (c ^ 2 * Z) * ∑ y, ‖f y‖ ^ 2 * ∑ x, ‖H x y‖ := by
          rw [← Finset.mul_sum, Finset.sum_comm]
          congr 1
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun x _ => by ring
      _ ≤ (c ^ 2 * Z) * ∑ y, ‖f y‖ ^ 2 * Z := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ => ?_)
            (mul_nonneg (sq_nonneg c) hZ)
          exact mul_le_mul_of_nonneg_left (hcol y) (sq_nonneg _)
      _ = (c * Z) ^ 2 * ∑ y, ‖f y‖ ^ 2 := by rw [← Finset.sum_mul]; ring
  refine Real.sqrt_le_iff.2 ⟨mul_nonneg (mul_nonneg hc hZ) (resolvent_l2_nonneg f), ?_⟩
  rw [mul_pow, resolvent_l2_sq]
  exact step3

/-- (17.4) in the sharper form `|G(u)_xz| ≤ (4/β) e^{−θ d(x, z)}`, `θ = Z^{−8}`, for real
symmetric `ℋ` of range and absolute row sums at most `Z ≥ 3`, `β⁻¹ ≤ Z` and `min Im u ≥ 1/2`. -/
theorem green_decay {H : Matrix (Site l) (Site l) ℂ} {β Z : ℝ} (hH : RealSym H) (hZ : 3 ≤ Z)
    (hR : RangeLe H Z) (hS : RowSumLe H Z) (hβ : 0 < β) (hβZ : β⁻¹ ≤ Z) {u : Site l → ℂ}
    (hu : ∀ x, 1 / 2 ≤ (u x).im) :
    IsUnit (fieldPencil H 0 β u).det ∧
      ∀ x z, ‖green H β u x z‖ ≤ 4 / β * Real.exp (-(Z ^ 8)⁻¹ * (torusDist x z : ℝ)) := by
  have hZ0 : 0 < Z := by linarith
  have hZ1 : 1 ≤ Z := by linarith
  set θ : ℝ := (Z ^ 8)⁻¹ with hθ
  have hθ0 : 0 < θ := by positivity
  have hθZ : θ * Z ≤ 1 := by
    rw [hθ, inv_mul_le_iff₀ (by positivity), mul_one]
    calc Z = Z ^ 1 := (pow_one Z).symm
      _ ≤ Z ^ 8 := pow_le_pow_right₀ hZ1 (by norm_num)
  have hcZ : 2 * θ * Z * Z ≤ β / 4 := by
    have hZ5 : 8 ≤ Z ^ 5 := by
      calc (8 : ℝ) ≤ 3 ^ 5 := by norm_num
        _ ≤ Z ^ 5 := pow_le_pow_left₀ (by norm_num) hZ 5
    have hβ1 : Z⁻¹ ≤ β := by
      have := inv_anti₀ (inv_pos.2 hβ) hβZ
      rwa [inv_inv] at this
    have h8 : 2 * θ * Z * Z ≤ 2 * Z⁻¹ / 8 := by
      rw [hθ]
      have : 2 * (Z ^ 8)⁻¹ * Z * Z = 2 * (Z ^ 8)⁻¹ * Z ^ 2 := by ring
      rw [this, div_eq_mul_inv, ← sub_nonneg]
      have e1 : 2 * Z⁻¹ * 8⁻¹ - 2 * (Z ^ 8)⁻¹ * Z ^ 2 =
          2 * (Z ^ 8)⁻¹ * Z ^ 2 * (Z ^ 5 / 8 - 1) := by
        field_simp
      rw [e1]
      exact mul_nonneg (by positivity) (by linarith)
    linarith
  -- invertibility
  have hdet : IsUnit (fieldPencil H 0 β u).det := by
    rw [isUnit_iff_ne_zero]
    intro h0
    obtain ⟨f, hf, hAf⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    have h1 := resolvent_coercive hH.1 hβ hu f
    rw [hAf] at h1
    have hz : resolvent_l2 (0 : Site l → ℂ) = 0 := by simp [resolvent_l2]
    rw [hz] at h1
    exact hf (resolvent_eq_zero_of_l2 (by nlinarith [resolvent_l2_nonneg f]))
  refine ⟨hdet, fun x z => ?_⟩
  set A := fieldPencil H 0 β u with hA
  set φ : Site l → ℝ := fun y => (torusDist y z : ℝ) with hφ
  set vt : Site l → ℂ := fun y => ((Real.exp (θ * φ y) : ℝ) : ℂ) * green H β u y z with hvt
  set E : Matrix (Site l) (Site l) ℂ :=
    of fun a b => H a b * ((Real.exp (θ * (φ a - φ b)) - 1 : ℝ) : ℂ) with hE
  set e : Site l → ℂ := fun y => if y = z then 1 else 0 with he
  -- the conjugated equation `A vt + E vt = e`
  have hAE : ∀ a b, A a b + E a b = A a b * ((Real.exp (θ * (φ a - φ b)) : ℝ) : ℂ) := by
    intro a b
    by_cases hab : a = b
    · subst hab
      simp [hE]
    · have h1 : A a b = H a b := by simp [hA, fieldPencil, diagonal_apply_ne _ hab]
      simp only [hE, of_apply, h1]
      push_cast
      ring
  have hAG : A * green H β u = 1 := Matrix.mul_nonsing_inv _ hdet
  have hconj : A *ᵥ vt + E *ᵥ vt = e := by
    funext a
    rw [← Matrix.add_mulVec]
    have h1 : ((A + E) *ᵥ vt) a = ((Real.exp (θ * φ a) : ℝ) : ℂ) * (A * green H β u) a z := by
      simp only [mulVec, dotProduct, Matrix.add_apply, hAE, hvt, Matrix.mul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      have h2 : ((Real.exp (θ * (φ a - φ b)) : ℝ) : ℂ) * ((Real.exp (θ * φ b) : ℝ) : ℂ) =
          ((Real.exp (θ * φ a) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, ← Real.exp_add]
        congr 2
        ring
      linear_combination (A a b * green H β u b z) * h2
    rw [h1, hAG, Matrix.one_apply]
    by_cases haz : a = z
    · subst haz
      simp [he, hφ, resolvent_torusDist_self]
    · simp [he, haz]
  -- the entries of `E` are controlled by those of `H`
  have hEbd : ∀ a b, ‖E a b‖ ≤ (2 * θ * Z) * ‖H a b‖ := by
    intro a b
    by_cases h0 : H a b = 0
    · simp [hE, h0]
    · have hd : (torusDist a b : ℝ) ≤ Z := by
        by_contra hlt
        exact h0 (hR a b (not_le.1 hlt))
      have hlip := resolvent_dist_lipschitz a b z
      have ht : |θ * (φ a - φ b)| ≤ θ * Z := by
        rw [abs_mul, abs_of_pos hθ0]
        exact mul_le_mul_of_nonneg_left (hlip.trans hd) hθ0.le
      have hexp := Real.abs_exp_sub_one_le (ht.trans hθZ)
      simp only [hE, of_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      rw [mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      calc |Real.exp (θ * (φ a - φ b)) - 1| ≤ 2 * |θ * (φ a - φ b)| := hexp
        _ ≤ 2 * (θ * Z) := by linarith
        _ = 2 * θ * Z := by ring
  have hcol : ∀ b, ∑ a, ‖H a b‖ ≤ Z := by
    intro b
    have : ∀ a, ‖H a b‖ = ‖H b a‖ := fun a => by
      rw [← hH.1.apply a b, norm_star]
    simp_rw [this]
    exact hS b
  have hEn : resolvent_l2 (E *ᵥ vt) ≤ β / 4 * resolvent_l2 vt := by
    refine (resolvent_schur (by positivity) hZ0.le hEbd hS hcol vt).trans ?_
    exact mul_le_mul_of_nonneg_right (by linarith) (resolvent_l2_nonneg _)
  have he1 : resolvent_l2 e = 1 := by
    have : ∑ y, ‖e y‖ ^ 2 = 1 := by
      have h1 : ∀ y, ‖e y‖ ^ 2 = if y = z then (1 : ℝ) else 0 := by
        intro y
        by_cases hy : y = z <;> simp [he, hy]
      simp [h1]
    rw [resolvent_l2, this, Real.sqrt_one]
  have hN : resolvent_l2 vt ≤ 4 / β := by
    have h1 := resolvent_coercive hH.1 hβ hu vt
    have h2 : A *ᵥ vt = e + -(E *ᵥ vt) := by
      rw [← hconj]
      abel
    have h3 := resolvent_l2_add e (-(E *ᵥ vt))
    rw [← h2, resolvent_l2_neg, he1] at h3
    rw [le_div_iff₀ hβ]
    nlinarith [resolvent_l2_nonneg vt]
  -- the entry
  have hentry := (resolvent_norm_le_l2 vt x).trans hN
  have hnorm : ‖vt x‖ = Real.exp (θ * φ x) * ‖green H β u x z‖ := by
    simp only [hvt, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  rw [hnorm] at hentry
  have hexp : Real.exp (-(Z ^ 8)⁻¹ * (torusDist x z : ℝ)) = (Real.exp (θ * φ x))⁻¹ := by
    rw [← Real.exp_neg]
    congr 1
    simp [hθ, hφ]
  rw [hexp, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
  linarith

/-- (17.6): for two tori, invertible pencils and any `J`,
`G₁J − JG₂ = G₁(Jℋ₂ − ℋ₁J + β(diag(u₁)J − J diag(u₂)))G₂`. -/
theorem green_overlap {l₁ l₂ : ℕ} [NeZero l₁] [NeZero l₂] (H₁ : Matrix (Site l₁) (Site l₁) ℂ)
    (H₂ : Matrix (Site l₂) (Site l₂) ℂ) (β : ℝ) (u₁ : Site l₁ → ℂ) (u₂ : Site l₂ → ℂ)
    (h₁ : IsUnit (fieldPencil H₁ 0 β u₁).det) (h₂ : IsUnit (fieldPencil H₂ 0 β u₂).det)
    (J : Matrix (Site l₁) (Site l₂) ℂ) :
    green H₁ β u₁ * J - J * green H₂ β u₂ =
      green H₁ β u₁ * (J * H₂ - H₁ * J + (β : ℂ) • (diagonal u₁ * J - J * diagonal u₂)) *
        green H₂ β u₂ := by
  have h1 : green H₁ β u₁ * fieldPencil H₁ 0 β u₁ = 1 := Matrix.nonsing_inv_mul _ h₁
  have h2 : fieldPencil H₂ 0 β u₂ * green H₂ β u₂ = 1 := Matrix.mul_nonsing_inv _ h₂
  have hmid : J * H₂ - H₁ * J + (β : ℂ) • (diagonal u₁ * J - J * diagonal u₂) =
      J * fieldPencil H₂ 0 β u₂ - fieldPencil H₁ 0 β u₁ * J := by
    simp only [fieldPencil, Complex.ofReal_zero, zero_smul, sub_zero, Matrix.mul_sub,
      Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, smul_sub]
    abel
  rw [hmid, Matrix.mul_sub, Matrix.sub_mul]
  simp only [Matrix.mul_assoc]
  rw [h2, ← Matrix.mul_assoc (green H₁ β u₁) (fieldPencil H₁ 0 β u₁), h1, Matrix.one_mul,
    Matrix.mul_one]

end Anderson2D.Host
