module

public import Anderson2D.Return.Localize
public import Anderson2D.Return.JointRows
public import Anderson2D.Return.TransferData
public import Anderson2D.Flow.Root
public import Anderson2D.Flow.BaseRoot
public import Anderson2D.Host.Resolvent

/-!
# Witness data of a failed inverse test

The witness data of (18.8) [re:witness], the bounds of the common event at a state, the protected
pairs of (18.5) [re:protected], and the passage from a failed inverse test of (18.2) [re:tests] to
witness data.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Return
open scoped NNReal

noncomputable section

namespace Anderson2D.Return

open Anderson2D.Host

variable {L : ℕ} [NeZero L]

/-- `⟨v, (Im G) v⟩ = ‖(Im G)^{1/2} v‖²`. -/
def jointImForm (G : Matrix (Site L) (Site L) ℂ) (v : Site L → ℂ) : ℝ :=
  (star v ⬝ᵥ (G *ᵥ v)).im

/-- `a = max_{z ∈ F} |(G^b χ)_z|`. -/
def jointWitnessMax (Gb : Matrix (Site L) (Site L) ℂ) (F : Finset (Site L))
    (χ : Site L → ℂ) : ℝ :=
  ((F.sup fun z => ‖(Gb *ᵥ χ) z‖₊ : ℝ≥0) : ℝ)

/-- The normalized witness `u = G^b χ / a`. -/
def jointWitnessVec (Gb : Matrix (Site L) (Site L) ℂ) (F : Finset (Site L))
    (χ : Site L → ℂ) : Site L → ℂ :=
  (((jointWitnessMax Gb F χ)⁻¹ : ℝ) : ℂ) • (Gb *ᵥ χ)

/-- Witness data of (18.8) [re:witness] at exponent `θ`. -/
def JointWitness (Gb : Matrix (Site L) (Site L) ℂ) (F A : Finset (Site L)) (Z θ T : ℝ)
    (isNorm : Bool) (x : Site L) (χ : Site L → ℂ) : Prop :=
  (∃ z ∈ F, (torusDist x z : ℝ) ≤ Real.exp (3 * T)) ∧ (∀ z ∉ insert x F, χ z = 0) ∧
    ∑ z, ‖χ z‖ ^ 2 = 1 ∧ (isNorm = false → χ = Pi.single x 1) ∧
    0 < jointWitnessMax Gb F χ ∧ (jointWitnessMax Gb F χ)⁻¹ ≤ Z ^ 3 ∧
    (Real.sqrt (jointImForm Gb χ) + if isNorm then 1 else 0) / jointWitnessMax Gb F χ ≤
      Z ^ 6 * Real.exp (-(θ * T)) ∧
    (isNorm = true → Real.exp (5 * θ * T) * (Z ^ 4)⁻¹ ≤ jointWitnessMax Gb F χ) ∧
    Real.sqrt (∑ z ∈ A, ‖jointWitnessVec Gb F χ z‖ ^ 2) ≤ Z ^ 7

/-- The bounds of the common event at a state `d` with matrix `H`: `H`
real symmetric, `d.ν` the positive root of (4.2) at `E = 0`, `d.G` its resolvent, entries `≤ Z`,
`Im ν ≥ 1/Z`, range and off-diagonal row sums `≤ e^{T/8}`. -/
def JointGood' (d : RespData L) (H : Matrix (Site L) (Site L) ℂ) (Z T : ℝ) : Prop :=
  RealSym H ∧ IsPositiveRoot H 0 d.β d.ν ∧ d.G = green H d.β d.ν ∧ (∀ x z, ‖d.G x z‖ ≤ Z) ∧
    (∀ x, Z⁻¹ ≤ (d.ν x).im) ∧
    ∃ R₀ S₀ : ℝ, RangeLe H R₀ ∧ JointOffRowSumLe H S₀ ∧ R₀ ≤ Real.exp (T / 8) ∧
      S₀ ≤ Real.exp (T / 8)

/-- First inequality of (18.5) [re:protected] for every prescribed pair `D' ⊆ D`. -/
def JointProtected (H : Matrix (Site L) (Site L) ℂ) (β : ℝ) (ν : Site L → ℂ)
    (pairs : Finset (Finset (Site L) × Finset (Site L))) (d₁ : ℝ) (k : ℕ) (ε T : ℝ) : Prop :=
  ∀ p ∈ pairs, ∃ W : Submodule ℝ (Site L → ℝ), (∀ v ∈ W, ∀ z ∉ p.2, v z = 0) ∧
    d₁ * k ≤ Module.finrank ℝ W ∧
    ∀ v ∈ W, Real.exp (-(ε * T / 2)) * ∑ z, v z ^ 2 ≤
      ∑ x, β * (ν x).im * ‖∑ z, green H β ν x z * (v z : ℂ)‖ ^ 2

/-- The source `ξ = −Δu + 1_small χ/a` in the proof of Lemma 14 [re:joint]. -/
def jointSource (Δ : Matrix (Site L) (Site L) ℂ) (u χ : Site L → ℂ) (a : ℝ) (isNorm : Bool) :
    Site L → ℂ :=
  -(Δ *ᵥ u) + if isNorm then 0 else ((a⁻¹ : ℝ) : ℂ) • χ

/-- `ι_A[w] δX_A`. -/
def jointBlockMul (A : Finset (Site L)) (w : Site L → ℂ) (δX : Site L → ℝ) : Site L → ℂ :=
  fun z => if z ∈ A then w z * (δX z : ℂ) else 0

/-! ### Block norms -/

/-- The restriction of `f` to the sites of `S` (zero elsewhere). -/
def witness_mask (S : Finset (Site L)) (f : Site L → ℂ) : Site L → ℂ :=
  fun z => if z ∈ S then f z else 0

/-- The Euclidean norm of `f` restricted to the sites of `S`. -/
def witness_blk (S : Finset (Site L)) (f : Site L → ℂ) : ℝ :=
  resolvent_l2 (witness_mask S f)

/-- The Euclidean norm is the norm of `EuclideanSpace`. -/
private lemma witness_l2_eq (f : Site L → ℂ) :
    resolvent_l2 f = ‖(WithLp.toLp 2 f : EuclideanSpace ℂ (Site L))‖ := by
  rw [EuclideanSpace.norm_eq]
  rfl

private lemma witness_l2_nonneg (f : Site L → ℂ) : 0 ≤ resolvent_l2 f := Real.sqrt_nonneg _

private lemma witness_l2_sq (f : Site L → ℂ) : resolvent_l2 f ^ 2 = ∑ x, ‖f x‖ ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

private lemma witness_l2_add (f g : Site L → ℂ) :
    resolvent_l2 (f + g) ≤ resolvent_l2 f + resolvent_l2 g := by
  simp only [witness_l2_eq]
  exact norm_add_le (WithLp.toLp 2 f : EuclideanSpace ℂ (Site L)) (WithLp.toLp 2 g)

private lemma witness_l2_smul (c : ℂ) (f : Site L → ℂ) :
    resolvent_l2 (c • f) = ‖c‖ * resolvent_l2 f := by
  simp only [witness_l2_eq]
  have : (WithLp.toLp 2 (c • f) : EuclideanSpace ℂ (Site L)) =
      c • (WithLp.toLp 2 f : EuclideanSpace ℂ (Site L)) := rfl
  rw [this, norm_smul]

private lemma witness_l2_neg (f : Site L → ℂ) : resolvent_l2 (-f) = resolvent_l2 f := by
  simp [resolvent_l2]

private lemma witness_l2_sub (f g : Site L → ℂ) :
    resolvent_l2 (f - g) ≤ resolvent_l2 f + resolvent_l2 g := by
  rw [sub_eq_add_neg]
  refine (witness_l2_add f (-g)).trans ?_
  rw [witness_l2_neg]

private lemma witness_l2_eq_zero {f : Site L → ℂ} (h : resolvent_l2 f = 0) : f = 0 := by
  have h1 : ∑ x, ‖f x‖ ^ 2 = 0 := by rw [← witness_l2_sq, h]; norm_num
  funext x
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).1 h1 x (Finset.mem_univ x)
  simpa using this

private lemma witness_blk_sq (S : Finset (Site L)) (f : Site L → ℂ) :
    witness_blk S f ^ 2 = ∑ z ∈ S, ‖f z‖ ^ 2 := by
  rw [witness_blk, witness_l2_sq]
  have : ∀ x, ‖witness_mask S f x‖ ^ 2 = if x ∈ S then ‖f x‖ ^ 2 else 0 := by
    intro x
    unfold witness_mask
    split_ifs <;> simp
  simp_rw [this]
  rw [Finset.sum_ite_mem, Finset.univ_inter]

private lemma witness_blk_nonneg (S : Finset (Site L)) (f : Site L → ℂ) : 0 ≤ witness_blk S f :=
  witness_l2_nonneg _

private lemma witness_blk_univ (f : Site L → ℂ) : witness_blk Finset.univ f = resolvent_l2 f := by
  have : witness_mask Finset.univ f = f := by
    funext z
    simp [witness_mask]
  rw [witness_blk, this]

private lemma witness_blk_add (S : Finset (Site L)) (f g : Site L → ℂ) :
    witness_blk S (f + g) ≤ witness_blk S f + witness_blk S g := by
  have : witness_mask S (f + g) = witness_mask S f + witness_mask S g := by
    funext z
    simp only [witness_mask, Pi.add_apply]
    split_ifs <;> simp
  rw [witness_blk, this]
  exact witness_l2_add _ _

private lemma witness_blk_neg (S : Finset (Site L)) (f : Site L → ℂ) :
    witness_blk S (-f) = witness_blk S f := by
  have : witness_mask S (-f) = -witness_mask S f := by
    funext z
    simp only [witness_mask, Pi.neg_apply]
    split_ifs <;> simp
  rw [witness_blk, this, witness_l2_neg]
  rfl

private lemma witness_blk_sub (S : Finset (Site L)) (f g : Site L → ℂ) :
    witness_blk S (f - g) ≤ witness_blk S f + witness_blk S g := by
  rw [sub_eq_add_neg]
  refine (witness_blk_add S f (-g)).trans ?_
  rw [witness_blk_neg]

private lemma witness_blk_smul (S : Finset (Site L)) (c : ℂ) (f : Site L → ℂ) :
    witness_blk S (c • f) = ‖c‖ * witness_blk S f := by
  have : witness_mask S (c • f) = c • witness_mask S f := by
    funext z
    simp only [witness_mask, Pi.smul_apply]
    split_ifs <;> simp
  rw [witness_blk, this, witness_l2_smul]
  rfl

private lemma witness_blk_mono {S S' : Finset (Site L)} (h : S ⊆ S') (f : Site L → ℂ) :
    witness_blk S f ≤ witness_blk S' f := by
  refine le_of_sq_le_sq ?_ (witness_blk_nonneg _ _)
  rw [witness_blk_sq, witness_blk_sq]
  exact Finset.sum_le_sum_of_subset_of_nonneg h fun _ _ _ => sq_nonneg _

private lemma witness_blk_le_l2 (S : Finset (Site L)) (f : Site L → ℂ) :
    witness_blk S f ≤ resolvent_l2 f := by
  rw [← witness_blk_univ]
  exact witness_blk_mono (Finset.subset_univ _) f

/-- A vector supported in `S` has the same block norm and Euclidean norm. -/
private lemma witness_blk_eq_l2 {S : Finset (Site L)} {f : Site L → ℂ} (hf : ∀ z ∉ S, f z = 0) :
    witness_blk S f = resolvent_l2 f := by
  have : witness_mask S f = f := by
    funext z
    by_cases hz : z ∈ S
    · simp [witness_mask, hz]
    · simp [witness_mask, hz, hf z hz]
  rw [witness_blk, this]

/-- Cauchy–Schwarz on a block: `|∑_{z ∈ S} h_z w_z| ≤ ‖h‖_S ‖w‖_S`. -/
private lemma witness_blk_cs (S : Finset (Site L)) (h w : Site L → ℂ) :
    ‖∑ z ∈ S, h z * w z‖ ≤ witness_blk S h * witness_blk S w := by
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_mul]
  have := Real.sum_mul_le_sqrt_mul_sqrt S (fun z => ‖h z‖) (fun z => ‖w z‖)
  rw [← witness_blk_sq, ← witness_blk_sq, Real.sqrt_sq (witness_blk_nonneg _ _),
    Real.sqrt_sq (witness_blk_nonneg _ _)] at this
  exact this

/-- `‖Δ f‖ ≤ t ‖f‖` from the operator bound. -/
private lemma witness_opnorm {Δ : Matrix (Site L) (Site L) ℂ} {t : ℝ} (ht : 0 ≤ t)
    (h : OpNormLe Δ t) (f : Site L → ℂ) : resolvent_l2 (Δ *ᵥ f) ≤ t * resolvent_l2 f := by
  refine le_of_sq_le_sq ?_ (mul_nonneg ht (witness_l2_nonneg _))
  rw [witness_l2_sq, mul_pow, witness_l2_sq]
  exact h f

/-- A matrix with entries `≤ c` on `S × S'` maps vectors supported in `S'` to vectors of block
norm squared `≤ |S| |S'| c² ‖f‖²` on `S`. -/
private lemma witness_blk_mulVec_sq {K : Matrix (Site L) (Site L) ℂ} {S S' : Finset (Site L)}
    {c : ℝ} (hK : ∀ z ∈ S, ∀ y ∈ S', ‖K z y‖ ≤ c) {f : Site L → ℂ}
    (hf : ∀ y ∉ S', f y = 0) :
    witness_blk S (K *ᵥ f) ^ 2 ≤ S.card * (S'.card * c ^ 2) * witness_blk S' f ^ 2 := by
  rw [witness_blk_sq]
  have h1 : ∀ z ∈ S, ‖(K *ᵥ f) z‖ ^ 2 ≤ S'.card * c ^ 2 * witness_blk S' f ^ 2 := by
    intro z hz
    have hsum : (K *ᵥ f) z = ∑ y ∈ S', K z y * f y := by
      simp only [mulVec, dotProduct]
      refine (Finset.sum_subset (Finset.subset_univ S') fun y _ hy => ?_).symm
      rw [hf y hy, mul_zero]
    rw [hsum]
    have h2 : ‖∑ y ∈ S', K z y * f y‖ ≤ c * ∑ y ∈ S', ‖f y‖ := by
      refine (norm_sum_le _ _).trans ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun y hy => ?_
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hK z hz y hy) (norm_nonneg _)
    have h3 : (∑ y ∈ S', ‖f y‖) ^ 2 ≤ S'.card * witness_blk S' f ^ 2 := by
      rw [witness_blk_sq]
      have := Finset.sum_mul_sq_le_sq_mul_sq S' (fun _ => (1 : ℝ)) (fun y => ‖f y‖)
      simpa using this
    calc ‖∑ y ∈ S', K z y * f y‖ ^ 2 ≤ (c * ∑ y ∈ S', ‖f y‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h2 2
      _ = c ^ 2 * (∑ y ∈ S', ‖f y‖) ^ 2 := by ring
      _ ≤ c ^ 2 * (S'.card * witness_blk S' f ^ 2) :=
          mul_le_mul_of_nonneg_left h3 (sq_nonneg c)
      _ = _ := by ring
  calc ∑ z ∈ S, ‖(K *ᵥ f) z‖ ^ 2 ≤ ∑ z ∈ S, S'.card * c ^ 2 * witness_blk S' f ^ 2 :=
        Finset.sum_le_sum h1
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]; ring

/-- A vector `Δ f` with `Δ` supported on `F × F` and `‖Δ‖ ≤ t` has norm at most `t ‖f‖_F`. -/
private lemma witness_delta_apply {Δ : Matrix (Site L) (Site L) ℂ} {F : Finset (Site L)}
    {t : ℝ} (ht : 0 ≤ t) (hΔF : ∀ x z, x ∉ F ∨ z ∉ F → Δ x z = 0) (hΔn : OpNormLe Δ t)
    (f : Site L → ℂ) : resolvent_l2 (Δ *ᵥ f) ≤ t * witness_blk F f := by
  have : Δ *ᵥ f = Δ *ᵥ witness_mask F f := by
    funext z
    simp only [mulVec, dotProduct]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hy : y ∈ F
    · simp [witness_mask, hy]
    · simp [witness_mask, hy, hΔF z y (Or.inr hy)]
  rw [this]
  exact witness_opnorm ht hΔn _

/-- `Δ f` vanishes off `F`. -/
private lemma witness_delta_support {Δ : Matrix (Site L) (Site L) ℂ} {F : Finset (Site L)}
    (hΔF : ∀ x z, x ∉ F ∨ z ∉ F → Δ x z = 0) (f : Site L → ℂ) :
    ∀ z ∉ F, (Δ *ᵥ f) z = 0 := by
  intro z hz
  simp [mulVec, dotProduct, hΔF z _ (Or.inl hz)]

/-! ### The pencil with the change `Δ` -/

/-- For Hermitian `H'` the imaginary part of `⟨f, (H' − β[ν]) f⟩` is `−β ∑ Im ν_x |f_x|²`. -/
private lemma witness_im_pencil {H' : Matrix (Site L) (Site L) ℂ} (hH : H'.IsHermitian) (β : ℝ)
    (ν f : Site L → ℂ) :
    (∑ x, star (f x) * (fieldPencil H' 0 β ν *ᵥ f) x).im =
      -(β * ∑ x, (ν x).im * ‖f x‖ ^ 2) := by
  have hgx : ∀ x, (fieldPencil H' 0 β ν *ᵥ f) x = (H' *ᵥ f) x - (β : ℂ) * (ν x * f x) := by
    intro x
    simp [fieldPencil, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.mulVec_diagonal]
  have h0 : (∑ x, star (f x) * (H' *ᵥ f) x).im = 0 := by
    have := hH.im_star_dotProduct_mulVec_self f
    simpa [dotProduct] using this
  have h1 : ∀ x, star (f x) * (fieldPencil H' 0 β ν *ᵥ f) x =
      star (f x) * (H' *ᵥ f) x - ((β * ‖f x‖ ^ 2 : ℝ) : ℂ) * ν x := by
    intro x
    have h2 : star (f x) * f x = ((‖f x‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.conj_mul']
      push_cast
      rfl
    rw [hgx x]
    push_cast at h2 ⊢
    linear_combination (-(β : ℂ) * ν x) * h2
  simp_rw [h1]
  rw [Finset.sum_sub_distrib, Complex.sub_im, h0, zero_sub, Complex.im_sum, Finset.mul_sum]
  simp only [Complex.im_ofReal_mul, neg_inj]
  exact Finset.sum_congr rfl fun x _ => by ring

/-- Coercivity of the pencil of a Hermitian matrix: `‖(H' − β[ν]) f‖ ≥ β y₀ ‖f‖` when
`Im ν ≥ y₀`. -/
private lemma witness_coercive {H' : Matrix (Site L) (Site L) ℂ} (hH : H'.IsHermitian) {β y₀ : ℝ}
    (hβ : 0 < β) {ν : Site L → ℂ} (hν : ∀ x, y₀ ≤ (ν x).im) (f : Site L → ℂ) :
    β * y₀ * resolvent_l2 f ≤ resolvent_l2 (fieldPencil H' 0 β ν *ᵥ f) := by
  set g := fieldPencil H' 0 β ν *ᵥ f with hg
  have hs := witness_im_pencil hH β ν f
  rw [← hg] at hs
  have hlow : β * y₀ * resolvent_l2 f ^ 2 ≤ ‖∑ x, star (f x) * g x‖ := by
    have h1 : -(∑ x, star (f x) * g x).im ≤ ‖∑ x, star (f x) * g x‖ :=
      (neg_le_abs _).trans (Complex.abs_im_le_norm _)
    rw [hs, neg_neg, Finset.mul_sum] at h1
    refine le_trans ?_ h1
    rw [witness_l2_sq, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    have h := mul_nonneg hβ.le (mul_nonneg (sub_nonneg.2 (hν x)) (sq_nonneg ‖f x‖))
    linarith
  have hup : ‖∑ x, star (f x) * g x‖ ≤ resolvent_l2 f * resolvent_l2 g := by
    refine (norm_sum_le _ _).trans ?_
    simp only [norm_mul, norm_star]
    exact Real.sum_mul_le_sqrt_mul_sqrt _ _ _
  by_cases hN : resolvent_l2 f = 0
  · rw [hN, mul_zero]
    exact witness_l2_nonneg _
  · have hpos : 0 < resolvent_l2 f := lt_of_le_of_ne (witness_l2_nonneg f) (Ne.symm hN)
    refine le_of_mul_le_mul_left ?_ hpos
    calc resolvent_l2 f * (β * y₀ * resolvent_l2 f) = β * y₀ * resolvent_l2 f ^ 2 := by ring
      _ ≤ _ := hlow.trans hup

/-- `Im ⟨ξ, v⟩ = β ∑ Im ν_x |v_x|²` when `(H' − β[ν]) v = ξ`, for Hermitian `H'`. -/
private lemma witness_im_eq {H' : Matrix (Site L) (Site L) ℂ} (hH : H'.IsHermitian) (β : ℝ)
    (ν : Site L → ℂ) {ξ v : Site L → ℂ} (h : fieldPencil H' 0 β ν *ᵥ v = ξ) :
    (star ξ ⬝ᵥ v).im = β * ∑ x, (ν x).im * ‖v x‖ ^ 2 := by
  have h1 := witness_im_pencil hH β ν v
  rw [h] at h1
  have h2 : star ξ ⬝ᵥ v = star (∑ x, star (v x) * ξ x) := by
    simp only [dotProduct, star_sum, star_mul', star_star]
    exact Finset.sum_congr rfl fun x _ => mul_comm _ _
  rw [h2, show ∀ w : ℂ, (star w).im = -w.im from fun w => Complex.conj_im w, h1, neg_neg]

omit [NeZero L] in
/-- The pencil is additive in the matrix. -/
private lemma witness_pencil_add (H Δ : Matrix (Site L) (Site L) ℂ) (β : ℝ) (ν : Site L → ℂ) :
    fieldPencil (H + Δ) 0 β ν = fieldPencil H 0 β ν + Δ := by
  unfold fieldPencil
  abel

/-- With `P = H − β[ν]` invertible with inverse `G` and `P + Δ` invertible with inverse `Gb`:
`Gb f = G (f − Δ Gb f)` and `Gb f = G f − Gb Δ G f`. -/
private lemma witness_identities {P G Gb Δ : Matrix (Site L) (Site L) ℂ} (hGP : G * P = 1)
    (hQ : (P + Δ) * Gb = 1) (hQ' : Gb * (P + Δ) = 1) (hPG : P * G = 1) (f : Site L → ℂ) :
    Gb *ᵥ f = G *ᵥ (f - Δ *ᵥ (Gb *ᵥ f)) ∧ Gb *ᵥ f = G *ᵥ f - Gb *ᵥ (Δ *ᵥ (G *ᵥ f)) := by
  have e1 : Gb = G - G * Δ * Gb := by
    have h1 : G * ((P + Δ) * Gb) = G := by rw [hQ, mul_one]
    have h2 : G * ((P + Δ) * Gb) = (G * P) * Gb + G * Δ * Gb := by noncomm_ring
    rw [h2, hGP, one_mul] at h1
    exact eq_sub_of_add_eq h1
  have e2 : Gb = G - Gb * Δ * G := by
    have h1 : (Gb * (P + Δ)) * G = G := by rw [hQ', one_mul]
    have h2 : (Gb * (P + Δ)) * G = Gb * (P * G) + Gb * Δ * G := by noncomm_ring
    rw [h2, hPG, mul_one] at h1
    exact eq_sub_of_add_eq h1
  constructor
  · conv_lhs => rw [e1]
    rw [Matrix.sub_mulVec, Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  · conv_lhs => rw [e2]
    rw [Matrix.sub_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]

/-- The facts about `G = (H − β[ν])⁻¹` and `Gb = (G⁻¹ + Δ)⁻¹` used below: both inverses are
two-sided, and `‖Gb f‖ ≤ (Z/β) ‖f‖`. -/
private lemma witness_gB_facts {H Δ : Matrix (Site L) (Site L) ℂ} (d : RespData L) {Z : ℝ}
    (hH : RealSym H) (hroot : IsPositiveRoot H 0 d.β d.ν) (hG : d.G = green H d.β d.ν)
    (hβ : 0 < d.β) (hZ : 0 < Z) (hy : ∀ x, Z⁻¹ ≤ (d.ν x).im) (hΔ : RealSym Δ) :
    fieldPencil H 0 d.β d.ν * d.G = 1 ∧ d.G * fieldPencil H 0 d.β d.ν = 1 ∧
      (fieldPencil H 0 d.β d.ν + Δ) * gB d Δ = 1 ∧
      gB d Δ * (fieldPencil H 0 d.β d.ν + Δ) = 1 ∧
      ∀ f, resolvent_l2 (gB d Δ *ᵥ f) ≤ Z / d.β * resolvent_l2 f := by
  have hdet := hroot.1
  have hGdef : d.G = (fieldPencil H 0 d.β d.ν)⁻¹ := by rw [hG]; rfl
  have hGinv : d.G⁻¹ = fieldPencil H 0 d.β d.ν := by
    rw [hGdef, Matrix.nonsing_inv_nonsing_inv _ hdet]
  have hherm : (H + Δ).IsHermitian := hH.1.add hΔ.1
  have hcoer := fun f => witness_coercive (y₀ := Z⁻¹) hherm hβ (ν := d.ν) hy f
  simp only [witness_pencil_add] at hcoer
  have hdet' : IsUnit (fieldPencil H 0 d.β d.ν + Δ).det := by
    rw [isUnit_iff_ne_zero]
    intro h0
    obtain ⟨f, hf, hAf⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    have h1 := hcoer f
    rw [hAf] at h1
    have hz : resolvent_l2 (0 : Site L → ℂ) = 0 := by simp [resolvent_l2]
    rw [hz] at h1
    have hpos : 0 < d.β * Z⁻¹ := mul_pos hβ (inv_pos.2 hZ)
    exact hf (witness_l2_eq_zero (le_antisymm (by nlinarith [witness_l2_nonneg f])
      (witness_l2_nonneg f)))
  have hgB : gB d Δ = (fieldPencil H 0 d.β d.ν + Δ)⁻¹ := by rw [gB, hGinv]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hGdef]; exact Matrix.mul_nonsing_inv _ hdet
  · rw [hGdef]; exact Matrix.nonsing_inv_mul _ hdet
  · rw [hgB]; exact Matrix.mul_nonsing_inv _ hdet'
  · rw [hgB]; exact Matrix.nonsing_inv_mul _ hdet'
  · intro f
    have h1 := hcoer (gB d Δ *ᵥ f)
    have h2 : (fieldPencil H 0 d.β d.ν + Δ) *ᵥ (gB d Δ *ᵥ f) = f := by
      rw [Matrix.mulVec_mulVec, hgB, Matrix.mul_nonsing_inv _ hdet', Matrix.one_mulVec]
    rw [h2] at h1
    have hbz : 0 < d.β * Z⁻¹ := mul_pos hβ (inv_pos.2 hZ)
    rw [div_mul_eq_mul_div, le_div_iff₀ hβ]
    have : Z * (d.β * Z⁻¹ * resolvent_l2 (gB d Δ *ᵥ f)) ≤ Z * resolvent_l2 f :=
      mul_le_mul_of_nonneg_left h1 hZ.le
    have e : Z * (d.β * Z⁻¹ * resolvent_l2 (gB d Δ *ᵥ f)) = d.β * resolvent_l2 (gB d Δ *ᵥ f) := by
      field_simp
    linarith

/-- The vector `(√(β Im ν_z) f_z)_z`: its squared norm is `β ∑ Im ν_z |f_z|²`. -/
def witness_root (β : ℝ) (ν f : Site L → ℂ) : Site L → ℂ :=
  fun z => ((Real.sqrt (β * (ν z).im) : ℝ) : ℂ) * f z

private lemma witness_root_sq {β : ℝ} {ν : Site L → ℂ} (hβ : 0 ≤ β) (hν : ∀ z, 0 ≤ (ν z).im)
    (f : Site L → ℂ) : resolvent_l2 (witness_root β ν f) ^ 2 = β * ∑ z, (ν z).im * ‖f z‖ ^ 2 := by
  rw [witness_l2_sq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  simp only [witness_root, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  rw [mul_pow, sq_abs, Real.sq_sqrt (mul_nonneg hβ (hν z))]
  ring

omit [NeZero L] in
private lemma witness_root_sub (β : ℝ) (ν f g : Site L → ℂ) :
    witness_root β ν (f - g) = witness_root β ν f - witness_root β ν g := by
  funext z
  simp [witness_root, mul_sub]

/-! ### Sites far from the support of the change -/

private lemma witness_mulVec_single (K : Matrix (Site L) (Site L) ℂ) (x z : Site L) :
    (K *ᵥ Pi.single x 1) z = K z x := by
  rw [Matrix.mulVec_single_one]
  rfl

/-- The entry `(G w)_x` of a vector `w` supported in `F`, when the row `G_x·` is small on `F`. -/
private lemma witness_row_apply {G : Matrix (Site L) (Site L) ℂ} {F : Finset (Site L)}
    {x : Site L} {ε ρ : ℝ} (hFc : (F.card : ℝ) ≤ ρ ^ 2) (hρ : 0 ≤ ρ) (hε : 0 ≤ ε)
    (hrow : ∀ z ∈ F, ‖G x z‖ ≤ ε) {w : Site L → ℂ} (hw : ∀ z ∉ F, w z = 0) :
    ‖(G *ᵥ w) x‖ ≤ ρ * ε * resolvent_l2 w := by
  have hsum : (G *ᵥ w) x = ∑ y ∈ F, G x y * w y := by
    simp only [mulVec, dotProduct]
    refine (Finset.sum_subset (Finset.subset_univ F) fun y _ hy => ?_).symm
    rw [hw y hy, mul_zero]
  have hcs := witness_blk_cs F (fun y => G x y) w
  rw [← hsum, witness_blk_eq_l2 hw] at hcs
  have h1 : witness_blk F (fun y => G x y) ≤ ρ * ε := by
    refine le_of_sq_le_sq ?_ (mul_nonneg hρ hε)
    rw [witness_blk_sq, mul_pow]
    calc ∑ y ∈ F, ‖G x y‖ ^ 2 ≤ ∑ y ∈ F, ε ^ 2 :=
          Finset.sum_le_sum fun y hy => pow_le_pow_left₀ (norm_nonneg _) (hrow y hy) 2
      _ = F.card * ε ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ρ ^ 2 * ε ^ 2 := mul_le_mul_of_nonneg_right hFc (sq_nonneg ε)
  exact hcs.trans (mul_le_mul_of_nonneg_right h1 (witness_l2_nonneg _))

/-- The far-site estimates for `Gb`: when the row and the column of `G` at `x` are at most `ε`
on `F`, the column `Gb e_x` is small on `F`, the entry `(Gb y)_x` of a vector `y` supported in
`F` is small, and `Gb_xx` is close to `G_xx`. -/
private lemma witness_far {G Gb Δ : Matrix (Site L) (Site L) ℂ} {F : Finset (Site L)}
    {x : Site L} {Z ρ r ε : ℝ} (hρ : 1 ≤ ρ) (hr : 0 ≤ r) (hε : 0 ≤ ε) (hZ : 4 ≤ Z)
    (hρZ : ρ ^ 6 ≤ Z) (hεZ : ε ^ 2 * Z ^ 2 * (1 + r) ^ 2 ≤ 1 / 2)
    (hFc : (F.card : ℝ) ≤ ρ ^ 2) (hcol : ∀ z ∈ F, ‖G z x‖ ≤ ε) (hrow : ∀ z ∈ F, ‖G x z‖ ≤ ε)
    (hGb : ∀ f, resolvent_l2 (Gb *ᵥ f) ≤ r * resolvent_l2 f)
    (hI1 : ∀ f, Gb *ᵥ f = G *ᵥ (f - Δ *ᵥ (Gb *ᵥ f)))
    (hI2 : ∀ f, Gb *ᵥ f = G *ᵥ f - Gb *ᵥ (Δ *ᵥ (G *ᵥ f)))
    (hΔF : ∀ x z, x ∉ F ∨ z ∉ F → Δ x z = 0) (hΔn : OpNormLe Δ (ρ ^ 2)) :
    ρ ^ 3 * ε * (1 + r) ≤ 1 / 2 ∧ witness_blk F (Gb *ᵥ Pi.single x 1) ≤ ρ ^ 3 * ε * (1 + r) ∧
      (∀ y : Site L → ℂ, (∀ z ∉ F, y z = 0) →
        ‖(Gb *ᵥ y) x‖ ≤ ρ ^ 3 * ε * (1 + r) * resolvent_l2 y) ∧
      ‖Gb x x - G x x‖ ≤ 1 / (2 * Z) := by
  have hρ0 : 0 ≤ ρ := by linarith
  have hρ2 : 1 ≤ ρ ^ 2 := one_le_pow₀ hρ
  have hZ0 : 0 < Z := by linarith
  have hρ2' : 0 ≤ ρ ^ 2 := sq_nonneg ρ
  set η := ρ ^ 3 * ε * (1 + r) with hη
  have hη0 : 0 ≤ η := by positivity
  have hη2 : η ^ 2 * Z ≤ 1 / 2 := by
    calc η ^ 2 * Z = ρ ^ 6 * (ε ^ 2 * (1 + r) ^ 2 * Z) := by rw [hη]; ring
      _ ≤ Z * (ε ^ 2 * (1 + r) ^ 2 * Z) := mul_le_mul_of_nonneg_right hρZ (by positivity)
      _ = ε ^ 2 * Z ^ 2 * (1 + r) ^ 2 := by ring
      _ ≤ 1 / 2 := hεZ
  have hη12 : η ≤ 1 / 2 := by
    by_contra h
    have h := not_le.1 h
    nlinarith [mul_le_mul_of_nonneg_left hZ (sq_nonneg η)]
  have hηε : ρ * ε * (1 + ρ ^ 2 * r) ≤ η := by
    rw [hη]
    nlinarith [mul_nonneg (mul_nonneg hρ0 hε) (sub_nonneg.2 hρ2)]
  have hρε : ρ ^ 3 * ε ≤ η := by
    rw [hη]
    nlinarith [mul_nonneg (pow_nonneg hρ0 3) hε]
  -- the column of `G` at `x`
  set e : Site L → ℂ := Pi.single x 1 with he
  have hcolb : witness_blk F (G *ᵥ e) ≤ ρ * ε := by
    refine le_of_sq_le_sq ?_ (mul_nonneg hρ0 hε)
    rw [witness_blk_sq, mul_pow]
    calc ∑ y ∈ F, ‖(G *ᵥ e) y‖ ^ 2 ≤ ∑ y ∈ F, ε ^ 2 := by
          refine Finset.sum_le_sum fun y hy => ?_
          rw [he, witness_mulVec_single]
          exact pow_le_pow_left₀ (norm_nonneg _) (hcol y hy) 2
      _ = F.card * ε ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ρ ^ 2 * ε ^ 2 := mul_le_mul_of_nonneg_right hFc (sq_nonneg ε)
  have hdel : ∀ f, resolvent_l2 (Δ *ᵥ f) ≤ ρ ^ 2 * witness_blk F f :=
    fun f => witness_delta_apply hρ2' hΔF hΔn f
  -- `Gb e` on `F`
  have hcolGb : witness_blk F (Gb *ᵥ e) ≤ η := by
    rw [hI2 e]
    refine (witness_blk_sub F _ _).trans ?_
    have h1 : witness_blk F (Gb *ᵥ (Δ *ᵥ (G *ᵥ e))) ≤ r * (ρ ^ 2 * (ρ * ε)) :=
      calc witness_blk F (Gb *ᵥ (Δ *ᵥ (G *ᵥ e))) ≤ resolvent_l2 (Gb *ᵥ (Δ *ᵥ (G *ᵥ e))) :=
            witness_blk_le_l2 _ _
        _ ≤ r * resolvent_l2 (Δ *ᵥ (G *ᵥ e)) := hGb _
        _ ≤ r * (ρ ^ 2 * witness_blk F (G *ᵥ e)) :=
            mul_le_mul_of_nonneg_left (hdel _) hr
        _ ≤ r * (ρ ^ 2 * (ρ * ε)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcolb hρ2') hr
    nlinarith
  refine ⟨hη12, hcolGb, ?_, ?_⟩
  · intro y hy
    rw [hI1 y]
    set w := y - Δ *ᵥ (Gb *ᵥ y) with hw
    have hwF : ∀ z ∉ F, w z = 0 := by
      intro z hz
      rw [hw, Pi.sub_apply, hy z hz, witness_delta_support hΔF _ z hz, sub_zero]
    have h1 := witness_row_apply hFc hρ0 hε hrow hwF
    have h2 : resolvent_l2 w ≤ (1 + ρ ^ 2 * r) * resolvent_l2 y := by
      refine (witness_l2_sub _ _).trans ?_
      have : resolvent_l2 (Δ *ᵥ (Gb *ᵥ y)) ≤ ρ ^ 2 * r * resolvent_l2 y :=
        calc resolvent_l2 (Δ *ᵥ (Gb *ᵥ y)) ≤ ρ ^ 2 * witness_blk F (Gb *ᵥ y) := hdel _
          _ ≤ ρ ^ 2 * resolvent_l2 (Gb *ᵥ y) :=
              mul_le_mul_of_nonneg_left (witness_blk_le_l2 _ _) hρ2'
          _ ≤ ρ ^ 2 * (r * resolvent_l2 y) := mul_le_mul_of_nonneg_left (hGb _) hρ2'
          _ = _ := by ring
      linarith
    calc ‖(G *ᵥ w) x‖ ≤ ρ * ε * resolvent_l2 w := h1
      _ ≤ ρ * ε * ((1 + ρ ^ 2 * r) * resolvent_l2 y) :=
          mul_le_mul_of_nonneg_left h2 (mul_nonneg hρ0 hε)
      _ = (ρ * ε * (1 + ρ ^ 2 * r)) * resolvent_l2 y := by ring
      _ ≤ η * resolvent_l2 y := mul_le_mul_of_nonneg_right hηε (witness_l2_nonneg _)
  · have h1 := hI1 e
    set w := e - Δ *ᵥ (Gb *ᵥ e) with hw
    set w' := Δ *ᵥ (Gb *ᵥ e) with hw'
    have hw'F : ∀ z ∉ F, w' z = 0 := witness_delta_support hΔF _
    have hdecomp : (Gb *ᵥ e) x - (G *ᵥ e) x = -((G *ᵥ w') x) := by
      rw [h1, hw, Matrix.mulVec_sub]
      simp
    have h2 := witness_row_apply hFc hρ0 hε hrow hw'F
    have h3 : resolvent_l2 w' ≤ ρ ^ 2 * η :=
      calc resolvent_l2 w' ≤ ρ ^ 2 * witness_blk F (Gb *ᵥ e) := hdel _
        _ ≤ ρ ^ 2 * η := mul_le_mul_of_nonneg_left hcolGb hρ2'
    have h4 : ‖Gb x x - G x x‖ ≤ η ^ 2 := by
      have e1 : Gb x x - G x x = (Gb *ᵥ e) x - (G *ᵥ e) x := by
        rw [he, witness_mulVec_single, witness_mulVec_single]
      rw [e1, hdecomp, norm_neg]
      calc ‖(G *ᵥ w') x‖ ≤ ρ * ε * resolvent_l2 w' := h2
        _ ≤ ρ * ε * (ρ ^ 2 * η) := mul_le_mul_of_nonneg_left h3 (mul_nonneg hρ0 hε)
        _ = (ρ ^ 3 * ε) * η := by ring
        _ ≤ η * η := mul_le_mul_of_nonneg_right hρε hη0
        _ = η ^ 2 := by ring
    refine h4.trans ?_
    rw [le_div_iff₀ (by positivity)]
    nlinarith

/-! ### The size arithmetic of the witness rows -/

/-- Monomials in `ρ ≥ 1` with `ρ^{10} ≥ 2`: `c ρ^m ≤ ρ^n` when `c ≤ 2^k` and `m + 10 k ≤ n`. -/
private lemma witness_big {ρ : ℝ} (hρ : 1 ≤ ρ) (h2 : 2 ≤ ρ ^ 10) (k m n : ℕ) (c : ℝ)
    (hc : c ≤ 2 ^ k) (h : m + 10 * k ≤ n) : c * ρ ^ m ≤ ρ ^ n := by
  have hρ0 : 0 ≤ ρ := by linarith
  have h1 : (2 : ℝ) ^ k ≤ (ρ ^ 10) ^ k := pow_le_pow_left₀ (by norm_num) h2 k
  have h3 : ρ ^ (m + 10 * k) = ρ ^ m * (ρ ^ 10) ^ k := by rw [pow_add, pow_mul]
  calc c * ρ ^ m ≤ 2 ^ k * ρ ^ m := mul_le_mul_of_nonneg_right hc (by positivity)
    _ ≤ (ρ ^ 10) ^ k * ρ ^ m := mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = ρ ^ (m + 10 * k) := by rw [h3]; ring
    _ ≤ ρ ^ n := pow_le_pow_right₀ hρ h

/-- `ρ^{20} = Z ≥ 4` gives `ρ^{10} ≥ 2`. -/
private lemma witness_rho_ten {ρ Z : ℝ} (hρ : 1 ≤ ρ) (hZ : Z = ρ ^ 20) (h4 : 4 ≤ Z) :
    2 ≤ ρ ^ 10 := by
  have h0 : 0 ≤ ρ ^ 10 := by positivity
  have : (ρ ^ 10) ^ 2 = Z := by rw [hZ, ← pow_mul]
  nlinarith

/-- The row `‖P_A u‖ ≤ Z^7` from `‖P_A v‖ ≤ 2ρ²Z(1 + ρ³a)` and `a^{-1} ≤ Z^3`. -/
private lemma witness_A_arith {ρ Z a Ba : ℝ} (hρ : 1 ≤ ρ) (hZ : Z = ρ ^ 20) (h4 : 4 ≤ Z)
    (ha : 0 < a) (hainv : a⁻¹ ≤ Z ^ 3) (hBa : Ba ≤ 2 * ρ ^ 2 * Z * (1 + ρ ^ 3 * a)) :
    a⁻¹ * Ba ≤ Z ^ 7 := by
  have hρ0 : 0 ≤ ρ := by linarith
  have hZ0 : 0 < Z := by linarith
  have h10 := witness_rho_ten hρ hZ h4
  have hZ3 : Z ^ 3 = ρ ^ 60 := by rw [hZ, ← pow_mul]
  have b5 : ρ ^ 3 ≤ Z ^ 3 := by
    rw [hZ3]; exact pow_le_pow_right₀ hρ (by norm_num)
  have b6 : 4 * ρ ^ 2 ≤ Z ^ 3 := by
    rw [hZ3]; exact witness_big hρ h10 2 2 60 4 (by norm_num) (by norm_num)
  have h1 : a⁻¹ * Ba ≤ a⁻¹ * (2 * ρ ^ 2 * Z * (1 + ρ ^ 3 * a)) :=
    mul_le_mul_of_nonneg_left hBa (inv_nonneg.2 ha.le)
  have h2 : a⁻¹ * (2 * ρ ^ 2 * Z * (1 + ρ ^ 3 * a)) = 2 * ρ ^ 2 * Z * (a⁻¹ + ρ ^ 3) := by
    field_simp
  have h3 : 2 * ρ ^ 2 * Z * (a⁻¹ + ρ ^ 3) ≤ 2 * ρ ^ 2 * Z * (2 * Z ^ 3) := by
    refine mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h4' : 2 * ρ ^ 2 * Z * (2 * Z ^ 3) = (4 * ρ ^ 2) * Z ^ 4 := by ring
  have h5 : (4 * ρ ^ 2) * Z ^ 4 ≤ Z ^ 3 * Z ^ 4 :=
    mul_le_mul_of_nonneg_right b6 (by positivity)
  calc a⁻¹ * Ba ≤ _ := h1
    _ = _ := h2
    _ ≤ _ := h3
    _ = _ := h4'
    _ ≤ Z ^ 3 * Z ^ 4 := h5
    _ = Z ^ 7 := by ring

/-- The size rows when the norm test fails: the witness has `a ≥ u^5 Z^{-4}`, `a^{-1} ≤ Z^3`,
`(√I + 1)/a ≤ Z^6 u^{-1}` and `‖P_A u‖ ≤ Z^7`. -/
private lemma witness_norm_arith {ρ Z u a N I Ba : ℝ} (hρ : 1 ≤ ρ) (hZ : Z = ρ ^ 20)
    (h4 : 4 ≤ Z) (hu : 1 ≤ u) (hθ : 4 * Z ^ 3 ≤ u ^ 5) (ha0 : 0 ≤ a) (hN : u ^ 5 / 4 ≤ N)
    (hNup : N ≤ 2 * ρ ^ 2 * Z * (1 + ρ ^ 3 * a)) (hI : I ≤ N) (hI0 : 0 ≤ I)
    (hBa : Ba ≤ 2 * ρ ^ 2 * Z * (1 + ρ ^ 3 * a)) :
    u ^ 5 ≤ Z ^ 4 * a ∧ 0 < a ∧ a⁻¹ ≤ Z ^ 3 ∧ (Real.sqrt I + 1) / a ≤ Z ^ 6 * u⁻¹ ∧
      a⁻¹ * Ba ≤ Z ^ 7 := by
  have hρ0 : 0 ≤ ρ := by linarith
  have hZ0 : 0 < Z := by linarith
  have h10 := witness_rho_ten hρ hZ h4
  have hZ2 : Z ^ 2 = ρ ^ 40 := by rw [hZ, ← pow_mul]
  have hZ3 : Z ^ 3 = ρ ^ 60 := by rw [hZ, ← pow_mul]
  have hu0 : 0 < u := by linarith
  have hu5 : 1 ≤ u ^ 5 := one_le_pow₀ hu
  -- `ρ`-monomials against `Z`
  have b1 : 4 * ρ ^ 2 ≤ Z ^ 2 := by rw [hZ2]; exact witness_big hρ h10 2 2 40 4 (by norm_num) (by
      norm_num)
  have b2 : 16 * ρ ^ 5 ≤ Z ^ 3 := by rw [hZ3]; exact witness_big hρ h10 4 5 60 16 (by norm_num) (by
      norm_num)
  have b3 : ρ ^ 2 ≤ Z := by
    rw [hZ]; exact pow_le_pow_right₀ hρ (by norm_num)
  have b4 : 4 * ρ ^ 5 ≤ Z ^ 2 := by rw [hZ2]; exact witness_big hρ h10 2 5 40 4 (by norm_num) (by
      norm_num)
  have b5 : ρ ^ 3 ≤ Z ^ 3 := by
    rw [hZ3]; exact pow_le_pow_right₀ hρ (by norm_num)
  have b6 : 4 * ρ ^ 2 ≤ Z ^ 3 := by rw [hZ3]; exact witness_big hρ h10 2 2 60 4 (by norm_num) (by
      norm_num)
  -- Step 1: the lower bound on `a`
  have hz3 : Z ^ 3 ≤ u ^ 5 / 4 := by linarith
  have h2ρ : 2 * ρ ^ 2 * Z ≤ Z ^ 3 / 2 := by nlinarith
  have hbig : u ^ 5 / 8 ≤ 2 * ρ ^ 5 * Z * a := by nlinarith
  have hA1 : u ^ 5 ≤ Z ^ 4 * a := by
    have : 16 * ρ ^ 5 * Z * a ≤ Z ^ 4 * a := by
      have : 16 * ρ ^ 5 * Z ≤ Z ^ 4 := by nlinarith
      exact mul_le_mul_of_nonneg_right this ha0
    nlinarith
  have ha : 0 < a := by
    by_contra h
    have : a = 0 := le_antisymm (not_lt.1 h) ha0
    rw [this] at hA1
    nlinarith
  have hZa : 4 ≤ Z * a := by
    have : 4 * Z ^ 3 ≤ Z ^ 4 * a := hθ.trans hA1
    have h3 : 0 < Z ^ 3 := by positivity
    nlinarith
  have hainv : a⁻¹ ≤ Z ^ 3 := by
    rw [inv_eq_one_div, div_le_iff₀ ha]
    nlinarith
  refine ⟨hA1, ha, hainv, ?_, ?_⟩
  · -- the ratio row
    have hI3 : I ≤ Z ^ 3 * a := by
      have h1 : I ≤ 2 * ρ ^ 2 * Z + 2 * ρ ^ 5 * Z * a := by nlinarith
      have h2 : 2 * ρ ^ 2 * Z ≤ ρ ^ 2 * Z ^ 2 * a / 2 := by
        nlinarith [mul_le_mul_of_nonneg_left hZa (by positivity : 0 ≤ ρ ^ 2 * Z)]
      have h3 : ρ ^ 2 * Z ^ 2 / 2 + 2 * ρ ^ 5 * Z ≤ Z ^ 3 := by
        have e1 : ρ ^ 2 * Z ^ 2 ≤ Z ^ 3 := by
          have := mul_le_mul_of_nonneg_right b3 (sq_nonneg Z)
          nlinarith
        have e2 : 2 * ρ ^ 5 * Z ≤ Z ^ 3 / 2 := by
          have := mul_le_mul_of_nonneg_right b4 hZ0.le
          nlinarith
        linarith
      nlinarith [mul_le_mul_of_nonneg_right h3 ha0]
    rw [div_le_iff₀ ha]
    have hW : 2 * u ≤ Z ^ 6 * a := by
      have h16 : 16 ≤ Z ^ 2 := by nlinarith
      have hu5' : u ≤ u ^ 5 := by
        calc u = u ^ 1 := (pow_one u).symm
          _ ≤ u ^ 5 := pow_le_pow_right₀ hu (by norm_num)
      calc 2 * u ≤ 16 * u ^ 5 := by nlinarith
        _ ≤ Z ^ 2 * u ^ 5 := mul_le_mul_of_nonneg_right h16 (by positivity)
        _ ≤ Z ^ 2 * (Z ^ 4 * a) := mul_le_mul_of_nonneg_left hA1 (sq_nonneg Z)
        _ = Z ^ 6 * a := by ring
    have hW2 : 4 * u ^ 2 * I ≤ (Z ^ 6 * a) ^ 2 := by
      have h9 : 4 * u ^ 2 ≤ Z ^ 9 * a := by
        have h5 : 4 ≤ Z ^ 5 := by
          have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 4) h4 5
          norm_num at this
          linarith
        have h52 : u ^ 2 ≤ u ^ 5 := pow_le_pow_right₀ hu (by norm_num)
        calc 4 * u ^ 2 ≤ 4 * u ^ 5 := by linarith
          _ ≤ Z ^ 5 * u ^ 5 := mul_le_mul_of_nonneg_right h5 (by positivity)
          _ ≤ Z ^ 5 * (Z ^ 4 * a) := mul_le_mul_of_nonneg_left hA1 (by positivity)
          _ = Z ^ 9 * a := by ring
      calc 4 * u ^ 2 * I ≤ 4 * u ^ 2 * (Z ^ 3 * a) :=
            mul_le_mul_of_nonneg_left hI3 (by positivity)
        _ = (4 * u ^ 2) * Z ^ 3 * a := by ring
        _ ≤ (Z ^ 9 * a) * Z ^ 3 * a := by
            refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h9 (by positivity)) ha0
        _ = (Z ^ 6 * a) ^ 2 := by ring
    have hsq : u * Real.sqrt I ≤ Z ^ 6 * a / 2 := by
      refine le_of_sq_le_sq ?_ (by positivity)
      rw [mul_pow, Real.sq_sqrt hI0]
      nlinarith [hW2]
    have hmul : (Real.sqrt I + 1) * u ≤ Z ^ 6 * a := by nlinarith
    calc Real.sqrt I + 1 = (Real.sqrt I + 1) * u * u⁻¹ := by
          rw [mul_assoc, mul_inv_cancel₀ hu0.ne', mul_one]
      _ ≤ Z ^ 6 * a * u⁻¹ := mul_le_mul_of_nonneg_right hmul (inv_nonneg.2 hu0.le)
      _ = Z ^ 6 * u⁻¹ * a := by ring
  · exact witness_A_arith hρ hZ h4 ha hainv hBa

/-- The size rows when the small test fails. -/
private lemma witness_small_arith {ρ Z u a I r1 r2 r3 Ba : ℝ} (hρ : 1 ≤ ρ) (hZ : Z = ρ ^ 20)
    (h4 : 4 ≤ Z) (hu : 1 ≤ u) (hθ : 2 * Z ≤ u ^ 2) (ha0 : 0 ≤ a) (hr1 : r1 ^ 2 = I)
    (hr1' : 0 ≤ r1) (hI : I * u ^ 2 < 1) (hr2 : 1 ≤ Z * r2 ^ 2) (hr2' : 0 ≤ r2)
    (hr3 : r3 ^ 2 ≤ (ρ ^ 14 * a) ^ 2) (hr : r2 ≤ r1 + r3)
    (hBa : Ba ≤ 2 * ρ ^ 2 * Z * (1 + ρ ^ 3 * a)) :
    0 < a ∧ a⁻¹ ≤ Z ^ 3 ∧ Real.sqrt I / a ≤ Z ^ 6 * u⁻¹ ∧ a⁻¹ * Ba ≤ Z ^ 7 := by
  have hρ0 : 0 ≤ ρ := by linarith
  have hZ0 : 0 < Z := by linarith
  have h10 := witness_rho_ten hρ hZ h4
  have hu0 : 0 < u := by linarith
  have hs : (ρ ^ 10) ^ 2 = Z := by rw [hZ, ← pow_mul]
  have hs0 : 0 ≤ ρ ^ 10 := by positivity
  -- `√Z r2 ≥ 1`
  have e2 : 1 ≤ ρ ^ 10 * r2 := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, hs]
    linarith
  -- `√Z r1 ≤ 0.71`
  have e1 : ρ ^ 10 * r1 ≤ 71 / 100 := by
    refine le_of_sq_le_sq ?_ (by norm_num)
    rw [mul_pow, hs, hr1]
    have hI0 : 0 ≤ I := by rw [← hr1]; positivity
    nlinarith [mul_le_mul_of_nonneg_left hθ hI0]
  have e3 : ρ ^ 10 * r3 ≤ ρ ^ 24 * a := by
    have : r3 ≤ ρ ^ 14 * a := le_of_sq_le_sq hr3 (by positivity)
    calc ρ ^ 10 * r3 ≤ ρ ^ 10 * (ρ ^ 14 * a) := mul_le_mul_of_nonneg_left this hs0
      _ = ρ ^ 24 * a := by ring
  have e4 : 29 / 100 ≤ ρ ^ 24 * a := by
    have : ρ ^ 10 * r2 ≤ ρ ^ 10 * r1 + ρ ^ 10 * r3 := by
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left hr hs0
    linarith
  have hZ3 : Z ^ 3 = ρ ^ 60 := by rw [hZ, ← pow_mul]
  have e5 : 1 ≤ Z ^ 3 * a := by
    have h36 : 8 ≤ ρ ^ 36 := by
      have := witness_big hρ h10 3 0 36 8 (by norm_num) (by norm_num)
      simpa using this
    have : Z ^ 3 * a = ρ ^ 36 * (ρ ^ 24 * a) := by rw [hZ3]; ring
    rw [this]
    nlinarith
  have ha : 0 < a := by
    by_contra h
    have : a = 0 := le_antisymm (not_lt.1 h) ha0
    rw [this] at e5
    norm_num at e5
  have hainv : a⁻¹ ≤ Z ^ 3 := by
    rw [inv_eq_one_div, div_le_iff₀ ha]
    linarith
  refine ⟨ha, hainv, ?_, witness_A_arith hρ hZ h4 ha hainv hBa⟩
  rw [div_le_iff₀ ha]
  have hsq : Real.sqrt I = r1 := by rw [← hr1, Real.sqrt_sq hr1']
  rw [hsq]
  have hr1u : r1 ≤ u⁻¹ := by
    have h1 : r1 * u ≤ 1 := by
      refine le_of_sq_le_sq ?_ (by norm_num)
      rw [mul_pow, hr1]
      linarith
    calc r1 = r1 * u * u⁻¹ := by rw [mul_assoc, mul_inv_cancel₀ hu0.ne', mul_one]
      _ ≤ 1 * u⁻¹ := mul_le_mul_of_nonneg_right h1 (inv_nonneg.2 hu0.le)
      _ = u⁻¹ := one_mul _
  have hZ1 : 1 ≤ Z ^ 3 := one_le_pow₀ (by linarith)
  calc r1 ≤ u⁻¹ := hr1u
    _ ≤ Z ^ 3 * u⁻¹ := le_mul_of_one_le_left (inv_nonneg.2 hu0.le) hZ1
    _ ≤ Z ^ 3 * u⁻¹ * (Z ^ 3 * a) := le_mul_of_one_le_right (by positivity) e5
    _ = Z ^ 6 * u⁻¹ * a := by ring

/-! ### The witness vector -/

private lemma witness_blk_star (S : Finset (Site L)) (f : Site L → ℂ) :
    witness_blk S (fun z => star (f z)) = witness_blk S f := by
  have h : witness_blk S (fun z => star (f z)) ^ 2 = witness_blk S f ^ 2 := by
    rw [witness_blk_sq, witness_blk_sq]
    simp only [norm_star]
  exact le_antisymm (le_of_sq_le_sq h.le (witness_blk_nonneg _ _))
    (le_of_sq_le_sq h.ge (witness_blk_nonneg _ _))

/-- `‖⟨u, g⟩‖ ≤ ‖u‖ ‖g‖_F` for `u` supported in `F`. -/
private lemma witness_dot_le {F : Finset (Site L)} {u : Site L → ℂ} (hu : ∀ z ∉ F, u z = 0)
    (g : Site L → ℂ) : ‖star u ⬝ᵥ g‖ ≤ resolvent_l2 u * witness_blk F g := by
  have hsum : star u ⬝ᵥ g = ∑ z ∈ F, star (u z) * g z := by
    simp only [dotProduct, Pi.star_apply]
    refine (Finset.sum_subset (Finset.subset_univ F) fun y _ hy => ?_).symm
    rw [hu y hy, star_zero, zero_mul]
  rw [hsum]
  have := witness_blk_cs F (fun z => star (u z)) g
  rw [witness_blk_star, witness_blk_eq_l2 hu] at this
  exact this

/-- `Im ⟨χ, v⟩ ≤ ‖v‖_{F'}` for a unit vector `χ` supported in `F'`. -/
private lemma witness_im_le {F' : Finset (Site L)} {χ v : Site L → ℂ} (hχ : ∀ z ∉ F', χ z = 0)
    (hχ1 : resolvent_l2 χ = 1) : (star χ ⬝ᵥ v).im ≤ witness_blk F' v := by
  have h := witness_dot_le hχ v
  rw [hχ1, one_mul] at h
  exact (Complex.im_le_norm _).trans h

private lemma witness_unit_sq {χ : Site L → ℂ} (h : resolvent_l2 χ = 1) : ∑ z, ‖χ z‖ ^ 2 = 1 := by
  rw [← witness_l2_sq, h, one_pow]

private lemma witness_unit_single (x : Site L) : resolvent_l2 (Pi.single x (1 : ℂ)) = 1 := by
  have : ∑ z, ‖(Pi.single x (1 : ℂ) : Site L → ℂ) z‖ ^ 2 = 1 := by
    have h1 : ∀ z, ‖(Pi.single x (1 : ℂ) : Site L → ℂ) z‖ ^ 2 = if z = x then (1 : ℝ) else 0 := by
      intro z
      by_cases hz : z = x <;> simp [hz]
    simp [h1]
  rw [resolvent_l2, this, Real.sqrt_one]

private lemma witness_im_single (K : Matrix (Site L) (Site L) ℂ) (x : Site L) :
    (star (Pi.single x (1 : ℂ) : Site L → ℂ) ⬝ᵥ (K *ᵥ Pi.single x 1)).im = (K x x).im := by
  have : star (Pi.single x (1 : ℂ) : Site L → ℂ) ⬝ᵥ (K *ᵥ Pi.single x 1) = K x x := by
    simp [dotProduct, Pi.single_apply, witness_mulVec_single]
  rw [this]

/-- The bound `β ∑ Im ν_z |(G u)_z|² ≤ |F| Z ‖u‖²` for `u` supported in `F`, when `(H − β[ν]) G = 1`
and the entries of `G` are at most `Z`. -/
private lemma witness_Q_le {H G : Matrix (Site L) (Site L) ℂ} (hH : H.IsHermitian) {β Z : ℝ}
    {ν : Site L → ℂ} (hPG : fieldPencil H 0 β ν * G = 1) {F : Finset (Site L)}
    (hent : ∀ x z, ‖G x z‖ ≤ Z) {u : Site L → ℂ} (hu : ∀ z ∉ F, u z = 0) :
    β * ∑ z, (ν z).im * ‖(G *ᵥ u) z‖ ^ 2 ≤ F.card * Z * resolvent_l2 u ^ 2 := by
  have hZ : 0 ≤ Z := (norm_nonneg _).trans (hent 0 0)
  have h1 : fieldPencil H 0 β ν *ᵥ (G *ᵥ u) = u := by
    rw [Matrix.mulVec_mulVec, hPG, Matrix.one_mulVec]
  have h2 := witness_im_eq hH β ν h1
  rw [← h2]
  have h3 := witness_dot_le hu (G *ᵥ u)
  have h4 : witness_blk F (G *ᵥ u) ≤ F.card * Z * resolvent_l2 u := by
    have h := witness_blk_mulVec_sq (K := G) (S := F) (S' := F) (c := Z)
      (fun z _ y _ => hent z y) hu
    rw [witness_blk_eq_l2 hu] at h
    refine le_of_sq_le_sq ?_
      (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hZ) (witness_l2_nonneg _))
    calc witness_blk F (G *ᵥ u) ^ 2 ≤ F.card * (F.card * Z ^ 2) * resolvent_l2 u ^ 2 := h
      _ = (F.card * Z * resolvent_l2 u) ^ 2 := by ring
  calc (star u ⬝ᵥ (G *ᵥ u)).im ≤ ‖star u ⬝ᵥ (G *ᵥ u)‖ := Complex.im_le_norm _
    _ ≤ resolvent_l2 u * witness_blk F (G *ᵥ u) := h3
    _ ≤ resolvent_l2 u * (F.card * Z * resolvent_l2 u) :=
        mul_le_mul_of_nonneg_left h4 (witness_l2_nonneg _)
    _ = F.card * Z * resolvent_l2 u ^ 2 := by ring

/-- The matrix `P_S` of the inverse tests acts as the restriction to `S`. -/
private lemma witness_projOn_mulVec (S : Finset (Site L)) (f : Site L → ℂ) :
    projOn S *ᵥ f = witness_mask S f := by
  funext z
  simp only [projOn, Matrix.mulVec_diagonal, witness_mask]
  split_ifs <;> simp

/-- A failed norm test at `S` gives a unit vector supported in `S` with `‖P_S Gb y‖ > E`. -/
private lemma witness_unpack {Gb : Matrix (Site L) (Site L) ℂ} {S : Finset (Site L)} {E : ℝ}
    (hfail : ¬ OpNormLe (projOn S * Gb * projOn S) E) :
    ∃ y : Site L → ℂ, (∀ z ∉ S, y z = 0) ∧ resolvent_l2 y = 1 ∧ E < witness_blk S (Gb *ᵥ y) := by
  unfold OpNormLe at hfail
  have hfail' := not_forall.1 hfail
  obtain ⟨y, hy⟩ := hfail'
  have hy := not_le.1 hy
  set yb := witness_mask S y with hyb
  have hybS : ∀ z ∉ S, yb z = 0 := fun z hz => by simp [hyb, witness_mask, hz]
  have hMy : (projOn S * Gb * projOn S) *ᵥ y = witness_mask S (Gb *ᵥ yb) := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, witness_projOn_mulVec,
      witness_projOn_mulVec]
  have hL : ∑ a, ‖((projOn S * Gb * projOn S) *ᵥ y) a‖ ^ 2 = witness_blk S (Gb *ᵥ yb) ^ 2 := by
    rw [hMy, witness_blk, witness_l2_sq]
  have hR : resolvent_l2 yb ^ 2 ≤ ∑ a, ‖y a‖ ^ 2 := by
    rw [witness_l2_sq]
    refine Finset.sum_le_sum fun z _ => ?_
    by_cases hz : z ∈ S
    · simp [hyb, witness_mask, hz]
    · simp [hyb, witness_mask, hz]
  rw [hL] at hy
  have h1 : (E * resolvent_l2 yb) ^ 2 < witness_blk S (Gb *ᵥ yb) ^ 2 := by
    calc (E * resolvent_l2 yb) ^ 2 = E ^ 2 * resolvent_l2 yb ^ 2 := by ring
      _ ≤ E ^ 2 * ∑ a, ‖y a‖ ^ 2 := mul_le_mul_of_nonneg_left hR (sq_nonneg E)
      _ < _ := hy
  have h2 : E * resolvent_l2 yb < witness_blk S (Gb *ᵥ yb) :=
    lt_of_pow_lt_pow_left₀ 2 (witness_blk_nonneg _ _) h1
  have hpos : 0 < resolvent_l2 yb := by
    rcases (witness_l2_nonneg yb).lt_or_eq with h | h
    · exact h
    · exfalso
      have h0 : yb = 0 := witness_l2_eq_zero h.symm
      rw [← h] at h2
      rw [h0, Matrix.mulVec_zero] at h2
      have : witness_blk S (0 : Site L → ℂ) = 0 := by simp [witness_blk, witness_mask, resolvent_l2]
      rw [this] at h2
      simp at h2
  set c : ℂ := (((resolvent_l2 yb)⁻¹ : ℝ) : ℂ) with hc
  have hcn : ‖c‖ = (resolvent_l2 yb)⁻¹ := by
    rw [hc, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hpos)]
  refine ⟨c • yb, fun z hz => by simp [hybS z hz], ?_, ?_⟩
  · rw [witness_l2_smul, hcn, inv_mul_cancel₀ hpos.ne']
  · rw [Matrix.mulVec_smul, witness_blk_smul, hcn]
    rw [← mul_lt_mul_iff_of_pos_left hpos]
    calc resolvent_l2 yb * E = E * resolvent_l2 yb := mul_comm _ _
      _ < witness_blk S (Gb *ᵥ yb) := h2
      _ = resolvent_l2 yb * ((resolvent_l2 yb)⁻¹ * witness_blk S (Gb *ᵥ yb)) := by
          field_simp

/-! ### The rows of the witness -/

private lemma witness_hs {G : Matrix (Site L) (Site L) ℂ} {S F' : Finset (Site L)} {Z ρ : ℝ}
    (hent : ∀ x z, ‖G x z‖ ≤ Z) (hS : (S.card : ℝ) ≤ 2 * ρ ^ 2)
    (hF' : (F'.card : ℝ) ≤ 2 * ρ ^ 2) {w : Site L → ℂ} (hw : ∀ z ∉ F', w z = 0) :
    witness_blk S (G *ᵥ w) ≤ 2 * ρ ^ 2 * Z * resolvent_l2 w := by
  have hZ : 0 ≤ Z := (norm_nonneg _).trans (hent 0 0)
  have h := witness_blk_mulVec_sq (K := G) (S := S) (S' := F') (c := Z)
    (fun z _ y _ => hent z y) hw
  rw [witness_blk_eq_l2 hw] at h
  have hρ : 0 ≤ ρ ^ 2 := sq_nonneg ρ
  refine le_of_sq_le_sq ?_ (mul_nonneg (mul_nonneg (by positivity) hZ) (witness_l2_nonneg _))
  calc witness_blk S (G *ᵥ w) ^ 2 ≤ S.card * (F'.card * Z ^ 2) * resolvent_l2 w ^ 2 := h
    _ ≤ (2 * ρ ^ 2) * ((2 * ρ ^ 2) * Z ^ 2) * resolvent_l2 w ^ 2 := by
        gcongr
    _ = (2 * ρ ^ 2 * Z * resolvent_l2 w) ^ 2 := by ring

/-- The bounds on `Δ v`, `P_{F'} v` and `P_A v` for `v = G (χ − Δ v)`. -/
private lemma witness_core {G Δ : Matrix (Site L) (Site L) ℂ} {F F' A : Finset (Site L)}
    {Z ρ a : ℝ} (hρ : 1 ≤ ρ) (hent : ∀ x z, ‖G x z‖ ≤ Z)
    (hΔF : ∀ x z, x ∉ F ∨ z ∉ F → Δ x z = 0) (hΔn : OpNormLe Δ (ρ ^ 2))
    (hFc : (F.card : ℝ) ≤ ρ ^ 2) (hF'c : (F'.card : ℝ) ≤ 2 * ρ ^ 2)
    (hAc : (A.card : ℝ) ≤ ρ ^ 2) (hFF' : F ⊆ F') {χ v : Site L → ℂ}
    (hχ : ∀ z ∉ F', χ z = 0) (hχ1 : resolvent_l2 χ = 1) (hv : v = G *ᵥ (χ - Δ *ᵥ v))
    (hva : ∀ z ∈ F, ‖v z‖ ≤ a) (ha : 0 ≤ a) :
    resolvent_l2 (Δ *ᵥ v) ≤ ρ ^ 3 * a ∧ witness_blk F' v ≤ 2 * ρ ^ 2 * Z * (1 + ρ ^ 3 * a) ∧
      witness_blk A v ≤ 2 * ρ ^ 2 * Z * (1 + ρ ^ 3 * a) := by
  have hρ0 : 0 ≤ ρ := by linarith
  have hρ2 : 0 ≤ ρ ^ 2 := sq_nonneg ρ
  have hFv : witness_blk F v ≤ ρ * a := by
    refine le_of_sq_le_sq ?_ (mul_nonneg hρ0 ha)
    rw [witness_blk_sq, mul_pow]
    calc ∑ z ∈ F, ‖v z‖ ^ 2 ≤ ∑ z ∈ F, a ^ 2 :=
          Finset.sum_le_sum fun z hz => pow_le_pow_left₀ (norm_nonneg _) (hva z hz) 2
      _ = F.card * a ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ρ ^ 2 * a ^ 2 := mul_le_mul_of_nonneg_right hFc (sq_nonneg a)
  have hΔv : resolvent_l2 (Δ *ᵥ v) ≤ ρ ^ 3 * a :=
    calc resolvent_l2 (Δ *ᵥ v) ≤ ρ ^ 2 * witness_blk F v :=
          witness_delta_apply hρ2 hΔF hΔn v
      _ ≤ ρ ^ 2 * (ρ * a) := mul_le_mul_of_nonneg_left hFv hρ2
      _ = ρ ^ 3 * a := by ring
  have hwF : ∀ z ∉ F', (χ - Δ *ᵥ v) z = 0 := by
    intro z hz
    rw [Pi.sub_apply, hχ z hz, witness_delta_support hΔF _ z fun hzF => hz (hFF' hzF), sub_zero]
  have hw : resolvent_l2 (χ - Δ *ᵥ v) ≤ 1 + ρ ^ 3 * a := by
    refine (witness_l2_sub _ _).trans ?_
    rw [hχ1]
    linarith
  have hS : ∀ S : Finset (Site L), (S.card : ℝ) ≤ 2 * ρ ^ 2 →
      witness_blk S v ≤ 2 * ρ ^ 2 * Z * (1 + ρ ^ 3 * a) := by
    intro S hS
    have hZ : 0 ≤ Z := (norm_nonneg _).trans (hent 0 0)
    calc witness_blk S v = witness_blk S (G *ᵥ (χ - Δ *ᵥ v)) := congrArg _ hv
      _ ≤ 2 * ρ ^ 2 * Z * resolvent_l2 (χ - Δ *ᵥ v) := witness_hs hent hS hF'c hwF
      _ ≤ 2 * ρ ^ 2 * Z * (1 + ρ ^ 3 * a) :=
          mul_le_mul_of_nonneg_left hw (by positivity)
  exact ⟨hΔv, hS F' hF'c, hS A (by linarith)⟩

/-- The maximum `a` bounds the entries of `Gb χ` on `F`, and `a ≥ 0`. -/
private lemma witness_max_ge (Gb : Matrix (Site L) (Site L) ℂ) (F : Finset (Site L))
    (χ : Site L → ℂ) {z : Site L} (hz : z ∈ F) :
    ‖(Gb *ᵥ χ) z‖ ≤ jointWitnessMax Gb F χ := by
  unfold jointWitnessMax
  have := Finset.le_sup (f := fun z => ‖(Gb *ᵥ χ) z‖₊) hz
  exact_mod_cast this

private lemma witness_max_nonneg (Gb : Matrix (Site L) (Site L) ℂ) (F : Finset (Site L))
    (χ : Site L → ℂ) : 0 ≤ jointWitnessMax Gb F χ := NNReal.coe_nonneg _

/-- The row `‖P_A u‖` of the normalized witness is `a⁻¹ ‖P_A v‖`. -/
private lemma witness_sqrt_vec (Gb : Matrix (Site L) (Site L) ℂ) (F A : Finset (Site L))
    (χ : Site L → ℂ) :
    Real.sqrt (∑ z ∈ A, ‖jointWitnessVec Gb F χ z‖ ^ 2) =
      (jointWitnessMax Gb F χ)⁻¹ * witness_blk A (Gb *ᵥ χ) := by
  have h : witness_blk A (jointWitnessVec Gb F χ) =
      (jointWitnessMax Gb F χ)⁻¹ * witness_blk A (Gb *ᵥ χ) := by
    unfold jointWitnessVec
    rw [witness_blk_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.2 (witness_max_nonneg Gb F χ))]
  rw [← h, ← witness_blk_sq, Real.sqrt_sq (witness_blk_nonneg _ _)]

/-- The rows of the witness `χ = e_x` when the small test fails (`Im Gb_xx < u^{-2}`). -/
private lemma witness_small {G Gb Δ : Matrix (Site L) (Site L) ℂ} {F F' A : Finset (Site L)}
    {Z ρ u : ℝ} {R : (Site L → ℂ) → (Site L → ℂ)} {χ : Site L → ℂ} (hρ : 1 ≤ ρ)
    (hZ : Z = ρ ^ 20) (h4 : 4 ≤ Z) (hu : 1 ≤ u) (hθ : 2 * Z ≤ u ^ 2)
    (hent : ∀ x z, ‖G x z‖ ≤ Z) (hΔF : ∀ x z, x ∉ F ∨ z ∉ F → Δ x z = 0)
    (hΔn : OpNormLe Δ (ρ ^ 2)) (hFc : (F.card : ℝ) ≤ ρ ^ 2) (hF'c : (F'.card : ℝ) ≤ 2 * ρ ^ 2)
    (hAc : (A.card : ℝ) ≤ ρ ^ 2) (hFF' : F ⊆ F') (hχ : ∀ z ∉ F', χ z = 0)
    (hχ1 : resolvent_l2 χ = 1) (hI1 : ∀ f, Gb *ᵥ f = G *ᵥ (f - Δ *ᵥ (Gb *ᵥ f)))
    (hRsub : ∀ f g, R (f - g) = R f - R g)
    (hR1 : resolvent_l2 (R (Gb *ᵥ χ)) ^ 2 = jointImForm Gb χ)
    (hR2 : Z⁻¹ ≤ resolvent_l2 (R (G *ᵥ χ)) ^ 2)
    (hR3 : ∀ w : Site L → ℂ, (∀ z ∉ F, w z = 0) →
      resolvent_l2 (R (G *ᵥ w)) ^ 2 ≤ F.card * Z * resolvent_l2 w ^ 2)
    (hsmall : jointImForm Gb χ * u ^ 2 < 1) :
    0 < jointWitnessMax Gb F χ ∧ (jointWitnessMax Gb F χ)⁻¹ ≤ Z ^ 3 ∧
      Real.sqrt (jointImForm Gb χ) / jointWitnessMax Gb F χ ≤ Z ^ 6 * u⁻¹ ∧
      Real.sqrt (∑ z ∈ A, ‖jointWitnessVec Gb F χ z‖ ^ 2) ≤ Z ^ 7 := by
  have hZ0 : 0 < Z := by linarith
  have ha0 := witness_max_nonneg Gb F χ
  have hva : ∀ z ∈ F, ‖(Gb *ᵥ χ) z‖ ≤ jointWitnessMax Gb F χ :=
    fun z hz => witness_max_ge Gb F χ hz
  have hv : Gb *ᵥ χ = G *ᵥ (χ - Δ *ᵥ (Gb *ᵥ χ)) := hI1 χ
  obtain ⟨hΔv, -, hBa⟩ := witness_core hρ hent hΔF hΔn hFc hF'c hAc hFF' hχ hχ1 hv hva ha0
  have hsplit : Gb *ᵥ χ = G *ᵥ χ - G *ᵥ (Δ *ᵥ (Gb *ᵥ χ)) :=
    hv.trans (Matrix.mulVec_sub _ _ _)
  have hr : resolvent_l2 (R (G *ᵥ χ)) ≤
      resolvent_l2 (R (Gb *ᵥ χ)) + resolvent_l2 (R (G *ᵥ (Δ *ᵥ (Gb *ᵥ χ)))) := by
    have h := hRsub (G *ᵥ χ) (G *ᵥ (Δ *ᵥ (Gb *ᵥ χ)))
    rw [← hsplit] at h
    have : R (G *ᵥ χ) = R (Gb *ᵥ χ) + R (G *ᵥ (Δ *ᵥ (Gb *ᵥ χ))) := by
      rw [h]
      abel
    rw [this]
    exact witness_l2_add _ _
  have hr3 : resolvent_l2 (R (G *ᵥ (Δ *ᵥ (Gb *ᵥ χ)))) ^ 2 ≤
      (ρ ^ 14 * jointWitnessMax Gb F χ) ^ 2 := by
    have h1 := hR3 (Δ *ᵥ (Gb *ᵥ χ)) (witness_delta_support hΔF _)
    have h2 := pow_le_pow_left₀ (witness_l2_nonneg _) hΔv 2
    calc _ ≤ F.card * Z * resolvent_l2 (Δ *ᵥ (Gb *ᵥ χ)) ^ 2 := h1
      _ ≤ ρ ^ 2 * Z * (ρ ^ 3 * jointWitnessMax Gb F χ) ^ 2 :=
          mul_le_mul (mul_le_mul_of_nonneg_right hFc hZ0.le) h2 (sq_nonneg _) (by positivity)
      _ = (ρ ^ 14 * jointWitnessMax Gb F χ) ^ 2 := by rw [hZ]; ring
  have hr2 : 1 ≤ Z * resolvent_l2 (R (G *ᵥ χ)) ^ 2 := by
    have := mul_le_mul_of_nonneg_left hR2 hZ0.le
    rwa [mul_inv_cancel₀ hZ0.ne'] at this
  obtain ⟨h1, h2, h3, -⟩ := witness_small_arith hρ hZ h4 hu hθ ha0 hR1 (witness_l2_nonneg _)
    hsmall hr2 (witness_l2_nonneg _) hr3 hr hBa
  refine ⟨h1, h2, h3, ?_⟩
  rw [witness_sqrt_vec]
  exact witness_A_arith hρ hZ h4 h1 h2 hBa

/-- The rows of the witness when the norm test fails on `F'`. -/
private lemma witness_norm {G Gb Δ : Matrix (Site L) (Site L) ℂ} {F F' A : Finset (Site L)}
    {Z ρ u : ℝ} {χ : Site L → ℂ} (hρ : 1 ≤ ρ) (hZ : Z = ρ ^ 20) (h4 : 4 ≤ Z) (hu : 1 ≤ u)
    (hθ : 4 * Z ^ 3 ≤ u ^ 5) (hent : ∀ x z, ‖G x z‖ ≤ Z)
    (hΔF : ∀ x z, x ∉ F ∨ z ∉ F → Δ x z = 0) (hΔn : OpNormLe Δ (ρ ^ 2))
    (hFc : (F.card : ℝ) ≤ ρ ^ 2) (hF'c : (F'.card : ℝ) ≤ 2 * ρ ^ 2)
    (hAc : (A.card : ℝ) ≤ ρ ^ 2) (hFF' : F ⊆ F') (hχ : ∀ z ∉ F', χ z = 0)
    (hχ1 : resolvent_l2 χ = 1) (hI1 : ∀ f, Gb *ᵥ f = G *ᵥ (f - Δ *ᵥ (Gb *ᵥ f)))
    (hI0 : 0 ≤ jointImForm Gb χ) (hN : u ^ 5 / 4 ≤ witness_blk F' (Gb *ᵥ χ)) :
    u ^ 5 ≤ Z ^ 4 * jointWitnessMax Gb F χ ∧ 0 < jointWitnessMax Gb F χ ∧
      (jointWitnessMax Gb F χ)⁻¹ ≤ Z ^ 3 ∧
      (Real.sqrt (jointImForm Gb χ) + 1) / jointWitnessMax Gb F χ ≤ Z ^ 6 * u⁻¹ ∧
      Real.sqrt (∑ z ∈ A, ‖jointWitnessVec Gb F χ z‖ ^ 2) ≤ Z ^ 7 := by
  have ha0 := witness_max_nonneg Gb F χ
  have hva : ∀ z ∈ F, ‖(Gb *ᵥ χ) z‖ ≤ jointWitnessMax Gb F χ :=
    fun z hz => witness_max_ge Gb F χ hz
  have hv : Gb *ᵥ χ = G *ᵥ (χ - Δ *ᵥ (Gb *ᵥ χ)) := hI1 χ
  obtain ⟨-, hNup, hBa⟩ := witness_core hρ hent hΔF hΔn hFc hF'c hAc hFF' hχ hχ1 hv hva ha0
  have hI : jointImForm Gb χ ≤ witness_blk F' (Gb *ᵥ χ) := witness_im_le hχ hχ1
  obtain ⟨h1, h2, h3, h4', -⟩ := witness_norm_arith hρ hZ h4 hu hθ ha0 hN hNup hI hI0 hBa
  refine ⟨h1, h2, h3, h4', ?_⟩
  rw [witness_sqrt_vec]
  exact witness_A_arith hρ hZ h4 h2 h3 hBa

/-- A failed norm test at a site `x ∉ F` where `Gb` is small off the diagonal gives a unit vector
`χ` supported in `F` with `‖P_F Gb χ‖ ≥ E/4`. -/
private lemma witness_far_norm {Gb : Matrix (Site L) (Site L) ℂ} {F : Finset (Site L)}
    {x : Site L} {E η Zd : ℝ} (hxF : x ∉ F) (hE0 : 0 < E) (hη0 : 0 ≤ η)
    (hcol : witness_blk F (Gb *ᵥ Pi.single x 1) ≤ η)
    (hrow : ∀ y : Site L → ℂ, (∀ z ∉ F, y z = 0) → ‖(Gb *ᵥ y) x‖ ≤ η * resolvent_l2 y)
    (hdiag : ‖Gb x x‖ ≤ Zd) (hE : 2 * η + Zd ≤ 3 * E / 4)
    (hfail : ¬ OpNormLe (projOn (insert x F) * Gb * projOn (insert x F)) E) :
    ∃ χ : Site L → ℂ, (∀ z ∉ F, χ z = 0) ∧ resolvent_l2 χ = 1 ∧
      E / 4 ≤ witness_blk F (Gb *ᵥ χ) := by
  obtain ⟨y, hyS, hy1, hN⟩ := witness_unpack hfail
  have hZd : 0 ≤ Zd := (norm_nonneg _).trans hdiag
  set e : Site L → ℂ := Pi.single x 1 with he
  set yF := witness_mask F y with hyF
  set t : ℂ := y x with ht
  set p := resolvent_l2 yF with hp
  have hyFF : ∀ z ∉ F, yF z = 0 := fun z hz => by simp [hyF, witness_mask, hz]
  have hdec : y = yF + t • e := by
    funext z
    by_cases hzx : z = x
    · subst hzx
      simp [hyF, witness_mask, hxF, ht, he]
    · by_cases hzF : z ∈ F
      · simp [hyF, witness_mask, hzF, he, hzx]
      · have : y z = 0 := hyS z (by simp [hzx, hzF])
        simp [hyF, witness_mask, hzF, he, hzx, this]
  have hnorm : p ^ 2 + ‖t‖ ^ 2 = 1 := by
    have h1 := witness_blk_sq (insert x F) y
    rw [witness_blk_eq_l2 hyS, hy1, Finset.sum_insert hxF] at h1
    have h2 : p ^ 2 = ∑ z ∈ F, ‖y z‖ ^ 2 := by
      rw [← witness_blk_sq]
      rfl
    rw [h2, ht]
    linarith
  have hp1 : p ≤ 1 := by nlinarith [sq_nonneg ‖t‖, witness_l2_nonneg yF]
  have ht1 : ‖t‖ ≤ 1 := by nlinarith [sq_nonneg p, norm_nonneg t]
  have hp0 : 0 ≤ p := witness_l2_nonneg _
  -- the decomposition of `Gb y`
  have hGy : Gb *ᵥ y = Gb *ᵥ yF + t • (Gb *ᵥ e) := by
    conv_lhs => rw [hdec]
    rw [Matrix.mulVec_add, Matrix.mulVec_smul]
  have hb1 : witness_blk F (Gb *ᵥ y) ≤ witness_blk F (Gb *ᵥ yF) + η := by
    rw [hGy]
    refine (witness_blk_add F _ _).trans ?_
    rw [witness_blk_smul]
    have : ‖t‖ * witness_blk F (Gb *ᵥ e) ≤ 1 * η :=
      mul_le_mul ht1 hcol (witness_blk_nonneg _ _) zero_le_one
    linarith
  have hb2 : ‖(Gb *ᵥ y) x‖ ≤ η + Zd := by
    have h1 : (Gb *ᵥ y) x = (Gb *ᵥ yF) x + t * Gb x x := by
      rw [hGy, Pi.add_apply, Pi.smul_apply, witness_mulVec_single, smul_eq_mul]
    rw [h1]
    refine (norm_add_le _ _).trans ?_
    have h2 := hrow yF hyFF
    have h3 : ‖t * Gb x x‖ ≤ 1 * Zd := by
      rw [norm_mul]
      exact mul_le_mul ht1 hdiag (norm_nonneg _) zero_le_one
    have h4 : η * p ≤ η * 1 := mul_le_mul_of_nonneg_left hp1 hη0
    linarith
  have hb3 : witness_blk (insert x F) (Gb *ᵥ y) ≤ witness_blk F (Gb *ᵥ y) + ‖(Gb *ᵥ y) x‖ := by
    refine le_of_sq_le_sq ?_ (add_nonneg (witness_blk_nonneg _ _) (norm_nonneg _))
    rw [witness_blk_sq, Finset.sum_insert hxF, ← witness_blk_sq F]
    nlinarith [mul_nonneg (witness_blk_nonneg F (Gb *ᵥ y)) (norm_nonneg ((Gb *ᵥ y) x))]
  have hbig : E / 4 < witness_blk F (Gb *ᵥ yF) := by
    have := hN.trans_le (hb3.trans (add_le_add hb1 hb2))
    linarith
  have hpos : 0 < p := by
    rcases hp0.lt_or_eq with h | h
    · exact h
    · exfalso
      have h0 : yF = 0 := witness_l2_eq_zero h.symm
      rw [h0, Matrix.mulVec_zero] at hbig
      have : witness_blk F (0 : Site L → ℂ) = 0 := by simp [witness_blk, witness_mask, resolvent_l2]
      rw [this] at hbig
      linarith
  set c : ℂ := ((p⁻¹ : ℝ) : ℂ) with hc
  have hcn : ‖c‖ = p⁻¹ := by
    rw [hc, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hpos)]
  refine ⟨c • yF, fun z hz => by simp [hyFF z hz], ?_, ?_⟩
  · rw [witness_l2_smul, hcn, inv_mul_cancel₀ hpos.ne']
  · rw [Matrix.mulVec_smul, witness_blk_smul, hcn]
    have h1 : 1 ≤ p⁻¹ := by
      rw [one_le_inv₀ hpos]
      exact hp1
    have h2 : 0 ≤ witness_blk F (Gb *ᵥ yF) := witness_blk_nonneg _ _
    calc E / 4 ≤ witness_blk F (Gb *ᵥ yF) := hbig.le
      _ ≤ p⁻¹ * witness_blk F (Gb *ᵥ yF) := le_mul_of_one_le_left h2 h1

omit [NeZero L] in
private lemma witness_torusDist_comm (x y : Site L) : torusDist x y = torusDist y x := by
  simp only [torusDist, cyclicDist]
  rw [min_comm (x.1 - y.1).val, min_comm (x.2 - y.2).val]

omit [NeZero L] in
private lemma witness_torusDist_self (x : Site L) : torusDist x x = 0 := by
  simp [torusDist, cyclicDist]

/-- (18.2) [re:tests], (18.8) [re:witness]: a failed inverse test at a state
`d` with matrix `H` gives witness data, for free `β`, `Z`, `θ`, `T` under the entry and reciprocal
bounds, the Combes–Thomas row at rate `e^{−3T/2}`, the far-site row and the size bounds. -/
theorem joint_witness_of_fail' {H Δ : Matrix (Site L) (Site L) ℂ} (d : RespData L)
    {Z θ T R₀ S₀ : ℝ} {F A : Finset (Site L)}
    (hH : RealSym H) (hroot : IsPositiveRoot H 0 d.β d.ν) (hG : d.G = green H d.β d.ν)
    (hβ : 0 < d.β) (hZ : 4 ≤ Z) (hent : ∀ x z, ‖d.G x z‖ ≤ Z) (hy : ∀ x, Z⁻¹ ≤ (d.ν x).im)
    (hR : RangeLe H R₀) (hS : JointOffRowSumLe H S₀)
    (hCT : S₀ * (Real.exp (Real.exp (-(3 * T / 2)) * R₀) - 1) ≤ d.β * Z⁻¹ / 2)
    (hfar' : 8 * Z ^ 2 * (1 + Z / d.β) ^ 4 ≤ Real.exp (2 * Real.exp (3 * T / 2)))
    (hΔ : RealSym Δ) (hΔF : ∀ x z, x ∉ F ∨ z ∉ F → Δ x z = 0)
    (hΔn : OpNormLe Δ (Z ^ (1 / 10 : ℝ)))
    (hF : F.Nonempty) (hFA : F ⊆ A) (hFc : (F.card : ℝ) ≤ Z ^ (1 / 10 : ℝ))
    (hAc : (A.card : ℝ) ≤ Z ^ (1 / 10 : ℝ)) (hθ : 0 < θ) (hT : 0 < T)
    (hθ₁ : 4 * Z ^ 3 ≤ Real.exp (5 * θ * T)) (hθ₂ : Z ≤ Real.exp (2 * θ * T) / 2)
    (hfail : ¬ ∀ x, InverseTests d Δ F x (Real.exp (5 * θ * T)) (Real.exp (-(2 * θ * T)))) :
    ∃ isNorm x χ, JointWitness (gB d Δ) F A Z θ T isNorm x χ := by
  have hZ0 : 0 < Z := by linarith
  obtain ⟨ρ, hρdef⟩ : ∃ ρ : ℝ, ρ = Z ^ (1 / 20 : ℝ) := ⟨_, rfl⟩
  have hρZ : Z = ρ ^ 20 := by
    rw [hρdef, ← Real.rpow_natCast, ← Real.rpow_mul hZ0.le]
    norm_num
  have hρ1 : 1 ≤ ρ := by
    rw [hρdef]
    exact Real.one_le_rpow (by linarith) (by norm_num)
  have hκ : Z ^ (1 / 10 : ℝ) = ρ ^ 2 := by
    rw [hρdef, ← Real.rpow_natCast, ← Real.rpow_mul hZ0.le]
    norm_num
  rw [hκ] at hΔn hFc hAc
  have hρ0 : 0 ≤ ρ := by linarith
  have hρ2 : 1 ≤ ρ ^ 2 := one_le_pow₀ hρ1
  -- the inverses `G` and `Gb`
  obtain ⟨hPG, hGP, hQ, hQ', hGbn⟩ := witness_gB_facts d hH hroot hG hβ hZ0 hy hΔ
  have hI1 : ∀ f, gB d Δ *ᵥ f = d.G *ᵥ (f - Δ *ᵥ (gB d Δ *ᵥ f)) :=
    fun f => (witness_identities hGP hQ hQ' hPG f).1
  have hI2 : ∀ f, gB d Δ *ᵥ f = d.G *ᵥ f - gB d Δ *ᵥ (Δ *ᵥ (d.G *ᵥ f)) :=
    fun f => (witness_identities hGP hQ hQ' hPG f).2
  have hν0 : ∀ z, 0 ≤ (d.ν z).im := fun z => (hroot.2.2 z).le
  have hherm : (H + Δ).IsHermitian := hH.1.add hΔ.1
  have hGdef : d.G = (fieldPencil H 0 d.β d.ν)⁻¹ := by rw [hG]; rfl
  have hGxx : ∀ x, d.G x x = d.ν x := fun x => by rw [hGdef]; exact (hroot.2.1 x).symm
  -- the forms `Im ⟨χ, Gb χ⟩` and `Im ⟨χ, G χ⟩`
  have hR1 : ∀ χ : Site L → ℂ,
      resolvent_l2 (witness_root d.β d.ν (gB d Δ *ᵥ χ)) ^ 2 = jointImForm (gB d Δ) χ := by
    intro χ
    rw [witness_root_sq hβ.le hν0]
    have h : fieldPencil (H + Δ) 0 d.β d.ν *ᵥ (gB d Δ *ᵥ χ) = χ := by
      rw [witness_pencil_add, Matrix.mulVec_mulVec, hQ, Matrix.one_mulVec]
    exact (witness_im_eq hherm d.β d.ν h).symm
  have hR2 : ∀ x : Site L,
      Z⁻¹ ≤ resolvent_l2 (witness_root d.β d.ν (d.G *ᵥ Pi.single x 1)) ^ 2 := by
    intro x
    rw [witness_root_sq hβ.le hν0]
    have h : fieldPencil H 0 d.β d.ν *ᵥ (d.G *ᵥ Pi.single x 1) = Pi.single x 1 := by
      rw [Matrix.mulVec_mulVec, hPG, Matrix.one_mulVec]
    rw [← witness_im_eq hH.1 d.β d.ν h, witness_im_single, hGxx]
    exact hy x
  have hR3 : ∀ w : Site L → ℂ, (∀ z ∉ F, w z = 0) →
      resolvent_l2 (witness_root d.β d.ν (d.G *ᵥ w)) ^ 2 ≤ F.card * Z * resolvent_l2 w ^ 2 := by
    intro w hw
    rw [witness_root_sq hβ.le hν0]
    exact witness_Q_le hH.1 hPG hent hw
  -- Combes–Thomas decay
  have hy0 : 0 < Z⁻¹ := inv_pos.2 hZ0
  have hloc : ∀ x z, ‖d.G x z‖ ≤
      2 / (d.β * Z⁻¹) * Real.exp (-Real.exp (-(3 * T / 2)) * (torusDist x z : ℝ)) := by
    intro x z
    rw [hG]
    exact (joint_localize (σ := Real.exp (-(3 * T / 2))) hH hR hS hβ hy0 hy
      (Real.exp_pos _).le hCT).2 x z
  -- the exponentials
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = Real.exp (θ * T) := ⟨_, rfl⟩
  have hu1 : 1 ≤ u := by rw [hu]; exact Real.one_le_exp (by positivity)
  have hu0 : 0 < u := by linarith
  have e5 : Real.exp (5 * θ * T) = u ^ 5 := by
    rw [hu, ← Real.exp_natCast_mul]
    congr 1
    push_cast
    ring
  have e2 : Real.exp (2 * θ * T) = u ^ 2 := by
    rw [hu, ← Real.exp_natCast_mul]
    congr 1
    push_cast
    ring
  have e2' : Real.exp (-(2 * θ * T)) = (u ^ 2) ⁻¹ := by rw [← e2, Real.exp_neg]
  have e1 : Real.exp (-(θ * T)) = u⁻¹ := by rw [hu, Real.exp_neg]
  rw [e5] at hθ₁
  rw [e2] at hθ₂
  have hθ₂' : 2 * Z ≤ u ^ 2 := by linarith
  have h4 := hZ
  have hF'c : ∀ x : Site L, ((insert x F).card : ℝ) ≤ 2 * ρ ^ 2 := by
    intro x
    have : ((insert x F).card : ℝ) ≤ F.card + 1 := by exact_mod_cast Finset.card_insert_le x F
    linarith
  have hunit : ∀ x : Site L, (∀ z ∉ insert x F, (Pi.single x (1 : ℂ) : Site L → ℂ) z = 0) :=
    fun x z hz => Pi.single_eq_of_ne (fun h => hz (by rw [h]; exact Finset.mem_insert_self _ _)) _
  -- the failing site
  obtain ⟨x, hx⟩ := not_forall.1 hfail
  unfold InverseTests at hx
  rw [e5, e2'] at hx
  by_cases hnear : ∃ z ∈ F, (torusDist x z : ℝ) ≤ Real.exp (3 * T)
  · by_cases hsm : (u ^ 2)⁻¹ ≤ (gB d Δ x x).im
    · -- the small test passes, so the norm test fails
      have hn : ¬ OpNormLe (projOn (insert x F) * gB d Δ * projOn (insert x F)) (u ^ 5) :=
        fun h => hx ⟨h, hsm⟩
      obtain ⟨χ, hχ, hχ1, hN⟩ := witness_unpack hn
      have hN' : u ^ 5 / 4 ≤ witness_blk (insert x F) (gB d Δ *ᵥ χ) := by
        have : 0 ≤ u ^ 5 := by positivity
        linarith
      obtain ⟨r1, r2, r3, r4, r5⟩ := witness_norm hρ1 hρZ h4 hu1 hθ₁ hent hΔF hΔn hFc (hF'c x)
        hAc (Finset.subset_insert x F) hχ hχ1 hI1 (by rw [← hR1 χ]; positivity) hN'
      refine ⟨true, x, χ, hnear, hχ, witness_unit_sq hχ1, by simp, r2, r3, ?_, fun _ => ?_, r5⟩
      · rw [e1]
        simpa using r4
      · rw [e5, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
        linarith
    · -- the small test fails
      have hsm' : jointImForm (gB d Δ) (Pi.single x 1) * u ^ 2 < 1 := by
        have h := not_le.1 hsm
        have h2 := mul_lt_mul_of_pos_right h (pow_pos hu0 2)
        rw [inv_mul_cancel₀ (by positivity)] at h2
        exact (by simpa [jointImForm, witness_im_single] using h2)
      obtain ⟨r2, r3, r4, r5⟩ := witness_small (R := witness_root d.β d.ν) (χ := Pi.single x 1)
        (F' := insert x F) hρ1 hρZ h4 hu1 hθ₂' hent hΔF hΔn hFc (hF'c x) hAc
        (Finset.subset_insert x F) (hunit x) (witness_unit_single x) hI1
        (witness_root_sub _ _) (hR1 _) (hR2 x) hR3 hsm'
      refine ⟨false, x, Pi.single x 1, hnear, hunit x, witness_unit_sq (witness_unit_single x),
        fun _ => rfl, r2, r3, ?_, by simp, r5⟩
      rw [e1]
      simpa using r4
  · -- far from `F`
    have hfarx : ∀ z ∈ F, Real.exp (3 * T) < (torusDist x z : ℝ) := by
      intro z hz
      by_contra h
      exact hnear ⟨z, hz, not_lt.1 h⟩
    have hxF : x ∉ F := by
      intro hxF
      have h1 := hfarx x hxF
      have h0 : (torusDist x x : ℝ) = 0 := by rw [witness_torusDist_self]; simp
      have h2 : (0 : ℝ) < Real.exp (3 * T) := Real.exp_pos _
      linarith
    set M : ℝ := Real.exp (3 * T / 2) with hM
    set r : ℝ := Z / d.β with hr
    have hr0 : 0 ≤ r := div_nonneg hZ0.le hβ.le
    set ε : ℝ := 2 * r * Real.exp (-M) with hε
    have hε0 : 0 ≤ ε := by positivity
    have hσM : ∀ z ∈ F, M ≤ Real.exp (-(3 * T / 2)) * (torusDist x z : ℝ) := by
      intro z hz
      have h1 := hfarx z hz
      calc M = Real.exp (-(3 * T / 2)) * Real.exp (3 * T) := by
            rw [hM, ← Real.exp_add]
            congr 1
            ring
        _ ≤ Real.exp (-(3 * T / 2)) * (torusDist x z : ℝ) :=
            mul_le_mul_of_nonneg_left h1.le (Real.exp_pos _).le
    have hdecay : ∀ z ∈ F, ‖d.G x z‖ ≤ ε ∧ ‖d.G z x‖ ≤ ε := by
      intro z hz
      have h2 : 2 / (d.β * Z⁻¹) *
          Real.exp (-Real.exp (-(3 * T / 2)) * (torusDist x z : ℝ)) ≤ ε := by
        have h3 : 2 / (d.β * Z⁻¹) = 2 * r := by
          rw [hr]
          field_simp
        rw [h3, hε]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
        have := hσM z hz
        linarith
      refine ⟨(hloc x z).trans h2, ?_⟩
      have := hloc z x
      rw [witness_torusDist_comm z x] at this
      exact this.trans h2
    have hexp2 : Real.exp (-M) ^ 2 = (Real.exp (2 * M))⁻¹ := by
      rw [sq, ← Real.exp_add, show -M + -M = -(2 * M) by ring, Real.exp_neg]
    have hE2 : 0 < Real.exp (2 * M) := Real.exp_pos _
    have hA : Real.exp (-M) ^ 2 * (8 * Z ^ 2 * (1 + r) ^ 4) ≤ 1 := by
      rw [hexp2]
      calc (Real.exp (2 * M))⁻¹ * (8 * Z ^ 2 * (1 + r) ^ 4)
          ≤ (Real.exp (2 * M))⁻¹ * Real.exp (2 * M) :=
            mul_le_mul_of_nonneg_left hfar' (inv_nonneg.2 hE2.le)
        _ = 1 := inv_mul_cancel₀ hE2.ne'
    have hεZ : ε ^ 2 * Z ^ 2 * (1 + r) ^ 2 ≤ 1 / 2 := by
      have h1 : r ^ 2 ≤ (1 + r) ^ 2 := pow_le_pow_left₀ hr0 (by linarith) 2
      have h2 : ε ^ 2 * Z ^ 2 * (1 + r) ^ 2 =
          4 * (r ^ 2 * (Z ^ 2 * (1 + r) ^ 2 * Real.exp (-M) ^ 2)) := by
        rw [hε]
        ring
      rw [h2]
      have h3 : r ^ 2 * (Z ^ 2 * (1 + r) ^ 2 * Real.exp (-M) ^ 2) ≤
          (1 + r) ^ 2 * (Z ^ 2 * (1 + r) ^ 2 * Real.exp (-M) ^ 2) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
      have h4' : (1 + r) ^ 2 * (Z ^ 2 * (1 + r) ^ 2 * Real.exp (-M) ^ 2) ≤ 1 / 8 := by
        have : Real.exp (-M) ^ 2 * (8 * Z ^ 2 * (1 + r) ^ 4) =
            8 * ((1 + r) ^ 2 * (Z ^ 2 * (1 + r) ^ 2 * Real.exp (-M) ^ 2)) := by ring
        linarith
      linarith
    have hρ6 : ρ ^ 6 ≤ Z :=
      calc ρ ^ 6 ≤ ρ ^ 20 := pow_le_pow_right₀ hρ1 (by norm_num)
        _ = Z := hρZ.symm
    obtain ⟨hη12, hcolGb, hrowGb, hdiff⟩ := witness_far (G := d.G) (Gb := gB d Δ) (Δ := Δ)
      (F := F) (x := x) hρ1 hr0 hε0 h4 hρ6 hεZ hFc (fun z hz => (hdecay z hz).2)
      (fun z hz => (hdecay z hz).1) hGbn hI1 hI2 hΔF hΔn
    have hIm : 1 / (2 * Z) ≤ (gB d Δ x x).im := by
      have h1 := Complex.abs_im_le_norm (gB d Δ x x - d.G x x)
      rw [Complex.sub_im] at h1
      have h1' := (abs_le.1 h1).1
      have h2 : (d.G x x).im = (d.ν x).im := by rw [hGxx]
      have h3 := hy x
      have h5 : Z⁻¹ = 2 * (1 / (2 * Z)) := by field_simp
      linarith
    have hsm : (u ^ 2)⁻¹ ≤ (gB d Δ x x).im := by
      have : (u ^ 2)⁻¹ ≤ 1 / (2 * Z) := by
        rw [one_div]
        exact inv_anti₀ (by positivity) hθ₂'
      linarith
    have hn : ¬ OpNormLe (projOn (insert x F) * gB d Δ * projOn (insert x F)) (u ^ 5) :=
      fun h => hx ⟨h, hsm⟩
    have hdiag : ‖gB d Δ x x‖ ≤ Z + 1 / 8 := by
      have h1 : ‖gB d Δ x x‖ ≤ ‖d.G x x‖ + ‖gB d Δ x x - d.G x x‖ := by
        calc ‖gB d Δ x x‖ = ‖d.G x x + (gB d Δ x x - d.G x x)‖ := by rw [add_sub_cancel]
          _ ≤ _ := norm_add_le _ _
      have h2 : 1 / (2 * Z) ≤ 1 / 8 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith
      linarith [hent x x]
    have hE : 2 * (ρ ^ 3 * ε * (1 + r)) + (Z + 1 / 8) ≤ 3 * u ^ 5 / 4 := by
      have h16 : 16 ≤ Z ^ 2 := by
        have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 4) h4 2
        norm_num at this
        linarith
      have h3 : 16 * Z ≤ Z ^ 3 :=
        calc 16 * Z ≤ Z ^ 2 * Z := mul_le_mul_of_nonneg_right h16 hZ0.le
          _ = Z ^ 3 := by ring
      linarith
    obtain ⟨χ, hχF, hχ1, hN⟩ := witness_far_norm hxF (by positivity)
      (mul_nonneg (mul_nonneg (pow_nonneg hρ0 3) hε0) (by linarith)) hcolGb hrowGb hdiag hE hn
    obtain ⟨x', hx'⟩ := hF
    have hFF : (F.card : ℝ) ≤ 2 * ρ ^ 2 := by linarith
    obtain ⟨r1, r2, r3, r4, r5⟩ := witness_norm hρ1 hρZ h4 hu1 hθ₁ hent hΔF hΔn hFc hFF hAc
      (Finset.Subset.refl F) hχF hχ1 hI1 (by rw [← hR1 χ]; positivity) hN
    have hins : insert x' F = F := Finset.insert_eq_of_mem hx'
    refine ⟨true, x', χ, ⟨x', hx', ?_⟩, ?_, witness_unit_sq hχ1, by simp, r2, r3, ?_,
      fun _ => ?_, r5⟩
    · rw [witness_torusDist_self]
      simp only [Nat.cast_zero]
      exact (Real.exp_pos _).le
    · rw [hins]
      exact hχF
    · rw [e1]
      simpa using r4
    · rw [e5, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
      linarith

end Anderson2D.Return
