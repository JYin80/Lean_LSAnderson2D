module

public import Anderson2D.PathWarm.Free
public import Anderson2D.PathWarm.TsNode
public import Anderson2D.PathWarm.TsEvent
public import Anderson2D.PathWarm.TsEventMeas
public import Anderson2D.PathWarm.TsCells
public import Anderson2D.Stage.StartTests
public import Anderson2D.Evol.LateSmooth
public import Anderson2D.Evol.LatePrimitive
public import Anderson2D.Evol.ComparisonStep
public import Anderson2D.Evol.Passive
public import Anderson2D.Evol.PassiveTools
public import Anderson2D.Evol.Smooth
public import Anderson2D.Evol.Inverse
public import Anderson2D.Evol.TypicalImproveSteps


/-!
# The spatial start of the first proposal

The first line of (14.3) [wa:spatial] at `R = 𝔟^d` at a state of the first proposal, §19.5.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Fourier Anderson2D.Stage Anderson2D.Spatial

noncomputable section

namespace Anderson2D.PathWarm

variable {l : ℕ} [NeZero l]

/-! ### The hopping matrix -/

/-- A nonzero entry of the hopping matrix joins sites at torus distance at most `1`. -/
private theorem tsSpatial_hop_dist {a b : Site l} (h : hopping l a b ≠ 0) : torusDist a b ≤ 1 := by
  have h1 : (1 : ZMod l).val ≤ 1 := by
    rw [ZMod.val_one_eq_one_mod]
    exact Nat.mod_le _ _
  have hc : ∀ u v : ZMod l, (v - u = 0 ∨ v - u = 1 ∨ u - v = 1) → cyclicDist u v ≤ 1 := by
    intro u v huv
    unfold cyclicDist
    rcases huv with h | h | h
    · have h' : u - v = 0 := by rw [← neg_sub, h, neg_zero]
      simp [h']
    · exact (min_le_right _ _).trans (by rw [h]; exact h1)
    · exact (min_le_left _ _).trans (by rw [h]; exact h1)
  have hb : b = a + (1, 0) ∨ b = a - (1, 0) ∨ b = a + (0, 1) ∨ b = a - (0, 1) := by
    by_contra hcon
    simp only [not_or] at hcon
    exact h (by simp [hopping, hcon.1, hcon.2.1, hcon.2.2.1, hcon.2.2.2])
  unfold torusDist
  rcases hb with rfl | rfl | rfl | rfl <;> refine max_le (hc _ _ ?_) (hc _ _ ?_) <;> simp

/-- The torus distance to a fixed site changes by at most the distance between the two sites. -/
private theorem tsSpatial_dist_lip (x a b : Site l) :
    |(torusDist x a : ℝ) - torusDist x b| ≤ torusDist a b := by
  have hc : ∀ u v : ZMod l, cyclicDist u v = (u - v).valMinAbs.natAbs := by
    intro u v
    rw [cyclicDist, ZMod.valMinAbs_natAbs_eq_min, ← neg_sub u v, ZMod.neg_val]
    split_ifs with h
    · simp [h]
    · rfl
  have htri : ∀ u v w : ZMod l, cyclicDist u w ≤ cyclicDist u v + cyclicDist v w := by
    intro u v w
    rw [hc, hc, hc, show u - w = (u - v) + (v - w) by ring]
    exact (ZMod.natAbs_valMinAbs_add_le _ _).trans (Int.natAbs_add_le _ _)
  have hcomm : ∀ q r : Site l, torusDist q r = torusDist r q := fun q r => by
    simp only [torusDist, cyclicDist, min_comm]
  have htri' : ∀ q r t : Site l, torusDist q t ≤ torusDist q r + torusDist r t := by
    intro q r t
    have h1 := htri q.1 r.1 t.1
    have h2 := htri q.2 r.2 t.2
    simp only [torusDist]
    omega
  have h1 := htri' x a b
  have h2 := htri' x b a
  rw [hcomm b a] at h2
  have h1' : (torusDist x b : ℝ) ≤ torusDist x a + torusDist a b := by exact_mod_cast h1
  have h2' : (torusDist x a : ℝ) ≤ torusDist x b + torusDist a b := by exact_mod_cast h2
  rw [abs_le]
  constructor <;> linarith

/-- The absolute row sums of the hopping matrix are at most `4`. -/
private theorem tsSpatial_hop_row (a : Site l) : ∑ b, ‖hopping l a b‖ ≤ 4 := by
  have hi : ∀ (p : Prop) [Decidable p],
      ‖(if p then (1 : ℂ) else 0)‖ = if p then (1 : ℝ) else 0 :=
    fun p _ => by split_ifs <;> simp
  have h : ∀ b, ‖hopping l a b‖ ≤ (if b = a + (1, 0) then (1 : ℝ) else 0) +
      (if b = a - (1, 0) then 1 else 0) + (if b = a + (0, 1) then 1 else 0) +
      (if b = a - (0, 1) then 1 else 0) := by
    intro b
    refine norm_add₄_le.trans (le_of_eq ?_)
    simp only [hi]
  refine (Finset.sum_le_sum fun b _ => h b).trans ?_
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  norm_num

/-- The absolute column sums of the hopping matrix are at most `4`. -/
private theorem tsSpatial_hop_col (b : Site l) : ∑ a, ‖hopping l a b‖ ≤ 4 := by
  refine (Finset.sum_congr rfl fun a _ => ?_).trans_le (tsSpatial_hop_row b)
  rw [← (hopping_isHermitian (l := l)).apply a b, norm_star]

/-- `|e^x − 1| ≤ e^τ − 1` for `|x| ≤ τ`. -/
private theorem tsSpatial_exp {x τ : ℝ} (h : |x| ≤ τ) : |Real.exp x - 1| ≤ Real.exp τ - 1 := by
  obtain ⟨h1, h2⟩ := abs_le.mp h
  have h3 := Real.exp_le_exp.mpr h2
  have h4 := Real.add_one_le_exp τ
  have h5 := Real.add_one_le_exp x
  rw [abs_le]
  constructor <;> linarith

/-- The conjugation error of the hopping matrix: for weights `φ` that move by at most `τ` across
a nonzero hopping entry, `|Σ conj(g_a) (e^{φ_a − φ_b} − 1) A_ab g_b| ≤ 4(e^τ − 1)‖g‖²`. -/
private theorem tsSpatial_form (φ : Site l → ℝ) {τ : ℝ} (hτ : 0 ≤ τ)
    (hφ : ∀ a b, hopping l a b ≠ 0 → |φ a - φ b| ≤ τ) (g : Site l → ℂ) :
    ‖∑ a, ∑ b, starRingEnd ℂ (g a) *
        (((Real.exp (φ a - φ b) - 1 : ℝ) : ℂ) * hopping l a b) * g b‖ ≤
      4 * (Real.exp τ - 1) * ∑ a, ‖g a‖ ^ 2 := by
  have hk : 0 ≤ Real.exp τ - 1 := by linarith [Real.one_le_exp hτ]
  have hterm : ∀ a b, ‖starRingEnd ℂ (g a) *
      (((Real.exp (φ a - φ b) - 1 : ℝ) : ℂ) * hopping l a b) * g b‖ ≤
      (Real.exp τ - 1) / 2 * (‖g a‖ ^ 2 * ‖hopping l a b‖ + ‖g b‖ ^ 2 * ‖hopping l a b‖) := by
    intro a b
    by_cases hab : hopping l a b = 0
    · simp [hab]
    have h1 := tsSpatial_exp (hφ a b hab)
    rw [norm_mul, norm_mul, norm_mul, RCLike.norm_conj, Complex.norm_real, Real.norm_eq_abs]
    have h2 : ‖g a‖ * ‖g b‖ ≤ (‖g a‖ ^ 2 + ‖g b‖ ^ 2) / 2 := by
      nlinarith [sq_nonneg (‖g a‖ - ‖g b‖)]
    calc ‖g a‖ * (|Real.exp (φ a - φ b) - 1| * ‖hopping l a b‖) * ‖g b‖
        = |Real.exp (φ a - φ b) - 1| * (‖hopping l a b‖ * (‖g a‖ * ‖g b‖)) := by ring
      _ ≤ (Real.exp τ - 1) * (‖hopping l a b‖ * ((‖g a‖ ^ 2 + ‖g b‖ ^ 2) / 2)) :=
          mul_le_mul h1 (mul_le_mul_of_nonneg_left h2 (norm_nonneg _)) (by positivity) hk
      _ = _ := by ring
  have h1 : ∑ a, ∑ b, ‖g a‖ ^ 2 * ‖hopping l a b‖ ≤ 4 * ∑ a, ‖g a‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    rw [← Finset.mul_sum, mul_comm (4 : ℝ)]
    exact mul_le_mul_of_nonneg_left (tsSpatial_hop_row a) (sq_nonneg _)
  have h2 : ∑ a, ∑ b, ‖g b‖ ^ 2 * ‖hopping l a b‖ ≤ 4 * ∑ a, ‖g a‖ ^ 2 := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun b _ => ?_
    rw [← Finset.mul_sum, mul_comm (4 : ℝ)]
    exact mul_le_mul_of_nonneg_left (tsSpatial_hop_col b) (sq_nonneg _)
  refine (norm_sum_le _ _).trans ?_
  refine (Finset.sum_le_sum fun a _ => (norm_sum_le _ _).trans
    (Finset.sum_le_sum fun b _ => hterm a b)).trans ?_
  simp only [← Finset.mul_sum, Finset.sum_add_distrib]
  have h3 := mul_le_mul_of_nonneg_left (add_le_add h1 h2) (show 0 ≤ (Real.exp τ - 1) / 2 by
    positivity)
  simp only [← Finset.mul_sum] at h3
  linarith

/-! ### The conjugated pencil -/

/-- The entries of the conjugated pencil: the pencil plus the conjugation error of the hopping
matrix. -/
private theorem tsSpatial_split (Z : Site l → ℝ) (E β : ℝ) (ν : Site l → ℂ) (φ : Site l → ℝ)
    (a b : Site l) :
    ((Real.exp (φ a - φ b) : ℝ) : ℂ) * fieldPencil (respHam Z) E β ν a b =
      fieldPencil (respHam Z) E β ν a b +
        ((Real.exp (φ a - φ b) - 1 : ℝ) : ℂ) * hopping l a b := by
  by_cases hab : a = b
  · subst hab
    simp
  · have h : fieldPencil (respHam Z) E β ν a b = hopping l a b := by
      simp [fieldPencil, respHam, diagonal_apply_ne _ hab, one_apply_ne hab]
    rw [h, Complex.ofReal_sub, Complex.ofReal_one]
    ring

/-- `A + diag Z` is Hermitian. -/
private theorem tsSpatial_herm (Z : Site l → ℝ) : (respHam Z).IsHermitian := by
  rw [respHam]
  exact hopping_isHermitian.add (isHermitian_diagonal_of_self_adjoint _
    (funext fun x => Complex.conj_ofReal (Z x)))

/-- `Im ⟨g, (A + diag Z − E − β[ν]) g⟩ = −β Σ Im ν_a |g_a|²`. -/
private theorem tsSpatial_im (Z : Site l → ℝ) (E β : ℝ) (ν g : Site l → ℂ) :
    (star g ⬝ᵥ (fieldPencil (respHam Z) E β ν *ᵥ g)).im =
      -∑ a, β * (ν a).im * ‖g a‖ ^ 2 := by
  have h0 : (star g ⬝ᵥ (respHam Z *ᵥ g)).im = 0 :=
    (tsSpatial_herm Z).im_star_dotProduct_mulVec_self g
  rw [root_pencil_eq, sub_mulVec, dotProduct_sub, Complex.sub_im, h0, zero_sub, neg_inj,
    dotProduct, Complex.im_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [mulVec_diagonal, Pi.star_apply, ← Complex.normSq_eq_norm_sq]
  simp [Complex.mul_im, Complex.mul_re, Complex.normSq_apply]
  ring

/-- The energy inequality of the conjugated pencil: if `e^{φ}P e^{−φ} g = f` for
`P = A + diag Z − E − β[ν]`, then `β Σ Im ν_a |g_a|² ≤ |⟨g, f⟩| + 4(e^τ − 1)‖g‖²`. -/
private theorem tsSpatial_energy (Z : Site l → ℝ) (E β : ℝ) (ν : Site l → ℂ) (φ : Site l → ℝ)
    {τ : ℝ} (hτ : 0 ≤ τ) (hφ : ∀ a b, hopping l a b ≠ 0 → |φ a - φ b| ≤ τ) (g f : Site l → ℂ)
    (hg : ∀ a, ∑ b, ((Real.exp (φ a - φ b) : ℝ) : ℂ) * fieldPencil (respHam Z) E β ν a b * g b =
      f a) :
    ∑ a, β * (ν a).im * ‖g a‖ ^ 2 ≤
      ‖star g ⬝ᵥ f‖ + 4 * (Real.exp τ - 1) * ∑ a, ‖g a‖ ^ 2 := by
  have h1 := tsSpatial_form φ hτ hφ g
  have hdot : star g ⬝ᵥ f = star g ⬝ᵥ (fieldPencil (respHam Z) E β ν *ᵥ g) +
      ∑ a, ∑ b, starRingEnd ℂ (g a) *
        (((Real.exp (φ a - φ b) - 1 : ℝ) : ℂ) * hopping l a b) * g b := by
    simp only [dotProduct, mulVec, Pi.star_apply]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← hg a, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [tsSpatial_split, Complex.star_def]
    ring
  generalize (∑ a, ∑ b, starRingEnd ℂ (g a) *
    (((Real.exp (φ a - φ b) - 1 : ℝ) : ℂ) * hopping l a b) * g b) = Err at h1 hdot
  have him := congrArg Complex.im hdot
  rw [Complex.add_im, tsSpatial_im] at him
  have h2 := (neg_le_abs _).trans (Complex.abs_im_le_norm (star g ⬝ᵥ f))
  have h3 := (le_abs_self _).trans (Complex.abs_im_le_norm Err)
  linarith

/-- The Combes–Thomas estimate at a field with `β Im ν_a ≥ u`, `0 < u ≤ 16`, in weighted `ℓ²`
form: `Σ_a e^{u dist(x,a)/8} |P⁻¹_ax|² ≤ 4/u²`. -/
private theorem tsSpatial_ct (Z : Site l → ℝ) (E β : ℝ) (ν : Site l → ℂ) {u : ℝ} (hu : 0 < u)
    (hu16 : u ≤ 16) (hν : ∀ a, u ≤ β * (ν a).im)
    (hdet : IsUnit (fieldPencil (respHam Z) E β ν).det) (x : Site l) :
    ∑ a, Real.exp (2 * (u / 16) * torusDist x a) * ‖(fieldPencil (respHam Z) E β ν)⁻¹ a x‖ ^ 2 ≤
      4 / u ^ 2 := by
  obtain ⟨lam, hlam⟩ : ∃ lam : ℝ, lam = u / 16 := ⟨_, rfl⟩
  have hlam0 : 0 < lam := by rw [hlam]; positivity
  have hlam1 : lam ≤ 1 := by rw [hlam]; linarith
  rw [← hlam]
  obtain ⟨φ, hφdef⟩ : ∃ φ : Site l → ℝ, φ = fun a => lam * (torusDist x a : ℝ) := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g : Site l → ℂ,
      g = fun a => (Real.exp (φ a) : ℂ) * (fieldPencil (respHam Z) E β ν)⁻¹ a x := ⟨_, rfl⟩
  have hφ : ∀ a b, hopping l a b ≠ 0 → |φ a - φ b| ≤ lam := by
    intro a b hab
    have h1 : (torusDist a b : ℝ) ≤ 1 := by exact_mod_cast tsSpatial_hop_dist hab
    have h2 : |(torusDist x a : ℝ) - torusDist x b| ≤ 1 := (tsSpatial_dist_lip x a b).trans h1
    simp only [hφdef]
    rw [← mul_sub, abs_mul, abs_of_pos hlam0]
    exact mul_le_of_le_one_right hlam0.le h2
  have heq : ∀ a, ∑ b, ((Real.exp (φ a - φ b) : ℝ) : ℂ) * fieldPencil (respHam Z) E β ν a b * g b
      = (Pi.single x 1 : Site l → ℂ) a := by
    intro a
    have h1 : ∀ b, ((Real.exp (φ a - φ b) : ℝ) : ℂ) * fieldPencil (respHam Z) E β ν a b * g b =
        (Real.exp (φ a) : ℂ) * (fieldPencil (respHam Z) E β ν a b *
          (fieldPencil (respHam Z) E β ν)⁻¹ b x) := by
      intro b
      have e : Real.exp (φ a - φ b) * Real.exp (φ b) = Real.exp (φ a) := by
        rw [← Real.exp_add, sub_add_cancel]
      simp only [hg]
      rw [← e, Complex.ofReal_mul]
      ring
    have h2 : ∑ b, fieldPencil (respHam Z) E β ν a b * (fieldPencil (respHam Z) E β ν)⁻¹ b x =
        (1 : Matrix (Site l) (Site l) ℂ) a x := by
      rw [← Matrix.mul_apply, mul_nonsing_inv _ hdet]
    simp only [h1, ← Finset.mul_sum, h2]
    by_cases hax : a = x
    · subst hax
      have h0 : torusDist a a = 0 := by simp [torusDist, cyclicDist]
      simp [hφdef, h0]
    · simp [one_apply_ne hax, hax]
  have hE := tsSpatial_energy Z E β ν φ hlam0.le hφ g (Pi.single x 1) heq
  have hS0 : 0 ≤ ∑ a, ‖g a‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hlow : u * ∑ a, ‖g a‖ ^ 2 ≤ ∑ a, β * (ν a).im * ‖g a‖ ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_right (hν a) (sq_nonneg _)
  have hpair : ‖star g ⬝ᵥ (Pi.single x 1 : Site l → ℂ)‖ ≤ Real.sqrt (∑ a, ‖g a‖ ^ 2) := by
    rw [dotProduct_single, mul_one, Pi.star_apply, norm_star, ← Real.sqrt_sq (norm_nonneg (g x))]
    exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun a => ‖g a‖ ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ x))
  have hexp : 4 * (Real.exp lam - 1) ≤ u / 2 := by
    have := Real.abs_exp_sub_one_le (x := lam) (by rw [abs_of_pos hlam0]; exact hlam1)
    rw [abs_of_pos hlam0] at this
    have := (le_abs_self _).trans this
    linarith
  have hmain : u / 2 * ∑ a, ‖g a‖ ^ 2 ≤ Real.sqrt (∑ a, ‖g a‖ ^ 2) := by
    have := mul_le_mul_of_nonneg_right hexp hS0
    linarith
  have hfin : ∑ a, ‖g a‖ ^ 2 ≤ 4 / u ^ 2 := by
    rw [le_div_iff₀ (pow_pos hu 2)]
    rcases hS0.eq_or_lt with h0 | h0
    · rw [← h0, zero_mul]
      norm_num
    have hsq := pow_le_pow_left₀ (mul_nonneg (by positivity) hS0) hmain 2
    rw [mul_pow, Real.sq_sqrt hS0] at hsq
    refine le_of_mul_le_mul_right ?_ h0
    nlinarith
  refine le_trans (le_of_eq ?_) hfin
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [hg, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
    mul_pow]
  rw [← Real.exp_natCast_mul, hφdef]
  push_cast
  ring_nf

/-- The conjugated passive estimate: at a field with `β Im ν_a = ω c_a`, `c_a ≥ u`, `ω ≥ 1`, and
weights with `4(e^τ − 1) ≤ u/2`, the solution of `e^{φ}P e^{−φ} z = √c·h` satisfies
`ω² Σ c_a |z_a|² ≤ 4‖h‖²`. -/
private theorem tsSpatial_passive (Z : Site l → ℝ) (E β : ℝ) (ν : Site l → ℂ) (φ : Site l → ℝ)
    {τ w u : ℝ} (hτ : 0 ≤ τ) (hu : 0 < u) (hw : 1 ≤ w) (c : Site l → ℝ) (hc : ∀ a, u ≤ c a)
    (hν : ∀ a, β * (ν a).im = w * c a) (hτu : 4 * (Real.exp τ - 1) ≤ u / 2)
    (hφ : ∀ a b, hopping l a b ≠ 0 → |φ a - φ b| ≤ τ) (z h : Site l → ℂ)
    (hz : ∀ a, ∑ b, ((Real.exp (φ a - φ b) : ℝ) : ℂ) * fieldPencil (respHam Z) E β ν a b * z b =
      (Real.sqrt (c a) : ℂ) * h a) :
    w ^ 2 * ∑ a, c a * ‖z a‖ ^ 2 ≤ 4 * ∑ a, ‖h a‖ ^ 2 := by
  have hE := tsSpatial_energy Z E β ν φ hτ hφ z _ hz
  have hc0 : ∀ a, 0 < c a := fun a => hu.trans_le (hc a)
  have hT0 : 0 ≤ ∑ a, c a * ‖z a‖ ^ 2 :=
    Finset.sum_nonneg fun a _ => mul_nonneg (hc0 a).le (sq_nonneg _)
  have hS0 : 0 ≤ ∑ a, ‖z a‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hH0 : 0 ≤ ∑ a, ‖h a‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hlhs : ∑ a, β * (ν a).im * ‖z a‖ ^ 2 = w * ∑ a, c a * ‖z a‖ ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by rw [hν a]; ring
  have huS : u * ∑ a, ‖z a‖ ^ 2 ≤ ∑ a, c a * ‖z a‖ ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_right (hc a) (sq_nonneg _)
  have hpair : ‖star z ⬝ᵥ fun a => (Real.sqrt (c a) : ℂ) * h a‖ ≤
      Real.sqrt (∑ a, c a * ‖z a‖ ^ 2) * Real.sqrt (∑ a, ‖h a‖ ^ 2) := by
    have h1 : ‖star z ⬝ᵥ fun a => (Real.sqrt (c a) : ℂ) * h a‖ ≤
        ∑ a, (Real.sqrt (c a) * ‖z a‖) * ‖h a‖ := by
      refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun a _ => ?_))
      rw [Pi.star_apply, norm_mul, norm_mul, norm_star, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      ring
    refine h1.trans ((Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans_eq ?_)
    congr 2
    exact Finset.sum_congr rfl fun a _ => by rw [mul_pow, Real.sq_sqrt (hc0 a).le]
  have herr : 4 * (Real.exp τ - 1) * ∑ a, ‖z a‖ ^ 2 ≤ (∑ a, c a * ‖z a‖ ^ 2) / 2 := by
    have h1 := mul_le_mul_of_nonneg_right hτu hS0
    linarith
  rw [hlhs] at hE
  generalize ∑ a, c a * ‖z a‖ ^ 2 = T at hE hT0 hpair herr ⊢
  generalize ∑ a, ‖h a‖ ^ 2 = H at hH0 hpair ⊢
  rcases hT0.eq_or_lt with h0 | h0
  · rw [← h0, mul_zero]
    positivity
  have hs : 0 < Real.sqrt T := Real.sqrt_pos.mpr h0
  have h2 : w * Real.sqrt T ≤ 2 * Real.sqrt H := by
    refine le_of_mul_le_mul_right ?_ hs
    have h3 : w * Real.sqrt T * Real.sqrt T = w * T := by
      rw [mul_assoc, Real.mul_self_sqrt hT0]
    have h4 : 2 * Real.sqrt H * Real.sqrt T = 2 * (Real.sqrt T * Real.sqrt H) := by ring
    have h5 := mul_le_mul_of_nonneg_right hw hT0
    linarith
  have h6 := pow_le_pow_left₀ (mul_nonneg (by linarith) hs.le) h2 2
  rw [mul_pow, mul_pow, Real.sq_sqrt hT0, Real.sq_sqrt hH0] at h6
  linarith

/-! ### The regularized weights -/

/-- `x ↦ (1 + x)^b` is `1`-Lipschitz on `x ≥ 0` for `0 ≤ b ≤ 1`. -/
private theorem tsSpatial_rpow_lip {s t b : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hb0 : 0 ≤ b)
    (hb1 : b ≤ 1) : |(1 + s) ^ b - (1 + t) ^ b| ≤ |s - t| := by
  wlog h : s ≤ t with H
  · rw [abs_sub_comm, abs_sub_comm s]
    exact H ht hs hb0 hb1 (le_of_not_ge h)
  have hs1 : 0 < 1 + s := by linarith
  have h1 : (1 + s) ^ b ≤ (1 + t) ^ b := Real.rpow_le_rpow hs1.le (by linarith) hb0
  rw [abs_sub_comm, abs_of_nonneg (by linarith), abs_sub_comm,
    abs_of_nonneg (by linarith : 0 ≤ t - s)]
  have h2 : ((1 + t) / (1 + s)) ^ b ≤ (1 + t) / (1 + s) := by
    conv_rhs => rw [← Real.rpow_one ((1 + t) / (1 + s))]
    exact Real.rpow_le_rpow_of_exponent_le (by rw [one_le_div hs1]; linarith) hb1
  have h3 : (1 + s) ^ b ≤ 1 + s := by
    conv_rhs => rw [← Real.rpow_one (1 + s)]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) hb1
  have h4 : (1 + t) ^ b = (1 + s) ^ b * ((1 + t) / (1 + s)) ^ b := by
    rw [← Real.mul_rpow hs1.le (div_nonneg (by linarith) hs1.le), mul_div_cancel₀ _ hs1.ne']
  have h5 : (1 + t) ^ b - (1 + s) ^ b ≤ (1 + s) ^ b * ((t - s) / (1 + s)) := by
    have e : (t - s) / (1 + s) = (1 + t) / (1 + s) - 1 := by
      field_simp
      ring
    rw [e, mul_sub, mul_one, h4]
    exact sub_le_sub_right (mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg hs1.le _)) _
  have h6 : (1 + s) ^ b * ((t - s) / (1 + s)) ≤ (1 + s) * ((t - s) / (1 + s)) :=
    mul_le_mul_of_nonneg_right h3 (div_nonneg (by linarith) hs1.le)
  rw [mul_div_cancel₀ _ hs1.ne'] at h6
  exact h5.trans h6

/-! ### The data of a state of the first proposal -/

/-- The data (11.1) of a positive root `ν₀` at `β = e^{−s}/𝔪`, in the units of §13: `h`, the
matrix `C = U^{1/2} P⁻¹ U^{1/2}` with `U = β diag(Im ν₀)`, the kernel `𝒫` and the identity
`Σ_b 𝒫_ab = 1`. -/
private theorem tsSpatial_data (E : ℝ) {𝔪 Y β : ℝ} (h𝔪 : 0 < 𝔪) (hY0 : 0 < Y)
    (p : (Site l → ℝ) × ℝ) (ν₀ : Site l → ℂ) (hβdef : β = remVar (1 / 𝔪) p.2)
    (hroot : IsPositiveRoot (respHam p.1) E β ν₀) (d : RespData l)
    (hd : d = clData E (1 / 𝔪) Y p ν₀) :
    d.h = Y ^ 3 * β / 𝔪 ∧
      (∀ a b, d.C a b = (Real.sqrt (β * (ν₀ a).im) : ℂ) *
        (fieldPencil (respHam p.1) E β ν₀)⁻¹ a b * (Real.sqrt (β * (ν₀ b).im) : ℂ)) ∧
      (∀ a b, d.P a b =
        β * (ν₀ b).im * ‖(fieldPencil (respHam p.1) E β ν₀)⁻¹ a b‖ ^ 2 / (ν₀ a).im) ∧
      ∀ a, ∑ b, d.P a b = 1 := by
  have hβ0 : 0 < β := by
    rw [hβdef]
    exact mul_pos (by positivity) (Real.exp_pos _)
  have hpos : ∀ a, 0 < (ν₀ a).im := hroot.2.2
  have hdm : d.m = 𝔪 / Y := by
    rw [hd]
    change 1 / (1 / 𝔪 * Y) = _
    field_simp
  have hdβ : d.β = Y ^ 2 * β := by
    rw [hd, hβdef]
    rfl
  have hdh : d.h = Y ^ 3 * β / 𝔪 := by
    rw [RespData.h, hdm, hdβ]
    field_simp
  have hdh0 : 0 < d.h := by rw [hdh]; positivity
  have hdy : ∀ a, d.y a = (ν₀ a).im / Y := fun a => by
    rw [hd]
    exact Complex.div_ofReal_im _ _
  have hdG : d.G = ((Y⁻¹ : ℝ) : ℂ) • (fieldPencil (respHam p.1) E β ν₀)⁻¹ := by
    rw [hd, hβdef]
    rfl
  have hdC : ∀ a b, d.C a b = (Real.sqrt (β * (ν₀ a).im) : ℂ) *
      (fieldPencil (respHam p.1) E β ν₀)⁻¹ a b * (Real.sqrt (β * (ν₀ b).im) : ℂ) := by
    intro a b
    have key : ∀ i, Real.sqrt ((ν₀ i).im / Y) =
        Real.sqrt (β * (ν₀ i).im) / (Real.sqrt β * Real.sqrt Y) := by
      intro i
      rw [Real.sqrt_div (hpos i).le, Real.sqrt_mul hβ0.le,
        mul_div_mul_left _ _ (Real.sqrt_pos.mpr hβ0).ne']
    have hβs : (Real.sqrt β : ℂ) ^ 2 = (β : ℂ) := by exact_mod_cast Real.sq_sqrt hβ0.le
    have hYs : (Real.sqrt Y : ℂ) ^ 2 = (Y : ℂ) := by exact_mod_cast Real.sq_sqrt hY0.le
    have hβn : (Real.sqrt β : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hβ0).ne'
    have hYn : (Real.sqrt Y : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hY0).ne'
    have hYc : (Y : ℂ) ≠ 0 := by exact_mod_cast hY0.ne'
    change (d.β : ℂ) * (Real.sqrt (d.y a) : ℂ) * d.G a b * (Real.sqrt (d.y b) : ℂ) = _
    rw [hdβ, hdy, hdy, hdG, Matrix.smul_apply, smul_eq_mul, key, key, Complex.ofReal_div,
      Complex.ofReal_div, Complex.ofReal_mul (Real.sqrt β), Complex.ofReal_mul (Y ^ 2),
      Complex.ofReal_pow, Complex.ofReal_inv]
    field_simp
    rw [hβs, hYs]
    ring
  have hmass : ∀ a, 0 < d.mass a := fun a => by
    change 0 < d.h * d.y a ^ 2
    rw [hdy]
    exact mul_pos hdh0 (pow_pos (div_pos (hpos a) hY0) 2)
  have hdP : ∀ a b, d.P a b =
      β * (ν₀ b).im * ‖(fieldPencil (respHam p.1) E β ν₀)⁻¹ a b‖ ^ 2 / (ν₀ a).im := by
    intro a b
    have hmm : d.m * d.mass a = β * (ν₀ a).im ^ 2 := by
      rw [RespData.mass, hdm, hdh, hdy]
      field_simp
    have hCn : ‖d.C a b‖ ^ 2 = β * (ν₀ a).im * (β * (ν₀ b).im) *
        ‖(fieldPencil (respHam p.1) E β ν₀)⁻¹ a b‖ ^ 2 := by
      rw [hdC, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg (Real.sqrt_nonneg _),
        mul_pow, mul_pow, Real.sq_sqrt (mul_nonneg hβ0.le (hpos a).le),
        Real.sq_sqrt (mul_nonneg hβ0.le (hpos b).le)]
      ring
    have hmb := (hmass b).ne'
    have ha := (hpos a).ne'
    have hβn := hβ0.ne'
    rw [RespData.P, RespData.D, hmm, hCn]
    field_simp
  -- the Ward identity: `𝒫` is a probability kernel
  refine ⟨hdh, hdC, hdP, fun a => ?_⟩
  have hG : (respHam p.1 - diagonal (fun z => (E : ℂ) + (β : ℂ) * ν₀ z)) *
      (fieldPencil (respHam p.1) E β ν₀)⁻¹ = 1 := by
    rw [← root_pencil_eq]
    exact mul_nonsing_inv _ hroot.1
  have hw := Ward.weighted_row (tsSpatial_herm p.1) hG a
  rw [← hroot.2.1 a] at hw
  have him : ∀ z, ((E : ℂ) + (β : ℂ) * ν₀ z).im = β * (ν₀ z).im := fun z => by
    simp [Complex.mul_im]
  simp only [him] at hw
  simp only [hdP, ← Finset.sum_div]
  rw [← hw, div_self (hpos a).ne']

/-! ### The weighted row sum -/

/-- The weighted row sum of the first line of (14.3) [wa:spatial] at length `𝓡 = 1/θ`: the
distances up to `𝓡` cost `e^{a_*}`, and the Combes–Thomas tail beyond `𝓡` costs at most `1`. -/
private theorem tsSpatial_row (Z : Site l → ℝ) (E : ℝ) {β Y u lam θ aS bS R : ℝ} (hβ0 : 0 < β)
    (ν₀ : Site l → ℂ) (hroot : IsPositiveRoot (respHam Z) E β ν₀)
    (hy : ∀ a, 7 / 8 * Y ≤ (ν₀ a).im ∧ (ν₀ a).im ≤ 9 / 8 * Y) (hu0 : 0 < u) (hu16 : u ≤ 16)
    (hua : ∀ a, u ≤ β * (ν₀ a).im) (hlam : lam = u / 16) (hθ0 : 0 < θ) (haS : 0 < aS)
    (hbS : 0 < bS ∧ bS ≤ 1) (haθ : aS * θ ≤ lam)
    (hfar : Real.exp (-(2 * (lam / θ) - aS)) * (9 / 7 * β) * (4 / u ^ 2) ≤ 1)
    (d : RespData l) (hθ : θ = Real.sqrt d.h / R)
    (hdP : ∀ a b, d.P a b =
      β * (ν₀ b).im * ‖(fieldPencil (respHam Z) E β ν₀)⁻¹ a b‖ ^ 2 / (ν₀ a).im)
    (hrow : ∀ a, ∑ b, d.P a b = 1) (x : Site l) :
    ∑ z, Real.exp (aS * rDist d R x z ^ bS) * d.P x z ≤ Real.exp aS + 1 := by
  have hpos : ∀ a, 0 < (ν₀ a).im := hroot.2.2
  have hlam0 : 0 < lam := by rw [hlam]; positivity
  have hterm : ∀ z, Real.exp (aS * rDist d R x z ^ bS) * d.P x z ≤
      Real.exp aS * d.P x z + Real.exp (-(2 * (lam / θ) - aS)) * (9 / 7 * β) *
        (Real.exp (2 * lam * torusDist x z) *
          ‖(fieldPencil (respHam Z) E β ν₀)⁻¹ z x‖ ^ 2) := by
    intro z
    have hr : rDist d R x z = (torusDist x z : ℝ) * θ := by
      rw [rDist, RespData.rho, hθ, mul_div_assoc]
    rw [hr]
    have hP0 : 0 ≤ d.P x z := by
      rw [hdP]
      have := hpos x
      have := hpos z
      positivity
    have hsec : 0 ≤ Real.exp (-(2 * (lam / θ) - aS)) * (9 / 7 * β) *
        (Real.exp (2 * lam * torusDist x z) *
          ‖(fieldPencil (respHam Z) E β ν₀)⁻¹ z x‖ ^ 2) := by positivity
    rcases le_or_gt ((torusDist x z : ℝ) * θ) 1 with h1 | h1
    · have h2 : ((torusDist x z : ℝ) * θ) ^ bS ≤ 1 :=
        Real.rpow_le_one (mul_nonneg (Nat.cast_nonneg _) hθ0.le) h1 hbS.1.le
      have h3 : Real.exp (aS * ((torusDist x z : ℝ) * θ) ^ bS) ≤ Real.exp aS :=
        Real.exp_le_exp.mpr (mul_le_of_le_one_right haS.le h2)
      exact (mul_le_mul_of_nonneg_right h3 hP0).trans (le_add_of_nonneg_right hsec)
    · have h2 : ((torusDist x z : ℝ) * θ) ^ bS ≤ (torusDist x z : ℝ) * θ := by
        simpa using Real.rpow_le_rpow_of_exponent_le h1.le hbS.2
      have hexp : Real.exp (aS * ((torusDist x z : ℝ) * θ) ^ bS) ≤
          Real.exp (-(2 * (lam / θ) - aS)) * Real.exp (2 * lam * torusDist x z) := by
        rw [← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        have hd1 : 1 / θ ≤ (torusDist x z : ℝ) := by
          rw [div_le_iff₀ hθ0]
          exact h1.le
        have h3 : (2 * lam - aS * θ) * (1 / θ) ≤ (2 * lam - aS * θ) * torusDist x z :=
          mul_le_mul_of_nonneg_left hd1 (by linarith)
        have e : (2 * lam - aS * θ) * (1 / θ) = 2 * (lam / θ) - aS := by
          have := hθ0.ne'
          field_simp
        have h4 := mul_le_mul_of_nonneg_left h2 haS.le
        linarith
      have hPb : d.P x z ≤ 9 / 7 * β * ‖(fieldPencil (respHam Z) E β ν₀)⁻¹ z x‖ ^ 2 := by
        rw [hdP, root_resolvent_symm (tsSpatial_herm Z) (fun a b => by
          simp only [respHam, hopping, Matrix.add_apply, of_apply, diagonal_apply]
          split_ifs <;> simp) hroot.1 z x, div_le_iff₀ (hpos x)]
        have h5 : (ν₀ z).im ≤ 9 / 7 * (ν₀ x).im := by
          have := (hy z).2
          have := (hy x).1
          linarith
        have h6 := mul_le_mul_of_nonneg_left h5 (mul_nonneg hβ0.le
          (sq_nonneg ‖(fieldPencil (respHam Z) E β ν₀)⁻¹ z x‖))
        linarith
      refine (mul_le_mul hexp hPb hP0 (by positivity)).trans ?_
      refine le_trans (le_of_eq ?_) (le_add_of_nonneg_left (mul_nonneg (Real.exp_pos _).le hP0))
      ring
  have hct := tsSpatial_ct Z E β ν₀ hu0 hu16 hua hroot.1 x
  rw [← hlam] at hct
  refine (Finset.sum_le_sum fun z _ => hterm z).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, hrow x, mul_one, ← Finset.mul_sum]
  refine add_le_add le_rfl ?_
  exact (mul_le_mul_of_nonneg_left hct (by positivity)).trans hfar

/-! ### The conjugated passive inverse -/

/-- The passive matrix `C_ω` of (13.6) [cl:passive] at `C = U^{1/2} P⁻¹ U^{1/2}` equals
`U^{1/2} P_ω⁻¹ U^{1/2}`, where `P_ω` is the pencil at the field `Re ν₀ + iω Im ν₀`. -/
private theorem tsSpatial_passiveC (Z : Site l → ℝ) (E : ℝ) {β : ℝ} (hβ0 : 0 < β)
    (ν₀ νw : Site l → ℂ) (hroot : IsPositiveRoot (respHam Z) E β ν₀) {w : ℝ} (hw : 0 < w)
    (hνw : ∀ a, νw a = ν₀ a + Complex.I * ((w - 1 : ℝ) : ℂ) * ((ν₀ a).im : ℂ))
    (C S : Matrix (Site l) (Site l) ℂ)
    (hS : S = diagonal fun a => ((Real.sqrt (β * (ν₀ a).im) : ℝ) : ℂ))
    (hC : ∀ a b, C a b = (Real.sqrt (β * (ν₀ a).im) : ℂ) *
      (fieldPencil (respHam Z) E β ν₀)⁻¹ a b * (Real.sqrt (β * (ν₀ b).im) : ℂ)) :
    IsUnit (fieldPencil (respHam Z) E β νw).det ∧
      passiveC C w = S * (fieldPencil (respHam Z) E β νw)⁻¹ * S := by
  have hpos : ∀ a, 0 < (ν₀ a).im := hroot.2.2
  have hdetw : IsUnit (fieldPencil (respHam Z) E β νw).det :=
    isUnit_iff_ne_zero.mpr (root_det_ne_zero (tsSpatial_herm Z) hβ0 fun a => by
      have e : (νw a).im = w * (ν₀ a).im := by
        rw [hνw]
        simp [Complex.mul_im, Complex.mul_re]
        ring
      rw [e]
      exact mul_pos hw (hpos a))
  refine ⟨hdetw, ?_⟩
  have hsu : ∀ a, 0 < Real.sqrt (β * (ν₀ a).im) := fun a =>
    Real.sqrt_pos.mpr (mul_pos hβ0 (hpos a))
  obtain ⟨T, hT⟩ : ∃ T : Matrix (Site l) (Site l) ℂ,
      T = diagonal fun a => (((Real.sqrt (β * (ν₀ a).im))⁻¹ : ℝ) : ℂ) := ⟨_, rfl⟩
  have hST : S * T = 1 := by
    rw [hS, hT, diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext a
    rw [← Complex.ofReal_mul, mul_inv_cancel₀ (hsu a).ne', Complex.ofReal_one]
  have hTS : T * S = 1 := by
    rw [hS, hT, diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext a
    rw [← Complex.ofReal_mul, inv_mul_cancel₀ (hsu a).ne', Complex.ofReal_one]
  have hCm : C = S * (fieldPencil (respHam Z) E β ν₀)⁻¹ * S := by
    ext a b
    rw [hS, mul_diagonal, diagonal_mul, hC]
  have hCinv : C⁻¹ = T * fieldPencil (respHam Z) E β ν₀ * T := by
    refine Matrix.inv_eq_right_inv ?_
    rw [hCm]
    calc S * (fieldPencil (respHam Z) E β ν₀)⁻¹ * S *
            (T * fieldPencil (respHam Z) E β ν₀ * T)
        = S * (fieldPencil (respHam Z) E β ν₀)⁻¹ * (S * T) *
            fieldPencil (respHam Z) E β ν₀ * T := by simp only [Matrix.mul_assoc]
      _ = S * ((fieldPencil (respHam Z) E β ν₀)⁻¹ *
            fieldPencil (respHam Z) E β ν₀) * T := by
          rw [hST, Matrix.mul_one, Matrix.mul_assoc S]
      _ = 1 := by rw [nonsing_inv_mul _ hroot.1, Matrix.mul_one, hST]
  have hPw : T * fieldPencil (respHam Z) E β νw * T =
      C⁻¹ - (Complex.I * ((w - 1 : ℝ) : ℂ)) • (1 : Matrix (Site l) (Site l) ℂ) := by
    have h1 : fieldPencil (respHam Z) E β νw =
        fieldPencil (respHam Z) E β ν₀ - (Complex.I * ((w - 1 : ℝ) : ℂ)) • (S * S) := by
      ext a b
      simp only [hS, diagonal_mul_diagonal, fieldPencil, Matrix.sub_apply, Matrix.smul_apply,
        diagonal_apply, smul_eq_mul]
      split_ifs with hab
      · subst hab
        have hs : (Real.sqrt (β * (ν₀ a).im) : ℂ) * (Real.sqrt (β * (ν₀ a).im) : ℂ) =
            (β : ℂ) * ((ν₀ a).im : ℂ) := by
          exact_mod_cast Real.mul_self_sqrt (mul_nonneg hβ0.le (hpos a).le)
        rw [hs, hνw]
        ring
      · simp
    rw [h1, Matrix.mul_sub, Matrix.sub_mul, ← hCinv, Matrix.mul_smul, Matrix.smul_mul]
    congr 2
    rw [← Matrix.mul_assoc T S S, hTS, Matrix.one_mul, hST]
  unfold passiveC
  rw [← hPw]
  refine Matrix.inv_eq_right_inv ?_
  calc T * fieldPencil (respHam Z) E β νw * T *
          (S * (fieldPencil (respHam Z) E β νw)⁻¹ * S)
      = T * fieldPencil (respHam Z) E β νw * (T * S) *
          (fieldPencil (respHam Z) E β νw)⁻¹ * S := by simp only [Matrix.mul_assoc]
    _ = T * (fieldPencil (respHam Z) E β νw *
          (fieldPencil (respHam Z) E β νw)⁻¹) * S := by
        rw [hTS, Matrix.mul_one, Matrix.mul_assoc T]
    _ = 1 := by rw [mul_nonsing_inv _ hdetw, Matrix.mul_one, hTS]

/-- The conjugated bound of the first line of (14.3) [wa:spatial]: the exponent is regularized at
the origin, the regularized conjugation changes `C_ω⁻¹` by a small amount, and removing the
regularization costs at most `e^{2a_*}`. -/
private theorem tsSpatial_conj (Z : Site l → ℝ) (E : ℝ) {β u θ aS bS R : ℝ} (hβ0 : 0 < β)
    (ν₀ : Site l → ℂ) (hroot : IsPositiveRoot (respHam Z) E β ν₀) (hu0 : 0 < u)
    (hua : ∀ a, u ≤ β * (ν₀ a).im) (hθ0 : 0 < θ) (haS : 0 < aS) (hbS : 0 < bS ∧ bS ≤ 1)
    (haθ : aS * θ ≤ 1) (hτu : aS * θ ≤ u / 16) (d : RespData l)
    (hθ : θ = Real.sqrt d.h / R)
    (hdC : ∀ a b, d.C a b = (Real.sqrt (β * (ν₀ a).im) : ℂ) *
      (fieldPencil (respHam Z) E β ν₀)⁻¹ a b * (Real.sqrt (β * (ν₀ b).im) : ℂ))
    {w : ℝ} (hw : 1 ≤ w) {F : Site l → ℝ} (hF : LipOne F) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    OpNormLe (expWeight d aS bS R σ F * ((w : ℂ) • passiveC d.C w) * expWeight d aS bS R (-σ) F)
      (2 * Real.exp aS ^ 2) := by
  have hpos : ∀ a, 0 < (ν₀ a).im := hroot.2.2
  obtain ⟨νw, hνw⟩ : ∃ νw : Site l → ℂ,
      νw = fun a => ν₀ a + Complex.I * ((w - 1 : ℝ) : ℂ) * ((ν₀ a).im : ℂ) := ⟨_, rfl⟩
  have hνwim : ∀ a, (νw a).im = w * (ν₀ a).im := fun a => by
    simp [hνw, Complex.mul_im, Complex.mul_re]
    ring
  obtain ⟨S, hS⟩ : ∃ S : Matrix (Site l) (Site l) ℂ,
      S = diagonal fun a => ((Real.sqrt (β * (ν₀ a).im) : ℝ) : ℂ) := ⟨_, rfl⟩
  obtain ⟨hdetw, hpass⟩ := tsSpatial_passiveC Z E hβ0 ν₀ νw hroot (by linarith : 0 < w)
    (fun a => by rw [hνw]) d.C S hS hdC
  -- the weights, regularized at the origin
  obtain ⟨t, ht⟩ : ∃ t : Site l → ℝ, t = fun a => F a * θ := ⟨_, rfl⟩
  have ht0 : ∀ a, 0 ≤ t a := fun a => by
    rw [ht]
    exact mul_nonneg (hF.1 a) hθ0.le
  have hW : ∀ σ' : ℝ, expWeight d aS bS R σ' F =
      diagonal fun a => ((Real.exp (σ' * aS * t a ^ bS) : ℝ) : ℂ) := by
    intro σ'
    unfold expWeight
    congr 1
    funext a
    have e : F a * Real.sqrt d.h / R = t a := by
      simp only [ht, hθ]
      ring
    rw [e]
  obtain ⟨φ, hφdef⟩ : ∃ φ : Site l → ℝ, φ = fun a => σ * aS * ((1 + t a) ^ bS - 1) :=
    ⟨_, rfl⟩
  obtain ⟨q, hqdef⟩ : ∃ q : Site l → ℝ,
      q = fun a => σ * aS * (t a ^ bS - (1 + t a) ^ bS + 1) := ⟨_, rfl⟩
  have hσ1 : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hq : ∀ a, |q a| ≤ aS := fun a => by
    have h1 : (1 + t a) ^ bS ≤ 1 + t a ^ bS := by
      have := Real.rpow_add_le_add_rpow zero_le_one (ht0 a) hbS.1.le hbS.2
      rwa [Real.one_rpow] at this
    have h2 : t a ^ bS ≤ (1 + t a) ^ bS :=
      Real.rpow_le_rpow (ht0 a) (by linarith) hbS.1.le
    have h3 : |t a ^ bS - (1 + t a) ^ bS + 1| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith
    simp only [hqdef]
    rw [abs_mul, abs_mul, hσ1, one_mul, abs_of_pos haS]
    exact mul_le_of_le_one_right haS.le h3
  have hφ : ∀ a b, hopping l a b ≠ 0 → |φ a - φ b| ≤ aS * θ := by
    intro a b hab
    have h1 : (torusDist a b : ℝ) ≤ 1 := by exact_mod_cast tsSpatial_hop_dist hab
    have h2 : |F a - F b| ≤ 1 := (hF.2 a b).trans h1
    have h3 : |t a - t b| ≤ θ := by
      simp only [ht]
      rw [← sub_mul, abs_mul, abs_of_pos hθ0]
      exact mul_le_of_le_one_left hθ0.le h2
    have h4 := (tsSpatial_rpow_lip (ht0 a) (ht0 b) hbS.1.le hbS.2).trans h3
    have e : φ a - φ b = σ * aS * ((1 + t a) ^ bS - (1 + t b) ^ bS) := by
      simp only [hφdef]
      ring
    rw [e, abs_mul, abs_mul, hσ1, one_mul, abs_of_pos haS]
    exact mul_le_mul_of_nonneg_left h4 haS.le
  have hτ : 4 * (Real.exp (aS * θ) - 1) ≤ u / 2 := by
    have h0 : 0 ≤ aS * θ := (mul_pos haS hθ0).le
    have := Real.abs_exp_sub_one_le (x := aS * θ) (by
      rw [abs_of_nonneg h0]
      exact haθ)
    rw [abs_of_nonneg h0] at this
    have := (le_abs_self _).trans this
    linarith
  intro v
  obtain ⟨h, hh⟩ : ∃ h : Site l → ℂ, h = fun b => (Real.exp (-q b) : ℂ) * v b := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r : Site l → ℂ, r = fun b => (Real.sqrt (β * (ν₀ b).im) : ℂ) *
      ((Real.exp (-φ b) : ℂ) * h b) := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z : Site l → ℂ, z = fun a => (Real.exp (φ a) : ℂ) *
      ((fieldPencil (respHam Z) E β νw)⁻¹ *ᵥ r) a := ⟨_, rfl⟩
  have hsplit : ∀ a, σ * aS * t a ^ bS = q a + φ a := fun a => by
    simp only [hqdef, hφdef]
    ring
  have hSv : S *ᵥ (expWeight d aS bS R (-σ) F *ᵥ v) = r := by
    funext b
    rw [hS, hW, mulVec_diagonal, mulVec_diagonal]
    have e : -σ * aS * t b ^ bS = -φ b + -q b := by
      linear_combination -(hsplit b)
    simp only [hr, hh]
    rw [e, Real.exp_add, Complex.ofReal_mul]
    ring
  have hMv : ∀ a, ((expWeight d aS bS R σ F * ((w : ℂ) • passiveC d.C w) *
      expWeight d aS bS R (-σ) F) *ᵥ v) a =
      (Real.exp (q a) : ℂ) * ((w : ℂ) * ((Real.sqrt (β * (ν₀ a).im) : ℂ) * z a)) := by
    intro a
    have e1 : (expWeight d aS bS R σ F * ((w : ℂ) • passiveC d.C w) *
        expWeight d aS bS R (-σ) F) *ᵥ v = expWeight d aS bS R σ F *ᵥ
          ((w : ℂ) • (S *ᵥ ((fieldPencil (respHam Z) E β νw)⁻¹ *ᵥ r))) := by
      rw [← hSv, hpass]
      simp only [← mulVec_mulVec, smul_mulVec]
    have e2 : (S *ᵥ ((fieldPencil (respHam Z) E β νw)⁻¹ *ᵥ r)) a =
        (Real.sqrt (β * (ν₀ a).im) : ℂ) * ((fieldPencil (respHam Z) E β νw)⁻¹ *ᵥ r) a := by
      rw [hS, mulVec_diagonal]
    rw [e1, hW, mulVec_diagonal, Pi.smul_apply, smul_eq_mul, e2, hsplit a, Real.exp_add,
      Complex.ofReal_mul]
    simp only [hz]
    ring
  have hzeq : ∀ a, ∑ b, ((Real.exp (φ a - φ b) : ℝ) : ℂ) *
      fieldPencil (respHam Z) E β νw a b * z b =
      (Real.sqrt (β * (ν₀ a).im) : ℂ) * h a := by
    intro a
    have h1 : ∀ b, ((Real.exp (φ a - φ b) : ℝ) : ℂ) *
        fieldPencil (respHam Z) E β νw a b * z b =
        (Real.exp (φ a) : ℂ) * (fieldPencil (respHam Z) E β νw a b *
          ((fieldPencil (respHam Z) E β νw)⁻¹ *ᵥ r) b) := by
      intro b
      have e : Real.exp (φ a - φ b) * Real.exp (φ b) = Real.exp (φ a) := by
        rw [← Real.exp_add, sub_add_cancel]
      simp only [hz]
      rw [← e, Complex.ofReal_mul]
      ring
    have h2 : ∑ b, fieldPencil (respHam Z) E β νw a b *
        ((fieldPencil (respHam Z) E β νw)⁻¹ *ᵥ r) b = r a := by
      change (fieldPencil (respHam Z) E β νw *ᵥ
        ((fieldPencil (respHam Z) E β νw)⁻¹ *ᵥ r)) a = r a
      rw [mulVec_mulVec, mul_nonsing_inv _ hdetw, one_mulVec]
    have e : Real.exp (φ a) * Real.exp (-φ a) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have e' : (Real.exp (φ a) : ℂ) * (Real.exp (-φ a) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, e, Complex.ofReal_one]
    simp only [h1, ← Finset.mul_sum, h2]
    simp only [hr]
    linear_combination ((Real.sqrt (β * (ν₀ a).im) : ℂ) * h a) * e'
  have hpassive := tsSpatial_passive Z E β νw φ (mul_pos haS hθ0).le hu0 hw
    (fun a => β * (ν₀ a).im) hua (fun a => by rw [hνwim]; ring) hτ hφ z h hzeq
  have hexp : ∀ x : ℝ, |x| ≤ aS → ∀ y : ℂ, ‖(Real.exp x : ℂ) * y‖ ^ 2 ≤
      Real.exp aS ^ 2 * ‖y‖ ^ 2 := by
    intro x hx y
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Real.exp_pos _).le
      (Real.exp_le_exp.mpr ((le_abs_self _).trans hx)) 2) (sq_nonneg _)
  have hhv : ∑ b, ‖h b‖ ^ 2 ≤ Real.exp aS ^ 2 * ∑ b, ‖v b‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun b _ => ?_
    simp only [hh]
    exact hexp _ (by rw [abs_neg]; exact hq b) _
  have hMz : ∑ a, ‖((expWeight d aS bS R σ F * ((w : ℂ) • passiveC d.C w) *
      expWeight d aS bS R (-σ) F) *ᵥ v) a‖ ^ 2 ≤
      Real.exp aS ^ 2 * (w ^ 2 * ∑ a, β * (ν₀ a).im * ‖z a‖ ^ 2) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    rw [hMv]
    refine (hexp _ (hq a) _).trans_eq ?_
    congr 1
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (by linarith : (0 : ℝ) ≤ w),
      Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, mul_pow,
      Real.sq_sqrt (mul_nonneg hβ0.le (hpos a).le)]
  refine hMz.trans ?_
  calc Real.exp aS ^ 2 * (w ^ 2 * ∑ a, β * (ν₀ a).im * ‖z a‖ ^ 2)
      ≤ Real.exp aS ^ 2 * (4 * (Real.exp aS ^ 2 * ∑ b, ‖v b‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left (hpassive.trans (mul_le_mul_of_nonneg_left hhv
          (by norm_num))) (sq_nonneg _)
    _ = (2 * Real.exp aS ^ 2) ^ 2 * ∑ b, ‖v b‖ ^ 2 := by ring

/-! ### The sizes of the window -/

/-- The height (19.2) [ts:root] at a free root of the window: `c ≤ Y ≤ C(1 + log 𝔪)`. -/
private theorem tsSpatial_height {𝔪 E c C : ℝ} {m : ℂ} (h𝔪1 : 1 ≤ 𝔪) (hc : 0 < c) (hC : 0 < C)
    (h : TsRoot 𝔪 E m c C) : c ≤ m.im ∧ m.im ≤ C * (1 + Real.log 𝔪) := by
  have h𝔪0 : 0 < 𝔪 := by linarith
  have hlog𝔪0 : 0 ≤ Real.log 𝔪 := Real.log_nonneg h𝔪1
  have hh1 := Defs_one_le_heightFn 𝔪 E
  have hh2 : heightFn 𝔪 E ≤ 1 + Real.log 𝔪 := by
    have h1 : 1 / (|E| + 1 / 𝔪) ≤ 𝔪 := by
      have := abs_nonneg E
      have h2 : 𝔪 * (1 / 𝔪) = 1 := by field_simp
      rw [div_le_iff₀ (by positivity), mul_add, h2]
      nlinarith
    have h3 : 0 < 1 / (|E| + 1 / 𝔪) := by
      have := abs_nonneg E
      positivity
    have h4 := max_le hlog𝔪0 (Real.log_le_log h3 h1)
    unfold heightFn
    linarith
  exact ⟨le_trans (by nlinarith) h.2.1, h.2.2.1.trans (mul_le_mul_of_nonneg_left hh2 hC.le)⟩

/-- The decay rate over the inverse length: with `u = (7/8)βY`, `h = Y³β/𝔪` and `R = 𝔟^d`, the
product `(u/16)/(√h/R)` is at least every fixed multiple of `log 𝔟` on the window. -/
private theorem tsSpatial_decay {β Y 𝔪 R u lam θ h A : ℝ} (hβ0 : 0 < β) (hY0 : 0 < Y)
    (h𝔪0 : 0 < 𝔪) (hR0 : 0 < R) (hu : u = 7 / 8 * β * Y) (hlam : lam = u / 16)
    (hh : h = Y ^ 3 * β / 𝔪) (hθ : θ = Real.sqrt h / R) (hβR : 1 ≤ β * 𝔪 * R) (hA0 : 0 ≤ A)
    (hA : A ^ 2 * Y ≤ 49 / 16384 * R) : A ≤ lam / θ := by
  have hh0 : 0 < h := by rw [hh]; positivity
  have hθ0 : 0 < θ := by rw [hθ]; exact div_pos (Real.sqrt_pos.mpr hh0) hR0
  have hlam0 : 0 < lam := by rw [hlam, hu]; positivity
  have hsq : (lam / θ) ^ 2 = 49 / 16384 * (β * 𝔪 * R) * R / Y := by
    have e : (lam / θ) ^ 2 = u ^ 2 * R ^ 2 / (256 * h) := by
      rw [hlam, hθ, div_pow, div_pow, div_pow, Real.sq_sqrt hh0.le]
      field_simp
      ring
    rw [e, hu, hh]
    field_simp
    ring
  have hmain : A ^ 2 ≤ (lam / θ) ^ 2 := by
    rw [hsq, le_div_iff₀ hY0]
    have h4 := mul_le_mul_of_nonneg_left hβR (show 0 ≤ 49 / 16384 * R by positivity)
    linarith
  exact (pow_le_pow_iff_left₀ hA0 (div_pos hlam0 hθ0).le two_ne_zero).mp hmain

/-- The Combes–Thomas tail beyond the length `𝓡` is at most `1`. -/
private theorem tsSpatial_tail {β Y c 𝔪 R u aS Λ L₀ : ℝ} (hβ0 : 0 < β) (hc : 0 < c)
    (hcY : c ≤ Y) (h𝔪0 : 0 < 𝔪) (hR0 : 0 < R) (hu : u = 7 / 8 * β * Y) (hβR : 1 ≤ β * 𝔪 * R)
    (hL₀ : L₀ = Real.log (7 / c ^ 2) + Real.log 𝔪 + Real.log R) (hΛ : L₀ + aS ≤ 2 * Λ) :
    Real.exp (-(2 * Λ - aS)) * (9 / 7 * β) * (4 / u ^ 2) ≤ 1 := by
  have hY0 : 0 < Y := hc.trans_le hcY
  have h1 : 9 / 7 * β * (4 / u ^ 2) ≤ 7 / c ^ 2 * 𝔪 * R := by
    have e : 9 / 7 * β * (4 / u ^ 2) = 2304 / 343 * (1 / β) * (1 / Y ^ 2) := by
      have := hβ0.ne'
      have := hY0.ne'
      rw [hu]
      field_simp
      ring
    have h2 : 1 / β ≤ 𝔪 * R := by
      rw [div_le_iff₀ hβ0]
      linarith
    have h3 : 1 / Y ^ 2 ≤ 1 / c ^ 2 :=
      one_div_le_one_div_of_le (pow_pos hc 2) (pow_le_pow_left₀ hc.le hcY 2)
    rw [e]
    calc 2304 / 343 * (1 / β) * (1 / Y ^ 2) ≤ 7 * (𝔪 * R) * (1 / c ^ 2) :=
          mul_le_mul (mul_le_mul (by norm_num) h2 (by positivity) (by norm_num)) h3
            (by positivity) (by positivity)
      _ = 7 / c ^ 2 * 𝔪 * R := by ring
  have h4 : 7 / c ^ 2 * 𝔪 * R = Real.exp L₀ := by
    rw [hL₀, Real.exp_add, Real.exp_add, Real.exp_log (div_pos (by norm_num) (pow_pos hc 2)),
      Real.exp_log h𝔪0, Real.exp_log hR0]
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left (h1.trans_eq h4) (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add, Real.exp_le_one_iff]
  linarith

/-! ### The spatial start -/

/-- The first line of (14.3) [wa:spatial] with `R^len = 𝔟^d` at a state of time `0 ≤ s ≤ s₀`
where the node conditions of §19.2 hold, on the window (19.1) [ts:range] with the free
estimates, for every family of nonnegative `1`-Lipschitz functions and every `C_sp ≥ C_sp⁰`. -/
theorem ts_spatial (κ c C aS bS : ℝ) (hκ : 0 < κ ∧ κ < 4) (hc : 0 < c) (hC : 0 < C)
    (haS : 0 < aS) (hbS : 0 < bS ∧ bS ≤ 1) :
    ∃ Csp₀ : ℝ, 0 < Csp₀ ∧ ∀ CL Ab : ℝ, 7 ≤ CL → 1 ≤ Ab → ∃ 𝔪₀ : ℝ,
    ∀ 𝔪 𝔟 : ℝ, 𝔪₀ ≤ 𝔪 → 0 < 𝔟 → 𝔟 ≤ 2 * 𝔪 → 𝔪 ≤ 𝔟 ^ Ab →
    ∀ (L : ℕ) [NeZero L], Even L → 𝔪 ^ 7 ≤ (L : ℝ) → (L : ℝ) ≤ 𝔪 ^ CL →
    ∀ E : ℝ, TsWindow κ 𝔟 E → ∀ m : ℂ, FreeRoot L E (1 / 𝔪) m → TsFree L 𝔪 𝔟 E m c C →
    ∀ (p : (Site L → ℝ) × ℝ) (ν₀ : Site L → ℂ), 0 ≤ p.2 → p.2 ≤ dExp * Real.log 𝔟 →
    tsMargin E 𝔪 c m p ν₀ →
    ∀ Fam : Set (Site L → ℝ), (∀ F ∈ Fam, LipOne F) →
    ∀ Csp : ℝ, Csp₀ ≤ Csp →
      SpatialFirst (clData E (1 / 𝔪) m.im p ν₀) Fam aS bS (𝔟 ^ dExp) Csp := by
  refine ⟨2 * Real.exp (2 * aS), by positivity, fun CL Ab _ hAb => ?_⟩
  have hAb0 : 0 < Ab := by linarith
  have hd0 : 0 < dExp := by norm_num [dExp]
  have hd1 : dExp ≤ 1 := by norm_num [dExp]
  obtain ⟨K1, hK1⟩ : ∃ K1 : ℝ, K1 = |Real.log (7 / c ^ 2)| + 2 * aS + 2 := ⟨_, rfl⟩
  obtain ⟨B, hB1, hB⟩ := Free_log_pow_le (16384 / 49 * K1 ^ 2 * C) Ab dExp 3 (by norm_num) hd0
  refine ⟨max (B ^ Ab) (max 1 ((3 * C / 16) ^ 2)), ?_⟩
  intro 𝔪 𝔟 h𝔪 h𝔟 _ h𝔪𝔟 L _ _ _ _ E _ m hm hfree p ν₀ hs0 hsT hmarg Fam hFam Csp hCsp
  have h𝔪B : B ^ Ab ≤ 𝔪 := (le_max_left _ _).trans h𝔪
  have h𝔪1 : 1 ≤ 𝔪 := ((le_max_left _ _).trans (le_max_right _ _)).trans h𝔪
  have h𝔪C : (3 * C / 16) ^ 2 ≤ 𝔪 := ((le_max_right _ _).trans (le_max_right _ _)).trans h𝔪
  have h𝔪0 : 0 < 𝔪 := by linarith
  have h𝔟B : B ≤ 𝔟 := by
    by_contra hlt
    rw [not_le] at hlt
    have := Real.rpow_lt_rpow h𝔟.le hlt hAb0
    linarith
  have h𝔟1 : 1 ≤ 𝔟 := hB1.trans h𝔟B
  have hlog𝔟 : 0 ≤ Real.log 𝔟 := Real.log_nonneg h𝔟1
  have hlog𝔪0 : 0 ≤ Real.log 𝔪 := Real.log_nonneg h𝔪1
  have hlog𝔪 : Real.log 𝔪 ≤ Ab * Real.log 𝔟 := by
    rw [← Real.log_rpow h𝔟]
    exact Real.log_le_log h𝔪0 h𝔪𝔟
  have h13 : 𝔪 ^ (1 / 3 : ℝ) ≤ 𝔪 :=
    (Real.rpow_le_rpow_of_exponent_le h𝔪1 (by norm_num : (1 / 3 : ℝ) ≤ 1)).trans_eq
      (Real.rpow_one 𝔪)
  obtain ⟨hcY, hYC⟩ := tsSpatial_height h𝔪1 hc hC (hfree.2 𝔪 h13 le_rfl m hm).1
  obtain ⟨Y, hYdef⟩ : ∃ Y : ℝ, Y = m.im := ⟨_, rfl⟩
  rw [← hYdef] at hcY hYC ⊢
  have hY0 : 0 < Y := hc.trans_le hcY
  -- the node conditions at the state
  unfold tsMargin at hmarg
  obtain ⟨hroot, hsup, -⟩ := hmarg
  rw [← hYdef] at hsup
  obtain ⟨β, hβdef⟩ : ∃ β : ℝ, β = remVar (1 / 𝔪) p.2 := ⟨_, rfl⟩
  rw [← hβdef] at hroot
  have hβ0 : 0 < β := by
    rw [hβdef]
    exact mul_pos (by positivity) (Real.exp_pos _)
  have hβ1 : β ≤ 1 / 𝔪 := by
    rw [hβdef]
    exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr (by linarith))
  have hy : ∀ a, 7 / 8 * Y ≤ (ν₀ a).im ∧ (ν₀ a).im ≤ 9 / 8 * Y := by
    intro a
    have h1 : ‖(clData E (1 / 𝔪) Y p ν₀).ν a - m / (Y : ℂ)‖ ≤ 1 / 8 :=
      (le_ciSup (f := fun x => ‖(clData E (1 / 𝔪) Y p ν₀).ν x - m / (Y : ℂ)‖)
        (Finite.bddAbove_range _) a).trans hsup
    have h2 := (Complex.abs_im_le_norm _).trans h1
    have e : ((clData E (1 / 𝔪) Y p ν₀).ν a - m / (Y : ℂ)).im = (ν₀ a).im / Y - 1 := by
      change (ν₀ a / (Y : ℂ) - m / (Y : ℂ)).im = _
      rw [Complex.sub_im, Complex.div_ofReal_im, Complex.div_ofReal_im, ← hYdef, div_self hY0.ne']
    rw [e, abs_le] at h2
    exact ⟨(le_div_iff₀ hY0).mp (by linarith [h2.1]), (div_le_iff₀ hY0).mp (by linarith [h2.2])⟩
  -- the lower bound `u` of `β Im ν`
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = 7 / 8 * β * Y := ⟨_, rfl⟩
  have hu0 : 0 < u := by rw [hu]; positivity
  have hua : ∀ a, u ≤ β * (ν₀ a).im := by
    intro a
    have := mul_le_mul_of_nonneg_left (hy a).1 hβ0.le
    rw [hu]
    linarith
  have hu16 : u ≤ 16 := by
    have h1 : u ≤ Y / 𝔪 := by
      have h2 : β * Y ≤ 1 / 𝔪 * Y := mul_le_mul_of_nonneg_right hβ1 hY0.le
      rw [one_div_mul_eq_div] at h2
      have : 0 ≤ β * Y := by positivity
      rw [hu]
      linarith
    refine h1.trans ?_
    rw [div_le_iff₀ h𝔪0]
    have hsq : Real.log 𝔪 ≤ 2 * Real.sqrt 𝔪 := by
      have := Real.log_le_rpow_div h𝔪0.le (show (0 : ℝ) < 1 / 2 by norm_num)
      rw [Real.sqrt_eq_rpow]
      linarith
    have hs1 : 1 ≤ Real.sqrt 𝔪 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt h𝔪1
    have hsC : 3 * C / 16 ≤ Real.sqrt 𝔪 := by
      rw [← Real.sqrt_sq (show 0 ≤ 3 * C / 16 by positivity)]
      exact Real.sqrt_le_sqrt h𝔪C
    have hss := Real.mul_self_sqrt h𝔪0.le
    calc Y ≤ C * (1 + Real.log 𝔪) := hYC
      _ ≤ C * (3 * Real.sqrt 𝔪) := mul_le_mul_of_nonneg_left (by linarith) hC.le
      _ ≤ 16 * 𝔪 := by
        have := mul_le_mul_of_nonneg_right hsC (Real.sqrt_nonneg 𝔪)
        linarith
  -- the data of the state in the units of §13
  obtain ⟨d, hd⟩ : ∃ d : RespData L, d = clData E (1 / 𝔪) Y p ν₀ := ⟨_, rfl⟩
  rw [← hd]
  obtain ⟨hdh, hdC, hdP, hrow⟩ := tsSpatial_data E h𝔪0 hY0 p ν₀ hβdef hroot d hd
  have hdh0 : 0 < d.h := by rw [hdh]; positivity
  -- the length `𝓡 = 1/θ` against the decay rate
  obtain ⟨R, hRdef⟩ : ∃ R : ℝ, R = 𝔟 ^ dExp := ⟨_, rfl⟩
  rw [← hRdef]
  have hR0 : 0 < R := by rw [hRdef]; exact Real.rpow_pos_of_pos h𝔟 _
  have hlogR : Real.log R = dExp * Real.log 𝔟 := by rw [hRdef, Real.log_rpow h𝔟]
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = Real.sqrt d.h / R := ⟨_, rfl⟩
  have hθ0 : 0 < θ := by rw [hθ]; exact div_pos (Real.sqrt_pos.mpr hdh0) hR0
  obtain ⟨lam, hlam⟩ : ∃ lam : ℝ, lam = u / 16 := ⟨_, rfl⟩
  have hlam1 : lam ≤ 1 := by rw [hlam]; linarith
  have hβR : 1 ≤ β * 𝔪 * R := by
    have hes : Real.exp p.2 ≤ R := by
      rw [hRdef, Real.rpow_def_of_pos h𝔟, mul_comm]
      exact Real.exp_le_exp.mpr hsT
    have e : β * 𝔪 = (Real.exp p.2)⁻¹ := by
      rw [hβdef, remVar, Real.exp_neg]
      field_simp
    rw [e, ← div_eq_inv_mul, one_le_div (Real.exp_pos _)]
    exact hes
  obtain ⟨A, hAdef⟩ : ∃ A : ℝ,
      A = |Real.log (7 / c ^ 2)| + Real.log 𝔪 + dExp * Real.log 𝔟 + 2 * aS := ⟨_, rfl⟩
  have hlogb := mul_nonneg hd0.le hlog𝔟
  have habs0 := abs_nonneg (Real.log (7 / c ^ 2))
  have hA0 : 0 ≤ A := by rw [hAdef]; linarith
  have hA1 : A ≤ K1 * (1 + Ab * Real.log 𝔟) := by
    have h1 : dExp * Real.log 𝔟 ≤ Ab * Real.log 𝔟 :=
      mul_le_mul_of_nonneg_right (hd1.trans hAb) hlog𝔟
    have h2 : 0 ≤ (|Real.log (7 / c ^ 2)| + 2 * aS) * (Ab * Real.log 𝔟) :=
      mul_nonneg (by linarith) (mul_nonneg hAb0.le hlog𝔟)
    rw [hAdef, hK1]
    linarith
  have hAY : A ^ 2 * Y ≤ 49 / 16384 * R := by
    have hX : 0 ≤ Ab * Real.log 𝔟 := mul_nonneg hAb0.le hlog𝔟
    have hYX : Y ≤ C * (1 + Ab * Real.log 𝔟) :=
      hYC.trans (mul_le_mul_of_nonneg_left (by linarith) hC.le)
    have h1 := mul_le_mul (pow_le_pow_left₀ hA0 hA1 2) hYX hY0.le (sq_nonneg _)
    have h2 := hB 𝔟 h𝔟B
    rw [← hRdef] at h2
    have e : (K1 * (1 + Ab * Real.log 𝔟)) ^ 2 * (C * (1 + Ab * Real.log 𝔟)) =
        49 / 16384 * (16384 / 49 * K1 ^ 2 * C * (1 + Ab * Real.log 𝔟) ^ 3) := by ring
    rw [e] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (by norm_num))
  have hΛ : A ≤ lam / θ :=
    tsSpatial_decay hβ0 hY0 h𝔪0 hR0 hu hlam hdh hθ hβR hA0 hAY
  have haθ : aS * θ ≤ lam := by
    refine (le_div_iff₀ hθ0).mp ?_
    linarith
  have hfar : Real.exp (-(2 * (lam / θ) - aS)) * (9 / 7 * β) * (4 / u ^ 2) ≤ 1 := by
    refine tsSpatial_tail hβ0 hc hcY h𝔪0 hR0 hu hβR rfl ?_
    have := le_abs_self (Real.log (7 / c ^ 2))
    linarith
  have hC1 : Real.exp aS + 1 ≤ Csp := by
    have h6 : Real.exp aS ≤ Real.exp (2 * aS) := Real.exp_le_exp.mpr (by linarith)
    have h7 : (1 : ℝ) ≤ Real.exp (2 * aS) := Real.one_le_exp (by linarith)
    linarith
  have hC2 : 2 * Real.exp aS ^ 2 ≤ Csp := by
    have e : Real.exp aS ^ 2 = Real.exp (2 * aS) := by
      rw [← Real.exp_natCast_mul]
      norm_num
    rw [e]
    exact hCsp
  refine ⟨fun x => ?_, fun w hw F hF σ hσ => ?_⟩
  · exact (tsSpatial_row p.1 E hβ0 ν₀ hroot hy hu0 hu16 hua hlam hθ0 haS hbS haθ hfar d hθ hdP
      hrow x).trans hC1
  · have h := tsSpatial_conj p.1 E hβ0 ν₀ hroot hu0 hua hθ0 haS hbS (haθ.trans hlam1)
      (haθ.trans_eq hlam) d hθ hdC hw (hFam F hF) hσ
    exact fun v => (h v).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) hC2 2) (Finset.sum_nonneg fun _ _ => sq_nonneg _))

end Anderson2D.PathWarm
