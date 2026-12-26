module

public import AndersonEdge.Cuts.Commutator
public import AndersonEdge.Decay.Crossing
public import AndersonEdge.Period.Test

/-!
# The lower bound of the form on a set of sites

§68.2 [ss:lower:2]: the bound `K_Q ≥ -W`, from the weight of §10 [two-cuts], as a condition on the
field.
-/

@[expose] public section

open MeasureTheory Matrix

noncomputable section

namespace AndersonEdge

variable {l : ℕ} [NeZero l]

/-- `K + W ≥ 0` as a form on the vectors supported in `Q`, the bound `K_Q ≥ -W` of
§68.2 [ss:lower:2]. -/
def FormGE (K : Matrix (Site l) (Site l) ℂ) (W : ℝ) (Q : Finset (Site l)) : Prop :=
  ∀ w : Site l → ℂ, (∀ x ∉ Q, w x = 0) →
    -W * ∑ x, ‖w x‖ ^ 2 ≤ (∑ x, star (w x) * (K *ᵥ w) x).re

/-- The lower bound of the form passes to smaller sets and to larger constants. -/
theorem FormGE.mono {K : Matrix (Site l) (Site l) ℂ} {W W' : ℝ} {Q Q' : Finset (Site l)}
    (h : FormGE K W Q) (hW : W ≤ W') (hQ : Q' ⊆ Q) : FormGE K W' Q' := by
  intro w hw
  have h1 := h w fun x hx => hw x fun hx' => hx (hQ hx')
  have h2 : 0 ≤ ∑ x, ‖w x‖ ^ 2 := by positivity
  nlinarith

open scoped ComplexOrder in
/-- A lower bound of the eigenvalues bounds the form of a self-adjoint matrix from below, used in
§68.2 [ss:lower:2]. -/
private theorem form_le_of_eigenvalues {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) {c : ℝ} (h : ∀ i, c ≤ hA.eigenvalues i)
    (v : n → ℂ) : c * ∑ i, ‖v i‖ ^ 2 ≤ (∑ i, star (v i) * (A *ᵥ v) i).re := by
  have hB : (A - (c : ℂ) • (1 : Matrix n n ℂ)).PosSemidef := by
    have hD : (diagonal fun i => ((hA.eigenvalues i - c : ℝ) : ℂ)).PosSemidef :=
      posSemidef_diagonal_iff.2 fun i => Complex.zero_le_real.2 (sub_nonneg.2 (h i))
    have e : A - (c : ℂ) • (1 : Matrix n n ℂ) =
        Unitary.conjStarAlgAut ℂ (Matrix n n ℂ) hA.eigenvectorUnitary
          (diagonal fun i => ((hA.eigenvalues i - c : ℝ) : ℂ)) := by
      have e1 : (diagonal fun i => ((hA.eigenvalues i - c : ℝ) : ℂ)) =
          diagonal (RCLike.ofReal ∘ hA.eigenvalues) - (c : ℂ) • (1 : Matrix n n ℂ) := by
        rw [smul_one_eq_diagonal, diagonal_sub]
        congr 1
        funext i
        exact Complex.ofReal_sub _ _
      rw [e1, map_sub, map_smul, map_one, ← hA.spectral_theorem]
    rw [e, Unitary.conjStarAlgAut_apply]
    exact hD.mul_mul_conjTranspose_same _
  have h1 := hB.re_dotProduct_nonneg v
  have h2 : star v ⬝ᵥ v = ((∑ i, ‖v i‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Pi.star_apply, Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
  rw [sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul, h2, smul_eq_mul,
    ← Complex.ofReal_mul, RCLike.re_to_complex, Complex.sub_re, Complex.ofReal_re] at h1
  exact sub_nonneg.1 h1

/-- The weight of §10 [two-cuts] of a set gives the lower bound of the form on it. -/
theorem formGE_boxWeight (sg lam κ E : ℝ) (Q : Finset (Site l)) (V : Site l → ℝ) :
    FormGE (torusK sg lam κ E V) (boxWeight sg lam κ E Q V) Q := by
  intro w hw
  have hA := compress_isHermitian (torusK_isHermitian sg lam κ E V) Q
  have hev : ∀ i, 1 - boxWeight sg lam κ E Q V ≤ hA.eigenvalues i := (opWeight_spec hA).2.2.1
  have hsum : ∀ {M : Type} [AddCommMonoid M] (f : Site l → M), (∀ x ∉ Q, f x = 0) →
      ∑ x, f x = ∑ i : Q, f i := by
    intro M _ f hf
    rw [Finset.sum_coe_sort Q f]
    exact (Finset.sum_subset (Finset.subset_univ Q) fun x _ hx => hf x hx).symm
  have hmul : ∀ i : Q, (torusK sg lam κ E V *ᵥ w) i =
      (compress (torusK sg lam κ E V) Q *ᵥ fun j : Q => w j) i := by
    intro i
    exact hsum (fun y => torusK sg lam κ E V i y * w y) fun y hy => by rw [hw y hy, mul_zero]
  have h1 : ∑ x, ‖w x‖ ^ 2 = ∑ i : Q, ‖w i‖ ^ 2 :=
    hsum (fun x => ‖w x‖ ^ 2) fun x hx => by rw [hw x hx, norm_zero, zero_pow two_ne_zero]
  have h2 : ∑ x, star (w x) * (torusK sg lam κ E V *ᵥ w) x =
      ∑ i : Q, star (w i) * (compress (torusK sg lam κ E V) Q *ᵥ fun j : Q => w j) i := by
    rw [hsum (fun x => star (w x) * (torusK sg lam κ E V *ᵥ w) x) fun x hx => by
      rw [hw x hx, star_zero, zero_mul]]
    exact Finset.sum_congr rfl fun i _ => by rw [hmul]
  have h3 := form_le_of_eigenvalues hA hev fun j : Q => w j
  have h4 : 0 ≤ ∑ i : Q, ‖w i‖ ^ 2 := by positivity
  rw [h1, h2]
  linarith

/-- The fields with a given lower bound of the form on `Q` are a closed set. -/
theorem formGE_isClosed (sg lam κ E W : ℝ) (Q : Finset (Site l)) :
    IsClosed {V : Site l → ℝ | FormGE (torusK sg lam κ E V) W Q} := by
  have hK : Continuous fun V : Site l → ℝ => torusK sg lam κ E V := by
    have hD : Continuous fun V : Site l → ℝ =>
        diagonal fun x : Site l => ((lam * V x : ℝ) : ℂ) :=
      Continuous.matrix_diagonal (continuous_pi fun x =>
        Complex.continuous_ofReal.comp ((continuous_apply x).const_mul _))
    exact (continuous_const.sub (continuous_const.add hD)).const_smul (κ : ℂ)
  have hs : {V : Site l → ℝ | FormGE (torusK sg lam κ E V) W Q} =
      ⋂ (w : Site l → ℂ) (_ : ∀ x ∉ Q, w x = 0), {V : Site l → ℝ |
        -W * ∑ x, ‖w x‖ ^ 2 ≤ (∑ x, star (w x) * (torusK sg lam κ E V *ᵥ w) x).re} := by
    ext V
    simp only [FormGE, Set.mem_iInter, Set.mem_ofPred_eq]
  rw [hs]
  refine isClosed_iInter fun w => isClosed_iInter fun _ => isClosed_le continuous_const ?_
  exact Complex.continuous_re.comp (continuous_finsetSum _ fun x _ =>
    continuous_const.mul ((continuous_apply x).comp (hK.matrix_mulVec continuous_const)))

end AndersonEdge
