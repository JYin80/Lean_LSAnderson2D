module

public import AndersonEdge.Lift.Map
public import AndersonEdge.Lift.Scale

/-!
# The event of the comparison

§23.2 [sub:warm-lift-2]: the three lines of (23.4) [eq:G43] and the event, which depends on the two
endpoint potentials only.
-/

@[expose] public section

open Matrix MeasureTheory
open Anderson2D Anderson2D.Flow Anderson2D.Spatial

noncomputable section

namespace AndersonEdge

variable {l l' : ℕ} [NeZero l] [NeZero l']

/-- The three lines of (23.4) [eq:G43] for two kernels with the accuracy `ε` and the constant `c`:
the diagonal, the imaginary parts of all entries, and the entries at scaled distance above
`10δ^{1/8}`. -/
structure EntryClose (h δ ε c : ℝ) (a₀ : ZMod l → ZMod l') (G : Matrix (Site l) (Site l) ℂ)
    (G' : Matrix (Site l') (Site l') ℂ) : Prop where
  /-- The diagonal, with the constant `c`. -/
  diag : ∀ x, ‖G x x - G' (fibreSite a₀ x) (fibreSite a₀ x) - (c : ℂ)‖ ≤ ε
  /-- The imaginary parts of all entries. -/
  im : ∀ x y, |(G x y).im - (G' (fibreSite a₀ x) (fibreSite a₀ y)).im| ≤ ε
  /-- The entries at scaled distance above `10δ^{1/8}`. -/
  off : ∀ x y, 10 * δ ^ (1 / 8 : ℝ) < h * torusDist x y →
    ‖G x y - G' (fibreSite a₀ x) (fibreSite a₀ y)‖ ≤ ε

/-- The event of (23.4) [eq:G43] at the height `Hh²`, with accuracy `u^{−D}`: the two pencils have
the scalars `a` and `a'`; the rough form bounds (22.3) [eq:G29] of the two potentials are
included. -/
structure LiftClose (u h h' δ D H c a a' : ℝ) (a₀ : ZMod l → ZMod l') (X : Site l → ℝ)
    (X' : Site l' → ℝ) : Prop where
  /-- The form bound of the physical potential. -/
  form : PotForm (u ^ 6 * h ^ 2) X
  /-- The form bound of the primed potential. -/
  form' : PotForm (u ^ 6 * h' ^ 2) X'
  /-- The three lines of (23.4) [eq:G43]. -/
  entries : EntryClose h δ (u ^ (-D)) c a₀ (unitG 4 (stdHt h H a) X) (unitG 4 (stdHt h' H a') X')

/-- The set of potentials with the form bound (22.3) [eq:G29] is closed. -/
private lemma close_form_closed {l : ℕ} [NeZero l] (κ : ℝ) :
    IsClosed {Z : Site l → ℝ | PotForm κ Z} := by
  simp only [PotForm, Set.ofPred_forall]
  exact isClosed_iInter fun f => isClosed_le (by fun_prop) continuous_const

/-- The resolvent of (23.4) [eq:G43] at a positive height is continuous in the potential. -/
private lemma close_unitG_continuous {l : ℕ} [NeZero l] {h H a : ℝ} (hh : 0 < h) (hH : 0 < H) :
    Continuous fun Z : Site l → ℝ => unitG 4 (stdHt h H a) Z := by
  have hherm : ∀ Z : Site l → ℝ, (respHam Z).IsHermitian := fun Z =>
    hopping_isHermitian.add
      (isHermitian_diagonal_of_self_adjoint _ (funext fun x => Complex.conj_ofReal (Z x)))
  have hdet : ∀ Z : Site l → ℝ, (fieldPencil (respHam Z) 4 1 (stdHt h H a)).det ≠ 0 := fun Z =>
    root_det_ne_zero (hherm Z) one_pos fun x => by
      have e : (stdHt h H a x).im = h ^ 2 * H := by
        simp only [stdHt, Complex.im_ofReal_mul, Complex.sub_im, Complex.mul_I_im,
          Complex.ofReal_re, Complex.ofReal_im, sub_zero]
      rw [e]
      positivity
  have hM : Continuous fun Z : Site l → ℝ => fieldPencil (respHam Z) 4 1 (stdHt h H a) := by
    unfold fieldPencil respHam
    fun_prop
  refine continuous_iff_continuousAt.2 fun Z => ?_
  have hinv : ContinuousAt Ring.inverse (fieldPencil (respHam Z) 4 1 (stdHt h H a)).det := by
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ (by simpa using hdet Z)
  exact (continuousAt_matrix_inv _ hinv).comp (f := fun Z : Site l → ℝ =>
    fieldPencil (respHam Z) 4 1 (stdHt h H a)) hM.continuousAt

/-- The event (23.4) [eq:G43] is measurable in the pair of potentials. -/
theorem liftClose_measurable {l l' : ℕ} [NeZero l] [NeZero l'] {u h h' δ D H c a a' : ℝ}
    (hh : 0 < h) (hh' : 0 < h') (hH : 0 < H) (a₀ : ZMod l → ZMod l') :
    MeasurableSet {q : (Site l → ℝ) × (Site l' → ℝ) |
      LiftClose u h h' δ D H c a a' a₀ q.1 q.2} := by
  have hG : ∀ x y, Continuous fun q : (Site l → ℝ) × (Site l' → ℝ) =>
      unitG 4 (stdHt h H a) q.1 x y := fun x y =>
    ((close_unitG_continuous hh hH).comp continuous_fst).matrix_elem x y
  have hG' : ∀ x y, Continuous fun q : (Site l → ℝ) × (Site l' → ℝ) =>
      unitG 4 (stdHt h' H a') q.2 x y := fun x y =>
    ((close_unitG_continuous hh' hH).comp continuous_snd).matrix_elem x y
  have e : {q : (Site l → ℝ) × (Site l' → ℝ) | LiftClose u h h' δ D H c a a' a₀ q.1 q.2} =
      {q | PotForm (u ^ 6 * h ^ 2) q.1} ∩ {q | PotForm (u ^ 6 * h' ^ 2) q.2} ∩
      (⋂ x, {q | ‖unitG 4 (stdHt h H a) q.1 x x -
        unitG 4 (stdHt h' H a') q.2 (fibreSite a₀ x) (fibreSite a₀ x) - (c : ℂ)‖ ≤ u ^ (-D)}) ∩
      (⋂ (x) (y), {q | |(unitG 4 (stdHt h H a) q.1 x y).im -
        (unitG 4 (stdHt h' H a') q.2 (fibreSite a₀ x) (fibreSite a₀ y)).im| ≤ u ^ (-D)}) ∩
      (⋂ (x) (y) (_ : 10 * δ ^ (1 / 8 : ℝ) < h * torusDist x y),
        {q | ‖unitG 4 (stdHt h H a) q.1 x y -
          unitG 4 (stdHt h' H a') q.2 (fibreSite a₀ x) (fibreSite a₀ y)‖ ≤ u ^ (-D)}) := by
    ext q
    simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    exact ⟨fun C => ⟨⟨⟨⟨C.form, C.form'⟩, C.entries.diag⟩, C.entries.im⟩, C.entries.off⟩,
      fun C => ⟨C.1.1.1.1, C.1.1.1.2, ⟨C.1.1.2, C.1.2, C.2⟩⟩⟩
  rw [e]
  refine IsClosed.measurableSet ((((IsClosed.inter ?_ ?_).inter ?_).inter ?_).inter ?_)
  · exact (close_form_closed _).preimage continuous_fst
  · exact (close_form_closed _).preimage continuous_snd
  · exact isClosed_iInter fun x =>
      isClosed_le (((hG _ _).sub (hG' _ _)).sub continuous_const).norm continuous_const
  · exact isClosed_iInter fun x => isClosed_iInter fun y =>
      isClosed_le ((Complex.continuous_im.comp (hG _ _)).sub
        (Complex.continuous_im.comp (hG' _ _))).abs continuous_const
  · exact isClosed_iInter fun x => isClosed_iInter fun y => isClosed_iInter fun _ =>
      isClosed_le ((hG _ _).sub (hG' _ _)).norm continuous_const

end AndersonEdge
