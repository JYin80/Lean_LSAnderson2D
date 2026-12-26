module

public import AndersonEdge.Across.Square
public import AndersonEdge.Plane.Transfer

/-!
# The marked event and the marked mass

§68.4 [ss:lower:4]: the event `b = 1`, its measurability, and the mass on the unit square with this
mark, which is a function of the field and the state on finitely many sites.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal

noncomputable section

namespace AndersonEdge

/-- The mark `b = 1` of §68.4 [ss:lower:4] for the field on the host: moving the common variable of
`D` by at most one unit meets the complement of `𝒢` in a set of length at least `δ = e^{-2T}`. -/
def MarkBad (lam v T : ℝ) {n : ℕ} [NeZero n] (U : Site n → ℝ) : Prop :=
  ENNReal.ofReal (Real.exp (-(2 * T))) ≤
    volume {s : ℝ | |s| ≤ 1 ∧ ¬FineGood lam v T (shiftMid (midBall lam n) s U)}

/-- Where `b = 0`, some small change of the common variable of `D` makes the field good,
§68.4 [ss:lower:4]. -/
theorem exists_good_of_not_markBad {lam v T : ℝ} (hT : 0 ≤ T) {n : ℕ} [NeZero n] {U : Site n → ℝ}
    (h : ¬MarkBad lam v T U) :
    ∃ s : ℝ, |s| ≤ Real.exp (-(2 * T)) ∧ FineGood lam v T (shiftMid (midBall lam n) s U) := by
  by_contra hc
  push Not at hc
  refine h ?_
  have h1 : Set.Icc (-Real.exp (-(2 * T))) (Real.exp (-(2 * T))) ⊆
      {s : ℝ | |s| ≤ 1 ∧ ¬FineGood lam v T (shiftMid (midBall lam n) s U)} := by
    intro s hs
    have h2 := abs_le.2 hs
    exact ⟨h2.trans (Real.exp_le_one_iff.2 (by linarith)), hc s h2⟩
  refine le_trans ?_ (measure_mono h1)
  rw [Real.volume_Icc]
  refine ENNReal.ofReal_le_ofReal ?_
  linarith [Real.exp_pos (-(2 * T))]

/-- The mark `b` is Borel: the good event is closed, and the length of its complement along a line
is measurable by Fubini, §68.4 [ss:lower:4]. -/
theorem markBad_measurableSet (lam v T : ℝ) (n : ℕ) [NeZero n] :
    MeasurableSet {U : Site n → ℝ | MarkBad lam v T U} := by
  have hshift : Continuous fun p : (Site n → ℝ) × ℝ => shiftMid (midBall lam n) p.2 p.1 := by
    refine continuous_pi fun y => ?_
    unfold shiftMid
    split_ifs <;> fun_prop
  have hS : MeasurableSet {p : (Site n → ℝ) × ℝ |
      |p.2| ≤ 1 ∧ ¬FineGood lam v T (shiftMid (midBall lam n) p.2 p.1)} :=
    (isClosed_le continuous_snd.abs continuous_const).measurableSet.inter
      ((fineGood_isClosed lam v T).preimage hshift).measurableSet.compl
  exact measurableSet_le measurable_const (measurable_measure_prodMk_left (ν := volume) hS)

open Classical in
/-- The mass on the unit square `X` with the mark `b`, for a field and a function on the plane,
§68.4 [ss:lower:4]. -/
def markMass (lam v T : ℝ) (n : ℕ) [NeZero n] (ω : Plane → ℝ) (ψ : Plane → ℂ) : ℝ≥0∞ :=
  if MarkBad lam v T (hostField n ω) then ∑ x ∈ cbox (unitRadius lam), ‖ψ x‖ₑ ^ 2 else 0

/-- The representative of a site of the host lies in the square of radius `n` about the origin. -/
private theorem markSet_rep_mem {n : ℕ} [NeZero n] (z : Site n) : states_rep z ∈ cbox n := by
  have h1 := ZMod.natAbs_valMinAbs_le z.1
  have h2 := ZMod.natAbs_valMinAbs_le z.2
  simp only [cbox, square, states_rep, Finset.mem_product, Finset.mem_Ico]
  omega

/-- The squares about the origin increase with the radius. -/
private theorem markSet_cbox_mono {r R : ℕ} (h : r ≤ R) : cbox r ⊆ cbox R := by
  intro x hx
  simp only [cbox, square, Finset.mem_product, Finset.mem_Ico] at hx ⊢
  omega

/-- The marked mass is a local mark in the sense of §6.1 [ext:5.1]: `b` does not depend on the
state and the mass is continuous in it. -/
theorem markMass_local (lam v T sg : ℝ) (n : ℕ) [NeZero n] (hn : 2 * unitRadius lam + 1 ≤ n) :
    LocalMark (cbox n) fun ω ψ => markMass lam v T n (fun x => sg * ω x) ψ := by
  classical
  have hsub : cbox (unitRadius lam) ⊆ cbox n := markSet_cbox_mono (by omega)
  refine ⟨?_, fun ω ω' ψ ψ' hω hψ => ?_, fun ω => ?_, fun ω c ψ => ?_, ⟨1, fun ω ψ => ?_⟩⟩
  · have hhost : Measurable fun p : (Plane → ℝ) × (Plane → ℂ) =>
        hostField n (fun x => sg * p.1 x) := by
      refine Measurable.of_eval fun z => ?_
      unfold hostField
      fun_prop
    exact Measurable.ite (hhost (markBad_measurableSet lam v T n))
      (Finset.measurable_sum _ fun x _ => by fun_prop) measurable_const
  · have hhost : hostField n (fun x => sg * ω x) = hostField n (fun x => sg * ω' x) := by
      funext z
      exact congrArg (sg * ·) (hω _ (markSet_rep_mem z))
    have hmass : ∑ x ∈ cbox (unitRadius lam), ‖ψ x‖ₑ ^ 2 =
        ∑ x ∈ cbox (unitRadius lam), ‖ψ' x‖ₑ ^ 2 :=
      Finset.sum_congr rfl fun x hx => by rw [hψ x (hsub hx)]
    simp only [markMass, hhost, hmass]
  · refine Continuous.lowerSemicontinuous ?_
    unfold markMass
    split_ifs
    · exact continuous_finsetSum _ fun x _ =>
        (ENNReal.continuous_pow 2).comp (continuous_apply x).eNorm
    · exact continuous_const
  · simp only [markMass]
    split_ifs
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Pi.smul_apply, eNorm_smul, mul_pow, ENNReal.ofReal_pow (norm_nonneg c), ofReal_norm]
    · rw [mul_zero]
  · rw [ENNReal.coe_one, one_mul]
    simp only [markMass]
    split_ifs
    · exact Finset.sum_le_sum_of_subset hsub
    · exact zero_le

end AndersonEdge
