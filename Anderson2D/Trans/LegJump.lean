module

public import Anderson2D.Trans.LegCompare
public import Anderson2D.Trans.SegGap

/-!
# The state after a return

The entry logarithm of the restored state at a return, its locality and its comparison with the
incoming trace, from the hypotheses of the transfer, §10.2 and §34.4.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory Filter Topology
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Return Anderson2D.Unif
open Anderson2D.Probe Anderson2D.Resp Anderson2D.Growth
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace Anderson2D.Trans

variable {l : ℕ} [NeZero l]

/-- The Ward identity of §4 for a pencil with field `Im ν ≥ y₀`, not assumed to be a root. -/
private theorem legJump_ward {H : Matrix (Site l) (Site l) ℂ} (hH : RealSym H) {E β y₀ : ℝ}
    (hβ : 0 < β) (hy₀ : 0 < y₀) {ν : Site l → ℂ} (hν : ∀ x, y₀ ≤ (ν x).im) (z : Site l) :
    β * y₀ * ∑ w, ‖(fieldPencil H E β ν)⁻¹ w z‖ ^ 2 ≤ ‖(fieldPencil H E β ν)⁻¹ z z‖ := by
  have hdet := isUnit_iff_ne_zero.2 (root_det_ne_zero (E := E) hH.1 hβ
    fun x => hy₀.trans_le (hν x))
  obtain ⟨v, hv⟩ : ∃ v, v = (fieldPencil H E β ν)⁻¹ *ᵥ Pi.single z 1 := ⟨_, rfl⟩
  have hve : ∀ w, v w = (fieldPencil H E β ν)⁻¹ w z := fun w => by
    rw [hv, mulVec_single_one]; rfl
  have hP : fieldPencil H E β ν *ᵥ v = Pi.single z 1 := by
    rw [hv, mulVec_mulVec, mul_nonsing_inv _ hdet, one_mulVec]
  rw [root_pencil_eq, sub_mulVec] at hP
  have him := congrArg (fun t => (star v ⬝ᵥ t).im) hP
  have hHv : (star v ⬝ᵥ H *ᵥ v).im = 0 := Matrix.IsHermitian.im_star_dotProduct_mulVec_self hH.1 v
  have hdv : (star v ⬝ᵥ (diagonal (fun z => (E : ℂ) + (β : ℂ) * ν z) *ᵥ v)).im =
      ∑ i, β * (ν i).im * ‖v i‖ ^ 2 := by
    simp only [dotProduct, mulVec_diagonal, Complex.im_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Complex.normSq_eq_norm_sq]
    simp [Complex.mul_im, Complex.mul_re, Complex.normSq_apply]
    ring
  simp only [dotProduct_sub, Complex.sub_im, hHv, hdv, dotProduct_single_one] at him
  have h1 : (star v z).im = -(v z).im := by simp
  rw [h1, zero_sub, neg_inj] at him
  calc β * y₀ * ∑ w, ‖(fieldPencil H E β ν)⁻¹ w z‖ ^ 2 = ∑ w, β * y₀ * ‖v w‖ ^ 2 := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun w _ => by rw [hve]
    _ ≤ ∑ w, β * (ν w).im * ‖v w‖ ^ 2 := Finset.sum_le_sum fun w _ => by
        have := hν w; gcongr
    _ = (v z).im := him
    _ ≤ ‖v z‖ := (le_abs_self _).trans (Complex.abs_im_le_norm _)
    _ = _ := by rw [hve]

/-- The entries of the inverse with the patch of one cell, on the rows of the support, from the
inverse tests at the site of the row. -/
private theorem legJump_patch {H : Matrix (Site l) (Site l) ℂ} (hH : RealSym H) {E : ℝ}
    {d : RespData l} (hβ : 0 < d.β) (hroot : IsPositiveRoot H E d.β d.ν)
    (hG : d.G = (fieldPencil H E d.β d.ν)⁻¹) {Δ : Matrix (Site l) (Site l) ℂ} {S : Finset (Site l)}
    {Kp tHi tLo Z : ℝ} (hKp : 1 ≤ Kp) (hΔ : IsPatch Δ S Kp) {u : Site l} (htH : 0 ≤ tHi)
    (hT : InverseTests d Δ S u tHi tLo) (hZ : ∀ x z, ‖d.G x z‖ ≤ Z) (v : Site l) :
    ‖gB d Δ u v‖ ≤ Z + Kp ^ 3 * tHi * Z := by
  classical
  obtain ⟨h0, hrs, t, ht0, htop, hSt⟩ := hΔ
  have hZ0 : 0 ≤ Z := (norm_nonneg _).trans (hZ u v)
  have hdet : IsUnit (fieldPencil H E d.β d.ν).det := hroot.1
  have hdet' : IsUnit (fieldPencil (H + Δ) E d.β d.ν).det := isUnit_iff_ne_zero.2
    (root_det_ne_zero (transferSquares_rs_add hH hrs).1 hβ hroot.2.2)
  have hY := rootCorrect_gB_eq hdet hG Δ
  have hpe : fieldPencil (H + Δ) E d.β d.ν = fieldPencil H E d.β d.ν + Δ := by
    unfold fieldPencil; abel
  have hres : gB d Δ = d.G - gB d Δ * Δ * d.G := by
    have h1 : gB d Δ * (fieldPencil H E d.β d.ν + Δ) = 1 := by
      rw [hY, ← hpe]; exact nonsing_inv_mul _ hdet'
    have h2 : (gB d Δ * (fieldPencil H E d.β d.ν + Δ)) * d.G = d.G := by rw [h1, one_mul]
    rw [mul_add, add_mul, hG, mul_assoc, mul_nonsing_inv _ hdet, mul_one] at h2
    rw [hG]
    exact eq_sub_of_add_eq h2
  have hent : ∀ a ∈ S, ‖gB d Δ u a‖ ≤ tHi := fun a ha => by
    have h1 := rootCorrect_entry hT.1 htH u a
    rwa [projOn, mul_diagonal, diagonal_mul, ite_eq_left (Finset.mem_insert_self u S),
      ite_eq_left (Finset.mem_insert_of_mem ha), one_mul, mul_one] at h1
  have hsum : (gB d Δ * Δ * d.G) u v = ∑ b ∈ S, ∑ a ∈ S, gB d Δ u a * Δ a b * d.G b v := by
    rw [Matrix.mul_apply]
    symm
    refine (Finset.sum_subset (Finset.subset_univ S) fun b _ hb => ?_).trans
      (Finset.sum_congr rfl fun b _ => ?_)
    · exact Finset.sum_eq_zero fun a _ => by rw [h0 a b (Or.inr hb), mul_zero, zero_mul]
    · rw [Matrix.mul_apply, Finset.sum_mul]
      exact Finset.sum_subset (Finset.subset_univ S) fun a _ ha => by
        rw [h0 a b (Or.inl ha), mul_zero, zero_mul]
  have hSK : (S.card : ℝ) ≤ Kp := by linarith
  have hS0 : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
  have htK : t ≤ Kp := by linarith
  rw [hres, Matrix.sub_apply, hsum]
  refine (norm_sub_le _ _).trans (add_le_add (hZ u v) ?_)
  calc ‖∑ b ∈ S, ∑ a ∈ S, gB d Δ u a * Δ a b * d.G b v‖
      ≤ ∑ b ∈ S, ∑ a ∈ S, tHi * Kp * Z := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => (norm_sum_le _ _).trans
          (Finset.sum_le_sum fun a ha => ?_))
        rw [norm_mul, norm_mul]
        exact mul_le_mul (mul_le_mul (hent a ha) ((rootCorrect_entry htop ht0 a b).trans htK)
          (norm_nonneg _) htH) (hZ b v) (norm_nonneg _) (by positivity)
    _ = (S.card : ℝ) * S.card * (tHi * Kp * Z) := by
        rw [Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]; ring
    _ ≤ Kp * Kp * (tHi * Kp * Z) :=
        mul_le_mul_of_nonneg_right (mul_le_mul hSK hSK hS0 (by linarith)) (by positivity)
    _ = _ := by ring

/-- (10.26) after a return: under the hypotheses of the transfer the entries of the restored state
are at most `e^{22τT}`. -/
theorem legJump_log {τ α Cpol cvol Clog : ℝ} (hτ : 0 < τ) (hτ1 : τ ≤ 1 / 1000)
    (hα : 0 < α) (hατ : α ≤ τ / 100) (hCpol : 0 < Cpol) (hcvol : cvol ≤ 1)
    (hC1 : Cpol / α ≤ Clog) (hC2 : 200 / τ ≤ Clog) {H Δall : Matrix (Site l) (Site l) ℂ}
    {E : ℝ} {d : RespData l} {cg : Spatial.CellGrid l}
    {Δc : Fin cg.k₁ × Fin cg.k₂ → Matrix (Site l) (Site l) ℂ}
    {Sc : Fin cg.k₁ × Fin cg.k₂ → Finset (Site l)} {κm κp clo chi : ℝ} {k : ℕ} {S : ℕ → ℝ}
    {q Hn An b T κ : ℝ} (hm1 : 1 ≤ d.m) (hT : Clog * Real.log (Real.exp 1 * d.m) ≤ T)
    (hvol : pVol l ≤ cvol * d.m)
    (hTH : TransferHyp H E d cg Δall Δc Sc κm κp clo chi k S q Hn An b τ α T (d.m ^ Cpol) κ)
    {ν' : Site l → ℂ} (hν' : IsPositiveRoot (H + Δall) E d.β ν')
    (h7 : ∀ x, ‖ν' x‖ + 1 / (ν' x).im ≤ Real.exp (7 * τ * T)) :
    LogCapLe (restored H Δall E d ν') (22 * τ * T) := by
  have hC2' : 71 / (100 * τ) ≤ Clog := by
    refine le_trans ?_ hC2
    rw [div_le_div_iff₀ (by positivity) hτ]
    nlinarith
  have hcells := transferCells_restored hτ hτ1 hα hατ hCpol hcvol hC1 hC2' hm1 hT hvol hTH
  obtain ⟨hHs, hroot, hG, hm0, hβT, -, -, ⟨-, hcap, -, -⟩, hAs, -, -, hpatch, -, htest⟩ := hTH
  have hβ : 0 < d.β := by rw [hβT]; positivity
  have hlogm : 0 ≤ Real.log d.m := Real.log_nonneg hm1
  have hle : Real.log (Real.exp 1 * d.m) = 1 + Real.log d.m := by
    rw [Real.log_mul (Real.exp_pos 1).ne' hm0.ne', Real.log_exp]
  rw [hle] at hT
  have hCpos : 0 < Clog := lt_of_lt_of_le (by positivity) hC2
  have hTC : Clog ≤ T := by nlinarith
  have hx : 200 ≤ τ * T := by
    have h1 := (div_le_iff₀ hτ).1 (hC2.trans hTC)
    linarith
  have hT0 : 0 < T := by linarith
  have hαx : α * T ≤ τ * T / 100 := by nlinarith
  have hαT : 0 < α * T := by positivity
  set K := d.m ^ Cpol with hK
  have hK1 : 1 ≤ K := Real.one_le_rpow hm1 hCpol.le
  have hKα : K ≤ Real.exp (α * T) := by
    rw [hK, Real.rpow_def_of_pos hm0]
    refine Real.exp_le_exp.2 ?_
    have hCα : Cpol ≤ α * Clog := by rw [div_le_iff₀ hα] at hC1; linarith
    nlinarith [mul_pos hα hCpos]
  have hy : ∀ x, 0 < (d.ν x).im := hroot.2.2
  have hGZ : ∀ x z, ‖d.G x z‖ ≤ Real.exp (α * T) := fun x z => by
    have h1 := hcap x x z
    have h2 : 0 ≤ 1 / d.y x := (one_div_pos.2 (hy x)).le
    linarith [norm_nonneg (d.ν x)]
  have hνZ : ∀ x, ‖d.ν x‖ ≤ Real.exp (α * T) := fun x => by
    have h1 := hcap x x x
    have h2 : 0 ≤ 1 / d.y x := (one_div_pos.2 (hy x)).le
    linarith [norm_nonneg (d.G x x)]
  have hinv : ∀ {y e : ℝ}, 0 < y → 1 / y ≤ Real.exp e → Real.exp (-e) ≤ y := fun hy0 h => by
    rw [Real.exp_neg, ← one_div, div_le_iff₀ (Real.exp_pos _)]
    rw [div_le_iff₀ hy0] at h
    linarith
  have hyZ : ∀ x, Real.exp (-(α * T)) ≤ (d.ν x).im := fun x => hinv (hy x) (by
    have h1 := hcap x x x
    have h2 : 1 / (d.ν x).im = 1 / d.y x := rfl
    linarith [norm_nonneg (d.G x x), norm_nonneg (d.ν x)])
  have hy' : ∀ x, Real.exp (-(7 * τ * T)) ≤ (ν' x).im := fun x => hinv (hν'.2.2 x) (by
    linarith [h7 x, norm_nonneg (ν' x)])
  have hν7 : ∀ x, ‖ν' x‖ ≤ Real.exp (7 * τ * T) := fun x => by
    linarith [h7 x, (one_div_pos.2 (hν'.2.2 x)).le]
  have hHΔ := transferSquares_rs_add hHs hAs
  have hdet : IsUnit (fieldPencil (H + Δall) E d.β d.ν).det :=
    isUnit_iff_ne_zero.2 (root_det_ne_zero hHΔ.1 hβ hy)
  have hYe := rootCorrect_gB_eq hroot.1 hG Δall
  -- the inverse for the entire restored sum at the field `ν` of `d`
  have hB : ∀ u v, ‖gB d Δall u v‖ ≤ Real.exp (6 * τ * T) := fun u v => by
    have h1 := hcells (cg.cell u) u (Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩) v
    have h2 := legJump_patch hHs hβ hroot hG hK1 (hpatch (cg.cell u)).1 (Real.exp_pos _).le
      (htest u).2 hGZ v
    have h3 : Real.exp (-Real.exp (2 * T)) ≤ 1 := Real.exp_le_one_iff.2 (by
      have := Real.exp_pos (2 * T); linarith)
    have h4 : K ^ 3 * Real.exp (5 * τ * T) * Real.exp (α * T) ≤
        Real.exp (5 * τ * T + 4 * (α * T)) := by
      calc _ ≤ Real.exp (α * T) ^ 3 * Real.exp (5 * τ * T) * Real.exp (α * T) := by gcongr
        _ = _ := by
          rw [← Real.exp_natCast_mul, ← Real.exp_add, ← Real.exp_add]; congr 1; push_cast; ring
    have h5 : Real.exp (α * T) ≤ Real.exp (5 * τ * T + 4 * (α * T)) :=
      Real.exp_le_exp.2 (by nlinarith)
    have h6 : (1 : ℝ) ≤ Real.exp (5 * τ * T + 4 * (α * T)) :=
      Real.one_le_exp (by nlinarith)
    have h7 : 3 * Real.exp (5 * τ * T + 4 * (α * T)) ≤ Real.exp (6 * τ * T) := by
      have e3 : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
      calc _ ≤ Real.exp 2 * Real.exp (5 * τ * T + 4 * (α * T)) := by gcongr
        _ = Real.exp (2 + (5 * τ * T + 4 * (α * T))) := (Real.exp_add _ _).symm
        _ ≤ _ := Real.exp_le_exp.2 (by linarith)
    have h8 : ‖gB d Δall u v‖ ≤ ‖gB d (Δc (cg.cell u)) u v‖ +
        ‖gB d Δall u v - gB d (Δc (cg.cell u)) u v‖ := by
      have := norm_add_le (gB d (Δc (cg.cell u)) u v)
        (gB d Δall u v - gB d (Δc (cg.cell u)) u v)
      rwa [add_sub_cancel] at this
    linarith
  -- the change of the field
  set G' := (fieldPencil (H + Δall) E d.β ν')⁻¹ with hG'
  have hdiff : G' = gB d Δall + G' * ((d.β : ℂ) • diagonal fun x => ν' x - d.ν x) * gB d Δall := by
    have hp : fieldPencil (H + Δall) E d.β d.ν = fieldPencil (H + Δall) E d.β ν' +
        (d.β : ℂ) • diagonal fun x => ν' x - d.ν x := by
      have := rootCorrect_pencil_shift (H + Δall) E d.β d.ν (fun x => ν' x - d.ν x)
      simp only [add_sub_cancel] at this
      rw [this]; abel
    have h1 : G' * fieldPencil (H + Δall) E d.β d.ν * gB d Δall = G' := by
      rw [hYe, mul_assoc, mul_nonsing_inv _ hdet, mul_one]
    rw [hp, mul_add, hG', nonsing_inv_mul _ hν'.1, add_mul, one_mul] at h1
    exact h1.symm
  have hW1 : ∀ x, d.β * ∑ w, ‖G' x w‖ ^ 2 ≤ Real.exp (14 * τ * T) := fun x => by
    have h1 := legJump_ward (E := E) hHΔ hβ (Real.exp_pos (-(7 * τ * T))) hy' x
    have hs : ∀ w, G' w x = G' x w := fun w => by
      have := congrFun (congrFun (transferSquares_G_symm (E := E) (β := d.β) (ν := ν') hHΔ) x) w
      rwa [transpose_apply] at this
    have h2 : ‖G' x x‖ ≤ Real.exp (7 * τ * T) := by rw [hG', ← hν'.2.1 x]; exact hν7 x
    rw [← hG'] at h1
    simp only [hs] at h1
    rw [show 14 * τ * T = 7 * τ * T + 7 * τ * T by ring, Real.exp_add]
    rw [mul_right_comm, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le)
  have hW2 : ∀ z, d.β * ∑ w, ‖gB d Δall w z‖ ^ 2 ≤ Real.exp (14 * τ * T) := fun z => by
    have h1 := legJump_ward (E := E) hHΔ hβ (Real.exp_pos (-(α * T))) hyZ z
    rw [← hYe, mul_right_comm, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)] at h1
    refine h1.trans ((mul_le_mul_of_nonneg_right (hB z z) (Real.exp_pos _).le).trans ?_)
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith)
  have hexp : ∀ a b : ℝ, a ≤ b → Real.exp a ≤ Real.exp b := fun _ _ => Real.exp_le_exp.2
  have h21 : 3 * Real.exp (21 * τ * T) ≤ Real.exp (22 * τ * T) := by
    have e3 : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
    calc _ ≤ Real.exp 2 * Real.exp (21 * τ * T) := by gcongr
      _ = Real.exp (2 + 21 * τ * T) := (Real.exp_add _ _).symm
      _ ≤ _ := hexp _ _ (by linarith)
  have hent : ∀ x z, ‖G' x z‖ ≤ 3 * Real.exp (21 * τ * T) := by
    intro x z
    have e1 : G' x z = gB d Δall x z +
        ∑ w, G' x w * ((d.β : ℂ) * (ν' w - d.ν w)) * gB d Δall w z := by
      conv_lhs => rw [hdiff]
      rw [Matrix.add_apply, Matrix.mul_apply]
      refine congrArg _ (Finset.sum_congr rfl fun w _ => ?_)
      rw [← diagonal_smul, mul_diagonal]
      rfl
    have hs : ∀ w, ‖ν' w - d.ν w‖ ≤ 2 * Real.exp (7 * τ * T) := fun w => by
      have h1 := hexp (α * T) (7 * τ * T) (by linarith)
      linarith [norm_sub_le (ν' w) (d.ν w), hν7 w, hνZ w]
    have h2 : ‖∑ w, G' x w * ((d.β : ℂ) * (ν' w - d.ν w)) * gB d Δall w z‖ ≤
        2 * Real.exp (7 * τ * T) * Real.exp (14 * τ * T) := by
      calc _ ≤ ∑ w, Real.exp (7 * τ * T) * (d.β * ‖G' x w‖ ^ 2 + d.β * ‖gB d Δall w z‖ ^ 2) := by
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun w _ => ?_)
            rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hβ.le]
            have h3 := two_mul_le_add_sq ‖G' x w‖ ‖gB d Δall w z‖
            calc _ = d.β * (‖G' x w‖ * ‖gB d Δall w z‖) * ‖ν' w - d.ν w‖ := by ring
              _ ≤ d.β * (‖G' x w‖ * ‖gB d Δall w z‖) * (2 * Real.exp (7 * τ * T)) := by
                  gcongr; exact hs w
              _ = Real.exp (7 * τ * T) * d.β * (2 * ‖G' x w‖ * ‖gB d Δall w z‖) := by ring
              _ ≤ Real.exp (7 * τ * T) * d.β * (‖G' x w‖ ^ 2 + ‖gB d Δall w z‖ ^ 2) := by gcongr
              _ = _ := by ring
        _ = Real.exp (7 * τ * T) * ((d.β * ∑ w, ‖G' x w‖ ^ 2) +
              d.β * ∑ w, ‖gB d Δall w z‖ ^ 2) := by
            rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
        _ ≤ Real.exp (7 * τ * T) * (Real.exp (14 * τ * T) + Real.exp (14 * τ * T)) := by
            gcongr
            exacts [hW1 x, hW2 z]
        _ = _ := by ring
    have h4 : Real.exp (7 * τ * T) * Real.exp (14 * τ * T) = Real.exp (21 * τ * T) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [e1]
    refine (norm_add_le _ _).trans ?_
    have := hexp (6 * τ * T) (21 * τ * T) (by linarith)
    rw [mul_assoc, h4] at h2
    linarith [hB x z]
  intro x x' z
  refine max_le ?_ (max_le ?_ ((hent x' z).trans h21))
  · linarith [Real.add_one_le_exp (22 * τ * T)]
  · exact (h7 x).trans (hexp _ _ (by linarith))

/-- The conclusions of the transfer (10.9)–(10.12) at a return, with the entry logarithm, the
locality (32.4) [growth:jump] and the comparison (6.2) of the two traces. The constants `C`, `s`,
`A'_k`, `m₀` are fixed before the exponents of the tests. -/
theorem legJump_all (hE : TransferRootStmt) (κm κp clo chi : ℝ) (hκ : 0 < κm ∧ κm ≤ κp)
    (hc : 0 < clo ∧ clo ≤ chi) : ∃ Cj : ℕ → ℝ, (∀ j, 0 < Cj j) ∧
    ∀ (k : ℕ) (S : ℕ → ℝ), 120 ≤ k → Monotone S → (∀ j, 1 ≤ S j) →
    ∀ ρ₀ q Hn Cpol : ℝ, 0 < ρ₀ → 0 ≤ q → q ≤ 1 / 8 → 0 < Hn → 0 < Cpol →
    ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ An : ℝ, 0 < An → ∃ Ak C s m₀ : ℝ, 0 < Ak ∧ 0 < C ∧ 0 < s ∧
    ∀ b τ α : ℝ, 0 < b → b ≤ 1 / 200 → 0 < τ →
      τ ≤ min (b / 200) (1 / (1000 * ((k : ℝ) + 15))) → 0 < α → α ≤ τ / 100 →
    ∀ (l : ℕ) [NeZero l] (H Δall : Matrix (Site l) (Site l) ℂ) (E : ℝ) (d : RespData l)
      (cg : Spatial.CellGrid l) (Δc : Fin cg.k₁ × Fin cg.k₂ → Matrix (Site l) (Site l) ℂ)
      (Sc : Fin cg.k₁ × Fin cg.k₂ → Finset (Site l)) (T κ : ℝ),
      m₀ ≤ d.m → 1 ≤ d.m → C₀ * Real.log (Real.exp 1 * d.m) ≤ α * T →
      T ≤ pVol l / 100 → pVol l ≤ d.m →
      TransferHyp H E d cg Δall Δc Sc κm κp clo chi k S q Hn An b τ α T (d.m ^ Cpol) κ →
      (∀ t : ZMod l, (cg.cx (t + 1)).val = (cg.cx t).val ∨
        (cg.cx (t + 1)).val = ((cg.cx t).val + 1) % cg.k₁) →
      (∀ t : ZMod l, (cg.cy (t + 1)).val = (cg.cy t).val ∨
        (cg.cy (t + 1)).val = ((cg.cy t).val + 1) % cg.k₂) →
      (1 ≤ κ ∨ (κ = 0 ∧ Δall = 0)) → κ / d.m ≤ s →
      ∀ ν' : Site l → ℂ, IsPositiveRoot (H + Δall) E d.β ν' →
        TransferConcl cg d (restored H Δall E d ν') k C (κ / d.m) ρ₀ τ T
          (fun j => Cj j * (1 + S j) ^ (2 * j + 6)) Ak (1 / 10 ^ 12) ∧
        LogCapLe (restored H Δall E d ν') (22 * τ * T) ∧
        JumpLocal d (restored H Δall E d ν') Δall T ∧
        legCompare_jump cg ρ₀ (C * (κ / d.m)) d (restored H Δall E d ν') := by
  obtain ⟨Cj, hCj, h1⟩ := hE κm κp clo chi hκ hc
  refine ⟨Cj, hCj, fun k S hk hS hS1 ρ₀ q Hn Cpol hρ hq hq1 hHn hCp => ?_⟩
  obtain ⟨Ca, hCa, h1⟩ := h1 k S hk hS hS1 ρ₀ q Hn Cpol 1 (1 / 10 ^ 12) hρ hq (by linarith) hHn
    hCp one_pos le_rfl (by norm_num)
  obtain ⟨Cb, -, h2⟩ := trn_segGap κm κp clo chi hκ hc k S hk hS hS1 ρ₀ q Hn Cpol 1 hρ hq
    (by linarith) hHn hCp one_pos le_rfl
  obtain ⟨Cc, -, h3⟩ := trn_jump Cpol hCp
  refine ⟨max (max Ca Cb) (max Cc (max Cpol 2)), hCa.trans ((le_max_left _ _).trans
    (le_max_left _ _)), fun An hAn => ?_⟩
  obtain ⟨Ak, C, s, m₀, hAk, hC, hs, h1⟩ := h1 An hAn
  obtain ⟨s', m₀', hs', h2⟩ := h2 An hAn
  refine ⟨Ak, C, min s s', max m₀ m₀', hAk, hC, lt_min hs hs', ?_⟩
  intro b τ α hb hb1 hτ hτb hα hατ l _ H Δall E d cg Δc Sc T κ hm hm1 hT hTv hv hTH hx hy hκ0 hκs
  have hL : 0 ≤ Real.log (Real.exp 1 * d.m) := by
    rw [Real.log_mul (Real.exp_pos 1).ne' (by linarith), Real.log_exp]
    linarith [Real.log_nonneg hm1]
  have hlog : ∀ X, X ≤ max (max Ca Cb) (max Cc (max Cpol 2)) →
      X * Real.log (Real.exp 1 * d.m) ≤ α * T := fun X hX =>
    (mul_le_mul_of_nonneg_right hX hL).trans hT
  have hτ1 : τ ≤ 1 / 1000 := (hτb.trans (min_le_left _ _)).trans (by linarith)
  have hv' : pVol l ≤ 1 * d.m := by rwa [one_mul]
  have hL1 : 1 ≤ Real.log (Real.exp 1 * d.m) := by
    rw [Real.log_mul (Real.exp_pos 1).ne' (by linarith), Real.log_exp]
    linarith [Real.log_nonneg hm1]
  have hαT : 2 ≤ α * T := by
    have := hlog 2 ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
    linarith
  have hT0 : 0 < T := by
    by_contra h
    nlinarith [mul_nonneg hα.le (neg_nonneg.2 (not_lt.1 h))]
  intro ν' hν'
  have hcon := (h1 b τ α hb hb1 hτ hτb hα hατ l H Δall E d cg Δc Sc T κ
    ((le_max_left _ _).trans hm) (hlog _ ((le_max_left _ _).trans (le_max_left _ _))) hTv hv' hTH
    hx hy hκ0 (hκs.trans (min_le_left _ _))).2 ν' hν'
  have hTH' := hTH
  obtain ⟨hHs, hroot, hG, hm0, hβT, -, -, ⟨-, hcap, -, -⟩, hAs, hHr, hAr, -⟩ := hTH'
  have hβ : 0 < d.β := by rw [hβT]; positivity
  -- the entry logarithm
  have hCl : max (Cpol / α) (200 / τ) * Real.log (Real.exp 1 * d.m) ≤ T := by
    have h4 : max (Cpol / α) (200 / τ) ≤ max Cpol 2 / α := max_le
      (div_le_div_of_nonneg_right (le_max_left _ _) hα.le) (by
        rw [div_le_div_iff₀ hτ hα]
        nlinarith [le_max_right Cpol 2])
    refine (mul_le_mul_of_nonneg_right h4 hL).trans ?_
    rw [div_mul_eq_mul_div, div_le_iff₀ hα, mul_comm T]
    exact hlog _ ((le_max_right _ _).trans (le_max_right _ _))
  have hcap' := legJump_log hτ hτ1 hα hατ hCp le_rfl (le_max_left _ _) (le_max_right _ _) hm1 hCl
    hv' hTH hν' hcon.2.2.2.2.2.1
  -- the locality
  have hα1 : α ≤ 1 / 8 := by linarith
  have hexp : ∀ {a b : ℝ}, a ≤ b → Real.exp a ≤ Real.exp b := fun h => Real.exp_le_exp.2 h
  have hd8 : LogCapLe d (T / 8) := fun x x' z => by
    have h4 := hcap x x' z
    have h5 : Real.exp (α * T) ≤ Real.exp (T / 8) := hexp (by nlinarith)
    have h6 : 0 ≤ 1 / d.y x := (one_div_pos.2 (hroot.2.2 x)).le
    refine max_le ?_ (max_le ?_ ?_)
    · linarith [Real.add_one_le_exp (α * T)]
    · linarith [norm_nonneg (d.G x' z)]
    · linarith [norm_nonneg (d.ν x)]
  have hs8 : LogCapLe (restored H Δall E d ν') (T / 8) := fun x x' z =>
    (hcap' x x' z).trans (hexp (by nlinarith))
  have hTc : Cc * Real.log (Real.exp 1 * d.m) ≤ T :=
    (hlog Cc ((le_max_left _ _).trans (le_max_right _ _))).trans (by nlinarith)
  have hseg := h2 b τ α hb hb1 hτ hτb hα hατ l H Δall E d cg Δc Sc T κ
    ((le_max_right _ _).trans hm) (hlog _ ((le_max_right _ _).trans (le_max_left _ _))) hTv hv' hTH
    hx hy hκ0 (hκs.trans (min_le_right _ _)) ν' hν'
  refine ⟨hcon, hcap', h3 l H Δall E T d ν' ⟨hHs, hm0, hβ, hroot, hG⟩ hAs hm1 hβT hHr hAr
    hν' hTc hv hd8 hs8 fun t ht => ⟨(hseg t ht).1, rootFixed_op_mono (by linarith) (by linarith)
      (hseg t ht).2⟩, ?_, hcon.2.2.2.2.2.2.1⟩
  have hκn : 0 ≤ κ := by rcases hκ0 with h | ⟨h, -⟩ <;> linarith
  exact (transfer_returnHyp cg d _ k C (κ / d.m) ρ₀ τ T Ak _ _ hcon hm0 hβ hroot.2.2 hν'.2.2 rfl rfl
    (mul_nonneg hC.le (div_nonneg hκn hm0.le))).1

end Anderson2D.Trans
