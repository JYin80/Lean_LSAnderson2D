module

public import Anderson2D.Stage.AsmTail
public import Anderson2D.Stage.CentralFrame
public import Anderson2D.Stage.DisplacementStart

/-!
# The spatial estimates before the first join

The initialization of the spatial estimates of §14 of Proposition 8 [wa:prop] by exponential decay
for the hopping matrix.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Warm Anderson2D.CommonJump

noncomputable section

namespace Anderson2D.Stage

variable {l : ℕ} [NeZero l]

/-! ### The torus distance and the hopping matrix -/

omit [NeZero l] in
/-- The torus distance is symmetric. -/
private theorem startDecay_distComm (x z : Site l) : torusDist x z = torusDist z x := by
  unfold torusDist
  rw [Anderson2D.Native.combesThomas_cyc_comm x.1, Anderson2D.Native.combesThomas_cyc_comm x.2]

/-- The triangle inequality for the torus distance. -/
private theorem startDecay_distTri (x u z : Site l) :
    torusDist x z ≤ torusDist x u + torusDist u z := by
  unfold torusDist
  exact max_le
    ((Anderson2D.Native.combesThomas_cyc_triangle x.1 u.1 z.1).trans
      (add_le_add (le_max_left _ _) (le_max_left _ _)))
    ((Anderson2D.Native.combesThomas_cyc_triangle x.2 u.2 z.2).trans
      (add_le_add (le_max_right _ _) (le_max_right _ _)))

/-- A nonzero entry of the hopping matrix joins two sites at distance at most one. -/
private theorem startDecay_hopDist {x z : Site l} (h : hopping l x z ≠ 0) : torusDist x z ≤ 1 := by
  have h0 : torusDist x x = 0 := by simp [torusDist, cyclicDist]
  have hs := Anderson2D.Native.combesThomas_dist_step x x
  rw [h0, zero_add] at hs
  have hz : z = x + (1, 0) ∨ z = x - (1, 0) ∨ z = x + (0, 1) ∨ z = x - (0, 1) := by
    by_contra hc
    simp only [not_or] at hc
    exact h (by simp [hopping, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2])
  rw [startDecay_distComm]
  rcases hz with rfl | rfl | rfl | rfl
  exacts [hs.1, hs.2.1, hs.2.2.1, hs.2.2.2]

/-- The rows of the hopping matrix have absolute sum at most four. -/
private theorem startDecay_hopRow (x : Site l) : ∑ z, ‖hopping l x z‖ ≤ 4 := by
  have h1 : ∀ (P : Prop) [Decidable P], ‖(if P then (1 : ℂ) else 0)‖ = if P then (1 : ℝ) else 0 :=
    fun P _ => by split_ifs <;> simp
  have h : ∀ z, ‖hopping l x z‖ ≤ (if z = x + (1, 0) then (1 : ℝ) else 0) +
      (if z = x - (1, 0) then 1 else 0) + (if z = x + (0, 1) then 1 else 0) +
      (if z = x - (0, 1) then 1 else 0) := fun z => by
    simp only [hopping, of_apply]
    refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)) ?_) <;> exact (h1 _).le
  refine (Finset.sum_le_sum fun z _ => h z).trans_eq ?_
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  norm_num

/-! ### Operator bounds -/

/-- A diagonal matrix with entries of modulus at most `t` has norm at most `t`. -/
private theorem startDecay_opDiag {v : Site l → ℂ} {t : ℝ} (hv : ∀ a, ‖v a‖ ≤ t) :
    OpNormLe (diagonal v) t := by
  intro x
  simp only [mulVec_diagonal, norm_mul, mul_pow]
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) (hv a) 2) (sq_nonneg _)

/-- An operator bound may be increased. -/
private theorem startDecay_opMono {M : Matrix (Site l) (Site l) ℂ} {t t' : ℝ} (ht : 0 ≤ t)
    (h : OpNormLe M t) (htt : t ≤ t') : OpNormLe M t' := fun x =>
  (h x).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht htt 2)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _))

/-- An operator bound for a nonnegative multiple. -/
private theorem startDecay_opSmul {M : Matrix (Site l) (Site l) ℂ} {t w : ℝ} (hw : 0 ≤ w)
    (h : OpNormLe M t) : OpNormLe ((w : ℂ) • M) (w * t) := by
  intro x
  rw [smul_mulVec]
  simp only [Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hw,
    mul_pow]
  rw [← Finset.mul_sum, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h x) (sq_nonneg _)

/-! ### The state before the first join -/

/-- The continued positive solution of Proposition 7 [cl:out] at a node is a positive root of (4.2)
at that node. -/
private theorem startDecay_pathRoot {n : ℕ} {Ωs : Fin (n + 1) → Type}
    [∀ k, MeasurableSpace (Ωs k)] (E γ ρ : ℝ) (m : ℂ) (g : GridNodes n)
    (ω : GridSpace (Site l) n Ωs) (k : ℕ) {ν : Site l → ℂ}
    (h : rootPath E γ ρ m g ω k = some ν) :
    IsPositiveRoot (respHam (gridX g γ k ω)) E (remVar γ (gridTime g k)) ν := by
  cases k with
  | zero =>
    rw [rootPath] at h
    exact (contStep_spec h).1
  | succ k =>
    rw [rootPath] at h
    obtain ⟨ν', -, h2⟩ := Option.bind_eq_some_iff.1 h
    exact (contStep_spec h2).1

/-- The data of (11.1) over a positive root: `C = β[√Im ν] P⁻¹ [√Im ν]` for the pencil `P` of
(4.2) with `β` the remaining variance, the inverse of `C` has the entries
`P_xz / (β √(Im ν_x Im ν_z))`, and `C` is symmetric. -/
private theorem startDecay_inv (E γ Y s : ℝ) (Z : Site l → ℝ) (ν : Site l → ℂ) (hγ : 0 < γ)
    (hY : 0 < Y) (hroot : IsPositiveRoot (respHam Z) E (remVar γ s) ν) :
    (clData E γ Y (Z, s) ν).C * (of fun x z => fieldPencil (respHam Z) E (remVar γ s) ν x z /
        ((remVar γ s * Real.sqrt (ν x).im * Real.sqrt (ν z).im : ℝ) : ℂ)) = 1 ∧
      (clData E γ Y (Z, s) ν).Cᵀ = (clData E γ Y (Z, s) ν).C := by
  set P := fieldPencil (respHam Z) E (remVar γ s) ν with hPdef
  set β := remVar γ s with hβdef
  have hβ0 : 0 < β := mul_pos hγ (Real.exp_pos _)
  have hn : ∀ x, 0 < Real.sqrt (ν x).im := fun x => Real.sqrt_pos.2 (hroot.2.2 x)
  have hentry : ∀ x z, (clData E γ Y (Z, s) ν).C x z =
      ((β * Real.sqrt (ν x).im * Real.sqrt (ν z).im : ℝ) : ℂ) * P⁻¹ x z := by
    intro x z
    have hy : ∀ a, (clData E γ Y (Z, s) ν).y a = (ν a).im / Y := fun a =>
      Complex.div_ofReal_im _ _
    have hG : (clData E γ Y (Z, s) ν).G x z = ((Y⁻¹ : ℝ) : ℂ) * P⁻¹ x z := rfl
    have hB : (clData E γ Y (Z, s) ν).β = Y ^ 2 * β := rfl
    have key : Y ^ 2 * β * Real.sqrt ((ν x).im / Y) * Y⁻¹ * Real.sqrt ((ν z).im / Y) =
        β * Real.sqrt (ν x).im * Real.sqrt (ν z).im := by
      rw [Real.sqrt_div' _ hY.le, Real.sqrt_div' _ hY.le]
      have hsY := Real.mul_self_sqrt hY.le
      have hsYp : 0 < Real.sqrt Y := Real.sqrt_pos.mpr hY
      field_simp
      linear_combination (-(Real.sqrt (ν x).im * Real.sqrt (ν z).im)) * hsY
    have keyC := congrArg (fun r : ℝ => (r : ℂ)) key
    simp only [RespData.C, of_apply, hy, hG, hB]
    push_cast at keyC ⊢
    linear_combination (P⁻¹ x z) * keyC
  have hC : IsUnit P.det := hroot.1
  constructor
  · ext x y
    rw [Matrix.mul_apply]
    have h : ∀ z, (clData E γ Y (Z, s) ν).C x z *
        (of fun a b => P a b / ((β * Real.sqrt (ν a).im * Real.sqrt (ν b).im : ℝ) : ℂ)) z y =
        ((Real.sqrt (ν x).im : ℂ) / (Real.sqrt (ν y).im : ℂ)) * (P⁻¹ x z * P z y) := by
      intro z
      have hz : (Real.sqrt (ν z).im : ℂ) ≠ 0 := by exact_mod_cast (hn z).ne'
      have hy' : (Real.sqrt (ν y).im : ℂ) ≠ 0 := by exact_mod_cast (hn y).ne'
      have hβc : (β : ℂ) ≠ 0 := by exact_mod_cast hβ0.ne'
      rw [hentry, of_apply]
      push_cast
      field_simp
    rw [Finset.sum_congr rfl fun z _ => h z, ← Finset.mul_sum, ← Matrix.mul_apply,
      nonsing_inv_mul _ hC]
    by_cases hxy : x = y
    · subst hxy
      have hx : (Real.sqrt (ν x).im : ℂ) ≠ 0 := by exact_mod_cast (hn x).ne'
      rw [one_apply_eq, mul_one, div_self hx]
    · rw [one_apply_ne hxy, mul_zero]
  · have hPT : Pᵀ = P := by
      rw [hPdef]
      simp only [fieldPencil, respHam, transpose_sub, transpose_add, transpose_smul,
        transpose_one, diagonal_transpose, hopping_transpose_eq]
    have hPi : P⁻¹ᵀ = P⁻¹ := by rw [transpose_nonsing_inv, hPT]
    ext x z
    have h := congrFun (congrFun hPi x) z
    rw [transpose_apply] at h
    rw [transpose_apply, hentry, hentry, h]
    push_cast
    ring

/-- The conjugation bound of the beginning of §14.5: for a weight `e^Φ` whose change along a bond is
at most `η`, with `32η ≤ Yβ`, `‖e^Φ C_ω e^{−Φ}‖ ≤ 2/ω` at every width `ω ≥ 1`, where `β` is the
remaining variance and `Im ν ≥ Y/2`. -/
private theorem startDecay_conj (E γ Y s : ℝ) (Z : Site l → ℝ) (ν : Site l → ℂ) (hγ : 0 < γ)
    (hY : 0 < Y) (hroot : IsPositiveRoot (respHam Z) E (remVar γ s) ν)
    (hn : ∀ x, Y / 2 ≤ (ν x).im) (Φ : Site l → ℝ) (η : ℝ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (hη : 32 * η ≤ Y * remVar γ s) (hΦ : ∀ x z, hopping l x z ≠ 0 → |Φ x - Φ z| ≤ η)
    (w : ℝ) (hw : 1 ≤ w) :
    OpNormLe (diagonal (fun x => ((Real.exp (Φ x) : ℝ) : ℂ)) *
      passiveC (clData E γ Y (Z, s) ν).C w *
      diagonal (fun x => ((Real.exp (-Φ x) : ℝ) : ℂ))) (2 / w) := by
  obtain ⟨hCi, -⟩ := startDecay_inv E γ Y s Z ν hγ hY hroot
  set P := fieldPencil (respHam Z) E (remVar γ s) ν with hPdef
  set β := remVar γ s with hβdef
  have hβ0 : 0 < β := mul_pos hγ (Real.exp_pos _)
  set d := clData E γ Y (Z, s) ν with hd
  set Ci : Matrix (Site l) (Site l) ℂ := of fun x z => P x z /
    ((β * Real.sqrt (ν x).im * Real.sqrt (ν z).im : ℝ) : ℂ) with hCidef
  have hinv : d.C⁻¹ = Ci := inv_eq_right_inv hCi
  set M : Matrix (Site l) (Site l) ℂ := Ci - (Complex.I * ((w - 1 : ℝ) : ℂ)) • 1 with hMdef
  have hpass : passiveC d.C w = M⁻¹ := by rw [passiveC, hinv]
  have hoff : ∀ x z, x ≠ z → M x z = hopping l x z /
      ((β * Real.sqrt (ν x).im * Real.sqrt (ν z).im : ℝ) : ℂ) := by
    intro x z hxz
    simp [hMdef, hCidef, hPdef, fieldPencil, respHam, hxz]
  -- `M + iw` is Hermitian
  set R := M + (Complex.I * (w : ℂ)) • (1 : Matrix (Site l) (Site l) ℂ) with hRdef
  have hRh : R.IsHermitian := by
    refine Matrix.IsHermitian.ext fun x z => ?_
    by_cases hxz : x = z
    · subst hxz
      have hnx : 0 < (ν x).im := hroot.2.2 x
      have hsq : Real.sqrt (ν x).im * Real.sqrt (ν x).im = (ν x).im := Real.mul_self_sqrt hnx.le
      have hR : R x x = P x x / ((β * (ν x).im : ℝ) : ℂ) + Complex.I := by
        have h1 : R x x = Ci x x - Complex.I * ((w - 1 : ℝ) : ℂ) + Complex.I * (w : ℂ) := by
          simp [hRdef, hMdef]
        have h2 : Ci x x = P x x / ((β * (ν x).im : ℝ) : ℂ) := by
          rw [hCidef, of_apply, mul_assoc, hsq]
        rw [h1, h2]
        push_cast
        ring
      have hhop : (hopping l x x).im = 0 := by
        have h := hopping_isHermitian.apply x x
        rw [Complex.star_def] at h
        exact Complex.conj_eq_iff_im.1 h
      have hPim : (P x x).im = -(β * (ν x).im) := by
        simp [hPdef, fieldPencil, respHam, hhop, Complex.mul_im]
      have him : (R x x).im = 0 := by
        rw [hR, Complex.add_im, Complex.div_ofReal_im, hPim, Complex.I_im]
        field_simp
        ring
      rw [Complex.star_def]
      exact Complex.conj_eq_iff_im.2 him
    · have h1 : R x z = M x z := by simp [hRdef, hxz]
      have h2 : R z x = M z x := by simp [hRdef, Ne.symm hxz]
      rw [h1, h2, hoff x z hxz, hoff z x (Ne.symm hxz), star_div₀,
        hopping_isHermitian.apply x z, Complex.star_def, Complex.conj_ofReal]
      congr 2
      ring
  -- the lower bound `‖Mu‖ ≥ w‖u‖`
  have hlow : ∀ u : Site l → ℂ, w * Anderson2D.Native.combesThomas_nrm u ≤
      Anderson2D.Native.combesThomas_nrm (M *ᵥ u) := by
    intro u
    have h0 : (star u ⬝ᵥ (R *ᵥ u)).im = 0 := hRh.im_star_dotProduct_mulVec_self u
    have hMu : M *ᵥ u = R *ᵥ u - (Complex.I * (w : ℂ)) • u := by
      rw [hRdef, add_mulVec, smul_mulVec, one_mulVec, add_sub_cancel_right]
    have hsq : star u ⬝ᵥ u = ((Anderson2D.Native.combesThomas_nrm u ^ 2 : ℝ) : ℂ) := by
      rw [Anderson2D.Native.combesThomas_nrm_sq]
      push_cast
      exact Finset.sum_congr rfl fun i _ => Complex.conj_mul' _
    have him : (star u ⬝ᵥ (M *ᵥ u)).im = -(w * Anderson2D.Native.combesThomas_nrm u ^ 2) := by
      rw [hMu, dotProduct_sub, dotProduct_smul, hsq, Complex.sub_im, h0, smul_eq_mul]
      simp [Complex.mul_im, -Complex.ofReal_pow]
    have hcs : ‖star u ⬝ᵥ (M *ᵥ u)‖ ≤ Anderson2D.Native.combesThomas_nrm u *
        Anderson2D.Native.combesThomas_nrm (M *ᵥ u) :=
      Anderson2D.Native.combesThomas_form_le u (M *ᵥ u)
    have h1 : w * Anderson2D.Native.combesThomas_nrm u ^ 2 ≤
        Anderson2D.Native.combesThomas_nrm u * Anderson2D.Native.combesThomas_nrm (M *ᵥ u) := by
      calc w * Anderson2D.Native.combesThomas_nrm u ^ 2 = -(star u ⬝ᵥ (M *ᵥ u)).im := by
            rw [him, neg_neg]
        _ ≤ ‖star u ⬝ᵥ (M *ᵥ u)‖ := (neg_le_abs _).trans (Complex.abs_im_le_norm _)
        _ ≤ _ := hcs
    rcases (Anderson2D.Native.combesThomas_nrm_nonneg u).eq_or_lt with h | h
    · rw [← h, mul_zero]
      exact Anderson2D.Native.combesThomas_nrm_nonneg _
    · exact le_of_mul_le_mul_left (by nlinarith) h
  have hdet : IsUnit M.det := by
    rw [isUnit_iff_ne_zero]
    intro h0
    obtain ⟨v, hv, hMv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    have h1 := hlow v
    have h2 : Anderson2D.Native.combesThomas_nrm (0 : Site l → ℂ) = 0 := by
      simp [Anderson2D.Native.combesThomas_nrm]
    rw [hMv, h2] at h1
    have h3 : Anderson2D.Native.combesThomas_nrm v = 0 := by
      have := Anderson2D.Native.combesThomas_nrm_nonneg v
      exact le_antisymm (by nlinarith) this
    have h4 := Anderson2D.Native.combesThomas_nrm_sq v
    rw [h3, zero_pow two_ne_zero] at h4
    apply hv
    funext z
    have h5 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg ‖v i‖).1 h4.symm z
      (Finset.mem_univ z)
    simpa using h5
  -- the perturbation by the conjugation
  set W : Matrix (Site l) (Site l) ℂ := diagonal (fun x => ((Real.exp (Φ x) : ℝ) : ℂ)) with hW
  set Wi : Matrix (Site l) (Site l) ℂ := diagonal (fun x => ((Real.exp (-Φ x) : ℝ) : ℂ)) with hWi
  have hWW : W * Wi = 1 := by
    rw [hW, hWi, diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext x
    rw [← Complex.ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, Complex.ofReal_one]
  have hWiW : Wi * W = 1 := by
    rw [hW, hWi, diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext x
    rw [← Complex.ofReal_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, Complex.ofReal_one]
  set Er := W * M * Wi - M with hEr
  have hEentry : ∀ x z, Er x z = ((Real.exp (Φ x - Φ z) - 1 : ℝ) : ℂ) * M x z := by
    intro x z
    rw [hEr, Matrix.sub_apply, hW, hWi, mul_diagonal, diagonal_mul,
      sub_eq_add_neg (Φ x), Real.exp_add]
    push_cast
    ring
  have hk : 0 ≤ 4 * η / (β * Y) := div_nonneg (by linarith) (mul_pos hβ0 hY).le
  have hE : ∀ x z, ‖Er x z‖ ≤ 4 * η / (β * Y) * ‖hopping l x z‖ := by
    intro x z
    rw [hEentry]
    by_cases hxz : x = z
    · subst hxz
      rw [sub_self, Real.exp_zero, sub_self, Complex.ofReal_zero, zero_mul, norm_zero]
      exact mul_nonneg hk (norm_nonneg _)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hoff x z hxz, norm_div]
    by_cases h0 : hopping l x z = 0
    · rw [h0]
      simp
    have hb := hΦ x z h0
    have h1 : |Real.exp (Φ x - Φ z) - 1| ≤ 2 * η :=
      (Real.abs_exp_sub_one_le (hb.trans hη1)).trans (by linarith)
    have h2 : β * Y / 2 ≤ ‖((β * Real.sqrt (ν x).im * Real.sqrt (ν z).im : ℝ) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have h3 : Y / 2 ≤ Real.sqrt (ν x).im * Real.sqrt (ν z).im := by
        have h4 := mul_le_mul (Real.sqrt_le_sqrt (hn x)) (Real.sqrt_le_sqrt (hn z))
          (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
        rwa [Real.mul_self_sqrt (by positivity)] at h4
      have h5 := mul_le_mul_of_nonneg_left h3 hβ0.le
      linarith
    calc |Real.exp (Φ x - Φ z) - 1| * (‖hopping l x z‖ /
          ‖((β * Real.sqrt (ν x).im * Real.sqrt (ν z).im : ℝ) : ℂ)‖)
        ≤ (2 * η) * (‖hopping l x z‖ / (β * Y / 2)) :=
          mul_le_mul h1 (div_le_div_of_nonneg_left (norm_nonneg _) (by positivity) h2)
            (by positivity) (by linarith)
      _ = 4 * η / (β * Y) * ‖hopping l x z‖ := by
          field_simp
          ring
  have hEop : OpNormLe Er (1 / 2) := by
    have h16 : 4 * η / (β * Y) * 4 ≤ 1 / 2 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (mul_pos hβ0 hY)]
      nlinarith
    refine Anderson2D.Return.transferSquares_schur Er (1 / 2) (by norm_num) (fun a => ?_)
      (fun b => ?_)
    · refine (Finset.sum_le_sum fun b _ => hE a b).trans ?_
      rw [← Finset.mul_sum]
      exact (mul_le_mul_of_nonneg_left (startDecay_hopRow a) hk).trans h16
    · refine (Finset.sum_le_sum fun a _ => hE a b).trans ?_
      rw [← Finset.mul_sum]
      have hsym : ∑ a, ‖hopping l a b‖ = ∑ a, ‖hopping l b a‖ :=
        Finset.sum_congr rfl fun a _ => by rw [← hopping_isHermitian.apply a b, norm_star]
      rw [hsym]
      exact (mul_le_mul_of_nonneg_left (startDecay_hopRow b) hk).trans h16
  intro v
  rw [hpass]
  set u := (W * M⁻¹ * Wi) *ᵥ v with hu
  have hMu : (W * M * Wi) *ᵥ u = v := by
    have h : W * M * Wi * (W * M⁻¹ * Wi) = 1 := by
      calc _ = W * (M * (Wi * W) * M⁻¹) * Wi := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hWiW, Matrix.mul_one, mul_nonsing_inv _ hdet, Matrix.mul_one, hWW]
    rw [hu, mulVec_mulVec, h, one_mulVec]
  have hsplit : M *ᵥ u = v - Er *ᵥ u := by
    have h1 : Er *ᵥ u = v - M *ᵥ u := by
      rw [hEr, sub_mulVec, hMu]
    rw [h1, sub_sub_cancel]
  have h1 : w * Anderson2D.Native.combesThomas_nrm u ≤
      Anderson2D.Native.combesThomas_nrm v + 1 / 2 * Anderson2D.Native.combesThomas_nrm u := by
    refine (hlow u).trans ?_
    rw [hsplit]
    refine (Anderson2D.Native.combesThomas_nrm_sub_le _ _).trans (add_le_add le_rfl ?_)
    refine le_of_sq_le_sq ?_ (mul_nonneg (by norm_num)
      (Anderson2D.Native.combesThomas_nrm_nonneg _))
    rw [mul_pow, Anderson2D.Native.combesThomas_nrm_sq, Anderson2D.Native.combesThomas_nrm_sq]
    exact hEop u
  have h2 : Anderson2D.Native.combesThomas_nrm u ≤
      2 / w * Anderson2D.Native.combesThomas_nrm v := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
    nlinarith [Anderson2D.Native.combesThomas_nrm_nonneg u]
  calc ∑ a, ‖u a‖ ^ 2 = Anderson2D.Native.combesThomas_nrm u ^ 2 :=
        (Anderson2D.Native.combesThomas_nrm_sq u).symm
    _ ≤ (2 / w * Anderson2D.Native.combesThomas_nrm v) ^ 2 :=
        pow_le_pow_left₀ (Anderson2D.Native.combesThomas_nrm_nonneg _) h2 2
    _ = (2 / w) ^ 2 * ∑ a, ‖v a‖ ^ 2 := by
        rw [mul_pow, Anderson2D.Native.combesThomas_nrm_sq]

/-! ### The kernel `𝒫` -/

/-- `𝒫_xz = |C_xz|² / (β (Im ν_x)²)` with `β` the remaining variance. -/
private theorem startDecay_pEq (E γ Y s : ℝ) (Z : Site l → ℝ) (ν : Site l → ℂ) (hγ : 0 < γ)
    (hY : 0 < Y) (hroot : IsPositiveRoot (respHam Z) E (remVar γ s) ν) (x z : Site l) :
    (clData E γ Y (Z, s) ν).P x z =
      ‖(clData E γ Y (Z, s) ν).C x z‖ ^ 2 / (remVar γ s * (ν x).im ^ 2) := by
  obtain ⟨hm, hmass, -, -⟩ := passive_entry E γ Y s Z ν hγ hY hroot
  have hz := (hmass z).1
  have hx := (hmass x).1
  simp only [RespData.P, RespData.D]
  rw [← (hmass x).2]
  field_simp

/-- `|C_xz|² = β_C y_x² 𝒫_xz` for the data of (11.1), `β_C` its width. -/
private theorem startDecay_sqC (E γ Y s : ℝ) (Z : Site l → ℝ) (ν : Site l → ℂ) (hγ : 0 < γ)
    (hY : 0 < Y) (hroot : IsPositiveRoot (respHam Z) E (remVar γ s) ν) (x z : Site l) :
    ‖(clData E γ Y (Z, s) ν).C x z‖ ^ 2 = (clData E γ Y (Z, s) ν).β *
      (clData E γ Y (Z, s) ν).y x ^ 2 * (clData E γ Y (Z, s) ν).P x z := by
  have hβ : 0 < remVar γ s := mul_pos hγ (Real.exp_pos _)
  have hnx : 0 < (ν x).im := hroot.2.2 x
  have hy : (clData E γ Y (Z, s) ν).y x = (ν x).im / Y := Complex.div_ofReal_im _ _
  have hB : (clData E γ Y (Z, s) ν).β = Y ^ 2 * remVar γ s := rfl
  rw [startDecay_pEq E γ Y s Z ν hγ hY hroot, hy, hB]
  field_simp

/-- The Combes–Thomas bound for the hopping matrix (the beginning of §14.5):
`∑_z e^{Yβ dist(x,z)/16} 𝒫_xz ≤ 16/(Y²β)` for `β` the remaining variance with `Yβ ≤ 1`. -/
private theorem startDecay_decay (E γ Y s : ℝ) (Z : Site l → ℝ) (ν : Site l → ℂ) (hγ : 0 < γ)
    (hY : 0 < Y) (hroot : IsPositiveRoot (respHam Z) E (remVar γ s) ν)
    (hn : ∀ x, Y / 2 ≤ (ν x).im) (hYβ : Y * remVar γ s ≤ 1) (x : Site l) :
    ∑ z, Real.exp (Y * remVar γ s * (torusDist x z : ℝ) / 16) * (clData E γ Y (Z, s) ν).P x z ≤
      16 / (Y ^ 2 * remVar γ s) := by
  set β := remVar γ s with hβdef
  have hβ0 : 0 < β := mul_pos hγ (Real.exp_pos _)
  have hYβ0 : 0 < Y * β := mul_pos hY hβ0
  set d := clData E γ Y (Z, s) ν with hd
  set Φ : Site l → ℝ := fun z => Y * β / 32 * (torusDist z x : ℝ) with hΦdef
  have hΦ : ∀ a b, hopping l a b ≠ 0 → |Φ a - Φ b| ≤ Y * β / 32 := by
    intro a b hab
    have h1 := startDecay_hopDist hab
    have h2 : torusDist a x ≤ torusDist b x + 1 := by
      have := startDecay_distTri a b x
      omega
    have h3 : torusDist b x ≤ torusDist a x + 1 := by
      have := startDecay_distTri b a x
      have := startDecay_distComm b a
      omega
    have h4 : |(torusDist a x : ℝ) - torusDist b x| ≤ 1 := by
      have h2' : (torusDist a x : ℝ) ≤ torusDist b x + 1 := by exact_mod_cast h2
      have h3' : (torusDist b x : ℝ) ≤ torusDist a x + 1 := by exact_mod_cast h3
      exact abs_le.2 ⟨by linarith, by linarith⟩
    simp only [hΦdef]
    rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ Y * β / 32)]
    exact mul_le_of_le_one_right (by positivity) h4
  have hconj := startDecay_conj E γ Y s Z ν hγ hY hroot hn Φ (Y * β / 32) (by positivity)
    (by linarith) (by linarith) hΦ 1 le_rfl
  obtain ⟨hCi, hsym⟩ := startDecay_inv E γ Y s Z ν hγ hY hroot
  have hCdet : IsUnit d.C.det := isUnit_det_of_right_inverse hCi
  have hp : passiveC d.C 1 = d.C := by
    have h0 : ((1 - 1 : ℝ) : ℂ) = 0 := by simp
    rw [passiveC, h0, mul_zero, zero_smul, sub_zero, nonsing_inv_nonsing_inv _ hCdet]
  rw [← hd, hp] at hconj
  have hcol := hconj (Pi.single x 1)
  have hone : ∑ z : Site l, ‖(Pi.single x (1 : ℂ) : Site l → ℂ) z‖ ^ 2 = 1 := by
    rw [Finset.sum_eq_single x (fun z _ hz => by simp [hz])
      (fun h => absurd (Finset.mem_univ x) h)]
    simp
  have hΦx : Φ x = 0 := by simp [hΦdef, torusDist, cyclicDist]
  have hentry : ∀ z, ‖((diagonal (fun a => ((Real.exp (Φ a) : ℝ) : ℂ)) * d.C *
      diagonal (fun a => ((Real.exp (-Φ a) : ℝ) : ℂ))) *ᵥ Pi.single x 1) z‖ ^ 2 =
      Real.exp (Y * β * (torusDist x z : ℝ) / 16) * ‖d.C x z‖ ^ 2 := by
    intro z
    have h1 : ((diagonal (fun a => ((Real.exp (Φ a) : ℝ) : ℂ)) * d.C *
        diagonal (fun a => ((Real.exp (-Φ a) : ℝ) : ℂ))) *ᵥ Pi.single x 1) z =
        ((Real.exp (Φ z) : ℝ) : ℂ) * d.C x z := by
      rw [mulVec_single_one, col_apply, mul_diagonal, diagonal_mul, hΦx, neg_zero, Real.exp_zero,
        Complex.ofReal_one, mul_one]
      have h := congrFun (congrFun hsym x) z
      rw [transpose_apply] at h
      rw [h]
    rw [h1, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow,
      ← Real.exp_natCast_mul]
    congr 2
    simp only [hΦdef]
    rw [startDecay_distComm z x]
    push_cast
    ring
  rw [Finset.sum_congr rfl fun z _ => hentry z, hone, mul_one] at hcol
  have hnx : 0 < (ν x).im := hroot.2.2 x
  have hsum : ∑ z, Real.exp (Y * β * (torusDist x z : ℝ) / 16) * d.P x z =
      (∑ z, Real.exp (Y * β * (torusDist x z : ℝ) / 16) * ‖d.C x z‖ ^ 2) /
        (β * (ν x).im ^ 2) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [startDecay_pEq E γ Y s Z ν hγ hY hroot]
    exact (mul_div_assoc _ _ _).symm
  have h4 : ((2 : ℝ) / 1) ^ 2 = 4 := by norm_num
  rw [h4] at hcol
  rw [hsum]
  refine (div_le_div_of_nonneg_right hcol (by positivity)).trans ?_
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h5 := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ Y / 2) (hn x) 2
  have h6 := mul_le_mul_of_nonneg_left h5 (show 0 ≤ 16 * β by positivity)
  nlinarith

/-- `√h = Y^{3/2}/(𝔪√D)` before the first join, `D = 𝔟^d`. -/
private theorem startDecay_sqrtH (E 𝔪 Y D s : ℝ) (Z : Site l → ℝ) (ν : Site l → ℂ)
    (h𝔪 : 0 < 𝔪) (hY : 0 < Y) (hD : 0 < D) (hs : remVar (1 / 𝔪) s = 1 / (𝔪 * D)) :
    Real.sqrt (clData E (1 / 𝔪) Y (Z, s) ν).h = Y * Real.sqrt Y / (𝔪 * Real.sqrt D) := by
  have h : (clData E (1 / 𝔪) Y (Z, s) ν).h = (Y * Real.sqrt Y / (𝔪 * Real.sqrt D)) ^ 2 := by
    have h1 : (clData E (1 / 𝔪) Y (Z, s) ν).h =
        Y ^ 2 * remVar (1 / 𝔪) s / (1 / (1 / 𝔪 * Y)) := rfl
    rw [h1, hs, div_pow, mul_pow, mul_pow, Real.sq_sqrt hY.le, Real.sq_sqrt hD.le]
    field_simp
  rw [h, Real.sqrt_sq (by positivity)]

/-- The rows of `𝒫` before the first join in the scaled distance `r` of (14.1) at the length
`D = 𝔟^d`: `∑_z e^{(√D/(16√Y)) r_xz} 𝒫_xz ≤ 16𝔪D/Y²`. -/
private theorem startDecay_rows (E 𝔪 Y D s : ℝ) (Z : Site l → ℝ) (ν : Site l → ℂ)
    (h𝔪 : 0 < 𝔪) (hY : 0 < Y) (hD : 0 < D) (hs : remVar (1 / 𝔪) s = 1 / (𝔪 * D))
    (hYD : Y ≤ 𝔪 * D) (hroot : IsPositiveRoot (respHam Z) E (remVar (1 / 𝔪) s) ν)
    (hn : ∀ x, Y / 2 ≤ (ν x).im) (x : Site l) :
    ∑ z, Real.exp (Real.sqrt D / (16 * Real.sqrt Y) *
        rDist (clData E (1 / 𝔪) Y (Z, s) ν) D x z) * (clData E (1 / 𝔪) Y (Z, s) ν).P x z ≤
      16 * 𝔪 * D / Y ^ 2 := by
  have hYβ : Y * remVar (1 / 𝔪) s ≤ 1 := by
    rw [hs, mul_one_div, div_le_one (mul_pos h𝔪 hD)]
    exact hYD
  have h := startDecay_decay E (1 / 𝔪) Y s Z ν (one_div_pos.2 h𝔪) hY hroot hn hYβ x
  have hR : 16 / (Y ^ 2 * remVar (1 / 𝔪) s) = 16 * 𝔪 * D / Y ^ 2 := by
    rw [hs]
    field_simp
  rw [hR] at h
  refine le_of_eq_of_le (Finset.sum_congr rfl fun z _ => ?_) h
  congr 2
  have hsD : 0 < Real.sqrt D := Real.sqrt_pos.2 hD
  have hsY : 0 < Real.sqrt Y := Real.sqrt_pos.2 hY
  rw [rDist, RespData.rho, startDecay_sqrtH E 𝔪 Y D s Z ν h𝔪 hY hD hs, hs]
  field_simp

/-! ### Sums over a row split at `r₀` -/

/-- A weight of the scaled distance that is at most `A` up to `r₀` and at most `Be^{ρr}`
everywhere, against a row of a probability kernel with `∑ e^{Qr} P ≤ M` and `2ρ ≤ Q`. -/
private theorem startDecay_weighted {r P : Site l → ℝ} (hr : ∀ z, 0 ≤ r z) (hP : ∀ z, 0 ≤ P z)
    (h1 : ∑ z, P z = 1) (w : ℝ → ℝ) {A B ρ Q r₀ M : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hρ : 2 * ρ ≤ Q) (hQ : 0 ≤ Q) (hin : ∀ t, 0 ≤ t → t ≤ r₀ → w t ≤ A)
    (hout : ∀ t, 0 ≤ t → w t ≤ B * Real.exp (ρ * t))
    (hM : ∑ z, Real.exp (Q * r z) * P z ≤ M) :
    ∑ z, w (r z) * P z ≤ A + B * Real.exp (-(Q * r₀ / 2)) * M := by
  have h : ∀ z, w (r z) * P z ≤
      A * P z + B * Real.exp (-(Q * r₀ / 2)) * (Real.exp (Q * r z) * P z) := by
    intro z
    have hb : 0 ≤ B * Real.exp (-(Q * r₀ / 2)) * (Real.exp (Q * r z) * P z) := by
      have := hP z
      positivity
    rcases le_or_gt (r z) r₀ with h | h
    · have := mul_le_mul_of_nonneg_right (hin _ (hr z) h) (hP z)
      linarith
    · have h2 : Real.exp (ρ * r z) ≤ Real.exp (-(Q * r₀ / 2)) * Real.exp (Q * r z) := by
        rw [← Real.exp_add]
        refine Real.exp_le_exp.2 ?_
        have h3 := mul_le_mul_of_nonneg_left h.le hQ
        have h4 := mul_le_mul_of_nonneg_right hρ (hr z)
        linarith
      have h5 := mul_le_mul_of_nonneg_right
        ((hout _ (hr z)).trans (mul_le_mul_of_nonneg_left h2 hB)) (hP z)
      have := mul_nonneg hA (hP z)
      linarith
  refine (Finset.sum_le_sum fun z _ => h z).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h1, mul_one]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hM (by positivity))

/-- `t^b ≤ 1 + t` for `0 < b < 1`. -/
private theorem startDecay_rpowLe {t b : ℝ} (ht : 0 ≤ t) (hb0 : 0 < b) (hb1 : b < 1) :
    t ^ b ≤ 1 + t := by
  rcases le_total t 1 with h | h
  · exact (Real.rpow_le_one ht h hb0.le).trans (by linarith)
  · calc t ^ b ≤ t ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le h hb1.le
      _ = t := Real.rpow_one t
      _ ≤ 1 + t := by linarith

/-- `t ↦ (1 + t)^b` is `b`-Lipschitz on `t ≥ 0`, `0 ≤ b ≤ 1`. -/
private theorem startDecay_lip {b s t : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (hs : 0 ≤ s)
    (ht : 0 ≤ t) : |(1 + s) ^ b - (1 + t) ^ b| ≤ b * |s - t| := by
  have key : ∀ s t : ℝ, 0 ≤ t → t ≤ s →
      (1 + s) ^ b - (1 + t) ^ b ≤ b * (s - t) ∧ 0 ≤ (1 + s) ^ b - (1 + t) ^ b := by
    intro s t ht hts
    have h1 : 0 < 1 + t := by linarith
    have hq : 0 ≤ (s - t) / (1 + t) := div_nonneg (by linarith) h1.le
    have e : (1 + s) ^ b = (1 + t) ^ b * (1 + (s - t) / (1 + t)) ^ b := by
      rw [← Real.mul_rpow h1.le (by linarith)]
      congr 1
      field_simp
      ring
    refine ⟨?_, sub_nonneg.2 (Real.rpow_le_rpow h1.le (by linarith) hb0)⟩
    have h2 := rpow_one_add_le_one_add_mul_self (s := (s - t) / (1 + t)) (by linarith) hb0 hb1
    have h3 : (1 + t) ^ b ≤ 1 + t := by
      calc (1 + t) ^ b ≤ (1 + t) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) hb1
        _ = 1 + t := Real.rpow_one _
    have h4 := mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg h1.le b)
    have h5 : (s - t) / (1 + t) * (1 + t) ^ b ≤ s - t := by
      calc (s - t) / (1 + t) * (1 + t) ^ b ≤ (s - t) / (1 + t) * (1 + t) :=
            mul_le_mul_of_nonneg_left h3 hq
        _ = s - t := div_mul_cancel₀ _ h1.ne'
    have h6 := mul_le_mul_of_nonneg_left h5 hb0
    rw [e]
    nlinarith
  rcases le_total t s with h | h
  · rw [abs_of_nonneg (key s t ht h).2, abs_of_nonneg (sub_nonneg.2 h)]
    exact (key s t ht h).1
  · rw [abs_sub_comm, abs_sub_comm s, abs_of_nonneg (key t s hs h).2,
      abs_of_nonneg (sub_nonneg.2 h)]
    exact (key t s hs h).1

/-! ### Large `𝔪` -/

/-- `c log x ≤ x^r` for all large `x`. -/
private theorem startDecay_log (c : ℝ) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ x : ℝ in Filter.atTop, c * Real.log x ≤ x ^ r := by
  have h := (isLittleO_log_rpow_atTop hr).bound (show (0 : ℝ) < 1 / (|c| + 1) by positivity)
  filter_upwards [h, Filter.eventually_ge_atTop (1 : ℝ)] with x hx h1
  have hL := Real.log_nonneg h1
  have hp := Real.rpow_nonneg (show (0 : ℝ) ≤ x by linarith) r
  rw [Real.norm_of_nonneg hL, Real.norm_of_nonneg hp] at hx
  calc c * Real.log x ≤ (|c| + 1) * Real.log x :=
        mul_le_mul_of_nonneg_right (by linarith [le_abs_self c]) hL
    _ ≤ (|c| + 1) * (1 / (|c| + 1) * x ^ r) := mul_le_mul_of_nonneg_left hx (by positivity)
    _ = x ^ r := by field_simp

/-- `c √(C₀(2 + log x)) ≤ x^r` for all large `x`. -/
private theorem startDecay_sqrtLog (c C₀ : ℝ) (hc : 0 ≤ c) (hC₀ : 0 ≤ C₀) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ x : ℝ in Filter.atTop, c * Real.sqrt (C₀ * (2 + Real.log x)) ≤ x ^ r := by
  filter_upwards [startDecay_log (c * (3 * C₀ + 1)) hr,
    Real.tendsto_log_atTop.eventually_ge_atTop 1] with x h1 h2
  refine le_trans ?_ h1
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hc
  have hz : 1 ≤ (3 * C₀ + 1) * Real.log x := by
    have := mul_le_mul (show (1 : ℝ) ≤ 3 * C₀ + 1 by linarith) h2 zero_le_one (by linarith)
    linarith
  refine Real.sqrt_le_iff.2 ⟨by linarith, ?_⟩
  have h3 : C₀ * (2 + Real.log x) ≤ (3 * C₀ + 1) * Real.log x := by
    have h4 := mul_le_mul_of_nonneg_left h2 hC₀
    nlinarith
  exact h3.trans (le_self_pow₀ hz two_ne_zero)

/-- `c x² e^{−x^δ/(q√(C₀(2+log x)))} ≤ ε` for all large `x`. -/
private theorem startDecay_expSmall (c C₀ q : ℝ) {δ ε : ℝ} (hc : 0 < c) (hC₀ : 0 < C₀)
    (hq : 0 < q) (hδ : 0 < δ) (hε : 0 < ε) : ∀ᶠ x : ℝ in Filter.atTop,
    c * x ^ 2 * Real.exp (-(x ^ δ / (q * Real.sqrt (C₀ * (2 + Real.log x))))) ≤ ε := by
  filter_upwards [startDecay_sqrtLog q C₀ hq.le hC₀.le (half_pos hδ),
    startDecay_log (2 + |Real.log (c / ε)|) (half_pos hδ),
    Real.tendsto_log_atTop.eventually_ge_atTop 1,
    Filter.eventually_gt_atTop (0 : ℝ)] with x h1 h2 h3 hx
  have hs : 0 < Real.sqrt (C₀ * (2 + Real.log x)) :=
    Real.sqrt_pos.2 (mul_pos hC₀ (by linarith))
  have h4 : x ^ (δ / 2) ≤ x ^ δ / (q * Real.sqrt (C₀ * (2 + Real.log x))) := by
    rw [le_div_iff₀ (mul_pos hq hs)]
    calc x ^ (δ / 2) * (q * Real.sqrt (C₀ * (2 + Real.log x))) ≤ x ^ (δ / 2) * x ^ (δ / 2) :=
          mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hx.le _)
      _ = x ^ δ := by rw [← Real.rpow_add hx, add_halves]
  have h5 : Real.log (c / ε) + 2 * Real.log x ≤ x ^ (δ / 2) := by
    refine le_trans ?_ h2
    have := le_abs_self (Real.log (c / ε))
    have := mul_le_mul_of_nonneg_left h3 (abs_nonneg (Real.log (c / ε)))
    nlinarith
  have h6 : c * x ^ 2 = ε * Real.exp (Real.log (c / ε) + 2 * Real.log x) := by
    have h7 : Real.exp (2 * Real.log x) = x ^ 2 := by
      rw [show 2 * Real.log x = Real.log x + Real.log x by ring, Real.exp_add, Real.exp_log hx, sq]
    rw [Real.exp_add, Real.exp_log (div_pos hc hε), h7]
    field_simp
  rw [h6, mul_assoc, ← Real.exp_add]
  exact mul_le_of_le_one_right hε.le (Real.exp_le_one_iff.2 (by linarith))

/-- `2ρ ≤ √D/(16√Y)` for `D ≥ 𝔪^e` and large `𝔪`. -/
private theorem startDecay_rate {𝔪 Y D C₀ ρ e : ℝ} (h𝔪 : 0 < 𝔪) (hY : 0 < Y)
    (hYC : Y ≤ C₀ * (2 + Real.log 𝔪)) (hρ : 0 ≤ ρ)
    (hlarge : 32 * ρ * Real.sqrt (C₀ * (2 + Real.log 𝔪)) ≤ 𝔪 ^ (e / 2)) (hD : 𝔪 ^ e ≤ D) :
    2 * ρ ≤ Real.sqrt D / (16 * Real.sqrt Y) := by
  have hsY : 0 < Real.sqrt Y := Real.sqrt_pos.2 hY
  have h1 : 𝔪 ^ (e / 2) ≤ Real.sqrt D := by
    have h2 : 𝔪 ^ (e / 2) = Real.sqrt (𝔪 ^ e) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul h𝔪.le]
      ring_nf
    rw [h2]
    exact Real.sqrt_le_sqrt hD
  have h3 : 32 * ρ * Real.sqrt Y ≤ Real.sqrt D :=
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hYC) (by positivity)).trans (hlarge.trans h1)
  rw [le_div_iff₀ (by positivity)]
  nlinarith

/-- The part of a row beyond `r₀ = D^{−1/4}` for `𝔪^δ ≤ D^{1/4}`. -/
private theorem startDecay_tail {𝔪 Y D c₀ C₀ δ : ℝ} (h𝔪 : 0 < 𝔪) (hc₀ : 0 < c₀) (hcY : c₀ ≤ Y)
    (hYC : Y ≤ C₀ * (2 + Real.log 𝔪)) (hD0 : 0 < D) (hD2 : D ≤ 2 * 𝔪)
    (hDδ : 𝔪 ^ δ ≤ Real.sqrt (Real.sqrt D)) :
    Real.exp (-(Real.sqrt D / (16 * Real.sqrt Y) * (Real.sqrt (Real.sqrt D))⁻¹ / 2)) *
        (16 * 𝔪 * D / Y ^ 2) ≤
      32 / c₀ ^ 2 * 𝔪 ^ 2 *
        Real.exp (-(𝔪 ^ δ / (32 * Real.sqrt (C₀ * (2 + Real.log 𝔪))))) := by
  have hY : 0 < Y := hc₀.trans_le hcY
  have hsY : 0 < Real.sqrt Y := Real.sqrt_pos.2 hY
  set q := Real.sqrt (Real.sqrt D) with hq
  have hq0 : 0 < q := Real.sqrt_pos.2 (Real.sqrt_pos.2 hD0)
  have hqq : q * q = Real.sqrt D := Real.mul_self_sqrt (Real.sqrt_nonneg _)
  have e1 : Real.sqrt D / (16 * Real.sqrt Y) * q⁻¹ / 2 = q / (32 * Real.sqrt Y) := by
    rw [← hqq]
    field_simp
    ring
  have h1 : 𝔪 ^ δ / (32 * Real.sqrt (C₀ * (2 + Real.log 𝔪))) ≤ q / (32 * Real.sqrt Y) :=
    div_le_div₀ hq0.le hDδ (by positivity)
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hYC) (by norm_num))
  have h2 : 16 * 𝔪 * D / Y ^ 2 ≤ 32 / c₀ ^ 2 * 𝔪 ^ 2 := by
    have h3 : 16 * 𝔪 * D ≤ 32 * 𝔪 ^ 2 := by nlinarith
    calc 16 * 𝔪 * D / Y ^ 2 ≤ 32 * 𝔪 ^ 2 / c₀ ^ 2 :=
          div_le_div₀ (by positivity) h3 (by positivity) (pow_le_pow_left₀ hc₀.le hcY 2)
      _ = 32 / c₀ ^ 2 * 𝔪 ^ 2 := by ring
  rw [e1, mul_comm (32 / c₀ ^ 2 * 𝔪 ^ 2)]
  exact mul_le_mul (Real.exp_le_exp.2 (neg_le_neg h1)) h2 (by positivity) (Real.exp_pos _).le

/-! ### The frame -/

/-- The length factor `D = 𝔟^d` of a frame: `1 ≤ D ≤ 2𝔪`, `D ≥ 𝔪^{d/A_b}`, the length of (14.1)
at `s₀` and the remaining variance `1/(𝔪D)` at `s₀`. -/
private theorem startDecay_len {𝔪 𝔟 Ab : ℝ} (h𝔪 : 1 < 𝔪) (h𝔟0 : 0 < 𝔟) (h2 : 𝔟 ≤ 2 * 𝔪)
    (h3 : 𝔪 ≤ 𝔟 ^ Ab) (hAb : 1 ≤ Ab) :
    1 ≤ 𝔟 ^ dExp ∧ 𝔟 ^ dExp ≤ 2 * 𝔪 ∧ 𝔪 ^ (dExp / Ab) ≤ 𝔟 ^ dExp ∧
      capLen 𝔟 (dExp * Real.log 𝔟) (dExp * Real.log 𝔟) = 𝔟 ^ dExp ∧
      remVar (1 / 𝔪) (dExp * Real.log 𝔟) = 1 / (𝔪 * 𝔟 ^ dExp) := by
  have hd : 0 < dExp := by norm_num [dExp]
  have h𝔟1 : 1 ≤ 𝔟 := by
    by_contra h
    have := Real.rpow_le_one h𝔟0.le (le_of_not_ge h) (by linarith : (0 : ℝ) ≤ Ab)
    linarith
  have h1 : 1 ≤ 𝔟 ^ dExp := Real.one_le_rpow h𝔟1 hd.le
  refine ⟨h1, ?_, ?_, ?_, ?_⟩
  · calc 𝔟 ^ dExp ≤ 𝔟 ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le h𝔟1 (by norm_num [dExp])
      _ ≤ 2 * 𝔪 := by rw [Real.rpow_one]; exact h2
  · have h := Real.rpow_le_rpow (by linarith : (0 : ℝ) ≤ 𝔪) h3
      (show 0 ≤ dExp / Ab from div_nonneg hd.le (by linarith))
    rwa [← Real.rpow_mul h𝔟0.le, mul_div_cancel₀ dExp (by linarith : Ab ≠ 0)] at h
  · simp [capLen, max_eq_right h1]
  · rw [remVar, Real.exp_neg, Real.rpow_def_of_pos h𝔟0, mul_comm dExp]
    field_simp

/-- A line before the first join holds on every frame with the record `UnitFrame.OK` if it holds at
every state `clData E (1/𝔪) Y (Z, s₀) ν` over a positive root with `1/2 ≤ y ≤ 3/2`: the first
bound of (14.2) [wa:ordinary] with `Δ ≤ 1/2` gives the root and the field. -/
private theorem startDecay_reduce {U : UnitFrame} {c₀ C₀ cf Cf cg : ℝ} (hU : U.OK c₀ C₀ cf Cf cg)
    (hc₀ : 0 < c₀) (hC₀ : 0 < C₀) (Ab B₀ DS aρ CF : ℝ) (hAb : 1 ≤ Ab) (t2 : Tier2) (t6 : Tier6)
    (Line : Line0) (K : ℝ) (hK : 0 < K)
    (h : ∀ t8 : Tier8, K ≤ t8.C → ∀ᶠ 𝔪 : ℝ in Filter.atTop, 1 < 𝔪 → ∀ 𝔟 : ℝ, 0 < 𝔟 →
      𝔟 ≤ 2 * 𝔪 → 𝔪 ≤ 𝔟 ^ Ab → ∀ (l : ℕ) [NeZero l], (l : ℝ) ≤ 𝔪 ^ (B₀ + 1) →
      ∀ (Δ Y E j30 j31 : ℝ) (A B : ℝ → ℝ) (mf : ℂ), 30 * Real.log 𝔪 ≤ j30 → c₀ ≤ Y →
      Y ≤ C₀ * (2 + Real.log 𝔪) → Y ≤ 𝔪 → ∀ (Z : Site l → ℝ) (ν : Site l → ℂ),
      IsPositiveRoot (respHam Z) E (remVar (1 / 𝔪) (dExp * Real.log 𝔟)) ν →
      (∀ x, Y / 2 ≤ (ν x).im) →
      RootState (clData E (1 / 𝔪) Y (Z, dExp * Real.log 𝔟) ν) →
      (∀ x, 1 / 2 ≤ (clData E (1 / 𝔪) Y (Z, dExp * Real.log 𝔟) ν).y x ∧
        (clData E (1 / 𝔪) Y (Z, dExp * Real.log 𝔟) ν).y x ≤ 3 / 2) →
      ∀ Fam : Set (Site l → ℝ), (∀ F ∈ Fam, LipOne F) →
      Line Δ l t8 ⟨𝔪, 𝔟, Y, l, DS, j30, j31, A, B, E, mf⟩ Fam
        (clData E (1 / 𝔪) Y (Z, dExp * Real.log 𝔟) ν) (dExp * Real.log 𝔟)) :
    StartLineF U Ab B₀ DS aρ CF t2 t6 Line := by
  obtain ⟨hbase, hrootOK, -, -, hdelta, -⟩ := hU
  obtain ⟨𝔪₁, h1⟩ := hbase Ab
  obtain ⟨𝔪₂, h2⟩ := hrootOK Ab
  refine ⟨0, fun L₀ _ Cs jmax _ _ => ⟨K, 1, hK, one_pos, fun C ϑ hok => ?_⟩⟩
  obtain ⟨-, -, hC, hϑ, -⟩ := hok
  obtain ⟨𝔪₃, h3⟩ := hdelta ⟨Cs, jmax, C, ϑ⟩ hϑ (lt_of_lt_of_le hK hC) (1 / 2) one_half_pos Ab
  have hlin : ∀ᶠ 𝔪 : ℝ in Filter.atTop, C₀ * (2 + Real.log 𝔪) ≤ 𝔪 ∧ 1 ≤ Real.log 𝔪 := by
    filter_upwards [startDecay_log (3 * C₀) (r := 1) one_pos,
      Real.tendsto_log_atTop.eventually_ge_atTop 1] with x h4 h5
    rw [Real.rpow_one] at h4
    have h6 := mul_le_mul_of_nonneg_left h5 hC₀.le
    exact ⟨by nlinarith, h5⟩
  obtain ⟨𝔪₄, h4⟩ := Filter.eventually_atTop.1 ((h ⟨Cs, jmax, C, ϑ⟩ hC).and hlin)
  refine ⟨0, max (max 𝔪₁ 𝔪₂) (max (max 𝔪₃ 𝔪₄) 2), ?_⟩
  intro 𝔪 𝔟 h𝔪 l _ E m n Ωs _ P _ g N k hf Fam hF
  simp only [max_le_iff] at h𝔪
  obtain ⟨⟨m1, m2⟩, ⟨m3, m4⟩, m5⟩ := h𝔪
  obtain ⟨hh, hlin𝔪, hlog⟩ := h4 𝔪 m4
  have h𝔪1 : 1 < 𝔪 := by linarith
  have h𝔪0 : 0 < 𝔪 := by linarith
  intro t8 s₀ A B _ c ω _ ℰ d hord
  obtain ⟨h𝔟0, h𝔟2, h𝔪𝔟, -, -, hl, -, -, hdiv⟩ := h1 B₀ L₀ 0 𝔪 𝔟 l E m n g N k m1 hf
  obtain ⟨hcY, hYC, -⟩ := h2 B₀ L₀ 0 𝔪 𝔟 l E m n g N k m2 hf
  have hΔ := h3 B₀ L₀ 0 𝔪 𝔟 l E m n g N k m3 hf
  have hY0 : 0 < m.im := hc₀.trans_le hcY
  have ht : gridTime g (k 0) = s₀ := hdiv.2.2.1
  have h30 : 30 * Real.log 𝔪 ≤ firstStart g k N (30 * Real.log 𝔪) := by
    refine le_csInf ⟨_, N, ⟨le_rfl, ?_⟩, rfl⟩ ?_
    · rw [hdiv.2.2.2.1]
      linarith
    · rintro _ ⟨j, hj, rfl⟩
      exact hj.2
  set ν₀ : Site l → ℂ :=
    (rootPath E (1 / 𝔪) (((l : ℝ) ^ 2) ^ (-aρ)) m g ω (k 0)).getD 0 with hν₀
  have hd : d = clData E (1 / 𝔪) m.im (gridX g (1 / 𝔪) (k 0) ω, s₀) ν₀ := by
    rw [← ht]
    exact stagePreE_zero _ _ _ _ _ _ _ _ _
  have hclose : ∀ x, m.im / 2 ≤ (ν₀ x).im ∧ (ν₀ x).im ≤ 3 * m.im / 2 := by
    intro x
    have hx := (hord.1 x).trans hΔ.2
    have hdν : d.ν x = ν₀ x / (m.im : ℂ) := by rw [hd]; rfl
    change ‖d.ν x - m / (m.im : ℂ)‖ ≤ 1 / 2 at hx
    rw [hdν, ← sub_div, norm_div, Complex.norm_real, Real.norm_of_nonneg hY0.le,
      div_le_iff₀ hY0] at hx
    have h5 := (Complex.abs_im_le_norm (ν₀ x - m)).trans hx
    rw [Complex.sub_im, abs_le] at h5
    exact ⟨by linarith [h5.1], by linarith [h5.2]⟩
  obtain ⟨ν, hν⟩ : ∃ ν, rootPath E (1 / 𝔪) (((l : ℝ) ^ 2) ^ (-aρ)) m g ω (k 0) = some ν := by
    refine Option.ne_none_iff_exists'.1 fun hnone => ?_
    have h0 := (hclose 0).1
    rw [hν₀, hnone] at h0
    simp only [Option.getD_none, Pi.zero_apply, Complex.zero_im] at h0
    linarith
  have hνν : ν₀ = ν := by rw [hν₀, hν, Option.getD_some]
  have hroot : IsPositiveRoot (respHam (gridX g (1 / 𝔪) (k 0) ω)) E (remVar (1 / 𝔪) s₀) ν := by
    have h := startDecay_pathRoot E (1 / 𝔪) _ m g ω (k 0) hν
    rwa [ht] at h
  have h𝔟1 : 1 < 𝔟 := by
    by_contra h
    have := Real.rpow_le_one h𝔟0.le (not_lt.1 h) (show (0 : ℝ) ≤ Ab by linarith)
    linarith
  have hRS : RootState (clData E (1 / 𝔪) m.im (gridX g (1 / 𝔪) (k 0) ω, s₀) ν) := by
    have h5 := rowBarrier_preRS (𝔟 := 𝔟) (ρ := ((l : ℝ) ^ 2) ^ (-aρ)) (E := E) (g := g)
      (ℰ := fun _ _ => (0 : Matrix (Site l) (Site l) ℝ)) (k := k) (ω := ω) (m := m)
      (fun _ _ => Matrix.isSymm_zero) hdiv.1 h𝔪0 hY0 h𝔟1 0
      (show (rootPath E (1 / 𝔪) (((l : ℝ) ^ 2) ^ (-aρ)) m g ω (k 0)).isSome by
        rw [hν]; rfl)
    rwa [stagePreE_zero, hν, Option.getD_some, ht] at h5
  rw [hνν] at hd hclose
  have hy : ∀ x, 1 / 2 ≤ (clData E (1 / 𝔪) m.im (gridX g (1 / 𝔪) (k 0) ω, s₀) ν).y x ∧
      (clData E (1 / 𝔪) m.im (gridX g (1 / 𝔪) (k 0) ω, s₀) ν).y x ≤ 3 / 2 := by
    intro x
    have e : (clData E (1 / 𝔪) m.im (gridX g (1 / 𝔪) (k 0) ω, s₀) ν).y x = (ν x).im / m.im :=
      Complex.div_ofReal_im _ _
    rw [e, le_div_iff₀ hY0, div_le_iff₀ hY0]
    exact ⟨by linarith [(hclose x).1], by linarith [(hclose x).2]⟩
  rw [ht, hd]
  exact hh h𝔪1 𝔟 h𝔟0 h𝔟2 h𝔪𝔟 l hl _ m.im E _ _ A B m h30 hcY hYC (hYC.trans hlin𝔪) _ ν
    hroot (fun x => (hclose x).1) hRS hy (↑Fam) (fun F hFm => hF.1 F hFm)

/-! ### The three estimates -/

/-- The first line of (14.3) [wa:spatial] before the first join at the rate `a_end`, over every
frame. -/
theorem start_spatial : FrameGen (fun U => ∀ t2 : Tier2, t2.OK → ∀ Ab : ℝ, 1 ≤ Ab →
    ∀ (B₀ DS aρ CF Cc : ℝ), Step5 B₀ DS aρ CF Cc → ∀ t6 : Tier6, t6.OK →
    StartLineF U Ab B₀ DS aρ CF t2 t6 (fun _ _ _ t8 c Fam d s =>
      SpatialFirst d Fam t6.aEnd t6.bS (capLen c.𝔟 c.s₀ s) t8.C)) := by
  intro U c₀ C₀ cf Cf cg hc₀ hC₀ _ _ _ hU t2 _ Ab hAb B₀ DS aρ CF Cc _ t6 h6
  obtain ⟨haS, haSE, hb0, hb1, -⟩ := h6
  have ha : 0 < t6.aEnd := haS.trans haSE
  refine startDecay_reduce hU hc₀ hC₀ Ab B₀ DS aρ CF hAb t2 t6 _ (2 * Real.exp t6.aEnd + 1)
    (by positivity) fun t8 hC => ?_
  have hAb0 : 0 < Ab := by linarith
  have hdAb : 0 < dExp / Ab := div_pos (by norm_num [dExp]) hAb0
  filter_upwards [startDecay_sqrtLog (32 * t6.aEnd) C₀ (by positivity) hC₀.le (half_pos hdAb),
    startDecay_expSmall (32 / c₀ ^ 2) C₀ 32 (δ := dExp / Ab / 4) (ε := 1) (by positivity) hC₀
      (by norm_num) (by positivity) one_pos] with 𝔪 hrate hsmall
  intro h𝔪1 𝔟 h𝔟0 h𝔟2 h𝔪𝔟 l _ _ Δ Y E j30 j31 A B mf _ hcY hYC hY𝔪 Z ν hroot hn hRS _ Fam hFam
  obtain ⟨hD1, hD2, hDlow, hR, hrem⟩ := startDecay_len h𝔪1 h𝔟0 h𝔟2 h𝔪𝔟 hAb
  change SpatialFirst (clData E (1 / 𝔪) Y (Z, dExp * Real.log 𝔟) ν) Fam t6.aEnd t6.bS
    (capLen 𝔟 (dExp * Real.log 𝔟) (dExp * Real.log 𝔟)) t8.C
  rw [hR]
  generalize hs : dExp * Real.log 𝔟 = s₀ at hroot hRS hrem ⊢
  generalize hDD : 𝔟 ^ dExp = D at hD1 hD2 hDlow hrem ⊢
  set d := clData E (1 / 𝔪) Y (Z, s₀) ν with hd
  set a := t6.aEnd with haa
  set b := t6.bS with hbb
  have h𝔪0 : 0 < 𝔪 := by linarith
  have hY0 : 0 < Y := hc₀.trans_le hcY
  have hD0 : 0 < D := by linarith
  have hsY : 0 < Real.sqrt Y := Real.sqrt_pos.2 hY0
  have hYD : Y ≤ 𝔪 * D := hY𝔪.trans (le_mul_of_one_le_right h𝔪0.le hD1)
  have hQ : 2 * a ≤ Real.sqrt D / (16 * Real.sqrt Y) :=
    startDecay_rate h𝔪0 hY0 hYC ha.le hrate hDlow
  have hr0 : ∀ x z, 0 ≤ rDist d D x z := fun x z =>
    div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)) hD0.le
  have hq1 : 1 ≤ Real.sqrt (Real.sqrt D) := by
    rw [Real.one_le_sqrt, Real.one_le_sqrt]
    exact hD1
  have hδ : 𝔪 ^ (dExp / Ab / 4) ≤ Real.sqrt (Real.sqrt D) := by
    have e : 𝔪 ^ (dExp / Ab / 4) = Real.sqrt (Real.sqrt (𝔪 ^ (dExp / Ab))) := by
      rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul h𝔪0.le, ← Real.rpow_mul h𝔪0.le]
      ring_nf
    rw [e]
    exact Real.sqrt_le_sqrt (Real.sqrt_le_sqrt hDlow)
  refine ⟨fun x => ?_, fun w hw F hF σ hσ => ?_⟩
  · obtain ⟨hP0, hP1, -⟩ := field_markov d hRS
    have hrows := startDecay_rows E 𝔪 Y D s₀ Z ν h𝔪0 hY0 hD0 hrem hYD hroot hn x
    have hmain := startDecay_weighted (r := fun z => rDist d D x z) (P := fun z => d.P x z)
      (hr0 x) (hP0 x) (hP1 x) (fun t => Real.exp (a * t ^ b)) (A := Real.exp a)
      (B := Real.exp a) (ρ := a) (r₀ := (Real.sqrt (Real.sqrt D))⁻¹)
      (Real.exp_pos _).le (Real.exp_pos _).le hQ (by positivity)
      (fun t ht htr => by
        refine Real.exp_le_exp.2 (mul_le_of_le_one_right ha.le
          (Real.rpow_le_one ht (htr.trans (inv_le_one_of_one_le₀ hq1)) hb0.le)))
      (fun t ht => by
        rw [← Real.exp_add]
        refine Real.exp_le_exp.2 ?_
        have h1 := mul_le_mul_of_nonneg_left (startDecay_rpowLe ht hb0 hb1) ha.le
        linarith) hrows
    have htail := startDecay_tail h𝔪0 hc₀ hcY hYC hD0 hD2 hδ
    have h2 : Real.exp a * Real.exp (-(Real.sqrt D / (16 * Real.sqrt Y) *
        (Real.sqrt (Real.sqrt D))⁻¹ / 2)) * (16 * 𝔪 * D / Y ^ 2) ≤ Real.exp a := by
      rw [mul_assoc]
      exact mul_le_of_le_one_right (Real.exp_pos _).le (htail.trans hsmall)
    refine hmain.trans ?_
    linarith
  · have hF1 := hFam F hF
    set sh := Real.sqrt d.h with hsh
    have hshD : sh = Y * Real.sqrt Y / (𝔪 * Real.sqrt D) :=
      startDecay_sqrtH E 𝔪 Y D s₀ Z ν h𝔪0 hY0 hD0 hrem
    have hsh0 : 0 ≤ sh := Real.sqrt_nonneg _
    set φ : Site l → ℝ := fun x => F x * sh / D with hφ
    have hφ0 : ∀ x, 0 ≤ φ x := fun x => div_nonneg (mul_nonneg (hF1.1 x) hsh0) hD0.le
    set Φ : Site l → ℝ := fun x => σ * a * ((1 + φ x) ^ b - 1) with hΦdef
    set δ : Site l → ℝ := fun x => σ * a * (φ x ^ b - ((1 + φ x) ^ b - 1)) with hδdef
    have hg : ∀ x, 0 ≤ φ x ^ b - ((1 + φ x) ^ b - 1) ∧ φ x ^ b - ((1 + φ x) ^ b - 1) ≤ 1 := by
      intro x
      have h1 := Real.rpow_add_le_add_rpow (p := b) zero_le_one (hφ0 x) hb0.le hb1.le
      rw [Real.one_rpow] at h1
      have h2 := Real.rpow_le_rpow (hφ0 x) (show φ x ≤ 1 + φ x by linarith) hb0.le
      exact ⟨by linarith, by linarith⟩
    have hsplit : expWeight d a b D σ F =
        diagonal (fun x => ((Real.exp (δ x) : ℝ) : ℂ)) *
          diagonal (fun x => ((Real.exp (Φ x) : ℝ) : ℂ)) := by
      rw [expWeight, diagonal_mul_diagonal]
      congr 1
      funext x
      rw [← Complex.ofReal_mul, ← Real.exp_add]
      congr 2
      simp only [hδdef, hΦdef, hφ, ← hsh]
      ring
    have hsplit' : expWeight d a b D (-σ) F =
        diagonal (fun x => ((Real.exp (-Φ x) : ℝ) : ℂ)) *
          diagonal (fun x => ((Real.exp (-δ x) : ℝ) : ℂ)) := by
      rw [expWeight, diagonal_mul_diagonal]
      congr 1
      funext x
      rw [← Complex.ofReal_mul, ← Real.exp_add]
      congr 2
      simp only [hδdef, hΦdef, hφ, ← hsh]
      ring
    -- the change of `Φ` along a bond
    set η := a * b * sh / D with hη
    have hη0 : 0 ≤ η := div_nonneg (mul_nonneg (mul_nonneg ha.le hb0.le) hsh0) hD0.le
    have hΦ : ∀ x z, hopping l x z ≠ 0 → |Φ x - Φ z| ≤ η := by
      intro x z hxz
      have h1 : |F x - F z| ≤ 1 :=
        (hF1.2 x z).trans (by exact_mod_cast startDecay_hopDist hxz)
      have h2 : |φ x - φ z| ≤ sh / D := by
        have e : φ x - φ z = (F x - F z) * (sh / D) := by simp only [hφ]; ring
        rw [e, abs_mul, abs_of_nonneg (div_nonneg hsh0 hD0.le)]
        exact mul_le_of_le_one_left (div_nonneg hsh0 hD0.le) h1
      have h3 := startDecay_lip hb0.le hb1.le (hφ0 x) (hφ0 z)
      have e : Φ x - Φ z = σ * a * ((1 + φ x) ^ b - (1 + φ z) ^ b) := by
        simp only [hΦdef]; ring
      have hσ1 : |σ| = 1 := by rcases hσ with rfl | rfl <;> simp
      rw [e, abs_mul, abs_mul, hσ1, one_mul, abs_of_pos ha]
      refine (mul_le_mul_of_nonneg_left (h3.trans (mul_le_mul_of_nonneg_left h2 hb0.le))
        ha.le).trans_eq ?_
      rw [hη]; ring
    have hrem' : Y * remVar (1 / 𝔪) s₀ = Y / (𝔪 * D) := by rw [hrem, mul_one_div]
    have hYβ1 : Y * remVar (1 / 𝔪) s₀ ≤ 1 := by
      rw [hrem', div_le_one (mul_pos h𝔪0 hD0)]
      exact hYD
    have h32 : 32 * η ≤ Y * remVar (1 / 𝔪) s₀ := by
      have hsD : 0 < Real.sqrt D := Real.sqrt_pos.2 hD0
      have h1 : 32 * a * Real.sqrt Y ≤ Real.sqrt D := by
        rw [le_div_iff₀ (by positivity)] at hQ
        linarith
      have h2 : 32 * a * b * Real.sqrt Y ≤ Real.sqrt D := by
        refine le_trans ?_ h1
        have h3 := mul_le_mul_of_nonneg_left hb1.le
          (show 0 ≤ 32 * a * Real.sqrt Y by positivity)
        linarith
      have e : 32 * η = Y / (𝔪 * D) * (32 * a * b * Real.sqrt Y / Real.sqrt D) := by
        rw [hη, hshD]
        field_simp
      rw [hrem', e]
      exact mul_le_of_le_one_right (div_nonneg hY0.le (mul_pos h𝔪0 hD0).le)
        ((div_le_one hsD).2 h2)
    have hconj := startDecay_conj E (1 / 𝔪) Y s₀ Z ν (one_div_pos.2 h𝔪0) hY0 hroot hn Φ η hη0
      (by linarith) h32 hΦ w hw
    rw [← hd] at hconj
    have hmid := startDecay_opSmul (w := w) (by linarith) hconj
    have hw2 : w * (2 / w) = 2 := by
      have : w ≠ 0 := by linarith
      field_simp
    rw [hw2] at hmid
    set t₁ := (1 + σ) * a / 2 with ht₁
    set t₂ := (1 - σ) * a / 2 with ht₂
    have hD1' : OpNormLe (diagonal (fun x => ((Real.exp (δ x) : ℝ) : ℂ))) (Real.exp t₁) := by
      refine startDecay_opDiag fun x => ?_
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      refine Real.exp_le_exp.2 ?_
      have h1 := mul_le_mul_of_nonneg_left (hg x).2 ha.le
      have h2 := mul_nonneg ha.le (hg x).1
      rcases hσ with rfl | rfl <;> simp only [hδdef, ht₁] <;> linarith
    have hD2' : OpNormLe (diagonal (fun x => ((Real.exp (-δ x) : ℝ) : ℂ))) (Real.exp t₂) := by
      refine startDecay_opDiag fun x => ?_
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      refine Real.exp_le_exp.2 ?_
      have h1 := mul_le_mul_of_nonneg_left (hg x).2 ha.le
      have h2 := mul_nonneg ha.le (hg x).1
      rcases hσ with rfl | rfl <;> simp only [hδdef, ht₂] <;> linarith
    have hprod := loc_op_mul (loc_op_mul hD1' hmid) hD2'
    have e : expWeight d a b D σ F * ((w : ℂ) • passiveC d.C w) * expWeight d a b D (-σ) F =
        diagonal (fun x => ((Real.exp (δ x) : ℝ) : ℂ)) *
          ((w : ℂ) • (diagonal (fun x => ((Real.exp (Φ x) : ℝ) : ℂ)) * passiveC d.C w *
            diagonal (fun x => ((Real.exp (-Φ x) : ℝ) : ℂ)))) *
          diagonal (fun x => ((Real.exp (-δ x) : ℝ) : ℂ)) := by
      rw [hsplit, hsplit']
      simp only [Matrix.mul_assoc, Matrix.smul_mul, Matrix.mul_smul]
    rw [e]
    refine startDecay_opMono (by positivity) hprod ?_
    have h2 : Real.exp t₁ * 2 * Real.exp t₂ = 2 * Real.exp a := by
      have h3 : t₁ + t₂ = a := by rw [ht₁, ht₂]; ring
      rw [← h3, Real.exp_add]
      ring
    rw [h2]
    linarith

/-- The row line of §14.5 before the first join, over every frame, for any `τ, b, δ, ζ₋`. -/
theorem start_row : FrameGen (fun U => ∀ t2 : Tier2, t2.OK → ∀ Ab : ℝ, 1 ≤ Ab →
    ∀ (B₀ DS aρ CF Cc : ℝ), Step5 B₀ DS aρ CF Cc → ∀ t6 : Tier6, t6.OK →
    StartLineF U Ab B₀ DS aρ CF t2 t6 (fun _ _ _ _ c _ d s =>
      RowLine d c.𝔪 c.side c.DS (capLen c.𝔟 c.s₀ s) t6.δR (zetaRamp t6.ζm s s) t6.bS t6.τ
        c.j30 s 1)) := by
  intro U c₀ C₀ cf Cf cg hc₀ hC₀ _ _ _ hU t2 _ Ab hAb B₀ DS aρ CF Cc h5 t6 h6
  obtain ⟨-, -, hb0, hb1, -, hτ, hδ, hζ, hζ1, -⟩ := h6
  have hDS : 0 < DS := h5.2.1
  refine startDecay_reduce hU hc₀ hC₀ Ab B₀ DS aρ CF hAb t2 t6 _ 1 one_pos fun t8 _ => ?_
  have hAb0 : 0 < Ab := by linarith
  have hdAb : 0 < dExp / Ab := div_pos (by norm_num [dExp]) hAb0
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = t6.δR * t6.ζm := ⟨_, rfl⟩
  have hκ0 : 0 < κ := hκ ▸ mul_pos hδ hζ
  have hκb : 0 < κ ^ t6.bS := Real.rpow_pos_of_pos hκ0 _
  obtain ⟨F, hF0, hF⟩ : ∃ F : ℝ, 0 < F ∧ ∀ t : ℝ, 0 ≤ t → t ^ (800 : ℕ) ≤ F * Real.exp t := by
    refine ⟨((800 : ℕ).factorial : ℝ), by exact_mod_cast Nat.factorial_pos _, fun t ht => ?_⟩
    have h := Real.pow_div_factorial_le_exp t ht 800
    rwa [div_le_iff₀ (by exact_mod_cast Nat.factorial_pos _), mul_comm] at h
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = 1 + 2 * κ ^ t6.bS + 2 * t6.τ * κ ^ t6.bS := ⟨_, rfl⟩
  have hρ0 : 0 < ρ := by rw [hρ]; positivity
  have hin0 : Filter.Tendsto (fun x : ℝ => κ ^ (800 : ℕ) * Real.exp (2 * t6.τ * κ ^ t6.bS) *
      x ^ (-(dExp / Ab))) Filter.atTop (nhds 0) := by
    simpa using (tendsto_rpow_neg_atTop hdAb).const_mul
      (κ ^ (800 : ℕ) * Real.exp (2 * t6.τ * κ ^ t6.bS))
  have hbig : Filter.Tendsto (fun x : ℝ => x ^ (DS + 4)) Filter.atTop Filter.atTop :=
    tendsto_rpow_atTop (by linarith)
  filter_upwards [startDecay_sqrtLog (32 * ρ) C₀ (by positivity) hC₀.le (half_pos hdAb),
    startDecay_expSmall (32 / c₀ ^ 2) C₀ 32 (δ := dExp / Ab / 4) (ε := 1) (by positivity) hC₀
      (by norm_num) (by positivity) one_pos,
    startDecay_expSmall (κ ^ (800 : ℕ) * F * Real.exp (2 * t6.τ * κ ^ t6.bS) * (32 / c₀ ^ 2))
      C₀ 32 (δ := dExp / Ab / 4) (ε := 1 / 2) (by positivity) hC₀ (by norm_num) (by positivity)
      one_half_pos,
    hin0.eventually_le_const (show (0 : ℝ) < 1 / 2 by norm_num),
    hbig.eventually_ge_atTop (9 / 2 * Real.exp (2 * κ ^ t6.bS)),
    Real.tendsto_log_atTop.eventually_ge_atTop 1] with 𝔪 hrate hsmall htest hin hDSbig hlog
  intro h𝔪1 𝔟 h𝔟0 h𝔟2 h𝔪𝔟 l _ _ Δ Y E j30 j31 A B mf h30 hcY hYC hY𝔪 Z ν hroot hn hRS hy Fam _
  obtain ⟨hD1, hD2, hDlow, hR, hrem⟩ := startDecay_len h𝔪1 h𝔟0 h𝔟2 h𝔪𝔟 hAb
  have h𝔪0 : 0 < 𝔪 := by linarith
  have hj : ¬ j30 ≤ dExp * Real.log 𝔟 := by
    intro h
    have h1 : Real.log 𝔟 ≤ Real.log 2 + Real.log 𝔪 := by
      rw [← Real.log_mul two_ne_zero h𝔪0.ne']
      exact Real.log_le_log h𝔟0 h𝔟2
    have h2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
    have h3 : dExp * Real.log 𝔟 ≤ dExp * (2 * Real.log 𝔪) :=
      mul_le_mul_of_nonneg_left (by linarith) (by norm_num [dExp])
    have h4 : dExp * (2 * Real.log 𝔪) < 30 * Real.log 𝔪 := by
      have h5 : dExp * 2 < 30 := by norm_num [dExp]
      have := mul_lt_mul_of_pos_right h5 (show 0 < Real.log 𝔪 by linarith)
      linarith
    linarith
  change RowLine (clData E (1 / 𝔪) Y (Z, dExp * Real.log 𝔟) ν) 𝔪 l DS
    (capLen 𝔟 (dExp * Real.log 𝔟) (dExp * Real.log 𝔟)) t6.δR
    (zetaRamp t6.ζm (dExp * Real.log 𝔟) (dExp * Real.log 𝔟)) t6.bS t6.τ j30
    (dExp * Real.log 𝔟) 1
  have hζr : zetaRamp t6.ζm (dExp * Real.log 𝔟) (dExp * Real.log 𝔟) = t6.ζm := by
    simp [zetaRamp, min_eq_right hζ1]
  rw [hR, hζr]
  generalize hs : dExp * Real.log 𝔟 = s₀ at hroot hRS hrem hy hj ⊢
  generalize hDD : 𝔟 ^ dExp = D at hD1 hD2 hDlow hrem ⊢
  set d := clData E (1 / 𝔪) Y (Z, s₀) ν with hd
  set b := t6.bS with hbb
  set τ := t6.τ with hττ
  have hY0 : 0 < Y := hc₀.trans_le hcY
  have hD0 : 0 < D := by linarith
  have hsY : 0 < Real.sqrt Y := Real.sqrt_pos.2 hY0
  have hYD : Y ≤ 𝔪 * D := hY𝔪.trans (le_mul_of_one_le_right h𝔪0.le hD1)
  have hQρ : 2 * ρ ≤ Real.sqrt D / (16 * Real.sqrt Y) :=
    startDecay_rate h𝔪0 hY0 hYC hρ0.le hrate hDlow
  have hQ0 : 0 ≤ Real.sqrt D / (16 * Real.sqrt Y) := by positivity
  have hr0 : ∀ x z, 0 ≤ rDist d D x z := fun x z =>
    div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)) hD0.le
  set q := Real.sqrt (Real.sqrt D) with hq
  have hq1 : 1 ≤ q := by
    rw [hq, Real.one_le_sqrt, Real.one_le_sqrt]
    exact hD1
  have hq4 : q ^ 4 = D := by
    have h1 : q ^ 2 = Real.sqrt D := Real.sq_sqrt (Real.sqrt_nonneg _)
    calc q ^ 4 = (q ^ 2) ^ 2 := by ring
      _ = D := by rw [h1, Real.sq_sqrt hD0.le]
  have hr₀1 : q⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hq1
  have hr₀800 : q⁻¹ ^ (800 : ℕ) ≤ 𝔪 ^ (-(dExp / Ab)) := by
    have h1 : q⁻¹ ^ (800 : ℕ) = D⁻¹ ^ (200 : ℕ) := by
      rw [show (800 : ℕ) = 4 * 200 by norm_num, pow_mul, inv_pow, hq4]
    have h2 : D⁻¹ ^ (200 : ℕ) ≤ D⁻¹ :=
      pow_le_of_le_one (inv_nonneg.2 hD0.le) (inv_le_one_of_one_le₀ hD1) (by norm_num)
    have h3 : D⁻¹ ≤ 𝔪 ^ (-(dExp / Ab)) := by
      rw [Real.rpow_neg h𝔪0.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos h𝔪0 _) hDlow
    rw [h1]
    exact h2.trans h3
  have hδ4 : 𝔪 ^ (dExp / Ab / 4) ≤ q := by
    have e : 𝔪 ^ (dExp / Ab / 4) = Real.sqrt (Real.sqrt (𝔪 ^ (dExp / Ab))) := by
      rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul h𝔪0.le, ← Real.rpow_mul h𝔪0.le]
      ring_nf
    rw [e]
    exact Real.sqrt_le_sqrt (Real.sqrt_le_sqrt hDlow)
  have htail := startDecay_tail h𝔪0 hc₀ hcY hYC hD0 hD2 hδ4
  obtain ⟨hP0, hP1, -⟩ := field_markov d hRS
  have hrows := fun x => startDecay_rows E 𝔪 Y D s₀ Z ν h𝔪0 hY0 hD0 hrem hYD hroot hn x
  have hκr : ∀ t : ℝ, 0 ≤ t → (t6.δR * t6.ζm * t) ^ b = κ ^ b * t ^ b := fun t ht => by
    rw [← hκ, Real.mul_rpow hκ0.le ht]
  -- the weight `h²`
  have hH : ∀ x, ∑ z, rowH t6.δR t6.ζm b (rDist d D x z) ^ 2 * d.P x z ≤
      2 * Real.exp (2 * κ ^ b) := by
    intro x
    have hρ1 : 2 * (2 * κ ^ b) ≤ Real.sqrt D / (16 * Real.sqrt Y) := by
      have h1 : 0 ≤ 2 * τ * κ ^ b := by positivity
      linarith
    have hmain := startDecay_weighted (r := fun z => rDist d D x z) (P := fun z => d.P x z)
      (hr0 x) (hP0 x) (hP1 x) (fun t => rowH t6.δR t6.ζm b t ^ 2) (A := Real.exp (2 * κ ^ b))
      (B := Real.exp (2 * κ ^ b)) (ρ := 2 * κ ^ b) (r₀ := q⁻¹)
      (Real.exp_pos _).le (Real.exp_pos _).le hρ1 hQ0
      (fun t ht htr => by
        rw [rowH, hκr t ht, ← Real.exp_natCast_mul]
        refine Real.exp_le_exp.2 ?_
        have h1 := mul_le_mul_of_nonneg_left
          (Real.rpow_le_one ht (htr.trans hr₀1) hb0.le) hκb.le
        push_cast
        linarith)
      (fun t ht => by
        rw [rowH, hκr t ht, ← Real.exp_natCast_mul, ← Real.exp_add]
        refine Real.exp_le_exp.2 ?_
        have h1 := mul_le_mul_of_nonneg_left (startDecay_rpowLe ht hb0 hb1) hκb.le
        push_cast
        linarith) (hrows x)
    have h2 : Real.exp (2 * κ ^ b) * Real.exp (-(Real.sqrt D / (16 * Real.sqrt Y) *
        q⁻¹ / 2)) * (16 * 𝔪 * D / Y ^ 2) ≤ Real.exp (2 * κ ^ b) := by
      rw [mul_assoc]
      exact mul_le_of_le_one_right (Real.exp_pos _).le (htail.trans hsmall)
    refine hmain.trans ?_
    linarith
  refine ⟨?_, fun x => ?_, fun h => absurd h hj⟩
  · have hβ0 : 0 < d.β := hRS.1
    have hx : ∀ x, ∑ z, rowH t6.δR t6.ζm b (rDist d D x z) ^ 2 * ‖d.C x z‖ ^ 2 ≤
        d.β * (9 / 2 * Real.exp (2 * κ ^ b)) := by
      intro x
      have e : ∑ z, rowH t6.δR t6.ζm b (rDist d D x z) ^ 2 * ‖d.C x z‖ ^ 2 =
          d.β * d.y x ^ 2 * ∑ z, rowH t6.δR t6.ζm b (rDist d D x z) ^ 2 * d.P x z := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [startDecay_sqC E (1 / 𝔪) Y s₀ Z ν (one_div_pos.2 h𝔪0) hY0 hroot]
        ring
      have hy2 : d.y x ^ 2 ≤ (3 / 2) ^ 2 :=
        pow_le_pow_left₀ (by linarith [(hy x).1]) (hy x).2 2
      rw [e]
      have h1 : d.β * d.y x ^ 2 ≤ d.β * (3 / 2) ^ 2 := mul_le_mul_of_nonneg_left hy2 hβ0.le
      refine (mul_le_mul h1 (hH x) (Finset.sum_nonneg fun z _ =>
        mul_nonneg (sq_nonneg _) (hP0 x z)) (by positivity)).trans_eq ?_
      ring
    have hcard : (Finset.univ : Finset (Site l)).card = l * l := by
      rw [Finset.card_univ, Fintype.card_prod, ZMod.card]
    have hsum := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => hx x
    rw [Finset.sum_const, hcard, nsmul_eq_mul] at hsum
    have hl0 : (0 : ℝ) < l := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne l)
    rw [div_le_iff₀ (mul_pos (pow_pos hl0 2) hβ0)]
    refine hsum.trans ?_
    have h1 := mul_le_mul_of_nonneg_left hDSbig
      (show (0 : ℝ) ≤ (l : ℝ) ^ 2 * d.β by positivity)
    push_cast
    nlinarith
  · have hρ2 : 2 * (1 + 2 * τ * κ ^ b) ≤ Real.sqrt D / (16 * Real.sqrt Y) := by
      have h1 : 0 ≤ 2 * κ ^ b := by positivity
      linarith
    have hwt : ∀ t : ℝ, 0 ≤ t → rowWt t6.δR t6.ζm b τ t ^ 2 =
        (κ * t) ^ (800 : ℕ) * Real.exp (2 * τ * κ ^ b * t ^ b) := by
      intro t ht
      rw [rowWt, rowH, mul_pow, ← pow_mul, ← Real.exp_mul, ← Real.exp_natCast_mul, hκr t ht, ← hκ]
      congr 2
      push_cast
      ring
    have hmain := startDecay_weighted (r := fun z => rDist d D x z) (P := fun z => d.P x z)
      (hr0 x) (hP0 x) (hP1 x) (fun t => rowWt t6.δR t6.ζm b τ t ^ 2)
      (A := κ ^ (800 : ℕ) * Real.exp (2 * τ * κ ^ b) * 𝔪 ^ (-(dExp / Ab)))
      (B := κ ^ (800 : ℕ) * F * Real.exp (2 * τ * κ ^ b)) (ρ := 1 + 2 * τ * κ ^ b) (r₀ := q⁻¹)
      (by have := Real.rpow_nonneg h𝔪0.le (-(dExp / Ab)); positivity) (by positivity) hρ2 hQ0
      (fun t ht htr => by
        rw [hwt t ht, mul_pow]
        have h1 : t ^ (800 : ℕ) ≤ 𝔪 ^ (-(dExp / Ab)) :=
          (pow_le_pow_left₀ ht htr 800).trans hr₀800
        have h2 : Real.exp (2 * τ * κ ^ b * t ^ b) ≤ Real.exp (2 * τ * κ ^ b) :=
          Real.exp_le_exp.2 (mul_le_of_le_one_right (by positivity)
            (Real.rpow_le_one ht (htr.trans hr₀1) hb0.le))
        calc κ ^ (800 : ℕ) * t ^ (800 : ℕ) * Real.exp (2 * τ * κ ^ b * t ^ b)
            ≤ κ ^ (800 : ℕ) * 𝔪 ^ (-(dExp / Ab)) * Real.exp (2 * τ * κ ^ b) :=
              mul_le_mul (mul_le_mul_of_nonneg_left h1 (by positivity)) h2 (Real.exp_pos _).le
                (mul_nonneg (by positivity) (Real.rpow_nonneg h𝔪0.le _))
          _ = _ := by ring)
      (fun t ht => by
        rw [hwt t ht, mul_pow]
        have h1 := hF t ht
        have h2 : Real.exp (2 * τ * κ ^ b * t ^ b) ≤
            Real.exp (2 * τ * κ ^ b) * Real.exp (2 * τ * κ ^ b * t) := by
          rw [← Real.exp_add]
          refine Real.exp_le_exp.2 ?_
          have h3 := mul_le_mul_of_nonneg_left (startDecay_rpowLe ht hb0 hb1)
            (show 0 ≤ 2 * τ * κ ^ b by positivity)
          linarith
        have e : Real.exp ((1 + 2 * τ * κ ^ b) * t) =
            Real.exp t * Real.exp (2 * τ * κ ^ b * t) := by
          rw [← Real.exp_add]; ring_nf
        calc κ ^ (800 : ℕ) * t ^ (800 : ℕ) * Real.exp (2 * τ * κ ^ b * t ^ b)
            ≤ κ ^ (800 : ℕ) * (F * Real.exp t) *
              (Real.exp (2 * τ * κ ^ b) * Real.exp (2 * τ * κ ^ b * t)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left h1 (by positivity)) h2 (Real.exp_pos _).le
                (mul_nonneg (by positivity) (mul_nonneg hF0.le (Real.exp_pos _).le))
          _ = _ := by rw [e]; ring) (hrows x)
    have h2 : κ ^ (800 : ℕ) * F * Real.exp (2 * τ * κ ^ b) *
        Real.exp (-(Real.sqrt D / (16 * Real.sqrt Y) * q⁻¹ / 2)) * (16 * 𝔪 * D / Y ^ 2) ≤
        1 / 2 := by
      rw [mul_assoc]
      refine (mul_le_mul_of_nonneg_left htail (by positivity)).trans (le_of_eq_of_le ?_ htest)
      ring
    refine hmain.trans ?_
    linarith

/-- The displacement line of §14.4 before the first join, over every frame, for any `n₀ ≥ 1`, `K₀
> 0`. -/
theorem start_displ : FrameGen (fun U => ∀ t2 : Tier2, t2.OK → ∀ Ab : ℝ, 1 ≤ Ab →
    ∀ (B₀ DS aρ CF Cc : ℝ), Step5 B₀ DS aρ CF Cc → ∀ t6 : Tier6, t6.OK →
    ∀ (n₀ : ℕ) (K₀ : ℝ), 1 ≤ n₀ → 0 < K₀ →
    StartLineF U Ab B₀ DS aρ CF t2 t6 (fun _ _ _ _ c _ d s =>
      DisplLine d (capLen c.𝔟 c.s₀ s) K₀ n₀ 1)) := by
  intro U c₀ C₀ cf Cf cg hc₀ hC₀ _ _ _ hU t2 _ Ab hAb B₀ DS aρ CF Cc _ t6 _ n₀ K₀ _ hK₀
  refine startDecay_reduce hU hc₀ hC₀ Ab B₀ DS aρ CF hAb t2 t6 _ 1 one_pos fun t8 _ => ?_
  obtain ⟨𝔪₀, h⟩ := displacementStart_start c₀ C₀ Ab B₀ K₀ n₀ hc₀ hC₀ hAb hK₀
  filter_upwards [Filter.eventually_ge_atTop 𝔪₀] with 𝔪 h𝔪
  intro _ 𝔟 h𝔟0 h𝔟2 h𝔪𝔟 l _ hl Δ Y E j30 j31 A B mf _ hcY hYC _ Z ν hroot _ _ hy Fam _ j hj1 hjn x
  have h1 := h 𝔪 𝔟 h𝔪 h𝔟0 h𝔟2 h𝔪𝔟 l hl E Y hcY hYC Z ν hroot hy j hj1 hjn x
  have hj : (1 : ℝ) ≤ (j : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast hj1)
  have h2 := mul_le_mul_of_nonneg_right hj hK₀.le
  rw [one_mul] at h2 ⊢
  exact h1.trans h2

end Anderson2D.Stage
