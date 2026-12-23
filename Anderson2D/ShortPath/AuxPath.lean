module

public import Anderson2D.HostWarm.AuxRun
public import Anderson2D.ShortPath.First
public import Anderson2D.ShortPath.Rank
public import Anderson2D.WarmEnd.TermRun

/-!
# The auxiliary run of a path

The ordinary run with its lines and the auxiliary run of one path, §28.5.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Warm Anderson2D.CommonJump Anderson2D.Return
open Anderson2D.Stage Anderson2D.PathWarm Anderson2D.Lists Anderson2D.Regrade Anderson2D.RLists
open scoped ENNReal ComplexOrder
open Anderson2D.Assign

noncomputable section

namespace Anderson2D.ShortPath

/-! ### The conditions at the end of the warm run -/

section State

variable {l : ℕ} [NeZero l]

/-- An operator bound passes to a constant of larger size. -/
private theorem auxPath_op_mono {M : Matrix (Site l) (Site l) ℂ} {t t' : ℝ} (h : OpNormLe M t)
    (htt : |t| ≤ t') : OpNormLe M t' := fun x =>
  (h x).trans (mul_le_mul_of_nonneg_right
    ((sq_abs t).symm.le.trans (pow_le_pow_left₀ (abs_nonneg t) htt 2))
    (Finset.sum_nonneg fun _ _ => sq_nonneg _))

/-- A mixed bound with a larger constant. -/
private theorem auxPath_mix_mono {c : Site l → ℝ} (hc : ∀ x, 0 ≤ c x)
    {M : Matrix (Site l) (Site l) ℂ} {t t' : ℝ} (h : MixLe c M t) (ht : t ≤ t') : MixLe c M t' :=
  fun x => (h x).trans (mul_le_mul_of_nonneg_right ht (by
    unfold wNorm
    exact Real.rpow_nonneg (Finset.sum_nonneg fun a _ =>
      mul_nonneg (Real.rpow_nonneg (hc a) _) (Real.rpow_nonneg (norm_nonneg _) _)) _))

/-- `C⁻¹ = R⁻¹G⁻¹R⁻¹`: at `1/2 ≤ y` an inverse bound `‖G⁻¹‖ ≤ t` gives `‖C⁻¹‖ ≤ 2t/β`. -/
private theorem auxPath_inv {d : RespData l} (hβ : 0 < d.β) (hy : ∀ x, 1 / 2 ≤ d.y x)
    (hdet : IsUnit d.G.det) {t : ℝ} (h : OpNormLe d.G⁻¹ t) :
    IsUnit d.C.det ∧ OpNormLe d.C⁻¹ (2 * t / d.β) := by
  have hy0 : ∀ x, 0 < d.y x := fun x => by linarith [hy x]
  obtain ⟨r, hr⟩ : ∃ r : Site l → ℝ, ∀ x, r x = Real.sqrt (d.y x) := ⟨_, fun _ => rfl⟩
  have hr0 : ∀ x, 0 < r x := fun x => by rw [hr]; exact Real.sqrt_pos.2 (hy0 x)
  have hr2 : ∀ x, r x ^ 2 = d.y x := fun x => by rw [hr, Real.sq_sqrt (hy0 x).le]
  have hC : d.C = diagonal (fun a => ((d.β * r a : ℝ) : ℂ)) * d.G *
      diagonal (fun a => ((r a : ℝ) : ℂ)) := by
    ext a b
    simp only [RespData.C, mul_diagonal, diagonal_mul, of_apply, hr]
    push_cast
    ring
  have hu1 : ∀ x, ((d.β * r x : ℝ) : ℂ) ≠ 0 := fun x =>
    Complex.ofReal_ne_zero.2 (mul_pos hβ (hr0 x)).ne'
  have hu2 : ∀ x, ((r x : ℝ) : ℂ) ≠ 0 := fun x => Complex.ofReal_ne_zero.2 (hr0 x).ne'
  have hCdet : IsUnit d.C.det := by
    rw [hC, det_mul, det_mul, det_diagonal, det_diagonal]
    exact ((IsUnit.mk0 _ (Finset.prod_ne_zero_iff.2 fun a _ => hu1 a)).mul hdet).mul
      (IsUnit.mk0 _ (Finset.prod_ne_zero_iff.2 fun a _ => hu2 a))
  have hCi : d.C⁻¹ = diagonal (fun a => ((r a : ℝ) : ℂ)⁻¹) * d.G⁻¹ *
      diagonal (fun a => ((d.β * r a : ℝ) : ℂ)⁻¹) := by
    refine Matrix.inv_eq_right_inv ?_
    have e1 : diagonal (fun a => ((r a : ℝ) : ℂ)) * diagonal (fun a => ((r a : ℝ) : ℂ)⁻¹) = 1 := by
      rw [diagonal_mul_diagonal, ← diagonal_one]
      exact congrArg diagonal (funext fun x => mul_inv_cancel₀ (hu2 x))
    have e2 : diagonal (fun a => ((d.β * r a : ℝ) : ℂ)) *
        diagonal (fun a => ((d.β * r a : ℝ) : ℂ)⁻¹) = 1 := by
      rw [diagonal_mul_diagonal, ← diagonal_one]
      exact congrArg diagonal (funext fun x => mul_inv_cancel₀ (hu1 x))
    rw [hC]
    calc _ = diagonal (fun a => ((d.β * r a : ℝ) : ℂ)) * (d.G *
          (diagonal (fun a => ((r a : ℝ) : ℂ)) * diagonal (fun a => ((r a : ℝ) : ℂ)⁻¹)) * d.G⁻¹) *
          diagonal (fun a => ((d.β * r a : ℝ) : ℂ)⁻¹) := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [e1, Matrix.mul_one, mul_nonsing_inv _ hdet, Matrix.mul_one, e2]
  refine ⟨hCdet, fun v => ?_⟩
  have hinv : ∀ x, (r x ^ 2)⁻¹ ≤ 2 := fun x => by
    rw [hr2]
    exact inv_le_of_inv_le₀ two_pos (by linarith [hy x])
  obtain ⟨w, hw⟩ : ∃ w : Site l → ℂ, w = diagonal (fun a => ((d.β * r a : ℝ) : ℂ)⁻¹) *ᵥ v :=
    ⟨_, rfl⟩
  have h1 : ∑ x, ‖w x‖ ^ 2 ≤ 2 / d.β ^ 2 * ∑ x, ‖v x‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [hw, mulVec_diagonal, norm_mul, mul_pow, norm_inv,
      Complex.norm_of_nonneg (mul_pos hβ (hr0 x)).le]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    rw [inv_pow, mul_pow, mul_inv, div_eq_mul_inv, mul_comm (2 : ℝ)]
    exact mul_le_mul_of_nonneg_left (hinv x) (by positivity)
  have h2 : ∑ x, ‖(d.C⁻¹ *ᵥ v) x‖ ^ 2 ≤ 2 * ∑ x, ‖(d.G⁻¹ *ᵥ w) x‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [hCi, ← mulVec_mulVec, ← hw, ← mulVec_mulVec, mulVec_diagonal, norm_mul, mul_pow, norm_inv,
      Complex.norm_of_nonneg (hr0 x).le, inv_pow]
    exact mul_le_mul_of_nonneg_right (hinv x) (sq_nonneg _)
  calc ∑ x, ‖(d.C⁻¹ *ᵥ v) x‖ ^ 2 ≤ 2 * (t ^ 2 * (2 / d.β ^ 2 * ∑ x, ‖v x‖ ^ 2)) :=
        h2.trans (mul_le_mul_of_nonneg_left ((h w).trans
          (mul_le_mul_of_nonneg_left h1 (sq_nonneg _))) two_pos.le)
    _ = (2 * t / d.β) ^ 2 * ∑ x, ‖v x‖ ^ 2 := by ring

/-- (26.2) [low:B:2], (26.3) [low:B:3] and the pencil bound at one state with a positive root, from
the bounds of Proposition 16 [tw:warm] and the late lines at a time `s ≥ 51 log 𝔪`. -/
private theorem auxPath_endState {d d₀ : RespData l} {Bs CP Cx C Cst 𝔪 𝔟 Δ aS bS s : ℝ} {m : ℂ}
    {Fam : Set (Site l → ℝ)} {Mo : ℕ} {Cm : ℕ → ℝ} (h𝔪 : 16 ≤ 𝔪) (h𝔟 : 1 < 𝔟) (h𝔟2 : 𝔟 ≤ 2 * 𝔪)
    (hlog : max 1 (2 * |C| * Real.sqrt Cst) ≤ Real.log 𝔪) (hΔ : Δ ≤ 1 / 2)
    (hQ : 𝔟 ^ (-(dExp / 10000)) ≤ 1 / 2) (hcap : 𝔟 ^ (-(bjExp - 4 * aExp)) ≤ 1 / 16)
    (hCP : 0 < CP) (hB : Bs + 1 ≤ Cst) (hP : 4 * CP ≤ Cst) (hx : Cx ≤ Cst) (hd : RootState d)
    (hG : TwGood d d₀ m s 𝔪 𝔟 Bs CP C Δ aS bS Fam Mo Cm) (hs : 51 * Real.log 𝔪 ≤ s)
    (hL : LateLines d 𝔪 𝔟 s Cx) : EndState d Cst 𝔪 𝔟 := by
  have h𝔪0 : 0 < 𝔪 := by linarith
  have h𝔟0 : 0 < 𝔟 := by linarith
  have hΛ1 : 1 ≤ Real.log 𝔪 := (le_max_left _ _).trans hlog
  have hΛ2 : 2 * |C| * Real.sqrt Cst ≤ Real.log 𝔪 := (le_max_right _ _).trans hlog
  obtain ⟨hO, hTB, -, -⟩ := hG
  obtain ⟨-, -, -, hO4, -, hO6, -, hO8, -, hO10, hO11, -⟩ := hO
  obtain ⟨hL1, hL2, hL3, hL4⟩ := hL
  have hy : ∀ x, 1 / 2 ≤ d.y x ∧ d.y x ≤ 2 := fun x => by
    have := abs_le.1 ((hTB.1 x).trans hΔ)
    constructor <;> linarith
  -- the positive solution
  have hroot : SrcRoot d := by
    obtain ⟨hC1, hC2⟩ := conjPassiveCol_lap d hd
    obtain ⟨hβ, hm, H, E, hH, hν, hG⟩ := hd
    refine ⟨hm, hβ, fun x => hν.2.2 x, fun x => ?_, hC1, ?_⟩
    · rw [hG]; exact hν.2.1 x
    · rw [hC2, Complex.ofReal_one, mul_one]
  obtain ⟨hm, hβ, -, -, -, -⟩ := id hroot
  have hc : ∀ x, 0 ≤ d.mass x := fun x => mul_nonneg (div_nonneg hβ.le hm.le) (sq_nonneg _)
  -- `A(s) ≤ 2𝔟^a`
  have ha : 1 ≤ 𝔟 ^ aExp := Real.one_le_rpow h𝔟.le (by norm_num [aExp])
  have hA0 : 0 ≤ twA 𝔪 𝔟 (dExp * Real.log 𝔟) s := by unfold twA; positivity
  have hA : twA 𝔪 𝔟 (dExp * Real.log 𝔟) s ≤ 2 * 𝔟 ^ aExp := by
    have hlb : Real.log 𝔟 ≤ 2 * Real.log 𝔪 := by
      calc Real.log 𝔟 ≤ Real.log (𝔪 ^ 2) := Real.log_le_log h𝔟0 (by nlinarith)
        _ = 2 * Real.log 𝔪 := by rw [Real.log_pow]; norm_num
    have h1 : 𝔪 ^ (0.23 : ℝ) * Real.exp (-(s - dExp * Real.log 𝔟) / 100) ≤ 1 := by
      have e3 : (dExp : ℝ) = 1e-10 := by norm_num [dExp]
      rw [Real.rpow_def_of_pos h𝔪0, ← Real.exp_add]
      refine Real.exp_le_one_iff.2 ?_
      rw [e3]
      linarith
    unfold twA
    linarith
  -- `J₀ ≤ C_st`
  have hJ : d.J 0 ≤ Cst := by
    refine hO6.trans (le_trans ?_ hB)
    have h1 : 𝔟 ^ (-bjExp) * twA 𝔪 𝔟 (dExp * Real.log 𝔟) s ^ 4 ≤ 1 := by
      have e : 𝔟 ^ (-bjExp) * (𝔟 ^ aExp) ^ 4 = 𝔟 ^ (-(bjExp - 4 * aExp)) := by
        rw [← Real.rpow_natCast (𝔟 ^ aExp) 4, ← Real.rpow_mul h𝔟0.le, ← Real.rpow_add h𝔟0]
        congr 1; push_cast; ring
      have h2 : 0 ≤ 𝔟 ^ (-bjExp) := (Real.rpow_pos_of_pos h𝔟0 _).le
      calc 𝔟 ^ (-bjExp) * twA 𝔪 𝔟 (dExp * Real.log 𝔟) s ^ 4
          ≤ 𝔟 ^ (-bjExp) * (2 * 𝔟 ^ aExp) ^ 4 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hA0 hA 4) h2
        _ = 16 * (𝔟 ^ (-bjExp) * (𝔟 ^ aExp) ^ 4) := by ring
        _ ≤ 1 := by rw [e]; linarith
    unfold twBflat
    linarith
  have hJ0 : 0 ≤ d.J 0 := Real.iSup_nonneg fun a => Finset.sum_nonneg fun b _ =>
    mul_nonneg (mul_nonneg (hc b) (by simp)) (sq_nonneg _)
  obtain ⟨hdet, hinv⟩ := auxPath_inv hβ (fun x => (hy x).1) hL2 hL3
  refine ⟨hroot, hy, auxPath_op_mono hO4 ?_, hJ, auxPath_mix_mono hc (hL1 hs) hx,
    auxPath_op_mono hO8 ?_, fun w hw x => (hO10 w hw x).trans (by linarith),
    fun w hw => auxPath_mix_mono hc (hO11 w hw) ?_, hdet, auxPath_op_mono hinv ?_⟩
  · rw [abs_of_nonneg (Real.rpow_nonneg h𝔟0.le _)]
    exact hQ
  · -- the constant of the drift insertion against one logarithm
    have h1 : |C * (1 + Real.log 𝔪) * Real.sqrt (d.J 0 / d.m)| =
        |C| * (1 + Real.log 𝔪) * Real.sqrt (d.J 0) / Real.sqrt d.m := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 + Real.log 𝔪),
        abs_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_div hJ0, mul_div_assoc]
    rw [h1]
    refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _)
    have h2 : Real.sqrt (d.J 0) ≤ Real.sqrt Cst := Real.sqrt_le_sqrt hJ
    have h3 : |C| * (1 + Real.log 𝔪) * Real.sqrt (d.J 0) ≤
        |C| * (2 * Real.log 𝔪) * Real.sqrt Cst := by
      gcongr
      linarith
    refine h3.trans ?_
    calc |C| * (2 * Real.log 𝔪) * Real.sqrt Cst
        = (2 * |C| * Real.sqrt Cst) * Real.log 𝔪 := by ring
      _ ≤ Real.log 𝔪 * Real.log 𝔪 := mul_le_mul_of_nonneg_right hΛ2 (by linarith)
      _ = Real.log 𝔪 ^ 2 := by ring
  · -- the passive mixed norm
    have e : 𝔟 ^ (3 * aExp) = 𝔟 ^ aExp * (𝔟 ^ aExp) ^ 2 := by
      rw [← Real.rpow_natCast (𝔟 ^ aExp) 2, ← Real.rpow_mul h𝔟0.le, ← Real.rpow_add h𝔟0]
      congr 1; push_cast; ring
    calc CP * 𝔟 ^ aExp * twA 𝔪 𝔟 (dExp * Real.log 𝔟) s ^ 2
        ≤ CP * 𝔟 ^ aExp * (2 * 𝔟 ^ aExp) ^ 2 := by gcongr
      _ = 4 * CP * (𝔟 ^ aExp * (𝔟 ^ aExp) ^ 2) := by ring
      _ ≤ Cst * 𝔟 ^ (3 * aExp) := by rw [e]; gcongr
  · -- `2𝔟^d/β ≤ 𝔪^{62}`
    have h1 : 𝔟 ^ dExp ≤ 2 * 𝔪 ^ dExp := by
      calc 𝔟 ^ dExp ≤ (2 * 𝔪) ^ dExp := Real.rpow_le_rpow h𝔟0.le h𝔟2 (by norm_num [dExp])
        _ = 2 ^ dExp * 𝔪 ^ dExp := Real.mul_rpow two_pos.le h𝔪0.le
        _ ≤ 2 ^ (1 : ℝ) * 𝔪 ^ dExp := by
          gcongr
          · norm_num
          · norm_num [dExp]
        _ = _ := by rw [Real.rpow_one]
    have h2 : (4 : ℝ) ≤ 𝔪 ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow]; exact Real.le_sqrt_of_sq_le (by linarith)
    rw [abs_of_nonneg (div_nonneg (mul_nonneg two_pos.le (Real.rpow_nonneg h𝔟0.le _)) hβ.le)]
    calc 2 * 𝔟 ^ dExp / d.β = 2 * 𝔟 ^ dExp * (1 / d.β) := by ring
      _ ≤ 2 * (2 * 𝔪 ^ dExp) * 𝔪 ^ (61 + dExp) := by gcongr
      _ = 4 * (𝔪 ^ dExp * 𝔪 ^ (61 + dExp)) := by ring
      _ ≤ 𝔪 ^ (1 / 2 : ℝ) * (𝔪 ^ dExp * 𝔪 ^ (61 + dExp)) := by gcongr
      _ = 𝔪 ^ (1 / 2 + (dExp + (61 + dExp))) := by rw [← Real.rpow_add h𝔪0, ← Real.rpow_add h𝔪0]
      _ ≤ 𝔪 ^ (62 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num [dExp])

/-! ### The state at `s_w` -/

/-- The matrix after the last join is real symmetric. -/
private theorem auxPath_realSym {n : ℕ} {Ω κ : Type} (Yo : ℝ) (F : Fr n) (c : StageCorr' l Ω κ)
    (ω : Ω) (G : Fin n → Site l → ℝ) : RealSym (refMat Yo F c ω G) := by
  have h : RealSym (respHam' (stageBase' F.m.im c ω (F.N + 1))
      (gridX F.g (1 / F.𝔪) (F.k F.N) (ptOf G))) :=
    passDiagCaps_realSym (TwRowNode_realSym _ _ (stageCorrE'_isSymm c) ω _) _
  refine ⟨Matrix.IsHermitian.ext fun x z => ?_, fun x z => ?_⟩
  · have h1 := h.1.apply x z
    simp only [refMat, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply, smul_eq_mul,
      star_mul', star_sub, h1, eq_comm (a := z) (b := x)]
    split_ifs <;> simp
  · have h1 := h.2 x z
    simp only [refMat, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply, smul_eq_mul,
      Complex.im_ofReal_mul, Complex.sub_im, h1]
    split_ifs <;> simp

/-- A state of the run at base mass `𝔪` is the response of the matrix in the units of `Y`. -/
private theorem auxPath_resp (H0 : Matrix (Site l) (Site l) ℂ) (E 𝔪 Y s : ℝ) (h𝔪 : 𝔪 ≠ 0)
    (hY : Y ≠ 0) (X : Site l → ℝ) (ν : Site l → ℂ) :
    baseData H0 E (1 / 𝔪) Y (X, s) ν = Host.resp (𝔪 / Y) (Y ^ 2 * remVar (1 / 𝔪) s)
      ((Y : ℂ) • (respHam' H0 X - (E : ℂ) • (1 : Matrix (Site l) (Site l) ℂ)))
      (fun x => ν x / (Y : ℂ)) := by
  have hYc : (Y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hY
  -- the pencil of the scaled matrix is `Y` times the pencil
  have hpen : ∀ (H : Matrix (Site l) (Site l) ℂ) (v : ℝ),
      fieldPencil ((Y : ℂ) • (H - (E : ℂ) • (1 : Matrix (Site l) (Site l) ℂ))) 0 (Y ^ 2 * v)
        (fun x => ν x / (Y : ℂ)) = (Y : ℂ) • fieldPencil H E v ν := by
    intro H v
    ext a b
    simp only [fieldPencil, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_zero,
      zero_mul, sub_zero, diagonal_apply, Complex.ofReal_mul, Complex.ofReal_pow]
    split_ifs
    · field_simp
    · ring
  have e1 : 1 / (1 / 𝔪 * Y) = 𝔪 / Y := by field_simp
  have e2 : ((Y⁻¹ : ℝ) : ℂ) • (fieldPencil (respHam' H0 X) E (remVar (1 / 𝔪) s) ν)⁻¹ =
      ((Y : ℂ) • fieldPencil (respHam' H0 X) E (remVar (1 / 𝔪) s) ν)⁻¹ := by
    set P := fieldPencil (respHam' H0 X) E (remVar (1 / 𝔪) s) ν with hP
    by_cases h : IsUnit P.det
    · have h1 := Matrix.inv_smul' P (Units.mk0 (Y : ℂ) hYc) h
      rw [show (Units.mk0 (Y : ℂ) hYc) • P = (Y : ℂ) • P from rfl] at h1
      rw [h1]
      ext a b
      simp [Units.smul_def]
    · have h' : ¬ IsUnit ((Y : ℂ) • P).det := by
        rw [Matrix.det_smul]
        intro h1
        exact h (isUnit_of_mul_isUnit_right h1)
      rw [nonsing_inv_apply_not_isUnit _ h, nonsing_inv_apply_not_isUnit _ h', smul_zero]
  unfold baseData Host.resp Host.green
  rw [hpen (respHam' H0 X) (remVar (1 / 𝔪) s), e1]
  simp only [e2]

/-- The field of a root state of a response is a positive root of its matrix. -/
private theorem auxPath_posRoot {K β : ℝ} {H : Matrix (Site l) (Site l) ℂ} {ν : Site l → ℂ}
    (h : RootState (Host.resp K β H ν)) : IsPositiveRoot H 0 β ν := by
  obtain ⟨-, -, H', E', -, hν, hG⟩ := h
  have hG' : (fieldPencil H 0 β ν)⁻¹ = (fieldPencil H' E' β ν)⁻¹ := hG
  refine ⟨?_, fun x => ?_, hν.2.2⟩
  · rw [← isUnit_nonsing_inv_det_iff, hG']
    exact isUnit_nonsing_inv_det _ hν.1
  · rw [hG']
    exact hν.2.1 x

/-- The state at `s_w` from the root state at the last node and the bound of its field. -/
private theorem auxPath_stateEnd {n : ℕ} {κ : Type} (F : Fr n) (h : Hist l n κ)
    (hk : StrictMono F.k) (h𝔪 : 0 < F.𝔪) (hY : 0 < F.m.im)
    (hsN : gridTime F.g (F.k F.N) = 60 * Real.log F.𝔪) (hroot : RootState (h.dat F (F.k F.N)))
    {δ : ℝ} (hfield : ∀ x, ‖(h.dat F (F.k F.N)).ν x - F.m / (F.m.im : ℂ)‖ ≤ δ) :
    StateEnd F δ h := by
  have hk0N : F.k 0 ≤ F.k F.N := hk.monotone (Nat.zero_le _)
  have hdeq : ∃ ν : Site l → ℂ, h.dat F (F.k F.N) =
      Host.resp F.K (F.bet F.N) (refMat F.m.im F h.c () h.G) ν := by
    refine ⟨fun x => (stageRootE F.E F.𝔪 F.𝔟 (((l : ℝ) ^ 2) ^ (-F.aρ)) F.m F.g
      (stageCorrE' h.lift) F.k (ptOf h.G) (F.k F.N)).getD 0 x / (F.m.im : ℂ), ?_⟩
    have h1 : h.dat F (F.k F.N) =
        baseData (stageBaseE F.m.im (stageCorrE' h.lift) (ptOf h.G) (F.N + 1)) F.E (1 / F.𝔪)
          F.m.im (gridX F.g (1 / F.𝔪) (F.k F.N) (ptOf h.G), 60 * Real.log F.𝔪)
          ((stageRootE F.E F.𝔪 F.𝔟 (((l : ℝ) ^ 2) ^ (-F.aρ)) F.m F.g (stageCorrE' h.lift) F.k
            (ptOf h.G) (F.k F.N)).getD 0) := by
      change stageDataE F.E F.𝔪 F.𝔟 (((l : ℝ) ^ 2) ^ (-F.aρ)) F.m F.g (stageCorrE' h.lift) F.k
        (ptOf h.G) (F.k F.N) = _
      rw [stageDataE, ite_eq_right (not_lt.2 hk0N), lastJoin_self hk F.N, hsN]
    rw [h1, auxPath_resp _ F.E F.𝔪 F.m.im _ h𝔪.ne' hY.ne']
    unfold Fr.K Fr.bet
    rw [hsN]
    rfl
  obtain ⟨ν, hdeq⟩ := hdeq
  have hν : (h.dat F (F.k F.N)).ν = ν := by
    rw [hdeq]
    rfl
  rw [hdeq] at hroot
  refine ⟨ν, hdeq, auxPath_realSym _ _ _ _ _, auxPath_posRoot hroot, fun x => ?_⟩
  rw [← hν]
  exact hfield x

end State

/-! ### Two runs on one frame -/

/-- The histories reached through the intersected tests are the ones reached through both. -/
private theorem auxPath_reached {Ω : Type*} (S₁ S₂ : Set Ω) (T₁ T₂ : ℕ → Set Ω) (j : ℕ) :
    stageReached (S₁ ∩ S₂) (fun j => T₁ j ∩ T₂ j) j =
      stageReached S₁ T₁ j ∩ stageReached S₂ T₂ j := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [stageReached, ih]; ext ω; simp only [Set.mem_inter_iff]; tauto

/-- The rejection rates of two runs add on the intersected tests. -/
private theorem auxPath_rej {Ω : Type*} {𝒢 : MeasurableSpace Ω} [MeasurableSpace Ω]
    {P : Measure Ω} {S₁ S₂ : Set Ω} {T₁ T₂ : ℕ → Set Ω} {j : ℕ} {r₁ r₂ : ℝ} (h₁ : 0 ≤ r₁)
    (h₂ : 0 ≤ r₂) (a : JointFailureBound P 𝒢 (stageRej S₁ T₁ j) r₁)
    (b : JointFailureBound P 𝒢 (stageRej S₂ T₂ j) r₂) :
    JointFailureBound P 𝒢 (stageRej (S₁ ∩ S₂) (fun j => T₁ j ∩ T₂ j) j) (r₁ + r₂) := by
  intro E hE
  have hsub : E ∩ stageRej (S₁ ∩ S₂) (fun j => T₁ j ∩ T₂ j) j ⊆
      (E ∩ stageRej S₁ T₁ j) ∪ (E ∩ stageRej S₂ T₂ j) := by
    rintro ω ⟨hE, hω, hn⟩
    rw [auxPath_reached] at hω
    by_cases h : ω ∈ T₁ j
    · exact Or.inr ⟨hE, hω.2, fun h' => hn ⟨h, h'⟩⟩
    · exact Or.inl ⟨hE, hω.1, h⟩
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  rw [ENNReal.ofReal_add h₁ h₂, add_mul]
  exact add_le_add (a E hE) (b E hE)

/-- A mesh condition with a larger exponent implies one with a smaller exponent. -/
private theorem auxPath_mesh {n l : ℕ} [NeZero l] {g : GridNodes n} {A A' : ℝ} (h : A ≤ A')
    (hg : g.MeshCond ((l : ℝ) ^ 2) A') : g.MeshCond ((l : ℝ) ^ 2) A := by
  have h1 : (1 : ℝ) ≤ l := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne l)
  exact hg.trans (Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ h1) (neg_le_neg h))

/-! ### The statements -/

/-- The distances to sites as a finite test family. -/
theorem dist_fam (l : ℕ) [NeZero l] : ∃ Fam : Finset (Site l → ℝ),
    (Fam : Set (Site l → ℝ)) = distFam ∧ (∀ F ∈ Fam, LipOne F) ∧
      (Fam.card : ℝ) ≤ (l : ℝ) ^ (2 : ℝ) := by
  classical
  refine ⟨Finset.univ.image (fun x : Site l => fun z => (torusDist x z : ℝ)), ?_, ?_, ?_⟩
  · rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]; rfl
  · intro F hF
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hF
    refine ⟨fun _ => Nat.cast_nonneg _, fun y z => ?_⟩
    have h1 : (torusDist x y : ℝ) ≤ torusDist x z + torusDist y z := by
      exact_mod_cast transferSquares_torusDist_comm y z ▸ transferSquares_torusDist_triangle x z y
    have h2 : (torusDist x z : ℝ) ≤ torusDist x y + torusDist y z := by
      exact_mod_cast transferSquares_torusDist_triangle x y z
    exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩
  · have h1 : (Finset.univ.image
        (fun x : Site l => fun z => (torusDist x z : ℝ))).card ≤ l * l := by
      refine Finset.card_image_le.trans_eq ?_
      rw [Finset.card_univ, Fintype.card_prod, ZMod.card]
    rw [Real.rpow_two, sq]
    exact_mod_cast h1

/-- The lines `AuxLines` from the bounds of Proposition 16 [tw:warm] and the late lines of §24:
`J₀/K + ‖𝒱‖² + k/K ≤ 𝔟^{−.005}`, the smoothing line, `EndState` with a constant that depends on
`B_*, C_P, C_x`, and the join conditions from Proposition 9 [co:jump]. -/
theorem path_lines (κ : ℝ) (hκ : 0 < κ ∧ κ < 4) (Bs CP Cx : ℝ) (hBs : 0 < Bs) (hCP : 0 < CP) :
    ∃ Cst : ℝ, 1 ≤ Cst ∧ ∀ (B₀ aρ aS bS Cc L₀ C ϑ δ : ℝ) (Mo : ℕ) (Cm : ℕ → ℝ), 4000 < B₀ →
      19 ≤ aρ → 0 < aS → 0 < bS → bS < 1 → 0 < Cc → 1 ≤ L₀ → 0 < ϑ → 0 < δ →
    ∃ C₁ CY M₀ : ℝ, 1 ≤ C₁ ∧ 1 ≤ CY ∧ ∀ M Ag : ℝ, M₀ ≤ M → ∀ (n : ℕ) (F : Fr n) (l : ℕ) [NeZero l],
      F.At (TsWindow κ) aρ B₀ L₀ Ag M l →
    RunFrame CY 10000 (B₀ + 1) L₀ Ag F.𝔪 F.𝔟 l F.E F.m F.g F.N F.k ∧
    ∀ (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)] (κc : Type)
      (c : StageCorr' l (GridSpace (Site l) n Ωs) κc), InClass F Cc c →
    ∀ j ≤ F.N, ∀ ω : GridSpace (Site l) n Ωs,
      TwPrefix' F.E F.𝔪 F.𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) Bs CP C (F.𝔟 ^ (-ϑ)) aS bS F.m F.g c F.k
        distFam Mo Cm j ω →
      TwLate F.E F.𝔪 F.𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) Cx F.m F.g c F.k j ω →
      AuxLines F 0.039 0.005 C₁ Cst δ κc (histOf c ω) j := by
  obtain ⟨CY, hCY, hrun⟩ := path_runFrame κ hκ
  obtain ⟨Cst, hCst⟩ : ∃ Cst, Cst = max 1 (max (Bs + 1) (max Cx (4 * CP))) := ⟨_, rfl⟩
  have c1 : 1 ≤ Cst := hCst ▸ le_max_left _ _
  have c2 : Bs + 1 ≤ Cst := hCst ▸ (le_max_left _ _).trans (le_max_right _ _)
  have c3 : Cx ≤ Cst :=
    hCst ▸ ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have c4 : 4 * CP ≤ Cst :=
    hCst ▸ ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  refine ⟨Cst, c1, fun B₀ aρ aS bS Cc L₀ C ϑ δ Mo Cm hB₀ _ haS hbS hbS1 _ _ hϑ hδ => ?_⟩
  have hB32 : (32 : ℝ) ≤ B₀ + 1 := by linarith
  obtain ⟨C₁, hC₁, hst⟩ := path_states κ hκ CP (B₀ + 1) hCP hB32
  obtain ⟨m₁, hrun⟩ := hrun 10000 (B₀ + 1) (by norm_num) hB32
  obtain ⟨m₂, hst⟩ := hst Cc CY 10000 aρ Bs ϑ C aS bS L₀ Mo Cm (one_pos.trans_le hCY)
    (by norm_num) hϑ haS hbS hbS1
  obtain ⟨m₃, -, h3⟩ := path_pow 10000 ϑ (min δ (1 / 4)) (by norm_num) hϑ
    (lt_min hδ (by norm_num))
  obtain ⟨m₄, -, h4⟩ := path_pow 10000 (dExp / 10000) (1 / 2) (by norm_num) (by norm_num [dExp])
    (by norm_num)
  obtain ⟨m₅, -, h5⟩ := path_pow 10000 (bjExp - 4 * aExp) (1 / 16) (by norm_num)
    (by norm_num [bjExp, aExp]) (by norm_num)
  obtain ⟨mb, hmb⟩ : ∃ mb : ℝ, mb = max m₁ (max m₂ (max m₃ (max m₄ (max m₅ (max 16
      (max (2 ^ (B₀ + 1)) (Real.exp (max 1 (2 * |C| * Real.sqrt Cst))))))))) := ⟨_, rfl⟩
  refine ⟨C₁, CY, 2 * mb, hC₁, hCY, fun M Ag hM n F l _ hAt => ?_⟩
  obtain ⟨h𝔪M, hM𝔪, h𝔟0, h𝔟2, h𝔪𝔟, hρ, hev, hl1, hl2, hwin, hfree, hmesh, hdiv⟩ := hAt
  have h𝔪b : mb ≤ F.𝔪 := by linarith
  rw [hmb] at h𝔪b
  simp only [max_le_iff] at h𝔪b
  obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8⟩ := h𝔪b
  have h𝔪0 : 0 < F.𝔪 := by linarith
  have hM0 : 0 < M := by linarith
  have hl32 : F.𝔪 ^ 32 ≤ (l : ℝ) := (pow_le_pow_left₀ h𝔪0.le h𝔪M 32).trans hl1
  have hlB : (l : ℝ) ≤ F.𝔪 ^ (B₀ + 1 + 1) := by
    calc (l : ℝ) ≤ M ^ (B₀ + 1) := hl2
      _ ≤ (2 * F.𝔪) ^ (B₀ + 1) := Real.rpow_le_rpow hM0.le hM𝔪 (by linarith)
      _ = 2 ^ (B₀ + 1) * F.𝔪 ^ (B₀ + 1) := Real.mul_rpow two_pos.le h𝔪0.le
      _ ≤ F.𝔪 * F.𝔪 ^ (B₀ + 1) := mul_le_mul_of_nonneg_right q7 (Real.rpow_nonneg h𝔪0.le _)
      _ = F.𝔪 ^ (B₀ + 1 + 1) := by rw [Real.rpow_add_one h𝔪0.ne' (B₀ + 1), mul_comm]
  have hpf : PathFrame κ 10000 (B₀ + 1) L₀ Ag F.𝔪 F.𝔟 l F.E F.m F.g F.N F.k :=
    ⟨h𝔟0, h𝔟2, h𝔪𝔟, hev, hl32, hlB, hwin, hfree, hmesh, hdiv⟩
  have hRF := hrun F.𝔪 F.𝔟 L₀ Ag q1 l F.E F.m n F.g F.N F.k hpf
  refine ⟨hRF, fun Ωs _ κc c hc j hj ω hpre hlate => ?_⟩
  obtain ⟨-, -, -, -, -, -, -, hY1, hY2, -⟩ := hRF
  have hY : 0 < F.m.im := lt_of_lt_of_le (one_div_pos.2 (one_pos.trans_le hCY)) hY1
  have hlog : max 1 (2 * |C| * Real.sqrt Cst) ≤ Real.log F.𝔪 :=
    (Real.le_log_iff_exp_le h𝔪0).2 q8
  have hΛ : 0 ≤ Real.log F.𝔪 := zero_le_one.trans ((le_max_left _ _).trans hlog)
  obtain ⟨h𝔟1, hΔ⟩ := h3 F.𝔪 F.𝔟 q3 h𝔟0 h𝔪𝔟
  have hQ := (h4 F.𝔪 F.𝔟 q4 h𝔟0 h𝔪𝔟).2
  have hcap := (h5 F.𝔪 F.𝔟 q5 h𝔟0 h𝔪𝔟).2
  have hΔ2 : F.𝔟 ^ (-ϑ) ≤ 1 / 2 := hΔ.trans ((min_le_right _ _).trans (by norm_num))
  have hk : StrictMono F.k := hdiv.1
  have hsN : gridTime F.g (F.k F.N) = 60 * Real.log F.𝔪 := hdiv.2.2.2.1
  have hpreq : ∀ j', (histOf c ω).pre F j' =
      stagePre' F.E F.𝔪 F.𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) F.m F.g c F.k ω j' := fun j' => by
    rw [(hist_eval F c ω).1 j', hρ]
  have hdat : ∀ i, (histOf c ω).dat F i =
      stageData' F.E F.𝔪 F.𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) F.m F.g c F.k ω i := fun i => by
    rw [(hist_eval F c ω).2 i, hρ]
  have hall : ∀ (j' : ℕ) (ω' : GridSpace (Site l) n Ωs), j' ≤ F.N →
      c.AllowedAt' (F.𝔟 ^ (-bcExp)) j' ω'
        (stagePre' F.E F.𝔪 F.𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) F.m F.g c F.k ω' j') :=
    fun j' ω' hj' => by
      rw [← hρ, ← (hist_eval F c ω').1 j']
      exact hc.2.2.1 j' ω' hj'
  have hgeo : ∀ (j' : ℕ) (ω' : GridSpace (Site l) n Ωs), j' ≤ F.N →
      CellGeom (stagePre' F.E F.𝔪 F.𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) F.m F.g c F.k ω' j')
        (c.cell j') Cc := fun j' ω' hj' => by
    rw [← hρ, ← (hist_eval F c ω').1 j']
    exact hc.2.2.2 j' ω' hj'
  -- the join conditions and the state conditions
  obtain ⟨hjoin, hstates⟩ := hst F.𝔪 F.𝔟 Ag q2 l F.E F.m n Ωs F.g F.N F.k hpf κc c hall hgeo
    distFam j ω hj hpre
  obtain ⟨-, hnode, hinc⟩ := hpre
  obtain ⟨hlnode, hlinc⟩ := hlate
  have hs : ∀ j' ω', (stageCorrE' c j' ω').IsSymm := stageCorrE'_isSymm c
  -- the root states
  have hDr : ∀ i, F.k 0 ≤ i → i ≤ F.k j →
      RootState (stageData' F.E F.𝔪 F.𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) F.m F.g c F.k ω i) :=
    fun i h1 h2 => path_dataRoot F.E F.𝔪 F.𝔟 _ F.m F.g _ F.k hs hk h𝔪0 hY h𝔟1 ω i h1 fun x => by
      have := (abs_le.1 (((hnode i h1 h2).2.1.1 x).trans hΔ2)).1
      change 0 < (stageData' F.E F.𝔪 F.𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) F.m F.g c F.k ω i).y x
      exact lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) (by linarith)
  have hPr : ∀ j' ≤ j,
      RootState (stagePre' F.E F.𝔪 F.𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) F.m F.g c F.k ω j') :=
    fun j' h1 => (path_preRoot F.E F.𝔪 F.𝔟 _ F.m F.g _ F.k hs hk h𝔪0 hY h𝔟1 ω j' fun x => by
      have := (abs_le.1 (((hinc j' h1).1.2.1.1 x).trans hΔ2)).1
      change 0 < (stagePre' F.E F.𝔪 F.𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) F.m F.g c F.k ω j').y x
      exact lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) (by linarith)).2
  refine ⟨fun j' hj' => ?_, fun j' hj' i hi => ⟨fun kk hkk => ?_, fun h51 => ?_⟩, fun hjN => ?_⟩
  · rw [hpreq, hdat]
    exact hjoin j' hj'
  · -- the row average `kk/K`
    have hμ : (kk : ℝ) / (F.𝔪 / F.m.im) ≤
        CY * (1 + Real.log F.𝔪) * F.𝔟 ^ (-(0.01 : ℝ)) := by
      have hY' : F.m.im ≤ CY * (1 + Real.log F.𝔪) := hY2.trans (by gcongr; linarith)
      have hb : F.𝔟 ^ (-(0.039 : ℝ)) ≤ F.𝔟 ^ (-(0.01 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le h𝔟1.le (by norm_num)
      rw [div_div_eq_mul_div, div_le_iff₀ h𝔪0]
      calc (kk : ℝ) * F.m.im ≤ F.𝔪 * F.𝔟 ^ (-(0.01 : ℝ)) * (CY * (1 + Real.log F.𝔪)) :=
            mul_le_mul (hkk.trans (mul_le_mul_of_nonneg_left hb h𝔪0.le)) hY' hY.le
              (mul_nonneg h𝔪0.le (Real.rpow_nonneg h𝔟0.le _))
        _ = _ := by ring
    have e : (histOf c ω).ds F j' i =
        stageDs F.E F.𝔪 F.𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) F.m F.g c F.k ω j' i := by
      unfold Hist.ds stageDs
      rw [hdat, hpreq]
    rw [e]
    exact hstates kk hμ j' hj' i hi
  · -- the state at the end
    unfold Hist.ds
    split_ifs with hlt
    · have h0 : F.k 0 ≤ F.k j' + i := (hk.monotone (Nat.zero_le _)).trans (Nat.le_add_right _ _)
      have h1 : F.k (j' + 1) ≤ F.k j := hk.monotone hj'
      have h2 : F.k j' + i ≤ F.k j := le_trans (by omega) h1
      rw [hdat]
      exact auxPath_endState q6 h𝔟1 h𝔟2 hlog hΔ2 hQ hcap hCP c2 c4 c3 (hDr _ h0 h2)
        (hnode _ h0 h2) (h51.trans (gridTime_mono F.g (Nat.le_add_right _ _))) (hlnode _ h0 h2)
    · have h1 : j' + 1 ≤ j := hj'
      rw [hpreq]
      exact auxPath_endState q6 h𝔟1 h𝔟2 hlog hΔ2 hQ hcap hCP c2 c4 c3 (hPr _ h1) (hinc _ h1).1
        (h51.trans (gridTime_mono F.g (hk.monotone (Nat.le_succ _)))) (hlinc _ h1)
  · -- the state at `s_w`
    have h0 : F.k 0 ≤ F.k F.N := hk.monotone (Nat.zero_le _)
    have h1 : F.k F.N ≤ F.k j := by rw [hjN]
    have hfield : ∀ x, ‖((histOf c ω).dat F (F.k F.N)).ν x - F.m / (F.m.im : ℂ)‖ ≤ δ := fun x => by
      rw [hdat]
      exact ((hnode _ h0 h1).1.1 x).trans (hΔ.trans (min_le_left _ _))
    exact auxPath_stateEnd F (histOf c ω) hk h𝔪0 hY hsN (by rw [hdat]; exact hDr _ h0 h1) hfield

set_option maxHeartbeats 400000 in
/-- **The input of the auxiliary run of a path**: the ordinary run is the export of Proposition 16
[tw:warm] with the late lines, intersected with the primary run that carries the lines `MtT`; the
first source is RP-A5; the lines are RP-A6. -/
theorem path_ord (κ : ℝ) (hκ : 0 < κ ∧ κ < 4) (Cc : ℝ) (hCc : 0 < Cc) (hG : TwWarmStmtG κ Cc)
    (CP CI Cb CZ : ℝ) (Mo : ℕ) (Cm Cv : ℕ → ℝ) (am ap : ℝ)
    (hP : PrimAt (TsWindow κ) (MtT CP CI Cb CZ) Cc Mo CP Cm Cv am ap) :
    ∃ CS d₀ Cst : ℝ, 1 ≤ CS ∧ 0 < d₀ ∧ 1 ≤ Cst ∧
      AuxOrd (TsWindow κ) (MtT CP CI Cb CZ) Cc AdmPath CS d₀ Cst 0.039 := by
  obtain ⟨CS, d₀, hCS, hd, hF⟩ := path_first_source κ hκ
  obtain ⟨Bs, CP', Ca, ϑ₁, cg, hBs, hCP', hCa, hϑ₁, hcg, hG⟩ := hG
  obtain ⟨Cm', Cv', Cx, hG⟩ := hG 10000 (by norm_num) 0
  obtain ⟨Cst, hCst, hL⟩ := path_lines κ hκ Bs CP' Cx hBs hCP'
  refine ⟨CS, d₀, Cst, hCS, hd, hCst, fun aρ B₀ δ haρ hB₀ hδ => ?_⟩
  obtain ⟨aS, bS, L1, haS, hbS, hbS1, -, hG⟩ := hG (B₀ + 1) 1 aρ 2 (by linarith) one_pos haρ two_pos
  obtain ⟨L2, hP⟩ := hP aρ B₀ 1 δ haρ hB₀ one_pos hδ
  refine ⟨max 1 (max L1 L2), fun L₀ hL₀ => ?_⟩
  simp only [max_le_iff] at hL₀
  obtain ⟨l1, l2, l3⟩ := hL₀
  obtain ⟨jmax, ϑ, C, Csp, A1, m1, hϑ, hCsp, hG⟩ := hG L₀ l2
  obtain ⟨θ₀, A2, M2, hθ1, hθ2, hP⟩ := hP L₀ l3
  obtain ⟨C₁, CY, M3, hC₁, hCY, hL⟩ := hL B₀ aρ aS bS Cc L₀ C ϑ δ 0 Cm' hB₀ haρ haS hbS hbS1 hCc l1
    hϑ hδ
  refine ⟨C₁, CY, 0.005, θ₀, hC₁, hCY, by norm_num, hθ1, hθ2, fun f r₁ hf hr₁ => ?_⟩
  obtain ⟨A4, m4, hF⟩ := hF CY (B₀ + 1) aρ cg Ca ϑ₁ aS bS Csp L₀ jmax hCY (by linarith) haρ hcg hCa
    hϑ₁ haS hbS hbS1 hCsp l1 f r₁ hf hr₁
  refine ⟨max A1 (max A2 A4), max (2 * max 1 (max m1 m4)) (max M2 (max M3 (4 / r₁))),
    fun θ h1 h2 h3 Ag hAg M hM n F l _ hAt => ?_⟩
  simp only [max_le_iff] at hAg hM
  obtain ⟨hA1, hA2, hA4⟩ := hAg
  obtain ⟨hM1, hM2, hM3, hM4⟩ := hM
  have hM𝔪 : M ≤ 2 * F.𝔪 := hAt.2.1
  have hmax : max 1 (max m1 m4) ≤ F.𝔪 := by linarith
  simp only [max_le_iff] at hmax
  obtain ⟨e0, e1, e4⟩ := hmax
  obtain ⟨hRF, hL⟩ := hL M Ag hM3 n F l hAt
  refine ⟨hRF, fun Ωs _ P _ κc => ?_⟩
  have haρF : F.aρ = aρ := hAt.2.2.2.2.2.1
  have hwin : TsWindow κ F.𝔟 F.E := hAt.2.2.2.2.2.2.2.2.2.1
  have hY : 0 < F.m.im := lt_of_lt_of_le (by positivity) hRF.2.2.2.2.2.2.2.1
  obtain ⟨Fam, f1, f2, f3⟩ := dist_fam l
  have hdiv := hRF.2.2.2.2.2.2.2.2.2.2.2
  obtain ⟨T₁, hT₁, hG⟩ := hG F.𝔪 F.𝔟 e1 hRF.1 hRF.2.1 hRF.2.2.1 l hRF.2.2.2.1 hRF.2.2.2.2.1
    hRF.2.2.2.2.2.1 F.E hwin F.m hRF.2.2.2.2.2.2.2.2.2.1 n Ωs P F.g
    (auxPath_mesh hA1 hRF.2.2.2.2.2.2.2.2.2.2.1) Fam f2 f1.ge f3 F.N F.k hdiv κc
  have hN : F.Near F.m.im (F.m / (F.m.im : ℂ)) := by
    have h5 : (0 : ℝ) ≤ F.𝔪 ^ (-(10 : ℝ)) := Real.rpow_nonneg (by linarith) _
    exact ⟨by rw [Complex.div_ofReal_im, div_self hY.ne'], by rw [sub_self, abs_zero]; exact h5,
      by rw [sub_self, norm_zero]; exact h5⟩
  obtain ⟨S₂, T₂, hT₂, hS₂, hS₂', hP⟩ := hP θ h1 h2 h3 Ag hA2 M hM2 n F l hAt F.m.im _ hN Ωs P κc
  have h𝔪r : F.𝔪 ^ (-(1 : ℝ)) ≤ r₁ / 2 := by
    rw [Real.rpow_neg_one]
    refine inv_le_of_inv_le₀ (by linarith) ?_
    have : (r₁ / 2)⁻¹ = (4 / r₁) / 2 := by field_simp; norm_num
    rw [this]; linarith
  have hMr : M ^ (-(1 : ℝ)) ≤ r₁ / 2 := by
    refine le_trans ?_ h𝔪r
    rw [Real.rpow_neg_one, Real.rpow_neg_one]
    exact inv_anti₀ (by linarith) hAt.1
  have h𝔪0 : 0 ≤ F.𝔪 ^ (-(1 : ℝ)) := Real.rpow_nonneg (by linarith) _
  have hM0 : 0 ≤ M ^ (-(1 : ℝ)) := Real.rpow_nonneg (by linarith [hAt.1]) _
  obtain ⟨S₁, hS₁⟩ : ∃ S₁ : Set (GridSpace (Site l) n Ωs), S₁ =
      twStart' F.E F.𝔪 F.𝔟 cg (((l : ℝ) ^ 2) ^ (-aρ)) Ca ϑ₁ aS bS Csp jmax F.m F.g
        (Fam : Set (Site l → ℝ)) (F.k 0) ∩ startPot F.𝔪 F.g (F.k 0) := ⟨_, rfl⟩
  rw [← hS₁] at hG
  refine ⟨S₁ ∩ S₂, fun c j => T₁ c j ∩ T₂ c j, ?_, ?_, ?_⟩
  · intro c c' j ω hcc
    simp only [Set.mem_inter_iff, hT₁ c c' j ω hcc, hT₂ c c' j ω hcc]
  · intro c hc
    have hev := hist_eval F c
    obtain ⟨b1, b2, b3, b4, b5, -⟩ := hG c hc.1 hc.2.1
      (fun j ω hj => by have := hc.2.2.1 j ω hj; rwa [(hev ω).1, haρF] at this)
      (fun j ω hj => by have := hc.2.2.2 j ω hj; rwa [(hev ω).1, haρF] at this)
    obtain ⟨d1, d2, d3⟩ := hP c hc
    refine ⟨b2.inter hS₂, ?_, fun j hj => (b3 j).inter (d1 j hj), fun j hj => ?_,
      fun j hj ω hω => ?_⟩
    · have : IsProbabilityMeasure (stdGauss (Site l)) := by unfold stdGauss; infer_instance
      have : IsProbabilityMeasure (gridMeasure (ι := Site l) P) := by
        unfold gridMeasure; infer_instance
      have m2 : MeasurableSet S₂ := gridPast_le _ _ hS₂
      have h6 := measureReal_union_add_inter (μ := gridMeasure (ι := Site l) P) (s := S₁) m2
      have h7 : (gridMeasure (ι := Site l) P).real (S₁ ∪ S₂) ≤ 1 := measureReal_le_one
      linarith
    · exact jfb_mono (auxPath_rej h𝔪0 hM0 (b4 j hj) (d2 j hj)) subset_rfl (by linarith)
    · rw [auxPath_reached] at hω
      have h8 := b5 j hj ω hω.1
      rw [f1] at h8
      exact ⟨(d3 j hj ω hω.2).1, hL Ωs κc c hc j hj ω h8.1 h8.2⟩
  · intro kk p hp
    obtain ⟨St, q, s1, s2, s3, s4⟩ := hF F.𝔪 F.𝔟 e4 l F.E F.m n Ωs P F.g F.N F.k
      (runFrame_mono hA4 hRF) hwin kk p hp
    rw [← f1, ← hS₁] at s3 s4
    refine ⟨hp.1, hp.2.1, St, q, s1, s2,
      jfb_mono s3 (Set.inter_subset_inter_left _ Set.inter_subset_left) le_rfl, fun ω hω => ?_⟩
    rw [haρF]
    exact s4 ω ⟨hω.1.1, hω.2⟩

/-- The auxiliary run of one path. -/
theorem path_aux (κ : ℝ) (hκ : 0 < κ ∧ κ < 4) (Cc : ℝ) (hCc : 0 < Cc) (hG : TwWarmStmtG κ Cc)
    (hS : SourceRunStmt) (hT : TermRunStmt) (CP CI Cb CZ : ℝ) (Mo : ℕ) (Cm Cv : ℕ → ℝ) (am ap : ℝ)
    (hP : PrimAt (TsWindow κ) (MtT CP CI Cb CZ) Cc Mo CP Cm Cv am ap) :
    ∃ Cw d₁ : ℝ, 1 ≤ Cw ∧ 0 < d₁ ∧ AuxAt (TsWindow κ) (MtT CP CI Cb CZ) Cc AdmPath Cw d₁ := by
  obtain ⟨CS, d₀, Cst, h1, h2, h3, hO⟩ := path_ord κ hκ Cc hCc hG CP CI Cb CZ Mo Cm Cv am ap hP
  obtain ⟨Cw, hCw, h⟩ := aux_run (TsWindow κ) _ Cc AdmPath CS d₀ Cst 0.039 h1 h3 (by norm_num) hS
    hT hO
  exact ⟨Cw, d₀ / 2, hCw, by linarith, h _ (by linarith)⟩

end Anderson2D.ShortPath
