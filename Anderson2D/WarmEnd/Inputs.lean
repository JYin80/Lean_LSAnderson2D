module

public import Anderson2D.WarmEnd.Defs
public import Anderson2D.Regrade.Consumer
public import Anderson2D.Source.PairJoin
public import Anderson2D.PathWarm.PathInputs

/-!
# The state conditions at the end of the warm run

`EndState` and the join conditions from the central statement of §24.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Warm Anderson2D.CommonJump Anderson2D.Lists Anderson2D.Return
open Anderson2D.Stage Anderson2D.Regrade

noncomputable section

namespace Anderson2D.RLists

section State

variable {l : ℕ} [NeZero l]

/-! ### Lines at one state -/

/-- A bound `‖M‖ ≤ t` with a larger constant. -/
private theorem ei_op_mono {M : Matrix (Site l) (Site l) ℂ} {t t' : ℝ} (ht : 0 ≤ t)
    (h : OpNormLe M t) (htt : t ≤ t') : OpNormLe M t' := fun x =>
  (h x).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht htt 2)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _))

/-- A mixed bound with a larger constant. -/
private theorem ei_mix_mono {c : Site l → ℝ} (hc : ∀ x, 0 ≤ c x) {M : Matrix (Site l) (Site l) ℂ}
    {t t' : ℝ} (h : MixLe c M t) (ht : t ≤ t') : MixLe c M t' := fun x =>
  (h x).trans (mul_le_mul_of_nonneg_right ht (by
    unfold wNorm
    exact Real.rpow_nonneg (Finset.sum_nonneg fun a _ =>
      mul_nonneg (Real.rpow_nonneg (hc a) _) (Real.rpow_nonneg (norm_nonneg _) _)) _))

/-- A positive solution in the form of Proposition 9 [co:jump]. -/
private theorem ei_root {d : RespData l} (hd : RootState d) : SrcRoot d := by
  obtain ⟨hL, hC⟩ := conjPassiveCol_lap d hd
  obtain ⟨hβ, hm, H, E, hH, hν, hG⟩ := hd
  refine ⟨hm, hβ, fun x => hν.2.2 x, fun x => ?_, hL, ?_⟩
  · rw [hG]; exact hν.2.1 x
  · rw [hC, Complex.ofReal_one, mul_one]

/-- `|y − 1| ≤ Δ` from the first line of (14.2) [wa:ordinary], since `Im (m/Y) = 1`. -/
private theorem ei_field {d d₀ : RespData l} {c₀ s 𝔟 Λ A B CP C Δ : ℝ} {m : ℂ} (hY : 0 < m.im)
    (hO : Ordinary d d₀ c₀ s m 𝔟 Λ A B CP C Δ) (hΔ : Δ ≤ 1 / 2) (x : Site l) :
    1 / 2 ≤ d.y x ∧ d.y x ≤ 2 := by
  have h1 := (Complex.abs_im_le_norm (d.ν x - m / (m.im : ℂ))).trans ((hO.1 x).trans hΔ)
  have h2 : (m / (m.im : ℂ)).im = 1 := by
    rw [Complex.div_ofReal_im, div_self hY.ne']
  rw [Complex.sub_im, h2] at h1
  have h3 := abs_le.1 h1
  change 1 / 2 ≤ (d.ν x).im ∧ (d.ν x).im ≤ 2
  constructor <;> linarith

/-- `C⁻¹ = R⁻¹G⁻¹R⁻¹`: at `1/2 ≤ y` an inverse bound `‖G⁻¹‖ ≤ t` gives `‖C⁻¹‖ ≤ 2t/β`. -/
private theorem ei_inv {d : RespData l} (hβ : 0 < d.β) (hy : ∀ x, 1 / 2 ≤ d.y x)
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

/-- The numerical conditions at `(𝔪, 𝔟)` under which the lines of §24 give `EndState`. -/
structure Inputs_Num (Bs CP C Cst 𝔪 𝔟 Y ϑ : ℝ) : Prop where
  /-- the gap mass is large -/
  h𝔪 : 16 ≤ 𝔪
  /-- the local base exceeds one -/
  h𝔟 : 1 < 𝔟
  /-- the free field is at least one -/
  hY : 1 ≤ Y
  /-- `K = 𝔪/Y` is at least `𝔪^{1/2}` -/
  hK : 𝔪 ^ (1 / 2 : ℝ) ≤ 𝔪 / Y
  /-- the field error of (14.2) [wa:ordinary] -/
  hΔ : C * Y ^ (-(0.15 : ℝ)) + 𝔟 ^ (-ϑ) ≤ 1 / 2
  /-- the bound of `Q` in (14.2) [wa:ordinary] -/
  hQ : 𝔟 ^ (-(dExp / 10000)) ≤ 1 / 2
  /-- the constant of the drift insertion against one logarithm -/
  hV : C * (1 + Real.log 𝔪) * Real.sqrt Cst ≤ Real.log 𝔪 ^ 2
  /-- the caps `A(s), B(s)` at late times -/
  hcap : CapHyp (capA (𝔪 / Y) 𝔟 (dExp * Real.log 𝔟)) (capB Bs (𝔪 / Y) 𝔟 (dExp * Real.log 𝔟))
    (𝔪 / Y) 𝔟 (dExp * Real.log 𝔟) (Real.log 𝔪) ((Bs + 2) * 𝔟 ^ (-(dExp / 20))) (Bs + 1) 2

/-- (26.2) [low:B:2], (26.3) [low:B:3] and the pencil bound at one state with positive field, from
(14.2) [wa:ordinary] and the late lines at a time `s ≥ 51 log 𝔪`. -/
private theorem ei_endState {d : RespData l} {Bs CP C Cx Cst 𝔪 𝔟 ϑ s E : ℝ} {m : ℂ}
    (hn : Inputs_Num Bs CP C Cst 𝔪 𝔟 m.im ϑ) (h𝔟2 : 𝔟 ≤ 2 * 𝔪) (hC : 0 < C) (hCP : 0 < CP)
    (hB : Bs + 1 ≤ Cst) (hP : 4 * CP ≤ Cst) (hx : Cx ≤ Cst) (hd : RootState d)
    (hs : 51 * Real.log 𝔪 ≤ s) (hO : OrdAt Bs CP C ϑ 𝔪 𝔟 l E m d s) (hL : LateLines d 𝔪 𝔟 s Cx) :
    EndState d Cst 𝔪 𝔟 := by
  obtain ⟨h𝔪, h𝔟, hY, hK, hΔ, hQ, hV, -, -, hcap⟩ := hn
  have h𝔪0 : 0 < 𝔪 := by linarith
  have h𝔟0 : 0 < 𝔟 := by linarith
  have hΛ : 0 ≤ Real.log 𝔪 := Real.log_nonneg (by linarith)
  have hroot := ei_root hd
  have hy := fun x => ei_field (one_pos.trans_le hY) hO hΔ x
  obtain ⟨hm, hβ, -, -, -, -⟩ := id hroot
  have hc : ∀ x, 0 ≤ d.mass x := fun x => mul_nonneg (div_nonneg hβ.le hm.le) (sq_nonneg _)
  obtain ⟨-, -, -, hO4, -, hO6, -, hO8, -, hO10, hO11, -⟩ := hO
  obtain ⟨hL1, hL2, hL3, hL4⟩ := hL
  obtain ⟨hBs, hAs⟩ := hcap s (by linarith)
  have hJ : d.J 0 ≤ Cst := hO6.trans (hBs.trans hB)
  have hJ0 : 0 ≤ d.J 0 := Real.iSup_nonneg fun a => Finset.sum_nonneg fun b _ =>
    mul_nonneg (mul_nonneg (hc b) (by simp)) (sq_nonneg _)
  obtain ⟨hdet, hinv⟩ := ei_inv hβ (fun x => (hy x).1) hL2 hL3
  refine ⟨hroot, hy, ei_op_mono (by positivity) hO4 hQ, hJ, ei_mix_mono hc (hL1 hs) hx,
    ei_op_mono (by positivity) hO8 ?_, fun w hw x => (hO10 w hw x).trans (by linarith),
    fun w hw => ei_mix_mono hc (hO11 w hw) ?_, hdet, ei_op_mono (by positivity) hinv ?_⟩
  · -- the constant of the drift insertion against one logarithm
    rw [Real.sqrt_div hJ0, ← mul_div_assoc]
    refine div_le_div_of_nonneg_right ((mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hJ)
      (by positivity)).trans hV) (Real.sqrt_nonneg _)
  · -- `A(s) ≤ 2𝔟^a`
    have hA0 : 0 ≤ capA (𝔪 / m.im) 𝔟 (dExp * Real.log 𝔟) s := by
      have : 0 < m.im := by linarith
      unfold capA; positivity
    have e : 𝔟 ^ (3 * aExp) = 𝔟 ^ aExp * (𝔟 ^ aExp) ^ 2 := by
      rw [← Real.rpow_natCast (𝔟 ^ aExp) 2, ← Real.rpow_mul h𝔟0.le, ← Real.rpow_add h𝔟0]
      congr 1; push_cast; ring
    calc CP * 𝔟 ^ aExp * capA (𝔪 / m.im) 𝔟 (dExp * Real.log 𝔟) s ^ 2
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
    calc 2 * 𝔟 ^ dExp / d.β = 2 * 𝔟 ^ dExp * (1 / d.β) := by ring
      _ ≤ 2 * (2 * 𝔪 ^ dExp) * 𝔪 ^ (61 + dExp) := by gcongr
      _ = 4 * (𝔪 ^ dExp * 𝔪 ^ (61 + dExp)) := by ring
      _ ≤ 𝔪 ^ (1 / 2 : ℝ) * (𝔪 ^ dExp * 𝔪 ^ (61 + dExp)) := by gcongr
      _ = 𝔪 ^ (1 / 2 + (dExp + (61 + dExp))) := by rw [← Real.rpow_add h𝔪0, ← Real.rpow_add h𝔪0]
      _ ≤ 𝔪 ^ (62 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num [dExp])

/-- `SrcJoinOK` at one join: Proposition 9 [co:jump] at a positive solution with `1/2 ≤ y ≤ 2` and
the passive line of (14.2) [wa:ordinary] gives the root at the corrected state and the sandwich form
(15.11) [co:sand]. -/
private theorem ei_join (Ab CL CP C aS bS Cc Cg : ℝ) (hAb : 1 ≤ Ab) (hC : 0 < C) (haS : 0 < aS)
    (hbS : 0 < bS) (hb1 : bS < 1) (hCc : 0 < Cc) (hCg : 0 < Cg) :
    ∃ 𝔪₀ : ℝ, ∀ 𝔪 𝔟 : ℝ, 𝔪₀ ≤ 𝔪 → 0 < 𝔟 → 𝔟 ≤ 2 * 𝔪 → 𝔪 ≤ 𝔟 ^ Ab →
    ∀ (l : ℕ) [NeZero l], Even l → (l : ℝ) ≤ 𝔪 ^ (CL + 1) →
    ∀ R : ℝ, 1 ≤ R → R ≤ 𝔟 ^ dExp →
    ∀ (d d₀ : RespData l) (c₀ s A B C₁ : ℝ), SrcRoot d → (∀ x, 1 / 2 ≤ d.y x ∧ d.y x ≤ 2) →
    (∀ w : ℝ, 1 ≤ w → ∀ x, (passiveN d.C w x x).re / (d.m * d.mass x) ≤ CP) →
    (2 : ℝ) ^ ((1.02 : ℝ) + 1) / (1 - 2 ^ (1 - (1.02 : ℝ))) * CP ≤ C₁ →
    Stage.JumpHyp d d₀ c₀ s 𝔪 𝔟 A B C aS bS R → 0 < A → LocalPoinc d Cg →
    ∀ (κ : Type) (cell : Site l → κ) (V Φ : κ → Matrix (Site l) (Site l) ℝ), CellGeom d cell Cc →
    (∀ i, SymOpLe (Φ i) (𝔟 ^ (-bcExp)) ∧ cellBlock cell i (Φ i) = Φ i ∧
      OwnCopyLe (cellBlock cell i (V i)) (cellZ d cell i) (fun x => Real.sqrt (d.β * d.y x))) →
    JumpOk d (cellEtot cell V Φ) (tStar 𝔟) ∧
      SrcJoinOK d (jumpState d (cellEtot cell V Φ) (tStar 𝔟)) 𝔟 C₁ := by
  obtain ⟨m₁, hj⟩ := jump_rest' C aS bS (CL + 1) Ab Cc Cg hC haS hbS hb1 hAb hCc hCg
  obtain ⟨m₂, -, hs₂⟩ := PathWarm.path_pow Ab (3 * bsExp / 4) (1 / 2) hAb (by norm_num [bsExp])
    (by norm_num)
  refine ⟨max m₁ m₂, ?_⟩
  intro 𝔪 𝔟 h𝔪 h𝔟 h𝔟2 hmb l _ hl hlB R hR1 hR2 d d₀ c₀ s A B C₁ hd hy hp hC₁ hJ hA hP κ cell V Φ hG
    hAl
  simp only [max_le_iff] at h𝔪
  obtain ⟨h𝔟1, hζ⟩ := hs₂ 𝔪 𝔟 h𝔪.2 h𝔟 hmb
  obtain ⟨hm, hβ, hy0, hdiag, hL, hroot⟩ := id hd
  obtain ⟨hok, ⟨u, F, t₁, t₂, t₃, ht, ht3, hu, hr, hF, hν', hC', hRF⟩, hdiag', hβ', hroot', hL',
    -⟩ := hj 𝔪 𝔟 h𝔪.1 h𝔟 h𝔟2 hmb l hl hlB R hR1 hR2 d d₀ c₀ s A B hJ hA hβ hroot hL hdiag hP κ
      cell V Φ hG hAl
  refine ⟨hok, ?_⟩
  set d' := jumpState d (cellEtot cell V Φ) (tStar 𝔟) with hd'
  have hm' : d'.m = d.m := by rw [hd', jumpState]; split_ifs; rfl
  have hβe : d'.β = d.β := by rw [hd', jumpState]; split_ifs; rfl
  have ht1 : 0 ≤ t₁ := (norm_nonneg _).trans (hu 0)
  have ht2 : 0 ≤ t₂ := (abs_nonneg _).trans (hr 0)
  have hb1' : 𝔟 ^ (-bjExp) ≤ 𝔟 ^ (-(3 * bsExp / 4)) :=
    Real.rpow_le_rpow_of_exponent_le h𝔟1.le (by norm_num [bjExp, bsExp])
  have hb2 : 𝔟 ^ (-bjExp) ≤ 𝔟 ^ (-bsExp) :=
    Real.rpow_le_rpow_of_exponent_le h𝔟1.le (by norm_num [bjExp, bsExp])
  have hy' : ∀ x, 0 < d'.y x := fun x => by
    have e : d'.y x = d.y x * (1 + (u x).im) := by
      change (d'.ν x).im = _
      rw [hν']
      simp [RespData.y]
      ring
    have h1 := (Complex.abs_im_le_norm (u x)).trans (hu x)
    rw [e]
    exact mul_pos (hy0 x) (by linarith [(abs_le.1 h1).1])
  -- (15.7) [co:diag] at `p = 1.02` from the passive line at the widths `2^k`
  have hdg : ∀ x, dpow 1.02 (realL d) x x ≤
      (2 : ℝ) ^ ((1.02 : ℝ) + 1) / (1 - 2 ^ (1 - (1.02 : ℝ))) * CP * jumpW d x := by
    refine fun x => diag_le (by norm_num) (by norm_num) hL (fun k z => ?_) x
    have h2 : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
    have hw : d.m * d.mass z = jumpW d z := by
      simp only [RespData.mass, RespData.h, jumpW]
      field_simp
    have hw0 : 0 < jumpW d z := mul_pos hβ (pow_pos (hy0 z) 2)
    have h := hp (2 ^ k) h2 z
    rwa [hw, div_le_iff₀ hw0, PathWarm.path_passive d hroot hL (by positivity) z] at h
  exact ⟨hd, ⟨hm' ▸ hm, hβ', hy', hdiag', hL', hroot'⟩, hy,
    fun x => (hdg x).trans (mul_le_mul_of_nonneg_right hC₁ (mul_pos hβ (pow_pos (hy0 x) 2)).le),
    jumpSand_of_rest hm' hβe hζ ⟨u, F, _, t₂, t₃, ht3, by linarith, by linarith, hr, hF, hν', hC',
      hRF⟩⟩

end State

/-! ### The frame -/

/-- On the frame of §24 the numerical conditions hold for large `𝔪`, and the frame is one of the
source propagation with `C_Y = 7`. -/
private theorem ei_num (cg Cg Bs CP Cst C ϑ : ℝ) (hBs : 0 < Bs) (hC : 0 < C)
    (hϑ : 0 < ϑ) : ∃ 𝔪₀ : ℝ, ∀ 𝔪 𝔟 CL L₀ Ag : ℝ, 𝔪₀ ≤ 𝔪 →
    ∀ (l : ℕ) [NeZero l] (E : ℝ) (m : ℂ) (n : ℕ) (g : GridNodes n) (N : ℕ) (k : ℕ → ℕ),
    StageFrame 2.9e-7 cg Cg 1e4 CL L₀ Ag 𝔪 𝔟 l E m g N k →
    Inputs_Num Bs CP C Cst 𝔪 𝔟 m.im ϑ ∧ RunFrame 7 1e4 CL L₀ Ag 𝔪 𝔟 l E m g N k := by
  have haE : (0 : ℝ) < 2.9e-7 := by norm_num
  obtain ⟨m₁, h₁⟩ := centralFrame_root 2.9e-7 cg Cg haE 1e4
  obtain ⟨m₂, h₂⟩ := centralFrame_delta 2.9e-7 cg Cg haE ⟨1, 0, C, ϑ⟩ hϑ hC (1 / 2)
    (by norm_num) 1e4
  obtain ⟨m₃, h₃⟩ := centralFrame_delta 2.9e-7 cg Cg haE ⟨1, 0, 1, 1⟩ one_pos one_pos 1
    one_pos 1e4
  obtain ⟨m₄, -, h₄⟩ := PathWarm.path_pow 1e4 (dExp / 10000) (1 / 2) (by norm_num)
    (by norm_num [dExp]) (by norm_num)
  obtain ⟨m₅, h₅⟩ := caps_capHyp Bs 1e4 hBs (by norm_num)
  refine ⟨max m₁ (max m₂ (max m₃ (max m₄ (max m₅ (max 625
    (Real.exp (max 1 (2 * C * Real.sqrt Cst)))))))), ?_⟩
  intro 𝔪 𝔟 CL L₀ Ag h𝔪 l _ E m n g N k hf
  simp only [max_le_iff] at h𝔪
  obtain ⟨q1, q2, q3, q4, q5, q6, q7⟩ := h𝔪
  obtain ⟨a1, a2, -⟩ := h₁ CL L₀ Ag 𝔪 𝔟 l E m n g N k q1 hf
  have b2 := (h₂ CL L₀ Ag 𝔪 𝔟 l E m n g N k q2 hf).2
  have b3 := (h₃ CL L₀ Ag 𝔪 𝔟 l E m n g N k q3 hf).2
  obtain ⟨h𝔟, h𝔟2, hmb, hl, hl32, hlB, hE, hm, -, hg, hk⟩ := hf
  obtain ⟨h𝔟1, hQ⟩ := h₄ 𝔪 𝔟 q4 h𝔟 hmb
  have h𝔪0 : 0 < 𝔪 := by linarith
  have hY0 : 0 < m.im := by linarith
  have hΛ := (Real.le_log_iff_exp_le h𝔪0).2 q7
  have hΛ1 : 1 ≤ Real.log 𝔪 := (le_max_left _ _).trans hΛ
  have hΛ2 : 2 * C * Real.sqrt Cst ≤ Real.log 𝔪 := (le_max_right _ _).trans hΛ
  have hY : 1 ≤ m.im := by
    by_contra h
    have h1 := Real.one_lt_rpow_of_pos_of_lt_one_of_neg hY0 (not_le.1 h)
      (show -(0.15 : ℝ) < 0 by norm_num)
    have h2 : (0 : ℝ) < 𝔟 ^ (-(1 : ℝ)) := Real.rpow_pos_of_pos h𝔟 _
    have h3 : (1 : ℝ) * m.im ^ (-(0.15 : ℝ)) + 𝔟 ^ (-(1 : ℝ)) ≤ 1 := b3
    linarith
  have hY2 : m.im ≤ 𝔪 ^ (1 / 2 : ℝ) := by
    obtain ⟨t, ht⟩ : ∃ t : ℝ, t = 𝔪 ^ (1 / 4 : ℝ) := ⟨_, rfl⟩
    have h1 : Real.log 𝔪 ≤ 𝔪 ^ (1 / 4 : ℝ) / (1 / 4) := Real.log_le_rpow_div h𝔪0.le (by norm_num)
    have h2 : 5 ≤ t := by
      have := Real.rpow_le_rpow (by norm_num) q6 (show (0 : ℝ) ≤ 1 / 4 by norm_num)
      rw [show (625 : ℝ) = 5 ^ (4 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)] at this
      norm_num at this
      rw [ht]
      norm_num
      exact this
    have h3 : 𝔪 ^ (1 / 2 : ℝ) = t ^ 2 := by
      rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul h𝔪0.le]; norm_num
    rw [← ht] at h1
    rw [h3]
    nlinarith
  have hK : 𝔪 ^ (1 / 2 : ℝ) ≤ 𝔪 / m.im := by
    rw [le_div_iff₀ hY0]
    calc 𝔪 ^ (1 / 2 : ℝ) * m.im ≤ 𝔪 ^ (1 / 2 : ℝ) * 𝔪 ^ (1 / 2 : ℝ) := by gcongr
      _ = 𝔪 := by rw [← Real.rpow_add h𝔪0]; norm_num
  refine ⟨⟨by linarith, h𝔟1, hY, hK, b2, hQ, ?_, h₅ 𝔪 𝔟 _ q5 h𝔟 h𝔟2 hmb hK
    (div_le_self h𝔪0.le hY)⟩, h𝔟, h𝔟2, hmb, hl, hl32, hlB, ?_, a1, by linarith, hm, hg, hk⟩
  · have h1 : 0 ≤ C * Real.sqrt Cst := by positivity
    nlinarith
  · exact (hE.trans (Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num))).trans
      (by norm_num)

/-- The inputs of §26 from the lines of §24 in the central range: the frame of the source run,
(26.2), (26.3) at the nodes and incoming states from `51 log 𝔪` on, and the join conditions from
the data of Proposition 9 [co:jump]. `C_*` depends on `C_x, C_P, B_*` only. -/
theorem end_inputs (cg Cg Bs CP Cx : ℝ) (hcg : 0 < cg) (hCg : 0 < Cg) (hBs : 0 < Bs)
    (hCP : 0 < CP) : ∃ Cst : ℝ, 1 ≤ Cst ∧
    ∀ CL aρ Cc aEnd bS L₀ C ϑ : ℝ, 32 ≤ CL → 19 ≤ aρ → 0 < Cc → 0 < aEnd → 0 < bS → bS < 1 →
      1 ≤ L₀ → 0 < C → 0 < ϑ →
    ∃ C₁ CY 𝔪₀ : ℝ, 1 ≤ C₁ ∧ 1 ≤ CY ∧ ∀ 𝔪 𝔟 Ag : ℝ, 𝔪₀ ≤ 𝔪 →
    ∀ (l : ℕ) [NeZero l] (E : ℝ) (m : ℂ) (n : ℕ) (Ωs : Fin (n + 1) → Type)
      [∀ k, MeasurableSpace (Ωs k)] (g : GridNodes n) (N : ℕ) (k : ℕ → ℕ),
    StageFrame 2.9e-7 cg Cg 1e4 CL L₀ Ag 𝔪 𝔟 l E m g N k →
    RunFrame CY 1e4 CL L₀ Ag 𝔪 𝔟 l E m g N k ∧
    let ρ := ((l : ℝ) ^ 2) ^ (-aρ)
    ∀ (κ : Type) (c : StageCorr' l (GridSpace (Site l) n Ωs) κ) (ω : GridSpace (Site l) n Ωs),
    (∀ i, k 0 ≤ i → i ≤ k N → 51 * Real.log 𝔪 ≤ gridTime g i →
      OrdAt Bs CP C ϑ 𝔪 𝔟 l E m (stageData' E 𝔪 𝔟 ρ m g c k ω i) (gridTime g i) →
      LateLines (stageData' E 𝔪 𝔟 ρ m g c k ω i) 𝔪 𝔟 (gridTime g i) Cx →
      EndState (stageData' E 𝔪 𝔟 ρ m g c k ω i) Cst 𝔪 𝔟) ∧
    ∀ j ≤ N, 51 * Real.log 𝔪 ≤ gridTime g (k j) →
      OrdAt Bs CP C ϑ 𝔪 𝔟 l E m (stagePre' E 𝔪 𝔟 ρ m g c k ω j) (gridTime g (k j)) →
      LateLines (stagePre' E 𝔪 𝔟 ρ m g c k ω j) 𝔪 𝔟 (gridTime g (k j)) Cx →
      EndState (stagePre' E 𝔪 𝔟 ρ m g c k ω j) Cst 𝔪 𝔟 ∧
      (c.AllowedAt' (𝔟 ^ (-bcExp)) j ω (stagePre' E 𝔪 𝔟 ρ m g c k ω j) →
        CellGeom (stagePre' E 𝔪 𝔟 ρ m g c k ω j) (c.cell j) Cc →
        JumpAt Bs C aEnd bS 𝔪 𝔟 l E m (stagePre' E 𝔪 𝔟 ρ m g c k ω j) (gridTime g (k j)) →
        SrcJoinOK (stagePre' E 𝔪 𝔟 ρ m g c k ω j) (stageData' E 𝔪 𝔟 ρ m g c k ω (k j)) 𝔟 C₁) := by
  obtain ⟨Cst, hCst⟩ : ∃ Cst, Cst = max 1 (max (Bs + 1) (max Cx (4 * CP))) := ⟨_, rfl⟩
  have c1 : 1 ≤ Cst := hCst ▸ le_max_left _ _
  have c2 : Bs + 1 ≤ Cst := hCst ▸ (le_max_left _ _).trans (le_max_right _ _)
  have c3 : Cx ≤ Cst :=
    hCst ▸ ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have c4 : 4 * CP ≤ Cst :=
    hCst ▸ ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  refine ⟨Cst, c1, ?_⟩
  intro CL aρ Cc aEnd bS L₀ C ϑ _ _ hCc haE hbS hb1 _ hC hϑ
  obtain ⟨Cd, hCd⟩ : ∃ Cd : ℝ,
      Cd = (2 : ℝ) ^ ((1.02 : ℝ) + 1) / (1 - 2 ^ (1 - (1.02 : ℝ))) := ⟨_, rfl⟩
  have haE' : (0 : ℝ) < 2.9e-7 := by norm_num
  have hcf : 0 < cg / 7 := by positivity
  obtain ⟨m₁, h₁⟩ := ei_num cg Cg Bs CP Cst C ϑ hBs hC hϑ
  obtain ⟨m₂, h₂⟩ := ei_join 1e4 CL CP C aEnd bS Cc (6400 / (cg / 7) + 800) (by norm_num) hC haE
    hbS hb1 hCc (by positivity)
  obtain ⟨m₃, h₃⟩ := BorelJoinPoinc_localPoinc (centralFrame 2.9e-7 cg Cg) hcf
    (centralFrame_base _ _ _) (centralFrame_root _ _ _ haE')
    (centralFrame_symbol _ _ _ haE' hcg hCg) 1e4 (by norm_num)
  refine ⟨max 1 (Cd * CP), 7, max m₁ (max m₂ m₃), le_max_left _ _, by norm_num, ?_⟩
  intro 𝔪 𝔟 Ag h𝔪 l _ E m n Ωs _ g N k hf
  simp only [max_le_iff] at h𝔪
  obtain ⟨hn, hrun⟩ := h₁ 𝔪 𝔟 CL L₀ Ag h𝔪.1 l E m n g N k hf
  refine ⟨hrun, ?_⟩
  intro ρ κ c ω
  obtain ⟨h𝔟, h𝔟2, hmb, hl, -, hlB, -, -, -, -, hkm, -, hk0, -, -⟩ := id hf
  have h𝔪0 : 0 < 𝔪 := by linarith [hn.h𝔪]
  have hY : 0 < m.im := one_pos.trans_le hn.hY
  have hs : ∀ j ω, (stageCorrE' c j ω).IsSymm := stageCorrE'_isSymm c
  constructor
  · intro i hi _ hsi hO hL
    have hy := fun x => ei_field hY hO hn.hΔ x
    exact ei_endState hn h𝔟2 hC hCP c2 c4 c3 (PathWarm.path_dataRoot E 𝔪 𝔟 ρ m g _ k hs hkm h𝔪0 hY
      hn.h𝔟 ω i hi fun x => one_half_pos.trans_le (hy x).1) hsi hO hL
  · intro j _ hsj hO hL
    have hy := fun x => ei_field hY hO hn.hΔ x
    obtain ⟨hsome, hroot⟩ := PathWarm.path_preRoot E 𝔪 𝔟 ρ m g _ k hs hkm h𝔪0 hY hn.h𝔟 ω j
      fun x => one_half_pos.trans_le (hy x).1
    refine ⟨ei_endState hn h𝔟2 hC hCP c2 c4 c3 hroot hsj hO hL, fun hA hG hJ => ?_⟩
    have hsj0 : dExp * Real.log 𝔟 ≤ gridTime g (k j) :=
      hk0 ▸ gridTime_mono g (hkm.monotone (Nat.zero_le _))
    have hd1 : 1 ≤ 𝔟 ^ dExp := Real.one_le_rpow hn.h𝔟.le (by norm_num [dExp])
    have hR2 : capLen 𝔟 (dExp * Real.log 𝔟) (gridTime g (k j)) ≤ 𝔟 ^ dExp :=
      max_le hd1 (mul_le_of_le_one_right (by linarith) (Real.exp_le_one_iff.2 (by linarith)))
    have hA0 : 0 < capA (𝔪 / m.im) 𝔟 (dExp * Real.log 𝔟) (gridTime g (k j)) := by
      unfold capA; positivity
    have hh : (stagePre' E 𝔪 𝔟 ρ m g c k ω j).h =
        (clData (l := l) E (1 / 𝔪) m.im (0, 0) (fun _ => m)).h * Real.exp (-gridTime g (k j)) :=
      BorelJoinPoinc_baseData_h _ E E (1 / 𝔪) m.im _ _ _
    have hLP := h₃ CL L₀ Ag 𝔪 𝔟 l E m n g N k h𝔪.2.2 hf (stagePre' E 𝔪 𝔟 ρ m g c k ω j)
      (gridTime g (k j)) hsj0 hh hJ.2.2.1
    obtain ⟨hok, hjo⟩ := h₂ 𝔪 𝔟 h𝔪.2.1 h𝔟 h𝔟2 hmb l hl hlB _ (le_max_left _ _) hR2 _ _ _ _ _ _
      (max 1 (Cd * CP)) (ei_root hroot) hy hO.2.2.2.2.2.2.2.2.2.1 (hCd ▸ le_max_right _ _) hJ hA0
      hLP κ (c.cell j) (c.V j ω) (c.Φ j ω) hG hA
    have hEe : stageCorrE' c j ω = cellEtot (c.cell j) (c.V j ω) (c.Φ j ω) :=
      PathWarm.stageCorrE'_eq_cellEtot c j ω fun i => (hA i).1.1
    rw [← hEe] at hok hjo
    have hjoin := prop_asm_data_join E 𝔪 𝔟 ρ m g hs hkm h𝔪0 hY hsome hok
    change SrcJoinOK _ (stageDataE E 𝔪 𝔟 ρ m g (stageCorrE' c) k ω (k j)) 𝔟 _
    rw [hjoin]
    exact hjo

end Anderson2D.RLists
