module

public import Anderson2D.Growth.Jump
public import Anderson2D.Resp.Defs
public import Anderson2D.Resp.TransferUnif

/-!
# The gap on the segment

The gap of the pencil of the restored matrix at every point of the segment between the two roots,
§18.2 and §34.4.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory Filter Topology
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Return Anderson2D.Unif
open Anderson2D.Lists Anderson2D.TwoGauss
open Anderson2D.Probe Anderson2D.Resp Anderson2D.Growth
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace Anderson2D.Trans

section SegGap

open Anderson2D.Spatial Anderson2D.Host

/-- Along the segment between two fields with positive imaginary parts the pencil of a real
symmetric matrix is invertible. -/
private theorem trn_segGap_isUnit {l : ℕ} [NeZero l] {M : Matrix (Site l) (Site l) ℂ}
    {E β t : ℝ} {ν ν' : Site l → ℂ} (hM : RealSym M) (hβ : 0 < β) (hν : ∀ x, 0 < (ν x).im)
    (hν' : ∀ x, 0 < (ν' x).im) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    IsUnit (fieldPencil M E β fun x => ν x + (t : ℂ) * (ν' x - ν x)) := by
  rw [isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  refine root_det_ne_zero hM.1 hβ fun x => ?_
  have e : (ν x + (t : ℂ) * (ν' x - ν x)).im = (1 - t) * (ν x).im + t * (ν' x).im := by
    simp [Complex.mul_im]
    ring
  rw [e]
  rcases ht.2.lt_or_eq with ht1 | rfl
  · have h1 : 0 < (1 - t) * (ν x).im := mul_pos (by linarith) (hν x)
    have h2 : 0 ≤ t * (ν' x).im := mul_nonneg ht.1 (hν' x).le
    linarith
  · simpa using hν' x

/-- The unrestored case `κ = 0`, `Δ_all = 0` of §10.2.3: the only positive root is `ν`, so the
segment is one point and the gap there is `q ≤ (1 + q)/2`. -/
private theorem trn_segGap_unrestored {l : ℕ} [NeZero l] {H : Matrix (Site l) (Site l) ℂ}
    {E q : ℝ} {d : RespData l} (hH : RealSym H) (hroot : IsPositiveRoot H E d.β d.ν)
    (hG : d.G = (fieldPencil H E d.β d.ν)⁻¹) (hβ : 0 < d.β) (hq : 0 ≤ q) (hq1 : q < 1)
    (hQ : OpNormLe (analyticQ d.G d.β) q) :
    ∀ ν' : Site l → ℂ, IsPositiveRoot (H + 0) E d.β ν' → ∀ t ∈ Set.Icc (0 : ℝ) 1,
      OpNormLe (analyticQ
        (fieldPencil (H + 0) E d.β fun x => d.ν x + (t : ℂ) * (ν' x - d.ν x))⁻¹ d.β)
        ((1 + q) / 2) := by
  intro ν' h' t _
  rw [add_zero] at h' ⊢
  have hν' : ν' = d.ν :=
    positiveRoot_unique hH.1 hH.2 hβ ⟨hq, hq1⟩ hroot (by rw [← hG]; exact hQ) h'
  subst hν'
  have e : (fun x => d.ν x + (t : ℂ) * (d.ν x - d.ν x)) = d.ν := by
    funext x
    simp
  rw [e, ← hG]
  exact rootFixed_op_mono hq (by linarith) hQ

/-- The restored case of §10.2.3: from the fixed point `d_*` of (10.18)–(10.21), the field
`ν + d_*/√h` is the only positive root of `H + Δ_all`, and along the segment to it the pencil of
`H + Δ_all` is `(G^b)⁻¹ − √(𝔪β) diag(t d_*)`, so the gap on the segment is that of (10.20). -/
private theorem trn_segGap_of_fixed {l : ℕ} [NeZero l] {H Δ : Matrix (Site l) (Site l) ℂ}
    {E q : ℝ} {d : RespData l} (hHΔ : RealSym (H + Δ)) (hm : 0 < d.m) (hβ : 0 < d.β)
    (hq : 0 ≤ q) (hq1 : q < 1)
    (hGbP : gB d Δ = (fieldPencil (H + Δ) E d.β d.ν)⁻¹) (hGb : IsUnit (gB d Δ).det)
    (ds : Site l → ℂ) (hfix : corrMap d (gB d Δ) ds = ds)
    (hPds : IsUnit (rootFixed_Pd d (gB d Δ) ds).det)
    (hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, OpNormLe
      (analyticQ (gField d (gB d Δ) (fun x => (t : ℂ) * ds x)) d.β) ((1 + q) / 2))
    (hdiag : ∀ x, ‖gField d (gB d Δ) ds x x - gB d Δ x x‖ ≤ (gB d Δ x x).im / 2)
    (hyb : ∀ x, 0 < (gB d Δ x x).im) :
    ∀ ν' : Site l → ℂ, IsPositiveRoot (H + Δ) E d.β ν' → ∀ t ∈ Set.Icc (0 : ℝ) 1,
      OpNormLe (analyticQ
        (fieldPencil (H + Δ) E d.β fun x => d.ν x + (t : ℂ) * (ν' x - d.ν x))⁻¹ d.β)
        ((1 + q) / 2) := by
  have hh : 0 < d.h := div_pos hβ hm
  have hshC : ((Real.sqrt d.h : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 hh).ne'
  have hpdet : IsUnit (fieldPencil (H + Δ) E d.β d.ν).det := by
    rw [← isUnit_nonsing_inv_det_iff, ← hGbP]
    exact hGb
  have hpen : ∀ w : Site l → ℂ,
      fieldPencil (H + Δ) E d.β (fun x => d.ν x + w x / ((Real.sqrt d.h : ℝ) : ℂ)) =
        rootFixed_Pd d (gB d Δ) w := fun w => by
    rw [rootCorrect_pencil_shift, rootFixed_Pd, hGbP, nonsing_inv_nonsing_inv _ hpdet]
    congr 1
    ext a b
    by_cases hab : a = b
    · subst hab
      simp only [Matrix.smul_apply, diagonal_apply_eq, smul_eq_mul]
      have hk' : ((Real.sqrt d.h : ℝ) : ℂ) * ((Real.sqrt (d.m * d.β) : ℝ) : ℂ) = (d.β : ℂ) := by
        rw [← Complex.ofReal_mul, rootCorrect_sqrt_hs d hm hβ]
      rw [← hk']
      field_simp
    · simp [diagonal_apply_ne _ hab]
  set νs : Site l → ℂ := fun x => d.ν x + ds x / ((Real.sqrt d.h : ℝ) : ℂ) with hνs
  have hGds : (fieldPencil (H + Δ) E d.β νs)⁻¹ = gField d (gB d Δ) ds := by
    rw [hνs, hpen, rootFixed_gField_eq]
  have hdiagν : ∀ x, gField d (gB d Δ) ds x x = νs x := fun x => by
    have h1 := congrFun hfix x
    simp only [corrMap] at h1
    simp only [hνs]
    rw [← h1]
    field_simp
    ring
  have hyν : ∀ x, 0 < (νs x).im := fun x => by
    have h1 := hdiag x
    rw [hdiagν] at h1
    have h2 := Complex.abs_im_le_norm (νs x - gB d Δ x x)
    rw [Complex.sub_im] at h2
    have h3 := abs_le.1 (h2.trans h1)
    linarith [h3.1, hyb x]
  have hroot : IsPositiveRoot (H + Δ) E d.β νs :=
    ⟨by rw [hνs, hpen]; exact hPds, fun x => by rw [hGds]; exact (hdiagν x).symm, hyν⟩
  have hgap : AnalyticGap (analyticQ (fieldPencil (H + Δ) E d.β νs)⁻¹ d.β) ((1 + q) / 2) := by
    have h1 := hseg 1 ⟨zero_le_one, le_rfl⟩
    have e1 : (fun x => ((1 : ℝ) : ℂ) * ds x) = ds := by
      funext x
      simp
    rw [e1] at h1
    rw [hGds]
    exact h1
  intro ν' h' t ht
  have hν' : ν' = νs :=
    positiveRoot_unique hHΔ.1 hHΔ.2 hβ ⟨by linarith, by linarith⟩ hroot hgap h'
  have e : (fun x => d.ν x + (t : ℂ) * (ν' x - d.ν x)) =
      fun x => d.ν x + ((t : ℂ) * ds x) / ((Real.sqrt d.h : ℝ) : ℂ) := by
    funext x
    rw [hν', hνs]
    ring
  rw [e, hpen (fun x => (t : ℂ) * ds x), ← rootFixed_gField_eq]
  exact hseg t ht

set_option maxHeartbeats 1000000 in
-- the proof assembles the constants and every passage of §10.2.3 in one declaration
/-- **B2.** (10.20) at every point of the segment between the two roots: the gap
of the pencil of the restored matrix is at most `(1 + q)/2`, with constants fixed before the
exponents of the tests. -/
theorem trn_segGap (κm κp clo chi : ℝ) (hκ : 0 < κm ∧ κm ≤ κp) (hc : 0 < clo ∧ clo ≤ chi) :
    ∀ (k : ℕ) (S : ℕ → ℝ), 120 ≤ k → Monotone S → (∀ j, 1 ≤ S j) →
    ∀ ρ₀ q Hn Cpol cvol : ℝ, 0 < ρ₀ → 0 ≤ q → q < 1 → 0 < Hn → 0 < Cpol → 0 < cvol →
      cvol ≤ 1 →
    ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ An : ℝ, 0 < An → ∃ s m₀ : ℝ, 0 < s ∧
    ∀ b τ α : ℝ, 0 < b → b ≤ 1 / 200 → 0 < τ →
      τ ≤ min (b / 200) (1 / (1000 * ((k : ℝ) + 15))) → 0 < α → α ≤ τ / 100 →
    ∀ (l : ℕ) [NeZero l] (H Δall : Matrix (Site l) (Site l) ℂ) (E : ℝ) (d : RespData l)
      (cg : Spatial.CellGrid l) (Δc : Fin cg.k₁ × Fin cg.k₂ → Matrix (Site l) (Site l) ℂ)
      (Sc : Fin cg.k₁ × Fin cg.k₂ → Finset (Site l)) (T κ : ℝ),
      m₀ ≤ d.m → C₀ * Real.log (Real.exp 1 * d.m) ≤ α * T →
      T ≤ pVol l / 100 → pVol l ≤ cvol * d.m →
      TransferHyp H E d cg Δall Δc Sc κm κp clo chi k S q Hn An b τ α T (d.m ^ Cpol) κ →
      (∀ t : ZMod l, (cg.cx (t + 1)).val = (cg.cx t).val ∨
        (cg.cx (t + 1)).val = ((cg.cx t).val + 1) % cg.k₁) →
      (∀ t : ZMod l, (cg.cy (t + 1)).val = (cg.cy t).val ∨
        (cg.cy (t + 1)).val = ((cg.cy t).val + 1) % cg.k₂) →
      (1 ≤ κ ∨ (κ = 0 ∧ Δall = 0)) → κ / d.m ≤ s →
      ∀ ν' : Site l → ℂ, IsPositiveRoot (H + Δall) E d.β ν' → ∀ t ∈ Set.Icc (0 : ℝ) 1,
        IsUnit (fieldPencil (H + Δall) E d.β fun x => d.ν x + (t : ℂ) * (ν' x - d.ν x)) ∧
        OpNormLe (analyticQ
          (fieldPencil (H + Δall) E d.β fun x => d.ν x + (t : ℂ) * (ν' x - d.ν x))⁻¹ d.β)
          ((1 + q) / 2) := by
  obtain ⟨Cj, Cgeo, hCjg, hTP⟩ :=
    transfer_patch'' κm κp clo chi hκ hc
  intro k S hk hSm hS1 ρ₀ q Hn Cpol cvol hρ₀ hq hq1 hHn hCpol hcvol hcvol1
  obtain ⟨C₁₀, hC₁₀, hTPA⟩ := hTP k S hk hSm hS1 q Hn Cpol cvol hq hq1 hHn hCpol hcvol hcvol1
  have hκm := hκ.1
  have hκp : 0 ≤ κp := by linarith [hκ.2]
  set K₀ : ℝ := 1 + (1 + κp) / κm with hK₀
  have hK₀1 : 1 ≤ K₀ := by
    have : 0 ≤ (1 + κp) / κm := by positivity
    linarith
  set a : ℝ := 1 / (3 * K₀ ^ (k + 10)) with ha
  have ha0 : 0 < a := by positivity
  set Y : ℝ := ((k + 10 + 15 : ℕ) : ℝ) + |Real.log a| + 1 with hY
  have hY0 : 0 ≤ Y := by positivity
  set C₀ : ℝ := C₁₀ + Cpol + 4 + Y with hC₀def
  have hC₀1 : 1 ≤ C₀ := by linarith
  refine ⟨C₀, hC₀1, fun An hAn => ?_⟩
  obtain ⟨C₁, s₁, m₁, hC₁, hs₁, hP⟩ := hTPA An hAn
  have hchi : 0 < chi := lt_of_lt_of_le hc.1 hc.2
  have he8 : 8 ≤ k + 10 := by omega
  set c₀ : ℝ := κm / (2 * (κm + κp + 1)) with hc₀
  have hc₀0 : 0 < c₀ := by positivity
  set BK : ℝ := (2 / c₀) ^ (8 * k) * Real.sqrt (chi * Hn) with hBK
  have hBK0 : 0 < BK := by positivity
  set L₀ : ℝ := Cgeo (k + 10) * (1 + An + Cj (k + 10) * (1 + S (k + 10)) ^ (2 * (k + 10) + 6))
    with hL₀
  have hL₀0 : 0 ≤ L₀ := by
    have := (hCjg (k + 10)).1
    have := (hCjg (k + 10)).2
    have := hS1 (k + 10)
    positivity
  set L : ℝ := L₀ + 1 with hL
  have hL0 : 0 < L := by positivity
  set A₁ : ℝ := C₁ + 1 with hA₁
  have hA₁0 : 0 < A₁ := by positivity
  set D₄ : ℝ := Cj 4 * (1 + S 4) ^ (2 * 4 + 6) with hD₄
  have hD₄0 : 0 ≤ D₄ := by
    have := (hCjg 4).1
    have := hS1 4
    positivity
  set Dc : ℝ := Real.sqrt 2 * D₄ / c₀ ^ 4 + 1 with hDc
  have hDc0 : 0 < Dc := by positivity
  set Zc : ℝ := 2 ^ (k + 10) * 32 with hZc
  have hZc0 : 0 < Zc := by positivity
  set B' : ℝ := BK + A₁ with hB'
  set εd : ℝ := min 1 ((1 - q) / (448 * BK)) with hεd
  have hεd0 : 0 < εd := lt_min one_pos (div_pos (by linarith) (by positivity))
  have hεd1 : εd ≤ 1 := min_le_left _ _
  have hεq : 112 * εd * BK ≤ (1 - q) / 4 := by
    have h1 : εd ≤ (1 - q) / (448 * BK) := min_le_right _ _
    have h2 : 112 * εd * BK ≤ 112 * ((1 - q) / (448 * BK)) * BK := by gcongr
    refine h2.trans (le_of_eq ?_)
    field_simp
    norm_num
  set Kst : ℝ := 2 * (4 / εd ^ 3 * A₁) / (1 - q) + 1 with hKst
  have hKst0 : 0 < Kst := by
    have : 0 < 1 - q := by linarith
    positivity
  have hball : 4 / εd ^ 3 * A₁ ≤ (1 - q) / 2 * Kst := by
    rw [hKst]
    have : 0 < 1 - q := by linarith
    have e1 : (1 - q) / 2 * (2 * (4 / εd ^ 3 * A₁) / (1 - q) + 1) =
        4 / εd ^ 3 * A₁ + (1 - q) / 2 := by field_simp
    rw [e1]
    linarith
  set Cb1 : ℝ := A₁ + 6 * L * Zc * B' * Kst with hCb1
  have hCb10 : 0 < Cb1 := by positivity
  set s : ℝ := min s₁ (min 1 (min (1 / (2 * L * Zc * Kst))
    (min (1 / (64 * Dc ^ 2 * Kst)) ((1 - q) / (64 * Cb1))))) with hs
  have hs0 : 0 < s := by
    have : 0 < 1 - q := by linarith
    refine lt_min hs₁ (lt_min one_pos (lt_min (by positivity) (lt_min (by positivity)
      (by positivity))))
  refine ⟨s, max m₁ 1, hs0, ?_⟩
  intro b τ α hb hb1 hτ hτb hα hατ l _ H Δall E d cg Δc Sc T κ hm₀ hT₀ hTvol hvol hTH hox
    hoy hκ01 hκs
  obtain ⟨hH, hroot, hG, hm, hβT, hcomp, hmass, hpre, hΔr, -, -, hpatch, -, -⟩ := id hTH
  obtain ⟨hQ, hcap, hJ, -⟩ := hpre
  have hβ : 0 < d.β := by rw [hβT]; positivity
  have hHΔ : RealSym (H + Δall) := transferSquares_rs_add hH hΔr
  -- invertibility holds at every point; it remains to bound the gap
  suffices key : ∀ ν' : Site l → ℂ, IsPositiveRoot (H + Δall) E d.β ν' →
      ∀ t ∈ Set.Icc (0 : ℝ) 1, OpNormLe (analyticQ
        (fieldPencil (H + Δall) E d.β fun x => d.ν x + (t : ℂ) * (ν' x - d.ν x))⁻¹ d.β)
        ((1 + q) / 2) from fun ν' h' t ht =>
    ⟨trn_segGap_isUnit hHΔ hβ hroot.2.2 h'.2.2 ht, key ν' h' t ht⟩
  rcases hκ01 with hκ1 | ⟨rfl, rfl⟩
  swap
  · exact trn_segGap_unrestored hH hroot hG hβ hq hq1 hQ
  -- the restored case `κ ≥ 1`
  have hτ1 : τ ≤ 1 / 1000 := by
    have h1 := (le_min_iff.1 hτb).2
    have h2 : 1 / (1000 * ((k : ℝ) + 15)) ≤ 1 / 1000 :=
      one_div_le_one_div_of_le (by norm_num) (by
        have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        nlinarith)
    linarith
  set Clog : ℝ := max 1 (max (Cpol / α) (max (71 / (100 * τ)) (max (4 / τ) Y))) with hClog
  have hClog1 : 1 ≤ Clog := le_max_left _ _
  have hClogP : Cpol / α ≤ Clog := le_trans (le_max_left _ _) (le_max_right _ _)
  have hClog71 : 71 / (100 * τ) ≤ Clog :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  have hClogX : Y ≤ Clog := le_trans (le_max_right _ _)
    (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
  have hle : Clog ≤ C₀ / α := by
    have hτb1 := (le_min_iff.1 hτb).1
    have hα1 : α ≤ 1 := by linarith
    refine max_le ?_ (max_le (div_le_div_of_nonneg_right (by linarith) hα.le)
      (max_le ?_ (max_le ?_ ?_)))
    · rw [le_div_iff₀ hα]
      linarith
    · rw [div_le_div_iff₀ (by positivity) hα]
      nlinarith [mul_le_mul_of_nonneg_right hC₀1 hτ.le]
    · rw [div_le_div_iff₀ hτ hα]
      exact mul_le_mul (by linarith) (by linarith) hα.le (by linarith)
    · rw [le_div_iff₀ hα]
      exact (mul_le_of_le_one_right hY0 hα1).trans (by linarith)
  have hm1 : 1 ≤ d.m := le_trans (le_max_right _ _) hm₀
  have hT : Clog * Real.log (Real.exp 1 * d.m) ≤ T := patch_absorb hα hm1 hle hT₀
  have hlog : 1 ≤ Real.log (Real.exp 1 * d.m) := by
    rw [Real.log_mul (Real.exp_pos 1).ne' hm.ne', Real.log_exp]
    have := Real.log_nonneg hm1
    linarith
  have hTC : Clog ≤ T := le_trans (le_mul_of_one_le_right (by linarith) hlog) hT
  have hT0 : 0 ≤ T := by linarith
  have hy : ∀ a, 0 < d.y a := hroot.2.2
  have hcap' : ∀ x, ‖d.ν x‖ + 1 / d.y x ≤ Real.exp (α * T) := fun x => by
    have := hcap x x x
    have := norm_nonneg (d.G x x)
    linarith
  set ρ : ℝ := κ / d.m with hρ
  have hρ0 : 0 < ρ := by positivity
  have hρs : ρ ≤ s := hκs
  have hρs₁ : ρ ≤ s₁ := hρs.trans (min_le_left _ _)
  have hρ1 : ρ ≤ 1 := hρs.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hρ2 : ρ ≤ 1 / (2 * L * Zc * Kst) :=
    hρs.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hρ3 : ρ ≤ 1 / (64 * Dc ^ 2 * Kst) := hρs.trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hρ4 : ρ ≤ (1 - q) / (64 * Cb1) := hρs.trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  have hlogpos : 0 ≤ Real.log (Real.exp 1 * d.m) := by linarith
  have hT₁ : C₁₀ * Real.log (Real.exp 1 * d.m) ≤ α * T :=
    le_trans (mul_le_mul_of_nonneg_right (by linarith) hlogpos) hT₀
  have hPx := hP b τ α hb hb1 hτ hτb hα hατ l H Δall E d cg Δc Sc T κ
    (le_trans (le_max_left _ _) hm₀) hT₁ hTvol hvol hTH hox hoy (Or.inl hκ1) hρs₁
  -- the resolvents
  have hpdet : IsUnit (fieldPencil H E d.β d.ν).det := hroot.1
  have hGbP : gB d Δall = (fieldPencil (H + Δall) E d.β d.ν)⁻¹ := rootCorrect_gB_eq hpdet hG Δall
  have hpdet' : IsUnit (fieldPencil (H + Δall) E d.β d.ν).det :=
    isUnit_iff_ne_zero.2 (root_det_ne_zero hHΔ.1 hβ hy)
  have hGb : IsUnit (gB d Δall).det := by rw [hGbP]; exact isUnit_nonsing_inv_det _ hpdet'
  have hGs : (gB d Δall)ᵀ = gB d Δall := by rw [hGbP]; exact transferSquares_G_symm hHΔ
  have hGps : ∀ x, (gB d (Δc (cg.cell x)))ᵀ = gB d (Δc (cg.cell x)) := fun x => by
    rw [rootCorrect_gB_eq hpdet hG]
    exact transferSquares_G_symm (transferSquares_rs_add hH (hpatch _).1.2.1)
  have hGds : d.Gᵀ = d.G := by rw [hG]; exact transferSquares_G_symm hH
  have hGν : ∀ z, d.G z z = d.ν z := fun z => by rw [hG]; exact (hroot.2.1 z).symm
  have hrest : ∀ x u, cg.cell u = cg.cell x → ∀ v,
      ‖gB d Δall u v - gB d (Δc (cg.cell x)) u v‖ ≤ Real.exp (-Real.exp (2 * T)) :=
    fun x u hu v => transferCells_restored hτ hτ1 hα hατ hCpol hcvol1 hClogP hClog71 hm1 hT hvol
      hTH (cg.cell x) u (Finset.mem_filter.2 ⟨Finset.mem_univ _, hu⟩) v
  -- the scales `X = e^T`, `Ω = e^X`, `ε = e^{−X²}`
  obtain ⟨-, hTX, hX1, hXΩ, -, hlΩ, hcard, -, hβ1, hyL, hRy, hh1, hcl, hℓ1, hylL, hyl1, hεX, hΓ0⟩ :=
    rootCorrect_scales d hm1 hClog1 hT hvol hcvol1 hβT hy hcap' (by linarith) hτ.le
      (by linarith)
  set X : ℝ := Real.exp T with hX
  set Ω : ℝ := Real.exp X with hΩ
  set ε : ℝ := Real.exp (-Real.exp (2 * T)) with hε
  set yl : ℝ := Real.exp (-(2 * τ * T)) / 2 with hyl
  have hΩ1 : 1 ≤ Ω := hX1.trans hXΩ
  have hΩ0 : 0 < Ω := by linarith
  have hε0 : 0 ≤ ε := (Real.exp_pos _).le
  have hε1 : ε ≤ 1 := Real.exp_le_one_iff.2 (by have := Real.exp_pos (2 * T); linarith)
  have hcard0 : (0 : ℝ) ≤ Fintype.card (Site l) := Nat.cast_nonneg _
  have hβ0 : 0 ≤ d.β := hβ.le
  have hRy0 : ∀ a, 0 ≤ d.β * d.y a := fun a => (mul_pos hβ (hy a)).le
  have hh : 0 < d.h := div_pos hβ hm
  have hcm0 : 0 < 1 / Ω ^ 5 := by positivity
  have hcm1 : 1 / Ω ^ 5 ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact one_le_pow₀ hΩ1
  have hc : ∀ a, 0 < d.mass a := fun a => lt_of_lt_of_le hcm0 (hcl a)
  have hmX : d.m ≤ X := by
    have h1 := Real.add_one_le_exp (Real.log d.m)
    rw [Real.exp_log hm] at h1
    have h2 : Real.log (Real.exp 1 * d.m) = 1 + Real.log d.m := by
      rw [Real.log_mul (Real.exp_pos 1).ne' hm.ne', Real.log_exp]
    have h3 : Real.log (Real.exp 1 * d.m) ≤ T :=
      le_trans (le_mul_of_one_le_left hlogpos hClog1) hT
    calc d.m = Real.exp (Real.log d.m) := (Real.exp_log hm).symm
      _ ≤ X := Real.exp_le_exp.2 (by linarith)
  have hρL : 1 / Ω ≤ ρ := by
    calc 1 / Ω ≤ 1 / d.m := one_div_le_one_div_of_le hm (hmX.trans hXΩ)
      _ ≤ κ / d.m := div_le_div_of_nonneg_right hκ1 hm.le
  -- the patch data
  have hvi : ∀ x, yl ≤ (gB d Δall x x).im := fun x => (hPx x).2.2.2.2.2.1
  have htiny : ε * Ω ^ (k + 10 + 15) ≤ 1 / (3 * K₀ ^ (k + 10)) := by
    rw [hεX]
    exact rootCorrect_tiny X a (k + 10 + 15) ha0 (by linarith)
  obtain ⟨hb1', hb2, hb3, hb4, hb5⟩ := rootCorrect_budget Ω ε K₀ ρ yl
    (Fintype.card (Site l) : ℝ) d.β d.h (k + 10) (by omega) hΩ1 hε0 hε1 hK₀1 htiny hcard0 hcard
    hρL hylL hyl1 hβ0 hβ1 hh.le hh1
  have hP0 : ∀ (n : ℕ) (u v : Site l),
      1 / (K₀ * Ω) ^ n ≤ rootFixed_P cg n (cg.cell u) (cg.cell v) :=
    fun n u v => by
      have h1 := rootCorrect_cellDist_le cg hox hoy hκm hκp hℓ1 hcomp u v
      have h2 : (cellDist cg (cg.cell u) (cg.cell v) : ℝ) ≤ K₀ * Ω - 1 := by
        have : K₀ * (l : ℝ) ≤ K₀ * Ω := mul_le_mul_of_nonneg_left hlΩ (by linarith)
        rw [hK₀]
        linarith
      have h3 := rootFixed_P_ge cg n _ _ _ h2
      rwa [show 1 + (K₀ * Ω - 1) = K₀ * Ω by ring] at h3
  have hΓ : ∀ u v, ‖gB d Δall u v‖ ≤ Ω ^ 3 := fun u v => by
    have h1 := (pencil_inv_le (E := E) hHΔ hβ (by positivity : (0 : ℝ) < 1 / X) hyL).2
    rw [← hGbP] at h1
    exact (rootCorrect_entry h1 (by positivity) u v).trans hΓ0
  set Gp : Site l → Matrix (Site l) (Site l) ℂ := fun x => gB d (Δc (cg.cell x)) with hGp
  -- the passages
  have hpC : ∀ x K (w : Site l → ℂ), (∀ a ∉ Probe.cellSet cg K, w a = 0) →
      wNorm 4 d.mass (projOn (Probe.cellSet cg (cg.cell x)) *ᵥ
        ((Rmat d * Gp x * Rmat d) *ᵥ w)) ≤
        L₀ * rootFixed_P cg (k + 10) (cg.cell x) K * wNorm (4 / 3) d.mass w := fun x K w hw => by
    have h := (hPx x).2.1 (cg.cell x) K w hw
    rw [rootCorrect_C_eq d hβ] at h
    refine h.trans (le_of_eq ?_)
    rw [hL₀]
    unfold rootFixed_P
    ring
  have hCb := rootCorrect_glob_C d cg hc (gB d Δall) Gp (k + 10) L₀ Ω ε (1 / Ω ^ 5)
    (1 / (K₀ * Ω) ^ (k + 10)) hL₀0 hΩ0.le hε0 hcm0 hcm1 hcl hRy hRy0 hpC hrest (hP0 (k + 10)) hb1'
  have hploc : ∀ x, LocLe cg (fun z => ((Real.sqrt d.h : ℝ) : ℂ) * (Gp x z z - d.ν z))
      (C₁ * ρ) := fun x => by
    have h := (hPx x).2.2.1
    simp only [hGν] at h
    exact h
  have hloc0 := rootCorrect_glob_loc d cg (gB d Δall) Gp (C₁ * ρ) ρ ε (by positivity)
    hρ0.le hploc hrest hb2
  have hpQ : ∀ x J, OpNormLe (projOn (Probe.cellSet cg (cg.cell x)) *
      (rootCorrect_Fm d.β (fun a => a ^ 2) (Gp x) - analyticQ d.G d.β) *
      projOn (Probe.cellSet cg J)) (C₁ * ρ * rootFixed_P cg (k + 10) (cg.cell x) J) :=
    fun x J => by
      have h := (hPx x).2.2.2.1 (cg.cell x) J
      rw [rootCorrect_rpow_P] at h
      exact h
  have hpK : ∀ x J, OpNormLe (projOn (Probe.cellSet cg (cg.cell x)) *
      (rootCorrect_Fm d.β (fun a => ((‖a‖ ^ 2 : ℝ) : ℂ)) (Gp x) - kMat d) *
      projOn (Probe.cellSet cg J)) (C₁ * ρ * rootFixed_P cg (k + 10) (cg.cell x) J) :=
    fun x J => by
      have h := (hPx x).2.2.2.2.1 (cg.cell x) J
      rw [rootCorrect_rpow_P, rootCorrect_Fm_K ⟨d.m, d.β, gB d (Δc (cg.cell x)), d.ν⟩] at h
      exact h
  have hQb := rootCorrect_glob_F cg d.β hβ (fun a => a ^ 2) rootCorrect_phiQ
    (analyticQ d.G d.β) (gB d Δall) Gp (k + 10) (C₁ * ρ) ρ ε (Ω ^ 3) (1 / (K₀ * Ω) ^ (k + 10))
    (by positivity) hρ0.le hε0 (by positivity) hpQ hrest hΓ (hP0 (k + 10)) hb3
  have hKb := rootCorrect_glob_F cg d.β hβ (fun a => ((‖a‖ ^ 2 : ℝ) : ℂ)) rootCorrect_phiK
    (kMat d) (gB d Δall) Gp (k + 10) (C₁ * ρ) ρ ε (Ω ^ 3) (1 / (K₀ * Ω) ^ (k + 10))
    (by positivity) hρ0.le hε0 (by positivity) hpK hrest hΓ (hP0 (k + 10)) hb3
  have hpcol : ∀ x, wNorm 4 d.mass (fun a => ((1 + d.rho a x) ^ 4 : ℝ) *
      ((Rmat d * Gp x) *ᵥ Pi.single x 1) a) ≤ D₄ * Real.sqrt (Gp x x x).im :=
    fun x => (hPx x).1 4 (by omega)
  have hcol := rootCorrect_glob_col d cg hm hβ hc hox hoy hκm hκp hcomp (gB d Δall) Gp hGs hGps
    D₄ Ω ε (1 / Ω ^ 5) yl (1 / (K₀ * Ω) ^ 4) hD₄0 hε0 hcm0 hcm1 hcl hRy hpcol hrest hb5
    (fun x => hvi x) (hP0 4) (by positivity) hb4
  have hQref : ∀ I J, OpNormLe (projOn (Probe.cellSet cg I) * analyticQ d.G d.β *
      projOn (Probe.cellSet cg J)) (BK * rootFixed_P cg (k + 10) I J) := fun I J => by
    have hJ8 : d.J 0 + d.J (8 * k) ≤ Hn := by
      rw [show 8 * k = 2 * (4 * k) by ring]
      exact hJ
    have h := rootCorrect_ref_block d cg hm hβ hy hGds hox hoy hκm hκp hcomp (8 * k) Hn chi hJ8
      (fun I => (hmass I).2) (analyticQ d.G d.β) (fun x z => by
        simp only [analyticQ, of_apply, norm_mul, norm_pow, Complex.norm_real,
          Real.norm_of_nonneg hβ.le]
        exact le_rfl) I J
    exact rootFixed_op_mono (mul_nonneg hBK0.le (rootFixed_P_pos cg _ I J).le)
      (mul_le_mul_of_nonneg_left (rootFixed_P_anti cg (by omega) I J) hBK0.le) h
  have hKref : ∀ I J, OpNormLe (projOn (Probe.cellSet cg I) * kMat d *
      projOn (Probe.cellSet cg J)) (BK * rootFixed_P cg (k + 10) I J) := fun I J => by
    have hJ8 : d.J 0 + d.J (8 * k) ≤ Hn := by
      rw [show 8 * k = 2 * (4 * k) by ring]
      exact hJ
    have h := rootCorrect_ref_block d cg hm hβ hy hGds hox hoy hκm hκp hcomp (8 * k) Hn chi hJ8
      (fun I => (hmass I).2) (kMat d) (fun x z => by
        simp only [kMat, of_apply, Complex.norm_real]
        rw [Real.norm_of_nonneg (by positivity)]) I J
    exact rootFixed_op_mono (mul_nonneg hBK0.le (rootFixed_P_pos cg _ I J).le)
      (mul_le_mul_of_nonneg_left (rootFixed_P_anti cg (by omega) I J) hBK0.le) h
  have hyb : ∀ x, 0 < (gB d Δall x x).im := fun x =>
    lt_of_lt_of_le (by positivity) (hvi x)
  -- the smallness of `ρ`
  have hs1 : L * (Kst * ρ) * (2 ^ (k + 10) * 32) ≤ 1 / 2 := by
    have h1 := mul_le_mul_of_nonneg_left hρ2 (by positivity : (0 : ℝ) ≤ L * Zc * Kst)
    have h2 : L * Zc * Kst * (1 / (2 * L * Zc * Kst)) = 1 / 2 := by field_simp
    rw [h2] at h1
    calc L * (Kst * ρ) * (2 ^ (k + 10) * 32) = L * Zc * Kst * ρ := by rw [hZc]; ring
      _ ≤ 1 / 2 := h1
  have hs2 : 32 * Dc ^ 2 * (Kst * ρ) ≤ 1 / 2 := by
    have h1 := mul_le_mul_of_nonneg_left hρ3 (by positivity : (0 : ℝ) ≤ 32 * Dc ^ 2 * Kst)
    have h2 : 32 * Dc ^ 2 * Kst * (1 / (64 * Dc ^ 2 * Kst)) = 1 / 2 := by field_simp; norm_num
    rw [h2] at h1
    calc 32 * Dc ^ 2 * (Kst * ρ) = 32 * Dc ^ 2 * Kst * ρ := by ring
      _ ≤ 1 / 2 := h1
  have hβ₁e : A₁ * ρ + 6 * L * (2 ^ (k + 10) * 32) * (BK + A₁) * (Kst * ρ) = Cb1 * ρ := by
    rw [hCb1, hB', hZc]
    ring
  have hs3 : 16 * (A₁ * ρ + 6 * L * (2 ^ (k + 10) * 32) * (BK + A₁) * (Kst * ρ)) ≤
      (1 - q) / 4 := by
    rw [hβ₁e]
    have h1 := mul_le_mul_of_nonneg_left hρ4 (by positivity : (0 : ℝ) ≤ 16 * Cb1)
    have h2 : 16 * Cb1 * ((1 - q) / (64 * Cb1)) = (1 - q) / 4 := by field_simp; norm_num
    rw [h2] at h1
    linarith
  have hloc0' : LocLe cg (fun z => ((Real.sqrt d.h : ℝ) : ℂ) * (gB d Δall z z - d.ν z))
      (A₁ * ρ) := rootCorrect_loc_mono (by positivity) (le_of_eq (by rw [hA₁]; ring)) hloc0
  have hQb' : ∀ I J, OpNormLe (projOn (Probe.cellSet cg I) *
      (analyticQ (gB d Δall) d.β - analyticQ d.G d.β) * projOn (Probe.cellSet cg J))
      (A₁ * ρ * rootFixed_P cg (k + 10) I J) := fun I J =>
    rootFixed_op_mono (mul_nonneg (by positivity) (rootFixed_P_pos cg _ I J).le)
      (le_of_eq (by rw [hA₁]; ring)) (hQb I J)
  have hKb' : ∀ I J, OpNormLe (projOn (Probe.cellSet cg I) *
      (kMat ⟨d.m, d.β, gB d Δall, d.ν⟩ - kMat d) * projOn (Probe.cellSet cg J))
      (A₁ * ρ * rootFixed_P cg (k + 10) I J) := fun I J => by
    rw [rootCorrect_Fm_K ⟨d.m, d.β, gB d Δall, d.ν⟩]
    exact rootFixed_op_mono (mul_nonneg (by positivity) (rootFixed_P_pos cg _ I J).le)
      (le_of_eq (by rw [hA₁]; ring)) (hKb I J)
  obtain ⟨ds, hfix, -, hPds, hseg, hdiag, -, -⟩ := rootCorrect_core d cg hm hβ hy
    (gB d Δall) hGb hGs (k + 10) he8 q BK A₁ L Dc ρ εd Kst hq hq1 hBK0.le hA₁0.le hL0.le hρ0.le hρ1
    hεd0 hεd1 hεq hKst0.le hball hs1 hs2 hs3 hQ hQref hKref hCb hloc0' hQb' hKb' hcol hyb
  exact trn_segGap_of_fixed hHΔ hm hβ hq hq1 hGbP hGb ds hfix hPds hseg hdiag hyb

end SegGap

/-- (32.4) [growth:jump] at a round, from the segment gap at `q = 1/8`: the premises are the
transfer hypotheses at the round, `p ≤ K` and the two entry logarithms at most `T/8`. -/
theorem trn_jump (cH : ℝ) (hcH : 0 < cH) : ∃ Clog : ℝ, 0 < Clog ∧
    ∀ (l : ℕ) [NeZero l] (H Δ : Matrix (Site l) (Site l) ℂ) (E T : ℝ) (d : RespData l)
      (ν' : Site l → ℂ), StatePt H E d → RealSym Δ → 1 ≤ d.m → d.β = Real.exp (-T) / d.m →
      HopRange H (d.m ^ cH) → HopRange Δ (d.m ^ cH) → IsPositiveRoot (H + Δ) E d.β ν' →
      Clog * Real.log (Real.exp 1 * d.m) ≤ T → pVol l ≤ d.m → LogCapLe d (T / 8) →
      LogCapLe (restored H Δ E d ν') (T / 8) →
      (∀ t ∈ Set.Icc (0 : ℝ) 1,
        IsUnit (fieldPencil (H + Δ) E d.β fun x => d.ν x + (t : ℂ) * (ν' x - d.ν x)) ∧
        OpNormLe (analyticQ
          (fieldPencil (H + Δ) E d.β fun x => d.ν x + (t : ℂ) * (ν' x - d.ν x))⁻¹ d.β)
          ((1 + 1 / 8) / 2)) →
      JumpLocal d (restored H Δ E d ν') Δ T := by
  obtain ⟨Clog, h0, h⟩ := jumpLocal_of_segGap cH hcH
  refine ⟨Clog, h0, ?_⟩
  intro l _ H Δ E T d ν' hs hΔ hm hβ hH hD hr hC hp hc hc' hseg
  refine h l H Δ E T d ν' hs.1 hΔ hm hβ hH hD hs.2.2.2.1 hs.2.2.2.2 hr hC hp hc hc' fun t ht => ?_
  have := (hseg t ht).2
  norm_num at this ⊢
  exact this

end Anderson2D.Trans
