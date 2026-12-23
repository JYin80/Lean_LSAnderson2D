module

public import Anderson2D.Return.AfterJump

/-!
# The transfer with uniform constants

The transfer theorem of §10.2 with its constants fixed before the exponents of the tests, as §30.3
uses it.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Return

noncomputable section

namespace Anderson2D.Resp

/-- Successor of `transfer_root'` (§10.2.1, §30.3 "independently of a, b'"): `C, s, A'_k, m₀` are
fixed before `b, τ, α`, and the absorption of polynomials is the explicit `C₀ log(e𝔪) ≤ αT`. -/
def TransferRootStmt : Prop :=
  ∀ κm κp clo chi : ℝ, 0 < κm ∧ κm ≤ κp → 0 < clo ∧ clo ≤ chi →
    ∃ Cj : ℕ → ℝ, (∀ j, 0 < Cj j) ∧
    ∀ (k : ℕ) (S : ℕ → ℝ), 120 ≤ k → Monotone S → (∀ j, 1 ≤ S j) →
    ∀ ρ₀ q Hn Cpol cvol ε₁ : ℝ, 0 < ρ₀ → 0 ≤ q → q < 1 → 0 < Hn → 0 < Cpol → 0 < cvol →
      cvol ≤ 1 → 0 < ε₁ →
    ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ An : ℝ, 0 < An → ∃ Ak C s m₀ : ℝ, 0 < Ak ∧ 0 < C ∧ 0 < s ∧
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
      (∃! ν' : Site l → ℂ, IsPositiveRoot (H + Δall) E d.β ν') ∧
      ∀ ν' : Site l → ℂ, IsPositiveRoot (H + Δall) E d.β ν' →
        TransferConcl cg d (restored H Δall E d ν') k C (κ / d.m) ρ₀ τ T
          (fun j => Cj j * (1 + S j) ^ (2 * j + 6)) Ak ε₁

section Correction

open Anderson2D.Spatial Anderson2D.Host

set_option maxHeartbeats 1000000 in
-- the proof assembles the constants and every passage of §10.2.3 in one declaration
/-- §10.2.3, the root correction (10.18)–(10.21) and (10.9), with the constants fixed before the
exponents `b, τ, α` of the tests and the absorption of polynomials `C₀ log(e𝔪) ≤ αT`: the
restored matrix has a unique positive root `ν^#`, `d_* = √h(ν^# − ν)` is a fixed point of `𝓕`,
and the three lines of (10.9) hold with `ρ = κ/𝔪`. -/
private theorem transfer_correct_unif (κm κp clo chi : ℝ) (hκ : 0 < κm ∧ κm ≤ κp)
    (hc : 0 < clo ∧ clo ≤ chi) :
    ∀ (k : ℕ) (S : ℕ → ℝ), 120 ≤ k → Monotone S → (∀ j, 1 ≤ S j) →
    ∀ ρ₀ q Hn Cpol cvol : ℝ, 0 < ρ₀ → 0 ≤ q → q < 1 → 0 < Hn → 0 < Cpol → 0 < cvol →
      cvol ≤ 1 →
    ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ An : ℝ, 0 < An → ∃ C s m₀ : ℝ, 0 < C ∧ 0 < s ∧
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
      (∃! ν' : Site l → ℂ, IsPositiveRoot (H + Δall) E d.β ν') ∧
      ∀ ν' : Site l → ℂ, IsPositiveRoot (H + Δall) E d.β ν' →
        let ds := restored H Δall E d ν'
        let dst : Site l → ℂ := fun x => (Real.sqrt d.h : ℂ) * (ν' x - d.ν x)
        corrMap d (gB d Δall) dst = dst ∧
        (∀ t ∈ Set.Icc (0 : ℝ) 1, OpNormLe
          (analyticQ (gField d (gB d Δall) (fun x => (t : ℂ) * dst x)) d.β) ((1 + q) / 2)) ∧
        (∀ x, (gB d Δall x x).im / 2 ≤ ds.y x ∧ ds.y x ≤ 2 * (gB d Δall x x).im) ∧
        LocLe cg dst (C * (κ / d.m)) ∧
        GridNormLe cg (((k : ℝ) + 10) / 2) (analyticQ ds.G ds.β - analyticQ d.G d.β)
          (C * (κ / d.m)) ∧
        GridNormLe cg (((k : ℝ) + 10) / 2) (kMat ds - kMat d) (C * (κ / d.m)) ∧
        OpNormLe (analyticQ ds.G ds.β - analyticQ d.G d.β) (C * (κ / d.m)) ∧
        (∀ I, ∑ a ∈ Probe.cellSet cg I, (Real.sqrt (ds.mass a) - Real.sqrt (d.mass a)) ^ 2 ≤
          (C * (κ / d.m)) ^ 2) ∧
        (∀ x, ‖ds.ν x‖ + 1 / ds.y x ≤ Real.exp (7 * τ * T)) ∧
        ∀ (x₀ y₀ : ZMod l) (R : ℕ), ρ₀ * ellOf d ≤ R →
          Real.sqrt (∑ a ∈ sqrW x₀ y₀ R, ‖ds.ν a - d.ν a‖ ^ 2) ≤ C * (κ / d.m) * R := by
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
  set Csq : ℝ := 2 / κm + (2 * κp / κm + 2) / ρ₀ with hCsq
  have hCsq0 : 0 ≤ Csq := by positivity
  set Cb1 : ℝ := A₁ + 6 * L * Zc * B' * Kst with hCb1
  have hCb10 : 0 < Cb1 := by positivity
  set C : ℝ := (16 * Cb1 + Kst) * (1 + Csq) with hC
  have hC0 : 0 < C := by positivity
  set s : ℝ := min s₁ (min 1 (min (1 / (2 * L * Zc * Kst))
    (min (1 / (64 * Dc ^ 2 * Kst)) ((1 - q) / (64 * Cb1))))) with hs
  have hs0 : 0 < s := by
    have : 0 < 1 - q := by linarith
    refine lt_min hs₁ (lt_min one_pos (lt_min (by positivity) (lt_min (by positivity)
      (by positivity))))
  refine ⟨C, s, max m₁ 1, hC0, hs0, ?_⟩
  intro b τ α hb hb1 hτ hτb hα hατ l _ H Δall E d cg Δc Sc T κ hm₀ hT₀ hTvol hvol hTH hox
    hoy hκ01 hκs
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
  have hClogτ : 4 / τ ≤ Clog := le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
    (le_trans (le_max_right _ _) (le_max_right _ _)))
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
  obtain ⟨hH, hroot, hG, hm, hβT, hcomp, hmass, hpre, hΔr, -, -, hpatch, -, -⟩ := id hTH
  obtain ⟨hQ, hcap, hJ, -⟩ := hpre
  have hm1 : 1 ≤ d.m := le_trans (le_max_right _ _) hm₀
  have hT : Clog * Real.log (Real.exp 1 * d.m) ≤ T := patch_absorb hα hm1 hle hT₀
  have hlog : 1 ≤ Real.log (Real.exp 1 * d.m) := by
    rw [Real.log_mul (Real.exp_pos 1).ne' hm.ne', Real.log_exp]
    have := Real.log_nonneg hm1
    linarith
  have hTC : Clog ≤ T := le_trans (le_mul_of_one_le_right (by linarith) hlog) hT
  have hT0 : 0 ≤ T := by linarith
  have hβ : 0 < d.β := by rw [hβT]; positivity
  have hy : ∀ a, 0 < d.y a := hroot.2.2
  have hcap' : ∀ x, ‖d.ν x‖ + 1 / d.y x ≤ Real.exp (α * T) := fun x => by
    have := hcap x x x
    have := norm_nonneg (d.G x x)
    linarith
  rcases hκ01 with hκ1 | ⟨rfl, rfl⟩
  swap
  · exact rootCorrect_kappa0 cg k C ρ₀ hH hroot hG hβ hq hq1 hQ hcap' (by linarith) hT0
  -- the restored case `κ ≥ 1`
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
  have hHΔ : RealSym (H + Δall) := transferSquares_rs_add hH hΔr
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
  have hvi' : ∀ x, ‖gB d Δall x x‖ ≤ 2 * Real.exp (5 * τ * T) :=
    fun x => (hPx x).2.2.2.2.2.2.2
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
  obtain ⟨ds, hfix, hloc, hPds, hseg, hdiag, hQblk, hKblk⟩ := rootCorrect_core d cg hm hβ hy
    (gB d Δall) hGb hGs (k + 10) he8 q BK A₁ L Dc ρ εd Kst hq hq1 hBK0.le hA₁0.le hL0.le hρ0.le hρ1
    hεd0 hεd1 hεq hKst0.le hball hs1 hs2 hs3 hQ hQref hKref hCb hloc0' hQb' hKb' hcol hyb
  -- the conclusion
  have hτT : 4 ≤ τ * T := by
    have h1 : 4 / τ ≤ T := hClogτ.trans hTC
    rw [div_le_iff₀ hτ] at h1
    linarith
  have hC16 : 16 * Cb1 + Kst ≤ C := le_mul_of_one_le_right (by positivity)
    (le_add_of_nonneg_right hCsq0)
  have hCK : Kst ≤ C := le_trans (le_add_of_nonneg_left (by positivity)) hC16
  have hCb : 16 * Cb1 ≤ C := le_trans (le_add_of_nonneg_right hKst0.le) hC16
  have hCs : Csq * Kst ≤ C := by
    calc Csq * Kst ≤ Csq * (16 * Cb1 + Kst) :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) hCsq0
      _ ≤ 1 * (16 * Cb1 + Kst) + Csq * (16 * Cb1 + Kst) := le_add_of_nonneg_left (by positivity)
      _ = C := by rw [hC]; ring
  refine rootCorrect_main cg k C ρ₀ hHΔ hm hβ hy hq hq1 hGbP hGb hox hoy hκm hκp hcomp hρ₀
    (Kst * ρ) (A₁ * ρ + 6 * L * (2 ^ (k + 10) * 32) * (BK + A₁) * (Kst * ρ)) (by positivity)
    (by positivity) ?_ ?_ ?_ ?_ (mul_nonneg hτ.le hT0) hvi hvi' ds hfix hloc hPds hseg hdiag
    hQblk hKblk
  · exact mul_le_mul_of_nonneg_right hCK hρ0.le
  · rw [hβ₁e, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hCb hρ0.le
  · calc (2 / κm + (2 * κp / κm + 2) / ρ₀) * (Kst * ρ) = Csq * Kst * ρ := by rw [hCsq]; ring
      _ ≤ C * ρ := mul_le_mul_of_nonneg_right hCs hρ0.le
  · have h1 := Real.add_one_le_exp (2 * τ * T)
    have h2 : 2 * τ * T = 2 * (τ * T) := by ring
    rw [h2] at h1 ⊢
    linarith

/-- (10.10) at the restored root (§10.2.3), with the constants fixed before the exponents
`b, τ, α`: `|fᵀ𝓛^#f − (𝒯f)ᵀ𝓛(𝒯f)| ≤ C_*ρ 𝒟_{c^#}(f)`. -/
private theorem transfer_form_unif (κm κp clo chi : ℝ) (hκ : 0 < κm ∧ κm ≤ κp)
    (hc : 0 < clo ∧ clo ≤ chi) :
    ∀ (k : ℕ) (S : ℕ → ℝ), 120 ≤ k → Monotone S → (∀ j, 1 ≤ S j) →
    ∀ q Hn Cpol cvol : ℝ, 0 ≤ q → q < 1 → 0 < Hn → 0 < Cpol → 0 < cvol → cvol ≤ 1 →
    ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ An : ℝ, 0 < An → ∃ C s m₀ : ℝ, 0 < C ∧ 0 < s ∧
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
      ∀ ν' : Site l → ℂ, IsPositiveRoot (H + Δall) E d.β ν' →
        let ds := restored H Δall E d ν'
        ∀ f : Site l → ℝ, |f ⬝ᵥ (ds.Lap *ᵥ f) -
            cg.jumpMap d.mass ds.mass f ⬝ᵥ (d.Lap *ᵥ cg.jumpMap d.mass ds.mass f)| ≤
          C * (κ / d.m) * cg.form ds.mass f := by
  intro k S hk hSm hS1 q Hn Cpol cvol hq hq1 hHn hCpol hcvol hcvol1
  obtain ⟨C₀, hC₀1, hRA⟩ := transfer_correct_unif κm κp clo chi hκ hc k S hk hSm hS1 1 q Hn Cpol
    cvol one_pos hq hq1 hHn hCpol hcvol hcvol1
  refine ⟨C₀, hC₀1, fun An hAn => ?_⟩
  obtain ⟨C₁, s₁, m₁, hC₁, hs₁, hR⟩ := hRA An hAn
  have hκm := hκ.1
  have hκp : 0 ≤ κp := by linarith [hκ.2]
  have hchi : 0 < chi := lt_of_lt_of_le hc.1 hc.2
  have hc₀ : 0 < κm / (2 * (κm + κp + 1)) := by positivity
  have hBK0 : 0 ≤ (2 / (κm / (2 * (κm + κp + 1)))) ^ (8 * k) * Real.sqrt (chi * Hn) := by
    positivity
  have hA0 : 0 ≤ Real.sqrt chi + 1 := by positivity
  have hu0 : 0 ≤ Real.sqrt chi + 1 +
      (2 / (κm / (2 * (κm + κp + 1)))) ^ (8 * k) * Real.sqrt (chi * Hn) := add_nonneg hA0 hBK0
  refine ⟨C₁ * (16 + 64 * (Real.sqrt chi + 1 +
      (2 / (κm / (2 * (κm + κp + 1)))) ^ (8 * k) * Real.sqrt (chi * Hn)) +
      32 * (Real.sqrt chi + 1 +
      (2 / (κm / (2 * (κm + κp + 1)))) ^ (8 * k) * Real.sqrt (chi * Hn)) ^ 2),
    min s₁ (min (1 / C₁) ((1 - q) / (2 * C₁))), m₁,
    mul_pos hC₁ (by nlinarith [sq_nonneg (Real.sqrt chi + 1 +
      (2 / (κm / (2 * (κm + κp + 1)))) ^ (8 * k) * Real.sqrt (chi * Hn))]),
    lt_min hs₁ (lt_min (by positivity) (div_pos (by linarith) (by positivity))), ?_⟩
  intro b τ α hb hb1 hτ hτb hα hατ l _ H Δall E d cg Δc Sc T κ hm₀ hT hTvol hvol hTH hox
    hoy hκ01 hκs ν' hν' ds f
  have hρ1 : κ / d.m ≤ s₁ := hκs.trans (min_le_left _ _)
  have hρ2 : κ / d.m ≤ 1 / C₁ := hκs.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hρ3 : κ / d.m ≤ (1 - q) / (2 * C₁) :=
    hκs.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨-, hrest⟩ := hR b τ α hb hb1 hτ hτb hα hατ l H Δall E d cg Δc Sc T κ hm₀ hT hTvol
    hvol hTH hox hoy hκ01 hρ1
  obtain ⟨-, -, -, -, -, hKgrid, hQop, hmassc, -, -⟩ := hrest ν' hν'
  obtain ⟨hH, hroot, hG, hm, hβT, hcomp, hmass, hpre, hΔr, -, -, -, -, -⟩ := id hTH
  obtain ⟨hQ, -, hJ, -⟩ := hpre
  have hβ : 0 < d.β := by rw [hβT]; positivity
  have hy : ∀ a, 0 < d.y a := hroot.2.2
  have hy' : ∀ a, 0 < ds.y a := hν'.2.2
  have hGs : d.Gᵀ = d.G := by rw [hG]; exact transferSquares_G_symm hH
  have hHΔ : RealSym (H + Δall) := transferSquares_rs_add hH hΔr
  have hGs' : ds.Gᵀ = ds.G := transferSquares_G_symm hHΔ
  have hκ0 : 0 ≤ κ := by
    rcases hκ01 with h | ⟨h, -⟩
    · linarith
    · exact h.ge
  have hρ0 : 0 ≤ κ / d.m := div_nonneg hκ0 hm.le
  have he0 : 0 ≤ C₁ * (κ / d.m) := mul_nonneg hC₁.le hρ0
  have he1 : C₁ * (κ / d.m) ≤ 1 := by
    have := mul_le_mul_of_nonneg_left hρ2 hC₁.le
    rwa [mul_one_div_cancel hC₁.ne'] at this
  have he2 : C₁ * (κ / d.m) ≤ (1 - q) / 2 := by
    have := mul_le_mul_of_nonneg_left hρ3 hC₁.le
    have h2 : C₁ * ((1 - q) / (2 * C₁)) = (1 - q) / 2 := by field_simp
    rwa [h2] at this
  -- the Markov rows of `d` and of the restored state
  obtain ⟨-, -, -, -, -, hmk, -⟩ := resp_markov hH.1 hH.2 d hm hβ hroot hG ⟨hq, hq1⟩ hQ
  have hQ' : OpNormLe (analyticQ ds.G ds.β) ((1 + q) / 2) := by
    have h := rootFixed_op_add he0 hq hQop hQ
    rw [sub_add_cancel] at h
    exact rootFixed_op_mono (add_nonneg he0 hq) (by linarith) h
  obtain ⟨-, -, -, -, -, hmk', -⟩ := resp_markov hHΔ.1 hHΔ.2 ds hm hβ hν' rfl
    (q := (1 + q) / 2) ⟨by linarith, by linarith⟩ hQ'
  -- the block bounds at the decay `p_{IJ} = (1 + dist_grid(I, J))^{−65}`
  have hΔ : ∀ I J, OpNormLe (projOn (Probe.cellSet cg I) * (kMat ds - kMat d) *
      projOn (Probe.cellSet cg J)) (C₁ * (κ / d.m) * rootFixed_P cg 65 I J) := fun I J => by
    refine rootFixed_op_mono (by positivity) ?_ (hKgrid I J)
    have h0 : (0 : ℝ) ≤ cellDist cg I J := Nat.cast_nonneg _
    have h1 : (1 + (cellDist cg I J : ℝ)) ^ (65 : ℕ) ≤
        (1 + (cellDist cg I J : ℝ)) ^ (((k : ℝ) + 10) / 2) := by
      rw [← Real.rpow_natCast]
      refine Real.rpow_le_rpow_of_exponent_le (by linarith) ?_
      have : (120 : ℝ) ≤ k := by exact_mod_cast hk
      push_cast
      linarith
    unfold rootFixed_P
    rw [mul_one_div]
    exact div_le_div_of_nonneg_left he0 (by positivity) h1
  have hJ8 : d.J 0 + d.J (8 * k) ≤ Hn := by
    rw [show 8 * k = 2 * (4 * k) by ring]
    exact hJ
  have hK : ∀ I J, OpNormLe (projOn (Probe.cellSet cg I) * kMat d *
      projOn (Probe.cellSet cg J)) ((2 / (κm / (2 * (κm + κp + 1)))) ^ (8 * k) *
        Real.sqrt (chi * Hn) * rootFixed_P cg 65 I J) := fun I J => by
    have h := rootCorrect_ref_block d cg hm hβ hy hGs hox hoy hκm hκp hcomp (8 * k) Hn chi hJ8
      (fun I => (hmass I).2) (kMat d) (fun x z => by
        simp only [kMat, of_apply, Complex.norm_real]
        rw [Real.norm_of_nonneg (by positivity)]) I J
    exact rootFixed_op_mono (mul_nonneg hBK0 (rootFixed_P_pos cg _ I J).le)
      (mul_le_mul_of_nonneg_left (rootFixed_P_anti cg (by omega) I J) hBK0) h
  -- the cell masses
  have hcm : ∀ I, ∑ x ∈ Probe.cellSet cg I, d.mass x ≤ chi := fun I => by
    have := (hmass I).2
    unfold CellGrid.cellMass at this
    rwa [← Finset.sum_filter] at this
  have hsq : ∀ I, ∑ x ∈ Probe.cellSet cg I, d.mass x ≤ (Real.sqrt chi + 1) ^ 2 := fun I =>
    (hcm I).trans (by nlinarith [Real.sq_sqrt hchi.le, Real.sqrt_nonneg chi])
  have hdm : ∀ I, ∑ x ∈ Probe.cellSet cg I, d.mass x = ∑ x ∈ Probe.cellSet cg I,
      Real.sqrt (d.mass x) ^ 2 := fun I =>
    Finset.sum_congr rfl fun x _ => (Real.sq_sqrt (by
      have := hy x
      unfold RespData.mass
      have : 0 < d.h := div_pos hβ hm
      positivity)).symm
  have hsq' : ∀ I, ∑ x ∈ Probe.cellSet cg I, ds.mass x ≤ (Real.sqrt chi + 1) ^ 2 := fun I => by
    have hmink := transferForm_mink (Probe.cellSet cg I) (fun x => Real.sqrt (d.mass x))
      (fun x => Real.sqrt (ds.mass x) - Real.sqrt (d.mass x)) (A := Real.sqrt chi)
      (B := C₁ * (κ / d.m)) (Real.sqrt_nonneg _) he0
      (by rw [← hdm I]; exact (hcm I).trans (Real.sq_sqrt hchi.le).symm.le) (hmassc I)
    have hmass' : ∀ x, 0 < ds.mass x := fun x => by
      have := hy' x
      unfold RespData.mass
      have : 0 < ds.h := div_pos hβ hm
      positivity
    have e1 : ∑ x ∈ Probe.cellSet cg I, ds.mass x = ∑ x ∈ Probe.cellSet cg I,
        (Real.sqrt (d.mass x) + (Real.sqrt (ds.mass x) - Real.sqrt (d.mass x))) ^ 2 :=
      Finset.sum_congr rfl fun x _ => by
        rw [add_sub_cancel, Real.sq_sqrt (hmass' x).le]
    rw [e1]
    refine hmink.trans ?_
    have := Real.sqrt_nonneg chi
    nlinarith
  have hcore := transferForm_core d ds cg hm hβ rfl rfl hy hy' hGs hGs' hmk hmk'
    (transferForm_surj cg.cx hcomp.1) (transferForm_surj cg.cy hcomp.2) hox hoy
    (C₁ * (κ / d.m)) (Real.sqrt chi + 1)
    ((2 / (κm / (2 * (κm + κp + 1)))) ^ (8 * k) * Real.sqrt (chi * Hn)) he0 hA0 hBK0 hΔ hK
    hsq hsq' hmassc f
  refine hcore.trans (le_of_eq ?_)
  ring

end Correction

section Jump

open Anderson2D.Spatial Anderson2D.Host

set_option maxHeartbeats 1000000 in
-- the proof assembles the constants and the passages of §10.2.4 in one declaration
/-- (10.11) and (10.12) at the restored root (§10.2.4 [sc-B20-4]), with the constants fixed
before the exponents `b, τ, α`; `A′_k`, `s` and the threshold `m₀` after `A_n`; the high-order
tolerance `ε₁` at `δ_T = e^{−2T}`. -/
private theorem transfer_jump_unif (κm κp clo chi : ℝ) (hκ : 0 < κm ∧ κm ≤ κp)
    (hc : 0 < clo ∧ clo ≤ chi) :
    ∃ Cj : ℕ → ℝ, (∀ j, 0 < Cj j) ∧
    ∀ (k : ℕ) (S : ℕ → ℝ), 120 ≤ k → Monotone S → (∀ j, 1 ≤ S j) →
    ∀ q Hn Cpol cvol ε₁ : ℝ, 0 ≤ q → q < 1 → 0 < Hn → 0 < Cpol → 0 < cvol → cvol ≤ 1 →
      0 < ε₁ →
    ∃ C₁ : ℝ, 1 ≤ C₁ ∧ ∀ An : ℝ, 0 < An → ∃ Ak s m₀ : ℝ, 0 < Ak ∧ 0 < s ∧
    ∀ b τ α : ℝ, 0 < b → b ≤ 1 / 200 → 0 < τ →
      τ ≤ min (b / 200) (1 / (1000 * ((k : ℝ) + 15))) → 0 < α → α ≤ τ / 100 →
    ∀ (l : ℕ) [NeZero l] (H Δall : Matrix (Site l) (Site l) ℂ) (E : ℝ) (d : RespData l)
      (cg : Spatial.CellGrid l) (Δc : Fin cg.k₁ × Fin cg.k₂ → Matrix (Site l) (Site l) ℂ)
      (Sc : Fin cg.k₁ × Fin cg.k₂ → Finset (Site l)) (T κ : ℝ),
      m₀ ≤ d.m → C₁ * Real.log (Real.exp 1 * d.m) ≤ α * T →
      T ≤ pVol l / 100 → pVol l ≤ cvol * d.m →
      TransferHyp H E d cg Δall Δc Sc κm κp clo chi k S q Hn An b τ α T (d.m ^ Cpol) κ →
      (∀ t : ZMod l, (cg.cx (t + 1)).val = (cg.cx t).val ∨
        (cg.cx (t + 1)).val = ((cg.cx t).val + 1) % cg.k₁) →
      (∀ t : ZMod l, (cg.cy (t + 1)).val = (cg.cy t).val ∨
        (cg.cy (t + 1)).val = ((cg.cy t).val + 1) % cg.k₂) →
      (1 ≤ κ ∨ (κ = 0 ∧ Δall = 0)) → κ / d.m ≤ s →
      ∀ ν' : Site l → ℂ, IsPositiveRoot (H + Δall) E d.β ν' →
        let ds := restored H Δall E d ν'
        (∀ j ≤ k, ds.J (2 * j) ≤ 4 * (Cj j * (1 + S j) ^ (2 * j + 6) + 1) ^ 4) ∧
        (∀ U : Finset (Site l), U.Nonempty →
          WeightedOpLe ds U (fun a => (1 + Probe.rhoSet ds U a) ^ k) ds.C Ak ∧
          WeightedOpLe ds U (fun a => (1 + Probe.rhoSet ds U a) ^ k) ds.Cᴴ Ak) ∧
        Real.exp (-(2 * T)) ^ (16 * k) * ds.J (8 * k) ≤ ε₁ ∧
        ∀ U : Finset (Site l), U.Nonempty →
          ∀ S ∈ ({ds.C, ds.Cᴴ} : Set (Matrix (Site l) (Site l) ℂ)),
          WeightedOpLe ds U (fun a => (Real.exp (-(2 * T)) * Probe.rhoSet ds U a) ^ (4 * k)) S
            ε₁ ∧
          WeightedOpLe ds U (fun a => (1 + Real.exp (-(2 * T)) * Probe.rhoSet ds U a) ^ (4 * k))
            S (2 * Ak + 1) := by
  obtain ⟨Cj₀, Cgeo, hCjg, hTP⟩ :=
    transfer_patch'' κm κp clo chi hκ hc
  have hRC := transfer_correct_unif κm κp clo chi hκ hc
  have hκm : 0 < κm := hκ.1
  have hκp : 0 ≤ κp := by linarith [hκ.2]
  refine ⟨fun j => 3 * Cj₀ j, fun j => by have := (hCjg j).1; positivity, ?_⟩
  intro k S hk hSm hS1 q Hn Cpol cvol ε₁ hq hq1 hHn hCpol hcvol hcvol1 hε₁
  obtain ⟨Croot, hCroot, hRA⟩ := hRC k S hk hSm hS1 1 q Hn Cpol cvol one_pos hq hq1 hHn hCpol
    hcvol hcvol1
  obtain ⟨Cpatch, hCpatch, hPA⟩ := hTP k S hk hSm hS1 q Hn Cpol cvol hq hq1 hHn hCpol hcvol hcvol1
  set K₀ : ℝ := 1 + (1 + κp) / κm with hK₀
  have hK₀1 : 1 ≤ K₀ := by
    have : 0 ≤ (1 + κp) / κm := by positivity
    linarith
  set D : ℕ → ℝ := fun j => Cj₀ j * (1 + S j) ^ (2 * j + 6) with hD
  have hD0 : ∀ j, 0 ≤ D j := fun j => by
    have := (hCjg j).1
    have := hS1 j
    simp only [hD]
    positivity
  set J0 : ℝ := 4 * (3 * D 0 + 1) ^ 4 with hJ0
  have hJ00 : 0 ≤ J0 := by positivity
  set N' : ℕ := 4 * k + 20 with hN'
  set a₀ : ℝ := 1 / (8 * 2 ^ k * K₀ ^ (k + 10)) with ha₀
  have ha₀0 : 0 < a₀ := by positivity
  have hlogN : 0 ≤ Real.log (8 * (N' : ℝ)) :=
    Real.log_nonneg (by
      have : (1 : ℝ) ≤ N' := by
        rw [hN']
        push_cast
        linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
      linarith)
  set Y : ℝ := (((k + 25 : ℕ) : ℝ) + |Real.log a₀|) + 32 * k +
    (5 * Real.log (8 * (N' : ℝ)) + 10 * Cpol) + 2 ^ (4 * k + 1) with hY
  have hCl4 : 0 ≤ ((k + 25 : ℕ) : ℝ) + |Real.log a₀| := by positivity
  have hCl5 : (0 : ℝ) ≤ 32 * k := by positivity
  have hCl6 : 0 ≤ 5 * Real.log (8 * (N' : ℝ)) + 10 * Cpol := by positivity
  have hCl7 : (0 : ℝ) ≤ 2 ^ (4 * k + 1) := by positivity
  have hY0 : 0 ≤ Y := by linarith
  set Cabs : ℝ := Croot + Cpatch + 2 + Cpol + Y with hCabs
  refine ⟨Cabs, by linarith, ?_⟩
  intro An hAn
  set L₀ : ℝ := Cgeo (k + 10) * (1 + An + Cj₀ (k + 10) * (1 + S (k + 10)) ^ (2 * (k + 10) + 6))
    with hL₀
  have hL₀0 : 0 ≤ L₀ := by
    have := (hCjg (k + 10)).1
    have := (hCjg (k + 10)).2
    have := hS1 (k + 10)
    positivity
  set L : ℝ := L₀ + 1 with hL
  have hL0 : 0 < L := by positivity
  set Λ : ℝ := (1 + κp) ^ k with hΛ
  have hΛ1 : 1 ≤ Λ := one_le_pow₀ (by linarith)
  set Ak : ℝ := 16 * (Λ * (2 * L)) with hAk
  have hAk0 : 0 < Ak := by positivity
  set Ebig : ℝ := J0 + 16 + Ak + 2 ^ (4 * k + 1) with hEbig
  have hEbig0 : 0 ≤ Ebig := by positivity
  obtain ⟨C₀, s₀, m₀', hC₀, hs₀, hR⟩ := hRA An hAn
  obtain ⟨C₁, s₁, m₁, hC₁, hs₁, hP⟩ := hPA An hAn
  set s : ℝ := min s₀ (min s₁ (min (1 / (2 * L * C₀ * (2 ^ (k + 10) * 32)))
    (1 / (32 * Λ * L * C₀)))) with hs
  have hs0 : 0 < s := lt_min hs₀ (lt_min hs₁ (lt_min (by positivity) (by positivity)))
  refine ⟨Ak, s, max (max m₀' m₁) (max 1 (Real.exp (Ebig / ε₁))), hAk0, hs0, ?_⟩
  have hsC₀ : s ≤ s₀ := min_le_left _ _
  have hsC₁ : s ≤ s₁ := (min_le_right _ _).trans (min_le_left _ _)
  have hsA : s ≤ 1 / (2 * L * C₀ * (2 ^ (k + 10) * 32)) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hsB : s ≤ 1 / (32 * Λ * L * C₀) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  clear_value L₀ L Λ Ak K₀ D J0 N' a₀ Ebig s
  intro b τ α hb hb1 hτ hτb hα hατ l _ H Δall E d cg Δc Sc T κ hm₀ hT₀' hTvol hvol hTH hox
    hoy hκ01 hκs ν' hν'
  have hτ1 : τ ≤ 1 / 1000 := by
    have h1 := (le_min_iff.1 hτb).2
    have h2 : 1 / (1000 * ((k : ℝ) + 15)) ≤ 1 / 1000 :=
      one_div_le_one_div_of_le (by norm_num) (by
        have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        nlinarith)
    linarith
  set Clog : ℝ := 1 + Cpol / α + 71 / (100 * τ) + Y with hClog
  have hCl2 : 0 ≤ Cpol / α := by positivity
  have hCl3 : 0 ≤ 71 / (100 * τ) := by positivity
  have hClog1 : 1 ≤ Clog := by linarith
  have hClP : Cpol / α ≤ Clog := by linarith
  have hCl71 : 71 / (100 * τ) ≤ Clog := by linarith
  have hClt : ((k + 25 : ℕ) : ℝ) + |Real.log a₀| ≤ Clog := by linarith
  have hClk : 32 * (k : ℝ) ≤ Clog := by linarith
  have hClN : 5 * Real.log (8 * (N' : ℝ)) + 10 * Cpol ≤ Clog := by linarith
  have hCl2 : (2 : ℝ) ^ (4 * k + 1) ≤ Clog := by linarith
  have hle : Clog ≤ Cabs / α := by
    have hτb1 := (le_min_iff.1 hτb).1
    have hα1 : α ≤ 1 := by linarith
    have h2 : 71 / (100 * τ) * α ≤ 1 := by
      rw [div_mul_eq_mul_div, div_le_one (by positivity)]
      linarith
    have h3 : Y * α ≤ Y := mul_le_of_le_one_right hY0 hα1
    rw [le_div_iff₀ hα, hClog, add_mul, add_mul, add_mul, one_mul, div_mul_cancel₀ _ hα.ne']
    linarith
  obtain ⟨hH, hroot, hG, hm, hβT, hcomp, hmass, hpre, hΔr, hHr, hΔh, hpatch, -, -⟩ := id hTH
  obtain ⟨hQ, hcap, hJ, -⟩ := hpre
  have hm1 : 1 ≤ d.m := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hm₀
  have hT : Clog * Real.log (Real.exp 1 * d.m) ≤ T := patch_absorb hα hm1 hle hT₀'
  have hlog : 1 ≤ Real.log (Real.exp 1 * d.m) := by
    rw [Real.log_mul (Real.exp_pos 1).ne' hm.ne', Real.log_exp]
    have := Real.log_nonneg hm1
    linarith
  have hlogm : Real.log (Real.exp 1 * d.m) = 1 + Real.log d.m := by
    rw [Real.log_mul (Real.exp_pos 1).ne' hm.ne', Real.log_exp]
  have hlogm0 : 0 ≤ Real.log d.m := Real.log_nonneg hm1
  have hCT : ∀ C', C' ≤ Clog → C' * Real.log (Real.exp 1 * d.m) ≤ T := fun C' h =>
    le_trans (mul_le_mul_of_nonneg_right h (by linarith)) hT
  have hTC : Clog ≤ T := le_trans (le_mul_of_one_le_right (by linarith) hlog) hT
  have hT0 : 0 ≤ T := by linarith
  have hβ : 0 < d.β := by rw [hβT]; positivity
  have hy : ∀ a, 0 < d.y a := hroot.2.2
  have hh : 0 < d.h := div_pos hβ hm
  have hcap' : ∀ x, ‖d.ν x‖ + 1 / d.y x ≤ Real.exp (α * T) := fun x => by
    have := hcap x x x
    have := norm_nonneg (d.G x x)
    linarith
  have hκ0 : 0 ≤ κ := by
    rcases hκ01 with h | h
    · linarith
    · rw [h.1]
  set ρ : ℝ := κ / d.m with hρ
  have hρ0 : 0 ≤ ρ := by positivity
  have hρs : ρ ≤ s := hκs
  -- the root correction and the patches
  have hlog0 : 0 ≤ Real.log (Real.exp 1 * d.m) := by linarith
  have hRx := (hR b τ α hb hb1 hτ hτb hα hατ l H Δall E d cg Δc Sc T κ
    (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hm₀)
    ((mul_le_mul_of_nonneg_right (by linarith) hlog0).trans hT₀') hTvol hvol hTH hox hoy hκ01
    (hρs.trans hsC₀)).2 ν' hν'
  dsimp only at hRx
  obtain ⟨hfix, -, hyc, hloc, -, -, -, -, hcrude, -⟩ := hRx
  have hPx := hP b τ α hb hb1 hτ hτb hα hατ l H Δall E d cg Δc Sc T κ
    (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hm₀)
    ((mul_le_mul_of_nonneg_right (by linarith) hlog0).trans hT₀') hTvol hvol hTH hox hoy hκ01
    (hρs.trans hsC₁)
  -- the resolvents
  have hHΔ : RealSym (H + Δall) := transferSquares_rs_add hH hΔr
  have hpdet : IsUnit (fieldPencil H E d.β d.ν).det := hroot.1
  have hGbP : gB d Δall = (fieldPencil (H + Δall) E d.β d.ν)⁻¹ :=
    rootCorrect_gB_eq hpdet hG Δall
  have hpdet' : IsUnit (fieldPencil (H + Δall) E d.β d.ν).det :=
    isUnit_iff_ne_zero.2 (root_det_ne_zero hHΔ.1 hβ hy)
  have hGb : IsUnit (gB d Δall).det := by rw [hGbP]; exact isUnit_nonsing_inv_det _ hpdet'
  have hGs : (gB d Δall)ᵀ = gB d Δall := by rw [hGbP]; exact transferSquares_G_symm hHΔ
  have hGps : ∀ x, (gB d (Δc (cg.cell x)))ᵀ = gB d (Δc (cg.cell x)) := fun x => by
    rw [rootCorrect_gB_eq hpdet hG]
    exact transferSquares_G_symm (transferSquares_rs_add hH (hpatch _).1.2.1)
  have hrest : ∀ x u, cg.cell u = cg.cell x → ∀ v,
      ‖gB d Δall u v - gB d (Δc (cg.cell x)) u v‖ ≤ Real.exp (-Real.exp (2 * T)) :=
    fun x u hu v => transferCells_restored hτ hτ1 hα hατ hCpol hcvol1 hClP hCl71 hm1 hT hvol hTH
      (cg.cell x) u (Finset.mem_filter.2 ⟨Finset.mem_univ _, hu⟩) v
  -- the scales `X = e^T`, `Ω = e^X`, `ε = e^{−X²}`
  obtain ⟨-, hTX, hX1, hXΩ, hmX, hlΩ, hcard, -, hβ1, hyL, hRy, hh1, hcl, hℓ1, hylL, hyl1, hεX,
    -⟩ := rootCorrect_scales d hm1 hClog1 hT hvol hcvol1 hβT hy hcap' (by linarith) hτ.le
      (by linarith)
  set X : ℝ := Real.exp T with hX
  set Ω : ℝ := Real.exp X with hΩ
  set ε : ℝ := Real.exp (-Real.exp (2 * T)) with hε
  set yl : ℝ := Real.exp (-(2 * τ * T)) / 2 with hyl
  have hΩ1 : 1 ≤ Ω := hX1.trans hXΩ
  have hΩ0 : 0 < Ω := by linarith
  have hε0 : 0 ≤ ε := (Real.exp_pos _).le
  have hcard0 : (0 : ℝ) ≤ Fintype.card (Site l) := Nat.cast_nonneg _
  have hRy0 : ∀ a, 0 ≤ d.β * d.y a := fun a => (mul_pos hβ (hy a)).le
  have hcm0 : 0 < 1 / Ω ^ 5 := by positivity
  have hcm1 : 1 / Ω ^ 5 ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact one_le_pow₀ hΩ1
  have hc : ∀ a, 0 < d.mass a := fun a => lt_of_lt_of_le hcm0 (hcl a)
  have hXT : T ≤ X := by linarith
  -- the restoration error is negligible
  have hτX : (((k + 25 : ℕ) : ℝ)) + |Real.log a₀| + 1 ≤ X := by linarith [hClt]
  have htiny : ε * Ω ^ (k + 25) ≤ a₀ := by
    rw [hεX]
    exact rootCorrect_tiny X a₀ (k + 25) ha₀0 hτX
  have htiny' : ε * Ω ^ (k + 25) * (8 * 2 ^ k * K₀ ^ (k + 10)) ≤ 1 := by
    have := mul_le_mul_of_nonneg_right htiny (by positivity : (0 : ℝ) ≤ 8 * 2 ^ k * K₀ ^ (k + 10))
    rwa [ha₀, one_div_mul_cancel (by positivity)] at this
  clear_value X Ω ε yl
  have hc2 : (Fintype.card (Site l) : ℝ) ^ 2 ≤ Ω ^ 4 := by
    calc _ ≤ (Ω ^ 2) ^ 2 := pow_le_pow_left₀ hcard0 hcard 2
      _ = Ω ^ 4 := by ring
  have hgC : (Fintype.card (Site l) : ℝ) ^ 2 * (Ω * ε) / (1 / Ω ^ 5) ^ 2 ≤
      1 / (K₀ * Ω) ^ (k + 10) := by
    have e1 : (Fintype.card (Site l) : ℝ) ^ 2 * (Ω * ε) / (1 / Ω ^ 5) ^ 2 =
        (Fintype.card (Site l) : ℝ) ^ 2 * ε * Ω ^ 11 := by
      field_simp
    rw [e1, le_div_iff₀ (by positivity)]
    have hK8 : K₀ ^ (k + 10) ≤ 8 * 2 ^ k * K₀ ^ (k + 10) := by
      have : (1 : ℝ) ≤ 8 * 2 ^ k := by
        have := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := k)
        linarith
      exact le_mul_of_one_le_left (by positivity) this
    have hKΩ : 0 ≤ (K₀ * Ω) ^ (k + 10) := by positivity
    have hεΩ : 0 ≤ ε * Ω ^ (k + 25) := by positivity
    calc (Fintype.card (Site l) : ℝ) ^ 2 * ε * Ω ^ 11 * (K₀ * Ω) ^ (k + 10)
        ≤ Ω ^ 4 * ε * Ω ^ 11 * (K₀ * Ω) ^ (k + 10) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hc2 hε0) (by positivity)) hKΩ
      _ = ε * Ω ^ (k + 25) * K₀ ^ (k + 10) := by ring
      _ ≤ ε * Ω ^ (k + 25) * (8 * 2 ^ k * K₀ ^ (k + 10)) := mul_le_mul_of_nonneg_left hK8 hεΩ
      _ ≤ 1 := htiny'
  have hP0 : ∀ (n : ℕ) (u v : Site l),
      1 / (K₀ * Ω) ^ n ≤ rootFixed_P cg n (cg.cell u) (cg.cell v) := fun n u v => by
    have h1 := rootCorrect_cellDist_le cg hox hoy hκm hκp hℓ1 hcomp u v
    rw [← hK₀] at h1
    have h2 : (cellDist cg (cg.cell u) (cg.cell v) : ℝ) ≤ K₀ * Ω - 1 := by
      have : K₀ * (l : ℝ) ≤ K₀ * Ω := mul_le_mul_of_nonneg_left hlΩ (by linarith)
      linarith
    have h3 := rootFixed_P_ge cg n _ _ _ h2
    rwa [show 1 + (K₀ * Ω - 1) = K₀ * Ω by ring] at h3
  set Gp : Site l → Matrix (Site l) (Site l) ℂ := fun x => gB d (Δc (cg.cell x)) with hGp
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
    (1 / (K₀ * Ω) ^ (k + 10)) hL₀0 hΩ0.le hε0 hcm0 hcm1 hcl hRy hRy0 hpC hrest (hP0 (k + 10)) hgC
  -- the restored resolvent `G^# = G(d_*)`
  set Gb := gB d Δall with hGbdef
  set dst : Site l → ℂ := fun x => ((Real.sqrt d.h : ℝ) : ℂ) * (ν' x - d.ν x) with hdst
  have hsh : 0 < Real.sqrt d.h := Real.sqrt_pos.2 hh
  have hshC : ((Real.sqrt d.h : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hsh.ne'
  have hpen : fieldPencil (H + Δall) E d.β ν' = rootFixed_Pd d Gb dst := by
    have hν'e : ν' = fun x => d.ν x + dst x / ((Real.sqrt d.h : ℝ) : ℂ) := by
      funext x
      simp only [hdst]
      field_simp
      ring
    rw [hν'e, rootCorrect_pencil_shift, rootFixed_Pd, hGbP, nonsing_inv_nonsing_inv _ hpdet']
    congr 1
    ext a b
    by_cases hab : a = b
    · subst hab
      simp only [Matrix.smul_apply, diagonal_apply_eq, smul_eq_mul]
      have hk := rootCorrect_sqrt_hs d hm hβ
      have hk' : ((Real.sqrt d.h : ℝ) : ℂ) * ((Real.sqrt (d.m * d.β) : ℝ) : ℂ) = (d.β : ℂ) := by
        rw [← Complex.ofReal_mul, hk]
      rw [← hk']
      field_simp
    · simp [diagonal_apply_ne _ hab]
  have hPd : IsUnit (rootFixed_Pd d Gb dst).det := by rw [← hpen]; exact hν'.1
  dsimp only
  set ds := restored H Δall E d ν' with hds
  have hdsG : ds.G = gField d Gb dst := by
    change (fieldPencil (H + Δall) E d.β ν')⁻¹ = _
    rw [hpen]
    rfl
  have hys : ∀ a, 0 < ds.y a := hν'.2.2
  have hdsm : ds.m = d.m := rfl
  have hdsβ : ds.β = d.β := rfl
  have hdsGs : ds.Gᵀ = ds.G := transferSquares_G_symm hHΔ
  -- smallness of the correction
  set r : ℝ := C₀ * ρ with hr
  have hr0 : 0 ≤ r := by positivity
  have hrs : r ≤ C₀ * s := mul_le_mul_of_nonneg_left hρs hC₀.le
  have hsmB : ∀ j ≤ k, 16 * ((1 + κp) ^ j * L) * r ≤ 1 / 2 := fun j hj => by
    have h1 : (1 + κp) ^ j ≤ Λ := hΛ ▸ pow_le_pow_right₀ (by linarith) hj
    have h2 : 16 * (Λ * L) * C₀ * s ≤ 1 / 2 := by
      have := mul_le_mul_of_nonneg_left hsB (by positivity : (0 : ℝ) ≤ 16 * (Λ * L) * C₀)
      refine this.trans (le_of_eq ?_)
      field_simp
      norm_num
    calc 16 * ((1 + κp) ^ j * L) * r ≤ 16 * (Λ * L) * (C₀ * s) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 hL0.le)
            (by norm_num)) hrs hr0 (by positivity)
      _ = 16 * (Λ * L) * C₀ * s := by ring
      _ ≤ 1 / 2 := h2
  have hsmA : L * r * (2 ^ (k + 10) * 32) ≤ 1 / 2 := by
    have h2 : L * C₀ * (2 ^ (k + 10) * 32) * s ≤ 1 / 2 := by
      have := mul_le_mul_of_nonneg_left hsA
        (by positivity : (0 : ℝ) ≤ L * C₀ * (2 ^ (k + 10) * 32))
      refine this.trans (le_of_eq ?_)
      field_simp
    calc L * r * (2 ^ (k + 10) * 32) ≤ L * (C₀ * s) * (2 ^ (k + 10) * 32) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrs hL0.le) (by positivity)
      _ = L * C₀ * (2 ^ (k + 10) * 32) * s := by ring
      _ ≤ 1 / 2 := h2
  -- the columns of `G^b`
  have hεΩ : 0 ≤ ε * Ω ^ (k + 25) := by positivity
  have hK8' : 2 ^ k * 8 ≤ 8 * 2 ^ k * K₀ ^ (k + 10) := by
    have h2 : (1 : ℝ) ≤ K₀ ^ (k + 10) := one_le_pow₀ hK₀1
    calc (2 : ℝ) ^ k * 8 = 8 * 2 ^ k * 1 := by ring
      _ ≤ 8 * 2 ^ k * K₀ ^ (k + 10) := mul_le_mul_of_nonneg_left h2 (by positivity)
  have hε2k : ε * Ω ^ (k + 25) * 2 ^ k ≤ 1 / 8 := by
    have h := (mul_le_mul_of_nonneg_left hK8' hεΩ).trans htiny'
    have e : ε * Ω ^ (k + 25) * (2 ^ k * 8) = 8 * (ε * Ω ^ (k + 25) * 2 ^ k) := by ring
    rw [e] at h
    linarith only [h]
  have hvi : ∀ x, yl ≤ (Gb x x).im := fun x => (hPx x).2.2.2.2.2.1
  have hεyl : ε ≤ yl := by
    have h1 : ε * Ω ≤ 1 / 8 := by
      have h5 := pow_le_pow_right₀ hΩ1 (by omega : 1 ≤ k + 25)
      have h6 : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
      calc ε * Ω = ε * Ω ^ 1 * 1 := by ring
        _ ≤ ε * Ω ^ (k + 25) * 2 ^ k :=
          mul_le_mul (mul_le_mul_of_nonneg_left h5 hε0) h6 zero_le_one hεΩ
        _ ≤ 1 / 8 := hε2k
    refine le_trans ?_ hylL
    rw [le_div_iff₀ (by positivity)]
    linarith only [h1]
  have hρΩ : ∀ a b, d.rho a b ≤ Ω := fun a b => by
    unfold RespData.rho
    have h1 := rootCorrect_torus_le a b
    have h2 : Real.sqrt d.h ≤ 1 := Real.sqrt_le_one.mpr hh1
    calc (torusDist a b : ℝ) * Real.sqrt d.h ≤ l * 1 :=
          mul_le_mul h1 h2 (Real.sqrt_nonneg _) (Nat.cast_nonneg _)
      _ ≤ Ω := by rw [mul_one]; exact hlΩ
  have hcolb : ∀ x, ∀ j ≤ k, wNorm 4 d.mass (fun a => (((1 + d.rho a x) ^ j : ℝ) : ℂ) *
      ((Rmat d * Gb) *ᵥ Pi.single x 1) a) ≤ (Real.sqrt 2 * D j + 1 / 4) *
        Real.sqrt (Gb x x).im := fun x j hj =>
    afterJump_colb d cg hc Gb Gp hGs hGps k D hD0 Ω ε yl hΩ1 hε0 hcard hcl hRy hρΩ hrest hvi
      hylL hyl1 hεyl hε2k (fun x j hj => by
        have h := (hPx x).1 j (by omega)
        rw [hD]
        exact h) x j hj
  -- (10.11), first line
  have hCb' : ∀ I K (w : Site l → ℂ), (∀ a ∉ Probe.cellSet cg K, w a = 0) →
      wNorm 4 d.mass (projOn (Probe.cellSet cg I) *ᵥ ((Rmat d * Gb * Rmat d) *ᵥ w)) ≤
        L * rootFixed_P cg (k + 10) I K * wNorm (4 / 3) d.mass w := by
    rw [hL]
    exact hCb
  have hB0 : ∀ j, 0 ≤ Real.sqrt 2 * D j + 1 / 4 := fun j => by have := hD0 j; positivity
  have hs2 : Real.sqrt 2 ≤ 3 / 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hrow : ∀ j ≤ k, ∀ x, ∑ b, ds.mass b * ds.rho x b ^ (2 * (2 * j)) * ds.D x b ^ 2 ≤
      4 * (3 * D j + 1) ^ 4 := fun j hj x => by
    refine (afterJump_part1 d ds cg hdsm hdsβ hm hβ hy hys hdsGs hox hoy hκp hcomp Gb hGb k L r
      hL0.le hr0 hCb' dst hloc hPd hdsG hsmB (fun x => by linarith only [(hyc x).1]) _ hB0 hcolb
      j hj x).trans ?_
    have h1 : 2 * (Real.sqrt 2 * D j + 1 / 4) ≤ 3 * D j + 1 := by
      have := mul_le_mul_of_nonneg_right hs2 (hD0 j)
      linarith only [this, hD0 j]
    have h2 : 0 ≤ 2 * (Real.sqrt 2 * D j + 1 / 4) := by have := hB0 j; positivity
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h2 h1 4) (by norm_num)
  have hJ2 : ∀ j ≤ k, ds.J (2 * j) ≤ 4 * (3 * Cj₀ j * (1 + S j) ^ (2 * j + 6) + 1) ^ 4 :=
    fun j hj => by
    have e : 3 * Cj₀ j * (1 + S j) ^ (2 * j + 6) = 3 * D j := by rw [hD]; ring
    rw [e]
    exact ciSup_le fun x => hrow j hj x
  -- (10.11), second line
  have hrs : ∀ (U : Finset (Site l)) a, Probe.rhoSet ds U a = Probe.rhoSet d U a :=
    fun _ _ => rfl
  have hCs : ds.Cᵀ = ds.C := by
    ext a b
    have e : ds.G b a = ds.G a b := by
      conv_lhs => rw [← hdsGs]
      rfl
    simp only [transpose_apply, RespData.C, of_apply, e]
    ring
  have hcs : ∀ a, 0 < ds.mass a := fun a => by
    have := hys a
    unfold RespData.mass
    change 0 < d.h * ds.y a ^ 2
    positivity
  have hW2 : ∀ (U : Finset (Site l)) (v : Site l → ℂ), (∀ a ∉ U, v a = 0) →
      wNorm 4 d.mass (fun a => (((1 + Probe.rhoSet d U a) ^ k : ℝ) : ℂ) *
        ((Rmat d * ds.G * Rmat d) *ᵥ v) a) ≤ Ak * wNorm (4 / 3) d.mass v := fun U v hv => by
    rw [hdsG, hAk, hΛ]
    exact afterJump_part2 d cg hm hβ hy hox hoy hκp hcomp Gb hGb k L r hL0.le hr0 hCb' dst hloc hPd
      hsmA U v hv
  have hA0 : ∀ (U : Finset (Site l)) (v : Site l → ℂ), (∀ a ∉ U, v a = 0) →
      wNorm 4 d.mass ((Rmat d * ds.G * Rmat d) *ᵥ v) ≤ Ak * wNorm (4 / 3) d.mass v :=
    fun U v hv => by
    refine le_trans (transferSquares_w4_mono d.mass hc _ _ fun a => ?_) (hW2 U v hv)
    rw [norm_mul, Complex.norm_real]
    have h0 := afterJump_rhoSet_nonneg d U a
    have h1 : 1 ≤ (1 + Probe.rhoSet d U a) ^ k := one_le_pow₀ (by linarith only [h0])
    rw [Real.norm_of_nonneg (by linarith only [h1])]
    exact le_mul_of_one_le_left (norm_nonneg _) h1
  have hconc2 : ∀ U : Finset (Site l), U.Nonempty →
      WeightedOpLe ds U (fun a => (1 + Probe.rhoSet ds U a) ^ k) ds.C Ak ∧
      WeightedOpLe ds U (fun a => (1 + Probe.rhoSet ds U a) ^ k) ds.Cᴴ Ak := fun U _ => by
    have h := afterJump_transfer d ds hdsm hdsβ hm hβ hy hys U
      (fun a => (1 + Probe.rhoSet ds U a) ^ k) Ak (fun v hv => hW2 U v hv)
    exact ⟨h, afterJump_adj ds hCs U _ Ak h⟩
  -- (10.12): Combes–Thomas at the restored root
  have hy₀ν : ∀ x, Real.exp (-(7 * τ * T)) ≤ (ν' x).im := fun x => by
    have h1 := hcrude x
    have h3 := hys x
    have h2 : (ds.y x)⁻¹ ≤ Real.exp (7 * τ * T) := by
      rw [← one_div]
      linarith only [h1, norm_nonneg (ds.ν x)]
    rw [Real.exp_neg]
    exact (inv_le_comm₀ (Real.exp_pos _) h3).2 h2
  set y₀ : ℝ := Real.exp (-(7 * τ * T)) with hy₀
  have hy₀0 : 0 < y₀ := Real.exp_pos _
  have hy₀1 : y₀ ≤ 1 := Real.exp_le_one_iff.2 (by
    have : 0 ≤ τ * T := mul_nonneg hτ.le hT0
    linarith only [this])
  set Kp : ℝ := d.m ^ Cpol with hKp
  have hKp1 : 1 ≤ Kp := Real.one_le_rpow hm1 hCpol.le
  have hβy : d.β * y₀ ≤ 8 * Kp := by
    have := mul_le_mul hβ1 hy₀1 hy₀0.le zero_le_one
    linarith only [this, hKp1]
  have hdec := afterJump_decay (E := E) hH hΔr hβ hy₀0 hy₀ν (by linarith only [hKp1]) hβy hHr hΔh
  set σ : ℝ := d.β * y₀ / (8 * Kp ^ 2) with hσ
  have hσ0 : 0 ≤ σ := by positivity
  have hN8 : (1 : ℝ) ≤ 8 * (N' : ℝ) := by
    have : (1 : ℝ) ≤ N' := by
      rw [hN']
      push_cast
      linarith only [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    linarith only [this]
  have hct := afterJump_ctexp T τ d.m Cpol N' hm1 hτ1 hCpol hN8 (hCT _ hClN)
  have hbsh := afterJump_bsh d T hm hβT
  have hkey : (N' : ℝ) * X ≤ σ * (Real.exp (7 * T / 4) / Real.sqrt d.h) := by
    have e : σ * (Real.exp (7 * T / 4) / Real.sqrt d.h) =
        d.β / Real.sqrt d.h * y₀ * Real.exp (7 * T / 4) / (8 * Kp ^ 2) := by
      rw [hσ]
      field_simp
    rw [e, hbsh, le_div_iff₀ (by positivity), hX]
    calc (N' : ℝ) * Real.exp T * (8 * Kp ^ 2) = 8 * N' * Kp ^ 2 * Real.exp T := by ring
      _ ≤ _ := hct
  have hM : 2 / (d.β * y₀) ≤ 2 * Ω ^ 3 := by
    have hX0 : 0 < X := by rw [hX]; exact Real.exp_pos T
    have h1 : Real.exp (-T) ≤ y₀ := Real.exp_le_exp.2 (by
      have : τ * T ≤ T / 1000 := by
        have := mul_le_mul_of_nonneg_right hτ1 hT0
        linarith only [this]
      linarith only [this, hT0])
    have h2 : Real.exp (-T) * X = 1 := by rw [hX, ← Real.exp_add]; simp
    have h3 : 1 ≤ d.β * y₀ * X ^ 3 := by
      rw [hβT]
      have h4 : Real.exp (-T) / d.m * y₀ * X ^ 3 ≥ Real.exp (-T) / d.m * Real.exp (-T) * X ^ 3 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by positivity)) (by positivity)
      have h5 : Real.exp (-T) / d.m * Real.exp (-T) * X ^ 3 = X / d.m := by
        rw [show Real.exp (-T) / d.m * Real.exp (-T) * X ^ 3 =
          (Real.exp (-T) * X) ^ 2 * X / d.m by ring, h2]
        ring
      have h6 : 1 ≤ X / d.m := by rw [le_div_iff₀ hm]; linarith only [hmX]
      linarith only [h4, h5, h6]
    rw [div_le_iff₀ (by positivity)]
    have h7 : X ^ 3 ≤ Ω ^ 3 := pow_le_pow_left₀ hX0.le hXΩ 3
    have h8 : 0 ≤ d.β * y₀ := by positivity
    nlinarith only [h3, h7, h8]
  have hGfar : ∀ a b, Real.exp (7 * T / 4) < d.rho a b →
      ‖ds.G a b‖ ≤ 2 * Ω ^ 3 / Ω ^ (4 * k + 20) := fun a b hab => by
    have h := afterJump_farG d ds.G σ (2 / (d.β * y₀)) (Real.exp (7 * T / 4)) ((N' : ℝ) * X)
      hσ0 hh hdec hkey a b hab
    have e : Real.exp ((N' : ℝ) * X) = Ω ^ (4 * k + 20) := by
      rw [Real.exp_natCast_mul, hΩ, hN']
    rw [e] at h
    exact h.trans (div_le_div_of_nonneg_right hM (by positivity))
  have hAfar : ∀ a b, Real.exp (7 * T / 4) < d.rho a b →
      ‖(Rmat d * ds.G * Rmat d) a b‖ ≤ 2 * Ω ^ 4 / Ω ^ (4 * k + 20) := fun a b hab => by
    refine (afterJump_farA d ds.G Ω hΩ1 hRy a b).trans ?_
    calc Ω * ‖ds.G a b‖ ≤ Ω * (2 * Ω ^ 3 / Ω ^ (4 * k + 20)) :=
          mul_le_mul_of_nonneg_left (hGfar a b hab) hΩ0.le
      _ = 2 * Ω ^ 4 / Ω ^ (4 * k + 20) := by ring
  have hk1 : 1 ≤ k := by omega
  have hX' : Real.exp T = X := hX.symm
  have hT32 : 32 * (k : ℝ) ≤ T := hClk.trans hTC
  have hXε : Ebig ≤ ε₁ * X := by
    have hEm : Real.exp (Ebig / ε₁) ≤ d.m :=
      le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hm₀
    have hEl : Ebig / ε₁ ≤ Real.log d.m := by
      rw [← Real.log_exp (Ebig / ε₁)]
      exact Real.log_le_log (Real.exp_pos _) hEm
    have hlT : Real.log (Real.exp 1 * d.m) ≤ T :=
      le_trans (le_mul_of_one_le_left (by linarith) hClog1) hT
    have h1 : Ebig / ε₁ ≤ X := by linarith only [hEl, hlogm, hlT, hXT]
    rw [div_le_iff₀ hε₁] at h1
    linarith only [h1]
  have hX0 : 0 < X := by rw [hX]; exact Real.exp_pos T
  have hco1 : (Ak + 2 ^ (4 * k + 1)) / X ≤ ε₁ := by
    rw [div_le_iff₀ hX0]
    have : Ak + 2 ^ (4 * k + 1) ≤ Ebig := by rw [hEbig]; linarith only [hJ00]
    linarith only [this, hXε]
  have hco2 : 2 * Ak + 2 ^ (4 * k + 1) / X ≤ 2 * Ak + 1 := by
    have : (2 : ℝ) ^ (4 * k + 1) / X ≤ 1 := by
      rw [div_le_one hX0]
      exact (hCl2.trans hTC).trans hXT
    linarith only [this]
  have hconc4 : ∀ U : Finset (Site l), U.Nonempty →
      ∀ S ∈ ({ds.C, ds.Cᴴ} : Set (Matrix (Site l) (Site l) ℂ)),
      WeightedOpLe ds U (fun a => (Real.exp (-(2 * T)) * Probe.rhoSet ds U a) ^ (4 * k)) S ε₁ ∧
      WeightedOpLe ds U (fun a => (1 + Real.exp (-(2 * T)) * Probe.rhoSet ds U a) ^ (4 * k)) S
        (2 * Ak + 1) := fun U hU S hS => by
    have h3 := fun v hv => afterJump_part3op d hc Ω X T k hk1 hΩ1 hXΩ hX' hT32 hcard hcl hρΩ
      (Rmat d * ds.G * Rmat d) Ak hAfar U hU (hA0 U) v hv
    have hw1 := afterJump_transfer d ds hdsm hdsβ hm hβ hy hys U
      (fun a => (Real.exp (-(2 * T)) * Probe.rhoSet ds U a) ^ (4 * k)) ε₁ (fun v hv =>
        (h3 v hv).1.trans (mul_le_mul_of_nonneg_right hco1 (transferSquares_wp_nonneg _ _ hc _)))
    have hw2 := afterJump_transfer d ds hdsm hdsβ hm hβ hy hys U
      (fun a => (1 + Real.exp (-(2 * T)) * Probe.rhoSet ds U a) ^ (4 * k)) (2 * Ak + 1)
      (fun v hv => (h3 v hv).2.trans
        (mul_le_mul_of_nonneg_right hco2 (transferSquares_wp_nonneg _ _ hc _)))
    rcases hS with rfl | hS
    · exact ⟨hw1, hw2⟩
    · rw [Set.mem_singleton_iff] at hS
      subst hS
      exact ⟨afterJump_adj ds hCs U _ ε₁ hw1, afterJump_adj ds hCs U _ _ hw2⟩
  -- (10.12), first line
  have hJ0row : ∀ a, ∑ b, ds.mass b * ds.D a b ^ 2 ≤ J0 := fun a => by
    have h := hrow 0 (Nat.zero_le _) a
    simp only [mul_zero, pow_zero, mul_one] at h
    rw [hJ0]
    exact h
  have hyΩ : ∀ a, 1 / ds.y a ≤ Ω := fun a => by
    have h1 := hcrude a
    have h2 : Real.exp (7 * τ * T) ≤ X := by
      rw [hX]
      refine Real.exp_le_exp.2 ?_
      have := mul_le_mul_of_nonneg_right hτ1 hT0
      linarith only [this, hT0]
    linarith only [h1, h2, hXΩ, norm_nonneg (ds.ν a)]
  have hconc3 : Real.exp (-(2 * T)) ^ (16 * k) * ds.J (8 * k) ≤ ε₁ := by
    refine (afterJump_part3J ds (fun a => (hcs a).le) Ω X T J0 k hk1 hΩ1 hXΩ hX' hT0 hcard hJ00
      hJ0row (fun a b hab => afterJump_farJ ds hm hβ hys Ω k hΩ1 (hmX.trans hXΩ) hβ1 hyΩ a b
        (hρΩ a b) (hGfar a b hab))).trans ?_
    rw [div_le_iff₀ hX0]
    have h2 : (0 : ℝ) ≤ 2 ^ (4 * k + 1) := by positivity
    have : J0 + 16 ≤ Ebig := by rw [hEbig]; linarith only [hAk0, h2]
    linarith only [this, hXε]
  exact ⟨hJ2, hconc2, hconc3, hconc4⟩

end Jump

/-- The transfer theorem of §10.2 with its constants before `b, τ, α`, as §30.3 uses it. -/
theorem transfer_root_unif : TransferRootStmt := by
  intro κm κp clo chi hκ hc
  obtain ⟨Cj, hCj, hAJ⟩ := transfer_jump_unif κm κp clo chi hκ hc
  refine ⟨Cj, hCj, ?_⟩
  intro k S hk hSm hS1 ρ₀ q Hn Cpol cvol ε₁ hρ₀ hq hq1 hHn hCpol hcvol hcvol1 hε₁
  obtain ⟨K₁, hK₁, hRA⟩ := transfer_correct_unif κm κp clo chi hκ hc k S hk hSm hS1 ρ₀ q Hn Cpol
    cvol hρ₀ hq hq1 hHn hCpol hcvol hcvol1
  obtain ⟨K₂, -, hFA⟩ := transfer_form_unif κm κp clo chi hκ hc k S hk hSm hS1 q Hn Cpol cvol
    hq hq1 hHn hCpol hcvol hcvol1
  obtain ⟨K₃, -, hJA⟩ := hAJ k S hk hSm hS1 q Hn Cpol cvol ε₁ hq hq1 hHn hCpol hcvol hcvol1 hε₁
  refine ⟨max K₁ (max K₂ K₃), hK₁.trans (le_max_left _ _), fun An hAn => ?_⟩
  obtain ⟨C₁, s₁, m₁, hC₁, hs₁, hR⟩ := hRA An hAn
  obtain ⟨C₂, s₂, m₂, hC₂, hs₂, hF⟩ := hFA An hAn
  obtain ⟨Ak, s₃, m₃, hAk, hs₃, hJ⟩ := hJA An hAn
  refine ⟨Ak, max C₁ C₂, min s₁ (min s₂ s₃), max m₁ (max m₂ (max m₃ 1)), hAk,
    lt_max_of_lt_left hC₁, lt_min hs₁ (lt_min hs₂ hs₃), ?_⟩
  intro b τ α hb hb1 hτ hτb hα hατ l _ H Δall E d cg Δc Sc T κ hm₀ hT hTvol hvol hTH hox hoy
    hκ01 hκs
  have hm1 : 1 ≤ d.m := le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
    (le_trans (le_max_right _ _) hm₀))
  have hm : 0 < d.m := by linarith
  have hlog : 0 ≤ Real.log (Real.exp 1 * d.m) := by
    rw [Real.log_mul (Real.exp_pos 1).ne' hm.ne', Real.log_exp]
    have := Real.log_nonneg hm1
    linarith
  have hCT : ∀ C', C' ≤ max K₁ (max K₂ K₃) →
      C' * Real.log (Real.exp 1 * d.m) ≤ α * T := fun C' h =>
    le_trans (mul_le_mul_of_nonneg_right h hlog) hT
  have hκ0 : 0 ≤ κ := by
    rcases hκ01 with h | h
    · linarith
    · rw [h.1]
  have hρ0 : 0 ≤ κ / d.m := by positivity
  have hR' := hR b τ α hb hb1 hτ hτb hα hατ l H Δall E d cg Δc Sc T κ
    (le_trans (le_max_left _ _) hm₀)
    (hCT _ (le_max_left _ _)) hTvol hvol hTH hox hoy hκ01 (hκs.trans (min_le_left _ _))
  refine ⟨hR'.1, fun ν' hν' => ?_⟩
  have h1 := hR'.2 ν' hν'
  have h2 := hF b τ α hb hb1 hτ hτb hα hατ l H Δall E d cg Δc Sc T κ
    (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hm₀))
    (hCT _ (le_trans (le_max_left _ _) (le_max_right _ _))) hTvol hvol hTH hox hoy hκ01
    (hκs.trans ((min_le_right _ _).trans (min_le_left _ _))) ν' hν'
  have h3 := hJ b τ α hb hb1 hτ hτb hα hατ l H Δall E d cg Δc Sc T κ
    (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hm₀)))
    (hCT _ (le_trans (le_max_right _ _) (le_max_right _ _)))
    hTvol hvol hTH hox hoy hκ01 (hκs.trans ((min_le_right _ _).trans (min_le_right _ _))) ν' hν'
  dsimp only at h1 h2 h3
  obtain ⟨-, -, -, hloc, hQ, hK, hop, hsq, hcr, hsqW⟩ := h1
  obtain ⟨hJ1, hW, hJ8, hW8⟩ := h3
  have hC1 : C₁ * (κ / d.m) ≤ max C₁ C₂ * (κ / d.m) :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) hρ0
  have hC2 : C₂ * (κ / d.m) ≤ max C₁ C₂ * (κ / d.m) :=
    mul_le_mul_of_nonneg_right (le_max_right _ _) hρ0
  have hC10 : 0 ≤ C₁ * (κ / d.m) := by positivity
  have hβ : 0 < d.β := by
    obtain ⟨-, -, -, -, hβT, -⟩ := hTH
    rw [hβT]
    positivity
  have hms : ∀ a, 0 ≤ (restored H Δall E d ν').mass a := fun a => by
    unfold RespData.mass RespData.h
    change 0 ≤ d.β / d.m * _
    positivity
  refine ⟨rootCorrect_loc_mono hC10 hC1 hloc, afterJump_grid_mono cg _ _ hC10 hC1 hQ,
    afterJump_grid_mono cg _ _ hC10 hC1 hK, rootFixed_op_mono hC10 hC1 hop,
    fun I => (hsq I).trans (pow_le_pow_left₀ hC10 hC1 2), hcr,
    fun x₀ y₀ R hR => (hsqW x₀ y₀ R hR).trans
      (mul_le_mul_of_nonneg_right hC1 (Nat.cast_nonneg _)),
    fun f => (h2 f).trans (mul_le_mul_of_nonneg_right hC2
      (afterJump_form_nonneg cg _ f hms)), hJ1, hW, hJ8, hW8⟩

end Anderson2D.Resp
