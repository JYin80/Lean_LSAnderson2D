module

public import Anderson2D.Unif.LegRecovery
public import Anderson2D.Unif.LegTrack
public import Anderson2D.Flow.Sources
public import Anderson2D.Flow.SitePairsPaper

/-!
# The comparisons with the original entrance at an outgoing trace

The cell masses, the form bounds (9.1) and the compactness (9.7) [eq-A17-17-641] at the state
after a return node, from the comparison of §6 with the jump hypotheses (6.2) at the
returns (§9.1.3, §9.2.1), with constants from the basic data of the original entrance. The
checks of the primed forms of §9.2.4 [sc-B19-12] and §10.2.2–10.2.3 [sc-B20-2], [sc-B20-3].
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Return Anderson2D.Lists
open Anderson2D.Probe

noncomputable section

namespace Anderson2D.Unif

section OutgoingTools

variable {l : ℕ} [NeZero l]

/-- `⟨f, Pf⟩_c = ‖f‖²_c − E(f)`. -/
private theorem outComp_pf (d : Spatial.SpatialData l) (f : Site l → ℝ) :
    ∑ a, d.c a * f a * ∑ b, d.P a b * f b = d.sqNorm f - d.energy f := by
  rw [Spatial.SpatialData.energy, Spatial.compact_lap_eq]
  simp only [Spatial.SpatialData.sqNorm, Spatial.SpatialData.P]
  have e : ∑ a, d.c a * f a * f a = ∑ a, d.c a * f a ^ 2 :=
    Finset.sum_congr rfl fun a _ => by ring
  rw [e]
  ring

/-- The cell form is nonnegative for nonnegative masses. -/
private theorem outComp_form_nonneg (G : Spatial.CellGrid l) (c f : Site l → ℝ)
    (hc : ∀ a, 0 ≤ c a) : 0 ≤ G.form c f := by
  unfold Spatial.CellGrid.form
  refine add_nonneg (Finset.sum_nonneg fun a _ => mul_nonneg (hc a) (sq_nonneg _))
    (Finset.sum_nonneg fun I _ => Finset.sum_nonneg fun I' _ => ?_)
  split_ifs
  · exact sq_nonneg _
  · exact le_rfl

/-- A cell of `G` collects the squared amplitude of at most `(⌊κ₊/κ₋⌋ + 2)²` cells of the jump
grid `G_k`, both comparable to `ℓ`. -/
private theorem outComp_meet (G Gk : Spatial.CellGrid l) {κm κp ℓ lam : ℝ} (hκm : 0 < κm)
    (hℓ : 0 < ℓ) (hG : G.Comparable κm κp ℓ) (hGk : Gk.Comparable κm κp ℓ) (F : Site l → ℝ)
    (hF : ∀ a, 0 ≤ F a) (hamp : ∀ J, Real.sqrt (∑ a, if Gk.cell a = J then F a else 0) ≤ lam)
    (I : Fin G.k₁ × Fin G.k₂) :
    (∑ a, if G.cell a = I then F a else 0) ≤ (((⌊κp / κm⌋₊ + 2) ^ 2 : ℕ) : ℝ) * lam ^ 2 := by
  classical
  set S := Finset.univ.filter fun J => ∃ a, G.cell a = I ∧ Gk.cell a = J with hS
  have hcard := Spatial.compact_meet_card Gk G hκm hℓ hGk hG I
  have hJ : ∀ J, (∑ a, if Gk.cell a = J then F a else 0) ≤ lam ^ 2 := fun J => by
    have h0 : 0 ≤ ∑ a, if Gk.cell a = J then F a else 0 :=
      Finset.sum_nonneg fun a _ => by split_ifs <;> simp [hF a]
    have := pow_le_pow_left₀ (Real.sqrt_nonneg _) (hamp J) 2
    rwa [Real.sq_sqrt h0] at this
  calc (∑ a, if G.cell a = I then F a else 0) ≤
        ∑ J ∈ S, ∑ a, if Gk.cell a = J then F a else 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_le_sum fun a _ => ?_
        split_ifs with ha
        · have hm : Gk.cell a ∈ S := by
            rw [hS, Finset.mem_filter]
            exact ⟨Finset.mem_univ _, a, ha, rfl⟩
          rw [Finset.sum_ite_eq]
          simp [hm]
        · exact Finset.sum_nonneg fun J _ => by split_ifs <;> simp [hF a]
    _ ≤ ∑ J ∈ S, lam ^ 2 := Finset.sum_le_sum fun J _ => hJ J
    _ = S.card * lam ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (sq_nonneg _)

/-- The low-mode bound at the outgoing trace of a return, from the low-mode bound at the
incoming trace: with `E⁺(f) ≥ E⁻(𝒯f) − λ𝒟⁺(f)`, the two norm comparisons of (6.9)
at `u = 0`, `x = λ/√m₋ ≤ 1/2`, the change of `B` across the jump and `𝒟⁺ ≤ C_G‖f‖²₊`,
`⟨f, P⁺f⟩₊ ≤ (9ξ/4 + 27x/2 + λ(2C_ξKr + C_G))‖f‖²₊ + 2C_ξB⁺(f)²`. -/
private theorem outComp_low (dm dp : Spatial.SpatialData l) (Gk G : Spatial.CellGrid l)
    {ξ Cξ lam x K r CG : ℝ} (hξ : 0 ≤ ξ) (hCξ : 0 ≤ Cξ) (hlam : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (hx0 : 0 ≤ x) (hx : x ≤ 1 / 2) (hK : 0 ≤ K) (hr : 0 ≤ r) (hcm : ∀ a, 0 < dm.c a)
    (hcp : ∀ a, 0 < dp.c a) (f : Site l → ℝ)
    (hE : |dp.energy f - dm.energy (Gk.jumpMap dm.c dp.c f)| ≤ lam * Gk.form dp.c f)
    (hd1 : Real.sqrt (dp.sqNorm f) ≤
      (1 + 2 * x) * Real.sqrt (dm.sqNorm (Gk.jumpMap dm.c dp.c f)))
    (hd2 : Real.sqrt (dm.sqNorm (Gk.jumpMap dm.c dp.c f)) ≤ (1 + x) * Real.sqrt (dp.sqNorm f))
    (hlow : ∑ a, dm.c a * Gk.jumpMap dm.c dp.c f a * ∑ b, dm.P a b * Gk.jumpMap dm.c dp.c f b ≤
      ξ * dm.sqNorm (Gk.jumpMap dm.c dp.c f) + Cξ * G.bnormSq dm.c (Gk.jumpMap dm.c dp.c f))
    (hbn : Real.sqrt (G.bnormSq dm.c (Gk.jumpMap dm.c dp.c f)) ≤ Real.sqrt (G.bnormSq dp.c f) +
      lam * Real.sqrt K * Real.sqrt (r * ∑ a, dp.c a * f a ^ 2))
    (hform : Gk.form dp.c f ≤ CG * ∑ a, dp.c a * f a ^ 2) :
    ∑ a, dp.c a * f a * ∑ b, dp.P a b * f b ≤
      (9 / 4 * ξ + 27 / 2 * x + lam * (2 * Cξ * K * r + CG)) * dp.sqNorm f +
        2 * Cξ * G.bnormSq dp.c f := by
  set g := Gk.jumpMap dm.c dp.c f with hg
  set Np := dp.sqNorm f with hNp_def
  set Nm := dm.sqNorm g with hNm_def
  have hsN : (∑ a, dp.c a * f a ^ 2) = Np := rfl
  rw [hsN] at hbn hform
  have hNp : 0 ≤ Np := Spatial.compact_sqNorm_nonneg dp hcp f
  have hNm : 0 ≤ Nm := Spatial.compact_sqNorm_nonneg dm hcm g
  have hBp : 0 ≤ G.bnormSq dp.c f := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hBm : 0 ≤ G.bnormSq dm.c g := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h1 : Np ≤ (1 + 2 * x) ^ 2 * Nm := by
    have := pow_le_pow_left₀ (Real.sqrt_nonneg _) hd1 2
    rwa [mul_pow, Real.sq_sqrt hNp, Real.sq_sqrt hNm] at this
  have h2 : Nm ≤ (1 + x) ^ 2 * Np := by
    have := pow_le_pow_left₀ (Real.sqrt_nonneg _) hd2 2
    rwa [mul_pow, Real.sq_sqrt hNp, Real.sq_sqrt hNm] at this
  have h3 : G.bnormSq dm.c g ≤ 2 * G.bnormSq dp.c f + 2 * lam ^ 2 * K * (r * Np) := by
    have := pow_le_pow_left₀ (Real.sqrt_nonneg _) hbn 2
    rw [Real.sq_sqrt hBm] at this
    have hβ := Real.sq_sqrt hBp
    have hs := Real.sq_sqrt (mul_nonneg hr hNp)
    have hk := Real.sq_sqrt hK
    set β := Real.sqrt (G.bnormSq dp.c f)
    set s := Real.sqrt (r * Np)
    set κ := Real.sqrt K
    have e : (β + lam * κ * s) ^ 2 ≤ 2 * β ^ 2 + 2 * (lam ^ 2 * κ ^ 2 * s ^ 2) := by
      nlinarith [sq_nonneg (β - lam * κ * s)]
    rw [hβ, hs, hk] at e
    linarith
  have hpf := outComp_pf dp f
  have hpg := outComp_pf dm g
  have hE' : dm.energy g - lam * Gk.form dp.c f ≤ dp.energy f := by
    have := (abs_le.1 hE).1
    linarith
  have h4 : Np - Nm ≤ 27 / 2 * x * Np := by
    have ha : Np - Nm ≤ (4 * x + 4 * x ^ 2) * Nm := by nlinarith
    have hb : (4 * x + 4 * x ^ 2) * Nm ≤ (4 * x + 4 * x ^ 2) * ((1 + x) ^ 2 * Np) :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    have hc : (4 * x + 4 * x ^ 2) * (1 + x) ^ 2 ≤ 27 / 2 * x := by
      have e : (4 * x + 4 * x ^ 2) * (1 + x) ^ 2 = 4 * x * (1 + x) ^ 3 := by ring
      have h3x : (1 + x) ^ 3 ≤ 27 / 8 := by
        have : 1 + x ≤ 3 / 2 := by linarith
        calc (1 + x) ^ 3 ≤ (3 / 2) ^ 3 := pow_le_pow_left₀ (by linarith) this 3
          _ = 27 / 8 := by norm_num
      rw [e]
      nlinarith
    have hd := mul_le_mul_of_nonneg_right hc hNp
    nlinarith
  have h5 : ξ * Nm ≤ 9 / 4 * ξ * Np := by
    have hx2 : (1 + x) ^ 2 ≤ 9 / 4 := by nlinarith
    have := mul_le_mul_of_nonneg_left h2 hξ
    have h6 : ξ * ((1 + x) ^ 2 * Np) ≤ ξ * (9 / 4 * Np) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hx2 hNp) hξ
    linarith
  have h7 : Cξ * G.bnormSq dm.c g ≤ 2 * Cξ * G.bnormSq dp.c f + lam * (2 * Cξ * K * r) * Np := by
    have ha := mul_le_mul_of_nonneg_left h3 hCξ
    have hl2 : lam ^ 2 ≤ lam := by nlinarith
    have hb : Cξ * (2 * lam ^ 2 * K * (r * Np)) ≤ Cξ * (2 * lam * K * (r * Np)) := by
      have : 0 ≤ K * (r * Np) := mul_nonneg hK (mul_nonneg hr hNp)
      have := mul_le_mul_of_nonneg_right hl2 this
      nlinarith
    have e1 : Cξ * (2 * G.bnormSq dp.c f + 2 * lam ^ 2 * K * (r * Np)) =
        2 * Cξ * G.bnormSq dp.c f + Cξ * (2 * lam ^ 2 * K * (r * Np)) := by ring
    have e2 : Cξ * (2 * lam * K * (r * Np)) = lam * (2 * Cξ * K * r) * Np := by ring
    linarith
  have h8 : lam * Gk.form dp.c f ≤ lam * CG * Np := by
    have := mul_le_mul_of_nonneg_left hform hlam
    linarith
  have e3 : (9 / 4 * ξ + 27 / 2 * x + lam * (2 * Cξ * K * r + CG)) * Np =
      9 / 4 * ξ * Np + 27 / 2 * x * Np + lam * (2 * Cξ * K * r) * Np + lam * CG * Np := by ring
  rw [hpf, e3]
  linarith

/-- The form bounds at the outgoing trace from those at the incoming trace on the jump grid:
from `|𝒟⁻(𝒯f) − 𝒟⁺(f)| ≤ C_Jλ𝒟⁺(f)`, `|E⁺(f) − E⁻(𝒯f)| ≤ λ𝒟⁺(f)` and `b𝒟⁻ ≤ E⁻ ≤ B𝒟⁻`,
`(b/2)𝒟⁺ ≤ E⁺ ≤ (B(1 + C_J) + 1)𝒟⁺` once `λ ≤ 1` and `2λ(bC_J + 1) ≤ b`. -/
private theorem outComp_formk {b B CJ lam Dp Dm Ep Em : ℝ} (hb0 : 0 < b) (hB0 : 0 < B)
    (hCJ : 0 < CJ) (hlam1 : lam ≤ 1) (hl : lam * (2 * (b * CJ + 1)) ≤ b)
    (hD0 : 0 ≤ Dp) (hJ : |Dm - Dp| ≤ CJ * lam * Dp) (hE : |Ep - Em| ≤ lam * Dp)
    (hlo : b * Dm ≤ Em) (hhi : Em ≤ B * Dm) :
    b / 2 * Dp ≤ Ep ∧ Ep ≤ (B * (1 + CJ) + 1) * Dp := by
  obtain ⟨hJ1, hJ2⟩ := abs_le.1 hJ
  obtain ⟨hE1, hE2⟩ := abs_le.1 hE
  constructor
  · have h1 : b * ((1 - CJ * lam) * Dp) ≤ b * Dm :=
      mul_le_mul_of_nonneg_left (by linarith only [hJ1]) hb0.le
    have h2 : lam * (2 * (b * CJ + 1)) * Dp ≤ b * Dp := mul_le_mul_of_nonneg_right hl hD0
    linarith only [h1, h2, hE1, hlo]
  · have h1 : B * Dm ≤ B * ((1 + CJ * lam) * Dp) :=
      mul_le_mul_of_nonneg_left (by linarith only [hJ2]) hB0.le
    have h2 : CJ * Dp * lam ≤ CJ * Dp * 1 :=
      mul_le_mul_of_nonneg_left hlam1 (mul_nonneg hCJ.le hD0)
    have h3 : B * (CJ * Dp * lam) ≤ B * (CJ * Dp * 1) := mul_le_mul_of_nonneg_left h2 hB0.le
    have h4 : Dp * lam ≤ Dp * 1 := mul_le_mul_of_nonneg_left hlam1 hD0
    linarith only [h1, h3, h4, hE2, hhi]

/-- The form bounds at the outgoing trace on every grid comparable to `ℓ`:
`(b/(2C_G))𝒟⁺ ≤ E⁺ ≤ (B(1 + C_J) + 1)C_G𝒟⁺`, from the jump grid through the change of grid. -/
private theorem outComp_form (dm dp : Spatial.SpatialData l) (Gk : Spatial.CellGrid l)
    {κm κp ℓ b B CJ CG lam : ℝ} (hb0 : 0 < b) (hB0 : 0 < B) (hCJ : 0 < CJ) (hCG : 0 < CG)
    (hlam1 : lam ≤ 1) (hl : lam * (2 * (b * CJ + 1)) ≤ b) (hcp : ∀ a, 0 < dp.c a)
    (hGk : Gk.Comparable κm κp ℓ)
    (hRH : ∀ f, |dp.energy f - dm.energy (Gk.jumpMap dm.c dp.c f)| ≤ lam * Gk.form dp.c f)
    (hJ : ∀ f, |Gk.form dm.c (Gk.jumpMap dm.c dp.c f) - Gk.form dp.c f| ≤
      CJ * lam * Gk.form dp.c f)
    (hFE : ∀ g, b * Gk.form dm.c g ≤ dm.energy g ∧ dm.energy g ≤ B * Gk.form dm.c g)
    (hCGr : ∀ G G' : Spatial.CellGrid l, G.Comparable κm κp ℓ → G'.Comparable κm κp ℓ →
      ∀ f, G.form dp.c f ≤ CG * G'.form dp.c f)
    (G' : Spatial.CellGrid l) (hG' : G'.Comparable κm κp ℓ) (f : Site l → ℝ) :
    b / (2 * CG) * G'.form dp.c f ≤ dp.energy f ∧
      dp.energy f ≤ (B * (1 + CJ) + 1) * CG * G'.form dp.c f := by
  have hD0 : 0 ≤ Gk.form dp.c f := outComp_form_nonneg Gk dp.c f fun a => (hcp a).le
  have hD0' : 0 ≤ G'.form dp.c f := outComp_form_nonneg G' dp.c f fun a => (hcp a).le
  obtain ⟨hlo, hhi⟩ := outComp_formk hb0 hB0 hCJ hlam1 hl hD0 (hJ f) (hRH f)
    (hFE (Gk.jumpMap dm.c dp.c f)).1 (hFE (Gk.jumpMap dm.c dp.c f)).2
  have hc1 := hCGr Gk G' hGk hG' f
  have hc2 := hCGr G' Gk hG' hGk f
  have hBk : 0 ≤ B * (1 + CJ) + 1 := by positivity
  constructor
  · have e : b / (2 * CG) * G'.form dp.c f = b / 2 * (G'.form dp.c f / CG) := by ring
    rw [e]
    have h1 : G'.form dp.c f / CG ≤ Gk.form dp.c f := by
      rw [div_le_iff₀ hCG]
      linarith only [hc2]
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ b / 2)
    linarith only [h2, hlo]
  · have h1 : (B * (1 + CJ) + 1) * Gk.form dp.c f ≤
        (B * (1 + CJ) + 1) * (CG * G'.form dp.c f) := mul_le_mul_of_nonneg_left hc1 hBk
    linarith only [h1, hhi]

/-- The low-mode bound at the outgoing trace on a grid `G` comparable to `ℓ`, from the low-mode
bound at the incoming trace on `G` at accuracy `ξ` with constant `C_ξ`: the accuracy becomes
`9ξ/4 + λ(27/(2√m₋) + 2C_ξKr + C_G)` with `K = (⌊κ₊/κ₋⌋ + 2)²`, `r = 2 + 2m₊/m₋`, and the
constant `2C_ξ`. -/
private theorem outComp_lowG (dm dp : Spatial.SpatialData l) (Gk G : Spatial.CellGrid l)
    {κm κp ℓ mlo mhi lam CG ξ Cξ : ℝ} (hκm : 0 < κm) (hℓ : 0 < ℓ) (hmlo : 0 < mlo)
    (hmhi : 0 ≤ mhi) (hξ : 0 ≤ ξ) (hCξ : 0 ≤ Cξ) (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (hlam2 : lam ≤ Real.sqrt mlo / 2) (hcm : ∀ a, 0 < dm.c a) (hcp : ∀ a, 0 < dp.c a)
    (hGk : Gk.Comparable κm κp ℓ) (hG : G.Comparable κm κp ℓ)
    (hmk : ∀ I, mlo ≤ Gk.cellMass dp.c I ∧ Gk.cellMass dm.c I ≤ mhi)
    (hamp : ∀ I, Real.sqrt (∑ a, if Gk.cell a = I then
      (Real.sqrt (dp.c a) - Real.sqrt (dm.c a)) ^ 2 else 0) ≤ lam)
    (hE : ∀ f, |dp.energy f - dm.energy (Gk.jumpMap dm.c dp.c f)| ≤ lam * Gk.form dp.c f)
    (hform : ∀ f, Gk.form dp.c f ≤ CG * ∑ a, dp.c a * f a ^ 2)
    (hlow : ∀ g : Site l → ℝ, ∑ a, dm.c a * g a * ∑ b, dm.P a b * g b ≤
      ξ * dm.sqNorm g + Cξ * G.bnormSq dm.c g) (f : Site l → ℝ) :
    ∑ a, dp.c a * f a * ∑ b, dp.P a b * f b ≤
      (9 / 4 * ξ + lam * (27 / (2 * Real.sqrt mlo) +
        (2 * Cξ * (((⌊κp / κm⌋₊ + 2) ^ 2 : ℕ) : ℝ) * (2 + 2 * mhi / mlo) + CG))) *
          dp.sqNorm f + 2 * Cξ * G.bnormSq dp.c f := by
  have hsm : 0 < Real.sqrt mlo := Real.sqrt_pos.2 hmlo
  have hjd := Spatial.spatial_jumpDist Gk dm dp mlo lam hmlo hcm hcp (fun I => (hmk I).1) hlam0
    hlam2 hamp 0 f
  have hosc : Gk.oscSq 0 = 0 := by
    unfold Spatial.CellGrid.oscSq
    simp only [Pi.zero_apply, sub_self, Real.iSup_const_zero]
    simp
  simp only [hosc, Real.sqrt_zero, mul_zero, add_zero, sub_zero] at hjd
  have hbn := Spatial.compact_jump_bnorm Gk G dm.c dp.c hcm hcp hmlo hmk hmhi
    (fun I' => outComp_meet G Gk hκm hℓ hG hGk
      (fun a => (Real.sqrt (dp.c a) - Real.sqrt (dm.c a)) ^ 2) (fun a => sq_nonneg _) hamp I')
    (Nat.cast_nonneg _) hlam0 f
  have hx0 : 0 ≤ lam / Real.sqrt mlo := div_nonneg hlam0 hsm.le
  have hx : lam / Real.sqrt mlo ≤ 1 / 2 := by
    rw [div_le_iff₀ hsm]
    linarith only [hlam2]
  have e2 : 2 * lam / Real.sqrt mlo = 2 * (lam / Real.sqrt mlo) := by ring
  rw [e2] at hjd
  have h := outComp_low dm dp Gk G hξ hCξ hlam0 hlam1 hx0 hx (Nat.cast_nonneg _)
    (by positivity : (0 : ℝ) ≤ 2 + 2 * mhi / mlo) hcm hcp f (hE f) hjd.1 hjd.2
    (hlow _) hbn (hform f)
  have e3 : 9 / 4 * ξ + 27 / 2 * (lam / Real.sqrt mlo) +
      lam * (2 * Cξ * (((⌊κp / κm⌋₊ + 2) ^ 2 : ℕ) : ℝ) * (2 + 2 * mhi / mlo) + CG) =
      9 / 4 * ξ + lam * (27 / (2 * Real.sqrt mlo) +
        (2 * Cξ * (((⌊κp / κm⌋₊ + 2) ^ 2 : ℕ) : ℝ) * (2 + 2 * mhi / mlo) + CG)) := by ring
  rwa [e3] at h

/-- The window `2 ≤ ℓ_{s_k}` at node `k`. -/
private theorem outComp_window (T : Spatial.Track l) {m κm κp mlo mhi bin Bin J0 J60 : ℝ}
    {k : ℕ} (hs : ∀ j < k, T.s j < T.s (j + 1))
    (hB : T.BasicHyp m κm κp mlo mhi bin Bin J0 J60 k) : 2 ≤ Spatial.ellAt m (T.s k) := by
  have hs0k : T.s 0 ≤ T.s k := Spatial.compact_mono T hs 0 k (Nat.zero_le _) le_rfl
  have h2 := hB.2.2.1
  have hm0 : 0 < m := by
    by_contra h
    have : Spatial.ellAt m (T.s 0) ≤ 0 := by
      unfold Spatial.ellAt
      nlinarith [Real.exp_pos (T.s 0 / 2), not_lt.1 h]
    linarith
  exact h2.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) hm0.le)

/-- At a return node `k > 0`: the jump grid is comparable at `s_k`, (6.2) holds there with
error `λ_k`, and `0 ≤ λ_k ≤ Λ`. -/
private theorem outComp_ret (T : Spatial.Track l) {m κm κp d₀ Λ : ℝ} {lam : ℕ → ℝ} {k : ℕ}
    (hR : T.Returns m κm κp d₀ Λ lam k) (hkret : k ∈ T.ret) (hk : 0 < k) :
    (T.grid k).Comparable κm κp (Spatial.ellAt m (T.s k)) ∧
      (T.grid k).ReturnHyp (T.pre k) (T.dat k) (lam k) ∧ 0 ≤ lam k ∧ lam k ≤ Λ := by
  obtain ⟨hGk, hRH⟩ := hR.1 k hkret hk le_rfl
  refine ⟨hGk, hRH, (Real.sqrt_nonneg _).trans (hRH.1 ((T.grid k).cell 0)), ?_⟩
  refine le_trans ?_ hR.2.2
  refine Finset.single_le_sum (f := lam) (fun j hj => ?_)
    (Finset.mem_filter.2 ⟨hkret, hk, le_rfl⟩)
  obtain ⟨hj, hj0, hjk⟩ := Finset.mem_filter.1 hj
  exact (Real.sqrt_nonneg _).trans ((hR.1 j hj hj0 hjk).2.1 ((T.grid j).cell 0))

/-- The comparisons of `LegComp` at a response state `d` with node data `(c, D)`, from the
masses, the form bounds, the low mode at accuracy `1/24` and the far cut at `w` written for the
node data. -/
private theorem outComp_legComp (d : RespData l) (dp : Spatial.SpatialData l)
    (hd : Spatial.SpatialData.ofResp d = dp) (hcp : ∀ a, 0 < dp.c a) (G : Spatial.CellGrid l)
    {κm κp mlo mhi b' B' Cε w Rs : ℝ}
    (hmass : ∀ G' : Spatial.CellGrid l, G'.Comparable κm κp (ellOf d) → ∀ I,
      mlo ≤ G'.cellMass dp.c I ∧ G'.cellMass dp.c I ≤ mhi)
    (hform : ∀ G' : Spatial.CellGrid l, G'.Comparable κm κp (ellOf d) → ∀ f,
      b' * G'.form dp.c f ≤ dp.energy f ∧ dp.energy f ≤ B' * G'.form dp.c f)
    (hlow : ∀ f : Site l → ℝ, ∑ a, dp.c a * f a * ∑ b, dp.P a b * f b ≤
      1 / 24 * dp.sqNorm f + Cε * G.bnormSq dp.c f)
    (hfar : ∀ R, Rs ≤ R → ∀ f : Site l → ℝ, ∑ a, dp.c a * (∑ b,
      (if R ≤ Spatial.SpatialData.rho (ellOf d) a b then dp.P a b else 0) * f b) ^ 2 ≤
        w ^ 2 * dp.sqNorm f) :
    LegComp d (ellOf d) G κm κp mlo mhi b' B' Cε (fun _ => Rs) {w} := by
  subst hd
  have eLap : (Spatial.SpatialData.ofResp d).Lap = d.Lap := by
    have hc : ∀ a, d.mass a ≠ 0 := fun a => (hcp a).ne'
    ext a e
    simp only [Spatial.SpatialData.Lap, RespData.Lap, Spatial.SpatialData.ofResp]
    rw [Matrix.sub_apply, Matrix.sub_apply]
    congr 1
    simp only [of_apply, RespData.T0, RespData.D]
    by_cases hm0 : d.m = 0
    · simp [hm0]
    · field_simp [hc a, hc e, hm0]
  have erho : ∀ a b, Spatial.SpatialData.rho (ellOf d) a b = d.rho a b := fun a b => by
    rw [Spatial.SpatialData.rho, RespData.rho, ellOf, div_div_eq_mul_div, div_one]
  have eP : ∀ a b, (Spatial.SpatialData.ofResp d).P a b = d.P a b := fun a b => by
    simp only [Spatial.SpatialData.P, Spatial.SpatialData.ofResp, of_apply, RespData.P, mul_comm]
  refine ⟨fun G' hG' => ⟨hmass G' hG', fun f => ?_⟩, fun w' hw' => ?_⟩
  · have e : (Spatial.SpatialData.ofResp d).energy f = lapForm d f := by
      rw [Spatial.SpatialData.energy, eLap, lapForm]
    have h := hform G' hG' f
    rw [e] at h
    exact h
  rw [Finset.mem_singleton] at hw'
  subst hw'
  refine ⟨fun f => ?_, fun R hR f => ?_⟩
  · have e1 : G.bnormSq (Spatial.SpatialData.ofResp d).c f =
        ∑ I : Fin G.k₁ × Fin G.k₂, (∑ a ∈ Anderson2D.Probe.cellSet G I, d.mass a * |f a|) ^ 2 := by
      unfold Spatial.CellGrid.bnormSq Anderson2D.Probe.cellSet
      simp only [Finset.sum_filter]
      rfl
    have h := hlow f
    rw [e1] at h
    simp only [eP] at h
    exact h
  · have hR' := hfar R hR
    simp only [erho, eP] at hR'
    have hre := hR' (fun b => (f b).re)
    have him := hR' (fun b => (f b).im)
    have e1 : ∀ a, ‖(of (fun a b => ((if R ≤ d.rho a b then d.P a b else 0 : ℝ) : ℂ)) *ᵥ f) a‖ ^ 2 =
        (∑ b, (if R ≤ d.rho a b then d.P a b else 0) * (f b).re) ^ 2 +
          (∑ b, (if R ≤ d.rho a b then d.P a b else 0) * (f b).im) ^ 2 := fun a => by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [mulVec, dotProduct, of_apply, Complex.re_sum, Complex.im_sum,
        Complex.re_ofReal_mul, Complex.im_ofReal_mul]
      ring
    have e2 : ∀ a, ‖f a‖ ^ 2 = (f a).re ^ 2 + (f a).im ^ 2 := fun a => by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    simp only [e1, e2, mul_add, Finset.sum_add_distrib]
    simp only [Spatial.SpatialData.sqNorm, Spatial.SpatialData.ofResp] at hre him
    linarith

end OutgoingTools

/-- The comparisons with the original entrance at an outgoing trace (§9.2.2 [sc-B19-4], with the
jump hypotheses (6.2) at the returns): the cell masses in `[m'_lo, m'_hi]` and the
form bounds `b'𝒟 ≤ 𝓛 ≤ B'𝒟` on every comparable grid, and (9.7) [eq-A17-17-641] at accuracy
`1/24` with `C_ε` and, for each `w > 0`, `R_*(w)`, hold at the state after a return node `k`; the
constants depend only on the basic data of the original entrance and `d₀`. -/
theorem legs_outgoingComp (κm κp mlo mhi bin Bin J0 J60 d₀ : ℝ)
    (hκ : 0 < κm ∧ κm ≤ 1 / 4 ∧ 4 ≤ κp) (hm : 0 < mlo ∧ mlo ≤ mhi) (hb : 0 < bin ∧ bin ≤ Bin)
    (hd₀ : 0 < d₀) :
    ∃ mlo' mhi' b' B' : ℝ, 0 < mlo' ∧ mlo' ≤ mhi' ∧ 0 < b' ∧ b' ≤ B' ∧ ∃ Cε : ℝ, 0 < Cε ∧
    ∀ w : ℝ, 0 < w → ∃ Rs e₀ η₀ Λ₀ : ℝ, 1 ≤ Rs ∧ 0 < e₀ ∧ 0 < η₀ ∧ 0 < Λ₀ ∧
      ∀ (l : ℕ) [NeZero l] (T : Spatial.Track l) (m η Λ e : ℝ) (lam : ℕ → ℝ) (k : ℕ),
      T.Consistent → 0 < k → (∀ j < k, T.s j < T.s (j + 1)) →
      (∀ j < k, T.s (j + 1) - T.s j ≤ 1) →
      T.BasicHyp m κm κp mlo mhi bin Bin J0 J60 k → 0 ≤ η → η ≤ η₀ → T.MassDrift η k →
      0 ≤ Λ → Λ ≤ Λ₀ → T.Returns m κm κp d₀ Λ lam k → 0 ≤ e → e ≤ e₀ → T.CompareHyp e k →
      k ∈ T.ret → ∀ d : RespData l, Spatial.SpatialData.ofResp d = T.dat k → 0 < d.h →
        ellOf d = Spatial.ellAt m (T.s k) → ∀ G : Spatial.CellGrid l,
          G.Comparable κm κp (ellOf d) →
          LegComp d (ellOf d) G κm κp mlo' mhi' b' B' Cε (fun _ => Rs) {w} := by
  have hκm : 0 < κm := hκ.1
  have hκ1 : κm ≤ 1 := by linarith only [hκ.2.1]
  have hκp : 4 ≤ κp := hκ.2.2
  have hmlo : 0 < mlo := hm.1
  have hmhi : 0 < mhi := hm.1.trans_le hm.2
  have hsm : 0 < Real.sqrt mlo := Real.sqrt_pos.2 hmlo
  obtain ⟨b, B, ηF, ΛF, hb0, hB0, hηF, hΛF, hFE⟩ :=
    Spatial.spatial_formEquiv κm κp mlo mhi bin Bin J0 J60 d₀ hκ hm hb hd₀
  obtain ⟨CJ, hCJ, hJF⟩ := Spatial.spatial_jumpForm mlo hmlo
  obtain ⟨CG, hCG, hCGr⟩ :=
    Spatial.spatial_changeGrid κm κp mlo mhi ⟨hκm, by linarith only [hκ1, hκp]⟩ hm
  obtain ⟨C1, e1, η1, Λ1, hC1, he1, hη1, hΛ1, hLM1⟩ :=
    Spatial.spatial_lowMode κm κp mlo mhi bin Bin J0 J60 d₀ (1 / 108) hκ hm hb hd₀
      (by norm_num)
  obtain ⟨M1, hM1⟩ : ∃ M1 : ℝ, M1 = 27 / (2 * Real.sqrt mlo) +
      (2 * C1 * (((⌊κp / κm⌋₊ + 2) ^ 2 : ℕ) : ℝ) * (2 + 2 * mhi / mlo) + CG) := ⟨_, rfl⟩
  have hM10 : 0 < M1 := by rw [hM1]; positivity
  obtain ⟨b', hb'⟩ : ∃ b' : ℝ, b' = b / (2 * CG) := ⟨_, rfl⟩
  obtain ⟨B', hB'⟩ : ∃ B' : ℝ, B' = max b' ((B * (1 + CJ) + 1) * CG) := ⟨_, rfl⟩
  have hb'0 : 0 < b' := by rw [hb']; positivity
  have hbB : b' ≤ B' := by rw [hB']; exact le_max_left _ _
  have hB'0 : 0 < B' := hb'0.trans_le hbB
  refine ⟨mlo, mhi, b', B', hmlo, hm.2, hb'0, hbB, 2 * C1, by positivity, fun w hw => ?_⟩
  obtain ⟨ξw, hξw⟩ : ∃ ξw : ℝ, ξw = min (1 / 108) (w / 36) := ⟨_, rfl⟩
  have hξw0 : 0 < ξw := by rw [hξw]; exact lt_min (by norm_num) (by positivity)
  have hξww : ξw ≤ w / 36 := by rw [hξw]; exact min_le_right _ _
  obtain ⟨Cw, ew, ηw, Λw, hCw, hew, hηw, hΛw, hLMw⟩ :=
    Spatial.spatial_lowMode κm κp mlo mhi bin Bin J0 J60 d₀ ξw hκ hm hb hd₀ hξw0
  obtain ⟨Mw, hMw⟩ : ∃ Mw : ℝ, Mw = 27 / (2 * Real.sqrt mlo) +
      (2 * Cw * (((⌊κp / κm⌋₊ + 2) ^ 2 : ℕ) : ℝ) * (2 + 2 * mhi / mlo) + CG) := ⟨_, rfl⟩
  have hMw0 : 0 < Mw := by rw [hMw]; positivity
  obtain ⟨lw, hlw⟩ : ∃ lw : ℝ, lw = w / (8 * (2 * Cw + 1)) := ⟨_, rfl⟩
  have hlw0 : 0 < lw := by rw [hlw]; positivity
  obtain ⟨Cgeo, hCgeo⟩ : ∃ Cgeo : ℝ, Cgeo = (mhi + (4 * κp + 1) ^ 2 / κm ^ 2) *
      (3776 * κp ^ 2) / (κm ^ 2 * Real.log 2 ^ 2) := ⟨_, rfl⟩
  have hCgeo0 : 0 ≤ Cgeo := by rw [hCgeo]; positivity
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = ⌈128 * B' * Cgeo / (lw * w ^ 2)⌉₊ + 1 := ⟨_, rfl⟩
  have hN0 : 0 < N := by omega
  have hNb : 128 * B' * Cgeo ≤ N * (lw * w ^ 2) := by
    have h1 := Nat.le_ceil (128 * B' * Cgeo / (lw * w ^ 2))
    have h2 : (⌈128 * B' * Cgeo / (lw * w ^ 2)⌉₊ : ℝ) ≤ N := by rw [hN]; push_cast; linarith
    rw [div_le_iff₀ (by positivity)] at h1
    nlinarith [mul_pos hlw0 (pow_pos hw 2)]
  obtain ⟨ΛJ, hΛJ⟩ : ∃ ΛJ : ℝ, ΛJ = min 1 (min (Real.sqrt mlo / 2) (min (b / (2 * (b * CJ + 1)))
      (min (1 / (48 * M1)) (w / (16 * Mw))))) := ⟨_, rfl⟩
  have hΛJ0 : 0 < ΛJ := by
    rw [hΛJ]
    exact lt_min one_pos (lt_min (by positivity) (lt_min (by positivity)
      (lt_min (by positivity) (by positivity))))
  refine ⟨κp * (1 + 4 * 2 ^ N), min (1 / 2) (min e1 ew), min ηF (min η1 ηw),
    min ΛJ (min ΛF (min Λ1 Λw)), ?_, lt_min (by norm_num) (lt_min he1 hew),
    lt_min hηF (lt_min hη1 hηw), lt_min hΛJ0 (lt_min hΛF (lt_min hΛ1 hΛw)), ?_⟩
  · have h1 : (1 : ℝ) ≤ 1 + 4 * 2 ^ N := by
      have : (0 : ℝ) ≤ 4 * 2 ^ N := by positivity
      linarith
    nlinarith
  intro l _ T m η Λ e lam k hT hk hs hmesh hB hη0 hη hmd hΛ0 hΛ hR he0 he hcmp hkret d hd hh
    hell G hG
  -- the thresholds
  have hηF' : η ≤ ηF := hη.trans (min_le_left _ _)
  have hη1' : η ≤ η1 := hη.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hηw' : η ≤ ηw := hη.trans ((min_le_right _ _).trans (min_le_right _ _))
  have he12 : e ≤ 1 / 2 := he.trans (min_le_left _ _)
  have he1' : e ≤ e1 := he.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hew' : e ≤ ew := he.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hΛJ' : Λ ≤ ΛJ := hΛ.trans (min_le_left _ _)
  have hΛF' : Λ ≤ ΛF := hΛ.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hΛ1' : Λ ≤ Λ1 :=
    hΛ.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hΛw' : Λ ≤ Λw :=
    hΛ.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  -- the window and the return at `k`
  have hℓ2 := outComp_window T hs hB
  have hℓl : Spatial.ellAt m (T.s k) ≤ l := hB.2.2.2.1
  obtain ⟨hGk, hRH, hlk0, hlkΛ⟩ := outComp_ret T hR hkret hk
  have hlkJ : lam k ≤ ΛJ := hlkΛ.trans hΛJ'
  rw [hΛJ] at hlkJ
  have hlk1 : lam k ≤ 1 := hlkJ.trans (min_le_left _ _)
  have hlk2 : lam k ≤ Real.sqrt mlo / 2 :=
    hlkJ.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hlkb : lam k ≤ b / (2 * (b * CJ + 1)) :=
    hlkJ.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hlkM1 : lam k ≤ 1 / (48 * M1) := hlkJ.trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hlkMw : lam k ≤ w / (16 * Mw) := hlkJ.trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  have hl : lam k * (2 * (b * CJ + 1)) ≤ b := by
    rw [le_div_iff₀ (by positivity)] at hlkb
    exact hlkb
  -- the data at the two traces of the return
  have hMp : (T.dat k).IsMarkov := (hB.1 k le_rfl).1
  have hMm : (T.pre k).IsMarkov := (hB.1 k le_rfl).2
  have hmass : ∀ G' : Spatial.CellGrid l, G'.Comparable κm κp (Spatial.ellAt m (T.s k)) → ∀ I,
      mlo ≤ G'.cellMass (T.dat k).c I ∧ G'.cellMass (T.dat k).c I ≤ mhi ∧
        mlo ≤ G'.cellMass (T.pre k).c I ∧ G'.cellMass (T.pre k).c I ≤ mhi :=
    fun G' hG' I => hB.2.1 k le_rfl G' hG' I
  have hFE' := hFE l T m η Λ e lam k hT hk hs hmesh hB hη0 (Or.inl hηF') hmd hΛ0 hΛF' hR he0
    he12 hcmp
  have hL1 := hLM1 l T m η Λ e lam k hT hk hs hmesh hB hη0 hη1' hmd hΛ0 hΛ1' hR he0 he1' hcmp
  have hLw := hLMw l T m η Λ e lam k hT hk hs hmesh hB hη0 hηw' hmd hΛ0 hΛw' hR he0 hew' hcmp
  have hCGr' := fun (G₁ G₂ : Spatial.CellGrid l)
      (h₁ : G₁.Comparable κm κp (Spatial.ellAt m (T.s k)))
      (h₂ : G₂.Comparable κm κp (Spatial.ellAt m (T.s k))) (f : Site l → ℝ) =>
    hCGr l (T.dat k).c (Spatial.ellAt m (T.s k)) G₁ G₂ hMp.1 (by linarith only [hℓ2]) h₁ h₂
      (fun I => ⟨(hmass G₁ h₁ I).1, (hmass G₁ h₁ I).2.1⟩)
      (fun I => ⟨(hmass G₂ h₂ I).1, (hmass G₂ h₂ I).2.1⟩) f
  -- the form bounds at the outgoing trace on every comparable grid
  have hformB : ∀ G' : Spatial.CellGrid l, G'.Comparable κm κp (Spatial.ellAt m (T.s k)) →
      ∀ f, b' * G'.form (T.dat k).c f ≤ (T.dat k).energy f ∧
        (T.dat k).energy f ≤ B' * G'.form (T.dat k).c f := by
    intro G' hG' f
    have h := outComp_form (T.pre k) (T.dat k) (T.grid k) hb0 hB0 hCJ hCG hlk1 hl hMp.1 hGk
      hRH.2 (fun f => hJF l (T.grid k) κm κp _ (T.pre k).c (T.dat k).c (lam k) hGk hMm.1 hMp.1
        (fun I => (hmass _ hGk I).2.2.1) hlk0 hlk1 hRH.1 f) (hFE' _ hGk)
      (fun G₁ G₂ h₁ h₂ f => (hCGr' G₁ G₂ h₁ h₂ f).1) G' hG' f
    have hD0 : 0 ≤ G'.form (T.dat k).c f := outComp_form_nonneg G' _ f fun a => (hMp.1 a).le
    have hBB : (B * (1 + CJ) + 1) * CG * G'.form (T.dat k).c f ≤ B' * G'.form (T.dat k).c f :=
      mul_le_mul_of_nonneg_right (by rw [hB']; exact le_max_right _ _) hD0
    rw [hb']
    exact ⟨h.1, h.2.trans hBB⟩
  -- the low mode at the outgoing trace
  have hlowG := fun (G' : Spatial.CellGrid l)
      (hG' : G'.Comparable κm κp (Spatial.ellAt m (T.s k))) (ξ Cξ : ℝ) (hξ : 0 ≤ ξ)
      (hCξ : 0 ≤ Cξ) => outComp_lowG (T.pre k) (T.dat k) (T.grid k) G' (ξ := ξ) (Cξ := Cξ) hκm
    (by linarith only [hℓ2]) hmlo hmhi.le hξ hCξ hlk0 hlk1 hlk2 hMm.1 hMp.1 hGk hG'
    (fun I => ⟨(hmass _ hGk I).1, (hmass _ hGk I).2.2.2⟩) hRH.1 hRH.2
    (fun f => (hCGr' _ _ hGk hGk f).2.2)
  rw [hell] at hG
  -- (9.7) at accuracy `1/24`
  have hlow1 : ∀ f : Site l → ℝ, ∑ a, (T.dat k).c a * f a * ∑ b, (T.dat k).P a b * f b ≤
      1 / 24 * (T.dat k).sqNorm f + 2 * C1 * G.bnormSq (T.dat k).c f := by
    intro f
    have h := hlowG G hG (1 / 108) C1 (by norm_num) hC1.le (hL1 G hG) f
    rw [← hM1] at h
    have hcoef : 9 / 4 * (1 / 108 : ℝ) + lam k * M1 ≤ 1 / 24 := by
      have : lam k * M1 ≤ 1 / 48 := by
        rw [le_div_iff₀ (by positivity)] at hlkM1
        linarith only [hlkM1]
      linarith only [this]
    have hN := Spatial.compact_sqNorm_nonneg (T.dat k) hMp.1 f
    linarith only [h, mul_le_mul_of_nonneg_right hcoef hN]
  -- (9.7), the far cut at `w`
  have hfar : ∀ R, κp * (1 + 4 * 2 ^ N) ≤ R → ∀ f : Site l → ℝ,
      ∑ a, (T.dat k).c a * (∑ b, (if R ≤ Spatial.SpatialData.rho (Spatial.ellAt m (T.s k)) a b
        then (T.dat k).P a b else 0) * f b) ^ 2 ≤ w ^ 2 * (T.dat k).sqNorm f := by
    intro R hRR f
    have hlow : ∀ g : Site l → ℝ, ∑ a, (T.dat k).c a * g a * ∑ b, (T.dat k).P a b * g b ≤
        w / 8 * (T.dat k).sqNorm g + 2 * Cw * G.bnormSq (T.dat k).c g := by
      intro g
      have h := hlowG G hG ξw Cw hξw0.le hCw.le (hLw G hG) g
      rw [← hMw] at h
      have hcoef : 9 / 4 * ξw + lam k * Mw ≤ w / 8 := by
        have h1 : lam k * Mw ≤ w / 16 := by
          rw [le_div_iff₀ (by positivity)] at hlkMw
          linarith only [hlkMw]
        linarith only [h1, hξww]
      have hN := Spatial.compact_sqNorm_nonneg (T.dat k) hMp.1 g
      linarith only [h, mul_le_mul_of_nonneg_right hcoef hN]
    have hinc := fun I => Spatial.farCut_incident (T.dat k) hMp G hG hκm hκ1
      (by linarith only [hℓ2]) hℓl (fun I => (hmass G hG I).2.1)
      (fun g => (hformB G hG g).2) hB'0.le hN0 hRR I
    rw [← hCgeo] at hinc
    refine Spatial.farCut_core (T.dat k) hMp G _ R hlw0 (by positivity) (by positivity) hinc
      hlow ?_ ?_ hw.le f
    · have hNr : (0 : ℝ) < N := by exact_mod_cast hN0
      rw [mul_div_assoc', div_le_iff₀ hNr]
      nlinarith only [hNb]
    · have : 2 * (2 * Cw) * lw ≤ w / 4 := by
        rw [hlw, mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith only [hw, hCw]
      linarith only [this, hw]
  exact outComp_legComp d (T.dat k) hd hMp.1 G
    (fun G' hG' I => by
      rw [hell] at hG'
      exact ⟨(hmass G' hG' I).1, (hmass G' hG' I).2.1⟩)
    (fun G' hG' f => by
      rw [hell] at hG'
      exact hformB G' hG' f)
    hlow1 (by rw [hell]; exact hfar)

end Anderson2D.Unif
