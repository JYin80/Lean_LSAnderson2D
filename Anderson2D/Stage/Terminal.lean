module

public import Anderson2D.Stage.UnitFrame
public import Anderson2D.Stage.TerminalStep
public import Anderson2D.Stage.SmoothWindow
public import Anderson2D.Stage.CentralFrame

/-!
# Terminal mixed bounds

The step unit of the second part of §14.9 of Proposition 8 [wa:prop], (14.20) [wa:detect] and
(14.21) [wa:sum].
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Warm Anderson2D.CommonJump

noncomputable section

namespace Anderson2D.Stage

/-- L4-b2, §14.9 second part, (14.20) [wa:detect], (14.21) [wa:sum], over a frame: `∃ C'_{v'}` after
`k, δ₁, B'₀`; at the final window time the third line of (14.3) [wa:spatial] and the second line of
(14.4) [wa:terminal] for `v' ≤ M_o`. The common rate `a_*` is at most the rate `δ₁^b` of the
exponential pair weight and at most the join rate `a_endκ_w/(1600A_b)` (§14.7, end). -/
def L4b2StmtF' (U : UnitFrame) : Prop :=
  ∀ t2 : Tier2, t2.OK → ∀ Ab : ℝ, 1 ≤ Ab →
  ∀ (K₀ : ℝ) (Cm : ℕ → ℝ) (kP : ℕ → ℕ) (δ₁ B0' : ℕ → ℝ), 0 < K₀ →
  ∃ Cv : ℕ → ℝ, (∀ v, 0 < Cv v) ∧
  ∀ t4 : Tier4, t4.OK → t4.K₀ = K₀ → t4.Cm = Cm → t4.kP = kP → t4.δ₁ = δ₁ → t4.B0' = B0' →
    t4.Cv = Cv →
  ∀ (Mo : ℕ) (B₀ DS aρ CF Cc : ℝ), Step5 B₀ DS aρ CF Cc → ∀ t6 : Tier6, t6.OK →
  t6.aS ≤ t6.δE ^ t6.bS → t6.aS ≤ t6.aEnd * kwExp / (1600 * Ab) →
  UnitTailF U Ab B₀ DS aρ CF Cc Mo t2 t4 t6
    (fun _ _ _ _ t4 t6 t8 c _ Mo _ _ d s => 60 * c.Λ ≤ s →
      SpatialEnd d t6.aS t6.bS 1 t8.C ∧ ∀ v' : ℕ, v' ≤ Mo → TerminalEnd d v' (t4.Cv v'))
    (fun _ _ _ _ t4 t6 t8 c _ Mo _ _ d s => 60 * c.Λ ≤ s →
      SpatialEnd d t6.aS t6.bS 1 t8.C ∧ ∀ v' : ℕ, v' ≤ Mo → TerminalEnd d v' (t4.Cv v'))

variable {l : ℕ} [NeZero l]

/-! ### The ramp and the cap at the end of the last stage -/

/-- At the end of a stage, up to a time `η`, the ramp `ζ` is at least `1/2` and its distance from
one costs at most `δ^b` in the exponent of the pair weight over distances at most `R`. -/
theorem terminal_ramp {ζm L₀ η R sF s δ b : ℝ} (hζ : 0 < ζm) (hL : 16 * Real.log (1 / ζm) ≤ L₀)
    (hη0 : 0 ≤ η) (hη : η ≤ 1 / 2) (hηR : η * R ≤ 1) (hs : L₀ - η ≤ s - sF) (hb : 0 < b)
    (hb1 : b ≤ 1) (hδ : 0 < δ) :
    1 / 2 ≤ zetaRamp ζm sF s ∧ ∀ r : ℝ, 0 ≤ r → r ≤ R →
      (δ * r) ^ b ≤ (δ * zetaRamp ζm sF s * r) ^ b + δ ^ b := by
  set ζ := zetaRamp ζm sF s with hζdef
  have h1 : 1 - η ≤ ζ := by
    refine le_min (by linarith) ?_
    have h2 : (1 : ℝ) ≤ ζm * Real.exp (L₀ / 16) := by
      calc (1 : ℝ) = ζm * Real.exp (Real.log (1 / ζm)) := by
            rw [Real.exp_log (by positivity)]
            field_simp
        _ ≤ ζm * Real.exp (L₀ / 16) := by
            refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hζ.le
            linarith
    have h3 : Real.exp (L₀ / 16) * Real.exp (-(η / 16)) ≤ Real.exp ((s - sF) / 16) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.2 (by linarith)
    have h4 : 1 - η / 16 ≤ Real.exp (-(η / 16)) := by
      linarith [Real.add_one_le_exp (-(η / 16))]
    calc 1 - η ≤ 1 * (1 - η / 16) := by linarith
      _ ≤ ζm * Real.exp (L₀ / 16) * Real.exp (-(η / 16)) :=
          mul_le_mul h2 h4 (by linarith) (by positivity)
      _ = ζm * (Real.exp (L₀ / 16) * Real.exp (-(η / 16))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h3 hζ.le
  have hζ0 : 0 < ζ := by linarith
  have hζ1 : ζ ≤ 1 := min_le_left _ _
  refine ⟨by linarith, fun r hr hrR => ?_⟩
  have h5 : ζ ≤ ζ ^ b := Real.self_le_rpow_of_le_one hζ0.le hζ1 hb1
  have hrb : 0 ≤ r ^ b := Real.rpow_nonneg hr _
  have h6 : r ^ b ≤ ζ ^ b * r ^ b + 1 := by
    have h7 : η * r ^ b ≤ 1 := by
      rcases le_or_gt r 1 with h | h
      · have := Real.rpow_le_one hr h hb.le
        nlinarith
      · have h8 : r ^ b ≤ r := Real.rpow_le_self_of_one_le h.le hb1
        nlinarith
    nlinarith
  have hδb : 0 ≤ δ ^ b := Real.rpow_nonneg hδ.le _
  rw [Real.mul_rpow hδ.le hr, Real.mul_rpow (by positivity) hr, Real.mul_rpow hδ.le hζ0.le]
  nlinarith [mul_le_mul_of_nonneg_left h6 hδb]

/-- At the end of a stage, up to a time `η ≤ 1`, the terminal cap `A₀` of §14.9 is at most
`2(B'₀ + 1)` once its decaying term is at most one. -/
theorem terminal_cap {B K sF j s L₀ η : ℝ} (hB : 0 ≤ B) (hK0 : 0 ≤ K)
    (hL : 2000 * Real.log 16 ≤ L₀) (hη : η ≤ 1) (hs : L₀ - η ≤ s - sF)
    (hK : K ^ (0.17 : ℝ) * Real.exp (-(0.009 * (s - j))) ≤ 1) :
    0 ≤ pairCap B K sF j s ∧ pairCap B K sF j s ≤ 2 * (B + 1) := by
  have h0 : 0 ≤ K ^ (0.17 : ℝ) * Real.exp (-(0.009 * (s - j))) :=
    mul_nonneg (Real.rpow_nonneg hK0 _) (Real.exp_pos _).le
  have h1 : max 1 (16 * Real.exp (-(0.0005 * (s - sF)))) ≤ 2 := by
    refine max_le (by norm_num) ?_
    have h2 : Real.exp (-(0.0005 * (s - sF))) ≤ Real.exp (-Real.log 16) * Real.exp 0.0005 := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.2 (by linarith)
    have h3 : Real.exp (-Real.log 16) = 1 / 16 := by
      rw [Real.exp_neg, Real.exp_log (by norm_num)]
      norm_num
    have h4 : Real.exp (0.0005 : ℝ) ≤ 2 := by
      have h5 : Real.exp (0.0005 : ℝ) ≤ Real.exp (Real.log 2) :=
        Real.exp_le_exp.2 (by linarith [Real.log_two_gt_d9])
      rwa [Real.exp_log (by norm_num)] at h5
    rw [h3] at h2
    linarith
  have h6 : (1 : ℝ) ≤ max 1 (16 * Real.exp (-(0.0005 * (s - sF)))) := le_max_left _ _
  unfold pairCap
  exact ⟨by positivity, mul_le_mul h1 (by linarith) (by positivity) (by norm_num)⟩

/-! ### The constants and the bounds at the last state before the final time -/

/-- The bound of the exponentially weighted norm at the last state, a function of `a_*, b` and of
the parameters `k, δ₁, B'₀` of the exponential pair weight. -/
def terminal_SE (t : Tier6) : ℝ :=
  12 * Real.exp (2 * t.aS + t.δE ^ t.bS) *
    ((2 * (t.BE + 1)) ^ 2 + (2 * (t.BE + 1)) ^ (2.2 : ℝ) / (t.δE / 2) ^ t.kE)

/-- The bound of the polynomially weighted norm of order `v'` at the last state, a function of
`v'` and of the parameters `k, δ₁, B'₀` of the polynomial pair weight. -/
def terminal_SP (k : ℕ) (δ₁ B : ℝ) (v : ℕ) : ℝ :=
  12 * 3 ^ v * ((2 * (B + 1)) ^ 2 + (2 * (B + 1)) ^ (2.2 : ℝ) / δ₁ ^ k)

/-- The bound `terminal_SE` is nonnegative. -/
theorem terminal_SE_nonneg {t : Tier6} (hδ : 0 < t.δE) (hB : 0 ≤ t.BE) : 0 ≤ terminal_SE t := by
  unfold terminal_SE
  positivity

/-- The weighted mixed bounds at the last state of the last stage from the pair lines (14.18)
[wa:pair]: the exponential weight at the rate `a_* ≤ δ₁^b`, the polynomial weights and the global
norm. -/
theorem terminal_base {d : RespData l} (hc : ∀ x, 0 < d.mass x) (hh : 0 < d.h) (hh1 : d.h ≤ 1)
    (hl : 1 / Real.sqrt d.h ≤ l) {t4 : Tier4} {t6 : Tier6} (h4 : t4.OK) (h6 : t6.OK)
    (haδ : t6.aS ≤ t6.δE ^ t6.bS) {Mo : ℕ} {K sF j s L₀ η : ℝ} (hK0 : 0 ≤ K)
    (hL : t6.L₀s ≤ L₀) (hη0 : 0 ≤ η) (hη : η ≤ 1 / 2) (hηl : η * l ≤ 1) (hs : L₀ - η ≤ s - sF)
    (hK : K ^ (0.17 : ℝ) * Real.exp (-(0.009 * (s - j))) ≤ 1)
    (hE : PairLine d (pairWeightE t6.δE (zetaRamp t6.ζm sF s) t6.bS t6.kE) (pairCap t6.BE K sF j s))
    (hP : ∀ v ≤ Mo, PairLine d (pairWeightP (t4.δ₁ v) (t4.kP v)) (pairCap (t4.B0' v) K sF j s)) :
    (∀ (x₀ : Site l) (a b : ℕ), (a : ℝ) ≤ 1 / Real.sqrt d.h → (b : ℝ) ≤ 1 / Real.sqrt d.h →
      MixLe d.mass (diagonal (fun x => ((Real.exp (t6.aS *
        rhoSet d x (rect x₀ a b) ^ t6.bS) : ℝ) : ℂ)) * d.C * restr (rect x₀ a b))
        (terminal_SE t6)) ∧
    (∀ v ≤ Mo, ∀ (x₀ : Site l) (a b : ℕ), (a : ℝ) ≤ 1 / Real.sqrt d.h →
      (b : ℝ) ≤ 1 / Real.sqrt d.h →
      MixLe d.mass (diagonal (fun x => (((1 + rhoSet d x (rect x₀ a b)) ^ v : ℝ) : ℂ)) *
        d.C * restr (rect x₀ a b)) (terminal_SP (t4.kP v) (t4.δ₁ v) (t4.B0' v) v)) ∧
    ∀ v ≤ Mo, MixLe d.mass d.C (terminal_SP (t4.kP v) (t4.δ₁ v) (t4.B0' v) v) := by
  obtain ⟨haS, -, hbS, hb1, -, -, -, hζ, -, -, -, -, -, hL1, hL2, hkE, hδE, hBE⟩ := h6
  obtain ⟨hr1, hr2⟩ := terminal_ramp (R := (l : ℝ)) (δ := t6.δE) hζ (hL1.trans hL) hη0 hη hηl hs
    hbS hb1.le hδE
  have hcap : ∀ B : ℝ, 1 ≤ B → 0 ≤ pairCap B K sF j s ∧ pairCap B K sF j s ≤ 2 * (B + 1) :=
    fun B hB => terminal_cap (by linarith) hK0 (hL2.trans hL) (by linarith) hs hK
  refine ⟨fun x₀ a b ha hb => ?_, fun v hv x₀ a b ha hb => ?_, fun v hv => ?_⟩
  · exact terminalCells_exp d hc hh hh1 hl (hcap _ hBE).1 (hcap _ hBE).2 hδE (by omega) hr1 haS.le
      hbS hb1.le haδ hr2 hE x₀ a b ha hb
  · obtain ⟨-, hk, hδ, hB⟩ := h4.2.2.2 v
    exact terminalCells_poly d hc hh hh1 hl (hcap _ hB).1 (hcap _ hB).2 hδ (by omega) (hP v hv)
      x₀ a b ha hb
  · obtain ⟨-, hk, hδ, hB⟩ := h4.2.2.2 v
    refine terminalCells_mix_mono hc (hP v hv).1 ?_
    have h1 := pow_le_pow_left₀ (hcap _ hB).1 (hcap _ hB).2 2
    have h3 : (1 : ℝ) ≤ 3 ^ v := one_le_pow₀ (by norm_num)
    have h5 : 0 ≤ (2 * (t4.B0' v + 1)) ^ (2.2 : ℝ) / t4.δ₁ v ^ t4.kP v := by positivity
    have h7 : 0 ≤ (2 * (t4.B0' v + 1)) ^ 2 := sq_nonneg _
    unfold terminal_SP
    calc pairCap (t4.B0' v) K sF j s ^ 2 ≤ 1 * ((2 * (t4.B0' v + 1)) ^ 2 +
          (2 * (t4.B0' v + 1)) ^ (2.2 : ℝ) / t4.δ₁ v ^ t4.kP v) := by linarith
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by linarith)

/-! ### The last join -/

omit [NeZero l] in
/-- The fields of the continued state after a join. -/
private theorem tl_jump [NeZero l] (d : RespData l) (ℰ : Matrix (Site l) (Site l) ℝ) {t : ℝ}
    (h : JumpOk d ℰ t) : (jumpState d ℰ t).m = d.m ∧ (jumpState d ℰ t).β = d.β ∧
      ∀ x, |(jumpState d ℰ t).y x - d.y x| ≤ |d.y x| * t := by
  unfold jumpState
  rw [dite_eq_left h]
  refine ⟨rfl, rfl, fun x => ?_⟩
  change |(d.ν x + (d.y x : ℂ) * h.exists.choose x).im - d.y x| ≤ _
  have e : (d.ν x + (d.y x : ℂ) * h.exists.choose x).im - d.y x =
      d.y x * (h.exists.choose x).im := by
    rw [Complex.add_im, Complex.im_ofReal_mul]
    change d.y x + _ - _ = _
    ring
  rw [e, abs_mul]
  exact mul_le_mul_of_nonneg_left ((Complex.abs_im_le_norm _).trans (h.exists.choose_spec.1 x))
    (abs_nonneg _)

/-- The last correction keeps the terminal mixed bounds by (15.5) [co:weighted] (§14.9, end):
from the bounds at the state before the last join to the two lines after it. -/
theorem terminal_join {d : RespData l} (hβ : 0 < d.β) (hm : 0 < d.m) (hh1 : d.h ≤ 1)
    (hy : ∀ x, |d.y x - 1| ≤ 1 / 2) (ℰ : Matrix (Site l) (Site l) ℝ) {t ξ A aS bS SE Cp : ℝ}
    (hj : JumpOk d ℰ t) (ht : t ≤ 1 / 2)
    (hW : JumpWeighted' d.mass d (jumpState d ℰ t) ξ A aS bS 1) {Mo : ℕ} {SP : ℕ → ℝ}
    (haS : 0 ≤ aS) (hbS : 0 < bS) (hSE : 0 ≤ SE)
    (hE : ∀ (x₀ : Site l) (a b : ℕ), (a : ℝ) ≤ 1 / Real.sqrt d.h → (b : ℝ) ≤ 1 / Real.sqrt d.h →
      MixLe d.mass (diagonal (fun x => ((Real.exp (aS * rhoSet d x (rect x₀ a b) ^ bS) : ℝ) : ℂ)) *
        d.C * restr (rect x₀ a b)) SE)
    (hP : ∀ v ≤ Mo, ∀ (x₀ : Site l) (a b : ℕ), (a : ℝ) ≤ 1 / Real.sqrt d.h →
      (b : ℝ) ≤ 1 / Real.sqrt d.h →
      MixLe d.mass (diagonal (fun x => (((1 + rhoSet d x (rect x₀ a b)) ^ v : ℝ) : ℂ)) *
        d.C * restr (rect x₀ a b)) (SP v))
    (hM : ∀ v ≤ Mo, MixLe d.mass d.C (SP v)) (hCp0 : 0 ≤ Cp)
    (hCp : ∀ v ≤ Mo, ∀ r : ℝ, 0 ≤ r → (1 + r) ^ v ≤ Cp * Real.exp (aS * r ^ bS))
    (hξ : (1 + Cp) * (ξ * A ^ 2) ≤ 1) :
    SpatialEnd (jumpState d ℰ t) aS bS 1 (8 * (4 * SE + 1)) ∧
      ∀ v ≤ Mo, TerminalEnd (jumpState d ℰ t) v (8 * (4 * SP v + 1)) := by
  obtain ⟨e1, e2, e3⟩ := tl_jump d ℰ hj
  set d' := jumpState d ℰ t with hd'
  have hh : 0 < d.h := div_pos hβ hm
  have hhh : d'.h = d.h := by unfold RespData.h; rw [e1, e2]
  have hy1 : ∀ x, 1 / 2 ≤ d.y x := fun x => by linarith [(abs_le.1 (hy x)).1]
  have hy2 : ∀ x, d.y x / 2 ≤ d'.y x := fun x => by
    have h1 := (abs_le.1 (e3 x)).1
    rw [abs_of_pos (by linarith [hy1 x])] at h1
    nlinarith [hy1 x]
  have hc : ∀ x, 0 < d.mass x := fun x => mul_pos hh (pow_pos (by linarith [hy1 x]) 2)
  have hc' : ∀ x, 0 < d'.mass x := fun x =>
    mul_pos (hhh ▸ hh) (pow_pos (by linarith [hy1 x, hy2 x]) 2)
  have hcc : ∀ x, d.mass x ≤ 4 * d'.mass x := fun x => by
    unfold RespData.mass
    rw [hhh]
    have h2 : (d.y x / 2) ^ 2 ≤ d'.y x ^ 2 := pow_le_pow_left₀ (by linarith [hy1 x]) (hy2 x) 2
    nlinarith [mul_le_mul_of_nonneg_left h2 hh.le]
  obtain ⟨-, -, t₁, t₂, hts, hM1, hM2⟩ := hW
  have ht1 := terminalCells_mix_nonneg hc hM1
  have ht2 := terminalCells_mix_nonneg hc (hM2 {0} (Finset.singleton_nonempty 0))
  have hell1 : 1 ≤ 1 / Real.sqrt d.h := by
    rw [le_div_iff₀ (Real.sqrt_pos.2 hh), one_mul]
    exact Real.sqrt_le_one.2 hh1
  have hξ1 : ξ * A ^ 2 ≤ 1 := by nlinarith
  have hρ : ∀ x I, rhoSet d' x I = rhoSet d x I := fun x I => by
    unfold rhoSet RespData.rho
    rw [hhh]
  refine terminalStep_finish (t := t₂) hc hc' hcc (X := d'.C) (fun _ => 1) (fun _ => zero_le_one)
    (fun _ => one_le_two) (by simp) hell1 hhh.le (by rw [hhh]; linarith) haS hbS hSE hE hP hM
    (terminalCells_mix_mono hc hM1 (by linarith)) (fun x₀ a b hne _ _ => ?_) hCp0 hCp (by linarith)
    (by nlinarith)
  have h := hM2 _ hne
  simp only [setWeight, div_one] at h
  simp only [hρ]
  exact h

/-! ### The scales at the end of the window -/

/-- The scales at a time `0 ≤ s ≤ 60Λ`: `h ≤ 1`, `ℓ ≤ l`, and the masses and `β̂` are polynomially
bounded below. -/
theorem terminal_scale (H0 : Matrix (Site l) (Site l) ℂ) (E : ℝ) {𝔪 Y s c₀ : ℝ} (Z : Site l → ℝ)
    (ν : Site l → ℂ) (h𝔪 : 1 ≤ 𝔪) (hY3 : Y ^ 3 ≤ 𝔪 ^ 2) (hc₀ : 0 < c₀) (hcY : c₀ ≤ Y)
    (hc : 4 / c₀ ^ 3 ≤ 𝔪) (hs0 : 0 ≤ s) (hs : s ≤ 60 * Real.log 𝔪) (hl : 𝔪 ^ 64 ≤ (l : ℝ) ^ 2) :
    0 < (baseData H0 E (1 / 𝔪) Y (Z, s) ν).h ∧ (baseData H0 E (1 / 𝔪) Y (Z, s) ν).h ≤ 1 ∧
      1 / Real.sqrt (baseData H0 E (1 / 𝔪) Y (Z, s) ν).h ≤ l ∧
      1 / remVar (1 / 𝔪) s ≤ (l : ℝ) ^ 2 ∧
      ∀ x, |(baseData H0 E (1 / 𝔪) Y (Z, s) ν).y x - 1| ≤ 1 / 2 →
        0 < (baseData H0 E (1 / 𝔪) Y (Z, s) ν).mass x ∧
        ((baseData H0 E (1 / 𝔪) Y (Z, s) ν).mass x)⁻¹ ≤ ((l : ℝ) ^ 2) ^ 2 := by
  set d := baseData H0 E (1 / 𝔪) Y (Z, s) ν with hd
  have h𝔪0 : 0 < 𝔪 := by linarith
  have hY : 0 < Y := hc₀.trans_le hcY
  have hexp : Real.exp s ≤ 𝔪 ^ 60 := by
    calc Real.exp s ≤ Real.exp (60 * Real.log 𝔪) := Real.exp_le_exp.2 hs
      _ = 𝔪 ^ 60 := by
          rw [show (60 : ℝ) = ((60 : ℕ) : ℝ) by norm_num, Real.exp_natCast_mul, Real.exp_log h𝔪0]
  have hexp' : (𝔪 ^ 60)⁻¹ ≤ Real.exp (-s) := by
    rw [Real.exp_neg]
    exact inv_anti₀ (Real.exp_pos _) hexp
  have hh : d.h = Y ^ 3 * Real.exp (-s) / 𝔪 ^ 2 := by
    change Y ^ 2 * (1 / 𝔪 * Real.exp (-s)) / (1 / (1 / 𝔪 * Y)) = _
    field_simp
  have hlow : 4 / 𝔪 ^ 63 ≤ d.h := by
    have h1 : 4 / 𝔪 ≤ Y ^ 3 := by
      have h2 : c₀ ^ 3 ≤ Y ^ 3 := pow_le_pow_left₀ hc₀.le hcY 3
      refine le_trans ?_ h2
      rw [div_le_iff₀ (by positivity)] at hc
      rw [div_le_iff₀ h𝔪0]
      linarith
    rw [hh]
    calc 4 / 𝔪 ^ 63 = 4 / 𝔪 * (𝔪 ^ 60)⁻¹ / 𝔪 ^ 2 := by field_simp
      _ ≤ _ := by gcongr
  have hh0 : 0 < d.h := lt_of_lt_of_le (by positivity) hlow
  have h63 : 𝔪 ^ 63 ≤ (l : ℝ) ^ 2 := (pow_le_pow_right₀ h𝔪 (by norm_num)).trans hl
  have hl1 : 1 ≤ (l : ℝ) ^ 2 := (one_le_pow₀ h𝔪).trans hl
  have hinv : 1 / d.h ≤ (l : ℝ) ^ 2 := by
    calc 1 / d.h ≤ 1 / (4 / 𝔪 ^ 63) := one_div_le_one_div_of_le (by positivity) hlow
      _ = 𝔪 ^ 63 / 4 := by field_simp
      _ ≤ (l : ℝ) ^ 2 := by
          have : 0 < 𝔪 ^ 63 := by positivity
          linarith
  refine ⟨hh0, ?_, ?_, ?_, fun x hx => ?_⟩
  · rw [hh, div_le_one (by positivity)]
    calc Y ^ 3 * Real.exp (-s) ≤ 𝔪 ^ 2 * 1 :=
          mul_le_mul hY3 (Real.exp_le_one_iff.2 (by linarith)) (Real.exp_pos _).le (by positivity)
      _ = 𝔪 ^ 2 := mul_one _
  · rw [← Real.sqrt_one, ← Real.sqrt_div zero_le_one, Real.sqrt_le_left (Nat.cast_nonneg _)]
    exact hinv
  · have e : 1 / remVar (1 / 𝔪) s = 𝔪 * Real.exp s := by
      unfold remVar
      rw [Real.exp_neg]
      field_simp
    rw [e]
    calc 𝔪 * Real.exp s ≤ 𝔪 * 𝔪 ^ 60 := by gcongr
      _ = 𝔪 ^ 61 := by ring
      _ ≤ 𝔪 ^ 64 := pow_le_pow_right₀ h𝔪 (by norm_num)
      _ ≤ _ := hl
  · have h1 : 1 / 2 ≤ d.y x := by linarith [(abs_le.1 hx).1]
    have h2 : 1 / 𝔪 ^ 63 ≤ d.mass x := by
      unfold RespData.mass
      have h3 : (1 / 2 : ℝ) ^ 2 ≤ d.y x ^ 2 := pow_le_pow_left₀ (by norm_num) h1 2
      calc 1 / 𝔪 ^ 63 = 4 / 𝔪 ^ 63 * (1 / 2) ^ 2 := by ring
        _ ≤ _ := mul_le_mul hlow h3 (by positivity) hh0.le
    have h4 : 0 < d.mass x := lt_of_lt_of_le (by positivity) h2
    refine ⟨h4, ?_⟩
    calc (d.mass x)⁻¹ ≤ (1 / 𝔪 ^ 63)⁻¹ := inv_anti₀ (by positivity) h2
      _ = 𝔪 ^ 63 := by rw [one_div, inv_inv]
      _ ≤ (l : ℝ) ^ 2 := h63
      _ ≤ ((l : ℝ) ^ 2) ^ 2 := le_self_pow₀ hl1 (by norm_num)

/-- The first stage start after `31Λ` is at most `31Λ + 2L₀` (§14.9). -/
theorem terminal_firstStart {n : ℕ} {g : GridNodes n} {L₀ s₀ sw : ℝ} {N : ℕ} {k : ℕ → ℕ}
    (hdiv : IsStageDiv g L₀ s₀ sw N k) {x : ℝ} (h0 : s₀ < x) (hx : x ≤ sw) :
    firstStart g k N x ≤ x + 2 * L₀ := by
  classical
  obtain ⟨-, -, h1, h2, h3⟩ := hdiv
  have hex : ∃ j, j ≤ N ∧ x ≤ gridTime g (k j) := ⟨N, le_rfl, by rw [h2]; exact hx⟩
  obtain ⟨hj, hxj⟩ := Nat.find_spec hex
  set j := Nat.find hex with hjdef
  have hle : firstStart g k N x ≤ gridTime g (k j) :=
    csInf_le ⟨x, by rintro _ ⟨i, hi, rfl⟩; exact hi.2⟩ ⟨j, ⟨hj, hxj⟩, rfl⟩
  have hj0 : j ≠ 0 := fun h => by
    rw [h, h1] at hxj
    linarith
  obtain ⟨i, hi⟩ := Nat.exists_eq_succ_of_ne_zero hj0
  have hmin := Nat.find_min hex (m := i) (by omega)
  have h4 : gridTime g (k i) < x := by
    by_contra h
    exact hmin ⟨by omega, not_lt.1 h⟩
  have h5 := (h3 i (by omega)).2
  rw [show j = i + 1 from hi] at hle
  linarith

/-- The decaying term of `A₀` (§14.9) is at most one at the end of the window. -/
theorem terminal_decay {𝔪 Y c₀ s j L₀ : ℝ} (h𝔪 : 0 < 𝔪) (hc₀ : 0 < c₀) (hcY : c₀ ≤ Y)
    (hs : 60 * Real.log 𝔪 - 1 ≤ s) (hj : j ≤ 31 * Real.log 𝔪 + 2 * L₀)
    (h : 0.17 * Real.log (1 / c₀) + 0.018 * L₀ + 0.009 ≤ 0.091 * Real.log 𝔪) :
    (𝔪 / Y) ^ (0.17 : ℝ) * Real.exp (-(0.009 * (s - j))) ≤ 1 := by
  have hY : 0 < Y := hc₀.trans_le hcY
  have h1 : (𝔪 / Y) ^ (0.17 : ℝ) ≤ Real.exp (0.17 * (Real.log 𝔪 + Real.log (1 / c₀))) := by
    rw [← Real.log_mul h𝔪.ne' (by positivity), mul_comm (0.17 : ℝ), Real.exp_mul,
      Real.exp_log (by positivity)]
    refine Real.rpow_le_rpow (by positivity) ?_ (by norm_num)
    rw [mul_one_div]
    gcongr
  calc _ ≤ Real.exp (0.17 * (Real.log 𝔪 + Real.log (1 / c₀))) *
        Real.exp (-(0.009 * (s - j))) := by gcongr
    _ = Real.exp (0.17 * (Real.log 𝔪 + Real.log (1 / c₀)) + -(0.009 * (s - j))) :=
        (Real.exp_add _ _).symm
    _ ≤ 1 := Real.exp_le_one_iff.2 (by linarith)

/-- The scaled width `R(s) = max(1, 𝔟^d e^{−(s−s₀)/4})` is one near the end of the window. -/
theorem terminal_capLen {𝔪 𝔟 s : ℝ} (h𝔪 : 2 ≤ 𝔪) (h𝔟 : 0 < 𝔟) (hb : 𝔟 ≤ 2 * 𝔪)
    (hs : 31 * Real.log 𝔪 ≤ s) : capLen 𝔟 (dExp * Real.log 𝔟) s = 1 := by
  refine max_eq_left ?_
  have h1 : Real.log 𝔟 ≤ 2 * Real.log 𝔪 := by
    calc Real.log 𝔟 ≤ Real.log (𝔪 * 𝔪) := Real.log_le_log h𝔟 (by nlinarith)
      _ = 2 * Real.log 𝔪 := by rw [Real.log_mul (by linarith) (by linarith)]; ring
  have h2 : 0 ≤ Real.log 𝔪 := Real.log_nonneg (by linarith)
  rw [Real.rpow_def_of_pos h𝔟, ← Real.exp_add]
  refine Real.exp_le_one_iff.2 ?_
  unfold dExp
  linarith

/-! ### The incoming state of the last join -/

/-- A value of the root step is a positive root at distance at most `ρ` from the previous one. -/
private theorem tl_baseStep {H0 : Matrix (Site l) (Site l) ℂ} {E γ ρ : ℝ}
    {p : (Site l → ℝ) × ℝ} {ν₀ ν : Site l → ℂ} (h : baseStep H0 E γ ρ p ν₀ = some ν) :
    IsPositiveRoot (respHam' H0 p.1) E (remVar γ p.2) ν ∧ ∀ x, ‖ν x - ν₀ x‖ ≤ ρ := by
  classical
  unfold baseStep at h
  split_ifs at h with hex
  · rw [Option.some.injEq] at h
    rw [← h]
    exact hex.exists.choose_spec

/-- With zero masses both terminal lines hold. -/
private theorem tl_zero {d : RespData l} (hd : ∀ x, d.mass x = 0) {aS bS C₁ : ℝ} (hC₁ : 0 ≤ C₁)
    {Mo : ℕ} {C₂ : ℕ → ℝ} (hC₂ : ∀ v ≤ Mo, 0 ≤ C₂ v) :
    SpatialEnd d aS bS 1 C₁ ∧ ∀ v ≤ Mo, TerminalEnd d v (C₂ v) := by
  have h : ∀ (M : Matrix (Site l) (Site l) ℂ) (t : ℝ), 0 ≤ t → MixLe d.mass M t := by
    intro M t ht f
    have h1 : wNorm 4 d.mass (M *ᵥ f) = 0 := by
      unfold wNorm
      simp only [hd]
      rw [Real.zero_rpow (by norm_num : (1 - 4 / 2 : ℝ) ≠ 0)]
      simp
    have h2 : 0 ≤ wNorm (4 / 3) d.mass f := by
      unfold wNorm
      refine Real.rpow_nonneg (Finset.sum_nonneg fun x _ => ?_) _
      rw [hd]
      exact mul_nonneg (Real.rpow_nonneg le_rfl _) (Real.rpow_nonneg (norm_nonneg _) _)
    rw [h1]
    exact mul_nonneg ht h2
  exact ⟨fun _ _ _ _ _ => h _ _ hC₁, fun v hv => ⟨h _ _ (hC₂ v hv), fun _ _ _ _ _ =>
    h _ _ (hC₂ v hv)⟩⟩

variable {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- A state whose field is within `1/2` of `m/Y` has a root. -/
private theorem tl_isSome {E 𝔪 𝔟 ρ : ℝ} {m : ℂ} (hY : 0 < m.im) {g : GridNodes n}
    {ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ} {k : ℕ → ℕ}
    {ω : GridSpace (Site l) n Ωs} {r i : ℕ}
    (h : ∀ x, ‖(stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω r i).ν x - m / (m.im : ℂ)‖ ≤ 1 / 2) :
    (stageRunE E 𝔪 𝔟 ρ m g ℰ k ω r i).isSome := by
  by_contra hn
  have h0 : stageRunE E 𝔪 𝔟 ρ m g ℰ k ω r i = none := by simpa using hn
  have h1 := smoothWindow_y hY h 0
  have h2 : (stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω r i).y 0 = 0 := by
    simp [stageRunDataE, baseData, RespData.y, h0]
  rw [h2] at h1
  norm_num at h1

/-- The terminal lines at the incoming state of the last join: one grid step from the last node of
the last stage (§14.9, (14.20) [wa:detect], (14.21) [wa:sum]). -/
theorem terminal_incoming {E 𝔪 𝔟 ρ : ℝ} {m : ℂ} {g : GridNodes n}
    {ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ} {k : ℕ → ℕ}
    (ω : GridSpace (Site l) n Ωs) (hsym : ∀ j ω, (ℰ j ω).IsSymm) (hk : StrictMono k)
    (h𝔪 : 4 ≤ 𝔪) (h𝔟 : 1 < 𝔟) {c₀ : ℝ} (hc₀ : 0 < c₀) (hcY : c₀ ≤ m.im)
    (hY3 : m.im ^ 3 ≤ 𝔪 ^ 2) (hc : 4 / c₀ ^ 3 ≤ 𝔪) (hm : ‖m‖ + m.im ≤ 𝔪)
    (hl : 𝔪 ^ 64 ≤ (l : ℝ) ^ 2) {r i : ℕ} (hi1 : k r ≤ i) (hi2 : i + 1 = k (r + 1))
    (hsw : gridTime g (i + 1) = 60 * Real.log 𝔪)
    (hν : ∀ x, ‖(stageDataE E 𝔪 𝔟 ρ m g ℰ k ω i).ν x - m / (m.im : ℂ)‖ ≤ 1 / 2)
    (hstep : ‖gridX g (1 / 𝔪) (i + 1) ω - gridX g (1 / 𝔪) i ω‖ +
      (gridTime g (i + 1) - gridTime g i) ≤ (((l : ℝ) ^ 2)⁻¹) ^ 38)
    (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ (((l : ℝ) ^ 2)⁻¹) ^ 19)
    {aS bS SE K Cp : ℝ} {Mo : ℕ} {SP : ℕ → ℝ} (haS : 0 ≤ aS) (hbS : 0 < bS) (hb1 : bS ≤ 1)
    (hSE : 0 ≤ SE)
    (hE : ∀ (x₀ : Site l) (a b : ℕ),
      (a : ℝ) ≤ 1 / Real.sqrt (stageDataE E 𝔪 𝔟 ρ m g ℰ k ω i).h →
      (b : ℝ) ≤ 1 / Real.sqrt (stageDataE E 𝔪 𝔟 ρ m g ℰ k ω i).h →
      MixLe (stageDataE E 𝔪 𝔟 ρ m g ℰ k ω i).mass (diagonal (fun x => ((Real.exp (aS *
        rhoSet (stageDataE E 𝔪 𝔟 ρ m g ℰ k ω i) x (rect x₀ a b) ^ bS) : ℝ) : ℂ)) *
        (stageDataE E 𝔪 𝔟 ρ m g ℰ k ω i).C * restr (rect x₀ a b)) SE)
    (hP : ∀ v ≤ Mo, ∀ (x₀ : Site l) (a b : ℕ),
      (a : ℝ) ≤ 1 / Real.sqrt (stageDataE E 𝔪 𝔟 ρ m g ℰ k ω i).h →
      (b : ℝ) ≤ 1 / Real.sqrt (stageDataE E 𝔪 𝔟 ρ m g ℰ k ω i).h →
      MixLe (stageDataE E 𝔪 𝔟 ρ m g ℰ k ω i).mass (diagonal (fun x =>
        (((1 + rhoSet (stageDataE E 𝔪 𝔟 ρ m g ℰ k ω i) x (rect x₀ a b)) ^ v : ℝ) : ℂ)) *
        (stageDataE E 𝔪 𝔟 ρ m g ℰ k ω i).C * restr (rect x₀ a b)) (SP v))
    (hM : ∀ v ≤ Mo, MixLe (stageDataE E 𝔪 𝔟 ρ m g ℰ k ω i).mass
      (stageDataE E 𝔪 𝔟 ρ m g ℰ k ω i).C (SP v))
    (hK : 1 ≤ K) (hS : SpatialFirst (stageDataE E 𝔪 𝔟 ρ m g ℰ k ω i) distFam aS bS 1 K)
    (hCp0 : 0 ≤ Cp) (hCp : ∀ v ≤ Mo, ∀ r : ℝ, 0 ≤ r → (1 + r) ^ v ≤ Cp * Real.exp (aS * r ^ bS))
    (hκ : (1 + Cp) * (16 / c₀ * K ^ 2 * Real.exp (2 * aS)) ≤ 𝔪) :
    SpatialEnd (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω (r + 1)) aS bS 1 (8 * (4 * SE + 1)) ∧
      ∀ v ≤ Mo, TerminalEnd (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω (r + 1)) v (8 * (4 * SP v + 1)) := by
  have h𝔪0 : 0 < 𝔪 := by linarith
  have hY : 0 < m.im := hc₀.trans_le hcY
  have hdat : stageDataE E 𝔪 𝔟 ρ m g ℰ k ω i = stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω r i :=
    (stageRunDataE_eq_data E 𝔪 𝔟 ρ m g ℰ k hk ω r i hi1 (by omega)).symm
  rw [hdat] at hν hE hP hM hS
  have hsome := tl_isSome hY hν
  have hRS := smoothWindow_rootState E 𝔪 𝔟 ρ m g ℰ k ω hsym hk h𝔪0 hY h𝔟 r i hi1 (by omega) hsome
  have hy := smoothWindow_y hY hν
  obtain ⟨ν, hνr⟩ := Option.isSome_iff_exists.1 hsome
  have hd : stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω r i = baseData (stageBaseE m.im ℰ ω (r + 1)) E (1 / 𝔪)
      m.im (gridX g (1 / 𝔪) i ω, gridTime g i) ν := by
    simp only [stageRunDataE, hνr, Option.getD_some]
  have hpre : stagePreE E 𝔪 𝔟 ρ m g ℰ k ω (r + 1) = baseData (stageBaseE m.im ℰ ω (r + 1)) E
      (1 / 𝔪) m.im (gridX g (1 / 𝔪) (i + 1) ω, gridTime g (i + 1))
      ((stageRunE E 𝔪 𝔟 ρ m g ℰ k ω r (i + 1)).getD 0) := by
    rw [← stageRunDataE_eq_pre, ← hi2]
    rfl
  have hSP : ∀ v ≤ Mo, 0 ≤ SP v := fun v hv =>
    terminalCells_mix_nonneg (field_markov _ hRS).2.2.2.2.1 (hM v hv)
  rw [hd] at hν hE hP hM hS hRS hy
  rw [hpre]
  rcases hr : stageRunE E 𝔪 𝔟 ρ m g ℰ k ω r (i + 1) with _ | ν'
  · refine tl_zero (fun x => ?_) (by positivity) (fun v hv => by have := hSP v hv; positivity)
    simp [RespData.mass, RespData.y, baseData]
  rw [Option.getD_some]
  have hst : baseStep (stageBaseE m.im ℰ ω (r + 1)) E (1 / 𝔪) ρ
      (gridX g (1 / 𝔪) (i + 1) ω, gridTime g (i + 1)) ν = some ν' := by
    rw [← hr, stageRunE_succ E 𝔪 𝔟 ρ m g ℰ k ω r i hi1, hνr, Option.bind_some]
  obtain ⟨hroot, hdist⟩ := tl_baseStep hst
  -- the sizes
  set L : ℝ := (l : ℝ) ^ 2 with hLdef
  have hL𝔪 : 𝔪 ≤ L := (le_self_pow₀ (by linarith) (by norm_num)).trans hl
  have hL0 : 0 < L := by linarith
  set u := L⁻¹ with hu
  have hu0 : 0 < u := inv_pos.2 hL0
  have huL : u * L = 1 := inv_mul_cancel₀ hL0.ne'
  have hu1 : u ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hu4 : u ≤ 1 / 4 := by
    rw [hu, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hpow : ∀ a b : ℕ, a ≤ b → u ^ b ≤ u ^ a := fun a b h => pow_le_pow_of_le_one hu0.le hu1 h
  have hss : 0 ≤ gridTime g (i + 1) - gridTime g i := sub_nonneg.2 (stb_time_mono g (Nat.le_succ i))
  have hΔ : gridTime g (i + 1) - gridTime g i ≤ u ^ 38 := by
    linarith [norm_nonneg (gridX g (1 / 𝔪) (i + 1) ω - gridX g (1 / 𝔪) i ω)]
  have hZ : ∀ x, |gridX g (1 / 𝔪) (i + 1) ω x - gridX g (1 / 𝔪) i ω x| ≤ u ^ 38 := fun x => by
    have := norm_le_pi_norm (gridX g (1 / 𝔪) (i + 1) ω - gridX g (1 / 𝔪) i ω) x
    rw [Pi.sub_apply, Real.norm_eq_abs] at this
    linarith
  obtain ⟨-, hh1, -, hβ, hmass⟩ := terminal_scale (l := l) (stageBaseE m.im ℰ ω (r + 1)) E
    (gridX g (1 / 𝔪) i ω) ν (by linarith : (1 : ℝ) ≤ 𝔪) hY3 hc₀ hcY hc
    (stb_time_nonneg g i) (by linarith : gridTime g i ≤ 60 * Real.log 𝔪) hl
  have hK2 : 1 ≤ K ^ 2 := one_le_pow₀ hK
  have hE1 : 1 ≤ Real.exp (2 * aS) := Real.one_le_exp (by linarith)
  have hκ0 : 0 < 16 / c₀ * K ^ 2 * Real.exp (2 * aS) := by positivity
  have hκ1 : 16 / c₀ * K ^ 2 * Real.exp (2 * aS) ≤ L := by nlinarith
  have hκ2 : 16 / c₀ * K ≤ L := by
    refine le_trans ?_ hκ1
    calc 16 / c₀ * K = 16 / c₀ * K * 1 := (mul_one _).symm
      _ ≤ 16 / c₀ * K ^ 2 * Real.exp (2 * aS) := by
          have : K ≤ K ^ 2 := le_self_pow₀ hK (by norm_num)
          gcongr
  have hκ3 : 16 / c₀ ≤ L := by
    refine le_trans ?_ hκ2
    exact le_mul_of_one_le_right (by positivity) hK
  have hn : ∀ x, ‖ν x‖ ≤ L := fun x => by
    have h1 : ‖ν x / (m.im : ℂ) - m / (m.im : ℂ)‖ ≤ 1 / 2 := hν x
    rw [← sub_div, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hY,
      div_le_iff₀ hY] at h1
    have h2 : ‖ν x‖ ≤ ‖ν x - m‖ + ‖m‖ := by
      simpa using norm_add_le (ν x - m) m
    linarith
  have hyν : ∀ x, m.im / 2 ≤ (ν x).im := fun x => by
    have h1 := (abs_le.1 (hy x)).1
    have h2 : (baseData (stageBaseE m.im ℰ ω (r + 1)) E (1 / 𝔪) m.im
      (gridX g (1 / 𝔪) i ω, gridTime g i) ν).y x = (ν x).im / m.im := Complex.div_ofReal_im _ _
    rw [h2] at h1
    have h3 : 1 / 2 ≤ (ν x).im / m.im := by linarith
    rw [le_div_iff₀ hY] at h3
    linarith
  have hu19 : ∀ a : ℕ, 19 ≤ a → u ^ a ≤ u ^ 19 := fun a h => hpow 19 a h
  have he : ∀ x, ‖((((gridX g (1 / 𝔪) (i + 1) ω x - gridX g (1 / 𝔪) i ω x : ℝ) : ℂ) -
      (remVar (1 / 𝔪) (gridTime g (i + 1)) : ℂ) * ν' x) +
      (remVar (1 / 𝔪) (gridTime g i) : ℂ) * ν x) /
      ((remVar (1 / 𝔪) (gridTime g i) * (ν x).im : ℝ) : ℂ)‖ ≤ 8 / c₀ * u ^ 19 := fun x => by
    refine (terminalStep_size (one_div_pos.2 h𝔪0) hY (by linarith) (hZ x) (hdist x) (hn x)
      (hyν x)).trans ?_
    have h1 : u ^ 38 / remVar (1 / 𝔪) (gridTime g i) ≤ u ^ 19 := by
      calc u ^ 38 / remVar (1 / 𝔪) (gridTime g i) =
            u ^ 38 * (1 / remVar (1 / 𝔪) (gridTime g i)) := by ring
        _ ≤ u ^ 38 * L := by gcongr
        _ = u ^ 37 * (u * L) := by ring
        _ = u ^ 37 := by rw [huL, mul_one]
        _ ≤ u ^ 19 := hu19 _ (by norm_num)
    have h2 : (gridTime g (i + 1) - gridTime g i) * (L + ρ) ≤ 2 * u ^ 19 := by
      have h3 : ρ ≤ L := hρ.trans ((pow_le_one₀ hu0.le hu1).trans (by linarith))
      calc _ ≤ u ^ 38 * (L + L) := by gcongr
        _ = 2 * (u ^ 37 * (u * L)) := by ring
        _ = 2 * u ^ 37 := by rw [huL, mul_one]
        _ ≤ 2 * u ^ 19 := by linarith [hu19 37 (by norm_num)]
    calc 2 / m.im * (u ^ 38 / remVar (1 / 𝔪) (gridTime g i) + ρ +
          (gridTime g (i + 1) - gridTime g i) * (L + ρ)) ≤ 2 / c₀ * (4 * u ^ 19) := by
          refine mul_le_mul (div_le_div_of_nonneg_left (by norm_num) hc₀ hcY) (by linarith) ?_
            (by positivity)
          have : 0 < remVar (1 / 𝔪) (gridTime g i) :=
            mul_pos (one_div_pos.2 h𝔪0) (Real.exp_pos _)
          positivity
      _ = 8 / c₀ * u ^ 19 := by ring
  have hρY : ρ ≤ m.im / 8 := by
    have h1 : u * (16 / c₀) ≤ 1 := by
      calc u * (16 / c₀) ≤ u * L := by gcongr
        _ = 1 := huL
    have h2 : u ≤ c₀ / 16 := by
      rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 16)]
      have h3 : u * (16 / c₀) * c₀ = u * 16 := by field_simp
      nlinarith
    have h4 : u ^ 19 ≤ u := by simpa using hpow 1 19 (by norm_num)
    linarith
  refine terminalStep_grid (one_div_pos.2 h𝔪0) hY hRS hroot.1 hy
    (fun x => (hdist x).trans hρY) (by linarith) ?_ hh1 haS hbS hb1 hSE he hE hP hM hK hS ?_ hL0
    (fun x => (hmass x (hy x)).2) hCp0 hCp ?_
  · have : u ^ 38 ≤ u := by simpa using hpow 1 38 (by norm_num)
    linarith
  · have h1 : u ^ 19 ≤ u := by simpa using hpow 1 19 (by norm_num)
    calc K * (8 / c₀ * u ^ 19) ≤ K * (8 / c₀ * u) := by gcongr
      _ = 1 / 2 * (u * (16 / c₀ * K)) := by ring
      _ ≤ 1 / 2 * (u * L) := by gcongr
      _ = 1 / 2 := by rw [huL, mul_one]
  · have h1 : u ^ 18 ≤ u := by simpa using hpow 1 18 (by norm_num)
    calc (1 + Cp) * (2 * K ^ 2 * (8 / c₀ * u ^ 19) * Real.exp (2 * aS) * L) =
          (1 + Cp) * (16 / c₀ * K ^ 2 * Real.exp (2 * aS)) * u ^ 18 * (u * L) := by ring
      _ = (1 + Cp) * (16 / c₀ * K ^ 2 * Real.exp (2 * aS)) * u ^ 18 := by rw [huL, mul_one]
      _ ≤ L * u := mul_le_mul (hκ.trans hL𝔪) h1 (by positivity) hL0.le
      _ = 1 := by rw [mul_comm, huL]

/-- The terminal lines after the last join (§14.9, end), from the bounds at its incoming state. -/
theorem terminal_node {E 𝔪 𝔟 ρ : ℝ} {m : ℂ} {g : GridNodes n}
    {ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ} {k : ℕ → ℕ}
    (ω : GridSpace (Site l) n Ωs) (hsym : ∀ j ω, (ℰ j ω).IsSymm) (hk : StrictMono k)
    (h𝔪 : 0 < 𝔪) (h𝔟 : 1 < 𝔟) (hY : 0 < m.im) {r : ℕ}
    (hν : ∀ x, ‖(stagePreE E 𝔪 𝔟 ρ m g ℰ k ω (r + 1)).ν x - m / (m.im : ℂ)‖ ≤ 1 / 2)
    (hh1 : (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω (r + 1)).h ≤ 1) (ht : tStar 𝔟 ≤ 1 / 2)
    (hj : JumpOk (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω (r + 1)) (ℰ (r + 1) ω) (tStar 𝔟))
    {aS bS SE ξ A Cp : ℝ} {Mo : ℕ} {SP : ℕ → ℝ}
    (hW : JumpWeighted' (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω (r + 1)).mass
      (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω (r + 1)) (stageDataE E 𝔪 𝔟 ρ m g ℰ k ω (k (r + 1))) ξ A aS bS 1)
    (haS : 0 ≤ aS) (hbS : 0 < bS) (hSE : 0 ≤ SE)
    (hE : ∀ (x₀ : Site l) (a b : ℕ),
      (a : ℝ) ≤ 1 / Real.sqrt (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω (r + 1)).h →
      (b : ℝ) ≤ 1 / Real.sqrt (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω (r + 1)).h →
      MixLe (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω (r + 1)).mass (diagonal (fun x => ((Real.exp (aS *
        rhoSet (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω (r + 1)) x (rect x₀ a b) ^ bS) : ℝ) : ℂ)) *
        (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω (r + 1)).C * restr (rect x₀ a b)) SE)
    (hP : ∀ v ≤ Mo, ∀ (x₀ : Site l) (a b : ℕ),
      (a : ℝ) ≤ 1 / Real.sqrt (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω (r + 1)).h →
      (b : ℝ) ≤ 1 / Real.sqrt (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω (r + 1)).h →
      MixLe (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω (r + 1)).mass (diagonal (fun x =>
        (((1 + rhoSet (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω (r + 1)) x (rect x₀ a b)) ^ v : ℝ) : ℂ)) *
        (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω (r + 1)).C * restr (rect x₀ a b)) (SP v))
    (hM : ∀ v ≤ Mo, MixLe (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω (r + 1)).mass
      (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω (r + 1)).C (SP v))
    (hCp0 : 0 ≤ Cp) (hCp : ∀ v ≤ Mo, ∀ r : ℝ, 0 ≤ r → (1 + r) ^ v ≤ Cp * Real.exp (aS * r ^ bS))
    (hξ : (1 + Cp) * (ξ * A ^ 2) ≤ 1) :
    SpatialEnd (stageDataE E 𝔪 𝔟 ρ m g ℰ k ω (k (r + 1))) aS bS 1 (8 * (4 * SE + 1)) ∧
      ∀ v ≤ Mo,
        TerminalEnd (stageDataE E 𝔪 𝔟 ρ m g ℰ k ω (k (r + 1))) v (8 * (4 * SP v + 1)) := by
  have hcor : ∀ j ω, stageCorrE (oneCell ℰ) j ω = ℰ j ω := fun j ω =>
    stageCorrE_oneCell ℰ hsym j ω
  have hcor' : stageCorrE (oneCell ℰ) = ℰ := funext fun j => funext fun ω => hcor j ω
  have hsome : (stageRunE E 𝔪 𝔟 ρ m g ℰ k ω r (k (r + 1))).isSome := by
    rw [← stageRunDataE_eq_pre] at hν
    exact tl_isSome hY hν
  have hRS := smoothWindow_rootState E 𝔪 𝔟 ρ m g ℰ k ω hsym hk h𝔪 hY h𝔟 r (k (r + 1))
    (hk (Nat.lt_add_one r)).le le_rfl hsome
  rw [stageRunDataE_eq_pre] at hRS
  have hjoin : stageDataE E 𝔪 𝔟 ρ m g ℰ k ω (k (r + 1)) =
      jumpState (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω (r + 1)) (ℰ (r + 1) ω) (tStar 𝔟) := by
    have h1 := stageData_join E 𝔪 𝔟 ρ m g (oneCell ℰ) k hk h𝔪 hY ω (r + 1)
      (by rw [stagePreRoot_eq_E, hcor', ← stageRunE_eq_pre]; exact hsome)
      (by rw [← stagePreE_oneCell E 𝔪 𝔟 ρ m g ℰ k hsym, hcor]; exact hj)
    rwa [← stageDataE_oneCell E 𝔪 𝔟 ρ m g ℰ k hsym, ← stagePreE_oneCell E 𝔪 𝔟 ρ m g ℰ k hsym,
      hcor] at h1
  rw [hjoin] at hW ⊢
  exact terminal_join hRS.1 hRS.2.1 hh1 (smoothWindow_y hY hν) _ hj ht hW haS hbS hSE hE hP hM
    hCp0 hCp hξ

/-! ### The tests of the draws -/

/-- The tests of the stage `j`: the draws of its steps satisfy `|w| ≤ v^{−1/12}`. -/
def terminal_Test (𝔪 : ℝ) (g : GridNodes n) (k : ℕ → ℕ) (j : ℕ) :
    Set (GridSpace (Site l) n Ωs) :=
  {ω | ∀ i, k j ≤ i → i < k (j + 1) → i < n → ∀ y,
    |drawAt ω i y| ≤ g.stepVarN (1 / 𝔪) i ^ (-(1 / 12 : ℝ))}

/-- The tests of a stage are measurable for the past at its end. -/
theorem terminal_Test_measurable (𝔪 : ℝ) (g : GridNodes n) (k : ℕ → ℕ) (j : ℕ) :
    MeasurableSet[gridPast (k (j + 1))] (terminal_Test (l := l) (Ωs := Ωs) 𝔪 g k j) := by
  let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast (k (j + 1))
  have e : terminal_Test (l := l) (Ωs := Ωs) 𝔪 g k j = ⋂ i, ⋂ (_ : k j ≤ i), ⋂ (_ : i < k (j + 1)),
      ⋂ (_ : i < n), ⋂ y, {ω | |drawAt ω i y| ≤ g.stepVarN (1 / 𝔪) i ^ (-(1 / 12 : ℝ))} := by
    ext ω
    simp [terminal_Test]
  rw [e]
  refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ => MeasurableSet.iInter fun h =>
    MeasurableSet.iInter fun hn => MeasurableSet.iInter fun y => ?_
  have hd : Measurable (fun ω : GridSpace (Site l) n Ωs => drawAt ω i) := by
    simp only [drawAt, dite_eq_left hn]
    exact Measurable.of_comap_le
      (le_sup_of_le_right (le_iSup₂_of_le (⟨i, hn⟩ : Fin n) h le_rfl))
  have h2 : Measurable (fun ω : GridSpace (Site l) n Ωs => |drawAt ω i y|) :=
    continuous_abs.measurable.comp ((measurable_pi_apply y).comp hd)
  exact measurableSet_le h2 measurable_const

/-- The tests satisfy `StepTestsE`: they do not read `ℰ`, and fail with probability at most
`𝔪^{−D_*}/64` given any past event. -/
theorem terminal_Test_tests (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)]
    {𝔪 DS Ag : ℝ} (g : GridNodes n) (k : ℕ → ℕ) (N : ℕ) (h𝔪 : 6 ≤ 𝔪)
    (hC : 24 * (Nat.factorial 12 * 2 ^ 12 : ℝ) ≤ 𝔪 ^ 2) (hV : 𝔪 ≤ (l : ℝ) ^ 2)
    (hmesh : g.mesh ≤ ((l : ℝ) ^ 2) ^ (-Ag)) (hAg : DS + 2 ≤ Ag) (hDS : 0 ≤ DS)
    (Hyp : (ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) → Prop) :
    StepTestsE 𝔪 DS P k N Hyp (fun _ => terminal_Test 𝔪 g k) := by
  refine ⟨fun _ _ _ _ _ => Iff.rfl, fun _ _ => ⟨fun j _ => terminal_Test_measurable 𝔪 g k j,
    fun j _ E hE => ?_⟩⟩
  have h𝔪0 : 0 < 𝔪 := by linarith
  have h1 := condDraw_test (l := l) P g (one_div_pos.2 h𝔪0) (k j) (k (j + 1)) E hE
  have e : (terminal_Test (l := l) (Ωs := Ωs) 𝔪 g k j)ᶜ = {ω | ∃ i, k j ≤ i ∧ i < k (j + 1) ∧
      i < n ∧ ∃ y, g.stepVarN (1 / 𝔪) i ^ (-(1 / 12 : ℝ)) < |drawAt ω i y|} := by
    ext ω
    simp [terminal_Test]
  rw [e]
  refine h1.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
  refine (stb_rate_draw (l := l) g (DS := DS + 1) (by linarith) hC hV hmesh (by linarith)
    (by linarith) _ _).trans ?_
  have h2 : 𝔪 ^ (-(DS + 1)) = 𝔪 ^ (-DS) / 𝔪 := by
    rw [neg_add, ← sub_eq_add_neg, Real.rpow_sub_one h𝔪0.ne']
  have h3 : 0 < 𝔪 ^ (-DS) := Real.rpow_pos_of_pos h𝔪0 _
  rw [h2, div_div, div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith

/-! ### The choice of the scale `𝔪₀` -/

/-- The conditions on `𝔪` of the step unit hold for all large `𝔪`. -/
theorem terminal_large (D₁ D₂ D₃ C₀ e : ℝ) (he : 0 < e) : ∃ 𝔪₁ : ℝ, ∀ 𝔪 : ℝ, 𝔪₁ ≤ 𝔪 →
    D₁ ≤ 𝔪 ∧ D₂ ≤ Real.log 𝔪 ∧ D₃ * 𝔪 ^ (-e) ≤ 1 ∧
      C₀ * (5 + 2 * Real.log 𝔪) ≤ 𝔪 ^ (1 / 2 : ℝ) := by
  have h3 : Filter.Tendsto (fun x : ℝ => D₃ * x ^ (-e)) Filter.atTop (nhds 0) := by
    simpa using (tendsto_rpow_neg_atTop he).const_mul D₃
  have h4 : (fun x : ℝ => C₀ * (5 + 2 * Real.log x)) =o[Filter.atTop]
      fun x : ℝ => x ^ (1 / 2 : ℝ) := by
    refine Asymptotics.IsLittleO.const_mul_left (Asymptotics.IsLittleO.add ?_ ?_) _
    · exact Asymptotics.isLittleO_const_left.2 (Or.inr
        (tendsto_norm_atTop_atTop.comp (tendsto_rpow_atTop (by norm_num))))
    · exact (isLittleO_log_rpow_atTop (by norm_num)).const_mul_left _
  have h5 := (((Filter.eventually_ge_atTop D₁).and
    (Real.tendsto_log_atTop.eventually_ge_atTop D₂)).and
    (h3.eventually (Iic_mem_nhds one_pos))).and
    ((h4.def one_pos).and (Filter.eventually_ge_atTop 0))
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.1 h5
  refine ⟨M, fun x hx => ?_⟩
  obtain ⟨⟨⟨a1, a2⟩, a3⟩, a4, a5⟩ := hM x hx
  refine ⟨a1, a2, a3, ?_⟩
  rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg a5 _)] at a4
  exact (le_abs_self _).trans a4

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The frozen stage start of a node of the stage `r` is `r`. -/
private theorem tl_lastJoin {k : ℕ → ℕ} (hk : StrictMono k) {j i : ℕ} (hi : k j ≤ i)
    (hi' : i < k (j + 1)) : lastJoin k i = j := by
  unfold lastJoin
  rw [Nat.findGreatest_eq_iff]
  refine ⟨(hk.le_apply).trans hi, fun _ => hi, fun j' hj' _ h => ?_⟩
  exact absurd (hi'.trans_le ((hk.monotone (Nat.succ_le_of_lt hj')).trans h)) (lt_irrefl _)

/-- The grid times are strictly increasing up to the last node. -/
private theorem tl_time_lt (g : GridNodes n) {a b : ℕ} (h : a < b) (hb : b ≤ n) :
    gridTime g a < gridTime g b := by
  refine g.strictMono (Fin.mk_lt_mk.2 ?_)
  rw [min_eq_left hb, min_eq_left (h.le.trans hb)]
  exact h

/-- The scales of one realization at the end of the window: `𝔪` against the constants, the free root
`m`, the side, `𝔟`, the stage division and the mesh (§13, §14.1). -/
structure Terminal_Scale (l : ℕ) [NeZero l] (𝔪 𝔟 c₀ aρ L₀ : ℝ) (m : ℂ) (g : GridNodes n) (N : ℕ)
    (k : ℕ → ℕ) : Prop where
  /-- `𝔪` is large. -/
  large : 98304 ≤ 𝔪
  /-- `log 𝔪` is large against `L₀`. -/
  largeLog : 31 * Real.log 𝔪 + 2 * L₀ ≤ 60 * Real.log 𝔪 - 1 ∧ 1 ≤ Real.log 𝔪
  /-- `c₀ > 0`. -/
  pos : 0 < c₀
  /-- The lower bound of `Y`. -/
  rootLow : c₀ ≤ m.im
  /-- The upper bound of `Y`. -/
  rootCube : m.im ^ 3 ≤ 𝔪 ^ 2
  /-- The size of the free root. -/
  rootNorm : ‖m‖ + m.im ≤ 𝔪
  /-- `𝔪` is large against `c₀`. -/
  const : 4 / c₀ ^ 3 ≤ 𝔪
  /-- The side of the torus. -/
  side : 𝔪 ^ 64 ≤ (l : ℝ) ^ 2
  /-- `𝔟 > 1`. -/
  bOne : 1 < 𝔟
  /-- `𝔟 ≤ 2𝔪`. -/
  bTwo : 𝔟 ≤ 2 * 𝔪
  /-- The stage division. -/
  div : IsStageDiv g L₀ (dExp * Real.log 𝔟) (60 * Real.log 𝔪) N k
  /-- The first stage start after `31Λ`. -/
  first : firstStart g k N (31 * Real.log 𝔪) ≤ 31 * Real.log 𝔪 + 2 * L₀
  /-- The decaying term of `A₀` at the end of the window. -/
  decay : ∀ s : ℝ, 60 * Real.log 𝔪 - 1 ≤ s → (𝔪 / m.im) ^ (0.17 : ℝ) *
    Real.exp (-(0.009 * (s - firstStart g k N (31 * Real.log 𝔪)))) ≤ 1
  /-- The mesh. -/
  mesh : g.mesh ≤ ((l : ℝ) ^ 2) ^ (-(4 * (19 + aρ + 40)))

/-- The scales of a realization from the frame fields R1, R2 and a large `𝔪`. -/
theorem terminal_Scale_of {l : ℕ} [NeZero l] {𝔪 𝔟 c₀ C₀ aρ L₀ Ab : ℝ} {m : ℂ} {g : GridNodes n}
    {N : ℕ} {k : ℕ → ℕ} (h𝔪big : 98304 ≤ 𝔪)
    (hΛ1 : 12 * (|Real.log (1 / c₀)| + |L₀| + 1) ≤ Real.log 𝔪) (hc₀ : 0 < c₀)
    (hC₀ : 0 < C₀) (hAb0 : 0 < Ab) (hY1 : c₀ ≤ m.im) (hY2 : m.im ≤ C₀ * (2 + Real.log 𝔪))
    (hre : |m.re| ≤ C₀) (hl4 : C₀ * (5 + 2 * Real.log 𝔪) ≤ 𝔪 ^ (1 / 2 : ℝ))
    (hconst : 4 / c₀ ^ 3 ≤ 𝔪) (hside : 𝔪 ^ 32 ≤ (l : ℝ)) (h𝔟0 : 0 < 𝔟) (h𝔟2 : 𝔟 ≤ 2 * 𝔪)
    (h𝔟A : 𝔪 ≤ 𝔟 ^ Ab) (hdiv : IsStageDiv g L₀ (dExp * Real.log 𝔟) (60 * Real.log 𝔪) N k)
    (hmesh1 : g.mesh ≤ ((l : ℝ) ^ 2) ^ (-(4 * (19 + aρ + 40)))) :
    Terminal_Scale l 𝔪 𝔟 c₀ aρ L₀ m g N k := by
  -- the scale `𝔪`
  have h𝔪0 : 0 < 𝔪 := by linarith
  have h𝔪1 : 1 ≤ 𝔪 := by linarith
  have hY : 0 < m.im := hc₀.trans_le hY1
  have a1 := le_abs_self (Real.log (1 / c₀))
  have a2 := le_abs_self L₀
  have a3 := abs_nonneg (Real.log (1 / c₀))
  have a4 := abs_nonneg L₀
  have hlL : 𝔪 ^ 64 ≤ (l : ℝ) ^ 2 := by
    calc 𝔪 ^ 64 = (𝔪 ^ 32) ^ 2 := by ring
      _ ≤ _ := pow_le_pow_left₀ (by positivity) hside 2
  -- the root
  have hrt : (𝔪 ^ (1 / 2 : ℝ)) ^ 2 = 𝔪 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul h𝔪0.le]
    norm_num
  have hrt1 : 1 ≤ 𝔪 ^ (1 / 2 : ℝ) := Real.one_le_rpow h𝔪1 (by norm_num)
  have hYr : m.im ≤ 𝔪 ^ (1 / 2 : ℝ) := by nlinarith
  have hY3 : m.im ^ 3 ≤ 𝔪 ^ 2 := by
    calc m.im ^ 3 ≤ (𝔪 ^ (1 / 2 : ℝ)) ^ 3 := pow_le_pow_left₀ hY.le hYr 3
      _ ≤ (𝔪 ^ (1 / 2 : ℝ)) ^ 4 := pow_le_pow_right₀ hrt1 (by norm_num)
      _ = 𝔪 ^ 2 := by rw [show 4 = 2 * 2 by rfl, pow_mul, hrt]
  have hmm : ‖m‖ + m.im ≤ 𝔪 := by
    have h1 := Complex.norm_le_abs_re_add_abs_im m
    rw [abs_of_pos hY] at h1
    have h2 : 𝔪 ^ (1 / 2 : ℝ) ≤ 𝔪 := by nlinarith
    nlinarith
  -- the scale `𝔟`
  have h𝔟1 : 1 < 𝔟 := by
    by_contra h
    have := Real.rpow_le_one h𝔟0.le (not_lt.1 h) hAb0.le
    linarith
  obtain ⟨hk, hkN, ht0, htN, hstage⟩ := id hdiv
  -- the first stage start after `31Λ`
  have hs₀ : dExp * Real.log 𝔟 < 31 * Real.log 𝔪 := by
    have h1 : Real.log 𝔟 ≤ 2 * Real.log 𝔪 := by
      calc Real.log 𝔟 ≤ Real.log (𝔪 * 𝔪) := Real.log_le_log h𝔟0 (by nlinarith)
        _ = 2 * Real.log 𝔪 := by rw [Real.log_mul h𝔪0.ne' h𝔪0.ne']; ring
    unfold dExp
    linarith
  have hfs := terminal_firstStart hdiv (x := 31 * Real.log 𝔪) hs₀ (by linarith)
  have hdec : ∀ s : ℝ, 60 * Real.log 𝔪 - 1 ≤ s → (𝔪 / m.im) ^ (0.17 : ℝ) *
      Real.exp (-(0.009 * (s - firstStart g k N (31 * Real.log 𝔪)))) ≤ 1 := fun s hs =>
    terminal_decay h𝔪0 hc₀ hY1 hs hfs (by linarith)
  exact ⟨h𝔪big, ⟨by linarith, by linarith⟩, hc₀, hY1, hY3, hmm, hconst, hlL, h𝔟1, h𝔟2, hdiv, hfs,
    hdec, hmesh1⟩

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The bounds at a state of the last stage at distance at most `η` from its end, from the stopped
bundle there: the field, `h ≤ 1`, the first line of (14.3) [wa:spatial] at the site distances and
the weighted mixed bounds. -/
theorem terminal_bounds {U : UnitFrame} {E 𝔪 𝔟 ρ c₀ aρ L₀ DS CF : ℝ} {m : ℂ} {g : GridNodes n}
    {N : ℕ} {k : ℕ → ℕ} (hT : Terminal_Scale l 𝔪 𝔟 c₀ aρ L₀ m g N k)
    {t2 : Tier2} {t4 : Tier4} {t6 : Tier6} {t8 : Tier8} (h4 : t4.OK) (h6 : t6.OK)
    (haδ : t6.aS ≤ t6.δE ^ t6.bS) (hL₀ : t6.L₀s ≤ L₀) (hΔ : U.delta t8 𝔟 m.im ≤ 1 / 2)
    {Fam : Finset (Site l → ℝ)} (hFam : FamOK Fam CF) {Mo : ℕ} {A B : ℝ → ℝ} {d₀ : RespData l}
    {c₀' SE : ℝ} (hSE1 : terminal_SE t6 ≤ SE)
    (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (ω : GridSpace (Site l) n Ωs)
    {i r : ℕ} (hr : r + 1 = N) (hi2 : i ≤ k (r + 1)) {η : ℝ} (hη0 : 0 ≤ η)
    (hηi : gridTime g (k (r + 1)) - gridTime g i ≤ η) (hη : η ≤ 1 / 2) (hηl : η * l ≤ 1)
    (hprov : ProvBundleF t2 t4 t6 t8 ⟨𝔪, 𝔟, m.im, l, DS, firstStart g k N (30 * Real.log 𝔪),
      firstStart g k N (31 * Real.log 𝔪), A, B, E, m⟩ (U.delta t8 𝔟 m.im) (↑Fam) Mo d₀ c₀' m
      (stageDataE E 𝔪 𝔟 ρ m g ℰ k ω (k r)) (gridTime g (k r))
      (stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω r i) (gridTime g i)) :
    (∀ x, ‖(stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω r i).ν x - m / (m.im : ℂ)‖ ≤ 1 / 2) ∧
    (stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω r i).h ≤ 1 ∧
    SpatialFirst (stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω r i) distFam t6.aS t6.bS 1 t8.C ∧
    (∀ (x₀ : Site l) (a b : ℕ),
      (a : ℝ) ≤ 1 / Real.sqrt (stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω r i).h →
      (b : ℝ) ≤ 1 / Real.sqrt (stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω r i).h →
      MixLe (stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω r i).mass (diagonal (fun x => ((Real.exp (t6.aS *
        rhoSet (stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω r i) x (rect x₀ a b) ^ t6.bS) : ℝ) : ℂ)) *
        (stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω r i).C * restr (rect x₀ a b)) SE) ∧
    (∀ v ≤ Mo, ∀ (x₀ : Site l) (a b : ℕ),
      (a : ℝ) ≤ 1 / Real.sqrt (stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω r i).h →
      (b : ℝ) ≤ 1 / Real.sqrt (stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω r i).h →
      MixLe (stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω r i).mass (diagonal (fun x =>
        (((1 + rhoSet (stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω r i) x (rect x₀ a b)) ^ v : ℝ) : ℂ)) *
        (stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω r i).C * restr (rect x₀ a b))
        (terminal_SP (t4.kP v) (t4.δ₁ v) (t4.B0' v) v)) ∧
    ∀ v ≤ Mo, MixLe (stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω r i).mass
      (stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω r i).C
        (terminal_SP (t4.kP v) (t4.δ₁ v) (t4.B0' v) v) := by
  obtain ⟨h𝔪big, ⟨hΛ, hΛ1⟩, hc₀, hY1, hY3, -, hconst, hlL, h𝔟1, h𝔟2, hdiv, hfs, hdec, -⟩ := hT
  obtain ⟨hk, hkN, ht0, htN, hstage⟩ := id hdiv
  have h𝔪0 : 0 < 𝔪 := by linarith
  have h𝔪1 : 1 ≤ 𝔪 := by linarith
  have h𝔟0 : 0 < 𝔟 := by linarith
  have hY : 0 < m.im := hc₀.trans_le hY1
  obtain ⟨hO, hS, -, -, -, -, -, -, -, -, hPair⟩ := hprov
  have hν : ∀ x, ‖(stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω r i).ν x - m / (m.im : ℂ)‖ ≤ 1 / 2 :=
    fun x => (hO.1 x).trans hΔ
  have hti : gridTime g i ≤ 60 * Real.log 𝔪 := by
    rw [← htN, ← hr]
    exact stb_time_mono g hi2
  have hti' : 60 * Real.log 𝔪 - η ≤ gridTime g i := by
    rw [← htN, ← hr]
    linarith
  obtain ⟨hh0, hh1, hhl, -, hmass⟩ := terminal_scale (l := l) (stageBaseE m.im ℰ ω (r + 1)) E
    (gridX g (1 / 𝔪) i ω) ((stageRunE E 𝔪 𝔟 ρ m g ℰ k ω r i).getD 0) h𝔪1 hY3 hc₀ hY1
    hconst (stb_time_nonneg g i) hti hlL
  have hcap : capLen 𝔟 (dExp * Real.log 𝔟) (gridTime g i) = 1 :=
    terminal_capLen (by linarith) h𝔟0 h𝔟2 (by linarith)
  have hPair' := hPair (show firstStart g k N (31 * Real.log 𝔪) ≤ gridTime g i by linarith)
  have hlen : L₀ - η ≤ gridTime g i - gridTime g (k r) := by
    linarith [(hstage r (by omega)).1]
  have hb := terminal_base (d := stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω r i)
    (fun x => (hmass x (smoothWindow_y hY hν x)).1) hh0 hh1 hhl h4 h6 haδ (Mo := Mo)
    (K := 𝔪 / m.im) (sF := gridTime g (k r)) (j := firstStart g k N (31 * Real.log 𝔪))
    (s := gridTime g i) (by positivity) hL₀ hη0 hη hηl hlen (hdec _ (by linarith)) hPair'.1
    hPair'.2
  refine ⟨hν, hh1, ?_, fun x₀ a b ha hb' => ?_, hb.2.1, hb.2.2⟩
  · have hS' : SpatialFirst (stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω r i) (↑Fam) t6.aS t6.bS
        (capLen 𝔟 (dExp * Real.log 𝔟) (gridTime g i)) t8.C := hS
    rw [hcap] at hS'
    exact ⟨hS'.1, fun w hw F hF => hS'.2 w hw F (hFam.2.1 hF)⟩
  · exact terminalCells_mix_mono (fun x => (hmass x (smoothWindow_y hY hν x)).1)
      (hb.1 x₀ a b ha hb') hSE1

/-- The pathwise piece of the step unit (§14.9, second part): the terminal lines at the last node
and at the incoming state of the last join. -/
theorem terminal_path {U : UnitFrame} {E 𝔪 𝔟 ρ c₀ aρ L₀ DS CF Ab : ℝ} {m : ℂ} {g : GridNodes n}
    {N : ℕ} {k : ℕ → ℕ} (hTS : Terminal_Scale l 𝔪 𝔟 c₀ aρ L₀ m g N k)
    {t2 : Tier2} {t4 : Tier4} {t6 : Tier6} {t8 : Tier8} (h4 : t4.OK) (h6 : t6.OK)
    (haδ : t6.aS ≤ t6.δE ^ t6.bS) (haq : t6.aS ≤ t6.aEnd * kwExp / (1600 * Ab)) (haρ : 19 ≤ aρ)
    (hρ0 : 0 ≤ ρ) (hρ19 : ρ ≤ (((l : ℝ) ^ 2)⁻¹) ^ 19)
    (hL₀ : t6.L₀s ≤ L₀) (hΔ : U.delta t8 𝔟 m.im ≤ 1 / 2)
    {Fam : Finset (Site l → ℝ)} (hFam : FamOK Fam CF) {Mo : ℕ} {A B : ℝ → ℝ} {d₀ : RespData l}
    {c₀' SE Cp e : ℝ} (hSE0 : 0 ≤ terminal_SE t6) (hSE1 : terminal_SE t6 ≤ SE)
    (hSE : 8 * (4 * SE + 1) = t8.C) (hC1 : 1 ≤ t8.C) (hCp0 : 0 < Cp)
    (hCp : ∀ v ≤ Mo, ∀ r : ℝ, 0 ≤ r → (1 + r) ^ v ≤ Cp * Real.exp (t6.aS * r ^ t6.bS))
    (hκ : (1 + Cp) * (16 / c₀ * t8.C ^ 2 * Real.exp (2 * t6.aS)) ≤ 𝔪)
    (he : e = bjExp - 2 * aExp) (h𝔟s : 4 * (1 + Cp) * 𝔟 ^ (-e) ≤ 1) (htS : tStar 𝔟 ≤ 1 / 2)
    (hCv' : ∀ v, t4.Cv v = 8 * (4 * terminal_SP (t4.kP v) (t4.δ₁ v) (t4.B0' v) v + 1))
    {K θ CB : ℝ} (hAB : CapHyp A B K 𝔟 (dExp * Real.log 𝔟) (Real.log 𝔪) θ CB 2)
    {ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ}
    (hsym : ∀ j ω, (ℰ j ω).IsSymm) {Start : Set (GridSpace (Site l) n Ωs)} :
    let c : Ctx := ⟨𝔪, 𝔟, m.im, l, DS, firstStart g k N (30 * Real.log 𝔪),
      firstStart g k N (31 * Real.log 𝔪), A, B, E, m⟩
    StepPathE E 𝔪 𝔟 ρ m g ℰ k N Start (terminal_Test 𝔪 g k)
      (JoinOK 𝔟 Ab t6.aEnd t6.bS A (dExp * Real.log 𝔟))
      (ProvBundleF t2 t4 t6 t8 c (U.delta t8 𝔟 m.im) (↑Fam) Mo d₀ c₀' m)
      (fun _ _ d s => 60 * c.Λ ≤ s →
        SpatialEnd d t6.aS t6.bS 1 t8.C ∧ ∀ v' : ℕ, v' ≤ Mo → TerminalEnd d v' (t4.Cv v'))
      (fun _ _ d s => 60 * c.Λ ≤ s →
        SpatialEnd d t6.aS t6.bS 1 t8.C ∧ ∀ v' : ℕ, v' ≤ Mo → TerminalEnd d v' (t4.Cv v')) := by
  intro c ω j hj _ hT hJ
  obtain ⟨h𝔪big, ⟨hΛ, hΛ1⟩, hc₀, hY1, hY3, hmm, hconst, hlL, h𝔟1, h𝔟2, hdiv, -, -, hmesh1⟩ :=
    id hTS
  obtain ⟨hk, hkN, ht0, htN, -⟩ := id hdiv
  obtain ⟨haS, -, hbS, hb1, -⟩ := id h6
  have h𝔪0 : 0 < 𝔪 := by linarith
  have h𝔪1 : 1 ≤ 𝔪 := by linarith
  have h𝔟0 : 0 < 𝔟 := by linarith
  have hY : 0 < m.im := hc₀.trans_le hY1
  have h𝔪L : 𝔪 ≤ (l : ℝ) ^ 2 := (le_self_pow₀ h𝔪1 (by norm_num)).trans hlL
  have hl0 : (1 : ℝ) ≤ l := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne l)
  have h𝔟p : 0 < 𝔟 ^ (-e) := Real.rpow_pos_of_pos h𝔟0 _
  set L : ℝ := (l : ℝ) ^ 2 with hL
  have hL0 : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hu : ∀ a : ℕ, L ^ (-(a : ℝ)) = (L⁻¹) ^ a := fun a => by
    rw [Real.rpow_neg hL0.le, Real.rpow_natCast, inv_pow]
  have hmeshu : g.mesh ≤ L⁻¹ := by
    refine hmesh1.trans ?_
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
  have hs₀ : dExp * Real.log 𝔟 ≤ gridTime g (k N) := by
    rw [← ht0]
    exact stb_time_mono g (hk.monotone (Nat.zero_le N))
  have hlast : ∀ i : ℕ, i ≤ k N → 60 * Real.log 𝔪 ≤ gridTime g i → i = k N := by
    intro i hi hs
    by_contra hne
    have := tl_time_lt g (lt_of_le_of_ne hi hne) hkN
    rw [htN] at this
    linarith
  refine ⟨fun i hi0 hi hprov hpre hs => ?_, fun j' hj1 hj2 hprov hpre hs => ?_⟩
  · -- the node after the last join
    have hiN : i = k N := hlast i (hi.trans (hk.monotone (Nat.succ_le_of_lt hj))) hs
    have hjN : j + 1 = N := by
      refine le_antisymm (Nat.succ_le_of_lt hj) (hk.le_iff_le.1 ?_)
      rw [← hiN]
      exact hi
    have hi' : i = k (j + 1) := by rw [hiN, hjN]
    subst hi'
    have hlt := hk (Nat.lt_add_one j)
    have hP1 := hpre (j + 1) le_rfl
    beta_reduce at hP1 hs hJ
    rw [show lastJoin k (k (j + 1) - 1) = j from tl_lastJoin hk (by omega) (by omega)] at hP1
    rw [← stageRunDataE_eq_pre] at hP1
    obtain ⟨b1, b2, -, b4, b5, b6⟩ := terminal_bounds hTS h4 h6 haδ hL₀ hΔ hFam hSE1 ℰ ω hjN
      le_rfl le_rfl
      (by simp) (by norm_num) (by simp) hP1
    rw [stageRunDataE_eq_pre] at b1 b2 b4 b5 b6
    obtain ⟨hJ1, -, -, hJ4⟩ := hJ (j + 1) le_rfl
    have hW := (hJ4 t6.aS haS.le haq).1
    have hsN : gridTime g (k (j + 1)) = 60 * Real.log 𝔪 := by rw [hjN, htN]
    rw [show capLen 𝔟 (dExp * Real.log 𝔟) (gridTime g (k (j + 1))) = 1 from
      terminal_capLen (by linarith) h𝔟0 h𝔟2 (by linarith)] at hW
    have hA : 𝔟 ^ (-bjExp) * A (gridTime g (k (j + 1))) ^ 2 ≤ 4 * 𝔟 ^ (-e) := by
      have h1 := (hAB.2.2 (gridTime g (k (j + 1))) (by rw [hsN]; linarith)).2
      have h2 := (hAB.2.1 (gridTime g (k (j + 1))) (by rw [hsN, ← htN]; exact hs₀)).1
      have h3 : 0 < 𝔟 ^ aExp := Real.rpow_pos_of_pos h𝔟0 _
      calc 𝔟 ^ (-bjExp) * A (gridTime g (k (j + 1))) ^ 2 ≤ 𝔟 ^ (-bjExp) * (2 * 𝔟 ^ aExp) ^ 2 := by
            have := pow_le_pow_left₀ (h3.le.trans h2) h1 2
            exact mul_le_mul_of_nonneg_left this (Real.rpow_nonneg h𝔟0.le _)
        _ = 4 * (𝔟 ^ (-bjExp) * (𝔟 ^ aExp * 𝔟 ^ aExp)) := by ring
        _ = 4 * 𝔟 ^ (-e) := by
            rw [← Real.rpow_add h𝔟0, ← Real.rpow_add h𝔟0, he]
            congr 2
            ring
    have hfin := terminal_node ω hsym hk h𝔪0 h𝔟1 hY b1 b2 htS hJ1 hW haS.le hbS
      (hSE0.trans hSE1) b4 b5 b6 hCp0.le hCp (by nlinarith)
    rw [hSE] at hfin
    exact ⟨hfin.1, fun v hv => by rw [hCv']; exact hfin.2 v hv⟩
  · -- the incoming state of the last join
    have hiN := hlast (k j') (hk.monotone (hj2.trans (Nat.succ_le_of_lt hj))) hs
    have hj'N : j' = N := hk.injective hiN
    obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j' ≠ 0)
    have hrj : r = j := by omega
    subst hrj
    change r + 1 = N at hj'N
    have hlt := hk (Nat.lt_add_one r)
    obtain ⟨i, hi⟩ : ∃ i, i + 1 = k (r + 1) := ⟨k (r + 1) - 1, by omega⟩
    have hi1 : k r ≤ i := by omega
    have hP1 := hprov i ((hk.monotone (Nat.zero_le r)).trans hi1) (by
      change i < k (r + 1)
      omega)
    beta_reduce at hP1 hs
    rw [show lastJoin k i = r from tl_lastJoin hk hi1 (by omega),
      ← stageRunDataE_eq_data E 𝔪 𝔟 ρ m g ℰ k hk ω r i hi1 (by omega)] at hP1
    have hin : i < n := by
      have : k (r + 1) ≤ k N := hk.monotone hj
      omega
    have hstep := (smoothWindow_steps g ω (L := L) (K := 1) (C₁ := 1) (A₁ := 19) (aρ := aρ) h𝔪1
      hL1 one_pos one_pos (by norm_num) haρ (by norm_num; linarith) (by norm_num; linarith)
      hmesh1 i hin (hT r le_rfl i hi1 (by omega) hin)).2.1
    have hstep' : ‖gridX g (1 / 𝔪) (i + 1) ω - gridX g (1 / 𝔪) i ω‖ +
        (gridTime g (i + 1) - gridTime g i) ≤ (L⁻¹) ^ 38 := by
      refine hstep.le.trans ?_
      rw [one_mul, one_div_one, one_mul, ← Real.rpow_add hL0, ← hu 38]
      exact Real.rpow_le_rpow_of_exponent_le hL1 (by push_cast; linarith)
    have hΔt : gridTime g (i + 1) - gridTime g i ≤ L⁻¹ := (stb_step_le_mesh g i).trans hmeshu
    have hu0 : 0 < L⁻¹ := inv_pos.2 hL0
    have hsw : gridTime g (i + 1) = 60 * Real.log 𝔪 := by rw [hi, hj'N, htN]
    obtain ⟨b1, -, b3, b4, b5, b6⟩ := terminal_bounds hTS h4 h6 haδ hL₀ hΔ hFam hSE1 ℰ ω hj'N
      (by omega)
      hu0.le
      (by rw [← hi]; exact hΔt) (by
        rw [← one_div]
        exact one_div_le_one_div_of_le (by norm_num) (by linarith)) (by
        rw [← div_eq_inv_mul, div_le_one hL0, hL]
        exact le_self_pow₀ hl0 (by norm_num)) hP1
    rw [stageRunDataE_eq_data E 𝔪 𝔟 ρ m g ℰ k hk ω r i hi1 (by omega)] at b1 b3 b4 b5 b6
    have hfin := terminal_incoming ω hsym hk (by linarith) h𝔟1 hc₀ hY1 hY3 hconst hmm hlL
      hi1 hi hsw b1 hstep' hρ0 hρ19 haS.le hbS hb1.le (hSE0.trans hSE1) b4 b5 b6 hC1 b3 hCp0.le hCp
      hκ
    rw [hSE] at hfin
    exact ⟨hfin.1, fun v hv => by rw [hCv']; exact hfin.2 v hv⟩

/-- Proposition 8 [wa:prop], §14.9, second part: over every frame with the record
`UnitFrame.OK`, the terminal mixed bounds hold at the final window time. -/
theorem terminal_holds : FrameGen L4b2StmtF' := by
  intro U c₀ C₀ cf Cf cg hc₀ hC₀ _ _ _ hU t2 _ Ab hAb K₀ Cm kP δ₁ B0' _
  obtain ⟨hB, hR, -, -, hD, -⟩ := hU
  refine ⟨fun v => 8 * (4 * |terminal_SP (kP v) (δ₁ v) (B0' v) v| + 1), fun v => by positivity, ?_⟩
  rintro t4 h4 rfl rfl rfl rfl rfl hCv Mo B₀ DS aρ CF Cc h5 t6 h6 haδ haq
  have hSP : ∀ v, 0 ≤ terminal_SP (t4.kP v) (t4.δ₁ v) (t4.B0' v) v := fun v => by
    obtain ⟨-, -, hδ, hB⟩ := h4.2.2.2 v
    unfold terminal_SP
    positivity
  have hCv' : ∀ v, t4.Cv v = 8 * (4 * terminal_SP (t4.kP v) (t4.δ₁ v) (t4.B0' v) v + 1) :=
    fun v => by rw [hCv]; dsimp only; rw [abs_of_nonneg (hSP v)]
  obtain ⟨haS, -, hbS, hb1, -, -, -, -, -, -, -, -, -, -, -, -, hδE, hBE⟩ := id h6
  have hSE0 : 0 ≤ terminal_SE t6 := terminal_SE_nonneg hδE (by linarith)
  obtain ⟨-, hDS, haρ, -, -⟩ := h5
  refine ⟨0, fun L₀ hL₀ Cs jmax hCs _ => ⟨8 * (4 * terminal_SE t6 + 1), 1, by positivity, one_pos,
    fun C ϑ hok => ?_⟩⟩
  obtain ⟨-, -, hC0, hϑ, -⟩ := hok
  change 8 * (4 * terminal_SE t6 + 1) ≤ C at hC0
  change 0 < ϑ at hϑ
  have hC1 : 1 ≤ C := by linarith
  obtain ⟨Cp, hCp0, hCp⟩ := terminalStep_polyExp haS hbS Mo
  set κ : ℝ := (1 + Cp) * (16 / c₀ * C ^ 2 * Real.exp (2 * t6.aS)) with hκ
  have hκ0 : 0 < κ := by positivity
  set e : ℝ := bjExp - 2 * aExp with he
  have he0 : 0 < e := by rw [he]; norm_num [bjExp, aExp]
  have hAb0 : 0 < Ab := by linarith
  obtain ⟨𝔪₁, h𝔪₁⟩ := terminal_large (24 * (Nat.factorial 12 * 2 ^ 12 : ℝ) + 4 / c₀ ^ 3 + κ)
    (12 * (|Real.log (1 / c₀)| + |L₀| + 1)) (4 * (1 + Cp)) C₀ (e / Ab) (by positivity)
  obtain ⟨𝔪₂, h𝔪₂⟩ := hB Ab
  obtain ⟨𝔪₃, h𝔪₃⟩ := hR Ab
  obtain ⟨𝔪₄, h𝔪₄⟩ := hD ⟨Cs, jmax, C, ϑ⟩ hϑ (by linarith) (1 / 2) (by norm_num) Ab
  refine ⟨max (4 * (19 + aρ + 40)) (DS + 2), max (max 𝔪₁ 𝔪₂) (max 𝔪₃ 𝔪₄), ?_⟩
  intro 𝔪 𝔟 h𝔪 l _ E m n Ωs _ P _ g N k hfr Fam hFam ρ s₀ Λ Start
  rw [max_le_iff, max_le_iff, max_le_iff] at h𝔪
  obtain ⟨hl1, hl2, hl3, hl4⟩ := h𝔪₁ 𝔪 h𝔪.1.1
  obtain ⟨h𝔟0, h𝔟2, h𝔟A, -, hside, -, -, hmesh, hdiv⟩ := h𝔪₂ _ _ _ _ _ _ _ _ _ _ _ _ h𝔪.1.2 hfr
  obtain ⟨hY1, hY2, hre⟩ := h𝔪₃ _ _ _ _ _ _ _ _ _ _ _ _ h𝔪.2.1 hfr
  obtain ⟨-, hΔ⟩ := h𝔪₄ _ _ _ _ _ _ _ _ _ _ _ _ h𝔪.2.2 hfr
  have hc3 : 0 < 4 / c₀ ^ 3 := by positivity
  have hfac : (1 : ℝ) ≤ Nat.factorial 12 := by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero 12)
  have h𝔪big : (98304 : ℝ) ≤ 𝔪 := by linarith
  have h𝔪0 : 0 < 𝔪 := by linarith
  have h𝔪1 : 1 ≤ 𝔪 := by linarith
  have hlL : 𝔪 ^ 64 ≤ (l : ℝ) ^ 2 := by
    calc 𝔪 ^ 64 = (𝔪 ^ 32) ^ 2 := by ring
      _ ≤ _ := pow_le_pow_left₀ (by positivity) hside 2
  have h𝔪L : 𝔪 ≤ (l : ℝ) ^ 2 := (le_self_pow₀ h𝔪1 (by norm_num)).trans hlL
  have hL1 : 1 ≤ (l : ℝ) ^ 2 := by linarith
  have hTS : Terminal_Scale l 𝔪 𝔟 c₀ aρ L₀ m g N k := terminal_Scale_of h𝔪big hl2 hc₀ hC₀ hAb0 hY1
    hY2 hre hl4 (by linarith) hside h𝔟0 h𝔟2 h𝔟A hdiv
    (hmesh.trans (Real.rpow_le_rpow_of_exponent_le hL1 (neg_le_neg (le_max_left _ _))))
  have h𝔟1 := hTS.bOne
  have h𝔪sq : 24 * (Nat.factorial 12 * 2 ^ 12 : ℝ) ≤ 𝔪 ^ 2 :=
    ((fun (X : ℝ) (h : X + 4 / c₀ ^ 3 + κ ≤ 𝔪) => (by linarith : X ≤ 𝔪)) _ hl1).trans
      (le_self_pow₀ h𝔪1 two_ne_zero)
  have h𝔟e : 𝔟 ^ (-e) ≤ 𝔪 ^ (-(e / Ab)) := by
    calc 𝔟 ^ (-e) = (𝔟 ^ Ab) ^ (-(e / Ab)) := by
          rw [← Real.rpow_mul h𝔟0.le]
          congr 1
          field_simp
      _ ≤ _ := Real.rpow_le_rpow_of_nonpos h𝔪0 h𝔟A (by
          have : 0 < e / Ab := by positivity
          linarith)
  have h𝔟s : 4 * (1 + Cp) * 𝔟 ^ (-e) ≤ 1 :=
    (mul_le_mul_of_nonneg_left h𝔟e (by positivity)).trans hl3
  have h𝔟p : 0 < 𝔟 ^ (-e) := Real.rpow_pos_of_pos h𝔟0 _
  have htS : tStar 𝔟 ≤ 1 / 2 := by
    have h1 : tStar 𝔟 ≤ 𝔟 ^ (-e) := by
      unfold tStar
      refine Real.rpow_le_rpow_of_exponent_le h𝔟1.le ?_
      rw [he]
      norm_num [bjExp, aExp, bcExp, kwExp]
    nlinarith
  have hρ19 : ρ ≤ (((l : ℝ) ^ 2)⁻¹) ^ 19 := by
    rw [inv_pow, ← Real.rpow_natCast ((l : ℝ) ^ 2) 19, ← Real.rpow_neg (by linarith)]
    exact Real.rpow_le_rpow_of_exponent_le hL1 (by push_cast; linarith)
  obtain ⟨SE, hSE⟩ : ∃ SE : ℝ, 8 * (4 * SE + 1) = C := ⟨(C / 8 - 1) / 4, by ring⟩
  refine ⟨fun _ => terminal_Test 𝔪 g k, terminal_Test_tests P g k N (by linarith)
    h𝔪sq h𝔪L hmesh (le_max_right _ _) hDS.le _, fun ℰ hℰ A B hAB => ?_⟩
  exact terminal_path hTS h4 h6 haδ haq haρ (Real.rpow_nonneg (by linarith) _) hρ19 hL₀ hΔ hFam
    hSE0 (by linarith) hSE hC1 hCp0 hCp (by linarith) he h𝔟s htS hCv' hAB hℰ.1.1

end Anderson2D.Stage
