module

public import Anderson2D.Flow.RunHyp
public import Anderson2D.Spatial.EmpiricalLineRun

/-!
# The comparison facts along the run from the stopped estimates of §6

The events of (6.1) and of lines 1 and 2 of (6.23) on the run guard family, and from them the
run predicates of (6.1), (7.18), (9.2), the gap and the cell masses along the run (§9.1.2–§9.1.3).
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Probe Anderson2D.Warm

noncomputable section

namespace Anderson2D.Flow

open Anderson2D.Spatial

section RunEvents

variable {l : ℕ} [NeZero l]

/-- (6.1) on the run guard family (`C₈ = K₄₀`), with the caps of `log Im ν` and the root
domain along the run supplied: outside conditional probability `V^{−D}`, (6.1) at
`η = 2C_D(√(pJγ) + J√γ)` between every node and every later alive node `≤ τ`. -/
theorem i9_massEvent (qin εi Kf Cm ym ρ₀ b B κm κp aH κm' κp' : ℝ) (low : Finset ℕ)
    (K : ℕ → ℝ) (q J Ac KV K40 D : ℝ) (hq : 0 < q ∧ q < 1) (hJ : 1 ≤ J) (hA : 1 ≤ Ac)
    (hD : 0 < D) :
    ∃ CY : ℝ, 0 < CY ∧ ∃ AF0 : ℝ, ∀ AF : ℝ, AF0 ≤ AF → ∃ N0 : ℝ, ∀ (l : ℕ) [NeZero l] (n : ℕ)
      (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)] (P : ∀ k, Measure (Ωs k))
      [∀ k, IsProbabilityMeasure (P k)] (r : Run l n Ωs) (Ng N0' Dr cvol i ei ηst : ℝ) (m : ℂ)
      (G : Spatial.CellGrid l) (Gs : ℕ → Spatial.CellGrid l) (τ : GridSpace (Site l) n Ωs → ℕ)
      (A : Set (GridSpace (Site l) n Ωs)),
      N0 ≤ Ng → r.gp = ⟨q, J, Ac, KV, K40⟩ →
      ContRun' qin εi Kf Cm ym ρ₀ ei b B κm κp aH κm' κp' ηst low K l r Ng N0' AF Dr cvol i m G
        Gs τ A →
      CondFail l (gridMeasure P) A {ω | ∃ i' j : ℕ, i' ≤ j ∧ j ≤ τ ω ∧ (r.st ω j).1 = true ∧
        ¬ MassPair (r.dat ω i') (r.dat ω j) (r.t i') (r.t j)
          (2 * CY * (Real.sqrt ((1 + Real.log ((l : ℝ) ^ 2)) * J * r.γ) +
            J * Real.sqrt r.γ))} D := by
  obtain ⟨CY, hCY, hMD⟩ := spatial_massDrift_resp' q J Ac KV K40 D hq hJ hA hD
  obtain ⟨AFc, hcap⟩ := i9_capLogIm q ⟨hq.1.le, hq.2⟩ aH
  obtain ⟨AFr, hroot⟩ := i9_rootDom ⟨q, J, Ac, KV, K40⟩ hq.2 hq.1.le aH
  refine ⟨CY, hCY, max (max AFc AFr) 0, fun AF hAF => ?_⟩
  obtain ⟨N1, h1⟩ := hMD AF (le_trans (le_max_right _ _) hAF)
  obtain ⟨N2, h2⟩ := hcap AF (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hAF)
  obtain ⟨N3, h3⟩ := hroot AF (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hAF)
  refine ⟨max N1 (max N2 N3), ?_⟩
  rintro l _ n Ωs _ P _ ⟨E, γ, gp, g, x, k₀, z₀, H0⟩ Ng N0' Dr cvol i ei ηst m G Gs τ A hN hgp
    ⟨⟨hsz, hE, hbase, hbm, -, ht0, hi0, hgn, hz, hAm, hstop, halive, -, -, -, -⟩, -, -, -, -,
      hroot0⟩
  subst hgp
  obtain ⟨hγ, hγ1, hγV, -, hlN, -, hx, -, hxN⟩ := id hsz
  obtain ⟨-, hmesh10, htr4⟩ := i9_probeSizes hsz
  have hcaps := h2 l n Ωs g H0 E γ Ng x J Ac KV K40 hγ hγ1 hγV
    ((le_max_left _ _).trans ((le_max_right _ _).trans hN)) hlN hmesh10 hxN hE hbm hgn
  have hrd := h3 l n Ωs ⟨E, γ, ⟨q, J, Ac, KV, K40⟩, g, x, k₀, z₀, H0⟩ Ng Dr A
    (i9_sizesAF hsz ((le_max_right _ _).trans ((le_max_right _ _).trans hN)) le_rfl) hE rfl hbm
    (by rw [ht0]; exact hi0) hgn (fun ω hω => by rw [ht0]; exact hroot0 ω hω)
  exact h1 l E γ n Ωs P g Ng x k₀ z₀ H0 (runFam E γ q J Ac KV K40 g) τ A hγ hγ1 hγV
    ((le_max_left _ _).trans hN) hlN hmesh10 hx htr4 hxN hz hbase.1 hbase.2
    (fun ω k => i9_guard_order (H0 ω) E γ q J Ac KV K40 _ hγ g k) (i9_logV g k₀ hgn) hstop.2
    halive (fun ω hω j _ hal => hrd ω hω j hal) hAm hcaps.1 hcaps.2

/-- Line 1 of (6.23) on the run guard family at `A_F′ = (A_F − 15)/2`, with the caps of
`Re ν`, `Im ν` (`flow_derivCap`, `derivCaps_state'`) and the root domain along the run supplied:
outside conditional probability `V^{−D}`, `‖1_U(ν_t − ν_0)‖ ≤ C_E√(pγ)R` at every alive `t ≤ τ`. -/
theorem i9_empEvent (qin εi Kf Cm ym ρ₀ b B κm κp aH κm' κp' : ℝ) (low : Finset ℕ)
    (K : ℕ → ℝ) (q J Ac KV K40 D : ℝ) (hq : 0 < q ∧ q < 1) (hJ : 1 ≤ J) (hA : 1 ≤ Ac)
    (hρ : 0 < ρ₀ ∧ ρ₀ ≤ 1 / 2) (hD : 0 < D) :
    ∃ CE cvE : ℝ, 0 < CE ∧ 0 < cvE ∧ ∃ AF0 : ℝ, ∀ AF : ℝ, AF0 ≤ AF → ∃ N0 : ℝ,
      ∀ (l : ℕ) [NeZero l] (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (r : Run l n Ωs)
      (Ng N0' Dr cvol i ei ηst : ℝ) (m : ℂ) (G : Spatial.CellGrid l)
      (Gs : ℕ → Spatial.CellGrid l) (τ : GridSpace (Site l) n Ωs → ℕ)
      (A : Set (GridSpace (Site l) n Ωs)),
      N0 ≤ Ng → cvol ≤ cvE → r.gp = ⟨q, J, Ac, KV, K40⟩ →
      ContRun' qin εi Kf Cm ym ρ₀ ei b B κm κp aH κm' κp' ηst low K l r Ng N0' AF Dr cvol i m G
        Gs τ A →
      CondFail l (gridMeasure P) A {ω | ∃ t ≤ τ ω, (r.st ω t).1 = true ∧
        ∃ (x₀ y₀ : ZMod l) (R : ℕ), ρ₀ * ellOf (r.dat ω t) ≤ R ∧
          CE * Real.sqrt ((1 + Real.log ((l : ℝ) ^ 2)) * r.γ) * R <
            Real.sqrt (∑ a ∈ sqrW x₀ y₀ R, ‖(r.dat ω t).ν a - (r.dat ω 0).ν a‖ ^ 2)} D := by
  obtain ⟨CE, cvE, hCE, hcvE, hEL⟩ :=
    spatial_empiricalLine_resp' q J Ac KV K40 ρ₀ D hq hJ hA hρ.1 hρ.2 hD
  obtain ⟨cS, hcS, a₀S, a₂S, CS, hDS⟩ := derivCaps_state' q ⟨hq.1.le, hq.2⟩ aH
  obtain ⟨AF7, hDC⟩ := flow_derivCap ⟨q, J, Ac, KV, K40⟩ aH cS a₀S a₂S CS hcS
  obtain ⟨AFr, hroot⟩ := i9_rootDom ⟨q, J, Ac, KV, K40⟩ hq.2 hq.1.le aH
  refine ⟨CE, cvE, hCE, hcvE, max (2 * AF7 + 15) (max AFr 15), fun AF hAF => ?_⟩
  have hA1 : 2 * AF7 + 15 ≤ AF := le_trans (le_max_left _ _) hAF
  have hA2 : AFr ≤ AF := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hAF
  have hA3 : 15 ≤ AF := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hAF
  obtain ⟨N1, h1⟩ := hEL ((AF - 15) / 2) (by linarith)
  obtain ⟨N2, h2⟩ := hDC ((AF - 15) / 2) (by linarith)
  obtain ⟨N3, h3⟩ := hroot AF hA2
  refine ⟨max N1 (max N2 N3), ?_⟩
  rintro l _ n Ωs _ P _ ⟨E, γ, gp, g, x, k₀, z₀, H0⟩ Ng N0' Dr cvol i ei ηst m G Gs τ A hN hcv
    hgp ⟨⟨hsz, hE, hbase, hbm, hvol, ht0, hi0, hgn, hz, hAm, hstop, halive, -, -, -, -⟩, -, -,
      -, -, hroot0⟩
  subst hgp
  obtain ⟨hγ, hγ1, hγV, -, hlN, hmesh, hx, -, hxN⟩ := id hsz
  obtain ⟨hNg1, -, htr4⟩ := i9_probeSizes hsz
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne l)
  have hV1 : (1 : ℝ) ≤ (l : ℝ) ^ 2 := one_le_pow₀ hl1
  have hrd := h3 l n Ωs ⟨E, γ, ⟨q, J, Ac, KV, K40⟩, g, x, k₀, z₀, H0⟩ Ng Dr A
    (i9_sizesAF hsz ((le_max_right _ _).trans ((le_max_right _ _).trans hN)) le_rfl) hE rfl hbm
    (by rw [ht0]; exact hi0) hgn (fun ω hω => by rw [ht0]; exact hroot0 ω hω)
  have hJC := fun (H0' : Matrix (Site l) (Site l) ℂ) (s : ℝ) (Z : Site l → ℝ)
      (hB : BaseMat H0' aH ((l : ℝ) ^ 2)) (hs : 0 ≤ s) (hsp : s ≤ pVol l)
      (hcap : CappedPt H0' E γ q ((l : ℝ) ^ 2) Z s) =>
    hDS l H0' E γ ((l : ℝ) ^ 2) s Z hB hE hγ hγ1 hV1 hγV le_rfl hs hsp hcap
  have hDCr := fun (F : Matrix (Site l) (Site l) ℂ → ℝ → (Site l → ℝ) → ℝ) =>
    h2 l n Ωs ⟨E, γ, ⟨q, J, Ac, KV, K40⟩, g, x, k₀, z₀, H0⟩ Ng Dr F
      (i9_sizesAF hsz ((le_max_left _ _).trans ((le_max_right _ _).trans hN)) (by linarith))
      rfl hbm hgn
  have hcvol : 1 + Real.log ((l : ℝ) ^ 2) ≤ cvE * (1 / γ) := by
    have h := hvol.trans (div_le_div_of_nonneg_right hcv hγ.le)
    unfold pVol at h
    rwa [div_eq_mul_one_div] at h
  exact h1 l E γ n Ωs P g Ng x k₀ z₀ H0 (runFam E γ q J Ac KV K40 g) τ A hγ hγ1 hγV
    ((le_max_left _ _).trans hN) hlN
    (hmesh.trans (Real.rpow_le_rpow_of_exponent_le hNg1 (by linarith))) hx
    ((i9_truncCap_mono _ _ hNg1 (by linarith)).trans htr4) hxN hz hbase.1 hbase.2
    (fun k => stopRun_guard_measurable E γ hγ q J Ac KV K40 ((l : ℝ) ^ 2) 40 g k)
    (fun ω k => i9_guard_order (H0 ω) E γ q J Ac KV K40 _ hγ g k) hcvol (i9_logV g k₀ hgn)
    hstop.1 hstop.2 halive (fun ω hω j _ hal => hrd ω hω j hal) hAm
    (fun a => hDCr (fun H s Z => (rootField' H E γ (Z, s) a).re)
      fun H0' s Z hB hs hsp hcap => by
        simpa only [Prod.mk.eta] using (hJC H0' s Z hB hs hsp hcap a a).2.1)
    (fun a => hDCr (fun H s Z => (rootField' H E γ (Z, s) a).im)
      fun H0' s Z hB hs hsp hcap => by
        simpa only [Prod.mk.eta] using (hJC H0' s Z hB hs hsp hcap a a).2.2.1)

/-- Line 2 of (6.23) on the run guard family at `q₀ = q_in`, with the entrance gap from
`EntranceLow` and the complex caps of `Q` (`derivCaps_qGrid`) supplied. -/
theorem i9_gapEvent (qin εi Kf Cm ym ρ₀ b B κm κp aH κm' κp' : ℝ) (low : Finset ℕ)
    (K : ℕ → ℝ) (q J Ac KV K40 D : ℝ) (hq : 0 ≤ qin ∧ qin < q ∧ q < 1) (hJ : 1 ≤ J)
    (hA : 1 ≤ Ac) (hD : 0 < D) :
    ∃ Cs CQ : ℝ, 0 < Cs ∧ 0 < CQ ∧ ∃ AF0 : ℝ, ∀ AF : ℝ, AF0 ≤ AF → ∃ N0 : ℝ,
      ∀ (l : ℕ) [NeZero l] (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (r : Run l n Ωs)
      (Ng N0' Dr cvol i ei ηst : ℝ) (m : ℂ) (G : Spatial.CellGrid l)
      (Gs : ℕ → Spatial.CellGrid l) (τ : GridSpace (Site l) n Ωs → ℕ)
      (A : Set (GridSpace (Site l) n Ωs)),
      N0 ≤ Ng → r.gp = ⟨q, J, Ac, KV, K40⟩ →
      ContRun' qin εi Kf Cm ym ρ₀ ei b B κm κp aH κm' κp' ηst low K l r Ng N0' AF Dr cvol i m G
        Gs τ A →
      CondFail l (gridMeasure P) A {ω | ∃ t ≤ τ ω, (r.st ω t).1 = true ∧
        ¬ OpNormLe (analyticQ (r.dat ω t).G (r.dat ω t).β)
          (Real.exp (-(r.t t - r.t 0)) * qin +
            (1 - Real.exp (-(r.t t - r.t 0))) * (q ^ 2 + Cs * J * Real.sqrt r.γ) +
            CQ * Ac * J ^ (1 / 4 : ℝ) * Real.sqrt ((1 + Real.log ((l : ℝ) ^ 2)) * r.γ))} D := by
  obtain ⟨Cs, CQ, hCs, hCQ, hGL⟩ := spatial_gapLine_resp qin q J Ac KV K40 D hq hJ hA hD
  obtain ⟨AFq, hQ⟩ := derivCaps_qGrid q ⟨by linarith, hq.2.2⟩ aH
  refine ⟨Cs, CQ, hCs, hCQ, max AFq 0, fun AF hAF => ?_⟩
  obtain ⟨N1, h1⟩ := hGL AF (le_trans (le_max_right _ _) hAF)
  obtain ⟨N2, h2⟩ := hQ AF (le_trans (le_max_left _ _) hAF)
  refine ⟨max N1 N2, ?_⟩
  rintro l _ n Ωs _ P _ ⟨E, γ, gp, g, x, k₀, z₀, H0⟩ Ng N0' Dr cvol i ei ηst m G Gs τ A hN hgp
    ⟨⟨hsz, hE, hbase, hbm, -, -, -, hgn, hz, hAm, hstop, halive, -, -, hent, -⟩, -, -, -, -, -⟩
  subst hgp
  obtain ⟨hγ, hγ1, hγV, -, hlN, -, hx, -, hxN⟩ := id hsz
  obtain ⟨-, hmesh10, htr4⟩ := i9_probeSizes hsz
  have hQr := fun (ω : GridSpace (Site l) n Ωs) => h2 l n g (H0 ω) E γ Ng x J Ac KV K40 8 (hbm ω)
    hE hγ hγ1 hγV ((le_max_right _ _).trans hN) hlN hmesh10 hxN hgn
  exact h1 l E γ n Ωs P g Ng x k₀ z₀ H0 (runFam E γ q J Ac KV K40 g) τ A hγ hγ1 hγV
    ((le_max_left _ _).trans hN) hlN hmesh10 hx htr4 hxN hz hbase.1 hbase.2
    (fun ω k => i9_guard_order (H0 ω) E γ q J Ac KV K40 _ hγ g k) (i9_logV g k₀ hgn) hstop.2
    halive hAm (fun ω hω => (hent ω hω).1) (fun ω k a b Z hZ => (hQr ω k a b Z hZ).1)
    (fun ω k a b Z hZ => (hQr ω k a b Z hZ).2)

omit [NeZero l] in
/-- The conditional failure bound is monotone in the bad set, on the conditioning event. -/
private theorem runCmp_condFail_mono {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {A S S' : Set Ω} {D : ℝ} (h : CondFail l μ A S D) (hS : ∀ ω ∈ A, ω ∈ S' → ω ∈ S) :
    CondFail l μ A S' D :=
  le_trans (measure_mono (show A ∩ S' ⊆ A ∩ S from fun ω hω => ⟨hω.1, hS ω hω.1 hω.2⟩)) h

/-- (6.1) with tolerance `η` implies (6.1) with every larger tolerance, between nodes in time
order. -/
private theorem runCmp_massPair_mono {dv du : RespData l} {v u η η' : ℝ}
    (h : MassPair dv du v u η) (hη : η ≤ η') (hvu : v ≤ u) : MassPair dv du v u η' :=
  fun a => (h a).trans (mul_le_mul_of_nonneg_right hη (by linarith))

/-- `p_V = 1 + log V ≥ 1`. -/
private theorem runCmp_pVol_one : 1 ≤ pVol l := by
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne l)
  have := Real.log_nonneg (one_le_pow₀ (n := 2) hl1)
  unfold pVol
  linarith

/-- Minkowski's inequality for the `ℓ²` norm over a finite set of sites. -/
private theorem runCmp_l2_triangle {ι : Type*} (s : Finset ι) (u v : ι → ℂ) :
    Real.sqrt (∑ a ∈ s, ‖u a + v a‖ ^ 2) ≤
      Real.sqrt (∑ a ∈ s, ‖u a‖ ^ 2) + Real.sqrt (∑ a ∈ s, ‖v a‖ ^ 2) := by
  have h := Real.Lp_add_le_of_nonneg (p := 2) s (f := fun a => ‖u a‖) (g := fun a => ‖v a‖)
    (by norm_num) (fun _ _ => norm_nonneg _) (fun _ _ => norm_nonneg _)
  simp only [Real.rpow_two, Real.sqrt_eq_rpow] at h ⊢
  refine le_trans (Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ => by positivity) ?_
    (by norm_num)) h
  exact Finset.sum_le_sum fun a _ => pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2

/-- The node times of a run are in order. -/
private theorem runCmp_t_mono {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]
    (r : Run l n Ωs) {a b : ℕ} (h : a ≤ b) : r.t a ≤ r.t b :=
  chain_time_mono r.g (Nat.add_le_add_left h r.k₀)

/-- Between two nodes of a run the mass at a site changes by `e^{−(t−t′)}` times the square of
the ratio of `y`, since `h = γ²e^{−t}`. -/
private theorem runCmp_mass_ratio {n : ℕ} {Ωs : Fin (n + 1) → Type}
    [∀ k, MeasurableSpace (Ωs k)] (r : Run l n Ωs) (hγ : 0 < r.γ)
    (ω : GridSpace (Site l) n Ωs) (j j' : ℕ) (a : Site l) (hy : 0 < (r.dat ω j').y a) :
    (r.dat ω j).mass a / (r.dat ω j').mass a =
      Real.exp (-(r.t j - r.t j')) * ((r.dat ω j).y a / (r.dat ω j').y a) ^ 2 := by
  have e1 : (r.dat ω j).mass a =
      r.γ * Real.exp (-r.t j) / (1 / r.γ) * (r.dat ω j).y a ^ 2 := rfl
  have e2 : (r.dat ω j').mass a =
      r.γ * Real.exp (-r.t j') / (1 / r.γ) * (r.dat ω j').y a ^ 2 := rfl
  have e3 : Real.exp (-(r.t j - r.t j')) = Real.exp (-r.t j) / Real.exp (-r.t j') := by
    rw [← Real.exp_sub]
    ring_nf
  rw [e1, e2, e3]
  have := Real.exp_pos (-r.t j')
  field_simp

/-- (6.1) along the run at `η_st/2` (row Ma), from `spatial_massDrift_resp'`. -/
theorem run_mass (qin εi Kf Cm ym ρ₀ b B κm κp aH κm' κp' : ℝ) (low : Finset ℕ)
    (K : ℕ → ℝ) : RunMass' qin εi Kf Cm ym ρ₀ b B κm κp aH κm' κp' low K := by
  intro q J Ac KV K40 ηst D hq0 hq1 hJ hA hη hη8 hD
  obtain ⟨CY, hCY, AF0, hM⟩ :=
    i9_massEvent qin εi Kf Cm ym ρ₀ b B κm κp aH κm' κp' low K q J Ac KV K40 D ⟨hq0, hq1⟩ hJ hA
      hD
  have hJ0 : 0 < J := by linarith
  refine ⟨((ηst / 2) / (4 * CY * J + 1)) ^ 2, by positivity, AF0, fun AF hAF => ?_⟩
  obtain ⟨N0, hN0⟩ := hM AF hAF
  refine ⟨N0, fun l _ n Ωs _ P _ r Ng i ei m G Gs τ A hgp hCR => ?_⟩
  have e1 := hN0 l n Ωs P r Ng N0 D _ i ei ηst m G Gs τ A hCR.1.1.2.2.2.1 hgp hCR
  obtain ⟨⟨hsz, -, -, -, hvol, -⟩, -⟩ := hCR
  have hγ := hsz.1
  have hX : pVol l * r.γ ≤ ((ηst / 2) / (4 * CY * J + 1)) ^ 2 := (le_div_iff₀ hγ).1 hvol
  have hη0 := i9_small2 hCY.le hJ hγ.le runCmp_pVol_one (by linarith : 0 ≤ ηst / 2) hX
  refine runCmp_condFail_mono e1 fun ω _ ⟨j, hj, hal, hbad⟩ => ?_
  push Not at hbad
  obtain ⟨j', hj', hb⟩ := hbad
  exact ⟨j', j, hj', hj, hal, fun hmp =>
    hb (runCmp_massPair_mono hmp hη0 (runCmp_t_mono r hj'))⟩

/-- (7.18) along the run for every `D₁ > 0` (row Wi), from `spatial_massDrift_resp'`
and `h_t/h_{t′} = e^{−(t−t′)}`, with `Im ν > 0` at the alive nodes. -/
theorem run_window (qin εi Kf Cm ym ρ₀ b B κm κp aH κm' κp' : ℝ) (low : Finset ℕ)
    (K : ℕ → ℝ) (hq : 0 ≤ qin) :
    RunWindow' qin εi Kf Cm ym ρ₀ b B κm κp aH κm' κp' low K := by
  intro q J Ac KV K40 ηst D D1 hq0 hq1 hJ hA hη hη8 hD hD1
  obtain ⟨CY, hCY, AF0, hM⟩ :=
    i9_massEvent qin εi Kf Cm ym ρ₀ b B κm κp aH κm' κp' low K q J Ac KV K40 D ⟨hq0, hq1⟩ hJ hA
      hD
  obtain ⟨AFr, hroot⟩ := i9_rootDom ⟨q, J, Ac, KV, K40⟩ hq1 hq0.le aH
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hJ0 : 0 < J := by linarith
  have hc0 : 0 < Real.log 2 / (1 + D1) := div_pos hl2 (by linarith)
  refine ⟨((Real.log 2 / (1 + D1)) / (4 * CY * J + 1)) ^ 2, by positivity, max AF0 AFr,
    fun AF hAF => ?_⟩
  obtain ⟨N0, hN0⟩ := hM AF (le_trans (le_max_left _ _) hAF)
  obtain ⟨N3, h3⟩ := hroot AF (le_trans (le_max_right _ _) hAF)
  refine ⟨max N0 N3, fun l _ n Ωs _ P _ r Ng i ei m G Gs τ A hgp hCR => ?_⟩
  obtain ⟨⟨hsz, hE, -, hbm, hvol, ht0, hi0, hgn, -, -, -, halive, -, -, -, -⟩, -, -, -, -,
    hroot0⟩ := id hCR
  have hN := hsz.2.2.2.1
  have e1 := hN0 l n Ωs P r Ng (max N0 N3) D _ i ei ηst m G Gs τ A
    ((le_max_left _ _).trans hN) hgp hCR
  have hrd := h3 l n Ωs r Ng D A (i9_sizesAF hsz ((le_max_right _ _).trans hN) le_rfl) hE hgp
    hbm (by rw [ht0]; exact hi0) hgn (fun ω hω => by rw [ht0]; exact hroot0 ω hω)
  have hy : ∀ ω ∈ A, ∀ j, (r.st ω j).1 = true → ∀ a, 0 < (r.dat ω j).y a := fun ω hω j hal =>
    i9_y_pos (hbm ω).1 hsz.1 (hrd ω hω j hal)
  have hγ := hsz.1
  have hX : pVol l * r.γ ≤ ((Real.log 2 / (1 + D1)) / (4 * CY * J + 1)) ^ 2 :=
    (le_div_iff₀ hγ).1 hvol
  have hη0 := i9_small2 hCY.le hJ hγ.le runCmp_pVol_one hc0.le hX
  have hη00 : 0 ≤ 2 * CY * (Real.sqrt ((1 + Real.log ((l : ℝ) ^ 2)) * J * r.γ) +
      J * Real.sqrt r.γ) := by positivity
  refine runCmp_condFail_mono e1 fun ω hω ⟨j, hj, hal, hbad⟩ => ?_
  push Not at hbad
  obtain ⟨j', hj', hD', y, hy'⟩ := hbad
  have hal' : (r.st ω j').1 = true := by
    rcases hj'.eq_or_lt with rfl | hlt
    · exact hal
    · exact (halive ω j' (lt_of_lt_of_le hlt hj)).1
  refine ⟨j', j, hj', hj, hal, fun hmp => ?_⟩
  have hyj := hy ω hω j hal y
  have hyj' := hy ω hω j' hal' y
  have hu : 0 < (r.dat ω j).y y / (r.dat ω j').y y := div_pos hyj hyj'
  have hm := hmp y
  rw [runCmp_mass_ratio r hγ ω j j' y hyj', Real.log_mul (Real.exp_pos _).ne'
    (pow_pos hu 2).ne', Real.log_exp, Real.log_pow] at hm
  have hΔ0 : 0 ≤ r.t j - r.t j' := sub_nonneg.2 (runCmp_t_mono r hj')
  have hlog : |2 * Real.log ((r.dat ω j).y y / (r.dat ω j').y y)| ≤ Real.log 2 := by
    have h1 : |2 * Real.log ((r.dat ω j).y y / (r.dat ω j').y y)| ≤
        2 * CY * (Real.sqrt ((1 + Real.log ((l : ℝ) ^ 2)) * J * r.γ) + J * Real.sqrt r.γ) *
          (1 + (r.t j - r.t j')) := by
      refine le_trans (le_of_eq ?_) hm
      congr 1
      push_cast
      ring
    refine h1.trans ?_
    have h2 : 2 * CY * (Real.sqrt ((1 + Real.log ((l : ℝ) ^ 2)) * J * r.γ) +
        J * Real.sqrt r.γ) * (1 + (r.t j - r.t j')) ≤ Real.log 2 / (1 + D1) * (1 + D1) :=
      mul_le_mul hη0 (by linarith) (by linarith) hc0.le
    rwa [div_mul_cancel₀ _ (by linarith : (1 + D1) ≠ 0)] at h2
  rw [abs_le] at hlog
  refine absurd (hy' ?_) (not_lt.2 ?_)
  · rw [← Real.log_le_log_iff (by norm_num) hu, one_div, Real.log_inv]
    linarith [hlog.1]
  · rw [← Real.log_le_log_iff hu (by norm_num)]
    linarith [hlog.2]

/-- (9.2) along the run at `e_f` (row E), from `spatial_empiricalLine_resp'` and the
entrance (9.2) at `e_i ≤ e_f/2` on `A`; `ℓ_t ≥ ℓ_0`. -/
theorem run_emp (qin εi Kf Cm ym ρ₀ b B κm κp aH κm' κp' : ℝ) (low : Finset ℕ)
    (K : ℕ → ℝ) (hρ : 0 < ρ₀ ∧ ρ₀ ≤ 1 / 16) :
    RunEmp' qin εi Kf Cm ym ρ₀ b B κm κp aH κm' κp' low K := by
  intro q J Ac KV K40 ηst D ef hq0 hq1 hJ hA hη hη8 hD hef
  obtain ⟨CE, cvE, hCE, hcvE, AF0, hEv⟩ :=
    i9_empEvent qin εi Kf Cm ym ρ₀ b B κm κp aH κm' κp' low K q J Ac KV K40 D ⟨hq0, hq1⟩ hJ hA
      ⟨hρ.1, by linarith [hρ.2]⟩ hD
  refine ⟨min cvE ((ef / (4 * CE)) ^ 2), lt_min hcvE (by positivity), AF0, fun AF hAF => ?_⟩
  obtain ⟨N0, hN0⟩ := hEv AF hAF
  refine ⟨N0, fun l _ n Ωs _ P _ r Ng i ei m G Gs τ A hgp hei hCR => ?_⟩
  have e1 := hN0 l n Ωs P r Ng N0 D _ i ei ηst m G Gs τ A hCR.1.1.2.2.2.1 (min_le_left _ _) hgp
    hCR
  obtain ⟨⟨hsz, -, -, -, hvol, -, -, -, -, -, -, -, -, -, hent0, -⟩, -, -, -, -, -⟩ := id hCR
  have hent : ∀ ω ∈ A, EmpErr (r.dat ω 0) m ρ₀ ei := fun ω hω => (hent0 ω hω).2.2.1.2.2
  have hell : ∀ ω j, ellOf (r.dat ω j) = Spatial.ellAt (1 / r.γ) (r.t j) := fun ω j =>
    empiricalLineRun_ellOf (r.H0 ω) r.E hsz.1 _
  have hγ := hsz.1
  have hX : pVol l * r.γ ≤ (ef / (4 * CE)) ^ 2 :=
    ((le_div_iff₀ hγ).1 hvol).trans (min_le_right _ _)
  have hsq : CE * Real.sqrt ((1 + Real.log ((l : ℝ) ^ 2)) * r.γ) ≤ ef / 4 := by
    have h1 : Real.sqrt ((1 + Real.log ((l : ℝ) ^ 2)) * r.γ) ≤ ef / (4 * CE) := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ ef / (4 * CE))]
      exact Real.sqrt_le_sqrt hX
    calc CE * Real.sqrt ((1 + Real.log ((l : ℝ) ^ 2)) * r.γ) ≤ CE * (ef / (4 * CE)) :=
        mul_le_mul_of_nonneg_left h1 hCE.le
      _ = ef / 4 := by field_simp
  refine runCmp_condFail_mono e1 fun ω hω ⟨j, hj, hal, hbad⟩ => ?_
  unfold EmpErr at hbad
  push Not at hbad
  obtain ⟨x₀, y₀, R, hR, hlt⟩ := hbad
  refine ⟨j, hj, hal, x₀, y₀, R, hR, ?_⟩
  by_contra hle
  push Not at hle
  have hRn : (0 : ℝ) ≤ R := Nat.cast_nonneg R
  have ht : r.t 0 ≤ r.t j := runCmp_t_mono r (Nat.zero_le j)
  have hℓ : ellOf (r.dat ω 0) ≤ ellOf (r.dat ω j) := by
    rw [hell, hell]
    unfold Spatial.ellAt
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) (by positivity)
  have h0 := hent ω hω x₀ y₀ R ((mul_le_mul_of_nonneg_left hℓ hρ.1.le).trans hR)
  have htri := runCmp_l2_triangle (sqrW x₀ y₀ R) (fun a => (r.dat ω j).ν a - (r.dat ω 0).ν a)
    (fun a => (r.dat ω 0).ν a - m)
  simp only [sub_add_sub_cancel] at htri
  nlinarith [hlt, hle, h0, htri, hsq, hei, mul_le_mul_of_nonneg_right hsq hRn,
    mul_le_mul_of_nonneg_right hei hRn]

/-- The gap along the run at `(q + max(q_in, q²))/2` (row Ga), from
`spatial_gapLine_resp` at `q₀ = q_in`. -/
theorem run_gap (qin εi Kf Cm ym ρ₀ b B κm κp aH κm' κp' : ℝ) (low : Finset ℕ)
    (K : ℕ → ℝ) (hq : 0 ≤ qin) : RunGap' qin εi Kf Cm ym ρ₀ b B κm κp aH κm' κp' low K := by
  intro q J Ac KV K40 ηst D hqq hq1 hJ hA hη hη8 hD
  obtain ⟨Cs, CQ, hCs, hCQ, AF0, hGa⟩ :=
    i9_gapEvent qin εi Kf Cm ym ρ₀ b B κm κp aH κm' κp' low K q J Ac KV K40 D ⟨hq, hqq, hq1⟩ hJ
      hA hD
  have hJ0 : 0 < J := by linarith
  have hq0 : 0 < q := by linarith
  have hM : max qin (q ^ 2) < q := max_lt hqq (by nlinarith [mul_pos hq0 (sub_pos.2 hq1)])
  have hS : 0 < Cs * J + CQ * Ac * J ^ (1 / 4 : ℝ) := by
    have : 0 < J ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hJ0 _
    have : 0 < Ac := by linarith
    positivity
  refine ⟨((q - max qin (q ^ 2)) / (4 * (Cs * J + CQ * Ac * J ^ (1 / 4 : ℝ)))) ^ 2,
    pow_pos (div_pos (by linarith) (by positivity)) 2, AF0, fun AF hAF => ?_⟩
  obtain ⟨N0, hN0⟩ := hGa AF hAF
  refine ⟨N0, fun l _ n Ωs _ P _ r Ng i ei m G Gs τ A hgp hCR => ?_⟩
  have e1 := hN0 l n Ωs P r Ng N0 D _ i ei ηst m G Gs τ A hCR.1.1.2.2.2.1 hgp hCR
  obtain ⟨⟨hsz, -, -, -, hvol, -⟩, -⟩ := hCR
  have hγ := hsz.1
  have hX : pVol l * r.γ ≤ ((q - max qin (q ^ 2)) / (4 * (Cs * J + CQ * Ac *
      J ^ (1 / 4 : ℝ)))) ^ 2 := (le_div_iff₀ hγ).1 hvol
  have hs : Real.sqrt ((1 + Real.log ((l : ℝ) ^ 2)) * r.γ) ≤
      (q - max qin (q ^ 2)) / (4 * (Cs * J + CQ * Ac * J ^ (1 / 4 : ℝ))) := by
    rw [← Real.sqrt_sq (by have := hM; positivity :
      0 ≤ (q - max qin (q ^ 2)) / (4 * (Cs * J + CQ * Ac * J ^ (1 / 4 : ℝ))))]
    exact Real.sqrt_le_sqrt hX
  have hsγ : Real.sqrt r.γ ≤ Real.sqrt ((1 + Real.log ((l : ℝ) ^ 2)) * r.γ) := by
    have hp : 1 ≤ 1 + Real.log ((l : ℝ) ^ 2) := runCmp_pVol_one
    exact Real.sqrt_le_sqrt (by have := mul_le_mul_of_nonneg_right hp hγ.le; linarith)
  have hJ4 : 0 ≤ J ^ (1 / 4 : ℝ) := Real.rpow_nonneg hJ0.le _
  have hAc0 : 0 < Ac := by linarith
  have hbound : Cs * J * Real.sqrt r.γ + CQ * Ac * J ^ (1 / 4 : ℝ) *
      Real.sqrt ((1 + Real.log ((l : ℝ) ^ 2)) * r.γ) ≤ (q - max qin (q ^ 2)) / 4 := by
    calc Cs * J * Real.sqrt r.γ + CQ * Ac * J ^ (1 / 4 : ℝ) *
          Real.sqrt ((1 + Real.log ((l : ℝ) ^ 2)) * r.γ)
        ≤ Cs * J * Real.sqrt ((1 + Real.log ((l : ℝ) ^ 2)) * r.γ) + CQ * Ac * J ^ (1 / 4 : ℝ) *
          Real.sqrt ((1 + Real.log ((l : ℝ) ^ 2)) * r.γ) :=
          by have := mul_le_mul_of_nonneg_left hsγ (by positivity : 0 ≤ Cs * J); linarith
      _ = (Cs * J + CQ * Ac * J ^ (1 / 4 : ℝ)) *
          Real.sqrt ((1 + Real.log ((l : ℝ) ^ 2)) * r.γ) := by ring
      _ ≤ (Cs * J + CQ * Ac * J ^ (1 / 4 : ℝ)) *
          ((q - max qin (q ^ 2)) / (4 * (Cs * J + CQ * Ac * J ^ (1 / 4 : ℝ)))) :=
          mul_le_mul_of_nonneg_left hs hS.le
      _ = (q - max qin (q ^ 2)) / 4 := by field_simp
  refine runCmp_condFail_mono e1 fun ω hω ⟨j, hj, hal, hbad⟩ => ?_
  refine ⟨j, hj, hal, fun hop => hbad ?_⟩
  have hx0 : 0 ≤ r.t j - r.t 0 := sub_nonneg.2 (runCmp_t_mono r (Nat.zero_le j))
  have he0 : 0 < Real.exp (-(r.t j - r.t 0)) := Real.exp_pos _
  have he1 : Real.exp (-(r.t j - r.t 0)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  set e := Real.exp (-(r.t j - r.t 0)) with he
  have h1 : e * qin ≤ e * max qin (q ^ 2) := mul_le_mul_of_nonneg_left (le_max_left _ _) he0.le
  have h2 : (1 - e) * q ^ 2 ≤ (1 - e) * max qin (q ^ 2) :=
    mul_le_mul_of_nonneg_left (le_max_right _ _) (by linarith)
  have h3 : (1 - e) * (Cs * J * Real.sqrt r.γ) ≤ Cs * J * Real.sqrt r.γ := by
    have : 0 ≤ e * (Cs * J * Real.sqrt r.γ) := by positivity
    linarith
  have hb0 : 0 ≤ e * qin + (1 - e) * (q ^ 2 + Cs * J * Real.sqrt r.γ) +
      CQ * Ac * J ^ (1 / 4 : ℝ) * Real.sqrt ((1 + Real.log ((l : ℝ) ^ 2)) * r.γ) :=
    add_nonneg (add_nonneg (mul_nonneg he0.le hq) (mul_nonneg (by linarith) (by positivity)))
      (by positivity)
  have hb1 : e * qin + (1 - e) * (q ^ 2 + Cs * J * Real.sqrt r.γ) +
      CQ * Ac * J ^ (1 / 4 : ℝ) * Real.sqrt ((1 + Real.log ((l : ℝ) ^ 2)) * r.γ) ≤
        (q + max qin (q ^ 2)) / 2 := by
    have : e * qin + (1 - e) * (q ^ 2 + Cs * J * Real.sqrt r.γ) +
        CQ * Ac * J ^ (1 / 4 : ℝ) * Real.sqrt ((1 + Real.log ((l : ℝ) ^ 2)) * r.γ) =
        e * qin + (1 - e) * q ^ 2 + (1 - e) * (Cs * J * Real.sqrt r.γ) +
        CQ * Ac * J ^ (1 / 4 : ℝ) * Real.sqrt ((1 + Real.log ((l : ℝ) ^ 2)) * r.γ) := by ring
    rw [this]
    nlinarith [hbound, hM]
  intro x
  exact (hop x).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hb0 hb1 2)
    (Finset.sum_nonneg fun _ _ => by positivity))

/-- The cell masses along the run on every grid comparable at `(κ′₋, κ′₊) ⊆ κ″` (row M1),
from `run_emp` at `e_f = e_geo` and `cells_M1` at every alive node. -/
theorem run_cells (qin εi Kf Cm ym ρ₀ b B κm κp aH κm' κp' : ℝ) (low : Finset ℕ)
    (K : ℕ → ℝ) (hym : 0 < ym) (hκ : 0 < κm ∧ κm ≤ κp) (hρ : 0 < ρ₀ ∧ ρ₀ ≤ 1 / 16) :
    RunCells' qin εi Kf Cm ym ρ₀ b B κm κp aH κm' κp' low K := by
  have hmm := i9_masses ym Cm κm κp hym hκ.1
  refine ⟨mloM1 ym κm, mhiM1 ym Cm κm κp, hmm.1, hmm.2, ?_⟩
  intro q J Ac KV K40 ηst D hq0 hq1 hJ hA hη hη8 hD
  have hge := egeo_pos (κp := κp) hym hκ.1
  obtain ⟨cvE, hcvE, AFe, hEm⟩ := run_emp qin εi Kf Cm ym ρ₀ b B κm κp aH κm' κp' low K hρ q J
    Ac KV K40 ηst D (egeo ym κm κp) hq0 hq1 hJ hA hη hη8 hD hge
  refine ⟨cvE, hcvE, max AFe D, fun AF hAF => ?_⟩
  obtain ⟨N2, h2⟩ := hEm AF (le_trans (le_max_left _ _) hAF)
  have hAD : D ≤ AF := le_trans (le_max_right _ _) hAF
  refine ⟨N2, fun l _ n Ωs _ P _ r Ng i ei m G Gs τ A hgp hCR => ?_⟩
  obtain ⟨⟨hsz, -, -, -, -, -, -, -, -, -, -, -, hwin, -, hent, -⟩, hei, hk1, hk2, hk3, -⟩ :=
    id hCR
  have e1 := h2 l n Ωs P r Ng i ei m G Gs τ A hgp hei hCR
  have hw0 : 0 < kapW κm := lt_min hκ.1 (by norm_num)
  have hE4 : (4 : ℝ) ≤ kapE κp := le_max_right _ _
  have hnode : ∀ ω ∈ A, ∀ j ≤ τ ω, EmpErr (r.dat ω j) m ρ₀ (egeo ym κm κp) →
      ∀ G' : Spatial.CellGrid l, G'.Comparable κm' κp' (ellOf (r.dat ω j)) → ∀ I,
        mloM1 ym κm ≤ G'.cellMass (r.dat ω j).mass I ∧
          G'.cellMass (r.dat ω j).mass I ≤ mhiM1 ym Cm κm κp := by
    intro ω hω j hj hem G' hG' I
    have hhpos : 0 < (r.dat ω j).h := by
      change 0 < r.γ * Real.exp (-r.t j) / (1 / r.γ)
      have := hsz.1
      positivity
    have hell : ellOf (r.dat ω j) = Spatial.ellAt (1 / r.γ) (r.t j) :=
      empiricalLineRun_ellOf (r.H0 ω) r.E hsz.1 _
    have hℓ1 : 1 ≤ ellOf (r.dat ω j) := by
      rw [hell]
      exact i9_ell_one hsz.1 hsz.2.1 (chain_time_nonneg r.g _)
    exact cells_M1 ym Cm κm κp ρ₀ hym hκ hρ l (r.dat ω j) m (egeo ym κm κp) G' hhpos hℓ1
      (by rw [hell]; exact hwin ω j hj) (hent ω hω).2.2.1.1 (hent ω hω).2.2.1.2.1 le_rfl hem
      (i9_comp_mono G' (κa := κm') (κb := κp') (by linarith) (by linarith) (by linarith) hG') I
  refine runCmp_condFail_mono e1 fun ω hω ⟨j, hj, hal, hbad⟩ => ?_
  exact ⟨j, hj, hal, fun hem => hbad (hnode ω hω j hj hem)⟩

end RunEvents

end Anderson2D.Flow
