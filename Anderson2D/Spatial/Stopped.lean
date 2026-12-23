module

public import Anderson2D.Spatial.TestsDet
public import Anderson2D.Grid.Restart
public import Anderson2D.Grid.Azuma
public import Anderson2D.Flow.GridStep
public import Anderson2D.Flow.StopRun
public import Anderson2D.Spatial.StoppedSteps

/-!
# (6.3) on the node grid

The comparison (6.3) of §6.2.4–§6.2.5 for a track adapted to the grid past, with the step
decomposition and bounds before a stopping index, conditional on an entrance event.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid

noncomputable section

namespace Anderson2D.Spatial

/-- The number of minimal offsets at level `e`: `|testOffs nd e| ≤ 4·4^{nd}`. -/
private theorem stopped_offs_card (nd e : ℕ) : ((testOffs nd e).card : ℝ) ≤ 4 * 4 ^ nd := by
  have hR : ((2 ^ (nd - e) : ℤ) / 2) = ((2 ^ (nd - e) / 2 : ℕ) : ℤ) := by push_cast; rfl
  have hc : (Finset.Icc (-((2 ^ (nd - e) : ℤ) / 2)) ((2 ^ (nd - e) : ℤ) / 2)).card =
      2 * (2 ^ (nd - e) / 2) + 1 := by
    rw [Int.card_Icc, hR]; omega
  have h2 : 2 * (2 ^ (nd - e) / 2) + 1 ≤ 2 * 2 ^ nd := by
    have h3 : 2 * (2 ^ (nd - e) / 2) ≤ 2 ^ (nd - e) := Nat.mul_div_le _ _
    have h4 : 2 ^ (nd - e) ≤ 2 ^ nd := Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _)
    have h5 : 1 ≤ 2 ^ nd := Nat.one_le_two_pow
    omega
  unfold testOffs
  rw [Finset.card_product, hc]
  have h6 : ((2 * (2 ^ (nd - e) / 2) + 1 : ℕ) : ℝ) ≤ 2 * 2 ^ nd := by exact_mod_cast h2
  have h7 : (0 : ℝ) ≤ ((2 * (2 ^ (nd - e) / 2) + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  have : (2 * (2 : ℝ) ^ nd) * (2 * 2 ^ nd) = 4 * 4 ^ nd := by
    rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]; ring
  rw [Nat.cast_mul]
  calc _ ≤ (2 * (2 : ℝ) ^ nd) * (2 * 2 ^ nd) := mul_le_mul h6 h6 h7 (by positivity)
    _ = 4 * 4 ^ nd := this

/-- The numerical closing of the second-chaos budget: with `θ = 1/(4096N^{11})`,
`N_max ≤ a N`, `1 ≤ V ≤ N` and `30aN^{3+D}e^{−N/2^{27}} ≤ 1`:
`N_max·5V²·2e^{−θ²N^{24}/8} ≤ V^{−D}/3`. -/
private theorem stopped_dd_num {a D N V Nmax : ℝ} (ha : 0 < a) (hD : 0 < D) (hN : 1 ≤ N)
    (hV : 1 ≤ V)
    (hVN : V ≤ N) (hNm : Nmax ≤ a * N)
    (hpe : 30 * a * N ^ (3 + D) * Real.exp (-(1 / 2 ^ 27) * N) ≤ 1) :
    Nmax * (5 * V ^ 2 * (2 * Real.exp (-((1 / (4096 * N ^ 11)) ^ 2 * N ^ 24) / 8))) ≤
      V ^ (-D) / 3 := by
  have hN0 : 0 < N := by linarith
  have hV0 : 0 < V := by linarith
  have he1 : -((1 / (4096 * N ^ 11)) ^ 2 * N ^ 24) / 8 = -(1 / 2 ^ 27) * N ^ 2 := by
    field_simp; ring
  have he2 : Real.exp (-(1 / 2 ^ 27) * N ^ 2) ≤ Real.exp (-(1 / 2 ^ 27) * N) := by
    refine Real.exp_le_exp.2 ?_
    have : N ≤ N ^ 2 := by nlinarith
    nlinarith
  rw [he1]
  set E := Real.exp (-(1 / 2 ^ 27) * N) with hE
  have hE0 : 0 ≤ E := (Real.exp_pos _).le
  have h1 : Nmax * (5 * V ^ 2 * (2 * Real.exp (-(1 / 2 ^ 27) * N ^ 2))) ≤
      a * N * (5 * N ^ 2 * (2 * E)) := by
    have hV2 : V ^ 2 ≤ N ^ 2 := pow_le_pow_left₀ hV0.le hVN 2
    have hx : 0 ≤ 5 * V ^ 2 * (2 * Real.exp (-(1 / 2 ^ 27) * N ^ 2)) := by positivity
    calc _ ≤ a * N * (5 * V ^ 2 * (2 * Real.exp (-(1 / 2 ^ 27) * N ^ 2))) :=
          mul_le_mul_of_nonneg_right hNm hx
      _ ≤ a * N * (5 * N ^ 2 * (2 * E)) := by gcongr
  have hND : N ^ (3 + D) = N ^ 3 * N ^ D := by
    rw [Real.rpow_add hN0, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hVD : N ^ (-D) ≤ V ^ (-D) := Real.rpow_le_rpow_of_nonpos hV0 hVN (by linarith)
  have hNDp : 0 < N ^ D := Real.rpow_pos_of_pos hN0 D
  have hNinv : N ^ (-D) = 1 / N ^ D := by rw [Real.rpow_neg hN0.le, one_div]
  have h2 : a * N * (5 * N ^ 2 * (2 * E)) ≤ N ^ (-D) / 3 := by
    rw [hNinv, div_div, le_div_iff₀ (by positivity)]
    rw [hND] at hpe
    have : a * N * (5 * N ^ 2 * (2 * E)) * (N ^ D * 3) = 30 * a * (N ^ 3 * N ^ D) * E := by ring
    rw [this]; exact hpe
  linarith
/-- `(D M D w)_p = (M(D w))_p d_p` for `D = diag(c)^{−1/2}`. -/
private theorem stopped_diag_mulVec {κ : Type} [Fintype κ] [DecidableEq κ]
    (M : Matrix κ κ ℝ) (c w : κ → ℝ) (p : κ) :
    ((diagonal (fun a => 1 / Real.sqrt (c a)) * M * diagonal (fun a => 1 / Real.sqrt (c a))) *ᵥ
      w) p = (M *ᵥ fun b => w b / Real.sqrt (c b)) p / Real.sqrt (c p) := by
  simp only [mulVec, dotProduct, mul_diagonal, diagonal_mul, Finset.sum_div]
  refine Finset.sum_congr rfl fun b _ => ?_
  ring

/-- The normalized bilinear test is a quadratic form of the normalized matrix:
`∑_{ab} f_a c_a^{−1/2} N_{ab} h_b c_b^{−1/2} = f·(D N D h)`. -/
private theorem stopped_diag_bil {κ : Type} [Fintype κ] [DecidableEq κ]
    (N : Matrix κ κ ℝ) (c f h : κ → ℝ) :
    ∑ a, ∑ b, f a / Real.sqrt (c a) * N a b * (h b / Real.sqrt (c b)) =
      f ⬝ᵥ ((diagonal (fun a => 1 / Real.sqrt (c a)) * N *
        diagonal (fun a => 1 / Real.sqrt (c a))) *ᵥ h) := by
  simp only [dotProduct, mulVec, mul_diagonal, diagonal_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

/-- The matrix tests of §6.2.4 on every piece fail with conditional probability at most
`V^{−D}/3`, at the radius `Z_n√v`, `Z_n² = 64(log(6(N_max + 1)V) + D log V)`. -/
private theorem stopped_opEvent {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type}
    [∀ k, MeasurableSpace (Ωs k)] (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)]
    (g : GridNodes n) {γ : ℝ} (hγ : 0 < γ) (x : ℝ) (k₀ : ℕ)
    (A : Set (GridSpace (Site l) n Ωs)) (hA : MeasurableSet[gridPast k₀] A)
    (τ : GridSpace (Site l) n Ωs → ℕ) (T : GridSpace (Site l) n Ωs → Track l)
    (B Bt : ℕ → Site l → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ)
    (hBtm : ∀ j y a b, Measurable[gridPast (k₀ + j)] fun ω => Bt j y ω a b)
    (hBt_sym : ∀ j y ω, (Bt j y ω)ᵀ = Bt j y ω)
    (hBt_on : ∀ ω ∈ A, ∀ j y, j < τ ω → Bt j y ω = B j y ω)
    (hBt_off : ∀ ω j y, ¬ (ω ∈ A ∧ j < τ ω) → Bt j y ω = 0)
    (hcJm : ∀ k a, Measurable[gridPast (k₀ + k)] fun ω => ((T ω).dat k).c a)
    (u : ℕ → ℕ) (humJ : ∀ J, u J ≤ u (J + 1)) (hun : ∀ J, k₀ + u J ≤ n) (Nmax : ℕ)
    (s : ℕ → ℝ) (hΔ : ∀ j, 0 ≤ s (j + 1) - s j)
    (hlen : ∀ J < Nmax, s (u (J + 1)) - s (u J) ≤ 2) {v : ℝ} (hv : 0 < v)
    (hmat : ∀ ω ∈ A, ∀ J < Nmax, ∀ j, u J ≤ j → j < u (J + 1) → j < τ ω →
      ∀ w : Site l → ℝ, g.stepVarN γ (k₀ + j) * ∑ y, ∑ a,
        ((B j y ω *ᵥ fun b => w b / Real.sqrt (((T ω).dat (u J)).c b)) a /
          Real.sqrt (((T ω).dat (u J)).c a)) ^ 2 ≤ 16 * v * (s (j + 1) - s j) * ∑ a, w a ^ 2)
    {D : ℝ} (hD : 0 < D) :
    gridMeasure P (A ∩ {ω | ∃ J < Nmax, ∃ k, k₀ + u J ≤ k ∧ k ≤ k₀ + u (J + 1) ∧
      ∃ w : Site l → ℝ, Real.sqrt (64 * (Real.log (6 * (Nmax + 1) * (l : ℝ) ^ 2) +
        D * Real.log ((l : ℝ) ^ 2))) * Real.sqrt v * ∑ p, w p ^ 2 <
      |w ⬝ᵥ ((∑ i ∈ Finset.range k, (boxInd x (drawAt ω i) * Real.sqrt (g.stepVarN γ i)) •
        ∑ y, drawAt ω i y • (if k₀ + u J ≤ i ∧ i < k₀ + u (J + 1) then
          diagonal (fun a => 1 / Real.sqrt (((T ω).dat (u J)).c a)) * Bt (i - k₀) y ω *
            diagonal (fun a => 1 / Real.sqrt (((T ω).dat (u J)).c a)) else 0)) *ᵥ w)|}) ≤
      ENNReal.ofReal (((l : ℝ) ^ 2) ^ (-D) / 3) * gridMeasure P A := by
  classical
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne l)
  set V : ℝ := (l : ℝ) ^ 2 with hV
  have hV1 : 1 ≤ V := by nlinarith
  have hV0 : 0 < V := by linarith
  have hcardS : (Fintype.card (Site l) : ℝ) = V := by
    simp [Site, ZMod.card, hV, sq]
  set Zn : ℝ := Real.sqrt (64 * (Real.log (6 * (Nmax + 1) * V) + D * Real.log V)) with hZn
  have hσ : 0 < Real.sqrt (32 * v) := Real.sqrt_pos.2 (by positivity)
  have hZn0 : 0 ≤ Zn := Real.sqrt_nonneg _
  have hr : 0 ≤ Zn * Real.sqrt v := by positivity
  have hN0' : (0 : ℝ) ≤ Nmax := Nat.cast_nonneg _
  have hlog6 : 0 ≤ Real.log (6 * (Nmax + 1) * V) :=
    Real.log_nonneg (by nlinarith)
  have hlogV : 0 ≤ Real.log V := Real.log_nonneg hV1
  have hZn2 : Zn ^ 2 = 64 * (Real.log (6 * (Nmax + 1) * V) + D * Real.log V) :=
    Real.sq_sqrt (by positivity)
  have hwsplit : ∀ J, ∀ F : ℕ → ℝ, ∑ i ∈ Finset.range n,
      (if k₀ + u J ≤ i ∧ i < k₀ + u (J + 1) then F i else 0) =
        ∑ j ∈ Finset.Ico (u J) (u (J + 1)), F (k₀ + j) := by
    intro J F
    rw [← Finset.sum_range_add_sum_Ico _ (hun (J + 1))]
    have h0 : ∑ i ∈ Finset.Ico (k₀ + u (J + 1)) n,
        (if k₀ + u J ≤ i ∧ i < k₀ + u (J + 1) then F i else 0) = 0 :=
      Finset.sum_eq_zero fun i hi => by rw [Finset.mem_Ico] at hi; rw [if_neg (by omega)]
    rw [h0, add_zero, Finset.range_eq_Ico]
    exact stoppedSteps_window_sum F k₀ (u J) (u (J + 1)) (u (J + 1)) 0 (Nat.zero_le _)
      (humJ J) le_rfl
  have hsumΔ : ∀ a b, a ≤ b → ∑ j ∈ Finset.Ico a b, (s (j + 1) - s j) = s b - s a := by
    intro a b hab
    rw [Finset.sum_Ico_eq_sub _ hab, Finset.sum_range_sub, Finset.sum_range_sub]; ring
  have hone : ∀ J < Nmax, gridMeasure P (A ∩ {ω | ∃ k, k₀ + u J ≤ k ∧ k ≤ k₀ + u (J + 1) ∧
      ∃ w : Site l → ℝ, Zn * Real.sqrt v * ∑ p, w p ^ 2 <
      |w ⬝ᵥ ((∑ i ∈ Finset.range k, (boxInd x (drawAt ω i) * Real.sqrt (g.stepVarN γ i)) •
        ∑ y, drawAt ω i y • (if k₀ + u J ≤ i ∧ i < k₀ + u (J + 1) then
          diagonal (fun a => 1 / Real.sqrt (((T ω).dat (u J)).c a)) * Bt (i - k₀) y ω *
            diagonal (fun a => 1 / Real.sqrt (((T ω).dat (u J)).c a)) else 0)) *ᵥ w)|}) ≤
      ENNReal.ofReal (V ^ (-D) / (3 * (Nmax + 1))) * gridMeasure P A := by
    intro J hJ
    set Mb : ℕ → Site l → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ :=
      fun i y ω => if k₀ + u J ≤ i ∧ i < k₀ + u (J + 1) then
        diagonal (fun a => 1 / Real.sqrt (((T ω).dat (u J)).c a)) * Bt (i - k₀) y ω *
          diagonal (fun a => 1 / Real.sqrt (((T ω).dat (u J)).c a)) else 0 with hMb
    have hMm : ∀ i y a b, Measurable[gridPast i] fun ω => Mb i y ω a b := by
      intro i y a b
      by_cases hw : k₀ + u J ≤ i ∧ i < k₀ + u (J + 1)
      · simp only [hMb, if_pos hw, mul_diagonal, diagonal_mul]
        have hi : k₀ + (i - k₀) = i := by omega
        have h1 := hBtm (i - k₀) y a b
        rw [hi] at h1
        have h2 : ∀ a', Measurable[gridPast i] fun ω =>
            1 / Real.sqrt (((T ω).dat (u J)).c a') := fun a' =>
          (measurable_const.div ((hcJm (u J) a').sqrt)).mono
            (gridPast_mono (by omega)) le_rfl
        exact ((h2 a).mul h1).mul (h2 b)
      · simp only [hMb, if_neg hw]; exact measurable_const
    have hMs : ∀ i y ω, (Mb i y ω)ᵀ = Mb i y ω := by
      intro i y ω
      simp only [hMb]
      split_ifs
      · rw [transpose_mul, transpose_mul, diagonal_transpose, hBt_sym, mul_assoc]
      · exact transpose_zero
    have hM0 : ∀ i < k₀ + u J, ∀ y ω, Mb i y ω = 0 := by
      intro i hi y ω; simp only [hMb]; rw [if_neg (by omega)]
    have hcap : ∀ ω (w : Site l → ℝ), ∑ i ∈ Finset.range n, g.stepVarN γ i *
        ∑ y, ∑ p, (Mb i y ω *ᵥ w) p ^ 2 ≤ Real.sqrt (32 * v) ^ 2 * ∑ p, w p ^ 2 := by
      intro ω w
      have e : ∀ i, g.stepVarN γ i * ∑ y, ∑ p, (Mb i y ω *ᵥ w) p ^ 2 =
          if k₀ + u J ≤ i ∧ i < k₀ + u (J + 1) then g.stepVarN γ i * ∑ y, ∑ p,
            ((diagonal (fun a => 1 / Real.sqrt (((T ω).dat (u J)).c a)) * Bt (i - k₀) y ω *
              diagonal (fun a => 1 / Real.sqrt (((T ω).dat (u J)).c a))) *ᵥ w) p ^ 2
          else 0 := by
        intro i; simp only [hMb]; split_ifs <;> simp
      simp only [e]
      rw [hwsplit J, Real.sq_sqrt (by positivity)]
      have hw0 : 0 ≤ ∑ a, w a ^ 2 := Finset.sum_nonneg fun a _ => sq_nonneg _
      have hterm : ∀ j ∈ Finset.Ico (u J) (u (J + 1)), g.stepVarN γ (k₀ + j) * ∑ y, ∑ p,
          ((diagonal (fun a => 1 / Real.sqrt (((T ω).dat (u J)).c a)) * Bt (k₀ + j - k₀) y ω *
            diagonal (fun a => 1 / Real.sqrt (((T ω).dat (u J)).c a))) *ᵥ w) p ^ 2 ≤
          16 * v * (s (j + 1) - s j) * ∑ a, w a ^ 2 := by
        intro j hj
        rw [Finset.mem_Ico] at hj
        rw [Nat.add_sub_cancel_left]
        simp only [stopped_diag_mulVec]
        by_cases hc : ω ∈ A ∧ j < τ ω
        · simp only [hBt_on ω hc.1 j _ hc.2]
          exact hmat ω hc.1 J hJ j hj.1 hj.2 hc.2 w
        · simp only [hBt_off ω j _ hc, zero_mulVec, Pi.zero_apply, zero_div, ne_eq,
            OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero, mul_zero]
          have := hΔ j
          positivity
      refine (Finset.sum_le_sum hterm).trans ?_
      rw [← Finset.sum_mul, ← Finset.mul_sum, hsumΔ _ _ (humJ J)]
      have h2 := hlen J hJ
      have : 16 * v * (s (u (J + 1)) - s (u J)) ≤ 32 * v := by nlinarith
      exact mul_le_mul_of_nonneg_right this hw0
    have h := stoppedSteps_matTail P g hγ x (k₀ + u J) (k₀ + u (J + 1))
      (Nat.add_le_add_left (humJ J) k₀) (hun (J + 1)) Mb hMm hMs hM0 hσ hr hcap A
      (gridPast_mono (Nat.le_add_right _ _) _ hA)
    refine h.trans (le_of_eq ?_)
    congr 2
    rw [hcardS, Real.sq_sqrt (by positivity), mul_pow, Real.sq_sqrt hv.le, hZn2]
    have hexp : Real.exp (-(64 * (Real.log (6 * (Nmax + 1) * V) + D * Real.log V) * v) /
        (2 * (32 * v))) = 1 / (6 * (Nmax + 1) * V) * V ^ (-D) := by
      have : -(64 * (Real.log (6 * (Nmax + 1) * V) + D * Real.log V) * v) / (2 * (32 * v)) =
          -Real.log (6 * (Nmax + 1) * V) + Real.log V * (-D) := by
        field_simp; ring
      rw [this, Real.exp_add, Real.exp_neg, Real.exp_log (by positivity),
        Real.rpow_def_of_pos hV0, one_div]
    rw [hexp]
    field_simp
    ring
  have hU : A ∩ {ω | ∃ J < Nmax, ∃ k, k₀ + u J ≤ k ∧ k ≤ k₀ + u (J + 1) ∧
      ∃ w : Site l → ℝ, Zn * Real.sqrt v * ∑ p, w p ^ 2 <
      |w ⬝ᵥ ((∑ i ∈ Finset.range k, (boxInd x (drawAt ω i) * Real.sqrt (g.stepVarN γ i)) •
        ∑ y, drawAt ω i y • (if k₀ + u J ≤ i ∧ i < k₀ + u (J + 1) then
          diagonal (fun a => 1 / Real.sqrt (((T ω).dat (u J)).c a)) * Bt (i - k₀) y ω *
            diagonal (fun a => 1 / Real.sqrt (((T ω).dat (u J)).c a)) else 0)) *ᵥ w)|} ⊆
      ⋃ J ∈ Finset.range Nmax, (A ∩ {ω | ∃ k, k₀ + u J ≤ k ∧ k ≤ k₀ + u (J + 1) ∧
      ∃ w : Site l → ℝ, Zn * Real.sqrt v * ∑ p, w p ^ 2 <
      |w ⬝ᵥ ((∑ i ∈ Finset.range k, (boxInd x (drawAt ω i) * Real.sqrt (g.stepVarN γ i)) •
        ∑ y, drawAt ω i y • (if k₀ + u J ≤ i ∧ i < k₀ + u (J + 1) then
          diagonal (fun a => 1 / Real.sqrt (((T ω).dat (u J)).c a)) * Bt (i - k₀) y ω *
            diagonal (fun a => 1 / Real.sqrt (((T ω).dat (u J)).c a)) else 0)) *ᵥ w)|}) := by
    rintro ω ⟨hωA, J, hJ, h⟩
    exact Set.mem_biUnion (Finset.mem_range.2 hJ) ⟨hωA, h⟩
  refine (measure_mono hU).trans ((measure_biUnion_finset_le _ _).trans ?_)
  refine (Finset.sum_le_sum fun J hJ => hone J (Finset.mem_range.1 hJ)).trans ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hN0']
  gcongr
  have hVD0 : 0 < V ^ (-D) := Real.rpow_pos_of_pos hV0 _
  rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith

/-- The second-chaos tests of §6.2.4 (entries and vector coordinates against weights at most
`1`) exceed `θ = 1/(4096N_g^{11})` on some piece with conditional probability at most
`V^{−D}/3`. -/
private theorem stopped_ddEvent {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type}
    [∀ k, MeasurableSpace (Ωs k)] (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)]
    (k₀ : ℕ) (τ : GridSpace (Site l) n Ωs → ℕ)
    (hτm : ∀ j, MeasurableSet[gridPast (k₀ + j)] {ω | τ ω ≤ j}) (hτn : ∀ ω, k₀ + τ ω ≤ n)
    (dd : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ)
    (hddm : ∀ j a b, Measurable[gridPast (k₀ + j + 1)] fun ω => dd j ω a b)
    (hddmean : ∀ j a b, (gridMeasure P)[fun ω => dd j ω a b | gridPast (k₀ + j)]
      =ᵐ[gridMeasure P] 0)
    (ddc : ℕ → ℝ) (hddc : ∀ j ω, ∑ a, ∑ b, |dd j ω a b| ≤ ddc j) {Ng : ℝ} (hNg1 : 1 ≤ Ng)
    (hddsum : ∑ j ∈ Finset.range n, ddc j ^ 2 ≤ 1 / Ng ^ 24)
    (A : Set (GridSpace (Site l) n Ωs)) (hA : MeasurableSet[gridPast k₀] A)
    (u ep : ℕ → ℕ) (nd Nmax : ℕ) (W1 : Site l × Site l → Matrix (Site l) (Site l) ℝ)
    (hW1 : ∀ pr a b, |W1 pr a b| ≤ 1) (W2 : ℕ → Site l → ℤ × ℤ → Matrix (Site l) (Site l) ℝ)
    (hW2 : ∀ J c b a a', |W2 J c b a a'| ≤ 1) {a6 D : ℝ} (ha6 : 0 < a6) (hD : 0 < D)
    (hVN : (l : ℝ) ^ 2 ≤ Ng) (hNm : (Nmax : ℝ) ≤ a6 * Ng) (h4nd : (4 : ℝ) ^ nd ≤ (l : ℝ) ^ 2)
    (hpe : 30 * a6 * Ng ^ (3 + D) * Real.exp (-(1 / 2 ^ 27) * Ng) ≤ 1) :
    gridMeasure P (A ∩ {ω | ∃ J < Nmax,
      (∃ pr, ∃ k, u J ≤ k ∧ k ≤ u (J + 1) ∧ 1 / (4096 * Ng ^ 11) ≤
        |∑ j ∈ Finset.Ico (u J) k, (if j < τ ω then ∑ a, ∑ b, W1 pr a b * dd j ω a b else 0)|) ∨
      (∃ c, ∃ b ∈ testOffs nd (ep J), ∃ k, u J ≤ k ∧ k ≤ u (J + 1) ∧ 1 / (4096 * Ng ^ 11) ≤
        |∑ j ∈ Finset.Ico (u J) k,
          (if j < τ ω then ∑ a, ∑ a', W2 J c b a a' * dd j ω a a' else 0)|)}) ≤
      ENNReal.ofReal (((l : ℝ) ^ 2) ^ (-D) / 3) * gridMeasure P A := by
  classical
  have hNg0 : 0 < Ng := by linarith
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne l)
  set V : ℝ := (l : ℝ) ^ 2 with hV
  have hV1 : 1 ≤ V := by nlinarith
  have hcardS : (Fintype.card (Site l) : ℝ) = V := by
    simp [Site, ZMod.card, hV, sq]
  have hoffs : ∀ e, ((testOffs nd e).card : ℝ) ≤ 4 * V := fun e =>
    (stopped_offs_card nd e).trans (by linarith)
  set θ : ℝ := 1 / (4096 * Ng ^ 11) with hθ
  have hθ0 : 0 < θ := by positivity
  set e : ℝ := 2 * Real.exp (-(θ ^ 2 * Ng ^ 24) / 8) with he
  have hone : ∀ W : Matrix (Site l) (Site l) ℝ, (∀ a b, |W a b| ≤ 1) → ∀ lo hi : ℕ,
      gridMeasure P (A ∩ {ω | ∃ k, lo ≤ k ∧ k ≤ hi ∧ θ ≤ |∑ j ∈ Finset.Ico lo k,
        (if j < τ ω then ∑ a, ∑ b, W a b * dd j ω a b else 0)|}) ≤
        ENNReal.ofReal e * gridMeasure P A := fun W hW lo hi =>
    stoppedSteps_azumaW P k₀ τ hτm hτn dd hddm hddmean ddc hddc hNg0 hddsum A hA lo hi W hW hθ0
  have hU : A ∩ {ω | ∃ J < Nmax,
      (∃ pr, ∃ k, u J ≤ k ∧ k ≤ u (J + 1) ∧ θ ≤
        |∑ j ∈ Finset.Ico (u J) k, (if j < τ ω then ∑ a, ∑ b, W1 pr a b * dd j ω a b else 0)|) ∨
      (∃ c, ∃ b ∈ testOffs nd (ep J), ∃ k, u J ≤ k ∧ k ≤ u (J + 1) ∧ θ ≤
        |∑ j ∈ Finset.Ico (u J) k,
          (if j < τ ω then ∑ a, ∑ a', W2 J c b a a' * dd j ω a a' else 0)|)} ⊆
      ⋃ J ∈ Finset.range Nmax,
        ((⋃ pr ∈ (Finset.univ : Finset (Site l × Site l)), A ∩ {ω | ∃ k, u J ≤ k ∧
          k ≤ u (J + 1) ∧ θ ≤ |∑ j ∈ Finset.Ico (u J) k,
            (if j < τ ω then ∑ a, ∑ b, W1 pr a b * dd j ω a b else 0)|}) ∪
        (⋃ q ∈ (Finset.univ ×ˢ testOffs nd (ep J) : Finset (Site l × (ℤ × ℤ))),
          A ∩ {ω | ∃ k, u J ≤ k ∧ k ≤ u (J + 1) ∧ θ ≤ |∑ j ∈ Finset.Ico (u J) k,
            (if j < τ ω then ∑ a, ∑ b, W2 J q.1 q.2 a b * dd j ω a b else 0)|})) := by
    rintro ω ⟨hωA, J, hJ, h⟩
    refine Set.mem_biUnion (Finset.mem_range.2 hJ) ?_
    rcases h with ⟨pr, hk⟩ | ⟨c, b, hb, hk⟩
    · exact Or.inl (Set.mem_biUnion (Finset.mem_univ pr) ⟨hωA, hk⟩)
    · exact Or.inr (Set.mem_biUnion (x := (c, b))
        (Finset.mem_product.2 ⟨Finset.mem_univ c, hb⟩) ⟨hωA, hk⟩)
  have hJb : ∀ J, gridMeasure P ((⋃ pr ∈ (Finset.univ : Finset (Site l × Site l)),
        A ∩ {ω | ∃ k, u J ≤ k ∧ k ≤ u (J + 1) ∧ θ ≤ |∑ j ∈ Finset.Ico (u J) k,
            (if j < τ ω then ∑ a, ∑ b, W1 pr a b * dd j ω a b else 0)|}) ∪
        (⋃ q ∈ (Finset.univ ×ˢ testOffs nd (ep J) : Finset (Site l × (ℤ × ℤ))),
          A ∩ {ω | ∃ k, u J ≤ k ∧ k ≤ u (J + 1) ∧ θ ≤ |∑ j ∈ Finset.Ico (u J) k,
            (if j < τ ω then ∑ a, ∑ b, W2 J q.1 q.2 a b * dd j ω a b else 0)|})) ≤
      ENNReal.ofReal (5 * V ^ 2 * e) * gridMeasure P A := by
    intro J
    refine (measure_union_le _ _).trans ?_
    refine (add_le_add (measure_biUnion_finset_le _ _) (measure_biUnion_finset_le _ _)).trans ?_
    refine (add_le_add (Finset.sum_le_sum fun pr _ => hone _ (hW1 pr) _ _)
      (Finset.sum_le_sum fun q _ => hone _ (hW2 J q.1 q.2) _ _)).trans ?_
    rw [Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, ← add_mul, ← mul_assoc]
    gcongr
    have hc1 : ((Finset.univ : Finset (Site l × Site l)).card : ℝ) = V ^ 2 := by
      rw [Finset.card_univ, Fintype.card_prod]; push_cast; rw [hcardS]; ring
    have hc2 : ((Finset.univ ×ˢ testOffs nd (ep J) : Finset (Site l × (ℤ × ℤ))).card : ℝ) ≤
        4 * V ^ 2 := by
      rw [Finset.card_product, Finset.card_univ]; push_cast; rw [hcardS]
      nlinarith [hoffs (ep J)]
    have he0 : 0 ≤ e := by positivity
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_add
      (Nat.cast_nonneg _) (Nat.cast_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have : (5 * V ^ 2 * e) = (V ^ 2 + 4 * V ^ 2) * e := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_right (by linarith) he0
  refine (measure_mono hU).trans ((measure_biUnion_finset_le _ _).trans ?_)
  refine (Finset.sum_le_sum fun J _ => hJb J).trans ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  gcongr
  rw [he, hθ]
  exact stopped_dd_num ha6 hD hNg1 hV1 hVN hNm hpe

/-- The weights of the moment event of §6.2.4 sum to at most `1` on a piece of epoch `e`:
`∑_{e ≤ q < nd} ∑_b 2^{e−q}⟨b⟩^{−9}/27 + ∑_b ⟨b⟩^{−9}/27 ≤ 1`. -/
private theorem stopped_wt_sum (nd e : ℕ) :
    ∑ i ∈ (Finset.Ico e (nd + 1)).sigma (fun q => testOffs nd (if q < nd then q else e)),
      (if i.1 < nd then (1 / 2 : ℝ) ^ (i.1 - e) / interpJap i.2 ^ 9 / 27
        else 1 / interpJap i.2 ^ 9 / 27) ≤ 1 := by
  rw [Finset.sum_sigma]
  rcases le_or_gt e nd with hen | hen
  · rw [Finset.sum_Ico_succ_top hen, if_neg (lt_irrefl nd)]
    have h1 : ∀ q ∈ Finset.Ico e nd, ∑ b ∈ testOffs nd (if q < nd then q else e),
        (if q < nd then (1 / 2 : ℝ) ^ (q - e) / interpJap b ^ 9 / 27
          else 1 / interpJap b ^ 9 / 27) ≤ (1 / 2 : ℝ) ^ (q - e) * (1 / 3) := by
      intro q hq
      have hq' : q < nd := (Finset.mem_Ico.1 hq).2
      simp only [if_pos hq']
      have h9 := stoppedSteps_offs_sum nd q
      have : ∑ b ∈ testOffs nd q, (1 / 2 : ℝ) ^ (q - e) / interpJap b ^ 9 / 27 =
          (1 / 2 : ℝ) ^ (q - e) / 27 * ∑ b ∈ testOffs nd q, 1 / interpJap b ^ 9 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => ?_; ring
      rw [this]
      have : (0 : ℝ) ≤ (1 / 2) ^ (q - e) := by positivity
      nlinarith
    have h2 : ∑ b ∈ testOffs nd (if nd < nd then nd else e), (if nd < nd then
        (1 / 2 : ℝ) ^ (nd - e) / interpJap b ^ 9 / 27 else 1 / interpJap b ^ 9 / 27) ≤ 1 / 3 := by
      simp only [lt_irrefl, if_false]
      have h9 := stoppedSteps_offs_sum nd e
      have : ∑ b ∈ testOffs nd e, 1 / interpJap b ^ 9 / 27 =
          (∑ b ∈ testOffs nd e, 1 / interpJap b ^ 9) / 27 := by rw [Finset.sum_div]
      rw [this]; linarith
    have hg : ∑ q ∈ Finset.Ico e nd, (1 / 2 : ℝ) ^ (q - e) * (1 / 3) ≤ 2 / 3 := by
      rw [← Finset.sum_mul, Finset.sum_Ico_eq_sum_range]
      have : ∑ k ∈ Finset.range (nd - e), (1 / 2 : ℝ) ^ (e + k - e) =
          ∑ k ∈ Finset.range (nd - e), (1 / 2 : ℝ) ^ k :=
        Finset.sum_congr rfl fun k _ => by rw [Nat.add_sub_cancel_left]
      rw [this]
      have := sum_geometric_two_le (nd - e)
      linarith
    simp only [lt_irrefl, if_false] at h2 ⊢
    linarith [Finset.sum_le_sum h1]
  · rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty]; norm_num

/-- The count of the moment event: `|(ℤ/2^{nd})²|e^{−λ}(1 + 4e²)^{N} ≤ V^{−D}/3` for
`λ = N log(1 + 4e²) + (D + 1)log V + log 3` and `4^{nd} ≤ V`. -/
private theorem stopped_mom_num (nd N : ℕ) {V D : ℝ} (hV : 1 ≤ V) (h4 : (4 : ℝ) ^ nd ≤ V) :
    ((Finset.univ : Finset (Site (2 ^ nd))).card : ℝ) *
      Real.exp (-(N * Real.log (1 + 4 * Real.exp 2) + (D + 1) * Real.log V + Real.log 3)) *
      (1 + 4 * Real.exp 2) ^ N ≤ V ^ (-D) / 3 := by
  have hV0 : 0 < V := by linarith
  have hc : ((Finset.univ : Finset (Site (2 ^ nd))).card : ℝ) = 4 ^ nd := by
    rw [Finset.card_univ]
    simp only [Site, Fintype.card_prod, ZMod.card]
    push_cast
    rw [← mul_pow]; norm_num
  have he : (1 + 4 * Real.exp 2) ^ N = Real.exp (N * Real.log (1 + 4 * Real.exp 2)) := by
    rw [← Real.exp_log (by positivity : (0 : ℝ) < (1 + 4 * Real.exp 2) ^ N), Real.log_pow]
  rw [hc, he, mul_assoc, ← Real.exp_add]
  have : -(N * Real.log (1 + 4 * Real.exp 2) + (D + 1) * Real.log V + Real.log 3) +
      N * Real.log (1 + 4 * Real.exp 2) = Real.log V * (-D) + (-Real.log V - Real.log 3) := by
    ring
  rw [this, Real.exp_add, ← Real.rpow_def_of_pos hV0, Real.exp_sub, Real.exp_neg,
    Real.exp_log hV0, Real.exp_log (by norm_num)]
  have hVD : 0 < V ^ (-D) := Real.rpow_pos_of_pos hV0 _
  rw [show (4 : ℝ) ^ nd * (V ^ (-D) * (V⁻¹ / 3)) = V ^ (-D) / 3 * ((4 : ℝ) ^ nd / V) by
    field_simp]
  calc _ ≤ V ^ (-D) / 3 * 1 := by
        gcongr; rw [div_le_one hV0]; exact h4
    _ = _ := mul_one _

/-- The minimal offsets have `⟨b⟩ ≤ 2^{nd}`. -/
private theorem stopped_jap_le (nd q : ℕ) (b : ℤ × ℤ) (hb : b ∈ testOffs nd q) :
    interpJap b ≤ 2 ^ nd := by
  have hR : ((2 ^ (nd - q) : ℤ) / 2) = ((2 ^ (nd - q) / 2 : ℕ) : ℤ) := by push_cast; rfl
  simp only [testOffs, Finset.mem_product, Finset.mem_Icc, hR] at hb
  have h1 : 2 ^ (nd - q) / 2 ≤ 2 ^ nd / 2 :=
    Nat.div_le_div_right (Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _))
  have h2 : 1 + 2 ^ nd / 2 ≤ 2 ^ nd := by
    rcases Nat.eq_zero_or_pos nd with h | h
    · subst h; norm_num
    · have : 2 ≤ 2 ^ nd := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ nd := Nat.pow_le_pow_right (by norm_num) h
      omega
  have hm : max |b.1| |b.2| ≤ ((2 ^ nd / 2 : ℕ) : ℤ) := by
    refine max_le ?_ ?_ <;> rw [abs_le] <;> constructor <;> omega
  have hz : (1 + max |b.1| |b.2| : ℤ) ≤ 2 ^ nd := by
    have : ((1 + 2 ^ nd / 2 : ℕ) : ℤ) ≤ ((2 ^ nd : ℕ) : ℤ) := by exact_mod_cast h2
    push_cast at this
    have h3 : (((2 ^ nd / 2 : ℕ)) : ℤ) = (2 : ℤ) ^ nd / 2 := by push_cast; rfl
    rw [h3] at hm
    linarith
  unfold interpJap
  exact_mod_cast hz

/-- The radii of §6.2.4 at `N_g`: `Z_n² ≤ 64(3 + a + D)p` for
`Z_n² = 64(log(6(N_max + 1)V) + D log V)`, `N_max ≤ ap`, `p = 1 + log V`. -/
private theorem stopped_Zn_num {Nmax V D a : ℝ} (hN : 0 ≤ Nmax) (hV : 1 ≤ V) (hD : 0 < D)
    (hNa : Nmax ≤ a * (1 + Real.log V)) :
    64 * (Real.log (6 * (Nmax + 1) * V) + D * Real.log V) ≤
      64 * (3 + a + D) * (1 + Real.log V) := by
  have hV0 : 0 < V := by linarith
  have hlV : 0 ≤ Real.log V := Real.log_nonneg hV
  rw [Real.log_mul (by positivity) hV0.ne', Real.log_mul (by norm_num) (by positivity)]
  have h6 : Real.log 6 ≤ 2 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have h1 := Real.quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    have he : Real.exp 2 = Real.exp (1 / 2) ^ 4 := by rw [← Real.exp_natCast_mul]; norm_num
    rw [he]
    have h0 : (0 : ℝ) ≤ 1 + 1 / 2 + (1 / 2) ^ 2 / 2 := by norm_num
    calc (6 : ℝ) ≤ (1 + 1 / 2 + (1 / 2) ^ 2 / 2) ^ 4 := by norm_num
      _ ≤ _ := pow_le_pow_left₀ h0 h1 4
  have hN1 : Real.log (Nmax + 1) ≤ Nmax := by
    have := Real.log_le_sub_one_of_pos (show 0 < Nmax + 1 by linarith); linarith
  nlinarith

/-- `432K_M λ + 54N_max ≤ (432K_M(4a + D + 3) + 54a)p` for
`λ = N_max log(1 + 4e²) + (D + 1)log V + log 3`, `N_max ≤ ap`, `p = 1 + log V`. -/
private theorem stopped_K_num {Nmax V D a KM : ℝ} (hN : 0 ≤ Nmax) (hV : 1 ≤ V) (hD : 0 < D)
    (hKM : 0 ≤ KM) (hNa : Nmax ≤ a * (1 + Real.log V)) :
    432 * KM * (Nmax * Real.log (1 + 4 * Real.exp 2) + (D + 1) * Real.log V + Real.log 3) +
      54 * Nmax ≤ (432 * KM * (4 * a + D + 3) + 54 * a) * (1 + Real.log V) := by
  have hlV : 0 ≤ Real.log V := Real.log_nonneg hV
  have h4 : Real.log (1 + 4 * Real.exp 2) ≤ 4 := by
    rw [Real.log_le_iff_le_exp (by positivity)]
    have he : Real.exp 4 = Real.exp 2 * Real.exp 2 := by rw [← Real.exp_add]; norm_num
    have h1 := Real.quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    have he2 : Real.exp 2 = Real.exp (1 / 2) ^ 4 := by rw [← Real.exp_natCast_mul]; norm_num
    have h0 : (0 : ℝ) ≤ 1 + 1 / 2 + (1 / 2) ^ 2 / 2 := by norm_num
    have h6 : 6 ≤ Real.exp 2 := by
      rw [he2]
      calc (6 : ℝ) ≤ (1 + 1 / 2 + (1 / 2) ^ 2 / 2) ^ 4 := by norm_num
        _ ≤ _ := pow_le_pow_left₀ h0 h1 4
    nlinarith
  have h3 : Real.log 3 ≤ 2 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have := Real.add_one_le_exp (2 : ℝ); linarith
  have hlog4 : 0 ≤ Real.log (1 + 4 * Real.exp 2) :=
    Real.log_nonneg (by have := Real.exp_pos 2; linarith)
  have hlam : Nmax * Real.log (1 + 4 * Real.exp 2) + (D + 1) * Real.log V + Real.log 3 ≤
      (4 * a + D + 3) * (1 + Real.log V) := by
    have : Nmax * Real.log (1 + 4 * Real.exp 2) ≤ 4 * (a * (1 + Real.log V)) :=
      (mul_le_mul_of_nonneg_left h4 hN).trans (by nlinarith)
    nlinarith
  have := mul_le_mul_of_nonneg_left hlam (show 0 ≤ 432 * KM by positivity)
  nlinarith

/-- The final comparison of §6.2.4: the deterministic bound with `Z_op = Z_n + 1`,
`Z_n² ≤ K_op p`, `K ≤ K_K p`, `N_e ≤ ap`, `δ = N_g^{−36}`, `s_t − s_0 ≤ p ≤ N_g`,
`∑|e| ≤ N_g^{−14}` and `v ≥ N_g^{−1}` is at most
`(√K_op + √K_K + 3 + √a + a)(√(vp) + r_row√p + r_sm p)`. -/
private theorem stopped_final_num {v p rrow rsm Ng Zn K Kop KK a Ne st E : ℝ} (hp : 1 ≤ p)
    (hrr : 0 ≤ rrow) (hrs : 0 ≤ rsm) (hNg : 1 ≤ Ng) (hv : Ng⁻¹ ≤ v) (hZn : 0 ≤ Zn)
    (hZn2 : Zn ^ 2 ≤ Kop * p) (hK0 : 0 ≤ K) (hK : K ≤ KK * p) (hNe : Ne ≤ a * p)
    (ha : 0 < a) (hst0 : 0 ≤ st) (hst : st ≤ p) (hpN : p ≤ Ng)
    (hE : E ≤ 1 / Ng ^ 14) :
    Real.sqrt v * (Zn + 1 + Real.sqrt K) + rrow * Real.sqrt Ne + rsm * Ne +
        Real.sqrt (1 / Ng ^ 36) * st + Ng ^ 8 * E ≤
      (Real.sqrt Kop + Real.sqrt KK + 3 + Real.sqrt a + a) *
        (Real.sqrt (v * p) + rrow * Real.sqrt p + rsm * p) := by
  have hNg0 : 0 < Ng := by linarith
  have hv0 : 0 < v := lt_of_lt_of_le (inv_pos.2 hNg0) hv
  have hsv := Real.sqrt_nonneg v
  have hsp1 : 1 ≤ Real.sqrt p := by rw [Real.one_le_sqrt]; exact hp
  have hvp : Real.sqrt (v * p) = Real.sqrt v * Real.sqrt p := Real.sqrt_mul hv0.le p
  have hKop0 : 0 ≤ Kop := by
    by_contra h; push_neg at h; nlinarith
  have hZ : Zn ≤ Real.sqrt Kop * Real.sqrt p := by
    rw [← Real.sqrt_mul hKop0]; exact Real.le_sqrt_of_sq_le hZn2
  have hKs : Real.sqrt K ≤ Real.sqrt KK * Real.sqrt p := by
    have hKK0 : 0 ≤ KK := by
      by_contra h; push_neg at h; nlinarith
    rw [← Real.sqrt_mul hKK0]; exact Real.sqrt_le_sqrt hK
  have hNes : Real.sqrt Ne ≤ Real.sqrt a * Real.sqrt p := by
    rw [← Real.sqrt_mul ha.le]; exact Real.sqrt_le_sqrt hNe
  have hX0 : 0 ≤ Real.sqrt (v * p) := Real.sqrt_nonneg _
  have hδ : Real.sqrt (1 / Ng ^ 36) * st ≤ Real.sqrt (v * p) := by
    rw [← Real.sqrt_sq hst0, ← Real.sqrt_mul (by positivity)]
    refine Real.sqrt_le_sqrt ?_
    have h1 : st ^ 2 ≤ p * Ng := by nlinarith
    have h2 : 1 / Ng ^ 36 * (p * Ng) ≤ v * p := by
      have : 1 / Ng ^ 36 * (p * Ng) = p * (1 / Ng ^ 35) := by field_simp
      rw [this, mul_comm v]
      refine mul_le_mul_of_nonneg_left ?_ (by linarith)
      refine le_trans ?_ hv
      rw [inv_eq_one_div]
      exact one_div_le_one_div_of_le hNg0 (by
        calc Ng = Ng ^ 1 := (pow_one _).symm
          _ ≤ Ng ^ 35 := pow_le_pow_right₀ hNg (by norm_num))
    calc 1 / Ng ^ 36 * st ^ 2 ≤ 1 / Ng ^ 36 * (p * Ng) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ v * p := h2
  have hee : Ng ^ 8 * E ≤ Real.sqrt (v * p) := by
    have h1 : Ng ^ 8 * E ≤ 1 / Ng ^ 6 := by
      calc Ng ^ 8 * E ≤ Ng ^ 8 * (1 / Ng ^ 14) := mul_le_mul_of_nonneg_left hE (by positivity)
        _ = 1 / Ng ^ 6 := by field_simp
    refine h1.trans ?_
    rw [← Real.sqrt_sq (show (0 : ℝ) ≤ 1 / Ng ^ 6 by positivity)]
    refine Real.sqrt_le_sqrt ?_
    have h2 : (1 / Ng ^ 6) ^ 2 ≤ Ng⁻¹ := by
      rw [inv_eq_one_div, ← _root_.one_div_pow, ← pow_mul]
      have h3 : 1 / Ng ≤ 1 := by rw [div_le_one hNg0]; exact hNg
      have h4 : 0 ≤ 1 / Ng := by positivity
      calc (1 / Ng) ^ (6 * 2) ≤ (1 / Ng) ^ 1 := pow_le_pow_of_le_one h4 h3 (by norm_num)
        _ = 1 / Ng := pow_one _
    nlinarith
  have hA : Real.sqrt v * (Zn + 1 + Real.sqrt K) ≤
      (Real.sqrt Kop + 1 + Real.sqrt KK) * Real.sqrt (v * p) := by
    rw [hvp]
    have : Zn + 1 + Real.sqrt K ≤ (Real.sqrt Kop + 1 + Real.sqrt KK) * Real.sqrt p := by
      nlinarith
    nlinarith
  have hB : rrow * Real.sqrt Ne ≤ Real.sqrt a * (rrow * Real.sqrt p) := by
    nlinarith
  have hC : rsm * Ne ≤ a * (rsm * p) := by nlinarith
  have hR0 : 0 ≤ rrow * Real.sqrt p := by positivity
  have hS0 : 0 ≤ rsm * p := by positivity
  have hsa := Real.sqrt_nonneg a
  have hsK := Real.sqrt_nonneg Kop
  have hsKK := Real.sqrt_nonneg KK
  nlinarith

/-- `TestK` from the moment bound of §6.2.4: if at every `x` the weighted sum of the squared
scalar and vector maxima over the pieces `J < N_max` is at most `λ`, then the tests
`Z = √K_ι Z_ι + 1` satisfy `TestK` with `K = 432K_Mλ + 54N_max`, `K_ι ≤ K_M`. -/
private theorem stopped_testK (nd : ℕ) (ep : ℕ → ℕ) (Ne Nmax : ℕ) (hNe : Ne ≤ Nmax)
    (hep : ∀ J < Nmax, ep J ≤ nd)
    (Zs : ℕ → (q : ℕ) → Site (2 ^ (nd - q)) → ℤ × ℤ → ℝ)
    (Zv : (J : ℕ) → Site (2 ^ (nd - ep J)) → ℤ × ℤ → ℝ) {Ksc Kve KM lam : ℝ}
    (hsc0 : 0 ≤ Ksc) (hve0 : 0 ≤ Kve) (hsc : Ksc ≤ KM) (hve : Kve ≤ KM)
    (hmom : ∀ x' : Site (2 ^ nd), ∑ J ∈ Finset.range Nmax,
      ∑ i ∈ (Finset.Ico (ep J) (nd + 1)).sigma (fun q => testOffs nd (if q < nd then q else ep J)),
        (if i.1 < nd then (1 / 2 : ℝ) ^ (i.1 - ep J) / interpJap i.2 ^ 9 / 27
          else 1 / interpJap i.2 ^ 9 / 27) *
        ((if i.1 < nd then Zs J i.1 (interpSq nd i.1 x') i.2
          else Zv J (interpSq nd (ep J) x') i.2) ^ 2 / 8) ≤ lam) :
    TestK nd ep Ne (fun J j Q b => Real.sqrt Ksc * Zs J j Q b + 1)
      (fun J Q b => Real.sqrt Kve * Zv J Q b + 1) (432 * KM * lam + 54 * Nmax) := by
  intro x'
  have hKM : 0 ≤ KM := hsc0.trans hsc
  have hsq : ∀ (K Z : ℝ), 0 ≤ K → K ≤ KM → (Real.sqrt K * Z + 1) ^ 2 ≤ 2 * KM * Z ^ 2 + 2 :=
    fun K Z hK hKM' => by
      have h1 : (Real.sqrt K * Z + 1) ^ 2 ≤ 2 * (Real.sqrt K * Z) ^ 2 + 2 := by
        nlinarith [sq_nonneg (Real.sqrt K * Z - 1)]
      rw [mul_pow, Real.sq_sqrt hK] at h1
      nlinarith [sq_nonneg Z]
  set S : ℕ → Finset (Σ _ : ℕ, ℤ × ℤ) := fun J =>
    (Finset.Ico (ep J) (nd + 1)).sigma (fun q => testOffs nd (if q < nd then q else ep J))
  set w : ℕ → (Σ _ : ℕ, ℤ × ℤ) → ℝ := fun J i =>
    if i.1 < nd then (1 / 2 : ℝ) ^ (i.1 - ep J) / interpJap i.2 ^ 9 / 27
      else 1 / interpJap i.2 ^ 9 / 27
  set Z : ℕ → (Σ _ : ℕ, ℤ × ℤ) → ℝ := fun J i =>
    if i.1 < nd then Zs J i.1 (interpSq nd i.1 x') i.2 else Zv J (interpSq nd (ep J) x') i.2
  have hw0 : ∀ J i, 0 ≤ w J i := fun J i => by
    have := testsDetSteps_jap_pos i.2; simp only [w]; split_ifs <;> positivity
  have hterm : ∀ J < Nmax, ((∑ j ∈ Finset.Ico (ep J) nd, ∑ b ∈ testOffs nd j,
      (1 / 2) ^ (j - ep J) / interpJap b ^ 9 *
        (Real.sqrt Ksc * Zs J j (interpSq nd j x') b + 1) ^ 2) +
      ∑ b ∈ testOffs nd (ep J), (Real.sqrt Kve * Zv J (interpSq nd (ep J) x') b + 1) ^ 2 /
        interpJap b ^ 9) ≤ ∑ i ∈ S J, (432 * KM * (w J i * (Z J i ^ 2 / 8)) + 54 * w J i) := by
    intro J hJ
    simp only [S]
    rw [Finset.sum_sigma, Finset.sum_Ico_succ_top (hep J hJ)]
    refine add_le_add (Finset.sum_le_sum fun q hq => ?_) ?_
    · have hq' : q < nd := (Finset.mem_Ico.1 hq).2
      simp only [if_pos hq', w, Z]
      refine Finset.sum_le_sum fun b _ => ?_
      have hj := testsDetSteps_jap_pos b
      have h := hsq Ksc (Zs J q (interpSq nd q x') b) hsc0 hsc
      have h0 : 0 ≤ (1 / 2 : ℝ) ^ (q - ep J) / interpJap b ^ 9 := by positivity
      have := mul_le_mul_of_nonneg_left h h0
      have e : (1 / 2 : ℝ) ^ (q - ep J) / interpJap b ^ 9 *
          (2 * KM * Zs J q (interpSq nd q x') b ^ 2 + 2) =
          432 * KM * ((1 / 2) ^ (q - ep J) / interpJap b ^ 9 / 27 *
            (Zs J q (interpSq nd q x') b ^ 2 / 8)) +
          54 * ((1 / 2) ^ (q - ep J) / interpJap b ^ 9 / 27) := by ring
      linarith
    · simp only [lt_irrefl, if_false, w, Z]
      refine Finset.sum_le_sum fun b _ => ?_
      have hj := testsDetSteps_jap_pos b
      have h := hsq Kve (Zv J (interpSq nd (ep J) x') b) hve0 hve
      have h0 : 0 ≤ 1 / interpJap b ^ 9 := by positivity
      have := mul_le_mul_of_nonneg_left h h0
      have e : (Real.sqrt Kve * Zv J (interpSq nd (ep J) x') b + 1) ^ 2 / interpJap b ^ 9 =
          1 / interpJap b ^ 9 * (Real.sqrt Kve * Zv J (interpSq nd (ep J) x') b + 1) ^ 2 := by
        ring
      have e2 : 1 / interpJap b ^ 9 * (2 * KM * Zv J (interpSq nd (ep J) x') b ^ 2 + 2) =
          432 * KM * (1 / interpJap b ^ 9 / 27 * (Zv J (interpSq nd (ep J) x') b ^ 2 / 8)) +
          54 * (1 / interpJap b ^ 9 / 27) := by ring
      linarith
  have hw1 : ∀ J, ∑ i ∈ S J, w J i ≤ 1 := fun J => stopped_wt_sum nd (ep J)
  have hnn : ∀ J, 0 ≤ (∑ j ∈ Finset.Ico (ep J) nd, ∑ b ∈ testOffs nd j,
      (1 / 2) ^ (j - ep J) / interpJap b ^ 9 *
        (Real.sqrt Ksc * Zs J j (interpSq nd j x') b + 1) ^ 2) +
      ∑ b ∈ testOffs nd (ep J), (Real.sqrt Kve * Zv J (interpSq nd (ep J) x') b + 1) ^ 2 /
        interpJap b ^ 9 := fun J => by
    refine add_nonneg (Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun b _ => ?_)
      (Finset.sum_nonneg fun b _ => ?_) <;>
    · have := testsDetSteps_jap_pos b; positivity
  calc _ ≤ ∑ J ∈ Finset.range Nmax, ((∑ j ∈ Finset.Ico (ep J) nd, ∑ b ∈ testOffs nd j,
          (1 / 2) ^ (j - ep J) / interpJap b ^ 9 *
            (Real.sqrt Ksc * Zs J j (interpSq nd j x') b + 1) ^ 2) +
          ∑ b ∈ testOffs nd (ep J), (Real.sqrt Kve * Zv J (interpSq nd (ep J) x') b + 1) ^ 2 /
            interpJap b ^ 9) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 hNe)
          fun J _ _ => hnn J
    _ ≤ ∑ J ∈ Finset.range Nmax, ∑ i ∈ S J,
          (432 * KM * (w J i * (Z J i ^ 2 / 8)) + 54 * w J i) :=
        Finset.sum_le_sum fun J hJ => hterm J (Finset.mem_range.1 hJ)
    _ = 432 * KM * (∑ J ∈ Finset.range Nmax, ∑ i ∈ S J, w J i * (Z J i ^ 2 / 8)) +
          54 * ∑ J ∈ Finset.range Nmax, ∑ i ∈ S J, w J i := by
        simp only [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ 432 * KM * lam + 54 * Nmax := by
        refine add_le_add (mul_le_mul_of_nonneg_left (hmom x') (by positivity)) ?_
        have : ∑ J ∈ Finset.range Nmax, ∑ i ∈ S J, w J i ≤ ∑ J ∈ Finset.range Nmax, (1 : ℝ) :=
          Finset.sum_le_sum fun J _ => hw1 J
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at this
        linarith

/-- `c ≥ N_g^{−8}` gives `c^{−1/2} ≤ N_g⁴`. -/
private theorem stopped_isqrt_le {Ng c : ℝ} (hNg : 1 ≤ Ng) (hc : 1 / Ng ^ 8 ≤ c) :
    1 / Real.sqrt c ≤ Ng ^ 4 := by
  have hNg0 : 0 < Ng := by linarith
  have h1 : Real.sqrt (1 / Ng ^ 8) = 1 / Ng ^ 4 := by
    rw [show (1 : ℝ) / Ng ^ 8 = (1 / Ng ^ 4) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  have h2 : 1 / Ng ^ 4 ≤ Real.sqrt c := h1 ▸ Real.sqrt_le_sqrt hc
  rw [div_le_iff₀ (lt_of_lt_of_le (by positivity) h2)]
  calc (1 : ℝ) = Ng ^ 4 * (1 / Ng ^ 4) := by field_simp
    _ ≤ Ng ^ 4 * Real.sqrt c := mul_le_mul_of_nonneg_left h2 (by positivity)

/-- Cauchy–Schwarz on a finite type of at most `N_g` elements: `∑|f| ≤ √N_g (∑f²)^{1/2}`. -/
private theorem stopped_l1_le {κ : Type} [Fintype κ] {Ng : ℝ} (hcard : (Fintype.card κ : ℝ) ≤ Ng)
    (f : κ → ℝ) : ∑ a, |f a| ≤ Real.sqrt Ng * Real.sqrt (∑ a, f a ^ 2) := by
  have h := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun a => |f a|)
  simp only [sq_abs, Finset.card_univ] at h
  rw [← Real.sqrt_mul (le_trans (Nat.cast_nonneg _) hcard)]
  refine Real.le_sqrt_of_sq_le (h.trans ?_)
  exact mul_le_mul_of_nonneg_right hcard (Finset.sum_nonneg fun a _ => sq_nonneg _)

/-- The matrix test of §6.2.4 with a second-chaos part: if the normalized noise primitive
`D N D` has quadratic form at most `r√v‖w‖²`, the second-chaos entries are at most
`θ = 1/(4096N_g^{11})`, `c ≥ N_g^{−8}`, `|κ| ≤ N_g` and `v ≥ N_g^{−1}`, then the normalized bilinear
form of `N + E` is at most `(r + 1)√v‖f‖‖h‖`. -/
private theorem stopped_tb_mat {κ : Type} [Fintype κ] [DecidableEq κ] (c : κ → ℝ) {Ng v r : ℝ}
    (hNg : 1 ≤ Ng) (hc : ∀ a, 1 / Ng ^ 8 ≤ c a) (hcard : (Fintype.card κ : ℝ) ≤ Ng)
    (hv : Ng⁻¹ ≤ v) (hr : 0 ≤ r) (N E : Matrix κ κ ℝ)
    (hsym : (diagonal (fun a => 1 / Real.sqrt (c a)) * N *
      diagonal (fun a => 1 / Real.sqrt (c a)))ᵀ =
        diagonal (fun a => 1 / Real.sqrt (c a)) * N * diagonal (fun a => 1 / Real.sqrt (c a)))
    (hq : ∀ w : κ → ℝ, |w ⬝ᵥ ((diagonal (fun a => 1 / Real.sqrt (c a)) * N *
      diagonal (fun a => 1 / Real.sqrt (c a))) *ᵥ w)| ≤ r * Real.sqrt v * ∑ a, w a ^ 2)
    (hE : ∀ a b, |E a b| ≤ 1 / (4096 * Ng ^ 11)) (f h : κ → ℝ) :
    |∑ a, ∑ b, f a / Real.sqrt (c a) * (N + E) a b * (h b / Real.sqrt (c b))| ≤
      (r + 1) * Real.sqrt v * Real.sqrt (∑ a, f a ^ 2) * Real.sqrt (∑ a, h a ^ 2) := by
  have hNg0 : 0 < Ng := by linarith
  have hv0 : 0 < v := lt_of_lt_of_le (inv_pos.2 hNg0) hv
  have hsplit : ∑ a, ∑ b, f a / Real.sqrt (c a) * (N + E) a b * (h b / Real.sqrt (c b)) =
      (∑ a, ∑ b, f a / Real.sqrt (c a) * N a b * (h b / Real.sqrt (c b))) +
        ∑ a, ∑ b, f a / Real.sqrt (c a) * E a b * (h b / Real.sqrt (c b)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Matrix.add_apply]; ring
  have hN := stoppedSteps_bil_le _ hsym (by positivity) hq f h
  rw [← stopped_diag_bil] at hN
  have hd : ∀ a, 1 / Real.sqrt (c a) ≤ Ng ^ 4 := fun a => stopped_isqrt_le hNg (hc a)
  have hd0 : ∀ a, 0 ≤ 1 / Real.sqrt (c a) := fun a => by positivity
  have hEb : |∑ a, ∑ b, f a / Real.sqrt (c a) * E a b * (h b / Real.sqrt (c b))| ≤
      1 / (4096 * Ng ^ 11) * Ng ^ 8 * ((∑ a, |f a|) * ∑ b, |h b|) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun b _ => ?_
    have e : |f a / Real.sqrt (c a) * E a b * (h b / Real.sqrt (c b))| =
        |f a| * (1 / Real.sqrt (c a)) * |E a b| * (|h b| * (1 / Real.sqrt (c b))) := by
      rw [abs_mul, abs_mul, abs_div, abs_div, abs_of_nonneg (Real.sqrt_nonneg (c a)),
        abs_of_nonneg (Real.sqrt_nonneg (c b))]; ring
    rw [e]
    have h1 := mul_le_mul (hd a) (hd b) (hd0 b) (by positivity)
    have h2 := mul_le_mul h1 (hE a b) (abs_nonneg _) (by positivity)
    have h3 := mul_le_mul_of_nonneg_left h2 (mul_nonneg (abs_nonneg (f a)) (abs_nonneg (h b)))
    calc |f a| * (1 / Real.sqrt (c a)) * |E a b| * (|h b| * (1 / Real.sqrt (c b)))
        = |f a| * |h b| * (1 / Real.sqrt (c a) * (1 / Real.sqrt (c b)) * |E a b|) := by ring
      _ ≤ |f a| * |h b| * (Ng ^ 4 * Ng ^ 4 * (1 / (4096 * Ng ^ 11))) := h3
      _ = _ := by ring
  have hf1 := stopped_l1_le hcard f
  have hh1 := stopped_l1_le hcard h
  have hsf := Real.sqrt_nonneg (∑ a, f a ^ 2)
  have hsh := Real.sqrt_nonneg (∑ a, h a ^ 2)
  have hsN : Real.sqrt Ng * Real.sqrt Ng = Ng := Real.mul_self_sqrt hNg0.le
  have hθv : 1 / (4096 * Ng ^ 11) * Ng ^ 8 * Ng ≤ Real.sqrt v := by
    have e : 1 / (4096 * Ng ^ 11) * Ng ^ 8 * Ng = 1 / (4096 * Ng ^ 2) := by field_simp
    rw [e]
    refine Real.le_sqrt_of_sq_le ?_
    refine le_trans ?_ hv
    rw [inv_eq_one_div, div_pow, one_pow, div_le_div_iff₀ (by positivity) hNg0]
    nlinarith [pow_le_pow_right₀ hNg (show 1 ≤ 4 by norm_num)]
  have hE2 : |∑ a, ∑ b, f a / Real.sqrt (c a) * E a b * (h b / Real.sqrt (c b))| ≤
      Real.sqrt v * Real.sqrt (∑ a, f a ^ 2) * Real.sqrt (∑ a, h a ^ 2) := by
    refine hEb.trans ?_
    have hprod : (∑ a, |f a|) * ∑ b, |h b| ≤
        Ng * (Real.sqrt (∑ a, f a ^ 2) * Real.sqrt (∑ a, h a ^ 2)) := by
      calc (∑ a, |f a|) * ∑ b, |h b| ≤ (Real.sqrt Ng * Real.sqrt (∑ a, f a ^ 2)) *
            (Real.sqrt Ng * Real.sqrt (∑ a, h a ^ 2)) :=
          mul_le_mul hf1 hh1 (Finset.sum_nonneg fun b _ => abs_nonneg _) (by positivity)
        _ = Real.sqrt Ng * Real.sqrt Ng *
            (Real.sqrt (∑ a, f a ^ 2) * Real.sqrt (∑ a, h a ^ 2)) := by ring
        _ = _ := by rw [hsN]
    calc 1 / (4096 * Ng ^ 11) * Ng ^ 8 * ((∑ a, |f a|) * ∑ b, |h b|)
        ≤ 1 / (4096 * Ng ^ 11) * Ng ^ 8 *
          (Ng * (Real.sqrt (∑ a, f a ^ 2) * Real.sqrt (∑ a, h a ^ 2))) :=
          mul_le_mul_of_nonneg_left hprod (by positivity)
      _ = 1 / (4096 * Ng ^ 11) * Ng ^ 8 * Ng *
          (Real.sqrt (∑ a, f a ^ 2) * Real.sqrt (∑ a, h a ^ 2)) := by ring
      _ ≤ Real.sqrt v * (Real.sqrt (∑ a, f a ^ 2) * Real.sqrt (∑ a, h a ^ 2)) :=
          mul_le_mul_of_nonneg_right hθv (by positivity)
      _ = _ := by ring
  rw [hsplit]
  refine (abs_add_le _ _).trans ?_
  calc _ ≤ r * Real.sqrt v * Real.sqrt (∑ a, f a ^ 2) * Real.sqrt (∑ a, h a ^ 2) +
        Real.sqrt v * Real.sqrt (∑ a, f a ^ 2) * Real.sqrt (∑ a, h a ^ 2) := add_le_add hN hE2
    _ = _ := by ring

/-- The scalar test of §6.2.4 with a second-chaos part: if `|φᵀNφ'| ≤ σZ`,
`σ = √K√R`, `|φ|, |φ'| ≤ 1`, the second-chaos entries are at most `θ = 1/(4096N_g^{11})`,
`|κ| ≤ N_g` and `R ≥ N_g^{−14}`, then `|φᵀ(N + E)φ'| ≤ (√K Z + 1)√R`. -/
private theorem stopped_tb_sc {κ : Type} [Fintype κ] (φ φ' : κ → ℝ) (hφ : ∀ a, |φ a| ≤ 1)
    (hφ' : ∀ a, |φ' a| ≤ 1) {Ng K R Z : ℝ} (hNg : 1 ≤ Ng) (hcard : (Fintype.card κ : ℝ) ≤ Ng)
    (hK : 0 ≤ K) (hR : 1 / Ng ^ 14 ≤ R) (N E : Matrix κ κ ℝ)
    (hN : |φ ⬝ᵥ (N *ᵥ φ')| ≤ Real.sqrt (K * R) * Z)
    (hE : ∀ a b, |E a b| ≤ 1 / (4096 * Ng ^ 11)) :
    |∑ a, ∑ a', φ a * (N + E) a a' * φ' a'| ≤ (Real.sqrt K * Z + 1) * Real.sqrt R := by
  have hNg0 : 0 < Ng := by linarith
  have hsplit : ∑ a, ∑ a', φ a * (N + E) a a' * φ' a' =
      φ ⬝ᵥ (N *ᵥ φ') + ∑ a, ∑ a', φ a * E a a' * φ' a' := by
    simp only [dotProduct, mulVec, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [Matrix.add_apply]; ring
  have hEb : |∑ a, ∑ a', φ a * E a a' * φ' a'| ≤ Ng * Ng * (1 / (4096 * Ng ^ 11)) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have h1 : ∀ a, |∑ a', φ a * E a a' * φ' a'| ≤ Ng * (1 / (4096 * Ng ^ 11)) := by
      intro a
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have : ∀ a', |φ a * E a a' * φ' a'| ≤ 1 / (4096 * Ng ^ 11) := fun a' => by
        rw [abs_mul, abs_mul]
        calc |φ a| * |E a a'| * |φ' a'| ≤ 1 * (1 / (4096 * Ng ^ 11)) * 1 :=
              mul_le_mul (mul_le_mul (hφ a) (hE a a') (abs_nonneg _) zero_le_one) (hφ' a')
                (abs_nonneg _) (by positivity)
          _ = _ := by ring
      refine (Finset.sum_le_sum fun a' _ => this a').trans ?_
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hcard (by positivity)
    refine (Finset.sum_le_sum fun a _ => h1 a).trans ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc Ng Ng]
    exact mul_le_mul_of_nonneg_right hcard (by positivity)
  have hR7 : Ng * Ng * (1 / (4096 * Ng ^ 11)) ≤ Real.sqrt R := by
    refine Real.le_sqrt_of_sq_le (le_trans ?_ hR)
    have e : (Ng * Ng * (1 / (4096 * Ng ^ 11))) ^ 2 = 1 / (4096 ^ 2 * Ng ^ 18) := by field_simp
    rw [e, div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 := pow_le_pow_right₀ hNg (show 14 ≤ 18 by norm_num)
    have h2 : 0 < Ng ^ 14 := by positivity
    nlinarith
  rw [hsplit, Real.sqrt_mul hK] at *
  calc _ ≤ |φ ⬝ᵥ (N *ᵥ φ')| + |∑ a, ∑ a', φ a * E a a' * φ' a'| := abs_add_le _ _
    _ ≤ Real.sqrt K * Real.sqrt R * Z + Real.sqrt R := add_le_add hN (hEb.trans hR7)
    _ = _ := by ring

/-- The vector test of §6.2.4 with a second-chaos part: if the normalized noise vector
`1_P(Nφ')/√c` has norm at most `σZ`, `σ = √K√R`, the second-chaos coordinates satisfy
`|(Eφ')_a| ≤ θ = 1/(4096N_g^{11})` on `P`, `c ≥ N_g^{−8}`, `|κ| ≤ N_g` and `R ≥ N_g^{−13}`, then
`(∑_{a ∈ P} ((N + E)φ')_a²/c_a)^{1/2} ≤ (√K Z + 1)√R`. -/
private theorem stopped_tb_ve {κ : Type} [Fintype κ] (c : κ → ℝ) (P : κ → Prop) [DecidablePred P]
    (φ' : κ → ℝ) {Ng K R Z : ℝ} (hNg : 1 ≤ Ng) (hc : ∀ a, 1 / Ng ^ 8 ≤ c a)
    (hcard : (Fintype.card κ : ℝ) ≤ Ng) (hK : 0 ≤ K) (hR : 1 / Ng ^ 13 ≤ R)
    (N E : Matrix κ κ ℝ)
    (hN : Real.sqrt (∑ a, (if P a then (N *ᵥ φ') a / Real.sqrt (c a) else 0) ^ 2) ≤
      Real.sqrt (K * R) * Z)
    (hE : ∀ a, P a → |(E *ᵥ φ') a| ≤ 1 / (4096 * Ng ^ 11)) :
    Real.sqrt (∑ a, if P a then (∑ a', (N + E) a a' * φ' a') ^ 2 / c a else 0) ≤
      (Real.sqrt K * Z + 1) * Real.sqrt R := by
  have hNg0 : 0 < Ng := by linarith
  have hc0 : ∀ a, 0 < c a := fun a => lt_of_lt_of_le (by positivity) (hc a)
  have hre : ∀ a, (if P a then (∑ a', (N + E) a a' * φ' a') ^ 2 / c a else 0) =
      ((if P a then (N *ᵥ φ') a / Real.sqrt (c a) else 0) +
        (if P a then (E *ᵥ φ') a / Real.sqrt (c a) else 0)) ^ 2 := by
    intro a
    split_ifs
    · rw [← add_div, div_pow, Real.sq_sqrt (hc0 a).le]
      congr 2
      simp only [mulVec, dotProduct, ← Finset.sum_add_distrib, Matrix.add_apply, add_mul]
    · simp
  simp only [hre]
  refine (stoppedSteps_minkowski _ _ _).trans ?_
  have hEv : Real.sqrt (∑ a, (if P a then (E *ᵥ φ') a / Real.sqrt (c a) else 0) ^ 2) ≤
      Real.sqrt R := by
    refine Real.sqrt_le_sqrt ?_
    have h1 : ∀ a, (if P a then (E *ᵥ φ') a / Real.sqrt (c a) else 0) ^ 2 ≤
        (1 / (4096 * Ng ^ 11)) ^ 2 * Ng ^ 8 := by
      intro a
      split_ifs with hP
      · rw [div_pow, Real.sq_sqrt (hc0 a).le, div_le_iff₀ (hc0 a)]
        have h2 : (E *ᵥ φ') a ^ 2 ≤ (1 / (4096 * Ng ^ 11)) ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hE a hP) 2
        have h3 : 1 ≤ Ng ^ 8 * c a := by
          have := mul_le_mul_of_nonneg_left (hc a) (show (0 : ℝ) ≤ Ng ^ 8 by positivity)
          rwa [mul_one_div_cancel (by positivity)] at this
        nlinarith [sq_nonneg ((E *ᵥ φ') a)]
      · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]; positivity
    refine (Finset.sum_le_sum fun a _ => h1 a).trans ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    refine le_trans ?_ hR
    calc (Fintype.card κ : ℝ) * ((1 / (4096 * Ng ^ 11)) ^ 2 * Ng ^ 8)
        ≤ Ng * ((1 / (4096 * Ng ^ 11)) ^ 2 * Ng ^ 8) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = 1 / (4096 ^ 2 * Ng ^ 13) := by field_simp
      _ ≤ 1 / Ng ^ 13 := one_div_le_one_div_of_le (by positivity) (by nlinarith [pow_pos hNg0 13])
  rw [Real.sqrt_mul hK] at hN
  calc _ ≤ Real.sqrt K * Real.sqrt R * Z + Real.sqrt R := add_le_add hN hEv
    _ = _ := by ring

/-- The bilinear test of a sum of noise increments:
`φᵀ(∑_j a_j∑_y d_{jy}X_{jy})φ' = ∑_j a_j∑_y d_{jy}φᵀX_{jy}φ'`. -/
private theorem stopped_bil_sum {κ ι : Type} [Fintype κ] [Fintype ι] (s : Finset ℕ)
    (a : ℕ → ℝ) (d : ℕ → ι → ℝ) (X : ℕ → ι → Matrix κ κ ℝ) (φ φ' : κ → ℝ) :
    φ ⬝ᵥ ((∑ j ∈ s, a j • ∑ y, d j y • X j y) *ᵥ φ') =
      ∑ j ∈ s, a j * ∑ y, d j y * (φ ⬝ᵥ (X j y *ᵥ φ')) := by
  simp only [sum_mulVec, dotProduct_sum, smul_mulVec, dotProduct_smul, smul_eq_mul,
    Finset.mul_sum]

/-- The coordinates of a sum of noise increments applied to `φ'`:
`((∑_j a_j∑_y d_{jy}X_{jy})φ')_c = ∑_j a_j∑_y d_{jy}(X_{jy}φ')_c`. -/
private theorem stopped_vec_sum {κ ι : Type} [Fintype κ] [Fintype ι] (s : Finset ℕ)
    (a : ℕ → ℝ) (d : ℕ → ι → ℝ) (X : ℕ → ι → Matrix κ κ ℝ) (φ' : κ → ℝ) (c : κ) :
    ((∑ j ∈ s, a j • ∑ y, d j y • X j y) *ᵥ φ') c =
      ∑ j ∈ s, a j * ∑ y, d j y * (X j y *ᵥ φ') c := by
  simp only [sum_mulVec, smul_mulVec, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Finset.mul_sum]

/-- A sum of symmetric noise increments is symmetric. -/
private theorem stopped_sym_sum {κ ι : Type} [Fintype ι] (s : Finset ℕ)
    (a : ℕ → ℝ) (d : ℕ → ι → ℝ) (X : ℕ → ι → Matrix κ κ ℝ) (hX : ∀ j y, (X j y)ᵀ = X j y) :
    (∑ j ∈ s, a j • ∑ y, d j y • X j y)ᵀ = ∑ j ∈ s, a j • ∑ y, d j y • X j y := by
  simp only [transpose_sum, transpose_smul, hX]

/-- Conjugating a sum of noise increments by a diagonal matrix. -/
private theorem stopped_diag_sum {κ ι : Type} [Fintype κ] [DecidableEq κ] [Fintype ι]
    (s : Finset ℕ) (a : ℕ → ℝ) (d : ℕ → ι → ℝ) (X : ℕ → ι → Matrix κ κ ℝ) (e : κ → ℝ) :
    diagonal e * (∑ j ∈ s, a j • ∑ y, d j y • X j y) * diagonal e =
      ∑ j ∈ s, a j • ∑ y, d j y • (diagonal e * X j y * diagonal e) := by
  simp only [Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul]

/-- The second-chaos test against a single entry: `∑_{ab} 1_{(a,b) = (p,q)}E_{ab} = E_{pq}`. -/
private theorem stopped_ent_sum {κ : Type} [Fintype κ] [DecidableEq κ] (E : Matrix κ κ ℝ)
    (p q : κ) :
    ∑ a, ∑ b, (of fun a b => if a = p ∧ b = q then (1 : ℝ) else 0) a b * E a b = E p q := by
  simp [ite_and]

/-- The second-chaos test against a row: `∑_{a a'} 1_{a = c}φ(a')E_{aa'} = (Eφ)_c`. -/
private theorem stopped_row_sum {κ : Type} [Fintype κ] [DecidableEq κ] (E : Matrix κ κ ℝ)
    (φ : κ → ℝ) (c : κ) :
    ∑ a, ∑ a', (of fun a a' => if a = c then φ a' else 0) a a' * E a a' = (E *ᵥ φ) c := by
  simp only [of_apply, ite_mul, zero_mul]
  rw [Finset.sum_eq_single c (fun a _ ha => Finset.sum_eq_zero fun b _ => if_neg ha) (by simp)]
  simp only [if_pos rfl, mulVec, dotProduct]
  exact Finset.sum_congr rfl fun b _ => mul_comm _ _

/-- The bracket lower bounds of §6.2.4 at `N_g`: for `1 ≤ J ≤ 2^{nd}`, `4^{nd} ≤ N_g`,
`v ≥ N_g^{−1}` and `i ≤ nd`: `v4^{−i}/J^{24} ≥ N_g^{−14}` and `v/J^{24} ≥ N_g^{−13}`. -/
private theorem stopped_R_low {Ng v J : ℝ} (nd i : ℕ) (hNg : 1 ≤ Ng) (hv : Ng⁻¹ ≤ v)
    (hJ1 : 1 ≤ J) (hJ : J ≤ 2 ^ nd) (h4 : (4 : ℝ) ^ nd ≤ Ng) (hi : i ≤ nd) :
    1 / Ng ^ 14 ≤ v * (1 / 4) ^ i / J ^ 24 ∧ 1 / Ng ^ 13 ≤ v / J ^ 24 := by
  have hNg0 : 0 < Ng := by linarith
  have hJ0 : 0 < J := by linarith
  have hJ2 : J ^ 2 ≤ Ng := by
    calc J ^ 2 ≤ ((2 : ℝ) ^ nd) ^ 2 := pow_le_pow_left₀ hJ0.le hJ 2
      _ = 4 ^ nd := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
      _ ≤ Ng := h4
  have hJ24 : J ^ 24 ≤ Ng ^ 12 := by
    calc J ^ 24 = (J ^ 2) ^ 12 := by rw [← pow_mul]
      _ ≤ Ng ^ 12 := pow_le_pow_left₀ (by positivity) hJ2 12
  have h4i : 1 / Ng ≤ (1 / 4 : ℝ) ^ i := by
    have : (4 : ℝ) ^ i ≤ Ng := le_trans (pow_le_pow_right₀ (by norm_num) hi) h4
    rw [_root_.one_div_pow]
    exact one_div_le_one_div_of_le (by positivity) this
  have hv' : 1 / Ng ≤ v := by rw [one_div]; exact hv
  have hvJ : 1 / Ng ^ 13 ≤ v / J ^ 24 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : 1 ≤ v * Ng := by
      have := mul_le_mul_of_nonneg_right hv' hNg0.le
      rwa [one_div_mul_cancel hNg0.ne'] at this
    calc 1 * J ^ 24 ≤ 1 * Ng ^ 12 := by linarith
      _ ≤ v * Ng * Ng ^ 12 := mul_le_mul_of_nonneg_right this (by positivity)
      _ = v * Ng ^ 13 := by ring
  refine ⟨?_, hvJ⟩
  have h1 : v * (1 / 4) ^ i / J ^ 24 ≥ (v / J ^ 24) * (1 / Ng) := by
    rw [ge_iff_le, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h4i
      (le_trans (by positivity) hv')) (by positivity)
  calc 1 / Ng ^ 14 = 1 / Ng ^ 13 * (1 / Ng) := by field_simp
    _ ≤ v / J ^ 24 * (1 / Ng) := mul_le_mul_of_nonneg_right hvJ (by positivity)
    _ ≤ _ := h1

set_option maxHeartbeats 1000000 in
-- one context carries the three exceptional events and the deterministic bound
/-- The proof of `spatial_stoppedCompare`. -/
private theorem stopped_main (κm κp mlo mhi bin Bin J0 J60 d₀ : ℝ)
    (hκ : 0 < κm ∧ κm ≤ 1 / 4 ∧ 4 ≤ κp) (hm : 0 < mlo ∧ mlo ≤ mhi) (hb : 0 < bin ∧ bin ≤ Bin)
    (hd₀ : 0 < d₀) :
    ∃ η₀ Λ₀ : ℝ, 0 < η₀ ∧ 0 < Λ₀ ∧ ∀ Cdisp D : ℝ, 0 < D →
    ∃ CD N0 : ℝ, 0 < CD ∧ ∀ (l : ℕ) [NeZero l] (n : ℕ)
      (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)] (P : ∀ k, Measure (Ωs k))
      [∀ k, IsProbabilityMeasure (P k)] (g : GridNodes n) (γ m x Ng v rrow rsm Λ : ℝ) (k₀ : ℕ)
      (T : GridSpace (Site l) n Ωs → Track l) (τ : GridSpace (Site l) n Ωs → ℕ)
      (lam : ℕ → GridSpace (Site l) n Ωs → ℝ)
      (Rm dd ee : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ)
      (B : ℕ → Site l → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (ddc : ℕ → ℝ)
      (A : Set (GridSpace (Site l) n Ωs)),
      0 < γ → γ ≤ 1 → m = 1 / γ → N0 ≤ Ng → (l : ℝ) ^ 2 ≤ Ng → g.MeshCond Ng 36 → 1 ≤ x →
      Ng⁻¹ ≤ v →
      0 ≤ rrow → 0 ≤ rsm → 0 ≤ Λ → Λ ≤ Λ₀ →
      gridTime g n - gridTime g k₀ ≤ 1 + Real.log ((l : ℝ) ^ 2) →
      (∀ ω j, (T ω).s j = gridTime g (k₀ + j)) → (∀ ω ω', (T ω).ret = (T ω').ret) →
      (∀ ω, (T ω).Consistent) →
      (∀ j a, Measurable[gridPast (k₀ + j)] fun ω => ((T ω).dat j).c a) →
      (∀ j a b, Measurable[gridPast (k₀ + j)] fun ω => ((T ω).dat j).D a b) →
      (∀ j a, Measurable[gridPast (k₀ + j)] fun ω => ((T ω).pre j).c a) →
      (∀ j a b, Measurable[gridPast (k₀ + j)] fun ω => ((T ω).pre j).D a b) →
      (∀ j a b, Measurable[gridPast (k₀ + j)] fun ω => Rm j ω a b) →
      (∀ j y a b, Measurable[gridPast (k₀ + j)] fun ω => B j y ω a b) →
      (∀ j, Measurable[gridPast (k₀ + j)] (lam j)) →
      (∀ j, MeasurableSet[gridPast (k₀ + j)] {ω | τ ω ≤ j}) → (∀ ω, k₀ + τ ω ≤ n) →
      MeasurableSet[gridPast k₀] A →
      (∀ ω ∈ A, (T ω).BasicHyp m κm κp mlo mhi bin Bin J0 J60 (τ ω)) →
      (∀ ω ∈ A, ∃ η, 0 ≤ η ∧ (η ≤ η₀ ∨ ((T ω).ret = ∅ ∧ η ≤ 1 / 4)) ∧
        (T ω).MassDrift η (τ ω)) →
      (∀ ω ∈ A, (T ω).Returns m κm κp d₀ Λ (fun j => lam j ω) (τ ω)) →
      (∀ ω ∈ A, ∀ j < τ ω,
        StepDecomp g γ x k₀ (T ω) (Rm j ω) (fun y => B j y ω) (dd j ω) (ee j ω) ω j ∧
          StepBounds g γ k₀ (T ω) m κm κp v rrow rsm Cdisp (Rm j ω) (fun y => B j y ω) j) →
      (∀ j ω, (dd j ω)ᵀ = dd j ω ∧ ∀ a, ∑ b, dd j ω a b = 0) →
      (∀ j a b, Measurable[gridPast (k₀ + j + 1)] fun ω => dd j ω a b) →
      (∀ j a b, (gridMeasure P)[fun ω => dd j ω a b | gridPast (k₀ + j)]
        =ᵐ[gridMeasure P] 0) →
      (∀ j ω, ∑ a, ∑ b, |dd j ω a b| ≤ ddc j) →
      ∑ j ∈ Finset.range n, ddc j ^ 2 ≤ Ng ^ (-24 : ℝ) →
      (∀ ω ∈ A, ∑ j ∈ Finset.range (τ ω), ∑ a, ∑ b, |ee j ω a b| ≤ Ng ^ (-14 : ℝ)) →
      (∀ ω ∈ A, ∀ j < τ ω, ∀ a, Ng ^ (-8 : ℝ) ≤ ((T ω).dat j).c a) →
      CondFail l (gridMeasure P) A {ω | ∃ t, 0 < t ∧ t ≤ τ ω ∧ ∃ w z, (T ω).Admissible t w ∧
        (T ω).Admissible t z ∧
        CD * (Real.sqrt (v * (1 + Real.log ((l : ℝ) ^ 2))) +
            rrow * Real.sqrt (1 + Real.log ((l : ℝ) ^ 2)) +
            rsm * (1 + Real.log ((l : ℝ) ^ 2))) *
          Real.sqrt ((T ω).action t w * (T ω).action t z) < |(T ω).gridMart t w z|} D :=
 by
  classical
  obtain ⟨η₁, Λ₀, hη₁, hΛ₀, hTD⟩ := spatial_testsDet κm κp mlo mhi bin Bin J0 J60 d₀ hκ hm hb hd₀
  refine ⟨min η₁ (1 / 4), Λ₀, lt_min hη₁ (by norm_num), hΛ₀, fun Cdisp D hD => ?_⟩
  set Cd : ℝ := max Cdisp 1 with hCd
  have hCd1 : 1 ≤ Cd := le_max_right _ _
  set Nmul : ℕ := 4 + ⌊3 * Real.log 2 / d₀⌋₊ with hNmul
  obtain ⟨C, hC, hTDC⟩ := hTD Cd (by linarith) Nmul
  have hmhi : 0 < mhi := hm.1.trans_le hm.2
  set a6 : ℝ := 6 + 1 / d₀ with ha6
  have ha6p : 0 < a6 := by positivity
  set H0 : ℝ := 16 * 4 ^ 38 * Cd with hH0
  set Ksc : ℝ := 576 * 2 ^ 38 * H0 ^ 2 * mhi with hKsc
  set Kve : ℝ := 64 * H0 * mhi with hKve
  set KM : ℝ := max Ksc Kve with hKM
  set Kop : ℝ := 64 * (3 + a6 + D) with hKop
  set KK : ℝ := 432 * KM * (4 * a6 + D + 3) + 54 * a6 with hKK
  set Ctot : ℝ := Real.sqrt Kop + Real.sqrt KK + 3 + Real.sqrt a6 + a6 with hCtot
  have hKsc0 : 0 < Ksc := by positivity
  have hKve0 : 0 < Kve := by positivity
  have hKM0 : 0 < KM := lt_max_of_lt_left hKsc0
  obtain ⟨N1, hN10, hN1⟩ := stoppedSteps_poly_exp (30 * a6) (3 + D) (1 / 2 ^ 27) (by positivity)
  refine ⟨C * Ctot, max N1 2, by positivity, ?_⟩
  intro l _ n Ωs _ P _ g γ m x Ng v rrow rsm Λ k₀ T τ lam Rm dd ee B ddc A hγ hγ1 hmγ hN0 hlN hmesh
    hx hv hrr hrs hΛ0 hΛ htime hsT hret hcons hdcm hdDm hpcm hpDm hRmm hBm hlamm hτm hτn hA hBH
    hMD hRet hStep hdds hddm hddmean hddc hddsum hee hlow
  unfold CondFail
  have hstd : IsProbabilityMeasure (stdGauss (Site l)) := by unfold stdGauss; infer_instance
  have hμ : IsProbabilityMeasure (gridMeasure (ι := Site l) P) := by
    unfold gridMeasure; infer_instance
  rcases A.eq_empty_or_nonempty with hAe | ⟨ω₁, hω₁⟩
  · simp [hAe]
  -- numerics
  have hNg2 : 2 ≤ Ng := le_trans (le_max_right _ _) hN0
  have hNg1 : 1 ≤ Ng := by linarith
  have hNg0 : 0 < Ng := by linarith
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne l)
  set V : ℝ := (l : ℝ) ^ 2 with hV
  have hV1 : 1 ≤ V := by nlinarith
  have hV0 : 0 < V := by linarith
  have hlV : (l : ℝ) ≤ V := by nlinarith
  have hVN : V ≤ Ng := hlN
  set p : ℝ := 1 + Real.log V with hp
  have hlogV : 0 ≤ Real.log V := Real.log_nonneg hV1
  have hp1 : 1 ≤ p := by linarith
  have hpN : p ≤ Ng := by
    have := Real.log_le_sub_one_of_pos hV0
    linarith
  have hv0 : 0 < v := lt_of_lt_of_le (inv_pos.2 hNg0) hv
  have hγ0 : 0 < γ := hγ
  have hm0 : 0 < m := by rw [hmγ]; positivity
  have hN8 : Ng ^ (-8 : ℝ) = 1 / Ng ^ 8 := by rw [Real.rpow_neg hNg0.le, one_div]; norm_cast
  have hN14 : Ng ^ (-14 : ℝ) = 1 / Ng ^ 14 := by rw [Real.rpow_neg hNg0.le, one_div]; norm_cast
  have hN24 : Ng ^ (-24 : ℝ) = 1 / Ng ^ 24 := by rw [Real.rpow_neg hNg0.le, one_div]; norm_cast
  have hN36 : g.mesh ≤ 1 / Ng ^ 36 := by
    have h := hmesh
    unfold GridNodes.MeshCond at h
    rwa [Real.rpow_neg hNg0.le, ← one_div, show ((36 : ℝ)) = ((36 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast] at h
  -- the node times
  set s : ℕ → ℝ := fun j => gridTime g (k₀ + j) with hs
  have hs_mono : Monotone s := fun a b h => stoppedSteps_time_mono g (by omega)
  have hs_lt : ∀ j, k₀ + j < n → s j < s (j + 1) := fun j hj =>
    (stoppedSteps_time_step g hj).1
  have hs_step : ∀ j, k₀ + j < n → s (j + 1) - s j ≤ 1 / Ng ^ 36 := fun j hj =>
    (stoppedSteps_time_step g hj).2.trans hN36
  have hNg36 : 1 / Ng ^ 36 ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have := le_self_pow₀ hNg1 (by norm_num : (36 : ℕ) ≠ 0)
    linarith
  have hlog2 := testsDetSteps_log2
  -- the largest stopping index on `A`
  obtain ⟨ωs, hωsA, hmax⟩ : ∃ ωs ∈ A, ∀ ω ∈ A, τ ω ≤ τ ωs := by
    set S := (Finset.range (n + 1)).filter (fun k => ∃ ω ∈ A, τ ω = k) with hS
    have hSn : S.Nonempty := ⟨τ ω₁, Finset.mem_filter.2 ⟨Finset.mem_range.2
      (by have := hτn ω₁; omega), ω₁, hω₁, rfl⟩⟩
    obtain ⟨ωs, hωsA, hωs⟩ := (Finset.mem_filter.1 (S.max'_mem hSn)).2
    refine ⟨ωs, hωsA, fun ω hω => ?_⟩
    rw [hωs]
    exact S.le_max' _ (Finset.mem_filter.2 ⟨Finset.mem_range.2 (by have := hτn ω; omega),
      ω, hω, rfl⟩)
  set top := τ ωs with htop
  have htopn : k₀ + top ≤ n := hτn ωs
  obtain ⟨-, -, h2ℓ, hℓtop, -⟩ := hBH ωs hωsA
  rw [hsT] at h2ℓ hℓtop
  have hell_mono : ∀ a b : ℝ, a ≤ b → ellAt m a ≤ ellAt m b := fun a b h => by
    unfold ellAt; exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) hm0.le
  have hℓ0l : ellAt m (s 0) ≤ l :=
    (hell_mono _ _ (hs_mono (Nat.zero_le top))).trans hℓtop
  obtain ⟨nd, ⟨hn1, hn2⟩, -⟩ := interp_scale_unique l (ellAt m (s 0)) (by linarith) hℓ0l
  -- the schedule
  have hR : ∀ j ∈ (T ωs).ret, ∀ j' ∈ (T ωs).ret, j < j' → d₀ ≤ s j' - s j := by
    intro j hj j' hj' hjj
    have := (hRet ωs hωsA).2.1 j hj j' hj' hjj
    rwa [hsT, hsT] at this
  have hptop : s top - s 0 ≤ p := by
    have h1 : s top ≤ gridTime g n := stoppedSteps_time_mono g htopn
    have h2 : s 0 = gridTime g k₀ := by simp [hs]
    linarith [htime]
  obtain ⟨u, ep, Ne, Nmax, hu0, humono, hule, hpiece, hcount, hNmax, hNe⟩ :=
    stoppedSteps_sched l m d₀ p s (T ωs).ret top nd hd₀ hm0
      (fun j hj => hs_lt j (by omega))
      (fun j hj => (hs_step j (by omega)).trans (hNg36.trans (by linarith)))
      hR hn1 hn2 hℓtop hptop hp1
  have hNmaxN : (Nmax : ℝ) ≤ a6 * Ng := by
    calc (Nmax : ℝ) ≤ a6 * p := hNmax
      _ ≤ a6 * Ng := mul_le_mul_of_nonneg_left hpN ha6p.le
  have hun : ∀ J, k₀ + u J ≤ n := fun J => (Nat.add_le_add_left (hule J) k₀).trans htopn
  have humJ : ∀ J, u J ≤ u (J + 1) := fun J => humono (Nat.le_succ J)
  -- the effective coefficients and the tests
  obtain ⟨ind, hind⟩ : ∃ ind : ℕ → GridSpace (Site l) n Ωs → ℝ,
      ind = fun j ω => if ω ∈ A ∧ j < τ ω then 1 else 0 := ⟨_, rfl⟩
  obtain ⟨Bt, hBt⟩ : ∃ Bt : ℕ → Site l → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ,
      Bt = fun j y ω => ind j ω • B j y ω := ⟨_, rfl⟩
  obtain ⟨σsc, hσsc⟩ : ∃ σsc : ℕ → ℕ → ℤ × ℤ → ℝ,
      σsc = fun J q b => Real.sqrt (Ksc * v * (1 / 4) ^ (q - ep J) / interpJap b ^ 24) :=
    ⟨_, rfl⟩
  obtain ⟨asc, hasc⟩ : ∃ asc : ℕ → (q : ℕ) → Site (2 ^ (nd - q)) → ℤ × ℤ → ℕ →
      GridSpace (Site l) n Ωs → Site l → ℝ,
      asc = fun J q Q b i ω y => if k₀ + u J ≤ i ∧ i < k₀ + u (J + 1) then
        (testHat l nd q Q ⬝ᵥ (Bt (i - k₀) y ω *ᵥ testHat l nd q (interpShift nd q Q b))) /
          σsc J q b else 0 := ⟨_, rfl⟩
  have hIcc : ∀ J, (Finset.Icc (k₀ + u J) (k₀ + u (J + 1))).Nonempty := fun J =>
    ⟨k₀ + u J, Finset.mem_Icc.2 ⟨le_rfl, Nat.add_le_add_left (humJ J) k₀⟩⟩
  obtain ⟨Zs, hZs⟩ : ∃ Zs : ℕ → (q : ℕ) → Site (2 ^ (nd - q)) → ℤ × ℤ →
      GridSpace (Site l) n Ωs → ℝ,
      Zs = fun J q Q b ω => (Finset.Icc (k₀ + u J) (k₀ + u (J + 1))).sup' (hIcc J) fun k =>
        |∑ i ∈ Finset.Ico (k₀ + u J) k, boxInd x (drawAt ω i) * Real.sqrt (g.stepVarN γ i) *
          ∑ y, asc J q Q b i ω y * drawAt ω i y| := ⟨_, rfl⟩
  obtain ⟨σve, hσve⟩ : ∃ σve : ℤ × ℤ → ℝ,
      σve = fun b => Real.sqrt (Kve * v / interpJap b ^ 24) := ⟨_, rfl⟩
  obtain ⟨bve, hbve⟩ : ∃ bve : (J : ℕ) → Site (2 ^ (nd - ep J)) → ℤ × ℤ → ℕ → Site l →
      GridSpace (Site l) n Ωs → Site l → ℝ,
      bve = fun J Q b i y ω c => if k₀ + u J ≤ i ∧ i < k₀ + u (J + 1) then
        (if interpSq nd (ep J) (interpSite l nd c) = Q then
          (Bt (i - k₀) y ω *ᵥ testHat l nd (ep J) (interpShift nd (ep J) Q b)) c /
            Real.sqrt (((T ω).dat (u J)).c c) else 0) / σve b else 0 := ⟨_, rfl⟩
  obtain ⟨Zv, hZv⟩ : ∃ Zv : (J : ℕ) → Site (2 ^ (nd - ep J)) → ℤ × ℤ →
      GridSpace (Site l) n Ωs → ℝ,
      Zv = fun J Q b ω => (Finset.Icc (k₀ + u J) (k₀ + u (J + 1))).sup' (hIcc J) fun k =>
        Real.sqrt (∑ c, (∑ i ∈ Finset.range k, boxInd x (drawAt ω i) *
          Real.sqrt (g.stepVarN γ i) * ∑ y, drawAt ω i y * bve J Q b i y ω c) ^ 2) := ⟨_, rfl⟩
  obtain ⟨dJ, hdJ⟩ : ∃ dJ : ℕ → GridSpace (Site l) n Ωs → Site l → ℝ,
      dJ = fun J ω a => 1 / Real.sqrt (((T ω).dat (u J)).c a) := ⟨_, rfl⟩
  obtain ⟨Mb, hMb⟩ : ∃ Mb : ℕ → ℕ → Site l → GridSpace (Site l) n Ωs →
      Matrix (Site l) (Site l) ℝ,
      Mb = fun J i y ω => if k₀ + u J ≤ i ∧ i < k₀ + u (J + 1) then
        diagonal (dJ J ω) * Bt (i - k₀) y ω * diagonal (dJ J ω) else 0 := ⟨_, rfl⟩
  obtain ⟨Xr, hXr⟩ : ∃ Xr : ℕ → ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ,
      Xr = fun J k ω => ∑ i ∈ Finset.range k, (boxInd x (drawAt ω i) *
        Real.sqrt (g.stepVarN γ i)) • ∑ y, drawAt ω i y • Mb J i y ω := ⟨_, rfl⟩
  set Zn : ℝ := Real.sqrt (64 * (Real.log (6 * (Nmax + 1) * V) + D * Real.log V)) with hZn
  set θ : ℝ := 1 / (4096 * Ng ^ 11) with hθ
  obtain ⟨Went, hWent⟩ : ∃ Went : Site l × Site l → Matrix (Site l) (Site l) ℝ,
      Went = fun pr => of fun a b => if a = pr.1 ∧ b = pr.2 then 1 else 0 := ⟨_, rfl⟩
  obtain ⟨Wvec, hWvec⟩ : ∃ Wvec : ℕ → Site l → ℤ × ℤ → Matrix (Site l) (Site l) ℝ,
      Wvec = fun J c b => of fun a a' => if a = c then testHat l nd (ep J)
        (interpShift nd (ep J) (interpSq nd (ep J) (interpSite l nd c)) b) a' else 0 :=
    ⟨_, rfl⟩
  obtain ⟨ddS, hddS⟩ : ∃ ddS : Matrix (Site l) (Site l) ℝ → ℕ → ℕ →
      GridSpace (Site l) n Ωs → ℝ,
      ddS = fun W lo k ω => ∑ j ∈ Finset.Ico lo k,
        (if j < τ ω then ∑ a, ∑ b, W a b * dd j ω a b else 0) := ⟨_, rfl⟩
  obtain ⟨wt, hwt⟩ : ∃ wt : ℕ → (Σ _ : ℕ, ℤ × ℤ) → ℝ,
      wt = fun J i => if i.1 < nd then (1 / 2) ^ (i.1 - ep J) / interpJap i.2 ^ 9 / 27
        else 1 / interpJap i.2 ^ 9 / 27 := ⟨_, rfl⟩
  obtain ⟨Sm, hSm⟩ : ∃ Sm : ℕ → Finset (Σ _ : ℕ, ℤ × ℤ),
      Sm = fun J => (Finset.Ico (ep J) (nd + 1)).sigma
        (fun q => testOffs nd (if q < nd then q else ep J)) := ⟨_, rfl⟩
  obtain ⟨Zm, hZm⟩ : ∃ Zm : ℕ → Site (2 ^ nd) → (Σ _ : ℕ, ℤ × ℤ) →
      GridSpace (Site l) n Ωs → ℝ,
      Zm = fun J x' i ω => if i.1 < nd then Zs J i.1 (interpSq nd i.1 x') i.2 ω
        else Zv J (interpSq nd (ep J) x') i.2 ω := ⟨_, rfl⟩
  set lamM : ℝ := Nmax * Real.log (1 + 4 * Real.exp 2) + (D + 1) * Real.log V + Real.log 3
    with hlamM
  -- the three exceptional events
  set Edd : Set (GridSpace (Site l) n Ωs) := {ω | ∃ J < Nmax,
    (∃ pr, ∃ k, u J ≤ k ∧ k ≤ u (J + 1) ∧ θ ≤ |ddS (Went pr) (u J) k ω|) ∨
    (∃ c, ∃ b ∈ testOffs nd (ep J), ∃ k, u J ≤ k ∧ k ≤ u (J + 1) ∧
      θ ≤ |ddS (Wvec J c b) (u J) k ω|)} with hEdd
  set Eop : Set (GridSpace (Site l) n Ωs) := {ω | ∃ J < Nmax, ∃ k, k₀ + u J ≤ k ∧
    k ≤ k₀ + u (J + 1) ∧ ∃ w : Site l → ℝ, Zn * Real.sqrt v * ∑ p, w p ^ 2 <
      |w ⬝ᵥ (Xr J k ω *ᵥ w)|} with hEop
  set Emom : Set (GridSpace (Site l) n Ωs) := {ω | ∃ x' ∈ (Finset.univ : Finset (Site (2 ^ nd))),
    lamM ≤ ∑ J ∈ Finset.range Nmax, ∑ i ∈ Sm J, wt J i * (Zm J x' i ω ^ 2 / 8)} with hEmom
  set VD : ℝ := V ^ (-D) with hVD
  have hVD0 : 0 < VD := Real.rpow_pos_of_pos hV0 _
  -- measurability of the effective coefficients
  have hindm : ∀ j, Measurable[gridPast (k₀ + j)] (ind j) := by
    intro j
    have hs' : MeasurableSet[gridPast (k₀ + j)] {ω | ω ∈ A ∧ j < τ ω} := by
      have h1 := (hτm j).compl
      simp only [Set.compl_setOf, not_le] at h1
      exact (gridPast_mono (Nat.le_add_right k₀ j) _ hA).inter h1
    rw [hind]
    exact Measurable.ite hs' measurable_const measurable_const
  have hBtm : ∀ j y a b, Measurable[gridPast (k₀ + j)] fun ω => Bt j y ω a b := by
    intro j y a b
    rw [hBt]
    simp only [Matrix.smul_apply, smul_eq_mul]
    exact (hindm j).mul (hBm j y a b)
  have hBt_on : ∀ ω ∈ A, ∀ j y, Bt j y ω = if j < τ ω then B j y ω else 0 := by
    intro ω hω j y
    rw [hBt, hind]
    by_cases h : j < τ ω
    · simp [hω, h]
    · simp [h]
  have hBt_sym : ∀ j y ω, (Bt j y ω)ᵀ = Bt j y ω := by
    intro j y ω
    rw [hBt, hind]
    by_cases h : ω ∈ A ∧ j < τ ω
    · simp only [if_pos h, one_smul]
      exact ((hStep ω h.1 j h.2).2.2.1 y).1
    · simp [if_neg h]
  have hcJm : ∀ J a, Measurable[gridPast (k₀ + u J)] fun ω => ((T ω).dat (u J)).c a :=
    fun J a => hdcm (u J) a
  have hsumΔ : ∀ a b, a ≤ b → ∑ j ∈ Finset.Ico a b, (s (j + 1) - s j) = s b - s a := by
    intro a b hab
    rw [Finset.sum_Ico_eq_sub _ hab, Finset.sum_range_sub, Finset.sum_range_sub]; ring
  have hlen2 : ∀ J < Nmax, s (u (J + 1)) - s (u J) ≤ 2 := fun J hJ => by
    have := (hpiece J hJ).2.2.1
    have hl2 : Real.log 2 < 1 := (Real.log_lt_iff_lt_exp (by norm_num)).2 (by
      have := Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0); linarith)
    linarith
  have hwsplit : ∀ J, ∀ F : ℕ → ℝ, ∑ i ∈ Finset.range n,
      (if k₀ + u J ≤ i ∧ i < k₀ + u (J + 1) then F i else 0) =
        ∑ j ∈ Finset.Ico (u J) (u (J + 1)), F (k₀ + j) := by
    intro J F
    rw [← Finset.sum_range_add_sum_Ico _ (hun (J + 1))]
    have h0 : ∑ i ∈ Finset.Ico (k₀ + u (J + 1)) n,
        (if k₀ + u J ≤ i ∧ i < k₀ + u (J + 1) then F i else 0) = 0 :=
      Finset.sum_eq_zero fun i hi => by rw [Finset.mem_Ico] at hi; rw [if_neg (by omega)]
    rw [h0, add_zero, Finset.range_eq_Ico]
    exact stoppedSteps_window_sum F k₀ (u J) (u (J + 1)) (u (J + 1)) 0 (Nat.zero_le _)
      (humJ J) le_rfl
  -- the facts at one step of one piece
  have hstepfacts : ∀ ω ∈ A, ∀ J < Nmax, ∀ j, u J ≤ j → j < u (J + 1) → j < τ ω →
      (T ω).epoch j ≤ nd ∧ ep J ≤ (T ω).epoch j + 1 ∧ (T ω).epoch j ≤ ep J + 1 ∧
      (∀ I, (interpGrid l nd ((T ω).epoch j)).cellMass ((T ω).dat j).c I ≤ mhi) ∧
      0 < ellAt m (s j) ∧ ellAt m (s j) ≤ 2 * ((l : ℝ) / 2 ^ nd * 2 ^ ep J) ∧
      ((T ω).dat j).IsMarkov ∧
      (∀ a, ∑ b, ((T ω).dat j).P a b * (1 + SpatialData.rho (ellAt m (s j)) a b) ^ 40 ≤ Cd) ∧
      (∀ a, ((T ω).dat j).c a ≤ 2 * ((T ω).dat (u J)).c a) ∧
      StepBounds g γ k₀ (T ω) m κm κp v rrow rsm Cdisp (Rm j ω) (fun y => B j y ω) j ∧
      0 ≤ s (j + 1) - s j := by
    intro ω hω J hJ j hj1 hj2 hjτ
    have hBω := hBH ω hω
    have hsω : ∀ i < τ ω, (T ω).s i < (T ω).s (i + 1) := fun i hi => by
      rw [hsT, hsT]; exact hs_lt i (by have := hτn ω; omega)
    have hn1' : ellAt m ((T ω).s 0) ≤ (l : ℝ) / 2 ^ nd := by rw [hsT]; exact hn1
    have hn2' : (l : ℝ) / 2 ^ nd < 2 * ellAt m ((T ω).s 0) := by rw [hsT]; exact hn2
    obtain ⟨-, -, -, hep_nd, hlo, hhi, hG, -⟩ := testsDetSteps_setup (T ω)
      ⟨hκ.2.1, hκ.2.2⟩ hsω hBω hn1' hn2' hjτ.le
    rw [hsT] at hlo hhi
    obtain ⟨-, -, -, -, hpw⟩ := hpiece J hJ
    obtain ⟨hw1, hw2⟩ := hpw j hj1 hj2.le
    have hr0 : 0 < (l : ℝ) / 2 ^ nd := by positivity
    obtain ⟨hc1, hc2⟩ := testsDetSteps_ep_close hr0 hlo hhi hw1 hw2
    obtain ⟨hDec, hSB⟩ := hStep ω hω j hjτ
    have hdisp : ∀ a, ∑ b, ((T ω).dat j).P a b * (1 + SpatialData.rho (ellAt m (s j)) a b) ^ 40
        ≤ Cd := fun a => by
      have := hSB.1.2.2.2.2 a
      rw [hsT] at this
      exact this.trans (le_max_left _ _)
    have hℓpos : 0 < ellAt m (s j) := by unfold ellAt; positivity
    -- the mass comparison inside the piece
    obtain ⟨η, hη0, hηor, hmd⟩ := hMD ω hω
    have hη4 : η ≤ 1 / 4 := by
      rcases hηor with h | h
      · exact h.trans (min_le_right _ _)
      · exact h.2
    have hret' : ∀ i ∈ (T ω).ret, ¬ (u J < i ∧ i ≤ j) := by
      intro i hi ⟨h1, h2⟩
      rw [hret ω ωs] at hi
      exact (hpiece J hJ).2.2.2.1 i hi ⟨h1, by omega⟩
    have hsuj : (T ω).s (u J) ≤ (T ω).s j := by rw [hsT, hsT]; exact hs_mono hj1
    have hsuj2 : (T ω).s j - (T ω).s (u J) ≤ 4 * Real.log 2 := by
      rw [hsT, hsT]
      have h1 := hs_mono hj2.le
      have h2 := (hpiece J hJ).2.2.1
      linarith
    have hmass := fun a => (testsDetSteps_mass (T ω) (hcons ω) hBω.1 hmd hη4 hj1 hjτ.le hret'
      hsuj hsuj2 a).1
    refine ⟨hep_nd, hc2, hc1, fun I => (hBω.2.1 j hjτ.le _ hG I).2.1, hℓpos, hw2,
      (hBω.1 j hjτ.le).1, hdisp, hmass, hSB, ?_⟩
    have := hs_lt j (by have := hτn ω; omega)
    linarith
  -- the scalar, vector and matrix brackets of one step
  have hsc_br : ∀ ω ∈ A, ∀ J < Nmax, ∀ q, ep J ≤ q → q < nd → ∀ (Q : Site (2 ^ (nd - q))) b,
      b ∈ testOffs nd q → ∀ j, u J ≤ j → j < u (J + 1) → j < τ ω →
      g.stepVarN γ (k₀ + j) * ∑ y, (testHat l nd q Q ⬝ᵥ
          (B j y ω *ᵥ testHat l nd q (interpShift nd q Q b))) ^ 2 ≤
        Ksc * v * (1 / 4) ^ (q - ep J) / interpJap b ^ 24 / 2 * (s (j + 1) - s j) := by
    intro ω hω J hJ q hq1 hq2 Q b hb j hj1 hj2 hjτ
    obtain ⟨he3, he1, he2, hM, hℓ, hℓw, hMk, hdisp, -, hSB, hΔ⟩ :=
      hstepfacts ω hω J hJ j hj1 hj2 hjτ
    have h4 := hSB.2.2.2 (testHat l nd q Q) (testHat l nd q (interpShift nd q Q b))
    rw [hsT, hsT] at h4
    have hr := stoppedSteps_sc_rate l ((T ω).dat j) hMk nd q (ep J) ((T ω).epoch j) hq2.le hq1
      he1 (by omega) he3 hM Q b hb hℓ hℓw hdisp
    have hjb := testsDetSteps_jap_pos b
    have hjb1 : 1 ≤ interpJap b := by
      have := (testsDetSteps_jap_ge b).1; have := abs_nonneg (b.1 : ℝ); linarith
    have h2438 : 1 / interpJap b ^ 38 ≤ 1 / interpJap b ^ 24 :=
      one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hjb1 (by norm_num))
    have hrate : ∑ a, ((T ω).dat j).c a * ((T ω).dat j).varAt (testHat l nd q Q) a *
        ((T ω).dat j).varAt (testHat l nd q (interpShift nd q Q b)) a ≤
        Ksc * (1 / 4) ^ (q - ep J) / interpJap b ^ 24 / 2 := by
      refine hr.trans ?_
      have : 288 * 2 ^ 38 * (16 * 4 ^ 38 * Cd) ^ 2 * mhi * (1 / 4) ^ (q - ep J) /
          interpJap b ^ 38 = Ksc * (1 / 4) ^ (q - ep J) / 2 * (1 / interpJap b ^ 38) := by
        rw [hKsc, hH0]; ring
      rw [this]
      have : Ksc * (1 / 4) ^ (q - ep J) / interpJap b ^ 24 / 2 =
          Ksc * (1 / 4) ^ (q - ep J) / 2 * (1 / interpJap b ^ 24) := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_left h2438 (by positivity)
    calc _ ≤ v * (∑ a, ((T ω).dat j).c a * ((T ω).dat j).varAt (testHat l nd q Q) a *
          ((T ω).dat j).varAt (testHat l nd q (interpShift nd q Q b)) a) * (s (j + 1) - s j) := h4
      _ ≤ v * (Ksc * (1 / 4) ^ (q - ep J) / interpJap b ^ 24 / 2) * (s (j + 1) - s j) := by
          gcongr
      _ = _ := by ring
  have hjap1 : ∀ b : ℤ × ℤ, 1 ≤ interpJap b := fun b => by
    have := (testsDetSteps_jap_ge b).1; have := abs_nonneg (b.1 : ℝ); linarith
  have hve_br : ∀ ω ∈ A, ∀ J < Nmax, ∀ (Q : Site (2 ^ (nd - ep J))) b, b ∈ testOffs nd (ep J) →
      ∀ j, u J ≤ j → j < u (J + 1) → j < τ ω →
      g.stepVarN γ (k₀ + j) * ∑ y, ∑ c ∈ Finset.univ.filter
          (fun c => interpSq nd (ep J) (interpSite l nd c) = Q),
          (B j y ω *ᵥ testHat l nd (ep J) (interpShift nd (ep J) Q b)) c ^ 2 /
            ((T ω).dat (u J)).c c ≤
        Kve * v / interpJap b ^ 24 / 2 * (s (j + 1) - s j) := by
    intro ω hω J hJ Q b hb j hj1 hj2 hjτ
    obtain ⟨he3, he1, he2, hM, hℓ, hℓw, hMk, hdisp, hc2, hSB, hΔ⟩ :=
      hstepfacts ω hω J hJ j hj1 hj2 hjτ
    have hcJ : ∀ a, 0 < ((T ω).dat (u J)).c a := fun a =>
      ((hBH ω hω).1 (u J) (by omega)).1.1 a
    have h3 : ∀ (f : Site l → ℝ) a, g.stepVarN γ (k₀ + j) *
        ∑ y, ((B j y ω *ᵥ f) a / ((T ω).dat j).c a) ^ 2 ≤
        v * ((T ω).dat j).varAt f a * (s (j + 1) - s j) := fun f a => by
      have := hSB.2.2.1 f a; rwa [hsT, hsT] at this
    have hvb := stoppedSteps_vec_bracket ((T ω).dat j) hMk _ hcJ hc2 (B j · ω) hv0.le hΔ h3
      (Finset.univ.filter (fun c => interpSq nd (ep J) (interpSite l nd c) = Q))
      (testHat l nd (ep J) (interpShift nd (ep J) Q b))
    have hr := stoppedSteps_ve_rate l ((T ω).dat j) hMk nd (ep J) ((T ω).epoch j)
      (hpiece J hJ).2.1 he1 he2 he3 hM Q b hb hℓ hℓw hdisp
    have hjb := testsDetSteps_jap_pos b
    have h2438 : 1 / interpJap b ^ 38 ≤ 1 / interpJap b ^ 24 :=
      one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (hjap1 b) (by norm_num))
    refine hvb.trans ?_
    calc 2 * v * (s (j + 1) - s j) * ∑ a ∈ Finset.univ.filter
          (fun c => interpSq nd (ep J) (interpSite l nd c) = Q),
          ((T ω).dat j).c a * ((T ω).dat j).varAt
            (testHat l nd (ep J) (interpShift nd (ep J) Q b)) a
        ≤ 2 * v * (s (j + 1) - s j) * (16 * (16 * 4 ^ 38 * Cd) * mhi / interpJap b ^ 38) := by
          gcongr
      _ = Kve * v / 2 * (s (j + 1) - s j) * (1 / interpJap b ^ 38) := by
          rw [hKve, hH0]; ring
      _ ≤ Kve * v / 2 * (s (j + 1) - s j) * (1 / interpJap b ^ 24) := by gcongr
      _ = _ := by ring
  have hmat_br : ∀ ω ∈ A, ∀ J < Nmax, ∀ j, u J ≤ j → j < u (J + 1) → j < τ ω →
      ∀ w : Site l → ℝ, g.stepVarN γ (k₀ + j) * ∑ y, ∑ a,
        ((B j y ω *ᵥ fun b => w b / Real.sqrt (((T ω).dat (u J)).c b)) a /
          Real.sqrt (((T ω).dat (u J)).c a)) ^ 2 ≤ 16 * v * (s (j + 1) - s j) * ∑ a, w a ^ 2 := by
    intro ω hω J hJ j hj1 hj2 hjτ w
    obtain ⟨-, -, -, -, -, -, hMk, -, hc2, hSB, hΔ⟩ := hstepfacts ω hω J hJ j hj1 hj2 hjτ
    have hcJ : ∀ a, 0 < ((T ω).dat (u J)).c a := fun a =>
      ((hBH ω hω).1 (u J) (by omega)).1.1 a
    have h3 : ∀ (f : Site l → ℝ) a, g.stepVarN γ (k₀ + j) *
        ∑ y, ((B j y ω *ᵥ f) a / ((T ω).dat j).c a) ^ 2 ≤
        v * ((T ω).dat j).varAt f a * (s (j + 1) - s j) := fun f a => by
      have := hSB.2.2.1 f a; rwa [hsT, hsT] at this
    exact stoppedSteps_mat_bracket ((T ω).dat j) hMk _ hcJ hc2 (B j · ω) hv0.le hΔ h3 w
  have h2nd : (2 : ℝ) ^ nd ≤ l := by
    have h1 : 2 ≤ (l : ℝ) / 2 ^ nd := h2ℓ.trans hn1
    rw [le_div_iff₀ (by positivity)] at h1
    linarith [pow_pos (two_pos : (0 : ℝ) < 2) nd]
  have h4nd : (4 : ℝ) ^ nd ≤ V := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, mul_comm, pow_mul, hV]
    exact pow_le_pow_left₀ (by positivity) h2nd 2
  have hoffs : ∀ e, ((testOffs nd e).card : ℝ) ≤ 4 * V := fun e =>
    (stopped_offs_card nd e).trans (by linarith only [h4nd])
  have hcardS : (Fintype.card (Site l) : ℝ) = V := by
    simp [Site, ZMod.card, hV, sq]
  have hbdd : gridMeasure P (A ∩ Edd) ≤ ENNReal.ofReal (VD / 3) * gridMeasure P A := by
    have hW1 : ∀ pr a b, |Went pr a b| ≤ 1 := by
      intro pr a b; rw [hWent]; simp only [of_apply]; split_ifs <;> simp
    have hW2 : ∀ J c b a a', |Wvec J c b a a'| ≤ 1 := by
      intro J c b a a'; rw [hWvec]; simp only [of_apply]; split_ifs
      · unfold testHat
        rw [abs_of_nonneg (interp_hat_nonneg _ _ _ _)]; exact interp_hat_le_one _ _ _ _
      · simp
    rw [hEdd, hddS]
    exact stopped_ddEvent P k₀ τ hτm hτn dd hddm hddmean ddc hddc hNg1 (hN24 ▸ hddsum) A hA u ep
      nd Nmax Went hW1 Wvec hW2 ha6p hD hVN hNmaxN h4nd (hN1 Ng (le_trans (le_max_left _ _) hN0))
  have hbop : gridMeasure P (A ∩ Eop) ≤ ENNReal.ofReal (VD / 3) * gridMeasure P A := by
    rw [hEop, hXr, hMb, hdJ]
    refine stopped_opEvent P g hγ x k₀ A hA τ T B Bt hBtm hBt_sym
      (fun ω hω j y hj => by rw [hBt_on ω hω, if_pos hj])
      (fun ω j y h => by rw [hBt, hind]; simp only [if_neg h, zero_smul]) (fun k a => hdcm k a)
      u humJ hun Nmax s (fun j => by have := hs_mono (Nat.le_succ j); linarith) hlen2 hv0
      hmat_br hD
  have hbmom : gridMeasure P (A ∩ Emom) ≤ ENNReal.ofReal (VD / 3) * gridMeasure P A := by
    have hΔ0 : ∀ j, 0 ≤ s (j + 1) - s j := fun j => by
      have := hs_mono (Nat.le_succ j); linarith
    have hBt0 : ∀ ω j y, ¬ (ω ∈ A ∧ j < τ ω) → Bt j y ω = 0 := fun ω j y h => by
      rw [hBt, hind]; simp only [if_neg h, zero_smul]
    have hpiece_sum : ∀ J < Nmax, ∑ j ∈ Finset.Ico (u J) (u (J + 1)), (s (j + 1) - s j) / 2 ≤ 1 :=
      fun J hJ => by
        rw [← Finset.sum_div, hsumΔ _ _ (humJ J)]; linarith [hlen2 J hJ]
    have hBil_m : ∀ j y (f h : Site l → ℝ), Measurable[gridPast (k₀ + j)]
        fun ω => f ⬝ᵥ (Bt j y ω *ᵥ h) := by
      intro j y f h
      simp only [dotProduct, mulVec]
      exact Finset.measurable_sum _ fun a _ => measurable_const.mul
        (Finset.measurable_sum _ fun b _ => (hBtm j y a b).mul measurable_const)
    have hVec_m : ∀ j y (h : Site l → ℝ) c, Measurable[gridPast (k₀ + j)]
        fun ω => (Bt j y ω *ᵥ h) c := by
      intro j y h c
      simp only [mulVec, dotProduct]
      exact Finset.measurable_sum _ fun b _ => (hBtm j y c b).mul measurable_const
    -- the scalar brackets on a piece
    have hcap_sc : ∀ J < Nmax, ∀ q, ep J ≤ q → q < nd → ∀ (Q : Site (2 ^ (nd - q))) b,
        b ∈ testOffs nd q → ∀ ω, ∑ i ∈ Finset.Ico (k₀ + u J) (k₀ + u (J + 1)),
          g.stepVarN γ i * ∑ y, asc J q Q b i ω y ^ 2 ≤ 1 := by
      intro J hJ q hq1 hq2 Q b hb ω
      have hjb := testsDetSteps_jap_pos b
      have hσ2 : σsc J q b ^ 2 = Ksc * v * (1 / 4) ^ (q - ep J) / interpJap b ^ 24 := by
        rw [hσsc]; exact Real.sq_sqrt (by positivity)
      have hσ : 0 < σsc J q b ^ 2 := by rw [hσ2]; positivity
      rw [add_comm k₀ (u J), add_comm k₀ (u (J + 1)), ← Finset.sum_Ico_add']
      refine (Finset.sum_le_sum fun j hj => ?_).trans (hpiece_sum J hJ)
      rw [Finset.mem_Ico] at hj
      have hw : k₀ + u J ≤ j + k₀ ∧ j + k₀ < k₀ + u (J + 1) := by omega
      have hjk : j + k₀ - k₀ = j := by omega
      simp only [hasc, if_pos hw, hjk, div_pow, ← Finset.sum_div]
      rw [show j + k₀ = k₀ + j from add_comm _ _, mul_div_assoc', div_le_iff₀ hσ]
      by_cases hc : ω ∈ A ∧ j < τ ω
      · simp only [hBt_on ω hc.1, if_pos hc.2]
        refine (hsc_br ω hc.1 J hJ q hq1 hq2 Q b hb j hj.1 hj.2 hc.2).trans (le_of_eq ?_)
        rw [hσ2]; ring
      · simp only [hBt0 ω j _ hc, zero_mulVec, dotProduct_zero, ne_eq, OfNat.ofNat_ne_zero,
          not_false_eq_true, zero_pow, Finset.sum_const_zero, mul_zero]
        have := hΔ0 j
        positivity
    -- the vector brackets on a piece
    have hcap_ve : ∀ J < Nmax, ∀ (Q : Site (2 ^ (nd - ep J))) b, b ∈ testOffs nd (ep J) → ∀ ω,
        ∑ i ∈ Finset.range n, g.stepVarN γ i * ∑ y, ∑ c, bve J Q b i y ω c ^ 2 ≤ 1 := by
      intro J hJ Q b hb ω
      have hjb := testsDetSteps_jap_pos b
      have hσ2 : σve b ^ 2 = Kve * v / interpJap b ^ 24 := by
        rw [hσve]; exact Real.sq_sqrt (by positivity)
      have hσ : 0 < σve b ^ 2 := by rw [hσ2]; positivity
      have e : ∀ i, g.stepVarN γ i * ∑ y, ∑ c, bve J Q b i y ω c ^ 2 =
          if k₀ + u J ≤ i ∧ i < k₀ + u (J + 1) then g.stepVarN γ i * ∑ y, ∑ c,
            ((if interpSq nd (ep J) (interpSite l nd c) = Q then
              (Bt (i - k₀) y ω *ᵥ testHat l nd (ep J) (interpShift nd (ep J) Q b)) c /
                Real.sqrt (((T ω).dat (u J)).c c) else 0) / σve b) ^ 2 else 0 := by
        intro i
        by_cases hw : k₀ + u J ≤ i ∧ i < k₀ + u (J + 1)
        · simp only [hbve, if_pos hw]
        · simp only [hbve, if_neg hw]; simp
      simp only [e]
      rw [hwsplit J]
      refine (Finset.sum_le_sum fun j hj => ?_).trans (hpiece_sum J hJ)
      rw [Finset.mem_Ico] at hj
      rw [Nat.add_sub_cancel_left]
      by_cases hc : ω ∈ A ∧ j < τ ω
      · have hcJ : ∀ a, 0 < ((T ω).dat (u J)).c a := fun a =>
          ((hBH ω hc.1).1 (u J) (by omega)).1.1 a
        have hre : ∀ y, ∑ c, ((if interpSq nd (ep J) (interpSite l nd c) = Q then
            (Bt j y ω *ᵥ testHat l nd (ep J) (interpShift nd (ep J) Q b)) c /
              Real.sqrt (((T ω).dat (u J)).c c) else 0) / σve b) ^ 2 =
            (∑ c ∈ Finset.univ.filter (fun c => interpSq nd (ep J) (interpSite l nd c) = Q),
              (B j y ω *ᵥ testHat l nd (ep J) (interpShift nd (ep J) Q b)) c ^ 2 /
                ((T ω).dat (u J)).c c) / σve b ^ 2 := by
          intro y
          rw [Finset.sum_filter, Finset.sum_div]
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [hBt_on ω hc.1, if_pos hc.2]
          split_ifs
          · rw [div_pow, div_pow, Real.sq_sqrt (hcJ c).le]
          · simp
        simp only [hre, ← Finset.sum_div]
        rw [mul_div_assoc', div_le_iff₀ hσ]
        refine (hve_br ω hc.1 J hJ Q b hb j hj.1 hj.2 hc.2).trans (le_of_eq ?_)
        rw [hσ2]; ring
      · simp only [hBt0 ω j _ hc, zero_mulVec, Pi.zero_apply, zero_div, ite_self, ne_eq,
          OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero, mul_zero]
        have := hΔ0 j
        positivity
    -- measurability of the running maxima
    have hasc_m : ∀ J q Q b i y, Measurable[gridPast i] fun ω => asc J q Q b i ω y := by
      intro J q Q b i y
      rw [hasc]
      by_cases hw : k₀ + u J ≤ i ∧ i < k₀ + u (J + 1)
      · simp only [if_pos hw]
        have h := hBil_m (i - k₀) y (testHat l nd q Q) (testHat l nd q (interpShift nd q Q b))
        rw [show k₀ + (i - k₀) = i by omega] at h
        exact h.div_const _
      · simp only [if_neg hw]; exact measurable_const
    have hbve_m : ∀ J Q b i y c, Measurable[gridPast i] fun ω => bve J Q b i y ω c := by
      intro J Q b i y c
      rw [hbve]
      by_cases hw : k₀ + u J ≤ i ∧ i < k₀ + u (J + 1)
      · simp only [if_pos hw]
        split_ifs
        · have h := hVec_m (i - k₀) y (testHat l nd (ep J) (interpShift nd (ep J) Q b)) c
          rw [show k₀ + (i - k₀) = i by omega] at h
          exact (h.div (((hdcm (u J) c).sqrt).mono (gridPast_mono (by omega)) le_rfl)).div_const _
        · simp only [zero_div]; exact measurable_const
      · simp only [if_neg hw]; exact measurable_const
    have hZs_m : ∀ J q Q b, Measurable[gridPast (k₀ + u (J + 1))] (Zs J q Q b) := by
      intro J q Q b
      rw [hZs]
      have h : Measurable[gridPast (k₀ + u (J + 1))] ((Finset.Icc (k₀ + u J) (k₀ + u (J + 1))).sup'
          (hIcc J) fun k ω => |∑ i ∈ Finset.Ico (k₀ + u J) k, boxInd x (drawAt ω i) *
          Real.sqrt (g.stepVarN γ i) * ∑ y, asc J q Q b i ω y * drawAt ω i y|) :=
        Finset.sup'_induction (hIcc J) _
          (p := fun f => Measurable[gridPast (k₀ + u (J + 1))] f)
          (fun _f hf _g hg => Measurable.sup hf hg) (fun k hk => by
          rw [Finset.mem_Icc] at hk
          refine continuous_abs.measurable.comp (Finset.measurable_sum _ fun i hi => ?_)
          rw [Finset.mem_Ico] at hi
          have hd := stoppedSteps_draw_meas (ι := Site l) (Ωs := Ωs)
            (show i < k₀ + u (J + 1) by omega)
          refine (((stoppedSteps_box_meas x).comp hd).mul measurable_const).mul
            (Finset.measurable_sum _ fun y _ => ?_)
          exact ((hasc_m J q Q b i y).mono (gridPast_mono (by omega)) le_rfl).mul
            ((measurable_pi_apply y).comp hd))
      convert h using 1
      ext ω
      rw [Finset.sup'_apply]
    have hZv_m : ∀ J Q b, Measurable[gridPast (k₀ + u (J + 1))] (Zv J Q b) := by
      intro J Q b
      rw [hZv]
      have h : Measurable[gridPast (k₀ + u (J + 1))] ((Finset.Icc (k₀ + u J) (k₀ + u (J + 1))).sup'
          (hIcc J) fun k ω => Real.sqrt (∑ c, (∑ i ∈ Finset.range k, boxInd x (drawAt ω i) *
          Real.sqrt (g.stepVarN γ i) * ∑ y, drawAt ω i y * bve J Q b i y ω c) ^ 2)) :=
        Finset.sup'_induction (hIcc J) _
          (p := fun f => Measurable[gridPast (k₀ + u (J + 1))] f)
          (fun _f hf _g hg => Measurable.sup hf hg) (fun k hk => by
          rw [Finset.mem_Icc] at hk
          refine (Finset.measurable_sum _ fun c _ => ?_).sqrt
          refine (Finset.measurable_sum _ fun i hi => ?_).pow_const 2
          rw [Finset.mem_range] at hi
          have hd := stoppedSteps_draw_meas (ι := Site l) (Ωs := Ωs)
            (show i < k₀ + u (J + 1) by omega)
          refine (((stoppedSteps_box_meas x).comp hd).mul measurable_const).mul
            (Finset.measurable_sum _ fun y _ => ?_)
          exact ((measurable_pi_apply y).comp hd).mul
            ((hbve_m J Q b i y c).mono (gridPast_mono (by omega)) le_rfl))
      convert h using 1
      ext ω
      rw [Finset.sup'_apply]
    -- the moment bound
    have hmom := stoppedSteps_momentEvent P k₀ u humono Nmax (Finset.univ : Finset (Site (2 ^ nd)))
      (fun J x' => {x'} ×ˢ Sm J) (fun J p => wt J p.2)
      (fun J p => by
        rw [hwt]; have := testsDetSteps_jap_pos p.2.2; dsimp only; split_ifs <;> positivity)
      (fun J _ x' _ => by
        rw [Finset.sum_product, Finset.sum_singleton, hSm, hwt]; exact stopped_wt_sum nd (ep J))
      (fun J p ω => Zm J p.1 p.2 ω)
      (fun J p ω => by
        rw [hZm]; dsimp only
        split_ifs
        · rw [hZs]
          exact Finset.le_sup'_of_le _ (Finset.mem_Icc.2 ⟨le_rfl, Nat.add_le_add_left (humJ J) k₀⟩)
            (abs_nonneg _)
        · rw [hZv]
          exact Finset.le_sup'_of_le _ (Finset.mem_Icc.2 ⟨le_rfl, Nat.add_le_add_left (humJ J) k₀⟩)
            (Real.sqrt_nonneg _))
      (fun J p => by
        rw [hZm]; dsimp only
        split_ifs
        · exact hZs_m J _ _ _
        · exact hZv_m J _ _)
      (fun J hJ x' _ p hp B hB t ht => by
        obtain ⟨p1, q, b⟩ := p
        rw [Finset.mem_product, Finset.mem_singleton, hSm, Finset.mem_sigma, Finset.mem_Ico] at hp
        obtain ⟨rfl, ⟨hq1, hq2⟩, hb⟩ := hp
        rw [hZm]; dsimp only
        by_cases hq : q < nd
        · simp only [if_pos hq] at hb ⊢
          rw [hZs]
          exact stoppedSteps_unitTail P g hγ x (k₀ + u J) (k₀ + u (J + 1))
            (Nat.add_le_add_left (humJ J) k₀) (asc J q (interpSq nd q p1) b)
            (hasc_m J q _ b) (hcap_sc J hJ q hq1 hq _ b hb) B hB t ht
        · simp only [if_neg hq] at hb ⊢
          rw [hZv]
          exact stoppedSteps_vecTail P g hγ x (k₀ + u J) (k₀ + u (J + 1))
            (Nat.add_le_add_left (humJ J) k₀) (hun (J + 1)) (bve J (interpSq nd (ep J) p1) b)
            (hbve_m J _ b) (fun i hi y ω c => by
              rw [hbve]; dsimp only
              rw [if_neg (show ¬ (k₀ + u J ≤ i ∧ i < k₀ + u (J + 1)) by omega)])
            (hcap_ve J hJ _ b hb) B hB t ht)
      A (by rw [hu0, add_zero]; exact hA) lamM
    have hsub : A ∩ Emom ⊆ A ∩ {ω | ∃ x' ∈ (Finset.univ : Finset (Site (2 ^ nd))),
        lamM ≤ ∑ J ∈ Finset.range Nmax, ∑ p ∈ {x'} ×ˢ Sm J,
          wt J p.2 * (Zm J p.1 p.2 ω ^ 2 / 8)} := by
      rintro ω ⟨hωA, x', hx', h⟩
      refine ⟨hωA, x', hx', ?_⟩
      simp only [Finset.sum_product, Finset.sum_singleton]
      exact h
    refine (measure_mono hsub).trans (hmom.trans ?_)
    gcongr
    exact stopped_mom_num nd Nmax hV1 h4nd
  have hincl : A ∩ {ω | ∃ t, 0 < t ∧ t ≤ τ ω ∧ ∃ w z, (T ω).Admissible t w ∧
      (T ω).Admissible t z ∧
      C * Ctot * (Real.sqrt (v * (1 + Real.log ((l : ℝ) ^ 2))) +
          rrow * Real.sqrt (1 + Real.log ((l : ℝ) ^ 2)) +
          rsm * (1 + Real.log ((l : ℝ) ^ 2))) *
        Real.sqrt ((T ω).action t w * (T ω).action t z) < |(T ω).gridMart t w z|} ⊆
      (A ∩ Edd) ∪ (A ∩ Eop) ∪ (A ∩ Emom) := by
    rintro ω ⟨hω, t, ht0, htτ, w, z, hAw, hAz, hlt⟩
    by_contra hno
    have hnE : ω ∉ Edd := fun h => hno (Or.inl (Or.inl ⟨hω, h⟩))
    have hnO : ω ∉ Eop := fun h => hno (Or.inl (Or.inr ⟨hω, h⟩))
    have hnM : ω ∉ Emom := fun h => hno (Or.inr ⟨hω, h⟩)
    rw [hEdd, Set.mem_setOf_eq] at hnE
    rw [hEop, Set.mem_setOf_eq] at hnO
    rw [hEmom, Set.mem_setOf_eq] at hnM
    have hτtop : τ ω ≤ top := hmax ω hω
    obtain ⟨hNeN, hkuNe, huNe, hretNe⟩ := hNe (τ ω) hτtop
    obtain ⟨η, hη0, hηor, hmd⟩ := hMD ω hω
    have hηor' : η ≤ η₁ ∨ ((T ω).ret = ∅ ∧ η ≤ 1 / 4) :=
      hηor.imp_left fun h => h.trans (min_le_left _ _)
    have hJN : ∀ J < Ne (τ ω), J < Nmax := fun J hJ => lt_of_lt_of_le hJ hNeN
    have hcJ : ∀ J < Ne (τ ω), ∀ a, 1 / Ng ^ 8 ≤ ((T ω).dat (u J)).c a := fun J hJ a => by
      have := hlow ω hω (u J) (huNe J hJ) a; rwa [hN8] at this
    have hcardN : (Fintype.card (Site l) : ℝ) ≤ Ng := hcardS ▸ hVN
    have h4N : (4 : ℝ) ^ nd ≤ Ng := h4nd.trans hVN
    have hhat : ∀ q (Q : Site (2 ^ (nd - q))) a, |testHat l nd q Q a| ≤ 1 := fun q Q a => by
      unfold testHat
      rw [abs_of_nonneg (interp_hat_nonneg _ _ _ _)]; exact interp_hat_le_one _ _ _ _
    -- the effective increments
    obtain ⟨M, hM⟩ : ∃ M : ℕ → Matrix (Site l) (Site l) ℝ, M = fun j => if j < τ ω then
        (boxInd x (drawAt ω (k₀ + j)) * Real.sqrt (g.stepVarN γ (k₀ + j))) •
          (∑ y, drawAt ω (k₀ + j) y • B j y ω) + dd j ω else 0 := ⟨_, rfl⟩
    obtain ⟨Nn, hNn⟩ : ∃ Nn : ℕ → ℕ → Matrix (Site l) (Site l) ℝ, Nn = fun lo k =>
        ∑ j ∈ Finset.Ico lo k, (boxInd x (drawAt ω (k₀ + j)) *
          Real.sqrt (g.stepVarN γ (k₀ + j))) • ∑ y, drawAt ω (k₀ + j) y • Bt j y ω := ⟨_, rfl⟩
    obtain ⟨Ed, hEd⟩ : ∃ Ed : ℕ → ℕ → Matrix (Site l) (Site l) ℝ, Ed = fun lo k =>
        ∑ j ∈ Finset.Ico lo k, (if j < τ ω then dd j ω else 0) := ⟨_, rfl⟩
    have hprim : ∀ lo k, testPrim M lo k = Nn lo k + Ed lo k := by
      intro lo k
      unfold testPrim
      rw [hNn, hEd, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [hM, hBt_on ω hω]
      by_cases hj : j < τ ω
      · simp only [if_pos hj]
      · simp only [if_neg hj, smul_zero, Finset.sum_const_zero, add_zero]
    -- the second-chaos tests
    have hEnt : ∀ J < Ne (τ ω), ∀ k, u J ≤ k → k ≤ u (J + 1) → ∀ a b,
        |Ed (u J) k a b| ≤ 1 / (4096 * Ng ^ 11) := by
      intro J hJ k hk1 hk2 a b
      by_contra hc
      push_neg at hc
      refine hnE ⟨J, hJN J hJ, Or.inl ⟨(a, b), k, hk1, hk2, ?_⟩⟩
      have key : ddS (Went (a, b)) (u J) k ω = Ed (u J) k a b := by
        rw [hddS, hWent, hEd]
        dsimp only
        rw [Matrix.sum_apply]
        refine Finset.sum_congr rfl fun j _ => ?_
        split_ifs
        · exact stopped_ent_sum _ a b
        · rfl
      rw [key]; exact hc.le
    have hRow : ∀ J < Ne (τ ω), ∀ k, u J ≤ k → k ≤ u (J + 1) → ∀ b ∈ testOffs nd (ep J), ∀ c,
        |(Ed (u J) k *ᵥ testHat l nd (ep J)
          (interpShift nd (ep J) (interpSq nd (ep J) (interpSite l nd c)) b)) c| ≤
          1 / (4096 * Ng ^ 11) := by
      intro J hJ k hk1 hk2 b hb c
      by_contra hc
      push_neg at hc
      refine hnE ⟨J, hJN J hJ, Or.inr ⟨c, b, hb, k, hk1, hk2, ?_⟩⟩
      have key : ddS (Wvec J c b) (u J) k ω = (Ed (u J) k *ᵥ testHat l nd (ep J)
          (interpShift nd (ep J) (interpSq nd (ep J) (interpSite l nd c)) b)) c := by
        rw [hddS, hWvec, hEd]
        dsimp only
        rw [sum_mulVec, Finset.sum_apply]
        refine Finset.sum_congr rfl fun j _ => ?_
        split_ifs
        · exact stopped_row_sum _ _ c
        · simp
      rw [key]; exact hc.le
    -- the matrix tests
    have hXr_eq : ∀ J k, u J ≤ k → k ≤ u (J + 1) → Xr J (k₀ + k) ω =
        diagonal (fun a => 1 / Real.sqrt (((T ω).dat (u J)).c a)) * Nn (u J) k *
          diagonal (fun a => 1 / Real.sqrt (((T ω).dat (u J)).c a)) := by
      intro J k hk1 hk2
      rw [hNn, stopped_diag_sum, hXr, hMb, hdJ]
      dsimp only
      rw [Finset.range_eq_Ico]
      calc _ = ∑ i ∈ Finset.Ico 0 (k₀ + k), (if k₀ + u J ≤ i ∧ i < k₀ + u (J + 1) then
            (boxInd x (drawAt ω i) * Real.sqrt (g.stepVarN γ i)) • ∑ y, drawAt ω i y •
              (diagonal (fun a => 1 / Real.sqrt (((T ω).dat (u J)).c a)) * Bt (i - k₀) y ω *
                diagonal (fun a => 1 / Real.sqrt (((T ω).dat (u J)).c a))) else 0) :=
            Finset.sum_congr rfl fun i _ => by split_ifs <;> simp
        _ = _ := by
            rw [stoppedSteps_window_sum _ k₀ (u J) (u (J + 1)) k 0 (Nat.zero_le _) hk1 hk2]
            simp only [Nat.add_sub_cancel_left]
    have hTB1 : ∀ J < Ne (τ ω), ∀ k, u J ≤ k → k ≤ u (J + 1) → ∀ f h : Site l → ℝ,
        |∑ a, ∑ b, f a / Real.sqrt (((T ω).dat (u J)).c a) * testPrim M (u J) k a b *
            (h b / Real.sqrt (((T ω).dat (u J)).c b))| ≤
          (Zn + 1) * Real.sqrt v * Real.sqrt (∑ a, f a ^ 2) * Real.sqrt (∑ a, h a ^ 2) := by
      intro J hJ k hk1 hk2 f h
      rw [hprim]
      have hsym : (diagonal (fun a => 1 / Real.sqrt (((T ω).dat (u J)).c a)) * Nn (u J) k *
          diagonal (fun a => 1 / Real.sqrt (((T ω).dat (u J)).c a)))ᵀ =
          diagonal (fun a => 1 / Real.sqrt (((T ω).dat (u J)).c a)) * Nn (u J) k *
            diagonal (fun a => 1 / Real.sqrt (((T ω).dat (u J)).c a)) := by
        rw [transpose_mul, transpose_mul, diagonal_transpose, hNn,
          stopped_sym_sum _ _ _ _ (fun j y => hBt_sym j y ω), Matrix.mul_assoc]
      have hq : ∀ w' : Site l → ℝ, |w' ⬝ᵥ ((diagonal (fun a => 1 / Real.sqrt
          (((T ω).dat (u J)).c a)) * Nn (u J) k * diagonal (fun a => 1 / Real.sqrt
            (((T ω).dat (u J)).c a))) *ᵥ w')| ≤ Zn * Real.sqrt v * ∑ a, w' a ^ 2 := by
        intro w'
        rw [← hXr_eq J k hk1 hk2]
        by_contra hc
        push_neg at hc
        exact hnO ⟨J, hJN J hJ, k₀ + k, by omega, by omega, w', hc⟩
      exact stopped_tb_mat _ hNg1 (hcJ J hJ) hcardN hv (Real.sqrt_nonneg _) _ _ hsym hq
        (hEnt J hJ k hk1 hk2) f h
    -- the scalar tests
    have hTB2 : ∀ J < Ne (τ ω), ∀ j, ep J ≤ j → j < nd → ∀ (Q : Site (2 ^ (nd - j))),
        ∀ b ∈ testOffs nd j, ∀ k, u J ≤ k → k ≤ u (J + 1) →
        |∑ a, ∑ a', testHat l nd j Q a * testPrim M (u J) k a a' *
            testHat l nd j (interpShift nd j Q b) a'| ≤
          (Real.sqrt Ksc * Zs J j Q b ω + 1) *
            Real.sqrt (v * (1 / 4) ^ (j - ep J) / interpJap b ^ 24) := by
      intro J hJ q hq1 hq2 Q b hb k hk1 hk2
      rw [hprim]
      have hjb := testsDetSteps_jap_pos b
      have hR := (stopped_R_low nd (q - ep J) hNg1 hv (hjap1 b) (stopped_jap_le nd q b hb) h4N
        (by omega)).1
      refine stopped_tb_sc _ _ (hhat _ _) (hhat _ _) hNg1 hcardN hKsc0.le hR _ _ ?_
        (hEnt J hJ k hk1 hk2)
      have hσ : Real.sqrt (Ksc * (v * (1 / 4) ^ (q - ep J) / interpJap b ^ 24)) = σsc J q b := by
        rw [hσsc]; congr 1; ring
      have hσ0 : 0 ≤ σsc J q b := by rw [hσsc]; exact Real.sqrt_nonneg _
      have hσp : 0 < σsc J q b := by
        rw [hσsc]; exact Real.sqrt_pos.2 (by positivity)
      have hZ : |∑ i ∈ Finset.Ico (k₀ + u J) (k₀ + k), boxInd x (drawAt ω i) *
          Real.sqrt (g.stepVarN γ i) * ∑ y, asc J q Q b i ω y * drawAt ω i y| ≤ Zs J q Q b ω := by
        rw [hZs]
        exact Finset.le_sup' (fun k' => |∑ i ∈ Finset.Ico (k₀ + u J) k', boxInd x (drawAt ω i) *
          Real.sqrt (g.stepVarN γ i) * ∑ y, asc J q Q b i ω y * drawAt ω i y|)
          (Finset.mem_Icc.2 ⟨by omega, by omega⟩)
      have e : testHat l nd q Q ⬝ᵥ (Nn (u J) k *ᵥ testHat l nd q (interpShift nd q Q b)) =
          σsc J q b * ∑ i ∈ Finset.Ico (k₀ + u J) (k₀ + k), boxInd x (drawAt ω i) *
            Real.sqrt (g.stepVarN γ i) * ∑ y, asc J q Q b i ω y * drawAt ω i y := by
        rw [hNn, stopped_bil_sum, Finset.mul_sum, add_comm k₀ (u J), add_comm k₀ k,
          ← Finset.sum_Ico_add']
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [Finset.mem_Ico] at hj
        have hw : k₀ + u J ≤ k₀ + j ∧ k₀ + j < k₀ + u (J + 1) := by omega
        rw [hasc]
        dsimp only
        simp only [show j + k₀ = k₀ + j by omega]
        simp only [if_pos hw, Nat.add_sub_cancel_left, Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        field_simp
      rw [e, hσ, abs_mul, abs_of_nonneg hσ0]
      exact mul_le_mul_of_nonneg_left hZ hσ0
    -- the vector tests
    have hTB3 : ∀ J < Ne (τ ω), ∀ (Q : Site (2 ^ (nd - ep J))), ∀ b ∈ testOffs nd (ep J),
        ∀ k, u J ≤ k → k ≤ u (J + 1) →
        Real.sqrt (∑ a, if interpSq nd (ep J) (interpSite l nd a) = Q then
          (∑ a', testPrim M (u J) k a a' *
            testHat l nd (ep J) (interpShift nd (ep J) Q b) a') ^ 2 /
              ((T ω).dat (u J)).c a else 0) ≤
          (Real.sqrt Kve * Zv J Q b ω + 1) * Real.sqrt (v / interpJap b ^ 24) := by
      intro J hJ Q b hb k hk1 hk2
      rw [hprim]
      have hjb := testsDetSteps_jap_pos b
      have hR := (stopped_R_low nd 0 hNg1 hv (hjap1 b) (stopped_jap_le nd (ep J) b hb) h4N
        (Nat.zero_le _)).2
      refine stopped_tb_ve _ (fun a => interpSq nd (ep J) (interpSite l nd a) = Q) _ hNg1
        (hcJ J hJ) hcardN hKve0.le hR _ _ ?_ (fun a hP => by
          have := hRow J hJ k hk1 hk2 b hb a; rwa [hP] at this)
      have hσ : Real.sqrt (Kve * (v / interpJap b ^ 24)) = σve b := by
        rw [hσve]; congr 1; ring
      have hσ0 : 0 ≤ σve b := by rw [hσve]; exact Real.sqrt_nonneg _
      have hσp : 0 < σve b := by rw [hσve]; exact Real.sqrt_pos.2 (by positivity)
      have hZ : Real.sqrt (∑ c, (∑ i ∈ Finset.range (k₀ + k), boxInd x (drawAt ω i) *
          Real.sqrt (g.stepVarN γ i) * ∑ y, drawAt ω i y * bve J Q b i y ω c) ^ 2) ≤
          Zv J Q b ω := by
        rw [hZv]
        exact Finset.le_sup' (fun k' => Real.sqrt (∑ c, (∑ i ∈ Finset.range k',
          boxInd x (drawAt ω i) * Real.sqrt (g.stepVarN γ i) *
            ∑ y, drawAt ω i y * bve J Q b i y ω c) ^ 2))
          (Finset.mem_Icc.2 ⟨by omega, by omega⟩)
      have e : ∀ a, (if interpSq nd (ep J) (interpSite l nd a) = Q then
          (Nn (u J) k *ᵥ testHat l nd (ep J) (interpShift nd (ep J) Q b)) a /
            Real.sqrt (((T ω).dat (u J)).c a) else 0) =
          σve b * ∑ i ∈ Finset.range (k₀ + k), boxInd x (drawAt ω i) *
            Real.sqrt (g.stepVarN γ i) * ∑ y, drawAt ω i y * bve J Q b i y ω a := by
        intro a
        rw [Finset.range_eq_Ico]
        calc _ = σve b * ∑ j ∈ Finset.Ico (u J) k, boxInd x (drawAt ω (k₀ + j)) *
              Real.sqrt (g.stepVarN γ (k₀ + j)) * ∑ y, drawAt ω (k₀ + j) y *
                ((if interpSq nd (ep J) (interpSite l nd a) = Q then
                  (Bt j y ω *ᵥ testHat l nd (ep J) (interpShift nd (ep J) Q b)) a /
                    Real.sqrt (((T ω).dat (u J)).c a) else 0) / σve b) := by
              rw [hNn, stopped_vec_sum]
              split_ifs
              · simp only [Finset.mul_sum, Finset.sum_div]
                refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun y _ => ?_
                field_simp
              · simp
          _ = σve b * ∑ i ∈ Finset.Ico 0 (k₀ + k), (if k₀ + u J ≤ i ∧ i < k₀ + u (J + 1) then
              boxInd x (drawAt ω i) * Real.sqrt (g.stepVarN γ i) * ∑ y, drawAt ω i y *
                ((if interpSq nd (ep J) (interpSite l nd a) = Q then
                  (Bt (i - k₀) y ω *ᵥ testHat l nd (ep J) (interpShift nd (ep J) Q b)) a /
                    Real.sqrt (((T ω).dat (u J)).c a) else 0) / σve b) else 0) := by
              rw [stoppedSteps_window_sum _ k₀ (u J) (u (J + 1)) k 0 (Nat.zero_le _) hk1 hk2]
              simp only [Nat.add_sub_cancel_left]
          _ = _ := by
              congr 1
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [hbve]
              dsimp only
              split_ifs <;> simp
      simp only [e, mul_pow]
      rw [← Finset.mul_sum, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hσ0, hσ]
      exact mul_le_mul_of_nonneg_left hZ hσ0
    -- the moment bound at `ω`
    have hmomω : ∀ x' : Site (2 ^ nd), ∑ J ∈ Finset.range Nmax,
        ∑ i ∈ (Finset.Ico (ep J) (nd + 1)).sigma
          (fun q => testOffs nd (if q < nd then q else ep J)),
          (if i.1 < nd then (1 / 2 : ℝ) ^ (i.1 - ep J) / interpJap i.2 ^ 9 / 27
            else 1 / interpJap i.2 ^ 9 / 27) *
          ((if i.1 < nd then Zs J i.1 (interpSq nd i.1 x') i.2 ω
            else Zv J (interpSq nd (ep J) x') i.2 ω) ^ 2 / 8) ≤ lamM := by
      intro x'
      by_contra hc
      push_neg at hc
      refine hnM ⟨x', Finset.mem_univ _, ?_⟩
      rw [hSm, hwt, hZm]
      dsimp only
      refine hc.le.trans_eq (Finset.sum_congr rfl fun J _ => Finset.sum_congr rfl fun i _ => ?_)
      split_ifs <;> rfl
    have hTK := stopped_testK nd ep (Ne (τ ω)) Nmax hNeN (fun J hJ => (hpiece J hJ).2.1)
      (fun J q Q b => Zs J q Q b ω) (fun J Q b => Zv J Q b ω) hKsc0.le hKve0.le
      (le_max_left _ _) (le_max_right _ _) hmomω
    -- the deterministic comparison
    have hdrift : ∀ j < τ ω, DriftBounds (T ω) m κm κp rrow rsm Cd (Rm j ω) j := fun j hj => by
      obtain ⟨h1, h2, h3, h4, h5⟩ := (hStep ω hω j hj).2.1
      exact ⟨h1, h2, h3, h4, fun a => (h5 a).trans (le_max_left _ _)⟩
    have hMsym : ∀ j < τ ω, (M j)ᵀ = M j ∧ ∀ a, ∑ b, M j a b = 0 := fun j hj => by
      have hB := (hStep ω hω j hj).2.2.1
      rw [hM]
      dsimp only
      rw [if_pos hj]
      refine ⟨?_, fun a => ?_⟩
      · rw [transpose_add, transpose_smul, transpose_sum, (hdds j ω).1]
        simp only [transpose_smul, (hB _).1]
      · have h0 : ∀ y, ∑ b, drawAt ω (k₀ + j) y * B j y ω a b = 0 := fun y => by
          rw [← Finset.mul_sum, (hB y).2 a, mul_zero]
        simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
        rw [Finset.sum_add_distrib, (hdds j ω).2 a, add_zero, ← Finset.mul_sum, Finset.sum_comm]
        simp [h0]
    have hdec : ∀ j < τ ω, ((T ω).pre (j + 1)).Lap - ((T ω).dat j).Lap +
        ((T ω).s (j + 1) - (T ω).s j) • (((T ω).dat j).Lap * ((T ω).dat j).Ginv *
          ((T ω).dat j).Lap) = ((T ω).s (j + 1) - (T ω).s j) • Rm j ω + M j + ee j ω := by
      intro j hj
      have h := (hStep ω hω j hj).1
      unfold StepDecomp at h
      rw [h, hM]
      dsimp only
      rw [if_pos hj]
      abel
    have hPS : PieceSched (T ω) m nd u ep (Ne (τ ω)) (τ ω) := by
      refine ⟨by exact_mod_cast h2nd, hu0, humono, hkuNe, fun J hJ => ?_, fun J hJ => ?_,
        fun j hj hjk => ?_⟩
      · rw [hsT, hsT]; exact (hpiece J (hJN J hJ)).2.2.1
      · obtain ⟨-, hep, -, -, hwin⟩ := hpiece J (hJN J hJ)
        exact ⟨hep, fun j hj1 hj2 => by rw [hsT]; exact hwin j hj1 hj2⟩
      · rw [hret ω ωs] at hj; exact hretNe j hj hjk
    have hcnt : ∀ e : ℕ, ((Finset.range (Ne (τ ω))).filter (fun J => ep J = e)).card ≤ Nmul :=
      fun e => (Finset.card_le_card (Finset.filter_subset_filter _
        (Finset.range_subset_range.2 hNeN))).trans (hcount e)
    have hlog4 : 0 ≤ Real.log (1 + 4 * Real.exp 2) :=
      Real.log_nonneg (by have := Real.exp_pos 2; linarith)
    have hlam0 : 0 ≤ lamM := by
      have : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
      have : 0 ≤ (D + 1) * Real.log V := mul_nonneg (by linarith) hlogV
      positivity
    have hK0 : 0 ≤ 432 * KM * lamM + 54 * Nmax := by positivity
    have hmain := hTDC l (T ω) m η Λ v rrow rsm (1 / Ng ^ 36) Ng (Zn + 1)
      (432 * KM * lamM + 54 * Nmax) (fun j => lam j ω) (τ ω) nd (Ne (τ ω)) u ep
      (fun j => Rm j ω) M (fun j => ee j ω) (fun J j Q b => Real.sqrt Ksc * Zs J j Q b ω + 1)
      (fun J Q b => Real.sqrt Kve * Zv J Q b ω + 1) (hcons ω) (by omega)
      (fun j hj => by rw [hsT, hsT]; exact hs_lt j (by have := hτn ω; omega))
      (hBH ω hω) hη0 hηor' hmd hΛ0 hΛ (hRet ω hω) hv0.le hrr hrs
      (by have := Real.sqrt_nonneg (64 * (Real.log (6 * (Nmax + 1) * V) + D * Real.log V))
          positivity) hK0 hlN
      (fun j hj => by rw [hsT, hsT]; exact hs_step j (by have := hτn ω; omega))
      (fun j hj a => hlow ω hω j hj a)
      (fun j hj => by
        rw [hsT, hsT]
        exact (hs_step j (by have := hτn ω; omega)).trans (hNg36.trans (by norm_num)))
      hdec hdrift hMsym hPS (by rw [hsT]; exact hn1) (by rw [hsT]; exact hn2) hcnt
      ⟨hTB1, hTB2, hTB3⟩ hTK t ht0 htτ w z hAw hAz
    -- the constants
    have hZn0 : 0 ≤ Zn := Real.sqrt_nonneg _
    have hZn2 : Zn ^ 2 ≤ Kop * p := by
      rw [Real.sq_sqrt (by
        have : 0 ≤ Real.log (6 * (Nmax + 1) * V) :=
          Real.log_nonneg (by have : (0 : ℝ) ≤ Nmax := Nat.cast_nonneg _; nlinarith)
        positivity)]
      exact stopped_Zn_num (Nat.cast_nonneg _) hV1 hD hNmax
    have hKle : 432 * KM * lamM + 54 * Nmax ≤ KK * p :=
      stopped_K_num (Nat.cast_nonneg _) hV1 hD hKM0.le hNmax
    have hNe' : (Ne (τ ω) : ℝ) ≤ a6 * p :=
      le_trans (by exact_mod_cast hNeN) hNmax
    have hst0 : 0 ≤ (T ω).s t - (T ω).s 0 := by
      rw [hsT, hsT]; have := hs_mono (Nat.zero_le t); simp only [hs] at this; linarith
    have hst : (T ω).s t - (T ω).s 0 ≤ p := by
      rw [hsT, hsT]
      have h1 := hs_mono (show t ≤ top by omega)
      simp only [hs] at h1 hptop
      linarith
    have hE : ∑ j ∈ Finset.range t, ∑ a, ∑ b, |ee j ω a b| ≤ 1 / Ng ^ 14 := by
      rw [← hN14]
      refine le_trans ?_ (hee ω hω)
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 htτ)
        fun j _ _ => Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => abs_nonneg _
    have hfin := stopped_final_num hp1 hrr hrs hNg1 hv hZn0 hZn2 hK0 hKle hNe'
      ha6p hst0 hst hpN hE
    have hA0 := Real.sqrt_nonneg ((T ω).action t w * (T ω).action t z)
    have hcmp : C * (Real.sqrt v * (Zn + 1 + Real.sqrt (432 * KM * lamM + 54 * Nmax)) +
        rrow * Real.sqrt (Ne (τ ω)) + rsm * (Ne (τ ω)) +
        Real.sqrt (1 / Ng ^ 36) * ((T ω).s t - (T ω).s 0) +
        Ng ^ 8 * ∑ j ∈ Finset.range t, ∑ a, ∑ b, |ee j ω a b|) *
        Real.sqrt ((T ω).action t w * (T ω).action t z) ≤
        C * Ctot * (Real.sqrt (v * p) + rrow * Real.sqrt p + rsm * p) *
          Real.sqrt ((T ω).action t w * (T ω).action t z) := by
      rw [mul_assoc C Ctot]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfin hC.le) hA0
    exact absurd (lt_of_lt_of_le hlt (hmain.trans hcmp)) (lt_irrefl _)
  refine (measure_mono hincl).trans ?_
  refine (measure_union_le (μ := gridMeasure (ι := Site l) P) _ _).trans ?_
  refine (add_le_add (measure_union_le (μ := gridMeasure (ι := Site l) P) _ _) le_rfl).trans ?_
  refine (add_le_add (add_le_add hbdd hbop) hbmom).trans_eq ?_
  rw [← add_mul, ← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 2
  rw [hVD]; ring
/-- (6.3) on the node grid: for a track adapted to the grid past, with the step
decomposition and bounds at every step before the stopping index `τ`, and an entrance event `A`
of the past at `k₀`: outside conditional probability `V^{−D}`, simultaneously at every node
`0 < t ≤ τ` and for all admissible paths, `|𝔐_t(w, z)| ≤ ε√(A_t(w)A_t(z))` with
`ε = C_{*,D}(√(vp) + r_row√p + r_sm p)`, `p = 1 + log V`, `V = L²`. -/
theorem spatial_stoppedCompare (κm κp mlo mhi bin Bin J0 J60 d₀ : ℝ)
    (hκ : 0 < κm ∧ κm ≤ 1 / 4 ∧ 4 ≤ κp) (hm : 0 < mlo ∧ mlo ≤ mhi) (hb : 0 < bin ∧ bin ≤ Bin)
    (hd₀ : 0 < d₀) :
    ∃ η₀ Λ₀ : ℝ, 0 < η₀ ∧ 0 < Λ₀ ∧ ∀ Cdisp D : ℝ, 0 < D →
    ∃ CD N0 : ℝ, 0 < CD ∧ ∀ (l : ℕ) [NeZero l] (n : ℕ)
      (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)] (P : ∀ k, Measure (Ωs k))
      [∀ k, IsProbabilityMeasure (P k)] (g : GridNodes n) (γ m x Ng v rrow rsm Λ : ℝ) (k₀ : ℕ)
      (T : GridSpace (Site l) n Ωs → Track l) (τ : GridSpace (Site l) n Ωs → ℕ)
      (lam : ℕ → GridSpace (Site l) n Ωs → ℝ)
      (Rm dd ee : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ)
      (B : ℕ → Site l → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (ddc : ℕ → ℝ)
      (A : Set (GridSpace (Site l) n Ωs)),
      0 < γ → γ ≤ 1 → m = 1 / γ → N0 ≤ Ng → (l : ℝ) ^ 2 ≤ Ng → g.MeshCond Ng 36 → 1 ≤ x →
      Ng⁻¹ ≤ v →
      0 ≤ rrow → 0 ≤ rsm → 0 ≤ Λ → Λ ≤ Λ₀ →
      gridTime g n - gridTime g k₀ ≤ 1 + Real.log ((l : ℝ) ^ 2) →
      (∀ ω j, (T ω).s j = gridTime g (k₀ + j)) → (∀ ω ω', (T ω).ret = (T ω').ret) →
      (∀ ω, (T ω).Consistent) →
      (∀ j a, Measurable[gridPast (k₀ + j)] fun ω => ((T ω).dat j).c a) →
      (∀ j a b, Measurable[gridPast (k₀ + j)] fun ω => ((T ω).dat j).D a b) →
      (∀ j a, Measurable[gridPast (k₀ + j)] fun ω => ((T ω).pre j).c a) →
      (∀ j a b, Measurable[gridPast (k₀ + j)] fun ω => ((T ω).pre j).D a b) →
      (∀ j a b, Measurable[gridPast (k₀ + j)] fun ω => Rm j ω a b) →
      (∀ j y a b, Measurable[gridPast (k₀ + j)] fun ω => B j y ω a b) →
      (∀ j, Measurable[gridPast (k₀ + j)] (lam j)) →
      (∀ j, MeasurableSet[gridPast (k₀ + j)] {ω | τ ω ≤ j}) → (∀ ω, k₀ + τ ω ≤ n) →
      MeasurableSet[gridPast k₀] A →
      (∀ ω ∈ A, (T ω).BasicHyp m κm κp mlo mhi bin Bin J0 J60 (τ ω)) →
      (∀ ω ∈ A, ∃ η, 0 ≤ η ∧ (η ≤ η₀ ∨ ((T ω).ret = ∅ ∧ η ≤ 1 / 4)) ∧
        (T ω).MassDrift η (τ ω)) →
      (∀ ω ∈ A, (T ω).Returns m κm κp d₀ Λ (fun j => lam j ω) (τ ω)) →
      (∀ ω ∈ A, ∀ j < τ ω,
        StepDecomp g γ x k₀ (T ω) (Rm j ω) (fun y => B j y ω) (dd j ω) (ee j ω) ω j ∧
          StepBounds g γ k₀ (T ω) m κm κp v rrow rsm Cdisp (Rm j ω) (fun y => B j y ω) j) →
      (∀ j ω, (dd j ω)ᵀ = dd j ω ∧ ∀ a, ∑ b, dd j ω a b = 0) →
      (∀ j a b, Measurable[gridPast (k₀ + j + 1)] fun ω => dd j ω a b) →
      (∀ j a b, (gridMeasure P)[fun ω => dd j ω a b | gridPast (k₀ + j)]
        =ᵐ[gridMeasure P] 0) →
      (∀ j ω, ∑ a, ∑ b, |dd j ω a b| ≤ ddc j) →
      ∑ j ∈ Finset.range n, ddc j ^ 2 ≤ Ng ^ (-24 : ℝ) →
      (∀ ω ∈ A, ∑ j ∈ Finset.range (τ ω), ∑ a, ∑ b, |ee j ω a b| ≤ Ng ^ (-14 : ℝ)) →
      (∀ ω ∈ A, ∀ j < τ ω, ∀ a, Ng ^ (-8 : ℝ) ≤ ((T ω).dat j).c a) →
      CondFail l (gridMeasure P) A {ω | ∃ t, 0 < t ∧ t ≤ τ ω ∧ ∃ w z, (T ω).Admissible t w ∧
        (T ω).Admissible t z ∧
        CD * (Real.sqrt (v * (1 + Real.log ((l : ℝ) ^ 2))) +
            rrow * Real.sqrt (1 + Real.log ((l : ℝ) ^ 2)) +
            rsm * (1 + Real.log ((l : ℝ) ^ 2))) *
          Real.sqrt ((T ω).action t w * (T ω).action t z) < |(T ω).gridMart t w z|} D :=
 stopped_main κm κp mlo mhi bin Bin J0 J60 d₀ hκ hm hb hd₀

end Anderson2D.Spatial
