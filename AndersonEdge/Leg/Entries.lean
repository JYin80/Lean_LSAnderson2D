module

public import AndersonEdge.Leg.Record
public import AndersonEdge.Leg.LogY
public import AndersonEdge.Leg.Rates
public import AndersonEdge.Leg.PrefixMax
public import AndersonEdge.Leg.Labels

/-!
# The entries

(15.3) [eq:F36]: the entries at pairs of labels under the envelope of `y`, the bound of all entries
and of `1/y`, and the improvement of the caps `e^p`.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Probe Anderson2D.Warm

noncomputable section

namespace AndersonEdge

/-! ### One entry at one state -/

section State

variable {l : ℕ} [NeZero l]

/-- The diagonal entry of the resolvent at a state of the root domain is the root field. -/
private theorem ent_diag {H0 : Matrix (Site l) (Site l) ℂ} (hH : RealSym H0) {E γ : ℝ}
    (hγ : 0 < γ) {p : (Site l → ℝ) × ℝ} (hp : p ∈ rootDomain' H0 E γ) (a : Site l) :
    stateG' H0 E γ p a a = rootField' H0 E γ p a := by
  obtain ⟨ν, q, hν⟩ := hp
  obtain ⟨-, hrf⟩ := rootField_eq' hH hν hγ
  unfold stateG'
  rw [hrf]
  exact (hν.1.2.1 a).symm

/-- `G_ab(Z, s)` is measurable in measurable data `(H₀, Z)`. -/
private theorem ent_G_meas {Ω : Type*} [MeasurableSpace Ω] {E γ : ℝ} (hγ : 0 < γ) (s : ℝ)
    (a b : Site l) {H : Ω → {H : Matrix (Site l) (Site l) ℂ // RealSym H}} (hH : Measurable H)
    {Z : Ω → Site l → ℝ} (hZ : Measurable Z) :
    Measurable fun ω => stateG' (H ω).val E γ (Z ω, s) a b := by
  obtain ⟨-, -, hG⟩ := rootField_smooth' (l := l) E γ hγ
  have h := hG.comp (hH.prodMk (hZ.prodMk (measurable_const (a := s))))
  exact Measurable.eval_matrix h

/-- `y_a(Z, s)` is measurable in measurable data `(H₀, Z)`. -/
private theorem ent_y_meas {Ω : Type*} [MeasurableSpace Ω] {E γ : ℝ} (hγ : 0 < γ) (s : ℝ)
    (a : Site l) {H : Ω → {H : Matrix (Site l) (Site l) ℂ // RealSym H}} (hH : Measurable H)
    {Z : Ω → Site l → ℝ} (hZ : Measurable Z) :
    Measurable fun ω => (rootField' (H ω).val E γ (Z ω, s) a).im := by
  obtain ⟨-, hν, -⟩ := rootField_smooth' (l := l) E γ hγ
  have h := hν.comp (hH.prodMk (hZ.prodMk (measurable_const (a := s))))
  exact Complex.measurable_im.comp h.eval

/-- `φ(G'_ab) = γ⁻¹φ(G_ab)` for a real linear functional `φ`. -/
private theorem ent_gPr (H0 : Matrix (Site l) (Site l) ℂ) (E γ : ℝ) (p : (Site l → ℝ) × ℝ)
    (φ : ℂ →L[ℝ] ℝ) (a b : Site l) :
    φ (gPr (stateData' H0 E γ p) a b) = γ⁻¹ * φ (stateG' H0 E γ p a b) := by
  have h : gPr (stateData' H0 E γ p) a b = γ⁻¹ • stateG' H0 E γ p a b := by
    simp [gPr, stateData', Complex.real_smul]
  rw [h, map_smul, smul_eq_mul]

/-- The laplacian of a multiple of a `C²` function. -/
private theorem ent_lap_mul {f : (Site l → ℝ) → ℝ} {Z : Site l → ℝ} (hf : ContDiffAt ℝ 2 f Z)
    (c : ℝ) : laplacianAt (fun Z' => c * f Z') Z = c * laplacianAt f Z := by
  unfold laplacianAt
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  have e : (fun Z' => c * f Z') = c • f := rfl
  rw [e, iteratedFDeriv_const_smul_apply hf, _root_.smul_apply, smul_eq_mul]

end State

/-- §15.3 [sub:continuation-3]: the function `φ(G_ab)/c`, `c = √(Y_aY_b)`, has bracket at most
`Cγ/β` and generator at most `C√γ` at a state of the guard with `y_a ≤ Y_a` and `y_b ≤ Y_b`. -/
private theorem ent_rates (q J A KV KI : ℝ) (hq : 0 ≤ q ∧ q < 1) (hJ : 1 ≤ J) (hA : 1 ≤ A) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (l : ℕ) [NeZero l] (H0 : Matrix (Site l) (Site l) ℂ) (E γ s : ℝ)
      (Z : Site l → ℝ) (a b : Site l) (φ : ℂ →L[ℝ] ℝ) (Ya Yb : ℝ), RealSym H0 → 0 < γ → γ ≤ 1 →
      (Z, s) ∈ rootDomain' H0 E γ → RespGuard (stateData' H0 E γ (Z, s)) q J A KV KI 40 →
      ‖φ‖ ≤ 1 → 0 < Ya → 0 < Yb → (stateData' H0 E γ (Z, s)).y a ≤ Ya →
      (stateData' H0 E γ (Z, s)).y b ≤ Yb →
      ∑ y, (fderiv ℝ (fun Z' => φ (stateG' H0 E γ (Z', s) a b) / Real.sqrt (Ya * Yb)) Z
          (Pi.single y 1)) ^ 2 ≤ C * γ / remVar γ s ∧
        |deriv (fun s' => φ (stateG' H0 E γ (Z, s') a b) / Real.sqrt (Ya * Yb)) s +
          remVar γ s / 2 * laplacianAt
            (fun Z' => φ (stateG' H0 E γ (Z', s) a b) / Real.sqrt (Ya * Yb)) Z| ≤
          C * Real.sqrt γ := by
  obtain ⟨C, hC, h⟩ := rates_entry q J A KV KI hq hJ hA
  refine ⟨max C 1, le_max_right _ _, fun l _ H0 E γ s Z a b φ Ya Yb hH hγ _ hp hg hφ hYa hYb
    hya hyb => ?_⟩
  obtain ⟨h1, h2⟩ := h l H0 E γ (Z, s) hH hγ ‹γ ≤ 1› hp hg a b
  have hβ : 0 < remVar γ s := mul_pos hγ (Real.exp_pos _)
  have hf := Anderson2D.Spatial.stoppedRunSteps_G_smooth hH hγ hp a b
  have hgZ : ContDiffAt ℝ 2 (fun Z' => stateG' H0 E γ (Z', s) a b) Z :=
    hf.comp Z (contDiff_id.prodMk contDiff_const).contDiffAt
  have hgs : DifferentiableAt ℝ (fun s' => stateG' H0 E γ (Z, s') a b) s :=
    (hf.differentiableAt (by norm_num)).comp s
      ((differentiable_const _).prodMk differentiable_id).differentiableAt
  have hy0 := i9_y_pos hH hγ hp
  obtain ⟨c, hc⟩ : ∃ c, c = Real.sqrt (Ya * Yb) := ⟨_, rfl⟩
  have hc0 : 0 < c := hc ▸ Real.sqrt_pos.2 (mul_pos hYa hYb)
  rw [← hc]
  obtain ⟨ψ, hψ⟩ : ∃ ψ : ℂ →L[ℝ] ℝ, ψ = c⁻¹ • φ := ⟨_, rfl⟩
  have hψv : ∀ v, ψ v = φ v / c := fun v => by
    rw [hψ, _root_.smul_apply, smul_eq_mul, inv_mul_eq_div]
  have hψn : ∀ v, |ψ v| ≤ ‖v‖ / c := fun v => by
    rw [hψv, abs_div, abs_of_pos hc0]
    refine div_le_div_of_nonneg_right ?_ hc0.le
    rw [← Real.norm_eq_abs]
    exact (φ.le_opNorm v).trans (mul_le_of_le_one_left (norm_nonneg _) hφ)
  have hF : (fun Z' => φ (stateG' H0 E γ (Z', s) a b) / c) =
      ψ ∘ fun Z' => stateG' H0 E γ (Z', s) a b := funext fun Z' => (hψv _).symm
  have hFs : (fun s' => φ (stateG' H0 E γ (Z, s') a b) / c) =
      ψ ∘ fun s' => stateG' H0 E γ (Z, s') a b := funext fun s' => (hψv _).symm
  rw [hF, hFs]
  have hd : fderiv ℝ (ψ ∘ fun Z' => stateG' H0 E γ (Z', s) a b) Z =
      ψ.comp (fderiv ℝ (fun Z' => stateG' H0 E γ (Z', s) a b) Z) :=
    (ψ.hasFDerivAt.comp Z (hgZ.differentiableAt (by norm_num)).hasFDerivAt).fderiv
  have hn : ∑ y, ‖noiseCoef γ (fun p' => stateG' H0 E γ p' a b) (Z, s) y‖ ^ 2 =
      remVar γ s * ∑ y, ‖fderiv ℝ (fun Z' => stateG' H0 E γ (Z', s) a b) Z
        (Pi.single y 1)‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    unfold noiseCoef
    dsimp only
    rw [norm_mul, Complex.norm_real, mul_pow, Real.norm_eq_abs, sq_abs, Real.sq_sqrt hβ.le]
  have hc2 : c ^ 2 = Ya * Yb := by rw [hc]; exact Real.sq_sqrt (mul_pos hYa hYb).le
  have hyy : (stateData' H0 E γ (Z, s)).y a * (stateData' H0 E γ (Z, s)).y b ≤ c ^ 2 := by
    rw [hc2]
    exact mul_le_mul hya hyb (hy0 b).le hYa.le
  constructor
  · rw [hd, le_div_iff₀ hβ]
    calc (∑ y, (ψ.comp (fderiv ℝ (fun Z' => stateG' H0 E γ (Z', s) a b) Z)
              (Pi.single y 1)) ^ 2) * remVar γ s
        ≤ (∑ y, (‖fderiv ℝ (fun Z' => stateG' H0 E γ (Z', s) a b) Z (Pi.single y 1)‖ / c) ^ 2) *
            remVar γ s := by
          refine mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun y _ => ?_) hβ.le
          rw [← sq_abs, ContinuousLinearMap.comp_apply]
          exact pow_le_pow_left₀ (abs_nonneg _) (hψn _) 2
      _ = (∑ y, ‖noiseCoef γ (fun p' => stateG' H0 E γ p' a b) (Z, s) y‖ ^ 2) / c ^ 2 := by
          rw [hn]
          simp only [div_pow, ← Finset.sum_div]
          ring
      _ ≤ (C * γ * ((stateData' H0 E γ (Z, s)).y a * (stateData' H0 E γ (Z, s)).y b)) / c ^ 2 :=
          div_le_div_of_nonneg_right h1 (sq_nonneg _)
      _ ≤ max C 1 * γ := by
          rw [div_le_iff₀ (pow_pos hc0 2)]
          exact mul_le_mul (mul_le_mul_of_nonneg_right (le_max_left _ _) hγ.le) hyy
            (mul_nonneg (hy0 a).le (hy0 b).le) (by positivity)
  · have e1 : deriv (ψ ∘ fun s' => stateG' H0 E γ (Z, s') a b) s =
        ψ (deriv (fun s' => stateG' H0 E γ (Z, s') a b) s) :=
      (ψ.hasFDerivAt.comp_hasDerivAt s hgs.hasDerivAt).deriv
    have e2 : laplacianAt (ψ ∘ fun Z' => stateG' H0 E γ (Z', s) a b) Z =
        ψ (∑ y, iteratedFDeriv ℝ 2 (fun Z' => stateG' H0 E γ (Z', s) a b) Z
          fun _ => Pi.single y 1) := by
      rw [map_sum]
      unfold laplacianAt
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [ψ.iteratedFDeriv_comp_left hgZ (i := 2) le_rfl,
        ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply]
      convert rfl
    have e3 : deriv (ψ ∘ fun s' => stateG' H0 E γ (Z, s') a b) s + remVar γ s / 2 *
        laplacianAt (ψ ∘ fun Z' => stateG' H0 E γ (Z', s) a b) Z =
        ψ (gen γ (fun p' => stateG' H0 E γ p' a b) (Z, s)) := by
      rw [e1, e2]
      unfold gen
      dsimp only
      rw [map_add, ← Complex.real_smul, map_smul, smul_eq_mul]
    rw [e3]
    refine (hψn _).trans ?_
    rw [div_le_iff₀ hc0]
    refine h2.trans ?_
    have h3 : Real.sqrt (γ * ((stateData' H0 E γ (Z, s)).y a *
        (stateData' H0 E γ (Z, s)).y b)) ≤ Real.sqrt γ * c := by
      rw [Real.sqrt_mul hγ.le]
      refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
      exact (Real.sqrt_le_sqrt hyy).trans_eq (Real.sqrt_sq hc0.le)
    calc C * Real.sqrt (γ * ((stateData' H0 E γ (Z, s)).y a * (stateData' H0 E γ (Z, s)).y b))
        ≤ max C 1 * (Real.sqrt γ * c) :=
          mul_le_mul (le_max_left _ _) h3 (Real.sqrt_nonneg _) (by positivity)
      _ = max C 1 * Real.sqrt γ * c := by ring

/-! ### The frozen run -/

section Run

variable {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- A run alive at `j` is alive at every earlier node. -/
private theorem ent_alive (r : Run l n Ωs) (ω : GridSpace (Site l) n Ωs) {i j : ℕ} (hij : i ≤ j)
    (h : (r.st ω j).1 = true) : (r.st ω i).1 = true := by
  induction j, hij using Nat.le_induction with
  | base => exact h
  | succ j _ ih =>
    refine ih ?_
    by_contra hc
    have e : r.st ω (j + 1) = (false, (r.st ω j).2) := ite_eq_right fun h' => hc h'.1
    rw [e] at h
    exact Bool.false_ne_true h

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The frozen run starts at its start potential. -/
private theorem ent_start (r : Run l n Ωs) (ω : GridSpace (Site l) n Ωs) :
    (r.st ω 0).2 = r.z₀ ω := by
  simp only [Run.st, frozenSeq]

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- `y_c` at the node `j` of the run. -/
private theorem ent_dat_y (r : Run l n Ωs) (ω : GridSpace (Site l) n Ωs) (j : ℕ) (c : Site l) :
    (r.dat ω j).y c = (rootField' (r.H0 ω) r.E r.γ ((r.st ω j).2, r.t j) c).im := by
  simp only [Run.dat, stateData', RespData.y]

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The resolvent at the node `j` of the run. -/
private theorem ent_dat_G (r : Run l n Ωs) (ω : GridSpace (Site l) n Ωs) (j : ℕ) :
    (r.dat ω j).G = stateG' (r.H0 ω) r.E r.γ ((r.st ω j).2, r.t j) := by
  simp only [Run.dat, stateData']

/-- The arithmetic of the grid parameters: with `K = N^{A_F}` and `δ = N^{−(2A_F+10)}`, the
truncation term of the bracket is at most `γ`, and the second exponent is at least `N/128`. -/
private theorem ent_arith {N AF d x γ : ℝ} (hN : 4 ≤ N) (hdN : d ≤ N)
    (hxN : x ^ 2 ≤ N) (hγ : 0 < γ) (hγ1 : γ ≤ 1) :
    d * (N ^ AF) ^ 2 * x ^ 2 * γ ^ 2 * N ^ (-(2 * AF + 10)) ≤ γ ∧
      N / 128 ≤ (Real.sqrt γ / 4) ^ 2 / (2 * (2 * (N ^ AF) ^ 2 * x ^ 4 * γ ^ 2 *
        N ^ (-(2 * AF + 10)) + 2 * (Real.sqrt γ / N ^ 4) ^ 2)) := by
  have hN0 : 0 < N := by linarith
  have hKδ : (N ^ AF) ^ 2 * N ^ (-(2 * AF + 10)) = 1 / N ^ 10 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le, ← Real.rpow_add hN0,
      show AF * ((2 : ℕ) : ℝ) + -(2 * AF + 10) = -((10 : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_neg hN0.le, Real.rpow_natCast, one_div]
  have hγ2 : γ ^ 2 ≤ γ := pow_le_of_le_one hγ.le hγ1 two_ne_zero
  refine ⟨?_, ?_⟩
  · have e : d * (N ^ AF) ^ 2 * x ^ 2 * γ ^ 2 * N ^ (-(2 * AF + 10)) =
        d * x ^ 2 * γ ^ 2 * ((N ^ AF) ^ 2 * N ^ (-(2 * AF + 10))) := by ring
    have h1 : d * x ^ 2 ≤ N * N := mul_le_mul hdN hxN (sq_nonneg _) hN0.le
    have h2 : N * N * (1 / N ^ 10) ≤ 1 := by
      rw [mul_one_div, div_le_one (by positivity), ← sq]
      exact pow_le_pow_right₀ (by linarith) (by norm_num)
    rw [e, hKδ]
    calc d * x ^ 2 * γ ^ 2 * (1 / N ^ 10) = (d * x ^ 2) * (1 / N ^ 10) * γ ^ 2 := by ring
      _ ≤ (N * N) * (1 / N ^ 10) * γ := mul_le_mul (mul_le_mul_of_nonneg_right h1
          (by positivity)) hγ2 (sq_nonneg _) (by positivity)
      _ ≤ 1 * γ := mul_le_mul_of_nonneg_right h2 hγ.le
      _ = γ := one_mul _
  · have hη : (Real.sqrt γ / N ^ 4) ^ 2 = γ / N ^ 8 := by
      rw [div_pow, Real.sq_sqrt hγ.le]
      ring
    have hx4 : x ^ 4 ≤ N ^ 2 := by
      calc x ^ 4 = (x ^ 2) ^ 2 := by ring
        _ ≤ N ^ 2 := pow_le_pow_left₀ (sq_nonneg x) hxN 2
    have hKx : (N ^ AF) ^ 2 * x ^ 4 * γ ^ 2 * N ^ (-(2 * AF + 10)) ≤ γ / N ^ 8 := by
      have e : (N ^ AF) ^ 2 * x ^ 4 * γ ^ 2 * N ^ (-(2 * AF + 10)) =
          x ^ 4 * γ ^ 2 * ((N ^ AF) ^ 2 * N ^ (-(2 * AF + 10))) := by ring
      rw [e, hKδ]
      calc x ^ 4 * γ ^ 2 * (1 / N ^ 10) ≤ N ^ 2 * γ * (1 / N ^ 10) :=
            mul_le_mul_of_nonneg_right (mul_le_mul hx4 hγ2 (sq_nonneg _) (by positivity))
              (by positivity)
        _ = γ / N ^ 8 := by field_simp
    have h0 : 0 ≤ (N ^ AF) ^ 2 * x ^ 4 * γ ^ 2 * N ^ (-(2 * AF + 10)) := by positivity
    have h8 : 0 < γ / N ^ 8 := by positivity
    have h7 : N * (8 * (γ / N ^ 8)) ≤ 8 * γ := by
      have : N * (8 * (γ / N ^ 8)) = 8 * γ / N ^ 7 := by
        field_simp
      rw [this, div_le_iff₀ (by positivity)]
      exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by linarith))
    rw [hη, div_pow, Real.sq_sqrt hγ.le, div_le_div_iff₀ (by norm_num) (by nlinarith)]
    have h9 : N * (2 * (2 * (N ^ AF) ^ 2 * x ^ 4 * γ ^ 2 * N ^ (-(2 * AF + 10)) +
        2 * (γ / N ^ 8))) ≤ N * (8 * (γ / N ^ 8)) :=
      mul_le_mul_of_nonneg_left (by linarith) hN0.le
    linarith

/-! ### One pair of labels on one prefix -/

/-- §15.3 [sub:continuation-3], one pair `a, b` on the prefix of length `T` from the node `k₀`, for
a real functional `φ` of the entry: outside an event of conditional probability `2e^{−κp} +
2e^{−N/128}`, `φ(G_ab)` changes by at most `√(Y_aY_b)(4√(κC)√(Tpγ) + (C + 1)T√γ)` at every
alive node of the prefix at whose earlier nodes `y_a ≤ Y_a` and `y_b ≤ Y_b`, where
`Y_c = max(y_c(k₀), low)·E`. -/
private theorem ent_prefix (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)]
    (r : Run l n Ωs) {C Ng N0 AF AF' D κ p T low Em : ℝ}
    (hsz : GridSizes l r.γ r.g Ng r.x N0 AF D)
    (hN4 : 4 ≤ Ng) (hAF : 0 ≤ AF) (hbase : r.BaseOK) (htime : gridTime r.g n ≤ pVol l)
    (hz : Measurable[gridPast r.k₀] r.z₀) (hk₀ : r.k₀ ≤ n) (hC : 1 ≤ C) (a b : Site l)
    (φ : ℂ →L[ℝ] ℝ)
    (hrate : ∀ ω k, ∀ Z ∈ r.guard ω k, ∀ Ya Yb : ℝ, 0 < Ya → 0 < Yb →
      (stateData' (r.H0 ω) r.E r.γ (Z, gridTime r.g k)).y a ≤ Ya →
      (stateData' (r.H0 ω) r.E r.γ (Z, gridTime r.g k)).y b ≤ Yb →
      ∑ y, (fderiv ℝ (fun Z' => φ (stateG' (r.H0 ω) r.E r.γ (Z', gridTime r.g k) a b) /
            Real.sqrt (Ya * Yb)) Z (Pi.single y 1)) ^ 2 ≤
          C * r.γ / remVar r.γ (gridTime r.g k) ∧
        |deriv (fun s' => φ (stateG' (r.H0 ω) r.E r.γ (Z, s') a b) / Real.sqrt (Ya * Yb))
            (gridTime r.g k) + remVar r.γ (gridTime r.g k) / 2 * laplacianAt
            (fun Z' => φ (stateG' (r.H0 ω) r.E r.γ (Z', gridTime r.g k) a b) /
              Real.sqrt (Ya * Yb)) Z| ≤ C * Real.sqrt r.γ)
    (hcap : r.DerivCap Ng AF' fun H s Z => φ (gPr (stateData' H r.E r.γ (Z, s)) a b))
    (hlow : 0 < low) (hEm : 1 ≤ Em) (hKc : low⁻¹ * Ng ^ AF' ≤ Ng ^ AF)
    (A : Set (GridSpace (Site l) n Ωs)) (hA : MeasurableSet[gridPast r.k₀] A)
    (hκ : 0 < κ) (hp : 0 < p) (hT : 1 ≤ T) :
    ∃ S : Set (GridSpace (Site l) n Ωs),
      (gridMeasure P).real (A ∩ S) ≤
        (2 * Real.exp (-(κ * p)) + 2 * Real.exp (-(Ng / 128))) * (gridMeasure P).real A ∧
      ∀ ω ∉ S, ∀ j, r.k₀ + j ≤ n → r.t j ≤ r.t 0 + T → (r.st ω j).1 = true →
        (∀ m < j, (r.dat ω m).y a ≤ max ((r.dat ω 0).y a) low * Em ∧
          (r.dat ω m).y b ≤ max ((r.dat ω 0).y b) low * Em) →
        |φ ((r.dat ω j).G a b) - φ ((r.dat ω 0).G a b)| ≤
          Real.sqrt ((max ((r.dat ω 0).y a) low * Em) * (max ((r.dat ω 0).y b) low * Em)) *
            (4 * Real.sqrt (κ * C) * Real.sqrt (T * p * r.γ) + (C + 1) * T * Real.sqrt r.γ) := by
  have : IsProbabilityMeasure (stdGauss (Site l)) := by unfold stdGauss; infer_instance
  have : IsProbabilityMeasure (gridMeasure (ι := Site l) P) := by
    unfold gridMeasure; infer_instance
  obtain ⟨hNg1, hmesh, hcapx⟩ := i9_probeSizes hsz
  obtain ⟨hγ, hγ1, hγl, -, hlN, -, hx, -, hxN⟩ := hsz
  have hcard : ((Fintype.card (Site l) : ℕ) : ℝ) = (l : ℝ) ^ 2 := by
    rw [Fintype.card_prod, ZMod.card]
    push_cast
    ring
  have hd1 : 1 ≤ Fintype.card (Site l) := Fintype.card_pos
  obtain ⟨har1, har2⟩ := ent_arith (AF := AF) (d := (Fintype.card (Site l) : ℝ)) hN4
    (by rw [hcard]; exact hlN) hxN hγ hγ1
  have hspan : gridTime r.g n - gridTime r.g r.k₀ ≤
      1 + Real.log (Fintype.card (Site l) : ℝ) := by
    rw [hcard]
    exact i9_logV r.g _ htime
  have herr := prefix_error r.g hN4 hAF hγ hγ1 hd1 (by rw [hcard]; exact hlN)
    (by rw [hcard]; exact hγl) hx hxN hcapx hmesh hspan hk₀
  have hN0 : 0 < Ng := by linarith
  have hK0 : 0 ≤ Ng ^ AF := Real.rpow_nonneg hN0.le _
  have hδ1 : Ng ^ (-(2 * AF + 10)) ≤ 1 / 2 := by
    have h1 : Ng ^ (-(2 * AF + 10)) ≤ Ng ^ (-1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hNg1 (by linarith)
    rw [Real.rpow_neg_one] at h1
    refine h1.trans ?_
    rw [inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hsγ : 0 < Real.sqrt r.γ := Real.sqrt_pos.2 hγ
  have hBg : r.γ ≤ C * r.γ := le_mul_of_one_le_left hγ.le hC
  have hBg0 : 0 < C * r.γ := by positivity
  have hT0 : 0 < T := by linarith
  have hσ2 : Real.sqrt (8 * T * (C * r.γ)) ^ 2 = 8 * T * (C * r.γ) :=
    Real.sq_sqrt (by positivity)
  have hr2 : Real.sqrt (16 * κ * p * T * (C * r.γ)) ^ 2 = 16 * κ * p * T * (C * r.γ) :=
    Real.sq_sqrt (by positivity)
  -- the envelopes of `y` at the start
  obtain ⟨Y, hY⟩ : ∃ Y : Site l → GridSpace (Site l) n Ωs → ℝ,
      ∀ c ω, Y c ω = max ((r.dat ω 0).y c) low * Em := ⟨_, fun _ _ => rfl⟩
  have hY0 : ∀ c ω, 0 < Y c ω := fun c ω => by
    rw [hY]
    exact mul_pos (lt_max_of_lt_right hlow) (by linarith)
  have hYlow : ∀ c ω, low ≤ Y c ω := fun c ω => by
    rw [hY]
    exact (le_max_right _ _).trans
      (le_mul_of_one_le_right (le_trans hlow.le (le_max_right _ _)) hEm)
  -- the parameters of the maximal inequality
  obtain ⟨θ, hθd⟩ : ∃ θ : GridSpace (Site l) n Ωs →
      {H : Matrix (Site l) (Site l) ℂ // RealSym H} × ℝ × ℝ,
      ∀ ω, θ ω = (⟨r.H0 ω, hbase.2 ω⟩, (Y a ω, Y b ω)) := ⟨_, fun _ => rfl⟩
  have hθ : Measurable[gridPast r.k₀] θ := by
    have hH : Measurable[gridPast r.k₀] fun ω =>
        (⟨r.H0 ω, hbase.2 ω⟩ : {H : Matrix (Site l) (Site l) ℂ // RealSym H}) :=
      hbase.1.subtype_mk
    have hYm : ∀ c, Measurable[gridPast r.k₀] (Y c) := fun c => by
      let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast r.k₀
      have h1 : Measurable fun ω => (rootField' (r.H0 ω) r.E r.γ (r.z₀ ω, r.t 0) c).im :=
        ent_y_meas hγ (r.t 0) c hH hz
      have e : Y c = fun ω =>
          max ((rootField' (r.H0 ω) r.E r.γ (r.z₀ ω, r.t 0) c).im) low * Em :=
        funext fun ω => by rw [hY, ent_dat_y, ent_start]
      rw [e]
      exact (h1.max measurable_const).mul_const _
    have e : θ = fun ω => (⟨r.H0 ω, hbase.2 ω⟩, (Y a ω, Y b ω)) := funext hθd
    rw [e]
    exact hH.prodMk ((hYm a).prodMk (hYm b))
  obtain ⟨G, hGd⟩ : ∃ G : {H : Matrix (Site l) (Site l) ℂ // RealSym H} × ℝ × ℝ → ℕ →
      Set (Site l → ℝ), ∀ t k, G t k = respGuardSet' t.1.val r.E r.γ r.gp.q r.gp.J r.gp.Ac r.gp.KV
        r.gp.K40 ((l : ℝ) ^ 2) 40 r.g k := ⟨_, fun _ _ => rfl⟩
  obtain ⟨Gd, hGdd⟩ : ∃ Gd : {H : Matrix (Site l) (Site l) ℂ // RealSym H} × ℝ × ℝ → ℕ →
      Set (Site l → ℝ), ∀ t k Z, Z ∈ Gd t k ↔
        (stateData' t.1.val r.E r.γ (Z, gridTime r.g k)).y a ≤ t.2.1 ∧
          (stateData' t.1.val r.E r.γ (Z, gridTime r.g k)).y b ≤ t.2.2 :=
    ⟨fun t k => {Z | (stateData' t.1.val r.E r.γ (Z, gridTime r.g k)).y a ≤ t.2.1 ∧
      (stateData' t.1.val r.E r.γ (Z, gridTime r.g k)).y b ≤ t.2.2}, fun _ _ _ => Iff.rfl⟩
  obtain ⟨F, hFd⟩ : ∃ F : {H : Matrix (Site l) (Site l) ℂ // RealSym H} × ℝ × ℝ → ℕ →
      (Site l → ℝ) → ℝ, ∀ t k Z, F t k Z =
        φ (stateG' t.1.val r.E r.γ (Z, gridTime r.g k) a b) / Real.sqrt (t.2.1 * t.2.2) :=
    ⟨_, fun _ _ _ => rfl⟩
  have hGr : ∀ ω, G (θ ω) = r.guard ω := fun ω => funext fun k => by
    rw [hGd, hθd]
    simp only [Run.guard]
  have hFr : ∀ ω k, F (θ ω) k = fun Z =>
      φ (stateG' (r.H0 ω) r.E r.γ (Z, gridTime r.g k) a b) / Real.sqrt (Y a ω * Y b ω) :=
    fun ω k => funext fun Z => by rw [hFd, hθd]
  have hGdr : ∀ ω k Z, Z ∈ Gd (θ ω) k ↔
      (stateData' (r.H0 ω) r.E r.γ (Z, gridTime r.g k)).y a ≤ Y a ω ∧
        (stateData' (r.H0 ω) r.E r.γ (Z, gridTime r.g k)).y b ≤ Y b ω := fun ω k Z => by
    rw [hGdd, hθd]
  have hGm : ∀ k, MeasurableSet
      {q : ({H : Matrix (Site l) (Site l) ℂ // RealSym H} × ℝ × ℝ) × (Site l → ℝ) |
        q.2 ∈ G q.1 k} := fun k => by
    have e : {q : ({H : Matrix (Site l) (Site l) ℂ // RealSym H} × ℝ × ℝ) × (Site l → ℝ) |
          q.2 ∈ G q.1 k} = (fun q => (q.1.1, q.2)) ⁻¹'
        {p : {H : Matrix (Site l) (Site l) ℂ // RealSym H} × (Site l → ℝ) |
          p.2 ∈ respGuardSet' p.1.val r.E r.γ r.gp.q r.gp.J r.gp.Ac r.gp.KV r.gp.K40
            ((l : ℝ) ^ 2) 40 r.g k} :=
      Set.ext fun q => by simp only [Set.mem_preimage, Set.mem_ofPred_eq, hGd]
    rw [e]
    exact ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
      (stopRun_guard_measurable r.E r.γ hγ r.gp.q r.gp.J r.gp.Ac r.gp.KV r.gp.K40
        ((l : ℝ) ^ 2) 40 r.g k)
  have hFm : ∀ k, Measurable
      fun q : ({H : Matrix (Site l) (Site l) ℂ // RealSym H} × ℝ × ℝ) × (Site l → ℝ) =>
        F q.1 k q.2 := fun k => by
    have h1 : Measurable
        fun q : ({H : Matrix (Site l) (Site l) ℂ // RealSym H} × ℝ × ℝ) × (Site l → ℝ) =>
          stateG' q.1.1.val r.E r.γ (q.2, gridTime r.g k) a b :=
      ent_G_meas hγ (gridTime r.g k) a b (measurable_fst.comp measurable_fst) measurable_snd
    simp only [hFd]
    exact (φ.continuous.measurable.comp h1).div
      (((measurable_fst.comp (measurable_snd.comp measurable_fst)).mul
        (measurable_snd.comp (measurable_snd.comp measurable_fst))).sqrt)
  have hlam : ∀ ω, 0 < r.γ / Real.sqrt (Y a ω * Y b ω) ∧
      r.γ / Real.sqrt (Y a ω * Y b ω) ≤ low⁻¹ := fun ω => by
    have h1 : low ≤ Real.sqrt (Y a ω * Y b ω) := by
      calc low = Real.sqrt (low * low) := (Real.sqrt_mul_self hlow.le).symm
        _ ≤ _ := Real.sqrt_le_sqrt
          (mul_le_mul (hYlow a ω) (hYlow b ω) hlow.le (hY0 a ω).le)
    refine ⟨div_pos hγ (hlow.trans_le h1), ?_⟩
    rw [inv_eq_one_div]
    exact div_le_div₀ zero_le_one hγ1 hlow h1
  have hFf : ∀ ω (s : ℝ) (Z : Site l → ℝ),
      φ (stateG' (r.H0 ω) r.E r.γ (Z, s) a b) / Real.sqrt (Y a ω * Y b ω) =
        r.γ / Real.sqrt (Y a ω * Y b ω) *
          φ (gPr (stateData' (r.H0 ω) r.E r.γ (Z, s)) a b) := fun ω s Z => by
    rw [ent_gPr]
    field_simp
  have h3 : ∀ ω k, ∀ Z ∈ G (θ ω) k,
      ∀ Z' ∈ Metric.closedBall Z (Real.sqrt (r.g.stepVarN r.γ k) * r.x),
        ContDiffAt ℝ 3 (F (θ ω) (k + 1)) Z' ∧
          ∀ i ∈ Finset.Icc 1 3, ‖iteratedFDeriv ℝ i (F (θ ω) (k + 1)) Z'‖ ≤ Ng ^ AF := by
    intro ω k Z hZ Z' hZ'
    rw [hGr] at hZ
    obtain ⟨hc, hb⟩ : ContDiffAt ℝ 3 (fun Z'' =>
          φ (gPr (stateData' (r.H0 ω) r.E r.γ (Z'', gridTime r.g (k + 1))) a b)) Z' ∧
        ∀ i ∈ Finset.Icc 1 3, ‖iteratedFDeriv ℝ i (fun Z'' =>
          φ (gPr (stateData' (r.H0 ω) r.E r.γ (Z'', gridTime r.g (k + 1))) a b)) Z'‖ ≤
            Ng ^ AF' := (hcap ω k Z hZ).1 Z' hZ'
    have e : F (θ ω) (k + 1) = (r.γ / Real.sqrt (Y a ω * Y b ω)) • fun Z'' =>
        φ (gPr (stateData' (r.H0 ω) r.E r.γ (Z'', gridTime r.g (k + 1))) a b) := by
      rw [hFr]
      exact funext fun Z'' => hFf ω _ Z''
    rw [e]
    refine ⟨hc.const_smul (r.γ / Real.sqrt (Y a ω * Y b ω)), fun i hi => ?_⟩
    have hi3 : ((i : ℕ) : WithTop ℕ∞) ≤ 3 := by exact_mod_cast (Finset.mem_Icc.1 hi).2
    rw [iteratedFDeriv_const_smul_apply (hc.of_le hi3), norm_smul,
      Real.norm_of_nonneg (hlam ω).1.le]
    exact (mul_le_mul (hlam ω).2 (hb i hi) (norm_nonneg _) (inv_nonneg.2 hlow.le)).trans hKc
  have hdrift : ∀ ω k, ∀ Z ∈ G (θ ω) k, Z ∈ Gd (θ ω) k →
      |F (θ ω) (k + 1) Z - F (θ ω) k Z +
          r.g.stepVarN r.γ k / 2 * laplacianAt (F (θ ω) (k + 1)) Z| ≤
        (gridTime r.g (k + 1) - gridTime r.g k) * (C * Real.sqrt r.γ) +
          3 * (Fintype.card (Site l) : ℝ) * Ng ^ AF *
            (gridTime r.g (k + 1) - gridTime r.g k) ^ 2 := by
    intro ω k Z hZ hZd
    have hZg : Z ∈ r.guard ω k := hGr ω ▸ hZ
    rw [hGdr] at hZd
    obtain ⟨c0, c1, c2⟩ := hcap ω k Z hZg
    have hZmem : Z ∈ Metric.closedBall Z (Real.sqrt (r.g.stepVarN r.γ k) * r.x) :=
      Metric.mem_closedBall_self (mul_nonneg (Real.sqrt_nonneg _) (by linarith))
    have hΔ : 0 ≤ gridTime r.g (k + 1) - gridTime r.g k :=
      sub_nonneg.2 (chain_time_mono r.g (Nat.le_succ k))
    have hlK : r.γ / Real.sqrt (Y a ω * Y b ω) * Ng ^ AF' ≤ Ng ^ AF :=
      (mul_le_mul_of_nonneg_right (hlam ω).2 (Real.rpow_nonneg hN0.le _)).trans hKc
    obtain ⟨f, hf⟩ : ∃ f : ℝ → (Site l → ℝ) → ℝ, ∀ s Z'',
        f s Z'' = φ (gPr (stateData' (r.H0 ω) r.E r.γ (Z'', s)) a b) := ⟨_, fun _ _ => rfl⟩
    have hFs : ∀ k', F (θ ω) k' = fun Z'' =>
        r.γ / Real.sqrt (Y a ω * Y b ω) * f (gridTime r.g k') Z'' := fun k' => by
      rw [hFr]
      funext Z''
      rw [hf]
      exact hFf ω _ Z''
    have hfk1 : ContDiffAt ℝ 2 (f (gridTime r.g (k + 1))) Z := by
      have e : f (gridTime r.g (k + 1)) = fun Z'' =>
          φ (gPr (stateData' (r.H0 ω) r.E r.γ (Z'', gridTime r.g (k + 1))) a b) :=
        funext fun Z'' => hf _ _
      rw [e]
      exact (c0 Z hZmem).1.of_le (by norm_num)
    have hfk : ContDiffAt ℝ 2 (f (gridTime r.g k)) Z := by
      have h1 : ContDiffAt ℝ 2 (fun Z'' => stateG' (r.H0 ω) r.E r.γ (Z'', gridTime r.g k) a b) Z :=
        (Anderson2D.Spatial.stoppedRunSteps_G_smooth (hbase.2 ω) hγ hZg.1 a b).comp Z
          (contDiff_id.prodMk contDiff_const).contDiffAt
      have e : f (gridTime r.g k) = fun Z'' =>
          r.γ⁻¹ * φ (stateG' (r.H0 ω) r.E r.γ (Z'', gridTime r.g k) a b) :=
        funext fun Z'' => by rw [hf, ent_gPr]
      rw [e]
      exact contDiffAt_const.mul (φ.contDiff.contDiffAt.comp Z h1)
    have hL1 : ‖iteratedFDeriv ℝ 2
        (fun Z'' => r.γ / Real.sqrt (Y a ω * Y b ω) * f (gridTime r.g (k + 1)) Z'') Z‖ ≤
        Ng ^ AF := by
      rw [← hFs]
      exact (h3 ω k Z hZ Z hZmem).2 2 (by simp)
    have h1' : |r.γ / Real.sqrt (Y a ω * Y b ω) * f (gridTime r.g (k + 1)) Z -
          r.γ / Real.sqrt (Y a ω * Y b ω) * f (gridTime r.g k) Z -
          (gridTime r.g (k + 1) - gridTime r.g k) *
            deriv (fun s => r.γ / Real.sqrt (Y a ω * Y b ω) * f s Z) (gridTime r.g k)| ≤
        Ng ^ AF * (gridTime r.g (k + 1) - gridTime r.g k) ^ 2 := by
      have e : (fun s => f s Z) = fun s =>
          φ (gPr (stateData' (r.H0 ω) r.E r.γ (Z, s)) a b) := funext fun s => hf _ _
      have c1' : |f (gridTime r.g (k + 1)) Z - f (gridTime r.g k) Z -
            (gridTime r.g (k + 1) - gridTime r.g k) *
              deriv (fun s => f s Z) (gridTime r.g k)| ≤
          Ng ^ AF' * (gridTime r.g (k + 1) - gridTime r.g k) ^ 2 := by
        rw [e, hf, hf]
        exact c1
      rw [deriv_const_mul_field]
      have e2 : ∀ u v w z : ℝ, u * v - u * w - z * (u * deriv (fun s => f s Z) (gridTime r.g k)) =
          u * (v - w - z * deriv (fun s => f s Z) (gridTime r.g k)) := fun u v w z => by ring
      rw [e2, abs_mul, abs_of_pos (hlam ω).1]
      calc _ ≤ r.γ / Real.sqrt (Y a ω * Y b ω) *
            (Ng ^ AF' * (gridTime r.g (k + 1) - gridTime r.g k) ^ 2) :=
            mul_le_mul_of_nonneg_left c1' (hlam ω).1.le
        _ = (r.γ / Real.sqrt (Y a ω * Y b ω) * Ng ^ AF') *
            (gridTime r.g (k + 1) - gridTime r.g k) ^ 2 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hlK (sq_nonneg _)
    have h2' : |laplacianAt (fun Z'' => r.γ / Real.sqrt (Y a ω * Y b ω) *
              f (gridTime r.g (k + 1)) Z'') Z -
            laplacianAt (fun Z'' => r.γ / Real.sqrt (Y a ω * Y b ω) *
              f (gridTime r.g k) Z'') Z| ≤
        Ng ^ AF * (gridTime r.g (k + 1) - gridTime r.g k) := by
      have c2' : |laplacianAt (f (gridTime r.g (k + 1))) Z -
            laplacianAt (f (gridTime r.g k)) Z| ≤
          Ng ^ AF' * (gridTime r.g (k + 1) - gridTime r.g k) := by
        have e : ∀ s, f s = fun Z'' =>
            φ (gPr (stateData' (r.H0 ω) r.E r.γ (Z'', s)) a b) := fun s => funext (hf s)
        rw [e, e]
        exact c2
      rw [ent_lap_mul hfk1, ent_lap_mul hfk, ← mul_sub, abs_mul, abs_of_pos (hlam ω).1]
      calc _ ≤ r.γ / Real.sqrt (Y a ω * Y b ω) *
            (Ng ^ AF' * (gridTime r.g (k + 1) - gridTime r.g k)) :=
            mul_le_mul_of_nonneg_left c2' (hlam ω).1.le
        _ = (r.γ / Real.sqrt (Y a ω * Y b ω) * Ng ^ AF') *
            (gridTime r.g (k + 1) - gridTime r.g k) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hlK hΔ
    have hgen : |deriv (fun s => r.γ / Real.sqrt (Y a ω * Y b ω) * f s Z) (gridTime r.g k) +
          remVar r.γ (gridTime r.g k) / 2 * laplacianAt (fun Z'' =>
            r.γ / Real.sqrt (Y a ω * Y b ω) * f (gridTime r.g k) Z'') Z| ≤
        C * Real.sqrt r.γ := by
      have e : (fun s => r.γ / Real.sqrt (Y a ω * Y b ω) * f s Z) = fun s =>
          φ (stateG' (r.H0 ω) r.E r.γ (Z, s) a b) / Real.sqrt (Y a ω * Y b ω) :=
        funext fun s => by rw [hf]; exact (hFf ω s Z).symm
      have e' : (fun Z'' => r.γ / Real.sqrt (Y a ω * Y b ω) * f (gridTime r.g k) Z'') = fun Z'' =>
          φ (stateG' (r.H0 ω) r.E r.γ (Z'', gridTime r.g k) a b) /
            Real.sqrt (Y a ω * Y b ω) := by
        rw [← hFs, hFr]
      rw [e, e']
      exact (hrate ω k Z hZg (Y a ω) (Y b ω) (hY0 a ω) (hY0 b ω) hZd.1 hZd.2).2
    have h4 := prefix_drift r.g hγ hγ1 hmesh hδ1 hK0 k
      (fun s Z'' => r.γ / Real.sqrt (Y a ω * Y b ω) * f s Z'') Z hL1 h1' h2' hgen
    rw [hFs, hFs]
    exact h4
  obtain ⟨S, hS, hgood⟩ := prefix_max P r.g hγ G hGm Gd hx hk₀ θ hθ r.z₀ hz F hFm
    (K := Ng ^ AF) (δ := Ng ^ (-(2 * AF + 10)))
    (Dr := C * Real.sqrt r.γ) (Ed := 3 * (Fintype.card (Site l) : ℝ) * Ng ^ AF) (Bg := C * r.γ)
    (r := Real.sqrt (16 * κ * p * T * (C * r.γ))) (rA := Real.sqrt r.γ / 4)
    (σ := Real.sqrt (8 * T * (C * r.γ))) (η := Real.sqrt r.γ / Ng ^ 4) (T := T)
    hK0 hmesh hδ1 (by positivity) hBg0.le (by positivity) (Real.sqrt_pos.2 (by positivity))
    (by positivity) (Real.sqrt_pos.2 (by positivity)) (by positivity) hT0.le
    (by
      rw [hσ2]
      have h6 : C * r.γ ≤ C * r.γ * T := le_mul_of_one_le_right hBg0.le hT
      linarith)
    A hA h3 hdrift
    (fun ω k Z hZ hZd => by
      rw [hGr] at hZ
      rw [hGdr] at hZd
      rw [hFr]
      convert (hrate ω (k + 1) Z hZ (Y a ω) (Y b ω) (hY0 a ω) (hY0 b ω) hZd.1 hZd.2).1)
  refine ⟨S, ?_, fun ω hω j hj htj halive hgd => ?_⟩
  · refine hS.trans (mul_le_mul_of_nonneg_right ?_ measureReal_nonneg)
    have e : -Real.sqrt (16 * κ * p * T * (C * r.γ)) ^ 2 /
        (2 * Real.sqrt (8 * T * (C * r.γ)) ^ 2) = -(κ * p) := by
      rw [hr2, hσ2]
      field_simp
      ring
    rw [e]
    refine add_le_add le_rfl (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) zero_le_two)
    rw [neg_div]
    exact neg_le_neg har2
  · have hrun : ∀ m, frozenSeq r.g r.γ (G (θ ω)) r.x r.k₀ r.z₀ ω m = r.st ω m := fun m => by
      rw [hGr]
      simp only [Run.st]
    have ht : ∀ m, r.t m = gridTime r.g (r.k₀ + m) := fun m => by simp only [Run.t]
    have h := hgood ω hω j hj (by rw [← ht]; simpa only [ht 0, Nat.add_zero] using htj)
      (by rw [hrun]; exact halive) (fun m hm => by
        rw [hrun, hGdr, ← ht, hY, hY]
        simpa only [Run.dat] using hgd m hm)
    obtain ⟨c, hc⟩ : ∃ c, c = Real.sqrt (Y a ω * Y b ω) := ⟨_, rfl⟩
    have hc0 : 0 < c := hc ▸ Real.sqrt_pos.2 (mul_pos (hY0 a ω) (hY0 b ω))
    have hFj : F (θ ω) (r.k₀ + j) (frozenSeq r.g r.γ (G (θ ω)) r.x r.k₀ r.z₀ ω j).2 =
        φ ((r.dat ω j).G a b) / c := by
      rw [hrun, hFr, ent_dat_G, ht, ← hc]
    have hF0 : F (θ ω) r.k₀ (frozenSeq r.g r.γ (G (θ ω)) r.x r.k₀ r.z₀ ω 0).2 =
        φ ((r.dat ω 0).G a b) / c := by
      rw [hrun, hFr, ent_dat_G, ht, Nat.add_zero, ← hc]
    rw [hFj, hF0] at h
    have e2 : Real.sqrt (16 * κ * p * T * (C * r.γ)) =
        4 * Real.sqrt (κ * C) * Real.sqrt (T * p * r.γ) := by
      rw [show 16 * κ * p * T * (C * r.γ) = 4 ^ 2 * ((κ * C) * (T * p * r.γ)) by ring,
        Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num),
        Real.sqrt_mul (by positivity)]
      ring
    have h7 : Real.sqrt r.γ ≤ T * Real.sqrt r.γ := le_mul_of_one_le_left hsγ.le hT
    rw [← sub_div, abs_div, abs_of_pos hc0, div_le_iff₀ hc0] at h
    rw [← hY, ← hY, ← hc, mul_comm c]
    refine h.trans (mul_le_mul_of_nonneg_right ?_ hc0.le)
    rw [e2]
    linarith

/-! ### The smallness of the interval -/

/-- The hypotheses of an estimate are monotone in the smallness `ε`. -/
private theorem ent_run_mono {c : LegLow} {gp : GuardPar} {η ε ε' N0 AF D : ℝ}
    {L : Leg l n Ωs} {τ : GridSpace (Site l) n Ωs → ℕ} (hε : ε ≤ ε')
    (h : LegRun c gp η ε N0 AF D L τ) : LegRun c gp η ε' N0 AF D L τ := by
  have hu : 0 ≤ L.uSize := (one_div_pos.2 h.adm.grid.1).le
  have hp : 0 ≤ L.p := zero_le_one.trans h.adm.one_le_p
  have h1 := mul_le_mul_of_nonneg_right hε hp
  exact { h with adm := { h.adm with
    p_small := h.adm.p_small.trans (mul_le_mul_of_nonneg_right hε hu)
    log_small := h.adm.log_small.trans h1
    bi_small := ⟨h.adm.bi_small.1, h.adm.bi_small.2.trans h1⟩
    bs_small := ⟨h.adm.bs_small.1, h.adm.bs_small.2.trans h1⟩
    ei_small := ⟨h.adm.ei_small.1, h.adm.ei_small.2.trans hε⟩ } }

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The size of the state at every node is the size of the interval. -/
private theorem ent_dat_m (L : Leg l n Ωs) (ω : GridSpace (Site l) n Ωs) (j : ℕ) :
    (L.dat ω j).m = L.uSize := by
  simp only [Run.dat, stateData', Leg.uSize]

/-- The deviation of (15.3) [eq:F36] is nonnegative and at least `√(p/u)`. -/
private theorem ent_dev {c : LegLow} {ε N0 AF D : ℝ} (hε : 0 < ε) (L : Leg l n Ωs)
    (h : L.Adm c ε N0 AF D) {j : ℕ} (hj : j ≤ L.nT) :
    Real.sqrt (L.p / L.uSize) ≤ L.dev j := by
  obtain ⟨-, -, hel⟩ := Leg.sizes hε L h
  obtain ⟨h0, -, -, -, -⟩ := hel j j le_rfl hj
  have hu : 0 < L.uSize := one_div_pos.2 h.grid.1
  have hp : 0 ≤ L.p := zero_le_one.trans h.one_le_p
  have h1 : Real.sqrt (L.p / L.uSize) ≤ Real.sqrt ((1 + L.el j) * L.p / L.uSize) :=
    Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (le_mul_of_one_le_left hp (by linarith)) hu.le)
  have h2 : 0 ≤ (1 + L.el j) / Real.sqrt L.uSize :=
    div_nonneg (by linarith) (Real.sqrt_nonneg _)
  unfold Leg.dev
  linarith

end Run

/-- §15.3 [sub:continuation-3]: the entries at pairs of labels and `1/y` at the labels, on every
prefix. The constant `C` depends only on the low data. -/
theorem leg_entries_labels (c : LegLow) (hc : c.Ok) : ∃ C : ℝ, 0 < C ∧ ∀ gp : GuardPar,
    0 < gp.q ∧ gp.q < 1 ∧ 1 ≤ gp.J ∧ 1 ≤ gp.Ac → ∀ η D : ℝ, 0 < D →
    ∃ CD : ℝ, 0 < CD ∧ LegFails c gp η D (fun _ _ _ _ _ _ _ => True) fun _ _ _ _ _ L ω j =>
      ∃ x z, C * (1 + L.bi) + CD * L.dev j <
        Real.log (2 + (‖(L.dat ω j).G (L.lab x) (L.lab z)‖ + 1 / (L.dat ω j).y (L.lab x))) := by
  classical
  refine ⟨2, two_pos, fun gp hgp η D hD => ?_⟩
  obtain ⟨C₁, hC₁, ε₁, hε₁, AF1, H1⟩ := leg_logy_labels c hc gp hgp η (D + 1) (by linarith)
  obtain ⟨hq0, hq1, hJ1, hA1⟩ := hgp
  obtain ⟨Cr, hCr, hrate⟩ := ent_rates gp.q gp.J gp.Ac gp.KV gp.K40 ⟨hq0.le, hq1⟩ hJ1 hA1
  have hCl := hc.lab
  obtain ⟨κ, hκdef⟩ : ∃ κ, κ = D + 1 + 2 * c.Clab + 5 := ⟨_, rfl⟩
  have hκ : 0 < κ := by rw [hκdef]; linarith
  obtain ⟨C₂, hC₂def⟩ : ∃ C₂, C₂ = 4 * Real.sqrt (κ * Cr) + Cr + 1 := ⟨_, rfl⟩
  have hC₂ : 0 < C₂ := by rw [hC₂def]; positivity
  refine ⟨2 * C₁ + C₂, by linarith, min ε₁ 1, lt_min hε₁ one_pos, ?_⟩
  obtain ⟨cr, hcr, a₀, a₂, Cd, hst⟩ := derivCaps_state' gp.q ⟨hq0.le, hq1⟩ c.aH
  obtain ⟨AF2, H2⟩ := flow_derivCap gp c.aH cr a₀ a₂ Cd hcr
  obtain ⟨AF3, H3⟩ := i9_rootDom gp hq1 hq0.le c.aH
  obtain ⟨N4, H4⟩ := prefix_union (D := D + 1) (Cc := 2 * c.Clab) (by linarith) (by linarith)
  refine ⟨max (max AF1 (AF2 + 2)) (max AF3 (max D 2)), fun AF hAF => ?_⟩
  have hAF1 : AF1 ≤ AF := (le_max_left _ _).trans ((le_max_left _ _).trans hAF)
  have hAF2 : AF2 ≤ AF - 2 := by
    have := (le_max_right _ _).trans ((le_max_left _ _).trans hAF)
    linarith
  have hAF3 : AF3 ≤ AF := (le_max_left _ _).trans ((le_max_right _ _).trans hAF)
  have hAFD : D ≤ AF :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hAF))
  have hAF2' : 2 ≤ AF :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hAF))
  obtain ⟨N1, H1⟩ := H1 AF hAF1
  obtain ⟨N2, H2⟩ := H2 (AF - 2) hAF2
  obtain ⟨N3, H3⟩ := H3 AF hAF3
  refine ⟨max (max N1 N2) (max (max N3 N4) 4), ?_⟩
  intro l _ n Ωs _ P _ L τ h _
  have hsz := h.adm.grid
  obtain ⟨hγ, hγ1, hγl, hN0, hlN, hmesh, hx, hcapx, hxN⟩ := id hsz
  have hN12 := (le_max_left _ _).trans hN0
  have hN34 := (le_max_right _ _).trans hN0
  have hN1 : N1 ≤ L.Ng := (le_max_left _ _).trans hN12
  have hN2 : N2 ≤ L.Ng := (le_max_right _ _).trans hN12
  have hN3 : N3 ≤ L.Ng := (le_max_left _ _).trans ((le_max_left _ _).trans hN34)
  have hN4' : N4 ≤ L.Ng := (le_max_right _ _).trans ((le_max_left _ _).trans hN34)
  have hN4 : 4 ≤ L.Ng := (le_max_right _ _).trans hN34
  have hp1 := h.adm.one_le_p
  have hp0 : 0 < L.p := by linarith
  have hgpe := h.gp_eq
  have h₁ : LegRun c gp η ε₁ N1 AF (D + 1) L τ := by
    refine ent_run_mono (min_le_left ε₁ 1) { h with adm := { h.adm with grid := ?_ } }
    refine ⟨hγ, hγ1, hγl, hN1, hlN, hmesh, hx, ?_, hxN⟩
    have e : max (D + 1 + 2) (AF + 4) = max (D + 2) (AF + 4) := by
      rw [max_eq_right (by linarith), max_eq_right (by linarith)]
    rw [e]
    exact hcapx
  have hsz2 : GridSizes l L.γ L.g L.Ng L.x N2 (AF - 2) D := i9_sizesAF hsz hN2 (by linarith)
  have hsz3 : GridSizes l L.γ L.g L.Ng L.x N3 AF D := i9_sizesAF hsz hN3 le_rfl
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne l)
  have hV1 : (1 : ℝ) ≤ (l : ℝ) ^ 2 := one_le_pow₀ hl1
  have hpN : Real.exp (L.p - 1) ≤ L.Ng := by
    refine le_trans ?_ hlN
    rw [← Real.le_log_iff_exp_le (by linarith)]
    have := h.adm.p_le
    unfold pVol at this
    linarith
  -- the derivative caps of the entries `G'_ab`
  have hcapD : ∀ (φ : ℂ →L[ℝ] ℝ), φ = Complex.reCLM ∨ φ = Complex.imCLM → ∀ a b,
      L.DerivCap L.Ng (AF - 2) fun H s Z => φ (gPr (stateData' H L.E L.γ (Z, s)) a b) := by
    intro φ hφ a b
    refine H2 l n Ωs L.toRun L.Ng D _ hsz2 hgpe h.adm.norm h.adm.time
      fun H0 s Z hB hs0 hs hcp => ?_
    have h5 := hst l H0 L.E L.γ ((l : ℝ) ^ 2) s Z hB h.adm.energy hγ hγ1 hV1 hγl le_rfl hs0 hs
      hcp a b
    rcases hφ with rfl | rfl
    · exact h5.2.2.2.2.2.1
    · exact h5.2.2.2.2.2.2
  obtain ⟨φ, hφ⟩ : ∃ φ : Bool → ℂ →L[ℝ] ℝ, ∀ i,
      φ i = if i then Complex.reCLM else Complex.imCLM := ⟨_, fun _ => rfl⟩
  have hφc : ∀ i, φ i = Complex.reCLM ∨ φ i = Complex.imCLM := fun i => by
    rw [hφ]
    cases i
    · exact Or.inr rfl
    · exact Or.inl rfl
  have hφn : ∀ i, ‖φ i‖ ≤ 1 := fun i => by
    rcases hφc i with e | e <;> rw [e]
    · exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => by
        simpa using Complex.abs_re_le_norm z
    · exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => by
        simpa using Complex.abs_im_le_norm z
  have hrate' : ∀ (a b : Site l) (i : Bool) ω k, ∀ Z ∈ L.guard ω k, ∀ Ya Yb : ℝ, 0 < Ya →
      0 < Yb → (stateData' (L.H0 ω) L.E L.γ (Z, gridTime L.g k)).y a ≤ Ya →
      (stateData' (L.H0 ω) L.E L.γ (Z, gridTime L.g k)).y b ≤ Yb →
      ∑ y, (fderiv ℝ (fun Z' => φ i (stateG' (L.H0 ω) L.E L.γ (Z', gridTime L.g k) a b) /
            Real.sqrt (Ya * Yb)) Z (Pi.single y 1)) ^ 2 ≤
          Cr * L.γ / remVar L.γ (gridTime L.g k) ∧
        |deriv (fun s' => φ i (stateG' (L.H0 ω) L.E L.γ (Z, s') a b) / Real.sqrt (Ya * Yb))
            (gridTime L.g k) + remVar L.γ (gridTime L.g k) / 2 * laplacianAt
            (fun Z' => φ i (stateG' (L.H0 ω) L.E L.γ (Z', gridTime L.g k) a b) /
              Real.sqrt (Ya * Yb)) Z| ≤ Cr * Real.sqrt L.γ := by
    intro a b i ω k Z hZ Ya Yb hYa hYb hya hyb
    obtain ⟨hZ1, hZ2, -⟩ := hZ
    rw [hgpe] at hZ2
    exact hrate l (L.H0 ω) L.E L.γ (gridTime L.g k) Z a b (φ i) Ya Yb (h.adm.base.2 ω) hγ hγ1
      hZ1 hZ2 (hφn i) hYa hYb hya hyb
  -- the envelope constants of the prefixes
  obtain ⟨Np, hNp⟩ : ∃ Np, Np = ⌊L.p⌋₊ + 1 := ⟨_, rfl⟩
  obtain ⟨Em, hEm⟩ : ∃ Em : ℕ → ℝ, ∀ N : ℕ, Em N = Real.exp (C₁ *
      (Real.sqrt ((1 + ((N : ℝ) + 1)) * L.p / L.uSize) +
        (1 + ((N : ℝ) + 1)) / Real.sqrt L.uSize)) := ⟨_, fun _ => rfl⟩
  have hEm1 : ∀ N, 1 ≤ Em N := fun N => by
    rw [hEm]
    refine Real.one_le_exp (mul_nonneg hC₁.le (add_nonneg (Real.sqrt_nonneg _) ?_))
    exact div_nonneg (by have : (0 : ℝ) ≤ N := Nat.cast_nonneg N; linarith) (Real.sqrt_nonneg _)
  -- the low envelope and the caps
  have hbi := h.adm.bi_small
  have hbip : L.bi ≤ L.p := hbi.2.trans (mul_le_of_le_one_left hp0.le (min_le_right ε₁ 1))
  have hKc : (Real.exp (-L.bi))⁻¹ * L.Ng ^ (AF - 2) ≤ L.Ng ^ AF := by
    have h1 : (Real.exp (-L.bi))⁻¹ ≤ L.Ng ^ (2 : ℝ) := by
      rw [← Real.exp_neg, neg_neg, Real.rpow_two]
      have h2 : Real.exp 1 ≤ L.Ng := Real.exp_one_lt_three.le.trans (by linarith)
      calc Real.exp L.bi ≤ Real.exp (L.p - 1 + 1) := Real.exp_le_exp.2 (by linarith)
        _ = Real.exp (L.p - 1) * Real.exp 1 := Real.exp_add _ _
        _ ≤ L.Ng * L.Ng := mul_le_mul hpN h2 (Real.exp_pos _).le (by linarith)
        _ = L.Ng ^ 2 := by ring
    refine (mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg (by linarith) _)).trans_eq ?_
    rw [← Real.rpow_add (by linarith), show (2 : ℝ) + (AF - 2) = AF by ring]
  have hk₀ : L.k₀ ≤ n := (Nat.le_add_right _ _).trans h.adm.nodes
  have htest : ∀ q : Site l × Site l × Bool × ℕ, _ := fun q =>
    ent_prefix P L.toRun hsz hN4 ((show (0 : ℝ) ≤ 2 by norm_num).trans hAF2') h.adm.base
      h.adm.time h.adm.meas_z hk₀ hCr q.1 q.2.1 (φ q.2.2.1) (hrate' q.1 q.2.1 q.2.2.1)
      (hcapD (φ q.2.2.1) (hφc _) q.1 q.2.1) (Real.exp_pos (-L.bi)) (hEm1 q.2.2.2) hKc L.A
      h.adm.meas_A hκ hp0 (show (1 : ℝ) ≤ (q.2.2.2 : ℝ) + 1 by
        have : (0 : ℝ) ≤ (q.2.2.2 : ℝ) := Nat.cast_nonneg _
        linarith)
  choose S hS hgood using htest
  have : IsProbabilityMeasure (stdGauss (Site l)) := by unfold stdGauss; infer_instance
  have : IsProbabilityMeasure (gridMeasure (ι := Site l) P) := by
    unfold gridMeasure; infer_instance
  obtain ⟨O, hO⟩ : ∃ O, O = Finset.univ.image L.lab := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = O ×ˢ (O ×ˢ ((Finset.univ : Finset Bool) ×ˢ Finset.range Np)) :=
    ⟨_, rfl⟩
  obtain ⟨B1, hB1⟩ : ∃ B1 : Set (GridSpace (Site l) n Ωs), B1 = {ω | ∃ j ≤ τ ω,
      (L.st ω j).1 = true ∧ ∃ i ≤ j, ∃ x,
        C₁ * (Real.sqrt ((1 + (L.t j - L.t i)) * L.p / L.uSize) +
          (1 + (L.t j - L.t i)) / Real.sqrt L.uSize) <
        |Real.log ((L.dat ω j).y (L.lab x)) - Real.log ((L.dat ω i).y (L.lab x))|} := ⟨_, rfl⟩
  have h1log : gridMeasure P (L.A ∩ (L.Hev ∩ B1)) ≤
      ENNReal.ofReal (Real.exp (-((D + 1) * L.p))) * gridMeasure P L.A := by
    rw [hB1]
    exact H1 l n Ωs P L τ h₁ trivial
  -- the estimate outside the events
  have hcore : ∀ ω ∈ L.A, ∀ j ≤ τ ω, (L.st ω j).1 = true → ω ∉ B1 → (∀ q ∈ Q, ω ∉ S q) →
      ∀ x z, Real.log (2 + (‖(L.dat ω j).G (L.lab x) (L.lab z)‖ + 1 / (L.dat ω j).y (L.lab x))) ≤
        2 * (1 + L.bi) + (2 * C₁ + C₂) * L.dev j := by
    intro ω hωA j hjτ hal hB hSQ x z
    have hjT : j ≤ L.nT := hjτ.trans (h.le_nT ω)
    have hε' : 0 < min ε₁ 1 := lt_min hε₁ one_pos
    obtain ⟨-, -, hel⟩ := Leg.sizes hε' L h.adm
    have hu : 0 < L.uSize := one_div_pos.2 hγ
    have hroot : ∀ m ≤ j, ((L.st ω m).2, L.t m) ∈ rootDomain' (L.H0 ω) L.E L.γ := fun m hm =>
      H3 l n Ωs L.toRun L.Ng D L.A hsz3 h.adm.energy hgpe h.adm.norm (chain_time_nonneg _ _)
        h.adm.time h.low.root ω hωA m (ent_alive L.toRun ω hm hal)
    have hypos : ∀ m ≤ j, ∀ a, 0 < (L.dat ω m).y a := fun m hm a =>
      i9_y_pos (h.adm.base.2 ω) hγ (hroot m hm) a
    have hdevm : ∀ m ≤ j, L.dev m ≤ L.dev j := fun m hm => by
      obtain ⟨h0, h1, -, -, -⟩ := hel m j hm hjT
      unfold Leg.dev
      refine add_le_add (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith) hp0.le) hu.le))
        (div_le_div_of_nonneg_right (by linarith) (Real.sqrt_nonneg _))
    obtain ⟨a, ha⟩ : ∃ a, a = L.lab x := ⟨_, rfl⟩
    obtain ⟨b, hb⟩ : ∃ b, b = L.lab z := ⟨_, rfl⟩
    rw [← ha, ← hb]
    have haO : a ∈ O := hO ▸ ha ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _)
    have hbO : b ∈ O := hO ▸ hb ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _)
    -- the entrance
    have hcap0 : ∀ a' b', 2 + (‖(L.dat ω 0).G a' b'‖ + 1 / (L.dat ω 0).y a') ≤
        Real.exp L.bi := fun a' b' => by
      have h1 := hypos 0 (Nat.zero_le _) a'
      exact (Real.log_le_iff_le_exp (by positivity)).1 (h.low.cap ω hωA a' b')
    have hylow : ∀ a', Real.exp (-L.bi) ≤ (L.dat ω 0).y a' := fun a' => by
      have h1 := hypos 0 (Nat.zero_le _) a'
      have h2 : 1 / (L.dat ω 0).y a' ≤ Real.exp L.bi := by
        have h3 := hcap0 a' a'
        have := norm_nonneg ((L.dat ω 0).G a' a')
        linarith
      rw [Real.exp_neg]
      rw [one_div_le h1 (Real.exp_pos _)] at h2
      rwa [one_div] at h2
    have hyup : ∀ a', (L.dat ω 0).y a' ≤ Real.exp L.bi := fun a' => by
      have h1 : (L.dat ω 0).G a' a' = (L.dat ω 0).ν a' :=
        ent_diag (h.adm.base.2 ω) hγ (hroot 0 (Nat.zero_le _)) a'
      have h2 : (L.dat ω 0).y a' ≤ ‖(L.dat ω 0).G a' a'‖ := by
        rw [h1]
        exact Complex.im_le_norm _
      have h3 := hcap0 a' a'
      have h4 : 0 ≤ 1 / (L.dat ω 0).y a' := (one_div_pos.2 (hypos 0 (Nat.zero_le _) a')).le
      linarith
    have hmax : ∀ a', max ((L.dat ω 0).y a') (Real.exp (-L.bi)) = (L.dat ω 0).y a' := fun a' =>
      max_eq_left (hylow a')
    -- the envelope of `y` at the labels
    have hlogm : ∀ m ≤ j, ∀ x', |Real.log ((L.dat ω m).y (L.lab x')) -
        Real.log ((L.dat ω 0).y (L.lab x'))| ≤ C₁ * L.dev m := fun m hm x' => by
      refine not_lt.1 fun hlt => hB ?_
      rw [hB1]
      exact ⟨m, hm.trans hjτ, ent_alive L.toRun ω hm hal, 0, Nat.zero_le _, x', hlt⟩
    have henv : ∀ m ≤ j, ∀ x', (L.dat ω m).y (L.lab x') ≤
          (L.dat ω 0).y (L.lab x') * Real.exp (C₁ * L.dev m) ∧
        (L.dat ω 0).y (L.lab x') ≤
          (L.dat ω m).y (L.lab x') * Real.exp (C₁ * L.dev m) := fun m hm x' => by
      have h1 := hypos m hm (L.lab x')
      have h2 := hypos 0 (Nat.zero_le _) (L.lab x')
      obtain ⟨h3, h4⟩ := abs_le.1 (hlogm m hm x')
      refine ⟨?_, ?_⟩
      · rw [← Real.log_le_log_iff h1 (mul_pos h2 (Real.exp_pos _)),
          Real.log_mul h2.ne' (Real.exp_pos _).ne', Real.log_exp]
        linarith
      · rw [← Real.log_le_log_iff h2 (mul_pos h1 (Real.exp_pos _)),
          Real.log_mul h1.ne' (Real.exp_pos _).ne', Real.log_exp]
        linarith
    -- the prefix
    obtain ⟨hej0, -, hejp, -, -⟩ := hel j j le_rfl hjT
    obtain ⟨N, hN⟩ : ∃ N, N = ⌊L.el j⌋₊ := ⟨_, rfl⟩
    have hN1' : (N : ℝ) ≤ L.el j := by rw [hN]; exact Nat.floor_le hej0
    have hN2' : L.el j < (N : ℝ) + 1 := by rw [hN]; exact Nat.lt_floor_add_one _
    have hNNp : N < Np := by
      rw [hNp, hN]
      exact Nat.lt_succ_of_le (Nat.floor_le_floor hejp)
    have hN0' : (0 : ℝ) ≤ N := Nat.cast_nonneg _
    have hdj0 : 0 ≤ L.dev j :=
      (Real.sqrt_nonneg _).trans (ent_dev hε' L h.adm hjT)
    have hs1 : 0 ≤ Real.sqrt ((1 + L.el j) * L.p / L.uSize) := Real.sqrt_nonneg _
    have hs2 : 0 ≤ (1 + L.el j) / Real.sqrt L.uSize :=
      div_nonneg (by linarith) (Real.sqrt_nonneg _)
    have hdev : L.dev j = Real.sqrt ((1 + L.el j) * L.p / L.uSize) +
        (1 + L.el j) / Real.sqrt L.uSize := rfl
    have hT2 : Real.sqrt ((1 + ((N : ℝ) + 1)) * L.p / L.uSize) +
        (1 + ((N : ℝ) + 1)) / Real.sqrt L.uSize ≤ 2 * L.dev j := by
      have h1 : Real.sqrt ((1 + ((N : ℝ) + 1)) * L.p / L.uSize) ≤
          2 * Real.sqrt ((1 + L.el j) * L.p / L.uSize) := by
        rw [show (2 : ℝ) = Real.sqrt (2 ^ 2) from (Real.sqrt_sq (by norm_num)).symm,
          ← Real.sqrt_mul (by norm_num)]
        refine Real.sqrt_le_sqrt ?_
        rw [← mul_div_assoc]
        refine div_le_div_of_nonneg_right ?_ hu.le
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (by linarith) hp0.le
      have h2 : (1 + ((N : ℝ) + 1)) / Real.sqrt L.uSize ≤
          2 * ((1 + L.el j) / Real.sqrt L.uSize) := by
        rw [← mul_div_assoc]
        exact div_le_div_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
      rw [hdev]
      linarith
    have hT1 : L.dev j ≤ Real.sqrt ((1 + ((N : ℝ) + 1)) * L.p / L.uSize) +
        (1 + ((N : ℝ) + 1)) / Real.sqrt L.uSize := by
      rw [hdev]
      exact add_le_add (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith) hp0.le) hu.le))
        (div_le_div_of_nonneg_right (by linarith) (Real.sqrt_nonneg _))
    have hEmup : Em N ≤ Real.exp (2 * C₁ * L.dev j) := by
      rw [hEm]
      refine Real.exp_le_exp.2 ?_
      have := mul_le_mul_of_nonneg_left hT2 hC₁.le
      linarith
    have hgd : ∀ m < j, ∀ x', (L.dat ω m).y (L.lab x') ≤
        max ((L.dat ω 0).y (L.lab x')) (Real.exp (-L.bi)) * Em N := fun m hm x' => by
      rw [hmax]
      refine (henv m hm.le x').1.trans (mul_le_mul_of_nonneg_left ?_
        (hypos 0 (Nat.zero_le _) _).le)
      rw [hEm]
      exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ((hdevm m hm.le).trans hT1) hC₁.le)
    -- the bound of the two parts of the change of the entry
    obtain ⟨Ebig, hEbig⟩ : ∃ Ebig, Ebig = Real.exp (L.bi + 2 * C₁ * L.dev j) := ⟨_, rfl⟩
    have hsqrtY : Real.sqrt ((max ((L.dat ω 0).y a) (Real.exp (-L.bi)) * Em N) *
        (max ((L.dat ω 0).y b) (Real.exp (-L.bi)) * Em N)) ≤ Ebig := by
      have hY : ∀ a', max ((L.dat ω 0).y a') (Real.exp (-L.bi)) * Em N ≤ Ebig := fun a' => by
        rw [hmax, hEbig, Real.exp_add]
        exact mul_le_mul (hyup a') hEmup (le_trans zero_le_one (hEm1 N)) (Real.exp_pos _).le
      have hY0' : ∀ a', 0 ≤ max ((L.dat ω 0).y a') (Real.exp (-L.bi)) * Em N := fun a' =>
        mul_nonneg (le_trans (Real.exp_pos _).le (le_max_right _ _))
          (le_trans zero_le_one (hEm1 N))
      calc _ ≤ Real.sqrt (Ebig * Ebig) := Real.sqrt_le_sqrt
              (mul_le_mul (hY a) (hY b) (hY0' b) (by rw [hEbig]; exact (Real.exp_pos _).le))
        _ = Ebig := Real.sqrt_mul_self (by rw [hEbig]; exact (Real.exp_pos _).le)
    have hB' : 4 * Real.sqrt (κ * Cr) * Real.sqrt (((N : ℝ) + 1) * L.p * L.γ) +
        (Cr + 1) * ((N : ℝ) + 1) * Real.sqrt L.γ ≤ C₂ * L.dev j := by
      have h1 : Real.sqrt (((N : ℝ) + 1) * L.p * L.γ) ≤
          Real.sqrt ((1 + L.el j) * L.p / L.uSize) := by
        refine Real.sqrt_le_sqrt ?_
        have e : (1 + L.el j) * L.p / L.uSize = (1 + L.el j) * L.p * L.γ := by
          unfold Leg.uSize
          field_simp
        rw [e]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by linarith) hp0.le) hγ.le
      have h2 : ((N : ℝ) + 1) * Real.sqrt L.γ ≤ (1 + L.el j) / Real.sqrt L.uSize := by
        have e : (1 + L.el j) / Real.sqrt L.uSize = (1 + L.el j) * Real.sqrt L.γ := by
          unfold Leg.uSize
          rw [one_div, Real.sqrt_inv, div_inv_eq_mul]
        rw [e]
        exact mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
      have h3 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 4 * Real.sqrt (κ * Cr) by positivity)
      have h4 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ Cr + 1 by linarith)
      have h5 : 0 ≤ (Cr + 1) * Real.sqrt ((1 + L.el j) * L.p / L.uSize) :=
        mul_nonneg (by linarith) hs1
      have h6 : 0 ≤ 4 * Real.sqrt (κ * Cr) * ((1 + L.el j) / Real.sqrt L.uSize) :=
        mul_nonneg (by positivity) hs2
      rw [hC₂def, hdev]
      linear_combination h3 + h4 + h5 + h6
    have hpart : ∀ i : Bool, |φ i ((L.dat ω j).G a b) - φ i ((L.dat ω 0).G a b)| ≤
        Ebig * (C₂ * L.dev j) := fun i => by
      have hq : (a, b, i, N) ∈ Q := by
        rw [hQ]
        simp only [Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_range]
        exact ⟨haO, hbO, hNNp⟩
      have hkn : L.k₀ + j ≤ n := (Nat.add_le_add_left hjT _).trans h.adm.nodes
      have htj : L.t j ≤ L.t 0 + ((N : ℝ) + 1) := by
        have : L.el j = L.t j - L.t 0 := rfl
        linarith
      have h1 := hgood (a, b, i, N) ω (hSQ _ hq) j hkn htj hal (fun m hm => by
        refine ⟨?_, ?_⟩
        · rw [ha]; exact hgd m hm x
        · rw [hb]; exact hgd m hm z)
      refine h1.trans (mul_le_mul hsqrtY hB' ?_ (by rw [hEbig]; exact (Real.exp_pos _).le))
      have : 0 ≤ ((N : ℝ) + 1) := by linarith
      positivity
    -- the conclusion at `a, b`
    have hGj : ‖(L.dat ω j).G a b‖ ≤ ‖(L.dat ω 0).G a b‖ + 2 * (Ebig * (C₂ * L.dev j)) := by
      have h1 := hpart true
      have h2 := hpart false
      rw [hφ] at h1 h2
      simp only [ite_true, Complex.reCLM_apply] at h1
      simp only [Bool.false_eq_true, ite_false, Complex.imCLM_apply] at h2
      have h3 := Complex.norm_le_abs_re_add_abs_im ((L.dat ω j).G a b - (L.dat ω 0).G a b)
      rw [Complex.sub_re, Complex.sub_im] at h3
      have h4 := norm_le_norm_add_norm_sub' ((L.dat ω j).G a b) ((L.dat ω 0).G a b)
      linarith
    have hyj : 1 / (L.dat ω j).y a ≤ Ebig := by
      have h1 := hypos j le_rfl a
      have h2 := hypos 0 (Nat.zero_le _) a
      have h3 : (L.dat ω 0).y a ≤ (L.dat ω j).y a * Real.exp (C₁ * L.dev j) := by
        rw [ha]; exact (henv j le_rfl x).2
      have h4 : 1 / (L.dat ω j).y a ≤ Real.exp (C₁ * L.dev j) / (L.dat ω 0).y a := by
        rw [div_le_div_iff₀ h1 h2]
        linarith
      have h5 : Real.exp (C₁ * L.dev j) / (L.dat ω 0).y a ≤
          Real.exp (C₁ * L.dev j) * Real.exp L.bi := by
        rw [div_eq_mul_inv]
        refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
        have := inv_anti₀ (Real.exp_pos (-L.bi)) (hylow a)
        rwa [Real.exp_neg, inv_inv] at this
      refine h4.trans (h5.trans ?_)
      rw [hEbig, ← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have : 0 ≤ C₁ * L.dev j := mul_nonneg hC₁.le hdj0
      linarith
    have hE0 : 2 + ‖(L.dat ω 0).G a b‖ ≤ Ebig := by
      have h1 := hcap0 a b
      have h2 : 0 ≤ 1 / (L.dat ω 0).y a := (one_div_pos.2 (hypos 0 (Nat.zero_le _) a)).le
      have h3 : Real.exp L.bi ≤ Ebig := by
        rw [hEbig]
        refine Real.exp_le_exp.2 ?_
        have : 0 ≤ C₁ * L.dev j := mul_nonneg hC₁.le hdj0
        linarith
      linarith
    have hEbig0 : 0 < Ebig := by rw [hEbig]; exact Real.exp_pos _
    have hCd : 0 ≤ C₂ * L.dev j := mul_nonneg hC₂.le hdj0
    have hsum : 2 + (‖(L.dat ω j).G a b‖ + 1 / (L.dat ω j).y a) ≤
        2 * Ebig * Real.exp (C₂ * L.dev j) := by
      have h1 : 1 + C₂ * L.dev j ≤ Real.exp (C₂ * L.dev j) := by
        have := Real.add_one_le_exp (C₂ * L.dev j)
        linarith
      have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2 * Ebig by positivity)
      linarith
    have hpos : 0 < 2 + (‖(L.dat ω j).G a b‖ + 1 / (L.dat ω j).y a) := by
      have := hypos j le_rfl a
      positivity
    refine (Real.log_le_log hpos hsum).trans ?_
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_mul two_ne_zero hEbig0.ne',
      Real.log_exp, hEbig, Real.log_exp]
    have h1 := Real.log_two_lt_d9
    have h2 := hbi.1
    have e : 2 * (1 + L.bi) + (2 * C₁ + C₂) * L.dev j =
        2 + 2 * L.bi + 2 * C₁ * L.dev j + C₂ * L.dev j := by ring
    rw [e]
    linarith
  -- the measure
  have hsub : L.A ∩ (L.Hev ∩ {ω | ∃ j ≤ τ ω, (L.st ω j).1 = true ∧ ∃ x z,
        2 * (1 + L.bi) + (2 * C₁ + C₂) * L.dev j <
          Real.log (2 + (‖(L.dat ω j).G (L.lab x) (L.lab z)‖ +
            1 / (L.dat ω j).y (L.lab x)))}) ⊆
      (L.A ∩ (L.Hev ∩ B1)) ∪ ⋃ q ∈ Q, L.A ∩ S q := by
    rintro ω ⟨hωA, hωH, j, hjτ, hal, x, z, hbad⟩
    by_contra hcon
    have hB : ω ∉ B1 := fun h' => hcon (Or.inl ⟨hωA, hωH, h'⟩)
    have hSQ : ∀ q ∈ Q, ω ∉ S q := fun q hq h' =>
      hcon (Or.inr (Set.mem_iUnion₂.2 ⟨q, hq, hωA, h'⟩))
    exact absurd (hbad.trans_le (hcore ω hωA j hjτ hal hB hSQ x z)) (lt_irrefl _)
  unfold CondFailP
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = gridMeasure (ι := Site l) P := ⟨_, rfl⟩
  rw [← hμ] at h1log hS ⊢
  have : IsProbabilityMeasure μ := by rw [hμ]; infer_instance
  rw [← ofReal_measureReal (measure_ne_top _ _), ← ofReal_measureReal (s := L.A)
    (measure_ne_top _ _), ← ENNReal.ofReal_mul (Real.exp_pos _).le]
  refine ENNReal.ofReal_le_ofReal ?_
  have hμA : 0 ≤ μ.real L.A := measureReal_nonneg
  have h1real : μ.real (L.A ∩ (L.Hev ∩ B1)) ≤ Real.exp (-((D + 1) * L.p)) * μ.real L.A := by
    have := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)) h1log
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le] at this
  obtain ⟨e, he⟩ : ∃ e, e = 2 * Real.exp (-(κ * L.p)) + 2 * Real.exp (-(L.Ng / 128)) := ⟨_, rfl⟩
  have hunion : μ.real (⋃ q ∈ Q, L.A ∩ S q) ≤ Real.exp (-((D + 1) * L.p)) * μ.real L.A := by
    have h1 : μ.real (⋃ q ∈ Q, L.A ∩ S q) ≤ (Q.card : ℝ) * (e * μ.real L.A) := by
      refine (measureReal_biUnion_finset_le _ _).trans ?_
      refine (Finset.sum_le_sum fun q _ => ?_).trans_eq
        (by rw [Finset.sum_const, nsmul_eq_mul])
      rw [he]
      exact hS q
    have hQc : (Q.card : ℝ) = (O.card : ℝ) * (O.card : ℝ) * 2 * (Np : ℝ) := by
      rw [hQ, Finset.card_product, Finset.card_product, Finset.card_product, Finset.card_univ,
        Fintype.card_bool, Finset.card_range]
      push_cast
      ring
    have hOc : (O.card : ℝ) * (O.card : ℝ) ≤ Real.exp (2 * c.Clab * L.p) := by
      have h2 : (O.card : ℝ) ≤ Real.exp (c.Clab * L.p) := hO ▸ h.adm.labels
      refine (mul_le_mul h2 h2 (Nat.cast_nonneg _) (Real.exp_pos _).le).trans_eq ?_
      rw [← Real.exp_add]
      ring_nf
    have hun := H4 L.Ng L.p _ (L.Ng / 128) hN4' hp1 hpN
      (mul_nonneg (Nat.cast_nonneg O.card) (Nat.cast_nonneg O.card)) hOc le_rfl
    rw [← hκdef, ← he, ← hNp] at hun
    calc μ.real (⋃ q ∈ Q, L.A ∩ S q) ≤ (Q.card : ℝ) * (e * μ.real L.A) := h1
      _ = ((O.card : ℝ) * (O.card : ℝ) * (Np : ℝ) * (2 * e)) * μ.real L.A := by
          rw [hQc]
          ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hun hμA
  have h2e : 2 * Real.exp (-((D + 1) * L.p)) ≤ Real.exp (-(D * L.p)) := by
    have h1 : (2 : ℝ) ≤ Real.exp L.p := by
      have := Real.add_one_le_exp L.p
      linarith
    have h2 : Real.exp (-(D * L.p)) = Real.exp (-((D + 1) * L.p)) * Real.exp L.p := by
      rw [← Real.exp_add]
      ring_nf
    rw [h2, mul_comm]
    exact mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
  calc μ.real _ ≤ μ.real ((L.A ∩ (L.Hev ∩ B1)) ∪ ⋃ q ∈ Q, L.A ∩ S q) :=
        measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ μ.real (L.A ∩ (L.Hev ∩ B1)) + μ.real (⋃ q ∈ Q, L.A ∩ S q) := measureReal_union_le _ _
    _ ≤ Real.exp (-((D + 1) * L.p)) * μ.real L.A + Real.exp (-((D + 1) * L.p)) * μ.real L.A :=
        add_le_add h1real hunion
    _ = (2 * Real.exp (-((D + 1) * L.p))) * μ.real L.A := by ring
    _ ≤ Real.exp (-(D * L.p)) * μ.real L.A := mul_le_mul_of_nonneg_right h2e hμA

/-- (15.3) [eq:F36] at every node, for all entries. The constant `C` depends only on the low
data. -/
theorem leg_entries (c : LegLow) (hc : c.Ok) : ∃ C : ℝ, 0 < C ∧ ∀ gp : GuardPar,
    0 < gp.q ∧ gp.q < 1 ∧ 1 ≤ gp.J ∧ 1 ≤ gp.Ac → ∀ η D : ℝ, 0 < D →
    ∃ CD : ℝ, 0 < CD ∧ LegFails c gp η D (fun _ _ _ _ _ _ _ => True) fun _ _ _ _ _ L ω j =>
      ∃ x z, C * (1 + L.bi + L.bs) + CD * L.dev j <
        Real.log (2 + (‖(L.dat ω j).G x z‖ + 1 / (L.dat ω j).y x)) := by
  obtain ⟨C₀, hC₀, h₀⟩ := leg_entries_labels c hc
  refine ⟨C₀ + 2, by linarith, fun gp hgp η D hD => ?_⟩
  obtain ⟨CD, hCD, ε, hε, AF1, H1⟩ := h₀ gp hgp η D hD
  obtain ⟨AF2, H2⟩ := i9_rootDom gp hgp.2.1 hgp.1.le c.aH
  refine ⟨CD + 1, by linarith, ε, hε, max AF1 AF2, fun AF hAF => ?_⟩
  obtain ⟨N1, H1⟩ := H1 AF ((le_max_left _ _).trans hAF)
  obtain ⟨N2, H2⟩ := H2 AF ((le_max_right _ _).trans hAF)
  refine ⟨max N1 N2, fun l _ n Ωs _ P _ L τ h _ => ?_⟩
  have hsz := h.adm.grid
  have hN0 : max N1 N2 ≤ L.Ng := hsz.2.2.2.1
  have h₁ : LegRun c gp η ε N1 AF D L τ :=
    { h with adm := { h.adm with grid := i9_sizesAF hsz ((le_max_left _ _).trans hN0) le_rfl } }
  refine (measure_mono ?_).trans (H1 l n Ωs P L τ h₁ trivial)
  rintro ω ⟨hωA, hωH, j, hjτ, hal, x, z, hbad⟩
  refine ⟨hωA, hωH, j, hjτ, hal, ?_⟩
  by_contra hcon
  push Not at hcon
  have hγ : 0 < L.γ := hsz.1
  have hroot := H2 l n Ωs L.toRun L.Ng D L.A (i9_sizesAF hsz ((le_max_right _ _).trans hN0) le_rfl)
    h.adm.energy h.gp_eq h.adm.norm (chain_time_nonneg _ _) h.adm.time h.low.root ω hωA j hal
  have hcmp := h.cmp ω ⟨hωA, hωH⟩ j hjτ hal hroot
  have hy : ∀ a, 0 < (L.dat ω j).y a := i9_y_pos (h.adm.base.2 ω) hγ hroot
  have hjT : j ≤ L.nT := hjτ.trans (h.le_nT ω)
  have hu : 0 < L.uSize := one_div_pos.2 hγ
  have hdv := ent_dev hε L h.adm hjT
  have hdv0 : 0 ≤ L.dev j := (Real.sqrt_nonneg _).trans hdv
  have hp := h.adm.one_le_p
  obtain ⟨E, hE⟩ : ∃ E, E = C₀ * (1 + L.bi) + CD * L.dev j := ⟨_, rfl⟩
  have hbi := h.adm.bi_small.1
  have hbs := h.adm.bs_small.1
  have hE0 : 0 ≤ E := by
    rw [hE]
    exact add_nonneg (mul_nonneg hC₀.le (by linarith)) (mul_nonneg hCD.le hdv0)
  have hlab : ∀ a b, ‖(L.dat ω j).G (L.lab a) (L.lab b)‖ ≤ Real.exp E ∧
      1 / (L.dat ω j).y (L.lab a) ≤ Real.exp E := fun a b => by
    have h1 := hcon a b
    rw [← hE] at h1
    have h2 := hy (L.lab a)
    rw [Real.log_le_iff_le_exp (by positivity)] at h1
    have h3 : 0 ≤ 1 / (L.dat ω j).y (L.lab a) := (one_div_pos.2 h2).le
    have h4 := norm_nonneg ((L.dat ω j).G (L.lab a) (L.lab b))
    exact ⟨by linarith, by linarith⟩
  have hG := labels_entry hcmp (fun a b => (hlab a b).1) x z
  have hyx : 1 / (L.dat ω j).y x ≤ Real.exp (L.dev j) * Real.exp E := by
    have h1 := hcmp.logy x
    rw [ent_dat_m] at h1
    have h2 : L.p⁻¹ * Real.sqrt (L.p / L.uSize) ≤ L.dev j := by
      refine le_trans ?_ hdv
      exact mul_le_of_le_one_left (Real.sqrt_nonneg _) (inv_le_one_of_one_le₀ hp)
    have h3 := hy x
    have h4 := hy (L.lab x)
    have h5 : Real.log ((L.dat ω j).y (L.lab x)) ≤ Real.log ((L.dat ω j).y x) + L.dev j := by
      obtain ⟨h6, -⟩ := abs_le.1 (h1.trans h2)
      linarith
    have h7 : (L.dat ω j).y (L.lab x) ≤ (L.dat ω j).y x * Real.exp (L.dev j) := by
      rw [← Real.log_le_log_iff h4 (mul_pos h3 (Real.exp_pos _)),
        Real.log_mul h3.ne' (Real.exp_pos _).ne', Real.log_exp]
      exact h5
    have h8 : 1 / (L.dat ω j).y x ≤ Real.exp (L.dev j) * (1 / (L.dat ω j).y (L.lab x)) := by
      rw [mul_one_div, div_le_div_iff₀ h3 h4]
      linarith
    exact h8.trans (mul_le_mul_of_nonneg_left (hlab x x).2 (Real.exp_pos _).le)
  have hsum : 2 + (‖(L.dat ω j).G x z‖ + 1 / (L.dat ω j).y x) ≤
      5 * Real.exp (E + L.bs + L.dev j) := by
    have h1 : 1 ≤ Real.exp (E + L.bs + L.dev j) := Real.one_le_exp (by linarith)
    have h2 : Real.exp L.bs * (1 + Real.exp E) ≤ 2 * Real.exp (E + L.bs + L.dev j) := by
      have h3 : 1 + Real.exp E ≤ 2 * Real.exp E := by
        have := Real.one_le_exp hE0
        linarith
      have h4 : Real.exp L.bs * Real.exp E ≤ Real.exp (E + L.bs + L.dev j) := by
        rw [← Real.exp_add]
        exact Real.exp_le_exp.2 (by linarith)
      have h5 := mul_le_mul_of_nonneg_left h3 (Real.exp_pos L.bs).le
      linarith
    have h6 : Real.exp (L.dev j) * Real.exp E ≤ Real.exp (E + L.bs + L.dev j) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.2 (by linarith)
    linarith
  have hpos : 0 < 2 + (‖(L.dat ω j).G x z‖ + 1 / (L.dat ω j).y x) := by
    have := hy x
    positivity
  have hfin : Real.log (2 + (‖(L.dat ω j).G x z‖ + 1 / (L.dat ω j).y x)) ≤
      (C₀ + 2) * (1 + L.bi + L.bs) + (CD + 1) * L.dev j := by
    refine (Real.log_le_log hpos hsum).trans ?_
    rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]
    have h5 : Real.log 5 ≤ 2 := by
      rw [Real.log_le_iff_le_exp (by norm_num)]
      have h := Real.exp_one_gt_d9
      have e : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      rw [e]
      nlinarith
    have h7 : 0 ≤ C₀ * L.bs := mul_nonneg hC₀.le hbs
    have e : (C₀ + 2) * (1 + L.bi + L.bs) + (CD + 1) * L.dev j =
        C₀ * (1 + L.bi) + CD * L.dev j + (C₀ * L.bs + 2 + 2 * L.bi + 2 * L.bs + L.dev j) := by
      ring
    rw [e, ← hE]
    linarith
  exact absurd (hbad.trans_le hfin) (lt_irrefl _)

/-- §15.3 [sub:continuation-3]: (15.3) [eq:F36] improves the entry and reciprocal caps `e^p`, also
for a fixed small `p/u`. -/
theorem leg_caps (c : LegLow) (hc : c.Ok) (gp : GuardPar)
    (hgp : 0 < gp.q ∧ gp.q < 1 ∧ 1 ≤ gp.J ∧ 1 ≤ gp.Ac) (η D : ℝ) (hD : 0 < D) :
    LegFails c gp η D (fun _ _ _ _ _ _ _ => True) fun _ _ _ _ _ L ω j =>
      ∃ x z, Real.exp (L.p / 2) < ‖(L.dat ω j).G x z‖ + 1 / (L.dat ω j).y x := by
  obtain ⟨C, hC, h₀⟩ := leg_entries c hc
  obtain ⟨CD, hCD, ε, hε, AF1, H1⟩ := h₀ gp hgp η D hD
  obtain ⟨ε₃, hε₃⟩ : ∃ ε₃, ε₃ = min ε (min (1 / 4) (min (1 / (16 * C)) (1 / (32 * CD)))) :=
    ⟨_, rfl⟩
  have hε₃0 : 0 < ε₃ := by
    rw [hε₃]
    exact lt_min hε (lt_min (by norm_num) (lt_min (by positivity) (by positivity)))
  have hε₃ε : ε₃ ≤ ε := by rw [hε₃]; exact min_le_left _ _
  have hε₃4 : ε₃ ≤ 1 / 4 := by rw [hε₃]; exact (min_le_right _ _).trans (min_le_left _ _)
  have hε₃C : ε₃ ≤ 1 / (16 * C) := by
    rw [hε₃]
    exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hε₃D : ε₃ ≤ 1 / (32 * CD) := by
    rw [hε₃]
    exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨ε₃, hε₃0, AF1, fun AF hAF => ?_⟩
  obtain ⟨N0, H1⟩ := H1 AF hAF
  refine ⟨N0, fun l _ n Ωs _ P _ L τ h _ => ?_⟩
  refine (measure_mono ?_).trans (H1 l n Ωs P L τ (ent_run_mono hε₃ε h) trivial)
  rintro ω ⟨hωA, hωH, j, hjτ, hal, x, z, hbad⟩
  refine ⟨hωA, hωH, j, hjτ, hal, x, z, ?_⟩
  have hjT : j ≤ L.nT := hjτ.trans (h.le_nT ω)
  have hγ : 0 < L.γ := h.adm.grid.1
  have hu : 0 < L.uSize := one_div_pos.2 hγ
  have hp1 := h.adm.one_le_p
  have hp0 : 0 < L.p := by linarith
  have hps := h.adm.p_small
  have hpu : L.p ≤ ε₃ * L.uSize := hps
  have hu1 : 1 / ε₃ ≤ L.uSize := by
    rw [div_le_iff₀ hε₃0, mul_comm]
    exact hp1.trans hpu
  have hu4 : (4 : ℝ) ≤ L.uSize := by
    refine le_trans ?_ hu1
    rw [le_div_iff₀ hε₃0]
    linarith
  have hlogu : 1 ≤ Real.log L.uSize := by
    rw [Real.le_log_iff_exp_le hu]
    exact Real.exp_one_lt_three.le.trans (by linarith)
  have hpinv : 1 / ε₃ ≤ L.p := by
    rw [div_le_iff₀ hε₃0, mul_comm]
    exact hlogu.trans h.adm.log_small
  have h16 : 16 * C ≤ L.p := by
    refine le_trans ?_ hpinv
    rw [le_div_iff₀ hε₃0]
    have := mul_le_mul_of_nonneg_left hε₃C (show 0 ≤ 16 * C by positivity)
    rw [mul_one_div_cancel (by positivity)] at this
    exact this
  have hsu : 1 / ε₃ ≤ Real.sqrt L.uSize := by
    refine Real.le_sqrt_of_sq_le ?_
    have h1 : (1 / ε₃) * (1 / ε₃) ≤ L.uSize := by
      have h2 : L.p / ε₃ ≤ L.uSize := by rw [div_le_iff₀ hε₃0, mul_comm]; exact hpu
      refine le_trans ?_ h2
      rw [mul_one_div]
      exact div_le_div_of_nonneg_right hpinv hε₃0.le
    rw [sq]
    exact h1
  have hsu0 : 0 < Real.sqrt L.uSize := Real.sqrt_pos.2 hu
  have hinvsu : 1 / Real.sqrt L.uSize ≤ ε₃ := by
    rw [div_le_iff₀ hsu0]
    rw [div_le_iff₀ hε₃0, mul_comm] at hsu
    exact hsu
  -- the deviation
  obtain ⟨-, -, hel⟩ := Leg.sizes hε₃0 L h.adm
  obtain ⟨hej0, -, hejp, -, -⟩ := hel j j le_rfl hjT
  have hdev : L.dev j ≤ 4 * L.p * ε₃ := by
    have h1 : Real.sqrt ((1 + L.el j) * L.p / L.uSize) ≤ 2 * L.p * (1 / Real.sqrt L.uSize) := by
      rw [show 2 * L.p * (1 / Real.sqrt L.uSize) = Real.sqrt ((2 * L.p) ^ 2 / L.uSize) by
        rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (by positivity)]
        ring]
      refine Real.sqrt_le_sqrt (div_le_div_of_nonneg_right ?_ hu.le)
      have h2 : (1 + L.el j) * L.p ≤ (2 * L.p) * L.p :=
        mul_le_mul_of_nonneg_right (by linarith) hp0.le
      have h3 : 0 ≤ L.p * L.p := mul_nonneg hp0.le hp0.le
      linear_combination h2 + 2 * h3
    have h2 : (1 + L.el j) / Real.sqrt L.uSize ≤ 2 * L.p * (1 / Real.sqrt L.uSize) := by
      rw [mul_one_div]
      exact div_le_div_of_nonneg_right (by linarith) hsu0.le
    have h3 := mul_le_mul_of_nonneg_left hinvsu (show 0 ≤ 4 * L.p by positivity)
    unfold Leg.dev
    linarith
  have hCp : C ≤ L.p / 8 := by linarith
  have hCb : C * (L.bi + L.bs) ≤ L.p / 8 := by
    have h1 := h.adm.bi_small.2
    have h2 := h.adm.bs_small.2
    have h3 : C * (L.bi + L.bs) ≤ C * (2 * (ε₃ * L.p)) :=
      mul_le_mul_of_nonneg_left (by linarith) hC.le
    have h4 := mul_le_mul_of_nonneg_left hε₃C (show 0 ≤ 16 * C by positivity)
    rw [mul_one_div_cancel (by positivity)] at h4
    have h5 := mul_le_mul_of_nonneg_right h4 hp0.le
    linear_combination h3 + h5 / 8
  have hCDd : CD * L.dev j ≤ L.p / 8 := by
    have h1 := mul_le_mul_of_nonneg_left hdev hCD.le
    have h2 := mul_le_mul_of_nonneg_left hε₃D (show 0 ≤ 32 * CD by positivity)
    rw [mul_one_div_cancel (by positivity)] at h2
    have h3 := mul_le_mul_of_nonneg_right h2 hp0.le
    linear_combination h1 + h3 / 8
  have hbound : C * (1 + L.bi + L.bs) + CD * L.dev j < L.p / 2 := by
    have e : C * (1 + L.bi + L.bs) = C + C * (L.bi + L.bs) := by ring
    linarith
  refine hbound.trans ?_
  have h1 := Real.exp_pos (L.p / 2)
  rw [Real.lt_log_iff_exp_lt (by linarith)]
  linarith

end AndersonEdge
