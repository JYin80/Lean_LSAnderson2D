module

public import AndersonEdge.Leg.Record
public import AndersonEdge.Leg.PrefixMax
public import AndersonEdge.Leg.Rates
public import AndersonEdge.Leg.Labels

/-!
# The changes of `log y`, the temporal guard and the windows

§15.3 [sub:continuation-3]: the exponential inequality for `log y` at the labels, its transfer to
all sites, the temporal guard (15.6) [eq:F1] with the smaller tolerance `C_D√(p/u)`, and the
comparison on windows.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Probe Anderson2D.Warm

noncomputable section

namespace AndersonEdge

/-! ### `log y` at one state -/

section State

variable {l : ℕ} [NeZero l]

/-- `log y_a` is smooth at a state of the root domain. -/
private theorem logy_smooth {H0 : Matrix (Site l) (Site l) ℂ} (hH : RealSym H0) {E γ : ℝ}
    (hγ : 0 < γ) {p : (Site l → ℝ) × ℝ} (hp : p ∈ rootDomain' H0 E γ) (a : Site l) :
    ContDiffAt ℝ 2 (fun p' => Real.log (rootField' H0 E γ p' a).im) p := by
  obtain ⟨ho, hs⟩ := (rootField_smooth' (l := l) E γ hγ).1 H0 hH
  have h1 : ContDiffAt ℝ 2 (fun p' => rootField' H0 E γ p' a) p :=
    (contDiffAt_pi.1 (hs.contDiffAt (ho.mem_nhds hp)) a).of_le
      (by exact WithTop.coe_le_coe.mpr le_top)
  have h2 : ContDiffAt ℝ 2 (fun p' => (rootField' H0 E γ p' a).im) p :=
    Complex.imCLM.contDiff.contDiffAt.comp p h1
  exact h2.log (i9_y_pos hH hγ hp a).ne'

/-- `(H₀, Z) ↦ log y_a(Z, s)` is Borel jointly in a real symmetric `H₀` and the potential. -/
private theorem logy_meas {E γ : ℝ} (hγ : 0 < γ) (s : ℝ) (a : Site l) :
    Measurable fun p : {H : Matrix (Site l) (Site l) ℂ // RealSym H} × (Site l → ℝ) =>
      Real.log (rootField' p.1.val E γ (p.2, s) a).im := by
  obtain ⟨-, hmeas, -⟩ := rootField_smooth' (l := l) E γ hγ
  have hrf := hmeas.comp (measurable_fst.prodMk (measurable_snd.prodMk measurable_const)
    (f := fun p : {H : Matrix (Site l) (Site l) ℂ // RealSym H} × (Site l → ℝ) => p.1)
    (g := fun p : {H : Matrix (Site l) (Site l) ℂ // RealSym H} × (Site l → ℝ) => (p.2, s)))
  have hν : Measurable fun p : {H : Matrix (Site l) (Site l) ℂ // RealSym H} × (Site l → ℝ) =>
      rootField' p.1.val E γ (p.2, s) a := hrf.eval
  exact (Complex.measurable_im.comp hν).log

end State

/-- §15.3 [sub:continuation-3]: the bracket `Cγ/β` of the gradient and the bound `C√γ` of the
generator of `log y_a` at a state of the guard, in real form. -/
private theorem logy_rates (q J A KV KI : ℝ) (hq : 0 ≤ q ∧ q < 1) (hJ : 1 ≤ J) (hA : 1 ≤ A) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (l : ℕ) [NeZero l] (H0 : Matrix (Site l) (Site l) ℂ) (E γ s : ℝ)
      (Z : Site l → ℝ) (a : Site l), RealSym H0 → 0 < γ → γ ≤ 1 → (Z, s) ∈ rootDomain' H0 E γ →
      RespGuard (stateData' H0 E γ (Z, s)) q J A KV KI 40 →
      ∑ y, (fderiv ℝ (fun Z' => Real.log (rootField' H0 E γ (Z', s) a).im) Z
          (Pi.single y 1)) ^ 2 ≤ C * γ / remVar γ s ∧
        |deriv (fun s' => Real.log (rootField' H0 E γ (Z, s') a).im) s + remVar γ s / 2 *
          laplacianAt (fun Z' => Real.log (rootField' H0 E γ (Z', s) a).im) Z| ≤
            C * Real.sqrt γ := by
  obtain ⟨C, hC, h⟩ := rates_logy q J A KV KI hq hJ hA
  refine ⟨max C 1, le_max_right _ _, fun l _ H0 E γ s Z a hH hγ hγ1 hp hg => ?_⟩
  obtain ⟨h1, h2⟩ := h l H0 E γ (Z, s) hH hγ hγ1 hp hg a
  have hβ : 0 < remVar γ s := mul_pos hγ (Real.exp_pos _)
  have hf := logy_smooth hH hγ hp a
  have hgZ : ContDiffAt ℝ 2 (fun Z' => Real.log (rootField' H0 E γ (Z', s) a).im) Z :=
    hf.comp Z (contDiff_id.prodMk contDiff_const).contDiffAt
  have hφ : DifferentiableAt ℝ (fun s' => Real.log (rootField' H0 E γ (Z, s') a).im) s :=
    (hf.differentiableAt (by norm_num)).comp s
      ((differentiable_const _).prodMk differentiable_id).differentiableAt
  set F := fun Z' => Real.log (rootField' H0 E γ (Z', s) a).im with hF
  have hd : ∀ v, fderiv ℝ (fun Z' => ((F Z' : ℝ) : ℂ)) Z v = ((fderiv ℝ F Z v : ℝ) : ℂ) :=
    fun v => by
      have h := (Complex.ofRealCLM.hasFDerivAt (x := F Z)).comp Z
        (hgZ.differentiableAt (by norm_num)).hasFDerivAt
      have e : (fun Z' => ((F Z' : ℝ) : ℂ)) = Complex.ofRealCLM ∘ F := rfl
      rw [e, h.fderiv]
      rfl
  have hi : ∀ m, iteratedFDeriv ℝ 2 (fun Z' => ((F Z' : ℝ) : ℂ)) Z m =
      ((iteratedFDeriv ℝ 2 F Z m : ℝ) : ℂ) := fun m => by
    have h := ContinuousLinearMap.iteratedFDeriv_comp_left Complex.ofRealCLM hgZ (i := 2) le_rfl
    have e : (fun Z' => ((F Z' : ℝ) : ℂ)) = Complex.ofRealCLM ∘ F := rfl
    rw [e, h]
    rfl
  constructor
  · have e : ∑ j, ‖noiseCoef γ (fun p' => ((Real.log (rootField' H0 E γ p' a).im : ℝ) : ℂ))
        (Z, s) j‖ ^ 2 = (∑ y, (fderiv ℝ F Z (Pi.single y 1)) ^ 2) * remVar γ s := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      unfold noiseCoef
      rw [hd, norm_mul, Complex.norm_real, Complex.norm_real, mul_pow, Real.norm_eq_abs,
        Real.norm_eq_abs, sq_abs, sq_abs, Real.sq_sqrt hβ.le, mul_comm]
    rw [e] at h1
    rw [le_div_iff₀ hβ]
    exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hγ.le)
  · have e : gen γ (fun p' => ((Real.log (rootField' H0 E γ p' a).im : ℝ) : ℂ)) (Z, s) =
        ((deriv (fun s' => Real.log (rootField' H0 E γ (Z, s') a).im) s + remVar γ s / 2 *
          laplacianAt F Z : ℝ) : ℂ) := by
      unfold gen laplacianAt
      rw [(hφ.hasDerivAt.ofReal_comp).deriv]
      push_cast
      refine congrArg _ (congrArg _ (Finset.sum_congr rfl fun j _ => ?_))
      convert hi _
    rw [e, Complex.norm_real, Real.norm_eq_abs] at h2
    exact h2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _))

/-! ### The frozen run: earlier nodes, restart, measurability -/

section Run

variable {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- Alive at `j`: alive at every earlier node. -/
private theorem logy_alive (r : Run l n Ωs) (ω : GridSpace (Site l) n Ωs) {i j : ℕ} (hij : i ≤ j)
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
/-- The run started anew at the node `k₀ + m` from its value there is the run. -/
private theorem logy_restart (r : Run l n Ωs) (ω : GridSpace (Site l) n Ωs) (m : ℕ)
    (h : (r.st ω m).1 = true) (j : ℕ) :
    frozenSeq r.g r.γ (r.guard ω) r.x (r.k₀ + m) (fun ω' => (r.st ω' m).2) ω j =
      r.st ω (m + j) := by
  classical
  induction j with
  | zero => exact Prod.ext h.symm rfl
  | succ j ih =>
    have e1 : r.st ω (m + (j + 1)) =
        if (r.st ω (m + j)).1 = true ∧ (r.st ω (m + j)).2 ∈ r.guard ω (r.k₀ + (m + j)) ∧
            ∀ y, |drawAt ω (r.k₀ + (m + j)) y| ≤ r.x then
          (true, (r.st ω (m + j)).2 + Real.sqrt (r.g.stepVarN r.γ (r.k₀ + (m + j))) •
            drawAt ω (r.k₀ + (m + j)))
        else (false, (r.st ω (m + j)).2) := rfl
    rw [e1, ← ih, ← Nat.add_assoc]
    rfl

omit [NeZero l] in
/-- The draw of step `k` is measurable for the past at node `k + 1`. -/
private theorem logy_drawAt (k : ℕ) :
    Measurable[gridPast (k + 1)] (fun ω : GridSpace (Site l) n Ωs => drawAt ω k) := by
  let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast (k + 1)
  by_cases h : k < n
  · simp only [drawAt, dite_eq_left h]
    exact Measurable.of_comap_le
      (le_sup_of_le_right (le_iSup₂_of_le (⟨k, h⟩ : Fin n) (Nat.lt_succ_self k) le_rfl))
  · simp only [drawAt, dite_eq_right h]
    exact measurable_const

/-- The state of the run at the relative index `m` and its alive event are measurable at the node
`k₀ + m`. -/
private theorem logy_st (r : Run l n Ωs) (hγ : 0 < r.γ) (hbase : r.BaseOK)
    (hz : Measurable[gridPast r.k₀] r.z₀) (m : ℕ) :
    Measurable[gridPast (r.k₀ + m)] (fun ω => (r.st ω m).2) ∧
      MeasurableSet[gridPast (r.k₀ + m)] {ω | (r.st ω m).1 = true} := by
  classical
  induction m with
  | zero => exact ⟨hz, @MeasurableSet.const _ (gridPast (r.k₀ + 0)) (true = true)⟩
  | succ m ih =>
    have hle : gridPast (ι := Site l) (n := n) (Ωs := Ωs) (r.k₀ + m) ≤
        gridPast (r.k₀ + (m + 1)) := gridPast_mono (Nat.le_succ _)
    let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast (r.k₀ + (m + 1))
    have hZ : Measurable (fun ω => (r.st ω m).2) := ih.1.mono hle le_rfl
    have hdraw : Measurable (fun ω : GridSpace (Site l) n Ωs => drawAt ω (r.k₀ + m)) :=
      logy_drawAt (r.k₀ + m)
    have hH : Measurable fun ω =>
        (⟨r.H0 ω, hbase.2 ω⟩ : {H : Matrix (Site l) (Site l) ℂ // RealSym H}) :=
      (hbase.1.mono (gridPast_mono (by omega)) le_rfl).subtype_mk
    have hbox : MeasurableSet
        {ω : GridSpace (Site l) n Ωs | ∀ y, |drawAt ω (r.k₀ + m) y| ≤ r.x} := by
      rw [Set.ofPred_forall]
      exact MeasurableSet.iInter fun y =>
        measurableSet_le (continuous_abs.measurable.comp ((measurable_pi_apply y).comp hdraw))
          measurable_const
    have hgd : MeasurableSet {ω | (r.st ω m).2 ∈ r.guard ω (r.k₀ + m)} :=
      (hH.prodMk hZ) (stopRun_guard_measurable (l := l) r.E r.γ hγ r.gp.q r.gp.J r.gp.Ac r.gp.KV
        r.gp.K40 ((l : ℝ) ^ 2) 40 r.g (r.k₀ + m))
    have hstep : MeasurableSet {ω | (r.st ω m).1 = true ∧ (r.st ω m).2 ∈ r.guard ω (r.k₀ + m) ∧
        ∀ y, |drawAt ω (r.k₀ + m) y| ≤ r.x} :=
      (hle _ ih.2).inter (hgd.inter hbox)
    have hval : (fun ω => (r.st ω (m + 1)).2) = fun ω =>
        if (r.st ω m).1 = true ∧ (r.st ω m).2 ∈ r.guard ω (r.k₀ + m) ∧
            ∀ y, |drawAt ω (r.k₀ + m) y| ≤ r.x then
          (r.st ω m).2 + Real.sqrt (r.g.stepVarN r.γ (r.k₀ + m)) • drawAt ω (r.k₀ + m)
        else (r.st ω m).2 := by
      funext ω
      exact apply_ite Prod.snd _ _ _
    have halive : {ω | (r.st ω (m + 1)).1 = true} =
        {ω | (r.st ω m).1 = true ∧ (r.st ω m).2 ∈ r.guard ω (r.k₀ + m) ∧
          ∀ y, |drawAt ω (r.k₀ + m) y| ≤ r.x} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Run.st, frozenSeq]
      split_ifs with h
      · exact iff_of_true rfl h
      · exact iff_of_false (by simp) h
    refine ⟨?_, halive ▸ hstep⟩
    rw [hval]
    exact Measurable.ite hstep
      (hZ.add (hdraw.const_smul (Real.sqrt (r.g.stepVarN r.γ (r.k₀ + m))))) hZ

/-! ### One label on one prefix -/

/-- The arithmetic of the grid parameters: with `K = N^{A_F}` and `δ = N^{−(2A_F+10)}`, the
truncation term of the bracket is at most `γ`, and the second exponent is at least `N/128`. -/
private theorem logy_arith {N AF d x γ : ℝ} (hN : 4 ≤ N) (hdN : d ≤ N)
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
  constructor
  · have e : d * (N ^ AF) ^ 2 * x ^ 2 * γ ^ 2 * N ^ (-(2 * AF + 10)) =
        d * x ^ 2 * γ ^ 2 * ((N ^ AF) ^ 2 * N ^ (-(2 * AF + 10))) := by ring
    rw [e, hKδ]
    have h5 : d * x ^ 2 ≤ N * N := mul_le_mul hdN hxN (sq_nonneg _) hN0.le
    have h6 : N * N * (1 / N ^ 10) ≤ 1 := by
      rw [mul_one_div, div_le_one (by positivity), ← sq]
      exact pow_le_pow_right₀ (by linarith) (by norm_num)
    calc d * x ^ 2 * γ ^ 2 * (1 / N ^ 10) = (d * x ^ 2) * (1 / N ^ 10) * γ ^ 2 := by ring
      _ ≤ (N * N) * (1 / N ^ 10) * γ := mul_le_mul (mul_le_mul_of_nonneg_right h5
          (by positivity)) hγ2 (sq_nonneg _) (by positivity)
      _ ≤ 1 * γ := mul_le_mul_of_nonneg_right h6 hγ.le
      _ = γ := one_mul _
  · have hx4 : x ^ 4 ≤ N ^ 2 := by
      have := pow_le_pow_left₀ (sq_nonneg x) hxN 2
      rw [← pow_mul] at this
      exact this
    have hη2 : (Real.sqrt γ / N ^ 4) ^ 2 = γ / N ^ 8 := by
      rw [div_pow, Real.sq_sqrt hγ.le]
      ring
    have hKx4 : (N ^ AF) ^ 2 * x ^ 4 * γ ^ 2 * N ^ (-(2 * AF + 10)) ≤ γ / N ^ 8 := by
      have e : (N ^ AF) ^ 2 * x ^ 4 * γ ^ 2 * N ^ (-(2 * AF + 10)) =
          x ^ 4 * γ ^ 2 * ((N ^ AF) ^ 2 * N ^ (-(2 * AF + 10))) := by ring
      rw [e, hKδ]
      calc x ^ 4 * γ ^ 2 * (1 / N ^ 10) ≤ N ^ 2 * γ * (1 / N ^ 10) :=
            mul_le_mul_of_nonneg_right (mul_le_mul hx4 hγ2 (sq_nonneg _) (by positivity))
              (by positivity)
        _ = γ / N ^ 8 := by field_simp
    have h0 : 0 ≤ (N ^ AF) ^ 2 * x ^ 4 * γ ^ 2 * N ^ (-(2 * AF + 10)) := by positivity
    have h8 : 0 < γ / N ^ 8 := by positivity
    rw [hη2, div_le_div_iff₀ (by norm_num) (by nlinarith), div_pow, Real.sq_sqrt hγ.le]
    have h1 : N * (2 * (2 * (γ / N ^ 8) + 2 * (γ / N ^ 8))) ≤ 8 * γ := by
      have : N * (2 * (2 * (γ / N ^ 8) + 2 * (γ / N ^ 8))) = 8 * γ / N ^ 7 := by
        field_simp
        ring
      rw [this, div_le_iff₀ (by positivity)]
      exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by linarith))
    have h3 : N * (2 * (2 * (N ^ AF) ^ 2 * x ^ 4 * γ ^ 2 * N ^ (-(2 * AF + 10)) +
        2 * (γ / N ^ 8))) ≤ N * (2 * (2 * (γ / N ^ 8) + 2 * (γ / N ^ 8))) :=
      mul_le_mul_of_nonneg_left (by linarith) hN0.le
    linarith

/-- §15.3 [sub:continuation-3], one label `a` on the prefix of length `T` from the node `k₀ + m`:
outside an event of conditional probability `2e^{−κp} + 2e^{−N/128}`, `log y_a` changes by at most
`4√(κC)√(Tpγ) + (C + 1)T√γ` at every alive node of the prefix. -/
private theorem logy_prefix (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)]
    (r : Run l n Ωs) {C Ng N0 AF D κ p T : ℝ} (hsz : GridSizes l r.γ r.g Ng r.x N0 AF D)
    (hN4 : 4 ≤ Ng) (hAF : 0 ≤ AF) (hbase : r.BaseOK) (htime : gridTime r.g n ≤ pVol l)
    (hz : Measurable[gridPast r.k₀] r.z₀) (hC : 1 ≤ C) (a : Site l)
    (hrate : ∀ ω k, ∀ Z ∈ r.guard ω k,
      ∑ y, (fderiv ℝ (fun Z' => Real.log (rootField' (r.H0 ω) r.E r.γ (Z', gridTime r.g k) a).im)
          Z (Pi.single y 1)) ^ 2 ≤ C * r.γ / remVar r.γ (gridTime r.g k) ∧
        |deriv (fun s' => Real.log (rootField' (r.H0 ω) r.E r.γ (Z, s') a).im) (gridTime r.g k) +
          remVar r.γ (gridTime r.g k) / 2 * laplacianAt
            (fun Z' => Real.log (rootField' (r.H0 ω) r.E r.γ (Z', gridTime r.g k) a).im) Z| ≤
          C * Real.sqrt r.γ)
    (hcap : r.DerivCap Ng AF fun H s Z => Real.log (rootField' H r.E r.γ (Z, s) a).im)
    (A : Set (GridSpace (Site l) n Ωs)) (hA : MeasurableSet[gridPast r.k₀] A) {m : ℕ}
    (hm : r.k₀ + m ≤ n) (hκ : 0 < κ) (hp : 0 < p) (hT : 1 ≤ T) :
    ∃ S : Set (GridSpace (Site l) n Ωs),
      (gridMeasure P).real (A ∩ S) ≤
        (2 * Real.exp (-(κ * p)) + 2 * Real.exp (-(Ng / 128))) * (gridMeasure P).real A ∧
      ∀ ω ∉ S, ∀ j, m ≤ j → r.k₀ + j ≤ n → r.t j ≤ r.t m + T → (r.st ω j).1 = true →
        |Real.log ((r.dat ω j).y a) - Real.log ((r.dat ω m).y a)| ≤
          4 * Real.sqrt (κ * C) * Real.sqrt (T * p * r.γ) + (C + 1) * T * Real.sqrt r.γ := by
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
  obtain ⟨har1, har2⟩ := logy_arith (AF := AF) (d := (Fintype.card (Site l) : ℝ)) hN4
    (by rw [hcard]; exact hlN) hxN hγ hγ1
  have hspan : gridTime r.g n - gridTime r.g (r.k₀ + m) ≤
      1 + Real.log (Fintype.card (Site l) : ℝ) := by
    rw [hcard]
    exact i9_logV r.g _ htime
  have herr := prefix_error r.g hN4 hAF hγ hγ1 hd1 (by rw [hcard]; exact hlN)
    (by rw [hcard]; exact hγl) hx hxN hcapx hmesh hspan hm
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
  -- the parameters of the maximal inequality
  let θ : GridSpace (Site l) n Ωs → {H : Matrix (Site l) (Site l) ℂ // RealSym H} :=
    fun ω => ⟨r.H0 ω, hbase.2 ω⟩
  have hθ : Measurable[gridPast (r.k₀ + m)] θ :=
    (hbase.1.mono (gridPast_mono (Nat.le_add_right _ _)) le_rfl).subtype_mk
  let G : {H : Matrix (Site l) (Site l) ℂ // RealSym H} → ℕ → Set (Site l → ℝ) :=
    fun t k => respGuardSet' t.val r.E r.γ r.gp.q r.gp.J r.gp.Ac r.gp.KV r.gp.K40 ((l : ℝ) ^ 2) 40
      r.g k
  obtain ⟨hst, hal⟩ := logy_st r hγ hbase hz m
  have hAm : MeasurableSet[gridPast (r.k₀ + m)] (A ∩ {ω | (r.st ω m).1 = true}) :=
    MeasurableSet.inter (gridPast_mono (Nat.le_add_right _ _) _ hA) hal
  obtain ⟨S, hS, hgood⟩ := prefix_max P r.g hγ G
    (fun k => stopRun_guard_measurable r.E r.γ hγ _ _ _ _ _ _ _ r.g k) (fun _ _ => Set.univ) hx hm
    θ hθ (fun ω => (r.st ω m).2) hst
    (fun t k Z => Real.log (rootField' t.val r.E r.γ (Z, gridTime r.g k) a).im)
    (fun k => logy_meas hγ _ a) (K := Ng ^ AF) (δ := Ng ^ (-(2 * AF + 10)))
    (Dr := C * Real.sqrt r.γ) (Ed := 3 * (Fintype.card (Site l) : ℝ) * Ng ^ AF) (Bg := C * r.γ)
    (r := Real.sqrt (16 * κ * p * T * (C * r.γ))) (rA := Real.sqrt r.γ / 4)
    (σ := Real.sqrt (8 * T * (C * r.γ))) (η := Real.sqrt r.γ / Ng ^ 4) (T := T)
    hK0 hmesh hδ1 (by positivity) hBg0.le (by positivity) (Real.sqrt_pos.2 (by positivity))
    (by positivity) (Real.sqrt_pos.2 (by positivity)) (by positivity) hT0.le
    (by
      rw [hσ2]
      have h6 : C * r.γ ≤ C * r.γ * T := le_mul_of_one_le_right hBg0.le hT
      linarith)
    _ hAm (fun ω k Z hZ => (hcap ω k Z hZ).1)
    (fun ω k Z hZ _ => prefix_drift r.g hγ hγ1 hmesh hδ1 hK0 k
      (fun s Z' => Real.log (rootField' (r.H0 ω) r.E r.γ (Z', s) a).im) Z
      (((hcap ω k Z hZ).1 Z (Metric.mem_closedBall_self (mul_nonneg (Real.sqrt_nonneg _)
        (by linarith)))).2 2 (by simp)) (hcap ω k Z hZ).2.1 (hcap ω k Z hZ).2.2
      (hrate ω k Z hZ).2)
    (fun ω k Z hZ _ => by
      convert (hrate ω (k + 1) Z hZ).1)
  refine ⟨{ω | (r.st ω m).1 = true} ∩ S, ?_, fun ω hω j hmj hj htj halive => ?_⟩
  · rw [← Set.inter_assoc]
    refine hS.trans (mul_le_mul ?_ (measureReal_mono Set.inter_subset_left (measure_ne_top _ _))
      measureReal_nonneg (by positivity))
    have e : -Real.sqrt (16 * κ * p * T * (C * r.γ)) ^ 2 /
        (2 * Real.sqrt (8 * T * (C * r.γ)) ^ 2) = -(κ * p) := by
      rw [hr2, hσ2]
      field_simp
      ring
    rw [e]
    refine add_le_add le_rfl (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) zero_le_two)
    rw [neg_div]
    exact neg_le_neg har2
  · have hm1 := logy_alive r ω hmj halive
    have hωS : ω ∉ S := fun h => hω ⟨hm1, h⟩
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hmj
    have hR := logy_restart r ω m hm1
    have h := hgood ω hωS i (by omega) (by rw [Nat.add_assoc]; exact htj)
      ((congrArg Prod.fst (hR i)).trans halive) fun _ _ => trivial
    have e1 : (frozenSeq r.g r.γ (G (θ ω)) r.x (r.k₀ + m) (fun ω' => (r.st ω' m).2) ω i).2 =
        (r.st ω (m + i)).2 := congrArg Prod.snd (hR i)
    rw [e1, Nat.add_assoc] at h
    refine le_trans h ?_
    have e2 : Real.sqrt (16 * κ * p * T * (C * r.γ)) =
        4 * Real.sqrt (κ * C) * Real.sqrt (T * p * r.γ) := by
      rw [show 16 * κ * p * T * (C * r.γ) = 4 ^ 2 * ((κ * C) * (T * p * r.γ)) by ring,
        Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num),
        Real.sqrt_mul (by positivity)]
      ring
    rw [e2]
    have h7 : Real.sqrt r.γ ≤ T * Real.sqrt r.γ := le_mul_of_one_le_left hsγ.le hT
    linarith

end Run

/-! ### All labels, all starts and all lengths -/

/-- The first index at which a level `m` is reached. -/
private theorem logy_first (f : ℕ → ℝ) (J : ℕ) (m : ℝ) :
    ∃ r ≤ J, ∀ i ≤ J, m ≤ f i → r ≤ i ∧ m ≤ f r := by
  classical
  by_cases h : ∃ i, i ≤ J ∧ m ≤ f i
  · exact ⟨Nat.find h, (Nat.find_spec h).1, fun i hi hm =>
      ⟨Nat.find_min' h ⟨hi, hm⟩, (Nat.find_spec h).2⟩⟩
  · exact ⟨0, Nat.zero_le _, fun i hi hm => absurd ⟨i, hi, hm⟩ h⟩

/-- The changes on two prefixes with a common start, of lengths `1` and `T ≤ 2(1 + t)`, give the
bound of the change between two nodes at distance `t`. -/
private theorem logy_two_prefixes {K C T t p γ a b c : ℝ} (hK : 0 ≤ K) (hC : 0 ≤ C) (ht : 0 ≤ t)
    (hp : 0 ≤ p) (hγ : 0 < γ) (hT : T ≤ 2 * (1 + t))
    (h1 : |a - c| ≤ K * Real.sqrt (1 * p * γ) + C * 1 * Real.sqrt γ)
    (h2 : |b - c| ≤ K * Real.sqrt (T * p * γ) + C * T * Real.sqrt γ) :
    |b - a| ≤ (3 * K + 3 * C) *
      (Real.sqrt ((1 + t) * p / (1 / γ)) + (1 + t) / Real.sqrt (1 / γ)) := by
  have hs := Real.sqrt_nonneg γ
  have hS := Real.sqrt_nonneg ((1 + t) * p * γ)
  have e : Real.sqrt ((1 + t) * p / (1 / γ)) + (1 + t) / Real.sqrt (1 / γ) =
      Real.sqrt ((1 + t) * p * γ) + (1 + t) * Real.sqrt γ := by
    rw [div_div_eq_mul_div, div_one, one_div, Real.sqrt_inv, div_inv_eq_mul]
  have hpγ : 0 ≤ p * γ := mul_nonneg hp hγ.le
  have h3 : Real.sqrt (1 * p * γ) ≤ Real.sqrt ((1 + t) * p * γ) :=
    Real.sqrt_le_sqrt (by nlinarith)
  have h4 : Real.sqrt (T * p * γ) ≤ 2 * Real.sqrt ((1 + t) * p * γ) := by
    rw [show (2 : ℝ) = Real.sqrt (2 ^ 2) from (Real.sqrt_sq (by norm_num)).symm,
      ← Real.sqrt_mul (by norm_num)]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have h5 := mul_le_mul_of_nonneg_left h3 hK
  have h6 := mul_le_mul_of_nonneg_left h4 hK
  have h7 : C * T * Real.sqrt γ ≤ C * (2 * (1 + t)) * Real.sqrt γ :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hT hC) hs
  have h8 : 0 ≤ C * t * Real.sqrt γ := by positivity
  have h9 : 0 ≤ K * ((1 + t) * Real.sqrt γ) := by positivity
  have h10 : 0 ≤ C * Real.sqrt ((1 + t) * p * γ) := by positivity
  have h11 : |b - a| ≤ |b - c| + |a - c| := by
    rw [show b - a = (b - c) - (a - c) by ring]
    exact abs_sub _ _
  rw [e]
  nlinarith

/-- §15.3 [sub:continuation-3] at the labels: between any two nodes up to the stop, `log y` changes
by at most `C_D(√((1 + n)p/u) + (1 + n)/√u)`, `n` the elapsed time between them. -/
theorem leg_logy_labels (c : LegLow) (hc : c.Ok) (gp : GuardPar)
    (hgp : 0 < gp.q ∧ gp.q < 1 ∧ 1 ≤ gp.J ∧ 1 ≤ gp.Ac) (η D : ℝ) (hD : 0 < D) :
    ∃ CD : ℝ, 0 < CD ∧ LegFails c gp η D (fun _ _ _ _ _ _ _ => True) fun _ _ _ _ _ L ω j =>
      ∃ i ≤ j, ∃ x, CD * (Real.sqrt ((1 + (L.t j - L.t i)) * L.p / L.uSize) +
          (1 + (L.t j - L.t i)) / Real.sqrt L.uSize) <
        |Real.log ((L.dat ω j).y (L.lab x)) - Real.log ((L.dat ω i).y (L.lab x))| := by
  classical
  obtain ⟨hq0, hq1, hJ1, hA1⟩ := hgp
  obtain ⟨C, hC, hrate⟩ := logy_rates gp.q gp.J gp.Ac gp.KV gp.K40 ⟨hq0.le, hq1⟩ hJ1 hA1
  have hCl := hc.lab
  obtain ⟨κ, hκdef⟩ : ∃ κ, κ = D + (c.Clab + 1) + 5 := ⟨_, rfl⟩
  have hκ : 0 < κ := by rw [hκdef]; linarith
  obtain ⟨K, hKdef⟩ : ∃ K, K = 4 * Real.sqrt (κ * C) := ⟨_, rfl⟩
  have hK : 0 ≤ K := by rw [hKdef]; positivity
  refine ⟨3 * K + 3 * (C + 1), by linarith, 1, one_pos, ?_⟩
  obtain ⟨cr, hcr, a₀, a₂, Cr, hst⟩ := derivCaps_state' gp.q ⟨hq0.le, hq1⟩ c.aH
  obtain ⟨AF1, H1⟩ := flow_derivCap gp c.aH cr a₀ a₂ Cr hcr
  obtain ⟨N2, hN2⟩ := prefix_union (D := D) (Cc := c.Clab + 1) hD (by linarith)
  refine ⟨max AF1 0, fun AF hAF => ?_⟩
  obtain ⟨N1, H1⟩ := H1 AF ((le_max_left _ _).trans hAF)
  refine ⟨max N1 (max N2 4), ?_⟩
  intro l _ n Ωs _ P _ L τ h _
  have hsz := h.adm.grid
  have hgpe := h.gp_eq
  obtain ⟨hγ, hγ1, hγl, hN0, hlN, hmesh, hx, hcapx, hxN⟩ := id hsz
  have hp1 := h.adm.one_le_p
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne l)
  have hV1 : (1 : ℝ) ≤ (l : ℝ) ^ 2 := one_le_pow₀ hl1
  have hN4 : 4 ≤ L.Ng := (le_max_right _ _).trans ((le_max_right _ _).trans hN0)
  have hpN : Real.exp (L.p - 1) ≤ L.Ng := by
    refine le_trans ?_ hlN
    rw [← Real.le_log_iff_exp_le (by linarith)]
    have := h.adm.p_le
    unfold pVol at this
    linarith
  have hcap : ∀ a, L.DerivCap L.Ng AF
      fun H s Z => Real.log (rootField' H L.E L.γ (Z, s) a).im := fun a =>
    H1 l n Ωs L.toRun L.Ng D _
      ⟨hγ, hγ1, hγl, (le_max_left _ _).trans hN0, hlN, hmesh, hx, hcapx, hxN⟩ hgpe h.adm.norm
      h.adm.time fun H0 s Z hB hs0 hs hcp =>
        (hst l H0 L.E L.γ ((l : ℝ) ^ 2) s Z hB h.adm.energy hγ hγ1 hV1 hγl le_rfl hs0 hs hcp a a).1
  have hrate' : ∀ a ω k, ∀ Z ∈ L.guard ω k, _ := fun a ω k Z hZ => by
    obtain ⟨hZ1, hZ2, -⟩ := hZ
    rw [hgpe] at hZ2
    exact hrate l (L.H0 ω) L.E L.γ (gridTime L.g k) Z a (h.adm.base.2 ω) hγ hγ1 hZ1 hZ2
  obtain ⟨Np, hNp⟩ : ∃ Np, Np = ⌊L.p⌋₊ + 1 := ⟨_, rfl⟩
  choose r hrJ hr using fun m : ℕ => logy_first L.el L.nT m
  have htest : ∀ (a : Site l) (m N : ℕ), _ := fun a m N =>
    logy_prefix P L.toRun hsz hN4 ((le_max_right _ _).trans hAF) h.adm.base h.adm.time h.adm.meas_z
      hC a (hrate' a) (hcap a) L.A h.adm.meas_A
      ((Nat.add_le_add_left (hrJ m) _).trans h.adm.nodes) hκ (by linarith : 0 < L.p)
      (by have : (0 : ℝ) ≤ N := Nat.cast_nonneg N
          linarith : 1 ≤ (N : ℝ) + 1)
  choose S hS hgood using htest
  have : IsProbabilityMeasure (stdGauss (Site l)) := by unfold stdGauss; infer_instance
  have : IsProbabilityMeasure (gridMeasure (ι := Site l) P) := by
    unfold gridMeasure; infer_instance
  have hsub : L.A ∩ (L.Hev ∩ {ω | ∃ j ≤ τ ω, (L.st ω j).1 = true ∧ ∃ i ≤ j, ∃ x,
      (3 * K + 3 * (C + 1)) * (Real.sqrt ((1 + (L.t j - L.t i)) * L.p / L.uSize) +
          (1 + (L.t j - L.t i)) / Real.sqrt L.uSize) <
        |Real.log ((L.dat ω j).y (L.lab x)) - Real.log ((L.dat ω i).y (L.lab x))|}) ⊆
      ⋃ a ∈ Finset.univ.image L.lab, ⋃ m ∈ Finset.range Np, ⋃ N ∈ Finset.range Np,
        L.A ∩ S a m N := by
    rintro ω ⟨hωA, -, j, hjτ, halive, i, hij, x, hfail⟩
    by_contra hc
    have hout : ∀ m < Np, ∀ N < Np, ω ∉ S (L.lab x) m N := fun m hm N hN hmem => hc
      (Set.mem_iUnion₂.2 ⟨L.lab x, Finset.mem_image_of_mem _ (Finset.mem_univ _),
        Set.mem_iUnion₂.2 ⟨m, Finset.mem_range.2 hm, Set.mem_iUnion₂.2
          ⟨N, Finset.mem_range.2 hN, hωA, hmem⟩⟩⟩)
    have hjT : j ≤ L.nT := hjτ.trans (h.le_nT ω)
    obtain ⟨-, -, hel⟩ := Leg.sizes one_pos L h.adm
    obtain ⟨hi0, hij', hjp, -, -⟩ := hel i j hij hjT
    have hkn : ∀ k ≤ j, L.k₀ + k ≤ n := fun k hk =>
      (Nat.add_le_add_left (hk.trans hjT) _).trans h.adm.nodes
    -- the start of the prefix
    obtain ⟨m, hm⟩ : ∃ m, m = ⌊L.el i⌋₊ := ⟨_, rfl⟩
    have hm1 : (m : ℝ) ≤ L.el i := by rw [hm]; exact Nat.floor_le hi0
    have hm2 : L.el i < (m : ℝ) + 1 := by rw [hm]; exact Nat.lt_floor_add_one _
    have hmNp : m < Np := by
      rw [hNp, hm]
      exact Nat.lt_succ_of_le (Nat.floor_le_floor (hij'.trans hjp))
    obtain ⟨hri, hrm⟩ := hr m i (hij.trans hjT) hm1
    obtain ⟨hr0, hrj', -⟩ := hel (r m) j (hri.trans hij) hjT
    -- the length of the prefix
    obtain ⟨N, hN⟩ : ∃ N, N = ⌊L.el j - L.el (r m)⌋₊ := ⟨_, rfl⟩
    have hN1 : (N : ℝ) ≤ L.el j - L.el (r m) := by
      rw [hN]; exact Nat.floor_le (by linarith)
    have hN2 : L.el j - L.el (r m) < (N : ℝ) + 1 := by rw [hN]; exact Nat.lt_floor_add_one _
    have hNNp : N < Np := by
      rw [hNp, hN]
      exact Nat.lt_succ_of_le (Nat.floor_le_floor (by linarith))
    have hel' : ∀ k, L.el k = L.t k - L.t 0 := fun k => rfl
    simp only [hel'] at hm1 hm2 hrm hN1 hN2 hij'
    have h1 := hgood (L.lab x) m 0 ω (hout m hmNp 0 (by omega)) i hri (hkn i hij)
      (by push_cast; linarith) (logy_alive L.toRun ω hij halive)
    have h2 := hgood (L.lab x) m N ω (hout m hmNp N hNNp) j (hri.trans hij) (hkn j le_rfl)
      (by linarith) halive
    rw [← hKdef] at h1 h2
    rw [Nat.cast_zero, zero_add] at h1
    have h3 := logy_two_prefixes hK (by linarith) (t := L.t j - L.t i) (by linarith)
      (by linarith) hγ (by linarith) h1 h2
    exact absurd (hfail.trans_le h3) (lt_irrefl _)
  -- the measure
  unfold CondFailP
  rw [← ofReal_measureReal (measure_ne_top _ _), ← ofReal_measureReal (s := L.A)
    (measure_ne_top _ _), ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = gridMeasure (ι := Site l) P := ⟨_, rfl⟩
  rw [← hμ] at hS ⊢
  have : IsProbabilityMeasure μ := by rw [hμ]; infer_instance
  obtain ⟨e, he⟩ : ∃ e, e = 2 * Real.exp (-(κ * L.p)) + 2 * Real.exp (-(L.Ng / 128)) := ⟨_, rfl⟩
  rw [← he] at hS
  have he0 : 0 ≤ e := by rw [he]; positivity
  have hμA : 0 ≤ μ.real L.A := measureReal_nonneg
  have hO : ((Finset.univ.image L.lab).card : ℝ) * (Np : ℝ) ≤
      Real.exp ((c.Clab + 1) * L.p) := by
    rw [show (c.Clab + 1) * L.p = c.Clab * L.p + L.p by ring, Real.exp_add]
    refine mul_le_mul h.adm.labels ?_ (Nat.cast_nonneg _) (Real.exp_pos _).le
    rw [hNp]
    push_cast
    linarith [Nat.floor_le (by linarith : (0 : ℝ) ≤ L.p), Real.add_one_le_exp L.p]
  have hun := hN2 L.Ng L.p _ (L.Ng / 128)
    ((le_max_left _ _).trans ((le_max_right _ _).trans hN0)) hp1 hpN (by positivity) hO le_rfl
  rw [← hκdef, ← he, ← hNp] at hun
  calc μ.real _ ≤ μ.real (⋃ a ∈ Finset.univ.image L.lab, ⋃ m ∈ Finset.range Np,
        ⋃ N ∈ Finset.range Np, L.A ∩ S a m N) := measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ ∑ a ∈ Finset.univ.image L.lab, ∑ m ∈ Finset.range Np, ∑ N ∈ Finset.range Np,
          μ.real (L.A ∩ S a m N) :=
        (measureReal_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun a _ =>
          (measureReal_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun m _ =>
            measureReal_biUnion_finset_le _ _))
    _ ≤ ∑ _a ∈ Finset.univ.image L.lab, ∑ _m ∈ Finset.range Np, ∑ _N ∈ Finset.range Np,
          e * μ.real L.A :=
        Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun m _ => Finset.sum_le_sum fun N _ =>
          hS a m N
    _ = ((Finset.univ.image L.lab).card : ℝ) * (Np : ℝ) * (Np : ℝ) * e * μ.real L.A := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        ring
    _ ≤ Real.exp (-(D * L.p)) * μ.real L.A := by
        refine mul_le_mul_of_nonneg_right (le_trans ?_ hun) hμA
        have : 0 ≤ ((Finset.univ.image L.lab).card : ℝ) * (Np : ℝ) * (Np : ℝ) * e := by positivity
        linarith

/-! ### From the labels to all sites -/

/-- The hypotheses of an estimate are monotone in the smallness `ε`. -/
private theorem logy_run_mono {c : LegLow} {gp : GuardPar} {η ε ε' N0 AF D : ℝ} {l : ℕ} [NeZero l]
    {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)] {L : Leg l n Ωs}
    {τ : GridSpace (Site l) n Ωs → ℕ} (hε : ε ≤ ε') (h : LegRun c gp η ε N0 AF D L τ) :
    LegRun c gp η ε' N0 AF D L τ := by
  have hu : 0 ≤ L.uSize := (one_div_pos.2 h.adm.grid.1).le
  have hp : 0 ≤ L.p := zero_le_one.trans h.adm.one_le_p
  have h1 := mul_le_mul_of_nonneg_right hε hp
  exact { h with adm := { h.adm with
    p_small := h.adm.p_small.trans (mul_le_mul_of_nonneg_right hε hu)
    log_small := h.adm.log_small.trans h1
    bi_small := ⟨h.adm.bi_small.1, h.adm.bi_small.2.trans h1⟩
    bs_small := ⟨h.adm.bs_small.1, h.adm.bs_small.2.trans h1⟩
    ei_small := ⟨h.adm.ei_small.1, h.adm.ei_small.2.trans hε⟩ } }

/-- One estimate from another: at the smallness `ε₀`, at an alive node `j ≤ τ` with positive roots
and the comparison (15.2) [eq:labels] at every node `i ≤ j`, the first violation implies the
second. -/
private theorem logy_transfer {c : LegLow} {gp : GuardPar} (hq : 0 ≤ gp.q ∧ gp.q < 1) {η D : ℝ}
    {bad bad' : ∀ (l : ℕ) [NeZero l] (n : ℕ) (Ωs : Fin (n + 1) → Type)
      [∀ k, MeasurableSpace (Ωs k)] (_ : Leg l n Ωs) (_ : GridSpace (Site l) n Ωs) (_ : ℕ), Prop}
    (h : LegFails c gp η D (fun _ _ _ _ _ _ _ => True) bad') {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (himp : ∀ (l : ℕ) [NeZero l] (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (L : Leg l n Ωs) (N0 AF : ℝ), L.Adm c ε₀ N0 AF D → ∀ ω j,
      (∀ i ≤ j, (∀ a, 0 < (L.dat ω i).y a) ∧ LabelCmp (L.dat ω i) L.lab L.p L.bs c.low) →
      bad l n Ωs L ω j → bad' l n Ωs L ω j) :
    LegFails c gp η D (fun _ _ _ _ _ _ _ => True) bad := by
  obtain ⟨ε, hε, AF0, H⟩ := h
  obtain ⟨AF1, HR⟩ := i9_rootDom gp hq.2 hq.1 c.aH
  refine ⟨min ε ε₀, lt_min hε hε₀, max AF0 AF1, fun AF hAF => ?_⟩
  obtain ⟨N0, H⟩ := H AF ((le_max_left _ _).trans hAF)
  obtain ⟨N1, HR⟩ := HR AF ((le_max_right _ _).trans hAF)
  refine ⟨max N0 N1, fun l _ n Ωs _ P _ L τ hrun _ => ?_⟩
  obtain ⟨hγ, hγ1, hγl, hN0, hlN, hmesh, hx, hcapx, hxN⟩ := id hrun.adm.grid
  have hrun' : LegRun c gp η ε N0 AF D L τ :=
    logy_run_mono (min_le_left _ _) { hrun with adm := { hrun.adm with
      grid := ⟨hγ, hγ1, hγl, (le_max_left _ _).trans hN0, hlN, hmesh, hx, hcapx, hxN⟩ } }
  refine (measure_mono ?_).trans (H l n Ωs P L τ hrun' trivial)
  rintro ω ⟨hωA, hωH, j, hjτ, halive, hbad⟩
  refine ⟨hωA, hωH, j, hjτ, halive,
    himp l n Ωs L _ AF (logy_run_mono (min_le_right _ _) hrun).adm ω j (fun i hi => ?_) hbad⟩
  have hai := logy_alive L.toRun ω hi halive
  have hroot := HR l n Ωs L.toRun L.Ng D L.A
    ⟨hγ, hγ1, hγl, (le_max_right _ _).trans hN0, hlN, hmesh, hx, hcapx, hxN⟩ hrun.adm.energy
    hrun.gp_eq hrun.adm.norm (chain_time_nonneg _ _) hrun.adm.time hrun.low.root ω hωA i hai
  exact ⟨i9_y_pos (hrun.adm.base.2 ω) hγ hroot,
    hrun.cmp ω ⟨hωA, hωH⟩ i (hi.trans hjτ) hai hroot⟩

/-- The size of the state at every node is the size of the interval. -/
private theorem logy_dat_m {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type}
    [∀ k, MeasurableSpace (Ωs k)] (L : Leg l n Ωs) (ω : GridSpace (Site l) n Ωs) (j : ℕ) :
    (L.dat ω j).m = L.uSize := by
  simp only [Run.dat, stateData', Leg.uSize]

/-- The mass at a node is `(γe^{−s}/u)y_a²`. -/
private theorem logy_dat_mass {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type}
    [∀ k, MeasurableSpace (Ωs k)] (L : Leg l n Ωs) (ω : GridSpace (Site l) n Ωs) (j : ℕ)
    (a : Site l) :
    (L.dat ω j).mass a = remVar L.γ (L.t j) / (1 / L.γ) * (L.dat ω j).y a ^ 2 := by
  simp only [RespData.mass, RespData.h, Run.dat, stateData']

/-- §15.3 [sub:continuation-3] at all sites: between any two nodes up to the stop, `log y` changes
by at most `C_D(√((1 + n)p/u) + (1 + n)/√u)`. -/
private theorem logy_sites (c : LegLow) (hc : c.Ok) (gp : GuardPar)
    (hgp : 0 < gp.q ∧ gp.q < 1 ∧ 1 ≤ gp.J ∧ 1 ≤ gp.Ac) (η D : ℝ) (hD : 0 < D) :
    ∃ CD : ℝ, 0 < CD ∧ LegFails c gp η D (fun _ _ _ _ _ _ _ => True) fun _ _ _ _ _ L ω j =>
      ∃ i ≤ j, ∃ x, CD * (Real.sqrt ((1 + (L.t j - L.t i)) * L.p / L.uSize) +
          (1 + (L.t j - L.t i)) / Real.sqrt L.uSize) <
        |Real.log ((L.dat ω j).y x) - Real.log ((L.dat ω i).y x)| := by
  obtain ⟨CD, hCD, h⟩ := leg_logy_labels c hc gp hgp η D hD
  refine ⟨CD + 2, by linarith, logy_transfer ⟨hgp.1.le, hgp.2.1⟩ h one_pos ?_⟩
  rintro l _ n Ωs _ L N0 AF hadm ω j hnode ⟨i, hij, x, hbad⟩
  refine ⟨i, hij, ?_⟩
  by_contra hc'
  push Not at hc'
  have h1 := labels_logy (by rw [logy_dat_m, logy_dat_m]) (hnode i hij).2 (hnode j le_rfl).2 hc' x
  rw [logy_dat_m] at h1
  have hp := hadm.one_le_p
  have hu : 0 < L.uSize := one_div_pos.2 hadm.grid.1
  have ht : 0 ≤ L.t j - L.t i := sub_nonneg.2 (chain_time_mono L.g (Nat.add_le_add_left hij _))
  have h2 : Real.sqrt (L.p / L.uSize) ≤ Real.sqrt ((1 + (L.t j - L.t i)) * L.p / L.uSize) :=
    Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (by nlinarith) hu.le)
  have h3 : 2 * L.p⁻¹ * Real.sqrt (L.p / L.uSize) ≤ 2 * Real.sqrt (L.p / L.uSize) :=
    mul_le_mul_of_nonneg_right (by linarith [inv_le_one_of_one_le₀ hp]) (Real.sqrt_nonneg _)
  have h4 : 0 ≤ (1 + (L.t j - L.t i)) / Real.sqrt L.uSize := by positivity
  linarith

/-- §15.3 [sub:continuation-3]: the change of `log y` from the entrance, at every site. -/
theorem leg_logy (c : LegLow) (hc : c.Ok) (gp : GuardPar)
    (hgp : 0 < gp.q ∧ gp.q < 1 ∧ 1 ≤ gp.J ∧ 1 ≤ gp.Ac) (η D : ℝ) (hD : 0 < D) :
    ∃ CD : ℝ, 0 < CD ∧ LegFails c gp η D (fun _ _ _ _ _ _ _ => True) fun _ _ _ _ _ L ω j =>
      ∃ x, CD * L.dev j < |Real.log ((L.dat ω j).y x) - Real.log ((L.dat ω 0).y x)| := by
  obtain ⟨CD, hCD, h⟩ := logy_sites c hc gp hgp η D hD
  refine ⟨CD, hCD, logy_transfer ⟨hgp.1.le, hgp.2.1⟩ h one_pos ?_⟩
  rintro l _ n Ωs _ L N0 AF - ω j - ⟨x, hbad⟩
  exact ⟨0, Nat.zero_le _, x, hbad⟩

/-! ### The temporal guard and the windows -/

/-- The bracket of the change of `log y` is at most `2√(p/u)(1 + t)`. -/
private theorem logy_bracket {t p u : ℝ} (ht : 0 ≤ t) (hp : 1 ≤ p) (hu : 0 < u) :
    Real.sqrt ((1 + t) * p / u) + (1 + t) / Real.sqrt u ≤ 2 * Real.sqrt (p / u) * (1 + t) := by
  have h1 : Real.sqrt ((1 + t) * p / u) ≤ (1 + t) * Real.sqrt (p / u) := by
    rw [mul_div_assoc, Real.sqrt_mul (by linarith)]
    refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
    exact Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
  have h2 : (1 + t) / Real.sqrt u ≤ (1 + t) * Real.sqrt (p / u) := by
    rw [div_eq_mul_inv, ← Real.sqrt_inv, inv_eq_one_div]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hp hu.le))
      (by linarith)
  linarith

/-- (15.6) [eq:F1] with the tolerance `C_D√(p/u)`, against every earlier node, at every site. -/
theorem leg_pair (c : LegLow) (hc : c.Ok) (gp : GuardPar)
    (hgp : 0 < gp.q ∧ gp.q < 1 ∧ 1 ≤ gp.J ∧ 1 ≤ gp.Ac) (η D : ℝ) (hD : 0 < D) :
    ∃ CD : ℝ, 0 < CD ∧ LegFails c gp η D (fun _ _ _ _ _ _ _ => True) fun _ _ _ _ _ L ω j =>
      ¬ ∀ i ≤ j, MassPair (L.dat ω i) (L.dat ω j) (L.t i) (L.t j)
        (CD * Real.sqrt (L.p / L.uSize)) := by
  obtain ⟨CD, hCD, h⟩ := logy_sites c hc gp hgp η D hD
  refine ⟨4 * CD, by linarith, logy_transfer ⟨hgp.1.le, hgp.2.1⟩ h one_pos ?_⟩
  intro l _ n Ωs _ L N0 AF hadm ω j hnode hbad
  by_contra hc'
  push Not at hc'
  refine hbad fun i hij a => ?_
  have hγ := hadm.grid.1
  have hu : 0 < L.uSize := one_div_pos.2 hγ
  have ht : 0 ≤ L.t j - L.t i := sub_nonneg.2 (chain_time_mono L.g (Nat.add_le_add_left hij _))
  have hyi := (hnode i hij).1 a
  have hyj := (hnode j le_rfl).1 a
  have hβ : ∀ s, 0 < remVar L.γ s := fun s => mul_pos hγ (Real.exp_pos _)
  have e : Real.log ((L.dat ω j).mass a / (L.dat ω i).mass a) + (L.t j - L.t i) =
      2 * (Real.log ((L.dat ω j).y a) - Real.log ((L.dat ω i).y a)) := by
    rw [logy_dat_mass, logy_dat_mass, Real.log_div
      (mul_pos (div_pos (hβ _) (by positivity)) (pow_pos hyj 2)).ne'
      (mul_pos (div_pos (hβ _) (by positivity)) (pow_pos hyi 2)).ne',
      Real.log_mul (div_pos (hβ _) (by positivity)).ne' (pow_pos hyj 2).ne',
      Real.log_mul (div_pos (hβ _) (by positivity)).ne' (pow_pos hyi 2).ne',
      Real.log_div (hβ _).ne' (by positivity), Real.log_div (hβ _).ne' (by positivity),
      Real.log_pow, Real.log_pow]
    unfold remVar
    rw [Real.log_mul hγ.ne' (Real.exp_pos _).ne', Real.log_mul hγ.ne' (Real.exp_pos _).ne',
      Real.log_exp, Real.log_exp]
    push_cast
    ring
  rw [e, abs_mul, abs_two]
  have h1 := (hc' i hij a).trans
    (mul_le_mul_of_nonneg_left (logy_bracket ht hadm.one_le_p hu) hCD.le)
  linarith

/-- §15.5 [sub:continuation-5]: `1/2 ≤ y_x(s)/y_x(a) ≤ 2` on windows of length `D₁`, for every
`D₁`. -/
theorem leg_window (c : LegLow) (hc : c.Ok) (gp : GuardPar)
    (hgp : 0 < gp.q ∧ gp.q < 1 ∧ 1 ≤ gp.J ∧ 1 ≤ gp.Ac) (η D D₁ : ℝ) (hD : 0 < D) :
    LegFails c gp η D (fun _ _ _ _ _ _ _ => True) fun _ _ _ _ _ L ω j =>
      ∃ i ≤ j, L.t j - L.t i ≤ D₁ ∧ ∃ x, ¬ (1 / 2 ≤ (L.dat ω j).y x / (L.dat ω i).y x ∧
        (L.dat ω j).y x / (L.dat ω i).y x ≤ 2) := by
  obtain ⟨CD, hCD, h⟩ := logy_sites c hc gp hgp η D hD
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  obtain ⟨w, hw⟩ : ∃ w, w = Real.log 2 / (2 * CD * (1 + max D₁ 0)) := ⟨_, rfl⟩
  have hD0 : 0 ≤ max D₁ 0 := le_max_right _ _
  have hw0 : 0 < w := by rw [hw]; positivity
  refine logy_transfer ⟨hgp.1.le, hgp.2.1⟩ h (pow_pos hw0 2) ?_
  rintro l _ n Ωs _ L N0 AF hadm ω j hnode ⟨i, hij, hwin, x, hbad⟩
  by_contra hc'
  push Not at hc'
  refine hbad ?_
  have hu : 0 < L.uSize := one_div_pos.2 hadm.grid.1
  have ht : 0 ≤ L.t j - L.t i := sub_nonneg.2 (chain_time_mono L.g (Nat.add_le_add_left hij _))
  have hyi := (hnode i hij).1 x
  have hyj := (hnode j le_rfl).1 x
  have h1 := (hc' i hij x).trans
    (mul_le_mul_of_nonneg_left (logy_bracket ht hadm.one_le_p hu) hCD.le)
  have h2 : Real.sqrt (L.p / L.uSize) ≤ w := by
    rw [Real.sqrt_le_left hw0.le, div_le_iff₀ hu]
    exact hadm.p_small
  have h3 : CD * (2 * Real.sqrt (L.p / L.uSize) * (1 + (L.t j - L.t i))) ≤ Real.log 2 := by
    calc CD * (2 * Real.sqrt (L.p / L.uSize) * (1 + (L.t j - L.t i))) ≤
          CD * (2 * w * (1 + max D₁ 0)) := by
          have := hwin.trans (le_max_left D₁ 0)
          gcongr
      _ = Real.log 2 := by
          rw [hw]
          field_simp
  rw [← Real.log_div hyj.ne' hyi.ne'] at h1
  obtain ⟨h4, h5⟩ := abs_le.1 (h1.trans h3)
  have hq : 0 < (L.dat ω j).y x / (L.dat ω i).y x := div_pos hyj hyi
  constructor
  · rw [← Real.log_le_log_iff (by norm_num) hq, one_div, Real.log_inv]
    exact h4
  · exact (Real.log_le_log_iff hq two_pos).1 h5

end AndersonEdge
