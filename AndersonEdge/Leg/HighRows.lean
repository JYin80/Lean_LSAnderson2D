module

public import AndersonEdge.Leg.Record
public import AndersonEdge.Leg.Labels

/-!
# The high rows

§15.5 [sub:continuation-5]: the singleton probes at the labels and the improvement of the test
`δ^{4k}J_{2k} ≤ 4` of (15.5) [eq:F37].
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Probe Anderson2D.Warm

noncomputable section

namespace AndersonEdge

/-! ### Measurability of the weighted Markov bound -/

section Meas

variable {l : ℕ} [NeZero l]

section State

variable {α : Type*} [MeasurableSpace α]

/-- A predicate closed in a separable variable and measurable at each value of it stays
measurable under the universal quantifier. -/
private theorem hr_forall {X : Type*} [TopologicalSpace X]
    [TopologicalSpace.SeparableSpace X] {P : α → X → Prop} (hc : ∀ a, IsClosed {x | P a x})
    (hm : ∀ x, Measurable fun a => P a x) : Measurable fun a => ∀ x, P a x := by
  obtain ⟨s, hs, hd⟩ := TopologicalSpace.exists_countable_dense X
  have hset : {a | ∀ x, P a x} = ⋂ x ∈ s, {a | P a x} := by
    ext a
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    refine ⟨fun h x _ => h x, fun h x => ?_⟩
    have hcl : closure s ⊆ {x | P a x} := (hc a).closure_subset_iff.2 fun y hy => h y hy
    exact hcl (hd.closure_eq ▸ Set.mem_univ x)
  rw [← measurableSet_setOfPred, hset]
  exact MeasurableSet.biInter hs fun x _ => measurableSet_setOfPred.2 (hm x)

/-- `x ↦ Sx` is continuous. -/
private theorem hr_mulVec_cont (S : Matrix (Site l) (Site l) ℂ) {X : Type*} [TopologicalSpace X]
    {f : X → Site l → ℂ} (hf : Continuous f) : Continuous fun x => S *ᵥ f x :=
  continuous_const.matrix_mulVec hf

/-- Each coordinate of `S(a)x` is measurable in `a` for a measurable matrix `S`. -/
private theorem hr_mulVec_meas {S : α → Matrix (Site l) (Site l) ℂ} (hS : Measurable S)
    (v : Site l → ℂ) (y : Site l) : Measurable fun a => (S a *ᵥ v) y := by
  simp only [Matrix.mulVec, dotProduct]
  have := fun z => hS.eval_matrix (i := y) (j := z)
  fun_prop

variable {D : α → RespData l}

/-- The masses `c_x` of a measurable state are measurable. -/
private theorem hr_meas_mass (hD : Measurable (fun a => (D a).m) ∧
      Measurable (fun a => (D a).β) ∧ Measurable (fun a => (D a).G) ∧
      Measurable (fun a => (D a).ν)) (x : Site l) :
    Measurable fun a => (D a).mass x := by
  obtain ⟨hm, hβ, hG, hν⟩ := hD
  simp only [RespData.mass, RespData.h, RespData.y]
  fun_prop

/-- The matrix `C` of a measurable state is measurable. -/
private theorem hr_meas_C (hD : Measurable (fun a => (D a).m) ∧
      Measurable (fun a => (D a).β) ∧ Measurable (fun a => (D a).G) ∧
      Measurable (fun a => (D a).ν)) :
    Measurable fun a => (D a).C := by
  obtain ⟨hm, hβ, hG, hν⟩ := hD
  refine Measurable.of_eval_matrix _ fun x z => ?_
  simp only [RespData.C, RespData.y, Matrix.of_apply]
  have := hG.eval_matrix (i := x) (j := z)
  fun_prop

/-- The scaled distances `ρ_xz` of a measurable state are measurable. -/
private theorem hr_meas_rho (hD : Measurable (fun a => (D a).m) ∧
      Measurable (fun a => (D a).β) ∧ Measurable (fun a => (D a).G) ∧
      Measurable (fun a => (D a).ν)) (x z : Site l) :
    Measurable fun a => (D a).rho x z := by
  obtain ⟨hm, hβ, -, -⟩ := hD
  simp only [RespData.rho, RespData.h]
  fun_prop

/-- The kernel `P` of a measurable state is measurable. -/
private theorem hr_meas_P (hD : Measurable (fun a => (D a).m) ∧
      Measurable (fun a => (D a).β) ∧ Measurable (fun a => (D a).G) ∧
      Measurable (fun a => (D a).ν)) (x z : Site l) :
    Measurable fun a => (D a).P x z := by
  have hC := (hr_meas_C hD).eval_matrix (i := x) (j := z)
  have hx := hr_meas_mass hD x
  have hz := hr_meas_mass hD z
  obtain ⟨hm, -, -, -⟩ := hD
  simp only [RespData.P, RespData.D]
  fun_prop

/-- The bound of a measurable matrix in `L²(c)` is measurable. -/
private theorem hr_meas_l2c {c : α → Site l → ℝ} (hc : ∀ y, Measurable fun a => c a y)
    {M : α → Matrix (Site l) (Site l) ℂ} (hM : Measurable M) (t : ℝ) :
    Measurable fun a => L2cLe (c a) (M a) t := by
  unfold L2cLe
  refine hr_forall (fun a => isClosed_le ?_ ?_) fun x => ?_
  · have := hr_mulVec_cont (M a) (continuous_id (X := Site l → ℂ))
    fun_prop
  · fun_prop
  · have := hr_mulVec_meas hM x
    fun_prop

end State

omit [NeZero l] in
/-- The draw of step `k` is measurable for the past at node `k + 1`. -/
private theorem hr_drawAt {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]
    (k : ℕ) : Measurable[gridPast (k + 1)] (fun ω : GridSpace (Site l) n Ωs => drawAt ω k) := by
  let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast (k + 1)
  by_cases h : k < n
  · simp only [drawAt, dite_eq_left h]
    exact Measurable.of_comap_le
      (le_sup_of_le_right (le_iSup₂_of_le (⟨k, h⟩ : Fin n) (Nat.lt_succ_self k) le_rfl))
  · simp only [drawAt, dite_eq_right h]
    exact measurable_const

/-- The frozen run is adapted: the state at relative index `m` and its alive event are measurable at
node `k₀ + m`. -/
private theorem hr_st {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]
    (r : Run l n Ωs)
    (hguard : ∀ k, MeasurableSet {q : {H : Matrix (Site l) (Site l) ℂ // RealSym H} ×
      (Site l → ℝ) | q.2 ∈ respGuardSet' q.1.val r.E r.γ r.gp.q r.gp.J r.gp.Ac r.gp.KV r.gp.K40
        ((l : ℝ) ^ 2) 40 r.g k})
    (hbase : r.BaseOK) (hz : Measurable[gridPast r.k₀] r.z₀) (m : ℕ) :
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
      hr_drawAt (r.k₀ + m)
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
      (hH.prodMk hZ) (hguard (r.k₀ + m))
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

/-- The condition `‖((d_mρ)^mP)‖_{L²(c)} ≤ η` at a node of the run is measurable for the past at
that node. -/
private theorem hr_eta_meas {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]
    (r : Run l n Ωs) (hγ : 0 < r.γ) (hbase : r.BaseOK) (hz : Measurable[gridPast r.k₀] r.z₀)
    (sc : Schedule) (η : ℕ → ℝ) (j : ℕ) :
    MeasurableSet[gridPast (r.k₀ + j)] {ω | ¬ EtaBound sc (r.dat ω j) (r.t j) η} := by
  obtain ⟨-, hroot, hG⟩ := rootField_smooth' (l := l) r.E r.γ hγ
  have hguard := stopRun_guard_measurable (l := l) r.E r.γ hγ r.gp.q r.gp.J r.gp.Ac r.gp.KV
    r.gp.K40 ((l : ℝ) ^ 2) 40 r.g
  have hZ := (hr_st r hguard hbase hz j).1
  let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast (r.k₀ + j)
  have hH : Measurable fun ω =>
      (⟨r.H0 ω, hbase.2 ω⟩ : {H : Matrix (Site l) (Site l) ℂ // RealSym H}) :=
    (hbase.1.mono (gridPast_mono (by omega)) le_rfl).subtype_mk
  have hq : Measurable fun ω => ((⟨r.H0 ω, hbase.2 ω⟩ :
      {H : Matrix (Site l) (Site l) ℂ // RealSym H}), ((r.st ω j).2, r.t j)) :=
    hH.prodMk (hZ.prodMk measurable_const)
  have hD : Measurable (fun ω => (r.dat ω j).m) ∧ Measurable (fun ω => (r.dat ω j).β) ∧
      Measurable (fun ω => (r.dat ω j).G) ∧ Measurable (fun ω => (r.dat ω j).ν) := by
    have h1 := hG.comp hq
    have h2 := hroot.comp hq
    have h3 : Measurable fun _ : GridSpace (Site l) n Ωs => 1 / r.γ := measurable_const
    have h4 : Measurable fun _ : GridSpace (Site l) n Ωs => remVar r.γ (r.t j) :=
      measurable_const
    exact ⟨h3, h4, h1, h2⟩
  have h : Measurable fun ω => EtaBound sc (r.dat ω j) (r.t j) η := by
    unfold EtaBound
    refine Measurable.forall fun m => Measurable.forall fun _ =>
      hr_meas_l2c (hr_meas_mass hD) (Measurable.of_eval_matrix _ fun x z => ?_) _
    have h1 := hr_meas_rho hD x z
    have h2 := hr_meas_P hD x z
    simp only [Matrix.of_apply]
    fun_prop
  exact measurableSet_setOfPred.2 h.not

end Meas

/-! ### Singleton probes at one state -/

/-- Node times increase. -/
private theorem hr_time_mono {n : ℕ} (g : GridNodes n) {a b : ℕ} (h : a ≤ b) :
    gridTime g a ≤ gridTime g b :=
  g.strictMono.monotone (Fin.mk_le_mk.2 (min_le_min_right n h))

/-- `H₀ + diag Z` is Hermitian for a real symmetric `H₀`. -/
private theorem hr_herm {l : ℕ} [NeZero l] {H0 : Matrix (Site l) (Site l) ℂ} (hH : RealSym H0)
    (Z : Site l → ℝ) : (respHam' H0 Z).IsHermitian :=
  hH.1.add (isHermitian_diagonal_of_self_adjoint _ (funext fun x => Complex.conj_ofReal (Z x)))

/-- `H₀ + diag Z` has real entries for a real symmetric `H₀`. -/
private theorem hr_real {l : ℕ} [NeZero l] {H0 : Matrix (Site l) (Site l) ℂ} (hH : RealSym H0)
    (Z : Site l → ℝ) : ∀ x z, (respHam' H0 Z x z).im = 0 := by
  intro x z
  rw [respHam', Matrix.add_apply, Complex.add_im]
  have h2 : (diagonal (fun x => ((Z x : ℝ) : ℂ)) x z).im = 0 := by
    by_cases h : x = z
    · subst h
      simp
    · simp [diagonal_apply_ne _ h]
  rw [hH.2 x z, h2, add_zero]

/-- At a point of the root domain of `H₀ + diag Z` with `H₀` real symmetric and `γ > 0`: `y > 0`,
`‖C‖ ≤ 1`, `∑_b P_ab = 1`, and `D` is symmetric. -/
private theorem hr_state_root {l : ℕ} [NeZero l] {H0 : Matrix (Site l) (Site l) ℂ}
    (hH : RealSym H0) {E γ : ℝ} (hγ : 0 < γ) {p : (Site l → ℝ) × ℝ}
    (hp : p ∈ rootDomain' H0 E γ) :
    (∀ a, 0 < (stateData' H0 E γ p).y a) ∧ OpNormLe (stateData' H0 E γ p).C 1 ∧
      (∀ a, ∑ b, (stateData' H0 E γ p).P a b = 1) ∧
      ∀ a b, (stateData' H0 E γ p).D a b = (stateData' H0 E γ p).D b a := by
  obtain ⟨ν, q, hν⟩ := hp
  obtain ⟨-, hrf⟩ := rootField_eq' hH hν hγ
  have hm : 0 < (stateData' H0 E γ p).m := by
    change (0 : ℝ) < 1 / γ
    positivity
  have hβ : 0 < (stateData' H0 E γ p).β := by
    change 0 < remVar γ p.2
    unfold remVar
    positivity
  have hpos : IsPositiveRoot (respHam' H0 p.1) E (stateData' H0 E γ p).β
      (stateData' H0 E γ p).ν := by
    change IsPositiveRoot (respHam' H0 p.1) E (remVar γ p.2) (rootField' H0 E γ p)
    rw [hrf]
    exact hν.1
  have hgap : AnalyticGap (analyticQ (stateData' H0 E γ p).G (stateData' H0 E γ p).β) q := by
    change AnalyticGap (analyticQ (fieldPencil (respHam' H0 p.1) E (remVar γ p.2)
      (rootField' H0 E γ p))⁻¹ (remVar γ p.2)) q
    rw [hrf]
    exact hν.2.2.2
  obtain ⟨hCT, -, -, hop, -, hsum, -⟩ := resp_markov (hr_herm hH p.1) (hr_real hH p.1)
    (stateData' H0 E γ p) hm hβ hpos rfl ⟨hν.2.1, hν.2.2.1⟩ hgap
  refine ⟨fun a => hpos.2.2 a, hop, fun a => hsum a, fun a b => ?_⟩
  have e : (stateData' H0 E γ p).C a b = (stateData' H0 E γ p).C b a := by
    have := congrFun (congrFun hCT b) a
    rwa [Matrix.transpose_apply] at this
  simp only [RespData.D]
  rw [e]
  ring

/-- At a state of `H₀ + diag Z` with `γ > 0`: `h = (γe^{−s/2})²`. -/
private theorem hr_h_eq {l : ℕ} [NeZero l] (H0 : Matrix (Site l) (Site l) ℂ) (E γ : ℝ)
    (hγ : 0 < γ) (p : (Site l → ℝ) × ℝ) :
    (stateData' H0 E γ p).h = (γ * Real.exp (-p.2 / 2)) ^ 2 := by
  change remVar γ p.2 / (1 / γ) = _
  unfold remVar
  rw [mul_pow, sq (Real.exp _), ← Real.exp_add]
  field_simp
  ring_nf

/-- The torus distance is symmetric. -/
private theorem hr_torusDist_comm {l : ℕ} (a b : Site l) : torusDist a b = torusDist b a := by
  simp only [torusDist, cyclicDist, min_comm (a.1 - b.1).val, min_comm (a.2 - b.2).val]

/-- `ρ_{x{b}} = ρ_{bx}`. -/
private theorem hr_rhoSet_single {l : ℕ} [NeZero l] (d : RespData l) (b x : Site l) :
    rhoSet d {b} x = d.rho b x := by
  unfold rhoSet
  rw [dite_eq_left (Finset.singleton_nonempty b), Finset.inf'_singleton]
  unfold RespData.rho
  rw [hr_torusDist_comm]

/-- The outputs of the input `e_b`: `|z_x|² = |ẑ_x|² = uy_bP_bx` at a state with `u, h, y > 0` and
`D` symmetric. -/
private theorem hr_out_sq {l : ℕ} [NeZero l] (d : RespData l) (hm : 0 < d.m) (hh : 0 < d.h)
    (hy : ∀ a, 0 < d.y a) (hDs : ∀ a b, d.D a b = d.D b a) (o : Bool) (b x : Site l) :
    ‖probeOut o d (Pi.single b 1) x‖ ^ 2 = d.m * d.y b * d.P b x := by
  classical
  have hβ : d.β = d.h * d.m := by
    unfold RespData.h
    field_simp
  have hβ0 : 0 < d.β := by rw [hβ]; positivity
  have hCn : ∀ a a', ‖d.C a a'‖ = d.β * Real.sqrt (d.y a) * ‖d.G a a'‖ * Real.sqrt (d.y a') :=
    fun a a' => by
      simp only [RespData.C, of_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hβ0, abs_of_nonneg (Real.sqrt_nonneg _)]
  have hsq : ∀ a : Site l, (Real.sqrt (d.y a)) ^ 2 = d.y a := fun a => Real.sq_sqrt (hy a).le
  have hDbx : d.P b x = d.mass x * (d.β ^ 2 * d.y b * d.y x * ‖d.G b x‖ ^ 2) /
      (d.m * d.mass b * d.mass x) := by
    unfold RespData.P RespData.D
    rw [hCn, mul_pow, mul_pow, mul_pow, hsq b, hsq x]
    ring
  have hDxb : d.P b x = d.mass x * (d.β ^ 2 * d.y x * d.y b * ‖d.G x b‖ ^ 2) /
      (d.m * d.mass x * d.mass b) := by
    unfold RespData.P
    rw [hDs b x]
    unfold RespData.D
    rw [hCn, mul_pow, mul_pow, mul_pow, hsq b, hsq x]
    ring
  have hyb := hy b
  have hyx := hy x
  have hsqx : Real.sqrt (d.h * d.y x) ^ 2 = d.h * d.y x := Real.sq_sqrt (by positivity)
  cases o
  · change ‖((d.m * Real.sqrt (d.h * d.y x) : ℝ) : ℂ) * (d.Gᴴ *ᵥ Pi.single b 1) x‖ ^ 2 = _
    rw [mulVec_single_one, norm_mul, Complex.norm_real, Real.norm_eq_abs, col_apply,
      conjTranspose_apply, norm_star, mul_pow, sq_abs, mul_pow, hsqx, hDbx, hβ]
    unfold RespData.mass
    field_simp
  · change ‖((d.m * Real.sqrt (d.h * d.y x) : ℝ) : ℂ) * (d.G *ᵥ Pi.single b 1) x‖ ^ 2 = _
    rw [mulVec_single_one, norm_mul, Complex.norm_real, Real.norm_eq_abs, col_apply,
      mul_pow, sq_abs, mul_pow, hsqx, hDxb, hβ]
    unfold RespData.mass
    field_simp

/-- If `|z_x|² = KP_bx` with `K > 0` and `∑_x P_bx = 1`, then `F_v(z)/R² = ∑_x v_x⁴c_xD_bx²`. -/
private theorem hr_ratio_single {l : ℕ} [NeZero l] (d : RespData l) (hc : ∀ a, 0 < d.mass a)
    (b : Site l) (hP : ∑ x, d.P b x = 1) (z : Site l → ℂ) (K : ℝ) (hK : 0 < K)
    (hz : ∀ x, ‖z x‖ ^ 2 = K * d.P b x) (v : Site l → ℝ) :
    probeF d v z / sqSum z ^ 2 = ∑ x, v x ^ 4 * d.mass x * d.D b x ^ 2 := by
  have hR : sqSum z = K := by
    unfold sqSum
    simp_rw [hz]
    rw [← Finset.mul_sum, hP, mul_one]
  rw [hR]
  unfold probeF
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun x _ => ?_
  have h4 : ‖z x‖ ^ 4 = (‖z x‖ ^ 2) ^ 2 := by ring
  rw [h4, hz]
  unfold RespData.P
  have := hc x
  field_simp

/-- The row `∑_x c_xρ_{bx}^{2k}D_{bx}²` is at most `J_k`. -/
private theorem hr_row_le_Jk {l : ℕ} [NeZero l] (d : RespData l) (k : ℕ) (b : Site l) :
    ∑ x, d.mass x * d.rho b x ^ (2 * k) * d.D b x ^ 2 ≤ d.J k :=
  le_ciSup (f := fun a => ∑ x, d.mass x * d.rho a x ^ (2 * k) * d.D a x ^ 2)
    (Set.finite_range _).bddAbove b

/-- The rows of `J_k` are nonnegative at nonnegative masses. -/
private theorem hr_row_nonneg {l : ℕ} [NeZero l] (d : RespData l) (hc : ∀ a, 0 ≤ d.mass a)
    (k : ℕ) (b : Site l) : 0 ≤ ∑ x, d.mass x * d.rho b x ^ (2 * k) * d.D b x ^ 2 :=
  Finset.sum_nonneg fun x _ => mul_nonneg (mul_nonneg (hc x) (pow_nonneg
    (mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)) _)) (sq_nonneg _)

/-- The ratio of order `m` of a singleton probe at `b` is `(wα)^{4m}` times row `b` of `J_{2m}`. -/
private theorem hr_ratioYm_single {l : ℕ} [NeZero l] (d : RespData l) (hd : highClosure_pos d)
    (o : Bool) (b : Site l) (α w : ℝ) (m : ℕ) :
    ratioYm d α w m {b} (probeOut o d (Pi.single b 1)) =
      (w * α) ^ (4 * m) * ∑ x, d.mass x * d.rho b x ^ (2 * (2 * m)) * d.D b x ^ 2 := by
  obtain ⟨hm, hh, hy, hP, hDs⟩ := hd
  have hc : ∀ a, 0 < d.mass a := fun a => mul_pos hh (pow_pos (hy a) 2)
  unfold ratioYm
  rw [hr_ratio_single d hc b (hP b) _ (d.m * d.y b) (mul_pos hm (hy b))
    (hr_out_sq d hm hh hy hDs o b), Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [hr_rhoSet_single]
  ring

/-- The low ratio of a singleton probe at `0 ≤ α ≤ 1` is at most `(J₀ + J₆₀)/H`. -/
private theorem hr_ratioY0_single {l : ℕ} [NeZero l] (d : RespData l) (hd : highClosure_pos d)
    (o : Bool) (b : Site l) (H α : ℝ) (hH : 0 < H) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    ratioY0 d H α {b} (probeOut o d (Pi.single b 1)) ≤ (d.J 0 + d.J 60) / H := by
  have hd' := hd
  obtain ⟨hm, hh, hy, hP, hDs⟩ := hd
  have hc : ∀ a, 0 < d.mass a := fun a => mul_pos hh (pow_pos (hy a) 2)
  have hK : 0 < d.m * d.y b := mul_pos hm (hy b)
  have hz := hr_out_sq d hm hh hy hDs o b
  have hR : 0 < sqSum (probeOut o d (Pi.single b 1)) := by
    unfold sqSum
    simp_rw [hz]
    rw [← Finset.mul_sum, hP b, mul_one]
    exact hK
  have e : ratioY0 d H α {b} (probeOut o d (Pi.single b 1)) =
      (probeF d (fun _ => 1) (probeOut o d (Pi.single b 1)) /
          sqSum (probeOut o d (Pi.single b 1)) ^ 2 +
        probeF d (fun x => (α * rhoSet d {b} x) ^ 30) (probeOut o d (Pi.single b 1)) /
          sqSum (probeOut o d (Pi.single b 1)) ^ 2) / H := by
    unfold ratioY0
    field_simp
  rw [e, hr_ratio_single d hc b (hP b) _ _ hK hz, hr_ratio_single d hc b (hP b) _ _ hK hz]
  apply div_le_div_of_nonneg_right _ hH.le
  apply add_le_add
  · refine le_trans (le_of_eq ?_) (hr_row_le_Jk d 0 b)
    refine Finset.sum_congr rfl fun x _ => ?_
    ring
  · refine le_trans (Finset.sum_le_sum fun x _ => ?_) (hr_row_le_Jk d 60 b)
    rw [hr_rhoSet_single]
    have hρ : 0 ≤ d.rho b x := mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)
    have hα : α ^ 120 ≤ 1 := pow_le_one₀ hα0 hα1
    have e2 : ((α * d.rho b x) ^ 30) ^ 4 * d.mass x * d.D b x ^ 2 =
        α ^ 120 * (d.mass x * d.rho b x ^ (2 * 60) * d.D b x ^ 2) := by ring
    rw [e2]
    have h0 : 0 ≤ d.mass x * d.rho b x ^ (2 * 60) * d.D b x ^ 2 :=
      mul_nonneg (mul_nonneg (hc x).le (pow_nonneg hρ _)) (sq_nonneg _)
    nlinarith

/-- The states on the root domain of a real symmetric base with `γ > 0` are positive. -/
private theorem hr_pos_root {l : ℕ} [NeZero l] {H0 : Matrix (Site l) (Site l) ℂ}
    (hH : RealSym H0) {E γ : ℝ} (hγ : 0 < γ) {p : (Site l → ℝ) × ℝ}
    (hp : p ∈ rootDomain' H0 E γ) : highClosure_pos (stateData' H0 E γ p) := by
  obtain ⟨hy, -, hP, hDs⟩ := hr_state_root hH hγ hp
  refine ⟨?_, ?_, hy, hP, hDs⟩
  · change (0 : ℝ) < 1 / γ
    positivity
  · rw [hr_h_eq _ _ _ hγ p]
    positivity

/-- `N^{n}e^{−N/2} ≤ ε` for all large `N`. -/
private theorem hr_exp_small (n0 : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ N1 : ℝ, ∀ Ng : ℝ, N1 ≤ Ng → Ng ^ n0 * Real.exp (-Ng / 2) ≤ ε := by
  have ht := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n0
  have hε' : 0 < ε / 2 ^ n0 := by positivity
  obtain ⟨N1, hN1⟩ := Filter.eventually_atTop.1 ((tendsto_order.1 ht).2 _ hε')
  refine ⟨2 * N1, fun Ng hNg => ?_⟩
  have h := (hN1 (Ng / 2) (by linarith)).le
  have e : Ng ^ n0 * Real.exp (-Ng / 2) = 2 ^ n0 * ((Ng / 2) ^ n0 * Real.exp (-(Ng / 2))) := by
    rw [div_pow, neg_div]
    field_simp
  rw [e]
  calc 2 ^ n0 * ((Ng / 2) ^ n0 * Real.exp (-(Ng / 2))) ≤ 2 ^ n0 * (ε / 2 ^ n0) := by gcongr
    _ = ε := by field_simp

/-- At a positive start state with `J₀ ≤ J`, `J₆₀ ≤ K₆₀`, `H ≥ 8(J + max(K₆₀, 0))`, `s ≤ f` and the
start margin `10^{−12}`, every singleton probe has a good start. -/
private theorem hr_good {l : ℕ} [NeZero l] (sc : Schedule) (d : RespData l)
    (hd : highClosure_pos d) (H s f J K60 : ℝ) (hH : 8 * (J + max K60 0) ≤ H) (hH0 : 0 < H)
    (hsf : s ≤ f) (hJ0 : d.J 0 ≤ J) (hJ60 : d.J 60 ≤ K60)
    (hst : ∀ m ∈ sc.orders, sc.dw m s ^ (4 * m) * d.J (2 * m) ≤ 10 ^ (-12 : ℤ)) (b : Site l) :
    GoodStart sc d H s f {b} (Pi.single b 1) := by
  have hα0 : 0 ≤ Real.exp ((s - f) / 4) := (Real.exp_pos _).le
  have hα1 : Real.exp ((s - f) / 4) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hR : ∀ o : Bool, RatiosLe sc d H s f {b} (probeOut o d (Pi.single b 1)) (1 / 8) := by
    intro o
    refine ⟨(hr_ratioY0_single d hd o b H _ hH0 hα0 hα1).trans ?_, fun m hm => ?_⟩
    · rw [div_le_iff₀ hH0]
      have := le_max_left K60 0
      linarith
    · rw [hr_ratioYm_single d hd o b, mul_pow]
      have hc : ∀ a, 0 ≤ d.mass a := fun a => mul_nonneg hd.2.1.le (sq_nonneg _)
      have hrow := hr_row_le_Jk d (2 * m) b
      have hrow0 := hr_row_nonneg d hc (2 * m) b
      have hw : 0 ≤ sc.dw m s ^ (4 * m) := by
        rw [pow_mul]
        positivity
      have hα : Real.exp ((s - f) / 4) ^ (4 * m) ≤ 1 := pow_le_one₀ hα0 hα1
      have hα' : 0 ≤ Real.exp ((s - f) / 4) ^ (4 * m) := pow_nonneg hα0 _
      have h12 := hst m hm
      have h12' : (10 : ℝ) ^ (-12 : ℤ) ≤ 1 / 8 := by norm_num
      calc sc.dw m s ^ (4 * m) * Real.exp ((s - f) / 4) ^ (4 * m) *
            ∑ x, d.mass x * d.rho b x ^ (2 * (2 * m)) * d.D b x ^ 2
          ≤ sc.dw m s ^ (4 * m) * 1 * d.J (2 * m) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hα hw) hrow hrow0 (by positivity)
        _ ≤ 1 / 8 := by rw [mul_one]; exact h12.trans h12'
  exact ⟨hR true, hR false⟩

/-- The truncation level is monotone in its exponent for `N_g ≥ 1`. -/
private theorem hr_truncCap_mono (d n : ℕ) {Ng D D' : ℝ} (hN : 1 ≤ Ng) (h : D ≤ D') :
    truncCap d n Ng D ≤ truncCap d n Ng D' := by
  unfold truncCap
  apply Real.sqrt_le_sqrt
  have := mul_le_mul_of_nonneg_right h (Real.log_nonneg hN)
  linarith

/-- Off the root domain the rows `J_{j,b}` vanish, because the masses are zero. -/
private theorem hr_rowF_off {l : ℕ} [NeZero l] (H0 : Matrix (Site l) (Site l) ℂ) (E γ : ℝ)
    (p : (Site l → ℝ) × ℝ) (hp : p ∉ rootDomain' H0 E γ) (j : ℕ) (b : Site l) :
    rowF (stateData' H0 E γ p) j b = 0 := by
  have hν : rootField' H0 E γ p = 0 := by
    unfold rootField'
    rw [dite_eq_right hp]
  have hc : ∀ a, (stateData' H0 E γ p).mass a = 0 := fun a => by
    simp only [RespData.mass, RespData.y, stateData', hν, Pi.zero_apply, Complex.zero_im]
    ring
  unfold rowF
  simp [hc]

/-- Off the root domain every `J_j` vanishes. -/
private theorem hr_J_off {l : ℕ} [NeZero l] (H0 : Matrix (Site l) (Site l) ℂ) (E γ : ℝ)
    (p : (Site l → ℝ) × ℝ) (hp : p ∉ rootDomain' H0 E γ) (j : ℕ) :
    (stateData' H0 E γ p).J j = 0 := by
  have hν : rootField' H0 E γ p = 0 := by
    unfold rootField'
    rw [dite_eq_right hp]
  have hc : ∀ a, (stateData' H0 E γ p).mass a = 0 := fun a => by
    simp only [RespData.mass, RespData.y, stateData', hν, Pi.zero_apply, Complex.zero_im]
    ring
  unfold RespData.J
  simp [hc]

/-- For symmetric `D` the row `J_{j,b}` is the sum over the second index. -/
private theorem hr_rowF_eq {l : ℕ} [NeZero l] {d : RespData l} (hD : ∀ a b, d.D a b = d.D b a)
    (j : ℕ) (b : Site l) :
    rowF d j b = ∑ x, d.mass x * d.rho b x ^ (2 * j) * d.D b x ^ 2 := by
  unfold rowF RespData.rho
  exact Finset.sum_congr rfl fun x _ => by rw [hr_torusDist_comm x b, hD x b]

/-- The hit at one site: at a positive state with `w^{4m}J_{2m,b} ≥ 2` and `α^{4m} ≥ 1/2` the
singleton probe at `b` has ratio at least one. -/
private theorem hr_hit {l : ℕ} [NeZero l] (d : RespData l) (hd : highClosure_pos d) (w α : ℝ)
    (m : ℕ) (b : Site l) (hα : 1 / 2 ≤ α ^ (4 * m)) (hbad : 2 ≤ w ^ (4 * m) * rowF d (2 * m) b) :
    1 ≤ ratioYm d α w m {b} (probeZhat d (Pi.single b 1)) := by
  have h := hr_ratioYm_single d hd false b α w m
  rw [← hr_rowF_eq hd.2.2.2.2] at h
  have e : probeOut false d (Pi.single b 1) = probeZhat d (Pi.single b 1) := by
    simp only [probeOut, Bool.false_eq_true, ↓reduceIte]
  rw [e] at h
  rw [h, mul_pow]
  nlinarith

/-! ### The mesh of right end points -/

/-- The mesh on one interval of nodes: for a spacing `η > 0` there are ends `k₀ ≤ e_i ≤ k₁` such
that every node `k₀ ≤ K ≤ k₁` has an end `e_i ≥ K` with `s_{e_i} ≤ s_K + η`, among
`⌊(s_{k₁} − s_{k₀})/η⌋ + 1` ends. -/
private theorem hr_meshEnd {n : ℕ} (g : GridNodes n) (η : ℝ) (hη : 0 < η) (k₀ k₁ : ℕ)
    (hk : k₀ ≤ k₁) :
    ∃ e : ℕ → ℕ, (∀ i, k₀ ≤ e i ∧ e i ≤ k₁) ∧ ∀ K, k₀ ≤ K → K ≤ k₁ →
      ∃ i < ⌊(gridTime g k₁ - gridTime g k₀) / η⌋₊ + 1,
        K ≤ e i ∧ gridTime g (e i) ≤ gridTime g K + η := by
  classical
  obtain ⟨F, hF⟩ : ∃ F : ℕ → ℕ, F = fun i : ℕ =>
      Nat.findGreatest (fun K => gridTime g K ≤ gridTime g k₀ + (i + 1) * η) k₁ := ⟨_, rfl⟩
  have hFle : ∀ i, F i ≤ k₁ := fun i => by rw [hF]; exact Nat.findGreatest_le _
  refine ⟨fun i => max k₀ (F i), fun i => ⟨le_max_left _ _, max_le hk (hFle i)⟩,
    fun K hK hK1 => ?_⟩
  obtain ⟨i, hi⟩ : ∃ i, i = ⌊(gridTime g K - gridTime g k₀) / η⌋₊ := ⟨_, rfl⟩
  have hs0 : 0 ≤ (gridTime g K - gridTime g k₀) / η :=
    div_nonneg (sub_nonneg.2 (hr_time_mono g hK)) hη.le
  have hlt : gridTime g K - gridTime g k₀ < (i + 1) * η := by
    have := Nat.lt_floor_add_one ((gridTime g K - gridTime g k₀) / η)
    rwa [div_lt_iff₀ hη, ← hi] at this
  have hle : (i : ℝ) * η ≤ gridTime g K - gridTime g k₀ := by
    have := Nat.floor_le hs0
    rwa [le_div_iff₀ hη, ← hi] at this
  have hP : gridTime g K ≤ gridTime g k₀ + ((i : ℝ) + 1) * η := by linarith
  have hKF : K ≤ F i := by
    rw [hF]
    exact Nat.le_findGreatest hK1 hP
  have hsp : gridTime g (F i) ≤ gridTime g k₀ + ((i : ℝ) + 1) * η := by
    rw [hF]
    exact Nat.findGreatest_spec
      (P := fun K => gridTime g K ≤ gridTime g k₀ + ((i : ℝ) + 1) * η) hK1 hP
  refine ⟨i, ?_, hKF.trans (le_max_right _ _), ?_⟩
  · rw [hi]
    refine Nat.lt_succ_of_le (Nat.floor_le_floor (div_le_div_of_nonneg_right ?_ hη.le))
    linarith [hr_time_mono g hK1]
  · dsimp only
    rw [max_eq_right (hK.trans hKF)]
    linarith

/-- The number of ends at the spacing `(log 2)/(2k)` on an interval of length `T ≤ p` is at most
`3kp + 1`. -/
private theorem hr_meshCount (k : ℕ) (hk : 1 ≤ k) (T p : ℝ) (hT0 : 0 ≤ T) (hT : T ≤ p) :
    ((⌊T / (Real.log 2 / (2 * k))⌋₊ + 1 : ℕ) : ℝ) ≤ 3 * k * p + 1 := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hl2 := Real.log_two_gt_d9
  have hη : 0 < Real.log 2 / (2 * k) := by positivity
  push_cast
  have h1 := Nat.floor_le (div_nonneg hT0 hη.le)
  have h2 : T / (Real.log 2 / (2 * k)) ≤ 3 * k * p := by
    rw [div_le_iff₀ hη]
    have e : 3 * k * p * (Real.log 2 / (2 * k)) = 3 / 2 * Real.log 2 * p := by
      field_simp
    rw [e]
    nlinarith [hT0.trans hT]
  linarith

/-! ### The union over the labels and the mesh -/

/-- The union bound: `M ≤ e^{Cp}` labels and `N_m ≤ 3kp + 1` ends, each with failure
`48(1 + kp)e^{−Λp} + 24e^{−N_g/2}`, cost at most `e^{−Dp}` for
`Λ ≥ D + C + 1 + log(1536k²)`. -/
private theorem hr_arith (k : ℕ) (hk : 1 ≤ k) (M Nm C D p Λ V Ng : ℝ) (n0 : ℕ)
    (hp : 1 ≤ p) (hpV : p ≤ 1 + Real.log V) (hV : 1 ≤ V) (hVN : V ≤ Ng)
    (hM0 : 0 ≤ M) (hM : M ≤ Real.exp (C * p)) (hN0 : 0 ≤ Nm) (hN : Nm ≤ 3 * k * p + 1)
    (hΛ : D + C + 1 + Real.log (1536 * (k : ℝ) ^ 2) ≤ Λ) (hn0 : C + D + 1 ≤ n0)
    (hNe : Ng ^ n0 * Real.exp (-Ng / 2) ≤ 1 / (192 * k * Real.exp n0)) :
    M * Nm * (48 * (1 + k * p) * Real.exp (-(Λ * p)) + 12 * (2 * Real.exp (-Ng / 2))) ≤
      Real.exp (-(D * p)) := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hp0 : 0 < p := by linarith
  have hNg0 : 0 < Ng := by linarith
  have hkp : 1 ≤ k * p := by nlinarith
  have hN' : Nm ≤ 4 * k * p := by nlinarith
  have hMN : M * Nm ≤ Real.exp (C * p) * (4 * k * p) :=
    mul_le_mul hM hN' hN0 (Real.exp_pos _).le
  have hMN0 : 0 ≤ M * Nm := mul_nonneg hM0 hN0
  have hp2 : p ^ 2 ≤ 2 * Real.exp p := by
    have := Real.quadratic_le_exp_of_nonneg hp0.le
    nlinarith
  have hp1 : p ≤ Real.exp p := by linarith [Real.add_one_le_exp p]
  -- the main term
  have h1 : M * Nm * (48 * (1 + k * p) * Real.exp (-(Λ * p))) ≤ Real.exp (-(D * p)) / 2 := by
    have hc : 0 < 1536 * (k : ℝ) ^ 2 := by positivity
    have hc1 : 1 ≤ 1536 * (k : ℝ) ^ 2 := by nlinarith
    have hl0 : 0 ≤ Real.log (1536 * (k : ℝ) ^ 2) := Real.log_nonneg hc1
    have hexp : Real.exp (-(Λ * p)) ≤
        Real.exp (-(D * p)) * Real.exp (-(C * p)) * Real.exp (-p) * (1 / (1536 * (k : ℝ) ^ 2)) := by
      have e2 : 1 / (1536 * (k : ℝ) ^ 2) = Real.exp (-Real.log (1536 * (k : ℝ) ^ 2)) := by
        rw [Real.exp_neg, Real.exp_log hc, one_div]
      rw [e2, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      apply Real.exp_le_exp.2
      nlinarith
    calc M * Nm * (48 * (1 + k * p) * Real.exp (-(Λ * p)))
        ≤ Real.exp (C * p) * (4 * k * p) * (48 * (2 * (k * p)) *
          (Real.exp (-(D * p)) * Real.exp (-(C * p)) * Real.exp (-p) *
            (1 / (1536 * (k : ℝ) ^ 2)))) := by
          refine mul_le_mul hMN (mul_le_mul (by linarith) hexp (Real.exp_pos _).le (by positivity))
            (by positivity) (by positivity)
      _ = Real.exp (-(D * p)) / 4 * (Real.exp (C * p) * Real.exp (-(C * p))) *
          (p ^ 2 * Real.exp (-p)) := by
          field_simp
          ring
      _ ≤ Real.exp (-(D * p)) / 4 * 1 * 2 := by
          have e1 : Real.exp (C * p) * Real.exp (-(C * p)) = 1 := by
            rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
          have e3 : p ^ 2 * Real.exp (-p) ≤ 2 := by
            calc p ^ 2 * Real.exp (-p) ≤ 2 * Real.exp p * Real.exp (-p) :=
                  mul_le_mul_of_nonneg_right hp2 (Real.exp_pos _).le
              _ = 2 := by rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
          rw [e1]
          exact mul_le_mul_of_nonneg_left e3 (by positivity)
      _ = Real.exp (-(D * p)) / 2 := by ring
  -- the truncation term
  have h2 : M * Nm * (12 * (2 * Real.exp (-Ng / 2))) ≤ Real.exp (-(D * p)) / 2 := by
    have hpN : p ≤ 1 + Real.log Ng :=
      hpV.trans (add_le_add_right (Real.log_le_log (by linarith) hVN) 1)
    have hexp : Real.exp (C * p) * Real.exp p ≤
        Real.exp (-(D * p)) * (Real.exp n0 * Ng ^ n0) := by
      have e2 : Ng ^ n0 = Real.exp (n0 * Real.log Ng) := by
        rw [Real.exp_natCast_mul, Real.exp_log hNg0]
      rw [e2, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      apply Real.exp_le_exp.2
      have h3 : (C + D + 1) * p ≤ n0 * p := mul_le_mul_of_nonneg_right hn0 hp0.le
      have h4 : (n0 : ℝ) * p ≤ n0 * (1 + Real.log Ng) :=
        mul_le_mul_of_nonneg_left hpN (Nat.cast_nonneg _)
      nlinarith
    have hE := Real.exp_pos (-Ng / 2)
    calc M * Nm * (12 * (2 * Real.exp (-Ng / 2)))
        ≤ Real.exp (C * p) * (4 * k * p) * (12 * (2 * Real.exp (-Ng / 2))) :=
          mul_le_mul_of_nonneg_right hMN (by positivity)
      _ ≤ Real.exp (C * p) * (4 * k * Real.exp p) * (12 * (2 * Real.exp (-Ng / 2))) := by
          gcongr
      _ = 96 * k * Real.exp (-Ng / 2) * (Real.exp (C * p) * Real.exp p) := by ring
      _ ≤ 96 * k * Real.exp (-Ng / 2) * (Real.exp (-(D * p)) * (Real.exp n0 * Ng ^ n0)) :=
          mul_le_mul_of_nonneg_left hexp (by positivity)
      _ = 96 * k * Real.exp n0 * Real.exp (-(D * p)) * (Ng ^ n0 * Real.exp (-Ng / 2)) := by ring
      _ ≤ 96 * k * Real.exp n0 * Real.exp (-(D * p)) * (1 / (192 * k * Real.exp n0)) :=
          mul_le_mul_of_nonneg_left hNe (by positivity)
      _ = Real.exp (-(D * p)) / 2 := by
          field_simp
          ring
  rw [mul_add]
  linarith

/-- A set covered by the events `E_{b,i}`, `b ∈ O`, `i < N`, with `μ(E_{b,i}) ≤ T μ(A)` has measure
at most `|O|N T μ(A)`. -/
private theorem hr_union {l : ℕ} [NeZero l] {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (A S : Set Ω) (O : Finset (Site l)) (Ev : Site l → ℕ → Set Ω) (Nm : ℕ) {T X : ℝ}
    (hS : S ⊆ ⋃ b ∈ O, ⋃ i ∈ Finset.range Nm, Ev b i)
    (hE : ∀ b i, μ (Ev b i) ≤ ENNReal.ofReal T * μ A) (hX : (O.card : ℝ) * Nm * T ≤ X) :
    μ S ≤ ENNReal.ofReal X * μ A := by
  calc μ S ≤ ∑ b ∈ O, ∑ i ∈ Finset.range Nm, μ (Ev b i) :=
        (measure_mono hS).trans ((measure_biUnion_finset_le _ _).trans
          (Finset.sum_le_sum fun b _ => measure_biUnion_finset_le _ _))
    _ ≤ ∑ _b ∈ O, ∑ _i ∈ Finset.range Nm, ENNReal.ofReal T * μ A :=
        Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun i _ => hE b i
    _ = ENNReal.ofReal ((O.card : ℝ) * Nm * T) * μ A := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
        ring
    _ ≤ ENNReal.ofReal X * μ A := by gcongr

/-! ### The interval -/

section Interval

variable {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The correlation length at a node is `ue^{s/2}`. -/
private theorem hr_ellOf (L : Leg l n Ωs) (hγ : 0 < L.γ) (ω : GridSpace (Site l) n Ωs) (j : ℕ) :
    ellOf (L.dat ω j) = Spatial.ellAt L.uSize (L.t j) := by
  have hE := Real.exp_pos (-(L.t j) / 2)
  have h : (L.dat ω j).h = (L.γ * Real.exp (-(L.t j) / 2)) ^ 2 :=
    hr_h_eq (L.H0 ω) L.E L.γ hγ ((L.st ω j).2, L.t j)
  unfold ellOf Spatial.ellAt Leg.uSize
  rw [h, Real.sqrt_sq (by positivity), neg_div, Real.exp_neg]
  field_simp

/-- The hypotheses of an estimate are monotone in the smallness `ε`. -/
private theorem hr_run_mono {c : LegLow} {gp : GuardPar} {η ε ε' N0 AF D : ℝ}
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

end Interval

/-- The tests with constant amplitude, constant weight and the single order `k`. -/
private theorem hr_sched {S : LegStop} {low : Finset ℕ} (hS : S.Ok low) {k : ℕ} {δ lam : ℝ}
    (hSk : S.k = k ∧ S.δ = δ ∧ S.lam = lam) :
    (S.sc.k = k ∧ S.sc.orders = {k} ∧ (∀ m s, S.sc.dw m s = δ) ∧ (∀ s, S.sc.A s = S.Amp) ∧
      S.sc.lamOp = lam) ∧ S.sc.Valid δ S.Amp := by
  obtain ⟨h1, h2, h3⟩ := hSk
  have e1 : S.sc.k = k := h1
  have e2 : S.sc.orders = {k} := by rw [← h1]; rfl
  have e3 : ∀ m s, S.sc.dw m s = δ := fun _ _ => h2
  have e4 : ∀ s, S.sc.A s = S.Amp := fun _ => rfl
  have e5 : S.sc.lamOp = lam := h3
  have e6 : S.sc.A = fun _ => S.Amp := funext e4
  refine ⟨⟨e1, e2, e3, e4, e5⟩, ?_⟩
  refine ⟨by rw [e1, ← h1]; exact hS.order.1, Or.inl (by rw [e1, e2]), h2 ▸ hS.weight.1,
    fun s => e3 _ s, fun m hm hne => ?_, fun m hm hne => ?_, ?_, ?_, ?_, hS.amp.1,
    fun s => (e4 s).ge, ?_, ?_⟩
  · rw [e2, Finset.mem_singleton] at hm
    exact absurd (hm.trans e1.symm) hne
  · rw [e2, Finset.mem_singleton] at hm
    exact absurd (hm.trans e1.symm) hne
  · rw [e6]; exact continuous_const
  · rw [e6]; exact antitone_const
  · rw [e6]; exact ⟨S.Amp, by rintro _ ⟨s, rfl⟩; exact le_rfl⟩
  · rw [e5, ← h3]; exact hS.weight.2.1
  · rw [e5, ← h3]; exact hS.weight.2.2

/-- §15.5 [sub:continuation-5]: the singleton probes at the labels. The bound `η₁` of the weighted
Markov kernel is chosen after `k` and before `δ`. -/
theorem leg_high_labels (c : LegLow) (hc : c.Ok) (q J K60 KV K40 : ℝ) (hq : 0 < q ∧ q < 1)
    (hJ : 1 ≤ J) (k : ℕ) (hk : 600 ≤ k) : ∃ η₁ : ℝ, 0 < η₁ ∧ ∀ δ lam : ℝ, 0 < δ → 0 < lam →
    lam ≤ 1 → ∃ Amin : ℝ, ∀ S : LegStop, S.Ok c.low → S.gp = ⟨q, J, S.Amp, KV, K40⟩ →
      (S.k = k ∧ S.δ = δ ∧ S.lam = lam) → Amin ≤ S.Amp → S.Hc 60 ≤ K60 → ∀ D : ℝ, 0 < D →
      LegFails c S.gp S.η₀ D (fun _ _ _ _ _ L τ => L.Before c S τ ∧
          ∀ ω ∈ L.A, δ ^ (4 * k) * (L.dat ω 0).J (2 * k) ≤ 10 ^ (-12 : ℤ))
        fun _ _ _ _ _ L ω j => L.EtaBefore S η₁ ω j ∧
          ∃ x, 2 ≤ δ ^ (4 * k) * rowF (L.dat ω j) (2 * k) (L.lab x) := by
  have hk1 : 1 ≤ k := by omega
  have hk1' : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hq' : 0 ≤ q ∧ q < 1 := ⟨hq.1.le, hq.2⟩
  obtain ⟨D60, -, hcr⟩ := probe_crossing'' q J K60 KV K40 (1 / 2) 2 1 hq' hJ
    ⟨by norm_num, by norm_num⟩
  -- the low threshold `H`
  obtain ⟨H, hH⟩ : ∃ H : ℝ, H = 10 ^ 14 * (1 + J + (1 + D60 ^ 2) * max K60 0) := ⟨_, rfl⟩
  have hKm : K60 ≤ max K60 0 := le_max_left _ _
  have hKm0 : 0 ≤ max K60 0 := le_max_right _ _
  have hD2 : 0 ≤ D60 ^ 2 := sq_nonneg _
  have hHle : 10 ^ 14 * (1 + J + (1 + D60 ^ 2) * K60) ≤ H := by
    have : (1 + D60 ^ 2) * K60 ≤ (1 + D60 ^ 2) * max K60 0 :=
      mul_le_mul_of_nonneg_left hKm (by positivity)
    rw [hH]
    linarith
  have hH8 : 8 * (J + max K60 0) ≤ H := by
    rw [hH]
    nlinarith [mul_nonneg hD2 hKm0]
  have hH0 : 0 < H := by linarith
  obtain ⟨B₀, hB₀, hcr⟩ := hcr H hHle
  obtain ⟨η₀, hη₀, hcr⟩ := hcr k hk
  refine ⟨η₀ k, hη₀ k, fun δ lam hδ hlo0 hlo1 => ?_⟩
  obtain ⟨Amin₀, γ₀, hγ₀, hcr⟩ := hcr δ lam hδ hlo0 hlo1
  refine ⟨Amin₀, fun S hS hgp hSk hAm hHc D hD => ?_⟩
  obtain ⟨⟨hsk, hord, hdw, hA, hsl⟩, hval⟩ := hr_sched hS hSk
  have hA1 : 1 ≤ S.Amp := hS.amp.1
  have hcr := hcr S.Amp hA1
  obtain ⟨AFs, hsc⟩ := highClosure_stepCaps q hq' c.aH H hH0 k (max δ 1)
  -- the constants of the union bound
  have hdE : 0 ≤ 2 + dExp := by unfold dExp; norm_num
  obtain ⟨Lf, hLf⟩ : ∃ Lf : ℝ, Lf = lam * S.Amp ^ (2 + dExp) := ⟨_, rfl⟩
  have hLf0 : 0 < Lf := by
    have : 0 < S.Amp ^ (2 + dExp) := Real.rpow_pos_of_pos (by linarith) _
    rw [hLf]
    positivity
  have hLs : ∀ s, S.sc.Lfun s = Lf := fun s => by
    unfold Schedule.Lfun
    rw [hsl, hA, hLf]
  obtain ⟨Aγ, hAγ⟩ : ∃ Aγ : ℝ, Aγ = S.Amp ^ (2 * (2 + dExp)) := ⟨_, rfl⟩
  have hAγ0 : 0 < Aγ := by rw [hAγ]; exact Real.rpow_pos_of_pos (by linarith) _
  have hB0 : 0 < B₀ := by linarith
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = k / (204800 * B₀ ^ 2 * Lf ^ 2) := ⟨_, rfl⟩
  have hκ0 : 0 < κ := by rw [hκ]; positivity
  have hClab : 0 ≤ c.Clab := hc.lab
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : ℝ, Λ = D + c.Clab + 1 + Real.log (1536 * (k : ℝ) ^ 2) := ⟨_, rfl⟩
  have hΛ0 : 0 < Λ := by
    have : 0 ≤ Real.log (1536 * (k : ℝ) ^ 2) := Real.log_nonneg (by nlinarith)
    rw [hΛ]
    linarith
  refine ⟨min (κ / Λ) (γ₀ / Aγ), lt_min (div_pos hκ0 hΛ0) (div_pos hγ₀ hAγ0), max AFs 0,
    fun AF hAF => ?_⟩
  obtain ⟨N0c, hN0c⟩ := hcr AF ((le_max_right _ _).trans hAF)
  have hN0c := hN0c S.sc S.Amp hval hsk hsl hAm
  obtain ⟨N0s, hN0s⟩ := hsc AF ((le_max_left _ _).trans hAF)
  obtain ⟨n0, hn0⟩ : ∃ n0 : ℕ, c.Clab + D + 1 ≤ n0 := exists_nat_ge _
  obtain ⟨N1, hN1⟩ := hr_exp_small n0 (1 / (192 * k * Real.exp n0)) (by positivity)
  refine ⟨max (max N0c N0s) N1, ?_⟩
  intro l _ n Ωs _ P _ L τ hrun ⟨hbef, hstart⟩
  have hadm := hrun.adm
  obtain ⟨hγ, hγ1, hγl, hN0, hlN, hmesh, hx1, htr, hx2⟩ := hadm.grid
  have hu : 0 < L.uSize := one_div_pos.2 hγ
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne l)
  have hV1 : (1 : ℝ) ≤ (l : ℝ) ^ 2 := by nlinarith
  have hNg1 : 1 ≤ L.Ng := hV1.trans hlN
  have hp1 : 1 ≤ L.p := hadm.one_le_p
  have hp0 : 0 < L.p := by linarith
  have hpV : L.p ≤ 1 + Real.log ((l : ℝ) ^ 2) := hadm.p_le
  have hgp' : L.gp = ⟨q, J, S.Amp, KV, K40⟩ := hrun.gp_eq.trans hgp
  have hgq : L.gp.q = q := by rw [hgp']
  have hgJ : L.gp.J = J := by rw [hgp']
  have hgA : L.gp.Ac = S.Amp := by rw [hgp']
  have hgV : L.gp.KV = KV := by rw [hgp']
  have hg4 : L.gp.K40 = K40 := by rw [hgp']
  have hBOK := hadm.base
  -- the two uses of `p ≤ εu`
  have hγ₀' : L.γ * S.sc.A (gridTime L.g L.k₀) ^ (2 * (2 + dExp)) ≤ γ₀ := by
    have h1 : 1 ≤ γ₀ / Aγ * L.uSize :=
      (hp1.trans hadm.p_small).trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hu.le)
    have h2 : L.γ * L.uSize = 1 := by unfold Leg.uSize; field_simp
    have h3 : L.γ ≤ γ₀ / Aγ := by
      calc L.γ = L.γ * 1 := (mul_one _).symm
        _ ≤ L.γ * (γ₀ / Aγ * L.uSize) := mul_le_mul_of_nonneg_left h1 hγ.le
        _ = γ₀ / Aγ * (L.γ * L.uSize) := by ring
        _ = γ₀ / Aγ := by rw [h2, mul_one]
    rw [hA, ← hAγ]
    exact (le_div_iff₀ hAγ0).1 h3
  have hexpo : Λ * L.p ≤ k * (1 / L.γ) / (204800 * B₀ ^ 2 * Lf ^ 2) := by
    have h1 : L.p ≤ κ / Λ * L.uSize :=
      hadm.p_small.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hu.le)
    calc Λ * L.p ≤ Λ * (κ / Λ * L.uSize) := mul_le_mul_of_nonneg_left h1 hΛ0.le
      _ = κ * L.uSize := by field_simp
      _ = _ := by rw [hκ]; unfold Leg.uSize; ring
  -- the stop at the first violation of the weighted Markov bound
  obtain ⟨σ, hσ⟩ : ∃ σ : GridSpace (Site l) n Ωs → ℕ, σ = firstBad (fun j ω =>
    ¬ EtaBound S.sc (L.dat ω j) (L.t j) fun _ => η₀ k) L.nT := ⟨_, rfl⟩
  have hσm : ∀ j, MeasurableSet[gridPast (L.k₀ + j)] {ω | σ ω ≤ j} := fun j => by
    rw [hσ]
    exact firstBad_measurable gridPast gridPast_mono _ L.nT L.k₀
      (fun i => hr_eta_meas L.toRun hγ hBOK hadm.meas_z S.sc _ i) j
  have hσb : ∀ ω j, j < σ ω → EtaBound S.sc (L.dat ω j) (L.t j) η₀ := fun ω j hj => by
    have h1 : EtaBound S.sc (L.dat ω j) (L.t j) fun _ => η₀ k := by
      by_contra hbad
      have hle : σ ω ≤ L.nT := by rw [hσ]; exact firstBad_le _ _ ω
      have h2 : σ ω ≤ j := by
        rw [hσ]
        exact (firstBad_le_iff _ _ ω j).2 (Or.inr ⟨j, le_rfl, (hj.trans_le hle).le, hbad⟩)
      omega
    intro m hm
    have hmk : m = k := by rwa [hord, Finset.mem_singleton] at hm
    have h2 := h1 m hm
    rw [← hmk] at h2
    exact h2
  have hσg : ∀ ω j, j ≤ L.nT → L.EtaBefore S (η₀ k) ω j → j ≤ σ ω := fun ω j hj hE => by
    by_contra hlt
    have h1 : σ ω ≤ j - 1 := by omega
    rw [hσ] at h1
    rcases (firstBad_le_iff _ _ ω (j - 1)).1 h1 with h2 | ⟨i, h2, -, h3⟩
    · omega
    · exact h3 (hE i (by omega))
  obtain ⟨τ', hτ'⟩ : ∃ τ' : GridSpace (Site l) n Ωs → ℕ, τ' = fun ω => min (τ ω) (σ ω) :=
    ⟨_, rfl⟩
  have hτ'τ : ∀ ω, τ' ω ≤ τ ω := fun ω => by rw [hτ']; exact min_le_left _ _
  have hτ'σ : ∀ ω, τ' ω ≤ σ ω := fun ω => by rw [hτ']; exact min_le_right _ _
  have hτ'm : ∀ j, MeasurableSet[gridPast (L.k₀ + j)] {ω | τ' ω ≤ j} := fun j => by
    have e1 : {ω | τ' ω ≤ j} = {ω | τ ω ≤ j} ∪ {ω | σ ω ≤ j} := by
      ext ω
      simp [hτ', min_le_iff]
    rw [e1]
    exact (hrun.stop.1 j).union (hσm j)
  have h60 : ∀ ω j, j < τ ω → (L.dat ω j).J 60 ≤ K60 := fun ω j hj =>
    ((hbef ω j hj).ceil 60 hc.orders.2.1).trans hHc
  -- the mesh ends
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = Real.log 2 / (2 * k) := ⟨_, rfl⟩
  have hl2 := Real.log_two_gt_d9
  have hη0 : 0 < η := by rw [hη]; positivity
  have hkη : k * η ≤ Real.log 2 := by
    have : k * η = Real.log 2 / 2 := by rw [hη]; field_simp
    linarith
  obtain ⟨e, he, hcov⟩ := hr_meshEnd L.g η hη0 L.k₀ (L.k₀ + L.nT) (Nat.le_add_right _ _)
  have hlen : gridTime L.g (L.k₀ + L.nT) - gridTime L.g L.k₀ ≤ L.p := hadm.len
  have hlen0 : 0 ≤ gridTime L.g (L.k₀ + L.nT) - gridTime L.g L.k₀ :=
    sub_nonneg.2 (hr_time_mono L.g (Nat.le_add_right _ _))
  obtain ⟨Nm, hNm⟩ : ∃ Nm : ℕ,
    Nm = ⌊(gridTime L.g (L.k₀ + L.nT) - gridTime L.g L.k₀) / η⌋₊ + 1 := ⟨_, rfl⟩
  rw [← hNm] at hcov
  have hNmb : (Nm : ℝ) ≤ 3 * k * L.p + 1 := by
    rw [hNm, hη]
    exact hr_meshCount k hk1 _ _ hlen0 hlen
  -- the crossing bound at one site and one mesh end
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = 48 * (1 + k * L.p) * Real.exp (-(Λ * L.p)) +
    12 * (2 * Real.exp (-L.Ng / 2)) := ⟨_, rfl⟩
  have hcross : ∀ (b : Site l) (i : ℕ), gridMeasure P (L.A ∩ Set.univ ∩ {ω |
      GoodStart S.sc (L.dat ω 0) H (gridTime L.g L.k₀) (gridTime L.g (e i)) {b} (Pi.single b 1) ∧
        ∃ t ≤ min (τ' ω) (e i - L.k₀), Hit S.sc (L.dat ω t) H (gridTime L.g (L.k₀ + t))
          (gridTime L.g (e i)) {b} (Pi.single b 1)}) ≤ ENNReal.ofReal T * gridMeasure P L.A := by
    intro b i
    have hmesh' : L.g.MeshCond L.Ng (2 * AF + 10) :=
      hmesh.trans (Real.rpow_le_rpow_of_exponent_le hNg1 (by linarith))
    have htr' : truncCap (Fintype.card (Site l)) n L.Ng (AF + 4) ≤ L.x :=
      (hr_truncCap_mono _ _ hNg1 (le_max_right (D + 2) (AF + 4))).trans htr
    have hΔ : gridTime L.g (e i) - gridTime L.g L.k₀ ≤ L.p := by
      linarith [hr_time_mono L.g (he i).2]
    have hszs : GridSizes l L.γ L.g L.Ng L.x N0s AF D :=
      ⟨hγ, hγ1, hγl, ((le_max_right _ _).trans (le_max_left _ _)).trans hN0, hlN, hmesh, hx1,
        htr, hx2⟩
    have h := hN0c l L.E L.γ n Ωs P L.g L.Ng L.x L.k₀ (e i) L.z₀ L.H0 (fun _ => Pi.single b 1) {b}
      (fun H' => respGuardSet' H' L.E L.γ L.gp.q L.gp.J L.gp.Ac L.gp.KV L.gp.K40
        ((l : ℝ) ^ 2) 40 L.g) L.Gs (fun ω => min (τ' ω) (e i - L.k₀)) Set.univ L.A hγ hγ1
      (((le_max_left _ _).trans (le_max_left _ _)).trans hN0) hlN hmesh' hx1 htr' hx2 (he i).1
      ((he i).2.trans hadm.nodes) (hΔ.trans hpV) hγ₀' hadm.meas_z hBOK.1 hBOK.2
      (fun _ => measurable_const)
      (fun _ => by
        intro h0
        have := congrFun h0 b
        simp at this)
      (fun _ a ha => by
        rw [Finset.mem_singleton] at ha
        exact Pi.single_eq_of_ne ha 1)
      (Finset.singleton_nonempty b)
      (fun a ha a' ha' => by
        rw [Finset.mem_singleton] at ha ha'
        rw [ha, ha']
        have : torusDist b b = 0 := by simp [torusDist, cyclicDist]
        rw [this, Nat.cast_zero]
        positivity)
      (fun ω kk => by
        rw [hgq, hgJ, hgA, hgV, hg4]
        exact highClosure_guard_sub (L.H0 ω) L.E L.γ hγ q J S.Amp KV K40 _ L.g kk)
      (fun kk => stopRun_guard_measurable L.E L.γ hγ L.gp.q L.gp.J L.gp.Ac L.gp.KV L.gp.K40
        ((l : ℝ) ^ 2) 40 L.g kk)
      (fun j => by
        have e1 : {ω | (fun ω => min (τ' ω) (e i - L.k₀)) ω ≤ j} =
            {ω | τ' ω ≤ j} ∪ {_ω | e i - L.k₀ ≤ j} := by
          ext ω
          simp [min_le_iff]
        rw [e1]
        exact (hτ'm j).union (MeasurableSet.const _))
      (fun ω => by
        have := (he i).1
        have := min_le_right (τ' ω) (e i - L.k₀)
        omega)
      hadm.meas_A
      (fun ω _ j hj => by
        have hjτ : j < τ ω := (lt_of_lt_of_le hj (min_le_left _ _)).trans_le (hτ'τ ω)
        have hN := hbef ω j hjτ
        obtain ⟨h1, h2⟩ := hrun.alive ω j hjτ
        have h4 := hadm.cells j (hjτ.le.trans (hrun.le_nT ω))
        rw [← hr_ellOf L hγ ω j] at h4
        exact ⟨h1, h2, h60 ω j hjτ, h4, hN.matrix⟩)
      (fun ω _ j hj => hσb ω j ((lt_of_lt_of_le hj (min_le_left _ _)).trans_le (hτ'σ ω)))
      (fun ω kk ζ o hζ Z hZ =>
        hN0s l n Ωs L.toRun L.Ng D S.sc hszs hadm.energy hgq hadm.norm hadm.time
          (fun m hm => by rw [hord, Finset.mem_singleton] at hm; exact hm.le)
          ω (e i) kk {b} ζ o hζ Z hZ)
    refine h.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
    -- the crossing bound at this end is at most `T`
    have hkΔ : 48 * (1 + k * (gridTime L.g (e i) - gridTime L.g L.k₀)) ≤ 48 * (1 + k * L.p) := by
      have := mul_le_mul_of_nonneg_left hΔ (show (0 : ℝ) ≤ k by positivity)
      linarith
    have hex : Real.exp (-(k * (1 / L.γ)) /
        (204800 * B₀ ^ 2 * S.sc.Lfun (gridTime L.g L.k₀) ^ 2)) ≤ Real.exp (-(Λ * L.p)) := by
      apply Real.exp_le_exp.2
      rw [neg_div, hLs]
      exact neg_le_neg hexpo
    rw [hT]
    apply add_le_add_left
    exact mul_le_mul hkΔ hex (Real.exp_pos _).le (by positivity)
  -- the cover of the bad event
  have hcover : L.A ∩ (L.Hev ∩ {ω | ∃ j ≤ τ ω, (L.st ω j).1 = true ∧ L.EtaBefore S (η₀ k) ω j ∧
      ∃ x, 2 ≤ δ ^ (4 * k) * rowF (L.dat ω j) (2 * k) (L.lab x)}) ⊆
      ⋃ b ∈ Finset.univ.image L.lab, ⋃ i ∈ Finset.range Nm, L.A ∩ Set.univ ∩ {ω |
        GoodStart S.sc (L.dat ω 0) H (gridTime L.g L.k₀) (gridTime L.g (e i)) {b}
            (Pi.single b 1) ∧
          ∃ t ≤ min (τ' ω) (e i - L.k₀), Hit S.sc (L.dat ω t) H (gridTime L.g (L.k₀ + t))
            (gridTime L.g (e i)) {b} (Pi.single b 1)} := by
    rintro ω ⟨hωA, -, j, hjτ, -, hE, x, hbad⟩
    have hdomj : L.pt ω j ∈ rootDomain' (L.H0 ω) L.E L.γ := by
      by_contra hnot
      have h0 : rowF (L.dat ω j) (2 * k) (L.lab x) = 0 :=
        hr_rowF_off (L.H0 ω) L.E L.γ (L.pt ω j) hnot (2 * k) (L.lab x)
      rw [h0, mul_zero] at hbad
      norm_num at hbad
    have hposj : highClosure_pos (L.dat ω j) := hr_pos_root (hBOK.2 ω) hγ hdomj
    have hδk : 0 < δ ^ (4 * k) := pow_pos hδ _
    have hj0 : j ≠ 0 := by
      rintro rfl
      have h1 := hstart ω hωA
      have h2 : rowF (L.dat ω 0) (2 * k) (L.lab x) ≤ (L.dat ω 0).J (2 * k) := by
        rw [hr_rowF_eq hposj.2.2.2.2]
        exact hr_row_le_Jk _ _ _
      have h3 := mul_le_mul_of_nonneg_left h2 hδk.le
      have h12 : (10 : ℝ) ^ (-12 : ℤ) < 2 := by norm_num
      linarith
    have hτ0 : 0 < τ ω := by omega
    obtain ⟨-, hdom0, hRG0, -⟩ := hrun.alive ω 0 hτ0
    have hpos0 : highClosure_pos (L.dat ω 0) := hr_pos_root (hBOK.2 ω) hγ hdom0
    have hJ0 : (L.dat ω 0).J 0 ≤ J := hgJ ▸ hRG0.2.1
    have hjT : j ≤ L.nT := hjτ.trans (hrun.le_nT ω)
    have hjτ' : j ≤ τ' ω := by rw [hτ']; exact le_min hjτ (hσg ω j hjT hE)
    obtain ⟨i, hi, hKe, hse⟩ := hcov (L.k₀ + j) (Nat.le_add_right _ _)
      (Nat.add_le_add_left hjT _)
    have hsf : L.t j ≤ gridTime L.g (e i) := hr_time_mono L.g hKe
    have hα : 1 / 2 ≤ Real.exp ((L.t j - gridTime L.g (e i)) / 4) ^ (4 * k) := by
      rw [← Real.exp_natCast_mul]
      have hd : gridTime L.g (e i) - L.t j ≤ η := by
        unfold Run.t
        linarith
      have h2 : (k : ℝ) * (gridTime L.g (e i) - L.t j) ≤ k * η :=
        mul_le_mul_of_nonneg_left hd (by positivity)
      have e3 : ((4 * k : ℕ) : ℝ) * ((L.t j - gridTime L.g (e i)) / 4) =
          -((k : ℝ) * (gridTime L.g (e i) - L.t j)) := by
        push_cast
        ring
      have h1 : -Real.log 2 ≤ ((4 * k : ℕ) : ℝ) * ((L.t j - gridTime L.g (e i)) / 4) := by
        rw [e3]
        linarith
      calc (1 : ℝ) / 2 = Real.exp (-Real.log 2) := by
            rw [Real.exp_neg, Real.exp_log (by norm_num), one_div]
        _ ≤ _ := Real.exp_le_exp.2 h1
    have hb := hr_hit (L.dat ω j) hposj δ _ k (L.lab x) hα hbad
    refine Set.mem_biUnion (Finset.mem_coe.2 (Finset.mem_image_of_mem _ (Finset.mem_univ x)))
      (Set.mem_biUnion (Finset.mem_coe.2 (Finset.mem_range.2 hi)) ?_)
    refine ⟨⟨hωA, Set.mem_univ _⟩, ?_, j, le_min hjτ' (by omega), ?_⟩
    · refine hr_good S.sc (L.dat ω 0) hpos0 H (gridTime L.g L.k₀) (gridTime L.g (e i)) J K60 hH8
        hH0 (hr_time_mono L.g (he i).1) hJ0 (h60 ω 0 hτ0) (fun m hm => ?_) (L.lab x)
      rw [hord, Finset.mem_singleton] at hm
      rw [hm, hdw]
      exact hstart ω hωA
    · refine ⟨probeZhat (L.dat ω j) (Pi.single (L.lab x) 1), Set.mem_insert_of_mem _ rfl,
        Or.inr ⟨k, by rw [hord]; exact Finset.mem_singleton_self k, ?_⟩⟩
      rw [hdw]
      exact hb
  -- the union bound
  have hVT : ((Finset.univ.image L.lab).card : ℝ) * Nm * T ≤ Real.exp (-(D * L.p)) := by
    rw [hT]
    exact hr_arith k hk1 _ _ c.Clab D L.p Λ ((l : ℝ) ^ 2) L.Ng n0 hp1 hpV hV1 hlN
      (Nat.cast_nonneg _) hadm.labels (Nat.cast_nonneg _) hNmb hΛ.ge hn0
      (hN1 L.Ng ((le_max_right _ _).trans hN0))
  exact hr_union _ _ _ _ _ _ hcover hcross hVT

/-- §15.5 [sub:continuation-5]: the high test improves from `4` to `3` at all sites, with the
comparison (15.2) [eq:labels] at the order `2k`. -/
theorem leg_high_rows (c : LegLow) (hc : c.Ok) (q J K60 KV K40 : ℝ) (hq : 0 < q ∧ q < 1)
    (hJ : 1 ≤ J) (k : ℕ) (hk : 600 ≤ k) : ∃ η₁ : ℝ, 0 < η₁ ∧ ∀ δ lam : ℝ, 0 < δ → 0 < lam →
    lam ≤ 1 → ∃ Amin : ℝ, ∀ S : LegStop, S.Ok c.low → S.gp = ⟨q, J, S.Amp, KV, K40⟩ →
      (S.k = k ∧ S.δ = δ ∧ S.lam = lam) → Amin ≤ S.Amp → S.Hc 60 ≤ K60 → ∀ D : ℝ, 0 < D →
      LegFails c S.gp S.η₀ D (fun _ _ _ _ _ L τ => L.Before c S τ ∧ L.Cmp {2 * k} τ ∧
          ∀ ω ∈ L.A, δ ^ (4 * k) * (L.dat ω 0).J (2 * k) ≤ 10 ^ (-12 : ℤ))
        fun _ _ _ _ _ L ω j => L.EtaBefore S η₁ ω j ∧
          3 < δ ^ (4 * k) * (L.dat ω j).J (2 * k) := by
  obtain ⟨η₁, hη₁, h⟩ := leg_high_labels c hc q J K60 KV K40 hq hJ k hk
  refine ⟨η₁, hη₁, fun δ lam hδ hlo0 hlo1 => ?_⟩
  obtain ⟨Amin, h⟩ := h δ lam hδ hlo0 hlo1
  refine ⟨Amin, fun S hS hgp hSk hAm hHc D hD => ?_⟩
  obtain ⟨ε, hε, AF0, h⟩ := h S hS hgp hSk hAm hHc D hD
  have hδk : 0 < δ ^ (4 * k) := pow_pos hδ _
  obtain ⟨ε', hε'⟩ : ∃ ε' : ℝ, ε' = min ε (min (Real.exp (-1)) (1 / δ ^ (4 * k))) := ⟨_, rfl⟩
  have hε0 : 0 < ε' := by
    rw [hε']
    exact lt_min hε (lt_min (Real.exp_pos _) (by positivity))
  have hε1 : ε' ≤ ε := by rw [hε']; exact min_le_left _ _
  have hε2 : ε' ≤ Real.exp (-1) := by
    rw [hε']; exact (min_le_right _ _).trans (min_le_left _ _)
  have hε3 : ε' ≤ 1 / δ ^ (4 * k) := by
    rw [hε']; exact (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨ε', hε0, AF0, fun AF hAF => ?_⟩
  obtain ⟨N0, h⟩ := h AF hAF
  refine ⟨N0, ?_⟩
  intro l _ n Ωs _ P _ L τ hrun ⟨hbef, hcmp, hstart⟩
  have h := h l n Ωs P L τ (hr_run_mono hε1 hrun) ⟨hbef, hstart⟩
  have hp1 : 1 ≤ L.p := hrun.adm.one_le_p
  have hp0 : 0 < L.p := by linarith
  -- `p ≥ log(1/ε)/ε ≥ 1/ε ≥ δ^{4k}`
  have hpδ : δ ^ (4 * k) ≤ L.p := by
    have h1 : 1 / ε' ≤ L.uSize := by
      rw [div_le_iff₀ hε0, mul_comm]
      exact hp1.trans hrun.adm.p_small
    have h2 : 1 ≤ Real.log (1 / ε') := by
      rw [Real.le_log_iff_exp_le (by positivity), one_div, ← neg_neg (1 : ℝ), Real.exp_neg]
      exact inv_anti₀ hε0 hε2
    have h3 : 1 ≤ ε' * L.p :=
      (h2.trans (Real.log_le_log (by positivity) h1)).trans hrun.adm.log_small
    have h4 : 1 ≤ 1 / δ ^ (4 * k) * L.p := h3.trans (mul_le_mul_of_nonneg_right hε3 hp0.le)
    rw [one_div_mul_eq_div, le_div_iff₀ hδk, one_mul] at h4
    exact h4
  refine le_trans (measure_mono ?_) h
  rintro ω ⟨hωA, hωH, j, hjτ, hal, hE, hbad⟩
  refine ⟨hωA, hωH, j, hjτ, hal, hE, ?_⟩
  have hdomj : L.pt ω j ∈ rootDomain' (L.H0 ω) L.E L.γ := by
    by_contra hnot
    have h0 : (L.dat ω j).J (2 * k) = 0 := hr_J_off (L.H0 ω) L.E L.γ (L.pt ω j) hnot (2 * k)
    rw [h0, mul_zero] at hbad
    norm_num at hbad
  have hposj : highClosure_pos (L.dat ω j) :=
    hr_pos_root (hrun.adm.base.2 ω) hrun.adm.grid.1 hdomj
  by_contra hno
  push Not at hno
  have h1 : (L.dat ω j).J (2 * k) ≤ 2 / δ ^ (4 * k) + L.p⁻¹ :=
    labels_row hposj.2.2.2.2 (hcmp ω ⟨hωA, hωH⟩ j hjτ hal hdomj) (Finset.mem_singleton_self _)
      fun x => by
        rw [le_div_iff₀ hδk, mul_comm]
        exact (hno x).le
  have h2 : δ ^ (4 * k) * L.p⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv]
    exact (div_le_one hp0).2 hpδ
  have h3 := mul_le_mul_of_nonneg_left h1 hδk.le
  rw [mul_add, mul_div_cancel₀ _ hδk.ne'] at h3
  linarith

/-- §15.5 [sub:continuation-5]: the shell bound at the order `2k` and the tail bound at one accuracy
give the bound `η₁` of the weighted Markov kernel, for `δ` small. -/
theorem high_eta (k : ℕ) (hk : 30 ≤ k) {η₁ Csh : ℝ} (hη : 0 < η₁) (hC : 0 < Csh) :
    ∃ w : ℝ, 0 < w ∧ ∀ Rs : ℝ, ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ S : LegStop, S.k = k → 0 < S.δ → S.δ ≤ δ₀ →
      ∀ (l : ℕ) [NeZero l] (d : RespData l) (s : ℝ), (∀ a, 0 < d.mass a) →
      (∀ a, ∑ b, d.P a b = 1) → (∀ a b, d.D a b = d.D b a) →
      Shell d Csh (2 * k) (4 / S.δ ^ (4 * k)) → FarCut d w Rs → EtaBound S.sc d s fun _ => η₁ := by
  obtain ⟨w, hw, h⟩ := highClosure_etaBound' k hk (fun _ => η₁) hη Csh hC
  refine ⟨w, hw, fun Rs => ?_⟩
  obtain ⟨Kst, hK, h⟩ := h Rs
  have hk0 : 4 * k ≠ 0 := by omega
  obtain ⟨δ₀, hδ₀⟩ : ∃ δ₀ : ℝ, δ₀ = (2 / Kst) ^ (((4 * k : ℕ) : ℝ)⁻¹) := ⟨_, rfl⟩
  have hδp : δ₀ ^ (4 * k) = 2 / Kst := by
    rw [hδ₀]
    exact Real.rpow_inv_natCast_pow (by positivity) hk0
  refine ⟨δ₀, by rw [hδ₀]; positivity, fun S hSk hδ hle l _ d s hm hP hD hSh hF => ?_⟩
  have e1 : S.sc.orders = {k} := by rw [← hSk]; rfl
  have e2 : S.sc.dw k s = S.δ := rfl
  have h1 : Kst * S.δ ^ (4 * k) ≤ 4 := by
    have h2 : S.δ ^ (4 * k) ≤ 2 / Kst := hδp ▸ pow_le_pow_left₀ hδ.le hle _
    rw [le_div_iff₀ hK] at h2
    linarith
  exact h l S.sc d s e1 (by rw [e2]; exact hδ) (by rw [e2]; exact h1) hm hP hD
    (by rw [e2]; exact hSh) hF

end AndersonEdge
