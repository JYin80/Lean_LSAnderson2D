module

public import Anderson2D.Unif.Uniform
public import Anderson2D.Unif.Returns
public import Anderson2D.Unif.LegTrack
public import Anderson2D.Return.Localize
public import Anderson2D.Return.TransferData
public import Anderson2D.Host.Resolvent
public import Anderson2D.Flow.BaseRoot
public import Anderson2D.Flow.Root
public import Anderson2D.Flow.StopRun

/-!
# The run adapter of the joint lemma

At a return of the uniform run: before the joint stop the leg in force is alive through the
return node, and on the common event of the uniform estimates the incoming state is the positive
root with the entry, `Im ν` and row-sum bounds that Lemma 14 [re:joint] reads; functions
measurable for the past are constant on the fibres of the block coupling.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid

noncomputable section

namespace Anderson2D.Return

variable {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

/-- Before the joint stop, the leg in force at `ret i − 1` is
alive through the return node `ret i`, for every run and every `i ≥ 1`. -/
theorem jointRun_alive_of_uStop (R : Unif.LegRun l n Ωs) (hOK : R.OK)
    (ω : GridSpace (Site l) n Ωs) (i : ℕ) (hi : 1 ≤ i) (hu : R.ret i - R.ret 0 ≤ R.uStop ω) :
    R.AliveTo ω (R.legIdx (R.ret i - 1)) (R.ret i) := by
  have hlt : R.ret 0 < R.ret i := hOK.1 (by omega)
  set j := R.ret i - R.ret 0 - 1 with hj
  have hjmax : j ≤ min (R.ret (R.J + 1)) n - R.ret 0 := by
    have := firstBad_le (fun j ω => ¬ R.AliveTo ω (R.legIdx (R.ret 0 + j)) (R.ret 0 + j + 1))
      (min (R.ret (R.J + 1)) n - R.ret 0) ω
    unfold Unif.LegRun.uStop at hu
    omega
  have hnot : ¬ firstBad (fun j ω => ¬ R.AliveTo ω (R.legIdx (R.ret 0 + j)) (R.ret 0 + j + 1))
      (min (R.ret (R.J + 1)) n - R.ret 0) ω ≤ j := by
    unfold Unif.LegRun.uStop at hu
    omega
  rw [firstBad_le_iff] at hnot
  push Not at hnot
  have h := hnot.2 j le_rfl hjmax
  have e1 : R.ret 0 + j = R.ret i - 1 := by omega
  have e2 : R.ret 0 + j + 1 = R.ret i := by omega
  rw [e2, e1] at h
  exact h

omit [NeZero l] in
/-- The entries of `H₀ + diag Z` off the diagonal are those of `H₀`. -/
private theorem jointRun_offDiag (H0 : Matrix (Site l) (Site l) ℂ) (Z : Site l → ℝ)
    {x z : Site l} (h : x ≠ z) : respHam' H0 Z x z = H0 x z := by
  rw [respHam', Matrix.add_apply, diagonal_apply_ne _ h, add_zero]

omit [NeZero l] in
/-- `H₀ + diag Z` is real symmetric when `H₀` is. -/
private theorem jointRun_realSym {H0 : Matrix (Site l) (Site l) ℂ} (hH : RealSym H0)
    (Z : Site l → ℝ) : RealSym (respHam' H0 Z) := by
  refine ⟨hH.1.add (isHermitian_diagonal_of_self_adjoint _
    (funext fun x => Complex.conj_ofReal (Z x))), fun x z => ?_⟩
  by_cases h : x = z
  · subst h
    simp [respHam', hH.2 x x]
  · rw [jointRun_offDiag H0 Z h, hH.2 x z]

/-- At return `i ≥ 1`, on the active event of leg `i − 1` at
`ret i` and the common event of the uniform estimates, the incoming state is the positive root of
(4.2) at `E = 0` for `H = H₀^{(i−1)} + diag Z_{ret i}` with resolvent `G`, entries `≤ e^{α_ret T}`,
`Im ν ≥ e^{−α_ret T}`, and the range and off-diagonal row sums of the base bound those of `H`. -/
theorem joint_run_good (R : Unif.LegRun l n Ωs) (hOK : R.OK) (hE : (R.leg 0).E = 0) (i : ℕ)
    (hi : 1 ≤ i) (ω : GridSpace (Site l) n Ωs) (cg : Spatial.CellGrid l) (N : ℕ)
    (Δ : ℕ → Matrix (Site l) (Site l) ℂ) (αret T q Hn An : ℝ) (nn m₀ : ℕ) (S : ℕ → ℝ) (m : ℂ)
    (ρ₀ e Kpol : ℝ) (hKpol : 0 ≤ Kpol) (hbase : RealSym ((R.leg (i - 1)).H0 ω))
    (hact : ((R.leg (i - 1)).st ω (R.ret i - R.ret (i - 1))).1 = true ∧
      ((R.leg (i - 1)).st ω (R.ret i - R.ret (i - 1))).2 ∈
        (R.leg (i - 1)).guard ω ((R.leg (i - 1)).k₀ + (R.ret i - R.ret (i - 1))))
    (hgood : Unif.UnifGood (R.datAt ω (i - 1) (R.ret i)) cg N Δ αret T q Hn An nn m₀ S m ρ₀ e)
    (hD5 : HopRange ((R.leg (i - 1)).H0 ω) Kpol) :
    let d := R.datAt ω (i - 1) (R.ret i)
    let H := respHam' ((R.leg (i - 1)).H0 ω) ((R.leg (i - 1)).st ω (R.ret i - R.ret (i - 1))).2
    RealSym H ∧ IsPositiveRoot H 0 d.β d.ν ∧ d.G = Host.green H d.β d.ν ∧
      (∀ x z, ‖d.G x z‖ ≤ Real.exp (αret * T)) ∧
      (∀ x, (Real.exp (αret * T))⁻¹ ≤ (d.ν x).im) ∧
      Host.RangeLe H Kpol ∧ JointOffRowSumLe H Kpol := by
  intro d H
  have hE' : (R.leg (i - 1)).E = 0 := by rw [(hOK.2.2.1 (i - 1)).1, hE]
  have hdom : (((R.leg (i - 1)).st ω (R.ret i - R.ret (i - 1))).2,
      (R.leg (i - 1)).t (R.ret i - R.ret (i - 1))) ∈
        rootDomain' ((R.leg (i - 1)).H0 ω) (R.leg (i - 1)).E (R.leg (i - 1)).γ := hact.2.1
  have hν : d.ν = (show ∃ ν q, _ from hdom).choose := by
    change rootField' _ _ _ _ = _
    unfold rootField'
    rw [dite_eq_left_of_eq_true (eq_true hdom)]
  have hroot : IsPositiveRoot H 0 d.β d.ν := by
    obtain ⟨q', hq'⟩ := (show ∃ ν q, _ from hdom).choose_spec
    have h : IsPositiveRoot H (R.leg (i - 1)).E d.β d.ν := by
      rw [hν]
      exact hq'.1
    rwa [hE'] at h
  have hcap : ∀ x x' z, max 2 (max (‖d.ν x‖ + 1 / d.y x) ‖d.G x' z‖) ≤ Real.exp (αret * T) :=
    hgood.1
  refine ⟨jointRun_realSym hbase _, hroot, ?_, fun x z => ?_, fun x => ?_, fun x z h => ?_,
    fun x => ?_⟩
  · change (fieldPencil H (R.leg (i - 1)).E d.β d.ν)⁻¹ = (fieldPencil H 0 d.β d.ν)⁻¹
    rw [hE']
  · exact (le_max_right _ _).trans ((le_max_right _ _).trans (hcap x x z))
  · have h1 : ‖d.ν x‖ + 1 / (d.ν x).im ≤ Real.exp (αret * T) :=
      (le_max_left _ _).trans ((le_max_right _ _).trans (hcap x x x))
    rw [inv_le_comm₀ (Real.exp_pos _) (hroot.2.2 x), ← one_div]
    linarith [norm_nonneg (d.ν x)]
  · have hne : x ≠ z := by
      rintro rfl
      have h0 : torusDist x x = 0 := by simp [torusDist, cyclicDist]
      rw [h0, Nat.cast_zero] at h
      linarith
    exact (jointRun_offDiag _ _ hne).trans (hD5.1 x z h)
  · exact (Finset.sum_congr rfl fun z hz => congrArg norm
      (jointRun_offDiag _ _ (Finset.ne_of_mem_erase hz).symm)).trans_le (hD5.2 x)

/-! ### A coherent run with one return on the side-2 torus

`𝔪 = 1`, `E = 0`, base matrix `A`, return nodes `ret i = 1 + i`, one component `(1/10)e₀e₀ᵀ`
at the end of each leg. The history moves the constant potential from `−483944/437171` at
`β = 3021525/3060197` to `−513/529` at `β = 1025/1058`. -/

section Witness

open Anderson2D.Spatial

/-- The states used below: data on the side-2 torus with `𝔪 = 1`, constant mass `c₀ ≥ 1/16`,
`h ∈ [1/2, 1]`, the analytic gap `49/50`, and `C` a symmetric contraction with `∫ D = 1`. -/
structure JointRun_Flat (d : RespData 2) (c0 : ℝ) : Prop where
  /-- `𝔪 = 1`. -/
  m_eq : d.m = 1
  /-- `h ≥ 1/2`. -/
  h_lo : 1 / 2 ≤ d.h
  /-- `h ≤ 1`. -/
  h_hi : d.h ≤ 1
  /-- The masses are constant. -/
  mass_eq : ∀ a, d.mass a = c0
  /-- `c₀ ≥ 1/16`. -/
  c0_lo : 1 / 16 ≤ c0
  /-- `c₀ ≤ 1`. -/
  c0_hi : c0 ≤ 1
  /-- The analytic gap `49/50`. -/
  gap : AnalyticGap (analyticQ d.G d.β) (49 / 50)
  /-- `C` is symmetric. -/
  symm : d.Cᵀ = d.C
  /-- `C` is a contraction. -/
  contr : OpNormLe d.C 1
  /-- `∫ D = 1`. -/
  sum_D : ∀ a, ∑ b, d.mass b * d.D a b = 1

variable {d : RespData 2} {c0 : ℝ}

/-- `0 ≤ D_ab ≤ 16` at these states. -/
private theorem JointRun_Flat.D_le (hd : JointRun_Flat d c0) (a b : Site 2) :
    0 ≤ d.D a b ∧ d.D a b ≤ 16 := by
  have hc := hd.c0_lo
  have hD0 : ∀ a b, 0 ≤ d.D a b := fun a b =>
    div_nonneg (sq_nonneg _) (by rw [hd.mass_eq, hd.mass_eq, hd.m_eq]; positivity)
  refine ⟨hD0 a b, ?_⟩
  have h1 : d.mass b * d.D a b ≤ 1 := by
    rw [← hd.sum_D a]
    exact Finset.single_le_sum (f := fun b => d.mass b * d.D a b)
      (fun b _ => mul_nonneg (by rw [hd.mass_eq]; linarith) (hD0 a b)) (Finset.mem_univ b)
  rw [hd.mass_eq] at h1
  nlinarith [hD0 a b]

end Witness

end Anderson2D.Return
