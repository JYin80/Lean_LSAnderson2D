module

public import Anderson2D.Evol.TypicalMixtureSteps

/-!
# The mixture estimate (13.27) of §13.6

Doob's `L²` maximal inequality for a nonnegative submartingale on the grid, and the mixture
estimate (13.27) for the coefficients stopped at a translation-invariant stop.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Warm Anderson2D.Free
open Anderson2D.Fourier

noncomputable section

namespace Anderson2D.Evol

/-! ### Norms in `μ` and Borel measurability -/

section Helpers

variable {l : ℕ} [NeZero l]

/-- `‖f‖_{2,μ}² = η∑|f|²`. -/
private theorem tm_mu2 {η : ℝ} (hη : 0 ≤ η) (f : Site l → ℂ) :
    muNorm l η 2 f ^ 2 = η * ∑ x, ‖f x‖ ^ 2 := by
  rw [muNorm]
  simp only [Real.rpow_two]
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  norm_num

/-- `‖f‖_{4,μ}⁴ = η∑|f|⁴`. -/
private theorem tm_mu4 {η : ℝ} (hη : 0 ≤ η) (f : Site l → ℂ) :
    muNorm l η 4 f ^ 4 = η * ∑ x, ‖f x‖ ^ 4 := by
  rw [muNorm]
  have e : ∀ x, ‖f x‖ ^ (4 : ℝ) = ‖f x‖ ^ 4 := fun x => by
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  simp only [e]
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  norm_num

/-- The norm `‖f‖_{q,μ}` is continuous for `q > 0`. -/
private theorem tm_muNorm_continuous (η q : ℝ) (hq : 0 < q) :
    Continuous fun f : Site l → ℂ => muNorm l η q f := by
  unfold muNorm
  exact (continuous_const.mul (continuous_finsetSum _ fun x _ =>
    (continuous_apply x).norm.rpow_const fun _ => Or.inr hq.le)).rpow_const
    fun _ => Or.inr (one_div_nonneg.2 hq.le)

/-- Complex matrix inversion is Borel. -/
private theorem tm_meas_inv {α : Type*} [MeasurableSpace α]
    {M : α → Matrix (Site l) (Site l) ℂ} (h : Measurable M) : Measurable fun a => (M a)⁻¹ := by
  have e : (fun A : Matrix (Site l) (Site l) ℂ => A⁻¹) =
      fun A => Ring.inverse A.det • A.adjugate := by
    funext A
    rw [Matrix.inv_def]
  have hi : Measurable (fun A : Matrix (Site l) (Site l) ℂ => A⁻¹) := by
    rw [e]
    simp only [Ring.inverse_eq_inv']
    exact ((continuous_id.matrix_det).measurable.inv).smul
      (continuous_id.matrix_adjugate).measurable
  exact hi.comp h

omit [NeZero l] in
/-- An entry of a Borel matrix function is Borel. -/
private theorem tm_meas_entry {α : Type*} [MeasurableSpace α]
    {M : α → Matrix (Site l) (Site l) ℂ} (h : Measurable M) (a b : Site l) :
    Measurable fun q => M q a b :=
  (measurable_pi_apply b).comp ((measurable_pi_apply a).comp h)

omit [NeZero l] in
/-- A matrix function with Borel entries is Borel. -/
private theorem tm_meas_of {α : Type*} [MeasurableSpace α] {f : α → Site l → Site l → ℂ}
    (h : ∀ a b, Measurable fun q => f q a b) : Measurable fun q => (of (f q) : Matrix _ _ ℂ) :=
  measurable_pi_iff.mpr fun a => measurable_pi_iff.mpr fun b => h a b

/-- The product of Borel matrix functions is Borel. -/
private theorem tm_meas_mul {α : Type*} [MeasurableSpace α]
    {A B : α → Matrix (Site l) (Site l) ℂ} (hA : Measurable A) (hB : Measurable B) :
    Measurable fun q => A q * B q := by
  have : SecondCountableTopology (Matrix (Site l) (Site l) ℂ) :=
    inferInstanceAs (SecondCountableTopology (Site l → Site l → ℂ))
  exact continuous_mul.measurable2 hA hB

/-- The difference of Borel matrix functions is Borel. -/
private theorem tm_meas_sub {α : Type*} [MeasurableSpace α]
    {A B : α → Matrix (Site l) (Site l) ℂ} (hA : Measurable A) (hB : Measurable B) :
    Measurable fun q => A q - B q := by
  have : SecondCountableTopology (Matrix (Site l) (Site l) ℂ) :=
    inferInstanceAs (SecondCountableTopology (Site l → Site l → ℂ))
  exact continuous_sub.measurable2 hA hB

/-- `𝒵` of (13.21) [cl:physical] is a Borel function of the resolvent and the field, at fixed
`𝔪` and `β`. -/
private theorem tm_physZ_measurable {α : Type*} [MeasurableSpace α] (N β Y : ℝ)
    {G : α → Matrix (Site l) (Site l) ℂ} {ν : α → Site l → ℂ} (hG : Measurable G)
    (hν : Measurable ν) :
    Measurable fun q => physZ (⟨N, β, G q, ν q⟩ : RespData l) Y := by
  have : SecondCountableTopology (Matrix (Site l) (Site l) ℂ) :=
    inferInstanceAs (SecondCountableTopology (Site l → Site l → ℂ))
  set d : α → RespData l := fun q => ⟨N, β, G q, ν q⟩ with hd
  change Measurable fun q => physZ (d q) Y
  have hGd : Measurable fun q => (d q).G := hG
  have hm : ∀ q, (d q).m = N := fun q => rfl
  have hβ : ∀ q, (d q).β = β := fun q => rfl
  have hy : ∀ a, Measurable fun q => (d q).y a := fun a =>
    Complex.measurable_im.comp ((measurable_pi_apply a).comp hν)
  have hmass : ∀ a, Measurable fun q => (d q).mass a := fun a => by
    simp only [RespData.mass, RespData.h, hm, hβ]
    exact measurable_const.mul ((hy a).pow_const 2)
  have hC : ∀ a b, Measurable fun q => (d q).C a b := fun a b => by
    simp only [RespData.C, of_apply, hβ]
    have := tm_meas_entry hGd a b
    have h1 := (Real.continuous_sqrt.measurable.comp (hy a))
    have h2 := (Real.continuous_sqrt.measurable.comp (hy b))
    fun_prop
  have hCm : Measurable fun q => (d q).C := tm_meas_of hC
  have hQd : Measurable fun q => (d q).Qd := by
    refine tm_meas_of fun a b => ?_
    simp only [hβ]
    have := tm_meas_entry hGd a b
    have := hy a
    have := hy b
    fun_prop
  have hS : Measurable fun q => (d q).S := tm_meas_inv (tm_meas_sub measurable_const hQd)
  have hZ : ∀ j, Measurable fun q => (d q).Zdir j := fun j => by
    refine measurable_pi_iff.mpr fun a => ?_
    simp only [RespData.Zdir, hm]
    split_ifs
    · have := hmass j
      fun_prop
    · exact measurable_const
  have hu : ∀ j, Measurable fun q => (d q).u j := fun j => by
    simp only [RespData.u]
    exact ((Continuous.matrix_mulVec continuous_fst continuous_snd).measurable.comp
      ((tm_meas_mul hS hQd).prodMk (hZ j))).neg
  have hdiag : ∀ {w : α → Site l → ℂ}, Measurable w → Measurable fun q => diagonal (w q) :=
    fun hw => (continuous_id.matrix_diagonal).measurable.comp hw
  have hB : Measurable fun q => (d q).B := by
    simp only [RespData.B]
    refine Finset.measurable_sum _ fun j _ => ?_
    exact tm_meas_sub (tm_meas_sub
      (tm_meas_mul (tm_meas_mul (hdiag (hu j)) hCm) (hdiag (hu j)))
      (tm_meas_mul (tm_meas_mul (hdiag (hZ j)) hCm) (hdiag (hu j))))
      (tm_meas_mul (tm_meas_mul (hdiag (hu j)) hCm) (hdiag (hZ j)))
  have hgd : Measurable fun q => (d q).gd := by
    refine measurable_pi_iff.mpr fun a => ?_
    simp only [RespData.gd, hm]
    have := tm_meas_entry (tm_meas_mul (tm_meas_mul hCm hB) hCm) a a
    have := hmass a
    fun_prop
  have hv : Measurable fun q => (d q).v := by
    simp only [RespData.v]
    exact (Continuous.matrix_mulVec continuous_fst continuous_snd).measurable.comp (hS.prodMk hgd)
  have hAQ : Measurable fun q => analyticQ (d q).G (d q).β := by
    refine tm_meas_of fun a b => ?_
    simp only [hβ]
    have := tm_meas_entry hGd a b
    fun_prop
  have hPS : Measurable fun q => physS (d q) := tm_meas_inv (tm_meas_sub measurable_const hAQ)
  have hZ0 : Measurable fun q => physZ0 (d q) Y := by
    simp only [physZ0]
    refine (continuous_const_smul ((Y⁻¹ : ℝ) : ℂ)).measurable.comp ?_
    refine measurable_pi_iff.mpr fun a => measurable_pi_iff.mpr fun b => ?_
    have h1 := tm_meas_entry hGd a b
    have h2 := tm_meas_entry (tm_meas_sub (B := fun _ => (1 : Matrix (Site l) (Site l) ℂ))
      (tm_meas_mul hPS hPS) measurable_const) a b
    exact h1.mul h2
  have hW : Measurable fun q => fun a => (((d q).y a / Y : ℝ) : ℂ) * (d q).v a := by
    refine measurable_pi_iff.mpr fun a => ?_
    have := hy a
    have := (measurable_pi_apply a).comp hv
    fun_prop
  simp only [physZ]
  exact continuous_add.measurable2 hZ0 (hdiag hW)

/-- The resolvent `(H(Z) − E − a_sν)⁻¹` is a Borel function of `(Z, ν)` at fixed `a_s`. -/
private theorem tm_pencil_measurable (E β : ℝ) :
    Measurable fun q : (Site l → ℝ) × (Site l → ℂ) => (fieldPencil (respHam q.1) E β q.2)⁻¹ := by
  have hP : Continuous fun q : (Site l → ℝ) × (Site l → ℂ) =>
      fieldPencil (respHam q.1) E β q.2 := by
    simp only [fieldPencil, respHam]
    fun_prop
  exact tm_meas_inv hP.measurable

variable {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

omit [NeZero l] in
/-- The native diagonal at a node `j ≤ k` is measurable for the past at `k`. -/
private theorem tm_gridX_past (g : GridNodes n) (γ : ℝ) {j k : ℕ} (hjk : j ≤ k) :
    Measurable[gridPast k]
      (fun (ω : GridSpace (Site l) n Ωs) (x : Site l) => gridX g γ j ω x) := by
  let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast k
  refine Measurable.of_eval fun x => ?_
  unfold gridX
  refine Finset.measurable_sum _ fun i _ => ?_
  split_ifs with h
  · have hi : Measurable (fun ω : GridSpace (Site l) n Ωs => ω.2.1 i) :=
      Measurable.of_comap_le
        (le_sup_of_le_right (le_iSup₂_of_le i (lt_of_lt_of_le h hjk) le_rfl))
    exact ((measurable_pi_apply x).comp hi).const_mul _
  · exact measurable_const

/-- The resolvent `G̃` and the field `ν` at node `k` are measurable for the past at `k`. -/
private theorem tm_data_past (E 𝔪 ρ : ℝ) (m : ℂ) (g : GridNodes n) (k : ℕ) :
    Measurable[gridPast k] (fun ω : GridSpace (Site l) n Ωs => (typData E 𝔪 ρ m g ω k).G) ∧
      Measurable[gridPast k]
        (fun ω : GridSpace (Site l) n Ωs => (rootPath E (1 / 𝔪) ρ m g ω k).getD 0) := by
  let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast k
  have hX : Measurable fun ω : GridSpace (Site l) n Ωs => gridX g (1 / 𝔪) k ω :=
    tm_gridX_past g _ le_rfl
  have hν : Measurable fun ω : GridSpace (Site l) n Ωs => (rootPath E (1 / 𝔪) ρ m g ω k).getD 0 :=
    (rootPath_measurable (l := l) (Ωs := Ωs) E (1 / 𝔪) ρ m g k).2
  refine ⟨?_, hν⟩
  have e : (fun ω : GridSpace (Site l) n Ωs => (typData E 𝔪 ρ m g ω k).G) =
      (fun q : (Site l → ℝ) × (Site l → ℂ) =>
        (fieldPencil (respHam q.1) E (remVar (1 / 𝔪) (gridTime g k)) q.2)⁻¹) ∘
      (fun ω => (gridX g (1 / 𝔪) k ω, (rootPath E (1 / 𝔪) ρ m g ω k).getD 0)) := by
    funext ω
    rfl
  rw [e]
  exact (tm_pencil_measurable (l := l) E (remVar (1 / 𝔪) (gridTime g k))).comp (hX.prodMk hν)

/-- The drift `D₁` at node `k` is measurable for the past at `k`. -/
private theorem tm_drift_past (E 𝔪 ρ : ℝ) (m : ℂ) (g : GridNodes n) (k : ℕ) :
    Measurable[gridPast k] fun ω : GridSpace (Site l) n Ωs => typDrift E 𝔪 ρ m g ω k := by
  let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast k
  obtain ⟨hG, hν⟩ := tm_data_past (Ωs := Ωs) (l := l) E 𝔪 ρ m g k
  have hZ := tm_physZ_measurable 𝔪 (remVar (1 / 𝔪) (gridTime g k)) m.im hG hν
  exact (continuous_const_smul _).measurable.comp (tm_meas_mul (tm_meas_mul hG hZ) hG)

omit [NeZero l] [∀ k, MeasurableSpace (Ωs k)] in
/-- The native diagonal at node `0` vanishes. -/
private theorem tm_gridX0 (g : GridNodes n) (γ : ℝ) (ω : GridSpace (Site l) n Ωs) :
    gridX g γ 0 ω = 0 := by
  funext x
  simp [gridX]

end Helpers

/-! ### Grid times -/

/-- The node times are nonnegative, increasing, and at most the horizon. -/
private theorem tm_gridTime {n : ℕ} (g : GridNodes n) :
    Monotone (gridTime g) ∧ (∀ k, 0 ≤ gridTime g k) ∧ ∀ k, gridTime g k ≤ g.time (Fin.last n) := by
  have hmono : Monotone (gridTime g) := fun j k hjk =>
    g.strictMono.monotone (Fin.mk_le_mk.2 (min_le_min_right n hjk))
  refine ⟨hmono, fun k => ?_, fun k => g.strictMono.monotone (Fin.le_last _)⟩
  have h0 : gridTime g 0 = 0 := by
    simp only [gridTime, Nat.zero_min]
    exact g.time_zero
  rw [← h0]
  exact hmono (Nat.zero_le k)

/-- The time of node `0` is `0`. -/
private theorem tm_gridTime0 {n : ℕ} (g : GridNodes n) : gridTime g 0 = 0 := by
  simp only [gridTime, Nat.zero_min]
  exact g.time_zero

/-- A node `k ≤ k_{T₀}` with `T₀ ≥ 1` has `s_k ≤ log T₀`, and `k_{T₀} ≤ n`. -/
private theorem tm_nodeT0 {n : ℕ} (g : GridNodes n) {T₀ : ℝ} (hT₀ : 1 ≤ T₀) {k : ℕ}
    (hk : k ≤ nodeT0 g T₀) : gridTime g k ≤ Real.log T₀ ∧ k ≤ n := by
  classical
  have hne : ((Finset.range (n + 1)).filter fun k => gridTime g k ≤ Real.log T₀).Nonempty :=
    ⟨0, Finset.mem_filter.2 ⟨by simp, by rw [tm_gridTime0]; exact Real.log_nonneg hT₀⟩⟩
  obtain ⟨j, hj, hjs⟩ := Finset.exists_mem_eq_sup _ hne id
  have hkj : k ≤ j := by
    have e : nodeT0 g T₀ = ((Finset.range (n + 1)).filter fun k =>
        gridTime g k ≤ Real.log T₀).sup id := by
      unfold nodeT0
      congr
    rw [e, hjs] at hk
    exact hk
  refine ⟨((tm_gridTime g).1 hkj).trans (Finset.mem_filter.1 hj).2, ?_⟩
  have := Finset.mem_range.1 (Finset.mem_filter.1 hj).1
  omega

/-- A step `Δs_t` of the grid is positive and at most the mesh, and the step variance `v_t`
satisfies `|v_t − a_{s_t}Δs_t| ≤ a_{s_t}Δs_t²/2`. -/
private theorem tm_step {n : ℕ} (g : GridNodes n) {γ : ℝ} (hγ : 0 ≤ γ) {t : ℕ} (ht : t < n) :
    0 < gridTime g (t + 1) - gridTime g t ∧ gridTime g (t + 1) - gridTime g t ≤ g.mesh ∧
      |g.stepVarN γ t - remVar γ (gridTime g t) * (gridTime g (t + 1) - gridTime g t)| ≤
        remVar γ (gridTime g t) * (gridTime g (t + 1) - gridTime g t) ^ 2 / 2 := by
  have e1 : gridTime g t = g.time (⟨t, ht⟩ : Fin n).castSucc := by
    simp only [gridTime, min_eq_left ht.le]
    rfl
  have e2 : gridTime g (t + 1) = g.time (⟨t, ht⟩ : Fin n).succ := by
    simp only [gridTime, min_eq_left (Nat.succ_le_of_lt ht)]
    rfl
  have e3 : g.stepVarN γ t = g.stepVar γ ⟨t, ht⟩ := by
    simp only [GridNodes.stepVarN, ht, dif_pos]
  rw [e1, e2, e3]
  obtain ⟨h1, h2⟩ := stepVar_sub_le g hγ ⟨t, ht⟩
  refine ⟨sub_pos.2 (g.strictMono (Fin.castSucc_lt_succ)), ?_, ?_⟩
  · exact le_ciSup (f := fun k : Fin n => g.time k.succ - g.time k.castSucc)
      (Set.finite_range _).bddAbove ⟨t, ht⟩
  · rw [abs_sub_comm, abs_of_nonneg h1]
    exact h2

/-! ### The free state -/

section Free

variable {l : ℕ} [NeZero l]

/-- The free root is a positive root of (4.2) at the state `(0, 0)`, where `G̃ = F`. -/
private theorem tm_root0 (E γ : ℝ) (hγ : 0 < γ) (m : ℂ) (hm : FreeRoot l E γ m) :
    IsPositiveRoot (respHam (0 : Site l → ℝ)) E (remVar γ 0) (fun _ => m) ∧
      (fieldPencil (respHam (0 : Site l → ℝ)) E (remVar γ 0) (fun _ => m))⁻¹ =
        freeKernel l ((E : ℂ) + (γ : ℂ) * m) := by
  obtain ⟨hz, hroot⟩ := hm
  set z : ℂ := E + γ * m with hzdef
  have hpen : fieldPencil (respHam (0 : Site l → ℝ)) E (remVar γ 0) (fun _ => m) =
      hopping l - z • (1 : Matrix (Site l) (Site l) ℂ) := by
    simp only [fieldPencil, respHam, remVar, neg_zero, Real.exp_zero, mul_one]
    ext a b
    by_cases h : a = b
    · subst h
      simp [hzdef]
      ring
    · simp [h]
  have hK := hopping_sub_smul_mul_freeKernel (L := l) z hz.ne'
  have hinv : (fieldPencil (respHam (0 : Site l → ℝ)) E (remVar γ 0) (fun _ => m))⁻¹ =
      freeKernel l z := by
    rw [hpen]
    exact Matrix.inv_eq_right_inv hK
  refine ⟨⟨?_, fun x => ?_, fun x => ?_⟩, hinv⟩
  · rw [hpen]
    exact Matrix.isUnit_det_of_right_inverse hK
  · rw [hinv, freeKernel_diag]
    exact hroot
  · have h1 : z.im = γ * m.im := by simp [hzdef]
    rw [h1] at hz
    exact pos_of_mul_pos_right hz hγ.le

/-- The margin of (13.3) holds at the origin `(0, 0)` with the free root. -/
private theorem tm_origin (𝔪 : ℝ) (h𝔪 : 0 < 𝔪) (E : ℝ) (m : ℂ) (cg Cg : ℝ) (hcg : 0 < cg)
    (hm : FreeRoot l E (1 / 𝔪) m) (hgap : FreeGapHyp l 𝔪 E m cg Cg) :
    comparisonNode_margin E 𝔪 cg m ((0 : Site l → ℝ), 0) fun _ => m := by
  obtain ⟨hUT, hU0, hUP, hUdet⟩ := refU_facts 𝔪 h𝔪 l E m cg Cg hcg hm hgap 0 le_rfl
  set d0 := clData E (1 / 𝔪) m.im ((0 : Site l → ℝ), 0) (fun _ => m) with hd0
  have hU : refU d0.Lap (d0.β / d0.m) 0 = offConstInv d0.Lap := by simp [refU]
  have hUP' : refU d0.Lap (d0.β / d0.m) 0 + constProj = (d0.Lap + constProj)⁻¹ := by
    rw [hU, offConstInv, sub_add_cancel]
  have hLdet : IsUnit (d0.Lap + constProj).det := by
    rw [hUP'] at hUdet
    exact isUnit_nonsing_inv_det_iff.mp hUdet
  have hRL : refL d0.Lap (d0.β / d0.m) 0 = d0.Lap := by
    rw [refL, offConstInv, hUP', Matrix.nonsing_inv_nonsing_inv _ hLdet, add_sub_cancel_right]
  have hL0 : ∀ f : Site l → ℝ, 0 ≤ f ⬝ᵥ (d0.Lap *ᵥ f) := fun f => by
    obtain ⟨-, W, -, hW, -, hWW, -⟩ := offConst_sqrt hUT hU0 hUP hUdet
    rw [show offConstInv (refU d0.Lap (d0.β / d0.m) 0) = d0.Lap from hRL] at hWW
    rw [← hWW, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, hW]
    exact Finset.sum_nonneg fun x _ => mul_self_nonneg _
  have hr := (tm_root0 (l := l) E (1 / 𝔪) (by positivity) m hm).1
  refine ⟨hr, ?_, ?_, ?_, ?_⟩
  · refine ciSup_le fun x => ?_
    simp [clData]
  · have e : refQ (analyticQ d0.G d0.β) 0 = analyticQ d0.G d0.β := by simp [refQ]
    change OpNormLe (analyticQ d0.G d0.β - refQ (analyticQ d0.G d0.β) 0) (min 1 cg / 8)
    rw [e, sub_self]
    intro x
    simp only [zero_mulVec, Pi.zero_apply, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, Finset.sum_const_zero]
    exact mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun a _ => sq_nonneg _)
  · change LoewnerLe ((7 / 8 : ℝ) • refL d0.Lap (d0.β / d0.m) 0) d0.Lap
    rw [hRL]
    intro f
    rw [smul_mulVec, dotProduct_smul, smul_eq_mul]
    nlinarith [hL0 f]
  · change LoewnerLe d0.Lap ((9 / 8 : ℝ) • refL d0.Lap (d0.β / d0.m) 0)
    rw [hRL]
    intro f
    rw [smul_mulVec, dotProduct_smul, smul_eq_mul]
    nlinarith [hL0 f]

/-- The continuation from a positive root `ν₀` is `ν₀` itself whenever it is defined. -/
private theorem tm_cont_self {E γ ρ : ℝ} (hρ : 0 ≤ ρ) {p : (Site l → ℝ) × ℝ}
    {ν₀ : Site l → ℂ} (hs : (contStep E γ ρ p ν₀).isSome)
    (hr : IsPositiveRoot (respHam p.1) E (remVar γ p.2) ν₀) : contStep E γ ρ p ν₀ = some ν₀ := by
  unfold contStep at hs ⊢
  split_ifs at hs ⊢ with h
  · congr 1
    exact (h.unique h.exists.choose_spec ⟨hr, fun x => by simpa using hρ⟩)
  · exact absurd hs (by simp)

/-- The free kernel `F = (H − z)⁻¹` at the free root is symmetric with `μ`-row sums
`η∑_j|F_ij|² = Y` and entries `|F_ab|² ≤ 𝔪`, in the window. -/
private theorem tm_free (aE : ℝ) (haE : 0 < aE) : ∃ 𝔪₀ : ℝ, ∀ 𝔪 : ℝ, 𝔪₀ ≤ 𝔪 →
    ∀ (l : ℕ) [NeZero l], 𝔪 ^ 4 ≤ (l : ℝ) → ∀ E : ℝ, |E| ≤ 𝔪 ^ (-aE) →
    ∀ m : ℂ, FreeRoot l E (1 / 𝔪) m →
    let z : ℂ := E + ((1 / 𝔪 : ℝ) : ℂ) * m
    (∀ a b, freeKernel l z b a = freeKernel l z a b) ∧
      (∀ i, z.im * ∑ j, ‖freeKernel l z i j‖ ^ 2 = m.im) ∧
      (∀ a b, ‖freeKernel l z a b‖ ^ 2 ≤ 𝔪) := by
  obtain ⟨CM, 𝔪M, -, hmom⟩ := freeKernel_moments aE haE
  refine ⟨max 𝔪M 1, fun 𝔪 h𝔪 l _ hl E hE m hm => ?_⟩
  intro z
  have h𝔪0 : 0 < 𝔪 := by linarith [le_max_right 𝔪M 1]
  obtain ⟨hroot, hinv⟩ := tm_root0 (l := l) E (1 / 𝔪) (by positivity) m hm
  have hs : ∀ a b, freeKernel l z b a = freeKernel l z a b := fun a b => by
    have h := root_resolvent_symm (gen_herm (0 : Site l → ℝ)) (gen_real 0) hroot.1 a b
    have e : ((E : ℂ) + ((1 / 𝔪 : ℝ) : ℂ) * m) = z := rfl
    rw [hinv, e] at h
    exact h
  have hcol : ∀ u, z.im * ∑ x, ‖freeKernel l z x u‖ ^ 2 = m.im := fun u =>
    (hmom 𝔪 ((le_max_left _ _).trans h𝔪) l hl E hE m hm u).1
  have hrow : ∀ i, z.im * ∑ j, ‖freeKernel l z i j‖ ^ 2 = m.im := fun i => by
    rw [← hcol i]
    simp only [hs i]
  refine ⟨hs, hrow, fun a b => ?_⟩
  have hzim : z.im = m.im / 𝔪 := by
    simp only [z, Complex.add_im, Complex.ofReal_im, zero_add, Complex.im_ofReal_mul]
    ring
  have hz : 0 < z.im := hm.1
  have h1 : ‖freeKernel l z a b‖ ^ 2 ≤ ∑ j, ‖freeKernel l z a j‖ ^ 2 :=
    Finset.single_le_sum (f := fun j => ‖freeKernel l z a j‖ ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ b)
  have h2 : ∑ j, ‖freeKernel l z a j‖ ^ 2 = 𝔪 := by
    have := hrow a
    rw [hzim] at this hz
    have hY : 0 < m.im := by
      have := mul_pos hz h𝔪0
      rwa [div_mul_cancel₀ _ h𝔪0.ne'] at this
    field_simp at this
    nlinarith
  linarith

end Free


/-! ### Measurability of the reached and live nodes -/

section Reach

variable {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

/-- The resolvent `(H(Z) − E − a_sν)⁻¹` is a Borel function of `((Z, s), ν)`. -/
private theorem tm_pencil_meas2 (E γ : ℝ) :
    Measurable fun q : ((Site l → ℝ) × ℝ) × (Site l → ℂ) =>
      (fieldPencil (respHam q.1.1) E (remVar γ q.1.2) q.2)⁻¹ := by
  have hP : Continuous fun q : ((Site l → ℝ) × ℝ) × (Site l → ℂ) =>
      fieldPencil (respHam q.1.1) E (remVar γ q.1.2) q.2 := by
    simp only [fieldPencil, respHam, remVar]
    fun_prop
  exact tm_meas_inv hP.measurable

/-- If the node tests are measurable for the past and `τ` is a stopping index from node `0`,
then the event that node `k` is reached is measurable for the past at `k`. -/
private theorem tm_reach_meas {E 𝔪 cg ρ : ℝ} {m : ℂ} {g : GridNodes n} {Lb r : ℝ}
    {τ : GridSpace (Site l) n Ωs → ℕ}
    (hnode : ∀ k, MeasurableSet[gridPast k]
      {ω : GridSpace (Site l) n Ωs | typNode E 𝔪 cg ρ m g Lb Lb Lb ω k})
    (hτ : IsStopIdx 0 τ) (k : ℕ) :
    MeasurableSet[gridPast k] {ω | typReach E 𝔪 cg ρ m g Lb Lb Lb r τ ω k} := by
  let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast k
  have hA : MeasurableSet {ω : GridSpace (Site l) n Ωs | ∀ j < k,
      typNode E 𝔪 cg ρ m g Lb Lb Lb ω j ∧
        ‖gridX g (1 / 𝔪) (j + 1) ω - gridX g (1 / 𝔪) j ω‖ + (gridTime g (j + 1) - gridTime g j) <
          r} := by
    have e : {ω : GridSpace (Site l) n Ωs | ∀ j < k,
        typNode E 𝔪 cg ρ m g Lb Lb Lb ω j ∧
          ‖gridX g (1 / 𝔪) (j + 1) ω - gridX g (1 / 𝔪) j ω‖ +
            (gridTime g (j + 1) - gridTime g j) < r} =
        ⋂ j ∈ Finset.range k, ({ω | typNode E 𝔪 cg ρ m g Lb Lb Lb ω j} ∩
          {ω | ‖gridX g (1 / 𝔪) (j + 1) ω - gridX g (1 / 𝔪) j ω‖ +
            (gridTime g (j + 1) - gridTime g j) < r}) := by
      ext ω
      simp
    rw [e]
    refine Finset.measurableSet_biInter _ fun j hj => ?_
    have hjk : j < k := Finset.mem_range.1 hj
    refine (gridPast_mono hjk.le _ (hnode j)).inter ?_
    have h1 : Measurable fun ω : GridSpace (Site l) n Ωs => gridX g (1 / 𝔪) (j + 1) ω :=
      tm_gridX_past g _ (by omega)
    have h2 : Measurable fun ω : GridSpace (Site l) n Ωs => gridX g (1 / 𝔪) j ω :=
      tm_gridX_past g _ hjk.le
    exact measurableSet_lt ((h1.sub h2).norm.add_const _) measurable_const
  have hB : MeasurableSet {ω : GridSpace (Site l) n Ωs | k ≤ τ ω} := by
    rcases k with _ | k
    · simp
    · have e : {ω : GridSpace (Site l) n Ωs | k + 1 ≤ τ ω} = {ω | τ ω ≤ k}ᶜ := by
        ext ω
        simp only [Set.mem_setOf_eq, Set.mem_compl_iff, not_le]
        omega
      rw [e]
      have h := hτ k
      rw [Nat.zero_add] at h
      exact (gridPast_mono (Nat.le_succ k) _ h).compl
  exact hB.inter hA

end Reach

/-! ### The maximal estimate for a fixed weight `ψ` -/

set_option maxHeartbeats 1000000 in -- the assembly of the one-step bounds along the grid
/-- The maximal estimate in the proof of (13.27) for a fixed weight: in the window, for a
stopping index `τ` from node `0`, a node `k₀ ≤ n` with `s_{k₀} ≤ T`, a mesh at most `1`, a radius
`r` inside the step ball and `ψ ≥ 0` with `ψ ≤ 2V` and `F₀ψ ≤ 2Yψ`, if `‖F₀²ψ‖²_{2,μ} ≤ Q_b` and
`E1_{live}𝒟 ≤ B_D` at every node `t < k₀` (`𝒟 = η∑_i(η∑_jψ_j|(D₁)_ij|²)²`), then the maximum
over the reached nodes `k ≤ k₀` of `X² = η∑_i(F₁ψ)_i²` has expectation at most
`8Ae^{K₁T} + 32T²(Ae^{K₁T} + B_D) + 16ηV(∑e_t)²`, with `K₁ = 3 + 324C₁²`,
`A = T(B_D + 12C₁²Q_b/Y²) + ∑_{t<k₀}e_t` and the step errors
`e_t = 200(V + 2)²K_xΔs_t^{3/2}/r²`. -/
private theorem tm_psi (aE cg Cg CL CT aρ : ℝ) (haE : 0 < aE) (hcg : 0 < cg) (hCL : 4 ≤ CL)
    (hCT : CT ≤ 7) (haρ : 19 ≤ aρ) :
    ∃ C₁ A₁ 𝔪₁ : ℝ, 1 ≤ C₁ ∧ 0 ≤ A₁ ∧ 2 ≤ 𝔪₁ ∧ ∀ 𝔪 : ℝ, 𝔪₁ ≤ 𝔪 →
    ∀ (l : ℕ) [NeZero l], 𝔪 ^ 4 ≤ (l : ℝ) → (l : ℝ) ≤ 𝔪 ^ CL →
    ∀ E : ℝ, |E| ≤ 𝔪 ^ (-aE) → ∀ m : ℂ, FreeRoot l E (1 / 𝔪) m → FreeGapHyp l 𝔪 E m cg Cg →
    ∀ (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (g : GridNodes n),
    g.time (Fin.last n) ≤ CT * Real.log 𝔪 → g.mesh ≤ 1 →
    let z : ℂ := E + ((1 / 𝔪 : ℝ) : ℂ) * m
    let η := z.im
    let F := freeKernel l z
    let V := (l : ℝ) ^ 2
    let ρ := V ^ (-aρ)
    ∀ (Lb : ℝ) (τ : GridSpace (Site l) n Ωs → ℕ), IsStopIdx 0 τ →
    ∀ k₀ : ℕ, k₀ ≤ n → ∀ T : ℝ, gridTime g k₀ ≤ T →
    ∀ r : ℝ, 0 < r → r ≤ 1 / C₁ * V ^ (-A₁) → r ≤ 1 →
    ∀ ψ : Site l → ℝ, (∀ j, 0 ≤ ψ j) → (∀ j, ψ j ≤ 2 * V) →
    (∀ i, η * ∑ j, ‖F i j‖ ^ 2 * ψ j ≤ 2 * m.im * ψ i) →
    ∀ Qb BD : ℝ, η * ∑ i, (η * ∑ j, ‖F i j‖ ^ 2 * (η * ∑ k, ‖F j k‖ ^ 2 * ψ k)) ^ 2 ≤ Qb →
    0 ≤ BD →
    (∀ t < k₀, ∃ b : GridSpace (Site l) n Ωs → ℝ, Integrable b (gridMeasure P) ∧
      (∀ ω, {ω | typLive E 𝔪 cg ρ m g Lb Lb Lb τ ω t}.indicator (fun ω =>
        η * ∑ i, (η * ∑ j, ψ j * ‖typDrift E 𝔪 ρ m g ω t i j‖ ^ 2) ^ 2) ω ≤ b ω) ∧
      ∫ ω, b ω ∂(gridMeasure P) ≤ BD) →
    let B := C₁ * V ^ A₁
    let Kr := 8 * (B + V) ^ 2 * (V * η * (2 * V))
    let Kx := Kr + V * η * (8 * Kr ^ 2)
    let e : ℕ → ℝ := fun t =>
      200 * (V + 2) ^ 2 * Kx * Real.sqrt (gridTime g (t + 1) - gridTime g t) ^ 3 / r ^ 2
    let K₁ := 3 + 324 * C₁ ^ 2
    let q := 12 * C₁ ^ 2 * Qb / m.im ^ 2
    let A := T * (BD + q) + ∑ t ∈ Finset.range k₀, e t
    let Φ : GridSpace (Site l) n Ωs → ℝ := fun ω => ⨆ k : Fin (k₀ + 1),
      {ω | typReach E 𝔪 cg ρ m g Lb Lb Lb r τ ω k}.indicator (fun ω => η * ∑ i,
        (η * ∑ j, ψ j * ‖(typData E 𝔪 ρ m g ω k).G i j - F i j‖ ^ 2) ^ 2) ω
    Integrable Φ (gridMeasure P) ∧
      ∫ ω, Φ ω ∂(gridMeasure P) ≤ 8 * A * Real.exp (K₁ * T) +
        32 * T ^ 2 * (A * Real.exp (K₁ * T) + BD) +
          16 * η * V * (∑ t ∈ Finset.range k₀, e t) ^ 2 := by
  obtain ⟨C₁, A₁, 𝔪₁, hC₁, hA₁, h𝔪₁, hSB⟩ :=
    typicalMixtureSteps_stepBounds aE cg Cg CL CT aρ haE hcg hCL hCT haρ
  obtain ⟨𝔪s, hstop⟩ := typStop_isStopIdx aE cg Cg CL CT aρ haE hcg hCL hCT haρ
  refine ⟨C₁, A₁, max 𝔪₁ 𝔪s, hC₁, hA₁, h𝔪₁.trans (le_max_left _ _), ?_⟩
  intro 𝔪 h𝔪 l _ hl hlC E hE m hm hgap n Ωs _ P _ g hT hmesh z η F V ρ Lb τ hτ k₀ hk₀ T hTk
    r hr0 hrB hr1 ψ hψ0 hψB hFψ Qb BD hQ hBD0 hBD B Kr Kx e K₁ q A Φ
  have h𝔪1 : 𝔪₁ ≤ 𝔪 := (le_max_left _ _).trans h𝔪
  have h𝔪s : 𝔪s ≤ 𝔪 := (le_max_right _ _).trans h𝔪
  have h𝔪0 : 0 < 𝔪 := by linarith
  have hγ : (0 : ℝ) ≤ 1 / 𝔪 := by positivity
  have : IsProbabilityMeasure (stdGauss (Site l)) := by unfold stdGauss; infer_instance
  have : IsProbabilityMeasure (gridMeasure (ι := Site l) (n := n) P) := by
    unfold gridMeasure; infer_instance
  set μ := gridMeasure (ι := Site l) (n := n) P with hμ
  have hη : 0 < η := hm.1
  have hV0 : 0 < V := by
    have : (0 : ℝ) < l := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne l)
    positivity
  have hcard : (Fintype.card (Site l) : ℝ) = V := by
    simp only [Fintype.card_prod, ZMod.card, V]
    push_cast
    ring
  have hρ0 : 0 ≤ ρ := Real.rpow_nonneg hV0.le _
  have hs0 : ∀ t, 0 ≤ gridTime g t := (tm_gridTime g).2.1
  have hsT : ∀ t, gridTime g t ≤ CT * Real.log 𝔪 := fun t => ((tm_gridTime g).2.2 t).trans hT
  have hnode : ∀ k, MeasurableSet[gridPast k]
      {ω : GridSpace (Site l) n Ωs | typNode E 𝔪 cg ρ m g Lb Lb Lb ω k} := fun k =>
    ((hstop 𝔪 h𝔪s l hl hlC E hE m hm hgap n Ωs g hT Lb Lb Lb Lb 0 0 0 0).1 k).1
  -- the free state at node `0`
  obtain ⟨hroot0, hinv0⟩ := tm_root0 (l := l) E (1 / 𝔪) (by positivity) m hm
  obtain ⟨hY1, -, -, hball0, -, -, hFV, -⟩ := hSB 𝔪 h𝔪1 l hl hlC E hE m hm hgap
    ((0 : Site l → ℝ), 0) (fun _ => m) le_rfl ((hs0 0).trans (hsT 0))
    (tm_origin 𝔪 h𝔪0 E m cg Cg hcg hm hgap) ψ (2 * V) hψ0 hψB hFψ
  have hrad : 0 < 1 / C₁ * V ^ (-A₁) := by
    have : 0 < C₁ := by linarith
    positivity
  have hsome0 : (contStep E (1 / 𝔪) ρ ((0 : Site l → ℝ), 0) (fun _ => m)).isSome :=
    (hball0 _ (by simpa using hrad)).1
  have hrp0 : ∀ ω : GridSpace (Site l) n Ωs,
      rootPath E (1 / 𝔪) ρ m g ω 0 = some (fun _ => m) := fun ω => by
    simp only [rootPath, tm_gridX0, tm_gridTime0]
    exact tm_cont_self hρ0 hsome0 hroot0
  have hG0 : ∀ ω : GridSpace (Site l) n Ωs, (typData E 𝔪 ρ m g ω 0).G = F := fun ω => by
    show (fieldPencil (respHam (gridX g (1 / 𝔪) 0 ω)) E (remVar (1 / 𝔪) (gridTime g 0))
      ((rootPath E (1 / 𝔪) ρ m g ω 0).getD 0))⁻¹ = F
    simp only [hrp0, Option.getD_some, tm_gridX0, tm_gridTime0]
    exact hinv0
  -- the next resolvent from a good node
  have hnext : ∀ t (ω : GridSpace (Site l) n Ωs), typNode E 𝔪 cg ρ m g Lb Lb Lb ω t →
      (typData E 𝔪 ρ m g ω (t + 1)).G =
        (fieldPencil (respHam (gridX g (1 / 𝔪) (t + 1) ω)) E
          (remVar (1 / 𝔪) (gridTime g (t + 1)))
          ((contStep E (1 / 𝔪) ρ (gridX g (1 / 𝔪) (t + 1) ω, gridTime g (t + 1))
            ((rootPath E (1 / 𝔪) ρ m g ω t).getD 0)).getD 0))⁻¹ := by
    intro t ω hnd
    obtain ⟨ν, hν⟩ := Option.isSome_iff_exists.1 hnd.1.1
    show (fieldPencil (respHam (gridX g (1 / 𝔪) (t + 1) ω)) E
      (remVar (1 / 𝔪) (gridTime g (t + 1))) ((rootPath E (1 / 𝔪) ρ m g ω (t + 1)).getD 0))⁻¹ = _
    simp only [rootPath, hν, Option.bind_some, Option.getD_some]
  -- the sets and the rows
  set R : ℕ → Set (GridSpace (Site l) n Ωs) := fun t =>
    {ω | typReach E 𝔪 cg ρ m g Lb Lb Lb r τ ω t} with hR
  set L : ℕ → Set (GridSpace (Site l) n Ωs) := fun t =>
    {ω | typReach E 𝔪 cg ρ m g Lb Lb Lb r τ ω t ∧ t < τ ω ∧ typNode E 𝔪 cg ρ m g Lb Lb Lb ω t}
    with hL
  set J : ℕ → Set (GridSpace (Site l) n Ωs) := fun t => L t ∩
    {ω | ‖gridX g (1 / 𝔪) (t + 1) ω - gridX g (1 / 𝔪) t ω‖ +
      (gridTime g (t + 1) - gridTime g t) < r} with hJ
  set mr : Site l → ℕ → GridSpace (Site l) n Ωs → ℝ := fun i t ω =>
    η * ∑ j, ψ j * ‖(typData E 𝔪 ρ m g ω t).G i j - F i j‖ ^ 2 with hmr
  set dr : Site l → ℕ → GridSpace (Site l) n Ωs → ℝ := fun i t ω =>
    η * ∑ j, ψ j * ‖typDrift E 𝔪 ρ m g ω t i j‖ ^ 2 with hdr
  have hRs : ∀ t, R (t + 1) = J t := fun t => by
    ext ω
    simp only [hR, hJ, hL, typReach, Set.mem_setOf_eq, Set.mem_inter_iff]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨⟨⟨by omega, fun j hj => h2 j (by omega)⟩, by omega, (h2 t (by omega)).1⟩,
        (h2 t (by omega)).2⟩
    · rintro ⟨⟨⟨-, h2⟩, h3, h4⟩, h5⟩
      refine ⟨by omega, fun j hj => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
      · exact h2 j hj
      · exact ⟨h4, h5⟩
  have hR0 : R 0 = Set.univ := by
    ext ω
    simp [hR, typReach]
  have hJL : ∀ t, J t ⊆ L t := fun t => Set.inter_subset_left
  have hLR : ∀ t, L t ⊆ R t := fun t ω h => h.1
  have hRm : ∀ t, MeasurableSet[gridPast t] (R t) := fun t => tm_reach_meas hnode hτ t
  have hLm : ∀ t, MeasurableSet[gridPast t] (L t) := fun t => by
    have e : L t = R t ∩ {ω | τ ω ≤ t}ᶜ ∩
        {ω | typNode E 𝔪 cg ρ m g Lb Lb Lb ω t} := by
      ext ω
      simp only [hL, hR, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_compl_iff, not_le, and_assoc]
    rw [e]
    have h := hτ t
    rw [Nat.zero_add] at h
    exact ((hRm t).inter h.compl).inter (hnode t)
  have hJm : ∀ t, MeasurableSet[gridPast (t + 1)] (J t) := fun t => by
    refine (gridPast_mono (Nat.le_succ t) _ (hLm t)).inter ?_
    let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast (t + 1)
    have h1 : Measurable fun ω : GridSpace (Site l) n Ωs => gridX g (1 / 𝔪) (t + 1) ω :=
      tm_gridX_past g _ le_rfl
    have h2 : Measurable fun ω : GridSpace (Site l) n Ωs => gridX g (1 / 𝔪) t ω :=
      tm_gridX_past g _ (Nat.le_succ t)
    exact measurableSet_lt ((h1.sub h2).norm.add_const _) measurable_const
  have hmrm : ∀ i t, Measurable[gridPast t] (mr i t) := fun i t => by
    let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast t
    have hG := (tm_data_past (Ωs := Ωs) (l := l) E 𝔪 ρ m g t).1
    exact (Finset.measurable_sum _ fun j _ => measurable_const.mul
      (((tm_meas_entry hG i j).sub measurable_const).norm.pow_const 2)).const_mul η
  have hdrm : ∀ i t, Measurable[gridPast t] (dr i t) := fun i t => by
    let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast t
    have hD := tm_drift_past (Ωs := Ωs) (l := l) E 𝔪 ρ m g t
    exact (Finset.measurable_sum _ fun j _ => measurable_const.mul
      ((tm_meas_entry hD i j).norm.pow_const 2)).const_mul η
  have hmr0 : ∀ i t ω, 0 ≤ mr i t ω := fun i t ω =>
    mul_nonneg hη.le (Finset.sum_nonneg fun j _ => mul_nonneg (hψ0 j) (sq_nonneg _))
  have hdr0 : ∀ i t ω, 0 ≤ dr i t ω := fun i t ω =>
    mul_nonneg hη.le (Finset.sum_nonneg fun j _ => mul_nonneg (hψ0 j) (sq_nonneg _))
  have hm00 : ∀ i ω, mr i 0 ω = 0 := fun i ω => by
    simp only [hmr, hG0, sub_self, norm_zero]
    simp
  -- the deterministic bounds
  have hB0 : 0 ≤ B := by
    have : 0 < C₁ := by linarith
    positivity
  have hrowB : ∀ (W : Matrix (Site l) (Site l) ℂ) (c : ℝ), (∀ a b, ‖W a b‖ ≤ c) →
      ∀ i, η * ∑ j, ψ j * ‖W i j‖ ^ 2 ≤ η * V * (2 * V) * c ^ 2 := by
    intro W c hW i
    have hc : 0 ≤ c := (norm_nonneg _).trans (hW i i)
    have h1 : ∑ j, ψ j * ‖W i j‖ ^ 2 ≤ ∑ _j : Site l, 2 * V * c ^ 2 :=
      Finset.sum_le_sum fun j _ => mul_le_mul (hψB j)
        (pow_le_pow_left₀ (norm_nonneg _) (hW i j) 2) (sq_nonneg _) (by positivity)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard] at h1
    calc η * ∑ j, ψ j * ‖W i j‖ ^ 2 ≤ η * (V * (2 * V * c ^ 2)) :=
          mul_le_mul_of_nonneg_left h1 hη.le
      _ = η * V * (2 * V) * c ^ 2 := by ring
  set M := η * V * (2 * V) * ((B + V) ^ 2 + ((1 + V) * B) ^ 2) with hM
  have hM0 : 0 ≤ M := by positivity
  have hmB : ∀ i t, ∀ ω ∈ R t, mr i t ω ≤ M := by
    intro i t ω hω
    rcases t with _ | t
    · rw [hm00]
      exact hM0
    · rw [hRs] at hω
      have hnd := hω.1.2.2
      obtain ⟨-, -, -, hball, -, -, -, -⟩ := hSB 𝔪 h𝔪1 l hl hlC E hE m hm hgap
        (gridX g (1 / 𝔪) t ω, gridTime g t) ((rootPath E (1 / 𝔪) ρ m g ω t).getD 0)
        (hs0 t) (hsT t) hnd.1.2 ψ (2 * V) hψ0 hψB hFψ
      have hq : ‖(gridX g (1 / 𝔪) (t + 1) ω, gridTime g (t + 1)).1 -
          (gridX g (1 / 𝔪) t ω, gridTime g t).1‖ +
          |(gridX g (1 / 𝔪) (t + 1) ω, gridTime g (t + 1)).2 -
            (gridX g (1 / 𝔪) t ω, gridTime g t).2| < 1 / C₁ * V ^ (-A₁) := by
        have hmono : gridTime g t ≤ gridTime g (t + 1) := (tm_gridTime g).1 (Nat.le_succ t)
        simp only
        rw [abs_of_nonneg (sub_nonneg.2 hmono)]
        exact hω.2.trans_le hrB
      have hGB := (hball _ hq).2
      have h1 : ∀ a b, ‖((typData E 𝔪 ρ m g ω (t + 1)).G - F) a b‖ ≤ B + V := fun a b => by
        rw [Matrix.sub_apply, hnext t ω hnd]
        exact (norm_sub_le _ _).trans (add_le_add (hGB a b) (hFV a b))
      calc mr i (t + 1) ω ≤ η * V * (2 * V) * (B + V) ^ 2 := hrowB _ _ h1 i
        _ ≤ M := by
          rw [hM]
          gcongr
          exact le_add_of_nonneg_right (sq_nonneg _)
  have hdB : ∀ i t, ∀ ω ∈ L t, dr i t ω ≤ M := by
    intro i t ω hω
    obtain ⟨-, -, -, -, -, hDm, -, -⟩ := hSB 𝔪 h𝔪1 l hl hlC E hE m hm hgap
      (gridX g (1 / 𝔪) t ω, gridTime g t) ((rootPath E (1 / 𝔪) ρ m g ω t).getD 0)
      (hs0 t) (hsT t) hω.2.2.1.2 ψ (2 * V) hψ0 hψB hFψ
    calc dr i t ω ≤ η * V * (2 * V) * ((1 + V) * B) ^ 2 := hrowB _ _ hDm i
      _ ≤ M := by
        rw [hM]
        gcongr
        exact le_add_of_nonneg_left (sq_nonneg _)
  -- the frozen observables and the cut increments
  set Gc : (Site l → ℂ) × ((Site l → ℝ) × ℝ) → Matrix (Site l) (Site l) ℂ := fun y =>
    (fieldPencil (respHam y.2.1) E (remVar (1 / 𝔪) y.2.2)
      ((contStep E (1 / 𝔪) ρ y.2 y.1).getD 0))⁻¹ with hGc
  have hGcm : Measurable Gc := by
    have h0 := (contStep_measurable (l := l) E (1 / 𝔪) ρ).2
    have hsw : Measurable fun y : (Site l → ℂ) × ((Site l → ℝ) × ℝ) => (y.2, y.1) :=
      measurable_snd.prodMk measurable_fst
    have h1 := h0.comp hsw
    have h2 := measurable_snd.prodMk h1
    have h3 := (tm_pencil_meas2 (l := l) E (1 / 𝔪)).comp h2
    exact h3
  set hq : Site l → (Site l → ℂ) × ((Site l → ℝ) × ℝ) → ℝ := fun i y =>
    η * ∑ j, ψ j * ‖Gc y i j - F i j‖ ^ 2 with hhq
  have hqm : ∀ i, Measurable (hq i) := fun i =>
    (Finset.measurable_sum _ fun j _ => measurable_const.mul
      (((tm_meas_entry hGcm i j).sub measurable_const).norm.pow_const 2)).const_mul η
  set hΦq : (Site l → ℂ) × ((Site l → ℝ) × ℝ) → ℝ := fun y => η * ∑ i, hq i y ^ 2 with hhΦq
  have hΦqm : Measurable hΦq :=
    (Finset.measurable_sum _ fun i _ => (hqm i).pow_const 2).const_mul η
  set fcut : ((Site l → ℂ) × ((Site l → ℝ) × ℝ) → ℝ) → ℕ →
      ℝ × (Site l → ℝ) × (Site l → ℂ) → (Site l → ℝ) → ℝ := fun H t y w =>
    y.1 * (if ‖Real.sqrt (g.stepVarN (1 / 𝔪) t) • w‖ + (gridTime g (t + 1) - gridTime g t) < r
      then H (y.2.2, (y.2.1 + Real.sqrt (g.stepVarN (1 / 𝔪) t) • w,
        gridTime g t + (gridTime g (t + 1) - gridTime g t))) - H (y.2.2, (y.2.1, gridTime g t))
      else 0) with hfcut
  have hfm : ∀ H, Measurable H → ∀ t, Measurable (Function.uncurry (fcut H t)) := by
    intro H hH t
    have hw : Measurable fun p : (ℝ × (Site l → ℝ) × (Site l → ℂ)) × (Site l → ℝ) =>
        Real.sqrt (g.stepVarN (1 / 𝔪) t) • p.2 :=
      (continuous_const_smul (Real.sqrt (g.stepVarN (1 / 𝔪) t))).measurable.comp measurable_snd
    have hset : MeasurableSet {p : (ℝ × (Site l → ℝ) × (Site l → ℂ)) × (Site l → ℝ) |
        ‖Real.sqrt (g.stepVarN (1 / 𝔪) t) • p.2‖ + (gridTime g (t + 1) - gridTime g t) < r} :=
      measurableSet_lt (hw.norm.add_const _) measurable_const
    have h1 : Measurable fun p : (ℝ × (Site l → ℝ) × (Site l → ℂ)) × (Site l → ℝ) =>
        H (p.1.2.2, (p.1.2.1 + Real.sqrt (g.stepVarN (1 / 𝔪) t) • p.2,
          gridTime g t + (gridTime g (t + 1) - gridTime g t))) :=
      hH.comp (measurable_fst.snd.snd.prodMk ((measurable_fst.snd.fst.add hw).prodMk
        measurable_const))
    have h2 : Measurable fun p : (ℝ × (Site l → ℝ) × (Site l → ℂ)) × (Site l → ℝ) =>
        H (p.1.2.2, (p.1.2.1, gridTime g t)) :=
      hH.comp (measurable_fst.snd.snd.prodMk (measurable_fst.snd.fst.prodMk measurable_const))
    exact measurable_fst.fst.mul (Measurable.ite hset (h1.sub h2) measurable_const)
  set Yv : ℕ → GridSpace (Site l) n Ωs → ℝ × (Site l → ℝ) × (Site l → ℂ) := fun t ω =>
    ((L t).indicator (fun _ => (1 : ℝ)) ω, gridX g (1 / 𝔪) t ω,
      (rootPath E (1 / 𝔪) ρ m g ω t).getD 0) with hYv
  have hYm : ∀ t, Measurable[gridPast t] (Yv t) := fun t => by
    let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast t
    exact (measurable_const.indicator (hLm t)).prodMk ((tm_gridX_past g _ le_rfl).prodMk
      (rootPath_measurable (l := l) (Ωs := Ωs) E (1 / 𝔪) ρ m g t).2)
  -- the step of the native diagonal
  have hXs : ∀ t (ht : t < n) (ω : GridSpace (Site l) n Ωs),
      gridX g (1 / 𝔪) t ω + Real.sqrt (g.stepVarN (1 / 𝔪) t) • ω.2.1 ⟨t, ht⟩ =
        gridX g (1 / 𝔪) (t + 1) ω := fun t ht ω => by
    have h := gridX_succ_sub g (1 / 𝔪) t ht ω
    funext y
    have hy := congrFun h y
    simp only [Pi.sub_apply, drawAt, dif_pos ht] at hy
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith
  -- the values of the frozen observables at the two nodes
  have hval : ∀ t (ω : GridSpace (Site l) n Ωs), ω ∈ L t → ∀ i,
      hq i ((rootPath E (1 / 𝔪) ρ m g ω t).getD 0,
        (gridX g (1 / 𝔪) (t + 1) ω, gridTime g (t + 1))) = mr i (t + 1) ω ∧
      hq i ((rootPath E (1 / 𝔪) ρ m g ω t).getD 0, (gridX g (1 / 𝔪) t ω, gridTime g t)) =
        mr i t ω := by
    intro t ω hω i
    obtain ⟨-, -, -, -, hGp, -, -, -⟩ := hSB 𝔪 h𝔪1 l hl hlC E hE m hm hgap
      (gridX g (1 / 𝔪) t ω, gridTime g t) ((rootPath E (1 / 𝔪) ρ m g ω t).getD 0)
      (hs0 t) (hsT t) hω.2.2.1.2 ψ (2 * V) hψ0 hψB hFψ
    have hGp' : Gc ((rootPath E (1 / 𝔪) ρ m g ω t).getD 0,
        (gridX g (1 / 𝔪) t ω, gridTime g t)) = (typData E 𝔪 ρ m g ω t).G := hGp
    constructor
    · simp only [hhq, hmr, hnext t ω hω.2.2]
      rfl
    · simp only [hhq, hmr, hGp']
  have hid : ∀ (H : (Site l → ℂ) × ((Site l → ℝ) × ℝ) → ℝ)
      (a : ℕ → GridSpace (Site l) n Ωs → ℝ) (t : ℕ) (ht : t < n),
      (∀ ω ∈ L t, H ((rootPath E (1 / 𝔪) ρ m g ω t).getD 0,
        (gridX g (1 / 𝔪) (t + 1) ω, gridTime g (t + 1))) = a (t + 1) ω ∧
        H ((rootPath E (1 / 𝔪) ρ m g ω t).getD 0, (gridX g (1 / 𝔪) t ω, gridTime g t)) =
          a t ω) →
      (J t).indicator (fun ω => a (t + 1) ω - a t ω) =
        fun ω => fcut H t (Yv t ω) (ω.2.1 ⟨t, ht⟩) := by
    intro H a t ht hH
    funext ω
    have hsΔ : gridTime g t + (gridTime g (t + 1) - gridTime g t) = gridTime g (t + 1) := by ring
    by_cases hLω : ω ∈ L t
    · have hcond : ‖Real.sqrt (g.stepVarN (1 / 𝔪) t) • ω.2.1 ⟨t, ht⟩‖ +
          (gridTime g (t + 1) - gridTime g t) < r ↔ ω ∈ J t := by
        have hd : gridX g (1 / 𝔪) (t + 1) ω - gridX g (1 / 𝔪) t ω =
            Real.sqrt (g.stepVarN (1 / 𝔪) t) • ω.2.1 ⟨t, ht⟩ := by
          rw [← hXs t ht ω, add_sub_cancel_left]
        show _ ↔ ω ∈ L t ∧ ‖gridX g (1 / 𝔪) (t + 1) ω - gridX g (1 / 𝔪) t ω‖ +
          (gridTime g (t + 1) - gridTime g t) < r
        rw [hd]
        exact ⟨fun h => ⟨hLω, h⟩, fun h => h.2⟩
      simp only [hfcut, hYv, Set.indicator_of_mem hLω, one_mul]
      by_cases hst : ‖Real.sqrt (g.stepVarN (1 / 𝔪) t) • ω.2.1 ⟨t, ht⟩‖ +
          (gridTime g (t + 1) - gridTime g t) < r
      · rw [if_pos hst, Set.indicator_of_mem (hcond.1 hst), hXs t ht ω, hsΔ,
          (hH ω hLω).1, (hH ω hLω).2]
      · rw [if_neg hst, Set.indicator_of_notMem (fun h => hst (hcond.2 h))]
    · rw [Set.indicator_of_notMem (fun h => hLω (hJL t h))]
      simp only [hfcut, hYv, Set.indicator_of_notMem hLω, zero_mul]
  -- integrability
  have hbdd : ∀ {f : GridSpace (Site l) n Ωs → ℝ}, Measurable f → ∀ C : ℝ, (∀ ω, |f ω| ≤ C) →
      Integrable f μ := fun hf C hC =>
    Integrable.of_bound hf.aestronglyMeasurable C (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs]; exact hC ω)
  have hmrM : ∀ i t, Measurable (mr i t) := fun i t => (hmrm i t).mono (gridPast_le t) le_rfl
  have hdrM : ∀ i t, Measurable (dr i t) := fun i t => (hdrm i t).mono (gridPast_le t) le_rfl
  have hLM : ∀ t, MeasurableSet (L t) := fun t => gridPast_le t _ (hLm t)
  have hJM : ∀ t, MeasurableSet (J t) := fun t => gridPast_le (t + 1) _ (hJm t)
  have hΦm : ∀ t, Measurable fun ω => η * ∑ i, mr i t ω ^ 2 := fun t =>
    (Finset.measurable_sum _ fun i _ => (hmrM i t).pow_const 2).const_mul η
  have hDm : ∀ t, Measurable fun ω => η * ∑ i, dr i t ω ^ 2 := fun t =>
    (Finset.measurable_sum _ fun i _ => (hdrM i t).pow_const 2).const_mul η
  have hΦ0 : ∀ t ω, 0 ≤ η * ∑ i, mr i t ω ^ 2 := fun t ω =>
    mul_nonneg hη.le (Finset.sum_nonneg fun i _ => sq_nonneg _)
  have hD0 : ∀ t ω, 0 ≤ η * ∑ i, dr i t ω ^ 2 := fun t ω =>
    mul_nonneg hη.le (Finset.sum_nonneg fun i _ => sq_nonneg _)
  have hΦB : ∀ t, ∀ ω ∈ R t, η * ∑ i, mr i t ω ^ 2 ≤ η * V * M ^ 2 := fun t ω hω => by
    have h1 : ∑ i, mr i t ω ^ 2 ≤ ∑ _i : Site l, M ^ 2 :=
      Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (hmr0 i t ω) (hmB i t ω hω) 2
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard] at h1
    calc η * ∑ i, mr i t ω ^ 2 ≤ η * (V * M ^ 2) := mul_le_mul_of_nonneg_left h1 hη.le
      _ = η * V * M ^ 2 := by ring
  have hDB : ∀ t, ∀ ω ∈ L t, η * ∑ i, dr i t ω ^ 2 ≤ η * V * M ^ 2 := fun t ω hω => by
    have h1 : ∑ i, dr i t ω ^ 2 ≤ ∑ _i : Site l, M ^ 2 :=
      Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (hdr0 i t ω) (hdB i t ω hω) 2
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard] at h1
    calc η * ∑ i, dr i t ω ^ 2 ≤ η * (V * M ^ 2) := mul_le_mul_of_nonneg_left h1 hη.le
      _ = η * V * M ^ 2 := by ring
  have hVM : 0 ≤ η * V * M ^ 2 := by positivity
  have hincI : ∀ i t, Integrable ((J t).indicator (fun ω => mr i (t + 1) ω - mr i t ω)) μ :=
    fun i t => hbdd (((hmrM i (t + 1)).sub (hmrM i t)).indicator (hJM t)) M fun ω => by
      by_cases hω : ω ∈ J t
      · rw [Set.indicator_of_mem hω, abs_le]
        have h1 := hmB i (t + 1) ω (by rw [hRs]; exact hω)
        have h2 := hmB i t ω (hLR t (hJL t hω))
        have h3 := hmr0 i (t + 1) ω
        have h4 := hmr0 i t ω
        constructor <;> linarith
      · rw [Set.indicator_of_notMem hω, abs_zero]
        exact hM0
  have hincΦ : ∀ t, Integrable ((J t).indicator (fun ω =>
      η * (∑ i, mr i (t + 1) ω ^ 2) - η * ∑ i, mr i t ω ^ 2)) μ :=
    fun t => hbdd (((hΦm (t + 1)).sub (hΦm t)).indicator (hJM t)) (η * V * M ^ 2) fun ω => by
      by_cases hω : ω ∈ J t
      · rw [Set.indicator_of_mem hω, abs_le]
        have h1 := hΦB (t + 1) ω (by rw [hRs]; exact hω)
        have h2 := hΦB t ω (hLR t (hJL t hω))
        have h3 := hΦ0 (t + 1) ω
        have h4 := hΦ0 t ω
        constructor <;> linarith
      · rw [Set.indicator_of_notMem hω, abs_zero]
        exact hVM
  -- the constants
  have hKr0 : 0 ≤ Kr :=
    mul_nonneg (by positivity) (mul_nonneg (mul_nonneg hV0.le hη.le) (by positivity))
  have hKx0 : 0 ≤ Kx := add_nonneg hKr0 (mul_nonneg (mul_nonneg hV0.le hη.le) (by positivity))
  have he : ∀ t, 0 ≤ e t := fun t =>
    div_nonneg (mul_nonneg (mul_nonneg (by positivity) hKx0) (pow_nonneg (Real.sqrt_nonneg _) 3))
      (sq_nonneg _)
  have hQ0 : 0 ≤ Qb := (mul_nonneg hη.le (Finset.sum_nonneg fun i _ => sq_nonneg _)).trans hQ
  have hq0 : 0 ≤ q := by positivity
  have hK₁ : 0 ≤ K₁ := by positivity
  have hΔ : ∀ t, 0 ≤ gridTime g (t + 1) - gridTime g t := fun t =>
    sub_nonneg.2 ((tm_gridTime g).1 (Nat.le_succ t))
  -- the conditional mean of the rows
  have hlow : ∀ i t (ht : t < n) (ω : GridSpace (Site l) n Ωs),
      -((L t).indicator (fun ω => 2 * (gridTime g (t + 1) - gridTime g t) *
        Real.sqrt (mr i t ω * dr i t ω) + e t) ω) ≤
      ∫ w, fcut (hq i) t (Yv t ω) w ∂(stdGauss (Site l)) := by
    intro i t ht ω
    have e1 : ∫ w, fcut (hq i) t (Yv t ω) w ∂(stdGauss (Site l)) =
        (L t).indicator (fun _ => (1 : ℝ)) ω * ∫ w, (if ‖Real.sqrt (g.stepVarN (1 / 𝔪) t) • w‖ +
          (gridTime g (t + 1) - gridTime g t) < r then
          hq i ((rootPath E (1 / 𝔪) ρ m g ω t).getD 0,
            (gridX g (1 / 𝔪) t ω + Real.sqrt (g.stepVarN (1 / 𝔪) t) • w,
              gridTime g t + (gridTime g (t + 1) - gridTime g t))) -
          hq i ((rootPath E (1 / 𝔪) ρ m g ω t).getD 0, (gridX g (1 / 𝔪) t ω, gridTime g t))
          else 0) ∂(stdGauss (Site l)) :=
      integral_const_mul _ _
    rw [e1]
    by_cases hLω : ω ∈ L t
    · rw [Set.indicator_of_mem hLω, Set.indicator_of_mem hLω, one_mul]
      obtain ⟨-, -, -, -, -, -, -, hsteps⟩ := hSB 𝔪 h𝔪1 l hl hlC E hE m hm hgap
        (gridX g (1 / 𝔪) t ω, gridTime g t) ((rootPath E (1 / 𝔪) ρ m g ω t).getD 0)
        (hs0 t) (hsT t) hLω.2.2.1.2 ψ (2 * V) hψ0 hψB hFψ
      obtain ⟨hΔ0, hΔm, hv⟩ := tm_step g hγ ht
      obtain ⟨hcut, -, -⟩ := hsteps _ _ r hΔ0 (hΔm.trans hmesh) hv hr0 hrB hr1
      have hlo : -((gridTime g (t + 1) - gridTime g t) *
          (2 * Real.sqrt (mr i t ω * dr i t ω))) - e t ≤
          ∫ w, (if ‖Real.sqrt (g.stepVarN (1 / 𝔪) t) • w‖ +
          (gridTime g (t + 1) - gridTime g t) < r then
          hq i ((rootPath E (1 / 𝔪) ρ m g ω t).getD 0,
            (gridX g (1 / 𝔪) t ω + Real.sqrt (g.stepVarN (1 / 𝔪) t) • w,
              gridTime g t + (gridTime g (t + 1) - gridTime g t))) -
          hq i ((rootPath E (1 / 𝔪) ρ m g ω t).getD 0, (gridX g (1 / 𝔪) t ω, gridTime g t))
          else 0) ∂(stdGauss (Site l)) := (hcut i).2
      linarith
    · rw [Set.indicator_of_notMem hLω, Set.indicator_of_notMem hLω, zero_mul, neg_zero]
  have hup : ∀ t (ht : t < n) (ω : GridSpace (Site l) n Ωs),
      ∫ w, fcut hΦq t (Yv t ω) w ∂(stdGauss (Site l)) ≤
      (L t).indicator (fun ω => (gridTime g (t + 1) - gridTime g t) *
        (K₁ * (η * ∑ i, mr i t ω ^ 2) + η * (∑ i, dr i t ω ^ 2) + q) + e t) ω := by
    intro t ht ω
    have e1 : ∫ w, fcut hΦq t (Yv t ω) w ∂(stdGauss (Site l)) =
        (L t).indicator (fun _ => (1 : ℝ)) ω * ∫ w, (if ‖Real.sqrt (g.stepVarN (1 / 𝔪) t) • w‖ +
          (gridTime g (t + 1) - gridTime g t) < r then
          hΦq ((rootPath E (1 / 𝔪) ρ m g ω t).getD 0,
            (gridX g (1 / 𝔪) t ω + Real.sqrt (g.stepVarN (1 / 𝔪) t) • w,
              gridTime g t + (gridTime g (t + 1) - gridTime g t))) -
          hΦq ((rootPath E (1 / 𝔪) ρ m g ω t).getD 0, (gridX g (1 / 𝔪) t ω, gridTime g t))
          else 0) ∂(stdGauss (Site l)) :=
      integral_const_mul _ _
    rw [e1]
    by_cases hLω : ω ∈ L t
    · rw [Set.indicator_of_mem hLω, Set.indicator_of_mem hLω, one_mul]
      obtain ⟨-, -, -, -, -, -, -, hsteps⟩ := hSB 𝔪 h𝔪1 l hl hlC E hE m hm hgap
        (gridX g (1 / 𝔪) t ω, gridTime g t) ((rootPath E (1 / 𝔪) ρ m g ω t).getD 0)
        (hs0 t) (hsT t) hLω.2.2.1.2 ψ (2 * V) hψ0 hψB hFψ
      obtain ⟨hΔ0, hΔm, hv⟩ := tm_step g hγ ht
      obtain ⟨-, -, hupper⟩ := hsteps _ _ r hΔ0 (hΔm.trans hmesh) hv hr0 hrB hr1
      have hup' : ∫ w, (if ‖Real.sqrt (g.stepVarN (1 / 𝔪) t) • w‖ +
          (gridTime g (t + 1) - gridTime g t) < r then
          hΦq ((rootPath E (1 / 𝔪) ρ m g ω t).getD 0,
            (gridX g (1 / 𝔪) t ω + Real.sqrt (g.stepVarN (1 / 𝔪) t) • w,
              gridTime g t + (gridTime g (t + 1) - gridTime g t))) -
          hΦq ((rootPath E (1 / 𝔪) ρ m g ω t).getD 0, (gridX g (1 / 𝔪) t ω, gridTime g t))
          else 0) ∂(stdGauss (Site l)) ≤
          (gridTime g (t + 1) - gridTime g t) * ((3 + 324 * C₁ ^ 2) * (η * ∑ i, mr i t ω ^ 2) +
            η * (∑ i, dr i t ω ^ 2) + 12 * C₁ ^ 2 * (η * ∑ i, (η * ∑ j, ‖F i j‖ ^ 2 *
              (η * ∑ k, ‖F j k‖ ^ 2 * ψ k)) ^ 2) / m.im ^ 2) + e t := hupper
      have hqq : 12 * C₁ ^ 2 * (η * ∑ i, (η * ∑ j, ‖F i j‖ ^ 2 *
          (η * ∑ k, ‖F j k‖ ^ 2 * ψ k)) ^ 2) / m.im ^ 2 ≤ q :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hQ (by positivity)) (sq_nonneg _)
      refine hup'.trans (add_le_add_left (mul_le_mul_of_nonneg_left ?_ hΔ0.le) _)
      linarith
    · rw [Set.indicator_of_notMem hLω, Set.indicator_of_notMem hLω, zero_mul]
  -- the inputs of the maximal estimate
  have hI1 : ∀ t < k₀, ∀ i, (fun ω => -((L t).indicator (fun ω =>
      2 * (gridTime g (t + 1) - gridTime g t) * Real.sqrt (mr i t ω * dr i t ω) + e t) ω)) ≤ᵐ[μ]
      μ[(J t).indicator (fun ω => mr i (t + 1) ω - mr i t ω) | gridPast t] := by
    intro t htk i
    have ht : t < n := lt_of_lt_of_le htk hk₀
    have hidi := hid (hq i) (mr i) t ht (fun ω hω => hval t ω hω i)
    rw [hidi]
    have hint : Integrable (fun ω => fcut (hq i) t (Yv t ω) (ω.2.1 ⟨t, ht⟩)) μ := by
      rw [← hidi]
      exact hincI i t
    filter_upwards [grid_freeze P ⟨t, ht⟩ (Yv t) (hYm t) (fcut (hq i) t) (hfm _ (hqm i) t) hint]
      with ω hω
    rw [hω]
    exact hlow i t ht ω
  have hI2 : ∀ t < k₀, ∫ ω, (J t).indicator (fun ω => η * (∑ i, mr i (t + 1) ω ^ 2) -
      η * ∑ i, mr i t ω ^ 2) ω ∂μ ≤
      ∫ ω, (L t).indicator (fun ω => (gridTime g (t + 1) - gridTime g t) *
        (K₁ * (η * ∑ i, mr i t ω ^ 2) + η * (∑ i, dr i t ω ^ 2) + q) + e t) ω ∂μ := by
    intro t htk
    have ht : t < n := lt_of_lt_of_le htk hk₀
    have hidΦ : (J t).indicator (fun ω => η * (∑ i, mr i (t + 1) ω ^ 2) -
        η * ∑ i, mr i t ω ^ 2) = fun ω => fcut hΦq t (Yv t ω) (ω.2.1 ⟨t, ht⟩) :=
      hid hΦq (fun t ω => η * ∑ i, mr i t ω ^ 2) t ht fun ω hω =>
        ⟨congrArg (η * ·) (Finset.sum_congr rfl fun i _ => by rw [(hval t ω hω i).1]),
          congrArg (η * ·) (Finset.sum_congr rfl fun i _ => by rw [(hval t ω hω i).2])⟩
    have hint : Integrable (fun ω => fcut hΦq t (Yv t ω) (ω.2.1 ⟨t, ht⟩)) μ := by
      rw [← hidΦ]
      exact hincΦ t
    have hfr := grid_freeze P ⟨t, ht⟩ (Yv t) (hYm t) (fcut hΦq t) (hfm _ hΦqm t) hint
    have hRHS : Integrable ((L t).indicator (fun ω => (gridTime g (t + 1) - gridTime g t) *
        (K₁ * (η * ∑ i, mr i t ω ^ 2) + η * (∑ i, dr i t ω ^ 2) + q) + e t)) μ := by
      refine hbdd (((measurable_const.mul (((measurable_const.mul (hΦm t)).add (hDm t)).add
        measurable_const)).add measurable_const).indicator (hLM t))
        ((gridTime g (t + 1) - gridTime g t) * (K₁ * (η * V * M ^ 2) + η * V * M ^ 2 + q) + e t)
        fun ω => ?_
      by_cases hω : ω ∈ L t
      · rw [Set.indicator_of_mem hω]
        have h1 := hΦB t ω (hLR t hω)
        have h2 := hDB t ω hω
        have h3 := hΦ0 t ω
        have h4 := hD0 t ω
        rw [abs_of_nonneg (add_nonneg (mul_nonneg (hΔ t) (by positivity)) (he t))]
        gcongr
        · exact hΔ t
      · rw [Set.indicator_of_notMem hω, abs_zero]
        exact add_nonneg (mul_nonneg (hΔ t) (by positivity)) (he t)
    calc ∫ ω, (J t).indicator (fun ω => η * (∑ i, mr i (t + 1) ω ^ 2) -
          η * ∑ i, mr i t ω ^ 2) ω ∂μ
        = ∫ ω, fcut hΦq t (Yv t ω) (ω.2.1 ⟨t, ht⟩) ∂μ := by rw [hidΦ]
      _ = ∫ ω, (μ[fun ω => fcut hΦq t (Yv t ω) (ω.2.1 ⟨t, ht⟩) | gridPast t]) ω ∂μ :=
          (integral_condExp (gridPast_le t)).symm
      _ = ∫ ω, ∫ w, fcut hΦq t (Yv t ω) w ∂(stdGauss (Site l)) ∂μ := integral_congr_ae hfr
      _ ≤ _ := integral_mono (integrable_condExp.congr hfr) hRHS fun ω => hup t ht ω
  have hI3 : ∀ t < k₀, ∫ ω, (L t).indicator (fun ω => η * ∑ i, dr i t ω ^ 2) ω ∂μ ≤ BD := by
    intro t htk
    obtain ⟨b, hbi, hble, hbB⟩ := hBD t htk
    refine le_trans (integral_mono_of_nonneg (ae_of_all _ fun ω =>
      Set.indicator_nonneg (fun ω _ => hD0 t ω) ω) hbi (ae_of_all _ fun ω => ?_)) hbB
    refine le_trans ?_ (hble ω)
    by_cases hω : ω ∈ L t
    · have hlive : ω ∈ {ω | typLive E 𝔪 cg ρ m g Lb Lb Lb τ ω t} := by
        refine ⟨hω.2.1, fun j hj => ?_⟩
        rcases lt_or_eq_of_le hj with hj | rfl
        · exact (hω.1.2 j hj).1
        · exact hω.2.2
      rw [Set.indicator_of_mem hω, Set.indicator_of_mem hlive]
    · rw [Set.indicator_of_notMem hω]
      exact Set.indicator_nonneg (fun ω _ => hD0 t ω) ω
  have hTs : ∑ t ∈ Finset.range k₀, (gridTime g (t + 1) - gridTime g t) ≤ T := by
    rw [Finset.sum_range_sub (fun t => gridTime g t), tm_gridTime0, sub_zero]
    exact hTk
  have hcore := typicalMixtureSteps_core P k₀ L J R hLm hJm hJL hR0 hRs hLR mr dr hmrm hdrm
    hmr0 hdr0 hm00 hM0 hmB hdB (fun t => gridTime g (t + 1) - gridTime g t) e hΔ he hη hTs hK₁
    hq0 hBD0 hI1 hI2 hI3
  rw [hcard] at hcore
  exact hcore


/-! ### Auxiliary bounds for (13.27) -/

/-- In the window `1 ≤ Y = Im m ≤ 𝔪`. -/
private theorem tm_Y (aE : ℝ) (haE : 0 < aE) : ∃ 𝔪₀ : ℝ, ∀ 𝔪 : ℝ, 𝔪₀ ≤ 𝔪 →
    ∀ (l : ℕ) [NeZero l], 𝔪 ^ 4 ≤ (l : ℝ) → ∀ E : ℝ, |E| ≤ 𝔪 ^ (-aE) →
    ∀ m : ℂ, FreeRoot l E (1 / 𝔪) m → 1 ≤ m.im ∧ m.im ≤ 𝔪 := by
  obtain ⟨Cw, hCw, hW⟩ := freeRoot_window aE haE
  obtain ⟨𝔪₁, h𝔪₁⟩ := hW 1 one_pos
  refine ⟨max 𝔪₁ (Real.exp Cw), fun 𝔪 h𝔪 l _ hl E hE m hm => ?_⟩
  obtain ⟨hz, hr, -, hlog⟩ := h𝔪₁ 𝔪 ((le_max_left _ _).trans h𝔪) l hl E hE m hm
  have he : Real.exp Cw ≤ 𝔪 := (le_max_right _ _).trans h𝔪
  have h𝔪0 : 0 < 𝔪 := (Real.exp_pos _).trans_le he
  have hlog𝔪 : Cw ≤ Real.log 𝔪 := by
    rw [← Real.log_exp Cw]
    exact Real.log_le_log (Real.exp_pos _) he
  have hzim : ((E : ℂ) + ((1 / 𝔪 : ℝ) : ℂ) * m).im = m.im / 𝔪 := by
    simp only [Complex.add_im, Complex.ofReal_im, zero_add, Complex.im_ofReal_mul]
    ring
  rw [hzim] at hz hlog hr
  have hY : 0 < m.im := by
    have := mul_pos hz h𝔪0
    rwa [div_mul_cancel₀ _ h𝔪0.ne'] at this
  refine ⟨?_, ?_⟩
  · by_contra hlt
    push Not at hlt
    have hlY : Real.log m.im < 0 := Real.log_neg hY hlt
    have h1 : Real.log 𝔪 - Real.log m.im ≤ |Real.log (m.im / 𝔪)| := by
      rw [Real.log_div hY.ne' h𝔪0.ne']
      rw [abs_sub_comm]
      exact le_abs_self _
    nlinarith
  · have h1 : m.im / 𝔪 ≤ 1 := by linarith [abs_nonneg ((E : ℂ) + ((1 / 𝔪 : ℝ) : ℂ) * m).re]
    rwa [div_le_one h𝔪0] at h1

/-- The final bound of (13.27) from the maximal estimate: with `u = T₀^{D'}`, `w = T₀^{K₁}`,
`B_D ≤ c_B u/Y`, `q ≤ c_q/Y`, `ε ≤ 1/Y`, `ηVε² ≤ 1/Y` and `0 ≤ T ≤ T₀`, the bound
`8Ae^{K₁T} + 32T²(Ae^{K₁T} + B_D) + 16ηVε²`, `A = T(B_D + q) + ε`, is at most
`(40(c_B + c_q + 1) + 32c_B + 16)T₀^{K₁+D'+3}/Y`. -/
private theorem tm_arith {Y T₀ T BD q ε cB cq K₁ D' η V : ℝ} (hY : 1 ≤ Y) (hT₀ : 1 ≤ T₀)
    (hT0 : 0 ≤ T) (hTT : T ≤ T₀) (hK₁ : 0 ≤ K₁) (hD' : 0 ≤ D') (hcB : 0 ≤ cB) (hcq : 0 ≤ cq)
    (hBD0 : 0 ≤ BD) (hBD : BD ≤ cB * T₀ ^ D' / Y) (hq0 : 0 ≤ q) (hq : q ≤ cq / Y)
    (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / Y) (hηVε : η * V * ε ^ 2 ≤ 1 / Y)
    (hexp : Real.exp (K₁ * T) = T₀ ^ K₁) :
    8 * (T * (BD + q) + ε) * Real.exp (K₁ * T) +
        32 * T ^ 2 * ((T * (BD + q) + ε) * Real.exp (K₁ * T) + BD) + 16 * η * V * ε ^ 2 ≤
      (40 * (cB + cq + 1) + 32 * cB + 16) * T₀ ^ (K₁ + D' + 3) / Y := by
  have hT₀0 : 0 < T₀ := by linarith
  have hY0 : 0 < Y := by linarith
  set u := T₀ ^ D' with hu
  set w := T₀ ^ K₁ with hw
  set y := 1 / Y with hy
  have hu1 : 1 ≤ u := Real.one_le_rpow hT₀ hD'
  have hw1 : 1 ≤ w := Real.one_le_rpow hT₀ hK₁
  have hy0 : 0 < y := by positivity
  have hpow : T₀ ^ (K₁ + D' + 3) = w * u * T₀ ^ 3 := by
    rw [Real.rpow_add hT₀0, Real.rpow_add hT₀0, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast]
  rw [hexp, hpow]
  have hBD' : BD ≤ cB * u * y := by
    rw [hy]
    calc BD ≤ cB * T₀ ^ D' / Y := hBD
      _ = cB * u * (1 / Y) := by rw [hu]; ring
  have hq' : q ≤ cq * y := by
    rw [hy]
    calc q ≤ cq / Y := hq
      _ = cq * (1 / Y) := by ring
  set c := cB + cq + 1 with hc
  have hc0 : 0 ≤ c := by positivity
  have hA : T * (BD + q) + ε ≤ c * u * T₀ * y := by
    have h1 : T * (BD + q) ≤ T₀ * (cB * u * y + cq * u * y) := by
      have h2 : BD + q ≤ cB * u * y + cq * u * y := by
        have : cq * y ≤ cq * u * y := by
          have := mul_le_mul_of_nonneg_left hu1 (mul_nonneg hcq hy0.le)
          nlinarith
        linarith
      exact mul_le_mul hTT h2 (add_nonneg hBD0 hq0) hT₀0.le
    have h3 : ε ≤ u * T₀ * y := by
      have : 1 ≤ u * T₀ := one_le_mul_of_one_le_of_one_le hu1 hT₀
      nlinarith
    rw [hc]
    nlinarith
  have hA0 : 0 ≤ T * (BD + q) + ε := add_nonneg (mul_nonneg hT0 (add_nonneg hBD0 hq0)) hε0
  have hT3 : T₀ ≤ T₀ ^ 3 := le_self_pow₀ hT₀ (by norm_num)
  have hT2 : T ^ 2 ≤ T₀ ^ 2 := pow_le_pow_left₀ hT0 hTT 2
  have hwu : 0 ≤ w * u := by positivity
  have k1 : 8 * (T * (BD + q) + ε) * w ≤ 8 * c * (w * u * T₀ ^ 3) * y := by
    have := mul_le_mul_of_nonneg_right hA (by linarith : (0 : ℝ) ≤ 8 * w)
    have h2 : c * u * T₀ * y * (8 * w) ≤ 8 * c * (w * u * T₀ ^ 3) * y := by
      have := mul_le_mul_of_nonneg_left hT3 (by positivity : 0 ≤ 8 * c * w * u * y)
      nlinarith
    nlinarith
  have k2 : 32 * T ^ 2 * ((T * (BD + q) + ε) * w + BD) ≤
      (32 * c + 32 * cB) * (w * u * T₀ ^ 3) * y := by
    have h1 : (T * (BD + q) + ε) * w + BD ≤ c * u * T₀ * y * w + cB * u * y := by
      have := mul_le_mul_of_nonneg_right hA (by linarith : (0 : ℝ) ≤ w)
      linarith
    have h2 : T ^ 2 * ((T * (BD + q) + ε) * w + BD) ≤
        T₀ ^ 2 * (c * u * T₀ * y * w + cB * u * y) :=
      mul_le_mul hT2 h1 (add_nonneg (mul_nonneg hA0 (by linarith)) hBD0) (by positivity)
    have h3 : T₀ ^ 2 * (c * u * T₀ * y * w + cB * u * y) ≤
        (c + cB) * (w * u * T₀ ^ 3) * y := by
      have e : T₀ ^ 2 * (c * u * T₀ * y * w + cB * u * y) =
          c * (w * u * T₀ ^ 3) * y + cB * (u * T₀ ^ 2) * y := by ring
      rw [e]
      have h4 : u * T₀ ^ 2 ≤ w * u * T₀ ^ 3 := by
        have h5 : T₀ ^ 2 ≤ T₀ ^ 3 := pow_le_pow_right₀ hT₀ (by norm_num)
        have h6 : u * T₀ ^ 2 ≤ u * T₀ ^ 3 := mul_le_mul_of_nonneg_left h5 (by linarith)
        have h7 : u * T₀ ^ 3 ≤ w * (u * T₀ ^ 3) := le_mul_of_one_le_left (by positivity) hw1
        nlinarith
      have := mul_le_mul_of_nonneg_left h4 (mul_nonneg hcB hy0.le)
      nlinarith
    nlinarith
  have k3 : 16 * η * V * ε ^ 2 ≤ 16 * (w * u * T₀ ^ 3) * y := by
    have h1 : 1 ≤ w * u * T₀ ^ 3 := by
      have : 1 ≤ T₀ ^ 3 := one_le_pow₀ hT₀
      have : 1 ≤ w * u := one_le_mul_of_one_le_of_one_le hw1 hu1
      nlinarith
    nlinarith
  calc 8 * (T * (BD + q) + ε) * w + 32 * T ^ 2 * ((T * (BD + q) + ε) * w + BD) +
        16 * η * V * ε ^ 2
      ≤ 8 * c * (w * u * T₀ ^ 3) * y + (32 * c + 32 * cB) * (w * u * T₀ ^ 3) * y +
          16 * (w * u * T₀ ^ 3) * y := by linarith
    _ = (40 * c + 32 * cB + 16) * (w * u * T₀ ^ 3) / Y := by rw [hy]; ring

/-- The step errors of the grid: for `V ≥ 4147200(C₁ + 1)⁴`, `0 ≤ η ≤ 1`, a mesh at most
`V^{−(12A₁+34)}` and `∑_{t<k₀}Δs_t ≤ T ≤ V`, the sum over `t < k₀` of
`200(V + 2)²K_xΔs_t^{3/2}/r₀²` with `r₀ = V^{−(A₁+1)}` is at most `1/V²`. -/
private theorem tm_err {n : ℕ} (g : GridNodes n) {V η C₁ A₁ T : ℝ} (k₀ : ℕ) (hV : 1 ≤ V)
    (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (hC₁ : 1 ≤ C₁) (hA₁ : 0 ≤ A₁)
    (hVC : 4147200 * (C₁ + 1) ^ 4 ≤ V)
    (hT : ∑ t ∈ Finset.range k₀, (gridTime g (t + 1) - gridTime g t) ≤ T) (hTV : T ≤ V)
    (hmesh : g.mesh ≤ V ^ (-(12 * A₁ + 34))) (hk₀ : k₀ ≤ n) :
    ∑ t ∈ Finset.range k₀, 200 * (V + 2) ^ 2 *
      (8 * (C₁ * V ^ A₁ + V) ^ 2 * (V * η * (2 * V)) +
        V * η * (8 * (8 * (C₁ * V ^ A₁ + V) ^ 2 * (V * η * (2 * V))) ^ 2)) *
      Real.sqrt (gridTime g (t + 1) - gridTime g t) ^ 3 / (V ^ (-(A₁ + 1))) ^ 2 ≤ 1 / V ^ 2 := by
  have hV0 : 0 < V := by linarith
  set W := V ^ A₁ with hW
  have hW1 : 1 ≤ W := Real.one_le_rpow hV hA₁
  have hr : V ^ (-(A₁ + 1)) = (W * V)⁻¹ := by
    rw [Real.rpow_neg hV0.le, Real.rpow_add_one hV0.ne']
  have hm : Real.sqrt g.mesh ≤ (W ^ 6 * V ^ 17)⁻¹ := by
    have e : V ^ (-(12 * A₁ + 34)) = ((W ^ 6 * V ^ 17) ^ 2)⁻¹ := by
      rw [Real.rpow_neg hV0.le, Real.rpow_add hV0, show (34 : ℝ) = ((34 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast, show 12 * A₁ = A₁ * ((12 : ℕ) : ℝ) by push_cast; ring,
        Real.rpow_mul hV0.le, Real.rpow_natCast]
      ring
    rw [e] at hmesh
    calc Real.sqrt g.mesh ≤ Real.sqrt (((W ^ 6 * V ^ 17) ^ 2)⁻¹) := Real.sqrt_le_sqrt hmesh
      _ = (W ^ 6 * V ^ 17)⁻¹ := by
        rw [Real.sqrt_inv, Real.sqrt_sq (by positivity)]
  set k₁ := 16 * (C₁ + 1) ^ 2 * W ^ 2 * V ^ 4 with hk₁
  have hk₁1 : 1 ≤ k₁ := by
    have h1 : 1 ≤ (C₁ + 1) ^ 2 := one_le_pow₀ (by linarith)
    have h2 : 1 ≤ W ^ 2 := one_le_pow₀ hW1
    have h3 : 1 ≤ V ^ 4 := one_le_pow₀ hV
    have : 1 ≤ (C₁ + 1) ^ 2 * W ^ 2 := one_le_mul_of_one_le_of_one_le h1 h2
    have : 1 ≤ (C₁ + 1) ^ 2 * W ^ 2 * V ^ 4 := one_le_mul_of_one_le_of_one_le this h3
    rw [hk₁]
    nlinarith
  have hKr : 8 * (C₁ * W + V) ^ 2 * (V * η * (2 * V)) ≤ k₁ := by
    have h1 : C₁ * W + V ≤ (C₁ + 1) * W * V := by
      have h5 : C₁ * W ≤ C₁ * W * V := le_mul_of_one_le_right (by positivity) hV
      have h6 : V ≤ W * V := le_mul_of_one_le_left hV0.le hW1
      nlinarith
    have h2 : (C₁ * W + V) ^ 2 ≤ ((C₁ + 1) * W * V) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h1 2
    have h3 : V * η * (2 * V) ≤ 2 * V ^ 2 := by nlinarith
    calc 8 * (C₁ * W + V) ^ 2 * (V * η * (2 * V)) ≤ 8 * ((C₁ + 1) * W * V) ^ 2 * (2 * V ^ 2) :=
          mul_le_mul (by linarith) h3 (by positivity) (by positivity)
      _ = k₁ := by rw [hk₁]; ring
  have hKr0 : 0 ≤ 8 * (C₁ * W + V) ^ 2 * (V * η * (2 * V)) := by positivity
  have hKx : 8 * (C₁ * W + V) ^ 2 * (V * η * (2 * V)) +
      V * η * (8 * (8 * (C₁ * W + V) ^ 2 * (V * η * (2 * V))) ^ 2) ≤ 9 * V * k₁ ^ 2 := by
    have h1 : V * η ≤ V := by nlinarith
    have h2 : (8 * (C₁ * W + V) ^ 2 * (V * η * (2 * V))) ^ 2 ≤ k₁ ^ 2 :=
      pow_le_pow_left₀ hKr0 hKr 2
    have h3 : V * η * (8 * (8 * (C₁ * W + V) ^ 2 * (V * η * (2 * V))) ^ 2) ≤ V * (8 * k₁ ^ 2) :=
      mul_le_mul h1 (by linarith) (by positivity) hV0.le
    have h4 : k₁ ≤ V * k₁ ^ 2 := by nlinarith
    nlinarith
  have hstep : ∀ t ∈ Finset.range k₀, 200 * (V + 2) ^ 2 *
      (8 * (C₁ * W + V) ^ 2 * (V * η * (2 * V)) +
        V * η * (8 * (8 * (C₁ * W + V) ^ 2 * (V * η * (2 * V))) ^ 2)) *
      Real.sqrt (gridTime g (t + 1) - gridTime g t) ^ 3 / (V ^ (-(A₁ + 1))) ^ 2 ≤
      4147200 * (C₁ + 1) ^ 4 / V ^ 4 * (gridTime g (t + 1) - gridTime g t) := by
    intro t ht
    have htn : t < n := lt_of_lt_of_le (Finset.mem_range.1 ht) hk₀
    obtain ⟨hΔ0, hΔm, -⟩ := tm_step g (le_refl (0 : ℝ)) htn
    set Δ := gridTime g (t + 1) - gridTime g t with hΔ
    have hs3 : Real.sqrt Δ ^ 3 ≤ Δ * (W ^ 6 * V ^ 17)⁻¹ := by
      have e : Real.sqrt Δ ^ 3 = Δ * Real.sqrt Δ := by
        rw [pow_succ, Real.sq_sqrt hΔ0.le]
      rw [e]
      exact mul_le_mul_of_nonneg_left ((Real.sqrt_le_sqrt hΔm).trans hm) hΔ0.le
    have hV2 : (V + 2) ^ 2 ≤ 9 * V ^ 2 := by nlinarith
    rw [hr]
    calc 200 * (V + 2) ^ 2 * (8 * (C₁ * W + V) ^ 2 * (V * η * (2 * V)) +
          V * η * (8 * (8 * (C₁ * W + V) ^ 2 * (V * η * (2 * V))) ^ 2)) * Real.sqrt Δ ^ 3 /
          ((W * V)⁻¹) ^ 2
        ≤ 200 * (9 * V ^ 2) * (9 * V * k₁ ^ 2) * (Δ * (W ^ 6 * V ^ 17)⁻¹) / ((W * V)⁻¹) ^ 2 := by
          gcongr
      _ = 4147200 * (C₁ + 1) ^ 4 / V ^ 4 * Δ := by
          rw [hk₁]
          field_simp
          ring
  calc _ ≤ ∑ t ∈ Finset.range k₀,
        4147200 * (C₁ + 1) ^ 4 / V ^ 4 * (gridTime g (t + 1) - gridTime g t) :=
        Finset.sum_le_sum hstep
    _ = 4147200 * (C₁ + 1) ^ 4 / V ^ 4 *
        ∑ t ∈ Finset.range k₀, (gridTime g (t + 1) - gridTime g t) := by rw [Finset.mul_sum]
    _ ≤ 4147200 * (C₁ + 1) ^ 4 / V ^ 4 * V :=
        mul_le_mul_of_nonneg_left (hT.trans hTV) (by positivity)
    _ ≤ V / V ^ 4 * V := by gcongr
    _ = 1 / V ^ 2 := by field_simp


section Kernels

variable {l : ℕ} [NeZero l]

/-- `Im(E + γm) = γ Im m`. -/
private theorem tm_zim (E γ : ℝ) (m : ℂ) : ((E : ℂ) + ((γ : ℝ) : ℂ) * m).im = γ * m.im := by
  simp

/-- `‖v‖²_{2,μ} = η∑v_i²` for a real vector. -/
private theorem tm_mu2r {η : ℝ} (hη : 0 ≤ η) (v : Site l → ℝ) :
    muNorm l η 2 (fun i => ((v i : ℝ) : ℂ)) ^ 2 = η * ∑ i, v i ^ 2 := by
  rw [tm_mu2 hη]
  simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- `F₀²φ` in `μ` for a real `φ`: `(F₀²φ)_i = η∑_c|F_ic|²(η∑_y|F_cy|²φ_y)`. -/
private theorem tm_KK (η : ℝ) (z : ℂ) (φ : Site l → ℝ) (i : Site l) :
    muApply l η (muComp l η (kernelSq l z) (kernelSq l z)) (fun y => ((φ y : ℝ) : ℂ)) i =
      ((η * ∑ c, ‖freeKernel l z i c‖ ^ 2 * (η * ∑ y, ‖freeKernel l z c y‖ ^ 2 * φ y) : ℝ) :
        ℂ) := by
  simp only [muApply, muComp, kernelSq, of_apply]
  push_cast
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun y _ => ?_
  ring

/-- `D₂f` in `μ` for a real `f`, `D₂` of `μ`-kernel `|D_ij|²`. -/
private theorem tm_D2 (η : ℝ) (D : Matrix (Site l) (Site l) ℂ) (f : Site l → ℝ) (i : Site l) :
    muApply l η (of fun i j => ((‖D i j‖ ^ 2 : ℝ) : ℂ)) (fun j => ((f j : ℝ) : ℂ)) i =
      ((η * ∑ j, f j * ‖D i j‖ ^ 2 : ℝ) : ℂ) := by
  simp only [muApply, of_apply]
  push_cast
  refine congrArg _ (Finset.sum_congr rfl fun j _ => ?_)
  ring

/-- `‖D₂f‖²_{2,μ} = η∑_i(η∑_jf_j|D_ij|²)²` for a real `f`. -/
private theorem tm_D2n {η : ℝ} (hη : 0 ≤ η) (D : Matrix (Site l) (Site l) ℂ) (f : Site l → ℝ) :
    muNorm l η 2 (muApply l η (of fun i j => ((‖D i j‖ ^ 2 : ℝ) : ℂ))
      (fun j => ((f j : ℝ) : ℂ))) ^ 2 = η * ∑ i, (η * ∑ j, f j * ‖D i j‖ ^ 2) ^ 2 := by
  have e : muApply l η (of fun i j => ((‖D i j‖ ^ 2 : ℝ) : ℂ)) (fun j => ((f j : ℝ) : ℂ)) =
      fun i => ((η * ∑ j, f j * ‖D i j‖ ^ 2 : ℝ) : ℂ) := funext (tm_D2 η D f)
  rw [e, tm_mu2r hη]

/-- `‖f‖_{q,μ} ≥ 0` for `η ≥ 0`. -/
private theorem tm_mu_nonneg {η : ℝ} (hη : 0 ≤ η) (q : ℝ) (f : Site l → ℂ) :
    0 ≤ muNorm l η q f :=
  Real.rpow_nonneg (mul_nonneg hη (Finset.sum_nonneg fun x _ => by positivity)) _

/-- Pairing with the atom `δ_x^μ = 1_x/η`: `∑_jf_jδ_x^μ(j) = f_x/η`. -/
private theorem tm_atom_sum (η : ℝ) (x : Site l) (f : Site l → ℝ) :
    ∑ j, f j * (if j = x then 1 / η else 0) = f x / η := by
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  ring

/-- `‖δ_x^μ‖²_{2,μ} = 1/η`. -/
private theorem tm_atom_norm {η : ℝ} (hη : 0 < η) (x : Site l) :
    η * ∑ j, (if j = x then 1 / η else 0) ^ 2 = 1 / η := by
  have e : ∀ j : Site l, (if j = x then 1 / η else 0) ^ 2 =
      (if j = x then 1 / η else 0) * (if j = x then 1 / η else 0) := fun j => sq _
  simp only [e, tm_atom_sum η x]
  simp only [if_true]
  field_simp

/-- `F₀²δ_x^μ` for a symmetric `F`: `(F₀²δ_x^μ)_i = η∑_c|F_xc|²|F_ci|²`. -/
private theorem tm_atom_KK {η : ℝ} (hη : 0 < η) (F : Matrix (Site l) (Site l) ℂ)
    (hF : ∀ i j, ‖F j i‖ ^ 2 = ‖F i j‖ ^ 2) (x i : Site l) :
    η * ∑ c, ‖F i c‖ ^ 2 * (η * ∑ k, ‖F c k‖ ^ 2 * (if k = x then 1 / η else 0)) =
      η * ∑ c, ‖F x c‖ ^ 2 * ‖F c i‖ ^ 2 := by
  congr 1
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [tm_atom_sum η x (fun k => ‖F c k‖ ^ 2), hF x c, hF c i]
  field_simp

/-- The split of `D₂ψ` at the atom: with `φ = δ_x^μ`,
`‖D₂ψ‖²_{2,μ} ≤ 2‖D₁e_x‖⁴_{4,μ} + 2‖D₂(ψ − φ)‖²_{2,μ}`. -/
private theorem tm_split {η : ℝ} (hη : 0 < η) (D : Matrix (Site l) (Site l) ℂ) (ψ : Site l → ℝ)
    (x : Site l) :
    η * ∑ i, (η * ∑ j, ψ j * ‖D i j‖ ^ 2) ^ 2 ≤ 2 * (η * ∑ i, ‖D i x‖ ^ 4) +
      2 * (η * ∑ i, (η * ∑ j, (ψ j - (if j = x then 1 / η else 0)) * ‖D i j‖ ^ 2) ^ 2) := by
  have hsplit : ∀ i, η * ∑ j, ψ j * ‖D i j‖ ^ 2 = ‖D i x‖ ^ 2 +
      η * ∑ j, (ψ j - (if j = x then 1 / η else 0)) * ‖D i j‖ ^ 2 := fun i => by
    have h1 : η * ∑ j, ‖D i j‖ ^ 2 * (if j = x then 1 / η else 0) = ‖D i x‖ ^ 2 := by
      rw [tm_atom_sum η x (fun j => ‖D i j‖ ^ 2)]
      field_simp
    rw [← h1, ← mul_add, ← Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by ring
  simp only [hsplit]
  have h2 : ∀ a b : ℝ, (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := fun a b => by
    nlinarith [sq_nonneg (a - b)]
  calc η * ∑ i, (‖D i x‖ ^ 2 + η * ∑ j, (ψ j - (if j = x then 1 / η else 0)) * ‖D i j‖ ^ 2) ^ 2
      ≤ η * ∑ i, (2 * (‖D i x‖ ^ 2) ^ 2 +
          2 * (η * ∑ j, (ψ j - (if j = x then 1 / η else 0)) * ‖D i j‖ ^ 2) ^ 2) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => h2 _ _) hη.le
    _ = 2 * (η * ∑ i, ‖D i x‖ ^ 4) +
        2 * (η * ∑ i, (η * ∑ j, (ψ j - (if j = x then 1 / η else 0)) * ‖D i j‖ ^ 2) ^ 2) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        have e : ∑ i, (‖D i x‖ ^ 2) ^ 2 = ∑ i, ‖D i x‖ ^ 4 :=
          Finset.sum_congr rfl fun i _ => by ring
        rw [e]
        ring

/-- The weight near the atom: if `F₀ψ = 2Y(ψ − δ_x^μ)`, `‖F₀ψ‖² ≤ 4‖F₀δ_x^μ‖²` and
`η∑_i|F_ix|⁴ ≤ C_F Y`, then `‖ψ − δ_x^μ‖²_{2,μ} ≤ C_F/Y`. -/
private theorem tm_psi_delta {η Y CF : ℝ} (hη : 0 < η) (hY : 0 < Y) (F : Matrix (Site l) (Site l) ℂ)
    (ψ : Site l → ℝ) (x : Site l)
    (h2 : ∀ i, η * ∑ j, ‖F i j‖ ^ 2 * ψ j = 2 * Y * (ψ i - (if i = x then 1 / η else 0)))
    (h4 : η * ∑ i, (η * ∑ j, ‖F i j‖ ^ 2 * ψ j) ^ 2 ≤
      4 * (η * ∑ i, (η * ∑ j, ‖F i j‖ ^ 2 * (if j = x then 1 / η else 0)) ^ 2))
    (hm : η * ∑ i, ‖F i x‖ ^ 4 ≤ CF * Y) :
    η * ∑ i, (ψ i - (if i = x then 1 / η else 0)) ^ 2 ≤ CF / Y := by
  have e : ∀ i, ψ i - (if i = x then 1 / η else 0) = (η * ∑ j, ‖F i j‖ ^ 2 * ψ j) / (2 * Y) :=
    fun i => by rw [eq_div_iff (by positivity), h2 i]; ring
  have hKφ : ∀ i, η * ∑ j, ‖F i j‖ ^ 2 * (if j = x then 1 / η else 0) = ‖F i x‖ ^ 2 := fun i => by
    rw [tm_atom_sum η x (fun j => ‖F i j‖ ^ 2)]
    field_simp
  have h1 : η * ∑ i, (ψ i - (if i = x then 1 / η else 0)) ^ 2 =
      (η * ∑ i, (η * ∑ j, ‖F i j‖ ^ 2 * ψ j) ^ 2) / (4 * Y ^ 2) := by
    simp only [e, div_pow, ← Finset.sum_div]
    ring
  have h3 : η * ∑ i, (η * ∑ j, ‖F i j‖ ^ 2 * (if j = x then 1 / η else 0)) ^ 2 =
      η * ∑ i, ‖F i x‖ ^ 4 := by
    simp only [hKφ]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [h3] at h4
  rw [h1, div_le_div_iff₀ (by positivity) hY]
  have h5 : η * ∑ i, (η * ∑ j, ‖F i j‖ ^ 2 * ψ j) ^ 2 ≤ 4 * (CF * Y) := h4.trans (by linarith)
  nlinarith

/-- The atom bound of the maximum: if `ψ ≥ δ_x^μ ≥ 0`, then
`‖w_x‖⁴_{4,μ} = η∑_i|(G − F)_ix|⁴ ≤ η∑_i(η∑_jψ_j|(G − F)_ij|²)²`. -/
private theorem tm_atom_cmp {η : ℝ} (hη : 0 < η) (G F : Matrix (Site l) (Site l) ℂ)
    (ψ : Site l → ℝ) (x : Site l) (hψ0 : ∀ j, 0 ≤ ψ j) (hψ : 1 / η ≤ ψ x) :
    η * ∑ i, ‖G i x - F i x‖ ^ 4 ≤ η * ∑ i, (η * ∑ j, ψ j * ‖G i j - F i j‖ ^ 2) ^ 2 := by
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) hη.le
  have h1 : ‖G i x - F i x‖ ^ 2 ≤ η * ∑ j, ψ j * ‖G i j - F i j‖ ^ 2 := by
    have h2 : η * (ψ x * ‖G i x - F i x‖ ^ 2) ≤ η * ∑ j, ψ j * ‖G i j - F i j‖ ^ 2 :=
      mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun j => ψ j * ‖G i j - F i j‖ ^ 2)
        (fun j _ => mul_nonneg (hψ0 j) (sq_nonneg _)) (Finset.mem_univ x)) hη.le
    have h3 : 1 ≤ η * ψ x := by
      rw [div_le_iff₀ hη] at hψ
      linarith
    have h4 : ‖G i x - F i x‖ ^ 2 ≤ η * ψ x * ‖G i x - F i x‖ ^ 2 :=
      le_mul_of_one_le_left (sq_nonneg _) h3
    rw [mul_assoc] at h4
    exact h4.trans h2
  calc ‖G i x - F i x‖ ^ 4 = (‖G i x - F i x‖ ^ 2) ^ 2 := by ring
    _ ≤ _ := pow_le_pow_left₀ (sq_nonneg _) h1 2

end Kernels

section Sup

variable {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

/-- The maximum over the reached nodes is monotone: for `r ≤ r₀`, `0 ≤ Φ₁ ≤ Φ₂` with `Φ₁(·, k)`
measurable and the maximum of `Φ₂` over the nodes reached with radius `r₀` integrable, the
maximum of `Φ₁` over the nodes reached with radius `r` is integrable with at most the same
expectation. -/
private theorem tm_sup (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)]
    {E 𝔪 cg ρ : ℝ} {m : ℂ} {g : GridNodes n} {Lb r r₀ : ℝ} {τ : GridSpace (Site l) n Ωs → ℕ}
    {k₀ : ℕ} (hr : r ≤ r₀)
    (hnode : ∀ k, MeasurableSet[gridPast k]
      {ω : GridSpace (Site l) n Ωs | typNode E 𝔪 cg ρ m g Lb Lb Lb ω k})
    (hτ : IsStopIdx 0 τ) (Φ₁ Φ₂ : GridSpace (Site l) n Ωs → ℕ → ℝ)
    (h0 : ∀ ω k, 0 ≤ Φ₁ ω k) (hle : ∀ ω k, Φ₁ ω k ≤ Φ₂ ω k)
    (hm : ∀ k, Measurable fun ω => Φ₁ ω k)
    (hI : Integrable (fun ω => ⨆ k : Fin (k₀ + 1),
      {ω | typReach E 𝔪 cg ρ m g Lb Lb Lb r₀ τ ω k}.indicator (fun ω => Φ₂ ω k) ω)
      (gridMeasure P)) :
    Integrable (typSup E 𝔪 cg ρ m g Lb Lb Lb r τ k₀ Φ₁) (gridMeasure P) ∧
      ∫ ω, typSup E 𝔪 cg ρ m g Lb Lb Lb r τ k₀ Φ₁ ω ∂(gridMeasure P) ≤
        ∫ ω, (⨆ k : Fin (k₀ + 1), {ω | typReach E 𝔪 cg ρ m g Lb Lb Lb r₀ τ ω k}.indicator
          (fun ω => Φ₂ ω k) ω) ∂(gridMeasure P) := by
  classical
  have hreach : ∀ ω k, typReach E 𝔪 cg ρ m g Lb Lb Lb r τ ω k →
      typReach E 𝔪 cg ρ m g Lb Lb Lb r₀ τ ω k := fun ω k h =>
    ⟨h.1, fun j hj => ⟨(h.2 j hj).1, (h.2 j hj).2.trans_le hr⟩⟩
  have hpt : ∀ ω, typSup E 𝔪 cg ρ m g Lb Lb Lb r τ k₀ Φ₁ ω ≤
      ⨆ k : Fin (k₀ + 1), {ω | typReach E 𝔪 cg ρ m g Lb Lb Lb r₀ τ ω k}.indicator
        (fun ω => Φ₂ ω k) ω := by
    intro ω
    unfold typSup
    refine ciSup_mono (Set.finite_range _).bddAbove fun k => ?_
    by_cases h : typReach E 𝔪 cg ρ m g Lb Lb Lb r τ ω k
    · rw [if_pos h, Set.indicator_of_mem (show ω ∈ {ω | typReach E 𝔪 cg ρ m g Lb Lb Lb r₀ τ ω k}
        from hreach ω k h)]
      exact hle ω k
    · rw [if_neg h]
      exact Set.indicator_nonneg (fun ω _ => (h0 ω k).trans (hle ω k)) ω
  have hnn : ∀ ω, 0 ≤ typSup E 𝔪 cg ρ m g Lb Lb Lb r τ k₀ Φ₁ ω := by
    intro ω
    unfold typSup
    refine le_trans ?_ (le_ciSup (Set.finite_range _).bddAbove (0 : Fin (k₀ + 1)))
    split_ifs
    · exact h0 ω _
    · exact le_rfl
  have hmeas : Measurable (typSup E 𝔪 cg ρ m g Lb Lb Lb r τ k₀ Φ₁) := by
    unfold typSup
    refine Measurable.iSup fun k => Measurable.ite ?_ (hm k) measurable_const
    exact gridPast_le k _ (tm_reach_meas hnode hτ k)
  refine ⟨hI.mono' hmeas.aestronglyMeasurable (ae_of_all _ fun ω => ?_), ?_⟩
  · rw [Real.norm_of_nonneg (hnn ω)]
    exact hpt ω
  · exact integral_mono_of_nonneg (ae_of_all _ hnn) hI (ae_of_all _ hpt)

end Sup

set_option maxHeartbeats 1000000 in -- the assembly of (13.27) from the maximal estimate
/-- The statement of (13.27) [cl:mixture], proved from the maximal estimate for the weights
`ψ ≥ δ_x^μ` and `ψ ≥ p_x²`. -/
private theorem tm_mixture (aE cg Cg : ℝ) (haE : 0 < aE) (hcg : 0 < cg) (hCg : 0 < Cg) :
    ∀ CL CT aρ : ℝ, 4 ≤ CL → 0 < CT → CT ≤ 7 → 19 ≤ aρ →
    ∃ C C' δ₀ Ar₀ Ag : ℝ, 0 < C ∧ 0 ≤ C' ∧ 0 < δ₀ ∧ 0 ≤ Ar₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
    ∃ 𝔪₀ : ℝ, ∀ 𝔪 : ℝ, 𝔪₀ ≤ 𝔪 →
    ∀ (l : ℕ) [NeZero l], 𝔪 ^ 4 ≤ (l : ℝ) → (l : ℝ) ≤ 𝔪 ^ CL →
    ∀ E : ℝ, |E| ≤ 𝔪 ^ (-aE) → ∀ m : ℂ, FreeRoot l E (1 / 𝔪) m → FreeGapHyp l 𝔪 E m cg Cg →
    let z : ℂ := E + ((1 / 𝔪 : ℝ) : ℂ) * m
    |E| / z.im ≤ Real.log 𝔪 ^ 2 →
    ∀ (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (g : GridNodes n),
    g.time (Fin.last n) ≤ CT * Real.log 𝔪 → g.MeshCond ((l : ℝ) ^ 2) Ag →
    let ρ := ((l : ℝ) ^ 2) ^ (-aρ)
    let T₀ := m.im ^ δ
    ∀ τ : GridSpace (Site l) n Ωs → ℕ, IsStopIdx 0 τ → (∀ a ω, τ (siteShift a ω) = τ ω) →
    ∀ Ar : ℝ, Ar₀ ≤ Ar → ∀ k₀ ≤ nodeT0 g T₀, ∀ x : Site l,
    let r := ((l : ℝ) ^ 2) ^ (-Ar)
    let f₁ := typSup E 𝔪 cg ρ m g T₀ T₀ T₀ r τ k₀ fun ω k =>
      muNorm l z.im 4 (wCol l z (typData E 𝔪 ρ m g ω k).G x) ^ 4
    let f₂ := typSup E 𝔪 cg ρ m g T₀ T₀ T₀ r τ k₀ fun ω k =>
      muNorm l z.im 2 (typF1 E 𝔪 ρ m g ω k fun j => colProfile l z x j ^ 2) ^ 2
    Integrable f₁ (gridMeasure P) ∧ ∫ ω, f₁ ω ∂(gridMeasure P) ≤ C * T₀ ^ C' / m.im ∧
      Integrable f₂ (gridMeasure P) ∧ ∫ ω, f₂ ω ∂(gridMeasure P) ≤ C * T₀ ^ C' / m.im := by
  intro CL CT aρ hCL hCT0 hCT haρ
  obtain ⟨C₁, A₁, 𝔪₁, hC₁, hA₁, -, hpsi⟩ := tm_psi aE cg Cg CL CT aρ haE hcg hCL hCT haρ
  obtain ⟨Cp, 𝔪p, hCp, hconv⟩ := colProfile_conv aE haE
  obtain ⟨CF, 𝔪F, hCF, hmom⟩ := freeKernel_moments aE haE
  obtain ⟨𝔪f, hfree⟩ := tm_free aE haE
  obtain ⟨𝔪y, hYw⟩ := tm_Y aE haE
  obtain ⟨CD, C'D, δD, hCD, hC'D, hδD, hdrift⟩ :=
    typ_driftCol aE cg Cg haE hcg hCg CL CT aρ hCL hCT0 hCT haρ
  obtain ⟨𝔪s, hstop⟩ := typStop_isStopIdx aE cg Cg CL CT aρ haE hcg hCL hCT haρ
  have hcB0 : 0 ≤ 4 * CD * Cp + 2 * CD * (1 + CF) := by
    have := mul_pos hCD hCp
    have := mul_pos hCD (by linarith : (0 : ℝ) < 1 + CF)
    linarith
  have hcq0 : 0 ≤ 48 * C₁ ^ 2 * Cp ^ 2 := by positivity
  refine ⟨40 * ((4 * CD * Cp + 2 * CD * (1 + CF)) + 48 * C₁ ^ 2 * Cp ^ 2 + 1) +
      32 * (4 * CD * Cp + 2 * CD * (1 + CF)) + 16, (3 + 324 * C₁ ^ 2) + C'D + 3, min δD 1,
    A₁ + 1, 12 * A₁ + 34, by positivity, by positivity, lt_min hδD one_pos, by linarith,
    fun δ hδ hδ₀ => ?_⟩
  obtain ⟨𝔪D, hdr⟩ := hdrift δ hδ (hδ₀.trans (min_le_left _ _))
  refine ⟨max (max (max 𝔪₁ 𝔪p) (max 𝔪F 𝔪f)) (max (max 𝔪y 𝔪D)
    (max 𝔪s (max Cp (max (max 2 C₁) (4147200 * (C₁ + 1) ^ 4))))), ?_⟩
  intro 𝔪 h𝔪 l _ hl hlC E hE m hm hgap z hlow n Ωs _ P _ g hT hmesh ρ T₀ τ hτ hτs Ar hAr
    k₀ hk₀ x r f₁ f₂
  simp only [max_le_iff] at h𝔪
  obtain ⟨⟨⟨h𝔪1, h𝔪p⟩, h𝔪F, h𝔪f⟩, ⟨h𝔪y, h𝔪D⟩, h𝔪s, h𝔪C, ⟨h𝔪2, h𝔪C₁⟩, h𝔪c⟩ := h𝔪
  have : IsProbabilityMeasure (stdGauss (Site l)) := by unfold stdGauss; infer_instance
  have : IsProbabilityMeasure (gridMeasure (ι := Site l) (n := n) P) := by
    unfold gridMeasure; infer_instance
  set μ := gridMeasure (ι := Site l) (n := n) P with hμ
  have h𝔪0 : 0 < 𝔪 := by linarith
  obtain ⟨hY1, hY𝔪⟩ := hYw 𝔪 h𝔪y l hl E hE m hm
  have hY0 : 0 < m.im := by linarith
  have hzim : z.im = 1 / 𝔪 * m.im := tm_zim E (1 / 𝔪) m
  have hη : 0 < z.im := hm.1
  have hη1 : z.im ≤ 1 := by
    rw [hzim, div_mul_eq_mul_div, one_mul, div_le_one h𝔪0]
    exact hY𝔪
  set V : ℝ := (l : ℝ) ^ 2 with hV
  have hV8 : 𝔪 ^ 8 ≤ V := by
    calc 𝔪 ^ 8 = (𝔪 ^ 4) ^ 2 := by ring
      _ ≤ V := pow_le_pow_left₀ (by positivity) hl 2
  have h𝔪V : 𝔪 ≤ V := (le_self_pow₀ (by linarith) (by norm_num)).trans hV8
  have hV1 : 1 ≤ V := by linarith
  have hV0 : 0 < V := by linarith
  have hYV : m.im ≤ V := hY𝔪.trans h𝔪V
  have hT₀1 : 1 ≤ T₀ := Real.one_le_rpow hY1 hδ.le
  have hT₀0 : 0 < T₀ := by linarith
  have hT₀Y : T₀ ≤ m.im := by
    calc T₀ = m.im ^ δ := rfl
      _ ≤ m.im ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hY1 (hδ₀.trans (min_le_right _ _))
      _ = m.im := Real.rpow_one _
  obtain ⟨hsk₀, hk₀n⟩ := tm_nodeT0 g hT₀1 hk₀
  have hlog0 : 0 ≤ Real.log T₀ := Real.log_nonneg hT₀1
  have hlogT : Real.log T₀ ≤ T₀ := by
    have := Real.log_le_sub_one_of_pos hT₀0
    linarith
  have hmeshV : g.mesh ≤ V ^ (-(12 * A₁ + 34)) := hmesh
  have hmesh1 : g.mesh ≤ 1 :=
    hmeshV.trans (Real.rpow_le_one_of_one_le_of_nonpos hV1 (by linarith))
  have hTs : ∑ t ∈ Finset.range k₀, (gridTime g (t + 1) - gridTime g t) ≤ Real.log T₀ := by
    rw [Finset.sum_range_sub (fun t => gridTime g t), tm_gridTime0, sub_zero]
    exact hsk₀
  set r₀ : ℝ := V ^ (-(A₁ + 1)) with hr₀
  have hr₀0 : 0 < r₀ := Real.rpow_pos_of_pos hV0 _
  have hr₀1 : r₀ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hV1 (by linarith)
  have hr₀B : r₀ ≤ 1 / C₁ * V ^ (-A₁) := by
    have e : r₀ = V ^ (-A₁) * V⁻¹ := by
      rw [hr₀, show -(A₁ + 1) = -A₁ + -1 by ring, Real.rpow_add hV0, Real.rpow_neg_one]
    rw [e, mul_comm (1 / C₁)]
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hV0.le _)
    rw [one_div]
    exact inv_anti₀ (by linarith) (h𝔪C₁.trans h𝔪V)
  have hrr₀ : r ≤ r₀ := Real.rpow_le_rpow_of_exponent_le hV1 (by linarith)
  have hnode : ∀ k, MeasurableSet[gridPast k]
      {ω : GridSpace (Site l) n Ωs | typNode E 𝔪 cg ρ m g T₀ T₀ T₀ ω k} := fun k =>
    ((hstop 𝔪 h𝔪s l hl hlC E hE m hm hgap n Ωs g hT T₀ T₀ T₀ T₀ 0 0 0 0).1 k).1
  obtain ⟨hFs, hFrow, -⟩ := hfree 𝔪 h𝔪f l hl E hE m hm
  -- the error sum
  have hε := tm_err g (η := z.im) k₀ hV1 hη.le hη1 hC₁ hA₁ (h𝔪c.trans h𝔪V) hTs
    (hlogT.trans (hT₀Y.trans hYV)) hmeshV hk₀n
  set ε := ∑ t ∈ Finset.range k₀, 200 * (V + 2) ^ 2 *
      (8 * (C₁ * V ^ A₁ + V) ^ 2 * (V * z.im * (2 * V)) +
        V * z.im * (8 * (8 * (C₁ * V ^ A₁ + V) ^ 2 * (V * z.im * (2 * V))) ^ 2)) *
      Real.sqrt (gridTime g (t + 1) - gridTime g t) ^ 3 / (V ^ (-(A₁ + 1))) ^ 2 with hεd
  have hε0 : 0 ≤ ε := by
    refine Finset.sum_nonneg fun t _ => div_nonneg (mul_nonneg (mul_nonneg (by positivity)
      (add_nonneg ?_ ?_)) (pow_nonneg (Real.sqrt_nonneg _) 3)) (sq_nonneg _)
    · exact mul_nonneg (by positivity) (mul_nonneg (mul_nonneg hV0.le hη.le) (by positivity))
    · exact mul_nonneg (mul_nonneg hV0.le hη.le) (by positivity)
  have hV2 : V ≤ V ^ 2 := le_self_pow₀ hV1 (by norm_num)
  have hεY : ε ≤ 1 / m.im := hε.trans (one_div_le_one_div_of_le hY0 (hYV.trans hV2))
  have hηVε : z.im * V * ε ^ 2 ≤ 1 / m.im := by
    have h1 : ε ^ 2 ≤ (1 / V ^ 2) ^ 2 := pow_le_pow_left₀ hε0 hε 2
    have h2 : z.im * V * ε ^ 2 ≤ 1 * V * (1 / V ^ 2) ^ 2 :=
      mul_le_mul (mul_le_mul_of_nonneg_right hη1 hV0.le) h1 (sq_nonneg _) (by positivity)
    have h3 : 1 * V * (1 / V ^ 2) ^ 2 ≤ 1 / V := by
      have e : 1 * V * (1 / V ^ 2) ^ 2 = 1 / V * (1 / V ^ 2) := by field_simp
      rw [e]
      exact mul_le_of_le_one_right (by positivity) (by
        rw [div_le_one (by positivity)]; nlinarith)
    exact h2.trans (h3.trans (one_div_le_one_div_of_le hY0 hYV))
  have hexp : Real.exp ((3 + 324 * C₁ ^ 2) * Real.log T₀) = T₀ ^ (3 + 324 * C₁ ^ 2) := by
    rw [Real.rpow_def_of_pos hT₀0, mul_comm]
  -- the maximal estimate for a weight `ψ`
  have hmain : ∀ ψ : Site l → ℝ, (∀ j, 0 ≤ ψ j) → (∀ j, ψ j ≤ 2 * V) →
      (∀ i, z.im * ∑ j, ‖freeKernel l z i j‖ ^ 2 * ψ j ≤ 2 * m.im * ψ i) →
      z.im * ∑ i, (z.im * ∑ j, ‖freeKernel l z i j‖ ^ 2 *
        (z.im * ∑ k, ‖freeKernel l z j k‖ ^ 2 * ψ k)) ^ 2 ≤ 4 * Cp ^ 2 * m.im →
      (∀ t < k₀, ∃ b : GridSpace (Site l) n Ωs → ℝ, Integrable b μ ∧
        (∀ ω, {ω | typLive E 𝔪 cg ρ m g T₀ T₀ T₀ τ ω t}.indicator (fun ω =>
          z.im * ∑ i, (z.im * ∑ j, ψ j * ‖typDrift E 𝔪 ρ m g ω t i j‖ ^ 2) ^ 2) ω ≤ b ω) ∧
        ∫ ω, b ω ∂μ ≤ (4 * CD * Cp + 2 * CD * (1 + CF)) * T₀ ^ C'D / m.im) →
      Integrable (fun ω => ⨆ k : Fin (k₀ + 1),
        {ω | typReach E 𝔪 cg ρ m g T₀ T₀ T₀ r₀ τ ω k}.indicator (fun ω => z.im * ∑ i,
          (z.im * ∑ j, ψ j * ‖(typData E 𝔪 ρ m g ω k).G i j - freeKernel l z i j‖ ^ 2) ^ 2) ω)
        μ ∧
      ∫ ω, (⨆ k : Fin (k₀ + 1),
        {ω | typReach E 𝔪 cg ρ m g T₀ T₀ T₀ r₀ τ ω k}.indicator (fun ω => z.im * ∑ i,
          (z.im * ∑ j, ψ j * ‖(typData E 𝔪 ρ m g ω k).G i j - freeKernel l z i j‖ ^ 2) ^ 2) ω)
        ∂μ ≤ (40 * ((4 * CD * Cp + 2 * CD * (1 + CF)) + 48 * C₁ ^ 2 * Cp ^ 2 + 1) +
          32 * (4 * CD * Cp + 2 * CD * (1 + CF)) + 16) *
          T₀ ^ ((3 + 324 * C₁ ^ 2) + C'D + 3) / m.im := by
    intro ψ hψ0 hψB hFψ hQ hBD
    have hBD0 : 0 ≤ (4 * CD * Cp + 2 * CD * (1 + CF)) * T₀ ^ C'D / m.im :=
      div_nonneg (mul_nonneg hcB0 (Real.rpow_nonneg hT₀0.le _)) hY0.le
    obtain ⟨hI, hle⟩ := hpsi 𝔪 h𝔪1 l hl hlC E hE m hm hgap n Ωs P g hT hmesh1 T₀ τ hτ k₀ hk₀n
      (Real.log T₀) hsk₀ r₀ hr₀0 hr₀B hr₀1 ψ hψ0 hψB hFψ (4 * Cp ^ 2 * m.im)
      ((4 * CD * Cp + 2 * CD * (1 + CF)) * T₀ ^ C'D / m.im) hQ hBD0 hBD
    refine ⟨hI, hle.trans ?_⟩
    have hq : 12 * C₁ ^ 2 * (4 * Cp ^ 2 * m.im) / m.im ^ 2 ≤ 48 * C₁ ^ 2 * Cp ^ 2 / m.im := by
      rw [show 12 * C₁ ^ 2 * (4 * Cp ^ 2 * m.im) / m.im ^ 2 = 48 * C₁ ^ 2 * Cp ^ 2 / m.im by
        field_simp; norm_num]
    exact tm_arith (Y := m.im) (T₀ := T₀) (T := Real.log T₀)
      (BD := (4 * CD * Cp + 2 * CD * (1 + CF)) * T₀ ^ C'D / m.im)
      (q := 12 * C₁ ^ 2 * (4 * Cp ^ 2 * m.im) / m.im ^ 2) (ε := ε)
      (cB := 4 * CD * Cp + 2 * CD * (1 + CF)) (cq := 48 * C₁ ^ 2 * Cp ^ 2)
      (K₁ := 3 + 324 * C₁ ^ 2) (D' := C'D) (η := z.im) (V := V) hY1 hT₀1 hlog0 hlogT
      (by positivity) hC'D hcB0 hcq0 hBD0 le_rfl (by positivity) hq hε0 hεY hηVε hexp
  -- the live events and the drift inputs
  have hAs : ∀ t (a : Site l) (ω : GridSpace (Site l) n Ωs),
      siteShift a ω ∈ {ω | typLive E 𝔪 cg ρ m g T₀ T₀ T₀ τ ω t} ↔
        ω ∈ {ω | typLive E 𝔪 cg ρ m g T₀ T₀ T₀ τ ω t} := by
    intro t a ω
    simp only [Set.mem_setOf_eq, typLive, hτs]
    exact and_congr Iff.rfl (forall₂_congr fun j _ =>
      (typTests_shift E 𝔪 cg ρ m g T₀ T₀ T₀ 0 0 a ω j).1)
  have hAm : ∀ t, MeasurableSet {ω : GridSpace (Site l) n Ωs |
      typLive E 𝔪 cg ρ m g T₀ T₀ T₀ τ ω t} := by
    intro t
    have e : {ω : GridSpace (Site l) n Ωs | typLive E 𝔪 cg ρ m g T₀ T₀ T₀ τ ω t} =
        {ω | τ ω ≤ t}ᶜ ∩ ⋂ j, ⋂ (_ : j ≤ t), {ω | typNode E 𝔪 cg ρ m g T₀ T₀ T₀ ω j} := by
      ext ω
      simp only [typLive, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_compl_iff,
        Set.mem_iInter, not_le]
    rw [e]
    refine MeasurableSet.inter ?_ (MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => ?_)
    · have h := hτ t
      rw [Nat.zero_add] at h
      exact (gridPast_le t _ h).compl
    · exact gridPast_le j _ (hnode j)
  have hYm2 : m.im ^ (-2 : ℝ) = 1 / m.im ^ 2 := by
    rw [Real.rpow_neg hY0.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
      one_div]
  have hd2 : ∀ t < k₀, Integrable ({ω : GridSpace (Site l) n Ωs |
        typLive E 𝔪 cg ρ m g T₀ T₀ T₀ τ ω t}.indicator fun ω =>
        (muNorm l (1 / 𝔪 * m.im) 2 (fun j => typDrift E 𝔪 ρ m g ω t j 0) ^ 2) ^ 2) μ ∧
      ∫ ω, {ω : GridSpace (Site l) n Ωs | typLive E 𝔪 cg ρ m g T₀ T₀ T₀ τ ω t}.indicator
        (fun ω => (muNorm l (1 / 𝔪 * m.im) 2 (fun j => typDrift E 𝔪 ρ m g ω t j 0) ^ 2) ^ 2)
          ω ∂μ ≤ CD * T₀ ^ C'D / m.im ^ 2 := by
    intro t ht
    obtain ⟨h1, h2⟩ := hdr 𝔪 h𝔪D l hl hlC E hE m hm hgap hlow n Ωs P g hT τ hτ hτs t
      ((Nat.le_of_lt ht).trans hk₀) 0 2 (Or.inl rfl)
    have e : ({ω : GridSpace (Site l) n Ωs | typLive E 𝔪 cg ρ m g T₀ T₀ T₀ τ ω t}.indicator
        fun ω => (muNorm l (1 / 𝔪 * m.im) 2 (fun j => typDrift E 𝔪 ρ m g ω t j 0) ^ 2) ^ 2) =
        {ω : GridSpace (Site l) n Ωs | typLive E 𝔪 cg ρ m g T₀ T₀ T₀ τ ω t}.indicator
        fun ω => muNorm l z.im 2 (fun j => typDrift E 𝔪 ρ m g ω t j 0) ^ 4 := by
      rw [hzim]
      congr 1
      funext ω
      ring
    rw [e]
    refine ⟨h1, h2.trans (le_of_eq ?_)⟩
    rw [hYm2]
    ring
  have hd4 : ∀ t < k₀, Integrable ({ω : GridSpace (Site l) n Ωs |
        typLive E 𝔪 cg ρ m g T₀ T₀ T₀ τ ω t}.indicator fun ω =>
        muNorm l z.im 4 (fun j => typDrift E 𝔪 ρ m g ω t j x) ^ 4) μ ∧
      ∫ ω, {ω : GridSpace (Site l) n Ωs | typLive E 𝔪 cg ρ m g T₀ T₀ T₀ τ ω t}.indicator
        (fun ω => muNorm l z.im 4 (fun j => typDrift E 𝔪 ρ m g ω t j x) ^ 4) ω ∂μ ≤
        CD * T₀ ^ C'D / m.im ^ 2 := by
    intro t ht
    obtain ⟨h1, h2⟩ := hdr 𝔪 h𝔪D l hl hlC E hE m hm hgap hlow n Ωs P g hT τ hτ hτs t
      ((Nat.le_of_lt ht).trans hk₀) x 4 (Or.inr rfl)
    refine ⟨h1, h2.trans (le_of_eq ?_)⟩
    rw [hYm2]
    ring
  -- the weight `ψ` of a vector `φ ≥ 0`
  have hKs : ∀ i j, ‖freeKernel l z j i‖ ^ 2 = ‖freeKernel l z i j‖ ^ 2 := fun i j => by
    rw [hFs i j]
  have hψφ : ∀ φ : Site l → ℝ, (∀ j, 0 ≤ φ j) → ∃ ψ : Site l → ℝ, (∀ i, φ i ≤ ψ i) ∧
      (∀ i, z.im * ∑ j, ‖freeKernel l z i j‖ ^ 2 * ψ j = 2 * m.im * (ψ i - φ i)) ∧
      z.im * ∑ i, ψ i ^ 2 ≤ 4 * (z.im * ∑ i, φ i ^ 2) ∧
      z.im * ∑ i, (z.im * ∑ j, ‖freeKernel l z i j‖ ^ 2 * ψ j) ^ 2 ≤
        4 * (z.im * ∑ i, (z.im * ∑ j, ‖freeKernel l z i j‖ ^ 2 * φ j) ^ 2) ∧
      z.im * ∑ i, (z.im * ∑ j, ‖freeKernel l z i j‖ ^ 2 *
        (z.im * ∑ k, ‖freeKernel l z j k‖ ^ 2 * ψ k)) ^ 2 ≤
        4 * (z.im * ∑ i, (z.im * ∑ j, ‖freeKernel l z i j‖ ^ 2 *
          (z.im * ∑ k, ‖freeKernel l z j k‖ ^ 2 * φ k)) ^ 2) := fun φ hφ =>
    typicalMixtureSteps_psi hη hY0 (fun i j => ‖freeKernel l z i j‖ ^ 2) (fun i j => sq_nonneg _)
      hKs hFrow φ hφ
  have hψle : ∀ ψ φ : Site l → ℝ, (∀ i, φ i ≤ ψ i) → (∀ j, 0 ≤ φ j) →
      (∀ i, z.im * ∑ j, ‖freeKernel l z i j‖ ^ 2 * ψ j = 2 * m.im * (ψ i - φ i)) →
      ∀ i, z.im * ∑ j, ‖freeKernel l z i j‖ ^ 2 * ψ j ≤ 2 * m.im * ψ i := by
    intro ψ φ h1 h2 h3 i
    rw [h3 i]
    exact mul_le_mul_of_nonneg_left (sub_le_self _ (h2 i)) (by positivity)
  have hψB : ∀ ψ : Site l → ℝ, (∀ j, 0 ≤ ψ j) → z.im * ∑ i, ψ i ^ 2 ≤ 4 * V ^ 2 * z.im →
      ∀ j, ψ j ≤ 2 * V := by
    intro ψ h0 h j
    have h1 : z.im * ψ j ^ 2 ≤ z.im * ∑ i, ψ i ^ 2 :=
      mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun i => ψ i ^ 2)
        (fun i _ => sq_nonneg _) (Finset.mem_univ j)) hη.le
    have h2 : ψ j ^ 2 ≤ (2 * V) ^ 2 := by
      have := h1.trans h
      have h3 : z.im * ψ j ^ 2 ≤ z.im * (2 * V) ^ 2 := by nlinarith
      exact le_of_mul_le_mul_left h3 hη
    nlinarith [h0 j]
  have hGm : ∀ k, Measurable fun ω : GridSpace (Site l) n Ωs => (typData E 𝔪 ρ m g ω k).G :=
    fun k => ((tm_data_past (Ωs := Ωs) (l := l) E 𝔪 ρ m g k).1).mono (gridPast_le k) le_rfl
  have hmuK : ∀ φ : Site l → ℝ, muNorm l z.im 2 (muApply l z.im (muComp l z.im (kernelSq l z)
      (kernelSq l z)) (fun y => ((φ y : ℝ) : ℂ))) ^ 2 = z.im * ∑ i, (z.im * ∑ c,
        ‖freeKernel l z i c‖ ^ 2 * (z.im * ∑ y, ‖freeKernel l z c y‖ ^ 2 * φ y)) ^ 2 := by
    intro φ
    have e : muApply l z.im (muComp l z.im (kernelSq l z) (kernelSq l z))
        (fun y => ((φ y : ℝ) : ℂ)) = fun i => ((z.im * ∑ c, ‖freeKernel l z i c‖ ^ 2 *
          (z.im * ∑ y, ‖freeKernel l z c y‖ ^ 2 * φ y) : ℝ) : ℂ) :=
      funext (tm_KK z.im z φ)
    rw [e, tm_mu2r hη.le]
  have hCpY : ∀ a : ℝ, 0 ≤ a → a ≤ Cp * Real.sqrt m.im → a ^ 2 ≤ Cp ^ 2 * m.im := by
    intro a ha h
    calc a ^ 2 ≤ (Cp * Real.sqrt m.im) ^ 2 := pow_le_pow_left₀ ha h 2
      _ = Cp ^ 2 * m.im := by rw [mul_pow, Real.sq_sqrt hY0.le]
  obtain ⟨hc1, -, -, hc4, -⟩ := hconv 𝔪 h𝔪p l hl E hE m hm x
  have hcB2 : 4 * CD * Cp ≤ 4 * CD * Cp + 2 * CD * (1 + CF) := by
    have := mul_pos hCD (by linarith : (0 : ℝ) < 1 + CF)
    linarith
  have hcB1 : 2 * CD * (1 + CF) ≤ 4 * CD * Cp + 2 * CD * (1 + CF) := by
    have := mul_pos hCD hCp
    linarith
  have hT0D : 0 ≤ T₀ ^ C'D := Real.rpow_nonneg hT₀0.le _
  -- the profile `p_x²`
  set p : Site l → ℝ := colProfile l z x with hp
  obtain ⟨ψ₂, hψ₂1, hψ₂2, hψ₂3, -, hψ₂5⟩ := hψφ (fun j => p j ^ 2) (fun j => sq_nonneg _)
  have hψ₂0 : ∀ j, 0 ≤ ψ₂ j := fun j => (sq_nonneg _).trans (hψ₂1 j)
  have hp4 : z.im * ∑ i, (p i ^ 2) ^ 2 ≤ Cp * m.im := by
    have e : muNorm l z.im 4 (fun y => ((p y : ℝ) : ℂ)) ^ 4 = z.im * ∑ i, (p i ^ 2) ^ 2 := by
      rw [tm_mu4 hη.le]
      congr 1
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Complex.norm_real, Real.norm_eq_abs, show |p y| ^ 4 = (|p y| ^ 2) ^ 2 by ring, sq_abs]
    have h0 : 0 ≤ muNorm l z.im 2 (fun y => ((p y : ℝ) : ℂ)) ^ 2 := sq_nonneg _
    rw [← e]
    linarith
  have hψ₂B : ∀ j, ψ₂ j ≤ 2 * V := by
    refine hψB ψ₂ hψ₂0 (hψ₂3.trans ?_)
    have h1 : Cp * m.im ≤ V ^ 2 * z.im := by
      rw [hzim]
      have h2 : 𝔪 ^ 2 ≤ V ^ 2 := pow_le_pow_left₀ h𝔪0.le h𝔪V 2
      have h3 : 𝔪 ^ 2 * (1 / 𝔪 * m.im) = 𝔪 * m.im := by field_simp
      have h4 : Cp * m.im ≤ 𝔪 * m.im := mul_le_mul_of_nonneg_right h𝔪C hY0.le
      have h5 : 𝔪 ^ 2 * (1 / 𝔪 * m.im) ≤ V ^ 2 * (1 / 𝔪 * m.im) :=
        mul_le_mul_of_nonneg_right h2 (by positivity)
      linarith
    linarith
  have hψ₂Q : z.im * ∑ i, (z.im * ∑ j, ‖freeKernel l z i j‖ ^ 2 *
      (z.im * ∑ k, ‖freeKernel l z j k‖ ^ 2 * ψ₂ k)) ^ 2 ≤ 4 * Cp ^ 2 * m.im := by
    refine hψ₂5.trans ?_
    rw [← hmuK (fun j => p j ^ 2)]
    have h1 := hCpY _ (tm_mu_nonneg hη.le 2 _) (by
      have := tm_mu_nonneg hη.le 2 (fun y => muComp l z.im (kernelSq l z) (kernelSq l z) x y)
      have := tm_mu_nonneg hη.le 2 (muApply l z.im (kernelSq l z) fun y => ((p y ^ 2 : ℝ) : ℂ))
      linarith [hc4])
    linarith
  have hψ₂D : ∀ t < k₀, ∃ b : GridSpace (Site l) n Ωs → ℝ, Integrable b μ ∧
      (∀ ω, {ω | typLive E 𝔪 cg ρ m g T₀ T₀ T₀ τ ω t}.indicator (fun ω =>
        z.im * ∑ i, (z.im * ∑ j, ψ₂ j * ‖typDrift E 𝔪 ρ m g ω t i j‖ ^ 2) ^ 2) ω ≤ b ω) ∧
      ∫ ω, b ω ∂μ ≤ (4 * CD * Cp + 2 * CD * (1 + CF)) * T₀ ^ C'D / m.im := by
    intro t ht
    obtain ⟨hFi, hFle⟩ := typ_average P g E 𝔪 ρ m h𝔪0 hY0 _ (hAm t) (hAs t) t
      (fun j => ((ψ₂ j : ℝ) : ℂ)) (hd2 t ht).1
    refine ⟨_, hFi, fun ω => ?_, ?_⟩
    · by_cases hω : ω ∈ {ω | typLive E 𝔪 cg ρ m g T₀ T₀ T₀ τ ω t}
      · rw [Set.indicator_of_mem hω, Set.indicator_of_mem hω]
        rw [tm_D2n (by positivity), ← hzim]
      · rw [Set.indicator_of_notMem hω, Set.indicator_of_notMem hω]
    · refine hFle.trans ?_
      rw [tm_mu2r (by positivity)]
      have h1 := (hd2 t ht).2
      have h2 : 1 / 𝔪 * m.im * ∑ i, ψ₂ i ^ 2 ≤ 4 * (Cp * m.im) := by
        rw [← hzim]
        exact hψ₂3.trans (by linarith)
      have h0 : 0 ≤ 1 / 𝔪 * m.im * ∑ i, ψ₂ i ^ 2 := by
        rw [← hzim]
        exact mul_nonneg hη.le (Finset.sum_nonneg fun i _ => sq_nonneg _)
      calc _ ≤ CD * T₀ ^ C'D / m.im ^ 2 * (4 * (Cp * m.im)) :=
            mul_le_mul h1 h2 h0 (by positivity)
        _ = 4 * CD * Cp * T₀ ^ C'D / m.im := by field_simp
        _ ≤ (4 * CD * Cp + 2 * CD * (1 + CF)) * T₀ ^ C'D / m.im := by
          gcongr
  obtain ⟨hI₂, hle₂⟩ := hmain ψ₂ hψ₂0 hψ₂B (hψle ψ₂ _ hψ₂1 (fun j => sq_nonneg _) hψ₂2) hψ₂Q hψ₂D
  have hf₂ := tm_sup P (Lb := T₀) (k₀ := k₀) hrr₀ hnode hτ
    (fun ω k => muNorm l z.im 2 (typF1 E 𝔪 ρ m g ω k fun j => colProfile l z x j ^ 2) ^ 2)
    (fun ω k => z.im * ∑ i,
      (z.im * ∑ j, ψ₂ j * ‖(typData E 𝔪 ρ m g ω k).G i j - freeKernel l z i j‖ ^ 2) ^ 2)
    (fun ω k => sq_nonneg _) (fun ω k => ?_) (fun k => ?_) hI₂
  rotate_left
  · show muNorm l z.im 2 (fun i => (((1 / 𝔪 * m.im) * ∑ j, ‖(typData E 𝔪 ρ m g ω k).G i j -
      freeKernel l z i j‖ ^ 2 * p j ^ 2 : ℝ) : ℂ)) ^ 2 ≤ _
    rw [tm_mu2r hη.le, ← hzim]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) hη.le
    refine pow_le_pow_left₀ (mul_nonneg hη.le (Finset.sum_nonneg fun j _ =>
      mul_nonneg (sq_nonneg _) (sq_nonneg _))) ?_ 2
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_) hη.le
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (hψ₂1 j) (sq_nonneg _)
  · have hv : Measurable fun ω : GridSpace (Site l) n Ωs =>
        typF1 E 𝔪 ρ m g ω k fun j => colProfile l z x j ^ 2 := by
      refine measurable_pi_iff.mpr fun i => Complex.measurable_ofReal.comp ?_
      exact measurable_const.mul (Finset.measurable_sum _ fun j _ =>
        (((tm_meas_entry (hGm k) i j).sub measurable_const).norm.pow_const 2).mul_const _)
    exact ((tm_muNorm_continuous z.im 2 (by norm_num)).measurable.comp hv).pow_const 2
  -- the atom `δ_x^μ`
  set φ₁ : Site l → ℝ := fun j => if j = x then 1 / z.im else 0 with hφ₁
  have hφ₁0 : ∀ j, 0 ≤ φ₁ j := fun j => by
    simp only [hφ₁]
    split_ifs
    · positivity
    · exact le_rfl
  obtain ⟨ψ₁, hψ₁1, hψ₁2, hψ₁3, hψ₁4, hψ₁5⟩ := hψφ φ₁ hφ₁0
  have hψ₁0 : ∀ j, 0 ≤ ψ₁ j := fun j => (hφ₁0 j).trans (hψ₁1 j)
  have hψ₁B : ∀ j, ψ₁ j ≤ 2 * V := by
    refine hψB ψ₁ hψ₁0 (hψ₁3.trans ?_)
    rw [tm_atom_norm hη x]
    have h1 : 1 ≤ V * z.im := by
      rw [hzim]
      have h2 : 𝔪 * (1 / 𝔪 * m.im) = m.im := by field_simp
      have h3 : 𝔪 * (1 / 𝔪 * m.im) ≤ V * (1 / 𝔪 * m.im) :=
        mul_le_mul_of_nonneg_right h𝔪V (by positivity)
      linarith
    have h4 : 1 / z.im ≤ V ^ 2 * z.im := by
      rw [div_le_iff₀ hη]
      have h5 : 1 ≤ (V * z.im) ^ 2 := one_le_pow₀ h1
      calc (1 : ℝ) ≤ (V * z.im) ^ 2 := h5
        _ = V ^ 2 * z.im * z.im := by ring
    linarith
  have hψ₁Q : z.im * ∑ i, (z.im * ∑ j, ‖freeKernel l z i j‖ ^ 2 *
      (z.im * ∑ k, ‖freeKernel l z j k‖ ^ 2 * ψ₁ k)) ^ 2 ≤ 4 * Cp ^ 2 * m.im := by
    refine hψ₁5.trans ?_
    have e : (fun y => muComp l z.im (kernelSq l z) (kernelSq l z) x y) =
        fun y => ((z.im * ∑ c, ‖freeKernel l z x c‖ ^ 2 * ‖freeKernel l z c y‖ ^ 2 : ℝ) : ℂ) := by
      funext y
      simp only [muComp, kernelSq, of_apply]
      push_cast
      rfl
    have hm1 := tm_mu_nonneg hη.le 2 (fun y => muComp l z.im (kernelSq l z) (kernelSq l z) x y)
    have hm2 := tm_mu_nonneg hη.le 2 (muApply l z.im (kernelSq l z) fun y => ((p y ^ 2 : ℝ) : ℂ))
    have hm3 := tm_mu_nonneg hη.le 2 (muApply l z.im (muComp l z.im (kernelSq l z)
      (kernelSq l z)) fun y => ((p y ^ 2 : ℝ) : ℂ))
    have h1 := hCpY (muNorm l z.im 2 (fun y => muComp l z.im (kernelSq l z) (kernelSq l z) x y))
      hm1 (by linarith [hc4])
    rw [e, tm_mu2r hη.le] at h1
    have h2 : z.im * ∑ i, (z.im * ∑ j, ‖freeKernel l z i j‖ ^ 2 *
        (z.im * ∑ k, ‖freeKernel l z j k‖ ^ 2 * φ₁ k)) ^ 2 =
        z.im * ∑ i, (z.im * ∑ c, ‖freeKernel l z x c‖ ^ 2 * ‖freeKernel l z c i‖ ^ 2) ^ 2 := by
      congr 1
      exact Finset.sum_congr rfl fun i _ => by
        rw [tm_atom_KK hη (freeKernel l z) hKs x i]
    rw [h2]
    linarith
  obtain ⟨-, hmom2, -, -⟩ := hmom 𝔪 h𝔪F l hl E hE m hm x
  have hRk : (1 + Real.log (kernelRatio z)) / kernelRatio z ≤ 1 := by
    have hR0 : 0 < kernelRatio z := div_pos (by positivity) hη
    rw [div_le_one hR0]
    linarith [Real.log_le_sub_one_of_pos hR0]
  have hF4 : z.im * ∑ i, ‖freeKernel l z i x‖ ^ 4 ≤ CF * m.im := by
    have := mul_le_mul_of_nonneg_left hRk (by positivity : 0 ≤ CF * m.im)
    calc _ ≤ CF * m.im * (1 + Real.log (kernelRatio z)) / kernelRatio z := hmom2
      _ = CF * m.im * ((1 + Real.log (kernelRatio z)) / kernelRatio z) := by ring
      _ ≤ CF * m.im * 1 := this
      _ = CF * m.im := mul_one _
  have hψδ : z.im * ∑ i, (ψ₁ i - φ₁ i) ^ 2 ≤ CF :=
    (tm_psi_delta hη hY0 (freeKernel l z) ψ₁ x hψ₁2 hψ₁4 hF4).trans
      (div_le_self hCF.le hY1)
  have hψ₁D : ∀ t < k₀, ∃ b : GridSpace (Site l) n Ωs → ℝ, Integrable b μ ∧
      (∀ ω, {ω | typLive E 𝔪 cg ρ m g T₀ T₀ T₀ τ ω t}.indicator (fun ω =>
        z.im * ∑ i, (z.im * ∑ j, ψ₁ j * ‖typDrift E 𝔪 ρ m g ω t i j‖ ^ 2) ^ 2) ω ≤ b ω) ∧
      ∫ ω, b ω ∂μ ≤ (4 * CD * Cp + 2 * CD * (1 + CF)) * T₀ ^ C'D / m.im := by
    intro t ht
    obtain ⟨hFi, hFle⟩ := typ_average P g E 𝔪 ρ m h𝔪0 hY0 _ (hAm t) (hAs t) t
      (fun j => ((ψ₁ j - φ₁ j : ℝ) : ℂ)) (hd2 t ht).1
    obtain ⟨h4i, h4le⟩ := hd4 t ht
    refine ⟨fun ω => 2 * {ω : GridSpace (Site l) n Ωs |
        typLive E 𝔪 cg ρ m g T₀ T₀ T₀ τ ω t}.indicator (fun ω =>
        muNorm l z.im 4 (fun j => typDrift E 𝔪 ρ m g ω t j x) ^ 4) ω +
      2 * {ω : GridSpace (Site l) n Ωs | typLive E 𝔪 cg ρ m g T₀ T₀ T₀ τ ω t}.indicator
        (fun ω => muNorm l (1 / 𝔪 * m.im) 2 (muApply l (1 / 𝔪 * m.im)
        (of fun i j => ((‖typDrift E 𝔪 ρ m g ω t i j‖ ^ 2 : ℝ) : ℂ))
        (fun j => ((ψ₁ j - φ₁ j : ℝ) : ℂ))) ^ 2) ω,
      (h4i.const_mul 2).add (hFi.const_mul 2), fun ω => ?_, ?_⟩
    · dsimp only
      by_cases hω : ω ∈ {ω : GridSpace (Site l) n Ωs | typLive E 𝔪 cg ρ m g T₀ T₀ T₀ τ ω t}
      · rw [Set.indicator_of_mem hω, Set.indicator_of_mem hω, Set.indicator_of_mem hω,
          tm_D2n (by positivity), ← hzim, tm_mu4 hη.le]
        exact tm_split hη (typDrift E 𝔪 ρ m g ω t) ψ₁ x
      · rw [Set.indicator_of_notMem hω, Set.indicator_of_notMem hω, Set.indicator_of_notMem hω]
        simp
    · rw [integral_add (h4i.const_mul 2) (hFi.const_mul 2), integral_const_mul,
        integral_const_mul]
      have h3 := hFle
      rw [tm_mu2r (by positivity)] at h3
      have h5 : 1 / 𝔪 * m.im * ∑ i, (ψ₁ i - φ₁ i) ^ 2 ≤ CF := by
        rw [← hzim]
        exact hψδ
      have h50 : 0 ≤ 1 / 𝔪 * m.im * ∑ i, (ψ₁ i - φ₁ i) ^ 2 := by
        rw [← hzim]
        exact mul_nonneg hη.le (Finset.sum_nonneg fun i _ => sq_nonneg _)
      have h7 := h3.trans (mul_le_mul (hd2 t ht).2 h5 h50 (by positivity))
      have h8 : 2 * (CD * T₀ ^ C'D / m.im ^ 2) + 2 * (CD * T₀ ^ C'D / m.im ^ 2 * CF) ≤
          2 * CD * (1 + CF) * T₀ ^ C'D / m.im := by
        have e : 2 * (CD * T₀ ^ C'D / m.im ^ 2) + 2 * (CD * T₀ ^ C'D / m.im ^ 2 * CF) =
            2 * CD * (1 + CF) * T₀ ^ C'D / m.im * (1 / m.im) := by field_simp
        rw [e]
        exact mul_le_of_le_one_right (by positivity) (by rw [div_le_one hY0]; exact hY1)
      have h9 : 2 * CD * (1 + CF) * T₀ ^ C'D / m.im ≤
          (4 * CD * Cp + 2 * CD * (1 + CF)) * T₀ ^ C'D / m.im := by
        gcongr
      linarith
  obtain ⟨hI₁, hle₁⟩ := hmain ψ₁ hψ₁0 hψ₁B (hψle ψ₁ φ₁ hψ₁1 hφ₁0 hψ₁2) hψ₁Q hψ₁D
  have hψx : 1 / z.im ≤ ψ₁ x := by
    have := hψ₁1 x
    simp only [hφ₁, if_pos rfl] at this
    exact this
  have hf₁ := tm_sup P (Lb := T₀) (k₀ := k₀) hrr₀ hnode hτ
    (fun ω k => muNorm l z.im 4 (wCol l z (typData E 𝔪 ρ m g ω k).G x) ^ 4)
    (fun ω k => z.im * ∑ i,
      (z.im * ∑ j, ψ₁ j * ‖(typData E 𝔪 ρ m g ω k).G i j - freeKernel l z i j‖ ^ 2) ^ 2)
    (fun ω k => pow_nonneg (tm_mu_nonneg hη.le 4 _) 4) (fun ω k => ?_) (fun k => ?_) hI₁
  rotate_left
  · rw [tm_mu4 hη.le]
    exact tm_atom_cmp hη _ _ ψ₁ x hψ₁0 hψx
  · have hv : Measurable fun ω : GridSpace (Site l) n Ωs =>
        wCol l z (typData E 𝔪 ρ m g ω k).G x := by
      refine measurable_pi_iff.mpr fun j => ?_
      simp only [wCol]
      exact (tm_meas_entry (hGm k) j x).sub measurable_const
    exact ((tm_muNorm_continuous z.im 4 (by norm_num)).measurable.comp hv).pow_const 4
  exact ⟨hf₁.1, hf₁.2.trans hle₁, hf₂.1, hf₂.2.trans hle₂⟩

/-- (13.27) for the stopped solution: in the window and the low ratio, with
`T₀ = Y^δ` for small `δ`, for a translation-invariant stopping index `τ`, a ball radius
`r = V^{−A_r}`, `A_r ≥ A_{r,0}`, a node `k₀ ≤ k_{T₀}` and a site `x`, the maxima over the
reached nodes `k ≤ k₀` of `‖w_x‖⁴_{4,μ} = ‖F₁δ_x^μ‖²_{2,μ}` and of `‖F₁p_x²‖²_{2,μ}` have
expectation at most `C T₀^{C'}/Y`. -/
theorem typ_mixture (aE cg Cg : ℝ) (haE : 0 < aE) (hcg : 0 < cg) (hCg : 0 < Cg) :
    ∀ CL CT aρ : ℝ, 4 ≤ CL → 0 < CT → CT ≤ 7 → 19 ≤ aρ →
    ∃ C C' δ₀ Ar₀ Ag : ℝ, 0 < C ∧ 0 ≤ C' ∧ 0 < δ₀ ∧ 0 ≤ Ar₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
    ∃ 𝔪₀ : ℝ, ∀ 𝔪 : ℝ, 𝔪₀ ≤ 𝔪 →
    ∀ (l : ℕ) [NeZero l], 𝔪 ^ 4 ≤ (l : ℝ) → (l : ℝ) ≤ 𝔪 ^ CL →
    ∀ E : ℝ, |E| ≤ 𝔪 ^ (-aE) → ∀ m : ℂ, FreeRoot l E (1 / 𝔪) m → FreeGapHyp l 𝔪 E m cg Cg →
    let z : ℂ := E + ((1 / 𝔪 : ℝ) : ℂ) * m
    |E| / z.im ≤ Real.log 𝔪 ^ 2 →
    ∀ (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (g : GridNodes n),
    g.time (Fin.last n) ≤ CT * Real.log 𝔪 → g.MeshCond ((l : ℝ) ^ 2) Ag →
    let ρ := ((l : ℝ) ^ 2) ^ (-aρ)
    let T₀ := m.im ^ δ
    ∀ τ : GridSpace (Site l) n Ωs → ℕ, IsStopIdx 0 τ → (∀ a ω, τ (siteShift a ω) = τ ω) →
    ∀ Ar : ℝ, Ar₀ ≤ Ar → ∀ k₀ ≤ nodeT0 g T₀, ∀ x : Site l,
    let r := ((l : ℝ) ^ 2) ^ (-Ar)
    let f₁ := typSup E 𝔪 cg ρ m g T₀ T₀ T₀ r τ k₀ fun ω k =>
      muNorm l z.im 4 (wCol l z (typData E 𝔪 ρ m g ω k).G x) ^ 4
    let f₂ := typSup E 𝔪 cg ρ m g T₀ T₀ T₀ r τ k₀ fun ω k =>
      muNorm l z.im 2 (typF1 E 𝔪 ρ m g ω k fun j => colProfile l z x j ^ 2) ^ 2
    Integrable f₁ (gridMeasure P) ∧ ∫ ω, f₁ ω ∂(gridMeasure P) ≤ C * T₀ ^ C' / m.im ∧
      Integrable f₂ (gridMeasure P) ∧ ∫ ω, f₂ ω ∂(gridMeasure P) ≤ C * T₀ ^ C' / m.im :=
  tm_mixture aE cg Cg haE hcg hCg


end Anderson2D.Evol
