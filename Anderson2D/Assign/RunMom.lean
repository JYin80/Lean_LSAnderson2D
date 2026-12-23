module

public import Anderson2D.Assign.RunInfo
public import Anderson2D.Assign.Local
public import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# The conditional moment of a charge

The displacement at a tile is `0` unless the native vector is rejected and has an exponential
moment, so that the maximum over the masks of supertiles has the conditional moment
(27.9) [low:C:9].
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open scoped ENNReal ComplexOrder

noncomputable section

namespace Anderson2D.Assign

variable {n : ℕ} {L k np : ℕ} [NeZero L] [NeZero np] [NeZero k] {κ I : Type} [Fintype I]

/-- The square of a standardized endpoint is at most the sum of the squares of the draws. -/
private theorem run_stEnd_sq {ι : Type} (F : Fr n) (hp : 1 ≤ F.𝔪) (j : ℕ) (G : Fin n → ι → ℝ)
    (x : ι) : F.stEnd j G x ^ 2 ≤
      ∑ i : Fin n, if F.lo j ≤ i ∧ (i : ℕ) < F.k j then G i x ^ 2 else 0 := by
  let c : Fin n → ℝ := fun i => if F.lo j ≤ i ∧ (i : ℕ) < F.k j then
    Real.sqrt (F.g.stepVar (1 / F.𝔪) i) else 0
  let d : Fin n → ℝ := fun i => if F.lo j ≤ i ∧ (i : ℕ) < F.k j then G i x else 0
  have h1 : F.stEnd j G x = (∑ i, c i * d i) / Real.sqrt (F.var j) := by
    unfold Fr.stEnd
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [c, d]
    split_ifs
    · rfl
    · simp
  have h2 : ∑ i, d i ^ 2 = ∑ i : Fin n, if F.lo j ≤ i ∧ (i : ℕ) < F.k j then G i x ^ 2 else 0 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [d]
    split_ifs
    · rfl
    · simp
  have h3 : ∑ i, c i ^ 2 = F.var j := by
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [c]
    split_ifs
    · exact Real.sq_sqrt (run_step_pos F hp i).le
    · simp
  have h0 : 0 ≤ ∑ i, d i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  rw [← h2, h1]
  rcases le_or_gt (F.var j) 0 with hv | hv
  · rw [Real.sqrt_eq_zero_of_nonpos hv, div_zero]
    simpa using h0
  · rw [div_pow, Real.sq_sqrt hv.le, div_le_iff₀ hv, mul_comm, ← h3]
    exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _

/-- The cost of the displacement of a state on the tile `b` at the stage `j`. -/
def run_dh (F : Fr n) (z : Run_St L k np n I F.N) (j : ℕ) (b : Tl k) : ℝ :=
  tcost L k (F.stEnd j (run_gD F z)) b

omit [Fintype I] in
/-- The cost on a tile is read from the displacement of the tile. -/
private theorem run_dh_le (hk : 4 ≤ k) {F : Fr n} (hm : StrictMono F.k) (hp : 1 ≤ F.𝔪)
    (z : Run_St L k np n I F.N) (j : Fin (F.N + 1)) (b : Tl k) :
    0 ≤ run_dh F z j b ∧
      run_dh F z j b ≤ ∑ q, (z (j, Sum.inl (Sum.inl b))).2 q ^ 2 := by
  classical
  refine ⟨Finset.sum_nonneg fun x _ => sq_nonneg _, ?_⟩
  have h1 : ∀ x ∈ Finset.univ.filter (InTile L k b), F.stEnd j (run_gD F z) x ^ 2 ≤
      ∑ i : Fin n, (z (j, Sum.inl (Sum.inl b))).2 (i, Sum.inl x) ^ 2 := by
    intro x hx
    refine (run_stEnd_sq F hp j _ x).trans (Finset.sum_le_sum fun i _ => ?_)
    split_ifs with h
    · simp only [run_gD, run_stg_eq hm j h.1 h.2, run_tile_eq hk (Finset.mem_filter.1 hx).2]
      exact le_rfl
    · exact sq_nonneg _
  refine (Finset.sum_le_sum h1).trans ?_
  rw [Finset.sum_comm, Fintype.sum_prod_type]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Fintype.sum_sum_type]
  refine (Finset.sum_le_univ_sum_of_nonneg fun x => sq_nonneg _).trans ?_
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun y _ => sq_nonneg _)

omit [Fintype I] in
/-- The cost on a tile depends on the value at the tile. -/
private theorem run_dh_congr (hk : 4 ≤ k) {F : Fr n} (hm : StrictMono F.k)
    {z z' : Run_St L k np n I F.N} (j : Fin (F.N + 1)) {b : Tl k}
    (h : z (j, Sum.inl (Sum.inl b)) = z' (j, Sum.inl (Sum.inl b))) :
    run_dh F z j b = run_dh F z' j b := by
  classical
  refine Finset.sum_congr rfl fun x hx => ?_
  congr 1
  refine run_stEnd_congr F j fun i h1 h2 => ?_
  simp only [run_gD, run_stg_eq hm j h1 h2, run_tile_eq hk (Finset.mem_filter.1 hx).2, h]

/-- The cost on a tile is measurable in the variables up to the rank of the tile. -/
private theorem run_dh_meas {Y : Run_Sys L k np n κ I} (hY : Y.OK) {ret : Run_Ret Y}
    (hr : ∀ s, Run_RetOK Y s (ret s)) (mk : Finset (Tl k)) (j : Fin (Y.C.F.N + 1)) (b : Tl k)
    {Ω : Type*} [MeasurableSpace Ω] {X : Ω → Fin (Y.C.F.N + 1) × Run_Pos k I → Run_X L np n}
    (hX : ∀ s', run_rk s' ≤ run_rk (j, (Sum.inl (Sum.inl b) : Run_Pos k I)) →
      Measurable fun ω => X ω s') :
    Measurable fun ω => run_dh Y.C.F (run_zz Y ret mk (X ω)) j b := by
  have h2 := run_zz_meas hY hr mk (j, Sum.inl (Sum.inl b)) hX
  let up : Run_Z L np n → Run_St L k np n I Y.C.F.N := fun v _ => v
  have h3 : Measurable up := Measurable.of_eval fun _ => measurable_id
  have h4 : (fun ω => run_dh Y.C.F (run_zz Y ret mk (X ω)) j b) = fun ω =>
      run_dh Y.C.F (up (run_zz Y ret mk (X ω) (j, Sum.inl (Sum.inl b)))) j b :=
    funext fun ω => run_dh_congr hY.C.hk hY.C.mono j rfl
  rw [h4]
  exact (run_tcost_meas b).comp ((run_stEnd_meas Y.C.F j).comp
    ((run_gD_meas Y.C.F).comp (h3.comp h2)))

/-- The charge of the position `(j, b)`: the maximum over the masks of supertiles above
`H_act`. -/
def run_cg (Y : Run_Sys L k np n κ I) (ret : Run_Ret Y) (q j : ℕ) (b : Tl k)
    (x : Fin (Y.C.F.N + 1) × Run_Pos k I → Run_X L np n) : ℝ :=
  let m := (Finset.univ : Finset (Finset (Tl q))).sup' Finset.univ_nonempty
    fun S => run_dh Y.C.F (run_zz Y ret (smask k q S) x) j b
  if Y.C.Hact < m then m else 0

/-- The charge of a position is measurable in the variables up to its rank. -/
theorem run_cg_meas {Y : Run_Sys L k np n κ I} (hY : Y.OK) {ret : Run_Ret Y}
    (hr : ∀ s, Run_RetOK Y s (ret s)) (q : ℕ) (j : Fin (Y.C.F.N + 1)) (b : Tl k) {Ω : Type*}
    [MeasurableSpace Ω] {X : Ω → Fin (Y.C.F.N + 1) × Run_Pos k I → Run_X L np n}
    (hX : ∀ s', run_rk s' ≤ run_rk (j, (Sum.inl (Sum.inl b) : Run_Pos k I)) →
      Measurable fun ω => X ω s') :
    Measurable fun ω => run_cg Y ret q j b (X ω) := by
  have h1 : ∀ S : Finset (Tl q),
      Measurable fun ω => run_dh Y.C.F (run_zz Y ret (smask k q S) (X ω)) j b := fun S =>
    run_dh_meas hY hr _ j b hX
  have h2 : Measurable fun ω => (Finset.univ : Finset (Finset (Tl q))).sup' Finset.univ_nonempty
      fun S => run_dh Y.C.F (run_zz Y ret (smask k q S) (X ω)) j b := by
    have h3 := Finset.measurable_sup' (s := (Finset.univ : Finset (Finset (Tl q))))
      Finset.univ_nonempty (f := fun S ω =>
        run_dh Y.C.F (run_zz Y ret (smask k q S) (X ω)) j b) fun S _ => h1 S
    convert h3 using 1
    funext ω
    rw [Finset.sup'_apply]
  exact Measurable.ite (measurableSet_lt measurable_const h2) h2 measurable_const

omit [Fintype I] [NeZero k] in
/-- The bound of one mask. -/
private theorem run_one_mask {X : Type*} [MeasurableSpace X] {η : Measure X} {E d : X → ℝ}
    {A : Set X} (hE : Measurable E) (hA : MeasurableSet A) {Ha r C₀ : ℝ} (hr : 0 ≤ r)
    (hC₀ : 0 ≤ C₀) (hd : ∀ x, d x ≤ E x) (hz : ∀ x ∉ A, d x ≤ 0) (hHa : 0 ≤ Ha)
    (h1 : ∫⁻ x, ENNReal.ofReal (Real.exp (E x / 8)) ∂η ≤ ENNReal.ofReal C₀)
    (h2 : η A ≤ ENNReal.ofReal r) :
    ∫⁻ x, {x | Ha < d x}.indicator (fun x => ENNReal.ofReal (Real.exp (1 / 16 * d x))) x ∂η ≤
      ENNReal.ofReal (min (Real.sqrt (C₀ * r)) (C₀ * Real.exp (-Ha / 16))) := by
  have hm : Measurable fun x => ENNReal.ofReal (Real.exp (E x / 16)) :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (hE.div_const 16))
  have hle : ∀ x, Ha < d x → Real.exp (1 / 16 * d x) ≤ Real.exp (E x / 16) := fun x _ =>
    Real.exp_le_exp.2 (by have := hd x; linarith)
  rcases le_total (Real.sqrt (C₀ * r)) (C₀ * Real.exp (-Ha / 16)) with hmin | hmin
  · rw [min_eq_left hmin]
    have h3 := ENNReal.lintegral_mul_le_Lp_mul_Lq η Real.HolderConjugate.two_two
      hm.aemeasurable (measurable_const (a := (1 : ℝ≥0∞)) |>.indicator hA).aemeasurable
    refine le_trans (lintegral_mono fun x => ?_) (h3.trans ?_)
    · by_cases hx : Ha < d x
      · have hxA : x ∈ A := by
          by_contra hc
          linarith [hz x hc]
        rw [Set.indicator_of_mem (show x ∈ {x | Ha < d x} from hx)]
        simp only [Pi.mul_apply, Set.indicator_of_mem hxA, mul_one]
        exact ENNReal.ofReal_le_ofReal (hle x hx)
      · rw [Set.indicator_of_notMem (show x ∉ {x | Ha < d x} from hx)]
        exact zero_le
    · have a1 : ∀ x, ENNReal.ofReal (Real.exp (E x / 16)) ^ (2 : ℝ) =
          ENNReal.ofReal (Real.exp (E x / 8)) := fun x => by
        rw [ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le (by norm_num), ← Real.exp_mul]
        congr 2
        ring
      have a2 : ∀ x, A.indicator (fun _ => (1 : ℝ≥0∞)) x ^ (2 : ℝ) =
          A.indicator (fun _ => (1 : ℝ≥0∞)) x := fun x => by
        by_cases hx : x ∈ A
        · simp [hx]
        · simp [hx]
      simp only [a1, a2]
      rw [lintegral_indicator_const hA, one_mul, Real.sqrt_eq_rpow,
        ← ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hC₀ hr) (by norm_num),
        ENNReal.ofReal_mul hC₀, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
      gcongr
  · rw [min_eq_right hmin, ENNReal.ofReal_mul hC₀, mul_comm]
    refine le_trans ?_ (mul_le_mul_right h1 _)
    have hm8 : Measurable fun x => ENNReal.ofReal (Real.exp (E x / 8)) :=
      ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (hE.div_const 8))
    rw [← lintegral_const_mul _ hm8]
    refine lintegral_mono fun x => ?_
    by_cases hx : Ha < d x
    · rw [Set.indicator_of_mem (show x ∈ {x | Ha < d x} from hx),
        ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
      have := hd x
      linarith
    · rw [Set.indicator_of_notMem (show x ∉ {x | Ha < d x} from hx)]
      exact zero_le

/-- The conditional moment of the cost of one mask. -/
private theorem run_mask_mom {Y : Run_Sys L k np n κ I} (hY : Y.OK) {ret : Run_Ret Y}
    (hr : ∀ s, Run_RetOK Y s (ret s)) (hact : 0 ≤ Y.C.Hact) (mk : Finset (Tl k))
    (j : Fin (Y.C.F.N + 1)) (b : Tl k)
    (x : Fin (Y.C.F.N + 1) × Run_Pos k I → Run_X L np n) : open Classical in
    let D : Run_X L np n → ℝ := fun ξ =>
      run_dh Y.C.F (run_zz Y ret mk (Function.update x (j, Sum.inl (Sum.inl b)) ξ)) j b
    ∫⁻ ξ, {ξ | Y.C.Hact < D ξ}.indicator (fun ξ => ENNReal.ofReal (Real.exp (1 / 16 * D ξ))) ξ
      ∂run_eta L np n ≤ ENNReal.ofReal
        (min (Real.sqrt (Host.costConst (1 / 2) * (9 * Real.exp (-Y.Hrej / 2 ^ 19))))
          (Host.costConst (1 / 2) * Real.exp (-Y.C.Hact / 16))) := by
  classical
  intro D
  obtain ⟨cY, hF⟩ := hY.F
  have hC0 : 0 ≤ Host.costConst (1 / 2) := by unfold Host.costConst; positivity
  let s : Fin (Y.C.F.N + 1) × Run_Pos k I := (j, Sum.inl (Sum.inl b))
  let θ := run_info Y.C mk s (run_zz Y ret mk x)
  have hθ : ∀ ξ, run_zz Y ret mk (Function.update x s ξ) s = ret s (θ, ξ) := by
    intro ξ
    have h2 : run_info Y.C mk s (run_zz Y ret mk (Function.update x s ξ)) = θ :=
      run_info_congr hY.C _ s fun s' hs' => run_zz_congr ret _ (run_rk s) (fun s'' hs'' =>
        Function.update_of_ne (ne_of_apply_ne run_rk hs''.ne) _ _) s' hs'
    rw [run_zz_fix hY ret mk _ s, h2, Function.update_self]
  have hm : Measurable fun ξ => ret s (θ, ξ) := (hr s).meas.comp measurable_prodMk_left
  have h3 : ∀ ξ, D ξ ≤ ∑ q, (ret s (θ, ξ)).2 q ^ 2 := fun ξ => by
    rw [← hθ]
    exact (run_dh_le hY.C.hk hY.C.mono hF.1 _ j b).2
  refine run_one_mask (A := {ξ | (ret s (θ, ξ)).2 ≠ 0})
    (E := fun ξ => ∑ q, (ret s (θ, ξ)).2 q ^ 2)
    (Finset.measurable_sum _ fun q _ =>
      ((measurable_pi_apply q).comp (measurable_snd.comp hm)).pow_const 2)
    ((measurable_snd.comp hm) (measurableSet_singleton 0)).compl (by positivity) hC0
    h3 (fun ξ hξ => ?_) hact ((hr s).mom _ rfl θ) ((hr s).rej _ rfl θ)
  have h4 : (ret s (θ, ξ)).2 = 0 := not_not.1 hξ
  refine (h3 ξ).trans (le_of_eq (Finset.sum_eq_zero fun q _ => ?_))
  rw [h4]
  simp

/-- **The conditional moment of a charge** over the variable of its position, (27.9)
[low:C:9]. -/
theorem run_cg_mom {Y : Run_Sys L k np n κ I} (hY : Y.OK) {ret : Run_Ret Y}
    (hr : ∀ s, Run_RetOK Y s (ret s)) (hact : 0 ≤ Y.C.Hact) {q mt : ℕ}
    (hS : SuperOK k q Y.C.F.N mt) (j : Fin (Y.C.F.N + 1)) (b : Tl k)
    (x : Fin (Y.C.F.N + 1) × Run_Pos k I → Run_X L np n) :
    (∫⁻ ξ, {x | 0 < run_cg Y ret q j b x}.indicator
      (fun x => ENNReal.ofReal (Real.exp (1 / 16 * run_cg Y ret q j b x)))
        (open Classical in Function.update x (j, Sum.inl (Sum.inl b)) ξ) ∂run_eta L np n) ≤
      ENNReal.ofReal (epsM Y.Hrej Y.C.Hact) := by
  classical
  let s : Fin (Y.C.F.N + 1) × Run_Pos k I := (j, Sum.inl (Sum.inl b))
  let 𝒩 : Finset (Tl q) := Finset.univ.filter fun A =>
    ∃ c, tdist b c ≤ 200 * (Y.C.F.N + 1) ∧ InSuper k q A c
  have h𝒩 : 𝒩.card ≤ 9 := by
    have h := supertile_nine q Y.C.F.N mt hS b
    rwa [Nat.card_eq_fintype_card, Fintype.card_subtype] at h
  let up : Run_X L np n → Fin (Y.C.F.N + 1) × Run_Pos k I → Run_X L np n :=
    fun ξ => Function.update x s ξ
  let D : Finset (Tl q) → Run_X L np n → ℝ := fun S ξ =>
    run_dh Y.C.F (run_zz Y ret (smask k q S) (up ξ)) j b
  -- the cost depends on the supertiles near the tile
  have hloc : ∀ S ξ, D S ξ = D (S ∩ 𝒩) ξ := by
    intro S ξ
    refine run_dh_congr hY.C.hk hY.C.mono j ?_
    refine (run_zz_loc hY ret _ _ (up ξ) (j + 1)).2 s (Nat.lt_succ_self _) fun c hc => ?_
    have h1 : tdist b c ≤ 200 * (Y.C.F.N + 1) := by
      have h2 : tdist b c ≤ 60 * j + 56 := hc
      have h3 := j.isLt
      omega
    simp only [smask, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨A, hA, h2⟩
      exact ⟨A, Finset.mem_inter.2 ⟨hA, Finset.mem_filter.2 ⟨Finset.mem_univ _, c, h1, h2⟩⟩, h2⟩
    · rintro ⟨A, hA, h2⟩
      exact ⟨A, (Finset.mem_inter.1 hA).1, h2⟩
  -- the bound of one mask
  let g : Finset (Tl q) → Run_X L np n → ℝ≥0∞ := fun S =>
    {ξ | Y.C.Hact < D S ξ}.indicator fun ξ => ENNReal.ofReal (Real.exp (1 / 16 * D S ξ))
  let ε := min (Real.sqrt (Host.costConst (1 / 2) * (9 * Real.exp (-Y.Hrej / 2 ^ 19))))
    (Host.costConst (1 / 2) * Real.exp (-Y.C.Hact / 16))
  have := run_std_prob (Run_Ix L np n)
  have hup : Measurable up := (run_pi_update (fun _ : Fin (Y.C.F.N + 1) × Run_Pos k I =>
    run_eta L np n) s).measurable.comp measurable_prodMk_left
  have hD : ∀ S, Measurable (D S) := fun S => run_dh_meas hY hr _ j b fun s' _ =>
    (measurable_pi_apply s').comp hup
  have hone : ∀ S, ∫⁻ ξ, g S ξ ∂run_eta L np n ≤ ENNReal.ofReal ε := fun S =>
    run_mask_mom hY hr hact (smask k q S) j b x
  -- the maximum over the masks
  have hmax : ∀ ξ, {x | 0 < run_cg Y ret q j b x}.indicator
      (fun x => ENNReal.ofReal (Real.exp (1 / 16 * run_cg Y ret q j b x))) (up ξ) ≤
        ∑ S ∈ 𝒩.powerset, g S ξ := by
    intro ξ
    by_cases h : 0 < run_cg Y ret q j b (up ξ)
    · rw [Set.indicator_of_mem (show up ξ ∈ {x | 0 < run_cg Y ret q j b x} from h)]
      obtain ⟨S, -, h1⟩ := Finset.exists_mem_eq_sup' (s := (Finset.univ : Finset (Finset (Tl q))))
        Finset.univ_nonempty fun S => D S ξ
      have h2 : run_cg Y ret q j b (up ξ) = if Y.C.Hact < D S ξ then D S ξ else 0 := by
        rw [← h1]
        rfl
      have h3 : Y.C.Hact < D S ξ := by
        by_contra hc
        rw [h2, ite_eq_right hc] at h
        exact lt_irrefl _ h
      rw [h2, ite_eq_left h3]
      refine le_trans (le_of_eq ?_) (Finset.single_le_sum (f := fun S => g S ξ)
        (fun _ _ => zero_le) (Finset.mem_powerset.2 (Finset.inter_subset_right (s₁ := S))))
      rw [hloc S ξ] at h3 ⊢
      have h4 : g (S ∩ 𝒩) ξ = ENNReal.ofReal (Real.exp (1 / 16 * D (S ∩ 𝒩) ξ)) :=
        Set.indicator_of_mem (s := {ξ | Y.C.Hact < D (S ∩ 𝒩) ξ}) h3 _
      exact h4.symm
    · rw [Set.indicator_of_notMem (show up ξ ∉ {x | 0 < run_cg Y ret q j b x} from h)]
      exact zero_le
  refine (lintegral_mono hmax).trans ?_
  have hgm : ∀ S, Measurable (g S) := fun S => (ENNReal.measurable_ofReal.comp
    (Real.measurable_exp.comp ((hD S).const_mul _))).indicator
      (measurableSet_lt measurable_const (hD S))
  rw [lintegral_finsetSum _ fun S _ => hgm S]
  refine (Finset.sum_le_sum fun S _ => hone S).trans ?_
  rw [Finset.sum_const, Finset.card_powerset, nsmul_eq_mul]
  unfold epsM
  rw [ENNReal.ofReal_mul (by positivity)]
  gcongr
  rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]
  push_cast
  exact pow_le_pow_right₀ (by norm_num) h𝒩

/-- **The conditional moments of the charges**: the positions in the order of their ranks, with
the variables of the smaller ranks as the past, (27.9) [low:C:9]. -/
theorem run_cg_out {Y : Run_Sys L k np n κ I} (hY : Y.OK) {ret : Run_Ret Y}
    (hr : ∀ s, Run_RetOK Y s (ret s)) (hact : 0 ≤ Y.C.Hact) {q mt : ℕ}
    (hS : SuperOK k q Y.C.F.N mt) {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    {ξ : Ω → Fin (Y.C.F.N + 1) × Run_Pos k I → Run_X L np n}
    (hξ : MeasurePreserving ξ P (run_law L k np n I Y.C.F.N))
    (c : Fin (Y.C.F.N + 1) → Tl k → Ω → ℝ) (hc : ∀ j b ω, c j b ω = run_cg Y ret q j b (ξ ω)) :
    ∃ (e : Fin ((Y.C.F.N + 1) * (k * k)) ≃ Fin (Y.C.F.N + 1) × Tl k)
      (ℱ : ℕ → MeasurableSpace Ω), Monotone ℱ ∧ (∀ i, ℱ i ≤ mΩ) ∧
      (∀ i : Fin ((Y.C.F.N + 1) * (k * k)), Measurable[ℱ (i + 1)] (c (e i).1 (e i).2)) ∧
      ∀ i : Fin ((Y.C.F.N + 1) * (k * k)), ∀ E, MeasurableSet[ℱ i] E →
        ∫⁻ ω in E ∩ {ω | 0 < c (e i).1 (e i).2 ω},
          ENNReal.ofReal (Real.exp (1 / 16 * c (e i).1 (e i).2 ω)) ∂P ≤
            ENNReal.ofReal (epsM Y.Hrej Y.C.Hact) * P E := by
  classical
  have := run_std_prob (Run_Ix L np n)
  let ps : Fin (Y.C.F.N + 1) × Tl k → Fin (Y.C.F.N + 1) × Run_Pos k I := fun r =>
    (r.1, Sum.inl (Sum.inl r.2))
  let rr : Fin (Y.C.F.N + 1) × Tl k → ℕ := fun r => run_rk (ps r)
  have hrr : Function.Injective rr := fun r r' h => by
    have h1 := Prod.ext_iff.1 (run_rk_inj h)
    exact Prod.ext h1.1 (Sum.inl.inj (Sum.inl.inj h1.2))
  have hcard : (Finset.univ.image rr).card = (Y.C.F.N + 1) * (k * k) := by
    rw [Finset.card_image_of_injective _ hrr]
    simp
  let e₀ : Fin (Y.C.F.N + 1) × Tl k ≃ Finset.univ.image rr :=
    Equiv.ofBijective (fun r => ⟨rr r, Finset.mem_image_of_mem rr (Finset.mem_univ r)⟩)
      ⟨fun r r' h => hrr (congrArg Subtype.val h), fun y => by
        obtain ⟨r, -, h⟩ := Finset.mem_image.1 y.property
        exact ⟨r, Subtype.ext h⟩⟩
  let e : Fin ((Y.C.F.N + 1) * (k * k)) ≃ Fin (Y.C.F.N + 1) × Tl k :=
    ((Finset.univ.image rr).orderIsoOfFin hcard).toEquiv.trans e₀.symm
  have he : ∀ i i', i < i' → rr (e i) < rr (e i') := by
    have h1 : ∀ i, rr (e i) = ((Finset.univ.image rr).orderIsoOfFin hcard i : ℕ) := fun i =>
      congrArg Subtype.val (e₀.apply_symm_apply ((Finset.univ.image rr).orderIsoOfFin hcard i))
    intro i i' h
    rw [h1, h1]
    exact ((Finset.univ.image rr).orderIsoOfFin hcard).strictMono h
  let 𝒢 : ℕ → MeasurableSpace (Fin (Y.C.F.N + 1) × Run_Pos k I → Run_X L np n) := fun t =>
    ⨆ s', ⨆ (_ : run_rk s' < t), MeasurableSpace.comap (fun x => x s') inferInstance
  have h𝒢 : Monotone 𝒢 := fun t t' h => iSup₂_le fun s' hs' =>
    le_iSup₂_of_le s' (hs'.trans_le h) le_rfl
  have h𝒢' : ∀ t, 𝒢 t ≤ MeasurableSpace.pi := fun t =>
    iSup₂_le fun s' _ => (measurable_pi_apply s').comap_le
  let ℱ : ℕ → MeasurableSpace Ω := fun i =>
    if h : i < (Y.C.F.N + 1) * (k * k) then (𝒢 (rr (e ⟨i, h⟩))).comap ξ else mΩ
  have hle : ∀ i, ℱ i ≤ mΩ := by
    intro i
    simp only [ℱ]
    split_ifs
    · exact (MeasurableSpace.comap_mono (h𝒢' _)).trans hξ.measurable.comap_le
    · exact le_rfl
  have hcm : ∀ t j b, run_rk (ps (j, b)) < t → Measurable[𝒢 t] (run_cg Y ret q j b) := by
    intro t j b ht
    refine @run_cg_meas _ _ _ _ _ _ _ _ _ _ _ hY _ hr q j b _ (𝒢 t) id fun s' hs' => ?_
    exact Measurable.mono (comap_measurable _)
      (le_iSup₂_of_le s' (hs'.trans_lt ht) le_rfl) le_rfl
  have hc' : ∀ j b, c j b = run_cg Y ret q j b ∘ ξ := fun j b => funext (hc j b)
  refine ⟨e, ℱ, fun i i' h => ?_, hle, fun i => ?_, fun i E hE => ?_⟩
  · by_cases h1 : i' < (Y.C.F.N + 1) * (k * k)
    · simp only [ℱ, dite_eq_left h1, dite_eq_left (h.trans_lt h1)]
      refine MeasurableSpace.comap_mono (h𝒢 ?_)
      rcases h.eq_or_lt with rfl | h2
      · exact le_rfl
      · exact (he ⟨i, h.trans_lt h1⟩ ⟨i', h1⟩ h2).le
    · refine (hle i).trans (le_of_eq ?_)
      simp only [ℱ, dite_eq_right h1]
  · rw [hc']
    by_cases h1 : (i : ℕ) + 1 < (Y.C.F.N + 1) * (k * k)
    · have h2 := hcm (rr (e ⟨i + 1, h1⟩)) (e i).1 (e i).2 (he i ⟨i + 1, h1⟩ (Nat.lt_succ_self _))
      have h3 : ℱ (i + 1) = (𝒢 (rr (e ⟨i + 1, h1⟩))).comap ξ := dite_eq_left h1
      rw [h3]
      exact h2.comp (comap_measurable ξ)
    · have h3 : ℱ (i + 1) = mΩ := dite_eq_right h1
      rw [h3]
      exact ((hcm _ (e i).1 (e i).2 (Nat.lt_succ_self _)).mono (h𝒢' _) le_rfl).comp hξ.measurable
  · have h3 : ℱ i = (𝒢 (rr (e i))).comap ξ := dite_eq_left i.isLt
    rw [h3] at hE
    obtain ⟨E', hE', rfl⟩ := hE
    have hcg : Measurable (run_cg Y ret q (e i).1 (e i).2) :=
      (hcm _ (e i).1 (e i).2 (Nat.lt_succ_self _)).mono (h𝒢' _) le_rfl
    have hpos : MeasurableSet {x | 0 < run_cg Y ret q (e i).1 (e i).2 x} :=
      measurableSet_lt measurable_const hcg
    have hg : Measurable ({x | 0 < run_cg Y ret q (e i).1 (e i).2 x}.indicator fun x =>
        ENNReal.ofReal (Real.exp (1 / 16 * run_cg Y ret q (e i).1 (e i).2 x))) :=
      (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (hcg.const_mul _))).indicator hpos
    have h4 := run_proc_mom (run_eta L np n) (ps (e i)) (fun s' => run_rk s' < rr (e i))
      (lt_irrefl _) hE' hg (ENNReal.ofReal (epsM Y.Hrej Y.C.Hact))
      (run_cg_mom hY hr hact hS (e i).1 (e i).2)
    rw [← hξ.measure_preimage (h𝒢' _ _ hE').nullMeasurableSet] at h4
    refine le_trans (le_of_eq ?_) h4
    rw [← hξ.setLIntegral_comp_preimage (h𝒢' _ _ hE') hg, hc', Set.inter_comm]
    exact (setLIntegral_indicator (hξ.measurable hpos) _).symm

end Anderson2D.Assign
