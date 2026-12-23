module

public import Anderson2D.Stage.FixedShiftTest
public import Anderson2D.Stage.RowNode

/-!
# The fixed shifts along one stage

The induction step of §14.3 of Proposition 8 [wa:prop]: the increments of the shifted resolvents
over a stage, the change of the ratios at a join, and the ratios along a stage.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Warm Anderson2D.CommonJump

noncomputable section

namespace Anderson2D.Stage

section Tele

variable {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

/-- The constant `C₁` of one step of the shifted resolvents. -/
def fixed_C₁ : ℝ := fixed_runStep.choose

/-- The exponent `A₁` of one step of the shifted resolvents. -/
def fixed_A₁ : ℝ := fixed_runStep.choose_spec.choose

/-- The constant `C_W` of the row bound of the field noise. -/
def fixed_CW : ℝ := fixed_runStep.choose_spec.choose_spec.choose

/-- Where the root exists and the state is good up to the node `i₂`, the stop is after `i₂`. -/
theorem fixed_before {E 𝔪 𝔟 ρ : ℝ} {m : ℂ} {g : GridNodes n}
    {ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ} {k : ℕ → ℕ}
    {ω : GridSpace (Site l) n Ωs} (hs : ∀ j ω, (ℰ j ω).IsSymm) (hk : StrictMono k)
    {r i₂ : ℕ} (h₁ : k r ≤ i₂) (h₂ : i₂ < k (r + 1))
    (hsome : ∀ i, k r ≤ i → i ≤ i₂ → (stageRunE E 𝔪 𝔟 ρ m g ℰ k ω r i).isSome)
    (hgood : ∀ i, k r ≤ i → i ≤ i₂ → fixed_Good m (stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω r i)) :
    i₂ - k r < stageStop (fixed_OK E 𝔪 𝔟 ρ m g k (oneCell ℰ) ω) k r := by
  have hcE : stageCorrE (oneCell ℰ) = ℰ :=
    funext fun j => funext fun ω => stageCorrE_oneCell ℰ hs j ω
  have hOK : ∀ q, q ≤ i₂ - k r → fixed_OK E 𝔪 𝔟 ρ m g k (oneCell ℰ) ω (k r + q) := by
    intro q hq
    have h1 : k r ≤ k r + q := Nat.le_add_right _ _
    have h3 : k r + q ≤ i₂ := by omega
    refine ⟨?_, ?_⟩
    · rw [stageRoot_eq_E, hcE,
        ← stageRunE_eq_root E 𝔪 𝔟 ρ m g ℰ k hk ω r _ h1 (by omega)]
      exact hsome _ h1 h3
    · rw [stageData_eq_E, hcE, ← stageRunDataE_eq_data E 𝔪 𝔟 ρ m g ℰ k hk ω r _ h1 (by omega)]
      exact hgood _ h1 h3
  exact (stepTestProb_lt_stop_iff _ k r (by omega)).2 hOK

/-- The increment of `G^v` between the first node and the node `i₂` of a stage has mixed norm at
most `3·2^e`, when the states of the stage obey the bounds of the level `2^e` and the tests hold. -/
theorem fixed_tele {E 𝔪 𝔟 ρ : ℝ} {m : ℂ} {g : GridNodes n}
    {ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ} {k : ℕ → ℕ}
    {ω : GridSpace (Site l) n Ωs} (hs : ∀ j ω, (ℰ j ω).IsSymm) (hk : StrictMono k) (h𝔪 : 0 < 𝔪)
    (hY : 0 < m.im) (h𝔟 : 1 < 𝔟) {r i₂ : ℕ} (h₁ : k r ≤ i₂) (h₂ : i₂ < k (r + 1)) (hn : i₂ ≤ n)
    {v : ℝ} (hv : v ∈ fixed_vs l) (hv0 : 0 ≤ v) {e : ℤ}
    (he : e ∈ Finset.Icc (-((l : ℤ) ^ 2)) ((l : ℤ) ^ 2)) {Θ tolχ W ϖ : ℝ} {R : ℕ}
    (hω : ω ∈ fixed_T E 𝔪 𝔟 ρ m g k Θ R tolχ ℰ r) (hVY : W⁻¹ ≤ m.im) (hYV : m.im ≤ W)
    (hlV : (l : ℝ) ^ 2 ≤ W) (hβV : ∀ i ≤ i₂, (remVar (1 / 𝔪) (gridTime g i))⁻¹ ≤ W)
    (hVm : ‖m‖ + m.im + 2 / m.im ≤ W) (hρ : 0 < ρ)
    (hρW : ρ ≤ 1 / (1000 * (4 / 3)) * W ^ (-18 : ℝ))
    (hsome : ∀ i, k r ≤ i → i ≤ i₂ → (stageRunE E 𝔪 𝔟 ρ m g ℰ k ω r i).isSome)
    (hgood : ∀ i, k r ≤ i → i ≤ i₂ → fixed_Good m (stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω r i))
    (hstep : ∀ i, k r ≤ i → i < i₂ → (∀ y, |drawAt ω i y| ≤ g.stepVarN (1 / 𝔪) i ^ (-(1 / 12 : ℝ)))
      → ‖gridX g (1 / 𝔪) (i + 1) ω - gridX g (1 / 𝔪) i ω‖ + (gridTime g (i + 1) - gridTime g i) <
          1 / fixed_C₁ * W ^ (-fixed_A₁) * ρ ∧
        fixed_C₁ * W ^ fixed_A₁ * (‖gridX g (1 / 𝔪) (i + 1) ω - gridX g (1 / 𝔪) i ω‖ ^ 3 +
          (gridTime g (i + 1) - gridTime g i) ^ (3 / 2 : ℝ)) ≤
            ϖ * (gridTime g (i + 1) - gridTime g i)) (hϖ : 0 ≤ ϖ) (hχ : 0 ≤ tolχ)
    {κ b₀ I₀ w η : ℝ} (hnear : ∀ i, k r ≤ i → i ≤ i₂ →
      fixed_Near (stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω r i) η)
    (hκ : 1 ≤ κ) (hI₀ : 1 ≤ I₀) (hΘ : 4096 * (κ * I₀) ≤ Θ)
    (hsm : Θ ^ 1000 * (m.im ^ 2 * remVar (1 / 𝔪) (gridTime g (k r)) * ((2 : ℝ) ^ e) ^ 2) ≤ 1)
    (hR : 2 * fixed_δ Θ (m.im ^ 2 * remVar (1 / 𝔪) (gridTime g (k r))) (2 ^ e) ^
      (-(1 / 3) : ℝ) ≤ 2 ^ R) (hlen : gridTime g i₂ - gridTime g (k r) ≤ Θ) (hb₀ : 0 < b₀)
    (hβb : m.im ^ 2 * remVar (1 / 𝔪) (gridTime g (k r)) ≤ κ * b₀)
    (hb : ∀ i, k r ≤ i → i ≤ i₂ → b₀ ≤ (stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω r i).β / 2 + v)
    (hform : ∀ i, k r ≤ i → i ≤ i₂ →
      fixed_Form (fixed_G (stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω r i) v) (64 * 2 ^ e))
    (hmix : ∀ i, k r ≤ i → i ≤ i₂ →
      fixed_Mix (fixed_G (stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω r i) v) (Θ / 8 * 2 ^ e))
    (hd : ∀ i, k r ≤ i → i ≤ i₂ →
      ∀ a, (fixed_G (stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω r i) v a a).im ≤ I₀)
    (hw : 0 ≤ w) (hV : ∀ i, k r ≤ i → i ≤ i₂ →
      fixed_Op (fixed_V (stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω r i) v) w)
    (hdr : Θ * (w * 64) ≤ b₀)
    (hg : ∀ i, k r ≤ i → i ≤ i₂ → ∀ f : Site l → ℝ, (∀ a, 0 ≤ f a) → ∑ a, f a ^ 2 ≤ 4 →
      ∑ a, f a ≤ Θ ^ 30 / (2 ^ e * (m.im ^ 2 * remVar (1 / 𝔪) (gridTime g (k r)))) →
      ∑ z, (∑ a, ‖fixed_G (stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω r i) v z a‖ ^ 2 * f a) ^ 2 ≤
        (1 / (Θ ^ 200 * (m.im ^ 2 * remVar (1 / 𝔪) (gridTime g (k r))))) ^ 2)
    (he1 : (tolχ + ϖ * Θ) * Fintype.card (Site l) ≤ 2 ^ e)
    (he2 : ((tolχ + ϖ * Θ) * Fintype.card (Site l)) ^ 2 * b₀ ≤ 2 ^ e)
    (he3 : ((tolχ + ϖ * Θ) * Fintype.card (Site l)) ^ 2 * b₀ ≤ 1) :
    fixed_Mix (fixed_G (stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω r i₂) v -
      fixed_G (stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω r (k r)) v) (3 * 2 ^ e) := by
  classical
  have hγ : (0 : ℝ) < 1 / 𝔪 := one_div_pos.2 h𝔪
  set d : ℕ → RespData l := stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω r with hdd
  set F := stageObsFnE E 𝔪 𝔟 ρ m g ℰ k ω r (fixed_X v) with hF
  set β := m.im ^ 2 * remVar (1 / 𝔪) (gridTime g (k r)) with hβd
  have hrv : ∀ s, 0 < remVar (1 / 𝔪) s := fun s => mul_pos hγ (Real.exp_pos _)
  have hβ : 0 < β := mul_pos (pow_pos hY 2) (hrv _)
  set Δ : ℕ → ℝ := fun i => gridTime g (i + 1) - gridTime g i with hΔd
  have hΔ0 : ∀ i, 0 ≤ Δ i := fun i => sub_nonneg.2 (stb_time_mono g (Nat.le_succ i))
  have hcE : stageCorrE (oneCell ℰ) = ℰ :=
    funext fun j => funext fun ω => stageCorrE_oneCell ℰ hs j ω
  have hobs : stageObsFn E 𝔪 𝔟 ρ m g (oneCell ℰ) k ω r = stageObsFnE E 𝔪 𝔟 ρ m g ℰ k ω r := by
    rw [stageObsFn_eq_E, hcE]
  have hrs := fun i hi hi' => fixed_runStep.choose_spec.choose_spec.choose_spec.2.2.2 l
    (Ωs := Ωs) E 𝔪 𝔟 ρ W m g ℰ k ω r i hs hk h𝔪 hY h𝔟 hi (lt_of_le_of_lt hi' h₂) hVY hYV
    hlV (hβV i hi') hVm hρ hρW
    (hsome i hi hi') (hgood i hi hi')
  have hstop := fixed_before hs hk h₁ h₂ hsome hgood
  obtain ⟨⟨hdraw, -, hchaos⟩, hST⟩ := hω
  set w' : ℕ → Site l → ℂ := fun i y => ((drawAt ω i y : ℝ) : ℂ) with hw'
  -- the pieces of one step
  set P : ℕ → Matrix (Site l) (Site l) ℂ := fun i => ((Real.sqrt (g.stepVarN (1 / 𝔪) i) : ℝ) : ℂ) •
    ∑ y, w' i y • of fun a b => fderiv ℝ (fun Z => F i Z a b) (gridX g (1 / 𝔪) i ω) (Pi.single y 1)
    with hP
  set X : ℕ → Site l → Site l → ℂ := fun i a b => ((g.stepVarN (1 / 𝔪) i / 2 : ℝ) : ℂ) *
    (w' i ⬝ᵥ (stageHess (F i) (gridX g (1 / 𝔪) i ω) a b *ᵥ w' i) -
      (stageHess (F i) (gridX g (1 / 𝔪) i ω) a b).trace) with hX
  have hone : ∀ i ∈ Finset.Ico (k r) i₂, ∀ a b, ‖fixed_G (d (i + 1)) v a b -
      fixed_G (d i) v a b -
      (Δ i : ℂ) * (fixed_G (d i) v * fixed_V (d i) v * fixed_G (d i) v) a b -
      P i a b - X i a b‖ ≤ ϖ * Δ i := by
    intro i hi a b
    obtain ⟨hi1, hi2⟩ := Finset.mem_Ico.1 hi
    have h3 := hstep i hi1 hi2 (hdraw i hi1 (by omega) (by omega))
    exact (((hrs i hi1 hi2.le).2.2 (by omega) h3.1).2.2 v hv0 a b).2.trans h3.2
  set M := ∑ i ∈ Finset.Ico (k r) i₂, P i with hM
  set S := ∑ i ∈ Finset.Ico (k r) i₂, (Δ i : ℂ) •
    (fixed_G (d i) v * fixed_V (d i) v * fixed_G (d i) v) with hS
  set Er := M - (fixed_G (d i₂) v - fixed_G (d (k r)) v - S) with hEr
  have hsumΔ : ∑ i ∈ Finset.Ico (k r) i₂, Δ i = gridTime g i₂ - gridTime g (k r) :=
    Finset.sum_Ico_sub _ h₁
  have hEe : ∀ a b, ‖Er a b‖ ≤ tolχ + ϖ * Θ := by
    intro a b
    have e1 : Er a b = -(∑ i ∈ Finset.Ico (k r) i₂, X i a b) -
        ∑ i ∈ Finset.Ico (k r) i₂, (fixed_G (d (i + 1)) v a b -
      fixed_G (d i) v a b -
      (Δ i : ℂ) * (fixed_G (d i) v * fixed_V (d i) v * fixed_G (d i) v) a b -
      P i a b - X i a b) := by
      simp only [hEr, hM, hS, Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
        Finset.sum_sub_distrib]
      have := Finset.sum_Ico_sub (fun i => fixed_G (d i) v a b) h₁
      rw [Finset.sum_sub_distrib] at this
      linear_combination this
    have h1 := hchaos (fixed_X v) (List.mem_map_of_mem hv) (k r) i₂ le_rfl h₁ (by omega) a b
    rw [hobs] at h1
    rw [e1]
    refine (norm_sub_le _ _).trans (add_le_add (by rw [norm_neg]; exact h1) ?_)
    refine (norm_sum_le_of_le _ fun i hi => hone i hi a b).trans ?_
    rw [← Finset.mul_sum, hsumΔ]
    exact mul_le_mul_of_nonneg_left hlen hϖ
  -- the derivatives
  have hder : ∀ i, k r ≤ i → i < i₂ → ∀ y,
      (of fun a b => fderiv ℝ (fun Z => F i Z a b) (gridX g (1 / 𝔪) i ω) (Pi.single y 1)) =
        (-((Real.sqrt (remVar (1 / 𝔪) (gridTime g i)) : ℝ) : ℂ)⁻¹) •
          (fixed_G (d i) v * diagonal (fixed_p (d i) y) * fixed_G (d i) v) := by
    intro i hi hi' y
    ext a b
    have h3 := ((hrs i hi hi'.le).2.1 v hv0 a b).2.2 y
    have h4 : ((Real.sqrt (remVar (1 / 𝔪) (gridTime g i)) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (hrv _)).ne'
    rw [Matrix.smul_apply, of_apply, smul_eq_mul, neg_mul, ← mul_neg]
    rw [eq_inv_mul_iff_mul_eq₀ h4]
    exact h3
  have hGs : ∀ i, k r ≤ i → i ≤ i₂ → (fixed_G (d i) v)ᵀ = fixed_G (d i) v :=
    fun i hi hi' => fixed_res_symm (fixed_res (hnear i hi hi').1 hv0)
  have hMs : Mᵀ = M := by
    rw [hM, transpose_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    obtain ⟨hi1, hi2⟩ := Finset.mem_Ico.1 hi
    simp only [hP, transpose_smul, transpose_sum]
    congr 1
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [hder i hi1 hi2 y, transpose_smul, transpose_mul, transpose_mul, diagonal_transpose,
      hGs i hi1 hi2.le, Matrix.mul_assoc]
  -- the core estimate on the nodes `k_r, …, i₂`
  have hIcc : Finset.Icc (k r) i₂ = insert i₂ (Finset.Ico (k r) i₂) := by
    ext i; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega
  have hcut : ∀ {A : Type} [AddCommMonoid A] (f : ℕ → ℝ → A), (∀ i, f i 0 = 0) →
      ∑ i ∈ Finset.Icc (k r) i₂, f i (if i < i₂ then Δ i else 0) =
        ∑ i ∈ Finset.Ico (k r) i₂, f i (Δ i) := by
    intro A _ f hf
    rw [hIcc, Finset.sum_insert (by simp), ite_eq_right (lt_irrefl _), hf, zero_add]
    exact Finset.sum_congr rfl fun i hi => by rw [ite_eq_left (Finset.mem_Ico.1 hi).2]
  have hT : (0 : ℝ) < 2 ^ e := by positivity
  have hmem : ∀ i ∈ Finset.Icc (k r) i₂, k r ≤ i ∧ i ≤ i₂ := fun i hi => Finset.mem_Icc.1 hi
  have hΘ0 : 0 < Θ := by nlinarith [mul_le_mul hκ hI₀ zero_le_one (by linarith)]
  refine fixed_core (I := Finset.Icc (k r) i₂) (Δ := fun i => if i < i₂ then Δ i else 0)
    (G := fun i => fixed_G (d i) v) (V := fun i => fixed_V (d i) v)
    (A := fun i => fixed_A (d i)) (b := fun i x => (d i).β * (d i).y x + v) (i₀ := k r)
    (i₂ := i₂) (E := Er) (M := M) hκ hI₀ hΘ hβ hT hsm hR
    (fun i _ => by split_ifs; exacts [hΔ0 i, le_rfl]) ?_
    (fun i hi => fixed_res (hnear i (hmem i hi).1 (hmem i hi).2).1 hv0) hb₀ hβb
    (fun i hi a => (hb i (hmem i hi).1 (hmem i hi).2).trans
      (fixed_width_ge (hnear i (hmem i hi).1 (hmem i hi).2) v a))
    (fun i hi => hform i (hmem i hi).1 (hmem i hi).2)
    (fun i hi => hmix i (hmem i hi).1 (hmem i hi).2) (fun i hi => hd i (hmem i hi).1 (hmem i hi).2)
    hw (fun i hi => hV i (hmem i hi).1 (hmem i hi).2) hdr
    (fun i hi => hg i (hmem i hi).1 (hmem i hi).2) (Finset.mem_Icc.2 ⟨le_rfl, h₁⟩)
    (Finset.mem_Icc.2 ⟨h₁, le_rfl⟩) hMs (by positivity) (fixed_bd_entry hEe) he1 he2 he3 ?_ ?_
  · rw [hcut (fun _ x => x) (fun _ => rfl), hsumΔ]; exact hlen
  · rw [hcut (fun i x => (x : ℂ) • (fixed_G (d i) v * fixed_V (d i) v *
      fixed_G (d i) v)) (fun i => by simp)]
    rw [hEr]; abel
  · intro c c' hbr
    rw [hcut (fun i x => x * (β * ∑ z,
      ‖∑ a, fixed_G (d i) v z a * (fixed_avg c a : ℂ)‖ ^ 2
      * ‖∑ a, fixed_G (d i) v z a * (fixed_avg c' a : ℂ)‖ ^ 2)) (fun i => by simp)] at hbr
    set x : Site l → ℂ := fun a => (fixed_avg c a : ℂ) with hx
    set x' : Site l → ℂ := fun a => (fixed_avg c' a : ℂ) with hx'
    have hq : ∀ i ∈ Finset.Ico (k r) i₂, ∀ y, fixed_q E 𝔪 𝔟 ρ m g k (oneCell ℰ) r v
        (fixed_avg c) (fixed_avg c') i y ω = x ⬝ᵥ ((of fun a b => fderiv ℝ
          (fun Z => F i Z a b) (gridX g (1 / 𝔪) i ω) (Pi.single y 1)) *ᵥ x') := by
      intro i hi y
      obtain ⟨hi1, hi2⟩ := Finset.mem_Ico.1 hi
      have hc : k r ≤ i ∧ i < k r + stageStop (fixed_OK E 𝔪 𝔟 ρ m g k (oneCell ℰ) ω) k r :=
        ⟨hi1, by omega⟩
      unfold fixed_q stepTestBound_B
      rw [ite_eq_left hc, hobs]
      congr 3
      ext a b
      exact stepTestProb_dq_eq
        (((hrs i hi1 hi2.le).2.1 v hv0 a b).1.differentiableAt (by norm_num)) _
    have h4 := hST v hv e he hsm c c' i₂ h₁ h₂.le ?_
    · refine lt_of_le_of_lt (le_of_eq ?_) h4
      congr 1
      rw [hM, Matrix.sum_mulVec, dotProduct_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      simp only [hP, Matrix.smul_mulVec, Matrix.sum_mulVec, dotProduct_smul, dotProduct_sum,
        smul_eq_mul, hq i hi, hw']
    · calc _ ≤ ∑ i ∈ Finset.Ico (k r) i₂, 4 * (Δ i * (β * ∑ z,
            ‖∑ a, fixed_G (d i) v z a * (fixed_avg c a : ℂ)‖ ^ 2 *
            ‖∑ a, fixed_G (d i) v z a * (fixed_avg c' a : ℂ)‖ ^ 2)) := by
            refine Finset.sum_le_sum fun i hi => ?_
            obtain ⟨hi1, hi2⟩ := Finset.mem_Ico.1 hi
            set ri := remVar (1 / 𝔪) (gridTime g i) with hri
            have hri0 : 0 < ri := hrv _
            set f : Site l → ℂ := fun z => (∑ a, fixed_G (d i) v z a * x a) *
              ∑ a, fixed_G (d i) v z a * x' a with hf
            have hqn : ∀ y, ‖fixed_q E 𝔪 𝔟 ρ m g k (oneCell ℰ) r v
                (fixed_avg c) (fixed_avg c') i y ω‖ ^ 2 =
                ri⁻¹ * ‖∑ z, fixed_p (d i) y z * f z‖ ^ 2 := by
              intro y
              rw [hq i hi y, hder i hi1 hi2 y, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
                norm_mul, mul_pow, norm_neg, norm_inv, Complex.norm_real, Real.norm_eq_abs, inv_pow,
                sq_abs, Real.sq_sqrt hri0.le]
              congr 3
              rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
                ← Matrix.mulVec_transpose, hGs i hi1 hi2.le]
              refine Finset.sum_congr rfl fun z _ => ?_
              rw [mulVec_diagonal]
              simp only [hf, mulVec, dotProduct]
              ring
            have h5 := fixed_p_white (hnear i hi1 hi2.le) (hgood i hi1 hi2.le).1 f
            have hβi : (d i).β = m.im ^ 2 * ri := rfl
            have h6 := (stb_stepVar g hγ.le i).2
            have h7 : ri ≤ remVar (1 / 𝔪) (gridTime g (k r)) := by
              rw [hri]; unfold remVar
              have := stb_time_mono g hi1
              gcongr
            have h8 : ∑ z, ‖f z‖ ^ 2 = ∑ z, ‖∑ a, fixed_G (d i) v z a * x a‖ ^ 2 *
                ‖∑ a, fixed_G (d i) v z a * x' a‖ ^ 2 :=
              Finset.sum_congr rfl fun z _ => by rw [hf, norm_mul, mul_pow]
            simp only [hqn]
            rw [← Finset.mul_sum, ← h8]
            have h9 : 0 ≤ ∑ z, ‖f z‖ ^ 2 := by positivity
            calc _ ≤ ri * Δ i * (ri⁻¹ * (4 * (d i).β * ∑ z, ‖f z‖ ^ 2)) := by
                  gcongr
                  exact mul_nonneg hri0.le (hΔ0 i)
              _ = 4 * (Δ i * (m.im ^ 2 * ri * ∑ z, ‖f z‖ ^ 2)) := by
                  rw [hβi]; field_simp
              _ ≤ _ := by
                  have h10 : m.im ^ 2 * ri ≤ β := by rw [hβd]; gcongr
                  have := hΔ0 i
                  gcongr
        _ ≤ _ := by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left hbr (by norm_num)

end Tele

section Incr

variable {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

private theorem fs_pw {Θ c : ℝ} (h1 : 1 ≤ Θ) (hc : c ≤ Θ) {a b : ℕ} (h : a + 1 ≤ b) :
    c * Θ ^ a ≤ Θ ^ b := by
  calc c * Θ ^ a ≤ Θ * Θ ^ a := by gcongr
    _ = Θ ^ (a + 1) := by ring
    _ ≤ Θ ^ b := pow_le_pow_right₀ h1 h

/-- The scales of the fixed-shift argument on the stages `k_0 < ⋯ < k_N`, with the constants
`C_p, C_P` of the diagonal and smoothing bounds: `Θ` dominates all constants and logarithms, `W`
the polynomial quantities, `ϖ` is the rate of the remainders of one step. -/
structure fixed_Env (𝔪 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n) (k : ℕ → ℕ) (N l : ℕ)
    (L₀ Θ W ϖ tolχ Cp CP vlo vhi : ℝ) (R : ℕ) : Prop where
  /-- The joins increase. -/
  hk : StrictMono k
  /-- The last join is a node. -/
  hN : k N ≤ n
  /-- The disorder parameter is at least one. -/
  h𝔪 : 1 ≤ 𝔪
  /-- The base scale exceeds one. -/
  h𝔟 : 1 < 𝔟
  /-- The step radius is positive. -/
  hρ : 0 < ρ
  /-- The stages are long. -/
  hL₀ : 1 ≤ L₀
  /-- The stages have length at most `2L₀`. -/
  len : ∀ r < N, L₀ ≤ gridTime g (k (r + 1)) - gridTime g (k r) ∧
    gridTime g (k (r + 1)) - gridTime g (k r) ≤ 2 * L₀
  /-- The diagonal constant is at least one. -/
  hCp : 1 ≤ Cp
  /-- The smoothing constant is nonnegative. -/
  hCP : 0 ≤ CP
  /-- `Θ` dominates the constants. -/
  big : 10 ^ 6 * (Real.exp (2 * L₀) * (Cp * ((1 + CP) * (1 + fixed_CW)))) ≤ Θ
  /-- `Θ` dominates the height `Y`. -/
  hYΘ : m.im ≤ Θ
  /-- `Θ` dominates `1/Y`. -/
  hYΘ' : 1 ≤ Θ * m.im
  /-- `W` dominates `1/Y`. -/
  hVY : W⁻¹ ≤ m.im
  /-- `W` dominates `Y`. -/
  hYV : m.im ≤ W
  /-- `W` dominates the volume. -/
  hlV : (l : ℝ) ^ 2 ≤ W
  /-- `W` dominates the inverse remaining variance. -/
  hβV : ∀ i ≤ k N, (remVar (1 / 𝔪) (gridTime g i))⁻¹ ≤ W
  /-- `W` dominates the field. -/
  hVm : ‖m‖ + m.im + 2 / m.im ≤ W
  /-- The step radius is small. -/
  hρW : ρ ≤ 1 / (1000 * (4 / 3)) * W ^ (-18 : ℝ)
  /-- The rates are nonnegative. -/
  hϖ : 0 ≤ ϖ ∧ 0 ≤ tolχ
  /-- The errors of one stage are small. -/
  err : (tolχ + ϖ * Θ) * (l : ℝ) ^ 2 ≤ (Θ ^ 2)⁻¹ ∧
    ((tolχ + ϖ * Θ) * (l : ℝ) ^ 2) ^ 2 * (Θ ^ 2 + vhi) ≤ (Θ ^ 2)⁻¹ ∧
    ρ * (l : ℝ) ^ 2 ≤ (Θ ^ 2)⁻¹
  /-- The range of the shifts. -/
  hv : 0 < vlo ∧ 0 < vhi
  /-- The number of dyadic shifts is at most `Θ`, up to a constant. -/
  dyad : ∃ q : ℕ, vhi < vlo * 2 ^ (q + 1) ∧ 1024 * (q : ℝ) ≤ Θ ∧ 2048 * Θ ≤ vhi
  /-- The dyadic shifts are tested. -/
  grid : ∀ v ∈ dyadGrid vlo vhi, v ∈ fixed_vs l
  /-- The levels are tested, with enough atoms. -/
  lev : ∀ r < N, ∀ e : ℤ, 1 ≤ 64 * Θ * (2 : ℝ) ^ e →
    Θ ^ 1000 * (m.im ^ 2 * remVar (1 / 𝔪) (gridTime g (k r)) * ((2 : ℝ) ^ e) ^ 2) ≤ 1 →
    e ∈ Finset.Icc (-((l : ℤ) ^ 2)) ((l : ℤ) ^ 2) ∧
    2 * fixed_δ Θ (m.im ^ 2 * remVar (1 / 𝔪) (gridTime g (k r))) (2 ^ e) ^
      (-(1 / 3) : ℝ) ≤ 2 ^ R

/-- The bounds of the provisional bundle that the increments read at a node. -/
def fixed_Nd (m : ℂ) (Θ Cp CP : ℝ) (d : RespData l) : Prop :=
  fixed_Near d (1 / 1000) ∧ fixed_Good m d ∧ PassiveDiagLine d Cp ∧
    d.J 0 / d.m ≤ (Θ ^ 2000)⁻¹ ∧ OpNormLe d.Vc (Θ * Real.sqrt (d.J 0 / d.m)) ∧
    ∀ f : Site l → ℝ, fieldNorm 2 d.mass (pKer d *ᵥ f) ≤
      CP * fieldNorm 1 d.mass f + (Θ ^ 2000)⁻¹ * fieldNorm 2 d.mass f

/-- The step hypothesis of a good draw: the step lies in the step ball and its remainder is at most
`ϖ` per unit time. -/
def fixed_Stp (𝔪 ρ W ϖ : ℝ) (g : GridNodes n) (ω : GridSpace (Site l) n Ωs) (i : ℕ) : Prop :=
  (∀ y, |drawAt ω i y| ≤ g.stepVarN (1 / 𝔪) i ^ (-(1 / 12 : ℝ))) →
    ‖gridX g (1 / 𝔪) (i + 1) ω - gridX g (1 / 𝔪) i ω‖ + (gridTime g (i + 1) - gridTime g i) <
      1 / fixed_C₁ * W ^ (-fixed_A₁) * ρ ∧
    fixed_C₁ * W ^ fixed_A₁ * (‖gridX g (1 / 𝔪) (i + 1) ω - gridX g (1 / 𝔪) i ω‖ ^ 3 +
      (gridTime g (i + 1) - gridTime g i) ^ (3 / 2 : ℝ)) ≤ ϖ * (gridTime g (i + 1) - gridTime g i)

variable {E 𝔪 𝔟 ρ : ℝ} {m : ℂ} {g : GridNodes n}
  {ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ} {k : ℕ → ℕ} {N : ℕ}
  {ω : GridSpace (Site l) n Ωs} {L₀ Θ W ϖ tolχ Cp CP vlo vhi : ℝ} {R : ℕ}

set_option maxHeartbeats 1000000 in
-- the width, drift and square bounds of all nodes share one context
/-- The increment of `G^v` along a stage is at most `3T/32`, for `v = 0` and for the large shifts,
when `T` is a level of the stage with `βT²` small. -/
theorem fixed_incr (h : fixed_Env 𝔪 𝔟 ρ m g k N l L₀ Θ W ϖ tolχ Cp CP vlo vhi R)
    (hs : ∀ j ω, (ℰ j ω).IsSymm) (hst : ∀ i < n, fixed_Stp 𝔪 ρ W ϖ g ω i) {r i₂ : ℕ}
    (hr : r < N) (hω : ω ∈ fixed_T E 𝔪 𝔟 ρ m g k Θ R tolχ ℰ r) (h₁ : k r ≤ i₂)
    (h₂ : i₂ < k (r + 1)) {v T : ℝ} (hv : v = 0 ∨ v ∈ dyadGrid vlo vhi ∧
      Θ ^ 2000 * (m.im ^ 2 * remVar (1 / 𝔪) (gridTime g (k r))) ≤ v) (hT : 1 ≤ Θ * T)
    (hTs : Θ ^ 1000 * (m.im ^ 2 * remVar (1 / 𝔪) (gridTime g (k r)) * T ^ 2) ≤ 1)
    (hU : Θ ^ 1000 * Real.sqrt (m.im ^ 2 * remVar (1 / 𝔪) (gridTime g (k r)) / (𝔪 / m.im)) ≤
      T * (m.im ^ 2 * remVar (1 / 𝔪) (gridTime g (k r))))
    (hnd : ∀ i, k r ≤ i → i ≤ i₂ → (stageRunE E 𝔪 𝔟 ρ m g ℰ k ω r i).isSome ∧
      fixed_Nd m Θ Cp CP (stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω r i) ∧
      fixed_Form (fixed_G (stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω r i) v) T ∧
      fixed_Mix (fixed_G (stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω r i) v) (Θ / 512 * T)) :
    fixed_Mix (fixed_G (stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω r i₂) v -
      fixed_G (stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω r (k r)) v) (3 / 32 * T) := by
  classical
  have h𝔪0 : 0 < 𝔪 := one_pos.trans_le h.h𝔪
  have hγ : (0 : ℝ) < 1 / 𝔪 := one_div_pos.2 h𝔪0
  have hY : 0 < m.im := by
    by_contra hc
    have hl : (1 : ℝ) ≤ l := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne l)
    have hW : 0 < W := one_pos.trans_le ((one_le_pow₀ hl).trans h.hlV)
    exact hc ((inv_pos.2 hW).trans_le h.hVY)
  set β := m.im ^ 2 * remVar (1 / 𝔪) (gridTime g (k r)) with hβd
  have hrv : ∀ s, 0 < remVar (1 / 𝔪) s := fun s => mul_pos hγ (Real.exp_pos _)
  have hβ : 0 < β := mul_pos (pow_pos hY 2) (hrv _)
  set κ := 2 * Real.exp (2 * L₀) with hκd
  have hL := h.hL₀
  have hexp : 1 ≤ Real.exp (2 * L₀) := Real.one_le_exp (by linarith)
  have hκ : 1 ≤ κ := by linarith
  have hCW : 0 < fixed_CW := fixed_runStep.choose_spec.choose_spec.choose_spec.2.2.1
  have hCp := h.hCp
  have hCP := h.hCP
  -- the constants
  have hbig := h.big
  have hb1 : 10 ^ 6 * (Real.exp (2 * L₀) * Cp) ≤ Θ := by
    refine le_trans ?_ hbig
    have : 1 ≤ (1 + CP) * (1 + fixed_CW) := by nlinarith
    have h0 : 0 ≤ Real.exp (2 * L₀) := (Real.exp_pos _).le
    nlinarith [mul_le_mul_of_nonneg_left this (mul_nonneg h0 (by linarith : (0 : ℝ) ≤ Cp))]
  have hb2 : 10 ^ 6 * (Real.exp (2 * L₀) * (1 + CP)) ≤ Θ := by
    refine le_trans ?_ hbig
    have : 1 ≤ Cp * (1 + fixed_CW) := by nlinarith
    have h0 : 0 ≤ Real.exp (2 * L₀) := (Real.exp_pos _).le
    nlinarith [mul_le_mul_of_nonneg_left this (mul_nonneg h0 (by linarith : (0 : ℝ) ≤ 1 + CP))]
  have hb3 : 1 + fixed_CW ≤ Θ := by
    refine le_trans ?_ hbig
    have h1 : 1 ≤ Real.exp (2 * L₀) * (Cp * (1 + CP)) := by
      nlinarith [mul_le_mul hexp (by nlinarith : (1 : ℝ) ≤ Cp * (1 + CP)) zero_le_one
        (by linarith)]
    nlinarith [mul_le_mul_of_nonneg_right h1 (by linarith : (0 : ℝ) ≤ 1 + fixed_CW)]
  have hCpΘ : 10 ^ 6 * Cp ≤ Θ := by nlinarith
  have hΘ1 : 1 ≤ Θ := by linarith
  have hΘ0 : 0 < Θ := by linarith
  have hT0 : 0 < T := by
    by_contra hc
    nlinarith [not_lt.1 hc]
  have hv0 : 0 ≤ v := by
    rcases hv with rfl | ⟨-, hv⟩
    · exact le_rfl
    · exact (by positivity : (0 : ℝ) ≤ Θ ^ 2000 * β).trans hv
  -- the level
  obtain ⟨e, he1, he2⟩ := exists_mem_Ico_zpow (x := T / 32) (y := (2 : ℝ)) (by positivity)
    one_lt_two
  have he2' : T / 64 < (2 : ℝ) ^ e := by
    rw [zpow_add_one₀ two_ne_zero] at he2; linarith
  have h2e : (0 : ℝ) < 2 ^ e := by positivity
  have hsm : Θ ^ 1000 * (β * ((2 : ℝ) ^ e) ^ 2) ≤ 1 := by
    refine le_trans ?_ hTs
    have : (2 : ℝ) ^ e ≤ T := he1.trans (by linarith)
    gcongr
  have hlow : 1 ≤ 64 * Θ * (2 : ℝ) ^ e := by nlinarith
  have h2eΘ : (Θ ^ 2)⁻¹ ≤ (2 : ℝ) ^ e := by
    rw [inv_le_iff_one_le_mul₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right (by linarith : 64 ≤ Θ) (mul_pos hΘ0 h2e).le]
  obtain ⟨hmem, hR⟩ := h.lev r hr e hlow hsm
  -- the widths
  have hrN : k (r + 1) ≤ k N := h.hk.monotone (Nat.succ_le_of_lt hr)
  have hβi : ∀ i, k r ≤ i → i ≤ i₂ → (stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω r i).β ≤ β ∧
      β ≤ κ / 2 * (stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω r i).β := by
    intro i hi hi'
    change m.im ^ 2 * remVar (1 / 𝔪) (gridTime g i) ≤ β ∧
      β ≤ κ / 2 * (m.im ^ 2 * remVar (1 / 𝔪) (gridTime g i))
    have h3 := stb_time_mono g hi
    have h4 := stb_time_mono g (hi'.trans h₂.le)
    have h5 := (h.len r hr).2
    refine ⟨by rw [hβd]; unfold remVar; gcongr, ?_⟩
    have h6 : Real.exp (-gridTime g (k r)) ≤ Real.exp (2 * L₀) * Real.exp (-gridTime g i) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
    calc β = m.im ^ 2 * (1 / 𝔪) * Real.exp (-gridTime g (k r)) := by rw [hβd]; unfold remVar; ring
      _ ≤ m.im ^ 2 * (1 / 𝔪) * (Real.exp (2 * L₀) * Real.exp (-gridTime g i)) := by gcongr
      _ = _ := by rw [hκd]; unfold remVar; ring
  have hmi : ∀ i, (stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω r i).m = 𝔪 / m.im := fun i => by
    simp only [stageRunDataE, baseData]; field_simp
  have hdiag : ∀ i, k r ≤ i → i ≤ i₂ → ∀ v', 0 ≤ v' →
      ∀ x, (fixed_G (stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω r i) v' x x).im ≤ 2 * Cp :=
    fun i hi hi' v' hv' x => fixed_diag (hnd i hi hi').2.1.1 (hnd i hi hi').2.1.2.2.1 hv' x
  have hvhi := h.hv.2
  have hvle : v ≤ vhi := by
    rcases hv with rfl | ⟨⟨-, -, -, hv⟩, -⟩
    exacts [hvhi.le, hv]
  have hβY : β ≤ Θ ^ 2 := by
    have h3 : remVar (1 / 𝔪) (gridTime g (k r)) ≤ 1 := by
      unfold remVar
      have h4 := Real.exp_le_one_iff.2 (neg_nonpos.2 (stb_time_nonneg g (k r)))
      have h5 : 1 / 𝔪 ≤ 1 := by rw [div_le_one h𝔪0]; exact h.h𝔪
      nlinarith [Real.exp_pos (-gridTime g (k r))]
    calc β ≤ m.im ^ 2 * 1 := by rw [hβd]; gcongr
      _ ≤ Θ ^ 2 := by rw [mul_one]; exact pow_le_pow_left₀ hY.le h.hYΘ 2
  set b₀ := β / κ + v with hb₀d
  have hb₀ : 0 < b₀ := by positivity
  have hb₀' : b₀ ≤ Θ ^ 2 + vhi := by
    have : β / κ ≤ β := div_le_self hβ.le hκ
    linarith
  have herr := h.err
  rw [← stb_card] at herr
  have herr0 : 0 ≤ (tolχ + ϖ * Θ) * Fintype.card (Site l) := by
    have := h.hϖ.1; have := h.hϖ.2; positivity
  have herr2 : ((tolχ + ϖ * Θ) * Fintype.card (Site l)) ^ 2 * b₀ ≤ (Θ ^ 2)⁻¹ :=
    (mul_le_mul_of_nonneg_left hb₀' (sq_nonneg _)).trans herr.2.1
  -- the drift
  set ς := (Θ ^ 998)⁻¹ with hςd
  have hς0 : 0 < ς := by positivity
  have hς1 : ς ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hΘ1)
  set w := 13 * (2 * Cp) * (β * ς) + 2 * (2 * Cp) * Real.sqrt (β * v) with hwd
  have hV : ∀ i, k r ≤ i → i ≤ i₂ →
      fixed_Op (fixed_V (stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω r i) v) w := by
    intro i hi hi'
    obtain ⟨hsome, ⟨hN, hG, -, hJ, hVc, -⟩, -⟩ := hnd i hi hi'
    set d := stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω r i with hd
    have hmz : ∀ z, 0 ≤ d.mass z := fun z => by
      rw [fixed_mass hN.1.1 hN.1.2.1 (fixed_y_pos hN.1) z]
      exact div_nonneg (by positivity) (mul_pos hN.1.2.1 hN.1.1).le
    have hJ0 : 0 ≤ d.J 0 / d.m := div_nonneg (Real.iSup_nonneg fun x => Finset.sum_nonneg fun z _ =>
      mul_nonneg (mul_nonneg (hmz z) (by simp)) (sq_nonneg _)) hN.1.2.1.le
    have hsq : Real.sqrt (d.J 0 / d.m) ≤ (Θ ^ 1000)⁻¹ := by
      refine Real.sqrt_le_iff.2 ⟨inv_nonneg.2 (pow_nonneg hΘ0.le _), hJ.trans (le_of_eq ?_)⟩
      rw [inv_pow, ← pow_mul]
    have hu := (fixed_runStep.choose_spec.choose_spec.choose_spec.2.2.2 l (Ωs := Ωs) E 𝔪 𝔟 ρ W
      m g ℰ k ω r i hs h.hk h𝔪0 hY h.h𝔟 hi (lt_of_le_of_lt hi' h₂) h.hVY h.hYV h.hlV
      (h.hβV i (by omega)) h.hVm h.hρ h.hρW hsome hG).1
    have h3 : Θ * (Θ ^ 1000)⁻¹ ≤ ς := by
      rw [hςd, ← div_eq_mul_inv, div_le_iff₀ (by positivity), ← div_eq_inv_mul,
        le_div_iff₀ (by positivity), ← pow_succ']
      exact pow_le_pow_right₀ hΘ1 (by norm_num)
    have h4 := fixed_V_op hN (I₀ := 2 * Cp) (tu := ς) (tV := ς) hv0 (by linarith)
      (hdiag i hi hi' 0 le_rfl) (hdiag i hi hi' v hv0) hς0.le hς0.le
      (fun x => (hu x).trans (by
        calc fixed_CW * (d.J 0 / d.m) ≤ Θ * (Θ ^ 2000)⁻¹ :=
              mul_le_mul (by linarith) hJ hJ0 hΘ0.le
          _ ≤ ς ^ 2 := by
            rw [hςd, inv_pow, ← pow_mul, ← div_eq_mul_inv, div_le_iff₀ (by positivity),
              ← div_eq_inv_mul, le_div_iff₀ (by positivity), ← pow_succ']
            exact pow_le_pow_right₀ hΘ1 (by norm_num)))
      (fun f => (hVc f).trans (by
        have : Θ * Real.sqrt (d.J 0 / d.m) ≤ ς :=
          (mul_le_mul_of_nonneg_left hsq hΘ0.le).trans h3
        have h0 : 0 ≤ Θ * Real.sqrt (d.J 0 / d.m) := by positivity
        gcongr))
    refine fun f f' => (h4 f f').trans ?_
    have hdβ := (hβi i hi hi').1
    have hdβ0 : 0 < d.β := hN.1.1
    have h5 : Real.sqrt (2 * Cp) ≤ 2 * Cp := by
      rw [Real.sqrt_le_left (by linarith)]; nlinarith
    have h6 : 2 * d.β * ς + (6 * Real.sqrt (2 * Cp) * d.β * ς + 5 * d.β * ς ^ 2 +
        2 * (2 * Cp) * Real.sqrt (d.β * v)) ≤ w := by
      have e1 : 6 * Real.sqrt (2 * Cp) * d.β * ς ≤ 6 * (2 * Cp) * (β * ς) := by
        rw [mul_assoc (6 * Real.sqrt (2 * Cp))]; gcongr
      have e2 : 2 * d.β * ς ≤ 2 * (2 * Cp) * (β * ς) := by
        rw [mul_assoc 2]
        have : d.β * ς ≤ β * ς := by gcongr
        nlinarith [mul_pos hβ hς0]
      have e3 : 5 * d.β * ς ^ 2 ≤ 5 * (2 * Cp) * (β * ς) := by
        have : d.β * ς ^ 2 ≤ β * ς := by
          rw [sq, ← mul_assoc]
          have : d.β * ς ≤ β * ς := by gcongr
          nlinarith [mul_pos hdβ0 hς0]
        nlinarith [mul_pos hβ hς0]
      have e4 : 2 * (2 * Cp) * Real.sqrt (d.β * v) ≤ 2 * (2 * Cp) * Real.sqrt (β * v) := by gcongr
      rw [hwd]; linarith
    gcongr
  have hdr : Θ * (w * 64) ≤ b₀ := by
    have e1 : Θ * (13 * (2 * Cp) * (β * ς) * 64) ≤ β / κ := by
      rw [le_div_iff₀ (by positivity), hςd]
      have : 1664 * (Cp * κ) * Θ ^ 1 ≤ Θ ^ 998 := fs_pw hΘ1 (by rw [hκd]; linarith) (by norm_num)
      calc Θ * (13 * (2 * Cp) * (β * (Θ ^ 998)⁻¹) * 64) * κ =
          β * ((1664 * (Cp * κ) * Θ ^ 1) * (Θ ^ 998)⁻¹) := by ring
        _ ≤ β * (Θ ^ 998 * (Θ ^ 998)⁻¹) := by gcongr
        _ = β := by rw [mul_inv_cancel₀ (by positivity), mul_one]
    have e2 : Θ * (2 * (2 * Cp) * Real.sqrt (β * v) * 64) ≤ v := by
      rcases hv with rfl | ⟨-, hv⟩
      · simp
      · have h7 : Real.sqrt (β * v) ≤ v / Θ ^ 1000 := by
          refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
          rw [div_pow, ← pow_mul, le_div_iff₀ (by positivity)]
          calc β * v * Θ ^ (1000 * 2) = v * (Θ ^ 2000 * β) := by ring
            _ ≤ v ^ 2 := by rw [sq]; gcongr
        have h8 : 256 * Cp * Θ ^ 1 ≤ Θ ^ 1000 := fs_pw hΘ1 (by linarith) (by norm_num)
        calc _ = 256 * Cp * Θ ^ 1 * Real.sqrt (β * v) := by ring
          _ ≤ Θ ^ 1000 * (v / Θ ^ 1000) := by gcongr
          _ = v := by field_simp
    rw [hwd, hb₀d]; linarith
  -- the squares
  have hsq : ∀ i, k r ≤ i → i ≤ i₂ → ∀ f : Site l → ℝ, (∀ a, 0 ≤ f a) → ∑ a, f a ^ 2 ≤ 4 →
      ∑ a, f a ≤ Θ ^ 30 / (2 ^ e * β) →
      ∑ z, (∑ a, ‖fixed_G (stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω r i) v z a‖ ^ 2 * f a) ^ 2 ≤
        (1 / (Θ ^ 200 * β)) ^ 2 := by
    intro i hi hi' f hf h2 hsum
    obtain ⟨-, ⟨hN, -, -, -, -, hsmo⟩, -⟩ := hnd i hi hi'
    rcases hv with rfl | ⟨-, hv⟩
    · refine (fixed_sq_zero hN hCP (by positivity) hsmo hf hsum zero_le_two
        (h2.trans (by norm_num))).trans (pow_le_pow_left₀ ?_ ?_ 2)
      · have := hN.1.1
        have := h2e.le
        positivity
      · set d := stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω r i with hd
        obtain ⟨h3, h4⟩ := hβi i hi hi'
        have hdβ0 : 0 < d.β := hN.1.1
        have h5 : 2 / d.β ≤ κ / β := by
          rw [div_le_div_iff₀ hdβ0 hβ]; linarith
        have h6 : Real.sqrt (d.β / d.m) * (Θ ^ 30 / (2 ^ e * β)) ≤ 64 * Θ ^ 30 / Θ ^ 1000 := by
          rw [hmi, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
          have h7 : Real.sqrt (d.β / (𝔪 / m.im)) ≤ Real.sqrt (β / (𝔪 / m.im)) := by gcongr
          calc Real.sqrt (d.β / (𝔪 / m.im)) * Θ ^ 30 * Θ ^ 1000 ≤
                Θ ^ 30 * (Θ ^ 1000 * Real.sqrt (β / (𝔪 / m.im))) := by
                nlinarith [mul_le_mul_of_nonneg_left h7 (by positivity : 0 ≤ Θ ^ 30 * Θ ^ 1000)]
            _ ≤ Θ ^ 30 * (T * β) := by gcongr
            _ ≤ Θ ^ 30 * (64 * 2 ^ e * β) := by gcongr; linarith
            _ = _ := by ring
        have h8 : 128 * (κ * (1 + CP)) * Θ ^ 230 ≤ Θ ^ 1000 :=
          fs_pw hΘ1 (by rw [hκd]; linarith) (by norm_num)
        have h9 : (Θ ^ 2000)⁻¹ ≤ Θ ^ 30 / Θ ^ 1000 := by
          rw [inv_eq_one_div]
          exact div_le_div₀ (by positivity) (one_le_pow₀ hΘ1) (by positivity)
            (pow_le_pow_right₀ hΘ1 (by norm_num))
        calc _ ≤ κ / β * (CP * (64 * Θ ^ 30 / Θ ^ 1000) + Θ ^ 30 / Θ ^ 1000 * 2) := by gcongr
          _ ≤ κ / β * (128 * (1 + CP) * (Θ ^ 30 / Θ ^ 1000)) := by
            gcongr
            have : 0 ≤ Θ ^ 30 / Θ ^ 1000 := by positivity
            have e3 : 64 * Θ ^ 30 / Θ ^ 1000 = 64 * (Θ ^ 30 / Θ ^ 1000) := by ring
            rw [e3]
            nlinarith [mul_nonneg hCP this]
          _ = 1 / (Θ ^ 200 * β) * (128 * (κ * (1 + CP)) * Θ ^ 230 / Θ ^ 1000) := by
            field_simp
          _ ≤ 1 / (Θ ^ 200 * β) * 1 := by
            gcongr
            rw [div_le_one (by positivity)]; exact h8
          _ = _ := mul_one _
    · have hvp : 0 < v := (by positivity : (0 : ℝ) < Θ ^ 2000 * β).trans_le hv
      refine (fixed_sq_shift hN hvp (hdiag i hi hi' v hv0) f).trans ?_
      calc (2 * Cp / v) ^ 2 * ∑ a, f a ^ 2 ≤ (2 * Cp / v) ^ 2 * 4 := by gcongr
        _ = (4 * Cp / v) ^ 2 := by ring
        _ ≤ _ := by
          refine pow_le_pow_left₀ (by positivity) ?_ 2
          rw [div_le_div_iff₀ hvp (by positivity), one_mul]
          have : 4 * Cp * Θ ^ 200 ≤ Θ ^ 2000 := fs_pw hΘ1 (by linarith) (by norm_num)
          calc 4 * Cp * (Θ ^ 200 * β) = 4 * Cp * Θ ^ 200 * β := by ring
            _ ≤ Θ ^ 2000 * β := by gcongr
            _ ≤ v := hv
  have hvs : v ∈ fixed_vs l := by
    rcases hv with rfl | ⟨hv, -⟩
    · exact List.mem_cons_self
    · exact h.grid v hv
  refine fixed_mix_mono (fixed_tele (Θ := Θ) (tolχ := tolχ) (W := W) (ϖ := ϖ) (R := R)
    (κ := κ) (b₀ := b₀) (I₀ := 2 * Cp) (w := w) (η := 1 / 1000) (e := e) hs h.hk h𝔪0 hY h.h𝔟 h₁ h₂
    (by have := h.hN; omega) hvs hv0 hmem hω h.hVY h.hYV h.hlV
    (fun i hi => h.hβV i (by omega)) h.hVm h.hρ h.hρW (fun i hi hi' => (hnd i hi hi').1)
    (fun i hi hi' => (hnd i hi hi').2.1.2.1)
    (fun i _ hi' => hst i (by have := h.hN; omega)) h.hϖ.1 h.hϖ.2
    (fun i hi hi' => (hnd i hi hi').2.1.1) hκ (by linarith) (by rw [hκd]; linarith) hsm hR ?_ hb₀ ?_
    ?_ ?_ ?_ (fun i hi hi' => hdiag i hi hi' v hv0) (by positivity) hV hdr hsq
    (herr.1.trans h2eΘ) (herr2.trans h2eΘ)
    (herr2.trans (inv_le_one_of_one_le₀ (one_le_pow₀ hΘ1)))) (by linarith)
  · have h3 := stb_time_mono g h₂.le
    have h4 := (h.len r hr).2
    have h5 := Real.add_one_le_exp (2 * L₀)
    nlinarith
  · rw [hb₀d, mul_add, mul_div_cancel₀ _ (by positivity)]
    have : 0 ≤ κ * v := by positivity
    linarith
  · intro i hi hi'
    have h3 := (hβi i hi hi').2
    rw [hb₀d]
    have : β / κ ≤ (stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω r i).β / 2 := by
      rw [div_le_iff₀ (by positivity)]; linarith
    linarith
  · exact fun i hi hi' => fixed_form_mono (hnd i hi hi').2.2.1 (by linarith)
  · exact fun i hi hi' => fixed_mix_mono (hnd i hi hi').2.2.2 (by nlinarith)

end Incr

section Join

variable {l : ℕ} [NeZero l]

private theorem fs_mixLe_nonneg {c : Site l → ℝ} (hc : ∀ x, 0 < c x)
    {M : Matrix (Site l) (Site l) ℂ} {t : ℝ} (h : MixLe c M t) : 0 ≤ t := by
  classical
  have h1 := h (Pi.single 0 1)
  have h2 : 0 < wNorm (4 / 3) c (Pi.single 0 1) := by
    unfold wNorm
    refine Real.rpow_pos_of_pos (Finset.sum_pos' (fun a _ => ?_) ⟨0, Finset.mem_univ _, ?_⟩) _
    · exact mul_nonneg (Real.rpow_nonneg (hc a).le _) (Real.rpow_nonneg (norm_nonneg _) _)
    · rw [Pi.single_eq_same, norm_one, Real.one_rpow, mul_one]
      exact Real.rpow_pos_of_pos (hc 0) _
  have h3 : 0 ≤ wNorm 4 c (M *ᵥ Pi.single 0 1) := Real.rpow_nonneg (Finset.sum_nonneg fun a _ =>
    mul_nonneg (Real.rpow_nonneg (hc a).le _) (Real.rpow_nonneg (norm_nonneg _) _)) _
  exact nonneg_of_mul_nonneg_left (h3.trans h1) h2

private theorem fs_mix_diag {M : Matrix (Site l) (Site l) ℂ} {T c : ℝ}
    (h : fixed_Mix M T) (hT : 0 ≤ T) (hc : 0 ≤ c) {s : Site l → ℂ} (hs : ∀ x, ‖s x‖ ≤ c) :
    fixed_Mix (diagonal s * M * diagonal s) (c ^ 2 * T) := by
  intro g f
  have hN : ∀ u : Site l → ℂ, fixed_N (fun a => s a * u a) ≤ c * fixed_N u := fun u => by
    have h1 : ∑ a, ‖s a * u a‖ ^ (4 / 3 : ℝ) ≤ c ^ (4 / 3 : ℝ) * ∑ a, ‖u a‖ ^ (4 / 3 : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun a _ => ?_
      rw [norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
      have := hs a
      gcongr
    refine (Real.rpow_le_rpow (by positivity) h1 (by norm_num)).trans_eq ?_
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hc]
    norm_num [fixed_N]
  have e : g ⬝ᵥ ((diagonal s * M * diagonal s) *ᵥ f) =
      (fun a => s a * g a) ⬝ᵥ (M *ᵥ fun a => s a * f a) := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    have h1 : diagonal s *ᵥ f = fun a => s a * f a := funext fun a => mulVec_diagonal s f a
    rw [h1]
    exact Finset.sum_congr rfl fun a _ => by rw [mulVec_diagonal]; ring
  rw [e]
  calc _ ≤ T * fixed_N (fun a => s a * g a) * fixed_N (fun a => s a * f a) := h _ _
    _ ≤ T * (c * fixed_N g) * (c * fixed_N f) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (hN g) hT) (hN f) (fixed_N_nonneg _)
        (mul_nonneg hT (mul_nonneg hc (fixed_N_nonneg _)))
    _ = _ := by ring

/-- A join takes fixed-shift ratios `1/2` to ratios `5/8`: the jump of `C` is small in the mixed
norm and the jump of the passive resolvents is relatively small. -/
theorem fixed_join {dp d : RespData l} (hN : fixed_Near dp (1 / 1000))
    (hN' : fixed_Near d (1 / 1000)) (hm : d.m = dp.m) (hβ : d.β = dp.β) {ξ A S : ℝ}
    (hξ0 : 0 ≤ ξ) (hξ : ξ ≤ 1 / 100) (hS : 1 ≤ S) (hP : JumpPassive dp d ξ A) {q bS R' : ℝ}
    (hW : JumpWeighted' d.mass dp d ξ A q bS R') {vlo vhi : ℝ} (hvlo : 0 < vlo)
    (h0 : fixed_Mix (fixed_G dp 0) (1 / 2 * (A ^ 2 / Real.sqrt (dp.m * dp.β))))
    (hv : ∀ v ∈ dyadGrid vlo vhi, fixed_Form (fixed_G dp v)
      (1 / 2 * (S * (A ^ 2 / Real.sqrt (dp.m * dp.β))))) :
    fixed_Mix (fixed_G d 0) (5 / 8 * (A ^ 2 / Real.sqrt (dp.m * dp.β))) ∧
    ∀ v ∈ dyadGrid vlo vhi, fixed_Form (fixed_G d v)
      (5 / 8 * (S * (A ^ 2 / Real.sqrt (dp.m * dp.β)))) := by
  have hd := hN'.1
  have hκ : 0 < dp.m * dp.β := mul_pos hN.1.2.1 hN.1.1
  have hs : 0 < Real.sqrt (dp.m * dp.β) := Real.sqrt_pos.2 hκ
  set T := A ^ 2 / Real.sqrt (dp.m * dp.β) with hT
  have hT0 : 0 ≤ T := by positivity
  have hTs : Real.sqrt (dp.m * dp.β) * T = A ^ 2 := by rw [hT]; field_simp
  have hr := fixed_r_pos hN.1.1 (fixed_y_pos hN.1)
  have hr' := fixed_r_pos hd.1 (fixed_y_pos hd)
  constructor
  · obtain ⟨-, -, t₁, t₂, ht, h1, h2⟩ := hW
    have hmass : ∀ x, 0 < d.mass x := fun x => by
      rw [fixed_mass hd.1 hd.2.1 (fixed_y_pos hd) x]
      exact div_pos (pow_pos (hr' x) 4) (mul_pos hd.2.1 hd.1)
    have ht1 := fs_mixLe_nonneg hmass h1
    have ht2 := fs_mixLe_nonneg hmass (h2 {0} (Finset.singleton_nonempty _))
    set s : Site l → ℂ := fun x => ((fixed_r dp x / fixed_r d x : ℝ) : ℂ) with hsd
    have hs1 : ∀ x, ‖s x‖ ≤ 101 / 100 := by
      intro x
      rw [hsd, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (div_pos (hr x) (hr' x)),
        div_le_iff₀ (hr' x)]
      refine Real.sqrt_le_iff.2 ⟨by have := hr' x; positivity, ?_⟩
      have h3 := abs_le.1 (hN.2.2.2 x)
      have h4 := abs_le.1 (hN'.2.2.2 x)
      rw [mul_pow, fixed_r, Real.sq_sqrt (mul_pos hd.1 (fixed_y_pos hd x)).le, hβ]
      have := hN.1.1
      nlinarith
    have e1 : d.C - dp.C = diagonal (fun x => (fixed_r d x : ℂ)) *
        (fixed_G d 0 - diagonal s * fixed_G dp 0 * diagonal s) *
          diagonal fun x => (fixed_r d x : ℂ) := by
      rw [fixed_C_eq hd.1, fixed_C_eq hN.1.1, fixed_G_zero hd,
        fixed_G_zero hN.1]
      ext a b
      have ha : (fixed_r d a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hr' a).ne'
      have hb : (fixed_r d b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hr' b).ne'
      simp only [Matrix.sub_apply, mul_diagonal, diagonal_mul, hsd, Complex.ofReal_div]
      field_simp
    rw [e1, fixed_mixLe_iff (mul_pos hd.2.1 hd.1) hr'
      (fixed_mass hd.1 hd.2.1 (fixed_y_pos hd)) _ ht1, hm, hβ] at h1
    have h3 := fs_mix_diag h0 (by positivity) (by norm_num) hs1
    have h4 := fixed_mix_add h1 h3
    rw [sub_add_cancel] at h4
    refine fixed_mix_mono h4 ?_
    have h5 : t₁ / Real.sqrt (dp.m * dp.β) ≤ 1 / 100 * T := by
      rw [div_le_iff₀ hs, mul_assoc, mul_comm T, hTs]
      nlinarith [sq_nonneg A]
    nlinarith
  · intro v hv'
    have hv0 : 0 ≤ v := by obtain ⟨-, -, h, -⟩ := hv'; linarith
    have hβ0 := hN.1.1
    set w := 1 + v / dp.β with hw
    have hw1 : 1 ≤ w := by have : 0 ≤ v / dp.β := by positivity
                           linarith
    have hwβ : w * dp.β = dp.β + v := by rw [hw]; field_simp
    have h1 := fixed_passive_le hN hv0 hw1 hwβ.ge (by positivity) (hv v hv')
    rw [hwβ, div_self (by positivity)] at h1
    have h2 := (hP w hw1).2.1 _ h1
    have hw2 : w ^ (-(0.02 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hw1 (by norm_num)
    have hw3 : 0 ≤ w ^ (-(0.02 : ℝ)) := Real.rpow_nonneg (by linarith) _
    have h3 := fixed_form_passive hN' hv0 hw1 (by rw [hβ]; exact hwβ.le) (by positivity) h2
    rw [hβ, hwβ, div_self (by positivity), hm] at h3
    refine fixed_form_mono h3 ?_
    have h4 : (Real.sqrt (dp.m * dp.β) * (1 * (1 + 18 * (1 / 1000)) * (1 / 2 * (S * T))) *
        (1 + ξ) + ξ * A ^ 2 * w ^ (-(0.02 : ℝ))) / Real.sqrt (dp.m * dp.β) ≤
        (1018 / 2000 * (1 + ξ) + ξ) * (S * T) := by
      rw [div_le_iff₀ hs, ← hTs]
      have h5 : ξ * (Real.sqrt (dp.m * dp.β) * T) * w ^ (-(0.02 : ℝ)) ≤
          ξ * (Real.sqrt (dp.m * dp.β) * T) := mul_le_of_le_one_right (by positivity) hw2
      have h6 : ξ * (Real.sqrt (dp.m * dp.β) * T) ≤ ξ * (Real.sqrt (dp.m * dp.β) * (S * T)) := by
        gcongr; exact le_mul_of_one_le_left hT0 hS
      linarith
    have h7 : 0 ≤ S * T := by positivity
    calc _ = (1 + 18 * (1 / 1000)) * ((Real.sqrt (dp.m * dp.β) * (1 * (1 + 18 * (1 / 1000)) *
        (1 / 2 * (S * T))) * (1 + ξ) + ξ * A ^ 2 * w ^ (-(0.02 : ℝ))) /
          Real.sqrt (dp.m * dp.β)) := by ring
      _ ≤ (1 + 18 * (1 / 1000)) * ((1018 / 2000 * (1 + ξ) + ξ) * (S * T)) := by gcongr
      _ ≤ _ := by
        have h8 : 1018 / 2000 * (1 + ξ) + ξ ≤ 1 / 1.018 * (5 / 8) := by linarith
        nlinarith [mul_le_mul_of_nonneg_right h8 h7]

end Join

section StageLine

variable {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

private theorem fs_form_add {G G' : Matrix (Site l) (Site l) ℂ} {T t : ℝ}
    (h : fixed_Form G T) (h' : fixed_Mix (G' - G) t) : fixed_Form G' (T + t) := by
  intro f
  have h1 := fixed_form_of_mix h' f
  rw [Matrix.sub_mulVec, dotProduct_sub, Complex.sub_im] at h1
  linarith [h f]

variable {E 𝔪 𝔟 ρ : ℝ} {m : ℂ} {g : GridNodes n}
  {ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ} {k : ℕ → ℕ} {N : ℕ}
  {ω : GridSpace (Site l) n Ωs} {L₀ Θ W ϖ tolχ Cp CP vlo vhi : ℝ} {R : ℕ}

set_option maxHeartbeats 1000000 in
-- the four ranges of the shift share the node context
/-- The stage line: ratios `5/8` at the first node of a stage and ratios at most one before the node
`i₁` give ratios `3/4` at `i₁`, the incoming state of the next join included. -/
theorem fixed_stage (h : fixed_Env 𝔪 𝔟 ρ m g k N l L₀ Θ W ϖ tolχ Cp CP vlo vhi R)
    (hY : 0 < m.im) (hs : ∀ j ω, (ℰ j ω).IsSymm) (hst : ∀ i < n, fixed_Stp 𝔪 ρ W ϖ g ω i)
    {r i₁ : ℕ} (hr : r < N) (hω : ω ∈ fixed_T E 𝔪 𝔟 ρ m g k Θ R tolχ ℰ r) (h₁ : k r < i₁)
    (h₂ : i₁ ≤ k (r + 1)) {T S : ℝ} (hT : 1 ≤ Θ * T) (hS : Θ ^ 4000 ≤ S)
    (hTs : Θ ^ 1000 * (m.im ^ 2 * remVar (1 / 𝔪) (gridTime g (k r)) * T ^ 2) ≤ 1)
    (hU : Θ ^ 1000 * Real.sqrt (m.im ^ 2 * remVar (1 / 𝔪) (gridTime g (k r)) / (𝔪 / m.im)) ≤
      T * (m.im ^ 2 * remVar (1 / 𝔪) (gridTime g (k r))))
    (hnd : ∀ i, k r ≤ i → i < i₁ → (stageRunE E 𝔪 𝔟 ρ m g ℰ k ω r i).isSome ∧
      fixed_Nd m Θ Cp CP (stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω r i) ∧
      (∀ x, |(stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω r i).y x - 1| ≤ 1 / 2000) ∧
      fixed_Mix (fixed_G (stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω r i) 0) T ∧
      ∀ v ∈ dyadGrid vlo vhi,
        fixed_Form (fixed_G (stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω r i) v) (S * T))
    (h0 : fixed_Mix (fixed_G (stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω r (k r)) 0) (5 / 8 * T))
    (hv : ∀ v ∈ dyadGrid vlo vhi,
      fixed_Form (fixed_G (stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω r (k r)) v)
        (5 / 8 * (S * T))) :
    fixed_Near (stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω r i₁) (1 / 1000) ∧
    fixed_Mix (fixed_G (stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω r i₁) 0) (3 / 4 * T) ∧
    ∀ v ∈ dyadGrid vlo vhi,
      fixed_Form (fixed_G (stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω r i₁) v)
        (3 / 4 * (S * T)) := by
  obtain ⟨i₂, rfl⟩ : ∃ i₂, i₁ = i₂ + 1 := ⟨i₁ - 1, by omega⟩
  have h𝔪0 : 0 < 𝔪 := one_pos.trans_le h.h𝔪
  have hγ : (0 : ℝ) < 1 / 𝔪 := one_div_pos.2 h𝔪0
  have hrv : ∀ s, 0 < remVar (1 / 𝔪) s := fun s => mul_pos hγ (Real.exp_pos _)
  have hrN : k (r + 1) ≤ k N := h.hk.monotone (Nat.succ_le_of_lt hr)
  have hin : i₂ < n := by have := h.hN; omega
  have hstop := fixed_before hs h.hk (Nat.lt_succ_iff.1 h₁) h₂
    (fun i hi hi' => (hnd i hi (Nat.lt_succ_of_le hi')).1)
    (fun i hi hi' => (hnd i hi (Nat.lt_succ_of_le hi')).2.1.2.1)
  have hstp := hst i₂ hin (hω.1.1 i₂ (Nat.lt_succ_iff.1 h₁) (by omega) hin)
  obtain ⟨hsome₂, hnd₂, hy₂, hm₂, hf₂⟩ := hnd i₂ (Nat.lt_succ_iff.1 h₁) (Nat.lt_succ_self _)
  have hstep := (fixed_runStep.choose_spec.choose_spec.choose_spec.2.2.2 l (Ωs := Ωs) E 𝔪 𝔟 ρ W
      m g ℰ k ω r i₂ hs h.hk h𝔪0 hY h.h𝔟 (Nat.lt_succ_iff.1 h₁) h₂ h.hVY h.hYV h.hlV
      (h.hβV i₂ (by omega)) h.hVm h.hρ h.hρW hsome₂
      hnd₂.2.1).2.2 hin hstp.1
  obtain ⟨hsome₁, hν, hent⟩ := hstep
  set d : ℕ → RespData l := stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω r with hd
  set β := m.im ^ 2 * remVar (1 / 𝔪) (gridTime g (k r)) with hβd
  have hβ : 0 < β := mul_pos (pow_pos hY 2) (hrv _)
  -- the constants
  have hCW : 0 < fixed_CW := fixed_runStep.choose_spec.choose_spec.choose_spec.2.2.1
  have hCp := h.hCp
  have hL := h.hL₀
  have hexp : 1 ≤ Real.exp (2 * L₀) := Real.one_le_exp (by linarith)
  have hbig : 10 ^ 6 * (Real.exp (2 * L₀) * Cp) ≤ Θ := by
    refine le_trans ?_ h.big
    have h1 : 1 ≤ (1 + CP) * (1 + fixed_CW) := by nlinarith [h.hCP]
    nlinarith [mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ Real.exp (2 * L₀) * Cp)]
  have hb1 : 10 ^ 6 * Cp ≤ Θ := by nlinarith
  have hb2 : 10 ^ 6 * Real.exp (2 * L₀) ≤ Θ := by nlinarith
  have hΘ1 : 1 ≤ Θ := by linarith
  have hΘ0 : 0 < Θ := by linarith
  have hT0 : 0 < T := by
    by_contra hc
    nlinarith [not_lt.1 hc]
  have hS1 : 1 ≤ S := (one_le_pow₀ hΘ1).trans hS
  have hST : T ≤ S * T := le_mul_of_one_le_left hT0.le hS1
  -- one step
  have hcard : (Fintype.card (Site l) : ℝ) = (l : ℝ) ^ 2 := stb_card
  have hρT : ρ * Fintype.card (Site l) ≤ 1 / 32 * T := by
    rw [hcard]
    refine h.err.2.2.trans ?_
    rw [inv_le_iff_one_le_mul₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right (by linarith : 32 ≤ Θ) (mul_pos hΘ0 hT0).le]
  have hone : ∀ v, 0 ≤ v → fixed_Mix (fixed_G (d (i₂ + 1)) v - fixed_G (d i₂) v)
      (1 / 32 * T) := fun v hv =>
    fixed_mix_mono (fixed_mix_entry h.hρ.le fun a b => (hent v hv a b).1) hρT
  have hnear : fixed_Near (d (i₂ + 1)) (1 / 1000) := by
    refine ⟨rowNode_rootState E 𝔪 𝔟 ρ m g ℰ k ω hs h.hk h𝔪0 hY h.h𝔟 r (i₂ + 1) h₁.le h₂ hsome₁,
      by norm_num, by norm_num, fun x => ?_⟩
    have h1 : |(d (i₂ + 1)).y x - (d i₂).y x| ≤ ρ / m.im := by
      have := Complex.abs_im_le_norm ((d (i₂ + 1)).ν x - (d i₂).ν x)
      rw [Complex.sub_im] at this
      exact this.trans (hν x)
    have h2 : ρ / m.im ≤ 1 / 2000 := by
      rw [div_le_iff₀ hY]
      have hl : (1 : ℝ) ≤ (l : ℝ) ^ 2 :=
        one_le_pow₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne l))
      have h3 : ρ ≤ (Θ ^ 2)⁻¹ := (le_mul_of_one_le_right h.hρ.le hl).trans h.err.2.2
      refine h3.trans ?_
      rw [inv_le_iff_one_le_mul₀ (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_right (by linarith : 2000 ≤ Θ) (mul_pos hΘ0 hY).le,
        h.hYΘ']
    calc |(d (i₂ + 1)).y x - 1| = |((d (i₂ + 1)).y x - (d i₂).y x) + ((d i₂).y x - 1)| := by
          congr 1; ring
      _ ≤ 1 / 2000 + 1 / 2000 := (abs_add_le _ _).trans (add_le_add (h1.trans h2) (hy₂ x))
      _ = _ := by norm_num
  have hzero : fixed_Mix (fixed_G (d (i₂ + 1)) 0) (3 / 4 * T) := by
    have h1 := fixed_incr h hs hst hr hω (Nat.lt_succ_iff.1 h₁) h₂ (v := 0) (Or.inl rfl) hT hTs
      hU (fun i hi hi' => by
        obtain ⟨a1, a2, -, a3, -⟩ := hnd i hi (Nat.lt_succ_of_le hi')
        exact ⟨a1, a2, fixed_form_of_mix a3, fixed_mix_mono a3 (by nlinarith)⟩)
    have h2 := fixed_mix_add (fixed_mix_add h0 h1) (hone 0 le_rfl)
    have e : fixed_G (d (k r)) 0 + (fixed_G (d i₂) 0 - fixed_G (d (k r)) 0) +
        (fixed_G (d (i₂ + 1)) 0 - fixed_G (d i₂) 0) = fixed_G (d (i₂ + 1)) 0 := by
      abel
    rw [e] at h2
    exact fixed_mix_mono h2 (by linarith)
  refine ⟨hnear, hzero, fun v hvg => ?_⟩
  have hv0 : 0 < v := h.hv.1.trans_le hvg.choose_spec.2.1
  rcases le_or_gt v (Θ ^ 2000 * β) with hsmall | hlarge
  · -- small shifts
    have h1 := fixed_form_shift hnear le_rfl hv0.le (fixed_form_of_mix hzero)
    refine fixed_form_mono h1 ?_
    set b := (d (i₂ + 1)).β with hb
    have hb0 : 0 < b := hnear.1.1
    have h2 : β ≤ Real.exp (2 * L₀) * b := by
      change β ≤ Real.exp (2 * L₀) * (m.im ^ 2 * remVar (1 / 𝔪) (gridTime g (i₂ + 1)))
      have h3 : Real.exp (-gridTime g (k r)) ≤
          Real.exp (2 * L₀) * Real.exp (-gridTime g (i₂ + 1)) := by
        rw [← Real.exp_add]
        have := (h.len r hr).2
        have := stb_time_mono g h₂
        exact Real.exp_le_exp.2 (by linarith)
      calc β = m.im ^ 2 * (1 / 𝔪) * Real.exp (-gridTime g (k r)) := by
            rw [hβd]; unfold remVar; ring
        _ ≤ m.im ^ 2 * (1 / 𝔪) * (Real.exp (2 * L₀) * Real.exp (-gridTime g (i₂ + 1))) := by gcongr
        _ = _ := by unfold remVar; ring
    have h4 : (b + v) / (b + 0) ≤ 2 * Θ ^ 2001 := by
      rw [add_zero, div_le_iff₀ hb0]
      have h5 : v ≤ Θ ^ 2001 * b := by
        calc v ≤ Θ ^ 2000 * β := hsmall
          _ ≤ Θ ^ 2000 * (Θ * b) := by
            gcongr
            exact h2.trans (by gcongr; linarith)
          _ = Θ ^ 2001 * b := by ring
      have h6 : 1 * b ≤ Θ ^ 2001 * b := by gcongr; exact one_le_pow₀ hΘ1
      linarith
    have h7 : 4 * Θ ^ 2001 ≤ Θ ^ 4000 := fs_pw hΘ1 (by linarith) (by norm_num)
    calc _ ≤ 2 * Θ ^ 2001 * (1 + 18 * (1 / 1000)) * (3 / 4 * T) := by gcongr
      _ ≤ 4 * Θ ^ 2001 * (3 / 4 * T) := by
        have : 0 ≤ Θ ^ 2001 * T := by positivity
        nlinarith
      _ ≤ S * (3 / 4 * T) := by gcongr; exact h7.trans hS
      _ = _ := by ring
  rcases lt_or_ge 1 (Θ ^ 1000 * (β * (S * T) ^ 2)) with hbigT | hTv
  · -- large shifts with a large level
    have h1 := fixed_form_interp (fixed_res hnd₂.1.1 hv0.le) hv0
      (fun a => (by have := hnd₂.1.1.1; linarith :
        v ≤ (d i₂).β / 2 + v).trans (fixed_width_ge hnd₂.1 v a)) (by linarith)
      (fun a => fixed_diag hnd₂.1 hnd₂.2.2.1 hv0.le a)
    refine fixed_form_mono (fs_form_add h1 (hone v hv0.le)) ?_
    have h2 : Real.sqrt (2 * Cp / v) ≤ 1 / 2 * (S * T) := by
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      rw [div_le_iff₀ hv0]
      have h3 : 8 * Cp * Θ ^ 1000 ≤ Θ ^ 2000 := fs_pw hΘ1 (by linarith) (by norm_num)
      calc 2 * Cp = 2 * Cp * 1 := (mul_one _).symm
        _ ≤ 2 * Cp * (Θ ^ 1000 * (β * (S * T) ^ 2)) := by gcongr
        _ = 1 / 4 * (8 * Cp * Θ ^ 1000 * (β * (S * T) ^ 2)) := by ring
        _ ≤ 1 / 4 * (Θ ^ 2000 * (β * (S * T) ^ 2)) := by gcongr
        _ = (1 / 2 * (S * T)) ^ 2 * (Θ ^ 2000 * β) := by ring
        _ ≤ _ := by gcongr
    linarith
  · -- tested shifts
    obtain ⟨q, hq1, hq2, hq3⟩ := h.dyad
    have h1 := fixed_incr h hs hst hr hω (Nat.lt_succ_iff.1 h₁) h₂ (v := v) (T := S * T)
      (Or.inr ⟨hvg, hlarge.le⟩) (hT.trans (by gcongr)) hTv (hU.trans (by gcongr))
      (fun i hi hi' => by
        obtain ⟨a1, a2, -, -, a3⟩ := hnd i hi (Nat.lt_succ_of_le hi')
        refine ⟨a1, a2, a3 v hvg, fixed_mix_mono (fixed_full a2.1 h.hv.1 h.hv.2
          (by positivity) a3 q v hvg (hq1.trans_le (by gcongr; exact hvg.choose_spec.2.1))) ?_⟩
        have h2 : 2 / vhi ≤ 1 / 1024 * (S * T) := by
          rw [div_le_iff₀ h.hv.2]
          have h3 : 1 ≤ Θ * (S * T) := hT.trans (by gcongr)
          nlinarith [mul_le_mul_of_nonneg_left hq3 (by positivity : 0 ≤ S * T)]
        have h4 : (q : ℝ) * (S * T) ≤ Θ / 1024 * (S * T) := by gcongr; linarith
        have h5 : 1 / 1024 * (S * T) ≤ Θ / 1024 * (S * T) := by gcongr
        linarith)
    have h2 := fs_form_add (fs_form_add (hv v hvg) h1) (hone v hv0.le)
    exact fixed_form_mono h2 (by linarith)

end StageLine

end Anderson2D.Stage
