module

public import AndersonEdge.Stage.FixedShiftTest
public import AndersonEdge.Stage.UnitFrame
public import Anderson2D.Stage.FixedShift
public import AndersonEdge.Stage.StartSlope

/-!
# The fixed shifts along the warm stage at the edge (§18.3 [sec:mixture])

The stage line of the shifted resolvents, the tests of the fixed shifts and the fixed-shift unit
over every frame with the record `UnitFrame.OK`. The variance `γ` of the field is separate from
the size `𝔪`, with `γ𝔪 ≤ 1`, the ratio `K = 𝔪/Y` and `β_s = Y²γe^{−s}`; the level of a stage
start at time `s` is `A²/√(Kβ_s)`.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory Filter
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Warm Anderson2D.CommonJump Anderson2D.Stage
open scoped Topology

noncomputable section

namespace AndersonEdge

/-! ### The states of the runs -/

section

variable {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type}

/-- `K = 𝔪/Y` at a state of a run. -/
private theorem fsh_run_m (E 𝔪 γ 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n)
    (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
    (ω : GridSpace (Site l) n Ωs) (j i : ℕ) :
    (stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω j i).m = 𝔪 / m.im := by
  simp only [stageRunDataE, baseData]

/-- `β = Y²γe^{−s}` at a state of a run. -/
private theorem fsh_run_β (E 𝔪 γ 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n)
    (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
    (ω : GridSpace (Site l) n Ωs) (j i : ℕ) :
    (stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω j i).β = m.im ^ 2 * remVar γ (gridTime g i) := by
  simp only [stageRunDataE, baseData]

/-- `K = 𝔪/Y` at the incoming state of a join. -/
private theorem fsh_pre_m (E 𝔪 γ 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n)
    (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
    (ω : GridSpace (Site l) n Ωs) (j : ℕ) :
    (stagePreE E 𝔪 γ 𝔟 ρ m g ℰ k ω j).m = 𝔪 / m.im := by
  simp only [stagePreE, stagePreOfE, baseData]

/-- `β = Y²γe^{−s}` at the incoming state of a join. -/
private theorem fsh_pre_β (E 𝔪 γ 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n)
    (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
    (ω : GridSpace (Site l) n Ωs) (j : ℕ) :
    (stagePreE E 𝔪 γ 𝔟 ρ m g ℰ k ω j).β = m.im ^ 2 * remVar γ (gridTime g (k j)) := by
  simp only [stagePreE, stagePreOfE, baseData]

end

/-! ### The increment of a stage -/

section

variable {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

/-- Where the root exists and the state is good up to the node `i₂`, the stop is after `i₂`. -/
private theorem fsh_before {E 𝔪 γ 𝔟 ρ : ℝ} {m : ℂ} {g : GridNodes n}
    {ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ} {k : ℕ → ℕ}
    {ω : GridSpace (Site l) n Ωs} (hs : ∀ j ω, (ℰ j ω).IsSymm) (hk : StrictMono k)
    {r i₂ : ℕ} (h₁ : k r ≤ i₂) (h₂ : i₂ < k (r + 1))
    (hsome : ∀ i, k r ≤ i → i ≤ i₂ → (stageRunE E 𝔪 γ 𝔟 ρ m g ℰ k ω r i).isSome)
    (hgood : ∀ i, k r ≤ i → i ≤ i₂ → fixed_Good m (stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r i)) :
    i₂ - k r < stageStop (AndersonEdge.fixed_OK E 𝔪 γ 𝔟 ρ m g k (oneCell ℰ) ω) k r := by
  have hcE : stageCorrE (oneCell ℰ) = ℰ :=
    funext fun j => funext fun ω => stageCorrE_oneCell ℰ hs j ω
  have hOK : ∀ q, q ≤ i₂ - k r →
      AndersonEdge.fixed_OK E 𝔪 γ 𝔟 ρ m g k (oneCell ℰ) ω (k r + q) := by
    intro q hq
    have h1 : k r ≤ k r + q := Nat.le_add_right _ _
    have h3 : k r + q ≤ i₂ := by omega
    refine ⟨?_, ?_⟩
    · rw [AndersonEdge.stageRoot_eq_E, hcE,
        ← AndersonEdge.stageRunE_eq_root E 𝔪 γ 𝔟 ρ m g ℰ k hk ω r _ h1 (by omega)]
      exact hsome _ h1 h3
    · rw [AndersonEdge.stageData_eq_E, hcE,
        ← AndersonEdge.stageRunDataE_eq_data E 𝔪 γ 𝔟 ρ m g ℰ k hk ω r _ h1 (by omega)]
      exact hgood _ h1 h3
  exact (stepTestProb_lt_stop_iff _ k r (by omega)).2 hOK

/-- The increment of `G^v` between the first node and the node `i₂` of a stage has mixed norm at
most `3·2^e`, when the states of the stage obey the bounds of the level `2^e` and the tests hold
(§18.3 [sec:mixture]). -/
private theorem fsh_tele {E 𝔪 γ 𝔟 ρ : ℝ} {m : ℂ} {g : GridNodes n}
    {ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ} {k : ℕ → ℕ}
    {ω : GridSpace (Site l) n Ωs} (hs : ∀ j ω, (ℰ j ω).IsSymm) (hk : StrictMono k) (h𝔪 : 0 < 𝔪)
    (hγ : 0 < γ) (hY : 0 < m.im) (h𝔟 : 1 < 𝔟) {r i₂ : ℕ} (h₁ : k r ≤ i₂) (h₂ : i₂ < k (r + 1))
    (hn : i₂ ≤ n) {v : ℝ} (hv : v ∈ fixed_vs l) (hv0 : 0 ≤ v) {e : ℤ}
    (he : e ∈ Finset.Icc (-((l : ℤ) ^ 2)) ((l : ℤ) ^ 2)) {Θ tolχ W ϖ : ℝ} {R : ℕ}
    (hω : ω ∈ AndersonEdge.fixed_T E 𝔪 γ 𝔟 ρ m g k Θ R tolχ ℰ r) (hVY : W⁻¹ ≤ m.im)
    (hYV : m.im ≤ W) (hlV : (l : ℝ) ^ 2 ≤ W) (hβV : ∀ i ≤ i₂, (remVar γ (gridTime g i))⁻¹ ≤ W)
    (hVm : ‖m‖ + m.im + 2 / m.im ≤ W) (hρ : 0 < ρ)
    (hρW : ρ ≤ 1 / (1000 * (4 / 3)) * W ^ (-18 : ℝ))
    (hsome : ∀ i, k r ≤ i → i ≤ i₂ → (stageRunE E 𝔪 γ 𝔟 ρ m g ℰ k ω r i).isSome)
    (hgood : ∀ i, k r ≤ i → i ≤ i₂ → fixed_Good m (stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r i))
    (hstep : ∀ i, k r ≤ i → i < i₂ → (∀ y, |drawAt ω i y| ≤ g.stepVarN γ i ^ (-(1 / 12 : ℝ)))
      → ‖gridX g γ (i + 1) ω - gridX g γ i ω‖ + (gridTime g (i + 1) - gridTime g i) <
          1 / fixed_C₁ * W ^ (-fixed_A₁) * ρ ∧
        fixed_C₁ * W ^ fixed_A₁ * (‖gridX g γ (i + 1) ω - gridX g γ i ω‖ ^ 3 +
          (gridTime g (i + 1) - gridTime g i) ^ (3 / 2 : ℝ)) ≤
            ϖ * (gridTime g (i + 1) - gridTime g i)) (hϖ : 0 ≤ ϖ) (hχ : 0 ≤ tolχ)
    {κ b₀ I₀ w η : ℝ} (hnear : ∀ i, k r ≤ i → i ≤ i₂ →
      fixed_Near (stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r i) η)
    (hκ : 1 ≤ κ) (hI₀ : 1 ≤ I₀) (hΘ : 4096 * (κ * I₀) ≤ Θ)
    (hsm : Θ ^ 1000 * (m.im ^ 2 * remVar γ (gridTime g (k r)) * ((2 : ℝ) ^ e) ^ 2) ≤ 1)
    (hR : 2 * fixed_δ Θ (m.im ^ 2 * remVar γ (gridTime g (k r))) (2 ^ e) ^
      (-(1 / 3) : ℝ) ≤ 2 ^ R) (hlen : gridTime g i₂ - gridTime g (k r) ≤ Θ) (hb₀ : 0 < b₀)
    (hβb : m.im ^ 2 * remVar γ (gridTime g (k r)) ≤ κ * b₀)
    (hb : ∀ i, k r ≤ i → i ≤ i₂ → b₀ ≤ (stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r i).β / 2 + v)
    (hform : ∀ i, k r ≤ i → i ≤ i₂ →
      fixed_Form (fixed_G (stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r i) v) (64 * 2 ^ e))
    (hmix : ∀ i, k r ≤ i → i ≤ i₂ →
      fixed_Mix (fixed_G (stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r i) v) (Θ / 8 * 2 ^ e))
    (hd : ∀ i, k r ≤ i → i ≤ i₂ →
      ∀ a, (fixed_G (stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r i) v a a).im ≤ I₀)
    (hw : 0 ≤ w) (hV : ∀ i, k r ≤ i → i ≤ i₂ →
      fixed_Op (fixed_V (stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r i) v) w)
    (hdr : Θ * (w * 64) ≤ b₀)
    (hg : ∀ i, k r ≤ i → i ≤ i₂ → ∀ f : Site l → ℝ, (∀ a, 0 ≤ f a) → ∑ a, f a ^ 2 ≤ 4 →
      ∑ a, f a ≤ Θ ^ 30 / (2 ^ e * (m.im ^ 2 * remVar γ (gridTime g (k r)))) →
      ∑ z, (∑ a, ‖fixed_G (stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r i) v z a‖ ^ 2 * f a) ^ 2 ≤
        (1 / (Θ ^ 200 * (m.im ^ 2 * remVar γ (gridTime g (k r))))) ^ 2)
    (he1 : (tolχ + ϖ * Θ) * Fintype.card (Site l) ≤ 2 ^ e)
    (he2 : ((tolχ + ϖ * Θ) * Fintype.card (Site l)) ^ 2 * b₀ ≤ 2 ^ e)
    (he3 : ((tolχ + ϖ * Θ) * Fintype.card (Site l)) ^ 2 * b₀ ≤ 1) :
    fixed_Mix (fixed_G (stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r i₂) v -
      fixed_G (stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r (k r)) v) (3 * 2 ^ e) := by
  classical
  set d : ℕ → RespData l := stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r with hdd
  set F := stageObsFnE E 𝔪 γ 𝔟 ρ m g ℰ k ω r (fixed_X v) with hF
  set β := m.im ^ 2 * remVar γ (gridTime g (k r)) with hβd
  have hrv : ∀ s, 0 < remVar γ s := fun s => mul_pos hγ (Real.exp_pos _)
  have hβ : 0 < β := mul_pos (pow_pos hY 2) (hrv _)
  set Δ : ℕ → ℝ := fun i => gridTime g (i + 1) - gridTime g i with hΔd
  have hΔ0 : ∀ i, 0 ≤ Δ i := fun i => sub_nonneg.2 (stb_time_mono g (Nat.le_succ i))
  have hcE : stageCorrE (oneCell ℰ) = ℰ :=
    funext fun j => funext fun ω => stageCorrE_oneCell ℰ hs j ω
  have hobs : stageObsFn E 𝔪 γ 𝔟 ρ m g (oneCell ℰ) k ω r =
      stageObsFnE E 𝔪 γ 𝔟 ρ m g ℰ k ω r := by
    rw [AndersonEdge.stageObsFn_eq_E, hcE]
  have hrs := fun i hi hi' => fixed_runStep_at l E 𝔪 γ 𝔟 ρ W m g ℰ k ω r i hs hk h𝔪 hγ hY h𝔟 hi
    (lt_of_le_of_lt hi' h₂) hVY hYV hlV (hβV i hi') hVm hρ hρW (hsome i hi hi') (hgood i hi hi')
  have hstop := fsh_before hs hk h₁ h₂ hsome hgood
  obtain ⟨⟨hdraw, -, hchaos⟩, hST⟩ := hω
  set w' : ℕ → Site l → ℂ := fun i y => ((drawAt ω i y : ℝ) : ℂ) with hw'
  -- the pieces of one step
  set P : ℕ → Matrix (Site l) (Site l) ℂ := fun i => ((Real.sqrt (g.stepVarN γ i) : ℝ) : ℂ) •
    ∑ y, w' i y • of fun a b => fderiv ℝ (fun Z => F i Z a b) (gridX g γ i ω) (Pi.single y 1)
    with hP
  set X : ℕ → Site l → Site l → ℂ := fun i a b => ((g.stepVarN γ i / 2 : ℝ) : ℂ) *
    (w' i ⬝ᵥ (stageHess (F i) (gridX g γ i ω) a b *ᵥ w' i) -
      (stageHess (F i) (gridX g γ i ω) a b).trace) with hX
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
      (of fun a b => fderiv ℝ (fun Z => F i Z a b) (gridX g γ i ω) (Pi.single y 1)) =
        (-((Real.sqrt (remVar γ (gridTime g i)) : ℝ) : ℂ)⁻¹) •
          (fixed_G (d i) v * diagonal (fixed_p (d i) y) * fixed_G (d i) v) := by
    intro i hi hi' y
    ext a b
    have h3 := ((hrs i hi hi'.le).2.1 v hv0 a b).2.2 y
    have h4 : ((Real.sqrt (remVar γ (gridTime g i)) : ℝ) : ℂ) ≠ 0 :=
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
    have hq : ∀ i ∈ Finset.Ico (k r) i₂, ∀ y,
        AndersonEdge.fixed_q E 𝔪 γ 𝔟 ρ m g k (oneCell ℰ) r v
        (fixed_avg c) (fixed_avg c') i y ω = x ⬝ᵥ ((of fun a b => fderiv ℝ
          (fun Z => F i Z a b) (gridX g γ i ω) (Pi.single y 1)) *ᵥ x') := by
      intro i hi y
      obtain ⟨hi1, hi2⟩ := Finset.mem_Ico.1 hi
      have hc : k r ≤ i ∧
          i < k r + stageStop (AndersonEdge.fixed_OK E 𝔪 γ 𝔟 ρ m g k (oneCell ℰ) ω) k r :=
        ⟨hi1, by omega⟩
      unfold AndersonEdge.fixed_q AndersonEdge.stepTestBound_B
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
            set ri := remVar γ (gridTime g i) with hri
            have hri0 : 0 < ri := hrv _
            set f : Site l → ℂ := fun z => (∑ a, fixed_G (d i) v z a * x a) *
              ∑ a, fixed_G (d i) v z a * x' a with hf
            have hqn : ∀ y, ‖AndersonEdge.fixed_q E 𝔪 γ 𝔟 ρ m g k (oneCell ℰ) r v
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
            have hβi : (d i).β = m.im ^ 2 * ri := fsh_run_β E 𝔪 γ 𝔟 ρ m g ℰ k ω r i
            have h6 := (stb_stepVar g hγ.le i).2
            have h7 : ri ≤ remVar γ (gridTime g (k r)) := by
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

end

/-! ### The stage line -/

section

variable {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

private theorem fsh_pw {Θ c : ℝ} (h1 : 1 ≤ Θ) (hc : c ≤ Θ) {a b : ℕ} (h : a + 1 ≤ b) :
    c * Θ ^ a ≤ Θ ^ b := by
  calc c * Θ ^ a ≤ Θ * Θ ^ a := by gcongr
    _ = Θ ^ (a + 1) := by ring
    _ ≤ Θ ^ b := pow_le_pow_right₀ h1 h

private theorem fsh_form_add {G G' : Matrix (Site l) (Site l) ℂ} {T t : ℝ}
    (h : fixed_Form G T) (h' : fixed_Mix (G' - G) t) : fixed_Form G' (T + t) := by
  intro f
  have h1 := fixed_form_of_mix h' f
  rw [Matrix.sub_mulVec, dotProduct_sub, Complex.sub_im] at h1
  linarith [h f]

variable {E 𝔪 γ 𝔟 ρ : ℝ} {m : ℂ} {g : GridNodes n}
  {ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ} {k : ℕ → ℕ} {N : ℕ}
  {ω : GridSpace (Site l) n Ωs} {L₀ Θ W ϖ tolχ Cp CP vlo vhi : ℝ} {R : ℕ}

set_option maxHeartbeats 1000000 in
-- the width, drift and square bounds of all nodes share one context
/-- The increment of `G^v` along a stage is at most `3T/32`, for `v = 0` and for the large shifts,
when `T` is a level of the stage with `βT²` small (§18.3 [sec:mixture]). -/
private theorem fsh_incr (h : fixed_Env 𝔪 γ 𝔟 ρ m g k N l L₀ Θ W ϖ tolχ Cp CP vlo vhi R)
    (hs : ∀ j ω, (ℰ j ω).IsSymm) (hst : ∀ i < n, fixed_Stp γ ρ W ϖ g ω i) {r i₂ : ℕ}
    (hr : r < N) (hω : ω ∈ AndersonEdge.fixed_T E 𝔪 γ 𝔟 ρ m g k Θ R tolχ ℰ r) (h₁ : k r ≤ i₂)
    (h₂ : i₂ < k (r + 1)) {v T : ℝ} (hv : v = 0 ∨ v ∈ dyadGrid vlo vhi ∧
      Θ ^ 2000 * (m.im ^ 2 * remVar γ (gridTime g (k r))) ≤ v) (hT : 1 ≤ Θ * T)
    (hTs : Θ ^ 1000 * (m.im ^ 2 * remVar γ (gridTime g (k r)) * T ^ 2) ≤ 1)
    (hU : Θ ^ 1000 * Real.sqrt (m.im ^ 2 * remVar γ (gridTime g (k r)) / (𝔪 / m.im)) ≤
      T * (m.im ^ 2 * remVar γ (gridTime g (k r))))
    (hnd : ∀ i, k r ≤ i → i ≤ i₂ → (stageRunE E 𝔪 γ 𝔟 ρ m g ℰ k ω r i).isSome ∧
      fixed_Nd m Θ Cp CP (stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r i) ∧
      fixed_Form (fixed_G (stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r i) v) T ∧
      fixed_Mix (fixed_G (stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r i) v) (Θ / 512 * T)) :
    fixed_Mix (fixed_G (stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r i₂) v -
      fixed_G (stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r (k r)) v) (3 / 32 * T) := by
  classical
  have h𝔪0 : 0 < 𝔪 := one_pos.trans_le h.h𝔪
  have hγ : 0 < γ := h.hγ
  have hY : 0 < m.im := by
    by_contra hc
    have hl : (1 : ℝ) ≤ l := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne l)
    have hW : 0 < W := one_pos.trans_le ((one_le_pow₀ hl).trans h.hlV)
    exact hc ((inv_pos.2 hW).trans_le h.hVY)
  set β := m.im ^ 2 * remVar γ (gridTime g (k r)) with hβd
  have hrv : ∀ s, 0 < remVar γ s := fun s => mul_pos hγ (Real.exp_pos _)
  have hβ : 0 < β := mul_pos (pow_pos hY 2) (hrv _)
  set κ := 2 * Real.exp (2 * L₀) with hκd
  have hL := h.hL₀
  have hexp : 1 ≤ Real.exp (2 * L₀) := Real.one_le_exp (by linarith)
  have hκ : 1 ≤ κ := by linarith
  have hCW : 0 < fixed_CW :=
    Anderson2D.Stage.fixed_runStep.choose_spec.choose_spec.choose_spec.2.2.1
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
  have hβi : ∀ i, k r ≤ i → i ≤ i₂ → (stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r i).β ≤ β ∧
      β ≤ κ / 2 * (stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r i).β := by
    intro i hi hi'
    rw [fsh_run_β]
    have h3 := stb_time_mono g hi
    have h4 := stb_time_mono g (hi'.trans h₂.le)
    have h5 := (h.len r hr).2
    refine ⟨by rw [hβd]; unfold remVar; gcongr, ?_⟩
    have h6 : Real.exp (-gridTime g (k r)) ≤ Real.exp (2 * L₀) * Real.exp (-gridTime g i) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
    calc β = m.im ^ 2 * γ * Real.exp (-gridTime g (k r)) := by rw [hβd]; unfold remVar; ring
      _ ≤ m.im ^ 2 * γ * (Real.exp (2 * L₀) * Real.exp (-gridTime g i)) := by gcongr
      _ = _ := by rw [hκd]; unfold remVar; ring
  have hmi : ∀ i, (stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r i).m = 𝔪 / m.im := fun i =>
    fsh_run_m E 𝔪 γ 𝔟 ρ m g ℰ k ω r i
  have hdiag : ∀ i, k r ≤ i → i ≤ i₂ → ∀ v', 0 ≤ v' →
      ∀ x, (fixed_G (stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r i) v' x x).im ≤ 2 * Cp :=
    fun i hi hi' v' hv' x => fixed_diag (hnd i hi hi').2.1.1 (hnd i hi hi').2.1.2.2.1 hv' x
  have hvhi := h.hv.2
  have hvle : v ≤ vhi := by
    rcases hv with rfl | ⟨⟨-, -, -, hv⟩, -⟩
    exacts [hvhi.le, hv]
  have hβY : β ≤ Θ ^ 2 := by
    have h3 : remVar γ (gridTime g (k r)) ≤ 1 := by
      unfold remVar
      have h4 := Real.exp_le_one_iff.2 (neg_nonpos.2 (stb_time_nonneg g (k r)))
      have h5 : γ ≤ 1 := (le_mul_of_one_le_right hγ.le h.h𝔪).trans h.hγ𝔪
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
      fixed_Op (fixed_V (stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r i) v) w := by
    intro i hi hi'
    obtain ⟨hsome, ⟨hN, hG, -, hJ, hVc, -⟩, -⟩ := hnd i hi hi'
    set d := stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r i with hd
    have hmz : ∀ z, 0 ≤ d.mass z := fun z => by
      rw [fixed_mass hN.1.1 hN.1.2.1 (fixed_y_pos hN.1) z]
      exact div_nonneg (by positivity) (mul_pos hN.1.2.1 hN.1.1).le
    have hJ0 : 0 ≤ d.J 0 / d.m := div_nonneg (Real.iSup_nonneg fun x => Finset.sum_nonneg fun z _ =>
      mul_nonneg (mul_nonneg (hmz z) (by simp)) (sq_nonneg _)) hN.1.2.1.le
    have hsq : Real.sqrt (d.J 0 / d.m) ≤ (Θ ^ 1000)⁻¹ := by
      refine Real.sqrt_le_iff.2 ⟨inv_nonneg.2 (pow_nonneg hΘ0.le _), hJ.trans (le_of_eq ?_)⟩
      rw [inv_pow, ← pow_mul]
    have hu := (fixed_runStep_at l E 𝔪 γ 𝔟 ρ W m g ℰ k ω r i hs h.hk h𝔪0 hγ hY h.h𝔟 hi
      (lt_of_le_of_lt hi' h₂) h.hVY h.hYV h.hlV (h.hβV i (by omega)) h.hVm h.hρ h.hρW hsome hG).1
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
      have : 1664 * (Cp * κ) * Θ ^ 1 ≤ Θ ^ 998 := fsh_pw hΘ1 (by rw [hκd]; linarith) (by norm_num)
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
        have h8 : 256 * Cp * Θ ^ 1 ≤ Θ ^ 1000 := fsh_pw hΘ1 (by linarith) (by norm_num)
        calc _ = 256 * Cp * Θ ^ 1 * Real.sqrt (β * v) := by ring
          _ ≤ Θ ^ 1000 * (v / Θ ^ 1000) := by gcongr
          _ = v := by field_simp
    rw [hwd, hb₀d]; linarith
  -- the squares
  have hsq : ∀ i, k r ≤ i → i ≤ i₂ → ∀ f : Site l → ℝ, (∀ a, 0 ≤ f a) → ∑ a, f a ^ 2 ≤ 4 →
      ∑ a, f a ≤ Θ ^ 30 / (2 ^ e * β) →
      ∑ z, (∑ a, ‖fixed_G (stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r i) v z a‖ ^ 2 * f a) ^ 2 ≤
        (1 / (Θ ^ 200 * β)) ^ 2 := by
    intro i hi hi' f hf h2 hsum
    obtain ⟨-, ⟨hN, -, -, -, -, hsmo⟩, -⟩ := hnd i hi hi'
    rcases hv with rfl | ⟨-, hv⟩
    · refine (fixed_sq_zero hN hCP (by positivity) hsmo hf hsum zero_le_two
        (h2.trans (by norm_num))).trans (pow_le_pow_left₀ ?_ ?_ 2)
      · have := hN.1.1
        have := h2e.le
        positivity
      · have hdm : (stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r i).m = 𝔪 / m.im := hmi i
        set d := stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r i with hd
        obtain ⟨h3, h4⟩ := hβi i hi hi'
        have hdβ0 : 0 < d.β := hN.1.1
        have h5 : 2 / d.β ≤ κ / β := by
          rw [div_le_div_iff₀ hdβ0 hβ]; linarith
        have h6 : Real.sqrt (d.β / d.m) * (Θ ^ 30 / (2 ^ e * β)) ≤ 64 * Θ ^ 30 / Θ ^ 1000 := by
          rw [hdm, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
          have h7 : Real.sqrt (d.β / (𝔪 / m.im)) ≤ Real.sqrt (β / (𝔪 / m.im)) := by gcongr
          calc Real.sqrt (d.β / (𝔪 / m.im)) * Θ ^ 30 * Θ ^ 1000 ≤
                Θ ^ 30 * (Θ ^ 1000 * Real.sqrt (β / (𝔪 / m.im))) := by
                nlinarith [mul_le_mul_of_nonneg_left h7 (by positivity : 0 ≤ Θ ^ 30 * Θ ^ 1000)]
            _ ≤ Θ ^ 30 * (T * β) := by gcongr
            _ ≤ Θ ^ 30 * (64 * 2 ^ e * β) := by gcongr; linarith
            _ = _ := by ring
        have h8 : 128 * (κ * (1 + CP)) * Θ ^ 230 ≤ Θ ^ 1000 :=
          fsh_pw hΘ1 (by rw [hκd]; linarith) (by norm_num)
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
          have : 4 * Cp * Θ ^ 200 ≤ Θ ^ 2000 := fsh_pw hΘ1 (by linarith) (by norm_num)
          calc 4 * Cp * (Θ ^ 200 * β) = 4 * Cp * Θ ^ 200 * β := by ring
            _ ≤ Θ ^ 2000 * β := by gcongr
            _ ≤ v := hv
  have hvs : v ∈ fixed_vs l := by
    rcases hv with rfl | ⟨hv, -⟩
    · exact List.mem_cons_self
    · exact h.grid v hv
  refine fixed_mix_mono (fsh_tele (Θ := Θ) (tolχ := tolχ) (W := W) (ϖ := ϖ) (R := R)
    (κ := κ) (b₀ := b₀) (I₀ := 2 * Cp) (w := w) (η := 1 / 1000) (e := e) hs h.hk h𝔪0 hγ hY h.h𝔟
    h₁ h₂ (by have := h.hN; omega) hvs hv0 hmem hω h.hVY h.hYV h.hlV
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
    have : β / κ ≤ (stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r i).β / 2 := by
      rw [div_le_iff₀ (by positivity)]; linarith
    linarith
  · exact fun i hi hi' => fixed_form_mono (hnd i hi hi').2.2.1 (by linarith)
  · exact fun i hi hi' => fixed_mix_mono (hnd i hi hi').2.2.2 (by nlinarith)

end

section

variable {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]
variable {E 𝔪 γ 𝔟 ρ : ℝ} {m : ℂ} {g : GridNodes n}
  {ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ} {k : ℕ → ℕ} {N : ℕ}
  {ω : GridSpace (Site l) n Ωs} {L₀ Θ W ϖ tolχ Cp CP vlo vhi : ℝ} {R : ℕ}

set_option maxHeartbeats 1000000 in
-- the four ranges of the shift share the node context
/-- The stage line: ratios `5/8` at the first node of a stage and ratios at most one before the
node `i₁` give ratios `3/4` at `i₁`, the incoming state of the next join included. -/
theorem fixed_stage (h : fixed_Env 𝔪 γ 𝔟 ρ m g k N l L₀ Θ W ϖ tolχ Cp CP vlo vhi R)
    (hY : 0 < m.im) (hs : ∀ j ω, (ℰ j ω).IsSymm) (hst : ∀ i < n, fixed_Stp γ ρ W ϖ g ω i)
    {r i₁ : ℕ} (hr : r < N) (hω : ω ∈ fixed_T E 𝔪 γ 𝔟 ρ m g k Θ R tolχ ℰ r) (h₁ : k r < i₁)
    (h₂ : i₁ ≤ k (r + 1)) {T S : ℝ} (hT : 1 ≤ Θ * T) (hS : Θ ^ 4000 ≤ S)
    (hTs : Θ ^ 1000 * (m.im ^ 2 * remVar γ (gridTime g (k r)) * T ^ 2) ≤ 1)
    (hU : Θ ^ 1000 * Real.sqrt (m.im ^ 2 * remVar γ (gridTime g (k r)) / (𝔪 / m.im)) ≤
      T * (m.im ^ 2 * remVar γ (gridTime g (k r))))
    (hnd : ∀ i, k r ≤ i → i < i₁ → (stageRunE E 𝔪 γ 𝔟 ρ m g ℰ k ω r i).isSome ∧
      fixed_Nd m Θ Cp CP (stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r i) ∧
      (∀ x, |(stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r i).y x - 1| ≤ 1 / 2000) ∧
      fixed_Mix (fixed_G (stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r i) 0) T ∧
      ∀ v ∈ dyadGrid vlo vhi,
        fixed_Form (fixed_G (stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r i) v) (S * T))
    (h0 : fixed_Mix (fixed_G (stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r (k r)) 0) (5 / 8 * T))
    (hv : ∀ v ∈ dyadGrid vlo vhi,
      fixed_Form (fixed_G (stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r (k r)) v)
        (5 / 8 * (S * T))) :
    fixed_Near (stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r i₁) (1 / 1000) ∧
    fixed_Mix (fixed_G (stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r i₁) 0) (3 / 4 * T) ∧
    ∀ v ∈ dyadGrid vlo vhi,
      fixed_Form (fixed_G (stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r i₁) v)
        (3 / 4 * (S * T)) := by
  obtain ⟨i₂, rfl⟩ : ∃ i₂, i₁ = i₂ + 1 := ⟨i₁ - 1, by omega⟩
  have h𝔪0 : 0 < 𝔪 := one_pos.trans_le h.h𝔪
  have hγ : 0 < γ := h.hγ
  have hrv : ∀ s, 0 < remVar γ s := fun s => mul_pos hγ (Real.exp_pos _)
  have hrN : k (r + 1) ≤ k N := h.hk.monotone (Nat.succ_le_of_lt hr)
  have hin : i₂ < n := by have := h.hN; omega
  have hstop := fsh_before hs h.hk (Nat.lt_succ_iff.1 h₁) h₂
    (fun i hi hi' => (hnd i hi (Nat.lt_succ_of_le hi')).1)
    (fun i hi hi' => (hnd i hi (Nat.lt_succ_of_le hi')).2.1.2.1)
  have hstp := hst i₂ hin (hω.1.1 i₂ (Nat.lt_succ_iff.1 h₁) (by omega) hin)
  obtain ⟨hsome₂, hnd₂, hy₂, hm₂, hf₂⟩ := hnd i₂ (Nat.lt_succ_iff.1 h₁) (Nat.lt_succ_self _)
  have hstep := (fixed_runStep_at l E 𝔪 γ 𝔟 ρ W m g ℰ k ω r i₂ hs h.hk h𝔪0 hγ hY h.h𝔟
      (Nat.lt_succ_iff.1 h₁) h₂ h.hVY h.hYV h.hlV (h.hβV i₂ (by omega)) h.hVm h.hρ h.hρW hsome₂
      hnd₂.2.1).2.2 hin hstp.1
  obtain ⟨hsome₁, hν, hent⟩ := hstep
  set d : ℕ → RespData l := stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r with hd
  set β := m.im ^ 2 * remVar γ (gridTime g (k r)) with hβd
  have hβ : 0 < β := mul_pos (pow_pos hY 2) (hrv _)
  -- the constants
  have hCW : 0 < fixed_CW :=
    Anderson2D.Stage.fixed_runStep.choose_spec.choose_spec.choose_spec.2.2.1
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
    refine ⟨AndersonEdge.rowNode_rootState E 𝔪 γ 𝔟 ρ m g ℰ k ω hs h.hk hγ h𝔪0 hY h.h𝔟 r
      (i₂ + 1) h₁.le h₂ hsome₁, by norm_num, by norm_num, fun x => ?_⟩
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
    have h1 := fsh_incr h hs hst hr hω (Nat.lt_succ_iff.1 h₁) h₂ (v := 0) (Or.inl rfl) hT hTs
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
    have hbv : b = m.im ^ 2 * remVar γ (gridTime g (i₂ + 1)) :=
      fsh_run_β E 𝔪 γ 𝔟 ρ m g ℰ k ω r (i₂ + 1)
    have hb0 : 0 < b := hnear.1.1
    have h2 : β ≤ Real.exp (2 * L₀) * b := by
      rw [hbv]
      have h3 : Real.exp (-gridTime g (k r)) ≤
          Real.exp (2 * L₀) * Real.exp (-gridTime g (i₂ + 1)) := by
        rw [← Real.exp_add]
        have := (h.len r hr).2
        have := stb_time_mono g h₂
        exact Real.exp_le_exp.2 (by linarith)
      calc β = m.im ^ 2 * γ * Real.exp (-gridTime g (k r)) := by
            rw [hβd]; unfold remVar; ring
        _ ≤ m.im ^ 2 * γ * (Real.exp (2 * L₀) * Real.exp (-gridTime g (i₂ + 1))) := by gcongr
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
    have h7 : 4 * Θ ^ 2001 ≤ Θ ^ 4000 := fsh_pw hΘ1 (by linarith) (by norm_num)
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
    refine fixed_form_mono (fsh_form_add h1 (hone v hv0.le)) ?_
    have h2 : Real.sqrt (2 * Cp / v) ≤ 1 / 2 * (S * T) := by
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      rw [div_le_iff₀ hv0]
      have h3 : 8 * Cp * Θ ^ 1000 ≤ Θ ^ 2000 := fsh_pw hΘ1 (by linarith) (by norm_num)
      calc 2 * Cp = 2 * Cp * 1 := (mul_one _).symm
        _ ≤ 2 * Cp * (Θ ^ 1000 * (β * (S * T) ^ 2)) := by gcongr
        _ = 1 / 4 * (8 * Cp * Θ ^ 1000 * (β * (S * T) ^ 2)) := by ring
        _ ≤ 1 / 4 * (Θ ^ 2000 * (β * (S * T) ^ 2)) := by gcongr
        _ = (1 / 2 * (S * T)) ^ 2 * (Θ ^ 2000 * β) := by ring
        _ ≤ _ := by gcongr
    linarith
  · -- tested shifts
    obtain ⟨q, hq1, hq2, hq3⟩ := h.dyad
    have h1 := fsh_incr h hs hst hr hω (Nat.lt_succ_iff.1 h₁) h₂ (v := v) (T := S * T)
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
    have h2 := fsh_form_add (fsh_form_add (hv v hvg) h1) (hone v hv0.le)
    exact fixed_form_mono h2 (by linarith)

end

/-! ### The tests of the fixed shifts -/

/-- The entropy row: the number of averages of atoms of one level is absorbed by the Gaussian
bound of the scalar tests at that level. -/
private theorem fsh_union {Θ x c : ℝ} {M : ℕ} (hΘ : 2 ^ 30 ≤ Θ) (hc1 : 1 ≤ c)
    (hc : Real.log c ≤ Θ) (hx : Θ ^ 1000 ≤ x) (hM : (M : ℝ) ≤ 2 * (x / Θ ^ 150)) :
    c ^ (2 * M) * (4 * Real.exp (-(x / (524288 * Θ ^ 10)))) ≤ 4 * Real.exp (-Θ) := by
  have hΘ0 : 0 < Θ := by linarith [show (0 : ℝ) < 2 ^ 30 by norm_num]
  have hΘ1 : 1 ≤ Θ := by linarith [show (1 : ℝ) ≤ 2 ^ 30 by norm_num]
  have hx0 : 0 < x := (by positivity : (0 : ℝ) < Θ ^ 1000).trans_le hx
  have hl := Real.log_nonneg hc1
  have h1 : c ^ (2 * M) = Real.exp ((2 * M : ℕ) * Real.log c) := by
    rw [← Real.log_pow, Real.exp_log (by positivity)]
  have h2 : ((2 * M : ℕ) : ℝ) * Real.log c ≤ 4 * (x / Θ ^ 149) := by
    push_cast
    calc 2 * (M : ℝ) * Real.log c ≤ 2 * (2 * (x / Θ ^ 150)) * Θ := by gcongr
      _ = 4 * (x / Θ ^ 149) := by field_simp; ring
  have h3 : 4 * (x / Θ ^ 149) ≤ x / (2 * (524288 * Θ ^ 10)) := by
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
    have h4 : 4 * (2 * 524288) * Θ ^ 10 ≤ Θ ^ 149 := by
      calc 4 * (2 * 524288) * Θ ^ 10 ≤ Θ * Θ ^ 10 := by
            gcongr; exact le_trans (by norm_num) hΘ
        _ = Θ ^ 11 := by ring
        _ ≤ Θ ^ 149 := pow_le_pow_right₀ hΘ1 (by norm_num)
    nlinarith
  have h5 : Θ ≤ x / (2 * (524288 * Θ ^ 10)) := by
    rw [le_div_iff₀ (by positivity)]
    refine le_trans ?_ hx
    calc Θ * (2 * (524288 * Θ ^ 10)) = 1048576 * Θ ^ 11 := by ring
      _ ≤ Θ * Θ ^ 11 := by gcongr; exact le_trans (by norm_num) hΘ
      _ = Θ ^ 12 := by ring
      _ ≤ Θ ^ 1000 := pow_le_pow_right₀ hΘ1 (by norm_num)
  have h6 : x / (524288 * Θ ^ 10) = 2 * (x / (2 * (524288 * Θ ^ 10))) := by field_simp
  rw [h1, mul_left_comm, ← Real.exp_add]
  gcongr
  linarith

/-- The chaos row: the second-order sums of the shifts of the tests, at a variance `γ ≤ 1` and a
mesh `μ`. -/
private theorem fsh_chaos {L C A μ γ 𝔪 DS : ℝ} (h𝔪 : 1 ≤ 𝔪) (h𝔪L : 𝔪 ≤ L) (hC : 6144 * C ^ 2 ≤ 𝔪)
    (hC0 : 0 < C) (hDS : 0 ≤ DS) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hμ : μ ≤ L ^ (-(2 * A + 12 + DS))) :
    (2 * L + 2) * (L ^ 2 * (8 * (γ * μ * γ * L ^ 2 * (C * L ^ A) ^ 2) /
      (L ^ (-(3 : ℝ))) ^ 2)) ≤ 𝔪 ^ (-DS) / 192 := by
  have h𝔪0 : 0 < 𝔪 := by linarith
  have hL1 : 1 ≤ L := h𝔪.trans h𝔪L
  have hL0 : 0 < L := by linarith
  have e1 : (L ^ (-(3 : ℝ))) ^ 2 = L ^ (-(6 : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hL0.le]; norm_num
  have e2 : L ^ (1 + (2 : ℝ) + 2 + 2 * A + 6) * L ^ (-(2 * A + 12 + DS)) = L⁻¹ * L ^ (-DS) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hL0, ← Real.rpow_add hL0]; congr 1; ring
  have e3 : L * L ^ 2 * L ^ 2 * (L ^ A) ^ 2 / L ^ (-(6 : ℝ)) =
      L ^ (1 + (2 : ℝ) + 2 + 2 * A + 6) := by
    rw [Real.rpow_neg hL0.le, div_inv_eq_mul, Real.rpow_add hL0, Real.rpow_add hL0,
      Real.rpow_add hL0, Real.rpow_add hL0, Real.rpow_one, mul_comm 2 A, Real.rpow_mul hL0.le]
    norm_cast
  have h1 : L ^ (-DS) ≤ 𝔪 ^ (-DS) := Real.rpow_le_rpow_of_nonpos h𝔪0 h𝔪L (by linarith)
  have hp : 0 < L ^ A := Real.rpow_pos_of_pos hL0 _
  have hp6 : 0 < L ^ (-(6 : ℝ)) := Real.rpow_pos_of_pos hL0 _
  have hpD : 0 < 𝔪 ^ (-DS) := Real.rpow_pos_of_pos h𝔪0 _
  have hB0 : 0 ≤ L ^ (-(2 * A + 12 + DS)) := (Real.rpow_pos_of_pos hL0 _).le
  have hγμ : γ * μ * γ ≤ L ^ (-(2 * A + 12 + DS)) := by
    have h2 : γ * μ ≤ L ^ (-(2 * A + 12 + DS)) :=
      calc γ * μ ≤ γ * L ^ (-(2 * A + 12 + DS)) := mul_le_mul_of_nonneg_left hμ hγ0
        _ ≤ 1 * L ^ (-(2 * A + 12 + DS)) := mul_le_mul_of_nonneg_right hγ1 hB0
        _ = _ := one_mul _
    calc γ * μ * γ ≤ L ^ (-(2 * A + 12 + DS)) * γ := mul_le_mul_of_nonneg_right h2 hγ0
      _ ≤ L ^ (-(2 * A + 12 + DS)) * 1 := mul_le_mul_of_nonneg_left hγ1 hB0
      _ = _ := mul_one _
  have hXY : L ^ 2 * (8 * (γ * μ * γ * L ^ 2 * (C * L ^ A) ^ 2) / L ^ (-(6 : ℝ))) ≤
      L ^ 2 * (8 * (L ^ (-(2 * A + 12 + DS)) * L ^ 2 * (C * L ^ A) ^ 2) / L ^ (-(6 : ℝ))) := by
    gcongr
  rw [e1]
  calc (2 * L + 2) * (L ^ 2 * (8 * (γ * μ * γ * L ^ 2 * (C * L ^ A) ^ 2) / L ^ (-(6 : ℝ))))
      ≤ (2 * L + 2) * (L ^ 2 * (8 * (L ^ (-(2 * A + 12 + DS)) * L ^ 2 * (C * L ^ A) ^ 2) /
          L ^ (-(6 : ℝ)))) := mul_le_mul_of_nonneg_left hXY (by linarith)
    _ ≤ (2 * L + 2 * L) * (L ^ 2 * (8 * (L ^ (-(2 * A + 12 + DS)) * L ^ 2 * (C * L ^ A) ^ 2) /
          L ^ (-(6 : ℝ)))) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = 32 * C ^ 2 * (L * L ^ 2 * L ^ 2 * (L ^ A) ^ 2 / L ^ (-(6 : ℝ)) *
          L ^ (-(2 * A + 12 + DS))) := by ring
    _ = 32 * C ^ 2 * (L⁻¹ * L ^ (-DS)) := by rw [e3, e2]
    _ ≤ 32 * C ^ 2 * (𝔪⁻¹ * 𝔪 ^ (-DS)) := by gcongr
    _ = 32 * C ^ 2 / 𝔪 * 𝔪 ^ (-DS) := by ring
    _ ≤ 1 / 192 * 𝔪 ^ (-DS) := by
        refine mul_le_mul_of_nonneg_right ?_ hpD.le
        rw [div_le_iff₀ h𝔪0]; linarith
    _ = _ := by ring

section

variable {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

/-- The three failure rates of one stage: draws, second-order sums, scalar tests. -/
private theorem fsh_rates {𝔪 γ 𝔟 Θ K B₀ DS : ℝ} {g : GridNodes n} (hS : fixed_Size K 𝔪 𝔟 Θ)
    (hγ : 0 < γ) (hγ𝔪 : γ * 𝔪 ≤ 1) (hDS : 0 < DS) (hK1 : 2 ^ 30 ≤ K)
    (hK2 : 6144 * fixed_C₁ ^ 2 ≤ K) (hK3 : DS + 4 * B₀ + 10 ≤ K) (h𝔪L : 𝔪 ≤ (l : ℝ) ^ 2)
    (hlB : (l : ℝ) ≤ 𝔪 ^ (B₀ + 1))
    (hmesh : g.mesh ≤ ((l : ℝ) ^ 2) ^ (-(2 * fixed_A₁ + 12 + DS))) (a b : ℕ) :
    2 * Fintype.card (Site l) * (∑ i ∈ Finset.Ico a (min b n),
          Real.exp (-(g.stepVarN γ i ^ (-(1 / 6 : ℝ))) / 2)) +
        (2 * (l : ℝ) ^ 2 + 2) * (Fintype.card (Site l) ^ 2 *
          (8 * (γ * g.mesh * γ * Fintype.card (Site l) ^ 2 *
            (fixed_C₁ * ((l : ℝ) ^ 2) ^ fixed_A₁) ^ 2) / fixed_ϖ l ^ 2)) +
        (2 * (l : ℝ) ^ 2 + 2) * ((2 * (l : ℝ) ^ 2 + 1) * (4 * Real.exp (-Θ))) ≤
      𝔪 ^ (-DS) / 64 := by
  have h𝔪1 : 1 ≤ 𝔪 := by linarith [hS.h2]
  have h𝔪0 : 0 < 𝔪 := by linarith
  have hγ1 : γ ≤ 1 := (le_mul_of_one_le_right hγ.le h𝔪1).trans hγ𝔪
  have hΛ : 0 ≤ Real.log 𝔪 := Real.log_nonneg h𝔪1
  have hC1 : 1 ≤ fixed_C₁ := Anderson2D.Stage.fixed_runStep.choose_spec.choose_spec.choose_spec.1
  have hA1 : 18 ≤ fixed_A₁ :=
    Anderson2D.Stage.fixed_runStep.choose_spec.choose_spec.choose_spec.2.1
  have hdraw : 2 * Fintype.card (Site l) * ∑ i ∈ Finset.Ico a (min b n),
      Real.exp (-(g.stepVarN γ i ^ (-(1 / 6 : ℝ))) / 2) ≤ 𝔪 ^ (-DS) / 192 := by
    have h30 : (2 : ℝ) ^ 30 ≤ 𝔪 := hK1.trans hS.h𝔪
    have hC : 24 * (Nat.factorial 12 * 2 ^ 12 : ℝ) ≤ 𝔪 ^ 2 := by
      refine le_trans ?_ (pow_le_pow_left₀ (by norm_num) h30 2)
      norm_num [Nat.factorial]
    refine (AndersonEdge.stb_rate_draw (l := l) g hγ hγ𝔪 h𝔪1 (DS := DS + 1) hC h𝔪L hmesh
      (by linarith) (by linarith) a b).trans ?_
    have h1 : 𝔪 ^ (-(DS + 1)) = 𝔪 ^ (-DS) / 𝔪 := by
      rw [neg_add, Real.rpow_add h𝔪0, Real.rpow_neg_one, div_eq_mul_inv]
    rw [h1, div_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    have := mul_le_mul_of_nonneg_left (show (192 : ℝ) ≤ 𝔪 * 12 by linarith)
      (Real.rpow_nonneg h𝔪0.le (-DS))
    linarith
  have hchaos := fsh_chaos (L := (l : ℝ) ^ 2) (A := fixed_A₁) (γ := γ) h𝔪1 h𝔪L (hK2.trans hS.h𝔪)
    (by linarith) hDS.le hγ.le hγ1 hmesh
  have hent : (2 * (l : ℝ) ^ 2 + 2) * ((2 * (l : ℝ) ^ 2 + 1) * (4 * Real.exp (-Θ))) ≤
      𝔪 ^ (-DS) / 192 := by
    have h1 : Real.exp (-Θ) ≤ 𝔪 ^ (-(DS + 4 * B₀ + 10)) := by
      rw [Real.rpow_def_of_pos h𝔪0, Real.exp_le_exp]
      have h2 := hS.log
      have h3 := mul_le_mul_of_nonneg_right hK3 hΛ
      linarith
    have h2 : (l : ℝ) ^ 2 ≤ 𝔪 ^ (2 * B₀ + 2) := by
      refine (pow_le_pow_left₀ (Nat.cast_nonneg l) hlB 2).trans (le_of_eq ?_)
      rw [← Real.rpow_natCast, ← Real.rpow_mul h𝔪0.le]
      congr 1; push_cast; ring
    have h30 : (2 : ℝ) ^ 30 ≤ 𝔪 := hK1.trans hS.h𝔪
    have h4 : 𝔪 ^ (2 * B₀ + 2) * 𝔪 ^ (2 * B₀ + 2) * 𝔪 ^ (-(DS + 4 * B₀ + 10)) =
        𝔪 ^ (-DS) * 𝔪 ^ (-(6 : ℝ)) := by
      rw [← Real.rpow_add h𝔪0, ← Real.rpow_add h𝔪0, ← Real.rpow_add h𝔪0]
      congr 1; ring
    have h5 : 𝔪 ^ (-(6 : ℝ)) ≤ 1 / 9216 := by
      calc 𝔪 ^ (-(6 : ℝ)) ≤ 𝔪 ^ (-(1 : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le h𝔪1 (by norm_num)
        _ = 1 / 𝔪 := by rw [Real.rpow_neg_one, one_div]
        _ ≤ _ := one_div_le_one_div_of_le (by norm_num) (le_trans (by norm_num) h30)
    have hpD : 0 < 𝔪 ^ (-DS) := Real.rpow_pos_of_pos h𝔪0 _
    calc (2 * (l : ℝ) ^ 2 + 2) * ((2 * (l : ℝ) ^ 2 + 1) * (4 * Real.exp (-Θ))) ≤
          (4 * (l : ℝ) ^ 2) * ((3 * (l : ℝ) ^ 2) * (4 * Real.exp (-Θ))) := by
          have hl1 : (1 : ℝ) ≤ (l : ℝ) ^ 2 := h𝔪1.trans h𝔪L
          gcongr <;> linarith
      _ = 48 * ((l : ℝ) ^ 2 * (l : ℝ) ^ 2 * Real.exp (-Θ)) := by ring
      _ ≤ 48 * (𝔪 ^ (2 * B₀ + 2) * 𝔪 ^ (2 * B₀ + 2) * 𝔪 ^ (-(DS + 4 * B₀ + 10))) := by gcongr
      _ = 48 * (𝔪 ^ (-DS) * 𝔪 ^ (-(6 : ℝ))) := by rw [h4]
      _ ≤ 48 * (𝔪 ^ (-DS) * (1 / 9216)) := by gcongr
      _ = 𝔪 ^ (-DS) / 192 := by ring
  have hcard : (Fintype.card (Site l) : ℝ) = (l : ℝ) ^ 2 := stb_card
  rw [hcard] at hdraw ⊢
  unfold fixed_ϖ
  linarith

/-- The entropy condition of the scalar tests at one level, at the depth `⌈(2B₀+200)log 𝔪⌉`. -/
private theorem fsh_entropy {𝔪 𝔟 Θ K B₀ β : ℝ} (hS : fixed_Size K 𝔪 𝔟 Θ) (hB₀ : 0 ≤ B₀)
    (hK1 : 2 ^ 30 ≤ K) (hK3 : 4 * B₀ + 10 ≤ K) (hK4 : 2 * B₀ + 202 ≤ K)
    (hlB : (l : ℝ) ≤ 𝔪 ^ (B₀ + 1)) (hβ0 : 0 < β) (e : ℤ)
    (he : Θ ^ 1000 * (β * ((2 : ℝ) ^ e) ^ 2) ≤ 1) :
    (Fintype.card (fixed_Lab (AndersonEdge.fixed_R B₀ 𝔪) (Site l)) : ℝ) ^
        (2 * fixed_m Θ β (2 ^ e)) *
      (4 * Real.exp (-(1 / (524288 * (Θ ^ 10 * (β * ((2 : ℝ) ^ e) ^ 2)))))) ≤
      4 * Real.exp (-Θ) := by
  have h𝔪1 : 1 ≤ 𝔪 := by linarith [hS.h2]
  have h𝔪0 : 0 < 𝔪 := by linarith
  have hΛ : 0 ≤ Real.log 𝔪 := Real.log_nonneg h𝔪1
  have hK0 : 0 < K := by linarith [show (0 : ℝ) < 2 ^ 30 by norm_num]
  have hKΘ : K ≤ Θ := (le_add_of_nonneg_right (by positivity)).trans hS.log
  have hΘ0 : 0 < Θ := by linarith
  have h2e : (0 : ℝ) < 2 ^ e := by positivity
  have hy : 0 < β * ((2 : ℝ) ^ e) ^ 2 := by positivity
  have hx : Θ ^ 1000 ≤ 1 / (β * ((2 : ℝ) ^ e) ^ 2) := by rwa [le_div_iff₀ hy]
  have hc1 : (1 : ℝ) ≤ Fintype.card (fixed_Lab (AndersonEdge.fixed_R B₀ 𝔪) (Site l)) := by
    exact_mod_cast Fintype.card_pos
  have hlog : Real.log (Fintype.card (fixed_Lab (AndersonEdge.fixed_R B₀ 𝔪) (Site l))) ≤ Θ := by
    have h1 : (Fintype.card (fixed_Lab (AndersonEdge.fixed_R B₀ 𝔪) (Site l)) : ℝ) =
        2 * (AndersonEdge.fixed_R B₀ 𝔪 * (l : ℝ) ^ 2) + 1 := by
      rw [Fintype.card_option, Fintype.card_prod, Fintype.card_prod, Fintype.card_bool,
        Fintype.card_fin]
      push_cast
      rw [stb_card]
    have h2 : (l : ℝ) ^ 2 ≤ 𝔪 ^ (2 * B₀ + 2) := by
      refine (pow_le_pow_left₀ (Nat.cast_nonneg l) hlB 2).trans (le_of_eq ?_)
      rw [← Real.rpow_natCast, ← Real.rpow_mul h𝔪0.le]
      congr 1; push_cast; ring
    have h30 : (2 : ℝ) ^ 30 ≤ 𝔪 := hK1.trans hS.h𝔪
    have h3 : (AndersonEdge.fixed_R B₀ 𝔪 : ℝ) ≤ 𝔪 ^ 2 := by
      have h4 := (Nat.ceil_lt_add_one (mul_nonneg (by linarith : (0 : ℝ) ≤ 2 * B₀ + 200) hΛ)).le
      have h5 := Real.log_le_sub_one_of_pos h𝔪0
      have h6 : (2 * B₀ + 200) * Real.log 𝔪 ≤ (2 * B₀ + 200) * (𝔪 - 1) :=
        mul_le_mul_of_nonneg_left h5 (by linarith)
      have h7 : 2 * B₀ + 202 ≤ 𝔪 := hK4.trans hS.h𝔪
      have h8 : (2 * B₀ + 202) * 𝔪 ≤ 𝔪 * 𝔪 := mul_le_mul_of_nonneg_right h7 h𝔪0.le
      refine h4.trans ?_
      nlinarith
    have h6 : 2 * ((AndersonEdge.fixed_R B₀ 𝔪 : ℝ) * (l : ℝ) ^ 2) + 1 ≤ 𝔪 ^ (2 * B₀ + 5) := by
      have h7 : 𝔪 ^ (2 * B₀ + 5) = 𝔪 ^ 3 * 𝔪 ^ (2 * B₀ + 2) := by
        rw [← Real.rpow_natCast 𝔪 3, ← Real.rpow_add h𝔪0]; congr 1; push_cast; ring
      have h8 : 1 ≤ 𝔪 ^ (2 * B₀ + 2) := Real.one_le_rpow h𝔪1 (by linarith)
      rw [h7]
      calc 2 * ((AndersonEdge.fixed_R B₀ 𝔪 : ℝ) * (l : ℝ) ^ 2) + 1 ≤
            2 * (𝔪 ^ 2 * 𝔪 ^ (2 * B₀ + 2)) + 𝔪 ^ 2 * 𝔪 ^ (2 * B₀ + 2) := by
            have : 1 ≤ 𝔪 ^ 2 * 𝔪 ^ (2 * B₀ + 2) :=
              one_le_mul_of_one_le_of_one_le (one_le_pow₀ h𝔪1) h8
            gcongr
        _ = 3 * (𝔪 ^ 2 * 𝔪 ^ (2 * B₀ + 2)) := by ring
        _ ≤ 𝔪 * (𝔪 ^ 2 * 𝔪 ^ (2 * B₀ + 2)) := by gcongr; linarith
        _ = _ := by ring
    rw [h1]
    refine (Real.log_le_log (by positivity) h6).trans ?_
    rw [Real.log_rpow h𝔪0]
    have h9 := hS.log
    have := mul_le_mul_of_nonneg_right (show 2 * B₀ + 5 ≤ K by linarith) hΛ
    linarith
  have hM : (fixed_m Θ β (2 ^ e) : ℝ) ≤
      2 * (1 / (β * ((2 : ℝ) ^ e) ^ 2) / Θ ^ 150) := by
    have h1 : 1 / (Θ ^ 150 * (β * ((2 : ℝ) ^ e) ^ 2)) =
        1 / (β * ((2 : ℝ) ^ e) ^ 2) / Θ ^ 150 := by field_simp
    have h2 : 1 ≤ 1 / (β * ((2 : ℝ) ^ e) ^ 2) / Θ ^ 150 := by
      rw [le_div_iff₀ (by positivity), one_mul]
      exact (pow_le_pow_right₀ (by linarith [show (1 : ℝ) ≤ 2 ^ 30 by norm_num])
        (by norm_num)).trans hx
    unfold fixed_m
    rw [h1]
    have h3 := (Nat.ceil_lt_add_one (by linarith :
      0 ≤ 1 / (β * ((2 : ℝ) ^ e) ^ 2) / Θ ^ 150)).le
    linarith
  have h5 := fsh_union (hK1.trans hKΘ) hc1 hlog hx hM
  have h6 : 1 / (524288 * (Θ ^ 10 * (β * ((2 : ℝ) ^ e) ^ 2))) =
      1 / (β * ((2 : ℝ) ^ e) ^ 2) / (524288 * Θ ^ 10) := by field_simp
  rw [h6]
  exact h5

end

section

variable {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

/-- The tests of the fixed shifts are causal in the corrections, measurable for the past at the end
of their stage, and fail with conditional probability at most `𝔪^{−D_*}/64` (§18.3 [sec:mixture]).
-/
theorem fixed_tests (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)]
    {E 𝔪 γ 𝔟 ρ L₀ Θ Cp CP vlo vhi K B₀ DS CJ Cc : ℝ} {m : ℂ} {g : GridNodes n} {k : ℕ → ℕ} {N : ℕ}
    (h : fixed_Env 𝔪 γ 𝔟 ρ m g k N l L₀ Θ ((l : ℝ) ^ 2) (fixed_ϖ l) (fixed_ϖ l) Cp CP vlo vhi
      (fixed_R B₀ 𝔪)) (hS : fixed_Size K 𝔪 𝔟 Θ) (hY : 0 < m.im) (hB₀ : 0 ≤ B₀) (hDS : 0 < DS)
    (hK1 : 2 ^ 30 ≤ K) (hK2 : 6144 * fixed_C₁ ^ 2 ≤ K) (hK3 : DS + 4 * B₀ + 10 ≤ K)
    (hK4 : 2 * B₀ + 202 ≤ K)
    (hl : 𝔪 ^ 63 ≤ γ * (l : ℝ) ^ 2) (hlB : (l : ℝ) ≤ 𝔪 ^ (B₀ + 1))
    (hmesh : g.mesh ≤ ((l : ℝ) ^ 2) ^ (-(2 * fixed_A₁ + 12 + DS))) :
    StepTestsE (l := l) 𝔪 DS P k N (CorrHyp E 𝔪 γ 𝔟 ρ m g k N CJ Cc)
      (fixed_T E 𝔪 γ 𝔟 ρ m g k Θ (fixed_R B₀ 𝔪) (fixed_ϖ l)) := by
  have h𝔪2 := hS.h2
  have h𝔪1 := h.h𝔪
  have h𝔪0 : 0 < 𝔪 := by linarith
  have hγ : 0 < γ := h.hγ
  have hγ1 : γ ≤ 1 := (le_mul_of_one_le_right hγ.le h𝔪1).trans h.hγ𝔪
  have hΛ : 0 ≤ Real.log 𝔪 := Real.log_nonneg h𝔪1
  have hK0 : 0 < K := by linarith [show (0 : ℝ) < 2 ^ 30 by norm_num]
  have hKΘ : K ≤ Θ := (le_add_of_nonneg_right (by positivity)).trans hS.log
  have hΘ0 : 0 < Θ := by linarith
  have h𝔪L : 𝔪 ≤ (l : ℝ) ^ 2 :=
    (le_self_pow₀ h𝔪1 (by norm_num : (63 : ℕ) ≠ 0)).trans
      (hl.trans (mul_le_of_le_one_left (sq_nonneg _) hγ1))
  have hL1 : 1 ≤ (l : ℝ) ^ 2 := h𝔪1.trans h𝔪L
  have hL0 : 0 < (l : ℝ) ^ 2 := by linarith
  have hϖ0 : 0 < fixed_ϖ l := Real.rpow_pos_of_pos hL0 _
  have hrv : ∀ s, 0 < remVar γ s := fun s => mul_pos hγ (Real.exp_pos _)
  refine ⟨AndersonEdge.fixed_causal E 𝔪 γ 𝔟 ρ m g k h.hk Θ _ _, fun ℰ hℰ => ?_⟩
  have hs := hℰ.1.1
  have hme := hℰ.1.2
  have hcE : stageCorrE (oneCell ℰ) = ℰ :=
    funext fun j => funext fun ω => stageCorrE_oneCell ℰ hs j ω
  have hloc : ∀ r < N, ∀ X ∈ (fixed_vs l).map fixed_X, ∀ (ω : GridSpace (Site l) n Ωs) (i : ℕ),
      k r ≤ i →
      i < k r + stageStop (AndersonEdge.fixed_OK E 𝔪 γ 𝔟 ρ m g k (oneCell ℰ) ω) k r →
      ∀ a b : Site l,
      ContDiffAt ℝ 2 (fun Z => stageObsFn E 𝔪 γ 𝔟 ρ m g (oneCell ℰ) k ω r X i Z a b)
        (gridX g γ i ω) ∧
      ∀ y y' : Site l, ‖stageHess (stageObsFn E 𝔪 γ 𝔟 ρ m g (oneCell ℰ) k ω r X i)
        (gridX g γ i ω) a b y y'‖ ≤ fixed_C₁ * ((l : ℝ) ^ 2) ^ fixed_A₁ := by
    intro r hr X hX ω i h1 h2 a b
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hX
    have hv0 : 0 ≤ v := by
      rcases List.mem_cons.1 hv with rfl | hv
      · exact le_rfl
      · obtain ⟨e, -, rfl⟩ := List.mem_map.1 hv
        positivity
    have hkk := h.hk (Nat.lt_add_one r)
    have hτ := stepTestProb_stop_le (AndersonEdge.fixed_OK E 𝔪 γ 𝔟 ρ m g k (oneCell ℰ) ω) k r
    have h2' : i < k (r + 1) := by omega
    have hOK := stepTestProb_stop_ok (AndersonEdge.fixed_OK E 𝔪 γ 𝔟 ρ m g k (oneCell ℰ) ω) k r
      (r := i - k r) (by omega)
    rw [show k r + (i - k r) = i by omega] at hOK
    obtain ⟨hsome, hgood⟩ := hOK
    rw [AndersonEdge.stageRoot_eq_E, hcE,
      ← AndersonEdge.stageRunE_eq_root E 𝔪 γ 𝔟 ρ m g ℰ k h.hk ω r i h1 h2'] at hsome
    rw [AndersonEdge.stageData_eq_E, hcE,
      ← AndersonEdge.stageRunDataE_eq_data E 𝔪 γ 𝔟 ρ m g ℰ k h.hk ω r i h1 h2'] at hgood
    have h3 := fixed_runStep_at l E 𝔪 γ 𝔟 ρ ((l : ℝ) ^ 2) m g ℰ k ω r i hs h.hk h𝔪0 hγ hY h.h𝔟
      h1 h2' h.hVY h.hYV h.hlV (h.hβV i (h2'.le.trans (h.hk.monotone hr))) h.hVm h.hρ h.hρW
      hsome hgood
    have h4 := h3.2.1 v hv0 a b
    rw [AndersonEdge.stageObsFn_eq_E, hcE]
    exact ⟨h4.1, h4.2.1⟩
  refine ⟨fun r hr => AndersonEdge.fixed_T_meas h.hk hY.ne' hme r fun X hX ω i h1 h2 a b =>
    (hloc r hr X hX ω i h1 h2 a b).1, fun r hr => ?_⟩
  have hβ : 0 < m.im ^ 2 * remVar γ (gridTime g (k r)) := mul_pos (pow_pos hY 2) (hrv _)
  have hfail := AndersonEdge.fixed_T_fail P h.hk hY hγ h𝔪0 hΘ0 (R := fixed_R B₀ 𝔪) hϖ0 hme r
    (K := fixed_C₁ * ((l : ℝ) ^ 2) ^ fixed_A₁) (M := γ * g.mesh) (κ₀ := 4 * Real.exp (-Θ))
    (fun i => stb_stepVar_mesh g hγ.le i) (by positivity) hβ
    (fun X hX ω i h1 h2 a b => (hloc r hr X hX ω i h1 h2 a b).1)
    (fun X hX ω i h1 h2 a b y y' => (hloc r hr X hX ω i h1 h2 a b).2 y y') ?_
  · refine stb_jfb_le ?_ hfail
    exact fsh_rates hS hγ h.hγ𝔪 hDS hK1 hK2 hK3 h𝔪L hlB hmesh _ _
  · exact fun e he => fsh_entropy hS hB₀ hK1 (by linarith) hK4 hlB hβ e he

end

/-! ### The levels of the stage starts -/

/-- `√(Kβ_s) = √(Yγ𝔪)·e^{−s/2}`. -/
private theorem fsh_kb {𝔪 γ Y : ℝ} (hγ : 0 < γ) (h𝔪 : 0 < 𝔪) (hY : 0 < Y) (s : ℝ) :
    Real.sqrt (𝔪 / Y * (Y ^ 2 * remVar γ s)) = Real.sqrt (Y * γ * 𝔪) * Real.exp (-s / 2) := by
  have h1 : 𝔪 / Y * (Y ^ 2 * remVar γ s) = Y * γ * 𝔪 * Real.exp (-s / 2) ^ 2 := by
    rw [← Real.exp_natCast_mul]
    simp only [remVar]
    push_cast
    rw [show (2 : ℝ) * (-s / 2) = -s by ring]
    field_simp
  rw [h1, Real.sqrt_mul (by positivity), Real.sqrt_sq (Real.exp_pos _).le]

/-- The levels of a stage start satisfy the size conditions of the stage argument. -/
private theorem fsh_levels {K₀ 𝔪 γ 𝔟 Θ A As s : ℝ} {m : ℂ} (h : fixed_Size K₀ 𝔪 𝔟 Θ)
    (hK₀ : 16 ≤ K₀) (hγ : 0 < γ) (hγ𝔪 : γ * 𝔪 ≤ 1) (hY : 0 < m.im) (hYΘ : m.im ≤ Θ)
    (hs : 0 ≤ s) (hA : 𝔟 ^ aExp ≤ A) (hAs : A ≤ As)
    (hM : As ^ 4 ≤ 16 * (𝔪 / m.im) * 𝔟 ^ (-(dExp / 250))) :
    1 ≤ Θ * (A ^ 2 / Real.sqrt (𝔪 / m.im * (m.im ^ 2 * remVar γ s))) ∧
    Θ ^ 1000 * (m.im ^ 2 * remVar γ s *
      (A ^ 2 / Real.sqrt (𝔪 / m.im * (m.im ^ 2 * remVar γ s))) ^ 2) ≤ 1 ∧
    Θ ^ 1000 * Real.sqrt (m.im ^ 2 * remVar γ s / (𝔪 / m.im)) ≤
      A ^ 2 / Real.sqrt (𝔪 / m.im * (m.im ^ 2 * remVar γ s)) * (m.im ^ 2 * remVar γ s) := by
  have h𝔪0 : 0 < 𝔪 := by linarith [h.h2]
  have hK₀Θ : K₀ ≤ Θ := (le_add_of_nonneg_right
    (mul_nonneg (by linarith) (Real.log_nonneg (by linarith [h.h2])))).trans h.log
  have hΘ1 : 1 ≤ Θ := by linarith
  have hΘ0 : 0 < Θ := by linarith
  have hΘA : Θ ^ 4000 ≤ A := h.pos.trans hA
  have hA1 : 1 ≤ A := (one_le_pow₀ hΘ1).trans hΘA
  have hA0 : 0 < A := by linarith
  have hkb := fsh_kb hγ h𝔪0 hY s
  set β := m.im ^ 2 * remVar γ s with hβd
  have hβ : 0 < β := mul_pos (pow_pos hY 2) (mul_pos hγ (Real.exp_pos _))
  set K := 𝔪 / m.im with hKd
  have hK : 0 < K := div_pos h𝔪0 hY
  have hsq : 0 < Real.sqrt (K * β) := Real.sqrt_pos.2 (mul_pos hK hβ)
  have hsq2 : Real.sqrt (K * β) ^ 2 = K * β := Real.sq_sqrt (mul_pos hK hβ).le
  refine ⟨?_, ?_, ?_⟩
  · rw [mul_div_assoc', le_div_iff₀ hsq, one_mul, hkb]
    have h1 : m.im * γ * 𝔪 ≤ Θ ^ 2 := by
      refine le_trans ?_ (hYΘ.trans (le_self_pow₀ hΘ1 two_ne_zero))
      rw [mul_assoc]
      exact mul_le_of_le_one_right hY.le hγ𝔪
    calc Real.sqrt (m.im * γ * 𝔪) * Real.exp (-s / 2) ≤ Real.sqrt (Θ ^ 2) * 1 :=
          mul_le_mul (Real.sqrt_le_sqrt h1) (Real.exp_le_one_iff.2 (by linarith))
            (Real.exp_pos _).le (Real.sqrt_nonneg _)
      _ = Θ * 1 := by rw [Real.sqrt_sq hΘ0.le]
      _ ≤ Θ * A ^ 2 := by gcongr; exact one_le_pow₀ hA1
  · rw [div_pow, hsq2]
    have h1 : β * ((A ^ 2) ^ 2 / (K * β)) = A ^ 4 / K := by field_simp
    have h2 : A ^ 4 ≤ 16 * K * (Θ ^ 2000)⁻¹ := by
      refine (pow_le_pow_left₀ hA0.le hAs 4).trans (hM.trans ?_)
      have := h.neg (dExp / 250) (by norm_num [dExp])
      gcongr
    rw [h1]
    calc Θ ^ 1000 * (A ^ 4 / K) ≤ Θ ^ 1000 * (16 * K * (Θ ^ 2000)⁻¹ / K) := by gcongr
      _ = 16 * Θ ^ 1000 / Θ ^ 2000 := by field_simp
      _ ≤ 1 := by
          rw [div_le_one (by positivity)]
          calc 16 * Θ ^ 1000 ≤ Θ * Θ ^ 1000 := by gcongr; linarith
            _ = Θ ^ 1001 := by ring
            _ ≤ Θ ^ 2000 := pow_le_pow_right₀ hΘ1 (by norm_num)
  · have h1 : A ^ 2 / Real.sqrt (K * β) * β = A ^ 2 * Real.sqrt (β / K) := by
      rw [Real.sqrt_mul hK.le, Real.sqrt_div hβ.le]
      have h2 := Real.sqrt_pos.2 hK
      have h3 := Real.sqrt_pos.2 hβ
      have h4 := Real.mul_self_sqrt hβ.le
      field_simp
      nlinarith
    rw [h1]
    refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
    calc Θ ^ 1000 ≤ Θ ^ 4000 := pow_le_pow_right₀ hΘ1 (by norm_num)
      _ ≤ A := hΘA
      _ ≤ A ^ 2 := le_self_pow₀ hA1 two_ne_zero

/-- The change of the level between two times: the damping of `√β` beats the decay of `A²`. -/
private theorem fsh_level_decay {𝔪 γ A A' s s' : ℝ} {m : ℂ} (hγ : 0 < γ) (h𝔪 : 0 < 𝔪)
    (hY : 0 < m.im) (hA : 0 < A) (hss : s ≤ s') (hAA : A ≤ Real.exp ((s' - s) / 100) * A') :
    A ^ 2 / Real.sqrt (𝔪 / m.im * (m.im ^ 2 * remVar γ s)) ≤ Real.exp (-(12 / 25) * (s' - s)) *
      (A' ^ 2 / Real.sqrt (𝔪 / m.im * (m.im ^ 2 * remVar γ s'))) ∧
    Real.sqrt (𝔪 / m.im * (m.im ^ 2 * remVar γ s')) *
      (A ^ 2 / Real.sqrt (𝔪 / m.im * (m.im ^ 2 * remVar γ s))) ≤ A' ^ 2 := by
  have hA' : 0 < A' := by
    by_contra hc
    have := mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos ((s' - s) / 100)).le (not_lt.1 hc)
    linarith
  have hc0 : 0 < m.im * γ * 𝔪 := by positivity
  have hsY := Real.sqrt_pos.2 hc0
  have h2 : A ^ 2 ≤ Real.exp ((s' - s) / 50) * A' ^ 2 := by
    calc A ^ 2 ≤ (Real.exp ((s' - s) / 100) * A') ^ 2 := pow_le_pow_left₀ hA.le hAA 2
      _ = Real.exp ((s' - s) / 50) * A' ^ 2 := by
          rw [mul_pow, ← Real.exp_natCast_mul]; congr 2; push_cast; ring
  have key : Real.sqrt (m.im * γ * 𝔪) * Real.exp (-s' / 2) *
      (A ^ 2 / (Real.sqrt (m.im * γ * 𝔪) * Real.exp (-s / 2))) ≤
      Real.exp (-(12 / 25) * (s' - s)) * A' ^ 2 := by
    have e : Real.exp (-s' / 2) = Real.exp (-(1 / 2) * (s' - s)) * Real.exp (-s / 2) := by
      rw [← Real.exp_add]; congr 1; ring
    have e2 : Real.exp (-(12 / 25) * (s' - s)) =
        Real.exp (-(1 / 2) * (s' - s)) * Real.exp ((s' - s) / 50) := by
      rw [← Real.exp_add]; congr 1; ring
    have h3 := Real.exp_pos (-s / 2)
    calc _ = Real.exp (-(1 / 2) * (s' - s)) * A ^ 2 := by rw [e]; field_simp
      _ ≤ Real.exp (-(1 / 2) * (s' - s)) * (Real.exp ((s' - s) / 50) * A' ^ 2) := by gcongr
      _ = _ := by rw [e2]; ring
  have h3 := Real.exp_pos (-s' / 2)
  rw [fsh_kb hγ h𝔪 hY, fsh_kb hγ h𝔪 hY]
  refine ⟨?_, key.trans ?_⟩
  · rw [mul_div_assoc', le_div_iff₀ (by positivity), mul_comm]
    exact key
  · refine mul_le_of_le_one_left (by positivity) (Real.exp_le_one_iff.2 ?_)
    nlinarith

/-! ### The nodes of a stage -/

section

variable {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type}

private theorem fsh_ln_y {m : ℂ} (hY : 0 < m.im) {d : RespData l} {η : ℝ}
    (h : ∀ x, ‖d.ν x - m / (m.im : ℂ)‖ ≤ η) (x : Site l) : |d.y x - 1| ≤ η := by
  have h1 := (Complex.abs_im_le_norm _).trans (h x)
  rw [Complex.sub_im, Complex.div_ofReal_im, div_self hY.ne'] at h1
  exact h1

private theorem fsh_some {H0 : Matrix (Site l) (Site l) ℂ} {E 𝔪 γ Y : ℝ} {p : (Site l → ℝ) × ℝ}
    {ν : Option (Site l → ℂ)} (h : ∀ x, 0 < (baseData H0 E 𝔪 γ Y p (ν.getD 0)).y x) :
    ν.isSome := by
  cases ν with
  | some ν => rfl
  | none =>
    obtain ⟨x⟩ : Nonempty (Site l) := inferInstance
    have h1 := h x
    have h2 : (baseData H0 E 𝔪 γ Y p ((none : Option (Site l → ℂ)).getD 0)).y x = 0 := by
      simp [baseData, RespData.y]
    rw [h2] at h1
    exact absurd h1 (lt_irrefl _)

variable [∀ k, MeasurableSpace (Ωs k)]
variable {E 𝔪 γ 𝔟 ρ : ℝ} {m : ℂ} {g : GridNodes n}
  {ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ} {k : ℕ → ℕ} {N : ℕ}
  {ω : GridSpace (Site l) n Ωs}

/-- Across a join the root survives and the ratios grow from `1/2` to at most `5/8`. -/
private theorem fsh_at_join {K₀ Θ vlo vhi A : ℝ} (hS : fixed_Size K₀ 𝔪 𝔟 Θ) (hK₀ : 10 ^ 4 ≤ K₀)
    (hs : ∀ j ω, (ℰ j ω).IsSymm) (hk : StrictMono k) (hγ : 0 < γ) (hY : 0 < m.im)
    (hvlo : 0 < vlo) (r : ℕ)
    (hy : ∀ x, |(stagePreE E 𝔪 γ 𝔟 ρ m g ℰ k ω r).y x - 1| ≤ 1 / 2000)
    (hJ : fixed_Jn 𝔟 A (stagePreE E 𝔪 γ 𝔟 ρ m g ℰ k ω r)
      (stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r (k r)) (ℰ r ω))
    (h : fixed_Rt 𝔟 vlo vhi (1 / 2)
      (A ^ 2 / Real.sqrt (𝔪 / m.im * (m.im ^ 2 * remVar γ (gridTime g (k r)))))
      (stagePreE E 𝔪 γ 𝔟 ρ m g ℰ k ω r)) :
    (stageRunE E 𝔪 γ 𝔟 ρ m g ℰ k ω r (k r)).isSome ∧
    fixed_Near (stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r (k r)) (1 / 1000) ∧
    fixed_Rt 𝔟 vlo vhi (5 / 8)
      (A ^ 2 / Real.sqrt (𝔪 / m.im * (m.im ^ 2 * remVar γ (gridTime g (k r)))))
      (stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r (k r)) := by
  have h𝔪0 : 0 < 𝔪 := by linarith [hS.h2]
  have h𝔟0 : 0 < 𝔟 := one_pos.trans hS.h𝔟
  have hK₀Θ : K₀ ≤ Θ := (le_add_of_nonneg_right
    (mul_nonneg (by linarith) (Real.log_nonneg (by linarith [hS.h2])))).trans hS.log
  have hΘ1 : 1 ≤ Θ := by linarith
  have hΘ0 : 0 < Θ := by linarith
  have hsmall : (Θ ^ 2000)⁻¹ ≤ 1 / 10 ^ 4 := by
    rw [← one_div]
    exact one_div_le_one_div_of_le (by norm_num)
      ((hK₀.trans hK₀Θ).trans (le_self_pow₀ hΘ1 (by norm_num)))
  have ht : tStar 𝔟 ≤ 1 / 10 ^ 4 :=
    (hS.neg (bcExp - 50 * kwExp) (by norm_num [bcExp, kwExp])).trans hsmall
  have ht0 : 0 ≤ tStar 𝔟 := Real.rpow_nonneg h𝔟0.le _
  obtain ⟨hok, hP, q, bS, R', hW⟩ := hJ
  obtain ⟨hsome, hroot⟩ := AndersonEdge.fixed_pre_root (E := E) (𝔪 := 𝔪) (γ := γ) (𝔟 := 𝔟)
    (ρ := ρ) (m := m) (g := g) (ω := ω) hs hk hγ h𝔪0 hY hS.h𝔟 r
    fun x => (hy x).trans (by norm_num)
  have hpost := AndersonEdge.rowNode_post E 𝔪 γ 𝔟 ρ m g ℰ k ω r hsome hok
  have hrun : (stageRunE E 𝔪 γ 𝔟 ρ m g ℰ k ω r (k r)).isSome := by rw [hpost]; rfl
  have hYc : (m.im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hY.ne'
  have hν : ∀ x, (stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r (k r)).ν x =
      (jumpState (stagePreE E 𝔪 γ 𝔟 ρ m g ℰ k ω r) (ℰ r ω) (tStar 𝔟)).ν x := by
    intro x
    simp only [stageRunDataE, hpost, baseData, Option.getD_some]
    field_simp
  have hN' : fixed_Near (stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r (k r)) (1 / 1000) := by
    refine ⟨AndersonEdge.rowNode_rootState E 𝔪 γ 𝔟 ρ m g ℰ k ω hs hk hγ h𝔪0 hY hS.h𝔟 r (k r)
      le_rfl (hk.monotone (Nat.le_succ r)) hrun, by norm_num, by norm_num, fun x => ?_⟩
    have h1 := (Complex.abs_im_le_norm _).trans
      (rowNode_jump_nu (stagePreE E 𝔪 γ 𝔟 ρ m g ℰ k ω r) (ℰ r ω) hok x)
    rw [← hν, Complex.sub_im] at h1
    have h2 := abs_le.1 (hy x)
    have h3 : |(stagePreE E 𝔪 γ 𝔟 ρ m g ℰ k ω r).y x| ≤ 2 := abs_le.2 ⟨by linarith, by linarith⟩
    have h4 := h1.trans (mul_le_mul h3 ht ht0 (by norm_num))
    have h5 := abs_le.1 h4
    simp only [RespData.y] at h2 h5 ⊢
    refine abs_le.2 ⟨by linarith, by linarith⟩
  have hTe : A ^ 2 / Real.sqrt (𝔪 / m.im * (m.im ^ 2 * remVar γ (gridTime g (k r)))) =
      A ^ 2 / Real.sqrt ((stagePreE E 𝔪 γ 𝔟 ρ m g ℰ k ω r).m *
        (stagePreE E 𝔪 γ 𝔟 ρ m g ℰ k ω r).β) := by
    rw [fsh_pre_m, fsh_pre_β]
  unfold fixed_Rt at h ⊢
  rw [hTe] at h ⊢
  have hm : (stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r (k r)).m =
      (stagePreE E 𝔪 γ 𝔟 ρ m g ℰ k ω r).m :=
    (fsh_run_m E 𝔪 γ 𝔟 ρ m g ℰ k ω r (k r)).trans (fsh_pre_m E 𝔪 γ 𝔟 ρ m g ℰ k ω r).symm
  have hβ : (stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r (k r)).β =
      (stagePreE E 𝔪 γ 𝔟 ρ m g ℰ k ω r).β :=
    (fsh_run_β E 𝔪 γ 𝔟 ρ m g ℰ k ω r (k r)).trans (fsh_pre_β E 𝔪 γ 𝔟 ρ m g ℰ k ω r).symm
  exact ⟨hrun, hN', fixed_join ⟨hroot, by norm_num, by norm_num,
    fun x => (hy x).trans (by norm_num)⟩
    hN' hm hβ (Real.rpow_nonneg h𝔟0.le _)
    (((hS.neg bjExp (by norm_num [bjExp])).trans hsmall).trans (by norm_num))
    (Real.one_le_rpow hS.h𝔟.le (by norm_num [aExp])) hP hW hvlo h.1 h.2⟩

/-- Inside a stage the ratios stay below `3/4` as long as the bundle holds at the earlier nodes. -/
private theorem fsh_in_stage {K₀ L₀ Θ W ϖ tolχ Cp CP vlo vhi A : ℝ} {R : ℕ}
    (hS : fixed_Size K₀ 𝔪 𝔟 Θ) (hK₀ : 10 ^ 4 ≤ K₀)
    (h : fixed_Env 𝔪 γ 𝔟 ρ m g k N l L₀ Θ W ϖ tolχ Cp CP vlo vhi R) (hY : 0 < m.im)
    (hs : ∀ j ω, (ℰ j ω).IsSymm) (hst : ∀ i < n, fixed_Stp γ ρ W ϖ g ω i) {r : ℕ} (hr : r < N)
    (hω : ω ∈ AndersonEdge.fixed_T E 𝔪 γ 𝔟 ρ m g k Θ R tolχ ℰ r)
    (hT : 1 ≤ Θ * (A ^ 2 / Real.sqrt (𝔪 / m.im * (m.im ^ 2 * remVar γ (gridTime g (k r))))) ∧
      Θ ^ 1000 * (m.im ^ 2 * remVar γ (gridTime g (k r)) *
        (A ^ 2 / Real.sqrt (𝔪 / m.im * (m.im ^ 2 * remVar γ (gridTime g (k r))))) ^ 2) ≤ 1 ∧
      Θ ^ 1000 * Real.sqrt (m.im ^ 2 * remVar γ (gridTime g (k r)) / (𝔪 / m.im)) ≤
        A ^ 2 / Real.sqrt (𝔪 / m.im * (m.im ^ 2 * remVar γ (gridTime g (k r)))) *
          (m.im ^ 2 * remVar γ (gridTime g (k r))))
    (hy : ∀ x, |(stagePreE E 𝔪 γ 𝔟 ρ m g ℰ k ω r).y x - 1| ≤ 1 / 2000)
    (hJ : fixed_Jn 𝔟 A (stagePreE E 𝔪 γ 𝔟 ρ m g ℰ k ω r)
      (stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r (k r)) (ℰ r ω))
    (h2 : fixed_Rt 𝔟 vlo vhi (1 / 2)
      (A ^ 2 / Real.sqrt (𝔪 / m.im * (m.im ^ 2 * remVar γ (gridTime g (k r)))))
      (stagePreE E 𝔪 γ 𝔟 ρ m g ℰ k ω r)) :
    ∀ i, k r < i → i ≤ k (r + 1) →
      (∀ i', k r ≤ i' → i' < i → fixed_Ln m Θ Cp CP (stageDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω i')) →
      fixed_Near (stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r i) (1 / 1000) ∧
      fixed_Rt 𝔟 vlo vhi (3 / 4)
        (A ^ 2 / Real.sqrt (𝔪 / m.im * (m.im ^ 2 * remVar γ (gridTime g (k r)))))
        (stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r i) := by
  have h𝔪0 : 0 < 𝔪 := by linarith [hS.h2]
  have hγ : 0 < γ := h.hγ
  have hK₀Θ : K₀ ≤ Θ := (le_add_of_nonneg_right
    (mul_nonneg (by linarith) (Real.log_nonneg (by linarith [hS.h2])))).trans hS.log
  have hΘ0 : 0 < Θ := by linarith
  obtain ⟨hrun, hN', h58⟩ := fsh_at_join hS hK₀ hs h.hk hγ hY h.hv.1 r hy hJ h2
  set T := A ^ 2 / Real.sqrt (𝔪 / m.im * (m.im ^ 2 * remVar γ (gridTime g (k r)))) with hTd
  have hT0 : 0 ≤ T := div_nonneg (sq_nonneg _) (Real.sqrt_nonneg _)
  have hS0 : 0 ≤ 𝔟 ^ aExp * T :=
    mul_nonneg (Real.rpow_nonneg (one_pos.trans hS.h𝔟).le _) hT0
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro h₁ h₂ hB
    refine fixed_stage h hY hs hst hr hω h₁ h₂ hT.1 hS.pos hT.2.1 hT.2.2 (fun i' h3 h4 => ?_)
      h58.1 h58.2
    have h5 : i' < k (r + 1) := h4.trans_le h₂
    have hln := hB i' h3 h4
    rw [← AndersonEdge.stageRunDataE_eq_data E 𝔪 γ 𝔟 ρ m g ℰ k h.hk ω r i' h3 h5] at hln
    have hsome : (stageRunE E 𝔪 γ 𝔟 ρ m g ℰ k ω r i').isSome :=
      fsh_some (H0 := stageBaseE m.im ℰ ω (r + 1)) (E := E) (𝔪 := 𝔪) (γ := γ) (Y := m.im)
        (p := (gridX g γ i' ω, gridTime g i')) fun x => by
          have := (abs_le.1 (fsh_ln_y hY hln.1 x)).1
          simp only [stageRunDataE] at this ⊢
          linarith
    have hroot := AndersonEdge.rowNode_rootState E 𝔪 γ 𝔟 ρ m g ℰ k ω hs h.hk hγ h𝔪0 hY hS.h𝔟 r
      i' h3 h5.le hsome
    refine ⟨hsome, fixed_ln_nd hY hln hroot, fsh_ln_y hY hln.1, ?_⟩
    rcases h3.eq_or_lt with h6 | h6
    · rw [← h6]
      exact ⟨fixed_mix_mono h58.1 (by linarith), fun v hv => fixed_form_mono (h58.2 v hv)
        (by linarith)⟩
    · have h7 := (ih i' h4 h6 h5.le fun i'' h8 h9 => hB i'' h8 (h9.trans h4)).2
      exact ⟨fixed_mix_mono h7.1 (by linarith), fun v hv => fixed_form_mono (h7.2 v hv)
        (by linarith)⟩

end

/-! ### The lines of the unit along a history -/

section

variable {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

/-- A state with ratios at most `θ ≤ 1` against its own or an earlier stage start satisfies the
fixed-shift line. -/
private theorem fsh_ratio {d₀ d : RespData l} {𝔪 γ 𝔟 vlo vhi θ θ' a s : ℝ} {m : ℂ}
    (h₀ : RootState d₀) (hd : RootState d) (hm : d₀.m = 𝔪 / m.im)
    (hβ : d₀.β = m.im ^ 2 * remVar γ s) (h𝔟 : 0 < 𝔟) (hvlo : 0 < vlo) (hθ : 0 ≤ θ)
    (hθ' : θ ≤ θ')
    (h : fixed_Rt 𝔟 vlo vhi θ (a ^ 2 / Real.sqrt (𝔪 / m.im * (m.im ^ 2 * remVar γ s))) d) :
    FixedRatioLine d₀ d 𝔟 (a ^ 2) θ' vlo vhi := by
  have hT0 : 0 ≤ a ^ 2 / Real.sqrt (𝔪 / m.im * (m.im ^ 2 * remVar γ s)) :=
    div_nonneg (sq_nonneg _) (Real.sqrt_nonneg _)
  have hS0 : 0 ≤ 𝔟 ^ aExp * (a ^ 2 / Real.sqrt (𝔪 / m.im * (m.im ^ 2 * remVar γ s))) :=
    mul_nonneg (Real.rpow_nonneg h𝔟.le _) hT0
  rw [fixed_ratio_iff h₀ hd (mul_nonneg (hθ.trans hθ') (sq_nonneg _)) h𝔟.le, hm, hβ]
  refine ⟨fixed_mix_mono h.1 (mul_le_mul_of_nonneg_right hθ' hT0), fun v hv => ?_⟩
  have hv0 : 0 ≤ v := by obtain ⟨-, -, h1, -⟩ := hv; linarith
  refine fixed_imPart_of_form (fixed_res hd hv0) (fixed_form_mono (h.2 v hv) ?_)
  refine (mul_le_mul_of_nonneg_right hθ' hS0).trans_eq ?_
  ring

private theorem fsh_ratio_rt {d₀ d : RespData l} {𝔪 γ 𝔟 vlo vhi θ a s : ℝ} {m : ℂ}
    (h₀ : RootState d₀) (hd : RootState d) (hm : d₀.m = 𝔪 / m.im)
    (hβ : d₀.β = m.im ^ 2 * remVar γ s) (h𝔟 : 0 < 𝔟) (hθ : 0 ≤ θ)
    (h : FixedRatioLine d₀ d 𝔟 (a ^ 2) θ vlo vhi) :
    fixed_Rt 𝔟 vlo vhi θ (a ^ 2 / Real.sqrt (𝔪 / m.im * (m.im ^ 2 * remVar γ s))) d := by
  rw [fixed_ratio_iff h₀ hd (mul_nonneg hθ (sq_nonneg _)) h𝔟.le, hm, hβ] at h
  refine ⟨h.1, fun v hv => ?_⟩
  refine fixed_form_mono (fixed_form_of_imPart (h.2 v hv)) (le_of_eq ?_)
  ring

set_option maxHeartbeats 1000000 in
-- the induction over the joins and the node lines share one history
/-- The two lines of the fixed shifts at a node or an incoming state of stage `r`, along one
history of the process with its tests, joins, levels and the ratios at most `1/2` at the state
before the first join. -/
private theorem fsh_lines {K₀ L₀ Θ Cp CP vlo vhi : ℝ} {R : ℕ} {A : ℝ → ℝ} {E 𝔪 γ 𝔟 ρ : ℝ}
    {m : ℂ} {g : GridNodes n}
    {ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ} {k : ℕ → ℕ} {N : ℕ}
    {ω : GridSpace (Site l) n Ωs} {j : ℕ} (hS : fixed_Size K₀ 𝔪 𝔟 Θ) (hK₀ : 10 ^ 4 ≤ K₀)
    (henv : fixed_Env 𝔪 γ 𝔟 ρ m g k N l L₀ Θ ((l : ℝ) ^ 2) (fixed_ϖ l) (fixed_ϖ l) Cp CP vlo
      vhi R) (hL₀ : 2 ≤ L₀) (hY : 0 < m.im) (hCP : 4 ≤ CP) (hsym : ∀ j ω, (ℰ j ω).IsSymm)
    (hstp : ∀ i < n, fixed_Stp γ ρ ((l : ℝ) ^ 2) (fixed_ϖ l) g ω i) (hj : j < N)
    (htests : ∀ r ≤ j, ω ∈ AndersonEdge.fixed_T E 𝔪 γ 𝔟 ρ m g k Θ R (fixed_ϖ l) ℰ r)
    (hjoins : ∀ r ≤ j + 1, fixed_Jn 𝔟 (A (gridTime g (k r))) (stagePreE E 𝔪 γ 𝔟 ρ m g ℰ k ω r)
      (stageDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω (k r)) (ℰ r ω))
    (hlev : ∀ r ≤ j,
      1 ≤ Θ * (A (gridTime g (k r)) ^ 2 /
        Real.sqrt (𝔪 / m.im * (m.im ^ 2 * remVar γ (gridTime g (k r))))) ∧
      Θ ^ 1000 * (m.im ^ 2 * remVar γ (gridTime g (k r)) * (A (gridTime g (k r)) ^ 2 /
        Real.sqrt (𝔪 / m.im * (m.im ^ 2 * remVar γ (gridTime g (k r))))) ^ 2) ≤ 1 ∧
      Θ ^ 1000 * Real.sqrt (m.im ^ 2 * remVar γ (gridTime g (k r)) / (𝔪 / m.im)) ≤
        A (gridTime g (k r)) ^ 2 /
          Real.sqrt (𝔪 / m.im * (m.im ^ 2 * remVar γ (gridTime g (k r)))) *
          (m.im ^ 2 * remVar γ (gridTime g (k r))))
    (hcap : ∀ i i', k 0 ≤ i → i ≤ i' → A (gridTime g i) ≤
      Real.exp ((gridTime g i' - gridTime g i) / 100) * A (gridTime g i'))
    (hone : ∀ i, k 0 ≤ i → 1 ≤ A (gridTime g i)) (ht0 : ∀ i, k 0 ≤ i → 0 ≤ gridTime g i)
    (hlo : ∀ i ≤ k N, vlo ≤ m.im ^ 2 * remVar γ (gridTime g i) / 2)
    (hstart : FixedRatioLine (stagePreE E 𝔪 γ 𝔟 ρ m g ℰ k ω 0)
      (stagePreE E 𝔪 γ 𝔟 ρ m g ℰ k ω 0) 𝔟 (A (gridTime g (k 0)) ^ 2) (1 / 2) vlo vhi)
    (r i : ℕ) (hr : r ≤ j + 1)
    (hBn : ∀ i', k 0 ≤ i' → i' < k r → fixed_Ln m Θ Cp CP (stageDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω i'))
    (hBj : ∀ r' < r, fixed_Ln m Θ Cp CP (stagePreE E 𝔪 γ 𝔟 ρ m g ℰ k ω r'))
    (hP : fixed_Ln m Θ Cp CP (stagePreE E 𝔪 γ 𝔟 ρ m g ℰ k ω r)) (h₁ : k r ≤ i)
    (h₂ : i ≤ k (r + 1)) (h₃ : i ≤ k (j + 1))
    (hNd : ∀ i', k r ≤ i' → i' < i →
      fixed_Ln m Θ Cp CP (stageDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω i')) :
    MixedLines (stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r i) 𝔟 (A (gridTime g i)) CP ∧
      FixedRatioLine (stageDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω (k r))
        (stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r i) 𝔟 (A (gridTime g (k r)) ^ 2) 1 vlo vhi := by
  have h𝔪0 : 0 < 𝔪 := by linarith [hS.h2]
  have h𝔟0 : 0 < 𝔟 := one_pos.trans hS.h𝔟
  have hγ : 0 < γ := henv.hγ
  have hk := henv.hk
  have hJ : ∀ r ≤ j + 1, fixed_Jn 𝔟 (A (gridTime g (k r))) (stagePreE E 𝔪 γ 𝔟 ρ m g ℰ k ω r)
      (stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r (k r)) (ℰ r ω) := fun r hr => by
    rw [AndersonEdge.stageRunDataE_eq_data E 𝔪 γ 𝔟 ρ m g ℰ k hk ω r (k r) le_rfl
      (hk (Nat.lt_add_one r))]
    exact hjoins r hr
  -- the ratios at the incoming states of the joins, at most `1/2` against the next level
  have hrt : ∀ r ≤ j + 1,
      (∀ i', k 0 ≤ i' → i' < k r → fixed_Ln m Θ Cp CP (stageDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω i')) →
      (∀ r' < r, fixed_Ln m Θ Cp CP (stagePreE E 𝔪 γ 𝔟 ρ m g ℰ k ω r')) →
      ((∀ x, |(stagePreE E 𝔪 γ 𝔟 ρ m g ℰ k ω r).y x - 1| ≤ 1 / 1000) →
        fixed_Rt 𝔟 vlo vhi (1 / 2) (A (gridTime g (k r)) ^ 2 /
          Real.sqrt (𝔪 / m.im * (m.im ^ 2 * remVar γ (gridTime g (k r)))))
          (stagePreE E 𝔪 γ 𝔟 ρ m g ℰ k ω r)) := by
    intro r
    induction r with
    | zero =>
      intro _ _ _ hy
      obtain ⟨-, hd⟩ := AndersonEdge.fixed_pre_root (E := E) (ρ := ρ) (g := g) (ω := ω) hsym hk hγ
        h𝔪0 hY hS.h𝔟 0 hy
      exact fsh_ratio_rt hd hd (fsh_pre_m E 𝔪 γ 𝔟 ρ m g ℰ k ω 0)
        (fsh_pre_β E 𝔪 γ 𝔟 ρ m g ℰ k ω 0) h𝔟0 (by norm_num) hstart
    | succ r ih =>
      intro hr hB1 hB2 _
      have hkr : k r ≤ k (r + 1) := hk.monotone (Nat.le_succ r)
      have hy := fsh_ln_y hY (hB2 r (Nat.lt_succ_self r)).1
      have h1 := ih (by omega) (fun i h1 h2 => hB1 i h1 (h2.trans_le hkr))
        (fun r' h1 => hB2 r' (by omega)) fun x => (hy x).trans (by norm_num)
      have h2 := fsh_in_stage hS hK₀ henv hY hsym hstp (r := r) (by omega)
        (htests r (by omega)) (hlev r (by omega)) hy (hJ r (by omega)) h1 (k (r + 1))
        (hk (Nat.lt_succ_self r)) le_rfl fun i h3 h4 =>
          hB1 i ((hk.monotone (Nat.zero_le r)).trans h3) h4
      rw [AndersonEdge.stageRunDataE_eq_pre] at h2
      have hk0 : k 0 ≤ k r := hk.monotone (Nat.zero_le r)
      have hlen := (henv.len r (by omega)).1
      have h3 := (fsh_level_decay hγ h𝔪0 hY (one_pos.trans_le (hone _ hk0))
        (stb_time_mono g hkr) (hcap _ _ hk0 hkr)).1
      set Δ := gridTime g (k (r + 1)) - gridTime g (k r) with hΔ
      set T' := A (gridTime g (k (r + 1))) ^ 2 /
        Real.sqrt (𝔪 / m.im * (m.im ^ 2 * remVar γ (gridTime g (k (r + 1))))) with hT'
      have hT0 : 0 ≤ T' := div_nonneg (sq_nonneg _) (Real.sqrt_nonneg _)
      have h4 : Real.exp (-(12 / 25) * Δ) ≤ 2 / 3 := by
        have h5 := Real.add_one_le_exp (12 / 25 * Δ)
        rw [show -(12 / 25) * Δ = -(12 / 25 * Δ) by ring, Real.exp_neg,
          inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
        linarith
      have h6 : 3 / 4 * (A (gridTime g (k r)) ^ 2 /
          Real.sqrt (𝔪 / m.im * (m.im ^ 2 * remVar γ (gridTime g (k r))))) ≤ 1 / 2 * T' := by
        have := h3.trans (mul_le_mul_of_nonneg_right h4 hT0)
        linarith
      have ha0 : 0 ≤ 𝔟 ^ aExp := Real.rpow_nonneg h𝔟0.le _
      refine ⟨fixed_mix_mono h2.2.1 h6, fun v hv => fixed_form_mono (h2.2.2 v hv) ?_⟩
      rw [mul_left_comm, mul_left_comm (1 / 2)]
      exact mul_le_mul_of_nonneg_left h6 ha0
  have hk0 : k 0 ≤ k r := hk.monotone (Nat.zero_le r)
  have hy := fsh_ln_y hY hP.1
  have h1 := hrt r hr hBn hBj fun x => (hy x).trans (by norm_num)
  obtain ⟨-, hN0, h58⟩ := fsh_at_join hS hK₀ hsym hk hγ hY henv.hv.1 r hy (hJ r hr) h1
  set T := A (gridTime g (k r)) ^ 2 /
    Real.sqrt (𝔪 / m.im * (m.im ^ 2 * remVar γ (gridTime g (k r)))) with hT
  have hT0 : 0 ≤ T := div_nonneg (sq_nonneg _) (Real.sqrt_nonneg _)
  have ha1 : 1 ≤ 𝔟 ^ aExp := Real.one_le_rpow hS.h𝔟.le (by norm_num [aExp])
  have hS0 : 0 ≤ 𝔟 ^ aExp * T := by positivity
  have h34 : fixed_Near (stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r i) (1 / 1000) ∧
      fixed_Rt 𝔟 vlo vhi (3 / 4) T (stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r i) := by
    rcases h₁.eq_or_lt with h2 | h2
    · rw [← h2]
      exact ⟨hN0, fixed_mix_mono h58.1 (by linarith), fun v hv => fixed_form_mono (h58.2 v hv)
        (by linarith)⟩
    · have hrj : r < j + 1 := hk.lt_iff_lt.1 (h2.trans_le h₃)
      exact fsh_in_stage hS hK₀ henv hY hsym hstp (by omega) (htests r (by omega))
        (hlev r (by omega)) hy (hJ r hr) h1 i h2 h₂ hNd
  have hdm : (stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r i).m = 𝔪 / m.im :=
    fsh_run_m E 𝔪 γ 𝔟 ρ m g ℰ k ω r i
  have hdβ : (stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r i).β =
      m.im ^ 2 * remVar γ (gridTime g i) := fsh_run_β E 𝔪 γ 𝔟 ρ m g ℰ k ω r i
  have hiN : i ≤ k N := h₃.trans (hk.monotone (Nat.succ_le_of_lt hj))
  obtain ⟨q, -, -, hq⟩ := henv.dyad
  have hΘ1 : 1 ≤ Θ := le_trans (by linarith) ((le_add_of_nonneg_right
    (mul_nonneg (by linarith) (Real.log_nonneg (by linarith [hS.h2])))).trans hS.log)
  constructor
  · refine fixed_mixedLines h34.1 le_rfl hCP ha1 (hone i (hk0.trans h₁))
      (T := 3 / 4 * T) (vlo := vlo) (vhi := vhi)
      (by positivity) ?_ ?_ henv.hv.2 ?_ h34.2.1 fun v hv => ?_
    · rw [hdm, hdβ]
      have h2 := (fsh_level_decay hγ h𝔪0 hY (one_pos.trans_le (hone _ hk0))
        (stb_time_mono g h₁) (hcap _ _ hk0 h₁)).2
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left h2 (by norm_num)
    · rw [hdβ]; exact hlo i hiN
    · rw [hdm, hdβ, fsh_kb hγ h𝔪0 hY]
      have h3 : Real.sqrt (m.im * γ * 𝔪) * Real.exp (-gridTime g i / 2) ≤ Θ * 1 := by
        refine mul_le_mul ?_ (Real.exp_le_one_iff.2 ?_) (Real.exp_pos _).le (by linarith)
        · refine Real.sqrt_le_iff.2 ⟨by linarith, ?_⟩
          refine le_trans ?_ (henv.hYΘ.trans (le_self_pow₀ hΘ1 two_ne_zero))
          rw [mul_assoc]
          exact mul_le_of_le_one_right hY.le henv.hγ𝔪
        · have := ht0 i (hk0.trans h₁); linarith
      rw [mul_div_assoc', div_le_one henv.hv.2]
      linarith
    · exact fixed_form_mono (h34.2.2 v hv) (by linarith)
  · have hdF := AndersonEdge.stageRunDataE_eq_data E 𝔪 γ 𝔟 ρ m g ℰ k hk ω r (k r) le_rfl
      (hk (Nat.lt_add_one r))
    rw [← hdF]
    exact fsh_ratio hN0.1 h34.1.1 (fsh_run_m E 𝔪 γ 𝔟 ρ m g ℰ k ω r (k r))
      (fsh_run_β E 𝔪 γ 𝔟 ρ m g ℰ k ω r (k r)) h𝔟0 henv.hv.1 (by norm_num) (by norm_num) h34.2

/-- The provisional bundle gives the bounds `fixed_Ln` read along a stage. -/
private theorem fsh_ln {K₀ 𝔪 𝔟 Θ : ℝ} {m : ℂ} (t2 : Tier2) (t4 : Tier4) (t6 : Tier6) (t8 : Tier8)
    (c : Ctx) {Δ : ℝ} (hΔ : Δ ≤ 1 / 2000) (Fam : Set (Site l → ℝ)) (Mo : ℕ) (d₀ : RespData l)
    (c₀ : ℝ) (dF : RespData l) (sF : ℝ) (d : RespData l) (s : ℝ) (hS : fixed_Size K₀ 𝔪 𝔟 Θ)
    (hc : c.𝔪 = 𝔪) (hc' : c.𝔟 = 𝔟) (hK₀ : 10 ^ 4 ≤ K₀) (hC : 0 ≤ t8.C) (hCK : t8.C ≤ K₀)
    (hm : 0 < d.m) (hβ : 0 < d.β)
    (h : ProvBundleF t2 t4 t6 t8 c Δ Fam Mo d₀ c₀ m dF sF d s) :
    fixed_Ln m Θ (max 1 t2.Cpass) t2.CP d := by
  obtain ⟨hord, -, -, hP, -⟩ := h
  rw [ordinary_split] at hord
  obtain ⟨⟨h1, -, -, h4, -, h6, h7, h8, h9⟩, -⟩ := hord
  rw [hc'] at h4 h7 h9
  have hΛ : c.Λ = Real.log 𝔪 := by rw [Ctx.Λ, hc]
  rw [hΛ] at h8
  have h𝔟0 : 0 < 𝔟 := one_pos.trans hS.h𝔟
  have hL0 : 0 ≤ Real.log 𝔪 := Real.log_nonneg (by linarith [hS.h2])
  have hK₀Θ : K₀ ≤ Θ := (le_add_of_nonneg_right (mul_nonneg (by linarith) hL0)).trans hS.log
  have hΘ1 : 1 ≤ Θ := by linarith
  have hsmall : (Θ ^ 2000)⁻¹ ≤ 1 / 4 := by
    rw [← one_div]
    exact one_div_le_one_div_of_le (by norm_num)
      (le_trans (by linarith) (le_self_pow₀ hΘ1 (by norm_num)))
  have hn1 := hS.neg (dExp / 10000) (by norm_num [dExp])
  have hn2 := hS.neg (dExp / 12) (by norm_num [dExp])
  refine ⟨fun x => (h1 x).trans hΔ, fun f => (h4 f).trans ?_, fun w hw x =>
    (hP w hw x).trans (le_max_right _ _), ?_, fun f => (h8 f).trans ?_, fun f => (h9 f).trans ?_⟩
  · have := hn1.trans hsmall
    gcongr
  · rw [div_le_iff₀ hm]
    calc d.J 0 ≤ d.m * 𝔟 ^ (-(dExp / 12)) := h6.trans h7
      _ ≤ d.m * (Θ ^ 2000)⁻¹ := by gcongr
      _ = _ := mul_comm _ _
  · have : t8.C * (1 + Real.log 𝔪) ≤ Θ := by
      refine le_trans ?_ hS.log
      nlinarith
    gcongr
  · have h10 : 0 ≤ fieldNorm 2 d.mass f := by
      refine Real.rpow_nonneg (Finset.sum_nonneg fun x _ => mul_nonneg ?_
        (Real.rpow_nonneg (abs_nonneg _) _)) _
      exact mul_nonneg (div_pos hβ hm).le (sq_nonneg _)
    gcongr

end

/-! ### The unit -/

section

variable {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]
variable {K₀ L₀ Θ Cp CP vlo vhi : ℝ} {A : ℝ → ℝ} {E 𝔪 γ 𝔟 ρ : ℝ} {m : ℂ} {g : GridNodes n}
  {ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ} {k : ℕ → ℕ} {N : ℕ}
  {ω : GridSpace (Site l) n Ωs} {j : ℕ}

set_option maxHeartbeats 1000000 in
-- the frame, the record and the stopped bundle of the nodes and the joins share one context
/-- The warm stage, §18.3 [sec:mixture]: over every frame with the record `UnitFrame.OK`, the mixed
bounds and the fixed-shift ratios hold along a stage. -/
theorem fixedShift_holds : FrameGen L2bUnit := by
  intro U c₀ C₀ cf Cf cg Csp hc₀ hC₀ _ _ _ _ hU
  obtain ⟨hBase, hRoot, -, -, hDelta, -, -⟩ := hU
  refine ⟨4, by norm_num, fun t2 _ hCP Ab hAb t4 _ Mo B₀ DS aρ CF Cc h5 t6 ht6 => ?_⟩
  obtain ⟨hB₀, hDS, haρ, -, -⟩ := h5
  refine ⟨0, fun L₀ hL₀ Cs jmax _ _ => ⟨1, 1, one_pos, one_pos, fun C ϑ h8 => ?_⟩⟩
  intro t8
  have hC : 0 < t8.C := lt_of_lt_of_le one_pos h8.2.2.1
  have hϑ : 0 < t8.ϑ := h8.2.2.2.1
  have hL2 : 2 ≤ L₀ := by
    have h1 : 2000 * Real.log 16 ≤ t6.L₀s := ht6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have h2 : Real.log 2 ≤ Real.log 16 := Real.log_le_log (by norm_num) (by norm_num)
    have h3 := Real.log_two_gt_d9
    linarith
  have hC1 : 1 ≤ fixed_C₁ := Anderson2D.Stage.fixed_runStep.choose_spec.choose_spec.choose_spec.1
  have hA1 : 18 ≤ fixed_A₁ :=
    Anderson2D.Stage.fixed_runStep.choose_spec.choose_spec.choose_spec.2.1
  have hCW : 0 < fixed_CW :=
    Anderson2D.Stage.fixed_runStep.choose_spec.choose_spec.choose_spec.2.2.1
  set Cp : ℝ := max 1 t2.Cpass with hCp
  have hCp1 : 1 ≤ Cp := le_max_left _ _
  have hCP0 : 0 ≤ t2.CP := by linarith
  obtain ⟨x₁, hx₁⟩ : ∃ x, x = 10 ^ 6 * (Real.exp (2 * L₀) *
    (Cp * ((1 + t2.CP) * (1 + fixed_CW)))) := ⟨_, rfl⟩
  have hx₁0 : 0 ≤ x₁ := by rw [hx₁]; positivity
  have hx₂ : 0 < 1 / c₀ := by positivity
  have hx₃ : 0 ≤ 6144 * fixed_C₁ ^ 2 := by positivity
  have hx₄ : 0 ≤ 1024 * (8 * B₀ + 281) := by linarith
  obtain ⟨K₀, hKx, hKC, hKc, hK30, hKC1, hKD, hKt, hKB, hKR⟩ : ∃ K₀ : ℝ, x₁ ≤ K₀ ∧
      2 * C₀ ≤ K₀ ∧ 1 / c₀ ≤ K₀ ∧ 2 ^ 30 ≤ K₀ ∧ 6144 * fixed_C₁ ^ 2 ≤ K₀ ∧
      DS + 4 * B₀ + 10 ≤ K₀ ∧ t8.C ≤ K₀ ∧ 1024 * (8 * B₀ + 281) ≤ K₀ ∧ 2 * B₀ + 202 ≤ K₀ := by
    refine ⟨x₁ + 2 * C₀ + 1 / c₀ + 2 ^ 30 + 6144 * fixed_C₁ ^ 2 + (DS + 4 * B₀ + 10) + t8.C +
      1024 * (8 * B₀ + 281) + (2 * B₀ + 202), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      linarith [show (0 : ℝ) < 2 ^ 30 by norm_num]
  have hK4 : (10 : ℝ) ^ 6 ≤ K₀ := le_trans (by norm_num) hK30
  obtain ⟨𝔪B, hB⟩ := hBase Ab
  obtain ⟨𝔪R, hR⟩ := hRoot Ab
  obtain ⟨𝔪D, hD⟩ := hDelta t8 hϑ hC (1 / 2000) (by norm_num) Ab
  obtain ⟨𝔪₀, h𝔪₀⟩ := Filter.eventually_atTop.1 ((fixed_size Ab K₀ hAb (by linarith)).and
    ((Filter.eventually_ge_atTop 𝔪B).and ((Filter.eventually_ge_atTop 𝔪R).and
      (Filter.eventually_ge_atTop 𝔪D))))
  obtain ⟨Ag, hAg⟩ : ∃ Ag, Ag = 4 * (fixed_A₁ + aρ + 40) + (2 * fixed_A₁ + 12 + DS) := ⟨_, rfl⟩
  refine ⟨Ag, 𝔪₀, fun 𝔪 γ 𝔟 h𝔪 l _ E m n Ωs _ P _ g N k hfr Fam _ => ?_⟩
  intro ρ s₀ Λ Start
  obtain ⟨hsize, h1, h2, h3⟩ := h𝔪₀ 𝔪 h𝔪
  obtain ⟨⟨hγ, hγ𝔪, h𝔟0, h𝔟2, h𝔪𝔟, -, hl63, hlB, -⟩, hmesh, hdiv⟩ :=
    hB B₀ L₀ Ag 𝔪 γ 𝔟 l E m n g N k h1 hfr
  obtain ⟨hYlo, hYhi, hre⟩ := hR B₀ L₀ Ag 𝔪 γ 𝔟 l E m n g N k h2 hfr
  obtain ⟨-, hΔ⟩ := hD B₀ L₀ Ag 𝔪 γ 𝔟 l E m n g N k h3 hfr
  have hY : 0 < m.im := hc₀.trans_le hYlo
  have hS := hsize 𝔟 h𝔟0 h𝔟2 h𝔪𝔟
  set Θ := 𝔟 ^ fixed_θ with hΘ
  have h𝔪2 := hS.h2
  have h𝔪0 : 0 < 𝔪 := by linarith
  have h𝔪1 : 1 ≤ 𝔪 := by linarith
  have hγ1 : γ ≤ 1 := (le_mul_of_one_le_right hγ.le h𝔪1).trans hγ𝔪
  have hΛ : 0 ≤ Real.log 𝔪 := Real.log_nonneg h𝔪1
  have h𝔪L : 𝔪 ≤ (l : ℝ) ^ 2 :=
    (le_self_pow₀ h𝔪1 (by norm_num : (63 : ℕ) ≠ 0)).trans
      (hl63.trans (mul_le_of_le_one_left (sq_nonneg _) hγ1))
  have hL1 : 1 ≤ (l : ℝ) ^ 2 := by linarith
  have hme : ∀ x ≤ Ag, g.mesh ≤ ((l : ℝ) ^ 2) ^ (-x) := fun x hx =>
    le_trans hmesh (Real.rpow_le_rpow_of_exponent_le hL1 (neg_le_neg hx))
  have hmesh1 := hme (4 * (fixed_A₁ + aρ + 40)) (by linarith)
  have hmesh2 := hme (2 * fixed_A₁ + 12 + DS) (by linarith)
  have henv := AndersonEdge.fixed_env (Cp := Cp) (CP := t2.CP) hc₀ hC₀ (by linarith) haρ hCp1 hCP0
    hS (by rw [← hx₁]; exact hKx) hKC hKc hK4 hKB (by linarith) hγ hγ𝔪 hl63 hlB hYlo hYhi hre
    hdiv
  refine ⟨AndersonEdge.fixed_T E 𝔪 γ 𝔟 ρ m g k Θ (AndersonEdge.fixed_R B₀ 𝔪) (fixed_ϖ l),
    fixed_tests P henv hS hY (by linarith) hDS hK30 hKC1 hKD hKR hl63 hlB hmesh2, ?_⟩
  intro ℰ hℰ A B hcap hM2 c d₀ c₀' M1 ω j hj hω hT hJn
  obtain ⟨-, hM1⟩ := hω
  have hK₀Θ : K₀ ≤ Θ := (le_add_of_nonneg_right (mul_nonneg (by linarith) hΛ)).trans hS.log
  have hΘ1 : 1 ≤ Θ := by linarith
  have hΘA : 1 ≤ 𝔟 ^ aExp := (one_le_pow₀ hΘ1).trans hS.pos
  have hYΘ := henv.hYΘ
  have hs00 : 0 ≤ s₀ := mul_nonneg (by norm_num [dExp]) (Real.log_nonneg hS.h𝔟.le)
  have ht0 : ∀ i, k 0 ≤ i → s₀ ≤ gridTime g i := fun i hi =>
    hdiv.2.2.1.symm.le.trans (stb_time_mono g hi)
  have hk0 : ∀ r, k 0 ≤ k r := fun r => hdiv.1.monotone (Nat.zero_le r)
  have hlines := fsh_lines (A := A) (E := E) (𝔪 := 𝔪) (γ := γ) (𝔟 := 𝔟) (ρ := ρ) (m := m)
    (g := g) (ℰ := ℰ) (k := k) (N := N) (ω := ω) (j := j) hS (by linarith) henv hL2 hY
    (show 4 ≤ t2.CP from hCP) hℰ.1.1
    (fun i hi => AndersonEdge.fixed_stp h𝔪1 hγ hγ𝔪 haρ
      (le_trans (by norm_num) (hK30.trans (hS.h𝔪.trans h𝔪L)))
      (by linarith [hS.h𝔪, show (0 : ℝ) < fixed_C₁ by linarith,
        show 2 * fixed_C₁ < 6144 * fixed_C₁ ^ 2 by nlinarith]) hmesh1 ω hi)
    hj hT
    (fun r hr => by
      obtain ⟨h4, -, h5, h6⟩ := hJn r hr
      exact ⟨h4, h5, 0, _, _, (h6 0 le_rfl (div_nonneg (mul_nonneg
        (ht6.1.trans ht6.2.1).le (by norm_num [kwExp])) (by linarith))).2⟩)
    (fun r _ => fsh_levels hS (by linarith) hγ hγ𝔪 hY hYΘ (hs00.trans (ht0 _ (hk0 r)))
      (hcap.2.1 _ (ht0 _ (hk0 r))).1 (hcap.1 s₀ _ le_rfl (ht0 _ (hk0 r))).1 hM2)
    (fun i i' h4 h5 => (hcap.1 _ _ (ht0 i h4) (stb_time_mono g h5)).2.1)
    (fun i h4 => hΘA.trans (hcap.2.1 _ (ht0 i h4)).1)
    (fun i h4 => hs00.trans (ht0 i h4))
    (fun i h4 => by
      have h5 : gridTime g i ≤ 60 * Real.log 𝔪 := (stb_time_mono g h4).trans_eq hdiv.2.2.2.1
      have h6 : remVar γ (60 * Real.log 𝔪) ≤ remVar γ (gridTime g i) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg h5)) hγ.le
      change m.im ^ 2 * remVar γ (60 * Real.log 𝔪) / 2 ≤ _
      gcongr)
    (by rw [hdiv.2.2.1]; exact hM1)
  have hln : ∀ (H0 : Matrix (Site l) (Site l) ℂ) (p : (Site l → ℝ) × ℝ) (ν : Site l → ℂ)
      (dF : RespData l) (sF s : ℝ), ProvBundleF t2 t4 t6 t8 c (U.delta t8 𝔟 m.im) (↑Fam) Mo d₀ c₀' m
        dF sF (baseData H0 E 𝔪 γ m.im p ν) s →
      fixed_Ln m Θ Cp t2.CP (baseData H0 E 𝔪 γ m.im p ν) := fun H0 p ν dF sF s h =>
    fsh_ln t2 t4 t6 t8 c hΔ _ Mo d₀ c₀' dF sF _ s hS rfl rfl (by linarith) hC.le hKt
      (div_pos h𝔪0 hY) (mul_pos (pow_pos hY 2) (mul_pos hγ (Real.exp_pos _))) h
  have hlnD : ∀ i, k 0 ≤ i → ∀ dF sF,
      ProvBundleF t2 t4 t6 t8 c (U.delta t8 𝔟 m.im) (↑Fam) Mo d₀ c₀' m dF sF
        (stageDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω i) (gridTime g i) →
      fixed_Ln m Θ Cp t2.CP (stageDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω i) := fun i hi dF sF h => by
    unfold AndersonEdge.stageDataE at h ⊢
    rw [ite_eq_right (not_lt.2 hi)] at h ⊢
    exact hln _ _ _ dF sF _ h
  have hlnP : ∀ r dF sF, ProvBundleF t2 t4 t6 t8 c (U.delta t8 𝔟 m.im) (↑Fam) Mo d₀ c₀' m
      dF sF (stagePreE E 𝔪 γ 𝔟 ρ m g ℰ k ω r) (gridTime g (k r)) →
      fixed_Ln m Θ Cp t2.CP (stagePreE E 𝔪 γ 𝔟 ρ m g ℰ k ω r) := fun r dF sF h =>
    hln _ _ _ dF sF _ h
  have hlast : ∀ r i, k r ≤ i → i < k (r + 1) → lastJoin k i = r := fun r i h4 h5 => by
    unfold lastJoin
    rw [Nat.findGreatest_eq_iff]
    refine ⟨(hdiv.1.le_apply).trans h4, fun _ => h4, fun j' hj' _ h => ?_⟩
    exact absurd (h5.trans_le ((hdiv.1.monotone (Nat.succ_le_of_lt hj')).trans h)) (lt_irrefl _)
  refine ⟨fun i hi0 hij hprov hpre => ?_, fun j' hj'1 hj'j hprov hpre => ?_⟩
  · obtain ⟨r, h4, h5⟩ := passDiagCompare_stageIdx k hdiv.1 hi0
    have hr : r ≤ j + 1 := hdiv.1.le_iff_le.1 (h4.trans hij)
    have h6 := hlines r i hr
      (fun i' h6 h7 => hlnD i' h6 _ _ (hprov i' h6 (h7.trans_le h4)))
      (fun r' h6 => hlnP r' _ _ (hpre r' ((hdiv.1 h6).le.trans h4)))
      (hlnP r _ _ (hpre r h4)) h4 h5.le hij
      fun i' h6 h7 => hlnD i' ((hk0 r).trans h6) _ _ (hprov i' ((hk0 r).trans h6) h7)
    rw [AndersonEdge.stageRunDataE_eq_data E 𝔪 γ 𝔟 ρ m g ℰ k hdiv.1 ω r i h4 h5] at h6
    dsimp only
    rw [hlast r i h4 h5]
    exact h6
  · obtain ⟨r, rfl⟩ : ∃ r, j' = r + 1 := ⟨j' - 1, by omega⟩
    have h4 : k r < k (r + 1) := hdiv.1 (Nat.lt_succ_self r)
    have h6 := hlines r (k (r + 1)) (by omega)
      (fun i' h6 h7 => hlnD i' h6 _ _ (hprov i' h6 (h7.trans h4)))
      (fun r' h6 => hlnP r' _ _ (hpre r' (by omega)))
      (hlnP r _ _ (hpre r (Nat.lt_succ_self r))) h4.le le_rfl (hdiv.1.monotone hj'j)
      fun i' h6 h7 => hlnD i' ((hk0 r).trans h6) _ _ (hprov i' ((hk0 r).trans h6) h7)
    rw [AndersonEdge.stageRunDataE_eq_pre] at h6
    dsimp only
    rw [hlast r (k (r + 1) - 1) (by omega) (by omega)]
    exact h6

end

end AndersonEdge
