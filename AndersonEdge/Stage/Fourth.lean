module

public import AndersonEdge.Stage.FourthPath
public import AndersonEdge.Stage.UnitFrame
public import Anderson2D.Stage.Fourth

/-!
# The fourth moments along the warm stage at the edge (§17.4 [sub:warm-4])
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory Filter
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Warm Anderson2D.CommonJump Anderson2D.Stage
open scoped Topology

noncomputable section

namespace AndersonEdge

section

variable {l : ℕ} [NeZero l]

/-- `𝔟^{−s} ≤ ε` for large `𝔪` when `𝔪 ≤ 𝔟^{A_b}`. -/
private theorem fourth_small (Ab s ε : ℝ) (hAb : 0 < Ab) (hs : 0 < s) (hε : 0 < ε) :
    ∀ᶠ 𝔪 : ℝ in atTop, ∀ 𝔟 : ℝ, 0 < 𝔟 → 𝔪 ≤ 𝔟 ^ Ab → 𝔟 ^ (-s) ≤ ε := by
  filter_upwards [eventually_ge_atTop ((ε⁻¹ ^ (1 / s)) ^ Ab)] with 𝔪 h𝔪 𝔟 h𝔟 h𝔪𝔟
  have h0 : 0 ≤ ε⁻¹ ^ (1 / s) := Real.rpow_nonneg (inv_nonneg.2 hε.le) _
  have h1 : ε⁻¹ ^ (1 / s) ≤ 𝔟 := (Real.rpow_le_rpow_iff h0 h𝔟.le hAb).1 (h𝔪.trans h𝔪𝔟)
  have h2 := Real.rpow_le_rpow h0 h1 hs.le
  rw [← Real.rpow_mul (inv_nonneg.2 hε.le), one_div_mul_cancel hs.ne', Real.rpow_one] at h2
  rw [Real.rpow_neg h𝔟.le]
  exact (inv_anti₀ (inv_pos.2 hε) h2).trans_eq (inv_inv ε)

/-- The first stage start at or after `x` is the time of the first join `j` with `s_{k_j} ≥ x`. -/
private theorem fourth_firstStart {n : ℕ} (g : GridNodes n) (k : ℕ → ℕ) (hk : Monotone k)
    (N : ℕ) {x : ℝ} (hx : x ≤ gridTime g (k N)) :
    ∃ j ≤ N, firstStart g k N x = gridTime g (k j) ∧ x ≤ gridTime g (k j) ∧
      ∀ i < j, gridTime g (k i) < x := by
  classical
  have hex : ∃ j, x ≤ gridTime g (k j) := ⟨N, hx⟩
  have hN : Nat.find hex ≤ N := Nat.find_min' hex hx
  have hspec := Nat.find_spec hex
  have hmem : gridTime g (k (Nat.find hex)) ∈
      (fun j => gridTime g (k j)) '' {j | j ≤ N ∧ x ≤ gridTime g (k j)} :=
    ⟨Nat.find hex, ⟨hN, hspec⟩, rfl⟩
  have hlow : ∀ y ∈ (fun j => gridTime g (k j)) '' {j | j ≤ N ∧ x ≤ gridTime g (k j)},
      gridTime g (k (Nat.find hex)) ≤ y := by
    rintro y ⟨j, ⟨-, hj⟩, rfl⟩
    exact stb_time_mono g (hk (Nat.find_min' hex hj))
  refine ⟨Nat.find hex, hN, ?_, hspec, fun i hi => not_le.1 (Nat.find_min hex hi)⟩
  exact le_antisymm (csInf_le ⟨_, hlow⟩ hmem) (le_csInf ⟨_, hmem⟩ hlow)

/-- The masses of the base data are nonnegative. -/
private theorem fourth_mass_base (H0 : Matrix (Site l) (Site l) ℂ) (E : ℝ) {𝔪 γ Y : ℝ}
    (h𝔪 : 0 ≤ 𝔪) (hγ : 0 ≤ γ) (hY : 0 ≤ Y) (q : (Site l → ℝ) × ℝ) (w : Site l → ℂ) (z : Site l) :
    0 ≤ (baseData H0 E 𝔪 γ Y q w).mass z := by
  refine mul_nonneg (div_nonneg ?_ ?_) (sq_nonneg _)
  · exact mul_nonneg (sq_nonneg _) (mul_nonneg hγ (Real.exp_pos _).le)
  · exact div_nonneg h𝔪 hY

/-- A pointwise bound `|u| ≤ W|v|` gives `‖u‖_{4,c} ≤ W‖v‖_{4,c}`. -/
private theorem fourth_wNorm_mono {c : Site l → ℝ} (hc : ∀ a, 0 < c a) {u v : Site l → ℂ} {W : ℝ}
    (hW : 0 ≤ W) (h : ∀ z, ‖u z‖ ≤ W * ‖v z‖) : wNorm 4 c u ≤ W * wNorm 4 c v := by
  have h0 : ∀ x : Site l → ℂ, 0 ≤ wNorm 4 c x := fun x =>
    Real.rpow_nonneg (Finset.sum_nonneg fun a _ =>
      mul_nonneg (Real.rpow_nonneg (hc a).le _) (Real.rpow_nonneg (norm_nonneg _) _)) _
  refine le_of_pow_le_pow_left₀ (by norm_num : (4 : ℕ) ≠ 0) (mul_nonneg hW (h0 v)) ?_
  rw [mul_pow, fourthTests_w4 (fun a => (hc a).le), fourthTests_w4 (fun a => (hc a).le),
    Finset.mul_sum]
  refine Finset.sum_le_sum fun z _ => ?_
  rw [mul_div_assoc', ← mul_pow]
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (h z) 4) (hc z).le

/-- The barrier and the reset of §17.4 [sub:warm-4] along the nodes `i₀ ≤ q ≤ e`
of a stage: if each step from a node with `X ≤ 1` at every site has
`X' ≤ X + Δs(17 − 2lX) + P + H`, `l ≥ 100`, with the window sums of `P + H` at most `η`, a mesh
`τ` with `17τ + η ≤ 1/150` and `X ≤ 1/3` at `i₀`, then `X ≤ .34` on the stage, and `X ≤ 1/4` at
the node `e` when `s_e − s_{i₀} ≥ 2`. -/
private theorem fourth_stage {ι : Type*} (X P H : ℕ → ι → ℝ) (t : ℕ → ℝ) (i₀ e : ℕ)
    {a mm η : ℝ} (ha : 100 ≤ a) (hX0 : ∀ q x, 0 ≤ X q x) (ht : ∀ q, t q ≤ t (q + 1))
    (hmm : ∀ q, t (q + 1) - t q ≤ mm)
    (hstep : ∀ q, i₀ ≤ q → q < e → (∀ z, X q z ≤ 1) → ∀ x,
      X (q + 1) x ≤ X q x + (t (q + 1) - t q) * (17 - 2 * a * X q x) + P q x + H q x)
    (htest : ∀ x s e', i₀ ≤ s → s ≤ e' → e' ≤ e →
      (∑ q ∈ Finset.Ico s e', P q x) + ∑ q ∈ Finset.Ico s e', H q x ≤ η)
    (hstart : ∀ x, X i₀ x ≤ 1 / 3) (hsmall : 17 * mm + η ≤ 1 / 150) (hie : i₀ ≤ e) :
    (∀ q, i₀ ≤ q → q ≤ e → ∀ x, X q x ≤ 17 / 50) ∧
      (2 ≤ t e - t i₀ → ∀ x, X e x ≤ 1 / 4) := by
  have hτ0 : ∀ q, 0 ≤ t (q + 1) - t q := fun q => sub_nonneg.2 (ht q)
  have hmm0 : 0 ≤ mm := (hτ0 0).trans (hmm 0)
  -- windows up to a node before which `X ≤ 1`
  have hwin : ∀ q, q ≤ e → (∀ i, i₀ ≤ i → i < q → ∀ z, X i z ≤ 1) → ∀ x s e', i₀ ≤ s →
      s ≤ e' → e' ≤ q →
      X e' x ≤ X s x + (∑ i ∈ Finset.Ico s e', (t (i + 1) - t i) * (17 - 2 * a * X i x)) + η := by
    intro q hq h1 x s e' hs hse he'
    have h2 : X e' x - X s x ≤ ∑ i ∈ Finset.Ico s e',
        ((t (i + 1) - t i) * (17 - 2 * a * X i x) + P i x + H i x) := by
      rw [← Finset.sum_Ico_sub (fun i => X i x) hse]
      refine Finset.sum_le_sum fun i hi => ?_
      obtain ⟨hi1, hi2⟩ := Finset.mem_Ico.1 hi
      have h := hstep i (hs.trans hi1) (by omega) (h1 i (hs.trans hi1) (by omega)) x
      linarith
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at h2
    have h3 := htest x s e' hs hse (he'.trans hq)
    linarith
  have hbar : ∀ q, i₀ ≤ q → q ≤ e → (∀ i, i₀ ≤ i → i < q → ∀ z, X i z ≤ 1) → ∀ x i₁,
      i₀ ≤ i₁ → i₁ ≤ q → X q x ≤ max (X i₁ x) (17 / (2 * a)) + 17 * mm + η := by
    intro q hiq hqe h1 x i₁ hi₁ hi₁q
    refine fourthPath_barrier (i₀ := i₁) (K := q) (X := fun i => X i x)
      (τ := fun i => t (i + 1) - t i) (a := 2 * a) (c := 17) (δ := 17 * mm) (η := η)
      (by linarith) (fun i _ _ => hX0 i x) hτ0 (by positivity) (fun i _ _ => ?_)
      (fun s e' hs hse he' => hwin q hqe h1 x s e' (hi₁.trans hs) hse he') q hi₁q le_rfl
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (hmm i) (by norm_num)
  have h17 : 17 / (2 * a) ≤ 1 / 3 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  have hmain : ∀ q, i₀ ≤ q → q ≤ e → ∀ x, X q x ≤ 17 / 50 := by
    intro q
    induction q using Nat.strong_induction_on with
    | _ q ih =>
      intro hiq hqe x
      have h1 : ∀ i, i₀ ≤ i → i < q → ∀ z, X i z ≤ 1 := fun i hi hiq' z =>
        (ih i hiq' hi (by omega) z).trans (by norm_num)
      have h2 := hbar q hiq hqe h1 x i₀ le_rfl hiq
      have h3 : max (X i₀ x) (17 / (2 * a)) ≤ 1 / 3 := max_le (hstart x) h17
      linarith
  refine ⟨hmain, fun h2 x => ?_⟩
  have h1 : ∀ i, i₀ ≤ i → i < e → ∀ z, X i z ≤ 1 := fun i hi hie' z =>
    (hmain i hi hie'.le z).trans (by norm_num)
  have ha0 : 0 < a := by linarith
  have hex : ∃ q, i₀ ≤ q ∧ q ≤ e ∧ X q x ≤ 9 / a + 1 / 100 := by
    by_contra hno
    have hbig : ∀ q, i₀ ≤ q → q ≤ e → 9 / a + 1 / 100 < X q x := fun q h3 h4 =>
      not_le.1 fun h5 => hno ⟨q, h3, h4, h5⟩
    have hsum : ∑ i ∈ Finset.Ico i₀ e, (t (i + 1) - t i) * (17 - 2 * a * X i x) ≤
        ∑ i ∈ Finset.Ico i₀ e, -(t (i + 1) - t i) := by
      refine Finset.sum_le_sum fun i hi => ?_
      obtain ⟨hi1, hi2⟩ := Finset.mem_Ico.1 hi
      have h3 := mul_lt_mul_of_pos_left (hbig i hi1 hi2.le) (by linarith : 0 < 2 * a)
      have e1 : 2 * a * (9 / a + 1 / 100) = 18 + a / 50 := by
        field_simp
        ring
      rw [e1] at h3
      have h4 := mul_le_mul_of_nonneg_left
        (show 17 - 2 * a * X i x ≤ -1 by linarith) (hτ0 i)
      linarith
    rw [Finset.sum_neg_distrib, Finset.sum_Ico_sub t hie] at hsum
    have h3 := hwin e le_rfl h1 x i₀ e le_rfl hie le_rfl
    have h4 := hstart x
    have h5 := hX0 e x
    linarith
  obtain ⟨q, hq1, hq2, hq3⟩ := hex
  have h3 := hbar e hie le_rfl h1 x q hq1 hq2
  have h4 : max (X q x) (17 / (2 * a)) ≤ 9 / a + 1 / 100 := by
    refine max_le hq3 ?_
    have h5 : 17 / (2 * a) ≤ 9 / a := by
      rw [div_le_div_iff₀ (by linarith) ha0]
      linarith
    linarith
  have h6 : 9 / a ≤ 9 / 100 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) ha
  linarith

/-- The mass scale and the width are kept by `jumpState`. -/
private theorem fourth_jumpState_scale (d : RespData l) (ℰ : Matrix (Site l) (Site l) ℝ) {t : ℝ}
    (h : JumpOk d ℰ t) : (jumpState d ℰ t).m = d.m ∧ (jumpState d ℰ t).β = d.β := by
  have key : ∀ (a b : ℝ) (G : Matrix (Site l) (Site l) ℂ) (ν : Site l → ℂ),
      (RespData.mk a b G ν).m = a ∧ (RespData.mk a b G ν).β = b := fun _ _ _ _ => ⟨rfl, rfl⟩
  unfold jumpState
  rw [dite_eq_left h]
  exact key _ _ _ _

/-- The column moments across a join of §17.4 [sub:warm-4] of the warm stage: if the jump keeps `𝔪`,
`β`, moves the field by `|ν⁺ − ν| ≤ |y|T` and the columns by `‖w_x(Y⁺_x − Y_x)‖_{4,c⁺} ≤ ξA`
for the weights at rate `q` and at rate `0`, with `(δ_lt)^l ≤ We^{qt^b}`, `T ≤ ε` and
`WξA ≤ ε`, then `V ≤ B₄/4` before gives `V ≤ B₄/3` after, and `J₀ ≤ B_* + 1` before gives
`J₀ ≤ B_* + 2` after. -/
private theorem fourth_jump (p : FourthTests_Cst) (hBs : 0 ≤ p.Bs) (d d' : RespData l)
    (hd : RootState d) (hd' : RootState d') (hm : d'.m = d.m) (hβ : d'.β = d.β)
    {T ξA q₀ bS W B4 ε : ℝ} (hT0 : 0 ≤ T) (hT : T ≤ ε) (hε : ε ≤ 1 / 100)
    (hεB : ε ≤ 1 / (30 * (p.Bs + 1))) (hν : ∀ a, ‖d'.ν a - d.ν a‖ ≤ |d.y a| * T)
    (hW1 : 1 ≤ W) (hW : ∀ n ≤ p.lmax, ∀ t : ℝ, 0 ≤ t →
      (fourth_delta p.Bs p.K₀ n * t) ^ n ≤ W * Real.exp (q₀ * (1 * t) ^ bS))
    (hξ0 : 0 ≤ ξA) (hξ : W * ξA ≤ ε)
    (hcolq : ∀ x, wNorm 4 d'.mass
      (setWeight d q₀ bS 1 {x} *ᵥ (Stage.colY d' x - Stage.colY d x)) ≤ ξA)
    (hcol0 : ∀ x, wNorm 4 d'.mass
      (setWeight d 0 bS 1 {x} *ᵥ (Stage.colY d' x - Stage.colY d x)) ≤ ξA)
    (hB4 : 1 ≤ B4) :
    (∀ n, 100 ≤ n → n ≤ p.lmax → ∀ x,
      fourthStep_V (fourthTests_delta p.Bs p.K₀ n) n d x ≤ B4 / 4 →
        fourthStep_V (fourthTests_delta p.Bs p.K₀ n) n d' x ≤ B4 / 3) ∧
      (d.J 0 ≤ p.Bs + 1 → d'.J 0 ≤ p.Bs + 2) := by
  obtain ⟨hC, hc, -, -⟩ := fourthPath_root d hd
  obtain ⟨hC', hc', -, -⟩ := fourthPath_root d' hd'
  have hsym : ∀ x z, d.C x z = d.C z x := fun x z => hC z x
  have hsym' : ∀ x z, d'.C x z = d'.C z x := fun x z => hC' z x
  have hrho : d'.rho = d.rho :=
    funext fun x => funext fun z => (state_scale_eq hm hβ).2.1 x z
  have hTh : T ≤ 1 / 2 := hT.trans (hε.trans (by norm_num))
  have hε0 : 0 ≤ ε := hT0.trans hT
  have hW0 : 0 ≤ W := by linarith
  have hw0 : ∀ (c : Site l → ℝ), (∀ a, 0 < c a) → ∀ x : Site l → ℂ, 0 ≤ wNorm 4 c x :=
    fun c hcp x => Real.rpow_nonneg (Finset.sum_nonneg fun a _ =>
      mul_nonneg (Real.rpow_nonneg (hcp a).le _) (Real.rpow_nonneg (norm_nonneg _) _)) _
  have hset : ∀ (q : ℝ) (x z : Site l), (setWeight d q bS 1 {x} *ᵥ
      (Stage.colY d' x - Stage.colY d x)) z = ((Real.exp (q * (d.rho x z) ^ bS) : ℝ) : ℂ) *
        (Stage.colY d' x z - Stage.colY d x z) := by
    intro q x z
    have e : rhoSet d z {x} = d.rho x z := by
      unfold rhoSet
      rw [Finset.coe_singleton, Set.image_singleton, csInf_singleton, fourth_rho_comm]
    unfold setWeight
    rw [mulVec_diagonal, e, div_one, Pi.sub_apply]
  have h4 : ∀ {y z : ℝ}, 0 ≤ y → y ≤ z → y ^ 4 ≤ z ^ 4 := fun h1 h2 => pow_le_pow_left₀ h1 h2 4
  have hroot4 : ∀ M : ℝ, 0 ≤ M → Real.sqrt (Real.sqrt M) ^ 4 = M := fun M hM => by
    rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, Real.sq_sqrt (Real.sqrt_nonneg _),
      Real.sq_sqrt hM]
  constructor
  · intro n h100 hmax x hV
    have hn0 : n ≠ 0 := by omega
    have hδ : fourthTests_delta p.Bs p.K₀ n = fourth_delta p.Bs p.K₀ n := by
      simp [fourthTests_delta, hn0]
    rw [hδ] at hV ⊢
    set b : Site l → ℂ := fun z => (((fourth_delta p.Bs p.K₀ n * d.rho x z) ^ n : ℝ) : ℂ) with hb
    have eV : fourthStep_V (fourth_delta p.Bs p.K₀ n) n d x =
        wNorm 4 d.mass (fun z => b z * Stage.colY d x z) ^ 4 :=
      fourthPath_V_wNorm d hd.2.1 hc hsym _ n x
    have eV' : fourthStep_V (fourth_delta p.Bs p.K₀ n) n d' x =
        wNorm 4 d'.mass (fun z => b z * Stage.colY d' x z) ^ 4 := by
      have h := fourthPath_V_wNorm d' hd'.2.1 hc' hsym' (fourth_delta p.Bs p.K₀ n) n x
      rw [hrho] at h
      exact h
    have hcol : wNorm 4 d'.mass (fun z => b z * (Stage.colY d' x z - Stage.colY d x z)) ≤
        W * ξA := by
      refine (fourth_wNorm_mono (v := setWeight d q₀ bS 1 {x} *ᵥ
        (Stage.colY d' x - Stage.colY d x)) hc' hW0 fun z => ?_).trans
        (mul_le_mul_of_nonneg_left (hcolq x) hW0)
      have hr := fourth_rho_nonneg d x z
      have h1 := hW n hmax (d.rho x z) hr
      rw [one_mul] at h1
      have h2 : 0 ≤ fourth_delta p.Bs p.K₀ n * d.rho x z :=
        mul_nonneg (fourth_delta_pos hBs _ n).le hr
      rw [hset, norm_mul, norm_mul, hb, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (pow_nonneg h2 _), Real.norm_of_nonneg (Real.exp_pos _).le,
        ← mul_assoc]
      exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
    have hj := fourthPath_join d d' hc hc' hm hβ hT0 hTh hν x b hcol
    set a := wNorm 4 d.mass (fun z => b z * Stage.colY d x z) with ha
    have ha0 : 0 ≤ a := hw0 _ hc _
    set r := Real.sqrt (Real.sqrt B4) with hr
    have hr4 : r ^ 4 = B4 := hroot4 B4 (by linarith)
    have hr1 : 1 ≤ r := Real.one_le_sqrt.2 (Real.one_le_sqrt.2 hB4)
    have har : a ≤ 0.708 * r := by
      refine le_of_pow_le_pow_left₀ (by norm_num : (4 : ℕ) ≠ 0) (by positivity) ?_
      rw [mul_pow, hr4, ← eV]
      refine hV.trans ?_
      have h1 : (1 / 4 : ℝ) ≤ 0.708 ^ 4 := by norm_num
      have h2 := mul_le_mul_of_nonneg_right h1 (by linarith : 0 ≤ B4)
      linarith
    have ha' : wNorm 4 d'.mass (fun z => b z * Stage.colY d' x z) ≤ 0.7251 * r := by
      refine hj.trans ?_
      have h1 : (1 + T) * a ≤ (1 + 1 / 100) * (0.708 * r) :=
        mul_le_mul (by linarith) har ha0 (by norm_num)
      have h2 : W * ξA ≤ 1 / 100 * r :=
        (hξ.trans hε).trans (le_mul_of_one_le_right (by norm_num) hr1)
      linarith
    rw [eV']
    refine (h4 (hw0 _ hc' _) ha').trans ?_
    rw [mul_pow, hr4]
    have h1 : (0.7251 : ℝ) ^ 4 ≤ 1 / 3 := by norm_num
    have h2 := mul_le_mul_of_nonneg_right h1 (by linarith : 0 ≤ B4)
    linarith
  · intro hJ
    refine fourthPath_J_zero_le d' fun x => ?_
    set b : Site l → ℂ := fun z => (((1 * d.rho x z) ^ 0 : ℝ) : ℂ) with hb
    have hb1 : ∀ z, b z = 1 := fun z => by simp [hb]
    have eV : fourthStep_V 1 0 d x = wNorm 4 d.mass (fun z => b z * Stage.colY d x z) ^ 4 :=
      fourthPath_V_wNorm d hd.2.1 hc hsym _ 0 x
    have eV' : fourthStep_V 1 0 d' x = wNorm 4 d'.mass (fun z => b z * Stage.colY d' x z) ^ 4 := by
      have h := fourthPath_V_wNorm d' hd'.2.1 hc' hsym' 1 0 x
      rw [hrho] at h
      exact h
    have hcol : wNorm 4 d'.mass (fun z => b z * (Stage.colY d' x z - Stage.colY d x z)) ≤ ξA := by
      have e : (fun z => b z * (Stage.colY d' x z - Stage.colY d x z)) =
          setWeight d 0 bS 1 {x} *ᵥ (Stage.colY d' x - Stage.colY d x) := by
        funext z
        rw [hset, hb1]
        simp
      rw [e]
      exact hcol0 x
    have hj := fourthPath_join d d' hc hc' hm hβ hT0 hTh hν x b hcol
    set a := wNorm 4 d.mass (fun z => b z * Stage.colY d x z) with ha
    have ha0 : 0 ≤ a := hw0 _ hc _
    set μ := Real.sqrt (Real.sqrt (p.Bs + 1)) with hμ
    have hμ4 : μ ^ 4 = p.Bs + 1 := hroot4 _ (by linarith)
    have hμ1 : 1 ≤ μ := Real.one_le_sqrt.2 (Real.one_le_sqrt.2 (by linarith))
    have haμ : a ≤ μ := by
      refine le_of_pow_le_pow_left₀ (by norm_num : (4 : ℕ) ≠ 0) (by linarith) ?_
      rw [hμ4, ← eV]
      exact (fourthPath_V_zero_le d x).trans hJ
    have ha' : wNorm 4 d'.mass (fun z => b z * Stage.colY d' x z) ≤ (1 + 2 * ε) * μ := by
      refine hj.trans ?_
      have h1 : (1 + T) * a ≤ (1 + ε) * μ :=
        mul_le_mul (by linarith) haμ ha0 (by linarith)
      have h2 : ξA ≤ ε * μ := by
        refine ((le_mul_of_one_le_left hξ0 hW1).trans hξ).trans ?_
        exact le_mul_of_one_le_right hε0 hμ1
      linarith
    rw [eV']
    refine (h4 (hw0 _ hc' _) ha').trans ?_
    rw [mul_pow, hμ4]
    have h1 : (1 + 2 * ε) ^ 4 ≤ 1 + 9 * ε := by
      have h2 : ε ^ 2 ≤ 1 / 100 * ε := by
        rw [sq]
        exact mul_le_mul_of_nonneg_right hε hε0
      have h3 : ε ^ 3 ≤ 1 / 100 * ε := by
        have h := mul_le_mul_of_nonneg_left h2 hε0
        nlinarith
      have h5 : ε ^ 4 ≤ 1 / 100 * ε := by
        have h := mul_le_mul_of_nonneg_left h3 hε0
        nlinarith
      nlinarith
    have h2 : ε * (p.Bs + 1) ≤ 1 / 30 := by
      have h := mul_le_mul_of_nonneg_right hεB (by linarith : 0 ≤ p.Bs + 1)
      refine h.trans (le_of_eq ?_)
      have : p.Bs + 1 ≠ 0 := by linarith
      field_simp
    have h3 := mul_le_mul_of_nonneg_right h1 (by linarith : 0 ≤ p.Bs + 1)
    nlinarith

/-- The fourth test at a node of the flow up to the start, §17.4 [sub:warm-4] of the warm stage.
Here `Y = Im m`, `h = Y³γe^{−s}/𝔪`, `γ^{−1} ≤ 𝔪^{P₀}`, `5s₀ ≤ s ≤ 60 log 𝔪`,
`|ν − m/Y| ≤ Δ ≤ 1/2`, the rows of `P` sum to one, the first spatial line holds and `J₀ ≤ J`. For
large `𝔪` the ratio of the fourth test is then at most `(J + 1)𝔪^{−.006}` whenever `s ≤ j₀`. -/
private theorem fourth_tail_node {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (C : ℝ) {c₀ : ℝ} (hc₀ : 0 < c₀)
    (lmax : ℕ) (P₀ : ℝ) :
    ∀ᶠ 𝔪 : ℝ in atTop, ∀ (l : ℕ) [NeZero l] (d : RespData l) (γ 𝔟 s Δ : ℝ) (m : ℂ), 0 < γ →
      γ⁻¹ ≤ 𝔪 ^ P₀ → 0 < 𝔟 →
      c₀ ≤ m.im → 0 ≤ d.m → d.h = m.im ^ 3 * (γ * Real.exp (-s)) / 𝔪 →
      5 * (dExp * Real.log 𝔟) ≤ s → s ≤ 60 * Real.log 𝔪 → Δ ≤ 1 / 2 →
      (∀ x, ‖d.ν x - m / (m.im : ℂ)‖ ≤ Δ) → (∀ x, ∑ z, d.P x z = 1) →
      (∀ x, ∑ z, Real.exp (a * rDist d (capLen 𝔟 (dExp * Real.log 𝔟) s) x z ^ b) * d.P x z ≤ C) →
      ∀ J : ℝ, d.J 0 ≤ J → ∀ δl : ℕ → ℝ, (∀ n, 0 < δl n ∧ δl n ≤ 1) → ∀ j₀ : ℝ, s ≤ j₀ →
      FourthLine d δl lmax (rowB4 𝔪 j₀ s) ((J + 1) * 𝔪 ^ (-(0.006 : ℝ))) := by
  filter_upwards [fourth_tail_line ha hb C (P₀ + 62) lmax, eventually_ge_atTop (1 : ℝ),
    eventually_ge_atTop (c₀⁻¹ ^ 3)] with 𝔪 hL h1 h2
  intro l _ d γ 𝔟 s Δ m hγ hγP h𝔟 hY hm hdh hs5 hs60 hΔ hν hrow hexp J hJ δl hδ j₀ hs
  have h0 : 0 < 𝔪 := one_pos.trans_le h1
  have hY0 : 0 < m.im := hc₀.trans_le hY
  have hh : 0 < d.h := by
    rw [hdh]
    positivity
  have hinv : d.h⁻¹ ≤ 𝔪 ^ (P₀ + 62) := by
    have hexp60 : Real.exp s ≤ 𝔪 ^ 60 := by
      refine (Real.exp_le_exp.2 hs60).trans (le_of_eq ?_)
      rw [show (60 : ℝ) = ((60 : ℕ) : ℝ) by norm_num, Real.exp_natCast_mul, Real.exp_log h0]
    have hY3 : (m.im ^ 3)⁻¹ ≤ 𝔪 := by
      have h3 : (m.im ^ 3)⁻¹ ≤ (c₀ ^ 3)⁻¹ :=
        inv_anti₀ (pow_pos hc₀ 3) (pow_le_pow_left₀ hc₀.le hY 3)
      rw [inv_pow] at h2
      exact h3.trans h2
    have e : d.h⁻¹ = (m.im ^ 3)⁻¹ * Real.exp s * 𝔪 * γ⁻¹ := by
      rw [hdh, Real.exp_neg]
      field_simp
    rw [e, Real.rpow_add h0, show (62 : ℝ) = ((62 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    calc (m.im ^ 3)⁻¹ * Real.exp s * 𝔪 * γ⁻¹ ≤ 𝔪 * 𝔪 ^ 60 * 𝔪 * 𝔪 ^ P₀ :=
          mul_le_mul (mul_le_mul_of_nonneg_right
            (mul_le_mul hY3 hexp60 (Real.exp_pos _).le h0.le) h0.le) hγP
            (inv_pos.2 hγ).le (by positivity)
      _ = 𝔪 ^ P₀ * 𝔪 ^ 62 := by ring
  have hy : ∀ x, 1 / 2 ≤ d.y x := fun x => by
    have him : (m / (m.im : ℂ)).im = 1 := by rw [Complex.div_ofReal_im, div_self hY0.ne']
    have h3 := (Complex.abs_im_le_norm (d.ν x - m / (m.im : ℂ))).trans ((hν x).trans hΔ)
    rw [Complex.sub_im, him, abs_le] at h3
    unfold RespData.y
    linarith [h3.1]
  simp only [fourth_capLen_one h𝔟 hs5, rDist, div_one] at hexp
  exact hL l d hm hh hinv hy hrow hexp J hJ δl hδ j₀ s hs

/-- The bounds `𝔪^{63} ≤ γl²` and `l ≤ 𝔪^{B₀+1}` of §17.1 give `γ^{−1} ≤ 𝔪^{2B₀−61}`. -/
private theorem fourth_gamma_inv {𝔪 γ B₀ : ℝ} (h𝔪 : 0 < 𝔪) (hγ : 0 < γ) {l : ℕ}
    (hl63 : 𝔪 ^ 63 ≤ γ * (l : ℝ) ^ 2) (hlB : (l : ℝ) ≤ 𝔪 ^ (B₀ + 1)) :
    γ⁻¹ ≤ 𝔪 ^ (2 * B₀ - 61) := by
  have h1 : 𝔪 ^ 63 ≤ γ * (𝔪 ^ (B₀ + 1)) ^ 2 :=
    hl63.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg l) hlB 2) hγ.le)
  have h2 : (𝔪 ^ (B₀ + 1)) ^ 2 = 𝔪 ^ (2 * B₀ - 61) * 𝔪 ^ 63 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul h𝔪.le, ← Real.rpow_natCast 𝔪 63,
      ← Real.rpow_add h𝔪]
    congr 1
    push_cast
    ring
  rw [h2, ← mul_assoc] at h1
  rw [inv_le_iff_one_le_mul₀' hγ]
  exact le_of_mul_le_mul_right (by rwa [one_mul]) (pow_pos h𝔪 63)

/-- The observable of order `0` is the column moment `∫D_xz² dc_z`. -/
theorem fourth_X_zero (p : FourthTests_Cst) (𝔪 γ : ℝ) (m : ℂ) (j₀ : ℝ) (d : RespData l)
    (x : Site l) : fourthPath_X p 𝔪 γ m j₀ 0 d x = fourthStep_V 1 0 d x := by
  unfold fourthPath_X fourthPath_obs fourthStep_obs
  simp [fourthTests_delta]

/-- The stopped provisional bundle of §17.4 [sub:warm-4] of the warm stage at a node `q ≥ k₀` gives
the stop condition of the tests. After the first stage start `j₀` the fourth tests at ratio one are
a line of the bundle; before it they follow from the tail estimate, at ratio `(J + 1)𝔪^{−.006}`. -/
theorem fourth_stop {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]
    (E 𝔪 γ 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n)
    (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
    (hk : StrictMono k) (hs : ∀ j ω, (ℰ j ω).IsSymm) (ω : GridSpace (Site l) n Ωs)
    (hγ : 0 < γ) (h𝔪 : 0 < 𝔪) (hY : 0 < m.im) (h𝔟 : 1 < 𝔟) (t2 : Tier2) (t4 : Tier4) (t6 : Tier6)
    (t8 : Tier8) (p : FourthTests_Cst) (hp : p.OK) (Mo : ℕ) (hpK : t4.K₀ = p.K₀)
    (hpδ : t4.δl = fourth_delta p.Bs p.K₀) (hpl : p.lmax = fourthMax t4 Mo) (hn₀ : 1 ≤ t4.n₀)
    (hpR : p.δR = t6.δR) (hpζ : p.ζm = t6.ζm) (hpb : p.bS = t6.bS) {DS : ℝ} (hpDS : p.DS = DS)
    (hζ1 : t6.ζm ≤ 1) {Δ Cp j30 j31 : ℝ} (A B : ℝ → ℝ) (Fam : Set (Site l → ℝ))
    (hΔ : Δ ≤ 1 / 4) (hCp : t2.Cpass ≤ Cp)
    (htail : ∀ (d : RespData l) (s : ℝ), d.h = m.im ^ 3 * (γ * Real.exp (-s)) / 𝔪 → 0 ≤ d.m →
      5 * (dExp * Real.log 𝔟) ≤ s → s ≤ 60 * Real.log 𝔪 →
      (∀ x, ‖d.ν x - m / (m.im : ℂ)‖ ≤ Δ) → (∀ x, ∑ z, d.P x z = 1) →
      (∀ x, ∑ z, Real.exp (t6.aS * rDist d (capLen 𝔟 (dExp * Real.log 𝔟) s) x z ^ t6.bS) *
        d.P x z ≤ t8.C) → d.J 0 ≤ p.J → s ≤ j30 →
      FourthLine d (fourth_delta p.Bs p.K₀) p.lmax (rowB4 𝔪 j30 s)
        ((p.J + 1) * 𝔪 ^ (-(0.006 : ℝ))))
    (hθ : (p.J + 1) * 𝔪 ^ (-(0.006 : ℝ)) ≤ 1) (q : ℕ) (hq : k 0 ≤ q)
    (h5s : 5 * (dExp * Real.log 𝔟) ≤ gridTime g q) (h60 : gridTime g q ≤ 60 * Real.log 𝔪)
    (hBJ : B (gridTime g q) ≤ p.J) {dF : RespData l} {sF : ℝ} (hsF : sF ≤ gridTime g q)
    (h : ProvBundleF t2 t4 t6 t8 ⟨𝔪, γ, 𝔟, m.im, l, DS, j30, j31, A, B, E, m⟩ Δ Fam Mo
      (clData E 𝔪 γ m.im (0, 0) (fun _ => m))
      ((clData (l := l) E 𝔪 γ m.im (0, 0) (fun _ => m)).β /
        (clData (l := l) E 𝔪 γ m.im (0, 0) (fun _ => m)).m)
      m dF sF (stageDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω q) (gridTime g q)) :
    fourthTests_stop p E 𝔪 γ 𝔟 ρ t2.CP t8.C Δ Cp j30 m g (oneCell ℰ) k ω q ∧
      RootState (stageDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω q) ∧
      (stageDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω q).J 0 ≤ B (gridTime g q) ∧
      (gridTime g q < j30 → FourthLine (stageDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω q)
        (fourth_delta p.Bs p.K₀) p.lmax (rowB4 𝔪 j30 (gridTime g q))
        ((p.J + 1) * 𝔪 ^ (-(0.006 : ℝ)))) := by
  obtain ⟨hord, hsp, -, hP, -, hDis, hRow, -, -, h4, -⟩ := h
  have h𝔟0 : 0 < 𝔟 := by linarith
  have hcorr : stageCorrE (oneCell ℰ) = ℰ :=
    funext fun j => funext fun ω => stageCorrE_oneCell ℰ hs j ω
  have hone := stageDataE_oneCell E 𝔪 γ 𝔟 ρ m g ℰ k hs ω q
  set d := stageDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω q with hd
  have hdb : d = baseData (stageBaseE m.im ℰ ω (lastJoin k q + 1)) E 𝔪 γ m.im
      (gridX g γ q ω, gridTime g q) ((stageRootE E 𝔪 γ 𝔟 ρ m g ℰ k ω q).getD 0) := by
    rw [hd]
    unfold stageDataE
    rw [ite_eq_right (not_lt.2 hq)]
  have hdm : d.m = 𝔪 / m.im := by
    rw [hdb]
    simp only [baseData]
  have hdβ : d.β = m.im ^ 2 * (γ * Real.exp (-gridTime g q)) := by
    rw [hdb]
    simp only [baseData, remVar]
  rw [ordinary_split] at hord
  obtain ⟨⟨h1, h2, h3, h3', h5, h6, h7, h8, h9⟩, -⟩ := hord
  have h6' : d.J 0 ≤ B (gridTime g q) := h6
  have hsome : (stageRootE E 𝔪 γ 𝔟 ρ m g ℰ k ω q).isSome := by
    cases hr : stageRootE E 𝔪 γ 𝔟 ρ m g ℰ k ω q with
    | some ν => rfl
    | none =>
      exfalso
      obtain ⟨x⟩ : Nonempty (Site l) := inferInstance
      have hν : d.ν x = 0 := by
        rw [hdb, hr]
        simp [baseData]
      have h := (h1 x).trans hΔ
      rw [hν, zero_sub, norm_neg] at h
      have him : (m / (m.im : ℂ)).im = 1 := by rw [Complex.div_ofReal_im, div_self hY.ne']
      have h' := (Complex.abs_im_le_norm _).trans h
      rw [him, abs_one] at h'
      norm_num at h'
  have hsomeC : (stageRoot E 𝔪 γ 𝔟 ρ m g (oneCell ℰ) k ω q).isSome := by
    rw [stageRoot_eq_E, hcorr]
    exact hsome
  have hRS : RootState d := by
    rw [hone]
    exact (stage_rootState E 𝔪 γ 𝔟 ρ m g (oneCell ℰ) k hk hγ h𝔪 hY h𝔟 ω).2 q hq hsomeC
  have hR : capLen 𝔟 (dExp * Real.log 𝔟) (gridTime g q) = 1 := fourth_capLen_one h𝔟0 h5s
  obtain ⟨-, hrows, -⟩ := field_markov d hRS
  have htl : gridTime g q ≤ j30 → FourthLine d (fourth_delta p.Bs p.K₀) p.lmax
      (rowB4 𝔪 j30 (gridTime g q)) ((p.J + 1) * 𝔪 ^ (-(0.006 : ℝ))) := by
    refine htail d (gridTime g q) ?_ hRS.2.1.le h5s h60 h1 hrows hsp.1 (h6'.trans hBJ)
    rw [RespData.h, hdm, hdβ]
    field_simp
  refine ⟨⟨hsomeC, ?_, ?_⟩, hRS, h6', fun hlt => htl hlt.le⟩
  · rw [← hone]
    refine ⟨⟨h1, h2, h3, h3', h5, h6'.trans (h7.trans_eq (by rw [← hdm])),
      le_of_eq (by rw [hdm]), h8, h9⟩, fun w hw x => (hP w (by exact_mod_cast hw) x).trans hCp⟩
  · rw [← hone]
    have hR' : capLen 𝔟 (Ctx.s₀ ⟨𝔪, γ, 𝔟, m.im, l, DS, j30, j31, A, B, E, m⟩) (gridTime g q) = 1 :=
      hR
    rw [hR'] at hDis hRow
    have h4' : ∃ θ : ℝ, θ ≤ 1 ∧ FourthLine d (fourth_delta p.Bs p.K₀) p.lmax
        (rowB4 𝔪 j30 (gridTime g q)) θ := by
      by_cases hj : j30 ≤ gridTime g q
      · refine ⟨1, le_rfl, ?_⟩
        rw [← hpδ, hpl]
        exact h4 hj
      · exact ⟨_, hθ, htl (le_of_not_ge hj)⟩
    obtain ⟨θ, hθ1, h4''⟩ := h4'
    have hζm : 0 ≤ t6.ζm := hpζ ▸ hp.2.2.2.2.1.le
    refine fourthTests_node_of p hp (ζ := zetaRamp t6.ζm sF (gridTime g q)) (θ := θ)
      (n₀ := t4.n₀) d hRS (h6'.trans hBJ) hn₀ (hpK ▸ hDis) ?_ ?_ h4'' hθ1
      (zero_le_one.trans (fourth_one_le_rowB4 h𝔪.le _ _))
    · rw [hpζ]
      exact le_min hζ1 (le_mul_of_one_le_right hζm (Real.one_le_exp (by linarith)))
    · rw [hpR, hpb, hpDS]
      exact hRow.1

/-- The warm stage, §17.4 [sub:warm-4]: over every frame with the record `UnitFrame.OK`, the fourth
moments are bounded with constants independent of the side. -/
theorem fourth_holds : FrameGen L4aUnit := by
  intro U c₀ C₀ cf Cf cg Csp hc₀ hC₀ _ _ _ _ hU
  obtain ⟨hBase, hRoot, -, -, hDelta, -⟩ := hU
  intro t2 ht2 Ab hAb K₀ hK₀
  have hBs : 0 < t2.Bs := ht2.2.2.1
  refine ⟨fourth_delta t2.Bs K₀, fourth_Cm t2.Bs K₀, fun n => ⟨fourth_delta_pos hBs.le K₀ n,
    fourth_delta_le_one hBs.le K₀ n⟩, fun m' => rfl, fun t4 ht4 ht4K ht4δ ht4C Mo B₀ DS aρ CF Cc
    h5 t6 ht6 => ?_⟩
  obtain ⟨hB₀, hDS, haρ, -, -⟩ := h5
  obtain ⟨haS, haSE, hbS, hbS1, hL₀s, -, hδR, hζm, hζm1, -, -, -, -, -, h16, -, -, -⟩ := ht6
  refine ⟨0, fun L₀ hL₀ Cs jmax _ _ => ⟨1, 1, one_pos, one_pos, fun C ϑ h8 => ?_⟩⟩
  intro t8
  have hL₀pos : 0 < L₀ := hL₀s.trans_le hL₀
  have hL₀2 : 2 ≤ L₀ := by
    have h1 : (1 : ℝ) ≤ Real.log 16 := by
      rw [Real.le_log_iff_exp_le (by norm_num)]
      linarith [Real.exp_one_lt_d9]
    linarith
  have hC : 0 < t8.C := lt_of_lt_of_le one_pos h8.2.2.1
  have hϑ : 0 < t8.ϑ := h8.2.2.2.1
  -- the constants of the tests, of the grid step and of the join
  set p : FourthTests_Cst := ⟨t2.Bs, K₀, Real.exp (L₀ / 2) * (t2.Bs + 1), DS, t6.δR, t6.ζm,
    t6.bS, fourthMax t4 Mo⟩ with hpdef
  have hp : p.OK := ⟨hBs.le, mul_pos (Real.exp_pos _) (by linarith : (0 : ℝ) < t2.Bs + 1), hDS.le,
    hδR, hζm, hbS, hbS1.le⟩
  set Cp : ℝ := max 1 t2.Cpass with hCpdef
  set q₀ : ℝ := t6.aEnd * kwExp / (1600 * Ab) with hq₀def
  have hq₀ : 0 < q₀ := by
    have h1 : 0 < t6.aEnd := haS.trans haSE
    have h2 : 0 < kwExp := by norm_num [kwExp]
    exact div_pos (mul_pos h1 h2) (by linarith)
  obtain ⟨W, hW1, hW⟩ := fourthTests_pow_exp (fourth_delta t2.Bs K₀) (B := 1) (b := t6.bS)
    (α := q₀) (fun n => (fourth_delta_pos hBs.le K₀ n).le) one_pos hbS hq₀ (fourthMax t4 Mo)
  obtain ⟨Ag₁, hprob⟩ := fourthTests_prob p hp c₀ C₀ Ab B₀ L₀ hc₀ hC₀ hAb (by linarith) hL₀pos
  obtain ⟨Ag₂, hstepA⟩ := fourthPath_step p hp c₀ C₀ Ab B₀ Cp aρ hc₀ hC₀ hAb (by linarith)
    (le_max_left _ _) haρ
  set ε : ℝ := min (1 / 100) (1 / (30 * (t2.Bs + 1))) with hεdef
  have hε : 0 < ε := lt_min (by norm_num) (one_div_pos.2 (by linarith))
  have hGmax : 0 ≤ fourthPath_Gmax p.J := by
    have h1 : 0 ≤ p.J := hp.2.1.le
    unfold fourthPath_Gmax
    positivity
  have htailev := fourth_tail_node (a := t6.aS) (b := t6.bS) haS hbS t8.C hc₀ (fourthMax t4 Mo)
    (2 * B₀ - 61)
  have hθev : ∀ᶠ 𝔪 : ℝ in atTop, (p.J + 1) * 𝔪 ^ (-(0.006 : ℝ)) ≤ 1 / 8 := by
    have h := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 0.006)).const_mul (p.J + 1)
    rw [mul_zero] at h
    exact h.eventually_le_const (by norm_num)
  obtain ⟨𝔪B, hB⟩ := hBase Ab
  obtain ⟨𝔪R, hR⟩ := hRoot Ab
  obtain ⟨𝔪D, hD⟩ := hDelta t8 hϑ hC (1 / 4) (by norm_num) Ab
  have htolev := fourth_small Ab (dExp / 200) (1 / 1000) (by linarith) (by norm_num [dExp])
    (by norm_num)
  have hTev := fourth_small Ab (bcExp - 50 * kwExp) ε (by linarith)
    (by norm_num [bcExp, kwExp]) hε
  have hξev := fourth_small Ab (bjExp - aExp) (ε / (2 * W)) (by linarith)
    (by norm_num [bjExp, aExp]) (div_pos hε (by linarith))
  obtain ⟨𝔪₀, h𝔪₀⟩ := eventually_atTop.1 (hprob.and (hstepA.and (htailev.and (hθev.and
    (htolev.and (hTev.and (hξev.and ((eventually_ge_atTop (Real.exp (4 * L₀ + 10))).and
    ((eventually_ge_atTop (1000 * (fourthPath_Gmax p.J + 17))).and
    ((eventually_ge_atTop (2 : ℝ)).and ((eventually_ge_atTop 𝔪B).and
    ((eventually_ge_atTop 𝔪R).and (eventually_ge_atTop 𝔪D)))))))))))))
  refine ⟨max 1 (max Ag₁ Ag₂), 𝔪₀, fun 𝔪 γ 𝔟 h𝔪 l _ E m n Ωs _ P _ g N k hfr Fam _ => ?_⟩
  intro ρ s₀ Λ Start
  obtain ⟨hprob𝔪, hstep𝔪, htail𝔪, hθ, htol𝔪, hT𝔪, hξ𝔪, hexp, hbig, h𝔪2, h1, h2, h3⟩ := h𝔪₀ 𝔪 h𝔪
  obtain ⟨⟨hγ, hγ𝔪, h𝔟0, h𝔟2, h𝔪𝔟, -, hl63, hlB, -⟩, hmesh, hdiv⟩ :=
    hB B₀ L₀ (max 1 (max Ag₁ Ag₂)) 𝔪 γ 𝔟 l E m n g N k h1 hfr
  obtain ⟨hYlo, hYhi, hre⟩ := hR B₀ L₀ (max 1 (max Ag₁ Ag₂)) 𝔪 γ 𝔟 l E m n g N k h2 hfr
  obtain ⟨-, hΔ⟩ := hD B₀ L₀ (max 1 (max Ag₁ Ag₂)) 𝔪 γ 𝔟 l E m n g N k h3 hfr
  have hY : 0 < m.im := hc₀.trans_le hYlo
  have hk : StrictMono k := hdiv.1
  have h𝔪0 : 0 < 𝔪 := by linarith
  have h𝔪1 : 1 ≤ 𝔪 := by linarith
  have hγ1 : γ ≤ 1 := (le_mul_of_one_le_right hγ.le h𝔪1).trans hγ𝔪
  have hγP : γ⁻¹ ≤ 𝔪 ^ (2 * B₀ - 61) := fourth_gamma_inv h𝔪0 hγ hl63 hlB
  have h𝔟1 : 1 < 𝔟 := by
    by_contra h
    have h' : 𝔟 ^ Ab ≤ 1 := Real.rpow_le_one h𝔟0.le (not_lt.1 h) (by linarith)
    linarith
  refine ⟨fourthTests_T p E 𝔪 γ 𝔟 ρ t2.CP t8.C (U.delta t8 𝔟 m.im) Cp (firstStart g k N (30 * Λ))
    m g k, hprob𝔪 γ 𝔟 hγ hγ𝔪 h𝔟0 h𝔟2 h𝔪𝔟 l hl63 hlB m hYlo hYhi hre n Ωs P g E aρ t2.CP t8.C
    (U.delta t8 𝔟 m.im) Cp Cc (max 1 (max Ag₁ Ag₂)) (firstStart g k N (30 * Λ)) N k
    ((le_max_left _ _).trans (le_max_right _ _)) hmesh hdiv haρ hΔ (le_max_left _ _), ?_⟩
  intro ℰ hℰ A B hcap c d₀ c₀' ω j hj _ hT hJn
  have hs : ∀ j ω, (ℰ j ω).IsSymm := hℰ.1.1
  set j30 := firstStart g k N (30 * Λ) with hj30def
  set j31 := firstStart g k N (31 * Λ) with hj31def
  set Δ := U.delta t8 𝔟 m.im with hΔdef
  have hcorr : stageCorrE (oneCell ℰ) = ℰ :=
    funext fun j => funext fun ω => stageCorrE_oneCell ℰ hs j ω
  -- the clock of the stage starts
  have hmono : ∀ {a b : ℕ}, a ≤ b → gridTime g a ≤ gridTime g b := fun h => stb_time_mono g h
  have hkN : k N ≤ n := hdiv.2.1
  have hs0 : gridTime g (k 0) = s₀ := hdiv.2.2.1
  have hsw : gridTime g (k N) = 60 * Λ := hdiv.2.2.2.1
  have hlen : ∀ J < N, L₀ ≤ gridTime g (k (J + 1)) - gridTime g (k J) ∧
      gridTime g (k (J + 1)) - gridTime g (k J) ≤ 2 * L₀ := hdiv.2.2.2.2
  have hΛ : 4 * L₀ + 10 ≤ Λ := by
    have h := Real.log_le_log (Real.exp_pos _) hexp
    rwa [Real.log_exp] at h
  have hΛ0 : 0 < Λ := by linarith
  have hlog𝔟 : 0 < Real.log 𝔟 := Real.log_pos h𝔟1
  have hlog𝔟Λ : Real.log 𝔟 ≤ Λ + 1 := by
    have h := Real.log_le_log h𝔟0 h𝔟2
    rw [Real.log_mul two_ne_zero h𝔪0.ne'] at h
    have h2 : Real.log 2 ≤ 1 := by
      rw [Real.log_le_iff_le_exp two_pos]
      linarith [Real.exp_one_gt_d9]
    change Real.log 𝔟 ≤ Real.log 𝔪 + 1
    linarith
  have h5s : 5 * (dExp * Real.log 𝔟) ≤ Λ := by
    have h1 : dExp * Real.log 𝔟 ≤ dExp * (Λ + 1) :=
      mul_le_mul_of_nonneg_left hlog𝔟Λ (by norm_num [dExp])
    have h2 : dExp ≤ 1 / 20 := by norm_num [dExp]
    have h3 := mul_le_mul_of_nonneg_right h2 (by linarith : 0 ≤ Λ + 1)
    linarith
  have hs₀0 : 0 ≤ dExp * Real.log 𝔟 := mul_nonneg (by norm_num [dExp]) hlog𝔟.le
  have hs₀ : s₀ = dExp * Real.log 𝔟 := rfl
  have h60 : ∀ q, q ≤ k N → gridTime g q ≤ 60 * Real.log 𝔪 := fun q hq => (hmono hq).trans hsw.le
  obtain ⟨j₀, hj₀N, hj30, h30, hlt30⟩ := fourth_firstStart g k hk.monotone N
    (x := 30 * Λ) (by rw [hsw]; linarith)
  obtain ⟨j₁, -, hj31, h31, -⟩ := fourth_firstStart g k hk.monotone N
    (x := 31 * Λ) (by rw [hsw]; linarith)
  rw [← hj30def] at hj30
  rw [← hj31def] at hj31
  have hj30Λ : 30 * Λ ≤ j30 := hj30 ▸ h30
  have hj31Λ : 31 * Λ ≤ j31 := hj31 ▸ h31
  have hj₀1 : 1 ≤ j₀ := by
    rcases Nat.eq_zero_or_pos j₀ with h | h
    · rw [h, hs0, hs₀] at h30
      linarith
    · exact h
  have hj30up : j30 ≤ 30 * Λ + 2 * L₀ := by
    have h1 := hlt30 (j₀ - 1) (by omega)
    have h2 := (hlen (j₀ - 1) (by omega)).2
    rw [Nat.sub_add_cancel hj₀1, ← hj30] at h2
    linarith
  have h3031 : j30 < j31 := by linarith
  -- the allowance `B`
  have hBsmall : ∀ s, 30 * Λ ≤ s → B s ≤ t2.Bs + 1 := fun s h => (hcap.2.2 s h).1
  have hBJ : ∀ s, dExp * Real.log 𝔟 ≤ s → 30 * Λ - 2 * L₀ ≤ s → B s ≤ p.J := by
    intro s hs1 hs2
    have h1 : 1 ≤ Real.exp (L₀ / 2) := Real.one_le_exp (by linarith)
    rcases le_total (30 * Λ) s with h | h
    · exact (hBsmall s h).trans (le_mul_of_one_le_left (by linarith) h1)
    · have h2 := (hcap.1 s (30 * Λ) hs1 h).2.2
      refine h2.trans (mul_le_mul (Real.exp_le_exp.2 (by linarith)) (hBsmall _ le_rfl) ?_
        (Real.exp_pos _).le)
      have h3 := hcap.2.1 (30 * Λ) (hs1.trans h)
      exact le_trans (mul_nonneg (Real.rpow_nonneg h𝔟0.le _)
        (show 0 ≤ A (30 * Λ) ^ 4 by positivity)) h3.2.1
  -- the nodes under the bundle
  have hfz : ∀ q, k 0 ≤ q → gridTime g (k (lastJoin k q)) ≤ gridTime g q := fun q hq =>
    hmono (Nat.findGreatest_spec (P := fun j => k j ≤ q) (Nat.zero_le q) hq)
  have hnode : ∀ q, k 0 ≤ q → q ≤ k N → 30 * Λ - 2 * L₀ ≤ gridTime g q →
      ProvBundleF t2 t4 t6 t8 c Δ (↑Fam) Mo d₀ c₀' m
        (stageDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω (k (lastJoin k q))) (gridTime g (k (lastJoin k q)))
        (stageDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω q) (gridTime g q) →
      fourthTests_stop p E 𝔪 γ 𝔟 ρ t2.CP t8.C Δ Cp j30 m g (oneCell ℰ) k ω q ∧
        RootState (stageDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω q) ∧
        (stageDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω q).J 0 ≤ B (gridTime g q) ∧
        (gridTime g q < j30 → FourthLine (stageDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω q)
          (fourth_delta p.Bs p.K₀) p.lmax (rowB4 𝔪 j30 (gridTime g q))
          ((p.J + 1) * 𝔪 ^ (-(0.006 : ℝ)))) := by
    intro q hq0 hqN hqs hprov
    refine fourth_stop E 𝔪 γ 𝔟 ρ m g ℰ k hk hs ω hγ h𝔪0 hY h𝔟1 t2 t4 t6 t8 p hp Mo ht4K ht4δ rfl
      ht4.1 rfl rfl rfl rfl hζm1 A B (↑Fam) hΔ (le_max_right _ _) ?_ (hθ.trans (by norm_num)) q
      hq0 ?_ (h60 q hqN) (hBJ _ (hs0.symm.trans_le (hmono hq0)) hqs) (hfz q hq0) hprov
    · intro d s hh hm h5 h60' hν hrow he hJ hsj
      exact htail𝔪 l d γ 𝔟 s Δ m hγ hγP h𝔟0 hYlo hm hh h5 h60' (by linarith) hν hrow he p.J hJ
        (fourth_delta p.Bs p.K₀) (fun n => ⟨fourth_delta_pos hBs.le K₀ n,
          fourth_delta_le_one hBs.le K₀ n⟩) j30 hsj
    · linarith
  -- the mesh
  set mesh := g.mesh with hmeshdef
  have hV𝔪 : 𝔪 ≤ (l : ℝ) ^ 2 := by
    have h1 : 𝔪 ≤ 𝔪 ^ 63 := le_self_pow₀ h𝔪1 (by norm_num : (63 : ℕ) ≠ 0)
    exact h1.trans (hl63.trans (mul_le_of_le_one_left (sq_nonneg _) hγ1))
  have hmesh' : mesh ≤ ((l : ℝ) ^ 2) ^ (-(max 1 (max Ag₁ Ag₂))) := hmesh
  have hinv : ∀ a : ℝ, 1 ≤ a → ((l : ℝ) ^ 2) ^ (-a) ≤ 𝔪⁻¹ := by
    intro a ha
    have h1 : 1 ≤ (l : ℝ) ^ 2 := h𝔪1.trans hV𝔪
    refine (Real.rpow_le_rpow_of_exponent_le h1 (neg_le_neg ha)).trans ?_
    rw [Real.rpow_neg_one]
    exact inv_anti₀ h𝔪0 hV𝔪
  have hmesh𝔪 : mesh ≤ 𝔪⁻¹ := hmesh'.trans (hinv _ (le_max_left _ _))
  set tol : ℝ := 𝔟 ^ (-(dExp / 200)) with htoldef
  set tolχ : ℝ := ((l : ℝ) ^ 2) ^ (-(4 : ℝ)) with htolχdef
  have htol : tol ≤ 1 / 1000 := htol𝔪 𝔟 h𝔟0 h𝔪𝔟
  have htol0 : 0 ≤ tol := Real.rpow_nonneg h𝔟0.le _
  have htolχ : tolχ ≤ 𝔪⁻¹ := hinv 4 (by norm_num)
  have hinv0 : 0 < 𝔪⁻¹ := inv_pos.2 h𝔪0
  have hGinv : (fourthPath_Gmax p.J + 17) * 𝔪⁻¹ ≤ 1 / 1000 := by
    rw [← div_eq_mul_inv, div_le_div_iff₀ h𝔪0 (by norm_num)]
    linarith
  have h1inv : 𝔪⁻¹ ≤ 1 / 1000 := by
    refine le_trans ?_ hGinv
    exact le_mul_of_one_le_left hinv0.le (by linarith)
  have hsmall17 : 17 * mesh + (tol + tolχ) ≤ 1 / 150 := by
    have h1 : 17 * 𝔪⁻¹ ≤ (fourthPath_Gmax p.J + 17) * 𝔪⁻¹ :=
      mul_le_mul_of_nonneg_right (by linarith) hinv0.le
    linarith
  have hmesh0 : 0 ≤ mesh := by
    have h := passDiagPath_time_step g 0
    exact h.1.trans h.2
  have hsmallG : mesh * fourthPath_Gmax p.J + (tol + tolχ) ≤ 1 / 8 := by
    have h1 : mesh * fourthPath_Gmax p.J ≤ 𝔪⁻¹ * (fourthPath_Gmax p.J + 17) :=
      mul_le_mul hmesh𝔪 (by linarith) hGmax hinv0.le
    rw [mul_comm 𝔪⁻¹] at h1
    linarith
  -- the states of the run of a stage
  set R : ℕ → ℕ → RespData l := fun J q => stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω J q with hRdef
  set X : ℕ → ℕ → ℕ → Site l → ℝ := fun n' J q x => fourthPath_X p 𝔪 γ m j30 n' (R J q) x with hXdef
  have hXV : ∀ n' J q x, X n' J q x =
      fourthStep_V (fourthTests_delta p.Bs p.K₀ n') n' (R J q) x /
        fourthPath_level 𝔪 j30 (gridTime g q) n' := fun n' J q x =>
    fourthPath_X_base p _ E hγ h𝔪0 hY j30 n' _ _ x
  have hlev : ∀ n', n' ≠ 0 → ∀ s, fourthPath_level 𝔪 j30 s n' = rowB4 𝔪 j30 s := fun n' h s => by
    simp [fourthPath_level, h]
  have hrow1 : ∀ s, 1 ≤ rowB4 𝔪 j30 s := fun s => fourth_one_le_rowB4 h𝔪0.le j30 s
  have hXn : ∀ n', n' ≠ 0 → ∀ J q x, X n' J q x =
      fourthStep_V (fourthTests_delta p.Bs p.K₀ n') n' (R J q) x / rowB4 𝔪 j30 (gridTime g q) :=
    fun n' h J q x => by rw [hXV, hlev n' h]
  have hX0 : ∀ n' J q x, 0 ≤ X n' J q x := by
    intro n' J q x
    rw [hXV]
    refine div_nonneg (fourthStep_V_nonneg _ _ _ (fun z => ?_) _)
      (zero_le_one.trans (fourthPath_one_le_level h𝔪0.le _ _ _))
    exact fourth_mass_base _ E h𝔪0.le hγ.le hY.le _ _ z
  have hRD : ∀ J q, k J ≤ q → q < k (J + 1) → R J q = stageDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω q :=
    fun J q h1 h2 => stageRunDataE_eq_data E 𝔪 γ 𝔟 ρ m g ℰ k hk ω J q h1 h2
  -- one step and the tests
  have hstep : ∀ J q, k J ≤ q → q < k (J + 1) → q < k N →
      fourthTests_stop p E 𝔪 γ 𝔟 ρ t2.CP t8.C Δ Cp j30 m g (oneCell ℰ) k ω q →
      (∀ y, |drawAt ω q y| ≤ g.stepVarN γ q ^ (-(1 / 12 : ℝ))) →
      ∀ n' : ℕ, n' = 0 ∨ 100 ≤ n' ∧ n' ≤ p.lmax → ∀ x : Site l,
        X n' J (q + 1) x ≤ X n' J q x +
            (gridTime g (q + 1) - gridTime g q) * fourthPath_Gmax p.J +
            fourthPath_P E 𝔪 γ 𝔟 ρ m g ℰ k ω J p j30 n' q x +
            fourthPath_H E 𝔪 γ 𝔟 ρ m g ℰ k ω J p j30 n' q x ∧
        (100 ≤ n' → (R J q).J 0 ≤ p.Bs + 2 →
          (∀ z, fourthStep_V (fourthTests_delta p.Bs p.K₀ n') n' (R J q) z ≤
            rowB4 𝔪 j30 (gridTime g q)) →
          X n' J (q + 1) x ≤ X n' J q x +
            (gridTime g (q + 1) - gridTime g q) * (17 - 2 * n' * X n' J q x) +
            fourthPath_P E 𝔪 γ 𝔟 ρ m g ℰ k ω J p j30 n' q x +
            fourthPath_H E 𝔪 γ 𝔟 ρ m g ℰ k ω J p j30 n' q x) := by
    intro J q hJq hqJ hqN hstop hdraw
    exact (hstep𝔪 γ 𝔟 hγ hγ𝔪 h𝔟0 h𝔟2 h𝔪𝔟 l hl63 hlB m hYlo hYhi hre n Ωs g E t2.CP t8.C Δ
      (max 1 (max Ag₁ Ag₂)) j30 ℰ k hk hs hΔ ((le_max_right _ _).trans (le_max_right _ _))
      hmesh' ω J q hJq hqJ (lt_of_lt_of_le hqN hkN) (h60 q hqN.le) (h60 (q + 1) hqN) hstop
      hdraw).2
  have htests : ∀ J ≤ j, ∀ e, k J ≤ e → e ≤ k (J + 1) →
      (∀ q, k J ≤ q → q < e →
        fourthTests_stop p E 𝔪 γ 𝔟 ρ t2.CP t8.C Δ Cp j30 m g (oneCell ℰ) k ω q) →
      (∀ q, k J ≤ q → q < e → q < n → ∀ y,
        |drawAt ω q y| ≤ g.stepVarN γ q ^ (-(1 / 12 : ℝ))) ∧
      ∀ n' : ℕ, n' = 0 ∨ 100 ≤ n' ∧ n' ≤ p.lmax → ∀ (x : Site l) (s : ℕ), k J ≤ s → s ≤ e →
        ∑ q ∈ Finset.Ico s e, fourthPath_P E 𝔪 γ 𝔟 ρ m g ℰ k ω J p j30 n' q x ≤ tol ∧
          ∑ q ∈ Finset.Ico s e, fourthPath_H E 𝔪 γ 𝔟 ρ m g ℰ k ω J p j30 n' q x ≤ tolχ :=
    fun J hJ e he1 he2 hstop => fourthPath_tests p E 𝔪 γ 𝔟 ρ t2.CP t8.C Δ Cp j30 m g ℰ k hs ω J
      (hT J hJ) e he1 he2 hstop
  -- the start of the barrier: one step from the node before the first stage start
  have hstart : (∀ q, k 0 ≤ q → q < k j₀ → ProvBundleF t2 t4 t6 t8 c Δ (↑Fam) Mo d₀ c₀' m
        (stageDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω (k (lastJoin k q))) (gridTime g (k (lastJoin k q)))
        (stageDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω q) (gridTime g q)) → j₀ - 1 ≤ j →
      ∀ n', 100 ≤ n' → n' ≤ p.lmax → ∀ x, X n' (j₀ - 1) (k j₀) x ≤ 1 / 4 := by
    intro hprov hJ n' h100 hmax x
    set J := j₀ - 1 with hJdef
    have hJ1 : J + 1 = j₀ := Nat.sub_add_cancel hj₀1
    have hkJ : k J < k j₀ := hk (by omega)
    set i := k j₀ - 1 with hidef
    have hi1 : i + 1 = k j₀ := by omega
    have hkN' : k j₀ ≤ k N := hk.monotone hj₀N
    have htJ : 30 * Λ - 2 * L₀ ≤ gridTime g (k J) := by
      have h := (hlen J (by omega)).2
      rw [hJ1, ← hj30] at h
      linarith
    have hnodes : ∀ q, k J ≤ q → q < k j₀ → _ := fun q h1 h2 =>
      hnode q ((hk.monotone (Nat.zero_le J)).trans h1) (h2.le.trans hkN')
        (htJ.trans (hmono h1)) (hprov q ((hk.monotone (Nat.zero_le J)).trans h1) h2)
    have hsum := htests J hJ (k j₀) hkJ.le (by rw [hJ1]) (fun q h1 h2 => (hnodes q h1 h2).1)
    have hiJ : k J ≤ i := by omega
    have hij : i < k (J + 1) := by rw [hJ1]; omega
    have h := (hstep J i hiJ hij (by omega) (hnodes i hiJ (by omega)).1
      (hsum.1 i hiJ (by omega) (by omega)) n' (Or.inr ⟨h100, hmax⟩) x).1
    have hPH := hsum.2 n' (Or.inr ⟨h100, hmax⟩) x i hiJ (by omega)
    rw [← hi1, Finset.sum_Ico_succ_top le_rfl, Finset.sum_Ico_succ_top le_rfl] at hPH
    simp only [Finset.Ico_self, Finset.sum_empty, zero_add] at hPH
    have hti : gridTime g i < j30 := by
      rw [hj30]
      unfold gridTime
      refine g.strictMono (Fin.mk_lt_mk.2 ?_)
      omega
    have h4 := (hnodes i hiJ (by omega)).2.2.2 hti n' h100 hmax x
    have hXi : X n' J i x ≤ 1 / 8 := by
      rw [hXn n' (by omega), div_le_iff₀ (zero_lt_one.trans_le (hrow1 _)), hRD J i hiJ hij]
      have hn0 : n' ≠ 0 := by omega
      have hδ : fourthTests_delta p.Bs p.K₀ n' = fourth_delta p.Bs p.K₀ n' := by
        simp [fourthTests_delta, hn0]
      rw [hδ]
      exact h4.trans (mul_le_mul_of_nonneg_right hθ (zero_le_one.trans (hrow1 _)))
    have hτ := (passDiagPath_time_step g i).2
    have h5 := mul_le_mul_of_nonneg_right hτ hGmax
    rw [← hi1]
    rw [← hmeshdef] at h5
    linarith [hPH.1, hPH.2]
  -- the incoming state of a join gives the state after it
  have hjoin : ∀ J, j₀ ≤ J → J ≤ j + 1 → J ≤ N →
      ProvBundleF t2 t4 t6 t8 c Δ (↑Fam) Mo d₀ c₀' m
        (stageDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω (k (lastJoin k (k J - 1))))
        (gridTime g (k (lastJoin k (k J - 1))))
        (stagePreE E 𝔪 γ 𝔟 ρ m g ℰ k ω J) (gridTime g (k J)) →
      (∀ n', 100 ≤ n' → n' ≤ p.lmax → ∀ x, X n' (J - 1) (k J) x ≤ 1 / 4) →
      (∀ n', 100 ≤ n' → n' ≤ p.lmax → ∀ x, X n' J (k J) x ≤ 1 / 3) ∧
        (stageDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω (k J)).J 0 ≤ p.Bs + 2 := by
    intro J hJ0 hJj hJN hprov hpre
    have hJ1 : J - 1 + 1 = J := Nat.sub_add_cancel (hj₀1.trans hJ0)
    have hkJ : k J < k (J + 1) := hk (Nat.lt_add_one J)
    have htJ : j30 ≤ gridTime g (k J) := hj30 ▸ hmono (hk.monotone hJ0)
    have htJΛ : 30 * Λ ≤ gridTime g (k J) := hj30Λ.trans htJ
    obtain ⟨hord, -⟩ := hprov
    rw [ordinary_split] at hord
    obtain ⟨⟨h1, -, -, -, -, h6, -⟩, -⟩ := hord
    set d := stagePreE E 𝔪 γ 𝔟 ρ m g ℰ k ω J with hd
    have hsome : (stagePreRootE E 𝔪 γ 𝔟 ρ m g ℰ k ω J).isSome := by
      cases hr : stagePreRootE E 𝔪 γ 𝔟 ρ m g ℰ k ω J with
      | some ν => rfl
      | none =>
        exfalso
        obtain ⟨x⟩ : Nonempty (Site l) := inferInstance
        have hν : d.ν x = 0 := by
          rw [hd]
          unfold stagePreE stagePreOfE
          rw [hr]
          simp [baseData]
        have h := (h1 x).trans hΔ
        rw [hν, zero_sub, norm_neg] at h
        have him : (m / (m.im : ℂ)).im = 1 := by rw [Complex.div_ofReal_im, div_self hY.ne']
        have h' := (Complex.abs_im_le_norm _).trans h
        rw [him, abs_one] at h'
        norm_num at h'
    have hsomeC : (stagePreRoot E 𝔪 γ 𝔟 ρ m g (oneCell ℰ) k ω J).isSome := by
      rw [stagePreRoot_eq_E, hcorr]
      exact hsome
    have honeP := stagePreE_oneCell E 𝔪 γ 𝔟 ρ m g ℰ k hs ω J
    have hrs := stage_rootState E 𝔪 γ 𝔟 ρ m g (oneCell ℰ) k hk hγ h𝔪0 hY h𝔟1 ω
    have hRS : RootState d := by
      rw [hd, honeP]
      exact hrs.1 J hsomeC
    have hJ' := hJn J hJj
    obtain ⟨hok, -, -, hW'⟩ := hJ'
    have hjump : stageDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω (k J) = jumpState d (ℰ J ω) (tStar 𝔟) := by
      have h := stageData_join E 𝔪 γ 𝔟 ρ m g (oneCell ℰ) k hk hγ h𝔪0 hY ω J hsomeC
        (by rw [← honeP, stageCorrE_oneCell ℰ hs]; exact hok)
      rwa [← stageDataE_oneCell E 𝔪 γ 𝔟 ρ m g ℰ k hs, ← honeP, stageCorrE_oneCell ℰ hs] at h
    have hRS' : RootState (stageDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω (k J)) := by
      have hr := rowNode_post E 𝔪 γ 𝔟 ρ m g ℰ k ω J hsome hok
      have hr' : (stageRootE E 𝔪 γ 𝔟 ρ m g ℰ k ω (k J)).isSome := by
        rw [← stageRunE_eq_root E 𝔪 γ 𝔟 ρ m g ℰ k hk ω J (k J) le_rfl hkJ, hr]
        rfl
      rw [stageDataE_oneCell E 𝔪 γ 𝔟 ρ m g ℰ k hs]
      refine hrs.2 (k J) (hk.monotone (Nat.zero_le J)) ?_
      rw [stageRoot_eq_E, hcorr]
      exact hr'
    have hjm := fourth_jumpState_scale d (ℰ J ω) hok
    have hcapJ : capLen 𝔟 s₀ (gridTime g (k J)) = 1 :=
      fourth_capLen_one h𝔟0 (by linarith)
    have hsJ : dExp * Real.log 𝔟 ≤ gridTime g (k J) := by linarith
    have hA0 : 0 ≤ A (gridTime g (k J)) :=
      (Real.rpow_nonneg h𝔟0.le _).trans (hcap.2.1 _ hsJ).1
    have hA2 : A (gridTime g (k J)) ≤ 2 * 𝔟 ^ aExp := (hcap.2.2 _ htJΛ).2
    set ξA : ℝ := 𝔟 ^ (-bjExp) * A (gridTime g (k J)) with hξA
    have hξA0 : 0 ≤ ξA := mul_nonneg (Real.rpow_nonneg h𝔟0.le _) hA0
    have hWξ : W * ξA ≤ ε := by
      have h1 : ξA ≤ 2 * 𝔟 ^ (-(bjExp - aExp)) := by
        refine (mul_le_mul_of_nonneg_left hA2 (Real.rpow_nonneg h𝔟0.le _)).trans (le_of_eq ?_)
        rw [neg_sub, sub_eq_add_neg, add_comm, Real.rpow_add h𝔟0]
        ring
      have h2 := hξ𝔪 𝔟 h𝔟0 h𝔪𝔟
      have h3 := mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left h2 zero_le_two))
        (by linarith : 0 ≤ W)
      refine h3.trans (le_of_eq ?_)
      have : W ≠ 0 := by linarith
      field_simp
    have hcolq := (hW' q₀ hq₀.le le_rfl).2.2.1
    have hcol0 := (hW' 0 le_rfl hq₀.le).2.2.1
    rw [hcapJ] at hcolq hcol0
    have hνj := rowNode_jump_nu d (ℰ J ω) hok
    have hJ0 : d.J 0 ≤ p.Bs + 1 := h6.trans (hBsmall _ htJΛ)
    have hfj := fourth_jump p hBs.le d (stageDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω (k J)) hRS hRS'
      (by rw [hjump]; exact hjm.1) (by rw [hjump]; exact hjm.2) (T := tStar 𝔟) (ξA := ξA)
      (q₀ := q₀) (bS := t6.bS) (W := W) (B4 := rowB4 𝔪 j30 (gridTime g (k J))) (ε := ε)
      (Real.rpow_nonneg h𝔟0.le _) (hT𝔪 𝔟 h𝔟0 h𝔪𝔟) (min_le_left _ _) (min_le_right _ _)
      (by rw [hjump]; exact hνj) hW1 hW hξA0 hWξ hcolq hcol0 (hrow1 _)
    have hPre : R (J - 1) (k J) = d := by
      have h := stageRunDataE_eq_pre E 𝔪 γ 𝔟 ρ m g ℰ k ω (J - 1)
      rw [hJ1] at h
      exact h
    have hPost : R J (k J) = stageDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω (k J) := hRD J (k J) le_rfl hkJ
    refine ⟨fun n' h100 hmax x => ?_, hfj.2 hJ0⟩
    have hn0 : n' ≠ 0 := by omega
    have hB0 : 0 < rowB4 𝔪 j30 (gridTime g (k J)) := zero_lt_one.trans_le (hrow1 _)
    have h := hpre n' h100 hmax x
    rw [hXn n' hn0, div_le_iff₀ hB0, hPre] at h
    have h' := hfj.1 n' h100 hmax x (h.trans (le_of_eq (by ring)))
    rw [hXn n' hn0, div_le_iff₀ hB0, hPost]
    exact h'.trans (le_of_eq (by ring))
  -- a stage after the first stage start
  have hstage : ∀ J, j₀ ≤ J → J ≤ j →
      (∀ n', 100 ≤ n' → n' ≤ p.lmax → ∀ x, X n' J (k J) x ≤ 1 / 3) →
      ∀ e, k J ≤ e → e ≤ k (J + 1) →
      (∀ q, k J ≤ q → q < e → ProvBundleF t2 t4 t6 t8 c Δ (↑Fam) Mo d₀ c₀' m
        (stageDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω (k (lastJoin k q))) (gridTime g (k (lastJoin k q)))
        (stageDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω q) (gridTime g q)) →
      (∀ n', 100 ≤ n' → n' ≤ p.lmax → (∀ q, k J ≤ q → q ≤ e → ∀ x, X n' J q x ≤ 17 / 50) ∧
        (e = k (J + 1) → ∀ x, X n' J e x ≤ 1 / 4)) ∧
      ∀ q, k J ≤ q → q < e → (R J (q + 1)).J 0 ≤ p.Bs + 2 := by
    intro J hJ0 hJj hX3 e he1 he2 hprov
    have hkN' : k (J + 1) ≤ k N := hk.monotone (by omega)
    have htJ : j30 ≤ gridTime g (k J) := hj30 ▸ hmono (hk.monotone hJ0)
    have hnodes : ∀ q, k J ≤ q → q < e →
        fourthTests_stop p E 𝔪 γ 𝔟 ρ t2.CP t8.C Δ Cp j30 m g (oneCell ℰ) k ω q ∧
          (R J q).J 0 ≤ p.Bs + 1 := by
      intro q h1 h2
      have hq0 : k 0 ≤ q := (hk.monotone (Nat.zero_le J)).trans h1
      have htq : 30 * Λ ≤ gridTime g q := hj30Λ.trans (htJ.trans (hmono h1))
      have h := hnode q hq0 (by omega) (by linarith) (hprov q h1 h2)
      refine ⟨h.1, ?_⟩
      rw [hRD J q h1 (by omega)]
      exact h.2.2.1.trans (hBsmall _ htq)
    have hstop : ∀ e', e' ≤ e → ∀ q, k J ≤ q → q < e' →
        fourthTests_stop p E 𝔪 γ 𝔟 ρ t2.CP t8.C Δ Cp j30 m g (oneCell ℰ) k ω q :=
      fun e' he' q h1 h2 => (hnodes q h1 (lt_of_lt_of_le h2 he')).1
    have hsum := htests J hJj e he1 he2 (hstop e le_rfl)
    have hstepq : ∀ q, k J ≤ q → q < e → _ := fun q h1 h2 =>
      hstep J q h1 (by omega) (by omega) (hnodes q h1 h2).1 (hsum.1 q h1 h2 (by omega))
    refine ⟨fun n' h100 hmax => ?_, fun q h1 h2 => ?_⟩
    · have hn0 : n' ≠ 0 := by omega
      have h := fourth_stage (X n' J) (fourthPath_P E 𝔪 γ 𝔟 ρ m g ℰ k ω J p j30 n')
        (fourthPath_H E 𝔪 γ 𝔟 ρ m g ℰ k ω J p j30 n') (gridTime g) (k J) e (a := n') (mm := mesh)
        (η := tol + tolχ) (by exact_mod_cast h100) (hX0 n' J) (fun q => hmono (Nat.le_succ q))
        (fun q => (passDiagPath_time_step g q).2)
        (fun q h1 h2 hle x => by
          refine (hstepq q h1 h2 n' (Or.inr ⟨h100, hmax⟩) x).2 h100
            (((hnodes q h1 h2).2).trans (by linarith)) fun z => ?_
          have h := hle z
          rwa [hXn n' hn0, div_le_one (zero_lt_one.trans_le (hrow1 _))] at h)
        (fun x s e' h1 h2 h3 => by
          have h := (htests J hJj e' (h1.trans h2) (h3.trans he2) (hstop e' h3)).2 n'
            (Or.inr ⟨h100, hmax⟩) x s h1 h2
          linarith [h.1, h.2])
        (hX3 n' h100 hmax) hsmall17 he1
      refine ⟨h.1, fun heq x => h.2 ?_ x⟩
      rw [heq]
      exact hL₀2.trans (hlen J (by omega)).1
    · have hA := fun x => (hstepq q h1 h2 0 (Or.inl rfl) x).1
      have hPH := (htests J hJj (q + 1) (by omega) (by omega) (hstop (q + 1) h2)).2 0 (Or.inl rfl)
      refine fourthPath_J_zero_le _ fun x => ?_
      have h := hA x
      have h' := hPH x q h1 (Nat.le_succ q)
      rw [Finset.sum_Ico_succ_top le_rfl, Finset.sum_Ico_succ_top le_rfl] at h'
      simp only [Finset.Ico_self, Finset.sum_empty, zero_add] at h'
      simp only [hXdef, fourth_X_zero] at h
      have h3 := (fourthPath_V_zero_le (R J q) x).trans (hnodes q h1 h2).2
      have h4 := mul_le_mul_of_nonneg_right (passDiagPath_time_step g q).2 hGmax
      rw [← hmeshdef] at h4
      linarith [h'.1, h'.2]
  -- the induction over the joins
  have hind : ∀ J, j₀ ≤ J → J ≤ j + 1 → J ≤ N →
      (∀ q, k 0 ≤ q → q < k J → ProvBundleF t2 t4 t6 t8 c Δ (↑Fam) Mo d₀ c₀' m
        (stageDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω (k (lastJoin k q))) (gridTime g (k (lastJoin k q)))
        (stageDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω q) (gridTime g q)) →
      (∀ J', j₀ ≤ J' → J' < J → ProvBundleF t2 t4 t6 t8 c Δ (↑Fam) Mo d₀ c₀' m
        (stageDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω (k (lastJoin k (k J' - 1))))
        (gridTime g (k (lastJoin k (k J' - 1))))
        (stagePreE E 𝔪 γ 𝔟 ρ m g ℰ k ω J') (gridTime g (k J'))) →
      ∀ n', 100 ≤ n' → n' ≤ p.lmax → ∀ x, X n' (J - 1) (k J) x ≤ 1 / 4 := by
    intro J hJ0
    induction J, hJ0 using Nat.le_induction with
    | base =>
      intro hj₀j _ hprov _
      exact hstart hprov (by omega)
    | succ J hJ0 ih =>
      intro hJj hJN hprov hprovJ n' h100 hmax x
      have hkJ : k J < k (J + 1) := hk (Nat.lt_add_one J)
      have hpre := ih (by omega) (by omega)
        (fun q h1 h2 => hprov q h1 (h2.trans hkJ))
        (fun J' h1 h2 => hprovJ J' h1 (by omega))
      have hpost := hjoin J hJ0 (by omega) (by omega) (hprovJ J hJ0 (Nat.lt_add_one J)) hpre
      have h := ((hstage J hJ0 (by omega) hpost.1 (k (J + 1)) hkJ.le le_rfl
        (fun q h1 h2 => hprov q ((hk.monotone (Nat.zero_le J)).trans h1) h2)).1 n' h100 hmax).2
        rfl x
      rw [Nat.add_sub_cancel]
      exact h
  -- the bounds of `J_m'`
  have hJm : ∀ (d : RespData l), (∀ z, 0 ≤ d.mass z) → ∀ s, j31 ≤ s →
      (∀ n', 100 ≤ n' → n' ≤ p.lmax → ∀ x,
        fourthStep_V (fourthTests_delta p.Bs p.K₀ n') n' d x ≤ 17 / 50 * rowB4 𝔪 j30 s) →
      d.J 0 ≤ p.Bs + 2 → ∀ m' ≤ Mo, d.J m' ≤ t4.Cm m' := by
    intro d hmass s hjs hV hJ0 m' hm'
    obtain ⟨n', hn'⟩ : ∃ n' : ℕ, n' = max 100 ((m' + 1) / 2) := ⟨_, rfl⟩
    have h100 : 100 ≤ n' := hn' ▸ le_max_left _ _
    have hmax : n' ≤ fourthMax t4 Mo := by
      unfold fourthMax
      omega
    have h2n : m' ≤ 2 * n' := by omega
    have hn0 : n' ≠ 0 := by omega
    have hδ : fourthTests_delta p.Bs p.K₀ n' = fourth_delta t2.Bs K₀ n' := by
      simp [fourthTests_delta, hn0, hpdef]
    have hB2 : rowB4 𝔪 j30 s ≤ 2 := by
      refine fourth_rowB4_le_two h𝔪0 ?_
      change (0.01 : ℝ) * Λ ≤ s - j30
      linarith
    have h := fourth_J_le d (l' := n') (m' := m') (δ := fourth_delta t2.Bs K₀ n')
      (B := 17 / 25) (J := t2.Bs + 2) hmass h2n (fourth_delta_pos hBs.le K₀ n')
      (fun a => by
        have h := hV n' h100 hmax a
        rw [hδ] at h
        exact h.trans (by linarith)) hJ0
    refine h.trans ?_
    have h1 : (1 : ℝ) ≤ fourth_delta t2.Bs K₀ n' ^ (-(4 * n' : ℤ)) := by
      have h2 := fourth_delta_pos hBs.le K₀ n'
      have h3 := fourth_delta_le_one hBs.le K₀ n'
      rw [_root_.zpow_neg, show (4 * (n' : ℤ)) = ((4 * n' : ℕ) : ℤ) by push_cast; ring,
        zpow_natCast]
      exact (one_le_inv₀ (pow_pos h2 _)).2 (pow_le_one₀ h2.le h3)
    rw [ht4C]
    unfold fourth_Cm
    rw [← hn']
    linarith
  -- the fourth tests from the normalized moments
  have hline : ∀ (d : RespData l) s θ, (∀ n', 100 ≤ n' → n' ≤ p.lmax → ∀ x,
        fourthStep_V (fourthTests_delta p.Bs p.K₀ n') n' d x ≤ θ * rowB4 𝔪 j30 s) →
      FourthLine d t4.δl (fourthMax t4 Mo) (rowB4 𝔪 j30 s) θ := by
    intro d s θ hV n' h100 hmax x
    have hn0 : n' ≠ 0 := by omega
    have h := hV n' h100 hmax x
    have hδ : fourthTests_delta p.Bs p.K₀ n' = fourth_delta t2.Bs K₀ n' := by
      simp [fourthTests_delta, hn0, hpdef]
    rw [hδ, ← ht4δ] at h
    exact h
  have hge : ∀ q, q ≤ n → j30 ≤ gridTime g q → k j₀ ≤ q := by
    intro q hqn h
    by_contra hlt
    have hlt' : q < k j₀ := not_le.1 hlt
    have hk0n : k j₀ ≤ n := (hk.monotone hj₀N).trans hkN
    have h' : gridTime g q < gridTime g (k j₀) := by
      unfold gridTime
      refine g.strictMono (Fin.mk_lt_mk.2 ?_)
      omega
    linarith
  have hmassD : ∀ q, k 0 ≤ q → ∀ z, 0 ≤ (stageDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω q).mass z := by
    intro q hq z
    unfold stageDataE
    rw [ite_eq_right (not_lt.2 hq)]
    exact fourth_mass_base _ E h𝔪0.le hγ.le hY.le _ _ z
  refine ⟨fun i hi0 hij hprov hprovJ => ?_, fun j' hj'1 hj'j hprov hprovJ => ?_⟩
  · -- a node
    change (j30 ≤ gridTime g i → FourthLine (stageDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω i) t4.δl
        (fourthMax t4 Mo) (rowB4 𝔪 j30 (gridTime g i)) 1) ∧
      (j31 ≤ gridTime g i → ∀ m' : ℕ, m' ≤ Mo →
        (stageDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω i).J m' ≤ t4.Cm m')
    have hiN : i ≤ k N := hij.trans (hk.monotone hj)
    have key : j30 ≤ gridTime g i → (∀ n', 100 ≤ n' → n' ≤ p.lmax → ∀ x,
          fourthStep_V (fourthTests_delta p.Bs p.K₀ n') n'
            (stageDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω i) x ≤ 17 / 50 * rowB4 𝔪 j30 (gridTime g i)) ∧
        (stageDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω i).J 0 ≤ p.Bs + 2 := by
      intro hti
      have hj₀i : k j₀ ≤ i := hge i (hiN.trans hkN) hti
      obtain ⟨J, hJi, hiJ⟩ := passDiagCompare_stageIdx k hk hi0
      have hJ0 : j₀ ≤ J := by
        have := hk.lt_iff_lt.1 (hj₀i.trans_lt hiJ)
        omega
      have hJj : J ≤ j + 1 := by
        have := hk.le_iff_le.1 (hJi.trans hij)
        omega
      have hJN : J ≤ N := by omega
      have hkJ : k J < k (J + 1) := hk (Nat.lt_add_one J)
      have hprovJ' : ∀ J', j₀ ≤ J' → J' ≤ J → _ := fun J' _ h2 =>
        hprovJ J' ((hk.monotone h2).trans hJi)
      have hpre := hind J hJ0 hJj hJN (fun q h1 h2 => hprov q h1 (lt_of_lt_of_le h2 hJi))
        (fun J' h1 h2 => hprovJ' J' h1 h2.le)
      have hpost := hjoin J hJ0 hJj hJN (hprovJ' J hJ0 le_rfl) hpre
      have hXV' : ∀ n', 100 ≤ n' → ∀ x, X n' J i x ≤ 17 / 50 →
          fourthStep_V (fourthTests_delta p.Bs p.K₀ n') n'
            (stageDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω i) x ≤ 17 / 50 * rowB4 𝔪 j30 (gridTime g i) := by
        intro n' h100 x h
        rwa [hXn n' (by omega), div_le_iff₀ (zero_lt_one.trans_le (hrow1 _)), hRD J i hJi hiJ]
          at h
      rcases hJi.eq_or_lt with heq | hlt
      · refine ⟨fun n' h100 hmax x => hXV' n' h100 x ?_, heq ▸ hpost.2⟩
        rw [← heq]
        exact (hpost.1 n' h100 hmax x).trans (by norm_num)
      · have hJj' : J ≤ j := by
          have := hk.lt_iff_lt.1 (hlt.trans_le hij)
          omega
        have h := hstage J hJ0 hJj' hpost.1 i hJi hiJ.le (fun q h1 h2 =>
          hprov q ((hk.monotone (Nat.zero_le J)).trans h1) h2)
        refine ⟨fun n' h100 hmax x => hXV' n' h100 x ((h.1 n' h100 hmax).1 i hJi le_rfl x), ?_⟩
        have h' := h.2 (i - 1) (by omega) (by omega)
        rwa [Nat.sub_add_cancel (by omega : 1 ≤ i), hRD J i hJi hiJ] at h'
    refine ⟨fun hti => hline _ _ 1 fun n' h100 hmax x => ?_, fun hti => ?_⟩
    · refine ((key hti).1 n' h100 hmax x).trans ?_
      exact mul_le_mul_of_nonneg_right (by norm_num) (zero_le_one.trans (hrow1 _))
    · have h := key (h3031.le.trans hti)
      exact hJm _ (hmassD i hi0) _ hti h.1 h.2
  · -- the incoming state of a join
    change (j30 ≤ gridTime g (k j') → FourthLine (stagePreE E 𝔪 γ 𝔟 ρ m g ℰ k ω j') t4.δl
        (fourthMax t4 Mo) (rowB4 𝔪 j30 (gridTime g (k j'))) (1 / 4)) ∧
      (j31 ≤ gridTime g (k j') → ∀ m' : ℕ, m' ≤ Mo →
        (stagePreE E 𝔪 γ 𝔟 ρ m g ℰ k ω j').J m' ≤ t4.Cm m')
    have hj'N : j' ≤ N := by omega
    have hJ1 : j' - 1 + 1 = j' := Nat.sub_add_cancel hj'1
    have hPre : R (j' - 1) (k j') = stagePreE E 𝔪 γ 𝔟 ρ m g ℰ k ω j' := by
      have h := stageRunDataE_eq_pre E 𝔪 γ 𝔟 ρ m g ℰ k ω (j' - 1)
      rw [hJ1] at h
      exact h
    have key : j30 ≤ gridTime g (k j') → j₀ ≤ j' ∧ ∀ n', 100 ≤ n' → n' ≤ p.lmax → ∀ x,
          fourthStep_V (fourthTests_delta p.Bs p.K₀ n') n' (stagePreE E 𝔪 γ 𝔟 ρ m g ℰ k ω j') x ≤
            1 / 4 * rowB4 𝔪 j30 (gridTime g (k j')) := by
      intro hti
      have hj₀j' : j₀ ≤ j' := hk.le_iff_le.1 (hge _ ((hk.monotone hj'N).trans hkN) hti)
      refine ⟨hj₀j', fun n' h100 hmax x => ?_⟩
      have h := hind j' hj₀j' hj'j hj'N hprov (fun J' _ h2 => hprovJ J' h2) n' h100 hmax x
      rwa [hXn n' (by omega), div_le_iff₀ (zero_lt_one.trans_le (hrow1 _)), hPre] at h
    refine ⟨fun hti => hline _ _ _ (key hti).2, fun hti => ?_⟩
    have hk' := key (h3031.le.trans hti)
    have hj₀lt : j₀ < j' := by
      rcases hk'.1.lt_or_eq with h | h
      · exact h
      · rw [← h, ← hj30] at hti
        linarith
    set J := j' - 1 with hJdef
    have hJ0 : j₀ ≤ J := by omega
    have hJj : J ≤ j := by omega
    have hkJ : k J < k j' := hk (by omega)
    have hpre := hind J hJ0 (by omega) (by omega)
      (fun q h1 h2 => hprov q h1 (h2.trans hkJ)) (fun J' _ h2 => hprovJ J' (by omega))
    have hpost := hjoin J hJ0 (by omega) (by omega) (hprovJ J (by omega)) hpre
    have h := hstage J hJ0 hJj hpost.1 (k j') hkJ.le (by rw [hJ1]) (fun q h1 h2 =>
      hprov q ((hk.monotone (Nat.zero_le J)).trans h1) h2)
    have hJ0' := h.2 (k j' - 1) (by omega) (by omega)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ k j'), hPre] at hJ0'
    refine hJm _ (fun z => ?_) _ hti (fun n' h100 hmax x => ?_) hJ0'
    · exact fourth_mass_base _ E h𝔪0.le hγ.le hY.le _ _ z
    · refine (hk'.2 n' h100 hmax x).trans ?_
      exact mul_le_mul_of_nonneg_right (by norm_num) (zero_le_one.trans (hrow1 _))

end

end AndersonEdge
