module

public import AndersonEdge.Warm.CleanNode
public import AndersonEdge.Warm.FreeFourth

/-!
# The scalar rates and the fourth-moment ratio along the run (§17.3)

On the window `[0, s₀]`, `s₀ = dExp log 𝔟`, the rate `b₀ = 2𝔟^{.0032}e^{7s₀}Y/u` of §17.3 has
`K(log u)²b₀^{1/3} ≤ 1` for large `u` (`edgeStep_large`), and the bound `C(1 + log u)⁵` of the
initial fourth moment of §17.2 lies below `𝔟^{.0031}` (`edgeStep_start`). At a node before the stop
`J₀/K ≤ b₀` and `bQty = O(log u √b₀)` (`edgeStep_node`). The fourth-moment ratios against the
barrier `a(e^{7s} + 1/10)` have generator at most `−(15/11)X_x + 1/8` and squared noise rate at
most `C₄(B/K)^{1/3}`, (17.9) [eq:W9] (`edgeStep_ratioNode`).
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory Filter
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Fourier Anderson2D.Stage Anderson2D.Spatial Anderson2D.PathWarm
open Anderson2D.Warm
open scoped Real

noncomputable section

namespace AndersonEdge

/-! ### The data at the two mass scales -/

section Mass

variable {l : ℕ} [NeZero l]

/-- The data of §17.2 and the data of mass `(γY)⁻¹` have the same width, resolvent and field; the
masses are `u/Y` and `(γY)⁻¹`. -/
private theorem cleanStep_data (E u γ Y : ℝ) (p : (Site l → ℝ) × ℝ) (ν : Site l → ℂ) :
    ∃ (β : ℝ) (G : Matrix (Site l) (Site l) ℂ) (w : Site l → ℂ),
      clData E u γ Y p ν = ⟨u / Y, β, G, w⟩ ∧
        Anderson2D.Evol.clData E γ Y p ν = ⟨1 / (γ * Y), β, G, w⟩ :=
  ⟨Y ^ 2 * remVar γ p.2, ((Y⁻¹ : ℝ) : ℂ) • (fieldPencil (respHam p.1) E (remVar γ p.2) ν)⁻¹,
    fun x => ν x / (Y : ℂ), by simp only [clData], by simp only [Anderson2D.Evol.clData]⟩

/-- `J₀` of data of mass `M` is `M` times a quantity of the width, resolvent and field. -/
private theorem cleanStep_J (β : ℝ) (G : Matrix (Site l) (Site l) ℂ) (w : Site l → ℂ) :
    ∃ Q : ℝ, ∀ M : ℝ, 0 < M → (⟨M, β, G, w⟩ : RespData l).J 0 = M * Q := by
  obtain ⟨d₁, hd₁⟩ : ∃ d₁ : RespData l, d₁ = ⟨1, β, G, w⟩ := ⟨_, rfl⟩
  refine ⟨⨆ a, ∑ b, β * d₁.y b ^ 2 *
    (‖d₁.C a b‖ ^ 2 / (β * d₁.y a ^ 2 * (β * d₁.y b ^ 2))) ^ 2, fun M hM => ?_⟩
  have hM' := hM.ne'
  have hy : ∀ a, (⟨M, β, G, w⟩ : RespData l).y a = d₁.y a := fun a => by
    simp only [hd₁, RespData.y]
  have hC : ∀ a b, (⟨M, β, G, w⟩ : RespData l).C a b = d₁.C a b := fun a b => by
    simp only [hd₁, RespData.C, RespData.y, of_apply]
  have hmass : ∀ a, (⟨M, β, G, w⟩ : RespData l).mass a = β * d₁.y a ^ 2 / M := fun a => by
    simp only [RespData.mass, RespData.h, hy]
    ring
  have hD : ∀ a b, (⟨M, β, G, w⟩ : RespData l).D a b =
      M * (‖d₁.C a b‖ ^ 2 / (β * d₁.y a ^ 2 * (β * d₁.y b ^ 2))) := fun a b => by
    have e : M * (β * d₁.y a ^ 2 / M) * (β * d₁.y b ^ 2 / M) =
        β * d₁.y a ^ 2 * (β * d₁.y b ^ 2) / M := by
      field_simp
    simp only [RespData.D, hC, hmass, e]
    rw [div_div_eq_mul_div]
    ring
  rw [Real.mul_iSup_of_nonneg hM.le]
  unfold RespData.J
  refine iSup_congr fun a => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [hmass, hD, mul_zero, pow_zero, mul_one]
  field_simp

/-- `v` and `𝒱` do not depend on the mass. -/
private theorem cleanStep_vel (β : ℝ) (G : Matrix (Site l) (Site l) ℂ) (w : Site l → ℂ)
    {M N : ℝ} (hM : M ≠ 0) (hN : N ≠ 0) :
    (⟨M, β, G, w⟩ : RespData l).v = (⟨N, β, G, w⟩ : RespData l).v ∧
      (⟨M, β, G, w⟩ : RespData l).Vc = (⟨N, β, G, w⟩ : RespData l).Vc := by
  have hQ : ∀ K : ℝ, (⟨K, β, G, w⟩ : RespData l).Qd = (⟨1, β, G, w⟩ : RespData l).Qd :=
    fun K => by simp only [RespData.Qd, RespData.y]
  have hC : ∀ K : ℝ, (⟨K, β, G, w⟩ : RespData l).C = (⟨1, β, G, w⟩ : RespData l).C :=
    fun K => by simp only [RespData.C, RespData.y]
  have hS : ∀ K : ℝ, (⟨K, β, G, w⟩ : RespData l).S = (⟨1, β, G, w⟩ : RespData l).S :=
    fun K => by simp only [RespData.S, hQ K]
  have hmm : ∀ K : ℝ, K ≠ 0 → ∀ j, K * (⟨K, β, G, w⟩ : RespData l).mass j =
      β * (w j).im ^ 2 := fun K hK j => by
    simp only [RespData.mass, RespData.h, RespData.y]
    field_simp
  have hZ : ∀ K : ℝ, K ≠ 0 → (⟨K, β, G, w⟩ : RespData l).Zdir = fun j a =>
      if a = j then ((1 / Real.sqrt (β * (w j).im ^ 2) : ℝ) : ℂ) else 0 := fun K hK => by
    funext j a
    simp only [RespData.Zdir, hmm K hK]
  have hu : (⟨M, β, G, w⟩ : RespData l).u = (⟨N, β, G, w⟩ : RespData l).u := by
    funext j
    simp only [RespData.u, hS M, hS N, hQ M, hQ N, hZ M hM, hZ N hN]
  have hB : (⟨M, β, G, w⟩ : RespData l).B = (⟨N, β, G, w⟩ : RespData l).B := by
    simp only [RespData.B, hu, hC M, hC N, hZ M hM, hZ N hN]
  have hgd : (⟨M, β, G, w⟩ : RespData l).gd = (⟨N, β, G, w⟩ : RespData l).gd := by
    funext a
    simp only [RespData.gd, hB, hC M, hC N, hmm M hM, hmm N hN]
  have hv : (⟨M, β, G, w⟩ : RespData l).v = (⟨N, β, G, w⟩ : RespData l).v := by
    simp only [RespData.v, hS M, hS N, hgd]
  exact ⟨hv, by simp only [RespData.Vc, hv, hB]⟩

/-- At a state the data of §17.2 have `γu` times the `J₀` of the data of mass `(γY)⁻¹`, and the same
ratio `J₀/K` and quantity `bQty`. -/
private theorem cleanStep_compare {E u γ Y : ℝ} (hu : 0 < u) (hγ : 0 < γ) (hY : 0 < Y)
    (p : (Site l → ℝ) × ℝ) (ν : Site l → ℂ) :
    (clData E u γ Y p ν).J 0 = γ * u * (Anderson2D.Evol.clData E γ Y p ν).J 0 ∧
      (clData E u γ Y p ν).J 0 / (clData E u γ Y p ν).m =
        (Anderson2D.Evol.clData E γ Y p ν).J 0 / (Anderson2D.Evol.clData E γ Y p ν).m ∧
      bQty (clData E u γ Y p ν) = bQty (Anderson2D.Evol.clData E γ Y p ν) := by
  obtain ⟨β, G, w, e₁, e₂⟩ := cleanStep_data E u γ Y p ν
  obtain ⟨Q, hQ⟩ := cleanStep_J β G w
  have h₁ : 0 < u / Y := div_pos hu hY
  have h₂ : 0 < 1 / (γ * Y) := div_pos one_pos (mul_pos hγ hY)
  obtain ⟨hv, hVc⟩ := cleanStep_vel β G w h₁.ne' h₂.ne'
  have hm₁ : (clData E u γ Y p ν).m = u / Y := by rw [e₁]
  have hm₂ : (Anderson2D.Evol.clData E γ Y p ν).m = 1 / (γ * Y) := by rw [e₂]
  have hJ₁ : (clData E u γ Y p ν).J 0 = u / Y * Q := by rw [e₁, hQ _ h₁]
  have hJ₂ : (Anderson2D.Evol.clData E γ Y p ν).J 0 = 1 / (γ * Y) * Q := by rw [e₂, hQ _ h₂]
  have hratio : (clData E u γ Y p ν).J 0 / (clData E u γ Y p ν).m =
      (Anderson2D.Evol.clData E γ Y p ν).J 0 / (Anderson2D.Evol.clData E γ Y p ν).m := by
    rw [hm₁, hm₂, hJ₁, hJ₂, mul_div_cancel_left₀ Q h₁.ne', mul_div_cancel_left₀ Q h₂.ne']
  refine ⟨?_, hratio, ?_⟩
  · rw [hJ₁, hJ₂]
    field_simp
  · unfold bQty
    rw [hratio, e₁, e₂, hv, hVc]

end Mass

/-! ### The rates on the window `[0, s₀]` -/

/-- The rate `b₀ = 2𝔟^{.0032}e^{7s₀}Y/u` of §17.3 on `[0, s₀]`, `s₀ = dExp log 𝔟`:
`K(log u)²b₀^{1/3} ≤ 1` for large `u`, with `𝔟` large and `s₀ ≤ log u`. -/
theorem edgeStep_large (C Ab K : ℝ) (hC : 0 < C) (hAb : 1 ≤ Ab) (hK : 0 < K) :
    ∃ u₀ : ℝ, ∀ u 𝔟 : ℝ, u₀ ≤ u → 0 < 𝔟 → 𝔟 ≤ 2 * u → u ≤ 𝔟 ^ Ab →
      K ≤ u ∧ 1 ≤ Real.log u ∧ 1 ≤ 𝔟 ∧ 0 ≤ dExp * Real.log 𝔟 ∧
        dExp * Real.log 𝔟 ≤ Real.log u ∧ ∀ Y : ℝ, 0 < Y → Y ≤ C →
          K * (Real.log u ^ 2 * (2 * (𝔟 ^ (0.0032 : ℝ) *
            Real.exp (7 * (dExp * Real.log 𝔟))) * (Y / u)) ^ (1 / 3 : ℝ)) ≤ 1 := by
  obtain ⟨M₁, hM₁⟩ := Filter.eventually_atTop.1
    (highRatioSteps_logPow (K * (1 + 2 * C)) 2 (1 / 10) 1 (by norm_num) one_pos)
  refine ⟨max M₁ (max K (Real.exp 1 + 2)), fun u 𝔟 hu h𝔟 h𝔟2 hub => ?_⟩
  have h1 : M₁ ≤ u := (le_max_left _ _).trans hu
  have h2 : K ≤ u := ((le_max_left _ _).trans (le_max_right _ _)).trans hu
  have h3 : Real.exp 1 + 2 ≤ u := ((le_max_right _ _).trans (le_max_right _ _)).trans hu
  have hu2 : 2 ≤ u := by linarith [Real.exp_pos 1]
  have hu0 : 0 < u := by linarith
  have hΛ : 1 ≤ Real.log u := (Real.le_log_iff_exp_le hu0).2 (by linarith)
  have h𝔟1 : 1 ≤ 𝔟 := by
    by_contra h
    have := Real.rpow_le_one h𝔟.le (not_le.1 h).le (by linarith : (0 : ℝ) ≤ Ab)
    linarith
  have hl𝔟 : 0 ≤ Real.log 𝔟 := Real.log_nonneg h𝔟1
  have hd : dExp = 1e-10 := rfl
  have hl2 : Real.log 𝔟 ≤ 2 * Real.log u := by
    have h4 : Real.log 𝔟 ≤ Real.log (2 * u) := Real.log_le_log h𝔟 h𝔟2
    rw [Real.log_mul two_ne_zero hu0.ne'] at h4
    have h5 : Real.log 2 ≤ Real.log u := Real.log_le_log two_pos hu2
    linarith
  refine ⟨h2, hΛ, h𝔟1, by rw [hd]; positivity, by rw [hd]; linarith, fun Y hY hYC => ?_⟩
  have h𝔟u : 𝔟 ≤ u ^ (2 : ℝ) := by
    rw [Real.rpow_two]
    nlinarith
  have he : 𝔟 ^ (0.0032 : ℝ) * Real.exp (7 * (dExp * Real.log 𝔟)) ≤ u ^ (0.01 : ℝ) := by
    have e1 : Real.exp (7 * (dExp * Real.log 𝔟)) = 𝔟 ^ (7 * dExp) := by
      rw [Real.rpow_def_of_pos h𝔟]
      ring_nf
    rw [e1, ← Real.rpow_add h𝔟]
    calc 𝔟 ^ ((0.0032 : ℝ) + 7 * dExp) ≤ 𝔟 ^ (0.005 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le h𝔟1 (by rw [hd]; norm_num)
      _ ≤ (u ^ (2 : ℝ)) ^ (0.005 : ℝ) := Real.rpow_le_rpow h𝔟.le h𝔟u (by norm_num)
      _ = u ^ (0.01 : ℝ) := by rw [← Real.rpow_mul hu0.le]; norm_num
  have hb : 2 * (𝔟 ^ (0.0032 : ℝ) * Real.exp (7 * (dExp * Real.log 𝔟))) * (Y / u) ≤
      2 * C * u ^ (-(0.3 : ℝ)) := by
    calc _ ≤ 2 * u ^ (0.01 : ℝ) * (C / u) := by gcongr
      _ = 2 * C * u ^ ((0.01 : ℝ) - 1) := by rw [Real.rpow_sub_one hu0.ne']; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)) (by positivity)
  have hr : (2 * (𝔟 ^ (0.0032 : ℝ) * Real.exp (7 * (dExp * Real.log 𝔟))) * (Y / u)) ^
      (1 / 3 : ℝ) ≤ (1 + 2 * C) / u ^ (1 / 10 : ℝ) := by
    refine (Real.rpow_le_rpow (by positivity) hb (by norm_num)).trans ?_
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hu0.le,
      show -(0.3 : ℝ) * (1 / 3) = -(1 / 10 : ℝ) by norm_num, Real.rpow_neg hu0.le,
      ← div_eq_mul_inv]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have h6 : (2 * C) ^ (1 / 3 : ℝ) ≤ (1 + 2 * C) ^ (1 / 3 : ℝ) :=
      Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
    have h7 : (1 + 2 * C) ^ (1 / 3 : ℝ) ≤ 1 + 2 * C := by
      conv_rhs => rw [← Real.rpow_one (1 + 2 * C)]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    exact h6.trans h7
  refine le_trans ?_ (hM₁ u h1)
  calc _ ≤ K * (Real.log u ^ 2 * ((1 + 2 * C) / u ^ (1 / 10 : ℝ))) := by gcongr
    _ = _ := by
      rw [Real.rpow_two]
      ring

/-- The start of §17.3: the bound `J(0) ≤ C(1 + log u)⁵` of §17.2 is below `𝔟^{.0031}` for large
`u`. -/
theorem edgeStep_start (C Ab : ℝ) (hC : 0 < C) (hAb : 1 ≤ Ab) :
    ∃ u₀ : ℝ, ∀ u 𝔟 : ℝ, u₀ ≤ u → 0 < 𝔟 → 𝔟 ≤ 2 * u → u ≤ 𝔟 ^ Ab →
      C * (1 + Real.log u) ^ 5 ≤ 𝔟 ^ (0.0031 : ℝ) := by
  have hAb0 : 0 < Ab := by linarith
  obtain ⟨M₁, hM₁⟩ := Filter.eventually_atTop.1
    (highRatioSteps_logPow (32 * C) 5 (0.0031 / Ab) 1 (div_pos (by norm_num) hAb0) one_pos)
  refine ⟨max M₁ (Real.exp 1), fun u 𝔟 hu h𝔟 _ hub => ?_⟩
  have hue : Real.exp 1 ≤ u := (le_max_right _ _).trans hu
  have hu0 : 0 < u := (Real.exp_pos 1).trans_le hue
  have hΛ : 1 ≤ Real.log u := (Real.le_log_iff_exp_le hu0).2 hue
  have h1 := hM₁ u ((le_max_left _ _).trans hu)
  have hp : 0 < u ^ (0.0031 / Ab) := Real.rpow_pos_of_pos hu0 _
  have h2 : u ^ (0.0031 / Ab) ≤ 𝔟 ^ (0.0031 : ℝ) := by
    calc u ^ (0.0031 / Ab) ≤ (𝔟 ^ Ab) ^ (0.0031 / Ab) :=
          Real.rpow_le_rpow hu0.le hub (div_nonneg (by norm_num) hAb0.le)
      _ = 𝔟 ^ (0.0031 : ℝ) := by rw [← Real.rpow_mul h𝔟.le, mul_div_cancel₀ _ hAb0.ne']
  refine le_trans ?_ h2
  have h3 : (1 + Real.log u) ^ 5 ≤ 32 * Real.log u ^ 5 := by
    calc (1 + Real.log u) ^ 5 ≤ (2 * Real.log u) ^ 5 :=
          pow_le_pow_left₀ (by linarith) (by linarith) 5
      _ = 32 * Real.log u ^ 5 := by ring
  have h4 : Real.log u ^ (5 : ℝ) = Real.log u ^ 5 := by
    rw [show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [h4, ← mul_div_assoc, div_le_one hp] at h1
  calc C * (1 + Real.log u) ^ 5 ≤ C * (32 * Real.log u ^ 5) :=
        mul_le_mul_of_nonneg_left h3 hC.le
    _ = 32 * C * Real.log u ^ 5 := by ring
    _ ≤ _ := h1

/-! ### A node before the stop -/

/-- The node times of a grid lie between `0` and the last one. -/
private theorem cleanStep_time {n : ℕ} (g : GridNodes n) (k : ℕ) :
    0 ≤ gridTime g k ∧ gridTime g k ≤ g.time (Fin.last n) :=
  ⟨g.time_zero.symm.le.trans (g.strictMono.monotone (Fin.zero_le _)),
    g.strictMono.monotone (Fin.le_last _)⟩

/-- §17.3 at a node before the stop: `J₀/K ≤ b₀` and `√ε + ‖𝒱‖ + ‖v‖_∞ ≤ C₃ log u √b₀`,
`ε = J₀/K`. -/
theorem edgeStep_node (c C Ab B₀ aρ : ℝ) (hc : 0 < c) (hC : 0 < C) (hAb : 1 ≤ Ab)
    (hB₀ : 40 < B₀) (haρ : 19 ≤ aρ) :
    ∃ C₃ u₁ : ℝ, 0 < C₃ ∧ ∀ u γ 𝔟 : ℝ, u₁ ≤ u →
    ∀ (L : ℕ) [NeZero L] (E : ℝ) (m : ℂ), EdgeClean Ab B₀ c C u γ 𝔟 L E m →
    ∀ (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)] (g : GridNodes n),
    g.time (Fin.last n) ≤ Real.log u →
    ∀ (ω : GridSpace (Site L) n Ωs) (k : ℕ), gridTime g k ≤ dExp * Real.log 𝔟 →
    let ρ := ((L : ℝ) ^ 2) ^ (-aρ)
    let b₀ := 2 * (𝔟 ^ (0.0032 : ℝ) * Real.exp (7 * (dExp * Real.log 𝔟))) * (m.im / u)
    EdgeNode E u γ 𝔟 c ρ m g ω k →
      (edgeDk E u γ ρ m g ω k).J 0 / (edgeDk E u γ ρ m g ω k).m ≤ b₀ ∧
        bQty (edgeDk E u γ ρ m g ω k) ≤ C₃ * Real.log u * Real.sqrt b₀ := by
  have hm1 : 0 < min 1 c := lt_min one_pos hc
  have hCa : 1 ≤ 4 / min 1 c := by
    rw [le_div_iff₀ hm1]
    linarith [min_le_left 1 c]
  obtain ⟨uB, hbr⟩ := edgeNode_branch c C Ab B₀ aρ hc hC hAb hB₀ haρ
  obtain ⟨Cq, hCq, hbq⟩ := bQty_le (4 / min 1 c) (4 * B₀ + 10) hCa (by linarith)
  refine ⟨2 * Cq, max uB (Real.exp 1), by positivity,
    fun u γ 𝔟 hu L _ E m h n Ωs _ g hg ω k hk => ?_⟩
  intro ρ b₀ hnode
  obtain ⟨⟨-, hmar⟩, hJ⟩ := hnode
  have huB : uB ≤ u := (le_max_left _ _).trans hu
  have hue : Real.exp 1 ≤ u := (le_max_right _ _).trans hu
  have hu0 : 0 < u := (Real.exp_pos 1).trans_le hue
  have hΛ : 1 ≤ Real.log u := (Real.le_log_iff_exp_le hu0).2 hue
  have hY0 : 0 < m.im := lt_of_lt_of_le hc h.free.im_ge
  have hγ : 0 < γ := h.base.1
  have h𝔟 : 0 < 𝔟 := h.base.2.2.1
  obtain ⟨hs0, hsl⟩ := cleanStep_time g k
  obtain ⟨p, hp⟩ : ∃ p : (Site L → ℝ) × ℝ, p = (gridX g γ k ω, gridTime g k) := ⟨_, rfl⟩
  obtain ⟨ν₀, hν₀⟩ : ∃ ν₀ : Site L → ℂ, ν₀ = (rootPath E γ ρ m g ω k).getD 0 := ⟨_, rfl⟩
  have hps : p.2 = gridTime g k := by rw [hp]
  rw [← hp, ← hν₀] at hmar
  obtain ⟨hst, hνp, -⟩ := hbr u γ 𝔟 huB L E m h p ν₀ (hps ▸ hs0) (hps ▸ hsl.trans hg) hmar
  obtain ⟨ν, hν⟩ : ∃ ν : (Site L → ℝ) × ℝ → Site L → ℂ,
      ν = fun q => (contStep E γ ρ q ν₀).getD 0 := ⟨_, rfl⟩
  obtain ⟨U, hst'⟩ : ∃ U, BranchState E γ m.im (4 * B₀ + 10) (4 / min 1 c) u ν U p :=
    ⟨_, by rw [hν]; exact hst⟩
  have hνp' : ν p = ν₀ := by rw [hν]; exact hνp
  have hcl : branchCl E γ m.im ν p = Anderson2D.Evol.clData E γ m.im p ν₀ := by
    simp only [branchCl, hνp']
  have hd : edgeDk E u γ ρ m g ω k = clData E u γ m.im p ν₀ := by
    simp only [edgeDk, hp, hν₀]
  obtain ⟨-, hratio, hbQ⟩ := cleanStep_compare (E := E) hu0 hγ hY0 p ν₀
  have hmd : (clData E u γ m.im p ν₀).m = u / m.im := by simp only [clData]
  have h1 : (clData E u γ m.im p ν₀).J 0 / (clData E u γ m.im p ν₀).m ≤ b₀ / 2 := by
    rw [hd] at hJ
    rw [hmd, div_le_iff₀ (div_pos hu0 hY0)]
    refine hJ.trans ?_
    have e : b₀ / 2 * (u / m.im) =
        𝔟 ^ (0.0032 : ℝ) * Real.exp (7 * (dExp * Real.log 𝔟)) := by
      simp only [b₀]
      field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith))
      (Real.rpow_nonneg h𝔟.le _)
  have hb0 : 0 ≤ b₀ := by
    simp only [b₀]
    positivity
  have h2 := h1.trans (half_le_self hb0)
  refine ⟨by rw [hd]; exact h2, ?_⟩
  have hb := hbq L E γ m.im u ν U p hst'
  rw [hcl, ← hratio] at hb
  rw [hd, hbQ]
  refine hb.trans ?_
  calc _ ≤ Cq * (2 * Real.log u) * Real.sqrt b₀ :=
        mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) hCq.le) (Real.sqrt_le_sqrt h2)
          (Real.sqrt_nonneg _) (mul_nonneg hCq.le (by linarith))
    _ = 2 * Cq * Real.log u * Real.sqrt b₀ := by ring

/-! ### The fourth-moment ratio at a node -/

/-- The ratio of the fourth moments at a node (§17.3), for the barrier `B(s) = a(e^{7s} + 1/10)`,
`a ≥ 1`: if `J₀ ≤ B` and `(1 + log u)(B/K)^{1/3} ≤ δ`, the generator of `X_x` is at most
`−(15/11)X_x + 1/8` and its bracket is at most `C₄(B/K)^{1/3}`. In the units of the ratio the
barrier is `B/(γu)`. -/
theorem edgeStep_ratioNode (c C Ab B₀ aρ : ℝ) (hc : 0 < c) (hC : 0 < C) (hAb : 1 ≤ Ab)
    (hB₀ : 40 < B₀) (haρ : 19 ≤ aρ) :
    ∃ C₄ δ u₁ : ℝ, 0 < C₄ ∧ 0 < δ ∧ ∀ u γ 𝔟 : ℝ, u₁ ≤ u →
    ∀ (L : ℕ) [NeZero L] (E : ℝ) (m : ℂ), EdgeClean Ab B₀ c C u γ 𝔟 L E m → ∀ a : ℝ, 1 ≤ a →
    ∀ (p : (Site L → ℝ) × ℝ) (ν₀ : Site L → ℂ), 0 ≤ p.2 → p.2 ≤ Real.log u →
    comparisonNode_margin E u γ c m p ν₀ →
    let ρ := ((L : ℝ) ^ 2) ^ (-aρ)
    let d := clData E u γ m.im p ν₀
    let B := tsCompareSteps_barrier a
    let B' := fun s => B s / (γ * u)
    let F := tsCompareSteps_ratio E γ m.im ρ B' ν₀
    d.J 0 ≤ B p.2 → (1 + Real.log u) * (B p.2 / d.m) ^ (1 / 3 : ℝ) ≤ δ →
    ∀ x : Site L,
      F p x x = (fourthX E γ m.im (fun _ => ν₀) B' x p : ℂ) ∧
      (genM γ F p x x).re ≤ -(15 / 11) * fourthX E γ m.im (fun _ => ν₀) B' x p + 1 / 8 ∧
      remVar γ p.2 * ∑ y, ‖comparisonStep_lin F p y x x‖ ^ 2 ≤
        C₄ * (B p.2 / d.m) ^ (1 / 3 : ℝ) := by
  have hm1 : 0 < min 1 c := lt_min one_pos hc
  have hCa : 1 ≤ 4 / min 1 c := by
    rw [le_div_iff₀ hm1]
    linarith [min_le_left 1 c]
  obtain ⟨uB, hbr⟩ := edgeNode_branch c C Ab B₀ aρ hc hC hAb hB₀ haρ
  obtain ⟨C₄, hC₄, hfour⟩ := cl_fourth (4 / min 1 c) (4 * B₀ + 10) hCa (by linarith)
  obtain ⟨δ, hδ, hfour⟩ := hfour (1 / 8) (by norm_num)
  refine ⟨C₄, δ, uB, hC₄, hδ, fun u γ 𝔟 hu L _ E m h a ha p ν₀ hs0 hsT hmar => ?_⟩
  intro ρ d B B' F hJ hsmall x
  obtain ⟨hst, hνp, -⟩ := hbr u γ 𝔟 hu L E m h p ν₀ hs0 hsT hmar
  obtain ⟨ν, hν⟩ : ∃ ν : (Site L → ℝ) × ℝ → Site L → ℂ,
      ν = fun q => (contStep E γ ρ q ν₀).getD 0 := ⟨_, rfl⟩
  obtain ⟨U, hst'⟩ : ∃ U, BranchState E γ m.im (4 * B₀ + 10) (4 / min 1 c) u ν U p :=
    ⟨_, by rw [hν]; exact hst⟩
  have hνp' : ν p = ν₀ := by rw [hν]; exact hνp
  have hγ : 0 < γ := hst'.1
  have hY : 0 < m.im := hst'.2.1
  have hu0 : 0 < u := one_pos.trans hst'.2.2.1
  have hγu : 0 < γ * u := mul_pos hγ hu0
  have hB' : ∀ s, B' s = a * (Real.exp (7 * s) + 1 / 10) / (γ * u) := fun s => by
    simp only [B', B, tsCompareSteps_barrier]
  have ha0 : 0 < a := by linarith
  have hB'pos : 0 < B' p.2 := by
    rw [hB']
    have := Real.exp_pos (7 * p.2)
    positivity
  have hder : HasDerivAt B' (a * (Real.exp (7 * p.2) * 7) / (γ * u)) p.2 := by
    have e : B' = fun s => a * (Real.exp (7 * s) + 1 / 10) / (γ * u) := funext hB'
    have h1 : HasDerivAt (fun s : ℝ => Real.exp (7 * s)) (Real.exp (7 * p.2) * 7) p.2 := by
      simpa using ((hasDerivAt_id p.2).const_mul 7).exp
    rw [e]
    exact ((h1.add_const _).const_mul a).div_const _
  obtain ⟨-, hmass, -, -, hP0, hrev, hrow, hBX, -⟩ :=
    highRatioSteps_node (E := E) hγ hY hmar.1
  -- the data at the state, at the two mass scales
  have hbc : branchCl E γ m.im ν p = Anderson2D.Evol.clData E γ m.im p ν₀ := by
    simp only [branchCl, hνp']
  have hbc0 : branchCl E γ m.im (fun _ => ν₀) p = Anderson2D.Evol.clData E γ m.im p ν₀ := by
    simp only [branchCl]
  obtain ⟨hJJ, -, -⟩ := cleanStep_compare (E := E) hu0 hγ hY p ν₀
  have hdm : d.m = u / m.im := by simp only [d, clData]
  have hlm : (Anderson2D.Evol.clData E γ m.im p ν₀).m = 1 / (γ * m.im) := by
    simp only [Anderson2D.Evol.clData]
  have hBB : B' p.2 = B p.2 / (γ * u) := by simp only [B']
  have hJl : (Anderson2D.Evol.clData E γ m.im p ν₀).J 0 ≤ B' p.2 := by
    have hJ1 : (clData E u γ m.im p ν₀).J 0 ≤ B p.2 := hJ
    rw [hBB, le_div_iff₀ hγu, mul_comm, ← hJJ]
    exact hJ1
  have hbm : B' p.2 / (Anderson2D.Evol.clData E γ m.im p ν₀).m = B p.2 / d.m := by
    rw [hlm, hdm, hBB]
    field_simp
  obtain ⟨hdr, hno⟩ := hfour L E γ m.im u ν U p B' x hst' hB'pos hder.differentiableAt
    (by rw [hbc]; exact hJl) (by rw [hbc, hbm]; exact hsmall)
  have hFf : (fun q => F q x x) = fun q => (fourthX E γ m.im ν B' x q : ℂ) := by
    funext q
    simp only [F, tsCompareSteps_ratio, diagonal_apply_eq, hν]
  have hX : fourthX E γ m.im ν B' x p = fourthX E γ m.im (fun _ => ν₀) B' x p := by
    simp only [fourthX, hbc, hbc0]
  have hβ : 0 < remVar γ p.2 := mul_pos hγ (Real.exp_pos _)
  refine ⟨?_, ?_, ?_⟩
  · rw [show F p x x = (fourthX E γ m.im ν B' x p : ℂ) from congrFun hFf p, hX]
  · have eg : genM γ F p x x = gen γ (fun q => (fourthX E γ m.im ν B' x q : ℂ)) p := by
      simp only [genM, of_apply, hFf]
    rw [eg, ← hX]
    rw [hbc] at hdr
    have hsq := hBX B' x hB'pos.ne'
    rw [← hX] at hsq
    have hM := highRatioSteps_markov (Anderson2D.Evol.clData E γ m.im p ν₀).mass
      (Anderson2D.Evol.clData E γ m.im p ν₀).P hmass hP0 hrev hrow
      (fun i => (Anderson2D.Evol.clData E γ m.im p ν₀).D i x)
    rw [hsq] at hM
    have hX0 : 0 ≤ fourthX E γ m.im ν B' x p := by
      have h0 : 0 ≤ ∑ i, (Anderson2D.Evol.clData E γ m.im p ν₀).mass i *
          (Anderson2D.Evol.clData E γ m.im p ν₀).D i x ^ 2 :=
        Finset.sum_nonneg fun i _ => mul_nonneg (hmass i).le (sq_nonneg _)
      rw [hsq] at h0
      exact nonneg_of_mul_nonneg_right h0 hB'pos
    have hD : 70 / 11 ≤ deriv B' p.2 / B' p.2 := by
      rw [le_div_iff₀ hB'pos, hder.deriv, hB', ← mul_div_assoc]
      refine div_le_div_of_nonneg_right ?_ hγu.le
      have he : 1 ≤ Real.exp (7 * p.2) := Real.one_le_exp (by linarith)
      nlinarith [mul_le_mul_of_nonneg_left he ha0.le]
    have h6 : 6 * (∑ i, (Anderson2D.Evol.clData E γ m.im p ν₀).mass i *
          (Anderson2D.Evol.clData E γ m.im p ν₀).D i x *
          ∑ k, (Anderson2D.Evol.clData E γ m.im p ν₀).P i k *
            (Anderson2D.Evol.clData E γ m.im p ν₀).D k x) / B' p.2 ≤
        6 * fourthX E γ m.im ν B' x p := by
      rw [div_le_iff₀ hB'pos]
      linarith
    have h7 := mul_le_mul_of_nonneg_right hD hX0
    refine hdr.trans ?_
    linarith
  · have e : remVar γ p.2 * ∑ y, ‖comparisonStep_lin F p y x x‖ ^ 2 =
        ∑ j, ‖noiseCoef γ (fun q => (fourthX E γ m.im ν B' x q : ℂ)) p j‖ ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      have e1 : (fun Z => F (Z, p.2) x x) = fun Z => (fourthX E γ m.im ν B' x (Z, p.2) : ℂ) :=
        funext fun Z => congrFun hFf (Z, p.2)
      simp only [comparisonStep_lin, noiseCoef, of_apply, e1, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt hβ.le]
    rw [e]
    rw [hbc, hbm] at hno
    exact hno

end AndersonEdge
