module

public import AndersonEdge.Warm.CleanSplit

/-!
# The smoothing (17.8) [eq:W8] on `[s₀/2, s₀]`
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory Filter
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Fourier Anderson2D.Stage Anderson2D.Spatial Anderson2D.PathWarm
open Anderson2D.Warm
open scoped Real

noncomputable section

namespace AndersonEdge

/-! ### The norm of `Q` -/

open scoped Matrix.Norms.L2Operator in
/-- `‖Q‖ ≤ a + b` from `‖Q − R‖ ≤ a` and `‖R‖ ≤ b`. -/
private theorem cleanSmooth_opNorm_le {l : ℕ} [NeZero l] {Q R : Matrix (Site l) (Site l) ℂ}
    {a b : ℝ} (hb : 0 ≤ b) (h1 : opNorm (Q - R) ≤ a) (h2 : OpNormLe R b) : opNorm Q ≤ a + b := by
  rw [lateSmoothSteps_opNorm_eq] at h1 ⊢
  exact (norm_le_norm_sub_add Q R).trans (add_le_add h1 ((lateSmoothSteps_opNormLe_iff hb).1 h2))

/-- The two terms of `‖Q‖ ≤ ‖Q − Q̄_s‖ + ‖Q̄_s‖` (§17.4):
`u^{−.29} + e^{−s}/c₁ ≤ 𝔟^{−dExp/4}` for `s ≥ dExp log 𝔟/2`, `log u ≥ 4` and
`4 log(2/c₁)/dExp ≤ log 𝔟`. -/
private theorem cleanSmooth_num {u 𝔟 s c₁ : ℝ} (hu : 0 < u) (h𝔟 : 0 < 𝔟) (h𝔟u : 𝔟 ≤ 2 * u)
    (hc : 0 < c₁) (hΛ : 4 ≤ Real.log u) (hx : 4 * Real.log (2 / c₁) / dExp ≤ Real.log 𝔟)
    (hs : dExp * Real.log 𝔟 / 2 ≤ s) :
    u ^ (-(0.29 : ℝ)) + Real.exp (-s) / c₁ ≤ 𝔟 ^ (-(dExp / 4)) := by
  have hdp : (0 : ℝ) < dExp := by unfold dExp; norm_num
  have hd1 : dExp ≤ 1 / 1000 := by unfold dExp; norm_num
  obtain ⟨x, hxd⟩ : ∃ x : ℝ, x = Real.log 𝔟 := ⟨_, rfl⟩
  rw [← hxd] at hx hs
  have h2x : x ≤ Real.log 2 + Real.log u := by
    rw [hxd, ← Real.log_mul (by norm_num) hu.ne']
    exact Real.log_le_log h𝔟 h𝔟u
  have hl2 : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have hl20 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have e𝔟 : 𝔟 ^ (-(dExp / 4)) = Real.exp (-(dExp / 4 * x)) := by
    rw [Real.rpow_def_of_pos h𝔟, ← hxd]; ring_nf
  have eu : u ^ (-(0.29 : ℝ)) = Real.exp (-(0.29 * Real.log u)) := by
    rw [Real.rpow_def_of_pos hu]; ring_nf
  have h1 : u ^ (-(0.29 : ℝ)) ≤ 𝔟 ^ (-(dExp / 4)) / 2 := by
    have ehalf : Real.exp (-(dExp / 4 * x)) / 2 = Real.exp (-(dExp / 4 * x) - Real.log 2) := by
      rw [Real.exp_sub, Real.exp_log two_pos]
    rw [eu, e𝔟, ehalf]
    refine Real.exp_le_exp.2 ?_
    have h3 : dExp / 4 * x ≤ dExp / 4 * (Real.log 2 + Real.log u) :=
      mul_le_mul_of_nonneg_left h2x (by positivity)
    have h4 : dExp / 4 * (Real.log 2 + Real.log u) ≤
        1 / 1000 / 4 * (Real.log 2 + Real.log u) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    linarith
  have h2 : Real.exp (-s) / c₁ ≤ 𝔟 ^ (-(dExp / 4)) / 2 := by
    have h3 : Real.log (2 / c₁) ≤ dExp / 4 * x := by
      rw [div_le_iff₀ hdp] at hx
      linarith [mul_comm x dExp]
    have h4 : 2 / c₁ ≤ Real.exp (dExp / 4 * x) :=
      (Real.log_le_iff_le_exp (by positivity)).1 h3
    have h5 : Real.exp (-s) ≤ Real.exp (-(dExp / 4 * x)) * Real.exp (-(dExp / 4 * x)) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.2 (by linarith)
    have h6 : Real.exp (-(dExp / 4 * x)) ≤ c₁ / 2 := by
      rw [Real.exp_neg]
      calc (Real.exp (dExp / 4 * x))⁻¹ ≤ (2 / c₁)⁻¹ := inv_anti₀ (by positivity) h4
        _ = c₁ / 2 := inv_div _ _
    rw [e𝔟, div_le_iff₀ hc]
    calc Real.exp (-s) ≤ Real.exp (-(dExp / 4 * x)) * Real.exp (-(dExp / 4 * x)) := h5
      _ ≤ Real.exp (-(dExp / 4 * x)) * (c₁ / 2) :=
        mul_le_mul_of_nonneg_left h6 (Real.exp_pos _).le
      _ = Real.exp (-(dExp / 4 * x)) / 2 * c₁ := by ring
  linarith

/-- `Q` is small on `[s₀/2, s₀]` (§17.4): under the bounds of §17.3 at a node,
`‖Q‖ ≤ 𝔟^{−dExp/4}`. -/
theorem edgeSmooth_Q (c C Ab B₀ Ca : ℝ) (hc : 0 < c) (hC : 0 < C) (hAb : 1 ≤ Ab) (hCa : 0 < Ca) :
    ∃ u₁ : ℝ, ∀ u γ 𝔟 : ℝ, u₁ ≤ u → ∀ (L : ℕ) [NeZero L] (E : ℝ) (m : ℂ),
    EdgeClean Ab B₀ c C u γ 𝔟 L E m → ∀ (d : RespData L) (s b : ℝ),
    dExp * Real.log 𝔟 / 2 ≤ s →
    TsFlowAt d (clData E u γ m.im (0, 0) (fun _ => m)) m s u 𝔟 Ca b →
      opNorm (analyticQ d.G d.β) ≤ 𝔟 ^ (-(dExp / 4)) := by
  have hcc : 0 < min 1 c := lt_min one_pos hc
  have hdp : (0 : ℝ) < dExp := by unfold dExp; norm_num
  refine ⟨max (Real.exp (Ab * (4 * Real.log (2 / min 1 c) / dExp))) (Real.exp 4),
    fun u γ 𝔟 hu L _ E m h d s b hs hflow => ?_⟩
  have hu4 : Real.exp 4 ≤ u := (le_max_right _ _).trans hu
  have hu0 : 0 < u := lt_of_lt_of_le (Real.exp_pos 4) hu4
  have h𝔟0 : 0 < 𝔟 := h.base.2.2.1
  have h𝔟u : 𝔟 ≤ 2 * u := h.base.2.2.2.1
  have hub : u ≤ 𝔟 ^ Ab := h.base.2.2.2.2.1
  have hΛx : Real.log u ≤ Ab * Real.log 𝔟 := by
    have := Real.log_le_log hu0 hub
    rwa [Real.log_rpow h𝔟0] at this
  have hΛ4 : 4 ≤ Real.log u := (Real.le_log_iff_exp_le hu0).2 hu4
  have hx : 4 * Real.log (2 / min 1 c) / dExp ≤ Real.log 𝔟 := by
    have h4 : Ab * (4 * Real.log (2 / min 1 c) / dExp) ≤ Real.log u := by
      rw [Real.le_log_iff_exp_le hu0]
      exact (le_max_left _ _).trans hu
    exact le_of_mul_le_mul_left (h4.trans hΛx) (by linarith)
  have hx0 : 0 ≤ Real.log 𝔟 :=
    (pos_of_mul_pos_right (lt_of_lt_of_le (by norm_num) (hΛ4.trans hΛx)) (by linarith)).le
  have hs0 : 0 ≤ s :=
    le_trans (div_nonneg (mul_nonneg hdp.le hx0) zero_le_two) hs
  have hQQ : opNorm (analyticQ d.G d.β - refQ (analyticQ
      (clData (l := L) E u γ m.im (0, 0) (fun _ => m)).G
      (clData (l := L) E u γ m.im (0, 0) (fun _ => m)).β) s) ≤ u ^ (-(0.29 : ℝ)) :=
    hflow.2.2.2.2.2.1
  refine (cleanSmooth_opNorm_le (div_nonneg (Real.exp_pos _).le hcc.le) hQQ
    (edgeRefQ_le hc h s hs0)).trans ?_
  exact cleanSmooth_num hu0 h𝔟0 h𝔟u hcc hΛ4 hx hs

/-! ### A node of the grid behind a given node -/

/-- A grid of small mesh ending at `s₀` has, for every node with `s_k ≥ s₀/2`, a node `r ≤ k` with
`s₀/2000 ≤ s_k − s_r ≤ s₀/2000 + 1` (§17.4). -/
theorem edgeSmooth_grid {n : ℕ} (g : GridNodes n) {s₀ : ℝ} (hs₀ : 0 ≤ s₀)
    (hmesh : g.mesh ≤ 1) (k : ℕ) (hk : k ≤ n) (hks : s₀ / 2 ≤ gridTime g k) :
    ∃ r : ℕ, r ≤ k ∧ s₀ / 2000 ≤ gridTime g k - gridTime g r ∧
      gridTime g k - gridTime g r ≤ s₀ / 2000 + 1 := by
  classical
  have hgrid := lateSteps_grid g
  have h0 : gridTime g 0 ≤ gridTime g k - s₀ / 2000 := by
    rw [hgrid.1]
    linarith
  obtain ⟨r, hr⟩ : ∃ r, r = Nat.findGreatest
      (fun j => gridTime g j ≤ gridTime g k - s₀ / 2000) k := ⟨_, rfl⟩
  have hrk : r ≤ k := hr ▸ Nat.findGreatest_le k
  have hrs : gridTime g r ≤ gridTime g k - s₀ / 2000 := by
    rw [hr]
    exact Nat.findGreatest_spec (P := fun j => gridTime g j ≤ gridTime g k - s₀ / 2000)
      (Nat.zero_le k) h0
  refine ⟨r, hrk, by linarith, ?_⟩
  rcases hrk.lt_or_eq with hlt | heq
  · have h1 : gridTime g k - s₀ / 2000 < gridTime g (r + 1) :=
      not_le.1 (Nat.findGreatest_is_greatest
        (P := fun j => gridTime g j ≤ gridTime g k - s₀ / 2000) (n := k) (k := r + 1)
        (by rw [← hr]; exact Nat.lt_succ_self r) hlt)
    have h2 : gridTime g (r + 1) - gridTime g r ≤ 1 := (hgrid.2.2.2.1 r).trans hmesh
    linarith
  · rw [heq, sub_self]
    linarith

/-! ### The split after `s₀/2` -/

/-- `SmoothSplit` with the constant `C₁` gives it with every constant `C₂ ≥ C₁`. -/
private theorem cleanSmooth_mono {l : ℕ} [NeZero l] {d : RespData l} {C₁ C₂ t : ℝ} (h : C₁ ≤ C₂)
    (hs : SmoothSplit d C₁ t) : SmoothSplit d C₂ t := by
  obtain ⟨T, R, e, h1, h2, h3, h4, h5, h6, h7, h8⟩ := hs
  exact ⟨T, R, e, h1, h2, h3, h4,
    fun f a => (h5 f a).trans (mul_le_mul_of_nonneg_right h (Real.sqrt_nonneg _)), h6, h7, h8⟩

/-- The smoothing (17.8) [eq:W8] on `[s₀/2, s₀]`: outside probability `u^{−D_*}`, before the stop,
the split holds with `‖𝒯‖ ≤ C_a` and `‖ℰ‖ + ‖Q‖ ≤ 𝔟^{−dExp/4000}` at every node there. -/
theorem edgeSmooth_prob (c C : ℝ) (hc : 0 < c) (hC : 0 < C) :
    ∃ Ct : ℝ, 0 < Ct ∧
    ∀ Ab B₀ DS aρ : ℝ, 1 ≤ Ab → 40 < B₀ → 0 < DS → 19 ≤ aρ →
    ∃ Ag u₀ : ℝ, ∀ u γ 𝔟 : ℝ, u₀ ≤ u → ∀ (L : ℕ) [NeZero L] (E : ℝ) (m : ℂ),
    EdgeClean Ab B₀ c C u γ 𝔟 L E m →
    ∀ (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (g : GridNodes n),
    g.time (Fin.last n) = dExp * Real.log 𝔟 → g.MeshCond ((L : ℝ) ^ 2) Ag →
    let ρ := ((L : ℝ) ^ 2) ^ (-aρ)
    ∀ Ca : ℝ, Ct ≤ Ca →
    (gridMeasure P).real {ω : GridSpace (Site L) n Ωs | n < edgeStop E u γ 𝔟 c ρ m g ω ∧
      ¬ ∀ k : ℕ, k ≤ n → dExp * Real.log 𝔟 / 2 ≤ gridTime g k →
        SmoothSplit (edgeDk E u γ ρ m g ω k) Ca (𝔟 ^ (-(dExp / 4000)))} ≤ u ^ (-DS) := by
  obtain ⟨Ct, hCt, hsplit⟩ := edgeSplit_node c C hc hC
  obtain ⟨Ca₀, hCa₀, hcomp⟩ := edge_compare c C hc hC
  refine ⟨Ct, hCt, fun Ab B₀ DS aρ hAb hB₀ hDS haρ => ?_⟩
  obtain ⟨u₁, hQ⟩ := edgeSmooth_Q c C Ab B₀ Ca₀ hc hC hAb hCa₀
  obtain ⟨Ag₁, u₂, hcomp⟩ := hcomp Ab B₀ (DS + 1) aρ hAb hB₀ (by linarith) haρ
  obtain ⟨Ag₂, u₃, hwin⟩ :=
    edgeSplit_window c C hc hC Ab B₀ (DS + 1) aρ hAb hB₀ (by linarith) haρ
  obtain ⟨u₄, hsplit⟩ := hsplit Ab B₀ aρ hAb hB₀ haρ
  have hdp : (0 : ℝ) < dExp := by unfold dExp; norm_num
  refine ⟨max (max Ag₁ Ag₂) 0,
    max u₁ (max u₂ (max u₃ (max u₄ (max (Real.exp (Ab * (9 / dExp))) 2)))),
    fun u γ 𝔟 hu L _ E m h n Ωs _ P _ g hg hmesh => ?_⟩
  intro ρ Ca hCa
  simp only [max_le_iff] at hu
  obtain ⟨huQ, huC, huW, huS, huE, hu2⟩ := hu
  have hu0 : 0 < u := by linarith
  have h𝔟0 : 0 < 𝔟 := h.base.2.2.1
  have hub : u ≤ 𝔟 ^ Ab := h.base.2.2.2.2.1
  have hΛx : Real.log u ≤ Ab * Real.log 𝔟 := by
    have := Real.log_le_log hu0 hub
    rwa [Real.log_rpow h𝔟0] at this
  have hx9 : 9 / dExp ≤ Real.log 𝔟 := by
    have h4 : Ab * (9 / dExp) ≤ Real.log u := by
      rw [Real.le_log_iff_exp_le hu0]
      exact huE
    exact le_of_mul_le_mul_left (h4.trans hΛx) (by linarith)
  have hs₀9 : 9 ≤ dExp * Real.log 𝔟 := by
    rw [div_le_iff₀ hdp] at hx9
    linarith [mul_comm (Real.log 𝔟) dExp]
  have h𝔟1 : 1 ≤ 𝔟 :=
    ((Real.log_pos_iff h𝔟0.le).1 (lt_of_lt_of_le (div_pos (by norm_num) hdp) hx9)).le
  have hV1 : 1 ≤ (L : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ L := by exact_mod_cast NeZero.pos L
    exact one_le_pow₀ this
  have hmesh' : ∀ a : ℝ, a ≤ max (max Ag₁ Ag₂) 0 → g.MeshCond ((L : ℝ) ^ 2) a := fun a ha =>
    le_trans hmesh (Real.rpow_le_rpow_of_exponent_le hV1 (neg_le_neg ha))
  have hm1 : g.mesh ≤ 1 := by
    have h4 := hmesh' 0 (le_max_right _ _)
    unfold GridNodes.MeshCond at h4
    rwa [neg_zero, Real.rpow_zero] at h4
  have b1 := hcomp u γ 𝔟 huC L E m h n Ωs P g hg
    (hmesh' _ ((le_max_left _ _).trans (le_max_left _ _))) Ca₀ le_rfl
  have b2 := hwin u γ 𝔟 huW L E m h n Ωs P g hg
    (hmesh' _ ((le_max_right _ _).trans (le_max_left _ _)))
  have : IsProbabilityMeasure (stdGauss (Site L)) := by
    unfold stdGauss
    infer_instance
  have : IsProbabilityMeasure (gridMeasure (ι := Site L) P) := by
    unfold gridMeasure
    infer_instance
  have hfin : u ^ (-(DS + 1)) + u ^ (-(DS + 1)) ≤ u ^ (-DS) := by
    have h4 : u ^ (-(DS + 1)) = u ^ (-DS) * u⁻¹ := by
      rw [neg_add, Real.rpow_add hu0, Real.rpow_neg_one]
    have h6 : 2 * u⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one hu0]
      exact hu2
    have h7 := mul_le_mul_of_nonneg_left h6 (Real.rpow_nonneg hu0.le (-DS))
    rw [h4]
    linarith
  refine le_trans (le_trans (measureReal_mono ?_) (measureReal_union_le _ _))
    (le_trans (add_le_add b1 b2) hfin)
  rintro ω ⟨hstop, hbad⟩
  by_contra hcon
  rw [Set.mem_union, not_or] at hcon
  simp only [Set.mem_ofPred_eq, not_or, not_exists, not_and, not_not] at hcon
  obtain ⟨⟨-, hflow⟩, hwindow⟩ := hcon
  have hnodes := (edgeStop_lt_iff E u γ 𝔟 c ρ m g ω n le_rfl).1 hstop
  apply hbad
  intro k hk hsk
  have hs₀0 : 0 ≤ dExp * Real.log 𝔟 := by linarith
  obtain ⟨r, hr, hr1, hr2⟩ := edgeSmooth_grid g hs₀0 hm1 k hk hsk
  have hsr : 3 * (dExp * Real.log 𝔟) / 8 ≤ gridTime g r := by linarith
  have hf := hwindow hstop (fun d => pNat d) (Or.inr rfl) r k hr hk hsr hr2
  have hQk : opNorm (analyticQ (edgeDk E u γ ρ m g ω k).G (edgeDk E u γ ρ m g ω k).β) ≤
      𝔟 ^ (-(dExp / 3000)) :=
    (hQ u γ 𝔟 huQ L E m h _ (gridTime g k) (bSum g (edgeDk E u γ ρ m g ω) k) hsk
      (hflow k hk)).trans (Real.rpow_le_rpow_of_exponent_le h𝔟1 (by linarith))
  exact cleanSmooth_mono hCa (hsplit u γ 𝔟 huS L E m h n Ωs g hg ω r k hr hk hsk hr1 hr2
    (hnodes r (hr.trans hk)) (hnodes k hk) hf hQk)

end AndersonEdge
