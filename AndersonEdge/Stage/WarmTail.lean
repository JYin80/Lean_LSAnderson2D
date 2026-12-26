module

public import AndersonEdge.Stage.EdgeFrame
public import AndersonEdge.Stage.JoinRest
public import Anderson2D.Stage.PropAssemblyPath
public import Anderson2D.PathWarm.TwWarmPath

/-!
# The common quantifiers and the numerical record of the warm stage (§§17.1–18.3)
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Warm Anderson2D.CommonJump Anderson2D.Stage Anderson2D.PathWarm

noncomputable section

namespace AndersonEdge

variable {l : ℕ} [NeZero l]

/-- A statement about one realization, after `L₀, C_s, j_max, C, ϑ`. -/
abbrev BodyFn : Type 1 := ℝ → ℝ → ℕ → ℝ → ℝ → ℝ → ℝ → ℝ → ∀ (l : ℕ) [NeZero l], ℝ → ℂ →
  ∀ (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)] (P : ∀ k, Measure (Ωs k))
  [∀ k, IsProbabilityMeasure (P k)], GridNodes n → ℕ → (ℕ → ℕ) → Finset (Site l → ℝ) → Prop

/-- The quantifiers of `UnitTailF`, `UnitTailMF` and `UnitTailPot` around a statement. -/
def AsmTail (U : UnitFrame) (Ab B₀ CF L₀s : ℝ) (X : BodyFn) : Prop :=
  ∃ jstar : ℕ, ∀ L₀ : ℝ, L₀s ≤ L₀ → ∀ (Cs : ℝ) (jmax : ℕ), 0 < Cs → jstar ≤ jmax →
  ∃ C₀ ϑ₀ : ℝ, 0 < C₀ ∧ 0 < ϑ₀ ∧ ∀ C ϑ : ℝ, Tier8.OK ⟨Cs, jmax, C, ϑ⟩ jstar C₀ ϑ₀ →
  ∃ Ag 𝔪₀ : ℝ, ∀ 𝔪 γ 𝔟 : ℝ, 𝔪₀ ≤ 𝔪 →
  ∀ (l : ℕ) [NeZero l] (E : ℝ) (m : ℂ) (n : ℕ) (Ωs : Fin (n + 1) → Type)
    [∀ k, MeasurableSpace (Ωs k)] (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)]
    (g : GridNodes n) (N : ℕ) (k : ℕ → ℕ),
  U.frame Ab B₀ L₀ Ag 𝔪 γ 𝔟 l E m g N k → ∀ Fam : Finset (Site l → ℝ), FamOK Fam CF →
  X L₀ Cs jmax C ϑ 𝔪 γ 𝔟 l E m n Ωs P g N k Fam

/-- The frame predicate weakens when the mesh exponent `A_g` decreases. -/
def UnitFrame.MeshMono (U : UnitFrame) : Prop :=
  ∀ (Ab B₀ L₀ Ag Ag' 𝔪 γ 𝔟 : ℝ) (l : ℕ) [NeZero l] (E : ℝ) (m : ℂ) (n : ℕ) (g : GridNodes n)
    (N : ℕ) (k : ℕ → ℕ), Ag' ≤ Ag → U.frame Ab B₀ L₀ Ag 𝔪 γ 𝔟 l E m g N k →
    U.frame Ab B₀ L₀ Ag' 𝔪 γ 𝔟 l E m g N k

/-- The frame of the warm stage weakens when `A_g` decreases. -/
theorem edgeUnitFrame_mesh (c C ϑ₁ : ℝ) (CspF : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℕ → ℝ) :
    (edgeUnitFrame c C ϑ₁ CspF).MeshMono := by
  exact fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h hf => edgeFrame_mesh h hf

/-- Two tails with the maximum of the `j_*`, of the `C₀`, of the `A_g`, of the `𝔪₀` and the minimum
of the `ϑ₀`. -/
theorem AsmTail.and {U : UnitFrame} (hU : U.MeshMono) {Ab B₀ CF L₀s : ℝ} {X Y : BodyFn}
    (h1 : AsmTail U Ab B₀ CF L₀s X) (h2 : AsmTail U Ab B₀ CF L₀s Y) :
    AsmTail U Ab B₀ CF L₀s (fun L₀ Cs jmax C ϑ 𝔪 γ 𝔟 l _ E m n Ωs _ P _ g N k Fam =>
      X L₀ Cs jmax C ϑ 𝔪 γ 𝔟 l E m n Ωs P g N k Fam ∧
      Y L₀ Cs jmax C ϑ 𝔪 γ 𝔟 l E m n Ωs P g N k Fam) := by
  obtain ⟨j1, h1⟩ := h1
  obtain ⟨j2, h2⟩ := h2
  refine ⟨max j1 j2, fun L₀ hL Cs jmax hCs hj => ?_⟩
  obtain ⟨C1, ϑ1, a1, b1, h1⟩ := h1 L₀ hL Cs jmax hCs (le_of_max_le_left hj)
  obtain ⟨C2, ϑ2, a2, b2, h2⟩ := h2 L₀ hL Cs jmax hCs (le_of_max_le_right hj)
  refine ⟨max C1 C2, min ϑ1 ϑ2, lt_max_of_lt_left a1, lt_min b1 b2, fun C ϑ hok => ?_⟩
  obtain ⟨-, -, hC, hϑ, hϑ'⟩ := hok
  obtain ⟨A1, m1, h1⟩ := h1 C ϑ
    ⟨hCs, le_of_max_le_left hj, le_of_max_le_left hC, hϑ, hϑ'.trans (min_le_left _ _)⟩
  obtain ⟨A2, m2, h2⟩ := h2 C ϑ
    ⟨hCs, le_of_max_le_right hj, le_of_max_le_right hC, hϑ, hϑ'.trans (min_le_right _ _)⟩
  refine ⟨max A1 A2, max m1 m2, fun 𝔪 γ 𝔟 h𝔪 l _ E m n Ωs _ P _ g N k hf Fam hF => ⟨?_, ?_⟩⟩
  · exact h1 𝔪 γ 𝔟 (le_of_max_le_left h𝔪) l E m n Ωs P g N k
      (hU _ _ _ _ _ _ _ _ l _ _ _ _ _ _ (le_max_left _ _) hf) Fam hF
  · exact h2 𝔪 γ 𝔟 (le_of_max_le_right h𝔪) l E m n Ωs P g N k
      (hU _ _ _ _ _ _ _ _ l _ _ _ _ _ _ (le_max_right _ _) hf) Fam hF

/-- A tail is monotone in its statement. -/
theorem AsmTail.weaken {U : UnitFrame} {Ab B₀ CF L₀s : ℝ} {X Y : BodyFn}
    (h : AsmTail U Ab B₀ CF L₀s X)
    (hXY : ∀ (L₀ Cs : ℝ) (jmax : ℕ) (C ϑ 𝔪 γ 𝔟 : ℝ) (l : ℕ) [NeZero l] (E : ℝ) (m : ℂ) (n : ℕ)
      (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)] (P : ∀ k, Measure (Ωs k))
      [∀ k, IsProbabilityMeasure (P k)] (g : GridNodes n) (N : ℕ) (k : ℕ → ℕ)
      (Fam : Finset (Site l → ℝ)), X L₀ Cs jmax C ϑ 𝔪 γ 𝔟 l E m n Ωs P g N k Fam →
        Y L₀ Cs jmax C ϑ 𝔪 γ 𝔟 l E m n Ωs P g N k Fam) : AsmTail U Ab B₀ CF L₀s Y := by
  obtain ⟨j, h⟩ := h
  refine ⟨j, fun L₀ hL Cs jmax hCs hj => ?_⟩
  obtain ⟨C₀, ϑ₀, a, b, h⟩ := h L₀ hL Cs jmax hCs hj
  refine ⟨C₀, ϑ₀, a, b, fun C ϑ hok => ?_⟩
  obtain ⟨Ag, 𝔪₀, h⟩ := h C ϑ hok
  exact ⟨Ag, 𝔪₀, fun 𝔪 γ 𝔟 h𝔪 l _ E m n Ωs _ P _ g N k hf Fam hF =>
    hXY _ _ _ _ _ _ _ _ l _ _ _ _ _ _ _ _ _ (h 𝔪 γ 𝔟 h𝔪 l E m n Ωs P g N k hf Fam hF)⟩

/-- The allowances `A, B` as a function of `B_*, 𝔪, 𝔟, Y`. -/
abbrev CapsFn : Type := ℝ → ℝ → ℝ → ℝ → (ℝ → ℝ) × (ℝ → ℝ)

/-- The allowances `A, B_♭` of the warm stage. -/
def edgeCaps : CapsFn := fun Bs 𝔪 𝔟 _ =>
  (twA 𝔪 𝔟 (dExp * Real.log 𝔟), twBflat Bs 𝔪 𝔟 (dExp * Real.log 𝔟))

/-- The reference state of the ordinary bounds of §17.3 [sub:warm-3]. -/
def warmRef (l : ℕ) [NeZero l] (c : Ctx) : RespData l :=
  clData (l := l) c.E c.𝔪 c.γ c.Y (0, 0) (fun _ => c.mf)

/-- The deterministic frame of one realization for the allowances `A, B`. -/
abbrev warmCtx (DS 𝔪 γ 𝔟 : ℝ) (l : ℕ) (E : ℝ) (m : ℂ) {n : ℕ} (g : GridNodes n) (N : ℕ) (k : ℕ → ℕ)
    (AB : (ℝ → ℝ) × (ℝ → ℝ)) : Ctx :=
  ⟨𝔪, γ, 𝔟, m.im, l, DS, firstStart g k N (30 * Real.log 𝔪), firstStart g k N
      (31 * Real.log 𝔪), AB.1,
    AB.2, E, m⟩

/-- The properties of the allowances that the units ask: `CapHyp` and the margin `A(s₀)⁴ ≤
16K𝔟^{−d/250}` at the start. -/
def WarmCapsBody (caps : CapsFn) (t2 : Tier2) : BodyFn :=
  fun _ _ _ _ _ 𝔪 γ 𝔟 _ _ _ m _ _ _ _ _ _ _ _ _ =>
    CapHyp (caps t2.Bs 𝔪 𝔟 m.im).1 (caps t2.Bs 𝔪 𝔟 m.im).2 (𝔪 / m.im) 𝔟 (dExp * Real.log 𝔟)
      (Real.log 𝔪) ((t2.Bs + 2) * 𝔟 ^ (-(dExp / 20))) (t2.Bs + 1) 2 ∧
    (caps t2.Bs 𝔪 𝔟 m.im).1 (dExp * Real.log 𝔟) ^ 4 ≤ 16 * (𝔪 / m.im) * 𝔟 ^ (-(dExp / 250))

/-- The numerical record of one realization of the warm stage (§17.1 [sub:warm-1], §18.3
[sec:mixture]): `16 ≤ u`, `1 < 𝔟` and `𝔟₀ ≤ 𝔟`, the bounds `c ≤ Y ≤ C` of `Y = Im m`, the scale
`K = u/Y` with `u^{1/2} ≤ K ≤ u/c`, the error `Δ = 𝔟^{−ϑ} ≤ 1/2`, the coefficient of (17.8)
[eq:W8], the insertion of a drift with a bounded fourth moment, and the times of the stages. -/
structure WarmRecord (c C ϑ C' Cst L₀ 𝔟₀ u γ 𝔟 : ℝ) (m : ℂ) {n : ℕ} (g : GridNodes n) (N : ℕ)
    (k : ℕ → ℕ) : Prop where
  /-- The size `u` is at least `16`. -/
  size : 16 ≤ u
  /-- The scale `𝔟` is above one. -/
  one_lt : 1 < 𝔟
  /-- The scale `𝔟` is above the threshold `𝔟₀`. -/
  large : 𝔟₀ ≤ 𝔟
  /-- The variance is positive. -/
  var : 0 < γ
  /-- The variance is at most `1/u`. -/
  var_le : γ * u ≤ 1
  /-- The lower bound of `Y`. -/
  im_ge : c ≤ m.im
  /-- The upper bound of `Y`. -/
  im_le : m.im ≤ C
  /-- The width `Y²γe^{−s}` is at most one. -/
  im_sq : m.im ^ 2 * γ ≤ 1
  /-- The lower bound of `K = u/Y`. -/
  scale_ge : u ^ (1 / 2 : ℝ) ≤ u / m.im
  /-- The upper bound of `K = u/Y`. -/
  scale_le : u / m.im ≤ u / c
  /-- The error of the field and of the form. -/
  delta : 𝔟 ^ (-ϑ) ≤ 1 / 2
  /-- The coefficient of `‖Q‖` and of (17.8) [eq:W8]. -/
  smooth : 𝔟 ^ (-(dExp / 10000)) ≤ 1 / 2
  /-- The bound of `‖𝒱‖` at a bounded fourth moment is at most `Λ²K^{−1/2}`. -/
  drift : C' * (1 + Real.log u) * Real.sqrt Cst ≤ Real.log u ^ 2
  /-- The first join is before `30Λ`. -/
  first : dExp * Real.log 𝔟 < 30 * Real.log u
  /-- The first stage start after `30Λ`. -/
  start30 : 30 * Real.log u ≤ firstStart g k N (30 * Real.log u)
  /-- The first stage start after `31Λ`. -/
  start31 : 31 * Real.log u ≤ firstStart g k N (31 * Real.log u)
  /-- The division of `[s₀, 60 log u]` into stages. -/
  stages : IsStageDiv g L₀ (dExp * Real.log 𝔟) (60 * Real.log u) N k

/-! ### Estimates in `u` and `𝔟` -/

/-- A power `x^{A_b} ≤ u ≤ 𝔟^{A_b}` gives `x ≤ 𝔟`. -/
private theorem warmTail_large {Ab u 𝔟 x : ℝ} (hAb : 1 ≤ Ab) (h𝔟 : 0 < 𝔟) (hub : u ≤ 𝔟 ^ Ab)
    (h : x ^ Ab ≤ u) : x ≤ 𝔟 := by
  by_contra hlt
  have h1 := Real.rpow_lt_rpow h𝔟.le (not_le.1 hlt) (one_pos.trans_le hAb)
  linarith

/-- `𝔟^{−θ} ≤ 1/2` for `𝔟 ≥ 2^{1/θ}`. -/
private theorem warmTail_half {𝔟 θ : ℝ} (hθ : 0 < θ) (h : (2 : ℝ) ^ (1 / θ) ≤ 𝔟) :
    𝔟 ^ (-θ) ≤ 1 / 2 := by
  have h2 : (0 : ℝ) < 2 ^ (1 / θ) := Real.rpow_pos_of_pos two_pos _
  refine (Real.rpow_le_rpow_of_nonpos h2 h (neg_nonpos.2 hθ.le)).trans_eq ?_
  rw [← Real.rpow_mul zero_le_two, mul_neg, one_div_mul_cancel hθ.ne', Real.rpow_neg_one, one_div]

/-- `A(s₀)⁴ ≤ 16K𝔟^{−d/250}` for `K = u/Y`, `Y ≤ C`, when `C ≤ u^{.07}`. -/
private theorem warmTail_margin {C u 𝔟 Y : ℝ} (hu : 2 ≤ u) (h𝔟 : 0 < 𝔟) (h𝔟2 : 𝔟 ≤ 2 * u)
    (hY : 0 < Y) (hYC : Y ≤ C) (hCu : C ≤ u ^ (0.07 : ℝ)) (s₀ : ℝ) :
    twA u 𝔟 s₀ s₀ ^ 4 ≤ 16 * (u / Y) * 𝔟 ^ (-(dExp / 250)) := by
  have hu0 : 0 < u := by linarith
  have hu1 : 1 ≤ u := by linarith
  have hb : ∀ p : ℝ, 0 ≤ p → 𝔟 ^ p ≤ u ^ (2 * p) := fun p hp => by
    have h1 : 𝔟 ≤ u ^ (2 : ℝ) := by rw [Real.rpow_two]; nlinarith
    refine (Real.rpow_le_rpow h𝔟.le h1 hp).trans_eq ?_
    rw [← Real.rpow_mul hu0.le]
  have hA : twA u 𝔟 s₀ s₀ ≤ 2 * u ^ (0.23 : ℝ) := by
    have h1 : 𝔟 ^ aExp ≤ u ^ (0.23 : ℝ) := (hb _ (by norm_num [aExp])).trans
      (Real.rpow_le_rpow_of_exponent_le hu1 (by norm_num [aExp]))
    unfold twA
    rw [sub_self, neg_zero, zero_div, Real.exp_zero, mul_one]
    linarith
  have hA0 : 0 ≤ twA u 𝔟 s₀ s₀ := by unfold twA; positivity
  have h4 : (u ^ (0.23 : ℝ)) ^ 4 = u ^ (0.92 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hu0.le]
    norm_num
  have h5 : u ^ (0.92 : ℝ) * (Y * 𝔟 ^ (dExp / 250)) ≤ u := by
    have h6 : 𝔟 ^ (dExp / 250) ≤ u ^ (0.01 : ℝ) := (hb _ (by norm_num [dExp])).trans
      (Real.rpow_le_rpow_of_exponent_le hu1 (by norm_num [dExp]))
    calc u ^ (0.92 : ℝ) * (Y * 𝔟 ^ (dExp / 250))
        ≤ u ^ (0.92 : ℝ) * (u ^ (0.07 : ℝ) * u ^ (0.01 : ℝ)) := by
          gcongr
          exact hYC.trans hCu
      _ = u := by
          rw [← Real.rpow_add hu0, ← Real.rpow_add hu0]
          norm_num
  have hbp : 0 < 𝔟 ^ (dExp / 250) := Real.rpow_pos_of_pos h𝔟 _
  calc twA u 𝔟 s₀ s₀ ^ 4 ≤ (2 * u ^ (0.23 : ℝ)) ^ 4 := pow_le_pow_left₀ hA0 hA 4
    _ = 16 * u ^ (0.92 : ℝ) := by rw [mul_pow, h4]; norm_num
    _ ≤ 16 * (u / (Y * 𝔟 ^ (dExp / 250))) := by
        gcongr
        exact (le_div_iff₀ (mul_pos hY hbp)).2 h5
    _ = _ := by rw [Real.rpow_neg h𝔟.le]; field_simp

/-- The numerical record holds on the frame of the warm stage for all large `u`, for every
threshold `𝔟₀` and every bound `C_st` of the fourth moment fixed before `u`. -/
theorem warmRecord_tail (c C ϑ₁ : ℝ) (CspF : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℕ → ℝ) (hc : 0 < c)
    (hC : 0 < C) {Ab : ℝ} (hAb : 1 ≤ Ab) (B₀ CF L₀s 𝔟₀ Cst : ℝ) :
    AsmTail (edgeUnitFrame c C ϑ₁ CspF) Ab B₀ CF L₀s
      (fun L₀ _ _ C' ϑ u γ 𝔟 _ _ _ m _ _ _ _ _ g N k _ =>
        WarmRecord c C ϑ C' Cst L₀ 𝔟₀ u γ 𝔟 m g N k) := by
  have _ := hC
  refine ⟨0, fun L₀ _ Cs jmax _ _ => ⟨1, 1, one_pos, one_pos, fun C' ϑ hok => ?_⟩⟩
  obtain ⟨-, -, hC', hϑ, -⟩ := hok
  have hC'0 : 0 < C' := one_pos.trans_le hC'
  have hθ : 0 < dExp / 10000 := by norm_num [dExp]
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = max (max 2 𝔟₀) (max (2 ^ (1 / ϑ)) (2 ^ (1 / (dExp / 10000)))) :=
    ⟨_, rfl⟩
  obtain ⟨u₁, h1⟩ := Filter.eventually_atTop.1
    (Real.tendsto_log_atTop.eventually_ge_atTop (2 * (C' * Real.sqrt Cst) + 1))
  refine ⟨0, max (max 16 (x ^ Ab)) (max u₁ (C ^ 2)), ?_⟩
  intro u γ 𝔟 hu l _ E m n Ωs _ P _ g N k hf Fam _
  obtain ⟨-, hE, -, hdiv⟩ := hf
  obtain ⟨hγ, hγu, h𝔟, h𝔟2, hub, -⟩ := hE.base
  have hcY := hE.free.im_ge
  have hYC := hE.free.im_le
  simp only [max_le_iff] at hu
  obtain ⟨⟨hu16, hux⟩, hu₁, huC⟩ := hu
  have hu0 : 0 < u := by linarith
  have hY : 0 < m.im := hc.trans_le hcY
  have hx2 : 2 ≤ x := hx ▸ (le_max_left _ _).trans (le_max_left _ _)
  have hxb : x ≤ 𝔟 := warmTail_large hAb h𝔟 hub hux
  have hΛ : 0 < Real.log u := Real.log_pos (by linarith)
  have hlog : Real.log 𝔟 ≤ 2 * Real.log u := by
    have h2 : Real.log 𝔟 ≤ Real.log (u ^ 2) := Real.log_le_log h𝔟 (by nlinarith)
    rwa [Real.log_pow, Nat.cast_ofNat] at h2
  have hsqrt : m.im ≤ u ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    exact hYC.trans (Real.le_sqrt_of_sq_le huC)
  have hsq : u ^ (1 / 2 : ℝ) * u ^ (1 / 2 : ℝ) = u := by
    rw [← Real.rpow_add hu0, add_halves, Real.rpow_one]
  exact
    { size := hu16
      one_lt := by linarith
      large := ((le_max_right _ _).trans (le_max_left _ _)).trans (hx ▸ hxb)
      var := hγ
      var_le := hγu
      im_ge := hcY
      im_le := hYC
      im_sq := by
        have h2 : m.im ^ 2 ≤ u := (pow_le_pow_left₀ hY.le hYC 2).trans huC
        calc m.im ^ 2 * γ ≤ u * γ := mul_le_mul_of_nonneg_right h2 hγ.le
          _ ≤ 1 := by rwa [mul_comm]
      scale_ge := by
        rw [le_div_iff₀ hY]
        exact (mul_le_mul_of_nonneg_left hsqrt (Real.rpow_nonneg hu0.le _)).trans_eq hsq
      scale_le := div_le_div_of_nonneg_left hu0.le hc hcY
      delta := warmTail_half hϑ (((le_max_left _ _).trans (le_max_right _ _)).trans (hx ▸ hxb))
      smooth := warmTail_half hθ (((le_max_right _ _).trans (le_max_right _ _)).trans (hx ▸ hxb))
      drift := by
        have h2 := h1 u hu₁
        have h3 : 0 ≤ C' * Real.sqrt Cst := mul_nonneg hC'0.le (Real.sqrt_nonneg _)
        nlinarith
      first := by
        have h2 : dExp * Real.log 𝔟 ≤ dExp * (2 * Real.log u) :=
          mul_le_mul_of_nonneg_left hlog (by norm_num [dExp])
        norm_num [dExp] at h2 ⊢
        linarith
      start30 := rowExpStart_firstStart g k N (by rw [hdiv.2.2.2.1]; linarith)
      start31 := rowExpStart_firstStart g k N (by rw [hdiv.2.2.2.1]; linarith)
      stages := hdiv }

/-- The allowances `A, B_♭` of the warm stage have the properties that the step units ask. -/
theorem warmCaps_tail (c C ϑ₁ : ℝ) (CspF : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℕ → ℝ) (hc : 0 < c)
    (hC : 0 < C) {Ab : ℝ} (hAb : 1 ≤ Ab) (B₀ CF L₀s : ℝ) {t2 : Tier2} (h2 : t2.OK) :
    AsmTail (edgeUnitFrame c C ϑ₁ CspF) Ab B₀ CF L₀s (WarmCapsBody edgeCaps t2) := by
  obtain ⟨u₁, h1⟩ := tw_capHyp c C Ab t2.Bs hc hC hAb h2.2.2.1
  obtain ⟨u₂, h2⟩ := Filter.eventually_atTop.1
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 0.07)).eventually_ge_atTop C)
  refine ⟨0, fun L₀ _ Cs jmax _ _ => ⟨1, 1, one_pos, one_pos, fun C' ϑ _ =>
    ⟨0, max 2 (max u₁ u₂), ?_⟩⟩⟩
  intro u γ 𝔟 hu l _ E m n Ωs _ P _ g N k hf Fam _
  simp only [max_le_iff] at hu
  obtain ⟨-, hE, -, -⟩ := hf
  obtain ⟨-, -, h𝔟, h𝔟2, hub, -⟩ := hE.base
  have hcY := hE.free.im_ge
  have hYC := hE.free.im_le
  have hΛ : 0 ≤ Real.log u := Real.log_nonneg (by linarith)
  exact ⟨h1 u 𝔟 m.im hu.2.1 h𝔟 h𝔟2 hub hcY
      (hYC.trans (le_mul_of_one_le_right hC.le (by linarith))),
    warmTail_margin hu.1 h𝔟 h𝔟2 (hc.trans_le hcY) hYC (h2 u hu.2.2) _⟩

/-- The join estimate of §18.2 [inw:12.2] at every join of the warm stage, as a tail: for
`A_b ≥ A₀(B₀+1)/30` with `u ≤ 𝔟^{A₀}`, the outputs `JoinOK` follow from the root, `JumpHyp`, the
local Poincaré inequality, cells of the join geometry and an allowed correction. -/
theorem warmJoins_tail (c C ϑ₁ : ℝ) (CspF : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℕ → ℝ) (hc : 0 < c)
    (hC : 0 < C) {Ab : ℝ} (hAb : 1 ≤ Ab) (B₀ CF : ℝ) {aρ : ℝ} (haρ : 19 ≤ aρ) {Cc : ℝ}
    (hCc : 0 < Cc) {t6 : Tier6} (h6 : t6.OK) {Cgp : ℝ} (hCgp : 0 < Cgp) :
    AsmTail (edgeUnitFrame c C ϑ₁ CspF) Ab B₀ CF t6.L₀s
      (fun _ _ _ C' _ u γ 𝔟 l _ E m n Ωs _ _ _ g _ k _ => (l : ℝ) ≤ 𝔟 ^ (30 * Ab) →
      ∀ (κc : Type) (a : StageCorr' l (GridSpace (Site l) n Ωs) κc) (ω : GridSpace (Site l) n Ωs)
        (j : ℕ) (d₀ : RespData l) (c₀ s₀ s B : ℝ) (A : ℝ → ℝ),
        let ρ := ((l : ℝ) ^ 2) ^ (-aρ)
        let d := stagePreE E u γ 𝔟 ρ m g (stageCorrE' a) k ω j
        (stagePreRootE E u γ 𝔟 ρ m g (stageCorrE' a) k ω j).isSome → s₀ ≤ s →
        0 < A s → JumpHyp d d₀ c₀ s u 𝔟 (A s) B C' t6.aEnd t6.bS (capLen 𝔟 s₀ s) →
        LocalPoinc d Cgp → CellGeom d (a.cell j) Cc → a.AllowedAt' (𝔟 ^ (-bcExp)) j ω d →
        JoinOK 𝔟 Ab t6.aEnd t6.bS A s₀ d
          (stageDataE E u γ 𝔟 ρ m g (stageCorrE' a) k ω (k j)) (stageCorrE' a j ω) s) := by
  refine ⟨0, fun L₀ _ Cs jmax _ _ => ⟨1, 1, one_pos, one_pos, fun C' ϑ hok => ?_⟩⟩
  obtain ⟨u₀, h⟩ := joinRest_ok c C Ab B₀ aρ C' t6.aEnd t6.bS Cc Cgp hc hC hAb haρ
    (one_pos.trans_le hok.2.2.1) (h6.1.trans h6.2.1) h6.2.2.1 h6.2.2.2.1 hCc hCgp
  refine ⟨0, u₀, fun u γ 𝔟 hu l _ E m n Ωs _ P _ g N k hf Fam _ hl => ?_⟩
  intro κc a ω j d₀ c₀ s₀ s B A ρ d hroot hs hA hJ hP hcell hall
  exact (h u γ 𝔟 hu l E m hf.2.1 hl n Ωs g k hf.2.2.2.1 κc a ω j d₀ c₀ s₀ s B A hroot hs hA hJ hP
    hcell hall).1

end AndersonEdge
