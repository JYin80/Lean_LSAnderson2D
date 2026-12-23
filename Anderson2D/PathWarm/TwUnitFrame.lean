module

public import Anderson2D.Stage.UnitFrame
public import Anderson2D.PathWarm.TsRow
public import Anderson2D.PathWarm.TsEventMeas
public import Anderson2D.PathWarm.Free

/-!
# The transition frame

The start event and the frame of Proposition 16 [tw:warm], and the record that the step units of §14
read from it, one lemma for each field.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Fourier Anderson2D.Stage

noncomputable section

namespace Anderson2D.PathWarm

variable {l : ℕ} [NeZero l]

section Run

variable {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

/-- The start event of Proposition 16 [tw:warm] with the clean tests: the successful first
proposal of Proposition 15 [ts:clean] and the clean tests of §19.3 on `g|k₀`, pulled back by
`π_{k₀}`. -/
def twStart' (E 𝔪 𝔟 cg ρ Ca ϑ aS bS Csp : ℝ) (jmax : ℕ) (m : ℂ) (g : GridNodes n)
    (Fam : Set (Site l → ℝ)) (k₀ : ℕ) : Set (GridSpace (Site l) n Ωs) :=
  truncSpace k₀ ⁻¹'
    (TsGood (Ωs := truncΩ Ωs k₀) E 𝔪 𝔟 ρ Ca ϑ aS bS Csp jmax m (truncNodes g k₀) Fam ∩
      tsCleanTests (Ωs := truncΩ Ωs k₀) E 𝔪 𝔟 cg ρ jmax m (truncNodes g k₀))

/-- The start event of Proposition 16 lies in the start tests and the clean tests on `g|k₀`
(the field R4). -/
theorem twStart'_sub (E 𝔪 𝔟 cg ρ Ca ϑ aS bS Csp : ℝ) (jmax : ℕ) (m : ℂ) (g : GridNodes n)
    (Fam : Set (Site l → ℝ)) (k₀ : ℕ) :
    twStart' (l := l) (Ωs := Ωs) E 𝔪 𝔟 cg ρ Ca ϑ aS bS Csp jmax m g Fam k₀ ⊆
      truncSpace k₀ ⁻¹' (startTests (Ωs := truncΩ Ωs k₀) E 𝔪 𝔟 ρ jmax m (truncNodes g k₀) ∩
        cleanTests (Ωs := truncΩ Ωs k₀) E 𝔪 𝔟 cg ρ jmax m (truncNodes g k₀)) :=
  fun _ hω => ⟨hω.1.1, hω.2⟩

end Run

/-- The frame of a transition realization (Proposition 16 [tw:warm]): `𝔟` against `𝔪`, the even
side `𝔪^{32} ≤ l ≤ 𝔪^{B₀+1}`, `E` in the window (19.1) [ts:range], the free root with the free
estimates of Proposition 15 [ts:clean] (constants `c, C`), the mesh and the stage division. -/
def TwFrame (κ c C Ab B₀ L₀ Ag 𝔪 𝔟 : ℝ) (l : ℕ) [NeZero l] (E : ℝ) (m : ℂ) {n : ℕ}
    (g : GridNodes n) (N : ℕ) (k : ℕ → ℕ) : Prop :=
  0 < 𝔟 ∧ 𝔟 ≤ 2 * 𝔪 ∧ 𝔪 ≤ 𝔟 ^ Ab ∧ Even l ∧ 𝔪 ^ 32 ≤ (l : ℝ) ∧ (l : ℝ) ≤ 𝔪 ^ (B₀ + 1) ∧
    TsWindow κ 𝔟 E ∧ FreeRoot l E (1 / 𝔪) m ∧ TsFree l 𝔪 𝔟 E m c C ∧
    g.MeshCond ((l : ℝ) ^ 2) Ag ∧ IsStageDiv g L₀ (dExp * Real.log 𝔟) (60 * Real.log 𝔪) N k

/-- The transition frame as a `UnitFrame`: `TwFrame`, the start event `twStart'` with the start
constant `t₂.C_a`, the rate `ϑ₁` and `C_sp = CspF(B₀ + 1, D_*, A_b, a_ρ, a_*, b, C_F, j_max)`, and
`Δ = 𝔟^{−ϑ}`. -/
def twUnitFrame (κ c C ϑ₁ : ℝ) (CspF : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℕ → ℝ) : UnitFrame where
  frame := TwFrame κ c C
  start := fun Ab B₀ DS aρ CF t2 t6 t8 𝔪 𝔟 l _ E m _ _ _ g k₀ Fam =>
    twStart' E 𝔪 𝔟 c (((l : ℝ) ^ 2) ^ (-aρ)) t2.Ca ϑ₁ t6.aS t6.bS
      (CspF (B₀ + 1) DS Ab aρ t6.aS t6.bS CF t8.jmax) t8.jmax m g Fam k₀
  delta := fun t8 𝔟 _ => 𝔟 ^ (-t8.ϑ)

/-- R1 at the transition frame: projections of `TwFrame`. -/
theorem twUnitFrame_base (κ c C ϑ₁ : ℝ) (CspF : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℕ → ℝ) :
    (twUnitFrame κ c C ϑ₁ CspF).BaseOK := by
  refine fun Ab => ⟨0, fun B₀ L₀ Ag 𝔪 𝔟 l _ E m n g N k _ h => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5, h6, -, h8, -, h10, h11⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h8, h10, h11⟩

/-- `𝔪^{1/3} ≤ 𝔪` for `𝔪 ≥ 1`: the size `𝔪` itself is in the range of `TsFree`. -/
theorem TwUnitFrame_cube_root_le {𝔪 : ℝ} (h𝔪 : 1 ≤ 𝔪) : 𝔪 ^ (1 / 3 : ℝ) ≤ 𝔪 :=
  (Real.rpow_le_rpow_of_exponent_le h𝔪 (by norm_num)).trans_eq (Real.rpow_one 𝔪)

/-- The height `h(E)` of §1 is at most `2 + log 𝔪` for `𝔪 ≥ 1`. -/
theorem TwUnitFrame_heightFn_le {𝔪 : ℝ} (E : ℝ) (h𝔪 : 1 ≤ 𝔪) :
    heightFn 𝔪 E ≤ 2 + Real.log 𝔪 := by
  unfold heightFn
  have h𝔪0 : 0 < 𝔪 := by linarith
  have hpos : 0 < |E| + 1 / 𝔪 := by positivity
  have hle : 1 / (|E| + 1 / 𝔪) ≤ 𝔪 := by
    rw [div_le_iff₀ hpos, mul_add, mul_one_div_cancel h𝔪0.ne']
    nlinarith [abs_nonneg E]
  have hlog : Real.log (1 / (|E| + 1 / 𝔪)) ≤ Real.log 𝔪 := Real.log_le_log (by positivity) hle
  have := max_le (Real.log_nonneg h𝔪) hlog
  linarith

/-- R2 at the transition frame (`c₀ = c`, `C₀ = C`): (19.2) [ts:root] at `𝔪′ = 𝔪` from `TsFree`,
with `1 ≤ h(E) ≤ 2 + log 𝔪`. -/
theorem twUnitFrame_root (κ c C ϑ₁ : ℝ) (CspF : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℕ → ℝ)
    (hc : 0 < c) (hC : 0 < C) : (twUnitFrame κ c C ϑ₁ CspF).RootOK c C := by
  refine fun Ab => ⟨1, fun B₀ L₀ Ag 𝔪 𝔟 l _ E m n g N k h𝔪 hfr => ?_⟩
  obtain ⟨-, -, -, -, -, -, -, hm, hfree, -, -⟩ := hfr
  obtain ⟨⟨hre, hlo, hup, -⟩, -, -⟩ := hfree.2 𝔪 (TwUnitFrame_cube_root_le h𝔪) le_rfl m hm
  have hh1 := Defs_one_le_heightFn 𝔪 E
  have hh2 := TwUnitFrame_heightFn_le E h𝔪
  exact ⟨by nlinarith, by nlinarith, hre⟩

/-- R3 at the transition frame (`c_f = c`, `C_f = C`): (19.3) [ts:freq] at `𝔪′ = 𝔪` from
`TsFree` (`frameSymbol_iff_ts`). -/
theorem twUnitFrame_symbol (κ c C ϑ₁ : ℝ) (CspF : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℕ → ℝ) :
    (twUnitFrame κ c C ϑ₁ CspF).SymbolOK c C := by
  refine fun Ab => ⟨1, fun B₀ L₀ Ag 𝔪 𝔟 l _ E m n g N k h𝔪 hfr => ?_⟩
  obtain ⟨-, -, -, -, -, -, -, hm, hfree, -, -⟩ := hfr
  exact (frameSymbol_iff_ts l 𝔪 E m c C).2
    ⟨(hfree.2 𝔪 (TwUnitFrame_cube_root_le h𝔪) le_rfl m hm).2.1, hfree.1⟩

/-- R4 at the transition frame: `twStart'_sub` with `c_g = c`. -/
theorem twUnitFrame_start (κ c C ϑ₁ : ℝ) (CspF : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℕ → ℝ) :
    (twUnitFrame κ c C ϑ₁ CspF).StartOK c := by
  intro Ab B₀ DS aρ CF t2 t6 t8 𝔪 𝔟 l _ E m n Ωs _ g k₀ Fam
  exact twStart'_sub ..

/-- R5 at the transition frame: `Δ = 𝔟^{−ϑ}` with `log 𝔟 ≥ log 𝔪/A_b`. -/
theorem twUnitFrame_delta (κ c C ϑ₁ : ℝ) (CspF : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℕ → ℝ) :
    (twUnitFrame κ c C ϑ₁ CspF).DeltaOK := by
  intro t8 hϑ _ ε hε Ab
  refine ⟨max 2 (Real.exp (max Ab 0 / t8.ϑ * max 0 (Real.log (1 / ε)))),
    fun B₀ L₀ Ag 𝔪 𝔟 l _ E m n g N k h𝔪 hfr => ?_⟩
  obtain ⟨h𝔟, -, hAb, -, -, -, -, -, -, -, hdiv⟩ := hfr
  change 0 ≤ 𝔟 ^ (-t8.ϑ) ∧ 𝔟 ^ (-t8.ϑ) ≤ ε
  refine ⟨Real.rpow_nonneg h𝔟.le _, ?_⟩
  have h2 : (2 : ℝ) ≤ 𝔪 := (le_max_left _ _).trans h𝔪
  have h𝔪0 : 0 < 𝔪 := by linarith
  -- the first join sits at time `d log 𝔟`, and node times are nonnegative
  have h𝔟1 : 1 ≤ 𝔟 := by
    have h0 : 0 ≤ gridTime g (k 0) := by
      unfold gridTime
      rw [← g.time_zero]
      exact g.strictMono.monotone (Fin.zero_le _)
    rw [hdiv.2.2.1] at h0
    have hd : (0 : ℝ) < dExp := by norm_num [dExp]
    exact (Real.log_nonneg_iff h𝔟).1 (nonneg_of_mul_nonneg_right h0 hd)
  rcases le_or_gt Ab 0 with hA | hA
  · have h1 : 𝔟 ^ Ab ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos h𝔟1 hA
    linarith
  · have hΛ : max Ab 0 / t8.ϑ * max 0 (Real.log (1 / ε)) ≤ Real.log 𝔪 :=
      (Real.le_log_iff_exp_le h𝔪0).2 ((le_max_right _ _).trans h𝔪)
    rw [max_eq_left hA.le] at hΛ
    have h3 : Real.log 𝔪 ≤ Ab * Real.log 𝔟 := by
      have := Real.log_le_log h𝔪0 hAb
      rwa [Real.log_rpow h𝔟] at this
    have h4 : max 0 (Real.log (1 / ε)) ≤ t8.ϑ * Real.log 𝔟 := by
      have h5 := hΛ.trans h3
      rw [div_mul_eq_mul_div, div_le_iff₀ hϑ] at h5
      exact le_of_mul_le_mul_left (by linarith) hA
    have h6 := (le_max_right _ _).trans h4
    rw [one_div, Real.log_inv] at h6
    rw [Real.rpow_def_of_pos h𝔟]
    refine le_trans (Real.exp_le_exp.2 ?_) (Real.exp_log hε).le
    linarith

/-- R6 at the transition frame: the clause `p_{ω,x} ≤ C_a` of (19.5) [ts:width] in `TsGood` at the
last node of `g|k₀`, with `stagePreE_zero`. -/
theorem twUnitFrame_pass (κ c C ϑ₁ : ℝ) (CspF : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℕ → ℝ) :
    (twUnitFrame κ c C ϑ₁ CspF).PassOK := by
  refine fun Ab => ⟨0, ?_⟩
  intro B₀ DS aρ CF t2 t6 t8 L₀ Ag 𝔪 𝔟 l _ E m n Ωs _ g N k Fam _ _ hf ω hω ℰ
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hk⟩ := hf
  have hkn : k 0 ≤ n := (hk.1.monotone (Nat.zero_le N)).trans hk.2.1
  have hmin : min (k 0) n = k 0 := min_eq_left hkn
  have hP := hω.1.2.2.2.2.1.2.2.2.1
  simp only at hP
  rw [trunc_X g (k 0) (1 / 𝔪) ω _ le_rfl, trunc_time g (k 0) _ le_rfl,
    trunc_root E (1 / 𝔪) _ m g (k 0) ω _ le_rfl, hmin] at hP
  rw [stagePreE_zero]
  exact hP

/-- The transition frame has the record with `c₀ = c_f = c_g = c` and `C₀ = C_f = C` (the
constants of `TsFree`), assembled from its field lemmas. -/
theorem twUnitFrame_ok (κ c C ϑ₁ : ℝ) (CspF : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℕ → ℝ)
    (hκ : 0 < κ ∧ κ < 4) (hc : 0 < c) (hC : 0 < C) :
    (twUnitFrame κ c C ϑ₁ CspF).OK c C c C c :=
  ⟨twUnitFrame_base κ c C ϑ₁ CspF, twUnitFrame_root κ c C ϑ₁ CspF hc hC,
    twUnitFrame_symbol κ c C ϑ₁ CspF, twUnitFrame_start κ c C ϑ₁ CspF,
    twUnitFrame_delta κ c C ϑ₁ CspF, twUnitFrame_pass κ c C ϑ₁ CspF⟩

end Anderson2D.PathWarm
