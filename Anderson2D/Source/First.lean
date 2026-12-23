module

public import Anderson2D.Source.Defs
public import Anderson2D.Source.Step
public import Anderson2D.Source.Scalar
public import Anderson2D.Source.FirstRun
public import Anderson2D.Source.FreeSource
public import Anderson2D.Stage.PropAssemblyProb

/-!
# The first proposal of a source

The source estimate from time zero to the first join, (16.8) [pa:early] of Proposition 12
[pa:prop], for any sites with a source at time zero, and for a prescribed list.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Warm Anderson2D.CommonJump Anderson2D.Lists

noncomputable section

namespace Anderson2D.Stage

/-- The first proposal, §16.3 up to the join at `s₀`, for any sites and any source known at time
zero with Gram the identity on its range, `‖S‖² ≤ C₀Y` and `F ≤ C₀(log Y)⁴/Y`: on the ordinary
start event of Proposition 8 [wa:prop] the source event fails with probability at most `r₁` given
the seeds, and on it there is a past-measurable source with `‖S‖² ≤ C_SY`, `F ≤ f` and a loss of at
most `δk` directions. -/
def FirstCoreStmt (aE cg Cg : ℝ) : Prop :=
  ∀ C₀ : ℝ, 1 ≤ C₀ → ∃ CS : ℝ, 1 ≤ CS ∧ ∀ aμ Ab B₀ aρ Ca Cs Bc L₀ : ℝ, ∀ jmax : ℕ, 0 < aμ →
    1 ≤ Ab → 31 ≤ B₀ → 19 ≤ aρ → 0 < Ca → 0 < Cs → 0 < Bc → 1 ≤ L₀ →
  ∀ δ f r₁ : ℝ, 0 < δ → 0 < f → 0 < r₁ → ∃ Ag 𝔪₀ : ℝ, ∀ 𝔪 𝔟 : ℝ, 𝔪₀ ≤ 𝔪 →
  ∀ (l : ℕ) [NeZero l] (E : ℝ) (m : ℂ) (n : ℕ) (Ωs : Fin (n + 1) → Type)
    [∀ k, MeasurableSpace (Ωs k)] (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)]
    (g : GridNodes n) (N : ℕ) (k : ℕ → ℕ),
  StageFrame aE cg Cg Ab B₀ L₀ Ag 𝔪 𝔟 l E m g N k → |E| ≤ 3 * 𝔟 ^ (-(0.003 : ℝ)) →
  ∀ (kk : ℕ) (p : Fin kk → Site l) (dim : ℝ) (q₀ : GridSpace (Site l) n Ωs → Src l kk), 1 ≤ kk →
    (kk : ℝ) ≤ 𝔪 * 𝔟 ^ (-aμ) → Measurable[gridPast 0] q₀ →
    (∀ ω, SrcGood (clData E (1 / 𝔪) m.im (0, 0) (fun _ => m)) p (C₀ * m.im)
      (C₀ * Real.log m.im ^ 4 / m.im) dim (q₀ ω)) →
  let ρ := ((l : ℝ) ^ 2) ^ (-aρ)
  let StartO : Set (GridSpace (Site l) n Ωs) :=
    startEvent' E 𝔪 𝔟 cg ρ Ca Cs Bc jmax m g (k 0) ∩ startPot 𝔪 g (k 0)
  ∃ (StartS : Set (GridSpace (Site l) n Ωs)) (q : GridSpace (Site l) n Ωs → Src l kk),
    MeasurableSet[gridPast (k 0)] StartS ∧ Measurable[gridPast (k 0)] q ∧
    Return.JointFailureBound (gridMeasure P) (gridPast 0) (StartO ∩ StartSᶜ) r₁ ∧
    ∀ ω ∈ StartO ∩ StartS, SrcGood (startData E 𝔪 ρ m g (k 0) ω) p (CS * m.im) f
      (dim - δ * kk) (q ω)

open Anderson2D.PathWarm

/-! ### Sizes for large `𝔪` -/

section Large

/-- The scale of `Y` for the free root at central energies: `c log 𝔪 ≤ Y ≤ log 𝔪`. -/
private theorem first_Y (aE : ℝ) (haE : 0 < aE) : ∃ c 𝔪₀ : ℝ, 0 < c ∧ ∀ 𝔪 : ℝ, 𝔪₀ ≤ 𝔪 →
    ∀ (l : ℕ) [NeZero l], 𝔪 ^ 4 ≤ (l : ℝ) → ∀ E : ℝ, |E| ≤ 𝔪 ^ (-aE) → ∀ m : ℂ,
    FreeRoot l E (1 / 𝔪) m → c * Real.log 𝔪 ≤ m.im ∧ m.im ≤ Real.log 𝔪 := by
  obtain ⟨𝔪₁, h₁⟩ := freeRoot_central aE haE (1 / 2) (by norm_num)
  refine ⟨min aE 1 / (4 * Real.pi), max 𝔪₁ 16, div_pos (lt_min haE one_pos) (by positivity),
    fun 𝔪 h𝔪 l _ hl E hE m hm => ?_⟩
  have h𝔪16 : 16 ≤ 𝔪 := (le_max_right _ _).trans h𝔪
  have h𝔪1 : 1 ≤ 𝔪 := by linarith
  have h𝔪0 : 0 < 𝔪 := by linarith
  have hc := ((h₁ 𝔪 ((le_max_left _ _).trans h𝔪) l hl E hE).2 m hm).2.1
  obtain ⟨h, hh⟩ : ∃ h, h = freeHeight E (1 / 𝔪) := ⟨_, rfl⟩
  obtain ⟨a', ha'⟩ : ∃ a', a' = min aE 1 := ⟨_, rfl⟩
  rw [← hh] at hc
  have ha'0 : 0 < a' := ha' ▸ lt_min haE one_pos
  have hpos : 0 < |E| + 1 / 𝔪 := by positivity
  have hup : h ≤ Real.log 16 + Real.log 𝔪 := by
    rw [hh, freeHeight, ← Real.log_mul (by norm_num) h𝔪0.ne']
    apply Real.log_le_log (by positivity)
    rw [div_le_iff₀ hpos]
    have : 1 ≤ 𝔪 * (|E| + 1 / 𝔪) := by
      rw [mul_add, mul_one_div_cancel h𝔪0.ne']
      nlinarith [abs_nonneg E]
    nlinarith
  have hlow : Real.log 8 + a' * Real.log 𝔪 ≤ h := by
    have e1 : |E| ≤ 𝔪 ^ (-a') :=
      hE.trans (Real.rpow_le_rpow_of_exponent_le h𝔪1 (neg_le_neg (ha' ▸ min_le_left _ _)))
    have e2 : 1 / 𝔪 ≤ 𝔪 ^ (-a') := by
      rw [Real.rpow_neg h𝔪0.le, one_div]
      apply inv_anti₀ (Real.rpow_pos_of_pos h𝔪0 _)
      calc 𝔪 ^ a' ≤ 𝔪 ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le h𝔪1 (ha' ▸ min_le_right _ _)
        _ = 𝔪 := Real.rpow_one 𝔪
    have hp : 0 < 𝔪 ^ a' := Real.rpow_pos_of_pos h𝔪0 _
    have e3 : 8 * 𝔪 ^ a' ≤ 16 / (|E| + 1 / 𝔪) := by
      rw [le_div_iff₀ hpos]
      have : 𝔪 ^ a' * 𝔪 ^ (-a') = 1 := by
        rw [← Real.rpow_add h𝔪0, add_neg_cancel, Real.rpow_zero]
      nlinarith
    rw [hh, freeHeight]
    calc Real.log 8 + a' * Real.log 𝔪 = Real.log (8 * 𝔪 ^ a') := by
          rw [Real.log_mul (by norm_num) hp.ne', Real.log_rpow h𝔪0]
      _ ≤ _ := Real.log_le_log (by positivity) e3
  have hl8 : 0 < Real.log 8 := Real.log_pos (by norm_num)
  have hl16 : Real.log 16 ≤ Real.log 𝔪 := Real.log_le_log (by norm_num) h𝔪16
  have hlm : 0 ≤ Real.log 𝔪 := Real.log_nonneg h𝔪1
  have hh0 : 0 ≤ h := by nlinarith
  have hpi := Real.pi_gt_three
  rw [abs_le] at hc
  rw [← ha']
  constructor
  · rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  · have h1 : 2 * Real.pi * m.im ≤ 3 * Real.log 𝔪 := by linarith
    by_contra hcon
    push Not at hcon
    have : 3 * m.im ≤ 2 * Real.pi * m.im := by nlinarith
    linarith

/-- The smallness of the sizes of §16.3 for large `Y`, with `D = log Y`. -/
private theorem first_large (θ C₁ Cs r sθ a₁ a A : ℝ) (hθ : 0 < θ) (hr : 0 < r) (ha₁ : 0 < a₁)
    (ha : 0 < a) : ∃ Y₀ : ℝ, ∀ Y : ℝ, Y₀ ≤ Y →
    let D := Real.log Y
    let δ := Y ^ (-(1 / 2 : ℝ)) * (1 + D) ^ 6
    1 ≤ D ∧ C₁ ≤ Y ∧ δ ≤ θ ∧ δ ^ 2 ≤ θ / 2 ∧
      Real.exp 1 * (1 + D) ^ 12 ≤ θ * D ^ 20 ∧ max sθ 0 ≤ D - 20 * Real.log D ∧
      Cs * Y ^ (-(0.15 : ℝ)) ≤ r ∧ D ≤ a₁ * Y ∧
      A * Y ^ 2 * Real.exp (D ^ 22) ^ 2 * Real.exp (-(a * Y)) ≤ θ / 2 := by
  have hD : Filter.Tendsto Real.log Filter.atTop Filter.atTop := Real.tendsto_log_atTop
  have hpow : ∀ (n : ℕ) (ε : ℝ), 0 < ε → ∀ᶠ Y : ℝ in Filter.atTop, Real.log Y ^ n ≤ ε * Y := by
    intro n ε hε
    have h1 := (Real.isLittleO_pow_log_id_atTop (n := n)).bound hε
    filter_upwards [h1, Filter.eventually_ge_atTop (0 : ℝ)] with Y h2 h3
    rw [id, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg h3] at h2
    exact (le_abs_self _).trans h2
  have e1 := hD.eventually_ge_atTop 1
  have e2 := Filter.eventually_ge_atTop (max C₁ 1)
  have e3 := hpow 12 (min (θ ^ 2) (θ / 2) / 4096) (by positivity)
  have e4 := hD.eventually_ge_atTop (4096 * Real.exp 1 / θ)
  have e5 : ∀ᶠ Y : ℝ in Filter.atTop, 20 * Real.log (Real.log Y) ≤ Real.log Y / 2 := by
    have h1 := Real.isLittleO_log_id_atTop.bound (show (0 : ℝ) < 1 / 40 by norm_num)
    filter_upwards [hD.eventually h1, e1] with Y h2 h3
    rw [id, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ Real.log Y)] at h2
    linarith [le_abs_self (Real.log (Real.log Y))]
  have e6 := hD.eventually_ge_atTop (2 * max sθ 0)
  have e7 : ∀ᶠ Y : ℝ in Filter.atTop, Cs * Y ^ (-(0.15 : ℝ)) ≤ r := by
    have h1 := (tendsto_rpow_neg_atTop (show (0 : ℝ) < 0.15 by norm_num)).const_mul Cs
    rw [mul_zero] at h1
    exact h1.eventually_le_const hr
  have e8 := hpow 1 a₁ ha₁
  have e9 := hpow 22 (a / 4) (by positivity)
  have e10 : ∀ᶠ Y : ℝ in Filter.atTop, A * Y ^ 2 * Real.exp (-(a / 2 * Y)) ≤ θ / 2 := by
    have h1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp
      (Filter.tendsto_id.const_mul_atTop (show 0 < a / 2 by positivity))
    have h2 := h1.const_mul (A * (a / 2)⁻¹ ^ 2)
    rw [mul_zero] at h2
    filter_upwards [h2.eventually_le_const (show 0 < θ / 2 by positivity)] with Y h3
    refine le_trans (le_of_eq ?_) h3
    simp only [Function.comp, id]
    field_simp
  obtain ⟨Y₀, hY₀⟩ := Filter.eventually_atTop.1 (e1.and (e2.and (e3.and (e4.and (e5.and (e6.and
    (e7.and (e8.and (e9.and e10)))))))))
  refine ⟨Y₀, fun Y hY => ?_⟩
  intro D δ
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hY₀ Y hY
  change 1 ≤ D at h1
  have hY1 : 1 ≤ Y := (le_max_right _ _).trans h2
  have hY0 : 0 < Y := by linarith
  have h12 : (1 + D) ^ 12 ≤ 4096 * D ^ 12 := by
    calc (1 + D) ^ 12 ≤ (2 * D) ^ 12 := pow_le_pow_left₀ (by linarith) (by linarith) 12
      _ = _ := by ring
  have hδ2 : δ ^ 2 = Y⁻¹ * (1 + D) ^ 12 := by
    have : (Y ^ (-(1 / 2 : ℝ))) ^ 2 = Y⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hY0.le]
      norm_num [Real.rpow_neg_one]
    change (Y ^ (-(1 / 2 : ℝ)) * (1 + D) ^ 6) ^ 2 = _
    rw [mul_pow, this]
    ring
  have hδle : δ ^ 2 ≤ min (θ ^ 2) (θ / 2) := by
    rw [hδ2, inv_mul_le_iff₀ hY0]
    change D ^ 12 ≤ _ at h3
    linarith
  have hδ0 : 0 ≤ δ := by
    change 0 ≤ Y ^ (-(1 / 2 : ℝ)) * (1 + D) ^ 6
    positivity
  refine ⟨h1, (le_max_left _ _).trans h2, ?_, hδle.trans (min_le_right _ _), ?_, ?_, h7, ?_, ?_⟩
  · exact (pow_le_pow_iff_left₀ hδ0 hθ.le two_ne_zero).1 (hδle.trans (min_le_left _ _))
  · change _ ≤ D at h4
    rw [div_le_iff₀ hθ] at h4
    have h13 : D ≤ D ^ 8 := le_self_pow₀ h1 (by norm_num)
    have h14 : 0 ≤ D ^ 12 := by positivity
    calc Real.exp 1 * (1 + D) ^ 12 ≤ Real.exp 1 * (4096 * D ^ 12) := by gcongr
      _ = 4096 * Real.exp 1 * D ^ 12 := by ring
      _ ≤ D * θ * D ^ 12 := by gcongr
      _ ≤ D ^ 8 * θ * D ^ 12 := by gcongr
      _ = _ := by ring
  · change 20 * Real.log D ≤ D / 2 at h5
    change _ ≤ D at h6
    linarith
  · change D ^ 1 ≤ _ at h8
    rwa [pow_one] at h8
  · change D ^ 22 ≤ _ at h9
    by_cases hA : 0 ≤ A
    · refine le_trans ?_ h10
      rw [mul_assoc (A * Y ^ 2), ← Real.exp_natCast_mul, ← Real.exp_add]
      gcongr
      push_cast
      linarith
    · push Not at hA
      have : A * Y ^ 2 * Real.exp (D ^ 22) ^ 2 * Real.exp (-(a * Y)) ≤ 0 := by
        have h13 : 0 ≤ Y ^ 2 * Real.exp (D ^ 22) ^ 2 * Real.exp (-(a * Y)) := by positivity
        nlinarith
      linarith

end Large

/-! ### The node conditions of the clean start -/

section Node

variable {l : ℕ} [NeZero l]

/-- The part of (13.3) [cl:comparison] at one node that the source uses, with error `Δ`: the root
continues, the field is within `Δ` of the free one, `1 − Q` is stable and `𝓛` is within `1 ± Δ` of
the reference form. -/
def first_Clean {n : ℕ} {Ωs : Fin (n + 1) → Type} (E 𝔪 ρ Ca Δ : ℝ) (m : ℂ) (g : GridNodes n)
    (i : ℕ) (ω : GridSpace (Site l) n Ωs) : Prop :=
  let d := tsDk E 𝔪 ρ m g ω i
  let d0 := clData E (1 / 𝔪) m.im ((0 : Site l → ℝ), 0) (fun _ => m)
  (rootPath E (1 / 𝔪) ρ m g ω i).isSome = true ∧
    supNorm (fun x => d.ν x - m / (m.im : ℂ)) ≤ Δ ∧
    IsUnit (1 - analyticQ d.G d.β).det ∧ OpNormLe (1 - analyticQ d.G d.β)⁻¹ Ca ∧
    LoewnerLe ((1 - Δ) • refL d0.Lap (d0.β / d0.m) (gridTime g i)) d.Lap ∧
    LoewnerLe d.Lap ((1 + Δ) • refL d0.Lap (d0.β / d0.m) (gridTime g i))

/-- A conjunction of two events is an event. -/
private theorem first_and {Ω : Type*} [MeasurableSpace Ω] {p q : Ω → Prop}
    (hp : MeasurableSet {ω | p ω}) (hq : MeasurableSet {ω | q ω}) :
    MeasurableSet {ω | p ω ∧ q ω} :=
  hp.inter hq

private theorem first_Clean_meas {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]
    (E 𝔪 ρ Ca Δ : ℝ) (m : ℂ) (g : GridNodes n) (i : ℕ) :
    MeasurableSet[gridPast i] {ω : GridSpace (Site l) n Ωs | first_Clean E 𝔪 ρ Ca Δ m g i ω} := by
  let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast i
  have : SecondCountableTopology (Matrix (Site l) (Site l) ℂ) :=
    inferInstanceAs (SecondCountableTopology (Site l → Site l → ℂ))
  have : SecondCountableTopology (Matrix (Site l) (Site l) ℝ) :=
    inferInstanceAs (SecondCountableTopology (Site l → Site l → ℝ))
  have h := tsEvent_dk_ok (l := l) (Ωs := Ωs) E 𝔪 ρ m g (le_refl i)
  have hlw : ∀ (A B : GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ), Measurable A →
      Measurable B → MeasurableSet {ω | LoewnerLe (A ω) (B ω)} := fun A B hA hB =>
    (hA.prodMk hB) tsEvent_loewner_closed.measurableSet
  have hQ1 : Measurable fun ω => (1 - analyticQ (tsDk E 𝔪 ρ m g ω i).G (tsDk E 𝔪 ρ m g ω i).β :
      Matrix (Site l) (Site l) ℂ) := measurable_const.sub (tsEvent_Q h)
  simp only [first_Clean]
  refine first_and (tsEvent_node_data (l := l) (Ωs := Ωs) E (1 / 𝔪) ρ m g i).2.2
    (first_and ?_ (first_and ?_ (first_and ?_ (first_and ?_ ?_))))
  · refine measurableSet_le ?_ measurable_const
    exact tsEvent_supNorm_meas (v := fun ω => fun x =>
      (tsDk E 𝔪 ρ m g ω i).ν x - m / (m.im : ℂ))
      (measurable_pi_iff.mpr fun x => ((measurable_pi_apply x).comp h.ν).sub_const _)
  · simp only [isUnit_iff_ne_zero]
    exact (measurableSet_singleton (0 : ℂ)).compl.preimage
      (continuous_id.matrix_det.measurable.comp hQ1)
  · exact (tsEvent_opNormLe_closed Ca).measurableSet.preimage (tsEvent_meas_inv hQ1)
  · exact hlw _ _ measurable_const (tsEvent_Lap h)
  · exact hlw _ _ (tsEvent_Lap h) measurable_const

/-- `|y − 1| ≤ Δ` at a clean node. -/
private theorem first_Clean_y {n : ℕ} {Ωs : Fin (n + 1) → Type} {E 𝔪 ρ Ca Δ : ℝ} {m : ℂ}
    (hY : 0 < m.im) {g : GridNodes n} {i : ℕ} {ω : GridSpace (Site l) n Ωs}
    (h : first_Clean E 𝔪 ρ Ca Δ m g i ω) (x : Site l) :
    |(tsDk E 𝔪 ρ m g ω i).y x - 1| ≤ Δ := by
  have h1 : ‖(tsDk E 𝔪 ρ m g ω i).ν x - m / (m.im : ℂ)‖ ≤ Δ :=
    (le_ciSup (f := fun x => ‖(tsDk E 𝔪 ρ m g ω i).ν x - m / (m.im : ℂ)‖)
      (Set.finite_range _).bddAbove x).trans h.2.1
  have h2 : ((tsDk E 𝔪 ρ m g ω i).ν x - m / (m.im : ℂ)).im = (tsDk E 𝔪 ρ m g ω i).y x - 1 := by
    rw [Complex.sub_im, Complex.div_ofReal_im, div_self hY.ne']
    rfl
  rw [← h2]
  exact (Complex.abs_im_le_norm _).trans h1

/-- The reference form is nonnegative when it is sandwiched with a positive error. -/
private theorem first_loewner {A B : Matrix (Site l) (Site l) ℝ} {Δ δ : ℝ} (hΔ : 0 < Δ)
    (hδ : Δ ≤ δ) (h1 : LoewnerLe ((1 - Δ) • A) B) (h2 : LoewnerLe B ((1 + Δ) • A)) :
    LoewnerLe ((1 - δ) • A) B ∧ LoewnerLe B ((1 + δ) • A) := by
  have e : ∀ (c : ℝ) (f : Site l → ℝ), f ⬝ᵥ ((c • A) *ᵥ f) = c * (f ⬝ᵥ (A *ᵥ f)) := fun c f => by
    rw [smul_mulVec, dotProduct_smul, smul_eq_mul]
  have h0 : ∀ f : Site l → ℝ, 0 ≤ f ⬝ᵥ (A *ᵥ f) := fun f => by
    have h3 := (h1 f).trans (h2 f)
    rw [e, e] at h3
    nlinarith
  constructor
  · intro f
    refine le_trans ?_ (h1 f)
    rw [e, e]
    nlinarith [h0 f]
  · intro f
    refine (h2 f).trans ?_
    rw [e, e]
    nlinarith [h0 f]

end Node

/-! ### The clean start gives the good histories -/

section Start

variable {l : ℕ} [NeZero l]

/-- On the start event, up to the first join `k₀`: the node conditions with
`Δ = C_sY^{−.15}`, the typical size of the draws, and the integrals of `b` and `b²`. -/
private theorem first_start {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]
    {E 𝔪 𝔟 cg ρ Ca Cs Bc : ℝ} {jmax : ℕ} {m : ℂ} {g : GridNodes n} {k₀ : ℕ} (hk₀ : k₀ ≤ n)
    {ω : GridSpace (Site l) n Ωs} (hω : ω ∈ startEvent' E 𝔪 𝔟 cg ρ Ca Cs Bc jmax m g k₀) :
    (∀ j ≤ k₀, first_Clean E 𝔪 ρ Ca (Cs * m.im ^ (-(0.15 : ℝ))) m g j ω) ∧
      (∀ r < k₀, ∀ y, |drawAt ω r y| ≤ g.stepVarN (1 / 𝔪) r ^ (-(1 / 12 : ℝ))) ∧
      ∑ r ∈ Finset.range k₀, (gridTime g (r + 1) - gridTime g r) * bQty (tsDk E 𝔪 ρ m g ω r) ≤
        Cs * (m.im ^ (-(1 / 2 : ℝ)) * (1 + Real.log m.im) ^ 6) ∧
      ∑ r ∈ Finset.range k₀, (gridTime g (r + 1) - gridTime g r) *
          bQty (tsDk E 𝔪 ρ m g ω r) ^ 2 ≤
        Cs * (m.im ^ (-(1 : ℝ)) * (1 + Real.log m.im) ^ 12) := by
  have hmin : min k₀ n = k₀ := min_eq_left hk₀
  obtain ⟨⟨⟨⟨hnode, hsum, -⟩, -⟩, -⟩, hdraw, -⟩ := hω
  have hd : ∀ j ≤ k₀, clData E (1 / 𝔪) m.im
      (gridX (truncNodes g k₀) (1 / 𝔪) j (truncSpace k₀ ω), gridTime (truncNodes g k₀) j)
      ((rootPath E (1 / 𝔪) ρ m (truncNodes g k₀) (truncSpace k₀ ω) j).getD 0) =
        tsDk E 𝔪 ρ m g ω j := fun j hj => by
    rw [trunc_X g k₀ _ ω j (by omega), trunc_time g k₀ j (by omega),
      trunc_root E _ ρ m g k₀ ω j (by omega)]
    rfl
  refine ⟨fun j hj => ?_, fun r hr y => ?_, ?_, ?_⟩
  · have h1 := hnode j (by omega)
    simp only at h1
    rw [hd j hj, trunc_time g k₀ j (by omega), trunc_root E _ ρ m g k₀ ω j (by omega)] at h1
    obtain ⟨h2, h3, h4, h5, h6, h7, -⟩ := h1
    refine ⟨h2, ?_, h4, h5, h6, h7⟩
    linarith [tsEvent_opNorm_nonneg (analyticQ (tsDk E 𝔪 ρ m g ω j).G (tsDk E 𝔪 ρ m g ω j).β -
      refQ (analyticQ (clData E (1 / 𝔪) m.im ((0 : Site l → ℝ), 0) (fun _ => m)).G
        (clData E (1 / 𝔪) m.im ((0 : Site l → ℝ), 0) (fun _ => m)).β) (gridTime g j))]
  · have h1 := hdraw r (by omega) y
    have h2 : drawAt (truncSpace k₀ ω) r = drawAt ω r := by
      simp only [drawAt]
      rw [dite_eq_left (show r < min k₀ n by omega), dite_eq_left (show r < n by omega)]
      rfl
    have h3 : (truncNodes g k₀).stepVarN (1 / 𝔪) r = g.stepVarN (1 / 𝔪) r := by
      simp only [GridNodes.stepVarN]
      rw [dite_eq_left (show r < min k₀ n by omega), dite_eq_left (show r < n by omega)]
      rfl
    rw [h2, h3] at h1
    exact h1
  · have h1 := hsum 1 (by simp)
    simp only [hmin] at h1
    have h2 : ∑ r ∈ Finset.range k₀, (gridTime g (r + 1) - gridTime g r) *
        bQty (tsDk E 𝔪 ρ m g ω r) = _ := Finset.sum_congr rfl fun r hr => by
      have hr' := Finset.mem_range.1 hr
      rw [← hd r hr'.le, ← trunc_time g k₀ r (by omega), ← trunc_time g k₀ (r + 1) (by omega),
        ← pow_one (bQty _)]
    rw [h2]
    refine h1.trans (le_of_eq ?_)
    norm_num
    ring
  · have h1 := hsum 2 (by simp)
    simp only [hmin] at h1
    have h2 : ∑ r ∈ Finset.range k₀, (gridTime g (r + 1) - gridTime g r) *
        bQty (tsDk E 𝔪 ρ m g ω r) ^ 2 = _ := Finset.sum_congr rfl fun r hr => by
      have hr' := Finset.mem_range.1 hr
      rw [← hd r hr'.le, ← trunc_time g k₀ r (by omega), ← trunc_time g k₀ (r + 1) (by omega)]
    rw [h2]
    refine h1.trans (le_of_eq ?_)
    norm_num
    ring

/-- At a clean node past `s_* = log Y − 20 log log Y`, the injection bound after (13.15) at `1/8`
with `κ = C_θR_f²`. -/
private theorem first_inj (cg Cg aE : ℝ) (hcg : 0 < cg) (haE : 0 < aE) :
    ∃ r sθ Cθ 𝔪₀ : ℝ, 0 < r ∧ r ≤ 1 / 4 ∧ 0 ≤ Cθ ∧ ∀ 𝔪 : ℝ, 𝔪₀ ≤ 𝔪 → 1 ≤ 𝔪 →
    ∀ (l : ℕ) [NeZero l],
    𝔪 ^ 32 ≤ (l : ℝ) → ∀ E : ℝ, |E| ≤ 𝔪 ^ (-aE) → ∀ m : ℂ, FreeRoot l E (1 / 𝔪) m →
    FreeGapHyp l 𝔪 E m cg Cg → 1 ≤ Real.log m.im → 1 ≤ m.im →
    ∀ (n : ℕ) (Ωs : Fin (n + 1) → Type) (g : GridNodes n) (ρ Ca Δ : ℝ) (i : ℕ)
      (ω : GridSpace (Site l) n Ωs), 0 < Δ → Δ ≤ r →
      first_Clean E 𝔪 ρ Ca Δ m g i ω → gridTime g i ≤ 60 * Real.log 𝔪 → sθ ≤ gridTime g i →
      Real.log m.im - 20 * Real.log (Real.log m.im) ≤ gridTime g i → ∀ f : Site l → ℝ,
      ∑ x, (tsDk E 𝔪 ρ m g ω i).mass x * f x * ∑ z, (tsDk E 𝔪 ρ m g ω i).P x z * f z ≤
        1 / 8 * (∑ x, (tsDk E 𝔪 ρ m g ω i).mass x * f x ^ 2) +
          Cθ * Real.exp (Real.log m.im ^ 22) ^ 2 *
            (∑ x, (tsDk E 𝔪 ρ m g ω i).mass x * |f x|) ^ 2 := by
  obtain ⟨δ, sθ, Cθ, 𝔪₀, hδ, hinj⟩ := cl_inj cg Cg aE hcg haE (1 / 8) (by norm_num)
  refine ⟨min (1 / 4) (δ / 3), sθ, |Cθ|, 𝔪₀, by positivity, min_le_left _ _, abs_nonneg _, ?_⟩
  intro 𝔪 h𝔪 h𝔪1 l _ hl E hE m hm hgap hD hY1 n Ωs g ρ Ca Δ i ω hΔ hΔr hcl hs60 hsθ hs f
  have h𝔪0 : 0 < 𝔪 := by linarith
  have hY0 : 0 < m.im := by linarith
  have hγ : 0 < 1 / 𝔪 := by positivity
  have hD0 : 0 < Real.log m.im := by linarith
  have hroot := first_root hγ hY0 (tsEventMeas_root E (1 / 𝔪) ρ m g ω i hcl.1)
  obtain ⟨hP0, hP1, hrev, -, hmass, -, -⟩ := field_markov (tsDk E 𝔪 ρ m g ω i) hroot.1
  have hΔδ : Δ ≤ δ / 3 := hΔr.trans (min_le_right _ _)
  have hΔ4 : Δ ≤ 1 / 4 := hΔr.trans (min_le_left _ _)
  obtain ⟨hL1, hL2⟩ := first_loewner hΔ (by linarith : Δ ≤ δ) hcl.2.2.2.2.1 hcl.2.2.2.2.2
  have hl4 : 𝔪 ^ 4 ≤ (l : ℝ) := (pow_le_pow_right₀ h𝔪1 (by norm_num)).trans hl
  obtain ⟨c₀, hc₀⟩ : ∃ c₀, c₀ = (clData E (1 / 𝔪) m.im ((0 : Site l → ℝ), 0) (fun _ => m)).β /
      (clData E (1 / 𝔪) m.im ((0 : Site l → ℝ), 0) (fun _ => m)).m := ⟨_, rfl⟩
  have hc₀0 : 0 < c₀ := by
    rw [hc₀]
    exact div_pos (mul_pos (pow_pos hY0 2) (mul_pos hγ (Real.exp_pos _)))
      (one_div_pos.2 (mul_pos hγ hY0))
  have hmx : ∀ x, (tsDk E 𝔪 ρ m g ω i).mass x =
      c₀ * Real.exp (-gridTime g i) * (tsDk E 𝔪 ρ m g ω i).y x ^ 2 := fun x => by
    have : (tsDk E 𝔪 ρ m g ω i).h = c₀ * Real.exp (-gridTime g i) := by
      rw [hc₀]
      simp only [RespData.h, tsDk, clData, remVar, neg_zero, Real.exp_zero, mul_one]
      ring
    rw [RespData.mass, this]
  have hsand : ∀ x, (1 - δ) * (c₀ * Real.exp (-gridTime g i)) ≤ (tsDk E 𝔪 ρ m g ω i).mass x ∧
      (tsDk E 𝔪 ρ m g ω i).mass x ≤ (1 + δ) * (c₀ * Real.exp (-gridTime g i)) := fun x => by
    have h1 := abs_le.1 (first_Clean_y hY0 hcl x)
    have h2 : 0 < c₀ * Real.exp (-gridTime g i) := mul_pos hc₀0 (Real.exp_pos _)
    rw [hmx, mul_comm (1 - δ), mul_comm (1 + δ)]
    constructor
    · refine mul_le_mul_of_nonneg_left ?_ h2.le
      nlinarith [h1.1, h1.2]
    · refine mul_le_mul_of_nonneg_left ?_ h2.le
      nlinarith [h1.1, h1.2]
  have hs0 := tsEvent_time_nonneg g i
  have hlen : 𝔪 * Real.exp (gridTime g i / 2) / m.im ^ (3 / 2 : ℝ) ≤ l := by
    have h1 : 1 ≤ m.im ^ (3 / 2 : ℝ) := Real.one_le_rpow hY1 (by norm_num)
    have h2 : Real.exp (gridTime g i / 2) ≤ 𝔪 ^ 30 := by
      calc _ ≤ Real.exp ((30 : ℕ) * Real.log 𝔪) := Real.exp_le_exp.2 (by push_cast; linarith)
        _ = 𝔪 ^ 30 := by rw [Real.exp_natCast_mul, Real.exp_log h𝔪0]
    calc _ ≤ 𝔪 * Real.exp (gridTime g i / 2) := div_le_self (by positivity) h1
      _ ≤ 𝔪 * 𝔪 ^ 30 := by gcongr
      _ = 𝔪 ^ 31 := by ring
      _ ≤ 𝔪 ^ 32 := pow_le_pow_right₀ h𝔪1 (by norm_num)
      _ ≤ l := hl
  have hwin : Real.log m.im ^ (-20 : ℝ) ≤ Real.exp (gridTime g i) / m.im := by
    rw [le_div_iff₀ hY0]
    calc Real.log m.im ^ (-20 : ℝ) * m.im =
          Real.exp (Real.log m.im - 20 * Real.log (Real.log m.im)) := by
          rw [Real.rpow_def_of_pos hD0, sub_eq_add_neg, Real.exp_add, Real.exp_log hY0]
          rw [mul_comm]
          congr 2
          ring
      _ ≤ _ := Real.exp_le_exp.2 hs
  have h1 := (hinj 𝔪 h𝔪 l hl4 E hE m hm hgap (gridTime g i) (tsDk E 𝔪 ρ m g ω i) hmass hrev hP0
    hP1 (by rw [← hc₀]; exact hsand) hL1 hL2 hsθ hlen f).2 hwin
  refine h1.trans ?_
  gcongr
  exact le_abs_self _

end Start

/-! ### The first proposal -/

section Core

/-- The source at the first join with its bounds, from a good history. -/
private theorem first_final {l : ℕ} [NeZero l] {kk : ℕ} {d d0 : RespData l} (hd : RootState d)
    {p : Fin kk → Site l} {B B' fs f dim loss : ℝ} {q₀ : Src l kk}
    {P : Matrix (Fin kk) (Fin kk) ℝ} (hB : 0 ≤ B) (hB' : 2 * B ≤ B')
    (hq₀ : SrcGood d0 p B fs dim q₀) (hinv : first_Inv d q₀.1 q₀.2 P)
    (hF : srcF d (q₀.1 * P) ≤ f / 4) (hloss : q₀.2.trace - P.trace ≤ loss) :
    SrcGood d p B' f (dim - loss) (q₀.1 * P * srcNorm (srcGram d (q₀.1 * P)) P, P) := by
  obtain ⟨h1, h2, -, -, h5, -, h7⟩ := hq₀
  obtain ⟨n1, n2, n3, n4⟩ := first_norm hd hinv hB h5
  refine ⟨fun x hx j => ?_, hinv.1, n1, n2, fun v => (n3 v).trans ?_, by linarith, ?_⟩
  · have hz : ∀ i, q₀.1 x i = 0 := h1 x hx
    simp only [Matrix.mul_assoc]
    rw [Matrix.mul_apply]
    exact Finset.sum_eq_zero fun i _ => by rw [hz, zero_mul]
  · exact mul_le_mul_of_nonneg_right hB' (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  · rw [first_rank h2.2] at h7
    rw [first_rank hinv.1.2]
    linarith

set_option maxHeartbeats 400000 in
-- the choice of all sizes and the assembly are one proof
/-- The first proposal for any sites, §16.3 of Proposition 12 [pa:prop]. -/
theorem first_core (aE cg Cg : ℝ) (haE : 0 < aE) (hcg : 0 < cg) (hCg : 0 < Cg) :
    FirstCoreStmt aE cg Cg := by
  intro C₀ hC₀
  refine ⟨2 * C₀, by linarith, ?_⟩
  intro aμ Ab B₀ aρ Ca Cs Bc L₀ jmax haμ hAb hB₀ haρ hCa hCs hBc hL₀ δ f r₁ hδ hf hr₁
  obtain ⟨C₁, hC₁⟩ : ∃ C₁, C₁ = max Ca 2 := ⟨_, rfl⟩
  have hC₁1 : 1 ≤ C₁ := by rw [hC₁]; linarith [le_max_right Ca 2]
  obtain ⟨C, Ag, 𝔪₁, hC, hrun⟩ := first_run C₁ aρ hC₁1 haρ
  obtain ⟨r, sθ, Cθ, 𝔪₂, hr0, hr4, hCθ, hinj⟩ := first_inj cg Cg aE hcg haE
  obtain ⟨c, 𝔪₃, hc, hYs⟩ := first_Y aE haE
  obtain ⟨K, hK⟩ : ∃ K, K = 4 * Real.exp (2 * (C * Cs)) * (C₀ + 4 * (C * Cs) + 2) := ⟨_, rfl⟩
  have hK0 : 0 < K := by rw [hK]; positivity
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = min 1 (min (f * r₁ / (8 * K)) (δ * r₁ / (8 * (C * (K + Cs) + 1)))) :=
    ⟨_, rfl⟩
  have hθ0 : 0 < θ := by rw [hθ]; positivity
  have hθ1 : θ ≤ 1 := by rw [hθ]; exact min_le_left _ _
  have hθK : K * θ ≤ f * r₁ / 8 := by
    have h1 : θ ≤ f * r₁ / (8 * K) := by
      rw [hθ]; exact (min_le_right _ _).trans (min_le_left _ _)
    rw [le_div_iff₀ (by positivity)] at h1
    linarith
  have hθC : (C * (K + Cs) + 1) * θ ≤ δ * r₁ / 8 := by
    have h1 : θ ≤ δ * r₁ / (8 * (C * (K + Cs) + 1)) := by
      rw [hθ]; exact (min_le_right _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h1
    linarith
  have hAb0 : 0 < Ab := by linarith
  have hdE : 0 < dExp := by norm_num [dExp]
  obtain ⟨Y₀, hlarge⟩ := first_large θ C₁ Cs r sθ (dExp / Ab) (aμ / Ab) (480 / c * Cθ) hθ0 hr0
    (by positivity) (by positivity)
  obtain ⟨𝔪₄, h𝔪₄⟩ : ∃ 𝔪₄ : ℝ, ∀ x : ℝ, 𝔪₄ ≤ x → C₀ * Real.log x ≤ x := by
    have h1 := Real.isLittleO_log_id_atTop.bound (show (0 : ℝ) < 1 / C₀ by positivity)
    obtain ⟨M, hM⟩ := Filter.eventually_atTop.1 (h1.and (Filter.eventually_ge_atTop (0 : ℝ)))
    refine ⟨M, fun x hx => ?_⟩
    obtain ⟨h2, h3⟩ := hM x hx
    rw [id, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg h3] at h2
    have h4 := (le_abs_self _).trans h2
    calc C₀ * Real.log x ≤ C₀ * (1 / C₀ * x) := by gcongr
      _ = x := by field_simp
  refine ⟨max Ag 0, max (max 𝔪₁ 𝔪₂) (max (max 𝔪₃ 𝔪₄) (max (Real.exp (Y₀ / c)) 100)), ?_⟩
  intro 𝔪 𝔟 h𝔪 l _ E m n Ωs _ P _ g N k hfr hE3 kk p dim q₀ hk hkμ hq₀ hsrc ρ StartO
  simp only [max_le_iff] at h𝔪
  obtain ⟨⟨h𝔪1, h𝔪2⟩, ⟨h𝔪3, h𝔪4⟩, h𝔪5, h𝔪6⟩ := h𝔪
  obtain ⟨e1, e2, e3, -, e5, -, e7, e8, e9, e10, e11⟩ := hfr
  have h𝔪0 : 0 < 𝔪 := by linarith
  have h𝔪one : 1 ≤ 𝔪 := by linarith
  have hγ : 0 < 1 / 𝔪 := by positivity
  have hl4 : 𝔪 ^ 4 ≤ (l : ℝ) := (pow_le_pow_right₀ h𝔪one (by norm_num)).trans e5
  have hlog0 : 0 < Real.log 𝔪 := Real.log_pos (by linarith)
  -- the scale of `Y`
  obtain ⟨hY1, hY2⟩ := hYs 𝔪 h𝔪3 l hl4 E e7 m e8
  have hYY₀ : Y₀ ≤ m.im := by
    refine le_trans ?_ hY1
    have := (Real.le_log_iff_exp_le h𝔪0).2 h𝔪5
    rw [div_le_iff₀ hc] at this
    linarith
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9⟩ := hlarge m.im hYY₀
  obtain ⟨D, hD⟩ : ∃ D, D = Real.log m.im := ⟨_, rfl⟩
  obtain ⟨η, hη⟩ : ∃ η, η = m.im ^ (-(1 / 2 : ℝ)) * (1 + Real.log m.im) ^ 6 := ⟨_, rfl⟩
  rw [← hη] at g3 g4
  have hY0 : 0 < m.im := by
    have := hC₁1.trans g2
    linarith
  have hYone : 1 ≤ m.im := hC₁1.trans g2
  have hD1 : 1 ≤ D := by rw [hD]; exact g1
  have hη0 : 0 < η := by
    rw [hη]
    have : 0 < 1 + Real.log m.im := by linarith
    positivity
  have hη2 : η ^ 2 = m.im ^ (-(1 : ℝ)) * (1 + Real.log m.im) ^ 12 := by
    have : (m.im ^ (-(1 / 2 : ℝ))) ^ 2 = m.im ^ (-(1 : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hY0.le]
      norm_num
    rw [hη, mul_pow, this]
    ring
  have hηY : (m.im)⁻¹ * (1 + D) ^ 12 = η ^ 2 := by
    rw [hη2, Real.rpow_neg_one, hD]
  have hηY' : (m.im)⁻¹ ≤ η ^ 2 := by
    rw [← hηY]
    exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by linarith))
  -- the scale of `𝔟`
  have hb1 : Real.log 𝔪 ≤ Ab * Real.log 𝔟 := by
    have := Real.log_le_log h𝔪0 e3
    rwa [Real.log_rpow e1] at this
  have hb2 : Real.log 𝔪 / Ab ≤ Real.log 𝔟 := by
    rw [div_le_iff₀ hAb0]; linarith
  have hb0 : 0 < Real.log 𝔟 := lt_of_lt_of_le (by positivity) hb2
  have hbμ : 𝔟 ^ (-aμ) ≤ Real.exp (-(aμ / Ab * m.im)) := by
    rw [Real.rpow_def_of_pos e1]
    refine Real.exp_le_exp.2 ?_
    have h1 : aμ / Ab * m.im ≤ aμ * Real.log 𝔟 := by
      calc aμ / Ab * m.im ≤ aμ / Ab * Real.log 𝔪 := by gcongr
        _ = aμ * (Real.log 𝔪 / Ab) := by ring
        _ ≤ _ := by gcongr
    linarith
  have hbμ1 : 𝔟 ^ (-aμ) ≤ 1 := hbμ.trans (Real.exp_le_one_iff.2 (by
    have : 0 ≤ aμ / Ab * m.im := by positivity
    linarith))
  have hk𝔪 : (kk : ℝ) ≤ 𝔪 := hkμ.trans (mul_le_of_le_one_right h𝔪0.le hbμ1)
  -- the first join
  obtain ⟨k₀, hk₀⟩ : ∃ k₀, k₀ = k 0 := ⟨_, rfl⟩
  have hk₀n : k₀ ≤ n := hk₀ ▸ (e11.1.monotone (Nat.zero_le N)).trans e11.2.1
  have hs₀ : gridTime g k₀ = dExp * Real.log 𝔟 := hk₀ ▸ e11.2.2.1
  have hs60 : gridTime g k₀ ≤ 60 * Real.log 𝔪 := by
    rw [hk₀, ← e11.2.2.2.1]
    exact tsEvent_time_mono g (e11.1.monotone (Nat.zero_le N))
  have hmesh : g.MeshCond ((l : ℝ) ^ 2) Ag :=
    le_trans e10 (Real.rpow_le_rpow_of_exponent_le tsEvent_V1 (neg_le_neg (le_max_left _ _)))
  have hmesh1 : g.mesh ≤ 1 := by
    refine le_trans e10 ?_
    exact Real.rpow_le_one_of_one_le_of_nonpos tsEvent_V1
      (neg_nonpos.2 (le_max_right _ _))
  obtain ⟨ss, hss⟩ : ∃ ss, ss = D - 20 * Real.log D := ⟨_, rfl⟩
  have hss0 : 0 ≤ ss ∧ sθ ≤ ss := by
    rw [hss, hD]
    exact ⟨(le_max_right _ _).trans g6, (le_max_left _ _).trans g6⟩
  have hssk : ss ≤ gridTime g k₀ := by
    have h1 : 0 ≤ Real.log D := Real.log_nonneg hD1
    calc ss ≤ D := by rw [hss]; linarith
      _ ≤ dExp / Ab * m.im := by rw [hD]; exact g8
      _ ≤ dExp / Ab * Real.log 𝔪 := by gcongr
      _ = dExp * (Real.log 𝔪 / Ab) := by ring
      _ ≤ dExp * Real.log 𝔟 := by gcongr
      _ = _ := hs₀.symm
  -- the first node past `s_*`
  classical
  have hex : ∃ i, ss ≤ gridTime g i := ⟨k₀, hssk⟩
  obtain ⟨i₁, hi₁⟩ : ∃ i₁, i₁ = Nat.find hex := ⟨_, rfl⟩
  have hi₁s : ss ≤ gridTime g i₁ := hi₁ ▸ Nat.find_spec hex
  have hi₁k : i₁ ≤ k₀ := hi₁ ▸ Nat.find_min' hex hssk
  have hi₁e : gridTime g i₁ ≤ ss + 1 := by
    rcases Nat.eq_zero_or_pos i₁ with h0 | h0
    · obtain ⟨ω⟩ : Nonempty (GridSpace (Site l) n Ωs) := by
        have : IsProbabilityMeasure (stdGauss (Site l)) := by unfold stdGauss; infer_instance
        have : IsProbabilityMeasure (gridMeasure (ι := Site l) P) := by
          unfold gridMeasure; infer_instance
        exact nonempty_of_isProbabilityMeasure (gridMeasure (ι := Site l) P)
      rw [h0, (lateSteps_node0 g 1 ω).2]
      linarith [hss0.1]
    · obtain ⟨i', hi'⟩ : ∃ i', i₁ = i' + 1 := ⟨i₁ - 1, by omega⟩
      have h1 : gridTime g i' < ss := by
        have := Nat.find_min hex (m := i') (by omega)
        exact not_le.1 this
      have h2 := (first_mesh g (i := i') (by omega)).2
      rw [hi']
      linarith
  have hwin : Real.exp (gridTime g i₁) * η ^ 2 ≤ θ := by
    have hD0 : 0 < D := by linarith
    have h1 : Real.exp (ss + 1) = Real.exp 1 * m.im / D ^ 20 := by
      have h2 : Real.exp (20 * Real.log D) = D ^ 20 := by
        rw [show (20 : ℝ) = ((20 : ℕ) : ℝ) by norm_num, Real.exp_natCast_mul, Real.exp_log hD0]
      rw [hss, show D - 20 * Real.log D + 1 = 1 + D - 20 * Real.log D by ring, Real.exp_sub,
        Real.exp_add, h2, hD, Real.exp_log hY0]
    calc Real.exp (gridTime g i₁) * η ^ 2 ≤ Real.exp (ss + 1) * η ^ 2 := by gcongr
      _ = Real.exp 1 * (1 + D) ^ 12 / D ^ 20 := by
          rw [h1, ← hηY]
          field_simp
      _ ≤ θ := by
          rw [div_le_iff₀ (by positivity), hD]
          exact g5
  -- the errors of size `V^{−1}`
  obtain ⟨V1, hV1⟩ : ∃ V1, V1 = ((l : ℝ) ^ 2) ^ (-(1 : ℝ)) := ⟨_, rfl⟩
  have hs0nn := tsEvent_time_nonneg g k₀
  have hκ₁ : gridTime g k₀ * V1 ≤ η ^ 2 := by
    have h1 : V1 ≤ (𝔪 ^ 3)⁻¹ := by
      rw [hV1, Real.rpow_neg_one]
      refine inv_anti₀ (by positivity) ?_
      have h2 : 𝔪 ^ 3 ≤ (l : ℝ) := (pow_le_pow_right₀ h𝔪one (by norm_num)).trans e5
      have h3 : (1 : ℝ) ≤ l := (one_le_pow₀ h𝔪one).trans e5
      nlinarith
    have hlog𝔪 : Real.log 𝔪 ≤ 𝔪 := (Real.log_le_sub_one_of_pos h𝔪0).trans (by linarith)
    have hV0 : 0 ≤ V1 := by rw [hV1]; exact Real.rpow_nonneg (by positivity) _
    calc gridTime g k₀ * V1 ≤ (60 * 𝔪) * (𝔪 ^ 3)⁻¹ := by
          refine mul_le_mul (hs60.trans (by linarith)) h1 hV0 (by positivity)
      _ = 60 / 𝔪 * 𝔪⁻¹ := by field_simp
      _ ≤ 1 * 𝔪⁻¹ := by
          gcongr
          rw [div_le_one h𝔪0]
          linarith
      _ = 𝔪⁻¹ := one_mul _
      _ ≤ (m.im)⁻¹ := inv_anti₀ hY0 (hY2.trans hlog𝔪)
      _ ≤ η ^ 2 := hηY'
  obtain ⟨R, hR⟩ : ∃ R, R = Cθ * Real.exp (Real.log m.im ^ 22) ^ 2 := ⟨_, rfl⟩
  have hR0 : 0 ≤ R := by rw [hR]; positivity
  have hκ₂ : gridTime g k₀ * (8 * R * (kk * m.im / 𝔪) + V1) ≤ θ := by
    have h1 : (kk : ℝ) * m.im / 𝔪 ≤ m.im * Real.exp (-(aμ / Ab * m.im)) := by
      rw [div_le_iff₀ h𝔪0]
      calc (kk : ℝ) * m.im ≤ 𝔪 * 𝔟 ^ (-aμ) * m.im := by gcongr
        _ ≤ 𝔪 * Real.exp (-(aμ / Ab * m.im)) * m.im := by gcongr
        _ = _ := by ring
    have h2 : gridTime g k₀ ≤ 60 / c * m.im := by
      refine hs60.trans ?_
      rw [div_mul_eq_mul_div, le_div_iff₀ hc]
      linarith
    have h3 : gridTime g k₀ * (8 * R * (kk * m.im / 𝔪)) ≤ θ / 2 := by
      refine le_trans ?_ g9
      calc gridTime g k₀ * (8 * R * (kk * m.im / 𝔪)) ≤
            60 / c * m.im * (8 * R * (m.im * Real.exp (-(aμ / Ab * m.im)))) := by gcongr
        _ = _ := by rw [hR]; ring
    rw [mul_add]
    linarith
  -- the node conditions
  obtain ⟨Δ, hΔ⟩ : ∃ Δ, Δ = Cs * m.im ^ (-(0.15 : ℝ)) := ⟨_, rfl⟩
  have hΔ0 : 0 < Δ := by rw [hΔ]; positivity
  have hΔr : Δ ≤ r := by rw [hΔ]; exact g7
  have hgap : FreeGapHyp l 𝔪 E m cg Cg := by
    refine e9 𝔪 ?_ le_rfl m e8
    calc 𝔪 ^ (1 / 3 : ℝ) ≤ 𝔪 ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le h𝔪one (by norm_num)
      _ = 𝔪 := Real.rpow_one 𝔪
  obtain ⟨Nd, hNd⟩ : ∃ Nd : ℕ → Set (GridSpace (Site l) n Ωs), Nd = fun i =>
      {ω | first_Clean E 𝔪 ρ Ca Δ m g i ω} ∩ {_ω | gridTime g i ≤ 60 * Real.log 𝔪} := ⟨_, rfl⟩
  have hNdi : ∀ i ω, ω ∈ Nd i ↔
      first_Clean E 𝔪 ρ Ca Δ m g i ω ∧ gridTime g i ≤ 60 * Real.log 𝔪 := fun i ω => by
    rw [hNd]; rfl
  have hB0 : 0 ≤ C₀ * m.im := by positivity
  have hrun' := hrun 𝔪 h𝔪1 l e5 E m
    ((div_le_one (by linarith)).2 hC₁1 |>.trans hYone) e8 n Ωs P g hmesh k₀ hk₀n hs60 kk q₀
    (C₀ * m.im) hk hk𝔪 hB0
    ((mul_le_mul_of_nonneg_left hY2 (by linarith)).trans (h𝔪₄ 𝔪 h𝔪4)) hq₀ C₀ Cs η θ R i₁ Nd
    (by linarith) hCs.le hη0 g3 hθ1 hR0 hi₁k
    (fun ω => by
      obtain ⟨-, s2, s3, s4, s5, s6, -⟩ := hsrc ω
      refine ⟨s2, s3, s4, s5, s6.trans ?_⟩
      rw [mul_div_assoc, ← hηY, ← hD, div_eq_inv_mul]
      have h1 : D ^ 4 ≤ (1 + D) ^ 12 :=
        (pow_le_pow_right₀ hD1 (by norm_num)).trans (pow_le_pow_left₀ (by linarith)
          (by linarith) 12)
      gcongr)
    (fun i => by
      rw [hNd]
      let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast i
      exact (first_Clean_meas E 𝔪 ρ Ca Δ m g i).inter (MeasurableSet.const _))
    (fun i ω hω => by
      obtain ⟨h1, -⟩ := (hNdi i ω).1 hω
      refine ⟨h1.1, fun x => ?_, h1.2.2.1,
        tsEvent_op_mono hCa.le (hC₁ ▸ le_max_left _ _) h1.2.2.2.1⟩
      have h2 := abs_le.1 (first_Clean_y hY0 h1 x)
      constructor <;> linarith [h2.1, h2.2])
    (fun i ω hω hi => by
      obtain ⟨h1, h2⟩ := (hNdi i ω).1 hω
      have h3 : ss ≤ gridTime g i := hi₁s.trans (tsEvent_time_mono g hi)
      rw [hR]
      exact hinj 𝔪 h𝔪2 h𝔪one l e5 E e7 m e8 hgap g1 hYone n Ωs g ρ Ca Δ i ω hΔ0 hΔr h1 h2
        (hss0.2.trans h3) (by rw [← hD, ← hss]; exact h3))
    (by rw [← hV1]; exact hκ₁) (by rw [← hV1]; exact hκ₂) hwin
  rw [← hK] at hrun'
  obtain ⟨Gd, Pf, hPfm, hGdm, hGdin, hGdinv, hint1, hint2, hbound⟩ := hrun'
  -- the start event lies in the good histories
  have hSG : StartO ⊆ Gd := fun ω hω => by
    have hω' := hω.1
    rw [← hk₀] at hω'
    obtain ⟨h1, h2, h3, h4⟩ := first_start hk₀n hω'
    refine hGdin ω (fun j hj => (hNdi j ω).2 ⟨?_, (tsEvent_time_mono g hj).trans hs60⟩)
      (fun r hr => h2 r hr) ?_ ?_
    · rw [hΔ]; exact h1 j hj
    · rw [hη]; exact h3
    · rw [hη2]; exact h4
  have hSroot : ∀ ω ∈ StartO, RootState (tsDk E 𝔪 ρ m g ω k₀) := fun ω hω => by
    have hω' := hω.1
    rw [← hk₀] at hω'
    exact (first_root hγ hY0 (tsEventMeas_root E (1 / 𝔪) ρ m g ω k₀
      ((first_start hk₀n hω').1 k₀ le_rfl).1)).1
  have hok := tsEvent_dk_ok (l := l) (Ωs := Ωs) E 𝔪 ρ m g (le_refl k₀)
  have hq₀k : Measurable[gridPast k₀] q₀ := hq₀.mono (gridPast_mono (Nat.zero_le k₀)) le_rfl
  have hSPm : Measurable[gridPast k₀] fun ω => (q₀ ω).1 * Pf ω := by
    let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast k₀
    exact first_mulR_meas (measurable_fst.comp hq₀k) hPfm
  rw [← hk₀]
  refine ⟨{ω | srcF (tsDk E 𝔪 ρ m g ω k₀) ((q₀ ω).1 * Pf ω) ≤ f / 4} ∩
      {ω | (q₀ ω).2.trace - (Pf ω).trace ≤ δ * kk},
    fun ω => ((q₀ ω).1 * Pf ω * srcNorm (srcGram (tsDk E 𝔪 ρ m g ω k₀) ((q₀ ω).1 * Pf ω)) (Pf ω),
      Pf ω), ?_, ?_, ?_, ?_⟩
  · let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast k₀
    have h1 : ∀ M : GridSpace (Site l) n Ωs → Matrix (Fin kk) (Fin kk) ℝ, Measurable M →
        Measurable fun ω => (M ω).trace := fun M hM => by
      simp only [trace, diag_apply]
      exact Finset.measurable_sum _ fun a _ => hM.eval_matrix
    exact (measurableSet_le (first_F_meas hok hSPm) measurable_const).inter
      (measurableSet_le ((h1 _ (measurable_snd.comp hq₀k)).sub (h1 _ hPfm)) measurable_const)
  · let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast k₀
    have h1 := (srcOps_measurable (kk := kk) (1 / 2) 2 0).2.1.comp
      ((first_gram_meas hok hSPm).prodMk hPfm)
    exact (first_mulR_meas hSPm h1).prodMk hPfm
  · intro T hT
    have : IsProbabilityMeasure (stdGauss (Site l)) := by unfold stdGauss; infer_instance
    have hμ : IsProbabilityMeasure (gridMeasure (ι := Site l) P) := by
      unfold gridMeasure; infer_instance
    have hT' : MeasurableSet T := gridPast_le 0 _ hT
    have hμT : 0 ≤ (gridMeasure P).real T := measureReal_nonneg
    obtain ⟨b1, b2⟩ := hbound T hT
    have hk0 : (0 : ℝ) < kk := by exact_mod_cast hk
    have hkone : (1 : ℝ) ≤ kk := by exact_mod_cast hk
    obtain ⟨A1, hA1⟩ : ∃ A1 : Set (GridSpace (Site l) n Ωs), A1 = {ω | ω ∈ Gd ∧
      f / 4 ≤ srcF (tsDk E 𝔪 ρ m g ω k₀) ((q₀ ω).1 * Pf ω)} := ⟨_, rfl⟩
    obtain ⟨A2, hA2⟩ : ∃ A2 : Set (GridSpace (Site l) n Ωs), A2 = {ω | ω ∈ Gd ∧
      δ * kk ≤ (q₀ ω).2.trace - (Pf ω).trace} := ⟨_, rfl⟩
    have hroot0 : ∀ ω, 0 ≤ srcF (tsDk E 𝔪 ρ m g ω k₀) ((q₀ ω).1 * Pf ω) := fun ω =>
      first_F_nonneg (mul_nonneg (sq_nonneg _) (mul_nonneg hγ.le (Real.exp_pos _).le)) _
    have m1 := first_markov (gridMeasure P)
      (X := Gd.indicator fun ω => srcF (tsDk E 𝔪 ρ m g ω k₀) ((q₀ ω).1 * Pf ω))
      (fun ω => Set.indicator_nonneg (fun ω _ => hroot0 ω) ω) hint1 (a := f / 4) (η := r₁ / 2)
      (by positivity) T A1 hT'
      (fun ω hω => by
        rw [hA1] at hω
        rw [Set.indicator_of_mem hω.1]
        exact hω.2)
      (b1.trans (mul_le_mul_of_nonneg_right (by linarith) hμT)) (by positivity)
    have m2 := first_markov (gridMeasure P)
      (X := Gd.indicator fun ω => 1 / 4 * ((q₀ ω).2.trace - (Pf ω).trace))
      (fun ω => Set.indicator_nonneg (fun ω hω => by
        obtain ⟨h1, h2, -⟩ := hGdinv ω hω
        have h3 : (Pf ω).rank ≤ (q₀ ω).2.rank := by
          conv_lhs => rw [← h2]
          exact rank_mul_le_left _ _
        have h4 : ((Pf ω).rank : ℝ) ≤ (q₀ ω).2.rank := by exact_mod_cast h3
        rw [first_rank h1.2, first_rank (hsrc ω).2.1.2] at h4
        linarith) ω) hint2 (a := δ * kk / 4) (η := r₁ / 2)
      (by positivity) T A2 hT'
      (fun ω hω => by
        rw [hA2] at hω
        rw [Set.indicator_of_mem hω.1]
        linarith [hω.2])
      (b2.trans (mul_le_mul_of_nonneg_right (by
        have h1 : C * (K * θ + Cs * η) + η ^ 2 ≤ δ * r₁ / 8 := by
          have h2 : C * (K * θ + Cs * η) ≤ C * (K * θ + Cs * θ) := by gcongr
          have h3 : (C * (K + Cs) + 1) * θ = C * (K * θ + Cs * θ) + θ := by ring
          linarith
        calc (kk : ℝ) * (C * (K * θ + Cs * η) + η ^ 2) ≤ kk * (δ * r₁ / 8) := by gcongr
          _ = _ := by ring) hμT)) (by positivity)
    have hsub : T ∩ (StartO ∩ ({ω | srcF (tsDk E 𝔪 ρ m g ω k₀) ((q₀ ω).1 * Pf ω) ≤ f / 4} ∩
        {ω | (q₀ ω).2.trace - (Pf ω).trace ≤ δ * kk})ᶜ) ⊆ (T ∩ A1) ∪ (T ∩ A2) := by
      rintro ω ⟨h1, h2, h3⟩
      have h4 := hSG h2
      by_cases h5 : srcF (tsDk E 𝔪 ρ m g ω k₀) ((q₀ ω).1 * Pf ω) ≤ f / 4
      · right
        refine ⟨h1, ?_⟩
        rw [hA2]
        refine ⟨h4, ?_⟩
        by_contra h6
        exact h3 ⟨h5, (not_le.1 h6).le⟩
      · left
        refine ⟨h1, ?_⟩
        rw [hA1]
        exact ⟨h4, (not_le.1 h5).le⟩
    calc gridMeasure P _ ≤ gridMeasure P ((T ∩ A1) ∪ (T ∩ A2)) := measure_mono hsub
      _ ≤ gridMeasure P (T ∩ A1) + gridMeasure P (T ∩ A2) := measure_union_le _ _
      _ ≤ ENNReal.ofReal (r₁ / 2) * gridMeasure P T + ENNReal.ofReal (r₁ / 2) *
          gridMeasure P T := add_le_add m1 m2
      _ = ENNReal.ofReal r₁ * gridMeasure P T := by
          rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]
  · rintro ω ⟨h1, h2, h3⟩
    exact first_final (hSroot ω h1) hB0 (by linarith) (hsrc ω) (hGdinv ω (hSG h1)) h2 h3

/-- The first proposal for a prescribed list, §16.3 of Proposition 12 [pa:prop], from the free
source (16.4) [pa:initial]. -/
theorem first_proposal (aE cg Cg : ℝ) (haE : 0 < aE) (hcg : 0 < cg) (hCg : 0 < Cg)
    (hfree : FreeSourceStmt) : FirstStmt aE cg Cg := by
  obtain ⟨Cf, hCf, hfr⟩ := hfree
  obtain ⟨CS, hCS, hcore⟩ := first_core aE cg Cg haE hcg hCg Cf hCf
  refine ⟨CS, hCS, ?_⟩
  intro h₀ aμ Ab B₀ aρ Ca Cs Bc L₀ jmax hh₀ haμ hAb hB₀ haρ hCa hCs hBc hL₀ δ f r₁ hδ hf hr₁
  obtain ⟨𝔪₁, h1⟩ := hfr aE h₀ aμ Ab (δ / 2) haE hh₀ haμ hAb (by positivity)
  obtain ⟨Ag, 𝔪₂, h2⟩ := hcore aμ Ab B₀ aρ Ca Cs Bc L₀ jmax haμ hAb hB₀ haρ hCa hCs hBc hL₀ (δ / 2)
    f r₁ (by positivity) hf hr₁
  refine ⟨Ag, max 𝔪₁ 𝔪₂, ?_⟩
  intro 𝔪 𝔟 h𝔪 l _ E m n Ωs _ P _ g N k hfm hE3 root nn h H D hD hwin ρ StartO
  obtain ⟨q, hq⟩ := h1 𝔪 𝔟 ((le_max_left _ _).trans h𝔪) hfm.1 hfm.2.1 hfm.2.2.1 l hfm.2.2.2.1
    hfm.2.2.2.2.1 E m hfm.2.2.2.2.2.2.1 hE3 hfm.2.2.2.2.2.2.2.1 root nn h H D hD hwin
  have hk : 1 ≤ D.length := by
    have h3 : 0 < H := by
      have : (0 : ℝ) < H := (Real.rpow_pos_of_pos hfm.1 _).trans_le hwin.2.1
      exact_mod_cast this
    have h4 := hD.length_ge
    have h5 : 0 < nn * H := Nat.mul_pos hwin.1 h3
    omega
  obtain ⟨StartS, qf, r1, r2, r3, r4⟩ := h2 𝔪 𝔟 ((le_max_right _ _).trans h𝔪) l E m n Ωs P g N k
    hfm hE3 D.length (listSite l D) ((1 - δ / 2) * D.length) (fun _ => q) hk hwin.2.2.2
    measurable_const fun _ => hq
  refine ⟨StartS, qf, r1, r2, r3, fun ω hω => ?_⟩
  have h3 := r4 ω hω
  have h4 : (1 - δ / 2) * (D.length : ℝ) - δ / 2 * D.length = (1 - δ) * D.length := by ring
  rwa [h4] at h3

end Core

end Anderson2D.Stage
