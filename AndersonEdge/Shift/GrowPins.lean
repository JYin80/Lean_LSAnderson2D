module

public import AndersonEdge.Packet.Main
public import AndersonEdge.Shift.GrowPar
public import AndersonEdge.Well.Tile

/-!
# The tile with pins at growing shifted energy

The packet of §§45.1–45.4 at full variance with the charts of Proposition 23 [pr:chart] at precision
`u²`, §66.1: a law with pins at the size `u`, at every mesh `a` with `2πu ≤ log(1/a) ≤ A u + 1`.
-/

@[expose] public section

open MeasureTheory

noncomputable section

namespace AndersonEdge

open Packet Well

private theorem growPins_ev_small {α β c : ℝ} (hαβ : α < β) (hc : 0 < c) :
    ∀ᶠ u : ℝ in Filter.atTop, u ^ α ≤ c * u ^ β := by
  filter_upwards [(tendsto_rpow_atTop (show 0 < β - α by linarith)).eventually_ge_atTop (1 / c),
    Filter.eventually_gt_atTop 0] with u h1 h2
  have h3 : u ^ β = u ^ (β - α) * u ^ α := by rw [← Real.rpow_add h2]; ring_nf
  have h4 : 0 < u ^ α := Real.rpow_pos_of_pos h2 _
  rw [div_le_iff₀ hc] at h1
  rw [h3]
  nlinarith

private theorem growPins_ev_const {β : ℝ} (hβ : 0 < β) (C : ℝ) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ u : ℝ in Filter.atTop, C ≤ c * u ^ β := by
  filter_upwards [(tendsto_rpow_atTop hβ).eventually_ge_atTop (C / c)] with u h1
  rwa [div_le_iff₀' hc] at h1

private theorem growPins_ev_log {β c : ℝ} (hβ : 0 < β) (hc : 0 < c) :
    ∀ᶠ u : ℝ in Filter.atTop, Real.log u ≤ c * u ^ β := by
  filter_upwards [(isLittleO_log_rpow_atTop hβ).bound hc, Filter.eventually_ge_atTop 1]
    with u h1 h2
  rwa [Real.norm_of_nonneg (Real.log_nonneg h2),
    Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _)] at h1

private theorem growPins_dens_mono {α : Type*} [MeasurableSpace α] (μ : Measure α) {x y : ℝ}
    (h : x ≤ y) : ENNReal.ofReal x • μ ≤ ENNReal.ofReal y • μ := by
  refine Measure.le_iff.2 fun S _ => ?_
  simp only [smul_apply, smul_eq_mul]
  gcongr

/-- The properties of the tile with pins of §66.1 at the size `u`: a law with pins with accuracy
`e^{-a' u²}` outside probability `e^{-D' u}`, one pin in each cell of the core at the scale
`u^{-20}` in the mesh `a √u`, and for almost every field of the base law the form bounds and a
witness of (45.2) [eq:P42] at `d = 4 - E`, with residual `e^{-c u^{0.005}}`. The inverse variance
need not be a square of an integer. -/
structure IsGrowTile {q : ℕ} [NeZero q] (s : TileScale) (u D' a' Cn W c : ℝ) (p : PinTile 100 q) :
    Prop where
  /-- The properties of a law with pins. -/
  law : IsPinLaw s u (Real.exp (-(a' * u ^ 2))) (Real.exp (-(D' * u))) Cn W p
  /-- The centre is not a pin, and the pins are one in each cell of a partition of the core. -/
  net : tileCtr 100 q ∉ Set.range p.pos ∧ IsCellNet s.M (4 - s.E) (u ^ (-20 : ℝ))
    {z : Site (coreSide s.M) | coreAt 100 q z ∈ Set.range p.pos}
  /-- The bound of the field, the form bounds and the witness before the pins. -/
  witness : ∀ᵐ w ∂p.base, let V := coreField (coreSide s.M) w.2
    (∀ z, |V z| ≤ u ^ 2) ∧ FormOK (3 / 4) (u ^ 6 / 2) s.M (4 - s.E) V ∧
      ∃ ψ, IsWitness (Real.exp (-(c * u ^ (0.005 : ℝ)))) s.M (4 - s.E) V ψ

/-- The late law of §66.1 has the parameters of a pure tile law with charts at precision `u²`, for
every threshold `κ₀` and every bound `d₀` of the distance. -/
theorem grow_pinScale (A d₀ κ₀ η a₀ Bch CΘ C₀ : ℝ) (hA : 2 * Real.pi + 1 ≤ A) (hd₀ : 0 < d₀)
    (hη : 0 < η) (hη' : η ≤ 1 / 4) (hC₀ : 13 ≤ C₀) : ∃ u₀ : ℝ, ∀ a u : ℝ, u₀ ≤ u → 0 < a →
    2 * Real.pi * u ≤ Real.log (1 / a) → Real.log (1 / a) ≤ A * u + 1 →
      IsPinScale κ₀ (2 * A + 2) d₀ a₀ Bch CΘ C₀ u (4 - meshEnergy a u) ⌈1 / a⌉₊
        (growTile a u η a₀ Bch CΘ C₀) := by
  obtain ⟨u₁, hu₁, H2⟩ := grow_regime A d₀ 0 hA hd₀ le_rfl
  obtain ⟨u₂, -, H3⟩ := grow_sizes η C₀ hη hη' hC₀
  refine ⟨max κ₀ (max u₁ u₂), fun a u hu ha h1 h2 => ?_⟩
  simp only [max_le_iff] at hu
  obtain ⟨hu0, hu1, hu2⟩ := hu
  have hpos : 0 < u := by linarith
  obtain ⟨f1, -, -, f4, f5, -⟩ := grow_frame ha hpos h1
  obtain ⟨r50, -, -, r4, r5, r6, -, -⟩ := H2 a u hu1 ha h1 h2
  obtain ⟨s1, s2, s3, -, -, -, -⟩ := H3 a u a₀ Bch CΘ hu2
  have hπ := Real.pi_gt_three
  have hM : (growTile a u η a₀ Bch CΘ C₀).M = (a ^ 2)⁻¹ := rfl
  have hE : (growTile a u η a₀ Bch CΘ C₀).E = meshEnergy a u := rfl
  have hrc : (growTile a u η a₀ Bch CΘ C₀).rc = ⌈8 / a⌉₊ := rfl
  have hp' : (growTile a u η a₀ Bch CΘ C₀).p' = 0 := rfl
  rw [hp', zero_mul, add_zero] at s2
  refine
    { size := hu0
      edge := ?_
      mesh := ?_
      energy := ?_
      side := ?_
      core := ?_
      chart := ⟨rfl, rfl, rfl, rfl⟩
      shift := rfl
      mass := ⟨s1, s2, s3⟩
      pure := ⟨rfl, rfl, rfl⟩ }
  · rw [hM]; exact ⟨f1, r5⟩
  · rw [hM]
    refine ⟨?_, ?_, r4⟩
    · by_contra h
      have : Real.sqrt (a ^ 2)⁻¹ ≤ 1 := Real.sqrt_le_one.2 (not_lt.1 h)
      linarith
    · have hlog : 2 * Real.log (1 / a) = Real.log (a ^ 2)⁻¹ := by
        rw [one_div, Real.log_inv, Real.log_inv, Real.log_pow]; push_cast; ring
      have h3 : u ≤ Real.log (a ^ 2)⁻¹ := by nlinarith
      have h4 : 1 ≤ 2 * A + 2 := by linarith
      nlinarith [mul_le_mul_of_nonneg_right h4 (hpos.le.trans h3)]
  · rw [hM, hE]; exact r6
  · rw [hM, f4]
    exact ⟨Nat.le_ceil _, (Nat.ceil_lt_add_one (by positivity)).le⟩
  · rw [hrc, hM]; exact f5.symm

/-- The base law of the late tile of §66.1: the packet at `d = 4 - E ≤ 0`. The rate `c` of the
witness depends on the mesh exponent `A` only. -/
theorem grow_base (A : ℝ) (hA : 2 * Real.pi + 1 ≤ A) : ∃ c : ℝ, 0 < c ∧ ∀ Ct : ℝ, 0 < Ct →
    ∃ u₀ : ℝ, ∀ a u : ℝ, u₀ ≤ u → 0 < a → 2 * Real.pi * u ≤ Real.log (1 / a) →
      Real.log (1 / a) ≤ A * u + 1 →
      let M := (a ^ 2)⁻¹
      let d := 4 - meshEnergy a u
      HasBaseLaw M d u Ct fun V => (∀ z, |V z| ≤ u ^ 2) ∧ FormOK (3 / 4) (u ^ 6 / 2) M d V ∧
        ∃ ψ, IsWitness (Real.exp (-(c * u ^ (0.005 : ℝ)))) M d V ψ := by
  have hA0 : 0 < 2 * A + 2 := by linarith [Real.pi_pos]
  obtain ⟨d₀, c, C, hd₀, hc, hC, H⟩ := packet_law' (2 * A + 2) hA0
  refine ⟨c, hc, fun Ct hCt => ?_⟩
  obtain ⟨u₁, H⟩ := H Ct hCt
  obtain ⟨u₂, hu₂, H2⟩ := grow_regime A d₀ 0 hA hd₀ le_rfl
  obtain ⟨u₃, hev⟩ := Filter.eventually_atTop.1
    (((growPins_ev_const (show (0 : ℝ) < 0.82 by norm_num) C
      (show (0 : ℝ) < 1 / 4 by norm_num)).and
    (growPins_ev_small (show (0.816 : ℝ) < 0.82 by norm_num)
      (show 0 < 1 / (4 * C) by positivity))).and
    ((growPins_ev_small (show (0.8 : ℝ) < 0.82 by norm_num)
      (show 0 < 1 / (4 * C) by positivity)).and
    ((growPins_ev_log (show (0 : ℝ) < 0.05 by norm_num) (show (0 : ℝ) < 1 / 2 by norm_num)).and
    (growPins_ev_small (show (0.005 : ℝ) < 0.05 by norm_num)
      (show (0 : ℝ) < 1 / 2 by norm_num)))))
  refine ⟨max u₁ (max u₂ u₃), fun a u hu ha h1 h2 => ?_⟩
  simp only [max_le_iff] at hu
  obtain ⟨hu1, hu2, hu3⟩ := hu
  have hu0 : 0 < u := by linarith
  obtain ⟨f1, -⟩ := grow_frame ha hu0 h1
  obtain ⟨r50, -, -, r4, r5, -⟩ := H2 a u hu2 ha h1 h2
  have r1 : 1 ≤ (a ^ 2)⁻¹ := by
    by_contra h
    have : Real.sqrt (a ^ 2)⁻¹ ≤ 1 := Real.sqrt_le_one.2 (not_le.1 h).le
    linarith
  obtain ⟨⟨e1, e2⟩, e3, e4, e5⟩ := hev u hu3
  intro M d mask hmask Υ _ π _ T _ test t1 t2 t3 t4
  have hf : edgeU M (4 - d) = u := f1
  obtain ⟨β, b1, b2, b3⟩ := H M d r1 r5 (by rw [hf]; exact hu1) (by rw [hf]; exact r4)
    mask (by rw [hf]; exact hmask) Υ π T test (by rw [hf]; exact t1) t2 t3
    (by rw [hf]; exact t4)
  rw [hf] at b2
  simp only [hf] at b3
  refine ⟨β, b1, b2.trans (growPins_dens_mono _ (Real.exp_le_exp.2 ?_)), b3⟩
  have g1 : u ^ (0.75 : ℝ) * (Real.log u + u ^ (0.005 : ℝ)) ≤ u ^ (0.8 : ℝ) := by
    have : u ^ (0.8 : ℝ) = u ^ (0.75 : ℝ) * u ^ (0.05 : ℝ) := by
      rw [← Real.rpow_add hu0]; norm_num
    rw [this]; gcongr; linarith
  rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)] at e2 e3
  have g2 := mul_le_mul_of_nonneg_left g1 hC.le
  nlinarith

/-- The tile with pins of §66.1. The mesh exponent `A` comes first and fixes the rate `c`; then the
accuracies `a₀` of the centre and `a'` of the pins, the chart power `Bch`, the powers `CΘ`, `C₀`,
`W`, the loss `η` and the exceptional exponent `D'`, then the threshold; `a`, `u` and the tile come
last. -/
theorem grow_pins_exist (A : ℝ) (hA : 2 * Real.pi + 1 ≤ A) : ∃ c : ℝ, 0 < c ∧ ∀ a₀ a' : ℝ,
    1 < a₀ → 1 < a' → ∃ B₁ : ℝ, 0 < B₁ ∧ ∀ Bch : ℝ, B₁ ≤ Bch → ∃ Cm : ℝ, 13 ≤ Cm ∧
    ∀ CΘ C₀ W : ℝ, Cm ≤ CΘ → Cm ≤ C₀ → Cm ≤ W → ∀ η D' : ℝ, 0 < η → η ≤ 1 / 4 →
    ∃ u₀ : ℝ, ∀ (a u : ℝ) [NeZero ⌈1 / a⌉₊], u₀ ≤ u → 0 < a →
      2 * Real.pi * u ≤ Real.log (1 / a) → Real.log (1 / a) ≤ A * u + 1 →
      ∃ p : PinTile 100 ⌈1 / a⌉₊, IsGrowTile (growTile a u η a₀ Bch CΘ C₀) u D' a' 42 W c p := by
  obtain ⟨d₀, hd₀, H⟩ := pins_of_base
  obtain ⟨c, hc, H2⟩ := grow_base A hA
  refine ⟨c, hc, fun a₀ a' ha₀ ha' => ?_⟩
  obtain ⟨B₁, hB₁, H⟩ := H a₀ a' ha₀ ha'
  refine ⟨B₁, hB₁, fun Bch hB => ?_⟩
  obtain ⟨Cm, hCm, H⟩ := H Bch hB
  refine ⟨Cm, hCm, fun CΘ C₀ W hΘ hC hW η D' hη hη' => ?_⟩
  obtain ⟨Ct, κ₀, hCt, H⟩ := H CΘ C₀ W hΘ hC hW (2 * A + 2) D' (by linarith [Real.pi_pos])
  obtain ⟨u₁, H1⟩ := grow_pinScale A d₀ κ₀ η a₀ Bch CΘ C₀ hA hd₀ hη hη' (hCm.trans hC)
  obtain ⟨u₂, H2⟩ := H2 Ct hCt
  refine ⟨max u₁ u₂, fun a u _ hu ha h1 h2 => ?_⟩
  obtain ⟨p, p1, p2, p3, p4⟩ := H u _ ⌈1 / a⌉₊ (growTile a u η a₀ Bch CΘ C₀) _
    (H1 a u ((le_max_left _ _).trans hu) ha h1 h2) (H2 a u ((le_max_right _ _).trans hu) ha h1 h2)
  exact ⟨p, { law := p1, net := ⟨p2, p3⟩, witness := p4 }⟩

end AndersonEdge
