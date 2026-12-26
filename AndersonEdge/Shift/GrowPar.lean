module

public import AndersonEdge.Packet.Forms
public import AndersonEdge.Removal.Start

/-!
# The parameters of the late law at growing shifted energy

The fixed constants of §66, the mesh range of §66.1, the frame of §45.1 [sub:packet-1] at
`M = a⁻²` and `E = 4 + a² (c_a - u)`, and the ranges of the sizes.
-/

@[expose] public section

noncomputable section

namespace AndersonEdge

open Packet

/-- The fixed constants of §66. -/
structure GrowPar where
  /-- The exponent of the mesh, `log(1/a) ≤ A u + 1`. -/
  A : ℝ
  /-- The exponent of the largest side. -/
  C : ℝ
  /-- The exponent of the residual fraction, `τ = e^{-C_τ u}`. -/
  Cs : ℝ
  /-- The exponent of the additive errors of the incident average and of the screen. -/
  D : ℝ
  /-- The factor `ξ` in the incident average. -/
  ξ : ℝ
  /-- The loss in the densities and in the screen. -/
  η : ℝ
  /-- The accuracy of the central map. -/
  a₀ : ℝ
  /-- The power of the chart. -/
  Bch : ℝ
  /-- The power in the size of the central map. -/
  CΘ : ℝ
  /-- The cutoff of the shifts, `A_* = u^{-C₀}`. -/
  C₀ : ℝ

namespace GrowPar

/-- The ranges of the constants; the loss is at most one quarter (§66.3). -/
structure Valid (c : GrowPar) : Prop where
  /-- The mesh exponent. -/
  A_ge : 2 * Real.pi + 1 ≤ c.A
  /-- The side exponent is at least one. -/
  C_ge : 1 ≤ c.C
  /-- The exponent of the residual fraction is positive. -/
  Cs_pos : 0 < c.Cs
  /-- The error exponent is positive. -/
  D_pos : 0 < c.D
  /-- The factor `ξ` is positive. -/
  ξ_pos : 0 < c.ξ
  /-- The loss is positive and at most one quarter. -/
  η_mem : 0 < c.η ∧ c.η ≤ 1 / 4
  /-- The accuracy is larger than one. -/
  a₀_gt : 1 < c.a₀
  /-- The chart power is positive. -/
  Bch_pos : 0 < c.Bch
  /-- The central shifts are at most `u^{-10}`. -/
  C₀_ge : 13 ≤ c.C₀

/-- The parameters of the late law at the mesh `a` and the shifted energy `u`. -/
def scale (c : GrowPar) (a u : ℝ) : TileScale := growTile a u c.η c.a₀ c.Bch c.CΘ c.C₀

/-- `A_* = u^{-C₀}`. -/
def cut (c : GrowPar) (u : ℝ) : ℝ := u ^ (-c.C₀)

/-- The mesh range of §66.1. -/
def Mesh (c : GrowPar) (a u : ℝ) : Prop :=
  0 < a ∧ 2 * Real.pi * u ≤ Real.log (1 / a) ∧ Real.log (1 / a) ≤ c.A * u + 1

/-- The tile `t` has the properties of §66.1. -/
def Good (c : GrowPar) (χ : ℝ → ℝ) (a u : ℝ) [NeZero ⌈1 / a⌉₊] (t : Tile 100 ⌈1 / a⌉₊) : Prop :=
  IsGoodTile χ (c.scale a u) (c.cut u) u c.C c.Cs c.D c.ξ 1 (100 * u ^ (9 / 10 : ℝ)) c.η t

end GrowPar

private theorem growPar_ev_small {α β c : ℝ} (hαβ : α < β) (hc : 0 < c) :
    ∀ᶠ u : ℝ in Filter.atTop, u ^ α ≤ c * u ^ β := by
  filter_upwards [(tendsto_rpow_atTop (show 0 < β - α by linarith)).eventually_ge_atTop (1 / c),
    Filter.eventually_gt_atTop 0] with u h1 h2
  have h3 : u ^ β = u ^ (β - α) * u ^ α := by rw [← Real.rpow_add h2]; ring_nf
  have h4 : 0 < u ^ α := Real.rpow_pos_of_pos h2 _
  rw [div_le_iff₀ hc] at h1
  rw [h3]
  nlinarith

private theorem growPar_ev_const {β : ℝ} (hβ : 0 < β) (C : ℝ) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ u : ℝ in Filter.atTop, C ≤ c * u ^ β := by
  filter_upwards [(tendsto_rpow_atTop hβ).eventually_ge_atTop (C / c)] with u h1
  rwa [div_le_iff₀' hc] at h1

private theorem growPar_ev_log {β c : ℝ} (hβ : 0 < β) (hc : 0 < c) :
    ∀ᶠ u : ℝ in Filter.atTop, Real.log u ≤ c * u ^ β := by
  filter_upwards [(isLittleO_log_rpow_atTop hβ).bound hc, Filter.eventually_ge_atTop 1]
    with u h1 h2
  rwa [Real.norm_of_nonneg (Real.log_nonneg h2),
    Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _)] at h1

/-- The frame of §45.1 [sub:packet-1] at the late law of §66.1: the size at `M = a⁻²` and
`d = 4 - E = a² (u - c_a) ≤ 0` is exactly `u`, the mesh is `a √u`, and the core radius `⌈8/a⌉` is
that of the packet. -/
theorem grow_frame {a u : ℝ} (ha : 0 < a) (hu : 0 < u)
    (h : 2 * Real.pi * u ≤ Real.log (1 / a)) :
    let M := (a ^ 2)⁻¹
    let d := 4 - meshEnergy a u
    edgeU M (4 - d) = u ∧ packH M d = a * Real.sqrt u ∧ d ≤ 0 ∧ Real.sqrt M = 1 / a ∧
      ⌈8 * Real.sqrt M⌉₊ = ⌈8 / a⌉₊ ∧ coreSide M = 2 * ⌈8 / a⌉₊ + 1 := by
  have hπ := Real.pi_gt_three
  have hl : 0 ≤ Real.log (1 / a) := le_trans (by positivity) h
  have hc : u ≤ Real.log (1 / a) / (2 * Real.pi) := by
    rw [le_div_iff₀ (by positivity)]; linarith
  have hE : meshEnergy a u = 4 + a ^ 2 * (Real.log (1 / a) / (2 * Real.pi) - u) := by
    unfold meshEnergy; rfl
  have hM : Real.sqrt ((a ^ 2)⁻¹) = 1 / a := by
    rw [Real.sqrt_inv, Real.sqrt_sq ha.le, one_div]
  have hsz : edgeU (a ^ 2)⁻¹ (4 - (4 - meshEnergy a u)) = u := by
    have h0 : 0 ≤ meshEnergy a u := by
      rw [hE]; nlinarith [mul_nonneg (sq_nonneg a) (sub_nonneg.2 hc)]
    have h1 : Real.log ((a ^ 2)⁻¹) = 2 * Real.log (1 / a) := by
      rw [one_div, Real.log_inv, Real.log_inv, Real.log_pow]; push_cast; ring
    rw [sub_sub_cancel, edgeU, abs_of_nonneg h0, h1, hE]
    field_simp
    ring
  intro M d
  refine ⟨hsz, ?_, ?_, hM, ?_, ?_⟩
  · change Real.sqrt (edgeU (a ^ 2)⁻¹ (4 - (4 - meshEnergy a u)) / (a ^ 2)⁻¹) = _
    rw [hsz, div_inv_eq_mul, mul_comm, Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha.le]
  · change 4 - meshEnergy a u ≤ 0
    rw [hE]; nlinarith [mul_nonneg (sq_nonneg a) (sub_nonneg.2 hc)]
  · change ⌈8 * Real.sqrt (a ^ 2)⁻¹⌉₊ = _
    rw [hM, mul_one_div]
  · change 2 * ⌈8 * Real.sqrt (a ^ 2)⁻¹⌉₊ + 1 = _
    rw [hM, mul_one_div]

/-- The mesh range of §66.1 gives `e^{6u} ≤ 1/a`. -/
private theorem growPar_inv_ge {a u : ℝ} (ha : 0 < a) (hu : 0 ≤ u)
    (h : 2 * Real.pi * u ≤ Real.log (1 / a)) : Real.exp (6 * u) ≤ 1 / a := by
  rw [← Real.le_log_iff_exp_le (by positivity)]
  nlinarith [Real.pi_gt_three]

/-- The regime of §66.1 for `2πu ≤ log(1/a) ≤ A u + 1`: `log M` lies between `u` and `(2A + 2) u`,
the distance of the energy from four is at most `d₀` and at most `(2A + 2) u/M`, the mesh `a √u` is
at most `u^{-21}`, and the fine regime of §44.2 holds at the precision `u²` for the power `B`. -/
theorem grow_regime (A d₀ B : ℝ) (hA : 2 * Real.pi + 1 ≤ A) (hd₀ : 0 < d₀) (hB : 0 ≤ B) :
    ∃ u₀ : ℝ, 1 ≤ u₀ ∧ ∀ a u : ℝ, u₀ ≤ u → 0 < a → 2 * Real.pi * u ≤ Real.log (1 / a) →
      Real.log (1 / a) ≤ A * u + 1 →
      let M := (a ^ 2)⁻¹
      let E := meshEnergy a u
      50 ≤ Real.sqrt M ∧ u ≤ M ∧ u ≤ Real.log M ∧ Real.log M ≤ (2 * A + 2) * u ∧ |4 - E| ≤ d₀ ∧
        |4 - E| * M ≤ (2 * A + 2) * u ∧ Real.sqrt (u / M) ≤ u ^ (-21 : ℝ) ∧
        (u ^ 2) ^ (1200000 * B) ≤ ⌊Real.sqrt M * (u ^ 2) ^ (-(24 * B))⌋₊ := by
  have hπ := Real.pi_gt_three
  have hπ4 := Real.pi_lt_four
  have hA7 : 7 ≤ A := by linarith
  have ev1 := growPar_ev_log one_pos
    (show (0 : ℝ) < 1 / (22 + 2 * (1200000 * B + 24 * B) + 2) by positivity)
  have ev2 := growPar_ev_const one_pos (50 : ℝ) one_pos
  have ev3 := growPar_ev_const one_pos ((A + 2) / d₀) one_pos
  obtain ⟨u₀, hu₀⟩ := Filter.eventually_atTop.1 ((ev1.and ev2).and ev3)
  refine ⟨max u₀ 1, le_max_right _ _, ?_⟩
  intro a u hu ha h1 h2
  obtain ⟨⟨e1, e2⟩, e3⟩ := hu₀ u ((le_max_left _ _).trans hu)
  have hu1 : 1 ≤ u := (le_max_right _ _).trans hu
  have hu0 : 0 < u := lt_of_lt_of_le one_pos hu1
  rw [Real.rpow_one] at e1 e2 e3
  intro M E
  obtain ⟨-, -, -, f4, -, -⟩ := grow_frame ha hu0 h1
  have hge := growPar_inv_ge ha hu0.le h1
  have hs : Real.sqrt M = 1 / a := f4
  have hinv : 0 < 1 / a := by positivity
  have hx : 6 * u + 1 ≤ 1 / a := (Real.add_one_le_exp _).trans hge
  have hM : M = (1 / a) ^ 2 := by change (a ^ 2)⁻¹ = _; rw [one_div, inv_pow]
  have hlM : Real.log M = 2 * Real.log (1 / a) := by rw [hM, Real.log_pow]; push_cast; ring
  have hM0 : 0 < M := by rw [hM]; positivity
  have hEd : (4 - E) * M = u - Real.log (1 / a) / (2 * Real.pi) := by
    change (4 - meshEnergy a u) * M = _
    rw [hM, meshEnergy]; field_simp; ring
  have hc1 : u ≤ Real.log (1 / a) / (2 * Real.pi) := by
    rw [le_div_iff₀ (by positivity)]; linarith
  have hc2 : Real.log (1 / a) / (2 * Real.pi) ≤ A * u + 1 :=
    (div_le_self (by nlinarith) (by linarith)).trans h2
  have hen : |4 - E| * M ≤ A * u + 1 := by
    rw [show |4 - E| * M = |(4 - E) * M| by rw [abs_mul, abs_of_pos hM0], hEd, abs_le]
    constructor <;> nlinarith
  have hq : ∀ r : ℝ, 0 ≤ r → r ≤ 22 + 2 * (1200000 * B + 24 * B) + 2 → u ^ r ≤ Real.exp u := by
    intro r hr0 hr
    rw [Real.rpow_def_of_pos hu0]
    refine Real.exp_le_exp.2 ?_
    have hK : 0 < 22 + 2 * (1200000 * B + 24 * B) + 2 := by positivity
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hK] at e1
    nlinarith [Real.log_nonneg hu1]
  have hexp : Real.exp u ≤ 1 / a := (Real.exp_le_exp.2 (by linarith)).trans hge
  refine ⟨by rw [hs]; linarith, by rw [hM]; nlinarith, by rw [hlM]; nlinarith,
    by rw [hlM]; linarith, ?_, by linarith, ?_, ?_⟩
  · have h5 : u ≤ M := by rw [hM]; nlinarith
    have h6 : u * u ≤ M := by rw [hM]; nlinarith
    have h7 : (A + 2) * u ≤ d₀ * M := by
      rw [div_le_iff₀ hd₀] at e3
      nlinarith
    by_contra h8
    push Not at h8
    nlinarith
  · have h5 := hq 22 (by norm_num) (by nlinarith)
    rw [Real.sqrt_div hu0.le, hs, div_div_eq_mul_div, div_one, show (-21 : ℝ) = 1 - 22 by norm_num,
      Real.rpow_sub hu0, Real.rpow_one, le_div_iff₀ (by positivity)]
    have h6 : Real.sqrt u ≤ u := Real.sqrt_le_iff.2 ⟨hu0.le, by nlinarith⟩
    have h7 : a * u ^ (22 : ℝ) ≤ 1 := by
      have := h5.trans hexp
      rw [le_div_iff₀ ha] at this; linarith
    have h8 : 0 < u ^ (22 : ℝ) := by positivity
    calc Real.sqrt u * a * u ^ (22 : ℝ) = Real.sqrt u * (a * u ^ (22 : ℝ)) := by ring
      _ ≤ u * 1 := by gcongr
      _ = u := mul_one u
  · have hB1 := hq (2 * (1200000 * B + 24 * B) + 2) (by positivity) (by linarith)
    have hpow : ∀ r : ℝ, (u ^ 2) ^ r = u ^ (2 * r) := fun r => by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hu0.le]; norm_num
    rw [hpow, hpow, hs]
    refine le_trans ?_ (Nat.sub_one_lt_floor _).le
    have h9 : u ^ (2 * (1200000 * B + 24 * B) + 2) =
        u ^ (2 * (1200000 * B)) * u ^ (2 * (24 * B)) * u ^ (2 : ℝ) := by
      rw [← Real.rpow_add hu0, ← Real.rpow_add hu0]; ring_nf
    have h10 : u ^ (2 * -(24 * B)) = (u ^ (2 * (24 * B)))⁻¹ := by
      rw [← Real.rpow_neg hu0.le]; ring_nf
    have h11 : 1 ≤ u ^ (2 * (1200000 * B)) := Real.one_le_rpow hu1 (by positivity)
    have h12 : 0 < u ^ (2 * (24 * B)) := by positivity
    have h13 : (2 : ℝ) ≤ u ^ (2 : ℝ) := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; push_cast; nlinarith
    rw [h10, ← div_eq_mul_inv, le_sub_iff_add_le, le_div_iff₀ h12]
    refine le_trans ?_ (hB1.trans hexp)
    rw [h9]
    have h14 : u ^ (2 * (1200000 * B)) + 1 ≤ u ^ (2 * (1200000 * B)) * u ^ (2 : ℝ) := by
      linarith [mul_le_mul_of_nonneg_left h13 (zero_le_one.trans h11)]
    calc _ ≤ (u ^ (2 * (1200000 * B)) * u ^ (2 : ℝ)) * u ^ (2 * (24 * B)) := by gcongr
      _ = _ := by ring

/-- The sizes of the late law of §66.1: the marked mass is at most one half, the density bound
`e^{ηP}` is above `e^{u^{0.85}}`, the strength is between `e^{-u}` and `u^{-C₀}/4`, and the central
shifts are at most `u^{-10}`. -/
theorem grow_sizes (η C₀ : ℝ) (hη : 0 < η) (hη' : η ≤ 1 / 4) (hC₀ : 13 ≤ C₀) :
    ∃ u₀ : ℝ, 1 ≤ u₀ ∧ ∀ a u a₀ Bch CΘ : ℝ, u₀ ≤ u →
      let s := growTile a u η a₀ Bch CΘ C₀
      0 < s.p ∧ s.p * s.Λ + s.p' * s.Λ' ≤ 1 / 2 ∧ Real.exp (u ^ (17 / 20 : ℝ)) ≤ s.Λ ∧
        4 * s.p ≤ u ^ (-C₀) ∧ Real.exp (-u) ≤ s.p ∧ 4 * u ^ (-C₀) ≤ s.R ∧
        s.R ≤ u ^ (-10 : ℝ) := by
  have ev1 := growPar_ev_small (show (17 / 20 : ℝ) < 9 / 10 by norm_num) hη
  have ev2 := growPar_ev_log (show (0 : ℝ) < 9 / 10 by norm_num)
    (show 0 < 1 / (C₀ + 1) by positivity)
  have ev3 := growPar_ev_small (show (9 / 10 : ℝ) < 1 by norm_num)
    (show (0 : ℝ) < 1 / 100 by norm_num)
  obtain ⟨u₀, hu₀⟩ := Filter.eventually_atTop.1
    ((ev1.and ev2).and (ev3.and (Filter.eventually_ge_atTop 4)))
  refine ⟨max u₀ 1, le_max_right _ _, ?_⟩
  intro a u a₀ Bch CΘ hu
  obtain ⟨⟨e1, e2⟩, e3, e4⟩ := hu₀ u ((le_max_left _ _).trans hu)
  have hu0 : 0 < u := by linarith
  have hu1 : 1 ≤ u := by linarith
  rw [Real.rpow_one] at e3
  intro s
  set P := u ^ (9 / 10 : ℝ) with hP
  have hP1 : 1 ≤ P := Real.one_le_rpow hu1 (by norm_num)
  have hA : 0 < u ^ (-C₀) := Real.rpow_pos_of_pos hu0 _
  have h2 : Real.exp (-1) ≤ 1 / 2 := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)])
  refine ⟨Real.exp_pos _, ?_, Real.exp_le_exp.2 e1, ?_, ?_, ?_, ?_⟩
  · change Real.exp (-(100 * P)) * Real.exp (η * P) + 0 * 1 ≤ 1 / 2
    rw [← Real.exp_add, zero_mul, add_zero]
    exact (Real.exp_le_exp.2 (by nlinarith)).trans h2
  · change 4 * Real.exp (-(100 * P)) ≤ _
    have h4 : (4 : ℝ) ≤ Real.exp (99 * P) := by linarith [Real.add_one_le_exp (99 * P)]
    have h5 : Real.exp (-P) ≤ u ^ (-C₀) := by
      rw [Real.rpow_def_of_pos hu0]
      refine Real.exp_le_exp.2 ?_
      rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)] at e2
      nlinarith [Real.log_nonneg hu1]
    calc 4 * Real.exp (-(100 * P)) ≤ Real.exp (99 * P) * Real.exp (-(100 * P)) := by gcongr
      _ = Real.exp (-P) := by rw [← Real.exp_add]; ring_nf
      _ ≤ _ := h5
  · exact Real.exp_le_exp.2 (by linarith)
  · change _ ≤ u ^ 3 * u ^ (-C₀)
    have : (4 : ℝ) ≤ u ^ 3 := by nlinarith [mul_pos hu0 hu0]
    gcongr
  · change u ^ 3 * u ^ (-C₀) ≤ _
    rw [← Real.rpow_natCast, ← Real.rpow_add hu0]
    exact Real.rpow_le_rpow_of_exponent_le hu1 (by push_cast; linarith)

end AndersonEdge
