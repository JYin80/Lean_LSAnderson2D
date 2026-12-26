module

public import AndersonEdge.Shift.GrowPins
public import AndersonEdge.Well.Column
public import AndersonEdge.Well.Incident

/-!
# The incident average at growing shifted energy

The column relation (47.3) [eq:P53] and the incident average (47.1) [eq:P51] for the tile with pins
of §66.1, whose marks have mass and strength `e^{-100 u^{0.9}}`.
-/

@[expose] public section

open MeasureTheory

noncomputable section

namespace AndersonEdge

open Well Anderson2D.Transmission

/-- The core of side `coreSide M` sits one-to-one in the tile about its centre when `√M ≤ q`. -/
private theorem growIncident_coreAt {q : ℕ} [NeZero q] {M : ℝ} (hq : Real.sqrt M ≤ q) :
    Function.Injective (coreAt 100 q (n := Packet.coreSide M)) ∧
      coreAt 100 q (0 : Site (Packet.coreSide M)) = tileCtr 100 q := by
  have hq1 : 1 ≤ q := NeZero.one_le
  have hr : ⌈8 * Real.sqrt M⌉₊ ≤ 8 * q := Nat.ceil_le.2 (by push_cast; linarith)
  have h := coreAt_spec (b := 100) (q := q) (r := ⌈8 * Real.sqrt M⌉₊) (by omega) (by omega)
  exact ⟨h.1, h.2.2.1⟩

/-- A lower power of `u` is below every positive multiple of a higher one, for large `u`. -/
private theorem growIncident_ev_small {α β c : ℝ} (hαβ : α < β) (hc : 0 < c) :
    ∀ᶠ u : ℝ in Filter.atTop, u ^ α ≤ c * u ^ β := by
  filter_upwards [(tendsto_rpow_atTop (show 0 < β - α by linarith)).eventually_ge_atTop (1 / c),
    Filter.eventually_gt_atTop 0] with u h1 h2
  have h3 : u ^ β = u ^ (β - α) * u ^ α := by rw [← Real.rpow_add h2]; ring_nf
  have h4 : 0 < u ^ α := Real.rpow_pos_of_pos h2 _
  rw [div_le_iff₀ hc] at h1
  rw [h3]
  nlinarith

/-- An exponential of a small power beats every power. -/
private theorem growIncident_ev_exp {β c : ℝ} (hβ : 0 < β) (hc : 0 < c) (r : ℝ) :
    ∀ᶠ u : ℝ in Filter.atTop, u ^ r * Real.exp (-(c * u ^ β)) ≤ 1 := by
  filter_upwards [(isLittleO_log_rpow_atTop hβ).bound (show 0 < c / (|r| + 1) by positivity),
    Filter.eventually_ge_atTop 1] with u h1 h2
  rw [Real.norm_of_nonneg (Real.log_nonneg h2),
    Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _)] at h1
  have h0 : 0 < u := by linarith
  rw [Real.rpow_def_of_pos h0, ← Real.exp_add]
  refine Real.exp_le_one_iff.2 ?_
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at h1
  nlinarith [Real.log_nonneg h2, le_abs_self r]

/-- (47.3) [eq:P53] on the tile with pins of §66.1, for almost every field of the base law: the
error on the core is below `e^{-D₁ u}` for every fixed `D₁`, and `‖c‖₁` is below the amplitude
`u^{-W}` for every fixed `W`. The power `C'` depends on `A`, the rate `c` and `Cn` only. -/
theorem grow_column (A c Cn : ℝ) (hA : 2 * Real.pi + 1 ≤ A) (hc : 0 < c) : ∃ C' : ℝ, 0 < C' ∧
    ∀ D₁ W η a₀ Bch CΘ C₀ D' a' : ℝ, ∃ u₀ : ℝ, ∀ (a u : ℝ) [NeZero ⌈1 / a⌉₊], u₀ ≤ u → 0 < a →
      2 * Real.pi * u ≤ Real.log (1 / a) → Real.log (1 / a) ≤ A * u + 1 →
    ∀ p : PinTile 100 ⌈1 / a⌉₊,
      let s := growTile a u η a₀ Bch CΘ C₀
      IsGrowTile s u D' a' Cn W c p → ∀ᵐ w ∂p.base, PinColumn s.M s.E p.pos
        (tileCtr 100 ⌈1 / a⌉₊) (tileSquare 100 ⌈1 / a⌉₊ s.rc) (u ^ C') p.amp
        (Real.exp (-(D₁ * u))) w.2 := by
  classical
  have hπ := Real.pi_gt_three
  obtain ⟨d₀, c₀, hd₀, hc₀, H⟩ := Incident.column_fine (2 * A + 2) (by linarith)
  obtain ⟨C', u₁, hC', H⟩ := H Cn
  refine ⟨C', hC', fun D₁ W η a₀ Bch CΘ C₀ D' a' => ?_⟩
  obtain ⟨u₂, -, H2⟩ := grow_regime A d₀ 0 hA hd₀ le_rfl
  obtain ⟨u₃, hev⟩ := Filter.eventually_atTop.1
    (((growIncident_ev_exp (show (0 : ℝ) < 0.005 by norm_num) hc C').and
      (growIncident_ev_exp (show (0 : ℝ) < 0.005 by norm_num) hc (C' + W))).and
    ((growIncident_ev_small (show (1 : ℝ) < 19.5 by norm_num)
      (div_pos hc₀ (by linarith [abs_nonneg D₁] : 0 < |D₁| + A + 2 + C'))).and
      (Filter.eventually_ge_atTop 2)))
  refine ⟨max u₁ (max u₂ u₃), ?_⟩
  intro a u _ hu ha h1 h2 p s hp
  simp only [max_le_iff] at hu
  obtain ⟨hu1, hu2, hu3⟩ := hu
  obtain ⟨⟨e1, e2⟩, e3, e4⟩ := hev u hu3
  have hpos : 0 < u := by linarith
  have hM : s.M = (a ^ 2)⁻¹ := rfl
  have hE : s.E = meshEnergy a u := rfl
  have hR : s.rc = ⌈8 / a⌉₊ := rfl
  obtain ⟨f1, f2, -, f4, f5, -⟩ := grow_frame ha hpos h1
  obtain ⟨-, r2, -, r4, r5, -, r7, -⟩ := H2 a u hu2 ha h1 h2
  rw [← hM, ← hE] at f1 f2
  rw [← hM] at f4 f5 r2 r4 r7
  rw [← hE] at r5
  have hrc : s.rc = ⌈8 * Real.sqrt s.M⌉₊ := by rw [hR, f5]
  have hq : Real.sqrt s.M ≤ ⌈1 / a⌉₊ := by rw [f4]; exact Nat.le_ceil _
  have hM1 : 1 ≤ s.M := by linarith
  obtain ⟨i1, i2⟩ := growIncident_coreAt hq
  set Q : Finset (Site (Packet.coreSide s.M)) :=
    Finset.univ.filter fun z => coreAt 100 ⌈1 / a⌉₊ z ∈ Set.range p.pos with hQd
  have hQ : {z | z ∈ Q} = {z | coreAt 100 ⌈1 / a⌉₊ z ∈ Set.range p.pos} := by
    ext z; simp [Q]
  have hcard : (Q.card : ℝ) ≤ u ^ Cn := by
    refine le_trans ?_ hp.law.card_le
    have h8 : (Q.image (coreAt 100 ⌈1 / a⌉₊)).card ≤ (Finset.univ.image p.pos).card := by
      refine Finset.card_le_card fun y hy => ?_
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hy
      obtain ⟨j, hj⟩ := (Finset.mem_filter.1 hz).2
      exact Finset.mem_image.2 ⟨j, Finset.mem_univ _, hj⟩
    rw [Finset.card_image_of_injective _ i1] at h8
    exact_mod_cast h8.trans Finset.card_image_le
  have hε : Real.exp (-(c * u ^ (0.005 : ℝ))) ≤ u ^ (-C') := by
    rw [Real.rpow_neg hpos.le, ← one_div, le_div_iff₀ (Real.rpow_pos_of_pos hpos _), mul_comm]
    exact e1
  have hpH : Packet.packH s.M (4 - s.E) ≤ u ^ (-20 : ℝ) := by
    have h3 : Packet.packH s.M (4 - s.E) = Real.sqrt (u / s.M) := by
      unfold Packet.packH; rw [f1]
    rw [h3]
    exact r7.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num))
  have hH := H s.M (4 - s.E) (Real.exp (-(c * u ^ (0.005 : ℝ)))) hM1 r5 (by rw [f1]; exact hu1)
  rw [f1] at hH
  have hH := hH r4 (Real.exp_pos _) hε Q hcard
    (fun h0 => hp.net.1 (i2 ▸ (Finset.mem_filter.1 h0).2)) hpH
    (by rw [hQ]; exact hp.net.2.isPinNet)
  refine hp.witness.mono fun w hw => ?_
  obtain ⟨-, w1, ψ, w2⟩ := hw
  obtain ⟨g1, g2⟩ := witness_dual (Real.exp_pos _).le (by rw [f1]; exact w1) w2
  rw [f1] at g1
  obtain ⟨w₀, c', e, a1, a2, a3, a4, a5, a6, -, -, a9⟩ := hH _ ψ g1 g2
  rw [hrc]
  have hδ : u ^ C' * Real.exp (-(c * u ^ (0.005 : ℝ))) ≤ p.amp := by
    rw [hp.law.amp_eq, Real.rpow_neg hpos.le, ← one_div,
      le_div_iff₀ (Real.rpow_pos_of_pos hpos _)]
    rw [Real.rpow_add hpos] at e2
    linarith
  have hsu : 1 ≤ Real.sqrt u := Real.one_le_sqrt.2 (by linarith)
  have hE1 : C' * (Packet.packH s.M (4 - s.E))⁻¹ * Real.exp (-(c₀ * u ^ (19.5 : ℝ))) *
      Real.exp (-(c * u ^ (0.005 : ℝ))) ≤ Real.exp (-(D₁ * u)) := by
    have k1 : (Packet.packH s.M (4 - s.E))⁻¹ ≤ Real.exp (A * u + 1) := by
      have h3 : 1 / a ≤ Real.exp (A * u + 1) :=
        (Real.log_le_iff_le_exp (by positivity)).1 h2
      rw [f2]
      refine le_trans ?_ h3
      rw [one_div]
      exact inv_anti₀ ha (by nlinarith)
    have k2 : C' ≤ Real.exp (C' * u) := by
      nlinarith [Real.add_one_le_exp (C' * u)]
    have k3 : Real.exp (-(c * u ^ (0.005 : ℝ))) ≤ 1 := Real.exp_le_one_iff.2 (by
      have : 0 ≤ u ^ (0.005 : ℝ) := by positivity
      nlinarith)
    rw [Real.rpow_one, div_mul_eq_mul_div, le_div_iff₀ (by linarith [abs_nonneg D₁])] at e3
    have k0 : 0 ≤ (Packet.packH s.M (4 - s.E))⁻¹ := inv_nonneg.2 (Real.sqrt_nonneg _)
    calc _ ≤ Real.exp (C' * u) * Real.exp (A * u + 1) * Real.exp (-(c₀ * u ^ (19.5 : ℝ))) * 1 := by
          gcongr
      _ = Real.exp (C' * u + (A * u + 1) + -(c₀ * u ^ (19.5 : ℝ))) := by
          rw [mul_one, ← Real.exp_add, ← Real.exp_add]
      _ ≤ _ := Real.exp_le_exp.2 (by nlinarith [neg_abs_le D₁, le_abs_self D₁])
  exact pinColumn_of_core hM1 hq (by rw [f1]; exact hpos) (by rw [f1]; linarith)
    (fun z => rfl) a1 a2 a3 a4 (fun z hz => a5 z fun h0 => hz (Finset.mem_filter.1 h0).2)
    (a6.trans hδ) (a9.trans hE1)

/-- The incident average of §66.1 for every tile with pins, every residual fraction and every number
of pieces: factor `u^{-600}`, threshold `u^{604}` and error `e^{-Du}`. The exponent `D` is
prescribed; the exceptional exponent `D'` and the accuracy `a'` follow it, the power `W` of the pins
comes after all other powers, the threshold last. -/
theorem grow_incident {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) (A c D : ℝ)
    (hA : 2 * Real.pi + 1 ≤ A) (hc : 0 < c) (hD : 0 < D) :
    ∃ D₂ a₂ : ℝ, ∀ D' a' : ℝ, D₂ ≤ D' → a₂ ≤ a' → ∀ ξ η a₀ Bch CΘ C₀ : ℝ, 0 < ξ → 0 < C₀ →
    ∃ W₀ : ℝ, ∀ W : ℝ, W₀ ≤ W → ∃ u₀ : ℝ, ∀ (a u : ℝ) [NeZero ⌈1 / a⌉₊], u₀ ≤ u → 0 < a →
      2 * Real.pi * u ≤ Real.log (1 / a) → Real.log (1 / a) ≤ A * u + 1 →
    ∀ p : PinTile 100 ⌈1 / a⌉₊,
      let s := growTile a u η a₀ Bch CΘ C₀
      IsGrowTile s u D' a' 42 W c p → ∀ τ : ℝ, 0 < τ → τ ≤ 1 → ∀ n : ℕ, 1 ≤ n →
        LocalIncident χ s (u ^ (-C₀)) τ ξ (u ^ (-600 : ℝ)) (u ^ (604 : ℝ)) (Real.exp (-(D * u)))
          p.toTile n := by
  have hπ := Real.pi_gt_three
  obtain ⟨D₂, D₁, a₂, -, -, ha₂, HI⟩ :=
    incident_of_pins hχ (2 * A + 2) D 100 (by linarith) hD (by norm_num)
  obtain ⟨C', -, HC⟩ := grow_column A c 42 hA hc
  refine ⟨D₂, a₂, fun D' a' hD' ha' ξ η a₀ Bch CΘ C₀ hξ hC₀ => ?_⟩
  obtain ⟨W₀, HI⟩ := HI 42 C' C₀ ξ hC₀ hξ
  refine ⟨W₀, fun W hW => ?_⟩
  obtain ⟨κ₀, HI⟩ := HI W hW
  obtain ⟨u₁, HC⟩ := HC D₁ W η a₀ Bch CΘ C₀ D' a'
  obtain ⟨u₂, hu₂, H2⟩ := grow_regime A 1 0 hA one_pos le_rfl
  refine ⟨max κ₀ (max u₁ u₂), ?_⟩
  intro a u _ hu ha h1 h2 p s hp τ hτ hτ1 n hn
  simp only [max_le_iff] at hu
  obtain ⟨hu0, hu1, hu2'⟩ := hu
  have hpos : 0 < u := by linarith
  have hu1' : 1 ≤ u := by linarith
  have hM : s.M = (a ^ 2)⁻¹ := rfl
  have hR : s.rc = ⌈8 / a⌉₊ := rfl
  have hP : s.p = Real.exp (-(100 * u ^ (9 / 10 : ℝ))) := rfl
  obtain ⟨-, -, -, -, f5, -⟩ := grow_frame ha hpos h1
  obtain ⟨r1, r2, -, r4, -⟩ := H2 a u hu2' ha h1 h2
  rw [← hM] at f5 r1 r2 r4
  have hrc : s.rc = ⌈8 * Real.sqrt s.M⌉₊ := by rw [hR, f5]
  refine HI u hu0 100 ⌈1 / a⌉₊ s p ?_ ?_ r4 ?_ ?_ ?_ τ hτ hτ1 n hn
  · rw [hP]
    norm_num
  · linarith
  · rw [hrc]
    have h3 := (Nat.ceil_lt_add_one (by positivity : 0 ≤ 8 * Real.sqrt s.M)).le
    linarith
  · refine hp.law.mono (Real.exp_le_exp.2 (neg_le_neg ?_)) (Real.exp_le_exp.2 (neg_le_neg ?_))
    · nlinarith [mul_le_mul_of_nonneg_right ha' (by positivity : (0 : ℝ) ≤ u ^ 2),
        mul_le_mul_of_nonneg_left (by nlinarith : u ≤ u ^ 2) ha₂.le]
    · exact mul_le_mul_of_nonneg_right hD' hpos.le
  · rw [show p.base {w | ¬ PinColumn s.M s.E p.pos (tileCtr 100 ⌈1 / a⌉₊)
      (tileSquare 100 ⌈1 / a⌉₊ s.rc) (u ^ C') p.amp (Real.exp (-(D₁ * u))) w.2} = 0 from
      ae_iff.1 (HC a u hu1 ha h1 h2 p hp)]
    exact zero_le

end AndersonEdge
