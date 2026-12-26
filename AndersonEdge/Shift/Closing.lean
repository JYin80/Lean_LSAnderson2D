module

public import AndersonEdge.Shift.PointBound
public import AndersonEdge.Removal.Strip
public import AndersonEdge.Shift.ClockTools
public import AndersonEdge.Removal.Masked
public import AndersonEdge.Removal.CentralShift

/-!
# The completed law at the end of the clock

The final step of §65.3 and §66.3 in one statement, for a mesh `a` with `log(1/a)` and the shifted
energy at most `A κ`: the feedback argument with the aperture of the probes, the incident average
and Lemma 30 [lem:strip].
-/

@[expose] public section

open MeasureTheory
open scoped NNReal

noncomputable section

namespace AndersonEdge

open Anderson2D.Transmission Anderson2D.Variation

/-- The fields of the feedback inputs from the energy at the end of the clock, the apertures of the
probes, the incident average and the strip bounds. -/
private theorem closing_feedbackInputs {b q m n : ℕ} [NeZero b] [NeZero q] [NeZero m]
    {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) {s : TileScale} {A τ : ℝ} {t : Tile b q}
    {ν : Measure ℝ} (h : t.IsTileLaw s) (hp : s.p' = 0) (hν : IsProbabilityMeasure ν)
    (hR : ∀ᵐ y ∂ν, |y| ≤ s.R) (hA : 0 < A) (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hn : 1 ≤ n)
    {B₀ ε₀ ξ D K T S γ : ℝ} {i j : Site (b * m * q)} (hT : 0 ≤ T)
    (henergy : (tileRemoval χ s A τ t ν m n).energy T ≤ ε₀)
    (hprobes : ∀ F : Finset (Site (b * m * q)), F ⊆ {i, j} → ∀ x ∈ F,
      ∫ ω, scatAlpha (maskState s τ t (probeStr γ F) Finset.univ (fun _ => T) ω) x
        ∂fullLaw χ s A τ t ν m n ≤ ((b * m : ℕ) : ℝ) ^ (-1 : ℝ))
    (hinc : LocalIncident χ s A τ ξ (K ^ (-401 : ℝ)) (K ^ (401 : ℝ))
      (((b * m : ℕ) : ℝ) ^ (-D)) t n)
    (hs : StripBounds χ s A τ t ν m n B₀ T S γ i j) :
    FeedbackInputs χ s A τ t ν m n B₀ ε₀ ξ D K T S γ i j where
  energy c := by
    rw [contact_energy hχ h hp hν hR hA hτ hτ1 hn hT c]
    exact mul_le_mul_of_nonneg_left henergy (by positivity)
  probes := hprobes
  incident := hinc
  outer := hs.outer
  copies := hs.copies

/-- A larger radius gives a larger square of a tile. -/
private theorem closing_tileSquare_mono {b q r r' : ℕ} [NeZero b] [NeZero q] (h : r ≤ r') :
    tileSquare b q r ⊆ tileSquare b q r' := by
  intro i hi
  have : (r : ℤ) ≤ r' := by exact_mod_cast h
  exact ⟨hi.1.trans this, hi.2.trans this⟩

/-- `1000 B₀ (C_T κ + log (10 N²))` is at most `C_* κ` for `N ≤ 2 e^{C_N κ}`. -/
private theorem closing_pass_length {B₀ CT CN κ N : ℝ} (hB : 0 ≤ B₀) (hκ : 4 ≤ κ) (h1 : 1 ≤ N)
    (h2 : N ≤ 2 * Real.exp (CN * κ)) :
    1000 * B₀ * (CT * κ + Real.log (10 * N ^ 2)) ≤ 1000 * B₀ * (CT + 2 * CN + 1) * κ := by
  have h3 : Real.log (10 * N ^ 2) ≤ (2 * CN + 1) * κ := by
    have h4 := Real.log_le_log (by linarith) h2
    rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp] at h4
    have h5 : Real.log 10 ≤ 3 * Real.log 2 + 1 / 4 := by
      have h6 : Real.log 10 = Real.log 8 + Real.log (5 / 4) := by
        rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
      have h7 : Real.log 8 = 3 * Real.log 2 := by
        rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num
      have h8 : Real.log (5 / 4) ≤ 5 / 4 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
      linarith
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    push_cast
    nlinarith [Real.log_two_lt_d9]
  calc _ ≤ 1000 * B₀ * (CT * κ + (2 * CN + 1) * κ) := by gcongr
    _ = _ := by ring

/-- (65.4) [disp:last-scale:4] with `B₀ = 10⁶` for any pure tile law at the mesh `a` whose tile has
the properties of §§60, 61, 66.1 and whose energy at the end of the clock is at most `ε₀`. `ε₀`
precedes `C_T`, `C_N`, and the exponent `D₀` of the additive errors precedes the tile. -/
theorem closing {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) :
    ∃ ε₀ Cout : ℝ, 0 < ε₀ ∧ 0 < Cout ∧ ∀ CT CN ξ A : ℝ, 1 ≤ CT → 100 * (4 + CT) ≤ CN → 0 < ξ →
      1 ≤ A → ∃ D₀ K₀ : ℝ, ∀ D κ a u : ℝ, D₀ ≤ D → K₀ ≤ κ → 0 < a → a ≤ 1 →
      Real.log (1 / a) ≤ A * κ → |u| ≤ A * κ → ∀ (q : ℕ) [NeZero q] (s : TileScale)
      (C₀ Pe η : ℝ), q = ⌈1 / a⌉₊ → s.M = (a ^ 2)⁻¹ → s.E = meshEnergy a u → s.p' = 0 →
      s.rc ≤ 8 * q → s.R = κ ^ 3 * κ ^ (-C₀) → 13 ≤ C₀ → 4 * s.p ≤ κ ^ (-C₀) →
      Real.exp (-κ) ≤ s.p → 0 ≤ Pe → Pe ≤ 100 * κ ^ (9 / 10 : ℝ) → η ≤ 1 / 2 →
      let Cs := 1000 * 10 ^ 6 * (CT + 2 * CN + 1)
      let τ := Real.exp (-(Cs * κ))
      let m := lastTiles CN κ
      let N : ℝ := (100 * m : ℕ)
      ∀ t : Tile 100 q, IsGoodTile χ s (κ ^ (-C₀)) κ (CN + 1) Cs D ξ 1 Pe η t →
      (∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → (tileRemoval χ s (κ ^ (-C₀)) τ t
        (cutShift χ (κ ^ (-C₀)) s.p τ n s.R) m n).energy (CT * κ) ≤ ε₀) →
      ∃ n₀ : ℕ, ∀ (n : ℕ) (i j : Site (100 * m * q)), n₀ ≤ n →
      tilePos 100 q m i ∉ tileSquare 100 q (s.rc + 4 * q) →
      tilePos 100 q m j ∉ tileSquare 100 q (s.rc + 4 * q) → N / 20 ≤ unitDist i j →
      ∫ ω, ‖maskState s τ t (probeStr (N ^ (-2 : ℝ)) {i, j}) ∅ (fun _ => 0) ω i j‖ ^ (1 / 2 : ℝ)
          ∂fullLaw χ s (κ ^ (-C₀)) τ t (cutShift χ (κ ^ (-C₀)) s.p τ n s.R) m n ≤
        Cout * N ^ (-(10 ^ 6 + 1) : ℝ) := by
  obtain ⟨ε₀, Cout, hε, hCout, HF⟩ := feedback hχ (10 ^ 6) (by norm_num)
  refine ⟨ε₀, Cout, hε, hCout, fun CT CN ξ A hCT hCN hξ hA => ?_⟩
  have hCN5 : 500 ≤ CN := by linarith
  set Df : ℝ := 200 * 10 ^ 6 + 21 with hDf
  set Cs' : ℝ := 1000 * 10 ^ 6 * (CT + 2 * CN + 1) with hCs'
  obtain ⟨K₁, HF⟩ := HF CT CN Cs' ξ Df hCT hCN hξ (by rw [hDf]; norm_num)
  obtain ⟨L, K₂, hL, HS⟩ := strip_bounds hχ (10 ^ 6) CT CN (A + 1) (by norm_num) hCT hCN
    (by linarith)
  obtain ⟨K₃, HU⟩ := LayerScreen.unit_probes L CN (by linarith)
  obtain ⟨K₄, HA⟩ := aperture_unit hχ A CN hA (by linarith)
  set X : ℝ := 2 * 10 ^ 4 * (10 ^ 6 + 1) * (CN + 1) with hX
  refine ⟨max (Df * (CN + 1)) ((L + 1) * (CN + 1)),
    max (max K₁ K₂) (max (max K₃ K₄) (max X 4)), ?_⟩
  intro D κ a u hD hκ ha0 ha1 hla hu q _ s C₀ Pe η hq hM hE hp hrc hsR hC₀ hsm hpκ hPe hPe' hη
    Cs τ m N t ht hdec
  simp only [max_le_iff] at hκ hD
  obtain ⟨⟨hκ1, hκ2⟩, ⟨hκ3, hκ4⟩, hκX, hκ44⟩ := hκ
  have hκ0 : 0 < κ := by linarith
  have hκone : 1 ≤ κ := by linarith
  obtain ⟨hA0, hR4, -, hR3⟩ := cut_facts (by linarith : 2 ≤ κ) hC₀
  rw [← hsR] at hR4 hR3
  obtain ⟨hN1, hN2, hN3, -, -⟩ := last_side hCN5 hκone
  change Real.exp (CN * κ) ≤ N at hN1
  change N ≤ 2 * Real.exp (CN * κ) at hN2
  change N ≤ Real.exp ((CN + 1) * κ) at hN3
  have hNκ : Real.exp κ ≤ N := (Real.exp_le_exp.2 (by nlinarith)).trans hN1
  have hN80 : 100 ^ 4 ≤ N := by
    refine le_trans ?_ hN1
    have h1 : (100 : ℝ) ≤ Real.exp (100 * κ) := by linarith [Real.add_one_le_exp (100 * κ)]
    calc (100 : ℝ) ^ 4 ≤ Real.exp (100 * κ) ^ 4 := by gcongr
      _ = Real.exp (400 * κ) := by rw [← Real.exp_natCast_mul]; ring_nf
      _ ≤ _ := Real.exp_le_exp.2 (by nlinarith)
  have hN0 : 0 < N := by linarith
  have hNone : 1 ≤ N := by linarith
  have hlogN : Real.log N ≤ (CN + 1) * κ := by
    have := Real.log_le_log hN0 hN3
    rwa [Real.log_exp] at this
  have hτ1 : τ ≤ 1 := by
    have hCs0 : 0 < Cs := by positivity
    exact Real.exp_le_one_iff.2 (by nlinarith)
  have hτ0 : 0 < τ := Real.exp_pos _
  have hp0 : 0 < s.p := ht.law.p_pos
  -- sites per unit
  have hqN : (q : ℝ) ≤ N ^ (A + 1) := by
    have h1 : 1 / a ≤ Real.exp (A * κ) := by
      rw [← Real.log_le_iff_le_exp (by positivity)]; exact hla
    have h2 := Nat.ceil_lt_add_one (show 0 ≤ 1 / a by positivity)
    have h3 : (1 : ℝ) ≤ Real.exp (A * κ) := Real.one_le_exp (by positivity)
    have h4 : (2 : ℝ) ≤ Real.exp κ := by linarith [Real.add_one_le_exp κ]
    calc (q : ℝ) ≤ Real.exp (A * κ) * Real.exp κ := by rw [hq]; nlinarith
      _ = Real.exp κ ^ (A + 1) := by rw [← Real.exp_add, ← Real.exp_mul]; ring_nf
      _ ≤ _ := Real.rpow_le_rpow (Real.exp_pos _).le hNκ (by linarith)
  have hMN : s.M ≤ N ^ (2 * (A + 1)) := by
    have h1 : 1 / a ≤ q := by rw [hq]; exact Nat.le_ceil _
    calc s.M = (1 / a) ^ 2 := by rw [hM]; simp
      _ ≤ (q : ℝ) ^ 2 := by gcongr
      _ ≤ (N ^ (A + 1)) ^ 2 := by gcongr
      _ = _ := by rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le]; push_cast; ring_nf
  have hb : ((100 : ℕ) : ℝ) ≤ N ^ (1 / 4 : ℝ) := by
    calc ((100 : ℕ) : ℝ) = ((100 : ℝ) ^ (4 : ℕ)) ^ (1 / 4 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
      _ ≤ _ := Real.rpow_le_rpow (by positivity) hN80 (by norm_num)
  have hS1 : 1000 * 10 ^ 6 * (CT * κ + Real.log (10 * N ^ 2)) ≤ Cs * κ :=
    closing_pass_length (by norm_num) hκ44 hNone hN2
  obtain ⟨n₁, HF⟩ := HF κ hκ1 100 m q s (κ ^ (-C₀)) (Cs * κ) hN1 hN2 hb hsm hp hS1 le_rfl
  have hRA : 2 * 10 ^ 4 * (10 ^ 6 + 1) * Real.log N ≤ s.R / κ ^ (-C₀) := by
    refine le_trans ?_ hR3
    calc 2 * 10 ^ 4 * (10 ^ 6 + 1) * Real.log N
        ≤ 2 * 10 ^ 4 * (10 ^ 6 + 1) * ((CN + 1) * κ) := by gcongr
      _ = X * κ := by rw [hX]; ring
      _ ≤ κ * κ := by gcongr
      _ ≤ κ * κ * κ := le_mul_of_one_le_right (by positivity) hκone
      _ = κ ^ 3 := by ring
  have hRκ : s.R ≤ κ ^ 3 := by
    rw [hsR]
    exact mul_le_of_le_one_right (by positivity)
      (Real.rpow_le_one_of_one_le_of_nonpos hκone (by linarith))
  obtain ⟨n₂, HS⟩ := HS κ hκ2 100 m q s (κ ^ (-C₀)) (Cs * κ) hN1 hN2 hb hqN hMN hpκ hsm hp hRκ hRA
    (by positivity)
  obtain ⟨n₃, hdec⟩ := hdec
  refine ⟨max (max n₁ n₂) (max n₃ 1), fun n i j hn hi hj hij => ?_⟩
  simp only [max_le_iff] at hn
  obtain ⟨⟨hn1, hn2⟩, hn3, hn4⟩ := hn
  have hν := cutShift_isCentralShift hχ (A := κ ^ (-C₀)) (σ := s.p) (τ := τ) (R := s.R) (n := n)
    hp0 hsm hτ0 hτ1 hn4 hR4
  set ν := cutShift χ (κ ^ (-C₀)) s.p τ n s.R with hνdef
  have hexpN : ∀ y : ℝ, 0 ≤ y → y * (CN + 1) ≤ D → Real.exp (-(D * κ)) ≤ N ^ (-y) := by
    intro y hy hyD
    rw [Real.rpow_def_of_pos hN0]
    refine Real.exp_le_exp.2 ?_
    have h1 : y * Real.log N ≤ y * ((CN + 1) * κ) := mul_le_mul_of_nonneg_left hlogN hy
    have h2 : y * (CN + 1) * κ ≤ D * κ := mul_le_mul_of_nonneg_right hyD hκ0.le
    have h3 : Real.log N * -y = -(y * Real.log N) := by ring
    rw [h3]
    linarith only [h1, h2, mul_assoc y (CN + 1) κ]
  have hscreen := ht.screen ν hν m hN3
  have hδ : Real.exp (-(D * κ)) ≤ N ^ (-L) / 2 := by
    refine (hexpN (L + 1) (by linarith) hD.2).trans ?_
    rw [neg_add, Real.rpow_add hN0, Real.rpow_neg_one, div_eq_mul_inv]
    gcongr
    linarith
  have hunit := HU κ hκ3 q m s t ν 1 Pe η _ hN1 hN2 hPe hPe' hη hδ hscreen
  have hstrip := HS t ν n i j hn2 ht.law hν.prob hν.support hij hunit
  have hsub := closing_tileSquare_mono (b := 100) (q := q)
    (show s.rc ≤ s.rc + 4 * q by omega)
  have hprobes := HA κ a u hκ4 ha0 ha1 hla hu q m n s (κ ^ (-C₀)) τ t ν hq hM hE hrc hA0 hτ0.le hτ1
    ht.law hν.prob hν.support hN1 hN2 i j (by linarith) hi hj
  have hinc : LocalIncident χ s (κ ^ (-C₀)) τ ξ (κ ^ (-401 : ℝ)) (κ ^ (401 : ℝ)) (N ^ (-Df)) t n :=
    LocalIncident.mono hχ ht.law hA0 hτ0 hτ1 hξ
      (Real.rpow_le_rpow_of_exponent_le hκone (by norm_num))
      (Real.rpow_le_rpow_of_exponent_le hκone (by norm_num))
      (hexpN Df (by rw [hDf]; norm_num) hD.1) (ht.incident τ le_rfl hτ1 n hn4)
  exact HF t ν n i j hn1 ht.law hν.prob hν.support (fun h => hi (hsub h)) (fun h => hj (hsub h)) hij
    (closing_feedbackInputs hχ ht.law hp hν.prob hν.support hA0 hτ0 hτ1 hn4 (by positivity)
      (hdec n hn3) (fun F hF x hx => hprobes F hF x hx _ _) hinc hstrip)

end AndersonEdge
