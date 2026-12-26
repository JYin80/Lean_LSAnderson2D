module

public import AndersonEdge.Shift.NearTile
public import AndersonEdge.Shift.Side

/-!
# Tools for the end of the clock

The side `N = 100 ⌈e^{C_N κ}/100⌉` of §65.2 [ss:last-scale:2], the sizes of the cutoff `κ^{-C₀}`,
the mesh of §64 [recursion], the monotonicity of the properties of a tile in the additive exponent,
and the four time bounds of Proposition 29 [pr:decay] from the bounds at time zero.
-/

@[expose] public section

open MeasureTheory

noncomputable section

namespace AndersonEdge

open Anderson2D.Transmission Anderson2D.Variation

/-- The number of tiles on the side `N = 100 ⌈e^{C_N κ}/100⌉` (§65.2, §66.1). -/
def lastTiles (CN κ : ℝ) : ℕ := ⌈Real.exp (CN * κ) / 100⌉₊

/-- The side is positive. -/
instance lastTiles_neZero (CN κ : ℝ) : NeZero (lastTiles CN κ) :=
  ⟨(Nat.ceil_pos.2 (div_pos (Real.exp_pos _) (by norm_num))).ne'⟩

/-- The side `N = 100 ⌈e^{Cκ}/100⌉` for every `C`: it is at least `e^{Cκ}` and at least `100`, and
at most `2 e^{Cκ}` once `Cκ ≥ 100` (§65.2). -/
theorem lastTiles_size (C κ : ℝ) :
    Real.exp (C * κ) ≤ ((100 * lastTiles C κ : ℕ) : ℝ) ∧ 100 ≤ 100 * lastTiles C κ ∧
      (100 ≤ C * κ → ((100 * lastTiles C κ : ℕ) : ℝ) ≤ 2 * Real.exp (C * κ)) := by
  have h1 : Real.exp (C * κ) / 100 ≤ (lastTiles C κ : ℝ) := Nat.le_ceil _
  have h2 : (lastTiles C κ : ℝ) < Real.exp (C * κ) / 100 + 1 :=
    Nat.ceil_lt_add_one (div_nonneg (Real.exp_pos _).le (by norm_num))
  have h3 : 0 < lastTiles C κ := Nat.pos_of_neZero _
  refine ⟨by push_cast; linarith, by omega, fun h => ?_⟩
  have h4 := Real.add_one_le_exp (C * κ)
  push_cast
  linarith

/-- The side `N` is between `e^{C_N κ}` and `2 e^{C_N κ}`, at most `e^{(C_N + 1) κ}`, at least the
side `W(κ)` of the start bounds and at least the side `⌈e^κ⌉` of their boxes (§65.2). -/
theorem last_side {CN κ : ℝ} (h : 500 ≤ CN) (hκ : 1 ≤ κ) :
    Real.exp (CN * κ) ≤ (100 * lastTiles CN κ : ℕ) ∧
      ((100 * lastTiles CN κ : ℕ) : ℝ) ≤ 2 * Real.exp (CN * κ) ∧
      ((100 * lastTiles CN κ : ℕ) : ℝ) ≤ Real.exp ((CN + 1) * κ) ∧
      recTiles κ ≤ lastTiles CN κ ∧ ⌈Real.exp κ⌉₊ ≤ 100 * lastTiles CN κ := by
  obtain ⟨h1, -, h2⟩ := lastTiles_size CN κ
  have h100 : 100 ≤ CN * κ := by nlinarith
  refine ⟨h1, h2 h100, (h2 h100).trans ?_, ?_, ?_⟩
  · rw [add_mul, Real.exp_add, one_mul, mul_comm]
    have : (2 : ℝ) ≤ Real.exp κ := by linarith [Real.add_one_le_exp κ]
    gcongr
  · unfold recTiles lastTiles
    refine Nat.ceil_mono ?_
    have : κ ^ (91 / 100 : ℝ) ≤ CN * κ := by
      calc κ ^ (91 / 100 : ℝ) ≤ κ ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hκ (by norm_num)
        _ = 1 * κ := by rw [Real.rpow_one, one_mul]
        _ ≤ _ := by gcongr; linarith
    gcongr
  · refine Nat.ceil_le.2 (le_trans ?_ h1)
    exact Real.exp_le_exp.2 (by nlinarith)

/-- The cutoff `A_* = κ^{-C₀}` and the range `κ³ A_*` of the central shifts for `C₀ ≥ 13`: the range
is at most `κ^{-10}` (§65.2). -/
theorem cut_facts {κ C₀ : ℝ} (hκ : 2 ≤ κ) (hC : 13 ≤ C₀) :
    0 < κ ^ (-C₀) ∧ 4 * κ ^ (-C₀) ≤ κ ^ 3 * κ ^ (-C₀) ∧ κ ^ 3 * κ ^ (-C₀) ≤ κ ^ (-10 : ℝ) ∧
      κ ^ 3 ≤ κ ^ 3 * κ ^ (-C₀) / κ ^ (-C₀) := by
  have h0 : 0 < κ := by linarith
  have hA : 0 < κ ^ (-C₀) := Real.rpow_pos_of_pos h0 _
  refine ⟨hA, ?_, ?_, ?_⟩
  · have : (4 : ℝ) ≤ κ ^ 3 := by
      calc (4 : ℝ) ≤ 2 ^ 3 := by norm_num
        _ ≤ _ := by gcongr
    gcongr
  · rw [← Real.rpow_natCast κ 3, ← Real.rpow_add h0]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by push_cast; linarith)
  · rw [mul_div_assoc, div_self hA.ne', mul_one]

/-- The strength `e^{-u^{0.9}}` is below every power of `u` for large `u` (§60, §66.1). -/
theorem strength_small (C₀ : ℝ) : ∃ u₀ : ℝ, ∀ u : ℝ, u₀ ≤ u →
    4 * Real.exp (-u ^ (9 / 10 : ℝ)) ≤ u ^ (-C₀) := by
  have h1 := (isLittleO_exp_neg_mul_rpow_atTop (a := 1) one_pos (-C₀ / (9 / 10))).def
    (show (0 : ℝ) < 1 / 4 by norm_num)
  have h2 : Filter.Tendsto (fun u : ℝ => u ^ (9 / 10 : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_rpow_atTop (by norm_num)
  obtain ⟨u₀, h⟩ := Filter.eventually_atTop.1
    ((h2.eventually h1).and (Filter.eventually_gt_atTop 0))
  refine ⟨u₀, fun u hu => ?_⟩
  obtain ⟨h3, h4⟩ := h u hu
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg (by positivity),
    ← Real.rpow_mul h4.le] at h3
  have h5 : (9 / 10 : ℝ) * (-C₀ / (9 / 10)) = -C₀ := by ring
  rw [h5, neg_one_mul] at h3
  linarith

/-- The mesh `a = 1/⌈e^{Ak}⌉` of §64 [recursion]. -/
theorem mesh_facts {A k : ℝ} (hA : 0 < A) (hk : 1 ≤ k) :
    let a := (meshInv A k : ℝ)⁻¹
    0 < a ∧ a ≤ 1 ∧ 1 / a = meshInv A k ∧ Real.log (1 / a) ≤ (A + 1) * k ∧
      meshInv A k = ⌈1 / a⌉₊ ∧ (meshInv A k : ℝ) ^ 2 = (a ^ 2)⁻¹ := by
  intro a
  have h1 : 1 ≤ meshInv A k := Nat.one_le_iff_ne_zero.2 (NeZero.ne _)
  have h2 : (1 : ℝ) ≤ meshInv A k := by exact_mod_cast h1
  have h3 : 1 / a = meshInv A k := by simp [a]
  refine ⟨by positivity, inv_le_one_of_one_le₀ h2, h3, ?_, ?_, by simp [a]⟩
  · rw [h3]
    have h4 : (meshInv A k : ℝ) ≤ Real.exp ((A + 1) * k) := by
      have h5 := Nat.ceil_lt_add_one (Real.exp_pos (A * k)).le
      have h6 : (1 : ℝ) ≤ Real.exp (A * k) := Real.one_le_exp (by positivity)
      have h7 : (2 : ℝ) ≤ Real.exp k := by linarith [Real.add_one_le_exp k]
      have h8 : Real.exp ((A + 1) * k) = Real.exp (A * k) * Real.exp k := by
        rw [← Real.exp_add]; ring_nf
      unfold meshInv
      nlinarith
    calc _ ≤ Real.log (Real.exp ((A + 1) * k)) := Real.log_le_log (by linarith) h4
      _ = _ := Real.log_exp _
  · rw [h3, Nat.ceil_natCast]

/-- A larger additive error in the local incident average, all other parameters fixed. -/
private theorem clockTools_incident_mono {b q : ℕ} [NeZero b] [NeZero q] {χ : ℝ → ℝ}
    {s : TileScale} {A τ ξ ε θ δ δ' : ℝ} {t : Tile b q} {n : ℕ} (h : δ ≤ δ')
    (H : LocalIncident χ s A τ ξ ε θ δ t n) : LocalIncident χ s A τ ξ ε θ δ' t n :=
  fun r hr Z g hZ => (H r hr Z g hZ).trans (by gcongr)

/-- A tile with the properties of §§60, 61 at the additive exponent `D'` has them at every smaller
exponent `D`. -/
theorem IsGoodTile.mono_exp {b q : ℕ} [NeZero b] [NeZero q] {χ : ℝ → ℝ} {s : TileScale}
    {A κ C Cs D D' ξ h Pe η : ℝ} {t : Tile b q} (hκ : 0 ≤ κ) (hD : D ≤ D')
    (H : IsGoodTile χ s A κ C Cs D' ξ h Pe η t) : IsGoodTile χ s A κ C Cs D ξ h Pe η t := by
  have he : Real.exp (-(D' * κ)) ≤ Real.exp (-(D * κ)) := Real.exp_le_exp.2 (by nlinarith)
  refine ⟨H.law, H.xi_pos,
    fun τ h1 h2 n hn => clockTools_incident_mono he (H.incident τ h1 h2 n hn),
    fun ν hν m _ hm => ?_⟩
  have h := H.screen ν hν m hm
  exact ⟨h.moment, fun c k hk => (h.layer c k hk).trans (by gcongr),
    fun x y k hk hxy => (h.probes x y k hk hxy).trans (by gcongr)⟩

/-- The energy of a removal experiment at time zero is the mean energy of its initial matrix. -/
private theorem clockTools_energy_zero (e : Removal) (hn : 0 < e.ncp) :
    e.energy 0 = ((e.N : ℝ) ^ 2)⁻¹ * ∫ w, transEnergy (e.initial w) ∂e.law := by
  unfold Removal.energy Removal.mean
  refine congrArg (fun z => ((e.N : ℝ) ^ 2)⁻¹ * z) ?_
  refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
  have hncp : (e.ncp : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hst : ∀ y, e.state w ∅ y = e.initial w := by
    intro y
    have hc : e.closed ∅ = ∅ := by simp [Removal.closed]
    unfold Removal.state Removal.initial physCopyState
    rw [hc]
    have h1 : physHam (e.ham w) (e.str w) (∅ : Finset e.Lab) (y ∘ e.lab) = e.ham w := by
      simp [physHam]
    have h2 : physAbsorb (e.str w) e.τ (∅ : Finset e.Lab) = e.str w := by
      funext x
      simp only [physAbsorb, copyT, copyBeta, openCount]
      simp
      field_simp
      ring
    rw [h1, h2]
  change clockMix _ _ 0 = _
  unfold clockMix
  rw [Finset.sum_eq_single ∅]
  · have : IsProbabilityMeasure (stateLaw (fun _ : Fin e.m => e.shift) ∅) := by
      unfold stateLaw; simp only [Finset.notMem_empty, ite_false]; infer_instance
    simp only [hst, integral_const, smul_eq_mul, probReal_univ, one_mul]
    simp [clockWeight]
  · intro A _ hA
    have : A.card ≠ 0 := by rwa [Ne, Finset.card_eq_zero]
    simp [clockWeight, this]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- The bounds (44.3) [eq:A4], (44.4) [eq:A5], (44.5) [eq:A6] for the experiment on the torus of
units, from the bounds at time zero and the terminal aperture. -/
theorem timeBounds_of_start {b q : ℕ} [NeZero b] [NeZero q] {χ : ℝ → ℝ} {s : TileScale}
    {A τ K Cc T : ℝ} {t : Tile b q} {ν : Measure ℝ} {m n l₀ : ℕ} [NeZero m]
    (h : t.IsTileLaw s) (hp : s.p' = 0) (hn : 1 ≤ n) (h1 : startEnergy s t ν m ≤ Cc * K)
    (h2 : ∀ z : Site (b * m), ∫ w, max (boxAvg (b * m) l₀ (siteEnergy (startUnits s t m w)) z -
      Cc * K) 0 ∂startLaw s t ν m ≤ K ^ (-500 : ℝ))
    (h3 : (((b * m : ℕ) : ℝ) ^ 2)⁻¹ * ∫ w, fourthEnergy (startUnits s t m w) ∂startLaw s t ν m ≤
      Real.exp (2 * K))
    (h4 : (((tileRemoval χ s A τ t ν m n).N : ℝ) ^ 2)⁻¹ * (tileRemoval χ s A τ t ν m n).mean
      (fun w B y => ∑ i, scatAlpha ((tileRemoval χ s A τ t ν m n).state w B y) i) T ≤
        Real.exp (-T + 2 * K)) :
    TimeBounds (tileRemoval χ s A τ t ν m n) K Cc Cc 1 T l₀ := by
  have hae := startUnits_ae (χ := χ) (A := A) (τ := τ) (ν := ν) (m := m) (n := n) h hp
  have hE : ∀ f : Matrix (Site (b * m)) (Site (b * m)) ℂ → ℝ,
      ∫ w, f ((tileRemoval χ s A τ t ν m n).initial w) ∂startLaw s t ν m =
        ∫ w, f (startUnits s t m w) ∂startLaw s t ν m :=
    fun f => integral_congr_ae (hae.mono fun w hw => congrArg f hw)
  constructor
  · rw [← hE fourthEnergy] at h3; exact h3
  · rw [clockTools_energy_zero (tileRemoval χ s A τ t ν m n) hn]
    unfold startEnergy at h1
    rw [← hE transEnergy] at h1; exact h1
  · intro z
    have h2 := h2 z
    rw [← hE fun S => max (boxAvg (b * m) l₀ (siteEnergy S) z - Cc * K) 0] at h2; exact h2
  · rw [one_mul]; exact h4

end AndersonEdge
