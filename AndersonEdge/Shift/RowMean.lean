module

public import AndersonEdge.Shift.RowEnergy

/-!
# The mean of one row under the coupling

The row estimate of §63.3 [ss:localize:3]: a row of the mixed law and the restricted row of the pure
law that belongs to it differ in mean by the error of (63.3) [disp:localize:3], and the restricted
row has the mean of the pure law up to an exponential error.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace AndersonEdge

open Anderson2D.Transmission

/-- The premises of the localization of §63.1 [ss:localize:1] for a mixed law `t`, `s` of pitch
`100` on the side `100 m` and its pure law on the side `100 m₀`, at the size `κ` and the radius `ρ`,
with the screen exponent `D₁` of (63.1) [disp:localize:1]. -/
structure LocPrem (L D₁ c₁ κ ρ : ℝ) {q : ℕ} [NeZero q] (m₀ m : ℕ) [NeZero m₀] [NeZero m]
    (s : TileScale) (t : Tile 100 q) (ν : Measure ℝ) : Prop where
  /-- The radius is at least the square of the size. -/
  rad : κ ^ 2 ≤ ρ
  /-- The number of sites on the side of the pure law. -/
  side₀ : ((100 * m₀ * q : ℕ) : ℝ) ≤ Real.exp (L * κ)
  /-- The number of sites on the side of the mixed law. -/
  side : ((100 * m * q : ℕ) : ℝ) ≤ Real.exp (L * κ)
  /-- The parameter `M` is at least one, so the disorder is at most one. -/
  one_le : 1 ≤ s.M
  /-- The disorder is at least an exponential of the size. -/
  M_le : s.M ≤ Real.exp (L * κ)
  /-- The energy is bounded. -/
  E_le : |s.E| ≤ 8
  /-- The radius against the side of the pure law. -/
  rad₀ : 8 * ρ ≤ (100 * m₀ : ℕ)
  /-- The radius against the side of the mixed law. -/
  rad₁ : 8 * ρ ≤ (100 * m : ℕ)
  /-- The discrepancy is rare on the scale of the radius. -/
  rare : ρ ^ 4 * s.p' ≤ c₁
  /-- The strength of the second alternative is at most one. -/
  str : s.σ' ≤ 1
  /-- The mixed law is a tile law. -/
  law : t.IsTileLaw s
  /-- The shift law is a probability law. -/
  prob : IsProbabilityMeasure ν
  /-- The shifts are at most `R`. -/
  shift : ∀ᵐ y ∂ν, |y| ≤ s.R
  /-- The screen of the pure law on its own torus, (63.1) [disp:localize:1]. -/
  screen : ∀ x y : Site (100 * m₀ * q), ρ / (100 * ⌈κ⌉₊) ≤ unitDist x y →
    ∫ w, ‖startProbe s.pure t m₀ x y w x y‖ ^ 2 ∂startLaw s.pure t ν m₀ ≤ Real.exp (-(D₁ * κ))

section Pure

variable {b q : ℕ} [NeZero b] [NeZero q] {s : TileScale} {t : Tile b q}

/-! ### The pure law has the same matrices -/

private theorem rowMean_pure_E (s : TileScale) : s.pure.E = s.E := rfl

private theorem rowMean_pure_M (s : TileScale) : s.pure.M = s.M := rfl

private theorem rowMean_pure_p (s : TileScale) : s.pure.p = s.p := rfl

private theorem rowMean_pure_σ (s : TileScale) : s.pure.σ' = s.σ' := rfl

private theorem rowMean_pure_late (s : TileScale) : s.pure.p' = 0 := rfl

omit [NeZero b] [NeZero q] in
private theorem rowMean_pure_str (s : TileScale) {m : ℕ} (w : Site m → t.Sample) :
    startStr s.pure w = startStr s w := by
  funext c
  unfold startStr
  rw [rowMean_pure_p, rowMean_pure_σ]

private theorem rowMean_pure_ham (s : TileScale) {m : ℕ} [NeZero m] (w : Site m → t.Sample) :
    startHam s.pure t m w = startHam s t m w := by
  unfold startHam
  rw [rowMean_pure_M]

private theorem rowMean_pure_units (s : TileScale) {m : ℕ} [NeZero m] (w : Site m → t.Sample) :
    startUnits s.pure t m w = startUnits s t m w := by
  unfold startUnits
  rw [rowMean_pure_ham, rowMean_pure_str, rowMean_pure_E]

private theorem rowMean_pure_near (K : ℕ) (s : TileScale) {m : ℕ} [NeZero m] (c : Site m)
    (w : Site m → t.Sample) : nearEnergy K s.pure t m c w = nearEnergy K s t m c w := by
  unfold nearEnergy
  rw [rowMean_pure_units]

private theorem rowMean_pure_row (s : TileScale) {m : ℕ} [NeZero m] (c : Site m)
    (w : Site m → t.Sample) : rowEnergy s.pure t m c w = rowEnergy s t m c w := by
  unfold rowEnergy
  rw [rowMean_pure_units]

open scoped Matrix.Norms.L2Operator in
/-- The good event of the pure law reads the matrices only, and it grows with the bound. -/
private theorem rowMean_pure_good {m : ℕ} [NeZero m] {Γ Γ' ε r : ℝ} (hΓ : Γ ≤ Γ')
    {w : Site m → t.Sample} (h : BareGood s.pure t m Γ ε r w) : BareGood s t m Γ' ε r w := by
  have h1 := h.off
  have h2 := h.unit
  have h3 := h.inv
  have h4 := h.arg
  have h5 := h.far
  rw [rowMean_pure_ham, rowMean_pure_E] at h1
  rw [rowMean_pure_ham, rowMean_pure_str, rowMean_pure_E] at h2 h3 h4
  simp only [rowMean_pure_ham, rowMean_pure_str, rowMean_pure_E] at h5
  exact ⟨⟨h1, h2, h3.trans hΓ⟩, h4.trans hΓ, h5⟩

/-- The strength of a contact of a tile law is at most one. -/
private theorem rowMean_mark (h : t.IsTileLaw s) : s.p ≤ 1 := by
  have := h.prior
  have : IsProbabilityMeasure (tileGauss (b * q)) := by
    unfold tileGauss
    infer_instance
  have hΛ : 1 ≤ s.Λ := by
    have h3 : t.present Set.univ ≤ ENNReal.ofReal s.Λ := by
      refine ((withDensity_mono (ae_of_all _ h.sup_dens)).trans_eq (withDensity_const _)
        Set.univ).trans_eq ?_
      rw [smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [h.mass] at h3
    exact ENNReal.one_le_ofReal.1 h3
  have h1 := le_mul_of_one_le_right h.p_pos.le hΛ
  have h2 := mul_nonneg h.late_nonneg.1 h.dens_nonneg.2
  linarith [h.small]

private theorem rowMean_prob {ν : Measure ℝ} (h : t.IsTileLaw s) (hν : IsProbabilityMeasure ν)
    (hR : ∀ᵐ y ∂ν, |y| ≤ s.R) (m : ℕ) [NeZero m] : IsProbabilityMeasure (startLaw s t ν m) := by
  have := Tile.law_isProbability h hν hR
  unfold startLaw
  infer_instance

end Pure

/-! ### Exponentials and means -/

private theorem rowMean_exp {κ D x c : ℝ} (hκ : 1000 ≤ κ) (hx : x ≤ -((D + 10) * κ))
    (hc : c ≤ 1000) : c * Real.exp x ≤ Real.exp (-(D * κ)) / 10 := by
  have h1 : Real.exp x * Real.exp (10 * κ) ≤ Real.exp (-(D * κ)) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith)
  have h2 : 10 * c ≤ Real.exp (10 * κ) := by linarith [Real.add_one_le_exp (10 * κ)]
  have h3 := mul_le_mul_of_nonneg_left h2 (Real.exp_pos x).le
  linarith

/-- The mean of a function that is at most `a` off two sets, at most `a + A'` off the first one and
at most `A` everywhere. -/
private theorem rowMean_integral_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf : ∀ x, 0 ≤ f x) {a A A' u u' : ℝ} (ha : 0 ≤ a)
    (hA : 0 ≤ A) (hA' : 0 ≤ A') {B E : Set Ω} (hB : μ.real B ≤ u) (hE : μ.real E ≤ u')
    (h₁ : ∀ x, f x ≤ A) (h₂ : ∀ x, x ∉ B → f x ≤ a + A') (h₃ : ∀ x, x ∉ B → x ∉ E → f x ≤ a) :
    ∫ x, f x ∂μ ≤ a + A * u + A' * u' := by
  have mB := measurableSet_toMeasurable μ B
  have mE := measurableSet_toMeasurable μ E
  have iB : Integrable ((toMeasurable μ B).indicator fun _ => A) μ :=
    (integrable_const A).indicator mB
  have iE : Integrable ((toMeasurable μ E).indicator fun _ => A') μ :=
    (integrable_const A').indicator mE
  have iaB : Integrable (fun x => a + (toMeasurable μ B).indicator (fun _ => A) x) μ :=
    (integrable_const a).add iB
  have hpt : ∀ x, f x ≤ a + (toMeasurable μ B).indicator (fun _ => A) x +
      (toMeasurable μ E).indicator (fun _ => A') x := by
    intro x
    have n1 : 0 ≤ (toMeasurable μ E).indicator (fun _ => A') x :=
      Set.indicator_nonneg (fun _ _ => hA') x
    by_cases hx : x ∈ toMeasurable μ B
    · rw [Set.indicator_of_mem hx]
      linarith [h₁ x]
    have hx' : x ∉ B := fun h => hx (subset_toMeasurable μ B h)
    rw [Set.indicator_of_notMem hx]
    by_cases hy : x ∈ toMeasurable μ E
    · rw [Set.indicator_of_mem hy]
      linarith [h₂ x hx']
    · rw [Set.indicator_of_notMem hy]
      linarith [h₃ x hx' fun h => hy (subset_toMeasurable μ E h)]
  have e1 : μ.real (toMeasurable μ B) = μ.real B := by
    rw [measureReal_def, measureReal_def, measure_toMeasurable]
  have e2 : μ.real (toMeasurable μ E) = μ.real E := by
    rw [measureReal_def, measureReal_def, measure_toMeasurable]
  refine (integral_mono_of_nonneg (ae_of_all _ hf) (iaB.add iE) (ae_of_all _ hpt)).trans ?_
  have e3 : ∫ x, (a + (toMeasurable μ B).indicator (fun _ => A) x +
      (toMeasurable μ E).indicator (fun _ => A') x) ∂μ = a + A * μ.real B + A' * μ.real E := by
    rw [integral_add iaB iE, integral_add (integrable_const a) iB,
      integral_indicator_const _ mB, integral_indicator_const _ mE, integral_const, probReal_univ,
      e1, e2, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    ring
  refine e3.le.trans ?_
  have h4 := mul_le_mul_of_nonneg_left hB hA
  have h5 := mul_le_mul_of_nonneg_left hE hA'
  linarith

/-! ### The good events -/

/-- The constants of §63.2 [ss:localize:2]: the inverse of the mixed pencil is at most `e^{Bκ}`,
and for the pure law also (63.4) [disp:localize:4] holds with the exponent
`4L + 3B + D + 17`, each off an event of probability `e^{-(D + 2L + 11)κ}`. -/
private theorem rowMean_good (L D : ℝ) (hL : 0 < L) (hD : 0 < D) : ∃ B D₁ κ₀ : ℝ, 0 < B ∧ 0 < D₁ ∧
    1000 ≤ κ₀ ∧ ∀ c₁ κ ρ : ℝ, κ₀ ≤ κ → ∀ (q m₀ m : ℕ) [NeZero q] [NeZero m₀] [NeZero m]
      (s : TileScale) (t : Tile 100 q) (ν : Measure ℝ), LocPrem L D₁ c₁ κ ρ m₀ m s t ν →
      (startLaw s t ν m).real {w | ¬ CapGood s t m (Real.exp (B * κ)) w} ≤
          Real.exp (-((D + 2 * L + 11) * κ)) ∧
        (startLaw s.pure t ν m₀).real {w | ¬ BareGood s t m₀ (Real.exp (B * κ))
            (Real.exp (-((4 * L + 3 * B + D + 17) * κ))) (ρ / (100 * ⌈κ⌉₊)) w} ≤
          Real.exp (-((D + 2 * L + 11) * κ)) := by
  have hD₀ : 0 < D + 2 * L + 11 := by linarith
  obtain ⟨B₁, κ₁, hB₁, h1⟩ := capGood_prob L _ hL hD₀
  obtain ⟨B₂, hB₂, h2⟩ := bareGood_prob L _ hL hD₀
  have hm1 : B₁ ≤ max B₁ B₂ := le_max_left _ _
  have hm2 : B₂ ≤ max B₁ B₂ := le_max_right _ _
  generalize max B₁ B₂ = B at hm1 hm2
  obtain ⟨D₁, κ₂, hD₁, h2⟩ := h2 (4 * L + 3 * B + D + 17) (by linarith)
  refine ⟨B, D₁, max 1000 (max κ₁ κ₂), by linarith, hD₁, le_max_left _ _, ?_⟩
  intro c₁ κ ρ hκ q m₀ m _ _ _ s t ν h
  have k0 : 1000 ≤ κ := (le_max_left _ _).trans hκ
  have k1 : κ₁ ≤ κ := ((le_max_left _ _).trans (le_max_right _ _)).trans hκ
  have k2 : κ₂ ≤ κ := ((le_max_right _ _).trans (le_max_right _ _)).trans hκ
  have hκ0 : 0 < κ := by linarith
  have hprob := h.prob
  have g1 : Real.exp (B₁ * κ) ≤ Real.exp (B * κ) := Real.exp_le_exp.2 (by gcongr)
  have g2 : Real.exp (B₂ * κ) ≤ Real.exp (B * κ) := Real.exp_le_exp.2 (by gcongr)
  have hρ : 0 < ρ := lt_of_lt_of_le (by positivity) h.rad
  have hn : (0 : ℝ) < ⌈κ⌉₊ := by exact_mod_cast Nat.ceil_pos.2 hκ0
  constructor
  · have := rowMean_prob h.law h.prob h.shift m
    have h3 := h1 κ k1 100 q m s t ν h.law h.prob h.shift h.side h.M_le
    refine le_trans (measureReal_mono (Set.ofPred_subset_ofPred.2 fun w hw => ?_)
      (measure_ne_top _ _)) h3
    exact fun hc => hw ⟨hc.off, hc.unit, hc.inv.trans g1⟩
  · have := rowMean_prob h.law.pure h.prob h.shift m₀
    have h3 := h2 κ k2 100 q m₀ s.pure t ν (ρ / (100 * ⌈κ⌉₊)) h.law.pure (rowMean_pure_late s)
      h.str h.prob h.shift (by positivity) h.side₀ h.one_le h.M_le h.E_le h.screen
    refine le_trans (measureReal_mono (Set.ofPred_subset_ofPred.2 fun w hw => ?_)
      (measure_ne_top _ _)) h3
    exact fun hc => hw (rowMean_pure_good g2 hc)

/-- The squared side in units is at most `e^{2Lκ}`. -/
private theorem rowMean_side {L κ : ℝ} {q m : ℕ} [NeZero q]
    (h : ((100 * m * q : ℕ) : ℝ) ≤ Real.exp (L * κ)) :
    ((100 * m : ℕ) : ℝ) ≤ Real.exp (L * κ) ∧
      ((100 * m : ℕ) : ℝ) ^ 2 ≤ Real.exp (2 * L * κ) := by
  have h1 : 100 * m ≤ 100 * m * q := Nat.le_mul_of_pos_right _ (Nat.pos_of_neZero q)
  have h2 : ((100 * m : ℕ) : ℝ) ≤ Real.exp (L * κ) := (Nat.cast_le.2 h1).trans h
  refine ⟨h2, (pow_le_pow_left₀ (Nat.cast_nonneg _) h2 2).trans_eq ?_⟩
  rw [← Real.exp_natCast_mul]
  exact congrArg Real.exp (by push_cast; ring)

/-- The means of the restricted pure rows, §63.3 [ss:localize:3]: `0 ≤ F(V) - E Y_o ≤ C e^{-Dκ}`,
with `F` and `Y_o` multiplied by `100²`. -/
theorem pure_mean (L D : ℝ) (hL : 0 < L) (hD : 0 < D) : ∃ D₁ κ₀ : ℝ, 0 < D₁ ∧ ∀ c₁ κ ρ : ℝ,
    κ₀ ≤ κ → ∀ (q m₀ m : ℕ) [NeZero q] [NeZero m₀] [NeZero m] (s : TileScale) (t : Tile 100 q)
      (ν : Measure ℝ), LocPrem L D₁ c₁ κ ρ m₀ m s t ν →
      let Y := ∫ w, nearEnergy ⌈ρ⌉₊ s.pure t m₀ 0 w ∂startLaw s.pure t ν m₀
      Y ≤ (100 : ℝ) ^ 2 * startEnergy s.pure t ν m₀ ∧
        (100 : ℝ) ^ 2 * startEnergy s.pure t ν m₀ ≤ Y + Real.exp (-(D * κ)) := by
  obtain ⟨B, D₁, κ₀, hB, hD₁, hκ₀, hgood⟩ := rowMean_good L D hL hD
  refine ⟨D₁, κ₀, hD₁, fun c₁ κ ρ hκ q m₀ m _ _ _ s t ν h => ?_⟩
  intro Y
  have hg := (hgood c₁ κ ρ hκ q m₀ m s t ν h).2
  have k0 : 1000 ≤ κ := hκ₀.trans hκ
  have hκ0 : 0 < κ := by linarith
  have hprob := h.prob
  have := rowMean_prob h.law.pure h.prob h.shift m₀
  have hp : 0 ≤ s.p ∧ s.p ≤ 1 := ⟨h.law.p_pos.le, rowMean_mark h.law⟩
  have hσ : 0 ≤ s.σ' ∧ s.σ' ≤ 1 := ⟨h.law.late_nonneg.2, h.str⟩
  have hmem := fun w => rowEnergy_mem (s := s) (t := t) hp.1 hσ.1 m₀ 0 ⌈ρ⌉₊ w
  have hρ : 0 < ρ := lt_of_lt_of_le (by positivity) h.rad
  have hn : (1 : ℝ) ≤ ⌈κ⌉₊ := by linarith [Nat.le_ceil κ]
  have hr : ρ / (100 * ⌈κ⌉₊) ≤ ⌈ρ⌉₊ :=
    (div_le_self hρ.le (by linarith)).trans (Nat.le_ceil ρ)
  have eY : Y = ∫ w, nearEnergy ⌈ρ⌉₊ s t m₀ 0 w ∂startLaw s.pure t ν m₀ :=
    integral_congr_ae (ae_of_all _ fun w => rowMean_pure_near _ s 0 w)
  have eX : (100 : ℝ) ^ 2 * startEnergy s.pure t ν m₀ =
      ∫ w, rowEnergy s t m₀ 0 w ∂startLaw s.pure t ν m₀ := by
    rw [(startEnergy_row h.law.pure h.prob h.shift m₀ 0).1, Nat.cast_ofNat,
      mul_inv_cancel_left₀ (by norm_num)]
    exact integral_congr_ae (ae_of_all _ fun w => rowMean_pure_row s 0 w)
  have iX : Integrable (rowEnergy s t m₀ 0) (startLaw s.pure t ν m₀) := by
    refine Integrable.of_bound (rowEnergy_measurable s t m₀ 0).aestronglyMeasurable
      (((100 * m₀ : ℕ) : ℝ) ^ 2) (ae_of_all _ fun w => ?_)
    rw [Real.norm_of_nonneg (hmem w).1.1]
    exact (hmem w).1.2
  have iY : Integrable (nearEnergy ⌈ρ⌉₊ s t m₀ 0) (startLaw s.pure t ν m₀) := by
    refine Integrable.of_bound (rowEnergy_measurable_near _ s t m₀ 0).aestronglyMeasurable
      (8 * (⌈ρ⌉₊ : ℝ) ^ 2) (ae_of_all _ fun w => ?_)
    rw [Real.norm_of_nonneg (hmem w).2.1.1]
    exact (hmem w).2.1.2
  rw [eX, eY]
  refine ⟨integral_mono iY iX fun w => (hmem w).2.2, ?_⟩
  obtain ⟨n1, n2⟩ := rowMean_side h.side₀
  have key := rowMean_integral_le (startLaw s.pure t ν m₀)
    (f := fun w => rowEnergy s t m₀ 0 w - nearEnergy ⌈ρ⌉₊ s t m₀ 0 w)
    (a := 4 * Real.exp (2 * (2 * L - (4 * L + 3 * B + D + 17)) * κ)) (A := Real.exp (2 * L * κ))
    (A' := 0) (E := ∅) (fun w => sub_nonneg.2 (hmem w).2.2) (by positivity) (by positivity) le_rfl
    hg (measureReal_empty).le
    (fun w => by linarith [(hmem w).1.2, (hmem w).2.1.1])
    (fun w hw => ?_) (fun w hw _ => ?_)
  · have e1 : Real.exp (2 * L * κ) * Real.exp (-((D + 2 * L + 11) * κ)) =
        Real.exp (-((D + 11) * κ)) := by
      rw [← Real.exp_add]
      exact congrArg Real.exp (by ring)
    have e2 := rowMean_exp (D := D) (c := 4)
      (x := 2 * (2 * L - (4 * L + 3 * B + D + 17)) * κ) k0
      (by nlinarith [mul_pos hL hκ0, mul_pos hB hκ0, mul_pos hD hκ0]) (by norm_num)
    have e3 := rowMean_exp (D := D) (c := 1) (x := -((D + 11) * κ)) k0 (by nlinarith) (by norm_num)
    rw [integral_sub iX iY, e1] at key
    linarith [Real.exp_pos (-(D * κ))]
  all_goals
    have h1 := row_tail hp hσ (Real.exp_pos _).le hr 0 (not_not.1 hw)
    have h2 : (((100 * m₀ : ℕ) : ℝ) * (100 * m₀ * q : ℕ) *
        Real.exp (-((4 * L + 3 * B + D + 17) * κ))) ^ 2 ≤
        (Real.exp (L * κ) * Real.exp (L * κ) *
          Real.exp (-((4 * L + 3 * B + D + 17) * κ))) ^ 2 := by
      have := h.side₀
      gcongr
    have h3 : (Real.exp (L * κ) * Real.exp (L * κ) *
          Real.exp (-((4 * L + 3 * B + D + 17) * κ))) ^ 2 =
        Real.exp (2 * (2 * L - (4 * L + 3 * B + D + 17)) * κ) := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_natCast_mul]
      exact congrArg Real.exp (by push_cast; ring)
    rw [h3] at h2
    linarith

/-! ### The annuli about the source -/

section Annuli

variable {q m₀ m : ℕ} [NeZero q] [NeZero m₀]

open scoped Classical in
/-- The tiles of the large torus that correspond to the tiles of `S` within `k` of the source. -/
def rowMean_image (m : ℕ) (k : ℕ) (c : Site m) (S : Set (Site m₀)) : Finset (Site m) :=
  (Finset.univ.filter fun d : Site m₀ => torusDist d 0 ≤ k ∧ d ∈ S).image (nearMap m₀ m 0 c)

private theorem rowMean_image_card (k : ℕ) (c : Site m) (S : Set (Site m₀)) :
    (rowMean_image m k c S).card ≤ (2 * k + 1) ^ 2 := by
  classical
  unfold rowMean_image
  refine Finset.card_image_le.trans ((Finset.card_le_card ?_).trans
    (tile_ball_card (0 : Site m₀) k))
  intro d hd
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd ⊢
  exact hd.1

private theorem rowMean_image_mem {k : ℕ} {c : Site m} {S : Set (Site m₀)} {d : Site m₀}
    (h : torusDist d 0 ≤ k) (hd : d ∈ S) : nearMap m₀ m 0 c d ∈ rowMean_image m k c S := by
  classical
  unfold rowMean_image
  exact Finset.mem_image_of_mem _ (by simp [h, hd])

variable [NeZero m]

private theorem rowMean_image_disjoint {k : ℕ} (hk₀ : 2 * k < m₀) (hk : 2 * k < m) (c : Site m)
    {S S' : Set (Site m₀)} (h : Disjoint S S') :
    Disjoint (rowMean_image m k c S) (rowMean_image m k c S') := by
  classical
  rw [Finset.disjoint_left]
  intro e he he'
  unfold rowMean_image at he he'
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at he he'
  obtain ⟨d, ⟨hd, hdS⟩, rfl⟩ := he
  obtain ⟨d', ⟨hd', hdS'⟩, hdd⟩ := he'
  have h1 := (nearMap_inv 0 c hk₀ hk hd).2
  have h2 := (nearMap_inv 0 c hk₀ hk hd').2
  rw [hdd, h1] at h2
  subst h2
  exact Set.disjoint_left.1 h hdS hdS'

/-- The annuli of §63.3 [ss:localize:3] with radii `R₀ + i (2w + 100)` and half width `w` have
disjoint sets of tiles. -/
private theorem rowMean_rings (R₀ w : ℕ) {i j : ℕ} (hij : i ≠ j) :
    Disjoint
      (ringTiles 100 q m₀ 0 (((R₀ + i * (2 * w + 100) : ℕ) : ℝ) - w)
        (((R₀ + i * (2 * w + 100) : ℕ) : ℝ) + w))
      (ringTiles 100 q m₀ 0 (((R₀ + j * (2 * w + 100) : ℕ) : ℝ) - w)
        (((R₀ + j * (2 * w + 100) : ℕ) : ℝ) + w)) := by
  have key : ∀ i j : ℕ, i < j →
      ((R₀ + i * (2 * w + 100) : ℕ) : ℝ) + w + (100 : ℕ) ≤
        ((R₀ + j * (2 * w + 100) : ℕ) : ℝ) - w := by
    intro i j h
    have h1 : (i + 1) * (2 * w + 100) ≤ j * (2 * w + 100) := Nat.mul_le_mul_right _ h
    have h2 : (((i + 1) * (2 * w + 100) : ℕ) : ℝ) ≤ ((j * (2 * w + 100) : ℕ) : ℝ) := by
      exact_mod_cast h1
    push_cast at h2 ⊢
    linarith
  rcases lt_or_gt_of_ne hij with h | h
  · exact (ringTiles_disjoint 0 (key i j h) (by positivity)).1
  · exact (ringTiles_disjoint 0 (key j i h) (by positivity)).1.symm

end Annuli

/-! ### The events of the coupling -/

section Events

variable {q m₀ m : ℕ} [NeZero q] [NeZero m₀] [NeZero m] {s : TileScale} {t : Tile 100 q}
  {ν : Measure ℝ}

omit [NeZero q] in
/-- Where the mixed sample has no second alternative, the pure sample is equal to it. -/
private theorem rowMean_near_eq {k : ℕ} {c : Site m}
    {ω : Site m → t.Sample × t.Sample × (Site m₀ → t.Sample)} {d : Site m₀}
    (hd : torusDist d 0 ≤ k) (h : (ω (nearMap m₀ m 0 c d)).1.1 ≠ 2) :
    (ω (nearMap m₀ m 0 c d)).1 = pureNear k c ω d := by
  unfold pureNear Tile.swapLate
  rw [ite_eq_left hd, ite_eq_right h]

/-- The probability under the coupling that each of `n` disjoint families of at most `K` tiles
contains a second alternative. -/
private theorem rowMean_hit (h : t.IsTileLaw s) (hν : IsProbabilityMeasure ν)
    (hR : ∀ᵐ y ∂ν, |y| ≤ s.R) {k : ℕ} (hk₀ : 2 * k < m₀) (hk : 2 * k < m) {n K : ℕ}
    (T : Fin n → Finset (Site m)) (hT : Pairwise fun i j => Disjoint (T i) (T j))
    (hK : ∀ i, (T i).card ≤ K) :
    (coupleLaw s t ν m₀ m).real {ω | ∀ i, ∃ d ∈ T i, (ω d).1.1 = 2} ≤ (K * s.p') ^ n := by
  obtain ⟨-, h1, -⟩ := coupleLaw_map h hν hR hk₀ hk
  have hm : Measurable fun (ω : Site m → t.Sample × t.Sample × (Site m₀ → t.Sample)) c =>
      (ω c).1 := by fun_prop
  have h2 := Measure.le_map_apply (μ := coupleLaw s t ν m₀ m) hm.aemeasurable
    {w : Site m → t.Sample | ∀ i, ∃ d ∈ T i, (w d).1 = 2}
  rw [h1] at h2
  have h3 := h.late_nonneg.1
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) (h2.trans (hit_all_le h hν hR T hT hK))

/-- The good events under the coupling. -/
private theorem rowMean_events (h : t.IsTileLaw s) (hν : IsProbabilityMeasure ν)
    (hR : ∀ᵐ y ∂ν, |y| ≤ s.R) {k : ℕ} (hk₀ : 2 * k < m₀) (hk : 2 * k < m) (c : Site m)
    (P : (Site m → t.Sample) → Prop) (P₀ : (Site m₀ → t.Sample) → Prop) :
    (coupleLaw s t ν m₀ m).real {ω | P fun d => (ω d).1} ≤ (startLaw s t ν m).real {w | P w} ∧
      (coupleLaw s t ν m₀ m).real {ω | P₀ (pureNear k c ω)} ≤
        (startLaw s.pure t ν m₀).real {w | P₀ w} := by
  obtain ⟨h0, h1, h2⟩ := coupleLaw_map (m₀ := m₀) h hν hR hk₀ hk
  have hm : Measurable fun (ω : Site m → t.Sample × t.Sample × (Site m₀ → t.Sample)) c =>
      (ω c).1 := by fun_prop
  have hm' := tileCouple_measurable_pureNear (t := t) (m₀ := m₀) k c
  have h3 := Measure.le_map_apply (μ := coupleLaw s t ν m₀ m) hm.aemeasurable {w | P w}
  have h4 := Measure.le_map_apply (μ := coupleLaw s t ν m₀ m) hm'.aemeasurable {w | P₀ w}
  rw [h1] at h3
  rw [h2 c] at h4
  have := rowMean_prob h hν hR m
  have := rowMean_prob h.pure hν hR m₀
  exact ⟨ENNReal.toReal_mono (measure_ne_top _ _) h3, ENNReal.toReal_mono (measure_ne_top _ _) h4⟩

end Events

/-! ### The radii -/

/-- The radii of §63.3 [ss:localize:3] for `ρ ≥ κ²`, `κ ≥ 1000`: the square of `k` tiles, the
restriction `K` of the pure row, `n` annuli of half width `w` that start at `R₀`. -/
private theorem rowMean_radii {κ ρ : ℝ} (hκ : 1000 ≤ κ) (hρ : κ ^ 2 ≤ ρ) :
    (2 * (⌈ρ / 50⌉₊ : ℝ) + 2 ≤ 8 * ρ / 100) ∧
      (⌈ρ⌉₊ + 100 ≤ ⌈ρ / 50⌉₊ * 100) ∧ ((⌈ρ⌉₊ : ℝ) ≤ 2 * ρ) ∧
      ((((2 * ⌈ρ / 50⌉₊ + 1) ^ 2 : ℕ) : ℝ) ≤ ρ ^ 2) ∧
      (1 ≤ ⌈ρ / (16 * ⌈κ⌉₊)⌉₊) ∧ (⌈ρ / (16 * ⌈κ⌉₊)⌉₊ ≤ ⌈ρ / 4⌉₊) ∧
      (ρ / (100 * ⌈κ⌉₊) ≤ ⌈ρ / (16 * ⌈κ⌉₊)⌉₊) ∧
      ∀ i : ℕ, i < ⌈κ⌉₊ → let K₁ := ⌈ρ / 4⌉₊ + i * (2 * ⌈ρ / (16 * ⌈κ⌉₊)⌉₊ + 100)
        (K₁ + ⌈ρ / (16 * ⌈κ⌉₊)⌉₊ + 1 + 100 ≤ ⌈ρ / 50⌉₊ * 100) ∧ ((K₁ : ℝ) + 1 ≤ ρ) := by
  have hκ0 : 0 < κ := by linarith
  have hρ1 : 1000 * κ ≤ ρ := by nlinarith
  have hρ0 : 0 < ρ := by linarith
  have a1 := Nat.le_ceil (ρ / 50)
  have a2 := Nat.ceil_lt_add_one (show 0 ≤ ρ / 50 by positivity)
  have b2 := Nat.ceil_lt_add_one hρ0.le
  have c1 := Nat.le_ceil (ρ / 4)
  have c2 := Nat.ceil_lt_add_one (show 0 ≤ ρ / 4 by positivity)
  have n1 := Nat.le_ceil κ
  have n2 := Nat.ceil_lt_add_one hκ0.le
  set n : ℕ := ⌈κ⌉₊ with hn
  have hn0 : (0 : ℝ) < n := by linarith
  have d1 := Nat.le_ceil (ρ / (16 * n))
  have d2 := Nat.ceil_lt_add_one (show 0 ≤ ρ / (16 * n) by positivity)
  have d3 : ρ / (16 * n) * (16 * n) = ρ := div_mul_cancel₀ _ (by positivity)
  set k : ℕ := ⌈ρ / 50⌉₊
  set w : ℕ := ⌈ρ / (16 * n)⌉₊
  set K : ℕ := ⌈ρ⌉₊
  set R₀ : ℕ := ⌈ρ / 4⌉₊
  have hw0 : 0 < ρ / (16 * n) := by positivity
  refine ⟨by linarith, ?_, by linarith, ?_, Nat.ceil_pos.2 hw0, Nat.ceil_mono ?_, ?_, ?_⟩
  · have : ((K + 100 : ℕ) : ℝ) ≤ ((k * 100 : ℕ) : ℝ) := by
      push_cast
      linarith
    exact_mod_cast this
  · push_cast
    refine pow_le_pow_left₀ (by positivity) ?_ 2
    linarith
  · exact div_le_div_of_nonneg_left hρ0.le (by norm_num) (by linarith)
  · refine le_trans ?_ d1
    exact div_le_div_of_nonneg_left hρ0.le (by positivity) (by linarith)
  · intro i hi
    have hi' : (i : ℝ) + 1 ≤ n := by exact_mod_cast hi
    have e1 : ((i : ℝ) + 1) * (2 * w + 100) ≤ n * (2 * w + 100) := by gcongr
    have e2 : (n : ℝ) * (2 * w + 100) ≤ n * (2 * (ρ / (16 * n) + 1) + 100) := by
      gcongr
    have e3 : (n : ℝ) * (2 * (ρ / (16 * n) + 1) + 100) = ρ / 8 + 102 * n := by
      linear_combination (1 / 8 : ℝ) * d3
    have e4 : (i : ℝ) * (2 * w + 100) + (2 * w + 100) ≤ ρ / 8 + 102 * n := by linarith
    have hw' : (0 : ℝ) ≤ w := Nat.cast_nonneg _
    intro K₁
    have e5 : (K₁ : ℝ) = R₀ + i * (2 * w + 100) := by
      simp only [K₁]
      push_cast
      ring
    constructor
    · have : ((K₁ + w + 1 + 100 : ℕ) : ℝ) ≤ ((k * 100 : ℕ) : ℝ) := by
        push_cast
        rw [e5]
        linarith
      exact_mod_cast this
    · rw [e5]
      linarith

/-! ### The row estimate -/

/-- The bound of §63.3 [ss:localize:3] at one sample of the coupling: with no second alternative
within `k` tiles of the source the two rows differ by the chords and the seam, and behind a clean
annulus both rows are `O(ρ²)`. -/
private theorem rowMean_pointwise {q m₀ m : ℕ} [NeZero q] [NeZero m₀] [NeZero m] {s : TileScale}
    {t : Tile 100 q} (hp : 0 ≤ s.p ∧ s.p ≤ 1) (hσ : 0 ≤ s.σ' ∧ s.σ' ≤ 1) {κ ρ : ℝ}
    (hκ : 1000 ≤ κ) (hρ : κ ^ 2 ≤ ρ) (hm₀ : 8 * ρ ≤ (100 * m₀ : ℕ)) (hm : 8 * ρ ≤ (100 * m : ℕ))
    {Γ ε : ℝ} (hε : 0 ≤ ε) (c : Site m)
    {ω : Site m → t.Sample × t.Sample × (Site m₀ → t.Sample)}
    (hc : CapGood s t m Γ fun d => (ω d).1)
    (hb : BareGood s t m₀ Γ ε (ρ / (100 * ⌈κ⌉₊)) (pureNear ⌈ρ / 50⌉₊ c ω)) :
    let X := rowEnergy s t m c fun d => (ω d).1
    let Y := nearEnergy ⌈ρ⌉₊ s t m₀ 0 (pureNear ⌈ρ / 50⌉₊ c ω)
    let k := ⌈ρ / 50⌉₊
    let K₁ := fun i : ℕ => ⌈ρ / 4⌉₊ + i * (2 * ⌈ρ / (16 * ⌈κ⌉₊)⌉₊ + 100)
    ((∀ d ∈ rowMean_image (m₀ := m₀) m k c Set.univ, (ω d).1.1 ≠ 2) →
      |X - Y| ≤ 1728 * (ρ ^ 4 / ((min (100 * m₀) (100 * m) : ℕ) : ℝ) ^ 2) +
        64 * ((100 * m : ℕ) : ℝ) ^ 2 * (Γ * (100 * m₀ * q : ℕ) * ε)) ∧
    ∀ i < ⌈κ⌉₊, (∀ d ∈ rowMean_image m k c (ringTiles 100 q m₀ 0
        ((K₁ i : ℝ) - ⌈ρ / (16 * ⌈κ⌉₊)⌉₊) ((K₁ i : ℝ) + ⌈ρ / (16 * ⌈κ⌉₊)⌉₊)), (ω d).1.1 ≠ 2) →
      |X - Y| ≤ 40 * ρ ^ 2 +
        256 * ((100 * m : ℕ) : ℝ) ^ 2 * (Γ ^ 3 * ((100 * m₀ * q : ℕ) : ℝ) ^ 2 * ε) ^ 2 := by
  intro X Y k K₁
  obtain ⟨r1, r2, r3, -, r5, r6, r7, r8⟩ := rowMean_radii hκ hρ
  have hρ0 : 0 < ρ := lt_of_lt_of_le (by nlinarith) hρ
  have hk₀ : 2 * k + 2 ≤ m₀ := by
    have : ((2 * k + 2 : ℕ) : ℝ) ≤ m₀ := by
      push_cast at hm₀ ⊢
      linarith
    exact_mod_cast this
  have hk : 2 * k + 2 ≤ m := by
    have : ((2 * k + 2 : ℕ) : ℝ) ≤ m := by
      push_cast at hm ⊢
      linarith
    exact_mod_cast this
  have hn : (1 : ℝ) ≤ ⌈κ⌉₊ := by linarith [Nat.le_ceil κ]
  constructor
  · intro hw
    have hr : ρ / (100 * ⌈κ⌉₊) ≤ ⌈ρ⌉₊ :=
      (div_le_self hρ0.le (by linarith)).trans (Nat.le_ceil ρ)
    refine (row_agree hp hσ hk₀ hk r2 hε hr 0 c hb hc fun d hd => ?_).trans ?_
    · exact rowMean_near_eq hd (hw _ (rowMean_image_mem hd (Set.mem_univ d)))
    · refine add_le_add_left ?_ _
      have h1 : (⌈ρ⌉₊ : ℝ) ^ 4 ≤ (2 * ρ) ^ 4 := pow_le_pow_left₀ (Nat.cast_nonneg _) r3 4
      rw [mul_div_assoc']
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  · intro i hi hw
    obtain ⟨g1, g2⟩ := r8 i hi
    have hX := row_clean hp hσ hk₀ hk g1 r5 (r6.trans (Nat.le_add_right _ _)) hε r7 0 c hb hc
      fun d hd hd' => rowMean_near_eq hd (hw _ (rowMean_image_mem hd hd'))
    have hY := (rowEnergy_mem (t := t) hp.1 hσ.1 m₀ 0 ⌈ρ⌉₊ (pureNear k c ω)).2.1
    have hX0 := (rowEnergy_mem (t := t) hp.1 hσ.1 m c 0 fun d => (ω d).1).1.1
    have h1 : ((K₁ i : ℝ) + 1) ^ 2 ≤ ρ ^ 2 := pow_le_pow_left₀ (by positivity) g2 2
    have h2 : (⌈ρ⌉₊ : ℝ) ^ 2 ≤ (2 * ρ) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) r3 2
    have h3 : X ≤ 8 * ((K₁ i : ℝ) + 1) ^ 2 +
        256 * ((100 * m : ℕ) : ℝ) ^ 2 * (Γ ^ 3 * ((100 * m₀ * q : ℕ) : ℝ) ^ 2 * ε) ^ 2 := hX
    have h4 : 0 ≤ X := hX0
    have h5 : 0 ≤ Y := hY.1
    have h6 : Y ≤ 8 * (⌈ρ⌉₊ : ℝ) ^ 2 := hY.2
    have h7 : 0 ≤ 256 * ((100 * m : ℕ) : ℝ) ^ 2 *
        (Γ ^ 3 * ((100 * m₀ * q : ℕ) : ℝ) ^ 2 * ε) ^ 2 := by positivity
    rw [abs_le]
    constructor <;> nlinarith

/-- The row estimate of §63.3 [ss:localize:3]: `E |X_o - Y_o| ≤ C η` for every source, under the
product law of the coupling, with the pure sample read within `⌈ρ/50⌉` tiles of the source. -/
theorem row_couple (L D : ℝ) (hL : 0 < L) (hD : 0 < D) : ∃ D₁ C c₁ κ₀ : ℝ, 0 < D₁ ∧ 0 < C ∧
    0 < c₁ ∧ ∀ κ ρ : ℝ, κ₀ ≤ κ → ∀ (q m₀ m : ℕ) [NeZero q] [NeZero m₀] [NeZero m] (s : TileScale)
      (t : Tile 100 q) (ν : Measure ℝ), LocPrem L D₁ c₁ κ ρ m₀ m s t ν → ∀ c : Site m,
      ∫ ω, |rowEnergy s t m c (fun d => (ω d).1) -
          nearEnergy ⌈ρ⌉₊ s.pure t m₀ 0 (pureNear ⌈ρ / 50⌉₊ c ω)| ∂coupleLaw s t ν m₀ m ≤
        C * locError D κ ρ s.p' (100 * m₀) (100 * m) := by
  obtain ⟨B, D₁, κ₀, hB, hD₁, hκ₀, hgood⟩ := rowMean_good L D hL hD
  refine ⟨D₁, 1728, Real.exp (-(D + 2 * L + 11)), κ₀, hD₁, by norm_num, Real.exp_pos _,
    fun κ ρ hκ q m₀ m _ _ _ s t ν h c => ?_⟩
  obtain ⟨hg, hg₀⟩ := hgood _ κ ρ hκ q m₀ m s t ν h
  have k0 : 1000 ≤ κ := hκ₀.trans hκ
  have hκ0 : 0 < κ := by linarith
  have hp : 0 ≤ s.p ∧ s.p ≤ 1 := ⟨h.law.p_pos.le, rowMean_mark h.law⟩
  have hσ : 0 ≤ s.σ' ∧ s.σ' ≤ 1 := ⟨h.law.late_nonneg.2, h.str⟩
  have hδ : 0 ≤ s.p' := h.law.late_nonneg.1
  obtain ⟨r1, -, -, r4, -, -, -, -⟩ := rowMean_radii k0 h.rad
  have hρ1 : 1 ≤ ρ := le_trans (by nlinarith) h.rad
  have hρ0 : 0 < ρ := by linarith
  have hk₀ : 2 * ⌈ρ / 50⌉₊ < m₀ := by
    have h1 := h.rad₀
    have : ((2 * ⌈ρ / 50⌉₊ : ℕ) : ℝ) < m₀ := by
      push_cast at h1 ⊢
      linarith
    exact_mod_cast this
  have hk : 2 * ⌈ρ / 50⌉₊ < m := by
    have h1 := h.rad₁
    have : ((2 * ⌈ρ / 50⌉₊ : ℕ) : ℝ) < m := by
      push_cast at h1 ⊢
      linarith
    exact_mod_cast this
  have hμ := (coupleLaw_map (m₀ := m₀) h.law h.prob h.shift hk₀ hk).1
  obtain ⟨-, s2⟩ := rowMean_side h.side
  obtain ⟨-, s2₀⟩ := rowMean_side h.side₀
  have ev := rowMean_events (m₀ := m₀) h.law h.prob h.shift hk₀ hk c
    (fun w => ¬ CapGood s t m (Real.exp (B * κ)) w)
    (fun w => ¬ BareGood s t m₀ (Real.exp (B * κ))
      (Real.exp (-((4 * L + 3 * B + D + 17) * κ))) (ρ / (100 * ⌈κ⌉₊)) w)
  set Γ := Real.exp (B * κ) with hΓ
  set ε := Real.exp (-((4 * L + 3 * B + D + 17) * κ)) with hε
  set k : ℕ := ⌈ρ / 50⌉₊
  set w₁ : ℕ := ⌈ρ / (16 * ⌈κ⌉₊)⌉₊ with hw₁
  set K₁ : ℕ → ℕ := fun i => ⌈ρ / 4⌉₊ + i * (2 * w₁ + 100) with hK₁
  let T : Fin ⌈κ⌉₊ → Finset (Site m) := fun i => rowMean_image m k c
    (ringTiles 100 q m₀ 0 ((K₁ i : ℝ) - w₁) ((K₁ i : ℝ) + w₁))
  let B₁ : Set (Site m → t.Sample × t.Sample × (Site m₀ → t.Sample)) :=
    {ω | ¬ CapGood s t m Γ fun d => (ω d).1}
  let B₂ : Set (Site m → t.Sample × t.Sample × (Site m₀ → t.Sample)) :=
    {ω | ¬ BareGood s t m₀ Γ ε (ρ / (100 * ⌈κ⌉₊)) (pureNear k c ω)}
  let B₃ : Set (Site m → t.Sample × t.Sample × (Site m₀ → t.Sample)) :=
    {ω | ∀ i, ∃ d ∈ T i, (ω d).1.1 = 2}
  let S : Set (Site m → t.Sample × t.Sample × (Site m₀ → t.Sample)) :=
    {ω | ∀ _ : Fin 1, ∃ d ∈ rowMean_image (m₀ := m₀) m k c Set.univ, (ω d).1.1 = 2}
  have hρ2 : ρ ^ 2 * s.p' ≤ Real.exp (-(D + 2 * L + 11)) := by
    refine le_trans ?_ h.rare
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hρ1 (by norm_num)) hδ
  have p3 : (coupleLaw s t ν m₀ m).real B₃ ≤ Real.exp (-((D + 2 * L + 11) * κ)) := by
    refine (rowMean_hit h.law h.prob h.shift hk₀ hk T (fun i j hij => ?_)
      (fun i => rowMean_image_card k c _)).trans ?_
    · exact rowMean_image_disjoint hk₀ hk c
        (rowMean_rings _ _ fun e => hij (Fin.ext e))
    · refine (pow_le_pow_left₀ (by positivity)
        ((mul_le_mul_of_nonneg_right r4 hδ).trans hρ2) _).trans ?_
      rw [← Real.exp_natCast_mul]
      refine Real.exp_le_exp.2 ?_
      have := mul_le_mul_of_nonneg_left (Nat.le_ceil κ) (show 0 ≤ D + 2 * L + 11 by linarith)
      linarith
  have pS : (coupleLaw s t ν m₀ m).real S ≤ ρ ^ 2 * s.p' := by
    refine (rowMean_hit h.law h.prob h.shift hk₀ hk (fun _ : Fin 1 => _)
      (fun i j hij => absurd (Subsingleton.elim i j) hij)
      (fun i => rowMean_image_card k c _)).trans ?_
    rw [pow_one]
    exact mul_le_mul_of_nonneg_right r4 hδ
  have pB : (coupleLaw s t ν m₀ m).real (B₁ ∪ B₂ ∪ B₃) ≤
      3 * Real.exp (-((D + 2 * L + 11) * κ)) := by
    have h1 := measureReal_union_le (μ := coupleLaw s t ν m₀ m) (B₁ ∪ B₂) B₃
    have h2 := measureReal_union_le (μ := coupleLaw s t ν m₀ m) B₁ B₂
    have h3 : (coupleLaw s t ν m₀ m).real B₁ ≤ _ := ev.1.trans hg
    have h4 : (coupleLaw s t ν m₀ m).real B₂ ≤ _ := ev.2.trans hg₀
    linarith
  have t1 : 64 * ((100 * m : ℕ) : ℝ) ^ 2 * (Γ * (100 * m₀ * q : ℕ) * ε) ≤
      Real.exp (-(D * κ)) / 10 := by
    have h0 := h.side₀
    calc 64 * ((100 * m : ℕ) : ℝ) ^ 2 * (Γ * (100 * m₀ * q : ℕ) * ε)
        ≤ 64 * Real.exp (2 * L * κ) * (Γ * Real.exp (L * κ) * ε) := by gcongr
      _ = 64 * Real.exp (2 * L * κ + (B * κ + L * κ + -((4 * L + 3 * B + D + 17) * κ))) := by
          rw [hΓ, hε, Real.exp_add, Real.exp_add, Real.exp_add, mul_assoc]
      _ ≤ _ := rowMean_exp k0 (by nlinarith [mul_pos hL hκ0, mul_pos hB hκ0]) (by norm_num)
  have t2 : 256 * ((100 * m : ℕ) : ℝ) ^ 2 * (Γ ^ 3 * ((100 * m₀ * q : ℕ) : ℝ) ^ 2 * ε) ^ 2 ≤
      Real.exp (-(D * κ)) / 10 := by
    have h0 := h.side₀
    calc 256 * ((100 * m : ℕ) : ℝ) ^ 2 * (Γ ^ 3 * ((100 * m₀ * q : ℕ) : ℝ) ^ 2 * ε) ^ 2
        ≤ 256 * Real.exp (2 * L * κ) * (Γ ^ 3 * Real.exp (L * κ) ^ 2 * ε) ^ 2 := by gcongr
      _ = 256 * Real.exp (2 * L * κ + (2 : ℕ) * ((3 : ℕ) * (B * κ) + (2 : ℕ) * (L * κ) +
            -((4 * L + 3 * B + D + 17) * κ))) := by
          rw [hΓ, hε, Real.exp_add, Real.exp_natCast_mul, Real.exp_add, Real.exp_add,
            Real.exp_natCast_mul, Real.exp_natCast_mul, mul_assoc]
      _ ≤ _ := by
          refine rowMean_exp k0 ?_ (by norm_num)
          push_cast
          nlinarith [mul_pos hL hκ0, mul_pos hB hκ0, mul_pos hD hκ0]
  have t3 : Real.exp (2 * L * κ) * (3 * Real.exp (-((D + 2 * L + 11) * κ))) ≤
      Real.exp (-(D * κ)) / 10 := by
    have e1 : Real.exp (2 * L * κ) * (3 * Real.exp (-((D + 2 * L + 11) * κ))) =
        3 * Real.exp (-((D + 11) * κ)) := by
      rw [mul_left_comm, ← Real.exp_add]
      exact congrArg (fun z => 3 * Real.exp z) (by ring)
    rw [e1]
    exact rowMean_exp k0 (by nlinarith) (by norm_num)
  have hE := Real.exp_pos (-(D * κ))
  set Q : ℝ := ρ ^ 4 / ((min (100 * m₀) (100 * m) : ℕ) : ℝ) ^ 2 with hQ
  have hQ0 : 0 ≤ Q := by positivity
  have key := rowMean_integral_le (coupleLaw s t ν m₀ m)
    (f := fun ω => |rowEnergy s t m c (fun d => (ω d).1) -
      nearEnergy ⌈ρ⌉₊ s.pure t m₀ 0 (pureNear k c ω)|)
    (a := 1728 * Q + 2 * (Real.exp (-(D * κ)) / 10)) (A := Real.exp (2 * L * κ))
    (A' := 40 * ρ ^ 2) (B := B₁ ∪ B₂ ∪ B₃) (E := S) (fun ω => abs_nonneg _) (by positivity)
    (by positivity) (by positivity) pB pS (fun ω => ?_) (fun ω hω => ?_) (fun ω hω hωS => ?_)
  · refine key.trans ?_
    have e1 : locError D κ ρ s.p' (100 * m₀) (100 * m) =
        Real.exp (-(D * κ)) + Q + s.p' * ρ ^ 4 := rfl
    have e2 : 0 ≤ s.p' * ρ ^ 4 := by positivity
    rw [e1]
    nlinarith
  · rw [rowMean_pure_near]
    have h1 := (rowEnergy_mem (t := t) hp.1 hσ.1 m c 0 fun d => (ω d).1).1
    have h2 := (rowEnergy_mem (t := t) hp.1 hσ.1 m₀ 0 ⌈ρ⌉₊ (pureNear k c ω))
    rw [abs_le]
    constructor <;> linarith [h1.1, h1.2, h2.1.2, h2.2.1.1, h2.2.2]
  · rw [rowMean_pure_near]
    simp only [Set.mem_union, not_or] at hω
    obtain ⟨⟨h1, h2⟩, h3⟩ := hω
    have h4 := (rowMean_pointwise hp hσ k0 h.rad h.rad₀ h.rad₁ (Real.exp_pos _).le c
      (not_not.1 h1) (not_not.1 h2)).2
    have h5 : ¬ ∀ i, ∃ d ∈ T i, (ω d).1.1 = 2 := h3
    push Not at h5
    obtain ⟨i, hi⟩ := h5
    have h6 := h4 i i.isLt hi
    linarith
  · rw [rowMean_pure_near]
    simp only [Set.mem_union, not_or] at hω
    obtain ⟨⟨h1, h2⟩, -⟩ := hω
    have h4 := (rowMean_pointwise hp hσ k0 h.rad h.rad₀ h.rad₁ (Real.exp_pos _).le c
      (not_not.1 h1) (not_not.1 h2)).1
    have h5 := h4 fun d hd hd2 => hωS fun _ => ⟨d, hd, hd2⟩
    linarith

/-- The restricted pure rows of two sources use disjoint coordinates of the coupling when the
sources are more than `2k` tiles apart, §63.4 [ss:localize:4]: `Y_o` depends on the entries within
`k` of the source only. -/
theorem nearEnergy_local {b q : ℕ} [NeZero b] [NeZero q] {s : TileScale} {t : Tile b q}
    {k K m₀ m : ℕ} [NeZero m₀] [NeZero m] (hk₀ : 2 * k < m₀) (hk : 2 * k < m) (c : Site m)
    {ω ω' : Site m → t.Sample × t.Sample × (Site m₀ → t.Sample)}
    (h : ∀ d, torusDist d c ≤ k → ω d = ω' d) :
    nearEnergy K s t m₀ 0 (pureNear k c ω) = nearEnergy K s t m₀ 0 (pureNear k c ω') := by
  have e : pureNear (m₀ := m₀) k c ω = pureNear k c ω' := by
    funext d
    unfold pureNear
    split_ifs with hd
    · rw [h _ ((nearMap_inv 0 c hk₀ hk hd).1.trans_le hd)]
    · have h0 : torusDist c c = 0 := by simp [torusDist, cyclicDist]
      rw [h c (h0.trans_le (Nat.zero_le k))]
  rw [e]

end AndersonEdge
