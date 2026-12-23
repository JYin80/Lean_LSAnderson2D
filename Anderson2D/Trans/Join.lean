module

public import Anderson2D.Sharp.SpectralEntry
public import Anderson2D.Trans.Scale
public import Anderson2D.Return.AfterJump
public import Anderson2D.Unif.Uniform

/-!
# The two ranges of the test energy

The outputs of §33 and of §34 as statements on their ranges of the test energy, and their union.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory Filter Topology
open Anderson2D Anderson2D.Flow Anderson2D.Grid
open Anderson2D.Sharp Anderson2D.Forest
open Anderson2D.Probe Anderson2D.Free
open Anderson2D.Native Anderson2D.Inner
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace Anderson2D.Trans

/-- The conclusion of `SharpEntryHyp κ` for the test energies `|E| ≤
3D^{−.003}`. -/
def CentralEntryHyp (κ : ℝ) : Prop :=
  ∃ cκ Cκ : ℝ, 0 < cκ ∧ cκ ≤ Cκ ∧
  ∃ qg Cent Cm ρ₀ b B κm κp : ℝ, 0 ≤ qg ∧ qg < 1 ∧ 0 ≤ Cent ∧ 0 < ρ₀ ∧ ρ₀ ≤ 1 / 16 ∧
    0 < b ∧ b ≤ B ∧ 0 < κm ∧ κm ≤ κp ∧
  ∃ m₀ : ℕ, ∀ m' : ℕ, m₀ ≤ m' → ∃ Cm' : ℝ, ∀ ε R : ℝ, 0 < ε → 0 < R → ∃ M₀ : ℝ,
  ∀ M : ℝ, M₀ ≤ M → ∀ E : ℝ, |E| ≤ 4 - κ / 2 → CenEnergy M E →
  ∃ Y : ℝ, cκ ≤ Y ∧ Y ≤ Cκ * Real.log M ∧ cκ * height M E ≤ Y ∧ Y ≤ Cκ * height M E ∧
  ∃ j : ℝ, R * Real.log M ≤ j ∧ j ≤ Cκ * lastTime M ∧
  ∀ (L : ℕ) [NeZero L], L = hostSide .transmission M →
  ∃ (m : ℂ) (G : Spatial.CellGrid L) (S : Set (Site L → ℝ)), MeasurableSet S ∧
    (∀ v ∈ S, SharpData (ctNative Y E v) (Y / Transmission.trialMass M) j qg Cent Cm ρ₀ ε b B κm
      κp m G m' Cm') ∧
    (Measure.pi fun _ : Site L => gaussianReal 0
        (Real.toNNReal ((1 - Real.exp (-j) / Y) / Transmission.trialMass M))) Sᶜ ≤
      ENNReal.ofReal (((L : ℝ) ^ 2) ^ (-60 : ℝ))

/-- The conclusion of `SharpSpectralHyp κ a` for the test energies `|u| ≤
3D^{−.003}`. -/
def CentralSpectralHyp (κ a : ℝ) : Prop :=
  ∃ cκ Cκ : ℝ, 0 < cκ ∧ cκ ≤ Cκ ∧
  ∃ qg Cent Cm ρ₀ bm B κm κp : ℝ, 0 ≤ qg ∧ qg < 1 ∧ 0 ≤ Cent ∧ 0 < ρ₀ ∧ ρ₀ ≤ 1 / 16 ∧
    0 < bm ∧ bm ≤ B ∧ 0 < κm ∧ κm ≤ κp ∧
  ∃ m₀ : ℕ, ∀ m' : ℕ, m₀ ≤ m' → ∃ Cm' : ℝ, ∀ ε : ℝ, 0 < ε → ∃ b₁ : ℝ, 0 < b₁ ∧
  ∀ b : ℝ, 0 < b → b ≤ b₁ → ∀ R : ℝ, 0 < R → ∃ M₀ : ℝ,
  ∀ M : ℝ, M₀ ≤ M → ∀ E ∈ bulk κ, ∀ u : ℝ, |u| ≤ 4 - κ / 2 → |u - E| ≤ 2 * (a + 1) / scale M E →
    CenEnergy M u →
  ∃ Y : ℝ, cκ ≤ Y ∧ cκ * height M u ≤ Y ∧ Y ≤ Cκ * height M u ∧
  ∃ j : ℝ, R * Real.log M ≤ j ∧ j ≤ Cκ * lastTime M ∧
  ∀ (L : ℕ) [NeZero L], L = hostSide (.spectral b E) M →
  ∃ (m : ℂ) (G : Spatial.CellGrid L) (S : Set (Site L → ℝ)), MeasurableSet S ∧
    (∀ v ∈ S, SharpData (ctNative Y u v) (Y / trialMassOf (.spectral b E) M) j qg Cent Cm ρ₀ ε
      bm B κm κp m G m' Cm') ∧
    (Measure.pi fun _ : Site L => gaussianReal 0
        (Real.toNNReal ((1 - Real.exp (-j) / Y) / trialMassOf (.spectral b E) M))) Sᶜ ≤
      ENNReal.ofReal (((L : ℝ) ^ 2) ^ (-60 : ℝ))

/-- The conclusion of `SharpEntryHyp κ` for the energies `|E| ≥ ½D^{−.003}`. -/
def ShortEntryHyp (κ : ℝ) : Prop :=
  ∃ cκ Cκ : ℝ, 0 < cκ ∧ cκ ≤ Cκ ∧
  ∃ qg Cent Cm ρ₀ b B κm κp : ℝ, 0 ≤ qg ∧ qg < 1 ∧ 0 ≤ Cent ∧ 0 < ρ₀ ∧ ρ₀ ≤ 1 / 16 ∧
    0 < b ∧ b ≤ B ∧ 0 < κm ∧ κm ≤ κp ∧
  ∃ m₀ : ℕ, ∀ m' : ℕ, m₀ ≤ m' → ∃ Cm' : ℝ, ∀ ε R : ℝ, 0 < ε → 0 < R → ∃ M₀ : ℝ,
  ∀ M : ℝ, M₀ ≤ M → ∀ E : ℝ, |E| ≤ 4 - κ / 2 → TrnEnergy κ M E →
  ∃ Y : ℝ, cκ ≤ Y ∧ Y ≤ Cκ * Real.log M ∧ cκ * height M E ≤ Y ∧ Y ≤ Cκ * height M E ∧
  ∃ j : ℝ, R * Real.log M ≤ j ∧ j ≤ Cκ * lastTime M ∧
  ∀ (L : ℕ) [NeZero L], L = hostSide .transmission M →
  ∃ (m : ℂ) (G : Spatial.CellGrid L) (S : Set (Site L → ℝ)), MeasurableSet S ∧
    (∀ v ∈ S, SharpData (ctNative Y E v) (Y / Transmission.trialMass M) j qg Cent Cm ρ₀ ε b B κm
      κp m G m' Cm') ∧
    (Measure.pi fun _ : Site L => gaussianReal 0
        (Real.toNNReal ((1 - Real.exp (-j) / Y) / Transmission.trialMass M))) Sᶜ ≤
      ENNReal.ofReal (((L : ℝ) ^ 2) ^ (-60 : ℝ))

/-- The conclusion of `SharpSpectralHyp κ a` for the test energies `|u| ≥ ½D^{−.003}`. -/
def ShortSpectralHyp (κ a : ℝ) : Prop :=
  ∃ cκ Cκ : ℝ, 0 < cκ ∧ cκ ≤ Cκ ∧
  ∃ qg Cent Cm ρ₀ bm B κm κp : ℝ, 0 ≤ qg ∧ qg < 1 ∧ 0 ≤ Cent ∧ 0 < ρ₀ ∧ ρ₀ ≤ 1 / 16 ∧
    0 < bm ∧ bm ≤ B ∧ 0 < κm ∧ κm ≤ κp ∧
  ∃ m₀ : ℕ, ∀ m' : ℕ, m₀ ≤ m' → ∃ Cm' : ℝ, ∀ ε : ℝ, 0 < ε → ∃ b₁ : ℝ, 0 < b₁ ∧
  ∀ b : ℝ, 0 < b → b ≤ b₁ → ∀ R : ℝ, 0 < R → ∃ M₀ : ℝ,
  ∀ M : ℝ, M₀ ≤ M → ∀ E ∈ bulk κ, ∀ u : ℝ, |u| ≤ 4 - κ / 2 → |u - E| ≤ 2 * (a + 1) / scale M E →
    TrnEnergy κ M u →
  ∃ Y : ℝ, cκ ≤ Y ∧ cκ * height M u ≤ Y ∧ Y ≤ Cκ * height M u ∧
  ∃ j : ℝ, R * Real.log M ≤ j ∧ j ≤ Cκ * lastTime M ∧
  ∀ (L : ℕ) [NeZero L], L = hostSide (.spectral b E) M →
  ∃ (m : ℂ) (G : Spatial.CellGrid L) (S : Set (Site L → ℝ)), MeasurableSet S ∧
    (∀ v ∈ S, SharpData (ctNative Y u v) (Y / trialMassOf (.spectral b E) M) j qg Cent Cm ρ₀ ε
      bm B κm κp m G m' Cm') ∧
    (Measure.pi fun _ : Site L => gaussianReal 0
        (Real.toNNReal ((1 - Real.exp (-j) / Y) / trialMassOf (.spectral b E) M))) Sᶜ ≤
      ENNReal.ofReal (((L : ℝ) ^ 2) ^ (-60 : ℝ))

/-- The data (23.4)–(23.6) are monotone in all their constants. -/
theorem sharpData_mono {L : ℕ} [NeZero L] {H0 : Matrix (Site L) (Site L) ℂ}
    {γ j q Ce Cm ρ e b B κm κp q' Ce' Cm' ρ' e' b' B' κm' κp' : ℝ} {m : ℂ}
    {G : Spatial.CellGrid L} {k : ℕ} {Ck Ck' : ℝ} (hγ : 0 < γ) (hj : 0 ≤ j) (hq0 : 0 ≤ q)
    (hq : q ≤ q') (hCe : Ce ≤ Ce') (hCm : Cm ≤ Cm') (hρ : ρ ≤ ρ') (he : e ≤ e') (hb : b' ≤ b)
    (hB : B ≤ B') (hκm : κm' ≤ κm) (hκp : κp ≤ κp') (hCk : Ck ≤ Ck')
    (h : SharpData H0 γ j q Ce Cm ρ e b B κm κp m G k Ck) :
    SharpData H0 γ j q' Ce' Cm' ρ' e' b' B' κm' κp' m G k Ck' := by
  obtain ⟨h0, ⟨h1, h2, ⟨h3, h4, h5⟩, h6, h7, h8⟩, h9, h10⟩ := h
  set d := stateData' H0 0 γ ((0 : Site L → ℝ), j) with hd
  have hell : 0 ≤ ellOf d := by unfold ellOf; positivity
  have hmass : ∀ a, 0 ≤ d.mass a := fun a => by
    change 0 ≤ remVar γ j / (1 / γ) * (rootField' H0 0 γ ((0 : Site L → ℝ), j) a).im ^ 2
    unfold remVar
    positivity
  have hw : ∀ (p : ℝ) (x : Site L → ℂ), 0 ≤ wNorm p d.mass x := fun p x =>
    Real.rpow_nonneg (Finset.sum_nonneg fun a _ =>
      mul_nonneg (Real.rpow_nonneg (hmass a) _) (Real.rpow_nonneg (norm_nonneg _) _)) _
  refine ⟨h0, ⟨fun x => (h1 x).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hq0 hq 2)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _)), fun a => ⟨(h2 a).1, (h2 a).2.trans ?_⟩,
      ⟨h3.trans hCm, h4, Unif.uniform_empErr_mono hρ he hell h5⟩, ?_, fun f => ?_,
      fun i hi => (h8 i hi).trans hCe⟩, h9.trans hCk, fun S hS I x => (h10 S hS I x).trans
      (mul_le_mul_of_nonneg_right hCk (hw _ _))⟩
  · exact mul_le_mul (Real.exp_le_exp.2 hCe) (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hCe hj))
      (Real.exp_pos _).le (Real.exp_pos _).le
  · have key : ∀ {K : ℕ} (cz : ZMod L → Fin K), Spatial.ArcComparable cz κm κp (ellOf d) →
        Spatial.ArcComparable cz κm' κp' (ellOf d) := fun cz hz i => by
      obtain ⟨a, len, z1, z2, z3, z4, z5⟩ := hz i
      exact ⟨a, len, z1, z2, z3, z4.imp_left (mul_le_mul_of_nonneg_right hκm hell).trans,
        z5.trans (mul_le_mul_of_nonneg_right hκp hell)⟩
    exact ⟨key _ h6.1, key _ h6.2⟩
  · have hf := Return.afterJump_form_nonneg G d.mass f hmass
    exact ⟨(mul_le_mul_of_nonneg_right hb hf).trans (h7 f).1,
      (h7 f).2.trans (mul_le_mul_of_nonneg_right hB hf)⟩

/-- The two ranges join to the transmission output. -/
theorem sharp_of_ranges {κ : ℝ} (hc : CentralEntryHyp κ) (hs : ShortEntryHyp κ) :
    SharpEntryHyp κ := by
  obtain ⟨c, C, a1, a2, q, Ce, Cm, ρ, b, B, km, kp, a3, a4, a5, a6, a7, a8, a9, a10, a11, m₀,
    hc⟩ := hc
  obtain ⟨c', C', b1, b2, q', Ce', Cm', ρ', b', B', km', kp', b3, b4, b5, b6, b7, b8, b9, b10, b11,
    m₀', hs⟩ := hs
  refine ⟨min c c', max C C', lt_min a1 b1, (min_le_left _ _).trans (a2.trans (le_max_left _ _)),
    max q q', max Ce Ce', max Cm Cm', max ρ ρ', min b b', max B B', min km km', max kp kp',
    a3.trans (le_max_left _ _), max_lt a4 b4, a5.trans (le_max_left _ _),
    a6.trans_le (le_max_left _ _), max_le a7 b7, lt_min a8 b8,
    (min_le_left _ _).trans (a9.trans (le_max_left _ _)), lt_min a10 b10,
    (min_le_left _ _).trans (a11.trans (le_max_left _ _)), max m₀ m₀', fun m' hm => ?_⟩
  obtain ⟨K, hc⟩ := hc m' ((le_max_left _ _).trans hm)
  obtain ⟨K', hs⟩ := hs m' ((le_max_right _ _).trans hm)
  refine ⟨max K K', fun ε R hε hR => ?_⟩
  obtain ⟨M₀, hc⟩ := hc ε R hε hR
  obtain ⟨M₀', hs⟩ := hs ε R hε hR
  refine ⟨max (max M₀ M₀') 1, fun M hM E hE => ?_⟩
  have hM1 : 1 ≤ M := (le_max_right _ _).trans hM
  have hΛ : 0 ≤ Real.log M := Real.log_nonneg hM1
  have hh : 0 ≤ height M E := by
    have := le_max_right (Real.log (1 / (|E| + M⁻¹))) 0
    unfold height
    linarith
  have hT : 0 ≤ lastTime M := mul_nonneg (by linarith) (Real.rpow_nonneg (Real.rpow_nonneg
    (by linarith) _) _)
  have hη : 0 < Transmission.trialMass M := by
    unfold Transmission.trialMass Transmission.etaF; positivity
  have hp : ∀ x y z : ℝ, x ≤ y → 0 ≤ z → x * z ≤ y * z := fun _ _ _ h h' =>
    mul_le_mul_of_nonneg_right h h'
  rcases cen_or_trn (by linarith : 0 < M) hE with h | h
  · obtain ⟨Y, y1, y2, y3, y4, j, j1, j2, H⟩ :=
      hc M ((le_max_left _ _).trans ((le_max_left _ _).trans hM)) E hE h
    refine ⟨Y, (min_le_left _ _).trans y1, y2.trans (hp _ _ _ (le_max_left _ _) hΛ),
      (hp _ _ _ (min_le_left _ _) hh).trans y3, y4.trans (hp _ _ _ (le_max_left _ _) hh), j, j1,
      j2.trans (hp _ _ _ (le_max_left _ _) hT), fun L _ hL => ?_⟩
    obtain ⟨m, G, S, s1, s2, s3⟩ := H L hL
    exact ⟨m, G, S, s1, fun v hv => sharpData_mono (div_pos (by linarith) hη)
      ((mul_nonneg hR.le hΛ).trans j1) a3 (le_max_left _ _) (le_max_left _ _) (le_max_left _ _)
      (le_max_left _ _) le_rfl (min_le_left _ _) (le_max_left _ _) (min_le_left _ _)
      (le_max_left _ _) (le_max_left _ _) (s2 v hv), s3⟩
  · obtain ⟨Y, y1, y2, y3, y4, j, j1, j2, H⟩ :=
      hs M ((le_max_right _ _).trans ((le_max_left _ _).trans hM)) E hE h
    refine ⟨Y, (min_le_right _ _).trans y1, y2.trans (hp _ _ _ (le_max_right _ _) hΛ),
      (hp _ _ _ (min_le_right _ _) hh).trans y3, y4.trans (hp _ _ _ (le_max_right _ _) hh), j, j1,
      j2.trans (hp _ _ _ (le_max_right _ _) hT), fun L _ hL => ?_⟩
    obtain ⟨m, G, S, s1, s2, s3⟩ := H L hL
    exact ⟨m, G, S, s1, fun v hv => sharpData_mono (div_pos (by linarith) hη)
      ((mul_nonneg hR.le hΛ).trans j1) b3 (le_max_right _ _) (le_max_right _ _) (le_max_right _ _)
      (le_max_right _ _) le_rfl (min_le_right _ _) (le_max_right _ _) (min_le_right _ _)
      (le_max_right _ _) (le_max_right _ _) (s2 v hv), s3⟩

/-- The two ranges join to the spectral output, at `u ≠ E`. -/
theorem sharp_of_ranges_spectral {κ a : ℝ} (hc : CentralSpectralHyp κ a)
    (hs : ShortSpectralHyp κ a) : SharpSpectralHyp κ a := by
  obtain ⟨c, C, a1, a2, q, Ce, Cm, ρ, b, B, km, kp, a3, a4, a5, a6, a7, a8, a9, a10, a11, m₀,
    hc⟩ := hc
  obtain ⟨c', C', b1, b2, q', Ce', Cm', ρ', b', B', km', kp', b3, b4, b5, b6, b7, b8, b9, b10, b11,
    m₀', hs⟩ := hs
  refine ⟨min c c', max C C', lt_min a1 b1, (min_le_left _ _).trans (a2.trans (le_max_left _ _)),
    max q q', max Ce Ce', max Cm Cm', max ρ ρ', min b b', max B B', min km km', max kp kp',
    a3.trans (le_max_left _ _), max_lt a4 b4, a5.trans (le_max_left _ _),
    a6.trans_le (le_max_left _ _), max_le a7 b7, lt_min a8 b8,
    (min_le_left _ _).trans (a9.trans (le_max_left _ _)), lt_min a10 b10,
    (min_le_left _ _).trans (a11.trans (le_max_left _ _)), max m₀ m₀', fun m' hm => ?_⟩
  obtain ⟨K, hc⟩ := hc m' ((le_max_left _ _).trans hm)
  obtain ⟨K', hs⟩ := hs m' ((le_max_right _ _).trans hm)
  refine ⟨max K K', fun ε hε => ?_⟩
  obtain ⟨β, hβ, hc⟩ := hc ε hε
  obtain ⟨β', hβ', hs⟩ := hs ε hε
  refine ⟨min β β', lt_min hβ hβ', fun b₀ hb₀ hb₁ R hR => ?_⟩
  obtain ⟨M₀, hc⟩ := hc b₀ hb₀ (hb₁.trans (min_le_left _ _)) R hR
  obtain ⟨M₀', hs⟩ := hs b₀ hb₀ (hb₁.trans (min_le_right _ _)) R hR
  refine ⟨max (max M₀ M₀') 1, fun M hM E hE u hu huE => ?_⟩
  have hM1 : 1 ≤ M := (le_max_right _ _).trans hM
  have hΛ : 0 ≤ Real.log M := Real.log_nonneg hM1
  have hh : 0 ≤ height M u := by
    have := le_max_right (Real.log (1 / (|u| + M⁻¹))) 0
    unfold height
    linarith
  have hT : 0 ≤ lastTime M := mul_nonneg (by linarith) (Real.rpow_nonneg (Real.rpow_nonneg
    (by linarith) _) _)
  have hη : 0 < trialMassOf (.spectral b₀ E) M := by
    unfold trialMassOf excessVar; positivity
  have hp : ∀ x y z : ℝ, x ≤ y → 0 ≤ z → x * z ≤ y * z := fun _ _ _ h h' =>
    mul_le_mul_of_nonneg_right h h'
  rcases cen_or_trn (by linarith : 0 < M) hu with h | h
  · obtain ⟨Y, y1, y3, y4, j, j1, j2, H⟩ :=
      hc M ((le_max_left _ _).trans ((le_max_left _ _).trans hM)) E hE u hu huE h
    refine ⟨Y, (min_le_left _ _).trans y1,
      (hp _ _ _ (min_le_left _ _) hh).trans y3, y4.trans (hp _ _ _ (le_max_left _ _) hh), j, j1,
      j2.trans (hp _ _ _ (le_max_left _ _) hT), fun L _ hL => ?_⟩
    obtain ⟨m, G, S, s1, s2, s3⟩ := H L hL
    exact ⟨m, G, S, s1, fun v hv => sharpData_mono (div_pos (by linarith) hη)
      ((mul_nonneg hR.le hΛ).trans j1) a3 (le_max_left _ _) (le_max_left _ _) (le_max_left _ _)
      (le_max_left _ _) le_rfl (min_le_left _ _) (le_max_left _ _) (min_le_left _ _)
      (le_max_left _ _) (le_max_left _ _) (s2 v hv), s3⟩
  · obtain ⟨Y, y1, y3, y4, j, j1, j2, H⟩ :=
      hs M ((le_max_right _ _).trans ((le_max_left _ _).trans hM)) E hE u hu huE h
    refine ⟨Y, (min_le_right _ _).trans y1,
      (hp _ _ _ (min_le_right _ _) hh).trans y3, y4.trans (hp _ _ _ (le_max_right _ _) hh), j, j1,
      j2.trans (hp _ _ _ (le_max_right _ _) hT), fun L _ hL => ?_⟩
    obtain ⟨m, G, S, s1, s2, s3⟩ := H L hL
    exact ⟨m, G, S, s1, fun v hv => sharpData_mono (div_pos (by linarith) hη)
      ((mul_nonneg hR.le hΛ).trans j1) b3 (le_max_right _ _) (le_max_right _ _) (le_max_right _ _)
      (le_max_right _ _) le_rfl (min_le_right _ _) (le_max_right _ _) (min_le_right _ _)
      (le_max_right _ _) (le_max_right _ _) (s2 v hv), s3⟩

end Anderson2D.Trans
