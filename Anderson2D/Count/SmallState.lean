module

public import Anderson2D.Count.Restriction
public import Anderson2D.Count.Finite
public import Anderson2D.Spectral.Measurable

/-!
# Small states

Balls of radius at most `e^P` are small against `V^{2/3}` when `L ≥ M⁴ e^{64 P}`; and if the
center-row estimate (48.5) [win:physical] fails with outer probability at most `2 V^{-60}` at
every energy of the window, then the expected count of states with half-mass radius at most
`e^{c_- K_v}` per site is at most `3 V^{-28}`: (48.8) [win:smallmass] through (48.6) [win:bad]
and the atom bound (48.7) [win:atom].
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix

noncomputable section

namespace Anderson2D

/-! ### The size of a ball -/

/-- At most `2 n + 1` points of a cycle are within cyclic distance `n` of a given point. -/
private theorem smallState_card_cyclic {l : ℕ} [NeZero l] (b : ZMod l) (n : ℕ) :
    (Finset.univ.filter fun a : ZMod l => cyclicDist a b ≤ n).card ≤ 2 * n + 1 := by
  have hsub : (Finset.univ.filter fun a : ZMod l => cyclicDist a b ≤ n) ⊆
      (Finset.range (2 * n + 1)).image fun k : ℕ => b + (k : ZMod l) - (n : ZMod l) := by
    intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, cyclicDist, min_le_iff] at ha
    rw [Finset.mem_image]
    rcases ha with h | h
    · refine ⟨(a - b).val + n, Finset.mem_range.2 (by omega), ?_⟩
      push_cast [ZMod.natCast_zmod_val]
      ring
    · refine ⟨n - (b - a).val, Finset.mem_range.2 (by omega), ?_⟩
      rw [Nat.cast_sub h, ZMod.natCast_zmod_val]
      ring
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans_eq (Finset.card_range _))

/-- A closed max-distance ball of radius `r ≥ 0` has at most `(2 r + 1)²` sites. -/
private theorem smallState_card_ball {l : ℕ} [NeZero l] (z : Site l) {r : ℝ} (hr : 0 ≤ r) :
    ((torusBall z r).card : ℝ) ≤ (2 * r + 1) ^ 2 := by
  have hsub : torusBall z r ⊆
      (Finset.univ.filter fun a => cyclicDist a z.1 ≤ ⌊r⌋₊) ×ˢ
        (Finset.univ.filter fun a => cyclicDist a z.2 ≤ ⌊r⌋₊) := by
    intro y hy
    simp only [torusBall, Finset.mem_filter, Finset.mem_univ, true_and] at hy
    have h := Nat.le_floor hy
    simp only [torusDist, max_le_iff] at h
    simpa only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] using h
  have hn : (torusBall z r).card ≤ (2 * ⌊r⌋₊ + 1) * (2 * ⌊r⌋₊ + 1) :=
    (Finset.card_le_card hsub).trans (by
      rw [Finset.card_product]
      exact Nat.mul_le_mul (smallState_card_cyclic _ _) (smallState_card_cyclic _ _))
  calc ((torusBall z r).card : ℝ) ≤ (((2 * ⌊r⌋₊ + 1) * (2 * ⌊r⌋₊ + 1) : ℕ) : ℝ) := by
        exact_mod_cast hn
    _ ≤ (2 * r + 1) ^ 2 := by
      have := Nat.floor_le hr
      push_cast
      rw [sq]
      gcongr

/-- Row R7: a closed ball of radius at most `e^P` times `V^{-2/3}` is at most `1/6` when
`L ≥ M⁴ e^{64 P}` and `M ≥ 3`. -/
theorem smallState_ball_le {l : ℕ} [NeZero l] {M P r L : ℝ} (hM : 3 ≤ M) (hP : 0 ≤ P)
    (hr : r ≤ Real.exp P) (hL : M ^ 4 * Real.exp (64 * P) ≤ L) (z : Site l) :
    ((torusBall z r).card : ℝ) * (L ^ 2) ^ (-(2 / 3) : ℝ) ≤ 1 / 6 := by
  have he : 1 ≤ Real.exp P := Real.one_le_exp hP
  have hsub : torusBall z r ⊆ torusBall z (Real.exp P) := by
    intro y hy
    simp only [torusBall, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    exact hy.trans hr
  have hcard : ((torusBall z r).card : ℝ) ≤ 9 * Real.exp P ^ 2 := by
    calc ((torusBall z r).card : ℝ) ≤ ((torusBall z (Real.exp P)).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hsub
      _ ≤ (2 * Real.exp P + 1) ^ 2 := smallState_card_ball z (by positivity)
      _ ≤ (3 * Real.exp P) ^ 2 := by gcongr; linarith
      _ = 9 * Real.exp P ^ 2 := by ring
  have h81 : 81 * Real.exp P ^ 2 ≤ L := by
    refine le_trans ?_ hL
    have hM4 : (81 : ℝ) ≤ M ^ 4 := by
      calc (81 : ℝ) = 3 ^ 4 := by norm_num
        _ ≤ M ^ 4 := pow_le_pow_left₀ (by norm_num) hM 4
    have h64 : Real.exp P ^ 2 ≤ Real.exp (64 * P) := by
      rw [show (64 : ℝ) * P = ((64 : ℕ) : ℝ) * P by norm_num, Real.exp_natCast_mul]
      exact pow_le_pow_right₀ he (by norm_num)
    exact mul_le_mul hM4 h64 (by positivity) (by positivity)
  have hL1 : 1 ≤ L := le_trans (by nlinarith) h81
  have hL0 : 0 < L := by linarith
  have hLV : L ≤ (L ^ 2) ^ (2 / 3 : ℝ) := by
    calc L = (L ^ 2) ^ (1 / 2 : ℝ) := by rw [← Real.sqrt_eq_rpow, Real.sqrt_sq hL0.le]
      _ ≤ (L ^ 2) ^ (2 / 3 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ hL1) (by norm_num)
  rw [Real.rpow_neg (sq_nonneg L), ← div_eq_mul_inv,
    div_le_iff₀ (Real.rpow_pos_of_pos (pow_pos hL0 2) _)]
  nlinarith

/-! ### The law of a square and the energy net -/

/-- Distinct offsets of the side-`L` square give distinct sites of the side-`l` torus. -/
private theorem smallState_site_injective {L l : ℕ} [NeZero L] [NeZero l] (hLl : L ≤ l)
    (x : Site l) : Function.Injective (restriction_site (L := L) x) := by
  have key : ∀ a b : ZMod L, ((a.valMinAbs : ℤ) : ZMod l) = ((b.valMinAbs : ℤ) : ZMod l) →
      a = b := by
    intro a b hab
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at hab
    have ha := a.valMinAbs_mem_Ioc
    have hb := b.valMinAbs_mem_Ioc
    simp only [Set.mem_Ioc] at ha hb
    have h0 : b.valMinAbs - a.valMinAbs = 0 := by
      refine Int.eq_zero_of_abs_lt_dvd hab ?_
      rw [abs_lt]
      constructor <;> omega
    exact ZMod.valMinAbs_inj.1 (by omega)
  intro i j h
  simp only [restriction_site, add_right_inj, Prod.mk.injEq] at h
  exact Prod.ext (key _ _ h.1) (key _ _ h.2)

/-- The potential read through an injective family of sites has the noise law of the square. -/
private theorem smallState_law {L l : ℕ} [NeZero L] [NeZero l] {s : Site L → Site l}
    (hs : Function.Injective s) :
    MeasurePreserving (fun ω : Site l → ℝ => ω ∘ s) (noiseLaw l) (noiseLaw L) := by
  have : IsProbabilityMeasure (noiseLaw l) := noiseLaw_isProbabilityMeasure
  refine ⟨Measurable.of_eval fun i => measurable_pi_apply (s i), ?_⟩
  have h := (noiseLaw_iIndepFun (l := l)).precomp hs
  rw [iIndepFun_iff_map_fun_eq_pi_map fun i => (measurable_pi_apply (s i)).aemeasurable] at h
  refine h.trans ?_
  unfold noiseLaw
  congr 1
  funext i
  exact (measurePreserving_eval (μ := fun _ : Site l => gaussianReal 0 1) (s i)).map_eq

/-- A net of mesh `ζ` in the window `[c - w, c + w]` with at most `2 w / ζ + 1` points. -/
private theorem smallState_net (c : ℝ) {w ζ : ℝ} (hw : 0 ≤ w) (hζ : 0 < ζ) :
    ∃ n : ℕ, (n : ℝ) ≤ 2 * w / ζ ∧
      (∀ k ∈ Finset.range (n + 1), c - w + k * ζ ∈ Set.Icc (c - w) (c + w)) ∧
      ∀ v ∈ Set.Icc (c - w) (c + w), ∃ k ∈ Finset.range (n + 1),
        |v - (c - w + k * ζ)| ≤ ζ := by
  have h0 : 0 ≤ 2 * w / ζ := div_nonneg (by linarith) hζ.le
  refine ⟨⌊2 * w / ζ⌋₊, Nat.floor_le h0, fun k hk => ?_, fun v hv => ?_⟩
  · have hk' : (k : ℝ) ≤ 2 * w / ζ :=
      (Nat.le_floor_iff h0).1 (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))
    rw [le_div_iff₀ hζ] at hk'
    have : 0 ≤ (k : ℝ) * ζ := mul_nonneg (Nat.cast_nonneg _) hζ.le
    constructor <;> linarith
  · have hd0 : 0 ≤ (v - (c - w)) / ζ := div_nonneg (by linarith [hv.1]) hζ.le
    refine ⟨⌊(v - (c - w)) / ζ⌋₊, Finset.mem_range.2 (Nat.lt_succ_iff.2 ?_), ?_⟩
    · exact Nat.floor_mono (div_le_div_of_nonneg_right (by linarith [hv.2]) hζ.le)
    · have h1 := Nat.floor_le hd0
      have h2 := Nat.lt_floor_add_one ((v - (c - w)) / ζ)
      rw [le_div_iff₀ hζ] at h1
      rw [div_lt_iff₀ hζ] at h2
      rw [abs_le]
      constructor <;> linarith

/-! ### The density of small states -/

/-- (48.8) [win:smallmass] from (48.5) [win:physical] in the physical law of the side-`L`
square: if at every energy of the window the center row fails with outer probability at most
`2 V^{-60}`, and every tested ball has at most `V^{2/3}/6` sites, then `E n_s / l² ≤ 3 V^{-28}`. -/
theorem smallState_density_le {a Ck : ℝ} (ha : 0 < a) (hCk : 0 < Ck) :
    ∃ V₀ : ℝ, ∀ {l L : ℕ} [NeZero l] [NeZero L] {M E cLow cHigh : ℝ},
      L ≤ l → V₀ ≤ (L : ℝ) ^ 2 → 1 ≤ scale M E →
      (∀ u ∈ energyWindow M a E, ∀ z : Site l,
        ((torusBall z (Real.exp (cLow * scale M u))).card : ℝ) *
          ((L : ℝ) ^ 2) ^ (-(2 / 3) : ℝ) ≤ 1 / 6) →
      ∀ ℓ K : ℝ → ℝ, (∀ u, 1 ≤ K u) →
      (∀ u, 0 < ℓ u ∧ ℓ u ≤ ((L : ℝ) ^ 2) ^ (3 / 8 + 1 / 100 : ℝ)) →
      (∀ u ∈ energyWindow M a E,
        noiseLaw L {ω' | ¬ restriction_rowGood L M u (((L : ℝ) ^ 2) ^ (-(3 / 4) : ℝ))
          (ℓ u) (K u) Ck ω'} ≤ ENNReal.ofReal (2 * ((L : ℝ) ^ 2) ^ (-60 : ℝ))) →
      ∀ N : (Site l → ℝ) → Counts, realizesCounts M a E cLow cHigh N →
        Integrable (fun ω => (N ω).small) (noiseLaw l) →
        (∫ ω, (N ω).small ∂noiseLaw l) / (l : ℝ) ^ 2 ≤ 3 * ((L : ℝ) ^ 2) ^ (-28 : ℝ) := by
  obtain ⟨V₁, hatomV⟩ := restriction_atom_sq_le hCk
  refine ⟨max V₁ (max (4 * a + 2) 1), ?_⟩
  intro l L _ _ M E cLow cHigh hLl hV hscale hball ℓ K hK hℓ hfail N hN hint
  have hV1 : 1 ≤ (L : ℝ) ^ 2 := ((le_max_right _ _).trans (le_max_right _ _)).trans hV
  have hVa : 4 * a + 2 ≤ (L : ℝ) ^ 2 := ((le_max_left _ _).trans (le_max_right _ _)).trans hV
  have hV0 : 0 < (L : ℝ) ^ 2 := by linarith
  set ζ : ℝ := ((L : ℝ) ^ 2) ^ (-(3 / 4) : ℝ) with hζdef
  have hζ0 : 0 < ζ := Real.rpow_pos_of_pos hV0 _
  -- the deterministic net of the window
  have hw : 0 ≤ a / scale M E := div_nonneg ha.le (by linarith)
  obtain ⟨n, hn, hmem, hnet⟩ := smallState_net E hw hζ0
  set u : ℕ → ℝ := fun k => E - a / scale M E + k * ζ with hu
  set F : ℕ → Set (Site L → ℝ) :=
    fun k => {ω' | ¬ restriction_rowGood L M (u k) ζ (ℓ (u k)) (K (u k)) Ck ω'} with hF
  set B : Set (Site L → ℝ) := ⋃ k ∈ Finset.range (n + 1), F k with hB
  -- the union bound of (48.6) [win:bad]
  have hreal : ((n + 1 : ℕ) : ℝ) * (2 * ((L : ℝ) ^ 2) ^ (-60 : ℝ)) ≤
      ((L : ℝ) ^ 2) ^ (-28 : ℝ) := by
    have hζinv : 2 * (a / scale M E) / ζ ≤ 2 * a * ((L : ℝ) ^ 2) ^ (3 / 4 : ℝ) := by
      rw [hζdef, Real.rpow_neg hV0.le, div_inv_eq_mul]
      gcongr
      exact div_le_self ha.le hscale
    have h34 : 1 ≤ ((L : ℝ) ^ 2) ^ (3 / 4 : ℝ) := Real.one_le_rpow hV1 (by norm_num)
    have hcount : ((n + 1 : ℕ) : ℝ) * 2 ≤ ((L : ℝ) ^ 2) ^ (1 + 3 / 4 : ℝ) := by
      rw [Real.rpow_add hV0, Real.rpow_one]
      have h1 : (n : ℝ) ≤ 2 * a * ((L : ℝ) ^ 2) ^ (3 / 4 : ℝ) := hn.trans hζinv
      have h2 : (4 * a + 2) * ((L : ℝ) ^ 2) ^ (3 / 4 : ℝ) ≤
          (L : ℝ) ^ 2 * ((L : ℝ) ^ 2) ^ (3 / 4 : ℝ) := by gcongr
      push_cast
      nlinarith
    calc ((n + 1 : ℕ) : ℝ) * (2 * ((L : ℝ) ^ 2) ^ (-60 : ℝ))
        = (((n + 1 : ℕ) : ℝ) * 2) * ((L : ℝ) ^ 2) ^ (-60 : ℝ) := by ring
      _ ≤ ((L : ℝ) ^ 2) ^ (1 + 3 / 4 : ℝ) * ((L : ℝ) ^ 2) ^ (-60 : ℝ) := by
          gcongr
      _ = ((L : ℝ) ^ 2) ^ (1 + 3 / 4 + -60 : ℝ) := (Real.rpow_add hV0 _ _).symm
      _ ≤ ((L : ℝ) ^ 2) ^ (-28 : ℝ) := Real.rpow_le_rpow_of_exponent_le hV1 (by norm_num)
  have hBprob : noiseLaw L B ≤ ENNReal.ofReal (((L : ℝ) ^ 2) ^ (-28 : ℝ)) := by
    calc noiseLaw L B ≤ ∑ k ∈ Finset.range (n + 1), noiseLaw L (F k) :=
          measure_biUnion_finset_le _ _
      _ ≤ ∑ _k ∈ Finset.range (n + 1), ENNReal.ofReal (2 * ((L : ℝ) ^ 2) ^ (-60 : ℝ)) :=
          Finset.sum_le_sum fun k hk => hfail (u k) (hmem k hk)
      _ = ENNReal.ofReal (((n + 1 : ℕ) : ℝ) * (2 * ((L : ℝ) ^ 2) ^ (-60 : ℝ))) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
            ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      _ ≤ _ := ENNReal.ofReal_le_ofReal hreal
  -- the bad sites: a measurable hull of the failure event, read on the square at each site
  set bad : Site l → Set (Site l → ℝ) :=
    fun x => (fun ω => ω ∘ restriction_site (L := L) x) ⁻¹' toMeasurable (noiseLaw L) B
    with hbaddef
  have hlaw : ∀ x : Site l, MeasurePreserving (fun ω => ω ∘ restriction_site (L := L) x)
      (noiseLaw l) (noiseLaw L) := fun x => smallState_law (smallState_site_injective hLl x)
  have hbad : ∀ x, MeasurableSet (bad x) := fun x =>
    (hlaw x).measurable (measurableSet_toMeasurable _ _)
  have hq : ∀ x, (noiseLaw l).real (bad x) ≤ ((L : ℝ) ^ 2) ^ (-28 : ℝ) := by
    intro x
    rw [measureReal_def, hbaddef,
      (hlaw x).measure_preimage (measurableSet_toMeasurable _ _).nullMeasurableSet,
      measure_toMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal (Real.rpow_nonneg hV0.le _) hBprob
  -- the atom bound (48.7) [win:atom] off the bad sites
  have hatom : ∀ᵐ ω ∂noiseLaw l, ∀ v U, simpleFrame M ω v U →
      ∀ j, v j ∈ energyWindow M a E → ∀ x, ω ∉ bad x →
        ‖U x j‖ ^ 2 ≤ ((L : ℝ) ^ 2) ^ (-(2 / 3) : ℝ) := by
    refine ae_of_all _ fun ω v U hf j hj x hx => ?_
    obtain ⟨k, hk, hkv⟩ := hnet (v j) hj
    have hgood : restriction_rowGood L M (u k) ζ (ℓ (u k)) (K (u k)) Ck
        (ω ∘ restriction_site x) := by
      by_contra h
      exact hx (subset_toMeasurable _ _ (Set.mem_biUnion hk h))
    have heig : hamiltonian M ω *ᵥ (fun y => U y j) = (v j : ℂ) • (fun y => U y j) := by
      funext y
      have h := congrFun (congrFun hf.2.2 y) j
      rw [Matrix.mul_diagonal] at h
      change (hamiltonian M ω * U) y j = (v j : ℂ) * U y j
      rw [h, mul_comm]
    have hnorm : ∑ y, ‖U y j‖ ^ 2 = 1 := by
      have h := congrFun (congrFun hf.2.1 j) j
      rw [Matrix.mul_apply, Matrix.one_apply_eq] at h
      apply Complex.ofReal_injective
      simpa only [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_mul',
        Complex.ofReal_sum, Complex.ofReal_pow, Complex.ofReal_one] using h
    exact hatomV hLl ((le_max_left _ _).trans hV) M ω x (u k) (v j) (ℓ (u k)) (K (u k))
      (fun y => U y j) (hK _) (hℓ _).1 (hℓ _).2 hgood hkv heig hnorm
  exact count_small_integral_le hN hint bad hbad hq (Real.rpow_nonneg hV0.le _) hatom hball

end Anderson2D
end
