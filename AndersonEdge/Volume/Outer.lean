module

public import AndersonEdge.Cuts.Partition
public import AndersonEdge.Period.Corr
public import AndersonEdge.Volume.Compare

/-!
# The states with a tail

The expected weight of the states that are not near: the outside norm is summed over the unit
patches with (69.3) [disp:limit:3], §69.4 [ss:limit:4]. The bound at large distance is a hypothesis,
so that the same statement serves (69.5) [disp:limit:5] and (71.2) [disp:support:2].
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace AndersonEdge

variable {l : ℕ} [NeZero l]

/-! ### Lengths and distances -/

/-- The unit length `⌈1/h⌉` in sites is positive and has scaled size in `[1, 1 + h)`. -/
private theorem outer_len {h : ℝ} (h0 : 0 < h) :
    1 ≤ h * scaleLen h 1 ∧ h * scaleLen h 1 < 1 + h ∧ 1 ≤ scaleLen h 1 := by
  have e : scaleLen h 1 = ⌈1 / h⌉₊ := by simp [scaleLen, formLen]
  rw [e]
  have a := Nat.le_ceil (1 / h)
  have b := Nat.ceil_lt_add_one (show 0 ≤ 1 / h by positivity)
  have hi : h * (1 / h) = 1 := by field_simp
  have c := mul_le_mul_of_nonneg_left a h0.le
  have d := mul_lt_mul_of_pos_left b h0
  rw [hi] at c
  rw [mul_add, hi, mul_one] at d
  exact ⟨c, by linarith, Nat.one_le_ceil_iff.2 (by positivity)⟩

omit [NeZero l] in
/-- The torus distance is symmetric. -/
private theorem outer_symm (x y : Site l) : torusDist x y = torusDist y x := by
  simp only [torusDist, cyclicDist, min_comm]

/-- The triangle inequality for the torus distance. -/
private theorem outer_tri (x y z : Site l) : torusDist x z ≤ torusDist x y + torusDist y z := by
  have c : ∀ a b : ZMod l, cyclicDist a b = (a - b).valMinAbs.natAbs := fun a b => by
    rw [ZMod.valMinAbs_natAbs_eq_min, cyclicDist, ← neg_sub a b, ZMod.neg_val]
    split_ifs with h
    · simp [h]
    · rfl
  have t : ∀ a b d : ZMod l, cyclicDist a d ≤ cyclicDist a b + cyclicDist b d := fun a b d => by
    simp only [c]
    have := ZMod.natAbs_valMinAbs_add_le (a - b) (b - d)
    rw [sub_add_sub_cancel] at this
    exact this.trans (Int.natAbs_add_le _ _)
  have h1 := t x.1 y.1 z.1
  have h2 := t x.2 y.2 z.2
  simp only [torusDist]
  omega

/-! ### The number of patches -/

/-- A circle of scaled length at most `4R` has at most `4R + 1` nodes of spacing `a` with
`h a ≥ 1`. -/
private theorem outer_num {l a : ℕ} {h R : ℝ} (h0 : 0 < h) (ha : 1 ≤ h * a)
    (hl : (l : ℝ) * h ≤ 4 * R) : (hatNum l a : ℝ) ≤ 4 * R + 1 := by
  have h1 : hatNum l a * a ≤ l + a - 1 := Nat.div_mul_le_self _ _
  have h2 : (hatNum l a : ℝ) * a ≤ l + a := by exact_mod_cast h1.trans (Nat.sub_le _ _)
  have h3 : 0 ≤ (l : ℝ) * h := mul_nonneg (Nat.cast_nonneg _) h0.le
  rcases Nat.eq_zero_or_pos (hatNum l a) with hn | hn
  · rw [hn, Nat.cast_zero]
    linarith
  · have hn' : (1 : ℝ) ≤ hatNum l a := by exact_mod_cast hn
    have h4 : (hatNum l a : ℝ) - 1 ≤ ((hatNum l a : ℝ) - 1) * (h * a) :=
      le_mul_of_one_le_right (by linarith) ha
    have h5 := mul_le_mul_of_nonneg_right h2 h0.le
    nlinarith

/-- The number of unit patches of a torus of scaled side at most `4R`: "sum over `O(R²)` unit
patches there", §69.4 [ss:limit:4]. -/
theorem patch_count {h R : ℝ} (hR : GapRange h R R l) :
    ((hatNodes l (scaleLen h 1)).card : ℝ) ≤ 25 * R ^ 2 := by
  obtain ⟨e1, -, -⟩ := outer_len hR.h_pos
  have hn := outer_num hR.h_pos e1 hR.side_le
  have hc : (hatNodes l (scaleLen h 1)).card ≤ hatNum l (scaleLen h 1) ^ 2 := by
    refine Finset.card_image_le.trans_eq ?_
    rw [Finset.card_product, Finset.card_range, sq]
  have hR20 := hR.R_ge
  have h5 : (hatNum l (scaleLen h 1) : ℝ) ≤ 5 * R := by linarith
  calc ((hatNodes l (scaleLen h 1)).card : ℝ) ≤ (hatNum l (scaleLen h 1) : ℝ) ^ 2 := by
        exact_mod_cast hc
    _ ≤ (5 * R) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) h5 2
    _ = 25 * R ^ 2 := by ring

/-! ### One unit vector -/

/-- The local weight of a unit vector is at most its norm on the block of radius `10⌈1/h⌉` at the
origin. -/
private theorem outer_local {h R P : ℝ} (hR : GapRange h R P l) {m : ℕ} (hm : IsCentral h m)
    {ψ : Site l → ℂ} (hψ : ∑ x, ‖ψ x‖ ^ 2 = 1) :
    localWeight h (tball 0 m) ψ ≤ ENNReal.ofReal (torusBlock ψ 0 (10 * scaleLen h 1)) := by
  have h0 := hR.h_pos
  obtain ⟨e1, -, -⟩ := outer_len h0
  have hmL : m ≤ scaleLen h 1 := by
    exact_mod_cast le_of_mul_le_mul_left (hm.le.trans e1) h0
  have h2m : 2 * m + 1 ≤ l := by
    have : ((2 * m + 1 : ℕ) : ℝ) ≤ l := by
      refine le_of_mul_le_mul_right ?_ h0
      have := hR.side_ge
      have := hR.R_ge
      have := hR.h_le
      have := hm.le
      push_cast
      nlinarith
    exact_mod_cast this
  have hcard : ((tball (0 : Site l) m).card : ℝ) = (2 * m + 1) ^ 2 := by
    rw [tball_card 0 h2m]
    push_cast
    ring
  have hden : 1 ≤ ENNReal.ofReal (h ^ 2 * (tball (0 : Site l) m).card) := by
    rw [ENNReal.one_le_ofReal, hcard]
    exact hm.area
  have hnum : ∑ x ∈ tball (0 : Site l) m, ‖ψ x‖ₑ ^ 2 =
      ENNReal.ofReal (∑ x ∈ tball (0 : Site l) m, ‖ψ x‖ ^ 2) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity]
    exact Finset.sum_congr rfl fun x _ => by
      rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  refine (ENNReal.div_le_of_le_mul (le_mul_of_one_le_right' hden)).trans ?_
  rw [hnum]
  refine ENNReal.ofReal_le_ofReal ?_
  set B := ∑ z, if torusDist z (0 : Site l) ≤ 10 * scaleLen h 1 then ‖ψ z‖ ^ 2 else 0 with hB
  have h1 : ∑ x ∈ tball (0 : Site l) m, ‖ψ x‖ ^ 2 ≤ B := by
    rw [hB, tball, Finset.sum_filter]
    refine Finset.sum_le_sum fun z _ => ?_
    split_ifs with a b
    · exact le_rfl
    · exact absurd (a.trans (by omega)) b
    · positivity
    · exact le_rfl
  have h2 : B ≤ 1 := by
    rw [← hψ]
    refine Finset.sum_le_sum fun z _ => ?_
    split_ifs
    · exact le_rfl
    · positivity
  have h3 : 0 ≤ B := Finset.sum_nonneg fun z _ => by split_ifs <;> positivity
  refine h1.trans (Real.le_sqrt_of_sq_le ?_)
  nlinarith

/-- The norm outside scaled radius `R / 100` is at most the sum of the norms on the blocks of the
patches at scaled distance at least `R / 200`. -/
private theorem outer_cover {h R P : ℝ} (hR : GapRange h R P l) (hR' : 220 ≤ R)
    (ψ : Site l → ℂ) :
    vecOn ψ (tball 0 ⌊R / (100 * h)⌋₊)ᶜ ≤
      ∑ c ∈ (hatNodes l (scaleLen h 1)).filter (fun c => R / 200 ≤ h * torusDist 0 c),
        torusBlock ψ c (10 * scaleLen h 1) := by
  have h0 := hR.h_pos
  obtain ⟨-, e2, e3⟩ := outer_len h0
  have h2L : 2 * scaleLen h 1 ≤ l := by
    have : ((2 * scaleLen h 1 : ℕ) : ℝ) ≤ l := by
      refine le_of_mul_le_mul_right ?_ h0
      have := hR.side_ge
      have := hR.h_le
      push_cast
      nlinarith
    exact_mod_cast this
  obtain ⟨θ, -, hsupp, hsq, -⟩ := torusHats e3 h2L
  set T := (hatNodes l (scaleLen h 1)).filter (fun c => R / 200 ≤ h * torusDist 0 c) with hT
  have hnode : ∀ x ∈ (tball (0 : Site l) ⌊R / (100 * h)⌋₊)ᶜ,
      ∃ c ∈ T, torusDist x c ≤ 10 * scaleLen h 1 := by
    intro x hx
    have hx' : ⌊R / (100 * h)⌋₊ < torusDist x 0 := by simpa [tball] using hx
    have hfar : R / (100 * h) < torusDist x 0 := (Nat.floor_lt (by positivity)).1 hx'
    obtain ⟨c, hc, hne⟩ : ∃ c ∈ hatNodes l (scaleLen h 1), θ c x ^ 2 ≠ 0 :=
      Finset.exists_ne_zero_of_sum_ne_zero (by rw [hsq x]; exact one_ne_zero)
    have hclose := hsupp c x fun a => hne (by rw [a]; ring)
    refine ⟨c, Finset.mem_filter.2 ⟨hc, ?_⟩, by omega⟩
    have htri := outer_tri x c 0
    rw [outer_symm c 0] at htri
    have h1 : (torusDist x 0 : ℝ) ≤ torusDist x c + torusDist 0 c := by exact_mod_cast htri
    have h2 : (torusDist x c : ℝ) + 1 ≤ scaleLen h 1 := by exact_mod_cast hclose
    rw [div_lt_iff₀ (by positivity)] at hfar
    have h3 := mul_le_mul_of_nonneg_left h1 h0.le
    have h4 := mul_le_mul_of_nonneg_left h2 h0.le
    rw [mul_add] at h3
    rw [mul_add, mul_one] at h4
    linarith
  have hsqB : ∀ c : Site l, torusBlock ψ c (10 * scaleLen h 1) ^ 2 =
      ∑ z, if torusDist z c ≤ 10 * scaleLen h 1 then ‖ψ z‖ ^ 2 else 0 := fun c =>
    Real.sq_sqrt (Finset.sum_nonneg fun z _ => by split_ifs <;> positivity)
  refine Real.sqrt_le_iff.2 ⟨Finset.sum_nonneg fun c _ => Real.sqrt_nonneg _, ?_⟩
  refine le_trans ?_ (Finset.sum_sq_le_sq_sum_of_nonneg
    (f := fun c => torusBlock ψ c (10 * scaleLen h 1)) fun c _ => Real.sqrt_nonneg _)
  simp only [hsqB]
  rw [Finset.sum_comm]
  calc ∑ x ∈ (tball (0 : Site l) ⌊R / (100 * h)⌋₊)ᶜ, ‖ψ x‖ ^ 2
      ≤ ∑ x ∈ (tball (0 : Site l) ⌊R / (100 * h)⌋₊)ᶜ,
          ∑ c ∈ T, if torusDist x c ≤ 10 * scaleLen h 1 then ‖ψ x‖ ^ 2 else 0 := by
        refine Finset.sum_le_sum fun x hx => ?_
        obtain ⟨c, hc, hxc⟩ := hnode x hx
        refine le_trans (by rw [ite_eq_left hxc]) (Finset.single_le_sum
          (f := fun c => if torusDist x c ≤ 10 * scaleLen h 1 then ‖ψ x‖ ^ 2 else 0)
          (fun c _ => by split_ifs <;> positivity) hc)
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun x _ _ =>
        Finset.sum_nonneg fun c _ => by split_ifs <;> positivity

/-- The local weight times the outside norm of a unit vector is at most the sum of the pair products
of the blocks at the origin and at the patches at scaled distance at least `R / 200`,
§69.4 [ss:limit:4]. -/
theorem tailMark_le {h R : ℝ} (hR : GapRange h R R l) (hR' : 220 ≤ R) {m : ℕ} (hm : IsCentral h m)
    {ψ : Site l → ℂ} (hψ : ∑ x, ‖ψ x‖ ^ 2 = 1) :
    tailMark h (tball 0 m) ⌊R / (100 * h)⌋₊ ψ ≤
      ∑ c ∈ (hatNodes l (scaleLen h 1)).filter (fun c => R / 200 ≤ h * torusDist 0 c),
        ENNReal.ofReal (torusBlock ψ 0 (10 * scaleLen h 1) *
          torusBlock ψ c (10 * scaleLen h 1)) := by
  unfold tailMark
  refine (mul_le_mul' (outer_local hR hm hψ)
    (ENNReal.ofReal_le_ofReal (outer_cover hR hR' ψ))).trans_eq ?_
  rw [← ENNReal.ofReal_mul (show 0 ≤ torusBlock ψ 0 (10 * scaleLen h 1) from Real.sqrt_nonneg _),
    Finset.mul_sum]
  exact ENNReal.ofReal_sum_of_nonneg fun c _ =>
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

/-! ### The sum over the states -/

/-- A comparison of weights at unit vectors passes to the sums over the states. -/
private theorem outer_mono {M : ℝ} {J : Set ℝ} {g g' : ℝ → (Site l → ℂ) → ℝ≥0∞}
    (h : ∀ e ψ, ∑ y, ‖ψ y‖ ^ 2 = 1 → g e ψ ≤ g' e ψ) (V : Site l → ℝ) :
    torusSum M J g V ≤ torusSum M J g' V :=
  tsum_le_tsum fun e => iSup_mono fun ψ => iSup_mono fun hψ => h e ψ hψ.2.2

/-- The sum over the states of a finite sum of weights is at most the sum of the sums. -/
private theorem outer_sum {ι : Type*} (M : ℝ) (J : Set ℝ) (s : Finset ι)
    (g : ι → ℝ → (Site l → ℂ) → ℝ≥0∞) (V : Site l → ℝ) :
    torusSum M J (fun e ψ => ∑ i ∈ s, g i e ψ) V ≤ ∑ i ∈ s, torusSum M J (g i) V := by
  simp only [torusSum]
  rw [← Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable]
  exact tsum_le_tsum fun e => iSup₂_le fun ψ hψ => Finset.sum_le_sum fun i _ =>
    le_iSup₂ (f := fun (ψ : Site l → ℂ) (_ : e ∈ J ∧ TorusState M V e ψ) => g i e ψ) ψ hψ

/-- The norm on a block is a measurable function of the vector. -/
private theorem outer_meas (x : Site l) (ρ : ℕ) :
    Measurable fun ψ : Site l → ℂ => torusBlock ψ x ρ := by
  unfold torusBlock
  refine Measurable.sqrt (Finset.measurable_sum _ fun z _ => ?_)
  split_ifs
  · fun_prop
  · exact measurable_const

/-- The norm on a block does not see a phase. -/
private theorem outer_phase (x : Site l) (ρ : ℕ) (ψ : Site l → ℂ) {c : ℂ} (hc : ‖c‖ = 1) :
    torusBlock (c • ψ) x ρ = torusBlock ψ x ρ := by
  simp only [torusBlock, Pi.smul_apply, smul_eq_mul, norm_mul, hc, one_mul]

/-- **The expected weight of the outside norms,** §69.4 [ss:limit:4]: if the pair bound (69.3)
[disp:limit:3] at scaled distance at least `R / 200` is `A |J|`, the mean of the sum of the local
weights times the norms outside scaled radius `R / 100` is at most `25 R² A |J|`. -/
theorem outer_weight {h R : ℝ} (hR : GapRange h R R l) (hR' : 220 ≤ R) {sg : ℝ}
    (hsg : IsEdgeSign sg) {J : Set ℝ} (hJ : MeasurableSet J) {m : ℕ} (hm : IsCentral h m) {A : ℝ≥0∞}
    (hA : (Space.torus l (NeZero.pos l)).PairLe sg h J
      fun d => if R / 200 ≤ h * d then A else ⊤) :
    ∫⁻ V, torusSum (invDisorder h) (branchSet sg h J)
        (fun _ => tailMark h (tball 0 m) ⌊R / (100 * h)⌋₊) V ∂noiseLaw l ≤
      ENNReal.ofReal (25 * R ^ 2) * (A * volume J) := by
  have hh := hR.h_pos
  have hM : 0 < invDisorder h := by unfold invDisorder; positivity
  have hJb := (measurableSet_branchSet_iff hsg hh J).2 hJ
  set T := (hatNodes l (scaleLen h 1)).filter fun c => R / 200 ≤ h * torusDist 0 c with hT
  set g : Site l → ℝ → (Site l → ℂ) → ℝ≥0∞ := fun c _ ψ => ENNReal.ofReal
    (torusBlock ψ 0 (10 * scaleLen h 1) * torusBlock ψ c (10 * scaleLen h 1)) with hg
  have mg : ∀ c, AEMeasurable (torusSum (invDisorder h) (branchSet sg h J) (g c)) (noiseLaw l) :=
    fun c => aemeasurable_torusSum hM hJb
      (((outer_meas _ _).mul (outer_meas _ _)).comp measurable_snd).ennreal_ofReal
      fun e ψ a ha => by simp only [hg, outer_phase _ _ ψ ha]
  calc _ ≤ ∫⁻ V, ∑ c ∈ T, torusSum (invDisorder h) (branchSet sg h J) (g c) V ∂noiseLaw l :=
        lintegral_mono fun V => (outer_mono (fun e ψ hψ => tailMark_le hR hR' hm hψ) V).trans
          (outer_sum _ _ T g V)
    _ = ∑ c ∈ T, ∫⁻ V, torusSum (invDisorder h) (branchSet sg h J) (g c) V ∂noiseLaw l :=
        lintegral_finsetSum' _ fun c _ => mg c
    _ ≤ ∑ _c ∈ T, A * volume J := Finset.sum_le_sum fun c hc => by
        have := hA 0 c
        beta_reduce at this
        rwa [ite_eq_left (Finset.mem_filter.1 hc).2] at this
    _ = (T.card : ℝ≥0∞) * (A * volume J) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := by
        gcongr
        rw [← ENNReal.ofReal_natCast]
        refine ENNReal.ofReal_le_ofReal (le_trans ?_ (patch_count hR))
        exact_mod_cast Finset.card_filter_le _ _

end AndersonEdge
