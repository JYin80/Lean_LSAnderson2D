module

public import AndersonEdge.Count.Branch
public import AndersonEdge.Decay.Corr
public import AndersonEdge.Period.Contract

/-!
# Pairs of blocks in a window

(10.3) [disp:two-cuts:3] on tori, from a bound of the block moments at almost every `u` of a Borel
set, §10.4 [ss:two-cuts:4]. The bound has an exponential rate, so that the side of the test may
depend on `u`.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace AndersonEdge

/-- The block moments of order `p` at the parameter `u` on the torus of side `l` are at most
`A e^{-a dist}` from distance `d₀` on, the form of (10.2) [disp:two-cuts:2] used in
§10.4 [ss:two-cuts:4]. Distances are in sites. -/
def BlockRate (sg lam u p A a : ℝ) (d₀ l : ℕ) [NeZero l] : Prop :=
  ∀ x y : Site l, d₀ ≤ torusDist x y →
    ∫⁻ V, ENNReal.ofReal (hsOn (scaledK sg lam u V)⁻¹ (tball x (10 * scaleLen lam 1))
      (tball y (10 * scaleLen lam 1)) ^ p) ∂noiseLaw l ≤
        ENNReal.ofReal (A * Real.exp (-(a * torusDist x y)))

/-- `E ∑_{u_e ∈ J} ‖P_{Q_x} ψ_e‖ ‖P_{Q_y} ψ_e‖ ≤ f(dist(x, y)) |J|`, the form of
(10.3) [disp:two-cuts:3], on a torus or on the plane. The set `J` is in the scaled coordinate `u`,
and distances are in sites. -/
def Space.PairLe (X : Space) (sg lam : ℝ) (J : Set ℝ) (f : ℕ → ℝ≥0∞) : Prop :=
  match X with
  | .plane => ∀ x y : Plane,
    ∫⁻ ω, planeSum (invDisorder lam) (branchSet sg lam J) (fun _ ψ => ENNReal.ofReal
      (planeBlock ψ x (10 * scaleLen lam 1) * planeBlock ψ y (10 * scaleLen lam 1))) ω ∂planeLaw ≤
        f (planeDist x y) * volume J
  | .torus l hl =>
    haveI : NeZero l := ⟨hl.ne'⟩
    ∀ x y : Site l,
      ∫⁻ V, torusSum (invDisorder lam) (branchSet sg lam J) (fun _ ψ => ENNReal.ofReal
        (torusBlock ψ x (10 * scaleLen lam 1) * torusBlock ψ y (10 * scaleLen lam 1))) V
          ∂noiseLaw l ≤ f (torusDist x y) * volume J

/-! ### Distances, lengths and energies -/

section Geometry

variable {l : ℕ} [NeZero l]

/-- The cyclic distance is the absolute value of the representative of the difference. -/
private theorem periodCorr_cyclic (a b : ZMod l) :
    cyclicDist a b = (a - b).valMinAbs.natAbs := by
  rw [cyclicDist, ZMod.valMinAbs_natAbs_eq_min, ← neg_sub a b, ZMod.neg_val]
  split_ifs with h
  · simp [h]
  · rfl

omit [NeZero l] in
/-- The torus distance is symmetric. -/
private theorem periodCorr_symm (x y : Site l) : torusDist x y = torusDist y x := by
  simp only [torusDist, cyclicDist, min_comm]

/-- The triangle inequality for the torus distance. -/
private theorem periodCorr_tri (x y z : Site l) :
    torusDist x z ≤ torusDist x y + torusDist y z := by
  have h : ∀ a b d : ZMod l, cyclicDist a d ≤ cyclicDist a b + cyclicDist b d := by
    intro a b d
    simp only [periodCorr_cyclic]
    have := ZMod.natAbs_valMinAbs_add_le (a - b) (b - d)
    rw [sub_add_sub_cancel] at this
    exact this.trans (Int.natAbs_add_le _ _)
  have h1 := h x.1 y.1 z.1
  have h2 := h x.2 y.2 z.2
  simp only [torusDist]
  omega

end Geometry

section Parameters

variable {sg lam : ℝ}

/-- The length `L = ⌈1/λ⌉` is positive, with `λ L ≤ 5/4`. -/
private theorem periodCorr_len (h0 : 0 < lam) (h1 : lam ≤ 1 / 4) :
    1 ≤ lam * scaleLen lam 1 ∧ lam * scaleLen lam 1 ≤ 5 / 4 ∧ 1 ≤ scaleLen lam 1 := by
  have e : scaleLen lam 1 = ⌈1 / lam⌉₊ := by simp [scaleLen, formLen]
  rw [e]
  have a := Nat.le_ceil (1 / lam)
  have b := (Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ 1 / lam)).le
  have hi : lam * (1 / lam) = 1 := by field_simp
  have c := mul_le_mul_of_nonneg_left a h0.le
  have d := mul_le_mul_of_nonneg_left b h0.le
  rw [hi] at c
  rw [mul_add, hi, mul_one] at d
  exact ⟨c, by linarith, Nat.one_le_ceil_iff.2 (by positivity)⟩

/-- The scales at `s = 1`: the length `L` and the coefficient `λ^{-2}` of §4.4 [ext:3.4]. -/
private theorem periodCorr_scale (h0 : 0 < lam) (h1 : lam ≤ 1 / 4) :
    IsScale lam 1 (invDisorder lam) := by
  have e : lam * Real.sqrt 1 = lam := by simp
  have h := (periodCorr_len h0 h1).1
  refine ⟨h0, by linarith, le_rfl, by rw [e]; linarith, ?_, ?_⟩
  · rw [e, invDisorder, inv_mul_cancel₀ (by positivity)]
  · change _ ≤ (scaleLen lam 1 : ℝ) ^ 2
    rw [invDisorder, inv_le_iff_one_le_mul₀ (by positivity)]
    nlinarith

/-- `T ≥ 1 + |u|` gives `T ≥ 1` and the energy condition of §4.3 [ext:3.3]. -/
private theorem periodCorr_energy {u T : ℝ} (hT : 1 + |u| ≤ T) : 1 ≤ T ∧
    shiftedEdge lam ≤ shiftedEdge lam - lam ^ 2 * u + (T - 1) * (lam * Real.sqrt 1) ^ 2 := by
  refine ⟨by linarith [abs_nonneg u], ?_⟩
  have : u ≤ T - 1 := by linarith [le_abs_self u]
  rw [Real.sqrt_one, mul_one]
  nlinarith [sq_nonneg lam]

/-- The sign of the edge squared is one: the energy `u` of the window gives the matrix
`K = λ^{-2}(B_λ - H) - u` of §10.1 [ss:two-cuts:1]. -/
private theorem periodCorr_sg_branch (hsg : IsEdgeSign sg) (u : ℝ) :
    sg * branchEnergy sg lam u = shiftedEdge lam - lam ^ 2 * u := by
  have h2 : sg * sg = 1 := by rcases hsg with rfl | rfl <;> norm_num
  rw [branchEnergy, ← mul_assoc, h2, one_mul]

/-- The energies of a window with `T ≥ 1 + |u|` satisfy the condition of §4.3 [ext:3.3]. -/
private theorem periodCorr_branch_energy (hsg : IsEdgeSign sg) {J : Set ℝ} {T : ℝ}
    (hT : ∀ u ∈ J, 1 + |u| ≤ T) : ∀ E ∈ branchSet sg lam J,
      shiftedEdge lam ≤ sg * E + (T - 1) * (lam * Real.sqrt 1) ^ 2 := by
  rintro _ ⟨u, hu, rfl⟩
  rw [periodCorr_sg_branch hsg]
  exact (periodCorr_energy (hT u hu)).2

/-- The sum over the states with energy in the empty set vanishes. -/
private theorem periodCorr_sum_empty {l : ℕ} [NeZero l] {M : ℝ}
    (g : ℝ → (Site l → ℂ) → ℝ≥0∞) : ∫⁻ V, torusSum M ∅ g V ∂noiseLaw l = 0 := by
  simp [torusSum]

/-- `κ` is positive. -/
private theorem periodCorr_ratio_pos {C T N B : ℝ} (h : 0 < C) (hT : 0 < T) (hN : 0 < N) :
    0 < periodRatio C T N B := by
  unfold periodRatio; positivity

/-- A rate of the block moments bounds the best moment near `x` at distance at least `d₀ + 33 L`,
with half of the rate, §10.4 [ss:two-cuts:4]. -/
private theorem periodCorr_rate {l : ℕ} [NeZero l] {u p A a : ℝ} {d₀ : ℕ} (hA : 0 ≤ A)
    (ha : 0 ≤ a) (h : BlockRate sg lam u p A a d₀ l) {x y : Site l}
    (hd : d₀ + 33 * scaleLen lam 1 ≤ torusDist x y) :
    corrMoment sg lam (invDisorder lam) (shiftedEdge lam - lam ^ 2 * u) (scaleLen lam 1) p x y ≤
      ENNReal.ofReal (A * Real.exp (-(a * torusDist x y / 2))) := by
  refine iSup₂_le fun z hz => ?_
  have hz' : torusDist z x ≤ 5 * scaleLen lam 1 := by simpa [tball] using hz
  have h1 := periodCorr_tri x z y
  rw [periodCorr_symm x z] at h1
  refine (h z y (by omega)).trans (ENNReal.ofReal_le_ofReal ?_)
  gcongr
  have : (torusDist x y : ℝ) ≤ 2 * torusDist z y := by
    have : torusDist x y ≤ 2 * torusDist z y := by omega
    exact_mod_cast this
  nlinarith

end Parameters

/-! ### The two rates and the two bounds for pairs -/

/-- (10.2) [disp:two-cuts:2] as a rate: the sharp rate `log(1/κ) / (2m)` from distance `4m` on. -/
theorem blockRate_sharp {p : ℝ} (hp : 0 < p) (hp' : p ≤ 1 / 16) : ∃ C₀ : ℝ, 1 ≤ C₀ ∧
    ∀ C : ℝ, C₀ ≤ C → ∀ sg lam u T B : ℝ, IsEdgeSign sg → 0 < lam → lam ≤ 1 / 4 → 1 + |u| ≤ T →
    ∀ (m : ℕ) [NeZero m], 2048 ≤ m * lam → PeriodTest lam u p B m →
    periodRatio C T (m * lam) B ≤ 1 / 2 → ∀ (l : ℕ) [NeZero l], 10 * m ≤ l →
      BlockRate sg lam u p (C * T ^ (1 + p))
        (Real.log (periodRatio C T (m * lam) B)⁻¹ / (2 * m)) (4 * m) l := by
  obtain ⟨C₀, h1, H1⟩ := block_transmission hp hp'
  refine ⟨C₀, h1, ?_⟩
  intro C hC sg lam u T B hsg hlam hlam' hT m _ hN ht hκ l _ hl x y hd
  refine (H1 C hC sg lam u T B hsg hlam hlam' hT m hN ht hκ l hl x y).trans
    (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
  have hκ0 : 0 < periodRatio C T (m * lam) B :=
    periodCorr_ratio_pos (by linarith) (by linarith [abs_nonneg u]) (by linarith)
  rw [ite_eq_right (not_lt.2 hd), Real.rpow_def_of_pos hκ0, Real.log_inv]
  congr 2; ring

/-- The bound `C T^{1+p} e^{-c d/N}` at every distance, after (10.2) [disp:two-cuts:2], with a
common upper bound `N'` of the test sides, before (67.1) [eq:commonblock]. -/
theorem blockRate_common {p : ℝ} (hp : 0 < p) (hp' : p ≤ 1 / 16) : ∃ C₀ : ℝ, 1 ≤ C₀ ∧
    ∀ C : ℝ, C₀ ≤ C → ∀ sg lam u T B N' : ℝ, IsEdgeSign sg → 0 < lam → lam ≤ 1 / 4 →
    1 + |u| ≤ T → ∀ (m : ℕ) [NeZero m], 2048 ≤ m * lam → m * lam ≤ N' → PeriodTest lam u p B m →
    periodRatio C T (m * lam) B ≤ 1 / 2 → ∀ (l : ℕ) [NeZero l], 10 * N' ≤ l * lam →
      BlockRate sg lam u p (4 * C * T ^ (1 + p)) (Real.log 2 / 2 * (lam / N')) 0 l := by
  obtain ⟨C₀, h1, H1⟩ := block_transmission hp hp'
  refine ⟨C₀, h1, ?_⟩
  intro C hC sg lam u T B N' hsg hlam hlam' hT m _ hN hN' ht hκ l _ hl x y _
  have hlm : 10 * m ≤ l := by
    have : (10 * m : ℝ) ≤ l := by
      have : 10 * (m * lam) ≤ l * lam := by linarith
      nlinarith
    exact_mod_cast this
  refine (H1 C hC sg lam u T B hsg hlam hlam' hT m hN ht hκ l hlm x y).trans
    (ENNReal.ofReal_le_ofReal ?_)
  have hNp : (0 : ℝ) < m * lam := by linarith
  have hmp : (0 : ℝ) < m := pos_of_mul_pos_left hNp hlam.le
  have hT0 : 0 < T := by linarith [abs_nonneg u]
  have hκ0 : 0 < periodRatio C T (m * lam) B := periodCorr_ratio_pos (by linarith) hT0 hNp
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set d : ℝ := (torusDist x y : ℝ) with hd
  have hd0 : 0 ≤ d := Nat.cast_nonneg _
  have e0 : Real.exp (-(Real.log 2 / 2 * (d / m))) ≤
      Real.exp (-(Real.log 2 / 2 * (lam / N') * d)) := by
    apply Real.exp_le_exp.2
    have : lam / N' ≤ 1 / m := by
      rw [div_le_div_iff₀ (by linarith) hmp]; linarith
    have : lam / N' * d ≤ 1 / m * d := mul_le_mul_of_nonneg_right this hd0
    have : Real.log 2 / 2 * (lam / N' * d) ≤ Real.log 2 / 2 * (1 / m * d) :=
      mul_le_mul_of_nonneg_left this (by positivity)
    have e : d / m = 1 / m * d := by ring
    rw [e, mul_assoc]; linarith
  have key : (if torusDist x y < 4 * m then (1 : ℝ) else
      periodRatio C T (m * lam) B ^ (d / (2 * m))) ≤
        4 * Real.exp (-(Real.log 2 / 2 * (d / m))) := by
    split_ifs with h
    · have hdm : d < 4 * m := by rw [hd]; exact_mod_cast h
      have : d / m ≤ 4 := by rw [div_le_iff₀ hmp]; exact hdm.le
      have h3 : Real.exp (-(Real.log 2 * 2)) ≤ Real.exp (-(Real.log 2 / 2 * (d / m))) :=
        Real.exp_le_exp.2 (by nlinarith)
      have h4 : Real.exp (-(Real.log 2 * 2)) = 1 / 4 := by
        rw [Real.exp_neg, mul_comm, ← Real.log_rpow (by norm_num), Real.exp_log (by positivity)]
        norm_num
      linarith
    · have h5 : periodRatio C T (m * lam) B ^ (d / (2 * m)) ≤ (1 / 2 : ℝ) ^ (d / (2 * m)) :=
        Real.rpow_le_rpow hκ0.le hκ (by positivity)
      have h6 : (1 / 2 : ℝ) ^ (d / (2 * m)) = Real.exp (-(Real.log 2 / 2 * (d / m))) := by
        rw [Real.rpow_def_of_pos (by norm_num), one_div, Real.log_inv]; congr 1; field_simp
      rw [h6] at h5; linarith [Real.exp_pos (-(Real.log 2 / 2 * (d / m)))]
  have hC1 : 0 < C := by linarith
  have hpre : 0 ≤ C * T ^ (1 + p) := by positivity
  calc _ ≤ C * T ^ (1 + p) * (4 * Real.exp (-(Real.log 2 / 2 * (lam / N') * d))) :=
        mul_le_mul_of_nonneg_left (key.trans (by linarith)) hpre
    _ = _ := by ring

/-- The near bound of (10.3) [disp:two-cuts:3] on tori, at every distance: `C T |J|`. -/
theorem pair_near : ∃ C : ℝ, 0 < C ∧ ∀ sg lam T : ℝ, IsEdgeSign sg → 0 < lam → lam ≤ 1 / 4 →
    ∀ J : Set ℝ, MeasurableSet J → (∀ u ∈ J, 1 + |u| ≤ T) → ∀ (l : ℕ) (hl : 0 < l),
    500 * scaleLen lam 1 ≤ l →
      (Space.torus l hl).PairLe sg lam J fun _ => ENNReal.ofReal (C * T) := by
  obtain ⟨C, hC, H⟩ := corr_near
  refine ⟨C, hC, ?_⟩
  intro sg lam T hsg hlam hlam' J hJ hT l hl hL
  have : NeZero l := ⟨hl.ne'⟩
  intro x y
  rcases J.eq_empty_or_nonempty with rfl | ⟨u, hu⟩
  · simp [branchSet, periodCorr_sum_empty]
  have hT1 := (periodCorr_energy (lam := lam) (hT u hu)).1
  have h := H sg lam 1 T hsg hlam (by linarith) le_rfl (by simp; linarith) hT1
    (branchSet sg lam J) ((measurableSet_branchSet_iff hsg hlam J).2 hJ)
    (periodCorr_branch_energy hsg hT) l hL x y
  refine h.trans (le_of_eq ?_)
  rw [volume_branchSet hsg hlam, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  simp only [Real.sqrt_one, mul_one]
  field_simp

/-- The far bound of §10.4 [ss:two-cuts:4] on tori: a rate `a` of the block moments of order `p` at
almost every `u ∈ J` gives the rate `a/4` for the pairs, with `C T √A`. -/
theorem pair_of_rate {p : ℝ} (hp : 0 < p) (hp' : p ≤ 1 / 16) : ∃ C : ℝ, 0 < C ∧
    ∀ sg lam T A a : ℝ, IsEdgeSign sg → 0 < lam → lam ≤ 1 / 4 → 0 ≤ A → 0 ≤ a →
    ∀ J : Set ℝ, MeasurableSet J → (∀ u ∈ J, 1 + |u| ≤ T) → ∀ (d₀ l : ℕ) [NeZero l],
    500 * scaleLen lam 1 ≤ l → (∀ᵐ u ∂volume.restrict J, BlockRate sg lam u p A a d₀ l) →
    ∀ x y : Site l, d₀ + 33 * scaleLen lam 1 ≤ torusDist x y →
      ∫⁻ V, torusSum (invDisorder lam) (branchSet sg lam J) (fun _ ψ => ENNReal.ofReal
        (torusBlock ψ x (10 * scaleLen lam 1) * torusBlock ψ y (10 * scaleLen lam 1))) V
          ∂noiseLaw l ≤
        ENNReal.ofReal (C * T * Real.sqrt A * Real.exp (-(a * torusDist x y / 4))) *
          volume J := by
  obtain ⟨C, hC, H⟩ := corr_of_block hp hp'
  refine ⟨2 * C, by positivity, ?_⟩
  intro sg lam T A a hsg hlam hlam' hA ha J hJ hT d₀ l _ hL hrate x y hd
  rcases J.eq_empty_or_nonempty with rfl | ⟨u, hu⟩
  · simp [branchSet, periodCorr_sum_empty]
  have hT1 := (periodCorr_energy (lam := lam) (hT u hu)).1
  have hL1 := (periodCorr_len hlam hlam').2.2
  have h := H sg lam 1 (invDisorder lam) T hsg (periodCorr_scale hlam hlam') hT1
    (branchSet sg lam J) ((measurableSet_branchSet_iff hsg hlam J).2 hJ)
    (periodCorr_branch_energy hsg hT) l hL x y (by omega)
  refine h.trans ?_
  rw [lintegral_branchSet hsg hlam]
  set c : ℝ := Real.sqrt A * Real.exp (-(a * torusDist x y / 4)) with hc
  have hc0 : 0 ≤ c := by positivity
  have hsq : (ENNReal.ofReal (A * Real.exp (-(a * torusDist x y / 2)))) ^ (1 / 2 : ℝ) =
      ENNReal.ofReal c := by
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), hc,
      Real.mul_rpow hA (Real.exp_pos _).le, ← Real.sqrt_eq_rpow, ← Real.exp_mul]
    congr 3; ring
  have hint : ∫⁻ v in J, (corrMoment sg lam (invDisorder lam) (sg * branchEnergy sg lam v)
        (scaleLen lam 1) p x y ^ (1 / 2 : ℝ) +
      corrMoment sg lam (invDisorder lam) (sg * branchEnergy sg lam v)
        (scaleLen lam 1) p y x ^ (1 / 2 : ℝ)) ≤ ENNReal.ofReal (2 * c) * volume J := by
    rw [← setLIntegral_const]
    refine lintegral_mono_ae ?_
    filter_upwards [hrate] with v hv
    rw [periodCorr_sg_branch hsg, two_mul, ENNReal.ofReal_add hc0 hc0]
    refine add_le_add ?_ ?_
    · rw [← hsq]; gcongr; exact periodCorr_rate hA ha hv hd
    · rw [← hsq]; gcongr
      have := periodCorr_rate hA ha hv (x := y) (y := x) (by rw [periodCorr_symm]; exact hd)
      rwa [periodCorr_symm y x] at this
  refine (mul_le_mul' le_rfl (mul_le_mul' le_rfl hint)).trans (le_of_eq ?_)
  have hi : (0 : ℝ) < invDisorder lam := by unfold invDisorder; positivity
  rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  rw [hc, invDisorder]; field_simp

end AndersonEdge
