module

public import AndersonEdge.Decay.PlaneSpec
public import AndersonEdge.Tube.Event
public import AndersonEdge.Tube.Interior

/-!
# States off the bad event

(73.13) [tube:project]: off the bad event a state on a square is carried by the frequencies with
`|A_n - μ| ≤ C k`. Such vectors spread over the square, so that no small ball carries half of the
mass, §73.4 [tube:annulus].
-/

@[expose] public section

noncomputable section

namespace AndersonEdge

/-! ### Facts on vectors and on the cutoff -/

/-- The norm `H^0` is the `ℓ²` norm, §73.1 [tube:fourier]. -/
private theorem project_sob_zero {n : ℕ} [NeZero n] (f : Site n → ℂ) :
    tubeSob 0 f ^ 2 = ∑ p, ‖f p‖ ^ 2 := by
  rw [tubeSob, Real.sq_sqrt (by positivity)]
  simp

/-- The triangle inequality for the norm `H^0`, §73.1 [tube:fourier]. -/
private theorem project_sob_add {n : ℕ} [NeZero n] (a b : Site n → ℂ) :
    tubeSob 0 (a + b) ≤ tubeSob 0 a + tubeSob 0 b := by
  have e : ∀ g : Site n → ℂ, tubeSob 0 g = ‖(WithLp.toLp 2 g : EuclideanSpace ℂ (Site n))‖ := by
    intro g
    rw [EuclideanSpace.norm_eq, tubeSob]; simp
  simp only [e, WithLp.toLp_add]
  exact norm_add_le _ _

/-- The cut off function has at most the mass of the function on the square, §73.2 [tube:aux]. -/
private theorem project_cut_mass {n : ℕ} [NeZero n] (hn : 32 ≤ n) (a : ℝ) (z : Plane)
    (w : Plane → ℂ) : ∑ p, ‖tubeCutHat n a z w p‖ ^ 2 ≤ tubeMass n z w := by
  rw [tubeCutHat, (tubeHat_inv _).2.2]
  let φ : Site n → Plane := fun q => (z.1 + q.1.val, z.2 + q.2.val)
  have hφ : Function.Injective φ := by
    intro a b hab
    simp only [φ, Prod.mk.injEq, add_right_inj, Nat.cast_inj] at hab
    exact Prod.ext (ZMod.val_injective n hab.1) (ZMod.val_injective n hab.2)
  have h3 : ∑ q : Site n, ‖w (φ q)‖ ^ 2 ≤ tubeMass n z w := by
    rw [tubeMass, ← Finset.sum_image (f := fun x => ‖w x‖ ^ 2) fun _ _ _ _ h => hφ h]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun x hx => ?_) fun _ _ _ => by positivity
    obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 hx
    have h1 := ZMod.val_lt q.1
    have h2 := ZMod.val_lt q.2
    simp only [square, Finset.mem_product, Finset.mem_Ico, φ]
    omega
  refine le_trans (Finset.sum_le_sum fun q _ => ?_) h3
  have hc2 := (tubeChi_facts n hn q).1 a
  rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg hc2.1]
  exact mul_le_of_le_one_left (by positivity) (pow_le_one₀ hc2.1 hc2.2)

/-! ### The projection to the band -/

/-- (73.13) [tube:project] for a function on the plane that solves the equation on one square. The
event and the projection are those of `u`, and the energy `v` differs from `u` by at most
`√u / (2b)`. -/
theorem tube_project : ∃ A₀ : ℕ, ∀ A ≥ A₀, ∀ ε > (0 : ℝ), ∃ Ce u₀ : ℝ, 1 ≤ Ce ∧ 1 < u₀ ∧
    ∀ (lam u v : ℝ) (n : ℕ) [NeZero n], TubeRange 1 u₀ lam u n →
      |v - u| ≤ Real.sqrt u / (2 * (lam * n)) → ∀ (z : Plane) (ω : Plane → ℝ) (w : Plane → ℂ),
      tubeRead n z ω ∉ tubeBad n A lam u u (1 / 8) → TubeEq lam n (tubeMu n lam v) z ω w 0 →
        let f := tubeCutHat n (3 / 16) z w
        tubeSob 0 (f - tubeRing (tubeSize A (tubeFreq lam n u)) (tubeFreq lam n u)
          (tubeMu n lam u) Ce f) ≤ ε * Real.sqrt (tubeMass n z w) := by
  obtain ⟨A₁, hl⟩ := tube_low
  obtain ⟨A₂, hr⟩ := tube_resolve
  refine ⟨max A₁ A₂, fun A hA ε hε => ?_⟩
  obtain ⟨k₁, hk₁, hl⟩ := hl A ((le_max_left _ _).trans hA) 3
  obtain ⟨c₀, C, k₂, hc₀, hC, hk₂, hr⟩ := hr A ((le_max_right _ _).trans hA)
  obtain ⟨u₀, hu₀, hs⟩ := tube_scales A (max (max k₁ k₂) (2 / ε)) hc₀
  obtain ⟨Ce, hCe1, hCe⟩ : ∃ Ce : ℝ, 1 ≤ Ce ∧ 4 * C ^ 2 / ε ^ 2 ≤ Ce :=
    ⟨max 1 _, le_max_left _ _, le_max_right _ _⟩
  refine ⟨Ce, u₀, hCe1, hu₀, ?_⟩
  intro lam u v n _ hR hv z ω w hbad heq
  obtain ⟨s1, s2, s3, s4, s5, s6, s7⟩ := hs lam u n hR
  have hb := hR.b_ge
  have hu1 : 1 ≤ u := hu₀.le.trans hR.u_ge
  have hsu := Real.sq_sqrt (by linarith : 0 ≤ u)
  set k := tubeFreq lam n u with hk
  set μ := tubeMu n lam u with hμ
  have hk1 : k₁ ≤ k := ((le_max_left _ _).trans (le_max_left _ _)).trans s1
  have hk2 : k₂ ≤ k := ((le_max_right _ _).trans (le_max_left _ _)).trans s1
  have hk3 : 2 / ε ≤ k := (le_max_right _ _).trans s1
  have hk0 : 1 ≤ k := hk₁.trans hk1
  have hB : ¬u < tubeB (tubeRead n z ω) := fun h => hbad (Or.inl h)
  have hX : ¬(1 / 8 : ℝ) < lam * n * tubeNorm (tubeX (tubeSize A k) k μ (tubeRead n z ω)) :=
    fun h => hbad (Or.inr h)
  have hBk : tubeB (tubeRead n z ω) ≤ k ^ 2 := by
    refine (not_lt.1 hB).trans ?_
    rw [hk, tubeFreq, mul_pow, hsu]
    nlinarith [one_le_pow₀ hb (n := 2)]
  have ht := s7 v hv
  have hm0 : 0 ≤ tubeMass n z w := by unfold tubeMass; positivity
  set m := Real.sqrt (tubeMass n z w) with hm
  have hmm : tubeMass n z w ≤ m ^ 2 := (Real.sq_sqrt hm0).ge
  have hz : tubeMass n z (0 : Plane → ℂ) = 0 := by simp [tubeMass]
  have hm1 : 0 ≤ m := Real.sqrt_nonneg _
  have habs : |tubeMu n lam v| ≤ 3 * k ^ 2 := by
    rw [abs_le]; have := abs_le.1 ht; constructor <;> nlinarith
  have h1 := (hl lam k (tubeMu n lam v) m n hR.lam_pos hb s2 hk1 s3 habs hm1 z ω w 0 hBk heq hmm
    (by rw [hz]; positivity)).1
  have h2 := hr lam k μ (tubeMu n lam v) m 0 n hR.lam_pos hb s2 hk2 s3 s4 s5 ht s6 hm1 le_rfl z ω w
    0 hBk (not_lt.1 hX) heq hmm (by rw [hz]; positivity)
  intro f
  change tubeSob 0 (f - tubeCut (tubeSize A k) f) ≤ _ at h1
  change ∑ p, tubeWt k μ p * ‖tubeCut (tubeSize A k) f p‖ ^ 2 ≤ _ at h2
  rw [zero_div, add_zero] at h2
  have hkp : 0 < k := by linarith
  have hCep : 0 < Ce := by linarith
  -- the part of the low modes off the band
  have h3 : ∀ p, ‖(tubeCut (tubeSize A k) f - tubeRing (tubeSize A k) k μ Ce f) p‖ ^ 2 ≤
      (Ce * k)⁻¹ * (tubeWt k μ p * ‖tubeCut (tubeSize A k) f p‖ ^ 2) := by
    intro p
    have hW : 0 ≤ tubeWt k μ p := by unfold tubeWt; positivity
    simp only [Pi.sub_apply, tubeCut, tubeRing]
    by_cases h4 : lattice_shell p < tubeSize A k
    · by_cases h5 : |gridSymbol p - μ| ≤ Ce * k
      · simp only [h4, h5, and_self, ite_true, sub_self, norm_zero, ne_eq,
          OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]; positivity
      · simp only [h4, h5, and_false, ite_true, ite_false, sub_zero]
        rw [← mul_assoc]
        refine le_mul_of_one_le_left (by positivity) ?_
        rw [inv_mul_eq_div, one_le_div (by positivity)]
        unfold tubeWt; linarith [not_le.1 h5]
    · simp only [h4, false_and, ite_false, sub_self, norm_zero, ne_eq,
          OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]; positivity
  have h6 : tubeSob 0 (tubeCut (tubeSize A k) f - tubeRing (tubeSize A k) k μ Ce f)
      ≤ ε / 2 * m := by
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    rw [project_sob_zero]
    refine (Finset.sum_le_sum fun p _ => h3 p).trans ?_
    rw [← Finset.mul_sum]
    refine (mul_le_mul_of_nonneg_left h2 (by positivity)).trans ?_
    rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith)]
    rw [div_le_iff₀ (by positivity)] at hCe
    rw [inv_mul_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right hCe (by positivity : 0 ≤ k * m ^ 2)]
  have h7 : tubeSob 0 (f - tubeCut (tubeSize A k) f) ≤ ε / 2 * m := by
    refine h1.trans ?_
    rw [mul_comm]
    gcongr
    have h8 : (k ^ 10)⁻¹ ≤ k⁻¹ := by
      gcongr; exact le_self_pow₀ hk0 (by norm_num)
    refine h8.trans ?_
    rw [inv_le_comm₀ (by linarith) (by positivity), inv_div]; exact hk3
  have h9 := project_sob_add (f - tubeCut (tubeSize A k) f)
    (tubeCut (tubeSize A k) f - tubeRing (tubeSize A k) k μ Ce f)
  rw [sub_add_sub_cancel] at h9
  linarith

/-! ### Band vectors spread over the square -/

/-- The sine term of the symbol depends on the absolute value of the representative of least
absolute value, §73.1 [tube:fourier]. -/
private theorem project_sin_sq {n : ℕ} [NeZero n] (j : ZMod n) :
    Real.sin (Real.pi * j.val / n) ^ 2 = Real.sin (Real.pi * j.valMinAbs.natAbs / n) ^ 2 := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hlt := ZMod.val_lt j
  rw [ZMod.valMinAbs_def_pos]
  split_ifs with h
  · rw [Int.natAbs_natCast]
  · have h1 : ((j.val : ℤ) - n).natAbs = n - j.val := by omega
    have h2 : Real.pi * ((n - j.val : ℕ) : ℝ) / n = Real.pi - Real.pi * j.val / n := by
      rw [Nat.cast_sub hlt.le]; field_simp
    rw [h1, h2, Real.sin_pi_sub]

/-- The spacing of the values `sin² (π q / n)` below a quarter period, by which only boundedly many
values of one coordinate lie in the band, §73.4 [tube:annulus]. -/
private theorem project_gap {n q q' : ℕ} (hn : 0 < n) (h : q ≤ q') (h4 : 2 * (q + q') ≤ n) :
    16 * ((q' : ℝ) - q) * ((q' : ℝ) + q) ≤ 4 * (n : ℝ) ^ 2 *
      (Real.sin (Real.pi * q' / n) ^ 2 - Real.sin (Real.pi * q / n) ^ 2) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hpi := Real.pi_pos
  have hq : (q : ℝ) ≤ q' := by exact_mod_cast h
  have hq4 : 2 * ((q : ℝ) + q') ≤ n := by exact_mod_cast h4
  have hq0 : (0 : ℝ) ≤ q := by positivity
  have key : ∀ t : ℝ, 0 ≤ t → 2 * t ≤ n → 2 * t / n ≤ Real.sin (Real.pi * t / n) := by
    intro t ht htn
    have h1 : Real.pi * t / n ≤ Real.pi / 2 := by
      rw [div_le_div_iff₀ hn0 (by norm_num)]; nlinarith
    have h2 := Real.mul_le_sin (by positivity) h1
    have e : 2 / Real.pi * (Real.pi * t / n) = 2 * t / n := by field_simp
    rwa [e] at h2
  have h1 := key (q' - q) (by linarith) (by linarith)
  have h2 := key (q' + q) (by linarith) (by linarith)
  have e : Real.sin (Real.pi * q' / n) ^ 2 - Real.sin (Real.pi * q / n) ^ 2 =
      Real.sin (Real.pi * ((q' : ℝ) - q) / n) * Real.sin (Real.pi * ((q' : ℝ) + q) / n) := by
    have e1 : Real.pi * ((q' : ℝ) - q) / n = Real.pi * q' / n - Real.pi * q / n := by ring
    have e2 : Real.pi * ((q' : ℝ) + q) / n = Real.pi * q' / n + Real.pi * q / n := by ring
    rw [e1, e2, Real.sin_sub, Real.sin_add]
    have p1 := Real.sin_sq_add_cos_sq (Real.pi * q' / n)
    have p2 := Real.sin_sq_add_cos_sq (Real.pi * q / n)
    linear_combination (Real.sin (Real.pi * q / n) ^ 2) * p1 -
      (Real.sin (Real.pi * q' / n) ^ 2) * p2
  have h3 : 0 ≤ 2 * ((q' : ℝ) - q) / n := div_nonneg (by linarith) hn0.le
  have h4' : 0 ≤ 2 * ((q' : ℝ) + q) / n := div_nonneg (by linarith) hn0.le
  calc 16 * ((q' : ℝ) - q) * ((q' : ℝ) + q)
      = 4 * (n : ℝ) ^ 2 * (2 * ((q' : ℝ) - q) / n * (2 * ((q' : ℝ) + q) / n)) := by
        field_simp; ring
    _ ≤ _ := by
        rw [e]
        exact mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 h4' (h3.trans h1)) (by positivity)

/-- Orthogonality in one variable for the characters of the square, §73.4 [tube:annulus]. -/
private theorem project_parseval {n : ℕ} [NeZero n] (h : ZMod n → ℂ) :
    ∑ x : ZMod n, ‖∑ a, h a * ZMod.stdAddChar (a * x)‖ ^ 2 = n * ∑ a, ‖h a‖ ^ 2 := by
  have horth : ∀ a b : ZMod n,
      ∑ x : ZMod n, ZMod.stdAddChar (a * x) * star (ZMod.stdAddChar (b * x)) =
        if a = b then (n : ℂ) else 0 := by
    intro a b
    have h1 := AddChar.sum_mulShift (R' := ℂ) (a - b) (ZMod.isPrimitive_stdAddChar n)
    simp only [ZMod.card, Nat.cast_ite, Nat.cast_zero, sub_eq_zero] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← starRingEnd_apply, ← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul]
    exact congrArg _ (by ring)
  apply Complex.ofReal_injective
  push_cast
  simp only [← Complex.mul_conj', ← starRingEnd_apply] at horth ⊢
  simp only [map_sum, map_mul, Finset.sum_mul_sum]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  have : ∀ b : ZMod n, ∑ x : ZMod n, h a * ZMod.stdAddChar (a * x) *
      (starRingEnd ℂ (h b) * starRingEnd ℂ (ZMod.stdAddChar (b * x))) =
      h a * starRingEnd ℂ (h b) * if a = b then (n : ℂ) else 0 := by
    intro b
    rw [← horth a b, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by ring
  simp only [this, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  ring

/-- Partial Parseval and Cauchy--Schwarz: if every line of frequencies meets the support in at most
`K` points, then every line of sites carries at most `K / n` of the mass, §73.4 [tube:annulus]. -/
private theorem project_row {n : ℕ} [NeZero n] (g : Site n → ℂ) (K : ℝ)
    (hcard : ∀ p₂, ((Finset.univ.filter fun p₁ => g (p₁, p₂) ≠ 0).card : ℝ) ≤ K)
    (x₁ : ZMod n) : ∑ x₂, ‖tubeInv g (x₁, x₂)‖ ^ 2 ≤ K / n * ∑ p, ‖g p‖ ^ 2 := by
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  set h : ZMod n → ℂ := fun p₂ => ∑ p₁, g (p₁, p₂) * ZMod.stdAddChar (p₁ * x₁) with hh
  have hinv : ∀ x₂, tubeInv g (x₁, x₂) = (n : ℂ)⁻¹ * ∑ p₂, h p₂ * ZMod.stdAddChar (p₂ * x₂) := by
    intro x₂
    rw [tubeInv, Fintype.sum_prod_type_right]
    refine congrArg _ (Finset.sum_congr rfl fun p₂ _ => ?_)
    rw [hh, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p₁ _ => ?_
    simp only [Anderson2D.Fourier.phase]
    ring
  have hle : ∀ p₂, ‖h p₂‖ ^ 2 ≤ K * ∑ p₁, ‖g (p₁, p₂)‖ ^ 2 := by
    intro p₂
    set T := Finset.univ.filter fun p₁ => g (p₁, p₂) ≠ 0 with hT
    have h1 : ‖h p₂‖ ≤ ∑ p₁ ∈ T, ‖g (p₁, p₂)‖ := by
      have e : h p₂ = ∑ p₁ ∈ T, g (p₁, p₂) * ZMod.stdAddChar (p₁ * x₁) := by
        rw [hh, hT]
        refine (Finset.sum_filter_of_ne fun p₁ _ h0 => ?_).symm
        exact left_ne_zero_of_mul h0
      rw [e]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p₁ _ => ?_)
      rw [norm_mul, AddChar.norm_apply, mul_one]
    calc ‖h p₂‖ ^ 2 ≤ (∑ p₁ ∈ T, ‖g (p₁, p₂)‖) ^ 2 := by gcongr
      _ ≤ T.card * ∑ p₁ ∈ T, ‖g (p₁, p₂)‖ ^ 2 := sq_sum_le_card_mul_sum_sq
      _ ≤ K * ∑ p₁, ‖g (p₁, p₂)‖ ^ 2 := by
          refine mul_le_mul (hcard p₂) ?_ (by positivity) ((Nat.cast_nonneg _).trans (hcard p₂))
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            fun _ _ _ => by positivity
  calc ∑ x₂, ‖tubeInv g (x₁, x₂)‖ ^ 2
      = ((n : ℝ)⁻¹) ^ 2 * ∑ x₂, ‖∑ p₂, h p₂ * ZMod.stdAddChar (p₂ * x₂)‖ ^ 2 := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun x₂ _ => by
          rw [hinv, norm_mul, norm_inv, Complex.norm_natCast, mul_pow]
    _ = (n : ℝ)⁻¹ * ∑ p₂, ‖h p₂‖ ^ 2 := by
        rw [project_parseval]; field_simp
    _ ≤ (n : ℝ)⁻¹ * ∑ p₂, K * ∑ p₁, ‖g (p₁, p₂)‖ ^ 2 := by
        gcongr with p₂; exact hle p₂
    _ = K / n * ∑ p, ‖g p‖ ^ 2 := by
        rw [← Finset.mul_sum, Fintype.sum_prod_type_right]; ring

/-- One part of a band vector: the second coordinate and the band determine the first one up to
boundedly many values, §73.4 [tube:annulus]. -/
private theorem project_count {n : ℕ} [NeZero n] {N : ℕ} (hN : 4 * (N - 1) ≤ n) {c k μ M : ℝ}
    (hc : 0 < c) (hk : 0 < k) (hM : 0 ≤ M) (T : Finset (ZMod n)) (p₂ : ZMod n)
    (hT : ∀ p₁ ∈ T, p₁.valMinAbs.natAbs < N ∧ |gridSymbol (p₁, p₂) - μ| ≤ M * k ∧
      c * k ≤ p₁.valMinAbs.natAbs) : (T.card : ℝ) ≤ 2 * (M / (16 * c) + 1) := by
  set D := M / (16 * c) with hD
  have hD0 : 0 ≤ D := by positivity
  set q : ZMod n → ℕ := fun j => j.valMinAbs.natAbs with hq
  set Q := T.image q with hQ
  have hfib : T.card ≤ 2 * Q.card := by
    refine Finset.card_le_mul_card_image T 2 fun a _ => ?_
    refine (Finset.card_le_card (t := {(a : ZMod n), -(a : ZMod n)}) fun j hj => ?_).trans
      Finset.card_le_two
    have h1 : j.valMinAbs.natAbs = a := (Finset.mem_filter.1 hj).2
    have h2 := ZMod.coe_valMinAbs j
    rcases Int.natAbs_eq j.valMinAbs with h | h <;> rw [h, h1] at h2
    · exact Finset.mem_insert.2 (Or.inl (by rw [← h2]; simp))
    · exact Finset.mem_insert.2 (Or.inr (Finset.mem_singleton.2 (by rw [← h2]; simp)))
  have hQcard : (Q.card : ℝ) ≤ D + 1 := by
    rcases Q.eq_empty_or_nonempty with h | h
    · rw [h]; simp; linarith
    have hgap : ∀ a ∈ Q, ∀ b ∈ Q, a ≤ b → (b : ℝ) - a ≤ D := by
      intro a ha b hb hab
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 ha
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hb
      obtain ⟨i1, i2, i3⟩ := hT i hi
      obtain ⟨j1, j2, j3⟩ := hT j hj
      simp only [hq] at hab ⊢
      have h1 := project_gap (Nat.pos_of_ne_zero (NeZero.ne n)) hab (by omega)
      rw [← project_sin_sq, ← project_sin_sq] at h1
      have h2 : 4 * (n : ℝ) ^ 2 * (Real.sin (Real.pi * j.val / n) ^ 2 -
          Real.sin (Real.pi * i.val / n) ^ 2) = gridSymbol (j, p₂) - gridSymbol (i, p₂) := by
        simp only [gridSymbol]; ring
      rw [h2] at h1
      have h3 : gridSymbol (j, p₂) - gridSymbol (i, p₂) ≤ 2 * (M * k) := by
        have := abs_le.1 i2; have := abs_le.1 j2; linarith
      have h4 : (0 : ℝ) ≤ (j.valMinAbs.natAbs : ℝ) - i.valMinAbs.natAbs := by
        rw [sub_nonneg]; exact_mod_cast hab
      have h5 : 16 * ((j.valMinAbs.natAbs : ℝ) - i.valMinAbs.natAbs) * (2 * (c * k)) ≤
          2 * (M * k) := by
        refine le_trans ?_ (h1.trans h3)
        gcongr
        linarith
      rw [hD, le_div_iff₀ (by positivity)]
      have h6 : (((j.valMinAbs.natAbs : ℝ) - i.valMinAbs.natAbs) * (16 * c)) * k ≤ M * k := by
        nlinarith
      exact le_of_mul_le_mul_right h6 hk
    have hsub : Q ⊆ Finset.Icc (Q.min' h) (Q.min' h + ⌊D⌋₊) := by
      intro b hb
      have hle := Q.min'_le b hb
      have h1 := hgap _ (Q.min'_mem h) b hb hle
      rw [← Nat.cast_sub hle] at h1
      have h2 := Nat.le_floor h1
      rw [Finset.mem_Icc]
      omega
    have h1 := Finset.card_le_card hsub
    rw [Nat.card_Icc] at h1
    have h2 : Q.card ≤ ⌊D⌋₊ + 1 := by omega
    have h3 : (Q.card : ℝ) ≤ ⌊D⌋₊ + 1 := by exact_mod_cast h2
    linarith [Nat.floor_le hD0]
  have h4 : (T.card : ℝ) ≤ 2 * Q.card := by exact_mod_cast hfib
  linarith

/-- A vector with frequencies in the band `|A_n - μ| ≤ C k` has at most the fraction `C' a / n` of
its mass on a square of side `a`, §73.4 [tube:annulus]. -/
theorem tube_spread (A : ℕ) {c₁ C₁ : ℝ} (hc₁ : 0 < c₁) (Ce : ℝ) : ∃ C k₀ : ℝ, 0 < C ∧ 1 ≤ k₀ ∧
    ∀ (n : ℕ) [NeZero n] (k μ : ℝ), k₀ ≤ k → tubeSize A k ^ 8 ≤ n ^ 3 → c₁ * k ^ 2 ≤ μ →
      μ ≤ C₁ * k ^ 2 → ∀ (f : Site n → ℂ) (a : ℕ) (I I' : Finset (ZMod n)), I.card ≤ a →
      I'.card ≤ a → ∑ x ∈ I ×ˢ I', ‖tubeInv (tubeRing (tubeSize A k) k μ Ce f) x‖ ^ 2 ≤
        C * (a / n) * ∑ p, ‖f p‖ ^ 2 := by
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = Real.sqrt c₁ / (4 * Real.pi) := ⟨_, rfl⟩
  have hc0 : 0 < c := by
    have := Real.sqrt_pos.2 hc₁
    have := Real.pi_pos
    rw [hc]; positivity
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 2 * (|Ce| / (16 * c) + 1) := ⟨_, rfl⟩
  have hK0 : 0 < K := by rw [hK]; positivity
  refine ⟨2 * K, max 1 (2 * |Ce| / c₁), by positivity, le_max_left _ _, ?_⟩
  intro n _ k μ hk hN hμ _ f a I I' hI hI'
  have hk1 : 1 ≤ k := (le_max_left _ _).trans hk
  have hk0 : 0 < k := by linarith
  have hkC : 2 * |Ce| ≤ k * c₁ := by
    have := (le_max_right _ _).trans hk
    rwa [div_le_iff₀ hc₁] at this
  set N := tubeSize A k with hNdef
  have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  -- the low modes have no aliasing
  have hNn : 4 * (N - 1) ≤ n := by
    have h1 : (N ^ 2) ^ 3 ≤ n ^ 3 := by
      refine le_trans ?_ hN
      rw [← pow_mul]
      exact Nat.pow_le_pow_right (by rw [hNdef]; exact Nat.two_pow_pos _) (by norm_num)
    have h2 : N ^ 2 ≤ n := (Nat.pow_le_pow_iff_left (by norm_num)).1 h1
    have h3 : 4 * (N - 1) ≤ N ^ 2 := by
      have h4 : 1 ≤ N := by rw [hNdef]; exact Nat.two_pow_pos _
      zify [h4]
      nlinarith [sq_nonneg ((N : ℤ) - 2)]
    exact h3.trans h2
  set R := tubeRing N k μ Ce f with hR
  -- a frequency of the band
  have hsupp : ∀ p, R p ≠ 0 → (p.1.valMinAbs.natAbs < N ∧ p.2.valMinAbs.natAbs < N) ∧
      |gridSymbol p - μ| ≤ |Ce| * k ∧
      c * k ≤ max (p.1.valMinAbs.natAbs : ℝ) p.2.valMinAbs.natAbs := by
    intro p hp
    rw [hR, tubeRing] at hp
    split_ifs at hp with h
    swap
    · exact absurd rfl hp
    obtain ⟨h1, h2⟩ := h
    have h3 : |gridSymbol p - μ| ≤ |Ce| * k :=
      h2.trans (mul_le_mul_of_nonneg_right (le_abs_self _) hk0.le)
    refine ⟨by simpa only [lattice_shell, max_lt_iff] using h1, h3, ?_⟩
    have h4 : c₁ * k ^ 2 / 2 ≤ gridSymbol p := by
      have := abs_le.1 h3
      nlinarith [mul_le_mul_of_nonneg_right hkC hk0.le]
    set m := max (p.1.valMinAbs.natAbs : ℝ) p.2.valMinAbs.natAbs with hm
    have hm0 : 0 ≤ m := le_max_of_le_left (by positivity)
    have h5 : gridSymbol p ≤ 4 * Real.pi ^ 2 * (2 * m ^ 2) := by
      refine (gridSymbol_bounds p).2.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      have key : ∀ j : ZMod n, (j.valMinAbs.natAbs : ℝ) ≤ m →
          (j.valMinAbs : ℝ) ^ 2 ≤ m ^ 2 := by
        intro j hj
        refine sq_le_sq.2 ?_
        rw [abs_of_nonneg hm0, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
        exact hj
      have e1 := key p.1 (le_max_left _ _)
      have e2 := key p.2 (le_max_right _ _)
      unfold freqSq; linarith
    have h6 : (c * k) ^ 2 ≤ m ^ 2 := by
      have e : (c * k) ^ 2 = c₁ * k ^ 2 / (16 * Real.pi ^ 2) := by
        rw [hc, mul_pow, div_pow, Real.sq_sqrt hc₁.le]; ring
      have := Real.pi_pos
      rw [e, div_le_iff₀ (by positivity)]
      nlinarith
    exact (abs_le_of_sq_le_sq' h6 hm0).2
  -- the two parts
  set g₁ : Site n → ℂ := fun p =>
    if p.2.valMinAbs.natAbs ≤ p.1.valMinAbs.natAbs then R p else 0 with hg₁
  set g₂ : Site n → ℂ := fun p =>
    if p.2.valMinAbs.natAbs ≤ p.1.valMinAbs.natAbs then 0 else R p with hg₂
  have hsplit : ∀ p, R p = g₁ p + g₂ p := by
    intro p; simp only [hg₁, hg₂]; split_ifs <;> simp
  have hmass : (∑ p, ‖g₁ p‖ ^ 2) + (∑ p, ‖g₂ p‖ ^ 2) ≤ ∑ p, ‖f p‖ ^ 2 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun p _ => ?_
    have h1 : ‖R p‖ ^ 2 ≤ ‖f p‖ ^ 2 := by
      rw [hR, tubeRing]
      split_ifs
      · exact le_rfl
      · simp
    have h2 : ‖g₁ p‖ ^ 2 + ‖g₂ p‖ ^ 2 = ‖R p‖ ^ 2 := by
      simp only [hg₁, hg₂]; split_ifs <;> simp
    rw [h2]; exact h1
  -- the first part on the lines `x₁ ∈ I`
  have hrow₁ : ∀ x₁, ∑ x₂, ‖tubeInv g₁ (x₁, x₂)‖ ^ 2 ≤ K / n * ∑ p, ‖g₁ p‖ ^ 2 := by
    refine project_row g₁ K fun p₂ => ?_
    rw [hK]
    refine project_count hNn (μ := μ) hc0 hk0 (abs_nonneg Ce) _ p₂ fun p₁ hp => ?_
    have h0 := (Finset.mem_filter.1 hp).2
    simp only [hg₁] at h0
    split_ifs at h0 with hle
    swap
    · exact absurd rfl h0
    obtain ⟨⟨a1, -⟩, a2, a3⟩ := hsupp _ h0
    have hle' : (p₂.valMinAbs.natAbs : ℝ) ≤ p₁.valMinAbs.natAbs := by exact_mod_cast hle
    exact ⟨a1, a2, a3.trans_eq (max_eq_left hle')⟩
  -- the second part with the coordinates exchanged
  set g₃ : Site n → ℂ := fun p => g₂ p.swap with hg₃
  have hrow₂ : ∀ x₂, ∑ x₁, ‖tubeInv g₃ (x₂, x₁)‖ ^ 2 ≤ K / n * ∑ p, ‖g₃ p‖ ^ 2 := by
    refine project_row g₃ K fun p₁ => ?_
    rw [hK]
    refine project_count hNn (μ := μ) hc0 hk0 (abs_nonneg Ce) _ p₁ fun p₂ hp => ?_
    have h0 := (Finset.mem_filter.1 hp).2
    simp only [hg₃, hg₂, Prod.swap_prod_mk] at h0
    split_ifs at h0 with hle
    · exact absurd rfl h0
    obtain ⟨⟨-, a1⟩, a2, a3⟩ := hsupp _ h0
    have hsym : gridSymbol (p₂, p₁) = gridSymbol (p₁, p₂) := by
      simp only [gridSymbol]; ring
    have hle' : (p₁.valMinAbs.natAbs : ℝ) ≤ p₂.valMinAbs.natAbs := by
      exact_mod_cast (not_le.1 hle).le
    exact ⟨a1, hsym ▸ a2, a3.trans_eq (max_eq_right hle')⟩
  have hswap : ∀ x : Site n, tubeInv g₃ x.swap = tubeInv g₂ x := by
    intro x
    unfold tubeInv
    refine congrArg _ (Fintype.sum_equiv (Equiv.prodComm _ _) _ _ fun p => ?_)
    simp only [hg₃, Equiv.prodComm_apply, Anderson2D.Fourier.phase, Prod.fst_swap, Prod.snd_swap]
    ring
  have hmass₃ : ∑ p, ‖g₃ p‖ ^ 2 = ∑ p, ‖g₂ p‖ ^ 2 :=
    Equiv.sum_comp (Equiv.prodComm (ZMod n) (ZMod n)) fun p => ‖g₂ p‖ ^ 2
  have hpart : ∀ (J : Finset (ZMod n)) (F : ZMod n → ℝ) (B : ℝ), J.card ≤ a → 0 ≤ B →
      (∀ x, F x ≤ K / n * B) → ∑ x ∈ J, F x ≤ a * (K / n * B) := by
    intro J F B hJ hB hF
    refine (Finset.sum_le_card_nsmul J F _ fun x _ => hF x).trans ?_
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hJ) (by positivity)
  have h₁ : ∑ x ∈ I ×ˢ I', ‖tubeInv g₁ x‖ ^ 2 ≤ a * (K / n * ∑ p, ‖g₁ p‖ ^ 2) := by
    rw [Finset.sum_product]
    refine hpart I _ _ hI (by positivity) fun x₁ => le_trans ?_ (hrow₁ x₁)
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => by positivity
  have h₂ : ∑ x ∈ I ×ˢ I', ‖tubeInv g₂ x‖ ^ 2 ≤ a * (K / n * ∑ p, ‖g₂ p‖ ^ 2) := by
    rw [Finset.sum_product_right]
    refine hpart I' _ _ hI' (by positivity) fun x₂ => ?_
    rw [← hmass₃]
    refine le_trans ?_ (hrow₂ x₂)
    have e : ∀ x₁, tubeInv g₂ (x₁, x₂) = tubeInv g₃ (x₂, x₁) := fun x₁ => (hswap (x₁, x₂)).symm
    simp only [e]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => by positivity
  have hadd : ∀ x, tubeInv R x = tubeInv g₁ x + tubeInv g₂ x := by
    intro x
    simp only [tubeInv, ← mul_add, ← Finset.sum_add_distrib, ← add_mul, ← hsplit]
  calc ∑ x ∈ I ×ˢ I', ‖tubeInv R x‖ ^ 2
      ≤ ∑ x ∈ I ×ˢ I', (2 * ‖tubeInv g₁ x‖ ^ 2 + 2 * ‖tubeInv g₂ x‖ ^ 2) := by
        refine Finset.sum_le_sum fun x _ => ?_
        rw [hadd x]
        have := norm_add_le (tubeInv g₁ x) (tubeInv g₂ x)
        have h0 := norm_nonneg (tubeInv g₁ x + tubeInv g₂ x)
        nlinarith [sq_nonneg (‖tubeInv g₁ x‖ - ‖tubeInv g₂ x‖)]
    _ ≤ 2 * (a * (K / n * ∑ p, ‖g₁ p‖ ^ 2)) + 2 * (a * (K / n * ∑ p, ‖g₂ p‖ ^ 2)) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        gcongr
    _ = 2 * K * (a / n) * ((∑ p, ‖g₁ p‖ ^ 2) + (∑ p, ‖g₂ p‖ ^ 2)) := by ring
    _ ≤ 2 * K * (a / n) * ∑ p, ‖f p‖ ^ 2 :=
        mul_le_mul_of_nonneg_left hmass (by positivity)

/-! ### Small balls -/

/-- The side of a square of the range is at least the scaled energy, §73.1 [tube:fourier]. -/
private theorem project_side_large {ds u₀ lam u : ℝ} {n : ℕ} (hu₀ : 1 ≤ u₀)
    (hr : TubeRange ds u₀ lam u n) : u ≤ n := by
  have h0 := hr.lam_pos
  have hu : 1 ≤ u := hu₀.trans hr.u_ge
  have hp := Real.pi_gt_three
  have h1 : 4 * Real.pi * u ≤ Real.log (invDisorder lam) := by
    have h := hr.u_le
    unfold edgeShift at h
    rw [one_div, inv_mul_eq_div, le_div_iff₀ (by positivity)] at h
    linarith
  have h2 : Real.log (invDisorder lam) = -(2 * Real.log lam) := by
    unfold invDisorder; rw [Real.log_inv, Real.log_pow]; norm_num
  have h3 : lam ≤ Real.exp (-u) := by
    rw [← Real.log_le_iff_le_exp h0]; nlinarith
  have h4 : lam * u ≤ 1 := by
    calc lam * u ≤ Real.exp (-u) * Real.exp u := by
          gcongr; linarith [Real.add_one_le_exp u]
      _ = 1 := by rw [← Real.exp_add]; simp
  exact le_of_mul_le_mul_left (h4.trans hr.b_ge) h0

/-- A ball of radius at most `c n` in the plateau of `χ` that carries half of the mass forces the
bad event, §73.4 [tube:annulus]. -/
theorem tube_core : ∃ A₀ : ℕ, ∀ A ≥ A₀, ∃ c u₀ : ℝ, 0 < c ∧ c ≤ 1 / 8 ∧ 1 < u₀ ∧
    ∀ (lam u v : ℝ) (n : ℕ) [NeZero n], TubeRange 1 u₀ lam u n →
      |v - u| ≤ Real.sqrt u / (2 * (lam * n)) → ∀ (z : Plane) (ω : Plane → ℝ) (w : Plane → ℂ),
      TubeEq lam n (tubeMu n lam v) z ω w 0 → tubeMass n z w ≤ 1 → ∀ (y : Plane) (m : ℕ),
      (m : ℝ) ≤ c * n → (∀ x ∈ pball y m, (z.1 : ℝ) + n / 4 ≤ x.1 ∧ (x.1 : ℝ) ≤ z.1 + 3 * n / 4 ∧
        (z.2 : ℝ) + n / 4 ≤ x.2 ∧ (x.2 : ℝ) ≤ z.2 + 3 * n / 4) →
      1 / 2 ≤ ∑ x ∈ pball y m, ‖w x‖ ^ 2 → tubeRead n z ω ∈ tubeBad n A lam u u (1 / 8) := by
  obtain ⟨A₀, hp⟩ := tube_project
  refine ⟨A₀, fun A hA => ?_⟩
  obtain ⟨Ce, u₁, hCe, hu₁, hp⟩ := hp A hA (1 / 8) (by norm_num)
  obtain ⟨C, k₀, hC, hk₀, hsp⟩ := tube_spread A (c₁ := 1 / 2) (C₁ := 2) (by norm_num) Ce
  obtain ⟨u₂, hu₂, hs⟩ := tube_scales A k₀ (c₀ := 1) one_pos
  -- a square of side `2m+1 ≤ 3 c n` when `c n ≥ 1`; the case `m = 0` needs `n` large
  obtain ⟨c, hc, hc8, hcC⟩ : ∃ c : ℝ, 0 < c ∧ c ≤ 1 / 8 ∧ C * (3 * c) ≤ 1 / 64 := by
    refine ⟨min (1 / 8) (1 / (192 * C)), by positivity, min_le_left _ _, ?_⟩
    calc C * (3 * min (1 / 8) (1 / (192 * C))) ≤ C * (3 * (1 / (192 * C))) := by
          gcongr; exact min_le_right _ _
      _ = 1 / 64 := by field_simp; norm_num
  refine ⟨c, max (max 32 c⁻¹) (max u₁ u₂), hc, hc8,
    lt_max_of_lt_left (lt_max_of_lt_left (by norm_num)), ?_⟩
  intro lam u v n _ hr hv z ω w heq hmass y m hm hy hhalf
  have hn := project_side_large (le_max_of_le_left (le_max_of_le_left (by norm_num))) hr
  have hu := hr.u_ge
  have hn32 : (32 : ℝ) ≤ n := (((le_max_left _ _).trans (le_max_left _ _)).trans hu).trans hn
  have hnc : c⁻¹ ≤ n := (((le_max_right _ _).trans (le_max_left _ _)).trans hu).trans hn
  have hn32' : 32 ≤ n := by exact_mod_cast hn32
  have hn0 : (0 : ℝ) < n := by linarith
  have hr₁ : TubeRange 1 u₁ lam u n :=
    ⟨hr.lam_pos, ((le_max_left _ _).trans (le_max_right _ _)).trans hu, hr.u_le, hr.b_ge, hr.b_le⟩
  have hr₂ : TubeRange 1 u₂ lam u n :=
    ⟨hr.lam_pos, ((le_max_right _ _).trans (le_max_right _ _)).trans hu, hr.u_le, hr.b_ge, hr.b_le⟩
  obtain ⟨s1, s2, s3, s4, s5, s6, -⟩ := hs lam u n hr₂
  set k := tubeFreq lam n u with hk
  set μ := tubeMu n lam u with hμ
  by_contra hbad
  have h1 := hp lam u v n hr₁ hv z ω w hbad heq
  simp only at h1
  set f := tubeCutHat n (3 / 16) z w with hf
  set R := tubeRing (tubeSize A k) k μ Ce f with hR
  -- the position of a point of the ball
  let pos : Plane → Site n := fun x => (((x.1 - z.1 : ℤ) : ZMod n), ((x.2 - z.2 : ℤ) : ZMod n))
  have hval : ∀ x ∈ pball y m, (((pos x).1.val : ℕ) : ℤ) = x.1 - z.1 ∧
      (((pos x).2.val : ℕ) : ℤ) = x.2 - z.2 := by
    intro x hx
    obtain ⟨a1, a2, a3, a4⟩ := hy x hx
    have b1 : (0 : ℤ) ≤ x.1 - z.1 := by
      have : (z.1 : ℝ) ≤ x.1 := by linarith
      have : z.1 ≤ x.1 := by exact_mod_cast this
      omega
    have b2 : x.1 - z.1 < n := by
      have : (x.1 : ℝ) < z.1 + n := by linarith
      have : x.1 < z.1 + n := by exact_mod_cast this
      omega
    have b3 : (0 : ℤ) ≤ x.2 - z.2 := by
      have : (z.2 : ℝ) ≤ x.2 := by linarith
      have : z.2 ≤ x.2 := by exact_mod_cast this
      omega
    have b4 : x.2 - z.2 < n := by
      have : (x.2 : ℝ) < z.2 + n := by linarith
      have : x.2 < z.2 + n := by exact_mod_cast this
      omega
    simp only [pos, ZMod.val_intCast]
    exact ⟨Int.emod_eq_of_lt b1 b2, Int.emod_eq_of_lt b3 b4⟩
  have hread : ∀ x ∈ pball y m, tubeInv f (pos x) = w x := by
    intro x hx
    obtain ⟨v1, v2⟩ := hval x hx
    obtain ⟨a1, a2, a3, a4⟩ := hy x hx
    have r1 : (((pos x).1.val : ℕ) : ℝ) = x.1 - z.1 := by
      have : (((pos x).1.val : ℤ) : ℝ) = ((x.1 - z.1 : ℤ) : ℝ) := by rw [v1]
      push_cast at this; exact this
    have r2 : (((pos x).2.val : ℕ) : ℝ) = x.2 - z.2 := by
      have : (((pos x).2.val : ℤ) : ℝ) = ((x.2 - z.2 : ℤ) : ℝ) := by rw [v2]
      push_cast at this; exact this
    have hc1 := (tubeChi_facts n hn32' (pos x)).2.1 (by rw [r1, le_div_iff₀ hn0]; linarith)
      (by rw [r1, div_le_iff₀ hn0]; linarith) (by rw [r2, le_div_iff₀ hn0]; linarith)
      (by rw [r2, div_le_iff₀ hn0]; linarith)
    rw [hf, tubeCutHat, (tubeHat_inv _).1, hc1, Complex.ofReal_one, one_mul, tubeRead, v1, v2]
    exact congrArg w (Prod.ext (add_sub_cancel _ _) (add_sub_cancel _ _))
  have hinj : Set.InjOn pos (pball y m) := by
    intro x hx x' hx' he
    have h1 := hval x hx
    have h2 := hval x' hx'
    rw [he] at h1
    exact Prod.ext (by linarith [h1.1, h2.1]) (by linarith [h1.2, h2.2])
  -- the ball lies in a product of two sets of `2m+1` coordinates
  let I : Finset (ZMod n) := (Finset.Ico (y.1 - m) (y.1 - m + ((2 * m + 1 : ℕ) : ℤ))).image
    fun i => ((i - z.1 : ℤ) : ZMod n)
  let I' : Finset (ZMod n) := (Finset.Ico (y.2 - m) (y.2 - m + ((2 * m + 1 : ℕ) : ℤ))).image
    fun i => ((i - z.2 : ℤ) : ZMod n)
  have hIc : I.card ≤ 2 * m + 1 := Finset.card_image_le.trans (by rw [Int.card_Ico]; omega)
  have hIc' : I'.card ≤ 2 * m + 1 := Finset.card_image_le.trans (by rw [Int.card_Ico]; omega)
  have hsub : (pball y m).image pos ⊆ I ×ˢ I' := by
    intro q hq
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hq
    simp only [pball, square, Finset.mem_product] at hx
    exact Finset.mem_product.2 ⟨Finset.mem_image.2 ⟨x.1, hx.1, rfl⟩,
      Finset.mem_image.2 ⟨x.2, hx.2, rfl⟩⟩
  have h2 := hsp n k μ s1 s3 (by linarith) s5 f (2 * m + 1) I I' hIc hIc'
  -- the total mass of `f`
  have hfm : ∑ p, ‖f p‖ ^ 2 ≤ tubeMass n z w := project_cut_mass hn32' _ z w
  have hrem : ∑ q, ‖tubeInv (f - R) q‖ ^ 2 ≤ 1 / 64 := by
    have h3 := (tubeHat_inv (tubeInv (f - R))).2.2
    rw [(tubeHat_inv (f - R)).2.1] at h3
    rw [← h3, ← project_sob_zero]
    have h4 : 0 ≤ tubeSob 0 (f - R) := Real.sqrt_nonneg _
    have h5 : Real.sqrt (tubeMass n z w) ≤ 1 := Real.sqrt_le_one.2 hmass
    have h6 : tubeSob 0 (f - R) ≤ 1 / 8 := h1.trans (by linarith)
    nlinarith
  have hadd : ∀ q, tubeInv f q = tubeInv R q + tubeInv (f - R) q := by
    intro q
    simp only [tubeInv, ← mul_add, ← Finset.sum_add_distrib, ← add_mul, Pi.sub_apply,
      add_sub_cancel]
  have hfin : ∑ x ∈ pball y m, ‖w x‖ ^ 2 ≤ 2 * (C * ((2 * m + 1 : ℕ) / n)) + 2 * (1 / 64) := by
    calc ∑ x ∈ pball y m, ‖w x‖ ^ 2 = ∑ x ∈ pball y m, ‖tubeInv f (pos x)‖ ^ 2 :=
          Finset.sum_congr rfl fun x hx => by rw [hread x hx]
      _ = ∑ q ∈ (pball y m).image pos, ‖tubeInv f q‖ ^ 2 :=
          (Finset.sum_image (f := fun q => ‖tubeInv f q‖ ^ 2) hinj).symm
      _ ≤ ∑ q ∈ I ×ˢ I', ‖tubeInv f q‖ ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      _ ≤ ∑ q ∈ I ×ˢ I', (2 * ‖tubeInv R q‖ ^ 2 + 2 * ‖tubeInv (f - R) q‖ ^ 2) := by
          refine Finset.sum_le_sum fun q _ => ?_
          rw [hadd q]
          have := norm_add_le (tubeInv R q) (tubeInv (f - R) q)
          have h0 := norm_nonneg (tubeInv R q + tubeInv (f - R) q)
          nlinarith [sq_nonneg (‖tubeInv R q‖ - ‖tubeInv (f - R) q‖)]
      _ ≤ 2 * (C * ((2 * m + 1 : ℕ) / n) * ∑ p, ‖f p‖ ^ 2) + 2 * (1 / 64) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
          gcongr
          exact (Finset.sum_le_univ_sum_of_nonneg fun _ => by positivity).trans hrem
      _ ≤ 2 * (C * ((2 * m + 1 : ℕ) / n) * 1) + 2 * (1 / 64) := by
          gcongr; exact hfm.trans hmass
      _ = _ := by ring
  have hside : ((2 * m + 1 : ℕ) : ℝ) / n ≤ 3 * c := by
    rw [div_le_iff₀ hn0]
    push_cast
    have : 1 ≤ c * n := by rwa [inv_le_iff_one_le_mul₀ hc, mul_comm] at hnc
    linarith
  have : C * (((2 * m + 1 : ℕ) : ℝ) / n) ≤ 1 / 64 := (by gcongr : _ ≤ C * (3 * c)).trans hcC
  linarith

end AndersonEdge
