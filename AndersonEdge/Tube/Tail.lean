module

public import AndersonEdge.Count.MarkLaw
public import AndersonEdge.Plane.Small
public import AndersonEdge.Tube.Marked
public import AndersonEdge.Tube.Project

/-!
# States with a small radius

(73.2) [tube:tail] on tori and on the plane: each witness of a small radius lies in the plateau of
at least `c n²` squares, which are all bad.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace AndersonEdge

variable {sg lam : ℝ}

/-! ### The range -/

/-- The range with a constant `d_* ≤ 1` and a threshold is the range with the constant one and a
smaller threshold. -/
private theorem tubeTail_range_one {ds u₀ u₁ u : ℝ} {n : ℕ} (h : TubeRange ds u₀ lam u n)
    (hd : ds ≤ 1) (hu : u₁ ≤ u₀) : TubeRange 1 u₁ lam u n where
  lam_pos := h.lam_pos
  u_ge := hu.trans h.u_ge
  u_le := h.u_le
  b_ge := h.b_ge
  b_le := h.b_le.trans (by gcongr)

/-- Below the edge the disorder is exponentially small, hence `n ≥ 3`. -/
private theorem tubeTail_side_three (h0 : 0 < lam) {u : ℝ} (hu : 1 < u) (h : u ≤ edgeShift lam)
    {n : ℕ} (hn : 1 ≤ lam * n) : 3 ≤ n := by
  have hp := Real.pi_gt_three
  have h1 : 4 * Real.pi * u ≤ Real.log (invDisorder lam) := by
    unfold edgeShift at h
    rw [one_div, inv_mul_eq_div, le_div_iff₀ (by positivity)] at h
    linarith
  have h2 : Real.log (invDisorder lam) = -(2 * Real.log lam) := by
    unfold invDisorder; rw [Real.log_inv, Real.log_pow]; norm_num
  have h3 : lam ≤ Real.exp (-6) := by
    rw [← Real.log_le_iff_le_exp h0]; nlinarith
  have h4 : Real.exp (-6) < 1 / 3 := by
    rw [Real.exp_neg, one_div]
    exact inv_strictAnti₀ (by norm_num) (by linarith [Real.add_one_le_exp (6 : ℝ)])
  have h5 : (2 : ℝ) < n := by
    have : (0 : ℝ) < n := by
      by_contra hc
      have : (n : ℝ) = 0 := le_antisymm (not_lt.1 hc) (Nat.cast_nonneg _)
      rw [this] at hn; norm_num at hn
    nlinarith
  exact_mod_cast h5

/-! ### The corners of the squares around a half-mass ball -/

/-- There are at least `n/24` integers `a` with `[a - m, a + m] ⊆ [n/4, 3n/4]`. -/
private theorem tubeTail_mids {n m : ℕ} (hn : 3 ≤ n) (hm : 16 * m ≤ n) : ∃ T : Finset ℤ,
    n ≤ 24 * T.card ∧ ∀ a ∈ T, 0 ≤ a ∧ a < n ∧ (n : ℤ) + 4 * m ≤ 4 * a ∧
      4 * a + 4 * m ≤ 3 * n := by
  refine ⟨Finset.Ico ((n + 4 * m + 3 : ℤ) / 4) ((3 * n - 4 * m : ℤ) / 4 + 1), ?_,
    fun a ha => ?_⟩
  · rw [Int.card_Ico]
    omega
  · simp only [Finset.mem_Ico] at ha
    omega

/-- The ball of the plane in coordinates. -/
private theorem tubeTail_mem_pball {x z : Plane} {r : ℕ} : z ∈ pball x r ↔ planeDist z x ≤ r := by
  simp only [pball, square, Finset.mem_product, Finset.mem_Ico, planeDist, max_le_iff]
  push_cast
  omega

/-- The alternating sign has modulus one. -/
private theorem tubeTail_stagger_norm (sg : ℝ) (y : Plane) : ‖stagger sg y‖ = 1 := by
  unfold stagger; split_ifs <;> simp

/-- The square read at the origin after the shift by `z` is the square read at `z`. -/
private theorem tubeTail_read_shift (n : ℕ) (g : Plane → ℝ) (z : Plane) :
    (tubeRead n 0 fun x => g (x + 1 • z)) = tubeRead n z g := by
  funext p
  simp [tubeRead, Prod.add_def, add_comm]

/-- Each corner in the middle of the half-mass ball gives a bad square, on the plane. -/
private theorem tubeTail_corner_plane {n m : ℕ} [NeZero n]
    {S : Set (Site n → ℝ)} {ω : Plane → ℝ} {ψ : Plane → ℂ}
    (hcore : ∀ z y : Plane,
      (∀ x ∈ pball y m, (z.1 : ℝ) + n / 4 ≤ x.1 ∧ (x.1 : ℝ) ≤ z.1 + 3 * n / 4 ∧
        (z.2 : ℝ) + n / 4 ≤ x.2 ∧ (x.2 : ℝ) ≤ z.2 + 3 * n / 4) →
      1 / 2 ≤ ∑ x ∈ pball y m, ‖ψ x‖ ^ 2 → tubeRead n z ω ∈ S)
    {y : Plane} (hy : 1 / 2 ≤ ∑ x ∈ pball y m, ‖ψ x‖ ^ 2) {a : Plane}
    (ha1 : (n : ℤ) + 4 * m ≤ 4 * a.1 ∧ 4 * a.1 + 4 * m ≤ 3 * n)
    (ha2 : (n : ℤ) + 4 * m ≤ 4 * a.2 ∧ 4 * a.2 + 4 * m ≤ 3 * n) :
    tubeRead n (y - a) ω ∈ S ∧ 1 / 2 ≤ ∑ x ∈ square 0 n, ‖ψ (x + (y - a))‖ ^ 2 := by
  constructor
  · refine hcore _ _ (fun x hx => ?_) hy
    have h := tubeTail_mem_pball.1 hx
    simp only [planeDist, max_le_iff] at h
    have e1 : (n : ℤ) + 4 * (y - a).1 ≤ 4 * x.1 ∧ 4 * x.1 ≤ 4 * (y - a).1 + 3 * n ∧
        (n : ℤ) + 4 * (y - a).2 ≤ 4 * x.2 ∧ 4 * x.2 ≤ 4 * (y - a).2 + 3 * n := by
      simp only [Prod.fst_sub, Prod.snd_sub]; omega
    obtain ⟨h1, h2, h3, h4⟩ := e1
    have h1' : (n : ℝ) + 4 * (y - a).1 ≤ 4 * x.1 := by exact_mod_cast h1
    have h2' : 4 * (x.1 : ℝ) ≤ 4 * (y - a).1 + 3 * n := by exact_mod_cast h2
    have h3' : (n : ℝ) + 4 * (y - a).2 ≤ 4 * x.2 := by exact_mod_cast h3
    have h4' : 4 * (x.2 : ℝ) ≤ 4 * (y - a).2 + 3 * n := by exact_mod_cast h4
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  · refine hy.trans ?_
    refine le_of_le_of_eq ?_
      (Finset.sum_map (square 0 n) (Equiv.addRight (y - a)).toEmbedding fun x => ‖ψ x‖ ^ 2)
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun x hx => ?_) fun _ _ _ => by positivity
    have h := tubeTail_mem_pball.1 hx
    simp only [planeDist, max_le_iff] at h
    refine Finset.mem_map.2 ⟨x - (y - a), ?_, by simp⟩
    simp only [square, Finset.mem_product, Finset.mem_Ico, Prod.fst_sub, Prod.snd_sub,
      Prod.fst_zero, Prod.snd_zero]
    have := NeZero.pos n
    omega

/-- A unit state of the plane with radius at most `m` has a ball of radius `m` with half the
mass. -/
private theorem tubeTail_planeHalf {ψ : Plane → ℂ} (hψ : IsUnitVec ψ) {m : ℕ}
    (h : planeRadius ψ ≤ m) : ∃ y, 1 / 2 ≤ ∑ x ∈ pball y m, ‖ψ x‖ ^ 2 := by
  obtain ⟨y, hy⟩ := (planeHalfMassWithin_iff_radius_le hψ m).2 (by exact_mod_cast h)
  refine ⟨y, hy.trans (le_of_eq ?_)⟩
  rw [tsum_eq_sum (s := pball y m) fun z hz =>
    ite_eq_right fun h => hz (tubeTail_mem_pball.2 (by exact_mod_cast h))]
  exact Finset.sum_congr rfl fun z hz => ite_eq_left (by exact_mod_cast tubeTail_mem_pball.1 hz)

/-- Each corner in the middle of the half-mass ball gives a bad square, on a torus. -/
private theorem tubeTail_corner_torus {l n m : ℕ} [NeZero l] [NeZero n]
    {S : Set (Site n → ℝ)} {V : Site l → ℝ} {ψ : Site l → ℂ}
    (hcore : ∀ (x₀ : Site l) (y : Plane),
      (∀ x ∈ pball y m, ((0 : Plane).1 : ℝ) + n / 4 ≤ x.1 ∧
        (x.1 : ℝ) ≤ (0 : Plane).1 + 3 * n / 4 ∧
        ((0 : Plane).2 : ℝ) + n / 4 ≤ x.2 ∧ (x.2 : ℝ) ≤ (0 : Plane).2 + 3 * n / 4) →
      1 / 2 ≤ ∑ x ∈ pball y m, ‖ψ (x₀.1 + (x.1 : ZMod l), x₀.2 + (x.2 : ZMod l))‖ ^ 2 →
      tubeRead n 0 (torusPull x₀ V) ∈ S)
    {y : Site l} (hy : 1 / 2 ≤ ∑ x ∈ tball y m, ‖ψ x‖ ^ 2) {a : Plane}
    (ha1 : (n : ℤ) + 4 * m ≤ 4 * a.1 ∧ 4 * a.1 + 4 * m ≤ 3 * n)
    (ha2 : (n : ℤ) + 4 * m ≤ 4 * a.2 ∧ 4 * a.2 + 4 * m ≤ 3 * n) :
    tubeRead n 0 (torusPull (y.1 - (a.1 : ZMod l), y.2 - (a.2 : ZMod l)) V) ∈ S ∧
      1 / 2 ≤ vecOn ψ (tball (y.1 - (a.1 : ZMod l), y.2 - (a.2 : ZMod l)) n) ^ 2 := by
  obtain ⟨x, hxdef⟩ : ∃ x : Site l, x = (y.1 - (a.1 : ZMod l), y.2 - (a.2 : ZMod l)) :=
    ⟨_, rfl⟩
  have hx1 : x.1 = y.1 - (a.1 : ZMod l) := by rw [hxdef]
  have hx2 : x.2 = y.2 - (a.2 : ZMod l) := by rw [hxdef]
  rw [← hxdef]
  have rep : ∀ s t : ZMod l, cyclicDist s t ≤ m → ∃ d : ℤ, d.natAbs ≤ m ∧ s = t + d := by
    intro s t h
    rcases min_le_iff.1 h with h | h
    · refine ⟨((s - t).val : ℕ), by rw [Int.natAbs_natCast]; exact h, ?_⟩
      rw [Int.cast_natCast, ZMod.natCast_zmod_val]; ring
    · refine ⟨-((t - s).val : ℕ), by rw [Int.natAbs_neg, Int.natAbs_natCast]; exact h, ?_⟩
      rw [Int.cast_neg, Int.cast_natCast, ZMod.natCast_zmod_val]; ring
  have cyc : ∀ (s : ZMod l) (d : ℤ), cyclicDist (s + (d : ZMod l)) s ≤ d.natAbs := by
    intro s d
    rcases le_total 0 d with h | h
    · lift d to ℕ using h
      refine (min_le_left _ _).trans ?_
      simp only [add_sub_cancel_left, Int.cast_natCast, Int.natAbs_natCast]
      rw [ZMod.val_natCast]; exact Nat.mod_le _ _
    · obtain ⟨e, he⟩ := Int.eq_ofNat_of_zero_le (neg_nonneg.2 h)
      obtain rfl : d = -(e : ℤ) := by omega
      refine (min_le_right _ _).trans ?_
      rw [show s - (s + ((-(e : ℤ) : ℤ) : ZMod l)) = (e : ZMod l) by push_cast; ring,
        ZMod.val_natCast]
      simpa using Nat.mod_le e l
  constructor
  · refine hcore x a (fun z hz => ?_) (hy.trans ?_)
    · have h := tubeTail_mem_pball.1 hz
      simp only [planeDist, max_le_iff] at h
      have e1 : (n : ℤ) ≤ 4 * z.1 ∧ 4 * z.1 ≤ 3 * n ∧ (n : ℤ) ≤ 4 * z.2 ∧ 4 * z.2 ≤ 3 * n := by
        omega
      obtain ⟨h1, h2, h3, h4⟩ := e1
      have h1' : (n : ℝ) ≤ 4 * z.1 := by exact_mod_cast h1
      have h2' : 4 * (z.1 : ℝ) ≤ 3 * n := by exact_mod_cast h2
      have h3' : (n : ℝ) ≤ 4 * z.2 := by exact_mod_cast h3
      have h4' : 4 * (z.2 : ℝ) ≤ 3 * n := by exact_mod_cast h4
      simp only [Prod.fst_zero, Prod.snd_zero, Int.cast_zero, zero_add]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
    · classical
      let φ : Plane → Site l := fun z => (x.1 + (z.1 : ZMod l), x.2 + (z.2 : ZMod l))
      have hsub : tball y m ⊆ (pball a m).image φ := by
        intro s hs
        have hs' : torusDist s y ≤ m := by simpa [tball] using hs
        simp only [torusDist, max_le_iff] at hs'
        obtain ⟨d₁, h1, e1⟩ := rep _ _ hs'.1
        obtain ⟨d₂, h2, e2⟩ := rep _ _ hs'.2
        refine Finset.mem_image.2 ⟨(a.1 + d₁, a.2 + d₂), tubeTail_mem_pball.2 ?_, ?_⟩
        · simp only [planeDist, add_sub_cancel_left]; exact max_le h1 h2
        · ext
          · simp only [φ, hx1, e1]; push_cast; ring
          · simp only [φ, hx2, e2]; push_cast; ring
      refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans ?_
      exact Finset.sum_image_le_of_nonneg (g := φ) (f := fun s => ‖ψ s‖ ^ 2)
        fun _ _ => by positivity
  · rw [vecOn, Real.sq_sqrt (by positivity)]
    refine hy.trans (Finset.sum_le_sum_of_subset_of_nonneg (fun s hs => ?_)
      fun _ _ _ => by positivity)
    have hs' : torusDist s y ≤ m := by simpa [tball] using hs
    simp only [torusDist, max_le_iff] at hs'
    obtain ⟨d₁, h1, e1⟩ := rep _ _ hs'.1
    obtain ⟨d₂, h2, e2⟩ := rep _ _ hs'.2
    have f1 : s.1 = x.1 + ((a.1 + d₁ : ℤ) : ZMod l) := by rw [hx1, e1]; push_cast; ring
    have f2 : s.2 = x.2 + ((a.2 + d₂ : ℤ) : ZMod l) := by rw [hx2, e2]; push_cast; ring
    simp only [tball, Finset.mem_filter, Finset.mem_univ, true_and, torusDist, max_le_iff]
    rw [f1, f2]
    exact ⟨(cyc _ _).trans (by omega), (cyc _ _).trans (by omega)⟩

/-- A unit state of a torus with radius at most `m` has a ball of radius `m` with half the
mass. -/
private theorem tubeTail_torusHalf {l : ℕ} [NeZero l] {ψ : Site l → ℂ} (hψ : ∑ y, ‖ψ y‖ ^ 2 = 1)
    {m : ℕ} (h : torusRadius ψ ≤ m) : ∃ y, 1 / 2 ≤ ∑ x ∈ tball y m, ‖ψ x‖ ^ 2 := by
  have hne : {m : ℕ | halfMassWithin ψ m}.Nonempty := by
    refine ⟨l, 0, ?_⟩
    have : ∀ y : Site l, (torusDist y 0 : ℝ) ≤ l := fun y => by
      have : torusDist y 0 ≤ l := max_le ((min_le_left _ _).trans (ZMod.val_lt _).le)
        ((min_le_left _ _).trans (ZMod.val_lt _).le)
      exact_mod_cast this
    simp only [this, ite_true, hψ]; norm_num
  obtain ⟨y, hy⟩ := Nat.sInf_mem hne
  refine ⟨y, hy.trans ?_⟩
  rw [tball, Finset.sum_filter]
  refine Finset.sum_le_sum fun z _ => ?_
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd ((show torusDist z y ≤ torusRadius ψ by exact_mod_cast h1).trans h) h2
  · positivity
  · exact le_rfl

/-! ### Counting -/

/-- The square of a norm in the extended reals. -/
private theorem tubeTail_enorm_sq (z : ℂ) : ‖z‖ₑ ^ 2 = ENNReal.ofReal (‖z‖ ^ 2) := by
  rw [← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]

/-- Half of the mass in the extended reals. -/
private theorem tubeTail_half_le {c : ℝ} (h : 1 / 2 ≤ c) : (2 : ℝ≥0∞)⁻¹ ≤ ENNReal.ofReal c := by
  rw [show (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 2) by
    rw [one_div, ENNReal.ofReal_inv_of_pos two_pos]; simp]
  exact ENNReal.ofReal_le_ofReal h

/-- `1 ≤ 1152 n⁻² · (number of corners) / 2`. -/
private theorem tubeTail_corner_num {n N : ℕ} (hn : 0 < n) (h : n ≤ 24 * N) :
    (1 : ℝ≥0∞) ≤ ENNReal.ofReal (1152 / (n : ℝ) ^ 2) * (((N * N : ℕ) : ℝ≥0∞) * 2⁻¹) := by
  rw [show (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 2) by
    rw [one_div, ENNReal.ofReal_inv_of_pos two_pos]; simp, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_one]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : (n : ℝ) ≤ 24 * N := by exact_mod_cast h
  have h2 : (0 : ℝ) < n := by exact_mod_cast hn
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  push_cast
  nlinarith

/-- The mean number of states with small radius on the plane is at most `1152 n⁻²` times the mean
sum of the local mark, by the mass transport of (6.1) [plane:transport]. -/
private theorem tubeTail_count_plane {M : ℝ} (hM : 0 < M) {J : Set ℝ} (hJ : MeasurableSet J)
    {n m : ℕ} [NeZero n] (hn : 3 ≤ n) (hm : 16 * m ≤ n) {S : Set (Site n → ℝ)}
    (hg : LocalMark (square 0 n) fun (ω : Plane → ℝ) (ψ : Plane → ℂ) =>
      S.indicator (fun _ => ∑ x ∈ square 0 n, ‖ψ x‖ₑ ^ 2) (tubeRead n 0 fun x => sg * ω x))
    (hcore : ∀ ω e ψ, e ∈ J → PlaneState M ω e ψ → ∀ z y : Plane,
      (∀ x ∈ pball y m, (z.1 : ℝ) + n / 4 ≤ x.1 ∧ (x.1 : ℝ) ≤ z.1 + 3 * n / 4 ∧
        (z.2 : ℝ) + n / 4 ≤ x.2 ∧ (x.2 : ℝ) ≤ z.2 + 3 * n / 4) →
      1 / 2 ≤ ∑ x ∈ pball y m, ‖ψ x‖ ^ 2 → tubeRead n z (fun x => sg * ω x) ∈ S) :
    Space.plane.intensity M J (Space.ind fun _ r => r ≤ m) ≤
      ENNReal.ofReal (1152 / (n : ℝ) ^ 2) *
        ∫⁻ ω, planeSum M J (fun _ ψ => S.indicator (fun _ => ∑ x ∈ square 0 n, ‖ψ x‖ₑ ^ 2)
          (tubeRead n 0 fun x => sg * ω x)) ω ∂planeLaw := by
  have ht := plane_transport hM hJ (w := fun _ ω ψ =>
    S.indicator (fun _ => ∑ x ∈ square 0 n, ‖ψ x‖ₑ ^ 2) (tubeRead n 0 fun x => sg * ω x))
    (hg.meas.comp measurable_snd) (fun _ ω ψ c hc => by
      have := hg.smul ω c ψ
      rw [hc, one_pow, ENNReal.ofReal_one, one_mul] at this
      exact this) one_pos
  rw [← ht, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun ω => ?_
  unfold planeSum
  rw [← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun e => iSup₂_le fun ψ hψ => ?_
  refine le_trans ?_ (mul_le_mul_right (le_iSup₂_of_le ψ hψ le_rfl) _)
  by_cases hr : planeRadius ψ ≤ m
  swap
  · simp [Space.ind, hr]
  obtain ⟨y, hy⟩ := tubeTail_planeHalf hψ.2.2 hr
  obtain ⟨T, hTc, hT⟩ := tubeTail_mids hn hm
  have h1 : ((T.card * T.card : ℕ) : ℝ≥0∞) * 2⁻¹ ≤
      ∑' i : Plane, S.indicator (fun _ => ∑ x ∈ square 0 n, ‖ψ (x + 1 • i)‖ₑ ^ 2)
        (tubeRead n 0 fun x => sg * ω (x + 1 • i)) := by
    rw [← (Equiv.subLeft y).tsum_eq]
    refine le_trans ?_ (sum_le_tsum (T ×ˢ T))
    rw [← Finset.card_product, ← nsmul_eq_mul]
    refine Finset.card_nsmul_le_sum _ _ _ fun a ha => ?_
    rw [Finset.mem_product] at ha
    obtain ⟨h2, h3⟩ := tubeTail_corner_plane (n := n) (hcore ω e ψ hψ.1 hψ.2) hy (a := a)
      (hT _ ha.1).2.2 (hT _ ha.2).2.2
    rw [Equiv.subLeft_apply, tubeTail_read_shift n (fun x => sg * ω x), Set.indicator_of_mem h2]
    simp only [tubeTail_enorm_sq, one_smul]
    rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity]
    exact tubeTail_half_le h3
  have h5 := tubeTail_corner_num (by omega) hTc
  have h6 : ∑ x ∈ square 0 1, ‖ψ x‖ₑ ^ 2 = ‖ψ 0‖ₑ ^ 2 := by
    have : square 0 1 = {(0 : Plane)} := by
      ext x
      simp only [square, Finset.mem_product, Finset.mem_Ico, Finset.mem_singleton, Prod.ext_iff,
        Prod.fst_zero, Prod.snd_zero]
      push_cast
      omega
    rw [this, Finset.sum_singleton]
  beta_reduce
  rw [h6]
  simp only [Space.ind, hr, ite_true]
  calc ‖ψ 0‖ₑ ^ 2 * 1 ≤ ‖ψ 0‖ₑ ^ 2 * (ENNReal.ofReal (1152 / (n : ℝ) ^ 2) * _) :=
        mul_le_mul_right (h5.trans (mul_le_mul_right h1 _)) _
    _ = _ := by ring

/-- The mean number of states with small radius on a torus is at most `1152 n⁻²` times the average
over the corners of the mean mass on the bad squares. -/
private theorem tubeTail_count_torus {M : ℝ} (hM : 0 < M) (hs : IsEdgeSign sg) {J : Set ℝ}
    (hJ : MeasurableSet J) {l n m : ℕ} [NeZero n] (hl : 0 < l) (hnl : n ≤ l) (hn : 3 ≤ n)
    (hm : 16 * m ≤ n) {S : Set (Site n → ℝ)} (hS : MeasurableSet S) {K : ℝ≥0∞}
    (hcore : ∀ [NeZero l] (V : Site l → ℝ) e ψ, e ∈ J → TorusState M (fun y => sg * V y) e ψ →
      ∀ (x₀ : Site l) (y : Plane), (∀ x ∈ pball y m, ((0 : Plane).1 : ℝ) + n / 4 ≤ x.1 ∧
        (x.1 : ℝ) ≤ (0 : Plane).1 + 3 * n / 4 ∧
        ((0 : Plane).2 : ℝ) + n / 4 ≤ x.2 ∧ (x.2 : ℝ) ≤ (0 : Plane).2 + 3 * n / 4) →
      1 / 2 ≤ ∑ x ∈ pball y m, ‖ψ (x₀.1 + (x.1 : ZMod l), x₀.2 + (x.2 : ZMod l))‖ ^ 2 →
      tubeRead n 0 (torusPull x₀ V) ∈ S)
    (hbad : ∀ [NeZero l] (x : Site l), ∫⁻ V, torusSum M J (fun _ ψ =>
      S.indicator (fun _ => ENNReal.ofReal (vecOn ψ (tball x n) ^ 2))
        (tubeRead n 0 (torusPull x V))) (fun y => sg * V y) ∂noiseLaw l ≤ K) :
    (Space.torus l hl).intensity M J (Space.ind fun _ r => r ≤ m) ≤
      ENNReal.ofReal (1152 / (n : ℝ) ^ 2) * K := by
  have : NeZero l := ⟨hl.ne'⟩
  have hs' := noiseLaw_sign (l := l) hs
  have hss : sg * sg = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hF : ∀ r : ℕ, Measurable fun e : ℝ => Space.ind (fun _ r => r ≤ m) e r := fun r =>
    measurable_const
  have e1 : ∫⁻ ω, torusSum M J (fun e (ψ : Site l → ℂ) =>
        Space.ind (fun _ r => r ≤ m) e (torusRadius ψ)) ω ∂noiseLaw l =
      ∫⁻ V, torusSum M J (fun e (ψ : Site l → ℂ) =>
        Space.ind (fun _ r => r ≤ m) e (torusRadius ψ)) (fun y => sg * V y) ∂noiseLaw l := by
    have hae := ((Space.torus l hl).meas hM hJ hF).1
    have hae : AEMeasurable (torusSum M J (fun e (ψ : Site l → ℂ) =>
        Space.ind (fun _ r => r ≤ m) e (torusRadius ψ))) (noiseLaw l) := hae
    rw [← hs'.map_eq] at hae
    have h := lintegral_map' hae hs'.measurable.aemeasurable
    rwa [hs'.map_eq] at h
  obtain ⟨g, hg⟩ : ∃ g : Site l → (Site l → ℝ) → (Site l → ℂ) → ℝ≥0∞, g = fun x V ψ =>
      S.indicator (fun _ => ENNReal.ofReal (vecOn ψ (tball x n) ^ 2))
        (tubeRead n 0 (torusPull x V)) := ⟨_, rfl⟩
  have hgm : ∀ x, AEMeasurable (fun V => torusSum M J (fun _ ψ => g x V ψ) (fun y => sg * V y))
      (noiseLaw l) := by
    intro x
    have h := torusSum_mark_aemeasurable (l := l) hM hJ
      (m := fun _ V ψ => g x (fun y => sg * V y) ψ) (by
        have hr : Measurable fun p : ℝ × (Site l → ℝ) × (Site l → ℂ) =>
            tubeRead n 0 (torusPull x fun y => sg * p.2.1 y) := by
          refine measurable_pi_iff.2 fun q => ?_
          exact measurable_const.mul
            ((measurable_pi_apply _).comp (measurable_fst.comp measurable_snd))
        have hv : Measurable fun p : ℝ × (Site l → ℝ) × (Site l → ℂ) =>
            ENNReal.ofReal (vecOn p.2.2 (tball x n) ^ 2) := by
          unfold vecOn; fun_prop
        rw [hg]
        exact hv.indicator (hr hS)) (fun _ V ψ c hc => by
        simp only [hg, vecOn, Pi.smul_apply, smul_eq_mul, norm_mul, hc, one_mul])
    have h' := h.comp_quasiMeasurePreserving hs'.quasiMeasurePreserving
    refine h'.congr (Filter.Eventually.of_forall fun V => ?_)
    have : (fun y => sg * (sg * V y)) = V := by
      funext y; rw [← mul_assoc, hss, one_mul]
    simp only [Function.comp, this]
  obtain ⟨T, hTc, hT⟩ := tubeTail_mids hn hm
  have inj : Set.InjOn (fun a : Plane => ((a.1 : ZMod l), (a.2 : ZMod l)))
      (T ×ˢ T : Finset Plane) := by
    intro a ha b hb hab
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe] at ha hb
    simp only [Prod.mk.injEq, ZMod.intCast_eq_intCast_iff_dvd_sub] at hab
    have k : ∀ s ∈ T, ∀ t ∈ T, (l : ℤ) ∣ t - s → s = t := by
      intro s hs t ht h5
      have h1 := hT s hs
      have h2 := hT t ht
      have := Int.eq_zero_of_abs_lt_dvd h5 (by rw [abs_lt]; constructor <;> omega)
      omega
    exact Prod.ext (k _ ha.1 _ hb.1 hab.1) (k _ ha.2 _ hb.2 hab.2)
  have e2 : ∀ V : Site l → ℝ, torusSum M J (fun e (ψ : Site l → ℂ) =>
        Space.ind (fun _ r => r ≤ m) e (torusRadius ψ)) (fun y => sg * V y) ≤
      ENNReal.ofReal (1152 / (n : ℝ) ^ 2) * ∑ x,
        torusSum M J (fun _ ψ => g x V ψ) (fun y => sg * V y) := by
    intro V
    unfold torusSum
    rw [← Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable, ← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun e => iSup₂_le fun ψ hψ => ?_
    by_cases hr : torusRadius ψ ≤ m
    swap
    · simp [Space.ind, hr]
    obtain ⟨y, hy⟩ := tubeTail_torusHalf hψ.2.2 hr
    have h1 : ((T.card * T.card : ℕ) : ℝ≥0∞) * 2⁻¹ ≤ ∑ x, g x V ψ := by
      classical
      let φ : Plane → Site l := fun a => (y.1 - (a.1 : ZMod l), y.2 - (a.2 : ZMod l))
      have hφ : Set.InjOn φ (T ×ˢ T : Finset Plane) := fun a ha b hb hab =>
        inj ha hb (by
          simp only [φ, Prod.mk.injEq, sub_right_inj] at hab ⊢
          exact hab)
      refine le_trans ?_ (Finset.sum_le_univ_sum_of_nonneg
        (s := (T ×ˢ T).image φ) fun _ => zero_le)
      rw [Finset.sum_image hφ, ← Finset.card_product, ← nsmul_eq_mul]
      refine Finset.card_nsmul_le_sum _ _ _ fun a ha => ?_
      rw [Finset.mem_product] at ha
      obtain ⟨h2, h3⟩ := tubeTail_corner_torus (hcore V e ψ hψ.1 hψ.2) hy (a := a)
        (hT _ ha.1).2.2 (hT _ ha.2).2.2
      simp only [hg, φ]
      rw [Set.indicator_of_mem h2]
      exact tubeTail_half_le h3
    have h2 : ∑ x, g x V ψ ≤ ∑ x, ⨆ (ψ : Site l → ℂ)
        (_ : e ∈ J ∧ TorusState M (fun y => sg * V y) e ψ), g x V ψ :=
      Finset.sum_le_sum fun x _ => le_iSup₂_of_le ψ hψ le_rfl
    simp only [Space.ind, hr, ite_true]
    exact (tubeTail_corner_num (by omega) hTc).trans (mul_le_mul_right (h1.trans h2) _)
  have hl2 : ((l : ℝ≥0∞) ^ 2) ≠ 0 := by simp [hl.ne']
  have hl3 : ((l : ℝ≥0∞) ^ 2) ≠ ⊤ := by simp
  simp only [Space.intensity]
  rw [e1, ENNReal.div_le_iff hl2 hl3]
  refine (lintegral_mono e2).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_finsetSum' _ fun x _ => hgm x,
    mul_assoc]
  refine mul_le_mul_right ((Finset.sum_le_card_nsmul _ _ K fun x _ => ?_).trans ?_) _
  · rw [hg]; exact hbad x
  rw [Finset.card_univ, nsmul_eq_mul, Fintype.card_prod, ZMod.card, mul_comm]
  push_cast; rw [sq]

/-! ### Small intervals of energies -/

/-- The intensity is monotone in the mark. -/
private theorem tubeTail_mark_mono {m m' : ℝ → ℕ → ℝ≥0∞} {J : Set ℝ} (X : Space) (M : ℝ)
    (h1 : ∀ e ∈ J, ∀ r, m e r ≤ m' e r) : X.intensity M J m ≤ X.intensity M J m' := by
  cases X with
  | plane =>
    exact lintegral_mono fun ω => tsum_le_tsum fun e => iSup₂_mono fun ψ hψ =>
      mul_le_mul_right (h1 e hψ.1 _) _
  | torus l hl =>
    have : NeZero l := ⟨hl.ne'⟩
    refine ENNReal.div_le_div_right (lintegral_mono fun ω => tsum_le_tsum fun e =>
      iSup₂_mono fun ψ hψ => h1 e hψ.1 _) _

/-- The intensity of an event is monotone in the event. -/
private theorem tubeTail_ind_mono {F F' : ℝ → ℕ → Prop} {J : Set ℝ} (X : Space) (M : ℝ)
    (h : ∀ e ∈ J, ∀ r, F e r → F' e r) :
    X.intensity M J (Space.ind F) ≤ X.intensity M J (Space.ind F') := by
  refine tubeTail_mark_mono X M fun e he r => ?_
  unfold Space.ind
  split_ifs with a b
  · exact le_rfl
  · exact absurd (h e he r a) b
  · exact zero_le_one
  · exact le_rfl

/-- On a part of the window the intensity is that of the mark cut to the part. -/
private theorem tubeTail_ind_restrict {F : ℝ → ℕ → Prop} {J J' : Set ℝ} (X : Space) (M : ℝ) :
    X.intensity M J (Space.ind fun e r => e ∈ J' ∧ F e r) ≤ X.intensity M J' (Space.ind F) := by
  have h1 : ∀ e r, e ∉ J' → Space.ind (fun e r => e ∈ J' ∧ F e r) e r = 0 := by
    intro e r he; simp [Space.ind, he]
  have h2 : ∀ e r, Space.ind (fun e r => e ∈ J' ∧ F e r) e r ≤ Space.ind F e r := by
    intro e r
    unfold Space.ind
    split_ifs with a b
    · exact le_rfl
    · exact absurd a.2 b
    · exact zero_le_one
    · exact le_rfl
  have key : ∀ {α : Type} (P : α → Prop) (e : ℝ) (w : α → ℝ≥0∞) (r : α → ℕ),
      (⨆ (ψ : α) (_ : e ∈ J ∧ P ψ),
        w ψ * Space.ind (fun e r => e ∈ J' ∧ F e r) e (r ψ)) ≤
      ⨆ (ψ : α) (_ : e ∈ J' ∧ P ψ), w ψ * Space.ind F e (r ψ) := by
    intro α P e w r
    refine iSup₂_le fun ψ hψ => ?_
    by_cases he : e ∈ J'
    · exact le_iSup₂_of_le ψ ⟨he, hψ.2⟩ (mul_le_mul_right (h2 _ _) _)
    · rw [h1 _ _ he, mul_zero]; exact zero_le
  cases X with
  | plane =>
    exact lintegral_mono fun ω => tsum_le_tsum fun e => key _ e _ _
  | torus l hl =>
    have : NeZero l := ⟨hl.ne'⟩
    refine ENNReal.div_le_div_right (lintegral_mono fun ω => tsum_le_tsum fun e => ?_) _
    have h := key (fun ψ => TorusState M ω e ψ) e (fun _ => 1) torusRadius
    simp only [one_mul] at h
    exact h

/-- A bound of the intensity of an event of the radius on small intervals of energies holds on the
whole window, by the cells of §73.4 [tube:annulus]. -/
private theorem tubeTail_cells (hs : IsEdgeSign sg) (h0 : 0 < lam) (X : Space) (F : ℕ → Prop)
    {I : Set ℝ} (hIm : MeasurableSet I) {q : ℝ → ℝ≥0∞} {δ : ℝ} (hδ : 0 < δ)
    (h : ∀ v ∈ I, ∀ S ⊆ I, MeasurableSet S → (∀ u ∈ S, |u - v| ≤ δ) →
      X.intensity (invDisorder lam) (branchSet sg lam S) (Space.ind fun _ r => F r) ≤
        ENNReal.ofReal (lam ^ 2) * ∫⁻ u in S, q u) :
    X.intensity (invDisorder lam) (branchSet sg lam I) (Space.ind fun _ r => F r) ≤
      ENNReal.ofReal (lam ^ 2) * ∫⁻ u in I, q u := by
  have hM : 0 < invDisorder lam := by unfold invDisorder; positivity
  have hJ : ∀ {I : Set ℝ}, MeasurableSet I → MeasurableSet (branchSet sg lam I) :=
    fun h => (measurableSet_branchSet_iff hs h0 _).2 h
  obtain ⟨Λ, -, -, hΛ⟩ := X.exists_markLaw hM (hJ hIm)
  obtain ⟨c, hc⟩ : ∃ c : ℝ → ℝ, c = fun E => invDisorder lam * (shiftedEdge lam - sg * E) :=
    ⟨_, rfl⟩
  have hsm : Measurable c := by rw [hc]; fun_prop
  have hF : MeasurableSet {p : ℝ × ℕ | F p.2} :=
    measurable_snd (MeasurableSet.of_discrete (s := {r | F r}))
  obtain ⟨Λ', hΛ'⟩ : ∃ Λ' : Measure ℝ, Λ' = (Λ.restrict {p | F p.2}).map fun p => c p.1 :=
    ⟨_, rfl⟩
  have hm1 : Measurable fun p : ℝ × ℕ => c p.1 := hsm.comp measurable_fst
  have hval : ∀ S, MeasurableSet S → Λ' S = Λ {p | c p.1 ∈ S ∧ F p.2} := fun S hS => by
    rw [hΛ', Measure.map_apply hm1 hS, Measure.restrict_apply (hm1 hS)]; rfl
  have hbr : ∀ (S : Set ℝ) e, e ∈ branchSet sg lam S ↔ c e ∈ S := fun S e => by
    rw [hc]; exact mem_branchSet_iff hs h0 S e
  have hint : ∀ S, MeasurableSet S → X.intensity (invDisorder lam) (branchSet sg lam I)
      (Space.ind fun e r => e ∈ branchSet sg lam S ∧ F r) = Λ' S := by
    intro S hS
    rw [hval S hS, hΛ _ fun r => ?_]
    · refine Eq.trans ?_ (lintegral_indicator_one (μ := Λ) ((hm1 hS).inter hF))
      refine lintegral_congr fun p => ?_
      by_cases hp : c p.1 ∈ S ∧ F p.2
      · rw [Set.indicator_of_mem (show p ∈ {p : ℝ × ℕ | c p.1 ∈ S ∧ F p.2} from hp)]
        simp [Space.ind, hbr, hp]
      · rw [Set.indicator_of_notMem (show p ∉ {p : ℝ × ℕ | c p.1 ∈ S ∧ F p.2} from hp)]
        simp only [Space.ind, hbr, hp, ite_false]
    · exact Measurable.ite ((hJ hS).inter (MeasurableSet.const (F r))) measurable_const
        measurable_const
  have key := tube_le_of_cells (Λ := Λ') (ν := ENNReal.ofReal (lam ^ 2) • volume.withDensity q)
      (S := I) hδ (fun v hv S hS hSm hd => by
    rw [← hint S hSm, smul_apply, withDensity_apply _ hSm]
    exact (tubeTail_ind_restrict X _).trans (h v hv S hS hSm hd)) (Set.Subset.refl I) hIm
  rw [← hint I hIm, smul_apply, withDensity_apply _ hIm] at key
  exact (tubeTail_ind_mono X _ fun e he r hr => ⟨he, hr⟩).trans key

/-- The factor `1152 n⁻²` of the counting is at most `1152 λ²`, and the constant of the exponent
may be lowered. -/
private theorem tubeTail_final_num {C c c' u₀ : ℝ} (hC : 0 < C) (hc' : c' ≤ c) {S : Set ℝ}
    (hSm : MeasurableSet S) (hu₀ : 1 < u₀) (hS : ∀ u ∈ S, u₀ ≤ u) {n : ℕ} (h0 : 0 < lam)
    (hb : 1 ≤ lam * n) :
    ENNReal.ofReal (1152 / (n : ℝ) ^ 2) * ∫⁻ v in S, ENNReal.ofReal
        (C * Real.exp (-c * v ^ (3 / 4 : ℝ) / Real.sqrt (lam * n))) ≤
      ENNReal.ofReal (lam ^ 2) * ∫⁻ v in S, ENNReal.ofReal
        (1152 * C * Real.exp (-c' * v ^ (3 / 4 : ℝ) / Real.sqrt (lam * n))) := by
  have hn : (0 : ℝ) < n := by
    by_contra hc
    have : (n : ℝ) = 0 := le_antisymm (not_lt.1 hc) (Nat.cast_nonneg _)
    rw [this] at hb; norm_num at hb
  have h1 : 1152 / (n : ℝ) ^ 2 ≤ lam ^ 2 * 1152 := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have h3 : ∫⁻ v in S, ENNReal.ofReal
        (1152 * C * Real.exp (-c' * v ^ (3 / 4 : ℝ) / Real.sqrt (lam * n))) =
      ENNReal.ofReal 1152 * ∫⁻ v in S, ENNReal.ofReal
        (C * Real.exp (-c' * v ^ (3 / 4 : ℝ) / Real.sqrt (lam * n))) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun v => ?_
    rw [← ENNReal.ofReal_mul (by norm_num), mul_assoc]
  rw [h3, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  refine mul_le_mul' (ENNReal.ofReal_le_ofReal h1)
    (setLIntegral_mono' hSm fun u hu => ENNReal.ofReal_le_ofReal ?_)
  have h2 : 0 ≤ u ^ (3 / 4 : ℝ) := Real.rpow_nonneg (by linarith [hS u hu]) _
  gcongr

/-- The radius `1/(2b)` of a cell is admissible at its centre. -/
private theorem tubeTail_width_le {u₀ v n : ℝ} (hu₀ : 1 < u₀) (h : u₀ ≤ v) (hb : 1 ≤ lam * n) :
    1 / (2 * (lam * n)) ≤ Real.sqrt v / (2 * (lam * n)) := by
  have : 1 ≤ Real.sqrt v := Real.one_le_sqrt.2 (hu₀.le.trans h)
  gcongr

/-! ### The bounds -/

/-- (73.2) [tube:tail] on tori. -/
theorem tube_tail_torus : ∃ ds c C u₀ : ℝ, 0 < ds ∧ 0 < c ∧ 0 < C ∧ 1 < u₀ ∧
    ∀ lam : ℝ, 0 < lam → ∀ sg, IsEdgeSign sg → ∀ I ⊆ Set.Icc u₀ (edgeShift lam),
      MeasurableSet I → ∀ (l : ℕ) (hl : 0 < l),
      (∀ u ∈ I, (Space.torus l hl).SideGE (4 * Real.sqrt u / lam)) →
      ∀ n : ℕ, 1 ≤ lam * n → (∀ u ∈ I, lam * n ≤ ds * Real.sqrt u / Real.log u ^ 2) →
        (Space.torus l hl).intensity (invDisorder lam) (branchSet sg lam I)
            (Space.ind fun _ r => r ≤ c * n) ≤
          ENNReal.ofReal (lam ^ 2) * ∫⁻ u in I, ENNReal.ofReal
            (C * Real.exp (-c * u ^ (3 / 4 : ℝ) / Real.sqrt (lam * n))) := by
  obtain ⟨A, hA⟩ := tube_core
  obtain ⟨c₁, u₁, hc₁, -, -, hA⟩ := hA A le_rfl
  obtain ⟨ds, c, C, u₂, hds, hds1, hc, hC, -, hbad⟩ := tube_bad_torus A
  obtain ⟨c', hc'def⟩ : ∃ c' : ℝ, c' = min (min c₁ (1 / 16)) c := ⟨_, rfl⟩
  have hc' : 0 < c' := hc'def ▸ lt_min (lt_min hc₁ (by norm_num)) hc
  have hc'1 : c' ≤ c₁ := hc'def ▸ (min_le_left _ _).trans (min_le_left _ _)
  have hc'2 : c' ≤ 1 / 16 := hc'def ▸ (min_le_left _ _).trans (min_le_right _ _)
  have hc'3 : c' ≤ c := hc'def ▸ min_le_right _ _
  refine ⟨ds, c', 1152 * C, max 3 (max u₁ u₂), hds, hc', by positivity,
    lt_max_of_lt_left (by norm_num), ?_⟩
  intro lam h0 sg hs I hI hIm l hl hX n hb hn
  have : NeZero l := ⟨hl.ne'⟩
  have hM : 0 < invDisorder lam := by unfold invDisorder; positivity
  have hJ : ∀ {I : Set ℝ}, MeasurableSet I → MeasurableSet (branchSet sg lam I) :=
    fun h => (measurableSet_branchSet_iff hs h0 _).2 h
  have hu₀ : (1 : ℝ) < max 3 (max u₁ u₂) := lt_max_of_lt_left (by norm_num)
  refine tubeTail_cells hs h0 (.torus l hl) (fun r => (r : ℝ) ≤ c' * n) hIm
    (δ := 1 / (2 * (lam * n))) (by positivity) fun v hv S hSI hSm hd => ?_
  have hn3 := tubeTail_side_three h0 (hu₀.trans_le (hI hv).1) (hI hv).2 hb
  have : NeZero n := ⟨by omega⟩
  have hr : TubeRange ds (max 3 (max u₁ u₂)) lam v n :=
    ⟨h0, (hI hv).1, (hI hv).2, hb, hn v hv⟩
  have hr2 : TubeRange ds u₂ lam v n :=
    ⟨h0, ((le_max_right _ _).trans (le_max_right _ _)).trans (hI hv).1, (hI hv).2, hb, hn v hv⟩
  have hd' : ∀ u ∈ S, |u - v| ≤ Real.sqrt v / (2 * (lam * n)) := fun u hu =>
    (hd u hu).trans (tubeTail_width_le hu₀ (hI hv).1 hb)
  have hside : 4 * Real.sqrt v ≤ lam * l := by
    have h : 4 * Real.sqrt v / lam ≤ l := hX v hv
    rw [div_le_iff₀ h0] at h; linarith
  have hnl : n ≤ l := by
    have hv3 : 3 ≤ v := (le_max_left _ _).trans (hI hv).1
    have h3 : 1 ≤ Real.log v := by
      rw [Real.le_log_iff_exp_le (by linarith)]
      linarith [Real.exp_one_lt_d9]
    have h4 : lam * n ≤ lam * l := by
      refine (hn v hv).trans (le_trans ?_ hside)
      rw [div_le_iff₀ (by positivity)]
      have h5 := Real.sqrt_nonneg v
      have h6 : 1 ≤ Real.log v ^ 2 := one_le_pow₀ h3
      nlinarith [mul_le_mul_of_nonneg_right hds1 h5, mul_le_mul_of_nonneg_left h6 h5]
    exact_mod_cast le_of_mul_le_mul_left h4 h0
  have hm1 : ((⌊c' * n⌋₊ : ℕ) : ℝ) ≤ c' * n := Nat.floor_le (by positivity)
  have hm2 : ((⌊c' * n⌋₊ : ℕ) : ℝ) ≤ c₁ * n := hm1.trans (by gcongr)
  have hm : 16 * ⌊c' * n⌋₊ ≤ n := by
    have : ((⌊c' * n⌋₊ : ℕ) : ℝ) ≤ 1 / 16 * n := hm1.trans (by gcongr)
    exact_mod_cast (by linarith : (16 : ℝ) * (⌊c' * n⌋₊ : ℕ) ≤ n)
  refine (tubeTail_ind_mono (.torus l hl) _ fun e _ r hr => Nat.le_floor hr).trans
    ((tubeTail_count_torus (sg := sg) hM hs (hJ hSm) hl hnl hn3 hm
      (tubeBad_isOpen n A lam v v (1 / 8)).measurableSet
      (K := ∫⁻ v in S, ENNReal.ofReal (C * Real.exp (-c * v ^ (3 / 4 : ℝ) / Real.sqrt (lam * n))))
      ?_ ?_).trans
        (tubeTail_final_num hC hc'3 hSm hu₀ (fun u hu => (hI (hSI hu)).1) h0 hb))
  · intro _ V e ψ he hψ x₀ y hy hmass
    obtain ⟨u, hu, rfl⟩ := he
    have hnorm : ∀ x (z : ℂ), ‖stagger sg x * z‖ = ‖z‖ := fun x z => by
      rw [norm_mul, tubeTail_stagger_norm, one_mul]
    refine hA lam v u n
      (tubeTail_range_one hr hds1 ((le_max_left _ _).trans (le_max_right _ _)))
      (hd' u hu) 0 _ _ (tubeEq_of_torus hs h0 hψ n 0 x₀) ?_ y _ hm2 hy ?_
    · simp only [tubeMass, hnorm]
      rw [← hψ.2]
      have hinj : Set.InjOn (fun x : Plane => ((x₀.1 + (x.1 : ZMod l), x₀.2 + (x.2 : ZMod l)) :
          Site l)) (square 0 n) := by
        intro a ha b hb hab
        simp only [square, Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_Ico,
          Prod.fst_zero, Prod.snd_zero, zero_add] at ha hb
        simp only [Prod.mk.injEq, add_right_inj, ZMod.intCast_eq_intCast_iff_dvd_sub] at hab
        have k : ∀ s t : ℤ, 0 ≤ s → s < n → 0 ≤ t → t < n → (l : ℤ) ∣ t - s → s = t := by
          intro s t h1 h2 h3 h4 h5
          have := Int.eq_zero_of_abs_lt_dvd h5 (by rw [abs_lt]; constructor <;> omega)
          omega
        exact Prod.ext (k _ _ ha.1.1 ha.1.2 hb.1.1 hb.1.2 hab.1)
          (k _ _ ha.2.1 ha.2.2 hb.2.1 hb.2.2 hab.2)
      classical
      rw [← Finset.sum_image (f := fun s : Site l => ‖ψ s‖ ^ 2) hinj]
      exact Finset.sum_le_univ_sum_of_nonneg fun _ => by positivity
    · simp only [hnorm]; exact hmass
  · intro _ x
    exact hbad lam v n hr2 sg hs S hSm hd' l (by linarith [Real.sqrt_nonneg v]) x

/-- (73.2) [tube:tail] on the plane. -/
theorem tube_tail_plane : ∃ ds c C u₀ : ℝ, 0 < ds ∧ 0 < c ∧ 0 < C ∧ 1 < u₀ ∧
    ∀ lam : ℝ, 0 < lam → ∀ sg, IsEdgeSign sg → ∀ I ⊆ Set.Icc u₀ (edgeShift lam),
      MeasurableSet I →
      ∀ n : ℕ, 1 ≤ lam * n → (∀ u ∈ I, lam * n ≤ ds * Real.sqrt u / Real.log u ^ 2) →
        Space.plane.intensity (invDisorder lam) (branchSet sg lam I)
            (Space.ind fun _ r => r ≤ c * n) ≤
          ENNReal.ofReal (lam ^ 2) * ∫⁻ u in I, ENNReal.ofReal
            (C * Real.exp (-c * u ^ (3 / 4 : ℝ) / Real.sqrt (lam * n))) := by
  obtain ⟨A, hA⟩ := tube_core
  obtain ⟨c₁, u₁, hc₁, -, hu₁, hA⟩ := hA A le_rfl
  obtain ⟨ds, c, C, u₂, hds, hds1, hc, hC, -, hbad⟩ := tube_bad_plane A
  obtain ⟨c', hc'def⟩ : ∃ c' : ℝ, c' = min (min c₁ (1 / 16)) c := ⟨_, rfl⟩
  have hc' : 0 < c' := hc'def ▸ lt_min (lt_min hc₁ (by norm_num)) hc
  have hc'1 : c' ≤ c₁ := hc'def ▸ (min_le_left _ _).trans (min_le_left _ _)
  have hc'2 : c' ≤ 1 / 16 := hc'def ▸ (min_le_left _ _).trans (min_le_right _ _)
  have hc'3 : c' ≤ c := hc'def ▸ min_le_right _ _
  refine ⟨ds, c', 1152 * C, max u₁ u₂, hds, hc', by positivity, lt_max_of_lt_left hu₁, ?_⟩
  intro lam h0 sg hs I hI hIm n hb hn
  have hM : 0 < invDisorder lam := by unfold invDisorder; positivity
  have hJ : ∀ {I : Set ℝ}, MeasurableSet I → MeasurableSet (branchSet sg lam I) :=
    fun h => (measurableSet_branchSet_iff hs h0 _).2 h
  have hu₀ : 1 < max u₁ u₂ := lt_max_of_lt_left hu₁
  refine tubeTail_cells hs h0 .plane (fun r => (r : ℝ) ≤ c' * n) hIm
    (δ := 1 / (2 * (lam * n))) (by positivity) fun v hv S hSI hSm hd => ?_
  have hn3 := tubeTail_side_three h0 (hu₀.trans_le (hI hv).1) (hI hv).2 hb
  have : NeZero n := ⟨by omega⟩
  have hr : TubeRange ds (max u₁ u₂) lam v n := ⟨h0, (hI hv).1, (hI hv).2, hb, hn v hv⟩
  have hr2 : TubeRange ds u₂ lam v n :=
    ⟨h0, (le_max_right _ _).trans (hI hv).1, (hI hv).2, hb, hn v hv⟩
  have hd' : ∀ u ∈ S, |u - v| ≤ Real.sqrt v / (2 * (lam * n)) := fun u hu =>
    (hd u hu).trans (tubeTail_width_le hu₀ (hI hv).1 hb)
  have hm1 : ((⌊c' * n⌋₊ : ℕ) : ℝ) ≤ c' * n := Nat.floor_le (by positivity)
  have hm2 : ((⌊c' * n⌋₊ : ℕ) : ℝ) ≤ c₁ * n := hm1.trans (by gcongr)
  have hm : 16 * ⌊c' * n⌋₊ ≤ n := by
    have : ((⌊c' * n⌋₊ : ℕ) : ℝ) ≤ 1 / 16 * n := hm1.trans (by gcongr)
    exact_mod_cast (by linarith : (16 : ℝ) * (⌊c' * n⌋₊ : ℕ) ≤ n)
  refine (tubeTail_ind_mono .plane _ fun e _ r hr => Nat.le_floor hr).trans
    ((tubeTail_count_plane (sg := sg) hM (hJ hSm) hn3 hm
      (tube_localMark n (tubeBad_isOpen n A lam v v (1 / 8)) sg) ?_).trans
      ((mul_le_mul_right (hbad lam v n hr2 sg hs S hSm hd') _).trans
        (tubeTail_final_num hC hc'3 hSm hu₀ (fun u hu => (hI (hSI hu)).1) h0 hb)))
  intro ω e ψ he hψ z y hy hmass
  obtain ⟨u, hu, rfl⟩ := he
  have hss : sg * sg = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hψ' : PlaneState (invDisorder lam) (fun x => sg * (sg * ω x)) (branchEnergy sg lam u) ψ := by
    have : (fun x => sg * (sg * ω x)) = ω := by funext x; rw [← mul_assoc, hss, one_mul]
    rw [this]; exact hψ
  have hnorm : ∀ x, ‖stagger sg x * ψ x‖ = ‖ψ x‖ := fun x => by
    rw [norm_mul, tubeTail_stagger_norm, one_mul]
  refine hA lam v u n (tubeTail_range_one hr hds1 (le_max_left _ _)) (hd' u hu) z _ _
    (tubeEq_of_plane hs h0 hψ' n z) ?_ y _ hm2 hy ?_
  · simp only [tubeMass, hnorm]
    exact (Summable.sum_le_tsum _ (fun _ _ => by positivity)
      (by simpa using hψ.2.1.summable (by norm_num))).trans_eq hψ.2.2
  · simp only [hnorm]; exact hmass

/-- (73.2) [tube:tail] on tori and on the plane, with one set of constants. -/
theorem tube_tail : ∃ ds c C u₀ : ℝ, 0 < ds ∧ 0 < c ∧ 0 < C ∧ 1 < u₀ ∧
    ∀ lam : ℝ, 0 < lam → ∀ sg, IsEdgeSign sg → ∀ I ⊆ Set.Icc u₀ (edgeShift lam),
      MeasurableSet I → ∀ X : Space, (∀ u ∈ I, X.SideGE (4 * Real.sqrt u / lam)) →
      ∀ n : ℕ, 1 ≤ lam * n → (∀ u ∈ I, lam * n ≤ ds * Real.sqrt u / Real.log u ^ 2) →
        X.intensity (invDisorder lam) (branchSet sg lam I) (Space.ind fun _ r => r ≤ c * n) ≤
          ENNReal.ofReal (lam ^ 2) * ∫⁻ u in I, ENNReal.ofReal
            (C * Real.exp (-c * u ^ (3 / 4 : ℝ) / Real.sqrt (lam * n))) := by
  obtain ⟨d₁, c₁, C₁, u₁, hd₁, hc₁, hC₁, hu₁, h⟩ := tube_tail_torus
  obtain ⟨d₂, c₂, C₂, u₂, hd₂, hc₂, hC₂, -, h'⟩ := tube_tail_plane
  refine ⟨min d₁ d₂, min c₁ c₂, max C₁ C₂, max u₁ u₂, lt_min hd₁ hd₂, lt_min hc₁ hc₂,
    lt_max_of_lt_left hC₁, lt_max_of_lt_left hu₁, ?_⟩
  intro lam h0 sg hs I hI hIm X hX n hn hr
  have p1 : ∀ u ∈ I, 1 < u := fun u hu => hu₁.trans_le ((le_max_left u₁ u₂).trans (hI hu).1)
  have hr' : ∀ d, min d₁ d₂ ≤ d → ∀ u ∈ I, lam * n ≤ d * Real.sqrt u / Real.log u ^ 2 := by
    intro d hd u hu
    refine (hr u hu).trans ?_
    gcongr
  have key : ∀ c C, min c₁ c₂ ≤ c → C ≤ max C₁ C₂ → 0 ≤ C → ENNReal.ofReal (lam ^ 2) *
      ∫⁻ u in I, ENNReal.ofReal (C * Real.exp (-c * u ^ (3 / 4 : ℝ) / Real.sqrt (lam * n))) ≤
      ENNReal.ofReal (lam ^ 2) * ∫⁻ u in I, ENNReal.ofReal (max C₁ C₂ *
        Real.exp (-(min c₁ c₂) * u ^ (3 / 4 : ℝ) / Real.sqrt (lam * n))) := by
    intro c C hc hC hC0
    refine mul_le_mul' le_rfl (setLIntegral_mono' hIm fun u hu => ENNReal.ofReal_le_ofReal ?_)
    have h1 : 0 ≤ u ^ (3 / 4 : ℝ) := Real.rpow_nonneg (by linarith [p1 u hu]) _
    gcongr
  cases X with
  | plane =>
    refine ((tubeTail_ind_mono _ _ fun e _ r hr => ?_).trans (h' lam h0 sg hs I
      (fun u hu => ⟨(le_max_right _ _).trans (hI hu).1, (hI hu).2⟩) hIm n hn
        (hr' _ (min_le_right _ _)))).trans
      (key _ _ (min_le_right _ _) (le_max_right _ _) hC₂.le)
    exact hr.trans (by gcongr; exact min_le_right _ _)
  | torus l hl =>
    refine ((tubeTail_ind_mono _ _ fun e _ r hr => ?_).trans (h lam h0 sg hs I
      (fun u hu => ⟨(le_max_left _ _).trans (hI hu).1, (hI hu).2⟩) hIm l hl hX n hn
        (hr' _ (min_le_left _ _)))).trans
      (key _ _ (min_le_left _ _) (le_max_left _ _) hC₁.le)
    exact hr.trans (by gcongr; exact min_le_left _ _)

end AndersonEdge
