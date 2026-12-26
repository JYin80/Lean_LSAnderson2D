module

public import AndersonEdge.Restart.Decay

/-!
# The mass of the marks and the change of the kernel

§22.3 [sub:restart-5]: the diagonal `U = diag(Δ) + zD` has small absolute mass on every scaled unit
square; the weighted row sums of `GU` with the decay (22.7) [eq:G40]; and the change of the kernel
under such a diagonal.
-/

@[expose] public section

open Matrix
open Anderson2D Anderson2D.Flow Anderson2D.Spatial
open AndersonEdge.Packet

noncomputable section

namespace AndersonEdge

variable {l : ℕ} [NeZero l]

/-- The absolute mass of a complex diagonal on every square of scaled side at most one is at most
`μ`, §22.3 [sub:restart-5]. -/
def UnitMass (h : ℝ) (U : Site l → ℂ) (μ : ℝ) : Prop :=
  ∀ (x : Site l) (m : ℕ), 1 ≤ m → m ≤ l → h * m ≤ 1 → ∑ y ∈ latBox x m m, ‖U y‖ ≤ μ

omit [NeZero l] in
/-- A square of side `m` has at most `m²` sites. -/
private lemma marks_box_card (x : Site l) (m : ℕ) : (latBox x m m).card ≤ m * m := by
  unfold latBox
  refine Finset.card_image_le.trans ?_
  rw [Finset.card_product, Finset.card_range]

/-- A window of `m` consecutive points meets at most two arcs, if every arc has length at least `m`
or is the whole circle. -/
private lemma marks_arc_two {k m : ℕ} (cz : ZMod l → Fin k)
    (hcz : ∀ i : Fin k, ∃ a : ZMod l, ∃ len : ℕ, len ≤ l ∧ (∀ t, cz t = i ↔ (t - a).val < len) ∧
      (m ≤ len ∨ len = l))
    (hm : m ≤ l) (a : ZMod l) :
    ((Finset.range m).image fun i : ℕ => cz (a + i)).card ≤ 2 := by
  have h1 : ((Finset.range m).image fun i : ℕ => cz (a + i)) ⊆
      {cz a, cz (a + ((m - 1 : ℕ) : ZMod l))} := by
    intro j hj
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hj
    rw [Finset.mem_range] at hi
    rw [Finset.mem_insert, Finset.mem_singleton]
    obtain ⟨c, len, hlen, hmem, hor⟩ := hcz (cz (a + i))
    rcases hor with hml | hfull
    · have hs := (hmem (a + i)).1 rfl
      obtain ⟨s, hs'⟩ : ∃ s, s = (a + (i : ZMod l) - c).val := ⟨_, rfl⟩
      rw [← hs'] at hs
      have e : a + (i : ZMod l) - c = (s : ZMod l) := by rw [hs', ZMod.natCast_zmod_val]
      by_cases h : i ≤ s
      · left
        refine ((hmem a).2 ?_).symm
        have e2 : a - c = ((s - i : ℕ) : ZMod l) := by
          rw [Nat.cast_sub h, ← e]; ring
        rw [e2, ZMod.val_natCast_of_lt (by omega)]
        omega
      · right
        refine ((hmem _).2 ?_).symm
        have e2 : a + ((m - 1 : ℕ) : ZMod l) - c = ((m - 1 - i + s : ℕ) : ZMod l) := by
          rw [Nat.cast_add, Nat.cast_sub (by omega : i ≤ m - 1), ← e]; ring
        rw [e2, ZMod.val_natCast_of_lt (by omega)]
        omega
    · left
      refine ((hmem a).2 ?_).symm
      rw [hfull]
      exact ZMod.val_lt _
  exact (Finset.card_le_card h1).trans Finset.card_le_two

/-- The mass of the marks, §22.3 [sub:restart-5]: `Δ` has counting second norm at most `he₁` on each
tile of pitch at least `4/h`, and `D` is a point field of strength `e₂` with at most one point in a
tile. Then `Δ + zD` has mass at most `C(e₁ + |z|e₂)`. -/
theorem marks_mass : ∃ C : ℝ, 1 ≤ C ∧ ∀ (l : ℕ) [NeZero l] (h κp e₁ e₂ : ℝ) (cg : CellGrid l)
    (Δ D : Site l → ℂ) (z : ℂ), 0 < h → h ≤ 1 → 0 ≤ e₁ → 0 ≤ e₂ → cg.Comparable 4 κp (1 / h) →
    (∀ I, Real.sqrt (∑ x with cg.cell x = I, ‖Δ x‖ ^ 2) ≤ h * e₁) →
    (∀ x, ‖D x‖ ≤ e₂) → (∀ x y, D x ≠ 0 → D y ≠ 0 → cg.cell x = cg.cell y → x = y) →
    UnitMass h (fun x => Δ x + z * D x) (C * (e₁ + ‖z‖ * e₂)) := by
  refine ⟨4, by norm_num, ?_⟩
  intro l _ h κp e₁ e₂ cg Δ D z hh _ he₁ he₂ hcg hΔ hD h1 x m _ hml hhm
  have hlen : (m : ℝ) ≤ 4 * (1 / h) := by
    have h2 : (m : ℝ) ≤ 1 / h := by
      rw [le_div_iff₀ hh, mul_comm]
      exact hhm
    have h3 : 0 ≤ 1 / h := by positivity
    linarith
  have harc : ∀ {k : ℕ} (cz : ZMod l → Fin k), ArcComparable cz 4 κp (1 / h) →
      ∀ i : Fin k, ∃ a : ZMod l, ∃ len : ℕ, len ≤ l ∧ (∀ t, cz t = i ↔ (t - a).val < len) ∧
        (m ≤ len ∨ len = l) := by
    intro k cz hc i
    obtain ⟨a, len, -, hl, hmem, hor, -⟩ := hc i
    exact ⟨a, len, hl, hmem, hor.imp_left fun h4 => by exact_mod_cast hlen.trans h4⟩
  obtain ⟨S, hS⟩ : ∃ S : Finset (Fin cg.k₁ × Fin cg.k₂),
      S = ((Finset.range m).image fun i : ℕ => cg.cx (x.1 + i)) ×ˢ
        ((Finset.range m).image fun i : ℕ => cg.cy (x.2 + i)) := ⟨_, rfl⟩
  have hScard : S.card ≤ 4 := by
    rw [hS, Finset.card_product]
    exact Nat.mul_le_mul (marks_arc_two cg.cx (harc cg.cx hcg.1) hml x.1)
      (marks_arc_two cg.cy (harc cg.cy hcg.2) hml x.2)
  have hmaps : ∀ y ∈ latBox x m m, cg.cell y ∈ S := by
    intro y hy
    unfold latBox at hy
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hy
    rw [Finset.mem_product] at hi
    rw [hS, Finset.mem_product]
    exact ⟨Finset.mem_image.2 ⟨i.1, hi.1, rfl⟩, Finset.mem_image.2 ⟨i.2, hi.2, rfl⟩⟩
  have htile : ∀ I ∈ S, ∑ y ∈ latBox x m m with cg.cell y = I, ‖Δ y + z * D y‖ ≤
      e₁ + ‖z‖ * e₂ := by
    intro I _
    obtain ⟨T, hT⟩ : ∃ T, T = (latBox x m m).filter fun y => cg.cell y = I := ⟨_, rfl⟩
    rw [← hT]
    have hsub : T ⊆ Finset.univ.filter fun y => cg.cell y = I := fun y hy => by
      rw [hT, Finset.mem_filter] at hy
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hy.2⟩
    have hDel : ∑ y ∈ T, ‖Δ y‖ ≤ m * (h * e₁) := by
      have hc : (T.card : ℝ) ≤ m * m := by
        rw [hT]
        exact_mod_cast (Finset.card_le_card (Finset.filter_subset _ _)).trans (marks_box_card x m)
      have h2 : ∑ y ∈ T, ‖Δ y‖ ^ 2 ≤ (h * e₁) ^ 2 :=
        (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _).trans
          ((Real.sqrt_le_left (by positivity)).1 (hΔ I))
      refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
      calc (∑ y ∈ T, ‖Δ y‖) ^ 2 ≤ T.card * ∑ y ∈ T, ‖Δ y‖ ^ 2 := sq_sum_le_card_mul_sum_sq
        _ ≤ (m * m) * (h * e₁) ^ 2 := mul_le_mul hc h2 (by positivity) (by positivity)
        _ = (m * (h * e₁)) ^ 2 := by ring
    have hDD : ∑ y ∈ T, ‖D y‖ ≤ e₂ := by
      by_cases h0 : ∃ y ∈ T, D y ≠ 0
      · obtain ⟨y, hy, hy0⟩ := h0
        rw [Finset.sum_eq_single_of_mem y hy fun w hw hwy => ?_]
        · exact hD y
        rw [norm_eq_zero]
        by_contra hw0
        rw [hT, Finset.mem_filter] at hy hw
        exact hwy (h1 w y hw0 hy0 (hw.2.trans hy.2.symm))
      · push Not at h0
        rw [Finset.sum_eq_zero fun y hy => by rw [h0 y hy, norm_zero]]
        exact he₂
    have hmh : (m : ℝ) * (h * e₁) ≤ e₁ := by
      have := mul_le_of_le_one_left he₁ hhm
      linarith
    calc ∑ y ∈ T, ‖Δ y + z * D y‖ ≤ ∑ y ∈ T, (‖Δ y‖ + ‖z‖ * ‖D y‖) :=
          Finset.sum_le_sum fun y _ => (norm_add_le _ _).trans_eq (by rw [norm_mul])
      _ = (∑ y ∈ T, ‖Δ y‖) + ‖z‖ * ∑ y ∈ T, ‖D y‖ := by
          rw [Finset.sum_add_distrib, Finset.mul_sum]
      _ ≤ e₁ + ‖z‖ * e₂ :=
          add_le_add (hDel.trans hmh) (mul_le_mul_of_nonneg_left hDD (norm_nonneg _))
  have h0 : 0 ≤ e₁ + ‖z‖ * e₂ := add_nonneg he₁ (mul_nonneg (norm_nonneg _) he₂)
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  calc ∑ I ∈ S, ∑ y ∈ latBox x m m with cg.cell y = I, ‖Δ y + z * D y‖
      ≤ ∑ _I ∈ S, (e₁ + ‖z‖ * e₂) := Finset.sum_le_sum htile
    _ = S.card * (e₁ + ‖z‖ * e₂) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 4 * (e₁ + ‖z‖ * e₂) := mul_le_mul_of_nonneg_right (by exact_mod_cast hScard) h0

/-- The cyclic distance is the absolute value of the least representative of the difference. -/
private lemma marks_cyc (u v : ZMod l) : cyclicDist u v = (v - u).valMinAbs.natAbs := by
  rw [ZMod.valMinAbs_natAbs_eq_min]
  unfold cyclicDist
  have e : u - v = -(v - u) := by ring
  rw [e, ZMod.neg_val]
  split_ifs with h
  · simp [h]
  · exact min_comm _ _

/-- The triangle inequality of the cyclic distance. -/
private lemma marks_cyc_tri (a b c : ZMod l) :
    cyclicDist a c ≤ cyclicDist a b + cyclicDist b c := by
  rw [marks_cyc, marks_cyc, marks_cyc]
  have e : c - a = (b - a) + (c - b) := by ring
  rw [e]
  exact (ZMod.natAbs_valMinAbs_add_le _ _).trans (Int.natAbs_add_le _ _)

/-- The triangle inequality of the torus distance. -/
private lemma marks_dist_tri (x y z : Site l) :
    torusDist x z ≤ torusDist x y + torusDist y z := by
  refine max_le ?_ ?_
  · exact (marks_cyc_tri x.1 y.1 z.1).trans (add_le_add (le_max_left _ _) (le_max_left _ _))
  · exact (marks_cyc_tri x.2 y.2 z.2).trans (add_le_add (le_max_right _ _) (le_max_right _ _))

omit [NeZero l] in
/-- The torus distance is symmetric. -/
private lemma marks_dist_comm (x y : Site l) : torusDist x y = torusDist y x := by
  have h : ∀ u v : ZMod l, cyclicDist u v = cyclicDist v u := fun u v => min_comm _ _
  change max (cyclicDist x.1 y.1) (cyclicDist x.2 y.2) =
    max (cyclicDist y.1 x.1) (cyclicDist y.2 x.2)
  rw [h x.1, h x.2]

/-- The two-sided geometric sum over a finite set of integers. -/
private lemma marks_geom (S : Finset ℤ) {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) :
    ∑ k ∈ S, Real.exp (-(c * k.natAbs)) ≤ 4 / c := by
  obtain ⟨r, hr⟩ : ∃ r, r = Real.exp (-c) := ⟨_, rfl⟩
  have hr0 : 0 ≤ r := hr ▸ (Real.exp_pos _).le
  have hr1 : r ≤ 1 - c / 2 := by
    have h1 : r ≤ (1 + c)⁻¹ := by
      rw [hr, Real.exp_neg]
      exact inv_anti₀ (by linarith) (by linarith [Real.add_one_le_exp c])
    refine h1.trans ?_
    rw [inv_eq_one_div, div_le_iff₀ (by linarith)]
    nlinarith
  have hrlt : r < 1 := by linarith
  have hpow : ∀ k : ℤ, Real.exp (-(c * k.natAbs)) = r ^ k.natAbs := fun k => by
    rw [hr, ← Real.exp_natCast_mul]
    ring_nf
  have hhalf : ∀ T : Finset ℤ, Set.InjOn Int.natAbs (T : Set ℤ) →
      ∑ k ∈ T, r ^ k.natAbs ≤ 2 / c := by
    intro T hT
    have h1 : ∑ n ∈ T.image Int.natAbs, r ^ n = ∑ k ∈ T, r ^ k.natAbs := Finset.sum_image hT
    rw [← h1]
    refine ((summable_geometric_of_lt_one hr0 hrlt).sum_le_tsum _
      fun n _ => pow_nonneg hr0 n).trans ?_
    rw [tsum_geometric_of_lt_one hr0 hrlt, show (2 : ℝ) / c = (c / 2)⁻¹ by rw [inv_div]]
    exact inv_anti₀ (by linarith) (by linarith)
  simp only [hpow]
  rw [← Finset.sum_filter_add_sum_filter_not S (fun k : ℤ => 0 ≤ k),
    show (4 : ℝ) / c = 2 / c + 2 / c by ring]
  refine add_le_add (hhalf _ fun a ha b hb hab => ?_) (hhalf _ fun a ha b hb hab => ?_)
  · rw [Finset.coe_filter] at ha hb
    have ha' : 0 ≤ a := ha.2
    have hb' : 0 ≤ b := hb.2
    omega
  · rw [Finset.coe_filter] at ha hb
    have ha' : ¬ 0 ≤ a := ha.2
    have hb' : ¬ 0 ≤ b := hb.2
    omega

/-- One coordinate of the scaled distance against the index of the block of side `m`. -/
private lemma marks_block_dist {h : ℝ} (hh : 0 < h) {m : ℕ} (hm : 1 ≤ m) (hhm : 1 / 2 ≤ h * m)
    (d : ℤ) : (((d / m).natAbs : ℝ) - 1) / 2 ≤ h * (d.natAbs : ℝ) := by
  have hm0 : (0 : ℤ) < m := by exact_mod_cast hm
  have key : (((d / m).natAbs : ℤ) - 1) * m ≤ (d.natAbs : ℤ) := by
    have e := Int.mul_ediv_add_emod d m
    have h0 := Int.emod_nonneg d hm0.ne'
    have h1 := Int.emod_lt_of_pos d hm0
    rw [Int.natCast_natAbs, Int.natCast_natAbs]
    obtain ⟨q, hq⟩ : ∃ q, q = d / (m : ℤ) := ⟨_, rfl⟩
    rw [← hq] at e ⊢
    rcases le_or_gt 0 q with hq0 | hq0
    · rw [abs_of_nonneg hq0]
      have := le_abs_self d
      nlinarith
    · rw [abs_of_neg hq0]
      have := neg_le_abs d
      nlinarith
  have keyR : (((d / m).natAbs : ℝ) - 1) * m ≤ (d.natAbs : ℝ) := by
    rw [Int.natCast_natAbs, Int.natCast_natAbs] at key
    rw [Nat.cast_natAbs, Nat.cast_natAbs]
    exact_mod_cast key
  have h2 := mul_le_mul_of_nonneg_left keyR hh.le
  rcases Nat.eq_zero_or_pos (d / m).natAbs with h3 | h3
  · rw [h3]
    have : 0 ≤ h * (d.natAbs : ℝ) := by positivity
    rw [Nat.cast_zero]
    linarith
  · have h4 : (0 : ℝ) ≤ ((d / m).natAbs : ℝ) - 1 := by
      have : (1 : ℝ) ≤ ((d / m).natAbs : ℝ) := by exact_mod_cast h3
      linarith
    have h5 := mul_le_mul_of_nonneg_left hhm h4
    nlinarith

/-- The sum of the mass against half of an exponential of slope `a` in the scaled distance:
blocks of side `⌊1/h⌋` and two geometric series. -/
private lemma marks_exp_sum {h μ a : ℝ} {U : Site l → ℂ} (hh : 0 < h) (hh1 : h ≤ 1)
    (hl : 2 ≤ h * l) (ha : 0 < a) (ha1 : a ≤ 1) (hU : UnitMass h U μ) (x : Site l) :
    ∑ y, ‖U y‖ * Real.exp (-(a * (h * torusDist x y) / 2)) ≤ 3072 / a ^ 2 * μ := by
  obtain ⟨m, hm⟩ : ∃ m, m = ⌊1 / h⌋₊ := ⟨_, rfl⟩
  have hm1 : 1 ≤ m := by
    rw [hm]
    refine Nat.le_floor ?_
    rw [Nat.cast_one, le_div_iff₀ hh]
    linarith
  have hmle : (m : ℝ) ≤ 1 / h := hm ▸ Nat.floor_le (by positivity)
  have hhm : h * m ≤ 1 := by
    rw [le_div_iff₀ hh] at hmle
    linarith
  have hhm2 : 1 / 2 ≤ h * m := by
    have h1 : 1 / h < m + 1 := hm ▸ Nat.lt_floor_add_one _
    rw [div_lt_iff₀ hh] at h1
    rcases le_total h (1 / 2) with h2 | h2
    · nlinarith
    · have : (1 : ℝ) ≤ m := by exact_mod_cast hm1
      nlinarith
  have hml : m ≤ l := by
    have h1 : (m : ℝ) ≤ l := by
      have h2 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
      refine hmle.trans ?_
      rw [div_le_iff₀ hh]
      nlinarith
    exact_mod_cast h1
  have hμ : 0 ≤ μ :=
    (Finset.sum_nonneg fun _ _ => norm_nonneg _).trans
      (hU x 1 le_rfl (Nat.one_le_iff_ne_zero.2 (NeZero.ne l)) (by simpa using hh1))
  obtain ⟨κ, hκ⟩ : ∃ κ : Site l → ℤ × ℤ,
      κ = fun y => ((y.1 - x.1).valMinAbs / m, (y.2 - x.2).valMinAbs / m) := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w : ℤ → ℝ, w = fun k => Real.exp (-(a / 8 * k.natAbs)) := ⟨_, rfl⟩
  have hw0 : ∀ k, 0 ≤ w k := fun k => by rw [hw]; exact (Real.exp_pos _).le
  have hblock : ∀ K ∈ Finset.univ.image κ,
      ∑ y with κ y = K, ‖U y‖ * Real.exp (-(a * (h * torusDist x y) / 2)) ≤
        Real.exp (a / 4) * (w K.1 * w K.2) * μ := by
    intro K _
    have hpt : ∀ y ∈ Finset.univ.filter (fun y => κ y = K),
        ‖U y‖ * Real.exp (-(a * (h * torusDist x y) / 2)) ≤
          ‖U y‖ * (Real.exp (a / 4) * (w K.1 * w K.2)) := by
      intro y hy
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      rw [hw]
      dsimp only
      rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
      have hyK : κ y = K := (Finset.mem_filter.1 hy).2
      rw [hκ] at hyK
      have e1 : (y.1 - x.1).valMinAbs / (m : ℤ) = K.1 := congrArg Prod.fst hyK
      have e2 : (y.2 - x.2).valMinAbs / (m : ℤ) = K.2 := congrArg Prod.snd hyK
      have b1 := marks_block_dist hh hm1 hhm2 (y.1 - x.1).valMinAbs
      have b2 := marks_block_dist hh hm1 hhm2 (y.2 - x.2).valMinAbs
      rw [e1, ← marks_cyc] at b1
      rw [e2, ← marks_cyc] at b2
      have d1 : (cyclicDist x.1 y.1 : ℝ) ≤ torusDist x y := by
        exact_mod_cast (le_max_left (cyclicDist x.1 y.1) (cyclicDist x.2 y.2))
      have d2 : (cyclicDist x.2 y.2 : ℝ) ≤ torusDist x y := by
        exact_mod_cast (le_max_right (cyclicDist x.1 y.1) (cyclicDist x.2 y.2))
      have c1 := b1.trans (mul_le_mul_of_nonneg_left d1 hh.le)
      have c2 := b2.trans (mul_le_mul_of_nonneg_left d2 hh.le)
      have c3 : ((K.1.natAbs : ℝ) + K.2.natAbs) / 4 - 1 / 2 ≤ h * torusDist x y := by linarith
      have c4 := mul_le_mul_of_nonneg_left c3 ha.le
      linarith
    have hsub : Finset.univ.filter (fun y => κ y = K) ⊆
        latBox (x.1 + ((K.1 * m : ℤ) : ZMod l), x.2 + ((K.2 * m : ℤ) : ZMod l)) m m := by
      intro y hy
      have hyK : κ y = K := (Finset.mem_filter.1 hy).2
      rw [hκ] at hyK
      have hm0 : (0 : ℤ) < m := by exact_mod_cast hm1
      have coord : ∀ (u v : ZMod l) (k : ℤ), (v - u).valMinAbs / (m : ℤ) = k →
          ∃ i < m, u + ((k * m : ℤ) : ZMod l) + (i : ZMod l) = v := by
        intro u v k hk
        have h0 := Int.emod_nonneg (v - u).valMinAbs hm0.ne'
        have h1 := Int.emod_lt_of_pos (v - u).valMinAbs hm0
        obtain ⟨i, hi⟩ := Int.eq_ofNat_of_zero_le h0
        refine ⟨i, by omega, ?_⟩
        have e := Int.mul_ediv_add_emod (v - u).valMinAbs m
        rw [hk, hi] at e
        have e' := congrArg (fun t : ℤ => (t : ZMod l)) e
        simp only [ZMod.coe_valMinAbs, Int.cast_add, Int.cast_mul, Int.cast_natCast] at e'
        push_cast
        linear_combination e'
      obtain ⟨i, hi, ei⟩ := coord x.1 y.1 K.1 (congrArg Prod.fst hyK)
      obtain ⟨j, hj, ej⟩ := coord x.2 y.2 K.2 (congrArg Prod.snd hyK)
      unfold latBox
      refine Finset.mem_image.2 ⟨(i, j), ?_, Prod.ext ei ej⟩
      exact Finset.mem_product.2 ⟨Finset.mem_range.2 hi, Finset.mem_range.2 hj⟩
    have hmass : ∑ y with κ y = K, ‖U y‖ ≤ μ :=
      (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => norm_nonneg _).trans
        (hU _ m hm1 hml hhm)
    calc ∑ y with κ y = K, ‖U y‖ * Real.exp (-(a * (h * torusDist x y) / 2))
        ≤ ∑ y with κ y = K, ‖U y‖ * (Real.exp (a / 4) * (w K.1 * w K.2)) :=
          Finset.sum_le_sum hpt
      _ = (∑ y with κ y = K, ‖U y‖) * (Real.exp (a / 4) * (w K.1 * w K.2)) := by
          rw [Finset.sum_mul]
      _ ≤ μ * (Real.exp (a / 4) * (w K.1 * w K.2)) :=
          mul_le_mul_of_nonneg_right hmass
            (mul_nonneg (Real.exp_pos _).le (mul_nonneg (hw0 _) (hw0 _)))
      _ = Real.exp (a / 4) * (w K.1 * w K.2) * μ := by ring
  have hsum : ∑ K ∈ Finset.univ.image κ, w K.1 * w K.2 ≤ (32 / a) * (32 / a) := by
    have hS : ∀ S : Finset ℤ, ∑ k ∈ S, w k ≤ 32 / a := fun S => by
      have h1 := marks_geom S (c := a / 8) (by positivity) (by linarith)
      rw [show 4 / (a / 8) = 32 / a by ring] at h1
      rw [hw]
      exact h1
    refine (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_product (s := Finset.univ.image κ))
      fun _ _ _ => mul_nonneg (hw0 _) (hw0 _)).trans ?_
    rw [Finset.sum_product, ← Finset.sum_mul_sum]
    exact mul_le_mul (hS _) (hS _) (Finset.sum_nonneg fun k _ => hw0 k) (by positivity)
  have he : Real.exp (a / 4) ≤ 3 := by
    refine (Real.exp_le_exp.2 (by linarith : a / 4 ≤ 1)).trans ?_
    linarith [Real.exp_one_lt_d9]
  have hmaps : ∀ y ∈ Finset.univ, κ y ∈ Finset.univ.image κ := fun y hy =>
    Finset.mem_image_of_mem κ hy
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  calc ∑ K ∈ Finset.univ.image κ,
        ∑ y with κ y = K, ‖U y‖ * Real.exp (-(a * (h * torusDist x y) / 2))
      ≤ ∑ K ∈ Finset.univ.image κ, Real.exp (a / 4) * (w K.1 * w K.2) * μ :=
        Finset.sum_le_sum hblock
    _ = Real.exp (a / 4) * (∑ K ∈ Finset.univ.image κ, w K.1 * w K.2) * μ := by
        rw [Finset.mul_sum, Finset.sum_mul]
    _ ≤ 3 * ((32 / a) * (32 / a)) * μ := by
        refine mul_le_mul_of_nonneg_right ?_ hμ
        exact mul_le_mul he hsum
          (Finset.sum_nonneg fun K _ => mul_nonneg (hw0 _) (hw0 _)) (by norm_num)
    _ = 3072 / a ^ 2 * μ := by ring

/-- The weighted sum of a row or column of size at most the decay (22.7) [eq:G40] against the
mass. -/
private lemma marks_weighted {h b μ : ℝ} {U : Site l → ℂ} (hh : 0 < h) (hh1 : h ≤ 1)
    (hl : 2 ≤ h * l) (hb : 0 ≤ b) (hU : UnitMass h U μ) (x : Site l) (f : Site l → ℝ)
    (hf : ∀ y, f y ≤ Real.exp b * Real.exp (-(Real.exp (-b) * (h * torusDist x y)))) :
    ∑ y, f y * ‖U y‖ * Real.exp (Real.exp (-b) * (h * torusDist x y) / 2) ≤
      3072 * Real.exp (3 * b) * μ := by
  have h1 := marks_exp_sum hh hh1 hl (Real.exp_pos (-b))
    (Real.exp_le_one_iff.2 (by linarith)) hU x
  have e : 3072 / Real.exp (-b) ^ 2 * μ * Real.exp b = 3072 * Real.exp (3 * b) * μ := by
    have e3 : Real.exp (3 * b) = Real.exp b ^ 3 := by
      rw [← Real.exp_natCast_mul]; norm_num
    rw [e3, Real.exp_neg]
    field_simp
  rw [← e]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h1 (Real.exp_pos b).le)
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun y _ => ?_
  obtain ⟨t, ht⟩ : ∃ t, t = Real.exp (-b) * (h * torusDist x y) := ⟨_, rfl⟩
  have h2 := hf y
  rw [← ht] at h2 ⊢
  calc f y * ‖U y‖ * Real.exp (t / 2)
      ≤ Real.exp b * Real.exp (-t) * ‖U y‖ * Real.exp (t / 2) := by gcongr
    _ = ‖U y‖ * (Real.exp (-t) * Real.exp (t / 2)) * Real.exp b := by ring
    _ = ‖U y‖ * Real.exp (-(t / 2)) * Real.exp b := by
      rw [← Real.exp_add]; ring_nf

/-- The absolute row and column sums of `GU` with half the exponential of (22.7) [eq:G40] are at
most `Ce^{3b}μ`, §22.3 [sub:restart-5]. -/
theorem unitMass_sum : ∃ C : ℝ, 1 ≤ C ∧ ∀ (l : ℕ) [NeZero l] (h b μ : ℝ)
    (G : Matrix (Site l) (Site l) ℂ) (U : Site l → ℂ), 0 < h → h ≤ 1 → 2 ≤ h * l → 0 ≤ b →
    ExpKernel h b G → UnitMass h U μ → ∀ x,
      (∑ y, ‖G x y‖ * ‖U y‖ * Real.exp (Real.exp (-b) * (h * torusDist x y) / 2)) ≤
          C * Real.exp (3 * b) * μ ∧
        (∑ y, ‖U y‖ * ‖G y x‖ * Real.exp (Real.exp (-b) * (h * torusDist y x) / 2)) ≤
          C * Real.exp (3 * b) * μ := by
  refine ⟨3072, by norm_num, fun l _ h b μ G U hh hh1 hl hb hG hU x => ⟨?_, ?_⟩⟩
  · exact marks_weighted hh hh1 hl hb hU x (fun y => ‖G x y‖) fun y => hG x y
  · have h1 := marks_weighted hh hh1 hl hb hU x (fun y => ‖G y x‖) fun y => by
      rw [marks_dist_comm x y]
      exact hG y x
    refine le_of_eq_of_le (Finset.sum_congr rfl fun y _ => ?_) h1
    rw [marks_dist_comm y x, mul_comm ‖U y‖]

/-- The Neumann series of §22.3 [sub:restart-5]: if `Ce^{3b}μ ≤ 1`, the matrix stays invertible
under the diagonal `U` and its kernel changes by at most `Ce^{4b}μ` times half the exponential. -/
theorem kernel_change : ∃ C : ℝ, 1 ≤ C ∧ ∀ (l : ℕ) [NeZero l] (h b μ : ℝ)
    (A : Matrix (Site l) (Site l) ℂ) (U : Site l → ℂ), 0 < h → h ≤ 1 → 2 ≤ h * l → 0 ≤ b →
    IsUnit A.det → ExpKernel h b A⁻¹ → UnitMass h U μ → C * Real.exp (3 * b) * μ ≤ 1 →
    IsUnit (A + diagonal U).det ∧ ∀ x y, ‖(A + diagonal U)⁻¹ x y - A⁻¹ x y‖ ≤
      C * Real.exp (4 * b) * μ * Real.exp (-(Real.exp (-b) * (h * torusDist x y) / 2)) := by
  refine ⟨6144, by norm_num, fun l _ h b μ A U hh hh1 hl hb hA hG hU hsmall => ?_⟩
  obtain ⟨G, hGd⟩ : ∃ G, G = A⁻¹ := ⟨_, rfl⟩
  rw [← hGd] at hG ⊢
  have hμ : 0 ≤ μ :=
    (Finset.sum_nonneg fun _ _ => norm_nonneg _).trans
      (hU 0 1 le_rfl (Nat.one_le_iff_ne_zero.2 (NeZero.ne l)) (by simpa using hh1))
  obtain ⟨q, hq⟩ : ∃ q, q = 3072 * Real.exp (3 * b) * μ := ⟨_, rfl⟩
  have hq0 : 0 ≤ q := by rw [hq]; positivity
  have hq2 : q ≤ 1 / 2 := by
    rw [hq]
    linarith
  obtain ⟨M, hM⟩ : ∃ M, M = G * diagonal U := ⟨_, rfl⟩
  have hMe : ∀ x y, M x y = G x y * U y := fun x y => by rw [hM, Matrix.mul_diagonal]
  obtain ⟨w, hw⟩ : ∃ w : Site l → Site l → ℝ,
      w = fun x y => Real.exp (Real.exp (-b) * (h * torusDist x y) / 2) := ⟨_, rfl⟩
  have hw0 : ∀ x y, 0 < w x y := fun x y => by rw [hw]; exact Real.exp_pos _
  have hw1 : ∀ x y, 1 ≤ w x y := fun x y => by
    rw [hw]; exact Real.one_le_exp (by positivity)
  have hrow : ∀ x, ∑ z, ‖M x z‖ * w x z ≤ q := fun x => by
    rw [hq, hw]
    refine le_of_eq_of_le (Finset.sum_congr rfl fun z _ => ?_)
      (marks_weighted hh hh1 hl hb hU x (fun y => ‖G x y‖) fun y => hG x y)
    rw [hMe, norm_mul]
  have hrow1 : ∀ x, ∑ z, ‖M x z‖ ≤ q := fun x =>
    (Finset.sum_le_sum fun z _ => le_mul_of_one_le_right (norm_nonneg _) (hw1 x z)).trans (hrow x)
  have hdet : (1 + M).det ≠ 0 := by
    intro h0
    obtain ⟨v, hv, h1⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    obtain ⟨x, -, hx⟩ := Finset.exists_max_image Finset.univ (fun x => ‖v x‖) Finset.univ_nonempty
    have h2 : v x = -(M *ᵥ v) x := by
      have := congrFun h1 x
      rw [add_mulVec, one_mulVec, Pi.add_apply, Pi.zero_apply] at this
      exact eq_neg_of_add_eq_zero_left this
    have h3 : ‖v x‖ ≤ q * ‖v x‖ := by
      calc ‖v x‖ = ‖∑ z, M x z * v z‖ := by
            conv_lhs => rw [h2, norm_neg]
            rfl
        _ ≤ ∑ z, ‖M x z‖ * ‖v x‖ := by
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun z _ => ?_)
            rw [norm_mul]
            exact mul_le_mul_of_nonneg_left (hx z (Finset.mem_univ z)) (norm_nonneg _)
        _ = (∑ z, ‖M x z‖) * ‖v x‖ := by rw [Finset.sum_mul]
        _ ≤ q * ‖v x‖ := mul_le_mul_of_nonneg_right (hrow1 x) (norm_nonneg _)
    have h4 : ‖v x‖ ≤ 0 := by
      have h5 := mul_le_mul_of_nonneg_right hq2 (norm_nonneg (v x))
      linarith
    exact hv (funext fun z => norm_le_zero_iff.1 ((hx z (Finset.mem_univ z)).trans h4))
  have hAG : A * G = 1 := hGd ▸ Matrix.mul_nonsing_inv A hA
  have hGA : G * A = 1 := hGd ▸ Matrix.nonsing_inv_mul A hA
  have hfac : A + diagonal U = A * (1 + M) := by
    rw [mul_add, mul_one, hM, ← mul_assoc, hAG, one_mul]
  have hunit : IsUnit (A + diagonal U).det := by
    rw [hfac, det_mul]
    exact hA.mul (isUnit_iff_ne_zero.2 hdet)
  refine ⟨hunit, ?_⟩
  obtain ⟨B, hB⟩ : ∃ B, B = (A + diagonal U)⁻¹ := ⟨_, rfl⟩
  rw [← hB]
  have hBG : (1 + M) * B = G := by
    have h1 : (A + diagonal U) * B = 1 := hB ▸ Matrix.mul_nonsing_inv _ hunit
    rw [hfac, mul_assoc] at h1
    have h2 := congrArg (fun N => G * N) h1
    simp only [← mul_assoc, mul_one] at h2
    rwa [hGA, one_mul] at h2
  obtain ⟨E, hE⟩ : ∃ E, E = B - G := ⟨_, rfl⟩
  have hEq : E = -(M * (G + E)) := by
    have e1 : G + E = B := by rw [hE]; abel
    rw [e1, hE, ← hBG, add_mul, one_mul]
    abel
  have hEe : ∀ x y, E x y = -∑ z, M x z * (G z y + E z y) := fun x y => by
    conv_lhs => rw [hEq]
    rfl
  intro x y
  obtain ⟨x₀, -, hx₀⟩ := Finset.exists_max_image Finset.univ (fun x => ‖E x y‖ * w x y)
    Finset.univ_nonempty
  obtain ⟨S, hS⟩ : ∃ S, S = ‖E x₀ y‖ * w x₀ y := ⟨_, rfl⟩
  have hS0 : 0 ≤ S := hS ▸ mul_nonneg (norm_nonneg _) (hw0 _ _).le
  have htri : ∀ z, w x₀ y ≤ w x₀ z * w z y := fun z => by
    rw [hw]
    dsimp only
    rw [← Real.exp_add, Real.exp_le_exp]
    have h1 : (torusDist x₀ y : ℝ) ≤ torusDist x₀ z + torusDist z y := by
      exact_mod_cast marks_dist_tri x₀ z y
    have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 hh.le)
      (Real.exp_pos (-b)).le
    linarith
  have hGw : ∀ z, ‖G z y‖ * w z y ≤ Real.exp b := fun z => by
    rw [hw]
    dsimp only
    obtain ⟨t, ht⟩ : ∃ t, t = Real.exp (-b) * (h * torusDist z y) := ⟨_, rfl⟩
    have ht0 : 0 ≤ t := by rw [ht]; positivity
    have h1 := hG z y
    rw [← ht] at h1 ⊢
    calc ‖G z y‖ * Real.exp (t / 2) ≤ Real.exp b * Real.exp (-t) * Real.exp (t / 2) := by gcongr
      _ = Real.exp b * Real.exp (-(t / 2)) := by
          rw [mul_assoc, ← Real.exp_add]; ring_nf
      _ ≤ Real.exp b :=
          mul_le_of_le_one_right (Real.exp_pos _).le (Real.exp_le_one_iff.2 (by linarith))
  have hSq : S ≤ q * (Real.exp b + S) := by
    have hterm : ∀ z, ‖M x₀ z * (G z y + E z y)‖ * w x₀ y ≤
        ‖M x₀ z‖ * w x₀ z * (Real.exp b + S) := by
      intro z
      have h1 : ‖G z y + E z y‖ * w z y ≤ Real.exp b + S := by
        calc ‖G z y + E z y‖ * w z y ≤ (‖G z y‖ + ‖E z y‖) * w z y :=
              mul_le_mul_of_nonneg_right (norm_add_le _ _) (hw0 _ _).le
          _ = ‖G z y‖ * w z y + ‖E z y‖ * w z y := by ring
          _ ≤ Real.exp b + S := add_le_add (hGw z) (hS ▸ hx₀ z (Finset.mem_univ z))
      rw [norm_mul]
      calc ‖M x₀ z‖ * ‖G z y + E z y‖ * w x₀ y
          ≤ ‖M x₀ z‖ * ‖G z y + E z y‖ * (w x₀ z * w z y) :=
            mul_le_mul_of_nonneg_left (htri z) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        _ = ‖M x₀ z‖ * w x₀ z * (‖G z y + E z y‖ * w z y) := by ring
        _ ≤ ‖M x₀ z‖ * w x₀ z * (Real.exp b + S) :=
            mul_le_mul_of_nonneg_left h1 (mul_nonneg (norm_nonneg _) (hw0 _ _).le)
    calc S = ‖∑ z, M x₀ z * (G z y + E z y)‖ * w x₀ y := by rw [hS, hEe, norm_neg]
      _ ≤ (∑ z, ‖M x₀ z * (G z y + E z y)‖) * w x₀ y :=
          mul_le_mul_of_nonneg_right (norm_sum_le _ _) (hw0 _ _).le
      _ = ∑ z, ‖M x₀ z * (G z y + E z y)‖ * w x₀ y := by rw [Finset.sum_mul]
      _ ≤ ∑ z, ‖M x₀ z‖ * w x₀ z * (Real.exp b + S) := Finset.sum_le_sum fun z _ => hterm z
      _ = (∑ z, ‖M x₀ z‖ * w x₀ z) * (Real.exp b + S) := by rw [Finset.sum_mul]
      _ ≤ q * (Real.exp b + S) :=
          mul_le_mul_of_nonneg_right (hrow x₀) (add_nonneg (Real.exp_pos _).le hS0)
  have hSb : S ≤ 6144 * Real.exp (4 * b) * μ := by
    have h1 := mul_le_mul_of_nonneg_right hq2 hS0
    have h2 : S ≤ 2 * (q * Real.exp b) := by
      rw [mul_add] at hSq
      linarith
    have e : Real.exp (4 * b) = Real.exp (3 * b) * Real.exp b := by
      rw [← Real.exp_add]; ring_nf
    refine h2.trans_eq ?_
    rw [hq, e]
    ring
  have hfin : ‖E x y‖ * w x y ≤ 6144 * Real.exp (4 * b) * μ :=
    (hS ▸ hx₀ x (Finset.mem_univ x)).trans hSb
  have hEB : B x y - G x y = E x y := by rw [hE]; rfl
  rw [hEB, Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
  rw [hw] at hfin
  exact hfin

end AndersonEdge
