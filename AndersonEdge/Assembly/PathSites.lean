module

public import AndersonEdge.Assembly.PathResid

/-!
# The selected sites of the path

§36 [sec:centers]: one family of sites for all lists, the selection with the tests of an arbitrary
rule, and the record of the sites on the path.
-/

@[expose] public section

open Matrix MeasureTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Assign Anderson2D.Spatial
open Anderson2D.Forest Anderson2D.Stage AndersonEdge.Lower

noncomputable section

namespace AndersonEdge

/-! ### The sizes -/

/-- Every fixed lower bound on `u` and on `L = u^{2ε}`, and `a log u ≤ L`, hold for `u` large,
(30.2) [eq:D3]. -/
private lemma pathSites_large (a b : ℝ) : ∀ᶠ u : ℝ in Filter.atTop,
    b ≤ u ∧ b ≤ listCost u ∧ a * Real.log u ≤ listCost u := by
  have h2 : (0 : ℝ) < 2 * fineExp := by unfold fineExp; norm_num
  have h3 : Filter.Tendsto listCost Filter.atTop Filter.atTop := tendsto_rpow_atTop h2
  have h4 := (isLittleO_log_rpow_atTop h2).bound (c := (|a| + 1)⁻¹) (by positivity)
  filter_upwards [Filter.eventually_ge_atTop b, h3.eventually_ge_atTop b, h4,
    Filter.eventually_ge_atTop 1] with u e1 e2 e3 e4
  refine ⟨e1, e2, ?_⟩
  have hu0 : 0 ≤ u := by linarith
  have hl : 0 ≤ Real.log u := Real.log_nonneg e4
  rw [Real.norm_of_nonneg hl, Real.norm_of_nonneg (Real.rpow_nonneg hu0 _),
    inv_mul_eq_div, le_div_iff₀ (by positivity)] at e3
  have := mul_le_mul_of_nonneg_left (show a ≤ |a| + 1 by linarith [le_abs_self a]) hl
  unfold listCost
  linarith

/-- `H₀ = L²` and `J₀ = L³`, (30.2) [eq:D3]. -/
private lemma pathSites_costs {u : ℝ} (hu : 0 ≤ u) :
    sizeCut u = listCost u ^ 2 ∧ varCost u = listCost u ^ 3 := by
  have h : ∀ k : ℕ, (u ^ (2 * fineExp)) ^ k = u ^ (2 * fineExp * k) := fun k => by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hu]
  have e4 : 2 * fineExp * ((2 : ℕ) : ℝ) = 4 * fineExp := by push_cast; ring
  have e6 : 2 * fineExp * ((3 : ℕ) : ℝ) = 6 * fineExp := by push_cast; ring
  unfold sizeCut varCost listCost
  rw [h 2, h 3, e4, e6]
  exact ⟨rfl, rfl⟩

/-! ### The family of the possible sites -/

open Classical in
/-- The number of the sites near a site in a family with at most `k + 1` sites in each rectangle of
a set `G`, §36.1 [inw:30.1]. -/
private theorem pathSites_near {l k : ℕ} (G : Finset (Site l × ℕ × ℕ))
    (f : Site l × ℕ × ℕ → Finset (Site l)) (hf : ∀ g, (f g).card ≤ k + 1) (p : Site l → Prop) :
    {x ∈ {x | ∃ g ∈ G, x ∈ Packet.latBox g.1 g.2.1 g.2.2 ∧ x ∈ f g} | p x}.ncard ≤
      (G.filter fun g => ∃ y ∈ Packet.latBox g.1 g.2.1 g.2.2, p y).card * (k + 1) := by
  have hs : {x ∈ {x | ∃ g ∈ G, x ∈ Packet.latBox g.1 g.2.1 g.2.2 ∧ x ∈ f g} | p x} ⊆
      (((G.filter fun g => ∃ y ∈ Packet.latBox g.1 g.2.1 g.2.2, p y).biUnion f : Finset (Site l)) :
        Set (Site l)) := by
    rintro x ⟨⟨g, hg, hx, hxf⟩, hp⟩
    exact Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨g, Finset.mem_filter.2 ⟨hg, x, hx, hp⟩, hxf⟩)
  refine (Set.ncard_le_ncard hs (Finset.finite_toSet _)).trans ?_
  rw [Set.ncard_coe_finset]
  exact Finset.card_biUnion_le_card_mul _ _ _ fun g _ => hf g

/-- The count of the possible sites: `81u^{20+2ρ}` rectangles with `⌈u^{120}⌉` candidates each,
§36.1 [inw:30.1]. -/
private theorem pathSites_row {u ρ a b : ℝ} (hu : 2 ≤ u) (hρ : 0 ≤ ρ)
    (ha : a ≤ 81 * u ^ (20 + 2 * ρ)) (hb0 : 0 ≤ b) (hb : b ≤ 2 * u ^ 120) :
    a * b ≤ u ^ (150 * (1 + ρ)) := by
  have hu0 : 0 < u := by linarith
  have h1 : (1024 : ℝ) ≤ u ^ (10 + 148 * ρ) := by
    calc (1024 : ℝ) = 2 ^ 10 := by norm_num
      _ ≤ u ^ 10 := pow_le_pow_left₀ (by norm_num) hu 10
      _ = u ^ (10 : ℝ) := by rw [← Real.rpow_natCast]; norm_num
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have h2 : u ^ (150 * (1 + ρ)) = u ^ (20 + 2 * ρ) * u ^ 120 * u ^ (10 + 148 * ρ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hu0, ← Real.rpow_add hu0]
    push_cast
    ring_nf
  have h3 : 0 < u ^ (20 + 2 * ρ) * u ^ 120 := by positivity
  rw [h2]
  calc a * b ≤ 81 * u ^ (20 + 2 * ρ) * (2 * u ^ 120) := mul_le_mul ha hb hb0 (by positivity)
    _ = u ^ (20 + 2 * ρ) * u ^ 120 * 162 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) h3.le

/-- The number of the candidates is at most `2u^{120}`, §36.1 [inw:30.1]. -/
private theorem pathSites_last {u : ℝ} (hu : 2 ≤ u) : ((candLast u + 1 : ℕ) : ℝ) ≤ 2 * u ^ 120 := by
  have h1 : (1 : ℝ) ≤ u ^ 120 := one_le_pow₀ (by linarith)
  have h2 : 1 ≤ ⌈u ^ 120⌉₊ := Nat.ceil_pos.2 (by linarith)
  have h3 := (Nat.ceil_lt_add_one (by linarith : 0 ≤ u ^ 120)).le
  rw [candLast, Nat.sub_add_cancel h2]
  linarith

open Classical in
/-- The possible sites of the labels, §36.1 [inw:30.1], for given `u`, mesh and torus: a set `S`
with the count near a site, and one placement `q` of candidates of half side `m` for each rectangle.
For all tiles there are boxes and labels such that the candidates of the labels in the fine case,
and their corners in the literal case, belong to `S`. -/
private theorem pathSites_family (m : ℕ) (u h : ℝ) (l : ℕ) : ∃ S : Set (Site l), ∀ [NeZero l],
    2 ≤ u → 0 < h →
      (∀ ρ : ℝ, 0 ≤ ρ → ∀ x₀ : Site l,
        ({x ∈ S | h * (torusDist x x₀ : ℝ) ≤ u ^ ρ}.ncard : ℝ) ≤ u ^ (150 * (1 + ρ))) ∧
      (10 * Real.log u + 4 ≤ listCost u → listCost u + 2 ≤ sizeCut u →
        ∃ q : Site l × ℕ × ℕ → Fin (candLast u + 1) → Site l,
          (∀ g q', output_placed m (candLast u) g q' → output_placed m (candLast u) g (q g)) ∧
          ∀ (κ : Type) [Fintype κ] (A : BoxFam l κ) (w T : ℝ), TileGeom h w T A →
            ∃ (N : ℕ) (B : BoxFam l (Fin N)) (lab : Finset (Fin N)),
              CenterBoxes h (listCost u) (sizeCut u) A B ∧
              (∀ x, ∃ j ∈ lab, ∀ y ∈ B.box j,
                h * (torusDist x y : ℝ) ≤ 4 * (u ^ 10)⁻¹ + 2 * Real.exp (-listCost u)) ∧
              (∀ F : Finset κ, ((lab ∩ B.over A F).card : ℝ) ≤ F.card * (16 * w ^ 2 * u ^ 20)) ∧
              ∀ j ∈ lab, ∀ x ∈ B.box j,
                (h < Real.exp (-sizeCut u) → ∀ c, x = q (B.corner j, B.s₁ j, B.s₂ j) c → x ∈ S) ∧
                (Real.exp (-sizeCut u) ≤ h → x = B.corner j → x ∈ S)) := by
  by_cases H : NeZero l ∧ 2 ≤ u ∧ 0 < h ∧ 10 * Real.log u + 4 ≤ listCost u ∧
      listCost u + 2 ≤ sizeCut u
  · obtain ⟨hl, hu, hh, hL, hH⟩ := H
    obtain ⟨G, hG, hB⟩ := label_boxes (l := l) hu hh hL hH
    let q : Site l × ℕ × ℕ → Fin (candLast u + 1) → Site l := fun g =>
      if hq : ∃ q', output_placed m (candLast u) g q' then hq.choose else fun _ => 0
    have hq : ∀ g q', output_placed m (candLast u) g q' →
        output_placed m (candLast u) g (q g) := fun g q' h' => by
      have hex : ∃ q', output_placed m (candLast u) g q' := ⟨q', h'⟩
      simp only [q, dite_eq_left hex]
      exact hex.choose_spec
    let f : Site l × ℕ × ℕ → Finset (Site l) := fun g =>
      if h < Real.exp (-sizeCut u) then Finset.univ.image (q g) else {g.1}
    have hf : ∀ g, (f g).card ≤ candLast u + 1 := fun g => by
      by_cases hfi : h < Real.exp (-sizeCut u)
      · simp only [f, ite_eq_left hfi]
        exact Finset.card_image_le.trans_eq (by rw [Finset.card_univ, Fintype.card_fin])
      · simp only [f, ite_eq_right hfi, Finset.card_singleton]
        omega
    refine ⟨{x | ∃ g ∈ G, x ∈ Packet.latBox g.1 g.2.1 g.2.2 ∧ x ∈ f g}, fun _ _ => ⟨?_, ?_⟩⟩
    · intro ρ hρ x₀
      have h1 := pathSites_near G f hf fun x => h * (torusDist x x₀ : ℝ) ≤ u ^ ρ
      refine (Nat.cast_le.2 h1).trans ?_
      rw [Nat.cast_mul]
      exact pathSites_row hu hρ (hG ρ hρ x₀) (Nat.cast_nonneg _) (pathSites_last hu)
    · intro _ _
      refine ⟨q, hq, fun κ _ A w T hA => ?_⟩
      obtain ⟨N, B, lab, b1, b2, b3, b4⟩ := hB κ A w T hA
      refine ⟨N, B, lab, b1, b3, fun F => by convert b4 F, fun j hj x hx => ⟨?_, ?_⟩⟩
      · intro hfi c hc
        refine ⟨_, b2 j hj, hx, ?_⟩
        simp only [f, ite_eq_left hfi]
        exact Finset.mem_image.2 ⟨c, Finset.mem_univ _, hc.symm⟩
      · intro hfi hc
        refine ⟨_, b2 j hj, hx, ?_⟩
        simp only [f, ite_eq_right (not_lt.2 hfi)]
        exact Finset.mem_singleton.2 hc
  · refine ⟨∅, fun {hl} hu hh => ⟨fun ρ _ x₀ => ?_, fun hL hH => ?_⟩⟩
    · simp only [Set.mem_empty_iff_false, false_and, Set.ofPred_false, Set.ncard_empty,
        Nat.cast_zero]
      positivity
    · exact absurd ⟨hl, hu, hh, hL, hH⟩ H

/-! ### The boxes and the candidates -/

/-- The number of the boxes in a set of tiles in both cases, §36.1 [inw:30.1]. -/
private theorem pathSites_card {l : ℕ} [NeZero l] {κ ι : Type} {h w T Lc H₀ : ℝ} [Fintype κ]
    {A : BoxFam l κ} (hA : TileGeom h w T A) (hL : Lc ≤ H₀) [Fintype ι] {B : BoxFam l ι}
    (hB : CenterBoxes h Lc H₀ A B) (F : Finset κ) :
    ((B.over A F).card : ℝ) ≤ F.card * (64 * w ^ 2 * Real.exp (2 * H₀)) := by
  have hh := hA.mesh.1
  obtain ⟨h1, h2⟩ := boxes_card hA hB F
  rcases lt_or_ge h (Real.exp (-H₀)) with hf | hf
  · refine (h1 hf).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) (by positivity)
  · refine (h2 hf).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
    rw [div_le_iff₀ (by positivity)]
    have h3 : 1 ≤ Real.exp H₀ * h := by
      have := mul_le_mul_of_nonneg_left hf (Real.exp_pos H₀).le
      rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at this
    have h4 : 1 ≤ Real.exp (2 * H₀) * h ^ 2 := by
      have := one_le_pow₀ (n := 2) h3
      rwa [mul_pow, ← Real.exp_natCast_mul, Nat.cast_ofNat] at this
    nlinarith [sq_nonneg w, mul_le_mul_of_nonneg_left h4 (sq_nonneg w)]

/-- A site at scaled distance at most `e^{−L}/16` is at distance at most a quarter of the sides of a
box in the fine case, §36.1 [inw:30.1]. -/
private theorem pathSites_quarter {l : ℕ} {κ ι : Type} {h Lc H₀ : ℝ} (hh : 0 < h)
    (hf : h < Real.exp (-H₀)) {A : BoxFam l κ} [Fintype ι] {B : BoxFam l ι}
    (hB : CenterBoxes h Lc H₀ A B) (j : ι) {r : ℕ} (hr : h * (r : ℝ) ≤ Real.exp (-Lc) / 16) :
    r ≤ min (B.s₁ j) (B.s₂ j) / 4 := by
  obtain ⟨-, hlow⟩ := hB.fine hf
  have hcast : ∀ s : ℕ, Real.exp (-Lc) / 4 ≤ h * s → r * 4 ≤ s := fun s h1 => by
    have h2 : h * ((r * 4 : ℕ) : ℝ) ≤ h * s := by push_cast; linarith
    exact_mod_cast le_of_mul_le_mul_left h2 hh
  exact (Nat.le_div_iff_mul_le (by norm_num)).2
    (le_min (hcast _ (hlow j).1) (hcast _ (hlow j).2))

/-- In the fine case every box has a placement of the candidates of half side `m`, §36.1
[inw:30.1], and `m` is at most a quarter of its sides. -/
private theorem pathSites_place {l : ℕ} [NeZero l] {κ ι : Type} {h Lc H₀ : ℝ} (hh : 0 < h)
    (hf : h < Real.exp (-H₀)) {A : BoxFam l κ} [Fintype ι] {B : BoxFam l ι}
    (hB : CenterBoxes h Lc H₀ A B) {m k n : ℕ} (hk : k + 1 ≤ n ^ 2)
    (hs : h * ((2 * n * (2 * m + 1) : ℕ) : ℝ) ≤ Real.exp (-Lc) / 4) (j : ι) :
    m ≤ min (B.s₁ j) (B.s₂ j) / 4 ∧ ∃ q, output_placed m k (B.corner j, B.s₁ j, B.s₂ j) q := by
  obtain ⟨⟨N, hN, hNl, -⟩, hlow⟩ := hB.fine hf
  have hcast : ∀ s : ℕ, Real.exp (-Lc) / 4 ≤ h * s → 2 * n * (2 * m + 1) ≤ s := fun s h1 => by
    have := le_of_mul_le_mul_left (hs.trans h1) hh
    exact_mod_cast this
  obtain ⟨h1, q, h2, h3⟩ := cands_exist (B.corner j) ((hN j).1.trans hNl) ((hN j).2.trans hNl) hk
    (hcast _ (hlow j).1) (hcast _ (hlow j).2)
  exact ⟨h1, q, h2, h3⟩

/-- The array of `⌈u^{60}⌉ × ⌈u^{60}⌉` squares of half side `⌊e^{−2L}/h⌋` holds `⌈u^{120}⌉`
candidates and takes at most a quarter of the side `e^{−L}`, §36.1 [inw:30.1]. -/
private lemma pathSites_fit {u h L : ℝ} (hu : 48 ≤ u) (hh : 0 < h) (hhL : h ≤ Real.exp (-(2 * L)))
    (hL : 61 * Real.log u ≤ L) :
    ⌈u ^ 120⌉₊ ≤ ⌈u ^ 60⌉₊ ^ 2 ∧
      h * ((2 * ⌈u ^ 60⌉₊ * (2 * ⌊Real.exp (-(2 * L)) / h⌋₊ + 1) : ℕ) : ℝ) ≤
        Real.exp (-L) / 4 := by
  have hu0 : 0 < u := by linarith
  have hP : 1 ≤ u ^ 60 := one_le_pow₀ (by linarith)
  refine ⟨Nat.ceil_le.2 ?_, ?_⟩
  · push_cast
    calc u ^ 120 = (u ^ 60) ^ 2 := by rw [← pow_mul]
      _ ≤ _ := pow_le_pow_left₀ (pow_pos hu0 60).le (Nat.le_ceil _) 2
  have hn : (⌈u ^ 60⌉₊ : ℝ) ≤ 2 * u ^ 60 := by
    linarith [Nat.ceil_lt_add_one (show 0 ≤ u ^ 60 by linarith)]
  have hm : h * (⌊Real.exp (-(2 * L)) / h⌋₊ : ℝ) ≤ Real.exp (-(2 * L)) := by
    have := Nat.floor_le (div_nonneg (Real.exp_pos (-(2 * L))).le hh.le)
    rw [le_div_iff₀ hh, mul_comm] at this
    exact this
  have hbig : 48 * u ^ 60 ≤ Real.exp L := by
    calc 48 * u ^ 60 ≤ u * u ^ 60 := mul_le_mul_of_nonneg_right hu (by positivity)
      _ = Real.exp (61 * Real.log u) := by
        rw [← pow_succ', show (61 : ℝ) = ((61 : ℕ) : ℝ) by norm_num, Real.exp_natCast_mul,
          Real.exp_log hu0]
      _ ≤ _ := Real.exp_le_exp.2 hL
  have hsplit : Real.exp L * Real.exp (-(2 * L)) = Real.exp (-L) := by
    rw [← Real.exp_add]
    ring_nf
  generalize ⌊Real.exp (-(2 * L)) / h⌋₊ = m at hm ⊢
  generalize ⌈u ^ 60⌉₊ = n at hn ⊢
  have h3 : h * (2 * (m : ℝ) + 1) ≤ 3 * Real.exp (-(2 * L)) := by
    have e : h * (2 * (m : ℝ) + 1) = 2 * (h * m) + h := by ring
    rw [e]
    linarith
  have h4 : 0 ≤ h * (2 * (m : ℝ) + 1) := mul_nonneg hh.le (by positivity)
  push_cast
  calc h * (2 * (n : ℝ) * (2 * (m : ℝ) + 1)) = 2 * n * (h * (2 * m + 1)) := by ring
    _ ≤ 2 * (2 * u ^ 60) * (3 * Real.exp (-(2 * L))) := by gcongr
    _ = 48 * u ^ 60 * Real.exp (-(2 * L)) / 4 := by ring
    _ ≤ Real.exp L * Real.exp (-(2 * L)) / 4 := by gcongr
    _ = _ := by rw [hsplit]

/-- The two union bounds of §36.1 [inw:30.1] for `e^{12T}` tiles with `N_a ≤ e^{3L}` boxes and
tests of probability `e^{−99L}`, at exponents at least `u²`. -/
private lemma pathSites_union {A₀ cst u L Na : ℝ} (hu : (12 + A₀) * cst + 1 ≤ u) (hu1 : 1 ≤ u)
    (hL : 1 ≤ L) (hNa0 : 0 ≤ Na)
    (hNa : Na ≤ Real.exp (3 * L)) {k m₂ : ℕ} (hk : u ^ 2 ≤ ((k + 1 : ℕ) : ℝ))
    (hm : u ^ 2 ≤ (m₂ : ℝ)) :
    Real.exp (12 * (cst * u)) * Na * Real.exp (-(99 * L)) ^ (k + 1) +
        Real.exp (12 * (cst * u)) * (Na * Real.exp (-(99 * L))) ^ m₂ ≤
      Real.exp (-(A₀ * (cst * u))) := by
  have hu0 : 0 < u := by linarith
  have hexp : ∀ m : ℕ, u ^ 2 ≤ m → Real.exp (12 * (cst * u)) *
      Real.exp (-(96 * L)) ^ m ≤ Real.exp (-(A₀ * (cst * u))) / 2 := by
    intro m hm
    have k1 : u ^ 2 ≤ L * m :=
      hm.trans (le_mul_of_one_le_left (Nat.cast_nonneg _) hL)
    have k2 : (12 + A₀) * cst * u ≤ u ^ 2 := by
      rw [sq]
      exact mul_le_mul_of_nonneg_right (by linarith) hu0.le
    have k4 : 1 ≤ u ^ 2 := one_le_pow₀ hu1
    have k5 : Real.exp (-1) ≤ 1 / 2 := by
      linarith [Real.exp_neg_one_lt_d9]
    rw [← Real.exp_natCast_mul, ← Real.exp_add]
    calc _ ≤ Real.exp (-(A₀ * (cst * u)) + -1) := Real.exp_le_exp.2 (by linarith)
      _ ≤ Real.exp (-(A₀ * (cst * u))) * (1 / 2) := by
        rw [Real.exp_add]
        exact mul_le_mul_of_nonneg_left k5 (Real.exp_pos _).le
      _ = _ := by ring
  have hp : 0 ≤ Real.exp (-(99 * L)) := (Real.exp_pos _).le
  have hNp : Na * Real.exp (-(99 * L)) ≤ Real.exp (-(96 * L)) := by
    calc _ ≤ Real.exp (3 * L) * Real.exp (-(99 * L)) := mul_le_mul_of_nonneg_right hNa hp
      _ = _ := by
        rw [← Real.exp_add]
        ring_nf
  have hpq : Real.exp (-(99 * L)) ≤ Real.exp (-(96 * L)) := Real.exp_le_exp.2 (by linarith)
  have c1 : Na * Real.exp (-(99 * L)) ^ (k + 1) ≤ Real.exp (-(96 * L)) ^ (k + 1) := by
    rw [pow_succ', pow_succ', ← mul_assoc]
    exact mul_le_mul hNp (pow_le_pow_left₀ hp hpq k) (pow_nonneg hp k) (Real.exp_pos _).le
  have c2 : (Na * Real.exp (-(99 * L))) ^ m₂ ≤ Real.exp (-(96 * L)) ^ m₂ :=
    pow_le_pow_left₀ (mul_nonneg hNa0 hp) hNp _
  have hX := (Real.exp_pos (12 * (cst * u))).le
  have f1 := (mul_le_mul_of_nonneg_left c1 hX).trans (hexp _ hk)
  have f2 := (mul_le_mul_of_nonneg_left c2 hX).trans (hexp _ hm)
  rw [mul_assoc (Real.exp (12 * (cst * u))) Na]
  linarith

/-- **§36.1 [inw:30.1] for the tests of a rule**: the family `𝒞` of the possible sites of the labels
comes first; then the power, the width of the tiles, `c_*` and the rule of the lists and tests; then
the host and the tiles. The selection depends on the field only, and off the exceptional set of
fields every selected site passes the tests of the rule. -/
theorem sites_exist : ∃ 𝒞 : SiteFam, (∀ κ : ℝ, 150 ≤ κ → 𝒞.Ok κ) ∧
    ∀ (A₀ Cw cst : ℝ) (𝒲 : ListRule), 0 ≤ A₀ → 0 < cst → 𝒲.Ok → ∃ u₀ : ℝ, 2 ≤ u₀ ∧
    ∀ (H : HostPar) (l : ℕ) [NeZero l] (κ : Type) [Fintype κ] (F : BoxFam l κ), u₀ ≤ H.u →
      H.T = cst * H.u → 1 + Real.log (1 / H.h) ≤ 8 * H.u → TileGeom H.h (H.u ^ Cw) H.T F →
      ∃ (nb : ℕ) (B : BoxFam l (Fin nb)) (nom : Fin nb → Site l) (lab : Finset (Fin nb))
        (sel : (Site l → ℝ) → Fin nb → Site l) (E : Set (Site l → ℝ)),
        (∀ j ∈ lab, nom j ∈ 𝒞 H l ∧ ∀ X, sel X j ∈ 𝒞 H l) ∧
        (∀ (Ω : Type) (mp : MeasurableSpace Ω) [MeasurableSpace Ω] (μ : Measure Ω)
          (X : Ω → Site l → ℝ), Measurable[mp] X → μ.map X = stdGauss (Site l) →
          AEMeasurable X μ → CenterOut A₀ H.T H.u H.h (H.u ^ Cw) F B mp μ nom
            (fun ω => sel (X ω)) lab (X ⁻¹' E)) ∧
        (H.h < Real.exp (-sizeCut H.u) → ∀ X ∉ E, ∀ j,
          X ∉ 𝒲.bad H (levelScale H.u) l (sel X j)) := by
  classical
  choose cen hcen using fun u h : ℝ => fun l : ℕ =>
    pathSites_family ⌊Real.exp (-(2 * listCost u)) / h⌋₊ u h l
  refine ⟨fun H l => cen H.u H.h l, fun κ hκ => ⟨2, fun H l _ hu ρ hρ x₀ => ?_⟩,
    fun A₀ Cw cst 𝒲 hA₀ hcst h𝒲 => ?_⟩
  · have hh : 0 < H.h := Real.exp_pos _
    refine (((hcen H.u H.h l) hu hh).1 ρ hρ x₀).trans
      (Real.rpow_le_rpow_of_exponent_le (by linarith) ?_)
    exact mul_le_mul_of_nonneg_right hκ (by linarith)
  obtain ⟨-, u₁, h₁⟩ := h𝒲
  obtain ⟨u₂, h₂⟩ := Filter.eventually_atTop.1
    (pathSites_large (61 + 2 * |Cw|) (max (max 576 𝒲.κ) ((12 + A₀) * cst + 1)))
  refine ⟨max 2 (max u₁ u₂), le_max_left _ _, fun H l _ κ _ F hu hT _ hF => ?_⟩
  obtain ⟨hu2, hu⟩ := max_le_iff.1 hu
  obtain ⟨hu₁, hu₂⟩ := max_le_iff.1 hu
  obtain ⟨big, bigL, hlog⟩ := h₂ H.u hu₂
  simp only [max_le_iff] at big bigL
  obtain ⟨⟨g576, -⟩, gA⟩ := big
  obtain ⟨⟨gL, gκ⟩, -⟩ := bigL
  have hu0 : 0 < H.u := by linarith
  have hu1 : 1 ≤ H.u := by linarith
  have hl0 : 0 ≤ Real.log H.u := Real.log_nonneg hu1
  have hlogw : (61 + 2 * |Cw|) * Real.log H.u =
      61 * Real.log H.u + 2 * |Cw| * Real.log H.u := by ring
  have hw0 : 0 ≤ 2 * |Cw| * Real.log H.u := mul_nonneg (by positivity) hl0
  have hsize := (pathSites_costs hu0.le).1
  have hsq : 8 * listCost H.u ≤ listCost H.u ^ 2 := by
    rw [sq]
    exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have hL10 : 10 * Real.log H.u + 4 ≤ listCost H.u := by linarith
  have hLH : listCost H.u + 2 ≤ sizeCut H.u := by rw [hsize]; linarith
  have hh : 0 < H.h := hF.mesh.1
  obtain ⟨q₀, hq₀, hlab⟩ := (hcen H.u H.h l hu2 hh).2 hL10 hLH
  obtain ⟨Nb, B, lab, hB, hnear, hfew, hmem⟩ := hlab κ F _ _ hF
  have hcount := pathSites_card hF (by linarith : listCost H.u ≤ sizeCut H.u) hB
  rcases lt_or_ge H.h (Real.exp (-sizeCut H.u)) with hf | hf
  · have hhL : H.h ≤ Real.exp (-(2 * listCost H.u)) :=
      hf.le.trans (Real.exp_le_exp.2 (by linarith))
    obtain ⟨hn, hfit⟩ := pathSites_fit (by linarith : 48 ≤ H.u) hh hhL (by linarith)
    have hk : candLast H.u + 1 ≤ ⌈H.u ^ 60⌉₊ ^ 2 := by
      rw [candLast, Nat.sub_add_cancel (Nat.ceil_pos.2 (pow_pos hu0 120))]
      exact hn
    have hpl := pathSites_place hh hf hB hk hfit
    obtain ⟨q, hqdef⟩ : ∃ q : Fin Nb → Fin (candLast H.u + 1) → Site l,
        q = fun j => q₀ (B.corner j, B.s₁ j, B.s₂ j) := ⟨_, rfl⟩
    have hqp : ∀ j, output_placed ⌊Real.exp (-(2 * listCost H.u)) / H.h⌋₊ (candLast H.u)
        (B.corner j, B.s₁ j, B.s₂ j) (q j) := fun j => by
      obtain ⟨-, q', h'⟩ := hpl j
      rw [hqdef]
      exact hq₀ _ q' h'
    have hq : CandFam ⌊Real.exp (-(2 * listCost H.u)) / H.h⌋₊ (candLast H.u) B q :=
      ⟨fun j c y hy => (hqp j).1 c y (hy.trans (hpl j).1), fun j => (hqp j).2⟩
    have htests := (h₁ H l hu₁).tests (levelScale H.u) (fun n => ⟨le_rfl, by linarith⟩) hf
    have hloc : ∀ c (X X' : Site l → ℝ),
        (∀ x, torusDist c x ≤ ⌊Real.exp (-(2 * listCost H.u)) / H.h⌋₊ → X x = X' x) →
        (X ∈ 𝒲.bad H (levelScale H.u) l c ↔ X' ∈ 𝒲.bad H (levelScale H.u) l c) :=
      fun c X X' h => (htests c).2.2 X X' fun x hx =>
        h x (Nat.le_floor (by rw [le_div_iff₀ hh, mul_comm]; exact hx))
    have hP : ∀ c, stdGauss (Site l) (𝒲.bad H (levelScale H.u) l c) ≤
        ENNReal.ofReal (Real.exp (-(99 * listCost H.u))) := fun c => by
      refine (htests c).2.1.trans (ENNReal.ofReal_le_ofReal ?_)
      have h3 : 𝒲.κ ≤ Real.exp (listCost H.u) := by
        linarith [Real.add_one_le_exp (listCost H.u)]
      refine (mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le).trans_eq ?_
      rw [← Real.exp_add]
      ring_nf
    have hNa : ∀ a, ((B.over F {a}).card : ℝ) ≤
        64 * (H.u ^ Cw) ^ 2 * Real.exp (2 * listCost H.u) := fun a => by
      simpa using (boxes_card hF hB {a}).1 hf
    have hbad := centerBad_prob hB hq (fun c => (htests c).1) hloc (Real.exp_pos _).le hP hNa
      hF.count ⌈H.u ^ 2⌉₊
    have hspec := centerSite_spec F B q (fun c => (htests c).1) ⌈H.u ^ 2⌉₊
    have hq0 : ∀ j c, q j c ∈ B.box j := fun j c =>
      hq.inside j c _ ((Anderson2D.torusDist_self _).trans_le (Nat.zero_le _))
    have hmid : ∀ j c y, H.h * (torusDist (q j c) y : ℝ) ≤ Real.exp (-listCost H.u) / 16 →
        y ∈ B.box j := fun j c y hy => (hqp j).1 c y (pathSites_quarter hh hf hB j hy)
    have hfam : ∀ j ∈ lab, ∀ c, q j c ∈ cen H.u H.h l := fun j hj c =>
      (hmem j hj _ (hq0 j c)).1 hf c (by rw [hqdef])
    have hNab : 64 * (H.u ^ Cw) ^ 2 * Real.exp (2 * listCost H.u) ≤
        Real.exp (3 * listCost H.u) := by
      have h3 : (H.u ^ Cw) ^ 2 ≤ Real.exp (2 * |Cw| * Real.log H.u) := by
        rw [Real.rpow_def_of_pos hu0, ← Real.exp_natCast_mul]
        refine Real.exp_le_exp.2 ?_
        have := mul_le_mul_of_nonneg_left (le_abs_self Cw) hl0
        push_cast
        linarith
      have h4 : (64 : ℝ) ≤ Real.exp (Real.log H.u) := by
        rw [Real.exp_log hu0]
        linarith
      have h5 : 64 * (H.u ^ Cw) ^ 2 ≤ Real.exp (listCost H.u) := by
        refine (mul_le_mul h4 h3 (sq_nonneg _) (Real.exp_pos _).le).trans ?_
        rw [← Real.exp_add]
        exact Real.exp_le_exp.2 (by linarith)
      refine (mul_le_mul_of_nonneg_right h5 (Real.exp_pos _).le).trans_eq ?_
      rw [← Real.exp_add]
      ring_nf
    refine ⟨Nb, B, fun j => q j 0, lab, centerSite q (𝒲.bad H (levelScale H.u) l),
      centerBad F B q (𝒲.bad H (levelScale H.u) l) ⌈H.u ^ 2⌉₊,
      fun j hj => ⟨hfam j hj 0, fun X => hfam j hj _⟩, fun Ω mp _ μ X hX hμ hXm => ?_,
      fun _ X hX j => (hspec.2 X hX).1 j⟩
    refine ⟨hB, fun j => hq0 j 0, fun ω j => hq0 j _,
      fun _ j y => ⟨hmid j 0 y, fun ω => hmid j _ y⟩, fun j => (hspec.1 j).comp hX, hX hbad.1,
      ?_, ?_, fun h' => absurd hf (not_lt.2 h'), hcount, hnear, fun F₀ => by convert hfew F₀⟩
    · rw [← Measure.map_apply_of_aemeasurable hXm hbad.1, hμ]
      refine hbad.2.trans (ENNReal.ofReal_le_ofReal ?_)
      rw [hT]
      refine pathSites_union gA hu1 (by linarith) (by positivity) hNab ?_ (Nat.le_ceil _)
      rw [candLast, Nat.sub_add_cancel (Nat.ceil_pos.2 (pow_pos hu0 120))]
      exact (pow_le_pow_right₀ hu1 (by norm_num)).trans (Nat.le_ceil _)
    · intro ω hω a
      exact (hspec.2 (X ω) hω).2 a
  · have hcor : ∀ j, B.corner j ∈ B.box j := fun j => by
      simp only [BoxFam.box, Packet.latBox, Finset.mem_image, Finset.mem_product,
        Finset.mem_range]
      exact ⟨(0, 0), ⟨(hB.pos j).1, (hB.pos j).2⟩, by simp⟩
    have hfam : ∀ j ∈ lab, B.corner j ∈ cen H.u H.h l := fun j hj =>
      (hmem j hj _ (hcor j)).2 hf rfl
    refine ⟨Nb, B, B.corner, lab, fun _ => B.corner, ∅,
      fun j hj => ⟨hfam j hj, fun _ => hfam j hj⟩, ?_, fun h' => absurd h' (not_lt.2 hf)⟩
    intro Ω mp _ μ X _ _ _
    refine ⟨hB, hcor, fun _ => hcor, fun h' => absurd h' (not_lt.2 hf), fun j => measurable_const,
      by simp, by simp, ?_, fun _ _ => rfl, hcount, hnear, fun F₀ => by convert hfew F₀⟩
    intro ω _ a
    simp only [ne_eq, not_true_eq_false, Finset.filter_false, Finset.card_empty]
    exact Nat.ceil_pos.2 (by positivity)

/-! ### Distances of sites and of supertiles -/

/-- Two sites of an arc of `m + 1` sites are at cyclic distance at most `m`. -/
private lemma pathSites_arc {l : ℕ} (a : ZMod l) {i k m : ℕ} (hi : i ≤ m) (hk : k ≤ m) :
    Anderson2D.cyclicDist (a + (i : ZMod l)) (a + (k : ZMod l)) ≤ m := by
  have key : ∀ i k : ℕ, k ≤ i → i ≤ m →
      (a + (i : ZMod l) - (a + (k : ZMod l))).val ≤ m := fun i k h h' => by
    rw [add_sub_add_left_eq_sub, ← Nat.cast_sub h, ZMod.val_natCast]
    exact (Nat.mod_le _ _).trans ((Nat.sub_le _ _).trans h')
  unfold Anderson2D.cyclicDist
  rcases le_total k i with h | h
  · exact (min_le_left _ _).trans (key i k h hi)
  · exact (min_le_right _ _).trans (key k i h hk)

/-- Two sites of a rectangle with scaled sides at most `s` are at scaled distance at most `s`,
§36.1 [inw:30.1]. -/
private lemma pathSites_diam {l : ℕ} {h s : ℝ} (hh : 0 ≤ h) (a x y : Site l) {m₁ m₂ : ℕ}
    (h₁ : h * m₁ ≤ s) (h₂ : h * m₂ ≤ s) (hx : x ∈ Packet.latBox a m₁ m₂)
    (hy : y ∈ Packet.latBox a m₁ m₂) : h * (torusDist x y : ℝ) ≤ s := by
  simp only [Packet.latBox, Finset.mem_image, Finset.mem_product, Finset.mem_range,
    Prod.exists] at hx hy
  obtain ⟨i, k, ⟨hi, hk⟩, rfl⟩ := hx
  obtain ⟨i', k', ⟨hi', hk'⟩, rfl⟩ := hy
  have hd : torusDist (a.1 + (i : ZMod l), a.2 + (k : ZMod l))
      (a.1 + (i' : ZMod l), a.2 + (k' : ZMod l)) ≤ max m₁ m₂ :=
    max_le_max (pathSites_arc a.1 hi.le hi'.le) (pathSites_arc a.2 hk.le hk'.le)
  refine (mul_le_mul_of_nonneg_left (Nat.cast_le.2 hd) hh).trans ?_
  rw [Nat.cast_max, mul_max_of_nonneg _ _ hh]
  exact max_le h₁ h₂

/-- The triangle inequality for the scaled distance of the torus. -/
private lemma pathSites_tri {l : ℕ} [NeZero l] {h : ℝ} (hh : 0 ≤ h) (x y z : Site l) :
    h * (torusDist x z : ℝ) ≤ h * torusDist x y + h * torusDist y z := by
  have h1 : torusDist x z ≤ torusDist x y + torusDist y z :=
    Anderson2D.Return.transferSquares_torusDist_triangle x y z
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast h1) hh

/-- The tiles within the index distance `R` of a tile are at most `(2R + 1)²`. -/
private lemma pathSites_ball {q : ℕ} [NeZero q] (a : TileIndex q q) (R : ℕ) :
    (Finset.univ.filter fun b => indexDist a b ≤ R).card ≤ (2 * R + 1) ^ 2 := by
  have axis : ∀ x y : ZMod q, Anderson2D.cyclicDist x y ≤ R →
      ∃ i ∈ Finset.Icc (-(R : ℤ)) R, x + (i : ZMod q) = y := fun x y h => by
    rcases min_le_iff.1 h with h | h
    · refine ⟨-((x - y).val : ℤ), Finset.mem_Icc.2 (by omega), ?_⟩
      rw [Int.cast_neg, Int.cast_natCast, ZMod.natCast_zmod_val]
      ring
    · refine ⟨((y - x).val : ℤ), Finset.mem_Icc.2 (by omega), ?_⟩
      rw [Int.cast_natCast, ZMod.natCast_zmod_val]
      ring
  have hsub : (Finset.univ.filter fun b => indexDist a b ≤ R) ⊆
      (Finset.Icc (-(R : ℤ)) R ×ˢ Finset.Icc (-(R : ℤ)) R).image
        fun p => (a.1 + (p.1 : ZMod q), a.2 + (p.2 : ZMod q)) := fun b hb => by
    obtain ⟨h1, h2⟩ := max_le_iff.1 (Finset.mem_filter.1 hb).2
    obtain ⟨i, hi, e1⟩ := axis _ _ h1
    obtain ⟨j, hj, e2⟩ := axis _ _ h2
    exact Finset.mem_image.2 ⟨(i, j), Finset.mem_product.2 ⟨hi, hj⟩, Prod.ext e1 e2⟩
  refine (Finset.card_le_card hsub).trans (Finset.card_image_le.trans_eq ?_)
  rw [Finset.card_product, Int.card_Icc,
    show ((R : ℤ) + 1 - -(R : ℤ)).toNat = 2 * R + 1 by omega, sq]

/-- The distance of two supertiles is attained at two of their sites, §33.6 [sub:hybrid-6]. -/
private lemma pathSites_attain {l l' n : ℕ} [NeZero l] [NeZero l'] {Ωs : Fin (n + 1) → Type}
    [∀ k, MeasurableSpace (Ωs k)] (D : PathSel l l' n Ωs) [NeZero D.W.q]
    (a b : TileIndex D.W.q D.W.q) (ha : (D.reg a).Nonempty) (hb : (D.reg b).Nonempty) :
    ∃ s ∈ D.reg a, ∃ t ∈ D.reg b, D.W.supDist a b = D.W.h * torusDist s t := by
  classical
  have hmem : ∀ c x, x ∈ D.reg c ↔ D.W.AboveSet {(tileIdx D.W.q).symm c} x := fun c x => by
    unfold PathSel.reg
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  obtain ⟨T, hT⟩ : ∃ T : Set ℝ, T = {r : ℝ | ∃ s t : Site l,
      D.W.AboveSet {(tileIdx D.W.q).symm a} s ∧ D.W.AboveSet {(tileIdx D.W.q).symm b} t ∧
        r = D.W.h * torusDist s t} := ⟨_, rfl⟩
  have hne : T.Nonempty := by
    obtain ⟨s, hs⟩ := ha
    obtain ⟨t, ht⟩ := hb
    exact ⟨D.W.h * torusDist s t, hT ▸ ⟨s, t, (hmem a s).1 hs, (hmem b t).1 ht, rfl⟩⟩
  have hfin : T.Finite := by
    refine (Set.finite_range fun p : Site l × Site l => D.W.h * torusDist p.1 p.2).subset ?_
    rw [hT]
    rintro r ⟨s, t, -, -, rfl⟩
    exact ⟨(s, t), rfl⟩
  have hinf : D.W.supDist a b = sInf T := by
    rw [hT]
    unfold SelObj.supDist
    rfl
  have h := hne.csInf_mem hfin
  rw [← hinf] at h
  generalize D.W.supDist a b = r at h ⊢
  rw [hT] at h
  obtain ⟨s, t, hs, ht, he⟩ := h
  exact ⟨s, (hmem a s).2 hs, t, (hmem b t).2 ht, he⟩

/-! ### The labels on the path -/

/-- The labels of a component are good, §36.2 [inw:30.2]: every charged set of at most `u`
supertiles of total charge at most `u^{1.004}` off the exception. The buffer has at most `9u⁵`
supertiles. -/
theorem path_good {Cd Cw κ cst : ℝ} (hκ : 150 ≤ κ ∧ Cd + 2 ≤ κ ∧ Cw + 2 ≤ κ) (hCd : 0 ≤ Cd)
    (hcs : 0 < cst ∧ cst ≤ 1) (c : SelConst) (hc : c.Cd = Cd) (hA : 1 ≤ c.A) (ha : 0 < c.acap) :
    ∃ u₀ : ℝ, 2 ≤ u₀ ∧
    ∀ (l l' n : ℕ) [NeZero l] [NeZero l'] (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (D : PathSel l l' n Ωs) [NeZero D.W.q] (H : HostPar) (A₀ : ℝ) (𝒞 : SiteFam)
      (bad : Site l → Set (Site l → ℝ)) (F : BoxFam l (TileIndex D.W.q D.W.q))
      (lab : Finset (Fin D.nb)) (E : Set (Site l → ℝ)) (dm : ℕ → ℕ)
      (V : ∀ s : ListIx l, GridSpace (Site l) n Ωs → Matrix (Fin s.1) (Fin (dm s.1)) ℝ),
      u₀ ≤ H.u → H.T = cst * H.u → D.SelOk H c → D.SiteOk H A₀ Cw 𝒞 bad F lab E →
      ∀ ω, stdNative D.g H.u H.h D.n₀ (D.nd 1) ω ∉ E →
      ∀ S : Finset (TileIndex D.W.q D.W.q), (S.card : ℝ) ≤ H.u →
      ∑ a ∈ S, D.ch ω a ≤ H.u ^ (1.004 : ℝ) → (∀ a ∈ S, 0 < D.ch ω a) →
      (D.path H dm V).Good H κ 𝒞 S ω := by
  obtain ⟨u₁, h2u, H₁⟩ := path_tiles (κ := κ) hCd hκ.2.1
  obtain ⟨u₂, -, H₂⟩ := resid_mass (κ := 3) le_rfl hcs c hA ha
  obtain ⟨u₃, H₃⟩ := Filter.eventually_atTop.1 ((pathSites_large (61 + 2 * |Cw|) 576).and
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 71 / 1000)).eventually_ge_atTop 3))
  refine ⟨max u₁ (max u₂ u₃), h2u.trans (le_max_left _ _), ?_⟩
  intro l l' n _ _ Ωs _ D _ H A₀ 𝒞 bad F lab E dm V hu hT hD hS ω hω S hcard hch _
  classical
  simp only [max_le_iff] at hu
  obtain ⟨hu₁, hu₂, hu₃⟩ := hu
  obtain ⟨⟨g576, gL, hlog⟩, g071⟩ := H₃ H.u hu₃
  obtain ⟨hne, hdist, hindex, -, hsup⟩ := H₁ l l' n Ωs D H c hc hu₁ hD
  obtain ⟨hlocal, ⟨hmass, -⟩, -⟩ := H₂ l l' n Ωs D H hu₂ hT hD ω S
  have hu0 : 0 < H.u := by linarith
  have hu1 : 1 ≤ H.u := by linarith
  have hl0 : 0 ≤ Real.log H.u := Real.log_nonneg hu1
  have hlogw : (61 + 2 * |Cw|) * Real.log H.u =
      61 * Real.log H.u + 2 * |Cw| * Real.log H.u := by ring
  have hw0 : 0 ≤ 2 * |Cw| * Real.log H.u := mul_nonneg (by positivity) hl0
  obtain ⟨hsize, hvar⟩ := pathSites_costs hu0.le
  have hsq : 8 * listCost H.u ≤ listCost H.u ^ 2 := by
    rw [sq]
    exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have hcube : 8 * listCost H.u ^ 2 ≤ listCost H.u ^ 3 := by
    rw [pow_succ' (listCost H.u) 2]
    exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  have hh : D.W.h = H.h := hD.host.2.2
  have hh0 : 0 < H.h := hS.tiles.1.mesh.1
  have hB := hS.out.boxes
  have hsite : ∀ i, D.site H ω i ∈ D.bx.box i := hS.out.site_mem ω
  have hκ150 := hκ.1
  -- the powers of `u`
  have h10 : (0 : ℝ) < H.u ^ 10 := pow_pos hu0 10
  have hexpL : Real.exp (-listCost H.u) ≤ (H.u ^ 11)⁻¹ := by
    have e : H.u ^ 11 = Real.exp (11 * Real.log H.u) := by
      rw [show (11 : ℝ) = ((11 : ℕ) : ℝ) by norm_num, Real.exp_natCast_mul, Real.exp_log hu0]
    rw [e, ← Real.exp_neg]
    exact Real.exp_le_exp.2 (by linarith)
  have hsmall : 2 * Real.exp (-listCost H.u) ≤ (H.u ^ 10)⁻¹ := by
    refine (mul_le_mul_of_nonneg_left hexpL zero_le_two).trans ?_
    have e : (H.u ^ 11)⁻¹ = (H.u ^ 10)⁻¹ * H.u⁻¹ := by rw [pow_succ, mul_inv]
    have h2 : H.u⁻¹ ≤ 2⁻¹ := inv_anti₀ two_pos (by linarith)
    rw [e]
    have := mul_le_mul_of_nonneg_left h2 (inv_pos.2 h10).le
    linarith
  have hone : 5 * (H.u ^ 10)⁻¹ ≤ 1 := by
    have h5 : (5 : ℝ) ≤ H.u ^ 10 :=
      (by linarith : (5 : ℝ) ≤ H.u).trans (le_self_pow₀ hu1 (by norm_num))
    have := mul_le_mul_of_nonneg_right h5 (inv_pos.2 h10).le
    rwa [mul_inv_cancel₀ h10.ne'] at this
  have hκpow : H.u ^ (150 : ℕ) ≤ H.u ^ κ := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hu1 (by exact_mod_cast hκ.1)
  have h5κ : 5 * H.u ^ 2 ≤ H.u ^ κ := by
    refine le_trans ?_ hκpow
    have h3 : 5 * H.u ^ 2 ≤ H.u ^ 3 := by
      rw [pow_succ' H.u 2]
      exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
    exact h3.trans (pow_le_pow_right₀ hu1 (by norm_num))
  have hwκ : 2 * H.u ^ Cw + 1 ≤ 2 * H.u ^ κ := by
    have h1 : H.u ^ (Cw + 2) ≤ H.u ^ κ := Real.rpow_le_rpow_of_exponent_le hu1 hκ.2.2
    rw [Real.rpow_add hu0, Real.rpow_two] at h1
    have h4 : (4 : ℝ) ≤ H.u ^ 2 := by nlinarith
    have h5 := mul_le_mul_of_nonneg_left h4 (Real.rpow_nonneg hu0.le Cw)
    have h6 : H.u ≤ H.u ^ κ := Real.self_le_rpow_of_one_le hu1 (by linarith)
    linarith
  -- the buffer
  obtain ⟨N, hN⟩ : ∃ N : Finset (TileIndex D.W.q D.W.q),
      N = Finset.univ.filter fun b => ∃ a ∈ S, D.W.supDist a b ≤ H.u ^ 2 + 1 := ⟨_, rfl⟩
  have hbuf : ∀ i, i ∈ D.buf H S ↔ ∃ a ∈ S, ∃ b, D.W.supDist a b ≤ H.u ^ 2 + 1 ∧
      D.bx.box i ⊆ D.reg b := fun i => by
    unfold PathSel.buf
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have hinN : ∀ i ∈ D.buf H S, ∃ b ∈ N, D.bx.box i ⊆ F.box b := fun i hi => by
    obtain ⟨a, haS, b, hab, hsub⟩ := (hbuf i).1 hi
    refine ⟨b, ?_, fun x hx => (hS.tiles.2 b x).1 (hsub hx)⟩
    rw [hN]
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, a, haS, hab⟩
  have hNcard : (N.card : ℝ) ≤ S.card * (9 * H.u ^ 4) := by
    obtain ⟨R, hR⟩ : ∃ R : ℕ, R = ⌊H.u ^ 2 + 4⌋₊ := ⟨_, rfl⟩
    have hsub : N ⊆ S.biUnion fun a => Finset.univ.filter fun b => indexDist a b ≤ R := by
      intro b hb
      rw [hN, Finset.mem_filter] at hb
      obtain ⟨-, a, haS, hab⟩ := hb
      refine Finset.mem_biUnion.2 ⟨a, haS, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩⟩
      rw [hR]
      refine Nat.le_floor ?_
      linarith [hindex a b]
    have h1 : N.card ≤ S.card * (2 * R + 1) ^ 2 :=
      (Finset.card_le_card hsub).trans
        (Finset.card_biUnion_le_card_mul _ _ _ fun a _ => pathSites_ball a R)
    refine (Nat.cast_le.2 h1).trans ?_
    rw [Nat.cast_mul]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    have h2 : (R : ℝ) ≤ H.u ^ 2 + 4 := hR ▸ Nat.floor_le (by positivity)
    have h3 : (9 : ℝ) ≤ H.u ^ 2 := by nlinarith
    have h4 : ((2 * R + 1 : ℕ) : ℝ) ≤ 3 * H.u ^ 2 := by
      push_cast
      linarith
    rw [Nat.cast_pow]
    refine (pow_le_pow_left₀ (Nat.cast_nonneg _) h4 2).trans_eq ?_
    ring
  have hN9 : (N.card : ℝ) ≤ 9 * H.u ^ 5 := by
    refine hNcard.trans ((mul_le_mul_of_nonneg_right hcard (by positivity)).trans_eq ?_)
    ring
  have hbufcard : ((D.buf H S).card : ℝ) ≤ Real.exp (3 * sizeCut H.u) := by
    have hsub : D.buf H S ⊆ D.bx.over F N := fun i hi => by
      unfold BoxFam.over
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hinN i hi⟩
    have h1 := (Nat.cast_le.2 (Finset.card_le_card hsub)).trans (hS.out.count N)
    have h2 : (H.u ^ Cw) ^ 2 ≤ Real.exp (2 * |Cw| * Real.log H.u) := by
      rw [Real.rpow_def_of_pos hu0, ← Real.exp_natCast_mul]
      refine Real.exp_le_exp.2 ?_
      have := mul_le_mul_of_nonneg_left (le_abs_self Cw) hl0
      push_cast
      linarith
    have h3 : (576 : ℝ) ≤ Real.exp (Real.log H.u) := by rwa [Real.exp_log hu0]
    have h4 : H.u ^ 5 = Real.exp (5 * Real.log H.u) := by
      rw [show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.exp_natCast_mul, Real.exp_log hu0]
    have h5 : 576 * (H.u ^ Cw) ^ 2 * H.u ^ 5 ≤ Real.exp (sizeCut H.u) := by
      rw [h4]
      refine (mul_le_mul_of_nonneg_right (mul_le_mul h3 h2 (sq_nonneg _) (Real.exp_pos _).le)
        (Real.exp_pos _).le).trans ?_
      rw [← Real.exp_add, ← Real.exp_add]
      exact Real.exp_le_exp.2 (by rw [hsize]; linarith)
    refine h1.trans ((mul_le_mul_of_nonneg_right hN9 (by positivity)).trans ?_)
    have e : 9 * H.u ^ 5 * (64 * (H.u ^ Cw) ^ 2 * Real.exp (2 * sizeCut H.u)) =
        576 * (H.u ^ Cw) ^ 2 * H.u ^ 5 * Real.exp (2 * sizeCut H.u) := by ring
    rw [e]
    refine (mul_le_mul_of_nonneg_right h5 (Real.exp_pos _).le).trans_eq ?_
    rw [← Real.exp_add]
    ring_nf
  -- the labels
  obtain ⟨e, he⟩ : ∃ e : Fin (D.buf H S).card ≃ {i // i ∈ D.buf H S},
      e = (D.buf H S).equivFin.symm := ⟨_, rfl⟩
  have hlabel : ∀ i ∈ D.buf H S, ∃ j : Fin (D.buf H S).card,
      (((D.buf H S).equivFin.symm j : {i // i ∈ D.buf H S}) : Fin D.nb) = i := fun i hi =>
    ⟨(D.buf H S).equivFin ⟨i, hi⟩, by rw [Equiv.symm_apply_apply]⟩
  have hinj : Function.Injective fun j : Fin (D.buf H S).card => ((e j : {i // i ∈ D.buf H S}) :
      Fin D.nb) := Subtype.val_injective.comp e.injective
  have hsumfin : ∀ f : Fin D.nb → ℝ, ∑ j : Fin (D.buf H S).card, f (e j) =
      ∑ i ∈ D.buf H S, f i := fun f => by
    rw [e.sum_comp fun i : {i // i ∈ D.buf H S} => f i]
    exact Finset.sum_coe_sort _ _
  have hPe : ∀ i, ∑ a ∈ S, pointDiag Finset.univ (D.site H ω) (D.bx.sum (D.dg H ω a))
      (D.site H ω i) = D.bx.sum (fun x => ∑ a ∈ S, D.dg H ω a x) i := fun i => by
    simp only [(boxes_point hB hsite).2]
    unfold BoxFam.sum
    exact Finset.sum_comm
  -- the number of the moved labels
  have hmoved : ((Finset.univ.filter fun j : Fin (D.buf H S).card =>
      D.site H ω (e j) ≠ D.nom (e j)).card : ℝ) ≤ S.card * H.u ^ 7 := by
    have h1 : (Finset.univ.filter fun j : Fin (D.buf H S).card =>
        D.site H ω (e j) ≠ D.nom (e j)).card ≤ N.card * ⌈H.u ^ 2⌉₊ := by
      refine le_trans (Finset.card_le_card_of_injOn
        (fun j => ((e j : {i // i ∈ D.buf H S}) : Fin D.nb)) (fun j hj => ?_) hinj.injOn)
        (Finset.card_biUnion_le_card_mul N
          (fun b => (D.bx.over F {b}).filter fun i => D.site H ω i ≠ D.nom i) _
          fun b _ => (hS.out.moved ω hω b).le)
      obtain ⟨b, hb, hsub⟩ := hinN _ (e j).property
      refine Finset.mem_biUnion.2 ⟨b, hb, Finset.mem_filter.2 ⟨?_, (Finset.mem_filter.1 hj).2⟩⟩
      unfold BoxFam.over
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, b, Finset.mem_singleton_self _, hsub⟩
    refine (Nat.cast_le.2 h1).trans ?_
    rw [Nat.cast_mul]
    have h2 : (⌈H.u ^ 2⌉₊ : ℝ) ≤ 2 * H.u ^ 2 := by
      linarith [Nat.ceil_lt_add_one (sq_nonneg H.u), one_le_pow₀ hu1 (n := 2)]
    refine (mul_le_mul hNcard h2 (Nat.cast_nonneg _) (by positivity)).trans ?_
    have h3 : 18 * H.u ^ 6 ≤ H.u ^ 7 := by
      rw [pow_succ' H.u 6]
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have e2 : (S.card : ℝ) * (9 * H.u ^ 4) * (2 * H.u ^ 2) = S.card * (18 * H.u ^ 6) := by ring
    rw [e2]
    exact mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg _)
  -- the weights in the fine case
  have htop : H.h < Real.exp (-sizeCut H.u) → ∀ i,
      centerWeight D.bx (varCost H.u) (fun x => ∑ a ∈ S, D.dg H ω a x) i ≤
        5 * H.u ^ 2 * Real.exp (-listCost H.u) := fun hf i => by
    have h1 := (centerWeight_sum (J₀ := varCost H.u) hB
      (fun x => ∑ a ∈ S, D.dg H ω a x) ∅).2 (H.u ^ (3 : ℝ)) hh0 (by linarith)
      (Real.rpow_nonneg hu0.le _) hlocal hf i
    have h2 : √(H.u ^ (3 : ℝ)) ≤ H.u ^ 2 := by
      refine Real.sqrt_le_iff.2 ⟨sq_nonneg _, ?_⟩
      rw [← pow_mul, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      exact pow_le_pow_right₀ hu1 (by norm_num)
    have h3 : Real.exp (-(varCost H.u / 2)) ≤ Real.exp (-listCost H.u) :=
      Real.exp_le_exp.2 (by rw [hvar]; linarith)
    have h4 : Real.exp (-listCost H.u) ≤ H.u ^ 2 * Real.exp (-listCost H.u) :=
      le_mul_of_one_le_left (Real.exp_pos _).le (one_le_pow₀ hu1)
    have h5 := mul_le_mul_of_nonneg_right h2 (Real.exp_pos (-listCost H.u)).le
    linarith
  refine
    { inj := (boxes_point hB hsite).1.comp (he ▸ hinj)
      mem := fun j => ?_
      dense := fun a haS z hz x hx => ?_
      supp := fun x hx => ?_
      moved := by rw [he] at hmoved; exact hmoved
      near := fun j => ?_
      literal := fun hlit => ?_
      sep := fun hf i j hij => ?_
      dom := fun j => ?_
      floor := fun j => ?_
      top := fun hf j => ?_
      sum := ?_
      sum_moved := ?_
      count := ?_ }
  · -- the site of a label is near the component
    obtain ⟨a, haS, b, hab, hsub⟩ := (hbuf _).1 ((D.buf H S).equivFin.symm j).property
    obtain ⟨s, hs, t, ht, hst⟩ := pathSites_attain D a b (hne a) (hne b)
    refine ⟨a, haS, s, hs, ?_⟩
    have h1 : H.h * (torusDist (D.site H ω ((D.buf H S).equivFin.symm j)) t : ℝ) ≤
        2 * H.u ^ Cw :=
      pathSites_diam hh0.le (F.corner b) _ t (hS.tiles.1.side b).1.2.2 (hS.tiles.1.side b).2.2.2
        ((hS.tiles.2 b _).1 (hsub (hsite _))) ((hS.tiles.2 b t).1 ht)
    have h2 : H.h * (torusDist t s : ℝ) = D.W.supDist a b := by
      rw [show torusDist t s = torusDist s t from
        Anderson2D.Return.transferSquares_torusDist_comm t s, ← hh, hst]
    have h3 := pathSites_tri hh0.le (D.site H ω ((D.buf H S).equivFin.symm j)) t s
    change H.h * (torusDist (D.site H ω ((D.buf H S).equivFin.symm j)) s : ℝ) ≤
      H.u ^ 2 + 2 * H.u ^ κ
    linarith
  · -- every site near the component has a label near it
    obtain ⟨i, hi, hnear⟩ := hS.out.near x
    have h1 := hnear _ (hsite i)
    have h2 : H.h * (torusDist x (D.site H ω i) : ℝ) ≤ 5 * (H.u ^ 10)⁻¹ := by linarith
    have hibuf : i ∈ D.buf H S := by
      obtain ⟨b, hb⟩ := hB.tile i
      have hsub : D.bx.box i ⊆ D.reg b := fun y hy => (hS.tiles.2 b y).2 (hb hy)
      refine (hbuf i).2 ⟨a, haS, b, ?_, hsub⟩
      have h3 := (hsup a b z hz _ (hsub (hsite i))).1
      have h4 := pathSites_tri hh0.le z x (D.site H ω i)
      have h5 : H.h * (torusDist z x : ℝ) ≤ H.u ^ 2 := by
        rw [show torusDist z x = torusDist x z from
          Anderson2D.Return.transferSquares_torusDist_comm z x]
        exact hx
      linarith
    obtain ⟨j, hj⟩ := hlabel i hibuf
    refine ⟨j, ?_⟩
    change D.site H ω ((D.buf H S).equivFin.symm j) ∈ 𝒞 H l ∧
      H.h * (torusDist x (D.site H ω ((D.buf H S).equivFin.symm j)) : ℝ) ≤ 5 * (H.u ^ 10)⁻¹
    rw [hj]
    exact ⟨(hS.fam i hi).2 _, h2⟩
  · -- the moved diagonal is supported on the sites
    obtain ⟨a, haS, hax⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
    change pointDiag Finset.univ (D.site H ω) (D.bx.sum (D.dg H ω a)) x ≠ 0 at hax
    unfold pointDiag at hax
    obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hax
    have hix : D.site H ω i = x := by
      by_contra h
      exact hi (ite_eq_right h)
    rw [ite_eq_left hix] at hi
    obtain ⟨y, hy, hdy⟩ := Finset.exists_ne_zero_of_sum_ne_zero hi
    have hya : y ∈ D.reg a := by
      by_contra h
      refine hdy ?_
      unfold PathSel.dg
      exact ite_eq_right fun h' => h h'.2
    have hsub : D.bx.box i ⊆ D.reg a := by
      obtain ⟨b, hb⟩ := hB.tile i
      have e1 : a = b := by
        by_contra h
        exact Finset.disjoint_left.1 (hS.tiles.1.disjoint a b h) ((hS.tiles.2 a y).1 hya) (hb hy)
      exact fun z hz => (hS.tiles.2 a z).2 (e1 ▸ hb hz)
    have hibuf : i ∈ D.buf H S := (hbuf i).2
      ⟨a, haS, a, by rw [hdist.self]; positivity, hsub⟩
    obtain ⟨j, hj⟩ := hlabel i hibuf
    refine ⟨j, ?_⟩
    change D.site H ω ((D.buf H S).equivFin.symm j) = x
    rw [hj, hix]
  · -- a moved site stays in the box of its nominal site
    change H.h * (torusDist (D.site H ω ((D.buf H S).equivFin.symm j))
      (D.nom ((D.buf H S).equivFin.symm j)) : ℝ) ≤ 4 * Real.exp (-listCost H.u)
    generalize (((D.buf H S).equivFin.symm j : {i // i ∈ D.buf H S}) : Fin D.nb) = i
    have hpos := Real.exp_pos (-listCost H.u)
    rcases lt_or_ge H.h (Real.exp (-sizeCut H.u)) with hf | hf
    · obtain ⟨⟨m, hm, -, hhm⟩, -⟩ := hB.fine hf
      have h1 := pathSites_diam hh0.le (D.bx.corner i) _ _
        ((mul_le_mul_of_nonneg_left (Nat.cast_le.2 (hm i).1) hh0.le).trans hhm)
        ((mul_le_mul_of_nonneg_left (Nat.cast_le.2 (hm i).2) hh0.le).trans hhm)
        (hsite i) (hS.out.nom_mem i)
      linarith
    · have h0 : torusDist (D.nom i) (D.nom i) = 0 := Anderson2D.torusDist_self _
      rw [hS.out.literal hf ω, h0, Nat.cast_zero, mul_zero]
      positivity
  · -- the literal case
    funext j
    change D.site H ω ((D.buf H S).equivFin.symm j) = D.nom ((D.buf H S).equivFin.symm j)
    rw [hS.out.literal hlit ω]
  · -- separation in the fine case
    have hij' : (((D.buf H S).equivFin.symm i : {i // i ∈ D.buf H S}) : Fin D.nb) ≠
        ((D.buf H S).equivFin.symm j : {i // i ∈ D.buf H S}) := fun h =>
      hij ((D.buf H S).equivFin.symm.injective (Subtype.ext h))
    change Real.exp (-listCost H.u) / 16 ≤
        H.h * torusDist (D.site H ω ((D.buf H S).equivFin.symm i))
          (D.site H ω ((D.buf H S).equivFin.symm j)) ∧
      Real.exp (-listCost H.u) / 16 ≤
        H.h * torusDist (D.nom ((D.buf H S).equivFin.symm i))
          (D.nom ((D.buf H S).equivFin.symm j))
    generalize (((D.buf H S).equivFin.symm i : {i // i ∈ D.buf H S}) : Fin D.nb) = i₁ at hij' ⊢
    generalize (((D.buf H S).equivFin.symm j : {i // i ∈ D.buf H S}) : Fin D.nb) = i₂ at hij' ⊢
    have hdis := Finset.disjoint_left.1 (hB.disjoint i₁ i₂ hij')
    constructor
    · by_contra h
      exact hdis (((hS.out.middle hf i₁ (D.site H ω i₂)).2 ω) (not_le.1 h).le) (hsite i₂)
    · by_contra h
      exact hdis ((hS.out.middle hf i₁ (D.nom i₂)).1 (not_le.1 h).le) (hS.out.nom_mem i₂)
  · -- the weights dominate the diagonal
    change 2 * |∑ a ∈ S, pointDiag Finset.univ (D.site H ω) (D.bx.sum (D.dg H ω a))
        (D.site H ω ((D.buf H S).equivFin.symm j))| <
      centerWeight D.bx (varCost H.u) (fun x => ∑ a ∈ S, D.dg H ω a x)
        ((D.buf H S).equivFin.symm j)
    rw [hPe]
    unfold centerWeight
    linarith [Real.exp_pos (-(varCost H.u / 2))]
  · -- the floor
    exact (centerWeight_low D.bx (by rw [hvar]; positivity) _ _).1
  · -- the largest weight
    refine (htop hf _).trans (mul_le_mul_of_nonneg_right h5κ (Real.exp_pos _).le)
  · -- the sum of the weights
    change ∑ j : Fin (D.buf H S).card, centerWeight D.bx (varCost H.u)
        (fun x => ∑ a ∈ S, D.dg H ω a x) ((D.buf H S).equivFin.symm j) ≤ H.u ^ (11 / 10 : ℝ)
    rw [← he, hsumfin]
    refine (centerWeight_sum (J₀ := varCost H.u) hB _ _).1.trans ?_
    have h1 : ∑ x, |∑ a ∈ S, D.dg H ω a x| ≤ H.u ^ (1029 / 1000 : ℝ) := by
      refine hmass.trans ((mul_le_mul_of_nonneg_left hch (Real.rpow_nonneg hu0.le _)).trans_eq ?_)
      rw [← Real.rpow_add hu0]
      norm_num
    have h2 : ((D.buf H S).card : ℝ) * Real.exp (-(varCost H.u / 2)) ≤ 1 := by
      refine (mul_le_mul_of_nonneg_right hbufcard (Real.exp_pos _).le).trans ?_
      rw [← Real.exp_add]
      refine Real.exp_le_one_iff.2 ?_
      rw [hsize, hvar]
      linarith
    have h3 : 1 ≤ H.u ^ (1029 / 1000 : ℝ) := Real.one_le_rpow hu1 (by norm_num)
    have h4 : H.u ^ (11 / 10 : ℝ) = H.u ^ (71 / 1000 : ℝ) * H.u ^ (1029 / 1000 : ℝ) := by
      rw [← Real.rpow_add hu0]
      norm_num
    have h5 := mul_le_mul_of_nonneg_right g071 (show 0 ≤ H.u ^ (1029 / 1000 : ℝ) by linarith)
    rw [h4]
    linarith
  · -- the weights of the moved boxes
    change ∑ j : Fin (D.buf H S).card with D.site H ω ((D.buf H S).equivFin.symm j) ≠
          D.nom ((D.buf H S).equivFin.symm j),
        centerWeight D.bx (varCost H.u) (fun x => ∑ a ∈ S, D.dg H ω a x)
          ((D.buf H S).equivFin.symm j) ≤ Real.exp (-(listCost H.u / 2))
    rw [← he]
    rcases lt_or_ge H.h (Real.exp (-sizeCut H.u)) with hf | hf
    · refine (Finset.sum_le_card_nsmul _ _ _ fun j _ => htop hf (e j)).trans ?_
      rw [nsmul_eq_mul]
      have h1 : ((Finset.univ.filter fun j : Fin (D.buf H S).card =>
          D.site H ω (e j) ≠ D.nom (e j)).card : ℝ) ≤ H.u ^ 8 := by
        refine hmoved.trans ?_
        rw [pow_succ' H.u 7]
        exact mul_le_mul_of_nonneg_right hcard (by positivity)
      have h2 : 5 * H.u ^ 10 ≤ Real.exp (listCost H.u / 2) := by
        have e11 : H.u ^ 11 = Real.exp (11 * Real.log H.u) := by
          rw [show (11 : ℝ) = ((11 : ℕ) : ℝ) by norm_num, Real.exp_natCast_mul, Real.exp_log hu0]
        calc 5 * H.u ^ 10 ≤ H.u * H.u ^ 10 :=
              mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          _ = H.u ^ 11 := by rw [← pow_succ']
          _ ≤ _ := e11 ▸ Real.exp_le_exp.2 (by linarith)
      refine (mul_le_mul_of_nonneg_right h1 (by positivity)).trans ?_
      have e3 : H.u ^ 8 * (5 * H.u ^ 2 * Real.exp (-listCost H.u)) =
          5 * H.u ^ 10 * Real.exp (-listCost H.u) := by ring
      rw [e3]
      refine (mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le).trans_eq ?_
      rw [← Real.exp_add]
      ring_nf
    · have h0 : (Finset.univ.filter fun j : Fin (D.buf H S).card =>
          D.site H ω (e j) ≠ D.nom (e j)) = ∅ :=
        Finset.filter_eq_empty_iff.2 fun j _ h => h (by rw [hS.out.literal hf ω])
      rw [h0, Finset.sum_empty]
      positivity
  · -- the number of the labels
    change ((D.buf H S).card : ℝ) ≤ Real.exp (κ * (sizeCut H.u + Real.log H.u))
    refine hbufcard.trans (Real.exp_le_exp.2 ?_)
    have h1 : 0 ≤ sizeCut H.u := by rw [hsize]; positivity
    exact mul_le_mul (by linarith) (le_add_of_nonneg_right hl0) h1 (by linarith)

/-- The field at `i` that the tests of a path read is the standardized native field of §36.1
[inw:30.1]. -/
theorem path_std {l l' n : ℕ} [NeZero l] [NeZero l'] {Ωs : Fin (n + 1) → Type}
    [∀ k, MeasurableSpace (Ωs k)] (D : PathSel l l' n Ωs) [NeZero D.W.q] (H : HostPar)
    (dm : ℕ → ℕ)
    (V : ∀ s : ListIx l, GridSpace (Site l) n Ωs → Matrix (Fin s.1) (Fin (dm s.1)) ℝ)
    (ω : GridSpace (Site l) n Ωs) :
    (D.path H dm V).std H ω = stdNative D.g H.u H.h D.n₀ (D.nd 1) ω := by
  funext x
  simp only [AsmPath.std, stdNative, lateM, PathSel.path]

/-- **The field `centers` of `AsmPath.Ok`** from the record of the sites at the power `A₀ + 6`. -/
theorem path_centers {Cd Cw κ cst : ℝ} (hκ : 150 ≤ κ ∧ Cd + 2 ≤ κ ∧ Cw + 2 ≤ κ) (hCd : 0 ≤ Cd)
    (hcs : 0 < cst ∧ cst ≤ 1) (c : SelConst) (hc : c.Cd = Cd) (hA : 1 ≤ c.A) (ha : 0 < c.acap) :
    ∃ u₀ : ℝ, 2 ≤ u₀ ∧
    ∀ (l l' n : ℕ) [NeZero l] [NeZero l'] (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (D : PathSel l l' n Ωs) [NeZero D.W.q] (H : HostPar) (K : StageConst) (A₀ : ℝ) (𝒞 : SiteFam)
      (F : BoxFam l (TileIndex D.W.q D.W.q))
      (lab : Finset (Fin D.nb)) (E : Set (Site l → ℝ)) (dm : ℕ → ℕ)
      (V : ∀ s : ListIx l, GridSpace (Site l) n Ωs → Matrix (Fin s.1) (Fin (dm s.1)) ℝ),
      u₀ ≤ H.u → H.T = cst * H.u → D.SelOk H c →
      D.SiteOk H (A₀ + 6) Cw 𝒞 (K.rule.bad H D.τ l) F lab E →
      ∃ St, (D.path H dm V).Centers K H A₀ κ 𝒞 St := by
  obtain ⟨u₀, h2, H₁⟩ := path_good hκ hCd hcs c hc hA ha
  obtain ⟨u₁, -, H₂⟩ := resid_split (Cd := Cd) (Cw := Cw) (κ := 65) le_rfl c hc
  refine ⟨max u₀ u₁, h2.trans (le_max_left _ _), ?_⟩
  intro l l' n _ _ Ωs _ D _ H K A₀ 𝒞 F lab E dm V hu hT hD hS
  obtain ⟨hu, hu'⟩ := max_le_iff.1 hu
  have hgood := H₁ l l' n Ωs D H (A₀ + 6) 𝒞 _ F lab E dm V hu hT hD hS
  refine ⟨(stdNative D.g H.u H.h D.n₀ (D.nd 1) ⁻¹' E)ᶜ, fun S j => ⟨?_, ?_⟩, hS.out.bad_meas.compl,
    ?_, fun ω hω S h1 h3 h4 => hgood ω hω S h1 h3 h4, fun hf ω hω S _ _ _ j => ?_⟩
  · exact hS.out.site_meas _
  · have hm : ∀ a, Measurable[gridPast (D.nd 0)] fun ω => D.dg H ω a :=
      (H₂ l l' n Ωs D H (A₀ + 6) 𝒞 _ F lab E hu' hD hS).1.2.1
    have hs : ∀ x, Measurable[gridPast (D.nd 0)] fun ω => ∑ a ∈ S, D.dg H ω a x := fun x =>
      Finset.measurable_sum S fun a _ => (measurable_pi_apply x).comp (hm a)
    change Measurable[gridPast (D.nd 0)] fun ω => 2 * |∑ x ∈ _, ∑ a ∈ S, D.dg H ω a x| + _
    exact ((continuous_abs.measurable.comp
      (Finset.measurable_sum _ fun x _ => hs x)).const_mul 2).add_const _
  · rw [compl_compl]; exact hS.out.bad_prob
  · rw [path_std]
    exact hS.tests hf _ hω _

end AndersonEdge
