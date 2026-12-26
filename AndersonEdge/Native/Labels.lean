module

public import AndersonEdge.Leg.Cells
public import AndersonEdge.Native.Scale

/-!
# The labels and the cut points

§24.1 [sub:native-legs-1]: representatives at the spacing `e^{−BT}` with their number, and one set
of cut points for the partitions of all nodes of an interval.
-/

@[expose] public section

open Matrix
open Anderson2D Anderson2D.Flow Anderson2D.Probe Anderson2D.Spatial

noncomputable section

namespace AndersonEdge

/-- The clock is large under the ranges of §24.1 [sub:native-legs-1]: `1/ε ≤ T` for `ε ≤ 1/3`. -/
private lemma labels_clock {ε : ℝ} (hε : 0 < ε) (h3 : ε ≤ 1 / 3) {l : ℕ} {u h E T : ℝ}
    (hs : NatScale ε l u h E T) : 1 / ε ≤ T := by
  have h31 : 3 ≤ 1 / ε := by
    rw [le_div_iff₀ hε]
    linarith
  have hu3 : 3 ≤ u := h31.trans hs.large
  have hΛ : 1 ≤ Real.log u := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_d9]
  rw [div_le_iff₀ hε, mul_comm]
  exact hΛ.trans hs.log_small

/-- Two points of one cyclic arc of `len` sites are at cyclic distance less than `len`. -/
private lemma labels_arc_dist {l : ℕ} [NeZero l] {a s t : ZMod l} {len : ℕ} (hs : (s - a).val < len)
    (ht : (t - a).val < len) : cyclicDist s t + 1 ≤ len := by
  unfold cyclicDist
  rcases le_total (s - a).val (t - a).val with h | h
  · have h1 := ZMod.val_sub h
    rw [sub_sub_sub_cancel_right] at h1
    omega
  · have h1 := ZMod.val_sub h
    rw [sub_sub_sub_cancel_right] at h1
    omega

/-- Two sites of one cell are at distance at most `n`, the partitions of §22.1 [sub:restart-1]. -/
private lemma labels_cell_dist {l : ℕ} [NeZero l] {cg : CellGrid l} {o : Site l → Site l} {n : ℝ}
    (hs : CellSampling cg o n) {x y : Site l} (hxy : cg.cell x = cg.cell y) :
    (torusDist x y : ℝ) ≤ n := by
  have hn : 0 < n := by linarith [hs.side.1]
  have ep : (1 + 1 / n) * n = n + 1 := by
    rw [add_mul, one_mul, one_div_mul_cancel hn.ne']
  obtain ⟨e1, e2⟩ := Prod.ext_iff.1 hxy
  obtain ⟨a₁, m₁, -, -, hm1, -, hup1⟩ := hs.cells.1 (cg.cx x.1)
  obtain ⟨a₂, m₂, -, -, hm2, -, hup2⟩ := hs.cells.2 (cg.cy x.2)
  rw [ep] at hup1 hup2
  have d1 := labels_arc_dist ((hm1 x.1).1 rfl) ((hm1 y.1).1 e1.symm)
  have d2 := labels_arc_dist ((hm2 x.2).1 rfl) ((hm2 y.2).1 e2.symm)
  have d1' : (cyclicDist x.1 y.1 : ℝ) + 1 ≤ m₁ := by exact_mod_cast d1
  have d2' : (cyclicDist x.2 y.2 : ℝ) + 1 ≤ m₂ := by exact_mod_cast d2
  unfold torusDist
  rw [Nat.cast_max]
  exact max_le (by linarith) (by linarith)

/-- A partition of the circle of `L` sites into arcs of at least `c` sites has at most `L/c`
arcs. -/
private lemma labels_arc_count {l k : ℕ} [NeZero l] {cz : ZMod l → Fin k} {κm κp ℓ c : ℝ}
    (hc : ArcComparable cz κm κp ℓ) (h1 : c ≤ κm * ℓ) (h2 : c ≤ l) : (k : ℝ) * c ≤ l := by
  have key : ∀ i : Fin k, c ≤ ((Finset.univ.filter fun t => cz t = i).card : ℝ) := fun i => by
    obtain ⟨a, len, -, hlen, hmem, hlow, -⟩ := hc i
    have hsub : (Finset.range len).image (fun j : ℕ => a + (j : ZMod l)) ⊆
        Finset.univ.filter fun t => cz t = i := by
      intro t ht
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 ht
      rw [Finset.mem_range] at hj
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, (hmem _).2 ?_⟩
      rwa [add_sub_cancel_left, ZMod.val_natCast_of_lt (hj.trans_le hlen)]
    have hinj : Set.InjOn (fun j : ℕ => a + (j : ZMod l)) (Finset.range len) := by
      intro p hp q hq hpq
      rw [Finset.coe_range, Set.mem_Iio] at hp hq
      have := congrArg ZMod.val (add_left_cancel hpq)
      rwa [ZMod.val_natCast_of_lt (hp.trans_le hlen),
        ZMod.val_natCast_of_lt (hq.trans_le hlen)] at this
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_image_of_injOn hinj, Finset.card_range] at hcard
    have hcl : c ≤ len := by
      rcases hlow with h | h
      · exact h1.trans h
      · rwa [h]
    exact hcl.trans (by exact_mod_cast hcard)
  have htot : ∑ i : Fin k, (Finset.univ.filter fun t => cz t = i).card = l := by
    rw [← Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _), Finset.card_univ,
      ZMod.card]
  calc (k : ℝ) * c = ∑ _i : Fin k, c := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ ≤ ∑ i : Fin k, ((Finset.univ.filter fun t => cz t = i).card : ℝ) :=
        Finset.sum_le_sum fun i _ => key i
    _ = l := by exact_mod_cast htot

/-- The number of representatives of a partition with real side `n ≥ 2`, §22.1 [sub:restart-1], is
at most `(2L/n)²`. -/
private lemma labels_image_card {l : ℕ} [NeZero l] {cg : CellGrid l} {o : Site l → Site l} {n : ℝ}
    (hs : CellSampling cg o n) (hn : 2 ≤ n) :
    ((Finset.univ.image o).card : ℝ) ≤ (2 * l / n) ^ 2 := by
  have hn0 : 0 < n := by linarith
  have em : (1 - 1 / n) * n = n - 1 := by
    rw [sub_mul, one_mul, one_div_mul_cancel hn0.ne']
  have hcl : n / 2 ≤ (l : ℝ) := by linarith [hs.side.2]
  have hcm : n / 2 ≤ (1 - 1 / n) * n := by
    rw [em]
    linarith
  have hk : ∀ k : ℕ, (k : ℝ) * (n / 2) ≤ l → (k : ℝ) ≤ 2 * l / n := fun k h => by
    rw [le_div_iff₀ hn0]
    linarith
  have h1 := hk _ (labels_arc_count hs.cells.1 hcm hcl)
  have h2 := hk _ (labels_arc_count hs.cells.2 hcm hcl)
  have hcard : (Finset.univ.image o).card ≤
      (Finset.univ : Finset (Fin cg.k₁ × Fin cg.k₂)).card := by
    refine Finset.card_le_card_of_injOn cg.cell (fun _ _ => Finset.mem_univ _) ?_
    intro a ha b hb hab
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 ha
    obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 hb
    rw [hs.rep_mem, hs.rep_mem] at hab
    exact hs.rep_const x y hab
  rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at hcard
  calc ((Finset.univ.image o).card : ℝ) ≤ (cg.k₁ : ℝ) * cg.k₂ := by exact_mod_cast hcard
    _ ≤ (2 * l / n) * (2 * l / n) :=
        mul_le_mul h1 h2 (Nat.cast_nonneg _) (by positivity)
    _ = (2 * l / n) ^ 2 := by ring

/-- When all sites are labels, `h > δ²`, their number is at most `e^{(4B+12)T}`,
§24.1 [sub:native-legs-1]. -/
theorem natLabels_all {l : ℕ} [NeZero l] {B T h : ℝ} (hh : 0 < h)
    (hs : h * l ≤ Real.exp (6 * T)) (hB : labSpace B T ^ 2 < h) :
    (Fintype.card (Site l) : ℝ) ≤ Real.exp ((4 * B + 12) * T) := by
  have hl : (l : ℝ) ≤ Real.exp (6 * T + 2 * B * T) := by
    have e : labSpace B T ^ 2 = Real.exp (-(2 * B * T)) := by
      rw [labSpace, ← Real.exp_natCast_mul]
      push_cast
      ring_nf
    rw [e] at hB
    have h1 := (mul_le_mul_of_nonneg_right hB.le (Nat.cast_nonneg (α := ℝ) l)).trans hs
    rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _), ← Real.exp_add] at h1
    rwa [add_comm (6 * T)]
  have hc : (Fintype.card (Site l) : ℝ) = (l : ℝ) ^ 2 := by
    rw [Fintype.card_prod, ZMod.card, Nat.cast_mul, sq]
  rw [hc]
  refine (pow_le_pow_left₀ (Nat.cast_nonneg _) hl 2).trans_eq ?_
  rw [← Real.exp_natCast_mul]
  push_cast
  ring_nf

/-- The labels of §24.1 [sub:native-legs-1] exist at every spacing `δ = e^{−BT}`, `B ≥ 1`: at most
`e^{(4B+12)T}` labels, and at most `e^{(2B+13)T}` when representatives are used. -/
theorem natLabels_exist (B : ℝ) (hB : 1 ≤ B) : ∃ ε : ℝ, 0 < ε ∧
    ∀ (l : ℕ) [NeZero l] (u h E T : ℝ), NatScale ε l u h E T →
    ∃ o : Site l → Site l, LabelMap h (labSpace B T) o ∧
      ((Finset.univ.image o).card : ℝ) ≤ Real.exp ((4 * B + 12) * T) ∧
      (h ≤ labSpace B T ^ 2 →
        ((Finset.univ.image o).card : ℝ) ≤ Real.exp ((2 * B + 13) * T)) := by
  refine ⟨1 / 3, by norm_num, ?_⟩
  intro l _ u h E T hs
  have hT3 : 3 ≤ T := by
    have := labels_clock (by norm_num) le_rfl hs
    norm_num at this
    exact this
  have hh0 : 0 < h := hs.base.mesh.1
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = labSpace B T := ⟨_, rfl⟩
  rw [← hδ]
  have hδ0 : 0 < δ := hδ ▸ Real.exp_pos _
  by_cases hcase : h ≤ δ ^ 2
  swap
  · have hlt : δ ^ 2 < h := not_le.1 hcase
    refine ⟨id, ⟨fun _ => rfl, fun h' => absurd h' hcase⟩, ?_, fun h' => absurd h' hcase⟩
    rw [Finset.image_id, Finset.card_univ]
    exact natLabels_all hh0 hs.side.2 (hδ ▸ hlt)
  have hBT : T ≤ B * T := le_mul_of_one_le_left (by linarith) hB
  have hinv : δ⁻¹ = Real.exp (B * T) := by
    rw [hδ, labSpace, Real.exp_neg, inv_inv]
  have hδ1 : δ ≤ 1 := by
    rw [hδ, labSpace, Real.exp_le_one_iff]
    linarith
  have hS1 : 1 ≤ h * l := (Real.one_le_exp (by linarith)).trans hs.side.1
  have hlow : δ⁻¹ ≤ δ / h := by
    rw [le_div_iff₀ hh0, inv_mul_le_iff₀ hδ0, ← sq]
    exact hcase
  have h3 : 3 ≤ δ⁻¹ := by
    rw [hinv]
    linarith [Real.add_one_le_exp (B * T)]
  have h1 : 1 ≤ δ / h := by linarith
  have h2 : δ / h ≤ l := by
    rw [div_le_iff₀ hh0, mul_comm]
    exact hδ1.trans hS1
  obtain ⟨n, cg, o, hn1, hn2, hsm⟩ := sampling_exists l h1 h2
  have hn3 : 3 ≤ n := by linarith
  have hn0 : 0 < n := by linarith
  have hcard : ((Finset.univ.image o).card : ℝ) ≤ Real.exp ((2 * B + 13) * T) := by
    refine (labels_image_card hsm (by linarith)).trans ?_
    have hr : 2 * (l : ℝ) / n ≤ 2 * Real.exp (6 * T) * Real.exp (B * T) := by
      have hnh : δ ≤ n * h := (div_le_iff₀ hh0).1 hn1
      rw [← hinv, ← div_eq_mul_inv, div_le_div_iff₀ hn0 hδ0]
      have a1 := mul_le_mul_of_nonneg_left hnh (Nat.cast_nonneg (α := ℝ) l)
      have a2 := mul_le_mul_of_nonneg_right hs.side.2 hn0.le
      linarith
    refine (pow_le_pow_left₀ (by positivity) hr 2).trans ?_
    have h4 : 4 ≤ Real.exp T := by linarith [Real.add_one_le_exp T]
    have e : (2 * Real.exp (6 * T) * Real.exp (B * T)) ^ 2 =
        4 * Real.exp ((2 * B + 12) * T) := by
      rw [mul_assoc, ← Real.exp_add, mul_pow, ← Real.exp_natCast_mul]
      norm_num
      ring_nf
    rw [e, show (2 * B + 13) * T = T + (2 * B + 12) * T by ring, Real.exp_add T]
    exact mul_le_mul_of_nonneg_right h4 (Real.exp_pos _).le
  refine ⟨o, ⟨fun h' => absurd hcase (not_le.2 h'), fun _ x => ?_⟩, ?_, fun _ => hcard⟩
  · have hd := labels_cell_dist hsm (hsm.rep_mem x).symm
    have hn4 : n * h ≤ 2 * δ := by
      have := mul_le_mul_of_nonneg_right hn2 hh0.le
      rwa [mul_assoc, div_mul_cancel₀ _ hh0.ne'] at this
    have := mul_le_mul_of_nonneg_left hd hh0.le
    linarith
  · refine hcard.trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right ?_ (by linarith)))
    linarith

/-- At most `e^{8T}` cut points serve all partitions of the physical times `s ∈ [r, T]`, that is of
the times `s + X`, `X = −2 log h`, in the clock (15.4) [eq:dictionary]. -/
theorem natCuts_exist : ∃ ε : ℝ, 0 < ε ∧ ∀ (l : ℕ) [NeZero l] (u h E T r : ℝ),
    NatScale ε l u h E T → 0 ≤ r → r ≤ T → ∃ cut : Finset ℕ, (cut.card : ℝ) ≤ Real.exp (8 * T) ∧
      ∀ s, r ≤ s → s ≤ T → ∃ G : Spatial.CellGrid l,
        G.Comparable (1 / 2) 2 (ellAt u (s - 2 * Real.log h)) ∧
        ∀ I, cellSet G I ∈ cutRects (l := l) cut := by
  obtain ⟨C, hC, H⟩ := cells_partitions
  obtain ⟨ε₁, h1, H1⟩ := natScale_sizes
  obtain ⟨ε, hε⟩ : ∃ ε, ε = min ε₁ (min (1 / 3) (1 / (2 * C))) := ⟨_, rfl⟩
  have hε0 : 0 < ε := hε ▸ lt_min h1 (lt_min (by norm_num) (by positivity))
  have hε1 : ε ≤ ε₁ := hε ▸ min_le_left _ _
  have hε3 : ε ≤ 1 / 3 := hε ▸ (min_le_right _ _).trans (min_le_left _ _)
  have hεC : ε ≤ 1 / (2 * C) := hε ▸ (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨ε, hε0, ?_⟩
  intro l _ u h E T r hs hr hrT
  have hTC : 2 * C ≤ T :=
    ((le_one_div hε0 (by positivity)).1 hεC).trans (labels_clock hε0 hε3 hs)
  have hT0 : 0 ≤ T := by linarith
  obtain ⟨-, -, -, hℓ1, hℓ0, -, -⟩ := H1 l u h E T r (hs.mono hε0 hε1 hT0) hr hrT
  have hu1 : 1 ≤ u := hs.base.size
  have hu0 : 0 < u := by linarith
  have hh0 : 0 < h := hs.base.mesh.1
  have eE : ∀ s, ellAt u (s - 2 * Real.log h) = u * Real.exp (s / 2) / h := fun s => by
    rw [ellAt, show (s - 2 * Real.log h) / 2 = s / 2 - Real.log h by ring, Real.exp_sub,
      Real.exp_log hh0, mul_div_assoc]
  have hmono : ∀ a b : ℝ, a ≤ b →
      ellAt u (a - 2 * Real.log h) ≤ ellAt u (b - 2 * Real.log h) := fun a b hab => by
    rw [eE, eE]
    gcongr
  obtain ⟨cut, hc, hG⟩ := H l _ _ hℓ0 (hmono r T hrT) hℓ1
  refine ⟨cut, hc.trans ?_, fun s hrs hsT => hG _ (hmono r s hrs) (hmono s T hsT)⟩
  have hratio : ellAt u (T - 2 * Real.log h) / ellAt u (r - 2 * Real.log h) =
      Real.exp ((T - r) / 2) := by
    rw [eE, eE, show (T - r) / 2 = T / 2 - r / 2 by ring, Real.exp_sub]
    field_simp
  have hquot : (l : ℝ) / ellAt u (r - 2 * Real.log h) ≤ Real.exp (6 * T) := by
    have b1 : 1 ≤ u * Real.exp (r / 2) :=
      one_le_mul_of_one_le_of_one_le hu1 (Real.one_le_exp (by linarith))
    rw [eE, div_div_eq_mul_div, mul_comm (l : ℝ) h]
    exact (div_le_self (mul_nonneg hh0.le (Nat.cast_nonneg _)) b1).trans hs.side.2
  have hquot0 : 0 ≤ (l : ℝ) / ellAt u (r - 2 * Real.log h) :=
    div_nonneg (Nat.cast_nonneg _) (by linarith)
  rw [hratio, Real.log_exp]
  have f1 : 1 + (T - r) / 2 ≤ Real.exp (T / 2) := by
    linarith [Real.add_one_le_exp (T / 2)]
  have f2 : 1 + (l : ℝ) / ellAt u (r - 2 * Real.log h) ≤ 2 * Real.exp (6 * T) := by
    linarith [Real.one_le_exp (show 0 ≤ 6 * T by linarith)]
  have f3 : 2 * C ≤ Real.exp (3 * T / 2) := by
    linarith [Real.add_one_le_exp (3 * T / 2)]
  calc C * (1 + (T - r) / 2) * (1 + (l : ℝ) / ellAt u (r - 2 * Real.log h))
      ≤ C * Real.exp (T / 2) * (2 * Real.exp (6 * T)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left f1 hC.le) f2 (by linarith)
          (mul_nonneg hC.le (Real.exp_pos _).le)
    _ = 2 * C * (Real.exp (T / 2) * Real.exp (6 * T)) := by ring
    _ ≤ Real.exp (3 * T / 2) * (Real.exp (T / 2) * Real.exp (6 * T)) :=
        mul_le_mul_of_nonneg_right f3 (by positivity)
    _ = Real.exp (8 * T) := by
        rw [← Real.exp_add, ← Real.exp_add]
        ring_nf

end AndersonEdge
