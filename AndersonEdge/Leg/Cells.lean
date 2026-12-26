module

public import Anderson2D.Flow.HighImprove
public import AndersonEdge.Leg.Record

/-!
# Partitions, rectangles and squares: existence and counts

§15.2 [sub:continuation-2] and §15.3 [sub:continuation-3]: the product partitions at all scales
between `ℓ_i` and `ℓ_T`, the family of rectangles with corners among their boundaries, the total
mass and the dyadic squares, with counts by `L/ℓ_i` and not by the number of sites.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Probe Anderson2D.Warm

noncomputable section

namespace AndersonEdge

/-- The largest power of two below `x ≥ 1` lies in `[x/2, x]`. -/
private theorem cells_dyadic {x : ℝ} (hx : 1 ≤ x) :
    1 ≤ 2 ^ Nat.log 2 ⌊x⌋₊ ∧ ((2 ^ Nat.log 2 ⌊x⌋₊ : ℕ) : ℝ) ≤ x ∧
      x ≤ 2 * ((2 ^ Nat.log 2 ⌊x⌋₊ : ℕ) : ℝ) := by
  have hn : ⌊x⌋₊ ≠ 0 := by
    have : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hx)
    omega
  have h1 := Nat.pow_log_le_self 2 hn
  have h2 : ⌊x⌋₊ + 1 ≤ 2 * 2 ^ Nat.log 2 ⌊x⌋₊ := by
    have := Nat.lt_pow_succ_log_self one_lt_two ⌊x⌋₊
    rw [Nat.succ_eq_add_one, pow_succ'] at this
    omega
  refine ⟨Nat.one_le_two_pow, ?_, ?_⟩
  · exact le_trans (by exact_mod_cast h1) (Nat.floor_le (by linarith))
  · exact le_trans (Nat.lt_floor_add_one x).le (by exact_mod_cast h2)

/-- A cyclic arc that does not pass `0` is an interval of representatives. -/
private theorem cells_sub_val_lt {l : ℕ} [NeZero l] (a t : ZMod l) (len : ℕ)
    (h : a.val + len ≤ l) : (t - a).val < len ↔ a.val ≤ t.val ∧ t.val < a.val + len := by
  constructor
  · intro ht
    have e : t.val = (t - a).val + a.val := by
      rw [← ZMod.val_add_of_lt (by omega), sub_add_cancel]
    omega
  · rintro ⟨h1, h2⟩
    rw [ZMod.val_sub h1]
    omega

/-- The arcs `[im, (i+1)m)` of `ℤ/L`, the last one ending at `L`, for `1 ≤ m ≤ L`: the arc `i`
ends at `(i+1)m` or at `L`, its length is in `[m, 2m)`, and it is the set of `t` of index `i`. -/
private theorem cells_arc {l m : ℕ} [NeZero l] (hm : 1 ≤ m) (hml : m ≤ l)
    (i : Fin (max (l / m) 1)) :
    i.val * m + highImprove_len l m i ≤ l ∧ m ≤ highImprove_len l m i ∧
      highImprove_len l m i < 2 * m ∧
      (i.val * m + highImprove_len l m i = l ∨
        i.val * m + highImprove_len l m i = (i.val + 1) * m) ∧
      ∀ t : ZMod l, highImprove_cz l m t = i ↔
        i.val * m ≤ t.val ∧ t.val < i.val * m + highImprove_len l m i := by
  obtain ⟨q, hq⟩ : ∃ q, l / m = q := ⟨_, rfl⟩
  have hm0 : 0 < m := hm
  have hq1 : 1 ≤ q := hq ▸ (Nat.le_div_iff_mul_le hm0).2 (by omega)
  have hqm : q * m ≤ l := hq ▸ Nat.div_mul_le_self l m
  have hlt : l < q * m + m := by
    have h1 := Nat.div_add_mod l m
    have h2 := Nat.mod_lt l hm0
    rw [hq, Nat.mul_comm] at h1
    omega
  have hmax : max (l / m) 1 = q := by omega
  have hi : i.val < q := lt_of_lt_of_eq i.isLt hmax
  have hmi : (i.val + 1) * m = i.val * m + m := by ring
  have hiq : (i.val + 1) * m ≤ q * m := Nat.mul_le_mul_right m hi
  have hcz : ∀ t : ZMod l, highImprove_cz l m t = i ↔ min (t.val / m) (q - 1) = i.val := by
    intro t
    have hv : (highImprove_cz l m t).val = min (t.val / m) (q - 1) := by
      change min (t.val / m) (max (l / m) 1 - 1) = _
      rw [hmax]
    rw [Fin.ext_iff, hv]
  have hlen' : ∀ n, highImprove_len l m n = if n = q - 1 then l - n * m else m := by
    intro n
    unfold highImprove_len
    rw [hmax]
  have hlen := hlen' i.val
  rw [hlen]
  by_cases hlast : i.val = q - 1
  · rw [ite_eq_left hlast]
    have hiq' : (i.val + 1) * m = q * m := by rw [show i.val + 1 = q by omega]
    refine ⟨by omega, by omega, by omega, Or.inl (by omega), fun t => ?_⟩
    have ht := ZMod.val_lt t
    have hd : i.val ≤ t.val / m ↔ i.val * m ≤ t.val := Nat.le_div_iff_mul_le hm0
    rw [hcz]
    omega
  · rw [ite_eq_right hlast]
    refine ⟨by omega, le_rfl, by omega, Or.inr hmi.symm, fun t => ?_⟩
    have hd : i.val ≤ t.val / m ↔ i.val * m ≤ t.val := Nat.le_div_iff_mul_le hm0
    have hd' : t.val / m < i.val + 1 ↔ t.val < (i.val + 1) * m := Nat.div_lt_iff_lt_mul hm0
    rw [hcz]
    omega

/-- The arcs of side `m ∈ [ℓ/2, ℓ]` are comparable to `ℓ` with the ratios `1/2` and `2`. -/
private theorem cells_comparable {l m : ℕ} [NeZero l] (hm : 1 ≤ m) (hml : m ≤ l) {ℓ : ℝ}
    (h1 : (m : ℝ) ≤ ℓ) (h2 : ℓ ≤ 2 * m) :
    Spatial.ArcComparable (highImprove_cz l m) (1 / 2) 2 ℓ := by
  intro i
  obtain ⟨hend, hlow, hup, -, hmem⟩ := cells_arc hm hml i
  have hval : ((i.val * m : ℕ) : ZMod l).val = i.val * m := by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  refine ⟨((i.val * m : ℕ) : ZMod l), highImprove_len l m i, by omega, by omega, fun t => ?_,
    Or.inl ?_, ?_⟩
  · rw [hmem, cells_sub_val_lt _ _ _ (by rw [hval]; exact hend), hval]
  · have : (m : ℝ) ≤ highImprove_len l m i := by exact_mod_cast hlow
    linarith
  · have : (highImprove_len l m i : ℝ) ≤ 2 * m := by exact_mod_cast hup.le
    linarith

/-- A cell of the product of the arcs of side `m` is a rectangle of the cut torus. -/
private theorem cells_cell_eq {l m : ℕ} [NeZero l] (hm : 1 ≤ m) (hml : m ≤ l)
    (I : Fin (max (l / m) 1) × Fin (max (l / m) 1)) :
    cellSet (⟨_, _, highImprove_cz l m, highImprove_cz l m⟩ : Spatial.CellGrid l) I =
      rectSet (I.1.val * m) (I.2.val * m) (highImprove_len l m I.1)
        (highImprove_len l m I.2) := by
  ext a
  simp only [cellSet, rectSet, Finset.mem_filter, Finset.mem_univ, true_and,
    Spatial.CellGrid.cell, Prod.ext_iff, (cells_arc hm hml I.1).2.2.2.2,
    (cells_arc hm hml I.2).2.2.2.2]
  tauto

/-- The rectangle `[x₀, x₁) × [y₀, y₁)` with end points in `cut` belongs to `cutRects cut`. -/
private theorem cells_mem_cutRects {l : ℕ} [NeZero l] {cut : Finset ℕ} {x₀ x₁ y₀ y₁ : ℕ}
    (h1 : x₀ ∈ cut) (h2 : x₁ ∈ cut) (h3 : y₀ ∈ cut) (h4 : y₁ ∈ cut) :
    rectSet (l := l) x₀ y₀ (x₁ - x₀) (y₁ - y₀) ∈ cutRects cut :=
  Finset.mem_image.2 ⟨((x₀, x₁), (y₀, y₁)), Finset.mem_product.2
    ⟨Finset.mem_product.2 ⟨h1, h2⟩, Finset.mem_product.2 ⟨h3, h4⟩⟩, rfl⟩

/-- §15.2 [sub:continuation-2]: at most `C(1 + log(ℓ₁/ℓ₀))(1 + L/ℓ₀)` cut points serve every scale
in `[ℓ₀, ℓ₁]`: there is a partition with sides in `[ℓ/2, 2ℓ]` whose cells are rectangles with
corners among them. -/
theorem cells_partitions : ∃ C : ℝ, 0 < C ∧ ∀ (l : ℕ) [NeZero l] (ℓ₀ ℓ₁ : ℝ), 1 ≤ ℓ₀ → ℓ₀ ≤ ℓ₁ →
    ℓ₁ ≤ l → ∃ cut : Finset ℕ,
      (cut.card : ℝ) ≤ C * (1 + Real.log (ℓ₁ / ℓ₀)) * (1 + l / ℓ₀) ∧
      ∀ ℓ, ℓ₀ ≤ ℓ → ℓ ≤ ℓ₁ → ∃ G : Spatial.CellGrid l, G.Comparable (1 / 2) 2 ℓ ∧
        ∀ I, cellSet G I ∈ cutRects (l := l) cut := by
  refine ⟨2, two_pos, fun l _ ℓ₀ ℓ₁ h0 h01 h1l => ?_⟩
  obtain ⟨m₀, hm₀⟩ : ∃ m₀, m₀ = 2 ^ Nat.log 2 ⌊ℓ₀⌋₊ := ⟨_, rfl⟩
  obtain ⟨hm₀1, -, hm₀lt⟩ := cells_dyadic h0
  rw [← hm₀] at hm₀1 hm₀lt
  obtain ⟨cut, hcut⟩ : ∃ cut : Finset ℕ,
      cut = insert l ((Finset.range (l / m₀ + 1)).image (· * m₀)) := ⟨_, rfl⟩
  have hmem : ∀ x, x ≤ l → m₀ ∣ x → x ∈ cut := by
    rintro x hx ⟨k, rfl⟩
    rw [hcut]
    refine Finset.mem_insert_of_mem
      (Finset.mem_image.2 ⟨k, Finset.mem_range.2 ?_, Nat.mul_comm _ _⟩)
    exact Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le hm₀1).2 (by rwa [Nat.mul_comm]))
  refine ⟨cut, ?_, fun ℓ hℓ0 hℓ1 => ?_⟩
  · have hcard : cut.card ≤ l / m₀ + 2 := by
      rw [hcut]
      refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
      exact Finset.card_image_le.trans (Finset.card_range _).le
    have hℓ₀ : 0 < ℓ₀ := by linarith
    have hm₀R : (0 : ℝ) < m₀ := by exact_mod_cast hm₀1
    have h2 : (l : ℝ) / m₀ ≤ 2 * (l / ℓ₀) := by
      rw [← mul_div_assoc, div_le_div_iff₀ hm₀R hℓ₀]
      have := mul_le_mul_of_nonneg_left hm₀lt (Nat.cast_nonneg (α := ℝ) l)
      linarith
    have h3 : ((l / m₀ : ℕ) : ℝ) ≤ l / m₀ := Nat.cast_div_le
    have hlog : 0 ≤ Real.log (ℓ₁ / ℓ₀) := Real.log_nonneg ((one_le_div hℓ₀).2 h01)
    calc (cut.card : ℝ) ≤ ((l / m₀ + 2 : ℕ) : ℝ) := by exact_mod_cast hcard
      _ ≤ 2 * (1 + l / ℓ₀) := by
        rw [Nat.cast_add, Nat.cast_ofNat]
        linarith
      _ ≤ 2 * (1 + Real.log (ℓ₁ / ℓ₀)) * (1 + l / ℓ₀) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  · obtain ⟨m, hm⟩ : ∃ m, m = 2 ^ Nat.log 2 ⌊ℓ⌋₊ := ⟨_, rfl⟩
    obtain ⟨hm1, hmℓ, hℓm⟩ := cells_dyadic (h0.trans hℓ0)
    rw [← hm] at hm1 hmℓ hℓm
    have hml : m ≤ l := by exact_mod_cast hmℓ.trans (hℓ1.trans h1l)
    have hdvd : m₀ ∣ m := by
      rw [hm₀, hm]
      exact Nat.pow_dvd_pow 2 (Nat.log_mono_right (Nat.floor_le_floor hℓ0))
    have harc := cells_comparable hm1 hml hmℓ hℓm
    refine ⟨⟨_, _, highImprove_cz l m, highImprove_cz l m⟩, ⟨harc, harc⟩, fun I => ?_⟩
    have key : ∀ i : Fin (max (l / m) 1),
        i.val * m ∈ cut ∧ i.val * m + highImprove_len l m i ∈ cut := by
      intro i
      obtain ⟨hend, -, -, hlast, -⟩ := cells_arc hm1 hml i
      refine ⟨hmem _ (by omega) (dvd_mul_of_dvd_right hdvd _), ?_⟩
      rcases hlast with h | h
      · rw [h, hcut]
        exact Finset.mem_insert_self _ _
      · rw [h]
        exact hmem _ (h ▸ hend) (dvd_mul_of_dvd_right hdvd _)
    have h := cells_mem_cutRects (l := l) (key I.1).1 (key I.1).2 (key I.2).1 (key I.2).2
    rwa [Nat.add_sub_cancel_left, Nat.add_sub_cancel_left, ← cells_cell_eq hm1 hml] at h

variable {l : ℕ} [NeZero l]

/-- An arc partition comparable to `ℓ` from below by `κ₋` has at most `1 + L/(κ₋ℓ)` arcs. -/
private theorem cells_arc_count {k : ℕ} {cz : ZMod l → Fin k} {κm κp ℓ : ℝ} (hκ : 0 < κm)
    (hℓ : 0 < ℓ) (h : Spatial.ArcComparable cz κm κp ℓ) : (k : ℝ) ≤ 1 + l / (κm * ℓ) := by
  have hx : 0 ≤ (l : ℝ) / (κm * ℓ) := by positivity
  choose a len h0 hle hmem hlow _ using h
  by_cases hfull : ∃ i, len i = l
  · obtain ⟨i, hi⟩ := hfull
    have hall : ∀ t, cz t = i := fun t => (hmem i t).2 (by rw [hi]; exact ZMod.val_lt _)
    have hj : ∀ j : Fin k, j = i := fun j =>
      ((hmem j (a j)).2 (by simpa using h0 j)).symm.trans (hall _)
    have : Subsingleton (Fin k) := ⟨fun j j' => (hj j).trans (hj j').symm⟩
    have hk : k ≤ 1 := by simpa using Fintype.card_le_one_iff_subsingleton.2 this
    have : (k : ℝ) ≤ 1 := by exact_mod_cast hk
    linarith
  · have hlen : ∀ i, κm * ℓ ≤ len i := fun i => (hlow i).resolve_right fun e => hfull ⟨i, e⟩
    have hfib : ∀ i, len i ≤ (Finset.univ.filter fun t => cz t = i).card := by
      intro i
      have hval : ∀ s, s < len i → (s : ZMod l).val = s := fun s hs =>
        (ZMod.val_natCast _ _).trans (Nat.mod_eq_of_lt (lt_of_lt_of_le hs (hle i)))
      have hsub : (Finset.range (len i)).image (fun s : ℕ => a i + (s : ZMod l)) ⊆
          Finset.univ.filter fun t => cz t = i := by
        intro t ht
        obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 ht
        have hs' := Finset.mem_range.1 hs
        refine Finset.mem_filter.2 ⟨Finset.mem_univ _, (hmem i _).2 ?_⟩
        rw [add_sub_cancel_left, hval s hs']
        exact hs'
      have hinj : Set.InjOn (fun s : ℕ => a i + (s : ZMod l)) (Finset.range (len i)) := by
        intro s hs s' hs' e
        have := congrArg ZMod.val (add_left_cancel e)
        rwa [hval s (Finset.mem_range.1 hs), hval s' (Finset.mem_range.1 hs')] at this
      calc len i = ((Finset.range (len i)).image fun s : ℕ => a i + (s : ZMod l)).card := by
            rw [Finset.card_image_of_injOn hinj, Finset.card_range]
        _ ≤ _ := Finset.card_le_card hsub
    have hsum : ∑ i, len i ≤ l := by
      have := Finset.card_eq_sum_card_fiberwise (f := cz) (s := Finset.univ) (t := Finset.univ)
        (fun _ _ => Finset.mem_univ _)
      rw [Finset.card_univ, ZMod.card] at this
      exact (Finset.sum_le_sum fun i _ => hfib i).trans this.ge
    have hk : (k : ℝ) * (κm * ℓ) ≤ l := by
      calc (k : ℝ) * (κm * ℓ) = ∑ _i : Fin k, κm * ℓ := by simp
        _ ≤ ∑ i, (len i : ℝ) := Finset.sum_le_sum fun i _ => hlen i
        _ ≤ l := by exact_mod_cast hsum
    have := (le_div_iff₀ (mul_pos hκ hℓ)).2 hk
    linarith

/-- §15.4 [sub:continuation-4]: upper cell masses give `∑_ac_a ≤ m₊(1 + L/(κ₋ℓ))²`. -/
theorem cells_total {κm κp ℓ mhi : ℝ} (hκ : 0 < κm) (hℓ : 0 < ℓ) (hm : 0 ≤ mhi)
    (G : Spatial.CellGrid l) (hG : G.Comparable κm κp ℓ) (c : Site l → ℝ)
    (hc : ∀ I, G.cellMass c I ≤ mhi) :
    ∑ a, c a ≤ mhi * (1 + l / (κm * ℓ)) ^ 2 := by
  have hk₁ := cells_arc_count hκ hℓ hG.1
  have hk₂ := cells_arc_count hκ hℓ hG.2
  have hsum : ∑ a, c a = ∑ I, G.cellMass c I := by
    unfold Spatial.CellGrid.cellMass
    rw [Finset.sum_comm]
    simp
  calc ∑ a, c a = ∑ I, G.cellMass c I := hsum
    _ ≤ ∑ _I : Fin G.k₁ × Fin G.k₂, mhi := Finset.sum_le_sum fun I _ => hc I
    _ = mhi * (G.k₁ * G.k₂) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_mul]
      ring
    _ ≤ mhi * (1 + l / (κm * ℓ)) ^ 2 := by
      refine mul_le_mul_of_nonneg_left ?_ hm
      rw [pow_two]
      exact mul_le_mul hk₁ hk₂ (Nat.cast_nonneg _) (le_trans (Nat.cast_nonneg _) hk₁)

/-- The sum of `4^{−j}` over indices `j` with `r₀ ≤ 2^{j+1}` is at most `16/(3r₀²)`. -/
private theorem cells_geom (J : Finset ℕ) {r₀ : ℝ} (hr : 0 < r₀) (N : ℕ) (hN : ∀ j ∈ J, j < N)
    (hJ : ∀ j ∈ J, r₀ ≤ 2 ^ (j + 1)) :
    ∑ j ∈ J, ((1 : ℝ) / 4) ^ j ≤ 16 / 3 / r₀ ^ 2 := by
  rcases J.eq_empty_or_nonempty with h | h
  · rw [h, Finset.sum_empty]
    positivity
  obtain ⟨j₀, hj₀⟩ : ∃ j₀, j₀ = J.min' h := ⟨_, rfl⟩
  have hmem : j₀ ∈ J := hj₀ ▸ J.min'_mem h
  have hsub : J ⊆ Finset.Ico j₀ N := fun j hj =>
    Finset.mem_Ico.2 ⟨hj₀ ▸ J.min'_le j hj, hN j hj⟩
  have hgeom : ∀ n, ∑ k ∈ Finset.range n, ((1 : ℝ) / 4) ^ k = 4 / 3 * (1 - (1 / 4) ^ n) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      ring
  have h1 : ∑ j ∈ J, ((1 : ℝ) / 4) ^ j ≤ (1 / 4) ^ j₀ * (4 / 3) := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans ?_
    rw [Finset.sum_Ico_eq_sum_range]
    simp only [pow_add]
    rw [← Finset.mul_sum, hgeom]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have : (0 : ℝ) ≤ (1 / 4) ^ (N - j₀) := by positivity
    linarith
  have h2 : ((1 : ℝ) / 4) ^ j₀ ≤ 4 / r₀ ^ 2 := by
    have h3 : r₀ ^ 2 ≤ 4 * 4 ^ j₀ := by
      refine (pow_le_pow_left₀ hr.le (hJ j₀ hmem) 2).trans (le_of_eq ?_)
      rw [← pow_mul, mul_comm (j₀ + 1), pow_mul, pow_succ]
      norm_num [mul_comm]
    rw [div_pow, one_pow, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    exact h3
  refine h1.trans ((mul_le_mul_of_nonneg_right h2 (by norm_num)).trans (le_of_eq ?_))
  ring

/-- A point at offset less than `R ≤ t` from `x` is at offset less than `2t` from the multiple of
`t` below `x`. -/
private theorem cells_offset (x z : ZMod l) {R t : ℕ} (ht : 0 < t) (hR : R ≤ t)
    (h : (z - x).val < R) : (z - ((x.val / t * t : ℕ) : ZMod l)).val < 2 * t := by
  have hx : ((x.val / t * t : ℕ) : ZMod l) + ((x.val % t : ℕ) : ZMod l) = x := by
    rw [← Nat.cast_add, Nat.mul_comm, Nat.div_add_mod, ZMod.natCast_zmod_val]
  have e : z - ((x.val / t * t : ℕ) : ZMod l) = (((z - x).val + x.val % t : ℕ) : ZMod l) := by
    rw [Nat.cast_add, ZMod.natCast_zmod_val]
    linear_combination -hx
  have h1 := Nat.mod_lt x.val ht
  rw [e, ZMod.val_natCast]
  exact lt_of_le_of_lt (Nat.mod_le _ _) (by omega)

/-- §15.3 [sub:continuation-3]: at most `C(1 + L/r₀)²` squares of sides in `[r₀, L]` are enough to
cover every square of side `R ∈ [r₀, L]` by one of them of side in `[R, 4R]`. -/
theorem cells_squares : ∃ C : ℝ, 0 < C ∧ ∀ (l : ℕ) [NeZero l] (r₀ : ℝ), 0 < r₀ →
    ∃ fam : Finset ((ZMod l × ZMod l) × ℕ), (fam.card : ℝ) ≤ C * (1 + l / r₀) ^ 2 ∧
      (∀ q ∈ fam, r₀ ≤ q.2 ∧ q.2 ≤ l) ∧
      ∀ (x₀ y₀ : ZMod l) (R : ℕ), r₀ ≤ R → R ≤ l → ∃ q ∈ fam, R ≤ q.2 ∧ q.2 ≤ 4 * R ∧
        sqrW x₀ y₀ R ⊆ sqrW q.1.1 q.1.2 q.2 := by
  refine ⟨12, by norm_num, fun l _ r₀ hr => ?_⟩
  obtain ⟨J, hJ⟩ : ∃ J : Finset ℕ, J = (Finset.range (Nat.log 2 l + 1)).filter
      (fun j => r₀ ≤ ((2 ^ (j + 1) : ℕ) : ℝ) ∧ 2 ^ (j + 1) ≤ l) := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K : ℕ → Finset (ZMod l), K = fun t =>
      (Finset.range ((l - 1) / t + 1)).image (fun u : ℕ => ((u * t : ℕ) : ZMod l)) := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T : Finset ((ZMod l × ZMod l) × ℕ),
      T = if r₀ ≤ (l : ℝ) then {((0, 0), l)} else ∅ := ⟨_, rfl⟩
  refine ⟨T ∪ J.biUnion (fun j => (K (2 ^ j) ×ˢ K (2 ^ j)).image (fun c => (c, 2 ^ (j + 1)))),
    ?_, ?_, ?_⟩
  · have hJ' : ∀ j ∈ J, j < Nat.log 2 l + 1 ∧ r₀ ≤ 2 ^ (j + 1) ∧ 2 ^ (j + 1) ≤ l := by
      intro j hj
      rw [hJ, Finset.mem_filter, Finset.mem_range] at hj
      exact ⟨hj.1, by exact_mod_cast hj.2.1, hj.2.2⟩
    have hKc : ∀ j ∈ J, ((K (2 ^ j)).card : ℝ) ≤ 3 / 2 * (l / 2 ^ j) := by
      intro j hj
      have h2 : 2 ^ (j + 1) ≤ l := (hJ' j hj).2.2
      have hc : (K (2 ^ j)).card ≤ (l - 1) / 2 ^ j + 1 := by
        rw [hK]
        exact Finset.card_image_le.trans (Finset.card_range _).le
      have h3 : (((l - 1) / 2 ^ j : ℕ) : ℝ) ≤ (l : ℝ) / 2 ^ j := by
        refine Nat.cast_div_le.trans ?_
        rw [Nat.cast_pow, Nat.cast_ofNat]
        exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.sub_le l 1) (by positivity)
      have h4 : (2 : ℝ) ≤ (l : ℝ) / 2 ^ j := by
        rw [le_div_iff₀ (by positivity), ← pow_succ']
        exact_mod_cast h2
      have h5 : ((K (2 ^ j)).card : ℝ) ≤ (((l - 1) / 2 ^ j : ℕ) : ℝ) + 1 := by
        exact_mod_cast hc
      linarith
    have hTc : T.card ≤ 1 := by
      rw [hT]
      split_ifs <;> simp
    have hcard : (T ∪ J.biUnion (fun j => (K (2 ^ j) ×ˢ K (2 ^ j)).image
        (fun c => (c, 2 ^ (j + 1))))).card ≤ 1 + ∑ j ∈ J, (K (2 ^ j)).card ^ 2 := by
      refine (Finset.card_union_le _ _).trans (Nat.add_le_add hTc ?_)
      refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun j _ => ?_)
      refine Finset.card_image_le.trans ?_
      rw [Finset.card_product, pow_two]
    have hsum : ∑ j ∈ J, ((K (2 ^ j)).card : ℝ) ^ 2 ≤ 12 * (l / r₀) ^ 2 := by
      have h1 : ∀ j ∈ J, ((K (2 ^ j)).card : ℝ) ^ 2 ≤ 9 / 4 * (l : ℝ) ^ 2 * (1 / 4) ^ j := by
        intro j hj
        refine (pow_le_pow_left₀ (Nat.cast_nonneg _) (hKc j hj) 2).trans (le_of_eq ?_)
        rw [mul_pow, div_pow (l : ℝ), div_pow (1 : ℝ), one_pow, ← pow_mul, mul_comm j,
          pow_mul]
        ring
      refine (Finset.sum_le_sum h1).trans ?_
      rw [← Finset.mul_sum]
      refine (mul_le_mul_of_nonneg_left (cells_geom J hr _ (fun j hj => (hJ' j hj).1)
        (fun j hj => (hJ' j hj).2.1)) (by positivity)).trans (le_of_eq ?_)
      ring
    have hx : 0 ≤ (l : ℝ) / r₀ := by positivity
    have h2 := (Nat.cast_le (α := ℝ)).2 hcard
    rw [Nat.cast_add, Nat.cast_one, Nat.cast_sum] at h2
    simp only [Nat.cast_pow] at h2
    nlinarith
  · intro q hq
    rcases Finset.mem_union.1 hq with hq | hq
    · rw [hT] at hq
      split_ifs at hq with h
      · rw [Finset.mem_singleton] at hq
        subst hq
        exact ⟨h, le_rfl⟩
      · simp at hq
    · obtain ⟨j, hj, hq⟩ := Finset.mem_biUnion.1 hq
      obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 hq
      rw [hJ, Finset.mem_filter] at hj
      exact hj.2
  · intro x₀ y₀ R hrR hRl
    have hR0 : 0 < R := by exact_mod_cast hr.trans_le hrR
    obtain ⟨j, hj⟩ : ∃ j, j = Nat.clog 2 R := ⟨_, rfl⟩
    have hRj : R ≤ 2 ^ j := hj ▸ Nat.le_pow_clog one_lt_two R
    have hjR : 2 ^ j < 2 * R := by
      rcases Nat.lt_or_ge 1 R with h | h
      · have h1 := Nat.pow_pred_clog_lt_self 2 h
        have h2 : 0 < Nat.clog 2 R := Nat.clog_pos one_lt_two h
        have h3 : 2 ^ j = 2 * 2 ^ (Nat.clog 2 R).pred := by
          rw [← pow_succ', hj, Nat.pred_eq_sub_one, Nat.sub_add_cancel h2]
        omega
      · have : R = 1 := by omega
        rw [hj, this, Nat.clog_one_right]
        norm_num
    have hS : 2 ^ (j + 1) = 2 * 2 ^ j := pow_succ' 2 j
    by_cases hSl : 2 ^ (j + 1) ≤ l
    · have hjJ : j ∈ J := by
        rw [hJ, Finset.mem_filter, Finset.mem_range]
        refine ⟨?_, hrR.trans (by exact_mod_cast (show R ≤ 2 ^ (j + 1) by omega)), hSl⟩
        have := Nat.le_log_of_pow_le one_lt_two hSl
        omega
      have ht : 0 < 2 ^ j := Nat.two_pow_pos j
      have hcK : ∀ x : ZMod l, ((x.val / 2 ^ j * 2 ^ j : ℕ) : ZMod l) ∈ K (2 ^ j) := by
        intro x
        rw [hK]
        refine Finset.mem_image.2 ⟨x.val / 2 ^ j, Finset.mem_range.2 ?_, rfl⟩
        exact Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.le_sub_one_of_lt (ZMod.val_lt x)))
      refine ⟨((((x₀.val / 2 ^ j * 2 ^ j : ℕ) : ZMod l),
        ((y₀.val / 2 ^ j * 2 ^ j : ℕ) : ZMod l)), 2 ^ (j + 1)), ?_, ?_, ?_, fun a ha => ?_⟩
      · exact Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨j, hjJ,
          Finset.mem_image.2 ⟨_, Finset.mem_product.2 ⟨hcK x₀, hcK y₀⟩, rfl⟩⟩)
      · change R ≤ 2 ^ (j + 1)
        omega
      · change 2 ^ (j + 1) ≤ 4 * R
        omega
      · rw [sqrW, Finset.mem_filter] at ha
        refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, ?_⟩
        · exact hS ▸ cells_offset x₀ a.1 ht hRj ha.2.1
        · exact hS ▸ cells_offset y₀ a.2 ht hRj ha.2.2
    · have hrl : r₀ ≤ (l : ℝ) := hrR.trans (by exact_mod_cast hRl)
      refine ⟨((0, 0), l), Finset.mem_union_left _ ?_, hRl, ?_, fun a _ => ?_⟩
      · rw [hT, ite_eq_left hrl]
        exact Finset.mem_singleton_self _
      · change l ≤ 4 * R
        omega
      · refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, ?_⟩
        · exact ZMod.val_lt _
        · exact ZMod.val_lt _

end AndersonEdge
