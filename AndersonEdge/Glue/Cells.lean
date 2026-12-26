module

public import Anderson2D.Assign.Defs
public import AndersonEdge.MainDefs
public import AndersonEdge.Packet.Space

/-!
# The cells of the shared assignment

§25.2 [sub:common-path-2]: identical subdivisions of the shared tiles into cells of sides comparable
to the current diffusion length, on the host as a product partition and on every primary square with
its private remainder.
-/

@[expose] public section

open Matrix
open Anderson2D Anderson2D.Flow Anderson2D.Spatial Anderson2D.Stage Anderson2D.Assign
open AndersonEdge.Packet

noncomputable section

namespace AndersonEdge

/-! ### Cyclic arcs -/

/-- The least representative of `t - a` when `t` precedes `a`. -/
private lemma cells_val_sub_of_lt {l : ℕ} [NeZero l] {a t : ZMod l} (h : t.val < a.val) :
    (t - a).val = l + t.val - a.val := by
  have ha := ZMod.val_lt a
  have e : t - a = ((l + t.val - a.val : ℕ) : ZMod l) := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    rw [ZMod.natCast_self, zero_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  rw [e, ZMod.val_natCast_of_lt (by omega)]

/-- Membership in a cyclic arc that does not pass the origin. -/
private lemma cells_mem_arc {l len : ℕ} [NeZero l] {a t : ZMod l} (h : a.val + len ≤ l) :
    (t - a).val < len ↔ a.val ≤ t.val ∧ t.val < a.val + len := by
  have := ZMod.val_lt t
  by_cases hat : a.val ≤ t.val
  · rw [ZMod.val_sub hat]
    omega
  · rw [cells_val_sub_of_lt (not_le.1 hat)]
    omega

/-- Two points of an arc of length `len` are at cyclic distance less than `len`. -/
private lemma cells_arc_cyclicDist {l len : ℕ} [NeZero l] {a u v : ZMod l} (hu : (u - a).val < len)
    (hv : (v - a).val < len) : cyclicDist u v + 1 ≤ len := by
  unfold cyclicDist
  rcases le_total (v - a).val (u - a).val with h | h
  · have e := ZMod.val_sub h
    rw [sub_sub_sub_cancel_right] at e
    have := min_le_left (u - v).val (v - u).val
    omega
  · have e := ZMod.val_sub h
    rw [sub_sub_sub_cancel_right] at e
    have := min_le_right (u - v).val (v - u).val
    omega

/-- Offsets in a window shorter than the axis are as close as the points they give. -/
private lemma cells_unwrap {L w d a b : ℕ} [NeZero L] (hw : w + d ≤ L) (ha : a < w) (hb : b < w)
    (h : cyclicDist (a : ZMod L) (b : ZMod L) ≤ d) : a ≤ b + d ∧ b ≤ a + d := by
  have va : (a : ZMod L).val = a := ZMod.val_natCast_of_lt (by omega)
  have vb : (b : ZMod L).val = b := ZMod.val_natCast_of_lt (by omega)
  unfold cyclicDist at h
  rcases lt_trichotomy a b with hab | hab | hab
  · rw [cells_val_sub_of_lt (show (a : ZMod L).val < (b : ZMod L).val by omega),
      ZMod.val_sub (show (a : ZMod L).val ≤ (b : ZMod L).val by omega), va, vb] at h
    omega
  · omega
  · rw [cells_val_sub_of_lt (show (b : ZMod L).val < (a : ZMod L).val by omega),
      ZMod.val_sub (show (b : ZMod L).val ≤ (a : ZMod L).val by omega), va, vb] at h
    omega

/-- A cyclic ball lies in the union of three intervals of representatives. -/
private lemma cells_ball {l R : ℕ} [NeZero l] {x z : ZMod l} (h : cyclicDist x z ≤ R) :
    ∃ e ∈ Finset.Icc (-1 : ℤ) 1, ((x.val : ℤ) + e * l - R).toNat ≤ z.val ∧
      z.val ≤ ((x.val : ℤ) + e * l - R).toNat + 2 * R := by
  have hx := ZMod.val_lt x
  have hz := ZMod.val_lt z
  suffices ∃ e ∈ Finset.Icc (-1 : ℤ) 1, (x.val : ℤ) + e * l - R ≤ z.val ∧
      (z.val : ℤ) ≤ x.val + e * l + R by
    obtain ⟨e, he, h1, h2⟩ := this
    exact ⟨e, he, by omega, by omega⟩
  unfold cyclicDist at h
  rcases lt_trichotomy z.val x.val with hzx | hzx | hzx
  · rw [ZMod.val_sub hzx.le, cells_val_sub_of_lt hzx, min_le_iff] at h
    rcases h with h | h
    · exact ⟨0, by simp, by omega, by omega⟩
    · exact ⟨-1, by simp, by omega, by omega⟩
  · exact ⟨0, by simp, by omega, by omega⟩
  · rw [ZMod.val_sub hzx.le, cells_val_sub_of_lt hzx, min_le_iff] at h
    rcases h with h | h
    · exact ⟨1, by simp, by omega, by omega⟩
    · exact ⟨0, by simp, by omega, by omega⟩

/-- A union over the three intervals of a ball. -/
private lemma cells_three {α : Type*} [DecidableEq α] (F : ℤ → Finset α) (Q : ℕ)
    (h : ∀ e, (F e).card ≤ Q) : ((Finset.Icc (-1 : ℤ) 1).biUnion F).card ≤ 3 * Q := by
  refine Finset.card_biUnion_le.trans ((Finset.sum_le_card_nsmul _ _ Q fun e _ => h e).trans_eq ?_)
  rw [Int.card_Icc, smul_eq_mul]
  norm_num

/-- An interval of `m` sites meets at most `(m - 1) / s + 2` arcs of length at least `s`. -/
private lemma cells_image_arcs {l s : ℕ} [NeZero l] {ι : Type*} [DecidableEq ι] (cz : ZMod l → ι)
    (hs : 0 < s) (harc : ∀ t, ∃ (a : ZMod l) (len : ℕ), s ≤ len ∧ len ≤ l ∧
      ∀ t', cz t' = cz t ↔ (t' - a).val < len) (x : ZMod l) (m : ℕ) :
    ((Finset.range m).image fun n : ℕ => cz (x + (n : ZMod l))).card ≤ (m - 1) / s + 2 := by
  classical
  obtain ⟨S, hS⟩ : ∃ S : Finset ι,
      S = (Finset.range m).image fun n : ℕ => cz (x + (n : ZMod l)) := ⟨_, rfl⟩
  rw [← hS]
  -- the first position at which an arc other than that of `x` is met starts the arc
  have first : ∀ v ∈ S.erase (cz x), ∃ i < m, cz (x + (i : ZMod l)) = v ∧
      (∀ j < i, cz (x + (j : ZMod l)) ≠ v) ∧
      ∃ len, s ≤ len ∧ ∀ n < len, cz (x + ((i + n : ℕ) : ZMod l)) = v := by
    intro v hv
    obtain ⟨hne, hv⟩ := Finset.mem_erase.1 hv
    rw [hS] at hv
    obtain ⟨j, hj, hjv⟩ := Finset.mem_image.1 hv
    have hex : ∃ i : ℕ, cz (x + (i : ZMod l)) = v := ⟨j, hjv⟩
    obtain ⟨i, hi⟩ : ∃ i, i = Nat.find hex := ⟨_, rfl⟩
    have hiv : cz (x + (i : ZMod l)) = v := hi ▸ Nat.find_spec hex
    have hmin : ∀ n < i, cz (x + (n : ZMod l)) ≠ v := fun n hn => Nat.find_min hex (hi ▸ hn)
    have hij : i ≤ j := hi ▸ Nat.find_min' hex hjv
    have hi0 : i ≠ 0 := by
      intro h0
      rw [h0, Nat.cast_zero, add_zero] at hiv
      exact hne hiv.symm
    obtain ⟨a, len, hsl, hll, ha⟩ := harc (x + (i : ZMod l))
    rw [hiv] at ha
    have hstart : x + (i : ZMod l) = a := by
      have h1 := (ha _).1 hiv
      have h0 : (x + (i : ZMod l) - a).val = 0 := by
        by_contra h0
        refine hmin (i - 1) (by omega) ((ha _).2 ?_)
        have e : x + ((i - 1 : ℕ) : ZMod l) - a =
            (((x + (i : ZMod l) - a).val - 1 : ℕ) : ZMod l) := by
          rw [Nat.cast_sub (by omega : 1 ≤ i), Nat.cast_sub (Nat.one_le_iff_ne_zero.2 h0),
            ZMod.natCast_zmod_val, Nat.cast_one]
          ring
        have := ZMod.val_lt (x + (i : ZMod l) - a)
        rw [e, ZMod.val_natCast_of_lt (by omega)]
        omega
      exact sub_eq_zero.1 ((ZMod.val_eq_zero _).1 h0)
    refine ⟨i, by have := Finset.mem_range.1 hj; omega, hiv, hmin, len, hsl, fun n hn => ?_⟩
    refine (ha _).2 ?_
    rw [Nat.cast_add, ← add_assoc, hstart, add_sub_cancel_left, ZMod.val_natCast_of_lt (by omega)]
    exact hn
  choose! g hgm hgv hgmin hglen using first
  have hinj : ∀ v ∈ S.erase (cz x), ∀ w ∈ S.erase (cz x), g v < g w → g v / s < g w / s := by
    intro v hv w hw hlt
    obtain ⟨len, hsl, hrun⟩ := hglen v hv
    have hfar : g v + len ≤ g w := by
      by_contra hcon
      have h1 := hrun (g w - g v) (by omega)
      rw [Nat.add_sub_cancel' hlt.le, hgv w hw] at h1
      exact hgmin w hw _ hlt (by rw [hgv v hv, h1])
    have h2 : (g v + s) / s ≤ g w / s := Nat.div_le_div_right (by omega)
    rw [Nat.add_div_right _ hs] at h2
    omega
  have hcard : (S.erase (cz x)).card ≤ (Finset.range ((m - 1) / s + 1)).card := by
    refine Finset.card_le_card_of_injOn (fun v => g v / s) (fun v hv => ?_) fun v hv w hw h => ?_
    · have h1 : g v ≤ m - 1 := by
        have := hgm v hv
        omega
      exact Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.div_le_div_right h1))
    · rcases lt_trichotomy (g v) (g w) with hlt | heq | hlt
      · exact absurd h (hinj v hv w hw hlt).ne
      · rw [← hgv v hv, ← hgv w hw, heq]
      · exact absurd h (hinj w hw v hv hlt).ne'
  rw [Finset.card_range] at hcard
  have := Finset.pred_card_le_card_erase (s := S) (a := cz x)
  omega

/-! ### The pieces of a host axis -/

/-- Every tile of a host axis is cut into consecutive pieces of length `s`, the last one taking the
remainder: a piece is a cyclic arc of length between `s` and `2s - 1` inside one tile,
§25.2 [sub:common-path-2]. -/
private lemma cells_axis {L k s : ℕ} [NeZero L] (hk : 1 ≤ k) (hs : 0 < s)
    (hsT : s ≤ Host.tileLen L k) :
    ∃ f : ZMod L → ZMod L,
      (∀ t t', f t = f t' → Host.tileOf L k t = Host.tileOf L k t') ∧
      ∀ t, ∃ len : ℕ, s ≤ len ∧ len + 1 ≤ 2 * s ∧ len ≤ L ∧
        ∀ t', f t' = f t ↔ (t' - f t).val < len := by
  obtain ⟨σ, hσ⟩ : ∃ σ : ℕ → ℕ, ∀ j, σ j = j * L / k := ⟨_, fun _ => rfl⟩
  have hcast : ∀ j : ℕ, Host.tileStart L k j = σ j := fun j => by
    rw [hσ]
    unfold Host.tileStart
    push_cast
    rfl
  have hmono : ∀ i j, i ≤ j → σ i ≤ σ j := fun i j h => by
    rw [hσ, hσ]
    exact Nat.div_le_div_right (Nat.mul_le_mul_right L h)
  have htop : σ k = L := by rw [hσ, Nat.mul_div_cancel_left L (by omega)]
  have huniq : ∀ i j z, σ i ≤ z → z < σ (i + 1) → σ j ≤ z → z < σ (j + 1) → i = j := by
    intro i j z h1 h2 h3 h4
    rcases lt_trichotomy i j with h | h | h
    · have := hmono (i + 1) j h
      omega
    · exact h
    · have := hmono (j + 1) i h
      omega
  obtain ⟨J, hJ⟩ : ∃ J : ZMod L → ℕ, ∀ t, J t = Host.tileOf L k t := ⟨_, fun _ => rfl⟩
  have hJt : ∀ t, σ (J t) ≤ t.val ∧ t.val < σ (J t + 1) ∧ σ (J t + 1) ≤ L ∧
      σ (J t) + s ≤ σ (J t + 1) := by
    intro t
    obtain ⟨h0, h1, h2⟩ := Host.tileOf_spec (L := L) hk t
    rw [← hJ] at h0 h1 h2
    have h3 := (Host.tileStart_step (L := L) hk (J t)).1
    rw [← Nat.cast_add_one, hcast, hcast] at h3
    rw [← Nat.cast_add_one, hcast] at h2
    rw [hcast] at h1
    have h4 := hmono (J t + 1) k h0
    omega
  obtain ⟨c, hc⟩ : ∃ c : ZMod L → ℕ, ∀ t, c t = σ (J t) +
      min ((t.val - σ (J t)) / s) ((σ (J t + 1) - σ (J t)) / s - 1) * s := ⟨_, fun _ => rfl⟩
  have hc1 : ∀ t, σ (J t) ≤ c t ∧ c t ≤ t.val := by
    intro t
    have h1 : min ((t.val - σ (J t)) / s) ((σ (J t + 1) - σ (J t)) / s - 1) * s ≤
        t.val - σ (J t) :=
      (Nat.mul_le_mul_right s (min_le_left _ _)).trans (Nat.div_mul_le_self _ _)
    have := (hJt t).1
    rw [hc]
    omega
  have htile : ∀ t t', c t = c t' → J t = J t' := by
    intro t t' h
    have a1 := hc1 t
    have a2 := hc1 t'
    have b1 := (hJt t).2.1
    have b2 := (hJt t').2.1
    exact huniq _ _ (c t) a1.1 (by omega) (by omega) (by omega)
  have hlen : ∀ t, ∃ len : ℕ, s ≤ len ∧ len + 1 ≤ 2 * s ∧ c t + len ≤ L ∧
      ∀ t' : ZMod L, c t' = c t ↔ c t ≤ t'.val ∧ t'.val < c t + len := by
    intro t
    obtain ⟨b1, b2, b3, b4⟩ := hJt t
    obtain ⟨n, hn⟩ : ∃ n, n = (σ (J t + 1) - σ (J t)) / s := ⟨_, rfl⟩
    obtain ⟨q, hq⟩ : ∃ q, q = min ((t.val - σ (J t)) / s) (n - 1) := ⟨_, rfl⟩
    have hct : c t = σ (J t) + q * s := by rw [hc, hq, hn]
    have hn1 : 1 ≤ n := by
      rw [hn]
      exact (Nat.one_le_div_iff hs).2 (by omega)
    have hns : (n - 1) * s + s = n * s := by
      rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hn1]
    have hnw : n * s ≤ σ (J t + 1) - σ (J t) := by
      rw [hn]
      exact Nat.div_mul_le_self _ _
    have hwn : σ (J t + 1) - σ (J t) < n * s + s := by
      rw [hn]
      exact Nat.lt_div_mul_add hs
    have hqn : q ≤ n - 1 := hq ▸ min_le_right _ _
    -- a point of the tile `J t` has the piece index of its offset
    have hsame : ∀ t' : ZMod L, J t' = J t →
        c t' = σ (J t) + min ((t'.val - σ (J t)) / s) (n - 1) * s := fun t' h => by
      rw [hc, h, hn]
    by_cases hlast : q + 1 < n
    · have h1 : (q + 1) * s ≤ (n - 1) * s := Nat.mul_le_mul_right s (by omega)
      rw [Nat.succ_mul] at h1
      refine ⟨s, le_rfl, by omega, by omega, fun t' => ⟨fun h => ?_, fun h => ?_⟩⟩
      · have hJ' := htile t' t h
        have e := hsame t' hJ'
        have e' : min ((t'.val - σ (J t)) / s) (n - 1) = q :=
          Nat.eq_of_mul_eq_mul_right hs (by omega)
        have e'' : (t'.val - σ (J t)) / s = q := by omega
        have h2 := Nat.lt_div_mul_add (a := t'.val - σ (J t)) hs
        rw [e''] at h2
        have := (hc1 t').2
        omega
      · have hJ' : J t' = J t := by
          have a1 := hJt t'
          exact huniq _ _ t'.val a1.1 a1.2.1 (by omega) (by omega)
        have e : (t'.val - σ (J t)) / s = q := by
          refine Nat.div_eq_of_lt_le (by omega) ?_
          rw [Nat.succ_mul]
          omega
        rw [hsame t' hJ', e, min_eq_left hqn, hct]
    · have hq' : q = n - 1 := by omega
      have hqs : q * s = (n - 1) * s := by rw [hq']
      refine ⟨σ (J t + 1) - σ (J t) - (n - 1) * s, by omega, by omega, by omega,
        fun t' => ⟨fun h => ?_, fun h => ?_⟩⟩
      · have hJ' := htile t' t h
        have a1 := (hJt t').2.1
        rw [hJ'] at a1
        have := (hc1 t').2
        omega
      · have hJ' : J t' = J t := by
          have a1 := hJt t'
          exact huniq _ _ t'.val a1.1 a1.2.1 (by omega) (by omega)
        have e : n - 1 ≤ (t'.val - σ (J t)) / s :=
          (Nat.le_div_iff_mul_le hs).2 (by omega)
        rw [hsame t' hJ', min_eq_right e, hct, hq']
  have hval : ∀ t, (c t : ZMod L).val = c t := fun t => by
    have := ZMod.val_lt t
    have := (hc1 t).2
    exact ZMod.val_natCast_of_lt (by omega)
  have hinj : ∀ t t', (c t : ZMod L) = (c t' : ZMod L) → c t = c t' := fun t t' h => by
    rw [← hval t, ← hval t', h]
  refine ⟨fun t => (c t : ZMod L), fun t t' h => ?_, fun t => ?_⟩
  · rw [← hJ, ← hJ]
    exact htile t t' (hinj t t' h)
  · obtain ⟨len, h1, h2, h3, h4⟩ := hlen t
    refine ⟨len, h1, h2, by omega, fun t' => ?_⟩
    rw [cells_mem_arc (by rw [hval]; exact h3), hval, ← h4]
    exact ⟨hinj t' t, fun h => congrArg (fun n : ℕ => (n : ZMod L)) h⟩

/-- The pieces indexed by a finite type. -/
private lemma cells_index {l : ℕ} [NeZero l] (f : ZMod l → ZMod l) :
    ∃ (K : ℕ) (cx : ZMod l → Fin K), (∀ t t', cx t = cx t' ↔ f t = f t') ∧
      ∀ i : Fin K, ∃ t, ∀ t', cx t' = i ↔ f t' = f t := by
  classical
  obtain ⟨S, hS⟩ : ∃ S : Finset (ZMod l), S = Finset.univ.image f := ⟨_, rfl⟩
  have hm : ∀ t, f t ∈ S := fun t => hS ▸ Finset.mem_image_of_mem f (Finset.mem_univ t)
  refine ⟨S.card, fun t => S.equivFin ⟨f t, hm t⟩, fun t t' => by simp, fun i => ?_⟩
  have hi : (S.equivFin.symm i : ZMod l) ∈ Finset.univ.image f := by
    rw [← hS]
    exact (S.equivFin.symm i).property
  obtain ⟨t, -, ht⟩ := Finset.mem_image.1 hi
  refine ⟨t, fun t' => ?_⟩
  rw [← Equiv.eq_symm_apply, Subtype.ext_iff, ht]

/-- The geometry of §15.1 from a diameter bound and a covering of every ball by few labels. -/
private lemma cells_cellGeom {l : ℕ} [NeZero l] {κ : Type*} (d : RespData l) (cell : Site l → κ)
    (Cc : ℝ) (h1 : ∀ x z, cell x = cell z → (torusDist x z : ℝ) ≤ Cc / Real.sqrt d.h)
    (h2 : ∀ (x₀ : Site l) (t : ℝ), 0 ≤ t → ∃ S : Finset κ, (S.card : ℝ) ≤ Cc * (1 + t) ^ 2 ∧
      ∀ z, (torusDist x₀ z : ℝ) ≤ t / Real.sqrt d.h → cell z ∈ S) :
    CellGeom d cell Cc := by
  classical
  unfold CellGeom
  refine ⟨h1, fun x₀ t ht => ?_⟩
  obtain ⟨S, hS, hmem⟩ := h2 x₀ t ht
  refine le_trans (Nat.cast_le.2 (Finset.card_le_card ?_)) hS
  exact Finset.image_subset_iff.2 fun z hz => hmem z (Finset.mem_filter.1 hz).2

/-! ### The cells -/

/-- The cells of §25.2 [sub:common-path-2] at all joins through `N`, for the lengths `ell j`: the
host partitions `cg j`, their labels `cH j`, and the labels `cP j a` on the primary square of the
tile `a`. -/
structure GlueCells (L k np : ℕ) [NeZero L] [NeZero np] (Cc : ℝ) (N : ℕ) (ell : ℕ → ℝ)
    (cg : ℕ → CellGrid L) (cH : ℕ → Site L → Site L ⊕ Site np)
    (cP : ℕ → Tl k → Site np → Site L ⊕ Site np) : Prop where
  /-- Host cells lie in one tile, and the cells of the squares match them on the windows. -/
  cells : ∀ j, CellMatch L k np (cH j) (cP j)
  /-- The labels give the product partition. -/
  grid : ∀ j x z, cH j x = cH j z ↔ (cg j).cell x = (cg j).cell z
  /-- The sides are comparable to the length of the join. -/
  size : ∀ j ≤ N, (cg j).Comparable (1 / 3) 1 (ell j)
  /-- The geometry of §15.1 on the primary squares. -/
  prim : ∀ j ≤ N, ∀ (a : Tl k) (d : RespData np), d.h = (ell j ^ 2)⁻¹ → CellGeom d (cP j a) Cc

/-- The cells exist, with one absolute constant, for all lengths between `100` and the side of a
tile, §25.2 [sub:common-path-2]. -/
theorem glueCells_exist : ∃ Cc : ℝ, 0 < Cc ∧ ∀ (L k np : ℕ) [NeZero L] [NeZero np], 4 ≤ k →
    2 * k ≤ L → np = 6 * Host.tileLen L k → ∀ (N : ℕ) (ell : ℕ → ℝ),
    (∀ j ≤ N, 100 ≤ ell j ∧ ell j ≤ Host.tileLen L k) →
      ∃ (cg : ℕ → CellGrid L) (cH : ℕ → Site L → Site L ⊕ Site np)
        (cP : ℕ → Tl k → Site np → Site L ⊕ Site np), GlueCells L k np Cc N ell cg cH cP := by
  refine ⟨2000, by norm_num, fun L k np _ _ hk hkL hnp N ell hell => ?_⟩
  have hk1 : 1 ≤ k := by omega
  have hT : 2 ≤ Host.tileLen L k := (Nat.le_div_iff_mul_le (by omega)).2 (by omega)
  -- the length of the pieces at the join `j`
  obtain ⟨s, hs⟩ : ∃ s : ℕ → ℕ, ∀ j, s j = if j ≤ N then ⌊ell j / 2⌋₊ else 1 :=
    ⟨_, fun _ => rfl⟩
  have hsj : ∀ j ≤ N, ell j / 3 ≤ s j ∧ 2 * (s j : ℝ) ≤ ell j := by
    intro j hj
    obtain ⟨h1, -⟩ := hell j hj
    rw [hs, ite_eq_left hj]
    have a1 := Nat.floor_le (show 0 ≤ ell j / 2 by linarith)
    have a2 := Nat.lt_floor_add_one (ell j / 2)
    constructor <;> linarith
  have hsT : ∀ j, 0 < s j ∧ 2 * s j ≤ Host.tileLen L k := by
    intro j
    by_cases hj : j ≤ N
    · obtain ⟨h1, h2⟩ := hell j hj
      obtain ⟨a1, a2⟩ := hsj j hj
      constructor
      · have : (0 : ℝ) < s j := by linarith
        exact_mod_cast this
      · have : 2 * (s j : ℝ) ≤ Host.tileLen L k := a2.trans h2
        exact_mod_cast this
    · rw [hs, ite_eq_right hj]
      omega
  have hax := fun j => cells_axis (L := L) hk1 (hsT j).1
    (show s j ≤ Host.tileLen L k by have := (hsT j).2; omega)
  choose f hftile hfarc using hax
  have hidx := fun j => cells_index (f j)
  choose K cx hcx hcxarc using hidx
  -- the window of the tile `i` on an axis of the primary square
  have hw : ∀ i : Fin k, Host.winLen L k i + (np - Host.winLen L k i) / 2 ≤ np ∧
      Host.winLen L k i + Host.tileLen L k ≤ L := by
    intro i
    obtain ⟨-, w2, w3⟩ := Host.winLen_bounds (L := L) hk (i : ℕ)
    omega
  obtain ⟨p, hp⟩ : ∃ p : Fin k → ℕ, ∀ i, p i = (np - Host.winLen L k i) / 2 :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨ws, hws⟩ : ∃ ws : Fin k → ZMod L,
      ∀ i, ws i = (Host.tileStart L k (((i : ℕ) : ℤ) - 1) : ZMod L) := ⟨_, fun _ => rfl⟩
  obtain ⟨W, hW⟩ : ∃ W : Fin k → ZMod np → Prop, ∀ i y, W i y ↔
      p i ≤ y.val ∧ y.val < p i + Host.winLen L k i := ⟨_, fun _ _ => Iff.rfl⟩
  classical
  obtain ⟨cP, hcP⟩ : ∃ cP : ℕ → Tl k → Site np → Site L ⊕ Site np, ∀ j a y, cP j a y =
      if W a.1 y.1 ∧ W a.2 y.2 then
        Sum.inl (f j (ws a.1 + ((y.1.val - p a.1 : ℕ) : ZMod L)),
          f j (ws a.2 + ((y.2.val - p a.2 : ℕ) : ZMod L)))
      else Sum.inr (((y.1.val / s j : ℕ) : ZMod np), ((y.2.val / s j : ℕ) : ZMod np)) :=
    ⟨_, fun _ _ _ => rfl⟩
  refine ⟨fun j => ⟨K j, K j, cx j, cx j⟩, fun j x => Sum.inl (f j x.1, f j x.2), cP,
    ⟨fun j => ⟨?_, ?_, ?_⟩, fun j x z => ?_, fun j hj => ?_, fun j hj a d hd => ?_⟩⟩
  · intro x z hxz a ha
    simp only [Sum.inl.injEq, Prod.mk.injEq] at hxz
    exact ⟨(hftile j _ _ hxz.1).symm.trans ha.1, (hftile j _ _ hxz.2).symm.trans ha.2⟩
  · intro a x hx
    have key : ∀ (i : Fin k) (t : ZMod L),
        (t - (Host.tileStart L k (((i : ℕ) : ℤ) - 1) : ZMod L)).val < Host.winLen L k i →
        W i (Host.axisEmb L k np i t) ∧
          f j (ws i + (((Host.axisEmb L k np i t).val - p i : ℕ) : ZMod L)) = f j t := by
      intro i t ht
      have hwi := (hw i).1
      have hpi := hp i
      have hval : (Host.axisEmb L k np i t).val =
          (t - (Host.tileStart L k (((i : ℕ) : ℤ) - 1) : ZMod L)).val + p i := by
        unfold Host.axisEmb
        rw [ZMod.val_natCast_of_lt (by omega), hpi]
      refine ⟨(hW _ _).2 (by omega), ?_⟩
      rw [hval, Nat.add_sub_cancel, ZMod.natCast_zmod_val, hws, add_sub_cancel]
    have k1 := key a.1 x.1 hx.1
    have k2 := key a.2 x.2 hx.2
    rw [hcP]
    exact (ite_eq_left ⟨k1.1, k2.1⟩).trans (congrArg Sum.inl (Prod.ext k1.2 k2.2))
  · intro a y hy x hxy
    rw [hcP] at hxy
    split_ifs at hxy with hin
    have key : ∀ (i : Fin k) (z : ZMod np), W i z →
        ∃ t : ZMod L,
          (t - (Host.tileStart L k (((i : ℕ) : ℤ) - 1) : ZMod L)).val < Host.winLen L k i ∧
            Host.axisEmb L k np i t = z := by
      intro i z hz
      rw [hW] at hz
      have hwi := (hw i).2
      have hpi := hp i
      refine ⟨(Host.tileStart L k (((i : ℕ) : ℤ) - 1) : ZMod L) +
        ((z.val - p i : ℕ) : ZMod L), ?_⟩
      have hval : (((z.val - p i : ℕ) : ZMod L)).val = z.val - p i :=
        ZMod.val_natCast_of_lt (by omega)
      unfold Host.axisEmb
      rw [add_sub_cancel_left, hval, ← hpi, Nat.sub_add_cancel hz.1, ZMod.natCast_zmod_val]
      exact ⟨by omega, rfl⟩
    obtain ⟨t1, t1w, t1e⟩ := key a.1 y.1 hin.1
    obtain ⟨t2, t2w, t2e⟩ := key a.2 y.2 hin.2
    exact hy (t1, t2) ⟨t1w, t2w⟩ (Prod.ext t1e t2e)
  · simp only [CellGrid.cell, Sum.inl.injEq, Prod.mk.injEq, hcx]
  · have h : ArcComparable (cx j) (1 / 3) 1 (ell j) := by
      intro i
      obtain ⟨t, ht⟩ := hcxarc j i
      obtain ⟨len, h1, h2, h3, h4⟩ := hfarc j t
      obtain ⟨a1, a2⟩ := hsj j hj
      have b1 : (s j : ℝ) ≤ len := by exact_mod_cast h1
      have b2 : (len : ℝ) ≤ 2 * s j := by exact_mod_cast (show len ≤ 2 * s j by omega)
      have := (hsT j).1
      exact ⟨f j t, len, by omega, h3, fun t' => (ht t').trans (h4 t'), Or.inl (by linarith),
        by linarith⟩
    exact ⟨h, h⟩
  · obtain ⟨hl, -⟩ := hell j hj
    obtain ⟨a1, a2⟩ := hsj j hj
    have hs0 := (hsT j).1
    have hs2 := (hsT j).2
    have hl0 : 0 < ell j := by linarith
    have hsqrt : Real.sqrt d.h = (ell j)⁻¹ := by
      rw [hd, Real.sqrt_inv, Real.sqrt_sq hl0.le]
    refine cells_cellGeom d (cP j a) 2000 (fun y z hyz => ?_) fun x₀ t ht => ?_
    · rw [hsqrt, div_inv_eq_mul]
      -- the two coordinates differ by at most `2s`
      have axis : ∀ (i : Fin k) (u v : ZMod np), W i u → W i v →
          f j (ws i + ((u.val - p i : ℕ) : ZMod L)) =
            f j (ws i + ((v.val - p i : ℕ) : ZMod L)) → cyclicDist u v ≤ 2 * s j := by
        intro i u v hu hv e
        rw [hW] at hu hv
        obtain ⟨len, h1, h2, h3, h4⟩ :=
          hfarc j (ws i + ((v.val - p i : ℕ) : ZMod L))
        have d1 := cells_arc_cyclicDist ((h4 _).1 e) ((h4 _).1 rfl)
        have d2 : cyclicDist ((u.val - p i : ℕ) : ZMod L) ((v.val - p i : ℕ) : ZMod L) ≤
            2 * s j := by
          unfold cyclicDist at d1 ⊢
          rw [add_sub_add_left_eq_sub, add_sub_add_left_eq_sub] at d1
          omega
        have hwi := (hw i).2
        have d3 := cells_unwrap (w := Host.winLen L k i) (by omega) (by omega) (by omega) d2
        unfold cyclicDist
        rcases le_total u.val v.val with h | h
        · refine (min_le_right _ _).trans ?_
          rw [ZMod.val_sub h]
          omega
        · refine (min_le_left _ _).trans ?_
          rw [ZMod.val_sub h]
          omega
      have priv : ∀ u v : ZMod np,
          ((u.val / s j : ℕ) : ZMod np) = ((v.val / s j : ℕ) : ZMod np) →
            cyclicDist u v ≤ 2 * s j := by
        intro u v e
        have e' := congrArg ZMod.val e
        rw [ZMod.val_natCast_of_lt ((Nat.div_le_self _ _).trans_lt (ZMod.val_lt u)),
          ZMod.val_natCast_of_lt ((Nat.div_le_self _ _).trans_lt (ZMod.val_lt v))] at e'
        have a1 := Nat.div_add_mod u.val (s j)
        have a2 := Nat.div_add_mod v.val (s j)
        have a3 := Nat.mod_lt u.val hs0
        have a4 := Nat.mod_lt v.val hs0
        rw [e'] at a1
        unfold cyclicDist
        rcases le_total u.val v.val with h | h
        · refine (min_le_right _ _).trans ?_
          rw [ZMod.val_sub h]
          omega
        · refine (min_le_left _ _).trans ?_
          rw [ZMod.val_sub h]
          omega
      have hdist : torusDist y z ≤ 2 * s j := by
        rw [hcP, hcP] at hyz
        split_ifs at hyz with hy hz
        · simp only [Sum.inl.injEq, Prod.mk.injEq] at hyz
          exact max_le (axis a.1 _ _ hy.1 hz.1 hyz.1) (axis a.2 _ _ hy.2 hz.2 hyz.2)
        · simp only [Sum.inr.injEq, Prod.mk.injEq] at hyz
          exact max_le (priv _ _ hyz.1) (priv _ _ hyz.2)
      have : (torusDist y z : ℝ) ≤ 2 * s j := by exact_mod_cast hdist
      linarith
    · obtain ⟨R, hRdef⟩ : ∃ R : ℕ, R = ⌊t * ell j⌋₊ := ⟨_, rfl⟩
      have hR : (R : ℝ) ≤ t * ell j := by
        rw [hRdef]
        exact Nat.floor_le (mul_nonneg ht hl0.le)
      obtain ⟨Q, hQ⟩ : ∃ Q : ℕ, Q = 2 * R / s j + 2 := ⟨_, rfl⟩
      obtain ⟨lo, hlo⟩ : ∃ lo : ZMod np → ℤ → ℕ,
          ∀ x e, lo x e = ((x.val : ℤ) + e * np - R).toNat := ⟨_, fun _ _ => rfl⟩
      -- the labels met on one axis, in the window and in the private part
      obtain ⟨Gw, hGw⟩ : ∃ Gw : Fin k → ZMod np → Finset (ZMod L), ∀ i x, Gw i x =
          (Finset.Icc (-1 : ℤ) 1).biUnion fun e => (Finset.range (2 * R + 1)).image
            fun n : ℕ => f j (ws i + ((max (p i) (lo x e) - p i : ℕ) : ZMod L) + (n : ZMod L)) :=
        ⟨_, fun _ _ => rfl⟩
      obtain ⟨Vp, hVp⟩ : ∃ Vp : ZMod np → Finset (ZMod np), ∀ x, Vp x =
          (Finset.Icc (-1 : ℤ) 1).biUnion fun e =>
            (Finset.Icc (lo x e / s j) (lo x e / s j + 2 * R / s j + 1)).image
              fun q : ℕ => (q : ZMod np) := ⟨_, fun _ => rfl⟩
      have hGc : ∀ i x, (Gw i x).card ≤ 3 * Q := by
        intro i x
        rw [hGw]
        refine cells_three _ Q fun e => ?_
        have h := cells_image_arcs (f j) hs0 (fun u => by
          obtain ⟨len, h1, h2, h3, h4⟩ := hfarc j u
          exact ⟨f j u, len, h1, h3, h4⟩)
          (ws i + ((max (p i) (lo x e) - p i : ℕ) : ZMod L)) (2 * R + 1)
        rwa [Nat.add_sub_cancel, ← hQ] at h
      have hVc : ∀ x, (Vp x).card ≤ 3 * Q := by
        intro x
        rw [hVp]
        refine cells_three _ Q fun e => Finset.card_image_le.trans ?_
        rw [Nat.card_Icc]
        omega
      have mW : ∀ (i : Fin k) (x z : ZMod np), cyclicDist x z ≤ R → W i z →
          f j (ws i + ((z.val - p i : ℕ) : ZMod L)) ∈ Gw i x := by
        intro i x z hz hWz
        rw [hW] at hWz
        obtain ⟨e, he, b1, b2⟩ := cells_ball hz
        rw [← hlo] at b1 b2
        rw [hGw]
        refine Finset.mem_biUnion.2 ⟨e, he, Finset.mem_image.2
          ⟨z.val - max (p i) (lo x e), Finset.mem_range.2 (by omega), ?_⟩⟩
        rw [add_assoc, ← Nat.cast_add]
        have : max (p i) (lo x e) - p i + (z.val - max (p i) (lo x e)) = z.val - p i := by omega
        rw [this]
      have mV : ∀ x z : ZMod np, cyclicDist x z ≤ R → ((z.val / s j : ℕ) : ZMod np) ∈ Vp x := by
        intro x z hz
        obtain ⟨e, he, b1, b2⟩ := cells_ball hz
        rw [← hlo] at b1 b2
        rw [hVp]
        refine Finset.mem_biUnion.2 ⟨e, he, Finset.mem_image.2
          ⟨z.val / s j, Finset.mem_Icc.2 ⟨Nat.div_le_div_right b1, ?_⟩, rfl⟩⟩
        refine (Nat.div_le_div_right b2).trans ?_
        rw [Nat.add_div hs0]
        split_ifs <;> omega
      refine ⟨(Gw a.1 x₀.1 ×ˢ Gw a.2 x₀.2).image Sum.inl ∪ (Vp x₀.1 ×ˢ Vp x₀.2).image Sum.inr,
        ?_, fun z hz => ?_⟩
      · have hcard : ((Gw a.1 x₀.1 ×ˢ Gw a.2 x₀.2).image Sum.inl ∪
            (Vp x₀.1 ×ˢ Vp x₀.2).image Sum.inr : Finset (Site L ⊕ Site np)).card ≤
              3 * Q * (3 * Q) + 3 * Q * (3 * Q) := by
          refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ ?_)
          · refine Finset.card_image_le.trans ?_
            rw [Finset.card_product]
            exact Nat.mul_le_mul (hGc _ _) (hGc _ _)
          · refine Finset.card_image_le.trans ?_
            rw [Finset.card_product]
            exact Nat.mul_le_mul (hVc _) (hVc _)
        have hQt : (Q : ℝ) ≤ 6 * (1 + t) := by
          have h5 : ((2 * R / s j : ℕ) : ℝ) ≤ 6 * t := by
            refine Nat.cast_div_le.trans ?_
            rw [div_le_iff₀ (by exact_mod_cast hs0)]
            push_cast
            nlinarith [mul_le_mul_of_nonneg_left a1 ht]
          have h6 : (Q : ℝ) = ((2 * R / s j : ℕ) : ℝ) + 2 := by
            rw [hQ]
            norm_cast
          linarith
        have hQ0 : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
        have hreal : ((3 * Q * (3 * Q) + 3 * Q * (3 * Q) : ℕ) : ℝ) ≤ 2000 * (1 + t) ^ 2 := by
          push_cast
          nlinarith [mul_le_mul hQt hQt hQ0 (by linarith : (0 : ℝ) ≤ 6 * (1 + t))]
        exact (Nat.cast_le.2 hcard).trans hreal
      · have hz' : torusDist x₀ z ≤ R := by
          rw [hsqrt, div_inv_eq_mul] at hz
          rw [hRdef]
          exact Nat.le_floor hz
        have m1 : cyclicDist x₀.1 z.1 ≤ R := (le_max_left _ _).trans hz'
        have m2 : cyclicDist x₀.2 z.2 ≤ R := (le_max_right _ _).trans hz'
        rw [hcP, Finset.mem_union]
        split_ifs with hin
        · exact Or.inl (Finset.mem_image_of_mem _
            (Finset.mem_product.2 ⟨mW _ _ _ m1 hin.1, mW _ _ _ m2 hin.2⟩))
        · exact Or.inr (Finset.mem_image_of_mem _
            (Finset.mem_product.2 ⟨mV _ _ m1, mV _ _ m2⟩))

/-- A cell of a partition of sides at most `ℓ` has diameter at most `ℓ`. -/
theorem cells_diam {l : ℕ} [NeZero l] {G : CellGrid l} {ℓ : ℝ} (hG : G.Comparable (1 / 3) 1 ℓ)
    {x z : Site l} (h : G.cell x = G.cell z) : (torusDist x z : ℝ) ≤ ℓ := by
  have axis : ∀ {K : ℕ} (cz : ZMod l → Fin K), ArcComparable cz (1 / 3) 1 ℓ → ∀ u v,
      cz u = cz v → (cyclicDist u v : ℝ) ≤ ℓ := by
    intro K cz hcz u v huv
    obtain ⟨a, len, -, -, harc, -, hlen⟩ := hcz (cz v)
    have h1 := cells_arc_cyclicDist ((harc u).1 huv) ((harc v).1 rfl)
    have h2 : (cyclicDist u v : ℝ) ≤ len := by exact_mod_cast (Nat.le_of_succ_le h1)
    exact h2.trans (by simpa using hlen)
  unfold torusDist
  rw [Nat.cast_max]
  exact max_le (axis G.cx hG.1 x.1 z.1 (congrArg Prod.fst h))
    (axis G.cy hG.2 x.2 z.2 (congrArg Prod.snd h))

/-- A square with sides at most `ℓ` meets at most `16` cells, §25.2 [sub:common-path-2]; so a unit
square of the mesh `h` does when `hℓ ≥ 1`. -/
theorem cells_meet {l : ℕ} [NeZero l] {G : CellGrid l} {ℓ : ℝ} (hG : G.Comparable (1 / 3) 1 ℓ)
    (x : Site l) (m : ℕ) (hm : 1 ≤ m) (hml : m ≤ l) (h : (m : ℝ) ≤ ℓ) :
    ((latBox x m m).image G.cell).card ≤ 16 := by
  have _ := hml
  have axis : ∀ {K : ℕ} (cz : ZMod l → Fin K), ArcComparable cz (1 / 3) 1 ℓ → ∀ u : ZMod l,
      ((Finset.range m).image fun n : ℕ => cz (u + (n : ZMod l))).card ≤ 4 := by
    intro K cz hcz u
    by_cases hwhole : ∃ i : Fin K, ∀ t, cz t = i
    · obtain ⟨i, hi⟩ := hwhole
      have : ((Finset.range m).image fun n : ℕ => cz (u + (n : ZMod l))) ⊆ {i} := by
        intro v hv
        obtain ⟨n, -, rfl⟩ := Finset.mem_image.1 hv
        exact Finset.mem_singleton.2 (hi _)
      exact (Finset.card_le_card this).trans (by simp)
    · have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
      have hd : 0 < ⌈ℓ / 3⌉₊ := Nat.ceil_pos.2 (by linarith)
      have hcount := cells_image_arcs cz hd (fun t => by
        obtain ⟨a, len, -, hlen, harc, hlow, -⟩ := hcz (cz t)
        refine ⟨a, len, ?_, hlen, harc⟩
        rcases hlow with hlow | hlow
        · exact Nat.ceil_le.2 (by linarith)
        · exact absurd ⟨cz t, fun t' => (harc t').2 (by rw [hlow]; exact ZMod.val_lt _)⟩ hwhole)
        u m
      have h3 : m ≤ 3 * ⌈ℓ / 3⌉₊ := by
        have h1 : (m : ℝ) ≤ 3 * ⌈ℓ / 3⌉₊ := by
          have := Nat.le_ceil (ℓ / 3)
          linarith
        exact_mod_cast h1
      have h4 : (m - 1) / ⌈ℓ / 3⌉₊ < 3 := (Nat.div_lt_iff_lt_mul hd).2 (by omega)
      omega
  have hsub : (latBox x m m).image G.cell ⊆
      ((Finset.range m).image fun n : ℕ => G.cx (x.1 + (n : ZMod l))) ×ˢ
        ((Finset.range m).image fun n : ℕ => G.cy (x.2 + (n : ZMod l))) := by
    intro v hv
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hv
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hz
    rw [Finset.mem_product] at hi
    exact Finset.mem_product.2 ⟨Finset.mem_image.2 ⟨i.1, hi.1, rfl⟩,
      Finset.mem_image.2 ⟨i.2, hi.2, rfl⟩⟩
  refine (Finset.card_le_card hsub).trans ?_
  rw [Finset.card_product]
  exact Nat.mul_le_mul (axis _ hG.1 _) (axis _ hG.2 _)

/-- A cell of a partition of sides at most `ℓ` has at most `ℓ²` sites. -/
theorem glueCells_card {l : ℕ} [NeZero l] {G : CellGrid l} {ℓ : ℝ}
    (hG : G.Comparable (1 / 3) 1 ℓ) (x : Site l) :
    ((Finset.univ.filter fun z => G.cell z = G.cell x).card : ℝ) ≤ ℓ ^ 2 := by
  have axis : ∀ {K : ℕ} (cz : ZMod l → Fin K), ArcComparable cz (1 / 3) 1 ℓ → ∀ u : ZMod l,
      ((Finset.univ.filter fun v => cz v = cz u).card : ℝ) ≤ ℓ := by
    intro K cz hcz u
    obtain ⟨a, len, -, -, harc, -, hlen⟩ := hcz (cz u)
    have h1 : (Finset.univ.filter fun v => cz v = cz u) ⊆
        (Finset.range len).image fun n : ℕ => a + (n : ZMod l) := by
      intro v hv
      rw [Finset.mem_filter] at hv
      refine Finset.mem_image.2 ⟨(v - a).val, Finset.mem_range.2 ((harc v).1 hv.2), ?_⟩
      rw [ZMod.natCast_zmod_val, add_sub_cancel]
    have h2 := (Finset.card_le_card h1).trans
      (Finset.card_image_le.trans (Finset.card_range len).le)
    exact (Nat.cast_le.2 h2).trans (by simpa using hlen)
  have hsub : (Finset.univ.filter fun z => G.cell z = G.cell x) ⊆
      (Finset.univ.filter fun v => G.cx v = G.cx x.1) ×ˢ
        (Finset.univ.filter fun v => G.cy v = G.cy x.2) := by
    intro z hz
    rw [Finset.mem_filter] at hz
    rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter]
    exact ⟨⟨Finset.mem_univ _, congrArg Prod.fst hz.2⟩, Finset.mem_univ _,
      congrArg Prod.snd hz.2⟩
  have h3 := Finset.card_le_card hsub
  rw [Finset.card_product] at h3
  rw [sq]
  refine (Nat.cast_le.2 h3).trans ?_
  rw [Nat.cast_mul]
  exact mul_le_mul (axis _ hG.1 _) (axis _ hG.2 _) (Nat.cast_nonneg _)
    ((Nat.cast_nonneg _).trans (axis _ hG.1 x.1))

/-- The window of a primary square contains a neighborhood of the core tile of radius the side of a
tile, and every ball of radius a quarter of it lies in the overlap, §25.3 [sub:common-path-3]. -/
theorem window_near {L k np : ℕ} [NeZero L] [NeZero np] (hk : 4 ≤ k) (hkL : 2 * k ≤ L)
    (hnp : np = 6 * Host.tileLen L k) (x : Site L) : ∃ a : Tl k, InTile L k a x ∧
      Host.NearTile L k (ix a) 0 x ∧ ∀ z, (torusDist x z : ℝ) ≤ Host.tileLen L k / 4 →
        Host.NearTile L k (ix a) (Host.tileLen L k / 4) z ∧ Host.inWindow L k (ix a) z ∧
        torusDist (Host.primEmb L k np (ix a) x) (Host.primEmb L k np (ix a) z) =
          torusDist x z := by
  have hk1 : 1 ≤ k := by omega
  have t1 := Host.tileOf_spec (L := L) hk1 x.1
  have t2 := Host.tileOf_spec (L := L) hk1 x.2
  obtain ⟨a, ha1, ha2⟩ : ∃ a : Tl k, Host.tileOf L k x.1 = a.1.val ∧
      Host.tileOf L k x.2 = a.2.val :=
    ⟨(⟨Host.tileOf L k x.1, t1.1⟩, ⟨Host.tileOf L k x.2, t2.1⟩), rfl, rfl⟩
  have h0 : torusDist x x ≤ 0 := by simp [torusDist, cyclicDist]
  have hnear : Host.NearTile L k (ix a) 0 x := ⟨x, ha1, ha2, h0⟩
  refine ⟨a, ⟨ha1, ha2⟩, hnear, fun z hz => ?_⟩
  have hz' : torusDist x z ≤ Host.tileLen L k / 4 := by
    rw [Nat.le_div_iff_mul_le (by norm_num)]
    have : (torusDist x z : ℝ) * 4 ≤ Host.tileLen L k := by linarith
    exact_mod_cast this
  have hdepth : ∀ y, torusDist x y ≤ Host.tileLen L k / 4 → Host.inWindow L k (ix a) y :=
    fun y hy => Host.window_depth hk hnear (by omega) y hy
  have hcomm : torusDist z x = torusDist x z := by
    unfold torusDist cyclicDist
    rw [min_comm (z.1 - x.1).val, min_comm (z.2 - x.2).val]
  exact ⟨⟨x, ha1, ha2, hcomm.le.trans hz'⟩, hdepth z hz',
    (Host.primEmb_ball hk (by omega : k ≤ L) hnp (ix a) x _ hdepth).1 z hz'⟩

end AndersonEdge
