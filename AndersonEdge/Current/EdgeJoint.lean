module

public import AndersonEdge.Current.Tests

/-!
# The joint bound of the mixed channels (§52.1)

(40.12) of the bulk paper with the mass of a cell in place of the norm of the field.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory Complex
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Probe Anderson2D.Warm
open Anderson2D.Sampling Anderson2D.Transmission Anderson2D.Variation Anderson2D.Sharp
open Anderson2D.Boundary Anderson2D.Spatial Anderson2D.Native

noncomputable section

namespace AndersonEdge.Current

variable {L : ℕ} [NeZero L]

/-- A cyclic window `{t : (t − a).val < w}` meets at most `w / (κ₋ℓ) + 2` arcs of a partition
into cyclic arcs comparable to `ℓ`. -/
private lemma edgeJoint_arc_window {k : ℕ} {cz : ZMod L → Fin k} {κm κp ℓ : ℝ} (hκm : 0 < κm)
    (hℓ : 0 < ℓ) (h : ArcComparable cz κm κp ℓ) (a : ZMod L) (w : ℕ) :
    ((Finset.univ.filter fun j : Fin k => ∃ t, (t - a).val < w ∧ cz t = j).card : ℝ) ≤
      w / (κm * ℓ) + 2 := by
  have hκℓ : 0 < κm * ℓ := mul_pos hκm hℓ
  choose b lb hlb0 hlbl hmem' hlow' _ using h
  have hstart : ∀ j, cz (b j) = j := fun j => (hmem' j _).2 (by simpa using hlb0 j)
  have hw0 : (0 : ℝ) ≤ w / (κm * ℓ) := by positivity
  by_cases hfull : ∃ j₀, lb j₀ = L
  · obtain ⟨j₀, hj₀⟩ := hfull
    have hall : ∀ t, cz t = j₀ := fun t => (hmem' j₀ t).2 (by rw [hj₀]; exact ZMod.val_lt _)
    have hsub : (Finset.univ.filter fun j : Fin k => ∃ t, (t - a).val < w ∧ cz t = j) ⊆ {j₀} :=
      fun j hj => by
        obtain ⟨t, -, ht⟩ := (Finset.mem_filter.1 hj).2
        rw [Finset.mem_singleton, ← ht, hall t]
    have := (Finset.card_le_card hsub).trans (by simp : ({j₀} : Finset (Fin k)).card ≤ 1)
    have h1 : ((Finset.univ.filter fun j : Fin k => ∃ t, (t - a).val < w ∧ cz t = j).card : ℝ)
        ≤ 1 := by exact_mod_cast this
    linarith
  · have hlow : ∀ j, κm * ℓ ≤ lb j := fun j => (hlow' j).resolve_right fun e => hfull ⟨j, e⟩
    obtain ⟨m, hm⟩ : ∃ m : ℕ, ⌈κm * ℓ⌉₊ = m := ⟨_, rfl⟩
    have hm0 : 0 < m := hm ▸ Nat.ceil_pos.2 hκℓ
    have hmlb : ∀ j, m ≤ lb j := fun j => hm ▸ Nat.ceil_le.2 (hlow j)
    have hmle : κm * ℓ ≤ m := hm ▸ Nat.le_ceil _
    obtain ⟨T, hT⟩ : ∃ T, (Finset.univ.filter fun j : Fin k => ∃ t, (t - a).val < w ∧ cz t = j
        ).filter (fun j => (b j - a).val < w) = T := ⟨_, rfl⟩
    have hsub : (Finset.univ.filter fun j : Fin k => ∃ t, (t - a).val < w ∧ cz t = j) ⊆
        insert (cz a) T := by
      intro j hj
      obtain ⟨t, hs, htj⟩ := (Finset.mem_filter.1 hj).2
      have hr : (t - b j).val < lb j := (hmem' j t).1 htj
      rw [Finset.mem_insert, ← hT]
      rcases le_or_gt (t - b j).val (t - a).val with hle | hlt
      · refine Or.inr (Finset.mem_filter.2 ⟨hj, ?_⟩)
        have e : b j - a = (t - a) - (t - b j) := by ring
        rw [e, ZMod.val_sub hle]
        omega
      · refine Or.inl (((hmem' j a).2 ?_).symm)
        have e : a - b j = (t - b j) - (t - a) := by ring
        rw [e, ZMod.val_sub hlt.le]
        omega
    have hTlen : ∀ j ∈ T, (b j - a).val < w := fun j hj => by
      rw [← hT] at hj
      exact (Finset.mem_filter.1 hj).2
    have key : ∀ j j', (b j - a).val ≤ (b j' - a).val →
        (b j - a).val / m = (b j' - a).val / m → j = j' := by
      intro j j' hle e
      have hd : (b j' - a).val - (b j - a).val < m := by
        have h1 := Nat.div_add_mod (b j - a).val m
        have h2 := Nat.div_add_mod (b j' - a).val m
        have h3 := Nat.mod_lt (b j' - a).val hm0
        rw [e] at h1
        omega
      have hv : (b j' - b j).val < lb j := by
        have e' : b j' - b j = (b j' - a) - (b j - a) := by ring
        rw [e', ZMod.val_sub hle]
        exact hd.trans_le (hmlb j)
      exact ((hmem' j _).2 hv).symm.trans (hstart j')
    have hTcard : T.card ≤ w / m + 1 := by
      have hmaps : ∀ j ∈ T, (b j - a).val / m ∈ Finset.range (w / m + 1) := fun j hj =>
        Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.div_le_div_right (hTlen j hj).le))
      have hinj : Set.InjOn (fun j => (b j - a).val / m) T := fun j _ j' _ e => by
        rcases le_total (b j - a).val (b j' - a).val with hle | hle
        · exact key j j' hle e
        · exact (key j' j hle e.symm).symm
      simpa using Finset.card_le_card_of_injOn _ hmaps hinj
    have h1 : (Finset.univ.filter fun j : Fin k => ∃ t, (t - a).val < w ∧ cz t = j).card ≤
        w / m + 2 := (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans (by omega))
    have h2 : (((Finset.univ.filter fun j : Fin k => ∃ t, (t - a).val < w ∧ cz t = j).card : ℕ) : ℝ)
        ≤ ((w / m : ℕ) : ℝ) + 2 := by exact_mod_cast h1
    have h3 : ((w / m : ℕ) : ℝ) ≤ (w : ℝ) / m := Nat.cast_div_le
    have h4 : (w : ℝ) / m ≤ w / (κm * ℓ) :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg _) hκℓ hmle
    linarith

/-- A point within cyclic distance `R` of `v` lies in the window of length `2R + 1` starting at
`v − R`. -/
private lemma edgeJoint_window (u v : ZMod L) (R : ℕ) (h : cyclicDist v u ≤ R) :
    (u - (v - R)).val < 2 * R + 1 := by
  unfold cyclicDist at h
  rcases min_le_iff.1 h with h1 | h1
  · have e : u - (v - (R : ZMod L)) = ((R - (v - u).val : ℕ) : ZMod L) := by
      rw [Nat.cast_sub h1, ZMod.natCast_zmod_val]
      ring
    rw [e, ZMod.val_natCast]
    exact lt_of_le_of_lt (Nat.mod_le _ _) (by omega)
  · have e : u - (v - (R : ZMod L)) = (((u - v).val + R : ℕ) : ZMod L) := by
      rw [Nat.cast_add, ZMod.natCast_zmod_val]
      ring
    rw [e, ZMod.val_natCast]
    exact lt_of_le_of_lt (Nat.mod_le _ _) (by omega)

/-- The mass of a scaled ball: `c(B_r(b)) ≤ C₀² ((2r + 1)/κ₋ + 2)²`, from the cell test and the
number of cells meeting a window. -/
private lemma edgeJoint_ball_mass (d : RespData L) (G : CellGrid L) (C₀ κm κp : ℝ)
    (hκ : 0 < κm) (hh0 : 0 < d.h) (hh1 : d.h ≤ 1)
    (hcell : ∀ I, ∑ a ∈ cellSet G I, d.mass a ≤ C₀ ^ 2)
    (hcomp : G.Comparable κm κp (ellOf d)) (b : Site L) (r : ℝ) (hr : 0 ≤ r) :
    ∑ x, (if d.rho b x ≤ r then d.mass x else 0) ≤ C₀ ^ 2 * ((2 * r + 1) / κm + 2) ^ 2 := by
  have hs0 : 0 < Real.sqrt d.h := Real.sqrt_pos.2 hh0
  have hs1 : Real.sqrt d.h ≤ 1 := Real.sqrt_le_one.2 hh1
  have hℓ : ellOf d = 1 / Real.sqrt d.h := rfl
  have hℓ1 : 1 ≤ ellOf d := by rw [hℓ, le_div_iff₀ hs0]; linarith
  have hℓ0 : 0 < ellOf d := by linarith
  have hsℓ : Real.sqrt d.h * ellOf d = 1 := by rw [hℓ]; field_simp
  have hmass0 : ∀ x, 0 ≤ d.mass x := fun x => by unfold RespData.mass; positivity
  obtain ⟨R, hR⟩ : ∃ R : ℕ, ⌊r * ellOf d⌋₊ = R := ⟨_, rfl⟩
  have hRle : (R : ℝ) ≤ r * ellOf d := hR ▸ Nat.floor_le (by positivity)
  obtain ⟨S₁, hS₁⟩ : ∃ S₁ : Finset (Fin G.k₁), S₁ = Finset.univ.filter fun j =>
      ∃ t, (t - (b.1 - R)).val < 2 * R + 1 ∧ G.cx t = j := ⟨_, rfl⟩
  obtain ⟨S₂, hS₂⟩ : ∃ S₂ : Finset (Fin G.k₂), S₂ = Finset.univ.filter fun j =>
      ∃ t, (t - (b.2 - R)).val < 2 * R + 1 ∧ G.cy t = j := ⟨_, rfl⟩
  have hball : ∀ x : Site L, d.rho b x ≤ r → G.cell x ∈ S₁ ×ˢ S₂ := by
    intro x hx
    have h1 : (torusDist b x : ℝ) ≤ r * ellOf d := by
      have h0 : (torusDist b x : ℝ) * Real.sqrt d.h ≤ r := hx
      calc (torusDist b x : ℝ) = (torusDist b x : ℝ) * (Real.sqrt d.h * ellOf d) := by
            rw [hsℓ, mul_one]
        _ = ((torusDist b x : ℝ) * Real.sqrt d.h) * ellOf d := by ring
        _ ≤ r * ellOf d := mul_le_mul_of_nonneg_right h0 hℓ0.le
    have h2 : torusDist b x ≤ R := hR ▸ Nat.le_floor h1
    have h3 : cyclicDist b.1 x.1 ≤ R := (le_max_left _ _).trans h2
    have h4 : cyclicDist b.2 x.2 ≤ R := (le_max_right _ _).trans h2
    rw [Finset.mem_product, hS₁, hS₂]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨⟨x.1, edgeJoint_window x.1 b.1 R h3, rfl⟩, ⟨x.2, edgeJoint_window x.2 b.2 R h4, rfl⟩⟩
  have hcount : ((S₁ ×ˢ S₂).card : ℝ) ≤ ((2 * r + 1) / κm + 2) ^ 2 := by
    rw [Finset.card_product, Nat.cast_mul, sq]
    have e1 := edgeJoint_arc_window hκ hℓ0 hcomp.1 (b.1 - R) (2 * R + 1)
    have e2 := edgeJoint_arc_window hκ hℓ0 hcomp.2 (b.2 - R) (2 * R + 1)
    rw [← hS₁] at e1
    rw [← hS₂] at e2
    have hb : ((2 * R + 1 : ℕ) : ℝ) / (κm * ellOf d) + 2 ≤ (2 * r + 1) / κm + 2 := by
      have h5 : ((2 * R + 1 : ℕ) : ℝ) ≤ (2 * r + 1) * ellOf d := by
        push_cast
        nlinarith
      have h6 : ((2 * R + 1 : ℕ) : ℝ) / (κm * ellOf d) ≤ (2 * r + 1) / κm := by
        rw [div_le_div_iff₀ (by positivity) hκ]
        nlinarith
      linarith
    exact mul_le_mul (e1.trans hb) (e2.trans hb) (Nat.cast_nonneg _) (by positivity)
  calc ∑ x, (if d.rho b x ≤ r then d.mass x else 0)
      ≤ ∑ x, (if G.cell x ∈ S₁ ×ˢ S₂ then d.mass x else 0) := by
        refine Finset.sum_le_sum fun x _ => ?_
        split_ifs with h1 h2 h2
        · exact le_rfl
        · exact absurd (hball x h1) h2
        · exact hmass0 x
        · exact le_rfl
    _ = ∑ I ∈ S₁ ×ˢ S₂, ∑ a ∈ cellSet G I, d.mass a := by
        have e : ∀ x, (if G.cell x ∈ S₁ ×ˢ S₂ then d.mass x else 0) =
            ∑ I ∈ S₁ ×ˢ S₂, (if G.cell x = I then d.mass x else 0) := fun x => by
          rw [Finset.sum_ite_eq]
        simp_rw [e]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun I _ => ?_
        rw [cellSet, Finset.sum_filter]
    _ ≤ ∑ I ∈ S₁ ×ˢ S₂, C₀ ^ 2 :=
        Finset.sum_le_sum fun I _ => hcell I
    _ = ((S₁ ×ˢ S₂).card : ℝ) * C₀ ^ 2 := by simp
    _ ≤ ((2 * r + 1) / κm + 2) ^ 2 * C₀ ^ 2 :=
        mul_le_mul_of_nonneg_right hcount (sq_nonneg _)
    _ = C₀ ^ 2 * ((2 * r + 1) / κm + 2) ^ 2 := by ring

/-- The decay sum `∑_x c_x (1 + ρ_bx)^{−6}` is bounded by the mass of the balls of integer radius
and the series `∑ (j + 1)^{−4}`. -/
private lemma edgeJoint_decay_sum (d : RespData L) (G : CellGrid L) (C₀ κm κp : ℝ)
    (hκ : 0 < κm) (hh0 : 0 < d.h) (hh1 : d.h ≤ 1)
    (hcell : ∀ I, ∑ a ∈ cellSet G I, d.mass a ≤ C₀ ^ 2)
    (hcomp : G.Comparable κm κp (ellOf d)) (b : Site L) :
    ∑ x, d.mass x / (1 + d.rho b x) ^ 6 ≤
      C₀ ^ 2 * ((3 + 2 * κm) / κm) ^ 2 * ∑' j : ℕ, 1 / ((j : ℝ) + 1) ^ 4 := by
  have hmass0 : ∀ x, 0 ≤ d.mass x := fun x => by unfold RespData.mass; positivity
  have hrho0 : ∀ x, 0 ≤ d.rho b x := fun x => by unfold RespData.rho; positivity
  obtain ⟨jx, hjx⟩ : ∃ jx : Site L → ℕ, ∀ x, jx x = ⌊d.rho b x⌋₊ := ⟨_, fun _ => rfl⟩
  have hpt : ∀ x, d.mass x / (1 + d.rho b x) ^ 6 ≤ d.mass x / (1 + (jx x : ℝ)) ^ 6 := by
    intro x
    have h1 : (jx x : ℝ) ≤ d.rho b x := by rw [hjx]; exact Nat.floor_le (hrho0 x)
    have h2 : (1 + (jx x : ℝ)) ^ 6 ≤ (1 + d.rho b x) ^ 6 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 6
    exact div_le_div_of_nonneg_left (hmass0 x) (by positivity) h2
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = Finset.univ.sup jx + 1 := ⟨_, rfl⟩
  have hmaps : ∀ x ∈ (Finset.univ : Finset (Site L)), jx x ∈ Finset.range N := fun x _ =>
    Finset.mem_range.2 (by
      rw [hN]
      exact Nat.lt_succ_of_le (Finset.le_sup (f := jx) (Finset.mem_univ x)))
  have hK : ∀ y : ℕ, (2 * ((y : ℝ) + 1) + 1) / κm + 2 ≤ (3 + 2 * κm) / κm * ((y : ℝ) + 1) := by
    intro y
    have hy : (0 : ℝ) ≤ y := Nat.cast_nonneg _
    rw [div_add' _ _ _ hκ.ne', div_mul_eq_mul_div, div_le_div_iff_of_pos_right hκ]
    nlinarith
  have hfib : ∀ y : ℕ, ∑ x ∈ Finset.univ.filter (fun x => jx x = y),
      d.mass x / (1 + (jx x : ℝ)) ^ 6 ≤
      C₀ ^ 2 * ((3 + 2 * κm) / κm) ^ 2 * (1 / ((y : ℝ) + 1) ^ 4) := by
    intro y
    have h1 : ∑ x ∈ Finset.univ.filter (fun x => jx x = y), d.mass x / (1 + (jx x : ℝ)) ^ 6 =
        (1 / (1 + (y : ℝ)) ^ 6) * ∑ x ∈ Finset.univ.filter (fun x => jx x = y), d.mass x := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [(Finset.mem_filter.1 hx).2]
      ring
    have h2 : ∑ x ∈ Finset.univ.filter (fun x => jx x = y), d.mass x ≤
        ∑ x, (if d.rho b x ≤ (y : ℝ) + 1 then d.mass x else 0) := by
      rw [Finset.sum_filter]
      refine Finset.sum_le_sum fun x _ => ?_
      split_ifs with h3 h4
      · exact le_rfl
      · exfalso
        apply h4
        have : d.rho b x < (jx x : ℝ) + 1 := by rw [hjx]; exact Nat.lt_floor_add_one _
        rw [h3] at this
        linarith
      · exact hmass0 x
      · exact le_rfl
    have h3 := edgeJoint_ball_mass d G C₀ κm κp hκ hh0 hh1 hcell hcomp b ((y : ℝ) + 1)
      (by positivity)
    have h4 : C₀ ^ 2 * ((2 * ((y : ℝ) + 1) + 1) / κm + 2) ^ 2 ≤
        C₀ ^ 2 * (((3 + 2 * κm) / κm) ^ 2 * ((y : ℝ) + 1) ^ 2) := by
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) (hK y) 2
    have h5 : (0 : ℝ) < 1 / (1 + (y : ℝ)) ^ 6 := by positivity
    calc _ = (1 / (1 + (y : ℝ)) ^ 6) * ∑ x ∈ Finset.univ.filter (fun x => jx x = y), d.mass x := h1
      _ ≤ (1 / (1 + (y : ℝ)) ^ 6) * (C₀ ^ 2 * (((3 + 2 * κm) / κm) ^ 2 * ((y : ℝ) + 1) ^ 2)) :=
          mul_le_mul_of_nonneg_left (h2.trans (h3.trans h4)) h5.le
      _ = C₀ ^ 2 * ((3 + 2 * κm) / κm) ^ 2 * (1 / ((y : ℝ) + 1) ^ 4) := by
          field_simp
          ring
  have hsum : Summable (fun j : ℕ => 1 / ((j : ℝ) + 1) ^ 4) := by
    have := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 (by norm_num : 1 < 4))
    simpa [Nat.cast_add, Nat.cast_one] using this
  calc ∑ x, d.mass x / (1 + d.rho b x) ^ 6 ≤ ∑ x, d.mass x / (1 + (jx x : ℝ)) ^ 6 :=
        Finset.sum_le_sum fun x _ => hpt x
    _ = ∑ y ∈ Finset.range N, ∑ x ∈ Finset.univ.filter (fun x => jx x = y),
          d.mass x / (1 + (jx x : ℝ)) ^ 6 := (Finset.sum_fiberwise_of_maps_to hmaps _).symm
    _ ≤ ∑ y ∈ Finset.range N, C₀ ^ 2 * ((3 + 2 * κm) / κm) ^ 2 * (1 / ((y : ℝ) + 1) ^ 4) :=
        Finset.sum_le_sum fun y _ => hfib y
    _ = C₀ ^ 2 * ((3 + 2 * κm) / κm) ^ 2 * ∑ y ∈ Finset.range N, 1 / ((y : ℝ) + 1) ^ 4 := by
        rw [Finset.mul_sum]
    _ ≤ C₀ ^ 2 * ((3 + 2 * κm) / κm) ^ 2 * ∑' j : ℕ, 1 / ((j : ℝ) + 1) ^ 4 :=
        mul_le_mul_of_nonneg_left
          (hsum.sum_le_tsum _ (fun j _ => by positivity)) (by positivity)

/-- `(1 + t)^N ≤ 2^N (1 + t^N)` for `t ≥ 0`. -/
private lemma edgeJoint_pow_split (t : ℝ) (ht : 0 ≤ t) (N : ℕ) :
    (1 + t) ^ N ≤ 2 ^ N * (1 + t ^ N) := by
  rcases le_total t 1 with h | h
  · have h1 : (1 + t) ^ N ≤ 2 ^ N := pow_le_pow_left₀ (by linarith) (by linarith) N
    have h2 : 0 ≤ t ^ N := by positivity
    have h3 : (0 : ℝ) ≤ 2 ^ N := by positivity
    nlinarith
  · have h1 : (1 + t) ^ N ≤ (2 * t) ^ N := pow_le_pow_left₀ (by linarith) (by linarith) N
    rw [mul_pow] at h1
    have h3 : (0 : ℝ) ≤ 2 ^ N := by positivity
    have h4 : (0 : ℝ) ≤ t ^ N := by positivity
    nlinarith

/-- `t^M ≤ 1 + t^N` for `t ≥ 0` and `M ≤ N`. -/
private lemma edgeJoint_pow_le (t : ℝ) (ht : 0 ≤ t) {M N : ℕ} (h : M ≤ N) :
    t ^ M ≤ 1 + t ^ N := by
  rcases le_total t 1 with h1 | h1
  · have := pow_le_one₀ ht h1 (n := M)
    have h2 : 0 ≤ t ^ N := by positivity
    linarith
  · have := pow_le_pow_right₀ h1 h
    linarith

/-- The moment `∑_x c_x (1 + ρ_bx)^p D_bx` is bounded, for `p ≤ k`: Cauchy–Schwarz against the
decay sum, with `J₀ + J_{2n} ≤ C_n`. -/
private lemma edgeJoint_moment (k n : ℕ) (hn : k + 20 ≤ n) (d : RespData L) (G : CellGrid L)
    (C₀ Cn κm κp : ℝ) (hκ : 0 < κm) (hm : 0 < d.m) (hh0 : 0 < d.h)
    (hh1 : d.h ≤ 1) (hy : ∀ a, 0 < d.y a)
    (hcell : ∀ I, ∑ a ∈ cellSet G I, d.mass a ≤ C₀ ^ 2)
    (hcomp : G.Comparable κm κp (ellOf d)) (hJ : d.J 0 + d.J (2 * n) ≤ Cn) (p : ℕ)
    (hp : p ≤ k) (b : Site L) :
    ∑ x, d.mass x * (1 + d.rho b x) ^ p * d.D b x ≤
      (C₀ ^ 2 * ((3 + 2 * κm) / κm) ^ 2 * ∑' j : ℕ, 1 / ((j : ℝ) + 1) ^ 4) *
        (2 ^ (2 * k + 7) * Cn) + 1 := by
  have hmass0 : ∀ x, 0 < d.mass x := fun x => by
    unfold RespData.mass
    have := hy x
    positivity
  have hD0 : ∀ a x, 0 ≤ d.D a x := fun a x => by
    unfold RespData.D
    have := hmass0 a
    have := hmass0 x
    positivity
  have hrho0 : ∀ x, 0 ≤ d.rho b x := fun x => by unfold RespData.rho; positivity
  have hdecay := edgeJoint_decay_sum d G C₀ κm κp hκ hh0 hh1 hcell hcomp b
  -- the weighted second moment of `D`
  have hJ0 : ∑ x, d.mass x * d.D b x ^ 2 ≤ d.J 0 := by
    have e : ∑ x, d.mass x * d.D b x ^ 2 = ∑ x, d.mass x * d.rho b x ^ (2 * 0) * d.D b x ^ 2 := by
      simp
    rw [e]
    exact le_ciSup (f := fun a => ∑ x, d.mass x * d.rho a x ^ (2 * 0) * d.D a x ^ 2)
      (Set.finite_range _).bddAbove b
  have hJ2 : ∑ x, d.mass x * d.rho b x ^ (2 * (2 * n)) * d.D b x ^ 2 ≤ d.J (2 * n) :=
    le_ciSup (f := fun a => ∑ x, d.mass x * d.rho a x ^ (2 * (2 * n)) * d.D a x ^ 2)
      (Set.finite_range _).bddAbove b
  have hpt : ∀ x, (1 + d.rho b x) ^ (2 * p + 6) ≤
      2 ^ (2 * p + 6) * (2 + d.rho b x ^ (2 * (2 * n))) := by
    intro x
    have h1 := edgeJoint_pow_split (d.rho b x) (hrho0 x) (2 * p + 6)
    have h2 := edgeJoint_pow_le (d.rho b x) (hrho0 x) (M := 2 * p + 6) (N := 2 * (2 * n))
      (by omega)
    have h3 : (0 : ℝ) ≤ 2 ^ (2 * p + 6) := by positivity
    nlinarith
  have hE : ∑ x, d.mass x * (1 + d.rho b x) ^ (2 * p + 6) * d.D b x ^ 2 ≤
      2 ^ (2 * k + 7) * Cn := by
    have h1 : ∑ x, d.mass x * (1 + d.rho b x) ^ (2 * p + 6) * d.D b x ^ 2 ≤
        2 ^ (2 * p + 6) * (2 * (∑ x, d.mass x * d.D b x ^ 2) +
          ∑ x, d.mass x * d.rho b x ^ (2 * (2 * n)) * d.D b x ^ 2) := by
      calc ∑ x, d.mass x * (1 + d.rho b x) ^ (2 * p + 6) * d.D b x ^ 2
          ≤ ∑ x, 2 ^ (2 * p + 6) * (2 * (d.mass x * d.D b x ^ 2) +
              d.mass x * d.rho b x ^ (2 * (2 * n)) * d.D b x ^ 2) := by
            refine Finset.sum_le_sum fun x _ => ?_
            have := hpt x
            have h4 : 0 ≤ d.mass x * d.D b x ^ 2 := by have := hmass0 x; positivity
            calc d.mass x * (1 + d.rho b x) ^ (2 * p + 6) * d.D b x ^ 2
                = (d.mass x * d.D b x ^ 2) * (1 + d.rho b x) ^ (2 * p + 6) := by ring
              _ ≤ (d.mass x * d.D b x ^ 2) * (2 ^ (2 * p + 6) * (2 + d.rho b x ^ (2 * (2 * n)))) :=
                  mul_le_mul_of_nonneg_left this h4
              _ = 2 ^ (2 * p + 6) * (2 * (d.mass x * d.D b x ^ 2) +
                    d.mass x * d.rho b x ^ (2 * (2 * n)) * d.D b x ^ 2) := by ring
        _ = 2 ^ (2 * p + 6) * (2 * (∑ x, d.mass x * d.D b x ^ 2) +
              ∑ x, d.mass x * d.rho b x ^ (2 * (2 * n)) * d.D b x ^ 2) := by
            rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
    have h5 : 0 ≤ ∑ x, d.mass x * d.rho b x ^ (2 * (2 * n)) * d.D b x ^ 2 :=
      Finset.sum_nonneg fun x _ => by have := hmass0 x; have := hrho0 x; positivity
    have h6 : (2 : ℝ) ^ (2 * p + 6) ≤ 2 ^ (2 * k + 6) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have h7 : 2 * (∑ x, d.mass x * d.D b x ^ 2) +
        ∑ x, d.mass x * d.rho b x ^ (2 * (2 * n)) * d.D b x ^ 2
        ≤ 2 * Cn := by linarith
    have h8 : (0 : ℝ) ≤ 2 * (∑ x, d.mass x * d.D b x ^ 2) +
        ∑ x, d.mass x * d.rho b x ^ (2 * (2 * n)) * d.D b x ^ 2 := by
      have : 0 ≤ ∑ x, d.mass x * d.D b x ^ 2 :=
        Finset.sum_nonneg fun x _ => by have := hmass0 x; positivity
      linarith
    calc _ ≤ 2 ^ (2 * p + 6) * (2 * (∑ x, d.mass x * d.D b x ^ 2) +
          ∑ x, d.mass x * d.rho b x ^ (2 * (2 * n)) * d.D b x ^ 2) := h1
      _ ≤ 2 ^ (2 * k + 6) * (2 * Cn) :=
          mul_le_mul h6 h7 h8 (by positivity)
      _ = 2 ^ (2 * k + 7) * Cn := by ring
  -- Cauchy–Schwarz
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun x => Real.sqrt (d.mass x) / (1 + d.rho b x) ^ 3)
    (fun x => Real.sqrt (d.mass x) * (1 + d.rho b x) ^ (p + 3) * d.D b x)
  have hfg : ∀ x, Real.sqrt (d.mass x) / (1 + d.rho b x) ^ 3 *
      (Real.sqrt (d.mass x) * (1 + d.rho b x) ^ (p + 3) * d.D b x) =
      d.mass x * (1 + d.rho b x) ^ p * d.D b x := by
    intro x
    have h2 : (1 + d.rho b x) ^ 3 ≠ 0 := by have := hrho0 x; positivity
    have h3 : (1 + d.rho b x) ≠ 0 := by have := hrho0 x; positivity
    obtain ⟨s, hs⟩ : ∃ s, s = Real.sqrt (d.mass x) := ⟨_, rfl⟩
    have h1 : s * s = d.mass x := by rw [hs]; exact Real.mul_self_sqrt (hmass0 x).le
    rw [← hs, ← h1, pow_add]
    field_simp
  have hf2 : ∀ x, (Real.sqrt (d.mass x) / (1 + d.rho b x) ^ 3) ^ 2 =
      d.mass x / (1 + d.rho b x) ^ 6 := by
    intro x
    rw [div_pow, Real.sq_sqrt (hmass0 x).le, ← pow_mul]
  have hg2 : ∀ x, (Real.sqrt (d.mass x) * (1 + d.rho b x) ^ (p + 3) * d.D b x) ^ 2 =
      d.mass x * (1 + d.rho b x) ^ (2 * p + 6) * d.D b x ^ 2 := by
    intro x
    rw [mul_pow, mul_pow, Real.sq_sqrt (hmass0 x).le, ← pow_mul]
    congr 2
    ring
  simp only [hfg, hf2, hg2] at hcs
  set S := ∑ x, d.mass x * (1 + d.rho b x) ^ p * d.D b x with hS
  have hS2 : S ^ 2 ≤ (C₀ ^ 2 * ((3 + 2 * κm) / κm) ^ 2 * ∑' j : ℕ, 1 / ((j : ℝ) + 1) ^ 4) *
      (2 ^ (2 * k + 7) * Cn) := by
    refine hcs.trans (mul_le_mul hdecay hE ?_ ?_)
    · exact Finset.sum_nonneg fun x _ => by
        have := hmass0 x; have := hrho0 x; have := hD0 b x; positivity
    · have : 0 ≤ ∑' j : ℕ, 1 / ((j : ℝ) + 1) ^ 4 := tsum_nonneg fun j => by positivity
      positivity
  nlinarith [sq_nonneg (S - 1)]

/-- The torus distance is at most the side. -/
private lemma edgeJoint_torusDist_le (a x : Site L) : (torusDist a x : ℝ) ≤ L := by
  have h1 : cyclicDist a.1 x.1 ≤ L := (min_le_left _ _).trans (ZMod.val_lt _).le
  have h2 : cyclicDist a.2 x.2 ≤ L := (min_le_left _ _).trans (ZMod.val_lt _).le
  exact_mod_cast max_le h1 h2

/-- The total mass `∑_x c_x ≤ C₁ (1 + hV)`, `V = L²`. -/
private lemma edgeJoint_total_mass (d : RespData L) (G : CellGrid L) (C₀ κm κp : ℝ)
    (hκ : 0 < κm) (hh0 : 0 < d.h) (hh1 : d.h ≤ 1)
    (hcell : ∀ I, ∑ a ∈ cellSet G I, d.mass a ≤ C₀ ^ 2)
    (hcomp : G.Comparable κm κp (ellOf d)) :
    ∑ x, d.mass x ≤ 2 * C₀ ^ 2 * ((2 + 2 * κm) / κm) ^ 2 * (1 + d.h * (L : ℝ) ^ 2) := by
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = (L : ℝ) * Real.sqrt d.h := ⟨_, rfl⟩
  have hs0 : 0 ≤ Real.sqrt d.h := Real.sqrt_nonneg _
  have hu0 : 0 ≤ u := by rw [hu]; positivity
  have hall : ∀ x : Site L, d.rho 0 x ≤ u := by
    intro x
    rw [hu]
    unfold RespData.rho
    exact mul_le_mul_of_nonneg_right (edgeJoint_torusDist_le _ _) hs0
  have h1 := edgeJoint_ball_mass d G C₀ κm κp hκ hh0 hh1 hcell hcomp 0 u hu0
  have e : ∑ x, d.mass x = ∑ x, (if d.rho 0 x ≤ u then d.mass x else 0) :=
    Finset.sum_congr rfl fun x _ => by simp [hall x]
  rw [e]
  refine h1.trans ?_
  have hu2 : u ^ 2 = d.h * (L : ℝ) ^ 2 := by
    rw [hu, mul_pow, Real.sq_sqrt hh0.le]
    ring
  have h2 : (2 * u + 1) / κm + 2 ≤ (2 + 2 * κm) / κm * (1 + u) := by
    rw [div_add' _ _ _ hκ.ne', div_mul_eq_mul_div, div_le_div_iff_of_pos_right hκ]
    nlinarith
  have h3 : ((2 * u + 1) / κm + 2) ^ 2 ≤ ((2 + 2 * κm) / κm) ^ 2 * (2 * (1 + u ^ 2)) := by
    calc ((2 * u + 1) / κm + 2) ^ 2 ≤ ((2 + 2 * κm) / κm * (1 + u)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) h2 2
      _ = ((2 + 2 * κm) / κm) ^ 2 * (1 + u) ^ 2 := by rw [mul_pow]
      _ ≤ ((2 + 2 * κm) / κm) ^ 2 * (2 * (1 + u ^ 2)) :=
          mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (1 - u)]) (sq_nonneg _)
  calc C₀ ^ 2 * ((2 * u + 1) / κm + 2) ^ 2
      ≤ C₀ ^ 2 * (((2 + 2 * κm) / κm) ^ 2 * (2 * (1 + u ^ 2))) :=
        mul_le_mul_of_nonneg_left h3 (sq_nonneg _)
    _ = 2 * C₀ ^ 2 * ((2 + 2 * κm) / κm) ^ 2 * (1 + d.h * (L : ℝ) ^ 2) := by rw [hu2]; ring

/-- `‖C_ab‖² = 𝔪 c_a c_b D_ab`. -/
private lemma edgeJoint_C_sq (d : RespData L) (hmass : ∀ a, 0 < d.mass a) (hm : 0 < d.m)
    (a b : Site L) : ‖d.C a b‖ ^ 2 = d.m * d.mass a * d.mass b * d.D a b := by
  unfold RespData.D
  have := hmass a
  have := hmass b
  field_simp

/-- The moment `∑_{a,x} ρ_ax^p ‖C_ax‖² ≤ 𝔪 (∑_a c_a) C_S` for `p ≤ k`. -/
private lemma edgeJoint_C_moment (k n : ℕ) (hn : k + 20 ≤ n) (d : RespData L) (G : CellGrid L)
    (C₀ Cn κm κp : ℝ) (hκ : 0 < κm) (hm : 0 < d.m) (hh0 : 0 < d.h) (hh1 : d.h ≤ 1)
    (hy : ∀ a, 0 < d.y a)
    (hcell : ∀ I, ∑ a ∈ cellSet G I, d.mass a ≤ C₀ ^ 2)
    (hcomp : G.Comparable κm κp (ellOf d)) (hJ : d.J 0 + d.J (2 * n) ≤ Cn) (p : ℕ)
    (hp : p ≤ k) :
    ∑ a, ∑ x, d.rho a x ^ p * ‖d.C a x‖ ^ 2 ≤ d.m * (∑ a, d.mass a) *
      ((C₀ ^ 2 * ((3 + 2 * κm) / κm) ^ 2 * ∑' j : ℕ, 1 / ((j : ℝ) + 1) ^ 4) *
        (2 ^ (2 * k + 7) * Cn) + 1) := by
  have hmass : ∀ x, 0 < d.mass x := fun x => by
    unfold RespData.mass
    have := hy x
    positivity
  have hrho0 : ∀ a x, 0 ≤ d.rho a x := fun a x => by unfold RespData.rho; positivity
  have hD0 : ∀ a x, 0 ≤ d.D a x := fun a x => by
    unfold RespData.D
    have := hmass a
    have := hmass x
    positivity
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun a _ => ?_
  have h1 : ∑ x, d.rho a x ^ p * ‖d.C a x‖ ^ 2 =
      d.m * d.mass a * ∑ x, d.mass x * d.rho a x ^ p * d.D a x := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [edgeJoint_C_sq d hmass hm a x]
    ring
  have h2 : ∑ x, d.mass x * d.rho a x ^ p * d.D a x ≤
      ∑ x, d.mass x * (1 + d.rho a x) ^ p * d.D a x := by
    refine Finset.sum_le_sum fun x _ => ?_
    have : d.rho a x ^ p ≤ (1 + d.rho a x) ^ p :=
      pow_le_pow_left₀ (hrho0 a x) (by linarith) p
    have := hD0 a x
    have := hmass x
    gcongr
  have h3 := edgeJoint_moment k n hn d G C₀ Cn κm κp hκ hm hh0 hh1 hy hcell hcomp hJ p hp a
  rw [h1]
  have h4 : 0 ≤ d.m * d.mass a := by have := hmass a; positivity
  exact mul_le_mul_of_nonneg_left (h2.trans h3) h4

/-- The weights of the two-copy matrix are nonnegative. -/
private lemma edgeJoint_twoW_nonneg (Y δ : ℝ) (a : Site L → ℝ) (d : RespData L)
    (i : Site L ⊕ Site L) : 0 ≤ twoW Y δ a d i := by
  cases i <;> simp only [twoW, Sum.elim_inl, Sum.elim_inr] <;> exact Real.sqrt_nonneg _

/-- The modulus of an entry of the two-copy matrix. -/
private lemma edgeJoint_T_norm (Y δ : ℝ) (a : Site L → ℝ) (d : RespData L)
    (i j : Site L ⊕ Site L) :
    ‖ctTwo Y δ a d i j‖ =
      twoW Y δ a d i * ‖d.G (twoSite i) (twoSite j)‖ * twoW Y δ a d j := by
  unfold ctTwo
  rw [Matrix.of_apply, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (edgeJoint_twoW_nonneg Y δ a d i),
    Real.norm_of_nonneg (edgeJoint_twoW_nonneg Y δ a d j)]

/-- The modulus of an entry of `C = β[√y]G[√y]`. -/
private lemma edgeJoint_C_norm (d : RespData L) (hβ : 0 ≤ d.β) (a b : Site L) :
    ‖d.C a b‖ = d.β * Real.sqrt (d.y a) * ‖d.G a b‖ * Real.sqrt (d.y b) := by
  unfold RespData.C
  rw [Matrix.of_apply, norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
    Complex.norm_real, Real.norm_of_nonneg hβ, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.norm_of_nonneg (Real.sqrt_nonneg _)]

/-- The active block of the two-copy matrix is `C` in modulus. -/
private lemma edgeJoint_T_inl (Y δ : ℝ) (a : Site L → ℝ) (d : RespData L) (hβ : 0 ≤ d.β)
    (a₁ a₂ : Site L) :
    ‖ctTwo Y δ a d (Sum.inl a₁) (Sum.inl a₂)‖ = ‖d.C a₁ a₂‖ := by
  rw [edgeJoint_T_norm, edgeJoint_C_norm d hβ]
  simp only [twoW, twoSite, Sum.elim_inl, id]
  have h := Real.mul_self_sqrt hβ
  rcases le_or_gt 0 (d.y a₁) with h1 | h1
  · rcases le_or_gt 0 (d.y a₂) with h2 | h2
    · rw [Real.sqrt_mul hβ, Real.sqrt_mul hβ]
      conv_rhs => rw [← h]
      ring
    · rw [Real.sqrt_eq_zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hβ h2.le),
        Real.sqrt_eq_zero_of_nonpos h2.le]
      ring
  · rw [Real.sqrt_eq_zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hβ h1.le),
      Real.sqrt_eq_zero_of_nonpos h1.le]
    ring

/-- The scalars of the regularized state: `𝔪 = 1/γ > 0`, `β = γe^{−s} > 0`, `h = β/𝔪 ∈ (0, 1]`
and `𝔪h = β`. -/
private lemma edgeJoint_scalars (Y E δ γ s : ℝ) (v a : Site L → ℝ) (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    (hs : 0 ≤ s) :
    0 < (ctRegState Y E δ γ s v a (-Complex.I)).m ∧
      0 < (ctRegState Y E δ γ s v a (-Complex.I)).β ∧
      0 < (ctRegState Y E δ γ s v a (-Complex.I)).h ∧
      (ctRegState Y E δ γ s v a (-Complex.I)).h ≤ 1 ∧
      (ctRegState Y E δ γ s v a (-Complex.I)).m * (ctRegState Y E δ γ s v a (-Complex.I)).h =
        (ctRegState Y E δ γ s v a (-Complex.I)).β := by
  have hm : 0 < 1 / γ := one_div_pos.2 hγ
  have hβ : 0 < remVar γ s := mul_pos hγ (Real.exp_pos _)
  have hm1 : 1 ≤ 1 / γ := (one_le_div hγ).2 hγ1
  have hβ1 : remVar γ s ≤ 1 := by
    unfold remVar
    have : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    nlinarith [Real.exp_pos (-s)]
  have em : (ctRegState Y E δ γ s v a (-Complex.I)).m = 1 / γ := by simp only [ctRegState]
  have eβ : (ctRegState Y E δ γ s v a (-Complex.I)).β = remVar γ s := by simp only [ctRegState]
  have eh : (ctRegState Y E δ γ s v a (-Complex.I)).h = remVar γ s / (1 / γ) := by
    rw [RespData.h, em, eβ]
  rw [em, eβ, eh]
  refine ⟨hm, hβ, div_pos hβ hm, (div_le_self hβ.le hm1).trans hβ1, ?_⟩
  field_simp

/-- (40.12) of the bulk paper: `∑_x s_x² H_x² + ‖(1 + ρ)^{k/2} ∘ U‖²_HS ≤ C β V (1 + J)`,
`V = L²`, where the tests hold. -/
theorem edge_joint (q : ℝ) (k n : ℕ) (C₀ Cn κm κp : ℝ) (hq : 0 ≤ q ∧ q < 1)
    (hk : Even k ∧ 12 ≤ k) (hn : k + 20 ≤ n) (hC : 0 < C₀ ∧ 0 < Cn) (hκ : 0 < κm ∧ κm ≤ κp) :
    ∃ Cst : ℝ, 0 < Cst ∧ ∀ (L : ℕ) [NeZero L] (Y E δ γ s env : ℝ) (v a : Site L → ℝ)
      (G : CellGrid L), 0 < Y → 0 < δ → 0 < γ → γ ≤ 1 → 0 ≤ s → (∀ x, 0 ≤ a x) →
      EdgeTests (ctRegState Y E δ γ s v a (-Complex.I)) q env C₀ Cn n G →
      G.Comparable κm κp (ellOf (ctRegState Y E δ γ s v a (-Complex.I))) →
      1 / (ctRegState Y E δ γ s v a (-Complex.I)).h ≤ (L : ℝ) ^ 2 →
      (∑ x, (ctRegState Y E δ γ s v a (-Complex.I)).β *
          (ctRegState Y E δ γ s v a (-Complex.I)).y x ^ 2 *
          ctHsq k (ctRegState Y E δ γ s v a (-Complex.I))
            (ctTwo Y δ a (ctRegState Y E δ γ s v a (-Complex.I))) x) +
        ∑ b, ∑ x, (1 + (ctRegState Y E δ γ s v a (-Complex.I)).rho b x) ^ k *
          ‖ctTwo Y δ a (ctRegState Y E δ γ s v a (-Complex.I)) (Sum.inr b) (Sum.inl x)‖ ^ 2 ≤
      Cst * (ctRegState Y E δ γ s v a (-Complex.I)).β * (L : ℝ) ^ 2 *
        (1 + ctJ k (ctRegState Y E δ γ s v a (-Complex.I))
          (ctTwo Y δ a (ctRegState Y E δ γ s v a (-Complex.I)))) := by
  have _hq := hq
  have _hk := hk
  obtain ⟨C₁, hC₁⟩ : ∃ C₁ : ℝ, C₁ = 2 * C₀ ^ 2 * ((2 + 2 * κm) / κm) ^ 2 := ⟨_, rfl⟩
  obtain ⟨CS, hCS⟩ : ∃ CS : ℝ, CS = (C₀ ^ 2 * ((3 + 2 * κm) / κm) ^ 2 *
      ∑' j : ℕ, 1 / ((j : ℝ) + 1) ^ 4) * (2 ^ (2 * k + 7) * Cn) + 1 := ⟨_, rfl⟩
  have hC₀ := hC.1
  have hCn := hC.2
  have hκm := hκ.1
  have hC₁0 : 0 < C₁ := by rw [hC₁]; positivity
  have hT0 : 0 ≤ ∑' j : ℕ, 1 / ((j : ℝ) + 1) ^ 4 := tsum_nonneg fun j => by positivity
  have hCS1 : 1 ≤ CS := by
    rw [hCS]
    have : 0 ≤ (C₀ ^ 2 * ((3 + 2 * κm) / κm) ^ 2 * ∑' j : ℕ, 1 / ((j : ℝ) + 1) ^ 4) *
      (2 ^ (2 * k + 7) * Cn) := by positivity
    linarith
  have hCS0 : 0 < CS := by linarith
  have h2k : (0 : ℝ) < 2 ^ k := by positivity
  obtain ⟨K1, hK1⟩ : ∃ K1 : ℝ, K1 = (1 + 2 ^ k + CS) * (2 * C₁) := ⟨_, rfl⟩
  have hK10 : 0 < K1 := by rw [hK1]; positivity
  refine ⟨K1 + (1 + 2 ^ k), by positivity, ?_⟩
  intro L _ Y E δ γ s env v a G hY hδ hγ hγ1 hs ha htests hcomp hhV
  obtain ⟨d, hd⟩ : ∃ d : RespData L, d = ctRegState Y E δ γ s v a (-Complex.I) := ⟨_, rfl⟩
  obtain ⟨hm, hβ, hh0, hh1, hhm⟩ := edgeJoint_scalars Y E δ γ s v a hγ hγ1 hs
  have hcol := (ct_full Y E δ γ s v a hY hδ hγ ha).2.2.2.2
  rw [← hd] at htests hcomp hhV hm hβ hh0 hh1 hhm hcol ⊢
  obtain ⟨-, hyenv, hcell, hJ, -⟩ := htests
  have hy : ∀ x, 0 < d.y x := fun x => (hyenv x).1
  have hmass : ∀ x, 0 < d.mass x := fun x => by
    unfold RespData.mass
    have := hy x
    positivity
  have htot := edgeJoint_total_mass d G C₀ κm κp hκm hh0 hh1 hcell hcomp
  rw [← hC₁] at htot
  have hmom : ∑ a', ∑ x, d.rho a' x ^ k * ‖d.C a' x‖ ^ 2 ≤
      d.m * (∑ a', d.mass a') * CS := by
    rw [hCS]
    exact edgeJoint_C_moment k n hn d G C₀ Cn κm κp hκm hm hh0 hh1 hy hcell hcomp hJ k le_rfl
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = ∑ a', d.mass a' := ⟨_, rfl⟩
  obtain ⟨Vr, hVr⟩ : ∃ Vr : ℝ, Vr = (L : ℝ) ^ 2 := ⟨_, rfl⟩
  have hL0 : (0 : ℝ) < L := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L)
  have hVr0 : 0 < Vr := by rw [hVr]; positivity
  rw [← hM] at htot hmom
  rw [← hVr] at htot hhV
  rw [← hVr]
  have hM0 : 0 ≤ M := by
    rw [hM]
    exact Finset.sum_nonneg fun x _ => (hmass x).le
  have hV1 : 1 ≤ d.h * Vr := by
    rw [div_le_iff₀ hh0] at hhV
    linarith
  -- the three sums of the unit-block entries
  obtain ⟨Wsum, hW⟩ : ∃ W : ℝ, W = ∑ b, ∑ x, d.rho b x ^ k *
      ‖ctTwo Y δ a d (Sum.inr b) (Sum.inl x)‖ ^ 2 := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = ∑ b, ∑ x, ‖ctTwo Y δ a d (Sum.inr b) (Sum.inl x)‖ ^ 2 :=
    ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = ∑ a', ∑ x, d.rho a' x ^ k * ‖d.C a' x‖ ^ 2 := ⟨_, rfl⟩
  rw [← hA] at hmom
  have hm_mass : ∀ x, d.m * d.mass x = d.β * d.y x ^ 2 := fun x => by
    unfold RespData.mass
    rw [← hhm]
    ring
  have hS0 : ∑ x, d.β * d.y x ^ 2 = d.m * M := by
    rw [hM, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => (hm_mass x).symm
  have hW0 : 0 ≤ Wsum := by
    rw [hW]
    exact Finset.sum_nonneg fun b _ => Finset.sum_nonneg fun x _ => by
      have : 0 ≤ d.rho b x := by unfold RespData.rho; positivity
      positivity
  -- the first sum splits as `S0 + A + W`
  have hH : ∑ x, d.β * d.y x ^ 2 * ctHsq k d (ctTwo Y δ a d) x =
      (∑ x, d.β * d.y x ^ 2) + (A + Wsum) := by
    have h1 : ∀ x, d.β * d.y x ^ 2 * ctHsq k d (ctTwo Y δ a d) x =
        d.β * d.y x ^ 2 + ((∑ a', d.rho a' x ^ k * ‖d.C a' x‖ ^ 2) +
          ∑ b, d.rho b x ^ k * ‖ctTwo Y δ a d (Sum.inr b) (Sum.inl x)‖ ^ 2) := by
      intro x
      have hne : d.β * d.y x ^ 2 ≠ 0 := by have := hy x; positivity
      unfold ctHsq
      rw [Fintype.sum_sum_type]
      simp only [twoSite, Sum.elim_inl, Sum.elim_inr, id]
      simp_rw [edgeJoint_T_inl Y δ a d hβ.le]
      rw [mul_add, mul_one, ← mul_assoc, mul_inv_cancel₀ hne, one_mul]
    simp_rw [h1]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hA, hW]
    rw [Finset.sum_comm (f := fun x a' => d.rho a' x ^ k * ‖d.C a' x‖ ^ 2),
      Finset.sum_comm (f := fun x b => d.rho b x ^ k *
        ‖ctTwo Y δ a d (Sum.inr b) (Sum.inl x)‖ ^ 2)]
  -- the second sum
  have hB2 : ∑ b, ∑ x, (1 + d.rho b x) ^ k *
      ‖ctTwo Y δ a d (Sum.inr b) (Sum.inl x)‖ ^ 2 ≤ 2 ^ k * (Q + Wsum) := by
    rw [hQ, hW, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun b _ => ?_
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    have hr0 : 0 ≤ d.rho b x := by unfold RespData.rho; positivity
    have h1 := edgeJoint_pow_split (d.rho b x) hr0 k
    have h2 : 0 ≤ ‖ctTwo Y δ a d (Sum.inr b) (Sum.inl x)‖ ^ 2 := by positivity
    calc (1 + d.rho b x) ^ k * ‖ctTwo Y δ a d (Sum.inr b) (Sum.inl x)‖ ^ 2
        ≤ (2 ^ k * (1 + d.rho b x ^ k)) * ‖ctTwo Y δ a d (Sum.inr b) (Sum.inl x)‖ ^ 2 :=
          mul_le_mul_of_nonneg_right h1 h2
      _ = 2 ^ k * (‖ctTwo Y δ a d (Sum.inr b) (Sum.inl x)‖ ^ 2 +
            d.rho b x ^ k * ‖ctTwo Y δ a d (Sum.inr b) (Sum.inl x)‖ ^ 2) := by ring
  have hQS : Q ≤ ∑ x, d.β * d.y x ^ 2 := by
    rw [hQ, Finset.sum_comm]
    refine Finset.sum_le_sum fun x _ => ?_
    have h2 := hcol x
    rw [Fintype.sum_sum_type] at h2
    have h3 : 0 ≤ ∑ a', ‖ctTwo Y δ a d (Sum.inl a') (Sum.inl x)‖ ^ 2 :=
      Finset.sum_nonneg fun b _ => by positivity
    linarith
  -- the total mass
  have hmM : d.m * M ≤ 2 * C₁ * (d.β * Vr) := by
    have h1 : M ≤ C₁ * (2 * (d.h * Vr)) := by
      calc M ≤ C₁ * (1 + d.h * Vr) := htot
        _ ≤ C₁ * (2 * (d.h * Vr)) := mul_le_mul_of_nonneg_left (by linarith) hC₁0.le
    calc d.m * M ≤ d.m * (C₁ * (2 * (d.h * Vr))) := mul_le_mul_of_nonneg_left h1 hm.le
      _ = 2 * C₁ * (d.β * Vr) := by rw [← hhm]; ring
  -- the mixed moment
  have hJ0 : 0 ≤ ctJ k d (ctTwo Y δ a d) := by
    unfold ctJ
    rw [← hVr, ← hW]
    positivity
  have hJW : ctJ k d (ctTwo Y δ a d) * (d.β * Vr) = Wsum := by
    unfold ctJ
    rw [← hVr, ← hW]
    exact div_mul_cancel₀ _ (mul_pos hβ hVr0).ne'
  have hβV : 0 < d.β * Vr := mul_pos hβ hVr0
  rw [hH]
  have e1 : (∑ x, d.β * d.y x ^ 2) + (A + Wsum) + ∑ b, ∑ x, (1 + d.rho b x) ^ k *
      ‖ctTwo Y δ a d (Sum.inr b) (Sum.inl x)‖ ^ 2 ≤
      (d.m * M) * (1 + CS + 2 ^ k) + (1 + 2 ^ k) * Wsum := by
    have : d.m * M * CS ≥ A := by linarith
    nlinarith [hB2, hQS, hS0, hmom]
  have e2 : (d.m * M) * (1 + CS + 2 ^ k) ≤ K1 * (d.β * Vr) := by
    rw [hK1]
    calc (d.m * M) * (1 + CS + 2 ^ k) ≤ (2 * C₁ * (d.β * Vr)) * (1 + CS + 2 ^ k) :=
          mul_le_mul_of_nonneg_right hmM (by positivity)
      _ = (1 + 2 ^ k + CS) * (2 * C₁) * (d.β * Vr) := by ring
  have e3 : (1 + 2 ^ k) * Wsum = (1 + 2 ^ k) * (ctJ k d (ctTwo Y δ a d)) * (d.β * Vr) := by
    rw [← hJW]
    ring
  have e4 : 0 ≤ K1 * (d.β * Vr) * ctJ k d (ctTwo Y δ a d) := by positivity
  have e5 : 0 ≤ (1 + 2 ^ k) * (d.β * Vr) := by positivity
  calc _ ≤ (d.m * M) * (1 + CS + 2 ^ k) + (1 + 2 ^ k) * Wsum := e1
    _ ≤ K1 * (d.β * Vr) + (1 + 2 ^ k) * (ctJ k d (ctTwo Y δ a d)) * (d.β * Vr) := by
        rw [← e3]; linarith
    _ ≤ (K1 + (1 + 2 ^ k)) * d.β * Vr * (1 + ctJ k d (ctTwo Y δ a d)) := by
        nlinarith [e4, e5]

end AndersonEdge.Current
