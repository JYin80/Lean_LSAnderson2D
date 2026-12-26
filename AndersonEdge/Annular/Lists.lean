module

public import AndersonEdge.Annular.Sample
public import AndersonEdge.Annular.Lemma20

/-!
# The lists of the returns

The deterministic candidate sets of §21.6.1 and §25.2 [sub:common-path-2], and the lists of the
physical return and of the late return (§43.4 [sub:joint-4]).
-/

@[expose] public section

noncomputable section

namespace AndersonEdge.Annular

/-! ### Distances and balls on the torus -/

section Torus

variable {N : ℕ} [NeZero N]

/-- The cyclic distance is the size of the centred difference. -/
private lemma lists_cyc_eq (x y : ZMod N) : cyclicDist x y = (x - y).valMinAbs.natAbs := by
  rw [cyclicDist, ZMod.valMinAbs_natAbs_eq_min, ← neg_sub x y, ZMod.neg_val]
  split_ifs with h
  · simp [h]
  · rfl

/-- The triangle inequality of the cyclic distance. -/
private lemma lists_cyc_tri (a b c : ZMod N) :
    cyclicDist a c ≤ cyclicDist a b + cyclicDist b c := by
  simp only [lists_cyc_eq]
  have h := ZMod.natAbs_valMinAbs_add_le (a - b) (b - c)
  rw [sub_add_sub_cancel] at h
  exact h.trans (Int.natAbs_add_le _ _)

/-- The triangle inequality at mesh `h`. -/
private lemma lists_tri {h : ℝ} (hh : 0 ≤ h) (x y z : Site N) :
    h * torusDist x z ≤ h * torusDist x y + h * torusDist y z := by
  have h1 : torusDist x z ≤ torusDist x y + torusDist y z :=
    max_le ((lists_cyc_tri x.1 y.1 z.1).trans (add_le_add (le_max_left _ _) (le_max_left _ _)))
      ((lists_cyc_tri x.2 y.2 z.2).trans (add_le_add (le_max_right _ _) (le_max_right _ _)))
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast h1) hh

omit [NeZero N] in
/-- The max distance is symmetric. -/
private lemma lists_dist_comm (x y : Site N) : torusDist x y = torusDist y x := by
  simp only [torusDist, cyclicDist, min_comm]

omit [NeZero N] in
/-- A site is at distance zero from itself. -/
private lemma lists_dist_self (x : Site N) : torusDist x x = 0 := by
  simp [torusDist, cyclicDist]

omit [NeZero N] in
/-- A step of `m` to either side has cyclic length at most `m`. -/
private lemma lists_cyc_step (s : ZMod N) (m : ℕ) :
    cyclicDist s (s + (m : ZMod N)) ≤ m ∧ cyclicDist s (s - (m : ZMod N)) ≤ m := by
  have h : (m : ZMod N).val ≤ m := by
    rw [ZMod.val_natCast]
    exact Nat.mod_le _ _
  constructor
  · refine (min_le_right _ _).trans ?_
    rwa [add_sub_cancel_left]
  · refine (min_le_left _ _).trans ?_
    rwa [sub_sub_cancel]

/-- A cyclic ball of `J` bonds has at most `2J + 1` residues. -/
private lemma lists_arc_le (s : ZMod N) (J : ℕ) :
    (Finset.univ.filter fun t : ZMod N => cyclicDist s t ≤ J).card ≤ 2 * J + 1 := by
  have hsub : (Finset.univ.filter fun t : ZMod N => cyclicDist s t ≤ J) ⊆
      (Finset.range (2 * J + 1)).image fun k : ℕ => s - (J : ZMod N) + (k : ZMod N) := by
    intro t ht
    have hd := (Finset.mem_filter.1 ht).2
    rw [lists_cyc_eq] at hd
    obtain ⟨m, hm⟩ : ∃ m : ℤ, (s - t).valMinAbs = m := ⟨_, rfl⟩
    rw [hm] at hd
    have e : (m : ZMod N) = s - t := by rw [← hm, ZMod.coe_valMinAbs]
    obtain ⟨k, hk⟩ : ∃ k : ℕ, (k : ℤ) = J - m := ⟨(J - m).toNat, by omega⟩
    rw [Finset.mem_image]
    refine ⟨k, Finset.mem_range.2 (by omega), ?_⟩
    have e' : (k : ZMod N) = (J : ZMod N) - (m : ZMod N) := by
      have := congrArg (fun z : ℤ => (z : ZMod N)) hk
      simpa using this
    rw [e', e]
    ring
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (Finset.card_range _).le)

/-- A cyclic ball of `J` bonds has at least `min (2J + 1) N` residues. -/
private lemma lists_arc_ge (s : ZMod N) (J : ℕ) :
    min (2 * J + 1) N ≤ (Finset.univ.filter fun t : ZMod N => cyclicDist s t ≤ J).card := by
  have h := Finset.card_le_card_of_injOn (s := Finset.range (min (2 * J + 1) N))
    (t := Finset.univ.filter fun t : ZMod N => cyclicDist s t ≤ J)
    (fun k : ℕ => s - (J : ZMod N) + (k : ZMod N)) (fun k hk => ?_) (fun k hk k' hk' e => ?_)
  · simpa using h
  · have hk' : k < 2 * J + 1 := lt_of_lt_of_le (Finset.mem_range.1 hk) (min_le_left _ _)
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    rcases le_total k J with h | h
    · have e : s - (J : ZMod N) + (k : ZMod N) = s - ((J - k : ℕ) : ZMod N) := by
        rw [Nat.cast_sub h]
        ring
      beta_reduce
      rw [e]
      exact (lists_cyc_step s _).2.trans (Nat.sub_le _ _)
    · have e : s - (J : ZMod N) + (k : ZMod N) = s + ((k - J : ℕ) : ZMod N) := by
        rw [Nat.cast_sub h]
        ring
      beta_reduce
      rw [e]
      exact (lists_cyc_step s _).1.trans (by omega)
  · have h1 : k < N := lt_of_lt_of_le (Finset.mem_range.1 hk) (min_le_right _ _)
    have h2 : k' < N := lt_of_lt_of_le (Finset.mem_range.1 hk') (min_le_right _ _)
    have := congrArg ZMod.val (add_left_cancel e)
    rwa [ZMod.val_natCast_of_lt h1, ZMod.val_natCast_of_lt h2] at this

/-- The mass of a ball from above, with mass `h²` per site. -/
private lemma lists_ball_le (x : Site N) {h r : ℝ} (hh : 0 < h) (hr : 0 ≤ r) :
    h ^ 2 * ((Finset.univ.filter fun y : Site N => h * torusDist x y ≤ r).card : ℝ) ≤
      (2 * r + h) ^ 2 := by
  set J : ℕ := ⌊r / h⌋₊ with hJ
  have hsub : (Finset.univ.filter fun y : Site N => h * torusDist x y ≤ r) ⊆
      (Finset.univ.filter fun t : ZMod N => cyclicDist x.1 t ≤ J) ×ˢ
        (Finset.univ.filter fun t : ZMod N => cyclicDist x.2 t ≤ J) := by
    intro y hy
    have hy' := (Finset.mem_filter.1 hy).2
    have h1 : torusDist x y ≤ J := Nat.le_floor (by rwa [le_div_iff₀ hh, mul_comm])
    exact Finset.mem_product.2
      ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, (le_max_left _ _).trans h1⟩,
        Finset.mem_filter.2 ⟨Finset.mem_univ _, (le_max_right _ _).trans h1⟩⟩
  have h2 := ((Finset.card_le_card hsub).trans (Finset.card_product _ _).le).trans
    (Nat.mul_le_mul (lists_arc_le x.1 J) (lists_arc_le x.2 J))
  have h3 : h * J ≤ r := by
    rw [mul_comm, ← le_div_iff₀ hh]
    exact Nat.floor_le (by positivity)
  have h4 : ((Finset.univ.filter fun y : Site N => h * torusDist x y ≤ r).card : ℝ) ≤
      (2 * J + 1) * (2 * J + 1) := by exact_mod_cast h2
  calc _ ≤ h ^ 2 * ((2 * (J : ℝ) + 1) * (2 * J + 1)) := by gcongr
    _ = (2 * (h * J) + h) ^ 2 := by ring
    _ ≤ (2 * r + h) ^ 2 := by gcongr

/-- The mass of a ball of radius at most one from below, on a square of side at least one. -/
private lemma lists_ball_ge (x : Site N) {h σ : ℝ} (hh : 0 < h) (hR : 1 ≤ h * N) (hσ : 0 ≤ σ)
    (hσ1 : σ ≤ 1) :
    σ ^ 2 ≤ h ^ 2 * ((Finset.univ.filter fun y : Site N => h * torusDist x y ≤ σ).card : ℝ) := by
  set J : ℕ := ⌊σ / h⌋₊ with hJ
  have h3 : h * J ≤ σ := by
    rw [mul_comm, ← le_div_iff₀ hh]
    exact Nat.floor_le (by positivity)
  have h4 : σ < h * (J + 1) := by
    have := Nat.lt_floor_add_one (σ / h)
    rwa [← hJ, div_lt_iff₀ hh, mul_comm] at this
  have hsub : (Finset.univ.filter fun t : ZMod N => cyclicDist x.1 t ≤ J) ×ˢ
      (Finset.univ.filter fun t : ZMod N => cyclicDist x.2 t ≤ J) ⊆
      Finset.univ.filter fun y : Site N => h * torusDist x y ≤ σ := by
    intro y hy
    obtain ⟨h1, h2⟩ := Finset.mem_product.1 hy
    have h5 : torusDist x y ≤ J := max_le (Finset.mem_filter.1 h1).2 (Finset.mem_filter.1 h2).2
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _,
      (mul_le_mul_of_nonneg_left (by exact_mod_cast h5) hh.le).trans h3⟩
  have h6 : min (2 * J + 1) N * min (2 * J + 1) N ≤
      (Finset.univ.filter fun y : Site N => h * torusDist x y ≤ σ).card :=
    (Nat.mul_le_mul (lists_arc_ge x.1 J) (lists_arc_ge x.2 J)).trans
      ((Finset.card_product _ _).ge.trans (Finset.card_le_card hsub))
  have h7 : σ ≤ h * (min (2 * J + 1) N : ℕ) := by
    rcases le_total (2 * J + 1) N with hm | hm
    · rw [min_eq_left hm]
      push_cast
      have : 0 ≤ h * J := by positivity
      linarith
    · rw [min_eq_right hm]
      exact hσ1.trans hR
  have h8 : ((min (2 * J + 1) N : ℕ) : ℝ) * (min (2 * J + 1) N : ℕ) ≤
      ((Finset.univ.filter fun y : Site N => h * torusDist x y ≤ σ).card : ℝ) := by
    exact_mod_cast h6
  calc σ ^ 2 ≤ (h * (min (2 * J + 1) N : ℕ)) ^ 2 := pow_le_pow_left₀ hσ h7 2
    _ = h ^ 2 * (((min (2 * J + 1) N : ℕ) : ℝ) * (min (2 * J + 1) N : ℕ)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h8 (sq_nonneg h)

/-- A maximal set of sites of `B` with mutual distances above `s` is within `s` of all of `B`. -/
private lemma lists_net {h s : ℝ} (hs : 0 ≤ s) (B : Finset (Site N)) :
    ∃ Z ⊆ B, (∀ z ∈ Z, ∀ z' ∈ Z, z ≠ z' → s < h * torusDist z z') ∧
      ∀ y ∈ B, ∃ z ∈ Z, h * torusDist z y ≤ s := by
  classical
  obtain ⟨Z, hZ, hmax⟩ := Finset.exists_max_image
    (B.powerset.filter fun Z => ∀ z ∈ Z, ∀ z' ∈ Z, z ≠ z' → s < h * torusDist z z')
    Finset.card ⟨∅, by simp⟩
  obtain ⟨hZB, hsep⟩ := Finset.mem_filter.1 hZ
  rw [Finset.mem_powerset] at hZB
  refine ⟨Z, hZB, hsep, fun y hy => ?_⟩
  by_contra hcon
  push Not at hcon
  have hyZ : y ∉ Z := fun hyZ => by
    have := hcon y hyZ
    rw [lists_dist_self, Nat.cast_zero, mul_zero] at this
    linarith
  have hins : insert y Z ∈ B.powerset.filter fun Z =>
      ∀ z ∈ Z, ∀ z' ∈ Z, z ≠ z' → s < h * torusDist z z' := by
    refine Finset.mem_filter.2
      ⟨Finset.mem_powerset.2 (Finset.insert_subset hy hZB), fun z hz z' hz' hne => ?_⟩
    rcases Finset.mem_insert.1 hz with e | hz <;> rcases Finset.mem_insert.1 hz' with e' | hz'
    · exact absurd (e.trans e'.symm) hne
    · rw [e, lists_dist_comm]
      exact hcon z' hz'
    · rw [e']
      exact hcon z hz
    · exact hsep z hz z' hz' hne
  have := hmax _ hins
  rw [Finset.card_insert_of_notMem hyZ] at this
  omega

end Torus

/-! ### The candidates and the lists -/

/-- The candidate sets of §21.6.1 at radius `ρ` on the ball of radius `t` about `a`, fixed before
the field: at most `C (t/ρ)²` unions of cells of mass at least `c ρ²`; every site of the ball is in
a candidate inside its ball of radius `ρ`. A cell is a fibre of `cell`; cells of one site are
allowed. -/
theorem candidates : ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ (N : ℕ) [NeZero N] (h ρ t : ℝ) (a : Site N)
    (cell : Site N → ℕ), 0 < h → 1 ≤ h * N → 0 < ρ → ρ ≤ 1 → 1 ≤ t →
    (∀ x y, cell x = cell y → h * torusDist x y ≤ ρ / 8) → ∃ 𝒮 : Finset (Finset (Site N)),
      (𝒮.card : ℝ) ≤ C * (t / ρ) ^ 2 ∧
      (∀ S ∈ 𝒮, c * ρ ^ 2 ≤ h ^ 2 * S.card ∧ ∀ x ∈ S, ∀ y, cell x = cell y → y ∈ S) ∧
      ∀ y, h * torusDist a y ≤ t → ∃ S ∈ 𝒮, y ∈ S ∧ ∀ x ∈ S, h * torusDist y x ≤ ρ := by
  refine ⟨1296, 1 / 4, by norm_num, by norm_num,
    fun N _ h ρ t a cell hh hN hρ hρ1 ht hcell => ?_⟩
  classical
  obtain ⟨Z, hZB, hsep, hcov⟩ := lists_net (h := h) (s := ρ / 8) (by positivity)
    (Finset.univ.filter fun y : Site N => h * torusDist a y ≤ t)
  obtain ⟨S, hS⟩ : ∃ S : Site N → Finset (Site N), ∀ z y,
      y ∈ S z ↔ ∃ x, h * torusDist z x ≤ ρ / 2 ∧ cell x = cell y :=
    ⟨fun z => Finset.univ.filter fun y => ∃ x, h * torusDist z x ≤ ρ / 2 ∧ cell x = cell y,
      fun z y => by simp⟩
  refine ⟨Z.image S, ?_, fun T hT => ?_, fun y hy => ?_⟩
  · have htρ : 1 ≤ t / ρ := (one_le_div hρ).2 (hρ1.trans ht)
    have e : 1296 * (t / ρ) ^ 2 = 1296 * t ^ 2 / ρ ^ 2 := by ring
    refine le_trans (Nat.cast_le.2 Finset.card_image_le) ?_
    rcases le_or_gt h (ρ / 8) with hcase | hcase
    · have hdisj : (Z : Set (Site N)).PairwiseDisjoint fun z =>
          Finset.univ.filter fun w : Site N => h * torusDist z w ≤ ρ / 16 := by
        intro z hz z' hz' hne
        refine Finset.disjoint_left.2 fun w hw hw' => ?_
        have h1 := (Finset.mem_filter.1 hw).2
        have h2 := (Finset.mem_filter.1 hw').2
        have h3 := lists_tri hh.le z w z'
        rw [lists_dist_comm w z'] at h3
        have h4 := hsep z hz z' hz' hne
        linarith
      have hsub : (Z.biUnion fun z =>
          Finset.univ.filter fun w : Site N => h * torusDist z w ≤ ρ / 16) ⊆
          Finset.univ.filter fun w : Site N => h * torusDist a w ≤ t + ρ / 16 := by
        intro w hw
        obtain ⟨z, hz, hw⟩ := Finset.mem_biUnion.1 hw
        have h1 := (Finset.mem_filter.1 hw).2
        have h2 := (Finset.mem_filter.1 (hZB hz)).2
        have h3 := lists_tri hh.le a z w
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, by linarith⟩
      have hsum := (Finset.card_biUnion hdisj).symm.trans_le (Finset.card_le_card hsub)
      have h1 : (Z.card : ℝ) * (ρ / 16) ^ 2 ≤ h ^ 2 *
          ((Finset.univ.filter fun w : Site N => h * torusDist a w ≤ t + ρ / 16).card : ℝ) := by
        have h2 := Finset.card_nsmul_le_sum Z (fun z => h ^ 2 *
          ((Finset.univ.filter fun w : Site N => h * torusDist z w ≤ ρ / 16).card : ℝ))
          ((ρ / 16) ^ 2) fun z _ => lists_ball_ge z hh hN (by positivity) (by linarith)
        rw [nsmul_eq_mul, ← Finset.mul_sum] at h2
        exact h2.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hsum) (sq_nonneg h))
      have h3 := lists_ball_le a hh (r := t + ρ / 16) (by positivity)
      have h4 : (2 * (t + ρ / 16) + h) ^ 2 ≤ (9 / 4 * t) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (by linarith) 2
      have h5 := h1.trans (h3.trans h4)
      rw [e, le_div_iff₀ (by positivity)]
      nlinarith
    · have h1 := lists_ball_le a hh (r := t) (by linarith)
      have h2 : (Z.card : ℝ) ≤
          ((Finset.univ.filter fun y : Site N => h * torusDist a y ≤ t).card : ℝ) :=
        Nat.cast_le.2 (Finset.card_le_card hZB)
      have h3 : 2 * t + h ≤ h * (17 * (t / ρ)) := by
        have h4 : t ≤ h * (8 * (t / ρ)) := by
          have h5 : ρ / 8 * (8 * (t / ρ)) = t := by field_simp
          exact h5.symm.trans_le (mul_le_mul_of_nonneg_right hcase.le (by positivity))
        have h6 : h * 1 ≤ h * (t / ρ) := mul_le_mul_of_nonneg_left htρ hh.le
        linarith
      have h7 : h ^ 2 * (Z.card : ℝ) ≤ h ^ 2 * (17 * (t / ρ)) ^ 2 := by
        refine (mul_le_mul_of_nonneg_left h2 (sq_nonneg h)).trans (h1.trans ?_)
        rw [← mul_pow]
        exact pow_le_pow_left₀ (by positivity) h3 2
      refine (le_of_mul_le_mul_left h7 (by positivity)).trans ?_
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)
  · obtain ⟨z, _, rfl⟩ := Finset.mem_image.1 hT
    refine ⟨?_, fun x hx y hxy => ?_⟩
    · have hsub : (Finset.univ.filter fun y : Site N => h * torusDist z y ≤ ρ / 2) ⊆ S z :=
        fun y hy => (hS z y).2 ⟨y, (Finset.mem_filter.1 hy).2, rfl⟩
      have h1 := lists_ball_ge z hh hN (σ := ρ / 2) (by positivity) (by linarith)
      have e : 1 / 4 * ρ ^ 2 = (ρ / 2) ^ 2 := by ring
      rw [e]
      exact h1.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.2 (Finset.card_le_card hsub))
        (sq_nonneg h))
    · obtain ⟨w, hw, hwx⟩ := (hS z x).1 hx
      exact (hS z y).2 ⟨w, hw, hwx.trans hxy⟩
  · obtain ⟨z, hz, hzy⟩ := hcov y (Finset.mem_filter.2 ⟨Finset.mem_univ _, hy⟩)
    refine ⟨S z, Finset.mem_image_of_mem _ hz, (hS z y).2 ⟨y, by linarith, rfl⟩, fun x hx => ?_⟩
    obtain ⟨w, hw, hwx⟩ := (hS z x).1 hx
    have h1 := hcell w x hwx
    have h2 := lists_tri hh.le y z x
    have h3 := lists_tri hh.le z w x
    rw [lists_dist_comm y z] at h2
    linarith

/-- A permitted list (§21.6.1): `k` sets with `|v| ≥ θ`, each in a ball of radius `1/10`, with
separations at least `5 |l - l'|`, at distance at least two from the source `z` and from `z'`. -/
structure ListOK {N : ℕ} [NeZero N] (h θ : ℝ) (z z' : Site N) (v : Site N → ℂ) (k : ℕ)
    (S : ℕ → Finset (Site N)) : Prop where
  /-- The lower bound of the modulus. -/
  low : ∀ l < k, ∀ x ∈ S l, θ ≤ ‖v x‖
  /-- The radius of each set. -/
  radius : ∀ l < k, ∃ y, ∀ x ∈ S l, h * torusDist y x ≤ 1 / 10
  /-- The separation of two sets. -/
  separate : ∀ l < k, ∀ l' < k, l ≠ l' → ∀ x ∈ S l, ∀ x' ∈ S l',
    5 * |(l : ℝ) - l'| ≤ h * torusDist x x'
  /-- The distance from the source and from the second site. -/
  source : ∀ l < k, ∀ x ∈ S l, 2 ≤ h * torusDist z x ∧ 2 ≤ h * torusDist z' x

/-- The sets of a covering family at separated centres form a permitted list (§21.6.1). -/
private lemma lists_of_centres {N : ℕ} [NeZero N] {h θ ρ r : ℝ} {k : ℕ} (hρ : ρ ≤ 1 / 400)
    (hh : 0 < h) {a z z' : Site N} {v : Site N → ℂ} {y : ℕ → Site N}
    {𝒮 : Finset (Finset (Site N))} (hy1 : ∀ l < k, h * torusDist a (y l) ≤ r)
    (hy2 : ∀ l < k, ∀ x, h * torusDist (y l) x ≤ ρ →
      θ ≤ ‖v x‖ ∧ 2 ≤ h * torusDist z x ∧ 2 ≤ h * torusDist z' x)
    (hy3 : ∀ l < k, ∀ l' < k, l ≠ l' → 5 * |(l : ℝ) - l'| + 1 ≤ h * torusDist (y l) (y l'))
    (h𝒮 : ∀ y, h * torusDist a y ≤ r → ∃ S ∈ 𝒮, y ∈ S ∧ ∀ x ∈ S, h * torusDist y x ≤ ρ) :
    ∃ S : ℕ → Finset (Site N), (∀ l < k, S l ∈ 𝒮) ∧ ListOK h θ z z' v k S := by
  choose! S hS1 _ hS2 using h𝒮
  refine ⟨fun l => S (y l), fun l hl => hS1 _ (hy1 l hl), ?_, ?_, ?_, ?_⟩
  · exact fun l hl x hx => (hy2 l hl x (hS2 _ (hy1 l hl) x hx)).1
  · exact fun l hl => ⟨y l, fun x hx => (hS2 _ (hy1 l hl) x hx).trans (hρ.trans (by norm_num))⟩
  · intro l hl l' hl' hne x hx x' hx'
    have h1 := hS2 _ (hy1 l hl) x hx
    have h2 := hS2 _ (hy1 l' hl') x' hx'
    have h3 := hy3 l hl l' hl' hne
    have h4 := lists_tri hh.le (y l) x (y l')
    have h5 := lists_tri hh.le x x' (y l')
    rw [lists_dist_comm x' (y l')] at h5
    linarith
  · exact fun l hl x hx => (hy2 l hl x (hS2 _ (hy1 l hl) x hx)).2

/-- The list of the physical return, §21.6.1 and (25.7) [eq:G101]: `k ≍ t` candidates with
`|v| ≥ e^{-ηt}` on a chart of side in `[t, 2t]`, for `t ≥ C (1 + log u)`. The family `𝒮` is any
family with the covering property of `candidates` at the radius `c_ρ/t`. -/
theorem physical_list {C B η : ℝ} (hC : 0 < C) (hB : 0 ≤ B) (hη : 0 < η) : ∃ cl cρ C₁ : ℝ,
    0 < cl ∧ 0 < cρ ∧ cρ ≤ 1 / 400 ∧ 0 < C₁ ∧ ∀ (N : ℕ) [NeZero N] (h u m₀ t : ℝ)
    (Y Z : Site N → ℝ) (a z z' : Site N) (b : ℂ) (v f : Site N → ℂ)
    (𝒮 : Finset (Finset (Site N))), AnnGood C h u m₀ Y Z → 0 < h → h ≤ 1 / 200 → 1 ≤ u →
    C₁ * (1 + Real.log u) ≤ t → t ≤ h * N → h * N ≤ 2 * t →
    (∀ x, h * torusDist a x ≤ t / 4 → annPen h 1 m₀ Z v x = b * pointMass h z x + f x) →
    (∀ x, h * torusDist a x ≤ t / 4 → ‖v x‖ ≤ Real.exp (B * t)) →
    Real.sqrt (ballSq h a (t / 4) f) ≤ Real.exp (-(η * t)) → 1 ≤ ‖v a‖ →
    (∀ y, h * torusDist a y ≤ t → ∃ S ∈ 𝒮, y ∈ S ∧ ∀ x ∈ S, h * torusDist y x ≤ cρ / t) →
    ∃ S : ℕ → Finset (Site N), 1 ≤ ⌊cl * t⌋₊ ∧ (∀ l < ⌊cl * t⌋₊, S l ∈ 𝒮) ∧
      ListOK h (Real.exp (-(η * t))) z z' v ⌊cl * t⌋₊ S := by
  obtain ⟨C₁, c, hC₁, hc, hc', H⟩ := annulus_list hC
  set cl := min (η / 240) (1 / 800) with hcl
  have hcl0 : 0 < cl := by positivity
  -- the number of doublings is at most `D t`
  set D := 2 * (B + η) + 1 with hD
  have hD1 : 1 ≤ D := by rw [hD]; linarith
  set T := 1000 + 1 / cl + 4 / η * (4 / η + 122 + |Real.log C₁| + 1) with hT
  have hT0 : 1000 ≤ T := by
    have : 0 ≤ 1 / cl + 4 / η * (4 / η + 122 + |Real.log C₁| + 1) := by positivity
    rw [hT]; linarith
  refine ⟨cl, c / (2 * D), T, hcl0, by positivity,
    (div_le_self hc.le (by linarith)).trans hc', by linarith,
    fun N _ h u m₀ t Y Z a z z' b v f 𝒮 hG hh hh' hu ht hR hR' hv hA hf ha h𝒮 => ?_⟩
  have hlu := Real.log_nonneg hu
  have ht0 : T ≤ t := by nlinarith
  have ht1 : 1000 ≤ t := hT0.trans ht0
  have htpos : 0 < t := by linarith
  set k := ⌊cl * t⌋₊ with hk
  have hk1 : (k : ℝ) ≤ cl * t := Nat.floor_le (by positivity)
  have hk2 : (k : ℝ) ≤ t / 800 := hk1.trans (by
    have := mul_le_mul_of_nonneg_right (min_le_right (η / 240) (1 / 800)) htpos.le
    linarith)
  have hk3 : (k : ℝ) ≤ η / 240 * t := hk1.trans
    (mul_le_mul_of_nonneg_right (min_le_left (η / 240) (1 / 800)) htpos.le)
  have hrad : 20 * ((k : ℝ) + 2) + 4 ≤ t / 4 := by linarith
  set μ := Real.exp (-(η * t)) with hμ
  set n := ⌈D * t⌉₊ with hn
  have hn1 : (1 : ℝ) ≤ D * t := by nlinarith
  have hn2 : D * t ≤ n := Nat.le_ceil _
  have hn3 : (n : ℝ) ≤ 2 * (D * t) := by
    have := (Nat.ceil_lt_add_one (a := D * t) (by positivity)).le
    linarith
  have hcost : C₁ * u * (h * N) * Real.exp (60 * ((k : ℝ) + 2)) * μ ≤ 1 := by
    have hu0 : 0 < u := by linarith
    have e1 : C₁ * u * (h * N) * Real.exp (60 * ((k : ℝ) + 2)) * μ ≤
        Real.exp (|Real.log C₁| + Real.log u + Real.log (2 * t) + 60 * ((k : ℝ) + 2) - η * t) := by
      rw [sub_eq_add_neg, Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_log hu0,
        Real.exp_log (by positivity)]
      have : C₁ ≤ Real.exp |Real.log C₁| := by
        nth_rewrite 1 [← Real.exp_log hC₁]
        exact Real.exp_le_exp.mpr (le_abs_self _)
      gcongr
    refine e1.trans (Real.exp_le_one_iff.mpr ?_)
    -- `log (2t) ≤ η t/4 + 4/η`
    have e2 : Real.log (2 * t) ≤ η / 4 * t + 4 / η := by
      have h1 : Real.log (η / 4 * t) ≤ η / 4 * t - 1 :=
        Real.log_le_sub_one_of_pos (by positivity)
      have h2 : Real.log (2 * t) = Real.log (η / 4 * t) + Real.log (8 / η) := by
        have e : 2 * t = η / 4 * t * (8 / η) := by field_simp; ring
        rw [e, Real.log_mul (by positivity) (by positivity)]
      have h3 : Real.log (8 / η) ≤ 4 / η + 1 := by
        have h4 : Real.log (4 / η) ≤ 4 / η - 1 := Real.log_le_sub_one_of_pos (by positivity)
        have h5 : Real.log (8 / η) = Real.log (4 / η) + Real.log 2 := by
          have e : 8 / η = 4 / η * 2 := by ring
          rw [e, Real.log_mul (by positivity) (by norm_num)]
        have := Real.log_two_lt_d9
        linarith
      linarith
    have e3 : 4 / η * (4 / η + 122 + |Real.log C₁| + 1) * (1 + Real.log u) ≤ t := by
      refine le_trans (mul_le_mul_of_nonneg_right ?_ (by linarith)) ht
      have : 0 ≤ 1000 + 1 / cl := by positivity
      rw [hT]; linarith
    have e4 : (4 / η + 122 + |Real.log C₁| + 1) * (1 + Real.log u) ≤ η / 4 * t := by
      have := mul_le_mul_of_nonneg_left e3 (by positivity : 0 ≤ η / 4)
      refine le_trans (le_of_eq ?_) this
      field_simp
    have e5 : 0 ≤ (4 / η + 122 + |Real.log C₁|) * Real.log u := by positivity
    nlinarith
  obtain ⟨y, hy1, hy2, hy3⟩ := H N h u m₀ (Real.exp (B * t)) μ (c / (2 * D) / t) k n Y Z a z z'
    b v f hG hh hh' hu (by linarith) (fun x hx => hv x (hx.trans hrad))
    (fun x hx => hA x (hx.trans hrad))
    (le_trans (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
      (fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (Finset.mem_filter.mp hx).2.trans hrad⟩) fun _ _ _ => by positivity) (sq_nonneg h))) hf)
    ha (Real.exp_pos _) hcost (by
      have : (1 : ℝ) ≤ n := hn1.trans hn2
      exact_mod_cast this) (by
      have h2 : Real.exp ((B + η) * t) ≤ 2 ^ n := by
        have h3 : ((B + η) * t) ≤ n * Real.log 2 := by
          have := Real.log_two_gt_d9
          have h4 : D * t * (1 / 2) ≤ n * Real.log 2 := by gcongr; linarith
          refine le_trans ?_ h4
          rw [hD]; nlinarith
        calc Real.exp ((B + η) * t) ≤ Real.exp (n * Real.log 2) := Real.exp_le_exp.mpr h3
          _ = 2 ^ n := by rw [Real.exp_natCast_mul, Real.exp_log (by norm_num)]
      calc Real.exp (B * t) = Real.exp ((B + η) * t) * μ := by
            rw [hμ, ← Real.exp_add]; exact congrArg Real.exp (by ring)
        _ ≤ 2 ^ n * μ := by gcongr) (by positivity) (by
      calc c / (2 * D) / t * n ≤ c / (2 * D) / t * (2 * (D * t)) := by gcongr
        _ = c := by field_simp)
  obtain ⟨S, hS, hL⟩ := lists_of_centres ((div_le_self (by positivity) (by linarith)).trans
    ((div_le_self hc.le (by linarith)).trans hc')) hh hy1 hy2 hy3 fun y hy => h𝒮 y (by linarith)
  refine ⟨S, Nat.le_floor ?_, hS, hL⟩
  have h1 : 1 / cl ≤ t := le_trans (by
    have : 0 ≤ 1000 + 4 / η * (4 / η + 122 + |Real.log C₁| + 1) := by positivity
    rw [hT]; linarith) ht0
  rw [div_le_iff₀ hcl0] at h1
  push_cast
  linarith

end AndersonEdge.Annular
