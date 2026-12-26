module

public import AndersonEdge.Annular.Local

/-!
# Sampling from disjoint annuli

§21.6.1: a point in one annulus, a disk after the doubling search, and the list over separated
annuli, for one field and one gauge with the properties `AnnGood`.
-/

@[expose] public section

noncomputable section

namespace AndersonEdge.Annular

variable {N : ℕ} [NeZero N]

/-! ### The max distance on the torus -/

/-- Two residues at cyclic distance `k` differ by `k` in one of the two directions. -/
private lemma sample_cyc {s t : ZMod N} {k : ℕ} (h : cyclicDist s t = k) :
    t = s + (k : ZMod N) ∨ t = s - (k : ZMod N) := by
  unfold cyclicDist at h
  rcases min_choice (s - t).val (t - s).val with h1 | h1 <;> rw [h1] at h
  · right
    rw [← h, ZMod.natCast_zmod_val]
    ring
  · left
    rw [← h, ZMod.natCast_zmod_val]
    ring

omit [NeZero N] in
/-- A step of `m` to the right has cyclic length at most `m`. -/
private lemma sample_cyc_add (s : ZMod N) (m : ℕ) : cyclicDist s (s + (m : ZMod N)) ≤ m := by
  unfold cyclicDist
  refine (min_le_right _ _).trans ?_
  rw [add_sub_cancel_left, ZMod.val_natCast]
  exact Nat.mod_le _ _

omit [NeZero N] in
/-- A step of `m` to the left has cyclic length at most `m`. -/
private lemma sample_cyc_sub (s : ZMod N) (m : ℕ) : cyclicDist s (s - (m : ZMod N)) ≤ m := by
  unfold cyclicDist
  refine (min_le_left _ _).trans ?_
  rw [sub_sub_cancel, ZMod.val_natCast]
  exact Nat.mod_le _ _

/-- The triangle inequality of the cyclic distance. -/
private lemma sample_cyc_tri (x y z : ZMod N) :
    cyclicDist x z ≤ cyclicDist x y + cyclicDist y z := by
  obtain ⟨j, hj⟩ : ∃ j, cyclicDist x y = j := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k, cyclicDist y z = k := ⟨_, rfl⟩
  rw [hj, hk]
  have hp : ∀ m ≤ j + k, cyclicDist x (x + (m : ZMod N)) ≤ j + k := fun m hm =>
    (sample_cyc_add x m).trans hm
  have hm : ∀ m ≤ j + k, cyclicDist x (x - (m : ZMod N)) ≤ j + k := fun m hm =>
    (sample_cyc_sub x m).trans hm
  rcases sample_cyc hj with h1 | h1 <;> rcases sample_cyc hk with h2 | h2 <;> rw [h2, h1]
  · rw [add_assoc, ← Nat.cast_add]
    exact hp _ le_rfl
  · rcases le_total k j with h | h
    · rw [show x + (j : ZMod N) - (k : ZMod N) = x + ((j - k : ℕ) : ZMod N) by
        rw [Nat.cast_sub h]; ring]
      exact hp _ (by omega)
    · rw [show x + (j : ZMod N) - (k : ZMod N) = x - ((k - j : ℕ) : ZMod N) by
        rw [Nat.cast_sub h]; ring]
      exact hm _ (by omega)
  · rcases le_total k j with h | h
    · rw [show x - (j : ZMod N) + (k : ZMod N) = x - ((j - k : ℕ) : ZMod N) by
        rw [Nat.cast_sub h]; ring]
      exact hm _ (by omega)
    · rw [show x - (j : ZMod N) + (k : ZMod N) = x + ((k - j : ℕ) : ZMod N) by
        rw [Nat.cast_sub h]; ring]
      exact hp _ (by omega)
  · rw [sub_sub, ← Nat.cast_add]
    exact hm _ le_rfl

omit [NeZero N] in
/-- The max distance is symmetric. -/
private lemma sample_dist_comm (x y : Site N) : torusDist x y = torusDist y x := by
  simp only [torusDist, cyclicDist, min_comm]

omit [NeZero N] in
/-- A site is at distance zero from itself. -/
private lemma sample_dist_self (x : Site N) : torusDist x x = 0 := by
  simp [torusDist, cyclicDist]

/-- Two sites at distance zero are equal. -/
private lemma sample_dist_zero {x y : Site N} (h : torusDist x y = 0) : x = y := by
  have h1 : cyclicDist x.1 y.1 = 0 := Nat.le_zero.1 (h ▸ le_max_left _ _)
  have h2 : cyclicDist x.2 y.2 = 0 := Nat.le_zero.1 (h ▸ le_max_right _ _)
  refine Prod.ext ?_ ?_
  · rcases sample_cyc h1 with e | e <;> simp [e]
  · rcases sample_cyc h2 with e | e <;> simp [e]

/-- The triangle inequality at mesh `h`. -/
private lemma sample_tri {h : ℝ} (hh : 0 ≤ h) (x y z : Site N) :
    h * torusDist x z ≤ h * torusDist x y + h * torusDist y z := by
  have h1 : torusDist x z ≤ torusDist x y + torusDist y z :=
    max_le ((sample_cyc_tri x.1 y.1 z.1).trans (add_le_add (le_max_left _ _) (le_max_left _ _)))
      ((sample_cyc_tri x.2 y.2 z.2).trans (add_le_add (le_max_right _ _) (le_max_right _ _)))
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast h1) hh

/-- `n` steps in the first direction reach distance `n`, up to half of the side. -/
private lemma sample_dist_axis (a : Site N) {n : ℕ} (hn : 2 * n ≤ N) :
    torusDist a (a.1 + (n : ZMod N), a.2) = n := by
  have h1 : cyclicDist a.1 (a.1 + (n : ZMod N)) = n := by
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · simp [h0, cyclicDist]
    have hlt : n < N := by omega
    have hne : (n : ZMod N) ≠ 0 := fun h => by
      have := congrArg ZMod.val h
      rw [ZMod.val_natCast_of_lt hlt, ZMod.val_zero] at this
      omega
    rw [cyclicDist, show a.1 - (a.1 + (n : ZMod N)) = -(n : ZMod N) by ring, add_sub_cancel_left,
      ZMod.neg_val, ite_eq_right hne, ZMod.val_natCast_of_lt hlt]
    omega
  have h2 : cyclicDist a.2 a.2 = 0 := by simp [cyclicDist]
  simp [torusDist, h1, h2]

/-! ### Counting sites -/

/-- A cyclic ball of `J` bonds has at most `2J + 1` residues. -/
private lemma sample_arc_card (s : ZMod N) (J : ℕ) :
    (Finset.univ.filter fun t : ZMod N => cyclicDist s t ≤ J).card ≤ 2 * J + 1 := by
  have hsub : (Finset.univ.filter fun t : ZMod N => cyclicDist s t ≤ J) ⊆
      (Finset.range (2 * J + 1)).image fun k : ℕ => s - (J : ZMod N) + (k : ZMod N) := by
    intro t ht
    obtain ⟨d, hd⟩ : ∃ d, cyclicDist s t = d := ⟨_, rfl⟩
    have hdJ : d ≤ J := hd ▸ (Finset.mem_filter.1 ht).2
    rw [Finset.mem_image]
    rcases sample_cyc hd with h | h
    · exact ⟨J + d, Finset.mem_range.2 (by omega), by rw [h, Nat.cast_add]; ring⟩
    · exact ⟨J - d, Finset.mem_range.2 (by omega), by rw [h, Nat.cast_sub hdJ]; ring⟩
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (Finset.card_range _).le)

/-- A cyclic annulus between `n₁` and `n₂` bonds has at most `2 (n₂ + 1 - n₁)` residues. -/
private lemma sample_shell_card (s : ZMod N) (n₁ n₂ : ℕ) :
    (Finset.univ.filter fun t : ZMod N => n₁ ≤ cyclicDist s t ∧ cyclicDist s t ≤ n₂).card ≤
      2 * (n₂ + 1 - n₁) := by
  have hsub : (Finset.univ.filter fun t : ZMod N =>
        n₁ ≤ cyclicDist s t ∧ cyclicDist s t ≤ n₂) ⊆
      ((Finset.Icc n₁ n₂).image fun k : ℕ => s + (k : ZMod N)) ∪
        ((Finset.Icc n₁ n₂).image fun k : ℕ => s - (k : ZMod N)) := by
    intro t ht
    obtain ⟨h1, h2⟩ := (Finset.mem_filter.1 ht).2
    rcases sample_cyc (s := s) (t := t) rfl with h | h
    · exact Finset.mem_union_left _ (Finset.mem_image.2 ⟨_, Finset.mem_Icc.2 ⟨h1, h2⟩, h.symm⟩)
    · exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨_, Finset.mem_Icc.2 ⟨h1, h2⟩, h.symm⟩)
  refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans ?_)
  rw [two_mul]
  exact add_le_add (Finset.card_image_le.trans (Nat.card_Icc _ _).le)
    (Finset.card_image_le.trans (Nat.card_Icc _ _).le)

/-- The mass of the ball of radius `r`, with mass `h²` per site. -/
private lemma sample_ball_card (x : Site N) {h r : ℝ} (hh : 0 < h) (hr : 0 ≤ r) :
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
    (Nat.mul_le_mul (sample_arc_card x.1 J) (sample_arc_card x.2 J))
  have h3 : h * J ≤ r := by
    rw [mul_comm, ← le_div_iff₀ hh]
    exact Nat.floor_le (by positivity)
  have h4 : ((Finset.univ.filter fun y : Site N => h * torusDist x y ≤ r).card : ℝ) ≤
      (2 * J + 1) * (2 * J + 1) := by exact_mod_cast h2
  calc _ ≤ h ^ 2 * ((2 * (J : ℝ) + 1) * (2 * J + 1)) := by gcongr
    _ = (2 * (h * J) + h) ^ 2 := by ring
    _ ≤ (2 * r + h) ^ 2 := by gcongr

/-- The mass of the annulus `r - 3 ≤ |x - a| ≤ r + 3` of §21.6.1 is at most `64 r`. -/
private lemma sample_ring_mass (a x₀ : Site N) {h r : ℝ} (hh : 0 < h) (hh2 : h ≤ 1 / 200)
    (hr : 10 ≤ r) (hx₀ : r - 3 ≤ h * torusDist a x₀ ∧ h * torusDist a x₀ ≤ r + 3) :
    h ^ 2 * ((Finset.univ.filter fun x : Site N =>
      r - 3 ≤ h * torusDist a x ∧ h * torusDist a x ≤ r + 3).card : ℝ) ≤ 64 * r := by
  set n₁ : ℕ := ⌈(r - 3) / h⌉₊ with hn₁
  set n₂ : ℕ := ⌊(r + 3) / h⌋₊ with hn₂
  have hmem : ∀ w : Site N, r - 3 ≤ h * torusDist a w ∧ h * torusDist a w ≤ r + 3 →
      n₁ ≤ torusDist a w ∧ torusDist a w ≤ n₂ := fun w hw =>
    ⟨Nat.ceil_le.2 (by rw [div_le_iff₀ hh, mul_comm]; exact hw.1),
      Nat.le_floor (by rw [le_div_iff₀ hh, mul_comm]; exact hw.2)⟩
  have h12 : n₁ ≤ n₂ := (hmem x₀ hx₀).1.trans (hmem x₀ hx₀).2
  set S₁ := Finset.univ.filter fun t : ZMod N => n₁ ≤ cyclicDist a.1 t ∧ cyclicDist a.1 t ≤ n₂
  set S₂ := Finset.univ.filter fun t : ZMod N => n₁ ≤ cyclicDist a.2 t ∧ cyclicDist a.2 t ≤ n₂
  set B₁ := Finset.univ.filter fun t : ZMod N => cyclicDist a.1 t ≤ n₂
  set B₂ := Finset.univ.filter fun t : ZMod N => cyclicDist a.2 t ≤ n₂
  have hsub : (Finset.univ.filter fun x : Site N =>
      r - 3 ≤ h * torusDist a x ∧ h * torusDist a x ≤ r + 3) ⊆ S₁ ×ˢ B₂ ∪ B₁ ×ˢ S₂ := by
    intro w hw
    obtain ⟨h1, h2⟩ := hmem w (Finset.mem_filter.1 hw).2
    have c1 : cyclicDist a.1 w.1 ≤ n₂ := (le_max_left _ _).trans h2
    have c2 : cyclicDist a.2 w.2 ≤ n₂ := (le_max_right _ _).trans h2
    rcases le_max_iff.1 h1 with h3 | h3
    · exact Finset.mem_union_left _ (Finset.mem_product.2
        ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, h3, c1⟩,
          Finset.mem_filter.2 ⟨Finset.mem_univ _, c2⟩⟩)
    · exact Finset.mem_union_right _ (Finset.mem_product.2
        ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, c1⟩,
          Finset.mem_filter.2 ⟨Finset.mem_univ _, h3, c2⟩⟩)
  have hcard : (Finset.univ.filter fun x : Site N =>
      r - 3 ≤ h * torusDist a x ∧ h * torusDist a x ≤ r + 3).card ≤
      2 * (n₂ + 1 - n₁) * (2 * n₂ + 1) + (2 * n₂ + 1) * (2 * (n₂ + 1 - n₁)) := by
    refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans ?_)
    rw [Finset.card_product, Finset.card_product]
    exact add_le_add (Nat.mul_le_mul (sample_shell_card _ _ _) (sample_arc_card _ _))
      (Nat.mul_le_mul (sample_arc_card _ _) (sample_shell_card _ _ _))
  have hlo : r - 3 ≤ h * n₁ := by
    have := Nat.le_ceil ((r - 3) / h)
    rwa [← hn₁, div_le_iff₀ hh, mul_comm] at this
  have hhi : h * n₂ ≤ r + 3 := by
    have := Nat.floor_le (show 0 ≤ (r + 3) / h from div_nonneg (by linarith) hh.le)
    rwa [← hn₂, le_div_iff₀ hh, mul_comm] at this
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = n₂ + 1 - n₁ := ⟨_, rfl⟩
  rw [← hm] at hcard
  have hmR : (m : ℝ) = n₂ + 1 - n₁ := by
    rw [hm, Nat.cast_sub (by omega)]
    push_cast
    ring
  have h12R : (n₁ : ℝ) ≤ n₂ := by exact_mod_cast h12
  have hwidth : h * ((n₂ : ℝ) + 1 - n₁) ≤ 1201 / 200 := by linarith
  have hlen : h * (2 * (n₂ : ℝ) + 1) ≤ 26005 / 10000 * r := by linarith
  have hw0 : 0 ≤ h * ((n₂ : ℝ) + 1 - n₁) := mul_nonneg hh.le (by linarith)
  have hcardR : ((Finset.univ.filter fun x : Site N =>
      r - 3 ≤ h * torusDist a x ∧ h * torusDist a x ≤ r + 3).card : ℝ) ≤
      4 * ((n₂ : ℝ) + 1 - n₁) * (2 * n₂ + 1) := by
    refine (Nat.cast_le.2 hcard).trans (le_of_eq ?_)
    rw [← hmR]
    push_cast
    ring
  calc _ ≤ h ^ 2 * (4 * ((n₂ : ℝ) + 1 - n₁) * (2 * n₂ + 1)) := by gcongr
    _ = 4 * ((h * ((n₂ : ℝ) + 1 - n₁)) * (h * (2 * n₂ + 1))) := by ring
    _ ≤ 4 * (1201 / 200 * (26005 / 10000 * r)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        exact mul_le_mul hwidth hlen (mul_nonneg hh.le (by positivity)) (by norm_num)
    _ ≤ 64 * r := by linarith

/-! ### Norms on balls -/

/-- The second norm grows with the ball. -/
private lemma sample_ball_mono {h r r' : ℝ} (x y : Site N) (f : Site N → ℂ)
    (hsub : ∀ w, h * torusDist x w ≤ r → h * torusDist y w ≤ r') :
    Real.sqrt (ballSq h x r f) ≤ Real.sqrt (ballSq h y r' f) := by
  refine Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left ?_ (sq_nonneg h))
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun w hw => ?_) fun w _ _ => sq_nonneg _
  exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hsub w (Finset.mem_filter.1 hw).2⟩

/-- The second norm on a ball against the supremum. -/
private lemma sample_ball_sup {h r M : ℝ} (x : Site N) (v : Site N → ℂ) (hh : 0 < h) (hr : 0 ≤ r)
    (hM : 0 ≤ M) (hv : ∀ w, h * torusDist x w ≤ r → ‖v w‖ ≤ M) :
    Real.sqrt (ballSq h x r v) ≤ (2 * r + h) * M := by
  rw [Real.sqrt_le_left (by positivity), ballSq, mul_pow]
  have h1 := Finset.sum_le_card_nsmul (Finset.univ.filter fun w : Site N => h * torusDist x w ≤ r)
    (fun w => ‖v w‖ ^ 2) (M ^ 2) fun w hw =>
      pow_le_pow_left₀ (norm_nonneg _) (hv w (Finset.mem_filter.1 hw).2) 2
  rw [nsmul_eq_mul] at h1
  refine (mul_le_mul_of_nonneg_left h1 (sq_nonneg h)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (sample_ball_card x hh hr) (sq_nonneg M)

/-! ### One annulus and one disk -/

/-- One annulus of §21.6.1: if `|v(a)| ≥ 1`, then the value at some site of the annulus and the
norm `φ` of the forcing pay the cost of (21.2) [eq:W26]; the area of the annulus is of order
`r`. -/
theorem annulus_point : ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ (N : ℕ) [NeZero N] (C h u m₀ φ : ℝ)
    (Y Z : Site N → ℝ) (a z : Site N) (r : ℝ) (b : ℂ) (v f : Site N → ℂ),
    AnnGood C h u m₀ Y Z → 0 < C → 0 < h → h ≤ 1 / 200 → 1 ≤ u → 10 ≤ r → 8 * r ≤ h * N →
    4 ≤ |h * torusDist a z - r| ∨ b = 0 →
    (∀ x, h * torusDist a x ≤ r + 4 → annPen h 1 m₀ Z v x = b * pointMass h z x + f x) →
    1 ≤ ‖v a‖ → Real.sqrt (ballSq h a (r + 4) f) ≤ φ →
    ∃ x, r - 3 ≤ h * torusDist a x ∧ h * torusDist a x ≤ r + 3 ∧
      1 ≤ C * u * Real.sqrt (h * N) * Real.exp (3 * r) * (C₁ * Real.sqrt r * ‖v x‖ + φ) := by
  refine ⟨8, by norm_num, fun N _ C h u m₀ φ Y Z a z r b v f hG hC hh hh2 hu hr hR hsrc heq hva
    hφ => ?_⟩
  set S := Finset.univ.filter fun x : Site N =>
    r - 3 ≤ h * torusDist a x ∧ h * torusDist a x ≤ r + 3 with hS
  have hne : S.Nonempty := by
    set n : ℕ := ⌈(r - 3) / h⌉₊ with hn
    have h1 : r - 3 ≤ h * n := by
      have := Nat.le_ceil ((r - 3) / h)
      rwa [← hn, div_le_iff₀ hh, mul_comm] at this
    have h2 : h * n < r - 3 + h := by
      have := Nat.ceil_lt_add_one (show 0 ≤ (r - 3) / h from div_nonneg (by linarith) hh.le)
      rw [← hn, div_add_one hh.ne', lt_div_iff₀ hh, mul_comm] at this
      exact this
    have h2n : 2 * n ≤ N := by
      have h3 : h * (2 * n) ≤ h * N := by linarith
      exact_mod_cast le_of_mul_le_mul_left h3 hh
    refine ⟨(a.1 + (n : ZMod N), a.2), Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩⟩
    rw [sample_dist_axis a h2n]
    exact ⟨h1, by linarith⟩
  obtain ⟨x, hx, hmax⟩ := S.exists_max_image (fun w => ‖v w‖) hne
  have hx' := (Finset.mem_filter.1 hx).2
  refine ⟨x, hx'.1, hx'.2, ?_⟩
  have hsum : ringSq h a (r - 3) (r + 3) v ≤ (8 * Real.sqrt r * ‖v x‖) ^ 2 := by
    have h1 := Finset.sum_le_card_nsmul S (fun w => ‖v w‖ ^ 2) (‖v x‖ ^ 2) fun w hw =>
      pow_le_pow_left₀ (norm_nonneg _) (hmax w hw) 2
    rw [nsmul_eq_mul] at h1
    have h2 : h ^ 2 * (S.card : ℝ) ≤ 64 * r := sample_ring_mass a x hh hh2 hr hx'
    calc ringSq h a (r - 3) (r + 3) v ≤ h ^ 2 * ((S.card : ℝ) * ‖v x‖ ^ 2) :=
          mul_le_mul_of_nonneg_left h1 (sq_nonneg h)
      _ = h ^ 2 * (S.card : ℝ) * ‖v x‖ ^ 2 := by ring
      _ ≤ 64 * r * ‖v x‖ ^ 2 := mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
      _ = (8 * Real.sqrt r * ‖v x‖) ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith)]
          ring
  have hnorm : ringNorm h a r v f ≤ 8 * Real.sqrt r * ‖v x‖ + φ :=
    add_le_add ((Real.sqrt_le_left (by positivity)).2 hsum) hφ
  have hu0 : 0 ≤ u := by linarith
  exact hva.trans ((hG.value a z r b v f hr hR hsrc heq).trans
    (mul_le_mul_of_nonneg_left hnorm (by positivity)))

/-- The doubling search of §21.6.1: after at most `n` doublings, over a distance at most `1/2`, the
modulus is at least `μ/2` on a disk of radius `ρ`, `ρ n ≤ c`. For a coarse mesh the disk is one
site. -/
theorem disk_of_point {C : ℝ} (hC : 0 < C) : ∃ c : ℝ, 0 < c ∧ c ≤ 1 / 400 ∧ ∀ (N : ℕ) [NeZero N]
    (h u m₀ A μ ρ : ℝ) (n : ℕ) (Y Z : Site N → ℝ) (x₀ : Site N) (v f : Site N → ℂ),
    AnnGood C h u m₀ Y Z → 0 < h →
    (∀ x, h * torusDist x₀ x ≤ 1 → annPen h 1 m₀ Z v x = f x) →
    (∀ x, h * torusDist x₀ x ≤ 1 → ‖v x‖ ≤ A) → 0 < μ → μ ≤ ‖v x₀‖ →
    Real.sqrt (ballSq h x₀ 1 f) ≤ μ → 1 ≤ n → A ≤ 2 ^ n * μ → 0 < ρ → ρ * n ≤ c →
    ∃ y, h * torusDist x₀ y ≤ 1 / 2 ∧ ∀ x, h * torusDist y x ≤ ρ → μ / 2 ≤ ‖v x‖ := by
  set c₂ : ℝ := min (1 / 100) (((18 * C)⁻¹) ^ 2) with hc₂
  have hc₂0 : 0 < c₂ := lt_min (by norm_num) (by positivity)
  have hc₂1 : c₂ ≤ 1 / 100 := min_le_left _ _
  refine ⟨c₂ / 4, by positivity, by linarith, fun N _ h u m₀ A μ ρ n Y Z x₀ v f hG hh heq hA hμ
    hμv hf hn hAn hρ hρn => ?_⟩
  have hρc : ρ ≤ c₂ / 4 :=
    le_trans (le_mul_of_one_le_right hρ.le (by exact_mod_cast hn)) hρn
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = ρ / c₂ := ⟨_, rfl⟩
  have hs0 : 0 < s := hs ▸ div_pos hρ hc₂0
  have hρs : ρ = c₂ * s := by rw [hs, mul_div_cancel₀ ρ hc₂0.ne']
  have hs4 : s ≤ 1 / 4 := by
    rw [hs, div_le_iff₀ hc₂0]
    linarith
  have hρs' : ρ ≤ s := by
    rw [hρs]
    exact mul_le_of_le_one_left hs0.le (hc₂1.trans (by norm_num))
  have h0 : h * torusDist x₀ x₀ = 0 := by simp [sample_dist_self]
  rcases lt_or_ge s (100 * h) with hcoarse | hfine
  · refine ⟨x₀, by rw [h0]; norm_num, fun x hx => ?_⟩
    have hρh : ρ < h := by
      have : c₂ * s ≤ 1 / 100 * s := mul_le_mul_of_nonneg_right hc₂1 hs0.le
      linarith
    have hd : torusDist x₀ x = 0 := by
      by_contra hne
      have h1 : (1 : ℝ) ≤ torusDist x₀ x := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hne
      have h2 := le_mul_of_one_le_right hh.le h1
      linarith
    rw [← sample_dist_zero hd]
    linarith
  have hsn : 2 * s * n ≤ 1 / 2 := by
    have : s * n ≤ 1 / 4 := by
      rw [hs, div_mul_eq_mul_div, div_le_iff₀ hc₂0]
      linarith
    linarith
  have hgood : ∃ y, h * torusDist x₀ y ≤ 1 / 2 ∧ μ ≤ ‖v y‖ ∧
      ∀ x, h * torusDist y x ≤ 2 * s → ‖v x‖ ≤ 2 * ‖v y‖ := by
    by_contra hno
    push Not at hno
    have key : ∀ k : ℕ, k ≤ n → ∃ y, h * torusDist x₀ y ≤ 2 * s * k ∧ 2 ^ k * μ ≤ ‖v y‖ ∧
        (0 < k → 2 ^ k * μ < ‖v y‖) := by
      intro k
      induction k with
      | zero => exact fun _ => ⟨x₀, by rw [h0]; simp, by simpa using hμv, by simp⟩
      | succ k ih =>
        intro hk
        obtain ⟨y, hy1, hy2, _⟩ := ih (by omega)
        have hkn : (k : ℝ) ≤ n := by exact_mod_cast (show k ≤ n by omega)
        have hyd : h * torusDist x₀ y ≤ 1 / 2 :=
          hy1.trans ((mul_le_mul_of_nonneg_left hkn (by positivity)).trans hsn)
        have hμy : μ ≤ ‖v y‖ :=
          le_trans (le_mul_of_one_le_left hμ.le (one_le_pow₀ one_le_two)) hy2
        obtain ⟨x, hx1, hx2⟩ := hno y hyd hμy
        have h2 : 2 ^ (k + 1) * μ < ‖v x‖ := by
          rw [pow_succ]
          linarith
        refine ⟨x, ?_, h2.le, fun _ => h2⟩
        have h3 := sample_tri hh.le x₀ y x
        push_cast
        linarith
    obtain ⟨y, hy1, _, hy3⟩ := key n le_rfl
    have h3 := hy3 (by omega)
    have h4 := hA y (hy1.trans (hsn.trans (by norm_num)))
    linarith
  obtain ⟨y, hy1, hy2, hy3⟩ := hgood
  have hsub : ∀ x, h * torusDist y x ≤ 2 * s → h * torusDist x₀ x ≤ 1 := fun x hx => by
    have := sample_tri hh.le x₀ y x
    linarith
  have hI := hG.interior y s v f hfine (by linarith) fun x hx => heq x (hsub x hx)
  have hD0 : 0 ≤ dataNorm h s y v f := by
    unfold dataNorm
    positivity
  have hD : dataNorm h s y v f ≤ 827 / 100 * ‖v y‖ := by
    have h1 : Real.sqrt (ballSq h y (2 * s) v) ≤ (2 * (2 * s) + h) * (2 * ‖v y‖) :=
      sample_ball_sup y v hh (by positivity) (by positivity) hy3
    have h2 : Real.sqrt (ballSq h y (2 * s) f) ≤ μ :=
      (sample_ball_mono y x₀ f hsub).trans hf
    have h3 : s⁻¹ * Real.sqrt (ballSq h y (2 * s) v) ≤ 802 / 100 * ‖v y‖ := by
      rw [inv_mul_le_iff₀ hs0]
      refine h1.trans ?_
      have h4 : (2 * (2 * s) + h) * (2 * ‖v y‖) ≤ (401 / 100 * s) * (2 * ‖v y‖) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      linarith
    have h5 : s * Real.sqrt (ballSq h y (2 * s) f) ≤ 1 / 4 * ‖v y‖ :=
      mul_le_mul hs4 (h2.trans hy2) (Real.sqrt_nonneg _) (by norm_num)
    unfold dataNorm
    linarith
  refine ⟨y, hy1, fun x hx => ?_⟩
  have h6 := hI.holder y x (by simp [sample_dist_self, hs0.le]) (hx.trans hρs')
  have h7 : Real.sqrt (h * torusDist y x / s) ≤ (18 * C)⁻¹ := by
    rw [Real.sqrt_le_left (by positivity)]
    have : h * torusDist y x / s ≤ c₂ := by
      rw [div_le_iff₀ hs0, ← hρs]
      exact hx
    exact this.trans (min_le_right _ _)
  have h8 : C * dataNorm h s y v f * Real.sqrt (h * torusDist y x / s) ≤
      C * (827 / 100 * ‖v y‖) * (18 * C)⁻¹ :=
    mul_le_mul (mul_le_mul_of_nonneg_left hD hC.le) h7 (Real.sqrt_nonneg _) (by positivity)
  have h9 : C * (827 / 100 * ‖v y‖) * (18 * C)⁻¹ = 827 / 1800 * ‖v y‖ := by
    field_simp
    ring
  have h10 := norm_sub_norm_le (v y) (v x)
  have h11 := norm_nonneg (v y)
  linarith

/-! ### The list over the annuli -/

/-- Of the radii `20 j`, `1 ≤ j ≤ k + 2`, at least `k` stay away from two given numbers. -/
private lemma sample_radii (k : ℕ) (D D' : ℝ) :
    k ≤ ((Finset.Icc 1 (k + 2)).filter fun j : ℕ =>
      6 < |20 * (j : ℝ) - D| ∧ 6 < |20 * (j : ℝ) - D'|).card := by
  have one : ∀ E : ℝ,
      ((Finset.Icc 1 (k + 2)).filter fun j : ℕ => |20 * (j : ℝ) - E| ≤ 6).card ≤ 1 := by
    intro E
    refine Finset.card_le_one.2 fun i hi j hj => ?_
    have h1 := abs_le.1 (Finset.mem_filter.1 hi).2
    have h2 := abs_le.1 (Finset.mem_filter.1 hj).2
    have h3 : (i : ℝ) < j + 1 := by linarith
    have h4 : (j : ℝ) < i + 1 := by linarith
    norm_cast at h3 h4
    omega
  have hsub : Finset.Icc 1 (k + 2) ⊆
      ((Finset.Icc 1 (k + 2)).filter fun j : ℕ =>
        6 < |20 * (j : ℝ) - D| ∧ 6 < |20 * (j : ℝ) - D'|) ∪
      (((Finset.Icc 1 (k + 2)).filter fun j : ℕ => |20 * (j : ℝ) - D| ≤ 6) ∪
        (Finset.Icc 1 (k + 2)).filter fun j : ℕ => |20 * (j : ℝ) - D'| ≤ 6) := by
    intro j hj
    simp only [Finset.mem_union, Finset.mem_filter, hj, true_and]
    rcases le_or_gt |20 * (j : ℝ) - D| 6 with h1 | h1
    · exact Or.inr (Or.inl h1)
    rcases le_or_gt |20 * (j : ℝ) - D'| 6 with h2 | h2
    · exact Or.inr (Or.inr h2)
    exact Or.inl ⟨h1, h2⟩
  have := (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add_left
    ((Finset.card_union_le _ _).trans (Nat.add_le_add (one D) (one D'))) _))
  rw [Nat.card_Icc] at this
  omega

/-- An increasing enumeration of a finite set of integers: the gaps are at least the gaps of the
indices. -/
private lemma sample_enum (K : Finset ℕ) : ∃ j : ℕ → ℕ, (∀ l < K.card, j l ∈ K) ∧
    ∀ l l', l < l' → l' < K.card → j l + (l' - l) ≤ j l' := by
  refine ⟨fun l => if hl : l < K.card then K.orderEmbOfFin rfl ⟨l, hl⟩ else 0, fun l hl => ?_,
    fun l l' hll hl' => ?_⟩
  · simp only [dite_eq_left hl]
    exact K.orderEmbOfFin_mem rfl _
  have hl : l < K.card := hll.trans hl'
  simp only [dite_eq_left hl, dite_eq_left hl']
  set e := K.orderEmbOfFin rfl
  have h1 : (Finset.Ioc (⟨l, hl⟩ : Fin K.card) ⟨l', hl'⟩).card ≤
      (Finset.Ioc (e ⟨l, hl⟩) (e ⟨l', hl'⟩)).card := by
    refine Finset.card_le_card_of_injOn e (fun t ht => ?_) e.injective.injOn
    rw [Finset.coe_Ioc, Set.mem_Ioc] at ht ⊢
    exact ⟨e.strictMono ht.1, e.monotone ht.2⟩
  rw [Fin.card_Ioc, Nat.card_Ioc] at h1
  have h2 : e ⟨l, hl⟩ ≤ e ⟨l', hl'⟩ := e.monotone (Fin.mk_le_mk.2 hll.le)
  dsimp only at h1
  omega

/-- The list over annuli of §21.6.1 for a free length `k` and level `μ`: radii `20, 40, …` through
`20 (k + 2)`, at most two of them omitted, one for the source `z` and one for a second site `z'`
(§43.4 [sub:joint-4]). -/
theorem annulus_list {C : ℝ} (hC : 0 < C) : ∃ C₁ c : ℝ, 0 < C₁ ∧ 0 < c ∧ c ≤ 1 / 400 ∧
    ∀ (N : ℕ) [NeZero N] (h u m₀ A μ ρ : ℝ) (k n : ℕ) (Y Z : Site N → ℝ) (a z z' : Site N) (b : ℂ)
    (v f : Site N → ℂ), AnnGood C h u m₀ Y Z → 0 < h → h ≤ 1 / 200 → 1 ≤ u →
    160 * ((k : ℝ) + 2) ≤ h * N →
    (∀ x, h * torusDist a x ≤ 20 * ((k : ℝ) + 2) + 4 →
      annPen h 1 m₀ Z v x = b * pointMass h z x + f x) →
    (∀ x, h * torusDist a x ≤ 20 * ((k : ℝ) + 2) + 4 → ‖v x‖ ≤ A) →
    Real.sqrt (ballSq h a (20 * ((k : ℝ) + 2) + 4) f) ≤ μ → 1 ≤ ‖v a‖ → 0 < μ →
    C₁ * u * (h * N) * Real.exp (60 * ((k : ℝ) + 2)) * μ ≤ 1 → 1 ≤ n → A ≤ 2 ^ n * μ → 0 < ρ →
    ρ * n ≤ c → ∃ y : ℕ → Site N,
      (∀ l < k, h * torusDist a (y l) ≤ 20 * ((k : ℝ) + 2) + 4) ∧
      (∀ l < k, ∀ x, h * torusDist (y l) x ≤ ρ →
        μ ≤ ‖v x‖ ∧ 2 ≤ h * torusDist z x ∧ 2 ≤ h * torusDist z' x) ∧
      ∀ l < k, ∀ l' < k, l ≠ l' → 5 * |(l : ℝ) - l'| + 1 ≤ h * torusDist (y l) (y l') := by
  obtain ⟨Ca, hCa, Hpt⟩ := annulus_point
  obtain ⟨c, hc, hc4, Hdisk⟩ := disk_of_point hC
  refine ⟨(2 * Ca + 2) * C, c, by positivity, hc, hc4, fun N _ h u m₀ A μ ρ k n Y Z a z z' b v f
    hG hh hh2 hu hR heq hA hf hva hμ hsmall hn hAn hρ hρn => ?_⟩
  have hρc : ρ ≤ c := le_trans (le_mul_of_one_le_right hρ.le (by exact_mod_cast hn)) hρn
  -- one kept radius
  have step : ∀ j : ℕ, 1 ≤ j → j ≤ k + 2 → 6 < |20 * (j : ℝ) - h * torusDist a z| →
      6 < |20 * (j : ℝ) - h * torusDist a z'| → ∃ y : Site N,
      20 * (j : ℝ) - 7 / 2 ≤ h * torusDist a y ∧ h * torusDist a y ≤ 20 * (j : ℝ) + 7 / 2 ∧
      ∀ x, h * torusDist y x ≤ ρ →
        μ ≤ ‖v x‖ ∧ 2 ≤ h * torusDist z x ∧ 2 ≤ h * torusDist z' x := by
    intro j hj1 hj2 hz hz'
    have hj1R : (1 : ℝ) ≤ j := by exact_mod_cast hj1
    have hj2R : (j : ℝ) ≤ k + 2 := by exact_mod_cast hj2
    obtain ⟨r, hr⟩ : ∃ r : ℝ, r = 20 * (j : ℝ) := ⟨_, rfl⟩
    rw [← hr] at hz hz' ⊢
    have hr20 : 20 ≤ r := by linarith
    have hrk : r ≤ 20 * ((k : ℝ) + 2) := by linarith
    have hsrc : 4 ≤ |h * torusDist a z - r| ∨ b = 0 := Or.inl (by
      rw [abs_sub_comm]
      linarith)
    have hφ : Real.sqrt (ballSq h a (r + 4) f) ≤ μ :=
      (sample_ball_mono a a f fun w hw => hw.trans (by linarith)).trans hf
    obtain ⟨x, hx1, hx2, hx3⟩ := Hpt N C h u m₀ μ Y Z a z r b v f hG hC hh hh2 hu (by linarith)
      (by linarith) hsrc (fun w hw => heq w (hw.trans (by linarith))) hva hφ
    have hvx : 2 * μ ≤ ‖v x‖ := by
      by_contra hlt
      rw [not_le] at hlt
      have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      have hR320 : 320 ≤ h * N := by linarith
      have hsr : Real.sqrt (h * N) * Real.sqrt r ≤ h * N := by
        have h1 := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (show r ≤ h * N by linarith))
          (Real.sqrt_nonneg (h * N))
        rwa [Real.mul_self_sqrt (by linarith)] at h1
      have hsR : Real.sqrt (h * N) ≤ h * N := by
        rw [Real.sqrt_le_left (by linarith)]
        nlinarith
      have h1 : Real.sqrt (h * N) * (Ca * Real.sqrt r * ‖v x‖ + μ) ≤
          (2 * Ca + 1) * (h * N) * μ := by
        have h2 : Ca * Real.sqrt r * ‖v x‖ ≤ Ca * Real.sqrt r * (2 * μ) :=
          mul_le_mul_of_nonneg_left hlt.le (by positivity)
        have h3 := mul_le_mul_of_nonneg_left (add_le_add h2 (le_refl μ))
          (Real.sqrt_nonneg (h * N))
        have h4 := mul_le_mul_of_nonneg_left hsr (show 0 ≤ 2 * Ca * μ by positivity)
        have h5 := mul_le_mul_of_nonneg_right hsR hμ.le
        linarith
      have h6 : 1 ≤ C * u * Real.exp (60 * ((k : ℝ) + 2)) * ((2 * Ca + 1) * (h * N) * μ) := by
        refine hx3.trans ?_
        have hee : Real.exp (3 * r) ≤ Real.exp (60 * ((k : ℝ) + 2)) :=
          Real.exp_le_exp.2 (by linarith)
        have hu0 : 0 ≤ u := by linarith
        calc C * u * Real.sqrt (h * N) * Real.exp (3 * r) * (Ca * Real.sqrt r * ‖v x‖ + μ)
            = C * u * Real.exp (3 * r) *
                (Real.sqrt (h * N) * (Ca * Real.sqrt r * ‖v x‖ + μ)) := by ring
          _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left hee (by positivity)) h1 (by positivity)
                (by positivity)
      have h7 : 0 < C * u * (h * N) * Real.exp (60 * ((k : ℝ) + 2)) * μ := by
        have hR0 : 0 < h * N := by linarith
        have hu0 : 0 < u := by linarith
        positivity
      linarith
    have far : ∀ w : Site N, 6 < |r - h * torusDist a w| → 3 < h * torusDist w x := by
      intro w hw
      have h1 := sample_tri hh.le a w x
      have h2 := sample_tri hh.le a x w
      rw [sample_dist_comm x w] at h2
      rcases lt_abs.1 hw with h3 | h3 <;> linarith
    have unit : ∀ w : Site N, h * torusDist x w ≤ 1 →
        h * torusDist a w ≤ 20 * ((k : ℝ) + 2) + 4 ∧ annPen h 1 m₀ Z v w = f w := by
      intro w hw
      have h1 := sample_tri hh.le a x w
      have h2 : h * torusDist a w ≤ 20 * ((k : ℝ) + 2) + 4 := by linarith
      have hwz : w ≠ z := fun e => by
        have h3 := far z hz
        rw [← e, sample_dist_comm w x] at h3
        linarith
      refine ⟨h2, ?_⟩
      rw [heq w h2, pointMass, ite_eq_right hwz, mul_zero, zero_add]
    have h2n : A ≤ 2 ^ n * (2 * μ) :=
      hAn.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
    obtain ⟨y, hy1, hy2⟩ := Hdisk N h u m₀ A (2 * μ) ρ n Y Z x v f hG hh
      (fun w hw => (unit w hw).2) (fun w hw => hA w (unit w hw).1) (by positivity) hvx
      ((sample_ball_mono x a f fun w hw => (unit w hw).1).trans (hf.trans (by linarith)))
      hn h2n hρ hρn
    have h3 := sample_tri hh.le a x y
    have h4 := sample_tri hh.le a y x
    rw [sample_dist_comm y x] at h4
    have away : ∀ w : Site N, 6 < |r - h * torusDist a w| → ∀ x', h * torusDist y x' ≤ ρ →
        2 ≤ h * torusDist w x' := by
      intro w hw x' hx'
      have h5 := far w hw
      have h6 := sample_tri hh.le w x' x
      have h7 := sample_tri hh.le x y x'
      rw [sample_dist_comm x' x] at h6
      linarith
    refine ⟨y, by linarith, by linarith, fun x' hx' => ⟨?_, away z hz x' hx', away z' hz' x' hx'⟩⟩
    have := hy2 x' hx'
    linarith
  -- the kept radii in increasing order
  have hcard := sample_radii k (h * torusDist a z) (h * torusDist a z')
  obtain ⟨j, hjmem, hjgap⟩ := sample_enum ((Finset.Icc 1 (k + 2)).filter fun j : ℕ =>
    6 < |20 * (j : ℝ) - h * torusDist a z| ∧ 6 < |20 * (j : ℝ) - h * torusDist a z'|)
  have hj : ∀ l < k, (1 ≤ j l ∧ j l ≤ k + 2) ∧ 6 < |20 * (j l : ℝ) - h * torusDist a z| ∧
      6 < |20 * (j l : ℝ) - h * torusDist a z'| := fun l hl => by
    have h1 := Finset.mem_filter.1 (hjmem l (hl.trans_le hcard))
    exact ⟨Finset.mem_Icc.1 h1.1, h1.2⟩
  choose! p hp1 hp2 hp3 using fun l (hl : l < k) =>
    step (j l) (hj l hl).1.1 (hj l hl).1.2 (hj l hl).2.1 (hj l hl).2.2
  have sep : ∀ l l', l < l' → l' < k → 5 * ((l' : ℝ) - l) + 1 ≤ h * torusDist (p l) (p l') := by
    intro l l' hll hl'
    have hg := Nat.cast_le (α := ℝ).2 (hjgap l l' hll (hl'.trans_le hcard))
    rw [Nat.cast_add, Nat.cast_sub hll.le] at hg
    have h1 := hp1 l' hl'
    have h2 := hp2 l (hll.trans hl')
    have h3 := sample_tri hh.le a (p l) (p l')
    have h4 : (l : ℝ) + 1 ≤ l' := by exact_mod_cast hll
    linarith
  refine ⟨p, fun l hl => ?_, hp3, fun l hl l' hl' hne => ?_⟩
  · have h1 : (j l : ℝ) ≤ k + 2 := by exact_mod_cast (hj l hl).1.2
    have h2 := hp2 l hl
    linarith
  rcases lt_or_gt_of_ne hne with hll | hll
  · have h1 : (l : ℝ) ≤ l' := by exact_mod_cast hll.le
    rw [abs_sub_comm, abs_of_nonneg (by linarith)]
    exact sep l l' hll hl'
  · have h1 : (l' : ℝ) ≤ l := by exact_mod_cast hll.le
    rw [abs_of_nonneg (by linarith), sample_dist_comm]
    exact sep l' l hll hl

end AndersonEdge.Annular
