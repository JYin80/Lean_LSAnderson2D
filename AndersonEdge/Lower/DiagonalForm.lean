module

public import AndersonEdge.Lower.CellMass
public import AndersonEdge.Warm.EdgeDefs

/-!
# The form bound of the inserted diagonal (§35.4)

(35.19) [eq:I20] for every collection of nonnegative masses, in units of sites: `h^{−2}[Pd]` in
`L²(μ)` is the diagonal matrix `diag(Pd)` in the counting norm, and `‖v‖²_{2,μ} = h²∑|v|²`.
-/

@[expose] public section

open Matrix
open Anderson2D (torusDist)
open AndersonEdge.Packet

noncomputable section

namespace AndersonEdge.Lower

variable {N : ℕ} [NeZero N]

/-- The cyclic distance is the size of the least representative of the difference. -/
private lemma diagonalForm_cyclic (a b : ZMod N) :
    cyclicDist a b = (a - b).valMinAbs.natAbs := by
  have h : (b - a).val = if a - b = 0 then 0 else N - (a - b).val := by
    rw [← ZMod.neg_val, neg_sub]
  rw [ZMod.valMinAbs_natAbs_eq_min, cyclicDist, h]
  by_cases h0 : a - b = 0
  · simp [h0]
  · rw [ite_eq_right h0]

/-- Residues that differ by the integer `t` have cyclic distance at most `|t|`. -/
private lemma diagonalForm_le {a b : ZMod N} (t : ℤ) (ht : a - b = (t : ZMod N)) :
    cyclicDist a b ≤ t.natAbs := by
  rw [diagonalForm_cyclic]
  exact ZMod.natAbs_min_of_le_div_two N _ t (by rw [ZMod.coe_valMinAbs, ht])
    (ZMod.natAbs_valMinAbs_le _)

/-- The triangle inequality for the cyclic distance. -/
private lemma diagonalForm_cyclic_triangle (a b c : ZMod N) :
    cyclicDist a c ≤ cyclicDist a b + cyclicDist b c := by
  rw [diagonalForm_cyclic a b, diagonalForm_cyclic b c]
  refine (diagonalForm_le ((a - b).valMinAbs + (b - c).valMinAbs) ?_).trans
    (Int.natAbs_add_le _ _)
  rw [Int.cast_add, ZMod.coe_valMinAbs, ZMod.coe_valMinAbs]
  ring

/-- The triangle inequality for the distance on the torus. -/
private lemma diagonalForm_triangle (a b c : Site N) :
    torusDist a c ≤ torusDist a b + torusDist b c := by
  unfold torusDist
  exact max_le
    ((diagonalForm_cyclic_triangle _ b.1 _).trans
      (add_le_add (le_max_left _ _) (le_max_left _ _)))
    ((diagonalForm_cyclic_triangle _ b.2 _).trans
      (add_le_add (le_max_right _ _) (le_max_right _ _)))

omit [NeZero N] in
/-- The distance between two sites is the distance of their difference from the origin. -/
private lemma diagonalForm_dist_sub (z x : Site N) : torusDist z x = torusDist (x - z) 0 := by
  have h : ∀ a b : ZMod N, cyclicDist a b = cyclicDist (b - a) 0 := by
    intro a b
    unfold cyclicDist
    rw [sub_zero, zero_sub, neg_sub, min_comm]
  unfold torusDist
  rw [h z.1, h z.2]
  simp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_zero, Prod.snd_zero]

/-- The two ends of a bond are at distance at most one. -/
private lemma diagonalForm_bond (z e : Site N) (he : e = (1, 0) ∨ e = (0, 1)) :
    torusDist (z + e) z ≤ 1 ∧ torusDist z (z + e) ≤ 1 := by
  have up : ∀ a : ZMod N, ∀ t : ℤ, t.natAbs ≤ 1 →
      cyclicDist (a + (t : ZMod N)) a ≤ 1 := fun a t ht =>
    (diagonalForm_le t (add_sub_cancel_left _ _)).trans ht
  have down : ∀ a : ZMod N, ∀ t : ℤ, t.natAbs ≤ 1 →
      cyclicDist a (a + (t : ZMod N)) ≤ 1 := fun a t ht =>
    (diagonalForm_le (-t) (by push_cast; ring)).trans (by rwa [Int.natAbs_neg])
  obtain ⟨t₁, t₂, h₁, h₂, rfl⟩ :
      ∃ t₁ t₂ : ℤ, t₁.natAbs ≤ 1 ∧ t₂.natAbs ≤ 1 ∧ e = ((t₁ : ZMod N), (t₂ : ZMod N)) := by
    rcases he with rfl | rfl
    · exact ⟨1, 0, le_rfl, Nat.zero_le _, by simp⟩
    · exact ⟨0, 1, Nat.zero_le _, le_rfl, by simp⟩
  exact ⟨max_le (up z.1 t₁ h₁) (up z.2 t₂ h₂), max_le (down z.1 t₁ h₁) (down z.2 t₂ h₂)⟩

/-- Summed over all centres, the balls of one radius count every site equally often. -/
private lemma diagonalForm_exchange (h r : ℝ) (F : Site N → ℝ) :
    ∑ x : Site N, ∑ z with h * (torusDist z x : ℝ) ≤ r, F z =
      ((Finset.univ.filter fun w : Site N => h * (torusDist w 0 : ℝ) ≤ r).card : ℝ) *
        ∑ z, F z := by
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
    Finset.card_equiv (t := Finset.univ.filter fun w : Site N => h * (torusDist w 0 : ℝ) ≤ r)
      (Equiv.subRight z) fun x => by simp [diagonalForm_dist_sub z x]]

/-- Five intervals of `2m + 1` integers cover the integers of size at most `4m + 3`. -/
private lemma diagonalForm_five {m : ℕ} (hm : 1 ≤ m) (t : ℤ) (ht : t.natAbs ≤ 4 * m + 3) :
    ∃ α ∈ Finset.Icc (-2 : ℤ) 2, (t - α * (2 * m + 1)).natAbs ≤ m := by
  by_cases h1 : t ≤ -3 * (m : ℤ) - 2
  · exact ⟨-2, by decide, by omega⟩
  by_cases h2 : t ≤ -(m : ℤ) - 1
  · exact ⟨-1, by decide, by omega⟩
  by_cases h3 : t ≤ (m : ℤ)
  · exact ⟨0, by decide, by omega⟩
  by_cases h4 : t ≤ 3 * (m : ℤ) + 1
  · exact ⟨1, by decide, by omega⟩
  exact ⟨2, by decide, by omega⟩

/-- A ball of radius `4 / h` has at most `25` times as many sites as a ball of radius `1 / h`. -/
private lemma diagonalForm_card {h : ℝ} (hh : 0 < h) (h1 : h ≤ 1) :
    (Finset.univ.filter fun w : Site N => h * (torusDist w 0 : ℝ) ≤ 4).card ≤
      25 * (Finset.univ.filter fun w : Site N => h * (torusDist w 0 : ℝ) ≤ 1).card := by
  set m := ⌊1 / h⌋₊ with hmdef
  have hm1 : 1 ≤ m := Nat.le_floor (by rw [Nat.cast_one]; exact (one_le_div hh).2 h1)
  have hmh : h * (m : ℝ) ≤ 1 := (le_div_iff₀' hh).1 (Nat.floor_le (one_div_pos.2 hh).le)
  have hlt : 1 < h * ((m : ℝ) + 1) := (div_lt_iff₀' hh).1 (Nat.lt_floor_add_one (1 / h))
  set c : ℤ × ℤ → Site N := fun α =>
    (((α.1 * (2 * m + 1) : ℤ) : ZMod N), ((α.2 * (2 * m + 1) : ℤ) : ZMod N)) with hc
  set I := Finset.Icc (-2 : ℤ) 2 with hI
  have hcover : (Finset.univ.filter fun w : Site N => h * (torusDist w 0 : ℝ) ≤ 4) ⊆
      (I ×ˢ I).biUnion fun α =>
        Finset.univ.filter fun w : Site N => h * (torusDist w (c α) : ℝ) ≤ 1 := by
    intro w hw
    have hw4 := (Finset.mem_filter.1 hw).2
    have hd : torusDist w 0 ≤ 4 * m + 3 := by
      have h2 : h * (torusDist w 0 : ℝ) < h * ((4 * m + 3 : ℕ) + 1) := by
        push_cast
        nlinarith
      have h3 : (torusDist w 0 : ℝ) < (4 * m + 3 : ℕ) + 1 := lt_of_mul_lt_mul_left h2 hh.le
      have h4 : torusDist w 0 < 4 * m + 3 + 1 := by exact_mod_cast h3
      omega
    have key : ∀ a : ZMod N, cyclicDist a 0 ≤ 4 * m + 3 →
        ∃ α ∈ I, cyclicDist a ((α * (2 * m + 1) : ℤ) : ZMod N) ≤ m := by
      intro a ha
      rw [diagonalForm_cyclic, sub_zero] at ha
      obtain ⟨α, hα, h2⟩ := diagonalForm_five hm1 _ ha
      refine ⟨α, hα, (diagonalForm_le (a.valMinAbs - α * (2 * m + 1)) ?_).trans h2⟩
      rw [Int.cast_sub, ZMod.coe_valMinAbs]
    obtain ⟨α, hα, g1⟩ := key w.1 ((le_max_left _ _).trans hd)
    obtain ⟨β, hβ, g2⟩ := key w.2 ((le_max_right _ _).trans hd)
    have g : torusDist w (c (α, β)) ≤ m := max_le g1 g2
    refine Finset.mem_biUnion.2 ⟨(α, β), Finset.mem_product.2 ⟨hα, hβ⟩,
      Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩⟩
    exact (mul_le_mul_of_nonneg_left (by exact_mod_cast g) hh.le).trans hmh
  have htr : ∀ α, (Finset.univ.filter fun w : Site N => h * (torusDist w (c α) : ℝ) ≤ 1).card =
      (Finset.univ.filter fun w : Site N => h * (torusDist w 0 : ℝ) ≤ 1).card := fun α =>
    Finset.card_equiv (Equiv.subLeft (c α)) fun w => by simp [diagonalForm_dist_sub w (c α)]
  have h25 : (I ×ˢ I).card = 25 := by rw [hI]; decide
  refine (Finset.card_le_card hcover).trans (Finset.card_biUnion_le.trans (le_of_eq ?_))
  rw [Finset.sum_congr rfl fun α _ => htr α, Finset.sum_const, h25, smul_eq_mul]

/-- Cauchy–Schwarz and Young on one set: a weight with second norm at most `L` against a function
whose fourth power sum is at most `C a b`. -/
private lemma diagonalForm_young {ι : Type*} (s : Finset ι) (d v : ι → ℝ) {L C a b ε : ℝ}
    (hε : 0 < ε) (hC : 0 ≤ C) (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : ∑ i ∈ s, d i ^ 2 ≤ L ^ 2)
    (hv : ∑ i ∈ s, v i ^ 4 ≤ C * a * b) :
    ∑ i ∈ s, |d i| * v i ^ 2 ≤ ε * b + C * L ^ 2 * a / (4 * ε) := by
  have hT : 0 ≤ ∑ i ∈ s, |d i| * v i ^ 2 :=
    Finset.sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (sq_nonneg _)
  have hR : 0 ≤ ε * b + C * L ^ 2 * a / (4 * ε) :=
    add_nonneg (mul_nonneg hε.le hb)
      (div_nonneg (mul_nonneg (mul_nonneg hC (sq_nonneg _)) ha) (by positivity))
  refine (sq_le_sq₀ hT hR).1 ?_
  have h1 := Finset.sum_mul_sq_le_sq_mul_sq s (fun i => |d i|) (fun i => v i ^ 2)
  simp only [sq_abs, ← pow_mul, Nat.reduceMul] at h1
  have h2 : (∑ i ∈ s, d i ^ 2) * ∑ i ∈ s, v i ^ 4 ≤ L ^ 2 * (C * a * b) :=
    mul_le_mul hd hv (Finset.sum_nonneg fun i _ => by positivity) (sq_nonneg _)
  have e : 4 * (ε * b) * (C * L ^ 2 * a / (4 * ε)) = L ^ 2 * (C * a * b) := by
    field_simp
  refine (h1.trans h2).trans ?_
  rw [← e]
  nlinarith [sq_nonneg (ε * b - C * L ^ 2 * a / (4 * ε))]

omit [NeZero N] in
/-- The gradient energy over the bonds inside a set is nonnegative. -/
private lemma diagonalForm_box_nonneg (S : Finset (Site N)) (f : Site N → ℂ) :
    0 ≤ boxEnergy S f := by
  have h : ∀ g : Site N → ℝ, 0 ≤ gradOn S g := fun g =>
    Finset.sum_nonneg fun _ _ => by
      refine add_nonneg ?_ ?_ <;> split_ifs
      exacts [sq_nonneg _, le_rfl, sq_nonneg _, le_rfl]
  exact add_nonneg (h _) (h _)

/-- The absolute form of the real diagonal `Z` is at most `ε⟨f, (4 − A)f⟩ + κ‖f‖²`. For `ε = 1/4`
this contains the condition `PotForm κ Z` of (22.3) [eq:G29]. -/
def FormSmall (ε κ : ℝ) (Z : Site N → ℝ) : Prop :=
  ∀ f : Site N → ℂ, ∑ x, |Z x| * ‖f x‖ ^ 2 ≤ ε * gridEnergy f + κ * ∑ x, ‖f x‖ ^ 2

/-- Sums, smaller masses, and the relation with `PotForm`; several such terms are added in §35.4. -/
theorem formSmall_rules {ε₁ ε₂ κ₁ κ₂ : ℝ} {Z₁ Z₂ : Site N → ℝ} (h₁ : FormSmall ε₁ κ₁ Z₁)
    (h₂ : FormSmall ε₂ κ₂ Z₂) :
    FormSmall (ε₁ + ε₂) (κ₁ + κ₂) (Z₁ + Z₂) ∧
      (∀ Z : Site N → ℝ, (∀ x, |Z x| ≤ |Z₁ x|) → FormSmall ε₁ κ₁ Z) ∧
      (ε₁ ≤ 1 / 4 → PotForm κ₁ Z₁) := by
  refine ⟨fun f => ?_, fun Z hZ f => ?_, fun hε f => ?_⟩
  · have h : ∑ x, |(Z₁ + Z₂) x| * ‖f x‖ ^ 2 ≤
        (∑ x, |Z₁ x| * ‖f x‖ ^ 2) + ∑ x, |Z₂ x| * ‖f x‖ ^ 2 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun x _ => ?_
      rw [Pi.add_apply, ← add_mul]
      exact mul_le_mul_of_nonneg_right (abs_add_le _ _) (sq_nonneg _)
    linarith [h₁ f, h₂ f]
  · exact (Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (hZ x) (sq_nonneg _)).trans
      (h₁ f)
  · rw [hopForm_eq_energy]
    have hE : 0 ≤ gridEnergy f := Finset.sum_nonneg fun _ _ => by positivity
    have h : |∑ x, Z₁ x * ‖f x‖ ^ 2| ≤ ∑ x, |Z₁ x| * ‖f x‖ ^ 2 := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun x _ => ?_)
      rw [abs_mul, abs_of_nonneg (sq_nonneg ‖f x‖)]
    nlinarith [h₁ f, mul_le_mul_of_nonneg_right hε hE]

/-- The fourth norm on a scaled unit ball against the second norm and the energy on the ball of
radius `4`, with a fixed collar; in place of the interpolation with the eighth norm in §35.4. -/
theorem local_fourth : ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) [NeZero N] (h : ℝ), 0 < h → h ≤ 1 → 1 ≤ h * N →
    ∀ (f : Site N → ℂ) (x : Site N),
      ∑ z with h * (torusDist z x : ℝ) ≤ 1, ‖f z‖ ^ 4 ≤
        C * (∑ z with h * (torusDist z x : ℝ) ≤ 4, ‖f z‖ ^ 2) *
          ∑ z with h * (torusDist z x : ℝ) ≤ 4, (h ^ 2 * ‖f z‖ ^ 2 +
            (‖f (z + (1, 0)) - f z‖ ^ 2 + ‖f (z + (0, 1)) - f z‖ ^ 2)) := by
  obtain ⟨C, hC, hlad⟩ := lat_ladyzhenskaya
  refine ⟨5 * C, by positivity, fun N _ h hh h1 hN f x => ?_⟩
  -- the cutoff: one on the ball of radius `1 / h`, zero outside the ball of radius `2 / h`
  set χ : Site N → ℝ := fun z => max (min (2 - h * (torusDist z x : ℝ)) 1) 0 with hχ
  set g : Site N → ℝ := fun z => χ z * ‖f z‖ with hg
  set B := Finset.univ.filter fun z : Site N => h * (torusDist z x : ℝ) ≤ 4 with hB
  have hχ0 : ∀ z, 0 ≤ χ z := fun z => le_max_right _ _
  have hχ1 : ∀ z, χ z ≤ 1 := fun z => max_le (min_le_right _ _) zero_le_one
  have hχfar : ∀ z, 2 ≤ h * (torusDist z x : ℝ) → χ z = 0 := fun z hz =>
    max_eq_right ((min_le_left _ _).trans (by linarith))
  have hχnear : ∀ z, h * (torusDist z x : ℝ) ≤ 1 → χ z = 1 := fun z hz => by
    simp only [hχ]
    rw [min_eq_right (by linarith), max_eq_left zero_le_one]
  have hgsq : ∀ z, g z ^ 2 ≤ if z ∈ B then ‖f z‖ ^ 2 else 0 := by
    intro z
    split_ifs with hz
    · simp only [hg, mul_pow]
      exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (hχ0 z) (hχ1 z))
    · have h4 : 4 < h * (torusDist z x : ℝ) :=
        lt_of_not_ge fun h4 => hz (Finset.mem_filter.2 ⟨Finset.mem_univ _, h4⟩)
      simp only [hg, hχfar z (by linarith), zero_mul, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, le_refl]
  have hbond : ∀ z e : Site N, e = (1, 0) ∨ e = (0, 1) → (g (z + e) - g z) ^ 2 ≤
      if z ∈ B then 2 * ‖f (z + e) - f z‖ ^ 2 + 2 * h ^ 2 * ‖f z‖ ^ 2 else 0 := by
    intro z e he
    obtain ⟨b1, b2⟩ := diagonalForm_bond z e he
    have t1 : (torusDist (z + e) x : ℝ) ≤ torusDist z x + 1 := by
      have := (diagonalForm_triangle (z + e) z x).trans (add_le_add b1 le_rfl)
      rw [add_comm 1] at this
      exact_mod_cast this
    have t2 : (torusDist z x : ℝ) ≤ torusDist (z + e) x + 1 := by
      have := (diagonalForm_triangle z (z + e) x).trans (add_le_add b2 le_rfl)
      rw [add_comm 1] at this
      exact_mod_cast this
    split_ifs with hz
    · have hlip : |χ (z + e) - χ z| ≤ h := by
        refine (abs_max_sub_max_le_abs _ _ _).trans
          ((abs_min_sub_min_le_max _ _ _ _).trans ?_)
        rw [sub_self, abs_zero, max_le_iff, abs_le]
        refine ⟨⟨?_, ?_⟩, hh.le⟩
        · nlinarith [mul_le_mul_of_nonneg_left t1 hh.le]
        · nlinarith [mul_le_mul_of_nonneg_left t2 hh.le]
      have hab : |g (z + e) - g z| ≤ ‖f (z + e) - f z‖ + h * ‖f z‖ := by
        have e1 : g (z + e) - g z =
            χ (z + e) * (‖f (z + e)‖ - ‖f z‖) + (χ (z + e) - χ z) * ‖f z‖ := by
          simp only [hg]; ring
        rw [e1]
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [abs_mul, abs_of_nonneg (hχ0 _)]
          exact (mul_le_of_le_one_left (abs_nonneg _) (hχ1 _)).trans (abs_norm_sub_norm_le _ _)
        · rw [abs_mul, abs_of_nonneg (norm_nonneg (f z))]
          exact mul_le_mul_of_nonneg_right hlip (norm_nonneg _)
      have hsq := pow_le_pow_left₀ (abs_nonneg _) hab 2
      rw [sq_abs] at hsq
      nlinarith [sq_nonneg (‖f (z + e) - f z‖ - h * ‖f z‖)]
    · have h4 : 4 < h * (torusDist z x : ℝ) :=
        lt_of_not_ge fun h4 => hz (Finset.mem_filter.2 ⟨Finset.mem_univ _, h4⟩)
      have h5 : 2 ≤ h * (torusDist (z + e) x : ℝ) := by
        nlinarith [mul_le_mul_of_nonneg_left t2 hh.le]
      simp only [hg, hχfar z (by linarith), hχfar (z + e) h5, zero_mul, sub_self, ne_eq,
        OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, le_refl]
  have hsum : ∀ F : Site N → ℝ, ∑ z, (if z ∈ B then F z else 0) = ∑ z ∈ B, F z := fun F => by
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  have hmass : ∑ z, g z ^ 2 ≤ ∑ z ∈ B, ‖f z‖ ^ 2 :=
    (Finset.sum_le_sum fun z _ => hgsq z).trans_eq (hsum _)
  have hgrad : latGrad g ≤ ∑ z ∈ B, ((2 * ‖f (z + (1, 0)) - f z‖ ^ 2 + 2 * h ^ 2 * ‖f z‖ ^ 2) +
      (2 * ‖f (z + (0, 1)) - f z‖ ^ 2 + 2 * h ^ 2 * ‖f z‖ ^ 2)) := by
    unfold latGrad
    rw [← hsum]
    refine Finset.sum_le_sum fun z _ => ?_
    refine (add_le_add (hbond z (1, 0) (Or.inl rfl)) (hbond z (0, 1) (Or.inr rfl))).trans_eq ?_
    split_ifs
    · rfl
    · exact add_zero _
  have hH1 : latH1 h g ≤ 5 * ∑ z ∈ B, (h ^ 2 * ‖f z‖ ^ 2 +
      (‖f (z + (1, 0)) - f z‖ ^ 2 + ‖f (z + (0, 1)) - f z‖ ^ 2)) := by
    unfold latH1 latMass
    refine (add_le_add (mul_le_mul_of_nonneg_left hmass (sq_nonneg h)) hgrad).trans ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun z _ => ?_
    nlinarith [sq_nonneg ‖f (z + (1, 0)) - f z‖, sq_nonneg ‖f (z + (0, 1)) - f z‖]
  have hH10 : 0 ≤ latH1 h g :=
    add_nonneg (mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
      (Finset.sum_nonneg fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _))
  have hfour : ∑ z, g z ^ 4 ≤ C * (∑ z, g z ^ 2) * latH1 h g := by
    have h2 := hlad N h hh h1 hN g
    have e : C * latMass h g * latH1 h g = h ^ 2 * (C * (∑ z, g z ^ 2) * latH1 h g) := by
      unfold latMass; ring
    rw [e] at h2
    exact le_of_mul_le_mul_left h2 (pow_pos hh 2)
  have hunit : ∑ z with h * (torusDist z x : ℝ) ≤ 1, ‖f z‖ ^ 4 ≤ ∑ z, g z ^ 4 := by
    refine (Finset.sum_le_sum fun z hz => le_of_eq ?_).trans
      (Finset.sum_le_univ_sum_of_nonneg (s := Finset.univ.filter fun z : Site N =>
        h * (torusDist z x : ℝ) ≤ 1) fun z => by positivity)
    simp only [hg, hχnear z (Finset.mem_filter.1 hz).2, one_mul]
  have ha : 0 ≤ ∑ z ∈ B, ‖f z‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  refine (hunit.trans hfour).trans ?_
  refine (mul_le_mul (mul_le_mul_of_nonneg_left hmass hC.le) hH1 hH10
    (mul_nonneg hC.le ha)).trans_eq ?_
  ring

/-- The form of a density with (35.3) [eq:I3]; for `h > e^{−H₀}`, where the diagonal is not moved,
this is (35.19) [eq:I20]. The power of `K` is explicit. -/
theorem localSq_formSmall : ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) [NeZero N] (h K ε : ℝ), 0 < h → h ≤ 1 →
    1 ≤ h * N → 1 ≤ K → 0 < ε → ε ≤ 1 → ∀ d : Site N → ℝ, LocalSq h K d →
      FormSmall ε (C * K ^ 2 / ε * h ^ 2) d := by
  obtain ⟨C, hC, H⟩ := local_fourth
  refine ⟨(1 + 625 * C) / 2, by positivity, fun N _ h K ε hh h1 hN hK hε hε1 d hd f => ?_⟩
  have hx : ∀ x : Site N, ∑ z with h * (torusDist z x : ℝ) ≤ 1, |d z| * ‖f z‖ ^ 2 ≤
      (ε / 50) * (∑ z with h * (torusDist z x : ℝ) ≤ 4, (h ^ 2 * ‖f z‖ ^ 2 +
        (‖f (z + (1, 0)) - f z‖ ^ 2 + ‖f (z + (0, 1)) - f z‖ ^ 2))) +
      C * (h * K) ^ 2 * (∑ z with h * (torusDist z x : ℝ) ≤ 4, ‖f z‖ ^ 2) / (4 * (ε / 50)) :=
    fun x => diagonalForm_young _ d (fun z => ‖f z‖) (by positivity) hC.le
      (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      (Finset.sum_nonneg fun _ _ => by positivity) (hd x) (H N h hh h1 hN f x)
  have hsum := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => hx x
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div, ← Finset.mul_sum,
    diagonalForm_exchange, diagonalForm_exchange, diagonalForm_exchange] at hsum
  have hE : ∑ z, (h ^ 2 * ‖f z‖ ^ 2 +
      (‖f (z + (1, 0)) - f z‖ ^ 2 + ‖f (z + (0, 1)) - f z‖ ^ 2)) =
      h ^ 2 * (∑ z, ‖f z‖ ^ 2) + gridEnergy f := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    unfold gridEnergy
    rfl
  have hE0 : 0 ≤ gridEnergy f := Finset.sum_nonneg fun _ _ => by positivity
  have hM0 : 0 ≤ ∑ z, ‖f z‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [hE] at hsum
  have hn : ((Finset.univ.filter fun w : Site N => h * (torusDist w 0 : ℝ) ≤ 4).card : ℝ) ≤
      25 * (Finset.univ.filter fun w : Site N => h * (torusDist w 0 : ℝ) ≤ 1).card := by
    exact_mod_cast diagonalForm_card hh h1
  have hn1 : (0 : ℝ) < (Finset.univ.filter fun w : Site N => h * (torusDist w 0 : ℝ) ≤ 1).card := by
    refine Nat.cast_pos.2 (Finset.card_pos.2 ⟨0, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩⟩)
    have : torusDist (0 : Site N) 0 = 0 := by
      simp [torusDist, cyclicDist]
    rw [this, Nat.cast_zero, mul_zero]
    exact zero_le_one
  set n₁ := ((Finset.univ.filter fun w : Site N => h * (torusDist w 0 : ℝ) ≤ 1).card : ℝ) with hn₁
  set n₄ := ((Finset.univ.filter fun w : Site N => h * (torusDist w 0 : ℝ) ≤ 4).card : ℝ) with hn₄
  set M := ∑ z, ‖f z‖ ^ 2 with hM
  set E := gridEnergy f
  set Z := ∑ z, |d z| * ‖f z‖ ^ 2 with hZ
  set R := ε / 50 * (h ^ 2 * M + E) + C * (h * K) ^ 2 * M / (4 * (ε / 50)) with hR
  have hR0 : 0 ≤ R := by positivity
  have h2 : n₁ * Z ≤ n₁ * (25 * R) := by
    have e : ε / 50 * (n₄ * (h ^ 2 * M + E)) + C * (h * K) ^ 2 * (n₄ * M) / (4 * (ε / 50)) =
        n₄ * R := by rw [hR]; ring
    rw [e] at hsum
    exact hsum.trans ((mul_le_mul_of_nonneg_right hn hR0).trans_eq (by ring))
  have h3 : Z ≤ 25 * R := le_of_mul_le_mul_left h2 hn1
  have h4 : ε ≤ K ^ 2 / ε := by
    rw [le_div_iff₀ hε]
    nlinarith
  have e : 25 * R = ε / 2 * E + ε / 2 * (h ^ 2 * M) + 625 / 2 * C * (K ^ 2 / ε) * (h ^ 2 * M) := by
    rw [hR]; field_simp; ring
  have e' : (1 + 625 * C) / 2 * K ^ 2 / ε * h ^ 2 * M =
      K ^ 2 / ε / 2 * (h ^ 2 * M) + 625 / 2 * C * (K ^ 2 / ε) * (h ^ 2 * M) := by
    field_simp
  rw [e']
  have h5 : ε / 2 * (h ^ 2 * M) ≤ K ^ 2 / ε / 2 * (h ^ 2 * M) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have h6 : ε / 2 * E ≤ ε * E := mul_le_mul_of_nonneg_right (by linarith) hE0
  linarith

/-- (35.19) [eq:I20]: for masses `b_J` of a diagonal with (35.3) [eq:I3] on cells of scaled side at
most `hn`, and one site `p_J` in every cell, `∑_J b_J|v(p_J)|² ≤ ε‖∇v‖² + (CK²/ε)h²‖v‖²` as soon as
`CKhn(1 + log n) ≤ ε`. -/
theorem masses_form : ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) [NeZero N] (h K ε : ℝ), 0 < h → h ≤ 1 →
    1 ≤ h * N → 1 ≤ K → 0 < ε → ε ≤ 1 → ∀ (ι : Type) (J : Finset ι) (corner : ι → Site N)
      (s₁ s₂ : ι → ℕ) (n : ℕ), CellFamily J corner s₁ s₂ n → h * n ≤ 1 →
      C * K * (h * n) * (1 + Real.log n) ≤ ε → ∀ d : Site N → ℝ, LocalSq h K d →
      ∀ (b : ι → ℝ) (p : ι → Site N), (∀ j ∈ J, 0 ≤ b j ∧
        b j ≤ ∑ x ∈ latBox (corner j) (s₁ j) (s₂ j), |d x|) →
      (∀ j ∈ J, p j ∈ latBox (corner j) (s₁ j) (s₂ j)) → ∀ v : Site N → ℂ,
        ∑ j ∈ J, b j * ‖v (p j)‖ ^ 2 ≤
          ε * gridEnergy v + C * K ^ 2 / ε * h ^ 2 * ∑ x, ‖v x‖ ^ 2 := by
  obtain ⟨C₃, hC₃, H₃⟩ := localSq_formSmall
  obtain ⟨CP, hCP, HP⟩ := point_sub_boxMean
  refine ⟨max (200 * C₃) (4 * CP), lt_max_of_lt_left (by positivity),
    fun N _ h K ε hh h1 hN hK hε hε1 ι J corner s₁ s₂ n hJ hn hsmall d hd b p hb hp v => ?_⟩
  have hK0 : 0 ≤ K := zero_le_one.trans hK
  have hb0 : ∀ j ∈ J, 0 ≤ b j := fun j hj => (hb j hj).1
  have hbd : ∀ j ∈ J, b j ≤ ∑ x ∈ latBox (corner j) (s₁ j) (s₂ j), |d x| :=
    fun j hj => (hb j hj).2
  have hlog : 0 ≤ Real.log n := Real.log_natCast_nonneg n
  have hE0 : 0 ≤ gridEnergy v := Finset.sum_nonneg fun _ _ => by positivity
  have hM0 : 0 ≤ ∑ x, ‖v x‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  set T := h * n * K * (CP * (1 + Real.log n)) with hT
  have hT0 : 0 ≤ T := by positivity
  -- the oscillation on each cell, by (35.18)
  have hosc : ∀ j ∈ J, b j * ‖v (p j) - boxMean (corner j) (s₁ j) (s₂ j) v‖ ^ 2 ≤
      T * boxEnergy (latBox (corner j) (s₁ j) (s₂ j)) v := by
    intro j hj
    have hs1 := hJ.side_fst j hj
    have hs2 := hJ.side_snd j hj
    have hr := hJ.ratio j hj
    have hmean := HP N (corner j) (s₁ j) (s₂ j) hs1.1 hs2.1 (hs1.2.trans hJ.fit)
      (hs2.2.trans hJ.fit) hr.1 hr.2 v (p j) (hp j hj)
    have hmass : b j ≤ h * n * K :=
      (hbd j hj).trans (cellMass_le hh hK0 hd (corner j) hs1.2 hs2.2 hn hJ.fit)
    have hl : Real.log (s₁ j) ≤ Real.log n :=
      Real.log_le_log (by exact_mod_cast hs1.1) (by exact_mod_cast hs1.2)
    have hbox := diagonalForm_box_nonneg (latBox (corner j) (s₁ j) (s₂ j)) v
    have hmean' : ‖v (p j) - boxMean (corner j) (s₁ j) (s₂ j) v‖ ^ 2 ≤
        CP * (1 + Real.log n) * boxEnergy (latBox (corner j) (s₁ j) (s₂ j)) v :=
      hmean.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by linarith) hCP.le) hbox)
    refine (mul_le_mul hmass hmean' (sq_nonneg _) (by positivity)).trans_eq ?_
    rw [hT]; ring
  have hoscsum : ∑ j ∈ J, b j * ‖v (p j) - boxMean (corner j) (s₁ j) (s₂ j) v‖ ^ 2 ≤
      T * gridEnergy v := by
    refine (Finset.sum_le_sum hosc).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (boxEnergy_sum_le J _ hJ.disjoint v) hT0
  have hTε : 2 * T ≤ ε / 2 := by
    have h4 : 4 * CP * (K * (h * n) * (1 + Real.log n)) ≤
        max (200 * C₃) (4 * CP) * (K * (h * n) * (1 + Real.log n)) :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
    have e1 : 2 * T = 4 * CP * (K * (h * n) * (1 + Real.log n)) / 2 := by rw [hT]; ring
    have e2 : max (200 * C₃) (4 * CP) * (K * (h * n) * (1 + Real.log n)) =
        max (200 * C₃) (4 * CP) * K * (h * n) * (1 + Real.log n) := by ring
    rw [e1]
    linarith
  -- the means, by the density of the masses
  have hρ0 : ∀ x, 0 ≤ cellDensity J corner s₁ s₂ b x := fun x => by
    refine Finset.sum_nonneg fun j hj => ?_
    split_ifs
    exacts [div_nonneg (hb0 j hj) (by positivity), le_rfl]
  have hmeans : ∑ j ∈ J, b j * ‖boxMean (corner j) (s₁ j) (s₂ j) v‖ ^ 2 ≤
      ε / 4 * gridEnergy v + 100 * C₃ * (K ^ 2 / ε) * (h ^ 2 * ∑ x, ‖v x‖ ^ 2) := by
    refine (cellMean_sum_le hJ hb0 v).trans ?_
    have h3 := H₃ N h (5 * K) (ε / 4) hh h1 hN (by linarith) (by positivity) (by linarith)
      _ (cellDensity_localSq hJ hh hn hd hb0 hbd) v
    simp only [abs_of_nonneg (hρ0 _)] at h3
    refine h3.trans_eq ?_
    field_simp
    ring
  have hsplit : ∑ j ∈ J, b j * ‖v (p j)‖ ^ 2 ≤
      2 * (∑ j ∈ J, b j * ‖boxMean (corner j) (s₁ j) (s₂ j) v‖ ^ 2) +
        2 * ∑ j ∈ J, b j * ‖v (p j) - boxMean (corner j) (s₁ j) (s₂ j) v‖ ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j hj => ?_
    have h2 := pow_le_pow_left₀ (norm_nonneg _)
      (norm_le_norm_add_norm_sub' (v (p j)) (boxMean (corner j) (s₁ j) (s₂ j) v)) 2
    have h3 : ‖v (p j)‖ ^ 2 ≤ 2 * ‖boxMean (corner j) (s₁ j) (s₂ j) v‖ ^ 2 +
        2 * ‖v (p j) - boxMean (corner j) (s₁ j) (s₂ j) v‖ ^ 2 := by
      nlinarith [sq_nonneg (‖boxMean (corner j) (s₁ j) (s₂ j) v‖ -
        ‖v (p j) - boxMean (corner j) (s₁ j) (s₂ j) v‖)]
    exact (mul_le_mul_of_nonneg_left h3 (hb0 j hj)).trans_eq (by ring)
  have hC : 200 * C₃ * (K ^ 2 / ε) * (h ^ 2 * ∑ x, ‖v x‖ ^ 2) ≤
      max (200 * C₃) (4 * CP) * (K ^ 2 / ε) * (h ^ 2 * ∑ x, ‖v x‖ ^ 2) :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) (by positivity)
  have e : max (200 * C₃) (4 * CP) * K ^ 2 / ε * h ^ 2 * ∑ x, ‖v x‖ ^ 2 =
      max (200 * C₃) (4 * CP) * (K ^ 2 / ε) * (h ^ 2 * ∑ x, ‖v x‖ ^ 2) := by ring
  have h7 : 2 * (T * gridEnergy v) ≤ ε / 2 * gridEnergy v := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hTε hE0
  rw [e]
  linarith

end AndersonEdge.Lower
