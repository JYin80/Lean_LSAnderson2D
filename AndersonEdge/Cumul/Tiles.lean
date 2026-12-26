module

public import AndersonEdge.Period.Lift

/-!
# Squares, cutoff and collar

The complete squares of the change of period in §74 [pow:sec], the cutoff that vanishes at their
outermost layers and on the remaining strips, and the collar as a set of sites. A square is the lift
of a torus of side `n` about a centre, and the tiles are indexed by `Fin q × Fin q`.
-/

@[expose] public section

noncomputable section

namespace AndersonEdge

variable {L n q : ℕ} [NeZero L] [NeZero n]

/-- The centre of the square with index `i`, §74 [pow:sec]. -/
def tileCentre (L n : ℕ) {q : ℕ} (i : Fin q × Fin q) : Site L :=
  (((i.1 * n : ℕ) : ZMod L), ((i.2 * n : ℕ) : ZMod L))

/-- The site of the large torus at a position of the square with the given index, §74 [pow:sec]. -/
def tileSite (L : ℕ) (p : Site n × (Fin q × Fin q)) : Site L :=
  liftSite (tileCentre L n p.2) p.1

/-- The cutoff `min(1, h d)` of one square, with `d` the number of layers between a site and the
outermost layers, §74 [pow:sec]. -/
def tileCut (h : ℝ) (a : Site n) : ℝ := min 1 (h * ((n - 1) / 2 - torusDist a 0 : ℕ))

/-- The direct sum of the periodic operators of the squares, each with its own field, at the upper
edge, §74 [pow:sec]. -/
def tileK (L n q : ℕ) [NeZero n] (lam κ E : ℝ) (V : Site L → ℝ) :
    Matrix (Site n × (Fin q × Fin q)) (Site n × (Fin q × Fin q)) ℂ :=
  Matrix.blockDiagonal fun i => torusK 1 lam κ E fun a => V (tileSite L (a, i))

/-- The alternating sign of the square at the lower edge, one at the upper edge, §74 [pow:sec]. -/
def tileSign (sg : ℝ) (a : Site n) : ℂ := stagger sg (a.1.valMinAbs, a.2.valMinAbs)

/-- The collar of one square: the sites with `d ≤ ⌈1/h⌉`, §74 [pow:sec]. -/
def tileCollar (n : ℕ) [NeZero n] (h : ℝ) : Finset (Site n) :=
  Finset.univ.filter fun a => (n - 1) / 2 - torusDist a 0 ≤ ⌈1 / h⌉₊

/-- The collar of the large torus: the strips and the collars of the squares, §74 [pow:sec]. -/
def torusCollar (L n q : ℕ) [NeZero L] [NeZero n] (h : ℝ) : Finset (Site L) :=
  Finset.univ \ (((tileCollar n h)ᶜ ×ˢ (Finset.univ : Finset (Fin q × Fin q))).image (tileSite L))

/-- The cyclic distance is the absolute value of the representative of the difference. -/
private theorem tiles_cyclic {m : ℕ} [NeZero m] (x y : ZMod m) :
    cyclicDist x y = (x - y).valMinAbs.natAbs := by
  rw [cyclicDist, ZMod.valMinAbs_natAbs_eq_min, ← neg_sub x y, ZMod.neg_val]
  split_ifs with h
  · simp [h]
  · rfl

/-- The distance from the origin is the larger absolute value of the two representatives. -/
private theorem tiles_dist {m : ℕ} [NeZero m] (a : Site m) :
    torusDist a 0 = max a.1.valMinAbs.natAbs a.2.valMinAbs.natAbs := by
  rw [torusDist, tiles_cyclic, tiles_cyclic, Prod.fst_zero, Prod.snd_zero, sub_zero, sub_zero]

/-- The representative of the class of an integer is not larger than the integer. -/
private theorem tiles_rep {m : ℕ} [NeZero m] (k : ℤ) :
    (k : ZMod m).valMinAbs.natAbs ≤ k.natAbs :=
  ZMod.natAbs_min_of_le_div_two m _ k (ZMod.coe_valMinAbs _) (ZMod.natAbs_valMinAbs_le _)

/-- A step changes the absolute value of the representative by at most the length of the step. -/
private theorem tiles_step {m : ℕ} [NeZero m] (a : ZMod m) (k : ℤ) :
    (a + (k : ZMod m)).valMinAbs.natAbs ≤ a.valMinAbs.natAbs + k.natAbs :=
  (ZMod.natAbs_valMinAbs_add_le _ _).trans
    ((Int.natAbs_add_le _ _).trans (Nat.add_le_add_left (tiles_rep k) _))

/-- The two ends of an edge differ by a step of length one. -/
private theorem tiles_edge {m : ℕ} [NeZero m] {a b : Site m} (h : hopping m a b ≠ 0) :
    ∃ s t : ℤ, s.natAbs + t.natAbs = 1 ∧ b = a + ((s : ZMod m), (t : ZMod m)) := by
  by_cases h₁ : b = a + (1, 0)
  · exact ⟨1, 0, rfl, by simpa using h₁⟩
  by_cases h₂ : b = a - (1, 0)
  · exact ⟨-1, 0, rfl, by simpa [sub_eq_add_neg] using h₂⟩
  by_cases h₃ : b = a + (0, 1)
  · exact ⟨0, 1, rfl, by simpa using h₃⟩
  by_cases h₄ : b = a - (0, 1)
  · exact ⟨0, -1, rfl, by simpa [sub_eq_add_neg] using h₄⟩
  exact absurd (by simp [hopping, h₁, h₂, h₃, h₄]) h

/-- The distances from the origin of the two ends of an edge differ by at most one. -/
private theorem tiles_edge_dist {m : ℕ} [NeZero m] {a b : Site m} (h : hopping m a b ≠ 0) :
    torusDist a 0 ≤ torusDist b 0 + 1 ∧ torusDist b 0 ≤ torusDist a 0 + 1 := by
  obtain ⟨s, t, hst, rfl⟩ := tiles_edge h
  have key : ∀ (x : ZMod m) (k : ℤ), k.natAbs ≤ 1 →
      (x + (k : ZMod m)).valMinAbs.natAbs ≤ x.valMinAbs.natAbs + 1 ∧
        x.valMinAbs.natAbs ≤ (x + (k : ZMod m)).valMinAbs.natAbs + 1 := by
    intro x k hk
    have h₁ := tiles_step x k
    have h₂ := tiles_step (x + (k : ZMod m)) (-k)
    rw [Int.cast_neg, add_neg_cancel_right, Int.natAbs_neg] at h₂
    omega
  have h₁ := key a.1 s (by omega)
  have h₂ := key a.2 t (by omega)
  simp only [tiles_dist, Prod.fst_add, Prod.snd_add]
  omega

omit [NeZero L] [NeZero n] in
/-- A square of side `n` fits in the torus if there is one. -/
private theorem tiles_side (hq : q * n ≤ L) (i : Fin q × Fin q) : n ≤ L :=
  (Nat.le_mul_of_pos_left n i.1.pos).trans hq

omit [NeZero L] in
/-- A coordinate of a site of the large torus determines the index and the position. -/
private theorem tiles_coord {i j : Fin q} {a b : ZMod n} (hq : q * n ≤ L)
    (h : ((i.val * n : ℕ) : ZMod L) + (a.valMinAbs : ZMod L) =
      ((j.val * n : ℕ) : ZMod L) + (b.valMinAbs : ZMod L)) : i = j ∧ a = b := by
  have ha := a.valMinAbs_mem_Ioc
  have hb := b.valMinAbs_mem_Ioc
  rw [Set.mem_Ioc] at ha hb
  have hi : i.val * n + n ≤ q * n := by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right n i.isLt
  have hj : j.val * n + n ≤ q * n := by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right n j.isLt
  have hij : i.val < j.val → i.val * n + n ≤ j.val * n := fun hlt => by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right n hlt
  have hji : j.val < i.val → j.val * n + n ≤ i.val * n := fun hlt => by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right n hlt
  have hval : i.val = j.val → i.val * n = j.val * n := fun e => by rw [e]
  generalize hI : i.val * n = I at h hi hij hji hval
  generalize hJ : j.val * n = J at h hj hij hji hval
  have h' : (((I : ℤ) + a.valMinAbs : ℤ) : ZMod L) = (((J : ℤ) + b.valMinAbs : ℤ) : ZMod L) := by
    simpa only [Int.cast_add, Int.cast_natCast] using h
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at h'
  have e := Int.eq_zero_of_abs_lt_dvd h' (by rw [abs_lt]; omega)
  have hidx : i.val = j.val := by omega
  have hIJ := hval hidx
  refine ⟨Fin.ext hidx, ZMod.valMinAbs_inj.1 ?_⟩
  omega

/-- At an interior row the entries to sites outside the square vanish. -/
private theorem tiles_outside {m : ℕ} [NeZero m] (hm : m ≤ L) (sg lam κ E : ℝ) (V : Site L → ℝ)
    (x : Site L) (a : Site m) (ha : 2 * torusDist a 0 + 3 ≤ m) (y : Site L)
    (hy : ∀ b : Site m, liftSite x b ≠ y) : torusK sg lam κ E V (liftSite x a) y = 0 := by
  have hne : liftSite x a ≠ y := hy a
  have hhop : hopping L (liftSite x a) y = 0 := by
    by_contra h
    obtain ⟨s, t, hst, e⟩ := tiles_edge h
    have hmem : y ∈ tball (liftSite x a) 1 := by
      have h₁ := tiles_rep (m := L) s
      have h₂ := tiles_rep (m := L) t
      simp only [tball, Finset.mem_filter, Finset.mem_univ, true_and, torusDist, tiles_cyclic, e,
        Prod.fst_add, Prod.snd_add, add_sub_cancel_left]
      omega
    rw [← tball_liftSite hm x a (r := 1) (by omega)] at hmem
    obtain ⟨b, -, hb⟩ := Finset.mem_image.1 hmem
    exact hy b hb
  simp only [torusK, torusH, Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply,
    Matrix.one_apply_ne hne, Matrix.diagonal_apply_ne _ hne, hhop, smul_zero, add_zero, sub_zero]

/-- The collar of one square has at most `2 n (2 ⌈1/h⌉ + 3)` sites. -/
private theorem tiles_collar_le (h : ℝ) :
    (tileCollar n h).card ≤ 2 * n * (2 * ⌈1 / h⌉₊ + 3) := by
  set m := ⌈1 / h⌉₊ with hm
  set r := (n - 1) / 2 - m with hr
  set S : Finset (ZMod n) :=
    (Finset.range (2 * r - 1)).image fun j : ℕ => (((j : ℤ) - ((r : ℤ) - 1) : ℤ) : ZMod n)
    with hSdef
  have hw : 2 * r - 1 ≤ n := by omega
  have hS : S.card = 2 * r - 1 := by
    rw [hSdef, Finset.card_image_of_injOn, Finset.card_range]
    intro j hj k hk hjk
    simp only [Finset.coe_range, Set.mem_Iio] at hj hk
    simp only [Int.cast_sub, Int.cast_natCast, sub_left_inj] at hjk
    have := congrArg ZMod.val hjk
    rwa [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at this
  have hsub : S ×ˢ S ⊆ (tileCollar n h)ᶜ := by
    intro a ha
    rw [Finset.mem_product] at ha
    have key : ∀ x ∈ S, x.valMinAbs.natAbs + 1 ≤ r := by
      intro x hx
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hx
      rw [Finset.mem_range] at hj
      have := tiles_rep (m := n) ((j : ℤ) - ((r : ℤ) - 1))
      omega
    have h₁ := key _ ha.1
    have h₂ := key _ ha.2
    simp only [Finset.mem_compl, tileCollar, Finset.mem_filter, Finset.mem_univ, true_and,
      tiles_dist, ← hm]
    omega
  have hc := Finset.card_le_card hsub
  rw [Finset.card_product, hS, Finset.card_compl, Fintype.card_prod, ZMod.card] at hc
  have huniv : (tileCollar n h).card ≤ n * n := by
    simpa only [Fintype.card_prod, ZMod.card] using Finset.card_le_univ (tileCollar n h)
  have hk : n ≤ (2 * r - 1) + (2 * m + 3) := by omega
  generalize 2 * r - 1 = w at hw hc hk
  have h₁ : n * n ≤ n * (w + (2 * m + 3)) := Nat.mul_le_mul_left n hk
  have h₂ : n * w ≤ (w + (2 * m + 3)) * w := Nat.mul_le_mul_right w hk
  have h₃ : w * (2 * m + 3) ≤ n * (2 * m + 3) := Nat.mul_le_mul_right _ hw
  have h₄ : n * n ≤ w * w + 2 * n * (2 * m + 3) := by nlinarith
  omega

/-- The squares are disjoint, §74 [pow:sec]. -/
theorem tileSite_injective (hq : q * n ≤ L) :
    Function.Injective (tileSite L : Site n × (Fin q × Fin q) → Site L) := by
  rintro ⟨a, i⟩ ⟨b, j⟩ h
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg Prod.snd h
  simp only [tileSite, tileCentre, liftSite] at h₁ h₂
  obtain ⟨e₁, f₁⟩ := tiles_coord hq h₁
  obtain ⟨e₂, f₂⟩ := tiles_coord hq h₂
  have ha : a = b := Prod.ext f₁ f₂
  have hi : i = j := Prod.ext e₁ e₂
  rw [ha, hi]

/-- The field on each square has the law of the field on the torus of side `n`, §74 [pow:sec]. -/
theorem tileSite_noise (hq : q * n ≤ L) (i : Fin q × Fin q) :
    MeasureTheory.MeasurePreserving (fun (V : Site L → ℝ) (a : Site n) => V (tileSite L (a, i)))
      (noiseLaw L) (noiseLaw n) := by
  exact noiseLaw_liftSite (tiles_side hq i) (tileCentre L n i)

/-- The cutoff is between zero and one, vanishes at the outermost layers and is one off the collar;
it changes by at most `h` along an edge, and both ends of an edge on which it changes are in the
collar, §74 [pow:sec]. -/
theorem tileCut_spec {h : ℝ} (hh : 0 < h) :
    (∀ a : Site n, 0 ≤ tileCut h a ∧ tileCut h a ≤ 1 ∧
      (tileCut h a ≠ 0 → 2 * torusDist a 0 + 3 ≤ n) ∧ (a ∉ tileCollar n h → tileCut h a = 1)) ∧
      ∀ a b : Site n, hopping n a b ≠ 0 → |tileCut h a - tileCut h b| ≤ h ∧
        (tileCut h a ≠ tileCut h b → a ∈ tileCollar n h ∧ b ∈ tileCollar n h) := by
  have hbig : ∀ k : ℕ, ⌈1 / h⌉₊ ≤ k → min 1 (h * (k : ℝ)) = 1 := by
    intro k hk
    have h₁ : 1 / h ≤ (k : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hk)
    rw [div_le_iff₀' hh] at h₁
    exact min_eq_left h₁
  have hoff : ∀ a : Site n, a ∉ tileCollar n h → ⌈1 / h⌉₊ < (n - 1) / 2 - torusDist a 0 := by
    intro a ha
    simpa only [tileCollar, Finset.mem_filter, Finset.mem_univ, true_and, not_le] using ha
  refine ⟨fun a => ⟨le_min zero_le_one (mul_nonneg hh.le (Nat.cast_nonneg _)), min_le_left _ _,
    fun h0 => ?_, fun ha => hbig _ (hoff a ha).le⟩, fun a b hab => ?_⟩
  · by_contra hc
    have e : (n - 1) / 2 - torusDist a 0 = 0 := by omega
    refine h0 ?_
    rw [tileCut, e, Nat.cast_zero, mul_zero, min_eq_right zero_le_one]
  · have hd := tiles_edge_dist hab
    refine ⟨?_, fun hne => ?_⟩
    · have k₁ : (n - 1) / 2 - torusDist a 0 ≤ (n - 1) / 2 - torusDist b 0 + 1 := by omega
      have k₂ : (n - 1) / 2 - torusDist b 0 ≤ (n - 1) / 2 - torusDist a 0 + 1 := by omega
      refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le (by simpa using hh.le) ?_)
      rw [← mul_sub, abs_mul, abs_of_pos hh]
      refine mul_le_of_le_one_right hh.le (abs_sub_le_iff.2 ⟨?_, ?_⟩)
      · rw [sub_le_iff_le_add']
        exact_mod_cast k₁
      · rw [sub_le_iff_le_add']
        exact_mod_cast k₂
    · constructor
      · by_contra ha
        have h₁ := hoff a ha
        refine hne ?_
        rw [tileCut, tileCut,
          hbig _ (show ⌈1 / h⌉₊ ≤ (n - 1) / 2 - torusDist a 0 by omega),
          hbig _ (show ⌈1 / h⌉₊ ≤ (n - 1) / 2 - torusDist b 0 by omega)]
      · by_contra hb
        have h₁ := hoff b hb
        refine hne ?_
        rw [tileCut, tileCut,
          hbig _ (show ⌈1 / h⌉₊ ≤ (n - 1) / 2 - torusDist a 0 by omega),
          hbig _ (show ⌈1 / h⌉₊ ≤ (n - 1) / 2 - torusDist b 0 by omega)]

/-- The rows of the two matrices agree where the cutoff does not vanish, for both signs and every
parity; the entries to sites outside the square vanish, §74 [pow:sec]. -/
theorem torusK_tileSite {sg : ℝ} (hsg : IsEdgeSign sg) (hq : q * n ≤ L) (lam κ E : ℝ)
    (V : Site L → ℝ) (p : Site n × (Fin q × Fin q)) (hp : 2 * torusDist p.1 0 + 3 ≤ n) :
    (∀ p' : Site n × (Fin q × Fin q), torusK sg lam κ E V (tileSite L p) (tileSite L p') =
      tileSign sg p.1 * tileSign sg p'.1 * tileK L n q lam κ E V p p') ∧
      ∀ y : Site L, (∀ p' : Site n × (Fin q × Fin q), tileSite L p' ≠ y) →
        torusK sg lam κ E V (tileSite L p) y = 0 := by
  have hnL : n ≤ L := tiles_side hq p.2
  have hoff : ∀ y : Site L, (∀ a : Site n, liftSite (tileCentre L n p.2) a ≠ y) →
      torusK sg lam κ E V (tileSite L p) y = 0 := fun y hy =>
    tiles_outside hnL sg lam κ E V (tileCentre L n p.2) p.1 hp y hy
  refine ⟨fun p' => ?_, fun y hy => hoff y fun a => hy (a, p.2)⟩
  by_cases h : p.2 = p'.2
  · have e : tileSite L p' = liftSite (tileCentre L n p.2) p'.1 := by
      rw [h]
      simp only [tileSite]
    rw [e]
    simp only [tileSite, tileSign, tileK, Matrix.blockDiagonal_apply, ite_eq_left h]
    exact torusK_liftSite hsg hnL lam κ E V (tileCentre L n p.2) p.1 p'.1 hp
  · have hz : tileK L n q lam κ E V p p' = 0 := by
      simp only [tileK, Matrix.blockDiagonal_apply, ite_eq_right h]
    rw [hz, mul_zero]
    refine hoff _ fun a ha => h ?_
    have e : (a, p.2) = p' := tileSite_injective hq ha
    rw [← e]

/-- The collar contains a fraction `O(1/(n h))` of one square, and a fraction
`O(1/(n h) + n/L)` of the large torus, §74 [pow:sec]. -/
theorem collar_card {h : ℝ} (hh : 0 < h) (h1 : h ≤ 1) :
    ((tileCollar n h).card : ℝ) ≤ 14 * (n / h) ∧
      (n ≤ L → ((torusCollar L n (L / n) h).card : ℝ) ≤ 14 * (L ^ 2 / (n * h)) + 2 * (L * n)) := by
  have h7 : 2 * (⌈1 / h⌉₊ : ℝ) + 3 ≤ 7 / h := by
    have hm : (⌈1 / h⌉₊ : ℝ) < 1 / h + 1 := Nat.ceil_lt_add_one (by positivity)
    have h₁ : (1 : ℝ) ≤ 1 / h := by
      rw [le_div_iff₀ hh, one_mul]
      exact h1
    have e : 7 / h = 7 * (1 / h) := by ring
    linarith
  have hsq : ((tileCollar n h).card : ℝ) ≤ 14 * (n / h) :=
    calc ((tileCollar n h).card : ℝ)
        ≤ ((2 * n * (2 * ⌈1 / h⌉₊ + 3) : ℕ) : ℝ) := by exact_mod_cast tiles_collar_le h
      _ = 2 * n * (2 * (⌈1 / h⌉₊ : ℝ) + 3) := by push_cast; ring
      _ ≤ 2 * n * (7 / h) := mul_le_mul_of_nonneg_left h7 (by positivity)
      _ = 14 * (n / h) := by ring
  refine ⟨hsq, fun _ => ?_⟩
  set Q := L / n
  have hQn : Q * n ≤ L := Nat.div_mul_le_self L n
  have hlt : L < Q * n + n := Nat.lt_div_mul_add (NeZero.pos n)
  have huniv : (tileCollar n h).card ≤ n * n := by
    simpa only [Fintype.card_prod, ZMod.card] using Finset.card_le_univ (tileCollar n h)
  have hcard : (torusCollar L n Q h).card + (n * n - (tileCollar n h).card) * (Q * Q) =
      L * L := by
    have hle : (n * n - (tileCollar n h).card) * (Q * Q) ≤ L * L :=
      calc (n * n - (tileCollar n h).card) * (Q * Q)
          ≤ (n * n) * (Q * Q) := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
        _ = (Q * n) * (Q * n) := by ring
        _ ≤ L * L := Nat.mul_le_mul hQn hQn
    rw [torusCollar, Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_image_of_injective _ (tileSite_injective hQn), Finset.card_product,
      Finset.card_compl]
    simp only [Finset.card_univ, Fintype.card_prod, ZMod.card, Fintype.card_fin]
    exact Nat.sub_add_cancel hle
  have hstrip : L * L ≤ (Q * n) * (Q * n) + 2 * (L * n) := by
    have h₁ : L * L ≤ L * (Q * n + n) := Nat.mul_le_mul_left L hlt.le
    have h₂ : L * (Q * n) ≤ (Q * n + n) * (Q * n) := Nat.mul_le_mul_right _ hlt.le
    have h₃ : (Q * n) * n ≤ L * n := Nat.mul_le_mul_right n hQn
    nlinarith
  have hnat : (torusCollar L n Q h).card ≤
      (tileCollar n h).card * (Q * Q) + 2 * (L * n) := by
    have e : (n * n - (tileCollar n h).card) * (Q * Q) + (tileCollar n h).card * (Q * Q) =
        (Q * n) * (Q * n) := by
      rw [← add_mul, Nat.sub_add_cancel huniv]
      ring
    omega
  have hn : (0 : ℝ) < n := by exact_mod_cast NeZero.pos n
  have hQL : (Q : ℝ) * n ≤ L := by exact_mod_cast hQn
  have hmain : ((tileCollar n h).card : ℝ) * ((Q : ℝ) * Q) ≤ 14 * ((L : ℝ) ^ 2 / (n * h)) :=
    calc ((tileCollar n h).card : ℝ) * ((Q : ℝ) * Q)
        ≤ 14 * (n / h) * ((Q : ℝ) * Q) := mul_le_mul_of_nonneg_right hsq (by positivity)
      _ = 14 * (((Q : ℝ) * n) ^ 2 / (n * h)) := by
        field_simp
      _ ≤ 14 * ((L : ℝ) ^ 2 / (n * h)) := by gcongr
  calc ((torusCollar L n Q h).card : ℝ)
      ≤ ((tileCollar n h).card : ℝ) * ((Q : ℝ) * Q) + 2 * ((L : ℝ) * n) := by
        exact_mod_cast hnat
    _ ≤ 14 * ((L : ℝ) ^ 2 / (n * h)) + 2 * ((L : ℝ) * n) := by linarith

end AndersonEdge
