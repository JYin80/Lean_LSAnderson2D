module

public import Anderson2D.Comparison.OuterBlock
public import Anderson2D.Comparison.CutResponse
public import Anderson2D.Comparison.HaarClose

/-!
# Two independent copies, (46.8)

The tile refresh: the inner copy keeps the original tiles at levels `l < 3h` and refreshes the
others, the outer copy does the converse. Both have the law of the masked sample, they are
independent, and the reflection at `j` and the block mass `𝒰²` move by at most `N^{-100000}` in
mean.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Complex Filter
open scoped ENNReal NNReal

noncomputable section

namespace Anderson2D.Comparison

open Anderson2D.Transmission Anderson2D.Transmission.Resonant Anderson2D.Boundary
  Anderson2D.Sampling

variable {N : ℕ} [NeZero N]

open Classical in
/-- The sample with the tiles where `keep` holds taken from `w`, all other tiles from `w'`. -/
def tileMix (keep : Site N → Prop) (w w' : Sample N) : Sample N :=
  (fun y => if keep y then w.1 y else w'.1 y, fun y => if keep y then w.2 y else w'.2 y)

/-- The inner copy of §46.1.3: original tiles at levels `l < 3h`, fresh tiles
elsewhere. -/
def innerCopy (Lc P : ℕ) (c₀ i : Site N) (h : ℝ) (ω : Sample N × Sample N × Sample N) :
    Sample N :=
  tileMix (fun y => (tileLevel Lc P c₀ i y : ℝ) < 3 * h) ω.1 ω.2.1

/-- The outer copy of §46.1.3: fresh tiles at levels `l < 3h`, original tiles
elsewhere. -/
def outerCopy (Lc P : ℕ) (c₀ i : Site N) (h : ℝ) (ω : Sample N × Sample N × Sample N) :
    Sample N :=
  tileMix (fun y => (tileLevel Lc P c₀ i y : ℝ) < 3 * h) ω.2.2 ω.1

/-! ### Distances, tiles and cells on the torus -/

section TorusGeom

variable {L : ℕ} [NeZero L]

variable {L : ℕ} [NeZero L]

/-- The value of `-a`: `0` at `a = 0`, `L - a.val` otherwise. -/
private theorem twoCopies_neg_val (a : ZMod L) :
    (a.val = 0 ∧ (-a).val = 0) ∨ (0 < a.val ∧ (-a).val = L - a.val) := by
  rw [ZMod.neg_val]
  by_cases h : a = 0
  · left; simp [h]
  · right
    simp only [h, ite_false]
    exact ⟨Nat.pos_of_ne_zero (fun h' => h ((ZMod.val_eq_zero a).1 h')), trivial⟩

/-- The value of a sum: `a.val + b.val`, reduced once modulo `L`. -/
private theorem twoCopies_add_val (a b : ZMod L) :
    (a.val + b.val < L ∧ (a + b).val = a.val + b.val) ∨
      (L ≤ a.val + b.val ∧ (a + b).val = a.val + b.val - L) := by
  rcases lt_or_ge (a.val + b.val) L with h | h
  · exact Or.inl ⟨h, ZMod.val_add_of_lt h⟩
  · exact Or.inr ⟨h, ZMod.val_add_of_le h⟩

omit [NeZero L] in
/-- The cyclic distance is symmetric. -/
private theorem twoCopies_cyc_comm (x y : ZMod L) : cyclicDist x y = cyclicDist y x := by
  simp only [cyclicDist, min_comm]

/-- The triangle inequality of the cyclic distance. -/
private theorem twoCopies_cyc_triangle (x y z : ZMod L) :
    cyclicDist x z ≤ cyclicDist x y + cyclicDist y z := by
  have hxz : x - z = (x - y) + (y - z) := by ring
  have hzx : z - x = -((x - y) + (y - z)) := by ring
  have hyx : y - x = -(x - y) := by ring
  have hzy : z - y = -(y - z) := by ring
  simp only [cyclicDist, hxz, hzx, hyx, hzy]
  have h1 := twoCopies_neg_val (x - y)
  have h2 := twoCopies_neg_val (y - z)
  have h3 := twoCopies_neg_val ((x - y) + (y - z))
  have h4 := twoCopies_add_val (x - y) (y - z)
  have l1 := ZMod.val_lt (x - y)
  have l2 := ZMod.val_lt (y - z)
  omega

omit [NeZero L] in
/-- Translation invariance of the cyclic distance. -/
private theorem twoCopies_cyc_add (o a b : ZMod L) :
    cyclicDist (o + a) (o + b) = cyclicDist a b := by
  simp only [cyclicDist, add_sub_add_left_eq_sub]

omit [NeZero L] in
/-- The cyclic distance of `d` from `0` is at most `|d|`. -/
private theorem twoCopies_cyc_int_le (d : ℤ) :
    min ((d : ZMod L).val) ((-(d : ZMod L)).val) ≤ d.natAbs := by
  rcases d with n | n
  · simp only [Int.ofNat_eq_natCast, Int.cast_natCast, Int.natAbs_natCast]
    refine (min_le_left _ _).trans ?_
    rw [ZMod.val_natCast]; exact Nat.mod_le _ _
  · rw [Int.cast_negSucc, neg_neg]
    refine (min_le_right _ _).trans ?_
    rw [ZMod.val_natCast]
    exact (Nat.mod_le _ _).trans (by simp [Int.natAbs_negSucc])

omit [NeZero L] in
/-- The cyclic distance of two integers is at most their distance. -/
private theorem twoCopies_cyc_intCast_le (a b : ℤ) :
    cyclicDist (a : ZMod L) (b : ZMod L) ≤ (a - b).natAbs := by
  have h := twoCopies_cyc_int_le (L := L) (a - b)
  have e1 : ((a - b : ℤ) : ZMod L) = (a : ZMod L) - b := by push_cast; ring
  have e2 : -((a : ZMod L) - b) = (b : ZMod L) - a := by ring
  rw [e1, e2] at h
  exact h

omit [NeZero L] in
/-- A displacement by `d` moves a residue by at most `|d|`. -/
private theorem twoCopies_cyc_shift (u : ZMod L) (d : ℤ) :
    cyclicDist u (u + (d : ZMod L)) ≤ d.natAbs := by
  have h := twoCopies_cyc_add u ((0 : ℤ) : ZMod L) (d : ZMod L)
  rw [Int.cast_zero, add_zero] at h
  rw [h]
  have := twoCopies_cyc_intCast_le (L := L) 0 d
  simpa using this

omit [NeZero L] in
/-- Residues at cyclic distance `0` are equal. -/
private theorem twoCopies_cyc_eq_zero {x y : ZMod L} (h : cyclicDist x y = 0) : x = y := by
  simp only [cyclicDist] at h
  rcases Nat.min_eq_zero_iff.1 h with h | h
  · exact sub_eq_zero.1 ((ZMod.val_eq_zero _).1 h)
  · exact (sub_eq_zero.1 ((ZMod.val_eq_zero _).1 h)).symm

omit [NeZero L] in
/-- The max distance is symmetric. -/
private theorem twoCopies_dist_comm (x y : Site L) : torusDist x y = torusDist y x := by
  simp only [torusDist, twoCopies_cyc_comm x.1, twoCopies_cyc_comm x.2]

/-- The triangle inequality of the max distance. -/
private theorem twoCopies_dist_triangle (x y z : Site L) :
    torusDist x z ≤ torusDist x y + torusDist y z := by
  simp only [torusDist]
  exact max_le ((twoCopies_cyc_triangle x.1 y.1 z.1).trans
      (add_le_add (le_max_left _ _) (le_max_left _ _)))
    ((twoCopies_cyc_triangle x.2 y.2 z.2).trans
      (add_le_add (le_max_right _ _) (le_max_right _ _)))

/-- Distinct candidates `c₀ + (P ℤ)²` lie at distance at least `P` when `P ∣ L`. -/
private theorem twoCopies_cand_sep {P : ℕ} (hPL : P ∣ L) {c₀ o o' : Site L}
    (ho : o ∈ candSet L P c₀) (ho' : o' ∈ candSet L P c₀) (hne : o ≠ o') :
    P ≤ torusDist o o' := by
  simp only [candSet, Finset.mem_filter, Finset.mem_univ, true_and] at ho ho'
  have hcast : ∀ x : ZMod L, ZMod.castHom hPL (ZMod P) x = (x.val : ZMod P) := fun x => by
    rw [ZMod.castHom_apply, ZMod.cast_eq_val]
  have hdv : ∀ a b c : ZMod L, P ∣ (a - c).val → P ∣ (b - c).val → P ∣ (a - b).val := by
    intro a b c ha hb
    rw [← ZMod.natCast_eq_zero_iff, ← hcast,
      show a - b = (a - c) - (b - c) by ring, map_sub, hcast, hcast,
      (ZMod.natCast_eq_zero_iff _ _).2 ha, (ZMod.natCast_eq_zero_iff _ _).2 hb, sub_zero]
  have key : ∀ u u' c : ZMod L, P ∣ (u - c).val → P ∣ (u' - c).val → cyclicDist u u' < P →
      u = u' := by
    intro u u' c hu hu' hlt
    have h1 := hdv u u' c hu hu'
    have h2 := hdv u' u c hu' hu
    have hmin : P ∣ cyclicDist u u' := by
      unfold cyclicDist
      rcases min_choice (u - u').val (u' - u).val with h | h <;> rw [h]
      · exact h1
      · exact h2
    exact twoCopies_cyc_eq_zero (Nat.eq_zero_of_dvd_of_lt hmin hlt)
  by_contra hlt
  rw [not_le] at hlt
  simp only [torusDist, max_lt_iff] at hlt
  exact hne (Prod.ext (key _ _ _ ho.1 ho'.1 hlt.1) (key _ _ _ ho.2 ho'.2 hlt.2))

/-- The tile centre `o(y)` of §46.1.2 is a candidate. -/
private theorem twoCopies_tc_mem (Lc P : ℕ) (c₀ y : Site L) :
    tileCentre Lc P c₀ y ∈ candSet L P c₀ := by
  have key : ∀ u c : ZMod L, P ∣ (u + ((50 * Lc : ℕ) : ZMod L) -
      (((u - c + ((50 * Lc : ℕ) : ZMod L)).val % P : ℕ) : ZMod L) - c).val := by
    intro u c
    set w := u - c + ((50 * Lc : ℕ) : ZMod L) with hw
    have e : u + ((50 * Lc : ℕ) : ZMod L) - ((w.val % P : ℕ) : ZMod L) - c =
        ((w.val - w.val % P : ℕ) : ZMod L) := by
      rw [Nat.cast_sub (Nat.mod_le _ _), ZMod.natCast_zmod_val, hw]
      ring
    rw [e, ZMod.val_natCast, Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.sub_le _ _) (ZMod.val_lt w))]
    exact Nat.dvd_sub_mod _
  simp only [candSet, Finset.mem_filter, Finset.mem_univ, true_and, tileCentre]
  exact ⟨key _ _, key _ _⟩

omit [NeZero L] in
/-- Every site lies within `50 L_c` of its tile centre, `P_* = 100 L_c`. -/
private theorem twoCopies_tc_dist {Lc : ℕ} (hLc : 1 ≤ Lc) (c₀ y : Site L) :
    torusDist y (tileCentre Lc (100 * Lc) c₀ y) ≤ 50 * Lc := by
  have key : ∀ u c : ZMod L, cyclicDist u (u + ((50 * Lc : ℕ) : ZMod L) -
      (((u - c + ((50 * Lc : ℕ) : ZMod L)).val % (100 * Lc) : ℕ) : ZMod L)) ≤ 50 * Lc := by
    intro u c
    set r := (u - c + ((50 * Lc : ℕ) : ZMod L)).val % (100 * Lc) with hr
    have hr1 : r < 100 * Lc := Nat.mod_lt _ (by omega)
    have e : u + ((50 * Lc : ℕ) : ZMod L) - ((r : ℕ) : ZMod L) =
        u + (((50 * Lc : ℕ) : ℤ) - (r : ℤ) : ℤ) := by
      push_cast; ring
    rw [e]
    refine (twoCopies_cyc_shift _ _).trans ?_
    omega
  simp only [torusDist, tileCentre]
  exact max_le (key _ _) (key _ _)

/-- A candidate is its own tile centre when `P_* = 100 L_c` divides the side. -/
private theorem twoCopies_tc_self {Lc : ℕ} (hLc : 1 ≤ Lc) (hPL : 100 * Lc ∣ L) {c₀ o : Site L}
    (ho : o ∈ candSet L (100 * Lc) c₀) : tileCentre Lc (100 * Lc) c₀ o = o := by
  by_contra hne
  have h1 := twoCopies_cand_sep hPL (twoCopies_tc_mem Lc (100 * Lc) c₀ o) ho hne
  have h2 := twoCopies_tc_dist hLc c₀ o
  rw [twoCopies_dist_comm] at h2
  omega


/-- The level `l(y) = d(i, o(y))` is within `50 L_c` of `d(i, y)`, `P_* = 100 L_c`. -/
private theorem twoCopies_level {Lc P : ℕ} (hP : P = 100 * Lc) (hLc : 1 ≤ Lc) (c₀ i y : Site L) :
    (torusDist i y : ℝ) - 50 * Lc ≤ tileLevel Lc P c₀ i y ∧
      (tileLevel Lc P c₀ i y : ℝ) ≤ torusDist i y + 50 * Lc := by
  subst hP
  have h0 := twoCopies_tc_dist hLc c₀ y
  have t1 := twoCopies_dist_triangle i y (tileCentre Lc (100 * Lc) c₀ y)
  have t2 := twoCopies_dist_triangle i (tileCentre Lc (100 * Lc) c₀ y) y
  rw [twoCopies_dist_comm (tileCentre Lc (100 * Lc) c₀ y) y] at t2
  unfold tileLevel
  constructor
  · have : (torusDist i y : ℝ) ≤ torusDist i (tileCentre Lc (100 * Lc) c₀ y) + 50 * Lc := by
      exact_mod_cast t2.trans (by omega)
    linarith
  · exact_mod_cast t1.trans (by omega)


/-- The membership of `x` in the cells of side `L`. -/
private theorem twoCopies_mem_cell (L : ℕ) (x : Plane) : x ∈ cellSet L ↔
    x.1.natAbs ≤ 10 * L ∧ x.2.natAbs ≤ 10 * L ∧ ¬ (x.1.natAbs = 10 * L ∧ x.2.natAbs = 10 * L) := by
  simp only [cellSet, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  omega

/-- The layer of `cellSet L` lies at max distance `10L` or `10L + 1` from the origin. -/
private theorem twoCopies_layer_bd {L : ℕ} (hL : 1 ≤ L) (q : LayerIdx (80 * L - 12)) :
    layerSite L q ∉ cellSet L ∧ 10 * L ≤ planeDist (layerSite L q) 0 ∧
      planeDist (layerSite L q) 0 ≤ 10 * L + 1 := by
  have hL' := layerSite_spec L hL
  have : layerSite L q ∈ Set.range (layerSite L) := ⟨q, rfl⟩
  rw [hL'.2] at this
  obtain ⟨hy, x, hxc, hadj⟩ := this
  rw [twoCopies_mem_cell] at hy hxc
  unfold planeAdj at hadj
  refine ⟨by rw [twoCopies_mem_cell]; exact hy, ?_, ?_⟩ <;>
    simp only [planeDist, Prod.fst_zero, Prod.snd_zero, sub_zero] <;> omega


/-- The cell slots lie within max distance `10 L_c + 1` of the candidate. -/
private theorem twoCopies_slot_dist (Lc : ℕ) (hLc : 1 ≤ Lc) (s : CellSlot Lc) :
    planeDist (slotPlane Lc s) 0 ≤ 10 * Lc + 1 := by
  rcases s with _ | (x | q)
  · simp [slotPlane, planeDist]
  · have hc := (Finset.mem_erase.1 x.property).2
    rw [twoCopies_mem_cell] at hc
    simp only [slotPlane, planeDist, Prod.fst_zero, Prod.snd_zero, sub_zero]
    omega
  · exact (twoCopies_layer_bd hLc q).2.2


/-- The embedding of the plane about `o` does not increase distances. -/
private theorem twoCopies_emb_dist (o : Site L) (p p' : Plane) :
    torusDist (cellEmb L o p) (cellEmb L o p') ≤ planeDist p p' := by
  simp only [torusDist, cellEmb, planeDist, Prod.fst_add, Prod.snd_add, twoCopies_cyc_add]
  exact max_le_max (twoCopies_cyc_intCast_le _ _) (twoCopies_cyc_intCast_le _ _)

/-- A slot point is within `10 L_c + 1` of its candidate on the torus. -/
private theorem twoCopies_slot_near {Lc : ℕ} (hLc : 1 ≤ Lc) (c : Site L) (s : CellSlot Lc) :
    torusDist (cellEmb L c (slotPlane Lc s)) c ≤ 10 * Lc + 1 := by
  have h := twoCopies_emb_dist c (slotPlane Lc s) 0
  have e0 : cellEmb L c 0 = c := by simp [cellEmb]
  rw [e0] at h
  exact h.trans (twoCopies_slot_dist Lc hLc s)

/-- A site of the cell of a candidate `c` has the tile centre `c`, `P_* = 100 L_c` (§46.1.3
[step:KC4]). -/
private theorem twoCopies_tc_cell {Lc : ℕ} (hLc : 1 ≤ Lc) (hPL : 100 * Lc ∣ L) {c₀ c : Site L}
    (hc : c ∈ candSet L (100 * Lc) c₀) (s : CellSlot Lc) :
    tileCentre Lc (100 * Lc) c₀ (cellEmb L c (slotPlane Lc s)) = c := by
  by_contra hne
  have h1 := twoCopies_cand_sep hPL (twoCopies_tc_mem Lc (100 * Lc) c₀ _) hc hne
  have h2 := twoCopies_tc_dist hLc c₀ (cellEmb L c (slotPlane Lc s))
  have h3 := twoCopies_slot_near hLc c s
  have h4 := twoCopies_dist_triangle (tileCentre Lc (100 * Lc) c₀ (cellEmb L c (slotPlane Lc s)))
    (cellEmb L c (slotPlane Lc s)) c
  rw [twoCopies_dist_comm (tileCentre Lc (100 * Lc) c₀ _) (cellEmb L c (slotPlane Lc s))] at h4
  omega

end TorusGeom

/-! ### The law of the copies -/

section Law

open Classical in
/-- The mixture of two states of independent cell and street variables (§46.1.3 [step:KC4]):
the cells where `p` holds and the streets where `q` holds are taken from `u`, all others from
`u'`. -/
def twoCopies_omix {ι κ : Type*} {α : ι → Type*} {β : κ → Type*} (p : ι → Prop) (q : κ → Prop)
    (u u' : (∀ i, α i) × (∀ k, β k)) : (∀ i, α i) × (∀ k, β k) :=
  (fun i => if p i then u.1 i else u'.1 i, fun k => if q k then u.2 k else u'.2 k)

/-- The mixture of two states is measurable in the pair. -/
private theorem twoCopies_omix_meas {ι κ : Type*} {α : ι → Type*} {β : κ → Type*}
    [∀ i, MeasurableSpace (α i)] [∀ k, MeasurableSpace (β k)] (p : ι → Prop) (q : κ → Prop) :
    Measurable fun uv : ((∀ i, α i) × (∀ k, β k)) × ((∀ i, α i) × (∀ k, β k)) =>
      twoCopies_omix p q uv.1 uv.2 := by
  refine Measurable.prodMk (Measurable.of_eval fun i => ?_)
    (Measurable.of_eval fun k => ?_)
  · by_cases h : p i
    · simp only [h, ↓reduceIte]
      exact (measurable_pi_apply i).comp (measurable_fst.comp measurable_fst)
    · simp only [h, ↓reduceIte]
      exact (measurable_pi_apply i).comp (measurable_fst.comp measurable_snd)
  · by_cases h : q k
    · simp only [h, ↓reduceIte]
      exact (measurable_pi_apply k).comp (measurable_snd.comp measurable_fst)
    · simp only [h, ↓reduceIte]
      exact (measurable_pi_apply k).comp (measurable_snd.comp measurable_snd)

open Classical in
/-- The three boxes read by the two mixtures have the mass of the two target boxes. -/
private theorem twoCopies_box {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] (ν : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (ν i)]
    (p : ι → Prop) (s t : ∀ i, Set (α i)) :
    Measure.pi ν (Set.pi Set.univ fun i => if p i then s i else t i) *
      (Measure.pi ν (Set.pi Set.univ fun i => if p i then Set.univ else s i) *
        Measure.pi ν (Set.pi Set.univ fun i => if p i then t i else Set.univ)) =
      Measure.pi ν (Set.pi Set.univ s) * Measure.pi ν (Set.pi Set.univ t) := by
  simp only [Measure.pi_pi, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases h : p i
  · simp only [h, ↓reduceIte, measure_univ, one_mul]
  · simp only [h, ↓reduceIte, measure_univ, mul_one]
    ring

open Classical in
/-- The membership of the two mixtures in two boxes, coordinate by coordinate. -/
private theorem twoCopies_mem_mix {ι : Type*} {α : ι → Type*} (p : ι → Prop)
    (s t : ∀ i, Set (α i)) (x y z : ∀ i, α i) :
    ((∀ i, (if p i then x i else y i) ∈ s i) ∧ ∀ i, (if p i then z i else x i) ∈ t i) ↔
      ((∀ i, x i ∈ if p i then s i else t i) ∧ (∀ i, y i ∈ if p i then Set.univ else s i) ∧
        ∀ i, z i ∈ if p i then t i else Set.univ) := by
  have key : ∀ i, ((if p i then x i else y i) ∈ s i ∧ (if p i then z i else x i) ∈ t i) ↔
      (x i ∈ (if p i then s i else t i) ∧ y i ∈ (if p i then Set.univ else s i) ∧
        z i ∈ (if p i then t i else Set.univ)) := by
    intro i
    by_cases h : p i
    · simp only [h, ↓reduceIte, Set.mem_univ, true_and]
    · simp only [h, ↓reduceIte, Set.mem_univ, and_true]
      exact and_comm
  simp only [← forall_and]
  exact forall_congr' key

open Classical in
/-- Two mixtures of three independent product states, the first of the first two states and the
second of the third and the first, are independent with the law of one state (§46.1.3
[step:KC4]). -/
private theorem twoCopies_mix_law {ι κ : Type*} [Fintype ι] [Fintype κ] {α : ι → Type*}
    {β : κ → Type*} [∀ i, MeasurableSpace (α i)] [∀ k, MeasurableSpace (β k)]
    (ν : ∀ i, Measure (α i)) (η : ∀ k, Measure (β k)) [∀ i, IsProbabilityMeasure (ν i)]
    [∀ k, IsProbabilityMeasure (η k)] (p : ι → Prop) (q : κ → Prop) :
    (((Measure.pi ν).prod (Measure.pi η)).prod (((Measure.pi ν).prod (Measure.pi η)).prod
      ((Measure.pi ν).prod (Measure.pi η)))).map
      (fun ω => (twoCopies_omix p q ω.1 ω.2.1, twoCopies_omix p q ω.2.2 ω.1)) =
    ((Measure.pi ν).prod (Measure.pi η)).prod ((Measure.pi ν).prod (Measure.pi η)) := by
  have hfsA := Measure.FiniteSpanningSetsIn.pi fun i => (ν i).toFiniteSpanningSetsIn
  have hfsB := Measure.FiniteSpanningSetsIn.pi fun k => (η k).toFiniteSpanningSetsIn
  have hgen := generateFrom_eq_prod generateFrom_pi generateFrom_pi hfsA.isCountablySpanning
    hfsB.isCountablySpanning
  have hpi := (isPiSystem_pi (α := α)).prod (isPiSystem_pi (α := β))
  have hfs := hfsA.prod hfsB
  have hΦ : Measurable fun ω : ((∀ i, α i) × (∀ k, β k)) × (((∀ i, α i) × (∀ k, β k)) ×
      ((∀ i, α i) × (∀ k, β k))) =>
      (twoCopies_omix p q ω.1 ω.2.1, twoCopies_omix p q ω.2.2 ω.1) :=
    ((twoCopies_omix_meas p q).comp
      (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).prodMk
      ((twoCopies_omix_meas p q).comp ((measurable_snd.comp measurable_snd).prodMk measurable_fst))
  refine (Measure.prod_eq_generateFrom hgen hgen hpi hpi hfs hfs ?_).symm
  rintro _ ⟨_, ⟨a1, ha1, rfl⟩, _, ⟨g1, hg1, rfl⟩, rfl⟩ _ ⟨_, ⟨a2, ha2, rfl⟩, _, ⟨g2, hg2, rfl⟩, rfl⟩
  simp only [Set.mem_pi, Set.mem_univ, true_implies, Set.mem_ofPred_eq] at ha1 hg1 ha2 hg2
  have hmeas : MeasurableSet ((Set.pi Set.univ a1 ×ˢ Set.pi Set.univ g1) ×ˢ
      (Set.pi Set.univ a2 ×ˢ Set.pi Set.univ g2)) :=
    ((MeasurableSet.univ_pi ha1).prod (MeasurableSet.univ_pi hg1)).prod
      ((MeasurableSet.univ_pi ha2).prod (MeasurableSet.univ_pi hg2))
  rw [Measure.map_apply hΦ hmeas]
  have hpre : (fun ω : ((∀ i, α i) × (∀ k, β k)) × (((∀ i, α i) × (∀ k, β k)) ×
      ((∀ i, α i) × (∀ k, β k))) =>
      (twoCopies_omix p q ω.1 ω.2.1, twoCopies_omix p q ω.2.2 ω.1)) ⁻¹'
      ((Set.pi Set.univ a1 ×ˢ Set.pi Set.univ g1) ×ˢ (Set.pi Set.univ a2 ×ˢ Set.pi Set.univ g2)) =
      (Set.pi Set.univ (fun i => if p i then a1 i else a2 i) ×ˢ
          Set.pi Set.univ (fun k => if q k then g1 k else g2 k)) ×ˢ
        ((Set.pi Set.univ (fun i => if p i then Set.univ else a1 i) ×ˢ
            Set.pi Set.univ (fun k => if q k then Set.univ else g1 k)) ×ˢ
          (Set.pi Set.univ (fun i => if p i then a2 i else Set.univ) ×ˢ
            Set.pi Set.univ (fun k => if q k then g2 k else Set.univ))) := by
    ext ⟨⟨x1, y1⟩, ⟨x2, y2⟩, ⟨x3, y3⟩⟩
    have hA := twoCopies_mem_mix p a1 a2 x1 x2 x3
    have hB := twoCopies_mem_mix q g1 g2 y1 y2 y3
    simp only [Set.mem_preimage, Set.mem_prod, Set.mem_pi, Set.mem_univ, true_implies,
      twoCopies_omix]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      obtain ⟨r1, r2, r3⟩ := hA.1 ⟨h1, h3⟩
      obtain ⟨s1, s2, s3⟩ := hB.1 ⟨h2, h4⟩
      exact ⟨⟨r1, s1⟩, ⟨r2, s2⟩, r3, s3⟩
    · rintro ⟨⟨r1, s1⟩, ⟨r2, s2⟩, r3, s3⟩
      obtain ⟨h1, h3⟩ := hA.2 ⟨r1, r2, r3⟩
      obtain ⟨h2, h4⟩ := hB.2 ⟨s1, s2, s3⟩
      exact ⟨⟨h1, h2⟩, h3, h4⟩
  rw [hpre]
  simp only [Measure.prod_prod]
  have eA := twoCopies_box ν p a1 a2
  have eB := twoCopies_box η q g1 g2
  calc _ = (Measure.pi ν (Set.pi Set.univ fun i => if p i then a1 i else a2 i) *
        (Measure.pi ν (Set.pi Set.univ fun i => if p i then Set.univ else a1 i) *
          Measure.pi ν (Set.pi Set.univ fun i => if p i then a2 i else Set.univ))) *
      (Measure.pi η (Set.pi Set.univ fun k => if q k then g1 k else g2 k) *
        (Measure.pi η (Set.pi Set.univ fun k => if q k then Set.univ else g1 k) *
          Measure.pi η (Set.pi Set.univ fun k => if q k then g2 k else Set.univ))) := by ring
    _ = _ := by rw [eA, eB]; ring

end Law

/-! ### The exposed law of the copies -/

section ExposedLaw

/-- A cell with its status has a probability law when the cell law and the status law have. -/
private theorem twoCopies_cellState_prob {Lc : ℕ} (μ : Measure (Bool × CellCoord Lc))
    [IsProbabilityMeasure μ] (ν : Measure (ℝ × ℝ)) [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (cellStateLaw μ ν) := by
  have hf : MeasurableSet {p : Bool × CellCoord Lc | p.1 = false} :=
    measurableSet_eq_fun measurable_fst measurable_const
  have hd : Disjoint {p : Bool × CellCoord Lc | p.1 = true} {p | p.1 = false} :=
    Set.disjoint_left.2 fun p h1 h2 => by simp_all
  have hu : {p : Bool × CellCoord Lc | p.1 = true} ∪ {p | p.1 = false} = Set.univ := by
    ext p; cases p.1 <;> simp
  refine ⟨?_⟩
  rw [cellStateLaw, add_apply, ← Set.univ_prod_univ, Measure.prod_prod, Measure.prod_prod]
  simp only [measure_univ, mul_one, Measure.restrict_apply_univ]
  rw [← measure_union hd hf, hu, measure_univ]

omit [NeZero N] in
/-- The tile mixture is measurable in the pair of samples. -/
private theorem twoCopies_tileMix_meas (keep : Site N → Prop) :
    Measurable fun p : Sample N × Sample N => tileMix keep p.1 p.2 := by
  refine Measurable.prodMk (Measurable.of_eval fun y => ?_) (Measurable.of_eval fun y => ?_)
  · by_cases h : keep y
    · simp only [h, ↓reduceIte]
      exact (measurable_pi_apply y).comp (measurable_fst.comp measurable_fst)
    · simp only [h, ↓reduceIte]
      exact (measurable_pi_apply y).comp (measurable_fst.comp measurable_snd)
  · by_cases h : keep y
    · simp only [h, ↓reduceIte]
      exact (measurable_pi_apply y).comp (measurable_snd.comp measurable_fst)
    · simp only [h, ↓reduceIte]
      exact (measurable_pi_apply y).comp (measurable_snd.comp measurable_snd)

/-- The placement of a mixture of cell and street states is the tile mixture of the placements
when every cell site has the value of `keep` of its candidate (§46.1.3 [step:KC4]). -/
private theorem twoCopies_exposedMap_mix {Lc P : ℕ} (c₀ : Site N) (σ : ℝ)
    (keep : Site N → Prop)
    (hkeep : ∀ (c : candSet N P c₀) (s : CellSlot Lc),
      keep (cellEmb N (c : Site N) (slotPlane Lc s)) ↔ keep c)
    (u u' : (candSet N P c₀ → (Bool × CellCoord Lc) × (ℝ × ℝ)) × (Site N → ℝ)) :
    exposedMap N Lc P c₀ σ (twoCopies_omix (fun c : candSet N P c₀ => keep c) keep u u') =
      tileMix keep (exposedMap N Lc P c₀ σ u) (exposedMap N Lc P c₀ σ u') := by
  refine Prod.ext (funext fun z => ?_) (funext fun z => ?_)
  · unfold exposedMap tileMix
    dsimp only
    by_cases h : ∃ p : candSet N P c₀ × CellSlot Lc,
        cellEmb N (p.1 : Site N) (slotPlane Lc p.2) = z
    · simp only [dite_eq_left h]
      have hk : keep z ↔ keep h.choose.1 := by
        conv_lhs => rw [← h.choose_spec]
        exact hkeep _ _
      by_cases hz : keep z
      · have hc : keep h.choose.1 := hk.1 hz
        simp only [twoCopies_omix, hz, hc, ↓reduceIte]
      · have hc : ¬ keep h.choose.1 := fun h' => hz (hk.2 h')
        simp only [twoCopies_omix, hz, hc, ↓reduceIte]
    · simp only [dite_eq_right h]
      by_cases hz : keep z <;> simp only [twoCopies_omix, hz, ↓reduceIte]
  · unfold exposedMap tileMix
    dsimp only
    by_cases h : z ∈ candSet N P c₀
    · simp only [dite_eq_left h]
      by_cases hz : keep z <;> simp only [twoCopies_omix, hz, ↓reduceIte]
    · simp only [dite_eq_right h]
      by_cases hz : keep z <;> simp only [hz, ↓reduceIte]

/-- The inner and outer tile mixtures of three independent samples of an exposed law are
independent and each has that law, when every cell site has the value of `keep` of its
candidate (§46.1.3 [step:KC4]). -/
private theorem twoCopies_tile_law {Lc P : ℕ} (c₀ : Site N) (M σ : ℝ)
    (μc : Measure (Bool × CellCoord Lc)) [IsProbabilityMeasure μc]
    (st : Site N → Measure (ℝ × ℝ)) (hst : ∀ c, IsProbabilityMeasure (st c))
    (keep : Site N → Prop)
    (hkeep : ∀ (c : candSet N P c₀) (s : CellSlot Lc),
      keep (cellEmb N (c : Site N) (slotPlane Lc s)) ↔ keep c) :
    ((exposedLaw N Lc P c₀ M σ μc st).prod ((exposedLaw N Lc P c₀ M σ μc st).prod
      (exposedLaw N Lc P c₀ M σ μc st))).map
      (fun ω => (tileMix keep ω.1 ω.2.1, tileMix keep ω.2.2 ω.1)) =
    (exposedLaw N Lc P c₀ M σ μc st).prod (exposedLaw N Lc P c₀ M σ μc st) := by
  have : ∀ c, IsProbabilityMeasure (st c) := hst
  have : ∀ c, IsProbabilityMeasure (cellStateLaw μc (st c)) := fun c =>
    twoCopies_cellState_prob μc (st c)
  have hE : Measurable (exposedMap N Lc P c₀ σ) := exposedMap_measurable N Lc P c₀ σ
  have hμ : exposedLaw N Lc P c₀ M σ μc st =
      ((Measure.pi fun c : candSet N P c₀ => cellStateLaw μc (st c)).prod
        (Measure.pi fun _ : Site N => gaussianReal 0 (Real.toNNReal M⁻¹))).map
        (exposedMap N Lc P c₀ σ) := rfl
  have hT := twoCopies_tileMix_meas keep
  have hΦ : Measurable fun ω : Sample N × (Sample N × Sample N) =>
      (tileMix keep ω.1 ω.2.1, tileMix keep ω.2.2 ω.1) :=
    (hT.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).prodMk
      (hT.comp ((measurable_snd.comp measurable_snd).prodMk measurable_fst))
  have hO := twoCopies_omix_meas (α := fun _ : candSet N P c₀ => (Bool × CellCoord Lc) × (ℝ × ℝ))
    (β := fun _ : Site N => ℝ) (fun c : candSet N P c₀ => keep c) keep
  have hΨ : Measurable fun ω : ((candSet N P c₀ → (Bool × CellCoord Lc) × (ℝ × ℝ)) ×
      (Site N → ℝ)) × (((candSet N P c₀ → (Bool × CellCoord Lc) × (ℝ × ℝ)) × (Site N → ℝ)) ×
      ((candSet N P c₀ → (Bool × CellCoord Lc) × (ℝ × ℝ)) × (Site N → ℝ))) =>
      (twoCopies_omix (fun c : candSet N P c₀ => keep c) keep ω.1 ω.2.1,
        twoCopies_omix (fun c : candSet N P c₀ => keep c) keep ω.2.2 ω.1) :=
    (hO.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).prodMk
      (hO.comp ((measurable_snd.comp measurable_snd).prodMk measurable_fst))
  have hlaw := twoCopies_mix_law (fun c : candSet N P c₀ => cellStateLaw μc (st c))
    (fun _ : Site N => gaussianReal 0 (Real.toNNReal M⁻¹)) (fun c : candSet N P c₀ => keep c) keep
  rw [hμ, Measure.map_prod_map _ _ hE hE, Measure.map_prod_map _ _ hE (hE.prodMap hE),
    Measure.map_map hΦ (hE.prodMap (hE.prodMap hE))]
  have hcomp : ((fun ω : Sample N × (Sample N × Sample N) =>
      (tileMix keep ω.1 ω.2.1, tileMix keep ω.2.2 ω.1)) ∘
        Prod.map (exposedMap N Lc P c₀ σ)
          (Prod.map (exposedMap N Lc P c₀ σ) (exposedMap N Lc P c₀ σ))) =
      Prod.map (exposedMap N Lc P c₀ σ) (exposedMap N Lc P c₀ σ) ∘
        (fun ω => (twoCopies_omix (fun c : candSet N P c₀ => keep c) keep ω.1 ω.2.1,
          twoCopies_omix (fun c : candSet N P c₀ => keep c) keep ω.2.2 ω.1)) := by
    funext ω
    simp only [Function.comp_apply, Prod.map_fst, Prod.map_snd, Prod.map_apply]
    rw [twoCopies_exposedMap_mix c₀ σ keep hkeep, twoCopies_exposedMap_mix c₀ σ keep hkeep]
  rw [hcomp, ← Measure.map_map (hE.prodMap hE) hΨ, hlaw]

/-- Two measurable maps whose joint law is `μ ⊗ μ` each have the law `μ` and are
independent. -/
private theorem twoCopies_conj {Ω Z : Type*} [MeasurableSpace Ω] [MeasurableSpace Z]
    (Q : Measure Ω) [IsFiniteMeasure Q] (μ : Measure Z) [IsProbabilityMeasure μ] {f g : Ω → Z}
    (hf : Measurable f) (hg : Measurable g)
    (h : Q.map (fun ω => (f ω, g ω)) = μ.prod μ) :
    Q.map f = μ ∧ Q.map g = μ ∧ IndepFun f g Q := by
  have h1 : Q.map f = μ := by
    have := congrArg (Measure.map Prod.fst) h
    rw [Measure.map_map measurable_fst (hf.prodMk hg), Measure.map_fst_prod, measure_univ,
      one_smul] at this
    exact this
  have h2 : Q.map g = μ := by
    have := congrArg (Measure.map Prod.snd) h
    rw [Measure.map_map measurable_snd (hf.prodMk hg), Measure.map_snd_prod, measure_univ,
      one_smul] at this
    exact this
  refine ⟨h1, h2, ?_⟩
  rw [indepFun_iff_map_prod_eq_prod_map_map hf.aemeasurable hg.aemeasurable, h, h1, h2]

end ExposedLaw

/-! ### The cut identity -/

section Resolvent

/-- The real hopping matrix of the torus is symmetric. -/
private theorem twoCopies_hop_transpose :
    ((hopping N).map Complex.re)ᵀ = (hopping N).map Complex.re := by
  ext x y
  have h₁ : ∀ e : Site N, (x = y + e) ↔ (y = x - e) := fun e => by
    constructor <;> rintro rfl <;> abel
  have h₂ : ∀ e : Site N, (x = y - e) ↔ (y = x + e) := fun e => by
    constructor <;> rintro rfl <;> abel
  simp only [Matrix.transpose_apply, Matrix.map_apply, hopping, Matrix.of_apply, h₁, h₂]
  ring_nf

/-- The torus Hamiltonian `Ĥ = Adj + diag(v)` is symmetric. -/
private theorem twoCopies_ham_transpose (v : Site N → ℝ) :
    (torusHam N v)ᵀ = torusHam N v := by
  simp only [torusHam, Matrix.transpose_add, twoCopies_hop_transpose, Matrix.diagonal_transpose]

/-- The imaginary part of the quadratic form of `Ĥ − E − iD − iξ` with `Ĥ` real symmetric:
`Im ⟨u, A u⟩ = −Σ_k (a_k + ξ) |u_k|²`. -/
private theorem twoCopies_im_quad {H : Matrix (Site N) (Site N) ℝ} (hH : Hᵀ = H)
    (a : Site N → ℝ) (E ξ : ℝ) (u : Site N → ℂ) :
    (star u ⬝ᵥ (scatArg H a E ξ *ᵥ u)).im = -∑ k, (a k + ξ) * ‖u k‖ ^ 2 := by
  have hHerm : (H.map (fun t => (t : ℂ))).IsHermitian := by
    ext i j
    have := congrFun (congrFun hH j) i
    simp only [Matrix.transpose_apply] at this
    simp [Matrix.conjTranspose_apply, this]
  have him' : (star u ⬝ᵥ (H.map (fun t => (t : ℂ))) *ᵥ u).im = 0 :=
    Complex.conj_eq_iff_im.mp (Matrix.IsHermitian.star_dotProduct_mulVec_comm hHerm u u)
  have hs : star u ⬝ᵥ u = ((∑ x, ‖u x‖ ^ 2 : ℝ) : ℂ) := by
    simp [dotProduct, Complex.conj_mul']
  have ht : star u ⬝ᵥ (Matrix.diagonal (fun x => ((a x : ℝ) : ℂ)) *ᵥ u) =
      ((∑ x, a x * ‖u x‖ ^ 2 : ℝ) : ℂ) := by
    simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply, Complex.star_def]
    push_cast
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [mul_left_comm, Complex.conj_mul']
  simp only [scatArg, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
    dotProduct_smul, hs, ht]
  simp only [Complex.sub_im, him', smul_eq_mul, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.mul_re]
  simp only [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

/-- The matrix `Ĥ − E − iD − iξ` is symmetric. -/
private theorem twoCopies_arg_transpose (v a : Site N → ℝ) (E ξ : ℝ) :
    (scatArg (torusHam N v) a E ξ)ᵀ = scatArg (torusHam N v) a E ξ := by
  simp only [scatArg, Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one,
    Matrix.diagonal_transpose, ← Matrix.transpose_map, twoCopies_ham_transpose]

/-- The resolvent `G_ξ` is symmetric. -/
private theorem twoCopies_res_symm (V a : Site N → ℝ) (E ξ : ℝ) (x y : Site N) :
    scatResolvent (torusHam N V) a E ξ x y = scatResolvent (torusHam N V) a E ξ y x := by
  have h : (scatResolvent (torusHam N V) a E ξ)ᵀ = scatResolvent (torusHam N V) a E ξ := by
    rw [scatResolvent_eq, Matrix.transpose_nonsing_inv, twoCopies_arg_transpose]
  conv_lhs => rw [← h]
  rfl

/-- The entries of `S_ξ = I + 2i U G_ξ U`, `U = diag √a`. -/
private theorem twoCopies_scat_apply (H : Matrix (Site N) (Site N) ℝ) (a : Site N → ℝ)
    (E ξ : ℝ) (x y : Site N) :
    scatMatrix H a E ξ x y = (if x = y then 1 else 0) + 2 * Complex.I *
      (((Real.sqrt (a x) : ℝ) : ℂ) * scatResolvent H a E ξ x y * ((Real.sqrt (a y) : ℝ) : ℂ)) := by
  simp only [scatMatrix, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply,
    Matrix.mul_diagonal, Matrix.diagonal_mul, smul_eq_mul]

/-- The entries of `Ĥ - E - iD - iξ`. -/
private theorem twoCopies_arg_apply (V a : Site N → ℝ) (E ξ : ℝ) (u v : Site N) :
    scatArg (torusHam N V) a E ξ u v = (((hopping N u v).re : ℝ) : ℂ) +
      (if u = v then ((V u : ℂ) - E - Complex.I * a u - Complex.I * ξ) else 0) := by
  by_cases h : u = v
  · subst h
    simp [scatArg, torusHam, Matrix.sub_apply, Matrix.add_apply]
    ring
  · simp [scatArg, torusHam, Matrix.sub_apply, Matrix.add_apply, h]

/-- The real hopping entries lie in `[-4, 4]` and vanish off the four neighbours. -/
private theorem twoCopies_hop_re (u v : Site N) :
    |(hopping N u v).re| ≤ 4 ∧ ((hopping N u v).re ≠ 0 →
      v = u + (1, 0) ∨ v = u - (1, 0) ∨ v = u + (0, 1) ∨ v = u - (0, 1)) := by
  constructor
  · simp only [hopping, Matrix.of_apply]
    split_ifs <;> norm_num
  · intro h
    by_contra hc
    push Not at hc
    apply h
    simp [hopping, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2]

open Classical in
/-- The cut identity of §46.1.3 [step:KC4]: for two pencils that agree on `χ` and a row `x` in
`χ`, `G_{xy} - 1_χ(y) G'_{xy} = (G' (A' 1_χ - 1_χ A) G)_{xy}`, and the commutator lives on the
ends `W` of the bonds crossing `χ`, with entries of modulus at most `4`. -/
private theorem twoCopies_cut (V a V' a' : Site N → ℝ) (E ξ : ℝ) (χ : Site N → Prop)
    (W : Finset (Site N)) (hagree : ∀ z, χ z → V z = V' z ∧ a z = a' z)
    (hW : ∀ u v, (v = u + (1, 0) ∨ v = u - (1, 0) ∨ v = u + (0, 1) ∨ v = u - (0, 1)) →
      (χ u ↔ ¬ χ v) → u ∈ W ∧ v ∈ W)
    (hA : IsUnit (scatArg (torusHam N V) a E ξ).det)
    (hA' : IsUnit (scatArg (torusHam N V') a' E ξ).det) {x : Site N} (hx : χ x) (y : Site N) :
    ‖scatResolvent (torusHam N V) a E ξ x y -
        (if χ y then scatResolvent (torusHam N V') a' E ξ x y else 0)‖ ≤
      4 * ∑ u ∈ W, ∑ v ∈ W, ‖scatResolvent (torusHam N V') a' E ξ x u‖ *
        ‖scatResolvent (torusHam N V) a E ξ v y‖ := by
  classical
  set A := scatArg (torusHam N V) a E ξ with hAdef
  set A' := scatArg (torusHam N V') a' E ξ with hA'def
  set G := scatResolvent (torusHam N V) a E ξ with hGdef
  set G' := scatResolvent (torusHam N V') a' E ξ with hG'def
  set D : Matrix (Site N) (Site N) ℂ := Matrix.diagonal fun z => if χ z then 1 else 0 with hD
  set C := A' * D - D * A with hC
  have h1 : G' * A' = 1 := Matrix.nonsing_inv_mul _ hA'
  have h2 : A * G = 1 := Matrix.mul_nonsing_inv _ hA
  have hid : D * G - G' * D = G' * C * G := by
    calc D * G - G' * D = (G' * A') * D * G - G' * D * (A * G) := by
          rw [h1, h2, one_mul, mul_one]
      _ = G' * C * G := by rw [hC]; noncomm_ring
  have hent : G x y - (if χ y then G' x y else 0) = ∑ v, (∑ u, G' x u * C u v) * G v y := by
    have := congrFun (congrFun hid x) y
    rw [hD, Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.mul_apply] at this
    simp only [Matrix.mul_apply, hx, ↓reduceIte, one_mul] at this
    rw [← this]
    by_cases hy : χ y <;> simp [hy]
  have hCuv : ∀ u v, C u v = if u = v then (if χ u then A' u u - A u u else 0) else
      (((hopping N u v).re : ℝ) : ℂ) * ((if χ v then 1 else 0) - (if χ u then 1 else 0)) := by
    intro u v
    simp only [hC, Matrix.sub_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, hD]
    by_cases huv : u = v
    · subst huv
      by_cases hu : χ u <;> simp [hu]
    · simp only [huv, ↓reduceIte, hAdef, hA'def, twoCopies_arg_apply, add_zero]
      ring
  have hCz : ∀ u v, ¬ (u ∈ W ∧ v ∈ W) → C u v = 0 := by
    intro u v huv
    rw [hCuv]
    by_cases he : u = v
    · subst he
      simp only [↓reduceIte]
      by_cases hu : χ u
      · obtain ⟨e1, e2⟩ := hagree u hu
        simp only [hu, ↓reduceIte, hAdef, hA'def, twoCopies_arg_apply, e1, e2, sub_self]
      · simp [hu]
    · simp only [he, ↓reduceIte]
      by_cases hiff : (χ u ↔ ¬ χ v)
      · by_cases hh : (hopping N u v).re = 0
        · simp [hh]
        · exact absurd (hW u v ((twoCopies_hop_re u v).2 hh) hiff) huv
      · have : (χ u ↔ χ v) := by tauto
        by_cases hv : χ v
        · simp [hv, this.2 hv]
        · have hu : ¬ χ u := fun h' => hv (this.1 h')
          simp [hv, hu]
  have hC4 : ∀ u v, ‖C u v‖ ≤ 4 := by
    intro u v
    rw [hCuv]
    by_cases he : u = v
    · subst he
      simp only [↓reduceIte]
      by_cases hu : χ u
      · obtain ⟨e1, e2⟩ := hagree u hu
        simp only [hu, ↓reduceIte, hAdef, hA'def, twoCopies_arg_apply, e1, e2, sub_self,
          norm_zero]
        norm_num
      · simp [hu]
    · simp only [he, ↓reduceIte, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have h4 := (twoCopies_hop_re u v).1
      have hb : ‖((if χ v then (1 : ℂ) else 0) - if χ u then 1 else 0)‖ ≤ 1 := by
        by_cases hv : χ v <;> by_cases hu : χ u <;> simp [hv, hu]
      calc |(hopping N u v).re| * ‖((if χ v then (1 : ℂ) else 0) - if χ u then 1 else 0)‖
          ≤ 4 * 1 := mul_le_mul h4 hb (norm_nonneg _) (by norm_num)
        _ = 4 := by norm_num
  rw [hent]
  calc ‖∑ v, (∑ u, G' x u * C u v) * G v y‖
      ≤ ∑ v, (∑ u, ‖G' x u‖ * ‖C u v‖) * ‖G v y‖ := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun v _ => ?_)
        rw [norm_mul]
        refine mul_le_mul_of_nonneg_right ((norm_sum_le _ _).trans
          (le_of_eq (Finset.sum_congr rfl fun u _ => norm_mul _ _))) (norm_nonneg _)
    _ = ∑ v ∈ W, (∑ u, ‖G' x u‖ * ‖C u v‖) * ‖G v y‖ := by
        refine (Finset.sum_subset (Finset.subset_univ W) fun v _ hv => ?_).symm
        rw [Finset.sum_eq_zero fun u _ => by rw [hCz u v (fun h => hv h.2), norm_zero, mul_zero],
          zero_mul]
    _ = ∑ v ∈ W, (∑ u ∈ W, ‖G' x u‖ * ‖C u v‖) * ‖G v y‖ := by
        refine Finset.sum_congr rfl fun v _ => ?_
        congr 1
        exact (Finset.sum_subset (Finset.subset_univ W) fun u _ hu => by
          rw [hCz u v (fun h => hu h.1), norm_zero, mul_zero]).symm
    _ ≤ ∑ v ∈ W, (∑ u ∈ W, ‖G' x u‖ * 4) * ‖G v y‖ := by
        gcongr with v hv u hu
        exact hC4 u v
    _ = 4 * ∑ u ∈ W, ∑ v ∈ W, ‖G' x u‖ * ‖G v y‖ := by
        simp only [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by ring

/-- `Σ_k a_k |(G_ξ)_{kv}|² ≤ Im (G_ξ)_{vv}` for `a ≥ 0`, `ξ > 0`, from the imaginary part of the
pencil (§46.1.3 [step:KC4]). -/
private theorem twoCopies_ward_le (V a : Site N → ℝ) (ha : ∀ z, 0 ≤ a z) (E : ℝ) {ξ : ℝ}
    (hξ : 0 < ξ) (v : Site N) :
    ∑ k, a k * ‖scatResolvent (torusHam N V) a E ξ k v‖ ^ 2 ≤
      (scatResolvent (torusHam N V) a E ξ v v).im := by
  set G := scatResolvent (torusHam N V) a E ξ with hG
  set u : Site N → ℂ := G *ᵥ Pi.single v 1 with hu
  have hu' : ∀ k, u k = G k v := fun k => by
    simp [hu]
  have hAu : scatArg (torusHam N V) a E ξ *ᵥ u = Pi.single v 1 := by
    rw [hu, Matrix.mulVec_mulVec, hG, scatResolvent_eq,
      Matrix.mul_nonsing_inv _ (scatArg_isUnit (twoCopies_ham_transpose V) ha E hξ),
      Matrix.one_mulVec]
  have hq := twoCopies_im_quad (twoCopies_ham_transpose V) a E ξ u
  rw [hAu] at hq
  have hs : star u ⬝ᵥ Pi.single v 1 = star (u v) := by
    simp [dotProduct, Pi.single_apply]
  rw [hs, hu', Complex.star_def, Complex.conj_im] at hq
  have hsum : ∑ k, (a k + ξ) * ‖u k‖ ^ 2 = (G v v).im := by linarith
  calc ∑ k, a k * ‖G k v‖ ^ 2 ≤ ∑ k, (a k + ξ) * ‖u k‖ ^ 2 :=
        Finset.sum_le_sum fun k _ => by
          rw [hu']; nlinarith [sq_nonneg ‖G k v‖]
    _ = (G v v).im := hsum

/-- The entries of `S = S_0` have modulus at most `1` for strengths `a ≥ 0`. -/
private theorem twoCopies_scat_le_one (V a : Site N → ℝ) (ha : ∀ z, 0 ≤ a z) (E : ℝ)
    (x y : Site N) : ‖scatMatrix (torusHam N V) a E 0 x y‖ ≤ 1 := by
  by_cases hU : IsUnit (scatArg (torusHam N V) a E 0).det
  · exact entry_norm_bound_of_unitary
      (scatMatrix_mem_unitaryGroup (twoCopies_ham_transpose V) ha E hU) x y
  · have h0 : scatResolvent (torusHam N V) a E 0 = 0 := by
      rw [scatResolvent_eq]
      exact Matrix.nonsing_inv_apply_not_isUnit _ hU
    rw [twoCopies_scat_apply, h0]
    split_ifs <;> simp

end Resolvent

/-! ### The bounds at one sample of the triple -/

section Pointwise

/-- The squared Hilbert–Schmidt distance `‖S_δ - S‖²_HS` of the regularized and the exact
scattering matrices of a sample with probes `γ`, bounded in mean by (46.5) [eq:KC9]. -/
def twoCopies_dist (E δ : ℝ) (γ : Site N → ℝ) (w : Sample N) : ℝ :=
  ∑ x, ∑ y, ‖(scatMatrix (torusHam N w.1) (w.2 + γ) E δ -
    scatMatrix (torusHam N w.1) (w.2 + γ) E 0) x y‖ ^ 2

/-- The resolvent mass `Σ_{y ∈ W} Σ_{k ∈ J} a_k |(G_δ)_{yk}|²` from the inputs `J` to the cut
ends `W`, whose fourth root is bounded in mean by (46.7) [eq:KC8]. -/
def twoCopies_resp (E δ : ℝ) (γ : Site N → ℝ) (W J : Finset (Site N)) (w : Sample N) : ℝ :=
  ∑ y ∈ W, ∑ k ∈ J, (w.2 + γ) k * ‖scatResolvent (torusHam N w.1) (w.2 + γ) E δ y k‖ ^ 2

/-- The total resolvent mass `Σ_v Σ_k a_k |(G_δ)_{kv}|²`, at most `Tr Im G_δ`
(§46.1.3 [step:KC4]). -/
def twoCopies_ward (E δ : ℝ) (γ : Site N → ℝ) (w : Sample N) : ℝ :=
  ∑ v, ∑ k, (w.2 + γ) k * ‖scatResolvent (torusHam N w.1) (w.2 + γ) E δ k v‖ ^ 2

/-- One term of the resolvent mass at the cut ends. -/
private theorem twoCopies_resp_ge {E δ : ℝ} {γ : Site N → ℝ} {w : Sample N}
    (hw : ∀ z, 0 ≤ (w.2 + γ) z) {W J : Finset (Site N)} {y k : Site N} (hy : y ∈ W)
    (hk : k ∈ J) :
    (w.2 + γ) k * ‖scatResolvent (torusHam N w.1) (w.2 + γ) E δ y k‖ ^ 2 ≤
      twoCopies_resp E δ γ W J w := by
  unfold twoCopies_resp
  have h0 : ∀ y' k', 0 ≤ (w.2 + γ) k' *
      ‖scatResolvent (torusHam N w.1) (w.2 + γ) E δ y' k'‖ ^ 2 := fun y' k' =>
    mul_nonneg (hw k') (sq_nonneg _)
  refine le_trans ?_ (Finset.single_le_sum (fun y' _ => Finset.sum_nonneg fun k' _ => h0 y' k') hy)
  exact Finset.single_le_sum (f := fun k' => (w.2 + γ) k' *
    ‖scatResolvent (torusHam N w.1) (w.2 + γ) E δ y k'‖ ^ 2) (fun k' _ => h0 y k') hk

/-- The resolvent mass at the cut ends is nonnegative. -/
private theorem twoCopies_resp_nonneg {E δ : ℝ} {γ : Site N → ℝ} {w : Sample N}
    (hw : ∀ z, 0 ≤ (w.2 + γ) z) (W J : Finset (Site N)) : 0 ≤ twoCopies_resp E δ γ W J w :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun k _ => mul_nonneg (hw k) (sq_nonneg _)

/-- One term of the total resolvent mass. -/
private theorem twoCopies_ward_ge {E δ : ℝ} {γ : Site N → ℝ} {w : Sample N}
    (hw : ∀ z, 0 ≤ (w.2 + γ) z) (k v : Site N) :
    (w.2 + γ) k * ‖scatResolvent (torusHam N w.1) (w.2 + γ) E δ k v‖ ^ 2 ≤
      twoCopies_ward E δ γ w := by
  unfold twoCopies_ward
  have h0 : ∀ v' k', 0 ≤ (w.2 + γ) k' *
      ‖scatResolvent (torusHam N w.1) (w.2 + γ) E δ k' v'‖ ^ 2 := fun v' k' =>
    mul_nonneg (hw k') (sq_nonneg _)
  refine le_trans ?_ (Finset.single_le_sum (fun v' _ => Finset.sum_nonneg fun k' _ => h0 v' k')
    (Finset.mem_univ v))
  exact Finset.single_le_sum (f := fun k' => (w.2 + γ) k' *
    ‖scatResolvent (torusHam N w.1) (w.2 + γ) E δ k' v‖ ^ 2) (fun k' _ => h0 v k')
    (Finset.mem_univ k)

/-- One entry of `S_δ - S` is bounded by the squared Hilbert–Schmidt distance. -/
private theorem twoCopies_dist_ge (E δ : ℝ) (γ : Site N → ℝ) (w : Sample N) (x y : Site N) :
    ‖scatMatrix (torusHam N w.1) (w.2 + γ) E δ x y -
        scatMatrix (torusHam N w.1) (w.2 + γ) E 0 x y‖ ^ 2 ≤ twoCopies_dist E δ γ w := by
  unfold twoCopies_dist
  have h0 : ∀ x' y', 0 ≤ ‖(scatMatrix (torusHam N w.1) (w.2 + γ) E δ -
      scatMatrix (torusHam N w.1) (w.2 + γ) E 0) x' y'‖ ^ 2 := fun _ _ => sq_nonneg _
  refine le_trans ?_ (Finset.single_le_sum (fun x' _ => Finset.sum_nonneg fun y' _ => h0 x' y')
    (Finset.mem_univ x))
  exact Finset.single_le_sum (f := fun y' => ‖(scatMatrix (torusHam N w.1) (w.2 + γ) E δ -
      scatMatrix (torusHam N w.1) (w.2 + γ) E 0) x y'‖ ^ 2) (fun y' _ => h0 x y')
    (Finset.mem_univ y)

omit [NeZero N] in
/-- `min 1 (x + y) ≤ min 1 x + min 1 y` for `x, y ≥ 0`. -/
private theorem twoCopies_min_add {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    min 1 (x + y) ≤ min 1 x + min 1 y := by
  rcases le_total 1 x with h | h
  · rw [min_eq_left h]
    exact le_add_of_le_of_nonneg (min_le_left _ _) (le_min zero_le_one hy)
  · rcases le_total 1 y with h' | h'
    · rw [min_eq_left h']
      linarith [min_le_left 1 (x + y), le_min zero_le_one hx]
    · rw [min_eq_right h, min_eq_right h']
      exact min_le_right _ _

omit [NeZero N] in
/-- `min 1 d ≤ λ + D/λ` for `0 ≤ d`, `d² ≤ D`, `λ > 0`. -/
private theorem twoCopies_min_sq {d D l : ℝ} (hd : 0 ≤ d) (hl : 0 < l) (hD : d ^ 2 ≤ D) :
    min 1 d ≤ l + l⁻¹ * D := by
  have key : d ≤ l + l⁻¹ * d ^ 2 := by
    have e : l + l⁻¹ * d ^ 2 - d = ((d - l) ^ 2 + d * l) / l := by field_simp; ring
    have : 0 ≤ ((d - l) ^ 2 + d * l) / l := by positivity
    linarith
  have h2 : l⁻¹ * d ^ 2 ≤ l⁻¹ * D := mul_le_mul_of_nonneg_left hD (inv_pos.2 hl).le
  linarith [min_le_right 1 d]

omit [NeZero N] in
/-- `min 1 y ≤ y^{1/4}` for `y ≥ 0`. -/
private theorem twoCopies_min_rpow {y : ℝ} (hy : 0 ≤ y) : min 1 y ≤ y ^ (1 / 4 : ℝ) := by
  rcases le_total y 1 with h | h
  · rw [min_eq_right h]
    exact Real.self_le_rpow_of_le_one hy h (by norm_num)
  · rw [min_eq_left h]
    exact Real.one_le_rpow h (by norm_num)

omit [NeZero N] in
/-- `s² - s'² ≤ 2 min(1, r)` for `s, s' ∈ [0, 1]` and `s ≤ s' + r`. -/
private theorem twoCopies_sq_diff {s s' r : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hs'0 : 0 ≤ s')
    (hs'1 : s' ≤ 1) (hr : 0 ≤ r) (h : s ≤ s' + r) : s ^ 2 - s' ^ 2 ≤ 2 * min 1 r := by
  rcases le_total 1 r with h1 | h1
  · rw [min_eq_left h1]
    nlinarith
  · rw [min_eq_right h1]
    rcases le_total s s' with h2 | h2
    · nlinarith
    · nlinarith

omit [NeZero N] in
/-- `‖z - ẑ‖ ≤ 2 min(1, r)` for `‖z‖, ‖ẑ‖ ≤ 1` and `‖z - ẑ‖ ≤ r`. -/
private theorem twoCopies_diff_le {z z' : ℂ} {r : ℝ} (hz : ‖z‖ ≤ 1) (hz' : ‖z'‖ ≤ 1)
    (h : ‖z - z'‖ ≤ r) : ‖z - z'‖ ≤ 2 * min 1 r := by
  have h2 : ‖z - z'‖ ≤ 2 := (norm_sub_le z z').trans (by linarith)
  rcases le_total 1 r with h1 | h1
  · rw [min_eq_left h1]; linarith
  · rw [min_eq_right h1]; linarith [norm_nonneg (z - z')]

open Classical in
/-- The reflection at `j` of two samples that agree on `χ ∋ j` differs at `δ > 0` by at most
`4 |W|² (b' + b)`, `b, b'` the resolvent masses from `j` to the cut ends `W` (§46.1.3
[step:KC4]). -/
private theorem twoCopies_jdelta {w w' : Sample N} {γ : Site N → ℝ}
    (hw : ∀ z, 0 ≤ (w.2 + γ) z) (hw' : ∀ z, 0 ≤ (w'.2 + γ) z) (E : ℝ) {δ : ℝ} (hδ : 0 < δ)
    (χ : Site N → Prop) (W : Finset (Site N))
    (hagree : ∀ z, χ z → w.1 z = w'.1 z ∧ w.2 z = w'.2 z)
    (hW : ∀ u v, (v = u + (1, 0) ∨ v = u - (1, 0) ∨ v = u + (0, 1) ∨ v = u - (0, 1)) →
      (χ u ↔ ¬ χ v) → u ∈ W ∧ v ∈ W) {j : Site N} (hj : χ j) :
    ‖scatMatrix (torusHam N w.1) (w.2 + γ) E δ j j -
        scatMatrix (torusHam N w'.1) (w'.2 + γ) E δ j j‖ ≤
      4 * (W.card : ℝ) ^ 2 * (twoCopies_resp E δ γ W {j} w' + twoCopies_resp E δ γ W {j} w) := by
  set a := w.2 + γ with ha
  set a' := w'.2 + γ with ha'
  set G := scatResolvent (torusHam N w.1) a E δ with hG
  set G' := scatResolvent (torusHam N w'.1) a' E δ with hG'
  have hag : ∀ z, χ z → w.1 z = w'.1 z ∧ a z = a' z := fun z hz =>
    ⟨(hagree z hz).1, by simp only [ha, ha', Pi.add_apply, (hagree z hz).2]⟩
  have hcut := twoCopies_cut w.1 a w'.1 a' E δ χ W hag hW
    (scatArg_isUnit (twoCopies_ham_transpose w.1) hw E hδ)
    (scatArg_isUnit (twoCopies_ham_transpose w'.1) hw' E hδ) hj j
  simp only [hj, ↓reduceIte] at hcut
  have haj : a' j = a j := ((hag j hj).2).symm
  rw [twoCopies_scat_apply, twoCopies_scat_apply, haj]
  have hs : ((Real.sqrt (a j) : ℝ) : ℂ) * ((Real.sqrt (a j) : ℝ) : ℂ) = ((a j : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hw j)]
  have e : (if j = j then (1 : ℂ) else 0) + 2 * Complex.I * (((Real.sqrt (a j) : ℝ) : ℂ) *
      G j j * ((Real.sqrt (a j) : ℝ) : ℂ)) - ((if j = j then (1 : ℂ) else 0) +
      2 * Complex.I * (((Real.sqrt (a j) : ℝ) : ℂ) * G' j j * ((Real.sqrt (a j) : ℝ) : ℂ))) =
      ((2 * a j : ℝ) : ℂ) * Complex.I * (G j j - G' j j) := by
    push_cast
    linear_combination (2 * Complex.I * (G j j - G' j j)) * hs
  have ha0 : (0 : ℝ) ≤ 2 * a j := by linarith [hw j]
  rw [e, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg ha0]
  have hterm : ∀ u ∈ W, ∀ v ∈ W, 2 * a j * (‖G' j u‖ * ‖G v j‖) ≤
      twoCopies_resp E δ γ W {j} w' + twoCopies_resp E δ γ W {j} w := by
    intro u hu v hv
    have h1 : a' j * ‖G' u j‖ ^ 2 ≤ twoCopies_resp E δ γ W {j} w' :=
      twoCopies_resp_ge hw' hu (Finset.mem_singleton_self j)
    have h2 : a j * ‖G v j‖ ^ 2 ≤ twoCopies_resp E δ γ W {j} w :=
      twoCopies_resp_ge hw hv (Finset.mem_singleton_self j)
    rw [haj, hG', twoCopies_res_symm w'.1 a' E δ u j, ← hG'] at h1
    nlinarith [sq_nonneg (‖G' j u‖ - ‖G v j‖), hw j]
  calc 2 * a j * ‖G j j - G' j j‖ ≤
        2 * a j * (4 * ∑ u ∈ W, ∑ v ∈ W, ‖G' j u‖ * ‖G v j‖) :=
        mul_le_mul_of_nonneg_left hcut ha0
    _ = 4 * ∑ u ∈ W, ∑ v ∈ W, 2 * a j * (‖G' j u‖ * ‖G v j‖) := by
        simp only [Finset.mul_sum]
        exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by ring
    _ ≤ 4 * ∑ u ∈ W, ∑ v ∈ W,
          (twoCopies_resp E δ γ W {j} w' + twoCopies_resp E δ γ W {j} w) := by
        gcongr with u hu v hv
        exact hterm u hu v hv
    _ = 4 * (W.card : ℝ) ^ 2 *
          (twoCopies_resp E δ γ W {j} w' + twoCopies_resp E δ γ W {j} w) := by
        simp only [Finset.sum_const, nsmul_eq_mul]
        ring

open Classical in
/-- An entry `(x, y)`, `x ∈ X ∩ χ`, `y ≠ x`, of `S_δ` of a sample is at most the entry of a
sample that agrees on `χ`, plus `4 |W|² (Λ b' + T/Λ)` with `b'` the resolvent mass of the
second sample from `X` to the cut ends `W` and `T` the total resolvent mass of the first
(§46.1.3 [step:KC4]). -/
private theorem twoCopies_xdelta {w w' : Sample N} {γ : Site N → ℝ}
    (hw : ∀ z, 0 ≤ (w.2 + γ) z) (hw' : ∀ z, 0 ≤ (w'.2 + γ) z) (E : ℝ) {δ Λ : ℝ} (hδ : 0 < δ)
    (hΛ : 0 < Λ) (χ : Site N → Prop) (W X : Finset (Site N))
    (hagree : ∀ z, χ z → w.1 z = w'.1 z ∧ w.2 z = w'.2 z)
    (hW : ∀ u v, (v = u + (1, 0) ∨ v = u - (1, 0) ∨ v = u + (0, 1) ∨ v = u - (0, 1)) →
      (χ u ↔ ¬ χ v) → u ∈ W ∧ v ∈ W) {x y : Site N} (hxX : x ∈ X) (hx : χ x) (hxy : x ≠ y) :
    ‖scatMatrix (torusHam N w.1) (w.2 + γ) E δ x y‖ ≤
      ‖scatMatrix (torusHam N w'.1) (w'.2 + γ) E δ x y‖ +
        4 * (W.card : ℝ) ^ 2 * (Λ * twoCopies_resp E δ γ W X w' + twoCopies_ward E δ γ w / Λ) := by
  set a := w.2 + γ with ha
  set a' := w'.2 + γ with ha'
  set G := scatResolvent (torusHam N w.1) a E δ with hG
  set G' := scatResolvent (torusHam N w'.1) a' E δ with hG'
  have hag : ∀ z, χ z → w.1 z = w'.1 z ∧ a z = a' z := fun z hz =>
    ⟨(hagree z hz).1, by simp only [ha, ha', Pi.add_apply, (hagree z hz).2]⟩
  have hcut := twoCopies_cut w.1 a w'.1 a' E δ χ W hag hW
    (scatArg_isUnit (twoCopies_ham_transpose w.1) hw E hδ)
    (scatArg_isUnit (twoCopies_ham_transpose w'.1) hw' E hδ) hx y
  rw [twoCopies_scat_apply, twoCopies_scat_apply]
  simp only [hxy, ↓reduceIte, zero_add]
  set T := if χ y then G' x y else 0 with hT
  have hsplit : 2 * Complex.I * (((Real.sqrt (a x) : ℝ) : ℂ) * G x y *
      ((Real.sqrt (a y) : ℝ) : ℂ)) = 2 * Complex.I * (((Real.sqrt (a x) : ℝ) : ℂ) * T *
      ((Real.sqrt (a y) : ℝ) : ℂ)) + 2 * Complex.I * (((Real.sqrt (a x) : ℝ) : ℂ) *
      (G x y - T) * ((Real.sqrt (a y) : ℝ) : ℂ)) := by ring
  rw [hsplit]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · by_cases hy : χ y
    · have hax : a' x = a x := ((hag x hx).2).symm
      have hay : a' y = a y := ((hag y hy).2).symm
      simp only [hT, hy, ↓reduceIte, hax, hay]
      exact le_rfl
    · simp only [hT, hy, ↓reduceIte, mul_zero, zero_mul, norm_zero]
      exact norm_nonneg _
  · have hn : ‖2 * Complex.I * (((Real.sqrt (a x) : ℝ) : ℂ) * (G x y - T) *
        ((Real.sqrt (a y) : ℝ) : ℂ))‖ =
        2 * Real.sqrt (a x) * Real.sqrt (a y) * ‖G x y - T‖ := by
      simp only [norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg _)]
      norm_num
      ring
    rw [hn]
    have hterm : ∀ u ∈ W, ∀ v ∈ W, 2 * Real.sqrt (a x) * Real.sqrt (a y) *
        (‖G' x u‖ * ‖G v y‖) ≤
        Λ * twoCopies_resp E δ γ W X w' + twoCopies_ward E δ γ w / Λ := by
      intro u hu v hv
      set A := Real.sqrt (a x) * ‖G' x u‖ with hAdef
      set B := Real.sqrt (a y) * ‖G v y‖ with hBdef
      have hAB : 2 * A * B ≤ Λ * A ^ 2 + B ^ 2 / Λ := by
        have e : Λ * A ^ 2 + B ^ 2 / Λ - 2 * A * B = (Λ * A - B) ^ 2 / Λ := by
          field_simp; ring
        have : 0 ≤ (Λ * A - B) ^ 2 / Λ := div_nonneg (sq_nonneg _) hΛ.le
        linarith
      have hA2 : A ^ 2 ≤ twoCopies_resp E δ γ W X w' := by
        have h1 : a' x * ‖G' u x‖ ^ 2 ≤ twoCopies_resp E δ γ W X w' := twoCopies_resp_ge hw' hu hxX
        rw [hG', twoCopies_res_symm w'.1 a' E δ u x, ← hG', ← (hag x hx).2] at h1
        rw [hAdef, mul_pow, Real.sq_sqrt (hw x)]
        exact h1
      have hB2 : B ^ 2 ≤ twoCopies_ward E δ γ w := by
        have h1 := twoCopies_ward_ge (E := E) (δ := δ) hw y v
        rw [twoCopies_res_symm w.1 (w.2 + γ) E δ y v] at h1
        rw [hBdef, mul_pow, Real.sq_sqrt (hw y)]
        exact h1
      calc 2 * Real.sqrt (a x) * Real.sqrt (a y) * (‖G' x u‖ * ‖G v y‖) = 2 * A * B := by ring
        _ ≤ Λ * A ^ 2 + B ^ 2 / Λ := hAB
        _ ≤ Λ * twoCopies_resp E δ γ W X w' + twoCopies_ward E δ γ w / Λ := by
          gcongr
    calc 2 * Real.sqrt (a x) * Real.sqrt (a y) * ‖G x y - T‖ ≤
          2 * Real.sqrt (a x) * Real.sqrt (a y) *
            (4 * ∑ u ∈ W, ∑ v ∈ W, ‖G' x u‖ * ‖G v y‖) :=
          mul_le_mul_of_nonneg_left hcut (by positivity)
      _ = 4 * ∑ u ∈ W, ∑ v ∈ W, 2 * Real.sqrt (a x) * Real.sqrt (a y) *
            (‖G' x u‖ * ‖G v y‖) := by
          simp only [Finset.mul_sum]
          exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by ring
      _ ≤ 4 * ∑ u ∈ W, ∑ v ∈ W,
            (Λ * twoCopies_resp E δ γ W X w' + twoCopies_ward E δ γ w / Λ) := by
          gcongr with u hu v hv
          exact hterm u hu v hv
      _ = 4 * (W.card : ℝ) ^ 2 *
            (Λ * twoCopies_resp E δ γ W X w' + twoCopies_ward E δ γ w / Λ) := by
          simp only [Finset.sum_const, nsmul_eq_mul]
          ring

open Classical in
/-- The reflection at `j` of two samples that agree on `χ ∋ j` (§46.1.3 [step:KC4]):
`|S_jj - S'_jj| ≤ 2 (2λ + λ⁻¹ (‖S_δ - S‖²_HS + ‖S'_δ - S'‖²_HS) + (4|W|² b')^{1/4} +
(4|W|² b)^{1/4})`. -/
private theorem twoCopies_jfinal {w w' : Sample N} {γ : Site N → ℝ}
    (hw : ∀ z, 0 ≤ (w.2 + γ) z) (hw' : ∀ z, 0 ≤ (w'.2 + γ) z) (E : ℝ) {δ lam : ℝ}
    (hδ : 0 < δ) (hlam : 0 < lam) (χ : Site N → Prop) (W : Finset (Site N))
    (hagree : ∀ z, χ z → w.1 z = w'.1 z ∧ w.2 z = w'.2 z)
    (hW : ∀ u v, (v = u + (1, 0) ∨ v = u - (1, 0) ∨ v = u + (0, 1) ∨ v = u - (0, 1)) →
      (χ u ↔ ¬ χ v) → u ∈ W ∧ v ∈ W) {j : Site N} (hj : χ j) :
    ‖scatMatrix (torusHam N w.1) (w.2 + γ) E 0 j j -
        scatMatrix (torusHam N w'.1) (w'.2 + γ) E 0 j j‖ ≤
      2 * (2 * lam + lam⁻¹ * (twoCopies_dist E δ γ w + twoCopies_dist E δ γ w') +
        ((4 * (W.card : ℝ) ^ 2 * twoCopies_resp E δ γ W {j} w') ^ (1 / 4 : ℝ) +
          (4 * (W.card : ℝ) ^ 2 * twoCopies_resp E δ γ W {j} w) ^ (1 / 4 : ℝ))) := by
  set z0 := scatMatrix (torusHam N w.1) (w.2 + γ) E 0 j j with hz0
  set z0' := scatMatrix (torusHam N w'.1) (w'.2 + γ) E 0 j j with hz0'
  set zd := scatMatrix (torusHam N w.1) (w.2 + γ) E δ j j with hzd
  set zd' := scatMatrix (torusHam N w'.1) (w'.2 + γ) E δ j j with hzd'
  set R1 := 4 * (W.card : ℝ) ^ 2 * twoCopies_resp E δ γ W {j} w' with hR1def
  set R2 := 4 * (W.card : ℝ) ^ 2 * twoCopies_resp E δ γ W {j} w with hR2def
  have hR : ‖zd - zd'‖ ≤ R1 + R2 := by
    have := twoCopies_jdelta hw hw' E hδ χ W hagree hW hj
    rw [hR1def, hR2def]; linarith
  have hR1 : 0 ≤ R1 := mul_nonneg (by positivity) (twoCopies_resp_nonneg hw' _ _)
  have hR2 : 0 ≤ R2 := mul_nonneg (by positivity) (twoCopies_resp_nonneg hw _ _)
  have htri : ‖z0 - z0'‖ ≤ ‖zd - z0‖ + ‖zd' - z0'‖ + R1 + R2 := by
    have e : z0 - z0' = (zd - zd') - (zd - z0) + (zd' - z0') := by ring
    rw [e]
    calc ‖(zd - zd') - (zd - z0) + (zd' - z0')‖ ≤ ‖zd - zd'‖ + ‖zd - z0‖ + ‖zd' - z0'‖ :=
          (norm_add_le _ _).trans (add_le_add_left (norm_sub_le _ _) _)
      _ ≤ ‖zd - z0‖ + ‖zd' - z0'‖ + R1 + R2 := by linarith
  have h2 := twoCopies_diff_le (twoCopies_scat_le_one _ _ hw E j j)
    (twoCopies_scat_le_one _ _ hw' E j j) htri
  have hm : min 1 (‖zd - z0‖ + ‖zd' - z0'‖ + R1 + R2) ≤
      min 1 ‖zd - z0‖ + min 1 ‖zd' - z0'‖ + min 1 R1 + min 1 R2 := by
    calc min 1 (‖zd - z0‖ + ‖zd' - z0'‖ + R1 + R2) ≤
          min 1 (‖zd - z0‖ + ‖zd' - z0'‖ + R1) + min 1 R2 :=
          twoCopies_min_add (by positivity) hR2
      _ ≤ min 1 (‖zd - z0‖ + ‖zd' - z0'‖) + min 1 R1 + min 1 R2 := by
          gcongr; exact twoCopies_min_add (by positivity) hR1
      _ ≤ min 1 ‖zd - z0‖ + min 1 ‖zd' - z0'‖ + min 1 R1 + min 1 R2 := by
          gcongr; exact twoCopies_min_add (norm_nonneg _) (norm_nonneg _)
  have hd := twoCopies_min_sq (norm_nonneg _) hlam (twoCopies_dist_ge E δ γ w j j)
  have hd' := twoCopies_min_sq (norm_nonneg _) hlam (twoCopies_dist_ge E δ γ w' j j)
  have hq1 := twoCopies_min_rpow hR1
  have hq2 := twoCopies_min_rpow hR2
  rw [mul_add lam⁻¹]
  linarith

open Classical in
/-- The block mass `𝒰² = Σ_{x ∈ X} Σ_{y ∈ Y} |S_xy|²` of a sample exceeds that of a sample that
agrees on `χ ⊇ X`, `X ∩ Y = ∅`, by at most `|X| |Y|` times
`2 (2λ + λ⁻¹ (‖S_δ - S‖²_HS + ‖S'_δ - S'‖²_HS) + (4|W|² Λ b')^{1/4} + 4|W|² T/Λ)`
(§46.1.3 [step:KC4]). -/
private theorem twoCopies_xfinal {w w' : Sample N} {γ : Site N → ℝ}
    (hw : ∀ z, 0 ≤ (w.2 + γ) z) (hw' : ∀ z, 0 ≤ (w'.2 + γ) z) (E : ℝ) {δ lam Λ : ℝ}
    (hδ : 0 < δ) (hlam : 0 < lam) (hΛ : 0 < Λ) (χ : Site N → Prop) (W X Y : Finset (Site N))
    (hagree : ∀ z, χ z → w.1 z = w'.1 z ∧ w.2 z = w'.2 z)
    (hW : ∀ u v, (v = u + (1, 0) ∨ v = u - (1, 0) ∨ v = u + (0, 1) ∨ v = u - (0, 1)) →
      (χ u ↔ ¬ χ v) → u ∈ W ∧ v ∈ W) (hX : ∀ x ∈ X, χ x)
    (hXY : ∀ x ∈ X, ∀ y ∈ Y, x ≠ y) :
    max 0 ((∑ x ∈ X, ∑ y ∈ Y, ‖scatMatrix (torusHam N w.1) (w.2 + γ) E 0 x y‖ ^ 2) -
      ∑ x ∈ X, ∑ y ∈ Y, ‖scatMatrix (torusHam N w'.1) (w'.2 + γ) E 0 x y‖ ^ 2) ≤
    ((X.card : ℝ) * Y.card) * (2 * (2 * lam + lam⁻¹ *
      (twoCopies_dist E δ γ w + twoCopies_dist E δ γ w') +
      ((4 * (W.card : ℝ) ^ 2 * Λ * twoCopies_resp E δ γ W X w') ^ (1 / 4 : ℝ) +
        4 * (W.card : ℝ) ^ 2 * twoCopies_ward E δ γ w / Λ))) := by
  set K := 2 * (2 * lam + lam⁻¹ * (twoCopies_dist E δ γ w + twoCopies_dist E δ γ w') +
      ((4 * (W.card : ℝ) ^ 2 * Λ * twoCopies_resp E δ γ W X w') ^ (1 / 4 : ℝ) +
        4 * (W.card : ℝ) ^ 2 * twoCopies_ward E δ γ w / Λ)) with hK
  have hwd0 : 0 ≤ twoCopies_ward E δ γ w :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun k _ => mul_nonneg (hw k) (sq_nonneg _)
  have hd0 : ∀ w'' : Sample N, 0 ≤ twoCopies_dist E δ γ w'' := fun _ =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hR1 : 0 ≤ 4 * (W.card : ℝ) ^ 2 * Λ * twoCopies_resp E δ γ W X w' :=
    mul_nonneg (by positivity) (twoCopies_resp_nonneg hw' _ _)
  have hR2 : 0 ≤ 4 * (W.card : ℝ) ^ 2 * twoCopies_ward E δ γ w / Λ := by positivity
  have hK0 : 0 ≤ K := by
    have := Real.rpow_nonneg hR1 (1 / 4 : ℝ)
    have := hd0 w
    have := hd0 w'
    positivity
  have hent : ∀ x ∈ X, ∀ y ∈ Y, ‖scatMatrix (torusHam N w.1) (w.2 + γ) E 0 x y‖ ^ 2 -
      ‖scatMatrix (torusHam N w'.1) (w'.2 + γ) E 0 x y‖ ^ 2 ≤ K := by
    intro x hx y hy
    set s := ‖scatMatrix (torusHam N w.1) (w.2 + γ) E 0 x y‖ with hs
    set s' := ‖scatMatrix (torusHam N w'.1) (w'.2 + γ) E 0 x y‖ with hs'
    set d := ‖scatMatrix (torusHam N w.1) (w.2 + γ) E δ x y -
      scatMatrix (torusHam N w.1) (w.2 + γ) E 0 x y‖ with hd
    set d' := ‖scatMatrix (torusHam N w'.1) (w'.2 + γ) E δ x y -
      scatMatrix (torusHam N w'.1) (w'.2 + γ) E 0 x y‖ with hd'
    set R1 := 4 * (W.card : ℝ) ^ 2 * Λ * twoCopies_resp E δ γ W X w' with hR1def
    set R2 := 4 * (W.card : ℝ) ^ 2 * twoCopies_ward E δ γ w / Λ with hR2def
    have hxd := twoCopies_xdelta hw hw' E hδ hΛ χ W X hagree hW hx (hX x hx) (hXY x hx y hy)
    have e12 : 4 * (W.card : ℝ) ^ 2 * (Λ * twoCopies_resp E δ γ W X w' +
        twoCopies_ward E δ γ w / Λ) = R1 + R2 := by rw [hR1def, hR2def]; ring
    rw [e12] at hxd
    have hsr : s ≤ s' + (d + d' + R1 + R2) := by
      have t1 : s ≤ ‖scatMatrix (torusHam N w.1) (w.2 + γ) E δ x y‖ + d := by
        rw [hs, hd]
        have := norm_sub_le (scatMatrix (torusHam N w.1) (w.2 + γ) E δ x y)
          (scatMatrix (torusHam N w.1) (w.2 + γ) E δ x y -
            scatMatrix (torusHam N w.1) (w.2 + γ) E 0 x y)
        rw [sub_sub_cancel] at this
        exact this
      have t2 : ‖scatMatrix (torusHam N w'.1) (w'.2 + γ) E δ x y‖ ≤ s' + d' := by
        rw [hs', hd']
        have := norm_add_le (scatMatrix (torusHam N w'.1) (w'.2 + γ) E 0 x y)
          (scatMatrix (torusHam N w'.1) (w'.2 + γ) E δ x y -
            scatMatrix (torusHam N w'.1) (w'.2 + γ) E 0 x y)
        rw [add_sub_cancel] at this
        exact this
      linarith
    have hsq := twoCopies_sq_diff (norm_nonneg _) (twoCopies_scat_le_one _ _ hw E x y)
      (norm_nonneg _) (twoCopies_scat_le_one _ _ hw' E x y)
      (by have := norm_nonneg (scatMatrix (torusHam N w.1) (w.2 + γ) E δ x y -
            scatMatrix (torusHam N w.1) (w.2 + γ) E 0 x y)
          have := norm_nonneg (scatMatrix (torusHam N w'.1) (w'.2 + γ) E δ x y -
            scatMatrix (torusHam N w'.1) (w'.2 + γ) E 0 x y)
          positivity) hsr
    have hm : min 1 (d + d' + R1 + R2) ≤ min 1 d + min 1 d' + min 1 R1 + min 1 R2 := by
      calc min 1 (d + d' + R1 + R2) ≤ min 1 (d + d' + R1) + min 1 R2 :=
            twoCopies_min_add (by positivity) hR2
        _ ≤ min 1 (d + d') + min 1 R1 + min 1 R2 := by
            gcongr; exact twoCopies_min_add (by positivity) hR1
        _ ≤ min 1 d + min 1 d' + min 1 R1 + min 1 R2 := by
            gcongr; exact twoCopies_min_add (norm_nonneg _) (norm_nonneg _)
    have h1 := twoCopies_min_sq (norm_nonneg _) hlam (twoCopies_dist_ge E δ γ w x y)
    have h2 := twoCopies_min_sq (norm_nonneg _) hlam (twoCopies_dist_ge E δ γ w' x y)
    have h3 := twoCopies_min_rpow hR1
    have h4 : min 1 R2 ≤ R2 := min_le_right _ _
    rw [hK, mul_add lam⁻¹]
    linarith
  refine max_le (by positivity) ?_
  calc (∑ x ∈ X, ∑ y ∈ Y, ‖scatMatrix (torusHam N w.1) (w.2 + γ) E 0 x y‖ ^ 2) -
        ∑ x ∈ X, ∑ y ∈ Y, ‖scatMatrix (torusHam N w'.1) (w'.2 + γ) E 0 x y‖ ^ 2 =
        ∑ x ∈ X, ∑ y ∈ Y, (‖scatMatrix (torusHam N w.1) (w.2 + γ) E 0 x y‖ ^ 2 -
          ‖scatMatrix (torusHam N w'.1) (w'.2 + γ) E 0 x y‖ ^ 2) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun x _ => (Finset.sum_sub_distrib _ _).symm
    _ ≤ ∑ x ∈ X, ∑ y ∈ Y, K := Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun y hy =>
        hent x hx y hy
    _ = ((X.card : ℝ) * Y.card) * K := by
        simp only [Finset.sum_const, nsmul_eq_mul]
        ring

end Pointwise

/-! ### Measurability, the setting and the constants -/

section Meas

/-- The determinant of a measurably varying matrix is measurable. -/
private theorem twoCopies_meas_det {α n : Type*} [MeasurableSpace α] [Fintype n]
    [DecidableEq n] {A : α → Matrix n n ℂ} (hA : ∀ i j, Measurable fun a => A a i j) :
    Measurable fun a => (A a).det := by
  simp_rw [Matrix.det_apply']
  exact Finset.measurable_sum _ fun σ _ =>
    (Finset.measurable_prod _ fun i _ => hA _ _).const_mul _

/-- The entries of the inverse of a measurably varying matrix are measurable. -/
private theorem twoCopies_meas_inv {α n : Type*} [MeasurableSpace α] [Fintype n]
    [DecidableEq n] {A : α → Matrix n n ℂ} (hA : ∀ i j, Measurable fun a => A a i j) (i j : n) :
    Measurable fun a => (A a)⁻¹ i j := by
  simp_rw [Matrix.inv_def, Matrix.smul_apply, Matrix.adjugate_apply, Ring.inverse_eq_inv',
    smul_eq_mul]
  refine (twoCopies_meas_det hA).inv.mul (twoCopies_meas_det fun k l => ?_)
  simp only [Matrix.updateRow_apply]
  by_cases h : k = j
  · simp only [h, ite_true]; exact measurable_const
  · simp only [h, ite_false]; exact hA _ _

/-- The entries of `Ĥ - E - iD - iξ` are measurable in (potential, strength). -/
private theorem twoCopies_meas_arg {L : ℕ} [NeZero L] (γ : Site L → ℝ) (E ξ : ℝ)
    (i j : Site L) :
    Measurable fun w : (Site L → ℝ) × (Site L → ℝ) =>
      scatArg (torusHam L w.1) (w.2 + γ) E ξ i j := by
  simp only [scatArg, torusHam, Matrix.sub_apply, Matrix.map_apply, Matrix.add_apply,
    Matrix.diagonal_apply, Matrix.smul_apply, Matrix.one_apply, Pi.add_apply]
  split_ifs <;> fun_prop

/-- The entries of `G_ξ` are measurable in the sample. -/
private theorem twoCopies_meas_res (γ : Site N → ℝ) (E ξ : ℝ) (x y : Site N) :
    Measurable fun w : Sample N => scatResolvent (torusHam N w.1) (w.2 + γ) E ξ x y :=
  twoCopies_meas_inv (twoCopies_meas_arg γ E ξ) x y

omit [NeZero N] in
/-- The strengths `a_z = w.2 z + γ z` are measurable in the sample. -/
private theorem twoCopies_meas_str (γ : Site N → ℝ) (z : Site N) :
    Measurable fun w : Sample N => (w.2 + γ) z := by
  simp only [Pi.add_apply]
  have h : Measurable fun w : Sample N => w.2 z := (measurable_pi_apply z).comp measurable_snd
  exact h.add_const (γ z)

/-- The entries of `S_ξ` are measurable in the sample. -/
private theorem twoCopies_meas_scat (γ : Site N → ℝ) (E ξ : ℝ) (x y : Site N) :
    Measurable fun w : Sample N => scatMatrix (torusHam N w.1) (w.2 + γ) E ξ x y := by
  simp only [twoCopies_scat_apply]
  have hs : ∀ z, Measurable fun w : Sample N => ((Real.sqrt ((w.2 + γ) z) : ℝ) : ℂ) := fun z =>
    Complex.measurable_ofReal.comp (twoCopies_meas_str γ z).sqrt
  exact measurable_const.add (measurable_const.mul
    (((hs x).mul (twoCopies_meas_res γ E ξ x y)).mul (hs y)))

/-- The squared distance `‖S_δ - S‖²_HS` is measurable in the sample. -/
private theorem twoCopies_meas_dist (E δ : ℝ) (γ : Site N → ℝ) :
    Measurable (twoCopies_dist E δ γ) := by
  unfold twoCopies_dist
  simp only [Matrix.sub_apply]
  exact Finset.measurable_sum _ fun x _ => Finset.measurable_sum _ fun y _ =>
    ((twoCopies_meas_scat γ E δ x y).sub (twoCopies_meas_scat γ E 0 x y)).norm.pow_const 2

/-- The resolvent mass at the cut ends is measurable in the sample. -/
private theorem twoCopies_meas_resp (E δ : ℝ) (γ : Site N → ℝ) (W J : Finset (Site N)) :
    Measurable (twoCopies_resp E δ γ W J) := by
  unfold twoCopies_resp
  exact Finset.measurable_sum _ fun y _ => Finset.measurable_sum _ fun k _ =>
    (twoCopies_meas_str γ k).mul ((twoCopies_meas_res γ E δ y k).norm.pow_const 2)

/-- The total resolvent mass is measurable in the sample. -/
private theorem twoCopies_meas_ward (E δ : ℝ) (γ : Site N → ℝ) :
    Measurable (twoCopies_ward E δ γ) := by
  unfold twoCopies_ward
  exact Finset.measurable_sum _ fun v _ => Finset.measurable_sum _ fun k _ =>
    (twoCopies_meas_str γ k).mul ((twoCopies_meas_res γ E δ k v).norm.pow_const 2)

/-- Under the exposed law with relative strengths `t ≥ 0` at every candidate and `σ ≥ 0`, all
strengths are nonnegative almost surely. -/
private theorem twoCopies_ae_str {L Lc P : ℕ} [NeZero L] (c₀ : Site L) (M σ : ℝ)
    (hσ0 : 0 ≤ σ) (μ : Measure (Bool × CellCoord Lc)) [SigmaFinite μ]
    (st : Site L → Measure (ℝ × ℝ)) [∀ z, IsProbabilityMeasure (st z)]
    (hst : ∀ z, ∀ᵐ p ∂st z, 0 ≤ p.1) :
    ∀ᵐ w ∂exposedLaw L Lc P c₀ M σ μ st, ∀ z, 0 ≤ w.2 z := by
  have : ∀ c, SigmaFinite (cellStateLaw μ (st c)) := fun c => by
    unfold cellStateLaw; infer_instance
  have hcell : ∀ c : Site L, ∀ᵐ cs ∂cellStateLaw μ (st c), 0 ≤ cs.2.1 := by
    intro c
    rw [cellStateLaw, ae_add_measure_iff]
    constructor
    · exact (Measure.quasiMeasurePreserving_snd (μ := μ.restrict {p | p.1 = true})
        (ν := st c)).ae (hst c)
    · refine (Measure.quasiMeasurePreserving_snd (μ := μ.restrict {p | p.1 = false})
        (ν := Measure.dirac ((0 : ℝ), (0 : ℝ)))).ae (p := fun q : ℝ × ℝ => 0 ≤ q.1) ?_
      rw [ae_dirac_eq]
      simp
  have hpi : ∀ᵐ c ∂(Measure.pi fun c : candSet L P c₀ => cellStateLaw μ (st c)),
      ∀ i, 0 ≤ (c i).2.1 :=
    Measure.ae_pi_le_pi (Filter.eventually_pi fun i : candSet L P c₀ => hcell i)
  have hprod := (Measure.quasiMeasurePreserving_fst (μ := Measure.pi fun c : candSet L P c₀ =>
    cellStateLaw μ (st c)) (ν := Measure.pi fun _ : Site L =>
      gaussianReal 0 (Real.toNNReal M⁻¹))).ae hpi
  have hS : MeasurableSet {w : (Site L → ℝ) × (Site L → ℝ) | ∀ z, 0 ≤ w.2 z} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun z =>
      measurableSet_le measurable_const ((measurable_pi_apply z).comp measurable_snd)
  rw [exposedLaw, ae_map_iff (exposedMap_measurable L Lc P c₀ σ).aemeasurable hS]
  filter_upwards [hprod] with x hx z
  simp only [exposedMap]
  split_ifs with h1 h2
  · exact mul_nonneg hσ0 (hx _)
  · exact le_rfl
  · exact le_rfl

end Meas

section Constants

/-- `10⁶ L_c ≤ M` for `M ≥ 40⁵`, `L_c = ⌈M^{1/5}⌉`. -/
private theorem twoCopies_big : ∃ M₀ : ℝ, ∀ M : ℝ, M₀ ≤ M → (10 : ℝ) ^ 6 * cellSide M ≤ M := by
  refine ⟨40 ^ 5, fun M hM => ?_⟩
  have hM0 : 0 < M := lt_of_lt_of_le (by norm_num) hM
  set a := M ^ (1 / 5 : ℝ) with ha
  have ha5 : a ^ 5 = M := by
    rw [ha, ← Real.rpow_natCast, ← Real.rpow_mul hM0.le]; norm_num
  have ha40 : 40 ≤ a := by
    have h1 : ((40 : ℝ) ^ 5) ^ (1 / 5 : ℝ) ≤ M ^ (1 / 5 : ℝ) :=
      Real.rpow_le_rpow (by norm_num) hM (by norm_num)
    have h2 : ((40 : ℝ) ^ 5) ^ (1 / 5 : ℝ) = 40 := by
      rw [show (1 / 5 : ℝ) = ((5 : ℕ) : ℝ)⁻¹ by norm_num]
      exact Real.pow_rpow_inv_natCast (by norm_num) (by norm_num)
    linarith
  have hLc : (cellSide M : ℝ) < a + 1 := Nat.ceil_lt_add_one (Real.rpow_nonneg hM0.le _)
  have h4 : (2560000 : ℝ) ≤ a ^ 4 := by
    have : (40 : ℝ) ^ 4 ≤ a ^ 4 := pow_le_pow_left₀ (by norm_num) ha40 4
    norm_num at this ⊢; linarith
  have h5 : a * 2560000 ≤ a * a ^ 4 := mul_le_mul_of_nonneg_left h4 (by linarith)
  have h6 : a ^ 5 = a * a ^ 4 := by ring
  have h7 : (10 : ℝ) ^ 6 * cellSide M ≤ a ^ 5 := by nlinarith
  linarith

/-- The setting of §46 at `M ≥ 2` with `9 log M ≤ K`: `T ≥ 0`, `0 ≤ τ < 1`, `P_* ∣ N`,
`L_c ≥ 1` and `n ≥ 1`. -/
private theorem twoCopies_setting {κ C₀ C c M Y CT CN τ T : ℝ} {cc : CellChoice (cellSide M)}
    {n N : ℕ} [NeZero N] (hM : 2 ≤ M) (hCT : 1 ≤ CT)
    (hS : CompSetting κ C₀ C c M Y CT CN τ T cc n N)
    (hK9 : 9 * Real.log M ≤ trialMass M / Y) :
    0 ≤ T ∧ 0 ≤ τ ∧ τ < 1 ∧ candPeriod M ∣ N ∧ 1 ≤ cellSide M ∧ 1 ≤ n := by
  obtain ⟨-, hn, -, hN, hT, hτ⟩ := hS
  have hM0 : 0 < M := by linarith
  have hlogM : 0 < Real.log M := Real.log_pos (by linarith)
  have hKpos : 0 < trialMass M / Y := by linarith
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne N)
  refine ⟨by rw [hT]; exact mul_nonneg (by linarith) hKpos.le,
    by rw [hτ]; exact (Real.exp_pos _).le,
    ?_, by rw [hN]; unfold refSide; exact dvd_mul_right _ _,
    Nat.ceil_pos.2 (Real.rpow_pos_of_pos hM0 _), hn⟩
  rw [hτ, Real.exp_lt_one_iff, neg_lt_zero]
  unfold passTime
  rw [← hN]
  have h1 : 0 ≤ Real.log (10 * (N : ℝ) ^ 2) := Real.log_nonneg (by nlinarith)
  have h2 : 0 < CT * (trialMass M / Y) := mul_pos (by linarith) hKpos
  positivity

/-- `M ≤ h` when `M ≥ 1`, `M⁴ ≤ N` and `N^{1/3} ≤ h`. -/
private theorem twoCopies_h_ge {M h : ℝ} {N : ℕ} (hM : 1 ≤ M) (hM4N : M ^ 4 ≤ (N : ℝ))
    (hh : (N : ℝ) ^ (1 / 3 : ℝ) ≤ h) : M ≤ h := by
  have hM0 : 0 ≤ M := by linarith
  have h3 : M ^ 3 ≤ (N : ℝ) := le_trans (pow_le_pow_right₀ hM (by norm_num)) hM4N
  have h1 : (M ^ 3) ^ (1 / 3 : ℝ) ≤ (N : ℝ) ^ (1 / 3 : ℝ) :=
    Real.rpow_le_rpow (by positivity) h3 (by norm_num)
  have h2 : (M ^ 3) ^ (1 / 3 : ℝ) = M := by
    rw [show (1 / 3 : ℝ) = ((3 : ℕ) : ℝ)⁻¹ by norm_num]
    exact Real.pow_rpow_inv_natCast hM0 (by norm_num)
  linarith

end Constants

/-! ### The expectations -/

section Expect

omit [NeZero N] in
/-- An a.e. bound `F ≤ a + b A + b B + c C + e D` integrates to
`E F ≤ a + b E A + b E B + c E C + e E D` under a probability law. -/
private theorem twoCopies_est5 {Ω : Type*} [MeasurableSpace Ω] (Q : Measure Ω)
    [IsProbabilityMeasure Q] {F A B C D : Ω → ℝ} (hA : Measurable A) (hB : Measurable B)
    (hC : Measurable C) (hD : Measurable D) {a b c e x y u v : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (he : 0 ≤ e) (hx : 0 ≤ x) (hy : 0 ≤ y) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hF : ∀ᵐ ω ∂Q, F ω ≤ a + b * A ω + b * B ω + c * C ω + e * D ω)
    (hAx : ∫⁻ ω, ENNReal.ofReal (A ω) ∂Q ≤ ENNReal.ofReal x)
    (hBy : ∫⁻ ω, ENNReal.ofReal (B ω) ∂Q ≤ ENNReal.ofReal y)
    (hCu : ∫⁻ ω, ENNReal.ofReal (C ω) ∂Q ≤ ENNReal.ofReal u)
    (hDv : ∫⁻ ω, ENNReal.ofReal (D ω) ∂Q ≤ ENNReal.ofReal v) :
    ∫⁻ ω, ENNReal.ofReal (F ω) ∂Q ≤ ENNReal.ofReal (a + b * x + b * y + c * u + e * v) := by
  calc ∫⁻ ω, ENNReal.ofReal (F ω) ∂Q ≤ ∫⁻ ω, (ENNReal.ofReal a +
        ENNReal.ofReal b * ENNReal.ofReal (A ω) + ENNReal.ofReal b * ENNReal.ofReal (B ω) +
        ENNReal.ofReal c * ENNReal.ofReal (C ω) + ENNReal.ofReal e * ENNReal.ofReal (D ω)) ∂Q := by
        refine lintegral_mono_ae (hF.mono fun ω h => (ENNReal.ofReal_le_ofReal h).trans ?_)
        rw [← ENNReal.ofReal_mul hb, ← ENNReal.ofReal_mul hb, ← ENNReal.ofReal_mul hc,
          ← ENNReal.ofReal_mul he]
        refine ENNReal.ofReal_add_le.trans (add_le_add_left ?_ _)
        refine ENNReal.ofReal_add_le.trans (add_le_add_left ?_ _)
        refine ENNReal.ofReal_add_le.trans (add_le_add_left ?_ _)
        exact ENNReal.ofReal_add_le
    _ = ENNReal.ofReal a + ENNReal.ofReal b * ∫⁻ ω, ENNReal.ofReal (A ω) ∂Q +
        ENNReal.ofReal b * ∫⁻ ω, ENNReal.ofReal (B ω) ∂Q +
        ENNReal.ofReal c * ∫⁻ ω, ENNReal.ofReal (C ω) ∂Q +
        ENNReal.ofReal e * ∫⁻ ω, ENNReal.ofReal (D ω) ∂Q := by
        rw [lintegral_add_right _ (hD.ennreal_ofReal.const_mul _),
          lintegral_add_right _ (hC.ennreal_ofReal.const_mul _),
          lintegral_add_right _ (hB.ennreal_ofReal.const_mul _),
          lintegral_add_right _ (hA.ennreal_ofReal.const_mul _), lintegral_const, measure_univ,
          mul_one, lintegral_const_mul _ hA.ennreal_ofReal, lintegral_const_mul _ hB.ennreal_ofReal,
          lintegral_const_mul _ hC.ennreal_ofReal, lintegral_const_mul _ hD.ennreal_ofReal]
    _ ≤ ENNReal.ofReal a + ENNReal.ofReal b * ENNReal.ofReal x +
        ENNReal.ofReal b * ENNReal.ofReal y + ENNReal.ofReal c * ENNReal.ofReal u +
        ENNReal.ofReal e * ENNReal.ofReal v := by gcongr
    _ = ENNReal.ofReal (a + b * x + b * y + c * u + e * v) := by
        rw [ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_mul hb, ENNReal.ofReal_mul hb, ENNReal.ofReal_mul hc,
          ENNReal.ofReal_mul he]

/-- `E Σ_v Σ_k a_k |(G_δ)_{kv}|² ≤ N² B` when `E Im (G_δ)_{vv} ≤ B` for every `v`
(§46.1.3 [step:KC4]). -/
private theorem twoCopies_ward_mean (μ : Measure (Sample N)) {γ : Site N → ℝ}
    (hae : ∀ᵐ w ∂μ, ∀ z, 0 ≤ (w.2 + γ) z) (E : ℝ) {δ B : ℝ} (hδ : 0 < δ)
    (him : ∀ v, ∫⁻ w, ENNReal.ofReal
      ((scatResolvent (torusHam N w.1) (w.2 + γ) E δ v v).im) ∂μ ≤ ENNReal.ofReal B) :
    ∫⁻ w, ENNReal.ofReal (twoCopies_ward E δ γ w) ∂μ ≤ ENNReal.ofReal ((N : ℝ) ^ 2 * B) := by
  calc ∫⁻ w, ENNReal.ofReal (twoCopies_ward E δ γ w) ∂μ ≤ ∫⁻ w, ∑ v, ENNReal.ofReal
        ((scatResolvent (torusHam N w.1) (w.2 + γ) E δ v v).im) ∂μ := by
        refine lintegral_mono_ae (hae.mono fun w hw => ?_)
        have hle : ∀ v, ∑ k, (w.2 + γ) k *
            ‖scatResolvent (torusHam N w.1) (w.2 + γ) E δ k v‖ ^ 2 ≤
            (scatResolvent (torusHam N w.1) (w.2 + γ) E δ v v).im := fun v =>
          twoCopies_ward_le w.1 (w.2 + γ) hw E hδ v
        have h0 : ∀ v, 0 ≤ (scatResolvent (torusHam N w.1) (w.2 + γ) E δ v v).im := fun v =>
          le_trans (Finset.sum_nonneg fun k _ => mul_nonneg (hw k) (sq_nonneg _)) (hle v)
        rw [← ENNReal.ofReal_sum_of_nonneg fun v _ => h0 v]
        exact ENNReal.ofReal_le_ofReal (Finset.sum_le_sum fun v _ => hle v)
    _ = ∑ v, ∫⁻ w, ENNReal.ofReal
        ((scatResolvent (torusHam N w.1) (w.2 + γ) E δ v v).im) ∂μ :=
        lintegral_finsetSum' _ fun v _ =>
          (Complex.measurable_im.comp (twoCopies_meas_res γ E δ v v)).ennreal_ofReal.aemeasurable
    _ ≤ ∑ _v : Site N, ENNReal.ofReal B := Finset.sum_le_sum fun v _ => him v
    _ = ENNReal.ofReal ((N : ℝ) ^ 2 * B) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ENNReal.ofReal_mul (by positivity)]
        congr 1
        rw [show ((N : ℝ) ^ 2) = ((Fintype.card (Site N) : ℕ) : ℝ) by
          simp [Fintype.card_prod, ZMod.card]; ring, ENNReal.ofReal_natCast]

/-- The two terms of (46.8) [ph:copies] for copies `w' = f_in(ω)`, `ŵ = f_out(ω)` of law `μ`
that agree with `ω.1` on `χ₁ ⊇ X` and on `χ₂ ∋ j`, given the mean bounds on
`‖S_δ - S‖²_HS`, `Σ a |G_δ|²` and the resolvent masses at the cut ends (§46.1.3
[step:KC4]). -/
private theorem twoCopies_bound (μ : Measure (Sample N)) [IsProbabilityMeasure μ]
    {fin fout : Sample N × Sample N × Sample N → Sample N} (hfin : Measurable fin)
    (hfout : Measurable fout) (hlin : (μ.prod (μ.prod μ)).map fin = μ)
    (hlout : (μ.prod (μ.prod μ)).map fout = μ) {γ : Site N → ℝ}
    (hae : ∀ᵐ w ∂μ, ∀ z, 0 ≤ (w.2 + γ) z) (E : ℝ) {δ lam Λ : ℝ} (hδ : 0 < δ) (hlam : 0 < lam)
    (hΛ : 0 < Λ) (χ₁ χ₂ : Site N → Prop) (W₁ W₂ X Y : Finset (Site N)) (j : Site N)
    (hag₁ : ∀ ω z, χ₁ z → ω.1.1 z = (fin ω).1 z ∧ ω.1.2 z = (fin ω).2 z)
    (hag₂ : ∀ ω z, χ₂ z → ω.1.1 z = (fout ω).1 z ∧ ω.1.2 z = (fout ω).2 z)
    (hW₁ : ∀ u v, (v = u + (1, 0) ∨ v = u - (1, 0) ∨ v = u + (0, 1) ∨ v = u - (0, 1)) →
      (χ₁ u ↔ ¬ χ₁ v) → u ∈ W₁ ∧ v ∈ W₁)
    (hW₂ : ∀ u v, (v = u + (1, 0) ∨ v = u - (1, 0) ∨ v = u + (0, 1) ∨ v = u - (0, 1)) →
      (χ₂ u ↔ ¬ χ₂ v) → u ∈ W₂ ∧ v ∈ W₂)
    (hX : ∀ x ∈ X, χ₁ x) (hXY : ∀ x ∈ X, ∀ y ∈ Y, x ≠ y) (hj : χ₂ j)
    {Dd Dw r : ℝ} (hDd : 0 ≤ Dd) (hDw : 0 ≤ Dw) (hr : 0 ≤ r)
    (hdist : ∫⁻ w, ENNReal.ofReal (twoCopies_dist E δ γ w) ∂μ ≤ ENNReal.ofReal Dd)
    (hward : ∫⁻ w, ENNReal.ofReal (twoCopies_ward E δ γ w) ∂μ ≤ ENNReal.ofReal Dw)
    (hr₁ : ∫⁻ w, ENNReal.ofReal (twoCopies_resp E δ γ W₁ X w ^ (1 / 4 : ℝ)) ∂μ ≤
      ENNReal.ofReal r)
    (hr₂ : ∫⁻ w, ENNReal.ofReal (twoCopies_resp E δ γ W₂ {j} w ^ (1 / 4 : ℝ)) ∂μ ≤
      ENNReal.ofReal r) :
    ∫⁻ ω, ENNReal.ofReal ‖scatMatrix (torusHam N ω.1.1) (ω.1.2 + γ) E 0 j j -
        scatMatrix (torusHam N (fout ω).1) ((fout ω).2 + γ) E 0 j j‖ ∂(μ.prod (μ.prod μ)) +
      ∫⁻ ω, ENNReal.ofReal (max 0
        ((∑ x ∈ X, ∑ y ∈ Y, ‖scatMatrix (torusHam N ω.1.1) (ω.1.2 + γ) E 0 x y‖ ^ 2) -
          ∑ x ∈ X, ∑ y ∈ Y, ‖scatMatrix (torusHam N (fin ω).1) ((fin ω).2 + γ) E 0 x y‖ ^ 2))
        ∂(μ.prod (μ.prod μ)) ≤
    ENNReal.ofReal ((4 * lam + 2 * lam⁻¹ * Dd + 2 * lam⁻¹ * Dd +
        2 * (4 * (W₂.card : ℝ) ^ 2) ^ (1 / 4 : ℝ) * r +
        2 * (4 * (W₂.card : ℝ) ^ 2) ^ (1 / 4 : ℝ) * r) +
      ((X.card : ℝ) * Y.card * (4 * lam) +
        (X.card : ℝ) * Y.card * (2 * lam⁻¹) * Dd + (X.card : ℝ) * Y.card * (2 * lam⁻¹) * Dd +
        (X.card : ℝ) * Y.card * (2 * (4 * (W₁.card : ℝ) ^ 2 * Λ) ^ (1 / 4 : ℝ)) * r +
        (X.card : ℝ) * Y.card * (2 * (4 * (W₁.card : ℝ) ^ 2) / Λ) * Dw)) := by
  set Q := μ.prod (μ.prod μ) with hQ
  have hlfst : Q.map Prod.fst = μ := by rw [hQ, Measure.map_fst_prod, measure_univ, one_smul]
  have hae_g : ∀ {g : Sample N × Sample N × Sample N → Sample N}, Measurable g → Q.map g = μ →
      ∀ᵐ ω ∂Q, ∀ z, 0 ≤ ((g ω).2 + γ) z := fun hg hl =>
    ae_of_ae_map hg.aemeasurable (by rw [hl]; exact hae)
  have tr : ∀ {g : Sample N × Sample N × Sample N → Sample N}, Measurable g → Q.map g = μ →
      ∀ {F : Sample N → ℝ}, Measurable F →
      ∫⁻ ω, ENNReal.ofReal (F (g ω)) ∂Q = ∫⁻ w, ENNReal.ofReal (F w) ∂μ := by
    intro g hg hl F hF
    rw [← lintegral_map hF.ennreal_ofReal hg, hl]
  have h1 := hae_g measurable_fst hlfst
  have h2 := hae_g hfin hlin
  have h3 := hae_g hfout hlout
  have mD := twoCopies_meas_dist E δ γ
  have mR1 := (twoCopies_meas_resp E δ γ W₁ X).pow_const (1 / 4 : ℝ)
  have mR2 := (twoCopies_meas_resp E δ γ W₂ {j}).pow_const (1 / 4 : ℝ)
  have mW := twoCopies_meas_ward E δ γ
  have hc2 : 0 ≤ (4 * (W₂.card : ℝ) ^ 2) ^ (1 / 4 : ℝ) := Real.rpow_nonneg (by positivity) _
  have hc1 : 0 ≤ (4 * (W₁.card : ℝ) ^ 2 * Λ) ^ (1 / 4 : ℝ) := Real.rpow_nonneg (by positivity) _
  rw [ENNReal.ofReal_add (by positivity) (by positivity)]
  refine add_le_add ?_ ?_
  · refine twoCopies_est5 Q (mD.comp measurable_fst) (mD.comp hfout) (mR2.comp hfout)
      (mR2.comp measurable_fst) (by positivity) (by positivity) (by positivity) (by positivity)
      hDd hDd hr hr ?_ ((tr measurable_fst hlfst mD).le.trans hdist)
      ((tr hfout hlout mD).le.trans hdist) ((tr hfout hlout mR2).le.trans hr₂)
      ((tr measurable_fst hlfst mR2).le.trans hr₂)
    filter_upwards [h1, h3] with ω hw hw'
    have hb := twoCopies_jfinal hw hw' E hδ hlam χ₂ W₂ (hag₂ ω) hW₂ hj
    refine hb.trans (le_of_eq ?_)
    simp only [Function.comp_apply]
    rw [Real.mul_rpow (by positivity) (twoCopies_resp_nonneg hw' _ _),
      Real.mul_rpow (by positivity) (twoCopies_resp_nonneg hw _ _)]
    ring
  · refine twoCopies_est5 Q (mD.comp measurable_fst) (mD.comp hfin) (mR1.comp hfin)
      (mW.comp measurable_fst) (by positivity) (by positivity) (by positivity) (by positivity)
      hDd hDd hr hDw ?_ ((tr measurable_fst hlfst mD).le.trans hdist)
      ((tr hfin hlin mD).le.trans hdist) ((tr hfin hlin mR1).le.trans hr₁)
      ((tr measurable_fst hlfst mW).le.trans hward)
    filter_upwards [h1, h2] with ω hw hw'
    have hb := twoCopies_xfinal hw hw' E hδ hlam hΛ χ₁ W₁ X Y (hag₁ ω) hW₁ hX hXY
    refine hb.trans (le_of_eq ?_)
    simp only [Function.comp_apply]
    rw [Real.mul_rpow (by positivity) (twoCopies_resp_nonneg hw' _ _)]
    field_simp
    ring

omit [NeZero N] in
/-- The numerical closing of (46.8) [ph:copies]: with `t = N^{-5·10⁴}`, `λ = t⁸`, `Λ = t^{-20}`,
`δ = t^{20}`, `N^{-2·10⁶} = t^{40}`, `√M ≤ N` and all index sets of size at most `N²`, the
bound is at most `t² = N^{-10⁵}`. -/
private theorem twoCopies_num {X t s w₁ w₂ kx ky : ℝ} (hX : 1 ≤ X) (ht0 : 0 < t)
    (ht4 : t ≤ 1 / 4) (hXt : X ^ 12 * t ≤ 1) (hs0 : 0 ≤ s) (hs : s ≤ X) (hw₁0 : 0 ≤ w₁)
    (hw₁ : w₁ ≤ X ^ 2) (hw₂0 : 0 ≤ w₂) (hw₂ : w₂ ≤ X ^ 2) (hkx0 : 0 ≤ kx) (hkx : kx ≤ X ^ 2)
    (hky0 : 0 ≤ ky) (hky : ky ≤ X ^ 2) :
    (4 * t ^ 8 + 2 * (t ^ 8)⁻¹ * (12 * s * X ^ 2 * t ^ 20) +
        2 * (t ^ 8)⁻¹ * (12 * s * X ^ 2 * t ^ 20) +
        2 * (4 * w₂ ^ 2) ^ (1 / 4 : ℝ) * t ^ 40 + 2 * (4 * w₂ ^ 2) ^ (1 / 4 : ℝ) * t ^ 40) +
      (kx * ky * (4 * t ^ 8) + kx * ky * (2 * (t ^ 8)⁻¹) * (12 * s * X ^ 2 * t ^ 20) +
        kx * ky * (2 * (t ^ 8)⁻¹) * (12 * s * X ^ 2 * t ^ 20) +
        kx * ky * (2 * (4 * w₁ ^ 2 * (t ^ 20)⁻¹) ^ (1 / 4 : ℝ)) * t ^ 40 +
        kx * ky * (2 * (4 * w₁ ^ 2) / (t ^ 20)⁻¹) * (X ^ 2 * (3 * s))) ≤ t ^ 2 := by
  have hX0 : 0 ≤ X := by linarith
  have ht1 : t ≤ 1 := by linarith
  have hq : ∀ x : ℝ, 0 ≤ x → x ≤ 16 * X ^ 4 → x ^ (1 / 4 : ℝ) ≤ 2 * X := by
    intro x hx0 hx
    have e : ((2 * X) ^ 4) ^ (1 / 4 : ℝ) = 2 * X := by
      rw [show (1 / 4 : ℝ) = ((4 : ℕ) : ℝ)⁻¹ by norm_num]
      exact Real.pow_rpow_inv_natCast (by positivity) (by norm_num)
    rw [← e]
    exact Real.rpow_le_rpow hx0 (by nlinarith) (by norm_num)
  have hw2' : w₂ ^ 2 ≤ X ^ 4 := by nlinarith
  have hw1' : w₁ ^ 2 ≤ X ^ 4 := by nlinarith
  have c2 : (4 * w₂ ^ 2) ^ (1 / 4 : ℝ) ≤ 2 * X := hq _ (by positivity) (by nlinarith)
  have c1 : (4 * w₁ ^ 2 * (t ^ 20)⁻¹) ^ (1 / 4 : ℝ) ≤ 2 * X * (t ^ 5)⁻¹ := by
    have e : (4 * w₁ ^ 2 * (t ^ 20)⁻¹) ^ (1 / 4 : ℝ) =
        (4 * w₁ ^ 2) ^ (1 / 4 : ℝ) * ((t ^ 5) ^ 4)⁻¹ ^ (1 / 4 : ℝ) := by
      rw [← pow_mul, Real.mul_rpow (by positivity) (by positivity)]
    have e2 : ((t ^ 5) ^ 4)⁻¹ ^ (1 / 4 : ℝ) = (t ^ 5)⁻¹ := by
      rw [← inv_pow, show (1 / 4 : ℝ) = ((4 : ℕ) : ℝ)⁻¹ by norm_num]
      exact Real.pow_rpow_inv_natCast (by positivity) (by norm_num)
    rw [e, e2]
    exact mul_le_mul_of_nonneg_right (hq _ (by positivity) (by nlinarith)) (by positivity)
  set c₂ := (4 * w₂ ^ 2) ^ (1 / 4 : ℝ) with hc₂
  set c₁ := (4 * w₁ ^ 2 * (t ^ 20)⁻¹) ^ (1 / 4 : ℝ) with hc₁
  have hc₂0 : 0 ≤ c₂ := Real.rpow_nonneg (by positivity) _
  have hc₁0 : 0 ≤ c₁ := Real.rpow_nonneg (by positivity) _
  set K := kx * ky with hK
  have hK0 : 0 ≤ K := mul_nonneg hkx0 hky0
  have hK4 : K ≤ X ^ 4 := by
    calc K ≤ X ^ 2 * X ^ 2 := mul_le_mul hkx hky hky0 (by positivity)
      _ = X ^ 4 := by ring
  have mono : ∀ k m : ℕ, k ≤ 12 → 8 ≤ m → X ^ k * t ^ m ≤ t ^ 7 := by
    intro k m hk hm
    have h1 : X ^ k * t ≤ 1 := le_trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ hX hk) ht0.le) hXt
    have h2 : t ^ (m - 1) ≤ t ^ 7 := pow_le_pow_of_le_one ht0.le ht1 (by omega)
    calc X ^ k * t ^ m = (X ^ k * t) * t ^ (m - 1) := by
          rw [mul_assoc, ← pow_succ']; congr 2; omega
      _ ≤ 1 * t ^ 7 := mul_le_mul h1 h2 (by positivity) zero_le_one
      _ = t ^ 7 := one_mul _
  have i1 : 2 * (t ^ 8)⁻¹ * (12 * s * X ^ 2 * t ^ 20) ≤ 24 * t ^ 7 := by
    have e : 2 * (t ^ 8)⁻¹ * (12 * s * X ^ 2 * t ^ 20) = 24 * (s * X ^ 2 * t ^ 12) := by
      field_simp; ring
    have b : s * X ^ 2 * t ^ 12 ≤ X ^ 3 * t ^ 12 := by
      calc s * X ^ 2 * t ^ 12 ≤ X * X ^ 2 * t ^ 12 := by gcongr
        _ = X ^ 3 * t ^ 12 := by ring
    have := mono 3 12 (by norm_num) (by norm_num)
    rw [e]; linarith
  have i2 : 2 * c₂ * t ^ 40 ≤ 4 * t ^ 7 := by
    have b : c₂ * t ^ 40 ≤ 2 * X * t ^ 40 := mul_le_mul_of_nonneg_right c2 (by positivity)
    have := mono 1 40 (by norm_num) (by norm_num)
    rw [pow_one] at this
    linarith
  have i3 : K * (4 * t ^ 8) ≤ 4 * t ^ 7 := by
    have b : K * t ^ 8 ≤ X ^ 4 * t ^ 8 := mul_le_mul_of_nonneg_right hK4 (by positivity)
    have := mono 4 8 (by norm_num) (by norm_num)
    nlinarith
  have i4 : K * (2 * (t ^ 8)⁻¹) * (12 * s * X ^ 2 * t ^ 20) ≤ 24 * t ^ 7 := by
    have e : K * (2 * (t ^ 8)⁻¹) * (12 * s * X ^ 2 * t ^ 20) = 24 * (K * s * X ^ 2 * t ^ 12) := by
      field_simp; ring
    have b : K * s * X ^ 2 * t ^ 12 ≤ X ^ 7 * t ^ 12 := by
      calc K * s * X ^ 2 * t ^ 12 ≤ X ^ 4 * X * X ^ 2 * t ^ 12 := by gcongr
        _ = X ^ 7 * t ^ 12 := by ring
    have := mono 7 12 (by norm_num) (by norm_num)
    rw [e]; linarith
  have i5 : K * (2 * c₁) * t ^ 40 ≤ 4 * t ^ 7 := by
    have e : 2 * X * (t ^ 5)⁻¹ * t ^ 40 = 2 * (X * t ^ 35) := by field_simp
    have b : K * (2 * c₁) * t ^ 40 ≤ X ^ 4 * (2 * (2 * X * (t ^ 5)⁻¹)) * t ^ 40 := by gcongr
    have e2 : X ^ 4 * (2 * (2 * X * (t ^ 5)⁻¹)) * t ^ 40 = 4 * (X ^ 5 * t ^ 35) := by
      field_simp; ring
    have := mono 5 35 (by norm_num) (by norm_num)
    linarith
  have i6 : K * (2 * (4 * w₁ ^ 2) / (t ^ 20)⁻¹) * (X ^ 2 * (3 * s)) ≤ 24 * t ^ 7 := by
    have e : K * (2 * (4 * w₁ ^ 2) / (t ^ 20)⁻¹) * (X ^ 2 * (3 * s)) =
        24 * (K * w₁ ^ 2 * X ^ 2 * s * t ^ 20) := by field_simp; ring
    have b : K * w₁ ^ 2 * X ^ 2 * s * t ^ 20 ≤ X ^ 4 * X ^ 4 * X ^ 2 * X * t ^ 20 := by gcongr
    have e2 : X ^ 4 * X ^ 4 * X ^ 2 * X * t ^ 20 = X ^ 11 * t ^ 20 := by ring
    have := mono 11 20 (by norm_num) (by norm_num)
    rw [e]; linarith
  have i0 : 4 * t ^ 8 ≤ 4 * t ^ 7 := by
    have := pow_le_pow_of_le_one ht0.le ht1 (show 7 ≤ 8 by norm_num); linarith
  have hfin : 140 * t ^ 7 ≤ t ^ 2 := by
    have h5 : t ^ 5 ≤ (1 / 4) ^ 5 := pow_le_pow_left₀ ht0.le ht4 5
    have e : t ^ 7 = t ^ 2 * t ^ 5 := by ring
    rw [e]
    have : 0 ≤ t ^ 2 := by positivity
    nlinarith
  linarith

/-- Both ends of a bond on which `χ` changes lie in the cut ends `W_c = cutEnds lev t`, when
`χ` changes exactly where the cutoff `1{lev < t}` does (§46.1.2 [step:KC3]). -/
private theorem twoCopies_cutEnds_mem (lev : Site N → ℝ) (t : ℝ) (χ : Site N → Prop)
    (hχ : ∀ u v, (χ u ↔ ¬ χ v) → (lev u < t ↔ ¬ lev v < t)) (u v : Site N)
    (huv : v = u + (1, 0) ∨ v = u - (1, 0) ∨ v = u + (0, 1) ∨ v = u - (0, 1))
    (hc : χ u ↔ ¬ χ v) : u ∈ cutEnds lev t ∧ v ∈ cutEnds lev t := by
  have h := hχ u v hc
  simp only [cutEnds, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨⟨v, ?_, by tauto⟩, ⟨u, ?_, h⟩⟩
  · rcases huv with h1 | h1 | h1 | h1 <;> simp [h1]
  · rcases huv with h1 | h1 | h1 | h1 <;> subst h1 <;> simp

end Expect

/-- The inner and outer copies of `S⁺` have the law of `S⁺` and are independent; (46.8):
`E |w - ŵ| + E (𝒰² - 𝒰'²)₊ ≤ N^{-1000B}`. -/
theorem two_copies {χ : ℝ → ℝ} {κ C₀ C c D₁ Db C₀' C₁' : ℝ} {L₁ : ℕ}
    (hK : CompConsts χ κ C₀ C c D₁ Db C₀' C₁' L₁) :
    ∃ D₂₀ : ℝ, ∀ D₂ : ℝ, D₂₀ ≤ D₂ → ∀ CT CN cκ Cκ : ℝ, 1 ≤ CT → 100 * (4 + CT) ≤ CN →
      0 < cκ → 0 < Cκ → ∃ M₀ : ℝ, ∀ M : ℝ, M₀ ≤ M → ∀ Y : ℝ, cκ ≤ Y →
      Y ≤ Cκ * Real.log M → ∀ (cc : CellChoice (cellSide M))
      [IsProbabilityMeasure (stdCellLaw χ M D₁ D₂ Db cc)] (τ T : ℝ) (n N : ℕ) [NeZero N],
      CompSetting κ C₀ C c M Y CT CN τ T cc n N → ∀ c₀ i j : Site N,
      probeFree (cellSide M) (candPeriod M) c₀ i j →
      ∀ h : ℝ, (N : ℝ) ^ (1 / 3 : ℝ) ≤ h → h ≤ N / 10 ^ 4 → 10 * h ≤ torusDist i j →
      ∀ P' ⊆ candSet N (candPeriod M) c₀ ∩ maxBall i h,
        let μ := maskLaw χ M D₁ D₂ Db cc N c₀ τ T n (P' ∪ annulus (candPeriod M) c₀ i h)
        let S := probedScat N cc.E ((N : ℝ) ^ (-(2 : ℝ))) i j
        let U2 := fun w : Sample N => ∑ x ∈ insert i P',
          ∑ y ∈ insert j (annulus (candPeriod M) c₀ i h), ‖S w x y‖ ^ 2
        (μ.prod (μ.prod μ)).map (innerCopy (cellSide M) (candPeriod M) c₀ i h) = μ ∧
        (μ.prod (μ.prod μ)).map (outerCopy (cellSide M) (candPeriod M) c₀ i h) = μ ∧
        IndepFun (innerCopy (cellSide M) (candPeriod M) c₀ i h)
          (outerCopy (cellSide M) (candPeriod M) c₀ i h) (μ.prod (μ.prod μ)) ∧
        ∫⁻ ω, ENNReal.ofReal (‖S ω.1 j j -
            S (outerCopy (cellSide M) (candPeriod M) c₀ i h ω) j j‖) ∂(μ.prod (μ.prod μ)) +
          ∫⁻ ω, ENNReal.ofReal (max 0 (U2 ω.1 -
            U2 (innerCopy (cellSide M) (candPeriod M) c₀ i h ω))) ∂(μ.prod (μ.prod μ)) ≤
          ENNReal.ofReal ((N : ℝ) ^ (-(100000 : ℝ))) := by
  obtain ⟨D₂c, hcr⟩ := cut_response hK
  obtain ⟨hχ, hκ, hC₀, hC, hc, hD₁, hDb, -, -, -⟩ := hK
  refine ⟨max D₂c (2 * C₀ + 5), fun D₂ hD₂ CT CN cκ Cκ hCT hCN hcκ hCκ => ?_⟩
  have hD2a : D₂c ≤ D₂ := le_trans (le_max_left _ _) hD₂
  have hD2c : 2 * C₀ + 5 ≤ D₂ := le_trans (le_max_right _ _) hD₂
  obtain ⟨M₁, hM₁⟩ := hcr D₂ hD2a CT CN cκ Cκ hCT hCN hcκ hCκ
  obtain ⟨M₂, havg⟩ := exposed_average hχ κ C₀ C c D₁ D₂ Db hκ hC₀ hC hc hD₁ hD2c hDb
  obtain ⟨M₃, hcs⟩ := Filter.eventually_atTop.1 (comparison_scales_eventually hcκ hCκ hCT hCN)
  obtain ⟨M₄, hbig⟩ := twoCopies_big
  refine ⟨max (max M₁ M₂) (max M₃ (max M₄ 2)), fun M hM Y hY1 hY2 cc _ τ T n N _ hS c₀ i j
    hfree h hh1 hh2 hij P' hP' => ?_⟩
  obtain ⟨⟨hM1, hM2⟩, hM3, hM4, hM5⟩ := by simpa only [max_le_iff] using hM
  obtain ⟨-, -, -, -, hM4N, h26, -, hK9, -⟩ := hcs M hM3 Y hY1 hY2
  obtain ⟨hT0, hτ0, hτ1, hPL, hLc, hn⟩ := twoCopies_setting hM5 hCT hS hK9
  have hS' := hS
  obtain ⟨hadm, -, -, hN, -, -⟩ := hS'
  rw [← hN] at hM4N h26
  have hM0 : 0 < M := by linarith
  have hM1' : 1 ≤ M := by linarith
  have hN0 : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hN1 : (1 : ℝ) ≤ N := by linarith
  have hhL : (10 : ℝ) ^ 6 * cellSide M ≤ h :=
    (hbig M hM4).trans (twoCopies_h_ge hM1' hM4N hh1)
  have hL1 : (1 : ℝ) ≤ cellSide M := by exact_mod_cast hLc
  have hσ0 : 0 < markProb M := Real.exp_pos _
  have hh0 : 0 < h := by linarith
  -- the statuses and the law of the mask
  have hstp : ∀ z, IsProbabilityMeasure
      (maskStatus χ M τ T n (P' ∪ annulus (candPeriod M) c₀ i h) z) := fun z =>
    (stageStatus_prob hχ hM0 hτ0 hτ1 hn hT0 _ ∅ le_rfl z).1
  have hst0 : ∀ z, ∀ᵐ p ∂maskStatus χ M τ T n (P' ∪ annulus (candPeriod M) c₀ i h) z,
      0 ≤ p.1 := fun z =>
    (stageStatus_prob hχ hM0 hτ0 hτ1 hn hT0 _ ∅ le_rfl z).2
  have := hstp
  have hstd : SigmaFinite (stdCellLaw χ M D₁ D₂ Db cc) := inferInstance
  intro μ S U2
  have hμ : μ = exposedLaw N (cellSide M) (candPeriod M) c₀ M (markProb M)
      (stdCellLaw χ M D₁ D₂ Db cc) (maskStatus χ M τ T n (P' ∪ annulus (candPeriod M) c₀ i h)) :=
    rfl
  have hprob : IsProbabilityMeasure μ := by
    rw [hμ]; exact exposedLaw_isProbability _ _ _ _ _ _ _ _ hstp
  have hae0 : ∀ᵐ w ∂μ, ∀ z, 0 ≤ w.2 z := by
    rw [hμ]; exact twoCopies_ae_str c₀ M (markProb M) hσ0.le _ _ hst0
  have hγ0 : ∀ z, 0 ≤ probeVec i j ((N : ℝ) ^ (-(2 : ℝ))) z := fun z => by
    simp only [probeVec]
    split_ifs
    · exact (Real.rpow_pos_of_pos hN0 _).le
    · exact le_rfl
  have hae : ∀ᵐ w ∂μ, ∀ z, 0 ≤ (w.2 + probeVec i j ((N : ℝ) ^ (-(2 : ℝ)))) z :=
    hae0.mono fun w hw z => add_nonneg (hw z) (hγ0 z)
  -- the copies: law and independence
  have hkeep : ∀ (c : candSet N (candPeriod M) c₀) (s : CellSlot (cellSide M)),
      (fun y => (tileLevel (cellSide M) (candPeriod M) c₀ i y : ℝ) < 3 * h)
        (cellEmb N (c : Site N) (slotPlane (cellSide M) s)) ↔
      (fun y => (tileLevel (cellSide M) (candPeriod M) c₀ i y : ℝ) < 3 * h) c := by
    intro c s
    have e1 : tileCentre (cellSide M) (candPeriod M) c₀
        (cellEmb N (c : Site N) (slotPlane (cellSide M) s)) = c :=
      twoCopies_tc_cell hLc hPL c.property s
    have e2 : tileCentre (cellSide M) (candPeriod M) c₀ (c : Site N) = c :=
      twoCopies_tc_self hLc hPL c.property
    simp only [tileLevel, e1, e2]
  have hlaw := twoCopies_tile_law (Lc := cellSide M) (P := candPeriod M) c₀ M (markProb M)
    (stdCellLaw χ M D₁ D₂ Db cc) (maskStatus χ M τ T n (P' ∪ annulus (candPeriod M) c₀ i h)) hstp
    (fun y => (tileLevel (cellSide M) (candPeriod M) c₀ i y : ℝ) < 3 * h) hkeep
  have hTm := twoCopies_tileMix_meas
    (fun y => (tileLevel (cellSide M) (candPeriod M) c₀ i y : ℝ) < 3 * h)
  have hinm : Measurable (innerCopy (cellSide M) (candPeriod M) c₀ i h) :=
    hTm.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  have houtm : Measurable (outerCopy (cellSide M) (candPeriod M) c₀ i h) :=
    hTm.comp ((measurable_snd.comp measurable_snd).prodMk measurable_fst)
  obtain ⟨hl1, hl2, hind⟩ :=
    twoCopies_conj (μ.prod (μ.prod μ)) μ hinm houtm (by rw [hμ]; exact hlaw)
  refine ⟨hl1, hl2, hind, ?_⟩
  -- the geometry of the cuts
  have hlev := fun y => twoCopies_level (Lc := cellSide M) (P := candPeriod M) rfl hLc c₀ i y
  have hii : torusDist i i = 0 := by simp [torusDist, cyclicDist]
  have hXd : ∀ x ∈ insert i P', (torusDist i x : ℝ) ≤ h := by
    intro x hx
    rcases Finset.mem_insert.1 hx with rfl | hx
    · rw [hii]; simpa using hh0.le
    · have := (Finset.mem_inter.1 (hP' hx)).2
      simp only [maxBall, Finset.mem_filter, Finset.mem_univ, true_and] at this
      exact this
  have hYd : ∀ y ∈ insert j (annulus (candPeriod M) c₀ i h), 2 * h ≤ (torusDist i y : ℝ) := by
    intro y hy
    rcases Finset.mem_insert.1 hy with rfl | hy
    · linarith
    · simp only [annulus, Finset.mem_filter] at hy
      exact hy.2.1
  have hX : ∀ x ∈ insert i P', (tileLevel (cellSide M) (candPeriod M) c₀ i x : ℝ) < 2.75 * h := by
    intro x hx
    have := (hlev x).2
    have := hXd x hx
    linarith
  have hj : ¬ (tileLevel (cellSide M) (candPeriod M) c₀ i j : ℝ) < 3.25 * h := by
    have := (hlev j).1
    linarith
  have hXY : ∀ x ∈ insert i P', ∀ y ∈ insert j (annulus (candPeriod M) c₀ i h), x ≠ y := by
    intro x hx y hy hxy
    subst hxy
    have := hXd x hx
    have := hYd x hy
    linarith
  have hag₁ : ∀ (ω : Sample N × Sample N × Sample N) z,
      (tileLevel (cellSide M) (candPeriod M) c₀ i z : ℝ) < 2.75 * h →
      ω.1.1 z = (innerCopy (cellSide M) (candPeriod M) c₀ i h ω).1 z ∧
        ω.1.2 z = (innerCopy (cellSide M) (candPeriod M) c₀ i h ω).2 z := by
    intro ω z hz
    have hk : (tileLevel (cellSide M) (candPeriod M) c₀ i z : ℝ) < 3 * h := by linarith
    simp only [innerCopy, tileMix, hk, ↓reduceIte, and_self]
  have hag₂ : ∀ (ω : Sample N × Sample N × Sample N) z,
      ¬ (tileLevel (cellSide M) (candPeriod M) c₀ i z : ℝ) < 3.25 * h →
      ω.1.1 z = (outerCopy (cellSide M) (candPeriod M) c₀ i h ω).1 z ∧
        ω.1.2 z = (outerCopy (cellSide M) (candPeriod M) c₀ i h ω).2 z := by
    intro ω z hz
    have hk : ¬ (tileLevel (cellSide M) (candPeriod M) c₀ i z : ℝ) < 3 * h := by
      intro h'; exact hz (by linarith)
    simp only [outerCopy, tileMix, hk, ↓reduceIte, and_self]
  have hW₁ := twoCopies_cutEnds_mem
    (fun y => (tileLevel (cellSide M) (candPeriod M) c₀ i y : ℝ)) (2.75 * h)
    (fun z => (tileLevel (cellSide M) (candPeriod M) c₀ i z : ℝ) < 2.75 * h)
    (fun u v huv => huv)
  have hW₂ := twoCopies_cutEnds_mem
    (fun y => (tileLevel (cellSide M) (candPeriod M) c₀ i y : ℝ)) (3.25 * h)
    (fun z => ¬ (tileLevel (cellSide M) (candPeriod M) c₀ i z : ℝ) < 3.25 * h)
    (fun u v huv => by tauto)
  -- the scales
  set t : ℝ := (N : ℝ) ^ (-(50000 : ℝ)) with htdef
  have ht0 : 0 < t := Real.rpow_pos_of_pos hN0 _
  have hpow : ∀ k : ℕ, (N : ℝ) ^ (-(50000 : ℝ) * k) = t ^ k := fun k => by
    rw [Real.rpow_mul hN0.le, Real.rpow_natCast]
  have e20 : (N : ℝ) ^ (-(1000000 : ℝ)) = t ^ 20 := by rw [← hpow 20]; norm_num
  have e40 : (N : ℝ) ^ (-(2000000 : ℝ)) = t ^ 40 := by rw [← hpow 40]; norm_num
  have e2 : (N : ℝ) ^ (-(100000 : ℝ)) = t ^ 2 := by rw [← hpow 2]; norm_num
  have hXt : (N : ℝ) ^ 12 * t ≤ 1 := by
    rw [← Real.rpow_natCast, htdef, ← Real.rpow_add hN0]
    exact Real.rpow_le_one_of_one_le_of_nonpos hN1 (by norm_num)
  have ht4 : t ≤ 1 / 4 := by
    have h1 : t ≤ (N : ℝ) ^ (-1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
    rw [Real.rpow_neg_one] at h1
    have h2 : (N : ℝ)⁻¹ ≤ 1 / 4 := by
      rw [inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith
  have hsq : Real.sqrt M ≤ N := by
    have h1 : Real.sqrt M ≤ M := Real.sqrt_le_iff.2 ⟨hM0.le, by nlinarith⟩
    have h2 : M ≤ M ^ 4 := by
      calc M = M ^ 1 := (pow_one M).symm
        _ ≤ M ^ 4 := pow_le_pow_right₀ hM1' (by norm_num)
    linarith
  have hcard : ∀ s : Finset (Site N), (s.card : ℝ) ≤ (N : ℝ) ^ 2 := fun s => by
    have h1 : s.card ≤ Fintype.card (Site N) := Finset.card_le_univ s
    have h2 : Fintype.card (Site N) = N * N := by simp [Fintype.card_prod, ZMod.card]
    rw [h2] at h1
    calc (s.card : ℝ) ≤ ((N * N : ℕ) : ℝ) := by exact_mod_cast h1
      _ = (N : ℝ) ^ 2 := by push_cast; ring
  -- the mean bounds
  obtain ⟨havg1, havg2⟩ := havg M hM2 cc hadm N hPL c₀
    (maskStatus χ M τ T n (P' ∪ annulus (candPeriod M) c₀ i h)) hstp hst0
    (probeVec i j ((N : ℝ) ^ (-(2 : ℝ)))) hγ0 cc.E ((N : ℝ) ^ (-(1000000 : ℝ)))
    ((N : ℝ) ^ (-(1000000 : ℝ))) (Real.rpow_pos_of_pos hN0 _).le (Real.rpow_pos_of_pos hN0 _)
  have hdist : ∫⁻ w, ENNReal.ofReal (twoCopies_dist cc.E ((N : ℝ) ^ (-(1000000 : ℝ)))
      (probeVec i j ((N : ℝ) ^ (-(2 : ℝ)))) w) ∂μ ≤
      ENNReal.ofReal (12 * Real.sqrt M * (N : ℝ) ^ 2 * t ^ 20) := by
    rw [← e20]; exact havg2
  have hward := twoCopies_ward_mean μ hae cc.E (Real.rpow_pos_of_pos hN0 _) havg1
  have hr₁ : ∫⁻ w, ENNReal.ofReal (twoCopies_resp cc.E ((N : ℝ) ^ (-(1000000 : ℝ)))
      (probeVec i j ((N : ℝ) ^ (-(2 : ℝ))))
      (cutEnds (fun y => (tileLevel (cellSide M) (candPeriod M) c₀ i y : ℝ)) (2.75 * h))
      (insert i P') w ^ (1 / 4 : ℝ)) ∂μ ≤ ENNReal.ofReal (t ^ 40) := by
    rw [← e40]
    exact hM₁ M hM1 Y hY1 hY2 cc τ T n N hS c₀ i j hfree h hh1 hh2 hij P' hP' (insert i P')
      (2.75 * h) (Or.inl ⟨rfl, rfl⟩)
  have hr₂ : ∫⁻ w, ENNReal.ofReal (twoCopies_resp cc.E ((N : ℝ) ^ (-(1000000 : ℝ)))
      (probeVec i j ((N : ℝ) ^ (-(2 : ℝ))))
      (cutEnds (fun y => (tileLevel (cellSide M) (candPeriod M) c₀ i y : ℝ)) (3.25 * h))
      {j} w ^ (1 / 4 : ℝ)) ∂μ ≤ ENNReal.ofReal (t ^ 40) := by
    rw [← e40]
    exact hM₁ M hM1 Y hY1 hY2 cc τ T n N hS c₀ i j hfree h hh1 hh2 hij P' hP' {j}
      (3.25 * h) (Or.inr ⟨rfl, rfl⟩)
  have hb := twoCopies_bound μ hinm houtm hl1 hl2 hae cc.E (Real.rpow_pos_of_pos hN0 _)
    (pow_pos ht0 8) (inv_pos.2 (pow_pos ht0 20))
    (fun z => (tileLevel (cellSide M) (candPeriod M) c₀ i z : ℝ) < 2.75 * h)
    (fun z => ¬ (tileLevel (cellSide M) (candPeriod M) c₀ i z : ℝ) < 3.25 * h)
    _ _ (insert i P') (insert j (annulus (candPeriod M) c₀ i h)) j hag₁ hag₂ hW₁ hW₂ hX hXY hj
    (by positivity) (by positivity) (by positivity) hdist hward hr₁ hr₂
  refine hb.trans ?_
  rw [e2]
  refine ENNReal.ofReal_le_ofReal ?_
  have hnum := twoCopies_num hN1 ht0 ht4 hXt (Real.sqrt_nonneg M) hsq (Nat.cast_nonneg _)
    (hcard (cutEnds (fun y => (tileLevel (cellSide M) (candPeriod M) c₀ i y : ℝ)) (2.75 * h)))
    (Nat.cast_nonneg _)
    (hcard (cutEnds (fun y => (tileLevel (cellSide M) (candPeriod M) c₀ i y : ℝ)) (3.25 * h)))
    (Nat.cast_nonneg _) (hcard (insert i P'))
    (Nat.cast_nonneg _) (hcard (insert j (annulus (candPeriod M) c₀ i h)))
  exact hnum

end Anderson2D.Comparison
