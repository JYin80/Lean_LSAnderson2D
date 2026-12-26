module

public import AndersonEdge.Incoming.TileGap
public import Anderson2D.Native.BoxVariance

/-!
# The mean energy and the box at time zero

(53.5) [eq:G110].
-/

@[expose] public section

open MeasureTheory
open Anderson2D Anderson2D.Transmission Anderson2D.Variation

noncomputable section

namespace AndersonEdge.Incoming

/-! ### The enlargement of a box to whole tiles -/

/-- A tile of side `P` has at least `P²` sites. -/
private theorem boxMean_tile_card {P m : ℕ} [NeZero P] [NeZero m] (c : Site m) :
    P ^ 2 ≤ (Finset.univ.filter fun x : Site (P * m * 1) => tileOf P 1 m x = c).card := by
  have hP : 0 < P := Nat.pos_of_neZero P
  have hlt : ∀ (k : ZMod m) (i : Fin P), P * k.val + i.val < P * m * 1 := fun k i => by
    have h1 : P * (k.val + 1) ≤ P * m := Nat.mul_le_mul_left P (ZMod.val_lt k)
    have h2 := i.isLt
    rw [mul_add, mul_one] at h1
    omega
  have hq : ∀ (k : ZMod m) (i : Fin P),
      ((P * k.val + i.val : ℕ) : ZMod (P * m * 1)).val / (P * 1) = k.val := fun k i => by
    rw [ZMod.val_natCast_of_lt (hlt k i), mul_one P, Nat.mul_add_div hP, Nat.div_eq_of_lt i.isLt,
      add_zero]
  let g : Fin P × Fin P → Site (P * m * 1) := fun i =>
    (((P * c.1.val + i.1.val : ℕ) : ZMod (P * m * 1)),
      ((P * c.2.val + i.2.val : ℕ) : ZMod (P * m * 1)))
  have hg : Function.Injective g := fun i j h => by
    have h1 := congrArg (fun y : Site (P * m * 1) => y.1.val) h
    have h2 := congrArg (fun y : Site (P * m * 1) => y.2.val) h
    simp only [g, ZMod.val_natCast_of_lt (hlt _ _)] at h1 h2
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  have hsub : Finset.univ.image g ⊆ Finset.univ.filter fun x => tileOf P 1 m x = c := by
    intro x hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    unfold tileOf
    refine Prod.ext ?_ ?_
    · simp only [g, hq]; exact ZMod.natCast_zmod_val _
    · simp only [g, hq]; exact ZMod.natCast_zmod_val _
  have h := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hg, Finset.card_univ, Fintype.card_prod,
    Fintype.card_fin] at h
  rwa [sq]

/-- One coordinate of a tile that meets a box of side `l` lies in the side of length `l + 2P`
that starts `P` sites earlier. -/
private theorem boxMean_coord_enlarge {P m l i : ℕ} [NeZero P] [NeZero m] (hi : i < l)
    (z u v : ZMod (P * m * 1)) (hu : u = z + (i : ZMod (P * m * 1)))
    (h : ((v.val / (P * 1) : ℕ) : ZMod m) = ((u.val / (P * 1) : ℕ) : ZMod m)) :
    ∃ j < l + 2 * P, v = z - (P : ℕ) + (j : ZMod (P * m * 1)) := by
  have hP : 0 < P := Nat.pos_of_neZero P
  have hdiv : ∀ w : ZMod (P * m * 1), w.val / P < m := fun w =>
    Nat.div_lt_of_lt_mul (lt_of_lt_of_eq (ZMod.val_lt w) (mul_one _))
  rw [mul_one P] at h
  have hq : v.val / P = u.val / P := by
    have h' := congrArg ZMod.val h
    rwa [ZMod.val_natCast_of_lt (hdiv v), ZMod.val_natCast_of_lt (hdiv u)] at h'
  have h1 := Nat.div_add_mod u.val P
  have h2 := Nat.div_add_mod v.val P
  rw [hq] at h2
  have h3 := Nat.mod_lt u.val hP
  have h4 := Nat.mod_lt v.val hP
  obtain ⟨j, hj⟩ : ∃ j : ℕ, j + u.val = i + v.val + P :=
    ⟨i + v.val + P - u.val, by omega⟩
  refine ⟨j, by omega, ?_⟩
  have h5 := congrArg (fun n : ℕ => (n : ZMod (P * m * 1))) hj
  simp only [Nat.cast_add, ZMod.natCast_zmod_val] at h5
  linear_combination hu - h5

/-- The enlargement of a box to whole tiles, §53.4: the sum of a nonnegative
function over a box is at most the sum of its tile means over the box enlarged by the pitch on each
side. -/
theorem box_enlarge {P m : ℕ} [NeZero P] [NeZero m] {l : ℕ} (hl : l + 2 * P ≤ P * m)
    (z : Site (P * m * 1)) {d : Site (P * m * 1) → ℝ} (hd : ∀ x, 0 ≤ d x) :
    ∑ x ∈ boxSq (P * m * 1) l z, d x ≤
      ∑ x ∈ boxSq (P * m * 1) (l + 2 * P) (z.1 - (P : ℕ), z.2 - (P : ℕ)),
        ((P : ℝ) ^ 2)⁻¹ * ∑ x' with tileOf P 1 m x' = tileOf P 1 m x, d x' := by
  have hP : (0 : ℝ) < P := by exact_mod_cast Nat.pos_of_neZero P
  set C := (boxSq (P * m * 1) l z).image (tileOf P 1 m) with hC
  set U := Finset.univ.filter fun x : Site (P * m * 1) => tileOf P 1 m x ∈ C with hU
  set S : Site m → ℝ := fun c => ∑ x' with tileOf P 1 m x' = c, d x' with hS
  have hS0 : ∀ c, 0 ≤ S c := fun c => Finset.sum_nonneg fun x _ => hd x
  have hBU : boxSq (P * m * 1) l z ⊆ U := fun x hx =>
    Finset.mem_filter.2 ⟨Finset.mem_univ _, Finset.mem_image_of_mem _ hx⟩
  have hUB : U ⊆ boxSq (P * m * 1) (l + 2 * P) (z.1 - (P : ℕ), z.2 - (P : ℕ)) := by
    intro x' hx'
    obtain ⟨x, hx, hxx⟩ := Finset.mem_image.1 (Finset.mem_filter.1 hx').2
    unfold boxSq at hx ⊢
    obtain ⟨p, hp, hpx⟩ := Finset.mem_image.1 hx
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
    have h1 := congrArg Prod.fst hxx
    have h2 := congrArg Prod.snd hxx
    unfold tileOf at h1 h2
    obtain ⟨j₁, hj₁, e₁⟩ := boxMean_coord_enlarge hp.1 z.1 x.1 x'.1
      (congrArg Prod.fst hpx).symm h1.symm
    obtain ⟨j₂, hj₂, e₂⟩ := boxMean_coord_enlarge hp.2 z.2 x.2 x'.2
      (congrArg Prod.snd hpx).symm h2.symm
    refine Finset.mem_image.2 ⟨(j₁, j₂), ?_, ?_⟩
    · rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
      exact ⟨hj₁, hj₂⟩
    · exact Prod.ext e₁.symm e₂.symm
  have hfib : ∀ f : Site (P * m * 1) → ℝ,
      ∑ x ∈ U, f x = ∑ c ∈ C, ∑ x with tileOf P 1 m x = c, f x := fun f => by
    rw [← Finset.sum_fiberwise_of_maps_to (s := U) (t := C) (g := tileOf P 1 m)
      (fun x hx => (Finset.mem_filter.1 hx).2) f]
    refine Finset.sum_congr rfl fun c hc => Finset.sum_congr ?_ fun _ _ => rfl
    ext x
    simp only [hU, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => h.2, fun h => ⟨h ▸ hc, h⟩⟩
  calc ∑ x ∈ boxSq (P * m * 1) l z, d x ≤ ∑ x ∈ U, d x :=
        Finset.sum_le_sum_of_subset_of_nonneg hBU fun x _ _ => hd x
    _ ≤ ∑ x ∈ U, ((P : ℝ) ^ 2)⁻¹ * S (tileOf P 1 m x) := by
        rw [hfib d, hfib]
        refine Finset.sum_le_sum fun c _ => ?_
        have h1 : ∑ x with tileOf P 1 m x = c, ((P : ℝ) ^ 2)⁻¹ * S (tileOf P 1 m x) =
            ∑ x : Site (P * m * 1) with tileOf P 1 m x = c, ((P : ℝ) ^ 2)⁻¹ * S c :=
          Finset.sum_congr rfl fun x hx => by rw [(Finset.mem_filter.1 hx).2]
        rw [h1, Finset.sum_const, nsmul_eq_mul]
        have h2 : (P : ℝ) ^ 2 ≤
            ((Finset.univ.filter fun x : Site (P * m * 1) => tileOf P 1 m x = c).card : ℝ) := by
          exact_mod_cast boxMean_tile_card (P := P) c
        calc ∑ x with tileOf P 1 m x = c, d x = (P : ℝ) ^ 2 * (((P : ℝ) ^ 2)⁻¹ * S c) := by
              rw [hS]; field_simp
          _ ≤ _ := mul_le_mul_of_nonneg_right h2 (mul_nonneg (by positivity) (hS0 c))
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hUB fun x _ _ =>
        mul_nonneg (by positivity) (hS0 _)

/-! ### The variance step -/

/-- A box of side `l` has at most `l²` sites. -/
private theorem boxMean_box_card {N l : ℕ} [NeZero N] (z : Site N) :
    ((boxSq N l z).card : ℝ) ≤ (l : ℝ) ^ 2 := by
  have h : (boxSq N l z).card ≤ l * l := by
    unfold boxSq
    refine Finset.card_image_le.trans (le_of_eq ?_)
    rw [Finset.card_product, Finset.card_range]
  calc ((boxSq N l z).card : ℝ) ≤ ((l * l : ℕ) : ℝ) := by exact_mod_cast h
    _ = _ := by push_cast; ring

/-- The cyclic distance is at most the size of an integer representative of the difference. -/
private theorem boxMean_cyclic_le {N : ℕ} [NeZero N] (u v : ZMod N) (k : ℤ)
    (h : u - v = (k : ZMod N)) : Anderson2D.cyclicDist u v ≤ k.natAbs := by
  unfold Anderson2D.cyclicDist
  obtain ⟨n, rfl | rfl⟩ := k.eq_nat_or_neg
  · refine (min_le_left _ _).trans ?_
    rw [h, Int.natAbs_natCast, Int.cast_natCast, ZMod.val_natCast]
    exact Nat.mod_le _ _
  · refine (min_le_right _ _).trans ?_
    have h' : v - u = (n : ZMod N) := by
      rw [← neg_sub, h]; push_cast; ring
    rw [h', Int.natAbs_neg, Int.natAbs_natCast, ZMod.val_natCast]
    exact Nat.mod_le _ _

/-- Two sites whose blocks of `a` tiles meet in one coordinate are at cyclic distance at most
`Pa` in it. -/
private theorem boxMean_coord_close {P m a i i' : ℕ} [NeZero P] [NeZero m]
    (u v : ZMod (P * m * 1)) (hi : i < a) (hi' : i' < a)
    (h : ((u.val / (P * 1) : ℕ) : ZMod m) + i = ((v.val / (P * 1) : ℕ) : ZMod m) + i') :
    Anderson2D.cyclicDist u v ≤ P * a := by
  have hP : 0 < P := Nat.pos_of_neZero P
  rw [mul_one P, ← Nat.cast_add, ← Nat.cast_add, ZMod.natCast_eq_natCast_iff] at h
  have hm := Nat.modEq_iff_dvd.1 h
  have hu : (u.val : ℤ) = (P : ℤ) * (u.val / P : ℕ) + (u.val % P : ℕ) := by
    exact_mod_cast (Nat.div_add_mod u.val P).symm
  have hv : (v.val : ℤ) = (P : ℤ) * (v.val / P : ℕ) + (v.val % P : ℕ) := by
    exact_mod_cast (Nat.div_add_mod v.val P).symm
  set k : ℤ := (P : ℤ) * ((i' : ℤ) - i) + (u.val % P : ℕ) - (v.val % P : ℕ) with hk
  have hred : u - v = (k : ZMod (P * m * 1)) := by
    have h1 : (((u.val : ℤ) - v.val : ℤ) : ZMod (P * m * 1)) = u - v := by
      push_cast; rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    have h2 : k - ((u.val : ℤ) - v.val) =
        (P : ℤ) * (((v.val / P + i' : ℕ) : ℤ) - ((u.val / P + i : ℕ) : ℤ)) := by
      rw [hk]
      generalize u.val / P = qu at hu ⊢
      generalize v.val / P = qv at hv ⊢
      rw [hu, hv]; push_cast; ring
    rw [← h1, ZMod.intCast_eq_intCast_iff_dvd_sub, h2]
    have h3 : ((P * m * 1 : ℕ) : ℤ) = (P : ℤ) * m := by push_cast; ring
    rw [h3]
    exact mul_dvd_mul_left _ hm
  refine (boxMean_cyclic_le u v k hred).trans ?_
  have h4 := Nat.mod_lt u.val hP
  have h5 := Nat.mod_lt v.val hP
  have h6 : (P : ℤ) * ((i' : ℤ) - i) ≤ (P : ℤ) * ((a : ℤ) - 1) :=
    mul_le_mul_of_nonneg_left (by omega) (by positivity)
  have h7 : (P : ℤ) * (1 - (a : ℤ)) ≤ (P : ℤ) * ((i' : ℤ) - i) :=
    mul_le_mul_of_nonneg_left (by omega) (by positivity)
  have h8 : k ≤ ((P * a : ℕ) : ℤ) := by
    have : (P : ℤ) * ((a : ℤ) - 1) = ((P * a : ℕ) : ℤ) - P := by push_cast; ring
    omega
  have h9 : -((P * a : ℕ) : ℤ) ≤ k := by
    have : (P : ℤ) * (1 - (a : ℤ)) = (P : ℤ) - ((P * a : ℕ) : ℤ) := by push_cast; ring
    omega
  omega

/-- The blocks of `a` tiles around the tiles of two sites farther apart than `P(a + 1)` are
disjoint. -/
private theorem boxMean_disjoint {P m a : ℕ} [NeZero P] [NeZero m] [NeZero a]
    {x y : Site (P * m * 1)} (h : P * (a + 1) < Anderson2D.torusDist x y) :
    Disjoint (Finset.univ.image (blockTile m a (tileOf P 1 m x)))
      (Finset.univ.image (blockTile m a (tileOf P 1 m y))) := by
  rw [Finset.disjoint_left]
  intro c hc hc'
  obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hc
  obtain ⟨j', -, hj⟩ := Finset.mem_image.1 hc'
  have h1 := congrArg Prod.fst hj
  have h2 := congrArg Prod.snd hj
  simp only [blockTile, tileOf, sub_left_inj] at h1 h2
  have k1 := boxMean_coord_close x.1 y.1 (ZMod.val_lt j.1) (ZMod.val_lt j'.1) h1.symm
  have k2 := boxMean_coord_close x.2 y.2 (ZMod.val_lt j.2) (ZMod.val_lt j'.2) h2.symm
  have h3 : Anderson2D.torusDist x y ≤ P * a := max_le k1 k2
  have h4 : P * a ≤ P * (a + 1) := Nat.mul_le_mul_left P (Nat.le_succ a)
  omega

/-- The variance step of §53.4: for a bounded function `Y` of a block of
independent tiles, spread over the sites of the central tile, the excess of the average on a box of
side `l` over a bound of the mean is at most `B` times the side of a block over `l`. -/
theorem box_excess {P m a : ℕ} [NeZero P] [NeZero m] [NeZero a] (ha : a ≤ m) {Ω : Type*}
    [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] {Y : (Site a → Ω) → ℝ}
    (hY : Measurable Y) {B b : ℝ} (hB : ∀ w, 0 ≤ Y w ∧ Y w ≤ B)
    (hb : ∫ w, Y w ∂(Measure.pi fun _ => μ) ≤ b) {l : ℕ} (hl : l ≤ P * m) (h0 : 0 < l)
    (z : Site (P * m * 1)) :
    ∫ w, max (boxAvg (P * m * 1) l (fun x => Y (blockSample m a (tileOf P 1 m x) w)) z - b) 0
      ∂(Measure.pi fun _ : Site m => μ) ≤ B * (2 * (P * (a + 1) : ℕ) + 1) / (2 * l) := by
  set f : Site (P * m * 1) → (Site m → Ω) → ℝ :=
    fun x w => Y (blockSample m a (tileOf P 1 m x) w) with hf
  have hfm : ∀ x, Measurable (f x) := fun x => hY.comp (block_law ha μ _).measurable
  have hfB : ∀ x, ∀ᵐ w ∂(Measure.pi fun _ : Site m => μ), 0 ≤ f x w ∧ f x w ≤ B :=
    fun x => ae_of_all _ fun w => hB _
  have hfi : ∀ x, Integrable (f x) (Measure.pi fun _ : Site m => μ) := fun x =>
    Integrable.of_bound (hfm x).aestronglyMeasurable B (ae_of_all _ fun w => by
      rw [Real.norm_of_nonneg (hB _).1]; exact (hB _).2)
  have hmean : ∀ x, ∫ w, f x w ∂(Measure.pi fun _ : Site m => μ) =
      ∫ v, Y v ∂(Measure.pi fun _ : Site a => μ) := fun x => by
    have h := block_law ha μ (tileOf P 1 m x)
    rw [← h.map_eq]
    exact (integral_map h.measurable.aemeasurable hY.aestronglyMeasurable).symm
  have hind : ∀ x y : Site (P * m * 1), P * (a + 1) < Anderson2D.torusDist x y →
      ProbabilityTheory.IndepFun (f x) (f y) (Measure.pi fun _ : Site m => μ) := by
    intro x y hxy
    have hco : ProbabilityTheory.iIndepFun (fun (c : Site m) (w : Site m → Ω) => w c)
        (Measure.pi fun _ : Site m => μ) :=
      ProbabilityTheory.iIndepFun_pi (X := fun _ => id) fun _ => aemeasurable_id
    have h := hco.indepFun_finset _ _ (boxMean_disjoint hxy) fun c => measurable_pi_apply c
    exact h.comp
      (φ := fun v => Y fun j => v ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩)
      (ψ := fun v => Y fun j => v ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩)
      (hY.comp (Measurable.of_eval fun _ => measurable_pi_apply _))
      (hY.comp (Measurable.of_eval fun _ => measurable_pi_apply _))
  have hlN : l ≤ P * m * 1 := by rwa [mul_one (P * m)]
  refine (Anderson2D.Native.ct_box_variance (Measure.pi fun _ : Site m => μ) l (P * (a + 1)) hlN
    B f hfm hfB hind z).2 b ?_
  have hl0 : (0 : ℝ) < l := by exact_mod_cast h0
  have h1 : ∫ w, boxAvg (P * m * 1) l (fun x => f x w) z ∂(Measure.pi fun _ : Site m => μ) =
      ((l : ℝ) ^ 2)⁻¹ * ∑ _x ∈ boxSq (P * m * 1) l z,
        ∫ v, Y v ∂(Measure.pi fun _ : Site a => μ) := by
    simp only [boxAvg]
    rw [integral_const_mul, integral_finsetSum _ fun x _ => hfi x]
    simp only [hmean]
  have hb0 : 0 ≤ b := (integral_nonneg fun v => (hB v).1).trans hb
  rw [h1]
  calc _ ≤ ((l : ℝ) ^ 2)⁻¹ * ((l : ℝ) ^ 2 * b) := by
        gcongr
        refine (Finset.sum_le_card_nsmul _ _ b fun _ _ => hb).trans ?_
        rw [nsmul_eq_mul]; gcongr; exact boxMean_box_card z
    _ = b := by field_simp

/-! ### The scales -/

/-- `K ≤ 4πu` in the range `0 ≤ E ≤ 4`. -/
private theorem boxMean_scale_le {M E : ℝ} (hM : 1 < M) (hE : 0 ≤ E) (hE4 : E ≤ 4) :
    edgeScale M E ≤ 4 * Real.pi * edgeU M E := by
  have hπ := Real.pi_gt_three
  have hE' : |E| = E := abs_of_nonneg hE
  have h0 : 0 ≤ M * (4 - E) := mul_nonneg (by linarith) (by linarith)
  have : 4 * Real.pi * edgeU M E = 4 * Real.pi * (M * (4 - E)) + Real.log M := by
    unfold edgeU; rw [hE']; field_simp
  rw [this]; unfold edgeScale; rw [hE']; nlinarith

/-- A threshold `4πu₀` for `K` is a threshold `u₀` for `u`. -/
private theorem boxMean_u_ge {M E u₀ : ℝ} (hM : 1 < M) (hE : 0 ≤ E) (hE4 : E ≤ 4)
    (h : 4 * Real.pi * u₀ ≤ edgeScale M E) : u₀ ≤ edgeU M E :=
  le_of_mul_le_mul_left (h.trans (boxMean_scale_le hM hE hE4)) (by positivity)

/-- `P ⌈X/P⌉` is between `X` and `2 X`. -/
private theorem boxMean_ceil {X : ℝ} {P : ℕ} (hP : 0 < P) (hX : (P : ℝ) ≤ X) :
    X ≤ (P * ⌈X / P⌉₊ : ℕ) ∧ ((P * ⌈X / P⌉₊ : ℕ) : ℝ) ≤ 2 * X := by
  have hP' : (0 : ℝ) < P := by exact_mod_cast hP
  have h0 : 0 ≤ X / P := div_nonneg (hP'.le.trans hX) hP'.le
  have h1 := Nat.le_ceil (X / P)
  have h2 := Nat.ceil_lt_add_one h0
  have h3 : (P : ℝ) * (X / P) = X := by field_simp
  push_cast
  constructor
  · nlinarith
  · nlinarith

/-- The number of tiles of (44.1) against the auxiliary square, the box of (53.5) [eq:G110] and
`log N`. -/
private theorem boxMean_side_rows (CN : ℝ) (hCN : 500 ≤ CN) : ∃ u₀ : ℝ, 100 ≤ u₀ ∧
    ∀ (M E : ℝ) (P m : ℕ) [NeZero P] [NeZero m], 1 < M → 7 / 2 ≤ E → E ≤ 4 →
    u₀ ≤ edgeU M E → IsPitch M P → m = ⌈Real.exp (CN * edgeScale M E) / P⌉₊ →
    Real.log (P * m : ℕ) ≤ (CN + 1) * (4 * Real.pi) * edgeU M E ∧ auxCount M E P ≤ m ∧
      boxSide M E + 2 * P ≤ P * m ∧ 2 * P ≤ boxSide M E ∧
      ((P * auxCount M E P : ℕ) : ℝ) ≤ (edgeMesh M E)⁻¹ * Real.exp (6 * upT (edgeU M E)) := by
  obtain ⟨u₁, hu₁, H1⟩ := pitch_rows
  obtain ⟨u₂, hu₂, H2⟩ := clock_rows 100
  refine ⟨max (max u₁ u₂) 500, le_max_of_le_right (by norm_num), ?_⟩
  intro M E P m _ _ hM hE hE4 hu hP hm
  simp only [max_le_iff] at hu
  obtain ⟨⟨hu1, hu2⟩, hu3⟩ := hu
  obtain ⟨r1, r2, r3, r4, r5, -, -, r8, r9⟩ := H1 M E P hM hE hE4 hu1 hP
  obtain ⟨c1, c2, c3, -, -⟩ := H2 _ hu2
  set u := edgeU M E
  set K := edgeScale M E
  set h := edgeMesh M E
  set T := upT u
  have hP0 : (0 : ℝ) < P := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne P)
  have hsq1 : 1 ≤ Real.sqrt u := Real.one_le_sqrt.2 (by linarith)
  have hsq2 : Real.sqrt u ≤ u := Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
  have hPle : (P : ℝ) ≤ 102 * u * h⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ r3, mul_comm]
    exact r2.trans (by gcongr)
  have hPu : (P : ℝ) ≤ Real.exp (9 * u) := by
    have h1 : 102 * u ≤ Real.exp (2 * u) := by
      have : (102 : ℝ) ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
      calc 102 * u ≤ Real.exp u * Real.exp u := by gcongr; linarith [Real.add_one_le_exp u]
        _ = _ := by rw [← Real.exp_add]; ring_nf
    calc (P : ℝ) ≤ 102 * u * h⁻¹ := hPle
      _ ≤ Real.exp (2 * u) * Real.exp (7 * u) := by gcongr
      _ = _ := by rw [← Real.exp_add]; ring_nf
  have hCK : 500 * u ≤ CN * K := by nlinarith
  have hPX : (P : ℝ) ≤ Real.exp (CN * K) := hPu.trans (Real.exp_le_exp.2 (by linarith))
  have hn := boxMean_ceil (Nat.pos_of_ne_zero (NeZero.ne P)) hPX
  rw [← hm] at hn
  obtain ⟨n1, n2⟩ := hn
  have hN1 : (1 : ℝ) ≤ ((P * m : ℕ) : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (P * m))
  have hax : ((auxCount M E P : ℕ) : ℝ) ≤ Real.exp (5 * T) / (h * P) + 3 := by
    unfold auxCount
    push_cast
    have := Nat.ceil_lt_add_one (show 0 ≤ Real.exp (5 * upT (edgeU M E)) / (edgeMesh M E * P) by
      positivity)
    linarith
  have hPa : ((P * auxCount M E P : ℕ) : ℝ) ≤ h⁻¹ * Real.exp (6 * T) := by
    push_cast
    have h2 : 1 + 306 * u ≤ Real.exp T := by
      -- `T` is at least a hundred times the logarithm of `u`
      have h3 : Real.exp (100 * Real.log u) ≤ Real.exp T := Real.exp_le_exp.2 c3
      have h4 : Real.exp (100 * Real.log u) = u ^ (100 : ℕ) := by
        rw [mul_comm, Real.exp_mul, Real.exp_log (by linarith)]; norm_cast
      have h5 : u * u ≤ u ^ (100 : ℕ) := by
        calc u * u = u ^ 2 := by ring
          _ ≤ _ := pow_le_pow_right₀ (by linarith) (by norm_num)
      nlinarith
    calc (P : ℝ) * auxCount M E P ≤ P * (Real.exp (5 * T) / (h * P) + 3) := by gcongr
      _ = h⁻¹ * Real.exp (5 * T) + 3 * P := by field_simp
      _ ≤ h⁻¹ * Real.exp (5 * T) + 3 * (102 * u * h⁻¹) := by gcongr
      _ = h⁻¹ * (Real.exp (5 * T) + 306 * u) := by ring
      _ ≤ h⁻¹ * (Real.exp (5 * T) * Real.exp T) := by
          have : (1 : ℝ) ≤ Real.exp (5 * T) := Real.one_le_exp (by linarith)
          gcongr; nlinarith
      _ = _ := by rw [← Real.exp_add]; ring_nf
  have hbs : ((boxSide M E : ℕ) : ℝ) ≤ h⁻¹ * Real.exp u + 1 :=
    (Nat.ceil_lt_add_one (by positivity)).le
  have hbs' : h⁻¹ * Real.exp u ≤ ((boxSide M E : ℕ) : ℝ) := Nat.le_ceil _
  refine ⟨?_, ?_, ?_, ?_, hPa⟩
  · have h2 := Real.log_le_log (by linarith) n2
    rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp] at h2
    calc _ ≤ (CN + 1) * K := by nlinarith [Real.log_two_lt_d9]
      _ ≤ (CN + 1) * (4 * Real.pi * u) := by gcongr
      _ = _ := by ring
  · have h1 : ((P * auxCount M E P : ℕ) : ℝ) ≤ ((P * m : ℕ) : ℝ) := by
      refine hPa.trans (le_trans ?_ n1)
      calc h⁻¹ * Real.exp (6 * T) ≤ Real.exp (7 * u) * Real.exp (6 * T) := by gcongr
        _ = Real.exp (7 * u + 6 * T) := (Real.exp_add _ _).symm
        _ ≤ _ := Real.exp_le_exp.2 (by nlinarith)
    exact Nat.le_of_mul_le_mul_left (by exact_mod_cast h1) (Nat.pos_of_ne_zero (NeZero.ne P))
  · have h1 : ((boxSide M E + 2 * P : ℕ) : ℝ) ≤ ((P * m : ℕ) : ℝ) := by
      refine le_trans ?_ n1
      push_cast
      have h2 : (1 : ℝ) ≤ Real.exp (9 * u) := Real.one_le_exp (by linarith)
      calc (boxSide M E : ℝ) + 2 * P ≤ (Real.exp (7 * u) * Real.exp u + 1) + 2 * Real.exp (9 * u) :=
            by gcongr; exact hbs.trans (by gcongr)
        _ = Real.exp (8 * u) + 1 + 2 * Real.exp (9 * u) := by rw [← Real.exp_add]; ring_nf
        _ ≤ Real.exp (9 * u) + Real.exp (9 * u) + 2 * Real.exp (9 * u) := by
            gcongr; linarith
        _ = 4 * Real.exp (9 * u) := by ring
        _ ≤ Real.exp u * Real.exp (9 * u) := by
            gcongr; linarith [Real.add_one_le_exp u]
        _ = Real.exp (u + 9 * u) := (Real.exp_add _ _).symm
        _ ≤ _ := Real.exp_le_exp.2 (by linarith)
    exact_mod_cast h1
  · have h1 : ((2 * P : ℕ) : ℝ) ≤ ((boxSide M E : ℕ) : ℝ) := by
      refine le_trans ?_ hbs'
      push_cast
      calc 2 * (P : ℝ) ≤ 2 * (102 * u * h⁻¹) := by gcongr
        _ = h⁻¹ * (204 * u) := by ring
        _ ≤ h⁻¹ * Real.exp u := by
            gcongr
            have := Real.quadratic_le_exp_of_nonneg (show 0 ≤ u by linarith)
            nlinarith
    exact_mod_cast h1

/-- The excess of the block variables and the comparison error together are below `K^{−500}`. -/
private theorem boxMean_final_rows : ∃ u₀ : ℝ, 1 ≤ u₀ ∧ ∀ u K : ℝ, u₀ ≤ u → u ≤ K →
    K ≤ 4 * Real.pi * u → 80 * Real.exp (7 * upT u - u) + 32 * Real.exp (-(upT u / 16)) ≤
      K ^ (-500 : ℝ) := by
  obtain ⟨u₀, h1, H⟩ := clock_rows 20000
  refine ⟨u₀, h1, fun u K hu hK hK' => ?_⟩
  obtain ⟨c1, c2, c3, c4, -⟩ := H u hu
  have hu1 : 1 ≤ u := h1.trans hu
  have hK0 : 0 < K := by linarith
  have h2 : Real.log K ≤ 2 * Real.log u := by
    have h3 : Real.log (4 * Real.pi) ≤ 16 :=
      (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith [Real.pi_le_four])
    calc Real.log K ≤ Real.log (4 * Real.pi * u) := Real.log_le_log hK0 hK'
      _ = Real.log (4 * Real.pi) + Real.log u := Real.log_mul (by positivity) (by linarith)
      _ ≤ _ := by linarith
  rw [Real.rpow_def_of_pos hK0]
  calc 80 * Real.exp (7 * upT u - u) + 32 * Real.exp (-(upT u / 16))
      ≤ 80 * Real.exp (-(upT u / 16)) + 32 * Real.exp (-(upT u / 16)) := by gcongr; linarith
    _ = 112 * Real.exp (-(upT u / 16)) := by ring
    _ ≤ Real.exp 112 * Real.exp (-(upT u / 16)) := by
        gcongr; linarith [Real.add_one_le_exp (112 : ℝ)]
    _ = Real.exp (112 + -(upT u / 16)) := (Real.exp_add _ _).symm
    _ ≤ _ := Real.exp_le_exp.2 (by linarith)

/-! ### The sample on the torus of tiles -/

/-- The entries of the matrix at time zero are measurable in the sample. -/
private theorem boxMean_start_meas {P m : ℕ} [NeZero P] [NeZero m] (s : TileScale) (t : Tile P 1)
    (x y : Site (P * m * 1)) :
    Measurable fun w : Site m → t.Sample => startSites s t m w x y := by
  have hstr : ∀ c : Site m, Measurable fun w : Site m → t.Sample => startStr s w c := fun c => by
    have h : Measurable fun w : Site m → t.Sample => (w c).1 :=
      measurable_fst.comp (measurable_pi_apply c)
    exact (Measurable.of_discrete (f := fun i : Fin 3 =>
      if i = 1 then s.p else if i = 2 then s.σ' else 0)).comp h
  have hpair : Measurable fun w : Site m → t.Sample =>
      ((gluePot P 1 m s.M (fun c => (w c).2.2), atCentres P 1 m (startStr s w)) :
        (Site (P * m * 1) → ℝ) × (Site (P * m * 1) → ℝ)) := by
    refine Measurable.prodMk (Measurable.of_eval fun v => ?_) (Measurable.of_eval fun v => ?_)
    · have h : Measurable fun w : Site m → t.Sample => (w (tileOf P 1 m v)).2.2 :=
        (measurable_snd.comp measurable_snd).comp (measurable_pi_apply _)
      exact ((measurable_pi_apply (tilePos P 1 m v)).comp h).div_const _
    · unfold atCentres
      by_cases h : tilePos P 1 m v = tileCtr P 1
      · simp only [ite_eq_left h]; exact hstr _
      · simp only [ite_eq_right h]; exact measurable_const
  have h := ((scat_meas (N := P * m * 1) s.E 0).2.1 x y).comp hpair
  exact h

/-- The entries of the matrix at time zero are at most one in modulus. -/
private theorem boxMean_start_le {P m : ℕ} [NeZero P] [NeZero m] {s : TileScale} (hp : 0 ≤ s.p)
    (hσ : 0 ≤ s.σ') (t : Tile P 1) (w : Site m → t.Sample) (x y : Site (P * m * 1)) :
    ‖startSites s t m w x y‖ ≤ 1 := by
  have h : ∀ v, 0 ≤ atCentres P 1 m (startStr s w) v := fun v => by
    unfold atCentres startStr
    split_ifs
    exacts [hp, hσ, le_rfl, le_rfl]
  unfold startSites startHam
  exact scat_entry_le (Anderson2D.Native.combesThomas_torusHam_symm _) h s.E le_rfl x y

/-- The second moment from one tile is a bounded measurable function of the sample. -/
private theorem boxMean_full_int {P m : ℕ} [NeZero P] [NeZero m] {s : TileScale} (hp : 0 ≤ s.p)
    (hσ : 0 ≤ s.σ') (t : Tile P 1) (c : Site m) (μ : Measure (Site m → t.Sample))
    [IsFiniteMeasure μ] : Integrable (fun w => tileFull (startSites s t m w) c) μ := by
  have hm : Measurable fun w : Site m → t.Sample => tileFull (startSites s t m w) c := by
    unfold tileFull
    refine measurable_const.mul (Finset.measurable_sum _ fun x _ => Finset.measurable_sum _
      fun y _ => measurable_const.mul ?_)
    exact (boxMean_start_meas s t x y).norm.pow_const 2
  refine Integrable.of_bound hm.aestronglyMeasurable
    (((P : ℝ) ^ 2)⁻¹ * ∑ x with tileOf P 1 m x = c, ∑ y, (Anderson2D.torusDist x y : ℝ) ^ 2)
    (ae_of_all _ fun w => ?_)
  have h0 : 0 ≤ tileFull (startSites s t m w) c := by unfold tileFull; positivity
  rw [Real.norm_of_nonneg h0]
  unfold tileFull
  gcongr with x _ y _
  exact mul_le_of_le_one_right (by positivity)
    (pow_le_one₀ (norm_nonneg _) (boxMean_start_le hp hσ t w x y))

/-! ### The energy against the tile moments -/

/-- The energy of one site is nonnegative and at most eight times its second moment. -/
private theorem boxMean_site_le {N : ℕ} [NeZero N] (S : Matrix (Site N) (Site N) ℂ) (x : Site N) :
    0 ≤ siteEnergy S x ∧
      siteEnergy S x ≤ 8 * ∑ y, (Anderson2D.torusDist x y : ℝ) ^ 2 * ‖S x y‖ ^ 2 := by
  have h0 : ∀ y, 0 ≤ chordSq N x y := fun y => by unfold chordSq; positivity
  refine ⟨Finset.sum_nonneg fun y _ => mul_nonneg (sq_nonneg _) (h0 y), ?_⟩
  unfold siteEnergy
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun y _ => ?_
  have h1 := chordSq_le_torusDist x y
  by_cases hxy : x = y
  · subst hxy
    have h2 : (Anderson2D.torusDist x x : ℝ) = 0 := by
      simp [Anderson2D.torusDist, Anderson2D.cyclicDist]
    rw [h2] at h1 ⊢
    have h3 : chordSq N x x = 0 := le_antisymm (by linarith) (h0 x)
    rw [h3]; simp
  · have h2 : scatW S x y = ‖S x y‖ ^ 2 := by
      unfold scatW; simp [Matrix.sub_apply, Matrix.one_apply_ne hxy]
    rw [h2]
    calc ‖S x y‖ ^ 2 * chordSq N x y ≤ ‖S x y‖ ^ 2 * (8 * (Anderson2D.torusDist x y : ℝ) ^ 2) := by
          gcongr
      _ = _ := by ring

/-- The energy of one tile per site is at most eight times the second moment from the tile. -/
private theorem boxMean_tile_energy {P m : ℕ} [NeZero P] [NeZero m]
    (S : Matrix (Site (P * m * 1)) (Site (P * m * 1)) ℂ) (c : Site m) :
    ((P : ℝ) ^ 2)⁻¹ * ∑ x with tileOf P 1 m x = c, siteEnergy S x ≤ 8 * tileFull S c := by
  unfold tileFull
  calc ((P : ℝ) ^ 2)⁻¹ * ∑ x with tileOf P 1 m x = c, siteEnergy S x
      ≤ ((P : ℝ) ^ 2)⁻¹ * ∑ x with tileOf P 1 m x = c,
          8 * ∑ y, (Anderson2D.torusDist x y : ℝ) ^ 2 * ‖S x y‖ ^ 2 := by
        gcongr with x _; exact (boxMean_site_le S x).2
    _ = _ := by rw [← Finset.mul_sum]; ring

/-- The energy is nonnegative and at most the sum over the tiles of the tile moments. -/
private theorem boxMean_trans_le {P m : ℕ} [NeZero P] [NeZero m]
    (S : Matrix (Site (P * m * 1)) (Site (P * m * 1)) ℂ) :
    0 ≤ transEnergy S ∧ transEnergy S ≤ (P : ℝ) ^ 2 * ∑ c, 8 * tileFull S c := by
  have h1 : transEnergy S = ∑ x, siteEnergy S x := by
    simp only [transEnergy, siteEnergy, scatW]
  have hP : (0 : ℝ) < P := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne P)
  refine ⟨h1 ▸ Finset.sum_nonneg fun x _ => (boxMean_site_le S x).1, ?_⟩
  rw [h1, ← Finset.sum_fiberwise Finset.univ (tileOf P 1 m), Finset.mul_sum]
  refine Finset.sum_le_sum fun c _ => ?_
  have h2 := boxMean_tile_energy S c
  calc _ = (P : ℝ) ^ 2 * (((P : ℝ) ^ 2)⁻¹ * ∑ x with tileOf P 1 m x = c, siteEnergy S x) := by
        field_simp
    _ ≤ _ := by gcongr

/-- The box average is monotone in the function. -/
private theorem boxMean_avg_mono {N : ℕ} [NeZero N] (l : ℕ) {f g : Site N → ℝ}
    (h : ∀ x, f x ≤ g x) (z : Site N) : boxAvg N l f z ≤ boxAvg N l g z := by
  unfold boxAvg; gcongr with x _; exact h x

/-- The box average of the energy against that of the tile moments on the enlarged box. -/
private theorem boxMean_box_tiles {P m : ℕ} [NeZero P] [NeZero m] {l : ℕ}
    (hl : l + 2 * P ≤ P * m) (hl' : 2 * P ≤ l) (h0 : 0 < l) (z : Site (P * m * 1))
    (S : Matrix (Site (P * m * 1)) (Site (P * m * 1)) ℂ) :
    boxAvg (P * m * 1) l (siteEnergy S) z ≤ 32 * boxAvg (P * m * 1) (l + 2 * P)
      (fun x => tileFull S (tileOf P 1 m x)) (z.1 - (P : ℕ), z.2 - (P : ℕ)) := by
  have hl0 : (0 : ℝ) < l := by exact_mod_cast h0
  have hl2 : ((l + 2 * P : ℕ) : ℝ) ≤ 2 * l := by exact_mod_cast (by omega : l + 2 * P ≤ 2 * l)
  have hl3 : (0 : ℝ) < ((l + 2 * P : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < l + 2 * P)
  set z' : Site (P * m * 1) := (z.1 - (P : ℕ), z.2 - (P : ℕ)) with hz'
  have h1 := box_enlarge hl z (d := siteEnergy S) fun x => (boxMean_site_le S x).1
  have h2 : ∑ x ∈ boxSq (P * m * 1) (l + 2 * P) z',
      ((P : ℝ) ^ 2)⁻¹ * ∑ x' with tileOf P 1 m x' = tileOf P 1 m x, siteEnergy S x' ≤
        8 * ∑ x ∈ boxSq (P * m * 1) (l + 2 * P) z', tileFull S (tileOf P 1 m x) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun x _ => boxMean_tile_energy S _
  have h3 : 0 ≤ ∑ x ∈ boxSq (P * m * 1) (l + 2 * P) z', tileFull S (tileOf P 1 m x) :=
    Finset.sum_nonneg fun x _ => by unfold tileFull; positivity
  unfold boxAvg
  set A := ∑ x ∈ boxSq (P * m * 1) (l + 2 * P) z', tileFull S (tileOf P 1 m x)
  calc ((l : ℝ) ^ 2)⁻¹ * ∑ x ∈ boxSq (P * m * 1) l z, siteEnergy S x
        ≤ ((l : ℝ) ^ 2)⁻¹ * (8 * A) := by gcongr; exact h1.trans h2
    _ = 32 * (((2 * l : ℝ) ^ 2)⁻¹ * A) := by field_simp; ring
    _ ≤ _ := by gcongr

/-! ### (53.5) -/

set_option maxHeartbeats 1000000 in
-- the proof joins the estimate of one tile, the enlargement and the variance step at one point
/-- (53.5) [eq:G110] for every tile with pins, every central shift law of the class and every number
of tiles of §44.1, from the fourth moment (53.1) [eq:G106]. The constants `C_in` and `C_box` precede
`C_N` and all constants of the tile. -/
theorem start_box (hE : EdgeListsStmt) : ∃ d₀ Cin Cbox : ℝ, 0 < d₀ ∧ 0 < Cin ∧ 0 < Cbox ∧
    ∀ CN C₁ η CΘ C₀ : ℝ, 500 ≤ CN → 0 < C₁ → 0 < η → η ≤ 1 / 2 → ∃ K₀ : ℝ,
    ∀ (M E a₀ Bch D' a' c Cn W : ℝ) (P m : ℕ) [NeZero P] [NeZero m] (p : PinTile P 1)
      (ν : Measure ℝ), 1 < M → 4 - d₀ ≤ E → 7 / 2 ≤ E → E ≤ 4 → K₀ ≤ edgeScale M E →
      IsPitch M P → m = ⌈Real.exp (CN * edgeScale M E) / P⌉₊ →
      let s := edgeTile M E η a₀ Bch CΘ C₀
      IsPinned s D' a' c C₁ Cn W p → IsCentralShift 3 (edgeU M E ^ (-C₀)) s.p s.R ν →
      HasFourth M E η s p.toTile ν m →
        (((P * m * 1 : ℕ) : ℝ) ^ 2)⁻¹ *
            ∫ w, transEnergy (startSites s p.toTile m w) ∂startLaw s p.toTile ν m ≤
          Cin * edgeScale M E ∧
        ∀ z : Site (P * m * 1), ∫ w, max (boxAvg (P * m * 1) (boxSide M E)
          (siteEnergy (startSites s p.toTile m w)) z - Cbox * edgeScale M E) 0
            ∂startLaw s p.toTile ν m ≤ edgeScale M E ^ (-500 : ℝ) := by
  obtain ⟨d₀, C, hd₀, hC, H1⟩ := tile_gap hE
  refine ⟨d₀, 8 * (C + 1), 32 * (C + 1), hd₀, by positivity, by positivity, ?_⟩
  intro CN C₁ η CΘ C₀ hCN hC₁ hη hη'
  obtain ⟨u₁, H1⟩ := H1 ((CN + 1) * (4 * Real.pi)) C₁ η CΘ C₀ hC₁ hη hη'
  obtain ⟨u₂, hu₂, hS⟩ := boxMean_side_rows CN hCN
  obtain ⟨u₃, hu₃, hF⟩ := boxMean_final_rows
  obtain ⟨u₄, hu₄, hR⟩ := pitch_rows
  refine ⟨4 * Real.pi * max (max u₁ u₂) (max u₃ u₄), ?_⟩
  intro M E a₀ Bch D' a' c Cn W P m _ _ p ν hM hE hE7 hE4 hK hP hm s hp hν hfour
  have hu := boxMean_u_ge hM (by linarith) hE4 hK
  simp only [max_le_iff] at hu
  obtain ⟨⟨hu1, hu2⟩, hu3, hu4⟩ := hu
  obtain ⟨s1, s2, s3, s4, s5⟩ := hS M E P m hM hE7 hE4 hu2 hP hm
  obtain ⟨-, -, r3, r4, -, -, -, r8, r9⟩ := hR M E P hM hE7 hE4 hu4 hP
  have hfin := hF _ _ hu3 r8 r9
  set u := edgeU M E
  set K := edgeScale M E
  set a := auxCount M E P with ha
  set l := boxSide M E with hl
  obtain ⟨Y, hYm, hYB, hYi, hYg⟩ := H1 M E a₀ Bch D' a' c Cn W P m p ν hM hE hE7 hE4 hu1 hP s1 s2
    hp hν hfour
  have hu0 : 100 ≤ u := hu₂.trans hu2
  have hT0 : 0 ≤ upT u := by unfold upT; positivity
  have := hν.prob
  have hpr : IsProbabilityMeasure (p.toTile.law s ν) := p.toTile.law_isProbability hp.tile hν.prob
    hν.support
  have hprm : IsProbabilityMeasure (startLaw s p.toTile ν m) := by
    unfold startLaw; infer_instance
  have hsp : 0 ≤ s.p := (Real.exp_pos _).le
  have hsσ : 0 ≤ s.σ' := le_of_eq (by simp only [s, edgeTile])
  -- the tile moments and the block variables
  let X : Site m → (Site m → p.toTile.Sample) → ℝ := fun c w =>
    tileFull (startSites s p.toTile m w) c
  let Z : Site m → (Site m → p.toTile.Sample) → ℝ := fun c w => Y (blockSample m a c w)
  have hXi : ∀ c, Integrable (X c) (startLaw s p.toTile ν m) := fun c =>
    boxMean_full_int hsp hsσ p.toTile c _
  have hblock : ∀ c : Site m, MeasurePreserving (blockSample m a c)
      (startLaw s p.toTile ν m) (Measure.pi fun _ : Site a => p.toTile.law s ν) := fun c => by
    unfold startLaw; exact block_law s2 (p.toTile.law s ν) c
  have hZm : ∀ c, Measurable (Z c) := fun c => hYm.comp (hblock c).measurable
  have hZi : ∀ c, Integrable (Z c) (startLaw s p.toTile ν m) := fun c =>
    Integrable.of_bound (hZm c).aestronglyMeasurable _ (ae_of_all _ fun w => by
      rw [Real.norm_of_nonneg (hYB _).1]; exact (hYB _).2)
  have hYmean : ∫ v, Y v ∂(Measure.pi fun _ : Site a => p.toTile.law s ν) ≤ C * u := by
    unfold startLaw at hYi; exact hYi
  have hZ : ∀ c, ∫ w, Z c w ∂startLaw s p.toTile ν m ≤ C * u := fun c => by
    have h := integral_map (μ := startLaw s p.toTile ν m) (hblock c).measurable.aemeasurable
      (f := Y) hYm.aestronglyMeasurable
    rw [(hblock c).map_eq] at h
    exact h.symm.le.trans hYmean
  have hDi : ∀ c, Integrable (fun w => |X c w - Z c w|) (startLaw s p.toTile ν m) := fun c =>
    ((hXi c).sub (hZi c)).abs
  have hD : ∀ c, ∫ w, |X c w - Z c w| ∂startLaw s p.toTile ν m ≤ Real.exp (-(upT u / 16)) := hYg
  have hX : ∀ c, ∫ w, X c w ∂startLaw s p.toTile ν m ≤ (C + 1) * K := fun c => by
    calc ∫ w, X c w ∂startLaw s p.toTile ν m
        ≤ ∫ w, (Z c w + |X c w - Z c w|) ∂startLaw s p.toTile ν m :=
          integral_mono (hXi c) ((hZi c).add (hDi c)) fun w => by
            linarith [le_abs_self (X c w - Z c w)]
      _ = _ := integral_add (hZi c) (hDi c)
      _ ≤ C * u + Real.exp (-(upT u / 16)) := add_le_add (hZ c) (hD c)
      _ ≤ C * u + 1 := by gcongr; exact Real.exp_le_one_iff.2 (by linarith)
      _ ≤ _ := by nlinarith
  have hP0 : (0 : ℝ) < P := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne P)
  have hm0 : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  refine ⟨?_, fun z => ?_⟩
  · have h1 : ∫ w, transEnergy (startSites s p.toTile m w) ∂startLaw s p.toTile ν m ≤
        ∫ w, (P : ℝ) ^ 2 * ∑ c, 8 * X c w ∂startLaw s p.toTile ν m :=
      integral_mono_of_nonneg (ae_of_all _ fun w => (boxMean_trans_le _).1)
        ((integrable_finsetSum _ fun c _ => (hXi c).const_mul 8).const_mul _)
        (ae_of_all _ fun w => (boxMean_trans_le _).2)
    have h2 : ∫ w, (P : ℝ) ^ 2 * ∑ c, 8 * X c w ∂startLaw s p.toTile ν m ≤
        (P : ℝ) ^ 2 * ((m : ℝ) ^ 2 * (8 * ((C + 1) * K))) := by
      rw [integral_const_mul, integral_finsetSum _ fun c _ => (hXi c).const_mul 8]
      gcongr
      refine (Finset.sum_le_card_nsmul _ _ (8 * ((C + 1) * K)) fun c _ => ?_).trans ?_
      · rw [integral_const_mul]; gcongr; exact hX c
      · rw [nsmul_eq_mul, Finset.card_univ, Fintype.card_prod, ZMod.card]
        push_cast
        exact le_of_eq (by ring)
    calc _ ≤ (((P * m * 1 : ℕ) : ℝ) ^ 2)⁻¹ *
            ((P : ℝ) ^ 2 * ((m : ℝ) ^ 2 * (8 * ((C + 1) * K)))) := by
          gcongr; exact h1.trans h2
      _ = 8 * (C + 1) * K := by push_cast; field_simp
  · set l' := l + 2 * P with hl'
    set z' : Site (P * m * 1) := (z.1 - (P : ℕ), z.2 - (P : ℕ)) with hz'
    have hl0 : 0 < l := by
      have := Nat.pos_of_ne_zero (NeZero.ne P); omega
    have hl0' : (0 : ℝ) < l' := by exact_mod_cast (by omega : 0 < l')
    let F : (Site m → p.toTile.Sample) → ℝ := fun w =>
      max (boxAvg (P * m * 1) l' (fun x => Z (tileOf P 1 m x) w) z' - C * u) 0
    let Q : (Site m → p.toTile.Sample) → ℝ := fun w =>
      boxAvg (P * m * 1) l' (fun x => |X (tileOf P 1 m x) w - Z (tileOf P 1 m x) w|) z'
    have hQi : Integrable Q (startLaw s p.toTile ν m) :=
      (integrable_finsetSum _ fun x _ => hDi (tileOf P 1 m x)).const_mul _
    have hFi : Integrable F (startLaw s p.toTile ν m) := by
      have h1 : Integrable (fun w =>
          boxAvg (P * m * 1) l' (fun x => Z (tileOf P 1 m x) w) z' - C * u)
          (startLaw s p.toTile ν m) :=
        ((integrable_finsetSum _ fun x _ => hZi (tileOf P 1 m x)).const_mul _).sub
          (integrable_const _)
      exact h1.pos_part
    have hpt : ∀ w, max (boxAvg (P * m * 1) l (siteEnergy (startSites s p.toTile m w)) z -
        32 * (C + 1) * K) 0 ≤ 32 * (F w + Q w) := by
      intro w
      have h1 := boxMean_box_tiles s3 s4 hl0 z (startSites s p.toTile m w)
      have h2 : boxAvg (P * m * 1) l'
            (fun x => tileFull (startSites s p.toTile m w) (tileOf P 1 m x)) z' ≤
          boxAvg (P * m * 1) l' (fun x => Z (tileOf P 1 m x) w) z' + Q w := by
        have h3 : boxAvg (P * m * 1) l' (fun x => Z (tileOf P 1 m x) w) z' + Q w =
            boxAvg (P * m * 1) l' (fun x => Z (tileOf P 1 m x) w +
              |X (tileOf P 1 m x) w - Z (tileOf P 1 m x) w|) z' := by
          simp only [Q, boxAvg]; rw [← mul_add, ← Finset.sum_add_distrib]
        rw [h3]
        refine boxMean_avg_mono _ (fun x => ?_) _
        have := le_abs_self (X (tileOf P 1 m x) w - Z (tileOf P 1 m x) w)
        simp only [X] at this ⊢
        linarith
      have hF0 : 0 ≤ F w := le_max_right _ _
      have hF1 : boxAvg (P * m * 1) l' (fun x => Z (tileOf P 1 m x) w) z' - C * u ≤ F w :=
        le_max_left _ _
      have hQ0 : 0 ≤ Q w := by simp only [Q, boxAvg]; positivity
      refine max_le ?_ (by positivity)
      have h4 : C * u ≤ (C + 1) * K := by nlinarith
      linarith
    have hF1 : ∫ w, F w ∂startLaw s p.toTile ν m ≤ 80 * Real.exp (7 * upT u - u) / 32 := by
      have h := box_excess (P := P) (m := m) (a := a) s2 (p.toTile.law s ν) hYm hYB hYmean
        (l := l') s3 (by omega) z'
      unfold startLaw
      refine le_trans h ?_
      have hh : 0 < (edgeMesh M E)⁻¹ := inv_pos.2 r3
      have h5 : ((2 * (P * (a + 1)) + 1 : ℕ) : ℝ) ≤
          5 * ((edgeMesh M E)⁻¹ * Real.exp (6 * upT u)) := by
        have h6 : 2 * (P * (a + 1)) + 1 ≤ 5 * (P * a) := by
          have := Nat.pos_of_ne_zero (NeZero.ne P)
          have : 1 ≤ a := Nat.pos_of_ne_zero (NeZero.ne a)
          nlinarith
        calc ((2 * (P * (a + 1)) + 1 : ℕ) : ℝ) ≤ ((5 * (P * a) : ℕ) : ℝ) := by exact_mod_cast h6
          _ = 5 * ((P * a : ℕ) : ℝ) := by push_cast; ring
          _ ≤ _ := by gcongr
      have h7 : (edgeMesh M E)⁻¹ * Real.exp u ≤ (l' : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast (by omega : l ≤ l'))
      calc Real.exp (upT u) * (2 * ((P * (a + 1) : ℕ) : ℝ) + 1) / (2 * (l' : ℝ))
          = Real.exp (upT u) * ((2 * (P * (a + 1)) + 1 : ℕ) : ℝ) / (2 * (l' : ℝ)) := by
            push_cast; ring
        _ ≤ Real.exp (upT u) * (5 * ((edgeMesh M E)⁻¹ * Real.exp (6 * upT u))) /
            (2 * ((edgeMesh M E)⁻¹ * Real.exp u)) := by gcongr
        _ = 5 / 2 * (Real.exp (upT u) * Real.exp (6 * upT u) / Real.exp u) := by field_simp
        _ = 5 / 2 * Real.exp (7 * upT u - u) := by
            rw [← Real.exp_add, ← Real.exp_sub]; ring_nf
        _ = _ := by ring
    have hQ1 : ∫ w, Q w ∂startLaw s p.toTile ν m ≤ Real.exp (-(upT u / 16)) := by
      have h1 : ∫ w, Q w ∂startLaw s p.toTile ν m = ((l' : ℝ) ^ 2)⁻¹ *
          ∑ x ∈ boxSq (P * m * 1) l' z', ∫ w, |X (tileOf P 1 m x) w - Z (tileOf P 1 m x) w|
            ∂startLaw s p.toTile ν m := by
        simp only [Q, boxAvg]
        rw [integral_const_mul, integral_finsetSum _ fun x _ => hDi _]
      rw [h1]
      calc _ ≤ ((l' : ℝ) ^ 2)⁻¹ * ((l' : ℝ) ^ 2 * Real.exp (-(upT u / 16))) := by
            gcongr
            refine (Finset.sum_le_card_nsmul _ _ _ fun x _ => hD _).trans ?_
            rw [nsmul_eq_mul]; gcongr; exact boxMean_box_card _
        _ = _ := by field_simp
    calc _ ≤ ∫ w, 32 * (F w + Q w) ∂startLaw s p.toTile ν m :=
          integral_mono_of_nonneg (ae_of_all _ fun w => le_max_right _ _)
            ((hFi.add hQi).const_mul 32) (ae_of_all _ hpt)
      _ = 32 * (∫ w, F w ∂startLaw s p.toTile ν m + ∫ w, Q w ∂startLaw s p.toTile ν m) := by
          rw [integral_const_mul, integral_add hFi hQi]
      _ ≤ 32 * (80 * Real.exp (7 * upT u - u) / 32 + Real.exp (-(upT u / 16))) := by gcongr
      _ = 80 * Real.exp (7 * upT u - u) + 32 * Real.exp (-(upT u / 16)) := by ring
      _ ≤ _ := hfin

end AndersonEdge.Incoming
