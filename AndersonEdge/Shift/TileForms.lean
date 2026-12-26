module

public import AndersonEdge.Removal.Experiment
public import AndersonEdge.Well.Crude
public import AndersonEdge.Cuts.Partition
public import AndersonEdge.Mesh.Tiles

/-!
# Form bounds of the potential under a law of independent tiles

The bounds (60.1) [disp:well:1] at unit scale on the whole periodic square and on small squares
about the contacts, on one event of a law of independent tiles (§62.1 [ss:point-bridge:1]), and the
bound of the inverse from the dual of `H¹` to `H¹` that follows from the first of them.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal Matrix.Norms.L2Operator

noncomputable section

namespace AndersonEdge

open Packet Anderson2D.Transmission

/-- The two form bounds of §62.1 [ss:point-bridge:1] for the potential `V` at the mesh `h`: the
bound (60.1) [disp:well:1] of size `κ` on the whole periodic square, and the relative bound
`C r κ` on the squares of radius `2r` about the sites of `X`. -/
structure FormGood {N : ℕ} [NeZero N] (h r κ C : ℝ) (X : Finset (Site N)) (V : Site N → ℝ) :
    Prop where
  /-- The bound with a free part of the gradient. -/
  unit : ∀ (f : Site N → ℝ) (ε : ℝ), 0 < ε → ε ≤ 1 →
    |latPair h f (fun x => V x / h * f x)| ≤ ε * latGrad f + C * κ ^ 2 / ε * latMass h f
  /-- The bilinear bound near a contact, against `𝒟 + r⁻² ‖·‖²`. -/
  disk : ∀ x ∈ X, ∀ f g : Site N → ℝ, SuppIn {z | (torusDist x z : ℝ) ≤ 2 * r / h} f →
    SuppIn {z | (torusDist x z : ℝ) ≤ 2 * r / h} g →
    |latPair h f (fun x => V x / h * g x)| ≤ C * r * κ *
      (Real.sqrt (latGrad f + (r ^ 2)⁻¹ * latMass h f) *
        Real.sqrt (latGrad g + (r ^ 2)⁻¹ * latMass h g))

/-! ### The tile law of the glued potential -/

/-- A renaming of the coordinates keeps the product standard Gaussian law. -/
private theorem tileForms_reindex {ι κ : Type*} [Fintype ι] [Fintype κ] (e : κ ≃ ι) :
    (Measure.pi fun _ : ι => ProbabilityTheory.gaussianReal 0 1).map (fun g j => g (e j)) =
      Measure.pi fun _ : κ => ProbabilityTheory.gaussianReal 0 1 := by
  have h := measurePreserving_piCongrLeft (α := fun _ : κ => ℝ)
    (fun _ => ProbabilityTheory.gaussianReal 0 1) e.symm
  have e' : ⇑(MeasurableEquiv.piCongrLeft (fun _ : κ => ℝ) e.symm) =
      fun (g : ι → ℝ) j => g (e j) := by
    funext g j
    have := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : κ => ℝ) e.symm g (e j)
    simpa using this
  rw [← e']
  exact h.map_eq

/-- The sites of one tile are the positions in the tile. -/
private theorem tileForms_fibre (q m : ℕ) [NeZero q] [NeZero m] (t : Site m) :
    Function.Bijective fun i : {i : Site (100 * m * q) // tileOf 100 q m i = t} =>
      tilePos 100 q m i.val := by
  have hn : 0 < 100 * q := Nat.pos_of_neZero _
  have hM : 100 * m * q = m * (100 * q) := by ring
  have hlt (a : ZMod (100 * m * q)) : a.val / (100 * q) < m := by
    rw [Nat.div_lt_iff_lt_mul hn, ← hM]
    exact ZMod.val_lt a
  refine ⟨fun i j h => Subtype.ext ?_, fun y => ?_⟩
  · have key (a b : ZMod (100 * m * q))
        (h1 : ((a.val / (100 * q) : ℕ) : ZMod m) = (b.val / (100 * q) : ℕ))
        (h2 : Fin.ofNat (100 * q) a.val = Fin.ofNat (100 * q) b.val) : a = b := by
      have e1 := congrArg ZMod.val h1
      rw [ZMod.val_natCast_of_lt (hlt a), ZMod.val_natCast_of_lt (hlt b)] at e1
      have e2 := congrArg Fin.val h2
      rw [Fin.val_ofNat, Fin.val_ofNat] at e2
      refine ZMod.val_injective _ ?_
      rw [← Nat.div_add_mod' a.val (100 * q), ← Nat.div_add_mod' b.val (100 * q), e1, e2]
    have ht := i.property.trans j.property.symm
    exact Prod.ext (key _ _ (congrArg Prod.fst ht) (congrArg Prod.fst h))
      (key _ _ (congrArg Prod.snd ht) (congrArg Prod.snd h))
  · have key (a : ZMod m) (z : Fin (100 * q)) :
        ((a.val * (100 * q) + z.val : ℕ) : ZMod (100 * m * q)).val = a.val * (100 * q) + z.val ∧
          (a.val * (100 * q) + z.val) / (100 * q) = a.val ∧
          (a.val * (100 * q) + z.val) % (100 * q) = z.val := by
      refine ⟨ZMod.val_natCast_of_lt ?_, ?_, ?_⟩
      · calc a.val * (100 * q) + z.val < a.val * (100 * q) + 100 * q := by omega
          _ = (a.val + 1) * (100 * q) := by ring
          _ ≤ m * (100 * q) := Nat.mul_le_mul_right _ (ZMod.val_lt a)
          _ = 100 * m * q := hM.symm
      · rw [mul_comm, Nat.mul_add_div hn, Nat.div_eq_of_lt z.isLt, add_zero]
      · rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt z.isLt]
    have h1 := key t.1 y.1
    have h2 := key t.2 y.2
    refine ⟨⟨(((t.1.val * (100 * q) + y.1.val : ℕ) : ZMod (100 * m * q)),
      ((t.2.val * (100 * q) + y.2.val : ℕ) : ZMod (100 * m * q))), ?_⟩, ?_⟩
    · refine Prod.ext ?_ ?_
      · simp only [tileOf]
        rw [h1.1, h1.2.1, ZMod.natCast_zmod_val]
      · simp only [tileOf]
        rw [h2.1, h2.2.1, ZMod.natCast_zmod_val]
    · refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
      · simp only [tilePos, Fin.val_ofNat]
        rw [h1.1, h1.2.2]
      · simp only [tilePos, Fin.val_ofNat]
        rw [h2.1, h2.2.2]

/-- The glued potential is a measurable function of the fields of the tiles. -/
private theorem tileForms_glue_meas (q m : ℕ) [NeZero q] [NeZero m] :
    Measurable (gluePot 100 q m 1 :
      (Site m → TileField (100 * q)) → Site (100 * m * q) → ℝ) :=
  Measurable.of_eval fun _ =>
    ((measurable_pi_apply _).comp (measurable_pi_apply _)).div_const _

/-- Independent tiles of density at most `3/2`, glued, are a tile law on the pieces,
§8.1 [ss:proxy:1]. -/
private theorem tileForms_law {q m : ℕ} [NeZero q] [NeZero m]
    {μ : Measure (TileField (100 * q))} (hμ : IsProbabilityMeasure μ)
    (h : μ ≤ ENNReal.ofReal (3 / 2) • tileGauss (100 * q)) :
    MeshTileLaw (tileOf 100 q m)
      ((Measure.pi fun _ : Site m => μ).map (gluePot 100 q m 1)) := by
  let φ (t : Site m) (g : TileField (100 * q))
      (i : {i : Site (100 * m * q) // tileOf 100 q m i = t}) : ℝ := g (tilePos 100 q m i.val)
  have mφ (t : Site m) : Measurable (φ t) :=
    Measurable.of_eval fun i => measurable_pi_apply _
  have hp (t : Site m) : IsProbabilityMeasure (μ.map (φ t)) :=
    (Measure.isProbabilityMeasure_map_iff (mφ t).aemeasurable).2 hμ
  have h3 (t : Site m) : μ.map (φ t) ≤
      (3 : ℝ≥0∞) • Anderson2D.Grid.stdGauss {i // tileOf 100 q m i = t} := by
    have e : (tileGauss (100 * q)).map (φ t) =
        Anderson2D.Grid.stdGauss {i // tileOf 100 q m i = t} :=
      tileForms_reindex (Equiv.ofBijective _ (tileForms_fibre q m t))
    refine (Measure.map_mono h (mφ t)).trans ?_
    rw [Measure.map_smul _ (mφ t).aemeasurable, e]
    refine Measure.le_iff.2 fun s _ => ?_
    simp only [smul_apply, smul_eq_mul]
    gcongr
    exact ENNReal.ofReal_le_ofNat.2 (by norm_num)
  have key := meshTileLaw_of_le (tile := tileOf 100 q m) (fun t => μ.map (φ t)) h3
  have m1 : Measurable fun (ω : ∀ t : Site m, {i // tileOf 100 q m i = t} → ℝ)
      (i : Site (100 * m * q)) => ω (tileOf 100 q m i) ⟨i, rfl⟩ :=
    Measurable.of_eval fun i => (measurable_pi_apply _).comp (measurable_pi_apply _)
  have m2 : Measurable fun (G : Site m → TileField (100 * q)) t => φ t (G t) :=
    Measurable.of_eval fun t => (mφ t).comp (measurable_pi_apply t)
  have e : (Measure.pi fun t => μ.map (φ t)).map
      (fun ω i => ω (tileOf 100 q m i) ⟨i, rfl⟩) =
      (Measure.pi fun _ : Site m => μ).map (gluePot 100 q m 1) := by
    have e1 : gluePot 100 q m 1 =
        (fun (ω : ∀ t : Site m, {i // tileOf 100 q m i = t} → ℝ) i =>
          ω (tileOf 100 q m i) ⟨i, rfl⟩) ∘ fun G t => φ t (G t) := by
      funext G i
      simp only [gluePot, Real.sqrt_one, div_one, Function.comp_apply, φ]
    rw [e1, ← Measure.map_map m1 m2, Measure.pi_map_pi fun t => (mφ t).aemeasurable]
  rwa [e] at key

/-! ### Squares and tiles -/

/-- A point of the circle within the distance `K` of `c` is one of the `2K + 1` points that start
at `c - K`. -/
private theorem tileForms_circle {N : ℕ} [NeZero N] {K : ℕ} {c x : ZMod N}
    (h : cyclicDist c x ≤ K) : ∃ i < 2 * K + 1, c - (K : ZMod N) + (i : ZMod N) = x := by
  unfold cyclicDist at h
  rcases min_le_iff.1 h with h | h
  · refine ⟨K - (c - x).val, by omega, ?_⟩
    rw [Nat.cast_sub h, ZMod.natCast_zmod_val]
    ring
  · refine ⟨K + (x - c).val, by omega, ?_⟩
    rw [Nat.cast_add, ZMod.natCast_zmod_val]
    ring

/-- A site within the distance `K` of `c` lies on the square of side `2K + 1` about `c`. -/
private theorem tileForms_ball {N : ℕ} [NeZero N] {K : ℕ} {c x : Site N} (h : torusDist c x ≤ K) :
    x ∈ latBox (c.1 - (K : ZMod N), c.2 - (K : ZMod N)) (2 * K + 1) (2 * K + 1) := by
  obtain ⟨i, hi, e1⟩ := tileForms_circle (le_trans (le_max_left _ _) h)
  obtain ⟨j, hj, e2⟩ := tileForms_circle (le_trans (le_max_right _ _) h)
  exact Finset.mem_image.2 ⟨(i, j), Finset.mem_product.2
    ⟨Finset.mem_range.2 hi, Finset.mem_range.2 hj⟩, Prod.ext e1 e2⟩

/-- A run of at most `100` units of sites of one circle meets at most two tiles. -/
private theorem tileForms_coord {q m : ℕ} [NeZero q] [NeZero m] (a : ZMod (100 * m * q)) {i : ℕ}
    (hi : i < 100 * q) :
    (((a + (i : ZMod (100 * m * q))).val / (100 * q) : ℕ) : ZMod m) =
        ((a.val / (100 * q) : ℕ) : ZMod m) ∨
      (((a + (i : ZMod (100 * m * q))).val / (100 * q) : ℕ) : ZMod m) =
        ((a.val / (100 * q) : ℕ) : ZMod m) + 1 := by
  have hP : 0 < 100 * q := Nat.pos_of_neZero _
  have key (x : ℕ) : x % (100 * m * q) / (100 * q) = x / (100 * q) % m := by
    rw [show 100 * m * q = 100 * q * m by ring, Nat.mod_mul_right_div_self]
  have e : (a + (i : ZMod (100 * m * q))).val / (100 * q) = (a.val + i) / (100 * q) % m := by
    rw [ZMod.val_add, ZMod.val_natCast, Nat.add_mod_mod, key]
  rw [e, ZMod.natCast_mod]
  have h1 : a.val / (100 * q) ≤ (a.val + i) / (100 * q) :=
    Nat.div_le_div_right (Nat.le_add_right _ _)
  have h2 : (a.val + i) / (100 * q) ≤ a.val / (100 * q) + 1 := by
    rw [← Nat.add_div_right _ hP]
    exact Nat.div_le_div_right (by omega)
  rcases (show (a.val + i) / (100 * q) = a.val / (100 * q) ∨
      (a.val + i) / (100 * q) = a.val / (100 * q) + 1 by omega) with h | h
  · left
    rw [h]
  · right
    rw [h, Nat.cast_add_one]

/-- A square of side at most `100` units meets at most four tiles. -/
private theorem tileForms_tiles {q m : ℕ} [NeZero q] [NeZero m] (a : Site (100 * m * q)) {n : ℕ}
    (hn : n ≤ 100 * q) :
    ∃ T : Finset (Site m), T.card ≤ 4 ∧ ∀ x ∈ latBox a n n, tileOf 100 q m x ∈ T := by
  refine ⟨{((a.1.val / (100 * q) : ℕ) : ZMod m), ((a.1.val / (100 * q) : ℕ) : ZMod m) + 1} ×ˢ
    {((a.2.val / (100 * q) : ℕ) : ZMod m), ((a.2.val / (100 * q) : ℕ) : ZMod m) + 1}, ?_,
    fun x hx => ?_⟩
  · rw [Finset.card_product]
    exact Nat.mul_le_mul Finset.card_le_two Finset.card_le_two
  · obtain ⟨⟨i, j⟩, hij, rfl⟩ := Finset.mem_image.1 hx
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hij
    simp only [tileOf, Finset.mem_product, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨tileForms_coord a.1 (hij.1.trans_le hn), tileForms_coord a.2 (hij.2.trans_le hn)⟩

/-- An event that reads the potential on a square of side at most `100` units costs at most `3⁴`
times its Gaussian probability under a tile law, §8.5 [ss:proxy:5]. -/
private theorem tileForms_square {q m : ℕ} [NeZero q] [NeZero m]
    {ν : Measure (Site (100 * m * q) → ℝ)} [IsProbabilityMeasure ν]
    (hν : MeshTileLaw (tileOf 100 q m) ν) (a : Site (100 * m * q)) {n : ℕ} (hn : n ≤ 100 * q)
    {G : Set (Site (100 * m * q) → ℝ)} (hG : IsClosed G)
    (hloc : ∀ V V' : Site (100 * m * q) → ℝ, (∀ x ∈ latBox a n n, V x = V' x) → V ∈ G → V' ∈ G)
    {b : ℝ} (hb : Anderson2D.Grid.stdGauss (Site (100 * m * q)) Gᶜ ≤ ENNReal.ofReal b) :
    ν Gᶜ ≤ ENNReal.ofReal (81 * b) := by
  obtain ⟨T, hT, hTn⟩ := tileForms_tiles a hn
  have hm : MeasurableSet Gᶜ := hG.measurableSet.compl
  have key := meshTileLaw_replace hν T (F := Gᶜ.indicator 1) (measurable_one.indicator hm)
  have hin : ∀ g : Site (100 * m * q) → ℝ,
      ∫⁻ g', Gᶜ.indicator 1 (fun i => if tileOf 100 q m i ∈ T then g' i else g i)
        ∂Anderson2D.Grid.stdGauss (Site (100 * m * q)) =
          Anderson2D.Grid.stdGauss (Site (100 * m * q)) Gᶜ := by
    intro g
    rw [← lintegral_indicator_one hm]
    refine lintegral_congr fun g' => ?_
    have h : ∀ x ∈ latBox a n n, (if tileOf 100 q m x ∈ T then g' x else g x) = g' x :=
      fun x hx => ite_eq_left (hTn x hx)
    have hiff : (fun i => if tileOf 100 q m i ∈ T then g' i else g i) ∈ G ↔ g' ∈ G :=
      ⟨hloc _ _ h, hloc _ _ fun x hx => (h x hx).symm⟩
    by_cases hg : g' ∈ G
    · rw [Set.indicator_of_notMem (by simpa using hiff.2 hg),
        Set.indicator_of_notMem (by simpa using hg)]
    · rw [Set.indicator_of_mem (by simpa using mt hiff.1 hg),
        Set.indicator_of_mem (by simpa using hg)]
      rfl
  rw [lintegral_indicator_one hm] at key
  simp only [hin, lintegral_const, measure_univ, mul_one] at key
  refine key.trans ?_
  have h81 : (3 : ℝ≥0∞) ^ T.card ≤ 81 :=
    (pow_le_pow_right₀ (by norm_num) hT).trans (by norm_num)
  rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
  exact mul_le_mul' h81 hb

/-! ### The two events on one square -/

/-- A bound of one pairing with `V / h` is a closed condition on `V`. -/
private theorem tileForms_pair_closed {N : ℕ} [NeZero N] (h : ℝ) (f g : Site N → ℝ) (b : ℝ) :
    IsClosed {V : Site N → ℝ | |latPair h f (fun x => V x / h * g x)| ≤ b} :=
  isClosed_le (by unfold latPair; fun_prop) continuous_const

/-- The pairing of functions on a square reads the potential on the square only. -/
private theorem tileForms_pair_congr {N : ℕ} [NeZero N] {S : Finset (Site N)} {h : ℝ}
    {f g V V' : Site N → ℝ} (hf : SuppIn (S : Set (Site N)) f) (hV : ∀ x ∈ S, V x = V' x) :
    latPair h f (fun x => V x / h * g x) = latPair h f (fun x => V' x / h * g x) := by
  unfold latPair
  refine congrArg _ (Finset.sum_congr rfl fun x _ => ?_)
  by_cases hx : x ∈ S
  · simp only [hV x hx]
  · rw [hf x (by simpa using hx), zero_mul, zero_mul]

/-- The bound (60.1) [disp:well:1] on one square under a tile law. The function `B` of `ε` is the
coefficient of the mass. -/
private theorem tileForms_unit_square {q m : ℕ} [NeZero q] [NeZero m]
    {ν : Measure (Site (100 * m * q) → ℝ)} [IsProbabilityMeasure ν]
    (hν : MeshTileLaw (tileOf 100 q m) ν) (a : Site (100 * m * q)) {n : ℕ} (hn : n ≤ 100 * q)
    (h p : ℝ) (B : ℝ → ℝ)
    (hb : Anderson2D.Grid.stdGauss (Site (100 * m * q))
      {V | ¬ ∀ (f : Site (100 * m * q) → ℝ) (ε : ℝ),
        SuppIn (latBox a n n : Set (Site (100 * m * q))) f → 0 < ε →
        |latPair h f (fun x => V x / h * f x)| ≤ ε * latGrad f + B ε * latMass h f} ≤
      ENNReal.ofReal (Real.exp (-p))) :
    ν {V | ¬ ∀ (f : Site (100 * m * q) → ℝ) (ε : ℝ),
        SuppIn (latBox a n n : Set (Site (100 * m * q))) f → 0 < ε →
        |latPair h f (fun x => V x / h * f x)| ≤ ε * latGrad f + B ε * latMass h f} ≤
      ENNReal.ofReal (81 * Real.exp (-p)) := by
  refine tileForms_square hν a hn (G := {V | ∀ (f : Site (100 * m * q) → ℝ) (ε : ℝ),
    SuppIn (latBox a n n : Set (Site (100 * m * q))) f → 0 < ε →
    |latPair h f (fun x => V x / h * f x)| ≤ ε * latGrad f + B ε * latMass h f}) ?_ ?_ hb
  · have e : {V : Site (100 * m * q) → ℝ | ∀ (f : Site (100 * m * q) → ℝ) (ε : ℝ),
          SuppIn (latBox a n n : Set (Site (100 * m * q))) f → 0 < ε →
          |latPair h f (fun x => V x / h * f x)| ≤ ε * latGrad f + B ε * latMass h f} =
        ⋂ (f : Site (100 * m * q) → ℝ) (ε : ℝ)
          (_ : SuppIn (latBox a n n : Set (Site (100 * m * q))) f) (_ : 0 < ε),
          {V : Site (100 * m * q) → ℝ |
            |latPair h f (fun x => V x / h * f x)| ≤ ε * latGrad f + B ε * latMass h f} := by
      ext V
      simp only [Set.mem_iInter, Set.mem_ofPred_eq]
    rw [e]
    exact isClosed_iInter fun f => isClosed_iInter fun ε => isClosed_iInter fun _ =>
      isClosed_iInter fun _ => tileForms_pair_closed _ _ _ _
  · intro V V' hV hG f ε hf hε
    rw [← tileForms_pair_congr hf hV]
    exact hG f ε hf hε

/-- The bilinear bound on one square under a tile law. The function `W` is the right side. -/
private theorem tileForms_side_square {q m : ℕ} [NeZero q] [NeZero m]
    {ν : Measure (Site (100 * m * q) → ℝ)} [IsProbabilityMeasure ν]
    (hν : MeshTileLaw (tileOf 100 q m) ν) (a : Site (100 * m * q)) {n : ℕ} (hn : n ≤ 100 * q)
    (h p : ℝ) (W : (Site (100 * m * q) → ℝ) → (Site (100 * m * q) → ℝ) → ℝ)
    (hb : Anderson2D.Grid.stdGauss (Site (100 * m * q))
      {V | ¬ ∀ f g : Site (100 * m * q) → ℝ,
        SuppIn (latBox a n n : Set (Site (100 * m * q))) f →
        SuppIn (latBox a n n : Set (Site (100 * m * q))) g →
        |latPair h f (fun x => V x / h * g x)| ≤ W f g} ≤ ENNReal.ofReal (Real.exp (-p))) :
    ν {V | ¬ ∀ f g : Site (100 * m * q) → ℝ,
        SuppIn (latBox a n n : Set (Site (100 * m * q))) f →
        SuppIn (latBox a n n : Set (Site (100 * m * q))) g →
        |latPair h f (fun x => V x / h * g x)| ≤ W f g} ≤
      ENNReal.ofReal (81 * Real.exp (-p)) := by
  refine tileForms_square hν a hn (G := {V | ∀ f g : Site (100 * m * q) → ℝ,
    SuppIn (latBox a n n : Set (Site (100 * m * q))) f →
    SuppIn (latBox a n n : Set (Site (100 * m * q))) g →
    |latPair h f (fun x => V x / h * g x)| ≤ W f g}) ?_ ?_ hb
  · have e : {V : Site (100 * m * q) → ℝ | ∀ f g : Site (100 * m * q) → ℝ,
          SuppIn (latBox a n n : Set (Site (100 * m * q))) f →
          SuppIn (latBox a n n : Set (Site (100 * m * q))) g →
          |latPair h f (fun x => V x / h * g x)| ≤ W f g} =
        ⋂ (f : Site (100 * m * q) → ℝ) (g : Site (100 * m * q) → ℝ)
          (_ : SuppIn (latBox a n n : Set (Site (100 * m * q))) f)
          (_ : SuppIn (latBox a n n : Set (Site (100 * m * q))) g),
          {V : Site (100 * m * q) → ℝ | |latPair h f (fun x => V x / h * g x)| ≤ W f g} := by
      ext V
      simp only [Set.mem_iInter, Set.mem_ofPred_eq]
    rw [e]
    exact isClosed_iInter fun f => isClosed_iInter fun g => isClosed_iInter fun _ =>
      isClosed_iInter fun _ => tileForms_pair_closed _ _ _ _
  · intro V V' hV hG f g hf hg
    rw [← tileForms_pair_congr hf hV]
    exact hG f g hf hg

/-! ### The assembly of the unit bound -/

/-- The bounds on the squares of a partition of unity give the bound (60.1) [disp:well:1] on the
periodic square. -/
private theorem tileForms_unit_sum {N q : ℕ} [NeZero N] (hq : 1 ≤ q) {θ : Site N → Site N → ℝ}
    {S : Finset (Site N)} (hsq : ∀ x, ∑ c ∈ S, θ c x ^ 2 = 1)
    (hstep : ∀ x e : Site N, e = (1, 0) ∨ e = (0, 1) →
      ∑ c ∈ S, (θ c x - θ c (x + e)) ^ 2 ≤ (Real.pi / q) ^ 2)
    {h ε B : ℝ} (hqh : 1 ≤ q * h) (hε : 0 < ε) (V f : Site N → ℝ)
    (hb : ∀ c ∈ S, |latPair h (fun x => θ c x * f x) (fun x => V x / h * (θ c x * f x))| ≤
      ε / 2 * latGrad (fun x => θ c x * f x) + B * latMass h (fun x => θ c x * f x)) :
    |latPair h f (fun x => V x / h * f x)| ≤
      ε * latGrad f + (2 * Real.pi ^ 2 * ε + B) * latMass h f := by
  have hM : ∑ c ∈ S, latMass h (fun x => θ c x * f x) = latMass h f := by
    simp only [latMass, ← Finset.mul_sum]
    refine congrArg _ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [mul_pow, ← Finset.sum_mul, hsq x, one_mul]
  have hG : ∑ c ∈ S, latGrad (fun x => θ c x * f x) ≤
      2 * latGrad f + 4 * (Real.pi / q) ^ 2 * ∑ x, f x ^ 2 := by
    have hone : ∀ x e : Site N, e = (1, 0) ∨ e = (0, 1) →
        ∑ c ∈ S, (θ c (x + e) * f (x + e) - θ c x * f x) ^ 2 ≤
          2 * (f (x + e) - f x) ^ 2 + 2 * (Real.pi / q) ^ 2 * f x ^ 2 := by
      intro x e he
      have h1 : ∑ c ∈ S, (θ c (x + e) * f (x + e) - θ c x * f x) ^ 2 ≤
          ∑ c ∈ S, (2 * ((f (x + e) - f x) ^ 2 * θ c (x + e) ^ 2) +
            2 * (f x ^ 2 * (θ c x - θ c (x + e)) ^ 2)) := by
        refine Finset.sum_le_sum fun c _ => ?_
        have h2 := add_sq_le (a := θ c (x + e) * (f (x + e) - f x))
          (b := f x * (θ c (x + e) - θ c x))
        have e1 : θ c (x + e) * f (x + e) - θ c x * f x =
            θ c (x + e) * (f (x + e) - f x) + f x * (θ c (x + e) - θ c x) := by ring
        rw [e1]
        refine h2.trans (le_of_eq ?_)
        ring
      refine h1.trans ?_
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
        ← Finset.mul_sum, hsq, mul_one]
      have h3 := mul_le_mul_of_nonneg_left (hstep x e he) (sq_nonneg (f x))
      linarith
    unfold latGrad
    rw [Finset.sum_comm, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [Finset.sum_add_distrib]
    have h1 := hone x (1, 0) (Or.inl rfl)
    have h2 := hone x (0, 1) (Or.inr rfl)
    linarith
  have hC : latPair h f (fun x => V x / h * f x) =
      ∑ c ∈ S, latPair h (fun x => θ c x * f x) (fun x => V x / h * (θ c x * f x)) := by
    simp only [latPair, ← Finset.mul_sum]
    refine congrArg _ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    calc f x * (V x / h * f x) = (∑ c ∈ S, θ c x ^ 2) * (f x * (V x / h * f x)) := by
          rw [hsq x, one_mul]
      _ = _ := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun c _ => by ring
  have h1 : |latPair h f (fun x => V x / h * f x)| ≤
      ε / 2 * (∑ c ∈ S, latGrad (fun x => θ c x * f x)) + B * latMass h f := by
    rw [hC, ← hM, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hb)
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have h2 : (Real.pi / q) ^ 2 * ∑ x, f x ^ 2 ≤ Real.pi ^ 2 * latMass h f := by
    have h3 : 1 ≤ ((q : ℝ) * h) ^ 2 := one_le_pow₀ hqh
    have h4 : (Real.pi / q) ^ 2 ≤ Real.pi ^ 2 * h ^ 2 := by
      rw [div_pow, div_le_iff₀ (by positivity)]
      have := mul_le_mul_of_nonneg_left h3 (sq_nonneg Real.pi)
      nlinarith
    unfold latMass
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right h4 (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have h5 := mul_le_mul_of_nonneg_left hG (show 0 ≤ ε / 2 by positivity)
  have h6 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 2 * ε by positivity)
  nlinarith

/-- Neighbouring sites are joined by the hopping matrix. -/
private theorem tileForms_hop {N : ℕ} [NeZero N] (x e : Site N) (he : e = (1, 0) ∨ e = (0, 1)) :
    hopping N x (x + e) ≠ 0 := by
  intro h
  have h' := congrArg Complex.re h
  rcases he with rfl | rfl <;>
  · simp only [hopping, Matrix.of_apply, Complex.add_re, apply_ite Complex.re, Complex.one_re,
      Complex.zero_re, ite_true] at h'
    split_ifs at h' <;> norm_num at h'

/-- The coefficient of the mass in the sum of the bounds on the squares is at most `C κ² / ε`,
(60.1) [disp:well:1]. -/
private theorem tileForms_coef {C₀ C P κ ε s : ℝ} (hC₀ : 0 < C₀) (hC : 20 + 9 * C₀ ≤ C)
    (hP1 : 1 ≤ P) (hP2 : P ≤ 2 * κ) (hκ : 2 ≤ κ) (hs : 1 ≤ s) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    2 * Real.pi ^ 2 * ε + C₀ * (P ^ 2 / (ε / 2) + P / s) ≤ C * κ ^ 2 / ε := by
  have h1 : κ ^ 2 ≤ κ ^ 2 / ε := le_div_self (sq_nonneg _) hε hε1
  have h2 : (1 : ℝ) ≤ κ ^ 2 := one_le_pow₀ (by linarith)
  have h3 : P / s ≤ κ ^ 2 := by
    have h4 : 2 * κ ≤ κ ^ 2 := by
      rw [sq]
      exact mul_le_mul_of_nonneg_right hκ (by linarith)
    exact (div_le_self (by linarith) hs).trans (hP2.trans h4)
  have h5 : P ^ 2 / (ε / 2) ≤ 8 * (κ ^ 2 / ε) := by
    have h6 : P ^ 2 ≤ (2 * κ) ^ 2 := pow_le_pow_left₀ (by linarith) hP2 2
    rw [show P ^ 2 / (ε / 2) = 2 * P ^ 2 / ε by field_simp,
      show 8 * (κ ^ 2 / ε) = 8 * κ ^ 2 / ε by ring]
    refine div_le_div_of_nonneg_right ?_ hε.le
    linarith [show (2 * κ) ^ 2 = 4 * κ ^ 2 by ring]
  have h7 : C₀ * (P ^ 2 / (ε / 2) + P / s) ≤ C₀ * (9 * (κ ^ 2 / ε)) := by
    refine mul_le_mul_of_nonneg_left ?_ hC₀.le
    linarith [h3.trans h1]
  have hpi : Real.pi ^ 2 ≤ 10 := by
    have := pow_le_pow_left₀ Real.pi_pos.le Real.pi_lt_d2.le 2
    refine this.trans (by norm_num)
  have h8 : 2 * Real.pi ^ 2 * ε ≤ 20 * (κ ^ 2 / ε) := by
    have h9 : 2 * Real.pi ^ 2 * ε ≤ 2 * Real.pi ^ 2 :=
      mul_le_of_le_one_right (by positivity) hε1
    have h10 : (1 : ℝ) ≤ κ ^ 2 / ε := h2.trans h1
    linarith
  have h11 := mul_le_mul_of_nonneg_right hC (show 0 ≤ κ ^ 2 / ε by positivity)
  rw [mul_div_assoc]
  linarith [show (20 + 9 * C₀) * (κ ^ 2 / ε) = 20 * (κ ^ 2 / ε) + C₀ * (9 * (κ ^ 2 / ε)) by ring]

/-! ### The event and its consequences -/

/-- The bounds of §62.1 [ss:point-bridge:1] hold for independent tiles of `100` units, each of
density at most `3/2`, outside a probability `C (R² + |X|) e^{-p}` with `R = 100 m`, at the size
`κ = 1 + log q + p`. -/
theorem form_event : ∃ C : ℝ, 0 < C ∧ ∀ (q m : ℕ) [NeZero q] [NeZero m] (h r p : ℝ)
    (X : Finset (Site (100 * m * q))) (μ : Measure (TileField (100 * q))), IsProbabilityMeasure μ →
    μ ≤ ENNReal.ofReal (3 / 2) • tileGauss (100 * q) → 0 < h → 1 ≤ q * h → q * h ≤ 2 → h ≤ r →
    r ≤ 1 → 1 ≤ p →
      (Measure.pi fun _ : Site m => μ)
        {w | ¬ FormGood h r (1 + Real.log q + p) C X (gluePot 100 q m 1 w)} ≤
        ENNReal.ofReal (C * (((100 * m : ℕ) : ℝ) ^ 2 + X.card) * Real.exp (-p)) := by
  obtain ⟨C₀, hC₀, H₀⟩ := Well.crude_form
  obtain ⟨C₁, hC₁, H₁⟩ := Well.crude_form_side
  refine ⟨100 + 10 * C₀ + 10 * C₁, by positivity,
    fun q m _ _ h r p X μ hμp hμ hh hqh _ hhr hr1 hp => ?_⟩
  have hq : 1 ≤ q := Nat.pos_of_neZero q
  have hm : 1 ≤ m := Nat.pos_of_neZero m
  have hqN : 100 * q ≤ 100 * m * q := Nat.mul_le_mul_right q (by omega)
  have hlq : 0 ≤ Real.log q := Real.log_natCast_nonneg q
  set κ := 1 + Real.log q + p with hκ
  have hκ2 : 2 ≤ κ := by linarith
  -- the logarithmic factor of a square of side at most `5q` sites
  have hside : ∀ n : ℕ, 1 ≤ n → n ≤ 5 * q →
      1 ≤ 1 + Real.log n + p ∧ 1 + Real.log n + p ≤ 2 * κ := by
    intro n hn1 hn5
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
    have h5 : Real.log 5 ≤ 2 := by
      rw [Real.log_le_iff_le_exp (by norm_num)]
      have := Real.quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num)
      linarith
    have h6 : Real.log n ≤ Real.log 5 + Real.log q := by
      rw [← Real.log_mul (by norm_num) (by positivity)]
      exact Real.log_le_log hn0 (by exact_mod_cast hn5)
    have h7 : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn1)
    exact ⟨by linarith, by linarith⟩
  have := hμp
  set ν := (Measure.pi fun _ : Site m => μ).map (gluePot 100 q m 1) with hν
  have hνl : MeshTileLaw (tileOf 100 q m) ν := tileForms_law hμp hμ
  have hνp : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff (tileForms_glue_meas q m).aemeasurable).2 inferInstance
  refine (Measure.le_map_apply (tileForms_glue_meas q m).aemeasurable
    {V | ¬ FormGood h r κ (100 + 10 * C₀ + 10 * C₁) X V}).trans ?_
  obtain ⟨θ, -, hsupp, hsq, hstep⟩ := torusHats (l := 100 * m * q) (a := q) hq (by omega)
  -- the squares of the partition of unity
  set nU := 2 * q + 1 with hnU
  have hnU1 : 1 ≤ nU := by omega
  have hnU5 : nU ≤ 5 * q := by omega
  set BU : ℝ → ℝ := fun ε => C₀ * ((1 + Real.log nU + p) ^ 2 / ε +
    (1 + Real.log nU + p) / (h * nU)) with hBU
  set corner : ℕ → Site (100 * m * q) → Site (100 * m * q) := fun K c =>
    (c.1 - (K : ZMod (100 * m * q)), c.2 - (K : ZMod (100 * m * q))) with hcorner
  have hU : ∀ c : Site (100 * m * q),
      ν {V | ¬ ∀ (f : Site (100 * m * q) → ℝ) (ε : ℝ),
        SuppIn (latBox (corner q c) nU nU : Set (Site (100 * m * q))) f → 0 < ε →
        |latPair h f (fun x => V x / h * f x)| ≤ ε * latGrad f + BU ε * latMass h f} ≤
      ENNReal.ofReal (81 * Real.exp (-p)) := fun c =>
    tileForms_unit_square hνl (corner q c) (by omega) h p BU
      (H₀ (100 * m * q) (corner q c) nU h p hnU1 (by omega) hh hp)
  -- the squares about the contacts
  set K := ⌊2 * r / h⌋₊ with hK
  have h2r : (2 : ℝ) ≤ 2 * r / h := by
    rw [le_div_iff₀ hh]
    linarith
  have hr0 : 0 < r := lt_of_lt_of_le hh hhr
  have hKle : (K : ℝ) * h ≤ 2 * r := by
    have := Nat.floor_le (show 0 ≤ 2 * r / h by positivity)
    rwa [← hK, le_div_iff₀ hh] at this
  have hKlt : 2 * r < (K + 1) * h := by
    have := Nat.lt_floor_add_one (2 * r / h)
    rwa [← hK, div_lt_iff₀ hh] at this
  set nD := 2 * K + 1 with hnD
  have hnD1 : 1 ≤ nD := by omega
  have hnDc : (nD : ℝ) = 2 * K + 1 := by rw [hnD]; push_cast; ring
  have hhn5 : h * nD ≤ 5 * r := by
    rw [hnDc]
    linarith
  have hhnr : r ≤ h * nD := by
    rw [hnDc]
    linarith
  have hnD5 : nD ≤ 5 * q := by
    have h1 : (nD : ℝ) ≤ nD * (q * h) := le_mul_of_one_le_right (by positivity) hqh
    have h2 : (nD : ℝ) * (q * h) = q * (h * nD) := by ring
    have h3 : (q : ℝ) * (h * nD) ≤ q * 5 :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h4 : (nD : ℝ) ≤ 5 * q := by linarith
    exact_mod_cast h4
  set WD : (Site (100 * m * q) → ℝ) → (Site (100 * m * q) → ℝ) → ℝ := fun f g =>
    C₁ * (h * nD) * (1 + Real.log nD + p) *
      (Real.sqrt (latGrad f + ((h * nD) ^ 2)⁻¹ * latMass h f) *
        Real.sqrt (latGrad g + ((h * nD) ^ 2)⁻¹ * latMass h g)) with hWD
  have hD : ∀ x : Site (100 * m * q),
      ν {V | ¬ ∀ f g : Site (100 * m * q) → ℝ,
        SuppIn (latBox (corner K x) nD nD : Set (Site (100 * m * q))) f →
        SuppIn (latBox (corner K x) nD nD : Set (Site (100 * m * q))) g →
        |latPair h f (fun x => V x / h * g x)| ≤ WD f g} ≤
      ENNReal.ofReal (81 * Real.exp (-p)) := fun x =>
    tileForms_side_square hνl (corner K x) (by omega) h p WD
      (H₁ (100 * m * q) (corner K x) nD h p hnD1 (by omega) hh hp)
  -- the event is covered by the bad events of the squares
  have hcover : {V | ¬ FormGood h r κ (100 + 10 * C₀ + 10 * C₁) X V} ⊆
      (⋃ c ∈ hatNodes (100 * m * q) q, {V | ¬ ∀ (f : Site (100 * m * q) → ℝ) (ε : ℝ),
        SuppIn (latBox (corner q c) nU nU : Set (Site (100 * m * q))) f → 0 < ε →
        |latPair h f (fun x => V x / h * f x)| ≤ ε * latGrad f + BU ε * latMass h f}) ∪
      ⋃ x ∈ X, {V | ¬ ∀ f g : Site (100 * m * q) → ℝ,
        SuppIn (latBox (corner K x) nD nD : Set (Site (100 * m * q))) f →
        SuppIn (latBox (corner K x) nD nD : Set (Site (100 * m * q))) g →
        |latPair h f (fun x => V x / h * g x)| ≤ WD f g} := by
    intro V hV
    by_contra hc
    simp only [Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq, not_or, not_exists, not_not] at hc
    obtain ⟨hcU, hcD⟩ := hc
    refine hV ⟨fun f ε hε hε1 => ?_, fun x hx f g hf hg => ?_⟩
    · have hnUc : (nU : ℝ) = 2 * q + 1 := by rw [hnU]; push_cast; ring
      have hhnU : 1 ≤ h * nU := by
        have e : h * nU = 2 * (q * h) + h := by rw [hnUc]; ring
        linarith
      have hstep' : ∀ x e : Site (100 * m * q), e = (1, 0) ∨ e = (0, 1) →
          ∑ c ∈ hatNodes (100 * m * q) q, (θ c x - θ c (x + e)) ^ 2 ≤ (Real.pi / q) ^ 2 :=
        fun x e he => (hstep x (x + e) (tileForms_hop x e he)).1
      have hb : ∀ c ∈ hatNodes (100 * m * q) q,
          |latPair h (fun x => θ c x * f x) (fun x => V x / h * (θ c x * f x))| ≤
            ε / 2 * latGrad (fun x => θ c x * f x) +
              BU (ε / 2) * latMass h (fun x => θ c x * f x) := by
        intro c hc
        refine hcU c hc (fun x => θ c x * f x) (ε / 2) (fun x hx => ?_) (by positivity)
        have h0 : θ c x = 0 := by
          by_contra hne
          have h1 := (hsupp c x hne).le
          have h2 : torusDist c x = torusDist x c := by
            simp only [torusDist, cyclicDist, min_comm]
          exact hx (tileForms_ball (h2 ▸ h1))
        simp only [h0, zero_mul]
      have h1 := tileForms_unit_sum hq hsq hstep' hqh hε V f hb
      obtain ⟨hP1, hP2⟩ := hside nU hnU1 hnU5
      have h2 : 2 * Real.pi ^ 2 * ε + BU (ε / 2) ≤
          (100 + 10 * C₀ + 10 * C₁) * κ ^ 2 / ε :=
        tileForms_coef hC₀ (by linarith) hP1 hP2 hκ2 hhnU hε hε1
      have hM : 0 ≤ latMass h f := by unfold latMass; positivity
      have h3 := mul_le_mul_of_nonneg_right h2 hM
      linarith
    · have hsub : ∀ u : Site (100 * m * q) → ℝ,
          SuppIn {z | (torusDist x z : ℝ) ≤ 2 * r / h} u →
          SuppIn (latBox (corner K x) nD nD : Set (Site (100 * m * q))) u := by
        intro u hu z hz
        refine hu z fun hzd => hz ?_
        exact tileForms_ball (Nat.le_floor hzd)
      refine (hcD x hx f g (hsub f hf) (hsub g hg)).trans ?_
      obtain ⟨hP1, hP2⟩ := hside nD hnD1 hnD5
      have hM (u : Site (100 * m * q) → ℝ) : 0 ≤ latMass h u := by unfold latMass; positivity
      have hsqrt (u : Site (100 * m * q) → ℝ) :
          Real.sqrt (latGrad u + ((h * nD) ^ 2)⁻¹ * latMass h u) ≤
            Real.sqrt (latGrad u + (r ^ 2)⁻¹ * latMass h u) := by
        refine Real.sqrt_le_sqrt (add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ (hM u)))
        exact inv_anti₀ (by positivity) (pow_le_pow_left₀ hr0.le hhnr 2)
      have hcoef : C₁ * (h * nD) * (1 + Real.log nD + p) ≤
          (100 + 10 * C₀ + 10 * C₁) * r * κ := by
        have h1 : C₁ * (h * nD) * (1 + Real.log nD + p) ≤ C₁ * (5 * r) * (2 * κ) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left hhn5 hC₁.le) hP2 (by linarith) ?_
          positivity
        have h2 : C₁ * (5 * r) * (2 * κ) = (10 * C₁) * (r * κ) := by ring
        have h3 := mul_le_mul_of_nonneg_right
          (show 10 * C₁ ≤ 100 + 10 * C₀ + 10 * C₁ by linarith)
          (show 0 ≤ r * κ by positivity)
        linarith
      exact mul_le_mul hcoef (mul_le_mul (hsqrt f) (hsqrt g) (Real.sqrt_nonneg _)
        (Real.sqrt_nonneg _)) (by positivity) (by positivity)
  -- the union bound
  have hcard : ((hatNodes (100 * m * q) q).card : ℝ) ≤ ((100 * m : ℕ) : ℝ) ^ 2 := by
    have h1 : hatNum (100 * m * q) q = 100 * m := by
      unfold hatNum
      have e : 100 * m * q + q - 1 = (q - 1) + q * (100 * m) := by
        rw [mul_comm q (100 * m)]
        omega
      rw [e, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega), zero_add]
    have h2 : (hatNodes (100 * m * q) q).card ≤ (100 * m) * (100 * m) := by
      refine Finset.card_image_le.trans ?_
      rw [Finset.card_product, Finset.card_range, h1]
    rw [sq]
    exact_mod_cast h2
  refine (measure_mono hcover).trans ((measure_union_le _ _).trans ?_)
  have h1 := (measure_biUnion_finset_le (μ := ν) (hatNodes (100 * m * q) q) _).trans
    (Finset.sum_le_sum fun c (_ : c ∈ hatNodes (100 * m * q) q) => hU c)
  have h2 := (measure_biUnion_finset_le (μ := ν) X _).trans
    (Finset.sum_le_sum fun x (_ : x ∈ X) => hD x)
  refine (add_le_add h1 h2).trans ?_
  rw [Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast (n := X.card),
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h3 := mul_le_mul_of_nonneg_right hcard (show 0 ≤ 81 * Real.exp (-p) by positivity)
  have h4 : (81 : ℝ) ≤ 100 + 10 * C₀ + 10 * C₁ := by linarith
  have h5 := mul_le_mul_of_nonneg_right h4 (show 0 ≤ (((100 * m : ℕ) : ℝ) ^ 2 + X.card) *
    Real.exp (-p) by positivity)
  linear_combination h3 + h5

/-- The form of `D + β`, `D = L_h + d - V/h`, is at least a quarter of the squared `H¹` norm for
`β ≥ C κ²`, §62.1 [ss:point-bridge:1]. -/
theorem form_coercive {N : ℕ} [NeZero N] {h r κ C d β : ℝ} {X : Finset (Site N)} {V : Site N → ℝ}
    (H : FormGood h r κ C X V) (hκ : 1 ≤ κ) (hd : -κ ^ 2 ≤ d) (hβ : (4 * C + 2) * κ ^ 2 ≤ β)
    (f : Site N → ℝ) :
    1 / 4 * latH1 h f ≤
      latGrad f + (d + β) * latMass h f - latPair h f (fun x => V x / h * f x) := by
  have hG : ∀ u : Site N → ℝ, 0 ≤ latGrad u := fun u =>
    Finset.sum_nonneg fun _ _ => by positivity
  have hM : ∀ u : Site N → ℝ, 0 ≤ latMass h u := fun u => by unfold latMass; positivity
  unfold latH1
  rcases eq_or_ne h 0 with h0 | h0
  · have e1 : ∀ u : Site N → ℝ, latMass h u = 0 := fun u => by simp [latMass, h0]
    have e2 : latPair h f (fun x => V x / h * f x) = 0 := by simp [latPair, h0]
    rw [e1, e2]
    linarith [hG f]
  · -- a constant function shows that `C` is not negative
    have hC : 0 ≤ C := by
      have h1 := H.unit (fun _ => 1) (1 / 2) (by norm_num) (by norm_num)
      have e1 : latGrad (fun _ : Site N => (1 : ℝ)) = 0 := by simp [latGrad]
      have e2 : 0 < latMass h (fun _ : Site N => (1 : ℝ)) := by
        have hN : (0 : ℝ) < Fintype.card (Site N) := by exact_mod_cast Fintype.card_pos
        simp only [latMass, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
        have := sq_pos_of_ne_zero h0
        positivity
      rw [e1, mul_zero, zero_add] at h1
      have h2 := nonneg_of_mul_nonneg_left (le_trans (abs_nonneg _) h1) e2
      have hκ0 : 0 < κ ^ 2 := by positivity
      have e3 : C * κ ^ 2 / (1 / 2) = C * (2 * κ ^ 2) := by ring
      rw [e3] at h2
      exact nonneg_of_mul_nonneg_left h2 (by positivity)
    have h1 := (le_abs_self _).trans (H.unit f (1 / 2) (by norm_num) (by norm_num))
    have e3 : C * κ ^ 2 / (1 / 2) = 2 * C * κ ^ 2 := by ring
    rw [e3] at h1
    have h2 : 1 ≤ κ ^ 2 := one_le_pow₀ hκ
    have h3 : (2 * C + 1) * κ ^ 2 ≤ d + β - 2 * C * κ ^ 2 := by linarith
    have h4 : 1 ≤ (2 * C + 1) * κ ^ 2 := by
      have := mul_le_mul (show (1 : ℝ) ≤ 2 * C + 1 by linarith) h2 zero_le_one (by linarith)
      linarith
    have h5 := mul_le_mul_of_nonneg_right (h4.trans h3) (hM f)
    nlinarith [hG f, hM f]

/-! ### The inverse from the dual of `H¹` -/

/-- The pairing of two vectors through the coefficients in an orthonormal basis. -/
private theorem tileForms_parseval {ι : Type*} [Fintype ι]
    (e : OrthonormalBasis ι ℝ (EuclideanSpace ℝ ι)) (x y : ι → ℝ) :
    x ⬝ᵥ y = ∑ i, (⇑(e i) ⬝ᵥ x) * (⇑(e i) ⬝ᵥ y) := by
  have h := e.sum_inner_mul_inner (WithLp.toLp 2 x) (WithLp.toLp 2 y)
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at h
  rw [dotProduct_comm x y, ← h]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [dotProduct_comm y]

/-- `D⁻¹` from the dual of `H¹` to `H¹`, §62.1 [ss:point-bridge:1], for `B = h² D`: if `D + β` is
coercive and `‖D⁻¹‖ ≤ Γ`, then two functionals of dual norms `T` and `T'` are paired by `B⁻¹` with
at most `4 (1 + β Γ) T T'`. -/
theorem inverse_dual {N : ℕ} [NeZero N] {h β Γ T T' : ℝ} {B : Matrix (Site N) (Site N) ℝ}
    (hh : 0 < h) (hβ : 0 ≤ β) (hB : Bᵀ = B) (hu : IsUnit B.det) (hΓ : h ^ 2 * ‖B⁻¹‖ ≤ Γ)
    (hc : ∀ f : Site N → ℝ, 1 / 4 * latH1 h f ≤ f ⬝ᵥ B *ᵥ f + β * latMass h f)
    {F F' : Site N → ℝ} (hF : ∀ g : Site N → ℝ, |g ⬝ᵥ F| ≤ T * Real.sqrt (latH1 h g))
    (hF' : ∀ g : Site N → ℝ, |g ⬝ᵥ F'| ≤ T' * Real.sqrt (latH1 h g)) :
    |F ⬝ᵥ B⁻¹ *ᵥ F'| ≤ 4 * (1 + β * Γ) * (T * T') := by
  have hH : B.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, hB]
  set e := hH.eigenvectorBasis with he
  set l := hH.eigenvalues with hl
  have hmul : ∀ i, B *ᵥ ⇑(e i) = l i • ⇑(e i) := fun i => hH.mulVec_eigenvectorBasis i
  -- the coefficients of `B u`
  have hco : ∀ i (u : Site N → ℝ), ⇑(e i) ⬝ᵥ (B *ᵥ u) = l i * (⇑(e i) ⬝ᵥ u) := by
    intro i u
    rw [dotProduct_mulVec, ← mulVec_transpose, hB, hmul, smul_dotProduct, smul_eq_mul]
  have hone : ∀ i j, ⇑(e j) ⬝ᵥ ⇑(e i) = if j = i then 1 else 0 := by
    intro i j
    have h1 := orthonormal_iff_ite.1 e.orthonormal i j
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at h1
    rw [h1]
    simp only [eq_comm]
  have hsq : ∀ u : Site N → ℝ, latMass h u = h ^ 2 * ∑ i, (⇑(e i) ⬝ᵥ u) ^ 2 := by
    intro u
    have h1 := tileForms_parseval e u u
    unfold latMass
    refine congrArg _ ?_
    simp only [sq]
    exact h1
  -- the shifted eigenvalues are positive
  have hμ : ∀ i, 0 < l i + β * h ^ 2 := by
    intro i
    have h1 := hc ⇑(e i)
    have h2 : ⇑(e i) ⬝ᵥ ⇑(e i) = 1 := by rw [hone, ite_eq_left rfl]
    have h3 : latMass h ⇑(e i) = h ^ 2 := by
      have : ∑ x, (e i) x ^ 2 = 1 := by
        simp only [sq]
        exact h2
      rw [latMass, this, mul_one]
    have h4 : 0 ≤ latGrad ⇑(e i) := Finset.sum_nonneg fun _ _ => by positivity
    rw [hmul, dotProduct_smul, h2, smul_eq_mul, mul_one, h3, latH1, h3] at h1
    have h5 : 0 < h ^ 2 := pow_pos hh 2
    linarith
  -- the eigenvalues are not zero and their inverses are bounded by the norm of `B⁻¹`
  have hl0 : ∀ i, l i ≠ 0 := by
    have h1 : B.det ≠ 0 := hu.ne_zero
    rw [hH.det_eq_prod_eigenvalues] at h1
    intro i hi
    refine h1 (Finset.prod_eq_zero (Finset.mem_univ i) ?_)
    change (RCLike.ofReal (l i) : ℝ) = 0
    rw [hi, RCLike.ofReal_zero]
  have hinv : ∀ i, |(l i)⁻¹| ≤ ‖B⁻¹‖ := by
    intro i
    have h1 : B⁻¹ *ᵥ (B *ᵥ ⇑(e i)) = ⇑(e i) := by
      rw [mulVec_mulVec, nonsing_inv_mul _ hu, one_mulVec]
    rw [hmul, mulVec_smul] at h1
    have h2 : B⁻¹ *ᵥ ⇑(e i) = (l i)⁻¹ • ⇑(e i) := (eq_inv_smul_iff₀ (hl0 i)).2 h1
    have h3 := Matrix.l2_opNorm_mulVec B⁻¹ (e i)
    rw [h2] at h3
    have h4 : (EuclideanSpace.equiv (Site N) ℝ).symm ((l i)⁻¹ • ⇑(e i)) = (l i)⁻¹ • e i := by
      rw [map_smul]
      rfl
    rw [h4, norm_smul, e.orthonormal.1 i, mul_one, mul_one, Real.norm_eq_abs] at h3
    exact h3
  have hΓ0 : 0 ≤ Γ := le_trans (by positivity) hΓ
  have hfac : ∀ i, |(l i)⁻¹| ≤ (1 + β * Γ) / (l i + β * h ^ 2) := by
    intro i
    rw [le_div_iff₀ (hμ i), abs_inv]
    have h0 : 0 < |l i| := abs_pos.2 (hl0 i)
    have h1 : l i + β * h ^ 2 ≤ |l i| + β * h ^ 2 := by linarith [le_abs_self (l i)]
    have h2 : |l i|⁻¹ * (|l i| + β * h ^ 2) = 1 + β * (h ^ 2 * |(l i)⁻¹|) := by
      rw [abs_inv, mul_add, inv_mul_cancel₀ h0.ne']
      ring
    have h3 : h ^ 2 * |(l i)⁻¹| ≤ Γ :=
      (mul_le_mul_of_nonneg_left (hinv i) (sq_nonneg h)).trans hΓ
    refine (mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 h0.le)).trans ?_
    rw [h2]
    linarith [mul_le_mul_of_nonneg_left h3 hβ]
  -- the energy of the inverse of the coercive matrix
  have henergy : ∀ (G : Site N → ℝ) (S : ℝ),
      (∀ g : Site N → ℝ, |g ⬝ᵥ G| ≤ S * Real.sqrt (latH1 h g)) →
      0 ≤ S ∧ ∑ i, (⇑(e i) ⬝ᵥ G) ^ 2 / (l i + β * h ^ 2) ≤ 4 * S ^ 2 := by
    intro G S hG
    have hS : 0 ≤ S := by
      have h1 := (abs_nonneg _).trans (hG fun _ => 1)
      have h2 : 0 < latH1 h (fun _ : Site N => (1 : ℝ)) := by
        have hN : (0 : ℝ) < Fintype.card (Site N) := by exact_mod_cast Fintype.card_pos
        have e1 : latGrad (fun _ : Site N => (1 : ℝ)) = 0 := by simp [latGrad]
        rw [latH1, e1, add_zero]
        simp only [latMass, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
        have := pow_pos hh 2
        positivity
      exact nonneg_of_mul_nonneg_left h1 (Real.sqrt_pos.2 h2)
    refine ⟨hS, ?_⟩
    set v : Site N → ℝ := ∑ i, ((⇑(e i) ⬝ᵥ G) / (l i + β * h ^ 2)) • ⇑(e i) with hv
    have hcv : ∀ j, ⇑(e j) ⬝ᵥ v = (⇑(e j) ⬝ᵥ G) / (l j + β * h ^ 2) := by
      intro j
      rw [hv, dotProduct_sum]
      simp only [dotProduct_smul, hone, smul_eq_mul, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_ite_eq Finset.univ j, ite_eq_left (Finset.mem_univ j)]
    set E := ∑ i, (⇑(e i) ⬝ᵥ G) ^ 2 / (l i + β * h ^ 2) with hE
    have hvG : v ⬝ᵥ G = E := by
      rw [tileForms_parseval e v G]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hcv]
      ring
    have hvBv : v ⬝ᵥ B *ᵥ v + β * latMass h v = E := by
      rw [tileForms_parseval e v (B *ᵥ v), hsq v, ← mul_assoc, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hco, hcv]
      have := (hμ i).ne'
      field_simp
    have h1 : 1 / 4 * latH1 h v ≤ E := hvBv ▸ hc v
    have h2 : E ≤ S * Real.sqrt (latH1 h v) := hvG ▸ (le_abs_self _).trans (hG v)
    have h3 : 0 ≤ latH1 h v := by
      have : 0 ≤ latGrad v := Finset.sum_nonneg fun _ _ => by positivity
      unfold latH1 latMass
      positivity
    have h4 := Real.sq_sqrt h3
    have h5 := Real.sqrt_nonneg (latH1 h v)
    have h6 : Real.sqrt (latH1 h v) ≤ 4 * S := by
      rcases h5.eq_or_lt with h7 | h7
      · rw [← h7]
        linarith
      · refine le_of_mul_le_mul_right ?_ h7
        nlinarith
    have h8 := mul_le_mul_of_nonneg_left h6 hS
    nlinarith
  obtain ⟨hT, hE⟩ := henergy F T hF
  obtain ⟨hT', hE'⟩ := henergy F' T' hF'
  -- the pairing by `B⁻¹`
  set u := B⁻¹ *ᵥ F' with hudef
  have hBu : B *ᵥ u = F' := by rw [hudef, mulVec_mulVec, mul_nonsing_inv _ hu, one_mulVec]
  have hcu : ∀ i, ⇑(e i) ⬝ᵥ u = (⇑(e i) ⬝ᵥ F') / l i := by
    intro i
    rw [← hBu, hco, mul_div_cancel_left₀ _ (hl0 i)]
  rw [tileForms_parseval e F u]
  set a : Site N → ℝ := fun i => |⇑(e i) ⬝ᵥ F| / Real.sqrt (l i + β * h ^ 2) with ha
  set b : Site N → ℝ := fun i => |⇑(e i) ⬝ᵥ F'| / Real.sqrt (l i + β * h ^ 2) with hb
  have hfac0 : 0 ≤ 1 + β * Γ := by have := mul_nonneg hβ hΓ0; linarith
  have h1 : |∑ i, (⇑(e i) ⬝ᵥ F) * (⇑(e i) ⬝ᵥ u)| ≤ (1 + β * Γ) * ∑ i, a i * b i := by
    rw [Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    have h2 : a i * b i = |⇑(e i) ⬝ᵥ F| * |⇑(e i) ⬝ᵥ F'| / (l i + β * h ^ 2) := by
      simp only [ha, hb]
      rw [div_mul_div_comm, Real.mul_self_sqrt (hμ i).le]
    rw [hcu, div_eq_mul_inv, abs_mul, abs_mul, h2]
    have h3 := mul_le_mul_of_nonneg_left (hfac i)
      (mul_nonneg (abs_nonneg (⇑(e i) ⬝ᵥ F)) (abs_nonneg (⇑(e i) ⬝ᵥ F')))
    rw [← mul_assoc]
    refine h3.trans (le_of_eq ?_)
    ring
  have h2 : ∑ i, a i * b i ≤ (2 * T) * (2 * T') := by
    refine (Real.sum_mul_le_sqrt_mul_sqrt Finset.univ a b).trans ?_
    have h3 : ∀ (G : Site N → ℝ) (S : ℝ), 0 ≤ S →
        ∑ i, (⇑(e i) ⬝ᵥ G) ^ 2 / (l i + β * h ^ 2) ≤ 4 * S ^ 2 →
        Real.sqrt (∑ i, (|⇑(e i) ⬝ᵥ G| / Real.sqrt (l i + β * h ^ 2)) ^ 2) ≤ 2 * S := by
      intro G S hS hG
      rw [Real.sqrt_le_left (by positivity)]
      refine le_trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_)) (hG.trans_eq (by ring))
      rw [div_pow, sq_abs, Real.sq_sqrt (hμ i).le]
    exact mul_le_mul (h3 F T hT hE) (h3 F' T' hT' hE') (Real.sqrt_nonneg _) (by positivity)
  refine h1.trans ((mul_le_mul_of_nonneg_left h2 hfac0).trans (le_of_eq ?_))
  ring

end AndersonEdge
