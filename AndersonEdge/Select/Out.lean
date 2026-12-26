module

public import AndersonEdge.Select.Run
public import AndersonEdge.Select.Sums
public import AndersonEdge.Glue.Host

/-!
# The selection at `s_w`

§32.1 [sub:admission-1]: one event of the past of `s_w` on which the comparison lattice has the
root, the gap, the form, the moments, the high data and the lists for every mask, with one array of
signed blocks, marked vectors and charges, fixed before the mask is chosen.
-/

@[expose] public section

open Matrix MeasureTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Assign Anderson2D.Spatial
open Anderson2D.Stage

noncomputable section

namespace AndersonEdge

/-- The objects of §32.1 [sub:admission-1] on a probability space: one signed block for every stage
and tile, one marked vector for every stage, the endpoint charges and the charges of the supertiles,
and the root for every mask. Only the root has the mask as an argument. -/
structure SelObj (Ω : Type) (l l' : ℕ) extends GluePar l l' where
  /-- The number of tiles on an axis. -/
  k : ℕ
  /-- The number of supertiles on an axis. -/
  q : ℕ
  /-- The partition at `s_w`. -/
  part : CellGrid l'
  /-- The endpoint potential on the lattice of the construction. -/
  X' : Ω → Site l' → ℝ
  /-- The signed block of a stage on a tile, for the masks that do not mark the tile. -/
  Bl : Ω → Fin nl → Tl k → Matrix (Site l') (Site l') ℂ
  /-- The marked residual `v − g` of a stage, for the masks that mark the tile of the site. -/
  r : Ω → Fin nl → Site l' → ℝ
  /-- The endpoint charge `b⁺` of a stage and a tile. -/
  bp : Ω → Fin nl → Tl k → ℝ
  /-- The charges of the supertiles. -/
  BA : Ω → Tl q → ℝ
  /-- The root for every mask. -/
  ν : Ω → Finset (Tl k) → Site l' → ℂ
  /-- The event. -/
  A : Set Ω

/-- The signed layers of the mask `M`, §32.3 [sub:admission-4]. -/
def SelObj.lay {Ω : Type} {l l' : ℕ} (W : SelObj Ω l l') (ω : Ω) (M : Finset (Tl W.k))
    (j : Fin W.nl) : Matrix (Site l') (Site l') ℂ := ∑ a ∈ Finset.univ \ M, W.Bl ω j a

/-- The real diagonal of the mask `M`, §32.3 [sub:admission-4], the sum of the marked residuals over
the stages. -/
def SelObj.dg {Ω : Type} {l l' : ℕ} (W : SelObj Ω l l') (ω : Ω) (M : Finset (Tl W.k))
    (x : Site l') : ℝ :=
  open Classical in if ∃ a ∈ M, InTile l' W.k a x then ∑ j, W.r ω j x else 0

/-- The point of §23.3 [sub:warm-lift-3] at `ω` for the mask `M`, with the physical endpoint `X`. -/
def SelObj.pt {Ω : Type} {l l' : ℕ} (W : SelObj Ω l l') (X : Ω → Site l → ℝ) (ω : Ω)
    (M : Finset (Tl W.k)) : LiftData l l' :=
  W.toGluePar.point (X ω) (W.X' ω) (W.lay ω M) (W.ν ω M) (W.dg ω M)

/-- The charge `B(S)` of a set of supertiles, §32.4 [sub:admission-5]. -/
def SelObj.BS {Ω : Type} {l l' : ℕ} (W : SelObj Ω l l') (ω : Ω) (S : Finset (Tl W.q)) : ℝ :=
  ∑ A ∈ S, W.BA ω A

/-- The array of charges of §32.4 [sub:admission-5], with no mask as an argument: the sums over
stages and tiles, the floor `H_act = u^{.00014}`, (32.4) [eq:L9] for every deterministic set of
supertiles, and the maximum `a_capu` on the event. -/
structure SelCharge {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) {l l' : ℕ} (acap : ℝ)
    (W : SelObj Ω l l') : Prop where
  /-- Every tile lies in one supertile. -/
  super : ∀ a : Tl W.k, ∃! A : Tl W.q, InSuper W.k W.q A a
  /-- The charge of a supertile is the sum of its endpoint charges. -/
  sum : ∀ ω A, W.BA ω A = open Classical in
    ∑ a ∈ Finset.univ.filter (InSuper W.k W.q A), ∑ j, W.bp ω j a
  /-- An endpoint charge is `0` or above the threshold. -/
  floor : ∀ ω j a, W.bp ω j a = 0 ∨ selAct W.u < W.bp ω j a
  /-- (32.4) [eq:L9]. -/
  moment : ∀ S : Finset (Tl W.q), ∫⁻ ω in {ω | ∀ A ∈ S, 0 < W.BA ω A},
    ENNReal.ofReal (Real.exp (1 / 64 * W.BS ω S)) ∂μ ≤
      ENNReal.ofReal (Real.exp (-(selAct W.u / 128 * S.card)))
  /-- The maximum on the event. -/
  cap : ∀ ω ∈ W.A, ∀ A, W.BA ω A ≤ acap * W.u

/-- The residuals on the event, §32.3 [sub:admission-4] and §32.4 [sub:admission-5]: the factor form
of every signed block with its rank rows, the rank on a set of supertiles, and the two norms (32.5)
[eq:L10] in physical units. -/
structure SelResid {Ω : Type} {l l' : ℕ} [NeZero l'] (C : ℝ) (W : SelObj Ω l l') : Prop where
  /-- (32.2) [eq:L7] and (32.3) [eq:L8] for every stage and tile. -/
  factor : ∀ ω ∈ W.A, ∀ j a, TileFactor C W.u (glueBase W.u) W.m.im (W.bp ω j a) (W.cg j).cell a
    (W.Bl ω j a)
  /-- A stage without charge has no residual. -/
  zero : ∀ ω j a, W.bp ω j a = 0 → W.Bl ω j a = 0 ∧ ∀ x, InTile l' W.k a x → W.r ω j x = 0
  /-- The rank on the unmarked tiles of a set of supertiles. -/
  rank : ∀ ω ∈ W.A, ∀ (S : Finset (Tl W.q)) (M : Finset (Tl W.k)), open Classical in
    let U := Finset.univ.filter fun a => a ∉ M ∧ ∃ A ∈ S, InSuper W.k W.q A a
    let r : ℝ := ∑ a ∈ U, ∑ j, ((W.Bl ω j a).rank : ℝ)
    r ≤ glueBase W.u ^ (0.000016 : ℝ) * W.BS ω S ∧
      ((∀ a ∈ U, ∀ j, W.bp ω j a ≤ W.u * glueBase W.u ^ (-(0.0105 : ℝ))) →
        r ≤ glueBase W.u ^ (-(0.00018 : ℝ)) * W.BS ω S)
  /-- (32.5) [eq:L10] for every set of supertiles. -/
  abs : ∀ ω ∈ W.A, ∀ S : Finset (Tl W.q), open Classical in
    let X := Finset.univ.filter (InSet l' W.k W.q S)
    ∑ x ∈ X, ∑ j, |W.r ω j x| ≤
        W.m.im⁻¹ * W.u ^ (0.02 : ℝ) * glueBase W.u ^ bjExp * W.BS ω S ∧
      ∑ x ∈ X, (∑ j, |W.r ω j x|) ^ 2 ≤ W.h' ^ 2 / W.u * W.BS ω S

/-- The output of §32.1 [sub:admission-1] for the past `mp` of `s_w`: the event fails with
probability at most `e^{−aT}`, the arrays are functions of the past, and on the event the bounds of
the comparison lattice hold for every mask. -/
structure SelOut {Ω : Type} (mp : MeasurableSpace Ω) [MeasurableSpace Ω] (μ : Measure Ω) {l l' : ℕ}
    [NeZero l] [NeZero l'] (c : LiftPar) (b B e₀ CP acap aT T C : ℝ) (Mo : ℕ) (Ck : ℕ → ℝ)
    (X : Ω → Site l → ℝ) (W : SelObj Ω l l') : Prop where
  /-- Functions of the past of `s_w`. -/
  meas : Measurable[mp] W.X' ∧ (∀ j a, Measurable[mp] fun ω => W.Bl ω j a) ∧
    (∀ j, Measurable[mp] fun ω => W.r ω j) ∧ (∀ j a, Measurable[mp] fun ω => W.bp ω j a) ∧
    (∀ M, Measurable[mp] fun ω => W.ν ω M) ∧ ∀ A, Measurable[mp] fun ω => W.BA ω A
  /-- The event belongs to the past, and its failure. -/
  event : MeasurableSet[mp] W.A ∧ μ W.Aᶜ ≤ ENNReal.ofReal (Real.exp (-(aT * T)))
  /-- The charges. -/
  charge : SelCharge μ acap W
  /-- The residuals. -/
  resid : SelResid C W
  /-- A block lies on its tile. -/
  tiles : ∀ ω j a x z, W.Bl ω j a x z ≠ 0 → InTile l' W.k a x ∧ InTile l' W.k a z
  /-- The signed layers for every mask, at every history. -/
  layers : ∀ ω M, SignedLayers W.h' (W.u ^ c.κ) W.cg (W.lay ω M)
  /-- (23.1) [eq:localdiag] for every mask. -/
  localDiag : ∀ ω ∈ W.A, ∀ M, LocalDiag W.h' (4 * acap) (W.dg ω M)
  /-- The bounds on the lattice of the construction for every mask. -/
  good : ∀ ω ∈ W.A, ∀ M, HostGood c b B e₀ CP Mo Ck (W.pt X ω M) W.part

/-! ### Measurability and symmetry -/

/-- `h² = uγ` on a grid of the edge family. -/
private theorem out_mesh_sq {u T M d h : ℝ} (hu : 1 ≤ u) (hγ : 0 < edgeVar M T)
    (hg : EdgeGrid u T M d h) : h ^ 2 = u * edgeVar M T := by
  have h0 : 0 < u * edgeVar M T := mul_pos (by linarith) hγ
  rw [hg.mesh, ← Real.exp_natCast_mul]
  unfold edgeLog
  rw [show ((2 : ℕ) : ℝ) * -(-Real.log (u * edgeVar M T) / 2) = Real.log (u * edgeVar M T) by
    push_cast; ring]
  exact Real.exp_log h0

/-- `A − ∑T_j − diag q` is real symmetric for signed layers. -/
private theorem out_resid_sym {l : ℕ} [NeZero l] {h K : ℝ} {nl : ℕ} {cg : Fin nl → CellGrid l}
    {D : Fin nl → Matrix (Site l) (Site l) ℂ} (hD : SignedLayers h K cg D) (q : Site l → ℝ) :
    RealSym (Anderson2D.hopping l - residSum D q) := by
  have h0 : RealSym (Anderson2D.hopping l) := Probe.realSym_hopping
  have h1 : (∑ j, D j).IsHermitian := by
    unfold Matrix.IsHermitian
    rw [conjTranspose_sum]
    exact Finset.sum_congr rfl fun j _ => (hD.real j).1
  have h2 : (diagonal fun x => ((q x : ℝ) : ℂ)).IsHermitian :=
    isHermitian_diagonal_of_self_adjoint _ (funext fun x => Complex.conj_ofReal _)
  refine ⟨h0.1.sub (h1.add h2), fun x z => ?_⟩
  unfold residSum
  rw [Matrix.sub_apply, Matrix.add_apply, Complex.sub_im, Complex.add_im, h0.2, Matrix.sum_apply,
    Complex.im_sum, Finset.sum_eq_zero fun j _ => (hD.real j).2 x z]
  by_cases h : x = z
  · rw [h, diagonal_apply_eq, Complex.ofReal_im]; norm_num
  · rw [diagonal_apply_ne _ h, Complex.zero_im]; norm_num

/-- The zero blocks have the structure of the layers of the same partitions. -/
private theorem out_layers_zero {l : ℕ} [NeZero l] {h K : ℝ} {nl : ℕ} {cg : Fin nl → CellGrid l}
    {D : Fin nl → Matrix (Site l) (Site l) ℂ} (hD : SignedLayers h K cg D) :
    SignedLayers h K cg fun _ => 0 := by
  have h1 := layers_sub hD fun _ => ∅
  have h2 : (fun j => Matrix.of fun x y => if (cg j).cell x ∈ (∅ : Finset (Fin (cg j).k₁ ×
      Fin (cg j).k₂)) then D j x y else 0) = fun _ => (0 : Matrix (Site l) (Site l) ℂ) := by
    funext j
    ext x y
    rw [of_apply, Matrix.zero_apply]
    exact ite_eq_right (Finset.notMem_empty _)
  rwa [h2] at h1

/-- A function set to a constant off a measurable set. -/
private theorem out_meas_ite {Ω β : Type} [MeasurableSpace Ω] [MeasurableSpace β] {A : Set Ω}
    [DecidablePred (· ∈ A)] (hA : MeasurableSet A) {f : Ω → β} (hf : Measurable f) (c : β) :
    Measurable fun ω => if ω ∈ A then f ω else c :=
  Measurable.ite hA hf measurable_const

/-- The block matrix of a point is a measurable function of the layers, the real diagonal and the
endpoint. -/
private theorem out_ham_meas_diag {Ω : Type} [MeasurableSpace Ω] {l nl : ℕ} [NeZero l]
    (Bl : Ω → Fin nl → Matrix (Site l) (Site l) ℂ) (hBl : ∀ j, Measurable fun ω => Bl ω j)
    (q : Ω → Site l → ℝ) (hq : Measurable q)
    (X : Ω → Site l → ℝ) (hX : Measurable X) :
    Measurable fun ω => respHam' (Anderson2D.hopping l - residSum (Bl ω) (q ω)) (X ω) := by
  refine measurable_pi_iff.2 fun x => measurable_pi_iff.2 fun y => ?_
  have e1 : ∀ j, Measurable fun ω => Bl ω j x y := fun j =>
    (measurable_pi_apply y).comp ((measurable_pi_apply x).comp (hBl j))
  have e2 : ∀ z, Measurable fun ω => X ω z := fun z => (measurable_pi_apply z).comp hX
  have e4 : ∀ z, Measurable fun ω => q ω z := fun z => (measurable_pi_apply z).comp hq
  have e3 : (fun ω => respHam' (Anderson2D.hopping l - residSum (Bl ω) (q ω)) (X ω) x y) =
      fun ω => Anderson2D.hopping l x y -
          ((∑ j, Bl ω j x y) + if x = y then ((q ω x : ℝ) : ℂ) else 0)
        + if x = y then ((X ω x : ℝ) : ℂ) else 0 := by
    funext ω
    simp only [respHam', residSum, Matrix.add_apply, Matrix.sub_apply, Matrix.sum_apply,
      diagonal_apply]
  rw [e3]
  refine Measurable.add (measurable_const.sub ((Finset.measurable_sum _ fun j _ => e1 j).add ?_)) ?_
  · split_ifs
    · exact Complex.measurable_ofReal.comp (e4 x)
    · exact measurable_const
  · split_ifs
    · exact Complex.measurable_ofReal.comp (e2 x)
    · exact measurable_const

/-- A finite sum of measurable matrices is measurable. -/
private theorem out_mat_sum_meas {Ω ι : Type} [MeasurableSpace Ω] {l : ℕ} (s : Finset ι)
    {f : ι → Ω → Matrix (Site l) (Site l) ℂ} (h : ∀ i, Measurable (f i)) :
    Measurable fun ω => ∑ i ∈ s, f i ω := by
  refine measurable_pi_iff.2 fun x => measurable_pi_iff.2 fun y => ?_
  simp only [Matrix.sum_apply]
  exact Finset.measurable_sum _ fun i _ =>
    (measurable_pi_apply y).comp ((measurable_pi_apply x).comp (h i))

/-- The part of a measurable matrix on one tile is measurable. -/
private theorem out_tilePart_meas {Ω : Type} [MeasurableSpace Ω] {L k : ℕ} [NeZero L] (a : Tl k)
    {D : Ω → Matrix (Site L) (Site L) ℂ} (h : Measurable D) :
    Measurable fun ω => tilePart k (D ω) a := by
  refine measurable_pi_iff.2 fun x => measurable_pi_iff.2 fun y => ?_
  unfold tilePart
  simp only [of_apply]
  split_ifs
  · exact (measurable_pi_apply y).comp ((measurable_pi_apply x).comp h)
  · exact measurable_const

/-- The cost of a tile is a measurable function of the displacement. -/
private theorem out_tcost_meas {Ω : Type} [MeasurableSpace Ω] {L k : ℕ} [NeZero L] (a : Tl k)
    {v : Ω → Site L → ℝ} (h : Measurable v) : Measurable fun ω => tcost L k (v ω) a := by
  unfold tcost
  exact Finset.measurable_sum _ fun x _ => ((measurable_pi_apply x).comp h).pow_const 2

/-- The positive part above a threshold is measurable. -/
private theorem out_posPart_meas (t : ℝ) : Measurable (posPart t) := by
  unfold posPart
  exact Measurable.ite measurableSet_Ioi measurable_id measurable_const

/-- A clipped entry is a measurable function of the vector. -/
private theorem out_clip_meas {Ω : Type} [MeasurableSpace Ω] {ι : Type} (t : ℝ) {v : Ω → ι → ℝ}
    (x : ι) (h : Measurable fun ω => v ω x) : Measurable fun ω => clip t (v ω) x := by
  unfold clip
  exact Measurable.ite (measurableSet_le (continuous_abs.measurable.comp h) measurable_const) h
    measurable_const

/-- The marked residual is a measurable function of the displacement, §32.3 [sub:admission-4]. -/
private theorem out_markRes_meas {L k np n : ℕ} [NeZero L] [NeZero np] [NeZero k] {Ω κ : Type}
    [MeasurableSpace Ω] (F : Fr n) (Hact : ℝ) (θ : ℕ → ℝ) (nat : Ω → Fin n → Site L → ℝ)
    (R : Reg L k np n Ω κ) (j : ℕ) (h : Measurable fun ω => R.dv F nat ω j) :
    Measurable fun ω => markRes F Hact θ nat R ω j := by
  classical
  refine measurable_pi_iff.2 fun x => ?_
  have h1 : Measurable fun ω => F.sig j * R.dv F nat ω j x :=
    ((measurable_pi_apply x).comp h).const_mul _
  have h2 : MeasurableSet {ω | ∃ a, InTile L k a x ∧ Hact < tcost L k (R.dv F nat ω j) a} := by
    have : {ω | ∃ a, InTile L k a x ∧ Hact < tcost L k (R.dv F nat ω j) a} =
        ⋃ a, {ω | InTile L k a x ∧ Hact < tcost L k (R.dv F nat ω j) a} := by ext; simp
    rw [this]
    refine MeasurableSet.iUnion fun a => ?_
    by_cases ha : InTile L k a x
    · simp only [ha, true_and]
      exact measurableSet_lt measurable_const (out_tcost_meas a h)
    · simp only [ha, false_and, Set.ofPred_false]
      exact MeasurableSet.empty
  unfold markRes
  exact Measurable.ite h2 ((h1.sub (out_clip_meas _ x h1)).const_mul _) measurable_const

/-- The factor form of a block with the endpoint charge in place of the cost: below the threshold
the block is `0`, §32.3 [sub:admission-4]. -/
private theorem out_factor_part {L k : ℕ} [NeZero L] {κ κ' : Type} {C u 𝔟 Y b : ℝ}
    {cell : Site L → κ} {cell' : Site L → κ'}
    (hc : ∀ x z, cell x = cell z ↔ cell' x = cell' z) {a : Tl k}
    {D : Matrix (Site L) (Site L) ℂ} (h : TileFactor C u 𝔟 Y b cell a D) :
    TileFactor C u 𝔟 Y (posPart (selAct u) b) cell' a D ∧ (b ≤ selAct u → D = 0) := by
  obtain ⟨r, W, sg, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  by_cases hb : selAct u < b
  · have e : posPart (selAct u) b = b := ite_eq_left hb
    rw [e]
    exact ⟨⟨r, W, sg, h1, h2, h3, fun x z i hx hz => (hc x z).1 (h4 x z i hx hz), h5, h6, h7, h8⟩,
      fun h => absurd hb (not_lt.2 h)⟩
  · have e : posPart (selAct u) b = 0 := ite_eq_right hb
    obtain rfl := h5 (not_lt.1 hb)
    rw [e]
    refine ⟨⟨0, W, sg, h1, h2, h3, fun x z i => i.elim0, fun _ => rfl, by simp, by simp,
      fun w => ?_⟩, fun _ => ?_⟩
    · have : W *ᵥ w = 0 := by ext x; simp [mulVec, dotProduct]
      simp [this]
    · rw [h2]; ext x z; simp

/-- A tile with a cost of at most `H_act` has no marked residual, §32.3 [sub:admission-4]. -/
private theorem out_markRes_zero {L k np n : ℕ} [NeZero L] [NeZero np] [NeZero k] (hk : 4 ≤ k)
    {Ω κ : Type} (F : Fr n) (Hact : ℝ) (θ : ℕ → ℝ) (nat : Ω → Fin n → Site L → ℝ)
    (R : Reg L k np n Ω κ) (ω : Ω) (j : ℕ) (a : Tl k)
    (h : tcost L k (R.dv F nat ω j) a ≤ Hact) (x : Site L) (hx : InTile L k a x) :
    markRes F Hact θ nat R ω j x = 0 := by
  refine ite_eq_right ?_
  rintro ⟨a', h1, h2⟩
  have e : a' = a := (run_tile_eq hk h1).symm.trans (run_tile_eq hk hx)
  subst e
  exact absurd h2 (not_lt.2 h)

/-- A real potential on the diagonal keeps the matrix real symmetric. -/
private theorem out_ham_sym {l : ℕ} [NeZero l] {A : Matrix (Site l) (Site l) ℂ} (h1 : RealSym A)
    (X : Site l → ℝ) : RealSym (respHam' A X) := by
  unfold respHam'
  refine ⟨h1.1.add (isHermitian_diagonal_of_self_adjoint _
    (funext fun x => Complex.conj_ofReal _)), fun x z => ?_⟩
  rw [Matrix.add_apply, Complex.add_im, h1.2 x z, zero_add]
  by_cases h : x = z
  · rw [h, diagonal_apply_eq, Complex.ofReal_im]
  · rw [diagonal_apply_ne _ h, Complex.zero_im]

/-- The diagonal of a mask at a site of a marked tile. -/
private theorem out_dg_mem {Ω : Type} {l l' : ℕ} (W : SelObj Ω l l') (ω : Ω)
    {M : Finset (Tl W.k)} {x : Site l'} (h : ∃ a ∈ M, InTile l' W.k a x) :
    W.dg ω M x = ∑ j, W.r ω j x := by
  unfold SelObj.dg
  exact ite_eq_left h

/-- The diagonal of a mask at a site of no marked tile. -/
private theorem out_dg_not {Ω : Type} {l l' : ℕ} (W : SelObj Ω l l') (ω : Ω)
    {M : Finset (Tl W.k)} {x : Site l'} (h : ¬ ∃ a ∈ M, InTile l' W.k a x) :
    W.dg ω M x = 0 := by
  unfold SelObj.dg
  exact ite_eq_right h

/-- The point of a mask by the values of its four arrays. -/
private theorem out_pt_eq {Ω : Type} {l l' : ℕ} (W : SelObj Ω l l') (X : Ω → Site l → ℝ) (ω : Ω)
    (M : Finset (Tl W.k)) {X₁ : Site l → ℝ} {X₂ : Site l' → ℝ}
    {D : Fin W.nl → Matrix (Site l') (Site l') ℂ} {ν : Site l' → ℂ} {g : Site l' → ℝ}
    (h1 : X₁ = X ω) (h2 : X₂ = W.X' ω) (h3 : W.lay ω M = D) (h4 : ν = W.ν ω M)
    (h5 : W.dg ω M = g) : W.pt X ω M = W.toGluePar.point X₁ X₂ D ν g := by
  subst h1 h2 h3 h4 h5
  unfold SelObj.pt
  exact Eq.refl _

/-! ### The objects of a run -/

/-- The objects of §32.1 [sub:admission-1] for one register of §32.3 [sub:admission-4] and a map
`Ψ` into the space of the grid: the event is the one of the run together with the maximum of the
charges, the signed blocks and the marked vectors are the residuals of the register on this event,
and `0` off it. -/
def out_obj {Ω : Type} {l k np n : ℕ} [NeZero l] [NeZero np] [NeZero k] {κ : Type}
    (u d h e₀ acap : ℝ) (F : Fr n) (cg : ℕ → CellGrid l)
    (R : Reg l k np n (GridSpace (Site l) n fun _ => ℕ → ℝ) κ)
    (Aw : Set (GridSpace (Site l) n fun _ => ℕ → ℝ)) (q : ℕ) (X : Ω → Site l → ℝ)
    (Ψ : Ω → GridSpace (Site l) n fun _ => ℕ → ℝ) (ν : Ω → Finset (Tl k) → Site l → ℂ) :
    SelObj Ω l l where
  u := u
  d := d
  h := h
  d' := d
  h' := h
  δ := 1
  η := 0
  a₀ := id
  nl := F.N + 1
  cg := fun j => cg j
  q₀ := min e₀ (1 / 2)
  m := F.m
  e := min e₀ (1 / 16)
  k := k
  q := q
  part := cg F.N
  X' := X
  Bl := open Classical in fun ω j a =>
    if ω ∈ {ω | Ψ ω ∈ Aw ∧ ∀ A, superSel F (selAct u) q R (Ψ ω) A ≤ acap * u} then
      signRes F R (Ψ ω) j a else 0
  r := open Classical in fun ω j =>
    if ω ∈ {ω | Ψ ω ∈ Aw ∧ ∀ A, superSel F (selAct u) q R (Ψ ω) A ≤ acap * u} then
      markRes F (selAct u) (selClip u F) natD R (Ψ ω) j else 0
  bp := fun ω j a => posPart (selAct u) (tcost l k (R.dv F natD (Ψ ω) j) a)
  BA := fun ω => superSel F (selAct u) q R (Ψ ω)
  ν := ν
  A := {ω | Ψ ω ∈ Aw ∧ ∀ A, superSel F (selAct u) q R (Ψ ω) A ≤ acap * u}

/-- The output of §32.1 [sub:admission-1] for every run of §32.3 [sub:admission-4] on the lattice of
the construction, and for every function `Ψ` of the past of `s_w` that has the law of the grid and
the given endpoint. No constant depends on the clock `T < a_capu/(128(A₀ + 20))`, and the constants
of the orders at most `M₀` come before `M_o`. -/
theorem out_run (B : ℝ) (hB : 1 ≤ B) : ∃ d₂ : ℝ, 0 < d₂ ∧ ∀ M₀ : ℕ, 60 ≤ M₀ →
    ∀ (Cm₀ Cv₀ : ℕ → ℝ) (CP : ℝ), 0 < CP → ∃ (Ck₀ : ℕ → ℝ) (b' B' : ℝ), 0 < b' ∧ b' ≤ B' ∧
    ∀ Mo : ℕ, M₀ ≤ Mo → ∀ Cm Cv : ℕ → ℝ, (∀ j ≤ M₀, Cm j = Cm₀ j ∧ Cv j = Cv₀ j) →
    ∃ Ck : ℕ → ℝ, (∀ i, 0 ≤ Ck i) ∧ (∀ j, 2 * j ≤ M₀ → Ck j = Ck₀ j) ∧
    ∀ (c : PrimCst) (L₀ Cc e₀ A₀ acap CL : ℝ), c.Ok → c.CP = CP → c.Cm = Cm → c.Cv = Cv → 1 ≤ L₀ →
    0 < e₀ → 0 < A₀ → 0 < acap → 0 < CL → ∃ C u₀ : ℝ, 0 < C ∧
    ∀ (u T M d h cs Cs Cl : ℝ) (l k np n : ℕ) [NeZero l] [NeZero k] [NeZero np], u₀ ≤ u →
    T < acap / (128 * (A₀ + 20)) * u → PolyScale 1 B d₂ u T M d h l → k = glueCount u B l →
    np = 6 * Host.tileLen l k → ∀ (ι : Type) [Fintype ι] (kk : ι → ℕ)
      (S : ∀ i, Matrix (Site l) (Fin (kk i)) ℝ) (tl : ι → Tl k),
    (∀ i x j, S i x j ≠ 0 → Host.NearTile l k (ix (tl i)) (Host.tileLen l k / 4) x) →
    (∀ i, PrimaryList h u cs Cs (S i)) →
    TileLists h u cs Cs CL Cl (fun a (i : {i // tl i = a}) => kk i.val)
      (fun a i => primList l k np a (S i.val)) →
    ∀ (F : Fr n) (cg : ℕ → CellGrid l) (cH : ℕ → Site l → Site l ⊕ Site np)
      (cP : ℕ → Tl k → Site np → Site l ⊕ Site np)
      (R : Reg l k np n (GridSpace (Site l) n fun _ => ℕ → ℝ) (Site l ⊕ Site np))
      (Aw : Set (GridSpace (Site l) n fun _ => ℕ → ℝ)),
    SelPoly u (edgeVar M T) B L₀ Cc (4 - d) c Mo
      (fun a (i : {i // tl i = a}) => primList l k np a (S i.val)) F cg cH cP R Aw →
    ∀ (Ω : Type) (mp : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] (μ : Measure Ω)
      [IsProbabilityMeasure μ] (X : Ω → Site l → ℝ)
      (Ψ : Ω → GridSpace (Site l) n fun _ => ℕ → ℝ), mp ≤ mΩ → Measurable[mp] X →
    Measurable[mp, gridPast (F.k F.N)] Ψ → Measurable Ψ →
    μ.map Ψ = gridMeasure (fun _ => seqLaw) →
    (∀ ω, gridX F.g (edgeVar M T) (F.k F.N) (Ψ ω) = X ω) →
    ∃ ν : Ω → Finset (Tl k) → Site l → ℂ,
      SelOut mp μ (gluePar 1 (4 * acap)) b' B' e₀ (CP + 1) acap (A₀ + 2) T C Mo Ck X
        (out_obj u d h e₀ acap F cg R Aw (selCount u k) X Ψ ν) ∧
      ∀ ω ∈ (out_obj u d h e₀ acap F cg R Aw (selCount u k) X Ψ ν).A, ∀ (N : Finset (Tl k)) (i : ι),
        ListOut ((out_obj u d h e₀ acap F cg R Aw (selCount u k) X Ψ ν).pt X ω N).dat' (S i) c.cw
          (16 * c.Cw) := by
  classical
  have h1 : (0 : ℝ) < 1 := one_pos
  have hB0 : 0 < B := by linarith
  obtain ⟨d₂, am, ap, hd₂, ham, hap, H2⟩ := poly_in 1 B h1 hB
  refine ⟨min d₂ 1, lt_min hd₂ one_pos, fun M₀ hM₀ Cm₀ Cv₀ CP hCP => ?_⟩
  obtain ⟨Ck₀, b', B', hb', hbB, H3⟩ := host_point 1 B h1 hB M₀ hM₀ Cm₀ Cv₀ CP am ap hCP
    ⟨ham, hap⟩
  refine ⟨Ck₀, b', B', hb', hbB, fun Mo hMo Cm Cv hag => ?_⟩
  obtain ⟨Ck, hCk, hCk₀, H3⟩ := H3 Mo hMo Cm Cv hag
  refine ⟨Ck, hCk, hCk₀, fun c L₀ Cc e₀ A₀ acap CL hc hcP hcm hcv hL₀ he hA₀ hcap hCL => ?_⟩
  have hP1 := hc.first.2.1
  have hP2 := hc.last.2.1
  obtain ⟨C, u₅, hC, H5⟩ := reg_tile c.CP c.C₁ L₀ hP1 hP2 hL₀
  obtain ⟨u₂, -, H2⟩ := H2 Mo L₀ Cc c hL₀ hc
  obtain ⟨u₃, -, H3⟩ := H3 c L₀ Cc (4 * acap) e₀ hc hcm hcv hcP hL₀ he
  obtain ⟨u₄, -, H4⟩ := glue_layers c.CP c.C₁ L₀ (2 ^ 9) hP1 hP2 hL₀
  obtain ⟨u₆, hu₆, H6⟩ := glue_tiles 1 B h1 hB0
  obtain ⟨u₇, -, H7⟩ := sel_at L₀ Cc B Mo c hL₀ hc
  obtain ⟨u₈, -, H8⟩ := reg_mask c.CP c.C₁ L₀ hP1 hP2 hL₀
  obtain ⟨u₉, -, H9⟩ := rank_set c.CP c.C₁ L₀ hP1 hP2 hL₀
  obtain ⟨v₀, -, K0⟩ := abs_local c.CP c.C₁ L₀ hP1 hP2 hL₀
  obtain ⟨v₁, -, K1⟩ := sel_act
  obtain ⟨v₂, -, K2⟩ := sel_tiles
  obtain ⟨v₃, -, K3⟩ := sel_moment
  obtain ⟨-, v₄, -, K4⟩ := sel_max A₀ acap hA₀ hcap
  obtain ⟨v₅, -, K5⟩ := frame_ok L₀ hL₀
  obtain ⟨uL, HL⟩ : ∃ uL : ℝ, ∀ u : ℝ, uL ≤ u → CL * u * glueBase u ^ (-(0.04 : ℝ)) ≤ u := by
    refine ⟨max 1 (CL ^ (250000 : ℝ)), fun u hu => ?_⟩
    have hu1 : 1 ≤ u := (le_max_left _ _).trans hu
    have hu0 : 0 < u := by linarith
    have a1 : glueBase u ^ (-(0.04 : ℝ)) = u ^ (-(1 / 250000 : ℝ)) := by
      unfold glueBase; rw [← Real.rpow_mul hu0.le]; norm_num
    have a2 : CL ≤ u ^ (1 / 250000 : ℝ) := by
      have := Real.rpow_le_rpow (Real.rpow_pos_of_pos hCL _).le ((le_max_right _ _).trans hu)
        (show (0 : ℝ) ≤ 1 / 250000 by norm_num)
      rwa [← Real.rpow_mul hCL.le, show (250000 : ℝ) * (1 / 250000) = 1 by norm_num,
        Real.rpow_one] at this
    rw [a1, Real.rpow_neg hu0.le]
    have a3 := Real.rpow_pos_of_pos hu0 (1 / 250000 : ℝ)
    calc CL * u * (u ^ (1 / 250000 : ℝ))⁻¹ ≤ u ^ (1 / 250000 : ℝ) * u * (u ^ (1 / 250000 : ℝ))⁻¹ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right a2 hu0.le) (inv_pos.2 a3).le
      _ = u := by field_simp
  refine ⟨C, (Finset.univ.image ![0, u₂, u₃, u₄, u₅, u₆, u₇, u₈, u₉, v₀, v₁, v₂, v₃, v₄, v₅, uL,
    4]).max' ⟨0, Finset.mem_image.2 ⟨0, Finset.mem_univ _, rfl⟩⟩, hC, ?_⟩
  intro u T M d h cs Cs Cl l k np n _ hk0 _ hu hTu hs hkd hnp' ι _ kk S tl htl hSP hTL F cg cH cP R
    Aw P Ω mp mΩ μ _ X Ψ hle hXm hΨp hΨ' hΨμ hΨX
  have hu' : ∀ i : Fin 17, ![0, u₂, u₃, u₄, u₅, u₆, u₇, u₈, u₉, v₀, v₁, v₂, v₃, v₄, v₅, uL, 4] i ≤
      u := fun i => (Finset.le_max' _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))).trans hu
  have g2 : u₂ ≤ u := hu' 1
  have g3 : u₃ ≤ u := hu' 2
  have g4 : u₄ ≤ u := hu' 3
  have g5 : u₅ ≤ u := hu' 4
  have g6 : u₆ ≤ u := hu' 5
  have g7 : u₇ ≤ u := hu' 6
  have g8 : u₈ ≤ u := hu' 7
  have g9 : u₉ ≤ u := hu' 8
  have k0 : v₀ ≤ u := hu' 9
  have k1 : v₁ ≤ u := hu' 10
  have k2 : v₂ ≤ u := hu' 11
  have k3 : v₃ ≤ u := hu' 12
  have k4 : v₄ ≤ u := hu' 13
  have k5 : v₅ ≤ u := hu' 14
  have kL : uL ≤ u := hu' 15
  have hu4 : 4 ≤ u := hu' 16
  have hu0 : 0 < u := by linarith
  have hT1 : 1 ≤ T := le_trans (by rw [Real.one_le_sqrt]; linarith) hs.clock.1
  have hh0 : 0 < h := lt_of_lt_of_le (by positivity) hs.mesh.1
  have hmono : ∀ d', min d₂ 1 ≤ d' → PolyScale 1 B d' u T M d h l := fun d' h' =>
    ⟨hs.clock, hs.grid, ⟨hs.energy.1.trans h', hs.energy.2⟩, hs.mesh, hs.side⟩
  obtain ⟨t1, t2, t3, t4, -⟩ := H6 u T h l g6 hs.clock.1 hs.clock.2 hs.mesh.1 hs.mesh.2 hs.side.1
    hs.side.2
  rw [← hkd] at t1 t2 t3 t4
  have hk : 4 ≤ k := by exact_mod_cast hu4.trans t1
  obtain ⟨hF1, hF2, hF3⟩ := P.frame
  have hγ := hF2.var.1
  have hsq := out_mesh_sq (by linarith) hγ hs.grid
  have hFk : StrictMono F.k := hF2.stages.1
  obtain ⟨hOk, hNs, -⟩ := K5 u _ n F k5 hF2
  obtain ⟨a1, a2, a3⟩ := K1 u k1
  obtain ⟨q1, q2, q3, q4, q5⟩ := K2 u k k2 t1
  obtain ⟨q, hq⟩ : ∃ q, q = selCount u k := ⟨_, rfl⟩
  rw [← hq] at q2 q3 q4 q5 ⊢
  have hpast : gridPast (F.k F.N) ≤ (inferInstance : MeasurableSpace (GridSpace (Site l) n
      fun _ => ℕ → ℝ)) := gridPast_le _
  obtain ⟨m1, m2, m3⟩ := super_meas (Hact := selAct u) (q := q) hFk P.run.draws
  have hP := run_grid_prob (ι := Site l) fun _ : Fin (n + 1) => seqLaw
  obtain ⟨e, he'⟩ := P.moment
  have hε : 0 ≤ epsM selRej (selAct u) := by
    unfold epsM Host.costConst; positivity
  have hmom : TileMoment (gridMeasure (ι := Site l) fun _ : Fin (n + 1) => seqLaw)
      (superSel F (selAct u) q R) (selAct u / (128 * Real.log u)) u :=
    super_moment (by linarith) (fun _ => seqLaw) hFk P.run.draws q4 (m := 4 * selTile u ^ 2)
      (fun A => (q5 A).2) rfl hε e he' (K3 u k3 F.N _ hNs rfl).1
  have hmomΩ := tileMoment_map hΨ' (hΨμ ▸ hmom)
  let A₁ : Set Ω := {ω | Ψ ω ∈ Aw ∧ ∀ A, superSel F (selAct u) q R (Ψ ω) A ≤ acap * u}
  have hBAm : ∀ A, Measurable[mp] fun ω => superSel F (selAct u) q R (Ψ ω) A := fun A =>
    (m3 A).comp hΨp
  have hA₁ : MeasurableSet[mp] A₁ := by
    have h1 : A₁ = Ψ ⁻¹' Aw ∩ ⋂ A, {ω | superSel F (selAct u) q R (Ψ ω) A ≤ acap * u} := by
      ext ω; simp [A₁]
    rw [h1]
    exact (hΨp P.run.event.1).inter
      (MeasurableSet.iInter fun a => measurableSet_le (hBAm a) measurable_const)
  have hlog : 0 < Real.log u := Real.log_pos (by linarith)
  have hTu' : T / u * u = T := div_mul_cancel₀ T hu0.ne'
  have hfail : μ A₁ᶜ ≤ ENNReal.ofReal (Real.exp (-((A₀ + 2) * T))) := by
    have b1 := super_max (acap := acap) (cs := T / u) (show 0 < selAct u / (128 * Real.log u) by
      have : 0 < selAct u := by linarith
      positivity) (by linarith) hA₀ hcap
      ⟨by positivity, (div_lt_iff₀ hu0).2 hTu⟩ (hTu'.symm ▸ hT1) hmomΩ (by
        rw [hTu']
        rw [show Fintype.card (Tl q) = q * q by simp [Tl, Fintype.card_prod]]
        push_cast
        have : (q : ℝ) ≤ k := by exact_mod_cast q3
        rw [_root_.sq] at t3
        exact (mul_self_le_mul_self (Nat.cast_nonneg _) this).trans t3)
    rw [hTu'] at b1
    have b2 : A₁ᶜ ⊆ Ψ ⁻¹' Awᶜ ∪ {ω | ∃ a, acap * u < superSel F (selAct u) q R (Ψ ω) a} := by
      intro ω h
      by_cases h1 : Ψ ω ∈ Aw
      · right
        by_contra h2
        exact h ⟨h1, fun a => not_lt.1 fun h3 => h2 ⟨a, h3⟩⟩
      · exact Or.inl h1
    have b4 := hpast _ P.run.event.1
    refine (measure_mono b2).trans ((measure_union_le _ _).trans ?_)
    rw [← Measure.map_apply hΨ' b4.compl, hΨμ, (prob_compl_eq_zero_iff b4).2 P.run.event.2,
      zero_add]
    exact b1
  have hcap19 := K4 u k4
  have hact19 : selAct u ≤ u ^ (1.9 : ℝ) :=
    a2.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num))
  have hsup : ∀ ω ∈ A₁, ∀ j ≤ F.N, ∀ a, tcost l k (R.dv F natD (Ψ ω) j) a ≤ u ^ (1.9 : ℝ) :=
    fun ω h' j hj a => by
      obtain ⟨A, hA, -⟩ := q4 a
      refine (((super_floor (Hact := selAct u) (by linarith) R (Ψ ω) A).2.2 a hA).2 j hj).2.trans ?_
      exact max_le hact19 ((h'.2 A).trans hcap19)
  have hat := fun ω (h' : ω ∈ A₁) => H7 u _ _ h l k _ n g7 hh0 hsq hk t2 hnp' _ _ _ F cg cH cP R Aw
    P (Ψ ω) h'.1 (hsup ω h')
  have hhN : 1 ≤ h * Host.tileLen l k := by
    have e1 : u ^ (-(2 * B)) / 2 * u ^ gluePow B ≤ h * Host.tileLen l k :=
      mul_le_mul hs.mesh.1 t4 (Real.rpow_nonneg hu0.le _) hh0.le
    refine le_trans ?_ e1
    rw [div_mul_eq_mul_div, ← Real.rpow_add hu0]
    have e2 : u ^ (1 : ℝ) ≤ u ^ (-(2 * B) + gluePow B) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by unfold gluePow; linarith)
    rw [Real.rpow_one] at e2
    linarith
  have hloc : ∀ ω ∈ A₁, ∀ N, LocalDiag h (4 * acap) (glueDiag F (R.read N) N (Ψ ω)) :=
    fun ω h' N => K0 u _ k0 n l k _ _ _ F R (Ψ ω) (hat ω h').1 acap h q hcap.le hh0 hsq hhN q4
      h'.2 N
  have hin := fun ω (h' : ω ∈ A₁) N => H2 u T M d h l k _ n g2
    (hmono d₂ (min_le_left _ _)) hkd hnp' _ _ _ F cg cH cP (R.read N) N
    Bits (R.hs (Ψ ω)) (Ψ ω) ((hat ω h').2 N)
  have hpt := fun ω (h' : ω ∈ A₁) N => H3 u T M d h _ l k _ n g3 (min_le_right _ _)
    hs hkd hnp' _ _ (fun a (i : {i // tl i = a}) => S i.val) F cg cH cP (R.read N) N Bits
    (R.hs (Ψ ω)) (Ψ ω) (hin ω h' N).choose ((hat ω h').2 N) (hloc ω h' N) (hin ω h' N).choose_spec
  have hkL : k ≤ l := by omega
  have hbits := (window_tiles hk hkL (⟨0, by omega⟩, ⟨0, by omega⟩)).1
  have hlay := fun ω (h' : ω ∈ A₁) N => H4 u _ h g4 hh0 hsq n l k _ _ Bits F
    (by rw [hbits]; norm_num) (by rw [hbits]) hk t2 hnp' hF2 Cc cg cH cP P.cells (R.read N) N
    (R.hs (Ψ ω)) (Ψ ω) ((hat ω h').2 N).rule (fun j => (P.run.cells j).1) (hat ω h').1.states.1
    ((hat ω h').2 N).cost
  have hreg := fun N ω j => reg_layer hk hkL hnp' P.run.rule N ω j
  have hdiag := fun ω (h' : ω ∈ A₁) N => (H8 u _ g8 n l k _ _ _ F R (Ψ ω) (hat ω h').1 N).2
  have hbse : F.𝔟 = glueBase u := hF2.base
  have hfac : ∀ ω ∈ A₁, ∀ j : Fin (F.N + 1), ∀ a, _ := fun ω h' j a =>
    out_factor_part (cell' := (cg j).cell) (fun x z => by
      rw [(P.run.cells j).1]; exact P.cells.grid j x z)
      (H5 u _ g5 n l k _ _ _ F R (Ψ ω) (hat ω h').1 j (Nat.lt_succ_iff.1 j.isLt) a
        (hsup ω h' j (Nat.lt_succ_iff.1 j.isLt) a))
  obtain ⟨ω₀, hω₀⟩ : A₁.Nonempty := by
    by_contra h0
    rw [Set.not_nonempty_iff_eq_empty] at h0
    rw [h0, Set.compl_empty, measure_univ, ← ENNReal.ofReal_one] at hfail
    have := (ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le).1 hfail
    have h1 : Real.exp (-((A₀ + 2) * T)) < 1 := Real.exp_lt_one_iff.2 (by
      have : 0 < (A₀ + 2) * T := mul_pos (by linarith) (by linarith)
      linarith)
    linarith
  -- the arrays
  let Bl : Ω → Fin (F.N + 1) → Tl k → Matrix (Site l) (Site l) ℂ := fun ω j a =>
    if ω ∈ A₁ then signRes F R (Ψ ω) j a else 0
  let rv : Ω → Fin (F.N + 1) → Site l → ℝ := fun ω j =>
    if ω ∈ A₁ then markRes F (selAct u) (selClip u F) natD R (Ψ ω) j else 0
  have hBl1 : ∀ ω ∈ A₁, Bl ω = fun j : Fin (F.N + 1) => signRes F R (Ψ ω) j := fun ω h' =>
    funext fun j => funext fun a => ite_eq_left h'
  have hBl0 : ∀ ω, ω ∉ A₁ → Bl ω = fun _ _ => 0 := fun ω h' =>
    funext fun j => funext fun a => ite_eq_right h'
  have hrv1 : ∀ ω ∈ A₁, rv ω = fun j : Fin (F.N + 1) =>
      markRes F (selAct u) (selClip u F) natD R (Ψ ω) j := fun ω h' =>
    funext fun j => ite_eq_left h'
  have hrv0 : ∀ ω, ω ∉ A₁ → rv ω = fun _ => 0 := fun ω h' => funext fun j => ite_eq_right h'
  have hgl := (glue_layer_measurable hFk (A := R.read ∅) (fun j hj =>
    ⟨fun i => (P.run.adapted j hj).2 _ i, (P.run.adapted j hj).1⟩) P.run.draws ∅).1
  have hBlm : ∀ j a, Measurable[mp] fun ω => Bl ω j a := fun j a => by
    refine @out_meas_ite _ _ mp _ _ _ hA₁ _ ?_ 0
    exact (@out_tilePart_meas _ (gridPast (F.k F.N)) _ _ _ a _
      (hgl j (Nat.lt_succ_iff.1 j.isLt))).comp hΨp
  have hrvm : ∀ j, Measurable[mp] fun ω => rv ω j := fun j => by
    refine @out_meas_ite _ _ mp _ _ _ hA₁ _ ?_ 0
    exact (@out_markRes_meas _ _ _ _ _ _ _ _ _ (gridPast (F.k F.N)) F _ _ _ R j
      (m1 j (Nat.lt_succ_iff.1 j.isLt))).comp hΨp
  have hbpm : ∀ (j : Fin (F.N + 1)) a, Measurable[mp] fun ω =>
      posPart (selAct u) (tcost l k (R.dv F natD (Ψ ω) j) a) := fun j a =>
    ((out_posPart_meas _).comp (@out_tcost_meas _ (gridPast (F.k F.N)) _ _ _ a _
      (m1 j (Nat.lt_succ_iff.1 j.isLt)))).comp hΨp
  let W₀ : (Ω → Finset (Tl k) → Site l → ℂ) → SelObj Ω l l := fun ν =>
    out_obj u d h e₀ acap F cg R Aw q X Ψ ν
  have hL1 : ∀ ν, ∀ ω ∈ A₁, ∀ N, (W₀ ν).lay ω N =
      fun j : Fin (F.N + 1) => maskLayer F (R.read N) N (Ψ ω) j := fun ν ω h' N => by
    funext j
    refine Eq.trans ?_ (hreg N (Ψ ω) j).symm
    refine Finset.sum_congr (by congr) fun a _ => ?_
    exact congrFun (congrFun (hBl1 ω h') j) a
  have hL0 : ∀ ν ω, ω ∉ A₁ → ∀ N, (W₀ ν).lay ω N = fun _ => 0 := fun ν ω h' N => by
    funext j
    refine Finset.sum_eq_zero fun a _ => ?_
    exact congrFun (congrFun (hBl0 ω h') j) a
  have hD1 : ∀ ν, ∀ ω ∈ A₁, ∀ N, (W₀ ν).dg ω N = glueDiag F (R.read N) N (Ψ ω) :=
    fun ν ω h' N => by
    funext x
    rw [hdiag ω h' N x]
    split_ifs with hx
    · rw [Finset.sum_range]
      exact (out_dg_mem (W₀ ν) ω hx).trans
        (Finset.sum_congr rfl fun j _ => congrFun (congrFun (hrv1 ω h') j) x)
    · exact out_dg_not (W₀ ν) ω hx
  -- the layers and the roots of every mask
  have hLay : ∀ ν ω N, SignedLayers h (u ^ (64 : ℝ)) (fun j : Fin (F.N + 1) => cg j)
      ((W₀ ν).lay ω N) := by
    intro ν ω N
    by_cases h' : ω ∈ A₁
    · rw [hL1 ν ω h' N]; exact hlay ω h' N
    · rw [hL0 ν ω h' N]; exact out_layers_zero (hlay ω₀ hω₀ ∅)
  have hlm : ∀ ν N j, Measurable[mp] fun ω => (W₀ ν).lay ω N j := fun ν N j => by
    unfold SelObj.lay
    exact @out_mat_sum_meas _ _ mp _ _ _ fun a => hBlm j a
  have hdm : ∀ ν N, Measurable[mp] fun ω => (W₀ ν).dg ω N := fun ν N => by
    refine @measurable_pi_iff _ _ _ mp _ _ |>.2 fun x => ?_
    by_cases hx : ∃ a ∈ N, InTile l k a x
    · have e : (fun ω => (W₀ ν).dg ω N x) = fun ω => ∑ j, rv ω j x :=
        funext fun ω => out_dg_mem (W₀ ν) ω hx
      rw [e]
      exact @Finset.measurable_sum _ _ _ _ _ _ mp _ _ fun j _ =>
        (measurable_pi_apply x).comp (hrvm j)
    · have e : (fun ω => (W₀ ν).dg ω N x) = fun _ => 0 :=
        funext fun ω => out_dg_not (W₀ ν) ω hx
      rw [e]
      exact @measurable_const _ _ _ mp _
  let ν₀ : Ω → Finset (Tl k) → Site l → ℂ := fun _ _ _ => 0
  let H : Finset (Tl k) → Ω → Matrix (Site l) (Site l) ℂ := fun N ω =>
    respHam' (Anderson2D.hopping l - residSum ((W₀ ν₀).lay ω N) ((W₀ ν₀).dg ω N)) (X ω)
  have hHs : ∀ N ω, RealSym (H N ω) := fun N ω =>
    out_ham_sym (out_resid_sym (hLay ν₀ ω N) ((W₀ ν₀).dg ω N)) (X ω)
  have hHm : ∀ N, Measurable[mp] (H N) := fun N => by
    exact @out_ham_meas_diag _ mp _ _ _ _ (hlm ν₀ N) _ (hdm ν₀ N) X hXm
  have hβ : 0 < warmBeta u h := by unfold warmBeta; positivity
  have hge : ∀ N ω (h' : ω ∈ A₁),
      IsPositiveRoot (H N ω) (4 - d) (warmBeta u h) (hpt ω h' N).choose ∧
      ∀ x, ‖(hpt ω h' N).choose x - F.m‖ ≤ 1 / 16 := fun N ω h' => by
    obtain ⟨q1, -⟩ := (hpt ω h' N).choose_spec
    refine ⟨?_, fun x => (q1.host.near.2.2 x).trans (min_le_right _ _)⟩
    have key : ∀ (Z : Site l → ℝ) (D : Fin (F.N + 1) → Matrix (Site l) (Site l) ℂ) (g : Site l → ℝ)
        (ν' : Site l → ℂ), Z = X ω → D = (W₀ ν₀).lay ω N → g = (W₀ ν₀).dg ω N →
        IsPositiveRoot (respHam' (Anderson2D.hopping l - residSum D g) Z) (4 - d) (warmBeta u h)
          ν' → IsPositiveRoot (H N ω) (4 - d) (warmBeta u h) ν' := by
      rintro _ _ _ _ rfl rfl rfl h0
      exact h0
    exact key _ _ _ _ (hΨX ω) (hL1 ν₀ ω h' N).symm (hD1 ν₀ ω h' N).symm q1.host.root
  have hroot := fun N => @patch_measurable Ω mp l _ (H N) (hHm N) (hHs N) A₁ hA₁ (4 - d)
    (warmBeta u h) (1 / 16) hβ F.m (by linarith [hF2.root.1]) fun ω h' => ⟨_, hge N ω h'⟩
  choose νr hν hνr using hroot
  let ν : Ω → Finset (Tl k) → Site l → ℂ := fun ω N => νr N ω
  have hW : ∀ ω (h' : ω ∈ A₁) N, (W₀ ν).pt X ω N = (W₀ ν).toGluePar.point
      (gridX F.g (edgeVar M T) (F.k F.N) (Ψ ω)) (gridX F.g (edgeVar M T) (F.k F.N) (Ψ ω))
      (fun j => maskLayer F (R.read N) N (Ψ ω) j) (hpt ω h' N).choose
      (glueDiag F (R.read N) N (Ψ ω)) := fun ω h' N =>
    out_pt_eq (W₀ ν) X ω N (hΨX ω) (hΨX ω) (hL1 ν ω h' N) ((hνr N ω h').2 _ (hge N ω h').1)
      (hD1 ν ω h' N)
  refine ⟨ν, ⟨⟨hXm, hBlm, hrvm, hbpm, hν, hBAm⟩, ⟨hA₁, hfail⟩,
    ⟨q4, ?_, ?_, ?_, fun ω h' => h'.2⟩, ⟨?_, ?_, ?_, ?_⟩, ?_,
    fun ω N => hLay ν ω N, fun ω h' N => ?_, fun ω h' N => ?_⟩, fun ω h' N i => ?_⟩
  · intro ω A
    refine Finset.sum_congr (by congr) fun a _ => ?_
    exact Finset.sum_range fun j => posPart (selAct u) (tcost l k (R.dv F natD (Ψ ω) j) a)
  · intro ω j a
    change posPart (selAct u) _ = 0 ∨ selAct u < posPart (selAct u) _
    exact (posPart_floor (by linarith) (by unfold tcost; positivity)).2.2
  · intro K
    exact moment_rate (by linarith) hmomΩ K
  · intro ω h' j a
    have := (hfac ω h' j a).1
    rw [hbse] at this
    change TileFactor C u (glueBase u) F.m.im _ (cg j).cell a (Bl ω j a)
    rw [hBl1 ω h']
    exact this
  · intro ω j a h0
    change posPart (selAct u) (tcost l k (R.dv F natD (Ψ ω) j) a) = 0 at h0
    have hle' : tcost l k (R.dv F natD (Ψ ω) j) a ≤ selAct u := by
      by_contra h1
      have h1 := not_le.1 h1
      have e1 : posPart (selAct u) (tcost l k (R.dv F natD (Ψ ω) j) a) =
        tcost l k (R.dv F natD (Ψ ω) j) a := ite_eq_left h1
      rw [e1] at h0; linarith
    change Bl ω j a = 0 ∧ ∀ x, InTile l k a x → rv ω j x = 0
    by_cases h' : ω ∈ A₁
    · rw [hBl1 ω h', hrv1 ω h']
      exact ⟨(hfac ω h' j a).2 hle', fun x hx =>
        out_markRes_zero hk F _ _ natD R (Ψ ω) j a hle' x hx⟩
    · rw [hBl0 ω h', hrv0 ω h']
      exact ⟨rfl, fun _ _ => rfl⟩
  · intro ω h' K N
    have r0 := (H9 u _ g9 n l k _ _ _ F R (Ψ ω) (hat ω h').1 q q4).2 K N
    rw [hbse] at r0
    have e1 : ∀ a, ∑ j : Fin (F.N + 1), ((Bl ω j a).rank : ℝ) =
        ∑ j ∈ Finset.range (F.N + 1), ((signRes F R (Ψ ω) j a).rank : ℝ) := fun a => by
      rw [Finset.sum_range, hBl1 ω h']
    have e2 := fun (U : Finset (Tl k)) => Finset.sum_congr (rfl : U = U) fun a _ => e1 a
    refine ⟨(le_of_eq (e2 _)).trans r0.1, fun h1 => (le_of_eq (e2 _)).trans (r0.2 ?_)⟩
    intro a ha j hj
    exact h1 a ha ⟨j, Nat.lt_succ_iff.2 hj⟩
  · intro ω h' K
    have r0 := abs_set (by linarith : (1 : ℝ) ≤ u) hOk ⟨hγ, hF2.var.2.2⟩ R (Ψ ω) ⟨hk, hkL⟩ q q4 K
    rw [hbse] at r0
    have e1 : ∀ x, ∑ j : Fin (F.N + 1), |rv ω j x| = markAbs u F R (Ψ ω) x := fun x => by
      unfold markAbs
      rw [Finset.sum_range, hrv1 ω h']
    have e2 := fun (U : Finset (Site l)) => Finset.sum_congr (rfl : U = U) fun a _ => e1 a
    have e3 := fun (U : Finset (Site l)) => Finset.sum_congr (rfl : U = U) fun a _ =>
      congrArg (fun t : ℝ => t ^ 2) (e1 a)
    refine ⟨(le_of_eq (e2 _)).trans r0.1, (le_of_eq (e3 _)).trans (r0.2.trans (le_of_eq ?_))⟩
    refine congrArg (· * _) ?_
    change edgeVar M T = h ^ 2 / u
    rw [hsq]; field_simp
  · intro ω j a x z hne
    change Bl ω j a x z ≠ 0 at hne
    have h' : ω ∈ A₁ := by
      by_contra h0
      exact hne (by rw [hBl0 ω h0]; rfl)
    rw [hBl1 ω h'] at hne
    change tilePart k (glueLayer F (R.read ∅) (Ψ ω) j) a x z ≠ 0 at hne
    unfold tilePart at hne
    rw [of_apply] at hne
    by_contra h0
    exact hne (ite_eq_right h0)
  · have := hloc ω h' N
    rw [← hD1 ν ω h' N] at this
    exact this
  · have := (hpt ω h' N).choose_spec.1
    rw [hW ω h' N]
    exact this
  · rw [hW ω h' N]
    exact (hpt ω h' N).choose_spec.2 (tl i) ⟨i, rfl⟩ (htl i)
      (((hTL.cols (tl i) ⟨i, rfl⟩).2.1).trans (HL u kL)) (hSP i).1 (hSP i).2.1

/-- **The selection of §32.1 [sub:admission-1]** on the lattice of the construction, on any space
with the native endpoint and seeds in the past of `s_w`, for `T = c_*u` and `c_* < a_cap/(128(A₀ +
20))`. The constants of the bounds do not depend on `c_*`; only the lower bound of `u` does. The
event fails with probability at most `e^{−(A₀+2)T}`, and on it the bounds and all lists hold for
every mask. The form constants and `C_j`, `2j ≤ M₀`, come before the order `M_o`. -/
theorem select_host (hE : EdgeListsStmt) (B : ℝ) (hB : 1 ≤ B) : ∃ d₀ CP : ℝ, 0 < d₀ ∧ 0 < CP ∧
    ∀ M₀ : ℕ, 60 ≤ M₀ →
    ∃ (Ck₀ : ℕ → ℝ) (b' B' : ℝ), 0 < b' ∧ b' ≤ B' ∧ ∀ Mo : ℕ, M₀ ≤ Mo → ∃ Ck : ℕ → ℝ,
    (∀ i, 0 ≤ Ck i) ∧ (∀ j, 2 * j ≤ M₀ → Ck j = Ck₀ j) ∧
    ∀ e₀ A₀ acap cs Cs CL Cl : ℝ, 0 < e₀ → 0 < A₀ → 0 < acap → 0 < cs → 0 < Cs → 0 < CL →
    0 ≤ Cl → ∃ cw Cw C : ℝ, 0 < cw ∧ 0 < Cw ∧ 0 < C ∧ ∀ cst : ℝ, 0 < cst → cst ≤ 1 →
    cst < acap / (128 * (A₀ + 20)) → ∃ u₀ : ℝ, ∀ (u T M d h : ℝ) (l : ℕ) [NeZero l], u₀ ≤ u →
    T = cst * u → PolyScale 1 B d₀ u T M d h l → ∀ (np : ℕ) [NeZero np], np = glueSide u B l →
    ∀ (ι : Type) [Fintype ι] (kk : ι → ℕ) (S : ∀ i, Matrix (Site l) (Fin (kk i)) ℝ)
      (tl : ι → Tl (glueCount u B l)),
    (∀ i x j, S i x j ≠ 0 → Host.NearTile l (glueCount u B l) (ix (tl i))
      (Host.tileLen l (glueCount u B l) / 4) x) → (∀ i, PrimaryList h u cs Cs (S i)) →
    TileLists h u cs Cs CL Cl (fun a (i : {i // tl i = a}) => kk i.1)
      (fun a i => primList l (glueCount u B l) np a (S i.1)) →
    ∀ (Ω : Type) (mp : MeasurableSpace Ω) [MeasurableSpace Ω] (μ : Measure Ω)
      [IsProbabilityMeasure μ] (X : Ω → Site l → ℝ) (S₁ : Ω → ℕ → ℝ),
    SeededPast mp μ (warmVar u h) X S₁ → ∃ W : SelObj Ω l l,
      (W.u = u ∧ W.d = d ∧ W.h = h ∧ W.d' = d ∧ W.h' = h ∧ W.a₀ = id ∧ W.δ = 1 ∧
        W.η = 0 ∧ W.X' = X ∧ W.k = glueCount u B l ∧ W.q = selCount u (glueCount u B l)) ∧
      SelOut mp μ (gluePar 1 (4 * acap)) b' B' e₀ CP acap (A₀ + 2) T C Mo Ck X W ∧
      ∀ ω ∈ W.A, ∀ (M : Finset (Tl W.k)) (i : ι), ListOut (W.pt X ω M).dat' (S i) cw Cw := by
  obtain ⟨d₁, CP, Cc, hd₁, hCP, H1⟩ := sel_poly hE 1 B one_pos hB
  obtain ⟨d₂, hd₂, H2⟩ := out_run B hB
  refine ⟨min d₁ d₂, CP + 1, lt_min hd₁ hd₂, by linarith, fun M₀ hM₀ => ?_⟩
  obtain ⟨Cm₀, Cv₀, H1⟩ := H1 M₀
  obtain ⟨Ck₀, b', B', hb', hbB, H2⟩ := H2 M₀ hM₀ Cm₀ Cv₀ CP hCP
  refine ⟨Ck₀, b', B', hb', hbB, fun Mo hMo => ?_⟩
  obtain ⟨Cm, Cv, hag, H1⟩ := H1 Mo hMo
  obtain ⟨Ck, hCk, hCk₀, H2⟩ := H2 Mo hMo Cm Cv hag
  refine ⟨Ck, hCk, hCk₀, fun e₀ A₀ acap cs Cs CL Cl he hA₀ hcap hcs hCs hCL hCl => ?_⟩
  obtain ⟨L₀, c, u₁, hL₀, hc, hcP, hcm, hcv, H1⟩ := H1 cs Cs CL Cl hcs hCs hCL hCl
  obtain ⟨C, u₂, hC, H2⟩ := H2 c L₀ Cc e₀ A₀ acap CL hc hcP hcm hcv hL₀ he hA₀ hcap hCL
  obtain ⟨u₃, -, H3⟩ := glue_tiles 1 B one_pos (by linarith)
  refine ⟨c.cw, 16 * c.Cw, C, hc.last.2.2.1, by linarith [hc.last.2.2.2], hC,
    fun cst _ _ hcst2 => ⟨max (max u₁ u₂) (max u₃ 4), ?_⟩⟩
  intro u T M d h l _ hu hTu hs np _ hnp ι _ kk S tl htl hSP hTL Ω mp _ μ _ X S₁ hX
  have g1 : u₁ ≤ u := ((le_max_left _ _).trans (le_max_left _ _)).trans hu
  have g2 : u₂ ≤ u := ((le_max_right _ _).trans (le_max_left _ _)).trans hu
  have g3 : u₃ ≤ u := ((le_max_left _ _).trans (le_max_right _ _)).trans hu
  have hu4 : 4 ≤ u := ((le_max_right _ _).trans (le_max_right _ _)).trans hu
  have hu0 : 0 < u := by linarith
  have hs1 : PolyScale 1 B d₁ u T M d h l :=
    ⟨hs.clock, hs.grid, ⟨hs.energy.1.trans (min_le_left _ _), hs.energy.2⟩, hs.mesh, hs.side⟩
  have hs2 : PolyScale 1 B d₂ u T M d h l :=
    ⟨hs.clock, hs.grid, ⟨hs.energy.1.trans (min_le_right _ _), hs.energy.2⟩, hs.mesh, hs.side⟩
  obtain ⟨t1, -⟩ := H3 u T h l g3 hs.clock.1 hs.clock.2 hs.mesh.1 hs.mesh.2 hs.side.1 hs.side.2
  have hk0 : NeZero (glueCount u B l) := ⟨fun h0 => by
    rw [h0, Nat.cast_zero] at t1
    linarith⟩
  have hnp' : np = 6 * Host.tileLen l (glueCount u B l) := hnp
  obtain ⟨n, F, cg, cH, cP, R, Aw, P⟩ := H1 u T M d h l _ np g1 hs1 rfl hnp' _ _ _ hTL
  have hF := P.frame.2.1
  have hγ := hF.var.1
  obtain ⟨Ψ, hΨ, hΨμ, hΨX⟩ := path_past F.g (by linarith) hγ (out_mesh_sq (by linarith) hγ hs.grid)
    (P.frame.2.2.trans (hF.stages.1.monotone (Nat.zero_le _))) hF.stages.2.1 hF.stages.2.2.2.1 hX
  obtain ⟨ν, hout, hl⟩ := H2 u T M d h cs Cs Cl l _ np n g2
    (hTu ▸ mul_lt_mul_of_pos_right hcst2 hu0) hs2 rfl hnp' ι kk S tl htl hSP hTL F cg cH cP R Aw P Ω
    mp μ X Ψ hX.le hX.meas.1 (hΨ.mono le_rfl (gridPast_le _)) (hΨ.mono hX.le le_rfl) hΨμ hΨX
  exact ⟨out_obj u d h e₀ acap F cg R Aw (selCount u (glueCount u B l)) X Ψ ν,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hout, hl⟩

end AndersonEdge
