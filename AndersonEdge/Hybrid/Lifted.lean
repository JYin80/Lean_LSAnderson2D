module

public import AndersonEdge.Select.Out

/-!
# The residuals of all masks on the physical lattice

§33.2 [sub:hybrid-2], (33.1) [eq:L11]: the signed blocks `D_I = UD'_IUᵗ` and the distributed
diagonal `d_x = d'_{a(x)}/n_{a(x)}` of the selection of §32 [sec:admission], for every mask.
-/

@[expose] public section

open Matrix MeasureTheory
open Anderson2D Anderson2D.Flow Anderson2D.Assign Anderson2D.Spatial

noncomputable section

namespace AndersonEdge

variable {Ω : Type} {l l' : ℕ} [NeZero l] [NeZero l']

/-- The geometry of the tiles above the physical lattice, §33.1 [sub:hybrid-1]: the map of the two
grids, the division into fine tiles and supertiles, fine tiles of scaled side at least one,
supertiles of scaled diameter at most `w`, and at most `e^{12T}` fine tiles. -/
structure HybGeom (w T : ℝ) (W : SelObj Ω l l') : Prop where
  /-- The map of the grids; on the direct mesh it is the identity. -/
  map : LiftMap W.h W.h' W.η W.a₀
  /-- The tolerance of the map. -/
  tol : W.η ≤ 1 / 2
  /-- The numbers of tiles and supertiles on an axis. -/
  tiles : 4 ≤ W.k ∧ W.k ≤ l' ∧ 1 ≤ W.q ∧ W.q ≤ W.k
  /-- The scaled side of a fine tile. -/
  side : 1 ≤ W.h' * Host.tileLen l' W.k
  /-- The scaled diameter of a supertile. -/
  width : W.h' * ((Host.tileLen W.k W.q + 1) * (Host.tileLen l' W.k + 1)) ≤ w
  /-- The number of fine tiles. -/
  count : (W.k : ℝ) ^ 2 ≤ Real.exp (12 * T)

/-- The physical site `x` lies above the fine tile `a`; the physical tiles are unions of fibers,
§33.1 [sub:hybrid-1]. -/
def SelObj.Above (W : SelObj Ω l l') (a : Tl W.k) (x : Site l) : Prop :=
  InTile l' W.k a (fibreSite W.a₀ x)

/-- The physical site `x` lies above a supertile of the set `S`. -/
def SelObj.AboveSet (W : SelObj Ω l l') (S : Finset (Tl W.q)) (x : Site l) : Prop :=
  InSet l' W.k W.q S (fibreSite W.a₀ x)

/-- The absolute marked residual `(d')^{abs} = ∑_j|v_j − g_j|` of (32.5) [eq:L10] in physical units
on the lattice of the construction; it has no mask as an argument. -/
def SelObj.dAbs' (W : SelObj Ω l l') (ω : Ω) (b : Site l') : ℝ := ∑ j, |W.r ω j b|

/-- The absolute marked residual `d^{abs}` of (33.2) [eq:L12] on the physical lattice. -/
def SelObj.dAbs (W : SelObj Ω l l') (ω : Ω) (x : Site l) : ℝ := liftDiag W.a₀ (W.dAbs' ω) x

/-- The distributed diagonal `d_x = d'_{a(x)}/n_{a(x)}` of (33.1) [eq:L11] for the mask `M`. -/
def SelObj.dPhys (W : SelObj Ω l l') (ω : Ω) (M : Finset (Tl W.k)) (x : Site l) : ℝ :=
  liftDiag W.a₀ (W.dg ω M) x

/-- (33.1) [eq:L11]: for every mask the reference operator is the native one minus the lifted signed
blocks of the unmarked tiles and the distributed diagonal of the marked tiles, linearly over the
stages. -/
theorem hybrid_reference (W : SelObj Ω l l') (X : Ω → Site l → ℝ) (ω : Ω) (M : Finset (Tl W.k)) :
    (W.pt X ω M).base = Anderson2D.hopping l -
        ((∑ j, ∑ a ∈ Finset.univ \ M, liftMat W.a₀ (W.Bl ω j a)) +
          diagonal fun x => ((W.dPhys ω M x : ℝ) : ℂ)) ∧
      ∀ x, W.dPhys ω M x = open Classical in if ∃ a ∈ M, W.Above a x then
        (∑ j, W.r ω j (fibreSite W.a₀ x)) / fibreCard W.a₀ (fibreSite W.a₀ x) else 0 := by
  have h : ∀ j, liftMat W.a₀ (W.lay ω M j) =
      ∑ a ∈ Finset.univ \ M, liftMat W.a₀ (W.Bl ω j a) := fun j => by
    unfold liftMat SelObj.lay
    rw [Matrix.mul_sum, Matrix.sum_mul]
  refine ⟨?_, fun x => ?_⟩
  · unfold LiftData.base LiftData.resid residSum SelObj.pt GluePar.point SelObj.dPhys
    simp only [h]
  · unfold SelObj.dPhys liftDiag SelObj.dg SelObj.Above
    split_ifs <;> simp

omit [NeZero l'] in
/-- A sum over the sites above `Y` of a function of the fiber counts each `b ∈ Y` with `n_b`, in
the notation of (33.1) [eq:L11]. -/
private lemma lifted_sum_fibre (a₀ : ZMod l → ZMod l') (g : Site l' → ℝ) (Y : Finset (Site l')) :
    ∑ x with fibreSite a₀ x ∈ Y, g (fibreSite a₀ x) = ∑ b ∈ Y, (fibreCard a₀ b : ℝ) * g b := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := fibreSite a₀) (t := Y)
    fun x hx => (Finset.mem_filter.1 hx).2]
  refine Finset.sum_congr rfl fun b hb => ?_
  have e : (Finset.univ.filter fun x => fibreSite a₀ x ∈ Y).filter (fun x => fibreSite a₀ x = b) =
      Finset.univ.filter fun x : Site l => fibreSite a₀ x = b := by
    rw [Finset.filter_filter]
    exact Finset.filter_congr fun x _ => ⟨fun h => h.2, fun h => ⟨h ▸ hb, h⟩⟩
  rw [e, Finset.sum_congr rfl fun x hx => congrArg g (Finset.mem_filter.1 hx).2, Finset.sum_const,
    nsmul_eq_mul]
  unfold fibreCard
  rfl

/-- The fiber sums of (33.1) [eq:L11] and (33.2) [eq:L12] over the sites above any set `Y`: the
distributed vector has the same first norm, and the second norm is weighted by `1/n_a`. -/
theorem lift_fibre_sum {a₀ : ZMod l → ZMod l'} (ha : Function.Surjective a₀) (v : Site l' → ℝ)
    (Y : Finset (Site l')) :
    ∑ x with fibreSite a₀ x ∈ Y, liftDiag a₀ v x = ∑ b ∈ Y, v b ∧
      ∑ x with fibreSite a₀ x ∈ Y, |liftDiag a₀ v x| = ∑ b ∈ Y, |v b| ∧
      ∑ x with fibreSite a₀ x ∈ Y, liftDiag a₀ v x ^ 2 = ∑ b ∈ Y, v b ^ 2 / fibreCard a₀ b := by
  have hn : ∀ b : Site l', (fibreCard a₀ b : ℝ) ≠ 0 := fun b => by
    obtain ⟨s, hs⟩ := ha b.1
    obtain ⟨t, ht⟩ := ha b.2
    have h : 0 < fibreCard a₀ b := Finset.card_pos.2
      ⟨(s, t), Finset.mem_filter.2 ⟨Finset.mem_univ _, Prod.ext hs ht⟩⟩
    exact_mod_cast h.ne'
  refine ⟨?_, ?_, ?_⟩
  · refine (lifted_sum_fibre a₀ (fun b => v b / fibreCard a₀ b) Y).trans
      (Finset.sum_congr rfl fun b _ => ?_)
    exact mul_div_cancel₀ (v b) (hn b)
  · refine (lifted_sum_fibre a₀ (fun b => |v b / fibreCard a₀ b|) Y).trans
      (Finset.sum_congr rfl fun b _ => ?_)
    rw [abs_div, Nat.abs_cast]
    exact mul_div_cancel₀ |v b| (hn b)
  · refine (lifted_sum_fibre a₀ (fun b => (v b / fibreCard a₀ b) ^ 2) Y).trans
      (Finset.sum_congr rfl fun b _ => ?_)
    have := hn b
    field_simp

/-- The diagonal of every mask is bounded by the absolute residual at every site, and it vanishes
off the marked tiles, §33.2 [sub:hybrid-2]. -/
theorem hybrid_dPhys_le (W : SelObj Ω l l') (ω : Ω) (M : Finset (Tl W.k)) (x : Site l) :
    0 ≤ W.dAbs ω x ∧ |W.dPhys ω M x| ≤ W.dAbs ω x ∧
      ((∀ a ∈ M, ¬ W.Above a x) → W.dPhys ω M x = 0) := by
  have h1 : 0 ≤ W.dAbs' ω (fibreSite W.a₀ x) := Finset.sum_nonneg fun j _ => abs_nonneg _
  have h2 : |W.dg ω M (fibreSite W.a₀ x)| ≤ W.dAbs' ω (fibreSite W.a₀ x) := by
    unfold SelObj.dg
    split_ifs
    · exact Finset.abs_sum_le_sum_abs _ _
    · rw [abs_zero]
      exact h1
  unfold SelObj.dAbs SelObj.dPhys liftDiag
  refine ⟨div_nonneg h1 (Nat.cast_nonneg _), ?_, fun h => ?_⟩
  · rw [abs_div, Nat.abs_cast]
    exact div_le_div_of_nonneg_right h2 (Nat.cast_nonneg _)
  · have h3 : W.dg ω M (fibreSite W.a₀ x) = 0 := by
      unfold SelObj.dg
      exact ite_eq_right fun ⟨a, ha, hx⟩ => h a ha hx
    rw [h3, zero_div]

/-- Every physical site lies above exactly one fine tile, and the sites above different supertiles
are disjoint, §33.2 [sub:hybrid-2]. -/
theorem hybrid_tiles {w T : ℝ} {W : SelObj Ω l l'} (hG : HybGeom w T W)
    (hs : ∀ a : Tl W.k, ∃! A : Tl W.q, InSuper W.k W.q A a) :
    (∀ x, ∃! a, W.Above a x) ∧
      ∀ S S' : Finset (Tl W.q), Disjoint S S' → ∀ x, ¬ (W.AboveSet S x ∧ W.AboveSet S' x) := by
  have hk : 4 ≤ W.k := hG.tiles.1
  have : NeZero W.k := ⟨by omega⟩
  have hu : ∀ (x : Site l') (a b : Tl W.k), InTile l' W.k a x → InTile l' W.k b x → a = b :=
    fun x a b ha hb => (run_tile_eq hk ha).symm.trans (run_tile_eq hk hb)
  refine ⟨fun x => ?_, fun S S' hd x h => ?_⟩
  · have hk1 : 1 ≤ W.k := by omega
    have hx : W.Above (⟨_, (Host.tileOf_spec hk1 (fibreSite W.a₀ x).1).1⟩,
        ⟨_, (Host.tileOf_spec hk1 (fibreSite W.a₀ x).2).1⟩) x := ⟨rfl, rfl⟩
    exact ⟨_, hx, fun b hb => hu _ _ _ hb hx⟩
  · obtain ⟨⟨A, hA, a, hAa, hax⟩, ⟨A', hA', a', hAa', hax'⟩⟩ := h
    obtain rfl := hu _ _ _ hax hax'
    obtain rfl := (hs a).unique hAa hAa'
    exact Finset.disjoint_left.1 hd hA hA'

end AndersonEdge
