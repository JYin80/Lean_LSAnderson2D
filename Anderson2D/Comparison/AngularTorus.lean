module

public import Anderson2D.Comparison.MaskLaw
public import Anderson2D.Sampling.SpecAvg
public import Anderson2D.Transmission.Redheffer
public import Anderson2D.Transmission.Params
public import Anderson2D.Scatter.Trace
public import Anderson2D.Boundary.Angular

/-!
# The incident estimate on the torus, §46.1.1

The row contribution of one site to the data energy, the mean update coefficient of an ordinary
copy read from the aggregate matrix, and the incident estimate (38.27) with error (38.28) on
the torus, summed over the candidates, for clock and completed statuses and every port
transform at a port site outside the cells.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Complex Filter
open scoped ENNReal NNReal

noncomputable section

set_option synthInstance.maxSize 256

namespace Anderson2D.Comparison

open Anderson2D.Transmission Anderson2D.Transmission.Resonant Anderson2D.Boundary
  Anderson2D.Sampling

section Rows

variable {N : ℕ} [NeZero N]

/-- The row contribution `d_o(f) = Σ_v |S_{ov}|² (f(o) - f(v))²` to the data energy
(§46.1.1). -/
def rowEnergy (S : Matrix (Site N) (Site N) ℂ) (f : Site N → ℝ) (o : Site N) : ℝ :=
  ∑ v, ‖S o v‖ ^ 2 * (f o - f v) ^ 2

/-- The mean update coefficient `μ_o` of an ordinary copy at a contact of aggregate strength `a`
and aggregate reflection `r` (§37.2.1): copy strength `σβ`, copy reflection
`1 + (σβ/a)(r - 1)`. -/
def aggCopyMean (χ : ℝ → ℝ) (Astar σ τ : ℝ) (n : ℕ) (a : ℝ) (r : ℂ) : ℂ :=
  closeMean (copyLaw χ Astar σ τ n 0) (copyStrengths σ τ n 0)
    (1 + ((copyStrengths σ τ n 0 / a : ℝ) : ℂ) * (r - 1))

end Rows

/-! ### The cell of a candidate on the torus -/

section Cell

variable (N L : ℕ) [NeZero N] (o : Site N)

/-- The torus site of a cell coordinate of the candidate `o` (§46.1.1). -/
def angularTorus_slot (s : CellSlot L) : Site N := cellEmb N o (slotPlane L s)

/-- The sites of the cell of `o` and of its exterior neighbour layer. -/
def angularTorus_sites : Finset (Site N) := Finset.univ.image (angularTorus_slot N L o)

/-- The sites outside the cell of `o` and its layer. -/
abbrev angularTorus_ExtSite := {x : Site N // x ∉ angularTorus_sites N L o}

/-- The torus matrix on the layer and the outside sites. -/
def angularTorus_outer (Q : Matrix (Site N) (Site N) ℂ) :
    Matrix (LayerIdx (80 * L - 12) ⊕ angularTorus_ExtSite N L o)
      (LayerIdx (80 * L - 12) ⊕ angularTorus_ExtSite N L o) ℂ :=
  Q.submatrix (Sum.elim (fun q => angularTorus_slot N L o (some (Sum.inr q))) Subtype.val)
    (Sum.elim (fun q => angularTorus_slot N L o (some (Sum.inr q))) Subtype.val)

/-- The exterior matrix `T` seen from the layer of the cell of `o`: the layer block of `Q` with
the outside sites eliminated (the exterior of (38.27) [eq:AC10]). -/
def angularTorus_ext (Q : Matrix (Site N) (Site N) ℂ) :
    Matrix (LayerIdx (80 * L - 12)) (LayerIdx (80 * L - 12)) ℂ :=
  schurC (angularTorus_outer N L o Q)

/-- The potential of a cell coordinate `y` placed on the cell of `o`, with the root shifted
by `d`. -/
def angularTorus_pot (y : CellCoord L) (d : ℝ) : Site N → ℝ :=
  fun x => ∑ s, if angularTorus_slot N L o s = x then rootShift L d y s else 0

/-- The torus matrix with the exterior part `Q`, the cell potential `y` (root shifted by `d`)
and root strength `a`: `Q + diag(y) - i a e_o e_oᵀ`. -/
def angularTorus_mat (Q : Matrix (Site N) (Site N) ℂ) (y : CellCoord L) (d a : ℝ) :
    Matrix (Site N) (Site N) ℂ :=
  Q + Matrix.diagonal (fun x => ((angularTorus_pot N L o y d x : ℝ) : ℂ)) -
    Complex.I • Matrix.diagonal (fun x => if x = o then (a : ℂ) else 0)

end Cell

/-! ### The port transform as an exterior coupling -/

section Port

variable {N : ℕ} [NeZero N]

/-- The coupling `-2 i a z / (1 - z)` that the port transform `S ↦ S(z)` adds at a port site of
strength `a` (§46.1.4). -/
def angularTorus_portCoupling (a : ℝ) (z : ℂ) : ℂ := -(2 * Complex.I * a * z / (1 - z))

/-- The exterior matrix of a torus sample with the port transform at `j`:
`Ĥ - E - i diag(a)` with the coupling `-2 i a_j z / (1 - z)` added at `j`. -/
def angularTorus_portMat (V a : Site N → ℝ) (E : ℝ) (j : Site N) (z : ℂ) :
    Matrix (Site N) (Site N) ℂ :=
  scatArg (torusHam N V) a E 0 +
    Matrix.diagonal (fun x => if x = j then angularTorus_portCoupling (a j) z else 0)

end Port

/-! ### Quadratic forms -/

section Forms

variable {ι : Type*} [Fintype ι]

/-- The squared norm is nonnegative. -/
private theorem angularTorus_vecSq_nonneg (v : ι → ℂ) : 0 ≤ vecSq v :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- The quadratic form of a real symmetric matrix is real. -/
private theorem angularTorus_realForm_im (S : Matrix ι ι ℝ) (hS : Sᵀ = S) (v : ι → ℂ) :
    (star v ⬝ᵥ (S.map (fun t : ℝ => (t : ℂ)) *ᵥ v)).im = 0 := by
  have h1 : (star v ⬝ᵥ (S.map (fun t : ℝ => (t : ℂ)) *ᵥ v)).im =
      ∑ i, ∑ j, S i j * (star (v i) * v j).im := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Complex.im_sum, Matrix.map_apply]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [Pi.star_apply, Complex.mul_im, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im]
    ring
  have h2 : ∀ i j, (star (v j) * v i).im = -(star (v i) * v j).im := by
    intro i j
    simp only [Complex.star_def, Complex.mul_im, Complex.conj_re, Complex.conj_im]
    ring
  have h3 : ∑ i, ∑ j, S i j * (star (v i) * v j).im =
      -∑ i, ∑ j, S i j * (star (v i) * v j).im := by
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have := congrFun (congrFun hS i) j
    rw [Matrix.transpose_apply] at this
    rw [h2, ← this]
    ring
  rw [h1]
  linarith

variable [DecidableEq ι]

/-- The imaginary part of the quadratic form of a diagonal matrix. -/
private theorem angularTorus_diag_form_im (d : ι → ℂ) (v : ι → ℂ) :
    (star v ⬝ᵥ (Matrix.diagonal d *ᵥ v)).im = ∑ x, (d x).im * ‖v x‖ ^ 2 := by
  simp only [Matrix.mulVec_diagonal, dotProduct, Pi.star_apply, Complex.im_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [show star (v x) * (d x * v x) = d x * (star (v x) * v x) by ring, Complex.star_def,
    Complex.conj_mul', ← Complex.ofReal_pow, Complex.mul_im, Complex.ofReal_im,
    Complex.ofReal_re, mul_zero, zero_add]

/-- The quadratic form of a principal submatrix along an injective map is the quadratic form of
the matrix at the vector extended by zero. -/
private theorem angularTorus_form_submatrix {κ : Type*} [Fintype κ] (Q : Matrix ι ι ℂ)
    {f : κ → ι} (hf : Function.Injective f) (v : κ → ℂ) :
    star v ⬝ᵥ (Q.submatrix f f *ᵥ v) =
      star (fun x => ∑ i, if f i = x then v i else 0) ⬝ᵥ
        (Q *ᵥ fun x => ∑ i, if f i = x then v i else 0) ∧
      vecSq v = vecSq (fun x => ∑ i, if f i = x then v i else 0) := by
  set u : ι → ℂ := fun x => ∑ i, if f i = x then v i else 0 with hu
  have hval : ∀ i, u (f i) = v i := fun i => by
    simp only [hu]
    rw [Finset.sum_eq_single i
      (fun j _ hj => ite_eq_right_iff.2 fun h => absurd (hf h) hj) (by simp)]
    simp
  have hzero : ∀ x, (∀ i, f i ≠ x) → u x = 0 := fun x hx => by
    simp only [hu]
    exact Finset.sum_eq_zero fun i _ => ite_eq_right_iff.2 fun h => absurd h (hx i)
  have hsum : ∀ g : ι → ℂ, (∀ x, (∀ i, f i ≠ x) → g x = 0) → ∑ x, g x = ∑ i, g (f i) := by
    intro g hg
    classical
    rw [← Finset.sum_image (fun i _ j _ h => hf h)]
    refine (Finset.sum_subset (Finset.subset_univ _) fun x _ hx => hg x fun i hi => ?_).symm
    exact hx (Finset.mem_image.2 ⟨i, Finset.mem_univ _, hi⟩)
  have hsumR : ∀ g : ι → ℝ, (∀ x, (∀ i, f i ≠ x) → g x = 0) → ∑ x, g x = ∑ i, g (f i) := by
    intro g hg
    classical
    rw [← Finset.sum_image (fun i _ j _ h => hf h)]
    refine (Finset.sum_subset (Finset.subset_univ _) fun x _ hx => hg x fun i hi => ?_).symm
    exact hx (Finset.mem_image.2 ⟨i, Finset.mem_univ _, hi⟩)
  have hQu : ∀ i, (Q *ᵥ u) (f i) = (Q.submatrix f f *ᵥ v) i := fun i => by
    simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply]
    rw [hsum _ fun x hx => by rw [hzero x hx, mul_zero]]
    simp only [hval]
  refine ⟨?_, ?_⟩
  · simp only [dotProduct]
    rw [hsum _ fun x hx => by simp [hzero x hx]]
    simp only [Pi.star_apply, hval, hQu]
  · simp only [vecSq]
    rw [hsumR _ fun x hx => by simp [hzero x hx]]
    simp only [hval]

/-- A principal submatrix of a matrix absorbing `η` along an injective map absorbs `η`. -/
private theorem angularTorus_absorbs_submatrix {κ : Type*} [Fintype κ] [DecidableEq κ]
    {Q : Matrix ι ι ℂ} {η : ℝ} (hQ : AbsorbsOn Q 1 η) {f : κ → ι}
    (hf : Function.Injective f) : AbsorbsOn (Q.submatrix f f) 1 η := by
  intro v
  obtain ⟨h1, h2⟩ := angularTorus_form_submatrix Q hf v
  have := hQ (fun x => ∑ i, if f i = x then v i else 0)
  rw [Matrix.one_mulVec] at this ⊢
  rw [h1, h2]
  exact this

/-- A passive matrix absorbs `0`. -/
private theorem angularTorus_absorbs_zero {Q : Matrix ι ι ℂ} (hQ : IsPassive Q) :
    AbsorbsOn Q 1 0 := fun v => by
  rw [zero_mul]
  exact hQ v

/-- With an invertible lower block, a matrix is invertible exactly when its Schur complement
is. -/
private theorem angularTorus_schur_unit {κ : Type*} [Fintype κ] [DecidableEq κ]
    {M : Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ} (h₂₂ : IsUnit M.toBlocks₂₂.det) :
    IsUnit M.det ↔ IsUnit (schurC M).det := by
  let _ := M.toBlocks₂₂.invertibleOfIsUnitDet h₂₂
  have h := Matrix.det_fromBlocks₂₂ M.toBlocks₁₁ M.toBlocks₁₂ M.toBlocks₂₁ M.toBlocks₂₂
  rw [Matrix.fromBlocks_toBlocks, Matrix.invOf_eq_nonsing_inv] at h
  rw [h, IsUnit.mul_iff, schurC]
  exact ⟨fun h' => h'.2, fun h' => ⟨h₂₂, h'⟩⟩

omit [Fintype ι] [DecidableEq ι] in
/-- The Schur complement of a complex symmetric matrix is complex symmetric. -/
private theorem angularTorus_schurC_symm {κ : Type*} [Fintype κ] [DecidableEq κ]
    {M : Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ} (hM : Mᵀ = M) : (schurC M)ᵀ = schurC M := by
  have h11 : (M.toBlocks₁₁)ᵀ = M.toBlocks₁₁ := by
    ext i j; exact congrFun (congrFun hM (Sum.inl i)) (Sum.inl j)
  have h22 : (M.toBlocks₂₂)ᵀ = M.toBlocks₂₂ := by
    ext i j; exact congrFun (congrFun hM (Sum.inr i)) (Sum.inr j)
  have h12 : (M.toBlocks₁₂)ᵀ = M.toBlocks₂₁ := by
    ext i j; exact congrFun (congrFun hM (Sum.inr i)) (Sum.inl j)
  have h21 : (M.toBlocks₂₁)ᵀ = M.toBlocks₁₂ := by
    ext i j; exact congrFun (congrFun hM (Sum.inl i)) (Sum.inr j)
  simp only [schurC, Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_nonsing_inv,
    h11, h22, h12, h21, Matrix.mul_assoc]

end Forms

/-! ### The cell embedded in the torus -/

section Embed

/-- The plane points of the cell slots have both coordinates in `[-(10 L + 1), 10 L + 1]`. -/
private theorem angularTorus_slotPlane_bound {L : ℕ} (hL : 1 ≤ L) (s : CellSlot L) :
    (-(10 * (L : ℤ) + 1) ≤ (slotPlane L s).1 ∧ (slotPlane L s).1 ≤ 10 * L + 1) ∧
      (-(10 * (L : ℤ) + 1) ≤ (slotPlane L s).2 ∧ (slotPlane L s).2 ≤ 10 * L + 1) := by
  have hcell : ∀ x : Plane, x ∈ cellSet L →
      (-(10 * (L : ℤ) + 1) ≤ x.1 ∧ x.1 ≤ 10 * L + 1) ∧
        (-(10 * (L : ℤ) + 1) ≤ x.2 ∧ x.2 ≤ 10 * L + 1) := by
    intro x hx
    simp only [cellSet, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hx
    omega
  rcases s with _ | s | q
  · simp only [slotPlane, Prod.fst_zero, Prod.snd_zero]
    constructor <;> constructor <;> omega
  · exact hcell _ (Finset.mem_of_mem_erase s.property)
  · have hq : layerSite L q ∈ Set.range (layerSite L) := ⟨q, rfl⟩
    rw [(layerSite_spec L hL).2] at hq
    obtain ⟨-, x, hx, hadj⟩ := hq
    simp only [cellSet, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hx
    simp only [planeAdj] at hadj
    change (-(10 * (L : ℤ) + 1) ≤ (layerSite L q).1 ∧ (layerSite L q).1 ≤ 10 * L + 1) ∧
      (-(10 * (L : ℤ) + 1) ≤ (layerSite L q).2 ∧ (layerSite L q).2 ≤ 10 * L + 1)
    omega

/-- The plane points of distinct cell slots are distinct. -/
private theorem angularTorus_slotPlane_injective {L : ℕ} (hL : 1 ≤ L) :
    Function.Injective (slotPlane L) := by
  have h0 : (0 : Plane) ∈ cellSet L := by
    simp only [cellSet, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Prod.fst_zero,
      Prod.snd_zero]
    omega
  have hlay : ∀ q, slotPlane L (some (Sum.inr q)) ∉ cellSet L := fun q => by
    have hq : slotPlane L (some (Sum.inr q)) ∈ Set.range (layerSite L) := ⟨q, rfl⟩
    rw [(layerSite_spec L hL).2] at hq
    exact hq.1
  intro s s' h
  rcases s with _ | s | q <;> rcases s' with _ | s' | q'
  · rfl
  · exact absurd h.symm (Finset.ne_of_mem_erase s'.property)
  · exact absurd (h ▸ h0) (hlay q')
  · exact absurd h (Finset.ne_of_mem_erase s.property)
  · have : s = s' := Subtype.ext h
    rw [this]
  · exact absurd (h ▸ Finset.mem_of_mem_erase s.property) (hlay q')
  · exact absurd (h.symm ▸ h0) (hlay q)
  · exact absurd (h.symm ▸ Finset.mem_of_mem_erase s'.property) (hlay q)
  · have : q = q' := (layerSite_spec L hL).1 h
    rw [this]

/-- Two integers at distance less than `N` with equal residues are equal. -/
private theorem angularTorus_int_eq {N : ℕ} {a b : ℤ} (h : |b - a| < N)
    (hab : (a : ZMod N) = (b : ZMod N)) : a = b := by
  have hd : (N : ℤ) ∣ b - a := (ZMod.intCast_eq_intCast_iff_dvd_sub a b N).mp hab
  have := Int.eq_zero_of_abs_lt_dvd hd h
  omega

/-- On a torus of side `N ≥ 20 L + 4` the cell slots of a candidate are placed injectively. -/
private theorem angularTorus_slot_injective {N L : ℕ} [NeZero N] (hL : 1 ≤ L)
    (hN : 20 * L + 4 ≤ N) (o : Site N) : Function.Injective (angularTorus_slot N L o) := by
  intro s s' h
  simp only [angularTorus_slot, cellEmb] at h
  have h' := add_left_cancel h
  rw [Prod.mk.injEq] at h'
  have hb := angularTorus_slotPlane_bound hL s
  have hb' := angularTorus_slotPlane_bound hL s'
  have hN' : (20 * (L : ℤ) + 4) ≤ N := by exact_mod_cast hN
  refine angularTorus_slotPlane_injective hL (Prod.ext ?_ ?_)
  · exact angularTorus_int_eq (by rw [abs_lt]; constructor <;> omega) h'.1
  · exact angularTorus_int_eq (by rw [abs_lt]; constructor <;> omega) h'.2

/-- The layer slots and the outside sites are placed injectively. -/
private theorem angularTorus_outer_injective {N L : ℕ} [NeZero N] (hL : 1 ≤ L)
    (hN : 20 * L + 4 ≤ N) (o : Site N) :
    Function.Injective (Sum.elim (fun q => angularTorus_slot N L o (some (Sum.inr q)))
      (Subtype.val : angularTorus_ExtSite N L o → Site N)) := by
  have hinj := angularTorus_slot_injective hL hN o
  rintro (q | x) (q' | x') h
  · simp only [Sum.elim_inl] at h
    have := hinj h
    simp only [Option.some.injEq, Sum.inr.injEq] at this
    rw [this]
  · simp only [Sum.elim_inl, Sum.elim_inr] at h
    exact absurd (h ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _)) x'.property
  · simp only [Sum.elim_inl, Sum.elim_inr] at h
    exact absurd (h.symm ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _)) x.property
  · simp only [Sum.elim_inr] at h
    rw [Subtype.ext h]

end Embed

/-! ### The torus matrix on the cell -/

section TorusCell

variable {N L : ℕ} [NeZero N]

/-- The hopping matrix of the torus is symmetric. -/
private theorem angularTorus_hopping_transpose : (hopping N)ᵀ = hopping N := by
  ext x y
  have h₁ : ∀ e : Site N, (x = y + e) ↔ (y = x - e) := fun e => by
    constructor <;> rintro rfl <;> abel
  have h₂ : ∀ e : Site N, (x = y - e) ↔ (y = x + e) := fun e => by
    constructor <;> rintro rfl <;> abel
  simp only [Matrix.transpose_apply, hopping, Matrix.of_apply, h₁, h₂]
  ring

/-- The torus Hamiltonian is symmetric. -/
private theorem angularTorus_torusHam_transpose (V : Site N → ℝ) :
    (torusHam N V)ᵀ = torusHam N V := by
  have : ((hopping N).map Complex.re)ᵀ = (hopping N).map Complex.re := by
    rw [← Matrix.transpose_map, angularTorus_hopping_transpose]
  simp only [torusHam, Matrix.transpose_add, this, Matrix.diagonal_transpose]

/-- The exterior matrix of a symmetric passive `Q`, invertible on the outside sites, is
symmetric and passive: the hypotheses `Tᵀ = T`, `IsPassive T` of (38.27) [eq:AC10]. -/
theorem angularTorus_ext_spec {L : ℕ} (hL : 1 ≤ L) (hN : 20 * L + 4 ≤ N) (o : Site N)
    {Q : Matrix (Site N) (Site N) ℂ} (hQs : Qᵀ = Q) (hQp : IsPassive Q)
    (hX : IsUnit (Q.submatrix (Subtype.val : angularTorus_ExtSite N L o → Site N) Subtype.val).det) :
    (angularTorus_ext N L o Q)ᵀ = angularTorus_ext N L o Q ∧
      IsPassive (angularTorus_ext N L o Q) := by
  have hsym : (angularTorus_outer N L o Q)ᵀ = angularTorus_outer N L o Q := by
    rw [angularTorus_outer, Matrix.transpose_submatrix, hQs]
  have habs : AbsorbsOn (angularTorus_outer N L o Q) 1 0 :=
    angularTorus_absorbs_submatrix (angularTorus_absorbs_zero hQp)
      (angularTorus_outer_injective hL hN o)
  obtain ⟨h1, h2⟩ := schur_passive le_rfl hsym habs hX
  refine ⟨h1, fun v => ?_⟩
  have := h2 v
  rw [Matrix.one_mulVec] at this
  have h0 := angularTorus_vecSq_nonneg v
  unfold angularTorus_ext
  linarith


/-- Lattice adjacency is symmetric. -/
private theorem angularTorus_planeAdj_comm (x y : Plane) : planeAdj x y ↔ planeAdj y x := by
  simp only [planeAdj]
  rw [← Int.natAbs_neg (x.1 - y.1), ← Int.natAbs_neg (x.2 - y.2), neg_sub, neg_sub]

/-- The four neighbours of the root lie in the cell. -/
private theorem angularTorus_adj_zero (hL : 1 ≤ L) {y : Plane} (h : planeAdj 0 y) :
    y ∈ cellSet L := by
  simp only [planeAdj, Prod.fst_zero, Prod.snd_zero, zero_sub, Int.natAbs_neg] at h
  simp only [cellSet, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  omega

/-- For torus side `N ≥ 20 L + 4` the torus hopping between two points of the box of radius
`10 L + 1` about a candidate is the lattice adjacency. -/
private theorem angularTorus_hopping (hN : 20 * L + 4 ≤ N) (o : Site N) {x y : Plane}
    (hx : (-(10 * (L : ℤ) + 1) ≤ x.1 ∧ x.1 ≤ 10 * L + 1) ∧
      (-(10 * (L : ℤ) + 1) ≤ x.2 ∧ x.2 ≤ 10 * L + 1))
    (hy : (-(10 * (L : ℤ) + 1) ≤ y.1 ∧ y.1 ≤ 10 * L + 1) ∧
      (-(10 * (L : ℤ) + 1) ≤ y.2 ∧ y.2 ≤ 10 * L + 1)) :
    hopping N (cellEmb N o x) (cellEmb N o y) = if planeAdj x y then 1 else 0 := by
  have hN' : (20 * (L : ℤ) + 4) ≤ N := by exact_mod_cast hN
  have h1 : ∀ a b : ℤ, (-(10 * (L : ℤ) + 1) ≤ a ∧ a ≤ 10 * L + 1) →
      (-(10 * (L : ℤ) + 1) ≤ b ∧ b ≤ 10 * L + 1) →
      ∀ d : ℤ, -1 ≤ d → d ≤ 1 → ((a : ZMod N) = (b : ZMod N) + (d : ZMod N) ↔ a = b + d) := by
    intro a b ha hb d hd1 hd2
    refine ⟨fun h => ?_, fun h => by rw [h]; push_cast; rfl⟩
    have h' : (a : ZMod N) = ((b + d : ℤ) : ZMod N) := by push_cast; exact h
    exact angularTorus_int_eq (by rw [abs_lt]; constructor <;> omega) h'
  have key : ∀ (v : Site N) (e : Plane), -1 ≤ e.1 → e.1 ≤ 1 → -1 ≤ e.2 → e.2 ≤ 1 →
      v = ((e.1 : ZMod N), (e.2 : ZMod N)) →
      (cellEmb N o y = cellEmb N o x + v ↔ y.1 = x.1 + e.1 ∧ y.2 = x.2 + e.2) := by
    intro v e he1 he2 he3 he4 hv
    subst hv
    unfold cellEmb
    rw [add_assoc, add_right_inj, Prod.ext_iff]
    simp only [Prod.fst_add, Prod.snd_add]
    rw [h1 _ _ hy.1 hx.1 _ he1 he2, h1 _ _ hy.2 hx.2 _ he3 he4]
  have c1 := key (1, 0) (1, 0) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by simp)
  have c3 := key (0, 1) (0, 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by simp)
  have c2 := key (-(1, 0)) (-1, 0) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by simp)
  have c4 := key (-(0, 1)) (0, -1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by simp)
  rw [← sub_eq_add_neg] at c2 c4
  simp only [hopping, Matrix.of_apply, c1, c2, c3, c4]
  unfold planeAdj
  split_ifs <;> first | (norm_num; done) | (exfalso; omega)

/-- A lattice neighbour of a point of the cell lies in the cell or in its layer. -/
private theorem angularTorus_adj_mem (hL : 1 ≤ L) (o : Site N) {p p' : Plane}
    (hp : p ∈ cellSet L) (hadj : planeAdj p p') :
    cellEmb N o p' ∈ angularTorus_sites N L o := by
  simp only [angularTorus_sites, Finset.mem_image, Finset.mem_univ, true_and, angularTorus_slot]
  by_cases hp' : p' ∈ cellSet L
  · by_cases h0 : p' = 0
    · exact ⟨none, by rw [h0]; rfl⟩
    · exact ⟨some (Sum.inl ⟨p', Finset.mem_erase.2 ⟨h0, hp'⟩⟩), rfl⟩
  · have hr : p' ∈ Set.range (layerSite L) := by
      rw [(layerSite_spec L hL).2]
      exact ⟨hp', p, hp, hadj⟩
    obtain ⟨q, hq⟩ := hr
    exact ⟨some (Sum.inr q), by simp [slotPlane, hq]⟩

/-- The torus hopping from a point of the cell to a site outside the cell and its layer
vanishes. -/
private theorem angularTorus_hopping_out (hL : 1 ≤ L) (o : Site N) {p : Plane}
    (hp : p ∈ cellSet L) {x : Site N} (hx : x ∉ angularTorus_sites N L o) :
    hopping N (cellEmb N o p) x = 0 := by
  have hsh : ∀ e : Plane, planeAdj p (p + e) →
      cellEmb N o p + ((e.1 : ZMod N), (e.2 : ZMod N)) ≠ x :=
    fun e he h => hx (by
      rw [← h]
      have := angularTorus_adj_mem hL o hp he
      simpa [cellEmb, add_assoc] using this)
  have e1 := hsh (1, 0) (by simp [planeAdj])
  have e2 := hsh (-1, 0) (by simp [planeAdj])
  have e3 := hsh (0, 1) (by simp [planeAdj])
  have e4 := hsh (0, -1) (by simp [planeAdj])
  simp only [Int.cast_one, Int.cast_zero, Int.cast_neg] at e1 e2 e3 e4
  have n2 : x ≠ cellEmb N o p - (1, 0) := by rintro rfl; exact e2 (by simp [sub_eq_add_neg])
  have n4 : x ≠ cellEmb N o p - (0, 1) := by rintro rfl; exact e4 (by simp [sub_eq_add_neg])
  simp [hopping, Ne.symm e1, Ne.symm e3, n2, n4]

/-- The response coordinates as cell slots: the root, the punctured cell and the layer. -/
def angularTorus_toSlot (L : ℕ) : Unit ⊕ (punctSet L ⊕ LayerIdx (80 * L - 12)) → CellSlot L
  | Sum.inl _ => none
  | Sum.inr s => some s

/-- The response coordinates are the cell slots. -/
private theorem angularTorus_toSlot_bij : Function.Bijective (angularTorus_toSlot L) := by
  constructor
  · rintro (⟨⟩ | s) (⟨⟩ | s') h <;> simp_all [angularTorus_toSlot]
  · rintro (_ | s)
    · exact ⟨Sum.inl (), rfl⟩
    · exact ⟨Sum.inr s, rfl⟩

/-- The root slot is placed at the candidate. -/
private theorem angularTorus_slot_none (o : Site N) : angularTorus_slot N L o none = o := by
  simp [angularTorus_slot, slotPlane, cellEmb]

/-- Every slot is placed on the cell of the candidate. -/
private theorem angularTorus_slot_mem (o : Site N) (s : CellSlot L) :
    angularTorus_slot N L o s ∈ angularTorus_sites N L o :=
  Finset.mem_image_of_mem _ (Finset.mem_univ _)

/-- The potential placed on the cell at a slot is the slot coordinate, shifted at the root. -/
private theorem angularTorus_pot_slot (hL : 1 ≤ L) (hN : 20 * L + 4 ≤ N) (o : Site N)
    (y : CellCoord L) (d : ℝ) (s : CellSlot L) :
    angularTorus_pot N L o y d (angularTorus_slot N L o s) = rootShift L d y s := by
  have hinj := angularTorus_slot_injective hL hN o
  unfold angularTorus_pot
  rw [Finset.sum_eq_single s (fun s' _ hs' => ite_eq_right_iff.2 fun h => absurd (hinj h) hs')
    (by simp)]
  simp

/-- No potential is placed outside the cell and its layer. -/
private theorem angularTorus_pot_out (o : Site N) (y : CellCoord L) (d : ℝ) {x : Site N}
    (hx : x ∉ angularTorus_sites N L o) : angularTorus_pot N L o y d x = 0 := by
  unfold angularTorus_pot
  refine Finset.sum_eq_zero fun s _ => ite_eq_right_iff.2 fun h => ?_
  exact absurd (h ▸ angularTorus_slot_mem o s) hx

/-- The entries of the torus matrix on the cell and its layer: adjacency, and on the diagonal
the cell coordinate minus `E`, with `-i a` at the root. -/
private theorem angularTorus_mat_slot (hL : 1 ≤ L) (hN : 20 * L + 4 ≤ N) (o : Site N)
    {Q : Matrix (Site N) (Site N) ℂ} {E : ℝ}
    (hQ : ∀ x y, (x ∈ angularTorus_sites N L o ∨ y ∈ angularTorus_sites N L o) →
      Q x y = hopping N x y - if x = y then (E : ℂ) else 0)
    (y : CellCoord L) (d a : ℝ) (s s' : CellSlot L) :
    angularTorus_mat N L o Q y d a (angularTorus_slot N L o s) (angularTorus_slot N L o s') =
      ((if planeAdj (slotPlane L s) (slotPlane L s') then 1 else 0 : ℝ) : ℂ) +
        if s = s' then ((rootShift L d y s - E : ℝ) : ℂ) - (if s = none then Complex.I * a else 0)
        else 0 := by
  have hinj := angularTorus_slot_injective hL hN o
  have ho : ∀ t : CellSlot L, angularTorus_slot N L o t = o ↔ t = none := fun t => by
    have := hinj.eq_iff (a := t) (b := none)
    rwa [angularTorus_slot_none] at this
  simp only [angularTorus_mat, Matrix.add_apply, Matrix.sub_apply, Matrix.diagonal_apply,
    Matrix.smul_apply, hQ _ _ (Or.inl (angularTorus_slot_mem o s)), hinj.eq_iff,
    angularTorus_pot_slot hL hN o, ho, smul_eq_mul]
  rw [angularTorus_slot, angularTorus_slot, angularTorus_hopping hN o
    (angularTorus_slotPlane_bound hL s) (angularTorus_slotPlane_bound hL s')]
  split_ifs <;> push_cast <;> ring

/-- Off the cell and its layer the torus matrix is `Q`. -/
private theorem angularTorus_mat_out (o : Site N) (Q : Matrix (Site N) (Site N) ℂ)
    (y : CellCoord L) (d a : ℝ) {x x' : Site N}
    (h : x ∉ angularTorus_sites N L o ∨ x' ∉ angularTorus_sites N L o) :
    angularTorus_mat N L o Q y d a x x' = Q x x' := by
  have hxo : x ∉ angularTorus_sites N L o → x ≠ o := fun hx hxo => by
    have := angularTorus_slot_mem (L := L) o none
    rw [angularTorus_slot_none] at this
    exact hx (hxo ▸ this)
  simp only [angularTorus_mat, Matrix.add_apply, Matrix.sub_apply, Matrix.diagonal_apply,
    Matrix.smul_apply, smul_eq_mul]
  rcases h with hx | hx
  · simp [angularTorus_pot_out o y d hx, hxo hx]
  · by_cases hxx : x = x'
    · subst hxx
      simp [angularTorus_pot_out o y d hx, hxo hx]
    · simp [hxx]

/-- The entries of `Q` between a point of the cell and a site outside the cell and its layer
vanish. -/
private theorem angularTorus_Q_out (hL : 1 ≤ L) (o : Site N) {Q : Matrix (Site N) (Site N) ℂ}
    {E : ℝ} (hQ : ∀ x y, (x ∈ angularTorus_sites N L o ∨ y ∈ angularTorus_sites N L o) →
      Q x y = hopping N x y - if x = y then (E : ℂ) else 0)
    {p : Plane} (hp : p ∈ cellSet L) {x : Site N} (hx : x ∉ angularTorus_sites N L o) :
    Q (cellEmb N o p) x = 0 ∧ Q x (cellEmb N o p) = 0 := by
  have hmem := angularTorus_adj_mem (N := N) hL o hp (p' := p)
  have hpm : cellEmb N o p ∈ angularTorus_sites N L o := by
    by_cases h0 : p = 0
    · subst h0
      have := angularTorus_slot_mem (L := L) o none
      simpa [angularTorus_slot, slotPlane] using this
    · have := angularTorus_slot_mem (L := L) o (some (Sum.inl ⟨p, Finset.mem_erase.2 ⟨h0, hp⟩⟩))
      simpa [angularTorus_slot, slotPlane] using this
  have hne : cellEmb N o p ≠ x := fun h => hx (h ▸ hpm)
  have h1 := angularTorus_hopping_out hL o hp hx
  have h2 : hopping N x (cellEmb N o p) = 0 := by
    have := congrFun (congrFun (angularTorus_hopping_transpose (N := N)) (cellEmb N o p)) x
    rw [Matrix.transpose_apply] at this
    rw [this, h1]
  rw [hQ _ _ (Or.inl hpm), hQ _ _ (Or.inr hpm), h1, h2]
  simp [hne, Ne.symm hne]

/-- The sources on the layer of the outside sites: `-(Q_{BX} Q_{XX}⁻¹)_{q x}`. -/
def angularTorus_src (N L : ℕ) [NeZero N] (o : Site N) (Q : Matrix (Site N) (Site N) ℂ)
    (x : angularTorus_ExtSite N L o) (q : LayerIdx (80 * L - 12)) : ℂ :=
  -∑ x' : angularTorus_ExtSite N L o, Q (angularTorus_slot N L o (some (Sum.inr q))) (x' : Site N) *
    (Q.submatrix (Subtype.val : angularTorus_ExtSite N L o → Site N) Subtype.val)⁻¹ x' x

/-- The cell coordinates and the outside sites together are the sites of the torus. -/
theorem angularTorus_split_bij (hL : 1 ≤ L) (hN : 20 * L + 4 ≤ N) (o : Site N) :
    Function.Bijective (Sum.elim (fun i => angularTorus_slot N L o (angularTorus_toSlot L i))
      (Subtype.val : angularTorus_ExtSite N L o → Site N)) := by
  have hinj := angularTorus_slot_injective hL hN o
  have hts := (angularTorus_toSlot_bij (L := L))
  constructor
  · rintro (i | x) (i' | x') h
    · simp only [Sum.elim_inl] at h
      rw [hts.1 (hinj h)]
    · simp only [Sum.elim_inl, Sum.elim_inr] at h
      exact absurd (h ▸ angularTorus_slot_mem o _) x'.property
    · simp only [Sum.elim_inl, Sum.elim_inr] at h
      exact absurd (h.symm ▸ angularTorus_slot_mem o _) x.property
    · simp only [Sum.elim_inr] at h
      rw [Subtype.ext h]
  · intro z
    by_cases hz : z ∈ angularTorus_sites N L o
    · simp only [angularTorus_sites, Finset.mem_image, Finset.mem_univ, true_and] at hz
      obtain ⟨s, rfl⟩ := hz
      obtain ⟨i, rfl⟩ := hts.2 s
      exact ⟨Sum.inl i, rfl⟩
    · exact ⟨Sum.inr ⟨z, hz⟩, rfl⟩

/-- The torus sites split as the cell coordinates and the outside sites. -/
def angularTorus_split (N L : ℕ) [NeZero N] (o : Site N) (hL : 1 ≤ L) (hN : 20 * L + 4 ≤ N) :
    (Unit ⊕ (punctSet L ⊕ LayerIdx (80 * L - 12))) ⊕ angularTorus_ExtSite N L o ≃ Site N :=
  Equiv.ofBijective _ (angularTorus_split_bij hL hN o)

/-- Eliminating the outside sites from the torus matrix leaves the response matrix with the full
layer coupling and the exterior `T + diag(y_B)`, §38.2.1. -/
private theorem angularTorus_cell_schur (hL : 1 ≤ L) (hN : 20 * L + 4 ≤ N) (o : Site N)
    {Q : Matrix (Site N) (Site N) ℂ} {E : ℝ}
    (hQ : ∀ x y, (x ∈ angularTorus_sites N L o ∨ y ∈ angularTorus_sites N L o) →
      Q x y = hopping N x y - if x = y then (E : ℂ) else 0)
    (y : CellCoord L) (d a : ℝ) :
    schurC ((angularTorus_mat N L o Q y d a).submatrix (angularTorus_split N L o hL hN)
        (angularTorus_split N L o hL hN)) =
      respMat L (fun x => y (some (Sum.inl x))) E (y none + d) a (layerCoupling L)
        (angularTorus_ext N L o Q + Matrix.diagonal fun q => ((y (some (Sum.inr q)) : ℝ) : ℂ)) := by
  have hslot := angularTorus_mat_slot hL hN o hQ y d a
  have hout := fun x x' h => angularTorus_mat_out (L := L) o Q y d a (x := x) (x' := x') h
  have hz : ∀ (p : Plane), p ∈ cellSet L → ∀ x : angularTorus_ExtSite N L o,
      angularTorus_mat N L o Q y d a (cellEmb N o p) x = 0 ∧
        angularTorus_mat N L o Q y d a x (cellEmb N o p) = 0 := fun p hp x => by
    rw [hout _ _ (Or.inr x.property), hout _ _ (Or.inl x.property)]
    exact angularTorus_Q_out hL o hQ hp x.property
  have h0 : (0 : Plane) ∈ cellSet L := by
    simp only [cellSet, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Prod.fst_zero,
      Prod.snd_zero]
    omega
  have hXX : ((angularTorus_mat N L o Q y d a).submatrix (angularTorus_split N L o hL hN)
      (angularTorus_split N L o hL hN)).toBlocks₂₂ =
      Q.submatrix (Subtype.val : angularTorus_ExtSite N L o → Site N) Subtype.val := by
    ext x x'
    exact hout _ _ (Or.inl x.property)
  have hQs : ∀ s s' : CellSlot L, Q (angularTorus_slot N L o s) (angularTorus_slot N L o s') =
      ((if planeAdj (slotPlane L s) (slotPlane L s') then 1 else 0 : ℝ) : ℂ) -
        if s = s' then (E : ℂ) else 0 := fun s s' => by
    rw [hQ _ _ (Or.inl (angularTorus_slot_mem o s))]
    simp only [(angularTorus_slot_injective hL hN o).eq_iff]
    rw [angularTorus_slot, angularTorus_slot, angularTorus_hopping hN o
      (angularTorus_slotPlane_bound hL s) (angularTorus_slotPlane_bound hL s')]
    split_ifs <;> simp
  have hMQ : ∀ s s' : CellSlot L,
      angularTorus_mat N L o Q y d a (angularTorus_slot N L o s) (angularTorus_slot N L o s') =
        Q (angularTorus_slot N L o s) (angularTorus_slot N L o s') +
          if s = s' then ((rootShift L d y s : ℝ) : ℂ) - (if s = none then Complex.I * a else 0)
          else 0 := fun s s' => by
    rw [hslot, hQs]
    split_ifs <;> push_cast <;> ring
  have hlay : ∀ (q : LayerIdx (80 * L - 12)) (x : angularTorus_ExtSite N L o),
      angularTorus_mat N L o Q y d a (angularTorus_slot N L o (some (Sum.inr q))) x =
          Q (angularTorus_slot N L o (some (Sum.inr q))) x ∧
        angularTorus_mat N L o Q y d a x (angularTorus_slot N L o (some (Sum.inr q))) =
          Q x (angularTorus_slot N L o (some (Sum.inr q))) :=
    fun q x => ⟨hout _ _ (Or.inr x.property), hout _ _ (Or.inl x.property)⟩
  have hadj0 : ∀ q : LayerIdx (80 * L - 12), ¬ planeAdj 0 (layerSite L q) := fun q h => by
    have hq : layerSite L q ∈ Set.range (layerSite L) := ⟨q, rfl⟩
    rw [(layerSite_spec L hL).2] at hq
    exact hq.1 (angularTorus_adj_zero hL h)
  have hzr : ∀ x : angularTorus_ExtSite N L o,
      angularTorus_mat N L o Q y d a (angularTorus_slot N L o none) x = 0 ∧
        angularTorus_mat N L o Q y d a x (angularTorus_slot N L o none) = 0 :=
    fun x => hz 0 h0 x
  have hzp : ∀ (p : punctSet L) (x : angularTorus_ExtSite N L o),
      angularTorus_mat N L o Q y d a (angularTorus_slot N L o (some (Sum.inl p))) x = 0 ∧
        angularTorus_mat N L o Q y d a x (angularTorus_slot N L o (some (Sum.inl p))) = 0 :=
    fun p x => hz p (Finset.mem_of_mem_erase p.property) x
  ext i j
  rw [schurC, hXX]
  simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.toBlocks₁₁,
    Matrix.toBlocks₁₂, Matrix.toBlocks₂₁, Matrix.of_apply, Matrix.submatrix_apply,
    angularTorus_split, Equiv.ofBijective_apply, Sum.elim_inl, Sum.elim_inr]
  rcases i with ⟨⟩ | x | q <;> rcases j with ⟨⟩ | x' | q' <;>
    simp only [angularTorus_toSlot, hzr, hzp, zero_mul, mul_zero, Finset.sum_const_zero,
      sub_zero]
  · rw [hslot]
    simp [respMat, rootShift, slotPlane, planeAdj]
  · rw [hslot]
    simp [respMat, slotPlane, rootCol, angularTorus_planeAdj_comm]
  · rw [hslot]
    simp [respMat, slotPlane, hadj0]
  · rw [hslot]
    simp [respMat, slotPlane, rootCol]
    rfl
  · rw [hslot]
    simp [respMat, slotPlane, cellMat, cellAdj, rootShift, Matrix.diagonal_apply,
      Matrix.one_apply]
    rw [add_sub_assoc]
    congr 1
    split_ifs <;> push_cast <;> ring
  · rw [hslot]
    simp [respMat, slotPlane, layerCoupling]
    rfl
  · rw [hslot]
    have := hadj0 q
    rw [angularTorus_planeAdj_comm] at this
    simp [respMat, slotPlane, this]
  · rw [hslot]
    simp [respMat, slotPlane, layerCoupling, angularTorus_planeAdj_comm (layerSite L q)]
  · rw [hMQ]
    simp only [hlay]
    have hO : (angularTorus_outer N L o Q).toBlocks₂₂ =
        Q.submatrix (Subtype.val : angularTorus_ExtSite N L o → Site N) Subtype.val := rfl
    simp only [respMat, angularTorus_ext, schurC, hO]
    simp [angularTorus_outer, Matrix.toBlocks₁₁, Matrix.toBlocks₁₂, Matrix.toBlocks₂₁, rootShift,
      Matrix.mul_apply, Matrix.diagonal_apply]
    ring

/-- The torus matrix vanishes between a point of the cell and an outside site. -/
private theorem angularTorus_mat_cell_out (hL : 1 ≤ L) (o : Site N)
    {Q : Matrix (Site N) (Site N) ℂ} {E : ℝ}
    (hQ : ∀ x y, (x ∈ angularTorus_sites N L o ∨ y ∈ angularTorus_sites N L o) →
      Q x y = hopping N x y - if x = y then (E : ℂ) else 0)
    (y : CellCoord L) (d a : ℝ) {p : Plane} (hp : p ∈ cellSet L) (x : angularTorus_ExtSite N L o) :
    angularTorus_mat N L o Q y d a (cellEmb N o p) x = 0 := by
  rw [angularTorus_mat_out o Q y d a (Or.inr x.property)]
  exact (angularTorus_Q_out hL o hQ hp x.property).1

/-- The source on the cell coordinates of a unit source at an outside site `x`: zero on the root
and on the punctured cell, and `-(Q_{BX} Q_{XX}⁻¹)_{·x}` on the layer. -/
private theorem angularTorus_torus_source (hL : 1 ≤ L) (hN : 20 * L + 4 ≤ N) (o : Site N)
    {Q : Matrix (Site N) (Site N) ℂ} {E : ℝ}
    (hQ : ∀ x y, (x ∈ angularTorus_sites N L o ∨ y ∈ angularTorus_sites N L o) →
      Q x y = hopping N x y - if x = y then (E : ℂ) else 0)
    (y : CellCoord L) (d a : ℝ) (x : angularTorus_ExtSite N L o) :
    schurK ((angularTorus_mat N L o Q y d a).submatrix (angularTorus_split N L o hL hN)
        (angularTorus_split N L o hL hN)) (Pi.single (Sum.inr x) 1) =
      fun i => match i with
        | Sum.inr (Sum.inr q) => angularTorus_src N L o Q x q
        | _ => 0 := by
  have h0 : (0 : Plane) ∈ cellSet L := by
    simp only [cellSet, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Prod.fst_zero,
      Prod.snd_zero]
    omega
  have h22 : ((angularTorus_mat N L o Q y d a).submatrix (angularTorus_split N L o hL hN)
      (angularTorus_split N L o hL hN)).toBlocks₂₂ =
      Q.submatrix (Subtype.val : angularTorus_ExtSite N L o → Site N) Subtype.val := by
    ext x x'
    exact angularTorus_mat_out o Q y d a (Or.inl x.property)
  have hs : (fun b => (Pi.single (Sum.inr x) (1 : ℂ) :
      (Unit ⊕ (punctSet L ⊕ LayerIdx (80 * L - 12))) ⊕ angularTorus_ExtSite N L o → ℂ)
        (Sum.inr b)) = Pi.single x 1 := by
    ext b
    by_cases hb : b = x
    · subst hb; simp
    · simp [hb]
  ext i
  simp only [schurK, Pi.sub_apply, hs, h22, Matrix.mulVec_single_one]
  simp only [Matrix.mulVec, dotProduct, Matrix.toBlocks₁₂, Matrix.of_apply, Matrix.submatrix_apply,
    Matrix.col_apply, angularTorus_split, Equiv.ofBijective_apply, Sum.elim_inl, Sum.elim_inr]
  rcases i with ⟨⟩ | p | q
  · have := fun x' : angularTorus_ExtSite N L o => angularTorus_mat_cell_out hL o hQ y d a h0 x'
    simp [angularTorus_toSlot, angularTorus_slot, slotPlane, this]
  · have := fun x' : angularTorus_ExtSite N L o =>
      angularTorus_mat_cell_out hL o hQ y d a (Finset.mem_of_mem_erase p.property) x'
    simp [angularTorus_toSlot, angularTorus_slot, slotPlane, this]
  · simp only [angularTorus_toSlot, angularTorus_src, Pi.single_apply, reduceCtorEq, ite_false,
      zero_sub]
    congr 1
    refine Finset.sum_congr rfl fun x' _ => ?_
    rw [angularTorus_mat_out o Q y d a (Or.inr x'.property)]

/-- Eliminating the outside sites, §38.2.1: with `Q_{XX}` invertible, the torus matrix and the
response matrix with the full layer coupling and exterior `T + diag(y_B)` are invertible together,
have the same root entry of the inverse, and the entry of the inverse from the root to an
outside site `x` is the root response to the source `-(Q_{BX} Q_{XX}⁻¹)_{·x}` on the layer. -/
private theorem angularTorus_torus_reduce (hL : 1 ≤ L) (hN : 20 * L + 4 ≤ N) (o : Site N)
    {Q : Matrix (Site N) (Site N) ℂ} {E : ℝ}
    (hQ : ∀ x y, (x ∈ angularTorus_sites N L o ∨ y ∈ angularTorus_sites N L o) →
      Q x y = hopping N x y - if x = y then (E : ℂ) else 0)
    (hX : IsUnit (Q.submatrix (Subtype.val : angularTorus_ExtSite N L o → Site N) Subtype.val).det)
    (y : CellCoord L) (d a : ℝ) :
    (IsUnit (angularTorus_mat N L o Q y d a).det ↔
      IsUnit (respMat L (fun x => y (some (Sum.inl x))) E (y none + d) a (layerCoupling L)
        (angularTorus_ext N L o Q +
          Matrix.diagonal fun q => ((y (some (Sum.inr q)) : ℝ) : ℂ))).det) ∧
    (angularTorus_mat N L o Q y d a)⁻¹ o o =
      (respMat L (fun x => y (some (Sum.inl x))) E (y none + d) a (layerCoupling L)
        (angularTorus_ext N L o Q +
          Matrix.diagonal fun q => ((y (some (Sum.inr q)) : ℝ) : ℂ)))⁻¹ (Sum.inl ()) (Sum.inl ()) ∧
    ∀ x : angularTorus_ExtSite N L o, (angularTorus_mat N L o Q y d a)⁻¹ o x =
      ∑ q, (respMat L (fun x => y (some (Sum.inl x))) E (y none + d) a (layerCoupling L)
        (angularTorus_ext N L o Q +
          Matrix.diagonal fun q => ((y (some (Sum.inr q)) : ℝ) : ℂ)))⁻¹
            (Sum.inl ()) (Sum.inr (Sum.inr q)) * angularTorus_src N L o Q x q := by
  have hS := angularTorus_cell_schur hL hN o hQ y d a
  have hK := angularTorus_torus_source hL hN o hQ y d a
  set e := angularTorus_split N L o hL hN with he
  set Mt := angularTorus_mat N L o Q y d a with hMt
  set Mc := respMat L (fun x => y (some (Sum.inl x))) E (y none + d) a (layerCoupling L)
    (angularTorus_ext N L o Q + Matrix.diagonal fun q => ((y (some (Sum.inr q)) : ℝ) : ℂ))
    with hMc
  have h22 : (Mt.submatrix e e).toBlocks₂₂ =
      Q.submatrix (Subtype.val : angularTorus_ExtSite N L o → Site N) Subtype.val := by
    ext x x'
    exact angularTorus_mat_out o Q y d a (Or.inl x.property)
  have h22u : IsUnit (Mt.submatrix e e).toBlocks₂₂.det := by rw [h22]; exact hX
  have hdet : (Mt.submatrix e e).det = Mt.det := Matrix.det_submatrix_equiv_self e Mt
  have hunit : IsUnit Mt.det ↔ IsUnit Mc.det := by
    rw [← hdet, ← hS]
    exact angularTorus_schur_unit h22u
  have hinv : (Mt.submatrix e e)⁻¹ = Mt⁻¹.submatrix e e := Matrix.inv_submatrix_equiv Mt e e
  have he0 : e (Sum.inl (Sum.inl ())) = o := by
    simp [he, angularTorus_split, angularTorus_toSlot, angularTorus_slot_none]
  have hu' : IsUnit Mt.det → IsUnit (Mt.submatrix e e).det := fun h => by rw [hdet]; exact h
  refine ⟨hunit, ?_, fun x => ?_⟩
  · by_cases h : IsUnit Mt.det
    · rw [← hS, (schur_inv (hu' h) h22u).2, hinv]
      show Mt⁻¹ o o = Mt⁻¹ (e (Sum.inl (Sum.inl ()))) (e (Sum.inl (Sum.inl ())))
      rw [he0]
    · rw [Matrix.nonsing_inv_apply_not_isUnit _ h,
        Matrix.nonsing_inv_apply_not_isUnit _ (fun h' => h (hunit.2 h'))]
      simp only [Matrix.zero_apply]
  · by_cases h : IsUnit Mt.det
    · have e1 := congrFun (schur_solve (hu' h) h22u
        (Pi.single (Sum.inr x) 1)) (Sum.inl ())
      rw [hinv, hS, Matrix.mulVec_single_one, hK x] at e1
      simp only [Matrix.col_apply, Matrix.submatrix_apply, he0] at e1
      have ex : e (Sum.inr x) = x := rfl
      rw [ex] at e1
      rw [← e1]
      simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
    · rw [Matrix.nonsing_inv_apply_not_isUnit _ h,
        Matrix.nonsing_inv_apply_not_isUnit _ (fun h' => h (hunit.2 h'))]
      simp

end TorusCell

/-! ### The exterior matrix -/

section Exterior

variable {N : ℕ} [NeZero N]

/-- The imaginary part of the quadratic form of the exterior matrix with the port transform:
`-Im ⟨v, Q v⟩ = Σ_x (a_x - Im c_x) |v_x|²` with `c = -2 i a_j z/(1 - z)` at `j`. -/
private theorem angularTorus_portMat_im (V a : Site N → ℝ) (E : ℝ) (j : Site N) (z : ℂ)
    (v : Site N → ℂ) :
    -(star v ⬝ᵥ (angularTorus_portMat V a E j z *ᵥ v)).im =
      ∑ x, (a x - (if x = j then angularTorus_portCoupling (a j) z else 0).im) * ‖v x‖ ^ 2 := by
  have hH := angularTorus_torusHam_transpose V
  have hsplit : angularTorus_portMat V a E j z =
      (torusHam N V).map (fun t : ℝ => (t : ℂ)) +
        Matrix.diagonal (fun x => -(E : ℂ) - Complex.I * a x +
          (if x = j then angularTorus_portCoupling (a j) z else 0)) := by
    ext x y
    simp only [angularTorus_portMat, scatArg, Matrix.add_apply, Matrix.sub_apply,
      Matrix.smul_apply, Matrix.one_apply, Matrix.diagonal_apply, smul_eq_mul]
    split_ifs <;> simp
    all_goals ring
  rw [hsplit, Matrix.add_mulVec, dotProduct_add, Complex.add_im,
    angularTorus_realForm_im _ hH, angularTorus_diag_form_im, zero_add, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [Complex.add_im, Complex.sub_im, Complex.neg_im, Complex.ofReal_im, Complex.mul_im,
    Complex.I_re, Complex.I_im, Complex.ofReal_re]
  ring

/-- `a - Im c = a (1 - |z|²)/|1 - z|²` for the port coupling `c = -2 i a z/(1 - z)`. -/
private theorem angularTorus_portCoupling_key (a : ℝ) {z : ℂ} (hz1 : (1 : ℂ) - z ≠ 0) :
    a - (angularTorus_portCoupling a z).im =
      a * (1 - z.re ^ 2 - z.im ^ 2) / Complex.normSq (1 - z) := by
  have hn : 0 < Complex.normSq (1 - z) := Complex.normSq_pos.2 hz1
  have h2 : (2 : ℂ) = ((2 : ℝ) : ℂ) := by norm_num
  rw [angularTorus_portCoupling, Complex.neg_im, Complex.div_im, h2]
  simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im]
  rw [Complex.normSq_apply] at hn ⊢
  simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im] at hn ⊢
  set D := (1 - z.re) * (1 - z.re) + (0 - z.im) * (0 - z.im) with hD
  rw [eq_div_iff hn.ne', sub_mul, neg_mul, sub_mul, div_mul_cancel₀ _ hn.ne',
    div_mul_cancel₀ _ hn.ne', hD]
  ring

/-- On the open disk `1 - z ≠ 0` and `|z|² < 1`. -/
private theorem angularTorus_disk {z : ℂ} (hz : ‖z‖ < 1) :
    (1 : ℂ) - z ≠ 0 ∧ z.re ^ 2 + z.im ^ 2 < 1 := by
  refine ⟨fun h => ?_, ?_⟩
  · have : z = 1 := by linear_combination -h
    rw [this, norm_one] at hz
    exact lt_irrefl _ hz
  · have h1 : ‖z‖ ^ 2 < 1 := by nlinarith [norm_nonneg z]
    rwa [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, ← sq, ← sq] at h1

/-- `a - Im c ≥ 0` for the port coupling `c = -2 i a z/(1 - z)`, `a ≥ 0`, `|z| < 1`: the
coupling `-i a (1 + z)/(1 - z)` at the port site has `-Im = a (1 - |z|²)/|1 - z|² ≥ 0`. -/
private theorem angularTorus_portCoupling_im {a : ℝ} (ha : 0 ≤ a) {z : ℂ} (hz : ‖z‖ < 1) :
    0 ≤ a - (angularTorus_portCoupling a z).im := by
  obtain ⟨hz1, hzz⟩ := angularTorus_disk hz
  rw [angularTorus_portCoupling_key a hz1]
  exact div_nonneg (mul_nonneg ha (by linarith)) (Complex.normSq_pos.2 hz1).le

/-- `a - Im c = 0` forces `a = 0` on the open disk. -/
private theorem angularTorus_portCoupling_zero {a : ℝ} {z : ℂ} (hz : ‖z‖ < 1)
    (h : a - (angularTorus_portCoupling a z).im = 0) : a = 0 := by
  obtain ⟨hz1, hzz⟩ := angularTorus_disk hz
  rw [angularTorus_portCoupling_key a hz1, div_eq_zero_iff] at h
  rcases h with h | h
  · rcases mul_eq_zero.1 h with h | h
    · exact h
    · linarith
  · exact absurd h (Complex.normSq_pos.2 hz1).ne'

/-- The exterior matrix with the port transform is symmetric. -/
theorem angularTorus_portMat_transpose (V a : Site N → ℝ) (E : ℝ) (j : Site N) (z : ℂ) :
    (angularTorus_portMat V a E j z)ᵀ = angularTorus_portMat V a E j z := by
  simp only [angularTorus_portMat, scatArg, Matrix.transpose_add, Matrix.transpose_sub,
    Matrix.transpose_smul, Matrix.transpose_one, Matrix.diagonal_transpose,
    ← Matrix.transpose_map, angularTorus_torusHam_transpose]

/-- The exterior matrix with the port transform is passive for strengths `a ≥ 0` and
`|z| < 1`, §46.1.4. -/
theorem angularTorus_portMat_passive {V a : Site N → ℝ} (ha : ∀ x, 0 ≤ a x) (E : ℝ)
    (j : Site N) {z : ℂ} (hz : ‖z‖ < 1) : IsPassive (angularTorus_portMat V a E j z) := by
  intro v
  rw [angularTorus_portMat_im]
  refine Finset.sum_nonneg fun x _ => mul_nonneg ?_ (sq_nonneg _)
  split_ifs with h
  · subst h
    exact angularTorus_portCoupling_im (ha x) hz
  · simpa using ha x

end Exterior

/-! ### The port transform on the torus -/

section PortRow

variable {N : ℕ} [NeZero N]

/-- A real symmetric matrix plus a diagonal with entries of nonpositive imaginary part, each
vanishing when its imaginary part does, is invertible when the real matrix is. -/
private theorem angularTorus_nullvec {ι : Type*} [Fintype ι] [DecidableEq ι] {R : Matrix ι ι ℝ}
    (hRs : Rᵀ = R) (hR : IsUnit R.det) {k : ι → ℂ} (hk : ∀ x, (k x).im ≤ 0)
    (hk0 : ∀ x, (k x).im = 0 → k x = 0) :
    IsUnit (R.map (fun t : ℝ => (t : ℂ)) + Matrix.diagonal k).det := by
  rw [isUnit_iff_ne_zero]
  intro h0
  obtain ⟨v, hv, hMv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  have h1 : (star v ⬝ᵥ ((R.map (fun t : ℝ => (t : ℂ)) + Matrix.diagonal k) *ᵥ v)).im = 0 := by
    rw [hMv, dotProduct_zero, Complex.zero_im]
  rw [Matrix.add_mulVec, dotProduct_add, Complex.add_im, angularTorus_realForm_im R hRs,
    angularTorus_diag_form_im, zero_add] at h1
  have hle : ∀ x ∈ (Finset.univ : Finset ι), (k x).im * ‖v x‖ ^ 2 ≤ 0 := fun x _ =>
    mul_nonpos_of_nonpos_of_nonneg (hk x) (sq_nonneg _)
  have hterm := (Finset.sum_eq_zero_iff_of_nonpos hle).1 h1
  have hkv : ∀ x, k x * v x = 0 := fun x => by
    rcases mul_eq_zero.1 (hterm x (Finset.mem_univ x)) with h | h
    · rw [hk0 x h, zero_mul]
    · have : v x = 0 := by simpa using h
      rw [this, mul_zero]
  have hRv : R.map (fun t : ℝ => (t : ℂ)) *ᵥ v = 0 := by
    have hd : Matrix.diagonal k *ᵥ v = 0 := by
      ext x
      rw [Matrix.mulVec_diagonal]
      exact hkv x
    rw [Matrix.add_mulVec, hd, add_zero] at hMv
    exact hMv
  have hdet : (R.map (fun t : ℝ => (t : ℂ))).det = 0 :=
    Matrix.exists_mulVec_eq_zero_iff.1 ⟨v, hv, hRv⟩
  have hmap := RingHom.map_det Complex.ofRealHom R
  have h2 : (R.det : ℂ) = 0 := by
    rw [show (R.det : ℂ) = Complex.ofRealHom R.det from rfl, hmap]
    exact hdet
  exact hR.ne_zero (by exact_mod_cast h2)

/-- The inverse after a rank-one change of one diagonal entry (Sherman–Morrison). -/
private theorem angularTorus_sherman {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℂ}
    (hA : IsUnit A.det) (j : ι) (c : ℂ) (hc : 1 + c * A⁻¹ j j ≠ 0) (x y : ι) :
    (A + Matrix.diagonal (fun x => if x = j then c else 0))⁻¹ x y =
      A⁻¹ x y - c * A⁻¹ x j * A⁻¹ j y / (1 + c * A⁻¹ j j) := by
  set G := A⁻¹ with hG
  set D := 1 + c * G j j with hD
  have hAG : ∀ x y, ∑ k, A x k * G k y = if x = y then 1 else 0 := fun x y => by
    have := congrFun (congrFun (Matrix.mul_nonsing_inv A hA) x) y
    rwa [Matrix.mul_apply, Matrix.one_apply] at this
  set X : Matrix ι ι ℂ := Matrix.of fun x y => G x y - c * G x j * G j y / D with hX
  have key : (A + Matrix.diagonal (fun x => if x = j then c else 0)) * X = 1 := by
    rw [Matrix.add_mul]
    ext x y
    rw [Matrix.add_apply, Matrix.diagonal_mul, Matrix.mul_apply, Matrix.one_apply]
    have e1 : ∑ k, A x k * X k y = (∑ k, A x k * G k y) -
        (c * G j y / D) * ∑ k, A x k * G k j := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ => by simp only [hX, Matrix.of_apply]; ring
    rw [e1, hAG, hAG]
    simp only [hX, Matrix.of_apply]
    by_cases hxj : x = j
    · subst hxj
      simp only [ite_true]
      by_cases hxy : x = y
      · subst hxy; simp only [ite_true]; field_simp; ring
      · simp only [hxy, ite_false]; field_simp; ring
    · simp only [hxj, ite_false, mul_zero, sub_zero, zero_mul, add_zero]
  rw [Matrix.inv_eq_right_inv key, hX, Matrix.of_apply]

/-- The entries of a sampled scattering matrix: `S = 1 + 2i √a G √a`. -/
private theorem angularTorus_scat_apply (V a : Site N → ℝ) (E : ℝ) (x y : Site N) :
    scatMatrix (torusHam N V) a E 0 x y = (if x = y then 1 else 0) +
      2 * Complex.I * (Real.sqrt (a x) : ℂ) * (Real.sqrt (a y) : ℂ) *
        (scatArg (torusHam N V) a E 0)⁻¹ x y := by
  simp only [scatMatrix, scatResolvent, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply,
    smul_eq_mul, Matrix.mul_diagonal, Matrix.diagonal_mul]
  rw [show (scatArg (torusHam N V) a E 0) = ((torusHam N V).map (fun t => (t : ℂ)) - (E : ℂ) • 1 -
      Complex.I • Matrix.diagonal (fun x => ((a x : ℝ) : ℂ)) - (Complex.I * (0 : ℝ)) • 1) from rfl]
  ring

/-- The weight of the column `v` in the row `o` of a port-transformed scattering matrix,
§46.1.1: `4 a_v (f(o) - f(v))²`, with `a_j (1 - |z|²)/|1 - z|²` in place of `a_v` at the port
site `j`. -/
def angularTorus_weight (a : Site N → ℝ) (j : Site N) (z : ℂ) (f : Site N → ℝ) (o v : Site N) :
    ℝ :=
  4 * (if v = j then a j * (1 - ‖z‖ ^ 2) / ‖1 - z‖ ^ 2 else a v) * (f o - f v) ^ 2

/-- The row `o ≠ j` of the port transform `S(z)` of (46.9) through the exterior matrix with the
port coupling: `S(z)_oo = 1 + 2i a_o G'_oo` and `|S(z)_ov|² (f(o) - f(v))² = w_v a_o |G'_ov|²`
with the weights `w` of `angularTorus_weight`. -/
private theorem angularTorus_port_row {V a : Site N → ℝ} (ha : ∀ x, 0 ≤ a x) {E : ℝ}
    (hA : IsUnit (scatArg (torusHam N V) a E 0).det) {j o : Site N} (hoj : o ≠ j) {z : ℂ}
    (hz : ‖z‖ < 1) (f : Site N → ℝ) :
    redheffer (scatMatrix (torusHam N V) a E 0) j z o o =
        1 + 2 * Complex.I * (a o : ℂ) * (angularTorus_portMat V a E j z)⁻¹ o o ∧
      ∀ v, ‖redheffer (scatMatrix (torusHam N V) a E 0) j z o v‖ ^ 2 * (f o - f v) ^ 2 =
        angularTorus_weight a j z f o v * a o * ‖(angularTorus_portMat V a E j z)⁻¹ o v‖ ^ 2 := by
  have hU := scatMatrix_mem_unitaryGroup (angularTorus_torusHam_transpose V) ha E hA
  have hDen := redheffer_denom_ne_zero hU j hz
  have hz1 : (1 : ℂ) - z ≠ 0 := by
    intro h
    have : z = 1 := by linear_combination -h
    rw [this, norm_one] at hz
    exact lt_irrefl _ hz
  have hS := angularTorus_scat_apply V a E
  set G := (scatArg (torusHam N V) a E 0)⁻¹ with hG
  have hsq : ∀ x, (Real.sqrt (a x) : ℂ) * (Real.sqrt (a x) : ℂ) = (a x : ℂ) := fun x => by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (ha x)]
  set c := angularTorus_portCoupling (a j) z with hc
  have hjj : scatMatrix (torusHam N V) a E 0 j j = 1 + 2 * Complex.I * (a j : ℂ) * G j j := by
    rw [hS, mul_assoc (2 * Complex.I), hsq]
    simp
  have hfac : 1 - z * scatMatrix (torusHam N V) a E 0 j j = (1 - z) * (1 + c * G j j) := by
    rw [hjj, hc, angularTorus_portCoupling]
    field_simp
    ring
  have hcD : 1 + c * G j j ≠ 0 := by
    intro h
    rw [h, mul_zero] at hfac
    exact hDen hfac
  have hSM := angularTorus_sherman hA j c hcD
  have hP : angularTorus_portMat V a E j z =
      scatArg (torusHam N V) a E 0 + Matrix.diagonal (fun x => if x = j then c else 0) := rfl
  rw [hP]
  have hoj' : ∀ y, y ≠ j → scatMatrix (torusHam N V) a E 0 o y =
      (if o = y then 1 else 0) + 2 * Complex.I * (Real.sqrt (a o) : ℂ) * (Real.sqrt (a y) : ℂ) *
        G o y := fun y _ => hS o y
  have hSoj : scatMatrix (torusHam N V) a E 0 o j =
      2 * Complex.I * (Real.sqrt (a o) : ℂ) * (Real.sqrt (a j) : ℂ) * G o j := by
    rw [hS]
    simp [hoj]
  have hSjv : ∀ v, v ≠ j → scatMatrix (torusHam N V) a E 0 j v =
      2 * Complex.I * (Real.sqrt (a j) : ℂ) * (Real.sqrt (a v) : ℂ) * G j v := fun v hv => by
    rw [hS]
    simp [Ne.symm hv]
  -- the entries `v ≠ j`
  have hc' : c * (1 - z) = -(2 * Complex.I * (a j : ℂ) * z) := by
    rw [hc, angularTorus_portCoupling]
    field_simp
  have hsj := hsq j
  have hcore : ∀ u w : Site N, z * (2 * Complex.I * (Real.sqrt (a u) : ℂ) *
      (Real.sqrt (a j) : ℂ) * G u j) * (2 * Complex.I * (Real.sqrt (a j) : ℂ) *
        (Real.sqrt (a w) : ℂ) * G j w) / ((1 - z) * (1 + c * G j j)) =
      -(2 * Complex.I * (Real.sqrt (a u) : ℂ) * (Real.sqrt (a w) : ℂ) *
        (c * G u j * G j w / (1 + c * G j j))) := fun u w => by
    rw [div_eq_iff (mul_ne_zero hz1 hcD)]
    have e : -(2 * Complex.I * (Real.sqrt (a u) : ℂ) * (Real.sqrt (a w) : ℂ) *
        (c * G u j * G j w / (1 + c * G j j))) * ((1 - z) * (1 + c * G j j)) =
        -(2 * Complex.I * (Real.sqrt (a u) : ℂ) * (Real.sqrt (a w) : ℂ) * G u j * G j w) *
          (c * (1 - z)) := by
      field_simp
    rw [e, hc']
    linear_combination (4 * Complex.I * Complex.I * z * (Real.sqrt (a u) : ℂ) *
      (Real.sqrt (a w) : ℂ) * G u j * G j w) * hsj
  -- the entries `v ≠ j`
  have hgen : ∀ v, v ≠ j → redheffer (scatMatrix (torusHam N V) a E 0) j z o v =
      (if o = v then 1 else 0) + 2 * Complex.I * (Real.sqrt (a o) : ℂ) * (Real.sqrt (a v) : ℂ) *
        (G o v - c * G o j * G j v / (1 + c * G j j)) := fun v hv => by
    simp only [redheffer, hoj, hv, ite_false]
    rw [hS o v, hSoj, hSjv v hv, hfac, add_assoc, hcore]
    ring
  have hGp : ∀ v, (scatArg (torusHam N V) a E 0 +
      Matrix.diagonal (fun x => if x = j then c else 0))⁻¹ o v =
      G o v - c * G o j * G j v / (1 + c * G j j) := fun v => hSM o v
  refine ⟨?_, fun v => ?_⟩
  · rw [hgen o hoj, hGp o, ← hsq o]
    simp only [ite_true]
    ring
  · rw [hGp v]
    by_cases hvj : v = j
    · subst hvj
      have hrj : redheffer (scatMatrix (torusHam N V) a E 0) v z o v =
          portTrans z * (2 * Complex.I * (Real.sqrt (a o) : ℂ) * (Real.sqrt (a v) : ℂ)) *
            (G o v / (1 + c * G v v)) / (1 - z) := by
        simp only [redheffer, hoj, ite_false, ite_true]
        rw [hSoj, hfac]
        field_simp
      have hG' : G o v - c * G o v * G v v / (1 + c * G v v) = G o v / (1 + c * G v v) := by
        field_simp
        ring
      rw [hrj, hG', angularTorus_weight]
      simp only [ite_true]
      have hpt : ‖portTrans z‖ ^ 2 = 1 - ‖z‖ ^ 2 := by
        rw [portTrans, Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt,
          Complex.normSq_eq_norm_sq]
        rw [Complex.normSq_eq_norm_sq]
        nlinarith [norm_nonneg z]
      have h2 : ‖(2 : ℂ)‖ = 2 := by simp
      have h1z : 0 < ‖1 - z‖ := norm_pos_iff.2 hz1
      simp only [norm_mul, norm_div, h2, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg _), div_pow, mul_pow, hpt, Real.sq_sqrt (ha o),
        Real.sq_sqrt (ha v)]
      field_simp
      ring
    · rw [hgen v hvj, angularTorus_weight]
      simp only [hvj, ite_false]
      by_cases hov : o = v
      · subst hov
        simp
      · simp only [hov, ite_false, zero_add]
        have hn2 : ‖(2 : ℂ) * Complex.I‖ = 2 := by simp
        rw [norm_mul, norm_mul, norm_mul, hn2, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
          abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, mul_pow, mul_pow, Real.sq_sqrt (ha o),
          Real.sq_sqrt (ha v)]
        ring

end PortRow

/-! ### The cells of the candidates on the torus -/

section Geometry

variable {N L P : ℕ} [NeZero N]

/-- A plane point in the box of half-side `10 L + 1`. -/
def angularTorus_InBox (L : ℕ) (u : Plane) : Prop :=
  (-(10 * (L : ℤ) + 1) ≤ u.1 ∧ u.1 ≤ 10 * L + 1) ∧ (-(10 * (L : ℤ) + 1) ≤ u.2 ∧ u.2 ≤ 10 * L + 1)

/-- One coordinate of two candidates whose cells meet. -/
private theorem angularTorus_coord_eq (hPN : P ∣ N) (hLP : 20 * L + 3 < P) {a b c : ZMod N}
    {m m' : ℤ} (ha : P ∣ (a - c).val) (hb : P ∣ (b - c).val)
    (hm : -(10 * (L : ℤ) + 1) ≤ m ∧ m ≤ 10 * L + 1)
    (hm' : -(10 * (L : ℤ) + 1) ≤ m' ∧ m' ≤ 10 * L + 1)
    (hab : a + (m : ZMod N) = b + (m' : ZMod N)) : a = b ∧ m = m' := by
  have hP0 : NeZero P := ⟨by omega⟩
  let φ := ZMod.castHom hPN (ZMod P)
  have hzero : ∀ x : ZMod N, P ∣ x.val → φ x = 0 := fun x hx => by
    rw [ZMod.castHom_apply, ZMod.cast_eq_val, (ZMod.natCast_eq_zero_iff _ _).2 hx]
  have h1 := hzero _ ha
  have h2 := hzero _ hb
  rw [map_sub, sub_eq_zero] at h1 h2
  have h3 := congrArg φ hab
  rw [map_add, map_add, map_intCast, map_intCast, h1, h2] at h3
  have h4 : (m : ZMod P) = (m' : ZMod P) := add_left_cancel h3
  have hLP' : 20 * (L : ℤ) + 3 < P := by exact_mod_cast hLP
  have hmm : m = m' := angularTorus_int_eq (N := P) (by rw [abs_lt]; constructor <;> omega) h4
  subst hmm
  exact ⟨add_right_cancel hab, rfl⟩

/-- Two candidates whose cells (boxes of half-side `10 L + 1`) share a site coincide, and so do
the two cell points, for `P ∣ N` and `20 L + 3 < P`. -/
private theorem angularTorus_cand_eq (hPN : P ∣ N) (hLP : 20 * L + 3 < P) {c₀ p o : Site N}
    (hp : p ∈ candSet N P c₀) (ho : o ∈ candSet N P c₀) {u u' : Plane}
    (hu : angularTorus_InBox L u) (hu' : angularTorus_InBox L u')
    (h : cellEmb N p u = cellEmb N o u') : p = o ∧ u = u' := by
  simp only [candSet, Finset.mem_filter, Finset.mem_univ, true_and] at hp ho
  simp only [cellEmb, Prod.ext_iff, Prod.fst_add, Prod.snd_add] at h
  obtain ⟨e1, f1⟩ := angularTorus_coord_eq hPN hLP hp.1 ho.1 hu.1 hu'.1 h.1
  obtain ⟨e2, f2⟩ := angularTorus_coord_eq hPN hLP hp.2 ho.2 hu.2 hu'.2 h.2
  exact ⟨Prod.ext e1 e2, Prod.ext f1 f2⟩

/-- The cell slots lie in the box of half-side `10 L + 1`. -/
private theorem angularTorus_slot_box (hL : 1 ≤ L) (s : CellSlot L) :
    angularTorus_InBox L (slotPlane L s) :=
  angularTorus_slotPlane_bound hL s

/-- The root lies in the box. -/
private theorem angularTorus_zero_box (L : ℕ) : angularTorus_InBox L 0 := by
  simp only [angularTorus_InBox, Prod.fst_zero, Prod.snd_zero]
  omega

/-- The potential of the exposed law at a slot of the cell of a candidate: the cell coordinate,
plus the used shift at a marked root. -/
private theorem angularTorus_exposed_slot (hL : 1 ≤ L) (hPN : P ∣ N) (hLP : 20 * L + 3 < P)
    (c₀ : Site N) (σ : ℝ) (w : (candSet N P c₀ → (Bool × CellCoord L) × (ℝ × ℝ)) × (Site N → ℝ))
    (o : candSet N P c₀) (s : CellSlot L) :
    (exposedMap N L P c₀ σ w).1 (cellEmb N o (slotPlane L s)) =
      (w.1 o).1.2 s + (if s = none ∧ (w.1 o).1.1 = true then (w.1 o).2.2 else 0) := by
  have hex : ∃ p : candSet N P c₀ × CellSlot L,
      cellEmb N (p.1 : Site N) (slotPlane L p.2) = cellEmb N o (slotPlane L s) := ⟨(o, s), rfl⟩
  obtain ⟨h1, h2⟩ := angularTorus_cand_eq hPN hLP hex.choose.1.property o.property
    (angularTorus_slot_box hL _) (angularTorus_slot_box hL s) hex.choose_spec
  have e1 : hex.choose.1 = o := Subtype.ext h1
  have e2 : hex.choose.2 = s := angularTorus_slotPlane_injective hL h2
  simp only [exposedMap, dite_eq_left hex]
  rw [e1, e2]

/-- The potential of the exposed law off the cell of a candidate does not depend on that
candidate's cell. -/
private theorem angularTorus_exposed_off (c₀ : Site N) (σ : ℝ)
    (w : (candSet N P c₀ → (Bool × CellCoord L) × (ℝ × ℝ)) × (Site N → ℝ))
    (o : candSet N P c₀) (c : (Bool × CellCoord L) × (ℝ × ℝ)) {x : Site N}
    (hx : x ∉ angularTorus_sites N L o) :
    (exposedMap N L P c₀ σ (Function.update w.1 o c, w.2)).1 x = (exposedMap N L P c₀ σ w).1 x := by
  by_cases h : ∃ p : candSet N P c₀ × CellSlot L, cellEmb N (p.1 : Site N) (slotPlane L p.2) = x
  · have hne : h.choose.1 ≠ o := by
      intro he
      apply hx
      have hs := h.choose_spec
      rw [he] at hs
      exact Finset.mem_image.2 ⟨h.choose.2, Finset.mem_univ _, hs⟩
    simp only [exposedMap, dite_eq_left h, Function.update_of_ne hne]
  · simp only [exposedMap, dite_eq_right h]

/-- The strength of the exposed law at a candidate: `σ t` on the marked branch, `0` otherwise. -/
private theorem angularTorus_exposed_str (c₀ : Site N) (σ : ℝ)
    (w : (candSet N P c₀ → (Bool × CellCoord L) × (ℝ × ℝ)) × (Site N → ℝ))
    (o : candSet N P c₀) :
    (exposedMap N L P c₀ σ w).2 o = if (w.1 o).1.1 = true then σ * (w.1 o).2.1 else 0 := by
  simp only [exposedMap, dite_eq_left o.property]

/-- The strength of the exposed law away from a candidate does not depend on its cell. -/
private theorem angularTorus_exposed_str_off (c₀ : Site N) (σ : ℝ)
    (w : (candSet N P c₀ → (Bool × CellCoord L) × (ℝ × ℝ)) × (Site N → ℝ))
    (o : candSet N P c₀) (c : (Bool × CellCoord L) × (ℝ × ℝ)) {x : Site N} (hx : x ≠ o) :
    (exposedMap N L P c₀ σ (Function.update w.1 o c, w.2)).2 x = (exposedMap N L P c₀ σ w).2 x := by
  by_cases h : x ∈ candSet N P c₀
  · have hne : (⟨x, h⟩ : candSet N P c₀) ≠ o := fun he => hx (congrArg Subtype.val he)
    simp only [exposedMap, dite_eq_left h, Function.update_of_ne hne]
  · simp only [exposedMap, dite_eq_right h]

/-- A site of the cell of a candidate other than the candidate is not a candidate. -/
private theorem angularTorus_sites_not_cand (hL : 1 ≤ L) (hPN : P ∣ N) (hLP : 20 * L + 3 < P)
    {c₀ o : Site N} (ho : o ∈ candSet N P c₀) {x : Site N} (hx : x ∈ angularTorus_sites N L o)
    (hxo : x ≠ o) : x ∉ candSet N P c₀ := by
  intro hc
  obtain ⟨s, -, hs⟩ := Finset.mem_image.1 hx
  have h0 : cellEmb N x 0 = x := by simp [cellEmb]
  have := (angularTorus_cand_eq hPN hLP hc ho (angularTorus_zero_box L) (angularTorus_slot_box hL s)
    (h0.trans hs.symm)).1
  exact hxo this

omit [NeZero N] in
/-- The cyclic distance of a shift by an integer of modulus at most `K`. -/
private theorem angularTorus_cyclic_le (a : ZMod N) (m : ℤ) (K : ℕ) (hm : -(K : ℤ) ≤ m ∧ m ≤ K) :
    cyclicDist (a + (m : ZMod N)) a ≤ K := by
  unfold cyclicDist
  rcases Int.natAbs_eq m with h | h
  · refine (min_le_left _ _).trans ?_
    rw [add_sub_cancel_left, h, Int.cast_natCast, ZMod.val_natCast]
    refine (Nat.mod_le _ _).trans ?_
    omega
  · refine (min_le_right _ _).trans ?_
    rw [sub_add_cancel_left, h, Int.cast_neg, neg_neg, Int.cast_natCast, ZMod.val_natCast]
    refine (Nat.mod_le _ _).trans ?_
    omega

/-- The sites of the cell of a candidate are within max distance `10 L + 1` of it. -/
private theorem angularTorus_sites_dist (hL : 1 ≤ L) (o : Site N) {x : Site N}
    (hx : x ∈ angularTorus_sites N L o) : torusDist x o ≤ 10 * L + 1 := by
  obtain ⟨s, -, hs⟩ := Finset.mem_image.1 hx
  subst hs
  have hb := angularTorus_slot_box hL s
  simp only [angularTorus_slot, cellEmb, torusDist, Prod.fst_add, Prod.snd_add]
  have hK : ((10 * L + 1 : ℕ) : ℤ) = 10 * (L : ℤ) + 1 := by push_cast; ring
  refine max_le (angularTorus_cyclic_le _ _ _ ?_) (angularTorus_cyclic_le _ _ _ ?_)
  · rw [hK]; exact hb.1
  · rw [hK]; exact hb.2

end Geometry

/-! ### The exterior of a candidate in the exposed law -/

section ExposedExt

variable {N L P : ℕ} [NeZero N]

/-- The potential outside the cell of the candidate `o` of an exposed sample, zero on the cell. -/
def angularTorus_extPot (c₀ : Site N) (σ : ℝ)
    (w : (candSet N P c₀ → (Bool × CellCoord L) × (ℝ × ℝ)) × (Site N → ℝ)) (o : Site N) :
    Site N → ℝ :=
  fun v => if v ∈ angularTorus_sites N L o then 0 else (exposedMap N L P c₀ σ w).1 v

/-- The strengths with the probes `γ` of an exposed sample, with the strength of the candidate
`o` removed. -/
def angularTorus_extStr (c₀ : Site N) (σ : ℝ)
    (w : (candSet N P c₀ → (Bool × CellCoord L) × (ℝ × ℝ)) × (Site N → ℝ)) (γ : Site N → ℝ)
    (o : Site N) : Site N → ℝ :=
  fun v => if v = o then 0 else (exposedMap N L P c₀ σ w).2 v + γ v

/-- The hopping matrix has real entries. -/
private theorem angularTorus_hopping_re (x y : Site N) :
    (((hopping N x y).re : ℝ) : ℂ) = hopping N x y := by
  simp only [hopping, Matrix.of_apply]
  split_ifs <;> simp

/-- The exterior matrix with the port coupling as a real symmetric part plus a diagonal. -/
private theorem angularTorus_portMat_split (V a : Site N → ℝ) (E : ℝ) (j : Site N) (z : ℂ) :
    angularTorus_portMat V a E j z = (torusHam N V - E • 1).map (fun t : ℝ => (t : ℂ)) +
      Matrix.diagonal (fun x => -(Complex.I * a x) +
        if x = j then angularTorus_portCoupling (a j) z else 0) := by
  ext x y
  simp only [angularTorus_portMat, scatArg, Matrix.add_apply, Matrix.sub_apply, Matrix.map_apply,
    Matrix.smul_apply, Matrix.one_apply, Matrix.diagonal_apply, smul_eq_mul]
  split_ifs <;> push_cast <;> ring

/-- Adding a potential and strengths (zero at the port site) to the exterior matrix with the port
coupling. -/
private theorem angularTorus_portMat_add (V₁ V₂ a₁ a₂ : Site N → ℝ) (E : ℝ) (j : Site N) (z : ℂ)
    (hj : a₂ j = 0) :
    angularTorus_portMat (V₁ + V₂) (a₁ + a₂) E j z = angularTorus_portMat V₁ a₁ E j z +
      Matrix.diagonal (fun x => ((V₂ x : ℝ) : ℂ)) -
        Complex.I • Matrix.diagonal (fun x => ((a₂ x : ℝ) : ℂ)) := by
  ext x y
  simp only [angularTorus_portMat, scatArg, torusHam, Matrix.add_apply, Matrix.sub_apply,
    Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.diagonal_apply, smul_eq_mul,
    Pi.add_apply, hj, add_zero]
  split_ifs <;> push_cast <;> ring

variable (hL : 1 ≤ L) (hPN : P ∣ N) (hLP : 20 * L + 3 < P)
include hL hPN hLP

/-- The torus matrix of a sample whose candidate `o` is marked with cell coordinates `y`, status
`(t, d)`: the exterior matrix with the port coupling is the torus matrix of the cell of `o` with
the exterior `angularTorus_extPot`, `angularTorus_extStr` and root strength `σ t`. -/
private theorem angularTorus_exposed_mat (c₀ : Site N) (σ : ℝ)
    (w : (candSet N P c₀ → (Bool × CellCoord L) × (ℝ × ℝ)) × (Site N → ℝ))
    (o : candSet N P c₀) (y : CellCoord L) (t d : ℝ) {γ : Site N → ℝ}
    (hγ : ∀ v ∈ angularTorus_sites N L o, γ v = 0) (E : ℝ) {j : Site N}
    (hj : j ∉ angularTorus_sites N L o) (z : ℂ) :
    angularTorus_portMat
        (exposedMap N L P c₀ σ (Function.update w.1 o ((true, y), (t, d)), w.2)).1
        ((exposedMap N L P c₀ σ (Function.update w.1 o ((true, y), (t, d)), w.2)).2 + γ) E j z =
      angularTorus_mat N L o (angularTorus_portMat (angularTorus_extPot c₀ σ w o)
        (angularTorus_extStr c₀ σ w γ o) E j z) y d (σ * t) := by
  have hN : 20 * L + 4 ≤ N := by
    have := Nat.le_of_dvd (NeZero.pos N) hPN
    omega
  have ho : (o : Site N) ∈ angularTorus_sites N L o := by
    have := angularTorus_slot_mem (N := N) (L := L) (o : Site N) none
    rwa [angularTorus_slot_none] at this
  have hjo : j ≠ o := fun h => hj (h ▸ ho)
  have hV : (exposedMap N L P c₀ σ (Function.update w.1 o ((true, y), (t, d)), w.2)).1 =
      angularTorus_extPot c₀ σ w o + angularTorus_pot N L o y d := by
    funext v
    simp only [Pi.add_apply, angularTorus_extPot]
    by_cases hv : v ∈ angularTorus_sites N L o
    · obtain ⟨s, -, hs⟩ := Finset.mem_image.1 hv
      subst hs
      simp only [hv, ite_true, zero_add]
      rw [angularTorus_pot_slot hL hN, angularTorus_slot, angularTorus_exposed_slot hL hPN hLP]
      simp only [Function.update_self, and_true, rootShift]
      by_cases hs : s = none
      · subst hs
        simp
      · simp [hs]
    · simp only [hv, ite_false]
      rw [angularTorus_pot_out (o : Site N) y d hv, add_zero]
      exact angularTorus_exposed_off (L := L) (P := P) c₀ σ w o ((true, y), (t, d)) hv
  have ha : (exposedMap N L P c₀ σ (Function.update w.1 o ((true, y), (t, d)), w.2)).2 + γ =
      angularTorus_extStr c₀ σ w γ o + fun v : Site N => if v = (o : Site N) then σ * t else 0 := by
    funext v
    simp only [Pi.add_apply, angularTorus_extStr]
    by_cases hv : v = o
    · subst hv
      simp only [ite_true, zero_add]
      rw [hγ _ ho, add_zero, angularTorus_exposed_str]
      simp
    · simp only [hv, ite_false, add_zero]
      rw [angularTorus_exposed_str_off c₀ σ w o _ hv]
  rw [hV, ha, angularTorus_portMat_add _ _ _ _ E j z (by simp [hjo]), angularTorus_mat]
  congr 2
  ext x x'
  simp only [Matrix.diagonal_apply]
  split_ifs <;> simp

/-- The exterior matrix of the candidate `o` equals `Adj - E` on every entry touching its cell. -/
private theorem angularTorus_exposed_hQ (c₀ : Site N) (σ : ℝ)
    (w : (candSet N P c₀ → (Bool × CellCoord L) × (ℝ × ℝ)) × (Site N → ℝ))
    {o : Site N} (ho : o ∈ candSet N P c₀) {γ : Site N → ℝ}
    (hγ : ∀ v ∈ angularTorus_sites N L o, γ v = 0) (E : ℝ) {j : Site N}
    (hj : j ∉ angularTorus_sites N L o) (z : ℂ) :
    ∀ x x', (x ∈ angularTorus_sites N L o ∨ x' ∈ angularTorus_sites N L o) →
      angularTorus_portMat (angularTorus_extPot c₀ σ w o) (angularTorus_extStr c₀ σ w γ o) E j z
        x x' = hopping N x x' - if x = x' then (E : ℂ) else 0 := by
  intro x x' hx
  rw [angularTorus_portMat_split]
  simp only [Matrix.add_apply, Matrix.map_apply, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.one_apply, torusHam, Matrix.add_apply, Matrix.diagonal_apply, smul_eq_mul]
  by_cases hxx : x = x'
  · subst hxx
    have hxs : x ∈ angularTorus_sites N L o := hx.elim id id
    have hxj : x ≠ j := fun h => hj (h ▸ hxs)
    have hstr : angularTorus_extStr c₀ σ w γ o x = 0 := by
      simp only [angularTorus_extStr]
      split_ifs with hxo
      · rfl
      · have hnc := angularTorus_sites_not_cand hL hPN hLP ho hxs hxo
        simp only [exposedMap, dite_eq_right hnc, zero_add]
        exact hγ x hxs
    have hpot : angularTorus_extPot c₀ σ w o x = 0 := by
      simp [angularTorus_extPot, hxs]
    simp only [ite_true, hstr, hpot, hxj, ite_false]
    conv_rhs => rw [← angularTorus_hopping_re x x]
    push_cast
    ring
  · simp only [hxx, ite_false]
    conv_rhs => rw [← angularTorus_hopping_re x x']
    push_cast
    ring

end ExposedExt

/-! ### Almost sure invertibility of the principal blocks -/

section Good

variable {N : ℕ} [NeZero N]

/-- The potentials for which every principal submatrix of `Ĥ - E` is invertible. -/
def angularTorus_Good (E : ℝ) (V : Site N → ℝ) : Prop :=
  ∀ S : Finset (Site N), IsUnit ((torusHam N V - E • 1).submatrix (fun x : S => (x : Site N))
    (fun x : S => (x : Site N))).det

omit [NeZero N] in
/-- `Ĥ - E` is symmetric. -/
private theorem angularTorus_shifted_symm [NeZero N] (V : Site N → ℝ) (E : ℝ) :
    (torusHam N V - E • 1)ᵀ = torusHam N V - E • 1 := by
  rw [Matrix.transpose_sub, angularTorus_torusHam_transpose, Matrix.transpose_smul,
    Matrix.transpose_one]

/-- A principal block of `Ĥ - E` on any set of sites is invertible for a good potential. -/
private theorem angularTorus_good_sub {E : ℝ} {V : Site N → ℝ} (hV : angularTorus_Good E V)
    (p : Site N → Prop) [DecidablePred p] :
    IsUnit ((torusHam N V - E • 1).submatrix (Subtype.val : {x // p x} → Site N)
      Subtype.val).det := by
  have h := hV (Finset.univ.filter p)
  rw [← Matrix.det_submatrix_equiv_self (Equiv.subtypeEquivRight
    (p := fun x => x ∈ Finset.univ.filter p) (q := p) (fun x => by simp))]
  convert h using 2
  ext x x'
  rfl

/-- For a good potential, every principal block of the exterior matrix with absorption `a ≥ 0`
and the port coupling of `|z| < 1` is invertible, on any set of sites where the potential agrees
with a good one. -/
private theorem angularTorus_good_port {E : ℝ} {V V' : Site N → ℝ} (hV : angularTorus_Good E V)
    (p : Site N → Prop) [DecidablePred p] (hVV : ∀ x, p x → V' x = V x) {a : Site N → ℝ}
    (ha : ∀ x, 0 ≤ a x) (j : Site N) {z : ℂ} (hz : ‖z‖ < 1) :
    IsUnit ((angularTorus_portMat V' a E j z).submatrix (Subtype.val : {x // p x} → Site N)
      Subtype.val).det := by
  have hT : (torusHam N V' - E • 1).submatrix (Subtype.val : {x // p x} → Site N)
      (Subtype.val : {x // p x} → Site N) =
      (torusHam N V - E • 1).submatrix (Subtype.val : {x // p x} → Site N)
        (Subtype.val : {x // p x} → Site N) := by
    ext x x'
    simp only [Matrix.submatrix_apply, Matrix.sub_apply, torusHam, Matrix.add_apply,
      Matrix.diagonal_apply, Subtype.val_inj]
    split_ifs with h
    · subst h; rw [hVV _ x.property]
    · rfl
  have hsplit : (angularTorus_portMat V' a E j z).submatrix (Subtype.val : {x // p x} → Site N)
      (Subtype.val : {x // p x} → Site N) =
      ((torusHam N V - E • 1).submatrix (Subtype.val : {x // p x} → Site N)
        (Subtype.val : {x // p x} → Site N)).map (fun t : ℝ => (t : ℂ)) +
      Matrix.diagonal (fun x : {x // p x} => -(Complex.I * a x) +
        if (x : Site N) = j then angularTorus_portCoupling (a j) z else 0) := by
    rw [← hT, angularTorus_portMat_split]
    ext x x'
    simp only [Matrix.submatrix_apply, Matrix.add_apply, Matrix.map_apply,
      Matrix.diagonal_apply, Subtype.val_inj]
  rw [hsplit]
  refine angularTorus_nullvec ?_ (angularTorus_good_sub hV p) (fun x => ?_) (fun x hx => ?_)
  · rw [Matrix.transpose_submatrix, angularTorus_shifted_symm]
  · simp only [Complex.add_im, Complex.neg_im, Complex.mul_im,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
    split_ifs with h
    · have := angularTorus_portCoupling_im (ha j) hz
      rw [h]
      linarith
    · simp only [Complex.zero_im]
      linarith [ha x.1]
  · simp only [Complex.add_im, Complex.neg_im, Complex.mul_im,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im] at hx ⊢
    by_cases h : (x : Site N) = j
    · simp only [h, ite_true] at hx ⊢
      have h0 : a j - (angularTorus_portCoupling (a j) z).im = 0 := by linarith
      have ha0 := angularTorus_portCoupling_zero hz h0
      rw [ha0]
      simp [angularTorus_portCoupling]
    · simp only [h, ite_false, Complex.zero_im] at hx ⊢
      have : a x.1 = 0 := by linarith
      simp [this]

/-- Good potentials have full Lebesgue measure. -/
private theorem angularTorus_good_ae (E : ℝ) :
    ∀ᵐ V ∂(volume : Measure (Site N → ℝ)), angularTorus_Good E V := by
  unfold angularTorus_Good
  rw [ae_all_iff]
  intro S
  rw [ae_iff]
  let Z : Set (S → ℝ) := {ω | ((((hopping N).map Complex.re - E • 1).submatrix
      (fun x : S => (x : Site N)) (fun x : S => (x : Site N))).map (fun t : ℝ => (t : ℂ)) +
      Matrix.diagonal fun x => (((1 : ℝ) * ω x : ℝ) : ℂ)).det = 0}
  have hZ : volume Z = 0 := finite_volume_det_eq_zero _ one_ne_zero
  have hmp := volume_preserving_piEquivPiSubtypeProd (fun _ : Site N => ℝ) (fun x => x ∈ S)
  refine measure_mono_null ?_ (show volume
    ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Site N => ℝ) (fun x => x ∈ S)) ⁻¹'
      (Z ×ˢ Set.univ)) = 0 by
    rw [hmp.measure_preimage_equiv, Measure.volume_eq_prod, Measure.prod_prod]
    convert mul_eq_zero_of_left hZ _)
  intro V hV
  simp only [Set.mem_preimage, Set.mem_prod, Set.mem_univ, and_true]
  simp only [Set.mem_ofPred_eq, isUnit_iff_ne_zero, not_not] at hV
  show _ = 0
  have hmap := RingHom.map_det Complex.ofRealHom ((torusHam N V - E • 1).submatrix
    (fun x : S => (x : Site N)) (fun x : S => (x : Site N)))
  have he : (((hopping N).map Complex.re - E • 1).submatrix
      (fun x : S => (x : Site N)) (fun x : S => (x : Site N))).map (fun t : ℝ => (t : ℂ)) +
      Matrix.diagonal (fun x => (((1 : ℝ) *
        (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Site N => ℝ) (fun x => x ∈ S) V).1 x :
          ℝ) : ℂ)) =
      Complex.ofRealHom.mapMatrix ((torusHam N V - E • 1).submatrix
        (fun x : S => (x : Site N)) (fun x : S => (x : Site N))) := by
    ext x x'
    simp only [Matrix.add_apply, Matrix.map_apply, Matrix.submatrix_apply, Matrix.sub_apply,
      Matrix.diagonal_apply, RingHom.mapMatrix_apply, torusHam, Matrix.add_apply, one_mul,
      Subtype.val_inj]
    split_ifs <;> simp [MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd]; ring
  rw [he, ← hmap, hV, map_zero]

end Good

/-! ### The adapted basis on the layer of the response matrix -/

section Reduce

variable {L : ℕ}

/-- The change of basis of the response coordinates: the identity on the root and on the
punctured cell, and the adapted basis `O` of §38.1.1 on the layer. -/
def angularTorus_basis (L : ℕ) (fr : LayerFrame) :
    Matrix (Unit ⊕ (punctSet L ⊕ LayerIdx (80 * L - 12)))
      ((Unit ⊕ (punctSet L ⊕ RetIdx (80 * L - 12))) ⊕ Fin 4) ℂ :=
  fun i p => match i, p with
  | Sum.inl _, Sum.inl (Sum.inl _) => 1
  | Sum.inr (Sum.inl x), Sum.inl (Sum.inr (Sum.inl x')) => if x = x' then 1 else 0
  | Sum.inr (Sum.inr q), Sum.inl (Sum.inr (Sum.inr r)) => (layerBasis fr q (Sum.inl r) : ℂ)
  | Sum.inr (Sum.inr q), Sum.inr f => (layerBasis fr q (Sum.inr f) : ℂ)
  | _, _ => 0

/-- The change of basis of the response coordinates is orthogonal. -/
private theorem angularTorus_basis_orth (fr : LayerFrame) :
    (angularTorus_basis L fr)ᵀ * angularTorus_basis L fr = 1 ∧
      angularTorus_basis L fr * (angularTorus_basis L fr)ᵀ = 1 := by
  obtain ⟨h1, h2⟩ := layerBasis_orthogonal (m := 80 * L - 12) fr
  have hc1 : ∀ p p', ∑ q, ((layerBasis fr q p : ℝ) : ℂ) * (layerBasis fr q p' : ℝ) =
      if p = p' then 1 else 0 := fun p p' => by
    have := congrFun (congrFun h1 p) p'
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] at this
    split_ifs at this ⊢ <;> exact_mod_cast this
  have hc2 : ∀ q q', ∑ p, ((layerBasis fr q p : ℝ) : ℂ) * (layerBasis fr q' p : ℝ) =
      if q = q' then 1 else 0 := fun q q' => by
    have := congrFun (congrFun h2 q) q'
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] at this
    split_ifs at this ⊢ <;> exact_mod_cast this
  simp only [Fintype.sum_sum_type] at hc1 hc2
  constructor
  · ext p p'
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, Fintype.sum_sum_type]
    rcases p with (⟨⟩ | x | r) | f <;> rcases p' with (⟨⟩ | x' | r') | f' <;>
      simp [angularTorus_basis, hc1, eq_comm]
  · ext i i'
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, Fintype.sum_sum_type]
    rcases i with ⟨⟩ | x | q <;> rcases i' with ⟨⟩ | x' | q' <;>
      simp [angularTorus_basis, hc2]

/-- The exterior matrix in the adapted basis `Oᵀ T O` of §38.1.5. -/
def angularTorus_adapt {m : ℕ} (fr : LayerFrame) (Th : Matrix (LayerIdx m) (LayerIdx m) ℂ) :
    Matrix (RetIdx m ⊕ Fin 4) (RetIdx m ⊕ Fin 4) ℂ :=
  ((layerBasis fr).map fun t : ℝ => (t : ℂ))ᵀ * Th * (layerBasis fr).map fun t : ℝ => (t : ℂ)

/-- The coupling of the retained coordinates to the normal directions in the adapted basis. -/
def angularTorus_col {m : ℕ} (L : ℕ) (fr : LayerFrame) (Th : Matrix (LayerIdx m) (LayerIdx m) ℂ) :
    Matrix (Unit ⊕ (punctSet L ⊕ RetIdx m)) (Fin 4) ℂ :=
  fun p f => match p with
  | Sum.inr (Sum.inr j) => angularTorus_adapt fr Th (Sum.inl j) (Sum.inr f)
  | _ => 0

/-- The coupling of the normal directions to the retained coordinates in the adapted basis. -/
def angularTorus_row {m : ℕ} (L : ℕ) (fr : LayerFrame) (Th : Matrix (LayerIdx m) (LayerIdx m) ℂ) :
    Matrix (Fin 4) (Unit ⊕ (punctSet L ⊕ RetIdx m)) ℂ :=
  fun f p => match p with
  | Sum.inr (Sum.inr j) => angularTorus_adapt fr Th (Sum.inr f) (Sum.inl j)
  | _ => 0

/-- The entries of the response matrix in the adapted basis on the layer: the retained
coupling `N_b O` of §38.2.1 and no coupling of the root or the cell to the normal directions. -/
private theorem angularTorus_basis_conj (hL : 1 ≤ L) (fr : LayerFrame) (v : punctSet L → ℝ)
    (E r a : ℝ) (Th : Matrix (LayerIdx (80 * L - 12)) (LayerIdx (80 * L - 12)) ℂ) :
    ((angularTorus_basis L fr)ᵀ * respMat L v E r a (layerCoupling L) Th *
        angularTorus_basis L fr).toBlocks₁₁ =
      respMat L v E r a (retCoupling L fr) (angularTorus_adapt fr Th).toBlocks₁₁ ∧
    ((angularTorus_basis L fr)ᵀ * respMat L v E r a (layerCoupling L) Th *
        angularTorus_basis L fr).toBlocks₁₂ = angularTorus_col L fr Th ∧
    ((angularTorus_basis L fr)ᵀ * respMat L v E r a (layerCoupling L) Th *
        angularTorus_basis L fr).toBlocks₂₁ = angularTorus_row L fr Th ∧
    ((angularTorus_basis L fr)ᵀ * respMat L v E r a (layerCoupling L) Th *
        angularTorus_basis L fr).toBlocks₂₂ = (angularTorus_adapt fr Th).toBlocks₂₂ := by
  have hker := (retCoupling_spec L hL fr).1
  have hk : ∀ (x : punctSet L) (f : Fin 4),
      ∑ q, ((layerCoupling L x q : ℝ) : ℂ) * (layerBasis fr q (Sum.inr f) : ℝ) = 0 := by
    intro x f
    have := congrFun (congrFun hker x) f
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.zero_apply] at this
    exact_mod_cast this
  simp only [Fintype.sum_sum_type] at hk
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext p p'
    simp only [Matrix.toBlocks₁₁, Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Fintype.sum_sum_type]
    rcases p with ⟨⟩ | x | j <;> rcases p' with ⟨⟩ | x' | j' <;>
      simp [angularTorus_basis, respMat, retCoupling, angularTorus_adapt, Matrix.mul_apply]
  · ext p f
    simp only [Matrix.toBlocks₁₂, Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Fintype.sum_sum_type]
    rcases p with ⟨⟩ | x | j <;>
      simp [angularTorus_basis, respMat, angularTorus_col, angularTorus_adapt, Matrix.mul_apply]
    exact hk x f
  · ext f p
    simp only [Matrix.toBlocks₂₁, Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Fintype.sum_sum_type]
    rcases p with ⟨⟩ | x | j <;>
      simp [angularTorus_basis, respMat, angularTorus_row, angularTorus_adapt, Matrix.mul_apply]
    simpa [mul_comm] using hk x f
  · ext f f'
    simp only [Matrix.toBlocks₂₂, Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Fintype.sum_sum_type]
    simp [angularTorus_basis, respMat, angularTorus_adapt, Matrix.mul_apply]

/-- The Schur complement of the response matrix in the adapted basis is the response matrix
of (38.21) with the retained coupling and `T̂ = schurC (Oᵀ T O)`. -/
private theorem angularTorus_conj_schur (hL : 1 ≤ L) (fr : LayerFrame) (v : punctSet L → ℝ)
    (E r a : ℝ) (Th : Matrix (LayerIdx (80 * L - 12)) (LayerIdx (80 * L - 12)) ℂ) :
    schurC ((angularTorus_basis L fr)ᵀ * respMat L v E r a (layerCoupling L) Th *
        angularTorus_basis L fr) =
      respMat L v E r a (retCoupling L fr) (schurC (angularTorus_adapt fr Th)) := by
  obtain ⟨b11, b12, b21, b22⟩ := angularTorus_basis_conj hL fr v E r a Th
  ext p p'
  simp only [schurC, b11, b12, b21, b22, Matrix.sub_apply, Matrix.mul_apply]
  rcases p with ⟨⟩ | x | j <;> rcases p' with ⟨⟩ | x' | j' <;>
    simp [respMat, angularTorus_col, angularTorus_row, Matrix.mul_apply, Matrix.toBlocks₁₂,
      Matrix.toBlocks₂₁]

/-- Conjugation by the orthogonal change of basis preserves invertibility and conjugates the
inverse. -/
private theorem angularTorus_conj_inv (fr : LayerFrame)
    (Mc : Matrix (Unit ⊕ (punctSet L ⊕ LayerIdx (80 * L - 12)))
      (Unit ⊕ (punctSet L ⊕ LayerIdx (80 * L - 12))) ℂ) :
    (IsUnit ((angularTorus_basis L fr)ᵀ * Mc * angularTorus_basis L fr).det ↔ IsUnit Mc.det) ∧
      (IsUnit Mc.det → ((angularTorus_basis L fr)ᵀ * Mc * angularTorus_basis L fr)⁻¹ =
        (angularTorus_basis L fr)ᵀ * Mc⁻¹ * angularTorus_basis L fr) := by
  obtain ⟨o1, o2⟩ := angularTorus_basis_orth (L := L) fr
  set U := angularTorus_basis L fr
  have hinv : IsUnit Mc.det → Uᵀ * Mc * U * (Uᵀ * Mc⁻¹ * U) = 1 := fun h => by
    calc Uᵀ * Mc * U * (Uᵀ * Mc⁻¹ * U) = Uᵀ * (Mc * (U * Uᵀ) * Mc⁻¹) * U := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [o2, Matrix.mul_one, Matrix.mul_nonsing_inv _ h, Matrix.mul_one, o1]
  refine ⟨⟨fun h => ?_, fun h => Matrix.isUnit_det_of_right_inverse (hinv h)⟩,
    fun h => Matrix.inv_eq_right_inv (hinv h)⟩
  obtain ⟨B', hB'⟩ : ∃ B', B' = Uᵀ * Mc * U := ⟨_, rfl⟩
  rw [← hB'] at h
  refine Matrix.isUnit_det_of_right_inverse (B := U * B'⁻¹ * Uᵀ) ?_
  have e : Mc = U * B' * Uᵀ := by
    rw [hB', ← Matrix.mul_assoc, ← Matrix.mul_assoc, o2, Matrix.one_mul, Matrix.mul_assoc, o2,
      Matrix.mul_one]
  calc Mc * (U * B'⁻¹ * Uᵀ) = U * (B' * (Uᵀ * U) * B'⁻¹) * Uᵀ := by
        rw [e]; simp only [Matrix.mul_assoc]
    _ = 1 := by rw [o1, Matrix.mul_one, Matrix.mul_nonsing_inv _ h, Matrix.mul_one, o2]

/-- The source of the layer in the adapted basis: `schurK` of the conjugated response matrix
at `Uᵀ k₀` is `k̂ = schurK (Oᵀ T O) (Oᵀ k)` on the retained coordinates. -/
private theorem angularTorus_conj_source (hL : 1 ≤ L) (fr : LayerFrame) (v : punctSet L → ℝ)
    (E r a : ℝ) (Th : Matrix (LayerIdx (80 * L - 12)) (LayerIdx (80 * L - 12)) ℂ)
    (k : LayerIdx (80 * L - 12) → ℂ) :
    schurK ((angularTorus_basis L fr)ᵀ * respMat L v E r a (layerCoupling L) Th *
        angularTorus_basis L fr)
      ((angularTorus_basis L fr)ᵀ *ᵥ fun i => match i with
        | Sum.inr (Sum.inr q) => k q
        | _ => 0) = fun p => match p with
      | Sum.inr (Sum.inr j) => schurK (angularTorus_adapt fr Th)
          (((layerBasis fr).map fun t : ℝ => (t : ℂ))ᵀ *ᵥ k) j
      | _ => 0 := by
  obtain ⟨-, b12, -, b22⟩ := angularTorus_basis_conj hL fr v E r a Th
  ext p
  simp only [schurK, b12, b22, Pi.sub_apply]
  rcases p with ⟨⟩ | x | j <;>
    simp [Matrix.mulVec, dotProduct, angularTorus_col, Fintype.sum_sum_type,
      angularTorus_basis, angularTorus_adapt, Matrix.toBlocks₁₂, Matrix.toBlocks₂₂]

/-- The response matrix with the full layer coupling and exterior `T` reduces to the response
matrix of (38.21) with the retained coupling and `T̂ = schurC (Oᵀ T O)`, §38.1.5: the two are
invertible together, have the same root entry of the inverse, and a source `k` on the layer
gives the root response `Σ_j G_{0j} k̂_j` with `k̂ = schurK (Oᵀ T O) (Oᵀ k)`. -/
private theorem angularTorus_reduce (hL : 1 ≤ L) (fr : LayerFrame) (v : punctSet L → ℝ)
    (E r a : ℝ) (Th : Matrix (LayerIdx (80 * L - 12)) (LayerIdx (80 * L - 12)) ℂ)
    (hU : IsUnit (angularTorus_adapt fr Th).toBlocks₂₂.det) :
    (IsUnit (respMat L v E r a (layerCoupling L) Th).det ↔
      IsUnit (respMat L v E r a (retCoupling L fr) (schurC (angularTorus_adapt fr Th))).det) ∧
    (respMat L v E r a (layerCoupling L) Th)⁻¹ (Sum.inl ()) (Sum.inl ()) =
      (respMat L v E r a (retCoupling L fr) (schurC (angularTorus_adapt fr Th)))⁻¹
        (Sum.inl ()) (Sum.inl ()) ∧
    ∀ k : LayerIdx (80 * L - 12) → ℂ,
      ∑ q, (respMat L v E r a (layerCoupling L) Th)⁻¹ (Sum.inl ()) (Sum.inr (Sum.inr q)) * k q =
        ∑ j, (respMat L v E r a (retCoupling L fr) (schurC (angularTorus_adapt fr Th)))⁻¹
          (Sum.inl ()) (Sum.inr (Sum.inr j)) *
          schurK (angularTorus_adapt fr Th)
            (((layerBasis fr).map fun t : ℝ => (t : ℂ))ᵀ *ᵥ k) j := by
  obtain ⟨-, -, -, b22⟩ := angularTorus_basis_conj hL fr v E r a Th
  have hBR := angularTorus_conj_schur hL fr v E r a Th
  obtain ⟨hBU, hBi⟩ := angularTorus_conj_inv fr (respMat L v E r a (layerCoupling L) Th)
  obtain ⟨-, o2⟩ := angularTorus_basis_orth (L := L) fr
  set U := angularTorus_basis L fr with hUdef
  set Mc := respMat L v E r a (layerCoupling L) Th with hMc
  set R := respMat L v E r a (retCoupling L fr) (schurC (angularTorus_adapt fr Th)) with hR
  set B := Uᵀ * Mc * U with hB
  have hB22 : IsUnit B.toBlocks₂₂.det := by rw [b22]; exact hU
  have hunit : IsUnit Mc.det ↔ IsUnit R.det := by
    rw [← hBU, ← hBR]
    exact angularTorus_schur_unit hB22
  refine ⟨hunit, ?_, fun k => ?_⟩
  · by_cases h : IsUnit Mc.det
    · rw [← hBR, (schur_inv (hBU.2 h) hB22).2, hBi h]
      simp [Matrix.toBlocks₁₁, Matrix.mul_apply, Fintype.sum_sum_type, hUdef,
        angularTorus_basis]
    · rw [Matrix.nonsing_inv_apply_not_isUnit _ h,
        Matrix.nonsing_inv_apply_not_isUnit _ (fun h' => h (hunit.2 h'))]
      simp only [Matrix.zero_apply]
  · by_cases h : IsUnit Mc.det
    · have e1 := congrFun (schur_solve (hBU.2 h) hB22 (Uᵀ *ᵥ fun i => match i with
        | Sum.inr (Sum.inr q) => k q
        | _ => 0)) (Sum.inl ())
      rw [angularTorus_conj_source hL fr v E r a Th k, hBR, hBi h, Matrix.mulVec_mulVec,
        Matrix.mul_assoc, Matrix.mul_assoc, o2, Matrix.mul_one, ← Matrix.mulVec_mulVec] at e1
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type] at e1
      simpa [hUdef, angularTorus_basis] using e1.symm
    · rw [Matrix.nonsing_inv_apply_not_isUnit _ h,
        Matrix.nonsing_inv_apply_not_isUnit _ (fun h' => h (hunit.2 h'))]
      simp

end Reduce

/-! ### The torus matrix and the response matrix at the marked variables -/

section Marked

variable {N L : ℕ} [NeZero N]

/-- The exterior plus the sampled layer diagonal is the boundary matrix `𝒯`. -/
private theorem angularTorus_boundaryHam {m : ℕ} (T : Matrix (LayerIdx m) (LayerIdx m) ℂ)
    (fr : LayerFrame) (ω : LayerVar → ℝ) (β : LayerIdx m → ℝ) :
    T + Matrix.diagonal (fun q => (((if q.isLeft then ω none else 0) +
        cornerDiag fr (fun c => ω (some c)) q + bumpDiag fr β q : ℝ) : ℂ)) =
      boundaryHam T fr ω β := by
  ext p q
  simp only [boundaryHam, layerHam, cornerHam, singleProj, Matrix.add_apply, Matrix.smul_apply,
    Matrix.diagonal_apply, smul_eq_mul]
  by_cases h : p = q
  · subst h
    rcases p with i | c <;> simp [Sum.isLeft] <;> ring
  · simp [h]

/-- The response matrix of (38.21) is complex symmetric when its exterior block is. -/
private theorem angularTorus_respMat_symm {ιP : Type*}
    (v : punctSet L → ℝ) (E r a : ℝ) (Nm : Matrix (punctSet L) ιP ℝ) {Th : Matrix ιP ιP ℂ}
    (hTh : Thᵀ = Th) : (respMat L v E r a Nm Th)ᵀ = respMat L v E r a Nm Th := by
  have hc : ∀ x x' : punctSet L, cellMat L v E x' x = cellMat L v E x x' := fun x x' => by
    by_cases h : x = x'
    · subst h; rfl
    · simp only [cellMat, cellAdj, Matrix.sub_apply, Matrix.add_apply, Matrix.of_apply,
        Matrix.diagonal_apply, Matrix.smul_apply, Matrix.one_apply, h, Ne.symm h, ite_false,
        angularTorus_planeAdj_comm (x' : Plane)]
  ext i j
  rcases i with ⟨⟩ | x | q <;> rcases j with ⟨⟩ | x' | q' <;>
    simp [respMat, Matrix.transpose_apply, hc]
  exact congrFun (congrFun hTh q) q'

/-- The exterior seen from the layer is complex symmetric for a complex symmetric `Q`. -/
private theorem angularTorus_ext_symm (o : Site N) {Q : Matrix (Site N) (Site N) ℂ}
    (hQs : Qᵀ = Q) : (angularTorus_ext N L o Q)ᵀ = angularTorus_ext N L o Q :=
  angularTorus_schurC_symm (by rw [angularTorus_outer, Matrix.transpose_submatrix, hQs])

/-- At the marked variables, the torus resolvent from the root is read from the response
matrix of (38.21) with the exterior `T` of the outside sites, §38.2.3: `G_oo` is `markedG`, and the
entry to an outside site `x` times `√a` is the amplitude `markedAmp` of the source
`-(Q_{BX} Q_{XX}⁻¹)_{·x}`. -/
private theorem angularTorus_marked (hL : 1 ≤ L) (hN : 20 * L + 4 ≤ N) (o : Site N)
    {Q : Matrix (Site N) (Site N) ℂ} {E : ℝ}
    (hQ : ∀ x y, (x ∈ angularTorus_sites N L o ∨ y ∈ angularTorus_sites N L o) →
      Q x y = hopping N x y - if x = y then (E : ℂ) else 0) (hQs : Qᵀ = Q)
    (hX : IsUnit (Q.submatrix (Subtype.val : angularTorus_ExtSite N L o → Site N) Subtype.val).det)
    (fr : LayerFrame) (v₀ : punctSet L → ℝ) (hκ : 0 < shellResp L v₀ E) (X : MarkedVar L)
    (d a : ℝ) (ha : 0 ≤ a)
    (hU : IsUnit (angularTorus_adapt fr
      (boundaryHam (angularTorus_ext N L o Q) fr X.2.2.2.1 X.2.2.2.2)).toBlocks₂₂.det) :
    (angularTorus_mat N L o Q (slotCoord L (markedSample L fr v₀ E X)) d a)⁻¹ o o =
      markedG L fr v₀ E (angularTorus_ext N L o Q) d a X ∧
    ∀ (c : ℂ) (x : angularTorus_ExtSite N L o),
      (Real.sqrt a : ℂ) * c *
          (angularTorus_mat N L o Q (slotCoord L (markedSample L fr v₀ E X)) d a)⁻¹ o x =
        markedAmp L fr v₀ E (angularTorus_ext N L o Q) (fun q => c * angularTorus_src N L o Q x q)
          d a X := by
  obtain ⟨-, t2, t3⟩ := angularTorus_torus_reduce hL hN o hQ hX
    (slotCoord L (markedSample L fr v₀ E X)) d a
  have hbh := angularTorus_boundaryHam (angularTorus_ext N L o Q) fr X.2.2.2.1 X.2.2.2.2
  have hTh : angularTorus_ext N L o Q +
      Matrix.diagonal (fun q => (((slotCoord L (markedSample L fr v₀ E X)) (some (Sum.inr q)) :
        ℝ) : ℂ)) = boundaryHam (angularTorus_ext N L o Q) fr X.2.2.2.1 X.2.2.2.2 := hbh
  rw [hTh] at t2 t3
  obtain ⟨-, r2, r3⟩ := angularTorus_reduce hL fr
    (fun x => (slotCoord L (markedSample L fr v₀ E X)) (some (Sum.inl x))) E
    ((slotCoord L (markedSample L fr v₀ E X)) none + d) a
    (boundaryHam (angularTorus_ext N L o Q) fr X.2.2.2.1 X.2.2.2.2) hU
  have hR : markedResp L fr v₀ E (angularTorus_ext N L o Q) d a X =
      respMat L (fun x => (slotCoord L (markedSample L fr v₀ E X)) (some (Sum.inl x))) E
        ((slotCoord L (markedSample L fr v₀ E X)) none + d) a (retCoupling L fr)
        (schurC (angularTorus_adapt fr
          (boundaryHam (angularTorus_ext N L o Q) fr X.2.2.2.1 X.2.2.2.2))) := rfl
  refine ⟨by rw [t2, r2, markedG, hR], fun c x => ?_⟩
  -- symmetry of the response matrix
  have hBs : (boundaryHam (angularTorus_ext N L o Q) fr X.2.2.2.1 X.2.2.2.2)ᵀ =
      boundaryHam (angularTorus_ext N L o Q) fr X.2.2.2.1 X.2.2.2.2 := by
    rw [← hbh, Matrix.transpose_add, angularTorus_ext_symm o hQs, Matrix.diagonal_transpose]
  have hAs : (angularTorus_adapt fr
      (boundaryHam (angularTorus_ext N L o Q) fr X.2.2.2.1 X.2.2.2.2))ᵀ =
      angularTorus_adapt fr (boundaryHam (angularTorus_ext N L o Q) fr X.2.2.2.1 X.2.2.2.2) := by
    simp only [angularTorus_adapt, Matrix.transpose_mul, Matrix.transpose_transpose, hBs,
      Matrix.mul_assoc]
  have hRs := angularTorus_respMat_symm
    (fun x => (slotCoord L (markedSample L fr v₀ E X)) (some (Sum.inl x))) E
    ((slotCoord L (markedSample L fr v₀ E X)) none + d) a (retCoupling L fr)
    (angularTorus_schurC_symm hAs)
  have hRi : ∀ j, (markedResp L fr v₀ E (angularTorus_ext N L o Q) d a X)⁻¹
      (Sum.inr (Sum.inr j)) (Sum.inl ()) =
      (markedResp L fr v₀ E (angularTorus_ext N L o Q) d a X)⁻¹
        (Sum.inl ()) (Sum.inr (Sum.inr j)) := fun j => by
    rw [hR]
    conv_lhs => rw [← hRs, ← Matrix.transpose_nonsing_inv]
    rfl
  have hsq : (Real.sqrt (a / shellResp L v₀ E ^ 2) : ℂ) * (Real.sqrt (shellResp L v₀ E ^ 2) : ℂ) =
      (Real.sqrt a : ℂ) := by
    rw [← Complex.ofReal_mul, ← Real.sqrt_mul (div_nonneg ha (by positivity)),
      div_mul_cancel₀ _ (by positivity)]
  have key := r3 (fun q => c * angularTorus_src N L o Q x q)
  rw [t3 x]
  simp only [markedAmp, markedSource, hRi]
  rw [← hR] at key
  have e1 : ∑ j, schurK (((layerBasis fr).map fun t : ℝ => (t : ℂ))ᵀ *
      boundaryHam (angularTorus_ext N L o Q) fr X.2.2.2.1 X.2.2.2.2 *
        (layerBasis fr).map fun t : ℝ => (t : ℂ))
        (((layerBasis fr).map fun t : ℝ => (t : ℂ))ᵀ *ᵥ fun q => c * angularTorus_src N L o Q x q)
        j * ((Real.sqrt (shellResp L v₀ E ^ 2) : ℂ) *
          (markedResp L fr v₀ E (angularTorus_ext N L o Q) d a X)⁻¹ (Sum.inl ())
            (Sum.inr (Sum.inr j))) =
      (Real.sqrt (shellResp L v₀ E ^ 2) : ℂ) * ∑ j,
        (markedResp L fr v₀ E (angularTorus_ext N L o Q) d a X)⁻¹ (Sum.inl ())
          (Sum.inr (Sum.inr j)) *
        schurK (angularTorus_adapt fr
          (boundaryHam (angularTorus_ext N L o Q) fr X.2.2.2.1 X.2.2.2.2))
          (((layerBasis fr).map fun t : ℝ => (t : ℂ))ᵀ *ᵥ
            fun q => c * angularTorus_src N L o Q x q) j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [angularTorus_adapt]
    ring
  rw [e1, ← key, ← mul_assoc, hsq, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  ring

end Marked

/-! ### Measurability -/

section Meas

variable {α ι : Type*} [MeasurableSpace α] [Fintype ι] [DecidableEq ι]

/-- The determinant of a matrix family with measurable entries is measurable. -/
private theorem angularTorus_meas_det {M : α → Matrix ι ι ℂ}
    (hM : ∀ i j, Measurable fun x => M x i j) : Measurable fun x => (M x).det := by
  simp_rw [Matrix.det_apply']
  exact Finset.measurable_sum _ fun σ _ =>
    (Finset.measurable_prod _ fun i _ => hM _ _).const_mul _

/-- The entries of the inverse of a matrix family with measurable entries are measurable. -/
private theorem angularTorus_meas_inv {M : α → Matrix ι ι ℂ}
    (hM : ∀ i j, Measurable fun x => M x i j) (i j : ι) : Measurable fun x => (M x)⁻¹ i j := by
  simp_rw [Matrix.inv_def, Matrix.smul_apply, Matrix.adjugate_apply, Ring.inverse_eq_inv',
    smul_eq_mul]
  refine (angularTorus_meas_det hM).inv.mul (angularTorus_meas_det fun k l => ?_)
  simp only [Matrix.updateRow_apply]
  by_cases h : k = j
  · simp only [h, ite_true]; exact measurable_const
  · simp only [h, ite_false]; exact hM _ _

/-- The entries of the inverse of a real matrix family with measurable entries are measurable. -/
private theorem angularTorus_meas_inv_real {M : α → Matrix ι ι ℝ}
    (hM : ∀ i j, Measurable fun x => M x i j) (i j : ι) : Measurable fun x => (M x)⁻¹ i j := by
  have hdet : ∀ {M : α → Matrix ι ι ℝ}, (∀ i j, Measurable fun x => M x i j) →
      Measurable fun x => (M x).det := fun hM => by
    simp_rw [Matrix.det_apply']
    exact Finset.measurable_sum _ fun σ _ =>
      (Finset.measurable_prod _ fun i _ => hM _ _).const_mul _
  simp_rw [Matrix.inv_def, Matrix.smul_apply, Matrix.adjugate_apply, Ring.inverse_eq_inv',
    smul_eq_mul]
  refine (hdet hM).inv.mul (hdet fun k l => ?_)
  simp only [Matrix.updateRow_apply]
  by_cases h : k = j
  · simp only [h, ite_true]; exact measurable_const
  · simp only [h, ite_false]; exact hM _ _

end Meas

/-- The mean update coefficient `closeMean ν β b` is measurable in the reflection `b`. -/
theorem angularTorus_closeMean_meas (ν : Measure ℝ) [SFinite ν] (β : ℝ) :
    Measurable fun b : ℂ => closeMean ν β b := by
  unfold closeMean
  refine Measurable.ite (measurableSet_eq_fun continuous_norm.measurable measurable_const)
    measurable_const ?_
  refine (MeasureTheory.StronglyMeasurable.integral_prod_right
    (f := fun (b : ℂ) (y : ℝ) => closeGamma b (closePhase β y)) ?_).measurable
  refine Measurable.stronglyMeasurable ?_
  simp only [Function.uncurry_def, closeGamma, closePhase]
  fun_prop

/-- The sampling map of the marked law is measurable. -/
theorem angularTorus_sample_meas (L : ℕ) (fr : LayerFrame) (v₀ : punctSet L → ℝ) (E : ℝ) :
    Measurable (markedSample L fr v₀ E) := by
  have hb : Measurable fun X : MarkedVar L => branchPot L v₀ X.1 X.2.1 := by
    refine Measurable.of_eval fun x => ?_
    simp only [branchPot]
    split_ifs <;> fun_prop
  have hc : Measurable fun v : punctSet L → ℝ => calRoot L v E := by
    have hm : ∀ x y : punctSet L, Measurable fun v : punctSet L → ℝ => cellMat L v E x y :=
      fun x y => by
        simp only [cellMat, Matrix.sub_apply, Matrix.add_apply, Matrix.diagonal_apply]
        split_ifs <;> fun_prop
    unfold calRoot
    refine measurable_const.add ?_
    simp only [dotProduct, Matrix.mulVec]
    exact Finset.measurable_sum _ fun x _ => measurable_const.mul
      (Finset.measurable_sum _ fun y _ => (angularTorus_meas_inv_real hm x y).mul measurable_const)
  refine Measurable.prodMk hb (Measurable.prodMk ((hc.comp hb).add (by fun_prop)) ?_)
  refine Measurable.of_eval fun q => ?_
  rcases q with i | ⟨c, k⟩ <;> simp only [cornerDiag, bumpDiag, Sum.elim_inl, Sum.elim_inr,
    Sum.isLeft_inl, Sum.isLeft_inr, ite_true] <;> fun_prop

/-- The cell coordinates of a sample are measurable in the sample. -/
theorem angularTorus_slotCoord_meas (L : ℕ) : Measurable (slotCoord L) := by
  refine Measurable.of_eval fun s => ?_
  rcases s with _ | x | q <;> simp only [slotCoord] <;> fun_prop

/-- The entries of the inverse torus matrix are measurable in the cell coordinates, the root
shift and the root strength. -/
theorem angularTorus_mat_inv_meas (N L : ℕ) [NeZero N] (o : Site N)
    (Q : Matrix (Site N) (Site N) ℂ) (i j : Site N) :
    Measurable fun p : (CellCoord L × ℝ) × ℝ =>
      (angularTorus_mat N L o Q p.1.1 p.1.2 p.2)⁻¹ i j := by
  refine angularTorus_meas_inv (fun x x' => ?_) i j
  simp only [angularTorus_mat, Matrix.add_apply, Matrix.sub_apply, Matrix.diagonal_apply,
    Matrix.smul_apply, smul_eq_mul, angularTorus_pot, rootShift]
  refine (measurable_const.add ?_).sub ?_
  · split_ifs
    · refine Complex.measurable_ofReal.comp (Finset.measurable_sum _ fun s _ => ?_)
      split_ifs
      · rcases s with _ | s
        · simp only [Function.update_self]; fun_prop
        · simp only [ne_eq, reduceCtorEq, not_false_eq_true, Function.update_of_ne]; fun_prop
      · exact measurable_const
    · exact measurable_const
  · split_ifs
    · fun_prop
    · exact measurable_const
    · exact measurable_const

/-! ### The missing block of the boundary matrix -/

section Boundary

/-- The boundary matrix is jointly continuous in the uniforms and the bumps. -/
private theorem angularTorus_ham_cont {m : ℕ} (T : Matrix (LayerIdx m) (LayerIdx m) ℂ)
    (fr : LayerFrame) :
    Continuous fun p : (LayerVar → ℝ) × (LayerIdx m → ℝ) => boundaryHam T fr p.1 p.2 := by
  unfold boundaryHam layerHam cornerHam
  refine (((continuous_const.add (Continuous.matrix_diagonal (continuous_pi fun q => ?_))).add
    ((Complex.continuous_ofReal.comp ((continuous_apply none).comp continuous_fst)).smul
      continuous_const)).add (Continuous.matrix_diagonal (continuous_pi fun q => ?_)))
  · refine Complex.continuous_ofReal.comp ?_
    rcases q with i | ⟨ν, a⟩
    · simp only [cornerDiag, Sum.elim_inl]
      exact continuous_const
    · simp only [cornerDiag, Sum.elim_inr]
      fun_prop
  · refine Complex.continuous_ofReal.comp ?_
    rcases q with i | ⟨ν, a⟩
    · simp only [bumpDiag, Sum.elim_inl]
      fun_prop
    · simp only [bumpDiag, Sum.elim_inr]
      fun_prop

/-- The bump law of positive half-width is a probability measure. -/
private theorem angularTorus_bumpLaw_prob {w : ℝ} (hw : 0 < w) :
    IsProbabilityMeasure (bumpLaw w) := by
  obtain ⟨h1, h2, -, -⟩ := bumpF_spec
  have hi : Integrable bumpF := Integrable.of_integral_ne_zero (by rw [h1]; exact one_ne_zero)
  have hi' : Integrable fun y : ℝ => bumpF (y / w) / w := (hi.comp_div hw.ne').div_const w
  refine ⟨?_⟩
  rw [bumpLaw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hi' (Filter.Eventually.of_forall fun y =>
      div_nonneg (h2 _) hw.le), integral_div, Measure.integral_comp_div, h1, smul_eq_mul,
    abs_of_pos hw, mul_one, div_self hw.ne', ENNReal.ofReal_one]

/-- The uniform law of positive half-width is a probability measure. -/
private theorem angularTorus_unifLaw_prob {h : ℝ} (hh : 0 < h) :
    IsProbabilityMeasure (unifLaw h) := by
  refine cond_isProbabilityMeasure_of_finite ?_ ?_ <;>
    rw [Real.volume_Icc] <;> simp [ENNReal.ofReal_eq_zero, hh]

/-- The product of the uniform laws is a constant multiple of the Lebesgue measure on a box. -/
private theorem angularTorus_unif_pi {h : ℝ} (hh : 0 < h) :
    ∃ κ : ℝ≥0∞, (Measure.pi fun _ : LayerVar => unifLaw h) =
      κ • volume.restrict (layerBox h) := by
  have := angularTorus_unifLaw_prob hh
  have hmeas : MeasurableSet (Set.Icc (-h) h) := measurableSet_Icc
  refine ⟨∏ _i : LayerVar, (volume (Set.Icc (-h) h))⁻¹, Measure.pi_eq fun s hs => ?_⟩
  rw [smul_apply, Measure.restrict_apply (MeasurableSet.univ_pi hs), layerBox,
    ← Set.pi_inter_distrib, volume_pi_pi, smul_eq_mul]
  simp only [unifLaw, cond_apply hmeas, Finset.prod_mul_distrib, Set.inter_comm (s _)]

/-- The missing block of the boundary matrix in the adapted basis is invertible for almost every
boundary draw, §38.1.2 [step:I2]. -/
private theorem angularTorus_ae_boundary {m : ℕ} {h : ℝ} (hh : 0 < h)
    (T : Matrix (LayerIdx m) (LayerIdx m) ℂ) (fr : LayerFrame) :
    ∀ᵐ p ∂boundaryLaw m h,
      IsUnit (angularTorus_adapt fr (boundaryHam T fr p.1 p.2)).toBlocks₂₂.det := by
  have hc : Continuous fun p : (LayerVar → ℝ) × (LayerIdx m → ℝ) =>
      (angularTorus_adapt fr (boundaryHam T fr p.1 p.2)).toBlocks₂₂ := by
    have hA : Continuous fun p : (LayerVar → ℝ) × (LayerIdx m → ℝ) =>
        angularTorus_adapt fr (boundaryHam T fr p.1 p.2) :=
      (continuous_const.matrix_mul (angularTorus_ham_cont T fr)).matrix_mul continuous_const
    exact continuous_pi fun i => continuous_pi fun j => hA.matrix_elem (Sum.inr i) (Sum.inr j)
  have hS : MeasurableSet {p : (LayerVar → ℝ) × (LayerIdx m → ℝ) |
      IsUnit (angularTorus_adapt fr (boundaryHam T fr p.1 p.2)).toBlocks₂₂.det} := by
    simp only [isUnit_iff_ne_zero]
    exact (isOpen_ne_fun hc.matrix_det continuous_const).measurableSet
  obtain ⟨κ, hκ⟩ := angularTorus_unif_pi hh
  have : IsProbabilityMeasure (Measure.pi fun _ : LayerVar => unifLaw h) := by
    have := angularTorus_unifLaw_prob hh
    infer_instance
  have : IsProbabilityMeasure (bumpLaw h) := angularTorus_bumpLaw_prob hh
  rw [ae_iff, boundaryLaw, ← Set.compl_ofPred, Measure.prod_apply_symm hS.compl]
  refine (lintegral_congr fun β => ?_).trans lintegral_zero
  have hz := ae_iff.1 (ae_layer_unit fr (T + Matrix.diagonal fun p => ((bumpDiag fr β p : ℝ) : ℂ)))
  have hsub : (fun ω : LayerVar → ℝ => (ω, β)) ⁻¹'
      {p : (LayerVar → ℝ) × (LayerIdx m → ℝ) |
        IsUnit (angularTorus_adapt fr (boundaryHam T fr p.1 p.2)).toBlocks₂₂.det}ᶜ ⊆
      {ω | ¬ (IsUnit (layerHam (T + Matrix.diagonal fun p => ((bumpDiag fr β p : ℝ) : ℂ))
            fr ω).det ∧
          IsUnit ((layerHam (T + Matrix.diagonal fun p => ((bumpDiag fr β p : ℝ) : ℂ))
            fr ω).submatrix Sum.inr Sum.inr).det ∧
          IsUnit (layerAdapted (T + Matrix.diagonal fun p => ((bumpDiag fr β p : ℝ) : ℂ))
            fr ω).toBlocks₂₂.det)} := by
    intro ω hω hall
    apply hω
    have h3 := hall.2.2
    have e : layerHam (T + Matrix.diagonal fun p => ((bumpDiag fr β p : ℝ) : ℂ)) fr ω =
        boundaryHam T fr ω β := by
      simp only [layerHam, cornerHam, boundaryHam]
      abel
    rw [layerAdapted, e] at h3
    exact h3
  rw [hκ, smul_apply, smul_eq_mul]
  refine mul_eq_zero_of_right κ (le_antisymm ?_ zero_le)
  exact (Measure.le_iff'.1 Measure.restrict_le_self _).trans (measure_mono_null hsub hz).le

/-- The missing block of the boundary matrix is invertible almost surely under the marked
variables and any displacement law. -/
private theorem angularTorus_ae_unit {L : ℕ} (hL : 0 < L) {D₁ D₂ Db ε : ℝ} (hε : 0 < ε)
    (T : Matrix (LayerIdx (80 * L - 12)) (LayerIdx (80 * L - 12)) ℂ) (fr : LayerFrame)
    (νd : Measure ℝ) :
    ∀ᵐ Y ∂(markedPrior L D₁ D₂ Db ε).prod νd,
      IsUnit (angularTorus_adapt fr (boundaryHam T fr Y.1.2.2.2.1 Y.1.2.2.2.2)).toBlocks₂₂.det := by
  have hLpos : (0 : ℝ) < L := by exact_mod_cast hL
  have hb := angularTorus_ae_boundary (m := 80 * L - 12) (Real.rpow_pos_of_pos hLpos (-Db)) T fr
  have := angularTorus_unifLaw_prob (Real.rpow_pos_of_pos hLpos (-D₁))
  have := angularTorus_unifLaw_prob (Real.rpow_pos_of_pos hLpos (-Db))
  have := angularTorus_bumpLaw_prob (Real.rpow_pos_of_pos hLpos (-Db))
  have := angularTorus_bumpLaw_prob one_pos
  have : ∀ x, IsProbabilityMeasure (bumpLaw (jitterWidth L ((L : ℝ) ^ (-D₂)) ε x)) := fun x => by
    refine angularTorus_bumpLaw_prob ?_
    have := Real.rpow_pos_of_pos hLpos (-D₂)
    unfold jitterWidth
    split_ifs <;> positivity
  have q1 := Measure.quasiMeasurePreserving_fst (μ := markedPrior L D₁ D₂ Db ε) (ν := νd)
  unfold markedPrior at q1 ⊢
  have q2 := Measure.quasiMeasurePreserving_snd (μ := unifLaw ((L : ℝ) ^ (-D₁)))
    (ν := (Measure.pi fun x => bumpLaw (jitterWidth L ((L : ℝ) ^ (-D₂)) ε x)).prod
      ((bumpLaw 1).prod (boundaryLaw (80 * L - 12) ((L : ℝ) ^ (-Db)))))
  have q3 := Measure.quasiMeasurePreserving_snd
    (μ := Measure.pi fun x => bumpLaw (jitterWidth L ((L : ℝ) ^ (-D₂)) ε x))
    (ν := (bumpLaw 1).prod (boundaryLaw (80 * L - 12) ((L : ℝ) ^ (-Db))))
  have q4 := Measure.quasiMeasurePreserving_snd (μ := bumpLaw 1)
    (ν := boundaryLaw (80 * L - 12) ((L : ℝ) ^ (-Db)))
  exact ((((q4.comp q3).comp q2).comp q1).ae hb)

end Boundary

/-- Summing per-site bounds `E[m t_v] ≤ K E[t_v]` over the sites gives
`E[m Σ_v c_v t_v] ≤ K E[Σ_v c_v t_v]`. -/
private theorem angularTorus_sum_le {α ι : Type*} [MeasurableSpace α] [Fintype ι] {P : Measure α}
    {m : α → ℝ} {t : ι → α → ℝ} {c : ι → ℝ} {K : ℝ} (hm : Measurable m) (hm0 : ∀ Y, 0 ≤ m Y)
    (ht : ∀ v, Measurable (t v)) (hc : ∀ v Y, 0 ≤ c v * t v Y)
    (hv : ∀ v, ∫⁻ Y, ENNReal.ofReal (m Y * (c v * t v Y)) ∂P ≤
      ENNReal.ofReal K * ∫⁻ Y, ENNReal.ofReal (c v * t v Y) ∂P) :
    ∫⁻ Y, ENNReal.ofReal (m Y * ∑ v, c v * t v Y) ∂P ≤
      ENNReal.ofReal K * ∫⁻ Y, ENNReal.ofReal (∑ v, c v * t v Y) ∂P := by
  calc ∫⁻ Y, ENNReal.ofReal (m Y * ∑ v, c v * t v Y) ∂P
      = ∫⁻ Y, ∑ v, ENNReal.ofReal (m Y * (c v * t v Y)) ∂P := by
        refine lintegral_congr fun Y => ?_
        rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg fun v _ =>
          mul_nonneg (hm0 Y) (hc v Y)]
    _ = ∑ v, ∫⁻ Y, ENNReal.ofReal (m Y * (c v * t v Y)) ∂P :=
        lintegral_finsetSum _ fun v _ => ENNReal.measurable_ofReal.comp
          (hm.mul (measurable_const.mul (ht v)))
    _ ≤ ∑ v, ENNReal.ofReal K * ∫⁻ Y, ENNReal.ofReal (c v * t v Y) ∂P :=
        Finset.sum_le_sum fun v _ => hv v
    _ = ENNReal.ofReal K * ∫⁻ Y, ∑ v, ENNReal.ofReal (c v * t v Y) ∂P := by
        rw [← Finset.mul_sum, lintegral_finsetSum (f := fun v Y => ENNReal.ofReal (c v * t v Y)) _
          fun v _ => ENNReal.measurable_ofReal.comp (measurable_const.mul (ht v))]
    _ = ENNReal.ofReal K * ∫⁻ Y, ENNReal.ofReal (∑ v, c v * t v Y) ∂P := by
        congr 1
        refine lintegral_congr fun Y => ?_
        rw [ENNReal.ofReal_sum_of_nonneg fun v _ => hc v Y]

/-- One outside site `v`: the angular estimate (38.27) [eq:AC10] for the source
`√(w_v) (-(Q_{BX} Q_{XX}⁻¹)_{·v})` is the bound for the term `w_v a |G_ov|²`. -/
private theorem angularTorus_site {N L : ℕ} [NeZero N] (hL : 1 ≤ L) (hN : 20 * L + 4 ≤ N)
    (o : Site N) {Q : Matrix (Site N) (Site N) ℂ} {E : ℝ}
    (hQ : ∀ x y, (x ∈ angularTorus_sites N L o ∨ y ∈ angularTorus_sites N L o) →
      Q x y = hopping N x y - if x = y then (E : ℂ) else 0) (hQs : Qᵀ = Q)
    (hX : IsUnit (Q.submatrix (Subtype.val : angularTorus_ExtSite N L o → Site N) Subtype.val).det)
    (fr : LayerFrame) {v₀ : punctSet L → ℝ} (hκ : 0 < shellResp L v₀ E) {a : ℝ} (ha : 0 < a)
    {P : Measure (MarkedVar L × ℝ)}
    (hae : ∀ᵐ Y ∂P, IsUnit (angularTorus_adapt fr (boundaryHam (angularTorus_ext N L o Q) fr
      Y.1.2.2.2.1 Y.1.2.2.2.2)).toBlocks₂₂.det)
    {χ : ℝ → ℝ} {Astar b q K : ℝ} {v : Site N} {wv : ℝ} (hw : 0 ≤ wv)
    (hv : v ∉ angularTorus_sites N L o)
    (h2 : ∫⁻ Y, ENNReal.ofReal ((‖closeMean (shiftLaw χ Astar b.toNNReal) b
                (1 + 2 * Complex.I * b * markedG L fr v₀ E (angularTorus_ext N L o Q) Y.2 a Y.1)‖ +
              Set.indicator {Y : MarkedVar L × ℝ |
                  ‖(shellResp L v₀ E ^ 2 : ℂ) *
                    markedG L fr v₀ E (angularTorus_ext N L o Q) Y.2 a Y.1‖ ≤ q}
                (fun _ => (1 : ℝ)) Y) *
              ‖markedAmp L fr v₀ E (angularTorus_ext N L o Q)
                (fun q => (Real.sqrt wv : ℂ) * angularTorus_src N L o Q ⟨v, hv⟩ q) Y.2 a Y.1‖ ^ 2)
              ∂P ≤
            ENNReal.ofReal K * ∫⁻ Y, ENNReal.ofReal (‖markedAmp L fr v₀ E
              (angularTorus_ext N L o Q)
                (fun q => (Real.sqrt wv : ℂ) * angularTorus_src N L o Q ⟨v, hv⟩ q) Y.2 a Y.1‖ ^ 2)
              ∂P) :
    ∫⁻ Y, ENNReal.ofReal ((‖closeMean (shiftLaw χ Astar b.toNNReal) b
        (1 + 2 * Complex.I * b * (angularTorus_mat N L o Q
          (slotCoord L (markedSample L fr v₀ E Y.1)) Y.2 a)⁻¹ o o)‖ +
        Set.indicator {Y : MarkedVar L × ℝ | ‖(shellResp L v₀ E ^ 2 : ℂ) *
          (angularTorus_mat N L o Q (slotCoord L (markedSample L fr v₀ E Y.1)) Y.2 a)⁻¹ o o‖
            ≤ q} (fun _ => (1 : ℝ)) Y) *
        (wv * a * ‖(angularTorus_mat N L o Q
          (slotCoord L (markedSample L fr v₀ E Y.1)) Y.2 a)⁻¹ o v‖ ^ 2)) ∂P ≤
      ENNReal.ofReal K * ∫⁻ Y, ENNReal.ofReal (wv * a * ‖(angularTorus_mat N L o Q
          (slotCoord L (markedSample L fr v₀ E Y.1)) Y.2 a)⁻¹ o v‖ ^ 2) ∂P := by
  have hpt : ∀ Y : MarkedVar L × ℝ, IsUnit (angularTorus_adapt fr (boundaryHam
      (angularTorus_ext N L o Q) fr Y.1.2.2.2.1 Y.1.2.2.2.2)).toBlocks₂₂.det →
      (angularTorus_mat N L o Q (slotCoord L (markedSample L fr v₀ E Y.1)) Y.2 a)⁻¹ o o =
        markedG L fr v₀ E (angularTorus_ext N L o Q) Y.2 a Y.1 ∧
      ‖markedAmp L fr v₀ E (angularTorus_ext N L o Q)
          (fun q => (Real.sqrt wv : ℂ) * angularTorus_src N L o Q ⟨v, hv⟩ q) Y.2 a Y.1‖ ^ 2 =
        wv * a * ‖(angularTorus_mat N L o Q
          (slotCoord L (markedSample L fr v₀ E Y.1)) Y.2 a)⁻¹ o v‖ ^ 2 := fun Y hY => by
    obtain ⟨e1, e2⟩ := angularTorus_marked hL hN o hQ hQs hX fr v₀ hκ Y.1 Y.2 a ha.le hY
    refine ⟨e1, ?_⟩
    rw [← e2 (Real.sqrt wv) ⟨v, hv⟩, norm_mul, norm_mul, Complex.norm_real,
      Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, mul_pow,
      Real.sq_sqrt ha.le, Real.sq_sqrt hw]
    ring
  refine (lintegral_congr_ae (hae.mono fun Y hY => ?_)).trans_le
    (h2.trans_eq (congrArg _ (lintegral_congr_ae (hae.mono fun Y hY => ?_))))
  · obtain ⟨e1, e2⟩ := hpt Y hY
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, e1, e2]
  · obtain ⟨-, e2⟩ := hpt Y hY
    simp only [e2]

/-- The entries of the inverse torus matrix at the marked variables are measurable. -/
private theorem angularTorus_marked_inv_meas {N L : ℕ} [NeZero N] (o : Site N)
    (Q : Matrix (Site N) (Site N) ℂ) (fr : LayerFrame) (v₀ : punctSet L → ℝ) (E a : ℝ)
    (i j : Site N) :
    Measurable fun Y : MarkedVar L × ℝ => (angularTorus_mat N L o Q
      (slotCoord L (markedSample L fr v₀ E Y.1)) Y.2 a)⁻¹ i j := by
  have h0 : Measurable fun Y : MarkedVar L × ℝ => markedSample L fr v₀ E Y.1 :=
    (angularTorus_sample_meas L fr v₀ E).comp measurable_fst
  have h1 : Measurable fun Y : MarkedVar L × ℝ => slotCoord L (markedSample L fr v₀ E Y.1) :=
    Measurable.comp (g := slotCoord L) (f := fun Y : MarkedVar L × ℝ => markedSample L fr v₀ E Y.1)
      (angularTorus_slotCoord_meas L) h0
  have h2 : Measurable fun Y : MarkedVar L × ℝ =>
      ((slotCoord L (markedSample L fr v₀ E Y.1), Y.2), a) :=
    (h1.prodMk measurable_snd).prodMk measurable_const
  exact Measurable.comp (g := fun p : (CellCoord L × ℝ) × ℝ =>
      (angularTorus_mat N L o Q p.1.1 p.1.2 p.2)⁻¹ i j)
    (f := fun Y : MarkedVar L × ℝ => ((slotCoord L (markedSample L fr v₀ E Y.1), Y.2), a))
    (angularTorus_mat_inv_meas N L o Q i j) h2

/-- The weight `|μ| + 1_{|κ g| ≤ q}` of (38.27) is measurable in a measurable resolvent entry. -/
private theorem angularTorus_weight_meas {α : Type*} [MeasurableSpace α] {g : α → ℂ}
    (hg : Measurable g) (χ : ℝ → ℝ) (Astar b q : ℝ) (κ : ℂ) :
    Measurable fun Y => ‖closeMean (shiftLaw χ Astar b.toNNReal) b (1 + 2 * Complex.I * b * g Y)‖ +
      Set.indicator {Y | ‖κ * g Y‖ ≤ q} (fun _ => (1 : ℝ)) Y := by
  have : SFinite (shiftLaw χ Astar b.toNNReal) := by
    dsimp only [shiftLaw]
    infer_instance
  have h1 : Measurable fun Y => 1 + 2 * Complex.I * b * g Y := measurable_const.add
    (measurable_const.mul hg)
  have h2 := angularTorus_closeMean_meas (shiftLaw χ Astar b.toNNReal) b
  exact (Measurable.comp (g := fun z : ℂ => closeMean (shiftLaw χ Astar b.toNNReal) b z)
    (f := fun Y => 1 + 2 * Complex.I * b * g Y) h2 h1).norm.add
    (Measurable.indicator measurable_const
      (measurableSet_le (measurable_const.mul hg).norm measurable_const))

/-! ### The integrands of the incident estimate -/

section Integrands

variable {N : ℕ} [NeZero N]

/-- The port transform `S(z)` at `j` of the scattering matrix of a sample with probes `γ`. -/
def angularTorus_scat (E : ℝ) (γ : Site N → ℝ) (j : Site N) (z : ℂ) (w : Sample N) :
    Matrix (Site N) (Site N) ℂ :=
  redheffer (scatMatrix (torusHam N w.1) (w.2 + γ) E 0) j z

/-- The summand `ω_o |μ_o| d_o(f)` of the incident estimate at the candidate `o` (§46.1.1). -/
def angularTorus_lhs (χ : ℝ → ℝ) (M τ : ℝ) (n : ℕ) (E : ℝ) (γ : Site N → ℝ) (j : Site N)
    (z : ℂ) (f : Site N → ℝ) (o : Site N) (w : Sample N) : ℝ :=
  max 0 (1 - markProb M * τ / w.2 o) *
    ‖aggCopyMean χ (shiftCut M) (markProb M) τ n (w.2 o) (angularTorus_scat E γ j z w o o)‖ *
    rowEnergy (angularTorus_scat E γ j z w) f o

/-- The samples with a good potential and nonnegative strengths. -/
def angularTorus_C (E : ℝ) : Set (Sample N) :=
  {w | angularTorus_Good E w.1 ∧ ∀ v, 0 ≤ w.2 v}

/-- The entries of the scattering argument of a sample are measurable. -/
private theorem angularTorus_scatArg_meas (E : ℝ) (γ : Site N → ℝ) (x y : Site N) :
    Measurable fun w : Sample N => scatArg (torusHam N w.1) (w.2 + γ) E 0 x y := by
  simp only [scatArg, torusHam, Matrix.sub_apply, Matrix.add_apply, Matrix.map_apply,
    Matrix.smul_apply, Matrix.one_apply, Matrix.diagonal_apply, smul_eq_mul, Pi.add_apply]
  split_ifs <;> fun_prop

/-- The entries of the port-transformed scattering matrix of a sample are measurable. -/
private theorem angularTorus_scat_meas (E : ℝ) (γ : Site N → ℝ) (j : Site N) (z : ℂ)
    (x y : Site N) : Measurable fun w : Sample N => angularTorus_scat E γ j z w x y := by
  have hS : ∀ u v, Measurable fun w : Sample N => scatMatrix (torusHam N w.1) (w.2 + γ) E 0 u v :=
    fun u v => by
      simp_rw [angularTorus_scat_apply]
      have hi := angularTorus_meas_inv (fun u v => angularTorus_scatArg_meas E γ u v) u v
      refine measurable_const.add (Measurable.mul ?_ hi)
      refine (measurable_const.mul ?_).mul ?_ <;>
        exact Complex.measurable_ofReal.comp ((by fun_prop :
          Measurable fun w : Sample N => (w.2 + γ) _).sqrt)
  simp only [angularTorus_scat, redheffer]
  split_ifs
  · exact ((hS j j).sub measurable_const).div (measurable_const.sub (measurable_const.mul (hS j j)))
  · exact (measurable_const.mul (hS j y)).div (measurable_const.sub (measurable_const.mul (hS j j)))
  · exact (measurable_const.mul (hS x j)).div (measurable_const.sub (measurable_const.mul (hS j j)))
  · exact (hS x y).add (((measurable_const.mul (hS x j)).mul (hS j y)).div
      (measurable_const.sub (measurable_const.mul (hS j j))))

/-- The row energy of the port transform is measurable in the sample. -/
private theorem angularTorus_row_meas (E : ℝ) (γ : Site N → ℝ) (j : Site N) (z : ℂ)
    (f : Site N → ℝ) (o : Site N) :
    Measurable fun w : Sample N => rowEnergy (angularTorus_scat E γ j z w) f o := by
  unfold rowEnergy
  exact Finset.measurable_sum _ fun v _ =>
    ((angularTorus_scat_meas E γ j z o v).norm.pow_const 2).mul measurable_const

/-- The summand of the incident estimate is measurable in the sample. -/
private theorem angularTorus_lhs_meas (χ : ℝ → ℝ) (M τ : ℝ) (n : ℕ) (E : ℝ) (γ : Site N → ℝ)
    (j : Site N) (z : ℂ) (f : Site N → ℝ) (o : Site N) :
    Measurable (angularTorus_lhs χ M τ n E γ j z f o) := by
  have : SFinite (copyLaw χ (shiftCut M) (markProb M) τ n 0) := by
    dsimp only [copyLaw, shiftLaw]
    infer_instance
  have hw : Measurable fun w : Sample N => w.2 o := (measurable_pi_apply o).comp measurable_snd
  have hm : Measurable fun w : Sample N =>
      aggCopyMean χ (shiftCut M) (markProb M) τ n (w.2 o) (angularTorus_scat E γ j z w o o) := by
    unfold aggCopyMean
    refine Measurable.comp (g := fun r : ℂ => closeMean (copyLaw χ (shiftCut M) (markProb M) τ n 0)
      (copyStrengths (markProb M) τ n 0) r) (angularTorus_closeMean_meas _ _) ?_
    exact measurable_const.add ((Complex.measurable_ofReal.comp (measurable_const.div hw)).mul
      ((angularTorus_scat_meas E γ j z o o).sub measurable_const))
  unfold angularTorus_lhs
  exact ((measurable_const.max (measurable_const.sub (measurable_const.div hw))).mul hm.norm).mul
    (angularTorus_row_meas E γ j z f o)

/-- The good samples form a measurable set. -/
private theorem angularTorus_C_meas (E : ℝ) : MeasurableSet (angularTorus_C (N := N) E) := by
  have h1 : MeasurableSet {w : Sample N | angularTorus_Good E w.1} := by
    unfold angularTorus_Good
    simp only [Set.ofPred_forall]
    refine MeasurableSet.iInter fun S => ?_
    simp only [isUnit_iff_ne_zero]
    refine (measurableSet_eq_fun ?_ measurable_const).compl
    simp_rw [Matrix.det_apply]
    refine Finset.measurable_sum _ fun σ _ => Measurable.const_smul ?_ _
    refine Finset.measurable_prod _ fun i _ => ?_
    simp only [Matrix.submatrix_apply, Matrix.sub_apply, torusHam, Matrix.add_apply,
      Matrix.diagonal_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs <;> fun_prop
  have h2 : MeasurableSet {w : Sample N | ∀ v, 0 ≤ w.2 v} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun v => measurableSet_le measurable_const
      ((measurable_pi_apply v).comp measurable_snd)
  exact h1.inter h2

end Integrands

/-! ### The summand at a marked candidate -/

section Point

variable {N : ℕ} [NeZero N]

/-- If the scattering argument with absorption `a ≥ 0` is singular, so is the exterior matrix
with the port coupling. -/
private theorem angularTorus_port_singular {V a : Site N → ℝ} (ha : ∀ x, 0 ≤ a x) {E : ℝ}
    (j : Site N) (z : ℂ) (h : ¬ IsUnit (scatArg (torusHam N V) a E 0).det) :
    ¬ IsUnit (angularTorus_portMat V a E j z).det := by
  rw [isUnit_iff_ne_zero, not_not] at h ⊢
  obtain ⟨v, hv, hAv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h
  have hsplit : scatArg (torusHam N V) a E 0 = (torusHam N V - E • 1).map (fun t : ℝ => (t : ℂ)) +
      Matrix.diagonal (fun x => -(Complex.I * a x)) := by
    have := angularTorus_portMat_split V a E j 0
    simp only [angularTorus_portMat, angularTorus_portCoupling, mul_zero, zero_div, neg_zero,
      ite_self, add_zero, Matrix.diagonal_zero] at this
    exact this
  have h1 : (star v ⬝ᵥ (scatArg (torusHam N V) a E 0 *ᵥ v)).im = 0 := by
    rw [hAv, dotProduct_zero, Complex.zero_im]
  rw [hsplit, Matrix.add_mulVec, dotProduct_add, Complex.add_im,
    angularTorus_realForm_im _ (angularTorus_shifted_symm V E), angularTorus_diag_form_im,
    zero_add] at h1
  have hle : ∀ x ∈ (Finset.univ : Finset (Site N)),
      (-(Complex.I * (a x : ℂ))).im * ‖v x‖ ^ 2 ≤ 0 := fun x _ => by
    simp only [Complex.neg_im, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im]
    nlinarith [ha x, sq_nonneg ‖v x‖]
  have hterm := (Finset.sum_eq_zero_iff_of_nonpos hle).1 h1
  have hav : ∀ x, (a x : ℂ) * v x = 0 := fun x => by
    have := hterm x (Finset.mem_univ x)
    simp only [Complex.neg_im, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, one_mul, zero_add] at this
    rcases mul_eq_zero.1 this with h | h
    · have : a x = 0 := by linarith
      rw [this, Complex.ofReal_zero, zero_mul]
    · have : v x = 0 := by simpa using h
      rw [this, mul_zero]
  refine Matrix.exists_mulVec_eq_zero_iff.1 ⟨v, hv, ?_⟩
  rw [angularTorus_portMat, Matrix.add_mulVec, hAv, zero_add]
  ext x
  rw [Matrix.mulVec_diagonal, Pi.zero_apply]
  split_ifs with hx
  · subst hx
    rw [angularTorus_portCoupling]
    linear_combination (-(2 * Complex.I * z / (1 - z))) * hav x
  · exact zero_mul _

/-- The row of the port transform of the identity at `o ≠ j` contributes no energy. -/
private theorem angularTorus_row_one {j o : Site N} (hoj : o ≠ j) (z : ℂ) (f : Site N → ℝ) :
    rowEnergy (redheffer (1 : Matrix (Site N) (Site N) ℂ) j z) f o = 0 := by
  unfold rowEnergy
  refine Finset.sum_eq_zero fun v _ => ?_
  by_cases hvo : v = o
  · subst hvo
    simp
  · have : redheffer (1 : Matrix (Site N) (Site N) ℂ) j z o v = 0 := by
      simp only [redheffer, hoj, ite_false, Matrix.one_apply, Ne.symm hvo]
      split_ifs <;> simp_all
    rw [this]
    simp

/-- The scattering matrix with a singular argument is the identity. -/
private theorem angularTorus_scat_singular {V a : Site N → ℝ} {E : ℝ}
    (h : ¬ IsUnit (scatArg (torusHam N V) a E 0).det) : scatMatrix (torusHam N V) a E 0 = 1 := by
  ext x y
  rw [angularTorus_scat_apply, Matrix.nonsing_inv_apply_not_isUnit _ h, Matrix.zero_apply,
    mul_zero, add_zero, Matrix.one_apply]


/-- The summand of the incident estimate at the marked candidate `o` with cell coordinates `y`,
relative strength `t ≥ 0` and used shift `d`, against the integrand of the per-candidate bridge:
`ω_o |μ_o| d_o ≤ (|μ| + r) Σ_v w_v a |G_ov|²` for every `r ≥ 0`, and
`Σ_v w_v a |G_ov|² ≤ d_o`, with `a = σ t`, `G` the inverse torus matrix of the exterior of `o`
and `w` the weights of `angularTorus_weight`. -/
private theorem angularTorus_point {χ : ℝ → ℝ} {M τ : ℝ} (hτ : 0 ≤ τ) {n : ℕ} {L P : ℕ}
    (hL : 1 ≤ L) (hPN : P ∣ N) (hLP : 20 * L + 3 < P) (c₀ : Site N)
    (w : (candSet N P c₀ → (Bool × CellCoord L) × (ℝ × ℝ)) × (Site N → ℝ))
    (o : candSet N P c₀) {E : ℝ} {γ : Site N → ℝ} (hγ0 : ∀ v, 0 ≤ γ v)
    (hγ : ∀ v ∈ angularTorus_sites N L o, γ v = 0) {j : Site N}
    (hj : j ∉ angularTorus_sites N L o) {z : ℂ} (hz : ‖z‖ < 1) (f : Site N → ℝ)
    (hext : ∀ v, 0 ≤ angularTorus_extStr c₀ (markProb M) w γ o v)
    (y : CellCoord L) {t : ℝ} (ht : 0 ≤ t) (d r : ℝ) (hr : 0 ≤ r) :
    ENNReal.ofReal (angularTorus_lhs χ M τ n E γ j z f o (exposedMap N L P c₀ (markProb M)
        (Function.update w.1 o ((true, y), (t, d)), w.2))) ≤
      ENNReal.ofReal ((‖closeMean (shiftLaw χ (shiftCut M)
          (copyStrengths (markProb M) τ n 0).toNNReal) (copyStrengths (markProb M) τ n 0)
          (1 + 2 * Complex.I * (copyStrengths (markProb M) τ n 0 : ℝ) *
            (angularTorus_mat N L o (angularTorus_portMat (angularTorus_extPot c₀ (markProb M) w o)
              (angularTorus_extStr c₀ (markProb M) w γ o) E j z) y d (markProb M * t))⁻¹ o o)‖ +
          r) *
        ∑ v, angularTorus_weight (angularTorus_extStr c₀ (markProb M) w γ o) j z f o v *
          (markProb M * t) *
          ‖(angularTorus_mat N L o (angularTorus_portMat (angularTorus_extPot c₀ (markProb M) w o)
              (angularTorus_extStr c₀ (markProb M) w γ o) E j z) y d (markProb M * t))⁻¹ o v‖ ^ 2)
      ∧
    ENNReal.ofReal (∑ v, angularTorus_weight (angularTorus_extStr c₀ (markProb M) w γ o) j z f o v *
          (markProb M * t) *
          ‖(angularTorus_mat N L o (angularTorus_portMat (angularTorus_extPot c₀ (markProb M) w o)
              (angularTorus_extStr c₀ (markProb M) w γ o) E j z) y d (markProb M * t))⁻¹ o v‖ ^ 2)
      ≤ ENNReal.ofReal (rowEnergy (angularTorus_scat E γ j z (exposedMap N L P c₀ (markProb M)
        (Function.update w.1 o ((true, y), (t, d)), w.2))) f o) := by
  have ho : (o : Site N) ∈ angularTorus_sites N L o := by
    have := angularTorus_slot_mem (N := N) (L := L) (o : Site N) none
    rwa [angularTorus_slot_none] at this
  have hoj : (o : Site N) ≠ j := fun h => hj (h ▸ ho)
  have hσ : 0 < markProb M := Real.exp_pos _
  have hstr := angularTorus_exposed_str (L := L) c₀ (markProb M)
    (Function.update w.1 o ((true, y), (t, d)), w.2) o
  simp only [Function.update_self, ite_true] at hstr
  have hoff : ∀ v, v ≠ (o : Site N) →
      (exposedMap N L P c₀ (markProb M) (Function.update w.1 o ((true, y), (t, d)), w.2)).2 v +
        γ v = angularTorus_extStr c₀ (markProb M) w γ o v := fun v hv => by
    rw [angularTorus_exposed_str_off c₀ _ w o _ hv]
    simp [angularTorus_extStr, hv]
  have ha' : ∀ v, 0 ≤ ((exposedMap N L P c₀ (markProb M)
      (Function.update w.1 o ((true, y), (t, d)), w.2)).2 + γ) v := fun v => by
    by_cases hv : v = (o : Site N)
    · subst hv
      simp only [Pi.add_apply, hstr]
      exact add_nonneg (mul_nonneg hσ.le ht) (hγ0 _)
    · rw [Pi.add_apply, hoff v hv]
      exact hext v
  have hao : ((exposedMap N L P c₀ (markProb M)
      (Function.update w.1 o ((true, y), (t, d)), w.2)).2 + γ) o = markProb M * t := by
    simp only [Pi.add_apply, hstr, hγ _ ho, add_zero]
  have hPM := angularTorus_exposed_mat hL hPN hLP c₀ (markProb M) w o y t d hγ E hj z
  have hW : ∀ v, angularTorus_weight ((exposedMap N L P c₀ (markProb M)
      (Function.update w.1 o ((true, y), (t, d)), w.2)).2 + γ) j z f o v =
      angularTorus_weight (angularTorus_extStr c₀ (markProb M) w γ o) j z f o v := fun v => by
    by_cases hv : v = (o : Site N)
    · subst hv
      simp [angularTorus_weight]
    · simp only [angularTorus_weight, Pi.add_apply]
      rw [hoff j (Ne.symm hoj), hoff v hv]
  have hlhs0 : 0 ≤ angularTorus_lhs χ M τ n E γ j z f o (exposedMap N L P c₀ (markProb M)
      (Function.update w.1 o ((true, y), (t, d)), w.2)) := by
    unfold angularTorus_lhs rowEnergy
    exact mul_nonneg (mul_nonneg (le_max_left _ _) (norm_nonneg _))
      (Finset.sum_nonneg fun v _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))
  by_cases hU : IsUnit (scatArg (torusHam N (exposedMap N L P c₀ (markProb M)
      (Function.update w.1 o ((true, y), (t, d)), w.2)).1) ((exposedMap N L P c₀ (markProb M)
      (Function.update w.1 o ((true, y), (t, d)), w.2)).2 + γ) E 0).det
  · obtain ⟨r1, r2⟩ := angularTorus_port_row ha' hU hoj hz f
    rw [hPM, hao] at r1 r2
    have hrow : rowEnergy (angularTorus_scat E γ j z (exposedMap N L P c₀ (markProb M)
        (Function.update w.1 o ((true, y), (t, d)), w.2))) f o =
        ∑ v, angularTorus_weight (angularTorus_extStr c₀ (markProb M) w γ o) j z f o v *
          (markProb M * t) *
          ‖(angularTorus_mat N L o (angularTorus_portMat (angularTorus_extPot c₀ (markProb M) w o)
              (angularTorus_extStr c₀ (markProb M) w γ o) E j z) y d (markProb M * t))⁻¹ o v‖ ^
            2 := by
      unfold rowEnergy angularTorus_scat
      exact Finset.sum_congr rfl fun v _ => by rw [r2 v, hW v]
    refine ⟨?_, by rw [hrow]⟩
    rw [← hrow]
    refine ENNReal.ofReal_le_ofReal ?_
    unfold angularTorus_lhs
    rw [hstr]
    simp only [angularTorus_scat]
    rw [r1]
    have hrow0 : 0 ≤ rowEnergy (redheffer (scatMatrix (torusHam N (exposedMap N L P c₀ (markProb M)
        (Function.update w.1 o ((true, y), (t, d)), w.2)).1) ((exposedMap N L P c₀ (markProb M)
        (Function.update w.1 o ((true, y), (t, d)), w.2)).2 + γ) E 0) j z) f o :=
      Finset.sum_nonneg fun v _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)
    have hω : max 0 (1 - markProb M * τ / (markProb M * t)) ≤ 1 := by
      refine max_le zero_le_one ?_
      have : 0 ≤ markProb M * τ / (markProb M * t) :=
        div_nonneg (mul_nonneg hσ.le hτ) (mul_nonneg hσ.le ht)
      linarith
    by_cases ht0 : t = 0
    · subst ht0
      simp only [mul_zero, div_zero, sub_zero, aggCopyMean, Complex.ofReal_zero, zero_mul,
        add_zero]
      rw [closeMean, ite_eq_left (by simp)]
      simp only [norm_zero, mul_zero, zero_mul]
      exact mul_nonneg (add_nonneg (norm_nonneg _) hr) hrow0
    · have hμ : aggCopyMean χ (shiftCut M) (markProb M) τ n (markProb M * t)
          (1 + 2 * Complex.I * ((markProb M * t : ℝ) : ℂ) *
            (angularTorus_mat N L o (angularTorus_portMat (angularTorus_extPot c₀ (markProb M) w o)
              (angularTorus_extStr c₀ (markProb M) w γ o) E j z) y d (markProb M * t))⁻¹ o o) =
          closeMean (shiftLaw χ (shiftCut M) (copyStrengths (markProb M) τ n 0).toNNReal)
            (copyStrengths (markProb M) τ n 0)
            (1 + 2 * Complex.I * (copyStrengths (markProb M) τ n 0 : ℝ) *
              (angularTorus_mat N L o (angularTorus_portMat
                (angularTorus_extPot c₀ (markProb M) w o)
                (angularTorus_extStr c₀ (markProb M) w γ o) E j z) y d
                (markProb M * t))⁻¹ o o) := by
        unfold aggCopyMean copyLaw
        congr 1
        have hσc : ((markProb M : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hσ.ne'
        have htc : ((t : ℝ) : ℂ) ≠ 0 := by exact_mod_cast ht0
        push_cast
        field_simp
        ring
      rw [hμ]
      calc max 0 (1 - markProb M * τ / (markProb M * t)) * ‖closeMean _ _ _‖ * _
          ≤ 1 * ‖closeMean (shiftLaw χ (shiftCut M) (copyStrengths (markProb M) τ n 0).toNNReal)
            (copyStrengths (markProb M) τ n 0)
            (1 + 2 * Complex.I * (copyStrengths (markProb M) τ n 0 : ℝ) *
              (angularTorus_mat N L o (angularTorus_portMat
                (angularTorus_extPot c₀ (markProb M) w o)
                (angularTorus_extStr c₀ (markProb M) w γ o) E j z) y d (markProb M * t))⁻¹ o o)‖ *
              rowEnergy (redheffer (scatMatrix (torusHam N (exposedMap N L P c₀ (markProb M)
              (Function.update w.1 o ((true, y), (t, d)), w.2)).1) ((exposedMap N L P c₀
              (markProb M) (Function.update w.1 o ((true, y), (t, d)), w.2)).2 + γ) E 0) j z) f o :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hω (norm_nonneg _)) hrow0
        _ ≤ _ := by
            rw [one_mul]
            exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hr) hrow0
  · have hS1 := angularTorus_scat_singular hU
    have hP := angularTorus_port_singular ha' j z hU
    rw [hPM] at hP
    have hG0 : ∀ v, (angularTorus_mat N L o (angularTorus_portMat
        (angularTorus_extPot c₀ (markProb M) w o) (angularTorus_extStr c₀ (markProb M) w γ o) E j z)
          y d (markProb M * t))⁻¹ o v = 0 := fun v => by
      rw [Matrix.nonsing_inv_apply_not_isUnit _ hP, Matrix.zero_apply]
    have hrow : rowEnergy (angularTorus_scat E γ j z (exposedMap N L P c₀ (markProb M)
        (Function.update w.1 o ((true, y), (t, d)), w.2))) f o = 0 := by
      unfold angularTorus_scat
      rw [hS1]
      exact angularTorus_row_one hoj z f
    have hl : angularTorus_lhs χ M τ n E γ j z f o (exposedMap N L P c₀ (markProb M)
        (Function.update w.1 o ((true, y), (t, d)), w.2)) = 0 := by
      unfold angularTorus_lhs
      rw [hrow, mul_zero]
    simp only [hG0, hl, norm_zero, ENNReal.ofReal_zero, zero_le, true_and]
    simp

/-- The bridge bound at one marked candidate transfers to the summands: from
`E[(|μ| + 1_{|κ G_oo| ≤ q}) Σ_v w_v a |G_ov|²] ≤ K E[Σ_v w_v a |G_ov|²]` over the marked variables
and the used shift, `E[1_C ω_o |μ_o| d_o] ≤ K E[d_o]` at relative strength `t ≥ 0`. -/
private theorem angularTorus_perA {χ : ℝ → ℝ} {M τ : ℝ} (hτ : 0 ≤ τ) {n : ℕ} {L P : ℕ}
    (hL : 1 ≤ L) (hPN : P ∣ N) (hLP : 20 * L + 3 < P) (c₀ : Site N)
    (w : (candSet N P c₀ → (Bool × CellCoord L) × (ℝ × ℝ)) × (Site N → ℝ))
    (o : candSet N P c₀) {E : ℝ} {γ : Site N → ℝ} (hγ0 : ∀ v, 0 ≤ γ v)
    (hγ : ∀ v ∈ angularTorus_sites N L o, γ v = 0) {j : Site N}
    (hj : j ∉ angularTorus_sites N L o) {z : ℂ} (hz : ‖z‖ < 1) (f : Site N → ℝ)
    (hext : ∀ v, 0 ≤ angularTorus_extStr c₀ (markProb M) w γ o v)
    (fr : LayerFrame) (v₀ : punctSet L → ℝ) (E₀ : ℝ) {t : ℝ} (ht : 0 ≤ t) (κ : ℂ) (q : ℝ)
    (μ : Measure (MarkedVar L × ℝ)) (K : ℝ≥0∞)
    (hbr : ∫⁻ Y, ENNReal.ofReal ((‖closeMean (shiftLaw χ (shiftCut M)
          (copyStrengths (markProb M) τ n 0).toNNReal) (copyStrengths (markProb M) τ n 0)
          (1 + 2 * Complex.I * (copyStrengths (markProb M) τ n 0 : ℝ) *
            (angularTorus_mat N L o (angularTorus_portMat (angularTorus_extPot c₀ (markProb M) w o)
              (angularTorus_extStr c₀ (markProb M) w γ o) E j z)
              (slotCoord L (markedSample L fr v₀ E₀ Y.1)) Y.2 (markProb M * t))⁻¹ o o)‖ +
          Set.indicator {Y : MarkedVar L × ℝ | ‖κ *
            (angularTorus_mat N L o (angularTorus_portMat (angularTorus_extPot c₀ (markProb M) w o)
              (angularTorus_extStr c₀ (markProb M) w γ o) E j z)
              (slotCoord L (markedSample L fr v₀ E₀ Y.1)) Y.2 (markProb M * t))⁻¹ o o‖ ≤ q}
            (fun _ => (1 : ℝ)) Y) *
        ∑ v, angularTorus_weight (angularTorus_extStr c₀ (markProb M) w γ o) j z f o v *
          (markProb M * t) *
          ‖(angularTorus_mat N L o (angularTorus_portMat (angularTorus_extPot c₀ (markProb M) w o)
              (angularTorus_extStr c₀ (markProb M) w γ o) E j z)
              (slotCoord L (markedSample L fr v₀ E₀ Y.1)) Y.2 (markProb M * t))⁻¹ o v‖ ^ 2) ∂μ ≤
      K * ∫⁻ Y, ENNReal.ofReal (∑ v, angularTorus_weight
          (angularTorus_extStr c₀ (markProb M) w γ o) j z f o v * (markProb M * t) *
          ‖(angularTorus_mat N L o (angularTorus_portMat (angularTorus_extPot c₀ (markProb M) w o)
              (angularTorus_extStr c₀ (markProb M) w γ o) E j z)
              (slotCoord L (markedSample L fr v₀ E₀ Y.1)) Y.2 (markProb M * t))⁻¹ o v‖ ^ 2) ∂μ) :
    ∫⁻ Y, Set.indicator (angularTorus_C E) (fun w' => ENNReal.ofReal
        (angularTorus_lhs χ M τ n E γ j z f o w')) (exposedMap N L P c₀ (markProb M)
          (Function.update w.1 o ((true, slotCoord L (markedSample L fr v₀ E₀ Y.1)), (t, Y.2)),
            w.2)) ∂μ ≤
      K * ∫⁻ Y, ENNReal.ofReal (rowEnergy (angularTorus_scat E γ j z (exposedMap N L P c₀
        (markProb M) (Function.update w.1 o ((true, slotCoord L (markedSample L fr v₀ E₀ Y.1)),
          (t, Y.2)), w.2))) f o) ∂μ := by
  refine le_trans (lintegral_mono fun Y => ?_) (hbr.trans (mul_le_mul_right
    (lintegral_mono fun Y => ?_) K))
  · refine (Set.indicator_le_self _ _ _).trans ?_
    exact (angularTorus_point hτ hL hPN hLP c₀ w o hγ0 hγ hj hz f hext
      (slotCoord L (markedSample L fr v₀ E₀ Y.1)) ht Y.2 _
      (Set.indicator_nonneg (fun _ _ => zero_le_one) _)).1
  · exact (angularTorus_point (χ := χ) (n := n) hτ hL hPN hLP c₀ w o hγ0 hγ hj hz f hext
      (slotCoord L (markedSample L fr v₀ E₀ Y.1)) ht Y.2 0 le_rfl).2
end Point


/-! ### The shift laws -/

section ShiftLaw

variable {χ : ℝ → ℝ}


/-- A shift cutoff of (37.3) takes values in `[0, 1]`. -/
private theorem angularTorus_chi_mem (hχ : IsShiftCutoff χ) (y : ℝ) : 0 ≤ χ y ∧ χ y ≤ 1 := by
  have hz : ∀ y, 1 < |y| → χ y = 0 := hχ.2.2.2.2
  have habs : χ |y| = χ y := by
    rcases le_or_gt 0 y with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_neg h, hχ.1]
  rw [← habs]
  have h0 : (0 : ℝ) ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.2 le_rfl
  have ha : |y| ∈ Set.Ici (0 : ℝ) := abs_nonneg y
  have h2 : |y| + 2 ∈ Set.Ici (0 : ℝ) := by simp only [Set.mem_Ici]; positivity
  constructor
  · have := hχ.2.2.1 ha h2 (by linarith)
    rw [hz _ (by rw [abs_of_nonneg (by simp only [Set.mem_Ici] at h2; exact h2)]; linarith
      [abs_nonneg y])] at this
    exact this
  · have := hχ.2.2.1 h0 ha (abs_nonneg y)
    rwa [hχ.2.2.2.1 0 (by norm_num)] at this

/-- The Cauchy law centred at `0` charges every interval `[-t, t]` with `t > 0`. -/
private theorem angularTorus_cauchy_Icc_ne {t : ℝ} (ht : 0 < t) (b : ℝ≥0) :
    cauchyMeasure 0 b (Set.Icc (-t) t) ≠ 0 := by
  rcases eq_or_ne b 0 with hb | hb
  · subst hb
    rw [cauchyMeasure_zero_scale, Measure.dirac_apply' _ measurableSet_Icc,
      Set.indicator_of_mem (show (0 : ℝ) ∈ Set.Icc (-t) t from ⟨by linarith, ht.le⟩)]
    simp
  · rw [cauchyMeasure_of_scale_ne_zero 0 hb, Ne, withDensity_apply_eq_zero'
      (measurable_cauchyPDF 0 b).aemeasurable]
    have : {x : ℝ | cauchyPDF 0 b x ≠ 0} ∩ Set.Icc (-t) t = Set.Icc (-t) t := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, and_iff_right_iff_imp]
      intro _
      rw [cauchyPDF_def, Ne, ENNReal.ofReal_eq_zero, not_le]
      exact cauchyPDF_pos 0 hb x
    rw [this, Real.volume_Icc]
    simp [ht]

/-- The law `ν_b` of (37.3) with cutoff `A > 0` is a probability measure. -/
private theorem angularTorus_shiftLaw_prob (hχ : IsShiftCutoff χ) {A : ℝ} (hA : 0 < A) (b : ℝ≥0) :
    IsProbabilityMeasure (shiftLaw χ A b) := by
  have hne : ((cauchyMeasure 0 b).withDensity fun y => ENNReal.ofReal (χ (y / A))) Set.univ ≠
      0 := by
    intro h0
    have h1 := measure_mono_null (Set.subset_univ (Set.Icc (-(A / 2)) (A / 2))) h0
    rw [withDensity_apply _ measurableSet_Icc,
      setLIntegral_congr_fun measurableSet_Icc (g := fun _ => 1) (fun y hy => by
        simp only
        rw [hχ.2.2.2.1 (y / A) (by
          rw [abs_div, abs_of_pos hA, div_le_iff₀ hA]
          have := abs_le.2 ⟨hy.1, hy.2⟩
          linarith), ENNReal.ofReal_one])] at h1
    simp only [lintegral_const, one_mul, Measure.restrict_apply MeasurableSet.univ,
      Set.univ_inter] at h1
    exact angularTorus_cauchy_Icc_ne (by linarith) b h1
  have hnt : ((cauchyMeasure 0 b).withDensity fun y => ENNReal.ofReal (χ (y / A))) Set.univ ≠
      ⊤ := by
    rw [withDensity_apply _ MeasurableSet.univ]
    refine ne_top_of_le_ne_top (b := ∫⁻ _ in Set.univ, 1 ∂(cauchyMeasure 0 b)) (by simp) ?_
    refine lintegral_mono fun y => ?_
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (angularTorus_chi_mem hχ _).2
  refine ⟨?_⟩
  unfold shiftLaw
  simp only [smul_apply, smul_eq_mul]
  exact ENNReal.inv_mul_cancel hne hnt

end ShiftLaw

section ShiftSum

variable {χ : ℝ → ℝ}

/-- The law of the used shift `d = Σ_{k ∈ A} y_k` of a clock status given the closed set `A`
of ordinary copies (§46.1). -/
def angularTorus_shiftSum (χ : ℝ → ℝ) (Astar σ τ : ℝ) (n : ℕ) (A : Finset (Fin n)) :
    Measure ℝ :=
  (stateLaw (fun k : Fin n => copyLaw χ Astar σ τ n k) A).map fun y => ∑ k, y k

/-- The shift law given `A` is the product of the laws `ν_k` with the open copies set to `0`. -/
private theorem angularTorus_stateLaw_eq (hχ : IsShiftCutoff χ) {Astar : ℝ} (hA : 0 < Astar)
    (σ τ : ℝ) (n : ℕ) (A : Finset (Fin n)) :
    stateLaw (fun k : Fin n => copyLaw χ Astar σ τ n k) A =
      (Measure.pi fun k : Fin n => copyLaw χ Astar σ τ n k).map
        (fun y k => if k ∈ A then y k else 0) := by
  have := fun k : Fin n => angularTorus_shiftLaw_prob hχ hA (copyStrengths σ τ n k).toNNReal
  have : ∀ k : Fin n, IsProbabilityMeasure (copyLaw χ Astar σ τ n k) := fun k => this k
  rw [Measure.pi_map_pi (f := fun (k : Fin n) (t : ℝ) => if k ∈ A then t else 0)
    (fun k => by split_ifs <;> fun_prop)]
  unfold stateLaw
  congr 1
  funext k
  by_cases hk : k ∈ A
  · simp only [hk, ite_true, Measure.map_id']
  · simp only [hk, ite_false, Measure.map_const, measure_univ, one_smul]

/-- The used shift given `A` is a probability law, and `Pr(|d| ≤ h) ≥ 1/2` once `C σ/h ≤ 1/2`
with `C` the constant of (38.26). -/
private theorem angularTorus_shiftSum_tail (hχ : IsShiftCutoff χ) :
    ∃ Cs : ℝ, 0 < Cs ∧ ∀ (Astar σ τ h : ℝ) (n : ℕ) (A : Finset (Fin n)), 0 < Astar → 0 ≤ σ →
      0 ≤ τ → τ ≤ 1 → σ ≤ Astar → 0 < h → Cs * (σ / h) ≤ 1 / 2 →
      IsProbabilityMeasure (angularTorus_shiftSum χ Astar σ τ n A) ∧
        1 / 2 ≤ (angularTorus_shiftSum χ Astar σ τ n A).real {d | |d| ≤ h} := by
  obtain ⟨Cs, hCs, H⟩ := shift_sum_tail hχ
  refine ⟨Cs, hCs, fun Astar σ τ h n A hA hσ hτ0 hτ1 hσA hh hsmall => ?_⟩
  have hprob := fun k : Fin n => angularTorus_shiftLaw_prob hχ hA (copyStrengths σ τ n k).toNNReal
  have : ∀ k : Fin n, IsProbabilityMeasure (copyLaw χ Astar σ τ n k) := fun k => hprob k
  have hsum : Measurable fun y : Fin n → ℝ => ∑ k ∈ A, y k :=
    Finset.measurable_sum _ fun k _ => measurable_pi_apply k
  have heq : angularTorus_shiftSum χ Astar σ τ n A =
      (Measure.pi fun k : Fin n => copyLaw χ Astar σ τ n k).map fun y => ∑ k ∈ A, y k := by
    unfold angularTorus_shiftSum
    rw [angularTorus_stateLaw_eq hχ hA, Measure.map_map
      (Finset.measurable_sum _ fun k _ => measurable_pi_apply k)
      (Measurable.of_eval fun k => by
        by_cases hk : k ∈ A
        · simp only [hk, ite_true]; exact measurable_pi_apply k
        · simp only [hk, ite_false]; exact measurable_const)]
    congr 1
    funext y
    simp only [Function.comp_apply]
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  rw [heq]
  have hP : IsProbabilityMeasure ((Measure.pi fun k : Fin n =>
      copyLaw χ Astar σ τ n k).map fun y => ∑ k ∈ A, y k) :=
    (Measure.isProbabilityMeasure_map_iff hsum.aemeasurable).2 inferInstance
  refine ⟨hP, ?_⟩
  have hb : (∑ k : Fin n, ((copyStrengths σ τ n k).toNNReal : ℝ)) ≤ σ := by
    have hk : ∀ k : Fin n, ((copyStrengths σ τ n k).toNNReal : ℝ) = σ * (1 - τ) / n := fun k => by
      rw [copyStrengths, ite_eq_left k.isLt, Real.coe_toNNReal _ (by
        have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        exact div_nonneg (mul_nonneg hσ (by linarith)) this)]
    simp only [hk, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn; simp [hσ]
    · have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      rw [mul_div_cancel₀ _ hn'.ne']
      nlinarith
  obtain ⟨h1, -⟩ := H n (fun k => (copyStrengths σ τ n k).toNNReal) σ Astar h hA hb hσA hh A
  have hset : MeasurableSet {d : ℝ | h < |d|} :=
    measurableSet_lt measurable_const continuous_abs.measurable
  have hc : {d : ℝ | |d| ≤ h} = {d : ℝ | h < |d|}ᶜ := by ext d; simp [not_lt]
  rw [hc, measureReal_compl hset, probReal_univ, map_measureReal_apply hsum hset]
  have h2 : (Measure.pi fun k : Fin n => shiftLaw χ Astar ((copyStrengths σ τ n k).toNNReal)).real
      {y | h < |∑ k ∈ A, y k|} ≤ Cs * (σ / h) :=
    h1.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hCs.le)
  have h3 : (fun y : Fin n → ℝ => ∑ k ∈ A, y k) ⁻¹' {d : ℝ | h < |d|} =
      {y | h < |∑ k ∈ A, y k|} := rfl
  rw [h3]
  unfold copyLaw
  linarith

end ShiftSum

/-! ### Conditioning on the exterior of a candidate -/

section Decomp

/-- Conditioning a product law on all coordinates but one: a bound for every value of the other
coordinates integrates to a bound for the product law. -/
private theorem angularTorus_cond_le {δ : Type*} [Fintype δ] [DecidableEq δ] {X : δ → Type*}
    [∀ i, MeasurableSpace (X i)] (μ : ∀ i, Measure (X i)) [∀ i, SigmaFinite (μ i)] (o : δ)
    {f g : (∀ i, X i) → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) {K : ℝ≥0∞} (hK : K ≠ ⊤)
    (h : ∀ x, ∫⁻ y, f (Function.update x o y) ∂μ o ≤
      K * ∫⁻ y, g (Function.update x o y) ∂μ o) :
    ∫⁻ x, f x ∂Measure.pi μ ≤ K * ∫⁻ x, g x ∂Measure.pi μ := by
  rw [← lintegral_const_mul' K _ hK]
  refine lintegral_le_of_lmarginal_le {o} hf (hg.const_mul K) fun x => ?_
  rw [lmarginal_singleton, lmarginal_singleton]
  simp only
  rw [lintegral_const_mul' K _ hK]
  exact h x

/-- A bound on the marked branch of a cell with status, for integrands vanishing on the unmarked
branch, is a bound for the whole cell law with status. -/
private theorem angularTorus_cellState_le {L : ℕ} (μ : Measure (Bool × CellCoord L))
    (st : Measure (ℝ × ℝ)) {F G : (Bool × CellCoord L) × (ℝ × ℝ) → ℝ≥0∞} {K : ℝ≥0∞}
    (hF : ∀ c, c.1.1 = false → F c = 0)
    (hT : ∫⁻ c, F c ∂(μ.restrict {p | p.1 = true}).prod st ≤
      K * ∫⁻ c, G c ∂(μ.restrict {p | p.1 = true}).prod st) :
    ∫⁻ c, F c ∂cellStateLaw μ st ≤ K * ∫⁻ c, G c ∂cellStateLaw μ st := by
  have hfalse : ∫⁻ c, F c ∂(μ.restrict {p | p.1 = false}).prod (Measure.dirac (0, 0)) = 0 := by
    refine (lintegral_congr_ae ?_).trans lintegral_zero
    have hm : MeasurableSet {p : Bool × CellCoord L | p.1 ≠ false} :=
      (measurableSet_eq_fun measurable_fst measurable_const).compl
    have h0 : (μ.restrict {p | p.1 = false}).prod (Measure.dirac ((0 : ℝ), (0 : ℝ)))
        ({p : Bool × CellCoord L | p.1 ≠ false} ×ˢ Set.univ) = 0 := by
      rw [Measure.prod_prod, Measure.restrict_apply hm]
      have : {p : Bool × CellCoord L | p.1 ≠ false} ∩ {p | p.1 = false} = ∅ := by
        ext p; simp
      rw [this, measure_empty, zero_mul]
    refine measure_mono_null (fun c hc => ?_) h0
    simp only [Set.mem_ofPred_eq, Set.mem_prod, Set.mem_univ, and_true]
    intro hcf
    exact hc (hF c hcf)
  rw [cellStateLaw, lintegral_add_measure, lintegral_add_measure, hfalse, add_zero, mul_add]
  exact le_add_right hT

/-- The subdensity `p f` of the marked branch is `p` times the marked law. -/
private theorem angularTorus_markedDens_eq {L : ℕ} (p : ℝ) (hp : 0 ≤ p) (D₁ D₂ Db : ℝ)
    (cc : CellChoice L) [IsFiniteMeasure (cellMarked L D₁ D₂ Db cc)]
    (hac : cellMarked L D₁ D₂ Db cc ≪ volume) :
    volume.withDensity (fun y => ENNReal.ofReal (p * markedDens L D₁ D₂ Db cc y)) =
      ENNReal.ofReal p • cellMarked L D₁ D₂ Db cc := by
  have hfin := Measure.rnDeriv_lt_top (cellMarked L D₁ D₂ Db cc) volume
  conv_rhs => rw [← Measure.withDensity_rnDeriv_eq _ _ hac]
  rw [← withDensity_smul _ (Measure.measurable_rnDeriv _ _)]
  refine withDensity_congr_ae ?_
  filter_upwards [hfin] with y hy
  simp only [markedDens, Pi.smul_apply, smul_eq_mul]
  rw [ENNReal.ofReal_mul hp, ENNReal.ofReal_toReal hy.ne]

/-- The product law of the marked variables is a probability law. -/
private theorem angularTorus_markedPrior_prob {L : ℕ} (hL : 0 < L) {D₁ D₂ Db ε : ℝ}
    (hε : 0 < ε) : IsProbabilityMeasure (markedPrior L D₁ D₂ Db ε) := by
  have hLpos : (0 : ℝ) < L := by exact_mod_cast hL
  have := angularTorus_unifLaw_prob (Real.rpow_pos_of_pos hLpos (-D₁))
  have := angularTorus_unifLaw_prob (Real.rpow_pos_of_pos hLpos (-Db))
  have := angularTorus_bumpLaw_prob (Real.rpow_pos_of_pos hLpos (-Db))
  have := angularTorus_bumpLaw_prob one_pos
  have : ∀ x, IsProbabilityMeasure (bumpLaw (jitterWidth L ((L : ℝ) ^ (-D₂)) ε x)) := fun x => by
    refine angularTorus_bumpLaw_prob ?_
    have := Real.rpow_pos_of_pos hLpos (-D₂)
    unfold jitterWidth
    split_ifs <;> positivity
  unfold markedPrior boundaryLaw
  infer_instance

/-- The marked law in cell coordinates is a probability law. -/
private theorem angularTorus_cellMarked_prob {L : ℕ} (hL : 0 < L) (D₁ D₂ Db : ℝ)
    (cc : CellChoice L) (hε : 0 < shellResp L cc.v₀ cc.E) :
    IsProbabilityMeasure (cellMarked L D₁ D₂ Db cc) := by
  have := angularTorus_markedPrior_prob (D₁ := D₁) (D₂ := D₂) (Db := Db) hL hε
  have h1 : IsProbabilityMeasure (markedLaw L cc.fr cc.v₀ cc.E D₁ D₂ Db) := by
    unfold markedLaw
    exact (Measure.isProbabilityMeasure_map_iff
      (angularTorus_sample_meas L cc.fr cc.v₀ cc.E).aemeasurable).2 this
  unfold cellMarked
  exact (Measure.isProbabilityMeasure_map_iff (angularTorus_slotCoord_meas L).aemeasurable).2 h1

/-- The cell law of Lemma 24 is a finite measure. -/
private theorem angularTorus_stdCell_fin {χ : ℝ → ℝ} {M D₁ D₂ Db : ℝ}
    (cc : CellChoice (cellSide M)) [IsFiniteMeasure (cellMarked (cellSide M) D₁ D₂ Db cc)]
    (hac : cellMarked (cellSide M) D₁ D₂ Db cc ≪ volume) :
    IsFiniteMeasure (stdCellLaw χ M D₁ D₂ Db cc) := by
  have hgi : Integrable (gaussDens (ι := CellSlot (cellSide M)) M) :=
    show Integrable _ (volume : Measure (CellSlot (cellSide M) → ℝ)) from
      Integrable.fintype_prod fun _ => integrable_gaussianPDFReal 0 _
  have hg : IsFiniteMeasure (volume.withDensity fun y : CellCoord (cellSide M) =>
      ENNReal.ofReal (gaussDens M y)) := isFiniteMeasure_withDensity_ofReal hgi.2
  have hle : volume.withDensity (fun y : CellCoord (cellSide M) => ENNReal.ofReal
      (gaussDens M y - markProb M * completedDens (cellSide M) χ M D₁ D₂ Db cc y)) ≤
      volume.withDensity fun y => ENNReal.ofReal (gaussDens M y) :=
    withDensity_mono (ae_of_all _ fun y => ENNReal.ofReal_le_ofReal (by
      have : 0 ≤ markProb M * completedDens (cellSide M) χ M D₁ D₂ Db cc y :=
        mul_nonneg (Real.exp_pos _).le ENNReal.toReal_nonneg
      linarith))
  have h2 := isFiniteMeasure_of_le _ hle
  have h1 : IsFiniteMeasure (volume.withDensity fun y : CellCoord (cellSide M) =>
      ENNReal.ofReal (markProb M * markedDens (cellSide M) D₁ D₂ Db cc y)) := by
    have e := angularTorus_markedDens_eq (L := cellSide M) (markProb M) (Real.exp_pos _).le
      D₁ D₂ Db cc hac
    erw [e]
    exact ⟨by rw [smul_apply, smul_eq_mul]
              exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩
  unfold stdCellLaw cellLaw
  infer_instance

/-- The marked branch of the cell law of Lemma 24 is `σ` times the marked law. -/
private theorem angularTorus_cellLaw_true {L : ℕ} (M p : ℝ) (hp : 0 ≤ p) (D₁ D₂ Db : ℝ)
    (cc : CellChoice L) [IsFiniteMeasure (cellMarked L D₁ D₂ Db cc)]
    (hac : cellMarked L D₁ D₂ Db cc ≪ volume) (fc : CellCoord L → ℝ) :
    (cellLaw M p (markedDens L D₁ D₂ Db cc) fc).restrict {q | q.1 = true} =
      (Measure.dirac true).prod (ENNReal.ofReal p • cellMarked L D₁ D₂ Db cc) := by
  have hT : MeasurableSet {q : Bool × CellCoord L | q.1 = true} :=
    measurableSet_eq_fun measurable_fst measurable_const
  rw [cellLaw, Measure.restrict_add, angularTorus_markedDens_eq p hp D₁ D₂ Db cc hac]
  have h1 : ((Measure.dirac true).prod (ENNReal.ofReal p • cellMarked L D₁ D₂ Db cc)).restrict
      {q : Bool × CellCoord L | q.1 = true} =
      (Measure.dirac true).prod (ENNReal.ofReal p • cellMarked L D₁ D₂ Db cc) := by
    refine Measure.restrict_eq_self_of_ae_mem ?_
    rw [ae_iff]
    have : {a : Bool × CellCoord L | ¬ a ∈ {q : Bool × CellCoord L | q.1 = true}} =
        {false} ×ˢ Set.univ := by
      ext a; rcases a with ⟨_ | _, y⟩ <;> simp
    rw [this, Measure.prod_prod, Measure.dirac_apply' _ (measurableSet_singleton _)]
    simp
  have h2 : ((Measure.dirac false).prod (volume.withDensity fun y =>
      ENNReal.ofReal (gaussDens M y - p * fc y))).restrict
      {q : Bool × CellCoord L | q.1 = true} = 0 := by
    rw [Measure.restrict_eq_zero]
    have : {q : Bool × CellCoord L | q.1 = true} = {true} ×ˢ Set.univ := by
      ext a; rcases a with ⟨_ | _, y⟩ <;> simp
    rw [this, Measure.prod_prod, Measure.dirac_apply' _ (measurableSet_singleton _)]
    simp
  rw [h1, h2, add_zero]

/-- Integrating over the marked branch: the point `true` times a law of cell coordinates, with
a status law. -/
private theorem angularTorus_lintegral_true {L : ℕ} (ν : Measure (CellCoord L)) [SFinite ν]
    (st : Measure (ℝ × ℝ)) [SFinite st] {h : (Bool × CellCoord L) × (ℝ × ℝ) → ℝ≥0∞}
    (hh : Measurable h) :
    ∫⁻ c, h c ∂((Measure.dirac true).prod ν).prod st = ∫⁻ y, ∫⁻ q, h ((true, y), q) ∂st ∂ν := by
  rw [lintegral_prod _ hh.aemeasurable, Measure.dirac_prod, lintegral_map
    (hh.lintegral_prod_right') measurable_prodMk_left]

/-- The clock status as a mixture over the closed sets `A` of copies. -/
private theorem angularTorus_lintegral_clock (χ : ℝ → ℝ) (Astar σ τ : ℝ) (n : ℕ) (s : ℝ)
    {h : ℝ × ℝ → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ q, h q ∂clockStatus χ Astar σ τ n s = ∑ A : Finset (Fin n),
      ENNReal.ofReal (clockWeight n s A) * ∫⁻ d, h (τ + (1 - τ) / n * ((n : ℝ) - A.card), d)
        ∂angularTorus_shiftSum χ Astar σ τ n A := by
  unfold clockStatus
  rw [lintegral_finsetSum_measure]
  refine Finset.sum_congr rfl fun A _ => ?_
  have hsum : Measurable fun y : Fin n → ℝ => ∑ k, y k :=
    Finset.measurable_sum _ fun k _ => measurable_pi_apply k
  have hg : Measurable fun y : Fin n → ℝ => (τ + (1 - τ) / n * ((n : ℝ) - A.card), ∑ k, y k) :=
    measurable_const.prodMk hsum
  rw [lintegral_smul_measure, smul_eq_mul, angularTorus_shiftSum, lintegral_map hh hg,
    lintegral_map (f := fun d => h (τ + (1 - τ) / n * ((n : ℝ) - A.card), d))
      (hh.comp measurable_prodMk_left) hsum]

/-- The completed status has relative strength `0` almost surely. -/
private theorem angularTorus_lintegral_complete (χ : ℝ → ℝ) (Astar σ τ : ℝ) (n : ℕ)
    {h : ℝ × ℝ → ℝ≥0∞} (hh : ∀ d, h (0, d) = 0) :
    ∫⁻ q, h q ∂completeStatus χ Astar σ τ n = 0 := by
  unfold completeStatus
  refine le_antisymm ((lintegral_map_le _ (Measurable.aemeasurable (measurable_const.prodMk
    (Finset.measurable_sum _ fun k _ => measurable_pi_apply k)))).trans ?_) zero_le
  simp [hh]

/-- Integrating against the marked law in cell coordinates. -/
private theorem angularTorus_lintegral_marked {L : ℕ} (D₁ D₂ Db : ℝ) (cc : CellChoice L)
    {Φ : CellCoord L → ℝ≥0∞} (hΦ : Measurable Φ) :
    ∫⁻ y, Φ y ∂cellMarked L D₁ D₂ Db cc = ∫⁻ X, Φ (slotCoord L (markedSample L cc.fr cc.v₀ cc.E X))
      ∂markedPrior L D₁ D₂ Db (shellResp L cc.v₀ cc.E) := by
  unfold cellMarked markedLaw
  rw [lintegral_map hΦ (angularTorus_slotCoord_meas L), lintegral_map
    (f := fun a => Φ (slotCoord L a)) (hΦ.comp (angularTorus_slotCoord_meas L))
    (angularTorus_sample_meas L cc.fr cc.v₀ cc.E)]

/-- Integrating against the marked law and a shift law, as one integral over the marked
variables and the shift. -/
private theorem angularTorus_marked_prod {L : ℕ} (D₁ D₂ Db : ℝ) (cc : CellChoice L)
    (ν : Measure ℝ) [SFinite ν] {H : CellCoord L → ℝ → ℝ≥0∞}
    (hH : Measurable (Function.uncurry H)) :
    ∫⁻ y, ∫⁻ d, H y d ∂ν ∂cellMarked L D₁ D₂ Db cc =
      ∫⁻ Y, H (slotCoord L (markedSample L cc.fr cc.v₀ cc.E Y.1)) Y.2
        ∂(markedPrior L D₁ D₂ Db (shellResp L cc.v₀ cc.E)).prod ν := by
  have hΦ : Measurable fun y => ∫⁻ d, H y d ∂ν := hH.lintegral_prod_right'
  have hm : Measurable fun Y : MarkedVar L × ℝ =>
      H (slotCoord L (markedSample L cc.fr cc.v₀ cc.E Y.1)) Y.2 :=
    hH.comp (((angularTorus_slotCoord_meas L).comp ((angularTorus_sample_meas L cc.fr cc.v₀
      cc.E).comp measurable_fst)).prodMk measurable_snd)
  rw [angularTorus_lintegral_marked D₁ D₂ Db cc hΦ, lintegral_prod _ hm.aemeasurable]

/-- The law of the used shift given `A` is a probability law. -/
private theorem angularTorus_shiftSum_prob {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) {Astar : ℝ}
    (hA : 0 < Astar) (σ τ : ℝ) (n : ℕ) (A : Finset (Fin n)) :
    IsProbabilityMeasure (angularTorus_shiftSum χ Astar σ τ n A) := by
  have h : ∀ k : Fin n, IsProbabilityMeasure
      (if k ∈ A then copyLaw χ Astar σ τ n k else Measure.dirac 0) := fun k => by
    split_ifs
    · exact angularTorus_shiftLaw_prob hχ hA _
    · infer_instance
  unfold angularTorus_shiftSum stateLaw
  exact (Measure.isProbabilityMeasure_map_iff
    (Finset.measurable_sum _ fun k _ => measurable_pi_apply k).aemeasurable).2 inferInstance

/-- Splitting an integral against the clock status over the closed sets `A`. -/
private theorem angularTorus_clock_split {L : ℕ} {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) {Astar : ℝ}
    (hAs : 0 < Astar) (σ τ : ℝ) (n : ℕ) (s : ℝ)
    (ν : Measure (CellCoord L)) {H : (Bool × CellCoord L) × (ℝ × ℝ) → ℝ≥0∞}
    (hH : Measurable H) :
    ∫⁻ y, ∫⁻ q, H ((true, y), q) ∂clockStatus χ Astar σ τ n s ∂ν =
      ∑ A : Finset (Fin n), ENNReal.ofReal (clockWeight n s A) *
        ∫⁻ y, ∫⁻ d, H ((true, y), (τ + (1 - τ) / n * ((n : ℝ) - A.card), d))
          ∂angularTorus_shiftSum χ Astar σ τ n A ∂ν := by
  have hH' : ∀ y : CellCoord L, Measurable fun q : ℝ × ℝ => H ((true, y), q) :=
    fun y => hH.comp measurable_prodMk_left
  rw [lintegral_congr fun y => angularTorus_lintegral_clock χ Astar σ τ n s (hH' y),
    lintegral_finsetSum]
  · exact Finset.sum_congr rfl fun A _ => lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  · intro A _
    have := angularTorus_shiftSum_prob hχ hAs σ τ n A
    have hm : Measurable fun p : CellCoord L × ℝ =>
        H ((true, p.1), (τ + (1 - τ) / n * ((n : ℝ) - A.card), p.2)) :=
      hH.comp ((measurable_const.prodMk measurable_fst).prodMk
        (measurable_const.prodMk measurable_snd))
    exact hm.lintegral_prod_right'.const_mul _

/-- The bound for one cell with status from the bound at every closed set `A` with an open
ordinary copy, for integrands vanishing at strength `0` and at relative strength `τ`. -/
private theorem angularTorus_status_bound {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) {M τ : ℝ}
    (hM : 0 < shiftCut M) {n L : ℕ} {D₁ D₂ Db : ℝ} (cc : CellChoice L)
    (μ : Measure (Bool × CellCoord L)) [SFinite (cellMarked L D₁ D₂ Db cc)]
    (hμ : μ.restrict {q | q.1 = true} =
      (Measure.dirac true).prod (ENNReal.ofReal (markProb M) • cellMarked L D₁ D₂ Db cc))
    (st : Measure (ℝ × ℝ)) [SFinite st]
    (hst : st = completeStatus χ (shiftCut M) (markProb M) τ n ∨
      ∃ s : ℝ, 0 ≤ s ∧ st = clockStatus χ (shiftCut M) (markProb M) τ n s)
    {F G : (Bool × CellCoord L) × (ℝ × ℝ) → ℝ≥0∞} (hF : Measurable F) (hG : Measurable G)
    (K : ℝ≥0∞) (hF0 : ∀ c, c.1.1 = false → F c = 0) (hFc : ∀ y d, F ((true, y), (0, d)) = 0)
    (hFτ : ∀ y d, F ((true, y), (τ, d)) = 0)
    (hA : ∀ A : Finset (Fin n), A.card < n →
      ∫⁻ Y, F ((true, slotCoord L (markedSample L cc.fr cc.v₀ cc.E Y.1)),
          (τ + (1 - τ) / n * ((n : ℝ) - A.card), Y.2))
        ∂(markedPrior L D₁ D₂ Db (shellResp L cc.v₀ cc.E)).prod
          (angularTorus_shiftSum χ (shiftCut M) (markProb M) τ n A) ≤
      K * ∫⁻ Y, G ((true, slotCoord L (markedSample L cc.fr cc.v₀ cc.E Y.1)),
          (τ + (1 - τ) / n * ((n : ℝ) - A.card), Y.2))
        ∂(markedPrior L D₁ D₂ Db (shellResp L cc.v₀ cc.E)).prod
          (angularTorus_shiftSum χ (shiftCut M) (markProb M) τ n A)) :
    ∫⁻ c, F c ∂cellStateLaw μ st ≤ K * ∫⁻ c, G c ∂cellStateLaw μ st := by
  refine angularTorus_cellState_le μ st hF0 ?_
  rw [hμ, angularTorus_lintegral_true _ _ hF, angularTorus_lintegral_true _ _ hG,
    lintegral_smul_measure, lintegral_smul_measure, smul_eq_mul, smul_eq_mul, mul_left_comm K]
  refine mul_le_mul_right ?_ _
  rcases hst with hc | ⟨s, -, hc⟩
  · have h0 : ∀ y, ∫⁻ q, F ((true, y), q) ∂st = 0 := fun y => by
      rw [hc]
      exact angularTorus_lintegral_complete χ _ _ _ _ (h := fun q => F ((true, y), q))
        fun d => hFc y d
    simp only [h0, lintegral_zero, zero_le]
  · subst hc
    rw [angularTorus_clock_split hχ hM _ _ _ _ _ hF, angularTorus_clock_split hχ hM _ _ _ _ _ hG,
      Finset.mul_sum]
    refine Finset.sum_le_sum fun A _ => ?_
    rw [mul_left_comm K]
    refine mul_le_mul_right ?_ _
    have hu : ∀ (H : (Bool × CellCoord L) × (ℝ × ℝ) → ℝ≥0∞), Measurable H → ∀ t : ℝ,
        Measurable (Function.uncurry fun (y : CellCoord L) (d : ℝ) => H ((true, y), (t, d))) :=
      fun H hH t => hH.comp ((measurable_const.prodMk measurable_fst).prodMk
        (measurable_const.prodMk measurable_snd))
    by_cases hAn : A.card = n
    · have ht : τ + (1 - τ) / n * ((n : ℝ) - A.card) = τ := by rw [hAn]; ring
      simp only [ht, hFτ, lintegral_zero, zero_le]
    · have hlt : A.card < n := lt_of_le_of_ne (by simpa using Finset.card_le_univ A) hAn
      have := angularTorus_shiftSum_prob hχ hM (markProb M) τ n A
      rw [angularTorus_marked_prod D₁ D₂ Db cc _ (hu F hF _),
        angularTorus_marked_prod D₁ D₂ Db cc _ (hu G hG _)]
      exact hA A hlt

end Decomp

/-! ### The per-candidate bridge -/

/-- The bridge at fixed parameters: the angular estimate (38.27) [eq:AC10] for every layer source,
at the marked variables with the exterior seen from the layer, gives the bound for the torus
resolvent summed over the outside sites with weights `w`. -/
private theorem angularTorus_bridge_at {N L : ℕ} [NeZero N] (hL : 1 ≤ L) (hN : 20 * L + 4 ≤ N)
    (o : Site N) {Q : Matrix (Site N) (Site N) ℂ} {E : ℝ}
    (hQ : ∀ x y, (x ∈ angularTorus_sites N L o ∨ y ∈ angularTorus_sites N L o) →
      Q x y = hopping N x y - if x = y then (E : ℂ) else 0) (hQs : Qᵀ = Q)
    (hX : IsUnit (Q.submatrix (Subtype.val : angularTorus_ExtSite N L o → Site N) Subtype.val).det)
    (fr : LayerFrame) {v₀ : punctSet L → ℝ} (hκ : 0 < shellResp L v₀ E) {a : ℝ} (ha : 0 < a)
    {D₁ D₂ Db : ℝ} (νd : Measure ℝ) {w : Site N → ℝ} (hw0 : ∀ v, 0 ≤ w v)
    (hws : ∀ v ∈ angularTorus_sites N L o, w v = 0) {χ : ℝ → ℝ} {Astar b q K : ℝ}
    (hrel : ∀ k : LayerIdx (80 * L - 12) → ℂ,
      ∫⁻ Y, ENNReal.ofReal ((‖closeMean (shiftLaw χ Astar b.toNNReal) b
                (1 + 2 * Complex.I * b * markedG L fr v₀ E (angularTorus_ext N L o Q) Y.2 a Y.1)‖ +
              Set.indicator {Y : MarkedVar L × ℝ |
                  ‖(shellResp L v₀ E ^ 2 : ℂ) *
                    markedG L fr v₀ E (angularTorus_ext N L o Q) Y.2 a Y.1‖ ≤ q}
                (fun _ => (1 : ℝ)) Y) *
              ‖markedAmp L fr v₀ E (angularTorus_ext N L o Q) k Y.2 a Y.1‖ ^ 2)
              ∂(markedPrior L D₁ D₂ Db (shellResp L v₀ E)).prod νd ≤
            ENNReal.ofReal K * ∫⁻ Y, ENNReal.ofReal (‖markedAmp L fr v₀ E
              (angularTorus_ext N L o Q) k Y.2 a Y.1‖ ^ 2)
              ∂(markedPrior L D₁ D₂ Db (shellResp L v₀ E)).prod νd) :
    ∫⁻ Y, ENNReal.ofReal ((‖closeMean (shiftLaw χ Astar b.toNNReal) b
          (1 + 2 * Complex.I * b * (angularTorus_mat N L o Q
            (slotCoord L (markedSample L fr v₀ E Y.1)) Y.2 a)⁻¹ o o)‖ +
        Set.indicator {Y : MarkedVar L × ℝ | ‖(shellResp L v₀ E ^ 2 : ℂ) *
          (angularTorus_mat N L o Q (slotCoord L (markedSample L fr v₀ E Y.1)) Y.2 a)⁻¹ o o‖
            ≤ q} (fun _ => (1 : ℝ)) Y) *
        ∑ v, w v * a * ‖(angularTorus_mat N L o Q
          (slotCoord L (markedSample L fr v₀ E Y.1)) Y.2 a)⁻¹ o v‖ ^ 2)
        ∂(markedPrior L D₁ D₂ Db (shellResp L v₀ E)).prod νd ≤
      ENNReal.ofReal K * ∫⁻ Y, ENNReal.ofReal (∑ v, w v * a * ‖(angularTorus_mat N L o Q
          (slotCoord L (markedSample L fr v₀ E Y.1)) Y.2 a)⁻¹ o v‖ ^ 2)
        ∂(markedPrior L D₁ D₂ Db (shellResp L v₀ E)).prod νd := by
  have hae := angularTorus_ae_unit (D₁ := D₁) (D₂ := D₂) (Db := Db) (by omega) hκ
    (angularTorus_ext N L o Q) fr νd
  have hGm := angularTorus_marked_inv_meas o Q fr v₀ E a
  refine angularTorus_sum_le (m := fun Y => ‖closeMean (shiftLaw χ Astar b.toNNReal) b
          (1 + 2 * Complex.I * b * (angularTorus_mat N L o Q
            (slotCoord L (markedSample L fr v₀ E Y.1)) Y.2 a)⁻¹ o o)‖ +
        Set.indicator {Y : MarkedVar L × ℝ | ‖(shellResp L v₀ E ^ 2 : ℂ) *
          (angularTorus_mat N L o Q (slotCoord L (markedSample L fr v₀ E Y.1)) Y.2 a)⁻¹ o o‖
            ≤ q} (fun _ => (1 : ℝ)) Y)
    (t := fun v Y => ‖(angularTorus_mat N L o Q
      (slotCoord L (markedSample L fr v₀ E Y.1)) Y.2 a)⁻¹ o v‖ ^ 2) (c := fun v => w v * a)
    (angularTorus_weight_meas (hGm o o) χ Astar b q _)
    (fun Y => add_nonneg (norm_nonneg _) (Set.indicator_nonneg (fun _ _ => zero_le_one) _))
    (fun v => (hGm o v).norm.pow_const 2)
    (fun v Y => mul_nonneg (mul_nonneg (hw0 v) ha.le) (sq_nonneg _)) (fun v => ?_)
  by_cases hvs : v ∈ angularTorus_sites N L o
  · simp [hws v hvs]
  exact angularTorus_site hL hN o hQ hQs hX fr hκ ha hae (hw0 v) hvs
    (hrel fun q => (Real.sqrt (w v) : ℂ) * angularTorus_src N L o Q ⟨v, hvs⟩ q)


/-- The per-candidate bridge for (38.27) [eq:AC10]: for an exterior `Q` on the torus that is
complex symmetric and passive, equals `Adj - E` on every entry touching the cell of `o` and its
layer, and is invertible on the outside sites, for nonnegative weights `w` vanishing on the cell
and its layer, the resolvent `G` of `Q + diag(y) - i a e_o e_oᵀ` at the marked cell variables
satisfies `E[(|μ| + 1_{κ_c |G_oo| ≤ q}) Σ_v w_v a |G_ov|²] ≤
C (κ_c/(A_* q) + L^C q e^{L^{.02}}) E[Σ_v w_v a |G_ov|²]`. -/
theorem angularTorus_bridge {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) (κw C₀ D₁ Db C₀' C₁ Cd : ℝ)
    (L₁ : ℕ) (hκ : 0 < κw) (hC₀ : 0 ≤ C₀) (hD₁ : C₀ + 5 < D₁) (hDb : 4 ≤ Db)
    (h₁ : 5 * Db + 3 ≤ C₀') (h₂ : 2 * C₀ + D₁ + 4 ≤ C₀') (hCd : 0 ≤ Cd)
    (hpath : ShellPathHyp (1 / 100) C₀' (κw / 4) 6 C₁ L₁) :
    ∃ c₀ C D₂₀ : ℝ, 0 < c₀ ∧ ∀ D₂ : ℝ, D₂₀ ≤ D₂ → ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L →
      ∀ fr : LayerFrame, ∀ (v₀ : punctSet L → ℝ) (E a₀ : ℝ), CellData L C₀ κw v₀ E a₀ →
      ∀ (N : ℕ) [NeZero N], 20 * L + 4 ≤ N → ∀ (o : Site N) (Q : Matrix (Site N) (Site N) ℂ),
      Qᵀ = Q → IsPassive Q →
      (∀ x y, (x ∈ angularTorus_sites N L o ∨ y ∈ angularTorus_sites N L o) →
        Q x y = hopping N x y - if x = y then (E : ℂ) else 0) →
      IsUnit (Q.submatrix (Subtype.val : angularTorus_ExtSite N L o → Site N) Subtype.val).det →
      ∀ w : Site N → ℝ, (∀ v, 0 ≤ w v) → (∀ v ∈ angularTorus_sites N L o, w v = 0) →
      ∀ (a b Astar q : ℝ), 0 < b → b ≤ a → a ≤ shellResp L v₀ E ^ 2 → 0 < Astar →
        b / Astar ≤ c₀ → 0 < q → q ≤ 1 →
      ∀ νd : Measure ℝ, IsProbabilityMeasure νd →
        1 / 2 ≤ νd.real {d | |d| ≤ Cd * shellResp L v₀ E ^ 2} →
        ∫⁻ Y, ENNReal.ofReal ((‖closeMean (shiftLaw χ Astar b.toNNReal) b
              (1 + 2 * Complex.I * b * (angularTorus_mat N L o Q
                (slotCoord L (markedSample L fr v₀ E Y.1)) Y.2 a)⁻¹ o o)‖ +
            Set.indicator {Y : MarkedVar L × ℝ | ‖(shellResp L v₀ E ^ 2 : ℂ) *
              (angularTorus_mat N L o Q (slotCoord L (markedSample L fr v₀ E Y.1)) Y.2 a)⁻¹ o o‖
                ≤ q} (fun _ => (1 : ℝ)) Y) *
            ∑ v, w v * a * ‖(angularTorus_mat N L o Q
              (slotCoord L (markedSample L fr v₀ E Y.1)) Y.2 a)⁻¹ o v‖ ^ 2)
          ∂(markedPrior L D₁ D₂ Db (shellResp L v₀ E)).prod νd ≤
        ENNReal.ofReal (C * (shellResp L v₀ E ^ 2 / (Astar * q) +
            (L : ℝ) ^ C * q * Real.exp ((L : ℝ) ^ (1 / 50 : ℝ)))) *
          ∫⁻ Y, ENNReal.ofReal (∑ v, w v * a * ‖(angularTorus_mat N L o Q
              (slotCoord L (markedSample L fr v₀ E Y.1)) Y.2 a)⁻¹ o v‖ ^ 2)
            ∂(markedPrior L D₁ D₂ Db (shellResp L v₀ E)).prod νd := by
  obtain ⟨c₀, C, D₂₀, hc₀, hrel⟩ := angular_relative hχ κw C₀ D₁ Db C₀' C₁ Cd L₁ hκ hC₀ hD₁ hDb
    h₁ h₂ hCd hpath
  refine ⟨c₀, C, D₂₀, hc₀, fun D₂ hD₂ => ?_⟩
  obtain ⟨L₀, hL₀⟩ := hrel D₂ hD₂
  refine ⟨max L₀ 1, fun L hL fr v₀ E a₀ hcd N _ hN o Q hQs hQp hQ hX w hw0 hws a b Astar q hb hba
    haκ hA hbA hq hq1 νd hνd hhalf => ?_⟩
  have hL1 : 1 ≤ L := (le_max_right _ _).trans hL
  obtain ⟨hTs, hTp⟩ := angularTorus_ext_spec hL1 hN o hQs hQp hX
  have ha : 0 < a := lt_of_lt_of_le hb hba
  have hκ0 : 0 < shellResp L v₀ E ^ 2 := lt_of_lt_of_le ha haκ
  have hε0 : 0 < shellResp L v₀ E := lt_of_le_of_ne (Real.sqrt_nonneg _) fun h => by
    rw [← h] at hκ0
    simp at hκ0
  have hae := angularTorus_ae_unit (D₁ := D₁) (D₂ := D₂) (Db := Db) (by omega) hε0
    (angularTorus_ext N L o Q) fr νd
  exact angularTorus_bridge_at hL1 hN o hQ hQs hX fr hε0 ha νd hw0 hws fun k =>
    (hL₀ L ((le_max_left _ _).trans hL) fr v₀ E a₀ hcd (angularTorus_ext N L o Q) hTs hTp
      k a b Astar q hb hba haκ hA hbA hq hq1 νd hνd hhalf).2

/-! ### One candidate given its exterior -/

section CellBound

variable {N : ℕ} [NeZero N]

/-- The summand of (38.27) [eq:AC10] vanishes at a candidate of strength `0`. -/
private theorem angularTorus_lhs_zero {χ : ℝ → ℝ} {M τ : ℝ} {n : ℕ} {E : ℝ} {γ : Site N → ℝ}
    {j : Site N} {z : ℂ} {f : Site N → ℝ} {o : Site N} {w : Sample N} (h : w.2 o = 0) :
    angularTorus_lhs χ M τ n E γ j z f o w = 0 := by
  unfold angularTorus_lhs aggCopyMean
  simp only [h, div_zero, Complex.ofReal_zero, zero_mul, add_zero]
  rw [closeMean, ite_eq_left (by simp)]
  simp

/-- The summand of (38.27) [eq:AC10] vanishes at a candidate whose ordinary copies are all
closed: strength `στ` gives the copy fraction `ω_o = 0`. -/
private theorem angularTorus_lhs_closed {χ : ℝ → ℝ} {M τ : ℝ} {n : ℕ} {E : ℝ}
    {γ : Site N → ℝ} {j : Site N} {z : ℂ} {f : Site N → ℝ} {o : Site N} {w : Sample N}
    (hτ : markProb M * τ ≠ 0) (h : w.2 o = markProb M * τ) :
    angularTorus_lhs χ M τ n E γ j z f o w = 0 := by
  unfold angularTorus_lhs
  rw [h, div_self hτ, sub_self, max_self, zero_mul, zero_mul]

/-- The strengths of an exposed sample are nonnegative when all relative strengths are. -/
private theorem angularTorus_str_nonneg {L P : ℕ} (c₀ : Site N) {σ : ℝ} (hσ : 0 ≤ σ)
    (w : (candSet N P c₀ → (Bool × CellCoord L) × (ℝ × ℝ)) × (Site N → ℝ))
    (h : ∀ c, 0 ≤ (w.1 c).2.1) (v : Site N) : 0 ≤ (exposedMap N L P c₀ σ w).2 v := by
  by_cases hv : v ∈ candSet N P c₀
  · have e := angularTorus_exposed_str c₀ σ w ⟨v, hv⟩
    simp only at e
    rw [e]
    split_ifs
    · exact mul_nonneg hσ (h _)
    · exact le_rfl
  · unfold exposedMap
    simp only [dite_eq_right hv, le_refl]

/-- The bound of (38.27) [eq:AC10] at one candidate `o` given the cells of the other
candidates and the streets: the cell of `o` is drawn from a cell law whose marked branch is `σ`
times the marked law, with a completed or clock status; the bound `K` is the bridge bound for
the ordinary copies at every closed set `A` (§46.1.1 [step:KC2]). -/
private theorem angularTorus_cell_bound {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) {M τ : ℝ}
    (hM : 0 < shiftCut M) {n L P : ℕ} {D₁ D₂ Db : ℝ} (cc : CellChoice L) (hL : 1 ≤ L)
    (hPN : P ∣ N) (hLP : 20 * L + 3 < P) (hτ0 : 0 < τ)
    (hτ1 : τ ≤ 1) (μ : Measure (Bool × CellCoord L)) [SFinite (cellMarked L D₁ D₂ Db cc)]
    (hμ : μ.restrict {q | q.1 = true} =
      (Measure.dirac true).prod (ENNReal.ofReal (markProb M) • cellMarked L D₁ D₂ Db cc))
    (c₀ : Site N) (o : candSet N P c₀) (st : Measure (ℝ × ℝ)) [SFinite st]
    (hst : st = completeStatus χ (shiftCut M) (markProb M) τ n ∨
      ∃ s : ℝ, 0 ≤ s ∧ st = clockStatus χ (shiftCut M) (markProb M) τ n s)
    {γ : Site N → ℝ} (hγ0 : ∀ v, 0 ≤ γ v) (hγ : ∀ v ∈ angularTorus_sites N L o, γ v = 0)
    {j : Site N} (hj : j ∉ angularTorus_sites N L o) {z : ℂ} (hz : ‖z‖ < 1) (f : Site N → ℝ)
    (K : ℝ≥0∞)
    (hbr : ∀ Q : Matrix (Site N) (Site N) ℂ, Qᵀ = Q → IsPassive Q →
      (∀ x y, (x ∈ angularTorus_sites N L o ∨ y ∈ angularTorus_sites N L o) →
        Q x y = hopping N x y - if x = y then (cc.E : ℂ) else 0) →
      IsUnit (Q.submatrix (Subtype.val : angularTorus_ExtSite N L o → Site N) Subtype.val).det →
      ∀ wt : Site N → ℝ, (∀ v, 0 ≤ wt v) → (∀ v ∈ angularTorus_sites N L o, wt v = 0) →
      ∀ t : ℝ, 0 ≤ t → t ≤ 1 → copyStrengths (markProb M) τ n 0 ≤ markProb M * t →
      ∀ A : Finset (Fin n),
        ∫⁻ Y, ENNReal.ofReal ((‖closeMean (shiftLaw χ (shiftCut M)
              (copyStrengths (markProb M) τ n 0).toNNReal) (copyStrengths (markProb M) τ n 0)
              (1 + 2 * Complex.I * (copyStrengths (markProb M) τ n 0 : ℝ) *
                (angularTorus_mat N L o Q (slotCoord L (markedSample L cc.fr cc.v₀ cc.E Y.1))
                  Y.2 (markProb M * t))⁻¹ o o)‖ +
            Set.indicator {Y : MarkedVar L × ℝ | ‖(shellResp L cc.v₀ cc.E ^ 2 : ℂ) *
              (angularTorus_mat N L o Q (slotCoord L (markedSample L cc.fr cc.v₀ cc.E Y.1))
                Y.2 (markProb M * t))⁻¹ o o‖ ≤ shellResp L cc.v₀ cc.E}
              (fun _ => (1 : ℝ)) Y) *
            ∑ v, wt v * (markProb M * t) * ‖(angularTorus_mat N L o Q
              (slotCoord L (markedSample L cc.fr cc.v₀ cc.E Y.1)) Y.2 (markProb M * t))⁻¹ o v‖ ^ 2)
          ∂(markedPrior L D₁ D₂ Db (shellResp L cc.v₀ cc.E)).prod
            (angularTorus_shiftSum χ (shiftCut M) (markProb M) τ n A) ≤
        K * ∫⁻ Y, ENNReal.ofReal (∑ v, wt v * (markProb M * t) * ‖(angularTorus_mat N L o Q
              (slotCoord L (markedSample L cc.fr cc.v₀ cc.E Y.1)) Y.2 (markProb M * t))⁻¹ o v‖ ^ 2)
          ∂(markedPrior L D₁ D₂ Db (shellResp L cc.v₀ cc.E)).prod
            (angularTorus_shiftSum χ (shiftCut M) (markProb M) τ n A))
    (x : candSet N P c₀ → (Bool × CellCoord L) × (ℝ × ℝ)) (g : Site N → ℝ) :
    ∫⁻ c, Set.indicator (angularTorus_C cc.E)
        (fun w' => ENNReal.ofReal (angularTorus_lhs χ M τ n cc.E γ j z f o w'))
        (exposedMap N L P c₀ (markProb M) (Function.update x o c, g)) ∂cellStateLaw μ st ≤
      K * ∫⁻ c, ENNReal.ofReal (rowEnergy (angularTorus_scat cc.E γ j z
        (exposedMap N L P c₀ (markProb M) (Function.update x o c, g))) f o)
        ∂cellStateLaw μ st := by
  have hσ : 0 < markProb M := Real.exp_pos _
  have hupd : Measurable fun c : (Bool × CellCoord L) × (ℝ × ℝ) =>
      exposedMap N L P c₀ (markProb M) (Function.update x o c, g) :=
    (exposedMap_measurable N L P c₀ _).comp ((measurable_update x).prodMk measurable_const)
  have hFm : Measurable fun c : (Bool × CellCoord L) × (ℝ × ℝ) =>
      Set.indicator (angularTorus_C cc.E)
        (fun w' => ENNReal.ofReal (angularTorus_lhs χ M τ n cc.E γ j z f o w'))
        (exposedMap N L P c₀ (markProb M) (Function.update x o c, g)) :=
    ((angularTorus_lhs_meas χ M τ n cc.E γ j z f o).ennreal_ofReal.indicator
      (angularTorus_C_meas cc.E)).comp hupd
  have hGm : Measurable fun c : (Bool × CellCoord L) × (ℝ × ℝ) =>
      ENNReal.ofReal (rowEnergy (angularTorus_scat cc.E γ j z
        (exposedMap N L P c₀ (markProb M) (Function.update x o c, g))) f o) :=
    (angularTorus_row_meas cc.E γ j z f o).ennreal_ofReal.comp hupd
  by_cases hex : ∃ c, exposedMap N L P c₀ (markProb M) (Function.update x o c, g) ∈
      angularTorus_C cc.E
  swap
  · have h0 : ∀ c, Set.indicator (angularTorus_C cc.E)
        (fun w' => ENNReal.ofReal (angularTorus_lhs χ M τ n cc.E γ j z f o w'))
        (exposedMap N L P c₀ (markProb M) (Function.update x o c, g)) = 0 :=
      fun c => Set.indicator_of_notMem (not_exists.1 hex c) _
    simp only [h0, lintegral_zero, zero_le]
  obtain ⟨cs, hcs⟩ := hex
  have hext : ∀ v, 0 ≤ angularTorus_extStr c₀ (markProb M) (x, g) γ o v := by
    intro v
    unfold angularTorus_extStr
    split_ifs with h
    · exact le_rfl
    · have e : (exposedMap N L P c₀ (markProb M) (Function.update x o cs, g)).2 v =
          (exposedMap N L P c₀ (markProb M) (x, g)).2 v :=
        angularTorus_exposed_str_off c₀ _ (x, g) o cs h
      exact add_nonneg (e ▸ hcs.2 v) (hγ0 v)
  have hX : IsUnit ((angularTorus_portMat (angularTorus_extPot c₀ (markProb M) (x, g) o)
      (angularTorus_extStr c₀ (markProb M) (x, g) γ o) cc.E j z).submatrix
        (Subtype.val : angularTorus_ExtSite N L o → Site N) Subtype.val).det := by
    refine angularTorus_good_port hcs.1 (fun v => v ∉ angularTorus_sites N L o)
      (fun v hv => ?_) hext j hz
    have hv' : v ∉ angularTorus_sites N L o := hv
    unfold angularTorus_extPot
    simp only [hv', ite_false]
    exact (angularTorus_exposed_off c₀ _ (x, g) o cs hv').symm
  have hwt0 : ∀ v, 0 ≤ angularTorus_weight (angularTorus_extStr c₀ (markProb M) (x, g) γ o)
      j z f o v := by
    intro v
    unfold angularTorus_weight
    refine mul_nonneg (mul_nonneg (by norm_num) ?_) (sq_nonneg _)
    split_ifs
    · exact div_nonneg (mul_nonneg (hext j) (by nlinarith [norm_nonneg z])) (sq_nonneg _)
    · exact hext v
  have hwts : ∀ v ∈ angularTorus_sites N L o, angularTorus_weight
      (angularTorus_extStr c₀ (markProb M) (x, g) γ o) j z f o v = 0 := by
    intro v hv
    have hvj : v ≠ j := fun h => hj (h ▸ hv)
    have hstr : angularTorus_extStr c₀ (markProb M) (x, g) γ o v = 0 := by
      unfold angularTorus_extStr
      split_ifs with hvo
      · rfl
      · rw [hγ v hv, add_zero]
        have hnc := angularTorus_sites_not_cand hL hPN hLP o.2 hv hvo
        unfold exposedMap
        simp only [dite_eq_right hnc]
    unfold angularTorus_weight
    simp only [hvj, ite_false, hstr, mul_zero, zero_mul]
  have hQs := angularTorus_portMat_transpose (angularTorus_extPot c₀ (markProb M) (x, g) o)
    (angularTorus_extStr c₀ (markProb M) (x, g) γ o) cc.E j z
  have hQp := angularTorus_portMat_passive (V := angularTorus_extPot c₀ (markProb M) (x, g) o)
    hext cc.E j hz
  have hQ := angularTorus_exposed_hQ hL hPN hLP c₀ (markProb M) (x, g) o.2 hγ cc.E hj z
  have hb := hbr _ hQs hQp hQ hX _ hwt0 hwts
  refine angularTorus_status_bound hχ hM cc μ hμ st hst hFm hGm K (fun c hc => ?_)
    (fun y d => ?_) (fun y d => ?_) (fun A hA => ?_)
  · have h0 : (exposedMap N L P c₀ (markProb M) (Function.update x o c, g)).2 o = 0 := by
      rw [angularTorus_exposed_str]
      simp [hc]
    exact Set.indicator_apply_eq_zero.2 fun _ => by
      simp only [angularTorus_lhs_zero h0, ENNReal.ofReal_zero]
  · have h0 : (exposedMap N L P c₀ (markProb M)
        (Function.update x o ((true, y), (0, d)), g)).2 o = 0 := by
      rw [angularTorus_exposed_str]
      simp
    exact Set.indicator_apply_eq_zero.2 fun _ => by
      simp only [angularTorus_lhs_zero h0, ENNReal.ofReal_zero]
  · have h0 : (exposedMap N L P c₀ (markProb M)
        (Function.update x o ((true, y), (τ, d)), g)).2 o = markProb M * τ := by
      rw [angularTorus_exposed_str]
      simp
    exact Set.indicator_apply_eq_zero.2 fun _ => by
      simp only [angularTorus_lhs_closed (mul_pos hσ hτ0).ne' h0, ENNReal.ofReal_zero]
  · have h0n : 0 < n := lt_of_le_of_lt (Nat.zero_le _) hA
    have hn0 : (0 : ℝ) < n := by exact_mod_cast h0n
    have hc1 : (A.card : ℝ) + 1 ≤ n := by exact_mod_cast hA
    have hc0 : (0 : ℝ) ≤ A.card := Nat.cast_nonneg _
    have hq : 0 ≤ (1 - τ) / n := div_nonneg (by linarith) hn0.le
    have hm1 : (1 - τ) / n * 1 ≤ (1 - τ) / n * ((n : ℝ) - A.card) :=
      mul_le_mul_of_nonneg_left (by linarith) hq
    have ht0 : 0 ≤ τ + (1 - τ) / n * ((n : ℝ) - A.card) := by linarith
    have ht1 : τ + (1 - τ) / n * ((n : ℝ) - A.card) ≤ 1 := by
      have h2 : (1 - τ) / n * ((n : ℝ) - A.card) ≤ (1 - τ) / n * n :=
        mul_le_mul_of_nonneg_left (by linarith) hq
      rw [div_mul_cancel₀ _ hn0.ne'] at h2
      linarith
    have hbt : copyStrengths (markProb M) τ n 0 ≤
        markProb M * (τ + (1 - τ) / n * ((n : ℝ) - A.card)) := by
      simp only [copyStrengths, h0n, ite_true]
      calc markProb M * (1 - τ) / n = markProb M * ((1 - τ) / n * 1) := by ring
        _ ≤ markProb M * (τ + (1 - τ) / n * ((n : ℝ) - A.card)) :=
          mul_le_mul_of_nonneg_left (by linarith) hσ.le
    exact angularTorus_perA hτ0.le hL hPN hLP c₀ (x, g) o hγ0 hγ hj hz f hext cc.fr cc.v₀ cc.E
      ht0 _ _ _ K (hb _ ht0 ht1 hbt A)

/-- The bound of (38.27) [eq:AC10] at one candidate `o`, integrated over the exposed law:
`E[ω_o |μ_o| d_o] ≤ K E[d_o]`, given that the exposed samples have invertible restricted
Hamiltonians and nonnegative strengths almost surely (§46.1.1 [step:KC2]). -/
private theorem angularTorus_cand_bound {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) {M τ : ℝ}
    (hM : 0 < shiftCut M) {n : ℕ} {D₁ D₂ Db : ℝ} (cc : CellChoice (cellSide M))
    (hL : 1 ≤ cellSide M) (hPN : candPeriod M ∣ N) (hLP : 20 * cellSide M + 3 < candPeriod M)
    (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) [IsFiniteMeasure (cellMarked (cellSide M) D₁ D₂ Db cc)]
    (hac : cellMarked (cellSide M) D₁ D₂ Db cc ≪ volume) (c₀ : Site N)
    (st : Site N → Measure (ℝ × ℝ)) (hstf : ∀ z, IsProbabilityMeasure (st z))
    (hst : ∀ z, st z = completeStatus χ (shiftCut M) (markProb M) τ n ∨
      ∃ s : ℝ, 0 ≤ s ∧ st z = clockStatus χ (shiftCut M) (markProb M) τ n s)
    (hCae : ∀ᵐ w ∂stdExposed χ M D₁ D₂ Db cc N c₀ st, w ∈ angularTorus_C cc.E)
    (o : candSet N (candPeriod M) c₀)
    {γ : Site N → ℝ} (hγ0 : ∀ v, 0 ≤ γ v)
    (hγ : ∀ v ∈ angularTorus_sites N (cellSide M) o, γ v = 0)
    {j : Site N} (hj : j ∉ angularTorus_sites N (cellSide M) o) {z : ℂ} (hz : ‖z‖ < 1)
    (f : Site N → ℝ) (K : ℝ≥0∞) (hK : K ≠ ⊤)
    (hbr : ∀ Q : Matrix (Site N) (Site N) ℂ, Qᵀ = Q → IsPassive Q →
      (∀ x y, (x ∈ angularTorus_sites N (cellSide M) o ∨ y ∈ angularTorus_sites N (cellSide M) o) →
        Q x y = hopping N x y - if x = y then (cc.E : ℂ) else 0) →
      IsUnit (Q.submatrix (Subtype.val : angularTorus_ExtSite N (cellSide M) o → Site N)
        Subtype.val).det →
      ∀ wt : Site N → ℝ, (∀ v, 0 ≤ wt v) → (∀ v ∈ angularTorus_sites N (cellSide M) o, wt v = 0) →
      ∀ t : ℝ, 0 ≤ t → t ≤ 1 → copyStrengths (markProb M) τ n 0 ≤ markProb M * t →
      ∀ A : Finset (Fin n),
        ∫⁻ Y, ENNReal.ofReal ((‖closeMean (shiftLaw χ (shiftCut M)
              (copyStrengths (markProb M) τ n 0).toNNReal) (copyStrengths (markProb M) τ n 0)
              (1 + 2 * Complex.I * (copyStrengths (markProb M) τ n 0 : ℝ) *
                (angularTorus_mat N (cellSide M) o Q
                  (slotCoord (cellSide M) (markedSample (cellSide M) cc.fr cc.v₀ cc.E Y.1))
                  Y.2 (markProb M * t))⁻¹ o o)‖ +
            Set.indicator {Y : MarkedVar (cellSide M) × ℝ |
              ‖(shellResp (cellSide M) cc.v₀ cc.E ^ 2 : ℂ) *
              (angularTorus_mat N (cellSide M) o Q
                (slotCoord (cellSide M) (markedSample (cellSide M) cc.fr cc.v₀ cc.E Y.1))
                Y.2 (markProb M * t))⁻¹ o o‖ ≤ shellResp (cellSide M) cc.v₀ cc.E}
              (fun _ => (1 : ℝ)) Y) *
            ∑ v, wt v * (markProb M * t) * ‖(angularTorus_mat N (cellSide M) o Q
              (slotCoord (cellSide M) (markedSample (cellSide M) cc.fr cc.v₀ cc.E Y.1)) Y.2
                (markProb M * t))⁻¹ o v‖ ^ 2)
          ∂(markedPrior (cellSide M) D₁ D₂ Db (shellResp (cellSide M) cc.v₀ cc.E)).prod
            (angularTorus_shiftSum χ (shiftCut M) (markProb M) τ n A) ≤
        K * ∫⁻ Y, ENNReal.ofReal (∑ v, wt v * (markProb M * t) *
              ‖(angularTorus_mat N (cellSide M) o Q
              (slotCoord (cellSide M) (markedSample (cellSide M) cc.fr cc.v₀ cc.E Y.1)) Y.2
                (markProb M * t))⁻¹ o v‖ ^ 2)
          ∂(markedPrior (cellSide M) D₁ D₂ Db (shellResp (cellSide M) cc.v₀ cc.E)).prod
            (angularTorus_shiftSum χ (shiftCut M) (markProb M) τ n A))
 :
    ∫⁻ w, ENNReal.ofReal (angularTorus_lhs χ M τ n cc.E γ j z f o w)
        ∂stdExposed χ M D₁ D₂ Db cc N c₀ st ≤
      K * ∫⁻ w, ENNReal.ofReal (rowEnergy (angularTorus_scat cc.E γ j z w) f o)
        ∂stdExposed χ M D₁ D₂ Db cc N c₀ st := by
  have hσ : 0 < markProb M := Real.exp_pos _
  have := angularTorus_stdCell_fin (χ := χ) cc hac
  have : ∀ c, IsFiniteMeasure (st c) := fun c => inferInstance
  have : ∀ c : candSet N (candPeriod M) c₀,
      IsFiniteMeasure (cellStateLaw (stdCellLaw χ M D₁ D₂ Db cc) (st c)) := fun c => by
    unfold cellStateLaw
    infer_instance
  have hμ : (stdCellLaw χ M D₁ D₂ Db cc).restrict {q | q.1 = true} =
      (Measure.dirac true).prod
        (ENNReal.ofReal (markProb M) • cellMarked (cellSide M) D₁ D₂ Db cc) :=
    angularTorus_cellLaw_true M (markProb M) hσ.le D₁ D₂ Db cc hac _
  have hE := exposedMap_measurable N (cellSide M) (candPeriod M) c₀ (markProb M)
  have hFm : Measurable (Set.indicator (angularTorus_C cc.E)
      (fun w' => ENNReal.ofReal (angularTorus_lhs χ M τ n cc.E γ j z f o w'))) :=
    (angularTorus_lhs_meas χ M τ n cc.E γ j z f o).ennreal_ofReal.indicator
      (angularTorus_C_meas cc.E)
  have hGm : Measurable fun w : Sample N =>
      ENNReal.ofReal (rowEnergy (angularTorus_scat cc.E γ j z w) f o) :=
    (angularTorus_row_meas cc.E γ j z f o).ennreal_ofReal
  have hstd : stdExposed χ M D₁ D₂ Db cc N c₀ st =
      ((Measure.pi fun c : candSet N (candPeriod M) c₀ =>
        cellStateLaw (stdCellLaw χ M D₁ D₂ Db cc) (st c)).prod
        (Measure.pi fun _ : Site N => gaussianReal 0 (Real.toNNReal M⁻¹))).map
        (exposedMap N (cellSide M) (candPeriod M) c₀ (markProb M)) := rfl
  calc ∫⁻ w, ENNReal.ofReal (angularTorus_lhs χ M τ n cc.E γ j z f o w)
        ∂stdExposed χ M D₁ D₂ Db cc N c₀ st
      = ∫⁻ w, Set.indicator (angularTorus_C cc.E)
          (fun w' => ENNReal.ofReal (angularTorus_lhs χ M τ n cc.E γ j z f o w')) w
        ∂stdExposed χ M D₁ D₂ Db cc N c₀ st :=
        lintegral_congr_ae (hCae.mono fun w hw => (Set.indicator_of_mem hw
          (fun w' => ENNReal.ofReal (angularTorus_lhs χ M τ n cc.E γ j z f o w'))).symm)
    _ = ∫⁻ g, ∫⁻ x, Set.indicator (angularTorus_C cc.E)
          (fun w' => ENNReal.ofReal (angularTorus_lhs χ M τ n cc.E γ j z f o w'))
          (exposedMap N (cellSide M) (candPeriod M) c₀ (markProb M) (x, g))
        ∂(Measure.pi fun c : candSet N (candPeriod M) c₀ =>
          cellStateLaw (stdCellLaw χ M D₁ D₂ Db cc) (st c))
        ∂(Measure.pi fun _ : Site N => gaussianReal 0 (Real.toNNReal M⁻¹)) := by
        rw [hstd, lintegral_map hFm hE]
        exact lintegral_prod_symm' _ (hFm.comp hE)
    _ ≤ ∫⁻ g, K * ∫⁻ x, ENNReal.ofReal (rowEnergy (angularTorus_scat cc.E γ j z
          (exposedMap N (cellSide M) (candPeriod M) c₀ (markProb M) (x, g))) f o)
        ∂(Measure.pi fun c : candSet N (candPeriod M) c₀ =>
          cellStateLaw (stdCellLaw χ M D₁ D₂ Db cc) (st c))
        ∂(Measure.pi fun _ : Site N => gaussianReal 0 (Real.toNNReal M⁻¹)) :=
        lintegral_mono fun g => angularTorus_cond_le _ o
          ((hFm.comp hE).comp measurable_prodMk_right) ((hGm.comp hE).comp measurable_prodMk_right)
          hK fun x => angularTorus_cell_bound hχ hM cc hL hPN hLP hτ0 hτ1 _ hμ c₀ o (st o)
            (hst o) hγ0 hγ hj hz f K hbr x g
    _ = K * ∫⁻ w, ENNReal.ofReal (rowEnergy (angularTorus_scat cc.E γ j z w) f o)
        ∂stdExposed χ M D₁ D₂ Db cc N c₀ st := by
        rw [lintegral_const_mul' _ _ hK, hstd, lintegral_map hGm hE]
        exact congrArg (K * ·) (lintegral_prod_symm' _ (hGm.comp hE)).symm

/-- The exposed samples lie in `angularTorus_C` almost surely: the restricted shifted
Hamiltonians are invertible since the potential has a density, and the strengths are
nonnegative since the relative strengths of the statuses are. -/
private theorem angularTorus_C_ae {χ : ℝ → ℝ} {M τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) {n : ℕ}
    {D₁ D₂ Db : ℝ} (cc : CellChoice (cellSide M)) [IsFiniteMeasure (stdCellLaw χ M D₁ D₂ Db cc)]
    (c₀ : Site N) (st : Site N → Measure (ℝ × ℝ)) (hstf : ∀ z, IsProbabilityMeasure (st z))
    (hst : ∀ z, st z = completeStatus χ (shiftCut M) (markProb M) τ n ∨
      ∃ s : ℝ, 0 ≤ s ∧ st z = clockStatus χ (shiftCut M) (markProb M) τ n s)
    (hdom : (stdExposed χ M D₁ D₂ Db cc N c₀ st).map Prod.fst ≪ volume) :
    ∀ᵐ w ∂stdExposed χ M D₁ D₂ Db cc N c₀ st, w ∈ angularTorus_C cc.E := by
  have hG : ∀ᵐ w ∂stdExposed χ M D₁ D₂ Db cc N c₀ st, angularTorus_Good cc.E w.1 :=
    ae_of_ae_map measurable_fst.aemeasurable (hdom.ae_le (angularTorus_good_ae cc.E))
  have hset : MeasurableSet {q : ℝ × ℝ | 0 ≤ q.1} :=
    measurableSet_le measurable_const measurable_fst
  have hst0 : ∀ z, ∀ᵐ q ∂st z, 0 ≤ q.1 := by
    intro z
    rcases hst z with h | ⟨s, -, h⟩
    · rw [h, completeStatus, ae_map_iff (Measurable.aemeasurable (measurable_const.prodMk
        (Finset.measurable_sum _ fun k _ => measurable_pi_apply k))) hset]
      exact ae_of_all _ fun y => le_rfl
    · rw [h, clockStatus, ae_finsetSum_measure_iff]
      intro A _
      refine Measure.ae_smul_measure ?_ _
      rw [ae_map_iff (Measurable.aemeasurable (measurable_const.prodMk
        (Finset.measurable_sum _ fun k _ => measurable_pi_apply k))) hset]
      refine ae_of_all _ fun y => ?_
      have hc : (A.card : ℝ) ≤ n := by exact_mod_cast (by simpa using Finset.card_le_univ A)
      have hq : 0 ≤ (1 - τ) / n := div_nonneg (by linarith) (Nat.cast_nonneg n)
      exact add_nonneg hτ0 (mul_nonneg hq (by linarith))
  have hcell : ∀ c : candSet N (candPeriod M) c₀,
      ∀ᵐ q ∂cellStateLaw (stdCellLaw χ M D₁ D₂ Db cc) (st c), 0 ≤ q.2.1 := by
    intro c
    unfold cellStateLaw
    rw [ae_add_measure_iff]
    exact ⟨Measure.quasiMeasurePreserving_snd.ae (hst0 c),
      Measure.quasiMeasurePreserving_snd.ae ((ae_dirac_iff hset).2 le_rfl)⟩
  have : ∀ c : candSet N (candPeriod M) c₀,
      IsFiniteMeasure (cellStateLaw (stdCellLaw χ M D₁ D₂ Db cc) (st c)) := fun c => by
    unfold cellStateLaw
    infer_instance
  have hpi : ∀ᵐ x ∂Measure.pi (fun c : candSet N (candPeriod M) c₀ =>
      cellStateLaw (stdCellLaw χ M D₁ D₂ Db cc) (st c)), ∀ c, 0 ≤ (x c).2.1 :=
    Filter.eventually_all.2 fun c => (Measure.tendsto_eval_ae_ae (i := c)
      (μ := fun c : candSet N (candPeriod M) c₀ =>
        cellStateLaw (stdCellLaw χ M D₁ D₂ Db cc) (st c))).eventually (hcell c)
  have hprod := (Measure.quasiMeasurePreserving_fst (ν := Measure.pi fun _ : Site N =>
    gaussianReal 0 (Real.toNNReal M⁻¹))).ae hpi
  have hmeas : MeasurableSet {w : Sample N | ∀ v, 0 ≤ w.2 v} := by
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun v =>
      measurableSet_le measurable_const ((measurable_pi_apply v).comp measurable_snd)
  have hS : ∀ᵐ w ∂stdExposed χ M D₁ D₂ Db cc N c₀ st, ∀ v, 0 ≤ w.2 v :=
    (ae_map_iff (exposedMap_measurable N (cellSide M) (candPeriod M) c₀ _).aemeasurable
      hmeas).2 (hprod.mono fun p hp => angularTorus_str_nonneg c₀ (Real.exp_pos _).le p hp)
  filter_upwards [hG, hS] with w h1 h2 using ⟨h1, h2⟩

/-- The scale facts used for (38.27) [eq:AC10] at large `M`: once
`C' L_c² (log M + L_c^{1/10}) ≤ P/(10 log M)` with `C' = 2C + log(2C_s + 1) + 620 + |log c₀| + 1`,
`ε_c ≥ e^{-C L_c^{1/10}}` gives `(2C_s + 1) σ ≤ ε_c²` and `σ ≤ c₀ M^{-620}`, `σ = e^{-P}`. -/
private theorem angularTorus_scale {M C Cs c₀ ε : ℝ} (hM : 3 ≤ M) (hCs : 0 < Cs) (hc₀ : 0 < c₀)
    (hC : 0 < C) (hL : 1 ≤ cellSide M)
    (hsc : (2 * C + Real.log (2 * Cs + 1) + 620 + |Real.log c₀| + 1) * (cellSide M : ℝ) ^ 2 *
        (Real.log M + (cellSide M : ℝ) ^ (1 / 10 : ℝ)) ≤ 1 / 10 * transP M / Real.log M)
    (hε : Real.exp (-(C * (cellSide M : ℝ) ^ (1 / 10 : ℝ))) ≤ ε) :
    (2 * Cs + 1) * markProb M ≤ ε ^ 2 ∧ markProb M ≤ c₀ * shiftCut M := by
  have hM0 : 0 < M := by linarith
  have hlM : 1 ≤ Real.log M := by
    have h3 : 1 < Real.log 3 := by
      rw [Real.lt_log_iff_exp_lt (by norm_num)]
      exact Real.exp_one_lt_d9.trans (by norm_num)
    exact h3.le.trans (Real.log_le_log (by norm_num) hM)
  have hP0 : 0 < transP M := by unfold transP transD; positivity
  have hL1 : (1 : ℝ) ≤ cellSide M := by exact_mod_cast hL
  have hLt : 1 ≤ (cellSide M : ℝ) ^ (1 / 10 : ℝ) := Real.one_le_rpow hL1 (by norm_num)
  have hL2 : (1 : ℝ) ≤ (cellSide M : ℝ) ^ 2 := one_le_pow₀ hL1
  have hK2 : 0 ≤ Real.log (2 * Cs + 1) := Real.log_nonneg (by linarith)
  have habs : 0 ≤ |Real.log c₀| := abs_nonneg _
  obtain ⟨Cp, hCp⟩ : ∃ Cp, Cp = 2 * C + Real.log (2 * Cs + 1) + 620 + |Real.log c₀| + 1 :=
    ⟨_, rfl⟩
  rw [← hCp] at hsc
  have hCp0 : 0 ≤ Cp := by rw [hCp]; positivity
  obtain ⟨Lt, hLt'⟩ : ∃ Lt, Lt = (cellSide M : ℝ) ^ (1 / 10 : ℝ) := ⟨_, rfl⟩
  rw [← hLt'] at hsc hε hLt
  have hP : Cp * (Real.log M + Lt) ≤ transP M := by
    have h1 : Cp * (Real.log M + Lt) ≤ Cp * (cellSide M : ℝ) ^ 2 * (Real.log M + Lt) := by
      have : 0 ≤ Cp * (Real.log M + Lt) := mul_nonneg hCp0 (by linarith)
      nlinarith
    have h2 : 1 / 10 * transP M / Real.log M ≤ transP M := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    linarith
  have hσ : markProb M = Real.exp (-transP M) := rfl
  constructor
  · have hA : 2 * C * Lt + Real.log (2 * Cs + 1) ≤ transP M := by
      have : (2 * C + Real.log (2 * Cs + 1)) * Lt ≤ Cp * (Real.log M + Lt) := by
        have h3 : 2 * C + Real.log (2 * Cs + 1) ≤ Cp := by rw [hCp]; linarith
        have h4 : 0 ≤ Cp * Real.log M := mul_nonneg hCp0 (by linarith)
        nlinarith
      nlinarith
    have he : (2 * Cs + 1) * markProb M ≤ Real.exp (-(C * Lt)) ^ 2 := by
      rw [hσ, ← Real.exp_log (show (0 : ℝ) < 2 * Cs + 1 by linarith), ← Real.exp_add,
        ← Real.exp_natCast_mul]
      exact Real.exp_le_exp.2 (by push_cast; linarith)
    exact he.trans (pow_le_pow_left₀ (Real.exp_pos _).le hε 2)
  · have hA : 620 * Real.log M + |Real.log c₀| ≤ transP M := by
      have : (620 + |Real.log c₀|) * Real.log M ≤ Cp * (Real.log M + Lt) := by
        have h3 : 620 + |Real.log c₀| ≤ Cp := by rw [hCp]; linarith
        have h4 : 0 ≤ Cp * Lt := mul_nonneg hCp0 (by linarith)
        nlinarith
      nlinarith
    rw [hσ, shiftCut, Real.rpow_def_of_pos hM0, ← Real.exp_log hc₀, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have := neg_abs_le (Real.log c₀)
    linarith

/-- The cell side `L_c = ⌈M^{1/5}⌉` is at least `1` and at least `k` once `k^5 ≤ M`, and
`L_c^{-3100} ≤ M^{-620}`. -/
private theorem angularTorus_side {M : ℝ} (hM : 1 ≤ M) {k : ℕ} (hk : (k : ℝ) ^ 5 ≤ M) :
    1 ≤ cellSide M ∧ k ≤ cellSide M ∧ (cellSide M : ℝ) ^ (-(3100 : ℝ)) ≤ shiftCut M := by
  have hM0 : 0 < M := by linarith
  have hr : 0 < M ^ (1 / 5 : ℝ) := Real.rpow_pos_of_pos hM0 _
  have hceil : M ^ (1 / 5 : ℝ) ≤ (cellSide M : ℝ) := Nat.le_ceil _
  refine ⟨Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 hr).ne', ?_, ?_⟩
  · have h := Real.rpow_le_rpow (by positivity) hk (show (0 : ℝ) ≤ 1 / 5 by norm_num)
    have e : ((k : ℝ) ^ 5) ^ (1 / 5 : ℝ) = k := by
      rw [show (1 / 5 : ℝ) = ((5 : ℕ) : ℝ)⁻¹ by norm_num]
      exact Real.pow_rpow_inv_natCast (Nat.cast_nonneg k) (by norm_num)
    rw [e] at h
    exact_mod_cast h.trans hceil
  · have h := Real.rpow_le_rpow_of_nonpos hr hceil (show (-(3100 : ℝ)) ≤ 0 by norm_num)
    rwa [← Real.rpow_mul hM0.le, show (1 / 5 : ℝ) * -(3100) = -(620 : ℝ) by norm_num] at h

end CellBound

/-- The incident estimate (38.27) with error (38.28) on the torus,
summed over the candidates with copy fractions `ω_o = 1 - στ/a_o`: for statuses that are, at each
site, the clock status at a time `s_z ≥ 0` or the completed status (§46.1), probes off
the candidate squares, every port transform `S ↦ S(z)` at a port site `j` outside every cell
(max distance `> 10 L_c + 1` from every candidate) and real data `f`,
`E Σ_o ω_o |μ_o| d_o(f) ≤ ε E Σ_u d_u(f)`, `ε = e^{-c L_c^{1/10}}`. -/
theorem torus_incident {χ : ℝ → ℝ} {κ C₀ C c D₁ Db C₀' C₁' : ℝ} {L₁ : ℕ}
    (hK : CompConsts χ κ C₀ C c D₁ Db C₀' C₁' L₁) :
    ∃ D₂₀ c₁ : ℝ, 0 < c₁ ∧ ∀ D₂ : ℝ, D₂₀ ≤ D₂ → ∀ CT CN cκ Cκ : ℝ, 1 ≤ CT →
      100 * (4 + CT) ≤ CN → 0 < cκ → 0 < Cκ → ∃ M₀ : ℝ, ∀ M : ℝ, M₀ ≤ M → ∀ Y : ℝ, cκ ≤ Y →
      Y ≤ Cκ * Real.log M → ∀ (cc : CellChoice (cellSide M)) (τ T : ℝ) (n N : ℕ) [NeZero N],
      CompSetting κ C₀ C c M Y CT CN τ T cc n N →
      ∀ (c₀ : Site N) (st : Site N → Measure (ℝ × ℝ)),
      (∀ z, st z = completeStatus χ (shiftCut M) (markProb M) τ n ∨
        ∃ s : ℝ, 0 ≤ s ∧ st z = clockStatus χ (shiftCut M) (markProb M) τ n s) →
      ∀ (γ : Site N → ℝ), (∀ z, 0 ≤ γ z) →
      (∀ z, γ z ≠ 0 → ∀ o ∈ candSet N (candPeriod M) c₀, 10 * cellSide M + 1 < torusDist z o) →
      ∀ (j : Site N) (z : ℂ), ‖z‖ < 1 →
      (∀ o ∈ candSet N (candPeriod M) c₀, 10 * cellSide M + 1 < torusDist j o) →
      ∀ f : Site N → ℝ, (∀ u v, |f u - f v| ≤ 1) →
        ∑ o ∈ candSet N (candPeriod M) c₀, ∫⁻ w, ENNReal.ofReal
            (max 0 (1 - markProb M * τ / w.2 o) *
              ‖aggCopyMean χ (shiftCut M) (markProb M) τ n (w.2 o)
                (redheffer (scatMatrix (torusHam N w.1) (w.2 + γ) cc.E 0) j z o o)‖ *
              rowEnergy (redheffer (scatMatrix (torusHam N w.1) (w.2 + γ) cc.E 0) j z) f o)
            ∂stdExposed χ M D₁ D₂ Db cc N c₀ st ≤
          ENNReal.ofReal (Real.exp (-(c₁ * (cellSide M : ℝ) ^ (1 / 10 : ℝ)))) *
            ∫⁻ w, ENNReal.ofReal
              (dataEnergy (redheffer (scatMatrix (torusHam N w.1) (w.2 + γ) cc.E 0) j z) f)
              ∂stdExposed χ M D₁ D₂ Db cc N c₀ st := by
  obtain ⟨hχ, hκ, hC₀, hC, hc, hD₁, hDb, h₁, h₂, hpath⟩ := hK
  obtain ⟨c₀', Cb, D₂b, hc₀', hbrg⟩ := angularTorus_bridge hχ κ C₀ D₁ Db C₀' C₁' 1 L₁ hκ hC₀ hD₁
    hDb h₁ h₂ zero_le_one hpath
  obtain ⟨Cs, hCs, hshift⟩ := angularTorus_shiftSum_tail hχ
  refine ⟨max D₂b (2 * C₀ + 5), c / 2, by positivity,
    fun D₂ hD₂ CT CN cκ Cκ hCT hCN hcκ hCκ => ?_⟩
  obtain ⟨L₀b, hL₀b⟩ := hbrg D₂ (le_trans (le_max_left _ _) hD₂)
  have hD₂5 : 2 * C₀ + 5 ≤ D₂ := le_trans (le_max_right _ _) hD₂
  obtain ⟨L₀t, hL₀t⟩ := angular_total c Cb hc
  obtain ⟨M₁, hM₁⟩ := exposed_dominated hχ κ C₀ C c D₁ D₂ Db hκ hC₀ hC hc hD₁ hD₂5 hDb
  obtain ⟨M₂, hM₂⟩ := density_bounds hχ κ C₀ C c D₁ D₂ Db hκ hC₀ hC hc hD₁ hD₂5 hDb 1 one_pos
  have hK2 : 0 ≤ Real.log (2 * Cs + 1) := Real.log_nonneg (by linarith)
  obtain ⟨M₃, hM₃⟩ := scales_eventually
    (2 * C + Real.log (2 * Cs + 1) + 620 + |Real.log c₀'| + 1) (by positivity) (1 / 10)
    (by norm_num) le_rfl
  refine ⟨max (max M₁ M₂) (max M₃ (max 3 (((max L₀b L₀t : ℕ) : ℝ) ^ 5))),
    fun M hM Y hY₁ hY₂ cc τ T n N _ hset c₀ st hst γ hγ0 hγd j z hz hjd f _ => ?_⟩
  have hM1 : M₁ ≤ M := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hM
  have hM2 : M₂ ≤ M := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hM
  have hM3 : M₃ ≤ M := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hM
  have hM4 : (3 : ℝ) ≤ M := le_trans (le_trans (le_max_left _ _)
    (le_trans (le_max_right _ _) (le_max_right _ _))) hM
  have hM5 : ((max L₀b L₀t : ℕ) : ℝ) ^ 5 ≤ M := le_trans (le_trans (le_max_right _ _)
    (le_trans (le_max_right _ _) (le_max_right _ _))) hM
  have hM0 : 0 < M := by linarith
  obtain ⟨hadm, hn, -, hN, -, hτ⟩ := hset
  obtain ⟨hL, hLk, hLA⟩ := angularTorus_side (by linarith) hM5
  have hσ : 0 < markProb M := Real.exp_pos _
  have hAs : 0 < shiftCut M := Real.rpow_pos_of_pos hM0 _
  have hLP : 20 * cellSide M + 3 < candPeriod M := by unfold candPeriod; omega
  have hPN : candPeriod M ∣ N := by rw [hN]; exact Dvd.intro _ rfl
  have hNL : 20 * cellSide M + 4 ≤ N := by
    obtain ⟨k, hk⟩ := hPN
    have hk0 : k ≠ 0 := by
      rintro rfl
      exact NeZero.ne N (by rw [hk, mul_zero])
    have : candPeriod M ≤ N := by
      rw [hk]
      exact Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hk0)
    unfold candPeriod at this
    omega
  have hpass : 0 < passTime M CT CN (trialMass M / Y) := by
    have hm : 0 < trialMass M := inv_pos.2 (add_pos (inv_pos.2 hM0) (Real.exp_pos _))
    have hY : 0 < Y := lt_of_lt_of_le hcκ hY₁
    have hlog : 0 ≤ Real.log (10 * (refSide M CN (trialMass M / Y) : ℝ) ^ 2) := by
      refine Real.log_nonneg ?_
      rw [← hN]
      have : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne N)
      nlinarith
    have : 0 < CT * (trialMass M / Y) := mul_pos (by linarith) (div_pos hm hY)
    unfold passTime
    positivity
  have hτ0 : 0 < τ := by rw [hτ]; exact Real.exp_pos _
  have hτ1 : τ < 1 := by rw [hτ]; exact Real.exp_lt_one_iff.2 (by linarith)
  have hcopy : ∀ k : ℕ, IsProbabilityMeasure (copyLaw χ (shiftCut M) (markProb M) τ n k) :=
    fun k => angularTorus_shiftLaw_prob hχ hAs _
  have hstf : ∀ z, IsProbabilityMeasure (st z) := by
    intro z
    rcases hst z with h | ⟨s, hs, h⟩
    · rw [h, completeStatus]
      have : ∀ k : Fin (n + 1), IsProbabilityMeasure
          (copyLaw χ (shiftCut M) (markProb M) τ n k) := fun k => hcopy k
      exact (Measure.isProbabilityMeasure_map_iff (Measurable.aemeasurable
        (measurable_const.prodMk (Finset.measurable_sum _ fun k _ =>
          measurable_pi_apply k)))).2 inferInstance
    · rw [h]
      exact (clockStatus_mean hχ hAs hσ hτ0.le hτ1 hn hs).1
  have hdom := (hM₁ M hM1 cc hadm N hPN c₀ st hstf).1
  have hac := (hM₂ M hM2 cc hadm).1
  have hε : 0 < shellResp (cellSide M) cc.v₀ cc.E :=
    lt_of_lt_of_le (Real.exp_pos _) hadm.resp_lower
  have hε1 : shellResp (cellSide M) cc.v₀ cc.E ≤ 1 :=
    hadm.resp_upper.trans (Real.exp_le_one_iff.2 (neg_nonpos.2
      (mul_nonneg hc.le (Real.rpow_nonneg (Nat.cast_nonneg _) _))))
  have := angularTorus_cellMarked_prob (by omega) D₁ D₂ Db cc hε
  have := angularTorus_stdCell_fin (χ := χ) cc hac
  have hCae := angularTorus_C_ae hτ0.le hτ1.le cc c₀ st hstf hst hdom
  obtain ⟨hsc1, hsc2⟩ := angularTorus_scale hM4 hCs hc₀' hC hL
    (hM₃ M hM3).2.2.2.2.2.2.2.2.1 hadm.resp_lower
  have hσA : markProb M ≤ shiftCut M := (hM₃ M hM3).1
  have hσε : markProb M ≤ shellResp (cellSide M) cc.v₀ cc.E ^ 2 := by nlinarith
  have hsmall : Cs * (markProb M / (1 * shellResp (cellSide M) cc.v₀ cc.E ^ 2)) ≤ 1 / 2 := by
    rw [one_mul, mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  have hKt := hL₀t (cellSide M) (le_trans (le_max_right _ _) hLk)
    (shellResp (cellSide M) cc.v₀ cc.E) (shiftCut M) hε.le hadm.resp_upper hLA
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hb0 : 0 < copyStrengths (markProb M) τ n 0 := by
    simp only [copyStrengths, (show 0 < n by omega), ite_true]
    exact div_pos (mul_pos hσ (by linarith)) hn0
  have hbσ : copyStrengths (markProb M) τ n 0 ≤ markProb M := by
    simp only [copyStrengths, (show 0 < n by omega), ite_true]
    rw [div_le_iff₀ hn0]
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith
  have hbA : copyStrengths (markProb M) τ n 0 / shiftCut M ≤ c₀' := by
    rw [div_le_iff₀ hAs]
    linarith
  refine (Finset.sum_le_sum (g := fun o => ENNReal.ofReal (Real.exp (-(c / 2 *
      (cellSide M : ℝ) ^ (1 / 10 : ℝ)))) * ∫⁻ w, ENNReal.ofReal (rowEnergy
        (angularTorus_scat cc.E γ j z w) f o) ∂stdExposed χ M D₁ D₂ Db cc N c₀ st)
    fun o ho => ?_).trans ?_
  · have hγo : ∀ v ∈ angularTorus_sites N (cellSide M) o, γ v = 0 := fun v hv => by
      by_contra h
      have h1 := hγd v h o ho
      have h2 := angularTorus_sites_dist hL o hv
      omega
    have hjo : j ∉ angularTorus_sites N (cellSide M) o := fun hv => by
      have h1 := hjd o ho
      have h2 := angularTorus_sites_dist hL o hv
      omega
    refine angularTorus_cand_bound hχ hAs cc hL hPN hLP hτ0 hτ1.le hac c₀ st hstf hst hCae
      ⟨o, ho⟩ hγ0 hγo hjo hz f _ ENNReal.ofReal_ne_top
      fun Q hQs hQp hQ hX wt hwt0 hwts t ht0 ht1 hbt A => ?_
    obtain ⟨hp, hhalf⟩ := hshift (shiftCut M) (markProb M) τ
      (1 * shellResp (cellSide M) cc.v₀ cc.E ^ 2) n A hAs hσ.le hτ0.le hτ1.le hσA
      (by positivity) hsmall
    obtain ⟨a₀, hcd⟩ := hadm.data
    have ha : markProb M * t ≤ shellResp (cellSide M) cc.v₀ cc.E ^ 2 := by nlinarith
    have hB := hL₀b (cellSide M) (le_trans (le_max_left _ _) hLk) cc.fr cc.v₀ cc.E a₀ hcd N hNL
      o Q hQs hQp hQ hX wt hwt0 hwts (markProb M * t) (copyStrengths (markProb M) τ n 0)
      (shiftCut M) (shellResp (cellSide M) cc.v₀ cc.E) hb0 hbt ha hAs hbA hε hε1 _ hp hhalf
    refine hB.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
    have e : shellResp (cellSide M) cc.v₀ cc.E ^ 2 /
        (shiftCut M * shellResp (cellSide M) cc.v₀ cc.E) =
        shellResp (cellSide M) cc.v₀ cc.E / shiftCut M := by
      field_simp
    rw [e]
    exact hKt
  · rw [← Finset.mul_sum, ← lintegral_finsetSum _ fun o _ =>
      (angularTorus_row_meas cc.E γ j z f o).ennreal_ofReal]
    refine mul_le_mul_right (lintegral_mono fun w => ?_) _
    have hrow : ∀ o, 0 ≤ rowEnergy (angularTorus_scat cc.E γ j z w) f o := fun o =>
      Finset.sum_nonneg fun v _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)
    rw [← ENNReal.ofReal_sum_of_nonneg fun o _ => hrow o]
    exact ENNReal.ofReal_le_ofReal (Finset.sum_le_univ_sum_of_nonneg hrow)

/-! ### A weight fixed inside the cells of `B` -/

section Weight

variable {N : ℕ} [NeZero N]

/-- A weight on samples fixed inside each cell of `B` (a selection fixed
under the local average): two samples that agree in potential at max distance `> 10 L_c + 1`
from `c ∈ B` and in strength away from `c` have the same weight. -/
def CellFixed (Lc : ℕ) (B : Finset (Site N)) (g : Sample N → ℝ) : Prop :=
  ∀ c ∈ B, ∀ w w' : Sample N, (∀ v, 10 * Lc + 1 < torusDist v c → w.1 v = w'.1 v) →
    (∀ v, v ≠ c → w.2 v = w'.2 v) → g w = g w'

end Weight

section WeightedCell

/-- Conditioning a product law on all coordinates but one, with a weight that does not depend on
that coordinate: a bound for every value of the other coordinates integrates to a weighted
bound for the product law. -/
private theorem angularTorus_cond_le_w {δ : Type*} [Fintype δ] [DecidableEq δ] {X : δ → Type*}
    [∀ i, MeasurableSpace (X i)] (μ : ∀ i, Measure (X i)) [∀ i, SigmaFinite (μ i)] (o : δ)
    {f g G : (∀ i, X i) → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) (hG : Measurable G)
    {K : ℝ≥0∞} (hK : K ≠ ⊤) (hGo : ∀ x y, G (Function.update x o y) = G x)
    (h : ∀ x, ∫⁻ y, f (Function.update x o y) ∂μ o ≤
      K * ∫⁻ y, g (Function.update x o y) ∂μ o) :
    ∫⁻ x, G x * f x ∂Measure.pi μ ≤ K * ∫⁻ x, G x * g x ∂Measure.pi μ := by
  refine angularTorus_cond_le μ o (hG.mul hf) (hG.mul hg) hK fun x => ?_
  have hf' : Measurable fun y => f (Function.update x o y) := hf.comp (measurable_update x)
  have hg' : Measurable fun y => g (Function.update x o y) := hg.comp (measurable_update x)
  simp only [Pi.mul_apply, hGo x]
  rw [lintegral_const_mul _ hf', lintegral_const_mul _ hg', mul_left_comm]
  exact mul_le_mul_right (h x) _

variable {N : ℕ} [NeZero N]

/-- The bound of (38.27) [eq:AC10] at one candidate `o`, integrated over the exposed law, with a
nonnegative weight that is fixed inside the cell of `o`: `E[G ω_o |μ_o| d_o] ≤ K E[G d_o]`,
given the bound for the cell of `o` at every value of the other cells and the streets. -/
private theorem angularTorus_cand_bound_w {χ : ℝ → ℝ} {M τ : ℝ} {n : ℕ} {D₁ D₂ Db : ℝ}
    (cc : CellChoice (cellSide M)) [IsFiniteMeasure (stdCellLaw χ M D₁ D₂ Db cc)]
    (hL : 1 ≤ cellSide M) (c₀ : Site N) (st : Site N → Measure (ℝ × ℝ))
    (hstf : ∀ z, IsProbabilityMeasure (st z))
    (hCae : ∀ᵐ w ∂stdExposed χ M D₁ D₂ Db cc N c₀ st, w ∈ angularTorus_C cc.E)
    (o : candSet N (candPeriod M) c₀) (γ : Site N → ℝ) (j : Site N) (z : ℂ) (f : Site N → ℝ)
    (K : ℝ≥0∞) (hK : K ≠ ⊤)
    (hcell : ∀ (x : candSet N (candPeriod M) c₀ → (Bool × CellCoord (cellSide M)) × (ℝ × ℝ))
      (s : Site N → ℝ), ∫⁻ c, Set.indicator (angularTorus_C cc.E)
        (fun w' => ENNReal.ofReal (angularTorus_lhs χ M τ n cc.E γ j z f o w'))
        (exposedMap N (cellSide M) (candPeriod M) c₀ (markProb M) (Function.update x o c, s))
          ∂cellStateLaw (stdCellLaw χ M D₁ D₂ Db cc) (st o) ≤
        K * ∫⁻ c, ENNReal.ofReal (rowEnergy (angularTorus_scat cc.E γ j z
          (exposedMap N (cellSide M) (candPeriod M) c₀ (markProb M)
            (Function.update x o c, s))) f o) ∂cellStateLaw (stdCellLaw χ M D₁ D₂ Db cc) (st o))
    (G : Sample N → ℝ) (hGm : Measurable G) (hG0 : ∀ w, 0 ≤ G w)
    (hGo : ∀ w w' : Sample N, (∀ v, 10 * cellSide M + 1 < torusDist v o → w.1 v = w'.1 v) →
      (∀ v : Site N, v ≠ (o : Site N) → w.2 v = w'.2 v) → G w = G w') :
    ∫⁻ w, ENNReal.ofReal (G w * angularTorus_lhs χ M τ n cc.E γ j z f o w)
        ∂stdExposed χ M D₁ D₂ Db cc N c₀ st ≤
      K * ∫⁻ w, ENNReal.ofReal (G w * rowEnergy (angularTorus_scat cc.E γ j z w) f o)
        ∂stdExposed χ M D₁ D₂ Db cc N c₀ st := by
  have : ∀ c, IsFiniteMeasure (st c) := fun c => inferInstance
  have : ∀ c : candSet N (candPeriod M) c₀,
      IsFiniteMeasure (cellStateLaw (stdCellLaw χ M D₁ D₂ Db cc) (st c)) := fun c => by
    unfold cellStateLaw
    infer_instance
  have hE := exposedMap_measurable N (cellSide M) (candPeriod M) c₀ (markProb M)
  have hFm : Measurable (Set.indicator (angularTorus_C cc.E)
      (fun w' => ENNReal.ofReal (angularTorus_lhs χ M τ n cc.E γ j z f o w'))) :=
    (angularTorus_lhs_meas χ M τ n cc.E γ j z f o).ennreal_ofReal.indicator
      (angularTorus_C_meas cc.E)
  have hRm : Measurable fun w : Sample N =>
      ENNReal.ofReal (rowEnergy (angularTorus_scat cc.E γ j z w) f o) :=
    (angularTorus_row_meas cc.E γ j z f o).ennreal_ofReal
  have hWm : Measurable fun w : Sample N => ENNReal.ofReal (G w) := hGm.ennreal_ofReal
  have hWF : Measurable fun w : Sample N => ENNReal.ofReal (G w) * Set.indicator
      (angularTorus_C cc.E)
      (fun w' => ENNReal.ofReal (angularTorus_lhs χ M τ n cc.E γ j z f o w')) w := hWm.mul hFm
  have hWR : Measurable fun w : Sample N => ENNReal.ofReal (G w) *
      ENNReal.ofReal (rowEnergy (angularTorus_scat cc.E γ j z w) f o) := hWm.mul hRm
  have hstd : stdExposed χ M D₁ D₂ Db cc N c₀ st =
      ((Measure.pi fun c : candSet N (candPeriod M) c₀ =>
        cellStateLaw (stdCellLaw χ M D₁ D₂ Db cc) (st c)).prod
        (Measure.pi fun _ : Site N => gaussianReal 0 (Real.toNNReal M⁻¹))).map
        (exposedMap N (cellSide M) (candPeriod M) c₀ (markProb M)) := rfl
  have hGo' : ∀ (x : candSet N (candPeriod M) c₀ → (Bool × CellCoord (cellSide M)) × (ℝ × ℝ))
      (s : Site N → ℝ) (y : (Bool × CellCoord (cellSide M)) × (ℝ × ℝ)),
      G (exposedMap N (cellSide M) (candPeriod M) c₀ (markProb M) (Function.update x o y, s)) =
        G (exposedMap N (cellSide M) (candPeriod M) c₀ (markProb M) (x, s)) := by
    intro x s y
    refine hGo _ _ (fun v hv => ?_) (fun v hv => ?_)
    · refine angularTorus_exposed_off c₀ (markProb M) (x, s) o y (fun hmem => ?_)
      have := angularTorus_sites_dist hL (o : Site N) hmem
      omega
    · exact angularTorus_exposed_str_off c₀ (markProb M) (x, s) o y hv
  calc ∫⁻ w, ENNReal.ofReal (G w * angularTorus_lhs χ M τ n cc.E γ j z f o w)
        ∂stdExposed χ M D₁ D₂ Db cc N c₀ st
      = ∫⁻ w, ENNReal.ofReal (G w) * Set.indicator (angularTorus_C cc.E)
          (fun w' => ENNReal.ofReal (angularTorus_lhs χ M τ n cc.E γ j z f o w')) w
        ∂stdExposed χ M D₁ D₂ Db cc N c₀ st :=
        lintegral_congr_ae (hCae.mono fun w hw => by
          beta_reduce
          rw [Set.indicator_of_mem hw, ENNReal.ofReal_mul (hG0 w)])
    _ = ∫⁻ s, ∫⁻ x, ENNReal.ofReal (G (exposedMap N (cellSide M) (candPeriod M) c₀ (markProb M)
            (x, s))) * Set.indicator (angularTorus_C cc.E)
          (fun w' => ENNReal.ofReal (angularTorus_lhs χ M τ n cc.E γ j z f o w'))
          (exposedMap N (cellSide M) (candPeriod M) c₀ (markProb M) (x, s))
        ∂(Measure.pi fun c : candSet N (candPeriod M) c₀ =>
          cellStateLaw (stdCellLaw χ M D₁ D₂ Db cc) (st c))
        ∂(Measure.pi fun _ : Site N => gaussianReal 0 (Real.toNNReal M⁻¹)) := by
        rw [hstd, lintegral_map hWF hE]
        exact lintegral_prod_symm' _ (hWF.comp hE)
    _ ≤ ∫⁻ s, K * ∫⁻ x, ENNReal.ofReal (G (exposedMap N (cellSide M) (candPeriod M) c₀
            (markProb M) (x, s))) * ENNReal.ofReal (rowEnergy (angularTorus_scat cc.E γ j z
          (exposedMap N (cellSide M) (candPeriod M) c₀ (markProb M) (x, s))) f o)
        ∂(Measure.pi fun c : candSet N (candPeriod M) c₀ =>
          cellStateLaw (stdCellLaw χ M D₁ D₂ Db cc) (st c))
        ∂(Measure.pi fun _ : Site N => gaussianReal 0 (Real.toNNReal M⁻¹)) :=
        lintegral_mono fun s => angularTorus_cond_le_w _ o
          ((hFm.comp hE).comp measurable_prodMk_right) ((hRm.comp hE).comp measurable_prodMk_right)
          ((hWm.comp hE).comp measurable_prodMk_right) hK
          (fun x y => congrArg ENNReal.ofReal (hGo' x s y)) fun x => hcell x s
    _ = K * ∫⁻ w, ENNReal.ofReal (G w) *
          ENNReal.ofReal (rowEnergy (angularTorus_scat cc.E γ j z w) f o)
        ∂stdExposed χ M D₁ D₂ Db cc N c₀ st := by
        rw [lintegral_const_mul' _ _ hK, hstd, lintegral_map hWR hE]
        exact congrArg (K * ·) (lintegral_prod_symm' _ (hWR.comp hE)).symm
    _ = K * ∫⁻ w, ENNReal.ofReal (G w * rowEnergy (angularTorus_scat cc.E γ j z w) f o)
        ∂stdExposed χ M D₁ D₂ Db cc N c₀ st :=
        congrArg (K * ·) (lintegral_congr fun w => by rw [ENNReal.ofReal_mul (hG0 w)])

end WeightedCell

/-- (38.27) with error (38.28) on the torus, summed over the candidates
in `B`, with a weight fixed inside the cells of `B` on both sides: for
statuses that are, at each site, the clock status at a time `s_z ≥ 0` or the completed status,
probes off the candidate squares, a port transform at a port site outside every cell and real
data `f`, `E g Σ_{o ∈ B} ω_o |μ_o| d_o(f) ≤ ε E g Σ_u d_u(f)`, `ε = e^{-c L_c^{1/10}}`. -/
theorem torus_incident_weighted {χ : ℝ → ℝ} {κ C₀ C c D₁ Db C₀' C₁' : ℝ} {L₁ : ℕ}
    (hK : CompConsts χ κ C₀ C c D₁ Db C₀' C₁' L₁) :
    ∃ D₂₀ c₁ : ℝ, 0 < c₁ ∧ ∀ D₂ : ℝ, D₂₀ ≤ D₂ → ∀ CT CN cκ Cκ : ℝ, 1 ≤ CT →
      100 * (4 + CT) ≤ CN → 0 < cκ → 0 < Cκ → ∃ M₀ : ℝ, ∀ M : ℝ, M₀ ≤ M → ∀ Y : ℝ, cκ ≤ Y →
      Y ≤ Cκ * Real.log M → ∀ (cc : CellChoice (cellSide M)) (τ T : ℝ) (n N : ℕ) [NeZero N],
      CompSetting κ C₀ C c M Y CT CN τ T cc n N →
      ∀ (c₀ : Site N) (st : Site N → Measure (ℝ × ℝ)),
      (∀ z, st z = completeStatus χ (shiftCut M) (markProb M) τ n ∨
        ∃ s : ℝ, 0 ≤ s ∧ st z = clockStatus χ (shiftCut M) (markProb M) τ n s) →
      ∀ (γ : Site N → ℝ), (∀ z, 0 ≤ γ z) →
      (∀ z, γ z ≠ 0 → ∀ o ∈ candSet N (candPeriod M) c₀, 10 * cellSide M + 1 < torusDist z o) →
      ∀ (j : Site N) (z : ℂ), ‖z‖ < 1 →
      (∀ o ∈ candSet N (candPeriod M) c₀, 10 * cellSide M + 1 < torusDist j o) →
      ∀ f : Site N → ℝ, (∀ u v, |f u - f v| ≤ 1) →
      ∀ (B : Finset (Site N)) (g : Sample N → ℝ), Measurable g → (∀ w, 0 ≤ g w) →
      CellFixed (cellSide M) B g →
        ∑ o ∈ B ∩ candSet N (candPeriod M) c₀, ∫⁻ w, ENNReal.ofReal (g w *
            (max 0 (1 - markProb M * τ / w.2 o) *
              ‖aggCopyMean χ (shiftCut M) (markProb M) τ n (w.2 o)
                (redheffer (scatMatrix (torusHam N w.1) (w.2 + γ) cc.E 0) j z o o)‖ *
              rowEnergy (redheffer (scatMatrix (torusHam N w.1) (w.2 + γ) cc.E 0) j z) f o))
            ∂stdExposed χ M D₁ D₂ Db cc N c₀ st ≤
          ENNReal.ofReal (Real.exp (-(c₁ * (cellSide M : ℝ) ^ (1 / 10 : ℝ)))) *
            ∫⁻ w, ENNReal.ofReal (g w *
              dataEnergy (redheffer (scatMatrix (torusHam N w.1) (w.2 + γ) cc.E 0) j z) f)
              ∂stdExposed χ M D₁ D₂ Db cc N c₀ st := by
  obtain ⟨hχ, hκ, hC₀, hC, hc, hD₁, hDb, h₁, h₂, hpath⟩ := hK
  obtain ⟨c₀', Cb, D₂b, hc₀', hbrg⟩ := angularTorus_bridge hχ κ C₀ D₁ Db C₀' C₁' 1 L₁ hκ hC₀ hD₁
    hDb h₁ h₂ zero_le_one hpath
  obtain ⟨Cs, hCs, hshift⟩ := angularTorus_shiftSum_tail hχ
  refine ⟨max D₂b (2 * C₀ + 5), c / 2, by positivity,
    fun D₂ hD₂ CT CN cκ Cκ hCT hCN hcκ hCκ => ?_⟩
  obtain ⟨L₀b, hL₀b⟩ := hbrg D₂ (le_trans (le_max_left _ _) hD₂)
  have hD₂5 : 2 * C₀ + 5 ≤ D₂ := le_trans (le_max_right _ _) hD₂
  obtain ⟨L₀t, hL₀t⟩ := angular_total c Cb hc
  obtain ⟨M₁, hM₁⟩ := exposed_dominated hχ κ C₀ C c D₁ D₂ Db hκ hC₀ hC hc hD₁ hD₂5 hDb
  obtain ⟨M₂, hM₂⟩ := density_bounds hχ κ C₀ C c D₁ D₂ Db hκ hC₀ hC hc hD₁ hD₂5 hDb 1 one_pos
  have hK2 : 0 ≤ Real.log (2 * Cs + 1) := Real.log_nonneg (by linarith)
  obtain ⟨M₃, hM₃⟩ := scales_eventually
    (2 * C + Real.log (2 * Cs + 1) + 620 + |Real.log c₀'| + 1) (by positivity) (1 / 10)
    (by norm_num) le_rfl
  refine ⟨max (max M₁ M₂) (max M₃ (max 3 (((max L₀b L₀t : ℕ) : ℝ) ^ 5))),
    fun M hM Y hY₁ hY₂ cc τ T n N _ hset c₀ st hst γ hγ0 hγd j z hz hjd f _ B g hgm hg0 hgf =>
      ?_⟩
  have hM1 : M₁ ≤ M := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hM
  have hM2 : M₂ ≤ M := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hM
  have hM3 : M₃ ≤ M := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hM
  have hM4 : (3 : ℝ) ≤ M := le_trans (le_trans (le_max_left _ _)
    (le_trans (le_max_right _ _) (le_max_right _ _))) hM
  have hM5 : ((max L₀b L₀t : ℕ) : ℝ) ^ 5 ≤ M := le_trans (le_trans (le_max_right _ _)
    (le_trans (le_max_right _ _) (le_max_right _ _))) hM
  have hM0 : 0 < M := by linarith
  obtain ⟨hadm, hn, -, hN, -, hτ⟩ := hset
  obtain ⟨hL, hLk, hLA⟩ := angularTorus_side (by linarith) hM5
  have hσ : 0 < markProb M := Real.exp_pos _
  have hAs : 0 < shiftCut M := Real.rpow_pos_of_pos hM0 _
  have hLP : 20 * cellSide M + 3 < candPeriod M := by unfold candPeriod; omega
  have hPN : candPeriod M ∣ N := by rw [hN]; exact Dvd.intro _ rfl
  have hNL : 20 * cellSide M + 4 ≤ N := by
    obtain ⟨k, hk⟩ := hPN
    have hk0 : k ≠ 0 := by
      rintro rfl
      exact NeZero.ne N (by rw [hk, mul_zero])
    have : candPeriod M ≤ N := by
      rw [hk]
      exact Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hk0)
    unfold candPeriod at this
    omega
  have hpass : 0 < passTime M CT CN (trialMass M / Y) := by
    have hm : 0 < trialMass M := inv_pos.2 (add_pos (inv_pos.2 hM0) (Real.exp_pos _))
    have hY : 0 < Y := lt_of_lt_of_le hcκ hY₁
    have hlog : 0 ≤ Real.log (10 * (refSide M CN (trialMass M / Y) : ℝ) ^ 2) := by
      refine Real.log_nonneg ?_
      rw [← hN]
      have : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne N)
      nlinarith
    have : 0 < CT * (trialMass M / Y) := mul_pos (by linarith) (div_pos hm hY)
    unfold passTime
    positivity
  have hτ0 : 0 < τ := by rw [hτ]; exact Real.exp_pos _
  have hτ1 : τ < 1 := by rw [hτ]; exact Real.exp_lt_one_iff.2 (by linarith)
  have hcopy : ∀ k : ℕ, IsProbabilityMeasure (copyLaw χ (shiftCut M) (markProb M) τ n k) :=
    fun k => angularTorus_shiftLaw_prob hχ hAs _
  have hstf : ∀ z, IsProbabilityMeasure (st z) := by
    intro z
    rcases hst z with h | ⟨s, hs, h⟩
    · rw [h, completeStatus]
      have : ∀ k : Fin (n + 1), IsProbabilityMeasure
          (copyLaw χ (shiftCut M) (markProb M) τ n k) := fun k => hcopy k
      exact (Measure.isProbabilityMeasure_map_iff (Measurable.aemeasurable
        (measurable_const.prodMk (Finset.measurable_sum _ fun k _ =>
          measurable_pi_apply k)))).2 inferInstance
    · rw [h]
      exact (clockStatus_mean hχ hAs hσ hτ0.le hτ1 hn hs).1
  have hdom := (hM₁ M hM1 cc hadm N hPN c₀ st hstf).1
  have hac := (hM₂ M hM2 cc hadm).1
  have hε : 0 < shellResp (cellSide M) cc.v₀ cc.E :=
    lt_of_lt_of_le (Real.exp_pos _) hadm.resp_lower
  have hε1 : shellResp (cellSide M) cc.v₀ cc.E ≤ 1 :=
    hadm.resp_upper.trans (Real.exp_le_one_iff.2 (neg_nonpos.2
      (mul_nonneg hc.le (Real.rpow_nonneg (Nat.cast_nonneg _) _))))
  have := angularTorus_cellMarked_prob (by omega) D₁ D₂ Db cc hε
  have := angularTorus_stdCell_fin (χ := χ) cc hac
  have hCae := angularTorus_C_ae hτ0.le hτ1.le cc c₀ st hstf hst hdom
  have hμ : (stdCellLaw χ M D₁ D₂ Db cc).restrict {q | q.1 = true} =
      (Measure.dirac true).prod
        (ENNReal.ofReal (markProb M) • cellMarked (cellSide M) D₁ D₂ Db cc) :=
    angularTorus_cellLaw_true M (markProb M) hσ.le D₁ D₂ Db cc hac _
  obtain ⟨hsc1, hsc2⟩ := angularTorus_scale hM4 hCs hc₀' hC hL
    (hM₃ M hM3).2.2.2.2.2.2.2.2.1 hadm.resp_lower
  have hσA : markProb M ≤ shiftCut M := (hM₃ M hM3).1
  have hσε : markProb M ≤ shellResp (cellSide M) cc.v₀ cc.E ^ 2 := by nlinarith
  have hsmall : Cs * (markProb M / (1 * shellResp (cellSide M) cc.v₀ cc.E ^ 2)) ≤ 1 / 2 := by
    rw [one_mul, mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  have hKt := hL₀t (cellSide M) (le_trans (le_max_right _ _) hLk)
    (shellResp (cellSide M) cc.v₀ cc.E) (shiftCut M) hε.le hadm.resp_upper hLA
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hb0 : 0 < copyStrengths (markProb M) τ n 0 := by
    simp only [copyStrengths, (show 0 < n by omega), ite_true]
    exact div_pos (mul_pos hσ (by linarith)) hn0
  have hbσ : copyStrengths (markProb M) τ n 0 ≤ markProb M := by
    simp only [copyStrengths, (show 0 < n by omega), ite_true]
    rw [div_le_iff₀ hn0]
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith
  have hbA : copyStrengths (markProb M) τ n 0 / shiftCut M ≤ c₀' := by
    rw [div_le_iff₀ hAs]
    linarith
  refine (Finset.sum_le_sum (g := fun o => ENNReal.ofReal (Real.exp (-(c / 2 *
      (cellSide M : ℝ) ^ (1 / 10 : ℝ)))) * ∫⁻ w, ENNReal.ofReal (g w * rowEnergy
        (angularTorus_scat cc.E γ j z w) f o) ∂stdExposed χ M D₁ D₂ Db cc N c₀ st)
    fun o ho => ?_).trans ?_
  · obtain ⟨hoB, hoC⟩ := Finset.mem_inter.1 ho
    have hγo : ∀ v ∈ angularTorus_sites N (cellSide M) o, γ v = 0 := fun v hv => by
      by_contra h
      have h1 := hγd v h o hoC
      have h2 := angularTorus_sites_dist hL o hv
      omega
    have hjo : j ∉ angularTorus_sites N (cellSide M) o := fun hv => by
      have h1 := hjd o hoC
      have h2 := angularTorus_sites_dist hL o hv
      omega
    refine angularTorus_cand_bound_w cc hL c₀ st hstf hCae ⟨o, hoC⟩ γ j z f _
      ENNReal.ofReal_ne_top (fun x s => angularTorus_cell_bound hχ hAs cc hL hPN hLP hτ0 hτ1.le _
        hμ c₀ ⟨o, hoC⟩ (st o) (hst o) hγ0 hγo hjo hz f _
        (fun Q hQs hQp hQ hX wt hwt0 hwts t ht0 ht1 hbt A => ?_) x s) g hgm hg0 (hgf o hoB)
    obtain ⟨hp, hhalf⟩ := hshift (shiftCut M) (markProb M) τ
      (1 * shellResp (cellSide M) cc.v₀ cc.E ^ 2) n A hAs hσ.le hτ0.le hτ1.le hσA
      (by positivity) hsmall
    obtain ⟨a₀, hcd⟩ := hadm.data
    have ha : markProb M * t ≤ shellResp (cellSide M) cc.v₀ cc.E ^ 2 := by nlinarith
    have hB := hL₀b (cellSide M) (le_trans (le_max_left _ _) hLk) cc.fr cc.v₀ cc.E a₀ hcd N hNL
      o Q hQs hQp hQ hX wt hwt0 hwts (markProb M * t) (copyStrengths (markProb M) τ n 0)
      (shiftCut M) (shellResp (cellSide M) cc.v₀ cc.E) hb0 hbt ha hAs hbA hε hε1 _ hp hhalf
    refine hB.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
    have e : shellResp (cellSide M) cc.v₀ cc.E ^ 2 /
        (shiftCut M * shellResp (cellSide M) cc.v₀ cc.E) =
        shellResp (cellSide M) cc.v₀ cc.E / shiftCut M := by
      field_simp
    rw [e]
    exact hKt
  · rw [← Finset.mul_sum, ← lintegral_finsetSum _ fun o _ =>
      (show Measurable fun w : Sample N => g w * rowEnergy (angularTorus_scat cc.E γ j z w) f o from
        hgm.mul (angularTorus_row_meas cc.E γ j z f o)).ennreal_ofReal]
    refine mul_le_mul_right (lintegral_mono fun w => ?_) _
    have hrow : ∀ o, 0 ≤ rowEnergy (angularTorus_scat cc.E γ j z w) f o := fun o =>
      Finset.sum_nonneg fun v _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)
    rw [← ENNReal.ofReal_sum_of_nonneg fun o _ => mul_nonneg (hg0 w) (hrow o)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_univ_sum_of_nonneg hrow) (hg0 w)

end Anderson2D.Comparison
