module

public import Anderson2D.Boundary.Elementary

/-!
# The boundary layer, §38.1.1, and the layer of a cell, §38.2.1

The boundary coordinates of a clipped square (singles and four corner triples), the adapted
orthonormal basis, its projections, the corner Hamiltonian, the weight and the Schur form of
§38.1.5, and the exterior neighbour layer of a cell with its coupling to the punctured cell.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Complex
open scoped ENNReal NNReal

noncomputable section

namespace Anderson2D.Boundary

open Anderson2D.Transmission Anderson2D.Transmission.Resonant

/-! ### The boundary layer, §38.1.1 -/

/-- The boundary coordinates: `m` singles and four corner triples. -/
abbrev LayerIdx (m : ℕ) := Fin m ⊕ (Fin 4 × Fin 3)

/-- The retained coordinates of the adapted basis: the singles and two plane directions per
corner. -/
abbrev RetIdx (m : ℕ) := Fin m ⊕ (Fin 4 × Fin 2)

/-- The random coordinates: the common side shift `x` (`none`) and `(s, t₁, t₂)` per corner. -/
abbrev LayerVar := Option (Fin 4 × Fin 3)

/-- `n = (-1, -1, 1)/√3`, the direction annihilated by the boundary adjacency in a triple. -/
def layerNormal : Fin 3 → ℝ := ![-1 / Real.sqrt 3, -1 / Real.sqrt 3, 1 / Real.sqrt 3]

/-- Real orthonormal bases `r₁, r₂` of the planes `n^⊥`, one per corner triple. -/
structure LayerFrame where
  /-- `r_j` in the triple `ν`. -/
  r : Fin 4 → Fin 2 → Fin 3 → ℝ
  /-- `r_j ⬝ r_{j'} = δ_{jj'}`. -/
  orthonormal : ∀ ν j j', r ν j ⬝ᵥ r ν j' = if j = j' then 1 else 0
  /-- `r_j ⬝ n = 0`. -/
  perp : ∀ ν j, r ν j ⬝ᵥ layerNormal = 0

variable {m : ℕ}

/-- The adapted orthonormal basis: singles, `r₁, r₂` and `n` in each triple. -/
def layerBasis (fr : LayerFrame) : Matrix (LayerIdx m) (RetIdx m ⊕ Fin 4) ℝ :=
  fun p q => match p, q with
  | Sum.inl i, Sum.inl (Sum.inl i') => if i = i' then 1 else 0
  | Sum.inr (ν, a), Sum.inl (Sum.inr (ν', j)) => if ν = ν' then fr.r ν j a else 0
  | Sum.inr (ν, a), Sum.inr ν' => if ν = ν' then layerNormal a else 0
  | _, _ => 0

/-- `n` has unit length, §38.1.1. -/
private theorem layer_normal_dot : layerNormal ⬝ᵥ layerNormal = 1 := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h0 : Real.sqrt 3 ≠ 0 := by positivity
  simp [layerNormal, dotProduct, Fin.sum_univ_three]
  field_simp
  linarith

/-- The columns of the adapted basis are orthonormal, §38.1.1. -/
private theorem layer_basis_gram (fr : LayerFrame) :
    (layerBasis (m := m) fr)ᵀ * layerBasis (m := m) fr = 1 := by
  ext q q'
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, Fintype.sum_sum_type,
    Fintype.sum_prod_type]
  rcases q with (i | ⟨ν, j⟩) | ν <;> rcases q' with (i' | ⟨ν', j'⟩) | ν' <;>
    simp [layerBasis]
  · simp [eq_comm]
  · by_cases hν : ν' = ν
    · subst hν
      have := fr.orthonormal ν' j j'
      simp only [dotProduct] at this
      simp [this]
    · simp [hν, Ne.symm hν]
  · intro h
    subst h
    simpa [dotProduct] using fr.perp ν' j
  · intro h
    subst h
    have := fr.perp ν' j'
    simp only [dotProduct] at this
    rw [← this]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  · by_cases hν : ν' = ν
    · subst hν
      have := layer_normal_dot
      simp only [dotProduct] at this
      simp [this]
    · simp [hν, Ne.symm hν]

/-- The adapted basis is orthogonal. -/
theorem layerBasis_orthogonal (fr : LayerFrame) :
    (layerBasis (m := m) fr)ᵀ * layerBasis (m := m) fr = 1 ∧
      layerBasis (m := m) fr * (layerBasis (m := m) fr)ᵀ = 1 := by
  have h := layer_basis_gram (m := m) fr
  refine ⟨h, ?_⟩
  have hc : Fintype.card (RetIdx m ⊕ Fin 4) = Fintype.card (LayerIdx m) := by
    simp [RetIdx, LayerIdx]
  exact (Matrix.mul_eq_one_comm_of_equiv (A := (layerBasis (m := m) fr)ᵀ)
    (Fintype.card_eq.mp hc).some).mp h

/-- `Π₀`, the projection onto the singles. -/
def singleProj : Matrix (LayerIdx m) (LayerIdx m) ℂ :=
  Matrix.diagonal fun p => Sum.elim (fun _ => 1) (fun _ => 0) p

/-- `Π = Π₀ + Q`, the projection onto `(ker N_b)^⊥`. -/
def layerProj (fr : LayerFrame) : Matrix (LayerIdx m) (LayerIdx m) ℂ :=
  fun p q => ((∑ c : RetIdx m, layerBasis fr p (Sum.inl c) * layerBasis fr q (Sum.inl c) : ℝ) : ℂ)

/-- `Q = Π - Π₀`, the sum of the four plane projections `Q_ν`. -/
def planeProj (fr : LayerFrame) : Matrix (LayerIdx m) (LayerIdx m) ℂ :=
  layerProj fr - singleProj

/-- The corner diagonal `Σ_ν (s_ν I + t_{ν1} D₁ + t_{ν2} D₂)`, `D_j = diag(r_j/n)`;
`u (ν, 0) = s_ν`, `u (ν, 1) = t_{ν1}`, `u (ν, 2) = t_{ν2}`. -/
def cornerDiag (fr : LayerFrame) (u : Fin 4 × Fin 3 → ℝ) : LayerIdx m → ℝ :=
  Sum.elim (fun _ => 0) fun c => u (c.1, 0) + u (c.1, 1) * fr.r c.1 0 c.2 / layerNormal c.2 +
    u (c.1, 2) * fr.r c.1 1 c.2 / layerNormal c.2

/-- `H = T + Σ_ν (s_ν I + t_{ν1} D₁ + t_{ν2} D₂)`. -/
def cornerHam (T : Matrix (LayerIdx m) (LayerIdx m) ℂ) (fr : LayerFrame)
    (u : Fin 4 × Fin 3 → ℝ) : Matrix (LayerIdx m) (LayerIdx m) ℂ :=
  T + Matrix.diagonal fun p => ((cornerDiag fr u p : ℝ) : ℂ)

/-- `H_x = H + x Π₀`. -/
def layerHam (T : Matrix (LayerIdx m) (LayerIdx m) ℂ) (fr : LayerFrame) (ω : LayerVar → ℝ) :
    Matrix (LayerIdx m) (LayerIdx m) ℂ :=
  cornerHam T fr (fun c => ω (some c)) + ((ω none : ℝ) : ℂ) • singleProj

/-- `ρ_x = ‖Π (H_x - iΠ)⁻¹ k‖²`. -/
def layerWeight (T : Matrix (LayerIdx m) (LayerIdx m) ℂ) (fr : LayerFrame) (k : LayerIdx m → ℂ)
    (ω : LayerVar → ℝ) : ℝ :=
  vecSq (layerProj fr *ᵥ ((layerHam T fr ω - Complex.I • layerProj fr)⁻¹ *ᵥ k))

/-- The event `‖Π H_x⁻¹ Π‖ ≤ t`, with `H_x` invertible. -/
def ProjInvLe (T : Matrix (LayerIdx m) (LayerIdx m) ℂ) (fr : LayerFrame) (ω : LayerVar → ℝ)
    (t : ℝ) : Prop :=
  IsUnit (layerHam T fr ω).det ∧ resOpLe (layerProj fr * (layerHam T fr ω)⁻¹ * layerProj fr) t

/-- The box `[-h, h]^{13}` of the uniforms of §38.1.1. -/
def layerBox (h : ℝ) : Set (LayerVar → ℝ) := Set.pi Set.univ fun _ => Set.Icc (-h) h

/-- The adapted form `Oᵀ H_x O` on retained ⊕ missing coordinates. -/
def layerAdapted (T : Matrix (LayerIdx m) (LayerIdx m) ℂ) (fr : LayerFrame) (ω : LayerVar → ℝ) :
    Matrix (RetIdx m ⊕ Fin 4) (RetIdx m ⊕ Fin 4) ℂ :=
  ((layerBasis fr).map fun t : ℝ => (t : ℂ))ᵀ * layerHam T fr ω *
    (layerBasis fr).map fun t : ℝ => (t : ℂ)

/-- `T̂` of §38.1.5. -/
def layerSchurT (T : Matrix (LayerIdx m) (LayerIdx m) ℂ) (fr : LayerFrame) (ω : LayerVar → ℝ) :
    Matrix (RetIdx m) (RetIdx m) ℂ :=
  schurC (layerAdapted T fr ω)

/-- `k̂` of §38.1.5. -/
def layerSchurK (T : Matrix (LayerIdx m) (LayerIdx m) ℂ) (fr : LayerFrame) (k : LayerIdx m → ℂ)
    (ω : LayerVar → ℝ) : RetIdx m → ℂ :=
  schurK (layerAdapted T fr ω) (((layerBasis fr).map fun t : ℝ => (t : ℂ))ᵀ *ᵥ k)


/-! ### Geometry of the layer of a cell, §38.2.1 -/

/-- The signs of the four corners. -/
def cornerSign : Fin 4 → ℤ × ℤ := ![(1, 1), (-1, 1), (-1, -1), (1, -1)]

/-- The exterior neighbour layer `B` of `cellSet L` (`R = 10L`): singles `(R+1, j)` and their
rotations for `|j| ≤ R - 2`, and the triples `(R+1, R-1), (R-1, R+1), (R, R)` and their
reflections. -/
def layerSite (L : ℕ) : LayerIdx (80 * L - 12) → Plane
  | Sum.inl i =>
    let R : ℤ := 10 * L
    let o : ℤ := (((i : ℕ) % (20 * L - 3) : ℕ) : ℤ) - (R - 2)
    match (i : ℕ) / (20 * L - 3) with
    | 0 => (R + 1, o)
    | 1 => (o, R + 1)
    | 2 => (-(R + 1), o)
    | _ => (o, -(R + 1))
  | Sum.inr (ν, a) =>
    let R : ℤ := 10 * L
    ![((cornerSign ν).1 * (R + 1), (cornerSign ν).2 * (R - 1)),
      ((cornerSign ν).1 * (R - 1), (cornerSign ν).2 * (R + 1)),
      ((cornerSign ν).1 * R, (cornerSign ν).2 * R)] a

/-- Membership in `cellSet L` in integer coordinates. -/
private theorem layer_mem_cell (L : ℕ) (x : Plane) : x ∈ cellSet L ↔
    -(10 * (L : ℤ)) ≤ x.1 ∧ x.1 ≤ 10 * L ∧ -(10 * (L : ℤ)) ≤ x.2 ∧ x.2 ≤ 10 * L ∧
      ¬ ((x.1 = 10 * L ∨ x.1 = -(10 * (L : ℤ))) ∧ (x.2 = 10 * L ∨ x.2 = -(10 * (L : ℤ)))) := by
  simp only [cellSet, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  constructor <;> intro h <;> omega

/-- A point of the plane has a neighbour in `cellSet L` iff one of its four lattice neighbours
lies in `cellSet L`, in integer coordinates. -/
private theorem layer_ex_adj (L : ℕ) (y : Plane) : (∃ x ∈ cellSet L, planeAdj x y) ↔
    ((-(10 * (L : ℤ)) ≤ y.1 + 1 ∧ y.1 + 1 ≤ 10 * L ∧ -(10 * (L : ℤ)) ≤ y.2 ∧ y.2 ≤ 10 * L ∧
        ¬ ((y.1 + 1 = 10 * L ∨ y.1 + 1 = -(10 * (L : ℤ))) ∧
          (y.2 = 10 * L ∨ y.2 = -(10 * (L : ℤ))))) ∨
      (-(10 * (L : ℤ)) ≤ y.1 - 1 ∧ y.1 - 1 ≤ 10 * L ∧ -(10 * (L : ℤ)) ≤ y.2 ∧ y.2 ≤ 10 * L ∧
        ¬ ((y.1 - 1 = 10 * L ∨ y.1 - 1 = -(10 * (L : ℤ))) ∧
          (y.2 = 10 * L ∨ y.2 = -(10 * (L : ℤ))))) ∨
      (-(10 * (L : ℤ)) ≤ y.1 ∧ y.1 ≤ 10 * L ∧ -(10 * (L : ℤ)) ≤ y.2 + 1 ∧ y.2 + 1 ≤ 10 * L ∧
        ¬ ((y.1 = 10 * L ∨ y.1 = -(10 * (L : ℤ))) ∧
          (y.2 + 1 = 10 * L ∨ y.2 + 1 = -(10 * (L : ℤ))))) ∨
      (-(10 * (L : ℤ)) ≤ y.1 ∧ y.1 ≤ 10 * L ∧ -(10 * (L : ℤ)) ≤ y.2 - 1 ∧ y.2 - 1 ≤ 10 * L ∧
        ¬ ((y.1 = 10 * L ∨ y.1 = -(10 * (L : ℤ))) ∧
          (y.2 - 1 = 10 * L ∨ y.2 - 1 = -(10 * (L : ℤ)))))) := by
  constructor
  · rintro ⟨x, hx, hadj⟩
    rw [layer_mem_cell] at hx
    unfold planeAdj at hadj
    omega
  · intro h
    rcases h with h | h | h | h
    · refine ⟨(y.1 + 1, y.2), (layer_mem_cell L _).mpr h, ?_⟩
      unfold planeAdj
      simp
    · refine ⟨(y.1 - 1, y.2), (layer_mem_cell L _).mpr h, ?_⟩
      unfold planeAdj
      simp
    · refine ⟨(y.1, y.2 + 1), (layer_mem_cell L _).mpr h, ?_⟩
      unfold planeAdj
      simp
    · refine ⟨(y.1, y.2 - 1), (layer_mem_cell L _).mpr h, ?_⟩
      unfold planeAdj
      simp

/-- The point on side `q` of the layer at offset `o`. -/
def layer_sideOut (R : ℤ) : ℕ → ℤ → Plane
  | 0, o => (R + 1, o)
  | 1, o => (o, R + 1)
  | 2, o => (-(R + 1), o)
  | _, o => (o, -(R + 1))

/-- A single of the layer is determined by its side `i / (20 L - 3)` and its offset. -/
private theorem layerSite_inl (L : ℕ) (i : Fin (80 * L - 12)) :
    layerSite L (Sum.inl i) = layer_sideOut (10 * L) ((i : ℕ) / (20 * L - 3))
      ((((i : ℕ) % (20 * L - 3) : ℕ) : ℤ) - (10 * L - 2)) := by
  simp only [layerSite]
  generalize (i : ℕ) / (20 * L - 3) = q
  rcases q with _ | _ | _ | q <;> rfl

/-- The side and the offset of a single: ranges and the reconstruction of the index. -/
private theorem layer_single_decomp (L : ℕ) (hL : 1 ≤ L) (i : Fin (80 * L - 12)) :
    (i : ℕ) / (20 * L - 3) < 4 ∧ (i : ℕ) % (20 * L - 3) < 20 * L - 3 ∧
      (20 * L - 3) * ((i : ℕ) / (20 * L - 3)) + (i : ℕ) % (20 * L - 3) = i := by
  refine ⟨Nat.div_lt_of_lt_mul (by have := i.isLt; omega), Nat.mod_lt _ (by omega),
    Nat.div_add_mod _ _⟩

/-- Every side and offset occurs as a single. -/
private theorem layer_single_ex (L : ℕ) (hL : 1 ≤ L) (q r : ℕ) (hq : q < 4)
    (hr : r < 20 * L - 3) :
    ∃ i : Fin (80 * L - 12), (i : ℕ) / (20 * L - 3) = q ∧ (i : ℕ) % (20 * L - 3) = r := by
  have hN : 0 < 20 * L - 3 := by omega
  refine ⟨⟨(20 * L - 3) * q + r, ?_⟩, ?_, ?_⟩
  · interval_cases q <;> omega
  · simp [Nat.mul_add_div hN, Nat.div_eq_of_lt hr]
  · simp [Nat.mod_eq_of_lt hr]

/-- Every side and offset of the layer occurs as a single. -/
private theorem layer_single_site (L : ℕ) (hL : 1 ≤ L) (q : ℕ) (hq : q < 4) (o : ℤ)
    (ho : -(10 * (L : ℤ) - 2) ≤ o ∧ o ≤ 10 * L - 2) :
    ∃ i : Fin (80 * L - 12), layerSite L (Sum.inl i) = layer_sideOut (10 * L) q o := by
  obtain ⟨i, hi1, hi2⟩ := layer_single_ex L hL q (o + (10 * L - 2)).toNat hq (by omega)
  refine ⟨i, ?_⟩
  rw [layerSite_inl, hi1, hi2]
  have : (((o + (10 * L - 2)).toNat : ℕ) : ℤ) - (10 * L - 2) = o := by omega
  rw [this]

/-- The sites of the layer are pairwise distinct. -/
private theorem layerSite_injective (L : ℕ) (hL : 1 ≤ L) : Function.Injective (layerSite L) := by
  rintro (i | ⟨ν, a⟩) (i' | ⟨ν', a'⟩) h
  · obtain ⟨hq, hr, hi⟩ := layer_single_decomp L hL i
    obtain ⟨hq', hr', hi'⟩ := layer_single_decomp L hL i'
    rw [layerSite_inl, layerSite_inl] at h
    generalize (i : ℕ) / (20 * L - 3) = q at *
    generalize (i : ℕ) % (20 * L - 3) = r at *
    generalize (i' : ℕ) / (20 * L - 3) = q' at *
    generalize (i' : ℕ) % (20 * L - 3) = r' at *
    have key : q = q' ∧ r = r' := by
      interval_cases q <;> interval_cases q' <;> simp [layer_sideOut, Prod.ext_iff] at h <;> omega
    obtain ⟨rfl, rfl⟩ := key
    rw [Sum.inl.injEq]
    exact Fin.ext (by rw [← hi, ← hi'])
  · exfalso
    obtain ⟨hq, hr, hi⟩ := layer_single_decomp L hL i
    rw [layerSite_inl] at h
    generalize (i : ℕ) / (20 * L - 3) = q at *
    generalize (i : ℕ) % (20 * L - 3) = r at *
    interval_cases q <;> fin_cases ν' <;> fin_cases a' <;>
      simp [layer_sideOut, layerSite, cornerSign, Prod.ext_iff] at h <;> omega
  · exfalso
    obtain ⟨hq, hr, hi⟩ := layer_single_decomp L hL i'
    rw [layerSite_inl] at h
    generalize (i' : ℕ) / (20 * L - 3) = q at *
    generalize (i' : ℕ) % (20 * L - 3) = r at *
    interval_cases q <;> fin_cases ν <;> fin_cases a <;>
      simp [layer_sideOut, layerSite, cornerSign, Prod.ext_iff] at h <;> omega
  · fin_cases ν <;> fin_cases a <;> fin_cases ν' <;> fin_cases a' <;>
      simp [layerSite, cornerSign, Prod.ext_iff] at h ⊢ <;> omega

/-- A site of the layer lies outside `cellSet L` and is adjacent to it. -/
private theorem layerSite_mem (L : ℕ) (hL : 1 ≤ L) (j : LayerIdx (80 * L - 12)) :
    layerSite L j ∉ cellSet L ∧ ∃ x ∈ cellSet L, planeAdj x (layerSite L j) := by
  refine ⟨?_, (layer_ex_adj L _).mpr ?_⟩
  · rw [layer_mem_cell]
    rcases j with i | ⟨ν, a⟩
    · obtain ⟨hq, hr, hi⟩ := layer_single_decomp L hL i
      rw [layerSite_inl]
      generalize (i : ℕ) / (20 * L - 3) = q at *
      generalize (i : ℕ) % (20 * L - 3) = r at *
      interval_cases q <;> simp [layer_sideOut]
    · fin_cases ν <;> fin_cases a <;> simp [layerSite, cornerSign]
  · rcases j with i | ⟨ν, a⟩
    · obtain ⟨hq, hr, hi⟩ := layer_single_decomp L hL i
      rw [layerSite_inl]
      generalize (i : ℕ) / (20 * L - 3) = q at *
      generalize (i : ℕ) % (20 * L - 3) = r at *
      interval_cases q <;> simp [layer_sideOut] <;> omega
    · fin_cases ν <;> fin_cases a <;> simp [layerSite, cornerSign] <;> omega

/-- Every point outside `cellSet L` with a neighbour in it is a site of the layer. -/
private theorem layerSite_surj (L : ℕ) (hL : 1 ≤ L) (y : Plane) (hy : y ∉ cellSet L)
    (hadj : ∃ x ∈ cellSet L, planeAdj x y) : ∃ j, layerSite L j = y := by
  rw [layer_mem_cell] at hy
  rw [layer_ex_adj] at hadj
  obtain ⟨y1, y2⟩ := y
  simp only at hy hadj
  rcases (by omega : y1 = 10 * L + 1 ∨ y1 = -(10 * (L : ℤ) + 1) ∨ y2 = 10 * L + 1 ∨
      y2 = -(10 * (L : ℤ) + 1) ∨ ((y1 = 10 * L ∨ y1 = -(10 * (L : ℤ))) ∧
        (y2 = 10 * L ∨ y2 = -(10 * (L : ℤ))))) with h | h | h | h | h
  · rcases (by omega : (-(10 * (L : ℤ) - 2) ≤ y2 ∧ y2 ≤ 10 * L - 2) ∨ y2 = 10 * L - 1 ∨
        y2 = -(10 * (L : ℤ) - 1)) with h2 | h2 | h2
    · obtain ⟨i, hi⟩ := layer_single_site L hL 0 (by norm_num) y2 h2
      exact ⟨Sum.inl i, by rw [hi]; simp [layer_sideOut, h]⟩
    · exact ⟨Sum.inr (0, 0), by simp [layerSite, cornerSign, h, h2]⟩
    · exact ⟨Sum.inr (3, 0), by simp [layerSite, cornerSign, h, h2]⟩
  · rcases (by omega : (-(10 * (L : ℤ) - 2) ≤ y2 ∧ y2 ≤ 10 * L - 2) ∨ y2 = 10 * L - 1 ∨
        y2 = -(10 * (L : ℤ) - 1)) with h2 | h2 | h2
    · obtain ⟨i, hi⟩ := layer_single_site L hL 2 (by norm_num) y2 h2
      exact ⟨Sum.inl i, by rw [hi]; simp [layer_sideOut, h]⟩
    · exact ⟨Sum.inr (1, 0), by simp [layerSite, cornerSign, h, h2]⟩
    · exact ⟨Sum.inr (2, 0), by simp [layerSite, cornerSign, h, h2]⟩
  · rcases (by omega : (-(10 * (L : ℤ) - 2) ≤ y1 ∧ y1 ≤ 10 * L - 2) ∨ y1 = 10 * L - 1 ∨
        y1 = -(10 * (L : ℤ) - 1)) with h1 | h1 | h1
    · obtain ⟨i, hi⟩ := layer_single_site L hL 1 (by norm_num) y1 h1
      exact ⟨Sum.inl i, by rw [hi]; simp [layer_sideOut, h]⟩
    · exact ⟨Sum.inr (0, 1), by simp [layerSite, cornerSign, h, h1]⟩
    · exact ⟨Sum.inr (1, 1), by simp [layerSite, cornerSign, h, h1]⟩
  · rcases (by omega : (-(10 * (L : ℤ) - 2) ≤ y1 ∧ y1 ≤ 10 * L - 2) ∨ y1 = 10 * L - 1 ∨
        y1 = -(10 * (L : ℤ) - 1)) with h1 | h1 | h1
    · obtain ⟨i, hi⟩ := layer_single_site L hL 3 (by norm_num) y1 h1
      exact ⟨Sum.inl i, by rw [hi]; simp [layer_sideOut, h]⟩
    · exact ⟨Sum.inr (3, 1), by simp [layerSite, cornerSign, h, h1]⟩
    · exact ⟨Sum.inr (2, 1), by simp [layerSite, cornerSign, h, h1]⟩
  · rcases h with ⟨h1 | h1, h2 | h2⟩
    · exact ⟨Sum.inr (0, 2), by simp [layerSite, cornerSign, h1, h2]⟩
    · exact ⟨Sum.inr (3, 2), by simp [layerSite, cornerSign, h1, h2]⟩
    · exact ⟨Sum.inr (1, 2), by simp [layerSite, cornerSign, h1, h2]⟩
    · exact ⟨Sum.inr (2, 2), by simp [layerSite, cornerSign, h1, h2]⟩

/-- `layerSite` enumerates the exterior neighbour layer of `cellSet L` without repetition. -/
theorem layerSite_spec (L : ℕ) (hL : 1 ≤ L) :
    Function.Injective (layerSite L) ∧
      Set.range (layerSite L) = {y | y ∉ cellSet L ∧ ∃ x ∈ cellSet L, planeAdj x y} := by
  refine ⟨layerSite_injective L hL, ?_⟩
  ext y
  simp only [Set.mem_range, Set.mem_ofPred_eq]
  exact ⟨fun ⟨j, hj⟩ => hj ▸ layerSite_mem L hL j, fun ⟨hy, hadj⟩ => layerSite_surj L hL y hy hadj⟩

/-- `N_b`: adjacency from the layer to the punctured cell. -/
def layerCoupling (L : ℕ) : Matrix (punctSet L) (LayerIdx (80 * L - 12)) ℝ :=
  fun x j => if planeAdj (x : Plane) (layerSite L j) then 1 else 0

/-- `N_b` on the retained coordinates of the adapted basis. -/
def retCoupling (L : ℕ) (fr : LayerFrame) : Matrix (punctSet L) (RetIdx (80 * L - 12)) ℝ :=
  layerCoupling L * Matrix.of fun p c => layerBasis (m := 80 * L - 12) fr p (Sum.inl c)

/-- The properties of `N_b : Π → ℝ^Z` used in §38.2: at most `80L` retained
coordinates, rows only on `Z`, singular values in `[1, √3]`. -/
structure IsLayerCoupling (L : ℕ) {κ : Type*} [Fintype κ] (N : Matrix (punctSet L) κ ℝ) :
    Prop where
  /-- `rank Π ≤ 80 L`. -/
  card_le : Fintype.card κ ≤ 80 * L
  /-- `N_b` has image in `Z`. -/
  rim : ∀ (x : punctSet L) (j : κ), (x : Plane) ∉ rimSet L → N x j = 0
  /-- `‖N_b u‖ ≥ ‖u‖`. -/
  lower : ∀ u : κ → ℝ, ∑ j, u j ^ 2 ≤ ∑ x, (N *ᵥ u) x ^ 2
  /-- `‖N_b u‖² ≤ 3 ‖u‖²`. -/
  upper : ∀ u : κ → ℝ, ∑ x, (N *ᵥ u) x ^ 2 ≤ 3 * ∑ j, u j ^ 2

/-- The point on side `q` of the cell at offset `o`. -/
def layer_sideIn (R : ℤ) : ℕ → ℤ → Plane
  | 0, o => (R, o)
  | 1, o => (o, R)
  | 2, o => (-R, o)
  | _, o => (o, -R)

/-- The point of the punctured cell at which a retained coordinate of the layer touches the
cell: the inner neighbour of a single, and the two cell points next to a corner triple. -/
def layer_port (L : ℕ) : RetIdx (80 * L - 12) → Plane
  | Sum.inl i => layer_sideIn (10 * L) ((i : ℕ) / (20 * L - 3))
      ((((i : ℕ) % (20 * L - 3) : ℕ) : ℤ) - (10 * L - 2))
  | Sum.inr (ν, j) => ![((cornerSign ν).1 * (10 * L), (cornerSign ν).2 * (10 * L - 1)),
      ((cornerSign ν).1 * (10 * L - 1), (cornerSign ν).2 * (10 * L))] j

/-- The layer sites adjacent to the point `layer_port L c`. -/
def layer_nbrs (L : ℕ) : RetIdx (80 * L - 12) → Finset (LayerIdx (80 * L - 12))
  | Sum.inl i => {Sum.inl i}
  | Sum.inr (ν, j) => {Sum.inr (ν, j.castSucc), Sum.inr (ν, 2)}

/-- The side and the offset of a single, for the site and the port. -/
private theorem layer_single_pts (L : ℕ) (hL : 1 ≤ L) (i : Fin (80 * L - 12)) :
    ∃ (q : ℕ) (o : ℤ), q < 4 ∧ -(10 * (L : ℤ) - 2) ≤ o ∧ o ≤ 10 * L - 2 ∧
      layerSite L (Sum.inl i) = layer_sideOut (10 * L) q o ∧
      layer_port L (Sum.inl i) = layer_sideIn (10 * L) q o := by
  obtain ⟨hq, hr, hi⟩ := layer_single_decomp L hL i
  exact ⟨(i : ℕ) / (20 * L - 3), (((i : ℕ) % (20 * L - 3) : ℕ) : ℤ) - (10 * L - 2), hq,
    by omega, by omega, layerSite_inl L i, rfl⟩

/-- Every port lies in the punctured cell. -/
private theorem layer_port_mem (L : ℕ) (hL : 1 ≤ L) (c : RetIdx (80 * L - 12)) :
    layer_port L c ∈ punctSet L := by
  rw [punctSet, Finset.mem_erase, layer_mem_cell]
  rcases c with i | ⟨ν, j⟩
  · obtain ⟨q, o, hq, ho1, ho2, -, hp⟩ := layer_single_pts L hL i
    rw [hp]
    interval_cases q <;> simp [layer_sideIn, Prod.ext_iff] <;> omega
  · fin_cases ν <;> fin_cases j <;> simp [layer_port, cornerSign, Prod.ext_iff] <;> omega

/-- The ports are pairwise distinct. -/
private theorem layer_port_injective (L : ℕ) (hL : 1 ≤ L) : Function.Injective (layer_port L) := by
  rintro (i | ⟨ν, j⟩) (i' | ⟨ν', j'⟩) h
  · obtain ⟨q, o, hq, ho1, ho2, hs, hp⟩ := layer_single_pts L hL i
    obtain ⟨q', o', hq', ho1', ho2', hs', hp'⟩ := layer_single_pts L hL i'
    rw [hp, hp'] at h
    have key : q = q' ∧ o = o' := by
      interval_cases q <;> interval_cases q' <;> simp [layer_sideIn, Prod.ext_iff] at h <;> omega
    obtain ⟨rfl, rfl⟩ := key
    have := layerSite_injective L hL (hs.trans hs'.symm)
    rw [Sum.inl.injEq] at this ⊢
    exact this
  · exfalso
    obtain ⟨q, o, hq, ho1, ho2, hs, hp⟩ := layer_single_pts L hL i
    rw [hp] at h
    interval_cases q <;> fin_cases ν' <;> fin_cases j' <;>
      simp [layer_sideIn, layer_port, cornerSign, Prod.ext_iff] at h <;> omega
  · exfalso
    obtain ⟨q, o, hq, ho1, ho2, hs, hp⟩ := layer_single_pts L hL i'
    rw [hp] at h
    interval_cases q <;> fin_cases ν <;> fin_cases j <;>
      simp [layer_sideIn, layer_port, cornerSign, Prod.ext_iff] at h <;> omega
  · fin_cases ν <;> fin_cases j <;> fin_cases ν' <;> fin_cases j' <;>
      simp [layer_port, cornerSign, Prod.ext_iff] at h ⊢ <;> omega

/-- The layer sites adjacent to a port are exactly those of `layer_nbrs`. -/
private theorem layer_adj_port (L : ℕ) (hL : 1 ≤ L) (c : RetIdx (80 * L - 12))
    (p : LayerIdx (80 * L - 12)) :
    planeAdj (layer_port L c) (layerSite L p) ↔ p ∈ layer_nbrs L c := by
  constructor
  · intro h
    rcases c with i | ⟨ν, j⟩ <;> rcases p with i' | ⟨ν', a'⟩
    · obtain ⟨q, o, hq, ho1, ho2, hs, hp⟩ := layer_single_pts L hL i
      obtain ⟨q', o', hq', ho1', ho2', hs', hp'⟩ := layer_single_pts L hL i'
      rw [hp, hs'] at h
      have key : q = q' ∧ o = o' := by
        unfold planeAdj at h
        interval_cases q <;> interval_cases q' <;> simp [layer_sideIn, layer_sideOut] at h <;> omega
      obtain ⟨rfl, rfl⟩ := key
      have := layerSite_injective L hL (hs.trans hs'.symm)
      simp [layer_nbrs, this]
    · exfalso
      obtain ⟨q, o, hq, ho1, ho2, hs, hp⟩ := layer_single_pts L hL i
      rw [hp] at h
      unfold planeAdj at h
      interval_cases q <;> fin_cases ν' <;> fin_cases a' <;>
        simp [layer_sideIn, layerSite, cornerSign] at h <;> omega
    · exfalso
      obtain ⟨q, o, hq, ho1, ho2, hs, hp⟩ := layer_single_pts L hL i'
      rw [hs] at h
      unfold planeAdj at h
      fin_cases ν <;> fin_cases j <;> interval_cases q <;>
        simp [layer_sideOut, layer_port, cornerSign] at h <;> omega
    · unfold planeAdj at h
      fin_cases ν <;> fin_cases j <;> fin_cases ν' <;> fin_cases a' <;>
        simp [layer_nbrs, layer_port, layerSite, cornerSign] at h ⊢ <;> omega
  · intro h
    rcases c with i | ⟨ν, j⟩
    · obtain ⟨q, o, hq, ho1, ho2, hs, hp⟩ := layer_single_pts L hL i
      simp only [layer_nbrs, Finset.mem_singleton] at h
      subst h
      rw [hs, hp]
      unfold planeAdj
      interval_cases q <;> simp [layer_sideIn, layer_sideOut]
    · fin_cases ν <;> fin_cases j <;>
        simp only [layer_nbrs, Finset.mem_insert, Finset.mem_singleton] at h <;>
        rcases h with rfl | rfl <;>
        simp [planeAdj, layer_port, layerSite, cornerSign]

/-- A point of the cell adjacent to a layer site is a port. -/
private theorem layer_port_of_adj (L : ℕ) (hL : 1 ≤ L) (x : Plane) (hx : x ∈ cellSet L)
    (p : LayerIdx (80 * L - 12)) (h : planeAdj x (layerSite L p)) :
    ∃ c, layer_port L c = x := by
  rw [layer_mem_cell] at hx
  unfold planeAdj at h
  rcases p with i | ⟨ν, a⟩
  · obtain ⟨q, o, hq, ho1, ho2, hs, hp⟩ := layer_single_pts L hL i
    refine ⟨Sum.inl i, ?_⟩
    rw [hp]
    rw [hs] at h
    obtain ⟨x1, x2⟩ := x
    interval_cases q <;> simp [layer_sideIn, layer_sideOut, Prod.ext_iff] at h hx ⊢ <;> omega
  · by_cases h0 : layer_port L (Sum.inr (ν, 0)) = x
    · exact ⟨_, h0⟩
    by_cases h1 : layer_port L (Sum.inr (ν, 1)) = x
    · exact ⟨_, h1⟩
    exfalso
    obtain ⟨x1, x2⟩ := x
    fin_cases ν <;> fin_cases a <;>
      simp [layer_port, layerSite, cornerSign, Prod.ext_iff] at h0 h1 h hx <;> omega

/-- `‖N_b w‖²` as a sum over the ports. -/
private theorem layer_coupling_sq (L : ℕ) (hL : 1 ≤ L) (w : LayerIdx (80 * L - 12) → ℝ) :
    ∑ x : punctSet L, (layerCoupling L *ᵥ w) x ^ 2 =
      ∑ c : RetIdx (80 * L - 12), (∑ p ∈ layer_nbrs L c, w p) ^ 2 := by
  set f : Plane → ℝ := fun x => (∑ p, if planeAdj x (layerSite L p) then w p else 0) ^ 2 with hf
  have h1 : ∑ x : punctSet L, (layerCoupling L *ᵥ w) x ^ 2 = ∑ x ∈ punctSet L, f x := by
    rw [← Finset.sum_coe_sort (punctSet L) f]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp [hf, Matrix.mulVec, dotProduct, layerCoupling, ite_mul]
  have hsub : Finset.univ.image (layer_port L) ⊆ punctSet L := by
    intro x hx
    obtain ⟨c, -, rfl⟩ := Finset.mem_image.mp hx
    exact layer_port_mem L hL c
  have h2 : ∑ x ∈ Finset.univ.image (layer_port L), f x = ∑ x ∈ punctSet L, f x := by
    refine Finset.sum_subset hsub fun x hx hxn => ?_
    have hz : (∑ p, if planeAdj x (layerSite L p) then w p else 0) = 0 := by
      refine Finset.sum_eq_zero fun p _ => ?_
      by_contra hne
      have hadj : planeAdj x (layerSite L p) := by
        by_contra hn
        exact hne (by simp [hn])
      obtain ⟨c, hc⟩ := layer_port_of_adj L hL x (Finset.mem_erase.mp hx).2 p hadj
      exact hxn (Finset.mem_image.mpr ⟨c, Finset.mem_univ _, hc⟩)
    simp only [hf]
    rw [hz]
    norm_num
  rw [h1, ← h2, Finset.sum_image (fun c _ c' _ h => layer_port_injective L hL h)]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [hf]
  congr 1
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext p
  simp [layer_adj_port L hL c p]

/-- In a corner triple, a cell point adjacent to the corner `(R, R)` is adjacent to exactly one
of the two other sites, §38.1.1. -/
private theorem layer_tri_adj (L : ℕ) (x : Plane) (hx : x ∈ cellSet L) (ν : Fin 4) :
    (if planeAdj x (layerSite L (Sum.inr (ν, 2))) then (1 : ℝ) else 0) =
      (if planeAdj x (layerSite L (Sum.inr (ν, 0))) then 1 else 0) +
        (if planeAdj x (layerSite L (Sum.inr (ν, 1))) then 1 else 0) := by
  rw [layer_mem_cell] at hx
  unfold planeAdj
  fin_cases ν <;> simp [layerSite, cornerSign] <;> split_ifs <;> first | omega | norm_num

/-- `n` annihilates the coupling in each triple. -/
private theorem layer_coupling_kernel (L : ℕ) (fr : LayerFrame) :
    layerCoupling L *
      (Matrix.of fun p ν => layerBasis (m := 80 * L - 12) fr p (Sum.inr ν)) = 0 := by
  ext x ν
  simp only [Matrix.mul_apply, Matrix.of_apply, Fintype.sum_sum_type, Fintype.sum_prod_type,
    layerBasis]
  simp [Fin.sum_univ_three, layerNormal]
  have h := layer_tri_adj L (x : Plane) (Finset.mem_of_mem_erase x.property) ν
  simp only [layerCoupling]
  rw [h]
  ring

/-- The rows of `N_b` outside the rim vanish. -/
private theorem layer_coupling_rim (L : ℕ) (hL : 1 ≤ L) (x : punctSet L)
    (hx : (x : Plane) ∉ rimSet L) (p : LayerIdx (80 * L - 12)) : layerCoupling L x p = 0 := by
  by_contra hne
  apply hx
  have hadj : planeAdj (x : Plane) (layerSite L p) := by
    by_contra hn
    exact hne (by simp [layerCoupling, hn])
  obtain ⟨hy, -⟩ := layerSite_mem L hL p
  have hxc := Finset.mem_of_mem_erase x.property
  rw [rimSet, Finset.mem_filter]
  refine ⟨hxc, ?_⟩
  rw [layer_mem_cell] at hxc hy
  unfold planeAdj at hadj
  simp only [planeDist, Prod.fst_zero, Prod.snd_zero, sub_zero]
  omega

/-- The sum over the ports, in terms of the singles and the corner triples. -/
private theorem layer_nbrs_sum (L : ℕ) (w : LayerIdx (80 * L - 12) → ℝ) :
    ∑ c : RetIdx (80 * L - 12), (∑ p ∈ layer_nbrs L c, w p) ^ 2 =
      (∑ i, w (Sum.inl i) ^ 2) + ∑ ν : Fin 4, ((w (Sum.inr (ν, 0)) + w (Sum.inr (ν, 2))) ^ 2 +
        (w (Sum.inr (ν, 1)) + w (Sum.inr (ν, 2))) ^ 2) := by
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  congr 1
  · simp [layer_nbrs]
  · refine Finset.sum_congr rfl fun ν _ => ?_
    simp [layer_nbrs, Fin.sum_univ_two]

/-- The squared norm of `w` in terms of the singles and the corner triples. -/
private theorem layer_sum_sq (L : ℕ) (w : LayerIdx (80 * L - 12) → ℝ) :
    ∑ p, w p ^ 2 = (∑ i, w (Sum.inl i) ^ 2) + ∑ ν : Fin 4,
      (w (Sum.inr (ν, 0)) ^ 2 + w (Sum.inr (ν, 1)) ^ 2 + w (Sum.inr (ν, 2)) ^ 2) := by
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp [Fin.sum_univ_three, add_assoc]

/-- `‖N_b w‖² = Σ_c ((E w)_c)²` for the retained coordinates, `‖w‖² = ‖u‖²`. -/
private theorem layer_ret_bounds (L : ℕ) (hL : 1 ≤ L) (fr : LayerFrame)
    (u : RetIdx (80 * L - 12) → ℝ) :
    ∑ j, u j ^ 2 ≤ ∑ x, (retCoupling L fr *ᵥ u) x ^ 2 ∧
      ∑ x, (retCoupling L fr *ᵥ u) x ^ 2 ≤ 3 * ∑ j, u j ^ 2 := by
  set w : LayerIdx (80 * L - 12) → ℝ :=
    (Matrix.of fun p c => layerBasis (m := 80 * L - 12) fr p (Sum.inl c)) *ᵥ u with hw
  have hret : retCoupling L fr *ᵥ u = layerCoupling L *ᵥ w := by
    rw [retCoupling, hw, Matrix.mulVec_mulVec]
  -- the norm of `w`
  have hW1 : ∑ p, w p ^ 2 = ∑ j, u j ^ 2 := by
    set u' : RetIdx (80 * L - 12) ⊕ Fin 4 → ℝ := Sum.elim u 0 with hu'
    have hB : layerBasis (m := 80 * L - 12) fr *ᵥ u' = w := by
      ext p
      simp [hw, hu', Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
    have h1 : ∑ p, w p ^ 2 = (layerBasis (m := 80 * L - 12) fr *ᵥ u') ⬝ᵥ
        (layerBasis (m := 80 * L - 12) fr *ᵥ u') := by
      rw [hB]
      simp [dotProduct, sq]
    rw [h1, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
      (layerBasis_orthogonal (m := 80 * L - 12) fr).1, Matrix.one_mulVec]
    simp [hu', dotProduct, Fintype.sum_sum_type, sq]
  have hwa : ∀ (ν : Fin 4) (a : Fin 3), w (Sum.inr (ν, a)) =
      fr.r ν 0 a * u (Sum.inr (ν, 0)) + fr.r ν 1 a * u (Sum.inr (ν, 1)) := by
    intro ν a
    simp [hw, Matrix.mulVec, dotProduct, layerBasis, Fintype.sum_sum_type, Fintype.sum_prod_type,
      Fin.sum_univ_two]
  -- `w` is orthogonal to `n`
  have hr : ∀ (ν : Fin 4) (j : Fin 2), fr.r ν j 2 = fr.r ν j 0 + fr.r ν j 1 := by
    intro ν j
    have h := fr.perp ν j
    have h3 : Real.sqrt 3 ≠ 0 := by positivity
    simp only [dotProduct, Fin.sum_univ_three, layerNormal] at h
    simp at h
    field_simp at h
    linarith
  have hW2 : ∀ ν : Fin 4, w (Sum.inr (ν, 2)) = w (Sum.inr (ν, 0)) + w (Sum.inr (ν, 1)) := by
    intro ν
    rw [hwa, hwa, hwa, hr ν 0, hr ν 1]
    ring
  have hQ : ∑ x, (retCoupling L fr *ᵥ u) x ^ 2 =
      (∑ i, w (Sum.inl i) ^ 2) + ∑ ν : Fin 4, ((w (Sum.inr (ν, 0)) + w (Sum.inr (ν, 2))) ^ 2 +
        (w (Sum.inr (ν, 1)) + w (Sum.inr (ν, 2))) ^ 2) := by
    rw [hret, layer_coupling_sq L hL, layer_nbrs_sum]
  rw [← hW1, hQ, layer_sum_sq]
  constructor
  · have h3 : ∑ ν : Fin 4, (w (Sum.inr (ν, 0)) ^ 2 + w (Sum.inr (ν, 1)) ^ 2 +
        w (Sum.inr (ν, 2)) ^ 2) ≤ ∑ ν : Fin 4, ((w (Sum.inr (ν, 0)) + w (Sum.inr (ν, 2))) ^ 2 +
          (w (Sum.inr (ν, 1)) + w (Sum.inr (ν, 2))) ^ 2) := by
      refine Finset.sum_le_sum fun ν _ => ?_
      rw [hW2 ν]
      nlinarith [sq_nonneg (w (Sum.inr (ν, 0)) + w (Sum.inr (ν, 1)))]
    linarith
  · have h0 : 0 ≤ ∑ i, w (Sum.inl i) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have h3 : ∑ ν : Fin 4, ((w (Sum.inr (ν, 0)) + w (Sum.inr (ν, 2))) ^ 2 +
        (w (Sum.inr (ν, 1)) + w (Sum.inr (ν, 2))) ^ 2) ≤ 3 * ∑ ν : Fin 4,
          (w (Sum.inr (ν, 0)) ^ 2 + w (Sum.inr (ν, 1)) ^ 2 + w (Sum.inr (ν, 2)) ^ 2) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun ν _ => ?_
      rw [hW2 ν]
      nlinarith [sq_nonneg (w (Sum.inr (ν, 0)) - w (Sum.inr (ν, 1)))]
    linarith

/-- `ker N_b = span {n_ν}` and the retained coupling satisfies `IsLayerCoupling`,
§38.1.1 at `R = 10L`. -/
theorem retCoupling_spec (L : ℕ) (hL : 1 ≤ L) (fr : LayerFrame) :
    layerCoupling L * (Matrix.of fun p ν => layerBasis (m := 80 * L - 12) fr p (Sum.inr ν)) = 0 ∧
      IsLayerCoupling L (retCoupling L fr) := by
  refine ⟨layer_coupling_kernel L fr, ?_, ?_, fun u => (layer_ret_bounds L hL fr u).1,
    fun u => (layer_ret_bounds L hL fr u).2⟩
  · simp only [RetIdx, Fintype.card_sum, Fintype.card_fin, Fintype.card_prod]
    omega
  · intro x j hx
    simp only [retCoupling, Matrix.mul_apply]
    exact Finset.sum_eq_zero fun p _ => by rw [layer_coupling_rim L hL x hx p, zero_mul]

/-! ### A frame -/

/-- The frame `r₁ = (1, -1, 0)/√2`, `r₂ = (1, 1, 2)/√6` in every triple. -/
def exFrame : LayerFrame where
  r := fun _ j => ![![1 / Real.sqrt 2, -1 / Real.sqrt 2, 0],
    ![1 / Real.sqrt 6, 1 / Real.sqrt 6, 2 / Real.sqrt 6]] j
  orthonormal := by
    intro ν j j'
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have h6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
    have h2' : Real.sqrt 2 ≠ 0 := by positivity
    have h6' : Real.sqrt 6 ≠ 0 := by positivity
    fin_cases j <;> fin_cases j' <;>
      simp [dotProduct, Fin.sum_univ_three] <;> field_simp <;> linarith
  perp := by
    intro ν j
    fin_cases j <;> simp [layerNormal, dotProduct, Fin.sum_univ_three] <;> ring

end Anderson2D.Boundary
