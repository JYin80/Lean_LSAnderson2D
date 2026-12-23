module

public import Anderson2D.Transmission.Resonant.Deform
public import Anderson2D.Transmission.Params

/-!
# The transmitted profile and the resonant cell, §37.4.4 and Lemma 25

At an admissible deformation with polynomial inverse bounds, the transmitted vector is
exponentially close to the deformed profile and the shell response is of size
`exp(-L^{1/10})`; Lemma 25: a resonant cell at small Gaussian cost, uniformly in the energy.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Complex
open scoped ENNReal NNReal

noncomputable section

namespace Anderson2D.Transmission.Resonant

open Anderson2D.Transmission

/-! ### Growth of powers against exponentials -/

/-- Eventually `K u^s ≤ e^{b u}`. -/
private theorem resonance_rpow_le_exp (s b K : ℝ) (hb : 0 < b) :
    ∃ U : ℝ, 1 ≤ U ∧ ∀ u : ℝ, U ≤ u → K * u ^ s ≤ Real.exp (b * u) := by
  have h := (isLittleO_rpow_exp_pos_mul_atTop s hb).bound
    (show (0 : ℝ) < 1 / (|K| + 1) by positivity)
  obtain ⟨U, hU⟩ := Filter.eventually_atTop.1 h
  refine ⟨max U 1, le_max_right _ _, fun u hu => ?_⟩
  have hu1 : 1 ≤ u := le_trans (le_max_right _ _) hu
  have h1 := hU u (le_trans (le_max_left _ _) hu)
  have hpos : 0 < u ^ s := Real.rpow_pos_of_pos (by linarith) s
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hpos, abs_of_pos (Real.exp_pos _)] at h1
  calc K * u ^ s ≤ (|K| + 1) * u ^ s :=
        mul_le_mul_of_nonneg_right (by linarith [le_abs_self K]) hpos.le
    _ ≤ (|K| + 1) * (1 / (|K| + 1) * Real.exp (b * u)) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = Real.exp (b * u) := by field_simp

/-- For large `L`, `K L^a ≤ e^{b L^{1/10}}`. -/
private theorem resonance_poly_le_exp (a b K : ℝ) (hb : 0 < b) :
    ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → K * (L : ℝ) ^ a ≤ Real.exp (b * (L : ℝ) ^ (1 / 10 : ℝ)) := by
  obtain ⟨U, hU1, hU⟩ := resonance_rpow_le_exp (10 * a) b K hb
  refine ⟨⌈U ^ 10⌉₊, fun L hL => ?_⟩
  have hLr : U ^ 10 ≤ (L : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast hL)
  have hL0 : 0 ≤ (L : ℝ) := by positivity
  have hu : U ≤ (L : ℝ) ^ (1 / 10 : ℝ) := by
    calc U = (U ^ 10) ^ (1 / 10 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
      _ ≤ (L : ℝ) ^ (1 / 10 : ℝ) := Real.rpow_le_rpow (by positivity) hLr (by norm_num)
  have := hU _ hu
  rwa [← Real.rpow_mul hL0, show 1 / 10 * (10 * a) = a by ring] at this

/-! ### Lattice geometry -/

/-- Membership in the core `C`, in coordinates. -/
private theorem resonance_mem_core (L : ℕ) (x : Plane) :
    x ∈ coreSet L ↔ x.1.natAbs ≤ L ∧ x.2.natAbs ≤ L := by
  simp only [coreSet, Finset.mem_product, Finset.mem_Icc]
  omega

/-- `|x|_∞` in coordinates. -/
private theorem resonance_planeDist (x : Plane) :
    planeDist x 0 = max x.1.natAbs x.2.natAbs := by
  simp [planeDist]

/-- Lattice adjacency in coordinates. -/
private theorem resonance_adj_iff (x y : Plane) : planeAdj x y ↔
    y = x + (1, 0) ∨ y = x - (1, 0) ∨ y = x + (0, 1) ∨ y = x - (0, 1) := by
  simp only [planeAdj, Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub]
  constructor <;> intro h <;> omega

/-- Adjacency is symmetric. -/
private theorem resonance_adj_symm (x y : Plane) (h : planeAdj x y) : planeAdj y x := by
  unfold planeAdj at h ⊢
  omega

/-- Points with both coordinates of modulus below `10 L` lie in `Ω`. -/
private theorem resonance_mem_cell (L : ℕ) (x : Plane) (h1 : x.1.natAbs + 1 ≤ 10 * L)
    (h2 : x.2.natAbs + 1 ≤ 10 * L) : x ∈ cellSet L := by
  simp only [cellSet, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  omega

/-- `C ⊆ Ω`. -/
private theorem resonance_core_sub (L : ℕ) (hL : 1 ≤ L) : coreSet L ⊆ cellSet L := by
  intro x hx
  rw [resonance_mem_core] at hx
  exact resonance_mem_cell L x (by omega) (by omega)

/-- Points with `|x|_∞ ≤ L + 1` lie in `Ω`. -/
private theorem resonance_dist_mem (L : ℕ) (hL : 1 ≤ L) (x : Plane) (h : planeDist x 0 ≤ L + 1) :
    x ∈ cellSet L := by
  rw [resonance_planeDist] at h
  exact resonance_mem_cell L x (by omega) (by omega)

/-- The four neighbours of a point with `|x|_∞ ≤ L + 1` lie in `Ω`, for `L ≥ 2`. -/
private theorem resonance_nbrs_cell (L : ℕ) (hL : 2 ≤ L) (x : Plane) (h : planeDist x 0 ≤ L + 1) :
    x + (1, 0) ∈ cellSet L ∧ x - (1, 0) ∈ cellSet L ∧ x + (0, 1) ∈ cellSet L ∧
      x - (0, 1) ∈ cellSet L := by
  rw [resonance_planeDist] at h
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · refine resonance_mem_cell L _ ?_ ?_ <;>
    simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub] <;> omega

/-- Edges across the boundary of `C`: two adjacent points are both in `C`, both outside, or one
at distance `L` inside and one at distance `L + 1` outside. -/
private theorem resonance_edge (L : ℕ) (x y : Plane) (hxy : planeAdj x y) :
    (y ∈ coreSet L ↔ x ∈ coreSet L) ∨
    (x ∈ coreSet L ∧ y ∉ coreSet L ∧ planeDist x 0 = L ∧ planeDist y 0 = L + 1) ∨
    (x ∉ coreSet L ∧ y ∈ coreSet L ∧ planeDist x 0 = L + 1 ∧ planeDist y 0 = L) := by
  unfold planeAdj at hxy
  by_cases hx : x ∈ coreSet L <;> by_cases hy : y ∈ coreSet L
  · exact Or.inl ⟨fun _ => hx, fun _ => hy⟩
  · refine Or.inr (Or.inl ⟨hx, hy, ?_, ?_⟩) <;>
    · rw [resonance_mem_core] at hx hy
      rw [resonance_planeDist]
      omega
  · refine Or.inr (Or.inr ⟨hx, hy, ?_, ?_⟩) <;>
    · rw [resonance_mem_core] at hx hy
      rw [resonance_planeDist]
      omega
  · exact Or.inl ⟨fun h => absurd h hy, fun h => absurd h hx⟩

/-- The neighbour sum as a sum over a finite set containing the four neighbours. -/
private theorem resonance_nbrSum_eq (S : Finset Plane) (h : Plane → ℝ) (x : Plane)
    (hS : x + (1, 0) ∈ S ∧ x - (1, 0) ∈ S ∧ x + (0, 1) ∈ S ∧ x - (0, 1) ∈ S) :
    ∑ y ∈ S, (if planeAdj x y then h y else 0) = nbrSum h x := by
  rw [← Finset.sum_filter]
  have hf : S.filter (planeAdj x) = {x + (1, 0), x - (1, 0), x + (0, 1), x - (0, 1)} := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, resonance_adj_iff]
    constructor
    · exact fun h => h.2
    · rintro (h | h | h | h) <;> subst h <;> simp [hS]
  rw [hf, Finset.sum_insert (by simp [Prod.ext_iff]; omega),
    Finset.sum_insert (by simp [Prod.ext_iff]),
    Finset.sum_insert (by simp [Prod.ext_iff]; omega), Finset.sum_singleton]
  unfold nbrSum
  ring

/-- A neighbour sum over a finite set outside of which the function vanishes. -/
private theorem resonance_sum_adj (S : Finset Plane) (h : Plane → ℝ)
    (hh : ∀ y, y ∉ S → h y = 0) (x : Plane) :
    ∑ y ∈ S, (if planeAdj x y then h y else 0) = nbrSum h x := by
  set N : Finset Plane := {x + (1, 0), x - (1, 0), x + (0, 1), x - (0, 1)} with hN
  have h1 : ∑ y ∈ S, (if planeAdj x y then h y else 0) =
      ∑ y ∈ S ∪ N, (if planeAdj x y then h y else 0) := by
    refine Finset.sum_subset Finset.subset_union_left fun y _ hy => ?_
    rw [ite_eq_right_iff]
    intro _
    exact hh y hy
  rw [h1]
  exact resonance_nbrSum_eq (S ∪ N) h x ⟨by simp [hN], by simp [hN], by simp [hN], by simp [hN]⟩

/-! ### Rows of the matrices -/

/-- `deform_ext` vanishes off `S`. -/
private theorem resonance_ext_out (S : Finset Plane) (u : S → ℝ) (x : Plane) (hx : x ∉ S) :
    deform_ext S u x = 0 := by
  simp [deform_ext, hx]

/-- `deform_ext` extends `u`. -/
private theorem resonance_ext_coe (S : Finset Plane) (u : S → ℝ) (x : S) :
    deform_ext S u x = u x := by
  simp [deform_ext]

/-- The row of `Adj_S + diag(d) - E` applied to `u`: the neighbour sum of the extension by zero
plus the diagonal term. -/
private theorem resonance_mulVec (S : Finset Plane) (d : S → ℝ) (E : ℝ) (u : S → ℝ) (x : S) :
    ((cellAdj S + Matrix.diagonal d - E • (1 : Matrix S S ℝ)) *ᵥ u) x =
      nbrSum (deform_ext S u) x + (d x - E) * u x := by
  have h1 : (cellAdj S *ᵥ u) x = nbrSum (deform_ext S u) x := by
    rw [← resonance_sum_adj S (deform_ext S u) (fun y hy => resonance_ext_out S u y hy) x,
      ← Finset.sum_coe_sort S]
    simp [mulVec, dotProduct, cellAdj, resonance_ext_coe]
  simp [Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, h1,
    mulVec_diagonal]
  ring

/-! ### The approximate solution and its residual -/

/-- The sum over the four neighbours of the indicator of a point is the indicator of adjacency
to that point. -/
private theorem resonance_nbr_point (a x : Plane) :
    nbrSum (fun y : Plane => if y = a then (1 : ℝ) else 0) x = if planeAdj x a then 1 else 0 := by
  unfold nbrSum planeAdj
  simp only [Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub]
  split_ifs <;> first | (norm_num; done) | (exfalso; omega)

/-- The sum over the four neighbours of the indicator of the root is the indicator of adjacency to
the root. -/
private theorem resonance_nbr_root (x : Plane) :
    nbrSum (fun y : Plane => if y = 0 then (1 : ℝ) else 0) x = if planeAdj x 0 then 1 else 0 :=
  resonance_nbr_point 0 x

/-- The profile on `C ∖ {0}`, extended by zero: the profile on `C` with the root removed. -/
private theorem resonance_nbr_erase (L : ℕ) (D : Plane → ℝ) (hD0 : D 0 = 1) (x : Plane) :
    nbrSum (fun y => if y ∈ (coreSet L).erase 0 then D y else 0) x =
      nbrSum (fun y => if y ∈ coreSet L then D y else 0) x - (if planeAdj x 0 then 1 else 0) := by
  rw [← resonance_nbr_root]
  unfold nbrSum
  have h : ∀ y : Plane, (if y ∈ (coreSet L).erase 0 then D y else 0) =
      (if y ∈ coreSet L then D y else 0) - (if y = 0 then (1 : ℝ) else 0) := by
    intro y
    by_cases hy : y = 0
    · subst hy
      simp [hD0, resonance_mem_core]
    · simp [hy, Finset.mem_erase]
  simp only [h]
  ring

/-- The extension by zero of the profile restricted to `J`. -/
private theorem resonance_ext_psi (L : ℕ) (hL : 1 ≤ L) (D : Plane → ℝ) :
    deform_ext (punctSet L) (fun x : punctSet L => if (x : Plane) ∈ coreSet L then D x else 0) =
      fun y => if y ∈ (coreSet L).erase 0 then D y else 0 := by
  funext y
  unfold deform_ext
  by_cases hy : y ∈ punctSet L
  · simp only [hy, dite_true]
    have hy0 : y ≠ 0 := (Finset.mem_erase.1 hy).1
    by_cases hc : y ∈ coreSet L <;> simp [hc, hy0, Finset.mem_erase]
  · simp only [hy, dite_false]
    by_cases hc : y ∈ (coreSet L).erase 0
    · exfalso
      apply hy
      rw [Finset.mem_erase] at hc
      exact Finset.mem_erase.2 ⟨hc.1, resonance_core_sub L hL hc.2⟩
    · simp [hc]

/-- The row of `A` applied to the profile cut off at the core boundary: the residual of the
nonroot equations (§37.4.4). -/
private theorem resonance_row_psi (L : ℕ) (hL : 1 ≤ L) (E : ℝ) (D v : Plane → ℝ)
    (hD0 : D 0 = 1) (hDne : ∀ x ∈ coreSet L, D x ≠ 0)
    (hv : ∀ x ∈ coreSet L, v x = E - nbrSum D x / D x) (x : punctSet L) :
    ((cellAdj (punctSet L) + Matrix.diagonal (fun y : punctSet L => v y) -
        E • (1 : Matrix (punctSet L) (punctSet L) ℝ)) *ᵥ
      (fun y : punctSet L => if (y : Plane) ∈ coreSet L then D y else 0)) x =
      (nbrSum (fun y => if y ∈ coreSet L then D y else 0) x -
        (if (x : Plane) ∈ coreSet L then nbrSum D x else 0)) - rootCol L x := by
  rw [resonance_mulVec, resonance_ext_psi L hL D, resonance_nbr_erase L D hD0]
  unfold rootCol
  by_cases hx : (x : Plane) ∈ coreSet L
  · have := hDne x hx
    simp only [hx, ite_true, hv x hx]
    field_simp
    ring
  · simp [hx]

/-- The solution `w = -A⁻¹ p` satisfies the nonroot equations: `A w = -p`. -/
private theorem resonance_solves {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ)
    (hA : IsUnit A.det) (p : ι → ℝ) : A *ᵥ (-(A⁻¹ *ᵥ p)) = -p := by
  rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hA, Matrix.one_mulVec]

/-- The row of `A₀` applied to `w - φ` on `C ∖ {0}`: the exterior neighbour sum of the shell part
of `w` plus the diagonal mismatch, §37.4.4. -/
private theorem resonance_row_diff (L : ℕ) (hL : 1 ≤ L) (E : ℝ) (D v v0 W : Plane → ℝ)
    (hD0 : D 0 = 1) (hDne : ∀ x ∈ coreSet L, D x ≠ 0) (hW0 : W 0 = 0)
    (hv0 : ∀ x ∈ coreSet L, v0 x =
      E - nbrSum (fun y => if y ∈ coreSet L then D y else 0) x / D x)
    (hW : ∀ x ∈ punctSet L, nbrSum W x + (v x - E) * W x = -(if planeAdj x 0 then 1 else 0))
    (x : (coreSet L).erase 0) :
    ((cellAdj ((coreSet L).erase 0) + Matrix.diagonal (fun y : (coreSet L).erase 0 => v0 y) -
        E • (1 : Matrix ((coreSet L).erase 0) ((coreSet L).erase 0) ℝ)) *ᵥ
      (fun y : (coreSet L).erase 0 => W y - D y)) x =
      -nbrSum (fun y => if y ∈ coreSet L then 0 else W y) x + (v0 x - v x) * W x := by
  rw [resonance_mulVec]
  have hxC : (x : Plane) ∈ coreSet L := (Finset.mem_erase.1 x.property).right
  have hxJ : (x : Plane) ∈ punctSet L :=
    Finset.mem_erase.2 ⟨(Finset.mem_erase.1 x.property).left, resonance_core_sub L hL hxC⟩
  have hext : deform_ext ((coreSet L).erase 0) (fun y : (coreSet L).erase 0 => W y - D y) =
      fun y => W y - (if y ∈ coreSet L then 0 else W y) -
        (if y ∈ (coreSet L).erase 0 then D y else 0) := by
    funext y
    unfold deform_ext
    by_cases hy : y ∈ (coreSet L).erase 0
    · have hyC := (Finset.mem_erase.1 hy).2
      simp [hy, hyC]
    · by_cases hyC : y ∈ coreSet L
      · have : y = 0 := by
          by_contra h0
          exact hy (Finset.mem_erase.2 ⟨h0, hyC⟩)
        subst this
        simp [hW0, hyC]
      · simp [hy, hyC]
  rw [hext]
  have hlin : nbrSum (fun y => W y - (if y ∈ coreSet L then 0 else W y) -
      (if y ∈ (coreSet L).erase 0 then D y else 0)) x =
      nbrSum W x - nbrSum (fun y => if y ∈ coreSet L then 0 else W y) x -
        nbrSum (fun y => if y ∈ (coreSet L).erase 0 then D y else 0) x := by
    unfold nbrSum; ring
  rw [hlin, resonance_nbr_erase L D hD0]
  have h1 := hW x hxJ
  have h2 := hDne x hxC
  have h3 : (v0 x - E) * D x = -nbrSum (fun y => if y ∈ coreSet L then D y else 0) x := by
    rw [hv0 x hxC]; field_simp; ring
  linear_combination h1 - h3

/-- A point `x` of the inner boundary of `C` has a neighbour `y` outside `C`, at distance `L + 1`,
whose only neighbour in `C` is `x`, §37.4.4. -/
private theorem resonance_rim (L : ℕ) (x : Plane) (hx : x ∈ coreSet L) (hxd : L ≤ planeDist x 0) :
    ∃ y : Plane, planeAdj y x ∧ y ∉ coreSet L ∧ planeDist y 0 = L + 1 ∧
      ∀ t : Plane, planeAdj y t → t ∈ coreSet L → t = x := by
  rw [resonance_mem_core] at hx
  rw [resonance_planeDist] at hxd
  have hcases : x.1 = L ∨ x.1 = -L ∨ x.2 = L ∨ x.2 = -L := by omega
  rcases hcases with h | h | h | h
  · refine ⟨x + (1, 0), ?_, ?_, ?_, ?_⟩
    · unfold planeAdj; simp
    · rw [resonance_mem_core]; simp only [Prod.fst_add, Prod.snd_add]; omega
    · rw [resonance_planeDist]; simp only [Prod.fst_add, Prod.snd_add]; omega
    · intro t ht htC
      rw [resonance_mem_core] at htC
      unfold planeAdj at ht
      simp only [Prod.fst_add, Prod.snd_add] at ht
      exact Prod.ext (by omega) (by omega)
  · refine ⟨x - (1, 0), ?_, ?_, ?_, ?_⟩
    · unfold planeAdj; simp
    · rw [resonance_mem_core]; simp only [Prod.fst_sub, Prod.snd_sub]; omega
    · rw [resonance_planeDist]; simp only [Prod.fst_sub, Prod.snd_sub]; omega
    · intro t ht htC
      rw [resonance_mem_core] at htC
      unfold planeAdj at ht
      simp only [Prod.fst_sub, Prod.snd_sub] at ht
      exact Prod.ext (by omega) (by omega)
  · refine ⟨x + (0, 1), ?_, ?_, ?_, ?_⟩
    · unfold planeAdj; simp
    · rw [resonance_mem_core]; simp only [Prod.fst_add, Prod.snd_add]; omega
    · rw [resonance_planeDist]; simp only [Prod.fst_add, Prod.snd_add]; omega
    · intro t ht htC
      rw [resonance_mem_core] at htC
      unfold planeAdj at ht
      simp only [Prod.fst_add, Prod.snd_add] at ht
      exact Prod.ext (by omega) (by omega)
  · refine ⟨x - (0, 1), ?_, ?_, ?_, ?_⟩
    · unfold planeAdj; simp
    · rw [resonance_mem_core]; simp only [Prod.fst_sub, Prod.snd_sub]; omega
    · rw [resonance_planeDist]; simp only [Prod.fst_sub, Prod.snd_sub]; omega
    · intro t ht htC
      rw [resonance_mem_core] at htC
      unfold planeAdj at ht
      simp only [Prod.fst_sub, Prod.snd_sub] at ht
      exact Prod.ext (by omega) (by omega)

/-! ### Sums over reindexed sets -/

/-- A sum of a nonnegative function along an injective map into `Ω` is at most the sum over `Ω`. -/
private theorem resonance_sum_comp_le (S Ω : Finset Plane) (g : Plane → Plane)
    (hg : Set.InjOn g S) (hmap : ∀ x ∈ S, g x ∈ Ω) (f : Plane → ℝ) (hf : ∀ y, 0 ≤ f y) :
    ∑ x ∈ S, f (g x) ≤ ∑ y ∈ Ω, f y := by
  rw [← Finset.sum_image hg]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun y hy => ?_) (fun y _ _ => hf y)
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
  exact hmap x hx

/-- `|a + b + c + d| ≤ |a| + |b| + |c| + |d|`. -/
private theorem resonance_abs4 (a b c d : ℝ) : |a + b + c + d| ≤ |a| + |b| + |c| + |d| := by
  have e1 := abs_add_le (a + b + c) d
  have e2 := abs_add_le (a + b) c
  have e3 := abs_add_le a b
  linarith

/-- `(a + b + c + d)² ≤ 4 (a² + b² + c² + d²)`. -/
private theorem resonance_sq4 (a b c d : ℝ) :
    (a + b + c + d) ^ 2 ≤ 4 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (a - d), sq_nonneg (b - c),
    sq_nonneg (b - d), sq_nonneg (c - d)]

/-- The sum over `S` of the squared neighbour sums along an injective map is at most `16` times
the sum of squares over `Ω`. -/
private theorem resonance_sum_nbr_sq (S Ω : Finset Plane) (g : Plane → Plane)
    (hg : Set.InjOn g S)
    (hS : ∀ x ∈ S, g x + (1, 0) ∈ Ω ∧ g x - (1, 0) ∈ Ω ∧ g x + (0, 1) ∈ Ω ∧ g x - (0, 1) ∈ Ω)
    (f : Plane → ℝ) :
    ∑ x ∈ S, nbrSum f (g x) ^ 2 ≤ 16 * ∑ y ∈ Ω, f y ^ 2 := by
  have h4 : ∀ x ∈ S, nbrSum f (g x) ^ 2 ≤ 4 * (f (g x + (1, 0)) ^ 2 + f (g x - (1, 0)) ^ 2 +
      f (g x + (0, 1)) ^ 2 + f (g x - (0, 1)) ^ 2) := fun x _ => resonance_sq4 _ _ _ _
  have hsh : ∀ e : Plane, (∀ x ∈ S, g x + e ∈ Ω) →
      ∑ x ∈ S, f (g x + e) ^ 2 ≤ ∑ y ∈ Ω, f y ^ 2 := by
    intro e he
    refine resonance_sum_comp_le S Ω (fun x => g x + e) ?_ he (fun y => f y ^ 2)
      (fun y => sq_nonneg _)
    intro x hx y hy hxy
    exact hg hx hy (add_right_cancel hxy)
  have hsh' : ∀ e : Plane, (∀ x ∈ S, g x - e ∈ Ω) →
      ∑ x ∈ S, f (g x - e) ^ 2 ≤ ∑ y ∈ Ω, f y ^ 2 := by
    intro e he
    refine resonance_sum_comp_le S Ω (fun x => g x - e) ?_ he (fun y => f y ^ 2)
      (fun y => sq_nonneg _)
    intro x hx y hy hxy
    exact hg hx hy (sub_left_inj.1 hxy)
  have e1 := hsh (1, 0) (fun x hx => (hS x hx).1)
  have e2 := hsh' (1, 0) (fun x hx => (hS x hx).2.1)
  have e3 := hsh (0, 1) (fun x hx => (hS x hx).2.2.1)
  have e4 := hsh' (0, 1) (fun x hx => (hS x hx).2.2.2)
  calc ∑ x ∈ S, nbrSum f (g x) ^ 2 ≤ ∑ x ∈ S, 4 * (f (g x + (1, 0)) ^ 2 + f (g x - (1, 0)) ^ 2 +
        f (g x + (0, 1)) ^ 2 + f (g x - (0, 1)) ^ 2) := Finset.sum_le_sum h4
    _ = 4 * ((∑ x ∈ S, f (g x + (1, 0)) ^ 2) + (∑ x ∈ S, f (g x - (1, 0)) ^ 2) +
        (∑ x ∈ S, f (g x + (0, 1)) ^ 2) + (∑ x ∈ S, f (g x - (0, 1)) ^ 2)) := by
        simp only [← Finset.mul_sum, Finset.sum_add_distrib]
    _ ≤ 16 * ∑ y ∈ Ω, f y ^ 2 := by linarith

/-- If `x ∈ C` is the only neighbour of `y` in `C`, the neighbour sum of the function cut off to
`C` at `y` is its value at `x`. -/
private theorem resonance_nbr_unique (L : ℕ) (f : Plane → ℝ) (y x : Plane)
    (hxy : planeAdj y x) (hx : x ∈ coreSet L)
    (huniq : ∀ t : Plane, planeAdj y t → t ∈ coreSet L → t = x) :
    nbrSum (fun t => if t ∈ coreSet L then f t else 0) y = f x := by
  have hc : ∀ t, planeAdj y t →
      (if t ∈ coreSet L then f t else 0) = f x * (if t = x then (1 : ℝ) else 0) := by
    intro t ht
    by_cases htx : t = x
    · subst htx; simp [hx]
    · have : t ∉ coreSet L := fun h => htx (huniq t ht h)
      simp [this, htx]
  have e : nbrSum (fun t => if t ∈ coreSet L then f t else 0) y =
      f x * nbrSum (fun t => if t = x then (1 : ℝ) else 0) y := by
    simp only [nbrSum]
    rw [hc (y + (1, 0)) (by rw [resonance_adj_iff]; simp),
      hc (y - (1, 0)) (by rw [resonance_adj_iff]; simp),
      hc (y + (0, 1)) (by rw [resonance_adj_iff]; simp),
      hc (y - (0, 1)) (by rw [resonance_adj_iff]; simp)]
    ring
  rw [e, resonance_nbr_point]
  simp [hxy]

/-- The solution on the inner boundary of the core is controlled by its shell part: the equation at
the exterior neighbour `y` of each boundary point `x` gives `w_x` in terms of the values of `w` on
the shell, §37.4.4. -/
private theorem resonance_zin (L : ℕ) (hL : 2 ≤ L) (E : ℝ) (v W : Plane → ℝ)
    (hvs : ∀ x ∈ punctSet L, x ∉ coreSet L → |v x - E| ≤ 5)
    (hW : ∀ x ∈ punctSet L, nbrSum W x + (v x - E) * W x = -(if planeAdj x 0 then 1 else 0)) :
    ∑ x ∈ ((coreSet L).erase 0).filter (fun x => L ≤ planeDist x 0), W x ^ 2 ≤
      82 * ∑ y ∈ cellSet L, (if y ∈ coreSet L then 0 else W y) ^ 2 := by
  set Zin := ((coreSet L).erase 0).filter (fun x => L ≤ planeDist x 0) with hZin
  have hex : ∀ x ∈ Zin, ∃ y : Plane, planeAdj y x ∧ y ∉ coreSet L ∧ planeDist y 0 = L + 1 ∧
      ∀ t : Plane, planeAdj y t → t ∈ coreSet L → t = x := by
    intro x hx
    rw [hZin, Finset.mem_filter, Finset.mem_erase] at hx
    exact resonance_rim L x hx.1.2 hx.2
  choose! Y hY1 hY2 hY3 hY4 using hex
  have hinj : Set.InjOn Y Zin := by
    intro x hx x' hx' h
    have hxC' : x' ∈ coreSet L := (Finset.mem_erase.1 (Finset.mem_filter.1 hx').1).2
    refine (hY4 x hx x' ?_ hxC').symm
    rw [h]
    exact hY1 x' hx'
  have hΩ : ∀ x ∈ Zin, Y x ∈ cellSet L := fun x hx =>
    resonance_dist_mem L (by omega) _ (by rw [hY3 x hx])
  set Ws : Plane → ℝ := fun y => if y ∈ coreSet L then 0 else W y with hWs
  have hpt : ∀ x ∈ Zin, W x ^ 2 ≤ 2 * nbrSum Ws (Y x) ^ 2 + 50 * Ws (Y x) ^ 2 := by
    intro x hx
    have hxC : x ∈ coreSet L := (Finset.mem_erase.1 (Finset.mem_filter.1 hx).1).2
    have hyC := hY2 x hx
    have hyJ : Y x ∈ punctSet L := by
      refine Finset.mem_erase.2 ⟨?_, hΩ x hx⟩
      rintro h0
      apply hyC
      rw [h0, resonance_mem_core]
      simp
    have hnotadj : ¬ planeAdj (Y x) 0 := by
      intro h
      apply hyC
      rw [resonance_mem_core]
      unfold planeAdj at h
      simp only [Prod.fst_zero, Prod.snd_zero, sub_zero] at h
      omega
    have h1 := hW (Y x) hyJ
    simp only [hnotadj, ↓reduceIte] at h1
    have hsplit : nbrSum W (Y x) = nbrSum Ws (Y x) +
        nbrSum (fun t => if t ∈ coreSet L then W t else 0) (Y x) := by
      unfold nbrSum
      simp only [hWs]
      split_ifs <;> ring
    rw [hsplit, resonance_nbr_unique L W (Y x) x (hY1 x hx) hxC (hY4 x hx)] at h1
    have h2 : Ws (Y x) = W (Y x) := by simp [hWs, hyC]
    have h3 : W x = -nbrSum Ws (Y x) - (v (Y x) - E) * Ws (Y x) := by
      rw [h2]; linarith
    have h4 : (v (Y x) - E) ^ 2 ≤ 25 := by
      have := hvs (Y x) hyJ hyC
      nlinarith [abs_nonneg (v (Y x) - E), sq_abs (v (Y x) - E)]
    rw [h3]
    nlinarith [sq_nonneg (nbrSum Ws (Y x) - (v (Y x) - E) * Ws (Y x)), sq_nonneg (Ws (Y x)),
      mul_le_mul_of_nonneg_right h4 (sq_nonneg (Ws (Y x)))]
  calc ∑ x ∈ Zin, W x ^ 2 ≤ ∑ x ∈ Zin, (2 * nbrSum Ws (Y x) ^ 2 + 50 * Ws (Y x) ^ 2) :=
        Finset.sum_le_sum hpt
    _ = 2 * (∑ x ∈ Zin, nbrSum Ws (Y x) ^ 2) + 50 * (∑ x ∈ Zin, Ws (Y x) ^ 2) := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    _ ≤ 82 * ∑ y ∈ cellSet L, Ws y ^ 2 := by
        have e1 := resonance_sum_nbr_sq Zin (cellSet L) Y hinj
          (fun x hx => resonance_nbrs_cell L hL (Y x) (by rw [hY3 x hx])) Ws
        have e2 : ∑ x ∈ Zin, Ws (Y x) ^ 2 ≤ ∑ y ∈ cellSet L, Ws y ^ 2 :=
          resonance_sum_comp_le Zin (cellSet L) Y hinj hΩ (fun y => Ws y ^ 2)
            (fun y => sq_nonneg _)
        linarith

/-! ### The boundary residual -/

/-- One boundary term: for adjacent `x`, `y`, the term `1_C(y) D_y - 1_C(x) D_y` vanishes unless the
edge crosses the boundary of `C`, where it is `±D_y`. -/
private theorem resonance_term (L : ℕ) (D : Plane → ℝ) (x y : Plane) (hxy : planeAdj x y) :
    ((if y ∈ coreSet L then D y else 0) - (if x ∈ coreSet L then D y else 0) = 0) ∨
    (x ∈ coreSet L ∧ y ∉ coreSet L ∧ planeDist x 0 = L ∧ planeDist y 0 = L + 1 ∧
      (if y ∈ coreSet L then D y else 0) - (if x ∈ coreSet L then D y else 0) = -D y) ∨
    (x ∉ coreSet L ∧ y ∈ coreSet L ∧ planeDist x 0 = L + 1 ∧ planeDist y 0 = L ∧
      (if y ∈ coreSet L then D y else 0) - (if x ∈ coreSet L then D y else 0) = D y) := by
  rcases resonance_edge L x y hxy with h | ⟨hx, hy, h1, h2⟩ | ⟨hx, hy, h1, h2⟩
  · left
    by_cases hy : y ∈ coreSet L
    · have hx : x ∈ coreSet L := h.1 hy
      simp [hx, hy]
    · have hx : x ∉ coreSet L := fun hx => hy (h.2 hx)
      simp [hx, hy]
  · right; left
    exact ⟨hx, hy, h1, h2, by simp [hx, hy]⟩
  · right; right
    exact ⟨hx, hy, h1, h2, by simp [hx, hy]⟩

/-- The four boundary terms of the residual at `x`. -/
private theorem resonance_res_eq (L : ℕ) (D : Plane → ℝ) (x : Plane) :
    nbrSum (fun y => if y ∈ coreSet L then D y else 0) x -
        (if x ∈ coreSet L then nbrSum D x else 0) =
      ((if x + (1, 0) ∈ coreSet L then D (x + (1, 0)) else 0) -
          (if x ∈ coreSet L then D (x + (1, 0)) else 0)) +
        ((if x - (1, 0) ∈ coreSet L then D (x - (1, 0)) else 0) -
          (if x ∈ coreSet L then D (x - (1, 0)) else 0)) +
        ((if x + (0, 1) ∈ coreSet L then D (x + (0, 1)) else 0) -
          (if x ∈ coreSet L then D (x + (0, 1)) else 0)) +
        ((if x - (0, 1) ∈ coreSet L then D (x - (0, 1)) else 0) -
          (if x ∈ coreSet L then D (x - (0, 1)) else 0)) := by
  simp only [nbrSum]
  split_ifs <;> ring

/-- The four neighbours of `x` are adjacent to it. -/
private theorem resonance_adj_nbrs (x : Plane) :
    planeAdj x (x + (1, 0)) ∧ planeAdj x (x - (1, 0)) ∧ planeAdj x (x + (0, 1)) ∧
      planeAdj x (x - (0, 1)) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [resonance_adj_iff] <;> simp

/-- The residual of the cut-off profile is at most `4 ε` in modulus when `D` is at most `ε` on
the two layers `L ≤ |y|_∞ ≤ L + 1`. -/
private theorem resonance_res_le (L : ℕ) (D : Plane → ℝ) (ε : ℝ) (hε : 0 ≤ ε)
    (hbd : ∀ y : Plane, L ≤ planeDist y 0 → planeDist y 0 ≤ L + 1 → |D y| ≤ ε) (x : Plane) :
    |nbrSum (fun y => if y ∈ coreSet L then D y else 0) x -
        (if x ∈ coreSet L then nbrSum D x else 0)| ≤ 4 * ε := by
  have hterm : ∀ y, planeAdj x y →
      |(if y ∈ coreSet L then D y else 0) - (if x ∈ coreSet L then D y else 0)| ≤ ε := by
    intro y hxy
    rcases resonance_term L D x y hxy with h | ⟨-, -, -, h2, h⟩ | ⟨-, -, -, h2, h⟩
    · rw [h, abs_zero]; exact hε
    · rw [h, abs_neg]; exact hbd y (by omega) (by omega)
    · rw [h]; exact hbd y (by omega) (by omega)
  obtain ⟨a1, a2, a3, a4⟩ := resonance_adj_nbrs x
  rw [resonance_res_eq]
  have := resonance_abs4 ((if x + (1, 0) ∈ coreSet L then D (x + (1, 0)) else 0) -
          (if x ∈ coreSet L then D (x + (1, 0)) else 0))
    ((if x - (1, 0) ∈ coreSet L then D (x - (1, 0)) else 0) -
          (if x ∈ coreSet L then D (x - (1, 0)) else 0))
    ((if x + (0, 1) ∈ coreSet L then D (x + (0, 1)) else 0) -
          (if x ∈ coreSet L then D (x + (0, 1)) else 0))
    ((if x - (0, 1) ∈ coreSet L then D (x - (0, 1)) else 0) -
          (if x ∈ coreSet L then D (x - (0, 1)) else 0))
  linarith [hterm _ a1, hterm _ a2, hterm _ a3, hterm _ a4]

/-- At a core point the boundary terms vanish away from the inner boundary and are at most
`Kr |D_x|` each on it. -/
private theorem resonance_res_core (L : ℕ) (D : Plane → ℝ) (Kr : ℝ) (hKr : 0 ≤ Kr) (x : Plane)
    (hx : x ∈ coreSet L)
    (hratio : ∀ y : Plane, planeAdj x y → planeDist y 0 ≤ L + 1 → |D y| ≤ Kr * |D x|) :
    (planeDist x 0 ≠ L → nbrSum (fun y => if y ∈ coreSet L then D y else 0) x -
        (if x ∈ coreSet L then nbrSum D x else 0) = 0) ∧
      |nbrSum (fun y => if y ∈ coreSet L then D y else 0) x -
        (if x ∈ coreSet L then nbrSum D x else 0)| ≤ 4 * Kr * |D x| := by
  have hz : ∀ y, planeAdj x y → planeDist x 0 ≠ L →
      (if y ∈ coreSet L then D y else 0) - (if x ∈ coreSet L then D y else 0) = 0 := by
    intro y hxy hne
    rcases resonance_term L D x y hxy with h | ⟨-, -, h1, -⟩ | ⟨h0, -⟩
    · exact h
    · exact absurd h1 hne
    · exact absurd hx h0
  have hl : ∀ y, planeAdj x y →
      |(if y ∈ coreSet L then D y else 0) - (if x ∈ coreSet L then D y else 0)| ≤
        Kr * |D x| := by
    intro y hxy
    rcases resonance_term L D x y hxy with h | ⟨-, -, h1, h2, h⟩ | ⟨h0, -⟩
    · rw [h, abs_zero]; exact mul_nonneg hKr (abs_nonneg _)
    · rw [h, abs_neg]; exact hratio y hxy (by omega)
    · exact absurd hx h0
  obtain ⟨a1, a2, a3, a4⟩ := resonance_adj_nbrs x
  refine ⟨fun hne => ?_, ?_⟩
  · rw [resonance_res_eq, hz _ a1 hne, hz _ a2 hne, hz _ a3 hne, hz _ a4 hne]
    ring
  · rw [resonance_res_eq]
    have := resonance_abs4 ((if x + (1, 0) ∈ coreSet L then D (x + (1, 0)) else 0) -
          (if x ∈ coreSet L then D (x + (1, 0)) else 0))
      ((if x - (1, 0) ∈ coreSet L then D (x - (1, 0)) else 0) -
          (if x ∈ coreSet L then D (x - (1, 0)) else 0))
      ((if x + (0, 1) ∈ coreSet L then D (x + (0, 1)) else 0) -
          (if x ∈ coreSet L then D (x + (0, 1)) else 0))
      ((if x - (0, 1) ∈ coreSet L then D (x - (0, 1)) else 0) -
          (if x ∈ coreSet L then D (x - (0, 1)) else 0))
    linarith [hl _ a1, hl _ a2, hl _ a3, hl _ a4]

/-- The lower-bound estimate of §37.4.4: the inner boundary values of the profile are controlled
by the shell part of the solution, through the inverse bound for `A₀`. -/
private theorem resonance_core_bound (L : ℕ) (hL : 2 ≤ L) (E : ℝ) (D v v0 W : Plane → ℝ)
    (Kr t : ℝ) (hKr : 0 ≤ Kr)
    (hD0 : D 0 = 1) (hDne : ∀ x ∈ coreSet L, D x ≠ 0) (hW0 : W 0 = 0)
    (hv : ∀ x ∈ coreSet L, v x = E - nbrSum D x / D x)
    (hv0 : ∀ x ∈ coreSet L, v0 x =
      E - nbrSum (fun y => if y ∈ coreSet L then D y else 0) x / D x)
    (hratio : ∀ x y : Plane, planeDist x 0 ≤ L + 1 → planeDist y 0 ≤ L + 1 → planeAdj x y →
      |D y| ≤ Kr * |D x|)
    (hvs : ∀ x ∈ punctSet L, x ∉ coreSet L → |v x - E| ≤ 5)
    (hW : ∀ x ∈ punctSet L, nbrSum W x + (v x - E) * W x = -(if planeAdj x 0 then 1 else 0))
    (A0 : Matrix ((coreSet L).erase 0) ((coreSet L).erase 0) ℝ)
    (hA0 : A0 = cellAdj ((coreSet L).erase 0) +
      Matrix.diagonal (fun y : (coreSet L).erase 0 => v0 y) -
        E • (1 : Matrix ((coreSet L).erase 0) ((coreSet L).erase 0) ℝ))
    (hU0 : IsUnit A0.det) (hInv0 : resOpLe A0⁻¹ t) :
    ∑ x ∈ ((coreSet L).erase 0).filter (fun x => L ≤ planeDist x 0), D x ^ 2 ≤
      (2 * t ^ 2 * (32 + 2624 * Kr ^ 2) + 164) *
        ∑ y ∈ cellSet L, (if y ∈ coreSet L then 0 else W y) ^ 2 := by
  set Zin := ((coreSet L).erase 0).filter (fun x => L ≤ planeDist x 0) with hZin
  set Ws : Plane → ℝ := fun y => if y ∈ coreSet L then 0 else W y with hWs
  set N := ∑ y ∈ cellSet L, Ws y ^ 2 with hN
  have hN0 : 0 ≤ N := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hZ := resonance_zin L hL E v W hvs hW
  set u' : ((coreSet L).erase 0) → ℝ := fun y => W y - D y with hu'
  set r' : ((coreSet L).erase 0) → ℝ := A0 *ᵥ u' with hr'
  have hrow : ∀ x : (coreSet L).erase 0, r' x = -nbrSum Ws x + (v0 x - v x) * W x := by
    intro x
    rw [hr', hA0]
    exact resonance_row_diff L (by omega) E D v v0 W hD0 hDne hW0 hv0 hW x
  have hu'eq : u' = A0⁻¹ *ᵥ r' := by
    rw [hr', Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A0 hU0, Matrix.one_mulVec]
  have hT : ∑ x : (coreSet L).erase 0, u' x ^ 2 ≤ t ^ 2 * ∑ x : (coreSet L).erase 0, r' x ^ 2 := by
    have := hInv0 r'
    rw [← hu'eq] at this
    simpa [Real.norm_eq_abs, sq_abs] using this
  -- the diagonal mismatch is supported on the inner boundary
  have hmis : ∀ x ∈ (coreSet L).erase 0, ((v0 x - v x) * W x) ^ 2 ≤
      16 * Kr ^ 2 * (if L ≤ planeDist x 0 then W x ^ 2 else 0) := by
    intro x hx
    have hxC : x ∈ coreSet L := (Finset.mem_erase.1 hx).2
    have hdx := hDne x hxC
    have hdist : planeDist x 0 ≤ L := by
      rw [resonance_mem_core] at hxC
      rw [resonance_planeDist]
      omega
    have hd : v0 x - v x = -((nbrSum (fun y => if y ∈ coreSet L then D y else 0) x -
        (if x ∈ coreSet L then nbrSum D x else 0)) / D x) := by
      rw [hv0 x hxC, hv x hxC]
      simp only [hxC, ite_true]
      field_simp
      ring
    have hcore := resonance_res_core L D Kr hKr x hxC
      (fun y hxy hy => hratio x y (by omega) hy hxy)
    rw [hd]
    by_cases hl : L ≤ planeDist x 0
    · simp only [hl, ite_true]
      have hq : |(nbrSum (fun y => if y ∈ coreSet L then D y else 0) x -
          (if x ∈ coreSet L then nbrSum D x else 0)) / D x| ≤ 4 * Kr := by
        rw [abs_div, div_le_iff₀ (abs_pos.2 hdx)]
        linarith [hcore.2]
      have hq2 : ((nbrSum (fun y => if y ∈ coreSet L then D y else 0) x -
          (if x ∈ coreSet L then nbrSum D x else 0)) / D x) ^ 2 ≤ 16 * Kr ^ 2 := by
        have := sq_le_sq' (by linarith [abs_le.1 hq]) (abs_le.1 hq).2
        nlinarith [sq_abs ((nbrSum (fun y => if y ∈ coreSet L then D y else 0) x -
          (if x ∈ coreSet L then nbrSum D x else 0)) / D x), abs_nonneg ((nbrSum
            (fun y => if y ∈ coreSet L then D y else 0) x -
          (if x ∈ coreSet L then nbrSum D x else 0)) / D x)]
      calc (-(_ / D x) * W x) ^ 2 = (_ / D x) ^ 2 * W x ^ 2 := by ring
        _ ≤ 16 * Kr ^ 2 * W x ^ 2 := mul_le_mul_of_nonneg_right hq2 (sq_nonneg _)
    · simp only [hl, ite_false]
      rw [hcore.1 (by omega)]
      simp
  have hr2 : ∑ x : (coreSet L).erase 0, r' x ^ 2 ≤ (32 + 2624 * Kr ^ 2) * N := by
    have h1 : ∑ x : (coreSet L).erase 0, r' x ^ 2 ≤ ∑ x : (coreSet L).erase 0,
        (2 * nbrSum Ws x ^ 2 +
          2 * (16 * Kr ^ 2 * (if L ≤ planeDist (x : Plane) 0 then W x ^ 2 else 0))) := by
      refine Finset.sum_le_sum fun x _ => ?_
      rw [hrow x]
      have := hmis x (Subtype.property x)
      nlinarith [sq_nonneg (nbrSum Ws x + (v0 x - v x) * W x)]
    refine le_trans h1 ?_
    rw [Finset.sum_coe_sort ((coreSet L).erase 0) (fun x => 2 * nbrSum Ws x ^ 2 +
      2 * (16 * Kr ^ 2 * (if L ≤ planeDist x 0 then W x ^ 2 else 0)))]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Finset.sum_filter]
    have e1 := resonance_sum_nbr_sq ((coreSet L).erase 0) (cellSet L) (fun x => x)
      (fun x _ y _ h => h)
      (fun x hx => resonance_nbrs_cell L hL x (by
        have hxC := (Finset.mem_erase.1 hx).2
        rw [resonance_mem_core] at hxC
        rw [resonance_planeDist]
        omega)) Ws
    have e2 : ∑ x ∈ ((coreSet L).erase 0).filter (fun x => L ≤ planeDist x 0), W x ^ 2 ≤
        82 * N := hZ
    have e3 : 0 ≤ Kr ^ 2 := sq_nonneg Kr
    nlinarith
  have hT' : ∑ x : (coreSet L).erase 0, u' x ^ 2 ≤ t ^ 2 * ((32 + 2624 * Kr ^ 2) * N) :=
    le_trans hT (mul_le_mul_of_nonneg_left hr2 (sq_nonneg t))
  have hT'' : ∑ x ∈ (coreSet L).erase 0, (W x - D x) ^ 2 ≤
      t ^ 2 * ((32 + 2624 * Kr ^ 2) * N) := by
    have := Finset.sum_coe_sort ((coreSet L).erase 0) (fun x => (W x - D x) ^ 2)
    simp only [hu'] at hT'
    linarith
  have hsub : ∑ x ∈ Zin, (W x - D x) ^ 2 ≤ ∑ x ∈ (coreSet L).erase 0, (W x - D x) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => sq_nonneg _)
  calc ∑ x ∈ Zin, D x ^ 2 ≤ ∑ x ∈ Zin, (2 * (W x - D x) ^ 2 + 2 * W x ^ 2) :=
        Finset.sum_le_sum fun x _ => by nlinarith [sq_nonneg (2 * W x - D x)]
    _ = 2 * (∑ x ∈ Zin, (W x - D x) ^ 2) + 2 * (∑ x ∈ Zin, W x ^ 2) := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    _ ≤ (2 * t ^ 2 * (32 + 2624 * Kr ^ 2) + 164) * N := by nlinarith

/-- `|Ω| ≤ 441 L²`. -/
private theorem resonance_card_cell (L : ℕ) (hL : 1 ≤ L) :
    ((cellSet L).card : ℝ) ≤ 441 * (L : ℝ) ^ 2 := by
  have h1 : (cellSet L).card ≤ (Finset.Icc (-(10 * L : ℤ)) (10 * L) ×ˢ
      Finset.Icc (-(10 * L : ℤ)) (10 * L)).card := Finset.card_filter_le _ _
  rw [Finset.card_product, Int.card_Icc] at h1
  have h2 : (10 * (L : ℤ) + 1 - -(10 * L)).toNat = 20 * L + 1 := by omega
  rw [h2] at h1
  have h3 : ((cellSet L).card : ℝ) ≤ ((20 * L + 1) * (20 * L + 1) : ℕ) := by exact_mod_cast h1
  push_cast at h3
  have : (1 : ℝ) ≤ L := by exact_mod_cast hL
  nlinarith

/-- Every point has at most four neighbours. -/
private theorem resonance_adj_count (S : Finset Plane) (y : Plane) (c : ℝ) (hc : 0 ≤ c) :
    ∑ x ∈ S, (if planeAdj x y then c else 0) ≤ 4 * c := by
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hsub : S.filter (fun x => planeAdj x y) ⊆
      {y + (1, 0), y - (1, 0), y + (0, 1), y - (0, 1)} := by
    intro x hx
    rw [Finset.mem_filter] at hx
    have := (resonance_adj_iff y x).mp (resonance_adj_symm x y hx.2)
    simp only [Finset.mem_insert, Finset.mem_singleton]
    exact this
  have hcard : (S.filter (fun x => planeAdj x y)).card ≤ 4 := by
    refine le_trans (Finset.card_le_card hsub) ?_
    refine le_trans (Finset.card_insert_le _ _) ?_
    refine le_trans (Nat.succ_le_succ (Finset.card_insert_le _ _)) ?_
    refine le_trans (Nat.succ_le_succ (Nat.succ_le_succ (Finset.card_insert_le _ _))) ?_
    simp
  have : ((S.filter (fun x => planeAdj x y)).card : ℝ) ≤ 4 := by exact_mod_cast hcard
  nlinarith

/-- The residual of the cut-off profile is `ρ`; if `D ≤ ε` on the two boundary layers, the solution
`w = -A⁻¹ p` differs from the cut-off profile in squared norm by at most `t² |Ω| 16 ε²`, where
`‖A⁻¹‖ ≤ t`, §37.4.4. -/
private theorem resonance_close (L : ℕ) (hL : 2 ≤ L) (E : ℝ) (D v : Plane → ℝ) (ε t : ℝ)
    (hε : 0 ≤ ε) (hD0 : D 0 = 1) (hDne : ∀ x ∈ coreSet L, D x ≠ 0)
    (hv : ∀ x ∈ coreSet L, v x = E - nbrSum D x / D x)
    (hbd : ∀ y : Plane, L ≤ planeDist y 0 → planeDist y 0 ≤ L + 1 → |D y| ≤ ε)
    (A : Matrix (punctSet L) (punctSet L) ℝ)
    (hA : A = cellAdj (punctSet L) + Matrix.diagonal (fun y : punctSet L => v y) -
      E • (1 : Matrix (punctSet L) (punctSet L) ℝ))
    (hU : IsUnit A.det) (hInv : resOpLe A⁻¹ t) :
    ∑ x : punctSet L, (-(A⁻¹ *ᵥ rootCol L) x -
        (if (x : Plane) ∈ coreSet L then D x else 0)) ^ 2 ≤
      t ^ 2 * (441 * (L : ℝ) ^ 2 * (16 * ε ^ 2)) := by
  set w : punctSet L → ℝ := -(A⁻¹ *ᵥ rootCol L) with hw
  set ψ : punctSet L → ℝ := fun x => if (x : Plane) ∈ coreSet L then D x else 0 with hψ
  set res : Plane → ℝ := fun x => nbrSum (fun y => if y ∈ coreSet L then D y else 0) x -
    (if x ∈ coreSet L then nbrSum D x else 0) with hres
  have hAw : A *ᵥ w = -rootCol L := resonance_solves A hU _
  have hAψ : ∀ x, (A *ᵥ ψ) x = res x - rootCol L x := by
    intro x
    rw [hA]
    exact resonance_row_psi L (by omega) E D v hD0 hDne hv x
  have hAu : A *ᵥ (w - ψ) = fun x : punctSet L => -res x := by
    funext x
    rw [Matrix.mulVec_sub, Pi.sub_apply, hAw, hAψ x]
    simp only [Pi.neg_apply]
    ring
  have hu : w - ψ = A⁻¹ *ᵥ (fun x : punctSet L => -res x) := by
    rw [← hAu, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A hU, Matrix.one_mulVec]
  have h1 := hInv (fun x : punctSet L => -res x)
  rw [← hu] at h1
  simp only [Real.norm_eq_abs, sq_abs, Pi.sub_apply] at h1
  have hres2 : ∀ x : punctSet L, res x ^ 2 ≤ 16 * ε ^ 2 := by
    intro x
    have := resonance_res_le L D ε hε hbd x
    have h4 : |res x| ≤ 4 * ε := this
    nlinarith [sq_abs (res x), abs_nonneg (res x)]
  have hcard : (Fintype.card (punctSet L) : ℝ) ≤ 441 * (L : ℝ) ^ 2 := by
    rw [Fintype.card_coe]
    refine le_trans ?_ (resonance_card_cell L (by omega))
    exact_mod_cast Finset.card_erase_le
  calc ∑ x : punctSet L, (-(A⁻¹ *ᵥ rootCol L) x -
        (if (x : Plane) ∈ coreSet L then D x else 0)) ^ 2
      = ∑ x : punctSet L, (w x - ψ x) ^ 2 := rfl
    _ ≤ t ^ 2 * ∑ x : punctSet L, (-res x) ^ 2 := h1
    _ ≤ t ^ 2 * ∑ x : punctSet L, 16 * ε ^ 2 := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => ?_) (sq_nonneg t)
        rw [neg_sq]
        exact hres2 x
    _ = t ^ 2 * ((Fintype.card (punctSet L) : ℝ) * (16 * ε ^ 2)) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ t ^ 2 * (441 * (L : ℝ) ^ 2 * (16 * ε ^ 2)) := by
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg t)
        exact mul_le_mul_of_nonneg_right hcard (by positivity)

/-! ### The calibrated root -/

/-- `pᵀ φ = Σ_{y ∼ 0} φ_y`: the root column against the cut-off profile is the neighbour sum of the
profile at the root. -/
private theorem resonance_dot_psi (L : ℕ) (hL : 1 ≤ L) (D : Plane → ℝ) (hD0 : D 0 = 1) :
    rootCol L ⬝ᵥ (fun x : punctSet L => if (x : Plane) ∈ coreSet L then D x else 0) =
      nbrSum D 0 := by
  have h1 : rootCol L ⬝ᵥ (fun x : punctSet L => if (x : Plane) ∈ coreSet L then D x else 0) =
      ∑ x ∈ punctSet L, (if planeAdj 0 x then
        (if x ∈ (coreSet L).erase 0 then D x else 0) else 0) := by
    unfold dotProduct
    rw [← Finset.sum_coe_sort (punctSet L)
      (fun x => if planeAdj 0 x then (if x ∈ (coreSet L).erase 0 then D x else 0) else 0)]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hx0 : (x : Plane) ≠ 0 := (Finset.mem_erase.1 x.property).left
    unfold rootCol
    by_cases hadj : planeAdj (x : Plane) 0
    · have hxC : (x : Plane) ∈ coreSet L := by
        rw [resonance_mem_core]
        unfold planeAdj at hadj
        simp only [Prod.fst_zero, Prod.snd_zero, sub_zero] at hadj
        omega
      simp [hadj, resonance_adj_symm _ _ hadj, hxC, hx0, Finset.mem_erase]
    · have : ¬ planeAdj 0 (x : Plane) := fun h => hadj (resonance_adj_symm _ _ h)
      simp [hadj, this]
  rw [h1, resonance_sum_adj (punctSet L) _ ?_ 0, resonance_nbr_erase L D hD0]
  · have h0 : ¬ planeAdj (0 : Plane) 0 := by unfold planeAdj; simp
    have hC : ∀ e : Plane, planeAdj 0 e → e ∈ coreSet L := by
      intro e he
      rw [resonance_mem_core]
      unfold planeAdj at he
      simp only [Prod.fst_zero, Prod.snd_zero, zero_sub, Int.natAbs_neg] at he
      omega
    have e : nbrSum (fun y => if y ∈ coreSet L then D y else 0) 0 = nbrSum D 0 := by
      simp only [nbrSum]
      obtain ⟨a1, a2, a3, a4⟩ := resonance_adj_nbrs (0 : Plane)
      simp only [hC _ a1, hC _ a2, hC _ a3, hC _ a4, ↓reduceIte]
    rw [e]
    simp [h0]
  · intro y hy
    have : y ∉ (coreSet L).erase 0 := fun h =>
      hy (Finset.mem_erase.2 ⟨(Finset.mem_erase.1 h).1,
        resonance_core_sub L hL (Finset.mem_erase.1 h).2⟩)
    simp [this]

/-- `(pᵀ u)² ≤ 4 ‖u‖²`. -/
private theorem resonance_dot_sq (L : ℕ) (u : punctSet L → ℝ) :
    (rootCol L ⬝ᵥ u) ^ 2 ≤ 4 * ∑ x, u x ^ 2 := by
  have h1 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (rootCol L) u
  have h2 : ∑ x : punctSet L, rootCol L x ^ 2 ≤ 4 := by
    have : ∑ x : punctSet L, rootCol L x ^ 2 =
        ∑ x ∈ punctSet L, (if planeAdj x 0 then (1 : ℝ) else 0) := by
      rw [← Finset.sum_coe_sort (punctSet L) (fun x => if planeAdj x 0 then (1 : ℝ) else 0)]
      refine Finset.sum_congr rfl fun x _ => ?_
      unfold rootCol
      split_ifs <;> norm_num
    rw [this]
    have := resonance_adj_count (punctSet L) 0 1 zero_le_one
    linarith
  unfold dotProduct
  have h3 : 0 ≤ ∑ x, u x ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  nlinarith

/-- The distance of the calibrated root to the potential value at the root is `pᵀ (φ - w)`,
§37.4.4. -/
private theorem resonance_root (L : ℕ) (hL : 2 ≤ L) (E : ℝ) (D v : Plane → ℝ) (hD0 : D 0 = 1)
    (hv0 : v 0 = E - nbrSum D 0 / D 0) (A : Matrix (punctSet L) (punctSet L) ℝ)
    (hA : A = cellMat L (fun x : punctSet L => v x) E) :
    calRoot L (fun x : punctSet L => v x) E - v 0 =
      -(rootCol L ⬝ᵥ (-(A⁻¹ *ᵥ rootCol L) -
        (fun x : punctSet L => if (x : Plane) ∈ coreSet L then D x else 0))) := by
  unfold calRoot
  rw [← hA, dotProduct_sub, resonance_dot_psi L (by omega) D hD0, dotProduct_neg, hv0, hD0]
  ring

/-! ### The deformed profile -/

/-- `f` at a nonnegative integer `n`. -/
private theorem resonance_signF_nat (E α : ℝ) (n : ℕ) :
    signF E α n = ∑ i ∈ Finset.range n, (-1 : ℝ) ^ (n - 1 - i) *
      Real.sign (carrier E α i * carrier E α (i + 1)) := by
  rw [signF, ite_eq_left (by positivity)]
  simp

/-- `f` at a nonpositive integer `-m`. -/
private theorem resonance_signF_neg_nat (E α : ℝ) (m : ℕ) :
    signF E α (-(m : ℤ)) = ∑ i ∈ Finset.range m, (-1 : ℝ) ^ (m - 1 - i) *
      Real.sign (carrier E α (-(i : ℤ) - 1) * carrier E α (-(i : ℤ))) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [signF]
  · rw [signF, ite_eq_right (by omega)]
    simp

/-- A finite alternating sum of signs has modulus at most its length. -/
private theorem resonance_abs_alt_le (n : ℕ) (a : ℕ → ℝ) :
    |∑ i ∈ Finset.range n, (-1 : ℝ) ^ (n - 1 - i) * Real.sign (a i)| ≤ n := by
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  have h : ∀ i ∈ Finset.range n, |(-1 : ℝ) ^ (n - 1 - i) * Real.sign (a i)| ≤ 1 := by
    intro i _
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    rcases Real.sign_apply_eq (a i) with h | h | h <;> rw [h] <;> norm_num
  refine le_trans (Finset.sum_le_sum h) ?_
  simp

/-- `|f_j| ≤ |j|`. -/
private theorem resonance_signF_abs_le (E α : ℝ) (j : ℤ) : |signF E α j| ≤ |(j : ℝ)| := by
  rcases le_or_gt 0 j with hj | hj
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hj
    rw [resonance_signF_nat]
    simpa using resonance_abs_alt_le n (fun i => carrier E α i * carrier E α (i + 1))
  · obtain ⟨m, hm⟩ : ∃ m : ℕ, j = -(m : ℤ) := ⟨(-j).toNat, by omega⟩
    subst hm
    rw [resonance_signF_neg_nat]
    simpa using
      resonance_abs_alt_le m (fun i => carrier E α (-(i : ℤ) - 1) * carrier E α (-(i : ℤ)))

/-- `1/2 ≤ e^w ≤ 2` for `|w| ≤ 1/2`. -/
private theorem resonance_exp_bounds (w : ℝ) (hw : |w| ≤ 1 / 2) :
    1 / 2 ≤ Real.exp w ∧ Real.exp w ≤ 2 := by
  rw [abs_le] at hw
  have h1 := Real.add_one_le_exp w
  have h2 := Real.add_one_le_exp (-w)
  have h3 : Real.exp w * Real.exp (-w) = 1 := by rw [← Real.exp_add]; simp
  have h4 := Real.exp_pos w
  constructor
  · linarith
  · nlinarith

/-- For `|z| ≤ L^{-12}` and `|x|_∞ ≤ L + 1`, `e^{z f_t}` lies in `[1/2, 2]`. -/
private theorem resonance_exp_factor (L : ℕ) (hL : 2 ≤ L) (E α z : ℝ)
    (hz : |z| ≤ ((L : ℝ) ^ 12)⁻¹) (x : Plane) (hx : planeDist x 0 ≤ L + 1) :
    1 / 2 ≤ Real.exp (z * signF E α (x.1 + x.2)) ∧
      Real.exp (z * signF E α (x.1 + x.2)) ≤ 2 := by
  apply resonance_exp_bounds
  have hLr : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hLpos : (0 : ℝ) < L := by linarith
  have h1 := resonance_signF_abs_le E α (x.1 + x.2)
  have h2 : |((x.1 + x.2 : ℤ) : ℝ)| ≤ 2 * L + 2 := by
    rw [resonance_planeDist] at hx
    have : |x.1 + x.2| ≤ 2 * (L : ℤ) + 2 := by rw [abs_le]; omega
    exact_mod_cast this
  have h12 : 10 * (L : ℝ) ≤ (L : ℝ) ^ 12 := by
    have h : (2 : ℝ) ^ 11 ≤ (L : ℝ) ^ 11 := pow_le_pow_left₀ (by norm_num) hLr 11
    have : (L : ℝ) ^ 12 = (L : ℝ) * (L : ℝ) ^ 11 := by ring
    rw [this]
    nlinarith
  have hpos : (0 : ℝ) < (L : ℝ) ^ 12 := by positivity
  rw [abs_mul]
  calc |z| * |signF E α (x.1 + x.2)| ≤ ((L : ℝ) ^ 12)⁻¹ * (5 * L) :=
        mul_le_mul hz (by linarith) (abs_nonneg _) (by positivity)
    _ = 5 * L / (L : ℝ) ^ 12 := by ring
    _ ≤ 1 / 2 := by
        rw [div_le_iff₀ hpos]
        nlinarith

/-- `φ_0 = 1` at the root. -/
private theorem resonance_profile_zero (B E α : ℝ) (hs : carrier E α 0 ≠ 0) :
    profile B E α 0 = 1 := by
  have hg : carrierG E α 0 = 0 := by simp [carrierG]
  have hr : profR B E α 0 = B := by simp [profR, hg]
  rw [profile, hr]
  simp only [Prod.fst_zero, Prod.snd_zero, add_zero]
  exact div_self (mul_ne_zero hs (Real.exp_pos _).ne')

/-- The deformed profile is `1` at the root and within a factor two of the profile on
`|x|_∞ ≤ L + 1`. -/
private theorem resonance_defProfile (L : ℕ) (hL : 2 ≤ L) (B E α z : ℝ)
    (hs : carrier E α 0 ≠ 0) (hz : |z| ≤ ((L : ℝ) ^ 12)⁻¹) :
    defProfile B E α z 0 = 1 ∧ ∀ x : Plane, planeDist x 0 ≤ L + 1 →
      |defProfile B E α z x| ≤ 2 * |profile B E α x| ∧
        |profile B E α x| ≤ 2 * |defProfile B E α z x| := by
  refine ⟨?_, fun x hx => ?_⟩
  · have h0 : signF E α (((0 : Plane).1 + (0 : Plane).2 : ℤ)) = 0 := by simp [signF]
    simp only [defProfile, h0, mul_zero, Real.exp_zero, mul_one]
    exact resonance_profile_zero B E α hs
  · have hex := resonance_exp_factor L hL E α z hz x hx
    simp only [defProfile, abs_mul, abs_of_pos (Real.exp_pos _)]
    have h0 := abs_nonneg (profile B E α x)
    constructor
    · have := mul_le_mul_of_nonneg_left hex.2 h0
      linarith
    · have := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ 2 * Real.exp
        (z * signF E α (x.1 + x.2)) by linarith [hex.1]) h0
      linarith

/-- The inverse bound is monotone in the bound. -/
private theorem resonance_resOpLe_mono {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) (t t' : ℝ)
    (ht : 0 ≤ t) (htt : t ≤ t') (h : resOpLe A t) : resOpLe A t' := by
  intro u
  refine le_trans (h u) ?_
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht htt 2)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- The final algebra of the lower bound: from `(φ_{LL})² ≤ ‖φ_Z‖² ≤ K' N`, `K' ≤ K La` and
`4 K La ≤ e^{2X}` one gets `(e^{-(Cp+1) X})² ≤ N`. -/
private theorem resonance_lower_alg (Cp X K3 La K3' S1 Nn : ℝ) (hNn0 : 0 ≤ Nn)
    (hD2 : (1 / 2 * Real.exp (-(Cp * X))) ^ 2 ≤ S1) (hZ : S1 ≤ K3' * Nn)
    (hK : K3' ≤ K3 * La) (hP : 4 * K3 * La ≤ Real.exp (2 * X)) :
    Real.exp (-((Cp + 1) * X)) ^ 2 ≤ Nn := by
  have hK3 : K3' * Nn ≤ K3 * La * Nn := mul_le_mul_of_nonneg_right hK hNn0
  have h1 : Real.exp (-(Cp * X)) ^ 2 ≤ Real.exp (2 * X) * Nn := by
    calc Real.exp (-(Cp * X)) ^ 2 = 4 * (1 / 2 * Real.exp (-(Cp * X))) ^ 2 := by ring
      _ ≤ 4 * (K3 * La * Nn) := by linarith
      _ = (4 * K3 * La) * Nn := by ring
      _ ≤ Real.exp (2 * X) * Nn := mul_le_mul_of_nonneg_right hP hNn0
  have e : Real.exp (-((Cp + 1) * X)) ^ 2 = Real.exp (-(Cp * X)) ^ 2 * Real.exp (-(2 * X)) := by
    rw [sq, sq, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  have e2 : Real.exp (2 * X) * Real.exp (-(2 * X)) = 1 := by
    rw [← Real.exp_add]; simp
  rw [e]
  calc Real.exp (-(Cp * X)) ^ 2 * Real.exp (-(2 * X))
      ≤ (Real.exp (2 * X) * Nn) * Real.exp (-(2 * X)) :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ = (Real.exp (2 * X) * Real.exp (-(2 * X))) * Nn := by ring
    _ = Nn := by rw [e2, one_mul]

/-! ### The transmitted profile -/

/-- §37.4.4: at any admissible `z` with polynomial inverse bounds, `w = -A(z)⁻¹ p` is
exponentially close to the profile, the calibrated root is exponentially close to `v_0(z)`, and
`ε_c` lies between `e^{-C L^{1/10}}` and `e^{-c L^{1/10}}`. -/
theorem transmitted_profile (κ c₁ c₀ C₃ : ℝ) (hκ : 0 < κ) (hc₁ : 0 < c₁) (hc₀ : 0 < c₀) :
    ∃ C c : ℝ, ∃ L₀ : ℕ, 0 < c ∧ ∀ L : ℕ, L₀ ≤ L → ∀ B E α z : ℝ, 1 ≤ B →
      B ≤ (L : ℝ) ^ (3 / 4 : ℝ) → |E| ≤ 4 - κ / 2 → GoodPhase c₁ c₀ L E α →
      |z| ≤ (L : ℝ) ^ (-(12 : ℝ)) →
      IsUnit (defMat L B E α z).det → resOpLe (defMat L B E α z)⁻¹ ((L : ℝ) ^ C₃) →
      IsUnit (defMatCore L B E α z).det →
      resOpLe (defMatCore L B E α z)⁻¹ ((L : ℝ) ^ C₃) →
      ∑ x : punctSet L, (-((defMat L B E α z)⁻¹ *ᵥ rootCol L) x -
          (if (x : Plane) ∈ coreSet L then defProfile B E α z x else 0)) ^ 2 ≤
        Real.exp (-(c * (L : ℝ) ^ (1 / 10 : ℝ))) ∧
      |calRoot L (fun x => defPot L B E α z x) E - defPot L B E α z 0| ≤
        Real.exp (-(c * (L : ℝ) ^ (1 / 10 : ℝ))) ∧
      Real.exp (-(C * (L : ℝ) ^ (1 / 10 : ℝ))) ≤ shellResp L (fun x => defPot L B E α z x) E ∧
      shellResp L (fun x => defPot L B E α z x) E ≤ Real.exp (-(c * (L : ℝ) ^ (1 / 10 : ℝ))) := by
  obtain ⟨Cp, cp, Lp, hcp, hprof⟩ := profile_bounds κ c₁ c₀ hκ hc₁ hc₀
  have hCq : 0 ≤ max Cp 0 := le_max_right _ _
  obtain ⟨L1, hP1⟩ := resonance_poly_le_exp (2 * max C₃ 0 + 2) (3 / 2 * cp) 112896 (by positivity)
  obtain ⟨L2, hP2⟩ := resonance_poly_le_exp (2 * max C₃ 0 + 2) 2
    (4 * (228 + 83968 * (max Cp 0) ^ 2)) (by norm_num)
  refine ⟨Cp + 1, cp / 4, max (max Lp L1) (max L2 2), by positivity, ?_⟩
  intro L hL B E α z hB1 hBL hE hgood hz hU hInv hU0 hInv0
  have hLp : Lp ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hL
  have hL1' : L1 ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hL
  have hL2' : L2 ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL
  have hL2 : 2 ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hL
  have hLr : (2 : ℝ) ≤ L := by exact_mod_cast hL2
  have hLpos : (0 : ℝ) < L := by linarith
  have hL1r : (1 : ℝ) ≤ L := by linarith
  obtain ⟨-, -, hφ, hrat, hbdry, hcorner⟩ := hprof L hLp B E α hB1 hBL hE hgood
  have hh : (L : ℝ) ^ (-(12 : ℝ)) = ((L : ℝ) ^ 12)⁻¹ := by
    rw [Real.rpow_neg hLpos.le, show (12 : ℝ) = ((12 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [hh] at hz
  have hs0 : carrier E α 0 ≠ 0 := by
    obtain ⟨-, hsj, -, -⟩ := hgood
    have h := hsj 0 (by rw [abs_zero]; omega)
    intro h0
    rw [h0, abs_zero] at h
    have : 0 < c₁ / L := by positivity
    linarith
  obtain ⟨hD0, hDle⟩ := resonance_defProfile L hL2 B E α z hs0 hz
  set D := defProfile B E α z with hD
  have hcd : ∀ x ∈ coreSet L, planeDist x 0 ≤ L + 1 := by
    intro x hx
    rw [resonance_mem_core] at hx
    rw [resonance_planeDist]
    omega
  have hDne : ∀ x, planeDist x 0 ≤ L + 1 → D x ≠ 0 := by
    intro x hx h0
    have h1 := (hDle x hx).2
    rw [h0, abs_zero, mul_zero] at h1
    exact hφ x hx (abs_nonpos_iff.1 h1)
  have hratioD : ∀ x y : Plane, planeDist x 0 ≤ L + 1 → planeDist y 0 ≤ L + 1 → planeAdj x y →
      |D y| ≤ (4 * max Cp 0 * L) * |D x| := by
    intro x y hx hy hxy
    have h1 := (hDle y hy).1
    have h2 := hrat x y hx hy hxy
    have h3 := (hDle x hx).2
    have hq : Cp * L * |profile B E α x| ≤ max Cp 0 * L * |profile B E α x| :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hLpos.le)
        (abs_nonneg _)
    have hq2 : max Cp 0 * L * |profile B E α x| ≤ max Cp 0 * L * (2 * |D x|) :=
      mul_le_mul_of_nonneg_left h3 (by positivity)
    calc |D y| ≤ 2 * |profile B E α y| := h1
      _ ≤ 2 * (max Cp 0 * L * (2 * |D x|)) := by linarith
      _ = (4 * max Cp 0 * L) * |D x| := by ring
  have hbdD : ∀ y : Plane, L ≤ planeDist y 0 → planeDist y 0 ≤ L + 1 →
      |D y| ≤ 2 * Real.exp (-(cp * (L : ℝ) ^ (1 / 10 : ℝ))) := by
    intro y h1 h2
    have := (hDle y h2).1
    have := hbdry y h1 h2
    linarith
  have hLL : planeDist (((L : ℤ), (L : ℤ)) : Plane) 0 = L := by
    rw [resonance_planeDist]; simp
  have hcornerD : 1 / 2 * Real.exp (-(Cp * (L : ℝ) ^ (1 / 10 : ℝ))) ≤ |D ((L : ℤ), (L : ℤ))| := by
    have h1 := (hDle ((L : ℤ), (L : ℤ)) (by rw [hLL]; omega)).2
    linarith [hcorner]
  have hv : ∀ x ∈ coreSet L, defPot L B E α z x = E - nbrSum D x / D x := by
    intro x hx
    simp only [defPot, hx, ↓reduceIte]
    rfl
  have hv0 : ∀ x ∈ coreSet L, defPotCore L B E α z x =
      E - nbrSum (fun y => if y ∈ coreSet L then D y else 0) x / D x := fun x _ => rfl
  have hvs : ∀ x ∈ punctSet L, x ∉ coreSet L → |defPot L B E α z x - E| ≤ 5 := by
    intro x _ hxC
    have hLz : (L : ℝ) ^ 6 * |z| ≤ 1 := by
      calc (L : ℝ) ^ 6 * |z| ≤ (L : ℝ) ^ 6 * ((L : ℝ) ^ 12)⁻¹ :=
            mul_le_mul_of_nonneg_left hz (by positivity)
        _ ≤ 1 := by
            rw [← div_eq_mul_inv, div_le_one (by positivity)]
            exact pow_le_pow_right₀ hL1r (by norm_num)
    have hE4 : |E| ≤ 4 := by linarith
    simp only [defPot, hxC, ↓reduceIte]
    calc |-((L : ℝ) ^ 6 * z) - E| ≤ |-((L : ℝ) ^ 6 * z)| + |E| := abs_sub _ _
      _ = (L : ℝ) ^ 6 * |z| + |E| := by rw [abs_neg, abs_mul, abs_of_pos (by positivity)]
      _ ≤ 5 := by linarith
  have hpow : ((L : ℝ) ^ (max C₃ 0)) ^ 2 * (L : ℝ) ^ 2 = (L : ℝ) ^ (2 * max C₃ 0 + 2) := by
    rw [← Real.rpow_natCast ((L : ℝ) ^ (max C₃ 0)) 2, ← Real.rpow_natCast (L : ℝ) 2,
      ← Real.rpow_mul hLpos.le, ← Real.rpow_add hLpos]
    congr 1
    push_cast
    ring
  have hpow1 : 1 ≤ (L : ℝ) ^ (2 * max C₃ 0 + 2) :=
    Real.one_le_rpow hL1r (by have := le_max_right C₃ 0; linarith)
  set θ : ℝ := cp * (L : ℝ) ^ (1 / 10 : ℝ) with hθ
  have hθ0 : 0 ≤ θ := by positivity
  have hC3 : (L : ℝ) ^ C₃ ≤ (L : ℝ) ^ (max C₃ 0) :=
    Real.rpow_le_rpow_of_exponent_le hL1r (le_max_left _ _)
  have ht0 : 0 ≤ (L : ℝ) ^ C₃ := (Real.rpow_pos_of_pos hLpos _).le
  have hInv' := resonance_resOpLe_mono _ _ _ ht0 hC3 hInv
  have hInv0' := resonance_resOpLe_mono _ _ _ ht0 hC3 hInv0
  set t : ℝ := (L : ℝ) ^ (max C₃ 0) with ht
  have hclose := resonance_close L hL2 E D (defPot L B E α z) (2 * Real.exp (-θ)) t
    (by positivity) hD0 (fun x hx => hDne x (hcd x hx)) hv hbdD (defMat L B E α z) rfl hU hInv'
  have hexp2 : Real.exp (-θ) ^ 2 * Real.exp (3 / 2 * θ) = Real.exp (-(θ / 2)) := by
    rw [sq, ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  have hP1' : 112896 * (L : ℝ) ^ (2 * max C₃ 0 + 2) ≤ Real.exp (3 / 2 * θ) := by
    have := hP1 L hL1'
    rwa [show 3 / 2 * cp * (L : ℝ) ^ (1 / 10 : ℝ) = 3 / 2 * θ by rw [hθ]; ring] at this
  have hS := le_trans hclose (show t ^ 2 * (441 * (L : ℝ) ^ 2 * (16 * (2 * Real.exp (-θ)) ^ 2)) ≤
      1 / 4 * Real.exp (-(θ / 2)) from by
    have e1 : t ^ 2 * (441 * (L : ℝ) ^ 2 * (16 * (2 * Real.exp (-θ)) ^ 2)) =
        28224 * (t ^ 2 * (L : ℝ) ^ 2) * Real.exp (-θ) ^ 2 := by ring
    rw [e1, hpow]
    calc 28224 * (L : ℝ) ^ (2 * max C₃ 0 + 2) * Real.exp (-θ) ^ 2
        = 1 / 4 * (112896 * (L : ℝ) ^ (2 * max C₃ 0 + 2)) * Real.exp (-θ) ^ 2 := by ring
      _ ≤ 1 / 4 * Real.exp (3 / 2 * θ) * Real.exp (-θ) ^ 2 := by gcongr
      _ = 1 / 4 * Real.exp (-(θ / 2)) := by rw [← hexp2]; ring)
  have hexp4 : Real.exp (-(θ / 4)) ^ 2 = Real.exp (-(θ / 2)) := by
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  have hexp_le : Real.exp (-(θ / 2)) ≤ Real.exp (-(θ / 4)) :=
    Real.exp_le_exp.2 (by linarith)
  have hc4 : cp / 4 * (L : ℝ) ^ (1 / 10 : ℝ) = θ / 4 := by rw [hθ]; ring
  have hepos : 0 < Real.exp (-(θ / 2)) := Real.exp_pos _
  have hS1 : ∑ x : punctSet L, (-((defMat L B E α z)⁻¹ *ᵥ rootCol L) x -
      (if (x : Plane) ∈ coreSet L then D x else 0)) ^ 2 ≤ Real.exp (-(θ / 4)) :=
    le_trans hS (by linarith)
  -- the root
  have h00 : (0 : Plane) ∈ coreSet L := by rw [resonance_mem_core]; simp
  have hroot := resonance_root L hL2 E D (defPot L B E α z) hD0 (hv 0 h00) (defMat L B E α z) rfl
  have hdot := resonance_dot_sq L (-((defMat L B E α z)⁻¹ *ᵥ rootCol L) -
    (fun x : punctSet L => if (x : Plane) ∈ coreSet L then D x else 0))
  -- the shell
  have hshell : shellResp L (fun x => defPot L B E α z x) E = Real.sqrt (∑ x : punctSet L,
      if (x : Plane) ∈ coreSet L then 0 else ((defMat L B E α z)⁻¹ *ᵥ rootCol L) x ^ 2) := rfl
  -- the solution on the plane and its equation
  set w : punctSet L → ℝ := -((defMat L B E α z)⁻¹ *ᵥ rootCol L) with hw
  set W : Plane → ℝ := deform_ext (punctSet L) w with hWdef
  have hW0 : W 0 = 0 := resonance_ext_out _ _ _ (by simp [punctSet])
  have hWrow : ∀ x ∈ punctSet L, nbrSum W x + (defPot L B E α z x - E) * W x =
      -(if planeAdj x 0 then 1 else 0) := by
    intro x hx
    have h2 := congrFun (resonance_solves (defMat L B E α z) hU (rootCol L)) ⟨x, hx⟩
    have h3 : (defMat L B E α z *ᵥ w) ⟨x, hx⟩ =
        nbrSum W x + (defPot L B E α z x - E) * w ⟨x, hx⟩ :=
      resonance_mulVec (punctSet L) (fun y : punctSet L => defPot L B E α z y) E w ⟨x, hx⟩
    have h4 : W x = w ⟨x, hx⟩ := resonance_ext_coe (punctSet L) w ⟨x, hx⟩
    rw [h4]
    rw [← h3]
    simpa [rootCol] using h2
  have hNN : ∑ y ∈ cellSet L, (if y ∈ coreSet L then 0 else W y) ^ 2 =
      ∑ x : punctSet L, (if (x : Plane) ∈ coreSet L then 0 else
        ((defMat L B E α z)⁻¹ *ᵥ rootCol L) x ^ 2) := by
    have h0 : (if (0 : Plane) ∈ coreSet L then 0 else W 0) ^ 2 = 0 := by simp [h00]
    calc ∑ y ∈ cellSet L, (if y ∈ coreSet L then 0 else W y) ^ 2
        = ∑ y ∈ punctSet L, (if y ∈ coreSet L then 0 else W y) ^ 2 :=
          (Finset.sum_erase (cellSet L)
            (f := fun y => (if y ∈ coreSet L then 0 else W y) ^ 2) h0).symm
      _ = ∑ x : punctSet L, (if (x : Plane) ∈ coreSet L then 0 else W x) ^ 2 :=
          (Finset.sum_coe_sort (punctSet L) (fun y => (if y ∈ coreSet L then 0 else W y) ^ 2)).symm
      _ = _ := by
          refine Finset.sum_congr rfl fun x _ => ?_
          have h4 : W x = w x := resonance_ext_coe (punctSet L) w x
          by_cases hx : (x : Plane) ∈ coreSet L
          · simp [hx]
          · simp only [hx, ↓reduceIte, h4, hw, Pi.neg_apply, neg_sq]
  have hKr : 0 ≤ 4 * max Cp 0 * (L : ℝ) := by positivity
  have hZ := resonance_core_bound L hL2 E D (defPot L B E α z) (defPotCore L B E α z) W
    (4 * max Cp 0 * L) t hKr hD0 (fun x hx => hDne x (hcd x hx)) hW0 hv hv0 hratioD hvs hWrow
    (defMatCore L B E α z) rfl hU0 hInv0'
  rw [hNN] at hZ
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hc4]; exact hS1
  · rw [hc4]
    show |calRoot L (fun x : punctSet L => defPot L B E α z x) E - defPot L B E α z 0| ≤ _
    rw [hroot, abs_neg]
    have h1 : (rootCol L ⬝ᵥ (-((defMat L B E α z)⁻¹ *ᵥ rootCol L) -
        (fun x : punctSet L => if (x : Plane) ∈ coreSet L then D x else 0))) ^ 2 ≤
        Real.exp (-(θ / 4)) ^ 2 := by
      rw [hexp4]
      calc _ ≤ 4 * ∑ x, ((-((defMat L B E α z)⁻¹ *ᵥ rootCol L) -
            (fun x : punctSet L => if (x : Plane) ∈ coreSet L then D x else 0)) x) ^ 2 := hdot
        _ ≤ 4 * (1 / 4 * Real.exp (-(θ / 2))) := by gcongr; exact hS
        _ = Real.exp (-(θ / 2)) := by ring
    exact abs_le.2 (abs_le_of_sq_le_sq' h1 (Real.exp_pos _).le)
  · have hcZ : (((L : ℤ), (L : ℤ)) : Plane) ∈
        ((coreSet L).erase 0).filter (fun x => L ≤ planeDist x 0) := by
      rw [Finset.mem_filter, Finset.mem_erase, resonance_mem_core]
      refine ⟨⟨?_, ?_⟩, by rw [hLL]⟩
      · intro h0
        have := congrArg Prod.fst h0
        simp only [Prod.fst_zero] at this
        omega
      · simp
    have hD2 : (1 / 2 * Real.exp (-(Cp * (L : ℝ) ^ (1 / 10 : ℝ)))) ^ 2 ≤
        ∑ x ∈ ((coreSet L).erase 0).filter (fun x => L ≤ planeDist x 0), D x ^ 2 := by
      calc (1 / 2 * Real.exp (-(Cp * (L : ℝ) ^ (1 / 10 : ℝ)))) ^ 2
          ≤ |D ((L : ℤ), (L : ℤ))| ^ 2 := pow_le_pow_left₀ (by positivity) hcornerD 2
        _ = D ((L : ℤ), (L : ℤ)) ^ 2 := sq_abs _
        _ ≤ _ := Finset.single_le_sum (f := fun x => D x ^ 2) (fun _ _ => sq_nonneg _) hcZ
    have hK : 2 * t ^ 2 * (32 + 2624 * (4 * max Cp 0 * (L : ℝ)) ^ 2) + 164 ≤
        (228 + 83968 * max Cp 0 ^ 2) * (L : ℝ) ^ (2 * max C₃ 0 + 2) := by
      have e : 2 * t ^ 2 * (32 + 2624 * (4 * max Cp 0 * (L : ℝ)) ^ 2) =
          64 * t ^ 2 + 83968 * max Cp 0 ^ 2 * (L : ℝ) ^ (2 * max C₃ 0 + 2) := by
        rw [← hpow]; ring
      have e1 : t ^ 2 ≤ (L : ℝ) ^ (2 * max C₃ 0 + 2) := by
        rw [← hpow]
        nlinarith [sq_nonneg t, mul_nonneg (sq_nonneg t) (show 0 ≤ (L : ℝ) ^ 2 - 1 by nlinarith)]
      rw [e]
      linarith
    have hNn0 : 0 ≤ ∑ x : punctSet L, (if (x : Plane) ∈ coreSet L then 0 else
        ((defMat L B E α z)⁻¹ *ᵥ rootCol L) x ^ 2) :=
      Finset.sum_nonneg fun x _ => by split_ifs <;> positivity
    have hfin := resonance_lower_alg Cp ((L : ℝ) ^ (1 / 10 : ℝ)) (228 + 83968 * max Cp 0 ^ 2)
      ((L : ℝ) ^ (2 * max C₃ 0 + 2)) _ _ _ hNn0 hD2 hZ hK (hP2 L hL2')
    rw [hshell]
    calc Real.exp (-((Cp + 1) * (L : ℝ) ^ (1 / 10 : ℝ)))
        = Real.sqrt (Real.exp (-((Cp + 1) * (L : ℝ) ^ (1 / 10 : ℝ))) ^ 2) :=
          (Real.sqrt_sq (Real.exp_pos _).le).symm
      _ ≤ _ := Real.sqrt_le_sqrt hfin
  · rw [hc4, hshell]
    refine Real.sqrt_le_iff.2 ⟨(Real.exp_pos _).le, ?_⟩
    rw [hexp4]
    calc ∑ x : punctSet L, (if (x : Plane) ∈ coreSet L then 0 else
          ((defMat L B E α z)⁻¹ *ᵥ rootCol L) x ^ 2) ≤ ∑ x : punctSet L, (-((defMat L B E α z)⁻¹ *ᵥ
            rootCol L) x - (if (x : Plane) ∈ coreSet L then D x else 0)) ^ 2 := by
          refine Finset.sum_le_sum fun x _ => ?_
          by_cases hx : (x : Plane) ∈ coreSet L
          · simp only [hx, ↓reduceIte]
            exact sq_nonneg _
          · simp only [hx, ↓reduceIte, sub_zero, neg_sq, le_refl]
      _ ≤ _ := le_trans hS (by linarith)

/-- `a² ≤ 2 b² + 2 q` when `(a - b)² ≤ q`. -/
private theorem resonance_sq_aux (a b q : ℝ) (h : (a - b) ^ 2 ≤ q) : a ^ 2 ≤ 2 * b ^ 2 + 2 * q := by
  nlinarith [sq_nonneg (2 * b - a)]

/-! ### Lemma 25 -/

/-- Lemma 25, (37.11), uniformly in `|E| ≤ 4 - κ/2`, with
`L = L_c = ⌈M^{1/5}⌉`; the last conjunct is the energy `e = E - a` of §37.4.4. -/
theorem resonance (κ : ℝ) (hκ : 0 < κ) :
    ∃ C c M₀ : ℝ, 1 ≤ C ∧ 0 < c ∧ ∀ M : ℝ, M₀ ≤ M → ∀ E : ℝ, |E| ≤ 4 - κ / 2 →
      ∃ (v : punctSet (cellSide M) → ℝ) (a : ℝ),
        |a| ≤ (cellSide M : ℝ) ^ (-(6 : ℝ)) ∧
        (∀ x : punctSet (cellSide M), (x : Plane) ∉ coreSet (cellSide M) → v x = a) ∧
        IsUnit (cellMat (cellSide M) v E).det ∧
        resOpLe (cellMat (cellSide M) v E)⁻¹ ((cellSide M : ℝ) ^ C) ∧
        calRoot (cellSide M) v E ^ 2 + ∑ x, v x ^ 2 ≤ C * M ^ (-(3 / 200) : ℝ) ∧
        Real.exp (-(C * (cellSide M : ℝ) ^ (1 / 10 : ℝ))) ≤ shellResp (cellSide M) v E ∧
        shellResp (cellSide M) v E ≤ Real.exp (-(c * (cellSide M : ℝ) ^ (1 / 10 : ℝ))) ∧
        |E - a| ≤ 4 - κ / 4 := by
  obtain ⟨C₃, Cd, Ld, hd⟩ := deform_choice κ (1 / 200) (1 / 100) hκ (by norm_num) (by norm_num)
  obtain ⟨Ct, ct, Lt, hct, ht⟩ :=
    transmitted_profile κ (1 / 200) (1 / 100) C₃ hκ (by norm_num) (by norm_num)
  obtain ⟨Cp, cp, Lp, hcp, hp⟩ := profile_bounds κ (1 / 200) (1 / 100) hκ (by norm_num)
    (by norm_num)
  obtain ⟨U, hU1, hUexp⟩ := resonance_rpow_le_exp (3 / 4) (2 * ct) 1 (by positivity)
  set Cres : ℝ := max (max 1 C₃) (max Ct (4 * max Cp 0 + 4 * max Cd 0 + 2)) with hCres
  have hC1 : 1 ≤ Cres := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_refl _)
  refine ⟨Cres, ct, max (max 1 (4 / κ)) (max (((Ld + Lt + Lp + 2 : ℕ) : ℝ) ^ 5) (U ^ 50)),
    hC1, hct, ?_⟩
  intro M hM E hE
  have hM1 : 1 ≤ M := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hM
  have hM4 : 4 / κ ≤ M := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hM
  have hML : (((Ld + Lt + Lp + 2 : ℕ) : ℝ)) ^ 5 ≤ M :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hM
  have hMU : U ^ 50 ≤ M := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hM
  have hM0 : 0 < M := by linarith
  set L : ℕ := cellSide M with hLdef
  have hLM : M ^ (1 / 5 : ℝ) ≤ (L : ℝ) := Nat.le_ceil _
  have hL5 : M ≤ (L : ℝ) ^ 5 := by
    calc M = (M ^ (1 / 5 : ℝ)) ^ 5 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hM0.le]; norm_num
      _ ≤ (L : ℝ) ^ 5 := pow_le_pow_left₀ (by positivity) hLM 5
  have hL0 : Ld + Lt + Lp + 2 ≤ L := by
    by_contra h
    push Not at h
    have h1 : (L : ℝ) < ((Ld + Lt + Lp + 2 : ℕ) : ℝ) := by exact_mod_cast h
    have h2 := pow_lt_pow_left₀ h1 (by positivity) (by norm_num : (5 : ℕ) ≠ 0)
    linarith
  have hL2 : 2 ≤ L := by omega
  have hLd : Ld ≤ L := by omega
  have hLt : Lt ≤ L := by omega
  have hLr : (2 : ℝ) ≤ L := by exact_mod_cast hL2
  have hLpos : (0 : ℝ) < L := by linarith
  have hL1r : (1 : ℝ) ≤ L := by linarith
  have hB1 : 1 ≤ M ^ (3 / 20 : ℝ) := Real.one_le_rpow hM1 (by norm_num)
  have hBL : M ^ (3 / 20 : ℝ) ≤ (L : ℝ) ^ (3 / 4 : ℝ) := by
    calc M ^ (3 / 20 : ℝ) = (M ^ (1 / 5 : ℝ)) ^ (3 / 4 : ℝ) := by
          rw [← Real.rpow_mul hM0.le]; norm_num
      _ ≤ (L : ℝ) ^ (3 / 4 : ℝ) := Real.rpow_le_rpow (by positivity) hLM (by norm_num)
  set B : ℝ := M ^ (3 / 20 : ℝ) with hB
  obtain ⟨α, hgood⟩ := carrier_phase L hL2 E
  obtain ⟨z, hz, hU, hInv, hU0, hInv0, -, hdelta⟩ := hd L hLd B E α hB1 hBL hE hgood
  obtain ⟨-, h2, h3, h4⟩ := ht L hLt B E α z hB1 hBL hE hgood hz hU hInv hU0 hInv0
  obtain ⟨-, hS0, -⟩ := hp L (by omega : Lp ≤ L) B E α hB1 hBL hE hgood
  have hh12 : (L : ℝ) ^ (-(12 : ℝ)) = ((L : ℝ) ^ 12)⁻¹ := by
    rw [Real.rpow_neg hLpos.le, show (12 : ℝ) = ((12 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hh6 : (L : ℝ) ^ (-(6 : ℝ)) = ((L : ℝ) ^ 6)⁻¹ := by
    rw [Real.rpow_neg hLpos.le, show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hh10 : (L : ℝ) ^ (-(10 : ℝ)) = ((L : ℝ) ^ 10)⁻¹ := by
    rw [Real.rpow_neg hLpos.le, show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  -- the constant shell value
  have hLz : (L : ℝ) ^ 6 * |z| ≤ ((L : ℝ) ^ 6)⁻¹ := by
    rw [hh12] at hz
    calc (L : ℝ) ^ 6 * |z| ≤ (L : ℝ) ^ 6 * ((L : ℝ) ^ 12)⁻¹ :=
          mul_le_mul_of_nonneg_left hz (by positivity)
      _ = ((L : ℝ) ^ 6)⁻¹ := by
          rw [show (L : ℝ) ^ 12 = (L : ℝ) ^ 6 * (L : ℝ) ^ 6 by ring]
          field_simp
  have ha : |-((L : ℝ) ^ 6 * z)| ≤ (L : ℝ) ^ (-(6 : ℝ)) := by
    rw [abs_neg, abs_mul, abs_of_pos (by positivity), hh6]
    exact hLz
  have hL6 : M ≤ (L : ℝ) ^ 6 := le_trans hL5 (pow_le_pow_right₀ hL1r (by norm_num))
  have ha6 : ((L : ℝ) ^ 6)⁻¹ ≤ κ / 4 := by
    have h1 : ((L : ℝ) ^ 6)⁻¹ ≤ M⁻¹ := inv_anti₀ hM0 hL6
    have h2 : M⁻¹ ≤ κ / 4 := by
      rw [inv_eq_one_div, div_le_div_iff₀ hM0 (by norm_num)]
      have := (div_le_iff₀ hκ).1 hM4
      nlinarith
    linarith
  -- the cost
  set q : ℝ := M ^ (-(3 / 200) : ℝ) with hq
  have hqpos : 0 < q := Real.rpow_pos_of_pos hM0 _
  have hLq : (L : ℝ) ^ (-(10 : ℝ)) ≤ q := by
    rw [hh10, hq, Real.rpow_neg hM0.le]
    refine inv_anti₀ (Real.rpow_pos_of_pos hM0 _) ?_
    calc M ^ (3 / 200 : ℝ) ≤ M ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hM1 (by norm_num)
      _ = M ^ 2 := Real.rpow_two M
      _ ≤ ((L : ℝ) ^ 5) ^ 2 := pow_le_pow_left₀ hM0.le hL5 2
      _ = (L : ℝ) ^ 10 := by ring
  have hεq : Real.exp (-(ct * (L : ℝ) ^ (1 / 10 : ℝ))) ^ 2 ≤ q := by
    have hu : U ≤ M ^ (1 / 50 : ℝ) := by
      calc U = (U ^ 50) ^ (1 / 50 : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
        _ ≤ M ^ (1 / 50 : ℝ) := Real.rpow_le_rpow (by positivity) hMU (by norm_num)
    have hLu : M ^ (1 / 50 : ℝ) ≤ (L : ℝ) ^ (1 / 10 : ℝ) := by
      calc M ^ (1 / 50 : ℝ) = (M ^ (1 / 5 : ℝ)) ^ (1 / 10 : ℝ) := by
            rw [← Real.rpow_mul hM0.le]; norm_num
        _ ≤ (L : ℝ) ^ (1 / 10 : ℝ) := Real.rpow_le_rpow (by positivity) hLM (by norm_num)
    have hexp := hUexp _ hu
    have hu34 : (M ^ (1 / 50 : ℝ)) ^ (3 / 4 : ℝ) = M ^ (3 / 200 : ℝ) := by
      rw [← Real.rpow_mul hM0.le]; norm_num
    rw [hu34, one_mul] at hexp
    calc Real.exp (-(ct * (L : ℝ) ^ (1 / 10 : ℝ))) ^ 2
        = Real.exp (-(2 * ct * (L : ℝ) ^ (1 / 10 : ℝ))) := by
          rw [sq, ← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (-(2 * ct * M ^ (1 / 50 : ℝ))) :=
          Real.exp_le_exp.2 (by nlinarith [hLu, hct])
      _ = (Real.exp (2 * ct * M ^ (1 / 50 : ℝ)))⁻¹ := by rw [Real.exp_neg]
      _ ≤ (M ^ (3 / 200 : ℝ))⁻¹ := inv_anti₀ (Real.rpow_pos_of_pos hM0 _) hexp
      _ = q := by rw [hq, Real.rpow_neg hM0.le]
  have hdp0 : defProfile B E α 0 = profile B E α := by
    funext x
    simp [defProfile]
  have h00 : (0 : Plane) ∈ coreSet L := by rw [resonance_mem_core]; simp
  have hΩ0 : (0 : Plane) ∈ cellSet L := resonance_core_sub L (by omega) h00
  have hΩsum : defPot L B E α z 0 ^ 2 + ∑ x : punctSet L, defPot L B E α z x ^ 2 =
      ∑ x ∈ cellSet L, defPot L B E α z x ^ 2 := by
    rw [← Finset.add_sum_erase (cellSet L) (fun x => defPot L B E α z x ^ 2) hΩ0]
    congr 1
    exact Finset.sum_coe_sort (punctSet L) (fun x => defPot L B E α z x ^ 2)
  have hpot0 : ∑ x ∈ cellSet L, defPot L B E α 0 x ^ 2 = ∑ x ∈ coreSet L, corePot B E α x ^ 2 := by
    rw [← Finset.sum_subset (resonance_core_sub L (by omega))
      (f := fun x => defPot L B E α 0 x ^ 2) (fun x _ hx => by simp [defPot, hx])]
    refine Finset.sum_congr rfl fun x hx => ?_
    simp only [defPot, hx, ↓reduceIte, hdp0, corePot]
  have hS0' : ∑ x ∈ coreSet L, corePot B E α x ^ 2 ≤ max Cp 0 * q := by
    have hBq : B ^ (-(1 / 10) : ℝ) = q := by
      rw [hB, ← Real.rpow_mul hM0.le, hq]; norm_num
    rw [hBq] at hS0
    exact le_trans hS0 (mul_le_mul_of_nonneg_right (le_max_left _ _) hqpos.le)
  have hΔ : ∑ x ∈ cellSet L, (defPot L B E α z x - defPot L B E α 0 x) ^ 2 ≤ max Cd 0 * q := by
    refine le_trans hdelta ?_
    have hL10 : 0 ≤ (L : ℝ) ^ (-(10 : ℝ)) := (Real.rpow_pos_of_pos hLpos _).le
    calc Cd * (L : ℝ) ^ (-(10 : ℝ)) ≤ max Cd 0 * (L : ℝ) ^ (-(10 : ℝ)) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) hL10
      _ ≤ max Cd 0 * q := mul_le_mul_of_nonneg_left hLq (le_max_right _ _)
  have hsq : ∑ x ∈ cellSet L, defPot L B E α z x ^ 2 ≤
      2 * (max Cp 0 * q) + 2 * (max Cd 0 * q) := by
    have h5 : ∑ x ∈ cellSet L, defPot L B E α z x ^ 2 ≤ ∑ x ∈ cellSet L,
        (2 * defPot L B E α 0 x ^ 2 + 2 * (defPot L B E α z x - defPot L B E α 0 x) ^ 2) :=
      Finset.sum_le_sum fun x _ => by
        nlinarith [sq_nonneg (2 * defPot L B E α 0 x - defPot L B E α z x)]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hpot0] at h5
    linarith
  have hroot2 : calRoot L (fun x => defPot L B E α z x) E ^ 2 ≤
      2 * defPot L B E α z 0 ^ 2 + 2 * q := by
    have hb := abs_le.1 h2
    exact resonance_sq_aux _ _ _ (le_trans (sq_le_sq' hb.1 hb.2) hεq)
  have hJ0 : 0 ≤ ∑ x : punctSet L, defPot L B E α z x ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hC3le : C₃ ≤ Cres := by
    rw [hCres]; exact le_trans (le_max_right _ _) (le_max_left _ _)
  have hCtle : Ct ≤ Cres := by
    rw [hCres]; exact le_trans (le_max_left _ _) (le_max_right _ _)
  have hCc : 4 * max Cp 0 + 4 * max Cd 0 + 2 ≤ Cres := by
    rw [hCres]; exact le_trans (le_max_right _ _) (le_max_right _ _)
  refine ⟨fun x => defPot L B E α z x, -((L : ℝ) ^ 6 * z), ha, ?_, hU, ?_, ?_, ?_, h4, ?_⟩
  · intro x hx
    simp only [defPot, hx, ↓reduceIte]
  · exact resonance_resOpLe_mono _ _ _ (Real.rpow_pos_of_pos hLpos _).le
      (Real.rpow_le_rpow_of_exponent_le hL1r hC3le) hInv
  · change calRoot L (fun x : punctSet L => defPot L B E α z x) E ^ 2 +
      ∑ x : punctSet L, defPot L B E α z x ^ 2 ≤ Cres * q
    have h6 : (4 * max Cp 0 + 4 * max Cd 0 + 2) * q ≤ Cres * q :=
      mul_le_mul_of_nonneg_right hCc hqpos.le
    linarith
  · exact le_trans (Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right hCtle
      (Real.rpow_nonneg hLpos.le _)))) h3
  · rw [hh6] at ha
    calc |E - -((L : ℝ) ^ 6 * z)| ≤ |E| + |-((L : ℝ) ^ 6 * z)| := abs_sub _ _
      _ ≤ 4 - κ / 2 + ((L : ℝ) ^ 6)⁻¹ := by linarith
      _ ≤ 4 - κ / 4 := by linarith

end Anderson2D.Transmission.Resonant
