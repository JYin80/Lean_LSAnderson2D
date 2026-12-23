module

public import Anderson2D.Transmission.DiskIntegral
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# The boundary condition at the exterior probe

The two-port transform `S(z)` of (46.9) of a unitary scattering matrix at the probe label, its
unitarity and symmetry, the reflection and row identities with `h_z`, and the rank-one pencil
inversion.
-/

@[expose] public section

open MeasureTheory Matrix Complex ComplexConjugate Filter Topology

noncomputable section

namespace Anderson2D.Transmission

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The transmission `√(1 - |z|²)` of the symmetric unitary two-port of (46.9). -/
def portTrans (z : ℂ) : ℂ := (Real.sqrt (1 - Complex.normSq z) : ℂ)

/-- The Redheffer star product `S(z)` of (46.9): the scattering matrix `S` with the
two-port of diagonal entries `z, -z̄` connected at the label `j`. -/
def redheffer (S : Matrix ι ι ℂ) (j : ι) (z : ℂ) : Matrix ι ι ℂ :=
  fun a b =>
    if a = j then
      if b = j then (S j j - conj z) / (1 - z * S j j)
      else portTrans z * S j b / (1 - z * S j j)
    else
      if b = j then portTrans z * S a j / (1 - z * S j j)
      else S a b + z * S a j * S j b / (1 - z * S j j)

/-- The entry `(b, c)`, `b, c ≠ j`, of `S(z)* S(z)` in (46.9): with `r = S_jj`, `sb = S_jb`,
`sc = S_jc`, the entry is `δ_bc` when the column sums of the unitary `S` are inserted. -/
private theorem redheffer_alg_xx (z r sb sc t δ : ℂ) (hd : 1 - z * r ≠ 0)
    (ht : t * t = 1 - z * conj z) (htc : conj t = t) :
    conj (t * sb / (1 - z * r)) * (t * sc / (1 - z * r)) +
      (δ - conj sb * sc + (z * sc / (1 - z * r)) * (-(conj sb * r)) +
        conj (z * sb / (1 - z * r)) * (-(conj r * sc)) +
        conj (z * sb / (1 - z * r)) * (z * sc / (1 - z * r)) * (1 - conj r * r)) = δ := by
  have hd' : 1 - conj z * conj r ≠ 0 := by
    have := (map_ne_zero (starRingEnd ℂ)).mpr hd
    simpa using this
  simp only [map_div₀, map_mul, map_sub, map_one, htc]
  field_simp
  linear_combination (conj sb * sc) * ht

/-- The entry `(b, j)`, `b ≠ j`, of `S(z)* S(z)` in (46.9) vanishes. -/
private theorem redheffer_alg_xj (z r sb t : ℂ) (hd : 1 - z * r ≠ 0) (htc : conj t = t) :
    conj (t * sb / (1 - z * r)) * ((r - conj z) / (1 - z * r)) +
      ((t / (1 - z * r)) * (-(conj sb * r)) +
        conj (z * sb / (1 - z * r)) * (t / (1 - z * r)) * (1 - conj r * r)) = 0 := by
  have hd' : 1 - conj z * conj r ≠ 0 := by
    have := (map_ne_zero (starRingEnd ℂ)).mpr hd
    simpa using this
  simp only [map_div₀, map_mul, map_sub, map_one, htc]
  field_simp
  ring

/-- The entry `(j, c)`, `c ≠ j`, of `S(z)* S(z)` in (46.9) vanishes. -/
private theorem redheffer_alg_jx (z r sc t : ℂ) (hd : 1 - z * r ≠ 0) (htc : conj t = t) :
    conj ((r - conj z) / (1 - z * r)) * (t * sc / (1 - z * r)) +
      (conj (t / (1 - z * r)) * (-(conj r * sc)) +
        conj (t / (1 - z * r)) * (z * sc / (1 - z * r)) * (1 - conj r * r)) = 0 := by
  have hd' : 1 - conj z * conj r ≠ 0 := by
    have := (map_ne_zero (starRingEnd ℂ)).mpr hd
    simpa using this
  simp only [map_div₀, map_mul, map_sub, map_one, htc, Complex.conj_conj]
  field_simp
  ring

/-- The entry `(j, j)` of `S(z)* S(z)` in (46.9) equals `1`. -/
private theorem redheffer_alg_jj (z r t : ℂ) (hd : 1 - z * r ≠ 0) (ht : t * t = 1 - z * conj z)
    (htc : conj t = t) :
    conj ((r - conj z) / (1 - z * r)) * ((r - conj z) / (1 - z * r)) +
      conj (t / (1 - z * r)) * (t / (1 - z * r)) * (1 - conj r * r) = 1 := by
  have hd' : 1 - conj z * conj r ≠ 0 := by
    have := (map_ne_zero (starRingEnd ℂ)).mpr hd
    simpa using this
  have hd'' : 1 - conj r * conj z ≠ 0 := by rwa [mul_comm]
  simp only [map_div₀, map_mul, map_sub, map_one, htc, Complex.conj_conj]
  field_simp
  linear_combination (1 - conj r * r) * ht

/-- `portTrans z`, the transmission of the two-port of (46.9), is real. -/
private theorem redheffer_conj_portTrans (z : ℂ) : conj (portTrans z) = portTrans z :=
  Complex.conj_ofReal _

/-- `portTrans z` squares to `1 - |z|²` on the open disk. -/
private theorem redheffer_portTrans_mul_self {z : ℂ} (hz : ‖z‖ < 1) :
    portTrans z * portTrans z = 1 - z * conj z := by
  have h0 : 0 ≤ 1 - Complex.normSq z := by
    rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg z]
  rw [portTrans, ← Complex.ofReal_mul, Real.mul_self_sqrt h0, Complex.mul_conj]
  push_cast; ring

/-- Orthonormality of the columns of a unitary matrix, with the row `j` removed. -/
private theorem redheffer_sum_erase_conj_mul {S : Matrix ι ι ℂ} (hS : S ∈ unitaryGroup ι ℂ)
    (j b c : ι) :
    ∑ a ∈ Finset.univ.erase j, conj (S a b) * S a c =
      (if b = c then 1 else 0) - conj (S j b) * S j c := by
  have h := congrFun (congrFun (mem_unitaryGroup_iff'.mp hS) b) c
  rw [Matrix.mul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ j)] at h
  simp only [Matrix.star_apply, Complex.star_def, Matrix.one_apply] at h
  linear_combination h

/-- The denominator `1 - z S_jj` of (46.9) is nonzero on the open disk. -/
theorem redheffer_denom_ne_zero {S : Matrix ι ι ℂ} (hS : S ∈ unitaryGroup ι ℂ) (j : ι)
    {z : ℂ} (hz : ‖z‖ < 1) : 1 - z * S j j ≠ 0 := by
  intro h
  have h1 : z * S j j = 1 := by linear_combination -h
  have hr : ‖S j j‖ ≤ 1 := entry_norm_bound_of_unitary hS j j
  have : ‖z * S j j‖ < 1 := by
    rw [norm_mul]
    calc ‖z‖ * ‖S j j‖ ≤ ‖z‖ * 1 := by gcongr
      _ < 1 := by simpa using hz
  rw [h1] at this
  simp at this

/-- (46.9): the star product of a unitary matrix with the two-port is unitary. -/
theorem redheffer_mem_unitaryGroup {S : Matrix ι ι ℂ} (hS : S ∈ unitaryGroup ι ℂ) (j : ι)
    {z : ℂ} (hz : ‖z‖ < 1) : redheffer S j z ∈ unitaryGroup ι ℂ := by
  have hd := redheffer_denom_ne_zero hS j hz
  have ht := redheffer_portTrans_mul_self hz
  have htc := redheffer_conj_portTrans z
  have hjj : redheffer S j z j j = (S j j - conj z) / (1 - z * S j j) := by simp [redheffer]
  have hjb : ∀ b, b ≠ j → redheffer S j z j b = portTrans z * S j b / (1 - z * S j j) := by
    intro b hb; simp [redheffer, hb]
  have hbj : ∀ a, a ≠ j → redheffer S j z a j = portTrans z * S a j / (1 - z * S j j) := by
    intro a ha; simp [redheffer, ha]
  have hab : ∀ a b, a ≠ j → b ≠ j →
      redheffer S j z a b = S a b + z * S a j * S j b / (1 - z * S j j) := by
    intro a b ha hb; simp [redheffer, ha, hb]
  have hE : ∑ a ∈ Finset.univ.erase j, conj (S a j) * S a j = 1 - conj (S j j) * S j j := by
    simpa using redheffer_sum_erase_conj_mul hS j j j
  rw [mem_unitaryGroup_iff']
  ext b c
  rw [Matrix.mul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
  simp only [Matrix.star_apply, Complex.star_def, Matrix.one_apply]
  by_cases hb : b = j <;> by_cases hc : c = j
  · rw [hb, hc]
    have hsum : ∑ a ∈ Finset.univ.erase j, conj (redheffer S j z a j) * redheffer S j z a j =
        conj (portTrans z / (1 - z * S j j)) * (portTrans z / (1 - z * S j j)) *
          (1 - conj (S j j) * S j j) := by
      rw [← hE, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [hbj a (Finset.mem_erase.mp ha).1]
      simp only [map_div₀, map_mul]
      ring
    rw [hsum, hjj]
    simpa using redheffer_alg_jj z (S j j) (portTrans z) hd ht htc
  · rw [hb]
    have hjc : ¬ j = c := fun h => hc h.symm
    have h1 := redheffer_sum_erase_conj_mul hS j j c
    simp only [hjc, ↓reduceIte, zero_sub] at h1
    have hsum : ∑ a ∈ Finset.univ.erase j, conj (redheffer S j z a j) * redheffer S j z a c =
        conj (portTrans z / (1 - z * S j j)) *
            (∑ a ∈ Finset.univ.erase j, conj (S a j) * S a c) +
          conj (portTrans z / (1 - z * S j j)) * (z * S j c / (1 - z * S j j)) *
            (∑ a ∈ Finset.univ.erase j, conj (S a j) * S a j) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a ha => ?_
      have ha' := (Finset.mem_erase.mp ha).1
      rw [hbj a ha', hab a c ha' hc]
      simp only [map_div₀, map_mul]
      ring
    rw [hsum, h1, hE, hjj, hjb c hc]
    simp only [hjc, ↓reduceIte]
    exact redheffer_alg_jx z (S j j) (S j c) (portTrans z) hd htc
  · rw [hc]
    have h1 := redheffer_sum_erase_conj_mul hS j b j
    simp only [hb, ↓reduceIte, zero_sub] at h1
    have hsum : ∑ a ∈ Finset.univ.erase j, conj (redheffer S j z a b) * redheffer S j z a j =
        portTrans z / (1 - z * S j j) *
            (∑ a ∈ Finset.univ.erase j, conj (S a b) * S a j) +
          conj (z * S j b / (1 - z * S j j)) * (portTrans z / (1 - z * S j j)) *
            (∑ a ∈ Finset.univ.erase j, conj (S a j) * S a j) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a ha => ?_
      have ha' := (Finset.mem_erase.mp ha).1
      rw [hbj a ha', hab a b ha' hb]
      simp only [map_div₀, map_mul, map_add]
      ring
    rw [hsum, h1, hE, hjj, hjb b hb]
    simp only [hb, ↓reduceIte]
    exact redheffer_alg_xj z (S j j) (S j b) (portTrans z) hd htc
  · have hA := redheffer_sum_erase_conj_mul hS j b c
    have hB := redheffer_sum_erase_conj_mul hS j b j
    have hC := redheffer_sum_erase_conj_mul hS j j c
    simp only [hb, ↓reduceIte, zero_sub] at hB
    have hjc : ¬ j = c := fun h => hc h.symm
    simp only [hjc, ↓reduceIte, zero_sub] at hC
    have hsum : ∑ a ∈ Finset.univ.erase j, conj (redheffer S j z a b) * redheffer S j z a c =
        (∑ a ∈ Finset.univ.erase j, conj (S a b) * S a c) +
          z * S j c / (1 - z * S j j) *
            (∑ a ∈ Finset.univ.erase j, conj (S a b) * S a j) +
          conj (z * S j b / (1 - z * S j j)) *
            (∑ a ∈ Finset.univ.erase j, conj (S a j) * S a c) +
          conj (z * S j b / (1 - z * S j j)) * (z * S j c / (1 - z * S j j)) *
            (∑ a ∈ Finset.univ.erase j, conj (S a j) * S a j) := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a ha => ?_
      have ha' := (Finset.mem_erase.mp ha).1
      rw [hab a b ha' hb, hab a c ha' hc]
      simp only [map_div₀, map_mul, map_add]
      ring
    rw [hsum, hA, hB, hC, hE, hjb b hb, hjb c hc]
    exact redheffer_alg_xx z (S j j) (S j b) (S j c) (portTrans z) _ hd ht htc

set_option linter.unusedSectionVars false in
set_option linter.unusedFintypeInType false in
/-- (46.9): the star product of a symmetric matrix with the two-port is symmetric. -/
theorem redheffer_transpose {S : Matrix ι ι ℂ} (hS : Sᵀ = S) (j : ι) (z : ℂ) :
    (redheffer S j z)ᵀ = redheffer S j z := by
  have hs : ∀ a b, S a b = S b a := fun a b => by
    rw [← transpose_apply S b a, hS]
  ext a b
  simp only [transpose_apply, redheffer]
  by_cases ha : a = j <;> by_cases hb : b = j
  · subst ha; subst hb; simp
  · subst ha; simp [hb, hs]
  · subst hb; simp [ha, hs]
  · simp only [ha, hb, ↓reduceIte]
    rw [hs a b, hs j a, hs b j]
    ring

/-- (46.9): `1 - |S(z)_jj|² = h_z(S_jj)`. -/
theorem one_sub_normSq_redheffer_self {S : Matrix ι ι ℂ} (hS : S ∈ unitaryGroup ι ℂ) (j : ι)
    {z : ℂ} (hz : ‖z‖ < 1) :
    1 - Complex.normSq (redheffer S j z j j) = transFun z (S j j) := by
  simpa [redheffer] using one_sub_normSq_reflect (redheffer_denom_ne_zero hS j hz)

end Anderson2D.Transmission
