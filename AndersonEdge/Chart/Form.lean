module

public import AndersonEdge.MainDefs
public import Anderson2D.Grid.GaussConc

/-!
# The Dirichlet square of the chart and its relative form, §29.1

The operators `L₀`, `A_X` of §29.1 [sub:map-1], the form bound (29.1) [eq:P26], the bounds of the
inverse on the relaxed domain, and the Neumann sum of the inverse. The boundary coupling, the Schur
data `S`, `v`, the weight `c` of (29.7) [eq:P32] and the orbits of (29.6) [eq:P31] are defined here.
-/

@[expose] public section

open Matrix MeasureTheory Anderson2D.Grid

noncomputable section

namespace AndersonEdge.Chart

/-- The parameters of Proposition 23 [pr:chart]: those of Lemma 24 [lem:trace], a square of side
`n = 32 N + O(1)`, and the sketch rank `r = O(u³)` capped by the boundary dimension. -/
structure ChartPar (B Cr u₀ u M d : ℝ) (N n r : ℕ) : Prop where
  /-- The precision parameter is large. -/
  large : u₀ ≤ u
  /-- The disorder is at most one. -/
  one_le : 1 ≤ M
  /-- `log M ≤ 13 u`. -/
  log_le : Real.log M ≤ 13 * u
  /-- `|d| M ≤ 2 u`. -/
  shift_le : |d| * M ≤ 2 * u
  /-- `N = ⌊√M K⁻²⌋`, `K = u^(12 B)`. -/
  side : N = ⌊Real.sqrt M * u ^ (-(24 * B))⌋₊
  /-- `N ≥ K^100000`. -/
  fine : u ^ (1200000 * B) ≤ N
  /-- `n ≥ 32 N`. -/
  size_ge : 32 * N ≤ n
  /-- `n ≤ 32 N + 8`. -/
  size_le : n ≤ 32 * N + 8
  /-- The rank of the sketch. -/
  rank : r = min ⌈Cr * u ^ 3⌉₊ (4 * n)

/-- The square of `n × n` sites. -/
abbrev Sq (n : ℕ) := Fin n × Fin n

/-- `o` is a central site of the square. -/
def IsCenter {n : ℕ} (o : Sq n) : Prop := |(2 * o.1.val : ℤ) - n| ≤ 2 ∧ |(2 * o.2.val : ℤ) - n| ≤ 2

/-- `L₀ = 4 - A_hop` with Dirichlet boundary, §29.1 [sub:map-1]. -/
def dirKin (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) : Matrix (Sq n) (Sq n) 𝕜 :=
  Matrix.of fun x z => if x = z then 4 else
    if |(x.1.val : ℤ) - z.1.val| + |(x.2.val : ℤ) - z.2.val| = 1 then -1 else 0

/-- `A_X = L₀ - d - λ diag(X)`, `λ = M^(-1/2)`, §29.1 [sub:map-1], for real or complex `X`. -/
def chartPencil {𝕜 : Type*} [RCLike 𝕜] (M d : ℝ) (n : ℕ) (X : Sq n → 𝕜) : Matrix (Sq n) (Sq n) 𝕜 :=
  dirKin 𝕜 n - Matrix.diagonal fun x => (d : 𝕜) + X x / (Real.sqrt M : 𝕜)

/-- The Euclidean norm. -/
def vlen {ι 𝕜 : Type*} [Fintype ι] [RCLike 𝕜] (v : ι → 𝕜) : ℝ := Real.sqrt (∑ i, ‖v i‖ ^ 2)

/-- The operator norm of `A` for the Euclidean norms is at most `t`. -/
def OpLe {ι κ 𝕜 : Type*} [Fintype ι] [Fintype κ] [RCLike 𝕜] (A : Matrix ι κ 𝕜) (t : ℝ) : Prop :=
  ∀ v : κ → 𝕜, vlen (A *ᵥ v) ≤ t * vlen v

/-- A real vector in complex coordinates. -/
def cvec {ι : Type*} (X : ι → ℝ) : ι → ℂ := fun i => (X i : ℂ)

/-- The kinetic form `⟨f, L₀ f⟩`. -/
def kinForm {n : ℕ} (f : Sq n → ℂ) : ℝ := (star f ⬝ᵥ (dirKin ℂ n *ᵥ f)).re

/-- The relative form bound (29.1) [eq:P26] with constant `t`, as a bound of the bilinear form, for
real or complex fields. -/
def FormLe (M d : ℝ) (n : ℕ) (X : Sq n → ℂ) (t : ℝ) : Prop :=
  ∀ f f' : Sq n → ℂ, ‖∑ x, star (f x) * ((d : ℂ) + X x / (Real.sqrt M : ℂ)) * f' x‖ ≤
    t * (Real.sqrt (kinForm f) * Real.sqrt (kinForm f'))

/-- The Gaussian divergence `L_b = div b - Xᵀ b`, (29.4) [eq:P29]. -/
def gaussDiv {ι : Type*} [Fintype ι] [DecidableEq ι] (b : (ι → ℝ) → ι → ℝ) (X : ι → ℝ) : ℝ :=
  ∑ i, (fderiv ℝ b X (Pi.single i 1) i - X i * b X i)

/-- The matrix unit at `(o, o)`. -/
def pointProj (𝕜 : Type*) [RCLike 𝕜] {n : ℕ} (o : Sq n) : Matrix (Sq n) (Sq n) 𝕜 :=
  Matrix.single o o 1

/-- The boundary index: a side and a position on it. -/
abbrev Bd (n : ℕ) := Fin 4 × Fin n

/-- The boundary coupling `B_∂` of the square, §29.1 [sub:map-1]: one column for each side and each
position on it. -/
def bdry (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) : Matrix (Sq n) (Bd n) 𝕜 :=
  Matrix.of fun x e =>
    if (e.1 = 0 ∧ x.1.val = 0 ∧ x.2 = e.2) ∨ (e.1 = 1 ∧ x.1.val + 1 = n ∧ x.2 = e.2) ∨
      (e.1 = 2 ∧ x.2.val = 0 ∧ x.1 = e.2) ∨ (e.1 = 3 ∧ x.2.val + 1 = n ∧ x.1 = e.2) then 1 else 0

/-- The central square `D₀` of side about `n / 4`, §28.5 [sub:signal-5]. -/
def InCenter {n : ℕ} (o x : Sq n) : Prop :=
  8 * |(x.1.val : ℤ) - o.1.val| ≤ n ∧ 8 * |(x.2.val : ℤ) - o.2.val| ≤ n

/-- `a = 100 (a₀ + 100)`, Proposition 23 [pr:chart]. -/
def accA (a₀ : ℝ) : ℝ := 100 * (a₀ + 100)

/-- `S = Bᵀ A⁻¹ B`, §29.1 [sub:map-1]. -/
def schurS {σ β : Type*} [Fintype σ] [DecidableEq σ] (B : Matrix σ β ℝ) (A : Matrix σ σ ℝ) :
    Matrix β β ℝ := Bᵀ * A⁻¹ * B

/-- `v = Bᵀ A⁻¹ e_o`, §29.1 [sub:map-1]. -/
def schurV {σ β : Type*} [Fintype σ] [DecidableEq σ] (B : Matrix σ β ℝ) (A : Matrix σ σ ℝ) (o : σ)
    (e : β) : ℝ := (Bᵀ * A⁻¹) e o

/-- The Neumann sum of `k` terms for `A_X⁻¹`, `Σ_{j<k} (L₀⁻¹ (d + λ[X]))^j L₀⁻¹`,
§29.1 [sub:map-1]. -/
def neumann {𝕜 : Type*} [RCLike 𝕜] (M d : ℝ) (n k : ℕ) (X : Sq n → 𝕜) : Matrix (Sq n) (Sq n) 𝕜 :=
  ∑ j ∈ Finset.range k, ((dirKin 𝕜 n)⁻¹ *
    Matrix.diagonal fun x => (d : 𝕜) + X x / (Real.sqrt M : 𝕜)) ^ j * (dirKin 𝕜 n)⁻¹

/-- `c(t) = exp (-∫₀ᵗ g)` along a path, (29.7) [eq:P32]. -/
def pathC (γ : ℝ → ℝ) (t : ℝ) : ℝ := Real.exp (-∫ s in (0 : ℝ)..t, γ s)

/-- The orbit point `(X cos α + W sin α) cos z + V sin z + v'` of (29.6) [eq:P31]. -/
def orbitPt {ι : Type*} (X W V : ι → ℝ) (α : ℝ) (z : ℂ) (v' : ι → ℂ) : ι → ℂ := fun i =>
  (X i * Real.cos α + W i * Real.sin α : ℝ) * Complex.cos z + V i * Complex.sin z + v' i

/-- The Gaussian divergence of a holomorphic field. -/
def holDiv {ι : Type*} [Fintype ι] [DecidableEq ι] (b : (ι → ℂ) → ι → ℂ) (Z : ι → ℂ) : ℂ :=
  ∑ i, (fderiv ℂ b Z (Pi.single i 1) i - Z i * b Z i)

/-! ### Sums over the modes, §29.1 [sub:map-1] -/

private lemma form_sum_inv (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1), (1 : ℝ) / (j + 1) ≤ 1 + Real.log (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have h1 : (0 : ℝ) < n + 1 := by positivity
    have h2 : (0 : ℝ) < n + 1 + 1 := by positivity
    have h := Real.log_le_sub_one_of_pos (div_pos h1 h2)
    rw [Real.log_div h1.ne' h2.ne'] at h
    have h3 : ((n : ℝ) + 1) / (n + 1 + 1) - 1 = -(1 / (n + 1 + 1)) := by field_simp; ring
    push_cast
    linarith

private lemma form_sum_inv_sq (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1), (1 : ℝ) / ((j : ℝ) + 1) ^ 2 ≤ (2 : ℝ) - 1 / ((n : ℝ) + 1) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have h1 : (0 : ℝ) < n + 1 := by positivity
    have h2 : (0 : ℝ) < n + 1 + 1 := by positivity
    have h : 1 / ((n : ℝ) + 1 + 1) ^ 2 ≤ 1 / (n + 1) - 1 / (n + 1 + 1) := by
      have e : 1 / ((n : ℝ) + 1) - 1 / (n + 1 + 1) = 1 / ((n + 1) * (n + 1 + 1)) := by
        field_simp; ring
      rw [e, sq]
      exact one_div_le_one_div_of_le (by positivity)
        (mul_le_mul_of_nonneg_right (by linarith) h2.le)
    push_cast
    linarith

private lemma form_sum_two (n : ℕ) :
    ∑ j ∈ Finset.range n, ∑ k ∈ Finset.range n, (1 : ℝ) / (((j : ℝ) + 1) ^ 2 + ((k : ℝ) + 1) ^ 2) ≤
      2 * ∑ j ∈ Finset.range n, (1 : ℝ) / (j + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : (0 : ℝ) < n + 1 := by positivity
    have hA : ∑ k ∈ Finset.range n, (1 : ℝ) / (((n : ℝ) + 1) ^ 2 + ((k : ℝ) + 1) ^ 2) ≤
        n * (1 / ((n : ℝ) + 1) ^ 2) := by
      refine (Finset.sum_le_card_nsmul _ _ (1 / ((n : ℝ) + 1) ^ 2) fun k _ => ?_).trans
        (le_of_eq (by simp))
      exact one_div_le_one_div_of_le (by positivity) (le_add_of_nonneg_right (by positivity))
    have hB : ∑ k ∈ Finset.range n, (1 : ℝ) / (((k : ℝ) + 1) ^ 2 + ((n : ℝ) + 1) ^ 2) ≤
        n * (1 / ((n : ℝ) + 1) ^ 2) := by
      simpa only [add_comm] using hA
    have hC : 2 * (n * (1 / ((n : ℝ) + 1) ^ 2)) + 1 / (((n : ℝ) + 1) ^ 2 + ((n : ℝ) + 1) ^ 2) ≤
        2 * (1 / (n + 1)) := by
      have e : 2 * (n * (1 / ((n : ℝ) + 1) ^ 2)) +
          1 / (((n : ℝ) + 1) ^ 2 + ((n : ℝ) + 1) ^ 2) = (2 * n + 1 / 2) / ((n : ℝ) + 1) ^ 2 := by
        field_simp; ring
      rw [e, div_le_iff₀ (by positivity)]
      have e2 : 2 * (1 / ((n : ℝ) + 1)) * ((n : ℝ) + 1) ^ 2 = 2 * n + 2 := by field_simp
      rw [e2]; linarith
    have hS : ∑ j ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (n + 1),
        (1 : ℝ) / (((j : ℝ) + 1) ^ 2 + ((k : ℝ) + 1) ^ 2) =
        (∑ j ∈ Finset.range n, ∑ k ∈ Finset.range n,
          (1 : ℝ) / (((j : ℝ) + 1) ^ 2 + ((k : ℝ) + 1) ^ 2)) +
        (∑ k ∈ Finset.range n, (1 : ℝ) / (((k : ℝ) + 1) ^ 2 + ((n : ℝ) + 1) ^ 2)) +
        (∑ k ∈ Finset.range n, (1 : ℝ) / (((n : ℝ) + 1) ^ 2 + ((k : ℝ) + 1) ^ 2)) +
        1 / (((n : ℝ) + 1) ^ 2 + ((n : ℝ) + 1) ^ 2) := by
      simp only [Finset.sum_range_succ, Finset.sum_add_distrib]
      ring
    rw [hS, Finset.sum_range_succ (fun j : ℕ => (1 : ℝ) / (j + 1)) n]
    linarith

private lemma form_sum_modes {n : ℕ} (hn : 0 < n) :
    ∑ m : Sq n, (1 : ℝ) / (((m.1.val : ℝ) + 1) ^ 2 + ((m.2.val : ℝ) + 1) ^ 2) ≤
      2 * (1 + Real.log n) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [Fintype.sum_prod_type]
  have h1 := form_sum_two (k + 1)
  have h2 := form_sum_inv k
  simp only [Finset.sum_range] at h1 h2
  push_cast
  linarith

private lemma form_sum_modes_sq {n : ℕ} (hn : 0 < n) :
    ∑ m : Sq n, (1 : ℝ) / (((m.1.val : ℝ) + 1) ^ 2 + ((m.2.val : ℝ) + 1) ^ 2) ^ 2 ≤ 1 := by
  have h1 : ∑ j : Fin n, (1 : ℝ) / ((j.val : ℝ) + 1) ^ 2 ≤ 2 := by
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    rw [Fin.sum_univ_eq_sum_range (fun a : ℕ => (1 : ℝ) / ((a : ℝ) + 1) ^ 2)]
    have h2 : (0 : ℝ) ≤ 1 / ((k : ℝ) + 1) := by positivity
    have := form_sum_inv_sq k
    linarith
  have h0 : (0 : ℝ) ≤ ∑ j : Fin n, (1 : ℝ) / ((j.val : ℝ) + 1) ^ 2 :=
    Finset.sum_nonneg fun _ _ => by positivity
  have h3 : ∑ m : Sq n, (1 : ℝ) / (((m.1.val : ℝ) + 1) ^ 2 + ((m.2.val : ℝ) + 1) ^ 2) ^ 2 ≤
      1 / 4 * ((∑ j : Fin n, (1 : ℝ) / ((j.val : ℝ) + 1) ^ 2) *
        ∑ j : Fin n, (1 : ℝ) / ((j.val : ℝ) + 1) ^ 2) := by
    rw [Finset.sum_mul_sum, Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    have ha : (0 : ℝ) < (j.val : ℝ) + 1 := by positivity
    have hb : (0 : ℝ) < (k.val : ℝ) + 1 := by positivity
    have h4 : 4 * (((j.val : ℝ) + 1) ^ 2 * ((k.val : ℝ) + 1) ^ 2) ≤
        (((j.val : ℝ) + 1) ^ 2 + ((k.val : ℝ) + 1) ^ 2) ^ 2 := by
      nlinarith [sq_nonneg (((j.val : ℝ) + 1) ^ 2 - ((k.val : ℝ) + 1) ^ 2)]
    have e : 1 / 4 * (1 / ((j.val : ℝ) + 1) ^ 2 * (1 / ((k.val : ℝ) + 1) ^ 2)) =
        1 / (4 * (((j.val : ℝ) + 1) ^ 2 * ((k.val : ℝ) + 1) ^ 2)) := by
      field_simp
    rw [e]
    exact one_div_le_one_div_of_le (by positivity) h4
  have h5 := mul_le_mul h1 h1 h0 zero_le_two
  linarith

/-! ### The sine modes of the Dirichlet square, proof of (29.1) [eq:P26] -/

private lemma form_nbr_sum (n : ℕ) (g : ℕ → ℝ) (h0 : g 0 = 0) (h1 : g (n + 1) = 0) (x : Fin n) :
    ∑ z : Fin n, (if |(x.val : ℤ) - z.val| = 1 then g (z.val + 1) else 0) =
      g x.val + g (x.val + 2) := by
  have hsplit : ∀ z : Fin n, (if |(x.val : ℤ) - z.val| = 1 then g (z.val + 1) else 0) =
      (if z.val + 1 = x.val then g x.val else 0) +
        (if x.val + 1 = z.val then g (x.val + 2) else 0) := by
    intro z
    have e : |(x.val : ℤ) - z.val| = 1 ↔ z.val + 1 = x.val ∨ x.val + 1 = z.val := by
      rw [abs_eq zero_le_one]; omega
    by_cases a : z.val + 1 = x.val
    · have b : ¬ x.val + 1 = z.val := by omega
      rw [ite_eq_left (e.2 (Or.inl a)), ite_eq_left a, ite_eq_right b, add_zero, a]
    · by_cases b : x.val + 1 = z.val
      · rw [ite_eq_left (e.2 (Or.inr b)), ite_eq_right a, ite_eq_left b, zero_add, ← b]
      · rw [ite_eq_right (fun h => (e.1 h).elim a b), ite_eq_right a, ite_eq_right b, add_zero]
  simp only [hsplit, Finset.sum_add_distrib]
  congr 1
  · by_cases hx : x.val = 0
    · rw [hx, h0]
      exact Finset.sum_eq_zero fun z _ => by simp
    · rw [Finset.sum_eq_single (⟨x.val - 1, by omega⟩ : Fin n)]
      · exact ite_eq_left (show x.val - 1 + 1 = x.val by omega)
      · intro b _ hb
        exact ite_eq_right fun h => hb (Fin.ext (show b.val = x.val - 1 by omega))
      · simp
  · by_cases hx : x.val + 1 < n
    · rw [Finset.sum_eq_single (⟨x.val + 1, hx⟩ : Fin n)]
      · exact ite_eq_left rfl
      · intro b _ hb
        exact ite_eq_right fun h => hb (Fin.ext (show b.val = x.val + 1 by omega))
      · simp
    · have e : x.val + 2 = n + 1 := by omega
      rw [e, h1]
      exact Finset.sum_eq_zero fun z _ => by simp

private lemma form_sine {n : ℕ} (hn : 0 < n) :
    ∃ (U : Matrix (Fin n) (Fin n) ℝ) (μ : Fin n → ℝ), Uᵀ * U = 1 ∧
      (∀ x j, U x j ^ 2 ≤ 2 / ((n : ℝ) + 1)) ∧
      (∀ j : Fin n, 4 * ((j.val : ℝ) + 1) ^ 2 / ((n : ℝ) + 1) ^ 2 ≤ μ j) ∧
      ∀ x j, ∑ z : Fin n, ((if x = z then 2 else 0) +
        if |(x.val : ℤ) - z.val| = 1 then -1 else 0) * U z j = μ j * U x j := by
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  set θ : Fin n → ℝ := fun j => Real.pi * ((j.val : ℝ) + 1) / ((n : ℝ) + 1) with hθ
  set c : ℝ := Real.sqrt (2 / ((n : ℝ) + 1)) with hc
  set U : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.of fun x j => c * Real.sin (θ j * ((x.val : ℝ) + 1)) with hU
  set μ : Fin n → ℝ := fun j => 2 - 2 * Real.cos (θ j) with hμ
  have hθ0 : ∀ j, 0 < θ j := fun j => by
    have := Real.pi_pos
    simp only [hθ]; positivity
  have hθπ : ∀ j, θ j < Real.pi := fun j => by
    have h1 : (j.val : ℝ) + 1 < n + 1 := by
      have : (j.val : ℝ) < n := by exact_mod_cast j.isLt
      linarith
    simp only [hθ]
    rw [div_lt_iff₀ hn1]
    exact mul_lt_mul_of_pos_left h1 Real.pi_pos
  have hθn : ∀ j : Fin n, θ j * ((n : ℝ) + 1) = ((j.val + 1 : ℕ) : ℝ) * Real.pi := fun j => by
    simp only [hθ]; push_cast; field_simp
  have heig : ∀ x j, ∑ z : Fin n, ((if x = z then 2 else 0) +
      if |(x.val : ℤ) - z.val| = 1 then -1 else 0) * U z j = μ j * U x j := by
    intro x j
    have h := form_nbr_sum n (fun m : ℕ => Real.sin (θ j * m)) (by simp)
      (by push_cast; rw [hθn]; exact Real.sin_nat_mul_pi _) x
    push_cast at h
    have h2 : ∑ z : Fin n, ((if x = z then 2 else 0) +
        if |(x.val : ℤ) - z.val| = 1 then -1 else 0) * U z j =
        2 * U x j - c * ∑ z : Fin n,
          (if |(x.val : ℤ) - z.val| = 1 then Real.sin (θ j * ((z.val : ℝ) + 1)) else 0) := by
      simp only [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq,
        Finset.mem_univ, ite_true]
      rw [Finset.mul_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
      congr 1
      refine Finset.sum_congr rfl fun z _ => ?_
      split_ifs
      · simp only [hU, Matrix.of_apply]; ring
      · simp
    rw [h2, h]
    have e1 : θ j * (x.val : ℝ) = θ j * ((x.val : ℝ) + 1) - θ j := by ring
    have e2 : θ j * ((x.val : ℝ) + 2) = θ j * ((x.val : ℝ) + 1) + θ j := by ring
    rw [e1, e2, Real.sin_sub, Real.sin_add]
    simp only [hU, hμ, Matrix.of_apply]
    ring
  have hsum : ∀ j, ∑ x : Fin n, Real.sin (θ j * ((x.val : ℝ) + 1)) ^ 2 = ((n : ℝ) + 1) / 2 := by
    intro j
    have hs : 0 < Real.sin (θ j) := Real.sin_pos_of_pos_of_lt_pi (hθ0 j) (hθπ j)
    have htel : ∑ m ∈ Finset.range (n + 1), Real.cos (2 * θ j * m) = 0 := by
      have h := Finset.sum_range_sub (fun m : ℕ => Real.sin (2 * θ j * m - θ j)) (n + 1)
      have h1 : ∀ m : ℕ, Real.sin (2 * θ j * ((m + 1 : ℕ) : ℝ) - θ j) -
          Real.sin (2 * θ j * m - θ j) = 2 * Real.sin (θ j) * Real.cos (2 * θ j * m) := by
        intro m
        have e : 2 * θ j * ((m + 1 : ℕ) : ℝ) - θ j = 2 * θ j * m + θ j := by push_cast; ring
        rw [e, Real.sin_add, Real.sin_sub]; ring
      have h2 : 2 * θ j * ((n + 1 : ℕ) : ℝ) - θ j =
          ((j.val + 1 : ℕ) : ℝ) * (2 * Real.pi) - θ j := by
        have := hθn j
        push_cast at this ⊢
        linear_combination 2 * this
      simp only [h1] at h
      rw [← Finset.mul_sum, h2, Real.sin_nat_mul_two_pi_sub] at h
      simp only [Nat.cast_zero, mul_zero, zero_sub, Real.sin_neg, sub_self] at h
      exact (mul_eq_zero.1 h).resolve_left (by positivity)
    rw [Finset.sum_range_succ'] at htel
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, mul_zero, Real.cos_zero] at htel
    rw [Fin.sum_univ_eq_sum_range (fun x : ℕ => Real.sin (θ j * ((x : ℝ) + 1)) ^ 2)]
    have h3 : ∀ x : ℕ, Real.sin (θ j * ((x : ℝ) + 1)) ^ 2 =
        1 / 2 - Real.cos (2 * θ j * ((x : ℝ) + 1)) / 2 := by
      intro x
      rw [Real.sin_sq_eq_half_sub, mul_assoc]
    simp only [h3]
    have h4 : ∑ x ∈ Finset.range n, Real.cos (2 * θ j * ((x : ℝ) + 1)) / 2 =
        (∑ x ∈ Finset.range n, Real.cos (2 * θ j * ((x : ℝ) + 1))) / 2 :=
      (Finset.sum_div _ _ _).symm
    rw [Finset.sum_sub_distrib, h4, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    linarith
  have hc2 : c ^ 2 = 2 / ((n : ℝ) + 1) := Real.sq_sqrt (by positivity)
  have hTs : ∀ x z : Fin n, ((if x = z then (2 : ℝ) else 0) +
      if |(x.val : ℤ) - z.val| = 1 then -1 else 0) =
      ((if z = x then 2 else 0) + if |(z.val : ℤ) - x.val| = 1 then -1 else 0) := by
    intro x z
    rw [abs_sub_comm]
    simp only [eq_comm]
  have horth : Uᵀ * U = 1 := by
    ext j k
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    by_cases hjk : j = k
    · subst hjk
      have e : ∑ x, U x j * U x j =
          c ^ 2 * ∑ x : Fin n, Real.sin (θ j * ((x.val : ℝ) + 1)) ^ 2 := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun x _ => by simp only [hU, Matrix.of_apply]; ring
      rw [e, hsum, hc2, Matrix.one_apply_eq]
      field_simp
    · rw [Matrix.one_apply_ne hjk]
      have hne : μ j ≠ μ k := by
        intro h
        have h1 : Real.cos (θ j) = Real.cos (θ k) := by simp only [hμ] at h; linarith
        have h2 := Real.injOn_cos ⟨(hθ0 j).le, (hθπ j).le⟩ ⟨(hθ0 k).le, (hθπ k).le⟩ h1
        simp only [hθ] at h2
        rw [div_left_inj₀ hn1.ne'] at h2
        have h3 := mul_left_cancel₀ Real.pi_ne_zero h2
        have h4 : (j.val : ℝ) = k.val := by linarith
        exact hjk (Fin.ext (by exact_mod_cast h4))
      have h1 : μ j * ∑ x, U x j * U x k = μ k * ∑ x, U x j * U x k := by
        calc μ j * ∑ x, U x j * U x k
            = ∑ x, (∑ z, ((if x = z then 2 else 0) +
                if |(x.val : ℤ) - z.val| = 1 then -1 else 0) * U z j) * U x k := by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun x _ => by rw [heig]; ring
          _ = ∑ z, U z j * ∑ x, ((if z = x then 2 else 0) +
                if |(z.val : ℤ) - x.val| = 1 then -1 else 0) * U x k := by
              simp only [Finset.sum_mul, Finset.mul_sum]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun x _ => ?_
              rw [hTs x z]; ring
          _ = μ k * ∑ x, U x j * U x k := by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun x _ => by rw [heig]; ring
      have h2 : (μ j - μ k) * ∑ x, U x j * U x k = 0 := by rw [sub_mul, h1, sub_self]
      exact (mul_eq_zero.1 h2).resolve_left (sub_ne_zero.2 hne)
  refine ⟨U, μ, horth, fun x j => ?_, fun j => ?_, heig⟩
  · simp only [hU, Matrix.of_apply]
    rw [mul_pow, hc2]
    exact mul_le_of_le_one_right (by positivity) (Real.sin_sq_le_one _)
  · have h1 : ((j.val : ℝ) + 1) / ((n : ℝ) + 1) ≤ Real.sin (θ j / 2) := by
      have h := Real.mul_le_sin (x := θ j / 2) (by have := hθ0 j; linarith)
        (by have := hθπ j; linarith)
      refine le_trans (le_of_eq ?_) h
      have := Real.pi_ne_zero
      simp only [hθ]; field_simp
    have h2 : μ j = 4 * Real.sin (θ j / 2) ^ 2 := by
      rw [Real.sin_sq_eq_half_sub, show 2 * (θ j / 2) = θ j by ring]
      simp only [hμ]; ring
    rw [h2, mul_div_assoc, ← div_pow]
    gcongr

/-- A factor `B` of the kinetic inverse `G = B Bᵀ` from the sine modes, with the bounds of the
diagonal and of the rows of `G`. -/
private lemma form_root {n : ℕ} (hn : 0 < n) :
    ∃ (B : Matrix (Sq n) (Sq n) ℝ) (w : Sq n → ℝ), dirKin ℝ n * (B * Bᵀ) = 1 ∧
      Bᵀ * dirKin ℝ n * B = 1 ∧ Bᵀ * B = Matrix.diagonal w ∧
      (∀ m, w m ≤ ((n : ℝ) + 1) ^ 2 / 8) ∧ (∀ x, (B * Bᵀ) x x ≤ 2 * (1 + Real.log n)) ∧
      ∀ x, ∑ z, (B * Bᵀ) x z ^ 2 ≤ (n : ℝ) ^ 2 := by
  obtain ⟨U, μ, horth, hsup, hμ, heig⟩ := form_sine hn
  have horth' : U * Uᵀ = 1 := mul_eq_one_comm.1 horth
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  set lam : Sq n → ℝ := fun m => μ m.1 + μ m.2 with hlamd
  have hlam : ∀ m : Sq n, 4 * (((m.1.val : ℝ) + 1) ^ 2 + ((m.2.val : ℝ) + 1) ^ 2) /
      ((n : ℝ) + 1) ^ 2 ≤ lam m := by
    intro m
    rw [mul_add, add_div]
    exact add_le_add (hμ m.1) (hμ m.2)
  have hlp : ∀ m, 0 < lam m := fun m => lt_of_lt_of_le (by positivity) (hlam m)
  set B : Matrix (Sq n) (Sq n) ℝ :=
    Matrix.of fun x m => U x.1 m.1 * U x.2 m.2 / Real.sqrt (lam m) with hB
  have hss : ∀ m, Real.sqrt (lam m) * Real.sqrt (lam m) = lam m := fun m =>
    Real.mul_self_sqrt (hlp m).le
  have hdec : ∀ x z : Sq n, dirKin ℝ n x z =
      ((if x.1 = z.1 then (2 : ℝ) else 0) +
        if |(x.1.val : ℤ) - z.1.val| = 1 then -1 else 0) * (if x.2 = z.2 then 1 else 0) +
      (if x.1 = z.1 then (1 : ℝ) else 0) * ((if x.2 = z.2 then (2 : ℝ) else 0) +
        if |(x.2.val : ℤ) - z.2.val| = 1 then -1 else 0) := by
    intro x z
    simp only [dirKin, Matrix.of_apply, Prod.ext_iff]
    by_cases h1 : x.1 = z.1
    · by_cases h2 : x.2 = z.2
      · simp [h1, h2]; norm_num
      · simp [h1, h2]
    · by_cases h2 : x.2 = z.2
      · simp [h1, h2]
      · have a1 : (x.1.val : ℤ) - z.1.val ≠ 0 := fun h => h1 (Fin.ext (by omega))
        have a2 : (x.2.val : ℤ) - z.2.val ≠ 0 := fun h => h2 (Fin.ext (by omega))
        have a3 : ¬ |(x.1.val : ℤ) - z.1.val| + |(x.2.val : ℤ) - z.2.val| = 1 := by
          have := abs_pos.2 a1
          have := abs_pos.2 a2
          omega
        simp [h1, h2, a3]
  have hLB : dirKin ℝ n * B = B * Matrix.diagonal lam := by
    ext x m
    rw [Matrix.mul_diagonal, Matrix.mul_apply]
    have key : ∀ (a b u v : Fin n → ℝ),
        ∑ z : Sq n, (a z.1 * (if x.2 = z.2 then 1 else 0) +
          (if x.1 = z.1 then 1 else 0) * b z.2) * (u z.1 * v z.2) =
        (∑ i, a i * u i) * v x.2 + u x.1 * ∑ i, b i * v i := by
      intro a b u v
      have e : ∀ z : Sq n, (a z.1 * (if x.2 = z.2 then 1 else 0) +
          (if x.1 = z.1 then 1 else 0) * b z.2) * (u z.1 * v z.2) =
          (a z.1 * u z.1) * (if x.2 = z.2 then v z.2 else 0) +
            (if x.1 = z.1 then u z.1 else 0) * (b z.2 * v z.2) := by
        intro z
        split_ifs <;> ring
      simp only [e, Finset.sum_add_distrib, Fintype.sum_prod_type, ← Finset.mul_sum,
        ← Finset.sum_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    have h := key (fun i => (if x.1 = i then (2 : ℝ) else 0) +
        if |(x.1.val : ℤ) - i.val| = 1 then -1 else 0)
      (fun i => (if x.2 = i then (2 : ℝ) else 0) +
        if |(x.2.val : ℤ) - i.val| = 1 then -1 else 0) (fun i => U i m.1) (fun i => U i m.2)
    rw [heig, heig] at h
    have e : ∑ z, dirKin ℝ n x z * B z m =
        (∑ z : Sq n, dirKin ℝ n x z * (U z.1 m.1 * U z.2 m.2)) / Real.sqrt (lam m) := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun z _ => by simp only [hB, Matrix.of_apply]; ring
    rw [e]
    simp only [hdec x]
    rw [h]
    simp only [hB, hlamd, Matrix.of_apply]
    ring
  have hBB : Bᵀ * B = Matrix.diagonal fun m => (lam m)⁻¹ := by
    ext m m'
    have e : (Bᵀ * B) m m' = (Uᵀ * U) m.1 m'.1 * (Uᵀ * U) m.2 m'.2 /
        (Real.sqrt (lam m) * Real.sqrt (lam m')) := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply]
      rw [Finset.sum_mul_sum, ← Fintype.sum_prod_type', Finset.sum_div]
      exact Finset.sum_congr rfl fun x _ => by
        simp only [hB, Matrix.of_apply]; rw [div_mul_div_comm]; ring
    rw [e, horth]
    by_cases h : m = m'
    · subst h
      rw [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, Matrix.one_apply_eq, one_mul, hss,
        one_div]
    · rw [Matrix.diagonal_apply_ne _ h]
      have h' : m.1 ≠ m'.1 ∨ m.2 ≠ m'.2 := by
        by_contra hc
        rw [not_or, not_not, not_not] at hc
        exact h (Prod.ext hc.1 hc.2)
      rcases h' with h' | h' <;> simp [Matrix.one_apply_ne h']
  have h2 : Bᵀ * dirKin ℝ n * B = 1 := by
    rw [Matrix.mul_assoc, hLB, ← Matrix.mul_assoc, hBB, Matrix.diagonal_mul_diagonal,
      ← Matrix.diagonal_one]
    congr 1
    funext m
    exact inv_mul_cancel₀ (hlp m).ne'
  have h1 : dirKin ℝ n * (B * Bᵀ) = 1 := by
    rw [← Matrix.mul_assoc, hLB]
    ext x z
    have e : (B * Matrix.diagonal lam * Bᵀ) x z = (U * Uᵀ) x.1 z.1 * (U * Uᵀ) x.2 z.2 := by
      rw [Matrix.mul_apply, Matrix.mul_apply (M := U), Matrix.mul_apply (M := U),
        Finset.sum_mul_sum]
      refine Eq.trans ?_ (Fintype.sum_prod_type
        (fun m : Sq n => U x.1 m.1 * Uᵀ m.1 z.1 * (U x.2 m.2 * Uᵀ m.2 z.2)))
      refine Finset.sum_congr rfl fun m _ => ?_
      have hs0 : Real.sqrt (lam m) ≠ 0 := (Real.sqrt_pos.2 (hlp m)).ne'
      have e1 : lam m / (Real.sqrt (lam m) * Real.sqrt (lam m)) = 1 := by
        rw [hss]; exact div_self (hlp m).ne'
      simp only [Matrix.mul_diagonal, Matrix.transpose_apply, hB, Matrix.of_apply]
      calc U x.1 m.1 * U x.2 m.2 / Real.sqrt (lam m) * lam m *
            (U z.1 m.1 * U z.2 m.2 / Real.sqrt (lam m))
          = U x.1 m.1 * U z.1 m.1 * (U x.2 m.2 * U z.2 m.2) *
            (lam m / (Real.sqrt (lam m) * Real.sqrt (lam m))) := by field_simp
        _ = U x.1 m.1 * U z.1 m.1 * (U x.2 m.2 * U z.2 m.2) := by rw [e1, mul_one]
    rw [e, horth']
    by_cases h : x = z
    · subst h
      simp
    · rw [Matrix.one_apply_ne h]
      have h' : x.1 ≠ z.1 ∨ x.2 ≠ z.2 := by
        by_contra hc
        rw [not_or, not_not, not_not] at hc
        exact h (Prod.ext hc.1 hc.2)
      rcases h' with h' | h' <;> simp [Matrix.one_apply_ne h']
  have hsq : ∀ x m : Sq n, B x m ^ 2 ≤ 4 / ((n : ℝ) + 1) ^ 2 / lam m := by
    intro x m
    have e : B x m ^ 2 = U x.1 m.1 ^ 2 * U x.2 m.2 ^ 2 / lam m := by
      simp only [hB, Matrix.of_apply]
      rw [div_pow, mul_pow, Real.sq_sqrt (hlp m).le]
    rw [e]
    refine div_le_div_of_nonneg_right ?_ (hlp m).le
    have h := mul_le_mul (hsup x.1 m.1) (hsup x.2 m.2) (sq_nonneg _) (by positivity)
    refine h.trans (le_of_eq ?_)
    field_simp
    norm_num
  have hinv : ∀ m : Sq n, (lam m)⁻¹ ≤
      ((n : ℝ) + 1) ^ 2 / (4 * (((m.1.val : ℝ) + 1) ^ 2 + ((m.2.val : ℝ) + 1) ^ 2)) := by
    intro m
    have h := inv_anti₀ (by positivity) (hlam m)
    rwa [inv_div] at h
  have hmode : ∀ x m : Sq n, B x m ^ 2 ≤
      1 / (((m.1.val : ℝ) + 1) ^ 2 + ((m.2.val : ℝ) + 1) ^ 2) := by
    intro x m
    refine (hsq x m).trans ?_
    rw [div_eq_mul_inv]
    refine (mul_le_mul_of_nonneg_left (hinv m) (by positivity)).trans (le_of_eq ?_)
    have : (0 : ℝ) < ((m.1.val : ℝ) + 1) ^ 2 + ((m.2.val : ℝ) + 1) ^ 2 := by positivity
    field_simp
  refine ⟨B, fun m => (lam m)⁻¹, h1, h2, hBB, fun m => ?_, fun x => ?_, fun x => ?_⟩
  · refine (hinv m).trans (div_le_div_of_nonneg_left (by positivity) (by norm_num) ?_)
    have a1 : (1 : ℝ) ≤ ((m.1.val : ℝ) + 1) ^ 2 :=
      one_le_pow₀ (le_add_of_nonneg_left (Nat.cast_nonneg _))
    have a2 : (1 : ℝ) ≤ ((m.2.val : ℝ) + 1) ^ 2 :=
      one_le_pow₀ (le_add_of_nonneg_left (Nat.cast_nonneg _))
    linarith
  · have e : (B * Bᵀ) x x = ∑ m, B x m ^ 2 := by
      rw [Matrix.mul_apply]
      exact Finset.sum_congr rfl fun m _ => by rw [Matrix.transpose_apply, sq]
    rw [e]
    exact (Finset.sum_le_sum fun m _ => hmode x m).trans (form_sum_modes hn)
  · have e : ∑ z, (B * Bᵀ) x z ^ 2 = ∑ m, B x m ^ 2 * (lam m)⁻¹ := by
      have e1 : ∑ z, (B * Bᵀ) x z ^ 2 = ((B * Bᵀ) * (B * Bᵀ)ᵀ) x x := by
        rw [Matrix.mul_apply]
        exact Finset.sum_congr rfl fun z _ => by rw [Matrix.transpose_apply, sq]
      have e2 : (B * Bᵀ) * (B * Bᵀ)ᵀ = B * (Bᵀ * B) * Bᵀ := by
        rw [Matrix.transpose_mul, Matrix.transpose_transpose]
        simp only [Matrix.mul_assoc]
      rw [e1, e2, hBB, Matrix.mul_apply]
      exact Finset.sum_congr rfl fun m _ => by
        rw [Matrix.mul_diagonal, Matrix.transpose_apply]; ring
    have hterm : ∀ m : Sq n, B x m ^ 2 * (lam m)⁻¹ ≤ ((n : ℝ) + 1) ^ 2 / 4 *
        (1 / (((m.1.val : ℝ) + 1) ^ 2 + ((m.2.val : ℝ) + 1) ^ 2) ^ 2) := by
      intro m
      have hq : (0 : ℝ) < ((m.1.val : ℝ) + 1) ^ 2 + ((m.2.val : ℝ) + 1) ^ 2 := by positivity
      have hl := inv_nonneg.2 (hlp m).le
      have h3 := mul_le_mul_of_nonneg_right (hsq x m) hl
      refine h3.trans ?_
      rw [div_eq_mul_inv, mul_assoc]
      refine (mul_le_mul_of_nonneg_left (mul_le_mul (hinv m) (hinv m) hl (by positivity))
        (by positivity)).trans (le_of_eq ?_)
      field_simp
    rw [e]
    refine (Finset.sum_le_sum fun m _ => hterm m).trans ?_
    rw [← Finset.mul_sum]
    refine (mul_le_mul_of_nonneg_left (form_sum_modes_sq hn) (by positivity)).trans ?_
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith

/-! ### The kinetic metric -/

private lemma form_dirKin_map (n : ℕ) :
    dirKin ℂ n = Complex.ofRealHom.mapMatrix (dirKin ℝ n) := by
  ext x z
  simp only [dirKin, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply,
    Complex.ofRealHom_eq_coe]
  split_ifs <;> simp

private lemma form_coords {n : ℕ} {B : Matrix (Sq n) (Sq n) ℝ} {w : Sq n → ℝ}
    (h1 : dirKin ℝ n * (B * Bᵀ) = 1) (h2 : Bᵀ * dirKin ℝ n * B = 1)
    (h3 : Bᵀ * B = Matrix.diagonal w) (f : Sq n → ℂ) :
    ∃ b : Sq n → ℂ, (∀ x, f x = ∑ m, (B x m : ℂ) * b m) ∧
      star f ⬝ᵥ (dirKin ℂ n *ᵥ f) = ((∑ m, ‖b m‖ ^ 2 : ℝ) : ℂ) ∧
      ∑ x, ‖f x‖ ^ 2 = ∑ m, w m * ‖b m‖ ^ 2 := by
  set B' : Matrix (Sq n) (Sq n) ℂ := Complex.ofRealHom.mapMatrix B with hB'
  have hT : B'ᵀ = Complex.ofRealHom.mapMatrix Bᵀ := by
    rw [hB', RingHom.mapMatrix_apply, RingHom.mapMatrix_apply, Matrix.transpose_map]
  have hH : B'ᴴ = B'ᵀ := by
    ext i j
    simp [hB']
  have h1' : dirKin ℂ n * (B' * B'ᵀ) = 1 := by
    rw [form_dirKin_map, hT, hB', ← map_mul, ← map_mul, h1, map_one]
  have h2' : B'ᵀ * dirKin ℂ n * B' = 1 := by
    rw [form_dirKin_map, hT, hB', ← map_mul, ← map_mul, h2, map_one]
  have h3' : B'ᵀ * B' = Matrix.diagonal fun m => (w m : ℂ) := by
    rw [hT, hB', ← map_mul, h3, RingHom.mapMatrix_apply, Matrix.diagonal_map (map_zero _)]
    rfl
  set b : Sq n → ℂ := (B'ᵀ * dirKin ℂ n) *ᵥ f with hb
  have hf : B' *ᵥ b = f := by
    rw [hb, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, mul_eq_one_comm.1 h1', Matrix.one_mulVec]
  have hstar : star f = star b ᵥ* B'ᵀ := by
    rw [← hf, Matrix.star_mulVec, hH]
  have hnorm : ∀ z : ℂ, star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := fun z => by
    rw [Complex.star_def, Complex.conj_mul']; push_cast; rfl
  refine ⟨b, fun x => ?_, ?_, ?_⟩
  · conv_lhs => rw [← hf]
    rfl
  · have e : star f ⬝ᵥ (dirKin ℂ n *ᵥ f) = star b ⬝ᵥ b := by
      rw [hstar, ← Matrix.dotProduct_mulVec]
      conv_lhs => rw [← hf]
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, h2', Matrix.one_mulVec]
    rw [e, Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun m _ => hnorm (b m)
  · have e : star f ⬝ᵥ f = star b ⬝ᵥ (Matrix.diagonal (fun m => (w m : ℂ)) *ᵥ b) := by
      rw [hstar, ← Matrix.dotProduct_mulVec]
      conv_lhs => rw [← hf]
      rw [Matrix.mulVec_mulVec, h3']
    have e1 : star f ⬝ᵥ f = ((∑ x, ‖f x‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]
      exact Finset.sum_congr rfl fun x _ => hnorm (f x)
    have e2 : star b ⬝ᵥ (Matrix.diagonal (fun m => (w m : ℂ)) *ᵥ b) =
        ((∑ m, w m * ‖b m‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Matrix.mulVec_diagonal, Complex.ofReal_mul, ← hnorm, Pi.star_apply]
      ring
    rw [e1, e2] at e
    exact_mod_cast e

/-- The kinetic form is real and nonnegative; lowest eigenvalue and point values. -/
private lemma form_basic {n : ℕ} (hn : 0 < n) (f : Sq n → ℂ) :
    0 ≤ kinForm f ∧ star f ⬝ᵥ (dirKin ℂ n *ᵥ f) = (kinForm f : ℂ) ∧
      ∑ x, ‖f x‖ ^ 2 ≤ ((n : ℝ) + 1) ^ 2 / 8 * kinForm f ∧
      ∀ x, ‖f x‖ ^ 2 ≤ 2 * (1 + Real.log n) * kinForm f := by
  obtain ⟨B, w, h1, h2, h3, hw, hd, -⟩ := form_root hn
  obtain ⟨b, hb, hk, hs⟩ := form_coords h1 h2 h3 f
  have hkin : kinForm f = ∑ m, ‖b m‖ ^ 2 := by
    rw [kinForm, hk, Complex.ofReal_re]
  have h0 : 0 ≤ kinForm f := hkin ▸ Finset.sum_nonneg fun _ _ => sq_nonneg _
  refine ⟨h0, hkin ▸ hk, ?_, fun x => ?_⟩
  · rw [hs, hkin, Finset.mul_sum]
    exact Finset.sum_le_sum fun m _ => mul_le_mul_of_nonneg_right (hw m) (sq_nonneg _)
  · have h4 : ‖f x‖ ≤ ∑ m, |B x m| * ‖b m‖ := by
      rw [hb x]
      refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun m _ => ?_))
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have h5 : ‖f x‖ ^ 2 ≤ (∑ m, |B x m| ^ 2) * ∑ m, ‖b m‖ ^ 2 :=
      (pow_le_pow_left₀ (norm_nonneg _) h4 2).trans (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)
    have h6 : ∑ m, |B x m| ^ 2 = (B * Bᵀ) x x := by
      rw [Matrix.mul_apply]
      exact Finset.sum_congr rfl fun m _ => by rw [sq_abs, Matrix.transpose_apply, sq]
    rw [h6, ← hkin] at h5
    exact h5.trans (mul_le_mul_of_nonneg_right (hd x) h0)

private lemma form_vlen_le {n : ℕ} (hn : 0 < n) (f : Sq n → ℂ) :
    vlen f ≤ n * Real.sqrt (kinForm f) := by
  obtain ⟨h0, -, h1, -⟩ := form_basic hn f
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h2 : ((n : ℝ) + 1) ^ 2 / 8 ≤ (n : ℝ) ^ 2 := by nlinarith
  refine (Real.sqrt_le_sqrt (h1.trans (mul_le_mul_of_nonneg_right h2 h0))).trans (le_of_eq ?_)
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Nat.cast_nonneg _)]

private lemma form_abs_le {n : ℕ} (hn : 0 < n) (f : Sq n → ℂ) (x : Sq n) :
    ‖f x‖ ≤ Real.sqrt (2 * (1 + Real.log n)) * Real.sqrt (kinForm f) := by
  have h := (form_basic hn f).2.2.2 x
  have hl := Real.log_natCast_nonneg n
  rw [← Real.sqrt_mul (by linarith), ← Real.sqrt_sq (norm_nonneg (f x))]
  exact Real.sqrt_le_sqrt h

private lemma form_cs {ι : Type*} [Fintype ι] (f g : ι → ℂ) :
    ∑ x, ‖f x‖ * ‖g x‖ ≤ vlen f * vlen g :=
  Real.sum_mul_le_sqrt_mul_sqrt _ _ _

/-! ### Form bounds -/

private lemma form_of_small {n : ℕ} (hn : 0 < n) (M d : ℝ) (X : Sq n → ℂ) {θ t : ℝ} (hθ : 0 ≤ θ)
    (hX : ∀ x, ‖(d : ℂ) + X x / (Real.sqrt M : ℂ)‖ ≤ θ) (ht : θ * (((n : ℝ) + 1) ^ 2 / 8) ≤ t) :
    FormLe M d n X t := by
  intro f g
  have k : ∀ f : Sq n → ℂ,
      vlen f ≤ Real.sqrt (((n : ℝ) + 1) ^ 2 / 8) * Real.sqrt (kinForm f) := by
    intro f
    rw [← Real.sqrt_mul (by positivity)]
    exact Real.sqrt_le_sqrt (form_basic hn f).2.2.1
  calc ‖∑ x, star (f x) * ((d : ℂ) + X x / (Real.sqrt M : ℂ)) * g x‖
      ≤ ∑ x, θ * (‖f x‖ * ‖g x‖) := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => ?_)
        rw [norm_mul, norm_mul, norm_star]
        have := mul_le_mul_of_nonneg_right (hX x)
          (mul_nonneg (norm_nonneg (f x)) (norm_nonneg (g x)))
        linarith
    _ ≤ θ * (vlen f * vlen g) := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (form_cs f g) hθ
    _ ≤ θ * ((Real.sqrt (((n : ℝ) + 1) ^ 2 / 8) * Real.sqrt (kinForm f)) *
          (Real.sqrt (((n : ℝ) + 1) ^ 2 / 8) * Real.sqrt (kinForm g))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul (k f) (k g) (Real.sqrt_nonneg _) (by positivity)) hθ
    _ = θ * (((n : ℝ) + 1) ^ 2 / 8) * (Real.sqrt (kinForm f) * Real.sqrt (kinForm g)) := by
        rw [mul_mul_mul_comm, Real.mul_self_sqrt (by positivity), mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_right ht (by positivity)

private lemma form_add {M d d' t t' : ℝ} {n : ℕ} {X Y : Sq n → ℂ} (h : FormLe M d n X t)
    (h' : FormLe M d' n Y t') : FormLe M (d + d') n (X + Y) (t + t') := by
  intro f g
  have e : ∑ x, star (f x) * (((d + d' : ℝ) : ℂ) + (X + Y) x / (Real.sqrt M : ℂ)) * g x =
      (∑ x, star (f x) * ((d : ℂ) + X x / (Real.sqrt M : ℂ)) * g x) +
        ∑ x, star (f x) * ((d' : ℂ) + Y x / (Real.sqrt M : ℂ)) * g x := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Pi.add_apply]; push_cast; ring
  rw [e, add_mul]
  exact (norm_add_le _ _).trans (add_le_add (h f g) (h' f g))

/-- The form bound keeps a lower bound of `⟨g, A_X g⟩` in the kinetic metric. -/
private lemma form_coercive {M d t : ℝ} {n : ℕ} (hn : 0 < n) {X : Sq n → ℂ}
    (h : FormLe M d n X t) (g : Sq n → ℂ) :
    (1 - t) * kinForm g ≤ ‖star g ⬝ᵥ (chartPencil M d n X *ᵥ g)‖ := by
  obtain ⟨h0, hk, -, -⟩ := form_basic hn g
  have e : star g ⬝ᵥ (chartPencil M d n X *ᵥ g) =
      (kinForm g : ℂ) - ∑ x, star (g x) * ((d : ℂ) + X x / (Real.sqrt M : ℂ)) * g x := by
    have e0 : chartPencil M d n X =
        dirKin ℂ n - Matrix.diagonal fun x => (d : ℂ) + X x / (Real.sqrt M : ℂ) := rfl
    rw [e0, Matrix.sub_mulVec, dotProduct_sub, hk]
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Matrix.mulVec_diagonal, Pi.star_apply, mul_assoc]
  have h1 := h g g
  rw [Real.mul_self_sqrt h0] at h1
  have h2 := norm_sub_norm_le (kinForm g : ℂ)
    (∑ x, star (g x) * ((d : ℂ) + X x / (Real.sqrt M : ℂ)) * g x)
  rw [Complex.norm_real, Real.norm_of_nonneg h0, ← e] at h2
  linarith

/-- The inverse of a matrix that is coercive in the kinetic metric. -/
private lemma form_solve {n : ℕ} (hn : 0 < n) (A : Matrix (Sq n) (Sq n) ℂ) {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ g : Sq n → ℂ, kinForm g ≤ K * ‖star g ⬝ᵥ (A *ᵥ g)‖) :
    IsUnit A.det ∧ (∀ v, vlen (A⁻¹ *ᵥ v) ≤ K * n ^ 2 * vlen v) ∧
      (∀ v, Real.sqrt (kinForm (A⁻¹ *ᵥ v)) ≤ K * n * vlen v) ∧
      ∀ x z, ‖A⁻¹ x z‖ ≤ K * (2 * (1 + Real.log n)) := by
  have hdet : A.det ≠ 0 := by
    intro hd
    obtain ⟨g, hg, hAg⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hd
    have h1 := h g
    rw [hAg, dotProduct_zero, norm_zero, mul_zero] at h1
    have h2 : ∑ x, ‖g x‖ ^ 2 ≤ 0 :=
      (form_basic hn g).2.2.1.trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) h1)
    refine hg (funext fun x => ?_)
    have h3 := (Finset.single_le_sum (f := fun x => ‖g x‖ ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ x)).trans h2
    exact norm_eq_zero.1 (sq_eq_zero_iff.1 (le_antisymm h3 (sq_nonneg _)))
  have hu : IsUnit A.det := isUnit_iff_ne_zero.2 hdet
  have hAv : ∀ v, A *ᵥ (A⁻¹ *ᵥ v) = v := fun v => by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hu, Matrix.one_mulVec]
  have hroot : ∀ (g : Sq n → ℂ) (a : ℝ), 0 ≤ a → kinForm g ≤ a * Real.sqrt (kinForm g) →
      Real.sqrt (kinForm g) ≤ a := by
    intro g a ha hg
    have h0 := (form_basic hn g).1
    rcases (Real.sqrt_nonneg (kinForm g)).eq_or_lt with h1 | h1
    · rw [← h1]; exact ha
    · exact le_of_mul_le_mul_right ((Real.mul_self_sqrt h0).le.trans hg) h1
  have hk : ∀ v, Real.sqrt (kinForm (A⁻¹ *ᵥ v)) ≤ K * n * vlen v := by
    intro v
    set g := A⁻¹ *ᵥ v with hg
    have h1 := h g
    rw [hg, hAv, ← hg] at h1
    have h2 : ‖star g ⬝ᵥ v‖ ≤ vlen g * vlen v := by
      refine le_trans ?_ (form_cs g v)
      refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun x _ => ?_))
      rw [norm_mul, Pi.star_apply, norm_star]
    have hv : 0 ≤ vlen v := Real.sqrt_nonneg _
    refine hroot g _ (by positivity) (h1.trans ?_)
    calc K * ‖star g ⬝ᵥ v‖ ≤ K * (n * Real.sqrt (kinForm g) * vlen v) :=
          mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_right
            (form_vlen_le hn g) hv)) hK
      _ = _ := by ring
  refine ⟨hu, fun v => ?_, hk, fun x z => ?_⟩
  · refine (form_vlen_le hn _).trans ?_
    refine (mul_le_mul_of_nonneg_left (hk v) (Nat.cast_nonneg _)).trans (le_of_eq ?_)
    ring
  · have hl := Real.log_natCast_nonneg n
    set g := A⁻¹ *ᵥ Pi.single z (1 : ℂ) with hg
    have hgx : ∀ x, g x = A⁻¹ x z := fun x => by
      rw [hg, Matrix.mulVec_single_one, Matrix.col_apply]
    have h1 := h g
    rw [hg, hAv, ← hg, dotProduct_single_one, Pi.star_apply, norm_star] at h1
    set c := Real.sqrt (2 * (1 + Real.log n)) with hc
    have hc0 : 0 ≤ c := Real.sqrt_nonneg _
    have h2 : Real.sqrt (kinForm g) ≤ K * c := by
      refine hroot g _ (mul_nonneg hK hc0) (h1.trans ?_)
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (form_abs_le hn g z) hK
    rw [← hgx]
    calc ‖g x‖ ≤ c * Real.sqrt (kinForm g) := form_abs_le hn g x
      _ ≤ c * (K * c) := mul_le_mul_of_nonneg_left h2 hc0
      _ = K * (c * c) := by ring
      _ = _ := by rw [hc, Real.mul_self_sqrt (by linarith)]

/-! ### The random part in Hilbert–Schmidt norm -/

private lemma form_hs_eq {n : ℕ} (B : Matrix (Sq n) (Sq n) ℝ) (Z : Sq n → ℝ) :
    ∑ p : Sq n × Sq n, (∑ x, Z x * B x p.1 * B x p.2) ^ 2 =
      ∑ x, ∑ z, Z x * Z z * (B * Bᵀ) x z ^ 2 := by
  have h : ∀ x z, Z x * Z z * (B * Bᵀ) x z ^ 2 =
      ∑ p : Sq n × Sq n, (Z x * B x p.1 * B x p.2) * (Z z * B z p.1 * B z p.2) := by
    intro x z
    rw [Fintype.sum_prod_type, Matrix.mul_apply, sq, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by simp only [Matrix.transpose_apply]; ring
  simp only [h]
  calc ∑ p : Sq n × Sq n, (∑ x, Z x * B x p.1 * B x p.2) ^ 2
      = ∑ p : Sq n × Sq n, ∑ x, ∑ z,
          (Z x * B x p.1 * B x p.2) * (Z z * B z p.1 * B z p.2) := by
        simp only [sq, Finset.sum_mul_sum]
    _ = ∑ x, ∑ p : Sq n × Sq n, ∑ z,
          (Z x * B x p.1 * B x p.2) * (Z z * B z p.1 * B z p.2) := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun x _ => Finset.sum_comm

private lemma form_hs {n : ℕ} {B : Matrix (Sq n) (Sq n) ℝ} {w : Sq n → ℝ}
    (h1 : dirKin ℝ n * (B * Bᵀ) = 1) (h2 : Bᵀ * dirKin ℝ n * B = 1)
    (h3 : Bᵀ * B = Matrix.diagonal w) (X : Sq n → ℝ) (f g : Sq n → ℂ) :
    ‖∑ x, star (f x) * (X x : ℂ) * g x‖ ≤
      Real.sqrt (∑ p : Sq n × Sq n, (∑ x, X x * B x p.1 * B x p.2) ^ 2) *
        (Real.sqrt (kinForm f) * Real.sqrt (kinForm g)) := by
  obtain ⟨a, ha, hka, -⟩ := form_coords h1 h2 h3 f
  obtain ⟨b, hb, hkb, -⟩ := form_coords h1 h2 h3 g
  have ea : kinForm f = ∑ m, ‖a m‖ ^ 2 := by rw [kinForm, hka, Complex.ofReal_re]
  have eb : kinForm g = ∑ m, ‖b m‖ ^ 2 := by rw [kinForm, hkb, Complex.ofReal_re]
  set K : Sq n × Sq n → ℝ := fun p => ∑ x, X x * B x p.1 * B x p.2 with hK
  have e : ∑ x, star (f x) * (X x : ℂ) * g x =
      ∑ p : Sq n × Sq n, (K p : ℂ) * (star (a p.1) * b p.2) := by
    have e1 : ∀ x, star (f x) * (X x : ℂ) * g x =
        ∑ p : Sq n × Sq n, ((X x * B x p.1 * B x p.2 : ℝ) : ℂ) * (star (a p.1) * b p.2) := by
      intro x
      rw [ha x, hb x, star_sum, Finset.sum_mul, Finset.sum_mul_sum]
      refine Eq.trans ?_ (Fintype.sum_prod_type _).symm
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [star_mul', show star (B x i : ℂ) = (B x i : ℂ) from Complex.conj_ofReal _]
      push_cast
      ring
    simp only [e1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [hK, Complex.ofReal_sum, Finset.sum_mul]
  have h4 : ‖∑ x, star (f x) * (X x : ℂ) * g x‖ ≤ ∑ p, |K p| * (‖a p.1‖ * ‖b p.2‖) := by
    rw [e]
    refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun p _ => ?_))
    rw [norm_mul, norm_mul, norm_star, Complex.norm_real, Real.norm_eq_abs]
  have h5 := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun p => |K p|)
    (fun p : Sq n × Sq n => ‖a p.1‖ * ‖b p.2‖)
  have h6 : ∑ p : Sq n × Sq n, (‖a p.1‖ * ‖b p.2‖) ^ 2 = kinForm f * kinForm g := by
    rw [ea, eb, Finset.sum_mul_sum]
    refine (Fintype.sum_prod_type _).trans ?_
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_pow _ _ _
  simp only [sq_abs] at h5
  rw [h6, Real.sqrt_mul (ea ▸ Finset.sum_nonneg fun _ _ => sq_nonneg _)] at h5
  exact h4.trans h5

private lemma form_moment {ι : Type*} [Fintype ι] [DecidableEq ι] (x z : ι) :
    Integrable (fun X : ι → ℝ => X x * X z) (stdGauss ι) ∧
      ∫ X, X x * X z ∂stdGauss ι = if x = z then 1 else 0 := by
  set γ := ProbabilityTheory.gaussianReal 0 1 with hγ
  set f : ι → ℝ → ℝ := fun i t => (if i = x then t else 1) * (if i = z then t else 1) with hf
  have hprod : ∀ X : ι → ℝ, ∏ i, f i (X i) = X x * X z := by
    intro X
    simp only [hf, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, ite_true]
  have h1 : Integrable (fun t : ℝ => t) γ :=
    (ProbabilityTheory.memLp_id_gaussianReal 1).integrable le_rfl
  have h2 : Integrable (fun t : ℝ => t * t) γ := by
    have := (ProbabilityTheory.memLp_id_gaussianReal (μ := 0) (v := 1) 2).integrable_sq
    simpa only [id_eq, sq] using this
  have m1 : ∫ t, t ∂γ = 0 := ProbabilityTheory.integral_id_gaussianReal
  have m2 : ∫ t, t * t ∂γ = 1 := by
    have h := ProbabilityTheory.variance_of_integral_eq_zero (μ := γ) (X := id)
      measurable_id.aemeasurable m1
    rw [hγ, ProbabilityTheory.variance_id_gaussianReal, ← hγ] at h
    simpa only [id_eq, sq, NNReal.coe_one] using h.symm
  have hint : ∀ i, Integrable (f i) γ := by
    intro i
    simp only [hf]
    split_ifs
    · exact h2
    · simpa only [mul_one] using h1
    · simpa only [one_mul] using h1
    · simpa only [mul_one] using integrable_const (1 : ℝ)
  refine ⟨?_, ?_⟩
  · have h := Integrable.fintype_prod (μ := fun _ : ι => γ) hint
    simp only [hprod] at h
    exact h
  · have h := integral_fintype_prod_eq_prod (𝕜 := ℝ) f (μ := fun _ : ι => γ)
    simp only [hprod] at h
    refine h.trans ?_
    split_ifs with hxz
    · refine Finset.prod_eq_one fun i _ => ?_
      simp only [hf, ← hxz]
      split_ifs
      · exact m2
      · simp
    · refine Finset.prod_eq_zero (Finset.mem_univ x) ?_
      simp only [hf, ite_true, ite_eq_right hxz, mul_one]
      exact m1

/-! ### The targets of §29.1 -/

/-- The kinetic inverse: lowest eigenvalue, diagonal and rows, proof of (29.1) [eq:P26]. -/
theorem dirKin_inverse : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n → IsUnit (dirKin ℝ n).det ∧
    (∀ f : Sq n → ℂ, vlen f ^ 2 ≤ C * n ^ 2 * kinForm f) ∧
    ∀ x, (dirKin ℝ n)⁻¹ x x ≤ C * (1 + Real.log n) ∧
      ∑ z, (dirKin ℝ n)⁻¹ x z ^ 2 ≤ C * n ^ 2 := by
  refine ⟨2, two_pos, fun n hn => ?_⟩
  obtain ⟨B, w, h1, -, -, -, hd, hr⟩ := form_root hn
  have hinv : (dirKin ℝ n)⁻¹ = B * Bᵀ := Matrix.inv_eq_right_inv h1
  refine ⟨Matrix.isUnit_det_of_right_inverse h1, fun f => ?_, fun x => ?_⟩
  · have h0 := (form_basic hn f).1
    have h := pow_le_pow_left₀ (Real.sqrt_nonneg _) (form_vlen_le hn f) 2
    rw [mul_pow, Real.sq_sqrt h0] at h
    refine h.trans (mul_le_mul_of_nonneg_right ?_ h0)
    linarith [sq_nonneg (n : ℝ)]
  · rw [hinv]
    exact ⟨hd x, (hr x).trans (by linarith [sq_nonneg (n : ℝ)])⟩

/-- The random part of the form in Hilbert–Schmidt norm has Gaussian tails; proof of (29.1)
[eq:P26], and the bound of the fresh directions after (29.6) [eq:P31]. -/
theorem noise_form_tail : ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (M p : ℝ), 0 < n → 0 < M → 1 ≤ p →
    stdGauss (Sq n) {X | ¬ FormLe M 0 n (cvec X)
      (C * Real.sqrt p * n * (1 + Real.log n) / Real.sqrt M)} ≤
        ENNReal.ofReal (Real.exp (-p)) := by
  refine ⟨4, by norm_num, fun n M p hn hM hp => ?_⟩
  have : IsProbabilityMeasure (stdGauss (Sq n)) := by unfold stdGauss; infer_instance
  obtain ⟨B, w, h1, h2, h3, -, hd, hr⟩ := form_root hn
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hl := Real.log_natCast_nonneg n
  set G := B * Bᵀ with hG
  set φ : (Sq n → ℝ) → ℝ := fun X =>
    Real.sqrt (∑ q : Sq n × Sq n, (∑ x, X x * B x q.1 * B x q.2) ^ 2) with hφ
  have hsq : ∀ Z, φ Z ^ 2 = ∑ x, ∑ z, Z x * Z z * G x z ^ 2 := by
    intro Z
    simp only [hφ]
    rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), form_hs_eq]
  have hsym : ∀ x z, G x z = G z x := by
    intro x z
    have : Gᵀ = G := by rw [hG, Matrix.transpose_mul, Matrix.transpose_transpose]
    exact congrFun (congrFun this z) x
  have hbd : ∀ Z, φ Z ≤ n * Real.sqrt (∑ i, Z i ^ 2) := by
    intro Z
    have hrow : ∑ x, ∑ z, Z x ^ 2 * G x z ^ 2 ≤ (n : ℝ) ^ 2 * ∑ i, Z i ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun x _ => ?_
      rw [← Finset.mul_sum, mul_comm ((n : ℝ) ^ 2)]
      exact mul_le_mul_of_nonneg_left (hr x) (sq_nonneg _)
    have hcol : ∑ x, ∑ z, Z z ^ 2 * G x z ^ 2 = ∑ x, ∑ z, Z x ^ 2 * G x z ^ 2 := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun z _ => by rw [hsym z x]
    have h4 : φ Z ^ 2 ≤ (n : ℝ) ^ 2 * ∑ i, Z i ^ 2 := by
      have h5 : ∑ x, ∑ z, Z x * Z z * G x z ^ 2 ≤
          ∑ x, ∑ z, (Z x ^ 2 * G x z ^ 2 / 2 + Z z ^ 2 * G x z ^ 2 / 2) := by
        refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun z _ => ?_
        have := mul_nonneg (sq_nonneg (Z x - Z z)) (sq_nonneg (G x z))
        nlinarith
      simp only [Finset.sum_add_distrib, ← Finset.sum_div] at h5
      rw [hcol] at h5
      rw [hsq]
      linarith
    have h6 : (n : ℝ) * Real.sqrt (∑ i, Z i ^ 2) = Real.sqrt ((n : ℝ) ^ 2 * ∑ i, Z i ^ 2) := by
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hnR.le]
    rw [h6]
    exact Real.le_sqrt_of_sq_le h4
  have htri : ∀ X Y, φ X - φ Y ≤ φ (X - Y) ∧ φ Y - φ X ≤ φ (X - Y) := by
    set V : (Sq n → ℝ) → EuclideanSpace ℝ (Sq n × Sq n) := fun Z =>
      WithLp.toLp 2 fun q => ∑ x, Z x * B x q.1 * B x q.2 with hV
    have hnorm : ∀ Z, φ Z = ‖V Z‖ := by
      intro Z
      rw [EuclideanSpace.norm_eq]
      simp only [hφ, hV, Real.norm_eq_abs, sq_abs]
    have hsub : ∀ X Y, V (X - Y) = V X - V Y := by
      intro X Y
      ext q
      simp only [hV, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, PiLp.sub_apply]
    intro X Y
    rw [hnorm, hnorm, hnorm, hsub]
    exact ⟨norm_sub_norm_le _ _, norm_sub_rev (V X) (V Y) ▸ norm_sub_norm_le _ _⟩
  have hlip : ∀ X Y, |φ X - φ Y| ≤ n * Real.sqrt (∑ i, (X i - Y i) ^ 2) := by
    intro X Y
    have h := hbd (X - Y)
    simp only [Pi.sub_apply] at h
    exact abs_sub_le_iff.2 ⟨(htri X Y).1.trans h, (htri X Y).2.trans h⟩
  set s : ℝ := n * Real.sqrt (2 * p) with hs
  set t : ℝ := Real.sqrt (2 * p) / n with ht
  obtain ⟨hint, hexp, hmgf⟩ := gauss_conc φ n t hnR.le hlip
  set a := ∫ X, φ X ∂stdGauss (Sq n) with ha
  have h2p : Real.sqrt (2 * p) * Real.sqrt (2 * p) = 2 * p := Real.mul_self_sqrt (by linarith)
  have hts : t * s = 2 * p := by
    rw [ht, hs, div_mul_eq_mul_div, ← mul_assoc, mul_comm (Real.sqrt (2 * p)) (n : ℝ), mul_assoc,
      mul_div_cancel_left₀ _ hnR.ne', h2p]
  have htn : t ^ 2 * (n : ℝ) ^ 2 / 2 = p := by
    rw [ht, div_pow, sq (Real.sqrt (2 * p)), h2p]; field_simp
  have hmean : a ≤ 2 * n * (1 + Real.log n) := by
    have hfun : (fun X => φ X ^ 2) = fun X => ∑ x, ∑ z, X x * X z * G x z ^ 2 := funext hsq
    have hterm : ∀ x z : Sq n, Integrable (fun X : Sq n → ℝ => X x * X z * G x z ^ 2)
        (stdGauss (Sq n)) := fun x z => (form_moment x z).1.mul_const _
    have hI2 : Integrable (fun X => φ X ^ 2) (stdGauss (Sq n)) := by
      rw [hfun]
      exact integrable_finsetSum _ fun x _ => integrable_finsetSum _ fun z _ => hterm x z
    have hE2 : ∫ X, φ X ^ 2 ∂stdGauss (Sq n) = ∑ x, G x x ^ 2 := by
      rw [hfun, integral_finsetSum _ fun x _ => integrable_finsetSum _ fun z _ => hterm x z]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [integral_finsetSum _ fun z _ => hterm x z]
      simp only [integral_mul_const, (form_moment x _).2, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    have hvar : a ^ 2 ≤ ∫ X, φ X ^ 2 ∂stdGauss (Sq n) := by
      have h0 : 0 ≤ ∫ X, (φ X - a) ^ 2 ∂stdGauss (Sq n) :=
        integral_nonneg fun _ => sq_nonneg _
      have e : (fun X => (φ X - a) ^ 2) = fun X => (φ X ^ 2 - 2 * a * φ X) + a ^ 2 := by
        funext X; ring
      have i2 : Integrable (fun X => φ X ^ 2 - 2 * a * φ X) (stdGauss (Sq n)) :=
        hI2.sub (hint.const_mul _)
      rw [e, integral_add i2 (integrable_const _), integral_sub hI2 (hint.const_mul _),
        integral_const_mul, integral_const, probReal_univ, one_smul, ← ha] at h0
      nlinarith
    have hdiag : ∑ x, G x x ^ 2 ≤ (2 * n * (1 + Real.log n)) ^ 2 := by
      have h0 : ∀ x, 0 ≤ G x x := fun x => by
        rw [hG, Matrix.mul_apply]
        exact Finset.sum_nonneg fun m _ => mul_self_nonneg _
      refine (Finset.sum_le_card_nsmul _ _ ((2 * (1 + Real.log n)) ^ 2) fun x _ =>
        pow_le_pow_left₀ (h0 x) (hd x) 2).trans (le_of_eq ?_)
      rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      ring
    have h := (hvar.trans_eq hE2).trans hdiag
    exact (abs_le_of_sq_le_sq' h (by positivity)).2
  have htail : stdGauss (Sq n) {X | s ≤ φ X - a} ≤ ENNReal.ofReal (Real.exp (-p)) := by
    have hsub : {X | s ≤ φ X - a} ⊆ {X | Real.exp (t * s) ≤ Real.exp (t * (φ X - a))} := by
      intro X hX
      exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hX (by positivity))
    have hM' := mul_meas_ge_le_integral_of_nonneg (μ := stdGauss (Sq n))
      (f := fun X => Real.exp (t * (φ X - a)))
      (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le) hexp (Real.exp (t * s))
    have h7 := hM'.trans hmgf
    rw [htn, hts] at h7
    have h8 : (stdGauss (Sq n)).real {X | Real.exp (t * s) ≤ Real.exp (t * (φ X - a))} ≤
        Real.exp (-p) := by
      rw [hts]
      have e : Real.exp p = Real.exp (2 * p) * Real.exp (-p) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [e] at h7
      exact le_of_mul_le_mul_left h7 (Real.exp_pos _)
    refine (measure_mono hsub).trans ?_
    exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (Real.exp_pos _).le).2 h8
  refine le_trans (measure_mono fun X hX => ?_) htail
  by_contra hc
  apply hX
  intro f g
  have hc' : φ X < a + s := by
    have := not_le.1 (show ¬ s ≤ φ X - a from hc)
    linarith
  have hsp : 1 ≤ Real.sqrt p := Real.one_le_sqrt.2 hp
  have hthr : a + s ≤ 4 * Real.sqrt p * n * (1 + Real.log n) := by
    have h2 : Real.sqrt (2 * p) ≤ 2 * Real.sqrt p := by
      rw [Real.sqrt_mul zero_le_two]
      refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
      exact Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
    have h3 : s ≤ 2 * Real.sqrt p * n * (1 + Real.log n) := by
      have h4 : s ≤ n * (2 * Real.sqrt p) := mul_le_mul_of_nonneg_left h2 hnR.le
      have h5 : n * (2 * Real.sqrt p) * 1 ≤ n * (2 * Real.sqrt p) * (1 + Real.log n) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      linarith
    have h6 : 1 * (2 * n * (1 + Real.log n)) ≤ Real.sqrt p * (2 * n * (1 + Real.log n)) :=
      mul_le_mul_of_nonneg_right hsp (by positivity)
    linarith
  have e : ∑ x, star (f x) * (((0 : ℝ) : ℂ) + cvec X x / (Real.sqrt M : ℂ)) * g x =
      (∑ x, star (f x) * (X x : ℂ) * g x) / (Real.sqrt M : ℂ) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [cvec, Complex.ofReal_zero, zero_add]
    ring
  rw [e, norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    div_mul_eq_mul_div]
  refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _)
  exact (form_hs h1 h2 h3 X f g).trans
    (mul_le_mul_of_nonneg_right (hc'.le.trans hthr) (by positivity))

/-- (29.1) [eq:P26] fails with probability at most `exp (-4 u²)`. -/
theorem form_prob : ∃ B₁ : ℝ, ∀ B : ℝ, B₁ ≤ B → ∀ Cr : ℝ, ∃ u₀ : ℝ,
    ∀ (u M d : ℝ) (N n r : ℕ), ChartPar B Cr u₀ u M d N n r →
    stdGauss (Sq n) {X | ¬ FormLe M d n (cvec X) (1 / 8)} ≤
      ENNReal.ofReal (Real.exp (-(4 * u ^ 2))) := by
  obtain ⟨C, hC, htail⟩ := noise_form_tail
  refine ⟨1, fun B hB _ => ⟨max (10240 * C) 8, fun u M d N n r hP => ?_⟩⟩
  have hu8 : (8 : ℝ) ≤ u := (le_max_right _ _).trans hP.large
  have huC : 10240 * C ≤ u := (le_max_left _ _).trans hP.large
  have hu : 0 < u := by linarith
  have hu1 : 1 ≤ u := by linarith
  have hM : 0 < M := lt_of_lt_of_le one_pos hP.one_le
  set R := Real.sqrt M with hR
  have hR0 : 0 < R := Real.sqrt_pos.2 hM
  have hRM : R ^ 2 = M := Real.sq_sqrt hM.le
  set w := u ^ (-(24 * B)) with hw
  have hw0 : 0 < w := Real.rpow_pos_of_pos hu _
  have hw3 : w * u ^ 3 ≤ 1 := by
    have h1 : w ≤ u ^ (-((3 : ℕ) : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hu1 (by push_cast; linarith)
    rw [Real.rpow_neg hu.le, Real.rpow_natCast] at h1
    have h2 := mul_le_mul_of_nonneg_right h1 (pow_nonneg hu.le 3)
    rwa [inv_mul_cancel₀ (pow_ne_zero _ hu.ne')] at h2
  have hw1 : w ≤ 1 :=
    (le_mul_of_one_le_right hw0.le (one_le_pow₀ hu1)).trans hw3
  have hN1 : (1 : ℝ) ≤ N :=
    (Real.one_le_rpow hu1 (by linarith)).trans hP.fine
  have hNle : (N : ℝ) ≤ R * w := by
    rw [hP.side]
    exact Nat.floor_le (mul_nonneg hR0.le hw0.le)
  have hN1' : 1 ≤ N := by exact_mod_cast hN1
  have hn0 : 0 < n := by have := hP.size_ge; omega
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn0
  have hnle : (n : ℝ) ≤ 40 * (R * w) := by
    have h : n ≤ 40 * N := by have := hP.size_le; omega
    have h' : (n : ℝ) ≤ 40 * N := by exact_mod_cast h
    linarith
  have hnR : (n : ℝ) ≤ 40 * R :=
    hnle.trans (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hR0.le hw1) (by norm_num))
  have hlog : 1 + Real.log n ≤ 8 * u := by
    have h1 : Real.log n ≤ Real.log (40 * R) := Real.log_le_log (by linarith) hnR
    rw [Real.log_mul (by norm_num) hR0.ne', hR, Real.log_sqrt hM.le] at h1
    have h2 : Real.log 40 ≤ 6 := by
      have h3 : Real.log 40 ≤ Real.log ((2 : ℝ) ^ 6) :=
        Real.log_le_log (by norm_num) (by norm_num)
      rw [Real.log_pow] at h3
      have h4 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
      push_cast at h3
      linarith
    have := hP.log_le
    linarith
  have hl := Real.log_natCast_nonneg n
  have hp : (1 : ℝ) ≤ 4 * u ^ 2 := by nlinarith
  have hsp : Real.sqrt (4 * u ^ 2) = 2 * u := by
    rw [show (4 : ℝ) * u ^ 2 = (2 * u) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  have hthr : C * Real.sqrt (4 * u ^ 2) * n * (1 + Real.log n) / R ≤ 1 / 16 := by
    rw [hsp, div_le_iff₀ hR0]
    have h1 : (n : ℝ) * (1 + Real.log n) ≤ 40 * (R * w) * (8 * u) :=
      mul_le_mul hnle hlog (by linarith) (by positivity)
    have h2 : C * (2 * u) * n * (1 + Real.log n) ≤ C * (2 * u) * (40 * (R * w) * (8 * u)) := by
      rw [mul_assoc (C * (2 * u))]
      exact mul_le_mul_of_nonneg_left h1 (by positivity)
    have h3 : 10240 * C * (w * u ^ 2) ≤ 1 := by
      refine le_trans (mul_le_mul_of_nonneg_right huC (by positivity)) (le_of_eq_of_le ?_ hw3)
      ring
    have h4 : C * (w * u ^ 2) * (640 * R) ≤ 1 / 16 * R := by
      have h5 := mul_le_mul_of_nonneg_right h3 hR0.le
      linarith
    refine h2.trans (le_of_eq_of_le ?_ h4)
    ring
  have hshift : |d| * (((n : ℝ) + 1) ^ 2 / 8) ≤ 1 / 16 := by
    have h1 : ((n : ℝ) + 1) ^ 2 / 8 ≤ (n : ℝ) ^ 2 / 2 := by nlinarith
    have h2 : (n : ℝ) ^ 2 ≤ 1600 * (M * w ^ 2) := by
      have h := pow_le_pow_left₀ (Nat.cast_nonneg n) hnle 2
      rw [← hRM]
      refine h.trans (le_of_eq ?_)
      ring
    have h3 : |d| * (n : ℝ) ^ 2 ≤ 3200 * (u * w ^ 2) := by
      have h4 := mul_le_mul_of_nonneg_left h2 (abs_nonneg d)
      have h5 := mul_le_mul_of_nonneg_right hP.shift_le
        (show 0 ≤ 1600 * w ^ 2 by positivity)
      linarith
    have h6 : u * w ^ 2 ≤ 1 / 32768 := by
      have h7 := pow_le_pow_left₀ (by positivity) hw3 2
      have h8 : (32768 : ℝ) ≤ u ^ 5 := by
        have := pow_le_pow_left₀ (by norm_num) hu8 5
        norm_num at this
        linarith
      have h9 : u * w ^ 2 * u ^ 5 ≤ 1 := by
        refine le_trans (le_of_eq ?_) (h7.trans (by norm_num))
        ring
      have h10 := mul_le_mul_of_nonneg_left h8 (show 0 ≤ u * w ^ 2 by positivity)
      linarith
    have h11 := mul_le_mul_of_nonneg_left h1 (abs_nonneg d)
    linarith
  have hd0 : FormLe M d n (0 : Sq n → ℂ) (1 / 16) :=
    form_of_small hn0 M d 0 (abs_nonneg d) (fun x => by simp) hshift
  refine le_trans (measure_mono fun X hX => ?_)
    (htail n M (4 * u ^ 2) hn0 hM hp)
  intro h
  apply hX
  intro f g
  have h16 : FormLe M 0 n (cvec X) (1 / 16) := fun f g =>
    (h f g).trans (mul_le_mul_of_nonneg_right hthr (by positivity))
  have h8 := form_add hd0 h16
  rw [add_zero, zero_add] at h8
  refine (h8 f g).trans (le_of_eq ?_)
  norm_num

/-- The inverse on the relaxed domain, also for complex fields and with a small point
perturbation, §29.1 [sub:map-1]. -/
theorem form_inverse : ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (M d : ℝ) (X : Sq n → ℂ), 0 < n → 0 < M →
    FormLe M d n X (1 / 2) → IsUnit (chartPencil M d n X).det ∧
    OpLe (chartPencil M d n X)⁻¹ (C * n ^ 2) ∧
    (∀ x z, ‖(chartPencil M d n X)⁻¹ x z‖ ≤ C * (1 + Real.log n)) ∧
    ∀ (o : Sq n) (y : ℂ), C * ‖y‖ * (1 + Real.log n) ≤ 1 →
      IsUnit (chartPencil M d n X + y • pointProj ℂ o).det ∧
      OpLe (chartPencil M d n X + y • pointProj ℂ o)⁻¹ (2 * C * n ^ 2) ∧
      ∀ x z, ‖(chartPencil M d n X + y • pointProj ℂ o)⁻¹ x z‖ ≤ 2 * C * (1 + Real.log n) := by
  refine ⟨8, by norm_num, fun n M d X hn _ hf => ?_⟩
  have hl := Real.log_natCast_nonneg n
  have hco := form_coercive hn hf
  obtain ⟨hu, hv, -, he⟩ := form_solve hn (chartPencil M d n X) (K := 2) zero_le_two
    (fun g => by have := hco g; linarith)
  have hn2 := sq_nonneg (n : ℝ)
  refine ⟨hu, fun v => ?_, fun x z => ?_, fun o y hy => ?_⟩
  · exact (hv v).trans (mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _))
  · exact (he x z).trans (by linarith)
  have hco' : ∀ g : Sq n → ℂ, kinForm g ≤
      4 * ‖star g ⬝ᵥ ((chartPencil M d n X + y • pointProj ℂ o) *ᵥ g)‖ := by
    intro g
    obtain ⟨h0, -, -, hpt⟩ := form_basic hn g
    have e : star g ⬝ᵥ ((chartPencil M d n X + y • pointProj ℂ o) *ᵥ g) =
        star g ⬝ᵥ (chartPencil M d n X *ᵥ g) + y * (star (g o) * g o) := by
      rw [Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, dotProduct_smul, pointProj,
        Matrix.single_mulVec, ← Pi.single, dotProduct_single, one_mul, Pi.star_apply, smul_eq_mul]
    have h1 : ‖y * (star (g o) * g o)‖ ≤ kinForm g / 4 := by
      rw [norm_mul, norm_mul, norm_star, ← sq]
      have h2 := mul_le_mul_of_nonneg_left (hpt o) (norm_nonneg y)
      have h3 := mul_le_mul_of_nonneg_right hy h0
      linarith
    have h4 := norm_sub_le_norm_add (star g ⬝ᵥ (chartPencil M d n X *ᵥ g))
      (y * (star (g o) * g o))
    rw [e]
    have h5 := hco g
    linarith
  obtain ⟨hu', hv', -, he'⟩ := form_solve hn (chartPencil M d n X + y • pointProj ℂ o) (K := 4)
    (by norm_num) hco'
  refine ⟨hu', fun v => ?_, fun x z => ?_⟩
  · exact (hv' v).trans (mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _))
  · exact (he' x z).trans (by linarith)

/-- The form cost of a complex displacement of the field, §29.1 [sub:map-1]. -/
theorem form_displace : ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (M d t : ℝ) (X w : Sq n → ℂ), 0 < n → 0 < M →
    FormLe M d n X t →
    FormLe M d n (X + w) (t + C * n * (1 + Real.log n) / Real.sqrt M * vlen w) := by
  refine ⟨2, two_pos, fun n M d t X w hn _ h => ?_⟩
  have hl := Real.log_natCast_nonneg n
  have hw : FormLe M 0 n w (2 * n * (1 + Real.log n) / Real.sqrt M * vlen w) := by
    intro f g
    set c := Real.sqrt (2 * (1 + Real.log n)) with hc
    have hc0 : 0 ≤ c := Real.sqrt_nonneg _
    have hc2 : c ≤ 2 * (1 + Real.log n) :=
      Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
    have hw0 : 0 ≤ vlen w := Real.sqrt_nonneg _
    have h1 : ∑ x, ‖f x‖ * ‖w x‖ * ‖g x‖ ≤
        (n * Real.sqrt (kinForm f)) * vlen w * (c * Real.sqrt (kinForm g)) := by
      calc ∑ x, ‖f x‖ * ‖w x‖ * ‖g x‖
          ≤ ∑ x, ‖f x‖ * ‖w x‖ * (c * Real.sqrt (kinForm g)) :=
            Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (form_abs_le hn g x)
              (by positivity)
        _ = (∑ x, ‖f x‖ * ‖w x‖) * (c * Real.sqrt (kinForm g)) := by rw [Finset.sum_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_right ((form_cs f w).trans
            (mul_le_mul_of_nonneg_right (form_vlen_le hn f) hw0)) (by positivity)
    have h2 : ‖∑ x, star (f x) * (((0 : ℝ) : ℂ) + w x / (Real.sqrt M : ℂ)) * g x‖ ≤
        (∑ x, ‖f x‖ * ‖w x‖ * ‖g x‖) / Real.sqrt M := by
      rw [Finset.sum_div]
      refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun x _ => ?_))
      rw [Complex.ofReal_zero, zero_add, norm_mul, norm_mul, norm_star, norm_div,
        Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      ring
    refine h2.trans ?_
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right (h1.trans ?_) (Real.sqrt_nonneg _)
    have h3 := mul_le_mul_of_nonneg_left hc2
      (show 0 ≤ (n : ℝ) * vlen w * (Real.sqrt (kinForm f) * Real.sqrt (kinForm g)) by positivity)
    have h4 : 0 ≤ (n : ℝ) * vlen w * (Real.sqrt (kinForm f) * Real.sqrt (kinForm g)) *
        (1 + Real.log n) := mul_nonneg (by positivity) (by linarith)
    linarith
  have := form_add h hw
  rwa [add_zero] at this

/-- The remainder of the Neumann sum, before (29.4) [eq:P29]. -/
theorem neumann_close : ∃ C : ℝ, 0 < C ∧ ∀ (n k : ℕ) (M d : ℝ) (X : Sq n → ℂ), 0 < n → 0 < M →
    FormLe M d n X (1 / 2) → IsUnit (chartPencil M d n X).det ∧
      OpLe (neumann M d n k X - (chartPencil M d n X)⁻¹) (C * n ^ 2 * (1 / 2) ^ k) := by
  refine ⟨2, two_pos, fun n k M d X hn _ hf => ?_⟩
  have hco := form_coercive hn hf
  obtain ⟨hu, -, hk, -⟩ := form_solve hn (chartPencil M d n X) (K := 2) zero_le_two
    (fun g => by have := hco g; linarith)
  refine ⟨hu, fun v => ?_⟩
  set D : Matrix (Sq n) (Sq n) ℂ :=
    Matrix.diagonal fun x => (d : ℂ) + X x / (Real.sqrt M : ℂ) with hD
  set A := chartPencil M d n X with hA
  have hAL : A = dirKin ℂ n - D := rfl
  set G := (dirKin ℂ n)⁻¹ with hG
  set T := G * D with hT
  have hLu : IsUnit (dirKin ℂ n).det := by
    obtain ⟨B, w, h1, -⟩ := form_root hn
    refine Matrix.isUnit_det_of_right_inverse (B := Complex.ofRealHom.mapMatrix (B * Bᵀ)) ?_
    rw [form_dirKin_map, ← map_mul, h1, map_one]
  have hGL : G * dirKin ℂ n = 1 := Matrix.nonsing_inv_mul _ hLu
  have hLG : dirKin ℂ n * G = 1 := Matrix.mul_nonsing_inv _ hLu
  have hrec : A⁻¹ = G + T * A⁻¹ := by
    have h1 : dirKin ℂ n * A⁻¹ = 1 + D * A⁻¹ := by
      have h2 : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv _ hu
      have h3 : dirKin ℂ n = A + D := by rw [hAL, sub_add_cancel]
      rw [h3, Matrix.add_mul, h2]
    calc A⁻¹ = G * (dirKin ℂ n * A⁻¹) := by rw [← Matrix.mul_assoc, hGL, Matrix.one_mul]
      _ = _ := by rw [h1, Matrix.mul_add, Matrix.mul_one, ← Matrix.mul_assoc]
  have hsum : ∀ k : ℕ, (∑ j ∈ Finset.range k, T ^ j * G) + T ^ k * A⁻¹ = A⁻¹ := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have e : T ^ k * G + T ^ (k + 1) * A⁻¹ = T ^ k * A⁻¹ := by
        rw [pow_succ, Matrix.mul_assoc, ← Matrix.mul_add, ← hrec]
      rw [Finset.sum_range_succ, add_assoc, e, ih]
  have hN : neumann M d n k X = ∑ j ∈ Finset.range k, T ^ j * G := rfl
  have hdiff : neumann M d n k X - A⁻¹ = -(T ^ k * A⁻¹) := by
    rw [hN]
    conv_lhs => arg 2; rw [← hsum k]
    abel
  have hstep : ∀ g : Sq n → ℂ, Real.sqrt (kinForm (T *ᵥ g)) ≤ 1 / 2 * Real.sqrt (kinForm g) := by
    intro g
    set z := T *ᵥ g with hz
    have h0 := (form_basic hn z).1
    have h1 : dirKin ℂ n *ᵥ z = D *ᵥ g := by
      rw [hz, Matrix.mulVec_mulVec, hT, ← Matrix.mul_assoc, hLG, Matrix.one_mul]
    have h2 : kinForm z ≤ 1 / 2 * (Real.sqrt (kinForm z) * Real.sqrt (kinForm g)) := by
      refine le_trans ?_ (hf z g)
      have e : star z ⬝ᵥ (D *ᵥ g) =
          ∑ x, star (z x) * ((d : ℂ) + X x / (Real.sqrt M : ℂ)) * g x := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [hD, Matrix.mulVec_diagonal, Pi.star_apply, mul_assoc]
      rw [kinForm, h1, e]
      exact Complex.re_le_norm _
    rcases (Real.sqrt_nonneg (kinForm z)).eq_or_lt with h3 | h3
    · rw [← h3]
      exact mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
    · refine le_of_mul_le_mul_right ?_ h3
      rw [Real.mul_self_sqrt h0]
      linarith
  have hpow : ∀ (j : ℕ) (g : Sq n → ℂ),
      Real.sqrt (kinForm (T ^ j *ᵥ g)) ≤ (1 / 2) ^ j * Real.sqrt (kinForm g) := by
    intro j g
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ' T, ← Matrix.mulVec_mulVec, pow_succ' (1 / 2 : ℝ), mul_assoc]
      exact (hstep _).trans (mul_le_mul_of_nonneg_left ih (by norm_num))
  have hv0 : 0 ≤ vlen v := Real.sqrt_nonneg _
  have hneg : vlen ((neumann M d n k X - A⁻¹) *ᵥ v) = vlen (T ^ k *ᵥ (A⁻¹ *ᵥ v)) := by
    rw [hdiff, Matrix.neg_mulVec, ← Matrix.mulVec_mulVec]
    simp only [vlen, Pi.neg_apply, norm_neg]
  rw [hneg]
  refine (form_vlen_le hn _).trans ?_
  have h1 := (hpow k (A⁻¹ *ᵥ v)).trans (mul_le_mul_of_nonneg_left (hk v) (by positivity))
  refine (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)).trans (le_of_eq ?_)
  ring

end AndersonEdge.Chart
