module

public import AndersonEdge.Packet.Space
public import Mathlib.Analysis.Complex.Norm

/-!
# Cells, readings and the sampling inequality

Local norms of complex lattice functions, a patch of complete cells with one reading in each, and
the sampling inequality with its dual bound, §49.2 [sub:readings-2].
-/

@[expose] public section

noncomputable section

namespace AndersonEdge.Readings

open Packet

variable {N : ℕ} [NeZero N] {κ : Type*} [Fintype κ] [DecidableEq κ]

open Classical in
/-- `‖v‖_2²` on a set, with mass `h²` per site. -/
def massOn (h : ℝ) (S : Set (Site N)) (v : Site N → ℂ) : ℝ :=
  h ^ 2 * ∑ x, if x ∈ S then ‖v x‖ ^ 2 else 0

open Classical in
/-- `‖∇_h v‖_2²` over the bonds inside a set. -/
def bondOn (S : Set (Site N)) (v : Site N → ℂ) : ℝ :=
  ∑ x, ((if x ∈ S ∧ x + (1, 0) ∈ S then ‖v (x + (1, 0)) - v x‖ ^ 2 else 0) +
    if x ∈ S ∧ x + (0, 1) ∈ S then ‖v (x + (0, 1)) - v x‖ ^ 2 else 0)

/-- The pairing `eᵀ v` with mass `h²` per site. -/
def pairC (h : ℝ) (e : Site N → ℝ) (v : Site N → ℂ) : ℂ := (h : ℂ) ^ 2 * ∑ x, (e x : ℂ) * v x

/-- The distance in scaled units. -/
def sdist (h : ℝ) (x y : Site N) : ℝ := h * torusDist x y

/-- A rectangle of sites with scaled sides between `b/C` and `C b`. -/
def IsBox (h b C : ℝ) (Q : Finset (Site N)) : Prop :=
  ∃ (a : Site N) (m₁ m₂ : ℕ), Q = latBox a m₁ m₂ ∧ 1 ≤ m₁ ∧ 1 ≤ m₂ ∧ m₁ ≤ N ∧ m₂ ≤ N ∧
    b / C ≤ h * m₁ ∧ h * m₁ ≤ C * b ∧ b / C ≤ h * m₂ ∧ h * m₂ ≤ C * b

/-- A function supported in a rectangle of scale `ρ` inside `Q`, with `‖e‖_2 ≤ C/ρ`. -/
structure IsBump (h ρ C : ℝ) (Q : Finset (Site N)) (e : Site N → ℝ) : Prop where
  /-- The support. -/
  supp : ∃ Q' ⊆ Q, IsBox h ρ C Q' ∧ ∀ x ∉ Q', e x = 0
  /-- The second norm. -/
  mass : latMass h e ≤ (C / ρ) ^ 2

/-- A reading in the cell `Q`, (49.2) [eq:P66]: a bump with integral within `η` of one, at distance
of order `ρ` from the boundary of the cell. -/
structure IsReading (h ρ C η : ℝ) (Q : Finset (Site N)) (e : Site N → ℝ) : Prop
    extends IsBump h ρ C Q e where
  /-- The integral. -/
  total : |latPair h e (fun _ => 1) - 1| ≤ η
  /-- The distance of the support from the outside of the cell. -/
  margin : ∀ x, e x ≠ 0 → ∀ y ∉ Q, ρ / C ≤ sdist h x y

/-- The data of a patch: the mesh, the scale of the cells, the real potential, the cells with their
readings, and the reading at the centre. -/
structure Patch (N : ℕ) (κ : Type*) where
  /-- The mesh. -/
  h : ℝ
  /-- The scale of the cells. -/
  ρ : ℝ
  /-- The scaled real potential. -/
  V : Site N → ℝ
  /-- The cells. -/
  cell : κ → Finset (Site N)
  /-- The reading of a cell. -/
  e : κ → Site N → ℝ
  /-- The reading at the centre. -/
  o : Site N → ℝ

/-- The union of the cells in `T`. -/
def Patch.regionOf (p : Patch N κ) (T : Finset κ) : Set (Site N) := {x | ∃ l ∈ T, x ∈ p.cell l}

/-- A patch of complete cells of scale `ρ` with one reading in each, §49 [sec:readings]. The
reading at the centre is a further reading in one of the cells. -/
structure IsPatch (C η : ℝ) (p : Patch N κ) : Prop where
  /-- The mesh is positive. -/
  mesh_pos : 0 < p.h
  /-- The cells are not smaller than the mesh. -/
  mesh_le : p.h ≤ p.ρ
  /-- The scale is at most one. -/
  scale_le : p.ρ ≤ 1
  /-- The torus has side at least one. -/
  side : 1 ≤ p.h * N
  /-- The cells are rectangles. -/
  box : ∀ l, IsBox p.h p.ρ C (p.cell l)
  /-- The cells are disjoint. -/
  disj : ∀ l m, l ≠ m → Disjoint (p.cell l) (p.cell m)
  /-- The readings. -/
  read : ∀ l, IsReading p.h p.ρ C η (p.cell l) (p.e l)
  /-- The reading at the centre. -/
  read_o : ∃ l, IsReading p.h p.ρ C η (p.cell l) p.o
  /-- The patch covers less than half of the torus in each direction. -/
  room : ∀ l, ∀ x ∈ p.cell l, 4 * torusDist x 0 < N

/-! ### Functions on a rectangle of indices -/

/-- The squared differences of `g` towards the next index in each direction from `(s, t)`, for the
bonds inside `[0, n₁) × [0, n₂)`. -/
def patch_site (g : ℕ → ℕ → ℝ) (n₁ n₂ s t : ℕ) : ℝ :=
  (if s + 1 < n₁ then (g (s + 1) t - g s t) ^ 2 else 0) +
    if t + 1 < n₂ then (g s (t + 1) - g s t) ^ 2 else 0

/-- The bond energy of `g` on the rectangle of indices `[0, n₁) × [0, n₂)`. -/
def patch_energy (g : ℕ → ℕ → ℝ) (n₁ n₂ : ℕ) : ℝ :=
  ∑ s ∈ Finset.range n₁, ∑ t ∈ Finset.range n₂, patch_site g n₁ n₂ s t

/-- The mean of `g` over the rectangle of indices `[0, n₁) × [0, n₂)`. -/
def patch_mean (g : ℕ → ℕ → ℝ) (n₁ n₂ : ℕ) : ℝ :=
  (∑ s ∈ Finset.range n₁, ∑ t ∈ Finset.range n₂, g s t) / (n₁ * n₂)

private lemma patch_site_nonneg (g : ℕ → ℕ → ℝ) (n₁ n₂ s t : ℕ) : 0 ≤ patch_site g n₁ n₂ s t := by
  unfold patch_site
  refine add_nonneg ?_ ?_ <;> split_ifs <;> positivity

private lemma patch_energy_nonneg (g : ℕ → ℕ → ℝ) (n₁ n₂ : ℕ) : 0 ≤ patch_energy g n₁ n₂ :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => patch_site_nonneg _ _ _ _ _

/-- The Cauchy-Schwarz inequality against the constant one. -/
private lemma patch_sq_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i) ^ 2 ≤ s.card * ∑ i ∈ s, f i ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) f
  simpa only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] using h

/-- The difference of two values on a path, by the Cauchy-Schwarz inequality. -/
private lemma patch_path (u : ℕ → ℝ) {n i j : ℕ} (hi : i < n) (hj : j < n) :
    (u i - u j) ^ 2 ≤
      n * ∑ t ∈ Finset.range n, if t + 1 < n then (u (t + 1) - u t) ^ 2 else 0 := by
  wlog h : i ≤ j generalizing i j
  · rw [sub_sq_comm]
    exact this hj hi (le_of_not_ge h)
  have e : u j - u i = ∑ t ∈ Finset.Ico i j, (u (t + 1) - u t) := (Finset.sum_Ico_sub u h).symm
  rw [sub_sq_comm, e]
  refine (patch_sq_sum _ _).trans ?_
  have h1 : ((Finset.Ico i j).card : ℝ) ≤ n := by
    rw [Nat.card_Ico]
    exact_mod_cast (show j - i ≤ n by omega)
  have h2 : ∑ t ∈ Finset.Ico i j, (u (t + 1) - u t) ^ 2 ≤
      ∑ t ∈ Finset.range n, if t + 1 < n then (u (t + 1) - u t) ^ 2 else 0 := by
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun t ht => ?_))
      (Finset.sum_le_sum_of_subset_of_nonneg (s := Finset.Ico i j) ?_ fun t _ _ => ?_)
    · rw [Finset.mem_Ico] at ht
      rw [ite_eq_left (show t + 1 < n by omega)]
    · intro t ht
      rw [Finset.mem_Ico] at ht
      rw [Finset.mem_range]
      omega
    · split_ifs <;> positivity
  exact mul_le_mul h1 h2 (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)

/-- The Poincaré inequality about the mean, on a rectangle with sides at most `r`. -/
private lemma patch_poincare (g : ℕ → ℕ → ℝ) {n₁ n₂ : ℕ} (h1 : 0 < n₁) (h2 : 0 < n₂) {r : ℝ}
    (r1 : (n₁ : ℝ) ≤ r) (r2 : (n₂ : ℝ) ≤ r) :
    ∑ s ∈ Finset.range n₁, ∑ t ∈ Finset.range n₂, (g s t - patch_mean g n₁ n₂) ^ 2 ≤
      2 * r ^ 2 * patch_energy g n₁ n₂ := by
  set P := Finset.range n₁ ×ˢ Finset.range n₂ with hP
  have hc : (P.card : ℝ) = n₁ * n₂ := by
    rw [hP, Finset.card_product, Finset.card_range, Finset.card_range, Nat.cast_mul]
  have hc0 : (0 : ℝ) < n₁ * n₂ := by
    have a : (0 : ℝ) < n₁ := by exact_mod_cast h1
    have b : (0 : ℝ) < n₂ := by exact_mod_cast h2
    positivity
  set H : ℕ → ℝ := fun t => ∑ s ∈ Finset.range n₁,
    if s + 1 < n₁ then (g (s + 1) t - g s t) ^ 2 else 0 with hH
  set V : ℕ → ℝ := fun s => ∑ t ∈ Finset.range n₂,
    if t + 1 < n₂ then (g s (t + 1) - g s t) ^ 2 else 0 with hV
  have pair : ∀ x ∈ P, ∀ y ∈ P,
      (g x.1 x.2 - g y.1 y.2) ^ 2 ≤ 2 * n₁ * H x.2 + 2 * n₂ * V y.1 := by
    intro x hx y hy
    rw [hP, Finset.mem_product, Finset.mem_range, Finset.mem_range] at hx hy
    have a := patch_path (fun s => g s x.2) hx.1 hy.1
    have b := patch_path (fun t => g y.1 t) hx.2 hy.2
    simp only [hH, hV]
    nlinarith [sq_nonneg (g x.1 x.2 - g y.1 x.2 - (g y.1 x.2 - g y.1 y.2))]
  have pt : ∀ x ∈ P, (g x.1 x.2 - patch_mean g n₁ n₂) ^ 2 * (n₁ * n₂) ≤
      ∑ y ∈ P, (g x.1 x.2 - g y.1 y.2) ^ 2 := by
    intro x _
    have e : (g x.1 x.2 - patch_mean g n₁ n₂) * (n₁ * n₂) =
        ∑ y ∈ P, (g x.1 x.2 - g y.1 y.2) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hc, hP, Finset.sum_product,
        patch_mean, sub_mul, div_mul_cancel₀ _ hc0.ne', mul_comm]
    have cs := patch_sq_sum P fun y => g x.1 x.2 - g y.1 y.2
    rw [← e, hc] at cs
    refine le_of_mul_le_mul_right ?_ hc0
    nlinarith
  have tot : (∑ x ∈ P, (g x.1 x.2 - patch_mean g n₁ n₂) ^ 2) * (n₁ * n₂) ≤
      ∑ x ∈ P, ∑ y ∈ P, (2 * n₁ * H x.2 + 2 * n₂ * V y.1) := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun x hx =>
      (pt x hx).trans (Finset.sum_le_sum fun y hy => pair x hx y hy)
  have ev : ∑ x ∈ P, ∑ y ∈ P, (2 * n₁ * H x.2 + 2 * n₂ * V y.1) =
      (n₁ * n₂) * (2 * n₁ ^ 2 * (∑ t ∈ Finset.range n₂, H t) +
        2 * n₂ ^ 2 * ∑ s ∈ Finset.range n₁, V s) := by
    have a : ∑ x ∈ P, H x.2 = n₁ * ∑ t ∈ Finset.range n₂, H t := by
      simp only [hP, Finset.sum_product, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have b : ∑ y ∈ P, V y.1 = n₂ * ∑ s ∈ Finset.range n₁, V s := by
      simp only [hP, Finset.sum_product, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        Finset.mul_sum]
    simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, hc, a, b]
    ring
  have hE : patch_energy g n₁ n₂ =
      (∑ t ∈ Finset.range n₂, H t) + ∑ s ∈ Finset.range n₁, V s := by
    simp only [patch_energy, patch_site, Finset.sum_add_distrib, hH, hV]
    rw [Finset.sum_comm (s := Finset.range n₂)]
  have hH0 : 0 ≤ ∑ t ∈ Finset.range n₂, H t :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
  have hV0 : 0 ≤ ∑ s ∈ Finset.range n₁, V s :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
  have main : ∑ x ∈ P, (g x.1 x.2 - patch_mean g n₁ n₂) ^ 2 ≤
      2 * n₁ ^ 2 * (∑ t ∈ Finset.range n₂, H t) + 2 * n₂ ^ 2 * ∑ s ∈ Finset.range n₁, V s := by
    refine le_of_mul_le_mul_right ?_ hc0
    exact (tot.trans_eq ev).trans_eq (mul_comm _ _)
  rw [hP, Finset.sum_product] at main
  refine main.trans ?_
  rw [hE, mul_add]
  have s1 : (n₁ : ℝ) ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) r1 2
  have s2 : (n₂ : ℝ) ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) r2 2
  gcongr

private lemma patch_shift_le {f : ℕ → ℝ} (hf : ∀ t, 0 ≤ f t) {c r n : ℕ} (h : c + r ≤ n) :
    ∑ t ∈ Finset.range r, f (c + t) ≤ ∑ t ∈ Finset.range n, f t := by
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 h)
    fun t _ _ => hf t)
  rw [Finset.sum_range_add]
  exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => hf _)

private lemma patch_sub_site (g : ℕ → ℕ → ℝ) {n₁ n₂ c d r₁ r₂ : ℕ} (h1 : c + r₁ ≤ n₁)
    (h2 : d + r₂ ≤ n₂) :
    patch_energy (fun s t => g (c + s) (d + t)) r₁ r₂ ≤
      ∑ s ∈ Finset.range r₁, ∑ t ∈ Finset.range r₂, patch_site g n₁ n₂ (c + s) (d + t) := by
  refine Finset.sum_le_sum fun s hs => Finset.sum_le_sum fun t ht => ?_
  rw [Finset.mem_range] at hs ht
  unfold patch_site
  refine add_le_add ?_ ?_
  · by_cases a : s + 1 < r₁
    · rw [ite_eq_left a, ite_eq_left (show c + s + 1 < n₁ by omega), add_assoc]
    · rw [ite_eq_right a]
      split_ifs <;> positivity
  · by_cases a : t + 1 < r₂
    · rw [ite_eq_left a, ite_eq_left (show d + t + 1 < n₂ by omega), add_assoc d]
    · rw [ite_eq_right a]
      split_ifs <;> positivity

private lemma patch_sites_le (g : ℕ → ℕ → ℝ) {n₁ n₂ c d r₁ r₂ : ℕ} (h1 : c + r₁ ≤ n₁)
    (h2 : d + r₂ ≤ n₂) :
    ∑ s ∈ Finset.range r₁, ∑ t ∈ Finset.range r₂, patch_site g n₁ n₂ (c + s) (d + t) ≤
      patch_energy g n₁ n₂ :=
  (Finset.sum_le_sum fun s _ =>
    patch_shift_le (fun t => patch_site_nonneg g n₁ n₂ (c + s) t) h2).trans
    (patch_shift_le (f := fun s => ∑ t ∈ Finset.range n₂, patch_site g n₁ n₂ s t)
      (fun _ => Finset.sum_nonneg fun _ _ => patch_site_nonneg _ _ _ _ _) h1)

/-- The energy of a subrectangle is part of the energy. -/
private lemma patch_sub (g : ℕ → ℕ → ℝ) {n₁ n₂ c d r₁ r₂ : ℕ} (h1 : c + r₁ ≤ n₁)
    (h2 : d + r₂ ≤ n₂) :
    patch_energy (fun s t => g (c + s) (d + t)) r₁ r₂ ≤ patch_energy g n₁ n₂ :=
  (patch_sub_site g h1 h2).trans (patch_sites_le g h1 h2)

private lemma patch_mono (g : ℕ → ℕ → ℝ) {n₁ n₂ r₁ r₂ : ℕ} (h1 : r₁ ≤ n₁) (h2 : r₂ ≤ n₂) :
    patch_energy g r₁ r₂ ≤ patch_energy g n₁ n₂ := by
  have := patch_sub g (n₁ := n₁) (n₂ := n₂) (c := 0) (d := 0) (r₁ := r₁) (r₂ := r₂)
    (by omega) (by omega)
  simpa only [zero_add] using this

/-- The mean over a subrectangle against the mean over the rectangle. -/
private lemma patch_sub_mean (g : ℕ → ℕ → ℝ) {r₁ r₂ c d a₁ a₂ : ℕ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
    (h1 : c + a₁ ≤ r₁) (h2 : d + a₂ ≤ r₂) {r : ℝ} (s1 : (r₁ : ℝ) ≤ r) (s2 : (r₂ : ℝ) ≤ r) :
    (patch_mean (fun s t => g (c + s) (d + t)) a₁ a₂ - patch_mean g r₁ r₂) ^ 2 * (a₁ * a₂) ≤
      2 * r ^ 2 * patch_energy g r₁ r₂ := by
  set m := patch_mean g r₁ r₂
  set μ := patch_mean (fun s t => g (c + s) (d + t)) a₁ a₂ with hμ
  have hr₁ : 0 < r₁ := by omega
  have hr₂ : 0 < r₂ := by omega
  have hc0 : (0 : ℝ) < a₁ * a₂ := by
    have a : (0 : ℝ) < a₁ := by exact_mod_cast ha₁
    have b : (0 : ℝ) < a₂ := by exact_mod_cast ha₂
    positivity
  refine le_trans ?_ (patch_poincare g hr₁ hr₂ s1 s2)
  have sub : ∑ s ∈ Finset.range a₁, ∑ t ∈ Finset.range a₂, (g (c + s) (d + t) - m) ^ 2 ≤
      ∑ s ∈ Finset.range r₁, ∑ t ∈ Finset.range r₂, (g s t - m) ^ 2 :=
    (Finset.sum_le_sum fun s _ =>
      patch_shift_le (f := fun t => (g (c + s) t - m) ^ 2) (fun _ => sq_nonneg _) h2).trans
      (patch_shift_le (f := fun s => ∑ t ∈ Finset.range r₂, (g s t - m) ^ 2)
        (fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) h1)
  refine le_trans ?_ sub
  have e : (μ - m) * (a₁ * a₂) =
      ∑ x ∈ Finset.range a₁ ×ˢ Finset.range a₂, (g (c + x.1) (d + x.2) - m) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Finset.sum_product,
      Finset.card_product, Finset.card_range, Finset.card_range, hμ, patch_mean, sub_mul,
      div_mul_cancel₀ _ hc0.ne', Nat.cast_mul]
    ring
  have cs := patch_sq_sum (Finset.range a₁ ×ˢ Finset.range a₂) fun x => g (c + x.1) (d + x.2) - m
  rw [← e, Finset.card_product, Finset.card_range, Finset.card_range, Nat.cast_mul,
    Finset.sum_product] at cs
  refine le_of_mul_le_mul_right ?_ hc0
  nlinarith

/-! ### Reflection, and the pinned inequality for any ratio of the sides -/

private lemma patch_reflect (g : ℕ → ℕ → ℝ) (n₁ n₂ : ℕ) :
    patch_energy (fun s t => g (min s (2 * n₁ - 1 - s)) t) (2 * n₁) n₂ ≤
      2 * patch_energy g n₁ n₂ := by
  set F := fun s t => g (min s (2 * n₁ - 1 - s)) t with hF
  have low : ∀ s < n₁, ∀ t, patch_site F (2 * n₁) n₂ s t ≤ patch_site g n₁ n₂ s t := by
    intro s hs t
    have e : min s (2 * n₁ - 1 - s) = s := by omega
    unfold patch_site
    refine add_le_add ?_ (le_of_eq ?_)
    · rw [ite_eq_left (show s + 1 < 2 * n₁ by omega)]
      by_cases a : s + 1 < n₁
      · have e' : min (s + 1) (2 * n₁ - 1 - (s + 1)) = s + 1 := by omega
        simp only [hF, e, e', ite_eq_left a, le_refl]
      · have e' : min (s + 1) (2 * n₁ - 1 - (s + 1)) = s := by omega
        simp [hF, e, e', a]
    · simp only [hF, e]
  have high : ∀ s < n₁, ∀ t, patch_site F (2 * n₁) n₂ (2 * n₁ - 1 - s) t ≤
      (if 0 < s then (g s t - g (s - 1) t) ^ 2 else 0) +
        if t + 1 < n₂ then (g s (t + 1) - g s t) ^ 2 else 0 := by
    intro s hs t
    have e : min (2 * n₁ - 1 - s) (2 * n₁ - 1 - (2 * n₁ - 1 - s)) = s := by omega
    unfold patch_site
    refine add_le_add ?_ (le_of_eq ?_)
    · by_cases a : 0 < s
      · have e' : min (2 * n₁ - 1 - s + 1) (2 * n₁ - 1 - (2 * n₁ - 1 - s + 1)) = s - 1 := by
          omega
        rw [ite_eq_left (show 2 * n₁ - 1 - s + 1 < 2 * n₁ by omega), ite_eq_left a]
        simp only [hF, e, e']
        rw [sub_sq_comm]
      · rw [ite_eq_right (show ¬2 * n₁ - 1 - s + 1 < 2 * n₁ by omega), ite_eq_right a]
    · simp only [hF, e]
  have shift : ∀ t, ∑ s ∈ Finset.range n₁, (if 0 < s then (g s t - g (s - 1) t) ^ 2 else 0) =
      ∑ s ∈ Finset.range n₁, if s + 1 < n₁ then (g (s + 1) t - g s t) ^ 2 else 0 := by
    intro t
    cases n₁ with
    | zero => simp
    | succ n =>
      rw [Finset.sum_range_succ', Finset.sum_range_succ,
        ite_eq_right (lt_irrefl 0), ite_eq_right (lt_irrefl (n + 1))]
      refine congrArg (· + 0) (Finset.sum_congr rfl fun s hs => ?_)
      rw [Finset.mem_range] at hs
      rw [ite_eq_left (show 0 < s + 1 by omega), ite_eq_left (show s + 1 < n + 1 by omega),
        Nat.add_sub_cancel]
  have split : patch_energy F (2 * n₁) n₂ =
      (∑ s ∈ Finset.range n₁, ∑ t ∈ Finset.range n₂, patch_site F (2 * n₁) n₂ s t) +
        ∑ s ∈ Finset.range n₁, ∑ t ∈ Finset.range n₂,
          patch_site F (2 * n₁) n₂ (2 * n₁ - 1 - s) t := by
    have r : Finset.range (2 * n₁) = Finset.range (n₁ + n₁) := by rw [two_mul]
    rw [patch_energy, r, Finset.sum_range_add]
    refine congrArg _ ?_
    rw [← Finset.sum_range_reflect
      (fun s => ∑ t ∈ Finset.range n₂, patch_site F (2 * n₁) n₂ (n₁ + s) t) n₁]
    refine Finset.sum_congr rfl fun s hs => ?_
    rw [Finset.mem_range] at hs
    rw [show n₁ + (n₁ - 1 - s) = 2 * n₁ - 1 - s by omega]
  have mirror : (∑ s ∈ Finset.range n₁, ∑ t ∈ Finset.range n₂,
      ((if 0 < s then (g s t - g (s - 1) t) ^ 2 else 0) +
        if t + 1 < n₂ then (g s (t + 1) - g s t) ^ 2 else 0)) = patch_energy g n₁ n₂ := by
    simp only [patch_energy, patch_site, Finset.sum_add_distrib]
    refine congrArg (· + _) ?_
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun t _ => shift t
  rw [split, two_mul (patch_energy g n₁ n₂)]
  refine add_le_add ?_ (le_trans ?_ mirror.le)
  · exact Finset.sum_le_sum fun s hs => Finset.sum_le_sum fun t _ =>
      low s (Finset.mem_range.1 hs) t
  · exact Finset.sum_le_sum fun s hs => Finset.sum_le_sum fun t _ =>
      high s (Finset.mem_range.1 hs) t

private lemma patch_swap (g : ℕ → ℕ → ℝ) (n₁ n₂ : ℕ) :
    patch_energy (fun s t => g t s) n₂ n₁ = patch_energy g n₁ n₂ := by
  unfold patch_energy
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => add_comm _ _

private lemma patch_reflect₂ (g : ℕ → ℕ → ℝ) (n₁ n₂ : ℕ) :
    patch_energy (fun s t => g (min s (2 * n₁ - 1 - s)) (min t (2 * n₂ - 1 - t)))
      (2 * n₁) (2 * n₂) ≤ 4 * patch_energy g n₁ n₂ := by
  have a := patch_reflect g n₁ n₂
  have b := patch_reflect (fun t s => g (min s (2 * n₁ - 1 - s)) t) n₂ (2 * n₁)
  rw [patch_swap (fun s t => g (min s (2 * n₁ - 1 - s)) (min t (2 * n₂ - 1 - t))),
    patch_swap (fun s t => g (min s (2 * n₁ - 1 - s)) t)] at b
  linarith

private lemma patch_extend (j : ℕ) (g : ℕ → ℕ → ℝ) (n₁ n₂ : ℕ) :
    ∃ F : ℕ → ℕ → ℝ, (∀ s < n₁, ∀ t < n₂, F s t = g s t) ∧
      patch_energy F (2 ^ j * n₁) (2 ^ j * n₂) ≤ 4 ^ j * patch_energy g n₁ n₂ := by
  induction j with
  | zero => exact ⟨g, fun _ _ _ _ => rfl, by simp⟩
  | succ j ih =>
    obtain ⟨F, hF, hE⟩ := ih
    refine ⟨fun s t => F (min s (2 * (2 ^ j * n₁) - 1 - s)) (min t (2 * (2 ^ j * n₂) - 1 - t)),
      fun s hs t ht => ?_, ?_⟩
    · have a : n₁ ≤ 2 ^ j * n₁ := Nat.le_mul_of_pos_left _ (by positivity)
      have b : n₂ ≤ 2 ^ j * n₂ := Nat.le_mul_of_pos_left _ (by positivity)
      have c : min s (2 * (2 ^ j * n₁) - 1 - s) = s := by omega
      have d : min t (2 * (2 ^ j * n₂) - 1 - t) = t := by omega
      simp only [c, d]
      exact hF s hs t ht
    · have e : ∀ n : ℕ, 2 ^ (j + 1) * n = 2 * (2 ^ j * n) := fun n => by ring
      rw [e, e, pow_succ' (4 : ℝ), mul_assoc]
      exact (patch_reflect₂ F _ _).trans (mul_le_mul_of_nonneg_left hE (by norm_num))

omit [NeZero N] in
private lemma patch_box_sum (a : Site N) {m₁ m₂ : ℕ} (h1 : m₁ ≤ N) (h2 : m₂ ≤ N)
    (F : Site N → ℝ) :
    ∑ x ∈ latBox a m₁ m₂, F x = ∑ s ∈ Finset.range m₁, ∑ t ∈ Finset.range m₂,
      F (a.1 + (s : ZMod N), a.2 + (t : ZMod N)) := by
  rw [← Finset.sum_product (Finset.range m₁) (Finset.range m₂)
    fun i => F (a.1 + (i.1 : ZMod N), a.2 + (i.2 : ZMod N))]
  refine Finset.sum_image fun i hi j hj hij => ?_
  simp only [Finset.coe_product, Set.mem_prod, Finset.coe_range, Set.mem_Iio] at hi hj
  rw [Prod.mk.injEq, add_right_inj, add_right_inj] at hij
  have e1 := congrArg ZMod.val hij.1
  have e2 := congrArg ZMod.val hij.2
  rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at e1 e2
  exact Prod.ext e1 e2

/-- The pinned Poincaré inequality on a rectangle of indices with sides of ratio at most `R`. -/
private lemma patch_pinned (R : ℕ) : ∃ K : ℝ, 0 < K ∧ ∀ (g : ℕ → ℕ → ℝ) (n₁ n₂ : ℕ),
    0 < n₁ → 0 < n₂ → n₁ ≤ R * n₂ → n₂ ≤ R * n₁ → (∃ s₀ < n₁, ∃ t₀ < n₂, g s₀ t₀ = 0) →
    ∑ s ∈ Finset.range n₁, ∑ t ∈ Finset.range n₂, g s t ^ 2 ≤
      K * (n₁ * n₂) * (1 + Real.log (max n₁ n₂ : ℕ)) * patch_energy g n₁ n₂ := by
  obtain ⟨C₀, hC₀, H⟩ := box_pinned_poincare
  refine ⟨C₀ * (R + 1) * 4 ^ R, by positivity, fun g n₁ n₂ h1 h2 r1 r2 ⟨s₀, hs₀, t₀, ht₀, h0⟩ => ?_⟩
  set M := max n₁ n₂ with hM
  obtain ⟨F, hF, hE⟩ := patch_extend R g n₁ n₂
  have h2R : R ≤ 2 ^ R := Nat.lt_two_pow_self.le
  have m1 : M ≤ 2 ^ R * n₁ :=
    max_le (Nat.le_mul_of_pos_left _ (by positivity)) (r2.trans (Nat.mul_le_mul_right _ h2R))
  have m2 : M ≤ 2 ^ R * n₂ :=
    max_le (r1.trans (Nat.mul_le_mul_right _ h2R)) (Nat.le_mul_of_pos_left _ (by positivity))
  have hM1 : 1 ≤ M := by omega
  have val : ∀ s ≤ M, ((s : ZMod (M + 1))).val = s := fun s hs =>
    ZMod.val_natCast_of_lt (by omega)
  have mem : ∀ s ≤ M, ∀ t ≤ M, (((0 : Site (M + 1)).1 + (s : ZMod (M + 1)),
      (0 : Site (M + 1)).2 + (t : ZMod (M + 1))) ∈ latBox (0 : Site (M + 1)) M M ↔
        s < M ∧ t < M) := by
    intro s hs t ht
    simp only [latBox, Finset.mem_image, Finset.mem_product, Finset.mem_range, Prod.exists,
      Prod.mk.injEq, add_right_inj]
    constructor
    · rintro ⟨i, j, ⟨hi, hj⟩, ei, ej⟩
      have a := congrArg ZMod.val ei
      have b := congrArg ZMod.val ej
      rw [val i hi.le, val s hs] at a
      rw [val j hj.le, val t ht] at b
      omega
    · rintro ⟨a, b⟩
      exact ⟨s, t, ⟨a, b⟩, rfl, rfl⟩
  set f : Site (M + 1) → ℝ := fun x => F x.1.val x.2.val with hf
  have fv : ∀ s ≤ M, ∀ t ≤ M, f ((0 : Site (M + 1)).1 + (s : ZMod (M + 1)),
      (0 : Site (M + 1)).2 + (t : ZMod (M + 1))) = F s t := by
    intro s hs t ht
    simp only [hf, Prod.fst_zero, Prod.snd_zero, zero_add, val s hs, val t ht]
  have pin : ∃ p ∈ latBox (0 : Site (M + 1)) M M, f p = 0 := by
    have a : s₀ < M := by omega
    have b : t₀ < M := by omega
    refine ⟨_, (mem s₀ a.le t₀ b.le).2 ⟨a, b⟩, ?_⟩
    rw [fv s₀ a.le t₀ b.le, hF s₀ hs₀ t₀ ht₀, h0]
  have hb := H (M + 1) 0 M M hM1 hM1 (by omega) (by omega) (by omega) (by omega) f pin
  have mass : ∑ x ∈ latBox (0 : Site (M + 1)) M M, f x ^ 2 =
      ∑ s ∈ Finset.range M, ∑ t ∈ Finset.range M, F s t ^ 2 := by
    rw [patch_box_sum _ (by omega) (by omega)]
    refine Finset.sum_congr rfl fun s hs => Finset.sum_congr rfl fun t ht => ?_
    rw [Finset.mem_range] at hs ht
    rw [fv s hs.le t ht.le]
  have grad : gradOn (latBox (0 : Site (M + 1)) M M) f = patch_energy F M M := by
    rw [gradOn, patch_box_sum _ (by omega) (by omega), patch_energy]
    refine Finset.sum_congr rfl fun s hs => Finset.sum_congr rfl fun t ht => ?_
    rw [Finset.mem_range] at hs ht
    have ex : ((0 : Site (M + 1)).1 + (s : ZMod (M + 1)),
        (0 : Site (M + 1)).2 + (t : ZMod (M + 1))) + (1, 0) =
        ((0 : Site (M + 1)).1 + ((s + 1 : ℕ) : ZMod (M + 1)),
          (0 : Site (M + 1)).2 + (t : ZMod (M + 1))) := by
      rw [Prod.mk_add_mk, add_zero, Nat.cast_add, Nat.cast_one, add_assoc]
    have ey : ((0 : Site (M + 1)).1 + (s : ZMod (M + 1)),
        (0 : Site (M + 1)).2 + (t : ZMod (M + 1))) + (0, 1) =
        ((0 : Site (M + 1)).1 + (s : ZMod (M + 1)),
          (0 : Site (M + 1)).2 + ((t + 1 : ℕ) : ZMod (M + 1))) := by
      rw [Prod.mk_add_mk, add_zero, Nat.cast_add, Nat.cast_one, add_assoc]
    unfold patch_site
    rw [ex, ey]
    refine congrArg₂ (· + ·) ?_ ?_
    · by_cases a : s + 1 < M
      · rw [ite_eq_left ((mem (s + 1) a.le t ht.le).2 ⟨a, ht⟩), ite_eq_left a,
          fv (s + 1) a.le t ht.le, fv s hs.le t ht.le]
      · rw [ite_eq_right fun c => a ((mem (s + 1) hs t ht.le).1 c).1, ite_eq_right a]
    · by_cases a : t + 1 < M
      · rw [ite_eq_left ((mem s hs.le (t + 1) a.le).2 ⟨hs, a⟩), ite_eq_left a,
          fv s hs.le (t + 1) a.le, fv s hs.le t ht.le]
      · rw [ite_eq_right fun c => a ((mem s hs.le (t + 1) ht).1 c).2, ite_eq_right a]
  rw [mass, grad] at hb
  have E1 : patch_energy F M M ≤ 4 ^ R * patch_energy g n₁ n₂ := (patch_mono F m1 m2).trans hE
  have S1 : ∑ s ∈ Finset.range n₁, ∑ t ∈ Finset.range n₂, g s t ^ 2 ≤
      ∑ s ∈ Finset.range M, ∑ t ∈ Finset.range M, F s t ^ 2 := by
    have a : ∑ s ∈ Finset.range n₁, ∑ t ∈ Finset.range n₂, g s t ^ 2 =
        ∑ s ∈ Finset.range n₁, ∑ t ∈ Finset.range n₂, F s t ^ 2 :=
      Finset.sum_congr rfl fun s hs => Finset.sum_congr rfl fun t ht => by
        rw [hF s (Finset.mem_range.1 hs) t (Finset.mem_range.1 ht)]
    rw [a]
    refine le_trans (Finset.sum_le_sum fun s _ => ?_)
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 (le_max_left n₁ n₂))
        fun _ _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 (le_max_right n₁ n₂))
      fun _ _ _ => sq_nonneg _
  have MM : (M : ℝ) * M ≤ (R + 1) * (n₁ * n₂) := by
    have : M * M ≤ (R + 1) * (n₁ * n₂) := by
      rcases le_total n₁ n₂ with c | c
      · have e : M = n₂ := max_eq_right c
        calc M * M = n₂ * n₂ := by rw [e]
          _ ≤ (R + 1) * n₁ * n₂ := Nat.mul_le_mul_right _ (by rw [add_mul]; omega)
          _ = _ := by ring
      · have e : M = n₁ := max_eq_left c
        calc M * M = n₁ * n₁ := by rw [e]
          _ ≤ n₁ * ((R + 1) * n₂) := Nat.mul_le_mul_left _ (by rw [add_mul]; omega)
          _ = _ := by ring
    exact_mod_cast this
  have L0 : 0 ≤ Real.log M := Real.log_natCast_nonneg _
  have E0 : 0 ≤ patch_energy g n₁ n₂ := patch_energy_nonneg _ _ _
  refine (S1.trans hb).trans ?_
  calc C₀ * (M * M) * (1 + Real.log M) * patch_energy F M M
      ≤ C₀ * ((R + 1) * (n₁ * n₂)) * (1 + Real.log M) * (4 ^ R * patch_energy g n₁ n₂) := by
        have := patch_energy_nonneg F M M
        gcongr
    _ = _ := by ring

/-! ### Blocks and the coarse grid -/

private lemma patch_blocks_one (u : ℕ → ℝ) (k ℓ : ℕ) :
    ∑ s ∈ Finset.range (k * ℓ), u s =
      ∑ I ∈ Finset.range k, ∑ s ∈ Finset.range ℓ, u (I * ℓ + s) := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]

private lemma patch_blocks (f : ℕ → ℕ → ℝ) (k₁ k₂ ℓ : ℕ) :
    ∑ s ∈ Finset.range (k₁ * ℓ), ∑ t ∈ Finset.range (k₂ * ℓ), f s t =
      ∑ I ∈ Finset.range k₁, ∑ J ∈ Finset.range k₂, ∑ s ∈ Finset.range ℓ, ∑ t ∈ Finset.range ℓ,
        f (I * ℓ + s) (J * ℓ + t) := by
  rw [patch_blocks_one]
  refine Finset.sum_congr rfl fun I _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun s _ => patch_blocks_one (f (I * ℓ + s)) k₂ ℓ

/-- The mass is at most the energy inside blocks of side `ℓ` and the mass of the block means. -/
private lemma patch_mass (F : ℕ → ℕ → ℝ) (k₁ k₂ : ℕ) {ℓ : ℕ} (hℓ : 0 < ℓ) :
    ∑ s ∈ Finset.range (k₁ * ℓ), ∑ t ∈ Finset.range (k₂ * ℓ), F s t ^ 2 ≤
      4 * ℓ ^ 2 * patch_energy F (k₁ * ℓ) (k₂ * ℓ) + 2 * ℓ ^ 2 *
        ∑ I ∈ Finset.range k₁, ∑ J ∈ Finset.range k₂,
          patch_mean (fun s t => F (I * ℓ + s) (J * ℓ + t)) ℓ ℓ ^ 2 := by
  have hE : patch_energy F (k₁ * ℓ) (k₂ * ℓ) = ∑ I ∈ Finset.range k₁, ∑ J ∈ Finset.range k₂,
      ∑ s ∈ Finset.range ℓ, ∑ t ∈ Finset.range ℓ,
        patch_site F (k₁ * ℓ) (k₂ * ℓ) (I * ℓ + s) (J * ℓ + t) := patch_blocks _ _ _ _
  rw [patch_blocks (fun s t => F s t ^ 2), hE, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun I hI => ?_
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun J hJ => ?_
  rw [Finset.mem_range] at hI hJ
  set μ := patch_mean (fun s t => F (I * ℓ + s) (J * ℓ + t)) ℓ ℓ with hμ
  have p := patch_poincare (fun s t => F (I * ℓ + s) (J * ℓ + t)) hℓ hℓ (r := ℓ) le_rfl le_rfl
  rw [← hμ] at p
  have s := patch_sub_site F (n₁ := k₁ * ℓ) (n₂ := k₂ * ℓ) (c := I * ℓ) (d := J * ℓ) (r₁ := ℓ)
    (r₂ := ℓ)
    (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hI)
    (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hJ)
  have a : ∑ s ∈ Finset.range ℓ, ∑ t ∈ Finset.range ℓ, F (I * ℓ + s) (J * ℓ + t) ^ 2 ≤
      2 * (∑ s ∈ Finset.range ℓ, ∑ t ∈ Finset.range ℓ, (F (I * ℓ + s) (J * ℓ + t) - μ) ^ 2) +
        2 * ℓ ^ 2 * μ ^ 2 := by
    have c : ∑ _s ∈ Finset.range ℓ, ∑ _t ∈ Finset.range ℓ, 2 * μ ^ 2 = 2 * ℓ ^ 2 * μ ^ 2 := by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      ring
    rw [← c, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun s _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun t _ => ?_
    nlinarith [sq_nonneg (F (I * ℓ + s) (J * ℓ + t) - 2 * μ)]
  have b := mul_le_mul_of_nonneg_left s (show (0 : ℝ) ≤ 4 * ℓ ^ 2 by positivity)
  linarith

/-- The block means are pinned at one block: §49.2 [sub:readings-2], the logarithm. -/
private lemma patch_coarse (R : ℕ) : ∃ K : ℝ, 0 < K ∧ ∀ (F : ℕ → ℕ → ℝ) (k₁ k₂ ℓ I₀ J₀ : ℕ),
    0 < ℓ → k₁ ≤ R * k₂ → k₂ ≤ R * k₁ → I₀ < k₁ → J₀ < k₂ →
    ∑ I ∈ Finset.range k₁, ∑ J ∈ Finset.range k₂,
        (patch_mean (fun s t => F (I * ℓ + s) (J * ℓ + t)) ℓ ℓ -
          patch_mean (fun s t => F (I₀ * ℓ + s) (J₀ * ℓ + t)) ℓ ℓ) ^ 2 ≤
      K * (k₁ * k₂) * (1 + Real.log (max k₁ k₂ : ℕ)) * patch_energy F (k₁ * ℓ) (k₂ * ℓ) := by
  obtain ⟨K, hK, H⟩ := patch_pinned R
  refine ⟨128 * K, by positivity, fun F k₁ k₂ ℓ I₀ J₀ hℓ r1 r2 hI hJ => ?_⟩
  set μ : ℕ → ℕ → ℝ := fun I J => patch_mean (fun s t => F (I * ℓ + s) (J * ℓ + t)) ℓ ℓ with hμ
  change ∑ I ∈ Finset.range k₁, ∑ J ∈ Finset.range k₂, (μ I J - μ I₀ J₀) ^ 2 ≤ _
  set X : ℕ → ℕ → ℝ := fun I J => ∑ s ∈ Finset.range ℓ, ∑ t ∈ Finset.range ℓ,
    patch_site F (k₁ * ℓ) (k₂ * ℓ) (I * ℓ + s) (J * ℓ + t) with hX
  have X0 : ∀ I J, 0 ≤ X I J := fun _ _ =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => patch_site_nonneg _ _ _ _ _
  have hE : patch_energy F (k₁ * ℓ) (k₂ * ℓ) =
      ∑ I ∈ Finset.range k₁, ∑ J ∈ Finset.range k₂, X I J := patch_blocks _ _ _ _
  have le : ∀ {I k : ℕ}, I < k → I * ℓ + ℓ ≤ k * ℓ := fun h => by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ h
  have step : ∀ (c d r₁ r₂ x y : ℕ), ℓ ≤ r₁ → ℓ ≤ r₂ → x + ℓ ≤ r₁ → y + ℓ ≤ r₂ →
      (r₁ : ℝ) ≤ 2 * ℓ → (r₂ : ℝ) ≤ 2 * ℓ →
      (patch_mean (fun s t => F (c + (x + s)) (d + (y + t))) ℓ ℓ -
        patch_mean (fun s t => F (c + s) (d + t)) r₁ r₂) ^ 2 ≤
        8 * patch_energy (fun s t => F (c + s) (d + t)) r₁ r₂ := by
    intro c d r₁ r₂ x y _ _ hx hy s1 s2
    have p := patch_sub_mean (fun s t => F (c + s) (d + t)) hℓ hℓ hx hy s1 s2
    have hℓ0 : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
    refine le_of_mul_le_mul_right (p.trans_eq ?_) (mul_pos hℓ0 hℓ0)
    ring
  have horiz : ∀ I J, I + 1 < k₁ → J < k₂ →
      (μ (I + 1) J - μ I J) ^ 2 ≤ 32 * (X I J + X (I + 1) J) := by
    intro I J h1 h2
    have a := step (I * ℓ) (J * ℓ) (2 * ℓ) ℓ 0 0 (by omega) le_rfl (by omega) (by omega)
      (by push_cast; linarith) (by
        have : (0 : ℝ) ≤ ℓ := Nat.cast_nonneg _
        linarith)
    have b := step (I * ℓ) (J * ℓ) (2 * ℓ) ℓ ℓ 0 (by omega) le_rfl (by omega) (by omega)
      (by push_cast; linarith) (by
        have : (0 : ℝ) ≤ ℓ := Nat.cast_nonneg _
        linarith)
    have e1 : patch_mean (fun s t => F (I * ℓ + (0 + s)) (J * ℓ + (0 + t))) ℓ ℓ = μ I J := by
      simp only [hμ, zero_add]
    have e2 : patch_mean (fun s t => F (I * ℓ + (ℓ + s)) (J * ℓ + (0 + t))) ℓ ℓ = μ (I + 1) J := by
      have : ∀ s, I * ℓ + (ℓ + s) = (I + 1) * ℓ + s := fun s => by ring
      simp only [hμ, zero_add, this]
    rw [e1] at a
    rw [e2] at b
    have s := patch_sub_site F (n₁ := k₁ * ℓ) (n₂ := k₂ * ℓ) (c := I * ℓ) (d := J * ℓ)
      (r₁ := 2 * ℓ) (r₂ := ℓ)
      (by
        have := le h1
        rw [Nat.succ_mul] at this
        omega)
      (le h2)
    have t : ∑ s ∈ Finset.range (2 * ℓ), ∑ t ∈ Finset.range ℓ,
        patch_site F (k₁ * ℓ) (k₂ * ℓ) (I * ℓ + s) (J * ℓ + t) = X I J + X (I + 1) J := by
      have : ∀ s, I * ℓ + (ℓ + s) = (I + 1) * ℓ + s := fun s => by ring
      rw [two_mul, Finset.sum_range_add]
      simp only [hX, this]
    rw [t] at s
    nlinarith [sq_nonneg (μ (I + 1) J - patch_mean (fun s t => F (I * ℓ + s) (J * ℓ + t))
      (2 * ℓ) ℓ + (μ I J - patch_mean (fun s t => F (I * ℓ + s) (J * ℓ + t)) (2 * ℓ) ℓ))]
  have vert : ∀ I J, I < k₁ → J + 1 < k₂ →
      (μ I (J + 1) - μ I J) ^ 2 ≤ 32 * (X I J + X I (J + 1)) := by
    intro I J h1 h2
    have a := step (I * ℓ) (J * ℓ) ℓ (2 * ℓ) 0 0 le_rfl (by omega) (by omega) (by omega)
      (by
        have : (0 : ℝ) ≤ ℓ := Nat.cast_nonneg _
        linarith) (by push_cast; linarith)
    have b := step (I * ℓ) (J * ℓ) ℓ (2 * ℓ) 0 ℓ le_rfl (by omega) (by omega) (by omega)
      (by
        have : (0 : ℝ) ≤ ℓ := Nat.cast_nonneg _
        linarith) (by push_cast; linarith)
    have e1 : patch_mean (fun s t => F (I * ℓ + (0 + s)) (J * ℓ + (0 + t))) ℓ ℓ = μ I J := by
      simp only [hμ, zero_add]
    have e2 : patch_mean (fun s t => F (I * ℓ + (0 + s)) (J * ℓ + (ℓ + t))) ℓ ℓ = μ I (J + 1) := by
      have : ∀ t, J * ℓ + (ℓ + t) = (J + 1) * ℓ + t := fun t => by ring
      simp only [hμ, zero_add, this]
    rw [e1] at a
    rw [e2] at b
    have s := patch_sub_site F (n₁ := k₁ * ℓ) (n₂ := k₂ * ℓ) (c := I * ℓ) (d := J * ℓ)
      (r₁ := ℓ) (r₂ := 2 * ℓ) (le h1)
      (by
        have := le h2
        rw [Nat.succ_mul] at this
        omega)
    have t : ∑ s ∈ Finset.range ℓ, ∑ t ∈ Finset.range (2 * ℓ),
        patch_site F (k₁ * ℓ) (k₂ * ℓ) (I * ℓ + s) (J * ℓ + t) = X I J + X I (J + 1) := by
      have : ∀ t, J * ℓ + (ℓ + t) = (J + 1) * ℓ + t := fun t => by ring
      simp only [hX]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [two_mul, Finset.sum_range_add]
      simp only [this]
    rw [t] at s
    nlinarith [sq_nonneg (μ I (J + 1) - patch_mean (fun s t => F (I * ℓ + s) (J * ℓ + t))
      ℓ (2 * ℓ) + (μ I J - patch_mean (fun s t => F (I * ℓ + s) (J * ℓ + t)) ℓ (2 * ℓ)))]
  have shift : ∀ (u : ℕ → ℝ), (∀ i, 0 ≤ u i) → ∀ k : ℕ,
      ∑ i ∈ Finset.range k, (if i + 1 < k then u (i + 1) else 0) ≤ ∑ i ∈ Finset.range k, u i := by
    intro u hu k
    cases k with
    | zero => simp
    | succ n =>
      rw [Finset.sum_range_succ, ite_eq_right (lt_irrefl (n + 1)), add_zero,
        Finset.sum_range_succ' u]
      refine le_add_of_le_of_nonneg (Finset.sum_le_sum fun i hi => ?_) (hu 0)
      rw [Finset.mem_range] at hi
      rw [ite_eq_left (show i + 1 < n + 1 by omega)]
  set φ : ℕ → ℕ → ℝ := fun I J => μ I J - μ I₀ J₀ with hφ
  have coarse : patch_energy φ k₁ k₂ ≤ 128 * patch_energy F (k₁ * ℓ) (k₂ * ℓ) := by
    have pt : ∀ I ∈ Finset.range k₁, ∀ J ∈ Finset.range k₂, patch_site φ k₁ k₂ I J ≤
        32 * (X I J + if I + 1 < k₁ then X (I + 1) J else 0) +
          32 * (X I J + if J + 1 < k₂ then X I (J + 1) else 0) := by
      intro I hI' J hJ'
      rw [Finset.mem_range] at hI' hJ'
      unfold patch_site
      refine add_le_add ?_ ?_
      · by_cases a : I + 1 < k₁
        · rw [ite_eq_left a, ite_eq_left a]
          simp only [hφ, sub_sub_sub_cancel_right]
          exact horiz I J a hJ'
        · rw [ite_eq_right a, ite_eq_right a, add_zero]
          exact mul_nonneg (by norm_num) (X0 _ _)
      · by_cases a : J + 1 < k₂
        · rw [ite_eq_left a, ite_eq_left a]
          simp only [hφ, sub_sub_sub_cancel_right]
          exact vert I J hI' a
        · rw [ite_eq_right a, ite_eq_right a, add_zero]
          exact mul_nonneg (by norm_num) (X0 _ _)
    have h1 : ∑ I ∈ Finset.range k₁, ∑ J ∈ Finset.range k₂,
        (if I + 1 < k₁ then X (I + 1) J else 0) ≤
        ∑ I ∈ Finset.range k₁, ∑ J ∈ Finset.range k₂, X I J := by
      rw [Finset.sum_comm]
      conv_rhs => rw [Finset.sum_comm]
      exact Finset.sum_le_sum fun J _ => shift (fun I => X I J) (fun _ => X0 _ _) k₁
    have h2 : ∑ I ∈ Finset.range k₁, ∑ J ∈ Finset.range k₂,
        (if J + 1 < k₂ then X I (J + 1) else 0) ≤
        ∑ I ∈ Finset.range k₁, ∑ J ∈ Finset.range k₂, X I J :=
      Finset.sum_le_sum fun I _ => shift (X I) (X0 I) k₂
    refine (Finset.sum_le_sum fun I hI' => Finset.sum_le_sum fun J hJ' => pt I hI' J hJ').trans ?_
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, mul_add]
    rw [hE]
    linarith
  have pin := H φ k₁ k₂ (by omega) (by omega) r1 r2 ⟨I₀, hI, J₀, hJ, by simp only [hφ, sub_self]⟩
  have L0 : 0 ≤ Real.log (max k₁ k₂ : ℕ) := Real.log_natCast_nonneg _
  refine pin.trans ?_
  calc K * (k₁ * k₂) * (1 + Real.log (max k₁ k₂ : ℕ)) * patch_energy φ k₁ k₂
      ≤ K * (k₁ * k₂) * (1 + Real.log (max k₁ k₂ : ℕ)) *
          (128 * patch_energy F (k₁ * ℓ) (k₂ * ℓ)) := by
        gcongr
    _ = _ := by ring

/-- The block at the corner of a smaller rectangle and that rectangle have close means. -/
private lemma patch_compare (g : ℕ → ℕ → ℝ) {m₁ m₂ ℓ p₁ p₂ q₁ q₂ : ℕ} (hℓ : 0 < ℓ)
    (a1 : ℓ ≤ q₁) (a2 : ℓ ≤ q₂) (b1 : p₁ + q₁ ≤ m₁) (b2 : p₂ + q₂ ≤ m₂) {T : ℝ}
    (t1 : (q₁ : ℝ) ≤ T * ℓ) (t2 : (q₂ : ℝ) ≤ T * ℓ) :
    (patch_mean (fun s t => g (p₁ / ℓ * ℓ + s) (p₂ / ℓ * ℓ + t)) ℓ ℓ -
      patch_mean (fun s t => g (p₁ + s) (p₂ + t)) q₁ q₂) ^ 2 ≤
      8 * (1 + T) ^ 2 * patch_energy g m₁ m₂ := by
  set c₁ := p₁ / ℓ * ℓ with hc₁
  set c₂ := p₂ / ℓ * ℓ with hc₂
  have d1 : c₁ ≤ p₁ := Nat.div_mul_le_self _ _
  have d2 : c₂ ≤ p₂ := Nat.div_mul_le_self _ _
  have f1 : p₁ < c₁ + ℓ := Nat.lt_div_mul_add hℓ
  have f2 : p₂ < c₂ + ℓ := Nat.lt_div_mul_add hℓ
  obtain ⟨x, hx⟩ : ∃ x, p₁ = c₁ + x := ⟨p₁ - c₁, by omega⟩
  obtain ⟨y, hy⟩ : ∃ y, p₂ = c₂ + y := ⟨p₂ - c₂, by omega⟩
  set G : ℕ → ℕ → ℝ := fun s t => g (c₁ + s) (c₂ + t) with hG
  have hℓ0 : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
  have side : ∀ (x q : ℕ), x < ℓ → (q : ℝ) ≤ T * ℓ → ((x + q : ℕ) : ℝ) ≤ (1 + T) * ℓ := by
    intro x q hx hq
    have : (x : ℝ) ≤ ℓ := by exact_mod_cast hx.le
    push_cast
    linarith
  have A := patch_sub_mean G (r₁ := x + q₁) (r₂ := y + q₂) (c := 0) (d := 0) hℓ hℓ
    (by omega) (by omega) (side x q₁ (by omega) t1) (side y q₂ (by omega) t2)
  have B := patch_sub_mean G (r₁ := x + q₁) (r₂ := y + q₂) (c := x) (d := y) (a₁ := q₁) (a₂ := q₂)
    (by omega) (by omega) le_rfl le_rfl (side x q₁ (by omega) t1) (side y q₂ (by omega) t2)
  have eA : patch_mean (fun s t => G (0 + s) (0 + t)) ℓ ℓ = patch_mean G ℓ ℓ := by
    simp only [zero_add]
  have eB : patch_mean (fun s t => G (x + s) (y + t)) q₁ q₂ =
      patch_mean (fun s t => g (p₁ + s) (p₂ + t)) q₁ q₂ := by
    simp only [hG, hx, hy, add_assoc]
  rw [eA] at A
  rw [eB] at B
  have S : patch_energy G (x + q₁) (y + q₂) ≤ patch_energy g m₁ m₂ :=
    patch_sub g (by omega) (by omega)
  have E0 := patch_energy_nonneg G (x + q₁) (y + q₂)
  set m := patch_mean G (x + q₁) (y + q₂)
  set μ := patch_mean G ℓ ℓ
  set ν := patch_mean (fun s t => g (p₁ + s) (p₂ + t)) q₁ q₂
  have A' : (μ - m) ^ 2 ≤ 2 * (1 + T) ^ 2 * patch_energy G (x + q₁) (y + q₂) := by
    refine le_of_mul_le_mul_right (A.trans_eq ?_) (mul_pos hℓ0 hℓ0)
    ring
  have B' : (ν - m) ^ 2 ≤ 2 * (1 + T) ^ 2 * patch_energy G (x + q₁) (y + q₂) := by
    have q : (ℓ : ℝ) * ℓ ≤ q₁ * q₂ :=
      mul_le_mul (by exact_mod_cast a1) (by exact_mod_cast a2) hℓ0.le (Nat.cast_nonneg _)
    refine le_of_mul_le_mul_right ?_ (mul_pos hℓ0 hℓ0)
    refine (mul_le_mul_of_nonneg_left q (sq_nonneg _)).trans (B.trans_eq ?_)
    ring
  have S' := mul_le_mul_of_nonneg_left S (show (0 : ℝ) ≤ 8 * (1 + T) ^ 2 by positivity)
  nlinarith [sq_nonneg (μ - m + (ν - m))]

/-! ### Scales -/

/-- A block side in sites of order `ρ`, no larger than any side of scale `ρ`. -/
private lemma patch_scale {C h ρ : ℝ} (hC : 1 ≤ C) (hh : 0 < h) (hhρ : h ≤ ρ) :
    ∃ ℓ : ℕ, 0 < ℓ ∧ (∀ q : ℕ, 1 ≤ q → ρ / C ≤ h * q → ℓ ≤ q) ∧ h * ℓ ≤ ρ ∧
      ρ ≤ 2 * C * h * ℓ := by
  have hρ : 0 < ρ := hh.trans_le hhρ
  have hC0 : 0 < C := by linarith
  set t := ρ / (C * h) with ht
  have t0 : 0 ≤ t := by positivity
  have et : t * (C * h) = ρ := by rw [ht, div_mul_cancel₀ _ (by positivity)]
  refine ⟨max 1 ⌊t⌋₊, by omega, fun q hq hqs => ?_, ?_, ?_⟩
  · refine max_le hq (Nat.floor_le_of_le ?_)
    rw [ht, div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ hC0] at hqs
    linarith
  · rcases le_or_gt ⌊t⌋₊ 1 with c | c
    · rw [max_eq_left c, Nat.cast_one, mul_one]
      exact hhρ
    · rw [max_eq_right c.le]
      have a := Nat.floor_le t0
      have b : h * t ≤ C * (h * t) := le_mul_of_one_le_left (by positivity) hC
      have c' := mul_le_mul_of_nonneg_left a hh.le
      linarith [show C * (h * t) = ρ by rw [← et]; ring]
  · have a : t ≤ 2 * (max 1 ⌊t⌋₊ : ℕ) := by
      have b := (Nat.lt_floor_add_one t).le
      have c : ⌊t⌋₊ + 1 ≤ 2 * max 1 ⌊t⌋₊ := by omega
      exact b.trans (by exact_mod_cast c)
    have d := mul_le_mul_of_nonneg_right a (show 0 ≤ C * h by positivity)
    rw [et] at d
    linarith

/-- Sides of blocks of rectangles of scale `b` have bounded ratio. -/
private lemma patch_ratio {C h b : ℝ} (hC : 1 ≤ C) (hh : 0 < h) {ℓ m₁ m₂ k₁ k₂ : ℕ} (hℓ : 0 < ℓ)
    (ub : h * m₁ ≤ C * b) (lb : b / C ≤ h * m₂) (a1 : k₁ * ℓ ≤ 3 * m₁) (a2 : m₂ ≤ k₂ * ℓ) :
    k₁ ≤ ⌈3 * C ^ 2⌉₊ * k₂ := by
  have hC0 : 0 < C := by linarith
  have h1 : (m₁ : ℝ) ≤ C ^ 2 * m₂ := by
    rw [div_le_iff₀ hC0] at lb
    have := mul_le_mul_of_nonneg_left lb hC0.le
    refine le_of_mul_le_mul_left ?_ hh
    linarith [show C * (h * m₂ * C) = h * (C ^ 2 * m₂) by ring]
  have a1' : (k₁ : ℝ) * ℓ ≤ 3 * m₁ := by exact_mod_cast a1
  have a2' : (m₂ : ℝ) ≤ k₂ * ℓ := by exact_mod_cast a2
  have h2 : (k₁ : ℝ) ≤ 3 * C ^ 2 * k₂ := by
    have hℓ0 : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
    refine le_of_mul_le_mul_right ?_ hℓ0
    have := mul_le_mul_of_nonneg_left a2' (sq_nonneg C)
    nlinarith
  have h3 : (k₁ : ℝ) ≤ ⌈3 * C ^ 2⌉₊ * k₂ :=
    h2.trans (mul_le_mul_of_nonneg_right (Nat.le_ceil _) (Nat.cast_nonneg _))
  exact_mod_cast h3

/-- The logarithm of the number of blocks is the logarithm of the ratio of the scales. -/
private lemma patch_log {C h ρ b : ℝ} (hC : 1 ≤ C) (hh : 0 < h) (hρ : 0 < ρ) (hρb : ρ ≤ b)
    {ℓ m k : ℕ} (hk : 0 < k) (low : ρ ≤ 2 * C * h * ℓ) (ub : h * m ≤ C * b) (a : k * ℓ ≤ 3 * m) :
    1 + Real.log k ≤ (1 + Real.log (6 * C ^ 2)) * (1 + Real.log (b / ρ)) := by
  have hC0 : 0 < C := by linarith
  have a' : (k : ℝ) * ℓ ≤ 3 * m := by exact_mod_cast a
  have h1 : (k : ℝ) * ρ ≤ 6 * C ^ 2 * b := by
    have x := mul_le_mul_of_nonneg_left low (Nat.cast_nonneg (α := ℝ) k)
    have y := mul_le_mul_of_nonneg_left a' (show 0 ≤ 2 * C * h by positivity)
    have z := mul_le_mul_of_nonneg_left ub (show 0 ≤ 6 * C by positivity)
    nlinarith
  have h2 : (k : ℝ) ≤ 6 * C ^ 2 * (b / ρ) := by
    rw [← mul_div_assoc, le_div_iff₀ hρ]
    exact h1
  have hs : 1 ≤ b / ρ := by rw [le_div_iff₀ hρ]; linarith
  have k0 : (0 : ℝ) < k := by exact_mod_cast hk
  have h6 : (1 : ℝ) ≤ 6 * C ^ 2 := by nlinarith
  have h3 := Real.log_le_log k0 h2
  rw [Real.log_mul (by positivity) (by positivity)] at h3
  have l1 := Real.log_nonneg h6
  have l2 := Real.log_nonneg hs
  nlinarith [mul_nonneg l1 l2]

/-! ### The two inequalities on indices -/

/-- The sampling inequality of §49.2 [sub:readings-2] for real functions of the indices of a cell:
the reading has weights `w` on the subrectangle with corner `(p₁, p₂)`. -/
private lemma patch_cell {C : ℝ} (hC : 1 ≤ C) : ∃ K : ℝ, 0 < K ∧ ∀ (h ρ b : ℝ)
    (m₁ m₂ p₁ p₂ q₁ q₂ : ℕ) (g w : ℕ → ℕ → ℝ), 0 < h → h ≤ ρ → ρ ≤ b →
    p₁ + q₁ ≤ m₁ → p₂ + q₂ ≤ m₂ → 1 ≤ q₁ → 1 ≤ q₂ →
    b / C ≤ h * m₁ → h * m₁ ≤ C * b → b / C ≤ h * m₂ → h * m₂ ≤ C * b →
    ρ / C ≤ h * q₁ → h * q₁ ≤ C * ρ → ρ / C ≤ h * q₂ → h * q₂ ≤ C * ρ →
    h ^ 2 * ∑ s ∈ Finset.range q₁, ∑ t ∈ Finset.range q₂, w s t ^ 2 ≤ (C / ρ) ^ 2 →
    |h ^ 2 * (∑ s ∈ Finset.range q₁, ∑ t ∈ Finset.range q₂, w s t) - 1| ≤ 1 / 2 →
    h ^ 2 * ∑ s ∈ Finset.range m₁, ∑ t ∈ Finset.range m₂, g s t ^ 2 ≤
      K * b ^ 2 * ((1 + Real.log (b / ρ)) * patch_energy g m₁ m₂ +
        (h ^ 2 * ∑ s ∈ Finset.range q₁, ∑ t ∈ Finset.range q₂,
          w s t * g (p₁ + s) (p₂ + t)) ^ 2) := by
  obtain ⟨K₁, hK₁, Hc⟩ := patch_coarse ⌈3 * C ^ 2⌉₊
  have hC0 : 0 < C := by linarith
  set cL := 1 + Real.log (6 * C ^ 2) with hcL
  have cL0 : 0 < cL := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ 6 * C ^ 2 by nlinarith)
    linarith
  set A := 16 + 64 * K₁ * cL + 16 * (32 * C ^ 4 + 16 * (1 + 2 * C ^ 2) ^ 2) with hA
  have A0 : 0 < A := by positivity
  refine ⟨C ^ 2 * (A + 256), by positivity, ?_⟩
  intro h ρ b m₁ m₂ p₁ p₂ q₁ q₂ g w hh hhρ hρb pq1 pq2 hq1 hq2 lm1 um1 lm2 um2 lq1 uq1 lq2 uq2
    hw hI
  have hρ : 0 < ρ := hh.trans_le hhρ
  have hb : 0 < b := hρ.trans_le hρb
  obtain ⟨ℓ, hℓ, hℓq, -, hρℓ⟩ := patch_scale hC hh hhρ
  have l1 := hℓq q₁ hq1 lq1
  have l2 := hℓq q₂ hq2 lq2
  have small : ∀ q : ℕ, h * q ≤ C * ρ → (q : ℝ) ≤ 2 * C ^ 2 * ℓ := by
    intro q hq
    have := mul_le_mul_of_nonneg_left hρℓ hC0.le
    refine le_of_mul_le_mul_left ?_ hh
    linarith [show C * (2 * C * h * ℓ) = h * (2 * C ^ 2 * ℓ) by ring]
  have kk : ∀ m : ℕ, ℓ ≤ m → m ≤ ((m - 1) / ℓ + 1) * ℓ ∧ ((m - 1) / ℓ + 1) * ℓ ≤ 2 * m := by
    intro m hm
    have a := Nat.div_add_mod (m - 1) ℓ
    have b := Nat.mod_lt (m - 1) hℓ
    have c : ((m - 1) / ℓ + 1) * ℓ = ℓ * ((m - 1) / ℓ) + ℓ := by ring
    omega
  obtain ⟨k₁, hk₁⟩ : ∃ k, k = (m₁ - 1) / ℓ + 1 := ⟨_, rfl⟩
  obtain ⟨k₂, hk₂⟩ : ∃ k, k = (m₂ - 1) / ℓ + 1 := ⟨_, rfl⟩
  have c1 : m₁ ≤ k₁ * ℓ ∧ k₁ * ℓ ≤ 2 * m₁ := by rw [hk₁]; exact kk m₁ (by omega)
  have c2 : m₂ ≤ k₂ * ℓ ∧ k₂ * ℓ ≤ 2 * m₂ := by rw [hk₂]; exact kk m₂ (by omega)
  set F : ℕ → ℕ → ℝ := fun s t => g (min s (2 * m₁ - 1 - s)) (min t (2 * m₂ - 1 - t)) with hF
  have Fg : ∀ s < m₁, ∀ t < m₂, F s t = g s t := by
    intro s hs t ht
    have a : min s (2 * m₁ - 1 - s) = s := by omega
    have b : min t (2 * m₂ - 1 - t) = t := by omega
    simp only [hF, a, b]
  have hE : patch_energy F (k₁ * ℓ) (k₂ * ℓ) ≤ 4 * patch_energy g m₁ m₂ :=
    (patch_mono F c1.2 c2.2).trans (patch_reflect₂ g m₁ m₂)
  have hI₀ : p₁ / ℓ < k₁ := by
    rw [hk₁]
    exact Nat.lt_succ_of_le (Nat.div_le_div_right (by omega))
  have hJ₀ : p₂ / ℓ < k₂ := by
    rw [hk₂]
    exact Nat.lt_succ_of_le (Nat.div_le_div_right (by omega))
  have co := Hc F k₁ k₂ ℓ (p₁ / ℓ) (p₂ / ℓ) hℓ
    (patch_ratio hC hh hℓ um1 lm2 (c1.2.trans (by omega)) c2.1)
    (patch_ratio hC hh hℓ um2 lm1 (c2.2.trans (by omega)) c1.1) hI₀ hJ₀
  have ms := patch_mass F k₁ k₂ hℓ
  set μ : ℕ → ℕ → ℝ := fun I J => patch_mean (fun s t => F (I * ℓ + s) (J * ℓ + t)) ℓ ℓ with hμ
  change _ ≤ _ + _ * ∑ I ∈ Finset.range k₁, ∑ J ∈ Finset.range k₂, μ I J ^ 2 at ms
  change ∑ I ∈ Finset.range k₁, ∑ J ∈ Finset.range k₂, (μ I J - μ (p₁ / ℓ) (p₂ / ℓ)) ^ 2 ≤ _ at co
  set μ₀ := μ (p₁ / ℓ) (p₂ / ℓ) with hμ₀
  have summ : ∑ I ∈ Finset.range k₁, ∑ J ∈ Finset.range k₂, μ I J ^ 2 ≤
      2 * (∑ I ∈ Finset.range k₁, ∑ J ∈ Finset.range k₂, (μ I J - μ₀) ^ 2) +
        2 * (k₁ * k₂) * μ₀ ^ 2 := by
    have c : ∑ _I ∈ Finset.range k₁, ∑ _J ∈ Finset.range k₂, 2 * μ₀ ^ 2 =
        2 * (k₁ * k₂) * μ₀ ^ 2 := by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      ring
    rw [← c, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun I _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun J _ => ?_
    linarith only [sq_nonneg (μ I J - 2 * μ₀),
      show μ I J ^ 2 = 2 * (μ I J - μ₀) ^ 2 + 2 * μ₀ ^ 2 - (μ I J - 2 * μ₀) ^ 2 by ring]
  have hL : 1 + Real.log (max k₁ k₂ : ℕ) ≤ cL * (1 + Real.log (b / ρ)) := by
    have k1 : 0 < k₁ := by rw [hk₁]; exact Nat.succ_pos _
    have k2 : 0 < k₂ := by rw [hk₂]; exact Nat.succ_pos _
    rcases le_total k₁ k₂ with c | c
    · rw [max_eq_right c]
      exact patch_log hC hh hρ hρb k2 hρℓ um2 (c2.2.trans (by omega))
    · rw [max_eq_left c]
      exact patch_log hC hh hρ hρb k1 hρℓ um1 (c1.2.trans (by omega))
  have block : μ₀ = patch_mean (fun s t => g (p₁ / ℓ * ℓ + s) (p₂ / ℓ * ℓ + t)) ℓ ℓ := by
    have a : p₁ / ℓ * ℓ ≤ p₁ := Nat.div_mul_le_self _ _
    have b : p₂ / ℓ * ℓ ≤ p₂ := Nat.div_mul_le_self _ _
    simp only [hμ₀, hμ, patch_mean]
    refine congrArg (· / _) (Finset.sum_congr rfl fun s hs => Finset.sum_congr rfl fun t ht => ?_)
    rw [Finset.mem_range] at hs ht
    exact Fg _ (by omega) _ (by omega)
  have cmp := patch_compare g hℓ l1 l2 pq1 pq2 (T := 2 * C ^ 2) (small q₁ uq1) (small q₂ uq2)
  rw [← block] at cmp
  set ν := patch_mean (fun s t => g (p₁ + s) (p₂ + t)) q₁ q₂ with hν
  set E := patch_energy g m₁ m₂ with hEdef
  have E0 : 0 ≤ E := patch_energy_nonneg _ _ _
  set P := h ^ 2 * ∑ s ∈ Finset.range q₁, ∑ t ∈ Finset.range q₂,
    w s t * g (p₁ + s) (p₂ + t) with hP
  -- the mean over the support of the reading against the reading
  have hν' : ν ^ 2 ≤ 8 * P ^ 2 + 16 * C ^ 4 * E := by
    have side : ∀ q : ℕ, h * q ≤ C * ρ → (q : ℝ) ≤ C * ρ / h := by
      intro q hq
      rw [le_div_iff₀ hh, mul_comm]
      exact hq
    have po := patch_poincare (fun s t => g (p₁ + s) (p₂ + t)) (n₁ := q₁) (n₂ := q₂) (by omega)
      (by omega) (r := C * ρ / h) (side q₁ uq1) (side q₂ uq2)
    rw [← hν] at po
    have po' : ∑ s ∈ Finset.range q₁, ∑ t ∈ Finset.range q₂, (g (p₁ + s) (p₂ + t) - ν) ^ 2 ≤
        2 * (C * ρ / h) ^ 2 * E :=
      po.trans (mul_le_mul_of_nonneg_left (patch_sub g pq1 pq2) (by positivity))
    set I := h ^ 2 * ∑ s ∈ Finset.range q₁, ∑ t ∈ Finset.range q₂, w s t with hIdef
    set D := h ^ 2 * ∑ s ∈ Finset.range q₁, ∑ t ∈ Finset.range q₂,
      w s t * (g (p₁ + s) (p₂ + t) - ν) with hD
    have eP : P = D + I * ν := by
      simp only [hP, hD, hIdef, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
      ring
    have cs : (∑ s ∈ Finset.range q₁, ∑ t ∈ Finset.range q₂,
        w s t * (g (p₁ + s) (p₂ + t) - ν)) ^ 2 ≤
        (∑ s ∈ Finset.range q₁, ∑ t ∈ Finset.range q₂, w s t ^ 2) *
          ∑ s ∈ Finset.range q₁, ∑ t ∈ Finset.range q₂, (g (p₁ + s) (p₂ + t) - ν) ^ 2 := by
      have := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range q₁ ×ˢ Finset.range q₂)
        (fun x => w x.1 x.2) (fun x => g (p₁ + x.1) (p₂ + x.2) - ν)
      simpa only [Finset.sum_product] using this
    have D2 : D ^ 2 ≤ 2 * C ^ 4 * E := by
      have x : D ^ 2 ≤ h ^ 2 * (h ^ 2 * ∑ s ∈ Finset.range q₁, ∑ t ∈ Finset.range q₂, w s t ^ 2) *
          ∑ s ∈ Finset.range q₁, ∑ t ∈ Finset.range q₂, (g (p₁ + s) (p₂ + t) - ν) ^ 2 := by
        have := mul_le_mul_of_nonneg_left cs (show 0 ≤ (h ^ 2) ^ 2 by positivity)
        rw [hD, mul_pow]
        refine this.trans_eq ?_
        ring
      refine x.trans ?_
      refine (mul_le_mul (mul_le_mul_of_nonneg_left hw (sq_nonneg h)) po'
        (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
        (by positivity)).trans_eq ?_
      field_simp
    have I2 : 1 / 2 ≤ I := by
      have := (abs_le.1 hI).1
      linarith
    clear_value I D ν E P
    have y : ν ^ 2 ≤ 4 * (I * ν) ^ 2 := by
      have h4 : 1 ≤ 4 * I ^ 2 := by
        have := mul_le_mul I2 I2 (by norm_num) (le_trans (by norm_num) I2)
        linarith only [this, sq I]
      have := mul_le_mul_of_nonneg_right h4 (sq_nonneg ν)
      rwa [one_mul, mul_assoc, ← mul_pow] at this
    have z : I * ν = P - D := by rw [eP]; ring
    rw [z] at y
    have w' : (P - D) ^ 2 ≤ 2 * P ^ 2 + 2 * D ^ 2 := by
      linarith only [sq_nonneg (P + D),
        show (P - D) ^ 2 = 2 * P ^ 2 + 2 * D ^ 2 - (P + D) ^ 2 by ring]
    linarith only [y, w', D2]
  clear_value μ₀ μ ν E P F
  have hμ2 : μ₀ ^ 2 ≤ 16 * P ^ 2 + 32 * C ^ 4 * E + 16 * (1 + 2 * C ^ 2) ^ 2 * E := by
    have w' : μ₀ ^ 2 ≤ 2 * ν ^ 2 + 2 * (μ₀ - ν) ^ 2 := by
      linarith only [sq_nonneg (μ₀ - ν - ν),
        show μ₀ ^ 2 = 2 * ν ^ 2 + 2 * (μ₀ - ν) ^ 2 - (μ₀ - ν - ν) ^ 2 by ring]
    linarith only [w', hν', cmp]
  have hm1 : (ℓ : ℝ) ≤ m₁ := by exact_mod_cast (show ℓ ≤ m₁ by omega)
  have hm2 : (ℓ : ℝ) ≤ m₂ := by exact_mod_cast (show ℓ ≤ m₂ by omega)
  have S1 : ∑ s ∈ Finset.range m₁, ∑ t ∈ Finset.range m₂, g s t ^ 2 ≤
      ∑ s ∈ Finset.range (k₁ * ℓ), ∑ t ∈ Finset.range (k₂ * ℓ), F s t ^ 2 := by
    have a : ∑ s ∈ Finset.range m₁, ∑ t ∈ Finset.range m₂, g s t ^ 2 =
        ∑ s ∈ Finset.range m₁, ∑ t ∈ Finset.range m₂, F s t ^ 2 :=
      Finset.sum_congr rfl fun s hs => Finset.sum_congr rfl fun t ht => by
        rw [Fg s (Finset.mem_range.1 hs) t (Finset.mem_range.1 ht)]
    rw [a]
    refine le_trans (Finset.sum_le_sum fun s _ => ?_)
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 c1.1)
        fun _ _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 c2.1)
      fun _ _ _ => sq_nonneg _
  have EF0 := patch_energy_nonneg F (k₁ * ℓ) (k₂ * ℓ)
  have L0 : 0 ≤ Real.log (max k₁ k₂ : ℕ) := Real.log_natCast_nonneg _
  have s1 : 1 ≤ 1 + Real.log (b / ρ) := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ b / ρ by rw [le_div_iff₀ hρ]; linarith)
    linarith
  set sL := 1 + Real.log (b / ρ) with hsL
  have kl : (ℓ : ℝ) ^ 2 * (k₁ * k₂) ≤ 4 * (m₁ * m₂) := by
    have a : (k₁ : ℝ) * ℓ ≤ 2 * m₁ := by exact_mod_cast c1.2
    have b : (k₂ : ℝ) * ℓ ≤ 2 * m₂ := by exact_mod_cast c2.2
    have := mul_le_mul a b (by positivity) (by positivity)
    exact le_trans (le_of_eq (by ring)) (this.trans_eq (by ring))
  have l2m : (ℓ : ℝ) ^ 2 ≤ m₁ * m₂ := by
    rw [sq]
    exact mul_le_mul hm1 hm2 (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have T1 : (ℓ : ℝ) ^ 2 * patch_energy F (k₁ * ℓ) (k₂ * ℓ) ≤ (m₁ * m₂) * (4 * E) :=
    mul_le_mul l2m hE EF0 (by positivity)
  have T2 : (ℓ : ℝ) ^ 2 * (∑ I ∈ Finset.range k₁, ∑ J ∈ Finset.range k₂, (μ I J - μ₀) ^ 2) ≤
      (4 * (m₁ * m₂)) * (K₁ * (cL * sL) * (4 * E)) := by
    refine (mul_le_mul_of_nonneg_left co (sq_nonneg _)).trans ?_
    have e : (ℓ : ℝ) ^ 2 * (K₁ * (k₁ * k₂) * (1 + Real.log (max k₁ k₂ : ℕ)) *
        patch_energy F (k₁ * ℓ) (k₂ * ℓ)) =
        ((ℓ : ℝ) ^ 2 * (k₁ * k₂)) * (K₁ * (1 + Real.log (max k₁ k₂ : ℕ)) *
          patch_energy F (k₁ * ℓ) (k₂ * ℓ)) := by ring
    rw [e]
    refine mul_le_mul kl ?_ (by positivity) (by positivity)
    exact mul_le_mul (mul_le_mul_of_nonneg_left hL hK₁.le) hE EF0 (by positivity)
  have T3 : (ℓ : ℝ) ^ 2 * (k₁ * k₂) * μ₀ ^ 2 ≤ (4 * (m₁ * m₂)) *
      (16 * P ^ 2 + 32 * C ^ 4 * E + 16 * (1 + 2 * C ^ 2) ^ 2 * E) :=
    mul_le_mul kl hμ2 (sq_nonneg _) (by positivity)
  have total : ∑ s ∈ Finset.range m₁, ∑ t ∈ Finset.range m₂, g s t ^ 2 ≤
      (m₁ * m₂) * ((A + 256) * (sL * E + P ^ 2)) := by
    have x : ∑ s ∈ Finset.range m₁, ∑ t ∈ Finset.range m₂, g s t ^ 2 ≤
        (m₁ * m₂) * (16 * E + 64 * K₁ * cL * (sL * E) +
          16 * (16 * P ^ 2 + 32 * C ^ 4 * E + 16 * (1 + 2 * C ^ 2) ^ 2 * E)) := by
      have y := mul_le_mul_of_nonneg_left summ (show (0 : ℝ) ≤ 2 * ℓ ^ 2 by positivity)
      linarith [S1.trans ms]
    refine x.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have e1 : E ≤ sL * E := le_mul_of_one_le_left E0 s1
    have e2 := mul_le_mul_of_nonneg_left e1
      (show 0 ≤ 16 + 16 * (32 * C ^ 4 + 16 * (1 + 2 * C ^ 2) ^ 2) by positivity)
    have e3 : 0 ≤ A * P ^ 2 := by positivity
    have e4 : 0 ≤ 256 * (sL * E) := mul_nonneg (by norm_num) (mul_nonneg (by linarith) E0)
    have x1 : (A + 256) * (sL * E + P ^ 2) =
        A * (sL * E) + A * P ^ 2 + 256 * (sL * E) + 256 * P ^ 2 := by ring
    have x2 : A * (sL * E) = (16 + 16 * (32 * C ^ 4 + 16 * (1 + 2 * C ^ 2) ^ 2)) * (sL * E) +
        64 * K₁ * cL * (sL * E) := by
      rw [hA]
      ring
    linarith only [e2, e3, e4, x1, x2]
  have area : h ^ 2 * (m₁ * m₂) ≤ C ^ 2 * b ^ 2 := by
    have := mul_le_mul um1 um2 (by positivity) (by positivity)
    exact le_trans (le_of_eq (by ring)) (this.trans_eq (by ring))
  have Z : 0 ≤ (A + 256) * (sL * E + P ^ 2) :=
    mul_nonneg (by linarith) (add_nonneg (mul_nonneg (by linarith) E0) (sq_nonneg _))
  refine (mul_le_mul_of_nonneg_left total (sq_nonneg h)).trans ?_
  rw [← mul_assoc]
  refine (mul_le_mul_of_nonneg_right area Z).trans_eq ?_
  ring

/-- The dual bound of §49.2 [sub:readings-2] for real functions of the indices of a rectangle of
twice the sides of a cell, zero outside the cell. -/
private lemma patch_dual {C : ℝ} (hC : 1 ≤ C) : ∃ K : ℝ, 0 < K ∧ ∀ (h ρ b : ℝ)
    (m₁ m₂ p₁ p₂ q₁ q₂ : ℕ) (g w : ℕ → ℕ → ℝ), 0 < h → h ≤ ρ → ρ ≤ b →
    p₁ + q₁ ≤ m₁ → p₂ + q₂ ≤ m₂ → 1 ≤ q₁ → 1 ≤ q₂ →
    b / C ≤ h * m₁ → h * m₁ ≤ C * b → b / C ≤ h * m₂ → h * m₂ ≤ C * b →
    ρ / C ≤ h * q₁ → h * q₁ ≤ C * ρ → ρ / C ≤ h * q₂ → h * q₂ ≤ C * ρ →
    (∀ s t, s < 2 * m₁ → t < 2 * m₂ → m₁ ≤ s ∨ m₂ ≤ t → g s t = 0) →
    h ^ 2 * ∑ s ∈ Finset.range q₁, ∑ t ∈ Finset.range q₂, w s t ^ 2 ≤ (C / ρ) ^ 2 →
    (h ^ 2 * ∑ s ∈ Finset.range q₁, ∑ t ∈ Finset.range q₂, w s t * g (p₁ + s) (p₂ + t)) ^ 2 ≤
      K * (1 + Real.log (b / ρ)) * patch_energy g (2 * m₁) (2 * m₂) := by
  obtain ⟨K₁, hK₁, Hc⟩ := patch_coarse ⌈3 * C ^ 2⌉₊
  have hC0 : 0 < C := by linarith
  set cL := 1 + Real.log (6 * C ^ 2) with hcL
  have cL0 : 0 < cL := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ 6 * C ^ 2 by nlinarith)
    linarith
  refine ⟨C ^ 4 * (4 + 64 * K₁ * cL + 32 * (1 + 2 * C ^ 2) ^ 2), by positivity, ?_⟩
  intro h ρ b m₁ m₂ p₁ p₂ q₁ q₂ g w hh hhρ hρb pq1 pq2 hq1 hq2 lm1 um1 lm2 um2 lq1 uq1 lq2 uq2
    hz hw
  have hρ : 0 < ρ := hh.trans_le hhρ
  obtain ⟨ℓ, hℓ, hℓq, -, hρℓ⟩ := patch_scale hC hh hhρ
  have l1 := hℓq q₁ hq1 lq1
  have l2 := hℓq q₂ hq2 lq2
  have small : ∀ q : ℕ, h * q ≤ C * ρ → (q : ℝ) ≤ 2 * C ^ 2 * ℓ := by
    intro q hq
    have := mul_le_mul_of_nonneg_left hρℓ hC0.le
    refine le_of_mul_le_mul_left ?_ hh
    linarith [show C * (2 * C * h * ℓ) = h * (2 * C ^ 2 * ℓ) by ring]
  have kk : ∀ m : ℕ, 0 < m → ℓ ≤ m → 2 * m ≤ ((2 * m - 1) / ℓ + 1) * ℓ ∧
      ((2 * m - 1) / ℓ + 1) * ℓ ≤ 3 * m ∧
      (2 * m - 1) / ℓ + 1 ≤ 4 * ((2 * m - 1) / ℓ + 1 - ((m - 1) / ℓ + 1)) ∧
      m ≤ ((m - 1) / ℓ + 1) * ℓ := by
    intro m hm0 hm
    have a := Nat.div_add_mod (2 * m - 1) ℓ
    have b := Nat.mod_lt (2 * m - 1) hℓ
    have c : ((2 * m - 1) / ℓ + 1) * ℓ = ℓ * ((2 * m - 1) / ℓ) + ℓ := by ring
    have a' := Nat.div_add_mod (m - 1) ℓ
    have b' := Nat.mod_lt (m - 1) hℓ
    have c' : ((m - 1) / ℓ + 1) * ℓ = ℓ * ((m - 1) / ℓ) + ℓ := by ring
    refine ⟨by omega, by omega, ?_, by omega⟩
    set u := (m - 1) / ℓ with hu
    have v1 : 2 * u ≤ (2 * m - 1) / ℓ := by
      rw [Nat.le_div_iff_mul_le hℓ]
      have e : 2 * u * ℓ = 2 * (ℓ * u) := by ring
      omega
    have v2 : u + 1 ≤ (2 * m - 1) / ℓ := by
      rw [Nat.le_div_iff_mul_le hℓ]
      have e : (u + 1) * ℓ = ℓ * u + ℓ := by ring
      omega
    have v3 : (2 * m - 1) / ℓ < 2 * u + 2 := by
      rw [Nat.div_lt_iff_lt_mul hℓ]
      have e : (2 * u + 2) * ℓ = 2 * (ℓ * u) + 2 * ℓ := by ring
      omega
    omega
  obtain ⟨k₁, hk₁⟩ : ∃ k, k = (2 * m₁ - 1) / ℓ + 1 := ⟨_, rfl⟩
  obtain ⟨k₂, hk₂⟩ : ∃ k, k = (2 * m₂ - 1) / ℓ + 1 := ⟨_, rfl⟩
  obtain ⟨z, hz₁⟩ : ∃ z, z = (m₁ - 1) / ℓ + 1 := ⟨_, rfl⟩
  have c1 : 2 * m₁ ≤ k₁ * ℓ ∧ k₁ * ℓ ≤ 3 * m₁ ∧ k₁ ≤ 4 * (k₁ - z) ∧ m₁ ≤ z * ℓ := by
    rw [hk₁, hz₁]; exact kk m₁ (by omega) (by omega)
  have c2 : 2 * m₂ ≤ k₂ * ℓ ∧ k₂ * ℓ ≤ 3 * m₂ := by
    rw [hk₂]; exact ⟨(kk m₂ (by omega) (by omega)).1, (kk m₂ (by omega) (by omega)).2.1⟩
  set F : ℕ → ℕ → ℝ := fun s t =>
    g (min s (2 * (2 * m₁) - 1 - s)) (min t (2 * (2 * m₂) - 1 - t)) with hF
  have Fg : ∀ s < m₁, ∀ t < m₂, F s t = g s t := by
    intro s hs t ht
    have a : min s (2 * (2 * m₁) - 1 - s) = s := by omega
    have b : min t (2 * (2 * m₂) - 1 - t) = t := by omega
    simp only [hF, a, b]
  have hE : patch_energy F (k₁ * ℓ) (k₂ * ℓ) ≤ 4 * patch_energy g (2 * m₁) (2 * m₂) :=
    (patch_mono F (c1.2.1.trans (by omega)) (c2.2.trans (by omega))).trans
      (patch_reflect₂ g (2 * m₁) (2 * m₂))
  have hI₀ : p₁ / ℓ < k₁ := by
    rw [hk₁]
    exact Nat.lt_succ_of_le (Nat.div_le_div_right (by omega))
  have hJ₀ : p₂ / ℓ < k₂ := by
    rw [hk₂]
    exact Nat.lt_succ_of_le (Nat.div_le_div_right (by omega))
  have co := Hc F k₁ k₂ ℓ (p₁ / ℓ) (p₂ / ℓ) hℓ
    (patch_ratio hC hh hℓ um1 lm2 c1.2.1 (by omega))
    (patch_ratio hC hh hℓ um2 lm1 c2.2 (by omega)) hI₀ hJ₀
  set μ : ℕ → ℕ → ℝ := fun I J => patch_mean (fun s t => F (I * ℓ + s) (J * ℓ + t)) ℓ ℓ with hμ
  change ∑ I ∈ Finset.range k₁, ∑ J ∈ Finset.range k₂, (μ I J - μ (p₁ / ℓ) (p₂ / ℓ)) ^ 2 ≤ _ at co
  set μ₀ := μ (p₁ / ℓ) (p₂ / ℓ) with hμ₀
  have zero : ∀ I ∈ Finset.Ico z k₁, ∀ J < k₂, μ I J = 0 := by
    intro I hI J hJ
    rw [Finset.mem_Ico] at hI
    have le : ∀ {I k : ℕ}, I < k → I * ℓ + ℓ ≤ k * ℓ := fun h => by
      rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ h
    have a := le hI.2
    have b := le hJ
    have c : z * ℓ ≤ I * ℓ := Nat.mul_le_mul_right _ hI.1
    have e : ∀ s ∈ Finset.range ℓ, ∀ t ∈ Finset.range ℓ, F (I * ℓ + s) (J * ℓ + t) = 0 := by
      intro s hs t ht
      rw [Finset.mem_range] at hs ht
      simp only [hF]
      exact hz _ _ (by omega) (by omega) (Or.inl (by omega))
    simp only [hμ, patch_mean]
    rw [Finset.sum_eq_zero fun s hs => Finset.sum_eq_zero fun t ht => e s hs t ht, zero_div]
  have hL : 1 + Real.log (max k₁ k₂ : ℕ) ≤ cL * (1 + Real.log (b / ρ)) := by
    have k1 : 0 < k₁ := by rw [hk₁]; exact Nat.succ_pos _
    have k2 : 0 < k₂ := by rw [hk₂]; exact Nat.succ_pos _
    rcases le_total k₁ k₂ with c | c
    · rw [max_eq_right c]
      exact patch_log hC hh hρ hρb k2 hρℓ um2 c2.2
    · rw [max_eq_left c]
      exact patch_log hC hh hρ hρb k1 hρℓ um1 c1.2.1
  have block : μ₀ = patch_mean (fun s t => g (p₁ / ℓ * ℓ + s) (p₂ / ℓ * ℓ + t)) ℓ ℓ := by
    have a : p₁ / ℓ * ℓ ≤ p₁ := Nat.div_mul_le_self _ _
    have b : p₂ / ℓ * ℓ ≤ p₂ := Nat.div_mul_le_self _ _
    simp only [hμ₀, hμ, patch_mean]
    refine congrArg (· / _) (Finset.sum_congr rfl fun s hs => Finset.sum_congr rfl fun t ht => ?_)
    rw [Finset.mem_range] at hs ht
    exact Fg _ (by omega) _ (by omega)
  have cmp := patch_compare g hℓ l1 l2 pq1 pq2 (T := 2 * C ^ 2) (small q₁ uq1) (small q₂ uq2)
  rw [← block] at cmp
  set ν := patch_mean (fun s t => g (p₁ + s) (p₂ + t)) q₁ q₂ with hν
  set E := patch_energy g (2 * m₁) (2 * m₂) with hEdef
  have E0 : 0 ≤ E := patch_energy_nonneg _ _ _
  have E1 : patch_energy g m₁ m₂ ≤ E := patch_mono g (by omega) (by omega)
  have s1 : 1 ≤ 1 + Real.log (b / ρ) := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ b / ρ by rw [le_div_iff₀ hρ]; linarith)
    linarith
  set sL := 1 + Real.log (b / ρ) with hsL
  have EF0 := patch_energy_nonneg F (k₁ * ℓ) (k₂ * ℓ)
  have L0 : 0 ≤ Real.log (max k₁ k₂ : ℕ) := Real.log_natCast_nonneg _
  have k1 : (0 : ℝ) < k₁ := by exact_mod_cast (show 0 < k₁ by rw [hk₁]; exact Nat.succ_pos _)
  have k2 : (0 : ℝ) < k₂ := by exact_mod_cast (show 0 < k₂ by rw [hk₂]; exact Nat.succ_pos _)
  -- the zero blocks are a fixed fraction of all blocks
  have hμ2 : μ₀ ^ 2 ≤ 16 * K₁ * cL * (sL * E) := by
    have a : ((k₁ - z : ℕ) : ℝ) * k₂ * μ₀ ^ 2 ≤
        ∑ I ∈ Finset.range k₁, ∑ J ∈ Finset.range k₂, (μ I J - μ₀) ^ 2 := by
      have e : ∑ I ∈ Finset.Ico z k₁, ∑ J ∈ Finset.range k₂, (μ I J - μ₀) ^ 2 =
          ((k₁ - z : ℕ) : ℝ) * k₂ * μ₀ ^ 2 := by
        have : ∀ I ∈ Finset.Ico z k₁, ∑ J ∈ Finset.range k₂, (μ I J - μ₀) ^ 2 = k₂ * μ₀ ^ 2 := by
          intro I hI
          rw [Finset.sum_congr rfl fun J hJ => by
            rw [zero I hI J (Finset.mem_range.1 hJ), zero_sub, neg_sq],
            Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        rw [Finset.sum_congr rfl this, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_assoc]
      rw [← e]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun I hI => ?_)
        fun _ _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
      rw [Finset.mem_Ico] at hI
      exact Finset.mem_range.2 hI.2
    have b : (k₁ : ℝ) ≤ 4 * ((k₁ - z : ℕ) : ℝ) := by exact_mod_cast c1.2.2.1
    have c : (k₁ : ℝ) * k₂ * μ₀ ^ 2 ≤ 4 * (((k₁ - z : ℕ) : ℝ) * k₂ * μ₀ ^ 2) := by
      have := mul_le_mul_of_nonneg_right b (show 0 ≤ (k₂ : ℝ) * μ₀ ^ 2 by positivity)
      exact le_trans (le_of_eq (by ring)) (this.trans_eq (by ring))
    have d : K₁ * (k₁ * k₂) * (1 + Real.log (max k₁ k₂ : ℕ)) *
        patch_energy F (k₁ * ℓ) (k₂ * ℓ) ≤ K₁ * (k₁ * k₂) * (cL * sL) * (4 * E) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hL (by positivity)) hE EF0
        (mul_nonneg (by positivity) (mul_nonneg cL0.le (by linarith)))
    refine le_of_mul_le_mul_left ?_ (mul_pos k1 k2)
    have e : (k₁ : ℝ) * k₂ * (16 * K₁ * cL * (sL * E)) =
        4 * (K₁ * (k₁ * k₂) * (cL * sL) * (4 * E)) := by ring
    rw [e]
    linarith [a.trans (co.trans d)]
  clear_value μ₀ μ F cL sL
  have hν' : ν ^ 2 ≤ 32 * K₁ * cL * (sL * E) + 16 * (1 + 2 * C ^ 2) ^ 2 * E := by
    have x := mul_le_mul_of_nonneg_left E1 (show 0 ≤ 8 * (1 + 2 * C ^ 2) ^ 2 by positivity)
    have w' : ν ^ 2 ≤ 2 * μ₀ ^ 2 + 2 * (μ₀ - ν) ^ 2 := by
      linarith only [sq_nonneg (ν - μ₀ - μ₀),
        show ν ^ 2 = 2 * μ₀ ^ 2 + 2 * (μ₀ - ν) ^ 2 - (ν - μ₀ - μ₀) ^ 2 by ring]
    linarith only [w', hμ2, cmp, x]
  have side : ∀ q : ℕ, h * q ≤ C * ρ → (q : ℝ) ≤ C * ρ / h := by
    intro q hq
    rw [le_div_iff₀ hh, mul_comm]
    exact hq
  have po := patch_poincare (fun s t => g (p₁ + s) (p₂ + t)) (n₁ := q₁) (n₂ := q₂) (by omega)
    (by omega) (r := C * ρ / h) (side q₁ uq1) (side q₂ uq2)
  rw [← hν] at po
  have po' : ∑ s ∈ Finset.range q₁, ∑ t ∈ Finset.range q₂, (g (p₁ + s) (p₂ + t) - ν) ^ 2 ≤
      2 * (C * ρ / h) ^ 2 * E :=
    po.trans (mul_le_mul_of_nonneg_left
      ((patch_sub g pq1 pq2).trans E1) (by positivity))
  have mass : ∑ s ∈ Finset.range q₁, ∑ t ∈ Finset.range q₂, g (p₁ + s) (p₂ + t) ^ 2 ≤
      (C * ρ / h) ^ 2 * (4 * E + 2 * ν ^ 2) := by
    have a : ∑ s ∈ Finset.range q₁, ∑ t ∈ Finset.range q₂, g (p₁ + s) (p₂ + t) ^ 2 ≤
        2 * (∑ s ∈ Finset.range q₁, ∑ t ∈ Finset.range q₂, (g (p₁ + s) (p₂ + t) - ν) ^ 2) +
          2 * (q₁ * q₂) * ν ^ 2 := by
      have c : ∑ _s ∈ Finset.range q₁, ∑ _t ∈ Finset.range q₂, 2 * ν ^ 2 =
          2 * (q₁ * q₂) * ν ^ 2 := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        ring
      rw [← c, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun s _ => ?_
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun t _ => ?_
      linarith only [sq_nonneg (g (p₁ + s) (p₂ + t) - 2 * ν),
        show g (p₁ + s) (p₂ + t) ^ 2 = 2 * (g (p₁ + s) (p₂ + t) - ν) ^ 2 + 2 * ν ^ 2 -
          (g (p₁ + s) (p₂ + t) - 2 * ν) ^ 2 by ring]
    have b : (q₁ : ℝ) * q₂ ≤ (C * ρ / h) ^ 2 := by
      rw [sq]
      exact mul_le_mul (side q₁ uq1) (side q₂ uq2) (Nat.cast_nonneg _) (by positivity)
    have d := mul_le_mul_of_nonneg_right b (sq_nonneg ν)
    clear_value ν E
    linarith only [a, po', d, show (C * ρ / h) ^ 2 * (4 * E + 2 * ν ^ 2) =
      4 * (C * ρ / h) ^ 2 * E + 2 * ((C * ρ / h) ^ 2 * ν ^ 2) by ring]
  have cs : (∑ s ∈ Finset.range q₁, ∑ t ∈ Finset.range q₂, w s t * g (p₁ + s) (p₂ + t)) ^ 2 ≤
      (∑ s ∈ Finset.range q₁, ∑ t ∈ Finset.range q₂, w s t ^ 2) *
        ∑ s ∈ Finset.range q₁, ∑ t ∈ Finset.range q₂, g (p₁ + s) (p₂ + t) ^ 2 := by
    have := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range q₁ ×ˢ Finset.range q₂)
      (fun x => w x.1 x.2) (fun x => g (p₁ + x.1) (p₂ + x.2))
    simpa only [Finset.sum_product] using this
  have P1 : (h ^ 2 * ∑ s ∈ Finset.range q₁, ∑ t ∈ Finset.range q₂,
      w s t * g (p₁ + s) (p₂ + t)) ^ 2 ≤ C ^ 4 * (4 * E + 2 * ν ^ 2) := by
    have x : (h ^ 2 * ∑ s ∈ Finset.range q₁, ∑ t ∈ Finset.range q₂,
        w s t * g (p₁ + s) (p₂ + t)) ^ 2 ≤
        h ^ 2 * (h ^ 2 * ∑ s ∈ Finset.range q₁, ∑ t ∈ Finset.range q₂, w s t ^ 2) *
          ∑ s ∈ Finset.range q₁, ∑ t ∈ Finset.range q₂, g (p₁ + s) (p₂ + t) ^ 2 := by
      have := mul_le_mul_of_nonneg_left cs (show 0 ≤ (h ^ 2) ^ 2 by positivity)
      rw [mul_pow]
      refine this.trans_eq ?_
      ring
    refine x.trans ?_
    refine (mul_le_mul (mul_le_mul_of_nonneg_left hw (sq_nonneg h)) mass
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
      (by positivity)).trans_eq ?_
    field_simp
  refine P1.trans ?_
  have e1 : E ≤ sL * E := le_mul_of_one_le_left E0 s1
  have e2 := mul_le_mul_of_nonneg_left e1
    (show 0 ≤ 4 + 32 * (1 + 2 * C ^ 2) ^ 2 by positivity)
  have e3 : 4 * E + 2 * ν ^ 2 ≤ (4 + 64 * K₁ * cL + 32 * (1 + 2 * C ^ 2) ^ 2) * (sL * E) := by
    nlinarith
  refine (mul_le_mul_of_nonneg_left e3 (by positivity)).trans_eq ?_
  ring

/-! ### Rectangles of sites -/

/-- A cyclic interval inside another one is a subinterval after a choice of the first point. -/
private lemma patch_arc (a a' : ZMod N) {m m' : ℕ} (h1 : 1 ≤ m') (h' : m' ≤ N) (hm : m ≤ N)
    (hs : (Finset.range m').image (fun s : ℕ => a' + (s : ZMod N)) ⊆
      (Finset.range m).image fun s : ℕ => a + (s : ZMod N)) :
    ∃ c : ZMod N, ∃ p : ℕ, (Finset.range m).image (fun s : ℕ => c + (s : ZMod N)) =
      (Finset.range m).image (fun s : ℕ => a + (s : ZMod N)) ∧ p + m' ≤ m ∧ a' = c + p := by
  have inj : ∀ i j : ℕ, i < N → j < N → (i : ZMod N) = j → i = j := by
    intro i j hi hj e
    have := congrArg ZMod.val e
    rwa [ZMod.val_natCast_of_lt hi, ZMod.val_natCast_of_lt hj] at this
  rcases hm.eq_or_lt with e | hlt
  · have all : ∀ c : ZMod N, (Finset.range N).image (fun s : ℕ => c + (s : ZMod N)) =
        Finset.univ := by
      intro c
      refine Finset.eq_univ_of_card _ ?_
      rw [Finset.card_image_of_injOn, Finset.card_range, ZMod.card]
      intro i hi j hj hij
      rw [Finset.coe_range, Set.mem_Iio] at hi hj
      exact inj i j hi hj (add_left_cancel hij)
    refine ⟨a', 0, ?_, by omega, by rw [Nat.cast_zero, add_zero]⟩
    rw [e, all, all]
  · have mem : ∀ j < m', ∃ i < m, a + (i : ZMod N) = a' + (j : ZMod N) := by
      intro j hj
      have := hs (Finset.mem_image_of_mem _ (Finset.mem_range.2 hj))
      obtain ⟨i, hi, e⟩ := Finset.mem_image.1 this
      exact ⟨i, Finset.mem_range.1 hi, e⟩
    obtain ⟨p, hp, e⟩ := mem 0 h1
    rw [Nat.cast_zero, add_zero] at e
    refine ⟨a, p, rfl, ?_, e.symm⟩
    by_contra h0
    obtain ⟨i, hi, e'⟩ := mem (m - p) (by omega)
    rw [← e, add_assoc, ← Nat.cast_add, Nat.add_sub_cancel' hp.le] at e'
    have := inj i m (by omega) hlt (add_left_cancel e')
    omega

omit [NeZero N] in
private lemma patch_box_prod (a : Site N) (m₁ m₂ : ℕ) :
    latBox a m₁ m₂ = (Finset.range m₁).image (fun s : ℕ => a.1 + (s : ZMod N)) ×ˢ
      (Finset.range m₂).image fun t : ℕ => a.2 + (t : ZMod N) :=
  Finset.prodMap_image_product (fun s : ℕ => a.1 + (s : ZMod N))
    (fun t : ℕ => a.2 + (t : ZMod N)) (Finset.range m₁) (Finset.range m₂)

/-- A rectangle inside another one is a subrectangle after a choice of the corner. -/
private lemma patch_rotate (a a' : Site N) {m₁ m₂ q₁ q₂ : ℕ} (h1 : 1 ≤ q₁) (h2 : 1 ≤ q₂)
    (n1 : q₁ ≤ N) (n2 : q₂ ≤ N) (k1 : m₁ ≤ N) (k2 : m₂ ≤ N)
    (hs : latBox a' q₁ q₂ ⊆ latBox a m₁ m₂) :
    ∃ c : Site N, ∃ p₁ p₂ : ℕ, latBox c m₁ m₂ = latBox a m₁ m₂ ∧ p₁ + q₁ ≤ m₁ ∧
      p₂ + q₂ ≤ m₂ ∧ a'.1 = c.1 + p₁ ∧ a'.2 = c.2 + p₂ := by
  rw [patch_box_prod a', patch_box_prod a] at hs
  have z1 : a'.1 + ((0 : ℕ) : ZMod N) ∈
      (Finset.range q₁).image fun s : ℕ => a'.1 + (s : ZMod N) :=
    Finset.mem_image_of_mem _ (Finset.mem_range.2 h1)
  have z2 : a'.2 + ((0 : ℕ) : ZMod N) ∈
      (Finset.range q₂).image fun s : ℕ => a'.2 + (s : ZMod N) :=
    Finset.mem_image_of_mem _ (Finset.mem_range.2 h2)
  obtain ⟨c₁, p₁, e1, f1, g1⟩ := patch_arc a.1 a'.1 h1 n1 k1 fun x hx =>
    (Finset.mem_product.1 (hs (Finset.mk_mem_product hx z2))).1
  obtain ⟨c₂, p₂, e2, f2, g2⟩ := patch_arc a.2 a'.2 h2 n2 k2 fun x hx =>
    (Finset.mem_product.1 (hs (Finset.mk_mem_product z1 hx))).2
  refine ⟨(c₁, c₂), p₁, p₂, ?_, f1, f2, g1, g2⟩
  rw [patch_box_prod, patch_box_prod]
  exact congrArg₂ (· ×ˢ ·) e1 e2

omit [NeZero N] in
private lemma patch_norm_sq (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  ring

/-- The bonds of a rectangle are among the bonds of any set containing it. -/
private lemma patch_bond (a : Site N) {m₁ m₂ : ℕ} (h1 : m₁ ≤ N) (h2 : m₂ ≤ N) (S : Set (Site N))
    (hS : ∀ x ∈ latBox a m₁ m₂, x ∈ S) (v : Site N → ℂ) :
    patch_energy (fun s t => (v (a.1 + (s : ZMod N), a.2 + (t : ZMod N))).re) m₁ m₂ +
      patch_energy (fun s t => (v (a.1 + (s : ZMod N), a.2 + (t : ZMod N))).im) m₁ m₂ ≤
      bondOn S v := by
  classical
  have mem : ∀ s < m₁, ∀ t < m₂, (a.1 + (s : ZMod N), a.2 + (t : ZMod N)) ∈ S := by
    intro s hs t ht
    exact hS _ (Finset.mem_image.2 ⟨(s, t), Finset.mk_mem_product (Finset.mem_range.2 hs)
      (Finset.mem_range.2 ht), rfl⟩)
  unfold bondOn
  refine le_trans ?_ (Finset.sum_le_univ_sum_of_nonneg (s := latBox a m₁ m₂)
    fun x => add_nonneg (by split_ifs <;> positivity) (by split_ifs <;> positivity))
  rw [patch_box_sum a h1 h2]
  unfold patch_energy
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun s hs => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun t ht => ?_
  rw [Finset.mem_range] at hs ht
  have ex : (a.1 + (s : ZMod N), a.2 + (t : ZMod N)) + (1, 0) =
      (a.1 + ((s + 1 : ℕ) : ZMod N), a.2 + (t : ZMod N)) := by
    rw [Prod.mk_add_mk, add_zero, Nat.cast_add, Nat.cast_one, add_assoc]
  have ey : (a.1 + (s : ZMod N), a.2 + (t : ZMod N)) + (0, 1) =
      (a.1 + (s : ZMod N), a.2 + ((t + 1 : ℕ) : ZMod N)) := by
    rw [Prod.mk_add_mk, add_zero, Nat.cast_add, Nat.cast_one, add_assoc]
  unfold patch_site
  rw [ex, ey, add_add_add_comm]
  refine add_le_add ?_ ?_
  · by_cases c : s + 1 < m₁
    · rw [ite_eq_left c, ite_eq_left c, ite_eq_left ⟨mem s hs t ht, mem (s + 1) c t ht⟩,
        patch_norm_sq, Complex.sub_re, Complex.sub_im]
    · rw [ite_eq_right c, ite_eq_right c, add_zero]
      split_ifs <;> positivity
  · by_cases c : t + 1 < m₂
    · rw [ite_eq_left c, ite_eq_left c, ite_eq_left ⟨mem s hs t ht, mem s hs (t + 1) c⟩,
        patch_norm_sq, Complex.sub_re, Complex.sub_im]
    · rw [ite_eq_right c, ite_eq_right c, add_zero]
      split_ifs <;> positivity

private lemma patch_massOn (a : Site N) {m₁ m₂ : ℕ} (h1 : m₁ ≤ N) (h2 : m₂ ≤ N) (h : ℝ)
    (v : Site N → ℂ) :
    massOn h (latBox a m₁ m₂ : Set (Site N)) v =
      h ^ 2 * (∑ s ∈ Finset.range m₁, ∑ t ∈ Finset.range m₂,
        (v (a.1 + (s : ZMod N), a.2 + (t : ZMod N))).re ^ 2) +
      h ^ 2 * ∑ s ∈ Finset.range m₁, ∑ t ∈ Finset.range m₂,
        (v (a.1 + (s : ZMod N), a.2 + (t : ZMod N))).im ^ 2 := by
  classical
  unfold massOn
  refine (congrArg (h ^ 2 * ·) (?_ : _ = ∑ x ∈ latBox a m₁ m₂, ‖v x‖ ^ 2)).trans ?_
  · refine (Finset.sum_subset (Finset.subset_univ (latBox a m₁ m₂)) fun x _ hx => ?_).symm.trans ?_
    · exact ite_eq_right fun h' => hx (Finset.mem_coe.1 h')
    · exact Finset.sum_congr rfl fun x hx => ite_eq_left (Finset.mem_coe.2 hx)
  rw [patch_box_sum a h1 h2, ← mul_add, ← Finset.sum_add_distrib]
  refine congrArg _ (Finset.sum_congr rfl fun s _ => ?_)
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun t _ => patch_norm_sq _

/-- A sum against a function supported in a rectangle. -/
private lemma patch_reading_sum (a : Site N) {q₁ q₂ : ℕ} (h1 : q₁ ≤ N) (h2 : q₂ ≤ N)
    (e F : Site N → ℝ) (hz : ∀ x ∉ latBox a q₁ q₂, e x = 0) :
    ∑ x, e x * F x = ∑ s ∈ Finset.range q₁, ∑ t ∈ Finset.range q₂,
      e (a.1 + (s : ZMod N), a.2 + (t : ZMod N)) *
        F (a.1 + (s : ZMod N), a.2 + (t : ZMod N)) := by
  rw [← patch_box_sum a h1 h2 fun x => e x * F x]
  exact (Finset.sum_subset (Finset.subset_univ _) fun x _ hx => by rw [hz x hx, zero_mul]).symm

private lemma patch_pair (h : ℝ) (e : Site N → ℝ) (v : Site N → ℂ) :
    ‖pairC h e v‖ ^ 2 = (h ^ 2 * ∑ x, e x * (v x).re) ^ 2 +
      (h ^ 2 * ∑ x, e x * (v x).im) ^ 2 := by
  have a : (pairC h e v).re = h ^ 2 * ∑ x, e x * (v x).re := by
    rw [pairC, ← Complex.ofReal_pow, Complex.re_ofReal_mul, Complex.re_sum]
    simp only [Complex.re_ofReal_mul]
  have b : (pairC h e v).im = h ^ 2 * ∑ x, e x * (v x).im := by
    rw [pairC, ← Complex.ofReal_pow, Complex.im_ofReal_mul, Complex.im_sum]
    simp only [Complex.im_ofReal_mul]
  rw [patch_norm_sq, a, b]

/-! ### The sampling inequality and the dual bound -/

/-- The sampling inequality of §49.2 [sub:readings-2] in one cell of scale `b ≥ ρ`. -/
theorem cell_sampling : ∀ C : ℝ, 1 ≤ C → ∃ K : ℝ, 0 < K ∧ ∀ (N : ℕ) [NeZero N] (h ρ b : ℝ)
    (Q : Finset (Site N)) (e : Site N → ℝ), 0 < h → h ≤ ρ → ρ ≤ b → IsBox h b C Q →
    IsReading h ρ C (1 / 2) Q e → ∀ v : Site N → ℂ,
    massOn h (Q : Set (Site N)) v ≤ K * b ^ 2 *
      ((1 + Real.log (b / ρ)) * bondOn (Q : Set (Site N)) v + ‖pairC h e v‖ ^ 2) := by
  intro C hC
  obtain ⟨K, hK, H⟩ := patch_cell hC
  refine ⟨K, hK, fun N _ h ρ b Q e hh hhρ hρb hQ he v => ?_⟩
  obtain ⟨a, m₁, m₂, rfl, -, -, n1, n2, l1, u1, l2, u2⟩ := hQ
  obtain ⟨Q', hsub, ⟨a', q₁, q₂, rfl, h1, h2, o1, o2, c1, c2, c3, c4⟩, hz⟩ := he.supp
  obtain ⟨c, p₁, p₂, hc, s1, s2, e1, e2⟩ := patch_rotate a a' h1 h2 o1 o2 n1 n2 hsub
  rw [← hc]
  set w : ℕ → ℕ → ℝ := fun s t => e (a'.1 + (s : ZMod N), a'.2 + (t : ZMod N)) with hw
  have shift : ∀ s t : ℕ, (a'.1 + (s : ZMod N), a'.2 + (t : ZMod N)) =
      (c.1 + ((p₁ + s : ℕ) : ZMod N), c.2 + ((p₂ + t : ℕ) : ZMod N)) := by
    intro s t
    rw [e1, e2, Nat.cast_add, Nat.cast_add, add_assoc, add_assoc]
  have mass : h ^ 2 * ∑ s ∈ Finset.range q₁, ∑ t ∈ Finset.range q₂, w s t ^ 2 ≤ (C / ρ) ^ 2 := by
    have x := he.mass
    simp only [latMass, sq (e _)] at x
    rw [patch_reading_sum a' o1 o2 e e hz] at x
    simpa only [hw, sq (e _)] using x
  have total : |h ^ 2 * (∑ s ∈ Finset.range q₁, ∑ t ∈ Finset.range q₂, w s t) - 1| ≤ 1 / 2 := by
    have x := he.total
    unfold latPair at x
    rw [patch_reading_sum a' o1 o2 e (fun _ => 1) hz] at x
    simpa only [mul_one] using x
  have pr : ∀ F : Site N → ℝ, ∑ x, e x * F x = ∑ s ∈ Finset.range q₁, ∑ t ∈ Finset.range q₂,
      w s t * F (c.1 + ((p₁ + s : ℕ) : ZMod N), c.2 + ((p₂ + t : ℕ) : ZMod N)) := by
    intro F
    rw [patch_reading_sum a' o1 o2 e F hz]
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
    rw [← shift]
  have R := H h ρ b m₁ m₂ p₁ p₂ q₁ q₂
    (fun s t => (v (c.1 + (s : ZMod N), c.2 + (t : ZMod N))).re) w hh hhρ hρb s1 s2 h1 h2
    l1 u1 l2 u2 c1 c2 c3 c4 mass total
  have I := H h ρ b m₁ m₂ p₁ p₂ q₁ q₂
    (fun s t => (v (c.1 + (s : ZMod N), c.2 + (t : ZMod N))).im) w hh hhρ hρb s1 s2 h1 h2
    l1 u1 l2 u2 c1 c2 c3 c4 mass total
  rw [patch_massOn c n1 n2, patch_pair, pr fun x => (v x).re, pr fun x => (v x).im]
  have bond := patch_bond c n1 n2 (latBox c m₁ m₂ : Set (Site N))
    (fun _ hx => Finset.mem_coe.2 hx) v
  have hs : 0 ≤ 1 + Real.log (b / ρ) := by
    have hρ : 0 < ρ := hh.trans_le hhρ
    have := Real.log_nonneg (show (1 : ℝ) ≤ b / ρ by rw [le_div_iff₀ hρ]; linarith)
    linarith
  refine (add_le_add R I).trans ?_
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hK.le (sq_nonneg _))
  have := mul_le_mul_of_nonneg_left bond hs
  linarith

omit [Fintype κ] [DecidableEq κ] in
private lemma patch_region_mass (p : Patch N κ) (T : Finset κ)
    (hd : ∀ l m, l ≠ m → Disjoint (p.cell l) (p.cell m)) (h : ℝ) (v : Site N → ℂ) :
    massOn h (p.regionOf T) v = ∑ l ∈ T, massOn h (p.cell l : Set (Site N)) v := by
  classical
  unfold massOn
  rw [← Finset.mul_sum, Finset.sum_comm]
  refine congrArg _ (Finset.sum_congr rfl fun x _ => ?_)
  by_cases hx : x ∈ p.regionOf T
  · have hx' := hx
    obtain ⟨l, hl, hxl⟩ := hx'
    rw [ite_eq_left hx]
    refine Eq.symm ((Finset.sum_eq_single_of_mem l hl fun m _ hm => ?_).trans ?_)
    · exact ite_eq_right fun h' => Finset.disjoint_left.1 (hd l m hm.symm) hxl h'
    · exact ite_eq_left (Finset.mem_coe.2 hxl)
  · rw [ite_eq_right hx]
    exact (Finset.sum_eq_zero fun l hl => ite_eq_right fun h' => hx ⟨l, hl, h'⟩).symm

omit [NeZero N] in
open Classical in
private lemma patch_region_two {ι : Type*} (S : ι → Set (Site N)) (T : Finset ι)
    (hd : ∀ l m, l ≠ m → ∀ z ∈ S l, z ∉ S m) (R : Set (Site N)) (hR : ∀ l ∈ T, S l ⊆ R)
    (x y : Site N) {d : ℝ} (d0 : 0 ≤ d) :
    (∑ l ∈ T, if x ∈ S l ∧ y ∈ S l then d else 0) ≤ if x ∈ R ∧ y ∈ R then d else 0 := by
  by_cases hx : ∃ l ∈ T, x ∈ S l ∧ y ∈ S l
  · obtain ⟨l, hl, hxl, hyl⟩ := hx
    have both : x ∈ R ∧ y ∈ R := ⟨hR l hl hxl, hR l hl hyl⟩
    rw [ite_eq_left both]
    refine le_of_eq ((Finset.sum_eq_single_of_mem l hl fun m _ hm => ?_).trans ?_)
    · exact ite_eq_right fun h' => hd l m hm.symm x hxl h'.1
    · exact ite_eq_left ⟨hxl, hyl⟩
  · rw [Finset.sum_eq_zero fun l hl => ite_eq_right fun h' => hx ⟨l, hl, h'.1, h'.2⟩]
    split_ifs
    exacts [d0, le_rfl]

omit [Fintype κ] [DecidableEq κ] in
private lemma patch_region_bond (p : Patch N κ) (T : Finset κ)
    (hd : ∀ l m, l ≠ m → Disjoint (p.cell l) (p.cell m)) (v : Site N → ℂ) :
    ∑ l ∈ T, bondOn (p.cell l : Set (Site N)) v ≤ bondOn (p.regionOf T) v := by
  classical
  have d : ∀ l m, l ≠ m → ∀ z ∈ (p.cell l : Set (Site N)), z ∉ (p.cell m : Set (Site N)) :=
    fun l m h z hz hz' => Finset.disjoint_left.1 (hd l m h) hz hz'
  have sub : ∀ l ∈ T, (p.cell l : Set (Site N)) ⊆ p.regionOf T :=
    fun l hl z hz => ⟨l, hl, hz⟩
  unfold bondOn
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [Finset.sum_add_distrib]
  exact add_le_add
    (patch_region_two (fun l => (p.cell l : Set (Site N))) T d _ sub _ _ (sq_nonneg _))
    (patch_region_two (fun l => (p.cell l : Set (Site N))) T d _ sub _ _ (sq_nonneg _))

/-- The sampling inequality on a union of cells at the scale `b = ρ`. -/
theorem patch_sampling : ∀ C : ℝ, 1 ≤ C → ∃ K : ℝ, 0 < K ∧ ∀ (N : ℕ) [NeZero N] (κ : Type)
    [Fintype κ] [DecidableEq κ] (p : Patch N κ), IsPatch C (1 / 2) p → ∀ (T : Finset κ)
    (v : Site N → ℂ), massOn p.h (p.regionOf T) v ≤ K * p.ρ ^ 2 *
      (bondOn (p.regionOf T) v + ∑ l ∈ T, ‖pairC p.h (p.e l) v‖ ^ 2) := by
  intro C hC
  obtain ⟨K, hK, H⟩ := cell_sampling C hC
  refine ⟨K, hK, fun N _ κ _ _ p hp T v => ?_⟩
  have hρ : 0 < p.ρ := hp.mesh_pos.trans_le hp.mesh_le
  have cell : ∀ l, massOn p.h (p.cell l : Set (Site N)) v ≤ K * p.ρ ^ 2 *
      (bondOn (p.cell l : Set (Site N)) v + ‖pairC p.h (p.e l) v‖ ^ 2) := by
    intro l
    have x := H N p.h p.ρ p.ρ (p.cell l) (p.e l) hp.mesh_pos hp.mesh_le le_rfl (hp.box l)
      (hp.read l) v
    rwa [div_self hρ.ne', Real.log_one, add_zero, one_mul] at x
  rw [patch_region_mass p T hp.disj]
  refine (Finset.sum_le_sum fun l _ => cell l).trans ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib]
  refine mul_le_mul_of_nonneg_left (add_le_add ?_ le_rfl) (mul_nonneg hK.le (sq_nonneg _))
  exact patch_region_bond p T hp.disj v

/-- The gradient dual bound of a bump of scale `ρ`, for functions zero outside a rectangle of scale
`b` which covers at most half of the torus. No condition on the integral is needed. -/
theorem reading_dual : ∀ C : ℝ, 1 ≤ C → ∃ K : ℝ, 0 < K ∧ ∀ (N : ℕ) [NeZero N] (h ρ b : ℝ)
    (Q : Finset (Site N)) (e : Site N → ℝ), 0 < h → h ≤ ρ → ρ ≤ b → IsBox h b C Q →
    2 * C * b ≤ h * N → IsBump h ρ C Q e → ∀ v : Site N → ℂ, (∀ x ∉ Q, v x = 0) →
    ‖pairC h e v‖ ^ 2 ≤ K * (1 + Real.log (b / ρ)) * bondOn Set.univ v := by
  intro C hC
  obtain ⟨K, hK, H⟩ := patch_dual hC
  refine ⟨K, hK, fun N _ h ρ b Q e hh hhρ hρb hQ hN he v hv => ?_⟩
  obtain ⟨a, m₁, m₂, rfl, -, -, n1, n2, l1, u1, l2, u2⟩ := hQ
  obtain ⟨Q', hsub, ⟨a', q₁, q₂, rfl, h1, h2, o1, o2, c1, c2, c3, c4⟩, hz⟩ := he.supp
  obtain ⟨c, p₁, p₂, hc, s1, s2, e1, e2⟩ := patch_rotate a a' h1 h2 o1 o2 n1 n2 hsub
  have half : ∀ m : ℕ, h * m ≤ C * b → 2 * m ≤ N := by
    intro m hm
    have x : h * ((2 * m : ℕ) : ℝ) ≤ h * N := by
      push_cast
      linarith
    exact_mod_cast le_of_mul_le_mul_left x hh
  have d1 := half m₁ u1
  have d2 := half m₂ u2
  have inj : ∀ i j : ℕ, i < N → j < N → (i : ZMod N) = j → i = j := by
    intro i j hi hj e
    have := congrArg ZMod.val e
    rwa [ZMod.val_natCast_of_lt hi, ZMod.val_natCast_of_lt hj] at this
  have zero : ∀ s t : ℕ, s < 2 * m₁ → t < 2 * m₂ → m₁ ≤ s ∨ m₂ ≤ t →
      v (c.1 + (s : ZMod N), c.2 + (t : ZMod N)) = 0 := by
    intro s t hs ht hor
    refine hv _ fun hx => ?_
    rw [← hc, patch_box_prod, Finset.mem_product, Finset.mem_image, Finset.mem_image] at hx
    obtain ⟨⟨i, hi, x⟩, j, hj, y⟩ := hx
    rw [Finset.mem_range] at hi hj
    have x' := inj i s (by omega) (by omega) (add_left_cancel x)
    have y' := inj j t (by omega) (by omega) (add_left_cancel y)
    omega
  set w : ℕ → ℕ → ℝ := fun s t => e (a'.1 + (s : ZMod N), a'.2 + (t : ZMod N)) with hw
  have shift : ∀ s t : ℕ, (a'.1 + (s : ZMod N), a'.2 + (t : ZMod N)) =
      (c.1 + ((p₁ + s : ℕ) : ZMod N), c.2 + ((p₂ + t : ℕ) : ZMod N)) := by
    intro s t
    rw [e1, e2, Nat.cast_add, Nat.cast_add, add_assoc, add_assoc]
  have mass : h ^ 2 * ∑ s ∈ Finset.range q₁, ∑ t ∈ Finset.range q₂, w s t ^ 2 ≤ (C / ρ) ^ 2 := by
    have x := he.mass
    simp only [latMass, sq (e _)] at x
    rw [patch_reading_sum a' o1 o2 e e hz] at x
    simpa only [hw, sq (e _)] using x
  have pr : ∀ F : Site N → ℝ, ∑ x, e x * F x = ∑ s ∈ Finset.range q₁, ∑ t ∈ Finset.range q₂,
      w s t * F (c.1 + ((p₁ + s : ℕ) : ZMod N), c.2 + ((p₂ + t : ℕ) : ZMod N)) := by
    intro F
    rw [patch_reading_sum a' o1 o2 e F hz]
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
    rw [← shift]
  have R := H h ρ b m₁ m₂ p₁ p₂ q₁ q₂
    (fun s t => (v (c.1 + (s : ZMod N), c.2 + (t : ZMod N))).re) w hh hhρ hρb s1 s2 h1 h2
    l1 u1 l2 u2 c1 c2 c3 c4 (fun s t hs ht hor => by rw [zero s t hs ht hor, Complex.zero_re]) mass
  have I := H h ρ b m₁ m₂ p₁ p₂ q₁ q₂
    (fun s t => (v (c.1 + (s : ZMod N), c.2 + (t : ZMod N))).im) w hh hhρ hρb s1 s2 h1 h2
    l1 u1 l2 u2 c1 c2 c3 c4 (fun s t hs ht hor => by rw [zero s t hs ht hor, Complex.zero_im]) mass
  rw [patch_pair, pr fun x => (v x).re, pr fun x => (v x).im]
  have bond := patch_bond c d1 d2 Set.univ (fun _ _ => Set.mem_univ _) v
  have hs : 0 ≤ 1 + Real.log (b / ρ) := by
    have hρ : 0 < ρ := hh.trans_le hhρ
    have := Real.log_nonneg (show (1 : ℝ) ≤ b / ρ by rw [le_div_iff₀ hρ]; linarith)
    linarith
  refine (add_le_add R I).trans ?_
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left bond (mul_nonneg hK.le hs)

end AndersonEdge.Readings
