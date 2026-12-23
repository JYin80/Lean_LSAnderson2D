module

public import Anderson2D.MainDefs
public import Mathlib.Data.Finset.Sort

/-!
# Characteristic lists

The characteristic lists of Definition 11 [pa:lists] in one lift to `ℤ²`: ray types, forward
steps, the sites of a list from a root, their number, distinctness and diameter, and the
injectivity of the projection to the torus.
-/

@[expose] public section

noncomputable section

namespace Anderson2D.Lists

/-- Ray types of Definition 11 [pa:lists]: `(q,0)`, `(0,q)`, `(q,q)` in `(p₁, p₂)`. -/
inductive RayType
  | first
  | second
  | diag

/-- Site displacement `(p₁ + p₂, p₁ − p₂)` of the ray point at parameter `q`. -/
def rayPoint : RayType → ℤ → ℤ × ℤ
  | .first, q => (q, q)
  | .second, q => (q, -q)
  | .diag, q => (2 * q, 0)

/-- One chain step of Definition 11 [pa:lists]: `0 ≤ p₁, p₂ ≤ h + 1/2` and `p₁ + p₂ ≥ h/2`,
in the doubled coordinates `x₁ ± x₂ = 2p₁, 2p₂`. -/
def ForwardStep (h : ℕ) (x : ℤ × ℤ) : Prop :=
  0 ≤ x.1 + x.2 ∧ x.1 + x.2 ≤ 2 * h + 1 ∧ 0 ≤ x.1 - x.2 ∧ x.1 - x.2 ≤ 2 * h + 1 ∧
    (h : ℤ) ≤ 2 * x.1

/-- The sites of Definition 11 [pa:lists] in step order: for each selected step `j` and
`q ∈ [lo_j, hi_j]`, the root plus the `σ`-oriented displacement
`Σ_{i<j} step_i + rayPoint q`. -/
def listSites (root : ℤ × ℤ) (σ : ℤ) {n : ℕ} (step : Fin n → ℤ × ℤ) (ray : RayType)
    (sel : Finset (Fin n)) (lo hi : Fin n → ℕ) : List (ℤ × ℤ) :=
  (sel.sort (· ≤ ·)).flatMap fun j =>
    (List.range' (lo j) (hi j - lo j + 1)).map fun q =>
      let d := (∑ i : Fin n, if i < j then step i else 0) + rayPoint ray q
      (root.1 + σ * d.1, root.2 + d.2)

/-- Characteristic list of Definition 11 [pa:lists] from a given root, in one lift to `ℤ²`: an
orientation `σ = ±1` of the first coordinate, `n` forward steps, at least `n/15` selected steps
on a common ray type ending at `q_* ∈ [h/2, h]`, and for each selected step an interval of
`[1, q_*]` of between `H/3` and `H` consecutive integers. -/
def IsListFrom (root : ℤ × ℤ) (n h H : ℕ) (D : List (ℤ × ℤ)) : Prop :=
  ∃ (σ : ℤ) (step : Fin n → ℤ × ℤ) (ray : RayType) (sel : Finset (Fin n))
    (qs lo hi : Fin n → ℕ),
    (σ = 1 ∨ σ = -1) ∧ (∀ j, ForwardStep h (step j)) ∧ n ≤ 15 * sel.card ∧
    (∀ j ∈ sel, h ≤ 2 * qs j ∧ qs j ≤ h ∧ step j = rayPoint ray (qs j) ∧ 1 ≤ lo j ∧
      lo j ≤ hi j ∧ hi j ≤ qs j ∧ H ≤ 3 * (hi j - lo j + 1) ∧ hi j - lo j + 1 ≤ H) ∧
    D = listSites root σ step ray sel lo hi

/-- Characteristic list of Definition 11 [pa:lists]: a list from some root. -/
def IsCharacteristicList (n h H : ℕ) (D : List (ℤ × ℤ)) : Prop :=
  ∃ root : ℤ × ℤ, IsListFrom root n h H D

/-- `listSites` with the interval parameter `q` taken in `ℕ`. -/
private theorem listSites_eq (root : ℤ × ℤ) (σ : ℤ) {n : ℕ} (step : Fin n → ℤ × ℤ)
    (ray : RayType) (sel : Finset (Fin n)) (lo hi : Fin n → ℕ) :
    listSites root σ step ray sel lo hi = (sel.sort (· ≤ ·)).flatMap fun j =>
      (List.range' (lo j) (hi j - lo j + 1)).map fun q : ℕ =>
        (root.1 + σ * ((∑ i : Fin n, if i < j then step i else 0) + rayPoint ray q).1,
          root.2 + ((∑ i : Fin n, if i < j then step i else 0) + rayPoint ray q).2) := by
  unfold listSites
  congr 1
  funext j
  generalize List.range' (lo j) (hi j - lo j + 1) = l
  change List.map _ (List.flatMap (fun a : ℕ => [(a : ℤ)]) l) = _
  rw [List.map_flatMap, List.map_eq_flatMap (l := l)]
  rfl

/-- A site of `listSites` comes from a selected step `j` and a parameter `q` of its interval. -/
private theorem mem_listSites {root : ℤ × ℤ} {σ : ℤ} {n : ℕ} {step : Fin n → ℤ × ℤ}
    {ray : RayType} {sel : Finset (Fin n)} {lo hi : Fin n → ℕ} {x : ℤ × ℤ}
    (hx : x ∈ listSites root σ step ray sel lo hi) :
    ∃ j ∈ sel, ∃ q : ℕ, (lo j ≤ q ∧ q < lo j + (hi j - lo j + 1)) ∧
      (root.1 + σ * ((∑ i : Fin n, if i < j then step i else 0) + rayPoint ray q).1,
        root.2 + ((∑ i : Fin n, if i < j then step i else 0) + rayPoint ray q).2) = x := by
  simpa only [listSites_eq, List.mem_flatMap, List.mem_map, Finset.mem_sort, List.mem_range'_1]
    using hx

/-- The number of sites of `listSites` is the total length of the selected intervals. -/
private theorem length_listSites (root : ℤ × ℤ) (σ : ℤ) {n : ℕ} (step : Fin n → ℤ × ℤ)
    (ray : RayType) (sel : Finset (Fin n)) (lo hi : Fin n → ℕ) :
    (listSites root σ step ray sel lo hi).length = ∑ j ∈ sel, (hi j - lo j + 1) := by
  simp only [listSites_eq, List.length_flatMap, List.length_map, List.length_range']
  rw [← List.sum_toFinset _ (Finset.sort_nodup sel (· ≤ ·)), Finset.sort_toFinset]

/-- (16.1) [pa:size], upper size: `k ≤ k_l = n H`. -/
theorem IsListFrom.length_le {root : ℤ × ℤ} {n h H : ℕ} {D : List (ℤ × ℤ)}
    (hD : IsListFrom root n h H D) : D.length ≤ n * H := by
  obtain ⟨σ, step, ray, sel, qs, lo, hi, -, -, -, hsel, rfl⟩ := hD
  rw [length_listSites]
  calc ∑ j ∈ sel, (hi j - lo j + 1) ≤ ∑ _j ∈ sel, H :=
        Finset.sum_le_sum fun j hj => (hsel j hj).2.2.2.2.2.2.2
    _ = sel.card * H := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ n * H := Nat.mul_le_mul_right H (by simpa using sel.card_le_univ)

/-- (16.1) [pa:size], lower size: `n H ≤ 45 k`. -/
theorem IsListFrom.length_ge {root : ℤ × ℤ} {n h H : ℕ} {D : List (ℤ × ℤ)}
    (hD : IsListFrom root n h H D) : n * H ≤ 45 * D.length := by
  obtain ⟨σ, step, ray, sel, qs, lo, hi, -, -, hn, hsel, rfl⟩ := hD
  rw [length_listSites]
  have h1 : sel.card * H ≤ 3 * ∑ j ∈ sel, (hi j - lo j + 1) := by
    rw [Finset.mul_sum, ← smul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun j hj => (hsel j hj).2.2.2.2.2.2.1
  calc n * H ≤ 15 * sel.card * H := Nat.mul_le_mul_right H hn
    _ = 15 * (sel.card * H) := by ring
    _ ≤ 15 * (3 * ∑ j ∈ sel, (hi j - lo j + 1)) := Nat.mul_le_mul_left 15 h1
    _ = 45 * ∑ j ∈ sel, (hi j - lo j + 1) := by ring

/-- Definition 11 [pa:lists]: the sites of a list are distinct. -/
theorem IsListFrom.nodup {root : ℤ × ℤ} {n h H : ℕ} {D : List (ℤ × ℤ)}
    (hD : IsListFrom root n h H D) : D.Nodup := by
  obtain ⟨σ, step, ray, sel, qs, lo, hi, hσ, hstep, -, hsel, rfl⟩ := hD
  have hσ0 : σ ≠ 0 := by omega
  -- The characteristic coordinate which advances along the common ray.
  obtain ⟨φ, hφr, hφs⟩ : ∃ φ : ℤ × ℤ →+ ℤ, (∀ q, φ (rayPoint ray q) = 2 * q) ∧
      ∀ x, ForwardStep h x → 0 ≤ φ x := by
    cases ray with
    | first =>
      refine ⟨AddMonoidHom.fst ℤ ℤ + AddMonoidHom.snd ℤ ℤ, fun q => ?_, fun x hx => hx.1⟩
      simp [rayPoint, two_mul]
    | second =>
      refine ⟨AddMonoidHom.fst ℤ ℤ - AddMonoidHom.snd ℤ ℤ, fun q => ?_, fun x hx => hx.2.2.1⟩
      simp [rayPoint, two_mul]
    | diag =>
      refine ⟨AddMonoidHom.fst ℤ ℤ + AddMonoidHom.snd ℤ ℤ, fun q => ?_, fun x hx => hx.1⟩
      simp [rayPoint]
  have hinj : ∀ d d' : ℤ × ℤ,
      (root.1 + σ * d.1, root.2 + d.2) = (root.1 + σ * d'.1, root.2 + d'.2) → d = d' := by
    intro d d' hd
    rw [Prod.mk.injEq] at hd
    exact Prod.ext (mul_left_cancel₀ hσ0 (add_left_cancel hd.1)) (add_left_cancel hd.2)
  rw [listSites_eq, List.nodup_flatMap]
  refine ⟨fun j _ => (List.nodup_range' 1).map fun q q' hqq => ?_, ?_⟩
  · have h' := congrArg φ (hinj _ _ hqq)
    simp only [map_add, hφr] at h'
    omega
  refine (Finset.sortedLT_sort sel).pairwise.imp_of_mem fun {j j'} hj hj' hjj x hx hx' => ?_
  rw [Finset.mem_sort] at hj hj'
  simp only [List.mem_map, List.mem_range'_1] at hx hx'
  obtain ⟨q, hq, rfl⟩ := hx
  obtain ⟨q', hq', heq⟩ := hx'
  have h' := congrArg φ (hinj _ _ heq)
  simp only [map_add, map_sum, hφr, apply_ite φ, map_zero] at h'
  obtain ⟨-, -, hs, -, h5, h6, -, -⟩ := hsel j hj
  obtain ⟨-, -, -, h4', -, -, -, -⟩ := hsel j' hj'
  have hmono : (∑ i, if i < j then φ (step i) else 0) + φ (step j) ≤
      ∑ i, if i < j' then φ (step i) else 0 := by
    have hj1 : φ (step j) = ∑ i, if i = j then φ (step i) else 0 := by simp
    rw [hj1, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have hi0 := hφs _ (hstep i)
    rcases lt_trichotomy i j with h1 | rfl | h1
    · simp [h1, h1.ne, h1.trans hjj]
    · simp [hjj]
    · rw [ite_eq_right (not_lt.mpr h1.le), ite_eq_right h1.ne']
      split_ifs <;> simp [hi0]
  have hsj : φ (step j) = 2 * qs j := by rw [hs, hφr]
  omega

/-- (16.1) [pa:size], diameter: every site is within `n(2h+1)` of the root in each
coordinate. -/
theorem IsListFrom.dist_le {root : ℤ × ℤ} {n h H : ℕ} {D : List (ℤ × ℤ)}
    (hD : IsListFrom root n h H D) {x : ℤ × ℤ} (hx : x ∈ D) :
    |x.1 - root.1| ≤ n * (2 * h + 1) ∧ |x.2 - root.2| ≤ n * (2 * h + 1) := by
  obtain ⟨σ, step, ray, sel, qs, lo, hi, hσ, hstep, -, hsel, rfl⟩ := hD
  obtain ⟨j, hj, q, ⟨-, hq⟩, rfl⟩ := mem_listSites hx
  obtain ⟨-, h2, -, -, h5, h6, -, -⟩ := hsel j hj
  have hqh : q ≤ h := by omega
  -- The displacement is a sum of at most one term per step index.
  let g : Fin n → ℤ × ℤ := fun i =>
    (if i < j then step i else 0) + if i = j then rayPoint ray q else 0
  have hsum : (∑ i : Fin n, if i < j then step i else 0) + rayPoint ray q = ∑ i, g i := by
    simp [g, Finset.sum_add_distrib]
  have hbd : ∀ i, |(g i).1| ≤ 2 * h + 1 ∧ |(g i).2| ≤ 2 * h + 1 := by
    intro i
    rcases lt_trichotomy i j with h1 | rfl | h1
    · have hs := hstep i
      unfold ForwardStep at hs
      simp only [g, ite_eq_left h1, ite_eq_right h1.ne, add_zero, abs_le]
      omega
    · simp only [g, lt_irrefl, ite_false, ite_true, zero_add, abs_le]
      cases ray <;> simp only [rayPoint] <;> omega
    · simp only [g, ite_eq_right (not_lt.mpr h1.le), ite_eq_right h1.ne', add_zero, Prod.fst_zero,
        Prod.snd_zero, abs_zero]
      omega
  have key : ∀ f : Fin n → ℤ, (∀ i, |f i| ≤ 2 * h + 1) → |∑ i, f i| ≤ n * (2 * h + 1) := by
    intro f hf
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun i _ => hf i).trans ?_
    simp
  have hσa : ∀ a : ℤ, |σ * a| = |a| := by
    rcases hσ with rfl | rfl <;> simp
  simp only [hsum, add_sub_cancel_left, hσa, Prod.fst_sum, Prod.snd_sum]
  exact ⟨key _ fun i => (hbd i).1, key _ fun i => (hbd i).2⟩

/-- Projection of the lift `ℤ²` to the torus `Site L`. -/
def toSite (L : ℕ) (x : ℤ × ℤ) : Site L := ((x.1 : ZMod L), (x.2 : ZMod L))

/-- Definition 11 [pa:lists], single lift: if `2 n (2h+1) < L` the torus projection is
injective on the list. -/
theorem IsListFrom.injOn_toSite {root : ℤ × ℤ} {n h H : ℕ} {D : List (ℤ × ℤ)}
    (hD : IsListFrom root n h H D) {L : ℕ} (hL : 2 * n * (2 * h + 1) < L) :
    Set.InjOn (toSite L) {x | x ∈ D} := by
  intro x hx y hy hxy
  have hx' := hD.dist_le hx
  have hy' := hD.dist_le hy
  have hL' : (2 * n * (2 * h + 1) : ℤ) < L := by exact_mod_cast hL
  have key : ∀ a b r : ℤ, |a - r| ≤ n * (2 * h + 1) → |b - r| ≤ n * (2 * h + 1) →
      (a : ZMod L) = b → a = b := by
    intro a b r ha hb hab
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at hab
    have hlt : |b - a| < L := by
      rw [abs_le] at ha hb
      rw [abs_lt]
      constructor <;> linarith
    have := Int.eq_zero_of_abs_lt_dvd hab hlt
    omega
  simp only [toSite, Prod.mk.injEq] at hxy
  exact Prod.ext (key _ _ _ hx'.1 hy'.1 hxy.1) (key _ _ _ hx'.2 hy'.2 hxy.2)

end Anderson2D.Lists

end
