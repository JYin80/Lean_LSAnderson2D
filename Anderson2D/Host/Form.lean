module

public import Anderson2D.Spatial.CellGrid
public import Anderson2D.MainDefs
public import Mathlib.Analysis.PSeries

/-!
# The form comparison and the clip

The energy of (17.3) on pairs in a set, the form comparison (17.3) on a cell grid, the ball
mass bound, cell distances, cell balls and tail masses, and the clip (17.7) on one torus.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Spatial

noncomputable section

namespace Anderson2D.Host

variable {l : ℕ} [NeZero l]

/-- `𝓔_S(f) = ½ Σ_{x, z ∈ S} c_x 𝒫_xz |f_x − f_z|²`, the energy of (17.3) on pairs
in `S`. -/
def pairEnergy (sd : SpatialData l) (S : Finset (Site l)) (f : Site l → ℝ) : ℝ :=
  (∑ a ∈ S, ∑ b ∈ S, sd.c a * sd.P a b * (f a - f b) ^ 2) / 2

/-- (17.3) on the grid `G`: `a₋ 𝒟_c(f) ≤ 𝓔(f) ≤ a₊ 𝒟_c(f)` for every real `f`. -/
def FormEquiv (sd : SpatialData l) (G : CellGrid l) (am ap : ℝ) : Prop :=
  ∀ f : Site l → ℝ, am * G.form sd.c f ≤ pairEnergy sd Finset.univ f ∧
    pairEnergy sd Finset.univ f ≤ ap * G.form sd.c f

/-- The ball mass bound `c(B(x, Rℓ)) ≤ C_V (1 + R)²` for `R ≥ 0`. -/
def BallMassLe (sd : SpatialData l) (ℓ CV : ℝ) : Prop :=
  ∀ (x : Site l) (R : ℝ), 0 ≤ R →
    ∑ b, (if (torusDist x b : ℝ) ≤ R * ℓ then sd.c b else 0) ≤ CV * (1 + R) ^ 2

/-- The cyclic distance on `Fin k`. -/
def finDist {k : ℕ} (i j : Fin k) : ℕ := min (i - j).val (j - i).val

/-- The grid distance between two cells. -/
def cellDist (G : CellGrid l) (I I' : Fin G.k₁ × Fin G.k₂) : ℕ :=
  max (finDist I.1 I'.1) (finDist I.2 I'.2)

/-- The sites of `B_r(I)`, the cells within grid distance `r` of `I`. -/
def cellBall (G : CellGrid l) (r : ℕ) (I : Fin G.k₁ × Fin G.k₂) : Finset (Site l) :=
  Finset.univ.filter fun a => cellDist G (G.cell a) I ≤ r

/-- The `c`-mass of the sites of `I` with `f ≤ q`. -/
def tailLe (G : CellGrid l) (c f : Site l → ℝ) (I : Fin G.k₁ × Fin G.k₂) (q : ℝ) : ℝ :=
  ∑ a, if G.cell a = I ∧ f a ≤ q then c a else 0

/-- The `c`-mass of the sites of `I` with `f ≥ q`. -/
def tailGe (G : CellGrid l) (c f : Site l → ℝ) (I : Fin G.k₁ × Fin G.k₂) (q : ℝ) : ℝ :=
  ∑ a, if G.cell a = I ∧ q ≤ f a then c a else 0

/-! ### Cyclic distances on `Fin k` -/

/-- The value of a difference in `Fin k`. -/
private theorem form_sub_val {k : ℕ} (i j : Fin k) :
    (i - j).val = if j.val ≤ i.val then i.val - j.val else k - j.val + i.val := by
  have hi := i.isLt
  have hj := j.isLt
  rw [Fin.val_sub]
  split_ifs with h
  · rw [show k - j.val + i.val = i.val - j.val + k by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]
  · exact Nat.mod_eq_of_lt (by omega)

/-- `finDist` in terms of the values. -/
private theorem form_finDist_eq {k : ℕ} (i j : Fin k) :
    finDist i j = min (if j.val ≤ i.val then i.val - j.val else k - j.val + i.val)
      (if i.val ≤ j.val then j.val - i.val else k - i.val + j.val) := by
  rw [finDist, form_sub_val, form_sub_val]

/-- `finDist` is symmetric. -/
private theorem form_finDist_comm {k : ℕ} (i j : Fin k) : finDist i j = finDist j i :=
  min_comm _ _

/-- `finDist i i = 0`. -/
private theorem form_finDist_self {k : ℕ} (i : Fin k) : finDist i i = 0 := by
  rw [form_finDist_eq]
  simp

/-- The triangle inequality for `finDist`. -/
private theorem form_finDist_triangle {k : ℕ} (i j m : Fin k) :
    finDist i m ≤ finDist i j + finDist j m := by
  have := i.isLt
  have := j.isLt
  have := m.isLt
  rw [form_finDist_eq, form_finDist_eq i j, form_finDist_eq j m]
  split_ifs <;> omega

omit [NeZero l] in
/-- `cellDist` is symmetric. -/
private theorem form_cellDist_comm (G : CellGrid l) (J J' : Fin G.k₁ × Fin G.k₂) :
    cellDist G J J' = cellDist G J' J := by
  rw [cellDist, cellDist, form_finDist_comm J.1, form_finDist_comm J.2]

omit [NeZero l] in
/-- `cellDist G J J = 0`. -/
private theorem form_cellDist_self (G : CellGrid l) (J : Fin G.k₁ × Fin G.k₂) :
    cellDist G J J = 0 := by
  rw [cellDist, form_finDist_self, form_finDist_self, max_self]

omit [NeZero l] in
/-- The triangle inequality for `cellDist`. -/
private theorem form_cellDist_triangle (G : CellGrid l) (J J' J'' : Fin G.k₁ × Fin G.k₂) :
    cellDist G J J'' ≤ cellDist G J J' + cellDist G J' J'' := by
  have h1 := form_finDist_triangle J.1 J'.1 J''.1
  have h2 := form_finDist_triangle J.2 J'.2 J''.2
  simp only [cellDist]
  omega

/-- At most two labels lie at a given cyclic distance from `i₀`. -/
private theorem form_card_finDist_eq {k : ℕ} (i₀ : Fin k) (m : ℕ) :
    (Finset.univ.filter fun i => finDist i i₀ = m).card ≤ 2 := by
  have hsub : (Finset.univ.filter fun i => finDist i i₀ = m) ⊆
      (Finset.univ.filter fun i => (i - i₀).val = m) ∪
        (Finset.univ.filter fun i => (i₀ - i).val = m) := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hi ⊢
    rw [finDist] at hi
    omega
  have h1 : (Finset.univ.filter fun i => (i - i₀).val = m).card ≤ 1 := by
    refine Finset.card_le_one.2 fun a ha b hb => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    have := a.isLt
    have := b.isLt
    have := i₀.isLt
    rw [form_sub_val] at ha hb
    apply Fin.ext
    split_ifs at ha hb <;> omega
  have h2 : (Finset.univ.filter fun i => (i₀ - i).val = m).card ≤ 1 := by
    refine Finset.card_le_one.2 fun a ha b hb => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    have := a.isLt
    have := b.isLt
    have := i₀.isLt
    rw [form_sub_val] at ha hb
    apply Fin.ext
    split_ifs at ha hb <;> omega
  exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (by omega))

/-- At most `2m + 2` labels lie within cyclic distance `m` of `i₀`. -/
private theorem form_card_finDist_le {k : ℕ} (i₀ : Fin k) (m : ℕ) :
    (Finset.univ.filter fun i => finDist i i₀ ≤ m).card ≤ 2 * m + 2 := by
  have hsub : (Finset.univ.filter fun i => finDist i i₀ ≤ m) ⊆
      (Finset.range (m + 1)).biUnion fun s => Finset.univ.filter fun i => finDist i i₀ = s := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_range] at hi ⊢
    exact ⟨_, by omega, rfl⟩
  refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
  calc ∑ s ∈ Finset.range (m + 1), (Finset.univ.filter fun i => finDist i i₀ = s).card
      ≤ ∑ _s ∈ Finset.range (m + 1), 2 := Finset.sum_le_sum fun s _ => form_card_finDist_eq i₀ s
    _ = 2 * m + 2 := by simp; ring

omit [NeZero l] in
/-- At most `16m` cells lie at grid distance `m ≥ 1` from `I`. -/
private theorem form_card_layer (G : CellGrid l) (I : Fin G.k₁ × Fin G.k₂) (m : ℕ)
    (hm : 1 ≤ m) : (Finset.univ.filter fun J => cellDist G J I = m).card ≤ 16 * m := by
  have hsub : (Finset.univ.filter fun J => cellDist G J I = m) ⊆
      ((Finset.univ.filter fun i => finDist i I.1 = m) ×ˢ
          (Finset.univ.filter fun i => finDist i I.2 ≤ m)) ∪
        ((Finset.univ.filter fun i => finDist i I.1 ≤ m) ×ˢ
          (Finset.univ.filter fun i => finDist i I.2 = m)) := by
    intro J hJ
    have hJ' := (Finset.mem_filter.1 hJ).2
    simp only [cellDist] at hJ'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_product]
    omega
  refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans ?_)
  rw [Finset.card_product, Finset.card_product]
  calc _ ≤ 2 * (2 * m + 2) + (2 * m + 2) * 2 :=
        add_le_add (Nat.mul_le_mul (form_card_finDist_eq I.1 m) (form_card_finDist_le I.2 m))
          (Nat.mul_le_mul (form_card_finDist_le I.1 m) (form_card_finDist_eq I.2 m))
    _ ≤ 16 * m := by omega

omit [NeZero l] in
/-- At most `16` cells lie within grid distance `1` of `J`. -/
private theorem form_card_nbr (G : CellGrid l) (J : Fin G.k₁ × Fin G.k₂) :
    (Finset.univ.filter fun J' => cellDist G J J' ≤ 1).card ≤ 16 := by
  have hsub : (Finset.univ.filter fun J' => cellDist G J J' ≤ 1) ⊆
      (Finset.univ.filter fun i => finDist i J.1 ≤ 1) ×ˢ
        (Finset.univ.filter fun i => finDist i J.2 ≤ 1) := by
    intro J' hJ
    have hJ' := (Finset.mem_filter.1 hJ).2
    simp only [cellDist] at hJ'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product]
    rw [form_finDist_comm J'.1, form_finDist_comm J'.2]
    omega
  refine (Finset.card_le_card hsub).trans ?_
  rw [Finset.card_product]
  exact (Nat.mul_le_mul (form_card_finDist_le J.1 1) (form_card_finDist_le J.2 1)).trans
    (by norm_num)

/-! ### Cyclically ordered grids -/

/-- A label equal to `i` or to its cyclic successor is within cyclic distance `1` of `i`. -/
private theorem form_ord_step {k : ℕ} (i j : Fin k) (h : j.val = i.val ∨ j.val = (i.val + 1) % k) :
    finDist i j ≤ 1 := by
  have := i.isLt
  have := j.isLt
  rw [form_finDist_eq]
  rcases h with h | h
  · split_ifs <;> omega
  · rcases Nat.lt_or_ge (i.val + 1) k with hk | hk
    · rw [Nat.mod_eq_of_lt hk] at h
      split_ifs <;> omega
    · rw [show i.val + 1 = k by omega, Nat.mod_self] at h
      split_ifs <;> omega

/-- On a cyclically ordered coordinate, sites at cyclic distance at most `1` have labels at
cyclic distance at most `1`. -/
private theorem form_ord_finDist {k : ℕ} (cz : ZMod l → Fin k)
    (hord : ∀ t : ZMod l, (cz (t + 1)).val = (cz t).val ∨
      (cz (t + 1)).val = ((cz t).val + 1) % k)
    {x y : ZMod l} (h : cyclicDist x y ≤ 1) : finDist (cz x) (cz y) ≤ 1 := by
  have hunit : ∀ w : ZMod l, w.val ≤ 1 → w = 0 ∨ w = 1 := fun w hw => by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hw with h0 | h1
    · exact Or.inl ((ZMod.val_eq_zero w).1 h0)
    · exact Or.inr (by rw [← ZMod.natCast_zmod_val w, h1, Nat.cast_one])
  rw [cyclicDist] at h
  rcases min_le_iff.1 h with h1 | h1
  · rcases hunit _ h1 with h0 | h0
    · rw [sub_eq_zero.1 h0, form_finDist_self]
      exact zero_le_one
    · have e : x = y + 1 := by rw [← h0]; ring
      rw [e, form_finDist_comm]
      exact form_ord_step _ _ (hord y)
  · rcases hunit _ h1 with h0 | h0
    · rw [sub_eq_zero.1 h0, form_finDist_self]
      exact zero_le_one
    · have e : y = x + 1 := by rw [← h0]; ring
      rw [e]
      exact form_ord_step _ _ (hord x)

/-- On a cyclically ordered grid, adjacent cells are at grid distance at most `1`. -/
private theorem form_adj_cellDist (G : CellGrid l)
    (hox : ∀ t : ZMod l, (G.cx (t + 1)).val = (G.cx t).val ∨
      (G.cx (t + 1)).val = ((G.cx t).val + 1) % G.k₁)
    (hoy : ∀ t : ZMod l, (G.cy (t + 1)).val = (G.cy t).val ∨
      (G.cy (t + 1)).val = ((G.cy t).val + 1) % G.k₂)
    {J J' : Fin G.k₁ × Fin G.k₂} (h : G.Adj J J') : cellDist G J J' ≤ 1 := by
  obtain ⟨-, a, b, rfl, rfl, hab⟩ := h
  rw [torusDist] at hab
  have h1 : cyclicDist a.1 b.1 ≤ 1 := by omega
  have h2 : cyclicDist a.2 b.2 ≤ 1 := by omega
  exact max_le (form_ord_finDist G.cx hox h1) (form_ord_finDist G.cy hoy h2)

/-! ### The logarithmic cutoff -/

/-- A cutoff profile `ψ` with `ψ = 1` on `[0, 1]`, `ψ = 0` from `n + 1` on, and squared
increments of total weight `K / H_n` along any layering with at most `K m` points in layer `m`,
where `H_n = ∑_{m=1}^n 1/m`. -/
private theorem form_cutoff_seq (n : ℕ) (hn : 1 ≤ n) :
    ∃ ψ : ℕ → ℝ, ψ 0 = 1 ∧ ψ 1 = 1 ∧ (∀ j, 0 ≤ ψ j ∧ ψ j ≤ 1) ∧
      (∀ j, n + 1 ≤ j → ψ j = 0) ∧
      ∀ {ι : Type} [Fintype ι] (d : ι → ℕ) (K : ℝ),
        (∀ m, 1 ≤ m → ((Finset.univ.filter fun i => d i = m).card : ℝ) ≤ K * m) →
          ∑ i, (ψ (d i) - ψ (d i + 1)) ^ 2 ≤ K / ∑ m ∈ Finset.Ico 1 (n + 1), 1 / (m : ℝ) := by
  obtain ⟨H, hH⟩ : ∃ H : ℝ, H = ∑ m ∈ Finset.Ico 1 (n + 1), 1 / (m : ℝ) := ⟨_, rfl⟩
  rw [← hH]
  have hHpos : 0 < H := by
    rw [hH]
    refine Finset.sum_pos (fun m hm => ?_) ⟨1, by simp; omega⟩
    have : (1 : ℝ) ≤ m := by exact_mod_cast (Finset.mem_Ico.1 hm).1
    positivity
  obtain ⟨δ, hδ⟩ : ∃ δ : ℕ → ℝ, δ = fun j => if 1 ≤ j ∧ j ≤ n then 1 / (j * H) else 0 :=
    ⟨_, rfl⟩
  have hδ0 : ∀ j, 0 ≤ δ j := fun j => by
    rw [hδ]
    dsimp only
    split_ifs <;> positivity
  have hδin : ∀ j ∈ Finset.Ico 1 (n + 1), δ j = 1 / (j : ℝ) / H := fun j hj => by
    rw [Finset.mem_Ico] at hj
    rw [hδ]
    dsimp only
    rw [ite_eq_left ⟨hj.1, by omega⟩, div_div]
  have hδout : ∀ j, j ∉ Finset.Ico 1 (n + 1) → δ j = 0 := fun j hj => by
    rw [Finset.mem_Ico] at hj
    rw [hδ]
    dsimp only
    rw [ite_eq_right (by omega)]
  obtain ⟨ψ, hψ⟩ : ∃ ψ : ℕ → ℝ, ψ = fun j => ∑ i ∈ Finset.Ico j (n + 1), δ i := ⟨_, rfl⟩
  have hdiff : ∀ j, ψ j - ψ (j + 1) = δ j := fun j => by
    rw [hψ]
    dsimp only
    by_cases hj : j < n + 1
    · rw [Finset.sum_eq_sum_Ico_succ_bot hj]
      ring
    · rw [Finset.Ico_eq_empty_of_le (by omega), Finset.Ico_eq_empty_of_le (by omega),
        hδout j (by rw [Finset.mem_Ico]; omega)]
      simp
  have hψ1 : ψ 1 = 1 := by
    rw [hψ]
    dsimp only
    rw [Finset.sum_congr rfl hδin, ← Finset.sum_div, ← hH, div_self hHpos.ne']
  have hψ0 : ψ 0 = 1 := by
    have := hdiff 0
    rw [hδout 0 (by simp), hψ1] at this
    linarith
  refine ⟨ψ, hψ0, hψ1, fun j => ⟨?_, ?_⟩, fun j hj => ?_, ?_⟩
  · rw [hψ]
    exact Finset.sum_nonneg fun i _ => hδ0 i
  · rw [← hψ0, hψ]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.Ico_subset_Ico (Nat.zero_le _) le_rfl) fun i _ _ => hδ0 i
  · rw [hψ]
    dsimp only
    rw [Finset.Ico_eq_empty_of_le hj, Finset.sum_empty]
  · intro ι _ d K hK
    calc ∑ i, (ψ (d i) - ψ (d i + 1)) ^ 2
        = ∑ i, ∑ m ∈ Finset.Ico 1 (n + 1), if d i = m then δ m ^ 2 else 0 := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [hdiff, Finset.sum_ite_eq]
          split_ifs with h
          · rfl
          · rw [hδout _ h]
            ring
      _ = ∑ m ∈ Finset.Ico 1 (n + 1), ∑ i, if d i = m then δ m ^ 2 else 0 := Finset.sum_comm
      _ = ∑ m ∈ Finset.Ico 1 (n + 1),
            ((Finset.univ.filter fun i => d i = m).card : ℝ) * δ m ^ 2 := by
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ m ∈ Finset.Ico 1 (n + 1), K * m * δ m ^ 2 :=
          Finset.sum_le_sum fun m hm =>
            mul_le_mul_of_nonneg_right (hK m (Finset.mem_Ico.1 hm).1) (sq_nonneg _)
      _ = ∑ m ∈ Finset.Ico 1 (n + 1), K / H ^ 2 * (1 / (m : ℝ)) := by
          refine Finset.sum_congr rfl fun m hm => ?_
          have : (1 : ℝ) ≤ m := by exact_mod_cast (Finset.mem_Ico.1 hm).1
          rw [hδin m hm]
          field_simp
      _ = K / H := by
          rw [← Finset.mul_sum, ← hH]
          field_simp

/-- For `|x − y| ≤ 1`, `(ψ x − ψ y)²` is at most the squared increments at `x` and `x − 1`. -/
private theorem form_pair_step (ψ : ℕ → ℝ) {x y : ℕ} (h1 : x ≤ y + 1) (h2 : y ≤ x + 1) :
    (ψ x - ψ y) ^ 2 ≤ (ψ x - ψ (x + 1)) ^ 2 + (ψ (x - 1) - ψ (x - 1 + 1)) ^ 2 := by
  rcases (by omega : y = x + 1 ∨ y = x ∨ x = y + 1) with rfl | rfl | rfl
  · nlinarith [sq_nonneg (ψ (x - 1) - ψ (x - 1 + 1))]
  · nlinarith [sq_nonneg (ψ y - ψ (y + 1)), sq_nonneg (ψ (y - 1) - ψ (y - 1 + 1))]
  · rw [Nat.add_sub_cancel]
    nlinarith [sq_nonneg (ψ (y + 1) - ψ (y + 1 + 1))]

/-! ### Energies and forms -/

/-- `𝓔_S(f) ≥ 0` for nonnegative data. -/
private theorem form_pairEnergy_nonneg (sd : SpatialData l) (hc : ∀ a, 0 < sd.c a)
    (hD : ∀ a b, 0 ≤ sd.D a b) (S : Finset (Site l)) (f : Site l → ℝ) :
    0 ≤ pairEnergy sd S f := by
  unfold pairEnergy SpatialData.P
  refine div_nonneg (Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => ?_) zero_le_two
  have := hc a
  have := hc b
  have := hD a b
  positivity

/-- `𝒟_c(f) ≥ 0` for `c ≥ 0`. -/
private theorem form_form_nonneg (G : CellGrid l) (c : Site l → ℝ) (hc : ∀ a, 0 ≤ c a)
    (f : Site l → ℝ) : 0 ≤ G.form c f := by
  unfold CellGrid.form
  refine add_nonneg (Finset.sum_nonneg fun a _ => mul_nonneg (hc a) (sq_nonneg _))
    (Finset.sum_nonneg fun I _ => Finset.sum_nonneg fun I' _ => ?_)
  split_ifs <;> positivity

/-- `𝒟_c(f)` is at least the variance part plus `(f_J − f_{J'})²` for `J' = J` or `J ∼ J'`. -/
private theorem form_form_ge (G : CellGrid l) (c f : Site l → ℝ) (J J' : Fin G.k₁ × Fin G.k₂)
    (hJ : J' = J ∨ G.Adj J J') :
    (∑ a, c a * (f a - G.cellMean c f (G.cell a)) ^ 2) +
      (G.cellMean c f J - G.cellMean c f J') ^ 2 ≤ G.form c f := by
  unfold CellGrid.form
  refine add_le_add_right ?_ _
  rcases hJ with rfl | hA
  · rw [sub_self, sq, mul_zero]
    exact Finset.sum_nonneg fun K _ => Finset.sum_nonneg fun K' _ => by
      split_ifs <;> positivity
  · refine le_trans ?_ (Finset.single_le_sum (fun K _ => Finset.sum_nonneg fun K' _ => by
      split_ifs <;> positivity) (Finset.mem_univ J))
    refine le_trans ?_ (Finset.single_le_sum (fun K' _ => by
      split_ifs <;> positivity) (Finset.mem_univ J'))
    rw [ite_eq_left hA]

/-- The cell mean of a field constant on cells is its value. -/
private theorem form_cellMean_const (G : CellGrid l) (c φ : Site l → ℝ)
    (u : Fin G.k₁ × Fin G.k₂ → ℝ) (hφ : ∀ a, φ a = u (G.cell a)) (J : Fin G.k₁ × Fin G.k₂)
    (hJ : G.cellMass c J ≠ 0) : G.cellMean c φ J = u J := by
  unfold CellGrid.cellMean
  rw [div_eq_iff hJ, CellGrid.cellMass, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  split_ifs with h
  · rw [hφ, h]
    ring
  · ring

/-- On a cyclically ordered grid, the cutoff `ψ(dist_grid(·, I))` has `𝒟_c ≤ 1024 / H` when the
squared increments of `ψ` along layerings with at most `K m` cells in layer `m` sum to at most
`K / H`. -/
private theorem form_cutoff_form (G : CellGrid l) (c : Site l → ℝ)
    (hmass : ∀ J, G.cellMass c J ≠ 0)
    (hox : ∀ t : ZMod l, (G.cx (t + 1)).val = (G.cx t).val ∨
      (G.cx (t + 1)).val = ((G.cx t).val + 1) % G.k₁)
    (hoy : ∀ t : ZMod l, (G.cy (t + 1)).val = (G.cy t).val ∨
      (G.cy (t + 1)).val = ((G.cy t).val + 1) % G.k₂)
    (ψ : ℕ → ℝ) (H : ℝ)
    (hL : ∀ (d : Fin G.k₁ × Fin G.k₂ → ℕ) (K : ℝ),
      (∀ m, 1 ≤ m → ((Finset.univ.filter fun J => d J = m).card : ℝ) ≤ K * m) →
        ∑ J, (ψ (d J) - ψ (d J + 1)) ^ 2 ≤ K / H)
    (I : Fin G.k₁ × Fin G.k₂) (φ : Site l → ℝ) (hφ : ∀ a, φ a = ψ (cellDist G (G.cell a) I)) :
    G.form c φ ≤ 1024 / H := by
  obtain ⟨d, hd⟩ : ∃ d : Fin G.k₁ × Fin G.k₂ → ℕ, d = fun J => cellDist G J I := ⟨_, rfl⟩
  have hφ' : ∀ a, φ a = (fun J => ψ (d J)) (G.cell a) := fun a => by rw [hφ, hd]
  have hmean : ∀ J, G.cellMean c φ J = ψ (d J) := fun J =>
    form_cellMean_const G c φ (fun J => ψ (d J)) hφ' J (hmass J)
  obtain ⟨W, hW⟩ : ∃ W : Fin G.k₁ × Fin G.k₂ → ℝ,
      W = fun J => (ψ (d J) - ψ (d J + 1)) ^ 2 + (ψ (d J - 1) - ψ (d J - 1 + 1)) ^ 2 :=
    ⟨_, rfl⟩
  have hW0 : ∀ J, 0 ≤ W J := fun J => by rw [hW]; positivity
  have hstep : ∀ J J', G.Adj J J' → (ψ (d J) - ψ (d J')) ^ 2 ≤ W J := fun J J' hA => by
    have h1 := form_adj_cellDist G hox hoy hA
    have t1 := form_cellDist_triangle G J J' I
    have t2 := form_cellDist_triangle G J' J I
    rw [form_cellDist_comm G J' J] at t2
    rw [hW]
    exact form_pair_step ψ (by rw [hd]; dsimp only; omega) (by rw [hd]; dsimp only; omega)
  have hK1 : ∀ m, 1 ≤ m → ((Finset.univ.filter fun J => d J = m).card : ℝ) ≤ 32 * m :=
    fun m hm => by
      have := form_card_layer G I m hm
      rw [hd]
      have h' : ((Finset.univ.filter fun J => cellDist G J I = m).card : ℝ) ≤ 16 * m := by
        exact_mod_cast this
      have : (0 : ℝ) ≤ m := m.cast_nonneg
      linarith
  have hK2 : ∀ m, 1 ≤ m → ((Finset.univ.filter fun J => d J - 1 = m).card : ℝ) ≤ 32 * m :=
    fun m hm => by
      have e : (Finset.univ.filter fun J => d J - 1 = m) =
          Finset.univ.filter fun J => cellDist G J I = m + 1 :=
        Finset.filter_congr fun J _ => by rw [hd]; dsimp only; omega
      rw [e]
      have := form_card_layer G I (m + 1) (by omega)
      have h' : ((Finset.univ.filter fun J => cellDist G J I = m + 1).card : ℝ) ≤
          16 * ((m : ℝ) + 1) := by exact_mod_cast this
      have : (1 : ℝ) ≤ m := by exact_mod_cast hm
      linarith
  have hS1 := hL d 32 hK1
  have hS2 := hL (fun J => d J - 1) 32 hK2
  unfold CellGrid.form
  simp only [hmean, hφ']
  simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    Finset.sum_const_zero, zero_add]
  calc _ ≤ ∑ J, ∑ J', (if cellDist G J J' ≤ 1 then W J else 0) :=
        Finset.sum_le_sum fun J _ => Finset.sum_le_sum fun J' _ => by
          split_ifs with hA hD
          · exact hstep J J' hA
          · exact absurd (form_adj_cellDist G hox hoy hA) hD
          · exact hW0 J
          · exact le_rfl
    _ = ∑ J, ((Finset.univ.filter fun J' => cellDist G J J' ≤ 1).card : ℝ) * W J := by
        refine Finset.sum_congr rfl fun J _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ J, 16 * W J := Finset.sum_le_sum fun J _ =>
        mul_le_mul_of_nonneg_right (by exact_mod_cast form_card_nbr G J) (hW0 J)
    _ = 16 * ((∑ J, (ψ (d J) - ψ (d J + 1)) ^ 2) +
          ∑ J, (ψ (d J - 1) - ψ (d J - 1 + 1)) ^ 2) := by
        rw [← Finset.sum_add_distrib, Finset.mul_sum, hW]
    _ ≤ 16 * (32 / H + 32 / H) := by gcongr
    _ = 1024 / H := by ring

/-- The pointwise split of the energy of `φg`: `(φ_a g_a − φ_b g_b)² ≤ 2(φ_a − φ_b)² +
2(f_a − f_b)²/b²`, where the second term is kept only when `a` and `b` lie in the ball, given that
`φ` vanishes outside it and `g` is `1/b`-Lipschitz in `f`. -/
private theorem form_split_pt {w pa pb ga gb fa fb b : ℝ} (hw : 0 ≤ w)
    (hga : 0 ≤ ga ∧ ga ≤ 1) (hgb : 0 ≤ gb ∧ gb ≤ 1) (hpa : 0 ≤ pa ∧ pa ≤ 1)
    (hpb : 0 ≤ pb ∧ pb ≤ 1) (hlip : (ga - gb) ^ 2 ≤ (fa - fb) ^ 2 / b ^ 2) {P Q : Prop}
    [Decidable P] [Decidable Q] (hP : ¬P → pa = 0) (hQ : ¬Q → pb = 0) :
    w * (pa * ga - pb * gb) ^ 2 ≤
      2 * (w * (pa - pb) ^ 2) + 2 * ((if P then (if Q then w * (fa - fb) ^ 2 else 0) else 0) /
        b ^ 2) := by
  obtain ⟨g0, g1⟩ := hga
  obtain ⟨g0', g1'⟩ := hgb
  obtain ⟨p0, p1⟩ := hpa
  obtain ⟨p0', p1'⟩ := hpb
  by_cases qa : P
  · by_cases qa' : Q
    · rw [ite_eq_left qa, ite_eq_left qa']
      have h5 : ga ^ 2 * (pa - pb) ^ 2 ≤ (pa - pb) ^ 2 := by
        have : ga ^ 2 ≤ 1 := by nlinarith
        nlinarith [sq_nonneg (pa - pb)]
      have h6 : pb ^ 2 * (ga - gb) ^ 2 ≤ (ga - gb) ^ 2 := by
        have : pb ^ 2 ≤ 1 := by nlinarith
        nlinarith [sq_nonneg (ga - gb)]
      have e1 : (pa * ga - pb * gb) ^ 2 ≤ 2 * (pa - pb) ^ 2 + 2 * ((fa - fb) ^ 2 / b ^ 2) := by
        nlinarith [sq_nonneg (ga * (pa - pb) - pb * (ga - gb))]
      have := mul_le_mul_of_nonneg_left e1 hw
      refine this.trans (le_of_eq ?_)
      ring
    · rw [ite_eq_left qa, ite_eq_right qa', zero_div, mul_zero, add_zero, hQ qa']
      have : (pa * ga - 0 * gb) ^ 2 ≤ 2 * (pa - 0) ^ 2 := by
        have h7 : ga ^ 2 ≤ 1 := by nlinarith
        have := mul_le_mul_of_nonneg_left h7 (sq_nonneg pa)
        nlinarith [sq_nonneg pa]
      nlinarith [mul_le_mul_of_nonneg_left this hw]
  · rw [ite_eq_right qa, zero_div, mul_zero, add_zero, hP qa]
    have : (0 * ga - pb * gb) ^ 2 ≤ 2 * (0 - pb) ^ 2 := by
      have h7 : gb ^ 2 ≤ 1 := by nlinarith
      have := mul_le_mul_of_nonneg_left h7 (sq_nonneg pb)
      nlinarith [sq_nonneg pb]
    nlinarith [mul_le_mul_of_nonneg_left this hw]

/-! ### The clip -/

/-- (17.7) on one torus with explicit constants: on a cyclically ordered grid, if both tails
have mass at least `κ ∈ (0, 1]` and `∑_{m=1}^n 1/m ≥ 12288 max(a₊, 0)/(a₋ κ)`, then
`(u_{I'} − l_I)_+² ≤ (12/(a₋ κ)) 𝓔_{B_{3(n+1)}(I)}(f)`. -/
private theorem form_clip_core (sd : SpatialData l) (G : CellGrid l) (am ap κ : ℝ) (ham : 0 < am)
    (hκ : 0 < κ) (hκ1 : κ ≤ 1) (n : ℕ) (hn : 1 ≤ n)
    (hH : 12288 * max ap 0 / (am * κ) ≤ ∑ m ∈ Finset.Ico 1 (n + 1), 1 / (m : ℝ))
    (hc : ∀ a, 0 < sd.c a) (hD : ∀ a b, 0 ≤ sd.D a b)
    (hox : ∀ t : ZMod l, (G.cx (t + 1)).val = (G.cx t).val ∨
      (G.cx (t + 1)).val = ((G.cx t).val + 1) % G.k₁)
    (hoy : ∀ t : ZMod l, (G.cy (t + 1)).val = (G.cy t).val ∨
      (G.cy (t + 1)).val = ((G.cy t).val + 1) % G.k₂)
    (hmass : ∀ J, 0 < G.cellMass sd.c J) (hFE : FormEquiv sd G am ap)
    (f : Site l → ℝ) (I I' : Fin G.k₁ × Fin G.k₂) (lo hi : ℝ) (hII' : I' = I ∨ G.Adj I I')
    (htl : κ ≤ tailLe G sd.c f I lo) (htg : κ ≤ tailGe G sd.c f I' hi) :
    max (hi - lo) 0 ^ 2 ≤ 12 / (am * κ) * pairEnergy sd (cellBall G (3 * (n + 1)) I) f := by
  obtain ⟨ψ, hψ0, hψ1, hψb, hψz, hψL⟩ := form_cutoff_seq n hn
  obtain ⟨H, hHdef⟩ : ∃ H : ℝ, H = ∑ m ∈ Finset.Ico 1 (n + 1), 1 / (m : ℝ) := ⟨_, rfl⟩
  rw [← hHdef] at hH hψL
  have hHpos : 0 < H := by
    rw [hHdef]
    refine Finset.sum_pos (fun m hm => ?_) ⟨1, by simp; omega⟩
    have : (1 : ℝ) ≤ m := by exact_mod_cast (Finset.mem_Ico.1 hm).1
    positivity
  have hEnn := form_pairEnergy_nonneg sd hc hD
  have hC : 0 < 12 / (am * κ) := by positivity
  rcases le_or_gt (hi - lo) 0 with hb | hb
  · rw [max_eq_right hb]
    have := hEnn (cellBall G (3 * (n + 1)) I) f
    have := mul_nonneg hC.le this
    simpa using this
  rw [max_eq_left hb.le]
  obtain ⟨b, hbdef⟩ : ∃ b : ℝ, b = hi - lo := ⟨_, rfl⟩
  rw [← hbdef]
  rw [← hbdef] at hb
  obtain ⟨g, hg⟩ : ∃ g : Site l → ℝ, g = fun a => max 0 (min 1 ((f a - lo) / b)) := ⟨_, rfl⟩
  obtain ⟨φ, hφ⟩ : ∃ φ : Site l → ℝ, φ = fun a => ψ (cellDist G (G.cell a) I) := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u : Site l → ℝ, u = fun a => φ a * g a := ⟨_, rfl⟩
  have hg01 : ∀ a, 0 ≤ g a ∧ g a ≤ 1 := fun a => by
    rw [hg]
    exact ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hglo : ∀ a, f a ≤ lo → g a = 0 := fun a ha => by
    rw [hg]
    have : (f a - lo) / b ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hb.le
    exact max_eq_left ((min_le_right _ _).trans this)
  have hghi : ∀ a, hi ≤ f a → g a = 1 := fun a ha => by
    rw [hg]
    have : 1 ≤ (f a - lo) / b := by rw [le_div_iff₀ hb]; linarith
    dsimp only
    rw [min_eq_left this, max_eq_right zero_le_one]
  have hglip : ∀ a a', (g a - g a') ^ 2 ≤ (f a - f a') ^ 2 / b ^ 2 := fun a a' => by
    have key : ∀ x y : ℝ, (max 0 (min 1 x) - max 0 (min 1 y)) ^ 2 ≤ (x - y) ^ 2 := by
      intro x y
      simp only [max_def, min_def]
      split_ifs <;> nlinarith
    rw [hg]
    refine (key _ _).trans (le_of_eq ?_)
    rw [← sub_div, div_pow]
    congr 1
    ring
  have hφ01 : ∀ a, 0 ≤ φ a ∧ φ a ≤ 1 := fun a => by rw [hφ]; exact hψb _
  have hφ1 : ∀ a, cellDist G (G.cell a) I ≤ 1 → φ a = 1 := fun a ha => by
    rw [hφ]
    dsimp only
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 ha with h | h
    · rw [h, hψ0]
    · rw [h, hψ1]
  have hφI : ∀ a, G.cell a = I → φ a = 1 := fun a ha =>
    hφ1 a (by rw [ha, form_cellDist_self]; exact zero_le_one)
  have hI'I : cellDist G I' I ≤ 1 := by
    rcases hII' with h | h
    · rw [h, form_cellDist_self]
      exact zero_le_one
    · rw [form_cellDist_comm]
      exact form_adj_cellDist G hox hoy h
  have hφI' : ∀ a, G.cell a = I' → φ a = 1 := fun a ha => hφ1 a (by rw [ha]; exact hI'I)
  have hφout : ∀ a, ¬cellDist G (G.cell a) I ≤ 3 * (n + 1) → φ a = 0 := fun a ha => by
    rw [hφ]
    exact hψz _ (by omega)
  -- the lower bound `𝒟_c(φg) ≥ κ/3`
  have hlow : κ / 3 ≤ G.form sd.c u := by
    obtain ⟨x, hx⟩ : ∃ x, x = G.cellMean sd.c u I := ⟨_, rfl⟩
    obtain ⟨y, hy⟩ : ∃ y, y = G.cellMean sd.c u I' := ⟨_, rfl⟩
    have hV : tailLe G sd.c f I lo * x ^ 2 + tailGe G sd.c f I' hi * (1 - y) ^ 2 ≤
        ∑ a, sd.c a * (u a - G.cellMean sd.c u (G.cell a)) ^ 2 := by
      unfold tailLe tailGe
      rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun a _ => ?_
      have hca := (hc a).le
      by_cases p1 : G.cell a = I ∧ f a ≤ lo
      · have p2 : ¬(G.cell a = I' ∧ hi ≤ f a) := fun p2 => by linarith [p1.2, p2.2]
        rw [ite_eq_left p1, ite_eq_right p2, zero_mul, add_zero]
        have : u a = 0 := by rw [hu]; dsimp only; rw [hglo a p1.2, mul_zero]
        rw [this, p1.1, ← hx]
        exact le_of_eq (by ring)
      · rw [ite_eq_right p1, zero_mul, zero_add]
        by_cases p2 : G.cell a = I' ∧ hi ≤ f a
        · rw [ite_eq_left p2]
          have : u a = 1 := by rw [hu]; dsimp only; rw [hφI' a p2.1, hghi a p2.2, mul_one]
          rw [this, p2.1, ← hy]
        · rw [ite_eq_right p2, zero_mul]
          exact mul_nonneg hca (sq_nonneg _)
    have hF := form_form_ge G sd.c u I I' hII'
    rw [← hx, ← hy] at hF
    have h1 : κ * x ^ 2 ≤ tailLe G sd.c f I lo * x ^ 2 :=
      mul_le_mul_of_nonneg_right htl (sq_nonneg _)
    have h2 : κ * (1 - y) ^ 2 ≤ tailGe G sd.c f I' hi * (1 - y) ^ 2 :=
      mul_le_mul_of_nonneg_right htg (sq_nonneg _)
    have h3 : κ * (x - y) ^ 2 ≤ (x - y) ^ 2 := by nlinarith [sq_nonneg (x - y)]
    nlinarith [sq_nonneg (x - (1 - y)), sq_nonneg (x - (y - x)), sq_nonneg ((1 - y) - (y - x))]
  -- the cutoff energy
  have hformφ : G.form sd.c φ ≤ 1024 / H :=
    form_cutoff_form G sd.c (fun J => (hmass J).ne') hox hoy ψ H (fun d K hK => hψL d K hK) I φ
      (fun a => by rw [hφ])
  have hformφ0 : 0 ≤ G.form sd.c φ := form_form_nonneg G sd.c (fun a => (hc a).le) φ
  -- the energy of `φg`
  have hsplit : pairEnergy sd Finset.univ u ≤
      2 * pairEnergy sd Finset.univ φ +
        2 * (pairEnergy sd (cellBall G (3 * (n + 1)) I) f / b ^ 2) := by
    obtain ⟨q, hq⟩ : ∃ q : Site l → Prop, q = fun a => cellDist G (G.cell a) I ≤ 3 * (n + 1) :=
      ⟨_, rfl⟩
    have hqd : DecidablePred q := fun a => by rw [hq]; infer_instance
    have hB : ∀ F : Site l → Site l → ℝ,
        ∑ a ∈ cellBall G (3 * (n + 1)) I, ∑ a' ∈ cellBall G (3 * (n + 1)) I, F a a' =
          ∑ a, ∑ a', (if q a then (if q a' then F a a' else 0) else 0) := fun F => by
      rw [cellBall, Finset.sum_filter]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_filter]
      by_cases ha : q a
      · rw [ite_eq_left (by rw [hq] at ha; exact ha)]
        refine Finset.sum_congr rfl fun a' _ => ?_
        rw [ite_eq_left ha]
        by_cases ha' : q a'
        · rw [ite_eq_left (by rw [hq] at ha'; exact ha'), ite_eq_left ha']
        · rw [ite_eq_right (by rw [hq] at ha'; exact ha'), ite_eq_right ha']
      · rw [ite_eq_right (by rw [hq] at ha; exact ha)]
        simp only [ite_eq_right ha, Finset.sum_const_zero]
    have key : ∀ a a', sd.c a * sd.P a a' * (u a - u a') ^ 2 ≤
        2 * (sd.c a * sd.P a a' * (φ a - φ a') ^ 2) +
          2 * ((if q a then (if q a' then sd.c a * sd.P a a' * (f a - f a') ^ 2 else 0)
            else 0) / b ^ 2) := fun a a' => by
      have hw : 0 ≤ sd.c a * sd.P a a' := by
        unfold SpatialData.P
        have := hc a
        have := hc a'
        have := hD a a'
        positivity
      have hua : u a - u a' = φ a * g a - φ a' * g a' := by rw [hu]
      rw [hua]
      exact form_split_pt hw (hg01 a) (hg01 a') (hφ01 a) (hφ01 a') (hglip a a')
        (fun h => hφout a (by rw [hq] at h; exact h))
        (fun h => hφout a' (by rw [hq] at h; exact h))
    unfold pairEnergy
    rw [hB]
    calc (∑ a ∈ Finset.univ, ∑ a' ∈ Finset.univ, sd.c a * sd.P a a' * (u a - u a') ^ 2) / 2
        ≤ (∑ a, ∑ a', (2 * (sd.c a * sd.P a a' * (φ a - φ a') ^ 2) +
          2 * ((if q a then (if q a' then sd.c a * sd.P a a' * (f a - f a') ^ 2 else 0)
            else 0) / b ^ 2))) / 2 := by
          gcongr with a _ a' _
          exact key a a'
      _ = _ := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div]
          ring
  -- combination
  have h1 : pairEnergy sd Finset.univ φ ≤ max ap 0 * (1024 / H) :=
    (hFE φ).2.trans (mul_le_mul (le_max_left _ _) hformφ hformφ0 (le_max_right _ _))
  have h2 : 2 * (max ap 0 * (1024 / H)) ≤ am * κ / 6 := by
    rw [div_le_iff₀ (by positivity)] at hH
    rw [show 2 * (max ap 0 * (1024 / H)) = 2048 * max ap 0 / H by ring, div_le_iff₀ hHpos]
    nlinarith
  have h3 : am * (κ / 3) ≤ am * G.form sd.c u := mul_le_mul_of_nonneg_left hlow ham.le
  have h4 := (hFE u).1
  have h5 : am * κ / 6 ≤ 2 * (pairEnergy sd (cellBall G (3 * (n + 1)) I) f / b ^ 2) := by
    linarith
  have hb2 : 0 < b ^ 2 := by positivity
  rw [mul_div_assoc', le_div_iff₀ hb2] at h5
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  nlinarith

omit [NeZero l] in
/-- (17.7) on one torus with (17.3): for `α > 0` there are `r ≥ 2` and `C` such
that `(u_{I'} − l_I)_+² ≤ C 𝓔_{B_{3r}(I)}(f)` for `I' = I` or `I' ∼ I`, on a cyclically
ordered grid, whenever `f ≤ l_I` on mass
at least `α c(I)` of `I` and `f ≥ u_{I'}` on mass at least `α c(I')` of `I'`. -/
theorem clip (am ap J₀ J₆₀ CV mlo mhi α : ℝ) (ham : 0 < am) (hm : 0 < mlo ∧ mlo ≤ mhi)
    (hα : 0 < α) :
    ∃ r : ℕ, 2 ≤ r ∧ ∃ C : ℝ, 0 < C ∧
      ∀ (l : ℕ) [NeZero l] (sd : SpatialData l) (G : CellGrid l) (ℓ : ℝ),
        sd.IsMarkov → 1 ≤ ℓ → G.Comparable (1 / 3) 1 ℓ →
        (∀ t : ZMod l, (G.cx (t + 1)).val = (G.cx t).val ∨
          (G.cx (t + 1)).val = ((G.cx t).val + 1) % G.k₁) →
        (∀ t : ZMod l, (G.cy (t + 1)).val = (G.cy t).val ∨
          (G.cy (t + 1)).val = ((G.cy t).val + 1) % G.k₂) →
        (∀ I, mlo ≤ G.cellMass sd.c I ∧ G.cellMass sd.c I ≤ mhi) →
        FormEquiv sd G am ap → sd.Jmom ℓ 0 ≤ J₀ → sd.Jmom ℓ 60 ≤ J₆₀ → BallMassLe sd ℓ CV →
        ∀ (f : Site l → ℝ) (I I' : Fin G.k₁ × Fin G.k₂) (lo hi : ℝ), (I' = I ∨ G.Adj I I') →
          α * G.cellMass sd.c I ≤ tailLe G sd.c f I lo →
          α * G.cellMass sd.c I' ≤ tailGe G sd.c f I' hi →
          max (hi - lo) 0 ^ 2 ≤ C * pairEnergy sd (cellBall G (3 * r) I) f := by
  obtain ⟨κ, hκdef⟩ : ∃ κ : ℝ, κ = min (α * mlo) 1 := ⟨_, rfl⟩
  have hκ : 0 < κ := hκdef ▸ lt_min (mul_pos hα hm.1) one_pos
  have hκ1 : κ ≤ 1 := hκdef ▸ min_le_right _ _
  have hκα : κ ≤ α * mlo := hκdef ▸ min_le_left _ _
  obtain ⟨n, hn, hn1⟩ := ((Real.tendsto_sum_range_one_div_nat_succ_atTop.eventually_ge_atTop
    (12288 * max ap 0 / (am * κ))).and (Filter.eventually_ge_atTop 1)).exists
  have hH : 12288 * max ap 0 / (am * κ) ≤ ∑ m ∈ Finset.Ico 1 (n + 1), 1 / (m : ℝ) := by
    rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
    refine hn.trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_))
    push_cast
    ring
  refine ⟨n + 1, by omega, 12 / (am * κ), by positivity, ?_⟩
  intro l _ sd G ℓ hM _ _ hox hoy hmass hFE _ _ _ f I I' lo hi hII' htl htg
  obtain ⟨hc, -, hD, -⟩ := hM
  have hlow : ∀ J, κ ≤ α * G.cellMass sd.c J := fun J =>
    hκα.trans (mul_le_mul_of_nonneg_left (hmass J).1 hα.le)
  exact form_clip_core sd G am ap κ ham hκ hκ1 n hn1 hH hc hD hox hoy
    (fun J => hm.1.trans_le (hmass J).1) hFE f I I' lo hi hII' ((hlow I).trans htl)
    ((hlow I').trans htg)


end Anderson2D.Host
