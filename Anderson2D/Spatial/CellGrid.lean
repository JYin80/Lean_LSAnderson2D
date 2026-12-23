module

public import Anderson2D.Flow.Response

/-!
# Node data and cell grids of the spatial comparison

The node data `(c, D)` with the Markov kernel `P_ab = D_ab c(b)`, its Laplacian, energy and
moments; the product grids of cyclic arcs comparable to a length `ℓ`, with cell masses and means,
the neighbour form `𝒟_c`, the norm `B²` and the oscillation `Ω²`; and the change of grid (§6.1.3).
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D.Flow

noncomputable section

namespace Anderson2D.Spatial

variable {l : ℕ} [NeZero l]

/-- Node data of §6.1.3: masses `c` and the density `D`, with `P_ab = D_ab c(b)`. -/
structure SpatialData (l : ℕ) [NeZero l] where
  /-- The masses `c(a)`. -/
  c : Site l → ℝ
  /-- The density `D_ab`. -/
  D : Matrix (Site l) (Site l) ℝ

namespace SpatialData

variable (d : SpatialData l)

/-- `c > 0`, `D` symmetric and nonnegative, `P_ab = D_ab c(b)` Markov (§6.1.3). -/
def IsMarkov : Prop :=
  (∀ a, 0 < d.c a) ∧ d.Dᵀ = d.D ∧ (∀ a b, 0 ≤ d.D a b) ∧ ∀ a, ∑ b, d.D a b * d.c b = 1

/-- `P_ab = D_ab c(b)`. -/
def P (a b : Site l) : ℝ := d.D a b * d.c b

/-- `𝓛 = Γ(I − P)`, entrywise `c(a)δ_ab − c(a)D_ab c(b)`. -/
def Lap : Matrix (Site l) (Site l) ℝ := diagonal d.c - of fun a b => d.c a * d.D a b * d.c b

/-- `Γ⁻¹`, the diagonal matrix of `1/c`. -/
def Ginv : Matrix (Site l) (Site l) ℝ := diagonal fun a => 1 / d.c a

/-- The energy `E(f) = fᵀ𝓛f`. -/
def energy (f : Site l → ℝ) : ℝ := f ⬝ᵥ (d.Lap *ᵥ f)

/-- `‖f‖² = ∑_a c(a) f_a²`. -/
def sqNorm (f : Site l → ℝ) : ℝ := ∑ a, d.c a * f a ^ 2

/-- `V_a(f) = ∑_b P_ab (f_a − f_b)²` (§6.2.4). -/
def varAt (f : Site l → ℝ) (a : Site l) : ℝ := ∑ b, d.P a b * (f a - f b) ^ 2

/-- `ρ_ab = dist(a, b)/ℓ`. -/
def rho (ℓ : ℝ) (a b : Site l) : ℝ := (torusDist a b : ℝ) / ℓ

/-- `J_j = sup_a ∑_b c(b) ρ_ab^{2j} D_ab²`. -/
def Jmom (ℓ : ℝ) (j : ℕ) : ℝ := ⨆ a, ∑ b, d.c b * rho ℓ a b ^ (2 * j) * d.D a b ^ 2

end SpatialData

/-- The node data `(c, D)` of a frozen response state, (5.9). -/
def SpatialData.ofResp (r : RespData l) : SpatialData l := ⟨r.mass, of r.D⟩

/-- `ℓ_s = 𝔪 e^{s/2}` (§6.1.3). -/
def ellAt (m s : ℝ) : ℝ := m * Real.exp (s / 2)

/-- A product grid of cyclic intervals: `cx`, `cy` give the interval of each coordinate. -/
structure CellGrid (l : ℕ) where
  /-- The number of intervals in the first direction. -/
  k₁ : ℕ
  /-- The number of intervals in the second direction. -/
  k₂ : ℕ
  /-- The interval of the first coordinate. -/
  cx : ZMod l → Fin k₁
  /-- The interval of the second coordinate. -/
  cy : ZMod l → Fin k₂

/-- The grid with one cell. -/
def CellGrid.single (l : ℕ) : CellGrid l := ⟨1, 1, fun _ => 0, fun _ => 0⟩

/-- Each interval of `cz` is a cyclic arc `{a, a + 1, …, a + len − 1}` with `0 < len ≤ L`,
`len ≤ κ₊ℓ`, and `κ₋ℓ ≤ len` unless the arc is the whole circle. -/
def ArcComparable {k : ℕ} (cz : ZMod l → Fin k) (κm κp ℓ : ℝ) : Prop :=
  ∀ i : Fin k, ∃ a : ZMod l, ∃ len : ℕ, 0 < len ∧ len ≤ l ∧ (∀ t, cz t = i ↔ (t - a).val < len) ∧
    (κm * ℓ ≤ len ∨ len = l) ∧ (len : ℝ) ≤ κp * ℓ

namespace CellGrid

variable (G : CellGrid l)

/-- The cell `I = (cx a₁, cy a₂)` of a site. -/
def cell (a : Site l) : Fin G.k₁ × Fin G.k₂ := (G.cx a.1, G.cy a.2)

/-- A product grid comparable to `ℓ` (§6.1.3). -/
def Comparable (κm κp ℓ : ℝ) : Prop := ArcComparable G.cx κm κp ℓ ∧ ArcComparable G.cy κm κp ℓ

/-- The mass `c(I)` of a cell. -/
def cellMass (c : Site l → ℝ) (I : Fin G.k₁ × Fin G.k₂) : ℝ :=
  ∑ a, if G.cell a = I then c a else 0

/-- The `c`-mean `f_I` of a field on a cell. -/
def cellMean (c f : Site l → ℝ) (I : Fin G.k₁ × Fin G.k₂) : ℝ :=
  (∑ a, if G.cell a = I then c a * f a else 0) / G.cellMass c I

/-- Nearest grid neighbours: distinct cells holding two sites at distance one. -/
def Adj (I I' : Fin G.k₁ × Fin G.k₂) : Prop :=
  I ≠ I' ∧ ∃ a b, G.cell a = I ∧ G.cell b = I' ∧ torusDist a b = 1

open scoped Classical in
/-- `𝒟_c(f)`, the neighbour sum over ordered pairs. -/
def form (c f : Site l → ℝ) : ℝ :=
  (∑ a, c a * (f a - G.cellMean c f (G.cell a)) ^ 2) +
    ∑ I, ∑ I', if G.Adj I I' then (G.cellMean c f I - G.cellMean c f I') ^ 2 else 0

/-- `B(f)² = ∑_I (∑_{a ∈ I} c(a)|f_a|)²`. -/
def bnormSq (c f : Site l → ℝ) : ℝ :=
  ∑ I, (∑ a, if G.cell a = I then c a * |f a| else 0) ^ 2

/-- `Ω(u)² = ∑_I osc_I(u)²`. -/
def oscSq (u : Site l → ℝ) : ℝ :=
  ∑ I, (⨆ a : {a // G.cell a = I}, ⨆ b : {b // G.cell b = I}, (u a - u b)) ^ 2

end CellGrid

/-! ### Overlap, neighbours and chains of cyclic arcs -/

/-- The square of a finite sum is at most the number of terms times the sum of the squares. -/
private theorem cellGrid_sq_sum {α : Type*} (s : Finset α) (f : α → ℝ) :
    (∑ a ∈ s, f a) ^ 2 ≤ s.card * ∑ a ∈ s, f a ^ 2 := by
  simpa using Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) f

/-- The weighted mean splits the weighted squared distance to a constant. -/
private theorem cellGrid_mean_split {α : Type*} (s : Finset α) (c f : α → ℝ)
    (hW : ∑ a ∈ s, c a ≠ 0) (m : ℝ) :
    ∑ a ∈ s, c a * (f a - m) ^ 2 =
      (∑ a ∈ s, c a * (f a - (∑ b ∈ s, c b * f b) / ∑ b ∈ s, c b) ^ 2) +
        (∑ a ∈ s, c a) * ((∑ b ∈ s, c b * f b) / (∑ b ∈ s, c b) - m) ^ 2 := by
  obtain ⟨μ, hμ⟩ : ∃ μ, (∑ b ∈ s, c b * f b) / (∑ b ∈ s, c b) = μ := ⟨_, rfl⟩
  have h0 : ∑ a ∈ s, c a * (f a - μ) = 0 := by
    simp only [mul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← hμ, mul_div_cancel₀ _ hW, sub_self]
  have h1 : ∀ a, c a * (f a - m) ^ 2 =
      c a * (f a - μ) ^ 2 + 2 * (μ - m) * (c a * (f a - μ)) + c a * (μ - m) ^ 2 :=
    fun a => by ring
  rw [hμ, Finset.sum_congr rfl fun a _ => h1 a, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, h0, ← Finset.sum_mul]
  ring

/-- A cyclic arc meets at most `⌊κ₊/κ₋⌋ + 2` arcs of a second partition comparable to `ℓ`. -/
private theorem cellGrid_arc_overlap {k k' : ℕ} {cz : ZMod l → Fin k} {cz' : ZMod l → Fin k'}
    {κm κp ℓ : ℝ} (hκm : 0 < κm) (hℓ : 0 < ℓ) (h : ArcComparable cz κm κp ℓ)
    (h' : ArcComparable cz' κm κp ℓ) (i : Fin k) :
    (Finset.univ.filter fun j => ∃ t, cz t = i ∧ cz' t = j).card ≤ ⌊κp / κm⌋₊ + 2 := by
  obtain ⟨a, len, -, -, hmem, -, hup⟩ := h i
  choose b lb hlb0 hlbl hmem' hlow' _ using h'
  have hstart : ∀ j, cz' (b j) = j := fun j => (hmem' j _).2 (by simpa using hlb0 j)
  by_cases hfull : ∃ j₀, lb j₀ = l
  · obtain ⟨j₀, hj₀⟩ := hfull
    have hall : ∀ t, cz' t = j₀ := fun t => (hmem' j₀ t).2 (by rw [hj₀]; exact ZMod.val_lt _)
    have hsub : (Finset.univ.filter fun j => ∃ t, cz t = i ∧ cz' t = j) ⊆ {j₀} := fun j hj => by
      obtain ⟨t, -, ht⟩ := (Finset.mem_filter.1 hj).2
      rw [Finset.mem_singleton, ← ht, hall t]
    exact (Finset.card_le_card hsub).trans (by simp)
  · have hlow : ∀ j, κm * ℓ ≤ lb j := fun j => (hlow' j).resolve_right fun e => hfull ⟨j, e⟩
    obtain ⟨m, hm⟩ : ∃ m : ℕ, ⌈κm * ℓ⌉₊ = m := ⟨_, rfl⟩
    have hm0 : 0 < m := hm ▸ Nat.ceil_pos.2 (mul_pos hκm hℓ)
    have hmlb : ∀ j, m ≤ lb j := fun j => hm ▸ Nat.ceil_le.2 (hlow j)
    have hmle : κm * ℓ ≤ m := hm ▸ Nat.le_ceil _
    obtain ⟨T, hT⟩ : ∃ T, (Finset.univ.filter fun j => ∃ t, cz t = i ∧ cz' t = j).filter
        (fun j => (b j - a).val < len) = T := ⟨_, rfl⟩
    -- an arc meeting the arc `i` holds its starting point or starts inside it
    have hsub : (Finset.univ.filter fun j => ∃ t, cz t = i ∧ cz' t = j) ⊆ insert (cz' a) T := by
      intro j hj
      obtain ⟨t, hti, htj⟩ := (Finset.mem_filter.1 hj).2
      have hs : (t - a).val < len := (hmem t).1 hti
      have hr : (t - b j).val < lb j := (hmem' j t).1 htj
      rw [Finset.mem_insert, ← hT]
      rcases le_or_gt (t - b j).val (t - a).val with hle | hlt
      · refine Or.inr (Finset.mem_filter.2 ⟨hj, ?_⟩)
        have e : b j - a = (t - a) - (t - b j) := by ring
        rw [e, ZMod.val_sub hle]
        omega
      · refine Or.inl (((hmem' j a).2 ?_).symm)
        have e : a - b j = (t - b j) - (t - a) := by ring
        rw [e, ZMod.val_sub hlt.le]
        omega
    have hTlen : ∀ j ∈ T, (b j - a).val < len := fun j hj => by
      rw [← hT] at hj
      exact (Finset.mem_filter.1 hj).2
    -- the starting points are at distance at least `m` from each other
    have key : ∀ j j', (b j - a).val ≤ (b j' - a).val →
        (b j - a).val / m = (b j' - a).val / m → j = j' := by
      intro j j' hle e
      have hd : (b j' - a).val - (b j - a).val < m := by
        have h1 := Nat.div_add_mod (b j - a).val m
        have h2 := Nat.div_add_mod (b j' - a).val m
        have h3 := Nat.mod_lt (b j' - a).val hm0
        rw [e] at h1
        omega
      have hv : (b j' - b j).val < lb j := by
        have e' : b j' - b j = (b j' - a) - (b j - a) := by ring
        rw [e', ZMod.val_sub hle]
        exact hd.trans_le (hmlb j)
      exact ((hmem' j _).2 hv).symm.trans (hstart j')
    have hTcard : T.card ≤ ⌊κp / κm⌋₊ + 1 := by
      have hq : len / m ≤ ⌊κp / κm⌋₊ := by
        refine Nat.le_floor ((le_div_iff₀ hκm).2 (le_of_mul_le_mul_right ?_ hℓ))
        calc ((len / m : ℕ) : ℝ) * κm * ℓ = ((len / m : ℕ) : ℝ) * (κm * ℓ) := by ring
          _ ≤ ((len / m : ℕ) : ℝ) * (m : ℝ) := mul_le_mul_of_nonneg_left hmle (Nat.cast_nonneg _)
          _ ≤ (len : ℝ) := by exact_mod_cast Nat.div_mul_le_self len m
          _ ≤ κp * ℓ := hup
      have hmaps : ∀ j ∈ T, (b j - a).val / m ∈ Finset.range (⌊κp / κm⌋₊ + 1) := fun j hj =>
        Finset.mem_range.2 (Nat.lt_succ_of_le
          ((Nat.div_le_div_right (hTlen j hj).le).trans hq))
      have hinj : Set.InjOn (fun j => (b j - a).val / m) T := fun j _ j' _ e => by
        rcases le_total (b j - a).val (b j' - a).val with hle | hle
        · exact key j j' hle e
        · exact (key j' j hle e.symm).symm
      simpa using Finset.card_le_card_of_injOn _ hmaps hinj
    exact (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans (by omega))

/-- A cyclic arc touches at most three arcs of its partition, itself included. -/
private theorem cellGrid_arc_touch {k : ℕ} {cz : ZMod l → Fin k} {κm κp ℓ : ℝ}
    (h : ArcComparable cz κm κp ℓ) (i : Fin k) :
    (Finset.univ.filter fun j => ∃ x y, cz x = i ∧ cz y = j ∧ cyclicDist x y ≤ 1).card ≤ 3 := by
  obtain ⟨a, len, -, hlenl, hmem, -, -⟩ := h i
  have hin : ∀ n : ℕ, n < len → cz (a + n) = i := fun n hn => (hmem _).2 (by
    rwa [add_sub_cancel_left, ZMod.val_natCast_of_lt (hn.trans_le hlenl)])
  have hrep : ∀ x, cz x = i → ∃ s < len, x = a + (s : ZMod l) := fun x hx =>
    ⟨(x - a).val, (hmem x).1 hx, by rw [ZMod.natCast_zmod_val]; ring⟩
  have hunit : ∀ w : ZMod l, w.val ≤ 1 → w = 0 ∨ w = 1 := fun w hw => by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hw with h0 | h1
    · exact Or.inl ((ZMod.val_eq_zero w).1 h0)
    · exact Or.inr (by rw [← ZMod.natCast_zmod_val w, h1, Nat.cast_one])
  have hsub : (Finset.univ.filter fun j => ∃ x y, cz x = i ∧ cz y = j ∧ cyclicDist x y ≤ 1) ⊆
      {i, cz (a - 1), cz (a + len)} := fun j hj => by
    obtain ⟨x, y, hx, hy, hd⟩ := (Finset.mem_filter.1 hj).2
    have hy' : y = x ∨ y = x + 1 ∨ y = x - 1 := by
      rcases min_le_iff.1 hd with h1 | h1
      · rcases hunit _ h1 with h0 | h0
        · exact Or.inl (sub_eq_zero.1 h0).symm
        · exact Or.inr (Or.inr (by rw [← h0]; ring))
      · rcases hunit _ h1 with h0 | h0
        · exact Or.inl (sub_eq_zero.1 h0)
        · exact Or.inr (Or.inl (by rw [← h0]; ring))
    obtain ⟨s, hs, rfl⟩ := hrep x hx
    simp only [Finset.mem_insert, Finset.mem_singleton, ← hy]
    rcases hy' with rfl | rfl | rfl
    · exact Or.inl hx
    · rcases (Nat.succ_le_of_lt hs).lt_or_eq with hn | hn
      · refine Or.inl ?_
        rw [show a + (s : ZMod l) + 1 = a + ((s + 1 : ℕ) : ZMod l) by push_cast; ring]
        exact hin _ hn
      · refine Or.inr (Or.inr (congrArg cz ?_))
        rw [← hn]
        push_cast
        ring
    · cases s with
      | zero => exact Or.inr (Or.inl (congrArg cz (by simp)))
      | succ n =>
        refine Or.inl ?_
        rw [show a + ((n + 1 : ℕ) : ZMod l) - 1 = a + (n : ZMod l) by push_cast; ring]
        exact hin _ (by omega)
  exact (Finset.card_le_card hsub).trans Finset.card_le_three

/-- Along an arc of `cz` meeting at most `N` arcs of `cz'`, the squared difference of a function
of the arcs of `cz'` is at most `N` times the sum of its squares over consecutive arcs. -/
private theorem cellGrid_arc_chain {k k' : ℕ} {cz : ZMod l → Fin k} {cz' : ZMod l → Fin k'}
    {κm κp ℓ : ℝ} (h : ArcComparable cz κm κp ℓ) (h' : ArcComparable cz' κm κp ℓ) (i : Fin k)
    {N : ℕ} (hN : (Finset.univ.filter fun j => ∃ t, cz t = i ∧ cz' t = j).card ≤ N)
    (g : Fin k' → ℝ) {x y : ZMod l} (hx : cz x = i) (hy : cz y = i) :
    (g (cz' x) - g (cz' y)) ^ 2 ≤
      N * ∑ u ∈ Finset.univ.filter (fun j => ∃ t, cz t = i ∧ cz' t = j),
        ∑ v ∈ Finset.univ.filter (fun j => ∃ t, cz t = i ∧ cz' t = j),
          if ∃ r, cz' r = u ∧ cz' (r + 1) = v then (g u - g v) ^ 2 else 0 := by
  obtain ⟨a, len, -, hlenl, hmem, -, -⟩ := h i
  have hin : ∀ n : ℕ, n < len → cz (a + n) = i := fun n hn => (hmem _).2 (by
    rwa [add_sub_cancel_left, ZMod.val_natCast_of_lt (hn.trans_le hlenl)])
  have hrep : ∀ x, cz x = i → ∃ s < len, x = a + (s : ZMod l) := fun x hx =>
    ⟨(x - a).val, (hmem x).1 hx, by rw [ZMod.natCast_zmod_val]; ring⟩
  have key : ∀ s s' : ℕ, s ≤ s' → s' < len →
      (g (cz' (a + s')) - g (cz' (a + s))) ^ 2 ≤
        N * ∑ u ∈ Finset.univ.filter (fun j => ∃ t, cz t = i ∧ cz' t = j),
          ∑ v ∈ Finset.univ.filter (fun j => ∃ t, cz t = i ∧ cz' t = j),
            if ∃ r, cz' r = u ∧ cz' (r + 1) = v then (g u - g v) ^ 2 else 0 := by
    intro s s' hss hs'
    obtain ⟨j, hj⟩ : ∃ j : ℕ → Fin k', ∀ n, j n = cz' (a + n) := ⟨_, fun _ => rfl⟩
    have hstep : ∀ n : ℕ, j (n + 1) = cz' (a + (n : ZMod l) + 1) := fun n => by
      rw [hj, Nat.cast_add, Nat.cast_one, add_assoc]
    obtain ⟨C, hC⟩ : ∃ C, (Finset.Ico s s').filter (fun n => j (n + 1) ≠ j n) = C := ⟨_, rfl⟩
    have hClt : ∀ n ∈ C, n + 1 < len ∧ j (n + 1) ≠ j n := fun n hn => by
      rw [← hC, Finset.mem_filter, Finset.mem_Ico] at hn
      exact ⟨by omega, hn.2⟩
    have htel : g (j s') - g (j s) = ∑ n ∈ C, (g (j (n + 1)) - g (j n)) := by
      rw [← hC, Finset.sum_filter_of_ne, Finset.sum_Ico_eq_sub _ hss,
        Finset.sum_range_sub (fun n => g (j n)), Finset.sum_range_sub (fun n => g (j n))]
      · ring
      · intro n _ hn e
        exact hn (by rw [e, sub_self])
    -- a step that changes the arc of `cz'` starts at the last point of the arc
    have hinj : Set.InjOn j C := fun n hn n' hn' e => by
      obtain ⟨b, lb, -, hlbl, hmem', -, -⟩ := h' (j n)
      have hlast : ∀ q ∈ C, j q = j n → (a + (q : ZMod l) - b).val = lb - 1 := by
        intro q hq hjq
        have h1 : (a + (q : ZMod l) - b).val < lb := (hmem' _).1 (by rw [← hj, hjq])
        by_contra hne
        have h2 : (a + (q : ZMod l) - b).val + 1 < lb := by omega
        have h3 : cz' (a + (q : ZMod l) + 1) = j n := by
          refine (hmem' _).2 ?_
          have e3 : a + (q : ZMod l) + 1 - b =
              (((a + (q : ZMod l) - b).val + 1 : ℕ) : ZMod l) := by
            rw [Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val]
            ring
          rw [e3, ZMod.val_natCast_of_lt (h2.trans_le hlbl)]
          exact h2
        exact (hClt q hq).2 (by rw [hstep, h3, hjq])
      have h1 := hlast n (Finset.mem_coe.1 hn) rfl
      have h2 := hlast n' (Finset.mem_coe.1 hn') e.symm
      have e4 : a + (n : ZMod l) - b = a + (n' : ZMod l) - b :=
        ZMod.val_injective l (h1.trans h2.symm)
      have e5 : (n : ZMod l) = n' := add_left_cancel (sub_left_inj.1 e4)
      have hn1 := (hClt n (Finset.mem_coe.1 hn)).1
      have hn2 := (hClt n' (Finset.mem_coe.1 hn')).1
      have e6 := congrArg ZMod.val e5
      rwa [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at e6
    have hCM : ∀ n ∈ C, j n ∈ Finset.univ.filter (fun j => ∃ t, cz t = i ∧ cz' t = j) ∧
        j (n + 1) ∈ Finset.univ.filter (fun j => ∃ t, cz t = i ∧ cz' t = j) := fun n hn => by
      have h1 := (hClt n hn).1
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨⟨_, hin n (by omega), (hj n).symm⟩, ⟨_, hin (n + 1) h1, (hj (n + 1)).symm⟩⟩
    have hcard : C.card ≤ N :=
      (Finset.card_le_card_of_injOn j (fun n hn => (hCM n hn).1) hinj).trans hN
    have hsum : ∑ n ∈ C, (g (j (n + 1)) - g (j n)) ^ 2 ≤
        ∑ u ∈ Finset.univ.filter (fun j => ∃ t, cz t = i ∧ cz' t = j),
          ∑ v ∈ Finset.univ.filter (fun j => ∃ t, cz t = i ∧ cz' t = j),
            if ∃ r, cz' r = u ∧ cz' (r + 1) = v then (g u - g v) ^ 2 else 0 := by
      have hinj2 : Set.InjOn (fun n => (j n, j (n + 1))) C := fun n hn n' hn' e =>
        hinj hn hn' (congrArg Prod.fst e)
      rw [← Finset.sum_product']
      refine le_trans (le_of_eq ?_) (Finset.sum_le_sum_of_subset_of_nonneg
        (s := C.image fun n => (j n, j (n + 1))) ?_ fun p _ _ => ?_)
      · rw [Finset.sum_image hinj2]
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [ite_eq_left ⟨a + (n : ZMod l), (hj n).symm, (hstep n).symm⟩]
        ring
      · intro p hp
        obtain ⟨n, hn, rfl⟩ := Finset.mem_image.1 hp
        exact Finset.mem_product.2 (hCM n hn)
      · split_ifs <;> positivity
    rw [← hj, ← hj, htel]
    refine (cellGrid_sq_sum _ _).trans ?_
    exact mul_le_mul (by exact_mod_cast hcard) hsum
      (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)
  obtain ⟨s, hs, rfl⟩ := hrep x hx
  obtain ⟨s', hs', rfl⟩ := hrep y hy
  rcases le_total s s' with hle | hle
  · rw [sub_sq_comm]
    exact key s s' hle hs'
  · exact key s' s hle hs

/-! ### Neighbouring cells and cells of a second grid -/

omit [NeZero l] in
/-- The neighbour relation of a grid is symmetric. -/
private theorem cellGrid_adj_symm (G : CellGrid l) {I I' : Fin G.k₁ × Fin G.k₂}
    (h : G.Adj I I') : G.Adj I' I := by
  obtain ⟨hne, a, b, ha, hb, hd⟩ := h
  refine ⟨hne.symm, b, a, hb, ha, ?_⟩
  rw [← hd]
  simp only [torusDist, cyclicDist, min_comm]

open scoped Classical in
/-- Summing a nonnegative cell function over neighbour pairs costs a factor `18`. -/
private theorem cellGrid_adj_sum (G : CellGrid l) {κm κp ℓ : ℝ} (hG : G.Comparable κm κp ℓ)
    (h : Fin G.k₁ × Fin G.k₂ → ℝ) (hh : ∀ I, 0 ≤ h I) :
    ∑ I, ∑ I', (if G.Adj I I' then h I + h I' else 0) ≤ 18 * ∑ I, h I := by
  have hcard : ∀ I, (Finset.univ.filter fun I' => G.Adj I I').card ≤ 9 := fun I => by
    have hsub : (Finset.univ.filter fun I' => G.Adj I I') ⊆
        (Finset.univ.filter fun j => ∃ x y, G.cx x = I.1 ∧ G.cx y = j ∧ cyclicDist x y ≤ 1) ×ˢ
          (Finset.univ.filter fun j => ∃ x y, G.cy x = I.2 ∧ G.cy y = j ∧ cyclicDist x y ≤ 1) := by
      intro I' hI'
      obtain ⟨-, a, b, ha, hb, hd⟩ := (Finset.mem_filter.1 hI').2
      subst ha hb
      have h1 : cyclicDist a.1 b.1 ≤ 1 := hd ▸ le_max_left _ _
      have h2 : cyclicDist a.2 b.2 ≤ 1 := hd ▸ le_max_right _ _
      simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨⟨a.1, b.1, rfl, rfl, h1⟩, ⟨a.2, b.2, rfl, rfl, h2⟩⟩
    refine (Finset.card_le_card hsub).trans ?_
    rw [Finset.card_product]
    exact Nat.mul_le_mul (cellGrid_arc_touch hG.1 I.1) (cellGrid_arc_touch hG.2 I.2)
  have h1 : ∑ I, ∑ I', (if G.Adj I I' then h I else 0) ≤ 9 * ∑ I, h I := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun I _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard I) (hh I)
  have h2 : ∑ I, ∑ I', (if G.Adj I I' then h I' else 0) =
      ∑ I, ∑ I', (if G.Adj I I' then h I else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun I' _ => ?_
    exact if_congr ⟨cellGrid_adj_symm G, cellGrid_adj_symm G⟩ rfl rfl
  have h3 : ∀ I I', (if G.Adj I I' then h I + h I' else 0) =
      (if G.Adj I I' then h I else 0) + (if G.Adj I I' then h I' else 0) := fun I I' => by
    split_ifs <;> simp
  simp only [h3, Finset.sum_add_distrib]
  rw [h2]
  linarith

/-- A cell meets at most `(⌊κ₊/κ₋⌋ + 2)²` cells of a second grid comparable to `ℓ`. -/
private theorem cellGrid_meet_card (G G' : CellGrid l) {κm κp ℓ : ℝ} (hκm : 0 < κm)
    (hℓ : 0 < ℓ) (hG : G.Comparable κm κp ℓ) (hG' : G'.Comparable κm κp ℓ)
    (I : Fin G.k₁ × Fin G.k₂) :
    (Finset.univ.filter fun J => ∃ a, G.cell a = I ∧ G'.cell a = J).card ≤
      (⌊κp / κm⌋₊ + 2) ^ 2 := by
  have hsub : (Finset.univ.filter fun J => ∃ a, G.cell a = I ∧ G'.cell a = J) ⊆
      (Finset.univ.filter fun j => ∃ t, G.cx t = I.1 ∧ G'.cx t = j) ×ˢ
        (Finset.univ.filter fun j => ∃ t, G.cy t = I.2 ∧ G'.cy t = j) := by
    intro J hJ
    obtain ⟨a, ha, hb⟩ := (Finset.mem_filter.1 hJ).2
    subst ha hb
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨⟨a.1, rfl, rfl⟩, ⟨a.2, rfl, rfl⟩⟩
  refine (Finset.card_le_card hsub).trans ?_
  rw [Finset.card_product, sq]
  exact Nat.mul_le_mul (cellGrid_arc_overlap hκm hℓ hG.1 hG'.1 I.1)
    (cellGrid_arc_overlap hκm hℓ hG.2 hG'.2 I.2)

/-- Cells of `G'` at consecutive points of one coordinate are equal or neighbours. -/
private theorem cellGrid_adj_step (G : CellGrid l) {a b : Site l} (hne : G.cell a ≠ G.cell b)
    (h : a.1 + 1 = b.1 ∧ a.2 = b.2 ∨ a.1 = b.1 ∧ a.2 + 1 = b.2) :
    G.Adj (G.cell a) (G.cell b) := by
  refine ⟨hne, a, b, rfl, rfl, ?_⟩
  have hl : Fact (1 < l) := by
    refine ⟨lt_of_le_of_ne (NeZero.one_le) fun e => hne ?_⟩
    subst e
    exact congrArg _ (Subsingleton.elim (α := ZMod 1 × ZMod 1) a b)
  have hneg : 0 < (-1 : ZMod l).val :=
    Nat.pos_of_ne_zero fun e => one_ne_zero (neg_eq_zero.1 ((ZMod.val_eq_zero _).1 e))
  have hone : ∀ x : ZMod l, cyclicDist x (x + 1) = 1 := fun x => by
    have e1 : x - (x + 1) = -1 := by ring
    rw [cyclicDist, e1, add_sub_cancel_left, ZMod.val_one]
    omega
  have hzero : ∀ x : ZMod l, cyclicDist x x = 0 := fun x => by simp [cyclicDist]
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [torusDist, ← h1, ← h2, hone, hzero]
    rfl
  · rw [torusDist, ← h1, ← h2, hone, hzero]
    rfl

open scoped Classical in
/-- The squared difference of a function at two cells of `G'` meeting one cell of `G` is bounded
by its squared differences over the neighbouring cells of `G'` meeting that cell. -/
private theorem cellGrid_chain (G G' : CellGrid l) {κm κp ℓ : ℝ} (hκm : 0 < κm) (hℓ : 0 < ℓ)
    (hG : G.Comparable κm κp ℓ) (hG' : G'.Comparable κm κp ℓ)
    (I : Fin G.k₁ × Fin G.k₂) (M : Finset (Fin G'.k₁ × Fin G'.k₂))
    (hM : ∀ J, J ∈ M ↔ ∃ a, G.cell a = I ∧ G'.cell a = J)
    (g : Fin G'.k₁ × Fin G'.k₂ → ℝ) {J J₀ : Fin G'.k₁ × Fin G'.k₂} (hJ : J ∈ M) (hJ₀ : J₀ ∈ M) :
    (g J - g J₀) ^ 2 ≤ 4 * (⌊κp / κm⌋₊ + 2 : ℕ) *
      ∑ K ∈ M, ∑ K' ∈ M, if G'.Adj K K' then (g K - g K') ^ 2 else 0 := by
  obtain ⟨E, hE⟩ : ∃ E, (∑ K ∈ M, ∑ K' ∈ M, if G'.Adj K K' then (g K - g K') ^ 2 else 0) = E :=
    ⟨_, rfl⟩
  have ht0 : ∀ K K', 0 ≤ (if G'.Adj K K' then (g K - g K') ^ 2 else 0) := fun K K' => by
    split_ifs <;> positivity
  -- a set of pairs of cells meeting `I` contributes at most the whole sum
  have hpairs : ∀ (S : Finset (Fin G'.k₁ × Fin G'.k₁))
      (φ ψ : Fin G'.k₁ → Fin G'.k₁ × Fin G'.k₂), Function.Injective φ → Function.Injective ψ →
      (∀ p ∈ S, φ p.1 ∈ M ∧ ψ p.2 ∈ M) →
      ∑ p ∈ S, (if G'.Adj (φ p.1) (ψ p.2) then (g (φ p.1) - g (ψ p.2)) ^ 2 else 0) ≤ E := by
    intro S φ ψ hφ hψ hS
    rw [← hE, ← Finset.sum_product']
    refine le_trans (le_of_eq ?_) (Finset.sum_le_sum_of_subset_of_nonneg
      (s := S.image (Prod.map φ ψ)) ?_ fun p _ _ => ht0 _ _)
    · rw [Finset.sum_image (hφ.prodMap hψ).injOn]
      rfl
    · intro p hp
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hp
      exact Finset.mem_product.2 (hS q hq)
  have hpairs' : ∀ (S : Finset (Fin G'.k₂ × Fin G'.k₂))
      (φ : Fin G'.k₂ → Fin G'.k₁ × Fin G'.k₂), Function.Injective φ →
      (∀ p ∈ S, φ p.1 ∈ M ∧ φ p.2 ∈ M) →
      ∑ p ∈ S, (if G'.Adj (φ p.1) (φ p.2) then (g (φ p.1) - g (φ p.2)) ^ 2 else 0) ≤ E := by
    intro S φ hφ hS
    rw [← hE, ← Finset.sum_product']
    refine le_trans (le_of_eq ?_) (Finset.sum_le_sum_of_subset_of_nonneg
      (s := S.image (Prod.map φ φ)) ?_ fun p _ _ => ht0 _ _)
    · rw [Finset.sum_image (hφ.prodMap hφ).injOn]
      rfl
    · intro p hp
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hp
      exact Finset.mem_product.2 (hS q hq)
  obtain ⟨a, ha, haJ⟩ := (hM J).1 hJ
  obtain ⟨b, hb, hbJ⟩ := (hM J₀).1 hJ₀
  have hax : G.cx a.1 = I.1 := congrArg Prod.fst ha
  have hay : G.cy a.2 = I.2 := congrArg Prod.snd ha
  have hbx : G.cx b.1 = I.1 := congrArg Prod.fst hb
  have hby : G.cy b.2 = I.2 := congrArg Prod.snd hb
  have hJ1 : G'.cx a.1 = J.1 := congrArg Prod.fst haJ
  have hJ2 : G'.cy a.2 = J.2 := congrArg Prod.snd haJ
  have hK1 : G'.cx b.1 = J₀.1 := congrArg Prod.fst hbJ
  have hK2 : G'.cy b.2 = J₀.2 := congrArg Prod.snd hbJ
  have hx : (g (J.1, J.2) - g (J₀.1, J.2)) ^ 2 ≤ (⌊κp / κm⌋₊ + 2 : ℕ) * E := by
    have h := cellGrid_arc_chain hG.1 hG'.1 I.1 (cellGrid_arc_overlap hκm hℓ hG.1 hG'.1 I.1)
      (fun u => g (u, J.2)) hax hbx
    rw [hJ1, hK1] at h
    refine h.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
    rw [← Finset.sum_product']
    refine le_trans (Finset.sum_le_sum fun p _ => ?_)
      (hpairs ((Finset.univ.filter fun j => ∃ t, G.cx t = I.1 ∧ G'.cx t = j) ×ˢ
        (Finset.univ.filter fun j => ∃ t, G.cx t = I.1 ∧ G'.cx t = j))
        (fun u => (u, J.2)) (fun u => (u, J.2)) (Prod.mk_left_injective _)
        (Prod.mk_left_injective _) ?_)
    · split_ifs with hr hadj
      · exact le_rfl
      · obtain ⟨r, h1, h2⟩ := hr
        by_cases hne : p.1 = p.2
        · simp [hne]
        · have e1 : G'.cell (r, a.2) = (p.1, J.2) := Prod.ext h1 hJ2
          have e2 : G'.cell (r + 1, a.2) = (p.2, J.2) := Prod.ext h2 hJ2
          refine absurd ?_ hadj
          rw [← e1, ← e2]
          refine cellGrid_adj_step G' ?_ (Or.inl ⟨rfl, rfl⟩)
          rw [e1, e2]
          exact fun e => hne (congrArg Prod.fst e)
      · positivity
      · exact le_rfl
    · intro p hp
      rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter] at hp
      obtain ⟨⟨-, t, ht, ht'⟩, ⟨-, s, hs, hs'⟩⟩ := hp
      exact ⟨(hM _).2 ⟨(t, a.2), Prod.ext ht hay, Prod.ext ht' hJ2⟩,
        (hM _).2 ⟨(s, a.2), Prod.ext hs hay, Prod.ext hs' hJ2⟩⟩
  have hy : (g (J₀.1, J.2) - g (J₀.1, J₀.2)) ^ 2 ≤ (⌊κp / κm⌋₊ + 2 : ℕ) * E := by
    have h := cellGrid_arc_chain hG.2 hG'.2 I.2 (cellGrid_arc_overlap hκm hℓ hG.2 hG'.2 I.2)
      (fun v => g (J₀.1, v)) hay hby
    rw [hJ2, hK2] at h
    refine h.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
    rw [← Finset.sum_product']
    refine le_trans (Finset.sum_le_sum fun p _ => ?_)
      (hpairs' ((Finset.univ.filter fun j => ∃ t, G.cy t = I.2 ∧ G'.cy t = j) ×ˢ
        (Finset.univ.filter fun j => ∃ t, G.cy t = I.2 ∧ G'.cy t = j))
        (fun v => (J₀.1, v)) (Prod.mk_right_injective _) ?_)
    · split_ifs with hr hadj
      · exact le_rfl
      · obtain ⟨r, h1, h2⟩ := hr
        by_cases hne : p.1 = p.2
        · simp [hne]
        · have e1 : G'.cell (b.1, r) = (J₀.1, p.1) := Prod.ext hK1 h1
          have e2 : G'.cell (b.1, r + 1) = (J₀.1, p.2) := Prod.ext hK1 h2
          refine absurd ?_ hadj
          rw [← e1, ← e2]
          refine cellGrid_adj_step G' ?_ (Or.inr ⟨rfl, rfl⟩)
          rw [e1, e2]
          exact fun e => hne (congrArg Prod.snd e)
      · positivity
      · exact le_rfl
    · intro p hp
      rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter] at hp
      obtain ⟨⟨-, t, ht, ht'⟩, ⟨-, s, hs, hs'⟩⟩ := hp
      exact ⟨(hM _).2 ⟨(b.1, t), Prod.ext hbx ht, Prod.ext hK1 ht'⟩,
        (hM _).2 ⟨(b.1, s), Prod.ext hbx hs, Prod.ext hK1 hs'⟩⟩
  rw [hE]
  have h2 : (g J - g J₀) ^ 2 ≤
      2 * ((g (J.1, J.2) - g (J₀.1, J.2)) ^ 2 + (g (J₀.1, J.2) - g (J₀.1, J₀.2)) ^ 2) := by
    rw [Prod.mk.eta, Prod.mk.eta]
    nlinarith [sq_nonneg (g J - 2 * g (J₀.1, J.2) + g J₀)]
  linarith

/-- Summing over sets of which every point lies in at most `N` costs a factor `N`. -/
private theorem cellGrid_count {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (M : α → Finset β) {N : ℕ} (hN : ∀ y, (Finset.univ.filter fun x => y ∈ M x).card ≤ N)
    {F : β → ℝ} (hF : ∀ y, 0 ≤ F y) : ∑ x, ∑ y ∈ M x, F y ≤ N * ∑ y, F y := by
  have e : ∑ x, ∑ y ∈ M x, F y = ∑ y, ∑ x ∈ Finset.univ.filter (fun x => y ∈ M x), F y :=
    Finset.sum_comm' fun x y => by simp
  rw [e, Finset.mul_sum]
  refine Finset.sum_le_sum fun y _ => ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hN y) (hF y)

/-! ### The change of grid -/

/-- Changes of grid (§6.1.3): on two grids comparable to `ℓ` with cell masses in
`[mlo, mhi]`, `𝒟_c` and `B²` are equivalent, and `𝒟_c(f) ≤ C‖f‖²`. -/
theorem spatial_changeGrid (κm κp mlo mhi : ℝ) (hκ : 0 < κm ∧ κm ≤ κp)
    (hm : 0 < mlo ∧ mlo ≤ mhi) :
    ∃ C : ℝ, 0 < C ∧ ∀ (l : ℕ) [NeZero l] (c : Site l → ℝ) (ℓ : ℝ) (G G' : CellGrid l),
      (∀ a, 0 < c a) → 1 ≤ ℓ → G.Comparable κm κp ℓ → G'.Comparable κm κp ℓ →
      (∀ I, mlo ≤ G.cellMass c I ∧ G.cellMass c I ≤ mhi) →
      (∀ I, mlo ≤ G'.cellMass c I ∧ G'.cellMass c I ≤ mhi) → ∀ f : Site l → ℝ,
        G.form c f ≤ C * G'.form c f ∧ G.bnormSq c f ≤ C * G'.bnormSq c f ∧
          G.form c f ≤ C * ∑ a, c a * f a ^ 2 := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, ⌊κp / κm⌋₊ + 2 = n := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N : ℕ, n ^ 2 = N := ⟨_, rfl⟩
  have hmlo : 0 < mlo := hm.1
  have hmhi : 0 < mhi := hm.1.trans_le hm.2
  obtain ⟨C, hC⟩ : ∃ C : ℝ, 2 + 108 / mlo + 8 * n * N * mhi + 432 * n * N * mhi / mlo +
      648 * n * N + 10 * (N : ℝ) ^ 2 + 36 / mlo = C := ⟨_, rfl⟩
  have p1 : (0 : ℝ) ≤ 108 / mlo := by positivity
  have p2 : (0 : ℝ) ≤ 8 * n * N * mhi := by positivity
  have p3 : (0 : ℝ) ≤ 432 * n * N * mhi / mlo := by positivity
  have p4 : (0 : ℝ) ≤ 648 * n * N := by positivity
  have p5 : (0 : ℝ) ≤ (N : ℝ) ^ 2 := by positivity
  have p6 : (0 : ℝ) ≤ 36 / mlo := by positivity
  have hC1 : 2 + 108 / mlo ≤ C := by linarith
  have hC2 : 8 * n * N * mhi + 432 * n * N * mhi / mlo + 648 * n * N + 9 * (N : ℝ) ^ 2 ≤ C := by
    linarith
  have hC3 : 1 + 36 / mlo ≤ C := by linarith
  have hC4 : (N : ℝ) ^ 2 ≤ C := by linarith
  refine ⟨C, by linarith, ?_⟩
  intro l _ c ℓ G G' hc hℓ hG hG' hmass _ f
  classical
  have hℓ0 : 0 < ℓ := one_pos.trans_le hℓ
  -- the sites of a cell of `G` and of `G'`, and the cells of `G'` meeting a cell of `G`
  obtain ⟨s, hs⟩ : ∃ s : Fin G.k₁ × Fin G.k₂ → Finset (Site l),
      (fun I => Finset.univ.filter fun a => G.cell a = I) = s := ⟨_, rfl⟩
  obtain ⟨s', hs'⟩ : ∃ s' : Fin G'.k₁ × Fin G'.k₂ → Finset (Site l),
      (fun J => Finset.univ.filter fun a => G'.cell a = J) = s' := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M : Fin G.k₁ × Fin G.k₂ → Finset (Fin G'.k₁ × Fin G'.k₂),
      (fun I => Finset.univ.filter fun J => ∃ a, G.cell a = I ∧ G'.cell a = J) = M := ⟨_, rfl⟩
  have hsm : ∀ I a, a ∈ s I ↔ G.cell a = I := fun I a => by simp [← hs]
  have hMm : ∀ I J, J ∈ M I ↔ ∃ a, G.cell a = I ∧ G'.cell a = J := fun I J => by simp [← hM]
  have hmemM : ∀ I a, a ∈ s I → G'.cell a ∈ M I := fun I a ha =>
    (hMm _ _).2 ⟨a, (hsm _ _).1 ha, rfl⟩
  have hMcard : ∀ I, (M I).card ≤ N := fun I => by
    rw [← hM, ← hN, ← hn]
    exact cellGrid_meet_card G G' hκ.1 hℓ0 hG hG' I
  have hMdual : ∀ J, (Finset.univ.filter fun I => J ∈ M I).card ≤ N := fun J => by
    have e : (Finset.univ.filter fun I => J ∈ M I) =
        Finset.univ.filter fun I => ∃ a, G'.cell a = J ∧ G.cell a = I := by
      ext I
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hMm, and_comm]
    rw [e, ← hN, ← hn]
    exact cellGrid_meet_card G' G hκ.1 hℓ0 hG' hG J
  have hW : ∀ I, ∑ a ∈ s I, c a = G.cellMass c I := fun I => by
    rw [← hs, CellGrid.cellMass, Finset.sum_filter]
  have hμ : ∀ I, (∑ a ∈ s I, c a * f a) / (∑ a ∈ s I, c a) = G.cellMean c f I := fun I => by
    rw [CellGrid.cellMean, hW, ← hs, Finset.sum_filter]
  have hfib : ∀ F : Site l → ℝ, ∑ I, ∑ a ∈ s I, F a = ∑ a, F a := fun F => by
    rw [← hs]
    exact Finset.sum_fiberwise Finset.univ G.cell F
  have hfib' : ∀ F : Fin G.k₁ × Fin G.k₂ → Site l → ℝ,
      ∑ a, F (G.cell a) a = ∑ I, ∑ a ∈ s I, F I a := fun F => by
    rw [← hfib]
    exact Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun a ha => by
      rw [(hsm _ _).1 ha]
  -- the mean minimizes the weighted squared distance on a cell
  have hsplit : ∀ I m, ∑ a ∈ s I, c a * (f a - m) ^ 2 =
      (∑ a ∈ s I, c a * (f a - G.cellMean c f I) ^ 2) +
        (∑ a ∈ s I, c a) * (G.cellMean c f I - m) ^ 2 := fun I m => by
    rw [← hμ]
    refine cellGrid_mean_split (s I) c f ?_ m
    rw [hW]
    exact (hmlo.trans_le (hmass I).1).ne'
  have hmin : ∀ I m, ∑ a ∈ s I, c a * (f a - G.cellMean c f I) ^ 2 ≤
      ∑ a ∈ s I, c a * (f a - m) ^ 2 := fun I m => by
    rw [hsplit I m]
    have : 0 ≤ (∑ a ∈ s I, c a) * (G.cellMean c f I - m) ^ 2 :=
      mul_nonneg (Finset.sum_nonneg fun a _ => (hc a).le) (sq_nonneg _)
    linarith
  have hjen : ∀ I m, (G.cellMean c f I - m) ^ 2 ≤ (∑ a ∈ s I, c a * (f a - m) ^ 2) / mlo :=
    fun I m => by
    rw [le_div_iff₀ hmlo, hsplit I m, mul_comm]
    have h1 : mlo * (G.cellMean c f I - m) ^ 2 ≤
        (∑ a ∈ s I, c a) * (G.cellMean c f I - m) ^ 2 := by
      rw [hW]
      exact mul_le_mul_of_nonneg_right (hmass I).1 (sq_nonneg _)
    have h2 : 0 ≤ ∑ a ∈ s I, c a * (f a - G.cellMean c f I) ^ 2 :=
      Finset.sum_nonneg fun a _ => mul_nonneg (hc a).le (sq_nonneg _)
    linarith
  have hform : ∀ H : CellGrid l, H.form c f =
      (∑ a, c a * (f a - H.cellMean c f (H.cell a)) ^ 2) +
        ∑ I, ∑ I', if H.Adj I I' then (H.cellMean c f I - H.cellMean c f I') ^ 2 else 0 :=
    fun H => rfl
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨g, hg⟩ : ∃ g, G'.cellMean c f = g := ⟨_, rfl⟩
    obtain ⟨t, ht⟩ : ∃ t : Fin G'.k₁ × Fin G'.k₂ → Fin G'.k₁ × Fin G'.k₂ → ℝ,
        (fun J K => if G'.Adj J K then (g J - g K) ^ 2 else 0) = t := ⟨_, rfl⟩
    have ht0 : ∀ J K, 0 ≤ t J K := fun J K => by
      rw [← ht]
      dsimp only
      split_ifs <;> positivity
    have hne : ∀ I, (s I).Nonempty := fun I => by
      refine Finset.nonempty_of_ne_empty fun h => ?_
      have := (hmass I).1
      rw [← hW, h, Finset.sum_empty] at this
      exact absurd this (not_le.2 hmlo)
    choose a₀ ha₀ using hne
    obtain ⟨m, hm'⟩ : ∃ m : Fin G.k₁ × Fin G.k₂ → ℝ, (fun I => g (G'.cell (a₀ I))) = m :=
      ⟨_, rfl⟩
    obtain ⟨E, hE⟩ : ∃ E : Fin G.k₁ × Fin G.k₂ → ℝ, (fun I => ∑ J ∈ M I, ∑ K ∈ M I, t J K) = E :=
      ⟨_, rfl⟩
    obtain ⟨V, hV⟩ : ∃ V : Fin G.k₁ × Fin G.k₂ → ℝ,
        (fun I => ∑ a ∈ s I, c a * (f a - g (G'.cell a)) ^ 2) = V := ⟨_, rfl⟩
    obtain ⟨A, hA⟩ : ∃ A : Fin G.k₁ × Fin G.k₂ → ℝ,
        (fun I => ∑ a ∈ s I, c a * (f a - m I) ^ 2) = A := ⟨_, rfl⟩
    obtain ⟨B, hB⟩ : ∃ B : Fin G.k₁ × Fin G.k₂ → Fin G.k₁ × Fin G.k₂ → ℝ,
        (fun I I' => ∑ J ∈ M I, ∑ K ∈ M I', t J K) = B := ⟨_, rfl⟩
    have hE0 : ∀ I, 0 ≤ E I := fun I => by
      rw [← hE]
      exact Finset.sum_nonneg fun J _ => Finset.sum_nonneg fun K _ => ht0 J K
    have hA0 : ∀ I, 0 ≤ A I := fun I => by
      rw [← hA]
      exact Finset.sum_nonneg fun a _ => mul_nonneg (hc a).le (sq_nonneg _)
    have hB0 : ∀ I I', 0 ≤ B I I' := fun I I' => by
      rw [← hB]
      exact Finset.sum_nonneg fun J _ => Finset.sum_nonneg fun K _ => ht0 J K
    -- the chain bound against the mean of one cell of `G'` meeting `I`
    have F1 : ∀ I, ∀ J ∈ M I, (g J - m I) ^ 2 ≤ 4 * n * E I := fun I J hJ => by
      rw [← hE, ← hm', ← ht, ← hn]
      exact cellGrid_chain G G' hκ.1 hℓ0 hG hG' I (M I) (hMm I) g hJ (hmemM _ _ (ha₀ I))
    have F2 : ∀ I, A I ≤ 2 * V I + 8 * n * mhi * E I := fun I => by
      have h1 : ∀ a ∈ s I, c a * (f a - m I) ^ 2 ≤
          2 * (c a * (f a - g (G'.cell a)) ^ 2) + c a * (8 * n * E I) := fun a ha => by
        have h2 := F1 I _ (hmemM I a ha)
        have h3 : (f a - m I) ^ 2 ≤
            2 * (f a - g (G'.cell a)) ^ 2 + 2 * (g (G'.cell a) - m I) ^ 2 := by
          nlinarith [sq_nonneg (f a - 2 * g (G'.cell a) + m I)]
        have h4 : (f a - m I) ^ 2 ≤ 2 * (f a - g (G'.cell a)) ^ 2 + 8 * n * E I := by
          linarith
        refine (mul_le_mul_of_nonneg_left h4 (hc a).le).trans_eq ?_
        ring
      have h5 : (∑ a ∈ s I, c a) * (8 * n * E I) ≤ mhi * (8 * n * E I) := by
        rw [hW]
        exact mul_le_mul_of_nonneg_right (hmass I).2
          (mul_nonneg (by positivity) (hE0 I))
      rw [← hA, ← hV]
      refine (Finset.sum_le_sum h1).trans ?_
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
      linarith
    have F3 : ∀ I, (G.cellMean c f I - m I) ^ 2 ≤ A I / mlo := fun I => by
      rw [← hA]
      exact hjen I (m I)
    have F4 : ∀ I I', G.Adj I I' →
        (m I - m I') ^ 2 ≤ 3 * (4 * n * E I + B I I' + 4 * n * E I') := fun I I' hadj => by
      obtain ⟨-, a, b, ha, hb, hd⟩ := hadj
      have haM : G'.cell a ∈ M I := (hMm _ _).2 ⟨a, ha, rfl⟩
      have hbM : G'.cell b ∈ M I' := (hMm _ _).2 ⟨b, hb, rfl⟩
      have h1 := F1 I _ haM
      have h2 := F1 I' _ hbM
      have h3 : (g (G'.cell a) - g (G'.cell b)) ^ 2 ≤ B I I' := by
        have h4 : (g (G'.cell a) - g (G'.cell b)) ^ 2 ≤ t (G'.cell a) (G'.cell b) := by
          rw [← ht]
          dsimp only
          split_ifs with h
          · exact le_rfl
          · have e : G'.cell a = G'.cell b := by
              by_contra hne'
              exact h ⟨hne', a, b, rfl, rfl, hd⟩
            simp [e]
        rw [← hB]
        refine h4.trans (le_trans ?_ (Finset.single_le_sum
          (f := fun J => ∑ K ∈ M I', t J K)
          (fun J _ => Finset.sum_nonneg fun K _ => ht0 J K) haM))
        exact Finset.single_le_sum (f := fun K => t (G'.cell a) K) (fun K _ => ht0 _ K) hbM
      have h5 : (m I - m I') ^ 2 ≤ 3 * ((m I - g (G'.cell a)) ^ 2 +
          (g (G'.cell a) - g (G'.cell b)) ^ 2 + (g (G'.cell b) - m I') ^ 2) := by
        nlinarith [sq_nonneg (m I - 2 * g (G'.cell a) + g (G'.cell b)),
          sq_nonneg (g (G'.cell a) - 2 * g (G'.cell b) + m I'),
          sq_nonneg (m I - g (G'.cell a) - g (G'.cell b) + m I')]
      have h6 : (m I - g (G'.cell a)) ^ 2 = (g (G'.cell a) - m I) ^ 2 := sub_sq_comm _ _
      linarith
    obtain ⟨h, hh⟩ : ∃ h : Fin G.k₁ × Fin G.k₂ → ℝ, (fun I => A I / mlo + 12 * n * E I) = h :=
      ⟨_, rfl⟩
    have hh0 : ∀ I, 0 ≤ h I := fun I => by
      rw [← hh]
      exact add_nonneg (div_nonneg (hA0 I) hmlo.le) (mul_nonneg (by positivity) (hE0 I))
    have F5 : ∀ I I', G.Adj I I' →
        (G.cellMean c f I - G.cellMean c f I') ^ 2 ≤ 3 * (h I + h I') + 9 * B I I' :=
      fun I I' hadj => by
      have h1 := F3 I
      have h2 := F3 I'
      have h3 := F4 I I' hadj
      have h4 : (G.cellMean c f I - G.cellMean c f I') ^ 2 ≤
          3 * ((G.cellMean c f I - m I) ^ 2 + (m I - m I') ^ 2 +
            (m I' - G.cellMean c f I') ^ 2) := by
        nlinarith [sq_nonneg (G.cellMean c f I - 2 * m I + m I'),
          sq_nonneg (m I - 2 * m I' + G.cellMean c f I'),
          sq_nonneg (G.cellMean c f I - m I - m I' + G.cellMean c f I')]
      have h5 : (m I' - G.cellMean c f I') ^ 2 = (G.cellMean c f I' - m I') ^ 2 :=
        sub_sq_comm _ _
      rw [← hh]
      linarith
    -- the sums over the cells of `G`
    obtain ⟨E', hE'⟩ : ∃ E' : ℝ, ∑ J, ∑ K, t J K = E' := ⟨_, rfl⟩
    obtain ⟨V', hV'⟩ : ∃ V' : ℝ, ∑ a, c a * (f a - g (G'.cell a)) ^ 2 = V' := ⟨_, rfl⟩
    have hE'0 : 0 ≤ E' := by
      rw [← hE']
      exact Finset.sum_nonneg fun J _ => Finset.sum_nonneg fun K _ => ht0 J K
    have hV'0 : 0 ≤ V' := by
      rw [← hV']
      exact Finset.sum_nonneg fun a _ => mul_nonneg (hc a).le (sq_nonneg _)
    have S1 : ∑ I, V I = V' := by
      rw [← hV', ← hV]
      exact hfib _
    have hF : ∀ J, 0 ≤ ∑ K, t J K := fun J => Finset.sum_nonneg fun K _ => ht0 J K
    have S2 : ∑ I, E I ≤ N * E' := by
      rw [← hE', ← hE]
      refine le_trans (Finset.sum_le_sum fun I _ => Finset.sum_le_sum fun J _ => ?_)
        (cellGrid_count M hMdual hF)
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun K _ _ => ht0 J K
    have S3 : ∑ I, ∑ I', B I I' ≤ (N : ℝ) ^ 2 * E' := by
      have h1 : ∀ J : Fin G'.k₁ × Fin G'.k₂, ∑ I', ∑ K ∈ M I', t J K ≤ N * ∑ K, t J K :=
        fun J => cellGrid_count M hMdual (ht0 J)
      have h2 : ∀ I, ∑ I', B I I' ≤ ∑ J ∈ M I, N * ∑ K, t J K := fun I => by
        rw [← hB]
        dsimp only
        rw [Finset.sum_comm]
        exact Finset.sum_le_sum fun J _ => h1 J
      have h3 := cellGrid_count M hMdual (F := fun J => (N : ℝ) * ∑ K, t J K)
        fun J => mul_nonneg (Nat.cast_nonneg _) (hF J)
      refine (Finset.sum_le_sum fun I _ => h2 I).trans (h3.trans_eq ?_)
      rw [← Finset.mul_sum, hE']
      ring
    have S4 := cellGrid_adj_sum G hG h hh0
    have SA : ∑ I, A I ≤ 2 * V' + 8 * n * mhi * (N * E') := by
      refine (Finset.sum_le_sum fun I _ => F2 I).trans ?_
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, S1]
      have : 0 ≤ 8 * (n : ℝ) * mhi := by positivity
      have := mul_le_mul_of_nonneg_left S2 this
      linarith
    have Sh : ∑ I, h I ≤ (2 * V' + 8 * n * mhi * (N * E')) / mlo + 12 * n * (N * E') := by
      rw [← hh, Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum]
      exact add_le_add (div_le_div_of_nonneg_right SA hmlo.le)
        (mul_le_mul_of_nonneg_left S2 (by positivity))
    have Var : ∑ a, c a * (f a - G.cellMean c f (G.cell a)) ^ 2 ≤
        2 * V' + 8 * n * mhi * (N * E') := by
      rw [hfib' fun I a => c a * (f a - G.cellMean c f I) ^ 2]
      refine le_trans (Finset.sum_le_sum fun I _ => ?_) SA
      rw [← hA]
      exact hmin I (m I)
    have Edge : (∑ I, ∑ I', if G.Adj I I' then (G.cellMean c f I - G.cellMean c f I') ^ 2 else 0)
        ≤ 3 * (18 * ∑ I, h I) + 9 * ((N : ℝ) ^ 2 * E') := by
      have h1 : ∀ I I', (if G.Adj I I' then (G.cellMean c f I - G.cellMean c f I') ^ 2 else 0) ≤
          3 * (if G.Adj I I' then h I + h I' else 0) + 9 * B I I' := fun I I' => by
        have := hB0 I I'
        split_ifs with hadj
        · exact F5 I I' hadj
        · linarith
      refine (Finset.sum_le_sum fun I _ => Finset.sum_le_sum fun I' _ => h1 I I').trans ?_
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
      linarith
    have hG'form : G'.form c f = V' + E' := by
      rw [hform, hg, hV', ← hE', ← ht]
    rw [hG'form, hform]
    have e : (2 * V' + 8 * n * mhi * (N * E')) +
          3 * (18 * ((2 * V' + 8 * n * mhi * (N * E')) / mlo + 12 * n * (N * E'))) +
          9 * ((N : ℝ) ^ 2 * E') =
        (2 + 108 / mlo) * V' +
          (8 * n * N * mhi + 432 * n * N * mhi / mlo + 648 * n * N + 9 * (N : ℝ) ^ 2) * E' := by
      ring
    have h1 := mul_le_mul_of_nonneg_right hC1 hV'0
    have h2 := mul_le_mul_of_nonneg_right hC2 hE'0
    rw [mul_add]
    linarith
  · obtain ⟨S, hS⟩ : ∃ S : Fin G'.k₁ × Fin G'.k₂ → ℝ, (fun J => ∑ a ∈ s' J, c a * |f a|) = S :=
      ⟨_, rfl⟩
    have hS0 : ∀ J, 0 ≤ S J := fun J => by
      rw [← hS]
      exact Finset.sum_nonneg fun a _ => mul_nonneg (hc a).le (abs_nonneg _)
    have hb : G.bnormSq c f = ∑ I, (∑ a ∈ s I, c a * |f a|) ^ 2 := by
      rw [CellGrid.bnormSq, ← hs]
      simp only [Finset.sum_filter]
    have hb' : G'.bnormSq c f = ∑ J, S J ^ 2 := by
      rw [CellGrid.bnormSq, ← hS, ← hs']
      simp only [Finset.sum_filter]
    have h1 : ∀ I, (∑ a ∈ s I, c a * |f a|) ^ 2 ≤ N * ∑ J ∈ M I, S J ^ 2 := fun I => by
      have h2 : ∑ a ∈ s I, c a * |f a| ≤ ∑ J ∈ M I, S J := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := G'.cell) (t := M I) (hmemM I)]
        refine Finset.sum_le_sum fun J _ => ?_
        rw [← hS]
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun a ha => ?_)
          fun a _ _ => mul_nonneg (hc a).le (abs_nonneg _)
        rw [← hs']
        exact Finset.mem_filter.2 ⟨Finset.mem_univ a, (Finset.mem_filter.1 ha).2⟩
      have h3 : 0 ≤ ∑ a ∈ s I, c a * |f a| :=
        Finset.sum_nonneg fun a _ => mul_nonneg (hc a).le (abs_nonneg _)
      refine (pow_le_pow_left₀ h3 h2 2).trans ((cellGrid_sq_sum _ _).trans ?_)
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hMcard I)
        (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have h4 := cellGrid_count M hMdual (F := fun J => S J ^ 2) fun J => sq_nonneg _
    have h5 : G.bnormSq c f ≤ (N : ℝ) ^ 2 * G'.bnormSq c f := by
      rw [hb, hb', sq (N : ℝ), mul_assoc]
      refine (Finset.sum_le_sum fun I _ => h1 I).trans ?_
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg _)
    refine h5.trans (mul_le_mul_of_nonneg_right hC4 ?_)
    rw [hb']
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  · obtain ⟨F, hF⟩ : ∃ F : ℝ, ∑ a, c a * f a ^ 2 = F := ⟨_, rfl⟩
    have hF0 : 0 ≤ F := by
      rw [← hF]
      exact Finset.sum_nonneg fun a _ => mul_nonneg (hc a).le (sq_nonneg _)
    have hsq : ∀ I, ∑ a ∈ s I, c a * (f a - 0) ^ 2 = ∑ a ∈ s I, c a * f a ^ 2 := fun I => by
      simp only [sub_zero]
    have Var : ∑ a, c a * (f a - G.cellMean c f (G.cell a)) ^ 2 ≤ F := by
      rw [hfib' fun I a => c a * (f a - G.cellMean c f I) ^ 2, ← hF, ← hfib]
      exact Finset.sum_le_sum fun I _ => (hmin I 0).trans_eq (hsq I)
    obtain ⟨h, hh⟩ : ∃ h : Fin G.k₁ × Fin G.k₂ → ℝ, (fun I => 2 * G.cellMean c f I ^ 2) = h :=
      ⟨_, rfl⟩
    have hh0 : ∀ I, 0 ≤ h I := fun I => by
      rw [← hh]
      positivity
    have Sh : ∑ I, h I ≤ 2 * (F / mlo) := by
      have h1 : ∀ I, h I ≤ 2 * ((∑ a ∈ s I, c a * f a ^ 2) / mlo) := fun I => by
        have h2 := hjen I 0
        rw [hsq, sub_zero] at h2
        rw [← hh]
        exact mul_le_mul_of_nonneg_left h2 zero_le_two
      refine (Finset.sum_le_sum fun I _ => h1 I).trans_eq ?_
      rw [← Finset.mul_sum, ← Finset.sum_div, hfib, hF]
    have Edge : (∑ I, ∑ I', if G.Adj I I' then (G.cellMean c f I - G.cellMean c f I') ^ 2 else 0)
        ≤ 18 * ∑ I, h I := by
      refine le_trans (Finset.sum_le_sum fun I _ => Finset.sum_le_sum fun I' _ => ?_)
        (cellGrid_adj_sum G hG h hh0)
      split_ifs
      · rw [← hh]
        dsimp only
        nlinarith [sq_nonneg (G.cellMean c f I + G.cellMean c f I')]
      · exact le_rfl
    rw [hF, hform]
    have e : (1 + 36 / mlo) * F = F + 18 * (2 * (F / mlo)) := by ring
    have h1 := mul_le_mul_of_nonneg_right hC3 hF0
    linarith

end Anderson2D.Spatial
