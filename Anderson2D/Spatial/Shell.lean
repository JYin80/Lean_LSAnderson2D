module

public import Anderson2D.Spatial.CellGrid
public import Anderson2D.Flow.Entrance

/-!
# The shell bound

The bound (6.21) on the transition kernel restricted to the annulus `R ≤ ρ < 2R` in terms
of the moment `J_j`, for spatial data on a grid of comparable cells and for a response state.
-/

@[expose] public section

open Matrix MeasureTheory
open Anderson2D Anderson2D.Flow

noncomputable section

namespace Anderson2D.Spatial

variable {l : ℕ} [NeZero l]

/-! ### Cyclic and torus distances -/

omit [NeZero l] in
/-- A forward step of length `p` has cyclic length at most `p`. -/
private theorem shell_cyc_le_add {x y : ZMod l} {p : ℕ} (h : y = x + p) :
    cyclicDist x y ≤ p := by
  have e : y - x = (p : ZMod l) := by rw [h]; ring
  refine (min_le_right _ _).trans ?_
  rw [e, ZMod.val_natCast]
  exact Nat.mod_le _ _

omit [NeZero l] in
/-- `cyclicDist` is symmetric. -/
private theorem shell_cyc_symm (x y : ZMod l) : cyclicDist x y = cyclicDist y x := by
  simp only [cyclicDist, min_comm]

/-- Two points differ by their cyclic distance in one of the two directions. -/
private theorem shell_cyc_cases (x y : ZMod l) :
    y = x + (cyclicDist x y : ℕ) ∨ x = y + (cyclicDist x y : ℕ) := by
  unfold cyclicDist
  rcases min_choice (x - y).val (y - x).val with h | h
  · right
    rw [h, ZMod.natCast_zmod_val]
    ring
  · left
    rw [h, ZMod.natCast_zmod_val]
    ring

/-- The triangle inequality for `cyclicDist`. -/
private theorem shell_cyc_tri (x y z : ZMod l) :
    cyclicDist x z ≤ cyclicDist x y + cyclicDist y z := by
  obtain ⟨p, hp⟩ : ∃ p, cyclicDist x y = p := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, cyclicDist y z = q := ⟨_, rfl⟩
  have h1 := shell_cyc_cases x y
  have h2 := shell_cyc_cases y z
  rw [hp] at h1
  rw [hq] at h2
  rw [hp, hq]
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · exact shell_cyc_le_add (x := x) (y := z) (p := p + q) (by push_cast; linear_combination h2 + h1)
  · rcases le_total q p with hle | hle
    · refine (shell_cyc_le_add (p := p - q) ?_).trans (by omega)
      rw [Nat.cast_sub hle]; linear_combination h1 - h2
    · rw [shell_cyc_symm]
      refine (shell_cyc_le_add (p := q - p) ?_).trans (by omega)
      rw [Nat.cast_sub hle]; linear_combination h2 - h1
  · rcases le_total q p with hle | hle
    · rw [shell_cyc_symm]
      refine (shell_cyc_le_add (p := p - q) ?_).trans (by omega)
      rw [Nat.cast_sub hle]; linear_combination h1 - h2
    · refine (shell_cyc_le_add (p := q - p) ?_).trans (by omega)
      rw [Nat.cast_sub hle]; linear_combination h2 - h1
  · rw [shell_cyc_symm]
    exact shell_cyc_le_add (x := z) (y := x) (p := p + q) (by push_cast; linear_combination h1 + h2)

omit [NeZero l] in
/-- `torusDist` is symmetric. -/
private theorem shell_dist_symm (a b : Site l) : torusDist a b = torusDist b a := by
  simp only [torusDist, shell_cyc_symm a.1, shell_cyc_symm a.2]

/-- The triangle inequality for `torusDist`. -/
private theorem shell_dist_tri (a b e : Site l) :
    torusDist a e ≤ torusDist a b + torusDist b e := by
  unfold torusDist
  refine max_le ((shell_cyc_tri _ b.1 _).trans (add_le_add (le_max_left _ _) (le_max_left _ _)))
    ((shell_cyc_tri _ b.2 _).trans (add_le_add (le_max_right _ _) (le_max_right _ _)))

/-- The torus distance is less than the side. -/
private theorem shell_dist_lt (a b : Site l) : torusDist a b < l := by
  unfold torusDist cyclicDist
  exact max_lt ((min_le_left _ _).trans_lt (ZMod.val_lt _))
    ((min_le_left _ _).trans_lt (ZMod.val_lt _))

/-- A cyclic ball of radius `r` lies in the window of length `2r + 1` starting at `x − r`. -/
private theorem shell_ball_window {x y : ZMod l} {r : ℕ} (h : cyclicDist x y ≤ r) :
    (y - (x - r)).val < 2 * r + 1 := by
  have hc := shell_cyc_cases x y
  obtain ⟨q, hq⟩ : ∃ q, cyclicDist x y = q := ⟨_, rfl⟩
  rw [hq] at hc h
  rcases hc with e | e
  · have e' : y - (x - r) = ((r + q : ℕ) : ZMod l) := by
      push_cast; linear_combination e
    rw [e', ZMod.val_natCast]
    exact (Nat.mod_le _ _).trans_lt (by omega)
  · have e' : y - (x - r) = ((r - q : ℕ) : ZMod l) := by
      rw [Nat.cast_sub h]; linear_combination -e
    rw [e', ZMod.val_natCast]
    exact (Nat.mod_le _ _).trans_lt (by omega)

/-! ### Partitions of a circle into arcs -/

/-- For `1 ≤ n ≤ L` the circle `ℤ/L` is a union of disjoint arcs `{st i, …, st i + len i − 1}`
with `n ≤ len i < 2n`. -/
private theorem shell_arcPart (n : ℕ) (hn : 1 ≤ n) (hnl : n ≤ l) :
    ∃ (k : ℕ) (cz : ZMod l → Fin k) (st : Fin k → ZMod l) (len : Fin k → ℕ), ∀ i,
      n ≤ len i ∧ len i < 2 * n ∧ len i ≤ l ∧ ∀ t, cz t = i ↔ (t - st i).val < len i := by
  obtain ⟨k, hk⟩ : ∃ k, l / n = k := ⟨_, rfl⟩
  have hk1 : 1 ≤ k := hk ▸ Nat.div_pos hnl hn
  have hkn : k * n ≤ l := hk ▸ Nat.div_mul_le_self l n
  have hlk : l < k * n + n := hk ▸ Nat.lt_div_mul_add hn
  refine ⟨k, fun t => ⟨min (t.val / n) (k - 1), by omega⟩, fun i => ((i.val * n : ℕ) : ZMod l),
    fun i => if i.val + 1 < k then n else l - (k - 1) * n, fun i => ?_⟩
  have hi := i.isLt
  have hkn' : (k - 1) * n + n = k * n := by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hk1]
  have hin : i.val * n + n ≤ k * n := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hi
  obtain ⟨len, hlen⟩ : ∃ len, (if i.val + 1 < k then n else l - (k - 1) * n) = len := ⟨_, rfl⟩
  have hlenb : n ≤ len ∧ len < 2 * n ∧ i.val * n + len ≤ l := by
    rw [← hlen]
    split_ifs with h
    · refine ⟨le_rfl, by omega, ?_⟩
      have : i.val * n + n ≤ (k - 1) * n := by
        rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
      omega
    · have hik : i.val = k - 1 := by omega
      rw [hik]
      refine ⟨by omega, by omega, by omega⟩
  simp only [hlen]
  refine ⟨hlenb.1, hlenb.2.1, by omega, fun t => ?_⟩
  have hv : t = ((t.val : ℕ) : ZMod l) := (ZMod.natCast_zmod_val t).symm
  rw [Fin.ext_iff]
  simp only
  constructor
  · intro h
    have hge : i.val * n ≤ t.val := by
      rcases Nat.lt_or_ge (t.val / n) (k - 1) with h' | h'
      · rw [min_eq_left h'.le] at h
        rw [← h]; exact Nat.div_mul_le_self _ _
      · rw [min_eq_right h'] at h
        rw [← h]; exact (Nat.le_div_iff_mul_le hn).1 h'
    have e : t - ((i.val * n : ℕ) : ZMod l) = ((t.val - i.val * n : ℕ) : ZMod l) := by
      rw [Nat.cast_sub hge, ← hv]
    rw [e, ZMod.val_natCast_of_lt (by have := ZMod.val_lt t; omega)]
    rw [← hlen]
    split_ifs with h2
    · have h3 : t.val / n = i.val := by
        rcases Nat.lt_or_ge (t.val / n) (k - 1) with h' | h'
        · rwa [min_eq_left h'.le] at h
        · rw [min_eq_right h'] at h; omega
      have := Nat.lt_div_mul_add (a := t.val) hn
      rw [h3] at this
      omega
    · have := ZMod.val_lt t
      have hik : i.val = k - 1 := by omega
      rw [hik] at hge ⊢
      omega
  · intro h
    obtain ⟨p, hp⟩ : ∃ p, (t - ((i.val * n : ℕ) : ZMod l)).val = p := ⟨_, rfl⟩
    rw [hp] at h
    have ht : t = ((i.val * n + p : ℕ) : ZMod l) := by
      rw [Nat.cast_add, ← hp, ZMod.natCast_zmod_val]; ring
    have htv : t.val = i.val * n + p := by
      rw [ht, ZMod.val_natCast_of_lt (by omega)]
    rw [htv]
    rw [← hlen] at h
    split_ifs at h with h2
    · have : (i.val * n + p) / n = i.val := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt h, zero_add]
      rw [this, min_eq_left (by omega)]
    · have hik : i.val = k - 1 := by omega
      have : k - 1 ≤ (i.val * n + p) / n := by
        rw [Nat.le_div_iff_mul_le hn]; rw [hik]; omega
      rw [min_eq_right this, hik]

/-- In an arc partition with lengths at least `n`, at most `w / n + 1` arcs start in a window of
length `w`. -/
private theorem shell_start_card {k n : ℕ} (hn : 1 ≤ n) {cz : ZMod l → Fin k}
    {st : Fin k → ZMod l} {len : Fin k → ℕ}
    (hP : ∀ i, n ≤ len i ∧ ∀ t, cz t = i ↔ (t - st i).val < len i) (u : ZMod l) (w : ℕ) :
    ((Finset.univ.filter fun j => (st j - u).val < w).card : ℝ) ≤ w / n + 1 := by
  have hstart : ∀ j, cz (st j) = j := fun j =>
    ((hP j).2 _).2 (by rw [sub_self, ZMod.val_zero]; exact lt_of_lt_of_le hn (hP j).1)
  have key : ∀ j j', (st j - u).val ≤ (st j' - u).val →
      (st j - u).val / n = (st j' - u).val / n → j = j' := by
    intro j j' hle e
    have hd : (st j' - u).val - (st j - u).val < n := by
      have h1 := Nat.div_add_mod (st j - u).val n
      have h2 := Nat.div_add_mod (st j' - u).val n
      have h3 := Nat.mod_lt (st j' - u).val hn
      rw [e] at h1
      generalize n * ((st j' - u).val / n) = A at h1 h2
      omega
    have hv : (st j' - st j).val < len j := by
      have e' : st j' - st j = (st j' - u) - (st j - u) := by ring
      rw [e', ZMod.val_sub hle]
      exact hd.trans_le (hP j).1
    exact (((hP j).2 _).2 hv).symm.trans (hstart j')
  have hmaps : ∀ j ∈ Finset.univ.filter fun j => (st j - u).val < w,
      (st j - u).val / n ∈ Finset.range (w / n + 1) := fun j hj =>
    Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.div_le_div_right (Finset.mem_filter.1 hj).2.le))
  have hinj : Set.InjOn (fun j => (st j - u).val / n)
      (Finset.univ.filter fun j => (st j - u).val < w) := fun j _ j' _ e => by
    rcases le_total (st j - u).val (st j' - u).val with hle | hle
    · exact key j j' hle e
    · exact (key j' j hle e.symm).symm
  have h := Finset.card_le_card_of_injOn _ hmaps hinj
  rw [Finset.card_range] at h
  calc ((Finset.univ.filter fun j => (st j - u).val < w).card : ℝ) ≤ ((w / n + 1 : ℕ) : ℝ) := by
        exact_mod_cast h
    _ ≤ w / n + 1 := by push_cast; linarith [Nat.cast_div_le (α := ℝ) (m := w) (n := n)]

/-- Two points of one arc are at cyclic distance less than its length. -/
private theorem shell_arc_dist {k : ℕ} {cz : ZMod l → Fin k} {st : Fin k → ZMod l}
    {len : Fin k → ℕ} (hP : ∀ i, ∀ t, cz t = i ↔ (t - st i).val < len i) {i : Fin k}
    {t t' : ZMod l} (ht : cz t = i) (ht' : cz t' = i) : cyclicDist t t' < len i := by
  have h1 := (hP i t).1 ht
  have h2 := (hP i t').1 ht'
  have e1 : t = st i + ((t - st i).val : ℕ) := by rw [ZMod.natCast_zmod_val]; ring
  have e2 : t' = st i + ((t' - st i).val : ℕ) := by rw [ZMod.natCast_zmod_val]; ring
  rcases le_total (t - st i).val (t' - st i).val with hle | hle
  · refine (shell_cyc_le_add (p := (t' - st i).val - (t - st i).val) ?_).trans_lt (by omega)
    rw [Nat.cast_sub hle]; linear_combination e2 - e1
  · rw [shell_cyc_symm]
    refine (shell_cyc_le_add (p := (t - st i).val - (t' - st i).val) ?_).trans_lt (by omega)
    rw [Nat.cast_sub hle]; linear_combination e1 - e2

omit [NeZero l] in
/-- The start of an arc lies in the arc. -/
private theorem shell_arc_start {k : ℕ} {cz : ZMod l → Fin k} {st : Fin k → ZMod l}
    {len : Fin k → ℕ} (hP : ∀ i, 0 < len i ∧ ∀ t, cz t = i ↔ (t - st i).val < len i) (i : Fin k) :
    cz (st i) = i :=
  ((hP i).2 _).2 (by rw [sub_self, ZMod.val_zero]; exact (hP i).1)

/-- Two sites of one product cell are at torus distance less than `2n`. -/
private theorem shell_cell_dist {k n : ℕ} {cz : ZMod l → Fin k} {st : Fin k → ZMod l}
    {len : Fin k → ℕ} (hP : ∀ i, len i < 2 * n ∧ ∀ t, cz t = i ↔ (t - st i).val < len i)
    {a b : Site l} (h : (cz a.1, cz a.2) = (cz b.1, cz b.2)) : torusDist a b < 2 * n := by
  have h1 : cz a.1 = cz b.1 := congrArg Prod.fst h
  have h2 : cz a.2 = cz b.2 := congrArg Prod.snd h
  exact max_lt ((shell_arc_dist (fun i => (hP i).2) h1 rfl).trans (hP _).1)
    ((shell_arc_dist (fun i => (hP i).2) h2 rfl).trans (hP _).1)

/-- A site is at torus distance less than `2n` from the corner of its product cell. -/
private theorem shell_corner_dist {k n : ℕ} {cz : ZMod l → Fin k} {st : Fin k → ZMod l}
    {len : Fin k → ℕ}
    (hP : ∀ i, 0 < len i ∧ len i < 2 * n ∧ ∀ t, cz t = i ↔ (t - st i).val < len i)
    (a : Site l) : torusDist a (st (cz a.1), st (cz a.2)) < 2 * n := by
  have hs := shell_arc_start (fun i => ⟨(hP i).1, (hP i).2.2⟩)
  exact shell_cell_dist (fun i => (hP i).2) (by simp only [hs])

/-- At most `((2r + 1)/n + 1)²` product cells have their corner within distance `r` of a site. -/
private theorem shell_cell_card {k n : ℕ} (hn : 1 ≤ n) {cz : ZMod l → Fin k}
    {st : Fin k → ZMod l} {len : Fin k → ℕ}
    (hP : ∀ i, n ≤ len i ∧ ∀ t, cz t = i ↔ (t - st i).val < len i) (o : Site l) (r : ℕ) :
    ((Finset.univ.filter fun I : Fin k × Fin k => torusDist (st I.1, st I.2) o ≤ r).card : ℝ) ≤
      (((2 * r + 1 : ℕ) : ℝ) / n + 1) ^ 2 := by
  have hsub : (Finset.univ.filter fun I : Fin k × Fin k => torusDist (st I.1, st I.2) o ≤ r) ⊆
      (Finset.univ.filter fun j => (st j - (o.1 - r)).val < 2 * r + 1) ×ˢ
        (Finset.univ.filter fun j => (st j - (o.2 - r)).val < 2 * r + 1) := by
    intro I hI
    have h := (Finset.mem_filter.1 hI).2
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨shell_ball_window ?_, shell_ball_window ?_⟩
    · rw [shell_cyc_symm]; exact (le_max_left _ _).trans h
    · rw [shell_cyc_symm]; exact (le_max_right _ _).trans h
  have h1 := shell_start_card hn hP (o.1 - r) (2 * r + 1)
  have h2 := shell_start_card hn hP (o.2 - r) (2 * r + 1)
  calc ((Finset.univ.filter fun I : Fin k × Fin k => torusDist (st I.1, st I.2) o ≤ r).card : ℝ)
      ≤ (((Finset.univ.filter fun j => (st j - (o.1 - r)).val < 2 * r + 1) ×ˢ
        (Finset.univ.filter fun j => (st j - (o.2 - r)).val < 2 * r + 1)).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
    _ = ((Finset.univ.filter fun j => (st j - (o.1 - r)).val < 2 * r + 1).card : ℝ) *
        ((Finset.univ.filter fun j => (st j - (o.2 - r)).val < 2 * r + 1).card : ℝ) := by
        rw [Finset.card_product]; push_cast; ring
    _ ≤ _ := by rw [sq]; exact mul_le_mul h1 h2 (by positivity) (by positivity)

/-! ### The energy and the cell form -/

/-- `D` is symmetric under the Markov property. -/
private theorem shell_D_symm {d : SpatialData l} (hd : d.IsMarkov) (a b : Site l) :
    d.D a b = d.D b a := by
  have := congrFun (congrFun hd.2.1 b) a
  rw [Matrix.transpose_apply] at this
  exact this

/-- The identity `E(f) = ½ ∑_{a,b} c(a)P_ab (f_a − f_b)²`. -/
private theorem shell_energy_eq {d : SpatialData l} (hd : d.IsMarkov) (f : Site l → ℝ) :
    d.energy f = (∑ a, ∑ b, d.c a * d.D a b * d.c b * (f a - f b) ^ 2) / 2 := by
  have hrow : ∀ a, ∑ b, d.D a b * d.c b = 1 := hd.2.2.2
  have hcol : ∀ b, ∑ a, d.c a * d.D a b = 1 := fun b => by
    rw [← hrow b]
    exact Finset.sum_congr rfl fun a _ => by rw [shell_D_symm hd, mul_comm]
  have e1 : d.energy f =
      (∑ a, d.c a * f a ^ 2) - ∑ a, ∑ b, d.c a * d.D a b * d.c b * f a * f b := by
    rw [SpatialData.energy, SpatialData.Lap, sub_mulVec, dotProduct_sub]
    congr 1
    · simp only [dotProduct, mulVec_diagonal]
      exact Finset.sum_congr rfl fun a _ => by ring
    · simp only [dotProduct, mulVec, of_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  have e2 : ∀ a b, d.c a * d.D a b * d.c b * (f a - f b) ^ 2 =
      d.c a * f a ^ 2 * (d.D a b * d.c b) + d.c b * f b ^ 2 * (d.c a * d.D a b) -
        2 * (d.c a * d.D a b * d.c b * f a * f b) := fun a b => by ring
  simp only [e2, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [Finset.sum_comm (f := fun a b => d.c b * f b ^ 2 * (d.c a * d.D a b))]
  simp only [← Finset.mul_sum, hrow, hcol, mul_one]
  rw [e1]
  ring

/-- If `φ = 1` on `A` and `φ = 0` on `A'`, the transition mass from `A` to `A'` is at most
`2E(φ)`. -/
private theorem shell_mass_le_energy {d : SpatialData l} (hd : d.IsMarkov) (A A' : Site l → Prop)
    [DecidablePred A] [DecidablePred A'] (φ : Site l → ℝ) (h1 : ∀ a, A a → φ a = 1)
    (h0 : ∀ b, A' b → φ b = 0) :
    ∑ a, ∑ b, (if A a ∧ A' b then d.c a * d.D a b * d.c b else 0) ≤ 2 * d.energy φ := by
  rw [shell_energy_eq hd, mul_div_cancel₀ _ two_ne_zero]
  refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
  have hp : 0 ≤ d.c a * d.D a b * d.c b :=
    mul_nonneg (mul_nonneg (hd.1 a).le (hd.2.2.1 a b)) (hd.1 b).le
  split_ifs with h
  · rw [h1 a h.1, h0 b h.2]; norm_num
  · exact mul_nonneg hp (sq_nonneg _)

open scoped Classical in
/-- The cell form of a field constant on the cells is its neighbour sum. -/
private theorem shell_form_const (G : CellGrid l) (c : Site l → ℝ)
    (hc : ∀ I, 0 < G.cellMass c I) (ψ : Fin G.k₁ × Fin G.k₂ → ℝ) :
    G.form c (fun a => ψ (G.cell a)) =
      ∑ I, ∑ I', if G.Adj I I' then (ψ I - ψ I') ^ 2 else 0 := by
  have hmean : ∀ I, G.cellMean c (fun a => ψ (G.cell a)) I = ψ I := fun I => by
    unfold CellGrid.cellMean
    have : (∑ a, if G.cell a = I then c a * ψ (G.cell a) else 0) = ψ I * G.cellMass c I := by
      rw [CellGrid.cellMass, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => by split_ifs with h <;> simp [h, mul_comm]
    rw [this, mul_div_cancel_right₀ _ (hc I).ne']
  unfold CellGrid.form
  simp only [hmean, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    Finset.sum_const_zero, zero_add]

/-! ### The bound on one block -/

/-- Weighted Cauchy–Schwarz. -/
private theorem shell_cs {ι : Type*} (s : Finset ι) (w u v : ι → ℝ) (hw : ∀ i, 0 ≤ w i) :
    (∑ i ∈ s, w i * u i * v i) ^ 2 ≤ (∑ i ∈ s, w i * u i ^ 2) * ∑ i ∈ s, w i * v i ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq s (fun i => Real.sqrt (w i) * u i)
    (fun i => Real.sqrt (w i) * v i)
  have e1 : ∀ i, Real.sqrt (w i) * u i * (Real.sqrt (w i) * v i) = w i * u i * v i := fun i => by
    rw [show Real.sqrt (w i) * u i * (Real.sqrt (w i) * v i) =
      (Real.sqrt (w i) * Real.sqrt (w i)) * u i * v i by ring, Real.mul_self_sqrt (hw i)]
  have e2 : ∀ (i) (z : ℝ), (Real.sqrt (w i) * z) ^ 2 = w i * z ^ 2 := fun i z => by
    rw [mul_pow, Real.sq_sqrt (hw i)]
  simp only [e1, e2] at h
  exact h

/-- A field with zero `L²(c)` norm vanishes. -/
private theorem shell_eq_zero {ι : Type*} [Fintype ι] {c f : ι → ℝ} (hc : ∀ a, 0 < c a)
    (h : ∑ a, c a * f a ^ 2 = 0) (a : ι) : f a = 0 := by
  have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun b _ => mul_nonneg (hc b).le (sq_nonneg (f b))).1
    h a (Finset.mem_univ a)
  rcases mul_eq_zero.1 h0 with h1 | h1
  · exact absurd h1 (hc a).ne'
  · exact pow_eq_zero_iff (two_ne_zero) |>.1 h1

/-- The pairing bound of one block, for nonnegative fields: truncation at `√x` times the norms. -/
private theorem shell_block_pair {ι : Type*} [Fintype ι] (c : ι → ℝ) (hc : ∀ a, 0 < c a)
    (k : ι → ι → ℝ) (hk : ∀ a b, 0 ≤ k a b) {x τ : ℝ} (hx : 0 < x)
    (hrow : ∀ a, ∑ b, c b * k a b ^ 2 ≤ x ^ 3) (hcol : ∀ b, ∑ a, c a * k a b ^ 2 ≤ x ^ 3)
    (htot : ∑ a, ∑ b, c a * k a b * c b ≤ τ) (g f : ι → ℝ) (hg : ∀ a, 0 ≤ g a)
    (hf : ∀ a, 0 ≤ f a) :
    ∑ a, ∑ b, c a * g a * k a b * c b * f b ≤
      x * (2 + τ) * Real.sqrt (∑ a, c a * g a ^ 2) * Real.sqrt (∑ a, c a * f a ^ 2) := by
  have hτ : 0 ≤ τ := le_trans (Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
    mul_nonneg (mul_nonneg (hc a).le (hk a b)) (hc b).le) htot
  obtain ⟨A, hA⟩ : ∃ A, Real.sqrt (∑ a, c a * f a ^ 2) = A := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, Real.sqrt (∑ a, c a * g a ^ 2) = B := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s, Real.sqrt x = s := ⟨_, rfl⟩
  have hNf : ∑ a, c a * f a ^ 2 = A ^ 2 := by
    rw [← hA, Real.sq_sqrt (Finset.sum_nonneg fun a _ => mul_nonneg (hc a).le (sq_nonneg _))]
  have hNg : ∑ a, c a * g a ^ 2 = B ^ 2 := by
    rw [← hB, Real.sq_sqrt (Finset.sum_nonneg fun a _ => mul_nonneg (hc a).le (sq_nonneg _))]
  have hxs : x = s ^ 2 := by rw [← hs, Real.sq_sqrt hx.le]
  have hs0 : 0 < s := hs ▸ Real.sqrt_pos.2 hx
  have hA0 : 0 ≤ A := hA ▸ Real.sqrt_nonneg _
  have hB0 : 0 ≤ B := hB ▸ Real.sqrt_nonneg _
  rw [hA, hB]
  have hT0 : ∀ a b, 0 ≤ c a * k a b * c b := fun a b =>
    mul_nonneg (mul_nonneg (hc a).le (hk a b)) (hc b).le
  rcases hA0.eq_or_lt with hA' | hApos
  · have hf0 : ∀ b, f b = 0 := shell_eq_zero hc (by rw [hNf, ← hA']; ring)
    simp only [hf0, mul_zero, Finset.sum_const_zero, ← hA']
    exact le_refl _
  rcases hB0.eq_or_lt with hB' | hBpos
  · have hg0 : ∀ b, g b = 0 := shell_eq_zero hc (by rw [hNg, ← hB']; ring)
    simp only [hg0, mul_zero, zero_mul, Finset.sum_const_zero, ← hB']
    exact le_refl _
  -- truncation of `f` at `λ = sA` and of `g` at `μ = sB`
  obtain ⟨f₁, hf₁⟩ : ∃ f₁ : ι → ℝ, (fun b => min (f b) (s * A)) = f₁ := ⟨_, rfl⟩
  obtain ⟨g₁, hg₁⟩ : ∃ g₁ : ι → ℝ, (fun b => min (g b) (s * B)) = g₁ := ⟨_, rfl⟩
  have hf₁0 : ∀ b, 0 ≤ f₁ b := fun b => hf₁ ▸ le_min (hf b) (by positivity)
  have hg₁0 : ∀ b, 0 ≤ g₁ b := fun b => hg₁ ▸ le_min (hg b) (by positivity)
  have hf₁f : ∀ b, f₁ b ≤ f b := fun b => hf₁ ▸ min_le_left _ _
  have hg₁g : ∀ b, g₁ b ≤ g b := fun b => hg₁ ▸ min_le_left _ _
  have hf₁L : ∀ b, f₁ b ≤ s * A := fun b => hf₁ ▸ min_le_right _ _
  have hg₁M : ∀ b, g₁ b ≤ s * B := fun b => hg₁ ▸ min_le_right _ _
  -- the excess is at most `f²/λ`
  have hex : ∀ (u : ι → ℝ) (L : ℝ), 0 < L → ∀ b, 0 ≤ u b →
      u b - min (u b) L ≤ u b ^ 2 / L := fun u L hL b hu => by
    rcases le_total (u b) L with h | h
    · rw [min_eq_left h, sub_self]; positivity
    · rw [min_eq_right h, le_div_iff₀ hL]; nlinarith
  have hf₂ : ∑ b, c b * (f b - f₁ b) ≤ A ^ 2 / (s * A) := by
    rw [← hNf, Finset.sum_div]
    refine Finset.sum_le_sum fun b _ => ?_
    rw [mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (hc b).le
    rw [← hf₁]; exact hex f _ (by positivity) b (hf b)
  have hg₂ : ∑ a, c a * (g a - g₁ a) ≤ B ^ 2 / (s * B) := by
    rw [← hNg, Finset.sum_div]
    refine Finset.sum_le_sum fun b _ => ?_
    rw [mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (hc b).le
    rw [← hg₁]; exact hex g _ (by positivity) b (hg b)
  -- columns and rows
  have hcolg : ∀ b, ∑ a, c a * g a * k a b ≤ B * s ^ 3 := fun b => by
    have h := shell_cs Finset.univ c g (fun a => k a b) (fun a => (hc a).le)
    rw [hNg] at h
    have h2 : (∑ a, c a * g a * k a b) ^ 2 ≤ (B * s ^ 3) ^ 2 := by
      calc _ ≤ B ^ 2 * ∑ a, c a * k a b ^ 2 := h
        _ ≤ B ^ 2 * x ^ 3 := mul_le_mul_of_nonneg_left (hcol b) (sq_nonneg _)
        _ = (B * s ^ 3) ^ 2 := by rw [hxs]; ring
    exact (le_abs_self _).trans (abs_le_of_sq_le_sq h2 (by positivity))
  have hrowf : ∀ a, ∑ b, c b * k a b * f₁ b ≤ A * s ^ 3 := fun a => by
    have h := shell_cs Finset.univ c (fun b => k a b) f₁ (fun a => (hc a).le)
    have hN1 : ∑ b, c b * f₁ b ^ 2 ≤ A ^ 2 := by
      rw [← hNf]
      exact Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (hf₁0 b) (hf₁f b) 2) (hc b).le
    have h2 : (∑ b, c b * k a b * f₁ b) ^ 2 ≤ (A * s ^ 3) ^ 2 := by
      calc _ ≤ (∑ b, c b * k a b ^ 2) * ∑ b, c b * f₁ b ^ 2 := h
        _ ≤ x ^ 3 * A ^ 2 := mul_le_mul (hrow a) hN1
            (Finset.sum_nonneg fun b _ => mul_nonneg (hc b).le (sq_nonneg _)) (by positivity)
        _ = (A * s ^ 3) ^ 2 := by rw [hxs]; ring
    exact (le_abs_self _).trans (abs_le_of_sq_le_sq h2 (by positivity))
  -- the three pieces
  have split : ∀ a b, c a * g a * k a b * c b * f b =
      c b * (f b - f₁ b) * (c a * g a * k a b) + c a * (g a - g₁ a) * (c b * k a b * f₁ b) +
        c a * g₁ a * k a b * c b * f₁ b := fun a b => by ring
  simp only [split, Finset.sum_add_distrib]
  have P1 : ∑ a, ∑ b, c b * (f b - f₁ b) * (c a * g a * k a b) ≤ A * B * s ^ 2 := by
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum]
    calc _ ≤ ∑ b, c b * (f b - f₁ b) * (B * s ^ 3) :=
          Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (hcolg b)
            (mul_nonneg (hc b).le (sub_nonneg.2 (hf₁f b)))
      _ = (∑ b, c b * (f b - f₁ b)) * (B * s ^ 3) := by rw [Finset.sum_mul]
      _ ≤ A ^ 2 / (s * A) * (B * s ^ 3) := mul_le_mul_of_nonneg_right hf₂ (by positivity)
      _ = A * B * s ^ 2 := by field_simp
  have P2 : ∑ a, ∑ b, c a * (g a - g₁ a) * (c b * k a b * f₁ b) ≤ A * B * s ^ 2 := by
    simp only [← Finset.mul_sum]
    calc _ ≤ ∑ a, c a * (g a - g₁ a) * (A * s ^ 3) :=
          Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hrowf a)
            (mul_nonneg (hc a).le (sub_nonneg.2 (hg₁g a)))
      _ = (∑ a, c a * (g a - g₁ a)) * (A * s ^ 3) := by rw [Finset.sum_mul]
      _ ≤ B ^ 2 / (s * B) * (A * s ^ 3) := mul_le_mul_of_nonneg_right hg₂ (by positivity)
      _ = A * B * s ^ 2 := by field_simp
  have P3 : ∑ a, ∑ b, c a * g₁ a * k a b * c b * f₁ b ≤ A * B * s ^ 2 * τ := by
    calc _ ≤ ∑ a, ∑ b, (s * B) * (s * A) * (c a * k a b * c b) :=
          Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => by
            have h1 := mul_le_mul (hg₁M a) (hf₁L b) (hf₁0 b) (by positivity)
            have h2 := hT0 a b
            calc c a * g₁ a * k a b * c b * f₁ b = (g₁ a * f₁ b) * (c a * k a b * c b) := by ring
              _ ≤ _ := mul_le_mul_of_nonneg_right h1 h2
      _ = (s * B) * (s * A) * ∑ a, ∑ b, c a * k a b * c b := by
          simp only [Finset.mul_sum]
      _ ≤ (s * B) * (s * A) * τ := mul_le_mul_of_nonneg_left htot (by positivity)
      _ = A * B * s ^ 2 * τ := by ring
  rw [hxs]
  nlinarith [P1, P2, P3]

/-- The block bound: for a nonnegative kernel `k` whose rows and columns have squared `L²(c)` norm
at most `x³` and whose total mass is at most `τ`, the operator `f ↦ ∑_b k_ab c(b) f_b` has norm
at most `x(2 + τ)` on `L²(c)`. -/
private theorem shell_block {ι : Type*} [Fintype ι] (c : ι → ℝ) (hc : ∀ a, 0 < c a)
    (k : ι → ι → ℝ) (hk : ∀ a b, 0 ≤ k a b) {x τ : ℝ} (hx : 0 < x)
    (hrow : ∀ a, ∑ b, c b * k a b ^ 2 ≤ x ^ 3) (hcol : ∀ b, ∑ a, c a * k a b ^ 2 ≤ x ^ 3)
    (htot : ∑ a, ∑ b, c a * k a b * c b ≤ τ) (f : ι → ℝ) :
    ∑ a, c a * (∑ b, k a b * c b * f b) ^ 2 ≤ (x * (2 + τ)) ^ 2 * ∑ a, c a * f a ^ 2 := by
  have hτ : 0 ≤ τ := le_trans (Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
    mul_nonneg (mul_nonneg (hc a).le (hk a b)) (hc b).le) htot
  obtain ⟨F, hF⟩ : ∃ F : ι → ℝ, (fun a => ∑ b, k a b * c b * |f b|) = F := ⟨_, rfl⟩
  have hF0 : ∀ a, 0 ≤ F a := fun a => hF ▸ Finset.sum_nonneg fun b _ =>
    mul_nonneg (mul_nonneg (hk a b) (hc b).le) (abs_nonneg _)
  have hle : ∀ a, (∑ b, k a b * c b * f b) ^ 2 ≤ F a ^ 2 := fun a => by
    have h : |∑ b, k a b * c b * f b| ≤ F a := by
      rw [← hF]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq (Finset.sum_congr rfl fun b _ => ?_))
      rw [abs_mul, abs_of_nonneg (mul_nonneg (hk a b) (hc b).le)]
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h 2
  have hNabs : ∑ a, c a * |f a| ^ 2 = ∑ a, c a * f a ^ 2 := by simp only [sq_abs]
  have hpair := shell_block_pair c hc k hk hx hrow hcol htot F (fun b => |f b|) hF0
    (fun b => abs_nonneg _)
  have hNF : ∑ a, c a * F a ^ 2 = ∑ a, ∑ b, c a * F a * k a b * c b * |f b| := by
    refine Finset.sum_congr rfl fun a _ => ?_
    conv_lhs => rw [sq, ← mul_assoc]
    conv_lhs => rw [← hF]
    rw [Finset.mul_sum, hF]
    exact Finset.sum_congr rfl fun b _ => by ring
  rw [hNabs, ← hNF] at hpair
  obtain ⟨P, hP⟩ : ∃ P, Real.sqrt (∑ a, c a * F a ^ 2) = P := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Real.sqrt (∑ a, c a * f a ^ 2) = Q := ⟨_, rfl⟩
  have hP2 : ∑ a, c a * F a ^ 2 = P ^ 2 := by
    rw [← hP, Real.sq_sqrt (Finset.sum_nonneg fun a _ => mul_nonneg (hc a).le (sq_nonneg _))]
  have hQ2 : ∑ a, c a * f a ^ 2 = Q ^ 2 := by
    rw [← hQ, Real.sq_sqrt (Finset.sum_nonneg fun a _ => mul_nonneg (hc a).le (sq_nonneg _))]
  have hP0 : 0 ≤ P := hP ▸ Real.sqrt_nonneg _
  have hQ0 : 0 ≤ Q := hQ ▸ Real.sqrt_nonneg _
  rw [hP, hQ, hP2] at hpair
  have hα : 0 ≤ x * (2 + τ) := by positivity
  have hPQ : P ≤ x * (2 + τ) * Q := by
    by_contra hcon
    push Not at hcon
    nlinarith [mul_nonneg hα hQ0]
  calc ∑ a, c a * (∑ b, k a b * c b * f b) ^ 2 ≤ ∑ a, c a * F a ^ 2 :=
        Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hle a) (hc a).le
    _ = P ^ 2 := hP2
    _ ≤ (x * (2 + τ) * Q) ^ 2 := pow_le_pow_left₀ hP0 hPQ 2
    _ = (x * (2 + τ)) ^ 2 * ∑ a, c a * f a ^ 2 := by rw [hQ2]; ring

/-! ### Assembly over blocks -/

/-- If the kernel `Q` joins only partner blocks, each block has norm at most `α` on `L²(c)` and
every block has at most `N` partners in either direction, then `Q` has norm at most `Nα`. -/
private theorem shell_assemble {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (c : ι → ℝ) (hc : ∀ a, 0 ≤ c a) (Q : ι → ι → ℝ) (β : ι → κ) (Pt : κ → κ → Prop)
    [DecidableRel Pt] (hQ : ∀ a b, Q a b ≠ 0 → Pt (β a) (β b)) {α : ℝ} {N : ℕ}
    (hblock : ∀ I J, Pt I J → ∀ f : ι → ℝ,
      ∑ a, (if β a = I then c a * (∑ b, if β b = J then Q a b * f b else 0) ^ 2 else 0) ≤
        α ^ 2 * ∑ b, if β b = J then c b * f b ^ 2 else 0)
    (hN1 : ∀ I, (Finset.univ.filter fun J => Pt I J).card ≤ N)
    (hN2 : ∀ J, (Finset.univ.filter fun I => Pt I J).card ≤ N) (f : ι → ℝ) :
    ∑ a, c a * (∑ b, Q a b * f b) ^ 2 ≤ (N * α) ^ 2 * ∑ a, c a * f a ^ 2 := by
  have hfib : ∀ F : ι → ℝ, ∑ J, ∑ b, (if β b = J then F b else 0) = ∑ b, F b := fun F => by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ => by simp
  obtain ⟨v, hv⟩ : ∃ v : ι → κ → ℝ,
      (fun a J => ∑ b, if β b = J then Q a b * f b else 0) = v := ⟨_, rfl⟩
  have h1 : ∀ a, ∑ b, Q a b * f b = ∑ J, if Pt (β a) J then v a J else 0 := by
    intro a
    rw [← hfib (fun b => Q a b * f b)]
    refine Finset.sum_congr rfl fun J _ => ?_
    split_ifs with hJ
    · rw [← hv]
    · refine Finset.sum_eq_zero fun b _ => ?_
      split_ifs with hb
      · by_contra hne
        exact hJ (hb ▸ hQ a b (fun h => hne (by rw [h, zero_mul])))
      · rfl
  have h2 : ∀ a, (∑ b, Q a b * f b) ^ 2 ≤ N * ∑ J, if Pt (β a) J then v a J ^ 2 else 0 := by
    intro a
    rw [h1, ← Finset.sum_filter, ← Finset.sum_filter]
    have h := shell_cs (Finset.univ.filter fun J => Pt (β a) J) (fun _ => (1 : ℝ)) (fun _ => 1)
      (v a) (fun _ => zero_le_one)
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at h
    exact h.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hN1 (β a))
      (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  have h3 : ∀ J, ∑ a, (if Pt (β a) J then c a * v a J ^ 2 else 0) ≤
      N * (α ^ 2 * ∑ b, if β b = J then c b * f b ^ 2 else 0) := by
    intro J
    have hα : 0 ≤ α ^ 2 * ∑ b, (if β b = J then c b * f b ^ 2 else 0) :=
      mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun b _ => by
        split_ifs
        · exact mul_nonneg (hc b) (sq_nonneg _)
        · exact le_rfl)
    rw [← hfib (fun a => if Pt (β a) J then c a * v a J ^ 2 else 0)]
    have e : ∀ I, ∑ a, (if β a = I then (if Pt (β a) J then c a * v a J ^ 2 else 0) else 0) =
        if Pt I J then ∑ a, (if β a = I then c a * v a J ^ 2 else 0) else 0 := fun I => by
      split_ifs with hI
      · exact Finset.sum_congr rfl fun a _ => by split_ifs with h h' <;> simp_all
      · exact Finset.sum_eq_zero fun a _ => by split_ifs with h h' <;> simp_all
    simp only [e]
    calc ∑ I, (if Pt I J then ∑ a, (if β a = I then c a * v a J ^ 2 else 0) else 0)
        ≤ ∑ I, if Pt I J then α ^ 2 * ∑ b, (if β b = J then c b * f b ^ 2 else 0) else 0 := by
          refine Finset.sum_le_sum fun I _ => ?_
          split_ifs with hI
          · rw [← hv]; exact hblock I J hI f
          · exact le_rfl
      _ = (Finset.univ.filter fun I => Pt I J).card *
            (α ^ 2 * ∑ b, if β b = J then c b * f b ^ 2 else 0) := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hN2 J) hα
  calc ∑ a, c a * (∑ b, Q a b * f b) ^ 2
      ≤ ∑ a, c a * (N * ∑ J, if Pt (β a) J then v a J ^ 2 else 0) :=
        Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (h2 a) (hc a)
    _ = N * ∑ J, ∑ a, (if Pt (β a) J then c a * v a J ^ 2 else 0) := by
        have e : ∀ a, c a * (N * ∑ J, if Pt (β a) J then v a J ^ 2 else 0) =
            N * ∑ J, (if Pt (β a) J then c a * v a J ^ 2 else 0) := fun a => by
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun J _ => ?_
          split_ifs <;> ring
        simp only [e]
        rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ N * ∑ J, (N * (α ^ 2 * ∑ b, if β b = J then c b * f b ^ 2 else 0)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun J _ => h3 J) (Nat.cast_nonneg _)
    _ = (N * α) ^ 2 * ∑ a, c a * f a ^ 2 := by
        rw [← Finset.mul_sum, ← Finset.mul_sum, hfib (fun b => c b * f b ^ 2)]
        ring

/-! ### The contraction bound -/

/-- The restriction of `P` to a set of pairs is a contraction of `L²(c)`. -/
private theorem shell_contract {d : SpatialData l} (hd : d.IsMarkov)
    (S : Site l → Site l → Prop) [DecidableRel S] (f : Site l → ℝ) :
    ∑ a, d.c a * (∑ e, (if S a e then d.P a e else 0) * f e) ^ 2 ≤ d.sqNorm f := by
  have hP0 : ∀ a e, 0 ≤ d.P a e := fun a e => mul_nonneg (hd.2.2.1 a e) (hd.1 e).le
  have hcol : ∀ e, ∑ a, d.c a * d.D a e = 1 := fun e => by
    rw [← hd.2.2.2 e]
    exact Finset.sum_congr rfl fun a _ => by rw [shell_D_symm hd, mul_comm]
  have h1 : ∀ a, (∑ e, (if S a e then d.P a e else 0) * f e) ^ 2 ≤ ∑ e, d.P a e * f e ^ 2 := by
    intro a
    have h := shell_cs Finset.univ (d.P a) (fun _ => 1) (fun e => if S a e then f e else 0)
      (hP0 a)
    have e1 : ∀ e, (if S a e then d.P a e else 0) * f e =
        d.P a e * 1 * (if S a e then f e else 0) := fun e => by split_ifs <;> ring
    have e2 : ∑ e, d.P a e * 1 ^ 2 = 1 := by
      simp only [one_pow, mul_one, SpatialData.P]; exact hd.2.2.2 a
    simp only [e1]
    refine h.trans ?_
    rw [e2, one_mul]
    refine Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_left ?_ (hP0 a e)
    split_ifs <;> simp [sq_nonneg]
  calc ∑ a, d.c a * (∑ e, (if S a e then d.P a e else 0) * f e) ^ 2
      ≤ ∑ a, d.c a * ∑ e, d.P a e * f e ^ 2 :=
        Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (h1 a) (hd.1 a).le
    _ = ∑ e, d.c e * f e ^ 2 * ∑ a, d.c a * d.D a e := by
        simp only [Finset.mul_sum, SpatialData.P]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun a _ => by ring
    _ = d.sqNorm f := by simp only [hcol, mul_one, SpatialData.sqNorm]

/-! ### The transition mass between partner boxes -/

/-- The transition mass from the box of `a₀` to the box of `b₀`, for boxes of side between
`s` and `2s` with `s ≤ max(1, Rℓ/50)` and `Rℓ ≤ dist(a₀, b₀)`, is bounded uniformly. For
`R < 20` it is at most the box mass; for `R ≥ 20` it is at most twice the energy of a cutoff
constant on the cells of a comparable grid, equal to one on the first box and to zero on the
second. -/
private theorem shell_mass (κm κp mlo mhi b B : ℝ) (hκ : 0 < κm ∧ κm ≤ 1 / 4 ∧ 4 ≤ κp)
    (hm : 0 < mlo ∧ mlo ≤ mhi) (hB : 0 < B) {d : SpatialData l} (hd : d.IsMarkov) {ℓ : ℝ}
    (h2 : 2 ≤ ℓ) (hl : ℓ ≤ l)
    (hG : ∀ G : CellGrid l, G.Comparable κm κp ℓ →
      (∀ I, mlo ≤ G.cellMass d.c I ∧ G.cellMass d.c I ≤ mhi) ∧
        ∀ f, b * G.form d.c f ≤ d.energy f ∧ d.energy f ≤ B * G.form d.c f)
    {R : ℝ} (hR : 1 ≤ R) {kb s : ℕ} (hs : 1 ≤ s) (hsR : (s : ℝ) ≤ max 1 (R * ℓ / 50))
    {bz : ZMod l → Fin kb} {bst : Fin kb → ZMod l} {blen : Fin kb → ℕ}
    (hP : ∀ i, s ≤ blen i ∧ blen i < 2 * s ∧ ∀ t, bz t = i ↔ (t - bst i).val < blen i)
    {a₀ b₀ : Site l} (hab : R * ℓ ≤ torusDist a₀ b₀) :
    ∑ a, ∑ e, (if (bz a.1, bz a.2) = (bz a₀.1, bz a₀.2) ∧ (bz e.1, bz e.2) = (bz b₀.1, bz b₀.2)
      then d.c a * d.D a e * d.c e else 0) ≤ 1036800 * B + 100 * mhi := by
  classical
  have hℓ0 : 0 < ℓ := by linarith
  obtain ⟨n, hn⟩ : ∃ n, ⌊ℓ⌋₊ = n := ⟨_, rfl⟩
  have hnℓ : (n : ℝ) ≤ ℓ := hn ▸ Nat.floor_le hℓ0.le
  have hℓn : ℓ < n + 1 := hn ▸ Nat.lt_floor_add_one ℓ
  have hn2 : 2 ≤ n := hn ▸ Nat.le_floor (by exact_mod_cast h2)
  have hn2' : (2 : ℝ) ≤ n := by exact_mod_cast hn2
  have hnl : n ≤ l := by exact_mod_cast hnℓ.trans hl
  obtain ⟨k, cz, st, len, hcz⟩ := shell_arcPart n (by omega) hnl
  have hcomp : (⟨k, k, cz, cz⟩ : CellGrid l).Comparable κm κp ℓ := by
    have h : ArcComparable cz κm κp ℓ := fun i => by
      obtain ⟨h1, h2', h3, h4⟩ := hcz i
      have h1' : (n : ℝ) ≤ len i := by exact_mod_cast h1
      have h2'' : (len i : ℝ) + 1 ≤ 2 * n := by exact_mod_cast h2'
      refine ⟨st i, len i, by omega, h3, h4, Or.inl ?_, ?_⟩
      · nlinarith [hκ.1, hκ.2.1]
      · nlinarith [hκ.2.2]
    exact ⟨h, h⟩
  obtain ⟨hmass, hform⟩ := hG _ hcomp
  -- distances to corners
  have hcz' : ∀ i, 0 < len i ∧ len i < 2 * n ∧ ∀ t, cz t = i ↔ (t - st i).val < len i :=
    fun i => ⟨by have := (hcz i).1; omega, (hcz i).2.1, (hcz i).2.2.2⟩
  have hbz' : ∀ i, 0 < blen i ∧ blen i < 2 * s ∧ ∀ t, bz t = i ↔ (t - bst i).val < blen i :=
    fun i => ⟨by have := (hP i).1; omega, (hP i).2.1, (hP i).2.2⟩
  have hF1 : ∀ a : Site l, (torusDist a (st (cz a.1), st (cz a.2)) : ℝ) < 2 * n := fun a => by
    exact_mod_cast shell_corner_dist hcz' a
  obtain ⟨o, ho⟩ : ∃ o : Site l, (bst (bz a₀.1), bst (bz a₀.2)) = o := ⟨_, rfl⟩
  have hF2 : ∀ a : Site l, (bz a.1, bz a.2) = (bz a₀.1, bz a₀.2) → (torusDist a o : ℝ) < 2 * s :=
    fun a ha => by
      have h := shell_corner_dist hbz' a
      have e1 : bz a.1 = bz a₀.1 := congrArg Prod.fst ha
      have e2 : bz a.2 = bz a₀.2 := congrArg Prod.snd ha
      rw [e1, e2, ho] at h
      exact_mod_cast h
  have hF3 : ∀ e : Site l, (bz e.1, bz e.2) = (bz b₀.1, bz b₀.2) →
      (torusDist e b₀ : ℝ) < 2 * s := fun e he => by
    exact_mod_cast shell_cell_dist (fun i => ⟨(hP i).2.1, (hP i).2.2⟩) he
  have tri : ∀ a e f : Site l, (torusDist a f : ℝ) ≤ torusDist a e + torusDist e f :=
    fun a e f => by exact_mod_cast shell_dist_tri a e f
  have sym : ∀ a e : Site l, (torusDist a e : ℝ) = torusDist e a := fun a e => by
    rw [shell_dist_symm]
  have hD0 : ∀ a e, 0 ≤ d.c a * d.D a e * d.c e := fun a e =>
    mul_nonneg (mul_nonneg (hd.1 a).le (hd.2.2.1 a e)) (hd.1 e).le
  have hfib : ∀ F : Site l → ℝ,
      ∑ I : Fin k × Fin k, ∑ a : Site l, (if (cz a.1, cz a.2) = I then F a else 0) = ∑ a, F a :=
    fun F => by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun a _ => by simp
  have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast hs
  rcases lt_or_ge R 20 with hR20 | hR20
  · -- bounded `R`: the mass of the first box
    have hsn : (s : ℝ) ≤ n := hsR.trans (max_le (by linarith) (by nlinarith))
    have hTM : ∑ a, ∑ e, (if (bz a.1, bz a.2) = (bz a₀.1, bz a₀.2) ∧
        (bz e.1, bz e.2) = (bz b₀.1, bz b₀.2) then d.c a * d.D a e * d.c e else 0) ≤
        ∑ a : Site l, (if (bz a.1, bz a.2) = (bz a₀.1, bz a₀.2) then d.c a else 0) := by
      refine Finset.sum_le_sum fun a _ => ?_
      split_ifs with ha
      · calc _ ≤ ∑ e, d.c a * d.D a e * d.c e := Finset.sum_le_sum fun e _ => by
              split_ifs
              · exact le_rfl
              · exact hD0 a e
          _ = d.c a := by
              simp only [mul_assoc, ← Finset.mul_sum]; rw [hd.2.2.2 a, mul_one]
      · exact le_of_eq (Finset.sum_eq_zero fun e _ => by simp [ha])
    obtain ⟨M, hM⟩ : ∃ M : Finset (Fin k × Fin k), Finset.univ.filter
        (fun I : Fin k × Fin k => torusDist (st I.1, st I.2) o ≤ 2 * n + 2 * s) = M := ⟨_, rfl⟩
    have hMc : (M.card : ℝ) ≤ 100 := by
      have h := shell_cell_card (by omega) (fun i => ⟨(hcz i).1, (hcz i).2.2.2⟩) o (2 * n + 2 * s)
      rw [hM] at h
      refine h.trans ?_
      have e : ((2 * (2 * n + 2 * s) + 1 : ℕ) : ℝ) / n + 1 ≤ 10 := by
        rw [div_add_one (by positivity), div_le_iff₀ (by positivity)]
        push_cast; nlinarith
      nlinarith [div_nonneg (show (0 : ℝ) ≤ ((2 * (2 * n + 2 * s) + 1 : ℕ) : ℝ) by positivity)
        (show (0 : ℝ) ≤ n by positivity)]
    have hbox : ∀ a : Site l, (bz a.1, bz a.2) = (bz a₀.1, bz a₀.2) → (cz a.1, cz a.2) ∈ M :=
      fun a ha => by
      rw [← hM, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      have h1 := hF1 a
      have h2' := hF2 a ha
      have h3 := tri (st (cz a.1), st (cz a.2)) a o
      rw [sym] at h1
      have : (torusDist (st (cz a.1), st (cz a.2)) o : ℝ) < 2 * n + 2 * s := by linarith
      exact_mod_cast this.le
    calc _ ≤ ∑ a, (if (bz a.1, bz a.2) = (bz a₀.1, bz a₀.2) then d.c a else 0) := hTM
      _ ≤ ∑ a, (if (cz a.1, cz a.2) ∈ M then d.c a else 0) := Finset.sum_le_sum fun a _ => by
          split_ifs with h1 h2'
          · exact le_rfl
          · exact absurd (hbox a h1) h2'
          · exact (hd.1 a).le
          · exact le_rfl
      _ = ∑ I, (if I ∈ M then (⟨k, k, cz, cz⟩ : CellGrid l).cellMass d.c I else 0) := by
          rw [← hfib]
          refine Finset.sum_congr rfl fun I _ => ?_
          simp only [CellGrid.cellMass, CellGrid.cell]
          split_ifs with hI
          · refine Finset.sum_congr rfl fun a _ => ?_
            by_cases h : (cz a.1, cz a.2) = I
            · simp [h, hI]
            · simp [h]
          · refine Finset.sum_eq_zero fun a _ => ?_
            by_cases h : (cz a.1, cz a.2) = I
            · simp [h, hI]
            · simp [h]
      _ = ∑ I ∈ M, (⟨k, k, cz, cz⟩ : CellGrid l).cellMass d.c I := by
          rw [Finset.sum_ite_mem, Finset.univ_inter]
      _ ≤ ∑ _I ∈ M, mhi := Finset.sum_le_sum fun I _ => (hmass I).2
      _ = M.card * mhi := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 100 * mhi := mul_le_mul_of_nonneg_right hMc (hm.1.trans_le hm.2).le
      _ ≤ 1036800 * B + 100 * mhi := by linarith
  · -- large `R`: a cutoff constant on the cells of the comparable grid
    have hR2 : (2 : ℝ) ≤ R := by linarith
    have hRℓ : 40 ≤ R * ℓ := by nlinarith
    have hs' : (s : ℝ) ≤ 1 + R * ℓ / 50 := hsR.trans (max_le (by linarith) (by linarith))
    have hnR : 20 * (n : ℝ) ≤ R * ℓ := by nlinarith
    obtain ⟨r₁, hr₁⟩ : ∃ r₁ : ℝ, 2 * n + 2 * s = r₁ := ⟨_, rfl⟩
    obtain ⟨r₂, hr₂⟩ : ∃ r₂ : ℝ, R * ℓ - 2 * n - 4 * s = r₂ := ⟨_, rfl⟩
    have hgap : R * ℓ / 2 ≤ r₂ - r₁ := by rw [← hr₁, ← hr₂]; linarith
    have hgap0 : 0 < r₂ - r₁ := by linarith
    obtain ⟨Φ, hΦ⟩ : ∃ Φ : Site l → ℝ,
        (fun y => min (max ((r₂ - torusDist y o) / (r₂ - r₁)) 0) 1) = Φ := ⟨_, rfl⟩
    have hΦ1 : ∀ y, (torusDist y o : ℝ) ≤ r₁ → Φ y = 1 := fun y hy => by
      rw [← hΦ]
      refine min_eq_right (le_max_of_le_left ?_)
      rw [le_div_iff₀ hgap0]; linarith
    have hΦ0 : ∀ y, r₂ ≤ (torusDist y o : ℝ) → Φ y = 0 := fun y hy => by
      rw [← hΦ]
      dsimp only
      have : (r₂ - torusDist y o) / (r₂ - r₁) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by linarith) hgap0.le
      rw [max_eq_right this, min_eq_left zero_le_one]
    have hΦlip : ∀ y y', |Φ y - Φ y'| ≤ torusDist y y' / (r₂ - r₁) := fun y y' => by
      rw [← hΦ]
      refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
      rw [sub_self, abs_zero]
      refine max_le ((abs_max_sub_max_le_abs _ _ _).trans ?_) (by positivity)
      rw [← sub_div, abs_div, abs_of_pos hgap0]
      refine div_le_div_of_nonneg_right ?_ hgap0.le
      rw [abs_le]
      have h1 := tri y y' o
      have h2 := tri y' y o
      rw [sym y' y] at h2
      constructor <;> linarith
    obtain ⟨ψ, hψ⟩ : ∃ ψ : Fin k × Fin k → ℝ, (fun I => Φ (st I.1, st I.2)) = ψ := ⟨_, rfl⟩
    -- the cutoff is one on the first box and zero on the second
    have hφ1 : ∀ a : Site l, (bz a.1, bz a.2) = (bz a₀.1, bz a₀.2) → ψ (cz a.1, cz a.2) = 1 :=
      fun a ha => by
        rw [← hψ]
        refine hΦ1 _ ?_
        have h1 := hF1 a
        have h3 := tri (st (cz a.1), st (cz a.2)) a o
        rw [sym] at h1
        linarith [hF2 a ha]
    have hφ0 : ∀ e : Site l, (bz e.1, bz e.2) = (bz b₀.1, bz b₀.2) → ψ (cz e.1, cz e.2) = 0 :=
      fun e he => by
        rw [← hψ]
        refine hΦ0 _ ?_
        have h1 := tri a₀ o e
        have h2 := tri a₀ e b₀
        have h3 := tri e (st (cz e.1), st (cz e.2)) o
        have h4 := hF1 e
        have h5 := hF2 a₀ rfl
        have h6 := hF3 e he
        rw [sym o e] at h1
        linarith
    have hTM := shell_mass_le_energy hd (fun a => (bz a.1, bz a.2) = (bz a₀.1, bz a₀.2))
      (fun e => (bz e.1, bz e.2) = (bz b₀.1, bz b₀.2)) (fun a => ψ (cz a.1, cz a.2)) hφ1 hφ0
    have hE := (hform (fun a => ψ (cz a.1, cz a.2))).2
    have hpos : ∀ I, 0 < (⟨k, k, cz, cz⟩ : CellGrid l).cellMass d.c I :=
      fun I => hm.1.trans_le (hmass I).1
    have hF := shell_form_const ⟨k, k, cz, cz⟩ d.c hpos ψ
    change (⟨k, k, cz, cz⟩ : CellGrid l).form d.c (fun a => ψ (cz a.1, cz a.2)) = _ at hF
    rw [hF] at hE
    -- the neighbour sum
    obtain ⟨S, hS⟩ : ∃ S : Finset (Fin k × Fin k), Finset.univ.filter
        (fun I : Fin k × Fin k => torusDist (st I.1, st I.2) o ≤ ⌊2 * R * ℓ⌋₊) = S := ⟨_, rfl⟩
    have hSc : (S.card : ℝ) ≤ (8 * R + 2) ^ 2 := by
      have h := shell_cell_card (by omega) (fun i => ⟨(hcz i).1, (hcz i).2.2.2⟩) o ⌊2 * R * ℓ⌋₊
      rw [hS] at h
      refine h.trans (pow_le_pow_left₀ (by positivity) ?_ 2)
      have hfl : (⌊2 * R * ℓ⌋₊ : ℝ) ≤ 2 * R * ℓ := Nat.floor_le (by positivity)
      have e : ((2 * ⌊2 * R * ℓ⌋₊ + 1 : ℕ) : ℝ) / n ≤ 8 * R + 1 := by
        rw [div_le_iff₀ (by positivity)]
        push_cast
        nlinarith
      linarith
    have hNb : ∀ I : Fin k × Fin k, ((Finset.univ.filter fun I' : Fin k × Fin k =>
        torusDist (st I'.1, st I'.2) (st I.1, st I.2) ≤ 4 * n).card : ℝ) ≤ 100 := fun I => by
      have h := shell_cell_card (by omega) (fun i => ⟨(hcz i).1, (hcz i).2.2.2⟩)
        (st I.1, st I.2) (4 * n)
      refine h.trans ?_
      have e : ((2 * (4 * n) + 1 : ℕ) : ℝ) / n ≤ 9 := by
        rw [div_le_iff₀ (by positivity)]
        push_cast
        nlinarith
      nlinarith [div_nonneg (show (0 : ℝ) ≤ ((2 * (4 * n) + 1 : ℕ) : ℝ) by positivity)
        (show (0 : ℝ) ≤ n by positivity)]
    have hterm : ∀ I I' : Fin k × Fin k,
        (if (⟨k, k, cz, cz⟩ : CellGrid l).Adj I I' then (ψ I - ψ I') ^ 2 else 0) ≤
          if I ∈ S ∧ torusDist (st I'.1, st I'.2) (st I.1, st I.2) ≤ 4 * n then 64 / R ^ 2
            else 0 := fun I I' => by
      have h64 : (0 : ℝ) ≤ 64 / R ^ 2 := by positivity
      by_cases hadj : (⟨k, k, cz, cz⟩ : CellGrid l).Adj I I'
      · simp only [hadj, ↓reduceIte]
        obtain ⟨-, a, e, ha, he, hae⟩ := hadj
        change (cz a.1, cz a.2) = I at ha
        change (cz e.1, cz e.2) = I' at he
        have hd1 := shell_corner_dist hcz' a
        have hd2 := shell_corner_dist hcz' e
        rw [show cz a.1 = I.1 from congrArg Prod.fst ha,
          show cz a.2 = I.2 from congrArg Prod.snd ha] at hd1
        rw [show cz e.1 = I'.1 from congrArg Prod.fst he,
          show cz e.2 = I'.2 from congrArg Prod.snd he] at hd2
        have hzz : torusDist (st I'.1, st I'.2) (st I.1, st I.2) ≤ 4 * n := by
          have t1 := shell_dist_tri (st I'.1, st I'.2) e (st I.1, st I.2)
          have t2 := shell_dist_tri e a (st I.1, st I.2)
          rw [shell_dist_symm _ e] at t1
          rw [shell_dist_symm e a] at t2
          omega
        have hz : (torusDist (st I.1, st I.2) (st I'.1, st I'.2) : ℝ) ≤ 4 * n := by
          rw [shell_dist_symm]; exact_mod_cast hzz
        have hlip : (ψ I - ψ I') ^ 2 ≤ 64 / R ^ 2 := by
          have h := hΦlip (st I.1, st I.2) (st I'.1, st I'.2)
          have h8 : |Φ (st I.1, st I.2) - Φ (st I'.1, st I'.2)| ≤ 8 / R := by
            refine h.trans ?_
            rw [div_le_div_iff₀ hgap0 (by positivity)]
            have e1 := mul_le_mul_of_nonneg_right hz (show (0 : ℝ) ≤ R by linarith)
            have e2 := mul_le_mul_of_nonneg_right hnℓ (show (0 : ℝ) ≤ R by linarith)
            linarith
          rw [← hψ]
          dsimp only
          rw [← sq_abs, show (64 : ℝ) / R ^ 2 = (8 / R) ^ 2 by ring]
          exact pow_le_pow_left₀ (abs_nonneg _) h8 2
        by_cases heq : ψ I = ψ I'
        · rw [heq, sub_self]
          split_ifs <;> norm_num [h64]
        · have hnear : (torusDist (st I.1, st I.2) o : ℝ) < r₂ + 4 * n := by
            by_contra hcon
            push Not at hcon
            have h1 : r₂ ≤ torusDist (st I.1, st I.2) o := by linarith
            have h2 : r₂ ≤ torusDist (st I'.1, st I'.2) o := by
              have := tri (st I.1, st I.2) (st I'.1, st I'.2) o
              linarith
            exact heq (by rw [← hψ]; dsimp only; rw [hΦ0 _ h1, hΦ0 _ h2])
          have hIS : I ∈ S := by
            rw [← hS, Finset.mem_filter]
            refine ⟨Finset.mem_univ _, Nat.le_floor ?_⟩
            rw [← hr₂] at hnear
            have : (0 : ℝ) ≤ s := by positivity
            linarith
          rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hIS, hzz⟩)]
          exact hlip
      · simp only [hadj, ↓reduceIte]
        split_ifs
        · exact h64
        · exact le_rfl
    have hsum : ∑ I, ∑ I',
        (if (⟨k, k, cz, cz⟩ : CellGrid l).Adj I I' then (ψ I - ψ I') ^ 2 else 0) ≤ 518400 := by
      have hR0 : 0 < R := by linarith
      calc _ ≤ ∑ I, ∑ I' : Fin k × Fin k, (if I ∈ S ∧
            torusDist (st I'.1, st I'.2) (st I.1, st I.2) ≤ 4 * n then 64 / R ^ 2 else 0) :=
            Finset.sum_le_sum fun I _ => Finset.sum_le_sum fun I' _ => hterm I I'
        _ ≤ ∑ I, (if I ∈ S then 100 * (64 / R ^ 2) else 0) := Finset.sum_le_sum fun I _ => by
            by_cases hI : I ∈ S
            · simp only [hI, true_and, ↓reduceIte]
              rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
              exact mul_le_mul_of_nonneg_right (hNb I) (by positivity)
            · simp [hI]
        _ = S.card * (100 * (64 / R ^ 2)) := by
            rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
        _ ≤ (8 * R + 2) ^ 2 * (100 * (64 / R ^ 2)) :=
            mul_le_mul_of_nonneg_right hSc (by positivity)
        _ ≤ 81 * R ^ 2 * (100 * (64 / R ^ 2)) :=
            mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
        _ = 518400 := by field_simp; ring
    calc _ ≤ 2 * d.energy (fun a => ψ (cz a.1, cz a.2)) := hTM
      _ ≤ 2 * (B * 518400) := by
          have := mul_le_mul_of_nonneg_left hsum hB.le
          linarith
      _ ≤ 1036800 * B + 100 * mhi := by
          have : 0 ≤ mhi := (hm.1.trans_le hm.2).le
          linarith

/-! ### Partners and the bound for `K > 0` -/

/-- A box of side between `s` and `2s` meets at most `410²` boxes through pairs at distance less
than `D ≤ 200s`. -/
private theorem shell_partner_card {kb s : ℕ} (hs : 1 ≤ s) {bz : ZMod l → Fin kb}
    {bst : Fin kb → ZMod l} {blen : Fin kb → ℕ}
    (hP : ∀ i, s ≤ blen i ∧ blen i < 2 * s ∧ ∀ t, bz t = i ↔ (t - bst i).val < blen i)
    {D : ℝ} (hD : 0 ≤ D) (hDs : D ≤ 200 * s) (Pt : Fin kb × Fin kb → Fin kb × Fin kb → Prop)
    [DecidableRel Pt]
    (hPt : ∀ I J, Pt I J → ∃ a e : Site l, (bz a.1, bz a.2) = I ∧ (bz e.1, bz e.2) = J ∧
      (torusDist a e : ℝ) < D) (I : Fin kb × Fin kb) :
    (Finset.univ.filter fun J => Pt I J).card ≤ 168100 := by
  have hbz' : ∀ i, 0 < blen i ∧ blen i < 2 * s ∧ ∀ t, bz t = i ↔ (t - bst i).val < blen i :=
    fun i => ⟨by have := (hP i).1; omega, (hP i).2.1, (hP i).2.2⟩
  have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hsub : (Finset.univ.filter fun J => Pt I J) ⊆ Finset.univ.filter
      (fun J : Fin kb × Fin kb => torusDist (bst J.1, bst J.2) (bst I.1, bst I.2) ≤
        ⌊4 * s + D⌋₊) := by
    intro J hJ
    obtain ⟨a, e, ha, he, hae⟩ := hPt I J (Finset.mem_filter.1 hJ).2
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, Nat.le_floor ?_⟩
    have h1 := shell_corner_dist hbz' a
    have h2 := shell_corner_dist hbz' e
    rw [show bz a.1 = I.1 from congrArg Prod.fst ha, show bz a.2 = I.2 from congrArg Prod.snd ha]
      at h1
    rw [show bz e.1 = J.1 from congrArg Prod.fst he, show bz e.2 = J.2 from congrArg Prod.snd he]
      at h2
    have t1 := shell_dist_tri (bst J.1, bst J.2) e (bst I.1, bst I.2)
    have t2 := shell_dist_tri e a (bst I.1, bst I.2)
    rw [shell_dist_symm _ e] at t1
    rw [shell_dist_symm e a] at t2
    have h1' : (torusDist a (bst I.1, bst I.2) : ℝ) < 2 * s := by exact_mod_cast h1
    have h2' : (torusDist e (bst J.1, bst J.2) : ℝ) < 2 * s := by exact_mod_cast h2
    have t1' : (torusDist (bst J.1, bst J.2) (bst I.1, bst I.2) : ℝ) ≤
        torusDist e (bst J.1, bst J.2) + torusDist e (bst I.1, bst I.2) := by exact_mod_cast t1
    have t2' : (torusDist e (bst I.1, bst I.2) : ℝ) ≤
        torusDist a e + torusDist a (bst I.1, bst I.2) := by exact_mod_cast t2
    linarith
  have h := shell_cell_card hs (fun i => ⟨(hP i).1, (hP i).2.2⟩) (bst I.1, bst I.2) ⌊4 * s + D⌋₊
  have hfl : (⌊4 * s + D⌋₊ : ℝ) ≤ 4 * s + D := Nat.floor_le (by positivity)
  have e : ((2 * ⌊4 * s + D⌋₊ + 1 : ℕ) : ℝ) / s ≤ 409 := by
    rw [div_le_iff₀ (by positivity)]
    push_cast
    linarith
  have hc : ((Finset.univ.filter fun J => Pt I J).card : ℝ) ≤ 168100 := by
    refine (Nat.cast_le.2 (Finset.card_le_card hsub)).trans (h.trans ?_)
    have : ((2 * ⌊4 * s + D⌋₊ + 1 : ℕ) : ℝ) / s + 1 ≤ 410 := by linarith
    have h0 : (0 : ℝ) ≤ ((2 * ⌊4 * s + D⌋₊ + 1 : ℕ) : ℝ) / s + 1 := by positivity
    nlinarith
  exact_mod_cast hc

/-- The shell bound at `K > 0`: if every row of the restricted density has squared `L²(c)` norm at
most `x³`, the restricted kernel has norm at most `410²x(2 + C_T)` on `L²(c)`. -/
private theorem shell_main (κm κp mlo mhi b B : ℝ) (hκ : 0 < κm ∧ κm ≤ 1 / 4 ∧ 4 ≤ κp)
    (hm : 0 < mlo ∧ mlo ≤ mhi) (hB : 0 < B) {d : SpatialData l} (hd : d.IsMarkov) {ℓ : ℝ}
    (h2 : 2 ≤ ℓ) (hl : ℓ ≤ l)
    (hG : ∀ G : CellGrid l, G.Comparable κm κp ℓ →
      (∀ I, mlo ≤ G.cellMass d.c I ∧ G.cellMass d.c I ≤ mhi) ∧
        ∀ f, b * G.form d.c f ≤ d.energy f ∧ d.energy f ≤ B * G.form d.c f)
    {R x : ℝ} (hR : 1 ≤ R) (hx : 0 < x)
    (hrow : ∀ a, ∑ e, d.c e * (if R ≤ SpatialData.rho ℓ a e ∧ SpatialData.rho ℓ a e < 2 * R
      then d.D a e else 0) ^ 2 ≤ x ^ 3) (f : Site l → ℝ) :
    ∑ a, d.c a * (∑ e, (if R ≤ SpatialData.rho ℓ a e ∧ SpatialData.rho ℓ a e < 2 * R then
      d.P a e else 0) * f e) ^ 2 ≤
      (168100 * (x * (2 + (1036800 * B + 100 * mhi)))) ^ 2 * d.sqNorm f := by
  classical
  have hℓ0 : 0 < ℓ := by linarith
  have hsq0 : 0 ≤ d.sqNorm f := Finset.sum_nonneg fun a _ => mul_nonneg (hd.1 a).le (sq_nonneg _)
  have hsh : ∀ a e : Site l, (R ≤ SpatialData.rho ℓ a e ∧ SpatialData.rho ℓ a e < 2 * R) ↔
      (R * ℓ ≤ torusDist a e ∧ (torusDist a e : ℝ) < 2 * R * ℓ) := fun a e => by
    simp only [SpatialData.rho, le_div_iff₀ hℓ0, div_lt_iff₀ hℓ0]
  have hshs : ∀ a e : Site l, (R ≤ SpatialData.rho ℓ a e ∧ SpatialData.rho ℓ a e < 2 * R) ↔
      (R ≤ SpatialData.rho ℓ e a ∧ SpatialData.rho ℓ e a < 2 * R) := fun a e => by
    simp only [SpatialData.rho, shell_dist_symm a e]
  by_cases hne : ∃ a₀ b₀ : Site l,
      R ≤ SpatialData.rho ℓ a₀ b₀ ∧ SpatialData.rho ℓ a₀ b₀ < 2 * R
  swap
  · have h0 : ∀ a, ∑ e, (if R ≤ SpatialData.rho ℓ a e ∧ SpatialData.rho ℓ a e < 2 * R then
        d.P a e else 0) * f e = 0 := fun a => Finset.sum_eq_zero fun e _ => by
      rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h => hne ⟨a, e, h⟩)), zero_mul]
    simp only [h0]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      Finset.sum_const_zero]
    positivity
  obtain ⟨a₀, b₀, hab⟩ := hne
  have hab' := (hsh a₀ b₀).1 hab
  have hlt : (torusDist a₀ b₀ : ℝ) < l := by exact_mod_cast shell_dist_lt a₀ b₀
  obtain ⟨s, hsdef⟩ : ∃ s, max 1 ⌊R * ℓ / 50⌋₊ = s := ⟨_, rfl⟩
  have hs1 : 1 ≤ s := hsdef ▸ le_max_left _ _
  have hfl : (⌊R * ℓ / 50⌋₊ : ℝ) ≤ R * ℓ / 50 := Nat.floor_le (by positivity)
  have hsR : (s : ℝ) ≤ max 1 (R * ℓ / 50) := by
    rw [← hsdef]; push_cast; exact max_le_max le_rfl hfl
  have hsl : s ≤ l := by
    rw [← hsdef]
    refine max_le NeZero.one_le ?_
    have : (⌊R * ℓ / 50⌋₊ : ℝ) ≤ l := by linarith
    exact_mod_cast this
  have hDs : 2 * R * ℓ ≤ 200 * s := by
    have hs' : (⌊R * ℓ / 50⌋₊ : ℝ) ≤ s := by rw [← hsdef]; exact_mod_cast le_max_right _ _
    have hs1' : (1 : ℝ) ≤ s := by exact_mod_cast hs1
    have := Nat.lt_floor_add_one (R * ℓ / 50)
    rcases lt_or_ge (R * ℓ / 50) 2 with h | h
    · linarith
    · linarith
  obtain ⟨kb, bz, bst, blen, hbz⟩ := shell_arcPart s hs1 hsl
  have hP : ∀ i, s ≤ blen i ∧ blen i < 2 * s ∧ ∀ t, bz t = i ↔ (t - bst i).val < blen i :=
    fun i => ⟨(hbz i).1, (hbz i).2.1, (hbz i).2.2.2⟩
  obtain ⟨CT, hCT⟩ : ∃ CT : ℝ, 1036800 * B + 100 * mhi = CT := ⟨_, rfl⟩
  let Pt : Fin kb × Fin kb → Fin kb × Fin kb → Prop := fun I J =>
    ∃ a e : Site l, (bz a.1, bz a.2) = I ∧ (bz e.1, bz e.2) = J ∧
      (R ≤ SpatialData.rho ℓ a e ∧ SpatialData.rho ℓ a e < 2 * R)
  have hQ : ∀ a e : Site l, (if R ≤ SpatialData.rho ℓ a e ∧ SpatialData.rho ℓ a e < 2 * R then
      d.P a e else 0) ≠ 0 → Pt (bz a.1, bz a.2) (bz e.1, bz e.2) := fun a e h => by
    by_cases hs : R ≤ SpatialData.rho ℓ a e ∧ SpatialData.rho ℓ a e < 2 * R
    · exact ⟨a, e, rfl, rfl, hs⟩
    · exact absurd (ite_eq_right_of_eq_false _ _ (eq_false hs)) h
  have hblock : ∀ I J, Pt I J → ∀ g : Site l → ℝ,
      ∑ a, (if (bz a.1, bz a.2) = I then d.c a * (∑ e, if (bz e.1, bz e.2) = J then
        (if R ≤ SpatialData.rho ℓ a e ∧ SpatialData.rho ℓ a e < 2 * R then d.P a e else 0) *
          g e else 0) ^ 2 else 0) ≤
        (x * (2 + CT)) ^ 2 * ∑ e, if (bz e.1, bz e.2) = J then d.c e * g e ^ 2 else 0 := by
    rintro I J ⟨a₁, b₁, rfl, rfl, hsh₁⟩ g
    obtain ⟨k, hk⟩ : ∃ k : Site l → Site l → ℝ, (fun a e =>
        if (bz a.1, bz a.2) = (bz a₁.1, bz a₁.2) ∧ (bz e.1, bz e.2) = (bz b₁.1, bz b₁.2) ∧
          (R ≤ SpatialData.rho ℓ a e ∧ SpatialData.rho ℓ a e < 2 * R) then d.D a e else 0) = k :=
      ⟨_, rfl⟩
    have hk0 : ∀ a e, 0 ≤ k a e := fun a e => by
      rw [← hk]; dsimp only; split_ifs
      · exact hd.2.2.1 a e
      · exact le_rfl
    have hksq : ∀ a e, k a e ^ 2 ≤ (if R ≤ SpatialData.rho ℓ a e ∧
        SpatialData.rho ℓ a e < 2 * R then d.D a e else 0) ^ 2 := fun a e => by
      rw [← hk]; dsimp only
      split_ifs with h1 h2
      · exact le_rfl
      · exact absurd h1.2.2 h2
      · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]; exact sq_nonneg _
      · exact le_rfl
    have hrow' : ∀ a, ∑ e, d.c e * k a e ^ 2 ≤ x ^ 3 := fun a =>
      le_trans (Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (hksq a e) (hd.1 e).le)
        (hrow a)
    have hcol' : ∀ e, ∑ a, d.c a * k a e ^ 2 ≤ x ^ 3 := fun e => by
      refine le_trans (Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left ?_ (hd.1 a).le)
        (hrow e)
      refine (hksq a e).trans (le_of_eq ?_)
      simp only [hshs a e, shell_D_symm hd a e]
    have htot : ∑ a, ∑ e, d.c a * k a e * d.c e ≤ CT := by
      rw [← hCT]
      refine le_trans (Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun e _ => ?_)
        (shell_mass κm κp mlo mhi b B hκ hm hB hd h2 hl hG hR hs1 hsR hP ((hsh a₁ b₁).1 hsh₁).1)
      rw [← hk]; dsimp only
      split_ifs with h1 h2 h2
      · exact le_rfl
      · exact absurd ⟨h1.1, h1.2.1⟩ h2
      · simp only [mul_zero, zero_mul]
        exact mul_nonneg (mul_nonneg (hd.1 a).le (hd.2.2.1 a e)) (hd.1 e).le
      · simp
    have hblk := shell_block d.c hd.1 k hk0 hx hrow' hcol' htot
      (fun e => if (bz e.1, bz e.2) = (bz b₁.1, bz b₁.2) then g e else 0)
    refine le_trans (le_of_eq ?_) (hblk.trans (le_of_eq ?_))
    · refine Finset.sum_congr rfl fun a _ => ?_
      by_cases ha : (bz a.1, bz a.2) = (bz a₁.1, bz a₁.2)
      · rw [ite_eq_left_of_eq_true _ _ (eq_true ha)]
        congr 2
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [← hk]; dsimp only
        by_cases he : (bz e.1, bz e.2) = (bz b₁.1, bz b₁.2)
        · by_cases hs : R ≤ SpatialData.rho ℓ a e ∧ SpatialData.rho ℓ a e < 2 * R
          · simp only [ha, he, hs, and_self, ↓reduceIte, SpatialData.P]
          · simp only [ha, he, hs, and_false, ↓reduceIte, zero_mul]
        · simp only [he, ↓reduceIte, and_false, false_and, zero_mul, mul_zero]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false ha)]
        have : ∑ e, k a e * d.c e *
            (if (bz e.1, bz e.2) = (bz b₁.1, bz b₁.2) then g e else 0) = 0 :=
          Finset.sum_eq_zero fun e _ => by
            rw [← hk]; dsimp only
            rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h => ha h.1))]; ring
        rw [this]; ring
    · congr 1
      refine Finset.sum_congr rfl fun e _ => ?_
      split_ifs <;> ring
  have hN1 : ∀ I, (Finset.univ.filter fun J => Pt I J).card ≤ 168100 := fun I =>
    shell_partner_card hs1 hP (by positivity) hDs Pt (fun I J ⟨a, e, ha, he, h⟩ =>
      ⟨a, e, ha, he, ((hsh a e).1 h).2⟩) I
  have hN2 : ∀ J, (Finset.univ.filter fun I => Pt I J).card ≤ 168100 := fun J =>
    shell_partner_card hs1 hP (by positivity) hDs (fun J I => Pt I J)
      (fun J I ⟨a, e, ha, he, h⟩ => ⟨e, a, he, ha, by
        rw [shell_dist_symm]; exact ((hsh a e).1 h).2⟩) J
  have h := shell_assemble d.c (fun a => (hd.1 a).le)
    (fun a e => if R ≤ SpatialData.rho ℓ a e ∧ SpatialData.rho ℓ a e < 2 * R then d.P a e else 0)
    (fun a => (bz a.1, bz a.2)) Pt hQ hblock hN1 hN2 f
  rw [hCT]
  unfold SpatialData.sqNorm
  simpa only [Nat.cast_ofNat] using h

/-! ### The shell bound (6.21) -/

/-- (6.21) at one time, at every order `m ≥ 0`: under `b𝒟 ≤ E ≤ B𝒟` and the
cell masses on the comparable grids, `J_m ≤ K` gives `‖P_R‖_{L²(c)} ≤ C min(1, K^{1/3}R^{−2m/3})`
for the shell `R ≤ ρ < 2R`, `R ≥ 1`. -/
theorem spatial_shell (κm κp mlo mhi b B : ℝ) (hκ : 0 < κm ∧ κm ≤ 1 / 4 ∧ 4 ≤ κp)
    (hm : 0 < mlo ∧ mlo ≤ mhi) (hb : 0 < b ∧ b ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ (l : ℕ) [NeZero l] (d : SpatialData l) (ℓ : ℝ), d.IsMarkov → 2 ≤ ℓ →
      ℓ ≤ l → (∀ G : CellGrid l, G.Comparable κm κp ℓ →
        (∀ I, mlo ≤ G.cellMass d.c I ∧ G.cellMass d.c I ≤ mhi) ∧
          ∀ f, b * G.form d.c f ≤ d.energy f ∧ d.energy f ≤ B * G.form d.c f) →
      ∀ (mo : ℕ) (K R : ℝ), 0 ≤ K → 1 ≤ R → d.Jmom ℓ mo ≤ K → ∀ f : Site l → ℝ,
        ∑ a, d.c a * (∑ b, (if R ≤ SpatialData.rho ℓ a b ∧ SpatialData.rho ℓ a b < 2 * R then
          d.P a b else 0) * f b) ^ 2 ≤
          (C * min 1 (K ^ (1 / 3 : ℝ) * R ^ (-(2 * (mo : ℝ) / 3)))) ^ 2 * d.sqNorm f := by
  have hB : 0 < B := hb.1.trans_le hb.2
  have hmhi : 0 < mhi := hm.1.trans_le hm.2
  obtain ⟨C₀, hC₀⟩ : ∃ C₀ : ℝ, 168100 * (2 + (1036800 * B + 100 * mhi)) = C₀ := ⟨_, rfl⟩
  have hC₀0 : 0 ≤ C₀ := by rw [← hC₀]; positivity
  refine ⟨1 + C₀, by linarith, ?_⟩
  intro l _ d ℓ hd h2 hl hG mo K R hK hR hJ f
  have hℓ0 : 0 < ℓ := by linarith
  have hR0 : 0 < R := by linarith
  have hsq0 : 0 ≤ d.sqNorm f := Finset.sum_nonneg fun a _ => mul_nonneg (hd.1 a).le (sq_nonneg _)
  -- the rows of the restricted density
  have hrow : ∀ a, (∑ e, d.c e * (if R ≤ SpatialData.rho ℓ a e ∧ SpatialData.rho ℓ a e < 2 * R
      then d.D a e else 0) ^ 2) * R ^ (2 * mo) ≤ K := fun a => by
    refine le_trans ?_ (le_trans (le_ciSup (f := fun a => ∑ e, d.c e *
      SpatialData.rho ℓ a e ^ (2 * mo) * d.D a e ^ 2) (Set.finite_range _).bddAbove a) hJ)
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun e _ => ?_
    have hρ0 : 0 ≤ SpatialData.rho ℓ a e := div_nonneg (Nat.cast_nonneg _) hℓ0.le
    split_ifs with hs
    · have := pow_le_pow_left₀ hR0.le hs.1 (2 * mo)
      have h0 : 0 ≤ d.c e * d.D a e ^ 2 := mul_nonneg (hd.1 e).le (sq_nonneg _)
      calc d.c e * d.D a e ^ 2 * R ^ (2 * mo) ≤ d.c e * d.D a e ^ 2 *
            SpatialData.rho ℓ a e ^ (2 * mo) := mul_le_mul_of_nonneg_left this h0
        _ = d.c e * SpatialData.rho ℓ a e ^ (2 * mo) * d.D a e ^ 2 := by ring
    · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_mul]
      exact mul_nonneg (mul_nonneg (hd.1 e).le (pow_nonneg hρ0 _)) (sq_nonneg _)
  have hRp : 0 < R ^ (2 * mo) := pow_pos hR0 _
  rcases hK.eq_or_lt with hK0 | hKpos
  · -- `K = 0`: the restricted kernel vanishes
    have hz : ∀ a e, (if R ≤ SpatialData.rho ℓ a e ∧ SpatialData.rho ℓ a e < 2 * R then
        d.D a e else 0) = 0 := fun a e => by
      have h := hrow a
      rw [← hK0] at h
      have h' : ∑ e, d.c e * (if R ≤ SpatialData.rho ℓ a e ∧ SpatialData.rho ℓ a e < 2 * R
          then d.D a e else 0) ^ 2 = 0 :=
        le_antisymm (nonpos_of_mul_nonpos_left h hRp)
          (Finset.sum_nonneg fun e _ => mul_nonneg (hd.1 e).le (sq_nonneg _))
      exact shell_eq_zero hd.1 h' e
    have h0 : ∀ a, ∑ e, (if R ≤ SpatialData.rho ℓ a e ∧ SpatialData.rho ℓ a e < 2 * R then
        d.P a e else 0) * f e = 0 := fun a => Finset.sum_eq_zero fun e _ => by
      have := hz a e
      split_ifs at this ⊢ with hs
      · simp [SpatialData.P, this]
      · ring
    simp only [h0, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      Finset.sum_const_zero]
    positivity
  -- `K > 0`
  obtain ⟨x, hx⟩ : ∃ x, K ^ (1 / 3 : ℝ) * R ^ (-(2 * (mo : ℝ) / 3)) = x := ⟨_, rfl⟩
  have hx0 : 0 < x := hx ▸ mul_pos (Real.rpow_pos_of_pos hKpos _) (Real.rpow_pos_of_pos hR0 _)
  have hx3 : x ^ 3 = K / R ^ (2 * mo) := by
    have e1 : (K ^ (1 / 3 : ℝ)) ^ 3 = K := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hK]; norm_num
    have e2 : (R ^ (-(2 * (mo : ℝ) / 3))) ^ 3 = (R ^ (2 * mo))⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hR0.le, ← Real.rpow_natCast R (2 * mo),
        ← Real.rpow_neg hR0.le]
      congr 1; push_cast; ring
    rw [← hx, mul_pow, e1, e2, div_eq_mul_inv]
  have hrow' : ∀ a, ∑ e, d.c e * (if R ≤ SpatialData.rho ℓ a e ∧ SpatialData.rho ℓ a e < 2 * R
      then d.D a e else 0) ^ 2 ≤ x ^ 3 := fun a => by
    rw [hx3, le_div_iff₀ hRp]; exact hrow a
  have hmain := shell_main κm κp mlo mhi b B hκ hm hB hd h2 hl hG hR hx0 hrow' f
  have hcon := shell_contract hd (fun a e => R ≤ SpatialData.rho ℓ a e ∧
    SpatialData.rho ℓ a e < 2 * R) f
  have eC : 168100 * (x * (2 + (1036800 * B + 100 * mhi))) = C₀ * x := by rw [← hC₀]; ring
  rw [eC] at hmain
  rw [hx]
  rcases le_total x 1 with hx1 | hx1
  · rw [min_eq_right hx1]
    exact hmain.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (by nlinarith) 2) hsq0)
  · rw [min_eq_left hx1, mul_one]
    refine hcon.trans ?_
    have : 1 ≤ (1 + C₀) ^ 2 := by nlinarith
    nlinarith

/-- (6.21) for a state `d` with `h > 0` at `ℓ = h^{−1/2}`: under the Markov
property, the cell masses and `b𝒟 ≤ 𝓛 ≤ B𝒟` on every comparable grid, `J_j ≤ K` gives the
shell bound `Shell d C j K` at every order `j ≥ 0`. -/
theorem spatial_shell_resp (κm κp mlo mhi b B : ℝ) (hκ : 0 < κm ∧ κm ≤ 1 / 4 ∧ 4 ≤ κp)
    (hm : 0 < mlo ∧ mlo ≤ mhi) (hb : 0 < b ∧ b ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ (l : ℕ) [NeZero l] (d : RespData l), 0 < d.h →
      (SpatialData.ofResp d).IsMarkov → 2 ≤ ellOf d → ellOf d ≤ l →
      (∀ G : CellGrid l, G.Comparable κm κp (ellOf d) →
        (∀ I, mlo ≤ G.cellMass d.mass I ∧ G.cellMass d.mass I ≤ mhi) ∧ FormBounds d G b B) →
      ∀ (j : ℕ) (K : ℝ), 0 ≤ K → d.J j ≤ K → Shell d C j K := by
  obtain ⟨C, hC, h⟩ := spatial_shell κm κp mlo mhi b B hκ hm hb
  refine ⟨C, hC, ?_⟩
  intro l _ d _ hd h2 hl hG j K hK hJ R hR f
  have erho : ∀ a e, SpatialData.rho (ellOf d) a e = d.rho a e := fun a e => by
    rw [SpatialData.rho, RespData.rho, ellOf, div_div_eq_mul_div, div_one]
  have eP : ∀ a e, (SpatialData.ofResp d).P a e = d.P a e := fun a e => by
    simp only [SpatialData.P, SpatialData.ofResp, of_apply, RespData.P, mul_comm]
  have eJ : (SpatialData.ofResp d).Jmom (ellOf d) j = d.J j := by
    simp only [SpatialData.Jmom, erho, RespData.J, SpatialData.ofResp, of_apply]
  have eLap : (SpatialData.ofResp d).Lap = d.Lap := by
    have hc : ∀ a, d.mass a ≠ 0 := fun a => (hd.1 a).ne'
    ext a e
    simp only [SpatialData.Lap, RespData.Lap, SpatialData.ofResp]
    rw [Matrix.sub_apply, Matrix.sub_apply]
    congr 1
    simp only [of_apply, RespData.T0, RespData.D]
    by_cases hm0 : d.m = 0
    · simp [hm0]
    · field_simp [hc a, hc e, hm0]
  have hG' : ∀ G : CellGrid l, G.Comparable κm κp (ellOf d) →
      (∀ I, mlo ≤ G.cellMass (SpatialData.ofResp d).c I ∧
        G.cellMass (SpatialData.ofResp d).c I ≤ mhi) ∧
        ∀ f, b * G.form (SpatialData.ofResp d).c f ≤ (SpatialData.ofResp d).energy f ∧
          (SpatialData.ofResp d).energy f ≤ B * G.form (SpatialData.ofResp d).c f :=
    fun G hGc => by
      obtain ⟨h1, h2'⟩ := hG G hGc
      refine ⟨h1, fun f => ?_⟩
      have e : (SpatialData.ofResp d).energy f = lapForm d f := by
        rw [SpatialData.energy, eLap, lapForm]
      rw [e]
      exact h2' f
  have hR' := h l (SpatialData.ofResp d) (ellOf d) hd h2 hl hG' j K R hK hR (eJ ▸ hJ)
  simp only [erho, eP] at hR'
  obtain ⟨k, hk⟩ : ∃ k : Site l → Site l → ℝ,
      (fun a e => if R ≤ d.rho a e ∧ d.rho a e < 2 * R then d.P a e else 0) = k := ⟨_, rfl⟩
  have hre := hR' (fun e => (f e).re)
  have him := hR' (fun e => (f e).im)
  have ht : K ^ (1 / 3 : ℝ) * R ^ (-(2 * (j : ℝ) / 3)) = K ^ (1 / 3 : ℝ) * R ^ (-(2 * j : ℝ) / 3) :=
    by rw [neg_div]
  rw [ht] at hre him
  have e1 : ∀ a, ‖(of (fun a e => ((if R ≤ d.rho a e ∧ d.rho a e < 2 * R then d.P a e
      else 0 : ℝ) : ℂ)) *ᵥ f) a‖ ^ 2 =
      (∑ e, (if R ≤ d.rho a e ∧ d.rho a e < 2 * R then d.P a e else 0) * (f e).re) ^ 2 +
        (∑ e, (if R ≤ d.rho a e ∧ d.rho a e < 2 * R then d.P a e else 0) * (f e).im) ^ 2 :=
    fun a => by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [mulVec, dotProduct, of_apply, Complex.re_sum, Complex.im_sum,
        Complex.re_ofReal_mul, Complex.im_ofReal_mul]
      ring
  have e2 : ∀ a, ‖f a‖ ^ 2 = (f a).re ^ 2 + (f a).im ^ 2 := fun a => by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  simp only [e1, e2, mul_add, Finset.sum_add_distrib]
  simp only [SpatialData.sqNorm, SpatialData.ofResp] at hre him
  linarith

end Anderson2D.Spatial
