module

public import AndersonEdge.Restart.Scale

/-!
# CellSampling on a partition of the torus

§22.1, §22.2 [sub:restart-2]: partitions with real side `n` in lattice units, representatives
`o(x)`, the sampling estimates (22.5) [eq:G32], sums over one cell, and the cells near a site.
-/

@[expose] public section

open Matrix
open Anderson2D Anderson2D.Spatial
open AndersonEdge.Annular AndersonEdge.Packet

noncomputable section

namespace AndersonEdge

variable {l : ℕ} [NeZero l]

/-- A partition into rectangles with sides within one lattice step of the real number `n`, and a
representative `o(x)` of the cell of `x`, §22.1 [sub:restart-1]; the scaled side is `δ = hn`. -/
structure CellSampling (cg : CellGrid l) (o : Site l → Site l) (n : ℝ) : Prop where
  /-- `1 ≤ n ≤ L`. -/
  side : 1 ≤ n ∧ n ≤ l
  /-- The sides of the cells lie in `[n − 1, n + 1]`. -/
  cells : cg.Comparable (1 - 1 / n) (1 + 1 / n) n
  /-- The representative lies in the cell. -/
  rep_mem : ∀ x, cg.cell (o x) = cg.cell x
  /-- One representative per cell. -/
  rep_const : ∀ x y, cg.cell x = cg.cell y → o x = o y

/-- The number `N_Q` of sites in the cell of `x`, §22.1 [sub:restart-1]. -/
def cellCard (cg : CellGrid l) (x : Site l) : ℕ :=
  (Finset.univ.filter fun y => cg.cell y = cg.cell x).card

/-- The circle of `L` sites cut into `k ≤ L` arcs of lengths within one of `L/k`, the partition of
§22.1 [sub:restart-1] in one coordinate. -/
private lemma sampling_arcs {k : ℕ} (hk : 0 < k) (hkl : k ≤ l) :
    ∃ cz : ZMod l → Fin k,
      ArcComparable cz (1 - 1 / ((l : ℝ) / k)) (1 + 1 / ((l : ℝ) / k)) ((l : ℝ) / k) := by
  have hl : 0 < l := Nat.pos_of_ne_zero (NeZero.ne l)
  have hlt : ∀ t : ZMod l, ((t.val + 1) * k - 1) / l < k := fun t => by
    rw [Nat.div_lt_iff_lt_mul hl]
    have h1 : (t.val + 1) * k ≤ l * k := Nat.mul_le_mul_right _ (ZMod.val_lt t)
    have h2 : 0 < (t.val + 1) * k := Nat.mul_pos (Nat.succ_pos _) hk
    rw [Nat.mul_comm k l]
    omega
  refine ⟨fun t => ⟨((t.val + 1) * k - 1) / l, hlt t⟩, fun i => ?_⟩
  have hstep : (i.val + 1) * l / k =
      i.val * l / k + l / k + if k ≤ i.val * l % k + l % k then 1 else 0 := by
    rw [Nat.add_mul, one_mul, Nat.add_div hk]
  have hq : 1 ≤ l / k := (Nat.one_le_div_iff hk).2 hkl
  have hend : (i.val + 1) * l / k ≤ l := by
    refine Nat.div_le_of_le_mul ?_
    exact Nat.mul_le_mul_right _ i.isLt
  obtain ⟨len, hlen⟩ : ∃ len, len = (i.val + 1) * l / k - i.val * l / k := ⟨_, rfl⟩
  have hlow : l / k ≤ len := by omega
  have hup : len ≤ l / k + 1 := by
    split_ifs at hstep <;> omega
  have hsum : i.val * l / k + len = (i.val + 1) * l / k := by omega
  have htop : i.val * l / k + len ≤ l := hsum.le.trans hend
  have hlenl : len ≤ l := (Nat.le_add_left _ _).trans htop
  have ha : i.val * l / k < l :=
    (Nat.lt_add_of_pos_right (lt_of_lt_of_le hq hlow)).trans_le htop
  have hn0 : (0 : ℝ) < (l : ℝ) / k :=
    div_pos (Nat.cast_pos.2 hl) (Nat.cast_pos.2 hk)
  refine ⟨((i.val * l / k : ℕ) : ZMod l), len, by omega, hlenl, fun t => ?_, Or.inl ?_, ?_⟩
  · have hval : ((i.val * l / k : ℕ) : ZMod l).val = i.val * l / k := ZMod.val_natCast_of_lt ha
    have ht : t.val < l := ZMod.val_lt t
    have hmem : ((t.val + 1) * k - 1) / l = i.val ↔
        i.val * l / k ≤ t.val ∧ t.val < (i.val + 1) * l / k := by
      have h0 : 0 < (t.val + 1) * k := Nat.mul_pos (Nat.succ_pos _) hk
      have h1 : i.val ≤ ((t.val + 1) * k - 1) / l ↔ i.val * l / k ≤ t.val := by
        rw [Nat.le_div_iff_mul_le hl, ← Nat.lt_succ_iff (n := t.val), Nat.div_lt_iff_lt_mul hk]
        simp only [Nat.succ_eq_add_one]
        omega
      have h2 : ((t.val + 1) * k - 1) / l < i.val + 1 ↔ t.val < (i.val + 1) * l / k := by
        rw [Nat.div_lt_iff_lt_mul hl, ← Nat.succ_le_iff (m := t.val), Nat.le_div_iff_mul_le hk]
        simp only [Nat.succ_eq_add_one]
        omega
      rw [← h1, ← h2]
      omega
    rw [Fin.ext_iff]
    refine hmem.trans ?_
    rw [← hsum]
    by_cases h : i.val * l / k ≤ t.val
    · rw [ZMod.val_sub (by rw [hval]; exact h), hval]
      omega
    · push Not at h
      have h5 : (t - ((i.val * l / k : ℕ) : ZMod l)).val = l + t.val - i.val * l / k := by
        have h6 : t - ((i.val * l / k : ℕ) : ZMod l) =
            ((l + t.val - i.val * l / k : ℕ) : ZMod l) := by
          rw [Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self, zero_add,
            ZMod.natCast_zmod_val]
        rw [h6, ZMod.val_natCast_of_lt (by omega)]
      rw [h5]
      omega
  · have h1 : l < l / k * k + k := Nat.lt_div_mul_add hk
    have h2 : (l : ℝ) / k < ((l / k : ℕ) : ℝ) + 1 := by
      rw [div_lt_iff₀ (Nat.cast_pos.2 hk)]
      have h3 : (l : ℝ) < ((l / k : ℕ) : ℝ) * k + k := by exact_mod_cast h1
      linarith
    have h4 : ((l / k : ℕ) : ℝ) ≤ len := by exact_mod_cast hlow
    rw [sub_mul, one_mul, one_div_mul_cancel hn0.ne']
    linarith
  · have h1 : ((l / k : ℕ) : ℝ) ≤ (l : ℝ) / k := Nat.cast_div_le
    have h2 : (len : ℝ) ≤ ((l / k : ℕ) : ℝ) + 1 := by exact_mod_cast hup
    rw [add_mul, one_mul, one_div_mul_cancel hn0.ne']
    linarith

/-- Partitions exist at every side: some `n ∈ [n₀, 2n₀]` divides the circle into almost equal
arcs. -/
theorem sampling_exists (l : ℕ) [NeZero l] {n₀ : ℝ} (h1 : 1 ≤ n₀) (h2 : n₀ ≤ l) :
    ∃ (n : ℝ) (cg : CellGrid l) (o : Site l → Site l), n₀ ≤ n ∧ n ≤ 2 * n₀ ∧
      CellSampling cg o n := by
  have hn₀ : (0 : ℝ) < n₀ := by linarith
  have hl : (0 : ℝ) < l := by linarith
  obtain ⟨k, hk⟩ : ∃ k, k = ⌊(l : ℝ) / n₀⌋₊ := ⟨_, rfl⟩
  have hk1 : 1 ≤ k := by
    rw [hk]
    refine Nat.le_floor ?_
    rw [Nat.cast_one, le_div_iff₀ hn₀]
    linarith
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
  have hfl : (k : ℝ) ≤ (l : ℝ) / n₀ := hk ▸ Nat.floor_le (by positivity)
  have hfu : (l : ℝ) / n₀ < k + 1 := hk ▸ Nat.lt_floor_add_one _
  have hkn : (k : ℝ) * n₀ ≤ l := (le_div_iff₀ hn₀).1 hfl
  have hkl : k ≤ l := by
    have h3 : (k : ℝ) ≤ l := (le_mul_of_one_le_right hk0.le h1).trans hkn
    exact_mod_cast h3
  obtain ⟨cz, hcz⟩ := sampling_arcs (l := l) hk1 hkl
  have hrep : ∀ x : Site l, ∃ y, (⟨k, k, cz, cz⟩ : CellGrid l).cell y =
      (⟨k, k, cz, cz⟩ : CellGrid l).cell x := fun x => ⟨x, rfl⟩
  refine ⟨(l : ℝ) / k, ⟨k, k, cz, cz⟩, fun x => Classical.epsilon fun y =>
    (⟨k, k, cz, cz⟩ : CellGrid l).cell y = (⟨k, k, cz, cz⟩ : CellGrid l).cell x,
    ?_, ?_, ⟨?_, ?_⟩, ⟨hcz, hcz⟩, fun x => Classical.epsilon_spec (hrep x),
    fun x y h => ?_⟩
  · rw [le_div_iff₀ hk0, mul_comm]
    exact hkn
  · rw [div_le_iff₀ hk0]
    have h3 : (l : ℝ) < (k + 1) * n₀ := (div_lt_iff₀ hn₀).1 hfu
    have h4 : (1 : ℝ) ≤ k := by exact_mod_cast hk1
    have h5 := mul_le_mul_of_nonneg_right h4 hn₀.le
    linarith
  · rw [le_div_iff₀ hk0, one_mul]
    exact_mod_cast hkl
  · exact div_le_self hl.le (by exact_mod_cast hk1)
  · simp only [h]

/-- A cell of a partition of §22.1 [sub:restart-1] is a rectangle with sides in `[n − 1, n + 1]`. -/
private lemma sampling_box {cg : CellGrid l} {o : Site l → Site l} {n : ℝ}
    (hs : CellSampling cg o n) (x : Site l) :
    ∃ (a : Site l) (m₁ m₂ : ℕ), 1 ≤ m₁ ∧ 1 ≤ m₂ ∧ m₁ ≤ l ∧ m₂ ≤ l ∧
      n - 1 ≤ m₁ ∧ n - 1 ≤ m₂ ∧ (m₁ : ℝ) ≤ n + 1 ∧ (m₂ : ℝ) ≤ n + 1 ∧
      (Finset.univ.filter fun y => cg.cell y = cg.cell x) = latBox a m₁ m₂ := by
  have hn : 0 < n := by linarith [hs.side.1]
  have em : (1 - 1 / n) * n = n - 1 := by
    rw [sub_mul, one_mul, one_div_mul_cancel hn.ne']
  have ep : (1 + 1 / n) * n = n + 1 := by
    rw [add_mul, one_mul, one_div_mul_cancel hn.ne']
  have hlow : ∀ m : ℕ, (1 - 1 / n) * n ≤ m ∨ m = l → n - 1 ≤ m := fun m h => by
    rcases h with h | h
    · rwa [em] at h
    · rw [h]
      linarith [hs.side.2]
  obtain ⟨a₁, m₁, h1, h1l, hm1, hlo1, hup1⟩ := hs.cells.1 (cg.cx x.1)
  obtain ⟨a₂, m₂, h2, h2l, hm2, hlo2, hup2⟩ := hs.cells.2 (cg.cy x.2)
  rw [ep] at hup1 hup2
  refine ⟨(a₁, a₂), m₁, m₂, h1, h2, h1l, h2l, hlow m₁ hlo1, hlow m₂ hlo2, hup1, hup2, ?_⟩
  have hax : ∀ (a t : ZMod l) (m : ℕ), m ≤ l →
      ((t - a).val < m ↔ ∃ i < m, a + (i : ZMod l) = t) := fun a t m hm => by
    constructor
    · intro h
      exact ⟨_, h, by rw [ZMod.natCast_zmod_val, add_sub_cancel]⟩
    · rintro ⟨i, hi, rfl⟩
      rwa [add_sub_cancel_left, ZMod.val_natCast_of_lt (hi.trans_le hm)]
  ext y
  have hy : cg.cell y = cg.cell x ↔ cg.cx y.1 = cg.cx x.1 ∧ cg.cy y.2 = cg.cy x.2 :=
    Prod.ext_iff
  rw [Finset.mem_filter, hy, hm1, hm2, hax a₁ y.1 m₁ h1l, hax a₂ y.2 m₂ h2l]
  simp only [Finset.mem_univ, true_and, latBox, Finset.mem_image, Finset.mem_product,
    Finset.mem_range]
  constructor
  · rintro ⟨⟨i, hi, ei⟩, j, hj, ej⟩
    exact ⟨(i, j), ⟨hi, hj⟩, Prod.ext ei ej⟩
  · rintro ⟨p, ⟨hp1, hp2⟩, rfl⟩
    exact ⟨⟨p.1, hp1, rfl⟩, p.2, hp2, rfl⟩

/-- `(n − 1)² ≤ N_Q ≤ (n + 1)²` for the cells of §22.1 [sub:restart-1]. -/
private lemma sampling_card {cg : CellGrid l} {o : Site l → Site l} {n : ℝ}
    (hs : CellSampling cg o n) (x : Site l) :
    (n - 1) ^ 2 ≤ (cellCard cg x : ℝ) ∧ (cellCard cg x : ℝ) ≤ (n + 1) ^ 2 := by
  obtain ⟨a, m₁, m₂, _, _, hl1, hl2, hlo1, hlo2, hup1, hup2, hbox⟩ := sampling_box hs x
  have hcard : (latBox a m₁ m₂).card = m₁ * m₂ := by
    rw [latBox, Finset.card_image_of_injOn, Finset.card_product, Finset.card_range,
      Finset.card_range]
    intro p hp q hq hpq
    simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio] at hp hq
    obtain ⟨e1, e2⟩ := Prod.ext_iff.1 hpq
    have f1 := congrArg ZMod.val (add_left_cancel e1)
    have f2 := congrArg ZMod.val (add_left_cancel e2)
    rw [ZMod.val_natCast_of_lt (hp.1.trans_le hl1),
      ZMod.val_natCast_of_lt (hq.1.trans_le hl1)] at f1
    rw [ZMod.val_natCast_of_lt (hp.2.trans_le hl2),
      ZMod.val_natCast_of_lt (hq.2.trans_le hl2)] at f2
    exact Prod.ext f1 f2
  have e : (cellCard cg x : ℝ) = (m₁ : ℝ) * m₂ := by
    rw [cellCard, hbox, hcard, Nat.cast_mul]
  have hn : 0 ≤ n - 1 := by linarith [hs.side.1]
  rw [e, sq, sq]
  exact ⟨mul_le_mul hlo1 hlo2 hn (Nat.cast_nonneg _),
    mul_le_mul hup1 hup2 (Nat.cast_nonneg _) (by linarith)⟩

/-- `N_Q ≤ 4n²` for the cells of §22.1 [sub:restart-1]. -/
private lemma sampling_card_le {cg : CellGrid l} {o : Site l → Site l} {n : ℝ}
    (hs : CellSampling cg o n) (x : Site l) : (cellCard cg x : ℝ) ≤ 4 * n ^ 2 := by
  have h1 := hs.side.1
  refine (sampling_card hs x).2.trans ?_
  nlinarith

/-- (22.5) [eq:G32], first bound: `‖f − Lf‖₂ ≤ Cδ√u‖∇f‖₂` with `Lf(x) = f(o(x))`, `δ = hn ≤ 1`. -/
theorem sampling_error : ∃ C : ℝ, 0 < C ∧ ∀ (l : ℕ) [NeZero l] (u h E n : ℝ) (cg : CellGrid l)
    (o : Site l → Site l), RestartScale l u h E → CellSampling cg o n → h * n ≤ 1 →
    ∀ f : Site l → ℂ, h ^ 2 * ∑ x, ‖f x - f (o x)‖ ^ 2 ≤ C * (h * n) ^ 2 * u * gridEnergy f := by
  obtain ⟨C, hC, hP⟩ := restart_point_box
  refine ⟨144 * C, by positivity, fun l _ u h E n cg o hR hs hhn f => ?_⟩
  obtain ⟨e, he⟩ : ∃ e : Site l → ℝ,
      e = fun y => ‖f (y + (1, 0)) - f y‖ ^ 2 + ‖f (y + (0, 1)) - f y‖ ^ 2 := ⟨_, rfl⟩
  have he0 : ∀ y, 0 ≤ e y := fun y => by
    rw [he]
    positivity
  have hu : 1 ≤ u := hR.size
  have hn1 : 1 ≤ n := hs.side.1
  have hsq : ∀ z : ℂ, ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := fun z => by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  have key : ∀ x, ‖f x - f (o x)‖ ^ 2 ≤
      36 * C * u * ∑ y with cg.cell y = cg.cell x, e y := fun x => by
    obtain ⟨a, m₁, m₂, h1, h2, hl1, hl2, hlo1, hlo2, hup1, hup2, hbox⟩ := sampling_box hs x
    have hmem : ∀ z, cg.cell z = cg.cell x → z ∈ latBox a m₁ m₂ := fun z hz => by
      rw [← hbox]
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hz⟩
    have hx := hmem x rfl
    have hox := hmem (o x) (hs.rep_mem x)
    have h12 : m₁ ≤ 8 * m₂ := by
      have h3 : (1 : ℝ) ≤ m₂ := by exact_mod_cast h2
      have h4 : (m₁ : ℝ) ≤ 8 * m₂ := by linarith
      exact_mod_cast h4
    have h21 : m₂ ≤ 8 * m₁ := by
      have h3 : (1 : ℝ) ≤ m₁ := by exact_mod_cast h1
      have h4 : (m₂ : ℝ) ≤ 8 * m₁ := by linarith
      exact_mod_cast h4
    rw [hbox]
    have hre := hP l a m₁ m₂ h1 h2 hl1 hl2 h12 h21 (fun y => (f y).re)
    have him := hP l a m₁ m₂ h1 h2 hl1 hl2 h12 h21 (fun y => (f y).im)
    have hg : gradOn (latBox a m₁ m₂) (fun y => (f y).re) +
        gradOn (latBox a m₁ m₂) (fun y => (f y).im) ≤ ∑ y ∈ latBox a m₁ m₂, e y := by
      unfold gradOn
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun y _ => ?_
      have b : ∀ (p : Prop) [Decidable p] (z : ℂ),
          ((if p then z.re ^ 2 else 0) + if p then z.im ^ 2 else 0) ≤ ‖z‖ ^ 2 := by
        intro p _ z
        split_ifs
        · rw [hsq]
        · rw [add_zero]
          exact sq_nonneg _
      have b1 := b (y + (1, 0) ∈ latBox a m₁ m₂) (f (y + (1, 0)) - f y)
      have b2 := b (y + (0, 1) ∈ latBox a m₁ m₂) (f (y + (0, 1)) - f y)
      simp only [Complex.sub_re, Complex.sub_im] at b1 b2
      simp only [he]
      linarith
    have hlog : 1 + Real.log m₁ ≤ 9 * u := by
      have hm : (0 : ℝ) < m₁ := by exact_mod_cast h1
      have hh := hR.mesh.1
      have h3 : (m₁ : ℝ) ≤ 2 * (1 / h) := by
        rw [mul_one_div, le_div_iff₀ hh]
        have h4 := mul_le_mul_of_nonneg_right (show (m₁ : ℝ) ≤ 2 * n by linarith) hh.le
        linarith
      have h5 := Real.log_le_log hm h3
      rw [Real.log_mul two_ne_zero (one_div_pos.2 hh).ne'] at h5
      linarith [hR.log_le, Real.log_two_lt_d9]
    have hlog0 : 0 ≤ Real.log m₁ := Real.log_natCast_nonneg _
    obtain ⟨M, hM⟩ : ∃ M : ℝ, M = (∑ y ∈ latBox a m₁ m₂, (f y).re) / (m₁ * m₂) := ⟨_, rfl⟩
    obtain ⟨M', hM'⟩ : ∃ M' : ℝ, M' = (∑ y ∈ latBox a m₁ m₂, (f y).im) / (m₁ * m₂) := ⟨_, rfl⟩
    have r1 := hre x hx
    have r2 := hre (o x) hox
    have i1 := him x hx
    have i2 := him (o x) hox
    rw [← hM] at r1 r2
    rw [← hM'] at i1 i2
    have htri : ∀ p q c : ℝ, (p - q) ^ 2 ≤ 2 * ((p - c) ^ 2 + (q - c) ^ 2) := fun p q c => by
      nlinarith [sq_nonneg (p + q - 2 * c)]
    have t1 := htri (f x).re (f (o x)).re M
    have t2 := htri (f x).im (f (o x)).im M'
    have hsum0 : 0 ≤ ∑ y ∈ latBox a m₁ m₂, e y := Finset.sum_nonneg fun y _ => he0 y
    have hG : C * (1 + Real.log m₁) * (gradOn (latBox a m₁ m₂) (fun y => (f y).re) +
        gradOn (latBox a m₁ m₂) (fun y => (f y).im)) ≤
        C * (9 * u) * ∑ y ∈ latBox a m₁ m₂, e y := by
      refine mul_le_mul (mul_le_mul_of_nonneg_left hlog hC.le) hg ?_
        (mul_nonneg hC.le (by linarith))
      unfold gradOn
      refine add_nonneg (Finset.sum_nonneg fun y _ => ?_) (Finset.sum_nonneg fun y _ => ?_) <;>
        split_ifs <;> positivity
    rw [hsq, Complex.sub_re, Complex.sub_im]
    linarith
  have hsum : ∑ x, ∑ y with cg.cell y = cg.cell x, e y ≤ 4 * n ^ 2 * gridEnergy f := by
    have hswap : ∑ x, ∑ y with cg.cell y = cg.cell x, e y = ∑ y, (cellCard cg y : ℝ) * e y := by
      simp only [Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, cellCard]
      simp only [eq_comm]
    have hE : gridEnergy f = ∑ y, e y := by
      simp only [he, gridEnergy]
    rw [hswap, hE, Finset.mul_sum]
    exact Finset.sum_le_sum fun y _ =>
      mul_le_mul_of_nonneg_right (sampling_card_le hs y) (he0 y)
  have h36 : 0 ≤ 36 * C * u := mul_nonneg (by positivity) (by linarith)
  have htot : ∑ x, ‖f x - f (o x)‖ ^ 2 ≤ 36 * C * u * (4 * n ^ 2 * gridEnergy f) := by
    refine (Finset.sum_le_sum fun x _ => key x).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left hsum h36
  refine (mul_le_mul_of_nonneg_left htot (sq_nonneg h)).trans_eq ?_
  ring

/-- A sum over one cell against its value at the representative, with the weights of (22.6)
[eq:G31]: `|∑_{j ∈ Q}φ_j − n²φ_o| ≤ 4n²ω + 3nS` and
`|(n/√N_Q)∑_{j ∈ Q}φ_j − n²φ_o| ≤ 4n²ω + 3nS`, if `|φ| ≤ S` and `|φ_j − φ_o| ≤ ω` on `Q`. -/
theorem sampling_cell_sum {l : ℕ} [NeZero l] {cg : CellGrid l} {o : Site l → Site l} {n : ℝ}
    (hs : CellSampling cg o n) (x : Site l) (φ : Site l → ℂ) {S ω : ℝ} (hS : ∀ y, ‖φ y‖ ≤ S)
    (hω : ∀ y, cg.cell y = cg.cell x → ‖φ y - φ (o x)‖ ≤ ω) :
    ‖(∑ y with cg.cell y = cg.cell x, φ y) - (n : ℂ) ^ 2 * φ (o x)‖ ≤
        4 * n ^ 2 * ω + 3 * n * S ∧
      ‖((n / Real.sqrt (cellCard cg x) : ℝ) : ℂ) * (∑ y with cg.cell y = cg.cell x, φ y) -
        (n : ℂ) ^ 2 * φ (o x)‖ ≤ 4 * n ^ 2 * ω + 3 * n * S := by
  have hn1 : 1 ≤ n := hs.side.1
  have hn0 : 0 ≤ n := by linarith
  have hS0 : 0 ≤ S := (norm_nonneg _).trans (hS x)
  have hω0 : 0 ≤ ω := (norm_nonneg _).trans (hω (o x) (hs.rep_mem x))
  obtain ⟨hlo, hup⟩ := sampling_card hs x
  have h4 := sampling_card_le hs x
  have hN1 : 1 ≤ cellCard cg x :=
    Finset.card_pos.2 ⟨x, Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩⟩
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = (cellCard cg x : ℝ) := ⟨_, rfl⟩
  rw [← hN] at hlo hup h4 ⊢
  have hN0 : 0 < N := by
    rw [hN]
    exact_mod_cast hN1
  obtain ⟨D, hD⟩ : ∃ D : ℂ, D = ∑ y with cg.cell y = cg.cell x, (φ y - φ (o x)) := ⟨_, rfl⟩
  have hsum : ∑ y with cg.cell y = cg.cell x, φ y = D + (N : ℂ) * φ (o x) := by
    rw [hD, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hN,
      Complex.ofReal_natCast, cellCard, sub_add_cancel]
  have hDn : ‖D‖ ≤ N * ω := by
    rw [hD, hN, cellCard, ← nsmul_eq_mul, ← Finset.sum_const]
    exact norm_sum_le_of_le _ fun y hy => hω y (Finset.mem_filter.1 hy).2
  have hnS : 0 ≤ n * S := mul_nonneg hn0 hS0
  have hnω : 0 ≤ n ^ 2 * ω := mul_nonneg (sq_nonneg _) hω0
  rw [hsum]
  constructor
  · have e : D + (N : ℂ) * φ (o x) - (n : ℂ) ^ 2 * φ (o x) =
        D + ((N - n ^ 2 : ℝ) : ℂ) * φ (o x) := by
      push_cast
      ring
    have hd : |N - n ^ 2| ≤ 3 * n := by
      rw [abs_le]
      constructor <;> nlinarith
    rw [e]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · exact hDn.trans (mul_le_mul_of_nonneg_right h4 hω0)
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul hd (hS _) (norm_nonneg _) (by linarith)
  · obtain ⟨r, hr⟩ : ∃ r : ℝ, r = Real.sqrt N := ⟨_, rfl⟩
    have hr0 : 0 < r := hr ▸ Real.sqrt_pos.2 hN0
    have hr2 : r ^ 2 = N := hr ▸ Real.sq_sqrt hN0.le
    have hrup : r ≤ n + 1 := hr ▸ (Real.sqrt_le_left (by linarith)).2 hup
    have hrlo : n - 1 ≤ r := hr ▸ Real.le_sqrt_of_sq_le hlo
    rw [← hr]
    have e : ((n / r : ℝ) : ℂ) * (D + (N : ℂ) * φ (o x)) - (n : ℂ) ^ 2 * φ (o x) =
        ((n / r : ℝ) : ℂ) * D + ((n * (r - n) : ℝ) : ℂ) * φ (o x) := by
      have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr0.ne'
      rw [← hr2]
      push_cast
      field_simp
      ring
    have hd : |r - n| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith
    have hfirst : ‖((n / r : ℝ) : ℂ) * D‖ ≤ 2 * n ^ 2 * ω := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (div_nonneg hn0 hr0.le)]
      refine (mul_le_mul_of_nonneg_left hDn (div_nonneg hn0 hr0.le)).trans ?_
      have e' : n / r * (N * ω) = n * r * ω := by
        rw [← hr2]
        field_simp
      rw [e']
      have h5 : n * r ≤ 2 * n ^ 2 := by
        have h6 := mul_le_mul_of_nonneg_left (show r ≤ 2 * n by linarith) hn0
        linarith
      exact mul_le_mul_of_nonneg_right h5 hω0
    have hsecond : ‖((n * (r - n) : ℝ) : ℂ) * φ (o x)‖ ≤ n * S := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg hn0]
      refine mul_le_mul ?_ (hS _) (norm_nonneg _) hn0
      exact mul_le_of_le_one_right hn0 hd
    rw [e]
    refine (norm_add_le _ _).trans ((add_le_add hfirst hsecond).trans ?_)
    linarith

/-- A difference on the circle is an integer of absolute value at most the periodic distance, for
the count of cells near a site after (22.6) [eq:G31]. -/
private lemma sampling_int (a b : ZMod l) :
    ∃ j : ℤ, |j| ≤ (cyclicDist a b : ℤ) ∧ a = b + (j : ZMod l) := by
  unfold cyclicDist
  rcases le_total (a - b).val (b - a).val with h | h
  · refine ⟨((a - b).val : ℤ), ?_, ?_⟩
    · rw [min_eq_left h, Nat.abs_cast]
    · rw [Int.cast_natCast, ZMod.natCast_zmod_val, add_sub_cancel]
  · refine ⟨-((b - a).val : ℤ), ?_, ?_⟩
    · rw [min_eq_right h, abs_neg, Nat.abs_cast]
    · rw [Int.cast_neg, Int.cast_natCast, ZMod.natCast_zmod_val]
      ring

/-- The cells within scaled distance `r` of a site have scaled area at most `C(r + δ)²`; with
`r = C√δ` these are the exceptional cells after (22.6) [eq:G31]. -/
theorem sampling_near : ∃ C : ℝ, 0 < C ∧ ∀ (l : ℕ) [NeZero l] (h n r : ℝ) (cg : CellGrid l)
    (o : Site l → Site l), 0 < h → 0 ≤ r → CellSampling cg o n → ∀ z : Site l,
      h ^ 2 * ((Finset.univ.filter fun x => ∃ y, cg.cell y = cg.cell x ∧
        h * torusDist y z ≤ r).card : ℝ) ≤ C * (r + h * n) ^ 2 := by
  refine ⟨9, by norm_num, fun l _ h n r cg o hh hr hs z => ?_⟩
  have hn1 : 1 ≤ n := hs.side.1
  have hrh : 0 ≤ r / h := div_nonneg hr hh.le
  obtain ⟨D, hD⟩ : ∃ D : ℕ, D = ⌊n + r / h⌋₊ := ⟨_, rfl⟩
  have hDle : (D : ℝ) ≤ n + r / h := hD ▸ Nat.floor_le (by linarith)
  obtain ⟨I, hI⟩ : ∃ I : ZMod l → Finset (ZMod l),
      I = fun c => (Finset.Icc (-(D : ℤ)) D).image fun j : ℤ => c + (j : ZMod l) := ⟨_, rfl⟩
  have hIcard : ∀ c, (I c).card ≤ 2 * D + 1 := fun c => by
    rw [hI]
    refine Finset.card_image_le.trans ?_
    rw [Int.card_Icc]
    omega
  have hsub : (Finset.univ.filter fun x => ∃ y, cg.cell y = cg.cell x ∧ h * torusDist y z ≤ r) ⊆
      I z.1 ×ˢ I z.2 := by
    intro x hx
    obtain ⟨y, hy, hd⟩ := (Finset.mem_filter.1 hx).2
    have hdist : (torusDist y z : ℝ) ≤ r / h := by
      rw [le_div_iff₀ hh, mul_comm]
      exact hd
    obtain ⟨a, m₁, m₂, _, _, _, _, _, _, hup1, hup2, hbox⟩ := sampling_box hs x
    have hmem : ∀ w, cg.cell w = cg.cell x → w ∈ latBox a m₁ m₂ := fun w hw => by
      rw [← hbox]
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hw⟩
    obtain ⟨p, hp, ep⟩ := Finset.mem_image.1 (hmem x rfl)
    obtain ⟨q, hq, eq⟩ := Finset.mem_image.1 (hmem y hy)
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp hq
    have axis : ∀ (s t w c : ZMod l) (i j m : ℕ), i < m → j < m → (m : ℝ) ≤ n + 1 →
        s + (i : ZMod l) = t → s + (j : ZMod l) = w → (cyclicDist w c : ℝ) ≤ r / h →
        t ∈ I c := by
      intro s t w c i j m hi hj hm ei ej hc
      obtain ⟨k, hk, ek⟩ := sampling_int w c
      have hk' : (|k| : ℝ) ≤ r / h := by
        refine le_trans ?_ hc
        exact_mod_cast hk
      have hij : (|(i : ℤ) - j| : ℝ) ≤ n := by
        have h1 : |(i : ℤ) - j| ≤ (m : ℤ) - 1 := by
          rw [abs_le]
          omega
        have h2 : (|(i : ℤ) - j| : ℝ) ≤ (m : ℝ) - 1 := by exact_mod_cast h1
        linarith
      have htot : |(i : ℤ) - j + k| ≤ (D : ℤ) := by
        have h1 : ((|(i : ℤ) - j + k| : ℤ) : ℝ) ≤ n + r / h := by
          have h2 := abs_add_le (((i : ℤ) - j : ℤ) : ℝ) (k : ℝ)
          push_cast at h2 hij ⊢
          linarith
        have h3 : (|(i : ℤ) - j + k|).toNat ≤ D := by
          rw [hD]
          refine Nat.le_floor ?_
          have h4 : (((|(i : ℤ) - j + k|).toNat : ℕ) : ℝ) =
              ((|(i : ℤ) - j + k| : ℤ) : ℝ) := by
            exact_mod_cast Int.toNat_of_nonneg (abs_nonneg _)
          rw [h4]
          exact h1
        omega
      rw [hI]
      refine Finset.mem_image.2 ⟨(i : ℤ) - j + k, Finset.mem_Icc.2 (abs_le.1 htot), ?_⟩
      rw [← ei, Int.cast_add, Int.cast_sub, Int.cast_natCast, Int.cast_natCast]
      linear_combination -ej - ek
    have hd1 : (cyclicDist y.1 z.1 : ℝ) ≤ r / h :=
      le_trans (by exact_mod_cast le_max_left _ _) hdist
    have hd2 : (cyclicDist y.2 z.2 : ℝ) ≤ r / h :=
      le_trans (by exact_mod_cast le_max_right _ _) hdist
    obtain ⟨ep1, ep2⟩ := Prod.ext_iff.1 ep
    obtain ⟨eq1, eq2⟩ := Prod.ext_iff.1 eq
    exact Finset.mem_product.2 ⟨axis a.1 x.1 y.1 z.1 p.1 q.1 m₁ hp.1 hq.1 hup1 ep1 eq1 hd1,
      axis a.2 x.2 y.2 z.2 p.2 q.2 m₂ hp.2 hq.2 hup2 ep2 eq2 hd2⟩
  have hcard : (Finset.univ.filter fun x => ∃ y, cg.cell y = cg.cell x ∧
      h * torusDist y z ≤ r).card ≤ (2 * D + 1) * (2 * D + 1) := by
    refine (Finset.card_le_card hsub).trans ?_
    rw [Finset.card_product]
    exact Nat.mul_le_mul (hIcard _) (hIcard _)
  have hcardR : ((Finset.univ.filter fun x => ∃ y, cg.cell y = cg.cell x ∧
      h * torusDist y z ≤ r).card : ℝ) ≤ (2 * D + 1) ^ 2 := by
    rw [sq]
    exact_mod_cast hcard
  have hlin : h * (2 * D + 1) ≤ 3 * (r + h * n) := by
    have h1 := mul_le_mul_of_nonneg_left hDle hh.le
    rw [mul_add, mul_div_cancel₀ _ hh.ne'] at h1
    have h2 := mul_le_mul_of_nonneg_left hn1 hh.le
    linarith
  calc _ ≤ h ^ 2 * (2 * (D : ℝ) + 1) ^ 2 := mul_le_mul_of_nonneg_left hcardR (sq_nonneg _)
    _ = (h * (2 * D + 1)) ^ 2 := by ring
    _ ≤ (3 * (r + h * n)) ^ 2 := pow_le_pow_left₀ (by positivity) hlin 2
    _ = 9 * (r + h * n) ^ 2 := by ring

end AndersonEdge
