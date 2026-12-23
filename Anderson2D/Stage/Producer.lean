module

public import Anderson2D.Stage.PropAssembly
public import Anderson2D.Host.Entrance
public import Anderson2D.Host.Installed
public import Anderson2D.Return.JumpGrid
public import Anderson2D.Stage.BorelJoinStep
public import Anderson2D.Stage.BorelJoinTests

/-!
# The primary root of an even square

The terminal state of Proposition 8 [wa:prop] in the units of Lemma 13 [as:entrance]: a real
symmetric matrix with its positive root, the gap, and the spatial and form bounds.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Warm Anderson2D.CommonJump

noncomputable section

namespace Anderson2D.Stage

variable {l : ℕ} [NeZero l]

/-- The output of Proposition 8 [wa:prop] at the terminal state `d` in the units of Lemma 13
[as:entrance]: with `K = 𝔪/Y`, `β = Y²·remVar(1/𝔪, 60 log 𝔪)`, `w = m/Y`, the state is
`resp K β Hp νp` for a real symmetric `Hp` of range and row sums at most `𝔪^{100}` with the
positive root `νp`, `‖νp − w‖ ≤ δ`, gap `δ`, (17.2) [as:spatial] at all orders `≤ M_o` and
(17.3) [as:form] with `(a₋, a₊)`. -/
def PTOut (Cm Cv : ℕ → ℝ) (am ap : ℝ) (Mo : ℕ) (δ : ℝ) : TermFn := fun l _ 𝔪 m d =>
  let Y := m.im
  let K := 𝔪 / Y
  let β := Y ^ 2 * remVar (1 / 𝔪) (60 * Real.log 𝔪)
  let w : ℂ := m / (Y : ℂ)
  ∃ (Hp : Matrix (Site l) (Site l) ℂ) (νp : Site l → ℂ), d = Host.resp K β Hp νp ∧
    RealSym Hp ∧ Host.RangeLe Hp (𝔪 ^ 100) ∧ Host.RowSumLe Hp (𝔪 ^ 100) ∧
    IsPositiveRoot Hp 0 β νp ∧ (∀ x, ‖νp x - w‖ ≤ δ) ∧
    AnalyticGap (analyticQ (Host.green Hp β νp) β) δ ∧
    (∀ 𝔅 𝔙 : Finset ℕ, 𝔅 ⊆ Finset.range (Mo + 1) → 𝔙 ⊆ Finset.range (Mo + 1) →
      Host.SpatialBounds (Host.resp K β Hp νp) 𝔅 𝔙 Cm Cv) ∧
    ∀ G : Spatial.CellGrid l, G.Comparable (1 / 3) 1 (Real.sqrt (K / β)) →
      Host.FormEquiv (Spatial.SpatialData.ofResp (Host.resp K β Hp νp)) G am ap

/-- The chain of constants of Proposition 8 [wa:prop] after `A_b`, with `PTOut` on success and
`∀ δ > 0` before `∃ 𝔪₀`. -/
def PTAfter (aE cg Cg Ca Bc Bs CP Ab : ℝ) (Cm Cv : ℕ → ℝ) (am ap : ℝ) : Prop :=
  StageAfter aE cg Cg Ca Bc Bs CP Ab Cm Cv (fun Mo δ => PTOut Cm Cv am ap Mo δ) (fun δ => 0 < δ)

/-- The primary root of an even square at the end of the warm run, the input of Lemma 13
[as:entrance]: the chain of `StageProp''` with `∃ a₋ ≤ a₊` next to `C_{m'}, C'_{v'}` and `PTOut` on
success. -/
def PTStmt (aE cg Cg : ℝ) : Prop :=
  ∃ Ca Bc Bs CP : ℝ, 0 < Ca ∧ 0 < Bc ∧ 0 < Bs ∧ 0 < CP ∧
  ∀ Ab : ℝ, 1 ≤ Ab → ∃ (Cm Cv : ℕ → ℝ) (am ap : ℝ), 0 < am ∧ am ≤ ap ∧
  PTAfter aE cg Cg Ca Bc Bs CP Ab Cm Cv am ap
/-! ### Arcs, cells and translations -/

section Cells

/-- Along an arc subdivision with arcs of length at least `ρ`, a step of size `u ≤ ρ` stays in its
arc or passes to the next one. -/
private theorem pr_arc_step {k : ℕ} (cz : ZMod l → Fin k) (ρ : ℕ)
    (harc : ∀ i, ∃ a : ZMod l, ∃ len : ℕ, 0 < len ∧ len ≤ l ∧ ρ ≤ len ∧
      ∀ t, cz t = i ↔ (t - a).val < len) (t : ZMod l) (u : ℕ) (hu : u ≤ ρ) :
    ∃ s s' : ZMod l, cz s = cz t ∧ cz s' = cz (t + u) ∧ cyclicDist s s' ≤ 1 := by
  have hl : 0 < l := NeZero.pos l
  have hself : ∀ s : ZMod l, cyclicDist s s ≤ 1 := fun s => by simp [cyclicDist]
  by_cases hsame : cz (t + u) = cz t
  · exact ⟨t, t, rfl, hsame.symm, hself t⟩
  obtain ⟨a, len, h0, hlen, hρ, ha⟩ := harc (cz t)
  have hp : (t - a).val < len := (ha t).1 rfl
  set p := (t - a).val with hpdef
  have hta : t - a = (p : ZMod l) := (ZMod.natCast_zmod_val _).symm
  have hmod : ∀ q : ℕ, q < l → ((q : ZMod l)).val = q := fun q hq => ZMod.val_natCast_of_lt hq
  have hpu : len ≤ p + u := by
    by_contra h
    push Not at h
    refine hsame ((ha (t + u)).2 ?_)
    have e : t + u - a = ((p + u : ℕ) : ZMod l) := by
      push_cast
      rw [← hta]
      ring
    rw [e, hmod _ (by omega)]
    exact h
  have hlt : len < l := by
    rcases Nat.lt_or_ge len l with h | h
    · exact h
    · exact absurd ((ha (t + u)).2 (lt_of_lt_of_le (ZMod.val_lt _) h)) hsame
  set s : ZMod l := a + ((len - 1 : ℕ) : ZMod l) with hs
  have hsa : cz s = cz t := by
    rw [ha s, hs, add_sub_cancel_left, hmod _ (by omega)]
    omega
  have hs1 : s + 1 = a + (len : ZMod l) := by
    rw [hs, add_assoc]
    congr 1
    rw [← Nat.cast_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel h0]
  obtain ⟨b, len', h0', hlen', hρ', hb⟩ := harc (cz (s + 1))
  have hne : cz (s + 1) ≠ cz t := by
    intro h
    have := (ha (s + 1)).1 h
    rw [hs1, add_sub_cancel_left, hmod _ hlt] at this
    omega
  have hq : (s + 1 - b).val < len' := (hb (s + 1)).1 rfl
  set q := (s + 1 - b).val with hqdef
  have hsb : s + 1 - b = (q : ZMod l) := (ZMod.natCast_zmod_val _).symm
  have hql : q < l := ZMod.val_lt _
  have hq0 : q = 0 := by
    by_contra h
    apply hne
    rw [← (hb s).2 ?_, hsa]
    have e : s - b = ((q - 1 : ℕ) : ZMod l) := by
      rw [Nat.cast_sub (by omega), ← hsb]
      push_cast
      ring
    rw [e, hmod _ (by omega)]
    omega
  have hbs : s + 1 = b := by
    rw [hq0, Nat.cast_zero] at hsb
    exact sub_eq_zero.1 hsb
  refine ⟨s, s + 1, hsa, ?_, ?_⟩
  · refine ((hb (t + u)).2 ?_).symm
    have e : t + u - b = ((p + u - len : ℕ) : ZMod l) := by
      rw [Nat.cast_sub hpu, ← hbs, hs1]
      push_cast
      rw [← hta]
      ring
    rw [e, hmod _ (by omega)]
    omega
  · unfold cyclicDist
    refine (min_le_right _ _).trans ?_
    rw [add_sub_cancel_left]
    have := ZMod.val_natCast_of_lt (n := l) (a := 1) (by omega)
    rw [Nat.cast_one] at this
    exact this.le

/-- Two points of one arc are at distance less than its length. -/
private theorem pr_arc_dist {a x y : ZMod l} {len : ℕ} (hlen : len ≤ l) (hx : (x - a).val < len)
    (hy : (y - a).val < len) : cyclicDist x y < len := by
  have key : ∀ x y : ZMod l, (x - a).val < len → (y - a).val < len → (y - a).val ≤ (x - a).val →
      (x - y).val < len := by
    intro x y hx hy hxy
    have e : x - y = (((x - a).val - (y - a).val : ℕ) : ZMod l) := by
      rw [Nat.cast_sub hxy, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
      ring
    rw [e, ZMod.val_natCast_of_lt (by omega)]
    omega
  unfold cyclicDist
  rcases le_total (y - a).val (x - a).val with h | h
  · exact (min_le_left _ _).trans_lt (key x y hx hy h)
  · exact (min_le_right _ _).trans_lt (key y x hy hx h)

omit [NeZero l] in
/-- The cyclic distance vanishes only on the diagonal. -/
private theorem pr_cd_eq_zero {x y : ZMod l} (h : cyclicDist x y = 0) : x = y := by
  unfold cyclicDist at h
  rcases min_choice (x - y).val (y - x).val with e | e
  · rw [e] at h
    exact sub_eq_zero.1 ((ZMod.val_eq_zero _).1 h)
  · rw [e] at h
    exact (sub_eq_zero.1 ((ZMod.val_eq_zero _).1 h)).symm

/-- The triangle inequality for the cyclic distance. -/
private theorem pr_cd_triangle (x y z : ZMod l) :
    cyclicDist x z ≤ cyclicDist x y + cyclicDist y z := by
  have h : ∀ a b : ZMod l, cyclicDist a b = (a - b).valMinAbs.natAbs := fun a b => by
    rw [ZMod.valMinAbs_natAbs_eq_min]
    unfold cyclicDist
    rcases eq_or_ne (a - b) 0 with h0 | h0
    · rw [h0, ← neg_sub, h0]
      simp
    · rw [← neg_sub a b, ZMod.neg_val, ite_eq_right h0]
  rw [h, h, h, show x - z = (x - y) + (y - z) by ring]
  exact (ZMod.natAbs_valMinAbs_add_le _ _).trans (Int.natAbs_add_le _ _)

/-- The triangle inequality for the torus distance. -/
private theorem pr_td_triangle (x y z : Site l) :
    torusDist x z ≤ torusDist x y + torusDist y z := by
  have h1 := pr_cd_triangle x.1 y.1 z.1
  have h2 := pr_cd_triangle x.2 y.2 z.2
  unfold torusDist
  omega

/-- A step in `[0, ρ]²` stays in its cell or passes to a neighbour cell. -/
private theorem pr_cell_step (G : Spatial.CellGrid l) (ρ : ℕ)
    (hx : ∀ i, ∃ a : ZMod l, ∃ len : ℕ, 0 < len ∧ len ≤ l ∧ ρ ≤ len ∧
      ∀ t, G.cx t = i ↔ (t - a).val < len)
    (hy : ∀ i, ∃ a : ZMod l, ∃ len : ℕ, 0 < len ∧ len ≤ l ∧ ρ ≤ len ∧
      ∀ t, G.cy t = i ↔ (t - a).val < len) (x : Site l) {u v : ℕ} (hu : u ≤ ρ) (hv : v ≤ ρ) :
    G.cell (x + ((u : ZMod l), (v : ZMod l))) = G.cell x ∨
      G.Adj (G.cell x) (G.cell (x + ((u : ZMod l), (v : ZMod l)))) := by
  obtain ⟨s, s', h1, h2, h3⟩ := pr_arc_step G.cx ρ hx x.1 u hu
  obtain ⟨r, r', h4, h5, h6⟩ := pr_arc_step G.cy ρ hy x.2 v hv
  by_cases h : G.cell (x + ((u : ZMod l), (v : ZMod l))) = G.cell x
  · exact Or.inl h
  refine Or.inr ⟨fun e => h e.symm, (s, r), (s', r'), Prod.ext h1 h4, Prod.ext h2 h5, ?_⟩
  have hle : torusDist (s, r) (s', r') ≤ 1 := max_le h3 h6
  have hne : torusDist (s, r) (s', r') ≠ 0 := by
    intro h0
    apply h
    have e1 : s = s' := pr_cd_eq_zero (Nat.le_zero.1 ((le_max_left _ _).trans h0.le))
    have e2 : r = r' := pr_cd_eq_zero (Nat.le_zero.1 ((le_max_right _ _).trans h0.le))
    refine Prod.ext ?_ ?_
    · exact h2.symm.trans (e1 ▸ h1)
    · exact h5.symm.trans (e2 ▸ h4)
  omega

end Cells

section GridForm

open scoped Classical in
/-- The two terms of the grid form are nonnegative and bounded by the form. -/
private theorem pr_form_terms (G : Spatial.CellGrid l) (c f : Site l → ℝ) (hc : ∀ a, 0 ≤ c a) :
    0 ≤ ∑ a, c a * (f a - G.cellMean c f (G.cell a)) ^ 2 ∧
      0 ≤ ∑ I, ∑ I', (if G.Adj I I' then (G.cellMean c f I - G.cellMean c f I') ^ 2 else 0) :=
  ⟨Finset.sum_nonneg fun a _ => mul_nonneg (hc a) (sq_nonneg _),
    Finset.sum_nonneg fun I _ => Finset.sum_nonneg fun I' _ => by split_ifs <;> positivity⟩

open scoped Classical in
/-- A field that is constant on the cells: a translation by a step in `[0, ρ]²` changes it by at
most the neighbour sum, times the number of sites of a cell. -/
private theorem pr_step_const (G : Spatial.CellGrid l) (u : Site l)
    (hu : ∀ x, G.cell (x + u) = G.cell x ∨ G.Adj (G.cell x) (G.cell (x + u)))
    (μ : Fin G.k₁ × Fin G.k₂ → ℝ) (N : ℝ)
    (hN : ∀ I, ((Finset.univ.filter fun a => G.cell a = I).card : ℝ) ≤ N) :
    ∑ x, (μ (G.cell (x + u)) - μ (G.cell x)) ^ 2 ≤
      N * ∑ I, ∑ I', if G.Adj I I' then (μ I - μ I') ^ 2 else 0 := by
  set F : Fin G.k₁ × Fin G.k₂ → ℝ := fun I =>
    ∑ I', if G.Adj I I' then (μ I - μ I') ^ 2 else 0 with hF
  have hF0 : ∀ I, 0 ≤ F I := fun I => Finset.sum_nonneg fun I' _ => by split_ifs <;> positivity
  have h1 : ∀ x, (μ (G.cell (x + u)) - μ (G.cell x)) ^ 2 ≤ F (G.cell x) := by
    intro x
    rcases hu x with h | h
    · rw [h, sub_self]
      simpa using hF0 (G.cell x)
    · refine le_trans (le_of_eq ?_) (Finset.single_le_sum (f := fun I' =>
        if G.Adj (G.cell x) I' then (μ (G.cell x) - μ I') ^ 2 else 0)
        (fun I' _ => by split_ifs <;> positivity) (Finset.mem_univ (G.cell (x + u))))
      rw [ite_eq_left h]
      ring
  calc ∑ x, (μ (G.cell (x + u)) - μ (G.cell x)) ^ 2 ≤ ∑ x, F (G.cell x) :=
        Finset.sum_le_sum fun x _ => h1 x
    _ = ∑ I, ((Finset.univ.filter fun a => G.cell a = I).card : ℝ) * F I := by
        rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
          (g := G.cell) (fun _ _ => Finset.mem_univ _)]
        refine Finset.sum_congr rfl fun I _ => ?_
        rw [Finset.sum_congr rfl fun x hx => by rw [(Finset.mem_filter.1 hx).2],
          Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ I, N * F I := Finset.sum_le_sum fun I _ => mul_le_mul_of_nonneg_right (hN I) (hF0 I)
    _ = N * ∑ I, F I := by rw [Finset.mul_sum]

/-- Translations by `[0, ρ]²` against the grid form: `hΣ_x(f(x + u) − f(x))² ≤ 51𝒟_c(f)` when
`h/4 ≤ c` and `c(I) ≤ 9/4`. -/
private theorem pr_step_form (G : Spatial.CellGrid l) (c f : Site l → ℝ) {h : ℝ} (hh : 0 < h)
    (hc : ∀ a, h / 4 ≤ c a) (hI : ∀ I, G.cellMass c I ≤ 9 / 4) (u : Site l)
    (hu : ∀ x, G.cell (x + u) = G.cell x ∨ G.Adj (G.cell x) (G.cell (x + u))) :
    h * ∑ x, (f (x + u) - f x) ^ 2 ≤ 51 * G.form c f := by
  classical
  have hc0 : ∀ a, 0 ≤ c a := fun a => by linarith [hc a]
  set g : Site l → ℝ := fun x => G.cellMean c f (G.cell x) with hg
  obtain ⟨hD1, hD2⟩ := pr_form_terms G c f hc0
  have e : G.form c f = (∑ a, c a * (f a - G.cellMean c f (G.cell a)) ^ 2) +
    ∑ I, ∑ I', if G.Adj I I' then (G.cellMean c f I - G.cellMean c f I') ^ 2 else 0 := by
    unfold Spatial.CellGrid.form
    rfl
  set D1 := ∑ a, c a * (f a - G.cellMean c f (G.cell a)) ^ 2 with hD1e
  set D2 := ∑ I, ∑ I', if G.Adj I I' then (G.cellMean c f I - G.cellMean c f I') ^ 2 else 0
    with hD2e
  have hcard : ∀ I, ((Finset.univ.filter fun a => G.cell a = I).card : ℝ) ≤ 9 / h := by
    intro I
    rw [le_div_iff₀ hh]
    have h1 : ((Finset.univ.filter fun a => G.cell a = I).card : ℝ) * (h / 4) ≤ G.cellMass c I := by
      unfold Spatial.CellGrid.cellMass
      rw [← Finset.sum_filter, ← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum fun a _ => hc a
    linarith [hI I]
  have h1 : h * ∑ x, (f x - g x) ^ 2 ≤ 4 * D1 := by
    rw [hD1e, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    have := mul_le_mul_of_nonneg_right (hc a) (sq_nonneg (f a - g a))
    linarith
  have h2 : h * ∑ x, (f (x + u) - g (x + u)) ^ 2 ≤ 4 * D1 := by
    rw [Fintype.sum_equiv (Equiv.addRight u) (fun x => (f (x + u) - g (x + u)) ^ 2)
      (fun x => (f x - g x) ^ 2) fun x => rfl]
    exact h1
  have h3 : h * ∑ x, (g (x + u) - g x) ^ 2 ≤ 9 * D2 := by
    have := mul_le_mul_of_nonneg_left (pr_step_const G u hu (G.cellMean c f) (9 / h) hcard) hh.le
    calc _ ≤ _ := this
      _ = 9 * D2 := by
        rw [hD2e]
        field_simp
  have h4 : ∑ x, (f (x + u) - f x) ^ 2 ≤ 3 * ((∑ x, (f (x + u) - g (x + u)) ^ 2) +
      (∑ x, (g (x + u) - g x) ^ 2) + ∑ x, (f x - g x) ^ 2) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    nlinarith [sq_nonneg ((f (x + u) - g (x + u)) - (g (x + u) - g x)),
      sq_nonneg ((f (x + u) - g (x + u)) + (f x - g x)),
      sq_nonneg ((g (x + u) - g x) + (f x - g x))]
  have h5 := mul_le_mul_of_nonneg_left h4 hh.le
  rw [e]
  nlinarith

/-- Translations by `[0, 3ρ]²` from those by `[0, ρ]²`. -/
private theorem pr_step_three (f : Site l → ℝ) (ρ : ℕ) (T : ℝ)
    (hT : ∀ u v : ℕ, u ≤ ρ → v ≤ ρ →
      ∑ x, (f (x + ((u : ZMod l), (v : ZMod l))) - f x) ^ 2 ≤ T) (u v : ℕ) (hu : u ≤ 3 * ρ)
    (hv : v ≤ 3 * ρ) : ∑ x, (f (x + ((u : ZMod l), (v : ZMod l))) - f x) ^ 2 ≤ 9 * T := by
  obtain ⟨u1, u2, u3, a1, a2, a3, rfl⟩ : ∃ u1 u2 u3 : ℕ, u1 ≤ ρ ∧ u2 ≤ ρ ∧ u3 ≤ ρ ∧
      u = u1 + u2 + u3 := ⟨min u ρ, min (u - ρ) ρ, u - ρ - ρ, by omega, by omega,
        by omega, by omega⟩
  obtain ⟨v1, v2, v3, b1, b2, b3, rfl⟩ : ∃ v1 v2 v3 : ℕ, v1 ≤ ρ ∧ v2 ≤ ρ ∧ v3 ≤ ρ ∧
      v = v1 + v2 + v3 := ⟨min v ρ, min (v - ρ) ρ, v - ρ - ρ, by omega, by omega,
        by omega, by omega⟩
  set w1 : Site l := ((u1 : ZMod l), (v1 : ZMod l)) with hw1
  set w2 : Site l := ((u2 : ZMod l), (v2 : ZMod l)) with hw2
  set w3 : Site l := ((u3 : ZMod l), (v3 : ZMod l)) with hw3
  have hw : (((u1 + u2 + u3 : ℕ) : ZMod l), ((v1 + v2 + v3 : ℕ) : ZMod l)) = w1 + w2 + w3 := by
    simp [hw1, hw2, hw3]
  rw [hw]
  have t1 := hT u1 v1 a1 b1
  have t2 := hT u2 v2 a2 b2
  have t3 := hT u3 v3 a3 b3
  rw [← hw1] at t1
  rw [← hw2, ← Fintype.sum_equiv (Equiv.addRight w1)
    (fun x => (f (x + w1 + w2) - f (x + w1)) ^ 2) (fun x => (f (x + w2) - f x) ^ 2)
    fun x => rfl] at t2
  rw [← hw3, ← Fintype.sum_equiv (Equiv.addRight (w1 + w2))
    (fun x => (f (x + (w1 + w2) + w3) - f (x + (w1 + w2))) ^ 2) (fun x => (f (x + w3) - f x) ^ 2)
    fun x => rfl] at t3
  have h4 : ∑ x, (f (x + (w1 + w2 + w3)) - f x) ^ 2 ≤ 3 * ((∑ x, (f (x + w1) - f x) ^ 2) +
      (∑ x, (f (x + w1 + w2) - f (x + w1)) ^ 2) +
        ∑ x, (f (x + (w1 + w2) + w3) - f (x + (w1 + w2))) ^ 2) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [← add_assoc x (w1 + w2) w3, ← add_assoc x w1 w2]
    nlinarith [sq_nonneg ((f (x + w1) - f x) - (f (x + w1 + w2) - f (x + w1))),
      sq_nonneg ((f (x + w1) - f x) - (f (x + w1 + w2 + w3) - f (x + w1 + w2))),
      sq_nonneg ((f (x + w1 + w2) - f (x + w1)) - (f (x + w1 + w2 + w3) - f (x + w1 + w2)))]
  linarith

/-- The spread of a weighted mean: `(t − Σwf)² ≤ Σw(t − f)²` for weights of sum one. -/
private theorem pr_jensen {ι : Type*} (s : Finset ι) (w t : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i)
    (h1 : ∑ i ∈ s, w i = 1) : (∑ i ∈ s, w i * t i) ^ 2 ≤ ∑ i ∈ s, w i * t i ^ 2 := by
  have := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul s (r := fun i => w i * t i) (f := w)
    (g := fun i => w i * t i ^ 2) hw (fun i hi => mul_nonneg (hw i hi) (sq_nonneg _))
    fun i _ => le_of_eq (by ring)
  rwa [h1, one_mul] at this

open scoped Classical in
/-- The grid form against the local differences: `𝒟_c(f) ≤ 6800h²Σ_{dist(x,z) ≤ 4ℓ}(f_x − f_z)²`
for `c ≤ 9h/4`, `c(I) ≥ 1/36` and cells of diameter at most `ℓ`, `ℓ = h^{−1/2} ≥ 1`. -/
private theorem pr_form_le_local (G : Spatial.CellGrid l) (c f : Site l → ℝ) {h : ℝ} (hh : 0 < h)
    (hh1 : h ≤ 1) (hc0 : ∀ a, 0 < c a) (hc : ∀ a, c a ≤ 9 / 4 * h)
    (hI : ∀ I, 1 / 36 ≤ G.cellMass c I)
    (hdiam : ∀ a b, G.cell a = G.cell b → (torusDist a b : ℝ) ≤ 1 / Real.sqrt h) :
    G.form c f ≤ 6800 * (h ^ 2 * ∑ x, ∑ z,
      (if (torusDist x z : ℝ) ≤ 4 / Real.sqrt h then (f x - f z) ^ 2 else 0)) := by
  have hs0 : 0 < Real.sqrt h := Real.sqrt_pos.2 hh
  have hs1 : 1 ≤ 1 / Real.sqrt h := by
    rw [le_div_iff₀ hs0, one_mul]
    exact Real.sqrt_le_one.2 hh1
  have h4 : 4 / Real.sqrt h = 4 * (1 / Real.sqrt h) := by ring
  set L := 1 / Real.sqrt h with hL
  have hm0 : ∀ I, 0 < G.cellMass c I := fun I => lt_of_lt_of_le (by norm_num) (hI I)
  -- the weights of one cell
  set w : Fin G.k₁ × Fin G.k₂ → Site l → ℝ := fun I a =>
    if G.cell a = I then c a / G.cellMass c I else 0 with hw
  have hw0 : ∀ I a, 0 ≤ w I a := fun I a => by
    simp only [hw]
    split_ifs
    · exact (div_pos (hc0 a) (hm0 I)).le
    · exact le_rfl
  have hw1 : ∀ I, ∑ a, w I a = 1 := fun I => by
    have e : ∀ a, w I a = (if G.cell a = I then c a else 0) / G.cellMass c I := fun a => by
      simp only [hw]
      split_ifs <;> simp
    rw [Finset.sum_congr rfl fun a _ => e a, ← Finset.sum_div]
    exact div_self (hm0 I).ne'
  have hwb : ∀ I a, w I a ≤ if G.cell a = I then 81 * h else 0 := fun I a => by
    simp only [hw]
    split_ifs
    · rw [div_le_iff₀ (hm0 I)]
      have h1 := mul_le_mul_of_nonneg_left (hI I) (by positivity : (0 : ℝ) ≤ 81 * h)
      linarith [hc a]
    · exact le_rfl
  have hmean : ∀ I, G.cellMean c f I = ∑ a, w I a * f a := fun I => by
    unfold Spatial.CellGrid.cellMean
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [hw]
    split_ifs
    · ring
    · simp
  -- the variance in a cell
  have hvar : ∀ a, c a * (f a - G.cellMean c f (G.cell a)) ^ 2 ≤
      183 * h ^ 2 * ∑ b, if G.cell a = G.cell b then (f a - f b) ^ 2 else 0 := by
    intro a
    have e : f a - G.cellMean c f (G.cell a) = ∑ b, w (G.cell a) b * (f a - f b) := by
      simp only [mul_sub, Finset.sum_sub_distrib]
      rw [← Finset.sum_mul, hw1, one_mul, hmean]
    have h1 := pr_jensen Finset.univ (w (G.cell a)) (fun b => f a - f b) (fun b _ => hw0 _ b)
      (hw1 _)
    rw [e]
    calc c a * (∑ b, w (G.cell a) b * (f a - f b)) ^ 2
        ≤ 9 / 4 * h * ∑ b, w (G.cell a) b * (f a - f b) ^ 2 :=
          mul_le_mul (hc a) h1 (sq_nonneg _) (by positivity)
      _ ≤ 9 / 4 * h * ∑ b, 81 * h * (if G.cell a = G.cell b then (f a - f b) ^ 2 else 0) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun b _ => ?_) (by positivity)
          have h2 := mul_le_mul_of_nonneg_right (hwb (G.cell a) b) (sq_nonneg (f a - f b))
          refine h2.trans (le_of_eq ?_)
          by_cases h3 : G.cell b = G.cell a
          · rw [ite_eq_left h3, ite_eq_left h3.symm]
          · rw [ite_eq_right h3, ite_eq_right (Ne.symm h3)]
            simp
      _ ≤ _ := by
          rw [← Finset.mul_sum]
          have h3 : 0 ≤ ∑ b, (if G.cell a = G.cell b then (f a - f b) ^ 2 else 0) :=
            Finset.sum_nonneg fun b _ => by split_ifs <;> positivity
          nlinarith [mul_nonneg (sq_nonneg h) h3]
  -- the difference of two means
  have hdiff : ∀ I I', (G.cellMean c f I - G.cellMean c f I') ^ 2 ≤ 6561 * h ^ 2 *
      ∑ a, ∑ b, if G.cell a = I ∧ G.cell b = I' then (f a - f b) ^ 2 else 0 := by
    intro I I'
    have e : G.cellMean c f I - G.cellMean c f I' =
        ∑ a, w I a * ∑ b, w I' b * (f a - f b) := by
      have e1 : ∀ a, ∑ b, w I' b * (f a - f b) = f a - G.cellMean c f I' := fun a => by
        simp only [mul_sub, Finset.sum_sub_distrib]
        rw [← Finset.sum_mul, hw1, one_mul, hmean]
      simp only [e1]
      simp only [mul_sub, Finset.sum_sub_distrib]
      rw [← Finset.sum_mul, hw1, one_mul, hmean I]
    rw [e]
    refine (pr_jensen Finset.univ (w I) _ (fun a _ => hw0 _ a) (hw1 _)).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    have h1 := pr_jensen Finset.univ (w I') (fun b => f a - f b) (fun b _ => hw0 _ b) (hw1 _)
    refine (mul_le_mul_of_nonneg_left h1 (hw0 I a)).trans ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun b _ => ?_
    have h2 := hwb I a
    have h3 := hwb I' b
    by_cases h5 : G.cell a = I
    · by_cases h6 : G.cell b = I'
      · rw [ite_eq_left h5] at h2
        rw [ite_eq_left h6] at h3
        rw [ite_eq_left ⟨h5, h6⟩, ← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        exact (mul_le_mul h2 h3 (hw0 _ _) (by positivity)).trans (le_of_eq (by ring))
      · rw [ite_eq_right h6] at h3
        rw [le_antisymm h3 (hw0 _ _), ite_eq_right fun h => h6 h.2]
        simp
    · rw [ite_eq_right h5] at h2
      rw [le_antisymm h2 (hw0 _ _), ite_eq_right fun h => h5 h.1]
      simp
  -- the pairs that enter
  set N : Site l → Site l → ℝ := fun x z =>
    if (torusDist x z : ℝ) ≤ 4 * L then (f x - f z) ^ 2 else 0 with hN
  have hN0 : ∀ x z, 0 ≤ N x z := fun x z => by simp only [hN]; split_ifs <;> positivity
  have hsame : ∀ a b, (if G.cell a = G.cell b then (f a - f b) ^ 2 else 0) ≤ N a b := by
    intro a b
    split_ifs with h1
    · simp only [hN]
      rw [ite_eq_left (by linarith [hdiam a b h1])]
    · exact hN0 a b
  have hadj : ∀ a b, (if G.Adj (G.cell a) (G.cell b) then (f a - f b) ^ 2 else 0) ≤ N a b := by
    intro a b
    split_ifs with h1
    · obtain ⟨-, a', b', h2, h3, h5⟩ := h1
      have h6 := hdiam a a' h2.symm
      have h7 := hdiam b' b h3
      have h8 := (pr_td_triangle a a' b).trans (add_le_add le_rfl (pr_td_triangle a' b' b))
      have h9 : (torusDist a b : ℝ) ≤ torusDist a a' + (torusDist a' b' + torusDist b' b) := by
        exact_mod_cast h8
      rw [h5, Nat.cast_one] at h9
      simp only [hN]
      rw [ite_eq_left (by linarith)]
    · exact hN0 a b
  have hsum2 : ∑ I, ∑ I', (if G.Adj I I' then (G.cellMean c f I - G.cellMean c f I') ^ 2 else 0) ≤
      6561 * h ^ 2 * ∑ a, ∑ b, N a b := by
    calc _ ≤ ∑ I, ∑ I', 6561 * h ^ 2 * ∑ a, ∑ b, (if G.cell a = I ∧ G.cell b = I' then
          (if G.Adj I I' then (f a - f b) ^ 2 else 0) else 0) := by
          refine Finset.sum_le_sum fun I _ => Finset.sum_le_sum fun I' _ => ?_
          split_ifs with h1
          · exact hdiff I I'
          · simp
      _ = 6561 * h ^ 2 * ∑ a, ∑ b, ∑ I, ∑ I', (if G.cell a = I ∧ G.cell b = I' then
          (if G.Adj I I' then (f a - f b) ^ 2 else 0) else 0) := by
          simp only [← Finset.mul_sum]
          congr 1
          calc _ = ∑ I, ∑ a, ∑ b, ∑ I', (if G.cell a = I ∧ G.cell b = I' then
                (if G.Adj I I' then (f a - f b) ^ 2 else 0) else 0) := by
                refine Finset.sum_congr rfl fun I _ => ?_
                rw [Finset.sum_comm]
                exact Finset.sum_congr rfl fun a _ => Finset.sum_comm
            _ = _ := by
                rw [Finset.sum_comm]
                exact Finset.sum_congr rfl fun a _ => Finset.sum_comm
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ =>
            Finset.sum_le_sum fun b _ => le_trans (le_of_eq ?_) (hadj a b)) (by positivity)
          rw [Finset.sum_eq_single (G.cell a) (fun I _ hI => Finset.sum_eq_zero fun I' _ => by
              rw [ite_eq_right fun h => hI h.1.symm]) (by simp),
            Finset.sum_eq_single (G.cell b) (fun I' _ hI => by
              rw [ite_eq_right fun h => hI h.2.symm]) (by simp), ite_eq_left ⟨rfl, rfl⟩]
  have hsum1 : ∑ a, c a * (f a - G.cellMean c f (G.cell a)) ^ 2 ≤
      183 * h ^ 2 * ∑ a, ∑ b, N a b := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun a _ => (hvar a).trans
      (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun b _ => hsame a b) (by positivity))
  have hNN : 0 ≤ h ^ 2 * ∑ a, ∑ b, N a b :=
    mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => hN0 a b)
  have e : G.form c f = (∑ a, c a * (f a - G.cellMean c f (G.cell a)) ^ 2) +
    ∑ I, ∑ I', if G.Adj I I' then (G.cellMean c f I - G.cellMean c f I') ^ 2 else 0 := by
    unfold Spatial.CellGrid.form
    rfl
  rw [e, h4]
  change _ ≤ 6800 * (h ^ 2 * ∑ a, ∑ b, N a b)
  nlinarith

end GridForm

/-! ### Circulant matrices, the free data and the reference flow -/

section Circulant

open Anderson2D.Fourier

private theorem pr_phase_add (k x y : Site l) :
    phase l k (x + y) = phase l k x * phase l k y := by
  simp only [phase, Prod.fst_add, Prod.snd_add, mul_add, AddChar.map_add_eq_mul]
  ring

private theorem pr_phase_neg (k x : Site l) :
    phase l k (-x) = starRingEnd ℂ (phase l k x) := by
  simp only [phase, Prod.fst_neg, Prod.snd_neg, mul_neg, AddChar.map_neg_eq_conj, map_mul]

private theorem pr_phase_negk (k x : Site l) : phase l (-k) x = phase l k (-x) := by
  simp only [phase, Prod.fst_neg, Prod.snd_neg, mul_neg, neg_mul]

private theorem pr_phase_comm (k x : Site l) : phase l k x = phase l x k := by
  simp only [phase, mul_comm]

private theorem pr_phase_zero (x : Site l) : phase l 0 x = 1 := by
  simp [phase]

private theorem pr_card : (Fintype.card (Site l) : ℝ) = (l : ℝ) ^ 2 := by
  simp [Fintype.card_prod, ZMod.card, sq]

private theorem pr_l2 : (0 : ℝ) < (l : ℝ) ^ 2 := by
  have : (0 : ℝ) < l := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne l))
  positivity

/-- Orthogonality of the characters. -/
private theorem pr_orth (k k' : Site l) :
    ∑ x : Site l, phase l k x * starRingEnd ℂ (phase l k' x) =
      if k = k' then (l : ℂ) ^ 2 else 0 := by
  have h : ∀ x, phase l k x * starRingEnd ℂ (phase l k' x) = phase l (k - k') x := by
    intro x
    calc phase l k x * starRingEnd ℂ (phase l k' x) = phase l k x * phase l (-k') x := by
          rw [pr_phase_negk, pr_phase_neg]
      _ = phase l x (k + -k') := by
          rw [pr_phase_comm k, pr_phase_comm (-k'), pr_phase_add]
      _ = phase l (k - k') x := by rw [← sub_eq_add_neg, pr_phase_comm]
  simp only [h, phase_sum, sub_eq_zero]

private theorem pr_WWh :
    inverse_W l * (inverse_W l)ᴴ = ((l : ℂ) ^ 2) • (1 : Matrix (Site l) (Site l) ℂ) := by
  ext k k'
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  simp only [conjTranspose_apply, inverse_W, of_apply, Complex.star_def, Complex.conj_conj]
  rw [show (∑ x, starRingEnd ℂ (phase l k x) * phase l k' x) =
      ∑ x, phase l k' x * starRingEnd ℂ (phase l k x) from
    Finset.sum_congr rfl fun x _ => mul_comm _ _, pr_orth k' k]
  by_cases h : k = k' <;> simp [h, eq_comm]

private theorem pr_ker_sub (σ : Site l → ℝ) (a b : Site l) :
    inverse_ker σ (a - b) =
      ((l : ℂ) ^ 2)⁻¹ * ∑ k, (σ k : ℂ) * (phase l k a * starRingEnd ℂ (phase l k b)) := by
  simp only [inverse_ker, sub_eq_add_neg, pr_phase_add, pr_phase_neg]

private theorem pr_ker_neg (σ : Site l → ℝ) (x : Site l) :
    inverse_ker σ (-x) = starRingEnd ℂ (inverse_ker σ x) := by
  simp only [inverse_ker, map_mul, map_sum, map_inv₀, map_pow, map_natCast, Complex.conj_ofReal,
    pr_phase_neg]

private theorem pr_ker_real (σ : Site l → ℝ) (hσ : ∀ k, σ (-k) = σ k) (x : Site l) :
    ((inverse_ker σ x).re : ℂ) = inverse_ker σ x := by
  have h : starRingEnd ℂ (inverse_ker σ x) = inverse_ker σ x := by
    rw [← pr_ker_neg]
    simp only [inverse_ker]
    congr 1
    exact Fintype.sum_equiv (Equiv.neg _) _ _ fun k => by simp [hσ, pr_phase_negk]
  exact Complex.conj_eq_iff_re.mp h

private theorem pr_circ_map (σ : Site l → ℝ) (hσ : ∀ k, σ (-k) = σ k) :
    (inverse_circ σ).map Complex.ofRealHom =
      ((l : ℂ) ^ 2)⁻¹ • ((inverse_W l)ᴴ * diagonal (fun k => (σ k : ℂ)) * inverse_W l) := by
  ext a b
  rw [Matrix.map_apply, Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul]
  simp only [mul_diagonal, conjTranspose_apply, inverse_W, of_apply, Complex.star_def,
    Complex.conj_conj, Complex.ofRealHom_eq_coe, inverse_circ]
  rw [pr_ker_real σ hσ, pr_ker_sub]
  congr 1
  exact Finset.sum_congr rfl fun k _ => by ring

omit [NeZero l] in
private theorem pr_even_mul {σ τ : Site l → ℝ} (hσ : ∀ k, σ (-k) = σ k)
    (hτ : ∀ k, τ (-k) = τ k) : ∀ k, (σ * τ) (-k) = (σ * τ) k := fun k => by
  simp [hσ, hτ]

private theorem pr_circ_mul (σ τ : Site l → ℝ) (hσ : ∀ k, σ (-k) = σ k)
    (hτ : ∀ k, τ (-k) = τ k) : inverse_circ σ * inverse_circ τ = inverse_circ (σ * τ) := by
  apply Matrix.map_injective Complex.ofReal_injective
  change (inverse_circ σ * inverse_circ τ).map Complex.ofRealHom =
    (inverse_circ (σ * τ)).map Complex.ofRealHom
  rw [Matrix.map_mul, pr_circ_map σ hσ, pr_circ_map τ hτ, pr_circ_map _ (pr_even_mul hσ hτ)]
  have hL : ((l : ℂ) ^ 2) ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr (NeZero.ne l))
  rw [smul_mul_smul_comm]
  have e : (inverse_W l)ᴴ * diagonal (fun k => (σ k : ℂ)) * inverse_W l *
      ((inverse_W l)ᴴ * diagonal (fun k => (τ k : ℂ)) * inverse_W l) =
      ((l : ℂ) ^ 2) • ((inverse_W l)ᴴ * diagonal (fun k => ((σ * τ) k : ℂ)) * inverse_W l) := by
    have hd : diagonal (fun k => (σ k : ℂ)) * diagonal (fun k => (τ k : ℂ)) =
        diagonal (fun k => ((σ * τ) k : ℂ)) := by
      rw [diagonal_mul_diagonal]
      simp
    calc _ = (inverse_W l)ᴴ * diagonal (fun k => (σ k : ℂ)) * (inverse_W l * (inverse_W l)ᴴ) *
          diagonal (fun k => (τ k : ℂ)) * inverse_W l := by simp only [Matrix.mul_assoc]
      _ = _ := by
          rw [pr_WWh, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Matrix.smul_mul,
            Matrix.mul_assoc ((inverse_W l)ᴴ), hd]
  rw [e, smul_smul]
  congr 1
  field_simp

private theorem pr_circ_one : inverse_circ (fun _ : Site l => (1 : ℝ)) = 1 := by
  ext a b
  have hL : ((l : ℂ) ^ 2) ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr (NeZero.ne l))
  simp only [inverse_circ, inverse_ker, of_apply, Complex.ofReal_one, one_mul]
  rw [show (∑ k : Site l, phase l k (a - b)) = ∑ k, phase l (a - b) k from
    Finset.sum_congr rfl fun k _ => pr_phase_comm _ _, phase_sum]
  by_cases h : a = b
  · subst h
    simp [hL]
  · rw [ite_eq_right (sub_ne_zero.mpr h), one_apply_ne h]
    simp

omit [NeZero l] in
private theorem pr_Nc : ((l : ℂ) ^ 2)⁻¹ = ((((l : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) := by
  push_cast
  rfl

private theorem pr_constProj :
    (constProj : Matrix (Site l) (Site l) ℝ) = inverse_circ (fun k => if k = 0 then 1 else 0) := by
  ext a b
  simp only [constProj, inverse_circ, inverse_ker, of_apply]
  rw [Finset.sum_eq_single (0 : Site l) (fun k _ hk => by simp [hk]) (by simp), pr_card,
    pr_Nc]
  simp only [↓reduceIte, pr_phase_zero, Complex.ofReal_one, mul_one,
    Complex.ofReal_re]

private theorem pr_circ_add (σ τ : Site l → ℝ) :
    inverse_circ (σ + τ) = inverse_circ σ + inverse_circ τ := by
  ext a b
  rw [Matrix.add_apply]
  simp only [inverse_circ, inverse_ker, of_apply, Pi.add_apply, Complex.ofReal_add,
    add_mul, Finset.sum_add_distrib, mul_add, Complex.add_re]

private theorem pr_circ_smul (c : ℝ) (σ : Site l → ℝ) :
    inverse_circ (c • σ) = c • inverse_circ σ := by
  ext a b
  rw [Matrix.smul_apply, smul_eq_mul]
  simp only [inverse_circ, inverse_ker, of_apply, Pi.smul_apply, smul_eq_mul,
    Complex.ofReal_mul]
  rw [show (∑ k, (c : ℂ) * (σ k : ℂ) * phase l k (a - b)) =
      (c : ℂ) * ∑ k, (σ k : ℂ) * phase l k (a - b) by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring]
  rw [mul_left_comm, Complex.re_ofReal_mul]

private theorem pr_circ_sub (σ τ : Site l → ℝ) :
    inverse_circ (σ - τ) = inverse_circ σ - inverse_circ τ := by
  have h := pr_circ_add (σ - τ) τ
  rw [sub_add_cancel] at h
  rw [h, add_sub_cancel_right]

private theorem pr_circ_inv (σ : Site l → ℝ) (hσ : ∀ k, σ (-k) = σ k) (h0 : ∀ k, σ k ≠ 0) :
    (inverse_circ σ)⁻¹ = inverse_circ (fun k => (σ k)⁻¹) := by
  apply Matrix.inv_eq_right_inv
  rw [pr_circ_mul σ _ hσ (fun k => by simp [hσ])]
  convert (pr_circ_one (l := l)) using 2
  funext k
  simp [h0 k]

private theorem pr_offConstInv (σ : Site l → ℝ) (hσ : ∀ k, σ (-k) = σ k) (h0 : σ 0 = 0)
    (hne : ∀ k, k ≠ 0 → σ k ≠ 0) :
    offConstInv (inverse_circ σ) = inverse_circ (fun k => if k = 0 then 0 else (σ k)⁻¹) := by
  set δ : Site l → ℝ := fun k => if k = 0 then (1 : ℝ) else 0 with hδ
  have hs : ∀ k, (σ + δ) k ≠ 0 := by
    intro k
    by_cases hk : k = 0
    · subst hk; simp [hδ, h0]
    · simp [hδ, hk, hne k hk]
  have hse : ∀ k, (σ + δ) (-k) = (σ + δ) k := fun k => by simp [hδ, hσ]
  rw [offConstInv, pr_constProj, ← hδ, ← pr_circ_add, pr_circ_inv _ hse hs, ← pr_circ_sub]
  congr 1
  funext k
  by_cases hk : k = 0
  · subst hk; simp [hδ, h0]
  · simp [hδ, hk]

private theorem pr_offConst :
    (offConst : Matrix (Site l) (Site l) ℝ) = inverse_circ (fun k => if k = 0 then 0 else 1) := by
  rw [offConst, pr_constProj, ← pr_circ_one, ← pr_circ_sub]
  congr 1
  funext k
  by_cases hk : k = 0 <;> simp [hk]

private theorem pr_sum3 (F : Site l → Site l → Site l → ℂ) :
    ∑ k, ∑ a, ∑ b, F k a b = ∑ a, ∑ b, ∑ k, F k a b := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_comm

/-- The quadratic form of a circulant: `f·(Cf) = (l²)⁻¹ Σ_k σ_k |f̂_k|²`. -/
private theorem pr_quad (σ f : Site l → ℝ) :
    f ⬝ᵥ (inverse_circ σ *ᵥ f) =
      ((l : ℝ) ^ 2)⁻¹ * ∑ k, σ k * ‖∑ x, (f x : ℂ) * phase l k x‖ ^ 2 := by
  have hl : (l : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne l)
  have hS : ∑ k, (σ k : ℂ) * ((∑ a, (f a : ℂ) * phase l k a) *
      starRingEnd ℂ (∑ b, (f b : ℂ) * phase l k b)) =
      (l : ℂ) ^ 2 * ∑ a, ∑ b, (f a : ℂ) * inverse_ker σ (a - b) * f b := by
    simp only [map_sum, map_mul, Complex.conj_ofReal]
    simp only [Finset.sum_mul_sum]
    simp only [Finset.mul_sum, pr_ker_sub, Finset.sum_mul]
    rw [pr_sum3]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun k _ => ?_
    field_simp
  have hre := congrArg Complex.re hS
  simp only [Complex.mul_conj', Complex.re_sum] at hre
  have e1 : ∀ k, ((σ k : ℂ) * ((‖∑ x, (f x : ℂ) * phase l k x‖ : ℂ) ^ 2)).re =
      σ k * ‖∑ x, (f x : ℂ) * phase l k x‖ ^ 2 := fun k => by
    rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
  simp only [e1] at hre
  have e2 : ((l : ℂ) ^ 2 * ∑ a, ∑ b, (f a : ℂ) * inverse_ker σ (a - b) * f b).re =
      (l : ℝ) ^ 2 * (f ⬝ᵥ (inverse_circ σ *ᵥ f)) := by
    rw [show ((l : ℂ) ^ 2) = (((l : ℝ) ^ 2 : ℝ) : ℂ) by push_cast; rfl, Complex.re_ofReal_mul]
    congr 1
    simp only [Complex.re_sum, dotProduct, mulVec, inverse_circ, of_apply, Finset.mul_sum,
      Complex.re_mul_ofReal, Complex.re_ofReal_mul]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  rw [e2] at hre
  rw [hre]
  have hlR : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne l)
  field_simp

private theorem pr_F_neg (z : ℂ) (x : Site l) : freeKernel l z 0 (-x) = freeKernel l z 0 x := by
  simp only [freeKernel, of_apply, zero_sub, neg_neg]
  congr 1
  exact Fintype.sum_equiv (Equiv.neg _) _ _ fun k => by simp [pr_phase_negk, dispersion_neg]

private theorem pr_F_apply (z : ℂ) (a b : Site l) :
    freeKernel l z a b = freeKernel l z 0 (a - b) := by
  rw [← pr_F_neg z (a - b)]
  simp [freeKernel]

private theorem pr_Phat_real (γ : ℝ) (z : ℂ) (k : Site l) :
    (((freePhat l γ z k).re : ℝ) : ℂ) = freePhat l γ z k := by
  apply Complex.conj_eq_iff_re.mp
  simp only [freePhat, map_sum, map_mul, Complex.conj_ofReal, ← pr_phase_neg]
  exact Fintype.sum_equiv (Equiv.neg _) _ _ fun x => by simp [pr_F_neg]

private theorem pr_Phat_even (γ : ℝ) (z : ℂ) (k : Site l) :
    (freePhat l γ z (-k)).re = (freePhat l γ z k).re := by
  have h1 := pr_Phat_real γ z k
  have h2 : freePhat l γ z (-k) = starRingEnd ℂ (freePhat l γ z k) := by
    simp only [freePhat, map_sum, map_mul, Complex.conj_ofReal, pr_phase_negk, pr_phase_neg]
  rw [h2, Complex.conj_re]

private theorem pr_Phat_inv (γ : ℝ) (z : ℂ) (y : Site l) :
    ((l : ℂ) ^ 2)⁻¹ * ∑ k, freePhat l γ z k * phase l k y =
      ((γ * ‖freeKernel l z 0 y‖ ^ 2 : ℝ) : ℂ) := by
  have hL : ((l : ℂ) ^ 2) ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr (NeZero.ne l))
  simp only [freePhat, Finset.sum_mul]
  rw [Finset.sum_comm]
  have e : ∀ x : Site l, ∑ k, ((γ * ‖freeKernel l z 0 x‖ ^ 2 : ℝ) : ℂ) * phase l k x *
      phase l k y = ((γ * ‖freeKernel l z 0 x‖ ^ 2 : ℝ) : ℂ) *
        (if x + y = 0 then (l : ℂ) ^ 2 else 0) := by
    intro x
    rw [← phase_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [mul_assoc, ← pr_phase_add, pr_phase_comm]
  simp only [e]
  rw [Finset.sum_eq_single (-y) (fun x _ hx => by
    rw [ite_eq_right (fun h => hx (eq_neg_of_add_eq_zero_left h)), mul_zero]) (by simp)]
  rw [ite_eq_left (neg_add_cancel y), pr_F_neg]
  have hl : (l : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne l)
  field_simp

private theorem pr_circ_Phat (γ : ℝ) (z : ℂ) (a b : Site l) :
    inverse_circ (fun k => (freePhat l γ z k).re) a b = γ * ‖freeKernel l z a b‖ ^ 2 := by
  simp only [inverse_circ, inverse_ker, of_apply, pr_Phat_real, pr_Phat_inv, Complex.ofReal_re]
  rw [pr_F_apply z a b]

/-- The free data: `y ≡ 1`, `c = c₀`, `K = 1/(γY)`, and `𝓛₀` is the circulant of `c₀a₀`. -/
private theorem pr_free (E γ : ℝ) (hγ : 0 < γ) (m : ℂ) (hm : FreeRoot l E γ m) :
    let d0 := clData E γ m.im (0, 0) (fun _ => m)
    0 < m.im ∧ d0.β / d0.m = γ ^ 2 * m.im ^ 3 ∧ d0.m = 1 / (γ * m.im) ∧
      d0.Lap = inverse_circ (fun k => d0.β / d0.m * (1 - (freePhat l γ (E + γ * m) k).re)) := by
  intro d0
  have hY : 0 < m.im := by
    have h := hm.1
    simp only [Complex.add_im, Complex.ofReal_im, zero_add, Complex.im_ofReal_mul] at h
    exact pos_of_mul_pos_right h hγ.le
  set Y := m.im with hYdef
  set z : ℂ := E + γ * m with hz
  have hzim : z.im = γ * Y := by simp [hz, hYdef]
  have hpen : fieldPencil (respHam ((0, 0) : (Site l → ℝ) × ℝ).1) E (remVar γ (0, 0).2)
      (fun _ => m) = hopping l - z • (1 : Matrix (Site l) (Site l) ℂ) := by
    simp only [fieldPencil, respHam, remVar, Real.exp_neg, Real.exp_zero, inv_one, mul_one]
    ext a b
    by_cases h : a = b
    · subst h; simp [hz]; ring
    · simp [h, hz]
  have hinv : (fieldPencil (respHam ((0, 0) : (Site l → ℝ) × ℝ).1) E (remVar γ (0, 0).2)
      (fun _ => m))⁻¹ = freeKernel l z := by
    rw [hpen]
    exact Matrix.inv_eq_right_inv (hopping_sub_smul_mul_freeKernel z (by rw [hzim]; positivity))
  have hβ : d0.β = Y ^ 2 * γ := by
    simp only [d0, clData, remVar, Real.exp_zero, neg_zero, mul_one]
    rfl
  have hdm : d0.m = 1 / (γ * Y) := rfl
  have hcm : d0.β / d0.m = γ ^ 2 * Y ^ 3 := by
    rw [hβ, hdm]; field_simp
  have hy : ∀ x, d0.y x = 1 := fun x => by
    simp only [d0, clData, RespData.y]
    rw [Complex.div_ofReal_im, ← hYdef, div_self hY.ne']
  have hG : ∀ a b, d0.G a b = ((Y⁻¹ : ℝ) : ℂ) * freeKernel l z a b := fun a b => by
    simp only [d0, clData]
    rw [hinv]
    rfl
  refine ⟨hY, hcm, hdm, ?_⟩
  have hsplit : (fun k => d0.β / d0.m * (1 - (freePhat l γ z k).re)) =
      (d0.β / d0.m) • ((fun _ => (1 : ℝ)) - fun k => (freePhat l γ z k).re) := by
    funext k; simp
  rw [hsplit, pr_circ_smul, pr_circ_sub, pr_circ_one]
  ext a b
  rw [Matrix.smul_apply, Matrix.sub_apply, pr_circ_Phat, RespData.Lap, Matrix.sub_apply,
    of_apply, smul_eq_mul]
  have hT : d0.T0 a b = γ ^ 2 * Y ^ 3 * (γ * ‖freeKernel l z a b‖ ^ 2) := by
    simp only [RespData.T0, RespData.C, of_apply, hy, Real.sqrt_one, Complex.ofReal_one,
      mul_one, hG, hβ, hdm]
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_pos (by positivity), abs_of_pos (by positivity)]
    field_simp
  have hmass : ∀ x, d0.mass x = γ ^ 2 * Y ^ 3 := fun x => by
    simp only [RespData.mass, RespData.h, hy, one_pow, mul_one]
    exact hcm
  rw [hT, hcm]
  by_cases h : a = b
  · subst h; simp [hmass]; ring
  · simp [h]

/-! ### The reference flow as circulants -/

/-- `U_s` and `𝓛̄_s` of (13.1) when `𝓛₀` is the circulant of `c₀A`, `A₀ = 0`, `A > 0` off zero. -/
private theorem pr_ref (A : Site l → ℝ) (hA : ∀ k, A (-k) = A k) (hA0 : A 0 = 0)
    (hpos : ∀ k, k ≠ 0 → 0 < A k) (c₀ : ℝ) (hc₀ : 0 < c₀) (s : ℝ) (hs : 0 ≤ s) :
    refU (inverse_circ (fun k => c₀ * A k)) c₀ s =
      inverse_circ (fun k => if k = 0 then 0 else (c₀ * A k)⁻¹ + c₀⁻¹ * (Real.exp s - 1)) ∧
    refL (inverse_circ (fun k => c₀ * A k)) c₀ s =
      inverse_circ (fun k => if k = 0 then 0 else ((c₀ * A k)⁻¹ + c₀⁻¹ * (Real.exp s - 1))⁻¹) := by
  have hes : 0 ≤ Real.exp s - 1 := by linarith [Real.one_le_exp hs]
  have hU : refU (inverse_circ (fun k => c₀ * A k)) c₀ s =
      inverse_circ (fun k => if k = 0 then 0 else (c₀ * A k)⁻¹ + c₀⁻¹ * (Real.exp s - 1)) := by
    rw [refU, pr_offConstInv _ (fun k => by simp [hA]) (by simp [hA0])
      (fun k hk => (mul_pos hc₀ (hpos k hk)).ne'), pr_offConst, ← pr_circ_smul,
      ← pr_circ_add]
    congr 1
    funext k
    by_cases hk : k = 0 <;> simp [hk]
  refine ⟨hU, ?_⟩
  rw [refL, hU, pr_offConstInv _ (fun k => by simp [hA]) (by simp)]
  · congr 1
    funext k
    by_cases hk : k = 0 <;> simp [hk]
  · intro k hk
    simp only [hk, ↓reduceIte]
    have := mul_pos hc₀ (hpos k hk)
    positivity

private theorem pr_cd_eq (j : ZMod l) :
    j = ((cyclicDist j 0 : ℕ) : ZMod l) ∨ j = -((cyclicDist j 0 : ℕ) : ZMod l) := by
  unfold cyclicDist
  rcases le_total (j - 0).val (0 - j).val with h | h
  · left
    rw [min_eq_left h, sub_zero, ZMod.natCast_zmod_val]
  · right
    rw [min_eq_right h, zero_sub, ZMod.natCast_zmod_val, neg_neg]

private theorem pr_cd_zero (j : ZMod l) (h : cyclicDist j 0 = 0) : j = 0 := by
  rcases pr_cd_eq j with e | e <;> rw [e, h] <;> simp

/-- Parseval: `Σ_k |f̂_k|² = l² Σ_x f_x²`. -/
private theorem pr_parseval (f : Site l → ℝ) :
    ∑ k, ‖∑ x, (f x : ℂ) * phase l k x‖ ^ 2 = (l : ℝ) ^ 2 * ∑ x, f x ^ 2 := by
  have h := pr_quad (fun _ => (1 : ℝ)) f
  rw [pr_circ_one, one_mulVec] at h
  simp only [one_mul] at h
  have hN := (pr_l2 (l := l)).ne'
  rw [show f ⬝ᵥ f = ∑ x, f x ^ 2 from Finset.sum_congr rfl fun x _ => (sq _).symm] at h
  rw [h]
  have hl : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne l)
  field_simp

private theorem pr_freqNorm_pos (k : Site l) (hk : k ≠ 0) : 0 < freqNorm l k := by
  unfold freqNorm
  have hl : (0 : ℝ) < l := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne l))
  set a : ℝ := (cyclicDist k.1 0 : ℝ) with ha
  set b : ℝ := (cyclicDist k.2 0 : ℝ) with hb
  have hq : 0 < a ^ 2 + b ^ 2 := by
    by_contra hc
    push Not at hc
    have h1 : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    have h2 : b = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    exact hk (Prod.ext (pr_cd_zero _ (Nat.cast_eq_zero.mp h1))
      (pr_cd_zero _ (Nat.cast_eq_zero.mp h2)))
  have := Real.pi_pos
  have := Real.sqrt_pos.mpr hq
  positivity

/-- The Ward identity at the root: `P̂₀(0) = γΣ_x|F_0x|² = 1`. -/
private theorem pr_Phat_zero (E γ : ℝ) (hγ : 0 < γ) (m : ℂ) (hm : FreeRoot l E γ m) :
    (freePhat l γ (E + γ * m) 0).re = 1 := by
  have hz : 0 < ((E : ℂ) + γ * m).im := hm.1
  have hW := freeKernel_ward (L := l) ((E : ℂ) + γ * m) 0
  rw [freeKernel_diag, ← hm.2] at hW
  have hzim : ((E : ℂ) + γ * m).im = γ * m.im := by simp
  have hsym : ∀ x : Site l, freeKernel l ((E : ℂ) + γ * m) x 0 =
      freeKernel l ((E : ℂ) + γ * m) 0 x := fun x => by
    rw [pr_F_apply, sub_zero]
  simp only [hsym] at hW
  simp only [freePhat, pr_phase_zero, mul_one, Complex.re_sum, Complex.ofReal_re]
  rw [← Finset.mul_sum]
  rw [hzim] at hW hz
  have hY : 0 < m.im := pos_of_mul_pos_right hz hγ.le
  field_simp
  nlinarith [hW]

/-! ### The free symbol under the Fourier bounds -/

/-- The lower bound `cY⁻¹min(1, v²) ≤ a₀` of the Fourier bounds, `v = |ξ|/η`, `η = Y/𝔪`, at any
constant `c ≤ c_f`. -/
private theorem pr_low {cf Cf 𝔪 E c : ℝ} {m : ℂ} (h : FrameSymbol l 𝔪 E m cf Cf) (hY : 0 < m.im)
    (hc : c ≤ cf) (k : Site l) :
    c * min 1 ((freqNorm l k / (m.im / 𝔪)) ^ 2) / m.im ≤
      1 - (freePhat l (1 / 𝔪) (E + ((1 / 𝔪 : ℝ) : ℂ) * m) k).re := by
  have h1 : cf * min 1 ((freqNorm l k / (Anderson2D.PathWarm.freeZ 𝔪 E m).im) ^ 2) / m.im ≤
      1 - (freePhat l (1 / 𝔪) (Anderson2D.PathWarm.freeZ 𝔪 E m) k).re := (h.1 k).2.2.1
  rw [Anderson2D.PathWarm.Defs_freeZ_im] at h1
  exact le_trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hc (le_min zero_le_one (sq_nonneg _))) hY.le) h1

/-- `a₀ > 0` off the zero frequency. -/
private theorem pr_pos {cf Cf 𝔪 E : ℝ} {m : ℂ} (hcf : 0 < cf) (h𝔪 : 0 < 𝔪) (hY : 0 < m.im)
    (h : FrameSymbol l 𝔪 E m cf Cf) (k : Site l) (hk : k ≠ 0) :
    0 < 1 - (freePhat l (1 / 𝔪) (E + ((1 / 𝔪 : ℝ) : ℂ) * m) k).re := by
  refine lt_of_lt_of_le ?_ (pr_low h hY le_rfl k)
  have hv : 0 < freqNorm l k / (m.im / 𝔪) := div_pos (pr_freqNorm_pos k hk) (by positivity)
  have : 0 < min 1 ((freqNorm l k / (m.im / 𝔪)) ^ 2) := lt_min one_pos (pow_pos hv 2)
  positivity

/-- The reference flow (13.1) at a free root: `Y > 0`, `c₀° = γ²Y³`, and `𝓛̄_s` is the circulant
of the symbol equal to `0` at `ξ = 0` and to `c₀a₀/(1 + (e^s − 1)a₀)` elsewhere. -/
private theorem pr_flow {𝔪 E : ℝ} {m : ℂ} (h𝔪 : 0 < 𝔪) (hm : FreeRoot l E (1 / 𝔪) m)
    (hpos : ∀ k : Site l, k ≠ 0 →
      0 < 1 - (freePhat l (1 / 𝔪) (E + ((1 / 𝔪 : ℝ) : ℂ) * m) k).re)
    (s : ℝ) (hs : 0 ≤ s) :
    let d0 := clData E (1 / 𝔪) m.im (0, 0) (fun _ => m)
    0 < m.im ∧ d0.β / d0.m = (1 / 𝔪) ^ 2 * m.im ^ 3 ∧
      refL d0.Lap (d0.β / d0.m) s = inverse_circ (fun k => if k = 0 then 0 else
        (((1 / 𝔪) ^ 2 * m.im ^ 3 *
            (1 - (freePhat l (1 / 𝔪) (E + ((1 / 𝔪 : ℝ) : ℂ) * m) k).re))⁻¹ +
          ((1 / 𝔪) ^ 2 * m.im ^ 3)⁻¹ * (Real.exp s - 1))⁻¹) := by
  intro d0
  have hγ : (0 : ℝ) < 1 / 𝔪 := by positivity
  obtain ⟨hY, hc₀, -, hLap0⟩ := pr_free E (1 / 𝔪) hγ m hm
  obtain ⟨A, hA⟩ : ∃ A : Site l → ℝ,
      A = fun k => 1 - (freePhat l (1 / 𝔪) (E + ((1 / 𝔪 : ℝ) : ℂ) * m) k).re := ⟨_, rfl⟩
  have hAeven : ∀ k, A (-k) = A k := fun k => by rw [hA]; exact congrArg _ (pr_Phat_even _ _ _)
  have hA0 : A 0 = 0 := by rw [hA]; simp only [pr_Phat_zero E (1 / 𝔪) hγ m hm, sub_self]
  have hApos : ∀ k, k ≠ 0 → 0 < A k := fun k hk => by rw [hA]; exact hpos k hk
  have hc₀pos : 0 < (1 / 𝔪) ^ 2 * m.im ^ 3 := by positivity
  obtain ⟨-, hL⟩ := pr_ref A hAeven hA0 hApos _ hc₀pos s hs
  refine ⟨hY, hc₀, ?_⟩
  have hd0 : d0.Lap = inverse_circ (fun k => (1 / 𝔪) ^ 2 * m.im ^ 3 * A k) := by
    rw [hA, ← hc₀]; exact hLap0
  rw [show d0.β / d0.m = (1 / 𝔪) ^ 2 * m.im ^ 3 from hc₀, hd0, hL, hA]

/-- A residue lifts to an integer whose absolute value is the cyclic distance to `0`. -/
private theorem pr_rep (a : ZMod l) : ∃ t : ℤ, (t : ZMod l) = a ∧ t.natAbs = cyclicDist a 0 := by
  rcases pr_cd_eq a with e | e
  · exact ⟨(cyclicDist a 0 : ℤ), by push_cast; exact e.symm, by simp⟩
  · exact ⟨-(cyclicDist a 0 : ℤ), by push_cast; exact e.symm, by simp⟩

/-- The Fourier coefficient of a translate: `(f(· + v) − f)^ = (e^{−iξ·v} − 1) f̂`. -/
private theorem pr_shift_hat (f : Site l → ℝ) (v k : Site l) :
    ∑ x, ((f (x + v) - f x : ℝ) : ℂ) * phase l k x =
      (phase l k (-v) - 1) * ∑ x, (f x : ℂ) * phase l k x := by
  have h1 : ∑ x, (f (x + v) : ℂ) * phase l k x =
      phase l k (-v) * ∑ x, (f x : ℂ) * phase l k x := by
    rw [Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.addRight v) _ _ fun x => ?_
    simp only [Equiv.coe_addRight]
    have : phase l k x = phase l k (x + v) * phase l k (-v) := by
      rw [← pr_phase_add, add_neg_cancel_right]
    rw [this]
    ring
  simp only [Complex.ofReal_sub, sub_mul, Finset.sum_sub_distrib, h1]
  ring

/-- Parseval for a translation difference:
`Σ_x (f(x + v) − f(x))² = l⁻²Σ_k |e^{iξ_k·v} − 1|²|f̂_k|²`. -/
private theorem pr_diff_parseval (f : Site l → ℝ) (v : Site l) :
    ∑ x, (f (x + v) - f x) ^ 2 =
      ((l : ℝ) ^ 2)⁻¹ * ∑ k, ‖phase l k v - 1‖ ^ 2 * ‖∑ x, (f x : ℂ) * phase l k x‖ ^ 2 := by
  have h := pr_parseval (fun x => f (x + v) - f x)
  have hN := (pr_l2 (l := l)).ne'
  simp only [pr_shift_hat, norm_mul] at h
  have hn : ∀ k : Site l, ‖phase l k (-v) - 1‖ = ‖phase l k v - 1‖ := fun k => by
    rw [pr_phase_neg, show (starRingEnd ℂ) (phase l k v) - 1 = starRingEnd ℂ (phase l k v - 1) by
      simp, RCLike.norm_conj]
  simp only [hn, mul_pow] at h
  rw [h]
  have hl : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne l)
  field_simp

/-! ### The upper bound of the reference form by translations -/

omit [NeZero l] in
private theorem pr_natAbs_sq (a : ℤ) : (a : ℝ) ^ 2 = ((a.natAbs : ℕ) : ℝ) ^ 2 := by
  rw [Nat.cast_natAbs, Int.cast_abs, sq_abs]

/-- `(2πa/l)² ≤ (π²/4)|e^{2πia/l} − 1|²` for `|a| ≤ l/2`. -/
private theorem pr_phase_low (a : ℤ) (ha : 2 * a.natAbs ≤ l) :
    (2 * Real.pi / l * a) ^ 2 ≤
      Real.pi ^ 2 / 4 * ‖Complex.exp (2 * Real.pi * Complex.I * a / l) - 1‖ ^ 2 := by
  have hl : (0 : ℝ) < l := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne l))
  have hpi := Real.pi_pos
  set α : ℝ := 2 * Real.pi / l * a with hα
  have e : Complex.exp (2 * Real.pi * Complex.I * a / l) = Complex.exp (Complex.I * α) := by
    congr 1
    rw [hα]
    push_cast
    ring
  rw [e, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have ha' : 2 * |(a : ℝ)| ≤ l := by
    rw [← Int.cast_abs, ← Nat.cast_natAbs]
    exact_mod_cast ha
  have h1 : |α / 2| ≤ Real.pi / 2 := by
    rw [hα, show 2 * Real.pi / l * (a : ℝ) / 2 = Real.pi / l * a by ring, abs_mul,
      abs_of_pos (div_pos hpi hl), div_mul_eq_mul_div, div_le_iff₀ hl]
    nlinarith
  have h2 := Real.mul_abs_le_abs_sin h1
  have h3 : |α| ≤ Real.pi / 2 * (2 * |Real.sin (α / 2)|) := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h2
    have h4 := mul_le_mul_of_nonneg_left h2 hpi.le
    have h5 : Real.pi * (2 / Real.pi * (|α| / 2)) = |α| := by field_simp
    linarith
  calc α ^ 2 = |α| ^ 2 := (sq_abs α).symm
    _ ≤ (Real.pi / 2 * (2 * |Real.sin (α / 2)|)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h3 2
    _ = _ := by ring

/-- The frequency is controlled by the two unit translations. -/
private theorem pr_freq_le (k : Site l) : freqNorm l k ^ 2 ≤ Real.pi ^ 2 / 4 *
    (‖phase l k ((1 : ZMod l), (0 : ZMod l)) - 1‖ ^ 2 +
      ‖phase l k ((0 : ZMod l), (1 : ZMod l)) - 1‖ ^ 2) := by
  obtain ⟨a1, ha1, hna1⟩ := pr_rep k.1
  obtain ⟨a2, ha2, hna2⟩ := pr_rep k.2
  have hhalf : ∀ a : ZMod l, 2 * cyclicDist a 0 ≤ l := by
    intro a
    unfold cyclicDist
    rw [sub_zero, zero_sub]
    rcases eq_or_ne a 0 with rfl | h0
    · simp
    · rw [ZMod.neg_val, ite_eq_right h0]
      omega
  have hfn : freqNorm l k ^ 2 = (2 * Real.pi / l * a1) ^ 2 + (2 * Real.pi / l * a2) ^ 2 := by
    unfold freqNorm
    rw [mul_pow, Real.sq_sqrt (by positivity), ← hna1, ← hna2, ← pr_natAbs_sq, ← pr_natAbs_sq]
    ring
  have e1 : phase l k ((1 : ZMod l), (0 : ZMod l)) =
      Complex.exp (2 * Real.pi * Complex.I * a1 / l) := by
    simp only [phase, mul_one, mul_zero, AddChar.map_zero_eq_one]
    rw [← ha1, ZMod.stdAddChar_coe]
  have e2 : phase l k ((0 : ZMod l), (1 : ZMod l)) =
      Complex.exp (2 * Real.pi * Complex.I * a2 / l) := by
    simp only [phase, mul_one, mul_zero, AddChar.map_zero_eq_one, one_mul]
    rw [← ha2, ZMod.stdAddChar_coe]
  rw [hfn, e1, e2, mul_add]
  exact add_le_add (pr_phase_low a1 (by rw [hna1]; exact hhalf _))
    (pr_phase_low a2 (by rw [hna2]; exact hhalf _))

/-- The average of a field over the squares `x + [0, R)²`. -/
private theorem pr_average (f : Site l → ℝ) (R : ℕ) (hR : 0 < R) (M : ℝ)
    (hM : ∀ a b : ℕ, a ≤ R → b ≤ R →
      ∑ x, (f (x + ((a : ZMod l), (b : ZMod l))) - f x) ^ 2 ≤ M) :
    ∃ F : Site l → ℝ, ∑ x, (f x - F x) ^ 2 ≤ M ∧
      ∑ x, (F (x + ((1 : ZMod l), (0 : ZMod l))) - F x) ^ 2 ≤ M / (R : ℝ) ^ 2 ∧
      ∑ x, (F (x + ((0 : ZMod l), (1 : ZMod l))) - F x) ^ 2 ≤ M / (R : ℝ) ^ 2 := by
  have hR0 : (0 : ℝ) < R := Nat.cast_pos.2 hR
  set S := Finset.range R with hS
  set w : ℕ → ℕ → Site l := fun a b => ((a : ZMod l), (b : ZMod l)) with hw
  set F : Site l → ℝ := fun x => ((R : ℝ) ^ 2)⁻¹ * ∑ a ∈ S, ∑ b ∈ S, f (x + w a b) with hF
  -- Cauchy-Schwarz on `[0, R)` and `[0, R)²`
  have hcs : ∀ t : ℕ → ℝ, (∑ a ∈ S, t a) ^ 2 ≤ R * ∑ a ∈ S, t a ^ 2 := fun t => by
    have := sq_sum_le_card_mul_sum_sq (s := S) (f := t)
    rwa [hS, Finset.card_range] at this
  have hshift : ∀ (v : Site l) (φ : Site l → ℝ), ∑ x, φ (x + v) = ∑ x, φ x := fun v φ =>
    Fintype.sum_equiv (Equiv.addRight v) _ _ fun x => rfl
  -- one direction of the difference
  have hdir : ∀ (e : Site l) (p : ℕ → Site l) (q : ℕ → Site l),
      (∀ b ∈ S, ∑ x, (f (x + p b) - f (x + q b)) ^ 2 ≤ M) →
      (∀ x, F (x + e) - F x = ((R : ℝ) ^ 2)⁻¹ * ∑ b ∈ S, (f (x + p b) - f (x + q b))) →
      ∑ x, (F (x + e) - F x) ^ 2 ≤ M / (R : ℝ) ^ 2 := by
    intro e p q h1 h2
    calc ∑ x, (F (x + e) - F x) ^ 2 ≤ ∑ x, (((R : ℝ) ^ 2)⁻¹) ^ 2 *
          (R * ∑ b ∈ S, (f (x + p b) - f (x + q b)) ^ 2) := by
          refine Finset.sum_le_sum fun x _ => ?_
          rw [h2, mul_pow]
          exact mul_le_mul_of_nonneg_left (hcs _) (sq_nonneg _)
      _ = (((R : ℝ) ^ 2)⁻¹) ^ 2 * (R * ∑ b ∈ S, ∑ x, (f (x + p b) - f (x + q b)) ^ 2) := by
          rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm]
      _ ≤ (((R : ℝ) ^ 2)⁻¹) ^ 2 * (R * (R * M)) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hR0.le) (sq_nonneg _)
          refine (Finset.sum_le_sum h1).trans (le_of_eq ?_)
          rw [Finset.sum_const, hS, Finset.card_range, nsmul_eq_mul]
      _ = M / (R : ℝ) ^ 2 := by field_simp
  refine ⟨F, ?_, ?_, ?_⟩
  · have e : ∀ x, f x - F x = -(((R : ℝ) ^ 2)⁻¹ * ∑ a ∈ S, ∑ b ∈ S, (f (x + w a b) - f x)) := by
      intro x
      simp only [hF, Finset.sum_sub_distrib, Finset.sum_const, hS, Finset.card_range, nsmul_eq_mul]
      field_simp
      ring
    calc ∑ x, (f x - F x) ^ 2 ≤ ∑ x, (((R : ℝ) ^ 2)⁻¹) ^ 2 *
          (R * ∑ a ∈ S, (R * ∑ b ∈ S, (f (x + w a b) - f x) ^ 2)) := by
          refine Finset.sum_le_sum fun x _ => ?_
          rw [e, neg_sq, mul_pow]
          refine mul_le_mul_of_nonneg_left ((hcs _).trans (mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun a _ => hcs _) hR0.le)) (sq_nonneg _)
      _ = (((R : ℝ) ^ 2)⁻¹) ^ 2 * (R * (R * ∑ a ∈ S, ∑ b ∈ S,
            ∑ x, (f (x + w a b) - f x) ^ 2)) := by
          have e3 : ∑ x, ∑ a ∈ S, ∑ b ∈ S, (f (x + w a b) - f x) ^ 2 =
              ∑ a ∈ S, ∑ b ∈ S, ∑ x, (f (x + w a b) - f x) ^ 2 := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun a _ => Finset.sum_comm
          simp only [← Finset.mul_sum]
          rw [e3]
      _ ≤ (((R : ℝ) ^ 2)⁻¹) ^ 2 * (R * (R * (R * (R * M)))) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            ?_ hR0.le) hR0.le) (sq_nonneg _)
          refine (Finset.sum_le_sum (g := fun _ => (R : ℝ) * M) fun a ha => ?_).trans (le_of_eq ?_)
          · refine (Finset.sum_le_sum (g := fun _ => M) fun b hb => hM a b
              (Finset.mem_range.1 ha).le (Finset.mem_range.1 hb).le).trans (le_of_eq ?_)
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          · rw [Finset.sum_const, hS, Finset.card_range, nsmul_eq_mul]
      _ = M := by field_simp
  · refine hdir _ (fun b => w R b) (fun b => w 0 b) (fun b hb => ?_) fun x => ?_
    · have h1 := hM R 0 le_rfl (Nat.zero_le _)
      rw [← hshift (w 0 b)] at h1
      refine le_trans (le_of_eq (Finset.sum_congr rfl fun x _ => ?_)) h1
      congr 3
      rw [add_assoc]
      congr 1
      simp [hw]
    · simp only [hF, ← mul_sub]
      congr 1
      rw [Finset.sum_comm, Finset.sum_comm (f := fun a b => f (x + w a b)),
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [← Finset.sum_sub_distrib, ← Finset.sum_range_sub (fun a => f (x + w a b))]
      refine Finset.sum_congr rfl fun a _ => ?_
      congr 2
      rw [add_assoc]
      congr 1
      simp [hw, add_comm]
  · refine hdir _ (fun a => w a R) (fun a => w a 0) (fun a ha => ?_) fun x => ?_
    · have h1 := hM 0 R (Nat.zero_le _) le_rfl
      rw [← hshift (w a 0)] at h1
      refine le_trans (le_of_eq (Finset.sum_congr rfl fun x _ => ?_)) h1
      congr 3
      rw [add_assoc]
      congr 1
      simp [hw]
    · simp only [hF, ← mul_sub]
      congr 1
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.sum_sub_distrib, ← Finset.sum_range_sub (fun b => f (x + w a b))]
      refine Finset.sum_congr rfl fun b _ => ?_
      congr 2
      rw [add_assoc]
      congr 1
      simp [hw, add_comm]

/-- `l⁻²Σ_k min(1, |ξ_k|²/h)|f̂_k|² ≤ 12M` when every translation by `[0, R]²`, `hR² ≥ 1`, changes
`f` by at most `M` in square norm. -/
private theorem pr_symbol_le (f : Site l → ℝ) {h : ℝ} (hh : 0 < h) (R : ℕ)
    (hR : 1 ≤ h * (R : ℝ) ^ 2) (M : ℝ) (hM : ∀ a b : ℕ, a ≤ R → b ≤ R →
      ∑ x, (f (x + ((a : ZMod l), (b : ZMod l))) - f x) ^ 2 ≤ M) :
    ((l : ℝ) ^ 2)⁻¹ * ∑ k, min 1 (freqNorm l k ^ 2 / h) *
      ‖∑ x, (f x : ℂ) * phase l k x‖ ^ 2 ≤ 12 * M := by
  have hR0 : 0 < R := by
    rcases Nat.eq_zero_or_pos R with rfl | h0
    · norm_num at hR
    · exact h0
  have hRr : (0 : ℝ) < R := Nat.cast_pos.2 hR0
  have hM0 : 0 ≤ M := by
    refine le_trans (Finset.sum_nonneg fun x _ => sq_nonneg _) (hM 0 0 (Nat.zero_le _)
      (Nat.zero_le _))
  obtain ⟨F, h1, h2, h3⟩ := pr_average f R hR0 M hM
  have hl2 : (0 : ℝ) < ((l : ℝ) ^ 2)⁻¹ := inv_pos.2 (pr_l2 (l := l))
  set e1 : Site l := ((1 : ZMod l), (0 : ZMod l)) with he1
  set e2 : Site l := ((0 : ZMod l), (1 : ZMod l)) with he2
  have hhat : ∀ (φ : Site l → ℝ), ((l : ℝ) ^ 2)⁻¹ * ∑ k, ‖∑ x, (φ x : ℂ) * phase l k x‖ ^ 2 =
      ∑ x, φ x ^ 2 := fun φ => by
    rw [pr_parseval, ← mul_assoc, inv_mul_cancel₀ (pr_l2 (l := l)).ne', one_mul]
  have hterm : ∀ k, min 1 (freqNorm l k ^ 2 / h) * ‖∑ x, (f x : ℂ) * phase l k x‖ ^ 2 ≤
      2 * ‖∑ x, ((f x - F x : ℝ) : ℂ) * phase l k x‖ ^ 2 +
        2 * (Real.pi ^ 2 / 4 / h) * ((‖phase l k e1 - 1‖ ^ 2 + ‖phase l k e2 - 1‖ ^ 2) *
          ‖∑ x, (F x : ℂ) * phase l k x‖ ^ 2) := by
    intro k
    set u := ∑ x, ((f x - F x : ℝ) : ℂ) * phase l k x with hu
    set v := ∑ x, (F x : ℂ) * phase l k x with hv
    have hs : ∑ x, (f x : ℂ) * phase l k x = u + v := by
      rw [hu, hv, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      push_cast
      ring
    have hn : ‖u + v‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2 := by
      have := norm_add_le u v
      nlinarith [norm_nonneg (u + v), norm_nonneg u, norm_nonneg v, sq_nonneg (‖u‖ - ‖v‖)]
    set μ := min 1 (freqNorm l k ^ 2 / h) with hμ
    have hμ0 : 0 ≤ μ := le_min zero_le_one (by positivity)
    have hμ1 : μ ≤ 1 := min_le_left _ _
    have hμ2 : μ ≤ Real.pi ^ 2 / 4 / h * (‖phase l k e1 - 1‖ ^ 2 + ‖phase l k e2 - 1‖ ^ 2) := by
      refine (min_le_right _ _).trans ?_
      have := div_le_div_of_nonneg_right (pr_freq_le k) hh.le
      refine this.trans (le_of_eq ?_)
      ring
    rw [hs]
    calc μ * ‖u + v‖ ^ 2 ≤ μ * (2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2) := mul_le_mul_of_nonneg_left hn hμ0
      _ = 2 * (μ * ‖u‖ ^ 2) + 2 * (μ * ‖v‖ ^ 2) := by ring
      _ ≤ 2 * (1 * ‖u‖ ^ 2) + 2 * (Real.pi ^ 2 / 4 / h *
            (‖phase l k e1 - 1‖ ^ 2 + ‖phase l k e2 - 1‖ ^ 2) * ‖v‖ ^ 2) := by
          gcongr
      _ = _ := by ring
  have hd1 := pr_diff_parseval F e1
  have hd2 := pr_diff_parseval F e2
  have hpi : Real.pi ^ 2 ≤ 10 := by
    have := Real.pi_lt_d2
    nlinarith [Real.pi_pos]
  have hmain : ((l : ℝ) ^ 2)⁻¹ * ∑ k, min 1 (freqNorm l k ^ 2 / h) *
      ‖∑ x, (f x : ℂ) * phase l k x‖ ^ 2 ≤ 2 * (∑ x, (f x - F x) ^ 2) +
        2 * (Real.pi ^ 2 / 4 / h) * ((∑ x, (F (x + e1) - F x) ^ 2) +
          ∑ x, (F (x + e2) - F x) ^ 2) := by
    refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => hterm k) hl2.le).trans
      (le_of_eq ?_)
    rw [← hhat (fun x => f x - F x), hd1, hd2, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum]
    simp only [add_mul, Finset.sum_add_distrib]
    ring
  have hinv : 1 / h * (M / (R : ℝ) ^ 2) ≤ M := by
    rw [one_div_mul_eq_div, div_div, div_le_iff₀ (by positivity)]
    nlinarith
  calc _ ≤ _ := hmain
    _ ≤ 2 * M + 2 * (Real.pi ^ 2 / 4 / h) * (M / (R : ℝ) ^ 2 + M / (R : ℝ) ^ 2) := by
        gcongr
    _ = 2 * M + Real.pi ^ 2 * (1 / h * (M / (R : ℝ) ^ 2)) := by ring
    _ ≤ 2 * M + 10 * M := by
        gcongr
    _ = 12 * M := by ring

/-- The multiplier of `ℒ̄_s` in terms of `r = a/(e^{−s} + (1 − e^{−s})a)`. -/
private theorem pr_sigma_eq {c₀ s a : ℝ} (hc : 0 < c₀) (hs : 0 ≤ s) (ha : 0 < a) :
    ((c₀ * a)⁻¹ + c₀⁻¹ * (Real.exp s - 1))⁻¹ =
      c₀ * Real.exp (-s) * (a / (Real.exp (-s) + (1 - Real.exp (-s)) * a)) := by
  have he : 1 ≤ Real.exp s := Real.one_le_exp hs
  have hE0 : 0 < Real.exp s := by positivity
  rw [Real.exp_neg]
  set E := Real.exp s with hE
  have h1 : 0 < 1 + (E - 1) * a := by nlinarith
  have h2 : 0 < E⁻¹ + (1 - E⁻¹) * a := by
    have : E⁻¹ + (1 - E⁻¹) * a = E⁻¹ * (1 + (E - 1) * a) := by field_simp
    rw [this]
    positivity
  have e1 : (c₀ * a)⁻¹ + c₀⁻¹ * (E - 1) = (1 + (E - 1) * a) / (c₀ * a) := by field_simp
  have e2 : E⁻¹ + (1 - E⁻¹) * a = (1 + (E - 1) * a) / E := by field_simp
  rw [e1, e2, inv_div]
  field_simp

/-- The reference form (13.1) against translations: at a frame with Fourier bounds `(c_f, C_f)`,
`⟨f, ℒ̄_sf⟩ ≤ 12max(C_f, 2)hM`, `h = c₀e^{−s}`, when every translation by `[0, R]²`, `hR² ≥ 1`,
changes `f` by at most `M`. -/
private theorem pr_ref_le {𝔪 E cf Cf s : ℝ} {m : ℂ} (h𝔪 : 0 < 𝔪) (hcf : 0 < cf) (hCf : 0 < Cf)
    (hm : FreeRoot l E (1 / 𝔪) m) (hsym : FrameSymbol l 𝔪 E m cf Cf) (hs : 0 ≤ s)
    (hYs : m.im ≤ Real.exp s) (hs2 : 2 ≤ Real.exp s) (f : Site l → ℝ) (R : ℕ) (M : ℝ)
    (hR : 1 ≤ (1 / 𝔪) ^ 2 * m.im ^ 3 * Real.exp (-s) * (R : ℝ) ^ 2)
    (hM : ∀ a b : ℕ, a ≤ R → b ≤ R →
      ∑ x, (f (x + ((a : ZMod l), (b : ZMod l))) - f x) ^ 2 ≤ M) :
    let d0 := clData E (1 / 𝔪) m.im ((0 : Site l → ℝ), 0) (fun _ => m)
    f ⬝ᵥ (refL d0.Lap (d0.β / d0.m) s *ᵥ f) ≤
      12 * max Cf 2 * ((1 / 𝔪) ^ 2 * m.im ^ 3 * Real.exp (-s) * M) := by
  intro d0
  have hγ : (0 : ℝ) < 1 / 𝔪 := by positivity
  have hY : 0 < m.im := (pr_free E (1 / 𝔪) hγ m hm).1
  have hpos := pr_pos hcf h𝔪 hY hsym
  obtain ⟨-, -, hflow⟩ := pr_flow h𝔪 hm hpos s hs
  have hform := formSymbol_of_frameSymbol l 𝔪 E m cf Cf s hcf hCf hY hYs hs2 hsym
  set c₀ : ℝ := (1 / 𝔪) ^ 2 * m.im ^ 3 with hc₀
  have hc₀pos : 0 < c₀ := by positivity
  set h : ℝ := c₀ * Real.exp (-s) with hh
  have hh0 : 0 < h := by positivity
  have hS := pr_symbol_le f hh0 R hR M hM
  have hzim : (Anderson2D.PathWarm.freeZ 𝔪 E m).im = 1 / 𝔪 * m.im := by
    simp [Anderson2D.PathWarm.freeZ]
  have hC : 0 < max Cf 2 := lt_max_of_lt_left hCf
  have hσ : ∀ k : Site l, (if k = 0 then 0 else ((c₀ *
      (1 - (freePhat l (1 / 𝔪) (E + ((1 / 𝔪 : ℝ) : ℂ) * m) k).re))⁻¹ +
        c₀⁻¹ * (Real.exp s - 1))⁻¹) ≤
      h * (max Cf 2 * min 1 (freqNorm l k ^ 2 / h)) := by
    intro k
    split_ifs with hk
    · have : 0 ≤ min 1 (freqNorm l k ^ 2 / h) := le_min zero_le_one (by positivity)
      positivity
    · rw [pr_sigma_eq hc₀pos hs (hpos k hk)]
      refine mul_le_mul_of_nonneg_left ?_ hh0.le
      refine (hform k).2.trans (le_of_eq ?_)
      congr 2
      rw [hzim, hh, hc₀, Real.exp_neg]
      field_simp
  rw [show refL d0.Lap (d0.β / d0.m) s = _ from hflow, pr_quad]
  have hl2 : (0 : ℝ) ≤ ((l : ℝ) ^ 2)⁻¹ := by positivity
  calc _ ≤ ((l : ℝ) ^ 2)⁻¹ * ∑ k, h * (max Cf 2 * min 1 (freqNorm l k ^ 2 / h)) *
        ‖∑ x, (f x : ℂ) * phase l k x‖ ^ 2 := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => ?_) hl2
        exact mul_le_mul_of_nonneg_right (hσ k) (sq_nonneg _)
    _ = h * max Cf 2 * (((l : ℝ) ^ 2)⁻¹ * ∑ k, min 1 (freqNorm l k ^ 2 / h) *
        ‖∑ x, (f x : ℂ) * phase l k x‖ ^ 2) := by
        rw [mul_left_comm (h * max Cf 2)]
        congr 1
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by ring
    _ ≤ h * max Cf 2 * (12 * M) := by gcongr
    _ = _ := by ring

end Circulant

/-! ### The form comparison -/

section Forms

/-- At a positive solution the form of `ℒ` is the pair energy of (17.3) [as:form]. -/
private theorem pr_lap_pair (d : RespData l) (hM : (Spatial.SpatialData.ofResp d).IsMarkov)
    (f : Site l → ℝ) :
    f ⬝ᵥ (d.Lap *ᵥ f) = Host.pairEnergy (Spatial.SpatialData.ofResp d) Finset.univ f := by
  obtain ⟨hc, hDs, -, hrow⟩ := hM
  simp only [Spatial.SpatialData.ofResp] at hc hDs hrow
  have hT : ∀ a b, d.T0 a b = d.mass a * d.D a b * d.mass b := by
    intro a b
    have ha := (hc a).ne'
    have hb := (hc b).ne'
    simp only [RespData.T0, RespData.D]
    field_simp
  have hDsym : ∀ a b, d.D a b = d.D b a := fun a b => by
    have := congrFun (congrFun hDs b) a
    simpa [Matrix.transpose_apply] using this
  have hrow' : ∀ a, ∑ b, d.D a b * d.mass b = 1 := fun a => by simpa using hrow a
  have hcol : ∀ b, ∑ a, d.mass a * d.D a b * d.mass b = d.mass b := fun b => by
    rw [← Finset.sum_mul]
    have : ∑ a, d.mass a * d.D a b = 1 := by
      rw [← hrow' b]
      exact Finset.sum_congr rfl fun a _ => by rw [hDsym]; ring
    rw [this, one_mul]
  have hrw : ∀ a, ∑ b, d.mass a * d.D a b * d.mass b = d.mass a := fun a => by
    have : ∑ b, d.mass a * d.D a b * d.mass b = d.mass a * ∑ b, d.D a b * d.mass b := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun b _ => by ring
    rw [this, hrow' a, mul_one]
  have hL : f ⬝ᵥ (d.Lap *ᵥ f) = (∑ a, d.mass a * f a ^ 2) -
      ∑ a, ∑ b, d.mass a * d.D a b * d.mass b * f a * f b := by
    simp only [RespData.Lap, sub_mulVec, dotProduct_sub]
    congr 1
    · simp only [dotProduct]
      exact Finset.sum_congr rfl fun a _ => by rw [mulVec_diagonal]; ring
    · simp only [dotProduct, mulVec, of_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by rw [hT]; ring
  have e1 : ∑ a, ∑ b, d.mass a * (d.D a b * d.mass b) * (f a - f b) ^ 2 =
      (∑ a, d.mass a * f a ^ 2) + (∑ b, d.mass b * f b ^ 2) -
        2 * ∑ a, ∑ b, d.mass a * d.D a b * d.mass b * f a * f b := by
    have : ∀ a b, d.mass a * (d.D a b * d.mass b) * (f a - f b) ^ 2 =
        d.mass a * d.D a b * d.mass b * f a ^ 2 + d.mass a * d.D a b * d.mass b * f b ^ 2 -
          2 * (d.mass a * d.D a b * d.mass b * f a * f b) := fun a b => by ring
    simp_rw [this, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    congr 1
    · exact Finset.sum_congr rfl fun a _ => by rw [← Finset.sum_mul, hrw a]
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun b _ => by rw [← Finset.sum_mul, hcol b]
  rw [hL]
  simp only [Host.pairEnergy, Spatial.SpatialData.P, Spatial.SpatialData.ofResp, of_apply]
  rw [e1]
  ring

/-- (17.3) [as:form] on every grid comparable `(1/3, 1)` to `ℓ` from (15.17) [co:grid] and the
bound of the form by translations. -/
private theorem pr_forms {K β Cgp Cu : ℝ} {H : Matrix (Site l) (Site l) ℂ} {ν : Site l → ℂ}
    {w : ℂ} (hβ : 0 < β) (hKβ : 1 ≤ K / β) (hl : Real.sqrt (K / β) ≤ l) (hCgp : 0 < Cgp)
    (hH : RealSym H) (hroot : IsPositiveRoot H 0 β ν) (hw : w.im = 1)
    (hν : ∀ x, ‖ν x - w‖ ≤ 1 / 2) (hLP : LocalPoinc (Host.resp K β H ν) Cgp)
    (hup : ∀ (f : Site l → ℝ) (R : ℕ) (M : ℝ), 1 ≤ β / K * (R : ℝ) ^ 2 →
      (∀ a b : ℕ, a ≤ R → b ≤ R →
        ∑ x, (f (x + ((a : ZMod l), (b : ZMod l))) - f x) ^ 2 ≤ M) →
      f ⬝ᵥ ((Host.resp K β H ν).Lap *ᵥ f) ≤ Cu * (β / K * M))
    {am ap : ℝ} (ham : am ≤ 1 / (6800 * Cgp)) (hap : 459 * Cu ≤ ap) (G : Spatial.CellGrid l)
    (hG : G.Comparable (1 / 3) 1 (Real.sqrt (K / β))) :
    Host.FormEquiv (Spatial.SpatialData.ofResp (Host.resp K β H ν)) G am ap := by
  have hK : 0 < K := by
    have := (le_div_iff₀ hβ).1 hKβ
    linarith
  set d := Host.resp K β H ν with hd
  have hdh : d.h = β / K := rfl
  have hh : 0 < β / K := div_pos hβ hK
  have hh1 : β / K ≤ 1 := by
    rw [← inv_div]
    exact inv_le_one_of_one_le₀ hKβ
  set ℓ := Real.sqrt (K / β) with hℓ
  have hℓ1 : 1 ≤ ℓ := Real.one_le_sqrt.2 hKβ
  have hℓ0 : 0 < ℓ := by linarith
  have hℓs : 1 / Real.sqrt (β / K) = ℓ := by
    rw [one_div, ← Real.sqrt_inv, inv_div]
  have hℓ2 : β / K * ℓ ^ 2 = 1 := by
    rw [hℓ, Real.sq_sqrt (div_pos hK hβ).le]
    field_simp
  have hM := Host.resp_isMarkov hH hK hβ hroot
  have hmass : ∀ a, d.mass a = β / K * (ν a).im ^ 2 := fun a => rfl
  have him : ∀ a, 1 / 2 ≤ (ν a).im ∧ (ν a).im ≤ 3 / 2 := fun a => by
    have h1 := (Complex.abs_im_le_norm (ν a - w)).trans (hν a)
    rw [Complex.sub_im, hw, abs_le] at h1
    constructor <;> linarith [h1.1, h1.2]
  have hlo : ∀ a, β / K / 4 ≤ d.mass a := fun a => by
    rw [hmass]
    nlinarith [him a, mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) (him a).1 2) hh.le]
  have hhi : ∀ a, d.mass a ≤ 9 / 4 * (β / K) := fun a => by
    rw [hmass]
    have h0 : 0 ≤ (ν a).im := by linarith [(him a).1]
    nlinarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 (him a).2 2) hh.le]
  have hcell := (Host.resp_bounds hβ hKβ hl H hw hν).2 G hG
  set ρ := ⌈ℓ / 3⌉₊ with hρ
  have harc : ∀ {k : ℕ} (cz : ZMod l → Fin k), Spatial.ArcComparable cz (1 / 3) 1 ℓ →
      ∀ i, ∃ a : ZMod l, ∃ len : ℕ, 0 < len ∧ len ≤ l ∧ ρ ≤ len ∧
        ∀ t, cz t = i ↔ (t - a).val < len := by
    intro k cz h i
    obtain ⟨a, len, h0, h1, h2, h3, -⟩ := h i
    refine ⟨a, len, h0, h1, Nat.ceil_le.2 ?_, h2⟩
    rcases h3 with h3 | h3
    · linarith
    · rw [h3]
      linarith
  have hdiam1 : ∀ {k : ℕ} (cz : ZMod l → Fin k), Spatial.ArcComparable cz (1 / 3) 1 ℓ →
      ∀ a b, cz a = cz b → (cyclicDist a b : ℝ) ≤ ℓ := by
    intro k cz h a b hab
    obtain ⟨o, len, -, h1, h2, -, h4⟩ := h (cz b)
    have h5 := pr_arc_dist h1 ((h2 a).1 hab) ((h2 b).1 rfl)
    have h6 : (cyclicDist a b : ℝ) ≤ len := by exact_mod_cast h5.le
    linarith
  have hstep : ∀ (f : Site l → ℝ) (u v : ℕ), u ≤ ρ → v ≤ ρ →
      ∑ x, (f (x + ((u : ZMod l), (v : ZMod l))) - f x) ^ 2 ≤
        51 * G.form d.mass f / (β / K) := by
    intro f u v hu hv
    rw [le_div_iff₀ hh, mul_comm]
    exact pr_step_form G d.mass f hh hlo (fun I => (hcell I).2) _ fun x =>
      pr_cell_step G ρ (harc _ hG.1) (harc _ hG.2) x hu hv
  intro f
  change am * G.form d.mass f ≤ _ ∧ _ ≤ ap * G.form d.mass f
  rw [← pr_lap_pair d hM f]
  have hD := pr_form_terms G d.mass f fun a => (hM.1 a).le
  have hD0 : 0 ≤ G.form d.mass f := add_nonneg hD.1 hD.2
  constructor
  · have h1 := pr_form_le_local G d.mass f hh hh1 (fun a => hM.1 a) hhi (fun I => (hcell I).1)
      fun a b hab => by
        rw [hℓs]
        have h2 := hdiam1 _ hG.1 a.1 b.1 (congrArg Prod.fst hab)
        have h3 := hdiam1 _ hG.2 a.2 b.2 (congrArg Prod.snd hab)
        unfold torusDist
        rw [Nat.cast_max]
        exact max_le h2 h3
    have h2 := hLP f
    rw [hdh] at h2
    have h3 := h1.trans (mul_le_mul_of_nonneg_left h2 (by norm_num : (0 : ℝ) ≤ 6800))
    refine (mul_le_mul_of_nonneg_right ham hD0).trans ?_
    rw [one_div_mul_eq_div, div_le_iff₀ (by positivity)]
    linarith
  · have h1 := hup f (3 * ρ) (9 * (51 * G.form d.mass f / (β / K))) (by
        have h2 : ℓ ≤ ((3 * ρ : ℕ) : ℝ) := by
          push_cast
          have := Nat.le_ceil (ℓ / 3)
          linarith
        have h3 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hℓ0.le h2 2) hh.le
        rwa [hℓ2] at h3) fun a b ha hb => pr_step_three f ρ _ (hstep f) a b ha hb
    refine h1.trans (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hap hD0))
    field_simp
    ring

end Forms

/-! ### The spatial bounds -/

section SpatialPart

/-- The two descriptions of a rectangle of sides at most `l`. -/
private theorem pr_rect (s : Site l) {a b : ℕ} (ha : a ≤ l) (hb : b ≤ l) :
    rect s a b = Host.rect s a b := by
  ext x
  simp only [rect, Host.rect, Finset.mem_image, Finset.mem_product, Finset.mem_range,
    Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨p, ⟨h1, h2⟩, rfl⟩
    simp only [Prod.fst_add, Prod.snd_add, add_sub_cancel_left]
    rw [ZMod.val_natCast_of_lt (h1.trans_le ha), ZMod.val_natCast_of_lt (h2.trans_le hb)]
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    refine ⟨((x.1 - s.1).val, (x.2 - s.2).val), ⟨h1, h2⟩, ?_⟩
    ext <;> simp

/-- The two distances to a set of sites. -/
private theorem pr_rhoSet (d : RespData l) (S : Finset (Site l)) (x : Site l) :
    rhoSet d x S = Host.setDist S x * Real.sqrt d.h := by
  unfold rhoSet Host.setDist
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp
  · rw [← Finset.inf'_eq_csInf_image S hS, ← Finset.inf'_eq_csInf_image S hS,
      Finset.apply_inf'_eq_inf'_comp hS (fun t => t * Real.sqrt d.h)
      (fun a b => min_mul_of_nonneg a b (Real.sqrt_nonneg _))]
    rfl

/-- The mixed norm of the entrywise conjugate. -/
private theorem pr_mix_conj {c : Site l → ℝ} {M M' : Matrix (Site l) (Site l) ℂ} {t : ℝ}
    (h : MixLe c M t) (hM : ∀ a b, M' a b = star (M a b)) : MixLe c M' t := by
  intro x
  have h1 := h (star x)
  have e1 : ∀ a, ‖(M' *ᵥ x) a‖ = ‖(M *ᵥ star x) a‖ := fun a => by
    rw [← norm_star ((M *ᵥ star x) a)]
    congr 1
    simp only [mulVec, dotProduct, star_sum, star_mul', Pi.star_apply, star_star, hM]
  have e2 : ∀ a, ‖(star x) a‖ = ‖x a‖ := fun a => norm_star _
  unfold wNorm at h1 ⊢
  simp only [e1, e2] at h1 ⊢
  exact h1

/-- (17.2) [as:spatial] at every list of orders at most `M_o` from the bounds of `J` and (14.4)
[wa:terminal], with the same constants. -/
private theorem pr_spatial (d : RespData l) (hC : d.Cᵀ = d.C) (hh : 0 < d.h)
    (hl : 1 / Real.sqrt d.h ≤ l) {Mo : ℕ} {Cm Cv : ℕ → ℝ} (hJ : ∀ m', m' ≤ Mo → d.J m' ≤ Cm m')
    (hT : ∀ v', v' ≤ Mo → TerminalEnd d v' (Cv v')) (𝔅 𝔙 : Finset ℕ)
    (h𝔅 : 𝔅 ⊆ Finset.range (Mo + 1)) (h𝔙 : 𝔙 ⊆ Finset.range (Mo + 1)) :
    Host.SpatialBounds d 𝔅 𝔙 Cm Cv := by
  refine ⟨fun b hb => hJ b (Nat.lt_succ_iff.1 (Finset.mem_range.1 (h𝔅 hb))), fun v hv => ?_⟩
  obtain ⟨h1, h2⟩ := hT v (Nat.lt_succ_iff.1 (Finset.mem_range.1 (h𝔙 hv)))
  refine ⟨h1, fun s w₁ w₂ _ _ hw₁ hw₂ => ?_⟩
  have hs : 0 < Real.sqrt d.h := Real.sqrt_pos.2 hh
  rw [← le_div_iff₀ hs] at hw₁ hw₂
  have hl' : ∀ {w : ℕ}, (w : ℝ) ≤ 1 / Real.sqrt d.h → w ≤ l := fun {w} hw => by
    exact_mod_cast hw.trans hl
  have h3 := h2 s w₁ w₂ hw₁ hw₂
  rw [pr_rect s (hl' hw₁) (hl' hw₂)] at h3
  have h4 : MixLe d.mass (Host.weighted d v (Host.rect s w₁ w₂) d.C) (Cv v) := by
    simp only [pr_rhoSet] at h3
    exact h3
  refine ⟨h4, pr_mix_conj h4 fun a b => ?_⟩
  have hsym : d.C b a = d.C a b := congrFun (congrFun hC a) b
  simp only [Host.weighted, Matrix.mul_diagonal, Matrix.diagonal_mul, conjTranspose_apply, hsym]
  rw [star_mul', star_mul', Complex.star_def, Complex.conj_ofReal]
  congr 1
  split_ifs <;> simp

end SpatialPart

/-! ### Real sizes -/

section Sizes

open Filter

/-- Powers of the logarithm against a power. -/
private theorem pr_log (C : ℝ) (n : ℕ) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ x : ℝ in atTop, C * (2 + Real.log x) ^ n ≤ x ^ a := by
  have h := (isLittleO_log_rpow_rpow_atTop (n : ℝ) ha).bound
    (c := (|C| * 2 ^ n + 1)⁻¹) (by positivity)
  filter_upwards [h, Real.tendsto_log_atTop.eventually_ge_atTop 2, eventually_ge_atTop (0 : ℝ)]
    with x hx h2 h0
  have hl0 : 0 ≤ Real.log x := le_trans zero_le_two h2
  rw [Real.rpow_natCast, Real.norm_of_nonneg (pow_nonneg hl0 n),
    Real.norm_of_nonneg (Real.rpow_nonneg h0 _), inv_mul_eq_div, le_div_iff₀ (by positivity)] at hx
  refine le_trans ?_ hx
  have h3 : (2 + Real.log x) ^ n ≤ 2 ^ n * Real.log x ^ n := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by linarith) (by linarith) n
  have h4 : C * (2 + Real.log x) ^ n ≤ |C| * (2 ^ n * Real.log x ^ n) :=
    mul_le_mul (le_abs_self C) h3 (pow_nonneg (by linarith) n) (abs_nonneg _)
  refine h4.trans ?_
  have h5 : 0 ≤ Real.log x ^ n := pow_nonneg hl0 n
  have e : Real.log x ^ n * (|C| * 2 ^ n + 1) =
      |C| * (2 ^ n * Real.log x ^ n) + Real.log x ^ n := by ring
  rw [e]
  linarith

/-- The conditions on `𝔪` alone, for `A_b` and the tolerance `δ`. -/
structure Producer_Size (Ab δ 𝔪 : ℝ) : Prop where
  h64 : 64 ≤ 𝔪
  hY1 : 8 * (2 + Real.log 𝔪) ≤ 𝔪
  hY2 : (2 + Real.log 𝔪) ^ 2 ≤ 𝔪 ^ (1 / 2 : ℝ)
  hY3 : (2 + Real.log 𝔪) ^ 3 ≤ 𝔪
  hZ : 30 * (2 + Real.log 𝔪) ≤ 𝔪 ^ (0.4 : ℝ)
  hE : 180 * (2 + Real.log 𝔪) ≤ 𝔪 ^ (0.13 : ℝ)
  hG : 12 * (2 + Real.log 𝔪) ≤ 𝔪 ^ (dExp / Ab)
  hd : 343 ≤ 𝔪 ^ dExp
  hq : 2 + δ⁻¹ ≤ 𝔪 ^ (dExp / 10000 / Ab)

/-- The conditions hold for all large `𝔪`. -/
private theorem pr_size {Ab : ℝ} (hAb : 0 < Ab) (δ : ℝ) :
    ∀ᶠ 𝔪 : ℝ in atTop, Producer_Size Ab δ 𝔪 := by
  have hd0 : 0 < dExp := by norm_num [dExp]
  filter_upwards [eventually_ge_atTop (64 : ℝ), pr_log 8 1 one_pos,
    pr_log 1 2 (show (0 : ℝ) < 1 / 2 by norm_num), pr_log 1 3 one_pos,
    pr_log 30 1 (show (0 : ℝ) < 0.4 by norm_num), pr_log 180 1 (show (0 : ℝ) < 0.13 by norm_num),
    pr_log 12 1 (div_pos hd0 hAb), (tendsto_rpow_atTop hd0).eventually_ge_atTop 343,
    (tendsto_rpow_atTop (div_pos (div_pos hd0 (by norm_num : (0 : ℝ) < 10000)) hAb)
      ).eventually_ge_atTop (2 + δ⁻¹)] with 𝔪 h1 h2 h3 h4 h5 h6 h7 h8 h9
  rw [pow_one, Real.rpow_one] at h2
  rw [one_mul] at h3 h4
  rw [Real.rpow_one] at h4
  rw [pow_one] at h5 h6 h7
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩

/-- The sizes in powers of `𝔟` when `𝔪 ≤ 𝔟^{A_b}`. -/
private theorem pr_size_b {Ab δ 𝔪 𝔟 : ℝ} (hAb : 0 < Ab) (h : Producer_Size Ab δ 𝔪) (h𝔟 : 0 < 𝔟)
    (h𝔪𝔟 : 𝔪 ≤ 𝔟 ^ Ab) :
    1 < 𝔟 ∧ 12 * (2 + Real.log 𝔪) ≤ 𝔟 ^ dExp ∧ 2 + δ⁻¹ ≤ 𝔟 ^ (dExp / 10000) := by
  have h𝔪0 : 0 < 𝔪 := by linarith [h.h64]
  have h1 : 𝔪 ^ (1 / Ab) ≤ 𝔟 := (Real.rpow_le_rpow_iff (Real.rpow_nonneg h𝔪0.le _) h𝔟.le hAb).1
    (by rwa [← Real.rpow_mul h𝔪0.le, one_div_mul_cancel hAb.ne', Real.rpow_one])
  have h2 : ∀ x : ℝ, 0 ≤ x → 𝔪 ^ (x / Ab) ≤ 𝔟 ^ x := fun x hx => by
    have h2 := Real.rpow_le_rpow (Real.rpow_nonneg h𝔪0.le _) h1 hx
    rwa [← Real.rpow_mul h𝔪0.le, one_div_mul_eq_div] at h2
  refine ⟨lt_of_lt_of_le (Real.one_lt_rpow (by linarith [h.h64]) (by positivity)) h1,
    h.hG.trans (h2 _ (by norm_num [dExp])), h.hq.trans (h2 _ (by norm_num [dExp]))⟩

end Sizes

/-! ### The incoming states -/

section Incoming

variable {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

private theorem pr_opSum (A : ℕ → Matrix (Site l) (Site l) ℂ) (n : ℕ) {t : ℝ} (ht : 0 ≤ t)
    (hA : ∀ i < n, OpNormLe (A i) t) : OpNormLe (∑ i ∈ Finset.range n, A i) (n * t) := by
  open scoped Matrix.Norms.L2Operator in
  have h : ‖∑ i ∈ Finset.range n, A i‖ ≤ ∑ i ∈ Finset.range n, t :=
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi =>
      lateSmoothSteps_norm_le ht (hA i (Finset.mem_range.1 hi)))
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h
  exact (lateSmoothSteps_opNormLe_iff (mul_nonneg (Nat.cast_nonneg n) ht)).2 h

/-- `C` is symmetric at a positive solution. -/
private theorem pr_C_symm {d : RespData l} (hd : RootState d) : d.Cᵀ = d.C := by
  obtain ⟨-, -, H, E, hH, hν, hG⟩ := hd
  have hGsym : ∀ x z, d.G z x = d.G x z := fun x z => by
    rw [hG]
    exact root_resolvent_symm hH.1 hH.2 hν.1 x z
  ext a b
  simp only [transpose_apply, RespData.C, of_apply, hGsym a b]
  ring

/-- One installed correction: at an incoming positive solution with `1/2 ≤ y ≤ 2`, `β ≤ 1` and
`‖G⁻¹‖ ≤ 𝔟^d`, the bound of the norm of the correction of an allowed family. -/
private theorem pr_corr {Ω κ : Type*} (c : StageCorr' l Ω κ) (j : ℕ) (ω : Ω) {d : RespData l}
    {𝔟 : ℝ} (h𝔟 : 1 ≤ 𝔟) (hd : RootState d) (hβ : d.β ≤ 1)
    (hA : c.AllowedAt' (𝔟 ^ (-bcExp)) j ω d) (hy : ∀ x, 1 / 2 ≤ d.y x ∧ d.y x ≤ 2)
    (hG : OpNormLe d.G⁻¹ (𝔟 ^ dExp)) :
    OpNormLe ((stageCorrE' c j ω).map Complex.ofReal)
      (1.3 * 2 ^ (1.735 : ℝ) * 𝔟 ^ (0.735 * dExp) * 𝔟 ^ (-bcExp) * d.β ^ (0.265 : ℝ)) := by
  have hL : (realL d).IsSymm := by
    have h1 : (d.C⁻¹)ᵀ = d.C⁻¹ := by rw [transpose_nonsing_inv, pr_C_symm hd]
    ext x z
    have h2 := congrFun (congrFun h1 x) z
    simp only [transpose_apply] at h2 ⊢
    simp only [realL, of_apply, h2]
  exact stageCorrE'_normLe (Ω := Unit) ⟨fun _ => c.cell j, fun _ _ => c.V j ω, fun _ _ => c.Φ j ω⟩
    (fun _ _ => d) 𝔟 2 0 h𝔟 one_le_two (fun _ _ _ => ⟨hd.1, hβ⟩) (fun _ _ _ => hL)
    (fun _ _ _ => hA) 0 () le_rfl
    (fun x => ⟨by rw [inv_eq_one_div]; exact (hy x).1, (hy x).2⟩) hG

/-- Along a run whose fields at the joins `≤ N` are within `1/2` of `m/Y` and whose potentials are
at most `1`, the incoming states are positive solutions with `‖G⁻¹‖ ≤ 𝔟^d`. -/
private theorem pr_incoming {κ : Type} {E 𝔪 𝔟 ρ Ab δ : ℝ} {m : ℂ} (g : GridNodes n)
    (c : StageCorr' l (GridSpace (Site l) n Ωs) κ) {k : ℕ → ℕ} (hk : StrictMono k)
    (ω : GridSpace (Site l) n Ωs) {N : ℕ} (hS : Producer_Size Ab δ 𝔪) (h𝔟1 : 1 < 𝔟)
    (h𝔟G : 12 * (2 + Real.log 𝔪) ≤ 𝔟 ^ dExp) (hY0 : 1 / 7 ≤ m.im)
    (hY1 : m.im ≤ 2 + Real.log 𝔪) (hre : |m.re| ≤ 1) (hE : |E| ≤ 5)
    (hN : (N : ℝ) ≤ 30 * Real.log 𝔪)
    (hν : ∀ j ≤ N, ∀ x, ‖(stagePre' E 𝔪 𝔟 ρ m g c k ω j).ν x - m / (m.im : ℂ)‖ ≤ 1 / 2)
    (hX : ∀ j ≤ N, ∀ x, |gridX g (1 / 𝔪) (k j) ω x| ≤ 1)
    (hA : ∀ j ≤ N, c.AllowedAt' (𝔟 ^ (-bcExp)) j ω (stagePre' E 𝔪 𝔟 ρ m g c k ω j)) :
    ∀ j ≤ N, RootState (stagePre' E 𝔪 𝔟 ρ m g c k ω j) ∧
      IsUnit (stagePre' E 𝔪 𝔟 ρ m g c k ω j).G.det ∧
      OpNormLe (stagePre' E 𝔪 𝔟 ρ m g c k ω j).G⁻¹ (𝔟 ^ dExp) := by
  have h𝔪1 : (1 : ℝ) ≤ 𝔪 := by linarith [hS.h64]
  have h𝔪0 : 0 < 𝔪 := by linarith
  have h𝔟0 : 0 < 𝔟 := by linarith
  have hY : 0 < m.im := by linarith
  have hlog0 : 0 ≤ Real.log 𝔪 := Real.log_nonneg h𝔪1
  have hw : (m / (m.im : ℂ)).im = 1 := by rw [Complex.div_ofReal_im, div_self hY.ne']
  have hmn : ‖m‖ ≤ 1 + m.im := by
    have h := Complex.norm_le_abs_re_add_abs_im m
    rw [abs_of_pos hY] at h
    linarith
  set ℰ := stageCorrE' c with hℰ
  have hs : ∀ j ω, (ℰ j ω).IsSymm := fun j ω => stageCorrE'_isSymm c j ω
  have hy : ∀ j ≤ N, ∀ x, 1 / 2 ≤ (stagePre' E 𝔪 𝔟 ρ m g c k ω j).y x ∧
      (stagePre' E 𝔪 𝔟 ρ m g c k ω j).y x ≤ 2 := fun j hj x => by
    have h1 := (Complex.abs_im_le_norm _).trans (hν j hj x)
    rw [Complex.sub_im, hw, abs_le] at h1
    unfold RespData.y
    constructor <;> linarith [h1.1, h1.2]
  have hroot : ∀ j ≤ N, RootState (stagePre' E 𝔪 𝔟 ρ m g c k ω j) := fun j hj => by
    rcases prop_asm_pre_state E 𝔪 𝔟 ρ m g hs hk h𝔪0 hY h𝔟1 ω j with h | h
    · exact h.2.1
    · exfalso
      have h1 := (hy j hj 0).1
      have h2 : (stagePre' E 𝔪 𝔟 ρ m g c k ω j).y 0 = 0 := by
        change ((stagePreE E 𝔪 𝔟 ρ m g ℰ k ω j).ν 0).im = 0
        rw [h.2]
        rfl
      rw [h2] at h1
      norm_num at h1
  have hβ : ∀ j, (stagePre' E 𝔪 𝔟 ρ m g c k ω j).β =
      m.im ^ 2 * remVar (1 / 𝔪) (gridTime g (k j)) := fun j => rfl
  have hrem : ∀ j, remVar (1 / 𝔪) (gridTime g (k j)) ≤ 1 / 𝔪 := fun j =>
    mul_le_of_le_one_right (one_div_nonneg.2 h𝔪0.le)
      (Real.exp_le_one_iff.2 (neg_nonpos.2 (stb_time_nonneg g _)))
  have hrem0 : ∀ j, 0 ≤ remVar (1 / 𝔪) (gridTime g (k j)) := fun j =>
    mul_nonneg (one_div_nonneg.2 h𝔪0.le) (Real.exp_nonneg _)
  have hY2 : m.im ^ 2 ≤ 𝔪 ^ (1 / 2 : ℝ) := (pow_le_pow_left₀ hY.le hY1 2).trans hS.hY2
  have hβle : ∀ j, (stagePre' E 𝔪 𝔟 ρ m g c k ω j).β ≤ 𝔪 ^ (-(1 / 2) : ℝ) := fun j => by
    rw [hβ]
    refine (mul_le_mul hY2 (hrem j) (hrem0 j) (Real.rpow_nonneg h𝔪0.le _)).trans_eq ?_
    rw [one_div 𝔪, ← Real.rpow_neg_one 𝔪, ← Real.rpow_add h𝔪0]
    norm_num
  have h12 : 12 * max 1 m.im ≤ 𝔟 ^ dExp := by
    refine le_trans (mul_le_mul_of_nonneg_left (max_le (by linarith) hY1) (by norm_num)) h𝔟G
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro hj
    refine ⟨hroot j hj, ?_⟩
    set S : Matrix (Site l) (Site l) ℂ :=
      (∑ i ∈ Finset.range j, ℰ i ω).map Complex.ofReal with hSd
    have hℰn : ∀ i < j, OpNormLe ((ℰ i ω).map Complex.ofReal) (6 * 𝔪 ^ (-(0.13 : ℝ))) := by
      intro i hi
      have hβ0 := (hroot i (by omega)).1.le
      have hβ1 : (stagePre' E 𝔪 𝔟 ρ m g c k ω i).β ≤ 1 :=
        (hβle i).trans (Real.rpow_le_one_of_one_le_of_nonpos h𝔪1 (by norm_num))
      refine lateSteps_opNormLe_mono (pr_corr c i ω h𝔟1.le (hroot i (by omega)) hβ1
        (hA i (by omega)) (hy i (by omega)) (ih i hi (by omega)).2.2) ?_ ?_
      · exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity)
          (Real.rpow_nonneg h𝔟0.le _)) (Real.rpow_nonneg h𝔟0.le _)) (Real.rpow_nonneg hβ0 _)
      · have h5 : (stagePre' E 𝔪 𝔟 ρ m g c k ω i).β ^ (0.265 : ℝ) ≤ 𝔪 ^ (-(0.13 : ℝ)) := by
          refine (Real.rpow_le_rpow hβ0 (hβle i) (by norm_num)).trans ?_
          rw [← Real.rpow_mul h𝔪0.le]
          exact Real.rpow_le_rpow_of_exponent_le h𝔪1 (by norm_num)
        have h6 : 𝔟 ^ (0.735 * dExp) * 𝔟 ^ (-bcExp) ≤ 1 := by
          rw [← Real.rpow_add h𝔟0]
          exact Real.rpow_le_one_of_one_le_of_nonpos h𝔟1.le (by norm_num [dExp, bcExp])
        have h7 : (2 : ℝ) ^ (1.735 : ℝ) ≤ 4 := by
          refine (Real.rpow_le_rpow_of_exponent_le one_le_two
            (show (1.735 : ℝ) ≤ ((2 : ℕ) : ℝ) by norm_num)).trans_eq ?_
          rw [Real.rpow_natCast]
          norm_num
        have h8 : 1.3 * (2 : ℝ) ^ (1.735 : ℝ) * (𝔟 ^ (0.735 * dExp) * 𝔟 ^ (-bcExp)) ≤
            6 * 1 := mul_le_mul (by linarith) h6 (mul_nonneg (Real.rpow_nonneg h𝔟0.le _)
            (Real.rpow_nonneg h𝔟0.le _)) (by norm_num)
        have h9 := mul_le_mul h8 h5 (Real.rpow_nonneg hβ0 _) (by norm_num)
        linear_combination h9
    have hS1 : OpNormLe S 1 := by
      have h6 : 0 ≤ 6 * 𝔪 ^ (-(0.13 : ℝ)) :=
        mul_nonneg (by norm_num) (Real.rpow_nonneg h𝔪0.le _)
      have e : S = ∑ i ∈ Finset.range j, (ℰ i ω).map Complex.ofReal := by
        rw [hSd]
        ext a b
        simp only [Matrix.map_apply, Matrix.sum_apply, Complex.ofReal_sum]
      have hjN : (j : ℝ) ≤ 30 * Real.log 𝔪 := le_trans (by exact_mod_cast hj) hN
      rw [e]
      refine lateSteps_opNormLe_mono (pr_opSum _ j h6 hℰn) (mul_nonneg (Nat.cast_nonneg j) h6)
        ((mul_le_mul_of_nonneg_right hjN h6).trans ?_)
      rw [Real.rpow_neg h𝔪0.le, ← mul_assoc, ← div_eq_mul_inv,
        div_le_one (Real.rpow_pos_of_pos h𝔪0 _)]
      linarith [hS.hE]
    set μ := (stagePreRootE E 𝔪 𝔟 ρ m g ℰ k ω j).getD 0 with hμ
    have hPre : stagePre' E 𝔪 𝔟 ρ m g c k ω j =
        baseData (hopping l + ((m.im⁻¹ : ℝ) : ℂ) • S) E (1 / 𝔪) m.im
          (gridX g (1 / 𝔪) (k j) ω, gridTime g (k j)) μ := rfl
    have hμn : ∀ x, ‖μ x‖ ≤ 𝔪 := fun x => by
      have h1 : (stagePre' E 𝔪 𝔟 ρ m g c k ω j).ν x = μ x / (m.im : ℂ) := rfl
      have h2 := (norm_le_norm_add_norm_sub' ((stagePre' E 𝔪 𝔟 ρ m g c k ω j).ν x)
        (m / (m.im : ℂ))).trans (add_le_add le_rfl (hν j hj x))
      rw [h1, norm_div, norm_div, Complex.norm_real, Real.norm_of_nonneg hY.le, div_le_iff₀ hY,
        add_mul, div_mul_cancel₀ _ hY.ne'] at h2
      linarith [hS.hY1]
    have hR := hroot j hj
    rw [hPre] at hR ⊢
    have h := BorelJoinStep_incoming S E (1 / 𝔪) m.im hY _ μ (one_div_pos.2 h𝔪0) hR hS1
      (fun x => hX j hj x) hE fun x => by
        refine (mul_le_mul (hrem j) (hμn x) (norm_nonneg _) (one_div_nonneg.2 h𝔪0.le)).trans_eq ?_
        exact one_div_mul_cancel h𝔪0.ne'
    exact ⟨h.1, lateSteps_opNormLe_mono h.2 (by positivity) h12⟩

end Incoming

/-! ### The hypotheses at an incoming state -/

section JumpPart

private theorem pr_wNorm_nonneg (p : ℝ) {c : Site l → ℝ} (hc : ∀ a, 0 ≤ c a)
    (x : Site l → ℂ) : 0 ≤ wNorm p c x :=
  Real.rpow_nonneg (Finset.sum_nonneg fun a _ =>
    mul_nonneg (Real.rpow_nonneg (hc a) _) (Real.rpow_nonneg (norm_nonneg _) _)) _

private theorem pr_mix_mono {c : Site l → ℝ} (hc : ∀ a, 0 ≤ c a)
    {M : Matrix (Site l) (Site l) ℂ} {t t' : ℝ} (h : MixLe c M t) (ht : t ≤ t') : MixLe c M t' :=
  fun x => (h x).trans (mul_le_mul_of_nonneg_right ht (pr_wNorm_nonneg _ hc x))

/-- The scales at time `s ≤ 60 log 𝔪`: `h = Y³e^{−s}/𝔪²`, with `𝔪^{−62}/343 ≤ h ≤ 1` and
`β ≥ 𝔪^{−61}/49`. -/
private theorem pr_scales {Ab δ 𝔪 Y s : ℝ} (hS : Producer_Size Ab δ 𝔪) (hY0 : 1 / 7 ≤ Y)
    (hY1 : Y ≤ 2 + Real.log 𝔪) (hs0 : 0 ≤ s) (hs : s ≤ 60 * Real.log 𝔪) :
    0 < Y ^ 2 * remVar (1 / 𝔪) s ∧ 0 < 𝔪 / Y ∧
      Y ^ 2 * remVar (1 / 𝔪) s / (𝔪 / Y) ≤ 1 ∧
      (𝔪 ^ 62 * 343)⁻¹ ≤ Y ^ 2 * remVar (1 / 𝔪) s / (𝔪 / Y) ∧
      (𝔪 ^ 61 * 49)⁻¹ ≤ Y ^ 2 * remVar (1 / 𝔪) s := by
  have h𝔪1 : (1 : ℝ) ≤ 𝔪 := by linarith [hS.h64]
  have h𝔪0 : 0 < 𝔪 := by linarith
  have hY : 0 < Y := by linarith
  have hexp : Real.exp (60 * Real.log 𝔪) = 𝔪 ^ 60 := by
    rw [show (60 : ℝ) * Real.log 𝔪 = ((60 : ℕ) : ℝ) * Real.log 𝔪 by norm_num,
      Real.exp_natCast_mul, Real.exp_log h𝔪0]
  have he : (𝔪 ^ 60)⁻¹ ≤ Real.exp (-s) := by
    rw [← hexp, ← Real.exp_neg]
    exact Real.exp_le_exp.2 (by linarith)
  have he0 := Real.exp_pos (-s)
  have he1 : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hβ : Y ^ 2 * remVar (1 / 𝔪) s = Y ^ 2 * Real.exp (-s) / 𝔪 := by
    rw [remVar]
    ring
  have hh : Y ^ 2 * remVar (1 / 𝔪) s / (𝔪 / Y) = Y ^ 3 * Real.exp (-s) / 𝔪 ^ 2 := by
    rw [hβ]
    field_simp
  refine ⟨by rw [hβ]; positivity, by positivity, ?_, ?_, ?_⟩
  · rw [hh, div_le_one (by positivity)]
    have h1 : Y ^ 3 ≤ 𝔪 := (pow_le_pow_left₀ hY.le hY1 3).trans hS.hY3
    have h2 : Y ^ 3 * Real.exp (-s) ≤ 𝔪 * 1 := mul_le_mul h1 he1 he0.le h𝔪0.le
    nlinarith
  · rw [hh, le_div_iff₀ (by positivity)]
    have h1 : (1 / 7 : ℝ) ^ 3 ≤ Y ^ 3 := pow_le_pow_left₀ (by norm_num) hY0 3
    have h2 : (1 / 7 : ℝ) ^ 3 * (𝔪 ^ 60)⁻¹ ≤ Y ^ 3 * Real.exp (-s) :=
      mul_le_mul h1 he (by positivity) (by positivity)
    refine le_trans (le_of_eq ?_) h2
    field_simp
    norm_num
  · rw [hβ, le_div_iff₀ h𝔪0]
    have h1 : (1 / 7 : ℝ) ^ 2 ≤ Y ^ 2 := pow_le_pow_left₀ (by norm_num) hY0 2
    have h2 : (1 / 7 : ℝ) ^ 2 * (𝔪 ^ 60)⁻¹ ≤ Y ^ 2 * Real.exp (-s) :=
      mul_le_mul h1 he (by positivity) (by positivity)
    refine le_trans (le_of_eq ?_) h2
    field_simp
    norm_num

/-- The hypotheses of Proposition 9 [co:jump] at an incoming positive solution with the lines
(14.2) [wa:ordinary], (14.3) [wa:spatial], `Δ ≤ 1/2`, and `‖G⁻¹‖ ≤ 𝔟^d`, for large caps. -/
private theorem pr_jump {d d₀ : RespData l} {Ab δ c₀ s 𝔪 𝔟 Λ As Bs CP C Δ aS bS R : ℝ} {m : ℂ}
    {Fam : Set (Site l → ℝ)} (hS : Producer_Size Ab δ 𝔪) (h𝔟1 : 1 < 𝔟) (hδ : 0 < δ)
    (h𝔟q : 2 + δ⁻¹ ≤ 𝔟 ^ (dExp / 10000)) (hY0 : 1 / 7 ≤ m.im) (hY1 : m.im ≤ 2 + Real.log 𝔪)
    (hre : |m.re| ≤ 1) (hdm : d.m = 𝔪 / m.im) (hdβ : d.β = m.im ^ 2 * remVar (1 / 𝔪) s)
    (hs0 : 0 ≤ s) (hs : s ≤ 60 * Real.log 𝔪) (hl : 𝔪 ^ 32 ≤ (l : ℝ))
    (hord : Ordinary d d₀ c₀ s m 𝔟 Λ As Bs CP C Δ) (hΔ : Δ ≤ 1 / 2) (hCP : 0 ≤ CP) (hC : 0 ≤ C)
    (hpsd : LoewnerLe 0 (refL d₀.Lap c₀ s)) (hSp : SpatialFirst d Fam aS bS R C)
    (hFam : distFam ⊆ Fam) (hroot : RootState d) (hGu : IsUnit d.G.det)
    (hG : OpNormLe d.G⁻¹ (𝔟 ^ dExp)) :
    JumpHyp d d₀ c₀ s 𝔪 𝔟 (|As| + |Bs| + 1) (|As| + |Bs| + 1) (C + CP + 20) aS bS R := by
  obtain ⟨hν, hlow, -, hQ, -, hJ, -, -, hmix, hdiag, hmixN, -⟩ := hord
  have h𝔪1 : (1 : ℝ) ≤ 𝔪 := by linarith [hS.h64]
  have h𝔪0 : 0 < 𝔪 := by linarith
  have h𝔟0 : 0 < 𝔟 := by linarith
  have hY : 0 < m.im := by linarith
  have hlog1 : 1 ≤ Real.log 𝔪 := by
    rw [Real.le_log_iff_exp_le h𝔪0]
    linarith [Real.exp_one_lt_d9, hS.h64]
  have hw : (m / (m.im : ℂ)).im = 1 := by rw [Complex.div_ofReal_im, div_self hY.ne']
  have hwn : ‖m / (m.im : ℂ)‖ ≤ 8 := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hY.le, div_le_iff₀ hY]
    have h := Complex.norm_le_abs_re_add_abs_im m
    rw [abs_of_pos hY] at h
    linarith
  have hmass : ∀ a, 0 ≤ d.mass a := fun a => ((field_markov d hroot).2.2.2.2.1 a).le
  set A' := |As| + |Bs| + 1 with hA'
  have hA1 : 1 ≤ A' := by linarith [abs_nonneg As, abs_nonneg Bs]
  have hAs : As ^ 2 ≤ A' ^ 2 := by
    rw [← sq_abs As]
    exact pow_le_pow_left₀ (abs_nonneg _) (by linarith [abs_nonneg Bs]) 2
  have hBs : Bs ≤ A' := (le_abs_self Bs).trans (by linarith [abs_nonneg As])
  set C' := C + CP + 20 with hC'
  have hC1 : 1 ≤ C' := by linarith
  have hC0 : 0 ≤ C' := by linarith
  have hCinv : C'⁻¹ ≤ 1 / 7 := by
    rw [one_div]
    exact inv_anti₀ (by norm_num) (by linarith)
  obtain ⟨s1, s2, s3, s4, s5⟩ := pr_scales hS hY0 hY1 hs0 hs
  have hdh : d.h = m.im ^ 2 * remVar (1 / 𝔪) s / (𝔪 / m.im) := by rw [RespData.h, hdβ, hdm]
  have hmY : 𝔪 / d.m = m.im := by rw [hdm, div_div_cancel₀ h𝔪0.ne']
  have hd1 : 1 ≤ 𝔪 ^ dExp := by linarith [hS.hd]
  refine ⟨fun x => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hGu, hG, ?_, ?_, ?_, ?_, hl⟩
  · have h1 := (hν x).trans hΔ
    have h2 := (Complex.abs_im_le_norm _).trans h1
    rw [Complex.sub_im, hw, abs_le] at h2
    have h3 := norm_le_norm_add_norm_sub' (d.ν x) (m / (m.im : ℂ))
    unfold RespData.y
    exact ⟨by linarith, by linarith [h2.1], by linarith [h2.2]⟩
  · refine lateSteps_opNormLe_mono hQ (Real.rpow_nonneg h𝔟0.le _) ?_
    rw [Real.rpow_neg h𝔟0.le, one_div]
    exact inv_anti₀ (by norm_num) (by linarith [inv_pos.2 hδ])
  · intro f
    refine le_trans ?_ (hlow f)
    have h6 := hpsd f
    rw [zero_mulVec, dotProduct_zero] at h6
    rw [smul_mulVec, dotProduct_smul, smul_mulVec, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by linarith) h6
  · exact (hJ.trans hBs).trans (le_mul_of_one_le_left (by linarith) hC1)
  · refine (le_self_pow₀ hA1 (by norm_num : (4 : ℕ) ≠ 0)).trans
      (le_mul_of_one_le_left (by positivity) hC1)
  · exact pr_mix_mono hmass hmix (hAs.trans (le_mul_of_one_le_left (sq_nonneg _) hC1))
  · exact fun w hw x => (hdiag w hw x).trans (by linarith)
  · intro w hw
    have hkw : 𝔟 ^ aExp ≤ 𝔟 ^ kwExp :=
      Real.rpow_le_rpow_of_exponent_le h𝔟1.le (by norm_num [aExp, kwExp])
    refine pr_mix_mono hmass (hmixN w hw) (mul_le_mul ?_ hAs (sq_nonneg _) ?_)
    · exact mul_le_mul (by linarith) hkw (Real.rpow_nonneg h𝔟0.le _) hC0
    · exact mul_nonneg hC0 (Real.rpow_nonneg h𝔟0.le _)
  · refine ⟨fun x => (hSp.1 x).trans (by linarith), fun w hw F hF σ hσ => ?_⟩
    exact lateSteps_opNormLe_mono (hSp.2 w hw F (hFam hF) σ hσ) hC (by linarith)
  · rw [hmY]
    exact hCinv.trans hY0
  · rw [hmY]
    have h1 : 20 * Real.log 𝔪 ≤ C' * Real.log 𝔪 :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    linarith
  · have h3 : (𝔪 ^ (31 + dExp))⁻¹ ≤ Real.sqrt d.h := by
      refine Real.le_sqrt_of_sq_le (le_trans ?_ (s4.trans_eq hdh.symm))
      have h4 : (𝔪 ^ (31 + dExp)) ^ 2 = 𝔪 ^ 62 * (𝔪 ^ dExp) ^ 2 := by
        rw [Real.rpow_add h𝔪0, mul_pow]
        congr 1
        rw [show (31 : ℝ) = ((31 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, ← pow_mul]
      rw [inv_pow, h4]
      refine inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left ?_ (by positivity))
      exact hS.hd.trans (le_self_pow₀ hd1 two_ne_zero)
    have h9 := inv_anti₀ (inv_pos.2 (Real.rpow_pos_of_pos h𝔪0 _)) h3
    rwa [inv_inv, inv_eq_one_div] at h9
  · have h3 := inv_anti₀ (inv_pos.2 (by positivity)) (s5.trans_eq hdβ.symm)
    rw [inv_inv] at h3
    rw [one_div]
    refine h3.trans ?_
    rw [Real.rpow_add h𝔪0, show (61 : ℝ) = ((61 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact mul_le_mul_of_nonneg_left (by linarith [hS.hd]) (by positivity)

end JumpPart

/-! ### The state in the units of Lemma 13 [as:entrance] -/

section Units

omit [NeZero l] in
/-- The pencil in the rescaled units: `Y(H − E) − β diag(ν/Y) = Y(H − E − γe^{−s}diag ν)`. -/
private theorem pr_pencil (H : Matrix (Site l) (Site l) ℂ) (E Y v : ℝ) (hY : Y ≠ 0)
    (ν : Site l → ℂ) :
    fieldPencil ((Y : ℂ) • (H - (E : ℂ) • (1 : Matrix (Site l) (Site l) ℂ))) 0 (Y ^ 2 * v)
      (fun x => ν x / (Y : ℂ)) = (Y : ℂ) • fieldPencil H E v ν := by
  have hYc : (Y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hY
  ext a b
  simp only [fieldPencil, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_zero,
    zero_mul, sub_zero, diagonal_apply, Complex.ofReal_mul, Complex.ofReal_pow]
  split_ifs
  · field_simp
  · ring

/-- The state identity: the terminal state of Proposition 8 [wa:prop] is the response state of
Lemma 13 [as:entrance] with `K = 𝔪/Y`, `β = Y²·remVar(1/𝔪, s)`, the matrix `Y(H₀ + X − E)` and the
field `ν/Y`. -/
private theorem pr_state (H0 : Matrix (Site l) (Site l) ℂ) (E 𝔪 Y s : ℝ) (h𝔪 : 𝔪 ≠ 0) (hY : Y ≠ 0)
    (X : Site l → ℝ) (ν : Site l → ℂ) :
    baseData H0 E (1 / 𝔪) Y (X, s) ν = Host.resp (𝔪 / Y) (Y ^ 2 * remVar (1 / 𝔪) s)
      ((Y : ℂ) • (respHam' H0 X - (E : ℂ) • (1 : Matrix (Site l) (Site l) ℂ)))
      (fun x => ν x / (Y : ℂ)) := by
  have hYc : (Y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hY
  have e1 : 1 / (1 / 𝔪 * Y) = 𝔪 / Y := by field_simp
  have e2 : ((Y⁻¹ : ℝ) : ℂ) • (fieldPencil (respHam' H0 X) E (remVar (1 / 𝔪) s) ν)⁻¹ =
      ((Y : ℂ) • fieldPencil (respHam' H0 X) E (remVar (1 / 𝔪) s) ν)⁻¹ := by
    set P := fieldPencil (respHam' H0 X) E (remVar (1 / 𝔪) s) ν with hP
    by_cases h : IsUnit P.det
    · have h1 := Matrix.inv_smul' P (Units.mk0 (Y : ℂ) hYc) h
      rw [show (Units.mk0 (Y : ℂ) hYc) • P = (Y : ℂ) • P from rfl] at h1
      rw [h1]
      ext a b
      simp [Units.smul_def]
    · have h' : ¬ IsUnit ((Y : ℂ) • P).det := by
        rw [Matrix.det_smul]
        intro h1
        exact h (isUnit_of_mul_isUnit_right h1)
      rw [nonsing_inv_apply_not_isUnit _ h, nonsing_inv_apply_not_isUnit _ h', smul_zero]
  unfold baseData Host.resp Host.green
  rw [pr_pencil (respHam' H0 X) E Y (remVar (1 / 𝔪) s) hY ν, e1]
  simp only [e2]

/-- The positive root of a response state. -/
private theorem pr_root {K β : ℝ} {H : Matrix (Site l) (Site l) ℂ} {ν : Site l → ℂ}
    (h : RootState (Host.resp K β H ν)) : IsPositiveRoot H 0 β ν := by
  obtain ⟨-, -, H', E', -, hν, hG⟩ := h
  have hG' : (fieldPencil H 0 β ν)⁻¹ = (fieldPencil H' E' β ν)⁻¹ := hG
  refine ⟨?_, fun x => ?_, hν.2.2⟩
  · rw [← isUnit_nonsing_inv_det_iff, hG']
    exact isUnit_nonsing_inv_det _ hν.1
  · rw [hG']
    exact hν.2.1 x

end Units

/-! ### The terminal state -/

section Terminal

variable {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

omit [NeZero l] in
/-- The last join before the node `k_N` is `N`. -/
private theorem pr_lastJoin {k : ℕ → ℕ} (hk : StrictMono k) (N : ℕ) : lastJoin k (k N) = N := by
  unfold lastJoin
  rw [Nat.findGreatest_eq_iff]
  refine ⟨hk.le_apply, fun _ => le_rfl, fun j hj _ h => ?_⟩
  exact absurd (hk hj) (not_lt.2 h)

/-- At most `30 log 𝔪` stages of length at least `2` fit before the time `60 log 𝔪`. -/
private theorem pr_stages (g : GridNodes n) {L₀ s₀ Λ : ℝ} {N : ℕ} {k : ℕ → ℕ} (hL : 2 ≤ L₀)
    (h : IsStageDiv g L₀ s₀ (60 * Λ) N k) : (N : ℝ) ≤ 30 * Λ := by
  have h1 : ∑ i ∈ Finset.range N, (2 : ℝ) ≤
      ∑ i ∈ Finset.range N, (gridTime g (k (i + 1)) - gridTime g (k i)) :=
    Finset.sum_le_sum fun i hi => hL.trans (h.2.2.2.2 i (Finset.mem_range.1 hi)).1
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    Finset.sum_range_sub (fun i => gridTime g (k i)), h.2.2.2.1] at h1
  linarith [stb_time_nonneg g (k 0)]

omit [NeZero l] in
/-- The potential at the joins is at most `1`, from the start bound and the increments of the
stages. -/
private theorem pr_potential {Ab δ 𝔪 : ℝ} (hS : Producer_Size Ab δ 𝔪) (g : GridNodes n)
    {k : ℕ → ℕ} {N : ℕ} (hN : (N : ℝ) ≤ 30 * Real.log 𝔪) (ω : GridSpace (Site l) n Ωs)
    (h0 : ω ∈ startPot 𝔪 g (k 0))
    (hT : ∀ j < N, ∀ x, |gridX g (1 / 𝔪) (k (j + 1)) ω x - gridX g (1 / 𝔪) (k j) ω x| ≤
      𝔪 ^ (-(0.4 : ℝ))) :
    ∀ j ≤ N, ∀ x, |gridX g (1 / 𝔪) (k j) ω x| ≤ 1 := by
  intro j hj x
  have h𝔪0 : 0 < 𝔪 := by linarith [hS.h64]
  have ha04 : 0 ≤ 𝔪 ^ (-(0.4 : ℝ)) := Real.rpow_nonneg h𝔪0.le _
  have h1 : ∀ i ≤ N, |gridX g (1 / 𝔪) (k i) ω x| ≤ (1 + i) * 𝔪 ^ (-(0.4 : ℝ)) := by
    intro i
    induction i with
    | zero =>
      intro _
      simpa using h0 x
    | succ i ih =>
      intro hi
      have h2 := hT i (by omega) x
      have h3 := abs_sub_abs_le_abs_sub (gridX g (1 / 𝔪) (k (i + 1)) ω x)
        (gridX g (1 / 𝔪) (k i) ω x)
      have h4 := ih (by omega)
      push_cast
      linear_combination h2 + h3 + h4
  have hjN : (j : ℝ) ≤ N := by exact_mod_cast hj
  refine (h1 j hj).trans ?_
  rw [Real.rpow_neg h𝔪0.le, ← div_eq_mul_inv, div_le_one (Real.rpow_pos_of_pos h𝔪0 _)]
  linarith [hS.hZ]

/-- The terminal state on a success of the run is in the class `PTOut`: `∃ a₋ ≤ a₊` after `a_E,
c_g, C_g, A_b`, and for every choice of the other constants and every `δ > 0` a threshold `𝔪₀`. -/
private theorem pr_out (aE cg Cg : ℝ) (haE : 0 < aE) (hcg : 0 < cg) (hCg : 0 < Cg) (Ab : ℝ)
    (hAb : 1 ≤ Ab) :
    ∃ am ap : ℝ, 0 < am ∧ am ≤ ap ∧
      ∀ (B₀ L₀ Ag CP Cc C ϑ δ : ℝ), 2 ≤ L₀ → 0 < CP → 0 < Cc → 0 < C → 0 < ϑ →
      0 < δ → ∃ 𝔪₀ : ℝ, ∀ 𝔪 𝔟 : ℝ, 𝔪₀ ≤ 𝔪 →
      ∀ (l : ℕ) [NeZero l] (E : ℝ) (m : ℂ) (n : ℕ) (Ωs : Fin (n + 1) → Type)
        [∀ k, MeasurableSpace (Ωs k)] (g : GridNodes n) (N : ℕ) (k : ℕ → ℕ),
      StageFrame aE cg Cg Ab B₀ L₀ Ag 𝔪 𝔟 l E m g N k →
      ∀ (Fam : Set (Site l → ℝ)), distFam ⊆ Fam →
      ∀ (κ : Type) (c : StageCorr' l (GridSpace (Site l) n Ωs) κ) (ω : GridSpace (Site l) n Ωs)
        (ρ aS bS : ℝ) (A B R : ℝ → ℝ) (Mo : ℕ) (Cm Cv : ℕ → ℝ),
      let Δ := C * m.im ^ (-(0.15 : ℝ)) + 𝔟 ^ (-ϑ)
      let d₀ := clData E (1 / 𝔪) m.im ((0 : Site l → ℝ), 0) (fun _ => m)
      let c₀ := d₀.β / d₀.m
      let Pre := stagePre' E 𝔪 𝔟 ρ m g c k ω
      let d := stageData' E 𝔪 𝔟 ρ m g c k ω (k N)
      (∀ j ≤ N, c.AllowedAt' (𝔟 ^ (-bcExp)) j ω (Pre j)) →
      (∀ j ≤ N, CellGeom (Pre j) (c.cell j) Cc) →
      ω ∈ startPot 𝔪 g (k 0) →
      (∀ j < N, ∀ x, |gridX g (1 / 𝔪) (k (j + 1)) ω x - gridX g (1 / 𝔪) (k j) ω x| ≤
        𝔪 ^ (-(0.4 : ℝ))) →
      (∀ j ≤ N, Ordinary (Pre j) d₀ c₀ (gridTime g (k j)) m 𝔟 (Real.log 𝔪) (A (gridTime g (k j)))
          (B (gridTime g (k j))) CP C Δ ∧
        SpatialFirst (Pre j) Fam aS bS (R (gridTime g (k j))) C) →
      Ordinary d d₀ c₀ (gridTime g (k N)) m 𝔟 (Real.log 𝔪) (A (gridTime g (k N)))
        (B (gridTime g (k N))) CP C Δ →
      (∀ m' : ℕ, m' ≤ Mo → d.J m' ≤ Cm m') → (∀ v' : ℕ, v' ≤ Mo → TerminalEnd d v' (Cv v')) →
      PTOut Cm Cv am ap Mo δ l 𝔪 m d := by
  have hAb0 : 0 < Ab := by linarith
  obtain ⟨Cgp, 𝔪P, hCgp, hLP⟩ := localPoinc_of_ref cg Cg 7 Ab hcg hCg (by norm_num) hAb
  set Cf : ℝ := Real.pi ^ 2 * Cg with hCf
  have hCf0 : 0 < Cf := by positivity
  have hcf0 : 0 < cg / 7 := by positivity
  set Cu : ℝ := 18 * max Cf 2 with hCu
  have hCu0 : 0 < Cu := by positivity
  refine ⟨min 1 (1 / (6800 * Cgp)), max 1 (459 * Cu), lt_min one_pos (by positivity),
    (min_le_left _ _).trans (le_max_left _ _), ?_⟩
  intro B₀ L₀ Ag CP Cc C ϑ δ hL₀ hCP hCc hC hϑ hδ
  have hC1 : 0 < C + CP + 20 := by linarith
  obtain ⟨𝔪R, hR⟩ := centralFrame_root aE cg Cg haE Ab
  obtain ⟨𝔪S, hSy⟩ := centralFrame_symbol aE cg Cg haE hcg hCg Ab
  obtain ⟨𝔪D, hD⟩ := centralFrame_delta aE cg Cg haE ⟨1, 0, C, ϑ⟩ hϑ hC (min δ (1 / 2))
    (lt_min hδ (by norm_num)) Ab
  obtain ⟨𝔪I, hI⟩ := Anderson2D.Regrade.rg_installed Ab (C + CP + 20) Cc hAb hC1 hCc
  obtain ⟨𝔪Z, hZ⟩ := Filter.eventually_atTop.1 (pr_size hAb0 δ)
  refine ⟨max (max (max 𝔪P 𝔪R) (max 𝔪S 𝔪D)) (max 𝔪I 𝔪Z), ?_⟩
  intro 𝔪 𝔟 h𝔪 l _ E m n Ωs _ g N k hfr Fam hFam κ c ω ρ aS bS A B R Mo Cm Cv Δ d₀ c₀ Pre d
    hA hgeom hstart hT hpre hord hJ hTerm
  simp only [max_le_iff] at h𝔪
  obtain ⟨⟨⟨hmP, hmR⟩, hmS, hmD⟩, hmI, hmZ⟩ := h𝔪
  have hS := hZ 𝔪 hmZ
  obtain ⟨hY0, hY1, hre⟩ := hR B₀ L₀ Ag 𝔪 𝔟 l E m n g N k hmR hfr
  have hsym := hSy B₀ L₀ Ag 𝔪 𝔟 l E m n g N k hmS hfr
  obtain ⟨hΔ0, hΔ1⟩ := hD B₀ L₀ Ag 𝔪 𝔟 l E m n g N k hmD hfr
  change Δ ≤ _ at hΔ1
  have hΔδ : Δ ≤ δ := hΔ1.trans (min_le_left _ _)
  have hΔ2 : Δ ≤ 1 / 2 := hΔ1.trans (min_le_right _ _)
  rw [one_mul] at hY1
  obtain ⟨h𝔟0, h𝔟2, h𝔪𝔟, hev, hl32, hlB, hEa, hfree, hgapR, hmesh, hdiv⟩ := hfr
  have h𝔪1 : (1 : ℝ) ≤ 𝔪 := by linarith [hS.h64]
  have h𝔪0 : 0 < 𝔪 := by linarith
  have hY : 0 < m.im := by linarith
  have hlog1 : 1 ≤ Real.log 𝔪 := by
    rw [Real.le_log_iff_exp_le h𝔪0]
    linarith [Real.exp_one_lt_d9, hS.h64]
  have hE1 : |E| ≤ 1 :=
    hEa.trans (Real.rpow_le_one_of_one_le_of_nonpos h𝔪1 (by linarith))
  obtain ⟨h𝔟1, h𝔟G, h𝔟q⟩ := pr_size_b hAb0 hS h𝔟0 h𝔪𝔟
  have hk := hdiv.1
  have hN := pr_stages g hL₀ hdiv
  have hX := pr_potential hS g hN ω hstart hT
  have hgap : FreeGapHyp l 𝔪 E m cg Cg := hgapR 𝔪 (by
    nth_rewrite 2 [← Real.rpow_one 𝔪]
    exact Real.rpow_le_rpow_of_exponent_le h𝔪1 (by norm_num)) le_rfl m hfree
  have hsN : gridTime g (k N) = 60 * Real.log 𝔪 := hdiv.2.2.2.1
  have hpsd : ∀ s : ℝ, 0 ≤ s → LoewnerLe 0 (refL d₀.Lap c₀ s) := fun s hs =>
    lateSteps_refL_nonneg h𝔪0 hcg hfree hgap hs
  -- the incoming states
  have hinc := pr_incoming (E := E) (ρ := ρ) g c hk ω hS h𝔟1 h𝔟G hY0 hY1 hre (by linarith) hN
    (fun j hj x => ((hpre j hj).1.1 x).trans hΔ2) hX hA
  have hjump : ∀ j < N + 1, c.AllowedAt' (𝔟 ^ (-bcExp)) j ω (Pre j) ∧
      CellGeom (Pre j) (c.cell j) Cc ∧
      JumpHyp (Pre j) d₀ c₀ (gridTime g (k j)) 𝔪 𝔟
        (|A (gridTime g (k j))| + |B (gridTime g (k j))| + 1)
        (|A (gridTime g (k j))| + |B (gridTime g (k j))| + 1) (C + CP + 20) aS bS
        (R (gridTime g (k j))) := fun j hj => by
    have hj' : j ≤ N := Nat.lt_succ_iff.1 hj
    obtain ⟨h1, h2, h3⟩ := hinc j hj'
    have hs0 : 0 ≤ gridTime g (k j) := stb_time_nonneg g _
    refine ⟨hA j hj', hgeom j hj', pr_jump hS h𝔟1 hδ h𝔟q hY0 hY1 hre ?_ rfl hs0 ?_ hl32
      (hpre j hj').1 hΔ2 hCP.le hC.le (hpsd _ hs0) (hpre j hj').2 hFam h1 h2 h3⟩
    · change 1 / (1 / 𝔪 * m.im) = _
      field_simp
    · rw [← hsN]
      exact stb_time_mono g (hk.monotone hj')
  have hinst := hI 𝔪 𝔟 hmI h𝔟0 h𝔟2 h𝔪𝔟 l E m (by linarith)
    ((inv_anti₀ (by norm_num) (show (7 : ℝ) ≤ C + CP + 20 by linarith)).trans (by linarith))
    (by
      have h1 : 20 * Real.log 𝔪 ≤ (C + CP + 20) * Real.log 𝔪 :=
        mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      linarith) n Ωs g κ c k ω ρ aS bS c₀ d₀ _ _ _ (N + 1) (by push_cast; linarith) hjump
    (gridX g (1 / 𝔪) (k N) ω) fun x => (hX N le_rfl x).trans h𝔪1
  -- the state identity
  set ℰ := stageCorrE' c with hℰ
  set ν := (stageRootE E 𝔪 𝔟 ρ m g ℰ k ω (k N)).getD 0 with hν
  have hk0N : k 0 ≤ k N := hk.monotone (Nat.zero_le N)
  set Hp := Anderson2D.Regrade.scaledHam E m.im c ω (N + 1) (gridX g (1 / 𝔪) (k N) ω) with hHp
  set β := m.im ^ 2 * remVar (1 / 𝔪) (60 * Real.log 𝔪) with hβ
  have hdeq : d = Host.resp (𝔪 / m.im) β Hp (fun x => ν x / (m.im : ℂ)) := by
    have h1 : d = baseData (stageBaseE m.im ℰ ω (N + 1)) E (1 / 𝔪) m.im
        (gridX g (1 / 𝔪) (k N) ω, 60 * Real.log 𝔪) ν := by
      change stageDataE E 𝔪 𝔟 ρ m g ℰ k ω (k N) = _
      rw [stageDataE, ite_eq_right (not_lt.2 hk0N), pr_lastJoin hk N, hsN]
    rw [h1, pr_state _ E 𝔪 m.im _ h𝔪0.ne' hY.ne']
    rfl
  have hw : (m / (m.im : ℂ)).im = 1 := by rw [Complex.div_ofReal_im, div_self hY.ne']
  have hroot : RootState d := by
    rcases prop_asm_data_state E 𝔪 𝔟 ρ m g (fun j ω => stageCorrE'_isSymm c j ω) hk h𝔪0 hY h𝔟1 ω
      hk0N with h | h
    · exact h.2
    · exfalso
      have h1 := (hord.1 0).trans hΔ2
      have h2 : d.ν 0 = 0 := by
        change (stageDataE E 𝔪 𝔟 ρ m g ℰ k ω (k N)).ν 0 = 0
        rw [h.2]
        rfl
      have h3 := (Complex.abs_im_le_norm _).trans h1
      rw [h2, Complex.sub_im, hw] at h3
      norm_num at h3
  have hs60 : 0 ≤ 60 * Real.log 𝔪 := by linarith
  rw [hsN] at hord
  clear_value d
  subst hdeq
  set νp : Site l → ℂ := fun x => ν x / (m.im : ℂ) with hνp
  obtain ⟨s1, s2, s3, s4, -⟩ := pr_scales hS hY0 hY1 hs60 le_rfl
  rw [← hβ] at s1 s3 s4
  have hprt := pr_root hroot
  have hfield : ∀ x, ‖νp x - m / (m.im : ℂ)‖ ≤ Δ := hord.1
  have hKβ : 1 ≤ 𝔪 / m.im / β := by
    rw [← inv_div]
    exact (one_le_inv₀ (div_pos s1 s2)).2 s3
  have hKl : Real.sqrt (𝔪 / m.im / β) ≤ l := by
    refine Real.sqrt_le_iff.2 ⟨Nat.cast_nonneg l, ?_⟩
    have h1 := inv_anti₀ (by positivity) s4
    rw [inv_inv, inv_div] at h1
    refine h1.trans ?_
    have h2 := pow_le_pow_left₀ (by positivity) hl32 2
    have h3 : (343 : ℝ) ≤ 𝔪 ^ 2 := by nlinarith [hS.h64]
    calc 𝔪 ^ 62 * 343 ≤ 𝔪 ^ 62 * 𝔪 ^ 2 := by gcongr
      _ = (𝔪 ^ 32) ^ 2 := by ring
      _ ≤ _ := h2
  set dt := Host.resp (𝔪 / m.im) β Hp νp with hdt
  have hdh : dt.h = β / (𝔪 / m.im) := rfl
  have hhl : 1 / Real.sqrt dt.h ≤ l := by
    rw [hdh, one_div, ← Real.sqrt_inv, inv_div]
    exact hKl
  have hyt : ∀ x, 1 / 2 ≤ dt.y x ∧ dt.y x ≤ 3 / 2 := fun x => by
    have h1 := (Complex.abs_im_le_norm _).trans ((hfield x).trans hΔ2)
    rw [Complex.sub_im, hw, abs_le] at h1
    change 1 / 2 ≤ (νp x).im ∧ (νp x).im ≤ 3 / 2
    constructor <;> linarith [h1.1, h1.2]
  refine ⟨Hp, νp, rfl, hinst.1, hinst.2.1, hinst.2.2, hprt, fun x => (hfield x).trans hΔδ, ?_,
    fun 𝔅 𝔙 h𝔅 h𝔙 => pr_spatial dt (pr_C_symm hroot) (by rw [hdh]; exact div_pos s1 s2) hhl hJ
      hTerm 𝔅 𝔙 h𝔅 h𝔙, fun G hG => ?_⟩
  · have h1 : OpNormLe (analyticQ dt.G dt.β) δ := by
      refine lateSteps_opNormLe_mono hord.2.2.2.1 (Real.rpow_nonneg h𝔟0.le _) ?_
      rw [Real.rpow_neg h𝔟0.le]
      have h2 := inv_anti₀ (inv_pos.2 hδ) (show δ⁻¹ ≤ 𝔟 ^ (dExp / 10000) by linarith)
      rwa [inv_inv] at h2
    exact h1
  · have hγ : β / (𝔪 / m.im) = (1 / 𝔪) ^ 2 * m.im ^ 3 * Real.exp (-(60 * Real.log 𝔪)) := by
      rw [hβ, remVar]
      field_simp
    have hhalf : LoewnerLe ((1 / 2 : ℝ) • refL d₀.Lap c₀ (60 * Real.log 𝔪)) dt.Lap := by
      intro f
      refine le_trans ?_ (hord.2.1 f)
      have h6 := hpsd _ hs60 f
      rw [zero_mulVec, dotProduct_zero] at h6
      rw [smul_mulVec, dotProduct_smul, smul_mulVec, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by linarith) h6
    have hlogb : dExp * Real.log 𝔟 ≤ 60 * Real.log 𝔪 := by
      rw [← hdiv.2.2.1, ← hsN]
      exact stb_time_mono g hk0N
    have hlp : LocalPoinc dt Cgp := by
      refine hLP 𝔪 𝔟 hmP h𝔟0 h𝔪𝔟 l hev ((pow_le_pow_right₀ h𝔪1 (by norm_num)).trans hl32) E m
        hfree hgap (by norm_num; linarith) (by linarith) dt (60 * Real.log 𝔪) hlogb ?_
        (fun x => ⟨by linarith [(hyt x).1], by linarith [(hyt x).2]⟩) hhalf
      rw [hdh, hγ]
      change _ = m.im ^ 2 * remVar (1 / 𝔪) 0 / (1 / (1 / 𝔪 * m.im)) * _
      rw [remVar, neg_zero, Real.exp_zero]
      field_simp
    have hexp : Real.exp (60 * Real.log 𝔪) = 𝔪 ^ 60 := by
      rw [show (60 : ℝ) * Real.log 𝔪 = ((60 : ℕ) : ℝ) * Real.log 𝔪 by norm_num,
        Real.exp_natCast_mul, Real.exp_log h𝔪0]
    have h𝔪60 : 𝔪 ≤ Real.exp (60 * Real.log 𝔪) := by
      rw [hexp]
      exact le_self_pow₀ h𝔪1 (by norm_num)
    refine pr_forms s1 hKβ hKl hCgp hinst.1 hprt hw (fun x => (hfield x).trans hΔ2) hlp ?_
      (min_le_right _ _) (le_max_right _ _) G hG
    intro f Rn M hRn hM
    have h1 := pr_ref_le h𝔪0 hcf0 hCf0 hfree hsym hs60 (by linarith [hS.hY1])
      (by linarith [hS.h64]) f Rn M (by rw [← hγ]; exact hRn) hM
    rw [← hγ] at h1
    refine (hord.2.2.1 f).trans ?_
    have h6 := hpsd _ hs60 f
    rw [zero_mulVec, dotProduct_zero] at h6
    rw [smul_mulVec, dotProduct_smul, smul_eq_mul]
    have h7 : (1 + Δ) * (f ⬝ᵥ (refL d₀.Lap c₀ (60 * Real.log 𝔪) *ᵥ f)) ≤
        3 / 2 * (12 * max Cf 2 * (β / (𝔪 / m.im) * M)) :=
      mul_le_mul (by linarith) h1 h6 (by norm_num)
    refine h7.trans (le_of_eq ?_)
    rw [hCu]
    ring

end Terminal

/-! ### The tests with the increments of the potential -/

section Runs

omit [NeZero l] in
/-- The reached histories for passes intersected with further sets. -/
private theorem pr_reached {Ω : Type*} (S : Set Ω) (P U : ℕ → Set Ω) (j : ℕ) :
    stageReached S (fun i => P i ∩ U i) j =
      stageReached S P j ∩ ⋂ i, ⋂ (_ : i < j), U i := by
  induction j with
  | zero => simp [stageReached]
  | succ j ih =>
    ext ω
    simp only [stageReached, ih, Set.mem_inter_iff, Set.mem_iInter]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      refine ⟨⟨h1, h3⟩, fun i hi => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | rfl
      · exact h2 i h
      · exact h4
    · rintro ⟨⟨h1, h3⟩, h4⟩
      exact ⟨⟨h1, fun i hi => h4 i (by omega)⟩, h3, h4 j (by omega)⟩

/-- The rejections for passes intersected with further sets. -/
private theorem pr_rej {Ω : Type*} (S : Set Ω) (P U : ℕ → Set Ω) (j : ℕ) :
    stageRej S (fun i => P i ∩ U i) j =
      stageReached S (fun i => P i ∩ U i) j ∩ (stageRej S P j ∪ (U j)ᶜ) := by
  rw [stageRej, stageRej, pr_reached]
  ext ω
  simp only [Set.mem_sdiff, Set.mem_inter_iff, Set.mem_union, Set.mem_compl_iff]
  tauto

/-- The next reached histories are the complement of the rejections. -/
private theorem pr_reached_succ {Ω : Type*} (S : Set Ω) (P : ℕ → Set Ω) (j : ℕ) :
    stageReached S P (j + 1) = stageReached S P j ∩ (stageRej S P j)ᶜ := by
  rw [stageRej]
  ext ω
  simp only [stageReached, Set.mem_sdiff, Set.mem_inter_iff, Set.mem_compl_iff]
  tauto

end Runs

/-- Proposition 8 [wa:prop] gives the input of Lemma 13 [as:entrance] on an even square. -/
theorem producer_of_prop (aE cg Cg : ℝ) (haE : 0 < aE) (hcg : 0 < cg) (hCg : 0 < Cg)
    (h : StageProp'' aE cg Cg) : PTStmt aE cg Cg := by
  obtain ⟨Ca, Bc, Bs, CP, hCa, hBc, hBs, hCP, h⟩ := h
  refine ⟨Ca, Bc, Bs, CP, hCa, hBc, hBs, hCP, fun Ab hAb => ?_⟩
  obtain ⟨Cm, Cv, H⟩ := h Ab hAb
  obtain ⟨am, ap, ham, hap, hout⟩ := pr_out aE cg Cg haE hcg hCg Ab hAb
  refine ⟨Cm, Cv, am, ap, ham, hap, ?_⟩
  intro Mo B₀ DS aρ CF Cc h5
  obtain ⟨hB₀, hDS, haρ, hCF, hCc⟩ := h5
  obtain ⟨aS, aEnd, bS, L₀s, h1, h2, h3, h4, h6, H⟩ :=
    H Mo B₀ (DS + 1) aρ CF Cc ⟨hB₀, by linarith, haρ, hCF, hCc⟩
  refine ⟨aS, aEnd, bS, max L₀s 2, h1, h2, h3, h4, lt_max_of_lt_left h6, fun L₀ hL₀ => ?_⟩
  obtain ⟨Cs, jmax, C, ϑ, Ag, hCs, hC, hϑ, H⟩ := H L₀ ((le_max_left _ _).trans hL₀)
  refine ⟨Cs, jmax, C, ϑ, max Ag 16, hCs, hC, hϑ, fun δ hδ => ?_⟩
  obtain ⟨𝔪H, H⟩ := H 1 rfl
  obtain ⟨𝔪O, hO⟩ := hout B₀ L₀ (max Ag 16) CP Cc C ϑ δ ((le_max_right _ _).trans hL₀) hCP hCc hC
    hϑ hδ
  obtain ⟨𝔪T, -, hTest⟩ := BorelJoinTests_stepTests B₀ DS
  refine ⟨max (max 𝔪H 𝔪O) (max 𝔪T 2), ?_⟩
  intro 𝔪 𝔟 h𝔪 l _ E m n Ωs _ P _ g N k hfr Fam hFam κ ρ Δ s₀ Λ A B d₀ c₀ Good GoodPre Term Start
    GoodSet
  simp only [max_le_iff] at h𝔪
  obtain ⟨⟨hmH, hmO⟩, hmT, hm2⟩ := h𝔪
  have h𝔪0 : 0 < 𝔪 := by linarith
  have h𝔪1 : 1 ≤ 𝔪 := by linarith
  have hfr' : StageFrame aE cg Cg Ab B₀ L₀ Ag 𝔪 𝔟 l E m g N k :=
    centralFrame_meshMono aE cg Cg Ab B₀ L₀ (max Ag 16) Ag 𝔪 𝔟 l E m n g N k (le_max_left _ _) hfr
  obtain ⟨T, hTc, hT⟩ := H 𝔪 𝔟 hmH l E m n Ωs P g N k hfr' Fam hFam κ
  have hO' := hO 𝔪 𝔟 hmO l E m n Ωs g N k hfr Fam hFam.2.1 κ
  obtain ⟨-, -, -, -, hl32, hlB, -, -, -, hmesh, hdiv⟩ := hfr
  have hk := hdiv.1
  have hL1 : (1 : ℝ) ≤ l := (one_le_pow₀ h𝔪1).trans hl32
  have hvar : ∀ i < n, g.stepVarN (1 / 𝔪) i ≤ 𝔪 ^ (-(1000 : ℝ)) := by
    intro i _
    have h7 : g.mesh ≤ 𝔪 ^ (-(1000 : ℝ)) := by
      refine hmesh.trans ?_
      have e1 : ((l : ℝ) ^ 2) ^ (-max Ag 16) ≤ ((l : ℝ) ^ 2) ^ (-((16 : ℕ) : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ hL1)
          (neg_le_neg (by exact_mod_cast le_max_right Ag 16))
      refine e1.trans ?_
      rw [Real.rpow_neg (sq_nonneg _), Real.rpow_natCast, Real.rpow_neg h𝔪0.le,
        show (1000 : ℝ) = ((1000 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      refine inv_anti₀ (pow_pos h𝔪0 _) ?_
      calc 𝔪 ^ 1000 ≤ 𝔪 ^ 1024 := pow_le_pow_right₀ h𝔪1 (by norm_num)
        _ = ((𝔪 ^ 32) ^ 2) ^ 16 := by ring
        _ ≤ _ := by gcongr
    refine (stb_stepVar_mesh g (one_div_nonneg.2 h𝔪0.le) i).trans ?_
    have h8 : 1 / 𝔪 ≤ 1 := by
      rw [div_le_one h𝔪0]
      exact h𝔪1
    have h9 : 0 ≤ g.mesh := (sub_nonneg.2 (stb_time_mono g (Nat.le_succ i))).trans
      (stb_step_le_mesh g i)
    exact (mul_le_of_le_one_left h9 h8).trans h7
  set U : ℕ → Set (GridSpace (Site l) n Ωs) := fun j =>
    BorelJoinTests_set g (1 / 𝔪) (𝔪 ^ (-(0.4 : ℝ))) k j with hU
  obtain ⟨-, hUt⟩ := hTest 𝔪 hmT l n Ωs P g k hk N hdiv.2.1 hlB hvar fun _ => True
  obtain ⟨hUm, hUf⟩ := hUt (fun _ _ => 0) trivial
  refine ⟨fun c j => T c j ∩ U j, fun c c' j ω hcc => ?_, fun c hΦ hV hA hgeom => ?_⟩
  · exact and_congr (hTc c c' j ω hcc) Iff.rfl
  obtain ⟨p1, p2, p3, p4, -, p6, p7, p8⟩ := hT c hΦ hV hA hgeom
  intro Pass
  set PassH : ℕ → Set (GridSpace (Site l) n Ωs) := fun j => GoodSet c j ∩ T c j with hPassH
  have hPass : Pass = fun j => PassH j ∩ U j := funext fun j => (Set.inter_assoc _ _ _).symm
  have hmono : ∀ {i j : ℕ}, i ≤ j → gridPast (ι := Site l) (n := n) (Ωs := Ωs) (k i) ≤
      gridPast (k j) := fun hij => gridPast_mono (hk.monotone hij)
  have hsub : ∀ j, stageReached Start Pass j ⊆ stageReached Start PassH j := fun j => by
    rw [hPass, pr_reached]
    exact Set.inter_subset_left
  have hinc : ∀ j, ∀ ω ∈ stageReached Start Pass j, ∀ i < j, ω ∈ U i := fun j ω hω i hi => by
    rw [hPass, pr_reached] at hω
    exact Set.mem_iInter₂.1 hω.2 i hi
  have hreach : ∀ j ≤ N, MeasurableSet[gridPast (k j)] (stageReached Start Pass j) := by
    intro j hj
    rw [hPass, pr_reached]
    refine MeasurableSet.inter (p3 j hj) (MeasurableSet.iInter fun i => MeasurableSet.iInter
      fun hi => ?_)
    exact hmono (Nat.succ_le_of_lt hi) _ (hUm i (hi.trans_le hj))
  have hrej : ∀ j, stageRej Start Pass j =
      stageReached Start Pass j ∩ (stageRej Start PassH j ∪ (U j)ᶜ) := fun j => by
    rw [hPass]
    exact pr_rej Start PassH U j
  have hpow : 𝔪 ^ (-(DS + 1)) = 𝔪 ^ (-DS) * 𝔪⁻¹ := by
    rw [neg_add, Real.rpow_add h𝔪0, Real.rpow_neg_one]
  have hpD : 0 ≤ 𝔪 ^ (-DS) := Real.rpow_nonneg h𝔪0.le _
  have hinv : 𝔪⁻¹ ≤ 1 / 2 := by
    rw [one_div]
    exact inv_anti₀ two_pos hm2
  have hpow2 : 𝔪 ^ (-(DS + 1)) ≤ 𝔪 ^ (-DS) * (1 / 2) := by
    rw [hpow]
    exact mul_le_mul_of_nonneg_left hinv hpD
  refine ⟨le_trans (by linarith) p1, fun j hj => MeasurableSet.inter (p2 j hj) (hUm j hj), hreach,
    fun j hj => ?_, fun j _ => pr_reached_succ _ _ _, fun j hj => ?_, fun j hj ω hω => ?_,
    fun ω hω => ?_⟩
  · rw [hrej]
    exact MeasurableSet.inter (hmono (Nat.le_succ j) _ (hreach j hj.le))
      (MeasurableSet.union (p4 j hj) (MeasurableSet.compl (hUm j hj)))
  · refine stb_jfb_le ?_ (stb_jfb_mono ?_ (stb_jfb_union (Real.rpow_nonneg h𝔪0.le _)
      (div_nonneg hpD (by norm_num)) (p6 j hj) (hUf j hj)))
    · linarith
    · rw [hrej]
      rintro ω ⟨hω, -, h7 | h7⟩
      · exact Or.inl ⟨hsub j hω, h7⟩
      · exact Or.inr h7
  · exact p7 j hj ω (hsub j hω)
  · have hωN := hsub N hω
    obtain ⟨hterm, -⟩ := p8 ω hωN
    refine ⟨hterm, ?_⟩
    obtain ⟨q1, q2⟩ := p7 N le_rfl ω hωN
    have hk0N : k 0 ≤ k N := hk.monotone (Nat.zero_le N)
    have hlast := q1 (k N) hk0N le_rfl
    have hlog0 : 0 ≤ Real.log 𝔪 := Real.log_nonneg h𝔪1
    have hstart : ω ∈ Start := by
      have h7 : ∀ j, stageReached Start Pass j ⊆ Start := by
        intro j
        induction j with
        | zero => exact subset_rfl
        | succ j ih => exact Set.inter_subset_left.trans ih
      exact h7 N hω
    exact hO' c ω ρ aS bS A B (capLen 𝔟 s₀) Mo Cm Cv (fun j hj => hA j ω hj)
      (fun j hj => hgeom j ω hj) hstart.2 (fun j hj => (hinc N ω hω j hj).1)
      (fun j hj => ⟨(q2 j hj).1.1, (q2 j hj).1.2.1⟩) hlast.1
      ((hlast.2.2 (by rw [hdiv.2.2.2.1]; linarith)).2) hterm.2

end Anderson2D.Stage
